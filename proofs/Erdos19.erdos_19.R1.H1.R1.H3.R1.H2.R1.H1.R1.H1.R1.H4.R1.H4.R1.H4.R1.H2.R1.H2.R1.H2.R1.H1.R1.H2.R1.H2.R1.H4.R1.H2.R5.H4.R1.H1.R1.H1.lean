import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5_H4_R1_H1_R1

/-! Check the listed normalized inside-star prefixes. -/

open OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5

namespace E19InsideThirteenFourCheckedPart37

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.Palette := [(19381883896451, [(30,0x200112080044400091080104220010d010003204200c402403084000c110003020820b000102900100a20002284010092008024404009080102300c008882002120080540020148008051002014201004c02000d00c003102020c20020149200032), (16,0x23401002c800803080200c104002c00080a8020028800029202002241100830040150010252004114210004904001211010482)]),
(49023592636549, [(30,0x800148100050480014080204c00201210040482010114000444800211100084421000c800083101000c204023020018b000042900800a1100024880809080022300100540020144080050900012200204480020c800083100100c20800249200032), (8,0x303400002c080402880008a0800224401009084442242200888)]),
(71254936652297, [(30,0x10144005050405014090004c00801241100484400120808044808011084003404040c200062820400940400248100091100024244008c0010150400052010014200204c011012200204488400d080003200480c401003080420920100149040032), (16,0xc003200100c20040b020200b000022a00008a20040a840008a082002480c00910400242020089001022210008300101500040520)]),
(13031216684427, [(30,0x401209000450008110808043002010890003401000c410003080800c100102c00400a200122840800a08200250800092200224200088c00402122000540080148100051081014204004c001012202004480800c800083100200c28200248002032), (18,0x83400040c800803080200c080202c00010a800202840002a08018242200089020020c0802540020148040050800094080404902081220040484)]),
(12823897156110, [(30,0x802124020048880012102104820801140048444010110802043008010880203400100c100443020200a212002844000a08024250800092008024400209088002302200848010148001850840013000104482080d00200310080092080014a000032), (18,0x803402000c802003081000c100023020040b004012a00490a208002820200920000a4412009080012240010888000a0c000852002094220004c0)]),
(98290507070224, [(30,0x94800205020011300400484008120a00045000411200104420400c820003088000c120003021000b010002900040a201002840040a09000250140090800423020008880021444000508008130040048900211240003400040c48000148040032), (11,0x4d008003022002b004002a01000a10001248002091010824200208900182220010830)]),
(82022367279505, [(30,0x801500010510001142020050400094084004c0001122080048440010c08003201000c400023040110c080402904000a21004282200094001024802008c0080222020852012014400084c00200d008003200800c410803080200920080148020032), (11,0x800c801203040400b000402882000a10002282080092000124410009080012242020888)]),
(105843432595609, [(30,0x4002480400908800224004088800420c001054040014220005021001241000488004111020044200210c02003400800c400403048000b014002900100a2001028401009404002440080908020222002052100014200084880040c84000308040052), (7,0x400d000083200008c100042a000c0a200202840080a08)]),
(14300631242138, [(30,0x20012409004880401208010448002110804043002010889003102000c200083040040b001002900200a202002504000920200244080090a000222840084a0001500008520080144004050820013000204880400c801003100400c20800248002052), (16,0x83402000c200013042100c080082880080a100102820400920000a4200208900c02220080830002150010050404014080404c0)]),
(57734100287903, [(29,0x40c204003041000c080022a02000a100022822000920040242080083000094100084c0010124010048208011400084440800d002003200008c100102882000a1002028204008c3000212004054080014800085090001308000488040092)]),
(28219052635552, [(30,0x402440100908040224000888808014400085080401410800488040121200048210011200024442000c800023100400c080802c00080a2008028440009400202480040848040148010051002014210004880040d080003200040c40010308400092), (4,0x13080004c102002c00002a08)]),
(64890968343082, [(28,0x2003200010c202003040200a800012820200908010222020052000814200085021001300800490008122004045020010c00203408000c200202c00400a402002840040940004248100088820014808004484000c80010308004092)]),
(40971876938924, [(30,0x20248100091040024200025100801410208502200122010048201011400084448000d000803200040c208003040200b000042880010a0800224440009084002304000848010142020048880011240003410000c802003080200920010148800032), (6,0x43400002c800103040008c080402a00200a10)]),
(107776442550701, [(23,0x200c800803080040a80020284004091004020c0012540000942000250404011400104300080c800403100080c080102c00400a10002242002088810021220005402000d00010320200052)]),
(41801484141618, [(30,0x13200080c081002880008920001244008083040015010005100801421800504080130008048804012080204420008d000043100400c201003040080a40080284000891000224208008c0004222080052008014210004888001120400340008052)]),
(39587731047219, [(9,0x10a1080024400804900101142000244004088840014401004488000d0)]),
(63093297317045, [(25,0x4c800083080080c080202a00004a2008028420005100011410004450004112020044401011080204220800c200203020800b000802900040a100022440800888010212100052100011200103400200c8)]),
(75527717165111, [(22,0x43200100c200022a00004a08010244080088801020c0002540100144002049020011408004441000c808043102000c100022c00008a2000428202009401002440020888020092)]),
(46538256753977, [(3,0x28304001440100302)]),
(45191800176701, [(10,0x800308080091000415000205020400c80100308004084840014840004488000d0)]),
(97903785414207, [(6,0x8020c001051010013008002424000848004144)]),
(58962321121600, [(3,0x800c080401501000320)]),
(1903258115012, [(3,0x20c200012440020290)]),
(99006566664904, [(3,0x2000c080011501000302)]),
(54585784846923, [(3,0x24c00008c81000244)]),
(97002527151329, [(3,0x20005101000c20800144)])]

private def part0 : List Nat × StartCommands :=
  ([4146, 4178, 4242, 4290, 4292, 4296],[.inr [.inr [(40,0x0), (2,0x0)], .inl 768, .inr [(40,0x0), (1,0x0)], .inl 768, .inr [(39,0x0)], .inl 768, .inr [(38,0x0)], .inl 768, .inr [(36,0x0)], .inl 768, .inr [(35,0x0)], .inl 768, .inr [(33,0x0)], .inl 768, .inr [(31,0x0)], .inl 768, .inr [(33,0x0)], .inr [(28,0x0)], .inl 768, .inr [(26,0x0)], .inl 768, .inr [(26,0x5000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(28,0x0)], .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inr [(8,0x0)], .inl 768, .inr [(6,0x0)], .inl 768, .inr [(6,0x0)], .inr [(4,0x0)], .inl 768, .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inl 7, .inl 7, .inl 7, .inl 7, .inl 7],
  .inr [.inr [(40,0x0), (3,0x0)], .inr [(40,0x0), (2,0x0)], .inr [(40,0x0), (1,0x0)], .inr [(39,0x0)], .inr [(40,0x0)], .inr [(39,0x0)], .inr [(39,0x0)], .inr [(37,0x14000000000000000000000000000000)], .inr [(37,0x0)], .inr [(36,0x0)], .inr [(34,0x14000000000000000)], .inr [(34,0x0)], .inr [(32,0x0)], .inr [(32,0x0)], .inr [(34,0x0)], .inr [(29,0x0)], .inr [(29,0x0)], .inr [(27,0x0)], .inr [(27,0x0)], .inr [(27,0x0)], .inr [(29,0x0)], .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inr [(8,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inl 7, .inl 7, .inl 7, .inl 7, .inl 7],
  .inr [.inr [(40,0x0), (4,0x0)], .inr [(40,0x0), (3,0x0)], .inr [(40,0x0), (1,0x0)], .inr [(39,0x0)], .inr [(39,0x0)], .inr [(39,0x0)], .inr [(38,0x0)], .inr [(38,0x0)], .inr [(38,0x0)], .inr [(36,0x0)], .inr [(35,0x0)], .inr [(34,0x0)], .inr [(33,0x0)], .inr [(34,0x0)], .inr [(33,0x0)], .inr [(31,0x0)], .inr [(33,0x0)], .inr [(28,0x0)], .inr [(28,0x0)], .inr [(26,0x0)], .inr [(26,0x0)], .inr [(26,0x14)], .inr [(28,0x0)], .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inr [(8,0x0)], .inr [(8,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inl 7, .inl 7, .inl 7, .inl 7, .inl 7],
  .inr [.inr [(40,0x14000000000000000000000000000000000000000000), (1,0x0)], .inr [(40,0x14000000000000000000000000000000000000000000000), (2,0x0)], .inr [(39,0x14000000000000000000000000000000000000000000)], .inr [(40,0x14000000000000000000000000000000000000)], .inr [(39,0x14000000000000000000000000000000000000)], .inr [(39,0x14000000000000000000000000000000000000)], .inr [(37,0x0)], .inr [(39,0x14000000000000000000000000000000)], .inr [(35,0x14000000000000000000000000)], .inr [(36,0x14000000000000000000)], .inr [(35,0x14000000000000000000)], .inr [(35,0x14000000000000000000)], .inr [(34,0x14000000000000000)], .inr [(32,0x14000000000000000)], .inr [(32,0x14000000000000000)], .inr [(29,0x14)], .inr [(29,0x14)], .inr [(27,0x14)], .inr [(27,0x14)], .inr [(27,0x14)], .inr [(29,0x14)], .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inr [(8,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inl 7, .inl 7, .inl 7, .inl 7, .inl 7],
  .inr [.inr [(40,0x0)], .inr [(40,0x14000000000000000000000000000000000000000000), (1,0x0)], .inr [(39,0x14000000000000000000000000000000000000000000)], .inr [(40,0x14000000000000000000000000000000000000)], .inr [(39,0x14000000000000000000000000000000000000)], .inr [(39,0x14000000000000000000000000000000000000)], .inr [(35,0x0)], .inr [(37,0x14000000000000000000000000)], .inr [(35,0x14000000000000000000000000)], .inr [(36,0x14000000000000000000)], .inr [(35,0x14000000000000000000)], .inr [(35,0x14000000000000000000)], .inr [(34,0x14000000000000000)], .inr [(32,0x14000000000000000)], .inr [(32,0x14000000000000000)], .inr [(29,0x14)], .inr [(29,0x14)], .inr [(27,0x14)], .inr [(27,0x14)], .inr [(27,0x14)], .inr [(29,0x14)], .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inr [(8,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inl 7, .inl 7, .inl 7, .inl 7, .inl 7],
  .inr [.inr [(39,0x0)], .inr [(40,0x14000000000000000000000000000000000000000000)], .inr [(38,0x14000000014000000000000000000000000000000000000000000)], .inr [(39,0x14000000000000000000000000000000000000)], .inr [(39,0x14000000000000000000000000000000000000)], .inr [(38,0x14000000000000000000000000000000000000)], .inr [(34,0x0)], .inr [(36,0x14000000000000000000000000)], .inr [(34,0x14000000000000000000000000)], .inr [(35,0x14000000000000000000)], .inr [(35,0x14000000000000000000)], .inr [(34,0x14000000000000000000)], .inr [(33,0x14000000000000000)], .inr [(33,0x14000000000000000)], .inr [(31,0x14000000000000000)], .inr [(28,0x14000000000000000000014014)], .inr [(28,0x14)], .inr [(26,0x14)], .inr [(26,0x14)], .inr [(26,0x14000000000000000000014014)], .inr [(28,0x14)], .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inr [(7,0x0)], .inr [(8,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inl 7, .inl 7, .inl 7, .inl 7, .inl 7]])
private def part1 : List Nat × StartCommands :=
  ([4304, 4370, 4386, 4400, 4418, 4420],[.inr [.inr [(40,0x0)], .inr [(40,0x14014000000000000000000000000000000000000000000)], .inr [(39,0x14000000000000000000000000000000000000000000000)], .inr [(39,0x14000000000000000000000000000000000000)], .inr [(39,0x14000000000000000000000000000000000000)], .inr [(38,0x14000000000000000000000000000000000000)], .inr [(36,0x0)], .inr [(36,0x14000000000000000000000000)], .inr [(36,0x14000000000000000000000000000000)], .inr [(35,0x14000000000000000000)], .inr [(35,0x14000000000000000000)], .inr [(34,0x14000000000000000000)], .inr [(33,0x14000000000000000)], .inr [(33,0x14000000000000000)], .inr [(31,0x14000000000000000)], .inr [(28,0x14)], .inr [(28,0x14)], .inr [(26,0x14000014)], .inr [(26,0x14)], .inr [(26,0x14)], .inr [(28,0x14)], .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inr [(8,0x0)], .inr [(8,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inl 7, .inl 7, .inl 7, .inl 7, .inl 7],
  .inr [.inr [(39,0x14000000000000000000000000000000000000014000000000000000000000000014014000000000000000000000000000000000000)], .inr [(38,0x0)], .inr [(38,0x0)], .inr [(36,0x0)], .inr [(35,0x0)], .inr [(34,0x0)], .inr [(33,0x0)], .inr [(34,0x0)], .inr [(32,0x0)], .inr [(31,0x0)], .inr [(29,0x14000000000000000000000)], .inr [(30,0x0)], .inr [(31,0x0)], .inr [(28,0x0)], .inr [(26,0x0)], .inr [(26,0x14000000014000000000000000000000014014)], .inr [(28,0x0)], .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inr [(8,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inl 7, .inl 7, .inl 7, .inl 7, .inl 7],
  .inr [.inr [(39,0x14000000000000000000000000000000000000)], .inr [(38,0x14000000000000000000000000000000000000)], .inr [(38,0x14000000000000000000000000000000000000)], .inr [(36,0x0)], .inr [(36,0x14000000000000000000000000000000)], .inr [(35,0x14000000000000000000)], .inr [(34,0x14000000000000000)], .inr [(33,0x14000000000000000)], .inr [(33,0x14000000000000000)], .inr [(32,0x14000000000000)], .inr [(31,0x14000000000)], .inr [(29,0x14000000000)], .inr [(29,0x14000000000)], .inr [(31,0x14000000000)], .inr [(28,0x14)], .inr [(26,0x14)], .inr [(26,0x14)], .inr [(28,0x14)], .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inr [(8,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inl 7, .inl 7, .inl 7, .inl 7, .inl 7],
  .inr [.inr [(37,0x14000000000000000000000000000000000000)], .inr [(37,0x14000000000000000000000000000000000000)], .inr [(36,0x14000000000000000000000000000000000000)], .inr [(34,0x0)], .inr [(36,0x14000000000000000000000000000000)], .inr [(32,0x14000000000000000)], .inr [(32,0x14000000000000000)], .inr [(31,0x14000000000000000)], .inr [(32,0x14000000000000000000)], .inr [(29,0x14000000000)], .inr [(29,0x14000000000)], .inr [(27,0x14000000000)], .inr [(28,0x14000000000000)], .inr [(29,0x14000000000)], .inr [(26,0x14)], .inr [(26,0x14)], .inr [(24,0x14)], .inr [(26,0x14)], .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inr [(6,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inl 7, .inl 7, .inl 7, .inl 7, .inl 7],
  .inr [.inr [(37,0x0)], .inr [(39,0x14000000000000000000000000000000)], .inr [(35,0x14000000000000000000000000)], .inr [(36,0x14000000000000000000)], .inr [(35,0x14000000000000000000)], .inr [(35,0x14000000000000000000)], .inr [(33,0x14000000000000)], .inr [(32,0x14000000000)], .inr [(30,0x14000000000)], .inr [(30,0x14000000000)], .inr [(33,0x14000000000000)], .inr [(29,0x14)], .inr [(27,0x14)], .inr [(27,0x14)], .inr [(27,0x14000014)], .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inr [(8,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inl 7, .inl 7, .inl 7, .inl 7, .inl 7],
  .inr [.inr [(35,0x0)], .inr [(37,0x14000000000000000000000000)], .inr [(35,0x14000000000000000000000000)], .inr [(36,0x14000000000000000000)], .inr [(35,0x14000000000000000000)], .inr [(35,0x14000000000000000000)], .inr [(32,0x14000000000)], .inr [(33,0x14000000000000)], .inr [(30,0x14000000000)], .inr [(30,0x14000000000)], .inr [(33,0x14000000000000)], .inr [(29,0x14)], .inr [(27,0x14)], .inr [(27,0x14)], .inr [(27,0x14)], .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inr [(8,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inl 7, .inl 7, .inl 7, .inl 7, .inl 7]])
private def part2 : List Nat × StartCommands :=
  ([4424, 4432, 4626, 4642, 4656, 4674],[.inr [.inr [(34,0x0)], .inr [(36,0x14000000000000000000000000)], .inr [(34,0x14000000000000000000000000)], .inr [(35,0x14000000000000000000)], .inr [(35,0x14000000000000000000)], .inr [(34,0x14000000000000000000)], .inr [(31,0x14000000000)], .inr [(31,0x14000000000)], .inr [(30,0x14000000000000)], .inr [(29,0x14000000000)], .inr [(32,0x14000000000000)], .inr [(28,0x14)], .inr [(28,0x14)], .inr [(26,0x14)], .inr [(26,0x14)], .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inr [(7,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inl 7, .inl 7, .inl 7, .inl 7, .inl 7],
  .inr [.inr [(36,0x0)], .inr [(36,0x14000000000000000000000000)], .inr [(36,0x14000000000000000000000000000000)], .inr [(35,0x14000000000000000000)], .inr [(35,0x14000000000000000000)], .inr [(34,0x14000000000000000000)], .inr [(31,0x14000000000)], .inr [(31,0x14000000000)], .inr [(29,0x14000000000)], .inr [(30,0x14000000000000)], .inr [(32,0x14000000000000)], .inr [(28,0x14000000000000000000000014)], .inr [(28,0x14)], .inr [(26,0x14)], .inr [(26,0x14000000000000000000000014)], .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inr [(8,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inl 7, .inl 7, .inl 7, .inl 7, .inl 7],
  .inr [.inr [(34,0x0)], .inr [(33,0x0)], .inr [(33,0x0)], .inr [(31,0x0)], .inr [(33,0x0)], .inr [(30,0x0)], .inr [(28,0x0)], .inr [(28,0x0)], .inr [(30,0x0)], .inr [(25,0x0)], .inr [(23,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(21,0x0)], .inr [(21,0x0)], .inr [(19,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(19,0x0)], .inr [(14,0x0)], .inr [(14,0x0)], .inr [(12,0x0)], .inr [(12,0x0)], .inr [(12,0x0)], .inr [(14,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(35,0x14000000000000)], .inr [(34,0x14000000000000)], .inr [(34,0x14000000000000)], .inr [(33,0x14000000000)], .inr [(31,0x14000000000)], .inr [(31,0x14000000000)], .inr [(33,0x14000000000)], .inr [(30,0x14)], .inr [(28,0x14)], .inr [(28,0x14)], .inr [(30,0x14)], .inl 7, .inr [(23,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(21,0x0)], .inr [(21,0x0)], .inr [(19,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(19,0x0)], .inr [(14,0x0)], .inr [(14,0x0)], .inr [(12,0x0)], .inr [(12,0x0)], .inr [(12,0x0)], .inr [(14,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(33,0x14000000000000)], .inr [(33,0x14000000000000)], .inr [(32,0x14000000000000)], .inr [(31,0x14000000000)], .inr [(31,0x14000000000)], .inr [(29,0x14000000000)], .inr [(31,0x14000000000)], .inr [(28,0x14)], .inr [(28,0x14)], .inr [(26,0x14)], .inr [(28,0x14)], .inl 7, .inl 7, .inr [(20,0x0)], .inr [(20,0x0)], .inr [(19,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(17,0x0)], .inr [(12,0x0)], .inr [(12,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(12,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(34,0x14000000000)], .inr [(32,0x14000000000)], .inr [(32,0x14000000000)], .inr [(31,0x14)], .inr [(29,0x14)], .inr [(29,0x14)], .inr [(29,0x14)], .inl 7, .inl 7, .inl 7, .inr [(23,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(18,0x0)], .inr [(18,0x0)], .inr [(20,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(13,0x0)], .inr [(13,0x0)], .inr [(13,0x0)], .inr [(15,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []]])
private def part3 : List Nat × StartCommands :=
  ([4676, 4680, 4688, 4738, 4740, 4744],[.inr [.inr [(34,0x14000000000)], .inr [(32,0x14000000000)], .inr [(32,0x14000000000)], .inr [(31,0x14)], .inr [(29,0x14)], .inr [(29,0x14)], .inr [(29,0x14000014)], .inl 7, .inl 7, .inl 7, .inl 7, .inr [(22,0x0)], .inr [(22,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(18,0x0)], .inr [(18,0x0)], .inr [(20,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(13,0x0)], .inr [(13,0x0)], .inr [(13,0x0)], .inr [(15,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(33,0x14000000000)], .inr [(33,0x14000000000)], .inr [(31,0x14000000000)], .inr [(30,0x14)], .inr [(30,0x14)], .inr [(28,0x14)], .inr [(28,0x14)], .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inr [(21,0x0)], .inr [(19,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(19,0x0)], .inr [(14,0x0)], .inr [(14,0x0)], .inr [(12,0x0)], .inr [(12,0x0)], .inr [(12,0x0)], .inr [(14,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(33,0x14000000000)], .inr [(33,0x14000000000)], .inr [(31,0x14000000000)], .inr [(30,0x14)], .inr [(30,0x14)], .inr [(28,0x14000000000014)], .inr [(28,0x14014014)], .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inr [(19,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(19,0x0)], .inr [(14,0x0)], .inr [(14,0x0)], .inr [(12,0x0)], .inr [(12,0x0)], .inr [(12,0x0)], .inr [(14,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(30,0x14)], .inr [(28,0x14)], .inr [(28,0x14000000000000014)], .inr [(28,0x14000014014)], .inr [(30,0x14)], .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(19,0x0)], .inr [(14,0x0)], .inr [(14,0x0)], .inr [(12,0x0)], .inr [(12,0x0)], .inr [(12,0x0)], .inr [(14,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(30,0x14)], .inr [(28,0x14)], .inr [(28,0x14)], .inr [(28,0x14)], .inr [(30,0x14)], .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inr [(17,0x0)], .inr [(17,0x0)], .inr [(19,0x0)], .inr [(14,0x0)], .inr [(14,0x0)], .inr [(12,0x0)], .inr [(12,0x0)], .inr [(12,0x0)], .inr [(14,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(28,0x14)], .inr [(28,0x14)], .inr [(26,0x14)], .inr [(26,0x14)], .inr [(28,0x14)], .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inr [(15,0x0)], .inr [(17,0x0)], .inr [(12,0x0)], .inr [(12,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(12,0x0)], .inr [(5,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []]])
private def part4 : List Nat × StartCommands :=
  ([4752, 4800, 4866, 4868, 4872, 4880],[.inr [.inr [(28,0x14)], .inr [(28,0x14)], .inr [(26,0x14)], .inr [(26,0x14)], .inr [(28,0x14)], .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inr [(17,0x0)], .inr [(12,0x0)], .inr [(12,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(12,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(30,0x14)], .inr [(30,0x14)], .inr [(28,0x14)], .inr [(28,0x14)], .inr [(28,0x14)], .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inr [(14,0x0)], .inr [(14,0x0)], .inr [(12,0x0)], .inr [(12,0x0)], .inr [(12,0x0)], .inr [(14,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inr [(14,0x0)], .inr [(12,0x0)], .inr [(12,0x0)], .inr [(12,0x0)], .inr [(14,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inr [(12,0x0)], .inr [(12,0x0)], .inr [(12,0x0)], .inr [(14,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inr [(10,0x0)], .inr [(10,0x0)], .inr [(12,0x0)], .inr [(5,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inr [(10,0x0)], .inr [(12,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []]])
private def part5 : List Nat × StartCommands :=
  ([4896, 4928, 5138, 5154, 5168, 5186],[.inr [.inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inr [(12,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inl 7,
  .inl 7,
  .inl 7,
  .inl 7])
private def part6 : List Nat × StartCommands :=
  ([5188, 5192, 5200, 5250, 5252, 5256],[.inl 7,
  .inl 7,
  .inl 7,
  .inl 7,
  .inl 7,
  .inl 7])
private def part7 : List Nat × StartCommands :=
  ([5264, 5312, 5378, 5380, 5384, 5392],[.inl 7,
  .inl 7,
  .inl 7,
  .inl 7,
  .inl 7,
  .inl 7])
private def part8 : List Nat × StartCommands :=
  ([5408, 5440, 6192, 6280, 6288, 6408],[.inl 7,
  .inl 7,
  .inr [.inr [(2,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inl 7, .inl 7, .inl 7],
  .inr [.inr [(2,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inl 7, .inl 7, .inl 7],
  .inr [.inr [(2,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inl 7, .inl 7, .inl 7],
  .inr [.inr [(2,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inl 7, .inl 7, .inl 7]])
private def part9 : List Nat × StartCommands :=
  ([6416, 6432, 6664, 6672, 6688, 6784],[.inr [.inr [(2,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inl 7, .inl 7, .inl 7],
  .inr [.inr [(2,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inl 7, .inl 7, .inl 7],
  .inr [.inr [], .inr [], .inr [], .inr []],
  .inr [.inl 7, .inr [], .inr [], .inr []],
  .inr [.inl 7, .inl 7, .inr [], .inr []],
  .inr [.inl 7, .inl 7, .inl 7, .inr []]])
private def part10 : List Nat × StartCommands :=
  ([6912, 7176, 7184, 7200, 7296, 7424],[.inr [.inl 7, .inl 7, .inl 7, .inl 7],
  .inl 7,
  .inl 7,
  .inl 7,
  .inl 7,
  .inl 7])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check0 : checkPackedFirst [10, 20, 160, 2112, 4140] tables part0 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check1 : checkPackedFirst [10, 20, 160, 2112, 4140] tables part1 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check2 : checkPackedFirst [10, 20, 160, 2112, 4140] tables part2 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check3 : checkPackedFirst [10, 20, 160, 2112, 4140] tables part3 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check4 : checkPackedFirst [10, 20, 160, 2112, 4140] tables part4 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check5 : checkPackedFirst [10, 20, 160, 2112, 4140] tables part5 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check6 : checkPackedFirst [10, 20, 160, 2112, 4140] tables part6 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check7 : checkPackedFirst [10, 20, 160, 2112, 4140] tables part7 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check8 : checkPackedFirst [10, 20, 160, 2112, 4140] tables part8 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check9 : checkPackedFirst [10, 20, 160, 2112, 4140] tables part9 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check10 : checkPackedFirst [10, 20, 160, 2112, 4140] tables part10 = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec 0 3 [10, 20, 160, 2112, 4140] := by
  rw [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec]
  refine verified_parts [10, 20, 160, 2112, 4140] tables [part0, part1, part2, part3, part4, part5, part6, part7, part8, part9, part10] (by decide +kernel) (by decide +kernel) ?_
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

end E19InsideThirteenFourCheckedPart37

open OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5

namespace E19InsideThirteenFourCheckedPart56

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.Palette := [(45770162963075, [(14,0x23401002c800803080200c100803020080a806002881000a10001a48100091020022410008300401500002520)]),
(27274454764041, [(15,0x800d00c003200002c080022a00008a20040a8402009201002440200890010222100083003020a00405400101480040510)]),
(44862058079114, [(4,0x10030400108280401500100520)]),
(18424037279787, [(8,0x23080008c10100284002092001024401008882001501000510)]),
(32175783916716, [(3,0x40c100402a00004828)]),
(64346135873965, [(3,0x200c108002880080888)]),
(65592952722227, [(3,0x4c10000a220002520)])]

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
  ([5256, 5264, 5312, 5378, 5380, 5392],[.inl 7,
  .inl 7,
  .inl 7,
  .inl 7,
  .inl 7,
  .inr [.inr [(4,0x0)], .inl 776, .inr [(4,0x0)], .inl 776, .inr [(4,0x0)], .inr [(3,0x0)], .inr [(2,0x0)], .inr [(2,0x315000)], .inl 776, .inl 776, .inl 776]])
private def part3 : List Nat × StartCommands :=
  ([5408, 5440, 6184, 6192, 6280, 6288],[.inr [.inr [(6,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(2,0x0)], .inr [(4,0x0)], .inr [(2,0x0)], .inr [(3,0x0)], .inr [(2,0x0)], .inr [], .inr [], .inr []],
  .inr [.inr [(6,0x0)], .inr [(4,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(1,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [], .inr [], .inr []],
  .inr [.inr [(1,0x0)], .inr [(2,0x0)], .inr [], .inr [], .inr []],
  .inr [.inr [(2,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [], .inr [], .inr []],
  .inr [.inr [(1,0x0)], .inr [(2,0x0)], .inr [], .inr [], .inr []]])
private def part4 : List Nat × StartCommands :=
  ([6416, 6432, 6672, 6688, 6784, 7176],[.inr [.inr [(2,0x0)], .inr [(2,0x0)], .inr [], .inr [], .inr []],
  .inr [.inr [(2,0x0)], .inr [(2,0x0)], .inr [], .inr [], .inr []],
  .inr [.inr [], .inr [], .inr [], .inr []],
  .inr [.inr [], .inr [], .inr [], .inr []],
  .inr [.inr [], .inr [], .inr [], .inr []],
  .inr []])
private def part5 : List Nat × StartCommands :=
  ([7184, 7200, 7296, 7424],[.inr [],
  .inr [],
  .inr [],
  .inr []])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check0 : checkPackedFirst [10, 20, 160, 2112, 4872] tables part0 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check1 : checkPackedFirst [10, 20, 160, 2112, 4872] tables part1 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check2 : checkPackedFirst [10, 20, 160, 2112, 4872] tables part2 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check3 : checkPackedFirst [10, 20, 160, 2112, 4872] tables part3 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check4 : checkPackedFirst [10, 20, 160, 2112, 4872] tables part4 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check5 : checkPackedFirst [10, 20, 160, 2112, 4872] tables part5 = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec 0 3 [10, 20, 160, 2112, 4872] := by
  rw [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec]
  refine verified_parts [10, 20, 160, 2112, 4872] tables [part0, part1, part2, part3, part4, part5] (by decide +kernel) (by decide +kernel) ?_
  intro part hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact check0
  · exact check1
  · exact check2
  · exact check3
  · exact check4
  · exact check5

end E19InsideThirteenFourCheckedPart56

open OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5

namespace E19InsideThirteenFourCheckedPart60

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.Palette := []

private def part0 : List Nat × StartCommands :=
  ([6416, 6432, 6672, 6688, 6912, 7184],[.inr [.inr [], .inl 7],
  .inr [.inr [], .inl 7],
  .inr [.inr [], .inr []],
  .inr [.inl 7, .inr []],
  .inr [.inl 7, .inl 7],
  .inl 7])
private def part1 : List Nat × StartCommands :=
  ([7200, 7424],[.inl 7,
  .inl 7])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check0 : checkPackedFirst [10, 20, 160, 2112, 6280] tables part0 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check1 : checkPackedFirst [10, 20, 160, 2112, 6280] tables part1 = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec 0 3 [10, 20, 160, 2112, 6280] := by
  rw [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec]
  refine verified_parts [10, 20, 160, 2112, 6280] tables [part0, part1] (by decide +kernel) (by decide +kernel) ?_
  intro part hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl
  · exact check0
  · exact check1

end E19InsideThirteenFourCheckedPart60

open OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5

namespace E19InsideThirteenFourCheckedPart72

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.Palette := [(35582566935046, [(30,0x23040210c082002480100910900222100885030020a0008520000944000250400094084004c000212200804840041140408442010109001042240010304003200200c404003020080a41000250002091002023004008a0200224080084810020c), (2,0x403200200c40)]),
(53580002864523, [(30,0x803020800920048244200089020020c2000828200144000250240812408004880101211800450048110a000424020108880041280810304003102800c100403020040a400102880008a10200250200091200024200088c0200228010088810020c), (2,0x83400080c20)]),
(82867605189132, [(30,0x41021400488280201480004510400141008450200813000044900009220004482010114000444400410c0040428010109000441201010302043200040c100022900800a201002840040940008244200090800423000108a0044222000884880020c), (11,0x4d000013200200c40010308000cc10011302080092000124420108c00052240004888)]),
(5640534339985, [(30,0x1003080400c1040024801009101002302000888001214040083080020a001051008014100084c0800121080048210010c0050428110109100041280010300803200400c401003040100c080102c0080091000424280008c0080222080084804020c), (2,0x203400008c40)]),
(56417457562, [(30,0x13042000c0810024800408c00082240200888020214005083000114408004c0200122000844244010a0402424020108800241200410310003100010c120003024800b000102900200a20200250080091020424210008a0008224040084800420c), (3,0x2020d002003200100c40)]),
(1927294523435, [(30,0x230200209200102442000890100222200085000820c00808284001442000502004130200048800412100104828001112000428010109100042240010300083200020c40008302c000b000022900100a200802440800908004228800089200020c), (4,0x4003200800c400023080008c10)]),
(38223097869484, [(28,0x43400802c80002302008092020024400808c0040222020085000120a0002510080141010850220212420004880401208040450002111100043040010a000242480010320003200200b000022444800908400230400084820020c)]),
(88533185481133, [(30,0x803080020c0804024801009100102300020890020222000285004020c000452000094100044c00011220044484040114000444400410c1000428003104800440c0400c800c03100080c09000250400091000224204008c0040228002088a00020c), (2,0x803200100c40)]),
(22612512098612, [(30,0x803040004c0802024800209100402300010888280214001083001020a04005200401410800502004130100049000812200104440801108200428100108800241200810300023100040c080042c00010a2008025008009081002282000890020222), (3,0x800d004003200014c40)]),
(74638169506613, [(28,0x1013200020c202003040008c08000a4800208c008022400208880012140008830040148200051004114102004841001208004450010110808043000810a002042200210308003200200b0000224400408a0200222004084a00020c)]),
(35838856567608, [(29,0x100d000403101000c2080024400028c0080222100083010020a001050400094090004901001210040482100114001044408010a00024221000c800802c04000a41000288020094001024201008c00022280020890008222040084804020c)]),
(22114940985405, [(30,0x103201000c408003080010c0820024804008c000222404008888002140020520004141001050200112408004881001211000450004111001044208010c020042810010300103101000c088002c00100a2000425010009090002308100890010212)]),
(6641375664958, [(9,0x400c201002442000510002111001043010010880084120100a40800224)]),
(111739281908672, [(10,0x2003402000890000a0a00044c0000920800444400811080404302000940008224)]),
(50628055042760, [(8,0xa440800510002120800244400111080204280020940010222)]),
(74376776043083, [(3,0x4004840401048002224)]),
(74960302389330, [(3,0x4009100201108010430)]),
(19431744875101, [(3,0x205200011208008224)])]

private def part0 : List Nat × StartCommands :=
  ([4620, 4626, 4642, 4644, 4648, 4656],[.inr [.inr [(32,0x0)], .inr [(34,0x0)], .inr [(33,0x2c000)], .inr [(33,0x0)], .inr [(32,0x2c)], .inl 31, .inl 31, .inr [(32,0x0)], .inl 31, .inl 31, .inl 31, .inr [(21,0x0)], .inr [(21,0x0)], .inr [(21,0x0)], .inr [(21,0x0)], .inr [(19,0x0)], .inr [(19,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inl 31, .inl 31, .inl 31, .inl 31, .inr [(15,0x0)], .inl 31, .inl 31, .inl 31, .inl 31, .inr [(8,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inl 31, .inl 31, .inr [(6,0x0)], .inl 31, .inl 31, .inr [], .inr [], .inr [], .inr [], .inl 31, .inl 31],
  .inr [.inr [(32,0x0)], .inr [(33,0x0)], .inr [(32,0x0)], .inl 31, .inl 31, .inr [(31,0x0)], .inl 31, .inl 31, .inr [(23,0x0)], .inr [(21,0x0)], .inr [(21,0x0)], .inr [(21,0x0)], .inr [(19,0x0)], .inr [(19,0x2c000000)], .inr [(19,0x0)], .inr [(17,0x0)], .inl 31, .inl 31, .inl 31, .inl 31, .inr [(15,0x0)], .inl 31, .inl 31, .inl 31, .inl 31, .inr [(8,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inl 31, .inl 31, .inr [(6,0x0)], .inl 31, .inl 31, .inr [], .inr [], .inr [], .inr [], .inl 31, .inl 31],
  .inr [.inr [(33,0x0)], .inr [(32,0x0)], .inr [(31,0x0)], .inr [(31,0x0)], .inr [(30,0x0)], .inr [(31,0x0)], .inr [(30,0x0)], .inr [(29,0x0)], .inr [(23,0x0)], .inr [(21,0x0)], .inr [(21,0x0)], .inr [(21,0x0)], .inr [(19,0x0)], .inr [(19,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(16,0x0)], .inr [(16,0x0)], .inr [(15,0x0)], .inr [(14,0x0)], .inr [(15,0x0)], .inr [(13,0x0)], .inr [(13,0x0)], .inr [(11,0x0)], .inr [(11,0x0)], .inr [(8,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(33,0x0)], .inr [(32,0x2c)], .inl 31, .inr [(31,0x0)], .inr [(30,0x0)], .inr [(31,0x0)], .inr [(30,0x0)], .inr [(29,0x0)], .inr [(24,0x0)], .inr [(20,0x0)], .inr [(21,0x0)], .inr [(21,0x0)], .inr [(19,0x0)], .inr [(19,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(16,0x0)], .inr [(16,0x0)], .inr [(15,0x0)], .inr [(14,0x0)], .inr [(15,0x0)], .inr [(13,0x0)], .inr [(13,0x0)], .inr [(11,0x0)], .inr [(11,0x0)], .inr [(8,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(33,0x0)], .inr [(33,0x2c)], .inr [(32,0x2c)], .inl 31, .inl 31, .inr [(30,0x0)], .inr [(31,0x0)], .inr [(29,0x0)], .inr [(29,0x0)], .inr [(28,0x0)], .inr [(23,0x0)], .inr [(19,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(18,0x0)], .inr [(18,0x0)], .inr [(18,0x0)], .inr [(16,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(14,0x0)], .inr [(13,0x0)], .inr [(14,0x0)], .inr [(12,0x0)], .inr [(12,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(32,0x0)], .inr [(32,0x2c)], .inl 31, .inl 31, .inl 31, .inr [(30,0x0)], .inr [(29,0x0)], .inr [(29,0x0)], .inr [(22,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(18,0x0)], .inr [(18,0x0)], .inr [(16,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(14,0x0)], .inr [(13,0x0)], .inr [(14,0x0)], .inr [(12,0x0)], .inr [(12,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(8,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []]])
private def part1 : List Nat × StartCommands :=
  ([4674, 4676, 4688, 4738, 4740, 4744],[.inr [.inl 31, .inl 31, .inl 31, .inr [(30,0x0)], .inr [(29,0x0)], .inr [(29,0x0)], .inr [(23,0x0)], .inr [(21,0x0)], .inr [(21,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(18,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(16,0x0)], .inr [(16,0x0)], .inr [(15,0x0)], .inr [(14,0x0)], .inr [(15,0x0)], .inr [(13,0x0)], .inr [(13,0x0)], .inr [(11,0x0)], .inr [(11,0x0)], .inr [(8,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inl 31, .inl 31, .inl 31, .inl 31, .inr [(29,0x0)], .inr [(29,0x0)], .inr [(24,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(21,0x0)], .inr [(20,0x0)], .inr [(18,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(16,0x0)], .inr [(16,0x0)], .inr [(15,0x0)], .inr [(14,0x0)], .inr [(15,0x0)], .inr [(13,0x0)], .inr [(13,0x0)], .inr [(11,0x0)], .inr [(11,0x0)], .inr [(8,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inl 31, .inl 31, .inl 31, .inl 31, .inl 31, .inr [(28,0x0)], .inr [(22,0x0)], .inr [(20,0x0)], .inr [(19,0x0)], .inr [(19,0x0)], .inr [(19,0x0)], .inr [(18,0x0)], .inr [(18,0x0)], .inr [(18,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(14,0x0)], .inr [(13,0x0)], .inr [(14,0x0)], .inr [(12,0x0)], .inr [(12,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inl 31,
  .inl 31,
  .inl 31])
private def part2 : List Nat × StartCommands :=
  ([4752, 4800, 4866, 4868, 4880, 4896],[.inl 31,
  .inr [.inl 31, .inl 31, .inl 31, .inr [(28,0x0)], .inr [(22,0x0)], .inr [(19,0x0)], .inr [(19,0x0)], .inr [(19,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(18,0x0)], .inr [(18,0x0)], .inr [(16,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(14,0x0)], .inr [(13,0x0)], .inr [(12,0x0)], .inr [(12,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inl 31,
  .inl 31,
  .inl 31,
  .inl 31])
private def part3 : List Nat × StartCommands :=
  ([5132, 5138, 5154, 5156, 5160, 5168],[.inr [.inr [(14,0x0)], .inr [(16,0x0)], .inr [(14,0x0)], .inr [(15,0x0)], .inr [(13,0x0)], .inl 31, .inl 31, .inr [(13,0x0)], .inl 31, .inl 31, .inl 31, .inr [(8,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inl 31, .inl 31, .inr [(5,0x0)], .inl 31, .inl 31, .inr [], .inr [], .inr [], .inl 31, .inl 31],
  .inr [.inr [(14,0x0)], .inr [(14,0x0)], .inr [(14,0x0)], .inl 31, .inl 31, .inr [(12,0x0)], .inl 31, .inl 31, .inr [(7,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inl 31, .inl 31, .inr [(5,0x0)], .inl 31, .inl 31, .inr [], .inr [], .inr [], .inl 31, .inl 31],
  .inr [.inr [(15,0x0)], .inr [(13,0x0)], .inr [(13,0x0)], .inr [(12,0x0)], .inr [(11,0x0)], .inr [(12,0x0)], .inr [(12,0x0)], .inr [(10,0x0)], .inr [(8,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(15,0x0)], .inr [(13,0x0)], .inl 31, .inr [(12,0x0)], .inr [(11,0x0)], .inr [(12,0x0)], .inr [(12,0x0)], .inr [(10,0x0)], .inr [(8,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(14,0x0)], .inr [(14,0x0)], .inr [(12,0x0)], .inl 31, .inl 31, .inr [(10,0x0)], .inr [(11,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(8,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(2,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(13,0x0)], .inr [(13,0x0)], .inl 31, .inl 31, .inl 31, .inr [(10,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []]])
private def part4 : List Nat × StartCommands :=
  ([5186, 5188, 5200, 5250, 5252, 5256],[.inr [.inl 31, .inl 31, .inl 31, .inr [(12,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(6,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inl 31, .inl 31, .inl 31, .inl 31, .inr [(10,0x0)], .inr [(10,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(6,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inl 31, .inl 31, .inl 31, .inl 31, .inl 31, .inr [(8,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [(3,0x0)], .inr [(2,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inl 31,
  .inl 31,
  .inl 31])
private def part5 : List Nat × StartCommands :=
  ([5264, 5312, 5378, 5380, 5392, 5408],[.inl 31,
  .inr [.inl 31, .inl 31, .inl 31, .inr [(8,0x0)], .inr [(5,0x0)], .inr [(3,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inl 31,
  .inl 31,
  .inl 31,
  .inl 31])
private def part6 : List Nat × StartCommands :=
  ([6184, 6192, 6224, 6280, 6288, 6336],[.inr [.inr [(2,0x0)], .inr [(2,0x0)], .inr [(3,0x0)], .inr [(2,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inl 31, .inr [(2,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inl 31, .inr [(2,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inl 31,
  .inl 31,
  .inr [.inl 31, .inr [(2,0x0)], .inr [], .inr [], .inr [], .inr []]])
private def part7 : List Nat × StartCommands :=
  ([6416, 6432, 7176, 7184, 7200, 7232],[.inl 31,
  .inl 31,
  .inr [],
  .inr [],
  .inr [],
  .inr []])
private def part8 : List Nat × StartCommands :=
  ([7296, 7424],[.inl 31,
  .inl 31])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check0 : checkPackedFirst [10, 20, 160, 2560, 4424] tables part0 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check1 : checkPackedFirst [10, 20, 160, 2560, 4424] tables part1 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check2 : checkPackedFirst [10, 20, 160, 2560, 4424] tables part2 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check3 : checkPackedFirst [10, 20, 160, 2560, 4424] tables part3 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check4 : checkPackedFirst [10, 20, 160, 2560, 4424] tables part4 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check5 : checkPackedFirst [10, 20, 160, 2560, 4424] tables part5 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check6 : checkPackedFirst [10, 20, 160, 2560, 4424] tables part6 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check7 : checkPackedFirst [10, 20, 160, 2560, 4424] tables part7 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check8 : checkPackedFirst [10, 20, 160, 2560, 4424] tables part8 = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec 0 3 [10, 20, 160, 2560, 4424] := by
  rw [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec]
  refine verified_parts [10, 20, 160, 2560, 4424] tables [part0, part1, part2, part3, part4, part5, part6, part7, part8] (by decide +kernel) (by decide +kernel) ?_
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

end E19InsideThirteenFourCheckedPart72

open OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5

namespace E19InsideThirteenFourCheckedPart126

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.Palette := [(29489565442048, [(30,0x202500080908100212040083000420a2800504040128010449024012201004840081208010448804111110044204010c010042840010881044148000c200042a00040a20010284900092000824410008c000422201008314001480010511200128), (7,0x200d002003080200c101002c00100a200402842100a08)]),
(42175343373446, [(30,0x823041010c080082880080a1004028200809402002480010848200a0a000852000414101004900021220080484100112000844240010a00104220400c200102c00040a402002840800a08008244200090808023040008882002142000522010144), (1,0x2d00)]),
(32687137079435, [(30,0x8002900400a10040a82000284820020c2000828201950040050800113000604903001220004448008110808042240010510003400400c212003040080a804002900040a200122840800a0a0002488008908002230200085010020c1800510004128), (4,0x83400200c400803080400c08)]),
(5381772360464, [(30,0x13400100c408003080008c088002c01000a404002500204920018212002083000820a000850800113020004a02801242000482004110a02042208010521003200800c210083044000a802002880400a100102821400908004230001085120020c)]),
(19035835917722, [(30,0x202840010920000a420080830400148001050801013010004a02001220800484006112008044241010c010042802010880044142000c208803040840b010002900200a200102824000920200244080090a000222040085000820c0008520080144), (6,0x83400100c408003080004c102002c00020a20)]),
(93611263067171, [(30,0x42482010908900212004083000920a004252002014220005040011240080488000921000448200211100104221200d020003201000c204003040200b020402a04800a40200248001091008024280008c200422880008880102142040830200148), (6,0x400b100100c101002c02000a200012842100940)]),
(53752062356518, [(30,0x80420a0010540100148001050801414110004a04001240040484100120810044200210c20004280800d002003202000c100902c00080a800022900040a200102840040a08400248100091010023040008a002021420008300041484000510400128), (10,0x2003400400c100203020020b00000a841000a0801025000029080402120010830)]),
(62298946388009, [(28,0x43400008c400803080010c100042c00020a400422820080940040212004082880015020005208001410010484001112010044400110c00043040080b001002a00200a420002880040a1200028200809100202421000850800128)]),
(41429358644139, [(24,0x2003100002c200023020010a1008028200029402002420080828200150000450404013001004a000412088004480008d000083200020c202002a00008a4008024408009080802148400520100128)]),
(353029033132, [(15,0x8c0802024810004a080012201004820021110008320a000c100042c00010a0800224840009084002300020888800128)]),
(91520024005170, [(29,0x1000d000803102000c101012c02000a20001284004892000121210008304001500010520080142100050410013002104a00011240004484040120802044800410a00043040080a40010282001092000224200208a00042220810850004148)]),
(49006594327347, [(30,0x83021000b008002900010a104002820200940800248000490880020c004082802014800025040101300080490040121000848202011200044308040d001003048000b000022a00140a10004282000890800822800408882002140800510004128), (4,0xb400020c400803080004c10)]),
(45504285153335, [(26,0x2003100080a1000128210009200012420080828000950000250800114120104a0008112080044402011080084280020d004003202000c100022884000a10004282040091010024200608880082144000831000148)]),
(111335623041209, [(25,0x20d000403101000c100023022040a40010288040090804020c0020540004142010044401011084004300040d001003200400c100202c00200a200102840080a0880024420009080102220020830008128)]),
(3599774522308, [(27,0x220c204003040008c082002880002a08080248200090810020a01005400401420040504200130020048810011100403400080c820082c02000a800202900010a10040248008091000823020008880042148000520040128)]),
(65977739152072, [(22,0x1003400080a40800248001090840020c000882800115020005080041302000448001110a0004280800c810003080010c100082c00080a4000228808009100402281000850010148)]),
(92518068323145, [(14,0x23040002a4000125000409080009480004504200130080048800092100044440200c200202840400920400230)]),
(89997651790795, [(26,0x23080008c100083020040a4010028800209404002482000908002212000254000093008004a0008122000244400091080084300040d000043080400b000022a00080a4080024400088a00022220800520040144)]),
(38887574025677, [(10,0x803400400c080102900004a2080012200102840800a080202280100830010148)]),
(30313079360592, [(14,0x13020008b002002900008520100121020044810011100044281000a0820023080008a04002220400832000148)]),
(74578682128730, [(6,0x10014102004c020012820002880100a12000228)]),
(81227600144989, [(6,0x22900008a2002014104004a02000a1080020c)]),
(44554201992292, [(3,0x40c200402c00008230)]),
(48387273217258, [(9,0x1000c20000942001050400113020004280040a80040228002085100020c)]),
(22891726968942, [(4,0x40034000044440020a10080228)]),
(45908130893047, [(3,0x800c20000a120200228)])]

private def part0 : List Nat × StartCommands :=
  ([4392, 4420, 4424, 4620, 4628, 4642],[.inr [.inr [(36,0x14000000000000000000000000000000000000)], .inr [(34,0x0)], .inr [(34,0x14000000000000000000000000)], .inr [(34,0x14000000000000000000000000)], .inr [(33,0x14000000000000000000000000000)], .inr [(31,0x14000000000000000)], .inr [(30,0x14000000000000)], .inr [(29,0x14000000000000000)], .inr [(29,0x14000000)], .inr [(28,0x14000)], .inr [(28,0x14000000)], .inr [(28,0x14000000)], .inr [(28,0x14000000)], .inr [(27,0x14014014000)], .inr [(26,0x14)], .inr [(24,0x14)], .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inr [(8,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inl 7, .inl 7, .inl 7, .inl 7, .inl 7],
  .inr [.inr [(36,0x0)], .inr [(38,0x14000000000000000000000000000000)], .inl 863, .inr [(31,0x14014014000000000000000)], .inr [(33,0x14000000000000000000000)], .inl 863, .inl 863, .inr [(31,0x14000000)], .inl 863, .inr [(29,0x14000)], .inr [(30,0x14000000)], .inl 863, .inl 863, .inr [(26,0x14)], .inl 863, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inr [(6,0x0)], .inr [(8,0x0)], .inl 863, .inr [(6,0x0)], .inl 863, .inr [(4,0x0)], .inr [(4,0x0)], .inl 863, .inl 863, .inr [(4,0x0)], .inl 7, .inl 7, .inl 7, .inl 7, .inl 7],
  .inr [.inr [(34,0x0)], .inr [(34,0x14000000000000000000000000)], .inr [(32,0x14000000000000000000)], .inr [(31,0x14014000000000000000000000)], .inr [(31,0x14000000000000000000000)], .inr [(32,0x14000000000000000000)], .inr [(31,0x14000000000000000)], .inr [(29,0x14000000)], .inr [(28,0x14000)], .inr [(28,0x14000000)], .inr [(28,0x14000000)], .inr [(27,0x14000)], .inr [(28,0x14000000)], .inr [(26,0x14)], .inr [(24,0x14014)], .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inl 7, .inl 7, .inl 7, .inl 7, .inl 7],
  .inr [.inr [(33,0x0)], .inr [(32,0x0)], .inr [(33,0x0)], .inr [(33,0x0)], .inr [(32,0x0)], .inr [(31,0x0)], .inr [(31,0x0)], .inr [(28,0x0)], .inr [(28,0x0)], .inr [(25,0x0)], .inr [(23,0x0)], .inr [(20,0x0)], .inr [(22,0x0)], .inr [(21,0x0)], .inr [(20,0x0)], .inr [(18,0x0)], .inr [(19,0x0)], .inr [(18,0x0)], .inr [(17,0x0)], .inr [(18,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(14,0x0)], .inr [(12,0x0)], .inr [(12,0x0)], .inr [(12,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(35,0x14000000000000000)], .inr [(32,0x14000000000000)], .inr [(34,0x14000000000000)], .inr [(31,0x14000000000)], .inr [(34,0x14000000000)], .inr [(32,0x14000000)], .inr [(32,0x14000000)], .inr [(32,0x14000000)], .inr [(28,0x14)], .inr [(28,0x14)], .inr [(28,0x14)], .inl 7, .inr [(23,0x0)], .inr [(20,0x0)], .inr [(22,0x0)], .inr [(21,0x0)], .inr [(20,0x0)], .inr [(18,0x0)], .inr [(19,0x0)], .inr [(18,0x0)], .inr [(17,0x0)], .inr [(18,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(14,0x0)], .inr [(12,0x0)], .inr [(12,0x0)], .inr [(12,0x0)], .inr [(6,0x0)], .inr [(9,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(33,0x14000000000)], .inr [(31,0x14000000000)], .inr [(33,0x14000000)], .inr [(32,0x14000000)], .inr [(33,0x14000000000)], .inr [(32,0x14000000)], .inr [(30,0x14)], .inr [(28,0x14)], .inr [(28,0x14014)], .inl 7, .inl 7, .inr [(20,0x0)], .inr [(22,0x0)], .inr [(21,0x0)], .inr [(20,0x0)], .inr [(18,0x0)], .inr [(19,0x0)], .inr [(18,0x0)], .inr [(17,0x0)], .inr [(18,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(14,0x0)], .inr [(12,0x0)], .inr [(12,0x0)], .inr [(12,0x0)], .inr [(7,0x0)], .inr [(9,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []]])
private def part1 : List Nat × StartCommands :=
  ([4648, 4656, 4674, 4676, 4680, 4738],[.inr [.inr [(31,0x14014000000000)], .inr [(30,0x14014000000)], .inr [(31,0x14014014000000)], .inr [(30,0x14014014000)], .inr [(30,0x14014000000)], .inr [(29,0x14014000)], .inr [(28,0x14014)], .inr [(26,0x14014)], .inl 7, .inl 7, .inl 7, .inr [(20,0x0)], .inr [(19,0x0)], .inr [(18,0x0)], .inr [(16,0x0)], .inr [(17,0x0)], .inr [(16,0x0)], .inr [(15,0x0)], .inr [(16,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(12,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(8,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(32,0x14000000000000)], .inr [(31,0x14000000000)], .inr [(29,0x14000000000)], .inr [(32,0x14000000000)], .inr [(31,0x14000000)], .inr [(30,0x14000000)], .inr [(30,0x14014000000)], .inr [(28,0x14)], .inr [(26,0x14)], .inr [(26,0x14)], .inl 7, .inl 7, .inl 7, .inl 7, .inr [(19,0x0)], .inr [(18,0x0)], .inr [(16,0x0)], .inr [(17,0x0)], .inr [(16,0x0)], .inr [(15,0x0)], .inr [(16,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(12,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(33,0x14000000)], .inr [(32,0x14000000)], .inr [(33,0x14000000000)], .inr [(32,0x14000000014000000)], .inr [(30,0x14)], .inr [(28,0x14)], .inr [(28,0x14)], .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inr [(20,0x0)], .inr [(18,0x0)], .inr [(19,0x0)], .inr [(18,0x0)], .inr [(17,0x0)], .inr [(18,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(14,0x0)], .inr [(12,0x0)], .inr [(12,0x0)], .inr [(12,0x0)], .inr [(6,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(33,0x14000000)], .inr [(31,0x14000)], .inr [(32,0x14000000)], .inr [(31,0x14000)], .inr [(28,0x14)], .inr [(28,0x14014)], .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inr [(18,0x0)], .inr [(19,0x0)], .inr [(18,0x0)], .inr [(17,0x0)], .inr [(18,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(14,0x0)], .inr [(12,0x0)], .inr [(12,0x0)], .inr [(12,0x0)], .inr [(6,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(31,0x14000000)], .inr [(30,0x14000)], .inr [(30,0x14000000)], .inr [(29,0x14000)], .inr [(28,0x14)], .inr [(26,0x14014)], .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inr [(17,0x0)], .inr [(16,0x0)], .inr [(15,0x0)], .inr [(16,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(12,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(31,0x14)], .inr [(29,0x14000000000000000014)], .inr [(29,0x14)], .inr [(29,0x14)], .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inr [(19,0x0)], .inr [(18,0x0)], .inr [(19,0x0)], .inr [(18,0x0)], .inr [(18,0x0)], .inr [(15,0x0)], .inr [(13,0x0)], .inr [(13,0x0)], .inr [(13,0x0)], .inr [(7,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []]])
private def part2 : List Nat × StartCommands :=
  ([4740, 4744, 4752, 4768, 4800, 4868],[.inr [.inr [(29,0x14)], .inr [(29,0x14)], .inr [(29,0x14)], .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inr [(18,0x0)], .inr [(19,0x0)], .inr [(18,0x0)], .inr [(18,0x0)], .inr [(15,0x0)], .inr [(13,0x0)], .inr [(13,0x0)], .inr [(13,0x0)], .inr [(7,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(30,0x14)], .inr [(28,0x14)], .inr [(28,0x14)], .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inr [(18,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(14,0x0)], .inr [(12,0x0)], .inr [(12,0x0)], .inr [(12,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(30,0x14)], .inr [(28,0x14)], .inr [(28,0x14014)], .inr [(28,0x14)], .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inr [(17,0x0)], .inr [(17,0x0)], .inr [(14,0x0)], .inr [(12,0x0)], .inr [(12,0x0)], .inr [(12,0x0)], .inr [(6,0x0)], .inr [(9,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(30,0x14)], .inr [(28,0x14)], .inr [(28,0x14)], .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inr [(17,0x0)], .inr [(14,0x0)], .inr [(12,0x0)], .inr [(12,0x0)], .inr [(12,0x0)], .inr [(7,0x0)], .inr [(9,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(30,0x14)], .inr [(28,0x14)], .inr [(28,0x14014)], .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inr [(14,0x0)], .inr [(12,0x0)], .inr [(12,0x0)], .inr [(12,0x0)], .inr [(6,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inr [(12,0x0)], .inr [(12,0x0)], .inr [(12,0x0)], .inr [(6,0x0)], .inr [(8,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []]])
private def part3 : List Nat × StartCommands :=
  ([4872, 4896, 4928, 5132, 5140, 5154],[.inr [.inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inr [(10,0x0)], .inr [(10,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inr [(10,0x0)], .inr [(6,0x0)], .inr [(8,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inr [(4,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inl 7,
  .inl 7,
  .inl 7])
private def part4 : List Nat × StartCommands :=
  ([5160, 5168, 5186, 5188, 5192, 5250],[.inl 7,
  .inl 7,
  .inl 7,
  .inl 7,
  .inl 7,
  .inl 7])
private def part5 : List Nat × StartCommands :=
  ([5252, 5256, 5264, 5280, 5312, 5380],[.inl 7,
  .inl 7,
  .inl 7,
  .inl 7,
  .inl 7,
  .inl 7])
private def part6 : List Nat × StartCommands :=
  ([5384, 5408, 5440, 6184, 6192, 6216],[.inl 7,
  .inl 7,
  .inl 7,
  .inr [.inr [(2,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inl 7, .inl 7, .inl 7],
  .inr [.inr [(2,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inl 7, .inl 7, .inl 7],
  .inr [.inr [(2,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inl 7, .inl 7, .inl 7]])
private def part7 : List Nat × StartCommands :=
  ([6408, 6432, 6464, 6664, 6672, 6688],[.inr [.inr [(2,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inl 7, .inl 7, .inl 7],
  .inr [.inr [(2,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inl 7, .inl 7, .inl 7],
  .inr [.inr [(2,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inl 7, .inl 7, .inl 7],
  .inr [.inr [], .inr [], .inr [], .inr []],
  .inr [.inl 7, .inr [], .inr [], .inr []],
  .inr [.inl 7, .inl 7, .inr [], .inr []]])
private def part8 : List Nat × StartCommands :=
  ([6720, 6912, 7176, 7184, 7200, 7232],[.inr [.inl 7, .inl 7, .inl 7, .inr []],
  .inr [.inl 7, .inl 7, .inl 7, .inl 7],
  .inl 7,
  .inl 7,
  .inl 7,
  .inl 7])
private def part9 : List Nat × StartCommands :=
  ([7424],[.inl 7])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check0 : checkPackedFirst [10, 36, 80, 2176, 4370] tables part0 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check1 : checkPackedFirst [10, 36, 80, 2176, 4370] tables part1 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check2 : checkPackedFirst [10, 36, 80, 2176, 4370] tables part2 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check3 : checkPackedFirst [10, 36, 80, 2176, 4370] tables part3 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check4 : checkPackedFirst [10, 36, 80, 2176, 4370] tables part4 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check5 : checkPackedFirst [10, 36, 80, 2176, 4370] tables part5 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check6 : checkPackedFirst [10, 36, 80, 2176, 4370] tables part6 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check7 : checkPackedFirst [10, 36, 80, 2176, 4370] tables part7 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check8 : checkPackedFirst [10, 36, 80, 2176, 4370] tables part8 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check9 : checkPackedFirst [10, 36, 80, 2176, 4370] tables part9 = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec 0 3 [10, 36, 80, 2176, 4370] := by
  rw [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec]
  refine verified_parts [10, 36, 80, 2176, 4370] tables [part0, part1, part2, part3, part4, part5, part6, part7, part8, part9] (by decide +kernel) (by decide +kernel) ?_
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

end E19InsideThirteenFourCheckedPart126

open OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5

namespace E19InsideThirteenFourCheckedPart147

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.Palette := []

private def part0 : List Nat × StartCommands :=
  ([7176, 7184, 7200, 7232],[.inl 7,
  .inl 7,
  .inl 7,
  .inl 7])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check0 : checkPackedFirst [10, 36, 80, 2176, 6912] tables part0 = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec 0 3 [10, 36, 80, 2176, 6912] := by
  rw [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec]
  refine verified_parts [10, 36, 80, 2176, 6912] tables [part0] (by decide +kernel) (by decide +kernel) ?_
  intro part hm
  obtain rfl := List.mem_singleton.mp hm
  exact check0

end E19InsideThirteenFourCheckedPart147

open OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5

namespace E19InsideThirteenFourCheckedPart171

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.Palette := [(97554059663360, [(3,0x10c400402822000910)]),
(40889082962209, [(3,0x2000c400042840040908)])]

private def part0 : List Nat × StartCommands :=
  ([6408, 6416, 6664, 6672, 6720, 6912],[.inr [.inr [(1,0x0)], .inl 867, .inl 7, .inl 7],
  .inr [.inr [(1,0x0)], .inr [(1,0x14)], .inl 7, .inl 7],
  .inr [.inr [], .inr [], .inr []],
  .inr [.inl 7, .inr [], .inr []],
  .inr [.inl 7, .inl 7, .inr []],
  .inr [.inl 7, .inl 7, .inl 7]])
private def part1 : List Nat × StartCommands :=
  ([7176, 7184, 7232, 7424],[.inl 7,
  .inl 7,
  .inl 7,
  .inl 7])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check0 : checkPackedFirst [10, 36, 144, 320, 6304] tables part0 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check1 : checkPackedFirst [10, 36, 144, 320, 6304] tables part1 = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec 0 3 [10, 36, 144, 320, 6304] := by
  rw [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec]
  refine verified_parts [10, 36, 144, 320, 6304] tables [part0, part1] (by decide +kernel) (by decide +kernel) ?_
  intro part hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl
  · exact check0
  · exact check1

end E19InsideThirteenFourCheckedPart171

open OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5

namespace E19InsideThirteenFourCheckedPart236

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.Palette := [(110200590505984, [(30,0x840282001092002024210008c0010228000484810020c000852004014209005040021280020488408120801044444411081004284001088004414401104810040c0020b014102840040a0840024800209104002300010889000214218084804020c), (4,0x803040040a800082900100a20)]),
(38818487567747, [(30,0x3248040890800822800908881002120004830000948000450810014108004c04001280010482100111000244202010c0088428020108a00841200310302002c02020a800082880008a11000248001091010024220008c0600222080085004020c), (7,0x8d002003100200c208002900800a200042840400a08)]),
(59120687436804, [(30,0x423001008a0100222012084810020c1002828008948020050800414110804880011210002482001111080044200090c0020428008108804041402010328002c00040a80080284080092000824400408c0008228120088800221410a084a04020c), (8,0x1003100020c200023040002c080012a00004a408082840022908)]),
(45646301418248, [(30,0x4002a00008a401002840400a0840023018408a0040212000883001020a1000520080142100050400412804004881901210a0044200210c0010428004108820041401210302002a08000a10040282400891000824202008c00222284000852000212), (3,0x20d002003100020c20)]),
(26819186133513, [(30,0x22880008a10002282008092008024200808a0080222004084810020c008082801014105405022201301100484500120808044820010c010042810110888004141000b000402a00200a10004282010091004024260008c0840214010084808020c), (5,0x800d000013080002c080012a01000a40)]),
(67759837398411, [(30,0x80024220008a0800222280083080020a0080520100142200050400094080c04a020012200404840011120020442020108a000414200104802040c8000b000102880008a10200282800092080024480009080022300100888800214001084810020c), (7,0x20d000013100200c200042a02000a40000a820800920)]),
(36559622791457, [(30,0x2003100800c082002880010a10001282010092011024200408c0008228000484804420a0200508004140800844820011080044300081088100414040104820040c0400b001002880410a10100282100092100024220808a2800222004084802020c), (2,0x8043402000c80)]),
(80010946944163, [(30,0xa0023000808a0800222020084801020c0004828010148008050880814108004c00201220004482002112000844400211081004300041088100414200104a00040c0200b004402a02000a20020282080092008024280008c20002280400889000214), (6,0x2003400804c800803080020c080022820010920)]),
(61749301741093, [(29,0x20d001003100004c080042a00804a10001248000a8c0004222008082801014100024a04001220020484010112020044200110a00104141000b004002a08000a200202841000a08010248004091000423020008a0010222200084801020c)]),
(64678459157542, [(30,0xa841000a084002480002908030230001083000420a0400520024142201050400414090004c04001280040484500120800843080010a040040c0040b000202a00840a200102840040a08400248100091200024240008a0020214020084880020c), (4,0x2003403000c801003040080c08)]),
(27217635977385, [(25,0x200d000023100040c200803022000a800102880020888800142004050400213000404820021108004430008105002041200090320082888000a10040282008092002024400809082002280008888400214)]),
(41851003045036, [(30,0x200b200040c100023020100a800102900080a100202481000908020230000483020120a020050408094090004a0800122000844440010a0080414040104a00040c0010b002002a00010a20004282080092000224210008c0040222200085004020c), (1,0x10d00)]),
(62829904068910, [(28,0x1003400100c800403082000c081002900004a1010028202008c0040228040088810021210008280011420c005020021280040484002112001044402010c008042808010502004120008a100802440800888800214100084801020c)]),
(46492557611696, [(30,0x4003082010c101002900004a10400282008092000124200048c0000a121000520002141000450200093000404a001012200024841001120020444008110900043000410300402a00100a200082840040a0a000244020090800223001008a0800212)]),
(39248966026035, [(17,0x20c804002a02000a40080222200083002014808005020401220100484004112004044200110480022a00040a1008024800208c0008228)]),
(4593646034100, [(26,0x4003200004c4008030400809200042420810888800212000282820214080104c00021280008448004111020044208010a0002422800104802040c0010b020002a00040a08800244400090a0002288000888008214)]),
(46443856593461, [(26,0x13200004c402013040008c080202a00104a2000424200048c00401480080508040141008050200113000204a00801210400482004112020044480010482002c00200a200802820008910004230004084a00020c)]),
(10045035190327, [(6,0x8030410008a000811220004220008a20200242)]),
(66742085868344, [(8,0x8003100004a200022300200520004121040044208010a0002422)]),
(48125721055417, [(12,0x23200800c10a002900042a20020228010088808014800044c000091200404220800908002214)]),
(75541294916544, [(3,0x2c800022900004212)]),
(47849208384200, [(11,0x400d000043200400c400803042000a20010122001048400111080204280401048002248)]),
(94839363930953, [(7,0x2c1020028820008a0080140880048840010c0010242)])]

private def part0 : List Nat × StartCommands :=
  ([4620, 4626, 4628, 4642, 4648, 4656],[.inr [.inr [(35,0x0)], .inr [(34,0x0)], .inr [(34,0x0)], .inr [(34,0x0)], .inr [(33,0x0)], .inr [(31,0x0)], .inr [(31,0x0)], .inr [(27,0x0)], .inr [(28,0x0)], .inr [(24,0x0)], .inr [(22,0x0)], .inr [(25,0x0)], .inr [(23,0x0)], .inr [(23,0x0)], .inr [(21,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(18,0x0)], .inr [(18,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(8,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(34,0x0)], .inr [(35,0x0)], .inr [(33,0x0)], .inr [(33,0x0)], .inr [(31,0x0)], .inr [(31,0x0)], .inr [(31,0x0)], .inr [(25,0x0)], .inr [(28,0x0)], .inr [(24,0x0)], .inr [(22,0x0)], .inr [(25,0x0)], .inr [(23,0x0)], .inr [(23,0x0)], .inr [(21,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(18,0x0)], .inr [(18,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(7,0x0)], .inr [(11,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(36,0x0)], .inr [(34,0x0)], .inr [(35,0x0)], .inr [(33,0x0)], .inr [(33,0x0)], .inr [(31,0x0)], .inr [(31,0x0)], .inr [(31,0x0)], .inr [(26,0x0)], .inr [(27,0x0)], .inr [(24,0x0)], .inr [(22,0x0)], .inr [(25,0x0)], .inr [(23,0x0)], .inr [(23,0x0)], .inr [(21,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(18,0x0)], .inr [(18,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(7,0x0)], .inr [(11,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(34,0x0)], .inr [(32,0x0)], .inr [(33,0x0)], .inr [(31,0x0)], .inr [(31,0x0)], .inr [(25,0x0)], .inr [(27,0x0)], .inr [(27,0x0)], .inr [(22,0x0)], .inr [(25,0x0)], .inr [(23,0x0)], .inr [(23,0x0)], .inr [(21,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(18,0x0)], .inr [(18,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(8,0x0)], .inr [(11,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(32,0x0)], .inr [(32,0x0)], .inr [(31,0x0)], .inr [(31,0x0)], .inr [(29,0x0)], .inr [(24,0x0)], .inr [(24,0x0)], .inr [(25,0x0)], .inr [(22,0x0)], .inr [(23,0x0)], .inr [(21,0x0)], .inr [(21,0x0)], .inr [(19,0x0)], .inr [(18,0x0)], .inr [(18,0x0)], .inr [(16,0x0)], .inr [(16,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(13,0x0)], .inr [(13,0x0)], .inr [(10,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(33,0x0)], .inr [(33,0x0)], .inr [(31,0x0)], .inr [(31,0x0)], .inr [(31,0x0)], .inr [(29,0x0)], .inr [(29,0x0)], .inr [(23,0x0)], .inr [(25,0x0)], .inr [(26,0x0)], .inr [(22,0x0)], .inr [(20,0x0)], .inr [(21,0x0)], .inr [(21,0x0)], .inr [(19,0x0)], .inr [(18,0x0)], .inr [(18,0x0)], .inr [(16,0x0)], .inr [(16,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(13,0x0)], .inr [(13,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []]])
private def part1 : List Nat × StartCommands :=
  ([4674, 4676, 4680, 4738, 4740, 4744],[.inr [.inr [(33,0x0)], .inr [(31,0x0)], .inr [(31,0x0)], .inr [(25,0x0)], .inr [(27,0x0)], .inr [(27,0x0)], .inr [(24,0x0)], .inr [(21,0x0)], .inr [(24,0x0)], .inr [(23,0x0)], .inr [(21,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(18,0x0)], .inr [(18,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(7,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(33,0x0)], .inr [(31,0x0)], .inr [(31,0x0)], .inr [(26,0x0)], .inr [(26,0x0)], .inr [(28,0x0)], .inr [(23,0x0)], .inr [(21,0x0)], .inr [(24,0x0)], .inr [(23,0x0)], .inr [(21,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(18,0x0)], .inr [(18,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(7,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(31,0x0)], .inr [(31,0x0)], .inr [(29,0x0)], .inr [(24,0x0)], .inr [(24,0x0)], .inr [(25,0x0)], .inr [(21,0x0)], .inr [(20,0x0)], .inr [(22,0x0)], .inr [(21,0x0)], .inr [(21,0x0)], .inr [(18,0x0)], .inr [(18,0x0)], .inr [(16,0x0)], .inr [(16,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(13,0x0)], .inr [(13,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(25,0x0)], .inr [(27,0x0)], .inr [(27,0x0)], .inr [(24,0x0)], .inr [(21,0x0)], .inr [(24,0x0)], .inr [(23,0x0)], .inr [(22,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(18,0x0)], .inr [(18,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(7,0x0)], .inr [(10,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(26,0x0)], .inr [(26,0x0)], .inr [(28,0x0)], .inr [(23,0x0)], .inr [(21,0x0)], .inr [(24,0x0)], .inr [(22,0x0)], .inr [(23,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(18,0x0)], .inr [(18,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(7,0x0)], .inr [(10,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(24,0x0)], .inr [(24,0x0)], .inr [(25,0x0)], .inr [(21,0x0)], .inr [(20,0x0)], .inr [(22,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(19,0x0)], .inr [(18,0x0)], .inr [(18,0x0)], .inr [(16,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(13,0x0)], .inr [(13,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []]])
private def part2 : List Nat × StartCommands :=
  ([4768, 4800, 5132, 5138, 5140, 5154],[.inr [.inr [(23,0x0)], .inr [(24,0x0)], .inr [(25,0x0)], .inr [(22,0x0)], .inr [(20,0x0)], .inr [(23,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(18,0x0)], .inr [(18,0x0)], .inr [(18,0x0)], .inr [(16,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(13,0x0)], .inr [(13,0x0)], .inr [(7,0x0)], .inr [(10,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(23,0x0)], .inr [(24,0x0)], .inr [(25,0x0)], .inr [(21,0x0)], .inr [(19,0x0)], .inr [(22,0x0)], .inr [(21,0x0)], .inr [(21,0x0)], .inr [(19,0x0)], .inr [(18,0x0)], .inr [(18,0x0)], .inr [(16,0x0)], .inr [(16,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(13,0x0)], .inr [(13,0x0)], .inr [(5,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(20,0x0)], .inr [(18,0x0)], .inr [(19,0x0)], .inr [(19,0x0)], .inr [(18,0x0)], .inr [(16,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(8,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(19,0x0)], .inr [(21,0x0)], .inr [(19,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(18,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(7,0x0)], .inr [(11,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(21,0x0)], .inr [(19,0x0)], .inr [(21,0x0)], .inr [(19,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(18,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(7,0x0)], .inr [(11,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(19,0x0)], .inr [(17,0x0)], .inr [(18,0x0)], .inr [(16,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(8,0x0)], .inr [(11,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []]])
private def part3 : List Nat × StartCommands :=
  ([5160, 5168, 5186, 5188, 5192, 5250],[.inr [.inr [(17,0x0)], .inr [(17,0x0)], .inr [(16,0x0)], .inr [(16,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(10,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(19,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(16,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(13,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(7,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(7,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(13,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(7,0x0)], .inr [(10,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []]])
private def part4 : List Nat × StartCommands :=
  ([5252, 5256, 5280, 5312, 5378, 5380],[.inr [.inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(7,0x0)], .inr [(10,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(15,0x0)], .inr [(15,0x0)], .inr [(13,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(15,0x0)], .inr [(15,0x0)], .inr [(13,0x0)], .inr [(7,0x0)], .inr [(10,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(15,0x0)], .inr [(15,0x0)], .inr [(13,0x0)], .inr [(13,0x0)], .inr [(5,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(7,0x0)], .inr [(10,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(7,0x0)], .inr [(10,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []]])
private def part5 : List Nat × StartCommands :=
  ([5384, 5408, 6184, 6192, 6216, 6280],[.inr [.inr [(7,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(7,0x0)], .inr [(10,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []]])
private def part6 : List Nat × StartCommands :=
  ([6304, 6336, 6408, 6432, 6664, 6672],[.inr [.inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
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
private theorem check0 : checkPackedFirst [10, 36, 144, 768, 4432] tables part0 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check1 : checkPackedFirst [10, 36, 144, 768, 4432] tables part1 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check2 : checkPackedFirst [10, 36, 144, 768, 4432] tables part2 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check3 : checkPackedFirst [10, 36, 144, 768, 4432] tables part3 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check4 : checkPackedFirst [10, 36, 144, 768, 4432] tables part4 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check5 : checkPackedFirst [10, 36, 144, 768, 4432] tables part5 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check6 : checkPackedFirst [10, 36, 144, 768, 4432] tables part6 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check7 : checkPackedFirst [10, 36, 144, 768, 4432] tables part7 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check8 : checkPackedFirst [10, 36, 144, 768, 4432] tables part8 = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec 0 3 [10, 36, 144, 768, 4432] := by
  rw [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec]
  refine verified_parts [10, 36, 144, 768, 4432] tables [part0, part1, part2, part3, part4, part5, part6, part7, part8] (by decide +kernel) (by decide +kernel) ?_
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

end E19InsideThirteenFourCheckedPart236

open OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5

namespace E19InsideThirteenFourCheckedPart245

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.Palette := [(83812311996416, [(28,0x803040040a800402880008a10008250001092080024400809088102280004888002214040083000415001405200401420900504008122002048220011420104440441108100428001105000441284010320042a00040a10010282)]),
(97676719392131, [(28,0x23400800c400803080080a802002880010a10008250000892010224200208a0024222010085000120c0100540000948200051010014110004a01001210010482800114000244202210a0080422802104800440c0020a80002284)]),
(76712873481220, [(30,0x1003100020c200023040002c080112a02020a10048250010090800423001008a0010222001085010020c00028280801480012510020142001050442012200044840009208400450001111080044200810a0020422010105008040c0040a80080284)]),
(28607990442760, [(30,0x83080100c100083021000a800402840008940010248090091004024210088c0610228100088800220c100054040014811005100c01420140504400140840048809012101004820101110200442004108830041404010302002a08000a10140282), (2,0x403400800c40)]),
(2324701981578, [(26,0x803202000c408003042008c080902a00040a20200284004092002024402808c00902280010828040148020051000614100204c0000928002048800812088004500801110400414002104900040c1100a80040282)]),
(67759837683083, [(27,0x20d000013100200c200803020010a80800284200091080024220008880102140800830200150040050800094080404a02001220040484400114002044202010a0080422800105080041280810300102a00008a10200282)]),
(105644043049486, [(25,0xa00d002003200840c404003040808c080012a00040a200102840200908020228004283002020a002852002014202004a00041208240450002111002043000090a100041440010490102a04000a11000282)]),
(70498412674200, [(27,0x100c800103100200c20000b040010a20020250008092001024400048c001022800208888002140004830080148240051000414208004c01001280002488010111004044212010c041042802010500402a00600a12000282)]),
(71176872057247, [(26,0x4003100040c201003040008a800402880400a100202500102908000a2800048880082140040830008148002051080014204005040221300400488001121000844400410a020041280010308002a02000a10020282)]),
(76657291142560, [(15,0x4c20010250008091004024200208c0800214001082800214210204a00041108010428080104810040c0080a10002282)]),
(71215206237347, [(27,0x1004c80000b100020c080202880800940024248001091000424208008c0020228080088801020c000482802014200205040201220002484001120800844404010c0010422040105001041280010300402a00008a10020282)]),
(105729766852133, [(19,0x20d001003100010a800012840004920008244000a8c001020a01005020009281000488208121020044200110a000242200410504002a00080a10400282)]),
(82831140019238, [(26,0x2003403000c801003040080c080022a00002a104002500102908020230004085000420a020051000414101105020021280400482800114010044208010c0080428010105010041201010300202a00040a10010282)]),
(10746587650345, [(19,0x200d000803020020a80020250040085000120c0040828800150002051080014200084c0000922001048400110c0010422008105040041200090300022a0)]),
(77035341587628, [(21,0x800c800103040080a1040025000809202002441000908000a30000482810815002085024001280020482010114000844440010a0080414040104a00040c0040a10004282)]),
(23797241184558, [(24,0x403400100c800403042000c081002a00010a20001284004091002024202008c0100222004085000214404005020021280040484080114001044402010c008042820010882004140008a10002282)]),
(46355118756528, [(14,0x1284100091000124200048c000420c001054000114084004880009210020450008110a0004300020a10010282)]),
(8953574298162, [(21,0x1000d00000b200002c408003040100a2010028400089200012440800908040228100088800421408008280081500100502100130008048880011400104282000a80008284)]),
(58455522378547, [(9,0x20c0880028804008c0000a28020088801015000084820101108004430)]),
(41934140932661, [(10,0x13200008c08000a880002920010230000485000220c0080502100128000840c)]),
(31558918003512, [(4,0x400288080094000420c0002502)]),
(56715118796985, [(18,0x83400002c200023020020a80000a880010a100042440200908020228010088804020c002050400814088004c001010880024140040a10220282)]),
(9020841436096, [(8,0xb200400a80020248001090802015000205040009300040430)]),
(3855858567880, [(7,0x10c80080304020092004020c00045400401300008422)]),
(22579533892171, [(3,0x8502000930000440c)]),
(8839951628370, [(4,0x828400205024001300010430)]),
(24298048863059, [(5,0x2a1010024810008a00041408800430)]),
(82861831498333, [(3,0x200c400009408020430)]),
(111950606539878, [(3,0x10c400401210400430)]),
(75428386264298, [(3,0x80094008014080044c0)]),
(90393425853050, [(3,0x10009200401500020430)])]

private def part0 : List Nat × StartCommands :=
  ([4738, 4740, 4768, 5132, 5138, 5140],[.inr [.inr [(28,0x0)], .inr [(27,0x0)], .inr [(27,0x0)], .inr [(26,0x0)], .inr [(24,0x0)], .inr [(24,0x0)], .inr [(24,0x0)], .inr [(23,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(29,0x0)], .inr [(26,0x0)], .inr [(28,0x0)], .inr [(25,0x0)], .inr [(24,0x0)], .inr [(24,0x0)], .inr [(23,0x0)], .inr [(24,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(26,0x0)], .inr [(24,0x0)], .inr [(25,0x0)], .inr [(24,0x0)], .inr [(23,0x0)], .inr [(23,0x0)], .inr [(21,0x0)], .inr [(21,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(18,0x0)], .inr [(18,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(13,0x0)], .inr [(13,0x0)], .inr [(13,0x0)], .inr [(13,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(21,0x0)], .inr [(21,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(19,0x0)], .inr [(20,0x0)], .inr [(18,0x0)], .inr [(18,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(10,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(20,0x0)], .inr [(21,0x0)], .inr [(20,0x0)], .inr [(18,0x0)], .inr [(18,0x0)], .inr [(18,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(21,0x0)], .inr [(20,0x0)], .inr [(21,0x0)], .inr [(20,0x0)], .inr [(18,0x0)], .inr [(18,0x0)], .inr [(18,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []]])
private def part1 : List Nat × StartCommands :=
  ([5154, 5160, 5168, 5186, 5188, 5200],[.inr [.inr [(20,0x0)], .inr [(19,0x0)], .inr [(20,0x0)], .inr [(18,0x0)], .inr [(18,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(18,0x0)], .inr [(18,0x0)], .inr [(17,0x0)], .inr [(18,0x0)], .inr [(18,0x0)], .inr [(16,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(13,0x0)], .inr [(13,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(19,0x0)], .inr [(19,0x0)], .inr [(18,0x0)], .inr [(18,0x0)], .inr [(16,0x0)], .inr [(16,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(13,0x0)], .inr [(13,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(20,0x0)], .inr [(18,0x0)], .inr [(18,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(10,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(9,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(7,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(20,0x0)], .inr [(18,0x0)], .inr [(18,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(10,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(9,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(7,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(18,0x0)], .inr [(18,0x0)], .inr [(16,0x0)], .inr [(16,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(13,0x0)], .inr [(13,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(8,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []]])
private def part2 : List Nat × StartCommands :=
  ([5250, 5252, 5256, 5280, 5312, 5378],[.inr [.inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(15,0x0)], .inr [(15,0x0)], .inr [(13,0x0)], .inr [(13,0x0)], .inr [(13,0x0)], .inr [(9,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(15,0x0)], .inr [(15,0x0)], .inr [(13,0x0)], .inr [(13,0x0)], .inr [(13,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(15,0x0)], .inr [(15,0x0)], .inr [(13,0x0)], .inr [(13,0x0)], .inr [(13,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(6,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(9,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []]])
private def part3 : List Nat × StartCommands :=
  ([5380, 5384, 5392, 5408, 5440, 6184],[.inr [.inr [(9,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(9,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(7,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(9,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(7,0x0)], .inr [(6,0x0)], .inr [(9,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(8,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []]])
private def part4 : List Nat × StartCommands :=
  ([6192, 6224, 6280, 6304, 6336, 6408],[.inr [.inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(4,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(3,0x0)], .inr [(2,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []]])
private def part5 : List Nat × StartCommands :=
  ([6416, 6432, 6464, 6672, 6688, 6784],[.inr [.inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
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
private theorem check0 : checkPackedFirst [10, 36, 144, 768, 4680] tables part0 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check1 : checkPackedFirst [10, 36, 144, 768, 4680] tables part1 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check2 : checkPackedFirst [10, 36, 144, 768, 4680] tables part2 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check3 : checkPackedFirst [10, 36, 144, 768, 4680] tables part3 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check4 : checkPackedFirst [10, 36, 144, 768, 4680] tables part4 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check5 : checkPackedFirst [10, 36, 144, 768, 4680] tables part5 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check6 : checkPackedFirst [10, 36, 144, 768, 4680] tables part6 = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec 0 3 [10, 36, 144, 768, 4680] := by
  rw [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec]
  refine verified_parts [10, 36, 144, 768, 4680] tables [part0, part1, part2, part3, part4, part5, part6] (by decide +kernel) (by decide +kernel) ?_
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

end E19InsideThirteenFourCheckedPart245

open OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5

namespace E19InsideThirteenFourCheckedPart255

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.Palette := [(22239795060736, [(20,0x4003200200c100102a00020a400402882100a080082500090920800244008090801022800048881002120410830004150110050804014108004882041140010444)]),
(31704159748611, [(19,0x8d004003200800c402002881010a10003248100091000224200108c00202280010888040214001084800120c040082800815020005100011420400484)]),
(41518703647748, [(22,0x2003400400c400023040002c080012a00004a40808284002094020024400108c004022804008880402120400830000a0a0002510020142001050402012200044840101140004444)]),
(28053922491144, [(23,0x20d002003100100c104002a02008a401002880100a10100282004092004024408408a04002220010850040212000883000120a1100510080142104050410012200404840401120040444)]),
(9227002186249, [(20,0x1003040002c080012a01000a400022880008a08200248060091008024200108a0080222004084810020c0080828010150004051000414108004c00401210080448)]),
(55078795422602, [(17,0x200c808003040008c080102880080a10010248008091002023000408a00802220010828080144000850400813000204882001140800444)]),
(58963744384395, [(16,0x83400004c400803020010a808002900002a0880024804008a00102140800540040144200050420012200404844001140100444)]),
(35275298872718, [(24,0x803400800c800103100008c080012a00020a400302880040a108002822000940800248002091008024200808a00082220008848000a0c0080828004150008050880013000104840901140008444)]),
(11704830450192, [(16,0x103200100c400023020400a40000a88200092000224400049088002140400830008150008051002014100024880081120002444)]),
(84255884487057, [(18,0xb200080c100402882000a100022821000920001244200090811023000208280801500010510001142020050400112200404840021140002448)]),
(129727413400, [(12,0x13200010a2021028202009200102280020888000a14080082810014400105080021300040448)]),
(53487739626778, [(5,0x20d00001304008085000094200404c0)]),
(36559716102433, [(14,0x43400800c808003042800c08004284080094001024200208c000120a000254004014400805042001220008448)]),
(27234724349091, [(8,0x2003400020a082002500010908a0023000408300009210008444)]),
(110691282131236, [(6,0x202a00200908800230040085004020c0100448)]),
(28336626276649, [(5,0x200c088002a0040085080014100084c0)]),
(64415959528620, [(3,0x800c804002500002510)]),
(94166002041134, [(11,0x400a800012880400a080402500080908100222040085000214401004c00101210008448)]),
(55239949681205, [(4,0x1320008094000220c0010448)]),
(5171578657592, [(3,0x8009404002282000448)]),
(10499636862532, [(10,0x83040008c08000aa00002a080202500008830080144010050801014104004c0)]),
(61826334053986, [(6,0x82880010a1004025008008a0000a0a00204c0)]),
(35275301494158, [(3,0x200094000822200404c0)])]

private def part0 : List Nat × StartCommands :=
  ([5188, 5192, 5200, 5252, 5256, 5312],[.inr [.inr [(18,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(10,0x0)], .inr [(11,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(18,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(3,0x0)], .inr [(2,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(2,0x0)], .inr [], .inr [], .inr []],
  .inr [.inr [(18,0x0)], .inr [(16,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(8,0x0)], .inr [(11,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(2,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(2,0x0)], .inr [], .inr [], .inr []],
  .inr [.inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(10,0x0)], .inr [(11,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(3,0x0)], .inr [(2,0x0)], .inr [(3,0x0)], .inr [(2,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr []],
  .inr [.inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr []]])
private def part1 : List Nat × StartCommands :=
  ([5380, 5384, 5392, 5440, 6184, 6192],[.inr [.inr [(10,0x0)], .inr [(11,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(10,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(3,0x0)], .inr [(2,0x0)], .inr [(3,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [], .inr [], .inr []],
  .inr [.inr [(8,0x0)], .inr [(11,0x0)], .inr [(6,0x0)], .inr [(9,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(2,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [], .inr [], .inr []],
  .inr [.inr [(8,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(2,0x0)], .inr [], .inr [], .inr []],
  .inr [.inr [(3,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(3,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []]])
private def part2 : List Nat × StartCommands :=
  ([6216, 6224, 6280, 6304, 6336, 6408],[.inr [.inr [(4,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(2,0x0)], .inr [(3,0x0)], .inr [(2,0x0)], .inr [], .inr [], .inr []],
  .inr [.inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(2,0x0)], .inr [(3,0x0)], .inr [(2,0x0)], .inr [], .inr [], .inr []],
  .inr [.inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(2,0x0)], .inr [(3,0x0)], .inr [(2,0x0)], .inr [], .inr [], .inr []],
  .inr [.inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr []],
  .inr [.inr [(2,0x0)], .inr [(3,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [], .inr [], .inr []]])
private def part3 : List Nat × StartCommands :=
  ([6416, 6432, 6464, 6664, 6672, 6688],[.inr [.inr [(2,0x0)], .inr [(3,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [], .inr [], .inr []],
  .inr [.inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(2,0x0)], .inr [(2,0x0)], .inr [(3,0x0)], .inr [(2,0x0)], .inr [], .inr [], .inr []],
  .inr [.inr [], .inr [], .inr [], .inr []],
  .inr [.inr [], .inr [], .inr [], .inr []],
  .inr [.inr [], .inr [], .inr [], .inr [], .inr []]])
private def part4 : List Nat × StartCommands :=
  ([6720, 6784, 7176, 7184, 7232, 7296],[.inr [.inr [], .inr [], .inr [], .inr []],
  .inr [.inr [], .inr [], .inr [], .inr []],
  .inr [],
  .inr [],
  .inr [],
  .inr []])
private def part5 : List Nat × StartCommands :=
  ([7424],[.inr []])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check0 : checkPackedFirst [10, 36, 144, 768, 5154] tables part0 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check1 : checkPackedFirst [10, 36, 144, 768, 5154] tables part1 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check2 : checkPackedFirst [10, 36, 144, 768, 5154] tables part2 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check3 : checkPackedFirst [10, 36, 144, 768, 5154] tables part3 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check4 : checkPackedFirst [10, 36, 144, 768, 5154] tables part4 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check5 : checkPackedFirst [10, 36, 144, 768, 5154] tables part5 = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec 0 3 [10, 36, 144, 768, 5154] := by
  rw [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec]
  refine verified_parts [10, 36, 144, 768, 5154] tables [part0, part1, part2, part3, part4, part5] (by decide +kernel) (by decide +kernel) ?_
  intro part hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact check0
  · exact check1
  · exact check2
  · exact check3
  · exact check4
  · exact check5

end E19InsideThirteenFourCheckedPart255

open OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5

namespace E19InsideThirteenFourCheckedPart260

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.Palette := [(31035753865216, [(15,0x200c100102a00020a400402880100a0800825000109208002440080908010228000488800420c00025200401410020482)]),
(65717748814852, [(19,0x420c200023040004a800012901000a20808284082094040024800108c004022804008881042140400830000a0a020052000494400105040011210002482)]),
(89626766584584, [(18,0x83400020c204002a02008a401002880400a0804025000409200402440100908210228001085000220c200052040014410405040041280040484)]),
(53207467297289, [(15,0x800d00001308000ca804002900008a2000228208009201802440200908080222040083001014400405020401210002482)]),
(14983279273355, [(16,0x83400400c800803080010a800202900002a0880024820008a0100222004085020020c008052080014100025020101280040484)]),
(44061325564430, [(17,0xa00d002003200800c20400b040004a800202880040a10800282200094008024200808a0000a0c008082800214802004a00009210010482)]),
(48619841068184, [(13,0x4c800042880800a08000a4400408a00082220002850004148040051080014100145021041280010482)]),
(18400313923999, [(18,0x103080400c100022a00020a400402880400a10040a4202008c0000a2800048880082140040830008148002051090014120005020041280004484)]),
(18438295788707, [(17,0x800d002013200280c200802900020a082002500010920a0023000808a0800222000285001020c000482801014800205040201408004482)]),
(44157115696677, [(18,0x93400004c200803040010a8020128400049200082440004908002a3000108880802140084828001148080050404014080024a00081210004482)]),
(10746587611433, [(3,0x4082800814400084a0)]),
(23797241184558, [(14,0x403200100c100012840004a080102440080908080230040085040020a000451001014104005024001280004484)]),
(39190142503474, [(8,0x13200004a404002840008920002244080082840014400104a0)]),
(56806791611187, [(4,0xb401000a2000224404008c0)]),
(55239949517365, [(4,0x13200200a1000220c2000510)]),
(110722547243832, [(8,0x403042000a800042880010a10200250020088800094084004a0)]),
(359196135609, [(6,0x23200040a4004025000109101002420020510)]),
(3677595150941, [(3,0x8009400011408400484)])]

private def part0 : List Nat × StartCommands :=
  ([5250, 5252, 5280, 5378, 5380, 5392],[.inr [.inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(3,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr []],
  .inr [.inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(3,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr []],
  .inr [.inr [(15,0x0)], .inr [(15,0x0)], .inr [(13,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(2,0x0)], .inr [(1,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [], .inr []],
  .inr [.inr [(9,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(3,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [(3,0x0)], .inr [(2,0x0)], .inr [], .inr [], .inr []],
  .inr [.inr [(9,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(3,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [(3,0x0)], .inr [(2,0x0)], .inr [], .inr [], .inr []],
  .inr [.inr [(7,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [(1,0x0)], .inr [(2,0x0)], .inr [(1,0x0)], .inr [], .inr []]])
private def part1 : List Nat × StartCommands :=
  ([5408, 6184, 6192, 6224, 6280, 6304],[.inr [.inr [(9,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(2,0x0)], .inr [(1,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [(1,0x0)], .inr [], .inr []],
  .inr [.inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(2,0x0)], .inr [(3,0x0)], .inr [(2,0x0)], .inr [], .inr [], .inr []],
  .inr [.inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [(1,0x0)], .inr [], .inr []],
  .inr [.inr [(4,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [], .inr [], .inr []],
  .inr [.inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr []],
  .inr [.inr [(3,0x0)], .inr [(2,0x0)], .inr [(3,0x0)], .inr [(2,0x0)], .inr [(1,0x0)], .inr [(2,0x0)], .inr [], .inr []]])
private def part2 : List Nat × StartCommands :=
  ([6336, 6408, 6416, 6432, 6464, 6664],[.inr [.inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [], .inr [], .inr []],
  .inr [.inr [(2,0x0)], .inr [(2,0x0)], .inr [(3,0x0)], .inr [(2,0x0)], .inr [], .inr [], .inr []],
  .inr [.inr [(2,0x0)], .inr [(1,0x0)], .inr [(2,0x0)], .inr [(1,0x0)], .inr [], .inr []],
  .inr [.inr [(2,0x0)], .inr [(1,0x0)], .inr [(2,0x0)], .inr [(1,0x0)], .inr [], .inr []],
  .inr [.inr [(3,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [], .inr [], .inr []],
  .inr [.inr [], .inr [], .inr [], .inr []]])
private def part3 : List Nat × StartCommands :=
  ([6672, 6688, 6720, 6784, 7184, 7200],[.inr [.inr [], .inr [], .inr []],
  .inr [.inr [], .inr [], .inr []],
  .inr [.inr [], .inr [], .inr [], .inr []],
  .inr [.inr [], .inr [], .inr []],
  .inr [],
  .inr []])
private def part4 : List Nat × StartCommands :=
  ([7296, 7424],[.inr [],
  .inr []])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check0 : checkPackedFirst [10, 36, 144, 768, 5192] tables part0 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check1 : checkPackedFirst [10, 36, 144, 768, 5192] tables part1 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check2 : checkPackedFirst [10, 36, 144, 768, 5192] tables part2 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check3 : checkPackedFirst [10, 36, 144, 768, 5192] tables part3 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check4 : checkPackedFirst [10, 36, 144, 768, 5192] tables part4 = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec 0 3 [10, 36, 144, 768, 5192] := by
  rw [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec]
  refine verified_parts [10, 36, 144, 768, 5192] tables [part0, part1, part2, part3, part4] (by decide +kernel) (by decide +kernel) ?_
  intro part hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact check0
  · exact check1
  · exact check2
  · exact check3
  · exact check4

end E19InsideThirteenFourCheckedPart260

open OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5

namespace E19InsideThirteenFourCheckedPart299

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.Palette := [(35824786918404, [(30,0x10013002004a00009208004444200110820043008010a002042201010502003408000c810003080020c0aa002c00040a804002820a0094020024840009080102301200889000214001052102014208084c2200128800048900011480103080020a2), (15,0x400c400083080820940400248080091020024200108c01402280090850040212100282808014802125100801420010504)]),
(29569538105605, [(30,0x800142304050480014080884c002012801404820101140008448420111004042840010500083101000c204023020008b001082a00010a080802502000922000244800090808223000208a0080214090054020014200204c004012840004882000a2), (9,0x2080d00200308008094002024801009081002300c0084880020a2000520)]),
(9189457144326, [(30,0x120228000c85022020a0008520004141000250200213004104501001120400444100110900042800410888004140080c804203100800c204003045000c080202a0008092004824400108c00a0148800051108014280804c100012200083080800a2), (4,0xc03200400c400202500100910)]),
(38828937700747, [(30,0x2001500080520100142000250400094080c04a0400114000444804811080804224000d004003100800c120002c00808a08200250040092200024200888c02002280100888100150220052040014420005080401281000488180114004044a2000a2), (7,0x20d000013100a00c2000824401008a00102140800828)]),
(48997582544270, [(30,0x2020a002852002014220004c00881280010482090114000844401011090204300080d000403202100c400443020080b010102a00080942000248028091000224220008c0804214200052001014440004a0800122008045000411210003082000a2), (10,0x2803400800c800103100820c20004250002091008024200808a00422120040830)]),
(26637559464207, [(30,0x80020a000254000414080484c00009280002482010111004044202010c010042880090880804148000c820003083000c101003020200a0800825002009204002420040888020148000851000214200204a1000122100045080011210003080820a2), (9,0x810d00200320000491040024220208c000122800108500202120400830)]),
(37611209112336, [(30,0x10020c2000828000948002050200113000024a0800120a000450004110800242880010882004148400c820023088000c110003021400b010002a00440a08002244140090800423000108508001500008510008130040048900211204003080080a2), (11,0x4d008403200100c40800b080004920002244040290801023020008a04002141000848)]),
(76024579664273, [(30,0x801500010510001142000250210013000404a02001208008450002111100043000410a01003401000c404003080008c100443020040b010802a00010a0808023004008a00802220400850102148008051000213020004a080012210003081000a2), (9,0x80c800023100100940400248000491011023020008a00082120020828)]),
(18941880312223, [(30,0x1101208400450010112040044210010c240042810010882004148000c406003041000b00c002a00080a080042501000920080244500090840023010008a00042220100850800148300051080214240004c1000128800048800211490003084000a2), (15,0x1400c805003100440c20800248010290890023000028a0100214040084831020c0400828800142040050410013000104a0)]),
(111876163918113, [(30,0x414080044a02001208100450000912000843008010a01004140800d002003208000c402003040010c081002c02000a801002820010940008248080091020024200208c080022828008888001480800510b0014201004a020012200804504000a2), (12,0x43400800c8028025003009201002440040908010230008085000420a08005400401440200508)]),
(65983051077923, [(30,0x120a00085400101420020504002130000448200211228004440c010c00104220200d004083080080c104003020200b000202822000920004244020090800823020108a0100222400085200015000204c0002128000848802011408004484000a2), (9,0x4c802003100800c20040250009092080023000808a01002140002848)]),
(1281010996773, [(28,0x4003200040c20008250002090880015000025200101410008502010112000243000110a000242200410500103402000c401003080400c101002a0040094200024802009110002280040888100150002048900011400084480200c2)]),
(54431240820777, [(30,0x120c00105400041482000508804141001050200213000044820011120010444002110800443000410880204140010c100043020400a800802500080920020244008090880022810008500101442000508400130200045000811200403080100a2), (5,0x2000d0008030800809400022440404848)]),
(32198904124080, [(28,0x400308008092000124200048c000420c0010540800144000850400114080404c00101280020450010112002044400811080404280090c400203040080c080c02c00100a80040250010092008024201008a040022210005100800a2)]),
(70550150284083, [(20,0x23400200c2000124204008c00101500080520000941000848202011200103400200c810003080010a82000244800090801022200405100801308000451000112)]),
(30393563808309, [(27,0x4c8010025000029200102300008830040148010051004014201045041001208004450080111004044202010500023402000c802003080200a080022440800888040150080052040014220004a080012240004481000c2)]),
(90727395304886, [(17,0x80d00000a4202008c000121201008301001500010520020142004045010011100204220400c4000830400108880802148000520008130)]),
(90865573861431, [(18,0x43200800c4000824800088a00082120440510010130080045001010880083401000c80004310020094010024408009080082140200510040112)]),
(18363572673336, [(16,0x40030810008a00021440002502100114200044800090880023081000c110002440400908002228002088820021480004c2000114)]),
(48453827928125, [(9,0x8009408002140404830004150080044808010a010030801004c0004114)]),
(1153788025796, [(9,0x408300801440200448001108804034001009208002280800540200114)]),
(107393779803462, [(6,0x2310020083080014081004284800d00200130)]),
(9701872491463, [(11,0x2008302001500200502080112004044200110888003400400c800022480080850004150)]),
(85769477458632, [(11,0x4c40008212110083020014401004480800c80002248040085004015080004508000c2)]),
(18255031712595, [(5,0x28c000111088004300040889000150)]),
(6909046133205, [(4,0x834000404300020c80002150)]),
(24333961070691, [(3,0x1008302000c40200122)])]

private def part0 : List Nat × StartCommands :=
  ([4258, 4290, 4370, 4372, 4386, 4392],[.inr [.inr [(40,0x1dc1dc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000), (1,0x0)], .inr [(40,0x1dc1dc0000000000000000000000000000000000000000000000000000000001dc0000000000000000000000000000000001dc000000000), (1,0x0)], .inr [(39,0x1dc1dc0000000000000000000000000000000000000000000000000001dc0000000000000000000000000000000001dc000000000)], .inr [(39,0x1dc1dc0000000000000000000000000000000000000000000000000001dc0000000000000000000000000000000001dc000000000)], .inr [(38,0x1dc1dc0000000000000000000000000000000000000000000000000000000001dc0000000000000000000000000000000001dc)], .inr [(38,0x1dc1dc0000000000000000000000000000000000000000000000000000000001dc0000000000000000000000000000000001dc)], .inr [(36,0x1dc1dc0000000000000000000000000000000000000000000000000001dc0000000000000000000000000000000001dc)], .inr [(36,0x1dc1dc0000000000000000000000000000000000000000000000000001dc0000000000000000000000000000000001dc)], .inl 463, .inr [(37,0x1dc1dc0000000000000000000000000000000000000000000000000000000000000000001dc000000000000000000000000)], .inr [(36,0x1dc1dc0000000000000000000000000000000000000000000000000000000000000001dc000000000000000000000000)], .inr [(36,0x1dc1dc0000000000000000000000000000000000000000000000000000000000000001dc000000000000000000000000)], .inr [(33,0x1dc1dc0000000000000000000000000000000000000000000000000000000000000000001dc000000000000)], .inr [(33,0x1dc1dc0000000000000000000000000000000000000000000000000000000000000000001dc000000000000)], .inr [(32,0x1dc1dc0000000000000000000000000000000000000000000000000000000000000001dc000000000000)], .inr [(32,0x1dc1dc0000000000000000000000000000000000000000000000000000000000000001dc000000000000)], .inr [(33,0x1dc1dc0000000000000000000000000000000000000000000000000000000000000001dc000000000000000)], .inr [(29,0x1dc1dc0000000000000000000000000000000000000000000000000000000000000000001dc)], .inr [(29,0x1dc1dc0000000000000000000000000000000000000000000000000000000000000000001dc)], .inr [(28,0x1dc1dc0000000000000000000000000000000000000000000000000000000000000001dc)], .inr [(28,0x1dc1dc0000000000000000000000000000000000000000000000000000000000000001dc)], .inr [(28,0x1dc1dc0000000000000000000000000000000000000000000000000000000000000001dc)], .inr [(28,0x1dc1dc0000000000000000000000000000000000000000000000000000000000000001dc)], .inl 463, .inr [(22,0x1dc000000000000000000000000000000000000000000000000000)], .inr [(20,0x1dc000000000000000000000000000000000000000000000000)], .inr [(20,0x1dc000000000000000000000000000000000000000000000000)], .inr [(18,0x1dc1dc000000000000000000000000000000000000000)], .inr [(18,0x1dc1dc000000000000000000000000000000000000000)], .inr [(16,0x1dc000000000000000000000000000000000000)], .inr [(16,0x1dc000000000000000000000000000000000000)], .inr [(17,0x1dc1dc000000000000000000000000000000000000000)], .inr [(14,0x1dc1dc000000000000000000000000000)], .inr [(14,0x1dc1dc000000000000000000000000000)], .inr [(12,0x1dc000000000000000000000000)], .inr [(12,0x1dc000000000000000000000000)], .inr [(12,0x1dc1dc000000000000000000000000)], .inr [(12,0x1dc1dc000000000000000000000000)], .inr [(8,0x1dc000000000000)], .inr [(8,0x1dc000000000000)], .inr [(6,0x1dc000000)], .inr [(6,0x1dc000000)], .inr [(7,0x1dc1dc000000000)], .inr [(4,0x1dc)], .inr [(4,0x1dc)], .inr [(4,0x1dc1dc)], .inr [(4,0x1dc1dc)], .inl 463, .inl 463, .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(40,0x1dc1dc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000), (1,0x0)], .inr [(40,0x1dc1dc0000000000000000000000000000000000000000000000000000000001dc0000000000000000000000000000000001dc000000000), (1,0x0)], .inr [(40,0x1dc1dc0000000000000000000000000000000000000000000000000000000001dc0000000000000000000000000000000001dc000000000), (1,0x0)], .inr [(38,0x1dc1dc0000000000000000000000000000000000000000000000000001dc0000000000000000000000000000000001dc000000)], .inr [(38,0x1dc1dc0000000000000000000000000000000000000000000000000001dc0000000000000000000000000000000001dc000000)], .inr [(38,0x1dc1dc0000000000000000000000000000000000000000000000000000000001dc0000000000000000000000000000000001dc)], .inr [(36,0x1dc1dc0000000000000000000000000000000000000000000000000001dc0000000000000000000000000000000001dc)], .inr [(36,0x1dc1dc0000000000000000000000000000000000000000000000000001dc0000000000000000000000000000000001dc)], .inl 463, .inr [(37,0x1dc1dc0000000000000000000000000000000000000000000000000000000000000000001dc000000000000000000000000)], .inr [(36,0x1dc1dc0000000000000000000000000000000000000000000000000000000000000000001dc000000000000000000000)], .inr [(34,0x1dc1dc0000000000000000000000000000000000000000000000000000000000000001dc000000000000000000)], .inr [(34,0x1dc1dc0000000000000000000000000000000000000000000000000000000000000001dc000000000000000000)], .inr [(34,0x1dc1dc0000000000000000000000000000000000000000000000000000000000000000001dc000000000000000)], .inr [(33,0x1dc1dc0000000000000000000000000000000000000000000000000000000000000001dc000000000000000)], .inr [(33,0x1dc1dc0000000000000000000000000000000000000000000000000000000000000001dc000000000000000)], .inr [(33,0x1dc1dc0000000000000000000000000000000000000000000000000000000000000001dc000000000000000)], .inr [(29,0x1dc1dc0000000000000000000000000000000000000000000000000000000000000000001dc)], .inr [(29,0x1dc1dc0000000000000000000000000000000000000000000000000000000000000000001dc)], .inr [(28,0x1dc1dc0000000000000000000000000000000000000000000000000000000000000001dc)], .inr [(28,0x1dc1dc0000000000000000000000000000000000000000000000000000000000000001dc)], .inr [(28,0x1dc1dc0000000000000000000000000000000000000000000000000000000000000001dc)], .inr [(28,0x1dc1dc0000000000000000000000000000000000000000000000000000000000000001dc)], .inl 463, .inr [(22,0x1dc000000000000000000000000000000000000000000000000000)], .inr [(21,0x1dc1dc000000000000000000000000000000000000000000000000)], .inr [(18,0x1dc000000000000000000000000000000000000000000)], .inr [(18,0x1dc000000000000000000000000000000000000000000)], .inr [(19,0x1dc1dc000000000000000000000000000000000000000000)], .inr [(17,0x1dc000000000000000000000000000000000000000)], .inr [(17,0x1dc000000000000000000000000000000000000000)], .inr [(17,0x1dc1dc000000000000000000000000000000000000000)], .inr [(14,0x1dc1dc000000000000000000000000000)], .inr [(14,0x1dc1dc000000000000000000000000000)], .inr [(12,0x1dc000000000000000000000000)], .inr [(12,0x1dc000000000000000000000000)], .inr [(12,0x1dc1dc000000000000000000000000)], .inr [(12,0x1dc1dc000000000000000000000000)], .inr [(7,0x1dc000000000)], .inr [(7,0x1dc000000000)], .inr [(7,0x1dc000000000)], .inr [(7,0x1dc000000000)], .inr [(7,0x1dc1dc000000000)], .inr [(4,0x1dc)], .inr [(4,0x1dc)], .inr [(4,0x1dc1dc)], .inr [(4,0x1dc1dc)], .inl 463, .inl 463, .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(37,0x1dc1dc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(38,0x1dc1dc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(36,0x1dc1dc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(39,0x1dc1dc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(36,0x1dc1dc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(35,0x1dc1dc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(36,0x1dc1dc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(33,0x1dc1dc000000000000000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(33,0x1dc1dc000000000000000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(32,0x1dc1dc000000000000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(33,0x1dc1dc000000000000000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(33,0x1dc1dc000000000000000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(31,0x1dc1dc000000000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(31,0x1dc1dc000000000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(29,0x1dc1dc000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(28,0x1dc1dc000000000000000000000000000000000000000000000000000000000000000000)], .inr [(28,0x1dc1dc000000000000000000000000000000000000000000000000000000000000000000)], .inr [(28,0x1dc1dc000000000000000000000000000000000000000000000000000000000000000000)], .inr [(24,0x1dc000000000000000000000000000000000000000000000000000000000)], .inr [(21,0x1dc1dc000000000000000000000000000000000000000000000000)], .inr [(19,0x1dc000000000000000000000000000000000000000000000)], .inr [(20,0x1dc000000000000000000000000000000000000000000000000)], .inr [(18,0x1dc1dc000000000000000000000000000000000000000)], .inr [(18,0x1dc1dc000000000000000000000000000000000000000)], .inr [(16,0x1dc000000000000000000000000000000000000)], .inr [(17,0x1dc000000000000000000000000000000000000000)], .inr [(18,0x1dc1dc000000000000000000000000000000000000000)], .inr [(15,0x1dc1dc000000000000000000000000000000000)], .inr [(15,0x1dc1dc000000000000000000000000000000000)], .inr [(14,0x1dc1dc000000000000000000000000000)], .inr [(12,0x1dc000000000000000000000000)], .inr [(12,0x1dc1dc000000000000000000000000)], .inr [(12,0x1dc1dc000000000000000000000000)], .inr [(7,0x1dc000000000)], .inr [(8,0x1dc000000000000)], .inr [(6,0x1dc000000)], .inr [(7,0x1dc000000000)], .inr [(6,0x1dc1dc000000)], .inr [(6,0x1dc1dc000000)], .inr [(4,0x1dc)], .inr [(4,0x1dc1dc)], .inr [(4,0x1dc1dc)], .inl 463, .inl 463, .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(39,0x1dc1dc0000000000000000000000000000000000000000000000000000000001dc0000000000000000000000000000000001dc000)], .inr [(37,0x1dc1dc0000000000000000000000000000000000000000000000000001dc0000000000000000000000000000000001dc000)], .inr [(38,0x1dc1dc0000000000000000000000000000000000000000000000000000000001dc0000000000000000000000000000000001dc)], .inr [(36,0x1dc1dc0000000000000000000000000000000000000000000000000001dc0000000000000000000000000000000001dc)], .inl 463, .inr [(35,0x1dc1dc0000000000000000000000000000000000000000000000000000000000000000001dc000000000000000000)], .inr [(35,0x1dc1dc0000000000000000000000000000000000000000000000000000000000000001dc000000000000000000000)], .inr [(36,0x1dc1dc0000000000000000000000000000000000000000000000000000000000000001dc000000000000000000000000)], .inr [(32,0x1dc1dc0000000000000000000000000000000000000000000000000000000000000000001dc000000000)], .inr [(34,0x1dc1dc0000000000000000000000000000000000000000000000000000000000000000001dc000000000000000)], .inr [(32,0x1dc1dc0000000000000000000000000000000000000000000000000000000000000001dc000000000000)], .inr [(33,0x1dc1dc0000000000000000000000000000000000000000000000000000000000000001dc000000000000000)], .inr [(32,0x1dc1dc0000000000000000000000000000000000000000000000000000000000000000001dc000000000)], .inr [(31,0x1dc1dc0000000000000000000000000000000000000000000000000000000000000001dc000000000)], .inr [(31,0x1dc1dc0000000000000000000000000000000000000000000000000000000000000001dc000000000)], .inr [(29,0x1dc1dc0000000000000000000000000000000000000000000000000000000000000000001dc)], .inr [(28,0x1dc1dc0000000000000000000000000000000000000000000000000000000000000001dc)], .inr [(28,0x1dc1dc0000000000000000000000000000000000000000000000000000000000000001dc)], .inr [(28,0x1dc1dc0000000000000000000000000000000000000000000000000000000000000001dc)], .inl 463, .inr [(20,0x1dc1dc000000000000000000000000000000000000000000000)], .inr [(19,0x1dc000000000000000000000000000000000000000000000)], .inr [(20,0x1dc000000000000000000000000000000000000000000000000)], .inr [(17,0x1dc1dc000000000000000000000000000000000000)], .inr [(19,0x1dc1dc000000000000000000000000000000000000000000)], .inr [(16,0x1dc000000000000000000000000000000000000)], .inr [(17,0x1dc000000000000000000000000000000000000000)], .inr [(17,0x1dc1dc000000000000000000000000000000000000)], .inr [(15,0x1dc1dc000000000000000000000000000000000)], .inr [(15,0x1dc1dc000000000000000000000000000000000)], .inr [(14,0x1dc1dc000000000000000000000000000)], .inr [(12,0x1dc000000000000000000000000)], .inr [(12,0x1dc1dc000000000000000000000000)], .inr [(12,0x1dc1dc000000000000000000000000)], .inr [(7,0x1dc000000000)], .inr [(8,0x1dc000000000000)], .inr [(6,0x1dc000000)], .inr [(7,0x1dc000000000)], .inr [(6,0x1dc1dc000000)], .inr [(6,0x1dc1dc000000)], .inr [(4,0x1dc)], .inr [(4,0x1dc1dc)], .inr [(4,0x1dc1dc)], .inl 463, .inl 463, .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(38,0x1dc1dc0000000000000000000000000000000000000000000000000000000001dc0000000000000000000000000000000001dc)], .inr [(36,0x1dc1dc0000000000000000000000000000000000000000000000000001dc0000000000000000000000000000000001dc)], .inr [(36,0x1dc1dc0000000000000000000000000000000000000000000000000001dc0000000000000000000000000000000001dc)], .inl 463, .inr [(37,0x1dc1dc0000000000000000000000000000000000000000000000000000000000000000001dc000000000000000000000000)], .inr [(36,0x1dc1dc0000000000000000000000000000000000000000000000000000000000000001dc000000000000000000000000)], .inr [(36,0x1dc1dc0000000000000000000000000000000000000000000000000000000000000001dc000000000000000000000000)], .inr [(33,0x1dc1dc0000000000000000000000000000000000000000000000000000000000000000001dc000000000000)], .inr [(33,0x1dc1dc0000000000000000000000000000000000000000000000000000000000000000001dc000000000000)], .inr [(32,0x1dc1dc0000000000000000000000000000000000000000000000000000000000000001dc000000000000)], .inr [(32,0x1dc1dc0000000000000000000000000000000000000000000000000000000000000001dc000000000000)], .inr [(33,0x1dc1dc0000000000000000000000000000000000000000000000000000000000000000001dc000000000000)], .inr [(32,0x1dc1dc0000000000000000000000000000000000000000000000000000000000000001dc000000000000)], .inr [(31,0x1dc1dc0000000000000000000000000000000000000000000000000000000000000001dc000000000)], .inr [(29,0x1dc1dc0000000000000000000000000000000000000000000000000000000000000000001dc)], .inr [(28,0x1dc1dc0000000000000000000000000000000000000000000000000000000000000001dc)], .inr [(28,0x1dc1dc0000000000000000000000000000000000000000000000000000000000000001dc)], .inr [(28,0x1dc1dc0000000000000000000000000000000000000000000000000000000000000001dc)], .inl 463, .inr [(22,0x1dc000000000000000000000000000000000000000000000000000)], .inr [(20,0x1dc000000000000000000000000000000000000000000000000)], .inr [(20,0x1dc000000000000000000000000000000000000000000000000)], .inr [(18,0x1dc1dc000000000000000000000000000000000000000)], .inr [(18,0x1dc1dc000000000000000000000000000000000000000)], .inr [(16,0x1dc000000000000000000000000000000000000)], .inr [(16,0x1dc000000000000000000000000000000000000)], .inr [(18,0x1dc1dc000000000000000000000000000000000000000)], .inr [(16,0x1dc1dc000000000000000000000000000000000000)], .inr [(15,0x1dc1dc000000000000000000000000000000000)], .inr [(14,0x1dc1dc000000000000000000000000000)], .inr [(12,0x1dc000000000000000000000000)], .inr [(12,0x1dc000000000000000000000000)], .inr [(12,0x1dc1dc000000000000000000000000)], .inr [(8,0x1dc000000000000)], .inr [(8,0x1dc000000000000)], .inr [(6,0x1dc000000)], .inr [(6,0x1dc000000)], .inr [(7,0x1dc1dc000000000)], .inr [(6,0x1dc1dc000000)], .inr [(4,0x1dc)], .inr [(4,0x1dc)], .inr [(4,0x1dc1dc)], .inl 463, .inl 463, .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(36,0x1dc1dc0000000000000000000000000000000000000000000000000001dc0000000000000000000000000000000001dc)], .inr [(36,0x1dc1dc0000000000000000000000000000000000000000000000000001dc0000000000000000000000000000000001dc)], .inr [(34,0x1dc1dc0000000000000000000000000000000000000000000001dc0000000000000000000000000000000001dc)], .inl 463, .inr [(35,0x1dc1dc0000000000000000000000000000000000000000000000000000000000001dc000000000000000000000000)], .inr [(34,0x1dc1dc0000000000000000000000000000000000000000000000000000000000001dc000000000000000000000)], .inr [(34,0x1dc1dc0000000000000000000000000000000000000000000000000000000001dc000000000000000000000000)], .inr [(30,0x1dc1dc0000000000000000000000000000000000000000000000000000000000001dc000000000)], .inr [(31,0x1dc1dc0000000000000000000000000000000000000000000000000000000000001dc000000000000)], .inr [(31,0x1dc0030000000000000000000000000000000000000000000000000000000001dc000000000000000)], .inr [(30,0x1dc1dc0000000000000000000000000000000000000000000000000000000001dc000000000000)], .inr [(30,0x1dc1dc0000000000000000000000000000000000000000000000000000000000001dc000000000)], .inr [(30,0x1dc1dc0000000000000000000000000000000000000000000000000000000001dc000000000000)], .inr [(29,0x1dc1dc0000000000000000000000000000000000000000000000000000000001dc000000000)], .inr [(27,0x1dc1dc0000000000000000000000000000000000000000000000000000000000001dc)], .inr [(27,0x1dc1dc0000000000000000000000000000000000000000000000000000000000001dc)], .inr [(26,0x1dc1dc0000000000000000000000000000000000000000000000000000000001dc)], .inr [(26,0x1dc1dc0000000000000000000000000000000000000000000000000000000001dc)], .inl 463, .inr [(20,0x1dc000000000000000000000000000000000000000000000)], .inr [(19,0x1dc1dc000000000000000000000000000000000000000000)], .inr [(18,0x1dc000000000000000000000000000000000000000000)], .inr [(15,0x1dc1dc000000000000000000000000000000)], .inr [(16,0x1dc1dc000000000000000000000000000000000)], .inr [(15,0x1dc000000000000000000000000000000000)], .inr [(14,0x1dc000000000000000000000000000000)], .inr [(15,0x1dc1dc000000000000000000000000000000)], .inr [(14,0x1dc1dc000000000000000000000000000000)], .inr [(13,0x1dc1dc000000000000000000000000000)], .inr [(12,0x1dc1dc000000000000000000000)], .inr [(12,0x1dc1dc000000000000000000000)], .inr [(10,0x1dc000000000000000000)], .inr [(10,0x1dc1dc000000000000000000)], .inr [(7,0x1dc000000000)], .inr [(6,0x1dc000000)], .inr [(5,0x1dc000)], .inr [(6,0x1dc1dc000000)], .inr [(5,0x1dc1dc000)], .inr [(4,0x1dc)], .inr [(4,0x1dc1dc)], .inl 463, .inl 463, .inr [], .inr [], .inr [], .inr []]])
private def part1 : List Nat × StartCommands :=
  ([4400, 4418, 4420, 4424, 4432, 4626],[.inr [.inr [(36,0x1dc1dc0000000000000000000000000000000000000000000000000001dc0000000000000000000000000000000001dc)], .inr [(36,0x1dc1dc0000000000000000000000000000000000000000000000000001dc0000000000000000000000000000000001dc)], .inr [(34,0x1dc1dc0000000000000000000000000000000000000000000001dc0000000000000000000000000000000001dc)], .inl 463, .inr [(37,0x1dc1dc0000000000000000000000000000000000000000000000000000000000001dc000000000000000000000000000000)], .inr [(34,0x1dc1dc0000000000000000000000000000000000000000000000000000000000001dc000000000000000000000)], .inr [(34,0x1dc1dc0000000000000000000000000000000000000000000000000000000001dc000000000000000000000000)], .inr [(30,0x1dc1dc0000000000000000000000000000000000000000000000000000000000001dc000000000)], .inr [(31,0x1dc1dc0000000000000000000000000000000000000000000000000000000000001dc000000000000)], .inr [(30,0x1dc1dc0000000000000000000000000000000000000000000000000000000001dc000000000000)], .inr [(31,0x1dc1dc0000000000000000000000000000000000000000000000000000000001dc000000000000000)], .inr [(30,0x1dc1dc0000000000000000000000000000000000000000000000000000000000001dc000000000)], .inr [(30,0x1dc1dc0000000000000000000000000000000000000000000000000000000001dc000000000000)], .inr [(29,0x1dc1dc0000000000000000000000000000000000000000000000000000000001dc000000000)], .inr [(27,0x1dc1dc0000000000000000000000000000000000000000000000000000000000001dc)], .inr [(27,0x1dc1dc0000000000000000000000000000000000000000000000000000000000001dc)], .inr [(26,0x1dc1dc0000000000000000000000000000000000000000000000000000000001dc)], .inr [(26,0x1dc1dc0000000000000000000000000000000000000000000000000000000001dc)], .inl 463, .inr [(22,0x1dc000000000000000000000000000000000000000000000000000)], .inr [(19,0x1dc1dc000000000000000000000000000000000000000000)], .inr [(18,0x1dc000000000000000000000000000000000000000000)], .inr [(15,0x1dc1dc000000000000000000000000000000)], .inr [(16,0x1dc1dc000000000000000000000000000000000)], .inr [(14,0x1dc000000000000000000000000000000)], .inr [(15,0x1dc000000000000000000000000000000000)], .inr [(15,0x1dc1dc000000000000000000000000000000)], .inr [(14,0x1dc1dc000000000000000000000000000000)], .inr [(13,0x1dc1dc000000000000000000000000000)], .inr [(12,0x1dc1dc000000000000000000000)], .inr [(12,0x1dc1dc000000000000000000000)], .inr [(10,0x1dc000000000000000000)], .inr [(10,0x1dc1dc000000000000000000)], .inr [(7,0x1dc000000000)], .inr [(5,0x1dc000)], .inr [(6,0x1dc000000)], .inr [(6,0x1dc1dc000000)], .inr [(5,0x1dc1dc000)], .inr [(4,0x1dc)], .inr [(4,0x1dc1dc)], .inl 463, .inl 463, .inr [], .inr [], .inr [], .inr []],
  .inr [.inl 463, .inr [(37,0x1dc1dc0000000000000000000000000000000000000000000000000000000000000000001dc000000000000000000000000)], .inr [(36,0x1dc1dc0000000000000000000000000000000000000000000000000000000000000000001dc000000000000000000000)], .inr [(34,0x1dc1dc0000000000000000000000000000000000000000000000000000000000000001dc000000000000000000)], .inr [(34,0x1dc1dc0000000000000000000000000000000000000000000000000000000000000001dc000000000000000000)], .inr [(34,0x1dc1dc0000000000000000000000000000000000000000000000000000000000000000001dc000000000000000)], .inr [(33,0x1dc1dc0000000000000000000000000000000000000000000000000000000000000001dc000000000000000)], .inr [(33,0x1dc1dc0000000000000000000000000000000000000000000000000000000000000001dc000000000000000)], .inr [(33,0x1dc1dc0000000000000000000000000000000000000000000000000000000000000000001dc000000000000)], .inr [(31,0x1dc1dc0000000000000000000000000000000000000000000000000000000000000001dc000000000)], .inr [(32,0x1dc1dc0000000000000000000000000000000000000000000000000000000000000001dc000000000000)], .inr [(29,0x1dc1dc0000000000000000000000000000000000000000000000000000000000000000001dc)], .inr [(28,0x1dc1dc0000000000000000000000000000000000000000000000000000000000000001dc)], .inr [(28,0x1dc1dc0000000000000000000000000000000000000000000000000000000000000001dc)], .inr [(28,0x1dc1dc0000000000000000000000000000000000000000000000000000000000000001dc)], .inl 463, .inr [(22,0x1dc000000000000000000000000000000000000000000000000000)], .inr [(21,0x1dc1dc000000000000000000000000000000000000000000000000)], .inr [(18,0x1dc000000000000000000000000000000000000000000)], .inr [(18,0x1dc000000000000000000000000000000000000000000)], .inr [(19,0x1dc1dc000000000000000000000000000000000000000000)], .inr [(17,0x1dc000000000000000000000000000000000000000)], .inr [(17,0x1dc000000000000000000000000000000000000000)], .inr [(18,0x1dc1dc000000000000000000000000000000000000000)], .inr [(15,0x1dc1dc000000000000000000000000000000000)], .inr [(16,0x1dc1dc000000000000000000000000000000000000)], .inr [(14,0x1dc1dc000000000000000000000000000)], .inr [(12,0x1dc000000000000000000000000)], .inr [(12,0x1dc000000000000000000000000)], .inr [(12,0x1dc1dc000000000000000000000000)], .inr [(7,0x1dc000000000)], .inr [(7,0x1dc000000000)], .inr [(7,0x1dc000000000)], .inr [(7,0x1dc000000000)], .inr [(6,0x1dc1dc000000)], .inr [(7,0x1dc1dc000000000)], .inr [(4,0x1dc)], .inr [(4,0x1dc)], .inr [(4,0x1dc1dc)], .inl 463, .inl 463, .inr [], .inr [], .inr [], .inr []],
  .inr [.inl 463, .inr [(39,0x1dc1dc0000000000000000000000000000000000000000000000000000000000000000001dc000000000000000000000000000000)], .inr [(34,0x1dc1dc0000000000000000000000000000000000000000000000000000000000000000001dc000000000000000)], .inr [(34,0x1dc1dc0000000000000000000000000000000000000000000000000000000000000001dc000000000000000000)], .inr [(34,0x1dc1dc0000000000000000000000000000000000000000000000000000000000000001dc000000000000000000)], .inr [(33,0x1dc1dc0000000000000000000000000000000000000000000000000000000000000000001dc000000000000)], .inr [(33,0x1dc1dc0000000000000000000000000000000000000000000000000000000000000001dc000000000000000)], .inr [(33,0x1dc1dc0000000000000000000000000000000000000000000000000000000000000001dc000000000000000)], .inr [(32,0x1dc1dc0000000000000000000000000000000000000000000000000000000000000000001dc000000000)], .inr [(31,0x1dc1dc0000000000000000000000000000000000000000000000000000000000000001dc000000000)], .inr [(32,0x1dc1dc0000000000000000000000000000000000000000000000000000000000000001dc000000000000)], .inr [(29,0x1dc1dc0000000000000000000000000000000000000000000000000000000000000000001dc)], .inr [(28,0x1dc1dc0000000000000000000000000000000000000000000000000000000000000001dc)], .inr [(28,0x1dc1dc0000000000000000000000000000000000000000000000000000000000000001dc)], .inr [(28,0x1dc1dc0000000000000000000000000000000000000000000000000000000000000001dc)], .inl 463, .inr [(24,0x1dc000000000000000000000000000000000000000000000000000000000)], .inr [(19,0x1dc1dc000000000000000000000000000000000000000000)], .inr [(18,0x1dc000000000000000000000000000000000000000000)], .inr [(18,0x1dc000000000000000000000000000000000000000000)], .inr [(18,0x1dc1dc000000000000000000000000000000000000000)], .inr [(17,0x1dc000000000000000000000000000000000000000)], .inr [(17,0x1dc000000000000000000000000000000000000000)], .inr [(17,0x1dc1dc000000000000000000000000000000000000)], .inr [(15,0x1dc1dc000000000000000000000000000000000)], .inr [(16,0x1dc1dc000000000000000000000000000000000000)], .inr [(14,0x1dc1dc000000000000000000000000000)], .inr [(12,0x1dc000000000000000000000000)], .inr [(12,0x1dc000000000000000000000000)], .inr [(12,0x1dc1dc000000000000000000000000)], .inr [(7,0x1dc000000000)], .inr [(7,0x1dc000000000)], .inr [(7,0x1dc000000000)], .inr [(7,0x1dc000000000)], .inr [(6,0x1dc1dc000000)], .inr [(7,0x1dc1dc000000000)], .inr [(4,0x1dc)], .inr [(4,0x1dc)], .inr [(4,0x1dc1dc)], .inl 463, .inl 463, .inr [], .inr [], .inr [], .inr []],
  .inr [.inl 463, .inr [(35,0x1dc1dc0000000000000000000000000000000000000000000000000000000000001dc000000000000000000000000)], .inr [(32,0x1dc1dc0000000000000000000000000000000000000000000000000000000000001dc000000000000000)], .inr [(34,0x1dc0030000000000000000000000000000000000000000000000000000000001dc000000000000000000000000)], .inr [(32,0x1dc1dc0000000000000000000000000000000000000000000000000000000001dc000000000000000000)], .inr [(31,0x1dc1dc0000000000000000000000000000000000000000000000000000000000001dc000000000000)], .inr [(32,0x1dc1dc0000000000000000000000000000000000000000000000000000000000001dc000000000000000)], .inr [(31,0x1dc1dc0000000000000000000000000000000000000000000000000000000001dc000000000000000)], .inr [(30,0x1dc1dc0000000000000000000000000000000000000000000000000000000000001dc000000000)], .inr [(29,0x1dc1dc0000000000000000000000000000000000000000000000000000000001dc000000000)], .inr [(30,0x1dc1dc0000000000000000000000000000000000000000000000000000000001dc000000000000)], .inr [(27,0x1dc1dc0000000000000000000000000000000000000000000000000000000000001dc)], .inr [(27,0x1dc1dc0000000000000000000000000000000000000000000000000000000000001dc)], .inr [(26,0x1dc1dc0000000000000000000000000000000000000000000000000000000001dc)], .inr [(26,0x1dc1dc0000000000000000000000000000000000000000000000000000000001dc)], .inl 463, .inr [(20,0x1dc000000000000000000000000000000000000000000000)], .inr [(17,0x1dc1dc000000000000000000000000000000000000)], .inr [(18,0x1dc000000000000000000000000000000000000000000)], .inr [(16,0x1dc000000000000000000000000000000000000)], .inr [(16,0x1dc1dc000000000000000000000000000000000)], .inr [(17,0x1dc1dc000000000000000000000000000000000000)], .inr [(15,0x1dc000000000000000000000000000000000)], .inr [(15,0x1dc1dc000000000000000000000000000000)], .inr [(13,0x1dc1dc000000000000000000000000000)], .inr [(14,0x1dc1dc000000000000000000000000000000)], .inr [(12,0x1dc1dc000000000000000000000)], .inr [(12,0x1dc1dc000000000000000000000)], .inr [(10,0x1dc000000000000000000)], .inr [(10,0x1dc1dc000000000000000000)], .inr [(7,0x1dc000000000)], .inr [(5,0x1dc000)], .inr [(6,0x1dc000000)], .inr [(5,0x1dc1dc000)], .inr [(6,0x1dc1dc000000)], .inr [(4,0x1dc)], .inr [(4,0x1dc1dc)], .inl 463, .inl 463, .inr [], .inr [], .inr [], .inr []],
  .inr [.inl 463, .inr [(37,0x1dc1dc0000000000000000000000000000000000000000000000000000000000001dc000000000000000000000000000000)], .inr [(32,0x1dc1dc0000000000000000000000000000000000000000000000000000000000001dc000000000000000)], .inr [(32,0x1dc1dc0000000000000000000000000000000000000000000000000000000001dc000000000000000000)], .inr [(34,0x1dc1dc0000000000000000000000000000000000000000000000000000000001dc000000000000000000000000)], .inr [(31,0x1dc1dc0000000000000000000000000000000000000000000000000000000000001dc000000000000)], .inr [(32,0x1dc1dc0000000000000000000000000000000000000000000000000000000000001dc000000000000000)], .inr [(31,0x1dc1dc0000000000000000000000000000000000000000000000000000000001dc000000000000000)], .inr [(30,0x1dc1dc0000000000000000000000000000000000000000000000000000000000001dc000000000)], .inr [(29,0x1dc1dc0000000000000000000000000000000000000000000000000000000001dc000000000)], .inr [(30,0x1dc1dc0000000000000000000000000000000000000000000000000000000001dc000000000000)], .inr [(27,0x1dc1dc0000000000000000000000000000000000000000000000000000000000001dc)], .inr [(27,0x1dc1dc0000000000000000000000000000000000000000000000000000000000001dc)], .inr [(26,0x1dc1dc0000000000000000000000000000000000000000000000000000000001dc)], .inr [(26,0x1dc1dc0000000000000000000000000000000000000000000000000000000001dc)], .inl 463, .inr [(22,0x1dc000000000000000000000000000000000000000000000000000)], .inr [(17,0x1dc1dc000000000000000000000000000000000000)], .inr [(16,0x1dc000000000000000000000000000000000000)], .inr [(18,0x1dc000000000000000000000000000000000000000000)], .inr [(16,0x1dc1dc000000000000000000000000000000000)], .inr [(17,0x1dc1dc000000000000000000000000000000000000)], .inr [(15,0x1dc000000000000000000000000000000000)], .inr [(15,0x1dc1dc000000000000000000000000000000)], .inr [(13,0x1dc1dc000000000000000000000000000)], .inr [(14,0x1dc1dc000000000000000000000000000000)], .inr [(12,0x1dc1dc000000000000000000000)], .inr [(12,0x1dc1dc000000000000000000000)], .inr [(10,0x1dc000000000000000000)], .inr [(10,0x1dc1dc000000000000000000)], .inr [(5,0x1dc000)], .inr [(7,0x1dc000000000)], .inr [(6,0x1dc000000)], .inr [(5,0x1dc1dc000)], .inr [(6,0x1dc1dc000000)], .inr [(4,0x1dc)], .inr [(4,0x1dc1dc)], .inl 463, .inl 463, .inr [], .inr [], .inr [], .inr []],
  .inl 463])
private def part2 : List Nat × StartCommands :=
  ([4628, 4642, 4648, 4656, 4674, 4676],[.inr [.inr [(36,0x1dc1dc0000000000000000000000000000000000000000000000000000000000000000000000000001dc000000000000)], .inr [(36,0x1dc1dc0000000000000000000000000000000000000000000000000000000000000000000000001dc000000000000000)], .inr [(35,0x1dc1dc0000000000000000000000000000000000000000000000000000000000000000000000000001dc000000000)], .inr [(35,0x1dc1dc0000000000000000000000000000000000000000000000000000000000000000000000001dc000000000000)], .inr [(35,0x1dc1dc0000000000000000000000000000000000000000000000000000000000000000000000000001dc000000000)], .inr [(34,0x1dc1dc0000000000000000000000000000000000000000000000000000000000000000000000001dc000000000)], .inr [(34,0x1dc1dc0000000000000000000000000000000000000000000000000000000000000000000000001dc000000000)], .inr [(32,0x1dc1dc0000000000000000000000000000000000000000000000000000000000000000000000000001dc)], .inr [(31,0x1dc1dc0000000000000000000000000000000000000000000000000000000000000000000000001dc)], .inr [(31,0x1dc1dc0000000000000000000000000000000000000000000000000000000000000000000000001dc)], .inr [(31,0x1dc1dc0000000000000000000000000000000000000000000000000000000000000000000000001dc)], .inl 463, .inr [(23,0x1dc1dc000000000000000000000000000000000000000000000000000000)], .inr [(22,0x1dc000000000000000000000000000000000000000000000000000000)], .inr [(22,0x1dc000000000000000000000000000000000000000000000000000000)], .inr [(20,0x1dc1dc000000000000000000000000000000000000000000000)], .inr [(21,0x1dc1dc000000000000000000000000000000000000000000000000)], .inr [(19,0x1dc000000000000000000000000000000000000000000000)], .inr [(19,0x1dc000000000000000000000000000000000000000000000)], .inr [(20,0x1dc1dc000000000000000000000000000000000000000000000)], .inr [(18,0x1dc1dc000000000000000000000000000000000000000000)], .inr [(18,0x1dc1dc000000000000000000000000000000000000000000)], .inr [(15,0x1dc1dc000000000000000000000000000000)], .inr [(15,0x1dc1dc000000000000000000000000000000)], .inr [(13,0x1dc000000000000000000000000000)], .inr [(13,0x1dc000000000000000000000000000)], .inr [(13,0x1dc1dc000000000000000000000000000)], .inr [(13,0x1dc1dc000000000000000000000000000)], .inr [(8,0x1dc000000000000)], .inr [(8,0x1dc000000000000)], .inr [(7,0x1dc000000000)], .inr [(7,0x1dc000000000)], .inr [(7,0x1dc1dc000000000)], .inr [(7,0x1dc1dc000000000)], .inr [(4,0x1dc)], .inr [(4,0x1dc)], .inr [(4,0x1dc1dc)], .inr [(4,0x1dc1dc)], .inl 463, .inl 463, .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(34,0x1dc1dc0000000000000000000000000000000000000000000000000000000000000000000000000001dc000000)], .inr [(33,0x1dc1dc0000000000000000000000000000000000000000000000000000000000000000000000001dc000000)], .inr [(33,0x1dc1dc0000000000000000000000000000000000000000000000000000000000000000000000001dc000000)], .inr [(34,0x1dc1dc0000000000000000000000000000000000000000000000000000000000000000000000001dc000000000)], .inr [(32,0x1dc1dc0000000000000000000000000000000000000000000000000000000000000000000000000001dc)], .inr [(31,0x1dc1dc0000000000000000000000000000000000000000000000000000000000000000000000001dc)], .inr [(31,0x1dc1dc0000000000000000000000000000000000000000000000000000000000000000000000001dc)], .inr [(31,0x1dc1dc0000000000000000000000000000000000000000000000000000000000000000000000001dc)], .inl 463, .inr [(25,0x1dc000000000000000000000000000000000000000000000000000000000000)], .inr [(22,0x1dc000000000000000000000000000000000000000000000000000000)], .inr [(22,0x1dc000000000000000000000000000000000000000000000000000000)], .inr [(20,0x1dc1dc000000000000000000000000000000000000000000000)], .inr [(21,0x1dc1dc000000000000000000000000000000000000000000000000)], .inr [(19,0x1dc000000000000000000000000000000000000000000000)], .inr [(19,0x1dc000000000000000000000000000000000000000000000)], .inr [(20,0x1dc1dc000000000000000000000000000000000000000000000)], .inr [(18,0x1dc1dc000000000000000000000000000000000000000000)], .inr [(18,0x1dc1dc000000000000000000000000000000000000000000)], .inr [(15,0x1dc1dc000000000000000000000000000000)], .inr [(15,0x1dc1dc000000000000000000000000000000)], .inr [(13,0x1dc000000000000000000000000000)], .inr [(13,0x1dc000000000000000000000000000)], .inr [(13,0x1dc1dc000000000000000000000000000)], .inr [(13,0x1dc1dc000000000000000000000000000)], .inr [(8,0x1dc000000000000)], .inr [(8,0x1dc000000000000)], .inr [(7,0x1dc000000000)], .inr [(7,0x1dc000000000)], .inr [(7,0x1dc1dc000000000)], .inr [(7,0x1dc1dc000000000)], .inr [(4,0x1dc)], .inr [(4,0x1dc)], .inr [(4,0x1dc1dc)], .inr [(4,0x1dc1dc)], .inl 463, .inl 463, .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(33,0x1dc1dc0000000000000000000000000000000000000000000000000000000000000000000000001dc000000)], .inr [(34,0x1dc1dc0000000000000000000000000000000000000000000000000000000000000000000000001dc000000000)], .inr [(33,0x1dc1dc0000000000000000000000000000000000000000000000000000000000000000000001dc000000000)], .inr [(34,0x1dc1dc0000000000000000000000000000000000000000000000000000000000000000000000001dc000000000)], .inr [(33,0x1dc1dc0000000000000000000000000000000000000000000000000000000000000000000001dc000000000)], .inr [(31,0x1dc1dc0000000000000000000000000000000000000000000000000000000000000000000000001dc)], .inr [(31,0x1dc1dc0000000000000000000000000000000000000000000000000000000000000000000000001dc)], .inr [(30,0x1dc1dc0000000000000000000000000000000000000000000000000000000000000000000001dc)], .inr [(30,0x1dc1dc0000000000000000000000000000000000000000000000000000000000000000000001dc)], .inl 463, .inr [(24,0x1dc000000000000000000000000000000000000000000000000000000000)], .inr [(22,0x1dc1dc000000000000000000000000000000000000000000000000000)], .inr [(21,0x1dc000000000000000000000000000000000000000000000000000)], .inr [(19,0x1dc1dc000000000000000000000000000000000000000000)], .inr [(20,0x1dc1dc000000000000000000000000000000000000000000000)], .inr [(18,0x1dc000000000000000000000000000000000000000000)], .inr [(18,0x1dc000000000000000000000000000000000000000000)], .inr [(19,0x1dc1dc000000000000000000000000000000000000000000)], .inr [(17,0x1dc1dc000000000000000000000000000000000000000)], .inr [(17,0x1dc1dc000000000000000000000000000000000000000)], .inr [(14,0x1dc1dc000000000000000000000000000)], .inr [(14,0x1dc1dc000000000000000000000000000)], .inr [(12,0x1dc000000000000000000000000)], .inr [(12,0x1dc000000000000000000000000)], .inr [(12,0x1dc1dc000000000000000000000000)], .inr [(12,0x1dc1dc000000000000000000000000)], .inr [(8,0x1dc000000000000)], .inr [(7,0x1dc000000000)], .inr [(7,0x1dc000000000)], .inr [(7,0x1dc1dc000000000)], .inr [(7,0x1dc1dc000000000)], .inr [(4,0x1dc)], .inr [(4,0x1dc)], .inr [(4,0x1dc1dc)], .inr [(4,0x1dc1dc)], .inl 463, .inl 463, .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(33,0x1dc1dc0000000000000000000000000000000000000000000000000000000000000000000000001dc000000)], .inr [(34,0x1dc1dc0000000000000000000000000000000000000000000000000000000000000000000000001dc000000000)], .inr [(33,0x1dc1dc0000000000000000000000000000000000000000000000000000000000000000000001dc000000000)], .inr [(34,0x1dc1dc0000000000000000000000000000000000000000000000000000000000000000000000001dc000000000)], .inr [(33,0x1dc1dc0000000000000000000000000000000000000000000000000000000000000000000001dc000000000)], .inr [(31,0x1dc1dc0000000000000000000000000000000000000000000000000000000000000000000000001dc)], .inr [(31,0x1dc1dc0000000000000000000000000000000000000000000000000000000000000000000000001dc)], .inr [(30,0x1dc1dc0000000000000000000000000000000000000000000000000000000000000000000001dc)], .inr [(30,0x1dc1dc0000000000000000000000000000000000000000000000000000000000000000000001dc)], .inl 463, .inr [(25,0x1dc000000000000000000000000000000000000000000000000000000000000)], .inr [(22,0x1dc1dc000000000000000000000000000000000000000000000000000)], .inr [(21,0x1dc000000000000000000000000000000000000000000000000000)], .inr [(19,0x1dc1dc000000000000000000000000000000000000000000)], .inr [(20,0x1dc1dc000000000000000000000000000000000000000000000)], .inr [(18,0x1dc000000000000000000000000000000000000000000)], .inr [(18,0x1dc000000000000000000000000000000000000000000)], .inr [(19,0x1dc1dc000000000000000000000000000000000000000000)], .inr [(17,0x1dc1dc000000000000000000000000000000000000000)], .inr [(17,0x1dc1dc000000000000000000000000000000000000000)], .inr [(14,0x1dc1dc000000000000000000000000000)], .inr [(14,0x1dc1dc000000000000000000000000000)], .inr [(12,0x1dc000000000000000000000000)], .inr [(12,0x1dc000000000000000000000000)], .inr [(12,0x1dc1dc000000000000000000000000)], .inr [(12,0x1dc1dc000000000000000000000000)], .inr [(8,0x1dc000000000000)], .inr [(7,0x1dc000000000)], .inr [(7,0x1dc000000000)], .inr [(7,0x1dc1dc000000000)], .inr [(7,0x1dc1dc000000000)], .inr [(4,0x1dc)], .inr [(4,0x1dc)], .inr [(4,0x1dc1dc)], .inr [(4,0x1dc1dc)], .inl 463, .inl 463, .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(34,0x1dc1dc0000000000000000000000000000000000000000000000000000000000000000000000001dc000000000)], .inr [(32,0x1dc1dc0000000000000000000000000000000000000000000000000000000000000000000000000001dc)], .inr [(31,0x1dc1dc0000000000000000000000000000000000000000000000000000000000000000000000001dc)], .inr [(31,0x1dc1dc0000000000000000000000000000000000000000000000000000000000000000000000001dc)], .inr [(31,0x1dc1dc0000000000000000000000000000000000000000000000000000000000000000000000001dc)], .inl 463, .inr [(25,0x1dc000000000000000000000000000000000000000000000000000000000000)], .inr [(23,0x1dc1dc000000000000000000000000000000000000000000000000000000)], .inr [(21,0x1dc000000000000000000000000000000000000000000000000000)], .inr [(21,0x1dc000000000000000000000000000000000000000000000000000)], .inr [(21,0x1dc1dc000000000000000000000000000000000000000000000000)], .inr [(19,0x1dc000000000000000000000000000000000000000000000)], .inr [(19,0x1dc000000000000000000000000000000000000000000000)], .inr [(20,0x1dc1dc000000000000000000000000000000000000000000000)], .inr [(18,0x1dc1dc000000000000000000000000000000000000000000)], .inr [(18,0x1dc1dc000000000000000000000000000000000000000000)], .inr [(15,0x1dc1dc000000000000000000000000000000)], .inr [(15,0x1dc1dc000000000000000000000000000000)], .inr [(13,0x1dc000000000000000000000000000)], .inr [(13,0x1dc000000000000000000000000000)], .inr [(13,0x1dc1dc000000000000000000000000000)], .inr [(13,0x1dc1dc000000000000000000000000000)], .inr [(8,0x1dc000000000000)], .inr [(8,0x1dc000000000000)], .inr [(7,0x1dc000000000)], .inr [(7,0x1dc000000000)], .inr [(7,0x1dc1dc000000000)], .inr [(7,0x1dc1dc000000000)], .inr [(4,0x1dc)], .inr [(4,0x1dc)], .inr [(4,0x1dc1dc)], .inr [(4,0x1dc1dc)], .inl 463, .inl 463, .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(35,0x1dc1dc0000000000000000000000000000000000000000000000000000000000000000000000000001dc000000000)], .inr [(34,0x1dc1dc0000000000000000000000000000000000000000000000000000000000000000000000001dc000000000)], .inr [(32,0x1dc1dc0000000000000000000000000000000000000000000000000000000000000000000000000001dc)], .inr [(31,0x1dc1dc0000000000000000000000000000000000000000000000000000000000000000000000001dc)], .inr [(31,0x1dc1dc0000000000000000000000000000000000000000000000000000000000000000000000001dc)], .inr [(31,0x1dc1dc0000000000000000000000000000000000000000000000000000000000000000000000001dc)], .inl 463, .inr [(26,0x1dc000000000000000000000000000000000000000000000000000000000000000)], .inr [(22,0x1dc1dc000000000000000000000000000000000000000000000000000)], .inr [(21,0x1dc000000000000000000000000000000000000000000000000000)], .inr [(21,0x1dc000000000000000000000000000000000000000000000000000)], .inr [(20,0x1dc1dc000000000000000000000000000000000000000000000)], .inr [(19,0x1dc000000000000000000000000000000000000000000000)], .inr [(19,0x1dc000000000000000000000000000000000000000000000)], .inr [(20,0x1dc1dc000000000000000000000000000000000000000000000)], .inr [(18,0x1dc1dc000000000000000000000000000000000000000000)], .inr [(18,0x1dc1dc000000000000000000000000000000000000000000)], .inr [(15,0x1dc1dc000000000000000000000000000000)], .inr [(15,0x1dc1dc000000000000000000000000000000)], .inr [(13,0x1dc000000000000000000000000000)], .inr [(13,0x1dc000000000000000000000000000)], .inr [(13,0x1dc1dc000000000000000000000000000)], .inr [(13,0x1dc1dc000000000000000000000000000)], .inr [(8,0x1dc000000000000)], .inr [(8,0x1dc000000000000)], .inr [(7,0x1dc000000000)], .inr [(7,0x1dc000000000)], .inr [(7,0x1dc1dc000000000)], .inr [(7,0x1dc1dc000000000)], .inr [(4,0x1dc)], .inr [(4,0x1dc)], .inr [(4,0x1dc1dc)], .inr [(4,0x1dc1dc)], .inl 463, .inl 463, .inr [], .inr [], .inr [], .inr []]])
private def part3 : List Nat × StartCommands :=
  ([4680, 4688, 4738, 4768, 4800, 4866],[.inr [.inr [(34,0x1dc1dc0000000000000000000000000000000000000000000000000000000000000000000000001dc000000000)], .inr [(33,0x1dc1dc0000000000000000000000000000000000000000000000000000000000000000000001dc000000000)], .inr [(31,0x1dc1dc0000000000000000000000000000000000000000000000000000000000000000000000001dc)], .inr [(31,0x1dc1dc0000000000000000000000000000000000000000000000000000000000000000000000001dc)], .inr [(30,0x1dc1dc0000000000000000000000000000000000000000000000000000000000000000000001dc)], .inr [(30,0x1dc1dc0000000000000000000000000000000000000000000000000000000000000000000001dc)], .inl 463, .inr [(24,0x1dc000000000000000000000000000000000000000000000000000000000)], .inr [(21,0x1dc1dc000000000000000000000000000000000000000000000000)], .inr [(21,0x1dc000000000000000000000000000000000000000000000000000)], .inr [(20,0x1dc000000000000000000000000000000000000000000000000)], .inr [(19,0x1dc1dc000000000000000000000000000000000000000000)], .inr [(20,0x1dc1dc000000000000000000000000000000000000000000000)], .inr [(18,0x1dc000000000000000000000000000000000000000000)], .inr [(19,0x1dc1dc000000000000000000000000000000000000000000)], .inr [(17,0x1dc1dc000000000000000000000000000000000000000)], .inr [(17,0x1dc1dc000000000000000000000000000000000000000)], .inr [(14,0x1dc1dc000000000000000000000000000)], .inr [(14,0x1dc1dc000000000000000000000000000)], .inr [(12,0x1dc000000000000000000000000)], .inr [(12,0x1dc000000000000000000000000)], .inr [(12,0x1dc1dc000000000000000000000000)], .inr [(12,0x1dc1dc000000000000000000000000)], .inr [(8,0x1dc000000000000)], .inr [(7,0x1dc000000000)], .inr [(7,0x1dc000000000)], .inr [(7,0x1dc1dc000000000)], .inr [(7,0x1dc1dc000000000)], .inr [(4,0x1dc)], .inr [(4,0x1dc)], .inr [(4,0x1dc1dc)], .inr [(4,0x1dc1dc)], .inl 463, .inl 463, .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(34,0x1dc1dc0000000000000000000000000000000000000000000000000000000000000000000000001dc000000000)], .inr [(33,0x1dc1dc0000000000000000000000000000000000000000000000000000000000000000000001dc000000000)], .inr [(31,0x1dc1dc0000000000000000000000000000000000000000000000000000000000000000000000001dc)], .inr [(31,0x1dc1dc0000000000000000000000000000000000000000000000000000000000000000000000001dc)], .inr [(30,0x1dc1dc0000000000000000000000000000000000000000000000000000000000000000000001dc)], .inr [(30,0x1dc1dc0000000000000000000000000000000000000000000000000000000000000000000001dc)], .inl 463, .inr [(25,0x1dc000000000000000000000000000000000000000000000000000000000000)], .inr [(21,0x1dc1dc000000000000000000000000000000000000000000000000)], .inr [(20,0x1dc000000000000000000000000000000000000000000000000)], .inr [(21,0x1dc000000000000000000000000000000000000000000000000000)], .inr [(19,0x1dc1dc000000000000000000000000000000000000000000)], .inr [(20,0x1dc1dc000000000000000000000000000000000000000000000)], .inr [(18,0x1dc000000000000000000000000000000000000000000)], .inr [(19,0x1dc1dc000000000000000000000000000000000000000000)], .inr [(17,0x1dc1dc000000000000000000000000000000000000000)], .inr [(17,0x1dc1dc000000000000000000000000000000000000000)], .inr [(14,0x1dc1dc000000000000000000000000000)], .inr [(14,0x1dc1dc000000000000000000000000000)], .inr [(12,0x1dc000000000000000000000000)], .inr [(12,0x1dc000000000000000000000000)], .inr [(12,0x1dc1dc000000000000000000000000)], .inr [(12,0x1dc1dc000000000000000000000000)], .inr [(7,0x1dc000000000)], .inr [(8,0x1dc000000000000)], .inr [(7,0x1dc000000000)], .inr [(7,0x1dc1dc000000000)], .inr [(7,0x1dc1dc000000000)], .inr [(4,0x1dc)], .inr [(4,0x1dc)], .inr [(4,0x1dc1dc)], .inr [(4,0x1dc1dc)], .inl 463, .inl 463, .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(32,0x1dc1dc0000000000000000000000000000000000000000000000000000000000000000000000000001dc)], .inr [(31,0x1dc1dc0000000000000000000000000000000000000000000000000000000000000000000000001dc)], .inr [(31,0x1dc1dc0000000000000000000000000000000000000000000000000000000000000000000000001dc)], .inr [(31,0x1dc1dc0000000000000000000000000000000000000000000000000000000000000000000000001dc)], .inr [(31,0x1dc1dc0000000000000000000000000000000000000000000000000000000000000000000000001dc)], .inl 463, .inr [(25,0x1dc000000000000000000000000000000000000000000000000000000000000)], .inr [(23,0x1dc1dc000000000000000000000000000000000000000000000000000000)], .inr [(21,0x1dc000000000000000000000000000000000000000000000000000)], .inr [(21,0x1dc000000000000000000000000000000000000000000000000000)], .inr [(20,0x1dc1dc000000000000000000000000000000000000000000000)], .inr [(20,0x1dc1dc000000000000000000000000000000000000000000000)], .inr [(18,0x1dc000000000000000000000000000000000000000000)], .inr [(18,0x1dc000000000000000000000000000000000000000000)], .inr [(18,0x1dc1dc000000000000000000000000000000000000000000)], .inr [(18,0x1dc1dc000000000000000000000000000000000000000000)], .inr [(15,0x1dc1dc000000000000000000000000000000)], .inr [(15,0x1dc1dc000000000000000000000000000000)], .inr [(13,0x1dc000000000000000000000000000)], .inr [(13,0x1dc000000000000000000000000000)], .inr [(13,0x1dc1dc000000000000000000000000000)], .inr [(13,0x1dc1dc000000000000000000000000000)], .inr [(8,0x1dc000000000000)], .inr [(8,0x1dc000000000000)], .inr [(7,0x1dc000000000)], .inr [(7,0x1dc000000000)], .inr [(7,0x1dc1dc000000000)], .inr [(7,0x1dc1dc000000000)], .inr [(4,0x1dc)], .inr [(4,0x1dc)], .inr [(4,0x1dc1dc)], .inr [(4,0x1dc1dc)], .inl 463, .inl 463, .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(31,0x1dc1dc0000000000000000000000000000000000000000000000000000000000000000000000001dc)], .inr [(31,0x1dc1dc0000000000000000000000000000000000000000000000000000000000000000000000001dc)], .inr [(30,0x1dc1dc0000000000000000000000000000000000000000000000000000000000000000000001dc)], .inr [(30,0x1dc1dc0000000000000000000000000000000000000000000000000000000000000000000001dc)], .inr [(30,0x1dc1dc0000000000000000000000000000000000000000000000000000000000000000000001dc)], .inl 463, .inr [(24,0x1dc000000000000000000000000000000000000000000000000000000000)], .inr [(22,0x1dc1dc000000000000000000000000000000000000000000000000000)], .inr [(21,0x1dc000000000000000000000000000000000000000000000000000)], .inr [(21,0x1dc000000000000000000000000000000000000000000000000000)], .inr [(18,0x1dc1dc000000000000000000000000000000000000000)], .inr [(19,0x1dc1dc000000000000000000000000000000000000000000)], .inr [(17,0x1dc000000000000000000000000000000000000000)], .inr [(17,0x1dc000000000000000000000000000000000000000)], .inr [(19,0x1dc1dc000000000000000000000000000000000000000000)], .inr [(17,0x1dc1dc000000000000000000000000000000000000000)], .inr [(14,0x1dc1dc000000000000000000000000000)], .inr [(14,0x1dc1dc000000000000000000000000000)], .inr [(12,0x1dc000000000000000000000000)], .inr [(12,0x1dc000000000000000000000000)], .inr [(12,0x1dc1dc000000000000000000000000)], .inr [(12,0x1dc1dc000000000000000000000000)], .inr [(8,0x1dc000000000000)], .inr [(8,0x1dc000000000000)], .inr [(6,0x1dc000000)], .inr [(6,0x1dc000000)], .inr [(7,0x1dc1dc000000000)], .inr [(4,0x1dc)], .inr [(4,0x1dc)], .inr [(4,0x1dc1dc)], .inr [(4,0x1dc1dc)], .inl 463, .inl 463, .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(31,0x1dc1dc0000000000000000000000000000000000000000000000000000000000000000000000001dc)], .inr [(31,0x1dc1dc0000000000000000000000000000000000000000000000000000000000000000000000001dc)], .inr [(30,0x1dc1dc0000000000000000000000000000000000000000000000000000000000000000000001dc)], .inr [(30,0x1dc1dc0000000000000000000000000000000000000000000000000000000000000000000001dc)], .inr [(30,0x1dc1dc0000000000000000000000000000000000000000000000000000000000000000000001dc)], .inl 463, .inr [(24,0x1dc000000000000000000000000000000000000000000000000000000000)], .inr [(21,0x1dc1dc000000000000000000000000000000000000000000000000)], .inr [(20,0x1dc000000000000000000000000000000000000000000000000)], .inr [(20,0x1dc000000000000000000000000000000000000000000000000)], .inr [(19,0x1dc1dc000000000000000000000000000000000000000000)], .inr [(20,0x1dc1dc000000000000000000000000000000000000000000000)], .inr [(18,0x1dc000000000000000000000000000000000000000000)], .inr [(18,0x1dc000000000000000000000000000000000000000000)], .inr [(19,0x1dc1dc000000000000000000000000000000000000000000)], .inr [(17,0x1dc1dc000000000000000000000000000000000000000)], .inr [(14,0x1dc1dc000000000000000000000000000)], .inr [(14,0x1dc1dc000000000000000000000000000)], .inr [(12,0x1dc000000000000000000000000)], .inr [(12,0x1dc000000000000000000000000)], .inr [(12,0x1dc1dc000000000000000000000000)], .inr [(12,0x1dc1dc000000000000000000000000)], .inr [(7,0x1dc000000000)], .inr [(7,0x1dc000000000)], .inr [(7,0x1dc000000000)], .inr [(7,0x1dc000000000)], .inr [(7,0x1dc1dc000000000)], .inr [(4,0x1dc)], .inr [(4,0x1dc)], .inr [(4,0x1dc1dc)], .inr [(4,0x1dc1dc)], .inl 463, .inl 463, .inr [], .inr [], .inr [], .inr []],
  .inr [.inl 463, .inr [(25,0x1dc000000000000000000000000000000000000000000000000000000000000)], .inr [(23,0x1dc1dc000000000000000000000000000000000000000000000000000000)], .inr [(21,0x1dc000000000000000000000000000000000000000000000000000)], .inr [(21,0x1dc000000000000000000000000000000000000000000000000000)], .inr [(20,0x1dc1dc000000000000000000000000000000000000000000000)], .inr [(20,0x1dc1dc000000000000000000000000000000000000000000000)], .inr [(18,0x1dc000000000000000000000000000000000000000000)], .inr [(18,0x1dc000000000000000000000000000000000000000000)], .inr [(20,0x1dc1dc000000000000000000000000000000000000000000000)], .inr [(17,0x1dc1dc000000000000000000000000000000000000000)], .inr [(17,0x1dc1dc000000000000000000000000000000000000000)], .inr [(15,0x1dc1dc000000000000000000000000000000)], .inr [(13,0x1dc000000000000000000000000000)], .inr [(13,0x1dc000000000000000000000000000)], .inr [(13,0x1dc1dc000000000000000000000000000)], .inr [(13,0x1dc1dc000000000000000000000000000)], .inr [(8,0x1dc000000000000)], .inr [(8,0x1dc000000000000)], .inr [(7,0x1dc000000000)], .inr [(7,0x1dc000000000)], .inr [(7,0x1dc1dc000000000)], .inr [(7,0x1dc1dc000000000)], .inr [(4,0x1dc)], .inr [(4,0x1dc)], .inr [(4,0x1dc1dc)], .inr [(4,0x1dc1dc)], .inl 463, .inl 463, .inr [], .inr [], .inr [], .inr []]])
private def part4 : List Nat × StartCommands :=
  ([4868, 4872, 4880, 4896, 4928, 5138],[.inr [.inl 463, .inr [(26,0x1dc000000000000000000000000000000000000000000000000000000000000000)], .inr [(22,0x1dc1dc000000000000000000000000000000000000000000000000000)], .inr [(21,0x1dc000000000000000000000000000000000000000000000000000)], .inr [(21,0x1dc000000000000000000000000000000000000000000000000000)], .inr [(19,0x1dc1dc000000000000000000000000000000000000000000)], .inr [(21,0x1dc1dc000000000000000000000000000000000000000000000000)], .inr [(18,0x1dc000000000000000000000000000000000000000000)], .inr [(18,0x1dc000000000000000000000000000000000000000000)], .inr [(19,0x1dc1dc000000000000000000000000000000000000000000)], .inr [(17,0x1dc1dc000000000000000000000000000000000000000)], .inr [(17,0x1dc1dc000000000000000000000000000000000000000)], .inr [(15,0x1dc1dc000000000000000000000000000000)], .inr [(13,0x1dc000000000000000000000000000)], .inr [(13,0x1dc000000000000000000000000000)], .inr [(13,0x1dc1dc000000000000000000000000000)], .inr [(13,0x1dc1dc000000000000000000000000000)], .inr [(8,0x1dc000000000000)], .inr [(8,0x1dc000000000000)], .inr [(7,0x1dc000000000)], .inr [(7,0x1dc000000000)], .inr [(7,0x1dc1dc000000000)], .inr [(7,0x1dc1dc000000000)], .inr [(4,0x1dc)], .inr [(4,0x1dc)], .inr [(4,0x1dc1dc)], .inr [(4,0x1dc1dc)], .inl 463, .inl 463, .inr [], .inr [], .inr [], .inr []],
  .inr [.inl 463, .inr [(24,0x1dc000000000000000000000000000000000000000000000000000000000)], .inr [(21,0x1dc1dc000000000000000000000000000000000000000000000000)], .inr [(21,0x1dc000000000000000000000000000000000000000000000000000)], .inr [(20,0x1dc000000000000000000000000000000000000000000000000)], .inr [(18,0x1dc1dc000000000000000000000000000000000000000)], .inr [(19,0x1dc1dc000000000000000000000000000000000000000000)], .inr [(18,0x1dc000000000000000000000000000000000000000000)], .inr [(17,0x1dc000000000000000000000000000000000000000)], .inr [(18,0x1dc1dc000000000000000000000000000000000000000)], .inr [(16,0x1dc1dc000000000000000000000000000000000000)], .inr [(16,0x1dc1dc000000000000000000000000000000000000)], .inr [(14,0x1dc1dc000000000000000000000000000)], .inr [(14,0x1dc1dc000000000000000000000000000)], .inr [(12,0x1dc000000000000000000000000)], .inr [(12,0x1dc1dc000000000000000000000000)], .inr [(12,0x1dc1dc000000000000000000000000)], .inr [(8,0x1dc000000000000)], .inr [(7,0x1dc000000000)], .inr [(7,0x1dc000000000)], .inr [(6,0x1dc000000)], .inr [(6,0x1dc1dc000000)], .inr [(6,0x1dc1dc000000)], .inr [(4,0x1dc)], .inr [(4,0x1dc1dc)], .inr [(4,0x1dc1dc)], .inl 463, .inl 463, .inr [], .inr [], .inr [], .inr []],
  .inr [.inl 463, .inr [(25,0x1dc000000000000000000000000000000000000000000000000000000000000)], .inr [(21,0x1dc1dc000000000000000000000000000000000000000000000000)], .inr [(20,0x1dc000000000000000000000000000000000000000000000000)], .inr [(21,0x1dc000000000000000000000000000000000000000000000000000)], .inr [(18,0x1dc1dc000000000000000000000000000000000000000)], .inr [(19,0x1dc1dc000000000000000000000000000000000000000000)], .inr [(17,0x1dc000000000000000000000000000000000000000)], .inr [(18,0x1dc000000000000000000000000000000000000000000)], .inr [(18,0x1dc1dc000000000000000000000000000000000000000)], .inr [(16,0x1dc1dc000000000000000000000000000000000000)], .inr [(16,0x1dc1dc000000000000000000000000000000000000)], .inr [(14,0x1dc1dc000000000000000000000000000)], .inr [(14,0x1dc1dc000000000000000000000000000)], .inr [(12,0x1dc000000000000000000000000)], .inr [(12,0x1dc1dc000000000000000000000000)], .inr [(12,0x1dc1dc000000000000000000000000)], .inr [(7,0x1dc000000000)], .inr [(8,0x1dc000000000000)], .inr [(6,0x1dc000000)], .inr [(7,0x1dc000000000)], .inr [(6,0x1dc1dc000000)], .inr [(6,0x1dc1dc000000)], .inr [(4,0x1dc)], .inr [(4,0x1dc1dc)], .inr [(4,0x1dc1dc)], .inl 463, .inl 463, .inr [], .inr [], .inr [], .inr []],
  .inr [.inl 463, .inr [(24,0x1dc000000000000000000000000000000000000000000000000000000000)], .inr [(22,0x1dc1dc000000000000000000000000000000000000000000000000000)], .inr [(21,0x1dc000000000000000000000000000000000000000000000000000)], .inr [(21,0x1dc000000000000000000000000000000000000000000000000000)], .inr [(18,0x1dc1dc000000000000000000000000000000000000000)], .inr [(19,0x1dc1dc000000000000000000000000000000000000000000)], .inr [(17,0x1dc000000000000000000000000000000000000000)], .inr [(17,0x1dc000000000000000000000000000000000000000)], .inr [(18,0x1dc1dc000000000000000000000000000000000000000)], .inr [(17,0x1dc1dc000000000000000000000000000000000000000)], .inr [(16,0x1dc1dc000000000000000000000000000000000000)], .inr [(14,0x1dc1dc000000000000000000000000000)], .inr [(14,0x1dc1dc000000000000000000000000000)], .inr [(12,0x1dc000000000000000000000000)], .inr [(12,0x1dc000000000000000000000000)], .inr [(12,0x1dc1dc000000000000000000000000)], .inr [(8,0x1dc000000000000)], .inr [(8,0x1dc000000000000)], .inr [(6,0x1dc000000)], .inr [(6,0x1dc000000)], .inr [(7,0x1dc1dc000000000)], .inr [(6,0x1dc1dc000000)], .inr [(4,0x1dc)], .inr [(4,0x1dc)], .inr [(4,0x1dc1dc)], .inl 463, .inl 463, .inr [], .inr [], .inr [], .inr []],
  .inr [.inl 463, .inr [(24,0x1dc000000000000000000000000000000000000000000000000000000000)], .inr [(21,0x1dc1dc000000000000000000000000000000000000000000000000)], .inr [(20,0x1dc000000000000000000000000000000000000000000000000)], .inr [(20,0x1dc000000000000000000000000000000000000000000000000)], .inr [(19,0x1dc1dc000000000000000000000000000000000000000000)], .inr [(20,0x1dc1dc000000000000000000000000000000000000000000000)], .inr [(18,0x1dc000000000000000000000000000000000000000000)], .inr [(18,0x1dc000000000000000000000000000000000000000000)], .inr [(18,0x1dc1dc000000000000000000000000000000000000000)], .inr [(16,0x1dc1dc000000000000000000000000000000000000)], .inr [(17,0x1dc1dc000000000000000000000000000000000000000)], .inr [(14,0x1dc1dc000000000000000000000000000)], .inr [(14,0x1dc1dc000000000000000000000000000)], .inr [(12,0x1dc000000000000000000000000)], .inr [(12,0x1dc000000000000000000000000)], .inr [(12,0x1dc1dc000000000000000000000000)], .inr [(7,0x1dc000000000)], .inr [(7,0x1dc000000000)], .inr [(7,0x1dc000000000)], .inr [(7,0x1dc000000000)], .inr [(6,0x1dc1dc000000)], .inr [(7,0x1dc1dc000000000)], .inr [(4,0x1dc)], .inr [(4,0x1dc)], .inr [(4,0x1dc1dc)], .inl 463, .inl 463, .inr [], .inr [], .inr [], .inr []],
  .inl 463])
private def part5 : List Nat × StartCommands :=
  ([5140, 5154, 5160, 5168, 5186, 5188],[.inr [.inr [(18,0x1dc000000000000000000000000000000000000000000)], .inr [(17,0x0)], .inr [(17,0x1dc000000000000000000000000000000000000000)], .inr [(16,0x0)], .inr [(17,0x1dc000000000000000000000000000000000000000)], .inr [(15,0x1dc000000000000000000000000000000000000)], .inr [(15,0x1dc000000000000000000000000000000000000)], .inr [(14,0x1dc000000000000000000000000000000)], .inr [(12,0x0)], .inr [(12,0x1dc000000000000000000000000000)], .inr [(12,0x1dc000000000000000000000000000)], .inr [(7,0x0)], .inr [(8,0x1dc000000000000)], .inr [(6,0x0)], .inr [(7,0x1dc000000000)], .inr [(6,0x1dc000000000)], .inr [(6,0x1dc000000000)], .inr [(3,0x0)], .inr [(4,0x1dc)], .inr [(3,0x1dc)], .inr [(3,0x1dc)], .inl 463, .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(16,0x1dc1dc000000000000000000000000000000000000)], .inr [(14,0x1dc000000000000000000000000000000000)], .inr [(14,0x1dc000000000000000000000000000000000)], .inr [(15,0x1dc1dc000000000000000000000000000000000000)], .inr [(14,0x1dc1dc000000000000000000000000000000)], .inr [(12,0x1dc000000000000000000000000000)], .inr [(12,0x1dc000000000000000000000000000)], .inr [(12,0x1dc1dc000000000000000000000000000)], .inr [(8,0x1dc000000000000)], .inr [(8,0x1dc000000000000)], .inr [(6,0x1dc000000000)], .inr [(6,0x1dc000000000)], .inr [(7,0x1dc1dc000000000)], .inr [(6,0x1dc1dc000000000)], .inr [(3,0x1dc)], .inr [(3,0x1dc)], .inr [(4,0x1dc1dc)], .inr [(3,0x1dc1dc)], .inl 463, .inl 463, .inr [], .inr [], .inr []],
  .inr [.inr [(14,0x1dc000000000000000000000000000000000)], .inr [(15,0x1dc000000000000000000000000000000000000)], .inr [(13,0x0)], .inr [(15,0x1dc000000000000000000000000000000000000)], .inr [(13,0x1dc000000000000000000000000000000000)], .inr [(12,0x1dc000000000000000000000000000)], .inr [(12,0x1dc000000000000000000000000000)], .inr [(10,0x0)], .inr [(10,0x1dc000000000000000000000000)], .inr [(7,0x0)], .inr [(6,0x1dc000000000)], .inr [(5,0x0)], .inr [(6,0x1dc000000000)], .inr [(5,0x1dc000000000)], .inr [(3,0x1dc)], .inr [(2,0x0)], .inr [(3,0x1dc)], .inr [(2,0x1dc)], .inl 463, .inr [], .inr [], .inr []],
  .inr [.inr [(14,0x1dc000000000000000000000000000000000)], .inr [(15,0x1dc000000000000000000000000000000000000)], .inr [(13,0x0)], .inr [(15,0x1dc000000000000000000000000000000000000)], .inr [(13,0x1dc000000000000000000000000000000000)], .inr [(12,0x1dc000000000000000000000000000)], .inr [(12,0x1dc000000000000000000000000000)], .inr [(10,0x0)], .inr [(10,0x1dc000000000000000000000000)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(6,0x1dc000000000)], .inr [(6,0x1dc000000000)], .inr [(5,0x1dc000000000)], .inr [(2,0x0)], .inr [(3,0x1dc)], .inr [(3,0x1dc)], .inr [(2,0x1dc)], .inl 463, .inr [], .inr [], .inr []],
  .inr [.inr [(15,0x1dc1dc000000000000000000000000000000000000)], .inr [(14,0x1dc1dc000000000000000000000000000000)], .inr [(12,0x1dc000000000000000000000000000)], .inr [(12,0x1dc000000000000000000000000000)], .inr [(12,0x1dc1dc000000000000000000000000000)], .inr [(7,0x1dc000000000000)], .inr [(7,0x1dc000000000000)], .inr [(7,0x1dc000000000)], .inr [(7,0x1dc000000000)], .inr [(6,0x1dc1dc000000000)], .inr [(7,0x1dc1dc000000000)], .inr [(3,0x1dc)], .inr [(3,0x1dc)], .inr [(3,0x1dc1dc)], .inr [(4,0x1dc1dc)], .inl 463, .inl 463, .inr [], .inr [], .inr []],
  .inr [.inr [(17,0x1dc1dc000000000000000000000000000000000000000)], .inr [(15,0x1dc1dc000000000000000000000000000000000000)], .inr [(14,0x1dc1dc000000000000000000000000000000)], .inr [(12,0x1dc000000000000000000000000000)], .inr [(12,0x1dc000000000000000000000000000)], .inr [(12,0x1dc1dc000000000000000000000000000)], .inr [(7,0x1dc000000000000)], .inr [(7,0x1dc000000000000)], .inr [(7,0x1dc000000000)], .inr [(7,0x1dc000000000)], .inr [(6,0x1dc1dc000000000)], .inr [(7,0x1dc1dc000000000)], .inr [(3,0x1dc)], .inr [(3,0x1dc)], .inr [(3,0x1dc1dc)], .inr [(4,0x1dc1dc)], .inl 463, .inl 463, .inr [], .inr [], .inr []]])
private def part6 : List Nat × StartCommands :=
  ([5192, 5200, 5250, 5280, 5312, 5378],[.inr [.inr [(15,0x1dc000000000000000000000000000000000000)], .inr [(13,0x1dc000000000000000000000000000000000)], .inr [(12,0x1dc000000000000000000000000000)], .inr [(12,0x1dc000000000000000000000000000)], .inr [(10,0x0)], .inr [(10,0x1dc000000000000000000000000)], .inr [(7,0x1dc000000000000)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(5,0x1dc000000000)], .inr [(6,0x1dc000000000)], .inr [(3,0x1dc)], .inr [(2,0x0)], .inr [(2,0x1dc)], .inr [(3,0x1dc)], .inl 463, .inr [], .inr [], .inr []],
  .inr [.inr [(15,0x1dc000000000000000000000000000000000000)], .inr [(13,0x1dc000000000000000000000000000000000)], .inr [(12,0x1dc000000000000000000000000000)], .inr [(12,0x1dc000000000000000000000000000)], .inr [(10,0x0)], .inr [(10,0x1dc000000000000000000000000)], .inr [(5,0x0)], .inr [(7,0x1dc000000000000)], .inr [(6,0x0)], .inr [(5,0x1dc000000000)], .inr [(6,0x1dc000000000)], .inr [(2,0x0)], .inr [(3,0x1dc)], .inr [(2,0x1dc)], .inr [(3,0x1dc)], .inl 463, .inr [], .inr [], .inr []],
  .inr [.inr [(14,0x1dc1dc000000000000000000000000000000)], .inr [(12,0x1dc000000000000000000000000000)], .inr [(12,0x1dc000000000000000000000000000)], .inr [(12,0x1dc1dc000000000000000000000000000)], .inr [(12,0x1dc1dc000000000000000000000000000)], .inr [(7,0x1dc000000000000)], .inr [(7,0x1dc000000000000)], .inr [(6,0x1dc000000000)], .inr [(6,0x1dc000000000)], .inr [(7,0x1dc1dc000000000)], .inr [(7,0x1dc1dc000000000)], .inr [(3,0x1dc)], .inr [(3,0x1dc)], .inr [(3,0x1dc1dc)], .inr [(3,0x1dc1dc)], .inl 463, .inl 463, .inr [], .inr [], .inr []],
  .inr [.inr [(12,0x1dc1dc000000000000000000000000000)], .inr [(12,0x1dc1dc000000000000000000000000000)], .inr [(10,0x1dc000000000000000000000000)], .inr [(10,0x1dc000000000000000000000000)], .inr [(10,0x1dc1dc000000000000000000000000)], .inr [(7,0x1dc000000000000)], .inr [(7,0x1dc000000000000)], .inr [(4,0x1dc000000)], .inr [(4,0x1dc000000)], .inr [(6,0x1dc1dc000000000)], .inr [(2,0x1dc)], .inr [(2,0x1dc)], .inr [(3,0x1dc1dc)], .inr [(2,0x1dc1dc)], .inl 463, .inl 463, .inr [], .inr []],
  .inr [.inr [(12,0x1dc1dc000000000000000000000000000)], .inr [(12,0x1dc1dc000000000000000000000000000)], .inr [(10,0x1dc000000000000000000000000)], .inr [(10,0x1dc000000000000000000000000)], .inr [(10,0x1dc1dc000000000000000000000000)], .inr [(5,0x1dc000000000)], .inr [(5,0x1dc000000000)], .inr [(6,0x1dc000000000)], .inr [(6,0x1dc000000000)], .inr [(6,0x1dc1dc000000000)], .inr [(2,0x1dc)], .inr [(2,0x1dc)], .inr [(2,0x1dc1dc)], .inr [(3,0x1dc1dc)], .inl 463, .inl 463, .inr [], .inr []],
  .inr [.inr [(7,0x1dc000000000000)], .inr [(7,0x1dc000000000000)], .inr [(6,0x1dc000000000)], .inr [(6,0x1dc000000000)], .inr [(6,0x1dc1dc000000000)], .inr [(6,0x1dc1dc000000000)], .inr [(4,0x1dc)], .inr [(4,0x1dc)], .inr [(4,0x1dc1dc)], .inr [(4,0x1dc1dc)], .inl 463, .inl 463, .inr [], .inr [], .inr []]])
private def part7 : List Nat × StartCommands :=
  ([5380, 5384, 5392, 5408, 5440, 6184],[.inr [.inr [(7,0x1dc000000000000)], .inr [(7,0x1dc000000000000)], .inr [(6,0x1dc000000000)], .inr [(6,0x1dc000000000)], .inr [(6,0x1dc1dc000000000)], .inr [(6,0x1dc1dc000000000)], .inr [(4,0x1dc)], .inr [(4,0x1dc)], .inr [(4,0x1dc1dc)], .inr [(4,0x1dc1dc)], .inl 463, .inl 463, .inr [], .inr [], .inr []],
  .inr [.inr [(7,0x1dc000000000000)], .inr [(5,0x0)], .inr [(6,0x1dc000000000)], .inr [(4,0x0)], .inr [(4,0x1dc000000)], .inr [(4,0x1dc000000)], .inr [(3,0x0)], .inr [(3,0x1dc)], .inr [(3,0x1dc)], .inl 463, .inr [], .inr [], .inr []],
  .inr [.inr [(5,0x0)], .inr [(7,0x1dc000000000000)], .inr [(4,0x0)], .inr [(6,0x1dc000000000)], .inr [(4,0x1dc000000)], .inr [(4,0x1dc000000)], .inr [(3,0x0)], .inr [(3,0x1dc)], .inr [(3,0x1dc)], .inl 463, .inr [], .inr [], .inr []],
  .inr [.inr [(7,0x1dc000000000000)], .inr [(7,0x1dc000000000000)], .inr [(4,0x1dc000000)], .inr [(4,0x1dc000000)], .inr [(6,0x1dc1dc000000000)], .inr [(4,0x1dc1dc000000)], .inr [(3,0x1dc)], .inr [(3,0x1dc)], .inr [(3,0x1dc1dc)], .inl 463, .inl 463, .inr [], .inr []],
  .inr [.inr [(5,0x1dc000000000)], .inr [(5,0x1dc000000000)], .inr [(6,0x1dc000000000)], .inr [(6,0x1dc000000000)], .inr [(4,0x1dc1dc000000)], .inr [(6,0x1dc1dc000000000)], .inr [(3,0x1dc)], .inr [(3,0x1dc)], .inr [(3,0x1dc1dc)], .inl 463, .inl 463, .inr [], .inr []],
  .inr [.inr [(2,0x0)], .inr [(3,0x1dc000)], .inr [(2,0x0)], .inr [(2,0x1dc)], .inl 463, .inr [], .inr [], .inr []]])
private def part8 : List Nat × StartCommands :=
  ([6192, 6216, 6224, 6304, 6336, 6408],[.inr [.inr [(2,0x0)], .inr [(3,0x1dc000)], .inr [(2,0x0)], .inr [(2,0x1dc)], .inl 463, .inr [], .inr [], .inr []],
  .inr [.inr [(3,0x1dc000)], .inr [(2,0x0)], .inr [(2,0x1dc)], .inl 463, .inr [], .inr [], .inr []],
  .inr [.inr [(3,0x1dc000)], .inr [(2,0x0)], .inr [(2,0x1dc)], .inl 463, .inr [], .inr [], .inr []],
  .inr [.inr [(2,0x1dc)], .inr [(2,0x1dc)], .inr [(2,0x1dc1dc)], .inl 463, .inl 463, .inr [], .inr []],
  .inr [.inr [(2,0x1dc)], .inr [(2,0x1dc)], .inr [(2,0x1dc1dc)], .inl 463, .inl 463, .inr [], .inr []],
  .inr [.inl 463, .inr [], .inr [], .inr []]])
private def part9 : List Nat × StartCommands :=
  ([6416, 6432, 6464, 7176, 7184, 7200],[.inr [.inl 463, .inr [], .inr [], .inr []],
  .inr [.inl 463, .inl 463, .inr [], .inr []],
  .inr [.inl 463, .inl 463, .inr [], .inr []],
  .inl 463,
  .inl 463,
  .inr []])
private def part10 : List Nat × StartCommands :=
  ([7232, 7296, 7424],[.inr [],
  .inr [],
  .inr []])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check0 : checkPackedFirst [10, 36, 144, 2560, 4236] tables part0 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check1 : checkPackedFirst [10, 36, 144, 2560, 4236] tables part1 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check2 : checkPackedFirst [10, 36, 144, 2560, 4236] tables part2 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check3 : checkPackedFirst [10, 36, 144, 2560, 4236] tables part3 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check4 : checkPackedFirst [10, 36, 144, 2560, 4236] tables part4 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check5 : checkPackedFirst [10, 36, 144, 2560, 4236] tables part5 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check6 : checkPackedFirst [10, 36, 144, 2560, 4236] tables part6 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check7 : checkPackedFirst [10, 36, 144, 2560, 4236] tables part7 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check8 : checkPackedFirst [10, 36, 144, 2560, 4236] tables part8 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check9 : checkPackedFirst [10, 36, 144, 2560, 4236] tables part9 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check10 : checkPackedFirst [10, 36, 144, 2560, 4236] tables part10 = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec 0 3 [10, 36, 144, 2560, 4236] := by
  rw [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec]
  refine verified_parts [10, 36, 144, 2560, 4236] tables [part0, part1, part2, part3, part4, part5, part6, part7, part8, part9, part10] (by decide +kernel) (by decide +kernel) ?_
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

end E19InsideThirteenFourCheckedPart299

open OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5

namespace E19InsideThirteenFourCheckedPart431

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.Palette := []

private def part0 : List Nat × StartCommands :=
  ([5132, 5138, 5140, 5154, 5156, 5160],[.inl 11,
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
  ([5256, 5264, 5280, 5312, 6184, 6216],[.inl 11,
  .inl 11,
  .inr [.inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 11, .inl 11, .inl 11, .inl 15, .inl 15, .inl 15, .inl 11, .inl 11, .inl 11],
  .inr [.inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 27, .inl 27, .inl 27, .inl 27, .inl 27, .inl 27],
  .inl 383,
  .inl 383])
private def part3 : List Nat × StartCommands :=
  ([6224, 6280, 6288, 6304, 6336, 6408],[.inl 383,
  .inl 383,
  .inl 383,
  .inl 383,
  .inl 383,
  .inl 383])
private def part4 : List Nat × StartCommands :=
  ([6416, 6464, 6664, 6672, 6720, 7176],[.inl 383,
  .inl 383,
  .inl 27,
  .inl 27,
  .inl 27,
  .inl 27])
private def part5 : List Nat × StartCommands :=
  ([7184, 7200, 7232, 7296],[.inl 27,
  .inl 27,
  .inl 27,
  .inl 383])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check0 : checkPackedFirst [10, 48, 640, 1280, 4896] tables part0 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check1 : checkPackedFirst [10, 48, 640, 1280, 4896] tables part1 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check2 : checkPackedFirst [10, 48, 640, 1280, 4896] tables part2 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check3 : checkPackedFirst [10, 48, 640, 1280, 4896] tables part3 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check4 : checkPackedFirst [10, 48, 640, 1280, 4896] tables part4 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check5 : checkPackedFirst [10, 48, 640, 1280, 4896] tables part5 = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec 0 3 [10, 48, 640, 1280, 4896] := by
  rw [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec]
  refine verified_parts [10, 48, 640, 1280, 4896] tables [part0, part1, part2, part3, part4, part5] (by decide +kernel) (by decide +kernel) ?_
  intro part hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact check0
  · exact check1
  · exact check2
  · exact check3
  · exact check4
  · exact check5

end E19InsideThirteenFourCheckedPart431

open OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5

namespace E19InsideThirteenFourCheckedPart438

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.Palette := [(3175219242501, [(18,0x12a0220049098010c080042820010902004221000c800083104000c202002840010a0800223001008a0200150008051020014280004c0010128)]),
(90729392278025, [(18,0x813080004a80008124000242808010900044220800c802103080100a400402840110a0900023000808a0010150001051010014200204c2000128)]),
(39425216369426, [(14,0x20114080042400090880103100210c202002900800a1020428200108c0040228800051004014200104c0050128)]),
(55021129040025, [(7,0x843002010900023201000a42000144040050a000128)]),
(57365733549228, [(10,0x1308000445040010a00204240200c804003100800a100042820040508002130)]),
(109544426144046, [(10,0x8308020045002010a08004224000c800083102000a4000228420008c0800144)]),
(32453352050098, [(3,0x84300080a40004150)]),
(70586657506099, [(3,0x2a800021140400144)])]

private def part0 : List Nat × StartCommands :=
  ([4364, 4370, 4372, 4386, 4388, 4392],[.inl 39,
  .inl 39,
  .inl 39,
  .inl 39,
  .inl 39,
  .inr [.inr [(36,0x3403400003403418c00018c18c18c03403418c18c00003403400003400000000003403403400006a00000000000001e01e01e01e01e)], .inr [(36,0x340340000340341ea00019e19e19e03403418c18c00003403400003400000000003403403400006a00000000000001e01e01e01e01e)], .inr [(34,0x3403400003403418c00018c18c18c03418c00003403403403400000000003403403406a06a00000000000001e01e01e01e01e)], .inl 17, .inl 17, .inl 17, .inl 17, .inl 17, .inr [(27,0x18c18c00018c18c18c00018c18c18c18c18c00003403400004204200000003403403406a06a000000)], .inr [(27,0x18c18c00018c18c18c18c18c18c18c18c18c18c18c00003400004204200000000003403403400006a)], .inr [(27,0x1b41c20001b41b41ea18c18c18c18c18c18c18c18c00003400004204200000000003403403400006a)], .inr [(25,0x18c18c00018c18c18c18c18c18c18c18c18c03403400004204200000000003403403406a06a)], .inl 93, .inl 93, .inr [(24,0x18c18c18c18c18c00018c18c18c18c18c18c000034034000034034000000000034034034)], .inl 39, .inl 39, .inl 39, .inl 39, .inl 39, .inl 39, .inl 39, .inl 39, .inl 39, .inl 39, .inl 39, .inl 39, .inl 383, .inl 383, .inl 39, .inl 39, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 39, .inl 39, .inl 39, .inl 39, .inl 39]])
private def part1 : List Nat × StartCommands :=
  ([4400, 4418, 4420, 4432, 4620, 4626],[.inr [.inr [(36,0x18c18c00018c18c18c00018c18c18c18c18c18c18c00005805800004200000000004204204200006a00000000000001e01e01e01e01e)], .inr [(36,0x1d81c20001c21c21ea00019e19e19e18c18c18c18c00005805800004200000000004204204200006a00000000000001e01e01e01e01e)], .inl 17, .inl 17, .inl 17, .inl 17, .inl 17, .inr [(28,0x18c18c00018c18c18c00018c18c18c18c18c00005805800001e01e00000001e01e01e06a06a000000000)], .inr [(27,0x18c18c00018c18c18c18c18c18c18c18c18c18c18c00005800004204200000000004204204200006a)], .inr [(27,0x1d81c20001c21c21ea18c18c18c18c18c18c18c18c00005800004204200000000004204204200006a)], .inr [(26,0x18c18c00018c18c18c18c18c18c18c18c18c05805800004204200000000004204204200006a06a)], .inl 93, .inl 93, .inr [(24,0x18c18c00018c18c00018c18c18c18c18c18c000058058000042042000000000042042042)], .inl 53, .inl 53, .inl 53, .inr [(18,0x18c18c18c18c18c00018c18c18c18c18c18c18c18c000058000042)], .inr [(18,0x1d81c218c18c18c00018c18c18c18c18c18c18c18c000058000042)], .inr [(18,0x18c18c18c18c00018c18c18c18c18c18c18c000058058000042042)], .inl 53, .inl 53, .inr [(14,0x18c18c18c18c18c18c18c18c18c18c18c18c058058)], .inl 75, .inl 75, .inr [(12,0x18c00018c18c00018c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inr [.inl 17, .inl 17, .inl 17, .inl 17, .inl 17, .inr [(30,0x18c18c00018c18c18c00018c18c18c18c18c18c18c00005805800001e00000000001e01e01e00006a000000000)], .inr [(29,0x18c18c00018c18c18c00018c18c18c18c18c18c18c00005805800004200000000004204204200006a000000)], .inr [(31,0x18c18c00018c18c18c18c18c18c18c18c18c18c18c18c18c00005800004200000000000004204204200000000006a)], .inr [(30,0x1d81c20001c21c21ea18c18c18c18c18c18c18c18c18c18c000058000042000000000000042042042000000000)], .inr [(28,0x18c18c00018c18c18c18c18c18c18c18c18c18c18c05805800004200000000000004204204200000006a)], .inl 93, .inr [(26,0x18c18c00018c18c00018c18c18c18c18c18c18c18c000058058000042000000000000042042042)], .inr [(26,0x18c18c00018c18c00018c18c18c18c18c18c18c18c000058058000042000000000000042042042)], .inr [(26,0x18c18c00018c18c00018c18c18c18c18c18c18c18c000058058000042000000000000042042042)], .inl 53, .inl 53, .inl 53, .inr [(20,0x18c18c18c18c18c00018c18c18c18c18c18c18c18c18c18c000058000042)], .inr [(19,0x1d81c218c18c18c00018c18c18c18c18c18c18c18c18c18c000058000)], .inr [(19,0x18c18c18c18c00018c18c18c18c18c18c18c18c18c000058058000042)], .inr [(17,0x18c18c18c18c00018c18c18c18c18c18c18c18c18c058058042)], .inl 53, .inr [(16,0x18c18c18c18c18c18c18c18c18c18c18c18c18c18c058058)], .inl 75, .inl 75, .inr [(14,0x18c00018c18c00018c18c18c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inr [.inl 17, .inl 17, .inl 17, .inl 17, .inl 17, .inr [(30,0x1d819e00019e19e1ea00019e18c18c18c18c18c18c00005805800001e00000000001e01e01e00006a000000000)], .inr [(29,0x1d81c20001c21c21ea00019e18c18c18c18c18c18c00005805800004200000000004204204200006a000000)], .inr [(30,0x1d81c20001c21c21ea19e19e19e18c18c18c18c18c18c18c000058000042000000000000042042042000000000)], .inr [(31,0x1d81c20001c21c21ea19e19e19e18c18c18c18c18c18c18c00005800004200000000000004204204200000000006a)], .inr [(28,0x1d81c20001c21c21ea19e19e18c18c18c18c18c18c05805800004200000000000004204204200000006a)], .inl 93, .inr [(26,0x1d81c20001c21c200019e19e18c18c18c18c18c18c000058058000042000000000000042042042)], .inr [(26,0x1d81c20001c21c200019e19e18c18c18c18c18c18c000058058000042000000000000042042042)], .inr [(26,0x1d81c20001c21c200019e19e18c18c18c18c18c18c000058058000042000000000000042042042)], .inl 53, .inl 53, .inl 53, .inr [(19,0x1d81c21c21c21ea00019e19e19e18c18c18c18c18c18c18c000058000)], .inr [(20,0x1d81c21c21c21ea00019e19e19e18c18c18c18c18c18c18c000058000042)], .inr [(19,0x1d81c21c21ea00019e19e19e18c18c18c18c18c18c000058058000042)], .inr [(17,0x1d81c21c21ea00019e19e19e18c18c18c18c18c18c058058042)], .inl 53, .inr [(16,0x1d80001c21ea00019e19e19e18c18c18c18c18c18c058058)], .inl 75, .inl 75, .inr [(14,0x1c20001c21ea00019e19e19e18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 401, .inl 401, .inl 401, .inr [(4,0x1c20001c21c2)], .inl 477, .inl 437, .inl 437, .inr [], .inl 437, .inl 459],
  .inr [.inl 17, .inl 17, .inl 17, .inl 17, .inl 17, .inr [(28,0x18c18c00018c18c18c00018c18c18c18c18c00005805801e01e00000000001e01e01e06a06a000000000)], .inr [(28,0x18c18c00018c18c18c00018c18c18c18c18c00005805804204200000000004204204200006a06a000000)], .inr [(28,0x18c18c00018c18c18c18c18c18c18c18c18c18c18c00005804204200000000000004204204200000006a)], .inr [(28,0x1d81c20001c21c21ea18c18c18c18c18c18c18c18c00005804204200000000000004204204200000006a)], .inr [(27,0x18c18c00018c18c18c18c18c18c18c18c18c05805804204200000000000004204204200000006a06a)], .inl 93, .inl 93, .inr [(24,0x18c18c00018c18c00018c18c18c18c18c18c000058058042042000000000000042042042)], .inr [(24,0x18c18c00018c18c00018c18c18c18c18c18c000058058042042000000000000042042042)], .inl 53, .inl 53, .inl 53, .inr [(17,0x18c18c18c18c18c00018c18c18c18c18c18c18c18c000058042)], .inr [(17,0x1d81c218c18c18c00018c18c18c18c18c18c18c18c000058042)], .inr [(17,0x18c18c18c18c00018c18c18c18c18c18c18c000058058042042)], .inr [(16,0x18c18c18c18c00018c18c18c18c18c18c18c058058042042)], .inl 53, .inl 53, .inl 75, .inl 75, .inr [(12,0x18c00018c18c00018c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inl 17,
  .inl 17])
private def part2 : List Nat × StartCommands :=
  ([4628, 4642, 4644, 4648, 4656, 4738],[.inl 17,
  .inl 17,
  .inl 17,
  .inr [.inr [(27,0x1e01e00001e01e18c01e18c18c18c18c18c01e18c00001e00001e01e00000000001e01e01e00006a)], .inr [(27,0x1e01e00001e01e1ea01e18c18c18c18c18c01e18c00001e00001e01e00000000001e01e01e00006a)], .inr [(25,0x1e01e00001e01e18c18c18c18c18c01e18c01e01e00001e01e01e00000001e01e01e06a06a)], .inl 93, .inl 93, .inr [(24,0x18c18c18c18c18c00018c18c18c18c18c18c00001e01e00001e01e00000000001e01e01e)], .inl 17, .inl 17, .inl 17, .inl 17, .inl 17, .inl 17, .inl 17, .inl 17, .inl 17, .inl 17, .inl 17, .inl 17, .inl 383, .inl 17, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 17, .inl 383, .inl 383, .inl 17, .inl 17, .inl 17, .inl 17, .inl 17],
  .inr [.inr [(27,0x18c18c00018c18c18c18c18c18c18c18c18c18c18c00005800004204200000000004204204200006a)], .inr [(27,0x1d81c20001c21c21ea18c18c18c18c18c18c18c18c00005800004204200000000004204204200006a)], .inl 93, .inl 93, .inr [(24,0x18c18c00018c18c00018c18c18c18c18c18c000058058000042042000000000042042042)], .inl 53, .inl 53, .inl 53, .inr [(18,0x18c18c18c18c18c00018c18c18c18c18c18c18c18c000058000042)], .inr [(18,0x1d81c218c18c18c00018c18c18c18c18c18c18c18c000058000042)], .inr [(18,0x18c18c18c18c00018c18c18c18c18c18c18c000058058000042042)], .inl 53, .inl 53, .inr [(14,0x18c00018c18c18c18c18c18c18c18c18c18c058058)], .inl 75, .inl 75, .inr [(12,0x18c00018c18c00018c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inr [.inl 93, .inl 93, .inr [(26,0x18c18c00018c18c18c18c18c18c18c18c18c18c18c000058000042042000000000000042042042)], .inr [(26,0x18c18c00018c18c18c18c18c18c18c18c18c18c18c000058000042042000000000000042042042)], .inl 53, .inl 53, .inl 53, .inr [(20,0x18c18c18c18c18c18c18c18c18c18c18c18c18c18c18c18c000058000042)], .inr [(19,0x1d81c218c18c18c18c18c18c18c18c18c18c18c18c18c18c000000042)], .inr [(19,0x18c18c18c18c18c18c18c18c18c18c18c18c18c18c000058000042042)], .inr [(17,0x18c18c18c18c18c18c18c18c18c18c18c18c18c18c058042042)], .inl 53, .inl 53, .inr [(15,0x18c18c18c18c18c18c18c18c18c18c18c18c18c18c058)], .inl 75, .inr [(14,0x18c00018c18c18c18c18c18c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383]])
private def part3 : List Nat × StartCommands :=
  ([4740, 4752, 4866, 4868, 4872, 4880],[.inr [.inl 93, .inl 93, .inr [(26,0x1d81c20001c21c218c18c18c18c18c18c18c18c18c000058000042042000000000000042042042)], .inr [(26,0x1d81c20001c21c218c18c18c18c18c18c18c18c18c000058000042042000000000000042042042)], .inl 53, .inl 53, .inl 53, .inr [(19,0x1d81c21c21c21ea18c18c18c18c18c18c18c18c18c18c18c000000042)], .inr [(20,0x1d81c21c21c21ea18c18c18c18c18c18c18c18c18c18c18c000058000042)], .inr [(19,0x1d81c21c21ea18c18c18c18c18c18c18c18c18c18c000058000042042)], .inr [(17,0x1d81c21c21ea18c18c18c18c18c18c18c18c18c18c058042042)], .inl 53, .inl 53, .inr [(15,0x1d80001c21ea18c18c18c18c18c18c18c18c18c18c058)], .inl 75, .inr [(14,0x1c20001c21ea18c18c18c18c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 477, .inl 437, .inl 437, .inr [], .inl 437, .inl 459],
  .inr [.inl 93, .inl 93, .inl 93, .inr [(24,0x18c18c00018c18c18c18c18c18c18c18c18c058058000042042000000000000042042042)], .inl 53, .inl 53, .inl 53, .inr [(17,0x18c18c18c18c18c18c18c18c18c18c18c18c18c18c058000042)], .inr [(17,0x1d81c218c18c18c18c18c18c18c18c18c18c18c18c058000042)], .inr [(17,0x18c18c18c18c18c18c18c18c18c18c18c18c058058000042042)], .inr [(16,0x18c18c18c18c18c18c18c18c18c18c18c18c058058042042)], .inl 53, .inl 53, .inr [(14,0x18c00018c18c18c18c18c18c18c18c18c18c058058)], .inl 75, .inl 75, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inl 93,
  .inl 93,
  .inr [.inl 53, .inl 53, .inl 53, .inr [(18,0x6a06a06a06a00018c06a18c18c06a18c18c18c18c000058000042)], .inr [(18,0x6a06a06a06a00018c06a18c18c06a18c18c18c18c000058000042)], .inr [(18,0x6a06a06a00018c06a18c18c06a18c18c18c00005805806a042042)], .inr [(16,0x6a06a06a00018c06a18c18c06a18c18c18c058058042042)], .inl 53, .inl 53, .inl 93, .inl 75, .inl 75, .inl 93, .inl 383, .inl 383, .inl 383, .inl 383, .inl 93, .inl 383, .inl 383, .inl 93, .inl 383, .inl 93, .inl 93, .inl 93, .inl 383, .inl 93, .inl 93],
  .inr [.inl 53, .inl 53, .inl 53, .inr [(18,0x18c18c18c18c00018c18c18c18c18c18c18c18c18c000058000042)], .inr [(18,0x1d81c218c18c00018c18c18c18c18c18c18c18c18c000058000042)], .inr [(18,0x18c18c18c00018c18c18c18c18c18c18c18c000058058000042042)], .inr [(16,0x18c18c18c00018c18c18c18c18c18c18c18c058058042042)], .inl 53, .inl 53, .inr [(14,0x18c00018c18c18c18c18c18c18c18c18c18c058058)], .inl 75, .inl 75, .inr [(12,0x18c18c18c00018c18c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383]])
private def part4 : List Nat × StartCommands :=
  ([4896, 5132, 5138, 5140, 5154, 5156],[.inr [.inl 53, .inl 53, .inl 53, .inr [(18,0x18c18c18c18c00018c18c18c18c18c18c18c18c18c000058000042)], .inr [(18,0x1d81c218c18c00018c18c18c18c18c18c18c18c18c000058000042)], .inr [(18,0x18c18c18c00018c18c18c18c18c18c18c18c000058058000042042)], .inr [(16,0x18c18c18c00018c18c18c18c18c18c18c18c058058042042)], .inl 53, .inl 53, .inr [(14,0x18c00018c18c18c18c18c18c18c18c18c18c058058)], .inl 75, .inl 75, .inr [(12,0x18c00018c00018c18c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inl 53,
  .inl 53,
  .inl 53,
  .inr [.inl 53, .inr [(15,0x18c18c18c18c18c18c18c18c18c18c18c18c18c18c058)], .inl 75, .inr [(14,0x18c18c18c00018c18c18c18c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inr [.inl 53, .inr [(15,0x1d818c18c18c18c18c18c18c18c18c18c18c18c18c058)], .inl 75, .inr [(14,0x1c218c18c00018c18c18c18c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 437, .inl 459]])
private def part5 : List Nat × StartCommands :=
  ([5160, 5168, 5186, 5188, 5200, 5250],[.inr [.inl 53, .inl 53, .inr [(14,0x18c18c18c18c18c18c18c18c18c18c18c18c058058)], .inl 75, .inl 75, .inr [(12,0x18c18c00018c18c18c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inr [.inl 53, .inl 53, .inl 75, .inl 75, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inl 53,
  .inl 53,
  .inr [.inl 75, .inl 75, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inl 75])
private def part6 : List Nat × StartCommands :=
  ([5252, 5264, 6184, 6192, 6224, 6288],[.inl 75,
  .inr [.inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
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
private theorem check0 : checkPackedFirst [10, 160, 576, 1280, 4296] tables part0 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check1 : checkPackedFirst [10, 160, 576, 1280, 4296] tables part1 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check2 : checkPackedFirst [10, 160, 576, 1280, 4296] tables part2 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check3 : checkPackedFirst [10, 160, 576, 1280, 4296] tables part3 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check4 : checkPackedFirst [10, 160, 576, 1280, 4296] tables part4 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check5 : checkPackedFirst [10, 160, 576, 1280, 4296] tables part5 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check6 : checkPackedFirst [10, 160, 576, 1280, 4296] tables part6 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check7 : checkPackedFirst [10, 160, 576, 1280, 4296] tables part7 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check8 : checkPackedFirst [10, 160, 576, 1280, 4296] tables part8 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check9 : checkPackedFirst [10, 160, 576, 1280, 4296] tables part9 = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec 0 3 [10, 160, 576, 1280, 4296] := by
  rw [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec]
  refine verified_parts [10, 160, 576, 1280, 4296] tables [part0, part1, part2, part3, part4, part5, part6, part7, part8, part9] (by decide +kernel) (by decide +kernel) ?_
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

end E19InsideThirteenFourCheckedPart438

set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5_H4_R1_H1_R1.H1 := by
  unfold OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5_H4_R1_H1_R1.H1
  try rw [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.range_spec]
  intro xs hx
  change xs ∈ [[10, 20, 160, 2112, 4140], [10, 20, 160, 2112, 4872], [10, 20, 160, 2112, 6280], [10, 20, 160, 2560, 4424], [10, 36, 80, 2176, 4370], [10, 36, 80, 2176, 6912], [10, 36, 144, 320, 6304], [10, 36, 144, 768, 4432], [10, 36, 144, 768, 4680], [10, 36, 144, 768, 5154], [10, 36, 144, 768, 5192], [10, 36, 144, 2560, 4236], [10, 48, 640, 1280, 4896], [10, 160, 576, 1280, 4296]] at hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simpa only [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec] using E19InsideThirteenFourCheckedPart37.tail
  · simpa only [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec] using E19InsideThirteenFourCheckedPart56.tail
  · simpa only [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec] using E19InsideThirteenFourCheckedPart60.tail
  · simpa only [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec] using E19InsideThirteenFourCheckedPart72.tail
  · simpa only [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec] using E19InsideThirteenFourCheckedPart126.tail
  · simpa only [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec] using E19InsideThirteenFourCheckedPart147.tail
  · simpa only [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec] using E19InsideThirteenFourCheckedPart171.tail
  · simpa only [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec] using E19InsideThirteenFourCheckedPart236.tail
  · simpa only [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec] using E19InsideThirteenFourCheckedPart245.tail
  · simpa only [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec] using E19InsideThirteenFourCheckedPart255.tail
  · simpa only [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec] using E19InsideThirteenFourCheckedPart260.tail
  · simpa only [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec] using E19InsideThirteenFourCheckedPart299.tail
  · simpa only [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec] using E19InsideThirteenFourCheckedPart431.tail
  · simpa only [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec] using E19InsideThirteenFourCheckedPart438.tail
