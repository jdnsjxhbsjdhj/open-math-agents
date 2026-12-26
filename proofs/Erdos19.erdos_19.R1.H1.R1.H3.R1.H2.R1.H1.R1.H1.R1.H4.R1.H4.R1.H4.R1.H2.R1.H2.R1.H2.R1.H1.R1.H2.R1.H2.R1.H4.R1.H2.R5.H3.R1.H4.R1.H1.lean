import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5_H3_R1_H4_R1

/-! Check the listed normalized inside-star prefixes. -/

open OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5

namespace E19InsideThirteenFourCheckedPart20

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.Palette := [(13023500778882, [(25,0x40c40000b080040c100243020040a200082840080a0820025000109202002440400908004224000888801021400408300041420140504040140a0004c0800124204048802012104003100008c20050304)]),
(10036032669059, [(23,0x8d002003100200c200803042800a200442840400a0800825000049200022420800890004222010085004015000025200011420400504040140900049000212210003200200c40200308)]),
(20024373682309, [(17,0x80d00000b020800b00040288008094004024210008c000422402008880102140240828200148100050480014080044881000c81000308)]),
(48609737680902, [(21,0x300c800023040010c080082880020a10044282004094020024801009100042220008850002148000251000414104004c040212201004841000c804003101000c20010304)]),
(44851625363465, [(19,0x2000c800013082020c100802c00400a100082500400910080224002088810021400808280041410100502080124000248804012102003200840c20200304)]),
(79419374633491, [(22,0x203400002c80000b080800c101003020008a1002028201009408002482000908020230001085010021200108300081440080508010130002049001012100043200100c20200304)]),
(49813850170520, [(25,0x100c800103100200c20040b040100c080202c00010a20000a840080940010a4420048c0080212000483001020a040054080014804005101001420002504800940808049000092204003101000c20002304)]),
(33208693043353, [(20,0x1003400020c800043100080b000102880100a0810424200208900102220002850080212001083008020a0010540020141200050204013002003200010c40040304)]),
(30618072521758, [(16,0x403200020c200403020400b000102820040920000a420002890800222008085000820c002082800414800025080081300002308)]),
(94146757712287, [(17,0x40c200202c00100a200012820080940000a4800029080802300100890000a220800830000a0a002051010014100205028000c40400304)]),
(11834818573484, [(17,0x10d00000b200100a20080284008092020024400808c02002140004828000944000850220013020004880200c800023100040c20800304)]),
(45926094752173, [(16,0x2003200300c40000a8400049204002441000908000a240080888001212010083020015000105080080c800803100400c20020304)]),
(32711184305586, [(13,0x2c401002880020a0800224808009088002300020890200222000484800414810005100801420004310)]),
(28939056251958, [(6,0x8302000489010015000105200400c40008304)]),
(1803026636985, [(13,0x20d002003200100c400023020200a082002300800890200214000283000815010005100400c80800308)]),
(100744165630912, [(6,0x2203100080a10000a0a01005081000c40008308)]),
(63887641746121, [(3,0x80c4008020a0020510)]),
(57325890095691, [(5,0x80082800095000805080408c80004308)]),
(70421254025549, [(4,0x831008008280201480008320)]),
(38846145832534, [(3,0x409080201480008304)]),
(98110430876247, [(3,0x2c400042440040828)]),
(99541130559707, [(3,0x8c208002120020310)]),
(97720061375845, [(3,0x28c01001500100310)])]

private def part0 : List Nat × StartCommands :=
  ([4868, 4872, 4880, 4896, 5132, 5138],[.inr [.inl 17, .inl 17, .inl 17, .inl 17, .inl 17, .inl 17, .inl 17, .inl 17, .inl 17, .inl 17, .inr [(24,0x1e000000000000)], .inr [(21,0x0)], .inr [(21,0x0)], .inr [(21,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inl 17, .inl 17, .inl 17, .inl 17, .inl 17, .inl 17, .inl 17, .inl 17, .inl 17, .inl 17, .inl 17, .inr [(20,0x0)], .inr [(19,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(10,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inl 17, .inl 17, .inl 17, .inl 17, .inl 17, .inl 17, .inl 17, .inl 17, .inl 17, .inl 17, .inl 17, .inl 17, .inr [(20,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(8,0x0)], .inr [(10,0x0)], .inr [(7,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inl 17, .inl 17, .inl 17, .inl 17, .inl 17, .inl 17, .inl 17, .inl 17, .inl 17, .inl 17, .inl 17, .inl 17, .inl 17, .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inl 17,
  .inl 17])
private def part1 : List Nat × StartCommands :=
  ([5154, 5156, 5160, 5168, 5186, 5188],[.inl 17,
  .inl 17,
  .inl 17,
  .inl 17,
  .inl 17,
  .inl 17])
private def part2 : List Nat × StartCommands :=
  ([5192, 5200, 5252, 5256, 5264, 5312],[.inl 17,
  .inl 17,
  .inl 17,
  .inl 17,
  .inl 17,
  .inl 17])
private def part3 : List Nat × StartCommands :=
  ([5378, 5380, 5384, 5392, 5408, 5440],[.inr [.inr [(10,0x0)], .inr [(10,0x0)], .inl 17, .inl 17, .inr [(9,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inl 17, .inl 17, .inl 17, .inr [(5,0x0)], .inl 17, .inl 17, .inl 17, .inl 17, .inl 17],
  .inr [.inr [(10,0x0)], .inr [(10,0x0)], .inl 17, .inl 17, .inr [(9,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inl 17, .inl 17, .inl 17, .inr [(5,0x0)], .inl 17, .inl 17, .inl 17, .inl 17, .inl 17],
  .inr [.inr [(10,0x0)], .inr [(8,0x0)], .inl 17, .inl 17, .inr [(9,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inl 17, .inl 17, .inl 17, .inr [(4,0x0)], .inl 17, .inl 17, .inl 17, .inl 17],
  .inr [.inr [(8,0x0)], .inr [(10,0x0)], .inl 17, .inl 17, .inr [(7,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inl 17, .inl 17, .inl 17, .inr [(4,0x0)], .inl 17, .inl 17, .inl 17, .inl 17],
  .inr [.inr [(10,0x0)], .inr [(10,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inl 17])
private def part4 : List Nat × StartCommands :=
  ([6184, 6192, 6216, 6224, 6280, 6288],[.inr [.inr [(3,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [(2,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inl 17, .inr [(4,0x0)], .inr [(5,0x0)], .inr [(2,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inl 17,
  .inl 17,
  .inr [.inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inl 17, .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []]])
private def part5 : List Nat × StartCommands :=
  ([6336, 6408, 6416, 6432, 6464, 6664],[.inr [.inr [(4,0x0)], .inr [(4,0x1e)], .inr [(4,0x0)], .inl 17, .inl 17, .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inl 17, .inl 17, .inr [], .inr [], .inr [], .inr []],
  .inr [.inl 17, .inl 17, .inl 17, .inr [], .inr [], .inr []],
  .inr [.inl 17, .inl 17, .inl 17, .inl 17, .inr [], .inr []],
  .inr [.inl 17, .inl 17, .inl 17, .inl 17, .inl 17, .inr [], .inr []],
  .inl 17])
private def part6 : List Nat × StartCommands :=
  ([6672, 6688, 6912, 7176, 7184, 7200],[.inl 17,
  .inl 17,
  .inr [.inl 17, .inl 17, .inl 17, .inl 17, .inr []],
  .inl 17,
  .inl 17,
  .inl 17])
private def part7 : List Nat × StartCommands :=
  ([7232, 7296, 7424],[.inl 17,
  .inl 17,
  .inr []])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check0 : checkPackedFirst [10, 20, 160, 576, 4738] tables part0 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check1 : checkPackedFirst [10, 20, 160, 576, 4738] tables part1 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check2 : checkPackedFirst [10, 20, 160, 576, 4738] tables part2 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check3 : checkPackedFirst [10, 20, 160, 576, 4738] tables part3 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check4 : checkPackedFirst [10, 20, 160, 576, 4738] tables part4 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check5 : checkPackedFirst [10, 20, 160, 576, 4738] tables part5 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check6 : checkPackedFirst [10, 20, 160, 576, 4738] tables part6 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check7 : checkPackedFirst [10, 20, 160, 576, 4738] tables part7 = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec 0 3 [10, 20, 160, 576, 4738] := by
  rw [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec]
  refine verified_parts [10, 20, 160, 576, 4738] tables [part0, part1, part2, part3, part4, part5, part6, part7] (by decide +kernel) (by decide +kernel) ?_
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

end E19InsideThirteenFourCheckedPart20

open OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5

namespace E19InsideThirteenFourCheckedPart36

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.Palette := []





set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec 0 3 [10, 20, 160, 576, 7424] := by
  rw [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec]
  refine verified_parts [10, 20, 160, 576, 7424] tables [] (by decide +kernel) (by decide +kernel) ?_
  intro part hm
  exact (List.not_mem_nil hm).elim

end E19InsideThirteenFourCheckedPart36

open OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5

namespace E19InsideThirteenFourCheckedPart74

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.Palette := [(14506572226560, [(30,0x403020080940004248008091002024220008c04402240104888100212040083000420a00105400101480800504001124090048880812100204822001140010448800111001044284210902003100080c101002908440a204002849000920008244), (3,0x200d000403200300c10)]),
(6976189644162, [(30,0x20824400048c000422400c8888010214024083002020a01005400081480010508050141010050280112420404880a01210040450010110804043000410a00a042400110482003400020c200703040200b000402880400a100402500080920080244), (6,0x103100040c200103040090c080802500010920)]),
(76178260592003, [(30,0x23400002c800803040020940001a48040890800822420908880402140020830040150000252000114204005040401409000490004120a000450000910a00043002010a000842480210480043404200c400102900020a201022841000940080244)]),
(41458885568518, [(28,0xc03200200c400023040010c0802025008009200402440400888002214002084800420a00085200009440010504100130100848804012100104501001120408442010109080041202010302003080008b000042902000a10048244)]),
(98738127840138, [(28,0x803202800c401003042008c08100250008092002024408009080202300042890001212008083001020a0100520080144000850400813010004880041210020482000909000841240010308403088008a120002500008920020244)]),
(44678683269899, [(30,0x803020020910400230200089020020c30008282001500080520100142000250240012408004880401209000450001112002044202010c0400428800109180041280810310003401200c412003040040b000802900400a200022840800942080248), (3,0x20d000803081000c10)]),
(12293452313100, [(30,0x200248000491001124220008c00052240004888410214040083000220a00805400201480004510001142008050200813000044900019220020448001111001043080010a10004240080c200103048000b000022900800a201002840040920008244), (6,0x13400004c800803102000c200033042004c08)]),
(105609533658522, [(30,0x13042000c0810024800049080102300020890080222008085000420c0008540008148000451000094200024c020012208004820021108100428100909000241200410310003100010c2000c3040800b000102900200a202002504000920020244), (3,0x20d002003200100c40)]),
(6360097235358, [(30,0xa242000888020214000484802020c020082800414800025080801410200502008130000249040012220004821001140400448100911040044200410c0010428200109004041240010300103400400c400102c08000a402002840040940004248), (9,0x200d000013200100c400083080040c1004030200409200202440002908)]),
(10137197402527, [(30,0x103082000c08000a48000290888023000028880082140800830000a0a0020520008144200050810014100084c001012404004880201210200450002112000844480010a010041280010302003408000c401003081000c100102882000a10080244), (1,0x1000c40)]),
(100786820037792, [(24,0x4003200800c2001025000208c08002240008888400214020051000214201004848001208002444004110801042820010482003400008c400043088000c100042c00200a400202880040942000248)]),
(72880537540900, [(20,0x2003200006c200802420080850008148002051000814080804840009208100448100110a00042400090304003400008c404003080400b000082900200940100244)]),
(46469418296492, [(12,0x434010009400801408800490008120804045040010c008040c0440c208003040010a20002244)]),
(21736838941101, [(19,0x800c800803101000908800214000484820015000105080101210020448040110801043000810a002040c0080d000403100080c100102884000941000244)]),
(13837883113774, [(9,0x8009400082240008510100140800844800411100804300100d00200308)]),
(15668519251378, [(16,0x202500008920001212008083040015000405204001440200508008112004044400811080103400040c100102c04000a21000250)]),
(32608006542131, [(19,0x2d0008030801008480101500002508020124010048400212080804480101108004430001104900040c0400c200403048000b000802900008a20020250)]),
(11979102815286, [(15,0x80d0020030800108500012122000540002130000448410011102004288000d001003101000c200083044000940008244)]),
(32863483486393, [(5,0x20d00010230040044440010c0200250)]),
(92483685163069, [(9,0x40c808003080800940100212002050210012110004504001120040288)]),
(55080073339840, [(3,0x100084801010c0008308)]),
(31204188960195, [(7,0x400c200012500020848800140801040c8000c40800244)]),
(26471273054533, [(9,0x80c200802500040848004142000250210013008004308000c10004250)]),
(50593695304136, [(11,0x100c20000a5000088880082120800510001130004049080810a04003100040c20020288)]),
(29748366807251, [(3,0x40d00000a301000340)]),
(28622680899803, [(3,0x408484001300800288)]),
(72208303041117, [(3,0x2008480009408008308)])]

private def part0 : List Nat × StartCommands :=
  ([4676, 4680, 4688, 4740, 4744, 4752],[.inr [.inr [(35,0x0)], .inr [(35,0x0)], .inr [(34,0x0)], .inr [(34,0x0)], .inr [(27,0x0)], .inr [(26,0x0)], .inr [(27,0x0)], .inr [(24,0x0)], .inr [(24,0x0)], .inr [(23,0x0)], .inr [(21,0x0)], .inr [(21,0x0)], .inr [(21,0x0)], .inr [(21,0x0)], .inr [(19,0x0)], .inr [(19,0x0)], .inr [(19,0x0)], .inr [(16,0x0)], .inr [(16,0x0)], .inr [(14,0x0)], .inr [(14,0x0)], .inr [(14,0x0)], .inr [(14,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(35,0x0)], .inr [(34,0x0)], .inr [(34,0x0)], .inr [(33,0x0)], .inr [(26,0x0)], .inr [(25,0x0)], .inr [(25,0x0)], .inr [(24,0x0)], .inr [(23,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(18,0x0)], .inr [(18,0x0)], .inr [(18,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(13,0x0)], .inr [(13,0x0)], .inr [(13,0x0)], .inr [(13,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(35,0x0)], .inr [(34,0x0)], .inr [(34,0x0)], .inr [(33,0x0)], .inr [(25,0x0)], .inr [(26,0x0)], .inr [(25,0x0)], .inr [(23,0x0)], .inr [(24,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(18,0x0)], .inr [(18,0x0)], .inr [(18,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(13,0x0)], .inr [(13,0x0)], .inr [(13,0x0)], .inr [(13,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inl 800, .inl 800, .inr [(34,0x0)], .inr [(27,0x0)], .inl 800, .inr [(27,0x0)], .inr [(24,0x0)], .inr [(24,0x0)], .inr [(22,0x0)], .inr [(23,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inl 800, .inl 800, .inl 800, .inr [(19,0x0)], .inl 800, .inl 800, .inl 800, .inl 800, .inl 800, .inr [(14,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inl 800, .inl 800, .inr [(7,0x0)], .inl 800, .inl 800, .inl 800, .inr [(4,0x0)], .inr [], .inl 800, .inr [], .inr [], .inl 800, .inl 800],
  .inr [.inr [(34,0x0)], .inr [(33,0x0)], .inr [(33,0x0)], .inr [(26,0x0)], .inr [(25,0x0)], .inr [(25,0x0)], .inr [(24,0x0)], .inr [(23,0x0)], .inr [(21,0x0)], .inr [(21,0x0)], .inr [(20,0x0)], .inr [(19,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(18,0x0)], .inr [(18,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(13,0x0)], .inr [(13,0x0)], .inr [(13,0x0)], .inr [(13,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(34,0x0)], .inr [(33,0x0)], .inr [(33,0x0)], .inr [(25,0x0)], .inr [(26,0x0)], .inr [(25,0x0)], .inr [(23,0x0)], .inr [(24,0x0)], .inr [(21,0x0)], .inr [(21,0x0)], .inr [(19,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(18,0x0)], .inr [(18,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(13,0x0)], .inr [(13,0x0)], .inr [(13,0x0)], .inr [(13,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []]])
private def part1 : List Nat × StartCommands :=
  ([4800, 4868, 4872, 4880, 4928, 5132],[.inr [.inr [(34,0x0)], .inr [(33,0x0)], .inr [(33,0x0)], .inr [(25,0x0)], .inr [(25,0x0)], .inr [(25,0x0)], .inr [(23,0x0)], .inr [(23,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(18,0x0)], .inr [(18,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(13,0x0)], .inr [(13,0x0)], .inr [(13,0x0)], .inr [(13,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(27,0x0)], .inr [(26,0x0)], .inr [(27,0x0)], .inr [(24,0x0)], .inr [(24,0x0)], .inr [(22,0x0)], .inr [(23,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(21,0x0)], .inr [(18,0x0)], .inr [(18,0x0)], .inr [(18,0x0)], .inr [(16,0x0)], .inr [(14,0x0)], .inr [(14,0x0)], .inr [(14,0x0)], .inr [(14,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(26,0x0)], .inr [(25,0x0)], .inr [(25,0x0)], .inr [(24,0x0)], .inr [(23,0x0)], .inr [(21,0x0)], .inr [(21,0x0)], .inr [(20,0x0)], .inr [(19,0x0)], .inr [(19,0x0)], .inr [(19,0x0)], .inr [(18,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(13,0x0)], .inr [(13,0x0)], .inr [(13,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(25,0x0)], .inr [(26,0x0)], .inr [(25,0x0)], .inr [(23,0x0)], .inr [(24,0x0)], .inr [(21,0x0)], .inr [(21,0x0)], .inr [(19,0x0)], .inr [(20,0x0)], .inr [(19,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(18,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(13,0x0)], .inr [(13,0x0)], .inr [(13,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(25,0x0)], .inr [(25,0x0)], .inr [(25,0x0)], .inr [(23,0x0)], .inr [(23,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(19,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(18,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(13,0x0)], .inr [(13,0x0)], .inr [(13,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(18,0x0)], .inr [(18,0x0)], .inr [(18,0x0)], .inr [(16,0x0)], .inr [(18,0x0)], .inr [(16,0x0)], .inr [(16,0x0)], .inr [(15,0x0)], .inr [(13,0x0)], .inr [(13,0x0)], .inr [(13,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []]])
private def part2 : List Nat × StartCommands :=
  ([5138, 5156, 5160, 5168, 5186, 5188],[.inr [.inr [(20,0x0)], .inr [(18,0x0)], .inr [(18,0x0)], .inr [(16,0x0)], .inr [(18,0x0)], .inr [(16,0x0)], .inr [(16,0x0)], .inr [(15,0x0)], .inr [(13,0x0)], .inr [(13,0x0)], .inr [(13,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(18,0x0)], .inr [(16,0x0)], .inr [(16,0x0)], .inr [(16,0x0)], .inr [(15,0x0)], .inr [(13,0x0)], .inr [(13,0x0)], .inr [(13,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(16,0x0)], .inr [(16,0x0)], .inr [(14,0x0)], .inr [(14,0x0)], .inr [(13,0x0)], .inr [(13,0x0)], .inr [(11,0x0)], .inr [(11,0x0)], .inr [(8,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(3,0x0)], .inr [(2,0x0)], .inr [(3,0x0)], .inr [(2,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(16,0x0)], .inr [(16,0x0)], .inr [(14,0x0)], .inr [(14,0x0)], .inr [(13,0x0)], .inr [(13,0x0)], .inr [(11,0x0)], .inr [(11,0x0)], .inr [(8,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(2,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(2,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(18,0x0)], .inr [(16,0x0)], .inr [(16,0x0)], .inr [(15,0x0)], .inr [(13,0x0)], .inr [(13,0x0)], .inr [(13,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(18,0x0)], .inr [(16,0x0)], .inr [(16,0x0)], .inr [(15,0x0)], .inr [(13,0x0)], .inr [(13,0x0)], .inr [(13,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []]])
private def part3 : List Nat × StartCommands :=
  ([5192, 5200, 5250, 5252, 5256, 5264],[.inr [.inr [(16,0x0)], .inr [(16,0x0)], .inr [(14,0x0)], .inr [(13,0x0)], .inr [(13,0x0)], .inr [(11,0x0)], .inr [(11,0x0)], .inr [(8,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(3,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(16,0x0)], .inr [(16,0x0)], .inr [(14,0x0)], .inr [(13,0x0)], .inr [(13,0x0)], .inr [(11,0x0)], .inr [(11,0x0)], .inr [(6,0x0)], .inr [(8,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(2,0x0)], .inr [(3,0x0)], .inr [(2,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(15,0x0)], .inr [(13,0x0)], .inr [(13,0x0)], .inr [(13,0x0)], .inr [(13,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(15,0x0)], .inr [(13,0x0)], .inr [(13,0x0)], .inr [(13,0x0)], .inr [(13,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(13,0x0)], .inr [(13,0x0)], .inr [(11,0x0)], .inr [(11,0x0)], .inr [(11,0x0)], .inr [(8,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(3,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(13,0x0)], .inr [(13,0x0)], .inr [(11,0x0)], .inr [(11,0x0)], .inr [(11,0x0)], .inr [(6,0x0)], .inr [(8,0x0)], .inr [(4,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(2,0x0)], .inr [(3,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [], .inr [], .inr [], .inr []]])
private def part4 : List Nat × StartCommands :=
  ([5312, 5378, 5380, 5384, 5392, 5408],[.inr [.inr [(13,0x0)], .inr [(13,0x0)], .inr [(11,0x0)], .inr [(11,0x0)], .inr [(11,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(8,0x0)], .inr [(8,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(8,0x0)], .inr [(8,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(8,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(6,0x0)], .inr [(8,0x0)], .inr [(4,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(8,0x0)], .inr [(8,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []]])
private def part5 : List Nat × StartCommands :=
  ([5440, 6184, 6192, 6216, 6224, 6280],[.inr [.inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(6,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(2,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(2,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(3,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(3,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(2,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [], .inr [], .inr [], .inr []]])
private def part6 : List Nat × StartCommands :=
  ([6288, 6336, 6408, 6416, 6432, 6464],[.inr [.inr [(2,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(2,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [], .inr [], .inr [], .inr []],
  .inr [.inr [], .inr [], .inr [], .inr []],
  .inr [.inr [], .inr [], .inr [], .inr []],
  .inr [.inr [], .inr [], .inr [], .inr []]])
private def part7 : List Nat × StartCommands :=
  ([7176, 7184, 7200, 7232, 7296, 7424],[.inr [],
  .inr [],
  .inr [],
  .inr [],
  .inr [],
  .inr []])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check0 : checkPackedFirst [10, 20, 160, 2560, 4642] tables part0 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check1 : checkPackedFirst [10, 20, 160, 2560, 4642] tables part1 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check2 : checkPackedFirst [10, 20, 160, 2560, 4642] tables part2 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check3 : checkPackedFirst [10, 20, 160, 2560, 4642] tables part3 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check4 : checkPackedFirst [10, 20, 160, 2560, 4642] tables part4 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check5 : checkPackedFirst [10, 20, 160, 2560, 4642] tables part5 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check6 : checkPackedFirst [10, 20, 160, 2560, 4642] tables part6 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check7 : checkPackedFirst [10, 20, 160, 2560, 4642] tables part7 = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec 0 3 [10, 20, 160, 2560, 4642] := by
  rw [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec]
  refine verified_parts [10, 20, 160, 2560, 4642] tables [part0, part1, part2, part3, part4, part5, part6, part7] (by decide +kernel) (by decide +kernel) ?_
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

end E19InsideThirteenFourCheckedPart74

open OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5

namespace E19InsideThirteenFourCheckedPart84

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.Palette := [(103031536658438, [(11,0x300c8000230400809402002480100910100222000885000820c00208280021480002510)]),
(9597390271883, [(10,0x83400280c2002025000209100202302000890100222080083080020a0080520)]),
(38680984793612, [(12,0xb400004c800033040800920000a4200108c0005224000488801021400088280201480004510)]),
(80113317382558, [(10,0x8b080040c104002500002908000a242000888080214002083000820a0010520)]),
(23863832367393, [(6,0x80308080094001024200208c00202140100510)]),
(9367920462253, [(6,0x803200200c2044024200408c00082240100830)]),
(58996688261939, [(4,0x124204008c020020c0040510)])]

private def part0 : List Nat × StartCommands :=
  ([5250, 5252, 5264, 5378, 5380, 5392],[.inl 31,
  .inl 31,
  .inl 31,
  .inl 31,
  .inl 31,
  .inr [.inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inl 800, .inl 800, .inr [(3,0x0)], .inl 800, .inl 800, .inr [(2,0x0)], .inr [], .inl 800]])
private def part1 : List Nat × StartCommands :=
  ([5408, 6184, 6192, 6224, 6280, 6288],[.inr [.inr [(7,0x0)], .inr [(5,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(2,0x0)], .inr [(3,0x0)], .inr [(2,0x0)], .inr [(1,0x0)], .inr [(2,0x0)], .inr [], .inr []],
  .inr [.inr [(2,0x0)], .inr [(2,0x0)], .inr [(3,0x0)], .inr [(1,0x0)], .inr [(2,0x0)], .inr [], .inr [], .inr []],
  .inr [.inr [(2,0x0)], .inr [(2,0x0)], .inr [(1,0x0)], .inr [(1,0x0)], .inr [], .inr []],
  .inr [.inr [(3,0x0)], .inr [(2,0x0)], .inr [(1,0x0)], .inr [], .inr [], .inr []],
  .inr [.inr [(1,0x0)], .inr [(1,0x0)], .inr [(2,0x0)], .inr [], .inr [], .inr []],
  .inr [.inr [(1,0x0)], .inr [], .inr [(1,0x0)], .inr [], .inr []]])
private def part2 : List Nat × StartCommands :=
  ([6336, 6408, 6416, 6432, 6464, 7184],[.inr [.inr [(2,0x0)], .inr [(1,0x0)], .inr [(1,0x0)], .inr [], .inr [], .inr []],
  .inr [.inr [], .inr [], .inr []],
  .inr [.inr [], .inr []],
  .inr [.inr [], .inr []],
  .inr [.inr [], .inr [], .inr []],
  .inr []])
private def part3 : List Nat × StartCommands :=
  ([7200, 7296, 7424],[.inr [],
  .inr [],
  .inr []])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check0 : checkPackedFirst [10, 20, 160, 2560, 5192] tables part0 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check1 : checkPackedFirst [10, 20, 160, 2560, 5192] tables part1 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check2 : checkPackedFirst [10, 20, 160, 2560, 5192] tables part2 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check3 : checkPackedFirst [10, 20, 160, 2560, 5192] tables part3 = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec 0 3 [10, 20, 160, 2560, 5192] := by
  rw [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec]
  refine verified_parts [10, 20, 160, 2560, 5192] tables [part0, part1, part2, part3] (by decide +kernel) (by decide +kernel) ?_
  intro part hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact check0
  · exact check1
  · exact check2
  · exact check3

end E19InsideThirteenFourCheckedPart84

open OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5

namespace E19InsideThirteenFourCheckedPart93

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.Palette := []





set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec 0 3 [10, 20, 160, 2560, 7232] := by
  rw [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec]
  refine verified_parts [10, 20, 160, 2560, 7232] tables [] (by decide +kernel) (by decide +kernel) ?_
  intro part hm
  exact (List.not_mem_nil hm).elim

end E19InsideThirteenFourCheckedPart93

open OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5

namespace E19InsideThirteenFourCheckedPart128

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.Palette := [(73470030551040, [(30,0x2025020009101082120400830004150080050440014081004a000912400204880401210020482804111011044204010c100042200110500044120008c410003041080c080042a00040a10010282100092000824400088c0804222010084904020c), (5,0x800c200803040100a200402840100a08)]),
(74021807330308, [(30,0x8082840040a0800825020009100042122400830004944001050400414082404904001220002482020112000444400810880803400200c400803040020c0a0002c00040a800402882000a1004024802009100102300040888080214008084a00020c), (5,0x400c400023080040c10000b020004a40)]),
(32600040188165, [(30,0x8002900100a200302500040540800144104050404014080884c002012800204880301208008448010111008044210010c008042240010500083100008c080022c00020a800802900020a20004282400092200024202088c0200214020084800220c), (4,0x303400040c400103080006c08)]),
(77359711595654, [(24,0xb400200c400023040010c080082880020a10040282008094004224400108482001440010504000940808048410011204003100020c108003020040b000102904800a1004024402008c0200212)]),
(66763567997712, [(30,0x23020002b004002900020940002244004084800420c040050400814080044c020012808004902001210020482008110a0004300081088200414800104a4003408000c430003020040a8010028410009204002422000889000214001084920020c), (4,0x13402000c408003082000c10)]),
(359170610586, [(25,0x20d000023102000c200013042000c082002c00020a20100244010084802020c000854000114400084c04001280800488200121001044800211082003404000c408083040040b000802880800910100212)]),
(100941395933599, [(30,0x4003100040c204803042000c080802c00020a401002882000a10002282000484820020c0020510100141010050200213000904a00101240080488020121000844800111102003040040a208002842080a080102484000908020230400084802020c)]),
(27729025862048, [(30,0x4002901000a204002841002a080102500080910400212100083008014410104c000812810004902001221000484400120880044400810c02004120800d000023100200b000102900080a2000228208009090002300400889000214400084800820c), (3,0x4d000013080400b00)]),
(5650332847267, [(17,0x1002c400403041000c0800128820009100802120040830200141000248400410880024120200d002003020200b01200290004085001020c)]),
(80140340374566, [(25,0x800d008003080400c1002030200a0b00000a841000a08040212101083000415000105100041410010502400124004048404011082003402000c100902c00040a400102888040a08100230008085080020c)]),
(35912656892456, [(7,0x80c40010302010091000090502002c08000a0880020c)]),
(88755931588649, [(11,0x2000d000803040020a40010288001083000213000204900010c100802900100a08400214)]),
(67798310357931, [(9,0x800c400042c0100051020011200023400088a40020282100085008020c)]),
(5004746010926, [(11,0x40910100150004048400211201004120100d000402c00008a40400230040085001020c)]),
(13822222238515, [(3,0x2000a400401210040214)]),
(1124482037311, [(3,0x800a400201210008230)])]

private def part0 : List Nat × StartCommands :=
  ([4418, 4420, 4620, 4626, 4628, 4642],[.inl 863,
  .inl 863,
  .inr [.inr [(31,0x0)], .inr [(32,0x0)], .inr [(31,0x0)], .inr [(31,0x0)], .inr [(31,0x0)], .inr [(30,0x0)], .inr [(31,0x0)], .inr [(30,0x0)], .inr [(28,0x0)], .inr [(26,0x0)], .inr [(26,0x0)], .inr [(20,0x0)], .inr [(21,0x0)], .inr [(21,0x0)], .inr [(20,0x0)], .inr [(18,0x0)], .inr [(18,0x0)], .inr [(17,0x0)], .inr [(16,0x0)], .inr [(16,0x0)], .inr [(16,0x0)], .inr [(15,0x0)], .inr [(16,0x0)], .inr [(15,0x0)], .inr [(12,0x0)], .inr [(12,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(30,0x14000000)], .inr [(29,0x14000000000)], .inr [(30,0x14000)], .inr [(30,0x374000014000000)], .inr [(30,0x14000000)], .inr [(29,0x374000014000)], .inr [(28,0x14)], .inr [(26,0x14)], .inl 7, .inr [(21,0x0)], .inl 871, .inr [(20,0x0)], .inr [(18,0x0)], .inr [(18,0x0)], .inr [(17,0x0)], .inr [(16,0x0)], .inr [(16,0x0)], .inr [(16,0x0)], .inr [(15,0x0)], .inr [(16,0x0)], .inr [(15,0x0)], .inr [(12,0x0)], .inr [(12,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(8,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inl 863, .inr [(30,0x14000000)], .inr [(29,0x14000000000)], .inr [(30,0x14000)], .inr [(30,0x14000000)], .inr [(30,0x14000000)], .inr [(29,0x14000)], .inr [(28,0x14)], .inr [(26,0x14)], .inl 7, .inl 7, .inl 871, .inr [(20,0x0)], .inr [(18,0x0)], .inl 871, .inr [(17,0x0)], .inr [(16,0x0)], .inr [(16,0x0)], .inr [(16,0x0)], .inr [(15,0x0)], .inr [(16,0x0)], .inr [(15,0x0)], .inr [(12,0x0)], .inr [(12,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(8,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inl 863])
private def part1 : List Nat × StartCommands :=
  ([4656, 4674, 4676, 4680, 4738, 4740],[.inr [.inl 863, .inl 863, .inr [(28,0x14000000000000)], .inr [(29,0x14000000)], .inr [(29,0x14000000)], .inr [(29,0x14000000000)], .inr [(28,0x14000000)], .inr [(26,0x14)], .inr [(26,0x14)], .inr [(24,0x14000014)], .inl 7, .inl 7, .inl 7, .inl 7, .inl 871, .inl 871, .inr [(15,0x0)], .inr [(14,0x0)], .inr [(14,0x0)], .inr [(14,0x0)], .inr [(13,0x0)], .inr [(14,0x0)], .inr [(13,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inl 863,
  .inl 863,
  .inl 863,
  .inr [.inr [(29,0x14)], .inr [(27,0x14)], .inr [(27,0x14014000014)], .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inr [(17,0x0)], .inr [(17,0x0)], .inr [(16,0x0)], .inr [(17,0x0)], .inr [(16,0x0)], .inr [(13,0x0)], .inr [(13,0x0)], .inr [(11,0x0)], .inr [(11,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inl 863])
private def part2 : List Nat × StartCommands :=
  ([4744, 4752, 4768, 4800, 4866, 4868],[.inr [.inr [(28,0x14000000000000000000000014014)], .inr [(28,0x14000014014014)], .inr [(26,0x14000014)], .inr [(26,0x14000014)], .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inr [(15,0x0)], .inr [(16,0x0)], .inr [(15,0x0)], .inr [(12,0x0)], .inr [(12,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(28,0x374000000000000000000000000000000014)], .inr [(28,0x374014000014000014000014014014014014)], .inr [(26,0x14000014)], .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 871, .inr [(15,0x374000000000000)], .inr [(12,0x0)], .inr [(12,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(8,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inl 863,
  .inl 863,
  .inr [.inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inr [(12,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inl 863])
private def part3 : List Nat × StartCommands :=
  ([4880, 4928, 5132, 5138, 5140, 5154],[.inr [.inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inr [(8,0x0)], .inr [(7,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inl 863,
  .inl 7,
  .inl 7,
  .inl 7,
  .inl 7])
private def part4 : List Nat × StartCommands :=
  ([5168, 5186, 5188, 5192, 5250, 5252],[.inl 7,
  .inl 7,
  .inl 7,
  .inl 7,
  .inl 7,
  .inl 7])
private def part5 : List Nat × StartCommands :=
  ([5256, 5264, 5280, 5312, 5378, 5380],[.inl 7,
  .inl 7,
  .inl 7,
  .inl 7,
  .inl 7,
  .inl 7])
private def part6 : List Nat × StartCommands :=
  ([5392, 5440, 6192, 6216, 6416, 6464],[.inl 7,
  .inl 7,
  .inr [.inr [(2,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inl 7, .inl 7, .inl 7],
  .inl 863,
  .inr [.inr [(2,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inl 7, .inl 7, .inl 7],
  .inl 863])
private def part7 : List Nat × StartCommands :=
  ([6664, 6672, 6688, 6720, 6912, 7176],[.inr [.inr [], .inr [], .inr [], .inr []],
  .inr [.inl 7, .inl 871, .inr [], .inr []],
  .inl 863,
  .inl 863,
  .inr [.inl 7, .inl 7, .inl 7, .inl 7],
  .inl 7])
private def part8 : List Nat × StartCommands :=
  ([7184, 7200, 7232, 7424],[.inl 7,
  .inl 7,
  .inl 7,
  .inl 7])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check0 : checkPackedFirst [10, 36, 80, 2176, 4392] tables part0 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check1 : checkPackedFirst [10, 36, 80, 2176, 4392] tables part1 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check2 : checkPackedFirst [10, 36, 80, 2176, 4392] tables part2 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check3 : checkPackedFirst [10, 36, 80, 2176, 4392] tables part3 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check4 : checkPackedFirst [10, 36, 80, 2176, 4392] tables part4 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check5 : checkPackedFirst [10, 36, 80, 2176, 4392] tables part5 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check6 : checkPackedFirst [10, 36, 80, 2176, 4392] tables part6 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check7 : checkPackedFirst [10, 36, 80, 2176, 4392] tables part7 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check8 : checkPackedFirst [10, 36, 80, 2176, 4392] tables part8 = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec 0 3 [10, 36, 80, 2176, 4392] := by
  rw [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec]
  refine verified_parts [10, 36, 80, 2176, 4392] tables [part0, part1, part2, part3, part4, part5, part6, part7, part8] (by decide +kernel) (by decide +kernel) ?_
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

end E19InsideThirteenFourCheckedPart128

open OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5

namespace E19InsideThirteenFourCheckedPart168

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.Palette := [(79961873618944, [(7,0x200d000042a00008a4004028210008c00012220020848)]),
(84152176818200, [(3,0x100c800012900008908)])]

private def part0 : List Nat × StartCommands :=
  ([6216, 6280, 6336, 6408, 6664, 6720],[.inr [.inr [(1,0x0)], .inl 867, .inl 7, .inl 7],
  .inr [.inr [(1,0x0)], .inr [(1,0x14)], .inl 7, .inl 7],
  .inr [.inr [], .inr [(1,0x0)], .inr [(1,0x14)], .inl 7, .inl 7],
  .inr [.inr [(1,0x0)], .inr [(1,0x14)], .inl 7, .inl 7],
  .inr [.inr [], .inr [], .inr []],
  .inr [.inl 7, .inr [], .inr []]])
private def part1 : List Nat × StartCommands :=
  ([6784, 6912, 7176, 7232, 7296, 7424],[.inr [.inl 7, .inl 7, .inr []],
  .inr [.inl 7, .inl 7, .inl 7],
  .inl 7,
  .inl 7,
  .inl 7,
  .inl 7])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check0 : checkPackedFirst [10, 36, 144, 320, 6192] tables part0 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check1 : checkPackedFirst [10, 36, 144, 320, 6192] tables part1 = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec 0 3 [10, 36, 144, 320, 6192] := by
  rw [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec]
  refine verified_parts [10, 36, 144, 320, 6192] tables [part0, part1] (by decide +kernel) (by decide +kernel) ?_
  intro part hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl
  · exact check0
  · exact check1

end E19InsideThirteenFourCheckedPart168

open OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5

namespace E19InsideThirteenFourCheckedPart191

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.Palette := [(22377099073536, [(26,0x803400200c100102a00100a200022840100a08004248200091002024220008a0008214042484810020c080052000212809204880401210020482001114010043000110480203100080c204203020040a10010282)]),
(36082593400195, [(28,0x23400800c400803080080a80a002880010a10100282000492010624200808c000822800908880402140004830000948000450800414090004a01001210010482800114200043080210490003204240c402003080020a20002284)]),
(38364077113481, [(26,0x803200020c10000b020200b000022a00008a201002840008a082002480c00910008222040085010020c008082800114800405100101408100484500120800443000810484003200040c204002a00010a20002282)]),
(79304709774731, [(26,0x83400004c402803080200c080202c00010a808002842004a0820024820008880102140800830020148080051000094080404a0200122004048460011408004120800c802003080040a820002880040a12200282)]),
(28678231726606, [(30,0x8003200040c404003040008c080102c01004a800202880002a10800282000291008024200c08a0002212004283002020a002852002094220404c00801280010482090114002043040010480423200100c400043024040a800802880208a11000282), (1,0x200d00)]),
(36905748769169, [(30,0x1003080080c100402c00200a208002840008a08400248100090811023020008a0008222000485010020c0020828004144000250210013000404a0200120900045050010c10004123000c804003100020c200403024000a812002884100a11000282), (1,0x8c40)]),
(5551816984724, [(27,0x40c400103040800c081002c00200a80004284002092002024200208a0000a220020850000a0c0100828001148200051010014080804c0200922001048400090c00103200100c410003080100c080802a00400a20100284)]),
(88820734868632, [(27,0x104c800103100200c200802c00010a800042840840a08020248000291000823000408a00082220002850080212000483010014820005101001420004502004122008045002110c00203200100c404003080100a80080284)]),
(53469052667931, [(22,0x83400008c100122c000409200402300200888002212040082840014800085100009420004502400121000245000090c10004120080c802003080800c080022a00100a20008282)]),
(21630706061860, [(26,0x2003200006c201003040004c082002c00008a802002840002920200244020090880023010008a0100214010083000814404004a0040122008048400092080104120040c800023102000c202003028000a20010284)]),
(54774274229797, [(20,0x83400400c400103080004c08008244000a8c00042220080828000948001051004014080024a0400122002048400811400204300008c080802a08000a20002282)]),
(38027643298988, [(16,0x43400800c8001030400049202002441000908200214000884800120a000850220013010004a004010480103080800a80004282)]),
(83326192521904, [(14,0x403401000c200202c00004a100012420010850800144000450201013008003200010c400203020200a20008284)]),
(4550745063989, [(17,0x800c400223020002a2000424800488c00012141000828040144010850810013004004a0002122040048200111420003080020c08002282)]),
(54025500268599, [(5,0x4091002020a000a5080041210002288)]),
(64530177710904, [(25,0x100c200012c00010a804002880010a1000424400088c00802220008848001144000850800094090004c0100128001048401012084004500200c800103100008c204003020020a820002884000a12000282)]),
(54784996544697, [(7,0x20d00200308010088880021200105080011300800308)]),
(29780503736639, [(3,0x40c2000128204004c0)]),
(37987425851716, [(6,0x83200002a20000a8201005020801220400302)]),
(85769477229256, [(3,0x100c200082120040488)]),
(107581519473245, [(3,0x8a200041220020430)]),
(23336984630114, [(3,0x2b000012122000488)])]

private def part0 : List Nat × StartCommands :=
  ([4620, 4626, 4628, 4642, 4648, 4656],[.inl 879,
  .inl 879,
  .inl 879,
  .inl 879,
  .inl 879,
  .inl 879])
private def part1 : List Nat × StartCommands :=
  ([4738, 4740, 4744, 4768, 4866, 4872],[.inr [.inr [(33,0x37c37c00037c37c37c00037c)], .inr [(33,0x37c37c00037c37c37c00037c)], .inr [(33,0x37c37c00037c37c37c00037c)], .inl 879, .inr [(27,0x37c37c)], .inl 879, .inl 879, .inl 879, .inr [(24,0x37c37c)], .inl 879, .inl 879, .inr [(23,0x0)], .inr [(23,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(21,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(11,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(11,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(35,0x37c37c00037c37c37c00037c)], .inr [(33,0x37c37c00037c37c37c00037c)], .inr [(33,0x37c37c00037c37c37c00037c)], .inr [(33,0x37c37c00037c37c37c00037c)], .inl 879, .inl 879, .inl 879, .inl 879, .inl 879, .inr [(24,0x37c37c)], .inl 879, .inl 879, .inr [(23,0x0)], .inr [(22,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(21,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(11,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(11,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(33,0x37c37c00037c37c37c00037c)], .inr [(31,0x37c37c00037c37c37c00037c)], .inr [(31,0x37c37c00037c37c37c00037c)], .inl 879, .inr [(24,0x37c37c)], .inl 879, .inl 879, .inl 879, .inr [(22,0x37c37c)], .inl 879, .inl 879, .inr [(21,0x0)], .inr [(20,0x0)], .inr [(21,0x0)], .inr [(18,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(10,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(33,0x37c37c00037c37c37c00037c)], .inr [(31,0x37c37c00037c37c37c00037c)], .inr [(31,0x37c37c00037c37c37c00037c)], .inl 879, .inl 879, .inl 879, .inl 879, .inl 879, .inr [(23,0x37c37c)], .inl 879, .inl 879, .inr [(21,0x0)], .inr [(20,0x0)], .inr [(21,0x0)], .inr [(18,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(10,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inl 879, .inr [(27,0x37c37c)], .inl 879, .inl 879, .inl 879, .inr [(24,0x37c37c)], .inl 879, .inl 879, .inr [(23,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(19,0x0)], .inr [(19,0x0)], .inr [(20,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(11,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(10,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inl 879, .inr [(24,0x37c37c)], .inl 879, .inl 879, .inl 879, .inr [(22,0x37c37c)], .inl 879, .inl 879, .inr [(21,0x0)], .inr [(19,0x0)], .inr [(20,0x0)], .inr [(18,0x0)], .inr [(17,0x0)], .inr [(18,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(6,0x0)], .inr [(8,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []]])
private def part2 : List Nat × StartCommands :=
  ([4880, 4896, 5132, 5138, 5140, 5154],[.inr [.inl 879, .inr [(25,0x37c37c)], .inl 879, .inl 879, .inl 879, .inr [(23,0x37c37c)], .inl 879, .inl 879, .inr [(22,0x0)], .inr [(19,0x0)], .inr [(20,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(18,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(7,0x0)], .inr [(10,0x0)], .inr [(8,0x0)], .inr [(11,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(8,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inl 879, .inr [(24,0x37c37c)], .inl 879, .inl 879, .inl 879, .inr [(23,0x37c37c)], .inl 879, .inl 879, .inr [(21,0x0)], .inr [(19,0x0)], .inr [(20,0x0)], .inr [(17,0x0)], .inr [(18,0x0)], .inr [(18,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(6,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inl 879,
  .inr [.inl 879, .inl 879, .inl 879, .inl 879, .inl 879, .inl 879, .inr [(17,0x0)], .inl 879, .inr [(9,0x0)], .inr [(11,0x0)], .inl 879, .inr [(12,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(10,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inl 879, .inl 879, .inl 879, .inr [(4,0x0)], .inr [(4,0x0)], .inl 879, .inl 879, .inl 879, .inl 879, .inr []],
  .inl 879,
  .inl 879])
private def part3 : List Nat × StartCommands :=
  ([5160, 5168, 5186, 5192, 5200, 5250],[.inl 879,
  .inr [.inl 879, .inl 879, .inr [(18,0x0)], .inr [(19,0x0)], .inr [(16,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(11,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inl 879,
  .inl 879,
  .inr [.inr [(19,0x0)], .inr [(20,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(7,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(10,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(11,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(11,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []]])
private def part4 : List Nat × StartCommands :=
  ([5252, 5256, 5280, 5312, 5378, 5384],[.inr [.inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(11,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(11,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(10,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(10,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(10,0x0)], .inr [(11,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(9,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(11,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(10,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(9,0x0)], .inr [(8,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(6,0x0)], .inr [(8,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr []]])
private def part5 : List Nat × StartCommands :=
  ([5392, 5408, 6184, 6192, 6216, 6224],[.inr [.inr [(7,0x0)], .inr [(10,0x0)], .inr [(8,0x0)], .inr [(11,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(8,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(9,0x0)], .inr [(10,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(6,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(4,0x0)], .inr [(5,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(4,0x0)], .inr [(3,0x0)], .inr [(5,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(5,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(5,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []]])
private def part6 : List Nat × StartCommands :=
  ([6280, 6304, 6336, 6408, 6416, 6432],[.inr [.inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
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
private theorem check0 : checkPackedFirst [10, 36, 144, 576, 4420] tables part0 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check1 : checkPackedFirst [10, 36, 144, 576, 4420] tables part1 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check2 : checkPackedFirst [10, 36, 144, 576, 4420] tables part2 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check3 : checkPackedFirst [10, 36, 144, 576, 4420] tables part3 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check4 : checkPackedFirst [10, 36, 144, 576, 4420] tables part4 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check5 : checkPackedFirst [10, 36, 144, 576, 4420] tables part5 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check6 : checkPackedFirst [10, 36, 144, 576, 4420] tables part6 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check7 : checkPackedFirst [10, 36, 144, 576, 4420] tables part7 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check8 : checkPackedFirst [10, 36, 144, 576, 4420] tables part8 = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec 0 3 [10, 36, 144, 576, 4420] := by
  rw [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec]
  refine verified_parts [10, 36, 144, 576, 4420] tables [part0, part1, part2, part3, part4, part5, part6, part7, part8] (by decide +kernel) (by decide +kernel) ?_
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

end E19InsideThirteenFourCheckedPart191

open OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5

namespace E19InsideThirteenFourCheckedPart219

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.Palette := [(66357564872704, [(30,0x1014401005082401410040502040128012048804012100204828041110100428400108800441404010300042a00040a10010282900092000824411008c000422201008310001480010511100128200045010010c02003201000a8820028810008c), (15,0x200c100502a00020a400402882100a0800825000109208002441080908810228000488810821204008300041500140520)]),
(6382894552451, [(30,0x401500002520800144000450810014108004c04001280002488004120840044402010a008842200110302002c00020a8000a2840020a0808424420008c0600222080085004220c0080510202128100048800411400404320000c8040031080008c), (15,0x8d002003100200c200202a02000a402002880010a101002820020940003248040090800822800908881002120004830)]),
(72034446256904, [(30,0x480142104050440014080104a01001220640484010111000843000410a001042200210302002a08000a10040282400092100224442008c00222284000889000214400083010014880004c2020122008045020010c00403200100c402002a001008c), (17,0x20d002003100020c204002a02008a401002840400a08010248090091040023018408a0400222010084800220c10005404001481000510)]),
(44410837404169, [(30,0x12020c005050414014088004c04401211400482004111080043004010a0404422004105080040c3000b000402a00010a0801024860008c08002282000888080214200083020014800204c00101221000430a000c804203100080a8002028840008c), (14,0x2003400004c20000b02000ca804002900008a200122820200940200248060091028024202108c00802220200848)]),
(28433271303050, [(30,0x40148020051000214100204c000092800104844001120800444100105100040c0100a800022840020a0820224801009101002304100888020214101083044014480004c0800128030048800811422004300020c881003101100a8110028a00008c), (15,0x200c808003102000c108023020040a802182880802a10400250002092002024400808c001022802008880012120010828)]),
(41277071671435, [(30,0xc0020a0804540100142200050400094088004888001210004448020108900041480810320002c00080a800102880048a10200282040092000223000108a0800214040083060014480004c2004128900048810011400203130000a8880028802008c), (14,0x83400200c402803081000c100042a02000a40000a822000920800244200090840023020008a08002222800830)]),
(70459670927886, [(30,0x3020c008082800a1480080510020142008050280013002004a0004120804844400810c10004144040a800802884000a11080282800092008024400108c004021400108308001480040511000128001048a00011404004308000c802003102000a8), (14,0x2803402800c800103101000c100023020004a800302880040a10800282200094048024200048c00212280108848)]),
(88091360142487, [(30,0x40020c0004828010144002050401014084004c00011280080484001920900043002210a001040c0800b004002a00100a200802840800a0801424410008c08802280410888008214002052000814440104c020012200083200800c4008028804008c), (13,0x1000d002003200808c200a03040200a800222840004a08002250020092040023000028a08002220100848)]),
(88807341982883, [(30,0x9480080508010140808048800092100044820021110100430004108810041480010300802c01000a808002880008a100402820800922000228840088801021400408304001480080510002122008045100010c00403205000a8008028810008c), (13,0x800d002013200002c400803080002a402002820090920004244001090880023000808a00082120004828)]),
(11639401460908, [(30,0x40024200c08c0000a280804828100150000251008014110004a0040120800844440010a00802c00800a800042884000a080102480008910400230200085002014400484c0800128020048800211404104310000c800403104000a8008028804008c), (10,0x200b200010c400103040008c080402a02000a4004028410009400202480800910)]),
(85369892340014, [(30,0x40020a0108510001142004050440013010084a00101211000482002112008043002010a080042208010500402c00020a804002880008a10002282002092008024420008c0200222040085001020c2000510040128000848820010c01002a080008c), (12,0x403400100c800403042000c081002a00004a10100282014091002024202008c01002220010830)]),
(4489802959151, [(30,0x120c00108280021500008520001142000250400112201004840201208004448100111010043080010a048042200810500202c00010a10100282020092001424400408c00282280040888004214100051040012202004300200c402002a200008c), (13,0x400d000803200100c404003040400a80000a882000a10004282000492004023000048a0000a220010848)]),
(100762793364018, [(30,0x12440800908040228000484820020a00205400041480200508200141040050210013000104a00201220004484040120802044800410a08004144000a2008028480808a0004222080085001014801004c000411400404300100c800403102000a2), (5,0x1000d000013200200c408003043000a20)]),
(83195045711923, [(24,0x1003200020c400803080020c088002900010a100202480040908800228004082800095000025100009420100488040121000443040010520002c00040a10400228004088800412820004520000a2)]),
(63821562708533, [(30,0x802840100a08800250008090800220c100082806014200805020081280200484100120800444800810c008041400210302002c00200a200102840200a0800224400408c0004228001088a00020c0010510800130200048808011440003122000a2), (4,0x2003040008c080202a00004a20)]),
(84345005792056, [(28,0x4003080400c080042900004a20004284080094080024410008a0080222020052000214400085041001280040482800112000443000090880104140020a8200028840009100022280020888200214000845020010c20002a000808c)]),
(56921814077625, [(6,0x23200040a4008024201008300081440002448)]),
(74821831828416, [(9,0x2a400012480020504080122040044801010c100040c00084a00080a2)]),
(30959351137090, [(11,0x2c800103020020a20800150001052040012220004220008b0200020c0200520400130)]),
(91829136624328, [(15,0x10c80800302000294004020c000882800115000404880401120020430002108a00040c0800a2100022880004c0200128)]),
(14161330162251, [(4,0x403040040a400009300010430)]),
(17636044650578, [(4,0x8029000408284001300800288)]),
(85077877731929, [(3,0x10094001020a0008422)])]

private def part0 : List Nat × StartCommands :=
  ([4236, 4258, 4264, 4292, 4296, 4364],[.inr [.inr [(40,0x0), (2,0x0)], .inr [(40,0x0), (2,0x0)], .inr [(40,0x0), (1,0x0)], .inr [(38,0x0)], .inr [(39,0x0)], .inr [(39,0x0)], .inr [(37,0x0)], .inr [(39,0x0)], .inr [(36,0x0)], .inr [(34,0x0)], .inr [(35,0x0)], .inr [(35,0x0)], .inr [(33,0x0)], .inr [(33,0x0)], .inr [(31,0x0)], .inr [(31,0x0)], .inr [(29,0x0)], .inr [(26,0x0)], .inr [(24,0x0)], .inr [(25,0x0)], .inr [(25,0x0)], .inr [(23,0x0)], .inr [(24,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(19,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(10,0x0)], .inr [(11,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(40,0x0), (2,0x0)], .inr [(40,0x0)], .inr [(40,0x0)], .inr [(40,0x0), (1,0x0)], .inr [(38,0x0)], .inr [(39,0x0)], .inr [(39,0x0)], .inr [(37,0x0)], .inr [(35,0x0)], .inr [(37,0x0)], .inr [(34,0x0)], .inr [(36,0x0)], .inr [(34,0x0)], .inr [(32,0x0)], .inr [(33,0x0)], .inr [(31,0x0)], .inr [(31,0x0)], .inr [(25,0x0)], .inr [(27,0x0)], .inr [(24,0x0)], .inr [(26,0x0)], .inr [(24,0x0)], .inr [(22,0x0)], .inr [(24,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(19,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(10,0x0)], .inr [(12,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(40,0x0)], .inr [(39,0x0)], .inr [(39,0x0)], .inr [(39,0x0)], .inr [(37,0x0)], .inr [(37,0x0)], .inr [(35,0x0)], .inr [(35,0x0)], .inr [(35,0x0)], .inr [(35,0x0)], .inr [(34,0x0)], .inr [(32,0x0)], .inr [(31,0x0)], .inr [(31,0x0)], .inr [(31,0x0)], .inr [(29,0x0)], .inr [(25,0x0)], .inr [(25,0x0)], .inr [(25,0x0)], .inr [(24,0x0)], .inr [(22,0x0)], .inr [(21,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(20,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(11,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(40,0x0), (1,0x0)], .inr [(40,0x0), (2,0x0)], .inr [(40,0x0)], .inr [(37,0x0)], .inr [(38,0x0)], .inr [(37,0x0)], .inr [(37,0x0)], .inr [(39,0x0)], .inr [(35,0x0)], .inr [(32,0x0)], .inr [(34,0x0)], .inr [(33,0x0)], .inr [(33,0x0)], .inr [(31,0x0)], .inr [(31,0x0)], .inr [(27,0x0)], .inr [(29,0x0)], .inr [(25,0x0)], .inr [(22,0x0)], .inr [(24,0x0)], .inr [(23,0x0)], .inr [(24,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(19,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(9,0x0)], .inr [(11,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(39,0x0)], .inr [(39,0x0)], .inr [(38,0x0)], .inr [(36,0x0)], .inr [(36,0x0)], .inr [(37,0x0)], .inr [(35,0x0)], .inr [(35,0x0)], .inr [(33,0x0)], .inr [(32,0x0)], .inr [(32,0x0)], .inr [(33,0x0)], .inr [(31,0x0)], .inr [(31,0x0)], .inr [(29,0x0)], .inr [(25,0x0)], .inr [(25,0x0)], .inr [(23,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(23,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(20,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(40,0x0), (1,0x0)], .inr [(39,0x0)], .inr [(40,0x0)], .inr [(38,0x0)], .inr [(35,0x0)], .inr [(37,0x0)], .inr [(36,0x0)], .inr [(34,0x0)], .inr [(33,0x0)], .inr [(33,0x0)], .inr [(31,0x0)], .inr [(31,0x0)], .inr [(31,0x0)], .inr [(29,0x0)], .inr [(26,0x0)], .inr [(24,0x0)], .inr [(25,0x0)], .inr [(25,0x0)], .inr [(23,0x0)], .inr [(22,0x0)], .inr [(23,0x0)], .inr [(21,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(10,0x0)], .inr [(11,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []]])
private def part1 : List Nat × StartCommands :=
  ([4372, 4386, 4392, 4400, 4420, 4424],[.inr [.inr [(40,0x0), (2,0x0)], .inr [(39,0x0)], .inr [(39,0x0)], .inr [(38,0x0)], .inr [(38,0x0)], .inr [(35,0x0)], .inr [(37,0x0)], .inr [(36,0x0)], .inr [(34,0x0)], .inr [(33,0x0)], .inr [(33,0x0)], .inr [(31,0x0)], .inr [(31,0x0)], .inr [(31,0x0)], .inr [(27,0x0)], .inr [(26,0x0)], .inr [(23,0x0)], .inr [(26,0x0)], .inr [(25,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(23,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(9,0x0)], .inr [(12,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(40,0x0), (1,0x0)], .inr [(39,0x0)], .inr [(37,0x0)], .inr [(39,0x0)], .inr [(35,0x0)], .inr [(37,0x0)], .inr [(36,0x0)], .inr [(34,0x0)], .inr [(33,0x0)], .inr [(33,0x0)], .inr [(31,0x0)], .inr [(31,0x0)], .inr [(31,0x0)], .inr [(25,0x0)], .inr [(27,0x0)], .inr [(24,0x0)], .inr [(26,0x0)], .inr [(24,0x0)], .inr [(22,0x0)], .inr [(23,0x0)], .inr [(22,0x0)], .inr [(20,0x0)], .inr [(21,0x0)], .inr [(20,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(10,0x0)], .inr [(12,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(39,0x0)], .inr [(36,0x0)], .inr [(37,0x0)], .inr [(36,0x0)], .inr [(35,0x0)], .inr [(34,0x0)], .inr [(32,0x0)], .inr [(31,0x0)], .inr [(31,0x0)], .inr [(29,0x0)], .inr [(29,0x0)], .inr [(29,0x0)], .inr [(25,0x0)], .inr [(25,0x0)], .inr [(25,0x0)], .inr [(24,0x0)], .inr [(22,0x0)], .inr [(21,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(19,0x0)], .inr [(19,0x0)], .inr [(18,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(11,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(39,0x0)], .inr [(37,0x0)], .inr [(35,0x0)], .inr [(38,0x0)], .inr [(36,0x0)], .inr [(33,0x0)], .inr [(34,0x0)], .inr [(32,0x0)], .inr [(31,0x0)], .inr [(31,0x0)], .inr [(29,0x0)], .inr [(29,0x0)], .inr [(29,0x0)], .inr [(23,0x0)], .inr [(27,0x0)], .inr [(25,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(18,0x0)], .inr [(19,0x0)], .inr [(18,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(38,0x0)], .inr [(40,0x0)], .inr [(37,0x0)], .inr [(34,0x0)], .inr [(36,0x0)], .inr [(34,0x0)], .inr [(33,0x0)], .inr [(33,0x0)], .inr [(31,0x0)], .inr [(31,0x0)], .inr [(31,0x0)], .inr [(27,0x0)], .inr [(29,0x0)], .inr [(25,0x0)], .inr [(22,0x0)], .inr [(24,0x0)], .inr [(23,0x0)], .inr [(22,0x0)], .inr [(23,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(21,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(9,0x0)], .inr [(11,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(36,0x0)], .inr [(37,0x0)], .inr [(35,0x0)], .inr [(33,0x0)], .inr [(34,0x0)], .inr [(34,0x0)], .inr [(31,0x0)], .inr [(31,0x0)], .inr [(29,0x0)], .inr [(29,0x0)], .inr [(29,0x0)], .inr [(25,0x0)], .inr [(25,0x0)], .inr [(23,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(23,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(19,0x0)], .inr [(18,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []]])
private def part2 : List Nat × StartCommands :=
  ([4620, 4628, 4642, 4648, 4656, 4676],[.inr [.inr [(36,0x0)], .inr [(35,0x0)], .inr [(35,0x0)], .inr [(33,0x0)], .inr [(33,0x0)], .inr [(30,0x0)], .inr [(28,0x0)], .inr [(25,0x0)], .inr [(27,0x0)], .inr [(26,0x0)], .inr [(24,0x0)], .inr [(24,0x0)], .inr [(24,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(19,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(10,0x0)], .inr [(11,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(38,0x0)], .inr [(35,0x0)], .inr [(35,0x0)], .inr [(35,0x0)], .inr [(33,0x0)], .inr [(33,0x0)], .inr [(33,0x0)], .inr [(28,0x0)], .inr [(28,0x0)], .inr [(25,0x0)], .inr [(27,0x0)], .inr [(26,0x0)], .inr [(24,0x0)], .inr [(24,0x0)], .inr [(24,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(19,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(9,0x0)], .inr [(12,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(36,0x0)], .inr [(34,0x0)], .inr [(35,0x0)], .inr [(33,0x0)], .inr [(33,0x0)], .inr [(27,0x0)], .inr [(29,0x0)], .inr [(25,0x0)], .inr [(27,0x0)], .inr [(26,0x0)], .inr [(24,0x0)], .inr [(24,0x0)], .inr [(24,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(19,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(10,0x0)], .inr [(12,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(34,0x0)], .inr [(33,0x0)], .inr [(33,0x0)], .inr [(31,0x0)], .inr [(26,0x0)], .inr [(27,0x0)], .inr [(26,0x0)], .inr [(25,0x0)], .inr [(24,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(11,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(35,0x0)], .inr [(33,0x0)], .inr [(33,0x0)], .inr [(33,0x0)], .inr [(31,0x0)], .inr [(31,0x0)], .inr [(25,0x0)], .inr [(28,0x0)], .inr [(26,0x0)], .inr [(23,0x0)], .inr [(24,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(35,0x0)], .inr [(33,0x0)], .inr [(33,0x0)], .inr [(28,0x0)], .inr [(30,0x0)], .inr [(27,0x0)], .inr [(24,0x0)], .inr [(26,0x0)], .inr [(24,0x0)], .inr [(24,0x0)], .inr [(24,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(19,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(9,0x0)], .inr [(11,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []]])
private def part3 : List Nat × StartCommands :=
  ([4680, 4738, 4740, 4744, 4768, 4800],[.inr [.inr [(33,0x0)], .inr [(33,0x0)], .inr [(31,0x0)], .inr [(26,0x0)], .inr [(27,0x0)], .inr [(25,0x0)], .inr [(23,0x0)], .inr [(24,0x0)], .inr [(24,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(27,0x0)], .inr [(29,0x0)], .inr [(28,0x0)], .inr [(24,0x0)], .inr [(26,0x0)], .inr [(25,0x0)], .inr [(23,0x0)], .inr [(24,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(19,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(9,0x0)], .inr [(11,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(28,0x0)], .inr [(30,0x0)], .inr [(27,0x0)], .inr [(24,0x0)], .inr [(26,0x0)], .inr [(26,0x0)], .inr [(23,0x0)], .inr [(24,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(19,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(9,0x0)], .inr [(11,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(26,0x0)], .inr [(27,0x0)], .inr [(25,0x0)], .inr [(23,0x0)], .inr [(24,0x0)], .inr [(23,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(25,0x0)], .inr [(27,0x0)], .inr [(26,0x0)], .inr [(23,0x0)], .inr [(25,0x0)], .inr [(23,0x0)], .inr [(21,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(9,0x0)], .inr [(11,0x0)], .inr [(7,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(25,0x0)], .inr [(27,0x0)], .inr [(25,0x0)], .inr [(22,0x0)], .inr [(24,0x0)], .inr [(24,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(7,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []]])
private def part4 : List Nat × StartCommands :=
  ([5132, 5140, 5154, 5160, 5168, 5188],[.inr [.inr [(22,0x0)], .inr [(21,0x0)], .inr [(22,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(10,0x0)], .inr [(11,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(24,0x0)], .inr [(21,0x0)], .inr [(21,0x0)], .inr [(22,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(9,0x0)], .inr [(12,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(22,0x0)], .inr [(20,0x0)], .inr [(22,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(10,0x0)], .inr [(12,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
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
private theorem check0 : checkPackedFirst [10, 36, 144, 768, 4178] tables part0 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check1 : checkPackedFirst [10, 36, 144, 768, 4178] tables part1 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check2 : checkPackedFirst [10, 36, 144, 768, 4178] tables part2 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check3 : checkPackedFirst [10, 36, 144, 768, 4178] tables part3 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check4 : checkPackedFirst [10, 36, 144, 768, 4178] tables part4 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check5 : checkPackedFirst [10, 36, 144, 768, 4178] tables part5 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check6 : checkPackedFirst [10, 36, 144, 768, 4178] tables part6 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check7 : checkPackedFirst [10, 36, 144, 768, 4178] tables part7 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check8 : checkPackedFirst [10, 36, 144, 768, 4178] tables part8 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check9 : checkPackedFirst [10, 36, 144, 768, 4178] tables part9 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check10 : checkPackedFirst [10, 36, 144, 768, 4178] tables part10 = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec 0 3 [10, 36, 144, 768, 4178] := by
  rw [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec]
  refine verified_parts [10, 36, 144, 768, 4178] tables [part0, part1, part2, part3, part4, part5, part6, part7, part8, part9, part10] (by decide +kernel) (by decide +kernel) ?_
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

end E19InsideThirteenFourCheckedPart219

open OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5

namespace E19InsideThirteenFourCheckedPart343

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.Palette := [(74432095035392, [(30,0x80024400809088142280004888100212040083000420a00104c020012204004842001140490448804111001044210010c00844140040c2001030400c0c0a400248002091040023008008a10002148000540004144001050804013008004a09000a8), (5,0x110a200402842100a080202500010920)]),
(20674647785987, [(30,0x102300010888040214100084800120c08004c00081280100484a00114000244280010c010042880010500203400200c402003084400c08004250001091000424220008c0200214100054002014880005120001420c004a20000c804003120200a8), (11,0x1000c802003100200c200403043000b008002902800a2000428400089200402440008908)]),
(21801759064964, [(30,0x4002880020a1020825008009202002440800908100a220010850400a0a00024a00201220004484001111080044200810a00504140800d010003080200c10080250040092020024200408c10002140200540024148008050800213040004504000a8), (5,0x200c801043100020c20000b020204a40)]),
(11562407445001, [(30,0x4002900008a2001128208009203002440800908010212048083002020a00084a00401210080450020112000844402011081044281000d000103080010c10140250010091004024240008c00c0214004054010014200204c0002114a0003201080c4), (4,0x8803200004c20000b020200b00)]),
(39774518815121, [(30,0x10023020008a0008212020083000820a04004c00401280004488002111100043000410a01004142000c804003101000c200023041010c08a00250480091020024202008c10002280800850002148008051200014200084c06000c840003100100a8), (10,0x23100480c101003021400b000c02882000a1000228210009200012443000908)]),
(9505762200084, [(30,0x42840004a0802024201008a0080a22000283002013008024880041210020450020112008044200090c202042808010500403400040c802003100800c20042302200094001024880009100042280020850120150040051000213000804a20000a8), (4,0x103100800c086002900400a20)]),
(85503714402583, [(30,0x40250020092010024201008c0060214010084840020c000482800312800104880201210200450100111000842880010520043108000c10180302000892000424422008a00022140100540008148020050800413020004510000c802003100400a8), (8,0x2003200100c402003080a80c100082c00402a200202840004a08)]),
(112356883119256, [(30,0xa140a0084800120c08004c010012804004884001210040448010111004044200110c001042800810504003200100c404003082000c1020030210008c24002280020851000150200051000214210004c140012801004500020c800203104400a8), (11,0x24c800103100200c200802c00004a400042880010a10210282000291002024200408a0)]),
(2522154247582, [(30,0x8002220280850a00212020082800112800804880011210400448000911000844200210c001042820010510003402000c801003100008c200803020040940010248000891001024220008c0800228080054200014408084a010011402003202000a8), (10,0x423200002c200303040002a2001028208009400102480080910000a4208008c0)]),
(44037451307423, [(29,0x20c400103080800c100082900800a10002a82004092002024400028a010022200208500021300080484002112002043080010a08003400900c10080250020091008224200808c00022140010540040148100051080014210003201000c4)]),
(72087724777761, [(30,0x102300800888020212004083000420a00404c02001220400484040114000844800210c020042804010510003208000c100023020010940400248040091040024220008a00402142020520200144200050800813001004a002011400403100100a8), (12,0xa003200040c200103040800c080802c00200a400402880010a1000128208009401002480002910)]),
(56079942288933, [(29,0x400c400103080004c080082c0000294000223000408a00042220080828800130020044280010c00044280040d008003101000c208003028000920080244100090800423040008a0100150104052001014480004c040012840004500080c8)]),
(1929025536169, [(22,0x803082000c102002c02000a4002025000208a0800214200084801020a00084c080011420004440021108020340820094200024880008c000214420004a080011400103210000c4)]),
(30393340934446, [(23,0x20c101003020004b00000a3001008a0000a1400884a0180114000844800411102004140100d010003200020c400082480100908800230200085020014800084c004012880003200800c4)]),
(94166663416370, [(17,0x200c408003040800a08010222001085010013000104a000211088003200010920008228004052008014200804c002012800403200100c4)]),
(17807951889203, [(9,0x20c08800290080092010023020004a0010110804030400208a0040130)]),
(221418560053, [(15,0x88c0880025000408c000121400088300081280100488001114001044200810c08003200800c2040023000803210000c4)]),
(37406157967545, [(3,0x800c100101108100304)]),
(22326584128191, [(4,0x230208008508001301000302)]),
(13283590757440, [(6,0xa9004008c002020c00204a00011121000320)]),
(39452547517128, [(9,0x2000c080082900002940040228001085000220a02003201000c40040228)]),
(30104382982731, [(3,0x80a400101140020230)]),
(106851164897499, [(3,0x200b000022221000444)]),
(54778183505130, [(3,0x8009400042220400320)]),
(75472849116149, [(3,0x200094010022200100c4)])]

private def part0 : List Nat × StartCommands :=
  ([4264, 4292, 4296, 4364, 4372, 4386],[.inr [.inr [(40,0x36c00002800000000000000000000000000000036c00001c00000000000036c000018), (4,0x0)], .inl 11, .inr [(40,0x38802800000000000000000000000000037c01c000000378)], .inl 875, .inr [(38,0x38800002800000000000000000000000037c00001c000000000)], .inr [(37,0x38800002800000000000000000000000037c00001c)], .inr [(37,0x38800002800000000000000000000000037c00001c)], .inr [(35,0x38800002800000000000000000000000037c00001c)], .inr [(35,0x38800002800000000000000000000000037c00001c)], .inl 15, .inr [(33,0x38802800000000000000000037c)], .inl 879, .inr [(31,0x388000028000000000000000000000)], .inr [(30,0x388000028000000000000)], .inr [(30,0x388000028000000000000)], .inr [(28,0x388000028000000000000)], .inr [(28,0x388000028000000000000)], .inr [(27,0x388000028)], .inr [(27,0x388000028)], .inr [(25,0x388000028)], .inr [(25,0x388000028)], .inr [(25,0x388000028)], .inr [(25,0x388000028)], .inl 27, .inr [(21,0x388)], .inl 891, .inr [(20,0x0)], .inr [(18,0x0)], .inr [(17,0x0)], .inr [(16,0x0)], .inr [(16,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(10,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(10,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inl 11, .inr [(40,0x38802800000000000000000000000000037c01c00000000036c), (3,0x0)], .inl 863, .inr [(39,0x36c00002800000000000000000000000036c00001c000000)], .inr [(39,0x38800002800000000000000000000000037c00001c000000)], .inl 863, .inl 863, .inr [(37,0x36c00002800000000000000000000000036c00001c)], .inl 15, .inr [(36,0x38802800000000000000000000036c)], .inl 863, .inr [(32,0x36c00002836c000000000000000)], .inr [(32,0x388000028000000000000000000)], .inl 863, .inl 863, .inr [(30,0x36c000028000000000000)], .inr [(29,0x388000028)], .inl 863, .inr [(27,0x388000028)], .inr [(27,0x388000028)], .inl 863, .inl 863, .inl 27, .inr [(25,0x36c)], .inl 863, .inr [(19,0x0)], .inr [(20,0x0)], .inl 863, .inl 863, .inr [(19,0x0)], .inr [(17,0x0)], .inl 863, .inr [(9,0x0)], .inr [(10,0x0)], .inl 863, .inr [(10,0x0)], .inr [(10,0x0)], .inl 863, .inr [(7,0x0)], .inr [(7,0x0)], .inl 863, .inl 863, .inr [(4,0x0)], .inr [(4,0x0)], .inl 863, .inl 863, .inr [(5,0x0)], .inr [], .inr [], .inl 863, .inl 863, .inr []],
  .inr [.inl 11, .inr [(40,0x38802800000000000000000000000000037c01c000000378)], .inl 875, .inr [(38,0x38800002800000000000000000000000037c00001c000000000)], .inr [(37,0x38800002800000000000000000000000037c00001c000000)], .inr [(37,0x38800002800000000000000000000000037c00001c)], .inr [(37,0x38800002800000000000000000000000037c00001c)], .inr [(35,0x38800002800000000000000000000000037c00001c)], .inl 15, .inr [(33,0x38802800000000000000000037c)], .inl 879, .inr [(31,0x388000028000000000000000000000)], .inr [(30,0x388000028000000000000000000)], .inr [(30,0x388000028000000000000)], .inr [(30,0x388000028000000000000)], .inr [(28,0x388000028000000000000)], .inr [(27,0x388000028)], .inr [(27,0x388000028)], .inr [(25,0x388000028)], .inr [(25,0x388000028)], .inr [(25,0x388000028)], .inr [(25,0x388000028)], .inl 27, .inr [(21,0x388)], .inl 891, .inr [(19,0x0)], .inr [(18,0x0)], .inr [(19,0x0)], .inr [(18,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inl 11,
  .inr [.inl 875, .inr [(38,0x38802800000000000000000000037c01c000)], .inr [(39,0x38802800000000000000000000037c01c)], .inr [(37,0x38802800000000000000000000037c01c)], .inl 15, .inl 879, .inr [(33,0x388028000000000000000)], .inr [(34,0x388028000000000000000000)], .inr [(32,0x388028000000)], .inr [(33,0x37c028000000000)], .inr [(30,0x388028000000)], .inr [(31,0x388028000000000)], .inr [(31,0x388028)], .inr [(29,0x388028)], .inr [(29,0x388028)], .inr [(29,0x388028)], .inl 27, .inl 891, .inr [(22,0x0)], .inr [(23,0x0)], .inr [(22,0x0)], .inr [(21,0x0)], .inr [(19,0x0)], .inr [(20,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(9,0x0)], .inr [(11,0x0)], .inr [(8,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inl 875])
private def part1 : List Nat × StartCommands :=
  ([4392, 4400, 4418, 4420, 4424, 4432],[.inr [.inr [(37,0x38800002800000000000000000037c00001c)], .inl 875, .inr [(35,0x38800002800000000000000000037c00001c)], .inl 15, .inr [(33,0x38802800000000000037c)], .inl 879, .inr [(32,0x388000028000000000000000000)], .inr [(30,0x388000028000000)], .inr [(30,0x37c000028000000)], .inr [(29,0x388000028000000000)], .inr [(28,0x388000028000000)], .inr [(29,0x388000028)], .inr [(29,0x388000028)], .inr [(27,0x388000028)], .inr [(27,0x388000028)], .inl 27, .inr [(23,0x388)], .inl 891, .inr [(21,0x0)], .inr [(20,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(18,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(10,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(37,0x38800002800000000000000000037c00001c)], .inl 875, .inr [(35,0x38800002800000000000000000037c00001c)], .inl 15, .inr [(35,0x38802800000000000000000037c)], .inl 879, .inr [(32,0x388000028000000000000000000)], .inr [(30,0x388000028000000)], .inr [(30,0x37c000028000000)], .inr [(28,0x388000028000000)], .inr [(29,0x388000028000000000)], .inr [(29,0x388000028)], .inr [(29,0x388000028)], .inr [(27,0x388000028)], .inr [(27,0x388000028)], .inl 27, .inr [(24,0x388)], .inl 891, .inr [(20,0x0)], .inr [(20,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(18,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inl 15, .inr [(35,0x38802800000000000037c)], .inl 879, .inr [(32,0x388000028000000000000)], .inr [(32,0x388000028000000000000)], .inr [(33,0x37c000028000000000)], .inr [(31,0x388000028000000000)], .inr [(31,0x388000028000000000)], .inr [(31,0x388000028)], .inr [(29,0x388000028)], .inr [(29,0x388000028)], .inr [(29,0x388000028)], .inl 27, .inr [(25,0x388)], .inl 891, .inr [(21,0x0)], .inr [(22,0x0)], .inr [(21,0x0)], .inr [(19,0x0)], .inr [(20,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inl 15, .inr [(37,0x37802800000000000000000037c)], .inl 879, .inr [(32,0x378000028000000000000)], .inr [(32,0x378000028000000000000)], .inr [(33,0x378000028000000000)], .inr [(31,0x378000028000000000)], .inr [(31,0x378000028000000000)], .inr [(31,0x378000028)], .inr [(29,0x378000028)], .inr [(29,0x378000028)], .inr [(29,0x378000028)], .inl 27, .inl 875, .inl 875, .inl 875, .inl 875, .inl 875, .inl 875, .inl 875, .inl 875, .inl 875, .inl 875, .inl 875, .inr [(9,0x0)], .inr [(10,0x0)], .inl 875, .inr [(10,0x378000000000000000000000)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inl 875, .inl 875, .inl 875, .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inl 875, .inl 875, .inl 875, .inl 875, .inl 875],
  .inr [.inl 15, .inr [(33,0x38802800000000000037c)], .inl 879, .inr [(32,0x388000028000000000000000000)], .inr [(30,0x388000028000000000000)], .inr [(31,0x388000028000000000)], .inr [(31,0x37c000028000000000)], .inr [(29,0x388000028000000000)], .inr [(29,0x388000028)], .inr [(29,0x388000028)], .inr [(27,0x388000028)], .inr [(27,0x388000028)], .inl 27, .inr [(23,0x388)], .inl 891, .inr [(20,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(19,0x0)], .inr [(18,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inl 15, .inr [(35,0x38802800000000000000000037c)], .inl 879, .inr [(30,0x388000028000000000000)], .inr [(32,0x388000028000000000000000000)], .inr [(31,0x388000028000000000)], .inr [(31,0x37c000028000000000)], .inr [(29,0x388000028000000000)], .inr [(29,0x388000028)], .inr [(29,0x388000028)], .inr [(27,0x388000028)], .inr [(27,0x388000028)], .inl 27, .inr [(24,0x388)], .inl 891, .inr [(19,0x0)], .inr [(21,0x0)], .inr [(20,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(7,0x0)], .inr [(10,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []]])
private def part2 : List Nat × StartCommands :=
  ([4620, 4628, 4642, 4648, 4656, 4674],[.inl 15,
  .inr [.inl 879, .inr [(31,0x388028000000000)], .inr [(32,0x388028000000)], .inr [(30,0x388028000000)], .inr [(31,0x388028)], .inr [(29,0x388028)], .inr [(29,0x388028)], .inr [(29,0x388028)], .inl 27, .inl 891, .inr [(22,0x0)], .inr [(23,0x0)], .inr [(22,0x0)], .inl 891, .inr [(19,0x0)], .inr [(20,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(9,0x0)], .inr [(11,0x0)], .inr [(8,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inl 879,
  .inr [.inr [(30,0x388000028000000)], .inl 879, .inr [(28,0x388000028000000)], .inr [(29,0x388000028)], .inr [(29,0x388000028)], .inr [(27,0x388000028)], .inr [(27,0x388000028)], .inl 27, .inr [(23,0x388)], .inl 891, .inr [(21,0x0)], .inr [(20,0x0)], .inl 891, .inr [(17,0x0)], .inr [(18,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(10,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(30,0x388000028000000)], .inl 879, .inr [(28,0x388000028000000)], .inr [(29,0x388000028)], .inr [(29,0x388000028)], .inr [(27,0x388000028)], .inr [(27,0x388000028)], .inl 27, .inr [(24,0x388)], .inl 891, .inr [(20,0x0)], .inr [(20,0x0)], .inl 891, .inr [(17,0x0)], .inr [(18,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(31,0x388000028)], .inr [(29,0x388000028)], .inr [(29,0x388000028)], .inr [(29,0x388000028)], .inl 27, .inr [(25,0x388)], .inl 891, .inr [(21,0x0)], .inr [(22,0x0)], .inl 891, .inr [(19,0x0)], .inr [(20,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []]])
private def part3 : List Nat × StartCommands :=
  ([4676, 4680, 4688, 4866, 4868, 4872],[.inr [.inr [(31,0x37c000028)], .inr [(29,0x37c000028)], .inr [(29,0x37c000028)], .inr [(29,0x37c000028)], .inl 27, .inl 879, .inl 879, .inl 879, .inl 879, .inl 879, .inl 879, .inl 879, .inl 879, .inl 879, .inl 879, .inl 879, .inr [(9,0x0)], .inr [(10,0x0)], .inl 879, .inr [(10,0x37c000000000000000000000)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inl 879, .inl 879, .inl 879, .inr [(5,0x0)], .inl 879, .inl 879, .inl 879, .inl 879, .inl 879],
  .inr [.inr [(29,0x388000028)], .inr [(29,0x388000028)], .inr [(27,0x388000028)], .inr [(27,0x388000028)], .inl 27, .inr [(23,0x388)], .inl 891, .inr [(20,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inl 891, .inr [(18,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(29,0x388000028)], .inr [(29,0x388000028)], .inr [(27,0x388000028)], .inr [(27,0x388000028)], .inl 27, .inr [(24,0x388)], .inl 891, .inr [(19,0x0)], .inr [(21,0x0)], .inr [(20,0x0)], .inl 891, .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(7,0x0)], .inr [(10,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inl 27, .inr [(26,0x388)], .inl 891, .inr [(22,0x0)], .inr [(23,0x0)], .inr [(22,0x0)], .inr [(21,0x0)], .inr [(19,0x0)], .inr [(20,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inl 27, .inr [(26,0x388)], .inl 891, .inr [(22,0x0)], .inr [(23,0x0)], .inr [(22,0x0)], .inl 891, .inr [(19,0x0)], .inr [(20,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inl 27, .inr [(24,0x388)], .inl 891, .inr [(20,0x0)], .inr [(21,0x0)], .inr [(20,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(18,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []]])
private def part4 : List Nat × StartCommands :=
  ([4880, 4896, 4928, 5132, 5140, 5154],[.inr [.inl 27, .inr [(24,0x388)], .inl 891, .inr [(20,0x0)], .inr [(21,0x0)], .inr [(20,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(18,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(7,0x0)], .inr [(10,0x0)], .inr [(6,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inl 27, .inr [(24,0x388)], .inl 891, .inr [(20,0x0)], .inr [(21,0x0)], .inr [(20,0x0)], .inl 891, .inr [(17,0x0)], .inr [(18,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inl 27, .inr [(24,0x388)], .inl 891, .inr [(20,0x0)], .inr [(21,0x0)], .inr [(20,0x0)], .inl 891, .inr [(17,0x0)], .inr [(18,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(9,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inl 27,
  .inr [.inl 891, .inr [(19,0x0)], .inr [(21,0x0)], .inr [(18,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(9,0x0)], .inr [(11,0x0)], .inr [(8,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inl 891])
private def part5 : List Nat × StartCommands :=
  ([5160, 5168, 5186, 5188, 5192, 5200],[.inr [.inr [(18,0x0)], .inl 891, .inr [(16,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(10,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(3,0x0)], .inr [(2,0x0)], .inr [(3,0x0)], .inr [(2,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr []],
  .inr [.inr [(19,0x0)], .inl 891, .inr [(16,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(2,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(2,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr []],
  .inr [.inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(17,0x0)], .inl 891, .inr [(9,0x0)], .inr [(10,0x0)], .inl 891, .inr [(10,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inl 891, .inl 891, .inl 891, .inl 891, .inr [(4,0x0)], .inl 891, .inl 891, .inl 891, .inr []],
  .inr [.inr [(17,0x0)], .inr [(15,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(3,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr []],
  .inr [.inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(7,0x0)], .inr [(10,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(2,0x0)], .inr [(3,0x0)], .inr [(2,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr []]])
private def part6 : List Nat × StartCommands :=
  ([5252, 5256, 5280, 5312, 6184, 6192],[.inr [.inr [(9,0x0)], .inr [(10,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(9,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(3,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr []],
  .inr [.inr [(9,0x0)], .inr [(10,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [(3,0x0)], .inr [(2,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr []],
  .inr [.inr [(7,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr []],
  .inr [.inr [(2,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr []],
  .inr [.inr [(2,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr []]])
private def part7 : List Nat × StartCommands :=
  ([6216, 6224, 6280, 6304, 6336, 6408],[.inr [.inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr []],
  .inr [.inr [(4,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr []],
  .inr [.inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr []],
  .inr [.inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr []],
  .inr [.inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr []],
  .inr [.inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []]])
private def part8 : List Nat × StartCommands :=
  ([6416, 6432, 6464, 6664, 6672, 6688],[.inr [.inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [], .inr [], .inr [], .inr []],
  .inr [.inr [], .inr [], .inr [], .inr []],
  .inr [.inr [], .inr [], .inr [], .inr []]])
private def part9 : List Nat × StartCommands :=
  ([6720, 6912, 7176, 7184, 7200, 7232],[.inr [.inr [], .inr [], .inr [], .inr []],
  .inr [.inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [],
  .inr [],
  .inr [],
  .inr []])
private def part10 : List Nat × StartCommands :=
  ([7296],[.inr []])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check0 : checkPackedFirst [10, 36, 640, 1280, 4242] tables part0 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check1 : checkPackedFirst [10, 36, 640, 1280, 4242] tables part1 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check2 : checkPackedFirst [10, 36, 640, 1280, 4242] tables part2 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check3 : checkPackedFirst [10, 36, 640, 1280, 4242] tables part3 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check4 : checkPackedFirst [10, 36, 640, 1280, 4242] tables part4 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check5 : checkPackedFirst [10, 36, 640, 1280, 4242] tables part5 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check6 : checkPackedFirst [10, 36, 640, 1280, 4242] tables part6 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check7 : checkPackedFirst [10, 36, 640, 1280, 4242] tables part7 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check8 : checkPackedFirst [10, 36, 640, 1280, 4242] tables part8 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check9 : checkPackedFirst [10, 36, 640, 1280, 4242] tables part9 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check10 : checkPackedFirst [10, 36, 640, 1280, 4242] tables part10 = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec 0 3 [10, 36, 640, 1280, 4242] := by
  rw [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec]
  refine verified_parts [10, 36, 640, 1280, 4242] tables [part0, part1, part2, part3, part4, part5, part6, part7, part8, part9, part10] (by decide +kernel) (by decide +kernel) ?_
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

end E19InsideThirteenFourCheckedPart343

open OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5

namespace E19InsideThirteenFourCheckedPart347

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.Palette := [(100820374069248, [(19,0x200c100442880100a100402820080940004248200091002024200108a0001222040084810020c0010828000922040048400812082003100040c20430302)]),
(64910840567170, [(18,0xb200040c400103080040c101043020040a400102880020a1008028201009200082440400908110222001083091012202004841000c40002308)]),
(57608859472900, [(21,0x8c800043100020c208023040002c082002c00004a404002880020a10208250100092004022804008880402120002828400122000448420092080083104000c20008302)]),
(39775055686033, [(15,0x400c801023100080c101003020100a200022821000920001244200090800820a000448804012084003101000c20404302)]),
(103560790097048, [(18,0x83200040c400803080200b000012900010a200042840840a08000a4400809082802120004830100128040048800212080403101000c21000302)]),
(12648826191899, [(8,0x23040100a40001248004091020022204008280801280200302)]),
(53911146256800, [(13,0x1000c800013040080b004002900040940080248000888804020c010082800812810004820008c41000302)]),
(72904344902567, [(6,0x80248080088820021200808280009280040308)]),
(83169895921966, [(6,0x83042400c0800212800083101000c20400302)]),
(9017511576117, [(7,0x80c080042c0200094000220c00204a01001208200308)]),
(22324465645119, [(3,0x1000c102002900010908)]),
(63895082049752, [(3,0x1000c0800220c0080302)]),
(26945302235235, [(3,0x20a4004020c0010302)])]

private def part0 : List Nat × StartCommands :=
  ([4364, 4370, 4372, 4386, 4392, 4400],[.inl 11,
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
  ([4642, 4648, 4656, 4674, 4676, 4680],[.inl 15,
  .inl 15,
  .inl 15,
  .inl 15,
  .inl 15,
  .inl 15])
private def part3 : List Nat × StartCommands :=
  ([4866, 4868, 4872, 4880, 4896, 4928],[.inr [.inl 27, .inl 27, .inl 27, .inl 27, .inl 27, .inl 27, .inl 27, .inl 27, .inl 27, .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(7,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inl 863,
  .inr [.inl 27, .inl 27, .inl 27, .inl 27, .inl 27, .inl 27, .inl 27, .inl 27, .inl 27, .inr [(15,0x0)], .inr [(15,0x0)], .inr [(13,0x0)], .inr [(13,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inl 27, .inl 27, .inl 27, .inl 27, .inl 27, .inl 27, .inl 27, .inl 27, .inl 27, .inr [(15,0x0)], .inr [(15,0x0)], .inr [(13,0x0)], .inr [(13,0x0)], .inr [(5,0x0)], .inr [(9,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inl 863,
  .inl 863])
private def part4 : List Nat × StartCommands :=
  ([5132, 5138, 5140, 5154, 5160, 5168],[.inl 27,
  .inl 27,
  .inl 27,
  .inl 27,
  .inl 27,
  .inl 27])
private def part5 : List Nat × StartCommands :=
  ([5186, 5188, 5192, 5250, 5252, 5256],[.inl 27,
  .inl 27,
  .inl 27,
  .inr [.inr [(7,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inl 863,
  .inr [.inr [(7,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(3,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr []]])
private def part6 : List Nat × StartCommands :=
  ([5280, 6184, 6192, 6216, 6280, 6304],[.inl 863,
  .inr [.inr [(3,0x0)], .inl 863, .inr [(2,0x0)], .inl 863, .inr [(3,0x0)], .inr [], .inl 863, .inr []],
  .inr [.inr [(2,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr []],
  .inl 863,
  .inr [.inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr []],
  .inl 863])
private def part7 : List Nat × StartCommands :=
  ([6408, 6416, 6432, 6464, 6664, 6672],[.inr [.inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inl 863,
  .inl 863,
  .inr [.inr [], .inr [], .inr [], .inr []],
  .inr [.inr [], .inr [], .inr [], .inr []]])
private def part8 : List Nat × StartCommands :=
  ([6688, 6720, 6912, 7176, 7184, 7200],[.inl 863,
  .inl 863,
  .inr [.inr [], .inr [], .inl 863, .inl 863, .inr []],
  .inr [],
  .inr [],
  .inl 863])
private def part9 : List Nat × StartCommands :=
  ([7232, 7296],[.inl 863,
  .inr []])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check0 : checkPackedFirst [10, 36, 640, 1280, 4304] tables part0 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check1 : checkPackedFirst [10, 36, 640, 1280, 4304] tables part1 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check2 : checkPackedFirst [10, 36, 640, 1280, 4304] tables part2 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check3 : checkPackedFirst [10, 36, 640, 1280, 4304] tables part3 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check4 : checkPackedFirst [10, 36, 640, 1280, 4304] tables part4 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check5 : checkPackedFirst [10, 36, 640, 1280, 4304] tables part5 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check6 : checkPackedFirst [10, 36, 640, 1280, 4304] tables part6 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check7 : checkPackedFirst [10, 36, 640, 1280, 4304] tables part7 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check8 : checkPackedFirst [10, 36, 640, 1280, 4304] tables part8 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check9 : checkPackedFirst [10, 36, 640, 1280, 4304] tables part9 = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec 0 3 [10, 36, 640, 1280, 4304] := by
  rw [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec]
  refine verified_parts [10, 36, 640, 1280, 4304] tables [part0, part1, part2, part3, part4, part5, part6, part7, part8, part9] (by decide +kernel) (by decide +kernel) ?_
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

end E19InsideThirteenFourCheckedPart347

open OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5

namespace E19InsideThirteenFourCheckedPart351

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.Palette := [(4752844592132, [(3,0x8c804002c00010850)]),
(13235287309341, [(3,0x10c400082c00002890)])]

private def part0 : List Nat × StartCommands :=
  ([6224, 6288, 6336, 6416, 6464, 6672],[.inr [.inr [(1,0x0)], .inl 11],
  .inr [.inr [], .inr [], .inr [(1,0x0)], .inr []],
  .inl 863,
  .inl 11,
  .inl 11,
  .inl 15])
private def part1 : List Nat × StartCommands :=
  ([6720, 6912, 7184, 7232, 7296],[.inl 15,
  .inr [.inl 11, .inl 11, .inr []],
  .inl 11,
  .inl 11,
  .inl 11])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check0 : checkPackedFirst [10, 36, 640, 1280, 6184] tables part0 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check1 : checkPackedFirst [10, 36, 640, 1280, 6184] tables part1 = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec 0 3 [10, 36, 640, 1280, 6184] := by
  rw [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec]
  refine verified_parts [10, 36, 640, 1280, 6184] tables [part0, part1] (by decide +kernel) (by decide +kernel) ?_
  intro part hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl
  · exact check0
  · exact check1

end E19InsideThirteenFourCheckedPart351

open OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5

namespace E19InsideThirteenFourCheckedPart395

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.Palette := [(101163979675648, [(7,0x100510040142000449000812200204842001140010444)]),
(31463641448963, [(5,0x8d0080014404004848001140008448)]),
(41286775086084, [(3,0x105040201220040450)]),
(55756356355589, [(7,0x2c80100144000450840014100204900021120100444)]),
(11223824927626, [(3,0x80d000081220800444)]),
(112307132742160, [(5,0x4d0020012404004840021120002444)])]

private def part0 : List Nat × StartCommands :=
  ([5188, 5192, 5200, 5252, 5256, 5264],[.inr [.inr [(17,0x18c18c18c18c18c18c18c18c18c18c18c18c18c18c18c000)], .inr [(17,0x18c18c18c18c18c18c18c18c18c18c18c18c18c18c18c000)], .inr [(16,0x18c18c18c18c18c18c18c18c18c18c18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c18c18c18c18c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inr [], .inr []],
  .inr [.inr [(17,0x18c18c18c18c18c18c18c18c18c18c18c18c18c18c18c000)], .inr [(15,0x18c18c18c18c18c18c18c18c18c18c18c18c18c000)], .inr [(16,0x18c18c18c18c18c18c18c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inr [.inr [(17,0x18c18c18c18c18c18c18c18c18c18c18c18c18c18c18c000)], .inr [(15,0x18c18c18c18c18c18c18c18c18c18c18c18c18c18c000)], .inr [(16,0x18c18c18c18c18c18c18c18c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c18c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inr [.inr [(16,0x18c18c18c18c18c18c18c18c18c18c18c18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c18c18c18c18c18c18c18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c18c18c18c18c18c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inr []],
  .inr [.inr [(16,0x18c18c18c18c18c18c18c18c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c18c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inr [.inr [(16,0x18c18c18c18c18c18c18c18c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c18c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383]])
private def part1 : List Nat × StartCommands :=
  ([5380, 5384, 5392, 5440, 6184, 6216],[.inr [.inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inr [.inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inr [.inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inr [.inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inl 383,
  .inl 383])
private def part2 : List Nat × StartCommands :=
  ([6224, 6280, 6288, 6304, 6408, 6416],[.inl 383,
  .inl 383,
  .inl 383,
  .inl 383,
  .inl 383,
  .inl 383])
private def part3 : List Nat × StartCommands :=
  ([6432, 6464, 6664, 6672, 6688, 6720],[.inl 383,
  .inl 383,
  .inl 383,
  .inl 383,
  .inl 383,
  .inl 383])
private def part4 : List Nat × StartCommands :=
  ([6784, 7176, 7184, 7232, 7296, 7424],[.inl 383,
  .inl 383,
  .inl 383,
  .inl 383,
  .inl 383,
  .inl 383])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check0 : checkPackedFirst [10, 48, 192, 768, 5154] tables part0 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check1 : checkPackedFirst [10, 48, 192, 768, 5154] tables part1 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check2 : checkPackedFirst [10, 48, 192, 768, 5154] tables part2 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check3 : checkPackedFirst [10, 48, 192, 768, 5154] tables part3 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check4 : checkPackedFirst [10, 48, 192, 768, 5154] tables part4 = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec 0 3 [10, 48, 192, 768, 5154] := by
  rw [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec]
  refine verified_parts [10, 48, 192, 768, 5154] tables [part0, part1, part2, part3, part4] (by decide +kernel) (by decide +kernel) ?_
  intro part hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact check0
  · exact check1
  · exact check2
  · exact check3
  · exact check4

end E19InsideThirteenFourCheckedPart395

open OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5

namespace E19InsideThirteenFourCheckedPart421

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.Palette := [(65532922796032, [(28,0x1003200400c200202c00400a20020250001092080023000804c000112400a04880081208800450120112001044400411082003100080c200203041080c0848024800209122002288000540200144001050820012812003220000c2)]),
(20502853288451, [(30,0x4003200800c400803083000b008002902800a2000124800408c00401300010482800114010044400091081204280010d000803100800c210003044400c08004250020091010024201008a00201500080522100144800050830012880003200020c2)]),
(66334085403652, [(28,0x23200010c400083081000a20208250080092001023020004c04201220002482010114080044200810a20003200020c410003080200c10008302020094024024840009080402280200540120148008051002014202003420000c2)]),
(20393743123973, [(24,0xb08008094002024804008c0020130002049000812200804820021121000444002110a0003401000c800083104000c204003040008c080c02504000920040228400054020014200404a00100c2)]),
(47294767471118, [(26,0x13200040c402003080040b00420288200094008024820004c00021240200488004120804045000090a00203400100c410003080010c0802025080009200802440020908010144000850900012808203404000c2)]),
(26689567197970, [(26,0x403200008c400013081000a2000425000209208082300020490020122040048202811400084440010d000803200040c401003082000c08800248008091004024205008a0100144100050800812800083408000c8)]),
(88659996199444, [(26,0x103200040c40000b080800a4010028800804c040012400024880041208020450020112008044280810a00403400040c802003104000c20002302200094200024400108a0020150040052010014400804a00400c2)]),
(50786383641752, [(21,0x20c800103100200c200042c00004a402001300400490100122004044801011080104281000c800403101000c202003042000940400228004051000214210004a02020c8)]),
(28634550245529, [(16,0x43100410b0002029000028c00401240040488080120804045012011120004280800c8004030404009220002420020520100142)]),
(99268846361246, [(22,0x23200002a204002500002490800120840044800091100084420040d000083200020c400023080200c0a000250000891001024204008a0100150800051000212800803400200c8)]),
(90753766527391, [(19,0x2c2010029000209400021300400488040120840045000091080024288000c4020030402009100022280010540800148200050900012840003414000c8)]),
(107931858768930, [(3,0x89200011120008242)]),
(93634583207075, [(12,0x12c00010920000a300008448002111000844210010a0020304020090a00022801005084000d0)]),
(19519064096937, [(3,0x2000a400400c080040c8)]),
(84196392055086, [(4,0x403100080b0004005220000d0)]),
(26618287555125, [(3,0x20009400801110008428)]),
(35612293548217, [(8,0x203200040a4010024801004444000c8010030208003400020c8)]),
(76539874358847, [(5,0x800a40004111000414800405100080d0)]),
(4761183706439, [(3,0x4a4080011402000c8)]),
(89258978853083, [(3,0x2000a4010011200020d0)]),
(62140414265443, [(3,0x20a404000c200080d0)])]

private def part0 : List Nat × StartCommands :=
  ([4290, 4296, 4304, 4364, 4370, 4372],[.inr [.inl 11, .inl 11, .inl 11, .inl 11, .inr [(38,0x1a81a800000000019c19c00019818c18c18c18c00000000000000002802802802800000000000000000000001c01c01c01c000000)], .inr [(38,0x1a81a800000000019c19c00019819818c18c18c18c18c00000000000000002802802802800000000000000000000001c01c01c01c)], .inr [(36,0x1a81a800000000019c19c00019818c18c18c18c00000000000000002802802802800000000000000000000001c01c01c01c)], .inr [(36,0x1a81a800000000019c19c00019818c18c18c18c00000000000000002802802802800000000000000000000001c01c01c01c)], .inl 15, .inl 15, .inl 15, .inl 15, .inr [(31,0x1a81a800000019c00000019819818c18c18c18c000000000000000028028028028000000000000000000)], .inr [(31,0x1a81a800000019c19c00000019819818c18c18c18c18c000000000000000028028028028000000000000)], .inr [(29,0x1a81a800000019c00000019819818c18c18c18c000000000000000028028028028000000000000)], .inr [(29,0x1a81a800000019c00000019819818c18c18c18c000000000000000028028028028000000000000)], .inr [(28,0x1a81a800000019c19c00000019819818c18c18c18c18c000000000000000000028028028028)], .inr [(28,0x1a81a800000019c19c00000019819818c18c18c18c18c000000000000000000028028028028)], .inr [(26,0x1a81a800000019c00000019818c18c18c18c18c000000000000000000028028028028)], .inr [(26,0x1a81a800000019c00000019818c18c18c18c18c000000000000000000028028028028)], .inr [(26,0x1a81a800019c19c00019819818c18c18c18c18c000000000000000000028028028028)], .inr [(26,0x1a81a800019c19c00019819818c18c18c18c18c000000000000000000028028028028)], .inl 27, .inl 27, .inl 27, .inl 27, .inr [(19,0x1a800000000019c19c00000019819818c18c18c18c000000000)], .inr [(20,0x1a81a800000000019c19c00000019819818c18c18c18c18c000000)], .inr [(17,0x1a800000000019c19c00000019819818c18c18c18c000)], .inr [(17,0x1a800000000019c19c00000019819818c18c18c18c000)], .inr [(16,0x1a800000000019c19c00000019819800718c18c18c)], .inr [(16,0x1a800000000019c19c00000019819800718c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 395, .inl 395, .inr [(7,0x1a81a800019c19c)], .inr [(7,0x1a81a800019c19c)], .inl 399, .inl 399, .inr [(4,0x1a81a8)], .inr [(4,0x1a81a8)], .inr [(5,0x1a81a8)], .inl 411, .inl 411, .inr [], .inr [], .inr []],
  .inr [.inl 11, .inl 11, .inl 11, .inl 11, .inr [(37,0x1a81a800000000019c19c00019818c18c00000000000000002802802802800000000000000000000001c01c01c01c000000000)], .inr [(36,0x1a81a800000000019c19c00019819818c18c18c00000000000000002802802802800000000000000000000001c01c01c01c)], .inr [(36,0x1a81a800000000019c19c00019819818c18c18c00000000000000002802802802800000000000000000000001c01c01c01c)], .inr [(34,0x1a81a800000000019c19c00019818c18c00000000000000002802802802800000000000000000000001c01c01c01c)], .inl 15, .inl 15, .inl 15, .inl 15, .inr [(30,0x1a81a800000019c00000019819818c18c000000000000000028028028028000000000000000000000)], .inr [(29,0x1a81a800000019c19c00000019819818c18c18c000000000000000028028028028000000000000)], .inr [(29,0x1a81a800000019c19c00000019819818c18c18c000000000000000028028028028000000000000)], .inr [(27,0x1a81a800000019c00000019819818c18c000000000000000028028028028000000000000)], .inr [(26,0x1a81a800000019c19c00000019819818c18c18c000000000000000000028028028028)], .inr [(26,0x1a81a800000019c19c00000019819818c18c18c000000000000000000028028028028)], .inr [(24,0x1a81a800000019c00000019818c18c18c000000000000000000028028028028)], .inr [(24,0x1a81a800000019c00000019818c18c18c000000000000000000028028028028)], .inr [(24,0x1a81a800019c19c00019819818c18c18c000000000000000000028028028028)], .inr [(24,0x1a81a800019c19c00019819818c18c18c000000000000000000028028028028)], .inl 27, .inl 27, .inl 27, .inl 27, .inr [(19,0x1a800000000019c19c00000019819818c18c000000000000000)], .inr [(17,0x1a81a800000000019c19c00000019819818c18c18c000)], .inr [(18,0x1a81a800000000019c19c00000019819818c18c18c000000)], .inr [(15,0x1a800000000019c19c00000019819818c18c000)], .inr [(16,0x1a81a800000000019c19c00000019819800718c18c)], .inr [(14,0x1a800000000019c19c00000019819818c18c)], .inl 383, .inl 383, .inl 383, .inl 395, .inl 395, .inr [(7,0x1a81a800019c19c)], .inr [(7,0x1a81a800019c19c)], .inl 399, .inl 399, .inr [(4,0x1a81a8)], .inr [(4,0x1a81a8)], .inr [(5,0x1a81a8)], .inl 411, .inl 411, .inr [], .inr [], .inr []],
  .inr [.inl 11, .inl 11, .inl 11, .inl 11, .inr [(36,0x1a81a800000000019c19c00019818c18c00000000000000002802802802800000000000000000000001c01c01c01c000000)], .inr [(36,0x1a81a800000000019c19c00019819818c18c18c00000000000000002802802802800000000000000000000001c01c01c01c)], .inr [(36,0x1a81a800000000019c19c00019819818c18c18c00000000000000002802802802800000000000000000000001c01c01c01c)], .inr [(34,0x1a81a800000000019c19c00019818c18c00000000000000002802802802800000000000000000000001c01c01c01c)], .inl 15, .inl 15, .inl 15, .inl 15, .inr [(29,0x1a81a800000019c00000019819818c18c000000000000000028028028028000000000000000000)], .inr [(29,0x1a81a800000019c19c00000019819818c18c18c000000000000000028028028028000000000000)], .inr [(29,0x1a81a800000019c19c00000019819818c18c18c000000000000000028028028028000000000000)], .inr [(27,0x1a81a800000019c00000019819818c18c000000000000000028028028028000000000000)], .inr [(26,0x1a81a800000019c19c00000019819818c18c18c000000000000000000028028028028)], .inr [(26,0x1a81a800000019c19c00000019819818c18c18c000000000000000000028028028028)], .inr [(24,0x1a81a800000019c00000019818c18c18c000000000000000000028028028028)], .inr [(24,0x1a81a800000019c00000019818c18c18c000000000000000000028028028028)], .inr [(24,0x1a81a800019c19c00019819818c18c18c000000000000000000028028028028)], .inr [(24,0x1a81a800019c19c00019819818c18c18c000000000000000000028028028028)], .inl 27, .inl 27, .inl 27, .inl 27, .inr [(17,0x1a800000000019c19c00000019819818c18c000000000)], .inr [(17,0x1a81a800000000019c19c00000019819818c18c18c000)], .inr [(18,0x1a81a800000000019c19c00000019819818c18c18c000000)], .inr [(15,0x1a81a800000000019c19c00000019819818c18c000)], .inr [(16,0x1a81a800000000019c19c00000019819800718c18c)], .inr [(14,0x1a800000000019c19c00000019819818c18c)], .inl 383, .inl 383, .inl 383, .inl 395, .inl 395, .inr [(7,0x1a81a800019c19c)], .inr [(7,0x1a81a800019c19c)], .inl 399, .inl 399, .inr [(4,0x1a81a8)], .inr [(4,0x1a81a8)], .inr [(5,0x1a81a8)], .inl 411, .inl 411, .inr [], .inr [], .inr []],
  .inl 11,
  .inl 11,
  .inl 11])
private def part1 : List Nat × StartCommands :=
  ([4386, 4392, 4418, 4420, 4424, 4432],[.inl 11,
  .inr [.inr [(36,0x1a81a800000000019c19c19800018c18c18c18c00000000000000000000002802802802800000000000000001c01c01c01c)], .inr [(36,0x1a81a800000000019c19c19800018c18c18c18c00000000000000000000002802802802800000000000000001c01c01c01c)], .inr [(34,0x1a81a800000000019c19c00018c18c18c00000000000000000000002802802802800000000000000001c01c01c01c)], .inl 15, .inl 15, .inl 15, .inl 15, .inr [(29,0x1a81a800000019c19c00019800018c18c18c18c000000000000000000000028028028028000000)], .inr [(29,0x1a81a800000019c19c00019800018c18c18c18c000000000000000000000028028028028000000)], .inr [(28,0x1a81a800000019c00019800018c18c18c000000000000000000000028028028028000000000)], .inr [(27,0x1a81a800000019c00019800018c18c18c000000000000000000000028028028028000000)], .inr [(28,0x1a81a800000019c19c00019800018c18c18c18c000000000000000000000000028028028028)], .inr [(28,0x1a81a800000019c19c00019800018c18c18c18c000000000000000000000000028028028028)], .inr [(26,0x1a81a800000019c00000018c18c18c18c000000000000000000000000028028028028)], .inr [(26,0x1a81a800019c19c19800018c18c18c18c000000000000000000000000028028028028)], .inl 27, .inl 27, .inl 27, .inl 27, .inr [(18,0x1a81a800000000019c19c00019800018c18c18c18c000000)], .inr [(19,0x1a81a800000000019c19c00019800018c18c18c18c000000000)], .inr [(16,0x1a800000000019c19c00019800018c18c18c000000)], .inr [(16,0x1a800000000019c19c00019800018c18c18c000000)], .inr [(16,0x1a81a800000000019c19c00019800018c18c18c18c)], .inr [(14,0x1a800000000019c19c00019800018c18c18c)], .inr [(14,0x1a800000000019c19c00019800018c18c18c)], .inr [(14,0x1a81a800000000019c19c00019818c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inr [(8,0x1a81a800000019c19c198)], .inl 395, .inr [(7,0x1a81a800019c19c)], .inl 399, .inl 399, .inr [(4,0x19c19c)], .inr [(4,0x1a81a8)], .inr [(5,0x1a81a8)], .inl 411, .inl 411, .inr [], .inr [], .inr []],
  .inr [.inl 15, .inl 15, .inl 15, .inl 15, .inr [(31,0x1a81a800000019c00019819800018c18c18c18c000000000000000000000028028028028000000000000)], .inr [(32,0x1a81a800000019c19c00019819800018c18c18c18c18c000000000000000000000028028028028000000000)], .inr [(30,0x1a81a800000019c00019819800018c18c18c18c000000000000000000000028028028028000000000)], .inr [(30,0x1a81a800000019c00019819800018c18c18c18c000000000000000000000028028028028000000000)], .inr [(30,0x1a81a800000019c19c00019819800018c18c18c18c18c000000000000000000000000028028028028)], .inr [(28,0x1a81a800000019c00019800018c18c18c18c18c000000000000000000000000028028028028)], .inr [(28,0x1a81a800000019c00019800018c18c18c18c18c000000000000000000000000028028028028)], .inr [(28,0x1a81a800019c19c19819800018c18c18c18c18c000000000000000000000000028028028028)], .inl 27, .inl 27, .inl 27, .inl 27, .inr [(21,0x1a800000000019c19c00019819800018c18c18c18c000000000000000)], .inr [(21,0x1a81a800000000019c19c00019819800018c18c18c18c18c000000000)], .inr [(18,0x1a800000000019c19c00019819800018c18c18c18c000000)], .inr [(18,0x1a800000000019c19c00019819800018c18c18c18c000000)], .inr [(18,0x1a81a800000000019c19c00019819800018c18c18c18c18c)], .inr [(16,0x1a800000000019c19c00019819800018c18c18c18c)], .inr [(16,0x1a800000000019c19c00019819800018c18c18c18c)], .inr [(16,0x1a81a800000000019c19c00019819818c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inr [(10,0x1a81a800000019c19c000198198)], .inl 395, .inl 395, .inl 395, .inl 399, .inl 399, .inr [(4,0x19c19c)], .inr [(4,0x1a81a8)], .inr [(5,0x1a81a8)], .inl 411, .inl 411, .inr [], .inr [], .inr []],
  .inr [.inl 15, .inl 15, .inl 15, .inl 15, .inr [(31,0x1a81a800000019c00019819800018c18c18c18c000000000000000000000028028028028000000000000)], .inr [(32,0x1a81a800000019c19c00019819800018c18c18c18c18c000000000000000000000028028028028000000000)], .inr [(30,0x1a81a800000019c00019819800018c18c18c18c000000000000000000000028028028028000000000)], .inr [(30,0x1a81a800000019c00019819800018c18c18c18c000000000000000000000028028028028000000000)], .inr [(30,0x1a81a800000019c19c00019819800018c18c18c18c18c000000000000000000000000028028028028)], .inr [(28,0x1a81a800000019c00019800018c18c18c18c18c000000000000000000000000028028028028)], .inr [(28,0x1a81a800000019c00019800018c18c18c18c18c000000000000000000000000028028028028)], .inr [(28,0x1a81a800019c19c19819800018c18c18c18c18c000000000000000000000000028028028028)], .inl 27, .inl 27, .inl 27, .inl 27, .inr [(21,0x1a800000000019c19c00019819800018c18c18c18c000000000000000)], .inr [(20,0x1a81a800000000019c19c00019819800018c18c18c18c18c000000)], .inr [(18,0x1a800000000019c19c00019819800018c18c18c18c000000)], .inr [(18,0x1a800000000019c19c00019819800018c18c18c18c000000)], .inr [(18,0x1a81a800000000019c19c00019819800018c18c18c18c18c)], .inr [(16,0x1a800000000019c19c00019819800018c18c18c18c)], .inr [(16,0x1a800000000019c19c00019819800018c18c18c18c)], .inr [(16,0x1a81a800000000019c19c00019819818c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inr [(10,0x1a81a800000019c19c000198198)], .inl 395, .inl 395, .inr [(7,0x1a81a800019c19c)], .inl 399, .inl 399, .inr [(4,0x19c19c)], .inr [(4,0x1a81a8)], .inr [(5,0x1a81a8)], .inl 411, .inl 411, .inr [], .inr [], .inr []],
  .inr [.inl 15, .inl 15, .inl 15, .inl 15, .inr [(31,0x1a81a800000019c00019800018c18c18c000000000000000000000028028028028000000000000000000)], .inr [(30,0x1a81a800000019c19c00019800018c18c18c18c000000000000000000000028028028028000000000)], .inr [(30,0x1a81a800000019c19c00019800018c18c18c18c000000000000000000000028028028028000000000)], .inr [(28,0x1a81a800000019c00019800018c18c18c000000000000000000000028028028028000000000)], .inr [(28,0x1a81a800000019c19c00019800018c18c18c18c000000000000000000000000028028028028)], .inr [(28,0x1a81a800000019c19c00019800018c18c18c18c000000000000000000000000028028028028)], .inr [(26,0x1a81a800000019c00000018c18c18c18c000000000000000000000000028028028028)], .inr [(26,0x1a81a800019c19c19800018c18c18c18c000000000000000000000000028028028028)], .inl 27, .inl 27, .inl 27, .inl 27, .inr [(20,0x1a800000000019c19c00019800018c18c18c000000000000000000)], .inr [(18,0x1a81a800000000019c19c00019800018c18c18c18c000000)], .inr [(19,0x1a81a800000000019c19c00019800018c18c18c18c000000000)], .inr [(16,0x1a800000000019c19c00019800018c18c18c000000)], .inr [(16,0x1a81a800000000019c19c00019800018c18c18c18c)], .inr [(14,0x1a800000000019c19c00019800018c18c18c)], .inr [(14,0x1a800000000019c19c19819800018c18c18c)], .inr [(14,0x1a81a800000000019c19c00019818c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inr [(9,0x1a81a800000019c19c000198)], .inl 395, .inl 395, .inl 399, .inl 399, .inr [(4,0x19c19c)], .inr [(4,0x1a81a8)], .inr [(5,0x1a81a8)], .inl 411, .inl 411, .inr [], .inr [], .inr []],
  .inr [.inl 15, .inl 15, .inl 15, .inl 15, .inr [(29,0x1a81a800000019c00019800018c18c18c000000000000000000000028028028028000000000000)], .inr [(30,0x1a81a800000019c19c00019800018c18c18c18c000000000000000000000028028028028000000000)], .inr [(30,0x1a81a800000019c19c00019800018c18c18c18c000000000000000000000028028028028000000000)], .inr [(28,0x1a81a800000019c00019800018c18c18c000000000000000000000028028028028000000000)], .inr [(28,0x1a81a800000019c19c00019800018c18c18c18c000000000000000000000000028028028028)], .inr [(28,0x1a81a800000019c19c00019800018c18c18c18c000000000000000000000000028028028028)], .inr [(26,0x1a81a800000019c00000018c18c18c18c000000000000000000000000028028028028)], .inr [(26,0x1a81a800019c19c19800018c18c18c18c000000000000000000000000028028028028)], .inl 27, .inl 27, .inl 27, .inl 27, .inr [(19,0x1a800000000019c19c00019800018c18c18c000000000000000)], .inr [(18,0x1a81a800000000019c19c00019800018c18c18c18c000000)], .inr [(19,0x1a81a800000000019c19c00019800018c18c18c18c000000000)], .inr [(16,0x1a800000000019c19c00019800018c18c18c000000)], .inr [(16,0x1a81a800000000019c19c00019800018c18c18c18c)], .inr [(14,0x1a800000000019c19c00019800018c18c18c)], .inr [(14,0x1a800000000019c19c00019800018c18c18c)], .inr [(14,0x1a81a800000000019c19c00019818c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inr [(9,0x1a81a800000019c19c000198)], .inl 395, .inl 395, .inl 399, .inl 399, .inr [(4,0x19c19c)], .inr [(4,0x1a81a8)], .inr [(5,0x1a81a8)], .inl 411, .inl 411, .inr [], .inr [], .inr []]])
private def part2 : List Nat × StartCommands :=
  ([4620, 4626, 4628, 4642, 4648, 4674],[.inl 15,
  .inl 15,
  .inl 15,
  .inl 15,
  .inr [.inr [(29,0x1a81a800019c00000019819800018c18c18c18c000000000000000000000028028028028000000)], .inr [(29,0x1a81a800019c00000019819800018c18c18c18c000000000000000000000028028028028000000)], .inr [(27,0x1a81a800000000019819800018c18c18c000000000000000000000028028028028000000)], .inr [(28,0x1a81a800019c00000019819800018c18c18c18c000000000000000000000000028028028028)], .inr [(28,0x1a81a800019c00000019819800018c18c18c18c000000000000000000000000028028028028)], .inr [(26,0x1a81a800000000019800018c18c18c18c000000000000000000000000028028028028)], .inr [(26,0x1a81a819c00019819800018c18c18c18c000000000000000000000000028028028028)], .inl 27, .inl 27, .inl 27, .inl 27, .inr [(18,0x1a81a800000019c00000019819800018c18c18c18c000000)], .inr [(19,0x1a81a800000019c00000019819800018c18c18c18c000000000)], .inr [(16,0x1a800000019c00000019819800018c18c18c000000)], .inr [(16,0x1a800000019c00000019819800018c18c18c000000)], .inr [(16,0x1a81a800000019c00000019819800018c18c18c18c)], .inr [(14,0x1a800000019c00000019819800018c18c18c)], .inr [(14,0x1a800000019c00000019819800018c18c18c)], .inr [(14,0x1a81a800000019c00000019819818c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inr [(8,0x1a81a800019c000198198)], .inl 395, .inl 395, .inr [(6,0x19819800019c)], .inr [(5,0x1a81a819c)], .inl 399, .inr [(4,0x1a81a8)], .inr [(5,0x1a81a8)], .inl 411, .inl 411, .inl 411, .inr [], .inr []],
  .inr [.inr [(30,0x1a81a800019c19c00000019819800018c18c18c18c18c000000000000000000000000028028028028)], .inr [(28,0x1a81a800019c00000019800018c18c18c18c18c000000000000000000000000028028028028)], .inr [(28,0x1a81a800019c00000019800018c18c18c18c18c000000000000000000000000028028028028)], .inr [(28,0x1a81a819c19c00019819800018c18c18c18c18c000000000000000000000000028028028028)], .inl 27, .inl 27, .inl 27, .inl 27, .inr [(21,0x1a800000019c19c00000019819800018c18c18c18c000000000000000)], .inr [(21,0x1a81a800000019c19c00000019819800018c18c18c18c18c000000000)], .inr [(18,0x1a81a800000019c19c00000019819800018c18c18c18c000000)], .inr [(18,0x1a800000019c19c00000019819800018c18c18c18c000000)], .inr [(18,0x1a81a800000019c19c00000019819800018c18c18c18c18c)], .inr [(16,0x1a800000019c19c00000019819800018c18c18c18c)], .inr [(16,0x1a800000019c19c00000019819800018c18c18c18c)], .inr [(16,0x1a81a800000019c19c00000019819818c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inr [(10,0x1a81a800000019c19c000198198)], .inl 395, .inl 395, .inr [(6,0x19819819c19c)], .inr [(7,0x1a81a800019c19c)], .inl 399, .inl 399, .inl 399, .inr [(5,0x1a81a8)], .inl 411, .inl 411, .inl 411, .inr [], .inr []]])
private def part3 : List Nat × StartCommands :=
  ([4676, 4680, 4688, 4866, 4868, 4872],[.inr [.inr [(30,0x1a81a800019c19c00000019819800018c18c18c18c18c000000000000000000000000028028028028)], .inr [(28,0x1a81a800019c00000019800018c18c18c18c18c000000000000000000000000028028028028)], .inr [(28,0x1a81a800019c00000019800018c18c18c18c18c000000000000000000000000028028028028)], .inr [(28,0x1a81a819c19c00019819800018c18c18c18c18c000000000000000000000000028028028028)], .inl 27, .inl 27, .inl 27, .inl 27, .inr [(21,0x1a800000019c19c00000019819800018c18c18c18c000000000000000)], .inr [(20,0x1a81a800000019c19c00000019819800018c18c18c18c18c000000)], .inr [(18,0x1a800000019c19c00000019819800018c18c18c18c000000)], .inr [(18,0x1a800000019c19c00000019819800018c18c18c18c000000)], .inr [(18,0x1a81a800000019c19c00000019819800018c18c18c18c18c)], .inr [(16,0x1a800000019c19c00000019819800018c18c18c18c)], .inr [(16,0x1a800000019c19c00000019819800018c18c18c18c)], .inr [(16,0x1a81a800000019c19c00000019819818c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inr [(10,0x1a81a800000019c19c000198198)], .inl 395, .inl 395, .inr [(6,0x19819819c19c)], .inr [(7,0x1a81a800019c19c)], .inl 399, .inl 399, .inr [(4,0x19c19c)], .inr [(5,0x1a81a8)], .inl 411, .inl 411, .inr [], .inr [], .inr []],
  .inr [.inr [(28,0x1a81a800019c00000019819800018c18c18c18c000000000000000000000000028028028028)], .inr [(28,0x1a81a800019c00000019819800018c18c18c18c000000000000000000000000028028028028)], .inr [(26,0x1a81a800000000019800018c18c18c18c000000000000000000000000028028028028)], .inr [(26,0x1a81a819c00019819800018c18c18c18c000000000000000000000000028028028028)], .inl 27, .inl 27, .inl 27, .inl 27, .inr [(20,0x1a800000019c00000019819800018c18c18c000000000000000000)], .inr [(18,0x1a81a800000019c00000019819800018c18c18c18c000000)], .inr [(19,0x1a81a800000019c00000019819800018c18c18c18c000000000)], .inr [(16,0x1a800000019c00000019819800018c18c18c000000)], .inr [(16,0x1a81a800000019c00000019819800018c18c18c18c)], .inr [(14,0x1a800000019c00000019819800018c18c18c)], .inr [(14,0x1a800000019c00000019819800018c18c18c)], .inr [(14,0x1a81a800000019c00000019819818c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inr [(9,0x1a81a800000019c000198198)], .inl 395, .inl 395, .inr [(5,0x19819819c)], .inr [(6,0x1a81a800019c)], .inl 399, .inl 399, .inr [(5,0x1a81a8)], .inl 411, .inl 411, .inl 411, .inr [], .inr []],
  .inr [.inr [(28,0x1a81a800019c00000019819800018c18c18c18c000000000000000000000000028028028028)], .inr [(28,0x1a81a800019c00000019819800018c18c18c18c000000000000000000000000028028028028)], .inr [(26,0x1a81a800000000019800018c18c18c18c000000000000000000000000028028028028)], .inr [(26,0x1a81a819c00019819800018c18c18c18c000000000000000000000000028028028028)], .inl 27, .inl 27, .inl 27, .inl 27, .inr [(19,0x1a800000019c00000019819800018c18c18c000000000000000)], .inr [(18,0x1a81a800000019c00000019819800018c18c18c18c000000)], .inr [(19,0x1a81a800000019c00000019819800018c18c18c18c000000000)], .inr [(16,0x1a800000019c00000019819800018c18c18c000000)], .inr [(16,0x1a81a800000019c00000019819800018c18c18c18c)], .inr [(14,0x1a800000019c00000019819800018c18c18c)], .inr [(14,0x1a800000019c00000019819800018c18c18c)], .inr [(14,0x1a81a800000019c00000019819818c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inr [(9,0x1a81a800000019c000198198)], .inl 395, .inl 395, .inr [(5,0x19819819c)], .inr [(6,0x1a81a800019c)], .inl 399, .inl 399, .inr [(5,0x1a81a8)], .inl 411, .inl 411, .inl 411, .inr [], .inr []],
  .inr [.inl 27, .inl 27, .inl 27, .inl 27, .inr [(22,0x1a800000019c19c00000019819800018c18c18c18c000000000000000000)], .inr [(20,0x1a81a800000019c19c00000019819800018c18c18c18c18c000000)], .inr [(21,0x1a81a800000019c19c00000019819800018c18c18c18c18c000000000)], .inr [(18,0x1a800000019c19c00000019819800018c18c18c18c000000)], .inr [(18,0x1a800000019c19c00000019819800018c18c18c18c000000)], .inr [(18,0x1a81a800000019c19c00000019819800018c18c18c18c18c)], .inr [(16,0x1a800000019c19c00000019819800018c18c18c18c)], .inr [(16,0x1a800000019c19c00000019819800018c18c18c18c)], .inr [(16,0x1a81a800000019c19c00000019819818c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inr [(9,0x1a81a800019c19c000198198)], .inl 395, .inl 395, .inr [(7,0x19819800019c19c)], .inr [(7,0x1a81a800019c19c)], .inl 399, .inl 399, .inr [(4,0x19c19c)], .inr [(4,0x1a81a8)], .inl 411, .inl 411, .inr [], .inr [], .inr []],
  .inr [.inl 27, .inl 27, .inl 27, .inl 27, .inr [(22,0x1a800000019c19c00000019819800018c18c18c18c000000000000000000)], .inr [(20,0x1a81a800000019c19c00000019819800018c18c18c18c18c000000)], .inr [(21,0x1a81a800000019c19c00000019819800018c18c18c18c18c000000000)], .inr [(18,0x1a800000019c19c00000019819800018c18c18c18c000000)], .inr [(18,0x1a800000019c19c00000019819800018c18c18c18c000000)], .inr [(18,0x1a81a800000019c19c00000019819800018c18c18c18c18c)], .inr [(16,0x1a800000019c19c00000019819800018c18c18c18c)], .inr [(16,0x1a800000019c19c00000019819800018c18c18c18c)], .inr [(16,0x1a81a800000019c19c00000019819818c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inr [(9,0x1a81a800019c19c000198198)], .inl 395, .inl 395, .inr [(7,0x19819800019c19c)], .inr [(7,0x1a81a800019c19c)], .inl 399, .inl 399, .inr [(4,0x19c19c)], .inr [(4,0x1a81a8)], .inl 411, .inl 411, .inr [], .inr [], .inr []],
  .inr [.inl 27, .inl 27, .inl 27, .inl 27, .inr [(20,0x1a800000019c00000019800018c18c18c18c000000000000000000)], .inr [(18,0x1a81a800000019c00000019800018c18c18c18c18c000000)], .inr [(19,0x1a81a800000019c00000019800018c18c18c18c18c000000000)], .inr [(16,0x1a800000019c00000019800018c18c18c18c000000)], .inr [(16,0x1a800000019c00000019800018c18c18c18c000000)], .inr [(16,0x1a81a800000019c00000019800018c18c18c18c18c)], .inr [(14,0x1a800000019c00000019800018c18c18c18c)], .inr [(14,0x1a800000019c00000019800018c18c18c18c)], .inr [(14,0x1a81a800000019c00000019818c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inr [(7,0x1a81a800019c000198)], .inl 395, .inr [(6,0x19819800019c)], .inr [(6,0x1a81a800019c)], .inl 399, .inr [(4,0x19c19c)], .inr [(4,0x1a81a8)], .inl 411, .inl 411, .inr [], .inr [], .inr []]])
private def part4 : List Nat × StartCommands :=
  ([4880, 4896, 4928, 5132, 5138, 5140],[.inr [.inl 27, .inl 27, .inl 27, .inl 27, .inr [(20,0x1a800000019c00000019800018c18c18c18c000000000000000000)], .inr [(18,0x1a81a800000019c00000019800018c18c18c18c18c000000)], .inr [(19,0x1a81a800000019c00000019800018c18c18c18c18c000000000)], .inr [(16,0x1a800000019c00000019800018c18c18c18c000000)], .inr [(16,0x1a800000019c00000019800018c18c18c18c000000)], .inr [(16,0x1a81a800000019c00000019800018c18c18c18c18c)], .inr [(14,0x1a800000019c00000019800018c18c18c18c)], .inr [(14,0x1a800000019c00000019800018c18c18c18c)], .inr [(14,0x1a81a800000019c00000019818c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inr [(7,0x1a81a800019c000198)], .inl 395, .inr [(6,0x19819800019c)], .inr [(6,0x1a81a800019c)], .inl 399, .inr [(4,0x19c19c)], .inr [(4,0x1a81a8)], .inl 411, .inl 411, .inr [], .inr [], .inr []],
  .inr [.inl 27, .inl 27, .inl 27, .inl 27, .inr [(20,0x1a800019c19c00019819800018c18c18c18c000000000000000000)], .inr [(18,0x1a81a800019c19c00019819800018c18c18c18c18c000000)], .inr [(19,0x1a81a800019c19c00019819800018c18c18c18c18c000000000)], .inr [(16,0x1a800019c19c00019819800018c18c18c18c000000)], .inr [(16,0x1a800019c19c00019819800018c18c18c18c000000)], .inr [(16,0x1a81a800019c19c00019819800018c18c18c18c18c)], .inr [(14,0x1a800019c19c00019819800018c18c18c18c)], .inr [(14,0x1a800019c19c00019819800018c18c18c18c)], .inr [(14,0x1a81a800019c19c00019819818c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inr [(7,0x1a81a819c19c198198)], .inl 395, .inl 395, .inr [(6,0x1a81a819c19c)], .inl 399, .inl 399, .inr [(4,0x1a81a8)], .inl 411, .inl 411, .inr [], .inr [], .inr []],
  .inr [.inl 27, .inl 27, .inl 27, .inl 27, .inr [(20,0x1a800019c19c00019819800018c18c18c18c000000000000000000)], .inr [(18,0x1a81a800019c19c00019819800018c18c18c18c18c000000)], .inr [(19,0x1a81a800019c19c00019819800018c18c18c18c18c000000000)], .inr [(16,0x1a800019c19c00019819800018c18c18c18c000000)], .inr [(16,0x1a800019c19c00019819800018c18c18c18c000000)], .inr [(16,0x1a81a800019c19c00019819800018c18c18c18c18c)], .inr [(14,0x1a800019c19c00019819800018c18c18c18c)], .inr [(14,0x1a800019c19c00019819800018c18c18c18c)], .inr [(14,0x1a81a800019c19c00019819818c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inr [(9,0x1a81a800019c19c000198198)], .inl 395, .inl 395, .inr [(6,0x19819819c19c)], .inl 399, .inl 399, .inr [(4,0x19c19c)], .inl 411, .inl 411, .inr [], .inr [], .inr []],
  .inl 27,
  .inl 27,
  .inl 27])
private def part5 : List Nat × StartCommands :=
  ([5154, 5160, 5186, 5188, 5192, 5200],[.inl 27,
  .inr [.inr [(17,0x1a800000000019c19c00000019819800018c18c18c18c000)], .inr [(18,0x1a800000000019c19c00000019819800018c18c18c18c000000)], .inr [(15,0x19c19c00000019819800018c18c18c000)], .inr [(16,0x1a800000000019c19c00000019819800018c18c18c18c)], .inr [(14,0x19c19c00000019819800018c18c18c)], .inr [(14,0x1a800000000019c19c00000019819818c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inr [(8,0x1a800000019c19c000198198)], .inl 395, .inl 395, .inl 395, .inr [(5,0x1a800019c19c)], .inl 399, .inl 399, .inl 399, .inr [(2,0x1a8)], .inr [(3,0x1a8)], .inl 411, .inr [], .inr []],
  .inr [.inr [(16,0x1a800000000019c19c00000019819800018c18c18c18c)], .inr [(16,0x1a800000000019c19c00000019819800018c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inr [(10,0x1a81a800000019c19c000198198)], .inl 395, .inl 395, .inl 395, .inr [(7,0x1a81a800019c19c)], .inl 399, .inl 399, .inl 399, .inr [(4,0x1a81a8)], .inr [(4,0x1a81a8)], .inl 411, .inl 411, .inl 411, .inr []],
  .inr [.inr [(18,0x1a81a800000000019c19c00000019819800018c18c18c18c18c)], .inr [(16,0x1a800000000019c19c00000019819800018c18c18c18c)], .inr [(16,0x1a800000000019c19c00000019819800018c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inr [(10,0x1a81a800000019c19c000198198)], .inl 395, .inl 395, .inr [(6,0x198198000198198)], .inr [(7,0x1a81a800019c19c)], .inl 399, .inl 399, .inr [(3,0x19c19c)], .inr [(4,0x1a81a8)], .inr [(4,0x1a81a8)], .inl 411, .inl 411, .inr [], .inr []],
  .inr [.inr [(16,0x1a800000000019c19c00000019819800018c18c18c18c)], .inr [(14,0x19c19c00000019819800018c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inr [(9,0x1a800000019c19c000198198)], .inl 395, .inl 395, .inl 395, .inr [(6,0x1a800019c19c)], .inl 399, .inl 399, .inl 399, .inr [(3,0x1a8)], .inr [(3,0x1a8)], .inl 411, .inl 411, .inr []],
  .inr [.inr [(16,0x1a800000000019c19c00000019819800018c18c18c18c)], .inr [(14,0x19c19c00000019819800018c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inr [(9,0x1a800000019c19c000198198)], .inl 395, .inl 395, .inl 395, .inr [(6,0x1a800019c19c)], .inl 399, .inl 399, .inl 399, .inr [(3,0x1a8)], .inr [(3,0x1a8)], .inl 411, .inl 411, .inr []]])
private def part6 : List Nat × StartCommands :=
  ([5250, 5256, 5264, 5312, 6184, 6216],[.inr [.inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inr [(10,0x1a81a800000019c19c000198198)], .inl 395, .inl 395, .inl 395, .inr [(6,0x1a81a800019c19c)], .inl 399, .inl 399, .inl 399, .inr [(3,0x1a81a8)], .inr [(4,0x1a81a8)], .inl 411, .inl 411, .inr [], .inr []],
  .inr [.inl 383, .inl 383, .inl 383, .inl 383, .inr [(9,0x1a800000019c19c000198198)], .inl 395, .inl 395, .inl 395, .inr [(5,0x1a800019c19c)], .inl 399, .inl 399, .inl 399, .inr [(2,0x1a8)], .inr [(3,0x1a8)], .inl 411, .inr [], .inr []],
  .inr [.inl 383, .inl 383, .inl 383, .inl 383, .inr [(9,0x1a800000019c19c000198198)], .inl 395, .inl 395, .inl 395, .inr [(5,0x1a800019c19c)], .inl 399, .inl 399, .inl 399, .inr [(2,0x1a8)], .inr [(3,0x1a8)], .inl 411, .inr [], .inr []],
  .inr [.inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 395, .inl 395, .inl 395, .inr [(6,0x1a81a800019c19c)], .inl 399, .inl 399, .inl 399, .inr [(3,0x1a81a8)], .inr [(3,0x1a81a8)], .inl 411, .inl 411, .inr []],
  .inl 383,
  .inl 383])
private def part7 : List Nat × StartCommands :=
  ([6224, 6280, 6288, 6336, 6408, 6416],[.inl 383,
  .inl 383,
  .inl 383,
  .inr [.inl 395, .inl 395, .inl 395, .inl 399, .inl 399, .inl 399, .inr [(3,0x1a81a8)], .inl 411, .inl 411, .inl 411],
  .inl 395,
  .inl 395])
private def part8 : List Nat × StartCommands :=
  ([6432, 6464, 6664, 6672, 6688, 6720],[.inr [.inl 395, .inl 395, .inl 395, .inl 395, .inl 395, .inl 395, .inl 395],
  .inr [.inl 399, .inl 399, .inl 399, .inl 411, .inl 411, .inl 411, .inr []],
  .inl 399,
  .inl 399,
  .inr [.inl 399, .inl 399, .inl 399, .inl 399],
  .inr [.inl 411, .inl 411, .inl 411, .inr []]])
private def part9 : List Nat × StartCommands :=
  ([6912, 7176, 7184, 7200, 7232, 7296],[.inr [.inl 411, .inl 411, .inl 411, .inr [], .inr []],
  .inl 411,
  .inl 411,
  .inr [],
  .inr [],
  .inr []])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check0 : checkPackedFirst [10, 48, 640, 1280, 4260] tables part0 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check1 : checkPackedFirst [10, 48, 640, 1280, 4260] tables part1 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check2 : checkPackedFirst [10, 48, 640, 1280, 4260] tables part2 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check3 : checkPackedFirst [10, 48, 640, 1280, 4260] tables part3 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check4 : checkPackedFirst [10, 48, 640, 1280, 4260] tables part4 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check5 : checkPackedFirst [10, 48, 640, 1280, 4260] tables part5 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check6 : checkPackedFirst [10, 48, 640, 1280, 4260] tables part6 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check7 : checkPackedFirst [10, 48, 640, 1280, 4260] tables part7 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check8 : checkPackedFirst [10, 48, 640, 1280, 4260] tables part8 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check9 : checkPackedFirst [10, 48, 640, 1280, 4260] tables part9 = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec 0 3 [10, 48, 640, 1280, 4260] := by
  rw [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec]
  refine verified_parts [10, 48, 640, 1280, 4260] tables [part0, part1, part2, part3, part4, part5, part6, part7, part8, part9] (by decide +kernel) (by decide +kernel) ?_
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

end E19InsideThirteenFourCheckedPart421

open OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5

namespace E19InsideThirteenFourCheckedPart434

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.Palette := [(48013759586304, [(30,0x20250001092080024420008c0400224000449020012224204840081208800450104112201044400411080084240080c802003100080c104203020040a204102840840a0a2002288000540200144001050820012820004921000c21000250280054), (6,0x103200400c201803040100a801002880008a10)]),
(65698472154116, [(30,0x1023002004904201220002482010114000444420011080a042800110500803200020c410003080200c100083020600a1008028201008a00102244000850080150009052002014208004a048012440004500800d004003200080c48000308088054), (9,0x8c800043100020c200023040100a804002880024a102082501000920)]),
(73543963411973, [(29,0x2c200012a00100a20200284008094000422400284c00081240020488002112100044400211088004241000c800083104000c200023020020a202002840010a080402280020890020144400050801012800404900041140040308040054)]),
(99510989785609, [(30,0x12a00400a10000a48040091008012401004841001208080450002111020044204090a02104240800c802103080800c100402900100a1000428200408a00402140040540004144040050a00012400084508000d020003201000c42000308040094), (3,0x2000c800013080200b00)]),
(55320304583571, [(30,0x80024800808c021012420404840101208010448080111200044204410a040042400110500043201000c400403080800c101002900410a2040028240008a00102241400540100148000851100012801004500a00c800203104000c20080251000054), (4,0xb100800c104022a00020a20)]),
(55405081401497, [(30,0x4248200091000822401004c010012410404888001212000482010114001044400411084004280010c400403045000a400402880040a1001028210008a0008224002052110014280004a001012420003400040c820003108000c20008250200054), (7,0x100c800043100040c202003040400b000042a00040a20)]),
(47006810465690, [(30,0x20284002049020012202004840801208018448008111000844204010a040042400110500203202000c408043080010c108003020200a20400228002089010021400085200a0144001050800812802004900020d002003200020c20800250010054), (6,0x2003200100c408003080004c102012c00020a20)]),
(89351066949024, [(30,0x42840040940080248008091000823008004888001208400448000911001044200410a002042404010510003200010c201003020200a400202880008a0900022800088911001500400521000128100049000211400103420000c80010308040094), (2,0x43100004c10)]),
(90851448820899, [(24,0x13200800c400032c00080a2000424800049108002300080488100114008044810010a04003080210c082002900200a080102244200852000150001051008014200104a00201140008250084054)]),
(97000942246180, [(26,0x2003200020c1000828800209102001300020488100121000842880010900103200010c204003040800c080082900020a2001028420008a00042140020540008148008051000414220004900041140040310100094)]),
(11227472485159, [(29,0x2c200802c00204a800802880200a1008025000044c0040114000844800090a000842404010501003200800c400403080100c100083020800a401002884800a082002280008892000214004054000814808005080801280020490010094)]),
(72261260482729, [(25,0x8c408003082000c102002c00020a80800250200092000224400084c00401210020450001112010042404010500043100200a400082880040a12000148000851000214220004a002012400204500100c4)]),
(65563960836398, [(3,0x84480008a104000d0)]),
(58841631116722, [(7,0x4c80020122200045010010908004140080a404000c4)]),
(65428746722368, [(5,0x2c80001112000430201008508000c4)]),
(84734273663309, [(3,0x809400008a40800054)]),
(63087729860827, [(4,0x228404004482000a200020c4)]),
(79835869387878, [(3,0x2c8004025004000c4)])]

private def part0 : List Nat × StartCommands :=
  ([4172, 4180, 4236, 4244, 4290, 4292],[.inl 17,
  .inr [.inl 39, .inr [(40,0x1ea0000000000001c20000000001d80001b418c18c00000000000000000006a000000000000000000000000000000042000000000058)], .inr [(38,0x1ea0000000000001c20000000001d800018c00000000000000000006a000000000000000000000000000000042000000000058)], .inl 75, .inr [(38,0x1ea0000000000001c20000001d80000001b418c18c00000000000000000000000006a000000000000000000000000042000000)], .inr [(35,0x1ea0000000000001c20000000000001b418c00000000000000000000000006a000000000000000000000000042000)], .inr [(38,0x1ea0000000000001c20000001d80000001b418c18c00000000000000000000000006a000000000000000000000000000000042)], .inr [(36,0x1ea0000000000001c20000000000001b418c00000000000000000000000006a000000000000000000000000000000042)], .inl 53, .inr [(33,0x1ea0000000001c20000000001d80000001b418c18c00000000000000000000000006a000000000000000000)], .inr [(31,0x1ea0000000000000000001d80000001b418c00000000000000000000000006a000000000000000000)], .inr [(31,0x1ea0000000001c20000000001d80000001b418c18c00000000000000000000000006a000000000000)], .inr [(31,0x1ea0000000001c20000000001d80000001b418c18c00000000000000000000000006a000000000000)], .inr [(29,0x1ea0000000000000000001d800000018c18c00000000000000000000000006a000000000000)], .inr [(29,0x1ea0000001c20000000001d80001b418c18c00000000000000000000000006a000000000000)], .inr [(28,0x1ea0000000001c20000000001d80000001b418c18c00000000000000000000000000006a)], .inr [(28,0x1ea0000000001c20000000001d80000001b418c18c00000000000000000000000000006a)], .inr [(26,0x1ea0000000000000000000000001b418c18c00000000000000000000000000006a)], .inr [(26,0x1ea0000001c20000001d80000001b418c18c00000000000000000000000000006a)], .inr [(26,0x1ea0000001c20000001d80000001b418c18c00000000000000000000000000006a)], .inl 93, .inr [(24,0x1ea0000000000001c20000000001d80000001b418c18c000000000000000000)], .inr [(21,0x1c20000000001d80000001b418c000000000000000)], .inr [(21,0x1ea0000000000001c20000000001d80000001b418c18c000000000)], .inr [(19,0x1c20000000001d80000001b418c000000000)], .inr [(18,0x1ea0000000000001c20000000001d80000001b418c18c)], .inr [(18,0x1ea0000000000001c20000000001d80000001b418c18c)], .inr [(16,0x1c20000000001d800000018c18c)], .inr [(16,0x1ea0000000000001c20000000001d80001b418c18c)], .inr [(16,0x1ea0000000000001c20000000001d80001b418c18c)], .inl 383, .inl 383, .inl 423, .inr [(9,0x1ea0000001c20000001d8)], .inr [(10,0x1ea0000000001c20000001d8)], .inl 459, .inr [(7,0x1ea0000001c2)], .inr [(7,0x1ea0000001c2)], .inr [(8,0x1ea0000000001c2)], .inl 437, .inr [(4,0x1ea)], .inr [(4,0x1ea)], .inr [(4,0x1ea)], .inr [(5,0x1ea)], .inl 477, .inr [], .inr [], .inr [], .inr []],
  .inl 39,
  .inr [.inr [(40,0x1ea0000000000001c20000000001d818c18c18c18c00000000000000000006a000000000000000000000000042000000000000000058)], .inr [(38,0x1ea0000000000001c20000000001d818c18c00000000000000000006a000000000000000000000000042000000000000000058)], .inl 75, .inr [(37,0x1ea0000000000001c20000001d800018c18c18c18c00000000000000000000000006a000000000000000000042000000000)], .inr [(35,0x1ea0000000000001c200000000018c18c18c00000000000000000000000006a000000000000000000042000000000)], .inr [(36,0x1ea0000000000001c20000001d800018c18c18c18c00000000000000000000000006a000000000000000000000000042)], .inr [(36,0x1ea0000000000001c20000001d800018c18c18c18c00000000000000000000000006a000000000000000000000000042)], .inr [(34,0x1ea0000000000001c200000000018c18c18c00000000000000000000000006a000000000000000000000000042)], .inr [(34,0x1ea0000000000001c20001d800018c18c18c00000000000000000000000006a000000000000000000000000042)], .inl 53, .inr [(32,0x1ea0000000001c20000000001d800018c18c18c18c00000000000000000000000006a000000000000000)], .inr [(29,0x1ea0000000000000000001d800018c18c18c00000000000000000000000006a000000000000)], .inr [(31,0x1ea0000000001c20000000001d800018c18c18c18c00000000000000000000000006a000000000000)], .inr [(29,0x1ea0000000000000000001d800018c18c18c00000000000000000000000006a000000000000)], .inr [(28,0x1ea0000000001c20000000001d800018c18c18c18c00000000000000000000000000006a)], .inr [(28,0x1ea0000000001c20000000001d800018c18c18c18c00000000000000000000000000006a)], .inr [(26,0x1ea00000000000000000000018c18c18c18c00000000000000000000000000006a)], .inr [(26,0x1ea0000001c20000001d800018c18c18c18c00000000000000000000000000006a)], .inr [(26,0x1ea0000001c20000001d800018c18c18c18c00000000000000000000000000006a)], .inl 93, .inr [(24,0x1ea0000000000001c20000000001d800018c18c18c18c000000000000000000)], .inr [(21,0x1c20000000001d800018c18c18c000000000000000)], .inr [(19,0x1ea0000000000001c20000000001d800018c18c18c18c000)], .inr [(20,0x1ea0000000000001c20000000001d800018c18c18c18c000000)], .inr [(17,0x1c20000000001d800018c18c18c000)], .inr [(18,0x1ea0000000000001c20000000001d800018c18c18c000000)], .inr [(18,0x1ea0000000000001c20000000001d800018c18c18c18c)], .inr [(16,0x1c20000000001d800018c18c18c)], .inr [(16,0x1ea0000000000001c20000000001d818c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inr [(10,0x1ea0000000001c20000001d8)], .inl 459, .inr [(7,0x1ea0000001c2)], .inr [(7,0x1ea0000001c2)], .inr [(8,0x1ea0000000001c2)], .inl 437, .inr [(4,0x1ea)], .inr [(4,0x1ea)], .inr [(4,0x1ea)], .inr [(5,0x1ea)], .inl 477, .inr [], .inr [], .inr [], .inr []],
  .inr [.inl 75, .inr [(38,0x1ea0000000000001c200000018c18c18c18c18c18c00000000000000000000000006a000000000000000000000000042000000)], .inr [(38,0x1ea0000000000001c200000018c00018c18c18c18c00000000000000000000000006a000000000000000000000000042000000)], .inr [(36,0x18c00000000000018c00000000018c18c18c00000000000000000000000006a000000000000000000000000042000000)], .inr [(38,0x1ea0000000000001c200000018c00018c18c18c18c00000000000000000000000006a000000000000000000000000000000042)], .inr [(36,0x18c00000000000018c00000000018c18c18c00000000000000000000000006a000000000000000000000000000000042)], .inr [(36,0x18c00000000000018c00018c00018c18c18c00000000000000000000000006a000000000000000000000000000000042)], .inl 53, .inr [(32,0x1ea00000000018c00000000018c18c18c18c18c18c00000000000000000000000006a000000000000000)], .inr [(32,0x1ea00000000018c00000000018c00018c18c18c18c00000000000000000000000006a000000000000000)], .inr [(30,0x18c00000000000000000018c00018c18c18c00000000000000000000000006a000000000000000)], .inr [(31,0x1ea00000000018c00000000018c00018c18c18c18c00000000000000000000000006a000000000000)], .inr [(29,0x18c00000000000000000018c00018c18c18c00000000000000000000000006a000000000000)], .inr [(29,0x18c00000018c00000000018c18c18c18c18c00000000000000000000000006a000000000000)], .inr [(28,0x18c00000000018c00000000018c00018c18c18c18c00000000000000000000000000006a)], .inr [(28,0x1ea00000000018c00000000018c00018c18c18c18c00000000000000000000000000006a)], .inr [(26,0x18c00000000000000000018c18c18c18c18c00000000000000000000000000006a)], .inr [(26,0x18c00000018c00000018c00018c18c18c18c00000000000000000000000000006a)], .inr [(26,0x18c00000018c00000018c00018c18c18c18c00000000000000000000000000006a)], .inl 93, .inr [(21,0x18c00000000000018c00000000018c18c18c18c18c18c000000000)], .inr [(22,0x18c00000000000018c00000000018c00018c18c18c18c000000000000)], .inr [(20,0x18c00000000018c00018c18c18c000000000000)], .inr [(20,0x18c00000000000018c00000000018c00018c18c18c18c000000)], .inr [(18,0x18c00000000018c00018c18c18c000000)], .inr [(18,0x18c00000000000018c00000000018c00018c18c18c000000)], .inr [(18,0x18c00000000000018c00000000018c00018c18c18c18c)], .inr [(16,0x18c00000000018c00018c18c18c)], .inr [(16,0x18c00000000000018c00000000018c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inr [.inl 75, .inr [(39,0x1ea0000000000001c20000001d818c18c18c18c18c00000000000000000000000006a000000000000000000000000042000000000)], .inr [(39,0x1ea0000000000001c20000001d800018c18c18c18c00000000000000000000000006a000000000000000000000000042000000000)], .inr [(36,0x1ea0000000000001c200000000018c18c18c00000000000000000000000006a000000000000000000000000042000000)], .inr [(38,0x1ea0000000000001c20000001d800018c18c18c18c00000000000000000000000006a000000000000000000000000000000042)], .inr [(36,0x1ea0000000000001c200000000018c18c18c00000000000000000000000006a000000000000000000000000000000042)], .inr [(36,0x1ea0000000000001c20001d818c18c18c18c00000000000000000000000006a000000000000000000000000000000042)], .inl 53, .inr [(33,0x1ea0000000001c20000000001d818c18c18c18c18c00000000000000000000000006a000000000000000000)], .inr [(33,0x1ea0000000001c20000000001d800018c18c18c18c00000000000000000000000006a000000000000000000)], .inr [(30,0x1ea0000000000000000001d800018c18c18c00000000000000000000000006a000000000000000)], .inr [(31,0x1ea0000000001c20000000001d800018c18c18c18c00000000000000000000000006a000000000000)], .inr [(29,0x1ea0000000000000000001d800018c18c18c00000000000000000000000006a000000000000)], .inr [(29,0x1ea0000001c20000000001d818c18c18c18c00000000000000000000000006a000000000000)], .inr [(28,0x1ea0000000001c20000000001d818c18c18c18c18c00000000000000000000000000006a)], .inr [(28,0x1ea0000000001c20000000001d800018c18c18c18c00000000000000000000000000006a)], .inr [(26,0x1ea00000000000000000018c18c18c18c18c00000000000000000000000000006a)], .inr [(26,0x1ea0000001c20000001d800018c18c18c18c00000000000000000000000000006a)], .inr [(26,0x1ea0000001c20000001d818c18c18c18c18c00000000000000000000000000006a)], .inl 93, .inr [(23,0x1ea0000000000001c20000000001d818c18c18c18c18c000000000000000)], .inr [(24,0x1ea0000000000001c20000000001d818c18c18c18c18c000000000000000000)], .inr [(20,0x1c20000000001d800018c18c18c000000000000)], .inr [(20,0x1ea0000000000001c20000000001d800018c18c18c18c000000)], .inr [(18,0x1c20000000001d818c18c18c18c000000)], .inr [(18,0x1ea0000000000001c20000000001d800018c18c18c000000)], .inr [(18,0x1ea0000000000001c20000000001d800018c18c18c18c)], .inr [(16,0x1c20000000001d800018c18c18c)], .inr [(16,0x1ea0000000000001c20000000001d818c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 459, .inr [(7,0x1ea0000001c2)], .inr [(7,0x1ea0000001c2)], .inr [(8,0x1ea0000000001c2)], .inl 437, .inr [(4,0x1ea)], .inr [(4,0x1ea)], .inr [(4,0x1ea)], .inr [(5,0x1ea)], .inl 477, .inr [], .inr [], .inr [], .inr []]])
private def part1 : List Nat × StartCommands :=
  ([4296, 4304, 4364, 4372, 4388, 4392],[.inr [.inl 75, .inr [(36,0x1ea0000000000001c200000018c18c18c18c00000000000000000000000006a000000000000000000000000042000000)], .inr [(36,0x1ea0000000000001c200000018c00018c18c00000000000000000000000006a000000000000000000000000042000000)], .inr [(35,0x18c00000000000018c00000000018c00000000000000000000000006a000000000000000000000000042000000000)], .inr [(36,0x18c00000000000018c00000018c00018c18c00000000000000000000000006a000000000000000000000000000000042)], .inr [(36,0x1ea0000000000001c200000018c18c18c18c00000000000000000000000006a000000000000000000000000000000042)], .inr [(34,0x18c00000000000018c00018c18c18c00000000000000000000000006a000000000000000000000000000000042)], .inl 53, .inr [(30,0x1ea00000000018c00000000018c18c18c18c00000000000000000000000006a000000000000000)], .inr [(30,0x1ea00000000018c00000000018c00018c18c00000000000000000000000006a000000000000000)], .inr [(29,0x18c00000000000000000018c00018c00000000000000000000000006a000000000000000000)], .inr [(29,0x18c00000000018c00000000018c00018c18c00000000000000000000000006a000000000000)], .inr [(29,0x1ea00000000018c00000000018c00018c18c00000000000000000000000006a000000000000)], .inr [(27,0x18c00000018c00000000018c18c18c00000000000000000000000006a000000000000)], .inr [(26,0x18c18c00000018c00000000018c18c18c18c00000000000000000000000000006a)], .inr [(26,0x1ea00000000018c00000000018c00018c18c00000000000000000000000000006a)], .inr [(24,0x18c00000000000000000018c18c18c00000000000000000000000000006a)], .inr [(24,0x18c00000018c00000018c00018c18c00000000000000000000000000006a)], .inr [(24,0x18c00000018c00000018c18c18c18c00000000000000000000000000006a)], .inl 93, .inr [(19,0x18c00000000000018c00000000018c18c18c18c000000000)], .inr [(20,0x18c00000000000018c00000000018c18c18c18c000000000000)], .inr [(20,0x18c00000000018c00018c000000000000000000)], .inr [(18,0x18c00000000000018c00000000018c00018c18c000000)], .inr [(18,0x18c00000000000018c00000000018c00018c18c000000)], .inr [(16,0x18c00000000000018c00000000018c00018c000000)], .inr [(16,0x18c00000000000018c00000000018c00018c18c)], .inr [(16,0x18c00000000000018c18c00000018c00018c18c)], .inr [(14,0x18c00000000000018c00000000018c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inr [.inl 75, .inr [(37,0x1ea0000000000001c200000018c18c18c18c00000000000000000000000006a000000000000000000000000042000000000)], .inr [(36,0x1ea0000000000001c200000018c18c18c18c00000000000000000000000006a000000000000000000000000042000000)], .inr [(34,0x18c00000000000018c00000018c18c00000000000000000000000006a000000000000000000000000042000000)], .inr [(36,0x18c00000000000018c00000018c18c18c18c00000000000000000000000006a000000000000000000000000000000042)], .inr [(36,0x1ea0000000000001c200000018c18c18c18c00000000000000000000000006a000000000000000000000000000000042)], .inr [(34,0x18c00000000000018c00000018c18c00000000000000000000000006a000000000000000000000000000000042)], .inl 53, .inr [(31,0x1ea00000000018c00000000018c18c18c18c00000000000000000000000006a000000000000000000)], .inr [(30,0x1ea00000000018c00000000018c18c18c18c00000000000000000000000006a000000000000000)], .inr [(28,0x18c00000000000000000018c18c18c00000000000000000000000006a000000000000000)], .inr [(29,0x18c18c00000000018c00000000018c18c18c18c00000000000000000000000006a000000000000)], .inr [(29,0x1ea00000000018c00000000018c18c18c18c00000000000000000000000006a000000000000)], .inr [(27,0x18c00000000000000000018c18c18c00000000000000000000000006a000000000000)], .inr [(26,0x18c00000000018c00000000018c18c18c18c00000000000000000000000000006a)], .inr [(26,0x1ea00000000018c00000000018c18c18c18c00000000000000000000000000006a)], .inr [(24,0x18c00000000000000000018c18c18c00000000000000000000000000006a)], .inr [(24,0x18c00000018c00000018c18c18c18c00000000000000000000000000006a)], .inr [(24,0x18c00000018c00000018c18c18c18c00000000000000000000000000006a)], .inl 93, .inr [(21,0x18c00000000000018c00000000018c18c18c18c000000000000000)], .inr [(20,0x18c00000000000018c00000000018c18c18c18c000000000000)], .inr [(18,0x18c00000000018c18c18c000000000000)], .inr [(18,0x18c00000000000018c00000000018c18c18c18c000000)], .inr [(18,0x18c00000000000018c00000000018c18c18c18c000000)], .inr [(16,0x18c00000018c00000000018c18c18c000000)], .inr [(16,0x18c00000000000018c00000000018c18c18c18c)], .inr [(16,0x18c00000000000018c18c00000018c18c18c18c)], .inr [(14,0x18c00000000018c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inl 75,
  .inr [.inr [(35,0x1ea0000000000001c200000000018c18c18c00000000000000000000000000000006a000000000000000000042000)], .inr [(38,0x1ea0000000000001c200018c00000018c18c18c18c00000000000000000000000000000006a000000000000000000000000042)], .inr [(36,0x1ea0000000000001c200000018c18c18c18c00000000000000000000000000000006a000000000000000000000000042)], .inl 53, .inr [(34,0x1ea0000000001c200000018c00000018c18c18c18c00000000000000000000000000000006a000000000000000)], .inr [(31,0x1ea00000000000000018c00000018c18c18c00000000000000000000000000000006a000000000000)], .inr [(31,0x1ea0000000001c200000018c00000018c18c18c18c00000000000000000000000000000006a000000)], .inr [(32,0x1ea0000000001c200000018c00000018c18c18c18c00000000000000000000000000000006a000000000)], .inr [(29,0x1ea00000000000000018c00000018c18c18c00000000000000000000000000000006a000000)], .inr [(30,0x1ea0000001c200000018c00018c18c18c18c00000000000000000000000000000006a000000000)], .inr [(30,0x1ea0000000001c200000018c00000018c18c18c18c00000000000000000000000000000000006a)], .inr [(28,0x1ea00000000000000000000018c18c18c18c00000000000000000000000000000000006a)], .inr [(28,0x1ea0000001c200018c00000018c18c18c18c00000000000000000000000000000000006a)], .inl 93, .inr [(25,0x1ea0000000000001c200000018c00000018c18c18c18c000000000000000000000)], .inr [(23,0x1c200000018c00018c18c18c18c000000000000000000000)], .inr [(21,0x1ea0000000000001c200000018c00000018c18c18c18c000000000)], .inr [(21,0x1ea0000000000001c200000018c00000018c18c18c18c000000000)], .inr [(19,0x1c200000018c00000018c18c18c000000000)], .inr [(19,0x1ea0000000000001c200000018c00018c18c18c18c000000000)], .inr [(18,0x1ea0000000000001c200000018c00018c18c18c18c18c)], .inr [(18,0x1ea0000000000001c200000018c00018c18c18c18c18c)], .inr [(16,0x1c200000018c00000018c18c18c)], .inr [(16,0x1ea0000000000001c200000018c00018c18c18c18c)], .inr [(16,0x1ea0000000000001c200000018c00018c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inr [(7,0x1ea0000001c2)], .inr [(8,0x1ea0000000001c2)], .inl 437, .inr [(4,0x1ea)], .inr [(4,0x1ea)], .inr [(4,0x1ea)], .inr [(5,0x1ea)], .inl 477, .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(38,0x1ea0000000000001c200018c00000018c18c18c18c00000000000000000000000000000006a000000000000000000000000042)], .inr [(36,0x1ea0000000000001c200000000018c18c18c00000000000000000000000000000006a000000000000000000000000042)], .inr [(36,0x1ea0000000000001c218c00000018c18c18c00000000000000000000000000000006a000000000000000000000000042)], .inl 53, .inr [(34,0x1ea0000000001c200000018c00018c18c18c18c18c00000000000000000000000000000006a000000000000000)], .inr [(32,0x1ea00000000000000018c00000018c18c18c00000000000000000000000000000006a000000000000000)], .inr [(31,0x1ea0000000001c200000018c00000018c18c18c18c00000000000000000000000000000006a000000)], .inr [(32,0x1ea0000000001c200000018c00000018c18c18c18c00000000000000000000000000000006a000000000)], .inr [(29,0x1ea00000000000000018c00000018c18c18c00000000000000000000000000000006a000000)], .inr [(29,0x1ea0000001c200000018c00018c18c18c18c00000000000000000000000000000006a000000)], .inr [(30,0x1ea0000000001c200000018c00000018c18c18c18c00000000000000000000000000000000006a)], .inr [(28,0x1ea00000000000000000000018c18c18c18c00000000000000000000000000000000006a)], .inr [(28,0x1ea0000001c200018c00000018c18c18c18c00000000000000000000000000000000006a)], .inl 93, .inr [(24,0x1ea0000000000001c200000018c00018c18c18c18c18c000000000000000000)], .inr [(23,0x1c200000018c00000018c18c18c000000000000000000000)], .inr [(21,0x1ea0000000000001c200000018c00000018c18c18c18c000000000)], .inr [(21,0x1ea0000000000001c200000018c00000018c18c18c18c000000000)], .inr [(19,0x1c200000018c00000018c18c18c000000000)], .inr [(19,0x1ea0000000000001c200000018c00000018c18c18c000000000)], .inr [(18,0x1ea0000000000001c200000018c00000018c18c18c18c)], .inr [(18,0x1ea0000000000001c200000018c00000018c18c18c18c)], .inr [(16,0x1c200000018c00000018c18c18c)], .inr [(16,0x1ea0000000000001c200000018c00018c18c18c18c)], .inr [(16,0x1ea0000000000001c200000018c00018c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inr [(8,0x1ea0000000001c2)], .inl 437, .inr [(4,0x1ea)], .inr [(4,0x1ea)], .inr [(4,0x1ea)], .inr [(5,0x1ea)], .inl 477, .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(36,0x18c00000000000018c00000000018c18c18c00000000000000000000000000000006a000000000000000000000000042)], .inr [(36,0x1ea0000000000001c200000000018c18c18c00000000000000000000000000000006a000000000000000000000000042)], .inr [(34,0x18c00000000000018c00000018c18c00000000000000000000000000000006a000000000000000000000000042)], .inl 53, .inr [(30,0x1ea00000000018c00018c00018c18c18c18c00000000000000000000000000000006a000000000)], .inr [(32,0x1ea00000000018c00000000000018c18c18c00000000000000000000000000000006a000000000000000)], .inr [(29,0x18c00000000018c00000000000018c18c18c00000000000000000000000000000006a000000)], .inr [(29,0x1ea00000000018c00000000000018c18c18c00000000000000000000000000000006a000000)], .inr [(28,0x18c00000000000000000000018c18c00000000000000000000000000000006a000000000)], .inr [(27,0x18c00000018c00000000018c18c18c00000000000000000000000000000006a000000)], .inr [(28,0x18c00000000018c00000000000018c18c18c00000000000000000000000000000000006a)], .inr [(28,0x1ea00000000018c00000000000018c18c18c00000000000000000000000000000000006a)], .inr [(26,0x18c00000018c00000000018c18c18c00000000000000000000000000000000006a)], .inl 93, .inr [(21,0x18c00000000000018c00000000018c18c18c18c000000000000000)], .inr [(23,0x18c00000000000018c00000000000018c18c18c000000000000000000000)], .inr [(19,0x18c00000000000018c00000000000018c18c18c000000000)], .inr [(19,0x18c00000000000018c00000000000018c18c18c000000000)], .inr [(17,0x18c00000000000018c18c000000000)], .inr [(17,0x18c00000000000018c00000000000018c18c000000000)], .inr [(16,0x18c00000000000018c00000000000018c18c18c)], .inr [(16,0x18c00000000000018c00000000000018c18c18c)], .inr [(14,0x18c00000000000018c18c)], .inr [(14,0x18c00000000000018c00000000018c18c18c)], .inr [(14,0x18c00000000000018c00000000018c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383]])
private def part2 : List Nat × StartCommands :=
  ([4418, 4420, 4424, 4432, 4620, 4628],[.inr [.inl 53, .inr [(34,0x1ea00000000018c00000018c00018c18c18c18c18c00000000000000000000000000000006a000000000000000)], .inr [(34,0x1ea00000000018c00000018c00000018c18c18c18c00000000000000000000000000000006a000000000000000)], .inr [(32,0x18c00000000000000018c00000018c18c18c00000000000000000000000000000006a000000000000000)], .inr [(33,0x18c00000000018c00000018c00000018c18c18c18c00000000000000000000000000000006a000000000000)], .inr [(32,0x1ea00000000018c00000018c00000018c18c18c18c00000000000000000000000000000006a000000000)], .inr [(30,0x18c00000000000000018c00000018c18c18c00000000000000000000000000000006a000000000)], .inr [(30,0x18c00000018c00000018c00018c18c18c18c00000000000000000000000000000006a000000000)], .inr [(30,0x1ea00000000018c00000018c00000018c18c18c18c00000000000000000000000000000000006a)], .inr [(28,0x18c00000000000000000018c18c18c18c18c00000000000000000000000000000000006a)], .inr [(28,0x18c00000018c00018c00000018c18c18c18c00000000000000000000000000000000006a)], .inr [(28,0x18c00000018c00018c00000018c18c18c18c00000000000000000000000000000000006a)], .inl 93, .inr [(23,0x18c00000000000018c00000018c00018c18c18c18c18c000000000000000)], .inr [(24,0x18c00000000000018c00000018c00000018c18c18c18c000000000000000000)], .inr [(22,0x18c00000018c00000018c18c18c000000000000000000)], .inr [(21,0x18c00000000000018c00000018c00000018c18c18c18c000000000)], .inr [(19,0x18c00000018c00000018c18c18c000000000)], .inr [(19,0x18c00000000000018c00000018c00000018c18c18c000000000)], .inr [(18,0x18c00000000000018c00000018c00000018c18c18c18c)], .inr [(18,0x18c00000000000018c00000018c00000018c18c18c18c)], .inr [(16,0x18c00000018c00000018c18c18c)], .inr [(16,0x18c00000000000018c00000018c00018c18c18c18c)], .inr [(16,0x18c00000000000018c00000018c00018c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inr [.inl 53, .inr [(35,0x1ea0000000001c200000018c00018c18c18c18c18c00000000000000000000000000000006a000000000000000000)], .inr [(35,0x1ea0000000001c200018c18c00000018c18c18c18c00000000000000000000000000000006a000000000000000000)], .inr [(32,0x1ea00000000000000018c00000018c18c18c00000000000000000000000000000006a000000000000000)], .inr [(32,0x1ea0000000001c200000018c00000018c18c18c18c00000000000000000000000000000006a000000000)], .inr [(33,0x1ea0000000001c200000018c00000018c18c18c18c00000000000000000000000000000006a000000000000)], .inr [(30,0x1ea00000000000000018c00000018c18c18c00000000000000000000000000000006a000000000)], .inr [(30,0x1ea0000001c200000018c00018c18c18c18c00000000000000000000000000000006a000000000)], .inr [(30,0x1ea0000000001c200000018c00000018c18c18c18c00000000000000000000000000000000006a)], .inr [(28,0x1ea00000000000000000000018c18c18c18c00000000000000000000000000000000006a)], .inr [(28,0x1ea0000001c200018c00000018c18c18c18c00000000000000000000000000000000006a)], .inr [(28,0x1ea0000001c200018c00000018c18c18c18c00000000000000000000000000000000006a)], .inl 93, .inr [(24,0x1ea0000000000001c200000018c00018c18c18c18c18c000000000000000000)], .inr [(25,0x1ea0000000000001c200000018c00000018c18c18c18c000000000000000000000)], .inr [(22,0x1c200000018c00018c18c18c18c000000000000000000)], .inr [(21,0x1ea0000000000001c200000018c00000018c18c18c18c000000000)], .inr [(19,0x1c200000018c00000018c18c18c000000000)], .inr [(19,0x1ea0000000000001c200000018c00000018c18c18c000000000)], .inr [(18,0x1ea0000000000001c200000018c00000018c18c18c18c)], .inr [(18,0x1ea0000000000001c200000018c00000018c18c18c18c)], .inr [(16,0x1c200000018c00000018c18c18c)], .inr [(16,0x1ea0000000000001c200000018c00018c18c18c18c)], .inr [(16,0x1ea0000000000001c200000018c00018c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 437, .inr [(4,0x1ea)], .inr [(4,0x1ea)], .inr [(4,0x1ea)], .inr [(5,0x1ea)], .inl 477, .inr [], .inr [], .inr [], .inr []],
  .inr [.inl 53, .inr [(32,0x1ea00000000018c00000000018c18c18c18c00000000000000000000000000000006a000000000000000)], .inr [(32,0x1ea00000000018c00000000000018c18c18c00000000000000000000000000000006a000000000000000)], .inr [(31,0x18c00000000000000000000018c18c00000000000000000000000000000006a000000000000000000)], .inr [(30,0x18c00000000018c00000000000018c18c18c00000000000000000000000000000006a000000000)], .inr [(30,0x1ea00000000018c00000000000018c18c18c00000000000000000000000000000006a000000000)], .inr [(29,0x18c00000000000000000000018c18c00000000000000000000000000000006a000000000000)], .inr [(28,0x18c00000018c00000000018c18c18c00000000000000000000000000000006a000000000)], .inr [(28,0x18c00000000018c00000000018c18c18c18c00000000000000000000000000000000006a)], .inr [(28,0x1ea00000000018c00000000000018c18c18c00000000000000000000000000000000006a)], .inr [(26,0x18c00000018c00000000018c18c18c00000000000000000000000000000000006a)], .inr [(26,0x18c00000018c00000018c18c18c18c00000000000000000000000000000000006a)], .inl 93, .inr [(21,0x18c00000000000018c00000000018c18c18c18c000000000000000)], .inr [(22,0x18c00000000000018c00000000018c18c18c18c000000000000000000)], .inr [(21,0x18c00000000000018c18c000000000000000000000)], .inr [(19,0x18c00000000000018c00000000000018c18c18c000000000)], .inr [(19,0x18c00000000000018c00000000000018c18c18c000000000)], .inr [(17,0x18c00000000000018c00000018c00018c18c000000000)], .inr [(16,0x18c00000000000018c00000000000018c18c18c)], .inr [(16,0x18c00000000000018c00000000000018c18c18c)], .inr [(14,0x18c00000000000018c18c)], .inr [(14,0x18c00000000000018c00000000018c18c18c)], .inr [(14,0x18c00000000000018c00000000018c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inr [.inl 53, .inr [(33,0x1ea00000000018c00018c00018c18c18c18c00000000000000000000000000000006a000000000000000000)], .inr [(32,0x1ea00000000018c00018c00018c18c18c18c00000000000000000000000000000006a000000000000000)], .inr [(30,0x18c00000000000018c00000018c18c00000000000000000000000000000006a000000000000000)], .inr [(30,0x18c00000000018c00018c00000018c18c18c00000000000000000000000000000006a000000000)], .inr [(30,0x1ea00000000018c00018c00000018c18c18c00000000000000000000000000000006a000000000)], .inr [(28,0x18c00000000000018c00000018c18c00000000000000000000000000000006a000000000)], .inr [(29,0x18c00000018c00018c00018c18c18c00000000000000000000000000000006a000000000000)], .inr [(28,0x18c00000000018c00018c00000018c18c18c00000000000000000000000000000000006a)], .inr [(28,0x1ea00000000018c00018c00000018c18c18c00000000000000000000000000000000006a)], .inr [(26,0x18c00000000000000018c18c18c18c00000000000000000000000000000000006a)], .inr [(26,0x18c00000018c18c00000018c18c18c00000000000000000000000000000000006a)], .inl 93, .inr [(22,0x18c00000000000018c00018c00018c18c18c18c000000000000000000)], .inr [(22,0x18c00000000000018c00018c00000018c18c18c000000000000000000)], .inr [(20,0x18c00018c00018c18c18c000000000000000000)], .inr [(19,0x18c00000000000018c00018c00000018c18c18c000000000)], .inr [(19,0x18c00000000000018c00018c00000018c18c18c000000000)], .inr [(17,0x18c00018c00000018c18c000000000)], .inr [(16,0x18c00000000000018c00018c00000018c18c18c)], .inr [(16,0x18c00000000000018c00018c00000018c18c18c)], .inr [(14,0x18c00018c00000018c18c)], .inr [(14,0x18c00000000000018c00018c00018c18c18c)], .inr [(14,0x18c00000000000018c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inl 53,
  .inr [.inr [(29,0x1ea00000000000000018c00018c18c18c18c00000000000000000000000000000006a000000)], .inr [(31,0x1ea00000018c00000000018c00018c18c18c18c18c00000000000000000000000000000006a000000)], .inr [(29,0x1ea00000000018c00018c18c18c18c18c18c00000000000000000000000000000006a000000)], .inr [(30,0x1ea00000018c00000000018c00018c18c18c18c18c00000000000000000000000000000000006a)], .inr [(28,0x1ea00000000000000000018c18c18c18c18c00000000000000000000000000000000006a)], .inr [(28,0x1ea00018c00000018c00018c18c18c18c18c00000000000000000000000000000000006a)], .inl 93, .inr [(25,0x1ea00000000018c00000000018c18c18c18c18c18c18c000000000000000000000)], .inr [(23,0x18c00000000018c00018c18c18c18c000000000000000000000)], .inr [(21,0x1ea00000000018c00000000018c00018c18c18c18c18c000000000)], .inr [(21,0x1ea00000000018c00000000018c00018c18c18c18c18c000000000)], .inr [(19,0x18c00000000018c00018c18c18c18c000000000)], .inr [(19,0x1ea00000000018c00000000018c00018c18c18c18c000000000)], .inr [(18,0x1ea00000000018c00000000018c00018c18c18c18c18c)], .inr [(18,0x1ea00000000018c18c00000018c18c18c18c18c18c18c)], .inr [(16,0x18c00000000018c00018c18c18c18c)], .inr [(16,0x1ea00000000018c00000000018c00018c18c18c18c)], .inr [(16,0x1ea00000000018c00018c00018c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inr [(4,0x1ea)], .inr [(4,0x1ea)], .inr [(5,0x1ea)], .inl 477, .inr [], .inr [], .inr [], .inr []]])
private def part3 : List Nat × StartCommands :=
  ([4644, 4648, 4738, 4740, 4744, 4752],[.inr [.inr [(31,0x1ea00000018c00000000018c00000018c18c18c18c00000000000000000000000000000006a000000)], .inr [(29,0x1ea00000000000000018c00000018c18c18c00000000000000000000000000000006a000000)], .inr [(29,0x1ea00018c00000000018c00018c18c18c18c00000000000000000000000000000006a000000)], .inr [(30,0x1ea00000018c00000000018c00000018c18c18c18c00000000000000000000000000000000006a)], .inr [(28,0x1ea00000000000000000000018c18c18c18c00000000000000000000000000000000006a)], .inr [(28,0x1ea00018c00000018c00000018c18c18c18c00000000000000000000000000000000006a)], .inl 93, .inr [(24,0x1ea00000000018c00000000018c00018c18c18c18c18c000000000000000000)], .inr [(23,0x18c00000000018c00000018c18c18c000000000000000000000)], .inr [(21,0x1ea00000000018c00000000018c00000018c18c18c18c000000000)], .inr [(21,0x1ea00000000018c00000000018c00000018c18c18c18c000000000)], .inr [(19,0x18c00000000018c00000018c18c18c000000000)], .inr [(19,0x1ea00000000018c00000000018c00000018c18c18c000000000)], .inr [(18,0x1ea00000000018c00000000018c00000018c18c18c18c)], .inr [(18,0x1ea00000000018c18c00000018c00000018c18c18c18c)], .inr [(16,0x18c00000000018c00000018c18c18c)], .inr [(16,0x1ea00000000018c00000000018c00018c18c18c18c)], .inr [(16,0x1ea00000000018c00000000018c00018c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inr [(4,0x1ea)], .inr [(5,0x1ea)], .inl 477, .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(29,0x18c00000000000000018c00000018c18c18c00000000000000000000000000000006a000000)], .inr [(29,0x1ea00000000000000018c00000018c18c18c00000000000000000000000000000006a000000)], .inr [(27,0x18c00000000000018c00018c18c18c00000000000000000000000000000006a000000)], .inr [(28,0x18c00000000000000018c00000018c18c18c00000000000000000000000000000000006a)], .inr [(28,0x1ea00000000000000018c00000018c18c18c00000000000000000000000000000000006a)], .inr [(26,0x18c00000000018c00000018c18c18c00000000000000000000000000000000006a)], .inl 93, .inr [(21,0x18c00000000000000000018c00018c18c18c18c000000000000000)], .inr [(23,0x18c00000000000000000018c00000018c18c18c000000000000000000000)], .inr [(19,0x18c00000000000000000018c00000018c18c18c000000000)], .inr [(19,0x18c00000000000000000018c00000018c18c18c000000000)], .inr [(17,0x18c00000018c18c000000000)], .inr [(17,0x18c00000000000000000018c00000018c18c000000000)], .inr [(16,0x18c00000000000000000018c00000018c18c18c)], .inr [(16,0x18c00000000000000000018c00000018c18c18c)], .inr [(14,0x18c00000018c18c)], .inr [(14,0x18c00000000000000000018c00018c18c18c)], .inr [(14,0x18c18c00000000000000018c00018c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inr [.inr [(30,0x1ea00000018c00000000018c00000018c18c18c18c00000000000000000000000000000000006a)], .inr [(28,0x18c00000000000000000000018c18c18c18c00000000000000000000000000000000006a)], .inr [(28,0x18c00018c00000018c00000018c18c18c18c00000000000000000000000000000000006a)], .inr [(28,0x18c00018c00000018c00000018c18c18c18c00000000000000000000000000000000006a)], .inl 93, .inr [(23,0x18c00000000018c00000000018c00018c18c18c18c18c000000000000000)], .inr [(24,0x18c00000000018c00000000018c00000018c18c18c18c000000000000000000)], .inr [(22,0x18c00000000018c00000018c18c18c000000000000000000)], .inr [(21,0x18c00000000018c00000000018c00000018c18c18c18c000000000)], .inr [(20,0x18c00000000018c00000000018c00000018c18c18c18c000000)], .inr [(18,0x18c00000000018c00000018c18c18c000000)], .inr [(18,0x18c00000000018c00000000018c00000018c18c18c000000)], .inr [(18,0x18c00000000018c00000000018c00000018c18c18c18c)], .inr [(16,0x18c00000000018c00000018c18c18c)], .inr [(16,0x18c00000000018c00000000018c00018c18c18c18c)], .inr [(16,0x18c00000000018c00000000018c00018c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inr [.inr [(30,0x1ea00000018c00000000018c00000018c18c18c18c00000000000000000000000000000000006a)], .inr [(28,0x1ea00000000000000000000018c18c18c18c00000000000000000000000000000000006a)], .inr [(28,0x1ea00018c00000018c00000018c18c18c18c00000000000000000000000000000000006a)], .inr [(28,0x1ea00018c00000018c00000018c18c18c18c00000000000000000000000000000000006a)], .inl 93, .inr [(24,0x1ea00000000018c00000000018c00018c18c18c18c18c000000000000000000)], .inr [(25,0x1ea00000000018c00000000018c00000018c18c18c18c000000000000000000000)], .inr [(22,0x18c00000000018c00000018c18c18c000000000000000000)], .inr [(20,0x1ea00000000018c00000000018c00000018c18c18c18c000000)], .inr [(21,0x1ea00000000018c00000000018c00000018c18c18c18c000000000)], .inr [(18,0x18c00000000018c00000018c18c18c000000)], .inr [(18,0x1ea00000000018c00000000018c00000018c18c18c000000)], .inr [(18,0x1ea00000000018c00000000018c00000018c18c18c18c)], .inr [(16,0x18c00000000018c00000018c18c18c)], .inr [(16,0x1ea00000000018c00000000018c00018c18c18c18c)], .inr [(16,0x1ea00000000018c00000000018c00018c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inr [(5,0x1ea)], .inl 477, .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(28,0x18c00000000000000018c00000018c18c18c00000000000000000000000000000000006a)], .inr [(28,0x1ea00000000000000018c00000018c18c18c00000000000000000000000000000000006a)], .inr [(26,0x18c00000000018c00000018c18c18c00000000000000000000000000000000006a)], .inr [(26,0x18c00000000018c00000018c18c18c00000000000000000000000000000000006a)], .inl 93, .inr [(21,0x18c00000000000000000018c00018c18c18c18c000000000000000)], .inr [(22,0x18c00000000000000000018c00000018c18c18c000000000000000000)], .inr [(21,0x18c00000018c18c000000000000000000000)], .inr [(18,0x18c00000000000000000018c00000018c18c18c000000)], .inr [(18,0x18c00000000000000000018c00000018c18c18c000000)], .inr [(17,0x18c00000018c18c000000000)], .inr [(16,0x18c00000000000000000018c00000018c18c000000)], .inr [(16,0x18c00000000000000000018c00000018c18c18c)], .inr [(16,0x18c00000000000000000018c00000018c18c18c)], .inr [(14,0x18c00000000000000000018c00018c18c18c)], .inr [(14,0x18c00000000000000000018c00018c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inr [.inr [(28,0x18c00018c00000000018c00018c18c18c18c00000000000000000000000000000000006a)], .inr [(28,0x1ea00018c00000000018c00018c18c18c18c00000000000000000000000000000000006a)], .inr [(26,0x18c00000000000000018c18c18c18c00000000000000000000000000000000006a)], .inr [(26,0x18c18c00000018c00018c18c18c18c00000000000000000000000000000000006a)], .inl 93, .inr [(22,0x18c00000018c00000000018c00018c18c18c18c000000000000000000)], .inr [(22,0x18c00000018c00000000018c00018c18c18c18c000000000000000000)], .inr [(20,0x18c00000000018c00018c18c18c000000000000000000)], .inr [(18,0x18c00000018c00000000018c00018c18c18c18c000000)], .inr [(18,0x18c00000018c00000000018c00018c18c18c18c000000)], .inr [(16,0x18c00000000018c00018c18c18c000000)], .inr [(17,0x18c00000018c00000000018c00018c18c18c000000000)], .inr [(16,0x18c00000018c00000000018c00018c18c18c18c)], .inr [(16,0x18c00000018c00000000018c00018c18c18c18c)], .inr [(14,0x18c00000000018c00018c18c18c)], .inr [(14,0x18c00000018c00000000018c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383]])
private def part4 : List Nat × StartCommands :=
  ([4866, 4868, 4872, 4880, 4896, 5132],[.inr [.inl 93, .inr [(24,0x18c00000000018c00000000018c00018c18c18c18c18c000000000000000000)], .inr [(25,0x18c00000000018c00000000018c00000018c18c18c18c000000000000000000000)], .inr [(23,0x18c00000000018c00018c18c18c18c000000000000000000000)], .inr [(21,0x18c00000000018c00000000018c00000018c18c18c18c000000000)], .inr [(21,0x18c00000000018c00000000018c00000018c18c18c18c000000000)], .inr [(19,0x18c00000000018c00000018c18c18c000000000)], .inr [(19,0x18c00000000018c00000000018c00000018c18c18c000000000)], .inr [(18,0x18c00000000018c00000000018c00000018c18c18c18c)], .inr [(18,0x18c00000000018c00000000018c00000018c18c18c18c)], .inr [(16,0x18c00000000018c00000018c18c18c)], .inr [(16,0x18c00000000018c00000000018c00018c18c18c18c)], .inr [(16,0x18c00000000018c00018c00018c00018c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inr [.inl 93, .inr [(24,0x1ea00000000018c00000018c18c00018c18c18c18c18c000000000000000000)], .inr [(25,0x1ea00000000018c00000000018c00000018c18c18c18c000000000000000000000)], .inr [(23,0x18c00000000018c00000018c18c18c000000000000000000000)], .inr [(21,0x1ea00000000018c00000000018c00000018c18c18c18c000000000)], .inr [(21,0x1ea00000000018c00000000018c00000018c18c18c18c000000000)], .inr [(19,0x18c00000000018c00000018c18c18c000000000)], .inr [(19,0x1ea00000000018c00000000018c00000018c18c18c000000000)], .inr [(18,0x1ea00000000018c00000000018c00000018c18c18c18c)], .inr [(18,0x1ea00000000018c00000000018c00000018c18c18c18c)], .inr [(16,0x18c00000000018c00000018c18c18c)], .inr [(16,0x1ea00000000018c00000000018c00018c18c18c18c)], .inr [(16,0x1ea00000000018c00000000018c00018c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 477, .inr [], .inr [], .inr [], .inr []],
  .inr [.inl 93, .inr [(22,0x18c00000000000000000000018c18c18c18c18c000000000000000000)], .inr [(23,0x18c00000000000000000000000018c18c18c18c000000000000000000000)], .inr [(21,0x18c18c18c18c000000000000000000000)], .inr [(19,0x18c00000000000000000000000018c18c18c18c000000000)], .inr [(19,0x18c00000000000000000000000018c18c18c18c000000000)], .inr [(17,0x18c18c18c000000000)], .inr [(17,0x18c00000000000000000000018c18c18c18c000000000)], .inr [(16,0x18c00000000000000000000018c18c18c18c18c)], .inr [(16,0x18c00000000018c00000000018c18c18c18c18c)], .inr [(14,0x18c18c18c)], .inr [(14,0x18c00000000000000000000018c18c18c18c)], .inr [(14,0x18c00000000000018c00000018c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inr [.inl 93, .inr [(22,0x18c00000018c00000018c00018c18c18c18c18c000000000000000000)], .inr [(23,0x18c00000018c00000018c00000018c18c18c18c000000000000000000000)], .inr [(21,0x18c00000018c00000018c18c18c000000000000000000000)], .inr [(19,0x18c00000018c00000018c00000018c18c18c18c000000000)], .inr [(19,0x18c00000018c00000018c00000018c18c18c18c000000000)], .inr [(17,0x18c00000018c00000018c18c18c000000000)], .inr [(17,0x18c00000018c00000018c00000018c18c18c000000000)], .inr [(16,0x18c00000018c00000018c00000018c18c18c18c)], .inr [(16,0x18c00000018c00000018c00000018c18c18c18c)], .inr [(14,0x18c00000018c00000018c18c18c)], .inr [(14,0x18c00000018c00000018c00018c18c18c18c)], .inr [(14,0x18c00000018c00000018c00018c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inr [.inl 93, .inr [(22,0x18c00000018c00000018c00018c18c18c18c18c000000000000000000)], .inr [(23,0x18c00000018c00000018c00000018c18c18c005000000000000000000000)], .inr [(21,0x18c00000018c00018c18c18c18c000000000000000000000)], .inr [(19,0x18c00000018c00000018c00000018c18c18c18c000000000)], .inr [(19,0x18c00000018c00000018c00000018c18c18c18c000000000)], .inr [(17,0x18c00000018c00000018c18c18c000000000)], .inr [(17,0x18c00000018c00000018c00000018c18c18c000000000)], .inr [(16,0x18c00000018c00000018c00000018c18c18c18c)], .inr [(16,0x18c00000018c00000018c00000018c18c18c18c)], .inr [(14,0x18c00000018c00000018c18c18c)], .inr [(14,0x18c00000018c00000018c00018c18c18c18c)], .inr [(14,0x18c00000018c00000018c00018c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inl 93])
private def part5 : List Nat × StartCommands :=
  ([5140, 5156, 5160, 5186, 5188, 5192],[.inr [.inr [(19,0x18c00000000018c00018c18c18c18c000000000)], .inr [(19,0x18c00000000000018c00000000018c00018c18c18c18c18c000)], .inr [(17,0x18c00000000018c00018c18c18c18c000)], .inr [(18,0x18c00000000000018c00000000018c00018c18c18c18c18c)], .inr [(16,0x18c00000000018c00018c18c18c18c)], .inr [(16,0x18c00000000000018c00000000018c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inr [], .inr [], .inr []],
  .inr [.inr [(20,0x18c00000000000018c00000000018c00000018c18c18c18c000000)], .inr [(18,0x18c00000000018c00000018c18c18c000000)], .inr [(18,0x18c00000000000018c00000000018c00000018c18c18c000000)], .inr [(18,0x18c00000000000018c00000000018c00000018c18c18c18c)], .inr [(16,0x18c00000000018c00000018c18c18c)], .inr [(16,0x18c00000000000018c00000000018c00018c18c18c18c)], .inr [(16,0x18c00000000000018c00000000018c00018c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inr [], .inr []],
  .inr [.inr [(18,0x18c00000000018c00000018c18c18c000000)], .inr [(18,0x18c00000000018c00000018c18c18c000000)], .inr [(16,0x18c00000000018c18c00018c18c000000)], .inr [(16,0x18c00000000018c00000018c18c18c)], .inr [(16,0x18c18c00000018c00000018c18c18c)], .inr [(14,0x18c00000000018c00018c18c18c)], .inr [(14,0x18c00000000018c00018c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inr [.inr [(18,0x18c00000000000018c00000000018c00000018c18c18c18c)], .inr [(16,0x18c00000000018c00000018c18c18c)], .inr [(16,0x18c00000000000018c00000000018c00018c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inr [.inr [(18,0x18c00000000000018c00000000018c00000018c18c18c18c)], .inr [(16,0x18c00000000018c00000018c18c18c)], .inr [(16,0x18c00000000000018c00000000018c00018c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inr []],
  .inr [.inr [(16,0x18c00000000018c00000018c18c18c)], .inr [(16,0x18c00000000018c00000018c18c18c)], .inr [(14,0x18c00000000018c00018c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383]])
private def part6 : List Nat × StartCommands :=
  ([5200, 5250, 5252, 5256, 5264, 5312],[.inr [.inr [(16,0x18c00000000000018c00000000018c00000018c18c18c)], .inr [(16,0x18c00000000000018c00000000018c00000018c18c18c)], .inr [(14,0x18c00000000018c00000018c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inr [.inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inr [.inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inr [.inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inr [.inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inr [.inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383]])
private def part7 : List Nat × StartCommands :=
  ([6184, 6216, 6224, 6280, 6288, 6336],[.inl 383,
  .inl 383,
  .inl 383,
  .inl 383,
  .inl 383,
  .inl 383])
private def part8 : List Nat × StartCommands :=
  ([6408, 6416, 6432, 6464, 6664, 6672],[.inl 383,
  .inl 383,
  .inl 383,
  .inl 383,
  .inl 383,
  .inl 383])
private def part9 : List Nat × StartCommands :=
  ([6688, 6784, 6912, 7176, 7184, 7200],[.inl 383,
  .inl 383,
  .inl 383,
  .inl 383,
  .inl 383,
  .inl 383])
private def part10 : List Nat × StartCommands :=
  ([7232, 7296],[.inl 383,
  .inl 383])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check0 : checkPackedFirst [10, 160, 576, 1280, 4146] tables part0 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check1 : checkPackedFirst [10, 160, 576, 1280, 4146] tables part1 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check2 : checkPackedFirst [10, 160, 576, 1280, 4146] tables part2 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check3 : checkPackedFirst [10, 160, 576, 1280, 4146] tables part3 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check4 : checkPackedFirst [10, 160, 576, 1280, 4146] tables part4 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check5 : checkPackedFirst [10, 160, 576, 1280, 4146] tables part5 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check6 : checkPackedFirst [10, 160, 576, 1280, 4146] tables part6 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check7 : checkPackedFirst [10, 160, 576, 1280, 4146] tables part7 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check8 : checkPackedFirst [10, 160, 576, 1280, 4146] tables part8 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check9 : checkPackedFirst [10, 160, 576, 1280, 4146] tables part9 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check10 : checkPackedFirst [10, 160, 576, 1280, 4146] tables part10 = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec 0 3 [10, 160, 576, 1280, 4146] := by
  rw [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec]
  refine verified_parts [10, 160, 576, 1280, 4146] tables [part0, part1, part2, part3, part4, part5, part6, part7, part8, part9, part10] (by decide +kernel) (by decide +kernel) ?_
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

end E19InsideThirteenFourCheckedPart434

set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5_H3_R1_H4_R1.H1 := by
  unfold OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5_H3_R1_H4_R1.H1
  try rw [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.range_spec]
  intro xs hx
  change xs ∈ [[10, 20, 160, 576, 4738], [10, 20, 160, 576, 7424], [10, 20, 160, 2560, 4642], [10, 20, 160, 2560, 5192], [10, 20, 160, 2560, 7232], [10, 36, 80, 2176, 4392], [10, 36, 144, 320, 6192], [10, 36, 144, 576, 4420], [10, 36, 144, 768, 4178], [10, 36, 640, 1280, 4242], [10, 36, 640, 1280, 4304], [10, 36, 640, 1280, 6184], [10, 48, 192, 768, 5154], [10, 48, 640, 1280, 4260], [10, 160, 576, 1280, 4146]] at hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simpa only [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec] using E19InsideThirteenFourCheckedPart20.tail
  · simpa only [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec] using E19InsideThirteenFourCheckedPart36.tail
  · simpa only [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec] using E19InsideThirteenFourCheckedPart74.tail
  · simpa only [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec] using E19InsideThirteenFourCheckedPart84.tail
  · simpa only [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec] using E19InsideThirteenFourCheckedPart93.tail
  · simpa only [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec] using E19InsideThirteenFourCheckedPart128.tail
  · simpa only [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec] using E19InsideThirteenFourCheckedPart168.tail
  · simpa only [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec] using E19InsideThirteenFourCheckedPart191.tail
  · simpa only [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec] using E19InsideThirteenFourCheckedPart219.tail
  · simpa only [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec] using E19InsideThirteenFourCheckedPart343.tail
  · simpa only [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec] using E19InsideThirteenFourCheckedPart347.tail
  · simpa only [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec] using E19InsideThirteenFourCheckedPart351.tail
  · simpa only [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec] using E19InsideThirteenFourCheckedPart395.tail
  · simpa only [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec] using E19InsideThirteenFourCheckedPart421.tail
  · simpa only [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec] using E19InsideThirteenFourCheckedPart434.tail
