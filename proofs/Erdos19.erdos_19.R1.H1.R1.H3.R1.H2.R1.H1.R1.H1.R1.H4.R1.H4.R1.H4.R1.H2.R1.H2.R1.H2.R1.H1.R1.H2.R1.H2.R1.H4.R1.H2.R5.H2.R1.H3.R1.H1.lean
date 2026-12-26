import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5_H2_R1_H3_R1

/-! Check the listed normalized inside-star prefixes. -/

open OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5

namespace E19InsideThirteenFourCheckedPart116

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.Palette := []

private def part0 : List Nat × StartCommands :=
  ([6664, 6688, 6720, 7176, 7200, 7232],[.inl 15,
  .inl 15,
  .inl 15,
  .inl 15,
  .inl 879,
  .inr []])
private def part1 : List Nat × StartCommands :=
  ([7296],[.inr []])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check0 : checkPackedFirst [10, 36, 80, 640, 6416] tables part0 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check1 : checkPackedFirst [10, 36, 80, 640, 6416] tables part1 = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec 0 3 [10, 36, 80, 640, 6416] := by
  rw [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec]
  refine verified_parts [10, 36, 80, 640, 6416] tables [part0, part1] (by decide +kernel) (by decide +kernel) ?_
  intro part hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl
  · exact check0
  · exact check1

end E19InsideThirteenFourCheckedPart116

open OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5

namespace E19InsideThirteenFourCheckedPart117

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.Palette := []

private def part0 : List Nat × StartCommands :=
  ([7176, 7184, 7200, 7232, 7296],[.inl 15,
  .inl 15,
  .inl 15,
  .inl 15,
  .inr []])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check0 : checkPackedFirst [10, 36, 80, 640, 6912] tables part0 = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec 0 3 [10, 36, 80, 640, 6912] := by
  rw [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec]
  refine verified_parts [10, 36, 80, 640, 6912] tables [part0] (by decide +kernel) (by decide +kernel) ?_
  intro part hm
  obtain rfl := List.mem_singleton.mp hm
  exact check0

end E19InsideThirteenFourCheckedPart117

open OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5

namespace E19InsideThirteenFourCheckedPart196

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.Palette := [(36670884978688, [(19,0x200d000803040040a800402880100a108402820080940004248200091002024220008a0001222040084800420c001054020014101004a02401220100484)]),
(22070153991172, [(23,0x400c400083080002c080012a01400a20908284082094020024800108c00402280400888004214010084810020c10008280801480052510080142001050408012812004880011210002482)]),
(82307514117510, [(22,0xb400300c800023040010c080082880020a1004028200809402002480100910001a3000808a08002220004850200a0a0008520200144100050800414100084880201210004482)]),
(45645991619336, [(19,0x20d002003100020c200403041000a801002880100a1004024400088c021022810008880012120008830040144020050840014104004a00101210100482)]),
(11086001117710, [(20,0x2803400800c800503101000c104002a00040a20000a842000a08000a4402009080202280008848000a0c0080828008148008250804014120004c00801280010482)]),
(10603637811601, [(23,0x88c400203040400c080402882400a100022820040940400248040091010024204408c0800228002084800820a02005400101480010510100142020050410013000404a00011220800482)]),
(44036871440404, [(24,0x13400040c400103040800c080802a00400a200042840004a082002500020920200244008090820023000208a0080222082085004020a0004520800144080050802013000024880041210010482)]),
(5833385065624, [(21,0x100c800103100200c200042a00010a200042840040a08021250008092001024400048c00102280020888800214020084800120c040054008014820005101001420002488)]),
(76674025445791, [(19,0x40c200022a00400a100012820080940000a4202008c0080222002085001020c0008540008144200050810014100884c000412804004880201210040482)]),
(74407264195492, [(10,0x83400006c200013020008a80200282040091010021404025401001280002482)]),
(23265871599141, [(10,0x103080004c080042a00020940008244000285020020a200054001014100084c0)]),
(48735607139366, [(9,0x800d004003200080c08000a4200408c010021410008300801441000482)]),
(23656205158443, [(6,0x4003200008c0800820c008082820015020004c0)]),
(39345690186416, [(3,0x1000c20000a420002482)]),
(66702371292211, [(3,0x400c800022420040540)]),
(90523384349750, [(4,0x200308000484810015000084c0)])]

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
  .inr [.inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(17,0x0)], .inr [(17,0x0)], .inl 879, .inl 879, .inr [(9,0x0)], .inr [(10,0x0)], .inl 879, .inr [(10,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inl 879, .inl 879, .inl 879, .inr [(5,0x0)], .inl 879, .inl 879, .inl 879, .inl 879, .inr []]])
private def part2 : List Nat × StartCommands :=
  ([5256, 5280, 5312, 5380, 5384, 5392],[.inr [.inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(7,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(9,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(9,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(7,0x0)], .inr [(10,0x0)], .inr [(7,0x0)], .inr [(10,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []]])
private def part3 : List Nat × StartCommands :=
  ([5408, 5440, 6184, 6192, 6216, 6224],[.inr [.inr [(9,0x0)], .inr [(10,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(6,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(7,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(9,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []]])
private def part4 : List Nat × StartCommands :=
  ([6280, 6304, 6336, 6408, 6416, 6432],[.inr [.inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []]])
private def part5 : List Nat × StartCommands :=
  ([6464, 6664, 6672, 6688, 6784, 7176],[.inr [.inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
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
private theorem check0 : checkPackedFirst [10, 36, 144, 576, 4866] tables part0 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check1 : checkPackedFirst [10, 36, 144, 576, 4866] tables part1 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check2 : checkPackedFirst [10, 36, 144, 576, 4866] tables part2 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check3 : checkPackedFirst [10, 36, 144, 576, 4866] tables part3 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check4 : checkPackedFirst [10, 36, 144, 576, 4866] tables part4 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check5 : checkPackedFirst [10, 36, 144, 576, 4866] tables part5 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check6 : checkPackedFirst [10, 36, 144, 576, 4866] tables part6 = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec 0 3 [10, 36, 144, 576, 4866] := by
  rw [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec]
  refine verified_parts [10, 36, 144, 576, 4866] tables [part0, part1, part2, part3, part4, part5, part6] (by decide +kernel) (by decide +kernel) ?_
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

end E19InsideThirteenFourCheckedPart196

open OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5

namespace E19InsideThirteenFourCheckedPart258

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.Palette := [(31035753732096, [(21,0x1000c804003080200c100102a00020a408402820020940004248200091002024210008c04102280004888008214042084850020c004052044014201005044001280020488)]),
(46282857627010, [(20,0x2003400002c100043020200a800012900040a201102840200a08200244008090800123000088a00102220040830400144001050806014100804a08001220a00484)]),
(5317608441219, [(19,0x8d000043200200c200202a02000a402002880010a10008250000c92000224200208a0020222010085000120c200051000114200105044001280400484)]),
(89358333025284, [(25,0x8c801083080008c10000b020004a800012901000a208082840020940400248080091020024200108c00402280400888100214010084810020c0002828080148000251008014200105041001220004484)]),
(24248121043846, [(15,0x2d000043021000a804002900020a100012500800920400a301000850200a0a080051000414101004a04001220080484)]),
(72034387602184, [(14,0x83400020c204002a00400a2010028200409202102280010850040212000883004014400104a01001220040484)]),
(70799670118921, [(12,0xb020004a800802840008a082002480200910010212008082810014800405101001280100484)]),
(35882592673163, [(6,0x13200002a0880020a010051010014201004a0)]),
(32575491423648, [(7,0x4c10000a82004094000420a00025104001280100484)]),
(18438732022947, [(3,0x200c2000228208008c0)]),
(48010673623091, [(4,0x23400010a108002280080848)])]

private def part0 : List Nat × StartCommands :=
  ([5252, 5256, 5280, 5380, 5384, 5392],[.inr [.inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(3,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr []],
  .inr [.inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr []],
  .inr [.inr [(9,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(9,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(3,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [(3,0x0)], .inr [(2,0x0)], .inr [], .inr [], .inr []],
  .inr [.inr [(7,0x0)], .inr [(10,0x0)], .inr [(7,0x0)], .inr [(10,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(2,0x0)], .inr [(3,0x0)], .inr [(2,0x0)], .inr [(3,0x0)], .inr [(2,0x0)], .inr [], .inr [], .inr []]])
private def part1 : List Nat × StartCommands :=
  ([5408, 6184, 6192, 6216, 6224, 6280],[.inr [.inr [(9,0x0)], .inr [(10,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(6,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(2,0x0)], .inr [], .inr [], .inr []],
  .inr [.inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(2,0x0)], .inr [(3,0x0)], .inr [(2,0x0)], .inr [], .inr [], .inr []],
  .inr [.inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(2,0x0)], .inr [(3,0x0)], .inr [(2,0x0)], .inr [], .inr [], .inr []],
  .inr [.inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr []]])
private def part2 : List Nat × StartCommands :=
  ([6304, 6336, 6408, 6416, 6432, 6464],[.inr [.inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr []],
  .inr [.inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(2,0x0)], .inr [(2,0x0)], .inr [(3,0x0)], .inr [(2,0x0)], .inr [], .inr [], .inr []],
  .inr [.inr [(2,0x0)], .inr [(2,0x0)], .inr [(3,0x0)], .inr [(2,0x0)], .inr [], .inr [], .inr []],
  .inr [.inr [(2,0x0)], .inr [(2,0x0)], .inr [(3,0x0)], .inr [(2,0x0)], .inr [], .inr [], .inr []],
  .inr [.inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []]])
private def part3 : List Nat × StartCommands :=
  ([6664, 6672, 6688, 6720, 6784, 7176],[.inr [.inr [], .inr [], .inr [], .inr []],
  .inr [.inr [], .inr [], .inr [], .inr []],
  .inr [.inr [], .inr [], .inr [], .inr []],
  .inr [.inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [], .inr [], .inr [], .inr []],
  .inr []])
private def part4 : List Nat × StartCommands :=
  ([7184, 7200, 7296, 7424],[.inr [],
  .inr [],
  .inr [],
  .inr []])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check0 : checkPackedFirst [10, 36, 144, 768, 5186] tables part0 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check1 : checkPackedFirst [10, 36, 144, 768, 5186] tables part1 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check2 : checkPackedFirst [10, 36, 144, 768, 5186] tables part2 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check3 : checkPackedFirst [10, 36, 144, 768, 5186] tables part3 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check4 : checkPackedFirst [10, 36, 144, 768, 5186] tables part4 = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec 0 3 [10, 36, 144, 768, 5186] := by
  rw [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec]
  refine verified_parts [10, 36, 144, 768, 5186] tables [part0, part1, part2, part3, part4] (by decide +kernel) (by decide +kernel) ?_
  intro part hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact check0
  · exact check1
  · exact check2
  · exact check3
  · exact check4

end E19InsideThirteenFourCheckedPart258

open OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5

namespace E19InsideThirteenFourCheckedPart269

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.Palette := [(66220117563392, [(12,0x803040020a400402882000a08008250001092040024400408a000122200208500082120400830)]),
(13564079867267, [(14,0x2003100200c200403040080a808002900010a101002820020940002248010091000822800908880402140004830)]),
(74307414432772, [(13,0x10c400083080004a404002882020a10004250100092020024400108c004022804008880402120002828)]),
(72034446322440, [(11,0x1000c800083081000a808022900400a20100282004092024024400108500402120008830)]),
(3179688233481, [(4,0x12a010009400802440080828)]),
(85352006659467, [(5,0x4c400023040010a800102502000828)]),
(52867484916238, [(11,0x800c80000b040004a800102880040a1080025010009200202280008848000a0c1000828)]),
(13352416881041, [(9,0x200c200203040040a400402880008a0840024804009100102300020828)]),
(83804213157016, [(7,0x4c800042a00040a088002500002910000a140008828)]),
(71743991079201, [(3,0x800c800802900010828)]),
(53622667877539, [(3,0x8a082002300040830)])]

private def part0 : List Nat × StartCommands :=
  ([6184, 6192, 6216, 6224, 6280, 6304],[.inr [.inr [(2,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [], .inr [], .inr []],
  .inr [.inr [(2,0x0)], .inr [(3,0x0)], .inr [(1,0x0)], .inr [(3,0x0)], .inr [(2,0x0)], .inr [(1,0x0)], .inr [(1,0x0)], .inr [], .inr []],
  .inr [.inr [(3,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [], .inr [], .inr []],
  .inr [.inr [(3,0x0)], .inr [(1,0x0)], .inr [(3,0x0)], .inr [(2,0x0)], .inr [(1,0x0)], .inr [(1,0x0)], .inr [], .inr []],
  .inr [.inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [], .inr [], .inr []],
  .inr [.inr [(3,0x0)], .inr [(3,0x0)], .inr [(2,0x0)], .inr [(1,0x0)], .inr [(1,0x0)], .inr [], .inr []]])
private def part1 : List Nat × StartCommands :=
  ([6336, 6416, 6432, 6464, 6664, 6672],[.inr [.inr [(3,0x0)], .inr [(3,0x0)], .inr [(2,0x0)], .inr [(1,0x0)], .inr [(1,0x0)], .inr [], .inr []],
  .inr [.inr [(3,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [], .inr [], .inr []],
  .inr [.inr [(3,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [], .inr [], .inr []],
  .inr [.inr [(3,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [], .inr [], .inr []],
  .inr [.inr [], .inr [], .inr [], .inr []],
  .inr [.inr [], .inr [], .inr []]])
private def part2 : List Nat × StartCommands :=
  ([6688, 6720, 6784, 7184, 7200, 7232],[.inr [.inr [], .inr [], .inr []],
  .inr [.inr [], .inr [], .inr []],
  .inr [.inr [], .inr [], .inr []],
  .inr [],
  .inr [],
  .inr []])
private def part3 : List Nat × StartCommands :=
  ([7296],[.inr []])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check0 : checkPackedFirst [10, 36, 144, 768, 5384] tables part0 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check1 : checkPackedFirst [10, 36, 144, 768, 5384] tables part1 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check2 : checkPackedFirst [10, 36, 144, 768, 5384] tables part2 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check3 : checkPackedFirst [10, 36, 144, 768, 5384] tables part3 = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec 0 3 [10, 36, 144, 768, 5384] := by
  rw [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec]
  refine verified_parts [10, 36, 144, 768, 5384] tables [part0, part1, part2, part3] (by decide +kernel) (by decide +kernel) ?_
  intro part hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact check0
  · exact check1
  · exact check2
  · exact check3

end E19InsideThirteenFourCheckedPart269

open OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5

namespace E19InsideThirteenFourCheckedPart313

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.Palette := [(38573294918660, [(28,0x1003100020c2040024800108c00402280004830000a0a020052000094400105040801280400450001111080044208010c020042800810880404140201032000320a800b000102a0080094100024200108c0010222400085204020c)]),
(35578270984710, [(22,0x100310080092000123004008a0003214080082800214808005100041410410450120111040844240010a001042240010302003040090a80200284020094004824400108c020020c)]),
(66535951805192, [(26,0x2003100020c2001024808408a00042140008830400144104050400412804404840101110a0044200210c020041408210320003200040c100082c08000a10080250000891000824202008c0222228400085080020c)]),
(56214965300619, [(25,0x4c402803080800920040228280083080020a080051003012800404846001140020442020108a0004140081030a003048000b000022848800940800244800090800223008008a0040222200085010020c)]),
(31416944470542, [(25,0x40c402003081000920020228000283002020a000852040014400404c00801280200450002111004044240810c000242840010500023200040a8100228400809400802440028908010230200085000420c)]),
(37592955697936, [(26,0x403100002c2001023020008a0c002140400830000948040050400113020004a030012120004500041108008428008108820041480010321003201000b010002a00400a100022440400908080228400085020020c)]),
(5655835486609, [(19,0x10092011023020008a000820a001051008014104004c0002111100043000410a000440c4000a80040284080091008023002008a0080222040085000820c)]),
(687467287962, [(24,0x10024800408c0002228008085003020c000451021013010004a0200121004043004010a0080422001105004040c0020c100402c00800940200244080090804023000808a0020222002085004020c)]),
(89327804361119, [(23,0x40c20800230002085010020c002052000814404005040021300080484002111004044210010c040042208010506003042000a800402840010940040244100090840023004008a0004222)]),
(67895704052001, [(10,0x202140010828002130000843004010502003200100c100082c00800908200222)]),
(89417469766694, [(8,0x12300010828100148104048408010c00403200180a80020214)]),
(71013417681831, [(5,0x10920010214008082802012102002a0)]),
(1676038932523, [(6,0x800214008082800413010004220800a80400214)]),
(38010496988332, [(3,0x20085000120a10004a0)]),
(19639916571229, [(3,0x205204000c100802c0)])]

private def part0 : List Nat × StartCommands :=
  ([4620, 4626, 4628, 4642, 4648, 4656],[.inr [.inl 463, .inr [(33,0x1dc1dc0000001dc1dc0001dc0000001dc0000000000000000001dc0000001dc0001dc0000000000000000001dc1dc000000)], .inr [(33,0x1dc1dc0000001dc1dc0001dc0000001dc0000000000000001dc0000001dc0001dc0000000000000000001dc1dc0001dc000)], .inr [(33,0x1dc1dc0000001dc1dc0001dc0000001dc0000000000000000001dc0000001dc0001dc0000000000000000001dc0001dc000)], .inr [(33,0x1dc1dc0000001dc1dc0001dc0000001dc0000000000000001dc0000001dc0001dc0000000000000000001dc0001dc0001dc)], .inl 463, .inr [(31,0x1dc1dc0000001dc1dc0001dc0001dc0000000000000000001dc0001dc0001dc0000000000000000000001dc1dc1dc)], .inr [(32,0x1dc1dc0000001dc1dc0001dc0001dc0000000000000000001dc0001dc0001dc0000000000000000000001dc0001dc1dc)], .inl 463, .inl 463, .inr [(29,0x1dc1dc0000001dc1dc1dc0000001dc0000000000000001dc0000001dc0001dc0000000000000000000001dc)], .inl 463, .inr [(22,0x1dc1dc0000001dc0001dc0000001dc0000000000001dc0000001dc1dc000000000)], .inr [(20,0x1dc1dc0001dc1dc0001dc0000001dc0000000000000000001dc000000000)], .inr [(20,0x1dc1dc0001dc0001dc0000000030000000000001dc0000001dc000000000)], .inr [(19,0x1dc1dc0001dc0001dc0000001dc0000000001dc0001dc0001dc000000)], .inr [(19,0x1dc1dc0001dc1dc0001dc0000001dc0000000000000000000001dc000)], .inr [(19,0x1dc1dc0001dc1dc0001dc0000001dc0000000000000001dc0001dc1dc)], .inr [(18,0x1dc1dc0001dc0001dc0000001dc0000000000001dc0001dc0001dc)], .inl 463, .inr [(16,0x1dc0000001dc1dc0001dc0000001dc0000000000000001dc)], .inl 463, .inr [(14,0x1dc0001dc1dc0001dc0001dc0000000000000001dc)], .inr [(15,0x1dc0001dc1dc0001dc0001dc0000000000000000001dc)], .inl 463, .inr [(13,0x1dc0000001dc1dc0001dc0000001dc000000000)], .inr [(11,0x1dc0000001dc0000000001dc000000000)], .inr [(11,0x1dc0001dc1dc1dc0000001dc000000000)], .inr [(7,0x1dc1dc0001dc1dc000000)], .inr [(6,0x1dc1dc0001dc0001dc)], .inr [(7,0x1dc1dc0001dc0000001dc)], .inl 463, .inr [(5,0x1dc0001dc1dc1dc)], .inr [(6,0x1dc0001dc1dc0001dc)], .inl 463, .inr [(4,0x1dc0001dc1dc)], .inl 463, .inl 463, .inr [], .inr [], .inl 463, .inl 463],
  .inl 463,
  .inr [.inr [(32,0x1dc1dc0000001dc1dc0001dc0000001dc0000000000000000001dc0000001dc0001dc0000000000000001dc0000001dc)], .inr [(33,0x1dc1dc0000001dc1dc0001dc0000001dc0000000000000001dc0000001dc0001dc0000000000000001dc0001dc0001dc000)], .inr [(33,0x1dc1dc0000001dc1dc0001dc0000001dc0000000000000000001dc0000001dc0001dc0000000000000001dc0000000001dc)], .inl 463, .inl 463, .inr [(30,0x1dc1dc0000001dc1dc0001dc0001dc0000000000000000001dc0001dc0001dc0000000000000000001dc0001dc)], .inr [(31,0x1dc1dc0000001dc1dc0001dc0001dc0000000000000000001dc0001dc0001dc0000000000000000001dc0000001dc)], .inl 463, .inr [(29,0x1dc1dc0000001dc1dc1dc0000001dc0000000000000001dc0000001dc0001dc0000000000000000001dc000)], .inr [(24,0x1dc1dc0000001dc0001dc0000001dc0000000000000001dc0000001dc0000000000001dc)], .inl 463, .inr [(20,0x1dc1dc0001dc1dc0001dc0000001dc0000000000000000001dc000000000)], .inr [(20,0x1dc1dc0001dc0001dc0000001dc0000000000001dc0000001dc000000000)], .inr [(19,0x1dc1dc0001dc0001dc0000001dc0000000001dc0001dc0001dc000000)], .inr [(19,0x1dc1dc0001dc1dc0001dc0000001dc0000000000000000000001dc000)], .inr [(19,0x1dc1dc0001dc1dc0001dc0000001dc0000000000000001dc0001dc1dc)], .inr [(18,0x1dc1dc0001dc0001dc0000001dc0000000000001dc0001dc0001dc)], .inl 463, .inr [(16,0x1dc0000001dc1dc0001dc0000001dc0000000000000001dc)], .inl 463, .inr [(14,0x1dc0001dc1dc0001dc0001dc0000000000000001dc)], .inr [(15,0x1dc0001dc1dc0001dc0001dc0000000000000000001dc)], .inl 463, .inr [(13,0x1dc0000001dc1dc0001dc0000001dc000000000)], .inr [(11,0x1dc0000001dc0000000001dc000000000)], .inr [(11,0x1dc0001dc1dc1dc0000001dc000000000)], .inr [(7,0x1dc1dc0001dc1dc000000)], .inr [(6,0x1dc1dc0001dc0001dc)], .inr [(7,0x1dc1dc0001dc0000001dc)], .inl 463, .inr [(5,0x1dc0001dc1dc1dc)], .inr [(6,0x1dc0001dc1dc0001dc)], .inl 463, .inr [(4,0x1dc0001dc1dc)], .inl 463, .inl 463, .inr [], .inr [], .inl 463, .inl 463],
  .inr [.inr [(32,0x1dc1dc0000001dc1dc0001dc0000001dc0000000000000000001dc0000001dc0001dc0000000000000001dc0001dc1dc)], .inr [(32,0x1dc1dc0000001dc1dc0001dc0000001dc0000000000000001dc0000001dc0001dc0000000000000001dc0000001dc000)], .inr [(31,0x1dc1dc0000001dc1dc0001dc0000001dc0000000000000000001dc0000001dc1dc0000000000000000001dc0001dc)], .inl 463, .inr [(31,0x1dc1dc0000001dc1dc0001dc0001dc0000000000000000001dc0001dc0001dc0000000000000000001dc0001dc000)], .inr [(30,0x1dc1dc0000001dc1dc0001dc0000001dc0000000000000001dc0000001dc0001dc0000000000000000001dc000)], .inl 463, .inr [(23,0x1dc1dc0000001dc0001dc0000001dc0000000000000001dc0000001dc0000000001dc)], .inl 463, .inr [(21,0x1dc1dc0000001dc0001dc0000001dc0000000000001dc0000001dc1dc000000)], .inr [(20,0x1dc1dc0001dc0001dc0000001dc0000000000001dc0000001dc000000000)], .inr [(19,0x1dc1dc0001dc0001dc0000001dc0000000001dc0001dc0001dc000000)], .inr [(19,0x1dc1dc0001dc1dc0001dc0000001dc0000000000000000000001dc000)], .inr [(19,0x1dc1dc0001dc1dc0001dc0000001dc0000000000000001dc0001dc1dc)], .inr [(18,0x1dc1dc0001dc0001dc0000001dc0000000000001dc0001dc0001dc)], .inl 463, .inr [(16,0x1dc0000001dc1dc0001dc0000001dc0000000000000001dc)], .inl 463, .inr [(14,0x1dc0001dc1dc0001dc0001dc0000000000000001dc)], .inr [(15,0x1dc0001dc1dc0001dc0001dc0000000000000000001dc)], .inl 463, .inr [(13,0x1dc0000001dc1dc0001dc0000001dc000000000)], .inr [(11,0x1dc0000001dc0000000001dc000000000)], .inr [(11,0x1dc0001dc1dc1dc0000001dc000000000)], .inr [(7,0x1dc1dc0001dc1dc000000)], .inr [(6,0x1dc1dc0001dc0001dc)], .inr [(7,0x1dc1dc0001dc0000001dc)], .inl 463, .inr [(5,0x1dc0001dc1dc1dc)], .inr [(6,0x1dc0001dc1dc0001dc)], .inl 463, .inr [(4,0x1dc0001dc1dc)], .inl 463, .inl 463, .inr [], .inr [], .inl 463, .inl 463],
  .inr [.inr [(32,0x1dc1dc0000001dc1dc0001dc0000001dc0000000000000001dc0000001dc0001dc0000000000000001dc0001dc000000)], .inr [(32,0x1dc1dc0000001dc1dc0001dc0000001dc0000000000000001dc0000001dc0001dc0000000000000001dc0001dc1dc1dc)], .inr [(32,0x1dc1dc0000001dc1dc0001dc0000001dc0000000000001dc0000001dc0001dc0000000000000001dc0000001dc0001dc)], .inl 463, .inr [(31,0x1dc1dc0000001dc1dc0001dc0000001dc0000000000000001dc0000001dc1dc0000000000000000001dc0001dc1dc)], .inr [(31,0x1dc1dc0000001dc1dc0001dc0001dc0000000000000001dc0001dc0001dc0000000000000000001dc0001dc0001dc)], .inl 463, .inr [(29,0x1dc1dc0000001dc1dc0001dc0000001dc0000000000001dc0000001dc0001dc0000000000000000001dc000)], .inl 463, .inr [(23,0x1dc1dc0000001dc0001dc0000000030000000000001dc0000001dc0000000000001dc)], .inl 463, .inr [(20,0x1dc1dc0000001dc0001dc0000001dc0000000001dc0000001dc1dc000000)], .inr [(19,0x1dc1dc0001dc1dc0001dc0000001dc0000000000000001dc000000000)], .inr [(18,0x1dc1dc0001dc0001dc0000001dc0000001dc0001dc0001dc000000)], .inr [(18,0x1dc1dc0001dc1dc0001dc0000001dc0000000000000000001dc000)], .inr [(18,0x1dc1dc0001dc1dc0001dc0000001dc0000000000001dc0001dc1dc)], .inr [(17,0x1dc1dc0001dc0001dc0000001dc0000000001dc0001dc0001dc)], .inl 463, .inr [(15,0x1dc0000001dc1dc0001dc0000001dc0000000000001dc)], .inl 463, .inr [(13,0x1dc0001dc1dc0001dc0001dc0000000000001dc)], .inr [(14,0x1dc0001dc1dc0001dc0001dc0000000000000001dc)], .inl 463, .inr [(12,0x1dc0000001dc1dc0001dc0000001dc000000)], .inr [(10,0x1dc0000001dc0000000001dc000000)], .inr [(10,0x1dc0001dc1dc1dc0000001dc000000)], .inr [(6,0x1dc1dc0001dc0001dc)], .inr [(7,0x1dc1dc0001dc0000001dc)], .inl 463, .inr [(5,0x1dc0001dc1dc1dc)], .inr [(6,0x1dc0001dc1dc0001dc)], .inl 463, .inr [(4,0x1dc0001dc1dc)], .inl 463, .inl 463, .inr [], .inr [], .inl 463, .inl 463],
  .inr [.inr [(32,0x1dc1dc0000001dc1dc0001dc0000001dc0000000000000001dc0000001dc0001dc0000000000000001dc0000001dc000)], .inr [(32,0x1dc1dc0000001dc1dc0001dc0000001dc0000000000000001dc0000001dc0001dc0000000000000001dc0001dc1dc1dc)], .inl 463, .inr [(30,0x1dc1dc0000001dc1dc0001dc0000001dc0000000000000001dc0000001dc1dc0000000000000000001dc0001dc)], .inl 463, .inr [(30,0x1dc1dc0000001dc1dc0001dc0001dc0000000000000001dc0001dc0001dc0000000000000000001dc0000001dc)], .inl 463, .inr [(29,0x1dc1dc0000001dc1dc0001dc0000001dc0000000000001dc0000001dc0001dc0000000000000000001dc000)], .inr [(22,0x1dc1dc0000001dc0001dc0000001dc0000000000001dc0000001dc0000000001dc)], .inl 463, .inr [(21,0x1dc1dc0000001dc0001dc0000001dc0000000001dc0000001dc1dc000000000)], .inr [(19,0x1dc1dc0001dc1dc0001dc0000001dc0000000000000001dc000000000)], .inr [(19,0x1dc1dc0001dc0001dc0000001dc0000000001dc0000001dc000000000)], .inr [(18,0x1dc1dc0001dc1dc0001dc0000001dc0000000000000000001dc000)], .inr [(18,0x1dc1dc0001dc1dc0001dc0000001dc0000000000001dc0001dc1dc)], .inr [(17,0x1dc1dc0001dc0001dc0000001dc0000000001dc0001dc0001dc)], .inl 463, .inr [(15,0x1dc0000001dc1dc0001dc0000001dc0000000000001dc)], .inl 463, .inr [(13,0x1dc0001dc1dc0001dc0001dc0000000000001dc)], .inr [(14,0x1dc0001dc1dc0001dc0001dc0000000000000001dc)], .inl 463, .inr [(12,0x1dc0000001dc1dc0001dc0000001dc000000)], .inr [(10,0x1dc0000001dc0000000001dc000000)], .inr [(10,0x1dc0001dc1dc1dc0000001dc000000)], .inr [(7,0x1dc1dc0001dc1dc000000)], .inr [(7,0x1dc1dc0001dc0000001dc)], .inl 463, .inr [(5,0x1dc0001dc1dc1dc)], .inr [(6,0x1dc0001dc1dc0001dc)], .inl 463, .inr [(4,0x1dc0001dc1dc)], .inl 463, .inl 463, .inr [], .inr [], .inl 463, .inl 463]])
private def part1 : List Nat × StartCommands :=
  ([4674, 4676, 4688, 4738, 4740, 4744],[.inr [.inr [(32,0x1dc1dc0000001dc1dc0001dc0000001dc0000000000000000001dc0000001dc1dc0000000000000000001dc0000001dc)], .inl 463, .inr [(31,0x1dc1dc0000001dc1dc0001dc0001dc0000000000000000001dc0001dc0001dc0000000000000000001dc0001dc000)], .inr [(30,0x1dc1dc0000001dc1dc0001dc0000001dc0000000000000001dc0000001dc0001dc0000000000000000001dc000)], .inl 463, .inr [(29,0x1dc1dc0000001dc1dc1dc0000001dc0000000000000001dc0000001dc0001dc0000000000000000001dc000)], .inr [(23,0x1dc1dc0000001dc0001dc0000001dc0000000000000001dc0000001dc0000000001dc)], .inl 463, .inr [(21,0x1dc1dc0000001dc0001dc0000001dc0000000000001dc0000001dc1dc000000)], .inr [(20,0x1dc1dc0001dc1dc0001dc0000001dc0000000000000000001dc000000000)], .inr [(19,0x1dc1dc0001dc0001dc0000001dc0000000000001dc0000001dc000000)], .inr [(18,0x1dc1dc0001dc0001dc0000001dc0000000001dc0001dc0001dc000)], .inr [(19,0x1dc1dc0001dc1dc0001dc0000001dc0000000000000001dc0001dc1dc)], .inr [(18,0x1dc1dc0001dc0001dc0000001dc0000000000001dc0001dc0001dc)], .inl 463, .inr [(16,0x1dc0000001dc1dc0001dc0000001dc0000000000000001dc)], .inl 463, .inr [(14,0x1dc0001dc1dc0001dc0001dc0000000000000001dc)], .inr [(15,0x1dc0001dc1dc0001dc0001dc0000000000000000001dc)], .inl 463, .inr [(13,0x1dc0000001dc1dc0001dc0000001dc000000000)], .inr [(11,0x1dc0000001dc0000000001dc000000000)], .inr [(11,0x1dc0001dc1dc1dc0000001dc000000000)], .inr [(7,0x1dc1dc0001dc1dc000000)], .inr [(6,0x1dc1dc0001dc0001dc)], .inr [(7,0x1dc1dc0001dc0000001dc)], .inl 463, .inr [(5,0x1dc0001dc1dc1dc)], .inr [(6,0x1dc0001dc1dc0001dc)], .inl 463, .inr [(4,0x1dc0001dc1dc)], .inl 463, .inl 463, .inr [], .inr [], .inl 463, .inl 463],
  .inr [.inl 463, .inl 463, .inr [(31,0x1dc1dc0000001dc1dc0001dc0001dc0000000000000000001dc0001dc0001dc0000000000000000001dc0001dc1dc)], .inl 463, .inl 463, .inr [(29,0x1dc1dc0000001dc1dc1dc0000001dc0000000000000001dc0000001dc0001dc0000000000000000001dc000)], .inr [(24,0x1dc1dc0000001dc0001dc0000001dc0000000000000001dc0000001dc0000000000001dc)], .inl 463, .inr [(22,0x1dc1dc0000001dc0001dc0000001dc0000000000001dc0000001dc1dc000000000)], .inr [(19,0x1dc1dc0001dc1dc0001dc0000001dc0000000000000000001dc000000)], .inr [(19,0x1dc1dc0001dc0001dc0000001dc0000000000001dc0000001dc000000)], .inr [(18,0x1dc1dc0001dc0001dc0000001dc0000000001dc0001dc0001dc000)], .inr [(19,0x1dc1dc0001dc1dc0001dc0000001dc0000000000000000000001dc000)], .inr [(18,0x1dc1dc0001dc0001dc0000001dc0000000000001dc0001dc0001dc)], .inl 463, .inr [(16,0x1dc0000001dc1dc0001dc0000001dc0000000000000001dc)], .inl 463, .inr [(14,0x1dc0001dc1dc0001dc0001dc0000000000000001dc)], .inr [(15,0x1dc0001dc1dc0001dc0001dc0000000000000000001dc)], .inl 463, .inr [(13,0x1dc0000001dc1dc0001dc0000001dc000000000)], .inr [(11,0x1dc0000001dc0000000001dc000000000)], .inr [(11,0x1dc0001dc1dc1dc0000001dc000000000)], .inr [(7,0x1dc1dc0001dc1dc000000)], .inr [(6,0x1dc1dc0001dc0001dc)], .inr [(7,0x1dc1dc0001dc0000001dc)], .inl 463, .inr [(5,0x1dc0001dc1dc1dc)], .inr [(6,0x1dc0001dc1dc0001dc)], .inl 463, .inr [(4,0x1dc0001dc1dc)], .inl 463, .inl 463, .inr [], .inr [], .inl 463, .inl 463],
  .inr [.inl 463, .inr [(31,0x1dc1dc0000001dc1dc0001dc0000001dc0000000000000001dc0000001dc1dc0000000000000000001dc0000001dc)], .inl 463, .inr [(30,0x1dc1dc0000001dc1dc0001dc0001dc0000000000000001dc0001dc0001dc0000000000000000001dc0000001dc)], .inl 463, .inr [(29,0x1dc1dc0000001dc1dc0001dc0000001dc0000000000001dc0000001dc0001dc0000000000000000001dc000)], .inr [(28,0x1dc1dc0000001dc1dc1dc0000001dc0000000000001dc0000001dc0001dc0000000000000000001dc000)], .inr [(22,0x1dc1dc0000001dc0001dc0000001dc0000000000001dc0000001dc0000000001dc)], .inl 463, .inr [(21,0x1dc1dc0000001dc0001dc0000001dc0000000001dc0000001dc1dc000000000)], .inr [(18,0x1dc1dc0001dc1dc0001dc0000001dc0000000000000001dc000000)], .inr [(18,0x1dc1dc0001dc0001dc0000001dc0000000001dc0000001dc000000)], .inr [(18,0x1dc1dc0001dc0001dc0000001dc0000001dc0001dc0001dc000000)], .inr [(18,0x1dc1dc0001dc1dc0001dc0000001dc0000000000000000001dc000)], .inr [(18,0x1dc1dc0001dc1dc0001dc0000001dc0000000000001dc0001dc1dc)], .inl 463, .inr [(15,0x1dc0000001dc1dc0001dc0000001dc0000000000001dc)], .inl 463, .inr [(13,0x1dc0001dc1dc0001dc0001dc0000000000001dc)], .inr [(14,0x1dc0001dc1dc0001dc0001dc0000000000000001dc)], .inl 463, .inr [(12,0x1dc0000001dc1dc0001dc0000001dc000000)], .inr [(10,0x1dc0000001dc0000000001dc000000)], .inr [(10,0x1dc0001dc1dc1dc0000001dc000000)], .inr [(6,0x1dc1dc0001dc1dc000)], .inr [(6,0x1dc1dc0001dc0001dc)], .inl 463, .inr [(5,0x1dc0001dc1dc1dc)], .inr [(6,0x1dc0001dc1dc0001dc)], .inl 463, .inr [(4,0x1dc0001dc1dc)], .inl 463, .inl 463, .inr [], .inr [], .inl 463, .inl 463],
  .inl 463,
  .inr [.inl 463, .inl 463, .inr [(29,0x1dc1dc0000001dc1dc1dc0000001dc0000000000000001dc0000001dc1dc0000000000000000000001dc000)], .inr [(24,0x1dc1dc0000001dc0001dc0000001dc0000000000000001dc0000001dc0000000000001dc)], .inl 463, .inr [(22,0x1dc1dc0000001dc0001dc0000001dc0000000000001dc0000001dc1dc000000000)], .inr [(19,0x1dc1dc0001dc1dc0001dc0000001dc0000000000000000001dc000000)], .inr [(19,0x1dc1dc0001dc0001dc0000001dc0000000000001dc0001dc000000000)], .inr [(18,0x1dc1dc0001dc0001dc0000001dc0000000001dc0001dc1dc000000)], .inr [(18,0x1dc1dc0001dc1dc0001dc0000001dc0000000000000000000001dc)], .inr [(19,0x1dc1dc0001dc1dc0001dc0000001dc0000000000000001dc0001dc1dc)], .inr [(17,0x1dc1dc0001dc0001dc0000001dc0000000000001dc0001dc1dc)], .inl 463, .inl 463, .inr [(14,0x1dc0001dc1dc0001dc0001dc0000000000000001dc)], .inr [(15,0x1dc0001dc1dc0001dc0001dc0000000000000000001dc)], .inl 463, .inr [(13,0x1dc0000001dc1dc0001dc0000001dc000000000)], .inr [(11,0x1dc0000001dc0000000001dc000000000)], .inr [(11,0x1dc0001dc1dc1dc0000001dc000000000)], .inr [(7,0x1dc1dc0001dc1dc000000)], .inr [(6,0x1dc1dc0001dc0001dc)], .inr [(7,0x1dc1dc0001dc0000001dc)], .inl 463, .inr [(5,0x1dc0001dc1dc1dc)], .inr [(6,0x1dc0001dc1dc0001dc)], .inl 463, .inr [(4,0x1dc0001dc1dc)], .inl 463, .inl 463, .inr [], .inr [], .inl 463, .inl 463],
  .inl 463])
private def part2 : List Nat × StartCommands :=
  ([4768, 4800, 4866, 4868, 4880, 4896],[.inr [.inl 463, .inr [(29,0x1dc1dc0000001dc1dc0001dc0001dc0000000000000001dc0001dc0001dc0000000000000000000001dc000)], .inl 463, .inr [(22,0x1dc1dc0000001dc0001dc0001dc0000000000000001dc0001dc0000000000001dc)], .inl 463, .inr [(20,0x1dc1dc0000001dc0001dc0001dc0000000000001dc0001dc1dc000000000)], .inr [(19,0x1dc1dc0001dc1dc0001dc0001dc0000000000000000001dc000000000)], .inr [(19,0x1dc1dc0001dc0001dc0001dc0000000000001dc0000001dc000000000)], .inr [(18,0x1dc1dc0001dc0001dc0001dc0000000001dc0001dc0001dc000000)], .inr [(17,0x1dc1dc0001dc1dc0001dc0001dc0000000000000000001dc000)], .inr [(17,0x1dc1dc0001dc1dc0001dc0001dc0000000000000001dc1dc1dc)], .inr [(16,0x1dc1dc0001dc0001dc0001dc0000000000001dc1dc0001dc)], .inl 463, .inr [(15,0x1dc0000001dc1dc0001dc0001dc0000000000000001dc)], .inl 463, .inr [(14,0x1dc0001dc1dc0001dc1dc0000000000000000001dc)], .inl 463, .inr [(12,0x1dc0000001dc1dc0001dc0001dc000000000)], .inr [(10,0x1dc0000001dc0000001dc000000000)], .inr [(10,0x1dc0001dc1dc1dc0001dc000000000)], .inr [(7,0x1dc1dc0001dc1dc000000)], .inr [(6,0x1dc1dc0001dc0001dc)], .inr [(6,0x1dc1dc0001dc0001dc)], .inl 463, .inr [(6,0x1dc0001dc1dc0001dc)], .inl 463, .inr [(4,0x1dc0001dc1dc)], .inl 463, .inl 463, .inr [], .inr [], .inl 463, .inl 463],
  .inr [.inl 463, .inr [(29,0x1dc1dc0000001dc1dc0001dc0001dc0000000000000001dc0001dc0001dc0000000000000000000001dc000)], .inl 463, .inr [(28,0x1dc1dc0000001dc1dc1dc0001dc0000000000000001dc0001dc0001dc0000000000000000000001dc000)], .inr [(22,0x1dc1dc0000001dc0001dc0001dc0000000000000001dc0001dc0000000000001dc)], .inl 463, .inr [(20,0x1dc1dc0000001dc0001dc0001dc0000000000001dc0001dc1dc000000000)], .inr [(18,0x1dc1dc0001dc1dc0001dc0001dc0000000000000001dc000000000)], .inr [(18,0x1dc1dc0001dc0001dc0001dc0000000000001dc0001dc000000000)], .inr [(17,0x1dc1dc0001dc0001dc0001dc0000000001dc1dc0001dc000000)], .inr [(18,0x1dc1dc0001dc1dc0001dc0001dc0000000000000000000001dc000)], .inr [(18,0x1dc1dc0001dc1dc0001dc0001dc0000000000000001dc0001dc1dc)], .inr [(17,0x1dc1dc0001dc0001dc0001dc0000000000001dc0001dc0001dc)], .inl 463, .inr [(15,0x1dc0000001dc1dc0001dc0001dc0000000000000001dc)], .inl 463, .inr [(13,0x1dc0001dc1dc0001dc1dc0000000000000001dc)], .inl 463, .inr [(12,0x1dc0000001dc1dc0001dc0001dc000000000)], .inr [(10,0x1dc0000001dc0000001dc000000000)], .inr [(10,0x1dc0001dc1dc1dc0001dc000000000)], .inr [(6,0x1dc1dc0001dc1dc000)], .inr [(5,0x1dc1dc0001dc1dc)], .inr [(7,0x1dc1dc0001dc0000001dc)], .inl 463, .inr [(5,0x1dc0001dc1dc1dc)], .inl 463, .inr [(4,0x1dc0001dc1dc)], .inl 463, .inl 463, .inr [], .inr [], .inl 463, .inl 463],
  .inl 463,
  .inr [.inr [(24,0x1dc1dc0000001dc0001dc0000001dc0000000000000001dc0000001dc0000000000001dc)], .inl 463, .inr [(22,0x1dc1dc0000001dc0001dc0000001dc0000000000001dc0000001dc1dc000000000)], .inr [(19,0x1dc1dc0001dc1dc0001dc0000001dc0000000000000001dc000000000)], .inr [(19,0x1dc1dc0001dc0001dc0000001dc0000000001dc0000001dc000000000)], .inr [(18,0x1dc1dc0001dc0001dc0000001dc0000001dc0001dc0001dc000000)], .inr [(18,0x1dc1dc0001dc1dc0001dc0000001dc0000000000000000001dc000)], .inr [(19,0x1dc1dc0001dc1dc0001dc0000001dc0000000000000001dc0001dc1dc)], .inr [(17,0x1dc1dc0001dc0001dc0000001dc0000000001dc0001dc0001dc)], .inl 463, .inr [(16,0x1dc0000001dc1dc0001dc0000001dc0000000000000001dc)], .inl 463, .inr [(13,0x1dc0001dc1dc0001dc0001dc0000000000001dc)], .inr [(14,0x1dc0001dc1dc0001dc0001dc0000000000000001dc)], .inl 463, .inr [(11,0x1dc0000001dc0000000001dc000000000)], .inr [(11,0x1dc0001dc1dc1dc0000001dc000000000)], .inr [(7,0x1dc1dc0001dc1dc000000)], .inr [(6,0x1dc1dc0001dc0001dc)], .inr [(7,0x1dc1dc0001dc0000001dc)], .inl 463, .inr [(5,0x1dc0001dc1dc1dc)], .inr [(6,0x1dc0001dc1dc0001dc)], .inl 463, .inr [(4,0x1dc0001dc1dc)], .inl 463, .inl 463, .inr [], .inr [], .inl 463, .inl 463],
  .inl 463,
  .inr [.inr [(22,0x1dc1dc0000001dc1dc0000001dc0000000000001dc0000001dc0000000000001dc)], .inl 463, .inr [(20,0x1dc1dc0000001dc1dc0000001dc0000000001dc0000001dc1dc000000000)], .inr [(19,0x1dc1dc0001dc1dc1dc0000001dc0000000000000000001dc000000000)], .inr [(19,0x1dc1dc0001dc1dc0000001dc0000000000001dc0000001dc000000000)], .inr [(18,0x1dc1dc0001dc1dc0000001dc0000000001dc0001dc0001dc000000)], .inr [(17,0x1dc1dc0001dc1dc1dc0000001dc0000000000000000001dc000)], .inr [(17,0x1dc1dc0001dc1dc1dc0000001dc0000000000001dc0001dc1dc)], .inr [(16,0x1dc1dc0001dc1dc0000001dc0000000001dc0001dc0001dc)], .inl 463, .inr [(14,0x1dc0000001dc1dc1dc0000001dc0000000000001dc)], .inl 463, .inr [(13,0x1dc0001dc1dc1dc0001dc0000000000000001dc)], .inr [(13,0x1dc0001dc1dc1dc0001dc0000000000000001dc)], .inl 463, .inr [(12,0x1dc0000001dc1dc1dc0000001dc000000000)], .inr [(10,0x1dc0000001dc0000001dc000000000)], .inr [(7,0x1dc1dc0001dc1dc000000)], .inr [(6,0x1dc1dc0001dc0001dc)], .inr [(6,0x1dc1dc0001dc0001dc)], .inl 463, .inr [(5,0x1dc0001dc1dc1dc)], .inr [(5,0x1dc0001dc1dc1dc)], .inl 463, .inl 463, .inl 463, .inr [], .inr [], .inl 463, .inl 463]])
private def part3 : List Nat × StartCommands :=
  ([5132, 5138, 5140, 5154, 5160, 5168],[.inr [.inl 463, .inr [(15,0x1dc1dc0001dc0001dc0000001dc000000000000000000)], .inr [(14,0x1dc1dc0000001dc0000001dc0000001dc0001dc000)], .inr [(15,0x1dc1dc0001dc0001dc0000001dc000000000000000000)], .inr [(14,0x1dc1dc0000001dc0000001dc0000000001dc0001dc)], .inl 463, .inr [(12,0x1dc0001dc0001dc0001dc0000000000001dc)], .inr [(13,0x1dc0001dc0001dc0001dc0000000000000001dc)], .inl 463, .inr [(10,0x1dc0000000000000001dc000000000)], .inr [(10,0x1dc0001dc1dc0000001dc000000000)], .inr [(7,0x1dc1dc0001dc1dc000000)], .inr [(5,0x1dc1dc0000001dc)], .inr [(6,0x1dc1dc0000000001dc)], .inl 463, .inr [(4,0x1dc0001dc1dc)], .inr [(5,0x1dc0001dc0001dc)], .inl 463, .inr [(3,0x1dc0001dc)], .inl 463, .inr [], .inr [], .inl 463, .inl 463],
  .inl 463,
  .inr [.inr [(14,0x1dc1dc0001dc0001dc0000001dc0000000000001dc)], .inr [(14,0x1dc1dc0000001dc0000001dc0000001dc0001dc000)], .inr [(15,0x1dc1dc0001dc0001dc0000001dc0000000000000001dc)], .inl 463, .inl 463, .inr [(11,0x1dc0001dc0001dc0001dc0000000001dc)], .inr [(12,0x1dc0001dc0001dc0001dc0000000000001dc)], .inl 463, .inr [(10,0x1dc0001dc1dc0000001dc000000000)], .inr [(6,0x1dc1dc0001dc000000)], .inr [(6,0x1dc1dc0001dc0001dc)], .inr [(7,0x1dc1dc0001dc0000001dc)], .inl 463, .inr [(4,0x1dc0001dc1dc)], .inr [(5,0x1dc0001dc0001dc)], .inl 463, .inr [(3,0x1dc0001dc)], .inl 463, .inr [], .inr [], .inl 463, .inl 463],
  .inr [.inr [(14,0x1dc1dc1dc1dc0001dc0000001dc0000000000001dc)], .inr [(13,0x1dc1dc1dc0001dc0000001dc0000000001dc000)], .inr [(13,0x1dc0001dc1dc0001dc0000001dc000000000000)], .inl 463, .inr [(12,0x1dc1dc1dc0001dc0001dc000000000000000)], .inr [(12,0x1dc0001dc1dc0001dc0000001dc000000000)], .inr [(10,0x1dc0001dc0000000001dc000000000)], .inr [(7,0x1dc1dc0001dc1dc000000)], .inr [(6,0x1dc1dc0001dc0001dc)], .inr [(6,0x1dc1dc1dc0000001dc)], .inl 463, .inr [(5,0x1dc0001dc1dc1dc)], .inr [(5,0x1dc1dc1dc0001dc)], .inl 463, .inr [(4,0x1dc0001dc1dc)], .inl 463, .inl 463, .inr [], .inl 463, .inl 463],
  .inr [.inr [(13,0x1dc1dc1dc0001dc0000001dc000000000000000)], .inr [(13,0x1dc1dc1dc0001dc0000001dc0000000001dc1dc)], .inr [(12,0x1dc1dc0001dc0000001dc0000001dc0001dc)], .inl 463, .inr [(12,0x1dc0001dc0001dc0000001dc0000000001dc)], .inr [(11,0x1dc1dc0001dc0001dc0000000000001dc)], .inl 463, .inr [(10,0x1dc0001dc0001dc0000001dc000000)], .inr [(8,0x1dc0000000000001dc000000)], .inr [(5,0x1dc1dc0000001dc)], .inr [(5,0x1dc1dc0000001dc)], .inl 463, .inr [(4,0x1dc0001dc1dc)], .inr [(4,0x1dc1dc0001dc)], .inl 463, .inr [(3,0x1dc0001dc)], .inl 463, .inr [], .inl 463, .inl 463],
  .inr [.inr [(13,0x1dc1dc1dc0001dc0000001dc0000000001dc000)], .inr [(13,0x1dc1dc1dc0001dc0000001dc0000001dc1dc1dc)], .inl 463, .inr [(11,0x1dc0001dc0001dc0000001dc0000001dc)], .inl 463, .inr [(10,0x1dc1dc0001dc0001dc0000000001dc)], .inl 463, .inr [(10,0x1dc0001dc0001dc0000001dc000000)], .inr [(6,0x1dc1dc0001dc000000)], .inr [(6,0x1dc1dc1dc0000001dc)], .inl 463, .inr [(4,0x1dc0001dc1dc)], .inr [(4,0x1dc1dc0001dc)], .inl 463, .inr [(3,0x1dc0001dc)], .inl 463, .inr [], .inl 463, .inl 463]])
private def part4 : List Nat × StartCommands :=
  ([5186, 5188, 5200, 5250, 5252, 5256],[.inr [.inr [(14,0x1dc0001dc1dc0001dc0000001dc000000000000000)], .inl 463, .inr [(12,0x1dc1dc1dc0001dc0001dc000000000000000)], .inr [(12,0x1dc0001dc1dc0001dc0000001dc000000000)], .inr [(10,0x1dc0001dc0000000001dc000000000)], .inr [(10,0x1dc1dc1dc1dc0000001dc000000000)], .inr [(6,0x1dc1dc1dc1dc000000)], .inr [(5,0x1dc1dc1dc0001dc)], .inr [(7,0x1dc1dc0001dc0000001dc)], .inl 463, .inr [(4,0x1dc1dc1dc1dc)], .inr [(6,0x1dc0001dc1dc0001dc)], .inl 463, .inr [(3,0x1dc1dc1dc)], .inl 463, .inl 463, .inr [], .inl 463, .inl 463],
  .inr [.inl 463, .inl 463, .inr [(12,0x1dc1dc1dc0001dc0001dc0000000000001dc)], .inl 463, .inr [(10,0x1dc0001dc0000000001dc000000000)], .inr [(10,0x1dc1dc1dc1dc0000001dc000000000)], .inr [(6,0x1dc1dc1dc1dc000000)], .inr [(5,0x1dc1dc1dc0001dc)], .inr [(7,0x1dc1dc0001dc0000001dc)], .inl 463, .inr [(4,0x1dc1dc1dc1dc)], .inr [(6,0x1dc0001dc1dc0001dc)], .inl 463, .inr [(3,0x1dc1dc1dc)], .inl 463, .inl 463, .inr [], .inl 463, .inl 463],
  .inr [.inl 463, .inr [(12,0x1dc0001dc0001dc0000001dc0000000001dc)], .inl 463, .inr [(10,0x1dc1dc0001dc0001dc0000000001dc)], .inl 463, .inr [(10,0x1dc0001dc0001dc0000001dc000000)], .inr [(8,0x1dc1dc1dc0000001dc000000)], .inr [(4,0x1dc1dc1dc000)], .inr [(5,0x1dc1dc1dc0001dc)], .inl 463, .inr [(3,0x1dc1dc1dc)], .inr [(5,0x1dc0001dc0001dc)], .inl 463, .inr [(2,0x1dc1dc)], .inl 463, .inr [], .inl 463, .inl 463],
  .inl 463,
  .inr [.inl 463, .inr [(10,0x1dc0000000001dc000000000)], .inr [(10,0x1dc1dc1dc0000001dc000000000)], .inr [(6,0x1dc0001dc1dc000000)], .inr [(5,0x1dc0001dc0001dc)], .inr [(6,0x1dc0001dc0000001dc)], .inl 463, .inr [(5,0x1dc0001dc1dc1dc)], .inr [(6,0x1dc0001dc1dc0001dc)], .inl 463, .inr [(3,0x1dc1dc)], .inl 463, .inl 463, .inr [], .inr [], .inl 463],
  .inl 463])
private def part5 : List Nat × StartCommands :=
  ([5280, 5312, 5378, 5380, 5392, 5408],[.inr [.inl 463, .inr [(10,0x1dc1dc0001dc0001dc000000000)], .inr [(8,0x1dc0000001dc000000000)], .inr [(6,0x1dc0001dc1dc000000)], .inr [(5,0x1dc0001dc0001dc)], .inr [(4,0x1dc1dc0001dc)], .inl 463, .inr [(5,0x1dc1dc1dc0001dc)], .inl 463, .inr [(3,0x1dc1dc)], .inl 463, .inl 463, .inr [], .inl 463],
  .inr [.inl 463, .inr [(10,0x1dc1dc0001dc0001dc000000000)], .inr [(8,0x1dc0000001dc000000000)], .inr [(8,0x1dc1dc1dc0001dc000000000)], .inr [(4,0x1dc1dc1dc000)], .inr [(3,0x1dc1dc1dc)], .inr [(6,0x1dc0001dc0000001dc)], .inl 463, .inr [(4,0x1dc1dc1dc1dc)], .inl 463, .inr [(2,0x1dc1dc)], .inl 463, .inl 463, .inr [], .inl 463],
  .inl 463,
  .inr [.inr [(6,0x1dc0001dc1dc000000)], .inr [(5,0x1dc0001dc0001dc)], .inr [(6,0x1dc0001dc0000001dc)], .inl 463, .inr [(4,0x1dc1dc1dc)], .inr [(5,0x1dc1dc0001dc)], .inl 463, .inr [(4,0x1dc0001dc1dc)], .inl 463, .inl 463, .inr [], .inr [], .inl 463],
  .inr [.inr [(4,0x1dc000000000)], .inr [(5,0x1dc0001dc0001dc)], .inr [(6,0x1dc0001dc0000001dc)], .inl 463, .inr [(2,0x1dc)], .inr [(3,0x1dc000)], .inr [(3,0x1dc0001dc)], .inl 463, .inr [], .inr [], .inl 463],
  .inr [.inr [(6,0x1dc0001dc1dc000000)], .inr [(5,0x1dc0001dc0001dc)], .inr [(4,0x1dc1dc0001dc)], .inl 463, .inr [(4,0x1dc1dc1dc)], .inr [(3,0x1dc1dc1dc)], .inl 463, .inl 463, .inl 463, .inr [], .inl 463]])
private def part6 : List Nat × StartCommands :=
  ([6184, 6192, 6224, 6280, 6304, 6336],[.inr [.inr [(2,0x1dc1dc)], .inr [(3,0x1dc1dc1dc)], .inl 463, .inl 463, .inr [], .inl 463, .inl 463],
  .inr [.inl 463, .inr [(2,0x1dc1dc)], .inl 463, .inr [], .inl 463, .inl 463],
  .inr [.inl 463, .inr [(2,0x1dc1dc)], .inr [(2,0x1dc1dc)], .inl 463, .inr [], .inl 463, .inl 463],
  .inl 463,
  .inr [.inl 463, .inl 463, .inl 463, .inr [], .inl 463],
  .inr [.inl 463, .inr [(2,0x1dc1dc)], .inl 463, .inl 463, .inr [], .inl 463]])
private def part7 : List Nat × StartCommands :=
  ([6416, 6432, 7176, 7184, 7200, 7232],[.inl 463,
  .inr [.inl 463, .inl 463, .inr [], .inl 463],
  .inl 463,
  .inl 463,
  .inr [],
  .inr []])
private def part8 : List Nat × StartCommands :=
  ([7296, 7424],[.inl 463,
  .inl 463])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check0 : checkPackedFirst [10, 36, 144, 2560, 4424] tables part0 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check1 : checkPackedFirst [10, 36, 144, 2560, 4424] tables part1 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check2 : checkPackedFirst [10, 36, 144, 2560, 4424] tables part2 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check3 : checkPackedFirst [10, 36, 144, 2560, 4424] tables part3 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check4 : checkPackedFirst [10, 36, 144, 2560, 4424] tables part4 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check5 : checkPackedFirst [10, 36, 144, 2560, 4424] tables part5 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check6 : checkPackedFirst [10, 36, 144, 2560, 4424] tables part6 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check7 : checkPackedFirst [10, 36, 144, 2560, 4424] tables part7 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check8 : checkPackedFirst [10, 36, 144, 2560, 4424] tables part8 = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec 0 3 [10, 36, 144, 2560, 4424] := by
  rw [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec]
  refine verified_parts [10, 36, 144, 2560, 4424] tables [part0, part1, part2, part3, part4, part5, part6, part7, part8] (by decide +kernel) (by decide +kernel) ?_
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

end E19InsideThirteenFourCheckedPart313

open OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5

namespace E19InsideThirteenFourCheckedPart318

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.Palette := [(27062919418884, [(22,0x1003100008c2000825010009200402280080850040212020052000414102004a00011210400450001111080044208010c0020422010105008040c0800d02a002c00200941000242)]),
(61968696585350, [(16,0x80310008094020024800048c00202280004850008212000252000414101804841041140400448002110900040c0800b00048244)]),
(40422549062408, [(22,0x2003100200c20000a4808008a0004214010084840014100104a010012108004480101110a0044200210c0002422010105004840c0040d000103040020b020002840008910008242)]),
(31461760117642, [(16,0x200310100092002023000408a0001212010052000214100204c00009280800450100105100040c4008a110002500800912020242)]),
(73807151359371, [(20,0x20030800209200402280040850040212080054002014800404a00101211000450001112002044240010c008042200810310003408000b000022840400910020242)]),
(80905034045966, [(18,0x1031004008c0010228000884800a14800404c00801280040450012111102043000410890004140080d000403040008a100202500200910002242)]),
(62830440130961, [(21,0x80c20040250080092011023020008a02002140020848080150020050410013000104a00021140008448002111100043000110300023040040b000402842000940200244)]),
(56852488009881, [(14,0x2250000285000415020005200401300100484004112001044200810300403042000b000102840100942000242)]),
(35337157498266, [(17,0x2000c200102300080850040212000854020013000024840021140080442001105040040c2000d000843040800b002002500800910004242)]),
(2861963653538, [(11,0x2894008023000028500021300004448100105020040c1000d000802842000910008242)]),
(111340590074147, [(4,0x80023000205040021300080340)]),
(41407796794917, [(3,0x404480041050100250)]),
(45437007158310, [(3,0x10009400101050800304)]),
(89615612909609, [(3,0x105400081052000284)]),
(96938370564915, [(3,0x10008c00101108010284)])]

private def part0 : List Nat × StartCommands :=
  ([4674, 4676, 4688, 4738, 4740, 4800],[.inr [.inr [(35,0x1dc1dc0000001dc1dc0000001dc1dc0000001dc0000001dc0000001dc1dc0001dc0000001dc1dc0000000000000000001dc000009)], .inr [(34,0x1dc1dc0000001dc1dc0000001dc1dc0000001dc0000001dc0000001dc1dc1dc0000001dc0001dc0000000000000000001dc000)], .inl 463, .inr [(26,0x1dc1dc0000001dc0000001dc1dc0000001dc0000001dc0000001dc1dc0000001dc0000000001dc)], .inl 463, .inr [(25,0x1dc1dc0000001dc0000001dc1dc0000001dc0000001dc0000001dc1dc0000001dc1dc000000)], .inr [(25,0x1dc1dc0001dc1dc0000001dc1dc0000001dc0000001dc0001dc1dc0000001dc000000000000)], .inr [(23,0x1dc1dc0001dc0000001dc1dc0000001dc0000000001dc0001dc0001dc0001dc000000)], .inr [(22,0x1dc1dc0001dc1dc0000001dc1dc0000001dc0000001dc0001dc1dc1dc0001dc1dc)], .inr [(20,0x1dc1dc0001dc0000001dc1dc0000001dc0001dc0001dc0001dc0000001dc)], .inr [(21,0x1dc1dc0001dc0000001dc1dc0000001dc0001dc0001dc0001dc0001dc0001dc)], .inl 463, .inr [(20,0x1dc0000001dc1dc0000001dc1dc0000001dc0000001dc0000001dc1dc1dc)], .inl 463, .inr [(18,0x1dc0001dc1dc0000001dc1dc0001dc0000001dc0001dc1dc0001dc)], .inr [(18,0x1dc0001dc1dc0000001dc1dc0001dc0000001dc0001dc1dc0001dc)], .inl 463, .inr [(15,0x1dc0000001dc1dc0000001dc1dc0000001dc0000001dc)], .inl 463, .inl 463, .inr [(13,0x1dc0001dc1dc0001dc1dc0000001dc0000001dc)], .inr [(13,0x1dc0001dc1dc0001dc1dc0000001dc0000001dc)], .inl 463, .inr [(7,0x1dc1dc0001dc0001dc000)], .inr [(8,0x1dc1dc0001dc0001dc0001dc)], .inl 463, .inr [(7,0x1dc0001dc1dc0001dc1dc)], .inr [(7,0x1dc0001dc1dc0001dc1dc)], .inl 463, .inl 463, .inr [(4,0x1dc0001dc1dc)], .inr [(4,0x1dc0001dc1dc)], .inl 463, .inl 463, .inr [], .inr [], .inl 463, .inl 463],
  .inr [.inl 463, .inl 463, .inl 463, .inr [(27,0x1dc1dc0000001dc0000001dc1dc0000001dc0000001dc0000001dc1dc0000001dc0000000000001dc)], .inl 463, .inr [(26,0x1dc1dc0000001dc0000001dc1dc0000001dc0000001dc0000001dc1dc0000001dc1dc000000000)], .inl 463, .inr [(23,0x1dc1dc0001dc0000001dc1dc0000001dc0000000001dc0001dc0001dc0001dc000000)], .inr [(22,0x1dc1dc0001dc1dc0000001dc1dc0000001dc0000001dc0001dc1dc0000001dc000)], .inr [(20,0x1dc1dc0001dc0000001dc1dc0000001dc0001dc0001dc0001dc0000001dc)], .inr [(21,0x1dc1dc0001dc0000001dc1dc0000001dc0001dc0001dc0001dc0001dc0001dc)], .inl 463, .inr [(20,0x1dc0000001dc1dc0000001dc1dc0000001dc0000001dc0000001dc1dc1dc)], .inl 463, .inr [(18,0x1dc0001dc1dc0000001dc1dc0001dc0000001dc0001dc1dc0001dc)], .inr [(18,0x1dc0001dc1dc0000001dc1dc0001dc0000001dc0001dc1dc0001dc)], .inl 463, .inr [(15,0x1dc0000001dc1dc0000001dc1dc0000001dc0000001dc)], .inl 463, .inl 463, .inr [(13,0x1dc0001dc1dc0001dc1dc0000001dc0000001dc)], .inr [(13,0x1dc0001dc1dc0001dc1dc0000001dc0000001dc)], .inl 463, .inr [(7,0x1dc1dc0001dc0001dc000)], .inr [(8,0x1dc1dc0001dc0001dc0001dc)], .inl 463, .inr [(7,0x1dc0001dc1dc0001dc1dc)], .inr [(7,0x1dc0001dc1dc0001dc1dc)], .inl 463, .inl 463, .inr [(4,0x1dc0001dc1dc)], .inr [(4,0x1dc0001dc1dc)], .inl 463, .inl 463, .inr [], .inr [], .inl 463, .inl 463],
  .inr [.inl 463, .inr [(34,0x1dc1dc0000001dc1dc0000001dc1dc0000001dc0001dc0000001dc1dc0001dc0000001dc1dc0000000000000000001dc000009)], .inl 463, .inr [(33,0x1dc1dc0000001dc1dc0000001dc1dc0000001dc0001dc0000001dc1dc1dc0000001dc0001dc0000000000000000001dc000)], .inr [(25,0x1dc1dc0000001dc0000001dc1dc0000001dc0001dc0000001dc1dc0000001dc0000000001dc)], .inl 463, .inr [(25,0x1dc1dc0000001dc0000001dc1dc0000001dc0001dc0000001dc1dc0000001dc1dc000000000)], .inl 463, .inr [(23,0x1dc1dc0001dc0000001dc1dc0000001dc0000001dc0001dc0001dc0001dc000000000)], .inr [(21,0x1dc1dc0001dc1dc0000001dc1dc0000001dc0001dc0001dc1dc0000001dc000)], .inr [(21,0x1dc1dc0001dc1dc0000001dc1dc0000001dc0001dc0001dc1dc1dc0001dc1dc)], .inr [(19,0x1dc1dc0001dc0000001dc1dc0000001dc1dc0001dc0001dc0000001dc)], .inl 463, .inr [(19,0x1dc0000001dc1dc0000001dc1dc0000001dc0001dc0000001dc1dc1dc)], .inl 463, .inr [(17,0x1dc0001dc1dc0000001dc1dc0001dc0001dc0001dc1dc0001dc)], .inr [(17,0x1dc0001dc1dc0000001dc1dc0001dc0001dc0001dc1dc0001dc)], .inl 463, .inr [(14,0x1dc0000001dc1dc0000001dc1dc0000001dc0001dc)], .inl 463, .inl 463, .inr [(12,0x1dc0001dc1dc0001dc1dc0000001dc0001dc)], .inr [(12,0x1dc0001dc1dc0001dc1dc0000001dc0001dc)], .inl 463, .inr [(7,0x1dc1dc0001dc0001dc000)], .inl 463, .inr [(7,0x1dc0001dc1dc0001dc1dc)], .inr [(7,0x1dc0001dc1dc0001dc1dc)], .inl 463, .inl 463, .inr [(4,0x1dc0001dc1dc)], .inr [(4,0x1dc0001dc1dc)], .inl 463, .inl 463, .inl 463, .inr [], .inl 463, .inl 463],
  .inl 463,
  .inr [.inl 463, .inl 463, .inr [(33,0x1dc1dc0000001dc1dc0001dc1dc0000001dc0000001dc0001dc1dc0001dc0000001dc1dc0000000000000000000001dc000)], .inr [(27,0x1dc1dc0000001dc0000001dc1dc0000001dc0000001dc0000001dc1dc0000001dc0000000000001dc)], .inl 463, .inr [(26,0x1dc1dc0000001dc0000001dc1dc0000001dc0000001dc0000001dc1dc0000001dc1dc000000000)], .inl 463, .inl 463, .inr [(21,0x1dc1dc0001dc1dc0000001dc1dc0000001dc0000001dc0001dc1dc0000001dc)], .inr [(22,0x1dc1dc0001dc1dc0000001dc1dc0000001dc0000001dc0001dc1dc1dc0001dc1dc)], .inr [(19,0x1dc1dc0001dc0000001dc1dc0000001dc0001dc0001dc0001dc0001dc)], .inr [(20,0x1dc1dc0001dc0000001dc1dc0000001dc0001dc0001dc0001dc0001dc1dc)], .inl 463, .inl 463, .inr [(18,0x1dc0001dc1dc0000001dc1dc0001dc0000001dc0001dc1dc0001dc)], .inr [(18,0x1dc0001dc1dc0000001dc1dc0001dc0000001dc0001dc1dc0001dc)], .inl 463, .inr [(15,0x1dc0000001dc1dc0000001dc1dc0000001dc0000001dc)], .inl 463, .inl 463, .inr [(13,0x1dc0001dc1dc0001dc1dc0000001dc0000001dc)], .inr [(13,0x1dc0001dc1dc0001dc1dc0000001dc0000001dc)], .inl 463, .inr [(7,0x1dc1dc0001dc0001dc000)], .inr [(8,0x1dc1dc0001dc0001dc0001dc)], .inl 463, .inr [(7,0x1dc0001dc1dc0001dc1dc)], .inr [(7,0x1dc0001dc1dc0001dc1dc)], .inl 463, .inl 463, .inr [(4,0x1dc0001dc1dc)], .inr [(4,0x1dc0001dc1dc)], .inl 463, .inl 463, .inl 463, .inr [], .inl 463, .inl 463],
  .inr [.inl 463, .inr [(33,0x1dc1dc0000001dc1dc0000001dc1dc0001dc0000001dc0000001dc1dc1dc0001dc0001dc0000000000000000000001dc000)], .inl 463, .inr [(25,0x1dc1dc0000001dc0000001dc1dc0001dc0000001dc0000001dc1dc0001dc0000000000001dc)], .inl 463, .inr [(24,0x1dc1dc0000001dc0000001dc1dc0001dc0000001dc0000001dc1dc0001dc1dc000000000)], .inl 463, .inl 463, .inr [(21,0x1dc1dc0001dc1dc0000001dc1dc0001dc0000001dc0001dc1dc0000001dc000)], .inr [(21,0x1dc1dc0001dc1dc0000001dc1dc0001dc0000001dc0001dc1dc1dc0001dc1dc)], .inr [(19,0x1dc1dc0001dc0000001dc1dc0001dc0001dc0001dc0001dc0000001dc)], .inr [(20,0x1dc1dc0001dc0000001dc1dc0001dc0001dc0001dc0001dc0001dc0001dc)], .inl 463, .inr [(19,0x1dc0000001dc1dc0000001dc1dc0001dc0000001dc0000001dc1dc1dc)], .inl 463, .inr [(17,0x1dc0001dc1dc0000001dc1dc1dc0000001dc0001dc1dc0001dc)], .inl 463, .inr [(14,0x1dc0000001dc1dc0000001dc1dc0001dc0000001dc)], .inl 463, .inl 463, .inr [(12,0x1dc0001dc1dc0001dc1dc0001dc0000001dc)], .inr [(12,0x1dc0001dc1dc0001dc1dc0001dc0000001dc)], .inl 463, .inr [(7,0x1dc1dc0001dc0001dc000)], .inr [(8,0x1dc1dc0001dc0001dc0001dc)], .inl 463, .inl 463, .inl 463, .inl 463, .inr [(4,0x1dc0001dc1dc)], .inr [(4,0x1dc0001dc1dc)], .inl 463, .inl 463, .inl 463, .inr [], .inl 463, .inl 463]])
private def part1 : List Nat × StartCommands :=
  ([4866, 4868, 4880, 4928, 5132, 5138],[.inl 463,
  .inr [.inr [(27,0x1dc1dc0000001dc0000001dc1dc0000001dc0000001dc0000001dc1dc0000001dc0000000000001dc)], .inl 463, .inr [(26,0x1dc1dc0000001dc0000001dc1dc0000001dc0000001dc0000001dc1dc0000001dc1dc000000000)], .inl 463, .inl 463, .inr [(21,0x1dc1dc0001dc1dc0000001dc1dc0000001dc0000001dc0001dc1dc0001dc000)], .inr [(22,0x1dc1dc0001dc1dc0000001dc1dc0000001dc0000001dc0001dc1dc1dc0001dc1dc)], .inr [(19,0x1dc1dc0001dc0000001dc1dc0000001dc0001dc0001dc1dc0000001dc)], .inr [(20,0x1dc1dc0001dc0000001dc1dc0000001dc0001dc0001dc1dc0001dc0001dc)], .inl 463, .inr [(20,0x1dc0000001dc1dc0000001dc1dc0000001dc0000001dc0000001dc1dc1dc)], .inl 463, .inl 463, .inr [(17,0x1dc0001dc1dc0000001dc1dc0001dc0000001dc0001dc1dc1dc)], .inl 463, .inl 463, .inl 463, .inr [(13,0x1dc0001dc1dc0001dc1dc0000001dc0000001dc)], .inr [(13,0x1dc0001dc1dc0001dc1dc0000001dc0000001dc)], .inl 463, .inr [(7,0x1dc1dc0001dc0001dc000)], .inr [(8,0x1dc1dc0001dc0001dc0001dc)], .inl 463, .inl 463, .inr [(7,0x1dc0001dc1dc0001dc1dc)], .inl 463, .inl 463, .inr [(4,0x1dc0001dc1dc)], .inr [(4,0x1dc0001dc1dc)], .inl 463, .inl 463, .inl 463, .inr [], .inl 463, .inl 463],
  .inl 463,
  .inr [.inr [(25,0x1dc1dc0000001dc0001dc1dc0000001dc0000001dc0001dc1dc0000001dc0000000000001dc)], .inl 463, .inr [(24,0x1dc1dc0000001dc0001dc1dc0000001dc0000001dc0001dc1dc0000001dc1dc000000000)], .inl 463, .inl 463, .inr [(21,0x1dc1dc0001dc1dc0001dc1dc0000001dc0000001dc0001dc1dc0000001dc000)], .inr [(21,0x1dc1dc0001dc1dc0001dc1dc0000001dc0000001dc0001dc1dc1dc0001dc1dc)], .inr [(19,0x1dc1dc0001dc0001dc1dc0000001dc0001dc0001dc0001dc0000001dc)], .inr [(20,0x1dc1dc0001dc0001dc1dc0000001dc0001dc0001dc0001dc0001dc0001dc)], .inl 463, .inr [(18,0x1dc0000001dc1dc0001dc1dc0000001dc0000001dc0001dc1dc1dc)], .inl 463, .inl 463, .inr [(17,0x1dc1dc1dc1dc1dc1dc1dc1dc1dc0000001dc0001dc1dc0001dc)], .inl 463, .inr [(14,0x1dc0000001dc1dc0001dc1dc0000001dc0000001dc)], .inl 463, .inl 463, .inr [(12,0x1dc0001dc1dc1dc1dc0000001dc0000001dc)], .inl 463, .inr [(7,0x1dc1dc0001dc0001dc000)], .inr [(8,0x1dc1dc0001dc0001dc0001dc)], .inl 463, .inl 463, .inr [(7,0x1dc0001dc1dc1dc1dc1dc)], .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inr [], .inl 463, .inl 463],
  .inr [.inl 463, .inl 463, .inl 463, .inr [(17,0x1dc1dc0001dc0000001dc1dc0000001dc0000001dc0001dc000)], .inr [(16,0x1dc1dc0000000001dc1dc0000001dc0001dc0001dc0001dc)], .inl 463, .inl 463, .inr [(15,0x1dc0001dc0000001dc1dc0001dc0000001dc0001dc1dc)], .inl 463, .inl 463, .inl 463, .inr [(12,0x1dc0001dc0001dc1dc0000001dc0000001dc)], .inl 463, .inr [(7,0x1dc1dc0001dc0001dc000)], .inr [(7,0x1dc1dc0000001dc0001dc)], .inl 463, .inl 463, .inr [(6,0x1dc0001dc0001dc1dc)], .inl 463, .inl 463, .inl 463, .inr [(3,0x1dc0001dc)], .inl 463, .inl 463, .inr [], .inl 463, .inl 463],
  .inl 463])
private def part2 : List Nat × StartCommands :=
  ([5140, 5154, 5168, 5186, 5188, 5192],[.inr [.inl 463, .inr [(18,0x1dc1dc0001dc0000001dc1dc0000001dc0000001dc0001dc0001dc)], .inr [(16,0x1dc1dc0000000001dc1dc0000001dc0001dc1dc1dc0001dc)], .inl 463, .inl 463, .inl 463, .inr [(15,0x1dc0001dc0000001dc1dc0001dc0000001dc0001dc1dc)], .inl 463, .inl 463, .inl 463, .inr [(12,0x1dc0001dc1dc1dc1dc0001dc1dc0000001dc)], .inl 463, .inl 463, .inr [(8,0x1dc1dc0001dc0001dc0001dc)], .inl 463, .inl 463, .inr [(6,0x1dc0001dc0001dc1dc)], .inl 463, .inl 463, .inl 463, .inr [(3,0x1dc0001dc)], .inl 463, .inl 463, .inr [], .inl 463, .inl 463],
  .inl 463,
  .inl 463,
  .inr [.inr [(17,0x1dc0001dc1dc0000001dc1dc0000001dc0000001dc0001dc1dc)], .inl 463, .inl 463, .inr [(14,0x1dc0001dc1dc0000001dc1dc0000001dc0000001dc)], .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463],
  .inr [.inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inr [(7,0x1dc0001dc1dc0001dc1dc)], .inl 463, .inl 463, .inl 463, .inr [(4,0x1dc0001dc1dc)], .inl 463, .inl 463, .inl 463, .inl 463, .inl 463],
  .inr [.inl 463, .inr [(15,0x1dc0001dc0000001dc1dc0000001dc0001dc0001dc1dc)], .inl 463, .inl 463, .inr [(12,0x1dc0001dc0000001dc1dc0000001dc0001dc)], .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463]])
private def part3 : List Nat × StartCommands :=
  ([5200, 5250, 5252, 5256, 5280, 5312],[.inr [.inl 463, .inr [(15,0x1dc0001dc0000001dc1dc0000001dc0001dc0001dc1dc)], .inl 463, .inl 463, .inl 463, .inr [(12,0x1dc0001dc0000001dc1dc0000001dc0001dc)], .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463],
  .inl 463,
  .inr [.inl 463, .inl 463, .inl 463, .inl 463, .inr [(12,0x1dc1dc0001dc1dc0000001dc0000001dc)], .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inr [(7,0x1dc0001dc1dc0001dc1dc)], .inl 463, .inl 463, .inl 463, .inr [(3,0x1dc1dc)], .inl 463, .inl 463, .inl 463, .inl 463, .inl 463],
  .inl 463,
  .inl 463,
  .inr [.inl 463, .inr [(12,0x1dc1dc0000001dc1dc0001dc0000001dc)], .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463]])
private def part4 : List Nat × StartCommands :=
  ([5378, 5380, 5384, 5392, 5408, 5440],[.inl 463,
  .inr [.inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inr [(4,0x1dc0001dc1dc)], .inl 463, .inl 463, .inl 463, .inl 463, .inl 463],
  .inl 463,
  .inl 463,
  .inl 463,
  .inr [.inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463]])
private def part5 : List Nat × StartCommands :=
  ([6192, 6216, 6224, 6280, 6304, 6336],[.inl 463,
  .inl 463,
  .inl 463,
  .inl 463,
  .inl 463,
  .inl 463])
private def part6 : List Nat × StartCommands :=
  ([6408, 6416, 6432, 6464, 7176, 7184],[.inl 463,
  .inl 463,
  .inl 463,
  .inl 463,
  .inl 463,
  .inl 463])
private def part7 : List Nat × StartCommands :=
  ([7200, 7232, 7296, 7424],[.inl 463,
  .inl 463,
  .inl 463,
  .inl 463])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check0 : checkPackedFirst [10, 36, 144, 2560, 4648] tables part0 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check1 : checkPackedFirst [10, 36, 144, 2560, 4648] tables part1 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check2 : checkPackedFirst [10, 36, 144, 2560, 4648] tables part2 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check3 : checkPackedFirst [10, 36, 144, 2560, 4648] tables part3 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check4 : checkPackedFirst [10, 36, 144, 2560, 4648] tables part4 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check5 : checkPackedFirst [10, 36, 144, 2560, 4648] tables part5 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check6 : checkPackedFirst [10, 36, 144, 2560, 4648] tables part6 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check7 : checkPackedFirst [10, 36, 144, 2560, 4648] tables part7 = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec 0 3 [10, 36, 144, 2560, 4648] := by
  rw [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec]
  refine verified_parts [10, 36, 144, 2560, 4648] tables [part0, part1, part2, part3, part4, part5, part6, part7] (by decide +kernel) (by decide +kernel) ?_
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

end E19InsideThirteenFourCheckedPart318

open OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5

namespace E19InsideThirteenFourCheckedPart335

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.Palette := []

private def part0 : List Nat × StartCommands :=
  ([5250, 5252, 5256, 5280, 5378, 5380],[.inl 463,
  .inr [.inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inr [(6,0x1dc1dc1dc1dc1dc1dc)], .inl 463, .inl 463, .inl 463, .inr [(2,0x1dc1dc)], .inl 463, .inl 463, .inl 463],
  .inl 463,
  .inl 463,
  .inl 463,
  .inr [.inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inr [(3,0x1dc1dc1dc)], .inl 463, .inl 463, .inl 463]])
private def part1 : List Nat × StartCommands :=
  ([5384, 5408, 6184, 6192, 6216, 6280],[.inl 463,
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
  ([7176, 7200, 7296, 7424],[.inl 463,
  .inl 463,
  .inl 463,
  .inl 463])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check0 : checkPackedFirst [10, 36, 144, 2560, 5200] tables part0 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check1 : checkPackedFirst [10, 36, 144, 2560, 5200] tables part1 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check2 : checkPackedFirst [10, 36, 144, 2560, 5200] tables part2 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check3 : checkPackedFirst [10, 36, 144, 2560, 5200] tables part3 = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec 0 3 [10, 36, 144, 2560, 5200] := by
  rw [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec]
  refine verified_parts [10, 36, 144, 2560, 5200] tables [part0, part1, part2, part3] (by decide +kernel) (by decide +kernel) ?_
  intro part hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact check0
  · exact check1
  · exact check2
  · exact check3

end E19InsideThirteenFourCheckedPart335

open OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5

namespace E19InsideThirteenFourCheckedPart338

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.Palette := []

private def part0 : List Nat × StartCommands :=
  ([6184, 6192, 6216, 6224, 6280, 6304],[.inl 463,
  .inl 463,
  .inl 463,
  .inl 463,
  .inl 463,
  .inl 463])
private def part1 : List Nat × StartCommands :=
  ([6336, 6408, 6416, 6432, 6464, 7176],[.inl 463,
  .inl 463,
  .inl 463,
  .inl 463,
  .inr [.inl 463, .inl 463, .inl 463, .inl 463],
  .inl 463])
private def part2 : List Nat × StartCommands :=
  ([7184, 7200, 7232, 7296],[.inl 463,
  .inl 463,
  .inl 463,
  .inl 463])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check0 : checkPackedFirst [10, 36, 144, 2560, 5380] tables part0 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check1 : checkPackedFirst [10, 36, 144, 2560, 5380] tables part1 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check2 : checkPackedFirst [10, 36, 144, 2560, 5380] tables part2 = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec 0 3 [10, 36, 144, 2560, 5380] := by
  rw [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec]
  refine verified_parts [10, 36, 144, 2560, 5380] tables [part0, part1, part2] (by decide +kernel) (by decide +kernel) ?_
  intro part hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl
  · exact check0
  · exact check1
  · exact check2

end E19InsideThirteenFourCheckedPart338

open OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5

namespace E19InsideThirteenFourCheckedPart358

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.Palette := [(48387421673472, [(30,0x1014801005100401420800504041124002048800812100204822001141110442002109100042200110480042a00040a100102824000890804222010084a0001500410509000128240049040011220002a01000a482002880800940800248100052), (14,0x803100200c100502a00020a401402840500a080082500010920800244008090881022810008900012220010540)]),
(57851635303811, [(30,0x9482000510001142100048810012120004500009108008424024108a00041480210480082880008a10200282001094010024201008a080022408008500201508000508010124800048808011280002a00200a41000288a000940010248008052), (15,0x8d000803200800c400202a02000a40a002880010a1000a250000492000224200208a020022404008880102140100540)]),
(67674114642948, [(30,0x414102004904201220002482010114080044200810a000442400810880044140040a820002888200a12000282022094200824201208a0010224020088800821400a08480801500180508204128800049004012204004480800a20040250008052), (14,0x1023100020c200023040002c080012882024a1020825001408a0800224040088880421402005200049440280508)]),
(90942875928069, [(30,0x100144000450840014100204900081220040482010114000844203010a008042402010890004140008a800082881000a10004282008090810822402008500a0212080054020214200404a0010124400848802411400204484080a40800288100094), (13,0x80d00000b200002c40000b080004c080012a00400a40040288040094002024801809080042240040850)]),
(28043244841224, [(30,0x42022201008504001440008508010141100050210412802004900021220040484001114020044200410880024128000a100402820100908022228080089100221442008481001500200508100128040049040012204004501000a20800250100092), (13,0x20c400083081000a808002900400a200202840400a080602500140920240a4401009082102281010890)]),
(46408247348106, [(30,0x2141000450200092800204880011208002428080109000442210410504084124000a800402900008a20004284040094201024200408a1004224410088a000212100850a000128030048808011404002a04000a4100028a0000940100248010052), (15,0x200c808003102000c108023020040a20004a84000494001024800809100202420042890000a1401005400401480200510)]),
(53101560924686, [(30,0xa14802004a00021240010482010114000242840010510104120040a808002904000a11000282008094000824200408a00042242000850080212004054000414240004a0004122800045040011208002a00020a408002880100940200248200052), (12,0x2803402800c800103101000c102023021004a800202880040a10800282200094048024200848a0)]),
(41825375182352, [(30,0x1001212000450004110a004428000909000442210010510002a00800a201002840040a08500250100090808022802008900802220010850004212200054020014210004a0040122010045000211280002a10000a410002880800941200248002052), (20,0x13400100c400403040008c08100a90020492000224404049081802280400890010222008054000094802005100201420080504020140a0004a02801242000488)]),
(2913565117202, [(30,0x40141001050202012210404840201140800428200109000242200810482002a02000a400802882000a1008025008009084002220800850200212020054040014200404a0020122400045080011201002a00100a408102884000940400248200052), (14,0x13400008c400013080020c104002880002a100402820210940008248020091000224200088901002220080520)]),
(29464047134868, [(30,0x1002820020920000a4400208a02002240202888008214000454000114800025100009410800488004120808044280010a040042200090504004120200a801002880400a1080025008009080042280200888020124004048800211420004480200a4), (4,0xb400800c080802a01800a40)]),
(83610131634329, [(30,0x182220002850004150002051040814200205048001408100490400122021044200110a040042200810508102a01000a400402880040a08040250800090800822401008881001420140490010122008045010011201002a00080a22000248040052), (9,0x400d000483200010c400042a00080a400102880080a0800424810008a0)]),
(36138127119770, [(29,0x20d002003200004c108003020040a800082880040a100102820800940002224008085000215000205020101240040484010120800845004010a04004240201088004414008088800821402004900040a800082904000a20008248002052)]),
(58873979147680, [(26,0x13040400a40004284004094004024200088a004022220208500021480200510408128080048804012120004820041108020424080104a0002a00200a40020288004094200022800088904001240008450020112)]),
(68277955123489, [(19,0x800c802003020200a4000128204029100102420008508004140900048420012080204421001090c00414040104810028200088880102140080540002124)]),
(5210509152804, [(30,0x802420200888100214002054000814404004a0080124080048802012100024821001108100428004104a0002880020a10200282004094000424200108a01002240010850010128040048a00011404004480800a810002904000a20040250080052), (7,0x6c200013020008a802002900100a200402840800a08)]),
(54806513588393, [(27,0x10c200803040200c088002a00008a08002244040085000115000205100011420010484002110900042404010504004120400a8008029000208a0002224000888820021220004a002012400204480080a40008248200052)]),
(12977822846386, [(16,0x1320000c910040228100054008014200104a0020122010048280011404004240080a4100028800108880801500080490008052)]),
(21796365566771, [(20,0xb400200c200083021000a80c00290000891004021408005020401280080490002120804044200110500022a00200a40010222400054008012880002a00020a4)]),
(46020071299896, [(8,0x4003080004a0800214204004a0400105000822204004908000a8)]),
(45645306153145, [(8,0x2003200800a40100250080050840011404004244000a80020290)]),
(13311457665984, [(6,0xb200200c2080022401005400401480020442)]),
(22129836021954, [(3,0x40c084001280040124)]),
(54686273015878, [(3,0x108500101480080490)]),
(31594603137995, [(3,0x20c08000a442000450)]),
(14960546032221, [(4,0x1003200080a080802500002502)]),
(68273491035617, [(3,0x800d001001280004124)])]

private def part0 : List Nat × StartCommands :=
  ([4178, 4242, 4244, 4258, 4260, 4264],[.inr [.inr [(40,0x18c000000000000000000000000000000000000000000000000000000000000000000000), (1,0x0)], .inr [(39,0x18c000000000000000000000000000000000000000000000000000000000000000)], .inr [(39,0x18c000000000000000000000000000000000000000000000000000000000000000)], .inr [(37,0x0)], .inr [(40,0x18c000000000000000000000000000000000000000000000000000000000000000000)], .inr [(38,0x18c000000000000000000000000000000000000000000000000000000000000)], .inr [(38,0x18c000000000000000000000000000000000000000000000000000000000000)], .inr [(36,0x0)], .inr [(37,0x18c000000000000000000000000000000000000000000000000000000000)], .inr [(35,0x18c000000000000000000000000000000000000000000000000000)], .inr [(35,0x18c000000000000000000000000000000000000000000000000000)], .inr [(33,0x0)], .inr [(32,0x18c000000000000000000000000000000000000000000)], .inr [(32,0x18c000000000000000000000000000000000000000000)], .inr [(30,0x18c000000000000000000000000000000000000000000)], .inr [(30,0x18c000000000000000000000000000000000000000000)], .inr [(30,0x18c000000000000000000000000000000000000000000)], .inr [(27,0x18c000000000000000000000000000)], .inr [(25,0x18c000000000000000000000)], .inr [(25,0x18c000000000000000000000)], .inr [(23,0x0)], .inr [(23,0x18c000000000000000)], .inr [(23,0x18c000000000000000)], .inr [(21,0x18c000000000000000)], .inr [(21,0x18c000000000000000)], .inr [(21,0x18c000000000000000)], .inr [(18,0x18c)], .inr [(18,0x18c)], .inr [(16,0x18c)], .inr [(16,0x18c)], .inr [(16,0x18c)], .inr [(16,0x18c)], .inl 383, .inr [(10,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(40,0x18c000000000000000000000000000000000000000000000000000000000000000000000), (1,0x0)], .inr [(39,0x0)], .inr [(40,0x18c000000000000000000000000000000000000000000000000000000000000000000000), (1,0x0)], .inr [(39,0x18c000000000000000000000000000000000000000000000000000000000000000)], .inr [(40,0x18c000000000000000000000000000000000000000000000000000000000000000000)], .inr [(38,0x0)], .inr [(38,0x18c000000000000000000000000000000000000000000000000000000000000)], .inr [(36,0x18c000000000000000000000000000000000000000000000000000000000000)], .inr [(37,0x18c000000000000000000000000000000000000000000000000000000000)], .inr [(35,0x18c000000000000000000000000000000000000000000000000000)], .inr [(35,0x18c000000000000000000000000000000000000000000000000000)], .inr [(33,0x0)], .inr [(35,0x18c000000000000000000000000000000000000000000000000000)], .inr [(33,0x18c000000000000000000000000000000000000000000000000000)], .inr [(32,0x18c000000000000000000000000000000000000000000)], .inr [(30,0x18c000000000000000000000000000000000000000000)], .inr [(30,0x18c000000000000000000000000000000000000000000)], .inr [(27,0x18c000000000000000000000000000)], .inr [(25,0x18c000000000000000000000)], .inr [(25,0x18c000000000000000000000)], .inr [(23,0x0)], .inr [(25,0x18c000000000000000000000)], .inr [(23,0x18c000000000000000000000)], .inr [(23,0x18c000000000000000)], .inr [(21,0x18c000000000000000)], .inr [(21,0x18c000000000000000)], .inr [(18,0x18c)], .inr [(18,0x18c)], .inr [(16,0x18c)], .inr [(16,0x18c)], .inr [(16,0x18c)], .inr [(16,0x18c)], .inl 383, .inr [(11,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(40,0x18c000000000000000000000000000000000000000000000000000000000000000000000), (1,0x0)], .inr [(39,0x0)], .inr [(40,0x18c000000000000000000000000000000000000000000000000000000000000000000)], .inr [(39,0x18c000000000000000000000000000000000000000000000000000000000000000)], .inr [(40,0x18c000000000000000000000000000000000000000000000000000000000000000000)], .inr [(38,0x0)], .inr [(38,0x18c000000000000000000000000000000000000000000000000000000000000)], .inr [(36,0x18c000000000000000000000000000000000000000000000000000000000000)], .inr [(36,0x18c000000000000000000000000000000000000000000000000000000)], .inr [(34,0x18c000000000000000000000000000000000000000000000000)], .inr [(36,0x18c000000000000000000000000000000000000000000000000000000)], .inr [(33,0x0)], .inr [(34,0x18c000000000000000000000000000000000000000000000000)], .inr [(33,0x18c000000000000000000000000000000000000000000000000000)], .inr [(32,0x18c000000000000000000000000000000000000000000)], .inr [(30,0x18c000000000000000000000000000000000000000000)], .inr [(30,0x18c000000000000000000000000000000000000000000)], .inr [(26,0x18c000000000000000000000000)], .inr [(24,0x18c000000000000000000)], .inr [(26,0x18c000000000000000000000000)], .inr [(23,0x0)], .inr [(24,0x18c000000000000000000)], .inr [(23,0x18c000000000000000000000)], .inr [(23,0x18c000000000000000)], .inr [(21,0x18c000000000000000)], .inr [(21,0x18c000000000000000)], .inr [(18,0x18c)], .inr [(18,0x18c)], .inr [(16,0x18c)], .inr [(16,0x18c)], .inr [(16,0x18c)], .inr [(16,0x18c)], .inl 383, .inr [(11,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(40,0x18c000000000000000000000000000000000000000000000000000000000000000000)], .inr [(40,0x18c000000000000000000000000000000000000000000000000000000000000000000)], .inr [(40,0x18c000000000000000000000000000000000000000000000000000000000000000000)], .inr [(38,0x0)], .inr [(38,0x18c000000000000000000000000000000000000000000000000000000000000)], .inr [(36,0x18c000000000000000000000000000000000000000000000000000000000000)], .inr [(36,0x18c000000000000000000000000000000000000000000000000000000)], .inr [(35,0x18c000000000000000000000000000000000000000000000000000)], .inr [(36,0x18c000000000000000000000000000000000000000000000000000000)], .inr [(34,0x0)], .inr [(35,0x18c000000000000000000000000000000000000000000000000000)], .inr [(32,0x18c000000000000000000000000000000000000000000000000)], .inr [(32,0x18c000000000000000000000000000000000000000000)], .inr [(30,0x18c000000000000000000000000000000000000000000)], .inr [(30,0x18c000000000000000000000000000000000000000000)], .inr [(26,0x18c000000000000000000000000)], .inr [(25,0x18c000000000000000000000)], .inr [(26,0x18c000000000000000000000000)], .inr [(24,0x0)], .inr [(25,0x18c000000000000000000000)], .inr [(22,0x18c000000000000000000)], .inr [(23,0x18c000000000000000)], .inr [(21,0x18c000000000000000)], .inr [(21,0x18c000000000000000)], .inr [(18,0x18c)], .inr [(18,0x18c)], .inr [(16,0x18c)], .inr [(16,0x18c)], .inr [(16,0x18c)], .inr [(16,0x18c)], .inl 383, .inr [(10,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(39,0x18c000000000000000000000000000000000000000000000000000000000000000)], .inr [(40,0x18c000000000000000000000000000000000000000000000000000000000000000000000), (1,0x0)], .inr [(39,0x18c000000000000000000000000000000000000000000000000000000000000000)], .inr [(38,0x0)], .inr [(38,0x18c000000000000000000000000000000000000000000000000000000000000)], .inr [(36,0x18c000000000000000000000000000000000000000000000000000000000000)], .inr [(34,0x18c000000000000000000000000000000000000000000000000)], .inr [(37,0x18c000000000000000000000000000000000000000000000000000000000)], .inr [(35,0x18c000000000000000000000000000000000000000000000000000)], .inr [(34,0x0)], .inr [(34,0x18c000000000000000000000000000000000000000000000000)], .inr [(32,0x18c000000000000000000000000000000000000000000000000)], .inr [(32,0x18c000000000000000000000000000000000000000000)], .inr [(30,0x18c000000000000000000000000000000000000000000)], .inr [(30,0x18c000000000000000000000000000000000000000000)], .inr [(24,0x18c000000000000000000)], .inr [(27,0x18c000000000000000000000000000)], .inr [(25,0x18c000000000000000000000)], .inr [(24,0x0)], .inr [(24,0x18c000000000000000000)], .inr [(22,0x18c000000000000000000)], .inr [(23,0x18c000000000000000)], .inr [(21,0x18c000000000000000)], .inr [(21,0x18c000000000000000)], .inr [(18,0x18c)], .inr [(18,0x18c)], .inr [(16,0x18c)], .inr [(16,0x18c)], .inr [(16,0x18c)], .inr [(16,0x18c)], .inl 383, .inr [(10,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(37,0x0)], .inr [(38,0x0)], .inr [(37,0x0)], .inr [(38,0x0)], .inr [(36,0x0)], .inr [(34,0x0)], .inr [(32,0x0)], .inr [(33,0x0)], .inr [(33,0x0)], .inr [(34,0x0)], .inr [(32,0x0)], .inr [(30,0x0)], .inr [(30,0x0)], .inr [(30,0x0)], .inr [(28,0x0)], .inr [(22,0x0)], .inr [(23,0x0)], .inr [(23,0x0)], .inr [(24,0x0)], .inr [(22,0x0)], .inr [(20,0x0)], .inr [(21,0x0)], .inr [(21,0x0)], .inr [(19,0x0)], .inr [(16,0x0)], .inr [(16,0x0)], .inr [(14,0x0)], .inr [(14,0x0)], .inr [(14,0x0)], .inr [(14,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []]])
private def part1 : List Nat × StartCommands :=
  ([4370, 4372, 4386, 4388, 4392, 4418],[.inr [.inr [(40,0x18c000000000000000000000000000000000000000000000000000000000000000000)], .inr [(38,0x0)], .inr [(38,0x18c000000000000000000000000000000000000000000000000000000000000)], .inr [(36,0x18c000000000000000000000000000000000000000000000000000000)], .inr [(37,0x18c000000000000000000000000000000000000000000000000000000000)], .inr [(35,0x0)], .inr [(36,0x18c000000000000000000000000000000000000000000000000000000)], .inr [(34,0x18c000000000000000000000000000000000000000000000000000000)], .inr [(32,0x18c000000000000000000000000000000000000000000)], .inr [(32,0x18c000000000000000000000000000000000000000000)], .inr [(30,0x18c000000000000000000000000000000000000000000)], .inr [(30,0x18c000000000000000000000000000000000000000000)], .inr [(30,0x18c000000000000000000000000000000000000000000)], .inr [(27,0x18c000000000000000000000000000)], .inr [(25,0x18c000000000000000000000)], .inr [(25,0x18c000000000000000000000)], .inr [(23,0x0)], .inr [(25,0x18c000000000000000000000)], .inr [(23,0x18c000000000000000000000)], .inr [(22,0x18c000000000000)], .inr [(21,0x18c000000000)], .inr [(19,0x18c000000000)], .inr [(20,0x18c000000000000)], .inr [(19,0x18c000000000)], .inr [(18,0x18c)], .inr [(16,0x18c)], .inr [(16,0x18c)], .inr [(16,0x18c)], .inl 383, .inr [(11,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(40,0x18c000000000000000000000000000000000000000000000000000000000000000000)], .inr [(39,0x0)], .inr [(40,0x18c000000000000000000000000000000000000000000000000000000000000000000)], .inr [(37,0x18c000000000000000000000000000000000000000000000000000000000)], .inr [(36,0x18c000000000000000000000000000000000000000000000000000000)], .inr [(37,0x18c000000000000000000000000000000000000000000000000000000000)], .inr [(35,0x0)], .inr [(36,0x18c000000000000000000000000000000000000000000000000000000)], .inr [(34,0x18c000000000000000000000000000000000000000000000000000000)], .inr [(32,0x18c000000000000000000000000000000000000000000)], .inr [(32,0x18c000000000000000000000000000000000000000000)], .inr [(30,0x18c000000000000000000000000000000000000000000)], .inr [(30,0x18c000000000000000000000000000000000000000000)], .inr [(30,0x18c000000000000000000000000000000000000000000)], .inr [(26,0x18c000000000000000000000000)], .inr [(24,0x18c000000000000000000)], .inr [(26,0x18c000000000000000000000000)], .inr [(23,0x0)], .inr [(24,0x18c000000000000000000)], .inr [(23,0x18c000000000000000000000)], .inr [(21,0x18c000000000)], .inr [(22,0x18c000000000000)], .inr [(19,0x18c000000000)], .inr [(20,0x18c000000000000)], .inr [(19,0x18c000000000)], .inr [(18,0x18c)], .inr [(16,0x18c)], .inr [(16,0x18c)], .inr [(16,0x18c)], .inl 383, .inr [(11,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(38,0x18c000000000000000000000000000000000000000000000000000000000000000000)], .inr [(37,0x18c000000000000000000000000000000000000000000000000000000000)], .inr [(37,0x18c000000000000000000000000000000000000000000000000000000000)], .inr [(37,0x18c000000000000000000000000000000000000000000000000000000000)], .inr [(35,0x0)], .inr [(36,0x18c000000000000000000000000000000000000000000000000000000)], .inr [(34,0x18c000000000000000000000000000000000000000000000000000000)], .inr [(32,0x18c000000000000000000000000000000000000000000)], .inr [(32,0x18c000000000000000000000000000000000000000000)], .inr [(30,0x18c000000000000000000000000000000000000000000)], .inr [(30,0x18c000000000000000000000000000000000000000000)], .inr [(30,0x18c000000000000000000000000000000000000000000)], .inr [(26,0x18c000000000000000000000000)], .inr [(25,0x18c000000000000000000000)], .inr [(26,0x18c000000000000000000000000)], .inr [(24,0x0)], .inr [(25,0x18c000000000000000000000)], .inr [(22,0x18c000000000000000000)], .inr [(22,0x18c000000000000)], .inr [(21,0x18c000000000)], .inr [(19,0x18c000000000)], .inr [(19,0x18c000000000)], .inr [(20,0x18c000000000000)], .inr [(18,0x18c)], .inr [(16,0x18c)], .inr [(16,0x18c)], .inr [(16,0x18c)], .inl 383, .inr [(10,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(40,0x18c000000000000000000000000000000000000000000000000000000000000000000)], .inr [(38,0x18c000000000000000000000000000000000000000000000000000000000000000000)], .inr [(36,0x18c000000000000000000000000000000000000000000000000000000)], .inr [(38,0x18c000000000000000000000000000000000000000000000000000000000000)], .inr [(36,0x18c000000000000000000000000000000000000000000000000000000)], .inr [(35,0x0)], .inr [(36,0x18c000000000000000000000000000000000000000000000000000000)], .inr [(34,0x18c000000000000000000000000000000000000000000000000000000)], .inr [(32,0x18c000000000000000000000000000000000000000000)], .inr [(32,0x18c000000000000000000000000000000000000000000)], .inr [(30,0x18c000000000000000000000000000000000000000000)], .inr [(30,0x18c000000000000000000000000000000000000000000)], .inr [(30,0x18c000000000000000000000000000000000000000000)], .inr [(24,0x18c000000000000000000)], .inr [(27,0x18c000000000000000000000000000)], .inr [(25,0x18c000000000000000000000)], .inr [(24,0x0)], .inr [(24,0x18c000000000000000000)], .inr [(22,0x18c000000000000000000)], .inr [(21,0x18c000000000)], .inr [(22,0x18c000000000000)], .inr [(19,0x18c000000000)], .inr [(19,0x18c000000000)], .inr [(20,0x18c000000000000)], .inr [(18,0x18c)], .inr [(16,0x18c)], .inr [(16,0x18c)], .inr [(16,0x18c)], .inl 383, .inr [(10,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(38,0x0)], .inr [(36,0x0)], .inr [(34,0x0)], .inr [(35,0x0)], .inr [(34,0x0)], .inr [(35,0x0)], .inr [(34,0x0)], .inr [(32,0x0)], .inr [(30,0x0)], .inr [(30,0x0)], .inr [(28,0x0)], .inr [(28,0x0)], .inr [(28,0x0)], .inr [(22,0x0)], .inr [(23,0x0)], .inr [(23,0x0)], .inr [(24,0x0)], .inr [(22,0x0)], .inr [(20,0x0)], .inr [(19,0x0)], .inr [(19,0x0)], .inr [(18,0x0)], .inr [(17,0x0)], .inr [(18,0x0)], .inr [(16,0x0)], .inr [(16,0x0)], .inr [(14,0x0)], .inr [(14,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(37,0x18c000000000000000000000000000000000000000000000000000000000)], .inr [(37,0x18c000000000000000000000000000000000000000000000000000000000)], .inr [(36,0x18c000000000000000000000000000000000000000000000000000000)], .inr [(36,0x18c000000000000000000000000000000000000000000000000000000)], .inr [(34,0x0)], .inr [(34,0x18c000000000000000000000000000000000000000000000000000000)], .inr [(32,0x18c000000000000000000000000000000000000000000)], .inr [(32,0x18c000000000000000000000000000000000000000000)], .inr [(30,0x18c000000000000000000000000000000000000000000)], .inr [(30,0x18c000000000000000000000000000000000000000000)], .inr [(30,0x18c000000000000000000000000000000000000000000)], .inr [(26,0x18c000000000000000000000000)], .inr [(25,0x18c000000000000000000000)], .inr [(25,0x18c000000000000000000000)], .inr [(24,0x18c000000000000000000)], .inr [(22,0x0)], .inr [(23,0x18c000000000000000000000)], .inr [(22,0x18c000000000000)], .inr [(21,0x18c000000000)], .inr [(19,0x18c000000000)], .inr [(19,0x18c000000000)], .inr [(19,0x18c000000000)], .inr [(18,0x18c)], .inr [(16,0x18c)], .inr [(16,0x18c)], .inr [(16,0x18c)], .inl 383, .inr [(11,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []]])
private def part2 : List Nat × StartCommands :=
  ([4432, 4626, 4628, 4642, 4644, 4648],[.inr [.inr [(35,0x18c000000000000000000000000000000000000000000000000000000000)], .inr [(36,0x18c000000000000000000000000000000000000000000000000000000000000)], .inr [(33,0x18c000000000000000000000000000000000000000000000000000)], .inr [(34,0x18c000000000000000000000000000000000000000000000000000000)], .inr [(32,0x0)], .inr [(34,0x18c000000000000000000000000000000000000000000000000000000)], .inr [(30,0x18c000000000000000000000000000000000000000000)], .inr [(30,0x18c000000000000000000000000000000000000000000)], .inr [(28,0x18c000000000000000000000000000000000000000000)], .inr [(28,0x18c000000000000000000000000000000000000000000)], .inr [(28,0x18c000000000000000000000000000000000000000000)], .inr [(24,0x18c000000000000000000000000)], .inr [(25,0x18c000000000000000000000000000)], .inr [(21,0x18c000000000000000)], .inr [(22,0x18c000000000000000000)], .inr [(20,0x0)], .inr [(23,0x18c000000000000000000000)], .inr [(19,0x18c000000000)], .inr [(19,0x18c000000000)], .inr [(17,0x18c000000000)], .inr [(18,0x18c000000000000)], .inr [(17,0x18c000000000)], .inr [(16,0x18c)], .inr [(16,0x18c)], .inr [(14,0x18c)], .inr [(14,0x18c)], .inl 383, .inr [(8,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(35,0x18c000000000000000000000000000000000000000000000000000)], .inr [(33,0x0)], .inr [(34,0x18c000000000000000000000000000000000000000000000000)], .inr [(32,0x18c000000000000000000000000000000000000000000000000)], .inr [(32,0x18c000000000000000000000000000000000000000000000000)], .inr [(28,0x18c000000000000000000000000000000)], .inr [(26,0x18c000000000000000000000000)], .inr [(27,0x18c000000000000000000000000000)], .inr [(25,0x0)], .inr [(26,0x18c000000000000000000000000)], .inr [(24,0x18c000000000000000000000000)], .inr [(23,0x18c000000000000000)], .inr [(23,0x18c000000000000000)], .inr [(21,0x18c000000000000000)], .inr [(21,0x18c000000000000000)], .inr [(21,0x18c000000000000000)], .inr [(18,0x18c)], .inr [(18,0x18c)], .inr [(16,0x18c)], .inr [(16,0x18c)], .inr [(16,0x18c)], .inr [(16,0x18c)], .inl 383, .inr [(11,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(35,0x18c000000000000000000000000000000000000000000000000000)], .inr [(34,0x0)], .inr [(36,0x18c000000000000000000000000000000000000000000000000000000)], .inr [(34,0x18c000000000000000000000000000000000000000000000000)], .inr [(32,0x18c000000000000000000000000000000000000000000000000)], .inr [(32,0x18c000000000000000000000000000000000000000000000000)], .inr [(27,0x18c000000000000000000000000000)], .inr [(26,0x18c000000000000000000000000)], .inr [(27,0x18c000000000000000000000000000)], .inr [(25,0x0)], .inr [(26,0x18c000000000000000000000000)], .inr [(24,0x18c000000000000000000000000)], .inr [(23,0x18c000000000000000)], .inr [(23,0x18c000000000000000)], .inr [(21,0x18c000000000000000)], .inr [(21,0x18c000000000000000)], .inr [(21,0x18c000000000000000)], .inr [(18,0x18c)], .inr [(18,0x18c)], .inr [(16,0x18c)], .inr [(16,0x18c)], .inr [(16,0x18c)], .inr [(16,0x18c)], .inl 383, .inr [(11,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(34,0x18c000000000000000000000000000000000000000000000000000000)], .inr [(34,0x18c000000000000000000000000000000000000000000000000)], .inr [(32,0x18c000000000000000000000000000000000000000000000000)], .inr [(32,0x18c000000000000000000000000000000000000000000000000)], .inr [(27,0x18c000000000000000000000000000)], .inr [(27,0x18c000000000000000000000000000)], .inr [(27,0x18c000000000000000000000000000)], .inr [(25,0x0)], .inr [(26,0x18c000000000000000000000000)], .inr [(24,0x18c000000000000000000000000)], .inr [(23,0x18c000000000000000)], .inr [(23,0x18c000000000000000)], .inr [(21,0x18c000000000000000)], .inr [(21,0x18c000000000000000)], .inr [(21,0x18c000000000000000)], .inr [(18,0x18c)], .inr [(18,0x18c)], .inr [(16,0x18c)], .inr [(16,0x18c)], .inr [(16,0x18c)], .inr [(16,0x18c)], .inl 383, .inr [(10,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(36,0x18c000000000000000000000000000000000000000000000000000000)], .inr [(34,0x18c000000000000000000000000000000000000000000000000000000)], .inr [(34,0x18c000000000000000000000000000000000000000000000000)], .inr [(32,0x18c000000000000000000000000000000000000000000000000)], .inr [(32,0x18c000000000000000000000000000000000000000000000000)], .inr [(26,0x18c000000000000000000000000)], .inr [(28,0x18c000000000000000000000000000000)], .inr [(26,0x18c000000000000000000000000)], .inr [(25,0x0)], .inr [(26,0x18c000000000000000000000000)], .inr [(24,0x18c000000000000000000000000)], .inr [(23,0x18c000000000000000)], .inr [(23,0x18c000000000000000)], .inr [(21,0x18c000000000000000)], .inr [(21,0x18c000000000000000)], .inr [(21,0x18c000000000000000)], .inr [(18,0x18c)], .inr [(18,0x18c)], .inr [(16,0x18c)], .inr [(16,0x18c)], .inr [(16,0x18c)], .inr [(16,0x18c)], .inl 383, .inr [(10,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(34,0x0)], .inr [(32,0x0)], .inr [(32,0x0)], .inr [(32,0x0)], .inr [(30,0x0)], .inr [(24,0x0)], .inr [(25,0x0)], .inr [(24,0x0)], .inr [(25,0x0)], .inr [(24,0x0)], .inr [(22,0x0)], .inr [(21,0x0)], .inr [(21,0x0)], .inr [(19,0x0)], .inr [(19,0x0)], .inr [(19,0x0)], .inr [(16,0x0)], .inr [(16,0x0)], .inr [(14,0x0)], .inr [(14,0x0)], .inr [(14,0x0)], .inr [(14,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []]])
private def part3 : List Nat × StartCommands :=
  ([4674, 4688, 4738, 4740, 4744, 4752],[.inr [.inr [(34,0x18c000000000000000000000000000000000000000000000000)], .inr [(32,0x18c000000000000000000000000000000000000000000000000)], .inr [(32,0x18c000000000000000000000000000000000000000000000000)], .inr [(32,0x18c000000000000000000000000000000000000000000000000)], .inr [(27,0x18c000000000000000000000000000)], .inr [(27,0x18c000000000000000000000000000)], .inr [(26,0x18c000000000000000000000000)], .inr [(26,0x18c000000000000000000000000)], .inr [(24,0x0)], .inr [(24,0x18c000000000000000000000000)], .inr [(23,0x18c000000000000000)], .inr [(23,0x18c000000000000000)], .inr [(21,0x18c000000000000000)], .inr [(21,0x18c000000000000000)], .inr [(21,0x18c000000000000000)], .inr [(18,0x18c)], .inr [(18,0x18c)], .inr [(16,0x18c)], .inr [(16,0x18c)], .inr [(16,0x18c)], .inr [(16,0x18c)], .inl 383, .inr [(11,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(32,0x18c000000000000000000000000000000000000000000000000)], .inr [(32,0x18c000000000000000000000000000000000000000000000000)], .inr [(30,0x18c000000000000000000000000000000000000000000000000)], .inr [(30,0x18c000000000000000000000000000000000000000000000000)], .inr [(25,0x18c000000000000000000000000000)], .inr [(26,0x18c000000000000000000000000000000)], .inr [(23,0x18c000000000000000000000)], .inr [(24,0x18c000000000000000000000000)], .inr [(22,0x0)], .inr [(24,0x18c000000000000000000000000)], .inr [(21,0x18c000000000000000)], .inr [(21,0x18c000000000000000)], .inr [(19,0x18c000000000000000)], .inr [(19,0x18c000000000000000)], .inr [(19,0x18c000000000000000)], .inr [(16,0x18c)], .inr [(16,0x18c)], .inr [(14,0x18c)], .inr [(14,0x18c)], .inr [(14,0x18c)], .inr [(14,0x18c)], .inl 383, .inr [(8,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(27,0x18c000000000000000000000000000)], .inr [(27,0x18c000000000000000000000000000)], .inr [(26,0x18c000000000000000000000000)], .inr [(26,0x18c000000000000000000000000)], .inr [(24,0x0)], .inr [(26,0x18c000000000000000000000000)], .inr [(23,0x18c000000000000000000000)], .inr [(23,0x18c000000000000000)], .inr [(21,0x18c000000000000000)], .inr [(21,0x18c000000000000000)], .inr [(21,0x18c000000000000000)], .inr [(18,0x18c)], .inr [(18,0x18c)], .inr [(16,0x18c)], .inr [(16,0x18c)], .inr [(16,0x18c)], .inr [(16,0x18c)], .inl 383, .inr [(10,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(26,0x18c000000000000000000000000)], .inr [(28,0x18c000000000000000000000000000000)], .inr [(25,0x18c000000000000000000000)], .inr [(27,0x18c000000000000000000000000000)], .inr [(24,0x0)], .inr [(25,0x18c000000000000000000000)], .inr [(23,0x18c000000000000000000000)], .inr [(23,0x18c000000000000000)], .inr [(21,0x18c000000000000000)], .inr [(21,0x18c000000000000000)], .inr [(21,0x18c000000000000000)], .inr [(18,0x18c)], .inr [(18,0x18c)], .inr [(16,0x18c)], .inr [(16,0x18c)], .inr [(16,0x18c)], .inr [(16,0x18c)], .inl 383, .inr [(10,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(24,0x18c000000000000000000000000)], .inr [(25,0x18c000000000000000000000000000)], .inr [(23,0x18c000000000000000000000)], .inr [(24,0x18c000000000000000000000000)], .inr [(23,0x0)], .inr [(23,0x18c000000000000000000000)], .inr [(21,0x18c000000000000000000000)], .inr [(21,0x18c000000000000000)], .inr [(21,0x18c000000000000000)], .inr [(19,0x18c000000000000000)], .inr [(19,0x18c000000000000000)], .inr [(16,0x18c)], .inr [(16,0x18c)], .inr [(14,0x3)], .inr [(14,0x18c)], .inr [(14,0x18c)], .inr [(14,0x18c)], .inl 383, .inr [(8,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(25,0x18c000000000000000000000000000)], .inr [(26,0x18c000000000000000000000000000000)], .inr [(23,0x18c000000000000000000000)], .inr [(24,0x18c000000000000000000000000)], .inr [(22,0x0)], .inr [(23,0x18c000000000000000000000)], .inr [(22,0x18c000000000000000000000000)], .inr [(21,0x18c000000000000000)], .inr [(21,0x18c000000000000000)], .inr [(19,0x18c000000000000000)], .inr [(19,0x18c000000000000000)], .inr [(16,0x18c)], .inr [(16,0x18c)], .inr [(14,0x18c)], .inr [(14,0x18c)], .inr [(14,0x18c)], .inr [(14,0x18c)], .inl 383, .inr [(10,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []]])
private def part4 : List Nat × StartCommands :=
  ([4768, 5138, 5140, 5154, 5156, 5160],[.inr [.inr [(24,0x18c000000000000000000000000)], .inr [(25,0x18c000000000000000000000000000)], .inr [(24,0x18c000000000000000000000000)], .inr [(25,0x18c000000000000000000000000000)], .inr [(23,0x0)], .inr [(23,0x18c000000000000000000000)], .inr [(21,0x18c000000000000000000000)], .inr [(21,0x18c000000000000000)], .inr [(21,0x18c000000000000000)], .inr [(19,0x18c000000000000000)], .inr [(19,0x18c000000000000000)], .inr [(16,0x18c)], .inr [(16,0x18c)], .inr [(14,0x18c)], .inr [(14,0x18c)], .inr [(14,0x18c)], .inr [(14,0x18c)], .inl 383, .inr [(8,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(21,0x18c000000000)], .inr [(19,0x0)], .inr [(21,0x18c000000000)], .inr [(19,0x18c000000000)], .inr [(19,0x18c000000000)], .inr [(18,0x18c)], .inr [(16,0x18c)], .inr [(16,0x18c)], .inr [(16,0x18c)], .inl 383, .inr [(11,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(21,0x18c000000000)], .inr [(20,0x0)], .inr [(22,0x18c000000000000)], .inr [(21,0x18c000000000)], .inr [(19,0x18c000000000)], .inr [(19,0x18c000000000)], .inr [(18,0x18c)], .inr [(16,0x18c)], .inr [(16,0x18c)], .inr [(16,0x18c)], .inl 383, .inr [(11,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(20,0x18c000000000000)], .inr [(21,0x18c000000000)], .inr [(19,0x18c000000000)], .inr [(19,0x18c000000000)], .inr [(18,0x18c)], .inr [(16,0x18c)], .inr [(16,0x18c)], .inr [(16,0x18c)], .inl 383, .inr [(10,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(22,0x18c000000000000)], .inr [(20,0x18c000000000000)], .inr [(21,0x18c000000000)], .inr [(19,0x18c000000000)], .inr [(19,0x18c000000000)], .inr [(18,0x18c)], .inr [(16,0x18c)], .inr [(16,0x18c)], .inr [(16,0x18c)], .inl 383, .inr [(10,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(20,0x0)], .inr [(18,0x0)], .inr [(19,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(16,0x0)], .inr [(16,0x0)], .inr [(14,0x0)], .inr [(14,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []]])
private def part5 : List Nat × StartCommands :=
  ([5186, 5200, 5250, 5252, 5256, 5264],[.inr [.inr [(21,0x18c000000000)], .inr [(19,0x18c000000000)], .inr [(19,0x18c000000000)], .inr [(19,0x18c000000000)], .inr [(18,0x18c)], .inr [(16,0x18c)], .inr [(16,0x18c)], .inr [(16,0x18c)], .inl 383, .inr [(11,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(19,0x18c000000000)], .inr [(19,0x18c000000000)], .inr [(17,0x18c000000000)], .inr [(17,0x18c000000000)], .inr [(16,0x18c)], .inr [(16,0x18c)], .inr [(14,0x18c)], .inr [(14,0x18c)], .inl 383, .inr [(8,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(18,0x18c)], .inr [(16,0x18c)], .inr [(16,0x18c)], .inr [(16,0x18c)], .inr [(16,0x18c)], .inl 383, .inr [(10,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(18,0x18c)], .inr [(16,0x18c)], .inr [(16,0x18c)], .inr [(16,0x18c)], .inr [(16,0x18c)], .inl 383, .inr [(10,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(16,0x18c)], .inr [(16,0x18c)], .inr [(14,0x18c)], .inr [(14,0x18c)], .inr [(14,0x18c)], .inl 383, .inr [(8,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(16,0x18c)], .inr [(16,0x18c)], .inr [(14,0x18c)], .inr [(14,0x18c)], .inr [(14,0x18c)], .inl 383, .inr [(10,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr []]])
private def part6 : List Nat × StartCommands :=
  ([5280, 5378, 5380, 5384, 5392, 5408],[.inr [.inr [(16,0x18c)], .inr [(16,0x18c)], .inr [(14,0x18c)], .inr [(14,0x18c)], .inr [(14,0x18c)], .inl 383, .inr [(8,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inl 383, .inr [(10,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inl 383, .inr [(10,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inl 383, .inr [(8,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inl 383, .inr [(10,0x0)], .inr [(7,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inl 383, .inr [(8,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []]])
private def part7 : List Nat × StartCommands :=
  ([5440, 6184, 6224, 6280, 6288, 6304],[.inr [.inl 383, .inr [(10,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inl 383,
  .inr [.inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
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
private theorem check0 : checkPackedFirst [10, 48, 192, 768, 4172] tables part0 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check1 : checkPackedFirst [10, 48, 192, 768, 4172] tables part1 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check2 : checkPackedFirst [10, 48, 192, 768, 4172] tables part2 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check3 : checkPackedFirst [10, 48, 192, 768, 4172] tables part3 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check4 : checkPackedFirst [10, 48, 192, 768, 4172] tables part4 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check5 : checkPackedFirst [10, 48, 192, 768, 4172] tables part5 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check6 : checkPackedFirst [10, 48, 192, 768, 4172] tables part6 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check7 : checkPackedFirst [10, 48, 192, 768, 4172] tables part7 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check8 : checkPackedFirst [10, 48, 192, 768, 4172] tables part8 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check9 : checkPackedFirst [10, 48, 192, 768, 4172] tables part9 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check10 : checkPackedFirst [10, 48, 192, 768, 4172] tables part10 = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec 0 3 [10, 48, 192, 768, 4172] := by
  rw [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec]
  refine verified_parts [10, 48, 192, 768, 4172] tables [part0, part1, part2, part3, part4, part5, part6, part7, part8, part9, part10] (by decide +kernel) (by decide +kernel) ?_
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

end E19InsideThirteenFourCheckedPart358

open OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5

namespace E19InsideThirteenFourCheckedPart362

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.Palette := [(74775700609024, [(30,0x2024200105400101440100508200141004050224812200204842001142010444004110810842440010880042a01040a12400248402091100022420108890002140180832000150400052010414240004a0900124100048802010c20002a01000a4), (8,0x502a00020a401002880100a1084028200a09400042482000910)]),
(49055271748995, [(30,0x2250000891004015000025208001440400484202114000244202010a0008424024108a0004142000a800022840010941000248020091000424201008a0200214010083002015040805220201440080508010124800048801010c00802a00200a4), (7,0x8d000803200800c400202a02000a40a002880010a10)]),
(14861049320452, [(30,0x808284082094004024400125100a014200105040a012204404502001108020428008908808040c0040a800802840200940040248002091200024201208a0012224120088a00020c02005401201480080508400124010048850011410002a01000a4), (4,0x1003100020c200023040002c08)]),
(53137541452297, [(30,0x8024200c0540010144005050405014090004a00009220100484020112010042820010904004220100a8014025001009100402422000891000222010085008020c004054000414404005090001288000490010122001045020010c00202a00400a4), (10,0x2003402000c800013082000c10000b02000ca804002900008a200122820080920)]),
(46408247348106, [(30,0x4014802005100021410004502000928002048820011108004420801090004422004105100040c4000a800042840400940002248010091201024200408a1004224400088840020c110051040014201004a0080122002045088010c04002a04000a4), (13,0x200c808003102000c100023020800a800102880002a10010282000494001024800809100102420100540)]),
(53101560633870, [(30,0x23020004a800202880040a10800282200094000a1480080508080128004845000090a10004140040a81000284008094200024802009100082420140890800214001083180014800405110001282000492800122800045010010c08002a00020a4), (5,0xa00d002003200040c402003081000c10)]),
(57526797932697, [(30,0x2003040010a800102880080a08004248040091000c150008050480014080044a0104111021044210010880a040c0040a804402880020a1004025000109224002440080908008224210088800820c0020520008142014049001012200804300080a8), (3,0x400d000483200010c40)]),
(44642970407327, [(30,0x82900008a201002840040920080144040050400814084004880011210200450810112200042880010301002a03000a2080028402009400802440200908200224800085002020c21005208001442008509000128080049000812200084500020a8), (5,0x1000c400103080400c104003020008a80)]),
(88897536230563, [(30,0x228808009400042440800540010948008050820014102004a002012200024840021140008444200109200040c0100a800022841000940200248020090a800228800088801021400408304001500080510800124000848808011440004304000a8), (6,0x2003400004c80000b100200c200802a00002a40)]),
(56429975917606, [(30,0x2003080400c100203020040a40000a841000940000a420400520080144001050800414100105020021280200450040110a00042801010302102881000920400242200089002021444005420001444000508400128101048a00011408002a00040a4), (2,0x2003401000c80)]),
(2029955455145, [(30,0x224420205108001422000502004121000444804211100084424001090010422040105000240c0400a82008288020094000424808009102082280008890200222100085000820c00105200021440400508800128008049000811401004300180a4), (6,0x8003400008c400043080200c100803020080940)]),
(10867261080106, [(17,0x400d00080148002050800214088004a000812200024840101140800442000909040041401008a0100224400088820015000104900100a8)]),
(38165119481004, [(26,0x43400802c80020248040054000094402005024001280040450002111100042800090900082a00010a20200248000891100024200408a080021420005400201480040508800128020048800211400104300100a4)]),
(59245753762094, [(27,0x100d000403202000c200012900004a1000114204005020021280040484004114000c44802010a080042208010504002880008a100402421000890200222001054080014401004a0002124000848820010c01002a04000a4)]),
(55410086421938, [(21,0x100a20002248100054040414802005081001220004484200111002044200410a040041410010310002880400940080224001088810020c004052000411404004300080a4)]),
(100959995134771, [(5,0x2d0008030800405400401220008414)]),
(2478423874101, [(16,0x13200100520008128000844802010500042a00200a2001028400089100102228000830040150100050808011400084300100a4)]),
(73496420756033, [(8,0x402900200504804112040024200808a001020c0080540008122)]),
(72243696668742, [(12,0x101480010488100121000244808010900804140010a10800250200090820014800205101000a8)]),
(47842229259848, [(3,0x104a00401120040228)]),
(28281035049931, [(3,0x805200009120002224)]),
(1315271881037, [(3,0x805208001120100214)]),
(47129535564117, [(5,0x10d0000211200404242000a10004228)]),
(35292697186786, [(4,0x10011100104280020a10100124)]),
(62314032541031, [(3,0x8005200801120080228)])]

private def part0 : List Nat × StartCommands :=
  ([4260, 4264, 4364, 4372, 4386, 4388],[.inr [.inr [(40,0x18c18c18c18c000000000000000000000000000000000000000000000000000000000000000000000), (1,0x0)], .inr [(40,0x18c18c18c18c000000000000000000000000000000000000000000000000000000000000000000000000), (2,0x0)], .inr [(40,0x18c18c18c18c000000000000000000000000000000000000000000000000000000000000000000000), (1,0x0)], .inr [(39,0x18c18c18c000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(38,0x18c18c18c18c000000000000000000000000000000000000000000000000000000000000)], .inr [(38,0x18c18c18c18c000000000000000000000000000000000000000000000000000000000000)], .inr [(36,0x18c18c18c000000000000000000000000000000000000000000000000000000000000)], .inr [(36,0x18c18c18c000000000000000000000000000000000000000000000000000000000000)], .inr [(35,0x18c18c18c18c000000000000000000000000000000000000000000000000000)], .inr [(37,0x18c18c18c18c000000000000000000000000000000000000000000000000000000000)], .inr [(36,0x18c18c18c18c000000000000000000000000000000000000000000000000000000)], .inr [(33,0x18c18c18c000000000000000000000000000000000000000000000000000)], .inr [(33,0x18c18c18c18c000000000000000000000000000000000000000000000)], .inr [(33,0x18c18c18c18c000000000000000000000000000000000000000000000)], .inr [(30,0x18c18c18c000000000000000000000000000000000000000000)], .inr [(31,0x18c18c18c000000000000000000000000000000000000000000000)], .inr [(30,0x18c18c18c000000000000000000000000000000000000000000)], .inr [(25,0x18c18c18c18c000000000000000000000)], .inr [(27,0x18c18c18c18c000000000000000000000000000)], .inr [(26,0x18c18c18c18c000000000000000000000000)], .inr [(23,0x18c18c18c000000000000000000000)], .inr [(23,0x18c18c18c18c000000000000000)], .inr [(23,0x18c18c18c18c000000000000000)], .inr [(20,0x18c18c18c000000000000)], .inr [(21,0x18c18c18c000000000000000)], .inr [(21,0x18c18c18c000000000000000)], .inr [(18,0x18c18c18c18c)], .inr [(18,0x18c18c18c18c)], .inr [(16,0x18c18c18c18c)], .inr [(16,0x18c18c18c18c)], .inr [(16,0x18c18c18c18c)], .inr [(16,0x18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inr [(8,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(39,0x18c18c000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(39,0x18c18c000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(39,0x18c18c000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(39,0x18c18c000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(36,0x18c18c000000000000000000000000000000000000000000000000000000000000)], .inr [(36,0x18c18c000000000000000000000000000000000000000000000000000000000000)], .inr [(34,0x18c000000000000000000000000000000000000000000000000000000000000)], .inr [(34,0x18c000000000000000000000000000000000000000000000000000000000000)], .inr [(33,0x18c18c000000000000000000000000000000000000000000000000000)], .inr [(33,0x18c18c000000000000000000000000000000000000000000000000000)], .inr [(34,0x18c18c000000000000000000000000000000000000000000000000000000)], .inr [(33,0x18c18c000000000000000000000000000000000000000000000000000)], .inr [(31,0x18c18c000000000000000000000000000000000000000000000)], .inr [(30,0x18c18c000000000000000000000000000000000000000000)], .inr [(29,0x18c000000000000000000000000000000000000000000000)], .inr [(29,0x18c000000000000000000000000000000000000000000000)], .inr [(30,0x18c18c000000000000000000000000000000000000000000)], .inr [(23,0x18c18c000000000000000000000)], .inr [(23,0x18c18c000000000000000000000)], .inr [(24,0x18c18c000000000000000000000000)], .inr [(23,0x18c18c000000000000000000000)], .inr [(21,0x18c18c000000000000000)], .inr [(20,0x18c18c000000000000)], .inr [(19,0x18c00018c00018c000000000000000)], .inr [(19,0x18c000000000000000)], .inr [(21,0x18c18c000000000000000)], .inr [(16,0x18c18c)], .inr [(16,0x18c18c)], .inr [(14,0x18c18c)], .inr [(14,0x18c18c)], .inr [(14,0x18c18c)], .inr [(14,0x18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inr [.inr [(40,0x18c18c18c18c18c000000000000000000000000000000000000000000000000000000000000000000000), (1,0x0)], .inr [(40,0x18c18c18c18c18c000000000000000000000000000000000000000000000000000000000000000000)], .inr [(38,0x18c18c18c18c000000000000000000000000000000000000000000000000000000000000000000)], .inr [(38,0x18c18c18c18c18c000000000000000000000000000000000000000000000000000000000000)], .inr [(37,0x18c18c18c18c18c000000000000000000000000000000000000000000000000000000000)], .inr [(36,0x18c18c18c18c18c000000000000000000000000000000000000000000000000000000)], .inr [(34,0x18c18c18c18c000000000000000000000000000000000000000000000000000000)], .inr [(35,0x18c18c18c18c18c000000000000000000000000000000000000000000000000000)], .inr [(34,0x18c18c18c18c18c000000000000000000000000000000000000000000000000)], .inr [(32,0x18c18c18c18c000000000000000000000000000000000000000000000000)], .inr [(33,0x18c18c18c18c000000000000000000000000000000000000000000000000000)], .inr [(32,0x18c18c18c18c18c000000000000000000000000000000000000000000)], .inr [(30,0x18c18c18c18c000000000000000000000000000000000000000000)], .inr [(30,0x18c18c18c18c000000000000000000000000000000000000000000)], .inr [(27,0x18c18c18c18c18c000000000000000000000000000)], .inr [(25,0x18c18c18c18c18c000000000000000000000)], .inr [(25,0x18c18c18c18c18c000000000000000000000)], .inr [(23,0x18c18c18c18c000000000000000000000)], .inr [(23,0x18c18c18c18c18c000000000000000)], .inr [(23,0x18c18c18c18c18c000000000000000)], .inr [(21,0x18c18c18c18c000000000000000)], .inr [(21,0x18c18c18c18c000000000000000)], .inr [(22,0x18c18c18c18c18c000000000000)], .inr [(20,0x18c18c18c18c000000000000)], .inr [(19,0x18c18c18c18c000000000)], .inr [(18,0x18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inr [(8,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(40,0x18c18c18c18c18c000000000000000000000000000000000000000000000000000000000000000000000), (1,0x0)], .inr [(39,0x18c18c18c18c000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(40,0x18c18c18c18c18c000000000000000000000000000000000000000000000000000000000000000000)], .inr [(38,0x18c18c18c18c000000000000000000000000000000000000000000000000000000000000000000)], .inr [(36,0x18c18c18c18c18c000000000000000000000000000000000000000000000000000000)], .inr [(37,0x18c18c18c18c18c000000000000000000000000000000000000000000000000000000000)], .inr [(36,0x18c18c18c18c18c000000000000000000000000000000000000000000000000000000)], .inr [(34,0x18c18c18c18c000000000000000000000000000000000000000000000000000000)], .inr [(35,0x18c18c18c18c18c000000000000000000000000000000000000000000000000000)], .inr [(34,0x18c18c18c18c18c000000000000000000000000000000000000000000000000)], .inr [(32,0x18c18c18c18c000000000000000000000000000000000000000000000000)], .inr [(33,0x18c18c18c18c000000000000000000000000000000000000000000000000000)], .inr [(32,0x18c18c18c18c18c000000000000000000000000000000000000000000)], .inr [(30,0x18c18c18c18c000000000000000000000000000000000000000000)], .inr [(30,0x18c18c18c18c000000000000000000000000000000000000000000)], .inr [(25,0x18c18c18c18c18c000000000000000000000)], .inr [(25,0x18c18c18c18c18c000000000000000000000)], .inr [(25,0x18c18c18c18c18c000000000000000000000)], .inr [(22,0x18c18c18c18c000000000000000000)], .inr [(23,0x18c18c18c18c18c000000000000000)], .inr [(23,0x18c18c18c18c18c000000000000000)], .inr [(20,0x18c18c18c18c000000000000)], .inr [(22,0x18c18c18c18c000000000000000000)], .inr [(22,0x18c18c18c18c18c000000000000)], .inr [(19,0x18c18c18c18c000000000)], .inr [(19,0x18c18c18c18c000000000)], .inr [(18,0x18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inr [(8,0x0)], .inr [(8,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(40,0x18c18c18c18c18c000000000000000000000000000000000000000000000000000000000000000000)], .inr [(38,0x18c18c18c18c000000000000000000000000000000000000000000000000000000000000000000)], .inr [(38,0x18c18c18c18c000000000000000000000000000000000000000000000000000000000000000000)], .inr [(35,0x18c18c18c18c18c000000000000000000000000000000000000000000000000000)], .inr [(37,0x18c18c18c18c18c000000000000000000000000000000000000000000000000000000000)], .inr [(36,0x18c18c18c18c18c000000000000000000000000000000000000000000000000000000)], .inr [(34,0x18c18c18c18c000000000000000000000000000000000000000000000000000000)], .inr [(35,0x18c18c18c18c18c000000000000000000000000000000000000000000000000000)], .inr [(34,0x18c18c18c18c18c000000000000000000000000000000000000000000000000)], .inr [(32,0x18c18c18c18c000000000000000000000000000000000000000000000000)], .inr [(33,0x18c18c18c18c000000000000000000000000000000000000000000000000000)], .inr [(32,0x18c18c18c18c18c000000000000000000000000000000000000000000)], .inr [(30,0x18c18c18c18c000000000000000000000000000000000000000000)], .inr [(30,0x18c18c18c18c000000000000000000000000000000000000000000)], .inr [(23,0x18c18c18c18c18c000000000000000)], .inr [(25,0x18c18c18c18c18c000000000000000000000)], .inr [(25,0x18c18c18c18c18c000000000000000000000)], .inr [(23,0x18c18c18c18c000000000000000000000)], .inr [(24,0x18c18c18c18c18c000000000000000000)], .inr [(22,0x18c18c18c18c18c000000000000)], .inr [(20,0x18c18c00018c18c18c18c000000000000)], .inr [(21,0x18c18c18c18c000000000000000)], .inr [(21,0x18c18c18c18c18c000000000)], .inr [(19,0x18c18c18c18c000000000)], .inr [(20,0x18c18c18c18c000000000000)], .inr [(18,0x18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inr [.inr [(40,0x18c18c18c18c18c000000000000000000000000000000000000000000000000000000000000000000)], .inr [(38,0x18c18c18c18c000000000000000000000000000000000000000000000000000000000000000000)], .inr [(38,0x18c18c18c18c000000000000000000000000000000000000000000000000000000000000000000)], .inr [(36,0x18c18c18c18c18c000000000000000000000000000000000000000000000000000000)], .inr [(38,0x18c18c18c18c18c000000000000000000000000000000000000000000000000000000000000)], .inr [(37,0x18c18c18c18c18c000000000000000000000000000000000000000000000000000000000)], .inr [(34,0x18c18c18c18c18c000000000000000000000000000000000000000000000000000000)], .inr [(35,0x18c18c18c18c18c000000000000000000000000000000000000000000000000000)], .inr [(34,0x18c18c18c18c18c000000000000000000000000000000000000000000000000)], .inr [(32,0x18c18c18c18c000000000000000000000000000000000000000000000000)], .inr [(33,0x18c18c18c18c000000000000000000000000000000000000000000000000000)], .inr [(32,0x18c18c18c18c18c000000000000000000000000000000000000000000)], .inr [(30,0x18c18c18c18c18c000000000000000000000000000000000000000000)], .inr [(30,0x18c18c18c18c000000000000000000000000000000000000000000)], .inr [(25,0x18c18c18c18c18c18c000000000000000000000)], .inr [(27,0x18c18c18c18c18c18c000000000000000000000000000)], .inr [(26,0x18c18c18c18c18c000000000000000000000000)], .inr [(23,0x18c18c18c18c000000000000000000000)], .inr [(23,0x18c18c18c18c18c000000000000000)], .inr [(23,0x18c18c18c18c18c000000000000000)], .inr [(20,0x18c18c18c18c000000000000)], .inr [(21,0x18c18c18c18c000000000000000)], .inr [(22,0x18c18c18c18c18c000000000000)], .inr [(19,0x18c18c18c18c000000000)], .inr [(20,0x18c18c18c18c000000000000)], .inr [(18,0x18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inr [(8,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []]])
private def part1 : List Nat × StartCommands :=
  ([4392, 4418, 4420, 4424, 4432, 4620],[.inr [.inr [(38,0x18c18c18c18c000000000000000000000000000000000000000000000000000000000000000000)], .inr [(38,0x18c18c18c18c000000000000000000000000000000000000000000000000000000000000000000)], .inr [(36,0x18c00000000000000000000000018c18c18c000000000000000000000000000000000000000000000000000000000000000000)], .inr [(34,0x18c18c18c18c000000000000000000000000000000000000000000000000000000)], .inr [(35,0x18c18c18c18c000000000000000000000000000000000000000000000000000000000)], .inr [(35,0x18c18c18c18c000000000000000000000000000000000000000000000000000000000)], .inr [(34,0x18c18c18c18c000000000000000000000000000000000000000000000000000000)], .inr [(33,0x18c18c18c18c000000000000000000000000000000000000000000000000000)], .inr [(32,0x18c18c18c18c000000000000000000000000000000000000000000000000)], .inr [(30,0x18c18c18c000000000000000000000000000000000000000000000000)], .inr [(31,0x18c18c18c000000000000000000000000000000000000000000000000000)], .inr [(30,0x18c18c18c18c000000000000000000000000000000000000000000)], .inr [(28,0x18c18c18c000000000000000000000000000000000000000000)], .inr [(28,0x18c18c18c000000000000000000000000000000000000000000)], .inr [(23,0x18c00000018c18c18c18c000000000000000000000)], .inr [(23,0x18c18c18c18c000000000000000000000)], .inr [(24,0x18c18c18c18c000000000000000000000000)], .inr [(23,0x18c18c18c18c000000000000000000000)], .inr [(21,0x18c18c18c18c000000000000000)], .inr [(20,0x18c18c18c18c000000000000)], .inr [(19,0x18c18c18c000000000000000)], .inr [(19,0x18c18c18c000000000000000)], .inr [(19,0x18c18c18c18c000000000)], .inr [(18,0x18c18c18c000000000000)], .inr [(18,0x18c18c18c000000000000)], .inr [(16,0x18c18c18c18c)], .inr [(16,0x18c18c18c18c)], .inr [(14,0x18c18c18c18c)], .inr [(14,0x18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inr [.inr [(35,0x18c18c18c18c18c000000000000000000000000000000000000000000000000000)], .inr [(37,0x18c18c18c18c18c000000000000000000000000000000000000000000000000000000000)], .inr [(37,0x18c18c18c18c18c000000000000000000000000000000000000000000000000000000000)], .inr [(35,0x18c18c18c18c18c000000000000000000000000000000000000000000000000000)], .inr [(33,0x18c18c18c18c000000000000000000000000000000000000000000000000000)], .inr [(34,0x18c18c18c18c18c000000000000000000000000000000000000000000000000)], .inr [(32,0x18c18c18c18c000000000000000000000000000000000000000000000000)], .inr [(33,0x18c18c18c18c000000000000000000000000000000000000000000000000000)], .inr [(32,0x18c18c18c18c18c000000000000000000000000000000000000000000)], .inr [(30,0x18c18c18c18c000000000000000000000000000000000000000000)], .inr [(30,0x18c18c18c18c000000000000000000000000000000000000000000)], .inr [(23,0x18c18c18c18c18c000000000000000)], .inr [(25,0x18c18c18c18c18c000000000000000000000)], .inr [(26,0x18c18c18c18c18c000000000000000000000000)], .inr [(23,0x18c18c18c18c18c000000000000000)], .inr [(21,0x18c18c18c18c000000000000000)], .inr [(23,0x18c18c18c18c18c000000000000000)], .inr [(21,0x18c18c18c18c000000000000000)], .inr [(22,0x18c18c18c18c000000000000000000)], .inr [(21,0x18c18c18c18c18c000000000)], .inr [(19,0x18c18c18c18c000000000)], .inr [(19,0x18c18c18c18c000000000)], .inr [(18,0x18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inr [.inr [(36,0x18c18c18c18c18c000000000000000000000000000000000000000000000000000000)], .inr [(38,0x18c18c18c18c18c000000000000000000000000000000000000000000000000000000000000)], .inr [(36,0x18c18c18c18c18c000000000000000000000000000000000000000000000000000000)], .inr [(36,0x18c18c18c18c18c000000000000000000000000000000000000000000000000000000)], .inr [(33,0x18c18c18c18c000000000000000000000000000000000000000000000000000)], .inr [(35,0x18c18c18c18c18c000000000000000000000000000000000000000000000000000)], .inr [(32,0x18c18c18c18c000000000000000000000000000000000000000000000000)], .inr [(33,0x18c18c18c18c000000000000000000000000000000000000000000000000000)], .inr [(32,0x18c18c18c18c18c000000000000000000000000000000000000000000)], .inr [(30,0x18c18c18c18c000000000000000000000000000000000000000000)], .inr [(30,0x18c18c18c18c000000000000000000000000000000000000000000)], .inr [(25,0x18c18c18c18c18c000000000000000000000)], .inr [(27,0x18c18c18c18c18c000000000000000000000000000)], .inr [(24,0x18c18c18c18c18c000000000000000000)], .inr [(25,0x18c18c18c18c18c000000000000000000000)], .inr [(21,0x18c18c18c18c000000000000000)], .inr [(24,0x18c18c18c18c18c000000000000000000)], .inr [(21,0x18c18c18c18c000000000000000)], .inr [(22,0x18c18c18c18c000000000000000000)], .inr [(22,0x18c18c18c18c18c000000000000)], .inr [(19,0x18c18c18c18c000000000)], .inr [(19,0x18c18c18c18c000000000)], .inr [(18,0x18c18c18c18c18c)], .inr [(16,0x18c00018c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(34,0x18c18c18c18c000000000000000000000000000000000000000000000000000000)], .inr [(35,0x18c18c18c18c000000000000000000000000000000000000000000000000000000000)], .inr [(34,0x18c18c18c18c000000000000000000000000000000000000000000000000000000)], .inr [(33,0x18c18c18c18c000000000000000000000000000000000000000000000000000)], .inr [(32,0x18c18c18c000000000000000000000000000000000000000000000000000000)], .inr [(33,0x18c18c18c18c000000000000000000000000000000000000000000000000000)], .inr [(32,0x18c18c18c18c000000000000000000000000000000000000000000000000)], .inr [(31,0x18c18c18c000000000000000000000000000000000000000000000000000)], .inr [(30,0x18c18c18c18c000000000000000000000000000000000000000000)], .inr [(28,0x18c18c18c000000000000000000000000000000000000000000)], .inr [(28,0x18c18c18c000000000000000000000000000000000000000000)], .inr [(23,0x18c18c18c18c000000000000000000000)], .inr [(23,0x18c18c18c18c000000000000000000000)], .inr [(22,0x18c18c18c18c000000000000000000)], .inr [(21,0x18c18c18c18c000000000000000)], .inr [(21,0x18c18c18c000000000000000000000)], .inr [(22,0x18c18c18c18c000000000000000000)], .inr [(21,0x18c18c18c18c000000000000000)], .inr [(20,0x18c18c18c000000000000000000)], .inr [(19,0x18c18c18c18c000000000)], .inr [(18,0x18c00000000000000000000000000000018c18c18c000000000000)], .inr [(17,0x18c00000000000000018c18c18c000000000)], .inr [(16,0x18c18c18c18c)], .inr [(16,0x18c18c18c18c)], .inr [(14,0x18c18c18c18c)], .inr [(14,0x18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inr [.inr [(33,0x18c18c18c18c000000000000000000000000000000000000000000000000000)], .inr [(36,0x18c18c18c18c000000000000000000000000000000000000000000000000000000000000)], .inr [(34,0x18c18c18c18c000000000000000000000000000000000000000000000000000000)], .inr [(33,0x18c18c18c18c000000000000000000000000000000000000000000000000000)], .inr [(31,0x18c18c18c18c000000000000000000000000000000000000000000000000000)], .inr [(33,0x18c18c18c18c000000000000000000000000000000000000000000000000000)], .inr [(32,0x18c18c18c18c000000000000000000000000000000000000000000000000)], .inr [(30,0x18c18c18c000000000000000000000000000000000000000000000000)], .inr [(30,0x18c18c18c18c000000000000000000000000000000000000000000)], .inr [(28,0x18c00000000000018c00000000018c18c18c000000000000000000000000000000000000000000)], .inr [(28,0x18c18c18c000000000000000000000000000000000000000000)], .inr [(21,0x18c18c00018c18c18c18c000000000000000)], .inr [(25,0x18c00000000000018c18c18c18c18c18c18c000000000000000000000000000)], .inr [(22,0x18c18c18c18c000000000000000000)], .inr [(21,0x18c18c18c18c000000000000000)], .inr [(19,0x18c18c18c000000000000000)], .inr [(22,0x18c18c18c18c000000000000000000)], .inr [(21,0x18c18c00000000000000000000018c18c18c18c000000000000000)], .inr [(19,0x18c00000000018c18c18c000000000000000)], .inr [(19,0x18c18c18c18c000000000)], .inr [(17,0x18c18c18c000000000)], .inr [(17,0x18c18c18c000000000)], .inr [(16,0x18c00000000000000000000000000000018c18c18c18c)], .inr [(16,0x18c18c18c18c)], .inr [(14,0x18c18c18c18c)], .inr [(14,0x18c00000000000000018c00018c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inr [.inr [(35,0x18c18c18c18c18c000000000000000000000000000000000000000000000000000)], .inr [(35,0x18c18c18c18c18c000000000000000000000000000000000000000000000000000)], .inr [(33,0x18c18c18c18c000000000000000000000000000000000000000000000000000)], .inr [(32,0x18c18c18c18c000000000000000000000000000000000000000000000000)], .inr [(28,0x18c18c18c18c18c000000000000000000000000000000)], .inr [(27,0x18c18c18c18c18c000000000000000000000000000)], .inr [(26,0x18c18c18c18c18c000000000000000000000000)], .inr [(24,0x18c18c18c18c000000000000000000000000)], .inr [(25,0x18c18c18c18c18c000000000000000000000)], .inr [(24,0x18c18c18c18c18c000000000000000000)], .inr [(22,0x18c18c18c18c18c000000000000000000)], .inr [(23,0x18c18c18c18c000000000000000000000)], .inr [(23,0x18c18c18c18c18c000000000000000)], .inr [(21,0x18c18c18c18c000000000000000)], .inr [(21,0x18c18c18c18c000000000000000)], .inr [(18,0x18c18c18c18c18c)], .inr [(18,0x18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []]])
private def part2 : List Nat × StartCommands :=
  ([4628, 4642, 4644, 4648, 4674, 4676],[.inr [.inr [(36,0x18c18c18c18c18c000000000000000000000000000000000000000000000000000000)], .inr [(33,0x18c18c18c18c18c000000000000000000000000000000000000000000000000000)], .inr [(36,0x18c18c18c18c18c000000000000000000000000000000000000000000000000000000)], .inr [(33,0x18c18c18c18c000000000000000000000000000000000000000000000000000)], .inr [(32,0x18c18c18c18c000000000000000000000000000000000000000000000000)], .inr [(32,0x18c18c18c18c000000000000000000000000000000000000000000000000)], .inr [(26,0x18c00018c00000018c18c18c18c18c000000000000000000000000)], .inr [(27,0x18c18c18c18c18c000000000000000000000000000)], .inr [(26,0x18c18c18c18c18c000000000000000000000000)], .inr [(24,0x18c18c18c18c000000000000000000000000)], .inr [(25,0x18c18c18c18c18c000000000000000000000)], .inr [(24,0x18c18c18c18c18c000000000000000000)], .inr [(22,0x18c18c18c18c000000000000000000)], .inr [(23,0x18c18c18c18c000000000000000000000)], .inr [(23,0x18c18c18c18c18c000000000000000)], .inr [(21,0x18c18c18c18c000000000000000)], .inr [(21,0x18c00018c18c18c18c000000000000000)], .inr [(18,0x18c18c18c18c18c)], .inr [(18,0x18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c)], .inr [(16,0x18c18c00418c18c)], .inr [(16,0x18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(35,0x18c18c18c18c18c000000000000000000000000000000000000000000000000000)], .inr [(33,0x18c18c18c18c000000000000000000000000000000000000000000000000000)], .inr [(34,0x18c18c18c18c000000000000000000000000000000000000000000000000000000)], .inr [(34,0x18c18c18c18c18c000000000000000000000000000000000000000000000000)], .inr [(32,0x18c18c18c18c18c000000000000000000000000000000000000000000000000)], .inr [(25,0x18c18c18c18c18c000000000000000000000)], .inr [(27,0x18c18c18c18c18c000000000000000000000000000)], .inr [(26,0x18c18c18c18c18c000000000000000000000000)], .inr [(24,0x18c18c18c18c000000000000000000000000)], .inr [(25,0x18c18c18c18c18c000000000000000000000)], .inr [(24,0x18c18c18c18c18c000000000000000000)], .inr [(22,0x18c18c18c18c000000000000000000)], .inr [(23,0x18c18c18c18c000000000000000000000)], .inr [(23,0x18c18c18c18c18c000000000000000)], .inr [(21,0x18c18c18c18c000000000000000)], .inr [(21,0x18c18c18c18c000000000000000)], .inr [(18,0x18c18c18c18c18c)], .inr [(18,0x18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inr [.inr [(35,0x18c18c18c18c18c000000000000000000000000000000000000000000000000000)], .inr [(32,0x18c18c18c18c000000000000000000000000000000000000000000000000)], .inr [(33,0x18c18c18c18c000000000000000000000000000000000000000000000000000)], .inr [(32,0x18c18c18c18c000000000000000000000000000000000000000000000000)], .inr [(26,0x18c18c18c18c18c000000000000000000000000)], .inr [(28,0x18c18c18c18c18c000000000000000000000000000000)], .inr [(27,0x18c18c18c18c18c000000000000000000000000000)], .inr [(24,0x18c18c18c18c000000000000000000000000)], .inr [(25,0x18c18c18c18c18c000000000000000000000)], .inr [(24,0x18c18c18c18c18c000000000000000000)], .inr [(22,0x18c18c18c18c000000000000000000)], .inr [(23,0x18c18c18c18c000000000000000000000)], .inr [(23,0x18c18c18c18c18c000000000000000)], .inr [(21,0x18c18c18c18c000000000000000)], .inr [(21,0x18c18c18c18c000000000000000)], .inr [(18,0x18c18c18c18c18c)], .inr [(18,0x18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(33,0x18c18c18c18c000000000000000000000000000000000000000000000000000)], .inr [(32,0x18c18c18c18c000000000000000000000000000000000000000000000000)], .inr [(31,0x18c18c18c000000000000000000000000000000000000000000000000000)], .inr [(32,0x18c18c18c18c000000000000000000000000000000000000000000000000)], .inr [(24,0x18c18c18c18c000000000000000000000000)], .inr [(25,0x18c18c18c18c000000000000000000000000000)], .inr [(25,0x18c18c18c18c000000000000000000000000000)], .inr [(24,0x18c18c18c18c000000000000000000000000)], .inr [(23,0x18c18c18c18c000000000000000000000)], .inr [(22,0x18c18c18c18c000000000000000000)], .inr [(20,0x18c00000018c00018c00018c00018c18c18c18c000000000000000000)], .inr [(21,0x18c18c18c18c000000000000000000000)], .inr [(21,0x18c00018c18c18c18c18c000000000000000)], .inr [(19,0x18c18c18c000000000000000)], .inr [(19,0x18c18c18c000000000000000)], .inr [(16,0x18c00000000000000018c18c18c18c)], .inr [(16,0x18c18c18c18c)], .inr [(14,0x18c00018c18c18c18c)], .inr [(14,0x18c18c18c18c)], .inr [(14,0x18c18c18c18c)], .inr [(14,0x18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inr [.inr [(34,0x18c18c18c18c18c000000000000000000000000000000000000000000000000)], .inr [(32,0x18c18c18c18c000000000000000000000000000000000000000000000000)], .inr [(32,0x18c18c18c18c000000000000000000000000000000000000000000000000)], .inr [(25,0x18c18c18c18c18c000000000000000000000)], .inr [(27,0x18c18c18c18c18c000000000000000000000000000)], .inr [(27,0x18c18c18c18c18c000000000000000000000000000)], .inr [(25,0x18c18c18c18c18c000000000000000000000)], .inr [(23,0x18c18c18c18c000000000000000000000)], .inr [(24,0x18c18c18c18c18c000000000000000000)], .inr [(22,0x18c00018c00018c18c18c18c000000000000000000)], .inr [(23,0x18c18c18c18c000000000000000000000)], .inr [(23,0x18c18c18c18c18c000000000000000)], .inr [(21,0x18c18c18c18c000000000000000)], .inr [(21,0x18c18c18c18c000000000000000)], .inr [(18,0x18c18c18c18c18c)], .inr [(18,0x18c18c18c18c18c)], .inr [(16,0x18c00018c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inr [.inr [(32,0x18c18c18c18c18c000000000000000000000000000000000000000000000000)], .inr [(32,0x18c18c18c18c000000000000000000000000000000000000000000000000)], .inr [(26,0x18c18c18c18c18c000000000000000000000000)], .inr [(28,0x18c18c18c18c18c000000000000000000000000000000)], .inr [(26,0x18c18c18c18c18c000000000000000000000000)], .inr [(26,0x18c18c18c18c18c000000000000000000000000)], .inr [(23,0x18c18c18c18c000000000000000000000)], .inr [(25,0x18c18c18c18c18c000000000000000000000)], .inr [(22,0x18c18c18c18c000000000000000000)], .inr [(23,0x18c18c18c18c000000000000000000000)], .inr [(23,0x18c18c18c18c18c000000000000000)], .inr [(21,0x18c18c18c18c000000000000000)], .inr [(21,0x18c18c18c18c000000000000000)], .inr [(18,0x18c18c18c18c18c)], .inr [(18,0x18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []]])
private def part3 : List Nat × StartCommands :=
  ([4680, 4688, 4740, 4744, 4768, 5132],[.inr [.inr [(32,0x18c18c18c18c000000000000000000000000000000000000000000000000)], .inr [(30,0x18c18c18c000000000000000000000000000000000000000000000000)], .inr [(24,0x18c18c18c18c000000000000000000000000)], .inr [(25,0x18c18c18c18c000000000000000000000000000)], .inr [(24,0x18c18c18c18c000000000000000000000000)], .inr [(23,0x18c18c18c18c000000000000000000000)], .inr [(22,0x18c18c18c000000000000000000000000)], .inr [(23,0x18c18c18c18c000000000000000000000)], .inr [(22,0x18c18c18c18c000000000000000000)], .inr [(21,0x18c18c18c000000000000000000000)], .inr [(21,0x18c18c18c18c000000000000000)], .inr [(19,0x18c18c18c000000000000000)], .inr [(19,0x18c18c18c000000000000000)], .inr [(16,0x18c18c18c18c)], .inr [(16,0x18c18c18c18c)], .inr [(14,0x18c18c18c18c)], .inr [(14,0x18c18c18c18c)], .inr [(14,0x18c18c18c18c)], .inr [(14,0x18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inr [.inr [(32,0x18c18c18c18c000000000000000000000000000000000000000000000000)], .inr [(30,0x18c00000018c18c18c18c000000000000000000000000000000000000000000000000)], .inr [(30,0x18c18c18c000000000000000000000000000000000000000000000000)], .inr [(23,0x18c18c18c18c000000000000000000000)], .inr [(26,0x18c18c18c18c000000000000000000000000000000)], .inr [(24,0x18c18c18c18c000000000000000000000000)], .inr [(23,0x18c18c18c18c000000000000000000000)], .inr [(21,0x18c18c18c000000000000000000000)], .inr [(23,0x18c18c18c18c000000000000000000000)], .inr [(22,0x18c18c18c18c000000000000000000)], .inr [(20,0x18c00000000018c18c18c000000000000000000)], .inr [(21,0x18c18c18c18c000000000000000)], .inr [(19,0x18c18c18c000000000000000)], .inr [(19,0x18c18c18c000000000000000)], .inr [(16,0x18c00000000018c18c18c18c)], .inr [(16,0x18c18c18c18c)], .inr [(14,0x18c18c18c18c)], .inr [(14,0x18c18c18c18c)], .inr [(14,0x18c18c18c18c)], .inr [(14,0x18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inr [.inr [(26,0x18c18c18c18c18c000000000000000000000000)], .inr [(28,0x18c18c18c18c18c000000000000000000000000000000)], .inr [(26,0x18c18c18c18c18c000000000000000000000000)], .inr [(26,0x18c18c18c18c18c000000000000000000000000)], .inr [(23,0x18c18c18c18c18c000000000000000000000)], .inr [(24,0x18c18c18c18c18c000000000000000000)], .inr [(24,0x18c18c18c18c18c000000000000000000)], .inr [(21,0x18c18c00018c18c18c18c18c18c000000000000000)], .inr [(22,0x18c18c18c18c000000000000000000)], .inr [(21,0x718c18c18c000000000000000)], .inr [(21,0x718c18c18c000000000000000)], .inr [(18,0x18c18c18c18c18c)], .inr [(18,0x18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(24,0x18c18c18c18c000000000000000000000000)], .inr [(25,0x18c18c18c18c18c000000000000000000000000000)], .inr [(24,0x18c18c18c18c18c000000000000000000000000)], .inr [(23,0x18c18c18c00000000018c18c18c18c18c000000000000000000000)], .inr [(22,0x18c00018c18c18c000000000000000000000000)], .inr [(22,0x18c18c18c18c000000000000000000)], .inr [(21,0x18c00018c00000000018c18c18c18c18c000000000000000)], .inr [(20,0x18c18c18c18c000000000000000000)], .inr [(20,0x18c00018c18c18c000000000000000000)], .inr [(21,0x18c00718c18c18c000000000000000)], .inr [(19,0x18c18c18c000000000000000)], .inr [(16,0x18c18c18c18c)], .inr [(16,0x18c18c18c18c)], .inr [(14,0x18c18c18c18c)], .inr [(14,0x18c18c18c18c)], .inr [(14,0x18c18c00000000000000018c00018c18c18c18c)], .inr [(14,0x18c00018c18c00018c00000018c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inr [.inr [(23,0x18c18c18c18c000000000000000000000)], .inr [(25,0x18c18c18c18c000000000000000000000000000)], .inr [(25,0x18c18c18c18c000000000000000000000000000)], .inr [(24,0x18c18c18c18c000000000000000000000000)], .inr [(22,0x18c18c18c000000000000000000000000)], .inr [(22,0x18c18c18c18c000000000000000000)], .inr [(21,0x18c18c18c18c000000000000000)], .inr [(19,0x18c18c18c000000000000000)], .inr [(20,0x18c18c18c000000000000000000)], .inr [(21,0x718c18c18c000000000000000)], .inr [(19,0x18c18c18c000000000000000)], .inr [(16,0x18c18c18c18c)], .inr [(16,0x18c18c18c18c)], .inr [(14,0x18c18c18c18c)], .inr [(14,0x18c18c18c18c)], .inr [(14,0x18c18c18c18c)], .inr [(14,0x18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inr [.inr [(21,0x18c00000000000000000000018c18c18c18c18c000000000)], .inr [(21,0x18c18c18c18c18c000000000)], .inr [(19,0x18c00000000000018c18c18c18c000000000)], .inr [(19,0x18c18c18c18c000000000)], .inr [(18,0x18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inr [], .inr [], .inr [], .inr [], .inr []]])
private def part4 : List Nat × StartCommands :=
  ([5140, 5154, 5156, 5160, 5186, 5188],[.inr [.inr [(22,0x18c18c18c18c18c000000000000)], .inr [(19,0x18c18c18c18c18c000000000)], .inr [(22,0x18c18c18c18c18c000000000000)], .inr [(19,0x18c00018c00018c00018c00018c18c18c18c18c000000000)], .inr [(19,0x18c00000000000000000000018c18c18c18c000000000)], .inr [(19,0x18c18c18c18c000000000)], .inr [(18,0x18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(21,0x18c18c18c18c18c000000000)], .inr [(19,0x18c18c18c18c000000000)], .inr [(20,0x18c18c18c18c000000000000)], .inr [(21,0x18c18c18c18c18c000000000)], .inr [(19,0x18c18c18c18c000000000)], .inr [(18,0x18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inr [.inr [(21,0x18c18c18c18c18c000000000)], .inr [(18,0x18c00000000000000018c18c18c18c000000)], .inr [(19,0x18c00000000000000000000000000018c18c18c18c000000000)], .inr [(19,0x18c18c18c18c000000000)], .inr [(18,0x18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inr [], .inr [], .inr []],
  .inr [.inr [(19,0x18c00000000000018c18c18c18c000000000)], .inr [(18,0x18c18c18c00018c18c18c00018c18c18c18c18c18c000000)], .inr [(17,0x18c18c18c000000000)], .inr [(19,0x18c00000000018c18c18c18c18c000000000)], .inr [(16,0x18c00018c18c18c18c)], .inr [(16,0x18c18c18c18c)], .inr [(14,0x18c18c18c18c)], .inr [(14,0x18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inr [.inr [(21,0x18c00000000000000000000000000000000018c18c18c18c18c000000000)], .inr [(19,0x18c18c18c18c000000000)], .inr [(19,0x18c18c18c18c000000000)], .inr [(18,0x18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inr [.inr [(19,0x18c18c18c18c000000000)], .inr [(19,0x18c18c18c18c000000000)], .inr [(18,0x18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inr [], .inr []]])
private def part5 : List Nat × StartCommands :=
  ([5192, 5200, 5252, 5256, 5280, 5378],[.inr [.inr [(19,0x18c18c18c18c000000000)], .inr [(17,0x18c00018c00018c18c18c000000000)], .inr [(16,0x18c18c18c18c)], .inr [(16,0x18c00018c00018c18c18c18c)], .inr [(14,0x18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inr [.inr [(19,0x18c18c18c18c000000000)], .inr [(17,0x18c18c18c000000000)], .inr [(17,0x18c18c18c000000000)], .inr [(16,0x18c18c18c18c)], .inr [(16,0x18c00000000000018c18c18c18c)], .inr [(14,0x18c18c18c18c)], .inr [(14,0x18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inr [.inr [(18,0x18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c)], .inr [(16,0x18c18c00000000000018c00000018c18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inr []],
  .inr [.inr [(16,0x18c18c18c18c)], .inr [(16,0x18c18c18c18c)], .inr [(14,0x18c18c18c18c)], .inr [(14,0x18c18c18c18c)], .inr [(14,0x18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inr [.inr [(16,0x18c18c18c18c)], .inr [(16,0x18c18c18c18c)], .inr [(14,0x18c00018c18c18c18c)], .inr [(14,0x18c18c18c18c)], .inr [(14,0x18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inr [.inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383]])
private def part6 : List Nat × StartCommands :=
  ([5380, 5384, 5392, 5408, 5440, 6184],[.inr [.inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inr [.inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inr [.inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inr [.inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inr [.inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inl 383])
private def part7 : List Nat × StartCommands :=
  ([6216, 6224, 6280, 6304, 6408, 6416],[.inl 383,
  .inl 383,
  .inl 383,
  .inl 383,
  .inl 383,
  .inl 383])
private def part8 : List Nat × StartCommands :=
  ([6432, 6464, 6664, 6672, 6688, 6720],[.inl 383,
  .inl 383,
  .inl 383,
  .inl 383,
  .inl 383,
  .inl 383])
private def part9 : List Nat × StartCommands :=
  ([6784, 7176, 7184, 7200, 7232, 7296],[.inl 383,
  .inl 383,
  .inl 383,
  .inl 383,
  .inl 383,
  .inl 383])
private def part10 : List Nat × StartCommands :=
  ([7424],[.inl 383])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check0 : checkPackedFirst [10, 48, 192, 768, 4242] tables part0 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check1 : checkPackedFirst [10, 48, 192, 768, 4242] tables part1 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check2 : checkPackedFirst [10, 48, 192, 768, 4242] tables part2 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check3 : checkPackedFirst [10, 48, 192, 768, 4242] tables part3 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check4 : checkPackedFirst [10, 48, 192, 768, 4242] tables part4 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check5 : checkPackedFirst [10, 48, 192, 768, 4242] tables part5 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check6 : checkPackedFirst [10, 48, 192, 768, 4242] tables part6 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check7 : checkPackedFirst [10, 48, 192, 768, 4242] tables part7 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check8 : checkPackedFirst [10, 48, 192, 768, 4242] tables part8 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check9 : checkPackedFirst [10, 48, 192, 768, 4242] tables part9 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check10 : checkPackedFirst [10, 48, 192, 768, 4242] tables part10 = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec 0 3 [10, 48, 192, 768, 4242] := by
  rw [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec]
  refine verified_parts [10, 48, 192, 768, 4242] tables [part0, part1, part2, part3, part4, part5, part6, part7, part8, part9, part10] (by decide +kernel) (by decide +kernel) ?_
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

end E19InsideThirteenFourCheckedPart362

open OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5

namespace E19InsideThirteenFourCheckedPart372

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.Palette := [(101163979675648, [(29,0x200c200803040200c080502a00020a401002880500a100041500100510200141010449024812200204840081208800450804111111044204210900044120010a804102840040a084002484020910804222010084806020c8000540104142)]),
(75615619876227, [(30,0x202a02000a40a002880010a1004015020005100009280400484004120a0004500021120002442002109008042280010520084120040a400082880008a1000425040009200802440400908002224040088820021401008300201500080510002142), (2,0x23400800c40)]),
(14897422277636, [(30,0x23040002c0800128400025100041410010502080124108048800092080404502001108020422001105080041202010300102a02000a408002880200a12000282020094024024800209120002420040892090222008084a00020c0200540060142), (2,0x1003100008c20)]),
(29370224772613, [(30,0x113020004a801002900100a2010014410005040401408020490008122004048201011400084484001110008442210109008042240010500c040c0008a800082881000a100042824000920020242002089020021402808492001500480510002142), (4,0x203400002c80000b100042c20)]),
(70738315858441, [(30,0x12a01000a400022880008a080101500040510014141054050240012810004904001220100484100120818044820010904004220100a800042908000a0814025001009100402422000891000222010085104021202008300101500010510100142), (4,0xa003402000c800013080002c08)]),
(45838626265994, [(30,0x2082880002a10200282090054008014400085040009281000488004121080045020011208004440041090400414102104900040c4000a80040290040094000224801009102002424000891000222008085200021200108320001501000510400142), (6,0x8003400200c808003102000c208003042008c08)]),
(97082025744910, [(30,0x2803400800c800103100800c204003040008c080012a00040a10100282000854008012800084900041208040450400105100041210010300802884000a1100028200809420002480200910008242004089000822220008508802120010830010144)]),
(29713224043282, [(23,0x4d000083040008540000944002049002012210004844001208008448010109000242201090301002880080a102002500800910040242100088820021408008490001508000510400142)]),
(57382379067545, [(22,0x8320002051080014100044a004012404104440841108400422020105002040c1000a400402880040a100102820100940004248100091000822411008880202120020830100142)]),
(97419525919135, [(19,0x400c100082900400a10100141004050202012800044840801142040448040104a00040c1000a208002840080a0a00025002009202002248000850800144)]),
(67659334716832, [(14,0x13400002a0800812820004820041120002444004110801042204010502004120200a400202880040940800144)]),
(900065266851, [(5,0x44a000411080102844000850400150)]),
(82146090101798, [(4,0x10030401004420080852000144)]),
(88906406434985, [(8,0x414080044a004211101004140200a40080250000888800820c)]),
(28704952736568, [(3,0x85024001110002248)])]

private def part0 : List Nat × StartCommands :=
  ([4418, 4420, 4432, 4620, 4626, 4628],[.inr [.inr [(36,0x18c18c18c18c18c18c000000000000000000000000000000000000000000000000000000000000)], .inr [(36,0x18c18c18c18c18c18c000000000000000000000000000000000000000000000000000000000000)], .inr [(35,0x18c18c18c18c18c18c000000000000000000000000000000000000000000000000000000000)], .inr [(36,0x18c18c18c18c18c18c000000000000000000000000000000000000000000000000000000000000)], .inr [(35,0x18c18c18c18c18c18c000000000000000000000000000000000000000000000000000000000)], .inr [(34,0x18c18c18c18c18c18c000000000000000000000000000000000000000000000000000000)], .inr [(32,0x18c18c18c18c18c000000000000000000000000000000000000000000000000000000)], .inr [(32,0x18c18c18c18c18c000000000000000000000000000000000000000000000000000000)], .inr [(30,0x18c18c18c18c18c18c000000000000000000000000000000000000000000)], .inr [(30,0x18c18c18c18c18c18c18c000000000000000000000000000000000000000000)], .inr [(28,0x18c18c18c18c18c000000000000000000000000000000000000000000)], .inr [(28,0x18c18c18c18c18c000000000000000000000000000000000000000000)], .inr [(28,0x18c18c18c18c18c000000000000000000000000000000000000000000)], .inr [(23,0x18c18c18c18c18c18c000000000000000000000)], .inr [(23,0x18c18c18c18c18c18c000000000000000000000)], .inr [(21,0x18c18c18c18c18c18c000000000000000)], .inr [(24,0x18c18c18c18c18c18c000000000000000000000000)], .inr [(22,0x18c18c18c18c18c18c000000000000000000)], .inr [(21,0x18c18c18c18c18c18c000000000000000)], .inr [(20,0x18c18c18c18c18c000000000000000000)], .inr [(19,0x18c18c18c18c18c000000000000000)], .inr [(18,0x18c18c18c18c18c18c000000)], .inr [(17,0x18c18c18c18c18c18c000)], .inr [(16,0x18c18c18c18c18c000000)], .inr [(15,0x18c18c18c18c18c000)], .inr [(16,0x18c18c18c18c18c000000)], .inr [(16,0x818c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inr [.inr [(37,0x18c18c18c18c18c18c000000000000000000000000000000000000000000000000000000000000000)], .inr [(35,0x18c18c18c18c18c18c000000000000000000000000000000000000000000000000000000000)], .inr [(36,0x18c18c18c18c18c18c000000000000000000000000000000000000000000000000000000000000)], .inr [(35,0x18c18c18c18c18c18c000000000000000000000000000000000000000000000000000000000)], .inr [(36,0x18c18c18c18c18c18c000000000000000000000000000000000000000000000000000000000000)], .inr [(34,0x18c18c18c18c18c18c000000000000000000000000000000000000000000000000000000)], .inr [(32,0x18c18c18c18c18c000000000000000000000000000000000000000000000000000000)], .inr [(32,0x18c18c18c18c18c000000000000000000000000000000000000000000000000000000)], .inr [(30,0x18c18c18c18c18c18c000000000000000000000000000000000000000000)], .inr [(30,0x18c18c18c18c18c18c000000000000000000000000000000000000000000)], .inr [(28,0x18c18c18c18c18c000000000000000000000000000000000000000000)], .inr [(28,0x18c18c18c18c18c000000000000000000000000000000000000000000)], .inr [(28,0x18c18c18c18c18c000000000000000000000000000000000000000000)], .inr [(25,0x18c18c18c18c18c18c000000000000000000000000000)], .inr [(21,0x18c18c18c18c18c18c000000000000000)], .inr [(23,0x18c18c18c18c18c18c000000000000000000000)], .inr [(22,0x18c18c18c18c18c18c000000000000000000)], .inr [(24,0x18c18c18c18c18c18c000000000000000000000000)], .inr [(21,0x18c18c18c18c18c18c000000000000000)], .inr [(20,0x18c18c18c18c18c000000000000000000)], .inr [(19,0x18c18c18c18c18c000000000000000)], .inr [(17,0x18c18c18c18c18c18c000)], .inr [(18,0x18c18c18c18c18c18c000000)], .inr [(16,0x18c18c18c18c18c000000)], .inr [(15,0x18c18c18c18c18c000)], .inr [(16,0x18c18c18c18c18c000000)], .inr [(16,0x818c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(34,0x18c18c18c18c000000000000000000000000000000000000000000000000000000000000)], .inr [(34,0x18c18c18c18c000000000000000000000000000000000000000000000000000000000000)], .inr [(34,0x18c18c18c18c000000000000000000000000000000000000000000000000000000000000)], .inr [(33,0x18c18c18c18c000000000000000000000000000000000000000000000000000000000)], .inr [(33,0x18c18c18c18c000000000000000000000000000000000000000000000000000000000)], .inr [(32,0x18c18c18c18c000000000000000000000000000000000000000000000000000000)], .inr [(32,0x18c18c18c18c000000000000000000000000000000000000000000000000000000)], .inr [(30,0x18c18c18c000000000000000000000000000000000000000000000000000000)], .inr [(28,0x18c18c18c18c000000000000000000000000000000000000000000)], .inr [(28,0x18c18c18c18c18c000000000000000000000000000000000000000000)], .inr [(26,0x18c18c18c000000000000000000000000000000000000000000)], .inr [(26,0x18c18c18c000000000000000000000000000000000000000000)], .inr [(26,0x18c18c18c000000000000000000000000000000000000000000)], .inr [(21,0x18c18c18c18c000000000000000000000)], .inr [(21,0x18c18c18c18c000000000000000000000)], .inr [(21,0x18c18c18c18c000000000000000000000)], .inr [(20,0x18c18c18c18c000000000000000000)], .inr [(20,0x18c18c18c18c000000000000000000)], .inr [(19,0x18c18c18c18c18c000000000000000)], .inr [(19,0x18c18c18c18c000000000000000)], .inr [(18,0x18c18c18c000000000000000000)], .inr [(15,0x18c18c18c18c000)], .inr [(15,0x18c18c18c18c000)], .inr [(14,0x18c18c18c000000)], .inr [(14,0x18c18c18c000000)], .inr [(14,0x18c00000000000000000018c18c18c000000)], .inr [(14,0x18c18c18c18c)], .inr [(14,0x18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inr [.inr [(33,0x18c18c18c18c18c18c18c000000000000000000000000000000000000000000000000000)], .inr [(34,0x18c18c18c18c18c18c18c000000000000000000000000000000000000000000000000000000)], .inr [(34,0x18c18c18c18c18c18c18c000000000000000000000000000000000000000000000000000000)], .inr [(32,0x18c18c18c18c18c18c000000000000000000000000000000000000000000000000000000)], .inr [(32,0x18c18c18c18c18c18c18c000000000000000000000000000000000000000000000000)], .inr [(30,0x18c18c18c18c18c18c000000000000000000000000000000000000000000000000)], .inr [(30,0x18c18c18c18c18c18c000000000000000000000000000000000000000000000000)], .inr [(24,0x18c18c18c18c18c18c18c000000000000000000000000)], .inr [(24,0x18c18c18c18c18c18c18c000000000000000000000000)], .inr [(25,0x18c18c18c18c18c18c18c000000000000000000000000000)], .inr [(25,0x18c18c18c18c18c18c18c000000000000000000000000000)], .inr [(22,0x18c18c18c18c18c18c18c000000000000000000)], .inr [(22,0x18c18c18c18c18c18c18c000000000000000000)], .inr [(21,0x18c18c18c18c00318c000000000000000000000)], .inr [(20,0x18c18c18c18c18c18c000000000000000000)], .inr [(19,0x18c18c18c18c18c18c18c000000000)], .inr [(19,0x18c18c18c18c18c18c18c000000000)], .inr [(18,0x18c18c18c18c18c003000000000000)], .inr [(17,0x18c18c18c18c18c18c000000000)], .inr [(18,0x18c18c18c18c18c18c000000000000)], .inr [(16,0x18c18c18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(34,0x18c18c18c18c18c18c18c000000000000000000000000000000000000000000000000000000)], .inr [(34,0x18c18c18c18c18c18c18c000000000000000000000000000000000000000000000000000000)], .inr [(32,0x18c18c18c18c18c18c000000000000000000000000000000000000000000000000000000)], .inr [(32,0x18c18c18c18c18c18c18c000000000000000000000000000000000000000000000000)], .inr [(30,0x18c18c18c18c18c18c000000000000000000000000000000000000000000000000)], .inr [(30,0x18c18c18c18c18c18c000000000000000000000000000000000000000000000000)], .inr [(25,0x18c18c18c18c18c18c18c000000000000000000000000000)], .inr [(24,0x18c18c18c18c18c18c18c000000000000000000000000)], .inr [(25,0x18c18c18c18c18c18c18c000000000000000000000000000)], .inr [(25,0x18c18c18c18c18c18c18c000000000000000000000000000)], .inr [(22,0x18c18c18c18c18c18c18c18c000000000000000000)], .inr [(22,0x18c18c18c18c18c18c18c000000000000000000)], .inr [(21,0x18c18c18c18c18c18c000000000000000000000)], .inr [(20,0x18c18c18c18c18c18c000000000000000000)], .inr [(19,0x18c18c18c18c18c18c18c000000000)], .inr [(19,0x18c18c18c18c18c18c18c000000000)], .inr [(18,0x18c18c18c18c18c18c000000000000)], .inr [(17,0x18c18c18c18c18c18c000000000)], .inr [(18,0x18c18c18c18c18c18c000000000000)], .inr [(16,0x18c18c18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inr [.inr [(34,0x18c18c18c18c18c18c18c000000000000000000000000000000000000000000000000000000)], .inr [(34,0x18c18c18c18c18c18c18c000000000000000000000000000000000000000000000000000000)], .inr [(32,0x18c18c18c18c18c18c000000000000000000000000000000000000000000000000000000)], .inr [(32,0x18c18c18c18c18c18c18c000000000000000000000000000000000000000000000000)], .inr [(30,0x18c18c18c18c18c18c000000000000000000000000000000000000000000000000)], .inr [(30,0x18c18c18c18c18c18c000000000000000000000000000000000000000000000000)], .inr [(26,0x18c18c18c18c18c18c18c000000000000000000000000000000)], .inr [(24,0x18c18c18c18c18c18c18c000000000000000000000000)], .inr [(25,0x18c18c18c18c18c18c18c000000000000000000000000000)], .inr [(25,0x18c18c18c18c18c18c18c000000000000000000000000000)], .inr [(22,0x18c18c18c18c18c18c18c18c000000000000000000)], .inr [(22,0x18c18c18c18c18c18c18c000000000000000000)], .inr [(21,0x18c18c18c18c18c18c000000000000000000000)], .inr [(20,0x18c18c18c18c18c18c000000000000000000)], .inr [(19,0x18c18c18c18c18c18c18c000000000)], .inr [(19,0x18c18c18c18c18c18c18c000000000)], .inr [(18,0x18c18c18c18c18c18c000000000000)], .inr [(17,0x18c18c18c18c18c18c000000000)], .inr [(18,0x18c18c18c18c18c18c000000000000)], .inr [(16,0x18c18c18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []]])
private def part1 : List Nat × StartCommands :=
  ([4642, 4644, 4674, 4676, 4680, 4688],[.inr [.inr [(34,0x18c18c18c18c18c18c18c000000000000000000000000000000000000000000000000000000)], .inr [(32,0x18c18c18c18c18c18c000000000000000000000000000000000000000000000000000000)], .inr [(32,0x18c18c18c18c18c18c000000000000000000000000000000000000000000000000000000)], .inr [(32,0x18c18c18c18c18c18c18c000000000000000000000000000000000000000000000000)], .inr [(30,0x18c18c18c18c18c18c000000000000000000000000000000000000000000000000)], .inr [(30,0x18c18c18c18c18c18c000000000000000000000000000000000000000000000000)], .inr [(25,0x18c00000018c18c18c18c18c18c18c000000000000000000000000000)], .inr [(24,0x18c18c18c18c18c18c18c000000000000000000000000)], .inr [(23,0x18c18c18c18c18c18c18c000000000000000000000)], .inr [(25,0x18c18c00518c18c18c18c000000000000000000000000000)], .inr [(22,0x18c18c18c18c18c18c18c18c000000000000000000)], .inr [(22,0x18c18c18c18c18c18c18c000000000000000000)], .inr [(21,0x18c18c18c18c18c18c000000000000000000000)], .inr [(20,0x18c18c18c18c18c18c000000000000000000)], .inr [(19,0x18c18c18c18c18c18c18c000000000)], .inr [(19,0x18c18c18c18c18c18c18c000000000)], .inr [(18,0x18c18c18c18c18c18c000000000000)], .inr [(17,0x18c18c18c18c18c18c000000000)], .inr [(18,0x18c18c18c18c18c18c000000000000)], .inr [(16,0x18c00000018c18c18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inr [.inr [(34,0x18c18c18c18c18c18c18c000000000000000000000000000000000000000000000000000000)], .inr [(32,0x18c18c18c18c18c18c000000000000000000000000000000000000000000000000000000)], .inr [(32,0x18c18c18c18c18c18c000000000000000000000000000000000000000000000000000000)], .inr [(32,0x18c18c18c18c18c18c18c000000000000000000000000000000000000000000000000)], .inr [(30,0x18c18c18c18c18c18c000000000000000000000000000000000000000000000000)], .inr [(30,0x18c18c18c18c18c18c000000000000000000000000000000000000000000000000)], .inr [(26,0x18c18c18c18c18c18c18c18c000000000000000000000000000000)], .inr [(23,0x18c18c18c18c18c18c18c000000000000000000000)], .inr [(24,0x18c18c18c18c18c18c18c000000000000000000000000)], .inr [(25,0x18c18c00518c18c18c18c000000000000000000000000000)], .inr [(22,0x18c18c18c18c18c18c18c18c000000000000000000)], .inr [(22,0x18c18c18c18c18c18c18c000000000000000000)], .inr [(21,0x18c18c18c18c18c18c000000000000000000000)], .inr [(20,0x18c18c18c18c18c18c000000000000000000)], .inr [(19,0x18c18c18c18c18c18c18c000000000)], .inr [(19,0x18c18c18c18c18c18c18c000000000)], .inr [(18,0x18c18c18c18c18c18c000000000000)], .inr [(17,0x18c18c18c18c18c18c000000000)], .inr [(18,0x18c18c18c18c18c18c000000000000)], .inr [(16,0x18c18c18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(32,0x18c18c18c18c18c18c18c000000000000000000000000000000000000000000000000)], .inr [(30,0x18c18c18c18c18c18c000000000000000000000000000000000000000000000000)], .inr [(30,0x18c18c18c18c18c18c000000000000000000000000000000000000000000000000)], .inr [(30,0x18c18c18c18c18c18c000000000000000000000000000000000000000000000000)], .inr [(25,0x18c18c18c18c18c18c18c000000000000000000000000000)], .inr [(24,0x18c18c18c18c18c18c18c000000000000000000000000)], .inr [(23,0x18c18c18c18c18c18c18c000000000000000000000)], .inr [(25,0x18c18c18c18c18c18c18c000000000000000000000000000)], .inr [(24,0x18c18c18c18c18c18c18c000000000000000000000000)], .inr [(22,0x18c18c18c18c18c18c18c000000000000000000)], .inr [(21,0x18c18c18c18c18c18c000000000000000000000)], .inr [(20,0x18c18c18c18c18c18c000000000000000000)], .inr [(19,0x18c18c18c18c18c18c18c000000000)], .inr [(19,0x18c18c18c18c18c18c18c000000000)], .inr [(18,0x18c18c18c18c18c18c000000000000)], .inr [(17,0x18c18c18c18c18c18c000000000)], .inr [(18,0x18c18c18c18c18c18c000000000000)], .inr [(16,0x18c18c18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c)], .inr [(14,0x18c00000000018c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inr [.inr [(32,0x18c18c18c18c18c18c18c000000000000000000000000000000000000000000000000)], .inr [(30,0x18c18c18c18c18c18c000000000000000000000000000000000000000000000000)], .inr [(30,0x18c18c18c18c18c18c000000000000000000000000000000000000000000000000)], .inr [(30,0x18c18c18c18c18c18c000000000000000000000000000000000000000000000000)], .inr [(26,0x18c18c18c18c18c18c18c000000000000000000000000000000)], .inr [(23,0x18c18c18c18c18c18c18c000000000000000000000)], .inr [(24,0x18c18c18c18c18c18c18c000000000000000000000000)], .inr [(24,0x18c18c18c18c18c18c18c000000000000000000000000)], .inr [(25,0x18c18c18c18c18c18c18c000000000000000000000000000)], .inr [(22,0x18c18c18c18c18c18c18c18c000000000000000000)], .inr [(21,0x18c18c18c18c18c18c000000000000000000000)], .inr [(20,0x18c18c18c18c18c18c000000000000000000)], .inr [(19,0x18c18c18c18c18c18c18c000000000)], .inr [(19,0x18c18c18c18c18c18c18c000000000)], .inr [(18,0x18c18c18c18c18c18c000000000000)], .inr [(17,0x18c18c18c18c18c18c000000000)], .inr [(18,0x18c18c18c18c18c18c000000000000)], .inr [(16,0x18c18c18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(30,0x18c18c18c18c18c18c000000000000000000000000000000000000000000000000)], .inr [(30,0x18c18c18c18c18c18c000000000000000000000000000000000000000000000000)], .inr [(28,0x18c18c18c18c18c000000000000000000000000000000000000000000000000)], .inr [(28,0x18c18c18c18c18c000000000000000000000000000000000000000000000000)], .inr [(24,0x18c18c18c18c00318c000000000000000000000000000000)], .inr [(21,0x18c18c18c18c18c18c000000000000000000000)], .inr [(21,0x18c18c18c18c18c18c000000000000000000000)], .inr [(22,0x18c18c18c18c18c18c000000000000000000000000)], .inr [(22,0x18c18c18c18c18c18c000000000000000000000000)], .inr [(20,0x18c18c18c18c18c18c000000000000000000)], .inr [(20,0x18c18c18c18c18c18c000000000000000000)], .inr [(18,0x18c18c18c18c18c000000000000000000)], .inr [(17,0x18c18c18c18c18c18c000000000)], .inr [(17,0x18c18c18c18c18c18c000000000)], .inr [(16,0x18c18c18c18c18c000000000000)], .inr [(15,0x18c18c18c18c18c000000000)], .inr [(16,0x18c18c18c18c18c000000000000)], .inr [(14,0x18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c)], .inr [(12,0x18c18c18c18c18c)], .inr [(12,0x18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inr [.inr [(30,0x18c18c18c18c18c18c000000000000000000000000000000000000000000000000)], .inr [(30,0x18c18c18c18c18c18c000000000000000000000000000000000000000000000000)], .inr [(28,0x18c18c18c18c18c000000000000000000000000000000000000000000000000)], .inr [(28,0x18c18c18c18c18c000000000000000000000000000000000000000000000000)], .inr [(23,0x18c18c18c18c18c18c000000000000000000000000000)], .inr [(22,0x18c18c18c18c18c18c000000000000000000000000)], .inr [(22,0x18c18c18c18c18c18c000000000000000000000000)], .inr [(22,0x18c18c18c18c18c18c000000000000000000000000)], .inr [(22,0x18c18c18c18c18c18c000000000000000000000000)], .inr [(20,0x18c18c18c18c18c18c18c000000000000000000)], .inr [(20,0x18c00000018c18c18c18c18c18c000000000000000000)], .inr [(19,0x18c18c18c18c18c000000000000000000000)], .inr [(17,0x18c18c18c18c18c18c000000000)], .inr [(17,0x18c18c18c18c18c18c000000000)], .inr [(16,0x18c18c18c18c18c000000000000)], .inr [(15,0x18c18c18c18c18c000000000)], .inr [(16,0x18c18c18c18c18c000000000000)], .inr [(14,0x18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c)], .inr [(12,0x18c18c18c18c18c)], .inr [(12,0x18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383]])
private def part2 : List Nat × StartCommands :=
  ([4738, 4740, 4744, 4752, 4768, 5132],[.inr [.inr [(25,0x18c18c18c18c18c18c18c18c000000000000000000000000000)], .inr [(24,0x18c18c00000000000000000018c18c18c18c18c18c18c18c000000000000000000000000)], .inr [(23,0x18c18c18c18c18c18c18c000000000000000000000)], .inr [(25,0x18c18c18c18c18c18c18c000000000000000000000000000)], .inr [(24,0x18c18c18c18c18c18c18c000000000000000000000000)], .inr [(22,0x18c18c18c18c18c18c18c18c000000000000000000)], .inr [(21,0x18c18c18c18c18c18c18c18c000000000000000)], .inr [(20,0x18c18c18c18c18c18c000000000000000000)], .inr [(19,0x18c18c18c18c18c18c000000000000000)], .inr [(19,0x18c00000000000000000000018c18c18c18c18c18c18c000000000)], .inr [(18,0x18c18c18c18c18c18c000000000000)], .inr [(17,0x18c18c18c18c18c18c000000000)], .inr [(18,0x18c18c18c18c18c18c000000000000)], .inr [(16,0x18c18c18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inr [.inr [(26,0x18c18c18c18c18c18c18c18c000000000000000000000000000000)], .inr [(23,0x18c18c18c18c18c18c18c000000000000000000000)], .inr [(24,0x18c18c18c18c18c18c18c18c000000000000000000000000)], .inr [(24,0x18c18c18c18c18c18c18c18c000000000000000000000000)], .inr [(25,0x18c18c18c18c18c18c18c18c000000000000000000000000000)], .inr [(21,0x18c18c18c18c18c18c18c18c000000000000000)], .inr [(22,0x18c18c18c18c18c18c18c18c000000000000000000)], .inr [(20,0x18c18c18c18c18c18c18c000000000000000000)], .inr [(19,0x18c18c18c18c18c18c000000000000000)], .inr [(19,0x18c18c18c18c18c18c18c000000000)], .inr [(18,0x18c18c18c18c18c18c18c000000000000)], .inr [(17,0x18c18c18c18c18c18c000000000)], .inr [(18,0x18c00000018c18c18c18c18c18c000000000000)], .inr [(16,0x18c18c18c18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(24,0x18c18c18c18c18c003000000000000000000000000000000)], .inr [(21,0x18c18c18c18c18c18c000000000000000000000)], .inr [(21,0x18c18c18c18c18c18c000000000000000000000)], .inr [(22,0x18c18c18c18c18c18c000000000000000000000000)], .inr [(22,0x18c18c18c18c18c18c000000000000000000000000)], .inr [(19,0x18c18c18c18c18c18c000000000000000)], .inr [(19,0x18c00000000018c18c18c18c18c18c18c000000000000000)], .inr [(19,0x18c18c00000018c18c18c18c18c18c18c000000000000000000000)], .inr [(17,0x18c18c18c18c18c000000000000000)], .inr [(17,0x18c18c18c18c18c18c000000000)], .inr [(17,0x18c00018c00000000018c18c18c18c18c18c000000000)], .inr [(15,0x18c18c18c18c18c000000000)], .inr [(16,0x18c18c18c18c18c000000000000)], .inr [(14,0x18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c)], .inr [(12,0x18c18c18c18c18c)], .inr [(12,0x18c00000000018c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inr [.inr [(23,0x18c00000018c18c18c18c18c18c000000000000000000000000000)], .inr [(22,0x18c18c18c18c18c18c000000000000000000000000)], .inr [(22,0x18c18c18c18c18c18c000000000000000000000000)], .inr [(22,0x18c18c18c18c18c18c000000000000000000000000)], .inr [(22,0x18c18c18c18c18c18c000000000000000000000000)], .inr [(19,0x18c18c18c18c18c18c000000000000000)], .inr [(19,0x18c00000018c18c18c18c18c18c000000000000000)], .inr [(18,0x18c18c18c18c18c000000000000000000)], .inr [(18,0x18c00000018c18c18c18c18c000000000000000000)], .inr [(17,0x18c18c18c18c18c18c000000000)], .inr [(17,0x18c18c18c18c18c18c000000000)], .inr [(16,0x18c18c18c18c18c000000000000)], .inr [(16,0x18c18c18c18c18c000000000000)], .inr [(14,0x18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c)], .inr [(12,0x18c18c18c18c18c)], .inr [(12,0x18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inr [.inr [(23,0x18c18c18c18c18c18c000000000000000000000000000)], .inr [(21,0x18c18c18c18c18c18c000000000000000000000)], .inr [(21,0x18c18c18c18c18c18c000000000000000000000)], .inr [(23,0x18c18c18c18c18c18c000000000000000000000000000)], .inr [(23,0x18c18c18c18c18c18c000000000000000000000000000)], .inr [(19,0x18c00000000000000018c18c18c18c18c18c18c000000000000000)], .inr [(19,0x18c18c18c18c18c18c000000000000000)], .inr [(18,0x18c18c18c18c18c000000000000000000)], .inr [(17,0x18c18c18c18c18c000000000000000)], .inr [(17,0x18c18c18c18c18c18c000000000)], .inr [(17,0x18c18c18c18c18c18c000000000)], .inr [(16,0x18c18c18c18c18c000000000000)], .inr [(15,0x18c18c18c18c18c000000000)], .inr [(14,0x18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c)], .inr [(12,0x18c18c18c18c18c)], .inr [(12,0x18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inr [.inr [(18,0x18c18c18c18c18c18c18c000000)], .inr [(20,0x18c18c18c18c18c18c18c18c000000000000)], .inr [(19,0x18c18c18c18c18c18c18c18c000000000)], .inr [(17,0x18c18c18c18c18c18c000000000)], .inr [(18,0x18c18c18c18c18c18c18c18c000000)], .inr [(16,0x18c18c18c18c18c18c18c000000)], .inr [(17,0x18c18c18c18c18c18c000000000)], .inr [(16,0x18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c)], .inr [(14,0x18c00000000018c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inr [], .inr [], .inr [], .inr [], .inr []]])
private def part3 : List Nat × StartCommands :=
  ([5138, 5140, 5154, 5156, 5186, 5188],[.inr [.inr [(19,0x18c18c18c18c18c18c18c000000000)], .inr [(18,0x18c18c18c18c18c18c18c000000)], .inr [(17,0x18c18c18c18c18c18c000000000)], .inr [(17,0x18c18c18c18c18c18c18c000)], .inr [(16,0x18c18c18c18c18c18c000000)], .inr [(16,0x18c18c18c18c18c18c000000)], .inr [(16,0x18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inr [.inr [(19,0x18c18c18c18c18c18c18c000000000)], .inr [(18,0x18c18c18c18c18c18c18c000000)], .inr [(17,0x18c18c18c18c18c18c000000000)], .inr [(17,0x18c18c18c18c18c18c18c000)], .inr [(16,0x18c18c18c18c18c18c000000)], .inr [(16,0x18c18c18c18c18c18c000000)], .inr [(16,0x18c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(19,0x18c00000000000018c00018c18c18c18c18c18c18c000000000)], .inr [(18,0x18c18c18c18c18c18c000000000000)], .inr [(17,0x18c18c18c18c18c18c18c000000000)], .inr [(18,0x18c18c18c18c18c18c18c000000)], .inr [(17,0x18c18c18c18c18c18c000000000)], .inr [(16,0x18c18c18c18c18c18c000000)], .inr [(16,0x18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inr [.inr [(19,0x18c18c18c18c18c18c18c18c000000000)], .inr [(18,0x18c18c18c18c18c18c000000000000)], .inr [(17,0x18c18c18c18c18c18c000000000)], .inr [(18,0x18c18c18c18c18c18c18c000000)], .inr [(17,0x18c18c18c18c18c18c000000000)], .inr [(16,0x18c18c18c18c18c18c000000)], .inr [(16,0x18c00000000000018c00018c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inr [], .inr [], .inr []],
  .inr [.inr [(17,0x18c18c18c18c18c18c18c18c000)], .inr [(16,0x18c18c18c18c18c18c18c000000)], .inr [(15,0x18c18c18c18c18c18c18c000)], .inr [(16,0x18c18c18c18c18c18c00018c18c18c18c18c18c000000)], .inr [(16,0x18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inr [.inr [(17,0x18c18c18c18c18c18c18c000)], .inr [(16,0x18c18c18c18c18c18c000000)], .inr [(15,0x18c18c18c18c18c18c18c000)], .inr [(16,0x18c18c00000000018c18c18c18c18c18c000000)], .inr [(16,0x18c00000000000018c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inr [], .inr []]])
private def part4 : List Nat × StartCommands :=
  ([5192, 5200, 5250, 5252, 5256, 5264],[.inr [.inr [(16,0x18c18c18c18c18c18c000000)], .inr [(16,0x18c18c18c18c18c18c000000)], .inr [(14,0x18c00018c18c18c18c18c000000)], .inr [(15,0x18c18c18c18c18c000000000)], .inr [(14,0x18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c)], .inr [(12,0x18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inr [.inr [(15,0x18c18c18c18c18c18c000)], .inr [(15,0x18c18c18c18c18c18c000)], .inr [(14,0x18c18c18c18c18c000000)], .inr [(14,0x18c18c18c18c18c000000)], .inr [(14,0x18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inr [.inr [(16,0x18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inr [.inr [(16,0x18c00000000000000000000000018c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inr []],
  .inr [.inr [(14,0x18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c)], .inr [(12,0x18c18c18c18c18c)], .inr [(12,0x18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inr [.inr [(14,0x18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c)], .inr [(12,0x18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383]])
private def part5 : List Nat × StartCommands :=
  ([5280, 5378, 5380, 5392, 5440, 6216],[.inr [.inr [(14,0x18c00000000000000000000018c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c)], .inr [(12,0x18c18c18c18c18c)], .inr [(12,0x18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inr [.inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inr [.inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inr [.inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inr [.inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inl 383])
private def part6 : List Nat × StartCommands :=
  ([6224, 6280, 6288, 6304, 6416, 6464],[.inl 383,
  .inl 383,
  .inl 383,
  .inl 383,
  .inl 383,
  .inl 383])
private def part7 : List Nat × StartCommands :=
  ([6664, 6672, 6688, 6720, 6784, 7176],[.inl 383,
  .inl 383,
  .inl 383,
  .inl 383,
  .inl 383,
  .inl 383])
private def part8 : List Nat × StartCommands :=
  ([7184, 7200, 7232, 7296, 7424],[.inl 383,
  .inl 383,
  .inl 383,
  .inl 383,
  .inl 383])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check0 : checkPackedFirst [10, 48, 192, 768, 4392] tables part0 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check1 : checkPackedFirst [10, 48, 192, 768, 4392] tables part1 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check2 : checkPackedFirst [10, 48, 192, 768, 4392] tables part2 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check3 : checkPackedFirst [10, 48, 192, 768, 4392] tables part3 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check4 : checkPackedFirst [10, 48, 192, 768, 4392] tables part4 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check5 : checkPackedFirst [10, 48, 192, 768, 4392] tables part5 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check6 : checkPackedFirst [10, 48, 192, 768, 4392] tables part6 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check7 : checkPackedFirst [10, 48, 192, 768, 4392] tables part7 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check8 : checkPackedFirst [10, 48, 192, 768, 4392] tables part8 = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec 0 3 [10, 48, 192, 768, 4392] := by
  rw [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec]
  refine verified_parts [10, 48, 192, 768, 4392] tables [part0, part1, part2, part3, part4, part5, part6, part7, part8] (by decide +kernel) (by decide +kernel) ?_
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

end E19InsideThirteenFourCheckedPart372

open OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5

namespace E19InsideThirteenFourCheckedPart419

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.Palette := [(56736829773824, [(30,0x80024400408a0100128082048840812088004501201120010444004110840842402010882003100080c200203040080c0a4802480820910200228100089088422280005402001440010508200128200049040012210003201000c220002a20000a2), (8,0x1003200400c201803040080b001002880100a100202500010920)]),
(31149714887684, [(30,0x40024800408c005022820004c000812810004880009208040450200110802042800810900204220040c810083104000c210003040020c08280250090092100024201008a000222402008881201480080511060142810048a0000c208202a00020a2), (7,0x8c800043100020c208023041000a200012840830940)]),
(97041397950470, [(30,0x82c00080a10020250080092004024400808a0040128000848800812080104501081120400444102110804042400410884003101000c204103041000c0801025001209100022280040888220148800051200012800204880080c810002a00100a2), (3,0x100c800803100008c10)]),
(55356819261972, [(30,0xa48000291004022800084a020092220104820201120004444020110a00042800090904004220100d000103200120c4004230220809400102488000910020228020888a00015004005201001440020508012124004048a0080c200882a00400a2), (6,0x103100002c20010b040800a401002880010a10)]),
(2246271178905, [(30,0x404248040091040422800104c011012220004820101140490444004110a000428110108a0003400040c802003100940c10010302010094010024810009120002420060890050222002052010014280004a005012400404890000c201002a00080a2), (7,0x100c800043100040c208003040410b000202900050a20)]),
(28900102185630, [(30,0x4002500080910002a2800024a002012220024821001140400448100911000844200410a00124220040d000083200020c400023080200c0a000250004092000224400409081002240008888300150400051020212880004900200c208002a00020a2), (6,0x2b200100c40000b080002c10000a880002a10)]),
(97110318678431, [(30,0x422880008a10008250004092008023000028a000213000104a01001220140482002114004844820010a080042420010882003408000c404403040010940080244000890800422201005208001442000509000128800049000812201003200080a8), (3,0x1000c400103080400c10)]),
(107241898004769, [(30,0x2002500400920100a4400608c001013002004882001208100450002112000244400811080044244000c820003080008c084002500020920100244040090884022400088880201500020520800144200050804012800084900080c800082a04000a2), (5,0x800c800103080200b002402880010a10)]),
(5673652984995, [(28,0x13200200c200103040004b00004248000491020023006004a002012200044821001140008448002111000844200410880803400010c40020304020091008024220108a0010224800088a00015000104a02000c810002a10000a2)]),
(1926878052521, [(24,0x23100200c202002c02000a4000224400088a00021300004448002111000844280010a100042402010880203400400c0800822800088882001440008508800128008049020012200103200080a2)]),
(4009352638766, [(13,0x2000c2000830401008c004022800104c010010908004220100d000083104000c104003021000542400124)]),
(2982063129406, [(22,0x23200400c200042c00220a4000424804008c004022804004a0004114008044800211104004220020c801003100400c100202282000890400150800051000812808004890000c8)]),
(66053706391616, [(7,0x800c8000231000084240008d0100032008008900040c8)]),
(57537741839687, [(13,0x8c800023041000b000012900080920002120a00045020010a00044240400c8020022400105402000c8)]),
(58689403505611, [(10,0x203100010b0002029000024c000810a0400304200091000222840005401000c8)]),
(39051081036109, [(9,0x200b000102900004a20010230080042800110900083400200c10020122)]),
(9422659692879, [(24,0xb200010a40040288008091000823000208a00041220080482002114010042801010900404220800c2001024404009080802240200888800150008051002012400084880200c801003080200a8)]),
(63880048091352, [(8,0x23100002a2004024800208c0001128000844408010a0080308)]),
(62140410693731, [(8,0x4003080020a402001280200444004110900030820005080080a2)]),
(21874623515748, [(5,0x80a4000193002003080008540004122)]),
(44928656901734, [(3,0x8008c002008a0010124)]),
(57880657706216, [(3,0x10024210008a0010124)]),
(31499497360373, [(6,0x10029002008c000091200204440200c20004124)]),
(55356819786260, [(3,0x800a40000a480004308)])]

private def part0 : List Nat × StartCommands :=
  ([4258, 4264, 4290, 4296, 4364, 4370],[.inr [.inr [(40,0x1a800000000000019c00000000019818c18c00000000000000002802800000000000000000000000000000000001c01c000000000000000018018), (3,0x0)], .inl 11, .inl 11, .inr [(40,0x1a800000000000019c00000019800018c18c18c18c00000000000000000000002802800000000000000000000000000001c01c000000000), (1,0x0)], .inr [(39,0x1a800000000000019c00000000018c18c18c00000000000000000000002802800000000000000000000000000001c01c000000000)], .inr [(38,0x1a800000000000019c00000019800018c18c18c18c00000000000000000000002802800000000000000000000000000001c01c)], .inr [(38,0x1a800000000000019c00000019800018c18c18c18c00000000000000000000002802800000000000000000000000000001c01c)], .inr [(36,0x1a800000000000019c00000000018c18c18c00000000000000000000002802800000000000000000000000000001c01c)], .inr [(36,0x1a800000000000019c00019800018c18c18c00000000000000000000002802800000000000000000000000000001c01c)], .inl 15, .inl 15, .inr [(34,0x1a800000000019c00000000019800018c18c18c18c000000000000000000000028028000000000000000000000)], .inr [(32,0x1a800000000000000000019800018c18c18c000000000000000000000028028000000000000000000000)], .inr [(31,0x1a800000000019c00000000019800018c18c18c18c000000000000000000000028028000000000000)], .inr [(31,0x1a800000000019c00000000019800018c18c18c18c000000000000000000000028028000000000000)], .inr [(29,0x1a800000000000000000019800018c18c18c000000000000000000000028028000000000000)], .inr [(29,0x1a800000019c00000000019800018c18c18c000000000000000000000028028000000000000)], .inr [(28,0x1a800000000019c00000000019800018c18c18c18c000000000000000000000000028028)], .inr [(28,0x1a800000000019c00000000019800018c18c18c18c000000000000000000000000028028)], .inr [(26,0x1a800000000000000000000018c18c18c18c000000000000000000000000028028)], .inr [(26,0x1a800000019c00000019800018c18c18c18c000000000000000000000000028028)], .inr [(26,0x1a800000019c00000019800018c18c18c18c000000000000000000000000028028)], .inr [(26,0x1a800000019c00000019800018c18c18c18c000000000000000000000000028028)], .inl 27, .inl 27, .inr [(23,0x1a800000000000019c00000000019800018c18c18c18c000000000000000)], .inr [(20,0x19c00000000019800018c18c18c000000000000)], .inr [(19,0x1a800000000000019c00000000019800018c18c18c18c000)], .inr [(19,0x1a800000000000019c00000000019800018c18c18c18c000)], .inr [(16,0x19c00000000019800018c18c18c)], .inr [(17,0x1a800000000000019c00000000019800018c18c18c000)], .inr [(16,0x19c00000000019800018c18c18c)], .inr [(16,0x1a800000000000019c00000000019800718c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inr [(10,0x1a800000000019c000000198)], .inl 395, .inr [(7,0x1a800000019c)], .inr [(7,0x1a800000019c)], .inr [(7,0x1a800000019c)], .inl 399, .inr [(4,0x1a8)], .inr [(4,0x1a8)], .inr [(4,0x1a8)], .inr [(5,0x1a8)], .inl 411, .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(40,0x1a800000000000019c00000000019818c18c00000000000000002802800000000000000000000000000000000001c01c000000000000000018018), (3,0x0)], .inl 11, .inl 11, .inr [(39,0x1a800000000000019c00000019800018c18c00000000000000000000002802800000000000000000000000000001c01c000000000)], .inr [(39,0x1a800000000000019c00000019800018c18c00000000000000000000002802800000000000000000000000000001c01c000000000)], .inr [(36,0x1a800000000000019c00000019800018c18c00000000000000000000002802800000000000000000000000000001c01c)], .inr [(36,0x1a800000000000019c00000019800018c18c00000000000000000000002802800000000000000000000000000001c01c)], .inr [(34,0x1a800000000000019c00000000018c00000000000000000000002802800000000000000000000000000001c01c)], .inr [(34,0x1a800000000000019c00019800018c00000000000000000000002802800000000000000000000000000001c01c)], .inl 15, .inl 15, .inr [(32,0x1a800000000019c00000000019800018c18c000000000000000000000028028000000000000000000000)], .inr [(32,0x1a800000000019c00000000019800018c18c000000000000000000000028028000000000000000000000)], .inr [(29,0x1a800000000019c00000000019800018c18c000000000000000000000028028000000000000)], .inr [(29,0x1a800000000019c00000000019800018c18c000000000000000000000028028000000000000)], .inr [(27,0x1a800000000000000000019800018c000000000000000000000028028000000000000)], .inr [(27,0x1a800000019c00000000019800018c000000000000000000000028028000000000000)], .inr [(26,0x1a800000000019c00000000019800018c18c000000000000000000000000028028)], .inr [(26,0x1a800000000019c00000000019800018c18c000000000000000000000000028028)], .inr [(24,0x1a800000000000000000000018c18c000000000000000000000000028028)], .inr [(24,0x1a800000019c00000019800018c18c000000000000000000000000028028)], .inr [(24,0x1a800000019c00000019800018c18c000000000000000000000000028028)], .inr [(24,0x1a800000019c00000019800018c18c000000000000000000000000028028)], .inl 27, .inl 27, .inr [(20,0x1a800000000000019c00000000019800018c18c000000000000)], .inr [(21,0x1a800000000000019c00000000019800018c18c000000000000000)], .inr [(16,0x1a800000000000019c00000000019800018c18c)], .inr [(17,0x1a800000000000019c00000000019800018c18c000)], .inr [(15,0x19c00000000019800018c000)], .inr [(15,0x1a800000000000019c00000000019800018c000)], .inr [(16,0x1a800000000000019c00000000019800018c18c)], .inr [(14,0x1a800000000000019c00000000019818c18c)], .inl 383, .inl 383, .inr [(10,0x1a800000000019c000000198)], .inl 395, .inr [(7,0x1a800000019c)], .inr [(7,0x1a800000019c)], .inr [(7,0x1a800000019c)], .inl 399, .inr [(4,0x1a8)], .inr [(4,0x1a8)], .inr [(4,0x1a8)], .inr [(5,0x1a8)], .inl 411, .inr [], .inr [], .inr [], .inr []],
  .inr [.inl 11, .inl 11, .inr [(40,0x1a800000000000019c00000019800018c18c18c18c00000000000000000000002802800000000000000000000000000001c01c000000000), (1,0x0)], .inr [(40,0x1a800000000000019c00000019800018c18c18c18c00000000000000000000002802800000000000000000000000000001c01c000000)], .inr [(38,0x1a800000000000019c00000000018c18c18c00000000000000000000002802800000000000000000000000000001c01c000000)], .inr [(38,0x1a800000000000019c00000019800018c18c18c18c00000000000000000000002802800000000000000000000000000001c01c)], .inr [(36,0x1a800000000000019c00000000018c18c18c00000000000000000000002802800000000000000000000000000001c01c)], .inr [(36,0x1a800000000000019c00019800018c18c18c00000000000000000000002802800000000000000000000000000001c01c)], .inl 15, .inl 15, .inr [(34,0x1a800000000019c00000000019800018c18c18c18c000000000000000000000028028000000000000000000000)], .inr [(33,0x1a800000000019c00000000019800018c18c18c18c000000000000000000000028028000000000000000000)], .inr [(31,0x1a800000000000000000019800018c18c18c000000000000000000000028028000000000000000000)], .inr [(31,0x1a800000000019c00000000019800018c18c18c18c000000000000000000000028028000000000000)], .inr [(29,0x1a800000000000000000019800018c18c18c000000000000000000000028028000000000000)], .inr [(29,0x1a800000019c00000000019800018c18c18c000000000000000000000028028000000000000)], .inr [(28,0x1a800000000019c00000000019800018c18c18c18c000000000000000000000000028028)], .inr [(28,0x1a800000000019c00000000019800018c18c18c18c000000000000000000000000028028)], .inr [(26,0x1a800000000000000000000018c18c18c18c000000000000000000000000028028)], .inr [(26,0x1a800000019c00000019800018c18c18c18c000000000000000000000000028028)], .inr [(26,0x1a800000019c00000019800018c18c18c18c000000000000000000000000028028)], .inr [(26,0x1a800000019c00000019800018c18c18c18c000000000000000000000000028028)], .inl 27, .inl 27, .inr [(22,0x1a800000000000019c00000000019800018c18c18c18c000000000000)], .inr [(21,0x1a800000000000019c00000000019800018c18c18c18c000000000)], .inr [(18,0x19c00000000019800018c18c18c000000)], .inr [(20,0x1a800000000000019c00000000019800018c18c18c18c000000)], .inr [(17,0x19c00000000019800018c18c18c000)], .inr [(18,0x1a800000000000019c00000000019800018c18c18c000000)], .inr [(16,0x19c00000000019800018c18c18c)], .inr [(16,0x1a800000000000019c00000000019800718c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inr [(10,0x1a800000000019c000000198)], .inl 395, .inr [(7,0x1a800000019c)], .inr [(7,0x1a800000019c)], .inr [(7,0x1a800000019c)], .inl 399, .inr [(4,0x1a8)], .inr [(4,0x1a8)], .inr [(4,0x1a8)], .inr [(5,0x1a8)], .inl 411, .inr [], .inr [], .inr [], .inr []],
  .inr [.inl 11, .inl 11, .inr [(38,0x1a800000000000019c00000019800018c18c00000000000000000000002802800000000000000000000000000001c01c000000)], .inr [(38,0x1a800000000000019c00000019800018c18c00000000000000000000002802800000000000000000000000000001c01c000000)], .inr [(37,0x1a800000000000019c00000000018c00000000000000000000002802800000000000000000000000000001c01c000000000)], .inr [(36,0x1a800000000000019c00000019800018c18c00000000000000000000002802800000000000000000000000000001c01c)], .inr [(36,0x1a800000000000019c00000019800018c18c00000000000000000000002802800000000000000000000000000001c01c)], .inr [(34,0x1a800000000000019c00019800018c00000000000000000000002802800000000000000000000000000001c01c)], .inl 15, .inl 15, .inr [(31,0x1a800000000019c00000000019800018c18c000000000000000000000028028000000000000000000)], .inr [(31,0x1a800000000019c00000000019800018c18c000000000000000000000028028000000000000000000)], .inr [(30,0x1a800000000000000000019800018c000000000000000000000028028000000000000000000000)], .inr [(29,0x1a800000000019c00000000019800018c18c000000000000000000000028028000000000000)], .inr [(29,0x1a800000000019c00000000019800018c18c000000000000000000000028028000000000000)], .inr [(27,0x1a800000019c00000000019800018c000000000000000000000028028000000000000)], .inr [(26,0x1a800000000019c00000000019800018c18c000000000000000000000000028028)], .inr [(26,0x1a800000000019c00000000019800018c18c000000000000000000000000028028)], .inr [(24,0x1a800000000000000000000018c18c000000000000000000000000028028)], .inr [(24,0x1a800000019c00000019800018c18c000000000000000000000000028028)], .inr [(24,0x1a800000019c00000019800018c18c000000000000000000000000028028)], .inr [(24,0x1a800000019c00000019800018c18c000000000000000000000000028028)], .inl 27, .inl 27, .inr [(18,0x1a800000000000019c00000000019800018c18c000000)], .inr [(19,0x1a800000000000019c00000000019800018c18c000000000)], .inr [(18,0x19c00000000019800018c000000000000)], .inr [(17,0x1a800000000000019c00000000019800018c18c000)], .inr [(18,0x1a800000000000019c00000000019800018c18c000000)], .inr [(16,0x1a800000000000019c00000000019800018c000000)], .inr [(16,0x1a800000000000019c00000000019800018c18c)], .inr [(14,0x1a800000000000019c00000000019818c18c)], .inl 383, .inl 383, .inr [(10,0x1a800000000019c000000198)], .inl 395, .inr [(7,0x1a800000019c)], .inr [(7,0x1a800000019c)], .inr [(7,0x1a800000019c)], .inl 399, .inr [(4,0x1a8)], .inr [(4,0x1a8)], .inr [(4,0x1a8)], .inr [(5,0x1a8)], .inl 411, .inr [], .inr [], .inr [], .inr []],
  .inl 11,
  .inl 11])
private def part1 : List Nat × StartCommands :=
  ([4386, 4388, 4392, 4418, 4420, 4424],[.inr [.inr [(38,0x1a800000000000019c00019800000018c18c18c18c00000000000000000000000000002802800000000000000000000001c01c)], .inr [(36,0x1a800000000000019c00000000018c18c18c00000000000000000000000000002802800000000000000000000001c01c)], .inr [(36,0x1a800000000000019c19800000018c18c18c00000000000000000000000000002802800000000000000000000001c01c)], .inl 15, .inl 15, .inr [(35,0x1a800000000019c00000019800000018c18c18c18c000000000000000000000000000028028000000000000000000)], .inr [(33,0x1a800000000000000019800000018c18c18c000000000000000000000000000028028000000000000000000)], .inr [(32,0x1a800000000019c00000019800000018c18c18c18c000000000000000000000000000028028000000000)], .inr [(31,0x1a800000000019c00000019800000018c18c18c18c000000000000000000000000000028028000000)], .inr [(29,0x1a800000000000000019800000018c18c18c000000000000000000000000000028028000000)], .inr [(29,0x1a800000019c00000019800000018c18c18c000000000000000000000000000028028000000)], .inr [(30,0x1a800000000019c00000019800000018c18c18c18c000000000000000000000000000000028028)], .inr [(28,0x1a800000000000000000000018c18c18c18c000000000000000000000000000000028028)], .inr [(28,0x1a800000019c00019800000018c18c18c18c000000000000000000000000000000028028)], .inr [(28,0x1a800000019c00019800000018c18c18c18c000000000000000000000000000000028028)], .inl 27, .inl 27, .inr [(24,0x1a800000000000019c00000019800000018c18c18c18c000000000000000000)], .inr [(21,0x19c00000019800000018c18c18c000000000000000)], .inr [(20,0x1a800000000000019c00000019800000018c18c18c18c000000)], .inr [(21,0x1a800000000000019c00000019800000018c18c18c18c000000000)], .inr [(18,0x19c00000019800000018c18c18c000000)], .inr [(19,0x1a800000000000019c00000019800000018c18c18c000000000)], .inr [(18,0x1a800000000000019c00000019800000018c18c18c18c)], .inr [(16,0x19c00000019800000018c18c18c)], .inr [(16,0x1a800000000000019c00000019800018c18c18c18c)], .inr [(16,0x1a800000000000019c00000019800018c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inr [(10,0x1a800000000019c000000198)], .inr [(9,0x1a800000000019c000198)], .inl 395, .inl 395, .inr [(7,0x1a800000019c)], .inl 399, .inr [(4,0x19c)], .inr [(4,0x1a8)], .inr [(4,0x1a8)], .inr [(5,0x1a8)], .inl 411, .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(38,0x1a800000000000019c00019800000018c18c18c18c00000000000000000000000000002802800000000000000000000001c01c)], .inr [(36,0x1a800000000000019c00000000018c18c18c00000000000000000000000000002802800000000000000000000001c01c)], .inr [(36,0x1a800000000000019c19800000018c18c18c00000000000000000000000000002802800000000000000000000001c01c)], .inl 15, .inl 15, .inr [(35,0x1a800000000019c00000019800000018c18c18c18c000000000000000000000000000028028000000000000000000)], .inr [(33,0x1a800000000000000019800000018c18c18c000000000000000000000000000028028000000000000000000)], .inr [(31,0x1a800000000019c00000019800000018c18c18c18c000000000000000000000000000028028000000)], .inr [(32,0x1a800000000019c00000019800000018c18c18c18c000000000000000000000000000028028000000000)], .inr [(29,0x1a800000000000000019800000018c18c18c000000000000000000000000000028028000000)], .inr [(29,0x1a800000019c00000019800000018c18c18c000000000000000000000000000028028000000)], .inr [(30,0x1a800000000019c00000019800000018c18c18c18c000000000000000000000000000000028028)], .inr [(28,0x1a800000000000000000000018c18c18c18c000000000000000000000000000000028028)], .inr [(28,0x1a800000019c00019800000018c18c18c18c000000000000000000000000000000028028)], .inr [(28,0x1a800000019c00019800000018c18c18c18c000000000000000000000000000000028028)], .inl 27, .inl 27, .inr [(23,0x1a800000000000019c00000019800000018c18c18c18c000000000000000)], .inr [(21,0x19c00000019800000018c18c18c000000000000000)], .inr [(20,0x1a800000000000019c00000019800000018c18c18c18c000000)], .inr [(21,0x1a800000000000019c00000019800000018c18c18c18c000000000)], .inr [(18,0x19c00000019800000018c18c18c000000)], .inr [(19,0x1a800000000000019c00000019800000018c18c18c000000000)], .inr [(18,0x1a800000000000019c00000019800000018c18c18c18c)], .inr [(16,0x19c00000019800000018c18c18c)], .inr [(16,0x1a800000000000019c00000019800018c18c18c18c)], .inr [(16,0x1a800000000000019c00000019800018c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inr [(10,0x1a800000000019c000000198)], .inr [(9,0x1a800000000019c000198)], .inl 395, .inr [(7,0x1a800000019c)], .inr [(7,0x1a800000019c)], .inl 399, .inr [(4,0x19c)], .inr [(4,0x1a8)], .inr [(4,0x1a8)], .inr [(5,0x1a8)], .inl 411, .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(36,0x1a800000000000019c00000000018c18c18c00000000000000000000000000002802800000000000000000000001c01c)], .inr [(36,0x1a800000000000019c00000000018c18c18c00000000000000000000000000002802800000000000000000000001c01c)], .inr [(34,0x1a800000000000019c00000018c18c00000000000000000000000000002802800000000000000000000001c01c)], .inl 15, .inl 15, .inr [(33,0x1a800000000019c00000000000018c18c18c000000000000000000000000000028028000000000000000000)], .inr [(33,0x1a800000000019c00000000000018c18c18c000000000000000000000000000028028000000000000000000)], .inr [(29,0x1a800000000019c00000000000018c18c18c000000000000000000000000000028028000000)], .inr [(29,0x1a800000000019c00000000000018c18c18c000000000000000000000000000028028000000)], .inr [(28,0x1a800000000000000000000018c18c000000000000000000000000000028028000000000)], .inr [(27,0x1a800000019c00000000000018c18c000000000000000000000000000028028000000)], .inr [(28,0x1a800000000019c00000000000018c18c18c000000000000000000000000000000028028)], .inr [(28,0x1a800000000019c00000000000018c18c18c000000000000000000000000000000028028)], .inr [(26,0x1a800000019c00000000018c18c18c000000000000000000000000000000028028)], .inr [(26,0x1a800000019c00000000018c18c18c000000000000000000000000000000028028)], .inl 27, .inl 27, .inr [(21,0x1a800000000000019c00000000000018c18c18c000000000000000)], .inr [(22,0x1a800000000000019c00000000000018c18c18c000000000000000000)], .inr [(18,0x1a800000000000019c00000000000018c18c18c000000)], .inr [(19,0x1a800000000000019c00000000000018c18c18c000000000)], .inr [(16,0x19c00000000000018c18c000000)], .inr [(17,0x1a800000000000019c00000000000018c18c000000000)], .inr [(16,0x1a800000000000019c00000000000018c18c18c)], .inr [(14,0x19c00000000000018c18c)], .inr [(14,0x1a800000000000019c00000000018c18c18c)], .inr [(14,0x1a800000000000019c00000000018c18c18c)], .inl 383, .inl 383, .inl 383, .inr [(9,0x1a800000000019c000000)], .inr [(8,0x1a800000000019c000)], .inl 395, .inr [(7,0x1a800000019c)], .inl 399, .inr [(4,0x19c)], .inr [(4,0x1a8)], .inr [(4,0x1a8)], .inr [(5,0x1a8)], .inl 411, .inr [], .inr [], .inr [], .inr []],
  .inr [.inl 15, .inl 15, .inr [(35,0x1a800000000019c00000019800000018c18c18c18c000000000000000000000000000028028000000000000000000)], .inr [(33,0x1a800000000019c00000019800000018c18c18c18c000000000000000000000000000028028000000000000)], .inr [(31,0x1a800000000000000019800000018c18c18c000000000000000000000000000028028000000000000)], .inr [(32,0x1a800000000019c00000019800000018c18c18c18c000000000000000000000000000028028000000000)], .inr [(30,0x1a800000000000000019800000018c18c18c000000000000000000000000000028028000000000)], .inr [(30,0x1a800000019c00000019800000018c18c18c000000000000000000000000000028028000000000)], .inr [(30,0x1a800000000019c00000019800000018c18c18c18c000000000000000000000000000000028028)], .inr [(28,0x1a800000000000000000000018c18c18c18c000000000000000000000000000000028028)], .inr [(28,0x1a800000019c00019800000018c18c18c18c000000000000000000000000000000028028)], .inr [(28,0x1a800000019c00019800000018c18c18c18c000000000000000000000000000000028028)], .inl 27, .inl 27, .inr [(23,0x1a800000000000019c00000019800000018c18c18c18c000000000000000)], .inr [(23,0x1a800000000000019c00000019800000018c18c18c18c000000000000000)], .inr [(20,0x19c00000019800000018c18c18c000000000000)], .inr [(21,0x1a800000000000019c00000019800000018c18c18c18c000000000)], .inr [(18,0x19c00000019800000018c18c18c000000)], .inr [(19,0x1a800000000000019c00000019800000018c18c18c000000000)], .inr [(18,0x1a800000000000019c00000019800000018c18c18c18c)], .inr [(16,0x19c00000019800000018c18c18c)], .inr [(16,0x1a800000000000019c00000019800018c18c18c18c)], .inr [(16,0x1a800000000000019c00000019800018c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inr [(9,0x1a800000000019c000198)], .inr [(10,0x1a800000000019c000000198)], .inl 395, .inl 395, .inr [(7,0x1a800000019c)], .inl 399, .inr [(4,0x19c)], .inr [(4,0x1a8)], .inr [(4,0x1a8)], .inr [(5,0x1a8)], .inl 411, .inr [], .inr [], .inr [], .inr []],
  .inr [.inl 15, .inl 15, .inr [(33,0x1a800000000019c00000019800000018c18c18c18c000000000000000000000000000028028000000000000)], .inr [(35,0x1a800000000019c00000019800000018c18c18c18c000000000000000000000000000028028000000000000000000)], .inr [(31,0x1a800000000000000019800000018c18c18c000000000000000000000000000028028000000000000)], .inr [(32,0x1a800000000019c00000019800000018c18c18c18c000000000000000000000000000028028000000000)], .inr [(30,0x1a800000000000000019800000018c18c18c000000000000000000000000000028028000000000)], .inr [(30,0x1a800000019c00000019800000018c18c18c000000000000000000000000000028028000000000)], .inr [(30,0x1a800000000019c00000019800000018c18c18c18c000000000000000000000000000000028028)], .inr [(28,0x1a800000000000000000000018c18c18c18c000000000000000000000000000000028028)], .inr [(28,0x1a800000019c00019800000018c18c18c18c000000000000000000000000000000028028)], .inr [(28,0x1a800000019c00019800000018c18c18c18c000000000000000000000000000000028028)], .inl 27, .inl 27, .inr [(22,0x1a800000000000019c00000019800000018c18c18c18c000000000000)], .inr [(24,0x1a800000000000019c00000019800000018c18c18c18c000000000000000000)], .inr [(20,0x19c00000019800000018c18c18c000000000000)], .inr [(20,0x1a800000000000019c00000019800000018c18c18c18c000000)], .inr [(18,0x19c00000019800000018c18c18c000000)], .inr [(19,0x1a800000000000019c00000019800000018c18c18c000000000)], .inr [(18,0x1a800000000000019c00000019800000018c18c18c18c)], .inr [(16,0x19c00000019800000018c18c18c)], .inr [(16,0x1a800000000000019c00000019800018c18c18c18c)], .inr [(16,0x1a800000000000019c00000019800018c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inr [(9,0x1a800000000019c000198)], .inr [(10,0x1a800000000019c000000198)], .inl 395, .inr [(7,0x1a800000019c)], .inr [(7,0x1a800000019c)], .inl 399, .inr [(4,0x19c)], .inr [(4,0x1a8)], .inr [(4,0x1a8)], .inr [(5,0x1a8)], .inl 411, .inr [], .inr [], .inr [], .inr []],
  .inr [.inl 15, .inl 15, .inr [(31,0x1a800000000019c00000000000018c18c18c000000000000000000000000000028028000000000000)], .inr [(31,0x1a800000000019c00000000000018c18c18c000000000000000000000000000028028000000000000)], .inr [(31,0x1a800000000000000000000018c18c000000000000000000000000000028028000000000000000000)], .inr [(30,0x1a800000000019c00000000000018c18c18c000000000000000000000000000028028000000000)], .inr [(30,0x1a800000000019c00000000000018c18c18c000000000000000000000000000028028000000000)], .inr [(28,0x1a800000019c00000000000018c18c000000000000000000000000000028028000000000)], .inr [(28,0x1a800000000019c00000000000018c18c18c000000000000000000000000000000028028)], .inr [(28,0x1a800000000019c00000000000018c18c18c000000000000000000000000000000028028)], .inr [(26,0x1a800000019c00000000018c18c18c000000000000000000000000000000028028)], .inr [(26,0x1a800000019c00000000018c18c18c000000000000000000000000000000028028)], .inl 27, .inl 27, .inr [(20,0x1a800000000000019c00000000000018c18c18c000000000000)], .inr [(21,0x1a800000000000019c00000000000018c18c18c000000000000000)], .inr [(19,0x19c00000000000018c18c000000000000000)], .inr [(18,0x1a800000000000019c00000000000018c18c18c000000)], .inr [(19,0x1a800000000000019c00000000000018c18c18c000000000)], .inr [(17,0x1a800000000000019c00000000000018c18c000000000)], .inr [(16,0x1a800000000000019c00000000000018c18c18c)], .inr [(14,0x19c00000000000018c18c)], .inr [(14,0x1a800000000000019c00000000018c18c18c)], .inr [(14,0x1a800000000000019c00000000018c18c18c)], .inl 383, .inl 383, .inl 383, .inr [(8,0x1a800000000019c000)], .inr [(9,0x1a800000000019c000000)], .inl 395, .inr [(7,0x1a800000019c)], .inl 399, .inr [(4,0x19c)], .inr [(4,0x1a8)], .inr [(4,0x1a8)], .inr [(5,0x1a8)], .inl 411, .inr [], .inr [], .inr [], .inr []]])
private def part2 : List Nat × StartCommands :=
  ([4432, 4620, 4626, 4642, 4644, 4648],[.inr [.inl 15, .inl 15, .inr [(31,0x1a800000000019c00019800000018c18c18c000000000000000000000000000028028000000000000)], .inr [(31,0x1a800000000019c00019800000018c18c18c000000000000000000000000000028028000000000000)], .inr [(29,0x1a800000000000019800000018c18c000000000000000000000000000028028000000000000)], .inr [(30,0x1a800000000019c00019800000018c18c18c000000000000000000000000000028028000000000)], .inr [(30,0x1a800000000019c00019800000018c18c18c000000000000000000000000000028028000000000)], .inr [(28,0x1a800000000000019800000018c18c000000000000000000000000000028028000000000)], .inr [(28,0x1a800000000019c00019800000018c18c18c000000000000000000000000000000028028)], .inr [(28,0x1a800000000019c00019800000018c18c18c000000000000000000000000000000028028)], .inr [(26,0x1a800000000000000000018c18c18c000000000000000000000000000000028028)], .inr [(26,0x1a800000019c19800000018c18c18c000000000000000000000000000000028028)], .inl 27, .inl 27, .inr [(20,0x1a800000000000019c00019800000018c18c18c000000000000)], .inr [(21,0x1a800000000000019c00019800000018c18c18c000000000000000)], .inr [(18,0x19c00019800000018c18c000000000000)], .inr [(18,0x1a800000000000019c00019800000018c18c18c000000)], .inr [(19,0x1a800000000000019c00019800000018c18c18c000000000)], .inr [(16,0x19c00019800000018c18c000000)], .inr [(16,0x1a800000000000019c00019800000018c18c18c)], .inr [(14,0x19c00019800000018c18c)], .inr [(14,0x1a800000000000019c00019800018c18c18c)], .inr [(14,0x1a800000000000019c00019800018c18c18c)], .inl 383, .inl 383, .inl 383, .inr [(8,0x1a800000000019c198)], .inr [(9,0x1a800000000019c000198)], .inl 395, .inr [(7,0x1a800000019c)], .inl 399, .inr [(4,0x19c)], .inr [(4,0x1a8)], .inr [(4,0x1a8)], .inr [(5,0x1a8)], .inl 411, .inr [], .inr [], .inr [], .inr []],
  .inl 15,
  .inl 15,
  .inr [.inr [(31,0x1a800000019c00000000019800000018c18c18c18c000000000000000000000000000028028000000)], .inr [(29,0x1a800000000000000019800000018c18c18c000000000000000000000000000028028000000)], .inr [(29,0x1a800019c00000000019800000018c18c18c000000000000000000000000000028028000000)], .inr [(30,0x1a800000019c00000000019800000018c18c18c18c000000000000000000000000000000028028)], .inr [(28,0x1a800000000000000000000018c18c18c18c000000000000000000000000000000028028)], .inr [(28,0x1a800019c00000019800000018c18c18c18c000000000000000000000000000000028028)], .inr [(28,0x1a800019c00000019800000018c18c18c18c000000000000000000000000000000028028)], .inl 27, .inl 27, .inr [(24,0x1a800000000019c00000000019800000018c18c18c18c000000000000000000)], .inr [(21,0x19c00000000019800000018c18c18c000000000000000)], .inr [(20,0x1a800000000019c00000000019800000018c18c18c18c000000)], .inr [(21,0x1a800000000019c00000000019800000018c18c18c18c000000000)], .inr [(18,0x19c00000000019800000018c18c18c000000)], .inr [(19,0x1a800000000019c00000000019800000018c18c18c000000000)], .inr [(18,0x1a800000000019c00000000019800000018c18c18c18c)], .inr [(16,0x19c00000000019800000018c18c18c)], .inr [(16,0x1a800000000019c00000000019800018c18c18c18c)], .inr [(16,0x1a800000000019c00000000019800018c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inr [(10,0x1a800000000019c000000198)], .inr [(9,0x1a800000019c000000198)], .inl 395, .inr [(6,0x19800019c)], .inr [(7,0x1a800000019c)], .inr [(6,0x1a800019c)], .inl 399, .inl 399, .inr [(4,0x1a8)], .inr [(5,0x1a8)], .inl 411, .inl 411, .inr [], .inr [], .inr []],
  .inr [.inr [(31,0x1a800000019c00000000019800000018c18c18c18c000000000000000000000000000028028000000)], .inr [(29,0x1a800000000000000019800000018c18c18c000000000000000000000000000028028000000)], .inr [(29,0x1a800019c00000000019800000018c18c18c000000000000000000000000000028028000000)], .inr [(30,0x1a800000019c00000000019800000018c18c18c18c000000000000000000000000000000028028)], .inr [(28,0x1a800000000000000000000018c18c18c18c000000000000000000000000000000028028)], .inr [(28,0x1a800019c00000019800000018c18c18c18c000000000000000000000000000000028028)], .inr [(28,0x1a800019c00000019800000018c18c18c18c000000000000000000000000000000028028)], .inl 27, .inl 27, .inr [(23,0x1a800000000019c00000000019800000018c18c18c18c000000000000000)], .inr [(21,0x19c00000000019800000018c18c18c000000000000000)], .inr [(20,0x1a800000000019c00000000019800000018c18c18c18c000000)], .inr [(21,0x1a800000000019c00000000019800000018c18c18c18c000000000)], .inr [(18,0x19c00000000019800000018c18c18c000000)], .inr [(19,0x1a800000000019c00000000019800000018c18c18c000000000)], .inr [(18,0x1a800000000019c00000000019800000018c18c18c18c)], .inr [(16,0x19c00000000019800000018c18c18c)], .inr [(16,0x1a800000000019c00000000019800018c18c18c18c)], .inr [(16,0x1a800000000019c00000000019800018c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inr [(10,0x1a800000000019c000000198)], .inr [(9,0x1a800000019c000000198)], .inl 395, .inr [(6,0x19800019c)], .inr [(7,0x1a800000019c)], .inr [(6,0x1a800019c)], .inl 399, .inr [(4,0x19c)], .inr [(4,0x1a8)], .inr [(5,0x1a8)], .inl 411, .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(29,0x1a800000000000000019800000018c18c18c000000000000000000000000000028028000000)], .inr [(29,0x1a800000000000000019800000018c18c18c000000000000000000000000000028028000000)], .inr [(27,0x1a800000000000019800000018c18c000000000000000000000000000028028000000)], .inr [(28,0x1a800000000000000019800000018c18c18c000000000000000000000000000000028028)], .inr [(28,0x1a800000000000000019800000018c18c18c000000000000000000000000000000028028)], .inr [(26,0x1a800000000019800000018c18c18c000000000000000000000000000000028028)], .inr [(26,0x1a800000000019800000018c18c18c000000000000000000000000000000028028)], .inl 27, .inl 27, .inr [(21,0x1a800000000000000000019800000018c18c18c000000000000000)], .inr [(22,0x1a800000000000000000019800000018c18c18c000000000000000000)], .inr [(18,0x1a800000000000000000019800000018c18c18c000000)], .inr [(19,0x1a800000000000000000019800000018c18c18c000000000)], .inr [(16,0x19800000018c18c000000)], .inr [(17,0x1a800000000000000000019800000018c18c000000000)], .inr [(16,0x1a800000000000000000019800000018c18c18c)], .inr [(14,0x19800000018c18c)], .inr [(14,0x1a800000000000000000019800018c18c18c)], .inr [(14,0x1a800000000000000000019800018c18c18c)], .inl 383, .inl 383, .inl 383, .inr [(9,0x1a8000000000000000198)], .inr [(8,0x1a8000000000000198)], .inl 395, .inr [(5,0x198000)], .inr [(6,0x1a8000000)], .inr [(5,0x1a8000)], .inl 399, .inr [(4,0x1a8)], .inr [(5,0x1a8)], .inl 411, .inl 411, .inr [], .inr [], .inr []]])
private def part3 : List Nat × StartCommands :=
  ([4674, 4676, 4680, 4688, 4866, 4868],[.inr [.inr [(30,0x1a800000019c00000000019800000018c18c18c18c000000000000000000000000000000028028)], .inr [(28,0x1a800000000000000000000018c18c18c18c000000000000000000000000000000028028)], .inr [(28,0x1a800019c00000019800000018c18c18c18c000000000000000000000000000000028028)], .inr [(28,0x1a800019c00000019800000018c18c18c18c000000000000000000000000000000028028)], .inl 27, .inl 27, .inr [(23,0x1a800000000019c00000000019800000018c18c18c18c000000000000000)], .inr [(23,0x1a800000000019c00000000019800000018c18c18c18c000000000000000)], .inr [(20,0x19c00000000019800000018c18c18c000000000000)], .inr [(21,0x1a800000000019c00000000019800000018c18c18c18c000000000)], .inr [(18,0x19c00000000019800000018c18c18c000000)], .inr [(19,0x1a800000000019c00000000019800000018c18c18c000000000)], .inr [(18,0x1a800000000019c00000000019800000018c18c18c18c)], .inr [(16,0x19c00000000019800000018c18c18c)], .inr [(16,0x1a800000000019c00000000019800018c18c18c18c)], .inr [(16,0x1a800000000019c00000000019800018c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inr [(9,0x1a800000019c000000198)], .inr [(10,0x1a800000000019c000000198)], .inl 395, .inr [(6,0x19800019c)], .inr [(6,0x1a800019c)], .inr [(7,0x1a800000019c)], .inl 399, .inl 399, .inr [(4,0x1a8)], .inr [(5,0x1a8)], .inl 411, .inl 411, .inr [], .inr [], .inr []],
  .inr [.inr [(30,0x1a800000019c00000000019800000018c18c18c18c000000000000000000000000000000028028)], .inr [(28,0x1a800000000000000000000018c18c18c18c000000000000000000000000000000028028)], .inr [(28,0x1a800019c00000019800000018c18c18c18c000000000000000000000000000000028028)], .inr [(28,0x1a800019c00000019800000018c18c18c18c000000000000000000000000000000028028)], .inl 27, .inl 27, .inr [(22,0x1a800000000019c00000000019800000018c18c18c18c000000000000)], .inr [(24,0x1a800000000019c00000000019800000018c18c18c18c000000000000000000)], .inr [(20,0x19c00000000019800000018c18c18c000000000000)], .inr [(20,0x1a800000000019c00000000019800000018c18c18c18c000000)], .inr [(18,0x19c00000000019800000018c18c18c000000)], .inr [(19,0x1a800000000019c00000000019800000018c18c18c000000000)], .inr [(18,0x1a800000000019c00000000019800000018c18c18c18c)], .inr [(16,0x19c00000000019800000018c18c18c)], .inr [(16,0x1a800000000019c00000000019800018c18c18c18c)], .inr [(16,0x1a800000000019c00000000019800018c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inr [(9,0x1a800000019c000000198)], .inr [(10,0x1a800000000019c000000198)], .inl 395, .inr [(6,0x19800019c)], .inr [(6,0x1a800019c)], .inr [(7,0x1a800000019c)], .inl 399, .inr [(4,0x19c)], .inr [(4,0x1a8)], .inr [(5,0x1a8)], .inl 411, .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(28,0x1a800000000000000019800000018c18c18c000000000000000000000000000000028028)], .inr [(28,0x1a800000000000000019800000018c18c18c000000000000000000000000000000028028)], .inr [(26,0x1a800000000019800000018c18c18c000000000000000000000000000000028028)], .inr [(26,0x1a800000000019800000018c18c18c000000000000000000000000000000028028)], .inl 27, .inl 27, .inr [(20,0x1a800000000000000000019800000018c18c18c000000000000)], .inr [(21,0x1a800000000000000000019800000018c18c18c000000000000000)], .inr [(19,0x19800000018c18c000000000000000)], .inr [(18,0x1a800000000000000000019800000018c18c18c000000)], .inr [(19,0x1a800000000000000000019800000018c18c18c000000000)], .inr [(17,0x1a800000000000000000019800000018c18c000000000)], .inr [(16,0x1a800000000000000000019800000018c18c18c)], .inr [(14,0x19800000018c18c)], .inr [(14,0x1a800000000000000000019800018c18c18c)], .inr [(14,0x1a800000000000000000019800018c18c18c)], .inl 383, .inl 383, .inl 383, .inr [(8,0x1a8000000000000198)], .inr [(9,0x1a8000000000000000198)], .inl 395, .inr [(5,0x198000)], .inr [(5,0x1a8000)], .inr [(6,0x1a8000000)], .inl 399, .inr [(4,0x1a8)], .inr [(5,0x1a8)], .inl 411, .inl 411, .inr [], .inr [], .inr []],
  .inr [.inr [(28,0x1a800019c00000000019800000018c18c18c000000000000000000000000000000028028)], .inr [(28,0x1a800019c00000000019800000018c18c18c000000000000000000000000000000028028)], .inr [(26,0x1a800000000000000000018c18c18c000000000000000000000000000000028028)], .inr [(26,0x1a819c00000019800000018c18c18c000000000000000000000000000000028028)], .inl 27, .inl 27, .inr [(20,0x1a800000019c00000000019800000018c18c18c000000000000)], .inr [(21,0x1a800000019c00000000019800000018c18c18c000000000000000)], .inr [(18,0x19c00000000019800000018c18c000000000000)], .inr [(18,0x1a800000019c00000000019800000018c18c18c000000)], .inr [(19,0x1a800000019c00000000019800000018c18c18c000000000)], .inr [(16,0x19c00000000019800000018c18c000000)], .inr [(16,0x1a800000019c00000000019800000018c18c18c)], .inr [(14,0x19c00000000019800000018c18c)], .inr [(14,0x1a800000019c00000000019800018c18c18c)], .inr [(14,0x1a800000019c00000000019800018c18c18c)], .inl 383, .inl 383, .inl 383, .inr [(8,0x1a800019c000000198)], .inr [(9,0x1a800000019c000000198)], .inl 395, .inr [(6,0x19800019c)], .inr [(5,0x1a819c)], .inr [(6,0x1a800019c)], .inl 399, .inr [(4,0x1a8)], .inr [(5,0x1a8)], .inl 411, .inl 411, .inr [], .inr [], .inr []],
  .inr [.inl 27, .inl 27, .inr [(23,0x1a800000000019c00000000019800000018c18c18c18c000000000000000)], .inr [(24,0x1a800000000019c00000000019800000018c18c18c18c000000000000000000)], .inr [(21,0x19c00000000019800000018c18c18c000000000000000)], .inr [(20,0x1a800000000019c00000000019800000018c18c18c18c000000)], .inr [(21,0x1a800000000019c00000000019800000018c18c18c18c000000000)], .inr [(18,0x19c00000000019800000018c18c18c000000)], .inr [(19,0x1a800000000019c00000000019800000018c18c18c000000000)], .inr [(18,0x1a800000000019c00000000019800000018c18c18c18c)], .inr [(16,0x19c00000000019800000018c18c18c)], .inr [(16,0x1a800000000019c00000000019800018c18c18c18c)], .inr [(16,0x1a800000000019c00000000019800018c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inr [(9,0x1a800000019c000000198)], .inr [(9,0x1a800000019c000000198)], .inl 395, .inr [(7,0x19800000019c)], .inr [(7,0x1a800000019c)], .inr [(7,0x1a800000019c)], .inl 399, .inr [(4,0x19c)], .inr [(4,0x1a8)], .inr [(4,0x1a8)], .inl 411, .inr [], .inr [], .inr [], .inr []],
  .inr [.inl 27, .inl 27, .inr [(23,0x1a800000000019c00000000019800000018c18c18c18c000000000000000)], .inr [(24,0x1a800000000019c00000000019800000018c18c18c18c000000000000000000)], .inr [(21,0x19c00000000019800000018c18c18c000000000000000)], .inr [(20,0x1a800000000019c00000000019800000018c18c18c18c000000)], .inr [(21,0x1a800000000019c00000000019800000018c18c18c18c000000000)], .inr [(18,0x19c00000000019800000018c18c18c000000)], .inr [(19,0x1a800000000019c00000000019800000018c18c18c000000000)], .inr [(18,0x1a800000000019c00000000019800000018c18c18c18c)], .inr [(16,0x19c00000000019800000018c18c18c)], .inr [(16,0x1a800000000019c00000000019800018c18c18c18c)], .inr [(16,0x1a800000000019c00000000019800018c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inr [(9,0x1a800000019c000000198)], .inr [(9,0x1a800000019c000000198)], .inl 395, .inr [(7,0x19800000019c)], .inr [(7,0x1a800000019c)], .inr [(7,0x1a800000019c)], .inl 399, .inr [(4,0x19c)], .inr [(4,0x1a8)], .inr [(4,0x1a8)], .inl 411, .inr [], .inr [], .inr [], .inr []]])
private def part4 : List Nat × StartCommands :=
  ([4872, 4880, 4896, 4928, 5132, 5138],[.inr [.inl 27, .inl 27, .inr [(21,0x1a800000000000000000000000018c18c18c18c000000000000000)], .inr [(22,0x1a800000000000000000000000018c18c18c18c000000000000000000)], .inr [(19,0x18c18c18c000000000000000)], .inr [(18,0x1a800000000000000000000000018c18c18c18c000000)], .inr [(19,0x1a800000000000000000000000018c18c18c18c000000000)], .inr [(16,0x18c18c18c000000)], .inr [(17,0x1a800000000000000000000000018c18c18c000000000)], .inr [(16,0x1a800000000000000000000000018c18c18c18c)], .inr [(14,0x18c18c18c)], .inr [(14,0x1a800000000000000000000018c18c18c18c)], .inr [(14,0x1a800000000000000000000018c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inr [(7,0x1a8000000000000)], .inr [(7,0x1a8000000000000)], .inr [(6,0x198000000)], .inr [(6,0x1a8000000)], .inr [(6,0x1a8000000)], .inr [(4,0x19c)], .inr [(4,0x1a8)], .inr [(4,0x1a81a8)], .inl 411, .inr [], .inr [], .inr [], .inr []],
  .inr [.inl 27, .inl 27, .inr [(21,0x1a800000019c00000019800000018c18c18c18c000000000000000)], .inr [(22,0x1a800000019c00000019800000018c18c18c18c000000000000000000)], .inr [(19,0x19c00000019800000018c18c18c000000000000000)], .inr [(18,0x1a800000019c00000019800000018c18c18c18c000000)], .inr [(19,0x1a800000019c00000019800000018c18c18c18c000000000)], .inr [(16,0x19c00000019800000018c18c18c000000)], .inr [(17,0x1a800000019c00000019800000018c18c18c000000000)], .inr [(16,0x1a800000019c00000019800000018c18c18c18c)], .inr [(14,0x19c00000019800000018c18c18c)], .inr [(14,0x1a800000019c00000019800018c18c18c18c)], .inr [(14,0x1a800000019c00000019800018c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inr [(7,0x1a800019c000198)], .inr [(7,0x1a800019c000198)], .inl 395, .inr [(6,0x1a800019c)], .inr [(6,0x1a800019c)], .inl 399, .inr [(4,0x1a8)], .inr [(4,0x1a8)], .inl 411, .inr [], .inr [], .inr [], .inr []],
  .inr [.inl 27, .inl 27, .inr [(21,0x1a800000019c00000019800000018c18c18c18c000000000000000)], .inr [(22,0x1a800000019c00000019800000018c18c18c18c000000000000000000)], .inr [(19,0x19c00000019800000018c18c18c000000000000000)], .inr [(18,0x1a800000019c00000019800000018c18c18c18c000000)], .inr [(19,0x1a800000019c00000019800000018c18c18c18c000000000)], .inr [(16,0x19c00000019800000018c18c18c000000)], .inr [(17,0x1a800000019c00000019800000018c18c18c000000000)], .inr [(16,0x1a800000019c00000019800000018c18c18c18c)], .inr [(14,0x19c00000019800000018c18c18c)], .inr [(14,0x1a800000019c00000019800018c18c18c18c)], .inr [(14,0x1a800000019c00000019800018c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inr [(9,0x1a800000019c000000198)], .inr [(7,0x1a800019c000198)], .inl 395, .inr [(6,0x19800019c)], .inr [(6,0x1a800019c)], .inl 399, .inr [(4,0x19c)], .inr [(4,0x1a8)], .inl 411, .inr [], .inr [], .inr [], .inr []],
  .inr [.inl 27, .inl 27, .inr [(21,0x1a800000019c00000019800000018c18c18c18c000000000000000)], .inr [(22,0x1a800000019c00000019800000018c18c18c18c000000000000000000)], .inr [(19,0x19c00000019800000018c18c18c000000000000000)], .inr [(18,0x1a800000019c00000019800000018c18c18c18c000000)], .inr [(19,0x1a800000019c00000019800000018c18c18c18c000000000)], .inr [(16,0x19c00000019800000018c18c18c000000)], .inr [(17,0x1a800000019c00000019800000018c18c18c000000000)], .inr [(16,0x1a800000019c00000019800000018c18c18c18c)], .inr [(14,0x19c00000019800000018c18c18c)], .inr [(14,0x1a800000019c00000019800018c18c18c18c)], .inr [(14,0x1a800000019c00000019800018c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inr [(7,0x1a800019c000198)], .inr [(9,0x1a800019c19c000000198)], .inl 395, .inr [(6,0x19800019c)], .inr [(6,0x1a800019c)], .inl 399, .inr [(4,0x19c)], .inr [(4,0x1a8)], .inl 411, .inr [], .inr [], .inr [], .inr []],
  .inl 27,
  .inl 27])
private def part5 : List Nat × StartCommands :=
  ([5154, 5156, 5160, 5186, 5188, 5192],[.inr [.inr [(19,0x1a800000000000019c00000000019800000018c18c18c18c000)], .inr [(16,0x19c00000000019800000018c18c18c)], .inr [(17,0x1a800000000000019c00000000019800000018c18c18c000)], .inr [(16,0x19c00000000019800000018c18c18c)], .inr [(16,0x1a800000000000019c00000000019800018c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inr [(10,0x1a800000000019c000000198)], .inr [(9,0x1a800000000019c000000198)], .inl 395, .inl 395, .inr [(7,0x1a800000019c)], .inr [(6,0x1a800000019c)], .inl 399, .inl 399, .inr [(4,0x1a8)], .inr [(3,0x1a8)], .inr [(4,0x1a8)], .inl 411, .inl 411, .inr [], .inr []],
  .inr [.inr [(19,0x1a800000000000019c00000000019800000018c18c18c18c000)], .inr [(17,0x19c00000000019800000018c18c18c000)], .inr [(18,0x1a800000000000019c00000000019800000018c18c18c000000)], .inr [(18,0x1a800000000000019c00000000019800000018c18c18c18c)], .inr [(16,0x19c00000000019800000018c18c18c)], .inr [(16,0x1a800000000000019c00000000019800018c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inr [(10,0x1a800000000019c000000198)], .inr [(9,0x1a800000000019c000000198)], .inl 395, .inr [(6,0x198000000198)], .inr [(7,0x1a800000019c)], .inr [(6,0x1a800000019c)], .inl 399, .inr [(3,0x19c)], .inr [(4,0x1a8)], .inr [(3,0x1a8)], .inr [(4,0x1a8)], .inl 411, .inr [], .inr [], .inr []],
  .inr [.inr [(16,0x19c00000000019800000018c18c18c)], .inr [(17,0x19c00000000019800000018c18c18c000)], .inr [(15,0x19c00000000019800000018c18c000)], .inr [(16,0x19c00000000019800000018c18c18c)], .inr [(14,0x19c00000000019800018c18c18c)], .inl 383, .inl 383, .inl 383, .inr [(9,0x19c000000198)], .inr [(8,0x19c000000198)], .inl 395, .inl 395, .inr [(6,0x19c)], .inr [(5,0x19c)], .inl 399, .inl 399, .inr [(3,0x0)], .inr [(2,0x0)], .inr [(3,0x0)], .inl 411, .inr [], .inr []],
  .inr [.inr [(16,0x19c00000000019800000018c18c18c)], .inr [(16,0x1a800000000000019c00000000019800018c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inr [(9,0x1a800000000019c000000198)], .inr [(10,0x1a800000000019c000000198)], .inl 395, .inl 395, .inr [(6,0x1a800000019c)], .inr [(7,0x1a800000019c)], .inl 399, .inl 399, .inr [(3,0x1a8)], .inr [(4,0x1a8)], .inr [(4,0x1a8)], .inl 411, .inl 411, .inr [], .inr []],
  .inr [.inr [(18,0x1a800000000000019c00000000019800000018c18c18c18c)], .inr [(16,0x19c00000000019800000018c18c18c)], .inr [(16,0x1a800000000000019c00000000019800018c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inr [(9,0x1a800000000019c000000198)], .inr [(10,0x1a800000000019c000000198)], .inl 395, .inr [(6,0x198000000198)], .inr [(6,0x1a800000019c)], .inr [(7,0x1a800000019c)], .inl 399, .inr [(3,0x19c)], .inr [(3,0x1a8)], .inr [(4,0x1a8)], .inr [(4,0x1a8)], .inl 411, .inr [], .inr [], .inr []],
  .inr [.inr [(16,0x19c00000000019800000018c18c18c)], .inr [(14,0x19c00000000019800018c18c18c)], .inl 383, .inl 383, .inl 383, .inr [(8,0x19c000000198)], .inr [(9,0x19c000000198)], .inl 395, .inl 395, .inr [(5,0x19c)], .inr [(6,0x19c)], .inl 399, .inl 399, .inr [(2,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inl 411, .inr [], .inr []]])
private def part6 : List Nat × StartCommands :=
  ([5200, 5250, 5256, 5280, 5312, 6184],[.inr [.inr [(16,0x1a800000000000019c00000000019800000018c18c18c)], .inr [(14,0x19c00000000019800000018c18c)], .inr [(14,0x1a800000000000019c00000000019800018c18c18c)], .inl 383, .inl 383, .inl 383, .inr [(8,0x1a800000000019c000000198)], .inr [(9,0x1a800000000019c000000198)], .inl 395, .inl 395, .inr [(5,0x1a800000019c)], .inr [(6,0x1a800000019c)], .inl 399, .inl 399, .inr [(2,0x1a8)], .inr [(3,0x1a8)], .inr [(3,0x1a8)], .inl 411, .inr [], .inr []],
  .inr [.inl 383, .inl 383, .inl 383, .inl 383, .inr [(10,0x1a800000000019c000000198)], .inr [(10,0x1a800000000019c000000198)], .inl 395, .inl 395, .inr [(6,0x1a800000019c)], .inr [(6,0x1a800000019c)], .inl 399, .inl 399, .inr [(3,0x1a8)], .inr [(3,0x1a8)], .inr [(4,0x1a8)], .inl 411, .inr [], .inr [], .inr []],
  .inr [.inl 383, .inl 383, .inl 383, .inr [(9,0x19c000000198)], .inr [(9,0x19c000000198)], .inl 395, .inl 395, .inr [(5,0x19c)], .inr [(5,0x19c)], .inl 399, .inl 399, .inr [(2,0x0)], .inr [(2,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr []],
  .inr [.inl 383, .inl 383, .inl 383, .inl 383, .inr [(9,0x1a800000000019c000000198)], .inl 395, .inl 395, .inr [(6,0x1a800000019c)], .inr [(5,0x1a800000019c)], .inl 399, .inl 399, .inr [(3,0x1a8)], .inr [(2,0x1a8)], .inr [(3,0x1a8)], .inl 411, .inr [], .inr []],
  .inr [.inl 383, .inl 383, .inl 383, .inl 383, .inr [(9,0x1a800000000019c000000198)], .inl 395, .inl 395, .inr [(5,0x1a800000019c)], .inr [(6,0x1a800000019c)], .inl 399, .inl 399, .inr [(2,0x1a8)], .inr [(3,0x1a8)], .inr [(3,0x1a8)], .inl 411, .inr [], .inr []],
  .inl 383])
private def part7 : List Nat × StartCommands :=
  ([6216, 6224, 6280, 6304, 6336, 6408],[.inl 383,
  .inl 383,
  .inl 383,
  .inr [.inl 395, .inl 395, .inr [(4,0x1a800019c)], .inl 399, .inl 399, .inr [(2,0x1a8)], .inr [(3,0x1a8)], .inl 411, .inl 411, .inr []],
  .inr [.inl 395, .inl 395, .inr [(4,0x1a800019c)], .inl 399, .inl 399, .inr [(2,0x1a8)], .inr [(3,0x1a8)], .inl 411, .inl 411, .inr []],
  .inl 395])
private def part8 : List Nat × StartCommands :=
  ([6416, 6432, 6464, 6664, 6672, 6688],[.inr [.inl 395, .inl 395, .inl 395, .inl 395, .inl 395, .inl 395, .inl 395],
  .inr [.inl 399, .inl 399, .inr [(3,0x1a8)], .inl 411, .inl 411, .inr [], .inr []],
  .inr [.inl 399, .inl 399, .inr [(3,0x1a8)], .inl 411, .inl 411, .inr [], .inr []],
  .inl 399,
  .inr [.inl 399, .inl 399, .inl 399, .inl 399],
  .inr [.inl 411, .inl 411, .inr [], .inr []]])
private def part9 : List Nat × StartCommands :=
  ([6720, 6912, 7176, 7184, 7200, 7232],[.inr [.inl 411, .inl 411, .inr [], .inr []],
  .inr [.inl 411, .inl 411, .inr [], .inr [], .inr []],
  .inl 411,
  .inr [],
  .inr [],
  .inr []])
private def part10 : List Nat × StartCommands :=
  ([7296],[.inr []])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check0 : checkPackedFirst [10, 48, 640, 1280, 4244] tables part0 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check1 : checkPackedFirst [10, 48, 640, 1280, 4244] tables part1 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check2 : checkPackedFirst [10, 48, 640, 1280, 4244] tables part2 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check3 : checkPackedFirst [10, 48, 640, 1280, 4244] tables part3 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check4 : checkPackedFirst [10, 48, 640, 1280, 4244] tables part4 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check5 : checkPackedFirst [10, 48, 640, 1280, 4244] tables part5 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check6 : checkPackedFirst [10, 48, 640, 1280, 4244] tables part6 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check7 : checkPackedFirst [10, 48, 640, 1280, 4244] tables part7 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check8 : checkPackedFirst [10, 48, 640, 1280, 4244] tables part8 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check9 : checkPackedFirst [10, 48, 640, 1280, 4244] tables part9 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check10 : checkPackedFirst [10, 48, 640, 1280, 4244] tables part10 = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec 0 3 [10, 48, 640, 1280, 4244] := by
  rw [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec]
  refine verified_parts [10, 48, 640, 1280, 4244] tables [part0, part1, part2, part3, part4, part5, part6, part7, part8, part9, part10] (by decide +kernel) (by decide +kernel) ?_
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

end E19InsideThirteenFourCheckedPart419

open OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5

namespace E19InsideThirteenFourCheckedPart437

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.Palette := [(64603594556803, [(20,0x803200800c400803082000b000202a00804a200022500004920400124000c44804010a00884244000c810843100120a2000428202105400201480080508100128)]),
(22418044769284, [(23,0x10c400083080004a8040028808209404002480080488010114004043000810a002042400810880083104000c200803040080a4001023009008a001022402005400041484180508400124)]),
(46748927068681, [(20,0x8003200004c200802c00004a802002500002920080124008044800090a020042400110882003200840c202003040400a4200428201008c0010150040050a000124)]),
(56131657767438, [(19,0x2004c800103100040b0002028820009400802480008490080122024045000110c000242808010880403108000c200202884000a080022241000540800148)]),
(90585605734553, [(21,0x100c80000b100480b000042a00400940100124040044800210c200042808010882023200010c404002900008a080082240200540008148020050801013080004a0002124)]),
(71518362877344, [(24,0x13200010c4008028800409400802480800488020114040044800410a002042402010890003200008c412003082000c100802900080a2000228240008a0002224400054000213040004a0400124)]),
(90763699519651, [(20,0x4003200200c201002c00080a200202480004490020122040045002011200023201000c204003040800a4000228220008a2000150400052008014200104a0002124)]),
(26632198033956, [(21,0x800c800022a00800a200022500200490008122002045010010900084220040c800043081000c120002880800a0802023020008a1000224001050801013000404a0800124)]),
(28317302626473, [(13,0x200c202002c00010a20020250002045080011200044308000a20002224400052000214220004a0020124)]),
(12787402899758, [(17,0x2000c80000b100020c200012c00020490080114000844802010908004220020c4000228220008c004022810005402001480100508040128)]),
(85217025281458, [(5,0x200045000410a100028808008c0010148)]),
(17873739383349, [(14,0x13200010b000202a00100490001114001044800810c08003200200a2000228210008c20002280100540008130)]),
(96886486360249, [(9,0x100b00000a88080045020010901003040080a400802282000520040130)]),
(30250819181504, [(11,0x4c20080248002048801010c02003200010c1010028820008c02001508000520002128)]),
(12472797485383, [(5,0x23080040a20002148200050a000130)]),
(93530298822989, [(3,0x20044800210c0400308)]),
(9458227616079, [(13,0x10c200102c00100a80010250200049040011400083088000c100082900800a200802240200520100130)]),
(100660080199888, [(6,0x830800204880100a0a0002288000520080130)]),
(56195722567032, [(4,0x13080200448010050a000130)]),
(9131936351355, [(3,0x4c201001220200130)])]

private def part0 : List Nat × StartCommands :=
  ([4364, 4370, 4372, 4386, 4388, 4392],[.inl 39,
  .inl 39,
  .inl 39,
  .inl 39,
  .inr [.inr [(40,0x3403400000000019e19e03403403403418c18c18c18c00000003400000000000000003403403400000000000000000000001e01e01e01e)], .inr [(38,0x3403400000000019e19e03403403418c18c18c00000003400003400000000003403403400006a00000000000000001e01e01e01e)], .inr [(38,0x3403400000000019e19e03403403418c18c18c00000003400003400000000003403403400006a00000000000000001e01e01e01e)], .inl 17, .inl 17, .inl 17, .inl 17, .inr [(31,0x1c21c200000019e0001b41b418c18c18c18c18c00000003400000004200000003403403400006a000000)], .inr [(31,0x1c21c200000019e0001b41b418c18c18c18c18c00000003400000004200000003403403400006a000000)], .inr [(31,0x1c21c200000019e19e0001b41b418c18c18c18c18c18c000000000000042000000000034034034000000)], .inr [(29,0x1c21c200000019e0001b41b418c18c18c18c18c00003400000004200000000003403403400006a)], .inr [(29,0x1c21c200000019e0001b41b418c18c18c18c18c00003400000004200000000003403403400006a)], .inl 93, .inr [(28,0x1c21c200000019e0001b418c18c18c18c18c18c000000034000000034000000000034034034)], .inr [(28,0x1c21c200000019e0001b418c18c18c18c18c18c000000034000000034000000000034034034)], .inl 39, .inl 39, .inl 39, .inl 39, .inl 39, .inl 39, .inl 39, .inl 39, .inl 39, .inl 39, .inl 39, .inl 39, .inl 383, .inl 383, .inl 383, .inl 383, .inl 39, .inl 39, .inl 39, .inl 39, .inr [(8,0x3403400000019e19e)], .inl 401, .inl 401, .inr [(4,0x34034)], .inr [(4,0x34034)], .inr [(5,0x34034)], .inl 39, .inl 39, .inl 39, .inl 39, .inl 39],
  .inr [.inr [(38,0x1c21c200000000019e19e1b418c18c18c18c18c00000005800000000000000004204204200000000000000000000001e01e01e01e)], .inr [(36,0x1c21c200000000019e19e18c18c18c18c00000005800004200000000004204204200006a00000000000000001e01e01e01e)], .inl 17, .inl 17, .inl 17, .inl 17, .inr [(32,0x1c21c200000019e19e0001b418c18c18c18c18c00000005800000001e00000001e01e01e00006a000000000)], .inr [(29,0x1c21c200000019e0001b418c18c18c18c00000005800000004200000004204204200006a000000)], .inr [(29,0x1c21c200000019e19e0001b418c18c18c18c18c000000000000042000000000042042042000000)], .inr [(28,0x1c21c200000019e0001b418c18c18c18c00005800000004200000000004204204200000006a)], .inr [(27,0x1c21c200000019e0001b418c18c18c18c00005800000004200000000004204204200006a)], .inl 93, .inr [(28,0x1c21c200000019e19e0001b418c18c18c18c18c000000058000000042000000000042042042)], .inr [(26,0x1c21c200000019e00018c18c18c18c18c000000058000000042000000000042042042)], .inl 53, .inl 53, .inl 53, .inr [(20,0x1c21c200000000019e19e0001b418c18c18c18c18c000000000000)], .inr [(22,0x1c21c200000000019e19e0001b418c18c18c18c18c000000058000000042)], .inr [(18,0x1c200000000019e19e0001b418c18c18c18c000058000042)], .inl 53, .inr [(16,0x1c200000000019e19e0001b418c18c18c18c000058)], .inr [(16,0x1c200000000019e19e0001b418c18c18c18c000058)], .inl 75, .inr [(14,0x1c200000000019e19e0001b418c18c18c18c)], .inr [(14,0x1c200000000019e19e0001b418c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 423, .inr [(8,0x1c21c200000019e19e)], .inl 401, .inl 401, .inr [(4,0x19e19e)], .inr [(4,0x1c21c2)], .inr [(5,0x1c21c2)], .inl 437, .inl 437, .inr [], .inr [], .inr []]])
private def part1 : List Nat × StartCommands :=
  ([4400, 4418, 4424, 4432, 4620, 4626],[.inr [.inr [(38,0x1c21c200000000019e19e1b418c18c18c18c18c00000005800000000000000004204204200000000000000000000001e01e01e01e)], .inr [(36,0x1c21c200000000019e19e18c18c18c18c00000005800004200000000004204204200006a00000000000000001e01e01e01e)], .inl 17, .inl 17, .inl 17, .inl 17, .inr [(32,0x1c21c200000019e19e0001b418c18c18c18c18c00000005800000001e00000001e01e01e00006a000000000)], .inr [(29,0x1c21c200000019e0001b418c18c18c18c00000005800000004200000004204204200006a000000)], .inr [(29,0x1c21c200000019e19e0001b418c18c18c18c18c000000000000042000000000042042042000000)], .inr [(27,0x1c21c200000019e0001b418c18c18c18c00005800000004200000000004204204200006a)], .inr [(28,0x1c21c200000019e0001b418c18c18c18c00005800000004200000000004204204200000006a)], .inl 93, .inr [(28,0x1c21c200000019e19e0001b418c18c18c18c18c000000058000000042000000000042042042)], .inr [(26,0x1c21c200000019e00018c18c18c18c18c000000058000000042000000000042042042)], .inl 53, .inl 53, .inl 53, .inr [(20,0x1c21c200000000019e19e0001b418c18c18c18c18c000000000000)], .inr [(22,0x1c21c200000000019e19e0001b418c18c18c18c18c000000058000000042)], .inr [(18,0x1c200000000019e19e0001b418c18c18c18c000058000042)], .inl 53, .inr [(16,0x1c200000000019e19e0001b418c18c18c18c000058)], .inr [(16,0x1c200000000019e19e0001b418c18c18c18c000058)], .inl 75, .inr [(14,0x1c21ea00000019e19e0001b418c18c18c18c)], .inr [(14,0x1c200000000019e19e0001b418c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 423, .inr [(8,0x1c21c200000019e19e)], .inl 401, .inl 401, .inr [(4,0x19e19e)], .inr [(4,0x1c21c2)], .inr [(5,0x1c21c2)], .inl 437, .inl 437, .inr [], .inr [], .inr []],
  .inr [.inl 17, .inl 17, .inl 17, .inl 17, .inr [(34,0x1c21c200000019e19e0001b41b418c18c18c18c18c18c00000005800000000000000001e01e01e000000000000000)], .inr [(31,0x1c21c200000019e0001b41b418c18c18c18c18c000000058000000000000000042042042000000000000)], .inr [(31,0x1c21c200000019e0001b41b418c18c18c18c18c000000058000000000000000042042042000000000000)], .inr [(33,0x1c21c200000019e19e0001b41b418c18c18c18c18c18c000000000000000000000000042042042000000000000)], .inr [(30,0x1c21c200000019e0001b41b418c18c18c18c18c000058000000000000000000042042042000000000)], .inr [(30,0x1c21c200000019e0001b41b418c18c18c18c18c000058000000000000000000042042042000000000)], .inr [(30,0x1c21c200000019e19e0001b41b418c18c18c18c18c18c000000058000000000000000000042042042)], .inr [(28,0x1c21c200000019e0001b418c18c18c18c18c18c000000058000000000000000000042042042)], .inr [(28,0x1c21c200000019e0001b418c18c18c18c18c18c000000058000000000000000000042042042)], .inr [(28,0x1c21c200019e19e1b41b418c18c18c18c18c18c000000058000000000000000000042042042)], .inl 53, .inl 53, .inl 53, .inr [(22,0x1c21c200000000019e19e0001b41b418c18c18c18c18c18c000000000000)], .inr [(23,0x1c21c200000000019e19e0001b41b418c18c18c18c18c18c000000058000000)], .inr [(19,0x1c200000000019e19e0001b41b418c18c18c18c18c000058000)], .inr [(19,0x1c200000000019e19e0001b41b418c18c18c18c18c000058000)], .inr [(18,0x1c200000000019e19e0001b41b418c18c00618c18c000058)], .inr [(18,0x1c200000000019e19e0001b41b418c18c00618c18c000058)], .inl 75, .inr [(16,0x1c200000000019e19e0001b41b418c18c18c18c18c)], .inr [(16,0x1c200000000019e19e0001b41b418c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 423, .inl 423, .inr [(7,0x1b41b400019e19e)], .inl 401, .inl 401, .inr [(4,0x19e19e)], .inr [(4,0x1c21c2)], .inr [(5,0x1c21c2)], .inl 437, .inl 437, .inr [], .inr [], .inr []],
  .inr [.inl 17, .inl 17, .inl 17, .inl 17, .inr [(32,0x1c21c200000019e19e0001b418c18c18c18c18c00000005800001e00000000001e01e01e00006a000000000)], .inr [(30,0x1c21c200000019e0001b418c18c18c18c00000005800004200000000004204204200000006a000000)], .inr [(29,0x1c21c200000019e0001b418c18c18c18c00000005800004200000000004204204200006a000000)], .inr [(30,0x1c21c200000019e19e0001b418c18c18c18c18c000000000042000000000000042042042000000000)], .inr [(29,0x1c21c200000019e0001b418c18c18c18c00005800004200000000000004204204200000000006a)], .inr [(28,0x1c21c200000019e0001b418c18c18c18c00005800004200000000000004204204200000006a)], .inl 93, .inr [(28,0x1c21c200000019e19e0001b418c18c18c18c18c000000058000042000000000000042042042)], .inr [(26,0x1c21c200000019e00018c18c18c18c18c000000058000042000000000000042042042)], .inr [(26,0x1c21c200019e19e1b418c18c18c18c18c000000058000042000000000000042042042)], .inl 53, .inl 53, .inl 53, .inr [(19,0x1c21c200000000019e19e0001b418c18c18c18c18c000000000)], .inr [(21,0x1c21c200000000019e19e0001b418c18c18c18c18c000000058000042)], .inr [(18,0x1c200000000019e19e0001b418c18c18c18c000058000042)], .inr [(17,0x1c200000000019e19e0001b418c18c18c18c000058042)], .inl 53, .inr [(16,0x1c200000000019e19e0001b418c18c18c18c000058)], .inl 75, .inr [(14,0x1c200000000019e19e0001b418c18c18c18c)], .inr [(14,0x1c200000000019e19e0001b418c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 423, .inr [(7,0x1b41b400019e19e)], .inl 401, .inl 401, .inr [(4,0x19e19e)], .inr [(4,0x1c21c2)], .inr [(5,0x1c21c2)], .inl 437, .inl 437, .inr [], .inr [], .inr []],
  .inr [.inl 17, .inl 17, .inl 17, .inl 17, .inr [(32,0x1c21c200000019e19e0001b418c18c18c18c18c00000005800001e00000000001e01e01e00006a000000000)], .inr [(29,0x1c21c200000019e0001b418c18c18c18c00000005800004200000000004204204200006a000000)], .inr [(30,0x1c21c200000019e0001b418c18c18c18c00000005800004200000000004204204200000006a000000)], .inr [(30,0x1c21c200000019e19e0001b418c18c18c18c18c000000000042000000000000042042042000000000)], .inr [(28,0x1c21c200000019e0001b418c18c18c18c00005800004200000000000004204204200000006a)], .inr [(29,0x1c21c200000019e0001b418c18c18c18c00005800004200000000000004204204200000000006a)], .inl 93, .inr [(28,0x1c21c200000019e19e0001b418c18c18c18c18c000000058000042000000000000042042042)], .inr [(26,0x1c21c200000019e00018c18c18c18c18c000000058000042000000000000042042042)], .inr [(26,0x1c21c200019e19e1b418c18c18c18c18c000000058000042000000000000042042042)], .inl 53, .inl 53, .inl 53, .inr [(19,0x1c21c200000000019e19e0001b418c18c18c18c18c000000000)], .inr [(21,0x1c21c200000000019e19e0001b418c18c18c18c18c000000058000042)], .inr [(17,0x1c200000000019e19e0001b418c18c18c18c000058042)], .inr [(18,0x1c200000000019e19e0001b418c18c18c18c000058000042)], .inl 53, .inr [(16,0x1c200000000019e19e0001b418c18c18c18c000058)], .inl 75, .inr [(14,0x1c200000000019e19e0001b418c18c18c18c)], .inr [(14,0x1c200000000019e19e0001b418c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 423, .inr [(7,0x1b41b400019e19e)], .inl 401, .inl 401, .inr [(4,0x19e19e)], .inr [(4,0x1c21c2)], .inr [(5,0x1c21c2)], .inl 437, .inl 437, .inr [], .inr [], .inr []],
  .inl 17,
  .inl 17])
private def part2 : List Nat × StartCommands :=
  ([4628, 4642, 4644, 4648, 4656, 4738],[.inl 17,
  .inl 17,
  .inr [.inr [(31,0x1e01e01e00001e01e0000001b41b418c18c01e01e18c18c00000000000001e00000000001e01e01e000000)], .inr [(29,0x1e01e00001e0000001b41b418c01e01e18c18c00001e00000001e00000000001e01e01e00006a)], .inr [(29,0x1e01e00001e0000001b41b418c01e01e18c18c00001e00000001e00000000001e01e01e00006a)], .inl 93, .inr [(28,0x1c21c200019e0000001b418c18c18c18c18c18c00000001e00000001e00000000001e01e01e)], .inr [(28,0x1c21c200019e0000001b418c18c18c18c18c18c00000001e00000001e00000000001e01e01e)], .inl 17, .inl 17, .inl 17, .inl 17, .inl 17, .inl 17, .inl 17, .inl 17, .inl 17, .inl 17, .inl 17, .inl 17, .inl 383, .inl 383, .inl 17, .inl 17, .inl 383, .inl 383, .inl 423, .inl 423, .inr [(7,0x1e01e00001e01e)], .inr [(7,0x1e01e00001e01e)], .inl 17, .inl 17, .inr [(4,0x1e01e)], .inr [(5,0x1e01e)], .inl 17, .inl 17, .inl 17, .inl 17, .inl 17],
  .inr [.inr [(29,0x1c21c200019e0000001b41b418c18c18c18c18c000000000000042000000000042042042000000)], .inr [(27,0x1c21c20000000001b41b418c18c18c18c00005800000004200000000004204204200006a)], .inl 93, .inr [(28,0x1c21c200019e0000001b41b418c18c18c18c18c000000058000000042000000000042042042)], .inr [(26,0x1c21c20000000001b418c18c18c18c18c000000058000000042000000000042042042)], .inl 53, .inl 53, .inl 53, .inr [(20,0x1c21c200000019e0000001b41b418c18c18c18c18c000000000000)], .inr [(22,0x1c21c200000019e0000001b41b418c18c18c18c18c000000058000000042)], .inr [(18,0x1c200000019e0000001b41b418c18c18c18c000058000042)], .inl 53, .inr [(16,0x1c200000019e0000001b41b418c18c18c18c000058)], .inr [(16,0x1c200000019e0000001b41b418c18c18c18c000058)], .inl 75, .inr [(14,0x1c200000019e0000001b41b418c18c18c18c)], .inr [(14,0x1c200000019e0000001b41b418c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 423, .inl 423, .inr [(6,0x1b41b400019e)], .inr [(6,0x1c21c200019e)], .inl 401, .inr [(4,0x1c21c2)], .inr [(5,0x1c21c2)], .inl 437, .inl 437, .inr [], .inl 437, .inr []],
  .inr [.inr [(29,0x1c21c200019e0000001b41b418c18c18c18c18c000000000000042000000000042042042000000)], .inr [(27,0x1c20001c21c20000000001b41b418c18c18c18c00005800000004200000000004204204200006a)], .inl 93, .inr [(28,0x1c21c200019e0000001b41b418c18c18c18c18c000000058000000042000000000042042042)], .inr [(26,0x1c21c20000000001b418c18c18c18c18c000000058000000042000000000042042042)], .inl 53, .inl 53, .inl 53, .inr [(20,0x1c21c200000019e0000001b41b418c18c18c18c18c000000000000)], .inr [(22,0x1c21c200000019e0000001b41b418c18c18c18c18c000000058000000042)], .inr [(18,0x1c200000019e0000001b41b418c18c18c18c000058000042)], .inl 53, .inr [(16,0x1c200000019e0000001b41b418c18c18c18c000058)], .inr [(16,0x1c200000019e0000001b41b418c18c18c18c000058)], .inl 75, .inr [(14,0x1c21ea00019e0000001b41b418c18c18c18c)], .inr [(14,0x1c200000019e0000001b41b418c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 423, .inl 423, .inr [(6,0x1b41b400019e)], .inr [(6,0x1c21c200019e)], .inl 401, .inr [(4,0x1c21c2)], .inr [(5,0x1c21c2)], .inl 437, .inl 437, .inr [], .inl 437, .inr []],
  .inr [.inl 93, .inr [(28,0x1c21c200019e0000001b418c18c18c18c18c18c000000000000042000000000000042042042)], .inr [(28,0x1c21c200019e0000001b418c18c18c18c18c18c000000000000042000000000000042042042)], .inr [(28,0x1c21c219e19e0001b41b418c18c18c18c18c18c000000000000042000000000000042042042)], .inl 53, .inl 53, .inl 53, .inr [(22,0x1c21c200000019e19e0000001b41b418c18c18c18c18c18c000000000000)], .inr [(23,0x1c21c200000019e19e0000001b41b418c18c18c18c18c18c000000000000042)], .inr [(19,0x1c200000019e19e0000001b41b418c18c18c18c18c000000042)], .inr [(19,0x1c200000019e19e0000001b41b418c18c18c18c18c000000042)], .inl 53, .inr [(17,0x1c200000019e19e0000001b41b418c18c18c18c18c000)], .inr [(17,0x1c200000019e19e0000001b41b418c18c18c18c18c000)], .inr [(16,0x1c200000019e19e0000001b41b400718c18c18c18c)], .inr [(16,0x1c200000019e19e0000001b41b400718c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 423, .inl 423, .inr [(6,0x1b41b419e19e)], .inr [(7,0x1c21c200019e19e)], .inl 401, .inl 401, .inr [(4,0x19e19e)], .inl 477, .inl 437, .inl 437, .inr [], .inr [], .inl 459]])
private def part3 : List Nat × StartCommands :=
  ([4744, 4752, 4866, 4868, 4872, 4880],[.inr [.inl 93, .inl 93, .inr [(26,0x1c21c20000000001b418c18c18c18c18c000058000000042000000000000042042042)], .inr [(26,0x1c21c219e0001b41b418c18c18c18c18c000058000000042000000000000042042042)], .inl 53, .inl 53, .inl 53, .inr [(19,0x1c21c200000019e0000001b41b418c18c18c18c18c000000000)], .inr [(21,0x1c21c200000019e0000001b41b418c18c18c18c18c000058000000042)], .inr [(18,0x1c200000019e0000001b41b418c18c18c18c000058000042)], .inr [(17,0x1c200000019e0000001b41b418c18c18c18c058000042)], .inl 53, .inr [(16,0x1c200000019e0000001b41b418c18c18c18c000058)], .inr [(15,0x1c200000019e0000001b41b418c18c18c18c058)], .inl 75, .inr [(14,0x1c200000019e0000001b41b418c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 423, .inl 423, .inr [(5,0x1b41b419e)], .inr [(6,0x1c21c200019e)], .inl 401, .inr [(4,0x19e19e)], .inl 477, .inl 437, .inl 437, .inr [], .inr [], .inl 459],
  .inr [.inl 93, .inl 93, .inr [(26,0x1c21c20000000001b418c18c18c18c18c000058000000042000000000000042042042)], .inr [(26,0x1c21c219e0001b41b418c18c18c18c18c000058000000042000000000000042042042)], .inl 53, .inl 53, .inl 53, .inr [(19,0x1c21c200000019e0000001b41b418c18c18c18c18c000000000)], .inr [(21,0x1c21c200000019e0000001b41b418c18c18c18c18c000058000000042)], .inr [(17,0x1c200000019e0000001b41b418c18c18c18c058000042)], .inr [(18,0x1c200000019e0000001b41b418c18c18c18c000058000042)], .inl 53, .inr [(15,0x1c200000019e0000001b41b418c18c18c18c058)], .inr [(16,0x1c200000019e0000001b41b418c18c18c18c000058)], .inl 75, .inr [(14,0x1c200000019e0000001b41b418c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 423, .inl 423, .inr [(5,0x1b41b419e)], .inr [(6,0x1c21c200019e)], .inl 401, .inr [(4,0x19e19e)], .inl 477, .inl 437, .inl 437, .inr [], .inr [], .inl 459],
  .inl 93,
  .inr [.inl 53, .inl 53, .inl 53, .inr [(22,0x6a06a00000006a06a00000006a06a18c18c18c18c18c18c000000000000)], .inr [(24,0x6a06a00000006a06a00000006a06a18c18c18c18c18c18c06a000058000000042)], .inr [(20,0x6a00000006a06a00000006a06a18c18c18c18c18c000058000042)], .inr [(20,0x6a00006a00000006a06a00000006a06a18c18c18c18c18c00005806a042)], .inl 53, .inl 93, .inl 93, .inl 75, .inl 93, .inl 93, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 93, .inl 93, .inr [(7,0x6a06a00006a06a)], .inr [(8,0x6a06a00000006a06a)], .inl 93, .inl 93, .inr [(4,0x6a06a)], .inl 93, .inl 93, .inl 93, .inr [], .inl 93, .inl 93],
  .inr [.inl 53, .inl 53, .inl 53, .inr [(20,0x1c21c200000019e0000001b418c18c18c18c18c18c000000000000)], .inr [(22,0x1c21c200000019e0000001b418c18c18c18c18c18c000000058000000042)], .inr [(18,0x1c200000019e0000001b418c18c18c18c18c000058000042)], .inr [(18,0x1c200000019e0000001b418c18c18c18c18c000058000042)], .inl 53, .inr [(16,0x1c200000019e0000001b418c18c18c18c18c000058)], .inr [(16,0x1c200000019e0000001b418c18c18c18c18c000058)], .inl 75, .inr [(14,0x1c200000019e0000001b418c18c18c18c18c)], .inr [(14,0x1c200000019e0000001b418c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 423, .inr [(6,0x1b41b400019e)], .inr [(7,0x1c21c200000019e)], .inl 401, .inr [(4,0x19e19e)], .inr [(4,0x1c21c2)], .inl 437, .inl 437, .inr [], .inl 437, .inl 459],
  .inr [.inl 53, .inl 53, .inl 53, .inr [(20,0x1c21c200000019e0000001b418c18c18c18c18c18c000000000000)], .inr [(22,0x1c21c200000019e0000001b418c18c18c18c18c18c000000058000000042)], .inr [(18,0x1c200000019e0000001b418c18c18c18c18c000058000042)], .inr [(18,0x1c200000019e0000001b418c18c18c18c18c000058000042)], .inl 53, .inr [(16,0x1c200000019e0000001b418c18c18c18c18c000058)], .inr [(16,0x1c200000019e0000001b418c18c18c18c18c000058)], .inl 75, .inr [(14,0x1c200000019e0000001b418c18c18c18c18c)], .inr [(14,0x1c200000019e0000001b418c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 423, .inr [(6,0x1b41b400019e)], .inr [(7,0x1c21c200000019e)], .inl 401, .inr [(4,0x19e19e)], .inr [(4,0x1c21c2)], .inl 437, .inl 437, .inr [], .inl 437, .inl 459]])
private def part4 : List Nat × StartCommands :=
  ([4896, 5132, 5138, 5140, 5154, 5156],[.inr [.inl 53, .inl 53, .inl 53, .inr [(20,0x1c21c200019e19e0001b41b418c18c18c18c18c18c000000000000)], .inr [(22,0x1c21c200019e19e0001b41b418c18c18c18c18c18c000000058000000042)], .inr [(18,0x1c200019e19e0001b41b418c18c18c18c18c000058000042)], .inr [(18,0x1c200019e19e0001b41b418c18c18c18c18c000058000042)], .inl 53, .inr [(16,0x1c200019e19e0001b41b418c18c18c18c18c000058)], .inr [(16,0x1c200019e19e0001b41b418c18c18c18c18c000058)], .inl 75, .inr [(14,0x1c200019e19e0001b41b418c18c18c18c18c)], .inr [(14,0x1c200019e19e0001b41b418c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 423, .inl 423, .inr [(7,0x1c21c200019e19e)], .inl 401, .inl 401, .inr [(4,0x1c21c2)], .inl 437, .inl 437, .inr [], .inr [], .inl 459],
  .inl 53,
  .inl 53,
  .inl 53,
  .inr [.inr [(17,0x1c200000000019e19e0000001b41b418c18c18c18c18c000)], .inr [(17,0x1c200000000019e19e0000001b41b418c18c18c18c18c000)], .inr [(16,0x1c21ea00000019e19e0000001b41b418c18c18c18c18c)], .inr [(16,0x1c200000000019e19e0000001b41b418c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 423, .inl 423, .inl 423, .inr [(7,0x1c21c200000019e19e)], .inl 401, .inl 401, .inl 401, .inr [(3,0x1c21c2)], .inr [(4,0x1c21c2)], .inl 437, .inl 437, .inl 437, .inl 459],
  .inr [.inl 53, .inr [(18,0x1c200000000019e19e0000001b41b418c18c18c18c18c000058)], .inr [(18,0x1c200000000019e19e0000001b41b418c18c18c18c18c000058)], .inl 75, .inr [(16,0x1c21ea00000019e19e0000001b41b418c18c18c18c18c)], .inr [(16,0x1c200000000019e19e0000001b41b418c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 423, .inl 423, .inr [(7,0x1b41b400019e19e)], .inr [(7,0x1c21c200000019e19e)], .inl 401, .inl 401, .inr [(4,0x19e19e)], .inr [(3,0x1c21c2)], .inr [(4,0x1c21c2)], .inl 437, .inl 437, .inr [], .inr []]])
private def part5 : List Nat × StartCommands :=
  ([5160, 5168, 5186, 5192, 5200, 5250],[.inr [.inl 53, .inr [(15,0x19e19e0000001b41b418c18c18c18c058)], .inl 75, .inr [(14,0x19e19e0000001b41b418c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 423, .inl 423, .inl 423, .inr [(6,0x1c200000019e19e)], .inl 401, .inl 401, .inl 401, .inr [(2,0x1c2)], .inr [(3,0x1c2)], .inl 437, .inl 437, .inl 459],
  .inr [.inl 53, .inr [(15,0x19e19e0001b41b41b418c18c18c18c058)], .inl 75, .inr [(14,0x19e19e0000001b41b418c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 423, .inl 423, .inl 423, .inr [(6,0x1c200000019e19e)], .inl 401, .inl 401, .inl 401, .inr [(2,0x1c2)], .inr [(3,0x1c2)], .inl 437, .inl 437, .inl 459],
  .inl 53,
  .inr [.inl 75, .inr [(14,0x19e19e0000001b41b418c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 423, .inl 423, .inl 423, .inr [(7,0x1c200000019e19e)], .inl 401, .inl 401, .inl 401, .inr [(2,0x1c2)], .inl 477, .inl 437, .inr [], .inr []],
  .inr [.inl 75, .inr [(14,0x19e19e0000001b41b418c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 423, .inl 423, .inl 423, .inr [(7,0x1c200000019e19e)], .inl 401, .inl 401, .inl 401, .inr [(2,0x1c2)], .inl 477, .inl 437, .inr [], .inr []],
  .inl 75])
private def part6 : List Nat × StartCommands :=
  ([5256, 5264, 6184, 6192, 6216, 6224],[.inr [.inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 423, .inl 423, .inl 423, .inr [(6,0x1c200000019e19e)], .inl 401, .inl 401, .inl 401, .inr [(3,0x1c2)], .inl 477, .inl 437, .inr [], .inl 437],
  .inr [.inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 423, .inl 423, .inl 423, .inr [(6,0x1c200000019e19e)], .inl 401, .inl 401, .inl 401, .inr [(3,0x1c2)], .inl 477, .inl 437, .inr [], .inl 437],
  .inl 383,
  .inl 383,
  .inl 383,
  .inl 383])
private def part7 : List Nat × StartCommands :=
  ([6280, 6288, 6408, 6416, 6432, 6464],[.inl 383,
  .inl 383,
  .inl 423,
  .inl 423,
  .inr [.inl 401, .inl 401, .inl 423, .inl 423, .inl 423, .inl 423, .inl 423],
  .inr [.inl 401, .inl 401, .inl 401, .inr [(3,0x1c21c2)], .inl 437, .inl 437, .inr [], .inl 459]])
private def part8 : List Nat × StartCommands :=
  ([6664, 6672, 6688, 6784, 6912, 7176],[.inl 401,
  .inl 401,
  .inr [.inl 401, .inl 401, .inl 401, .inl 401],
  .inr [.inl 437, .inl 437, .inr [], .inl 437],
  .inr [.inl 437, .inl 437, .inl 477, .inl 437, .inl 459],
  .inl 437])
private def part9 : List Nat × StartCommands :=
  ([7184, 7200, 7232, 7296],[.inl 437,
  .inr [],
  .inr [],
  .inl 459])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check0 : checkPackedFirst [10, 160, 576, 1280, 4292] tables part0 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check1 : checkPackedFirst [10, 160, 576, 1280, 4292] tables part1 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check2 : checkPackedFirst [10, 160, 576, 1280, 4292] tables part2 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check3 : checkPackedFirst [10, 160, 576, 1280, 4292] tables part3 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check4 : checkPackedFirst [10, 160, 576, 1280, 4292] tables part4 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check5 : checkPackedFirst [10, 160, 576, 1280, 4292] tables part5 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check6 : checkPackedFirst [10, 160, 576, 1280, 4292] tables part6 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check7 : checkPackedFirst [10, 160, 576, 1280, 4292] tables part7 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check8 : checkPackedFirst [10, 160, 576, 1280, 4292] tables part8 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check9 : checkPackedFirst [10, 160, 576, 1280, 4292] tables part9 = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec 0 3 [10, 160, 576, 1280, 4292] := by
  rw [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec]
  refine verified_parts [10, 160, 576, 1280, 4292] tables [part0, part1, part2, part3, part4, part5, part6, part7, part8, part9] (by decide +kernel) (by decide +kernel) ?_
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

end E19InsideThirteenFourCheckedPart437

set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5_H2_R1_H3_R1.H1 := by
  unfold OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5_H2_R1_H3_R1.H1
  try rw [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.range_spec]
  intro xs hx
  change xs ∈ [[10, 36, 80, 640, 6416], [10, 36, 80, 640, 6912], [10, 36, 144, 576, 4866], [10, 36, 144, 768, 5186], [10, 36, 144, 768, 5384], [10, 36, 144, 2560, 4424], [10, 36, 144, 2560, 4648], [10, 36, 144, 2560, 5200], [10, 36, 144, 2560, 5380], [10, 48, 192, 768, 4172], [10, 48, 192, 768, 4242], [10, 48, 192, 768, 4392], [10, 48, 640, 1280, 4244], [10, 160, 576, 1280, 4292]] at hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simpa only [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec] using E19InsideThirteenFourCheckedPart116.tail
  · simpa only [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec] using E19InsideThirteenFourCheckedPart117.tail
  · simpa only [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec] using E19InsideThirteenFourCheckedPart196.tail
  · simpa only [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec] using E19InsideThirteenFourCheckedPart258.tail
  · simpa only [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec] using E19InsideThirteenFourCheckedPart269.tail
  · simpa only [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec] using E19InsideThirteenFourCheckedPart313.tail
  · simpa only [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec] using E19InsideThirteenFourCheckedPart318.tail
  · simpa only [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec] using E19InsideThirteenFourCheckedPart335.tail
  · simpa only [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec] using E19InsideThirteenFourCheckedPart338.tail
  · simpa only [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec] using E19InsideThirteenFourCheckedPart358.tail
  · simpa only [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec] using E19InsideThirteenFourCheckedPart362.tail
  · simpa only [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec] using E19InsideThirteenFourCheckedPart372.tail
  · simpa only [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec] using E19InsideThirteenFourCheckedPart419.tail
  · simpa only [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec] using E19InsideThirteenFourCheckedPart437.tail
