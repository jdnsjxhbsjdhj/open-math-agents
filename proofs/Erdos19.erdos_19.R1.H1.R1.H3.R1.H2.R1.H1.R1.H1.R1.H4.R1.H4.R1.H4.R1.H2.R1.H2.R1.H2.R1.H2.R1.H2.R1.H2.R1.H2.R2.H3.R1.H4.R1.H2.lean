import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2_H3_R1_H4_R1

/-! Verify a bounded group of outside-star outside-star colorings. -/

open E19OutsideBoundedCoverage E19OutsideBoundedTree
open E19OutsideHybridTree (from_hybrid_multiple_tree)

namespace E19OutsideMaskedGroups0

private def H1 : Prop := Classical.choose (cover_form_goal 1 5 [2180] [2576, 4360, 4368])
private def H2 : Prop := Classical.choose (cover_form_goal 1 5 [2180] [2816, 4176, 4610, 4612, 4616, 4624, 4736, 4864, 6160, 6400, 6656])
private def H3 : Prop := Classical.choose (cover_form_goal 1 5 [2180] [2320, 4114, 4226, 4232])
private def H4 : Prop := Classical.choose (cover_form_goal 1 5 [2180] [4108, 4116, 4144, 4240, 4354, 4356])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2_H3_R1_H4_R1.H2 := by
  intro h1 h2 h3 h4
  apply (Classical.choose_spec (cover_form_goal 1 6 [] [2180])).mpr
  intro m hm ht
  obtain rfl := List.mem_singleton.mp hm
  have covered : Classical.choose
      (cover_form_goal 1 5 [2180] ([2576, 4360, 4368] ++ [2816, 4176, 4610, 4612, 4616, 4624, 4736, 4864, 6160, 6400, 6656] ++ [2320, 4114, 4226, 4232] ++ [4108, 4116, 4144, 4240, 4354, 4356])) := by
    apply (Classical.choose_spec (cover_form_goal 1 5 [2180] ([2576, 4360, 4368] ++ [2816, 4176, 4610, 4612, 4616, 4624, 4736, 4864, 6160, 6400, 6656] ++ [2320, 4114, 4226, 4232] ++ [4108, 4116, 4144, 4240, 4354, 4356]))).mpr
    intro m hm ht
    simp only [List.mem_append, or_assoc] at hm
    rcases hm with h1m | h2m | h3m | h4m
    · exact (Classical.choose_spec (cover_form_goal 1 5 [2180] [2576, 4360, 4368])).mp h1 m h1m ht
    · exact (Classical.choose_spec (cover_form_goal 1 5 [2180] [2816, 4176, 4610, 4612, 4616, 4624, 4736, 4864, 6160, 6400, 6656])).mp h2 m h2m ht
    · exact (Classical.choose_spec (cover_form_goal 1 5 [2180] [2320, 4114, 4226, 4232])).mp h3 m h3m ht
    · exact (Classical.choose_spec (cover_form_goal 1 5 [2180] [4108, 4116, 4144, 4240, 4354, 4356])).mp h4 m h4m ht
  have certified := from_cover_form_goal 1 5 [2180] ([2576, 4360, 4368] ++ [2816, 4176, 4610, 4612, 4616, 4624, 4736, 4864, 6160, 6400, 6656] ++ [2320, 4114, 4226, 4232] ++ [4108, 4116, 4144, 4240, 4354, 4356])
    [0, 8, 0, 8, 0, 2, 2, 2, 0, 0, 0, 8, 0, 8, 8, 8, 0, 0, 0, 0, 8, 8, 0, 0, 0, 0, 8, 8, 0, 0, 0, 0, 8, 8, 0, 0, 2, 2, 2, 2, 2, 2, 2, 2, 0, 8, 0, 0, 2] (by decide +kernel) covered
  exact (Classical.choose_spec (branch_form_goal 1 6 [2180])).mp certified ht

end E19OutsideMaskedGroups0

namespace E19OutsideMaskedGroups1

/- Verify a bounded group of outside-star outside-star colorings. -/

open E19OutsideBoundedCoverage E19OutsideBoundedTree
open E19OutsideHybridTree (from_hybrid_multiple_tree)

private def packedPaletteRows : Nat → Nat → List (Nat × Nat)
  | 0, _ => []
  | n+1, bits => (bits &&& 8191, (bits >>> 13) &&& 15) :: packedPaletteRows n (bits >>> 17)

private def treecertify2576_3328 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x5632487aa697839a85602945352694857046749a518491312012730, (packedPaletteRows 6 0x2b080d40208881440821215050)) [(0x7906457a2546383a5898024915793a685047489761aa81132207630, (packedPaletteRows 5 0x742068902c24161045042)), (0x490728a92a56373816550418737964758046a285419651132409230, (packedPaletteRows 4 0xa9013c408e1415012))] [exclude, color 0x70a933464960a2a4599875526a839478a61578345a21215701320, exclude, exclude, exclude, exclude, exclude, color 0x539839542151467847618964a7987465065894737602123023510, exclude, exclude, exclude, color 0x950983a8947a8635345609a349505864761874a24521612201830, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 19,
    shareMany (0x3215a493a680728a736697457482197983469364a51640125501320, (packedPaletteRows 6 0x2b080542049402c42221415048)) [(0x567a42a8340957475965618a98a351468a128217463160123302450, (packedPaletteRows 4 0x6a043c822a2053088)), (0x5346784524805a79a416a915958237a93681a718692160132203450, (packedPaletteRows 6 0xe804d300490134481a210f0a0))] [color 0x2903872154963437587940686a45704a8198679a6415136502130, exclude, color 0x5178164368209479a3a78459386a55a9784954a16420231051230, exclude, exclude, exclude, exclude, exclude, exclude, color 0x469775253a4a451695067571a98a49736316489a1602231032450, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x5264875aa942788923069437317596756084894a615961312015230, (packedPaletteRows 9 0x15840aa2015008e410111008483c20aa0a15048)) [(0x53094a676981a3a874702549259387765084495812a8a1132205130, (packedPaletteRows 8 0x6c202500aa500d140a84434141a090d042)), (0x8497a58325174a56290694373a5869786054a245768691312018230, (packedPaletteRows 5 0x5240990104441e2101090))] [exclude, exclude, exclude, exclude, exclude, exclude, color 0x46193795284568438561753761994a70884a75697602123023410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 19,
    shareMany (0xa574198a536703149606328729583a872095a6a8675641291052130, (packedPaletteRows 5 0x722079042444122109104)) [(0xa574183638a70315970732482638a994205a67a4695641291052130, (packedPaletteRows 5 0xb4089a0244a0122409108)), (0xa59410439367a314978932062a586476205a497a695641271052130, (packedPaletteRows 3 0x2d08228211090))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x43795681526472548aa930161a365848a95256a7498860123023410, (packedPaletteRows 5 0x740299803c881e4113108)) [(0x482a91a6547329748530548a56a47958729169518a7760213301240, (packedPaletteRows 5 0x34808a0414809a20530a0)), (0x4163a2855784a9a476706495a495739782a68529163560213301240, (packedPaletteRows 3 0xd020e24130a0))] [color 0x8a69235981363684720547a427a859a7186798467a10132402130, color 0x53476594875619a47a7803643a912954696538128620213012570, exclude, exclude, exclude, exclude, color 0x54642974582392586806a81a94763a4953716895a610321051320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 19,
    reject 19,
    shareMany (0x4783935965028a42566014a952647306471859a76422a1832107830, (packedPaletteRows 5 0x138409a203d042a4407120)) [(0x97648a924836784a13395802517a4906571948542a7a81312205630, (packedPaletteRows 4 0x7a1005011a4401204)), (0x85238864790237241560a758a37546065719487a68995143210a230, (packedPaletteRows 2 0x2a8107120))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x83467867690455782320973a493a0a318945a158426941512201870, (packedPaletteRows 7 0x3e100e8049220a90134481a2095102)) [(0x3507886850937273a49623a83a64a17569086951a27461412201530, (packedPaletteRows 4 0x8c202d082a8093110)), (0x8250436a7619569a57743021a87498760453452893a3511920a8610, (packedPaletteRows 3 0x56100a840f410))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x293188486520a4a6292a4851962774a93568a674391640351051320, (packedPaletteRows 5 0x118407a020cc00e440f104)) [(0x57138952483678645a54a9a47915926a071863a7498460123021350, (packedPaletteRows 4 0xaa044c81064047120)), (0x5392741867302a28699a457864a51548a7694a53698640123051320, (packedPaletteRows 5 0x118403a104cc02a4405108))] [color 0x541978362a098a27454799378a5796a85148514a6420132051230, exclude, exclude, exclude, color 0x431a7051839463558675846976075489276218948602231942130, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa5607439514a8356869037298176372804a548a3275731216052410, (packedPaletteRows 4 0x9c204c901a4049102)) [(0x70526789a3015598a8964381473249738a066a35472381412206510, (packedPaletteRows 4 0x9c203500964095110)), (0x63703929a16837462840754a8165845903625697843a81217052910, (packedPaletteRows 4 0x9c201d0216804f208))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x49538a756a484972239675a1658215468a07673a418760213013420, (packedPaletteRows 6 0x2284134089a024d00964047108)) [(0x4317aa5597495461863917a2956824896a076738425560123023410, (packedPaletteRows 4 0x8a081d0206410d202))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x9707a166a83524623980634a5984712498017334895341215507260, (packedPaletteRows 3 0x36102a9015280)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x586446974135a1976527a80492a736a59361a529783360312012540, (packedPaletteRows 5 0xf8404a40450822810d202)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0x54a02899802367936436501a3754058a729667593a8831241175240 (packedPaletteRows 3 0x4e102a500d202),
    shareMany (0x679a248391476a91453a2685269a5678039418397544a0251038120, (packedPaletteRows 3 0x1e101e840f408)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0x9567042a3146873636a7042983a54390758678143928612510521a0 (packedPaletteRows 5 0x15840aa202d00aa480d202),
    share 0x42588935897a14653a7649672a4315a967089675a18760312012530 (packedPaletteRows 3 0x15040a804d208),
    reject 19,
    reject 19,
    reject 19,
    reject 19,
    reject 19,
    share 0xa401339876059a3717a8468697459564280a71486a5642231051230 (packedPaletteRows 1 0x9420),
    share 0x4809a3674a5712366304292a658956980473a5793189a1251078120 (packedPaletteRows 1 0x7840),
    reject 19,
    reject 19,
    reject 19,
    reject 19,
    reject 19,
    reject 19,
    reject 19,
    share 0x67058268a6039481532a464523799a317508241a537a81794092160 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2576_3328 : Classical.choose (branch_form_goal 1 4 [2180, 2576, 3328]) :=
  from_hybrid_multiple_tree 1 4 [2180, 2576, 3328] treecertify2576_3328 (by decide +kernel)

private def treecertify2576_4108 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x6385a4910694570839a628104252835a07564852619897132471630, (packedPaletteRows 4 0xac801d082a6005120)) [(0x63708a1359848567a78523657044a962074368a4619a42112201350, (packedPaletteRows 4 0x3e004d202644090c0)), (0x76509842a953a2917573a837402a43680765488a524891261106530, (packedPaletteRows 4 0x3c2025402624070c0))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x684a17340955923a7562810a6798346750484a192879a3221061530, (packedPaletteRows 6 0x23800f9005c203c3012104b042)) [(0x479093a83216a19743468657047198064378a832654861225502310, (packedPaletteRows 6 0x1f800f402a9014c40aa104b042))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x73494a2085796a74a7583681039983a5065847a4925051221162430, (packedPaletteRows 4 0x3e002d2026500b220)) [(0x6035245a487570393186a8270a9a693469085492856971712412530, (packedPaletteRows 3 0x54c00e44090a0)), (0x3896482156a5306771398073945a473907584649a28941221502130, (packedPaletteRows 2 0x2a500d220))] [color 0x9384a72149673507189a9346a58395608476748a8a51221062130, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x65347429963517a88a2358576956a24a0679a768492270112014350, (packedPaletteRows 5 0x7c00394044880e24130a0)) [(0x83a9492a75458369675184369987310657485678241a40221102530, (packedPaletteRows 4 0x3e001d08264043120))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x6238745967051a633a489980a769628445a97372384475112012560, (packedPaletteRows 4 0xaa1015042a4807220)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x319872398348520a2a467247971a2667893a94a1638640551051320, (packedPaletteRows 5 0xf900aa1044882a404f102)) [(0x52394183a8795a01365a94237946380756488729641680162172530, (packedPaletteRows 4 0x4c803e102a4815120))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x6738054269a41783a5692a807943a556798328a9765374112012640, (packedPaletteRows 2 0x172015840)) [(0x6148937536059a84642750a2927681a94718482a963275312013450, (packedPaletteRows 4 0x9c800d00aa4815102)), (0x654983259a05764818a2306a984673a37968a629517374112012540, (packedPaletteRows 3 0x46401e8811102))] [exclude, color 0x62485966953147a83a37957a258a58076752486a3704112012490, color 0x623946a855167748a52946a75694893a04923a878703112012360, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x6a32942865514345a7359a768895a77608937436892370112012450, (packedPaletteRows 5 0x15c009c805500a2600f202)) [(0x6942732a695136a85938a0546568473758493784a92470112012360, (packedPaletteRows 4 0x9e002c881e240f110))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x56a4207780971534831690246854893a56804772a69a61231952130, (packedPaletteRows 2 0x270807420)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x763449537aa5198658369243742a875670489a72546890112012530, (packedPaletteRows 2 0x1b8015840)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x457882a74206a351398607382146a9809764395462a921215604510, (packedPaletteRows 3 0x55101e5011202)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0x5237654389493591a8646207378a464678596a29718870112012530 (packedPaletteRows 2 0x2a804f220),
    share 0x69315638a634702974a8205478187a45059a362731aa74221106380 (packedPaletteRows 4 0x9e002e4026840b410),
    share 0x3560548975641320a76896a7487a39349a807293485472112015260 (packedPaletteRows 0 0x0),
    share 0xa7348a2614945082739096385659a7580647986152a563112071430 (packedPaletteRows 4 0x7e0026400a840f402),
    share 0x879238aa973451316976243084379858064746218a9a45112062530 (packedPaletteRows 1 0xf402),
    share 0x563628a9740a1535486a4706183a497548a31975238470221132560 (packedPaletteRows 1 0x13402),
    share 0x5632358790a4790382a94984a63357610768156a527071412415230 (packedPaletteRows 1 0x15840),
    share 0x84569703894a51377a825a421364a86750482148697a70132216530 (packedPaletteRows 1 0xd900),
    share 0x56673898a3041a275649350679746874098a342a958472112013260 (packedPaletteRows 0 0x0),
    share 0x65a43187a549233679423087576a954056895947186870112261430 (packedPaletteRows 0 0x0),
    share 0x6558419793607aa385424a589762958304677943126470112261350 (packedPaletteRows 2 0x232007840),
    share 0x5496841023a45936a95a5280773a689746838361a79670112231450 (packedPaletteRows 0 0x0),
    share 0x344056a91796856793482407a589648270597a51836562113021340 (packedPaletteRows 0 0x0),
    share 0x355799620416378935a6480578a459a7086272468a9462113012350 (packedPaletteRows 0 0x0),
    share 0x8369414209a6257835a90874219a6760784a47a1835642513501320 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2576_4108 : Classical.choose (branch_form_goal 1 4 [2180, 2576, 4108]) :=
  from_hybrid_multiple_tree 1 4 [2180, 2576, 4108] treecertify2576_4108 (by decide +kernel)

private def treecertify2576_4116 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0xa39792610837a436518742a9832564a972056849826641451052130, (packedPaletteRows 7 0x1f00229007408794044881e4113120)) [(0x2a7786143429580643179298a69853a496a7526a274641031052130, (packedPaletteRows 5 0x15c008c805508164111120))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 19,
    shareMany (0x527436128373590483a49987a59a576848967167a24641012051230, (packedPaletteRows 5 0x5420aa045488124107108)) [(0x5a639712342385094268a948a384a36758649179a65641012051230, (packedPaletteRows 4 0xae003e401e4413108))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x613525a87684530a94a3526978947687496a762981a473012012530, (packedPaletteRows 5 0x11840aa800d0826440b202)) [(0x543818769339250a769285974a1a4684a7599a73486642021051320, (packedPaletteRows 4 0x4a105500866003102)), (0x517473a1933625089572669748468a8a49358396475642021051320, (packedPaletteRows 4 0xaa800d00924411202))] [exclude, color 0x46578744853160a9a686947a359392784321978a8712021032160, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x6843435936152a076787a8329127a69568a47a82946275012019530, (packedPaletteRows 6 0x238011408aa0124c02a4807208)) [(0x684a23a96515340a5789687372859613796a9764382374012012450, (packedPaletteRows 5 0x11c005c2014c02a404b108))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x56329407586a924835678452195a731064787261a89870312431650, (packedPaletteRows 5 0x13900a9101482262415108)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0x2a67a5653245298097a3814962691247849a6345637381031071520 (packedPaletteRows 4 0x4c2055202a8111208),
    shareMany (0x6389a6785252749042157184a945639628372a84916741031036250, (packedPaletteRows 4 0x5c201d00aa5015220)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2473a25981649a0734558237a62945a841675173a84751063062190, (packedPaletteRows 3 0x4520265007208)) [(0x52a345a81697643035482957a47658789a617928316691012072340, (packedPaletteRows 2 0xa8109240))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0x513247536a694895734820364a3871489a168296574670712012930 (packedPaletteRows 4 0xaa040d00aa5005208),
    reject 19,
    reject 19,
    reject 19,
    reject 19,
    share 0x3185937a4a062784963784929241859348a7768a135642015501320 (packedPaletteRows 1 0x15840),
    share 0x6245649813a947753168a5049348a50678928759261570321132640 (packedPaletteRows 1 0x15440),
    reject 19,
    reject 19,
    reject 19,
    reject 19,
    reject 19,
    share 0x46156370235a86527398950a8157a938a4629a31876670721921350 (packedPaletteRows 0 0x0),
    share 0x3498524697a2044187a6a87575a9368539612716589561032013240 (packedPaletteRows 0 0x0),
    share 0x1a47a28359670a73926219458519429648a7945873a643081051320 (packedPaletteRows 0 0x0),
    reject 19]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2576_4116 : Classical.choose (branch_form_goal 1 4 [2180, 2576, 4116]) :=
  from_hybrid_multiple_tree 1 4 [2180, 2576, 4116] treecertify2576_4116 (by decide +kernel)

private def treecertify2576_4132 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x503934a646765478781a84230979a851109a738351a172612203640, (packedPaletteRows 4 0xaa804ca02a4109088)) [(0x524a935206863985756468a7098164a7a7045994732471312012360, (packedPaletteRows 3 0x4e400a810f090))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x53a4092881289a64691a97305483a6457069756492a641213053210, (packedPaletteRows 5 0x15c003a013c80a2120f082)) [(0x4378621308a92704659179a5844659a9450795482a3581213073210, (packedPaletteRows 4 0x6c8054a01a220d102))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x6244a35636953817a57498a157a98607493218325a7970821102460, (packedPaletteRows 5 0x159002a403d02124047088)) [(0x54386413a866259397a5679197154aa4075225a8714170321024360, (packedPaletteRows 4 0x7a0444821a210f082)), (0x961235915a464a8935487216827631560784789a654480132072530, (packedPaletteRows 4 0xaa4044820a4055102))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3a550a34276712904913485937963845967a0178246741218068230, (packedPaletteRows 4 0x6c2045042a8111108)) [(0x634793566805127aa384820739a742399548a689a46275112016530, (packedPaletteRows 3 0x2700272009208))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x614a853254032579a96779406386a16708a947896a2273512014530, (packedPaletteRows 5 0x119009a080d00a22213102)) [(0x654a0532697316a0834a827459a894748905295678a473112012630, (packedPaletteRows 2 0x26804f240)), (0x643784539805142a2a96970468a67865a739582679a273112013540, (packedPaletteRows 1 0x11900))] [exclude, exclude, color 0x68355670849371245473629a92156a80412a94582703712416530, color 0x61305a4588427906a899463a2927689310a72a582734512013540, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x6954837aa90413688647205a73825965974a24756a8573112012630, (packedPaletteRows 6 0x2780119009a0154c0124105202)) [(0x639578468a9a710369a452472183750756848a49521a50132218630, (packedPaletteRows 4 0x7c80254012404f102))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0x593874564761537a982805a66248a769a8411a32647470312012350 (packedPaletteRows 5 0x13c009a084d02268051202),
    share 0x8395a23649741a65a14848903597853257806464287a51221079130 (packedPaletteRows 3 0x1f001f080d280),
    share 0x40773a86545a6903436883401925749078533865927951221127640 (packedPaletteRows 3 0x56102a5015202),
    shareMany (0x96304733847819a0981aa643826953076584a4187294a5221526130, (packedPaletteRows 5 0xdc007c200d101a8043202)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0x6432425394516a68a75a3689a7385987940695a6872870112012430 (packedPaletteRows 4 0x7a0425008a4113202),
    share 0x694135a584052749682aa0861583567a769832a7269273421103450 (packedPaletteRows 2 0x278013408),
    share 0x46a01567195983703a4887a31929a4953a073478526971226026510 (packedPaletteRows 2 0x2b800b840),
    share 0x634836517451a99718a0752425a938a946377862a49470512203610 (packedPaletteRows 2 0x232007402),
    share 0x4930a87482a4677396765804a583912a43965162a93692115015280 (packedPaletteRows 2 0xf8011840),
    share 0x3a7a27458519329a739340655839a758607446759a8691221084130 (packedPaletteRows 2 0x230815410),
    share 0xa387493069682a14a1633487099765238705644289a4912210a7130 (packedPaletteRows 2 0x1f200d840),
    share 0x6542436a8993081597a107562457344097a676384a9371512206810 (packedPaletteRows 1 0x13840),
    share 0x5a419480836391a4196a0574725368675084856792a943221025130 (packedPaletteRows 1 0xd840),
    share 0x457938536064a7781923085419a258a37194a496127870612243650 (packedPaletteRows 1 0x13900),
    share 0x5661458923870a94a58394627a36894a7501975214a470312231560 (packedPaletteRows 0 0x0),
    share 0x65943148237059942a3680a7a861341a76494a59782870512261530 (packedPaletteRows 0 0x0),
    share 0x743853402986045a6861a5944957a2679a015a82637a61223017340 (packedPaletteRows 0 0x0),
    share 0x35567829048657a4969405a87183a99a42766728413462113013250 (packedPaletteRows 0 0x0),
    share 0x7359a1a494108548790768a3a821760627498594632462513302510 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2576_4132 : Classical.choose (branch_form_goal 1 4 [2180, 2576, 4132]) :=
  from_hybrid_multiple_tree 1 4 [2180, 2576, 4132] treecertify2576_4132 (by decide +kernel)

private def treecertify2576_4162 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x40775a36a89857636489651407934a820945374a259952121102860, (packedPaletteRows 1 0x15900)) [(0x61492354685367a78394820795a281097a81437a693375412012650, (packedPaletteRows 1 0x15104)), (0x624453a97650a699872486407a98747130859a328a5073112513240, (packedPaletteRows 1 0x15500))] [exclude, color 0x67324250a59836a8765a84319875407a196549769703112612530, color 0x6438485a35293074805a6896a949160a348926433725112016250, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x5a8376193476549471a8438925a8639280a564962a7640121052130, (packedPaletteRows 6 0x23800f300391044811e210f104)) [(0x843732a16997304518479863952638284956a726784640151052130, (packedPaletteRows 4 0xaa8025022a4415208))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x473a6a49616802716530795452734909314786a4836972125503120, (packedPaletteRows 2 0x224115204)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0x423354aa8760839519637920488a6745647a597295a970112512380 (packedPaletteRows 2 0xa810d208),
    share 0x4233658a7558a0656498917043463209743268a1348671721021a50 (packedPaletteRows 0 0x0),
    share 0x68394173a65643959a8745831235877586029a7194a470221021630 (packedPaletteRows 4 0x8e005520164413208),
    share 0x8917762071a4689256680a14458937534a0796a9387a61232043210 (packedPaletteRows 2 0x278007404),
    share 0x5264917839704a67913a3a875694652372954a8a659640121502130 (packedPaletteRows 1 0x15410),
    share 0x60423a87935806a46a5895147379238264970a3976a375121102650 (packedPaletteRows 1 0x15500),
    share 0x524a3877066540395a96158787a6294392a805a5984073121142360 (packedPaletteRows 2 0x2b200d410),
    share 0x53672a147083a91768078965a8653982095a479a472642131502130 (packedPaletteRows 1 0x7420),
    share 0x593656844687314a977a39083258a18064925779154470221125630 (packedPaletteRows 3 0x4f002a8213408),
    share 0x4697314156538098435a37206958a93756478197a45a70212281430 (packedPaletteRows 0 0x0),
    share 0x4780865684a5970396a753294873587a34650942937932112012680 (packedPaletteRows 0 0x0),
    share 0x569327128773659798a384a68a2964a40685272a457640131502130 (packedPaletteRows 0 0x0),
    share 0x644836905a50627859a978415871297a30865475a63972121143620 (packedPaletteRows 1 0x7900),
    share 0x3707613aa978646195584307938a4580954a6246279642121502130 (packedPaletteRows 0 0x0),
    share 0x566434a939867a749894250371583a180546795a768870212215630 (packedPaletteRows 0 0x0),
    share 0x0a713835479a245261584609398546624837a14a973932119608250 (packedPaletteRows 0 0x0),
    share 0x60a598608957347a8273640531847a503241868235a932119416270 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2576_4162 : Classical.choose (branch_form_goal 1 4 [2180, 2576, 4162]) :=
  from_hybrid_multiple_tree 1 4 [2180, 2576, 4162] treecertify2576_4162 (by decide +kernel)

private def treecertify2576_4164 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    share 0x4877261a968a234a25916308749435a1584396648955a3012076210 (packedPaletteRows 5 0x35008a1045021e440f208),
    shareMany (0x514973268365a49368572a068475a33791586928513874012012940, (packedPaletteRows 4 0xaa084c881e220f102)) [(0x514323647a6a859837a6720549859796718a9528316674012012340, (packedPaletteRows 2 0x264055120))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x624a836278516797895a5046937a68a591841934527573012013260, (packedPaletteRows 6 0x1380119002a1024882a4049102)) [(0x6143235885537a68694a90434267387a95615a26418977012012530, (packedPaletteRows 3 0xd082a8049208))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x693284655657a3989a7204651479a81374a55a42719473012012360, (packedPaletteRows 7 0x4f0023201540289801482222211102)) [(0x6142a358965894a6575a0769827953346a8197a2813374012012450, (packedPaletteRows 4 0xac803d009e4115108))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0x5934467758613848423aa29075175a628a5169a6953672012019840 (packedPaletteRows 2 0xf8009208),
    share 0x4937659a435184767538320569a4936a84751827694572012012830 (packedPaletteRows 3 0x4f0022804d220),
    share 0x493365776a51948a45190438678a32a687915849176172012206530 (packedPaletteRows 5 0x13c009a0445008e4411208),
    share 0x453864939751684845760a299a236773a65112a7893a72012013840 (packedPaletteRows 3 0x350416810b402),
    share 0x52314763976589494a587086a38653a183a652a2571674021102490 (packedPaletteRows 1 0x5480),
    share 0x674135a83558947917242069a8a716968a345689a24473012203510 (packedPaletteRows 2 0x1e820f402),
    share 0x315542387a63895a794603759856414986a7794a628672012014250 (packedPaletteRows 1 0x3402),
    share 0x3859a7216941312a8960587443967847369a7a84623a85012605210 (packedPaletteRows 2 0x272005420),
    share 0x5a34675962874945a64180a737458196325a2879356671021023940 (packedPaletteRows 3 0x57002a9011402),
    share 0x46a7528250782a68479a5908323a5614761548437566a1013341720 (packedPaletteRows 0 0x0),
    share 0x549736589a6a48528794402675643973a695658172aa71012201840 (packedPaletteRows 1 0x7900),
    share 0x56743588a647025945a773922136983496a739a1468670112203450 (packedPaletteRows 0 0x0),
    share 0x355867992a498a56344018652a1563642738687431aa71021302950 (packedPaletteRows 1 0x11900),
    share 0x469735435986758a168024a72479a176a9383a58926a71012204510 (packedPaletteRows 0 0x0),
    share 0x5634573037a8669825246a07416a85849357a573428870112214360 (packedPaletteRows 0 0x0),
    share 0x943767515a83428a4641907562458965a981a378926561023021340 (packedPaletteRows 0 0x0),
    share 0x4941a152546288793aa08974385749a7526159867a3762013301240 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2576_4164 : Classical.choose (branch_form_goal 1 4 [2180, 2576, 4164]) :=
  from_hybrid_multiple_tree 1 4 [2180, 2576, 4164] treecertify2576_4164 (by decide +kernel)

private def treecertify2576_4226 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    share 0x58476326013094a6138732a589278596947561a6957970412512480 (packedPaletteRows 3 0x47002a4415208),
    share 0x614453687532a70792a50594837564a6309178a8412872312016a50 (packedPaletteRows 3 0x4d08124409204),
    shareMany (0x496097546a532477243985065a86398072659459817671231108230, (packedPaletteRows 3 0x56100e8815240)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0x61455389a0326956379573a88a9467a846190372a86372412014250 (packedPaletteRows 3 0xd0216410f204),
    share 0x47356584651378924a6a782518a294a643910727a89270312016350 (packedPaletteRows 2 0x1e840b208),
    share 0x20937182746325a78a93164805874a69428675a1679649531501230 (packedPaletteRows 0 0x0),
    share 0x86475967a4938a51a9369208645847a1340879842155a2312012360 (packedPaletteRows 2 0x1b800f900),
    share 0x40759835868351a6a38a467932769479a2043516795931221402180 (packedPaletteRows 3 0x2e401b0801410),
    share 0x513746998651a985a1a037968462376a7583497a832370412204510 (packedPaletteRows 1 0x3408),
    share 0x84547a4978023528a720986373a19501764958628a7a63112901430 (packedPaletteRows 2 0x270809420),
    share 0x65393866824390a54a797a2083a1743541785975a69870112251630 (packedPaletteRows 2 0x272009840),
    share 0x563043995834a207126447589a78a11a87690584a72a72612015630 (packedPaletteRows 1 0x11840),
    share 0x98a37954956a42373265481a478a6986710495268756a0132108230 (packedPaletteRows 1 0xb840),
    share 0x659230aa5047389746829065392785a3051876846a3571712612a90 (packedPaletteRows 1 0x9840),
    share 0x4652347a35a97836547586299741563896470a98a34670112201350 (packedPaletteRows 0 0x0),
    share 0x465538023976a8567374295a9a4158619a04877a943370112241650 (packedPaletteRows 0 0x0),
    share 0x85934154a36a0a6487470692692754027659a1a3975562113021340 (packedPaletteRows 0 0x0),
    share 0x2a4926709738a78a498470535391869180456756a29643112051230 (packedPaletteRows 0 0x0),
    share 0x43829487a324697a535867048617a90a71829496a51641235501230 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2576_4226 : Classical.choose (branch_form_goal 1 4 [2180, 2576, 4226]) :=
  from_hybrid_multiple_tree 1 4 [2180, 2576, 4226] treecertify2576_4226 (by decide +kernel)

private def treecertify2576_4232 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x513664965042a79a9284980a63a358358a167474835872712015290, (packedPaletteRows 2 0x130803420)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x59326785014093a68753a2485915a6a3817434a2976870712612350, (packedPaletteRows 4 0x9e002610128049220)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0x51377648a4a25363a92497865189973a08568469371640221051320 (packedPaletteRows 4 0xac2055081e4411202),
    share 0x40588378a5126a495674693863496a950417374958a961223107520 (packedPaletteRows 3 0x5042a8091204),
    share 0x6834423655967178a9259a83478a71a645099a25817570312012630 (packedPaletteRows 6 0x238011404aa0124882a4089202),
    share 0x603341a952543769872a8793a658697698045aa5782574112201430 (packedPaletteRows 1 0x1410),
    share 0x235a697a907243894287480256762a146a98863149a645113051320 (packedPaletteRows 3 0x56401f0807420),
    share 0x46876387605a3191a85490239724859064739245386392112047810 (packedPaletteRows 2 0x1f2015440),
    share 0xa9827156a3485536a84039a27492859064733a86795690112247810 (packedPaletteRows 2 0x1f2013420),
    share 0x6737a581a80269268480974a45170946573aa674391593221103620 (packedPaletteRows 0 0x0),
    share 0x65a0349788416207926436597834a99a573108783a4472512015260 (packedPaletteRows 1 0x11840),
    share 0x564a318492437067839a3570a6962856948797a4852870112251430 (packedPaletteRows 1 0x15900),
    share 0x6547948673a9025576a4584389379a3168752156389a80112201640 (packedPaletteRows 2 0x1f2007840),
    share 0x4275a637008451a6988309679473609273a835a8692931215842510 (packedPaletteRows 1 0x15900),
    share 0x65423856748a39a364749825794631a79805896157a570112201340 (packedPaletteRows 0 0x0),
    share 0x465535023a96894a23689a757485318a0649a361742870112241350 (packedPaletteRows 0 0x0),
    share 0x9568413450897467a23879a539560a42586757a6842762113203410 (packedPaletteRows 0 0x0),
    share 0x64a35177583602a984059846784a4960257132476919615230213a0 (packedPaletteRows 0 0x0),
    share 0x07814469a3867362a5509a287a24a89507464973856642113501320 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2576_4232 : Classical.choose (branch_form_goal 1 4 [2180, 2576, 4232]) :=
  from_hybrid_multiple_tree 1 4 [2180, 2576, 4232] treecertify2576_4232 (by decide +kernel)

private def treecertify2576_4240 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    share 0xa49935a278673952648312a97a168258670a3435647671081041520 (packedPaletteRows 5 0x9c0039201488264113204),
    shareMany (0x576219634985a3042578486a319a74a87956a814627640132051230, (packedPaletteRows 3 0x3f00230811402)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x6a82263297958a65978a143636744719028534a7129871053051260, (packedPaletteRows 5 0x15c009c204d082a8089204)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x62a8789175174033566497a42386791684a595624a8491032052130, (packedPaletteRows 2 0x170815208)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0x463865140527338645a86991376850a947322743891a70721921460 (packedPaletteRows 2 0x6810b204),
    reject 19,
    share 0x53721a78a96280484237195676549396a578456817a641032051230 (packedPaletteRows 2 0x270815500),
    reject 19,
    share 0x6154389a62437056a895a78217967456928a97a1486573021021430 (packedPaletteRows 0 0x0),
    share 0x24aa8326449629764a10a232a198609573847819354830571571620 (packedPaletteRows 0 0x0),
    share 0x564658773a819275369701a21936309458a79148523170421324560 (packedPaletteRows 0 0x0),
    share 0x64759238a270864894a75816a317294790a136546379a1025615420 (packedPaletteRows 0 0x0),
    share 0x57321372aa6405878964697a49185264958a814a935640123501320 (packedPaletteRows 1 0x15840),
    share 0x8759563294a0125398a437856473287091a56528a79791046a16230 (packedPaletteRows 1 0x15840),
    share 0x49376425695708a437a94662a54186903517231a8655a1072812340 (packedPaletteRows 0 0x0),
    share 0x643132869547a97a438531835629250986a7497a516570721102430 (packedPaletteRows 0 0x0),
    share 0x54368542390489372a83568a61371657a4094795162670712291430 (packedPaletteRows 0 0x0),
    share 0x35964256897a427a8543868167927840519a5a39761461023013520 (packedPaletteRows 0 0x0),
    share 0x54773a62514a998a45386139168782950674a659784461023023510 (packedPaletteRows 0 0x0),
    share 0xa748995256408528a656799a7541641397a883627a1461032013250 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2576_4240 : Classical.choose (branch_form_goal 1 4 [2180, 2576, 4240]) :=
  from_hybrid_multiple_tree 1 4 [2180, 2576, 4240] treecertify2576_4240 (by decide +kernel)

private def treecertify2576_4256 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x513764a7594280aa97369478492586a538140784935872612015a60, (packedPaletteRows 2 0x270803408)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x6a325487674836995396250852a78157a1398149357370412012460, (packedPaletteRows 4 0xae005504068045202)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0x4598783190a256331a6048797a69740916383a45781981225604520 (packedPaletteRows 3 0x56102a804f204),
    share 0x5079a5867691025436a83228693479438501a35147983411220a560 (packedPaletteRows 3 0x36100e8055202),
    share 0x5832649584a39765628a59a6523171a36809194a683370412012450 (packedPaletteRows 5 0x11c008a044d009e4085202),
    reject 19,
    reject 19,
    reject 19,
    share 0x475691385a927247540a19931a68809563742a78946a70182645210 (packedPaletteRows 2 0x1b2007408),
    share 0x534626a13a89756a608941279485985307a6a931265870421152340 (packedPaletteRows 1 0xf408),
    share 0x650542aa6239765823709846a65718879105a4387a5971412401260 (packedPaletteRows 1 0x7840),
    share 0x6575418a0234a09957962853183a57638a79874916aa70412261450 (packedPaletteRows 1 0x7840),
    share 0x6570348a5a4192093a465972674357a68109182965a972812016840 (packedPaletteRows 2 0xf2015840),
    share 0x5430831874a269065459378592376947830a978a456a71221061420 (packedPaletteRows 0 0x0),
    share 0x5447359a763a5182230975a758121906478396a1384870612249650 (packedPaletteRows 1 0x7900),
    share 0x45668942340787527695a48194751375980698a3612570312216340 (packedPaletteRows 0 0x0),
    share 0x85304354a6729a19a78605629a787146a8954967831561223014320 (packedPaletteRows 0 0x0),
    share 0x3568317a47960685094857945a6252a019672a17583761423023140 (packedPaletteRows 0 0x0),
    share 0xa64a875951034569092a7338416a50276a497495286462113302510 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2576_4256 : Classical.choose (branch_form_goal 1 4 [2180, 2576, 4256]) :=
  from_hybrid_multiple_tree 1 4 [2180, 2576, 4256] treecertify2576_4256 (by decide +kernel)

private def treecertify2576_4288 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    share 0x483659aa76143a73499263583627581598760a45897572012012430 (packedPaletteRows 2 0x23800f420),
    share 0x6278369a2a90898a26705864a374151427965461973390415571280 (packedPaletteRows 3 0x17000a8051208),
    share 0x87a56289a964a6497341568a367535792804a813579951031041260 (packedPaletteRows 4 0x7e003d040a4405202),
    share 0x6432526a44837a189657935971863798046a76a4952870112032410 (packedPaletteRows 3 0x4d020a4113204),
    share 0x4633549956528a6458a64791468717a09835a283719872012013240 (packedPaletteRows 3 0x35011a8047208),
    reject 19,
    reject 19,
    reject 19,
    reject 19,
    share 0x57368a540a79572631479812394664953a07a941856470221631520 (packedPaletteRows 1 0xf402),
    share 0x729a8704898256514220961783429739764a81537644a1035613520 (packedPaletteRows 0 0x0),
    share 0x546935764639237a1848a9022154a8867459a938546870112205310 (packedPaletteRows 1 0x13900),
    share 0x648738564593295267a709636958439a185752743a8371012014260 (packedPaletteRows 0 0x0),
    share 0x546736457695a2839a894532158793802674879163aa71021021650 (packedPaletteRows 0 0x0),
    share 0x5427a29849576537a7063469a834403586913a84512931012612570 (packedPaletteRows 1 0xf900),
    share 0x366433958077941aa59742815a625a7693049782436470112256310 (packedPaletteRows 0 0x0),
    share 0xa48746951633956158079a6215874579826a93a8524761023024310 (packedPaletteRows 0 0x0),
    share 0x4346985572891a245902a66387a1156a47898475963762013013420 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2576_4288 : Classical.choose (branch_form_goal 1 4 [2180, 2576, 4288]) :=
  from_hybrid_multiple_tree 1 4 [2180, 2576, 4288] treecertify2576_4288 (by decide +kernel)

private def treecertify2576_4354 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    reject 19,
    reject 19,
    reject 19,
    reject 19,
    share 0x28a79a279058a95237342918a6943257463a0837645430161156720 (packedPaletteRows 2 0x23800d408),
    share 0x54397aa292a8760964216305188a5369854a9156437760123185420 (packedPaletteRows 0 0x0),
    share 0x546684798a3105685974402583a917067341987239a972112302650 (packedPaletteRows 1 0x7840),
    share 0x74968037a4926505682931a463792889371a6454637a80125147520 (packedPaletteRows 0 0x0),
    share 0x436597815074326a4976a0953796a55a408731527a4982112031260 (packedPaletteRows 0 0x0),
    share 0x367478a2556a41436895163a63a5784903758284317570221102460 (packedPaletteRows 0 0x0),
    share 0x5664a8a2354068459739548aa732599806a37139872470112231650 (packedPaletteRows 0 0x0),
    share 0x03887458243593259a712406461a376503a4899768a972191a01520 (packedPaletteRows 0 0x0),
    share 0x874553004613841a896a02753829457042968a967a49821917a2150 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2576_4354 : Classical.choose (branch_form_goal 1 4 [2180, 2576, 4354]) :=
  from_hybrid_multiple_tree 1 4 [2180, 2576, 4354] treecertify2576_4354 (by decide +kernel)

private def treecertify2576_4356 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    reject 19,
    reject 19,
    reject 19,
    reject 19,
    share 0xa987423792a80867344518695a4673164579278965a641032051230 (packedPaletteRows 0 0x0),
    share 0x45762958013085a3964726a39867a894157a432346787a012412590 (packedPaletteRows 0 0x0),
    reject 19,
    share 0x361a17739589a24452364807974826a879658469a31642051051320 (packedPaletteRows 0 0x0),
    share 0x45362764513a45998a29380481a4763681795829376977012012540 (packedPaletteRows 0 0x0),
    share 0x6473543965927518644785a2935a1880693726a7819870112203650 (packedPaletteRows 0 0x0),
    share 0x547650523849a36a7943a678a182767605936938152870112231540 (packedPaletteRows 0 0x0),
    share 0x749537682a849a16253264071539a76a5894594871a462013013820 (packedPaletteRows 0 0x0),
    share 0x758a45264a5379164884290a1946a8789562a397615562013012340 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2576_4356 : Classical.choose (branch_form_goal 1 4 [2180, 2576, 4356]) :=
  from_hybrid_multiple_tree 1 4 [2180, 2576, 4356] treecertify2576_4356 (by decide +kernel)

private def treecertify2576_4360 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    reject 19,
    reject 19,
    reject 19,
    reject 19,
    share 0x24598425302688a539a976143674763a920567923a5360181157240 (packedPaletteRows 2 0x138013410),
    share 0x6475698a5530487958463109a78a36470a238917496072121321450 (packedPaletteRows 0 0x0),
    share 0x6388293924a7501983a4a630855463a692477465821540175176230 (packedPaletteRows 0 0x0),
    reject 19,
    share 0x457a6867506431aa73503824a418830476a53865497971212205610 (packedPaletteRows 0 0x0),
    share 0x592389a684a2982567350419743693048a75743a258480161153260 (packedPaletteRows 0 0x0),
    share 0x8722495a6285458a694508916473937802a5396a217690131137240 (packedPaletteRows 1 0x15840),
    share 0x0487a46507591317245382096984786035424935786982119236710 (packedPaletteRows 0 0x0),
    share 0x8340604069a523156775281a72345a67390846189739721913a8620 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2576_4360 : Classical.choose (branch_form_goal 1 4 [2180, 2576, 4360]) :=
  from_hybrid_multiple_tree 1 4 [2180, 2576, 4360] treecertify2576_4360 (by decide +kernel)

private def treecertify2576_4368 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    reject 19,
    reject 19,
    reject 19,
    reject 19,
    reject 19,
    share 0x539a4824789209a438746525697a86a15794a157638641023051320 (packedPaletteRows 1 0xf840),
    reject 19,
    share 0x5a47687232370a5837499486981264936a573165897640121501320 (packedPaletteRows 0 0x0),
    reject 19,
    share 0x45168783623795a439a745918456345902877231489576021021360 (packedPaletteRows 0 0x0),
    share 0x56a4986253468739548976846a799a7358022537a14370121102560 (packedPaletteRows 0 0x0),
    share 0x549624623785a7a5143598397a81a6380974682794a871012036210 (packedPaletteRows 0 0x0),
    share 0x54a53238469a74a16925878967a3617408959758641261032015430 (packedPaletteRows 0 0x0),
    share 0x458984a1452606157997a4a3645756738a29371a695762031023140 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2576_4368 : Classical.choose (branch_form_goal 1 4 [2180, 2576, 4368]) :=
  from_hybrid_multiple_tree 1 4 [2180, 2576, 4368] treecertify2576_4368 (by decide +kernel)

private def treecertify2576_4384 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    reject 19,
    reject 19,
    reject 19,
    reject 19,
    share 0x759574a630584367340815a682598276a4934839276940121132750 (packedPaletteRows 2 0x1b0805404),
    reject 19,
    reject 19,
    reject 19,
    reject 19,
    share 0x644586a1539249762598741784968637150a93a178657031220a340 (packedPaletteRows 0 0x0),
    share 0x74aa2985670345474309169654382876935a39672a8690121152740 (packedPaletteRows 1 0xb840),
    share 0x63948501a9605274807345572a913a098624a583679792117423610 (packedPaletteRows 0 0x0),
    share 0x8a7473a0861599626534283a526454763a0941395a7952191087120 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2576_4384 : Classical.choose (branch_form_goal 1 4 [2180, 2576, 4384]) :=
  from_hybrid_multiple_tree 1 4 [2180, 2576, 4384] treecertify2576_4384 (by decide +kernel)

private def treecertify2576_4416 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    reject 19,
    reject 19,
    reject 19,
    reject 19,
    share 0x4a362a65163389458950766427a8953847a11743892577012012360 (packedPaletteRows 3 0x57002a8415402),
    reject 19,
    reject 19,
    reject 19,
    reject 19,
    reject 19,
    share 0x6523265437a5849696785a4a987684a19705a785924371012041260 (packedPaletteRows 0 0x0),
    share 0x45195864a798324719a2863716a26457390895a8467762031031520 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2576_4416 : Classical.choose (branch_form_goal 1 4 [2180, 2576, 4416]) :=
  from_hybrid_multiple_tree 1 4 [2180, 2576, 4416] treecertify2576_4416 (by decide +kernel)

private def treecertify2576_4736 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    reject 19,
    reject 19,
    reject 19,
    reject 19,
    reject 19,
    reject 19,
    share 0x456a86315898697a2940a31345727469018a9a82675570312214630 (packedPaletteRows 0 0x0),
    share 0x24350968a499172aa78503598672654a78918a57436761023315420 (packedPaletteRows 0 0x0),
    share 0x1726a0a94865374974a82698174545893a0686a1379643251051320 (packedPaletteRows 0 0x0),
    reject 19]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2576_4736 : Classical.choose (branch_form_goal 1 4 [2180, 2576, 4736]) :=
  from_hybrid_multiple_tree 1 4 [2180, 2576, 4736] treecertify2576_4736 (by decide +kernel)

private def treecertify2576_4864 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    reject 19,
    reject 19,
    reject 19,
    reject 19,
    reject 19,
    reject 19,
    share 0x8359332a064584a9428a97a16457148753099673185647216501320 (packedPaletteRows 0 0x0),
    share 0x5453378a9409261419a678a8265340586a298649a15762031125430 (packedPaletteRows 0 0x0),
    share 0x59a39148a65915a45048766528794a6708233781629762031423150 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2576_4864 : Classical.choose (branch_form_goal 1 4 [2180, 2576, 4864]) :=
  from_hybrid_multiple_tree 1 4 [2180, 2576, 4864] treecertify2576_4864 (by decide +kernel)

private def treecertify2576_5376 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    share 0x5945a47a69058a3661783436429827865901821a579761023312540 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2576_5376 : Classical.choose (branch_form_goal 1 4 [2180, 2576, 5376]) :=
  from_hybrid_multiple_tree 1 4 [2180, 2576, 5376] treecertify2576_5376 (by decide +kernel)

private def treecertify2576_6208 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    ]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2576_6208 : Classical.choose (branch_form_goal 1 4 [2180, 2576, 6208]) :=
  from_hybrid_multiple_tree 1 4 [2180, 2576, 6208] treecertify2576_6208 (by decide +kernel)

private def treecertify2576_6400 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    ]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2576_6400 : Classical.choose (branch_form_goal 1 4 [2180, 2576, 6400]) :=
  from_hybrid_multiple_tree 1 4 [2180, 2576, 6400] treecertify2576_6400 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2576 : Classical.choose (branch_form_goal 1 5 [2180, 2576]) := by
  apply from_cover_form_goal 1 4 [2180, 2576] [3328, 4108, 4116, 4132, 4162, 4164, 4226, 4232, 4240, 4256, 4288, 4354, 4356, 4360, 4368, 4384, 4416, 4736, 4864, 5376, 6208, 6400] [20, 0, 0, 20, 0, 0, 20, 0, 0, 20, 20, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 20, 20, 20, 20, 20, 0, 0, 20, 20, 20, 20, 20, 20, 20, 0, 0, 0, 20]
  · decide +kernel
  · apply (Classical.choose_spec (cover_form_goal 1 4 [2180, 2576] [3328, 4108, 4116, 4132, 4162, 4164, 4226, 4232, 4240, 4256, 4288, 4354, 4356, 4360, 4368, 4384, 4416, 4736, 4864, 5376, 6208, 6400])).mpr
    intro m hm ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (Classical.choose_spec (branch_form_goal 1 4 [2180, 2576, 3328])).mp certify2576_3328 ht
    · exact (Classical.choose_spec (branch_form_goal 1 4 [2180, 2576, 4108])).mp certify2576_4108 ht
    · exact (Classical.choose_spec (branch_form_goal 1 4 [2180, 2576, 4116])).mp certify2576_4116 ht
    · exact (Classical.choose_spec (branch_form_goal 1 4 [2180, 2576, 4132])).mp certify2576_4132 ht
    · exact (Classical.choose_spec (branch_form_goal 1 4 [2180, 2576, 4162])).mp certify2576_4162 ht
    · exact (Classical.choose_spec (branch_form_goal 1 4 [2180, 2576, 4164])).mp certify2576_4164 ht
    · exact (Classical.choose_spec (branch_form_goal 1 4 [2180, 2576, 4226])).mp certify2576_4226 ht
    · exact (Classical.choose_spec (branch_form_goal 1 4 [2180, 2576, 4232])).mp certify2576_4232 ht
    · exact (Classical.choose_spec (branch_form_goal 1 4 [2180, 2576, 4240])).mp certify2576_4240 ht
    · exact (Classical.choose_spec (branch_form_goal 1 4 [2180, 2576, 4256])).mp certify2576_4256 ht
    · exact (Classical.choose_spec (branch_form_goal 1 4 [2180, 2576, 4288])).mp certify2576_4288 ht
    · exact (Classical.choose_spec (branch_form_goal 1 4 [2180, 2576, 4354])).mp certify2576_4354 ht
    · exact (Classical.choose_spec (branch_form_goal 1 4 [2180, 2576, 4356])).mp certify2576_4356 ht
    · exact (Classical.choose_spec (branch_form_goal 1 4 [2180, 2576, 4360])).mp certify2576_4360 ht
    · exact (Classical.choose_spec (branch_form_goal 1 4 [2180, 2576, 4368])).mp certify2576_4368 ht
    · exact (Classical.choose_spec (branch_form_goal 1 4 [2180, 2576, 4384])).mp certify2576_4384 ht
    · exact (Classical.choose_spec (branch_form_goal 1 4 [2180, 2576, 4416])).mp certify2576_4416 ht
    · exact (Classical.choose_spec (branch_form_goal 1 4 [2180, 2576, 4736])).mp certify2576_4736 ht
    · exact (Classical.choose_spec (branch_form_goal 1 4 [2180, 2576, 4864])).mp certify2576_4864 ht
    · exact (Classical.choose_spec (branch_form_goal 1 4 [2180, 2576, 5376])).mp certify2576_5376 ht
    · exact (Classical.choose_spec (branch_form_goal 1 4 [2180, 2576, 6208])).mp certify2576_6208 ht
    · exact (Classical.choose_spec (branch_form_goal 1 4 [2180, 2576, 6400])).mp certify2576_6400 ht

private def tree4360 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    branch [
    share 0x7534a5849428a73672959614320838697863549675a590121601720 (packedPaletteRows 0 0x0),
    share 0x4975135a08a3942726898296547586958603748a473360121471a20 (packedPaletteRows 1 0x15840),
    share 0x6359460a4842306a825892a714719a96875304518934a1721037620 (packedPaletteRows 0 0x0),
    share 0x76a49062729348a41953826a17185795678304753a4a50121386920 (packedPaletteRows 1 0x7810),
    shareMany (0x289593236a409627a5a751238436829687530414a768a4511061920, (packedPaletteRows 2 0xf080f810)) [] [exclude, exclude],
    share 0x946513367832a05a3964a590485897082a657378a93572141021640 (packedPaletteRows 0 0x0),
    share 0x6456a3854178079213532807a68a9307956a4237a49372141025180 (packedPaletteRows 0 0x0),
    share 0x5694478a48016769838306527112a50a7234964759a672131302480 (packedPaletteRows 0 0x0)],
    branch [
    reject 1,
    share 0x362893754974a62175285816043691a78934687a359892051103720 (packedPaletteRows 0 0x0),
    share 0x597856765367a248398319420a4285a984634817395942011301720 (packedPaletteRows 1 0xd840),
    share 0x49a57876473155372898a642018294598a36149a365a32031109720 (packedPaletteRows 1 0x11810),
    share 0x6352696798234a4857371a4502538a0a53975a17368942411701620 (packedPaletteRows 0 0x0),
    share 0x2465a4053a371069378492678a698487910a7182954871532012530 (packedPaletteRows 0 0x0),
    share 0xa3657306442839876a8491057228961a036765927a3371542015a40 (packedPaletteRows 0 0x0),
    share 0x637a8a27583903672404195368389a902a76651874a472511061230 (packedPaletteRows 0 0x0)],
    branch [
    reject 1,
    reject 1,
    share 0x8725377569308a2569a82413a986a934586756a9347392011107520 (packedPaletteRows 0 0x0),
    share 0x95a74372547964325839642718935748a906689135a380121601520 (packedPaletteRows 0 0x0),
    share 0x4a9630a6543a2a6729319874253897680354851769a370211851620 (packedPaletteRows 1 0xb840),
    share 0x6356277a406151835949a276586984903752a729381572041184360 (packedPaletteRows 0 0x0),
    share 0x456284693a8456593a6397148a97a9580723573a268372011102540 (packedPaletteRows 0 0x0)],
    branch [
    reject 1,
    reject 1,
    reject 1,
    share 0x6285797547326349a480321665893a685794897a345590211108720 (packedPaletteRows 1 0x9810),
    share 0x5a97526326a15368a390847283799453076a714a385682141704120 (packedPaletteRows 0 0x0),
    share 0x746537063835249a9814a5079a464290a3673816a79972511021350 (packedPaletteRows 0 0x0),
    share 0x945683059371867453240a98a876a725096331a965767214102a140 (packedPaletteRows 0 0x0),
    share 0x56a9762538049415a407531853a709a7632417824a9472681102650 (packedPaletteRows 0 0x0)],
    branch [
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    share 0x593a384624324a7974592a18a258986573044756893386011105620 (packedPaletteRows 1 0xf810),
    share 0x9346a548956171764a0793484829652839a7a237681872031102640 (packedPaletteRows 0 0x0),
    share 0x648276357386589293a564179456a47593084397a28372011104260 (packedPaletteRows 0 0x0)],
    branch [
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    share 0x39578914178a07435864075a574202a491868a265315a2613026370 (packedPaletteRows 0 0x0),
    share 0x53659aa0964643187468052987639158a734371498a471022235160 (packedPaletteRows 0 0x0),
    share 0x56718645a099375653089a24a45886347a19a468137471022231650 (packedPaletteRows 0 0x0)],
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    branch [
    ],
    branch [
    ],
    branch [
    ],
    reject 1]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify4360 : Classical.choose (branch_form_goal 1 5 [2180, 4360]) :=
  from_hybrid_multiple_tree 1 5 [2180, 4360] tree4360 (by decide +kernel)

private def tree4368 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    branch [
    share 0x5248308737a49262a76998120516295887536415a349606a1541720 (packedPaletteRows 1 0xf840),
    share 0x56a712639a9743274698458a623a519856037495783832101045920 (packedPaletteRows 0 0x0),
    share 0x76a8a442323916883624957a85729a9765048339a46391501075120 (packedPaletteRows 0 0x0),
    share 0xa839574a672a97684261a0456291539750638496753850121431720 (packedPaletteRows 0 0x0),
    share 0x68725367415a953217974a3889a65296870453a9486452101086120 (packedPaletteRows 0 0x0),
    share 0x7345a7865869451a696987a26491379523074828a51472301023560 (packedPaletteRows 0 0x0),
    share 0x56a9a5343685063a484176297861499428753a739a8372101021560 (packedPaletteRows 0 0x0)],
    branch [
    reject 1,
    share 0x43a9a2765579832a5678283409459674a368947831a352011104720 (packedPaletteRows 0 0x0),
    share 0x9562a8745389a52139a3260761398786459a5697314432011706520 (packedPaletteRows 1 0x11840),
    share 0x9623467545316175a8a39206a87294a983764985371682081109520 (packedPaletteRows 0 0x0),
    share 0x358124326798a79238a31745486793490681867a459641502051230 (packedPaletteRows 0 0x0),
    share 0x53467881986406a19452763896527a9a75487421a59a71302032160 (packedPaletteRows 0 0x0),
    share 0x6563398837290925874a16536347a154a1895892467a71702014230 (packedPaletteRows 0 0x0)],
    branch [
    reject 1,
    reject 1,
    share 0x9745a7745465a12689a826016283a08694756194385582131307420 (packedPaletteRows 0 0x0),
    share 0x5a469a762268592518713496479a65743a08a795318490121807520 (packedPaletteRows 0 0x0),
    share 0x458a935a3871256427219648a685976803548415967163201049320 (packedPaletteRows 0 0x0),
    share 0xa3547179483969678a6593a11a573285047954a3812172601025460 (packedPaletteRows 0 0x0),
    share 0x46714a8a36540839a559a62718395829743a9435781372601021460 (packedPaletteRows 0 0x0)],
    branch [
    reject 1,
    reject 1,
    reject 1,
    share 0x5346497269034159a035279a1285058a749349a731638821170a420 (packedPaletteRows 0 0x0),
    share 0x85729307a4152675329461615498976804535a41798193201863720 (packedPaletteRows 1 0x15840),
    share 0xa3469178349857a45629316587a18264097341736a8172501026450 (packedPaletteRows 0 0x0),
    share 0x465186593427aa4751a36817389549830572537a482372601021460 (packedPaletteRows 0 0x0)],
    branch [
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    share 0x7462135395a58269934827379a6895780364a689475652101074120 (packedPaletteRows 0 0x0),
    share 0x537885943507129a68749559a468964a2837a461372472101026150 (packedPaletteRows 0 0x0)],
    branch [
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    share 0x13465169580627a85a27399483a75769a4827894561a72301021630 (packedPaletteRows 0 0x0),
    share 0x4591353687aa56396a241741a65237540289143a895972701024360 (packedPaletteRows 0 0x0)],
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    branch [
    ],
    branch [
    ],
    reject 1]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify4368 : Classical.choose (branch_form_goal 1 5 [2180, 4368]) :=
  from_hybrid_multiple_tree 1 5 [2180, 4368] tree4368 (by decide +kernel)

private theorem checked : E19OutsideMaskedGroups0.H1 := by
  apply (Classical.choose_spec (cover_form_goal 1 5 [2180] [2576, 4360, 4368])).mpr
  intro m hm ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl
  · exact (Classical.choose_spec (branch_form_goal 1 5 [2180, 2576])).mp certify2576 ht
  · exact (Classical.choose_spec (branch_form_goal 1 5 [2180, 4360])).mp certify4360 ht
  · exact (Classical.choose_spec (branch_form_goal 1 5 [2180, 4368])).mp certify4368 ht

end E19OutsideMaskedGroups1

namespace E19OutsideMaskedGroups2

/- Verify a bounded group of outside-star outside-star colorings. -/

open E19OutsideBoundedCoverage E19OutsideBoundedTree
open E19OutsideHybridTree (from_hybrid_multiple_tree)

private def packedPaletteRows : Nat → Nat → List (Nat × Nat)
  | 0, _ => []
  | n+1, bits => (bits &&& 8191, (bits >>> 13) &&& 15) :: packedPaletteRows n (bits >>> 17)

private def treecertify2816_4108 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x97a538409812073a42612675849581a993a6803697a061245125340, (packedPaletteRows 5 0xfc008c203d082a4407120)) [(0x5133729840469318976a67a038542975a587195846a472612052130, (packedPaletteRows 3 0x1c880218150a0))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x683059a47946301a47352680718295093a843724589471712562310, (packedPaletteRows 6 0x2380138408a4054a00a4055082)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa08934495530965687367238a417418a576840a6529841221102530, (packedPaletteRows 3 0x360426440f120)) [(0x38a0634985094756a83a4271539439a656784074526961221102830, (packedPaletteRows 4 0x8e002c881e4215110))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x593728458612791a693465318745a34908578234759370612064210, (packedPaletteRows 6 0x278015420791054808a2415102)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x67458a94a3892593256051367485648767904a28769471312031250, (packedPaletteRows 6 0x2b080f420a92014880a2801110)) [(0x6357928604153a864a3a3480972738569a6815a9526271412049130, (packedPaletteRows 4 0x5e00560416480f220)), (0x684792530315795948a2539a0676857aa6081472348471312062150, (packedPaletteRows 2 0x238015110))] [exclude, color 0x436747883045a5360586a39419642908671a59726921512201740, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0x5136929324850a847a1674315a8679695738a528639370412046210 (packedPaletteRows 4 0x79105480a6240f102),
    shareMany (0x685793750346a9638342806799a23519687a2a47815571412042130, (packedPaletteRows 5 0x11c00aa011480aa2813102)) [(0x6758948904365aa36432a07859426715a9762678519571312032140, (packedPaletteRows 3 0x3d402a4205202))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0x6a479879568453a6423965a1725a691473904532178170812032460 (packedPaletteRows 7 0x57000f0207420aa0114840e4053102),
    shareMany (0x23a47962892560759a80581437616943478a299874a641531051230, (packedPaletteRows 5 0x15c008c201d082a5009220)) [(0x73a4502563980757368891a36428173a67854046927961221041530, (packedPaletteRows 3 0x5700230215210))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x5641879383a5922563a6185497a58629a083934167a370421041250, (packedPaletteRows 3 0x46102a880f280)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x6433a719052798653945670387856484069a89265a1572112041230, (packedPaletteRows 3 0x4e04128055280)) [(0x59873a583405874360a2649156954aa09678874a293491221102750, (packedPaletteRows 3 0x1e102a500d210))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0x4675371a649398725352498a6a3692568740a927651290112041730 (packedPaletteRows 3 0x1e04228411202),
    share 0x37643654074a895861389a021372398608754696a149a2152102530 (packedPaletteRows 3 0x46041e9015410),
    share 0x593a546924089367345612758a5786846a938463179370112201450 (packedPaletteRows 2 0x27800f420),
    share 0x6749285a0564378545318a097a9438370a963967124472112061250 (packedPaletteRows 0 0x0),
    share 0x5a326975689a84671640a832597a651954a71543879470312203160 (packedPaletteRows 3 0x57001e9015402),
    share 0x47129696874aa39583a518402a46930875468461729685132201730 (packedPaletteRows 3 0x3f0027080f420),
    share 0x655940944968033728a823157a6a918786754076529781231021430 (packedPaletteRows 1 0x9840),
    share 0x649254678370495936a5471283895aa68573715a369370112201640 (packedPaletteRows 1 0x11840),
    share 0x56262a577406385a9834a06977853a8071353948152071412342160 (packedPaletteRows 1 0x11810),
    share 0x455631696a54a184723a498759785276a8909832a16870312203150 (packedPaletteRows 0 0x0),
    share 0x65456323478597826841097a535a899670437893162370112241650 (packedPaletteRows 1 0x11810),
    share 0xa589343726987821a19a076439567a678045679a512460231125830 (packedPaletteRows 0 0x0),
    share 0x64a835a9051248985a758907693546260a14374619a462713023150 (packedPaletteRows 0 0x0),
    share 0xa58944953a786843a0417625979a6461805a3265798561223012340 (packedPaletteRows 0 0x0),
    share 0x024871352a74932a576895304a496806197a4978a61641532501230 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2816_4108 : Classical.choose (branch_form_goal 1 4 [2180, 2816, 4108]) :=
  from_hybrid_multiple_tree 1 4 [2180, 2816, 4108] treecertify2816_4108 (by decide +kernel)

private def treecertify2816_4114 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    reject 7,
    shareMany (0x83657102a3940747836746835995148687950aa9648642121051230, (packedPaletteRows 5 0x7408a94054481e2113088)) [(0x573469815658a3a82364230a953498726a5481a6294270112041630, (packedPaletteRows 3 0x3d401e8413208))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x543732a1665394674894a8670192780894735665a38871212052310, (packedPaletteRows 4 0xa9404c810220930a0)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x5136927a0485398a46165380a942a6a690154898467473212052130, (packedPaletteRows 4 0x79103c811e240f104)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x6843726803154a7a35376084952a36596078a4a4879471212052130, (packedPaletteRows 4 0x8e00450226410f108)) [(0x40686a7a523096578389754a39451a7163840243287982119201650, (packedPaletteRows 4 0x5c205540164811208))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x82357196548346783a7348953a1946954072688962a640121051230, (packedPaletteRows 7 0x55022a440b208a90254481e2115104)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0x5433182729758095643a8469377a194669a25898764640121051230 (packedPaletteRows 4 0xaa0454a02a4407208),
    shareMany (0x458700346a92753296a9a842051564940a38677a598a52131681320, (packedPaletteRows 5 0x11c006c202d011e500f220)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0x6139775a842190a5254603a7398647067a398283165a74221086140 (packedPaletteRows 3 0x4610169013280),
    share 0x68399a4645722a5495248037713a894783a6956a738370121051620 (packedPaletteRows 3 0x470022840b220),
    share 0xa29439677308243825a6a4835957391a1a94784a756640112501230 (packedPaletteRows 2 0x1f0811420),
    share 0x85772a94690583368a7a87952415649364a50749687452131a01320 (packedPaletteRows 2 0x1b0801440),
    share 0x61336085942187a19547a30889672575a032647356a574221046180 (packedPaletteRows 1 0x13840),
    share 0x73996513248a487a25a93876876493a087594124576640116501230 (packedPaletteRows 2 0xf8007420),
    share 0x24a912095427789367364085561783875062949264a643181051230 (packedPaletteRows 2 0x2b8009420),
    share 0x644988737360253574653874a9a95314968a17165a9570212201630 (packedPaletteRows 0 0x0),
    share 0x34093a236a51785748150814967694795403a286a53491226a02310 (packedPaletteRows 0 0x0),
    share 0x4687a586034759483930671539a412605389477394a9a1212206810 (packedPaletteRows 0 0x0),
    share 0x37926426a34974a539a738565349178107294a92a76640115501230 (packedPaletteRows 0 0x0),
    share 0x284912075a8676524a7908435916a38a67295428479643131051230 (packedPaletteRows 0 0x0),
    share 0x2849a303586276924975864354198a892a750626479643171051230 (packedPaletteRows 0 0x0),
    share 0x04653813957a367a537826094598737a0682518a946952119201a30 (packedPaletteRows 0 0x0),
    share 0x68a583075436349676357092467512712085437894a952119021860 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2816_4114 : Classical.choose (branch_form_goal 1 4 [2180, 2816, 4114]) :=
  from_hybrid_multiple_tree 1 4 [2180, 2816, 4114] treecertify2816_4114 (by decide +kernel)

private def treecertify2816_4116 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    reject 7,
    shareMany (0x526804914a36783519787a1056a286976085785a342641432052310, (packedPaletteRows 5 0x550099405440aa1413082)) [(0x528489316369077413a9a218465a4935a89797324a5641072052310, (packedPaletteRows 3 0x44482220550a0))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x523a786964130a9756864297538a623797a8155439a371012052160, (packedPaletteRows 5 0x9840a9104482122409108)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x5946a25983670a782466185743a3693495a737a8429471012031260, (packedPaletteRows 6 0x2780118402a804d080a440f120)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x6735385794130aa85549286329a43764a875826745a471012062130, (packedPaletteRows 3 0x4e100a4113140)) [(0x59327568341a80a966842a73627a5945967847639258710120451a0, (packedPaletteRows 3 0x4f000e4815108))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x67324a595049893574257836a4736818674958a2469971012602130, (packedPaletteRows 6 0xf800f40239101482222407108)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x519389478329a07a263a3571644763856497515a649642012051230, (packedPaletteRows 3 0x46102a8411240)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa86437463825095a782518736493a7594a682716849641021051230, (packedPaletteRows 1 0x7840)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x594367584316a0a966349278671598857234a278495271021035a60, (packedPaletteRows 4 0x9e0044a00e4107202)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0x4635498350648715a62785347a46295a78932183679371021902140 (packedPaletteRows 4 0x6a10550216410b202),
    share 0x837944870625a175326496703a61485768094aa69481a2512038270 (packedPaletteRows 2 0xf8007408),
    share 0x43981a542a076997a423a598464365265387569a381651021801240 (packedPaletteRows 1 0x7420),
    share 0x467729185a064343535984761a49788569733975621a62012301240 (packedPaletteRows 2 0x17080d408),
    share 0x5433128a4509729a669573288a4976678a459736584671021043120 (packedPaletteRows 1 0x15408),
    share 0x59672a324506487637391485a16497789a25154879a642031051230 (packedPaletteRows 2 0x278011420),
    share 0x546374158367907a48969a231593258a58a46194a58172012062430 (packedPaletteRows 1 0x11840),
    share 0x458733955316079645a64298a1a8147349866a92487172012062350 (packedPaletteRows 0 0x0),
    share 0x456285639305a847a6973425a485977a9436839671a371012206150 (packedPaletteRows 1 0x13840),
    share 0x65a348a63854934874702596497a128397562157368570112201340 (packedPaletteRows 0 0x0),
    share 0x54743623609a67285659a7438a46359578a19235871371012801240 (packedPaletteRows 0 0x0),
    share 0x566380234a5695327478950679461839a7454157a92870112241360 (packedPaletteRows 0 0x0),
    share 0x64398a9426707a542517364843a65858a96727158a9561023013240 (packedPaletteRows 0 0x0),
    share 0x46a576840a7225784598413a381596251967a693857761023301240 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2816_4116 : Classical.choose (branch_form_goal 1 4 [2180, 2816, 4116]) :=
  from_hybrid_multiple_tree 1 4 [2180, 2816, 4116] treecertify2816_4116 (by decide +kernel)

private def treecertify2816_4144 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    reject 7,
    reject 7,
    shareMany (0x6539864805082313a7496017749aa47369587a54698071212254310, (packedPaletteRows 5 0x7c00994054810e208f102)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x4058694658691a37457a0534325a9778a3092674839932121102850, (packedPaletteRows 4 0x390454812a210f104)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x5a30346584569a73846945708a27907a3614618792a471212201350, (packedPaletteRows 4 0xae0046101e4087102)) [(0x57424210938a7569a76543809781a05963748a65429073112364210, (packedPaletteRows 3 0x4e101e804d202))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x523784147a298a796930754653813796458a9562384640112053210, (packedPaletteRows 3 0x3c821e4055102)) [(0x52384963a57282a99760a47153893a97845694a8763640112053210, (packedPaletteRows 4 0xaa021500aa4049108))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0x623a4764841530a189589027598736056a9732738a6971421052140 (packedPaletteRows 4 0x3e0046101e5015208),
    shareMany (0x53a81491716340849692678525967a4795a89753284640123052310, (packedPaletteRows 4 0xae003e102a5015202)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0x679aa9313548108734a29786165756389a0485297a4482142062310 (packedPaletteRows 5 0xfc003c203d012a500b204),
    share 0x53a42216761a794868379589a37474298605957642a640183053210 (packedPaletteRows 3 0x57000e8055208),
    share 0x50378945a490165a936273a53695782764380aa6279674121102450 (packedPaletteRows 2 0x2b0811500),
    share 0x382274169704a2674a8496355a3971938274732596a640115503210 (packedPaletteRows 5 0x138408a804520228111402),
    share 0x504a19a44327568597638750762a76048a9565a8391871221901420 (packedPaletteRows 1 0x7840),
    share 0x5297643861954a263a95788763149038754a384a926640112503210 (packedPaletteRows 0 0x0),
    share 0x593868071694a849627a05a4521845a0368927936a4643112052310 (packedPaletteRows 3 0x4f001f080f402),
    share 0x465756730931a8961a8a035632769480a92375982549a1221807160 (packedPaletteRows 0 0x0),
    share 0x45a5361493462863a568793089567a9854a11a84975370212201460 (packedPaletteRows 1 0x13840),
    share 0x946495180a31795486702645517636058794789234a852132702310 (packedPaletteRows 1 0x15840),
    share 0x5689763447a2a619350681a49358295837a61835a69370421105240 (packedPaletteRows 0 0x0),
    share 0x466859934a2534685830a61a7968a1540973398a471570212231460 (packedPaletteRows 1 0x13840),
    share 0x57431809657aa247a93864856a9173a685049873425642112053210 (packedPaletteRows 0 0x0),
    share 0xa90425491678849a80763567831936a80245832564a962117503210 (packedPaletteRows 0 0x0),
    share 0x68a753071936384a59460847591a582047a636a58279a2119025310 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2816_4144 : Classical.choose (branch_form_goal 1 4 [2180, 2816, 4144]) :=
  from_hybrid_multiple_tree 1 4 [2180, 2816, 4144] treecertify2816_4144 (by decide +kernel)

private def treecertify2816_4176 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    share 0x4238a6795973a3145665273974a2565a6017498594a671012042130 (packedPaletteRows 4 0x39104482224095120),
    share 0x643a958641285524a35783919567769038a48a32794371012046210 (packedPaletteRows 5 0x542079024c481e2085102),
    reject 7,
    share 0x623a57845a1935194a4673589458268930462a7698a371021062150 (packedPaletteRows 3 0x2502125011204),
    share 0x5136589a4692397365687a127489650478512a57489473012201360 (packedPaletteRows 2 0x68055280),
    share 0x5733684742a962a4736914258597a58036746193a58471021051320 (packedPaletteRows 2 0x1e804d202),
    reject 7,
    share 0x4738162554837a54696975a358a7392a906784698a2371021042150 (packedPaletteRows 0 0x0),
    share 0x563178976413272a944a9651214869047685956a387a73021805320 (packedPaletteRows 0 0x0),
    share 0x643582955a936926a74731a8678485a07493a149386371021041520 (packedPaletteRows 0 0x0),
    reject 7,
    share 0x6539764251aa985454a6811894562043869a4a68293873021103250 (packedPaletteRows 1 0xf500),
    share 0x5362684a68749a98534798524539129053a6174765a371012201680 (packedPaletteRows 0 0x0),
    share 0x54a93706384a12a35465723839875290574a8754a69471012289130 (packedPaletteRows 0 0x0),
    share 0x651a8478369525a6434971a2a7949450876371495a8872021061520 (packedPaletteRows 0 0x0),
    reject 7,
    share 0x5494aa328676827467423975639436709158a935618271012085140 (packedPaletteRows 0 0x0),
    share 0x35858a675942a1894697259263787940a6356475318a71021063120 (packedPaletteRows 0 0x0),
    share 0x87294641357164955a9687a7281948706a356954a82563012032410 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2816_4176 : Classical.choose (branch_form_goal 1 4 [2180, 2816, 4176]) :=
  from_hybrid_multiple_tree 1 4 [2180, 2816, 4176] treecertify2816_4176 (by decide +kernel)

private def treecertify2816_4226 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x57389461a536791a8337294a05465398a4968281a46640221052130, (packedPaletteRows 4 0xac203d081e8115220)) [(0x526893a43a287983a4381749057543894957617526a640112051230, (packedPaletteRows 2 0x2a8805420))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x654a36873859a394a705137926793492780546a1468871221051a30, (packedPaletteRows 3 0x2700124415204)) [(0x6a9443a830957563a437802961725a026748595761a7a1281102430, (packedPaletteRows 4 0x9e00550126480b220)), (0x8467a36a90275523470a195438758665084a719a286973112801230, (packedPaletteRows 3 0x27000a8405240))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0x9531945048913813a75046a2a765826a0279846a4594a3281206130 (packedPaletteRows 3 0x2d081e810b404),
    reject 7,
    reject 7,
    share 0x72693738514063964a038a2975452683a89147497a6645112052130 (packedPaletteRows 1 0x11840),
    share 0x78947366a073425467984025131a89068951a4a5827a43112208630 (packedPaletteRows 2 0x1b080b420),
    share 0x52841640a523983a6719807474598697804561a9285643172051230 (packedPaletteRows 2 0x2b0805420),
    reject 7,
    reject 7,
    share 0x657238653687437a65a41593028934724a9875495a8470112201630 (packedPaletteRows 1 0x15810),
    share 0x4a7678a09284635687586103744a938453a2979315a931221051260 (packedPaletteRows 1 0xb810),
    share 0x546835323a0599642a6a9843a18746489a751395482370112201560 (packedPaletteRows 0 0x0),
    reject 7,
    reject 7,
    share 0x569871395a6a349534207a816a319445a8079248576870221142530 (packedPaletteRows 0 0x0),
    share 0x348759a0529685178463054a9753616a197284864a9461223013250 (packedPaletteRows 0 0x0),
    reject 7,
    share 0x8797534625095a36051948a75846976a70842143896462113021350 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2816_4226 : Classical.choose (branch_form_goal 1 4 [2180, 2816, 4226]) :=
  from_hybrid_multiple_tree 1 4 [2180, 2816, 4226] treecertify2816_4226 (by decide +kernel)

private def treecertify2816_4232 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x6537478a493018197a052a9364a238186a537965978372412062140, (packedPaletteRows 4 0xac204d10168413220)) [(0x358896a0913754a2836534a721276a7463890575849972112046810, (packedPaletteRows 2 0x1b020b420))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0x7418234965278285973a6719047a63a9465859146a8640132051230 (packedPaletteRows 2 0x270815810),
    shareMany (0x945aa6768304a71368382419782980695473324897a570112932610, (packedPaletteRows 5 0x9c006c201500aa4415204)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x6433985a9120369a54a76981567497486503728a6538a2112047210, (packedPaletteRows 3 0x2e04128055240)) [(0x40388a55290782396954271a479a76a43508379a648981261106320, (packedPaletteRows 2 0x170815204))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x6143969582aa7521435a67982836834a16099a68342270512043150, (packedPaletteRows 4 0x7a100d009e408f202)) [(0x3149686657aa28744593a72674897a53890653a4918670221053120, (packedPaletteRows 2 0x68411220))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0x6439a67357a097253804581a26197889364a7585369571221041320 (packedPaletteRows 2 0x2aa009420),
    share 0xa7829a4946280837493605187a465326a147658a219490135175230 (packedPaletteRows 2 0x1f800b402),
    share 0x53881670925744793aa94062a69895a0367474369a5641221051320 (packedPaletteRows 1 0x7c00),
    share 0x407785763a01425356983a244398839456073146897951221607120 (packedPaletteRows 1 0x15440),
    share 0x798a76853471245346031529a681645987a335764a88a0221106720 (packedPaletteRows 3 0x4f0013020b402),
    share 0x659260773a548496a1847296052489540718368346a071312352190 (packedPaletteRows 1 0x11810),
    share 0x56a3583243579947266398470aa49696a517716a582470112201530 (packedPaletteRows 0 0x0),
    share 0x5667a3723708689435456897489a38945a179135a42470112201360 (packedPaletteRows 0 0x0),
    share 0x569a24603745a768243a7915a3988953640165241983717128026a0 (packedPaletteRows 1 0x9810),
    share 0x64583845641a7925239057a85a971a3794689186a24470312203150 (packedPaletteRows 0 0x0),
    share 0x78224954708863274a768025596a0a57641851a4639643113051320 (packedPaletteRows 2 0x270815810),
    share 0x3468794456a079823a5740962958015927867a86531562113021340 (packedPaletteRows 0 0x0),
    share 0x94863728570a532405268a4967a95a40671831946a7462113051320 (packedPaletteRows 0 0x0),
    share 0x8794545623093a4604176a8574896a90782538657a9562113021340 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2816_4232 : Classical.choose (branch_form_goal 1 4 [2180, 2816, 4232]) :=
  from_hybrid_multiple_tree 1 4 [2180, 2816, 4232] treecertify2816_4232 (by decide +kernel)

private def treecertify2816_4240 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x80a456232706969a386437859364a55298a40115749a42113801260, (packedPaletteRows 4 0x7a203c881e410f204)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0x75681a442759339247539a8614689a870a4592a7861642031051230 (packedPaletteRows 5 0xb4205a014488064115202),
    shareMany (0x36447a39526a8a35496195478743758302a62918573571021061240, (packedPaletteRows 5 0x138406a103500aa4411204)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x54366898417357566a87922935a6724a0358a51872437102104a160, (packedPaletteRows 3 0x4610128115202)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0x67384a64509361a5527638984576503987422158479a71021932160 (packedPaletteRows 1 0x9208),
    share 0x5763a28689503a5346a471282148578365479a894a6941021071320 (packedPaletteRows 1 0xfc00),
    share 0x53448591326a8278616149758a5769950384963275a677012034210 (packedPaletteRows 1 0x7408),
    share 0x57362841456a98479669843a6758915803743a95172472012032160 (packedPaletteRows 1 0x15402),
    share 0x62419585319078a95768249657288376a5947a15643473021036120 (packedPaletteRows 1 0x15402),
    share 0x54385964237183946a7185a65739904657386784a19370221106420 (packedPaletteRows 1 0xf402),
    share 0x73684a8a654099235689732a28973137a98416567344a1025017520 (packedPaletteRows 0 0x0),
    share 0x45a2a83637409926846483575976a857a3948394721371012051260 (packedPaletteRows 0 0x0),
    share 0x5a83964270a8567958946a13567392706184a814297781023314250 (packedPaletteRows 0 0x0),
    share 0x647861a1372a9394596481a3578438950a769582763472012035210 (packedPaletteRows 0 0x0),
    share 0x64479393527913a4568492a765813a76450925a3687570112206310 (packedPaletteRows 0 0x0),
    share 0x4659313508a93758586a71a2975467a394083a81769870221162350 (packedPaletteRows 0 0x0),
    share 0x64795a53802a71385297a6284a6951a469873968471461023015320 (packedPaletteRows 0 0x0),
    share 0x3a8565438679453a5947281a7549819407a267298a1462013021350 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2816_4240 : Classical.choose (branch_form_goal 1 4 [2180, 2816, 4240]) :=
  from_hybrid_multiple_tree 1 4 [2180, 2816, 4240] treecertify2816_4240 (by decide +kernel)

private def treecertify2816_4354 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x53719a7862470492a30158943676541a4657a98a697641232051230, (packedPaletteRows 3 0x46102a9007408)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0x60458a7259a34a3492436075188a97928607a373689375121106250 (packedPaletteRows 0 0x0),
    share 0x624983553087a354865a6219a6754997634a828a964470121102350 (packedPaletteRows 1 0xf404),
    reject 7,
    reject 7,
    share 0x653a43465877845625037a9192a45187960a43972a8470121132650 (packedPaletteRows 0 0x0),
    share 0x79376524a356882643138a57099683a7982761a7194a60214401230 (packedPaletteRows 0 0x0),
    share 0x427a6750754633987a5a01829625988603247a864a3981291301450 (packedPaletteRows 1 0xb810),
    share 0x654a54783904676598485a1393a82528637a94293a7370121102650 (packedPaletteRows 1 0x11840),
    reject 7,
    reject 7,
    share 0x697740a18658653734a651925814a245987a064a638982123304720 (packedPaletteRows 1 0x15840),
    share 0x05743a4843056675a96a982449671aa196730581795561232201340 (packedPaletteRows 0 0x0),
    reject 7,
    share 0x5587a3594a696243041865276a179874680a923947a462131021350 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2816_4354 : Classical.choose (branch_form_goal 1 4 [2180, 2816, 4354]) :=
  from_hybrid_multiple_tree 1 4 [2180, 2816, 4354] treecertify2816_4354 (by decide +kernel)

private def treecertify2816_4356 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    share 0x653876545263a379a8241859068a46279a84754739aa71021041360 (packedPaletteRows 1 0xb420),
    share 0x61487699537183a59253264a07973673289525134a8a78021054160 (packedPaletteRows 3 0x2700270803420),
    share 0x315a73427463982946698a0397368a6a8714a829157645012051230 (packedPaletteRows 2 0x128803408),
    reject 7,
    reject 7,
    share 0x51289376a948756a76a81309937a85498256a517624642031051230 (packedPaletteRows 1 0x3408),
    share 0x7856a47897a309a3526a50482132489131579a67543431026916720 (packedPaletteRows 0 0x0),
    share 0x984a36886974a74682547a69015743291386a519723631025015240 (packedPaletteRows 0 0x0),
    share 0x56332581346a06741a4756989a56788053248294371470721192360 (packedPaletteRows 0 0x0),
    reject 7,
    reject 7,
    branch [
    color 0x311a3975487a68449760346839a9762a585497216452021051230,
    reject 7],
    share 0x246956875314a3146982530a8a52467a9541459a786a61032012930 (packedPaletteRows 0 0x0),
    reject 7,
    branch [
    ]]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2816_4356 : Classical.choose (branch_form_goal 1 4 [2180, 2816, 4356]) :=
  from_hybrid_multiple_tree 1 4 [2180, 2816, 4356] treecertify2816_4356 (by decide +kernel)

private def treecertify2816_4360 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    share 0x673a38a05693289657a4079513436825047a89279a6974121104230 (packedPaletteRows 3 0x2e102b020b404),
    share 0x513894346a270265970976483a98a5508416824a195647312051230 (packedPaletteRows 1 0x15440),
    share 0x53a4973a925161825480623a96a86598037476a9541844271107520 (packedPaletteRows 2 0xf8007402),
    share 0x6853065534a02987a4175896a938926a75042719a63374121041280 (packedPaletteRows 3 0x47002b020f402),
    share 0x512467283a59647a4a8730925137708963548a35941340261981620 (packedPaletteRows 2 0x2b0215402),
    share 0x7359802a43956382912a07847965a48769518154a76641263051320 (packedPaletteRows 3 0x4e04128087402),
    share 0x654aa86046597849759308541a97235703a628a6987372121102640 (packedPaletteRows 1 0x13810),
    share 0x674074a038692a38455497a016536406598796578a38a2121137240 (packedPaletteRows 2 0xf080b810),
    share 0x543693a43a086694a86842517549289375a6a265719870121102340 (packedPaletteRows 0 0x0),
    share 0x47736435901a287a0a84957656788a04623936a1842981251203150 (packedPaletteRows 1 0x15810),
    share 0x6543a6948972a548734a85197345586a230989752a6370121106240 (packedPaletteRows 0 0x0),
    share 0x9748306a534538973a167084678985a072947914625642121051230 (packedPaletteRows 1 0x7810),
    share 0x347805965249346872160a75926aa75603949a15784562131041320 (packedPaletteRows 0 0x0),
    share 0xa44891a3076368578506432997850596a174675149a561232204130 (packedPaletteRows 0 0x0),
    share 0x69a7995640834256041a852758274a57386978163a9562131041320 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2816_4360 : Classical.choose (branch_form_goal 1 4 [2180, 2816, 4360]) :=
  from_hybrid_multiple_tree 1 4 [2180, 2816, 4360] treecertify2816_4360 (by decide +kernel)

private def treecertify2816_4368 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    share 0x564795a832960a93566183541a5387736842a9817a9374021041250 (packedPaletteRows 3 0x46100a880d408),
    share 0x54393592461a018a52624879975368a856348136795677021043120 (packedPaletteRows 2 0x128409402),
    share 0x98646230a96742596841052aa873708953644351987a31321701920 (packedPaletteRows 2 0x23800b420),
    share 0x3078547853162139a2360546528a750a9683a985374982141a04720 (packedPaletteRows 1 0xd408),
    share 0x623a36854608931748597a71a9284597a6235764a31a71021052680 (packedPaletteRows 2 0x268405402),
    share 0x9183a2a6089549a652134735a12770895364695473aa44021751920 (packedPaletteRows 2 0x238003402),
    share 0x68948272451605942627a39873289a4a09831657436391035617520 (packedPaletteRows 0 0x0),
    share 0x533297147a26084593a59487784163749a6529a7851641082051230 (packedPaletteRows 0 0x0),
    share 0x9778a6424a0588429363197a6753509617846284795481032516230 (packedPaletteRows 0 0x0),
    share 0x6416258731980a74597a288259645834a9679a61753473021036120 (packedPaletteRows 0 0x0),
    share 0x6479524563a43a57359076375a912a304986a684392970121162450 (packedPaletteRows 0 0x0),
    share 0x56619937a50793a64317681856a43a498257a574829872021031260 (packedPaletteRows 1 0x13840),
    share 0x3491a966a5758163524837857a4947890a626a27589762031024130 (packedPaletteRows 0 0x0),
    share 0x263479426a558a49578a16a359876a9701347912684461032013250 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2816_4368 : Classical.choose (branch_form_goal 1 4 [2180, 2816, 4368]) :=
  from_hybrid_multiple_tree 1 4 [2180, 2816, 4368] treecertify2816_4368 (by decide +kernel)

private def treecertify2816_4610 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    share 0x495693887169a75912382a740668345278549a73645a60121403120 (packedPaletteRows 1 0x7810),
    share 0x567582903468a29863a43196753a759853270471598371421041260 (packedPaletteRows 1 0x15810),
    share 0x56674361389479a43547526874519a258a079629851870321102340 (packedPaletteRows 0 0x0),
    reject 7,
    reject 7,
    share 0xa7588769530453763516074986415a047682a33a928682121041250 (packedPaletteRows 1 0x7810),
    share 0x566a514278379368835a906194617a27950a488a297370421145260 (packedPaletteRows 1 0x11810),
    share 0x3461875058a937625a58a47959476292746308a8946462131021350 (packedPaletteRows 0 0x0),
    reject 7,
    share 0x76937457a80356480418a5276a21498950326785a69562131021340 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2816_4610 : Classical.choose (branch_form_goal 1 4 [2180, 2816, 4610]) :=
  from_hybrid_multiple_tree 1 4 [2180, 2816, 4610] treecertify2816_4610 (by decide +kernel)

private def treecertify2816_4612 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    share 0x26a892a6852714953889a6470273825979315a7564337101440a120 (packedPaletteRows 0 0x0),
    share 0x86a4758258a713756259a436087543294a164928a67671013309250 (packedPaletteRows 2 0xb0813810),
    share 0x659358983906741623475628768a1448a9152754a19a70312205360 (packedPaletteRows 1 0x11840),
    reject 7,
    reject 7,
    share 0x377830a46974583a153a09869174639a27488a91457642521051230 (packedPaletteRows 1 0x15840),
    share 0x579470196a831a46863270594596a3a07548765914a642132052130 (packedPaletteRows 1 0x11810),
    share 0x645932948360a954680876537a3819132a94281a5748a1027741260 (packedPaletteRows 0 0x0),
    reject 7,
    share 0x84584957a63a319636a729042965786718547291a48641032502130 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2816_4612 : Classical.choose (branch_form_goal 1 4 [2180, 2816, 4612]) :=
  from_hybrid_multiple_tree 1 4 [2180, 2816, 4612] treecertify2816_4612 (by decide +kernel)

private def treecertify2816_4616 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    share 0x65985a674391889a5313684207467a074a56925796a472321102530 (packedPaletteRows 0 0x0),
    share 0x368140954367aa856265a79304936830978595a4821072121451260 (packedPaletteRows 0 0x0),
    share 0x653693a1347a659314498256a758275908a6a285791870421102340 (packedPaletteRows 0 0x0),
    share 0x658a57034950274a731a598689464697a8039381674072121431250 (packedPaletteRows 0 0x0),
    share 0x4684937561812a74a375964856a92a93750878452a1570321103260 (packedPaletteRows 1 0x15810),
    share 0x5685874359a14769239a071524586897034a9741268470321132650 (packedPaletteRows 0 0x0),
    share 0x567562498a01893a834a791576356239740a9a71236370421146250 (packedPaletteRows 1 0x11810),
    share 0x895136a0639a2724980624854697970843a14a87159641235501320 (packedPaletteRows 0 0x0),
    share 0x8549a67a86374a58041625797a4993570681321895a561232012340 (packedPaletteRows 0 0x0),
    share 0x76a81950647495130428a516789a63058a748572639561232402310 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2816_4616 : Classical.choose (branch_form_goal 1 4 [2180, 2816, 4616]) :=
  from_hybrid_multiple_tree 1 4 [2180, 2816, 4616] treecertify2816_4616 (by decide +kernel)

private def treecertify2816_4624 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    share 0x497692a2584166a1357493a2a56479379a045875436561021307120 (packedPaletteRows 0 0x0),
    share 0x4652758a349711953a58a90497684574683a31a9687870212302150 (packedPaletteRows 1 0x15840),
    share 0xa84385959a62779a84576a4375639637058462593813610124012a0 (packedPaletteRows 0 0x0),
    share 0x3a54493a8056173642a8358347292819746a6581a49791025602130 (packedPaletteRows 0 0x0),
    share 0x658aa803a625769446097339516842935a872187395970121351260 (packedPaletteRows 0 0x0),
    share 0x3247858629473a29a4563889467a2a980471986a271641015501230 (packedPaletteRows 0 0x0),
    share 0x46a47239a85871525298733a579475930a48984a316571021306120 (packedPaletteRows 0 0x0),
    share 0x7468a1508244a19753a8962574963961587a8695372561032203140 (packedPaletteRows 0 0x0),
    share 0x79587a46853345295a8627251a4793a106488746a91461032201350 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2816_4624 : Classical.choose (branch_form_goal 1 4 [2180, 2816, 4624]) :=
  from_hybrid_multiple_tree 1 4 [2180, 2816, 4624] treecertify2816_4624 (by decide +kernel)

private def treecertify2816_4736 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    share 0x2836271950a6a82445029681853a92971865a465743561073413720 (packedPaletteRows 1 0x9810),
    share 0x56a4923796478491845a27064a685185a3979357681170312205340 (packedPaletteRows 1 0x11810),
    share 0x6772489a162396a8546839077463289041a59528a71481053315260 (packedPaletteRows 0 0x0),
    share 0x45694532908a753663451818a5979608a2738a472693707211a4250 (packedPaletteRows 0 0x0),
    reject 7,
    reject 7,
    share 0x574365a8983547418973069641a70a764958716982a642132051230 (packedPaletteRows 0 0x0),
    share 0x1847437640872a9331809695716a0a9628748962754645231051230 (packedPaletteRows 0 0x0),
    reject 7,
    share 0x4769258305a497a517084379a1360452769812984a6643261051230 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2816_4736 : Classical.choose (branch_form_goal 1 4 [2180, 2816, 4736]) :=
  from_hybrid_multiple_tree 1 4 [2180, 2816, 4736] treecertify2816_4736 (by decide +kernel)

private def treecertify2816_5122 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    share 0x58625820a9314361790536744a687273048a9575368932191405120 (packedPaletteRows 0 0x0),
    reject 7]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2816_5122 : Classical.choose (branch_form_goal 1 4 [2180, 2816, 5122]) :=
  from_hybrid_multiple_tree 1 4 [2180, 2816, 5122] treecertify2816_5122 (by decide +kernel)

private def treecertify2816_5124 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    share 0x595a198641527a8645436a0137482979a28643a7689862013203510 (packedPaletteRows 0 0x0),
    reject 7]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2816_5124 : Classical.choose (branch_form_goal 1 4 [2180, 2816, 5124]) :=
  from_hybrid_multiple_tree 1 4 [2180, 2816, 5124] treecertify2816_5124 (by decide +kernel)

private def treecertify2816_5128 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    share 0x99680388570463462a01a497479a45703862a651728742131251390 (packedPaletteRows 0 0x0),
    share 0x87855730a643287607412a952a9869035a874a51876952191601320 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2816_5128 : Classical.choose (branch_form_goal 1 4 [2180, 2816, 5128]) :=
  from_hybrid_multiple_tree 1 4 [2180, 2816, 5128] treecertify2816_5128 (by decide +kernel)

private def treecertify2816_5136 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    share 0x46894795738a6245547198985a6412a5096751862a3762013301240 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2816_5136 : Classical.choose (branch_form_goal 1 4 [2180, 2816, 5136]) :=
  from_hybrid_multiple_tree 1 4 [2180, 2816, 5136] treecertify2816_5136 (by decide +kernel)

private def treecertify2816_5248 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    share 0x5363554207a2a89676a9849841264698150a84a5193761023143520 (packedPaletteRows 0 0x0),
    reject 7]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2816_5248 : Classical.choose (branch_form_goal 1 4 [2180, 2816, 5248]) :=
  from_hybrid_multiple_tree 1 4 [2180, 2816, 5248] treecertify2816_5248 (by decide +kernel)

private def treecertify2816_5376 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    share 0x5836a9430856a59784a0232916874195687a54721a9761032241530 (packedPaletteRows 0 0x0),
    reject 7]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2816_5376 : Classical.choose (branch_form_goal 1 4 [2180, 2816, 5376]) :=
  from_hybrid_multiple_tree 1 4 [2180, 2816, 5376] treecertify2816_5376 (by decide +kernel)

private def treecertify2816_6160 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    ]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2816_6160 : Classical.choose (branch_form_goal 1 4 [2180, 2816, 6160]) :=
  from_hybrid_multiple_tree 1 4 [2180, 2816, 6160] treecertify2816_6160 (by decide +kernel)

private def treecertify2816_7168 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    ]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2816_7168 : Classical.choose (branch_form_goal 1 4 [2180, 2816, 7168]) :=
  from_hybrid_multiple_tree 1 4 [2180, 2816, 7168] treecertify2816_7168 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2816 : Classical.choose (branch_form_goal 1 5 [2180, 2816]) := by
  apply from_cover_form_goal 1 4 [2180, 2816] [4108, 4114, 4116, 4144, 4176, 4226, 4232, 4240, 4354, 4356, 4360, 4368, 4610, 4612, 4616, 4624, 4736, 5122, 5124, 5128, 5136, 5248, 5376, 6160, 7168] [2, 2, 0, 0, 0, 8, 0, 8, 8, 8, 0, 0, 0, 0, 8, 8, 0, 0, 0, 0, 8, 8, 0, 0, 0, 0, 8, 8, 0, 0, 0, 0, 0, 8, 8, 0, 0, 0, 8, 0]
  · decide +kernel
  · apply (Classical.choose_spec (cover_form_goal 1 4 [2180, 2816] [4108, 4114, 4116, 4144, 4176, 4226, 4232, 4240, 4354, 4356, 4360, 4368, 4610, 4612, 4616, 4624, 4736, 5122, 5124, 5128, 5136, 5248, 5376, 6160, 7168])).mpr
    intro m hm ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (Classical.choose_spec (branch_form_goal 1 4 [2180, 2816, 4108])).mp certify2816_4108 ht
    · exact (Classical.choose_spec (branch_form_goal 1 4 [2180, 2816, 4114])).mp certify2816_4114 ht
    · exact (Classical.choose_spec (branch_form_goal 1 4 [2180, 2816, 4116])).mp certify2816_4116 ht
    · exact (Classical.choose_spec (branch_form_goal 1 4 [2180, 2816, 4144])).mp certify2816_4144 ht
    · exact (Classical.choose_spec (branch_form_goal 1 4 [2180, 2816, 4176])).mp certify2816_4176 ht
    · exact (Classical.choose_spec (branch_form_goal 1 4 [2180, 2816, 4226])).mp certify2816_4226 ht
    · exact (Classical.choose_spec (branch_form_goal 1 4 [2180, 2816, 4232])).mp certify2816_4232 ht
    · exact (Classical.choose_spec (branch_form_goal 1 4 [2180, 2816, 4240])).mp certify2816_4240 ht
    · exact (Classical.choose_spec (branch_form_goal 1 4 [2180, 2816, 4354])).mp certify2816_4354 ht
    · exact (Classical.choose_spec (branch_form_goal 1 4 [2180, 2816, 4356])).mp certify2816_4356 ht
    · exact (Classical.choose_spec (branch_form_goal 1 4 [2180, 2816, 4360])).mp certify2816_4360 ht
    · exact (Classical.choose_spec (branch_form_goal 1 4 [2180, 2816, 4368])).mp certify2816_4368 ht
    · exact (Classical.choose_spec (branch_form_goal 1 4 [2180, 2816, 4610])).mp certify2816_4610 ht
    · exact (Classical.choose_spec (branch_form_goal 1 4 [2180, 2816, 4612])).mp certify2816_4612 ht
    · exact (Classical.choose_spec (branch_form_goal 1 4 [2180, 2816, 4616])).mp certify2816_4616 ht
    · exact (Classical.choose_spec (branch_form_goal 1 4 [2180, 2816, 4624])).mp certify2816_4624 ht
    · exact (Classical.choose_spec (branch_form_goal 1 4 [2180, 2816, 4736])).mp certify2816_4736 ht
    · exact (Classical.choose_spec (branch_form_goal 1 4 [2180, 2816, 5122])).mp certify2816_5122 ht
    · exact (Classical.choose_spec (branch_form_goal 1 4 [2180, 2816, 5124])).mp certify2816_5124 ht
    · exact (Classical.choose_spec (branch_form_goal 1 4 [2180, 2816, 5128])).mp certify2816_5128 ht
    · exact (Classical.choose_spec (branch_form_goal 1 4 [2180, 2816, 5136])).mp certify2816_5136 ht
    · exact (Classical.choose_spec (branch_form_goal 1 4 [2180, 2816, 5248])).mp certify2816_5248 ht
    · exact (Classical.choose_spec (branch_form_goal 1 4 [2180, 2816, 5376])).mp certify2816_5376 ht
    · exact (Classical.choose_spec (branch_form_goal 1 4 [2180, 2816, 6160])).mp certify2816_6160 ht
    · exact (Classical.choose_spec (branch_form_goal 1 4 [2180, 2816, 7168])).mp certify2816_7168 ht

private def tree4176 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    branch [
    share 0x476328390654027897133a56849847532a859658a97570211146230 (packedPaletteRows 1 0xdc00),
    share 0x89472376345a186a13576092585a87520a467965194674231802130 (packedPaletteRows 3 0x4f00068401204),
    reject 7,
    share 0x5a43695835689178613470428549276a24576816a49980231702130 (packedPaletteRows 2 0x2b8015420),
    share 0x73a5a957988623462a8747315986a99062748519456861201401230 (packedPaletteRows 3 0x1f0016a007420),
    reject 7,
    share 0x8a7a6136490859613720794a62348a052a748989765795231402130 (packedPaletteRows 0 0x0),
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    branch [
    ],
    share 0x6aa68214947154769839a56182937a90543a8658762571302302410 (packedPaletteRows 0 0x0),
    reject 1],
    branch [
    share 0x35269534a8a726448573891a621785743086596a534861201091320 (packedPaletteRows 1 0x13a00),
    share 0xa8903527658049774813639a85568aa2560357a6432374211102480 (packedPaletteRows 1 0x13c00),
    shareMany (0x73805a29542a3866289085734a71597604a88764351a41241107620, (packedPaletteRows 3 0x1f000e808d202)) [] [exclude, exclude, exclude, exclude, exclude, exclude],
    share 0x6143a5678a834159a1347928365647529068a3726953a8201092140 (packedPaletteRows 1 0x9c00),
    share 0xa689962758712567a483341a72961a04368717a3486845201309520 (packedPaletteRows 0 0x0),
    share 0x7856491023261347a6a45289a789908573641346987a42501975120 (packedPaletteRows 2 0x238007402),
    share 0x73958756a291886a23243571a735608a37941829476934201104850 (packedPaletteRows 1 0x7402),
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    branch [
    ],
    share 0x475614868037563a899a0375679a059a47617952461851322201430 (packedPaletteRows 0 0x0),
    reject 1],
    reject 7,
    branch [
    share 0x37a7460952928545869a291a6321938a08375645367a54101371420 (packedPaletteRows 2 0x22840f408),
    share 0x35a5470463917a2821678392a49853906583744a865a72101895120 (packedPaletteRows 1 0xd480),
    reject 7,
    share 0x8637a905914237a1582463a95238679056837479458352101876120 (packedPaletteRows 2 0x1b8015420),
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    share 0x9345a783675144186554689aa247696a90273567a82872301023140 (packedPaletteRows 0 0x0),
    reject 1],
    branch [
    share 0x3795846482a095396a25614307a28197576483a76496410213a1520 (packedPaletteRows 2 0x1f800f480),
    share 0x9832524a95a53685697274096aa879067485718a345481321701320 (packedPaletteRows 1 0xd420),
    reject 7,
    share 0x91a75832604133792634a7084926a85874636314795a45021695120 (packedPaletteRows 1 0x3420),
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    share 0x9345667461928865795478a328a9340851674a3157257130220a190 (packedPaletteRows 0 0x0),
    reject 1],
    branch [
    share 0x57276346a0362a5a497898314216399085736498745341201591720 (packedPaletteRows 1 0x9420),
    share 0x596a8457247036547628938a615298a34576689731583012110a420 (packedPaletteRows 1 0x13420),
    shareMany (0x456787372638954a499182533a8230567849891a367952101401620, (packedPaletteRows 2 0x1b800b402)) [] [exclude, exclude, exclude, exclude],
    share 0x7682310aa269445a79941a529873905683741394678a43201781620 (packedPaletteRows 2 0x1b800b420),
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    share 0x13463a59685736a48754716926897980432a3719428472501021350 (packedPaletteRows 0 0x0),
    reject 1],
    reject 7,
    branch [
    share 0x765a382839813043a81295640742a95775648376a939a0121475120 (packedPaletteRows 0 0x0),
    share 0x6924378543429a625a6753412862a59850736465839381701091720 (packedPaletteRows 0 0x0),
    reject 7,
    share 0x86447a6a319566921724793873829a975083648347a392101084120 (packedPaletteRows 0 0x0),
    share 0x65236a7879415319a24a09354275689857046348937790121346120 (packedPaletteRows 0 0x0),
    share 0x8364197851276594824293a77a563445709a68694a5672301053120 (packedPaletteRows 0 0x0),
    share 0x5734849765418a7925436a281a293790a5267886a91872301103540 (packedPaletteRows 0 0x0)],
    branch [
    reject 1,
    share 0x7658247692819a55219a9035488674837465a541367943021a03120 (packedPaletteRows 0 0x0),
    reject 7,
    share 0x98a1248473109823a74093864957266584737169345a35021765120 (packedPaletteRows 0 0x0),
    share 0x58261725a19841362940356764a387643a85458736a83a021705120 (packedPaletteRows 0 0x0),
    share 0x13485926561473a9756529845736494086324981a37672701032150 (packedPaletteRows 0 0x0),
    share 0x5138993661278478654512a356a4230a59686a3574837270140a920 (packedPaletteRows 0 0x0)],
    branch [
    reject 1,
    reject 1,
    share 0x27556188428234997645a2789a56980375646a49351793101601320 (packedPaletteRows 0 0x0),
    share 0x5267865871432279a4932451926a9570836484a13974aa101095820 (packedPaletteRows 0 0x0),
    share 0x387a56406a9424682a92378531789768530475a6934850211137620 (packedPaletteRows 0 0x0),
    share 0x1366a379495785821a5a7329256a853067497489516672401043120 (packedPaletteRows 0 0x0),
    share 0x683975895782415a42465179456a602a97387346a18472301103250 (packedPaletteRows 0 0x0)],
    reject 7,
    branch [
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    share 0xa9659882a3557863763a928a1267957064837358a91341201071520 (packedPaletteRows 0 0x0),
    branch [
    ],
    share 0x683596592487456a4a1758517a9663807924a841739472301021350 (packedPaletteRows 0 0x0)],
    branch [
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    share 0x346a0567a347329658973a3541926975840a5a68792972011125630 (packedPaletteRows 0 0x0)],
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    branch [
    ],
    branch [
    ],
    reject 1]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify4176 : Classical.choose (branch_form_goal 1 5 [2180, 4176]) :=
  from_hybrid_multiple_tree 1 5 [2180, 4176] tree4176 (by decide +kernel)

private def tree4610 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    branch [
    share 0x8397a13144a7032a26893967858475a98267416485a641025501230 (packedPaletteRows 0 0x0),
    reject 7,
    share 0x597471a5a482332796683159044936875398a1a8567831022601240 (packedPaletteRows 0 0x0)],
    branch [
    share 0x563495783a304625397aa714868a9787a2540348593472611201560 (packedPaletteRows 0 0x0),
    share 0x6573a6a584a136174254032978496847089a628576a872311205130 (packedPaletteRows 0 0x0),
    share 0x5643568630a521978a748093165a790a9782562197a872341104230 (packedPaletteRows 0 0x0)],
    branch [
    share 0x45a3725345046986176758a47986a162987a3469281872031103250 (packedPaletteRows 0 0x0),
    share 0x56654371370487948649725184219a52839a67a9568672031102340 (packedPaletteRows 0 0x0)],
    reject 7,
    reject 7,
    branch [
    share 0x656347a741809974585693a2a81265439a618798427871032213450 (packedPaletteRows 0 0x0),
    reject 7,
    share 0x6a85754329a3a67865130479478196729a04839428a872011431260 (packedPaletteRows 0 0x0)],
    branch [
    share 0x4659a8053241713a7957649867285a768302a994681872031126350 (packedPaletteRows 0 0x0),
    reject 7],
    branch [
    ],
    reject 7,
    branch [
    ],
    branch [
    ]]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify4610 : Classical.choose (branch_form_goal 1 5 [2180, 4610]) :=
  from_hybrid_multiple_tree 1 5 [2180, 4610] tree4610 (by decide +kernel)

private def tree4612 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    reject 1,
    branch [
    share 0x658451a76730425648a2a39467973893a58253a6891372101201540 (packedPaletteRows 0 0x0),
    share 0x5a547878169243926a690532a44a584971864a61937861203305120 (packedPaletteRows 0 0x0),
    share 0x872371803726a2a64946908357a1680745a9864a591645312501230 (packedPaletteRows 0 0x0)],
    branch [
    share 0x56936143a708929576432768649a5284a1533a85149a71072203160 (packedPaletteRows 0 0x0),
    share 0x64503459372104a837537981136a8428a645589426a872071165230 (packedPaletteRows 0 0x0)],
    reject 7,
    reject 7,
    branch [
    share 0x5674235234a186948a7956035a89166a9184982647aa71302105230 (packedPaletteRows 0 0x0),
    reject 7,
    share 0x971a606384a452871a6478937a19358279048796425643251051230 (packedPaletteRows 0 0x0)],
    branch [
    share 0xa27198643978274a25184306173a4626587986457a9645301501230 (packedPaletteRows 0 0x0),
    reject 7],
    branch [
    ],
    reject 7,
    branch [
    ],
    branch [
    ]]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify4612 : Classical.choose (branch_form_goal 1 5 [2180, 4612]) :=
  from_hybrid_multiple_tree 1 5 [2180, 4612] tree4612 (by decide +kernel)

private def tree4616 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    reject 1,
    reject 1,
    branch [
    share 0x459357a2680631a9856419576a876724a3897982413872031104250 (packedPaletteRows 0 0x0),
    share 0x45a493aa367158537662948178294283095a389574a572061102360 (packedPaletteRows 0 0x0)],
    branch [
    share 0x65541974303587a68280364a7a8280a265744a76591672311201530 (packedPaletteRows 0 0x0),
    reject 9,
    share 0x658975453074887694103a62369a07359a828961327672411201540 (packedPaletteRows 0 0x0)],
    branch [
    share 0x64935659a5713649a83047917268a2584769182746a472031102530 (packedPaletteRows 0 0x0),
    share 0x457695462571284673908215a189589347a64379a86672031103420 (packedPaletteRows 0 0x0)],
    branch [
    share 0x6594804439a266a9383675825a97571604a8a485719871032215430 (packedPaletteRows 0 0x0),
    share 0x6967243580a436a253129847a87378a39504395147a842011751620 (packedPaletteRows 0 0x0),
    share 0x65468835a76134a9a4903218a179729806546829a47472031152630 (packedPaletteRows 0 0x0)],
    branch [
    share 0x5469a7553a8191328687406a934742a50798943a821372061124560 (packedPaletteRows 0 0x0),
    share 0x654287439861276a73a052199a54a58903475461978472031135620 (packedPaletteRows 0 0x0)],
    branch [
    ],
    branch [
    ],
    branch [
    ],
    branch [
    ]]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify4616 : Classical.choose (branch_form_goal 1 5 [2180, 4616]) :=
  from_hybrid_multiple_tree 1 5 [2180, 4616] tree4616 (by decide +kernel)

private def tree4624 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    reject 1,
    reject 1,
    reject 1,
    reject 9,
    branch [
    share 0x537846a45933496763527878639aa97462058a41529672011201430 (packedPaletteRows 0 0x0)],
    branch [
    share 0x64534750a96153275269184921a897803645689a457a72301184320 (packedPaletteRows 0 0x0),
    share 0x57643a248095369469a0378157a607a258494821675643211051230 (packedPaletteRows 0 0x0)],
    branch [
    share 0x45647069183967523725686387a55890a34245a3879372101294160 (packedPaletteRows 0 0x0)],
    branch [
    ],
    branch [
    ],
    branch [
    ]]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify4624 : Classical.choose (branch_form_goal 1 5 [2180, 4624]) :=
  from_hybrid_multiple_tree 1 5 [2180, 4624] tree4624 (by decide +kernel)

private def tree4736 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    branch [
    share 0x456499356706273a7816a9a6954843092857782a514572031124360 (packedPaletteRows 0 0x0),
    reject 7],
    branch [
    ],
    reject 7,
    branch [
    ],
    branch [
    ]]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify4736 : Classical.choose (branch_form_goal 1 5 [2180, 4736]) :=
  from_hybrid_multiple_tree 1 5 [2180, 4736] tree4736 (by decide +kernel)

private def tree4864 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    branch [
    ],
    reject 7,
    branch [
    ]]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify4864 : Classical.choose (branch_form_goal 1 5 [2180, 4864]) :=
  from_hybrid_multiple_tree 1 5 [2180, 4864] tree4864 (by decide +kernel)

private def tree6160 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    ]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify6160 : Classical.choose (branch_form_goal 1 5 [2180, 6160]) :=
  from_hybrid_multiple_tree 1 5 [2180, 6160] tree6160 (by decide +kernel)

private def tree6400 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    ]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify6400 : Classical.choose (branch_form_goal 1 5 [2180, 6400]) :=
  from_hybrid_multiple_tree 1 5 [2180, 6400] tree6400 (by decide +kernel)

private def tree6656 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    ]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify6656 : Classical.choose (branch_form_goal 1 5 [2180, 6656]) :=
  from_hybrid_multiple_tree 1 5 [2180, 6656] tree6656 (by decide +kernel)

private theorem checked : E19OutsideMaskedGroups0.H2 := by
  apply (Classical.choose_spec (cover_form_goal 1 5 [2180] [2816, 4176, 4610, 4612, 4616, 4624, 4736, 4864, 6160, 6400, 6656])).mpr
  intro m hm ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (Classical.choose_spec (branch_form_goal 1 5 [2180, 2816])).mp certify2816 ht
  · exact (Classical.choose_spec (branch_form_goal 1 5 [2180, 4176])).mp certify4176 ht
  · exact (Classical.choose_spec (branch_form_goal 1 5 [2180, 4610])).mp certify4610 ht
  · exact (Classical.choose_spec (branch_form_goal 1 5 [2180, 4612])).mp certify4612 ht
  · exact (Classical.choose_spec (branch_form_goal 1 5 [2180, 4616])).mp certify4616 ht
  · exact (Classical.choose_spec (branch_form_goal 1 5 [2180, 4624])).mp certify4624 ht
  · exact (Classical.choose_spec (branch_form_goal 1 5 [2180, 4736])).mp certify4736 ht
  · exact (Classical.choose_spec (branch_form_goal 1 5 [2180, 4864])).mp certify4864 ht
  · exact (Classical.choose_spec (branch_form_goal 1 5 [2180, 6160])).mp certify6160 ht
  · exact (Classical.choose_spec (branch_form_goal 1 5 [2180, 6400])).mp certify6400 ht
  · exact (Classical.choose_spec (branch_form_goal 1 5 [2180, 6656])).mp certify6656 ht

end E19OutsideMaskedGroups2

namespace E19OutsideMaskedGroups3

/- Verify a bounded group of outside-star outside-star colorings. -/

open E19OutsideBoundedCoverage E19OutsideBoundedTree
open E19OutsideHybridTree (from_hybrid_multiple_tree)

private def packedPaletteRows : Nat → Nat → List (Nat × Nat)
  | 0, _ => []
  | n+1, bits => (bits &&& 8191, (bits >>> 13) &&& 15) :: packedPaletteRows n (bits >>> 17)

private def tree2320 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    branch [
    shareMany (0x54a891a3870345a5986290461235970568476742195791132602830, (packedPaletteRows 5 0x9c00290844808e1415030)) [(0x54a0238769914838175675309579a20657488946152a91312206430, (packedPaletteRows 4 0x4e0025200a240f082)), (0x74a0324617985423685869307729a608674559178a2a61312501430, (packedPaletteRows 4 0x4e002500a6180d082))] [color 0x56478539240798289653a067987621605a9a54733614123014520, exclude, color 0x53808a24917466273595430848975057846196877921312601230, color 0x6a5423787914a39186263a6295705684794a51685a01312802430, exclude, color 0x534807280a9537539aa90127a9805674821a85679a61132612530, exclude, exclude, color 0x74a034a6862019726335a04897548058746865978621312175230, exclude, color 0x68a942354397136a27a04827a860587464987651a401132612530, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 16,
    shareMany (0x51424a9624760a8376998531953782765841a853746360123015420, (packedPaletteRows 6 0x68045220a90144481a1113048)) [(0x514239a78465809635a765a8825467a87941a396241460123012350, (packedPaletteRows 5 0x342079401c501e140f082)), (0xa65203537458469437a170a67a928396a0511286593834192012570, (packedPaletteRows 4 0x6e00350226140f048))] [color 0x68a5374216065451a9384769638a44a287127985a410213903260, exclude, exclude, exclude, exclude, color 0x5146478579092438a96318326a785a46176354a83620123015420, reject 16, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x78a021935a4307637994605aa97562058674574a192691132248130, (packedPaletteRows 7 0x47002290114108a0445008e1115048)) [(0x9760294315635483a94a9602a576820678545481a97851132207130, (packedPaletteRows 7 0x3f001e901520828811c222a090d042)), (0xa475714836098a83676504293a825707568426a9147981132205130, (packedPaletteRows 4 0x4e002c80a21047048))] [exclude, exclude, color 0x857493236027147a996a56a185905687421957a87a01312846230, exclude, exclude, color 0x83407925921467a38a509961a380657845248196a941312805230, color 0x3821a4852a2739160597451768330568a49a76837802417635210, exclude, color 0x53469a9530654786a812079a473870a6972586944621132012530, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 16,
    shareMany (0x645582196a06821794074256796a343a04789539758a91231803120, (packedPaletteRows 6 0x13800b30059101c8122210f088)) [(0x524a6a34980879814203465736591471026a98567a8861213703240, (packedPaletteRows 4 0x991054842a410d120)), (0x82493974a808678149034576a7351461025a985a628591213603240, (packedPaletteRows 4 0x2a104c822a210f0a0))] [exclude, color 0xa2937167505846189a87268793483906a425a4699601231423170, exclude, color 0x7385146490759518a2a0867a98574738296276348a01231623150, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x425376a5a713463498845092a79416968a72981567a160213025340, (packedPaletteRows 6 0xa805121039013c48161113082)) [(0x78a0245a769635298496850365731a0371a91349287394218107260, (packedPaletteRows 5 0x11408a9405428261215082)), (0x524639a475378a13697540928a94166187a29875a16160213025340, (packedPaletteRows 5 0x5402694044820e20490a0))] [exclude, exclude, exclude, exclude, exclude, color 0x87a6499630a8235710145788a499054624573a29a913127206310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 16,
    reject 16,
    shareMany (0x56434859a9018851a77304a227936501674958a4928a81762206130, (packedPaletteRows 3 0x1c88122405108)) [(0xa588491793064734a82a038664325a0167594865829961752201730, (packedPaletteRows 2 0x168407140)), (0x43a8a6179502a7854364089a25a9630147695896582961732201730, (packedPaletteRows 2 0x226015104))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa7489a3560648214535097a89a824307961538714526911622074a0, (packedPaletteRows 5 0xfc00590844810a2413102)) [(0x36a0894575726935a4243801867aa09147634186397741152208950, (packedPaletteRows 4 0x6e0035082a4091104)), (0x7045478573926214636a380789a7a301459686a94529a1152208470, (packedPaletteRows 2 0x1a4207140))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x594363785259672a8474a1a624981a8045678165a73460123013520, (packedPaletteRows 7 0x4f002684134049a011c821a2415108)) [(0x5643258a583a719a687694a27934719405a89827451460132012530, (packedPaletteRows 5 0xd4406a0435011a8047220))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x457024a87a953a276134097381968096735492536473a1182608210, (packedPaletteRows 4 0x5e002d020a2813102)) [(0x4760a835620479579348a6548239819634073a71462631152208150, (packedPaletteRows 5 0xfc007a0854c02a2115104))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x584365968a8931754279567154a6276a1809a943178160213024350, (packedPaletteRows 4 0x8e0045022a404d102)) [(0x48512469867927a1739a86a145796759a3083a28654560312034210, (packedPaletteRows 3 0x4700228415208)), (0x415828a9567927513764a8a4168563498a077a24695560312034210, (packedPaletteRows 2 0x264411202))] [exclude, reject 16, reject 16, reject 16, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 16,
    reject 16,
    reject 16,
    reject 16,
    reject 16,
    share 0x32506a89563705784aa496529a451871689302893a7461214021350 (packedPaletteRows 0 0x0),
    share 0x8742a9936410819452508763a673198736946238a54360215547210 (packedPaletteRows 2 0x1f800f402),
    reject 16,
    reject 16,
    share 0x9a7319865045158468307942a67979806a25236798a581243023140 (packedPaletteRows 4 0xae0055402a9015440),
    share 0x57436591508a862483a6956a39572078a941928a147460213173250 (packedPaletteRows 2 0x1f800f420),
    reject 16,
    share 0x760a84651375a8972424890a5263814097816a56743981213306720 (packedPaletteRows 0 0x0),
    share 0x457839a206401578293658a4184659658a97293a657960213173240 (packedPaletteRows 0 0x0),
    reject 16,
    reject 16,
    share 0x39752847a68094632360179a23840619358785376a9a81542012540 (packedPaletteRows 0 0x0),
    share 0x45786413576589a4326a9727839aa409815669a2758960312102430 (packedPaletteRows 0 0x0),
    share 0x4531a592738a348291870669a7145806a9428479a65760123245310 (packedPaletteRows 0 0x0),
    reject 16,
    share 0x37695718530a36826459a79a2186097a24854285a91251423041360 (packedPaletteRows 0 0x0)],
    reject 1,
    branch [
    shareMany (0x3a79454a6808a07324316956748189469381a0657a9061225215340, (packedPaletteRows 4 0x7e004e8023080f240)) [(0x9683782a01572a934a98725670474598420658319a55a2113061370, (packedPaletteRows 4 0x6e0035080e44090c0)), (0x503376254a9987a45a98314073682a36567048649818a2112102530, (packedPaletteRows 3 0x3e8027080f440))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x487695643910a2385589a304742379057648a172846982112a01530, (packedPaletteRows 5 0xfc006d0034a01e404b102)) [(0x6155496784103a8252a59790686a7193078a7324a98273412034510, (packedPaletteRows 3 0x5510164055082)), (0x87a299845634790324a78067525148375a983586914a41621106320, (packedPaletteRows 2 0x1e8041240))] [color 0x64384762079516382a91834095467510987a78391725312054260, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x964557233a978478363a50a91860675485826a198601221192730, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x6742305993151640184a78254769785aa839506a289573412062310, (packedPaletteRows 4 0x7a805448261415090)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x789269505481634aa371924167a8390567484a92687640132172530, (packedPaletteRows 5 0x11c003a10544816140b082)) [(0x57a6935496139084a389743a687a3505674841a2867842112201930, (packedPaletteRows 4 0x7e0036801ea013082)), (0x6a42315832556a9778634719a94a823708968197a35470521061320, (packedPaletteRows 3 0x57000a4413202))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x653a506283742689397a59480a2719a3195067a4756271412041530, (packedPaletteRows 4 0xad004484222807120)) [(0x62443a82a805694785a7997503417348910a363692a371512051240, (packedPaletteRows 3 0x15081e820f120)), (0x6532592779048a56794a8846035a135718093763829371412041250, (packedPaletteRows 3 0x54900a4415120))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x756486397184930a2a78540298a295057648916a875093112241730, (packedPaletteRows 6 0x17800b500aa1024809a2415102)) [(0x1462a3788987350292347a695971a6149a87751a648640523051320, (packedPaletteRows 3 0x5680230807102)), (0x68345529a6149a0891785632a41a97786549a523768270312043510, (packedPaletteRows 3 0x47001e4409202))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x6842556956937840a370378699a271140a65721845aa71312032490, (packedPaletteRows 4 0x4e004e100a4209140)) [(0x64354982a30561499a6a7802517a6856074982934a6271312053410, (packedPaletteRows 3 0x3d0416404f102))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x624538623851a93a679954a6881a63973850a794123170412054260, (packedPaletteRows 5 0x54207a012c809e2411102)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0x58a3104016793a54a57199408129863265804779586482132276530 (packedPaletteRows 4 0x7c2045081a5007220),
    shareMany (0x537044a8a2a8296483760591297563568047968257a491231105830, (packedPaletteRows 3 0x3f002b0807480)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0x543241882669a3a579416908375a92a345879813a45370621051420 (packedPaletteRows 1 0x5220),
    share 0x576a8940834937063a5279104285619a08754646a85681231251730 (packedPaletteRows 3 0x3f00130815420),
    share 0x328681394705a96243278504a9a467740368765a389641521051320 (packedPaletteRows 1 0x15440),
    share 0x40397686125896a45278273098a391a397643754a26961215403510 (packedPaletteRows 0 0x0),
    share 0x693432980a56717536948273a48a397608452a78649a70112142630 (packedPaletteRows 2 0x27800b420),
    share 0x684552a3130679a5986297a546235aa468303789146970712142850 (packedPaletteRows 1 0x9c00),
    share 0x12954867075892732a49a60457489a1a06984896a37643523051320 (packedPaletteRows 1 0x15410),
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    share 0x048538252756a46947193a802694a77098567a35614462113103520 (packedPaletteRows 0 0x0),
    share 0x34769496057a416285a803529a527880a9469543867562113103420 (packedPaletteRows 0 0x0),
    reject 1],
    reject 16,
    branch [
    shareMany (0x542379128646950a7a143762852386978974655a874641031052130, (packedPaletteRows 5 0x154204a044c482a21110a0)) [(0x7264387103259634315a7a980498746a4a0862586a7641521052130, (packedPaletteRows 3 0x4448262113088))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 16,
    shareMany (0x549168173a3a8209759247486a963475259768a8645642031051230, (packedPaletteRows 4 0xac200c82222415108)) [(0x62593a328604687974a93970a68146a5715389a5823371412041260, (packedPaletteRows 4 0x5e004e800a8401140))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x5831771693362508972a448796648aa9348545a9671642021051320, (packedPaletteRows 5 0x11c008a015480aa2409102)) [(0x2573594a968632074896a67842247aa189767183459641013051320, (packedPaletteRows 4 0x8c202d082a6007220))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x6955974278871a03345635972a1896879463a2634583a1012062410, (packedPaletteRows 6 0x2308095009a012c821e210f102)) [(0xa9579421655836904351a84727863aa48761682a419811032072530, (packedPaletteRows 5 0xfa003a204d021e4049108))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x51493a06a1638537a26873297243596087516927845870412541630, (packedPaletteRows 8 0x9d001502068053300290114482a2115102)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 16,
    reject 16,
    reject 16,
    reject 16,
    share 0xa7598342a8469207926731358a58769a65918345637681024015420 (packedPaletteRows 2 0x1f8007500),
    reject 16,
    share 0x4865a26573679840354596172a78934a956191478a27a1032012430 (packedPaletteRows 1 0x11c00),
    share 0x4235804589679365734a204994a7129651a81632758a70712168540 (packedPaletteRows 2 0xf8005420),
    share 0x217a728949820a534a6617589a5143479628859427a643031051230 (packedPaletteRows 2 0x2a8103402),
    reject 16,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    share 0x8524425a476a096a97898674731954736518916832a561032013240 (packedPaletteRows 0 0x0),
    share 0x9534842724160a68a5963597732a857468198a59671561023013420 (packedPaletteRows 0 0x0),
    reject 1],
    branch [
    shareMany (0x5a38402a16965397726a7460a369134815709a87435372412051260, (packedPaletteRows 6 0x2b8011a009a0444c0225011210)) [(0x634130a2915584372a4885706379853a7689416974a472512061230, (packedPaletteRows 2 0x2aa013090))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x6345392401957a069187782a9568a3a738658567423271412053410, (packedPaletteRows 3 0x4c40821211082)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x5a49386a196615783847724a7213a954039828793a5470612052610, (packedPaletteRows 5 0x15c003d001c420a2047082)) [(0x61334a718a65689229874a3679564a8207934573918270521053160, (packedPaletteRows 4 0x9a042440a21113082))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x6744303886a56290974332547a8512a31a6804a9748271512051630, (packedPaletteRows 3 0x56101e8113140)) [(0x7385364268091452718a90a375456398a07681279a6861214903250, (packedPaletteRows 3 0x2e802a4215108))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x6832592354041a5791a87a8064497867495a5768a39471312062310, (packedPaletteRows 6 0x238015410a92014840a4041140)) [(0x68514a923a034579a687927085683a7306a17194826275412061450, (packedPaletteRows 3 0x47000f0815102))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x50984a1243318a95654a26092395675076846a189454a7132702130, (packedPaletteRows 6 0x278011a0089044c502a210d102)) [(0x89a092463776249883a90a3737856165708445281a9a75112105230, (packedPaletteRows 4 0x6c204d021a6007108))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x98a53a782a2043176575096434198a3947856925783471216609210, (packedPaletteRows 4 0x8e002e80024215102)) [(0x574a328419632995a33a784685634768059a9216a85670412051230, (packedPaletteRows 4 0xad003d401e8043202))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0x613855606aa42703927554398a78431671890aa9857972412041260 (packedPaletteRows 4 0x3e0046802b0807210),
    shareMany (0x502649084a7a382987434a90167356658074952a648a61231175230, (packedPaletteRows 2 0x1f0807440)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0x623947618556235a2759708384159aa83967713864a370412041250 (packedPaletteRows 3 0x4e800a8053202),
    share 0x574605469583219019284837659a8715678a0436479172312034250 (packedPaletteRows 2 0x230815408),
    share 0x5236872a5704839119546a5073643a943685348a952471712062910 (packedPaletteRows 0 0x0),
    share 0x59367a5a421453097896876586415a0748924296371670321182350 (packedPaletteRows 3 0x4f00268105402),
    share 0x51343677566493985a90382628941aa185766752984870412201530 (packedPaletteRows 1 0x3402),
    share 0x5636924714935845a3257a083a2857083a61a897463870712162950 (packedPaletteRows 2 0x13080d408),
    share 0x783a2a9439426157a36a350997836a0685742695874560112178230 (packedPaletteRows 3 0x4700128811410),
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    share 0x743583252704a9687409a6826594a1a096589865134462113105320 (packedPaletteRows 0 0x0),
    share 0x3487a92405834aa598a6907441857952018a2973561561723012340 (packedPaletteRows 0 0x0),
    reject 1],
    reject 16,
    branch [
    shareMany (0x514a398267654387296403597876a969170548a8416473212051230, (packedPaletteRows 5 0x15a008a8054882a4215204)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x89a493817a7534851796369826574a7280645942697640121052130, (packedPaletteRows 4 0xae001c480e2115104)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x69579a31838420a15637806482a467064897a3a69454a2121073120, (packedPaletteRows 6 0x17800fa009a084d0216210b104)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0x5267831842786a041a633546989a34757945a6958a7640121052130 (packedPaletteRows 2 0xa810f220),
    share 0x45208838923467a37a46607581a945735a09266453a962191102380 (packedPaletteRows 3 0x2f00168415220),
    share 0x59463540756a8743727813044298a186235a971a986371221069540 (packedPaletteRows 3 0x4f0026900d208),
    share 0x6a34523487506437496a36297825a9187891a698a65970112102430 (packedPaletteRows 2 0x2b8011480),
    share 0x4056618594a2356371a278034964898493065a359a6932121a08120 (packedPaletteRows 0 0x0),
    share 0x57363974824035694563578a6281972648a795a9456870121102430 (packedPaletteRows 0 0x0),
    share 0x453571382a692408a73784a99475380698725aa4956276121065130 (packedPaletteRows 0 0x0),
    share 0x5386018637a40741a38a39564573869247850a956a7642121052130 (packedPaletteRows 1 0x15410),
    share 0x5371901a65403489678276a5763a499a64710545789642132052130 (packedPaletteRows 2 0xe8415404),
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    share 0x086497256a0343172685639446a518571a28039478a942119305260 (packedPaletteRows 0 0x0),
    reject 1],
    branch [
    shareMany (0x49a19624386405a3728606753a58634703754a1a928a87812501260, (packedPaletteRows 6 0xaa0134209a084d020a4403208)) [(0x89a163803442a617492660587351847962a89353784a32015795210, (packedPaletteRows 4 0x9e002508064409108))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x68493237a457893752a9365048968a1a56975214867471012061230, (packedPaletteRows 4 0x8e004e80264055120)) [(0x52483792796a7489543a4650383a69168795681a357371012051240, (packedPaletteRows 4 0x8d0015080a8055102))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x56324897a1645099785323a448a273563a89719a586370112062540, (packedPaletteRows 6 0x1a840d408a9041480922115102)) [(0x51324695616a829956738a32473a854738513298a74877012041960, (packedPaletteRows 3 0xd008a410d108))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x56423a28346194a76575a0893a1957957a364873926871012063210, (packedPaletteRows 2 0x262115102)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0x504895696a83475387417204656a2379738695958a3a72112102840 (packedPaletteRows 1 0x9c00),
    share 0x74a58973599034868a3201475972463087659215678851221601340 (packedPaletteRows 3 0x270012840b220),
    share 0x5649335a17698a386582a0571547927183963a29876472012061350 (packedPaletteRows 2 0x27400f280),
    share 0x349a5698261823a6a74371394825487978a96137465961025015a20 (packedPaletteRows 2 0x138015420),
    share 0x58a9264976148326138a39a054354652a98742798a1a81073017260 (packedPaletteRows 1 0xf480),
    share 0x46365a1397503488543a849771962a7589a4a489571970221201530 (packedPaletteRows 4 0x6a40350806810d402),
    share 0x6a34376413561288a98950a395a4734795615298674172012054230 (packedPaletteRows 4 0xae003d402a9015402),
    share 0x543490a7693483856425730aa68317a687958297a56670112152430 (packedPaletteRows 1 0x9402),
    share 0x653444065a9277926887530492781468a59338a7962270112153640 (packedPaletteRows 2 0x16810b402),
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    share 0x243948a653974573a94150a868257167819a95a6287761023012340 (packedPaletteRows 0 0x0),
    reject 1],
    reject 16,
    reject 16,
    branch [
    share 0x638294876a394259276a76580381a596a1759353a84570112031260 (packedPaletteRows 2 0x2b0809240),
    shareMany (0x40861a77a53689431958752304946a84031a972587a972162302160, (packedPaletteRows 2 0x17080d220)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0x6958186344a109543820a6755a247306518a4929568a97132702130 (packedPaletteRows 4 0x8d002610268211208),
    share 0x52394538a67257a6836470898619744187953a9523a370112041260 (packedPaletteRows 2 0x274005420),
    share 0x6a352465714039a97a58582964869a179381742875a470312102360 (packedPaletteRows 2 0x2b800f420),
    share 0x452789aa30a8921316746309427563702368a968475961215405810 (packedPaletteRows 1 0x15840),
    share 0x53a89476402938a7253870644162958510469789675642113051320 (packedPaletteRows 1 0x15c00),
    share 0x409a764355713a6537687a043765498409263aa8145951221208170 (packedPaletteRows 0 0x0),
    share 0x6534249965783367a8903a42a183427a1564898a697470112201630 (packedPaletteRows 3 0x2d0816820b408),
    share 0x8051235678a14a13482a86054629735708964a96a57967132402130 (packedPaletteRows 0 0x0),
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    share 0x34a5476895304791369147a88a29560278956168a75561223012340 (packedPaletteRows 0 0x0),
    share 0x34764981526076718585a09291736a08594a62a9583562413023410 (packedPaletteRows 0 0x0),
    reject 1],
    branch [
    share 0x3086769305a927642a3571390851488a50364978a45951221481620 (packedPaletteRows 4 0x6d0056102a8095220),
    share 0x839276a435679804253795683a847a1846757a19624640112051230 (packedPaletteRows 3 0x1f00170815402),
    shareMany (0x654233679052173a7898a06465a88940a5737189a43371421059120, (packedPaletteRows 3 0x2d04168055210)) [(0x439a77689061453a148037a565475408936a7583624632112208910, (packedPaletteRows 3 0x4f002b4015202))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0x6544375875a24968a532698439677918630a81a2697270112031540 (packedPaletteRows 3 0x2d01168055202),
    share 0x45627244a081967376a1807329a8936803a2419865a9a1219304670 (packedPaletteRows 5 0xbc005a802d0816820b404),
    share 0x59468623a130574784a53a7869283959a1474795182a70612102560 (packedPaletteRows 1 0x13c00),
    share 0x54369571424036a79586a583792538149a761683972670812201450 (packedPaletteRows 2 0x128409402),
    share 0x6a4592768835201387374096195608a6795329645a8571412034210 (packedPaletteRows 4 0xae0046102aa00f410),
    share 0x6535304a74691426a9948627792a19387506782635a270812158340 (packedPaletteRows 1 0xb410),
    share 0x643559824038a97625a67093a94778135a46514a762370112261590 (packedPaletteRows 2 0x128411404),
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    share 0x34756536418a98a147976a029a85a29045874827563562113023410 (packedPaletteRows 0 0x0),
    share 0x34a93168507496a914058a6785714706289a96487a3561223203410 (packedPaletteRows 0 0x0),
    reject 1],
    branch [
    reject 16,
    shareMany (0x5279168a3863209386744a5941796a547a68a952841641032051230, (packedPaletteRows 5 0xfc009d0046100a840f208)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 16,
    shareMany (0xa8573766a61450934719765a2318921835a629843a5381024052470, (packedPaletteRows 4 0x7d00361012880f208)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0x613845783592a24a877946921a564a690357765148a573021061320 (packedPaletteRows 5 0x11a00aa025488224111204),
    share 0xa78493aa781297429385165445269a5684079145637391023016820 (packedPaletteRows 3 0x3f001e810d404),
    share 0x385614a972763049247318a5a79625398a647a13694645021051320 (packedPaletteRows 5 0x11c004a804508228111402),
    share 0x56738a73879250a284355941457341a987363962417a41062016250 (packedPaletteRows 2 0x270813402),
    share 0x82956085751409334682a7473286764a8591a195476941032a12530 (packedPaletteRows 1 0x5402),
    share 0x523419589674a95284081a36a7254a368759847a593670721103420 (packedPaletteRows 1 0x15404),
    share 0x3287a484932069543765788197255738a6947964381641021051320 (packedPaletteRows 1 0x5420),
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    share 0x958478273476aa39456a512a658341509687621a487561032012430 (packedPaletteRows 0 0x0),
    share 0x1634a795937827a364246998526a891705a4a589147642013051320 (packedPaletteRows 0 0x0),
    reject 1],
    branch [
    reject 16,
    reject 16,
    reject 16,
    share 0x9a3387665a40851350976868754309a85432714932a841221207160 (packedPaletteRows 2 0x2a8109202),
    share 0x62358a39404529386246a07991857aa790648347a83371512061250 (packedPaletteRows 1 0xf404),
    share 0x5a369546514930a4832073563826177a814942a7968670712182a50 (packedPaletteRows 2 0x2b8011408),
    share 0x5346a94678319748350285a776a545a806939a52863672112032410 (packedPaletteRows 1 0x11840),
    share 0x69a95643578130a48927462813698067539435a2968a30112782510 (packedPaletteRows 1 0xf840),
    share 0x52348760865a4a94642398367218183975044953a17970712152a60 (packedPaletteRows 1 0x5402),
    share 0x623576a1496a8491703958854973387406a29a28471470521132650 (packedPaletteRows 1 0x15402),
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    share 0x653448547a27079301869a72a68589106574a369584561223014320 (packedPaletteRows 0 0x0),
    share 0x759358aa490264966079853a847502671849864a273462113103250 (packedPaletteRows 0 0x0),
    reject 1],
    branch [
    reject 16,
    reject 16,
    reject 16,
    reject 16,
    share 0x427a508898923943726a7341a156477549180334765391026615820 (packedPaletteRows 1 0x5408),
    share 0x4636542a550389743632a798a87934576a412986475870112102630 (packedPaletteRows 1 0xf420),
    share 0x6834495a65132768a13275a9584794a065835726894271012034610 (packedPaletteRows 1 0x11c00),
    share 0x64355277646a9891455a739836153a401697719a436172012032450 (packedPaletteRows 1 0x15404),
    share 0x51346957662a48a43a85979578a384307961a612984472012031250 (packedPaletteRows 0 0x0),
    share 0x4a36984569a6734a2487053528949056813a82a5639570112132640 (packedPaletteRows 3 0x57001e8415410),
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    share 0x243546858398a267596471917a52475069a863a7918761023014320 (packedPaletteRows 0 0x0),
    reject 1],
    reject 16,
    reject 16,
    reject 16,
    reject 16,
    reject 16,
    branch [
    share 0xa38982219896a7445638725309593a72745a8176534370116401620 (packedPaletteRows 0 0x0),
    share 0x5640394a69357417816962870aa238875a6439478a5371212052410 (packedPaletteRows 1 0x13840),
    share 0x852a276892a98419a413a5627468a53156084965437590137307120 (packedPaletteRows 0 0x0),
    share 0x654489975731a0281a836057562a49a4756398a7384372121064120 (packedPaletteRows 0 0x0),
    share 0x4353498546712613899786352867a57605a2499678a570121204130 (packedPaletteRows 0 0x0),
    share 0x4567298834059987a5534a761a584669a31407647a8a70212162950 (packedPaletteRows 1 0x7840),
    share 0x6548576134a7086549a904814a712573269a58258673709211a2640 (packedPaletteRows 0 0x0),
    share 0x06872a87994633478261240543615a58047a39a36879a2191501820 (packedPaletteRows 0 0x0),
    share 0xa57876508426938612817435459a8169425703a437694219130a280 (packedPaletteRows 0 0x0)],
    branch [
    reject 1,
    reject 18,
    share 0x5646588977306424793553a62319684792859831457371021201460 (packedPaletteRows 0 0x0),
    share 0x45658714883042939569a7587a56316a713897236a4372012106250 (packedPaletteRows 1 0x11840),
    share 0x35659046947637853a83a024a132787a56942a84596970112281530 (packedPaletteRows 0 0x0),
    share 0x8673095492a867826a576803654a97473591a912354951012341260 (packedPaletteRows 1 0x9840),
    share 0x465785673048a6a34958a36797132545289a238a791371021201460 (packedPaletteRows 0 0x0),
    share 0x345693751648a47618807495a89467a72965918a253561023203140 (packedPaletteRows 0 0x0),
    share 0x55934066481a924715954706a384276729858a96153761023283140 (packedPaletteRows 0 0x0)],
    reject 16,
    reject 16,
    branch [
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    share 0x346653a79589238556a417924a8649073a8578543a9870221104320 (packedPaletteRows 0 0x0),
    share 0x82a298576a019347362a8597638448953602613a254530171462170 (packedPaletteRows 0 0x0),
    reject 16,
    share 0x0a979a456104745867895a5346283852670a8671392a72131203140 (packedPaletteRows 0 0x0),
    share 0x57538790316249866823a44a762853847a0936a1597972191405120 (packedPaletteRows 0 0x0)],
    branch [
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    share 0x35628454738a479369a02856874a703a96414315a67971012261380 (packedPaletteRows 0 0x0),
    reject 16,
    share 0x4829956547368a41792a1526817a475689033a75498561032302410 (packedPaletteRows 0 0x0)],
    branch [
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    share 0x5465963578a974687a062386927448a70591218a594370112241560 (packedPaletteRows 0 0x0),
    share 0x34540719467a56189835a46a8342561a87092798a56861023293140 (packedPaletteRows 0 0x0),
    share 0x5543a9472a54976830628a1382967849015aa598417862013173420 (packedPaletteRows 0 0x0)],
    reject 16,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    branch [
    ],
    branch [
    ],
    reject 1]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2320 : Classical.choose (branch_form_goal 1 5 [2180, 2320]) :=
  from_hybrid_multiple_tree 1 5 [2180, 2320] tree2320 (by decide +kernel)

private def tree4114 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    reject 7,
    branch [
    share 0x36284953a81973255a764742096856141983579543aa82016071320 (packedPaletteRows 3 0x26801e4413120),
    share 0x5a6329840879281a916406597381a74634278579a537a2011534260 (packedPaletteRows 5 0xdc003d0025400e4113108),
    share 0x417a824939768312261a492530483287568374a4759935061065120 (packedPaletteRows 3 0x3f0023400f280),
    share 0x47397925a936a1748275483029264a585684731a4895a1061063120 (packedPaletteRows 4 0x3e003d020e5013208),
    share 0x928a8634a694721869854305a267a279579a8646735573011103420 (packedPaletteRows 2 0xb8005420),
    share 0x3956847362586217a5920a984753824989a63747635794011103620 (packedPaletteRows 1 0x5480),
    share 0x43586a14498a255a19829306748267a3675384758919720a1036120 (packedPaletteRows 3 0x1f001b2003500),
    share 0x503845a95a601772384679328a8a496287650346735372411109520 (packedPaletteRows 1 0x13480),
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    share 0x8453a2a166714943968564708a92784a5891369a375671022052140 (packedPaletteRows 0 0x0),
    share 0x436485a736a49886a25509163795871217348696a47371022201450 (packedPaletteRows 0 0x0),
    reject 1],
    branch [
    share 0x49a1882653492308564612a05749360879634a7a154632731071820 (packedPaletteRows 2 0x2b800b300),
    share 0x602989657463971223a854823906a32870895654736854511104720 (packedPaletteRows 2 0xe8415220),
    share 0xa650642349273815a783749a0289a770a8965445736395211104620 (packedPaletteRows 1 0xd480),
    share 0xa0966382925538175a9782534a066a947a938547536384211104720 (packedPaletteRows 1 0x11500),
    share 0x5897421a3258307449635489a2736890856374a9371741261605120 (packedPaletteRows 1 0x1404),
    share 0x4382a71645609a7542832a4789713690857364a38946a5211901520 (packedPaletteRows 2 0x238001404),
    share 0x4592317246358087945a472396a1789065738463a94370211861520 (packedPaletteRows 1 0xbc00),
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    share 0x93841a082579065274964593a8617a75382a09a6378372411051240 (packedPaletteRows 0 0x0),
    share 0x0354638a559017458a6647928324799862470a79846672311102530 (packedPaletteRows 0 0x0),
    reject 1],
    branch [
    share 0x3a7582895794031646a739204875945a42583736a48756211102690 (packedPaletteRows 3 0x5700234001440),
    share 0x865747207a0a3196a23643a02895489068547319384431251857120 (packedPaletteRows 2 0x2b0807440),
    share 0xa8478391645a2737a259205a3619489057648356a34560211381720 (packedPaletteRows 3 0x27001f4011420),
    share 0x572107a3196a3520397866825a745614698a0748679a84213041320 (packedPaletteRows 1 0x13420),
    share 0x7563081234349a7023aa40972576a890765483a9481491261856120 (packedPaletteRows 2 0x178011900),
    share 0x35a8692597247547a837643892831a706435a939a48840211106520 (packedPaletteRows 2 0x17800d900),
    share 0x9a6a71578503a65248349028763194049527a872349726211801560 (packedPaletteRows 3 0x46102a8409404),
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    share 0x5804671975478a463a89a63402915670a2398438429852311201760 (packedPaletteRows 0 0x0),
    share 0x59061a4763748543856465980aa1627094a23883729852311201760 (packedPaletteRows 0 0x0),
    share 0x0764826853941a416576a0917329787453098657a46851322302410 (packedPaletteRows 0 0x0),
    reject 1],
    branch [
    share 0x695327287608496564143098a57854310a3976a7342495211107280 (packedPaletteRows 3 0x1e80230811408),
    share 0x396575134909328554642890a7a187876043528a236624211071390 (packedPaletteRows 2 0x1f400f404),
    share 0x3655282690974849a6a8543743a176703428958795a840211135260 (packedPaletteRows 1 0x15208),
    share 0x24a306712487324a98285a9604716385689a7489a76645311051230 (packedPaletteRows 1 0x15c00),
    share 0x568a361235a374904659534867a845429083a698a62947211071250 (packedPaletteRows 1 0x11c00),
    share 0x8a6273213541a784994308273586a9907583647a893670251945120 (packedPaletteRows 2 0x2b8015404),
    share 0x35a92197672458459538a607481759702438967364a840211631250 (packedPaletteRows 2 0x2b800d840),
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    share 0x085467522a9316619a483705419a8573048296a689786231170a250 (packedPaletteRows 0 0x0),
    share 0x086a177956a30294a742608542198773084695683a9892311541320 (packedPaletteRows 0 0x0),
    share 0x630a2974574630a7581549a648265975a8190393768891322012740 (packedPaletteRows 0 0x0),
    reject 1],
    branch [
    share 0x612484a539741398716392680437a256568374638498a0251075120 (packedPaletteRows 3 0x3d021e4415208),
    share 0x8a4126502678316149a96a342878399058637437a944a2051975120 (packedPaletteRows 1 0x15404),
    share 0x43976a894382035a83a2094667412a90576483684a7a72511169520 (packedPaletteRows 1 0x1404),
    share 0x28577319a86342a7243863075939164a2a964746827645011051230 (packedPaletteRows 2 0x228411408),
    share 0x5724a7813596354a6298493a271967957083649a6748a2011041520 (packedPaletteRows 0 0x0),
    share 0x7689851a036352a684207a95591427957084637836a3a2411491820 (packedPaletteRows 1 0xd408),
    share 0x358271795203694289430265231a6790568374a7439048411651820 (packedPaletteRows 1 0xb408),
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    share 0x94237669625a8543753a41897a184351804679872a9471062051230 (packedPaletteRows 0 0x0),
    share 0x744581a46209568a230a68548193670567439a9725a672311301280 (packedPaletteRows 0 0x0),
    reject 1],
    branch [
    share 0x82796577950513429321628094a542a8086475a4839541361607320 (packedPaletteRows 0 0x0),
    share 0x328697a5a497134265754269034972855864733916a641081038120 (packedPaletteRows 3 0x17001f0815480),
    share 0x4969873654a018835a238a29477289a6a0746347635a72511109520 (packedPaletteRows 1 0x7420),
    share 0x956324134879a039678a87346581a963285a97a5672642011051230 (packedPaletteRows 3 0x2f001e880b408),
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    share 0x756468996207353251a3405869a98741a398753a278572411104260 (packedPaletteRows 0 0x0),
    share 0xa36189537426506854a54978a2591a736789327a369472011021650 (packedPaletteRows 0 0x0),
    reject 1],
    branch [
    share 0x903289a6298a73155a8474803a29658945036a56734a57211106720 (packedPaletteRows 1 0x7c00),
    share 0x7a2a8903860413a96529743028375890875364491a6831251547120 (packedPaletteRows 2 0x130815404),
    share 0x637251474a3a62a6579a23954851379068537487a69540211901620 (packedPaletteRows 1 0x9480),
    share 0x5a7a48124932088657a29653a419569076538458a67680211491720 (packedPaletteRows 3 0x3f000e8815404),
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    share 0x833464195895074a28656930a717a602a7498376948672511021450 (packedPaletteRows 0 0x0),
    share 0x736199a4a49506483a552630896182058432a94a837372511021460 (packedPaletteRows 0 0x0),
    reject 1],
    branch [
    share 0x4a8a29395737091678232584a6734a8264897546735850511104920 (packedPaletteRows 1 0x15480),
    share 0xa85374006272981a37862a93057a9490685473a9673395211156820 (packedPaletteRows 2 0x23800d480),
    share 0xa4845a305a7106372960234a726849905684737149a862151975120 (packedPaletteRows 0 0x0),
    share 0x746352490a1697375980342685976490865473718a3342151a08120 (packedPaletteRows 2 0x1b8015840),
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    share 0x94a3589635514076462407894a2396067a9258186a7572131023140 (packedPaletteRows 0 0x0),
    share 0x6461383503269787a59470823a15949580a63279865572411021640 (packedPaletteRows 0 0x0),
    reject 1],
    branch [
    share 0x9485371a26417019248204a39556a973568374a98457a0261356120 (packedPaletteRows 1 0x11c00),
    share 0x6823a91534479aa68295a0328415769078536446783482011561920 (packedPaletteRows 1 0x7480),
    share 0x678324a4675a9397a95032485269819058746334698842011156720 (packedPaletteRows 1 0xfc00),
    share 0x473a961225372a7355402398512894905784638456a388011941720 (packedPaletteRows 2 0x1f8015420),
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    share 0x8367594341966a8155264a89a64872497a52035198a572031023160 (packedPaletteRows 0 0x0),
    reject 1],
    branch [
    share 0x27684a992a39081774325385762a258a935847576344a6011106920 (packedPaletteRows 1 0x11900),
    share 0x82a2619342790435689493072a9a17687564833548a6350118a1520 (packedPaletteRows 1 0xf840),
    share 0x2a667289478315759a24903826a8256979685365437890411104720 (packedPaletteRows 0 0x0),
    share 0x287461a88504267235994637a857194398745662759643011501230 (packedPaletteRows 0 0x0),
    share 0x8453920a498726a2845291a4067a26936853747658a9a1031371820 (packedPaletteRows 0 0x0),
    share 0x379731892406576572a4650389a819544a937692483482011a61250 (packedPaletteRows 0 0x0),
    share 0xa368530794537614935598420657218a6987a42a6916720711a2350 (packedPaletteRows 0 0x0),
    share 0x53479456536417987636938a0573259aa2847648a29672011102430 (packedPaletteRows 0 0x0)],
    branch [
    reject 1,
    share 0x6598a71063a842398677349205124698705463964a7742511051820 (packedPaletteRows 0 0x0),
    share 0x325a8638a947236489793450a27156956083748a769760211145820 (packedPaletteRows 1 0x15900),
    share 0x8671943a342185714285a90276579a9765038495a76530241869120 (packedPaletteRows 0 0x0),
    share 0x895433a9a258744861262a90373a719678035474586730211169820 (packedPaletteRows 1 0x15840),
    share 0x435049196883603548a62754a917598a93720472a35572611021360 (packedPaletteRows 0 0x0),
    share 0x9351a0261489757a86964298057832853064796157a672431043120 (packedPaletteRows 0 0x0),
    share 0x66432765037a19958a25097483a984840527a6978a5572311106230 (packedPaletteRows 0 0x0)],
    branch [
    reject 1,
    reject 1,
    share 0xa2884a1764693a3659435028517284986054739a738470211591620 (packedPaletteRows 0 0x0),
    share 0x3478279249861a3a989304257246859685047315473a65161037120 (packedPaletteRows 1 0x5900),
    share 0x58a49297365214728924308a84675a96580473185a747a161069120 (packedPaletteRows 1 0x7840),
    share 0x136a4714534597a5859826049843268096a2756a891672731203140 (packedPaletteRows 0 0x0),
    share 0x745815238362a4a396394705317985a9407286587a9472611061230 (packedPaletteRows 0 0x0),
    share 0x5934639874a0156a26835729a3276987a2630557843672411108490 (packedPaletteRows 0 0x0)],
    branch [
    reject 1,
    reject 1,
    reject 1,
    share 0x75368914a327a695864a390231276998605374754365928110a1820 (packedPaletteRows 0 0x0),
    share 0x28531523640a37268430792a714269907854636a9736aa811941820 (packedPaletteRows 0 0x0),
    share 0x73498a6558625a2146035748347a9182a376955973a672011103240 (packedPaletteRows 0 0x0),
    share 0x56392a57481676a826035479376489839724a548a35472011103260 (packedPaletteRows 0 0x0)],
    branch [
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    share 0x854213536798325a769304286187a4986504737935a794211061520 (packedPaletteRows 0 0x0),
    share 0x835a46197394714356a9870295278132708a564853a572611026390 (packedPaletteRows 0 0x0),
    share 0x4370568a912391a8547869037a4916689754a356374391022247510 (packedPaletteRows 0 0x0),
    share 0x554728630489a58346390a5192367a74a9168591a67871022612430 (packedPaletteRows 0 0x0)],
    branch [
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    share 0x43452392781a963746a530987869535098427a57486872011165230 (packedPaletteRows 0 0x0),
    share 0x463a097385a667814547920395a83159624a8762489872011152630 (packedPaletteRows 0 0x0)],
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    branch [
    ],
    branch [
    ],
    branch [
    ],
    reject 1]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify4114 : Classical.choose (branch_form_goal 1 5 [2180, 4114]) :=
  from_hybrid_multiple_tree 1 5 [2180, 4114] tree4114 (by decide +kernel)

private def tree4226 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    branch [
    share 0x53a72968498721a458a17415390264732943a543756a91026056810 (packedPaletteRows 2 0xf8011840),
    share 0x54826273639784a7a9847638058139759526a45a169641021051230 (packedPaletteRows 2 0xf0815420),
    reject 7,
    reject 7,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    share 0x0427a1681a823475742a60795375a846a5068138594431962901270 (packedPaletteRows 0 0x0),
    reject 7,
    share 0x123489349316785a163672a8097842a5a98746679a5645021052130 (packedPaletteRows 0 0x0),
    reject 1],
    branch [
    share 0x582371637095284745281679403aa16760a98598a65644321051230 (packedPaletteRows 2 0x238013840),
    share 0x3a594734596081341687a8962337848642795a916a7670521205130 (packedPaletteRows 1 0x3420),
    share 0x4052648365970a4698a3892517257379a56408a47869a3121102430 (packedPaletteRows 1 0x11410),
    share 0x7989512366495423871a706435a18750742689647a9a48321501230 (packedPaletteRows 2 0x268401404),
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    share 0x57685238a094782492a7156938695a73495608a1764862131041720 (packedPaletteRows 0 0x0),
    share 0x096561349307a471865a874162a45876a5430958a29871232205310 (packedPaletteRows 0 0x0),
    share 0x04863245370294879a671a5842985a736a8504a1769862131501320 (packedPaletteRows 0 0x0),
    reject 1],
    branch [
    share 0x745828a340923473627a3790a5817395a0698491684645121051230 (packedPaletteRows 2 0x270809420),
    share 0xa09263446152a838a51786057375896897024a57a41573921106230 (packedPaletteRows 0 0x0),
    share 0x80946a836a2817445836059761527345790a2879458953121206430 (packedPaletteRows 2 0x2b080b404),
    share 0x435694aa5a28787256763459a81394907264851879a580121901230 (packedPaletteRows 2 0xf8007420),
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    share 0x039785415963446a189406758219755a3709847268a751232802310 (packedPaletteRows 0 0x0),
    share 0x04965548a3941926873a067151738249a7038672a65761232805410 (packedPaletteRows 0 0x0),
    reject 1],
    reject 7,
    reject 7,
    branch [
    share 0x36709a23a7293644567985491703436884a2697185a641521051230 (packedPaletteRows 2 0x272011810),
    share 0x763213a989572463298a87513684673aa607951498a640152501230 (packedPaletteRows 1 0x13840),
    reject 7,
    reject 7,
    share 0x38a93470698134617885720a43739a65167a94548a6642512052130 (packedPaletteRows 0 0x0),
    share 0x28a0934a68359207426373184a3958166a7804187a6645142051230 (packedPaletteRows 0 0x0),
    reject 7,
    share 0x373a29a854701469370a249365756843149a82816a7641526052130 (packedPaletteRows 0 0x0),
    share 0x771298a06948341839254307a6856a4764178972659643512052130 (packedPaletteRows 0 0x0)],
    branch [
    reject 1,
    share 0x5374a754a7894353589693182aa89698620475196a5a60121201430 (packedPaletteRows 2 0x132011840),
    share 0x59763455478109a6184683792a6a7397826504a98518a3121204530 (packedPaletteRows 1 0x9810),
    share 0x756639a342946a83578a471532a79896827405758a9480121201630 (packedPaletteRows 1 0x7900),
    share 0x7692556a80143634a79a7834254687497862058a956841321209130 (packedPaletteRows 0 0x0),
    share 0x68a0571a9591467496a1534027384a748302952798a871236023610 (packedPaletteRows 0 0x0),
    share 0x54a6729946035417a603861a79741870859346a5842861232302510 (packedPaletteRows 0 0x0),
    share 0x68a36970658924725a572418a9a857745a380919746852131041320 (packedPaletteRows 0 0x0),
    share 0xa5947a5658210478690713869a63847340a52959a74842131023560 (packedPaletteRows 0 0x0)],
    branch [
    reject 1,
    reject 1,
    reject 9,
    share 0x567785a452349491634398a28793a598620574a4185691021207130 (packedPaletteRows 0 0x0),
    share 0x94721658a1473589475a9403753a8247089a269a657a83621206130 (packedPaletteRows 0 0x0),
    share 0x4a7539a260814a71288675396328799836754a1945a892031506120 (packedPaletteRows 0 0x0),
    share 0x68658458907321239759461a7a21844396a87574a68972031105320 (packedPaletteRows 0 0x0),
    share 0x7781438392a074623a3a60458439650952687a76a89645121051230 (packedPaletteRows 0 0x0)],
    reject 7,
    reject 7,
    branch [
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    share 0x72374363a586049a271708938a53940849256769874645121051230 (packedPaletteRows 0 0x0),
    reject 7,
    share 0x96346570391821577390158696478a057869437542a651232804210 (packedPaletteRows 0 0x0)],
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    branch [
    ],
    reject 7,
    branch [
    ],
    branch [
    ],
    reject 1]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify4226 : Classical.choose (branch_form_goal 1 5 [2180, 4226]) :=
  from_hybrid_multiple_tree 1 5 [2180, 4226] tree4226 (by decide +kernel)

private def tree4232 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    branch [
    shareMany (0x5439a871608524772538876a1039749a906a48a8495641232051230, (packedPaletteRows 1 0x9420)) [] [exclude, exclude, exclude, exclude, exclude, exclude],
    share 0x367a246855608734539741a628a1347945a23837495850121201760 (packedPaletteRows 2 0x1a8413404),
    share 0x3695742390413a6a87527604838769728956a35a879864121052140 (packedPaletteRows 1 0x13c00),
    share 0x602a81268594385697a789540345765a067423745a6791321302180 (packedPaletteRows 0 0x0),
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    share 0x5a6351a710862344278934907a984a7490568185a96891232061230 (packedPaletteRows 0 0x0),
    share 0x6354a5876897a42365061a3849a14574290a5897462852131021730 (packedPaletteRows 0 0x0),
    share 0x68673455a3740496570914862a219875809236a9865832131021740 (packedPaletteRows 0 0x0),
    reject 1],
    branch [
    share 0x341a784687523a98362a597163045738a947869146a642012051230 (packedPaletteRows 1 0x13810),
    share 0x5273218498a3276497a2963a05856454967a7a69854641031051230 (packedPaletteRows 3 0x4610268405402),
    share 0x358471a3549675a4896a932705793828374a7a29618861021042150 (packedPaletteRows 5 0xbc009c205604268215402),
    share 0x3498a5234267978615562730a9a548793a866139754851021064120 (packedPaletteRows 1 0x9c00),
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    share 0x1243a416289376a2a5879a7803589479246a7862951645031051230 (packedPaletteRows 0 0x0),
    branch [
    ],
    share 0x797a34a0a2986234974617083a864558769a8612945645132051230 (packedPaletteRows 0 0x0),
    reject 1],
    branch [
    share 0xa6897259a824715516a76324a8714695860473a9631744021089520 (packedPaletteRows 1 0x3420),
    share 0x349682a370253697683a582074a1947089a681974a6645121051320 (packedPaletteRows 1 0x13c00),
    share 0x367281a565a2873937437892a95474390a68485691a851021046120 (packedPaletteRows 2 0x1b8015840),
    share 0x3527612a3543986a9548967335486948075a9785462481021072130 (packedPaletteRows 1 0xf402),
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    share 0x749362756384a261a759a863a497a15809766825491471032015230 (packedPaletteRows 0 0x0),
    share 0x2167a9472563a34826761289a249a8790546839174a645013051320 (packedPaletteRows 0 0x0),
    reject 1],
    branch [
    share 0x30829576857238a3a764193502a519790248a37a9688a1421401750 (packedPaletteRows 3 0x2e101b0213404),
    share 0x384a6046191782339442975a065634a9628771589a3690125275140 (packedPaletteRows 1 0x11c00),
    share 0x849a502a873259663943a712846a95670483a798546570121148920 (packedPaletteRows 1 0x7840),
    share 0x84725366862478949403251695835a479386657938a390121105720 (packedPaletteRows 3 0x3f002a8089402),
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    share 0x67535329a094185876a96834567a72496508418a275862131042130 (packedPaletteRows 0 0x0),
    share 0x095a8436130741756384972a59a87a8659044761895851232206130 (packedPaletteRows 0 0x0),
    share 0x03423956718548a758a096346479749a052845168a7852131702130 (packedPaletteRows 0 0x0),
    reject 1],
    branch [
    share 0x8049572682947587433a2015861a854a630297394a7a61621501480 (packedPaletteRows 1 0x7810),
    share 0x7925976576a9856a34a803465948533847296842371840121102750 (packedPaletteRows 2 0x2b0213402),
    share 0x5a28392566057371a4764835875484a79623714638a640121302150 (packedPaletteRows 2 0x2b8009404),
    share 0x5429a53343a268422610879a752190768354a981574781081695320 (packedPaletteRows 2 0x13800d810),
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    share 0x94076738a8350729a65807a31456601895475a21946a91232641230 (packedPaletteRows 0 0x0),
    share 0x24635a7592481a464356781964a76739a501789256a571032013240 (packedPaletteRows 0 0x0),
    reject 1],
    branch [
    share 0x93645a88758792684573341a65025413394687634a77a0121201950 (packedPaletteRows 0 0x0),
    share 0x3784a958669307594783431782146a859246a3a3429a60121201570 (packedPaletteRows 0 0x0),
    share 0x38904983752617aa386a45203776a975360984a1689861421054120 (packedPaletteRows 2 0x170815810),
    share 0x7989671464309359275327806a6547082a5643a5829621421038170 (packedPaletteRows 1 0xb810),
    share 0x48a3778920615815a3a5394687945a5432790659432766121204180 (packedPaletteRows 1 0x13840),
    share 0x047692872563074485a9a418931a527534a60893a868a2131601720 (packedPaletteRows 0 0x0),
    share 0x083596225501a4187665a4378247a973a84506748698a2131903120 (packedPaletteRows 0 0x0),
    share 0x68749925a20784768a0914a632581670a64389a3795862131301720 (packedPaletteRows 0 0x0),
    share 0x70961495a768045a766305274824a9780431959381a841232352160 (packedPaletteRows 0 0x0)],
    branch [
    reject 1,
    share 0x36259815a4803277a8365769a275499a654863974588a1021401320 (packedPaletteRows 2 0x272009840),
    share 0x9a5473678a487253543841960769a19832a465a1392831021206570 (packedPaletteRows 1 0xf900),
    share 0x57812468742a67a984962075315a319586a7a6593786a0421105420 (packedPaletteRows 1 0x13810),
    share 0x4853678a64085763a43a019625947332784585a4397591921201860 (packedPaletteRows 1 0xd840),
    share 0x2a36782715408197149659386a475a3a75498954a27451032603210 (packedPaletteRows 0 0x0),
    share 0x56527a384296564a974a075981764a3178697928643841032103250 (packedPaletteRows 0 0x0),
    share 0x45916240a639779a3816370984a8458742a6871a625642531051230 (packedPaletteRows 0 0x0),
    share 0x258266436954173a9547a9180651a887a4596483972851023702310 (packedPaletteRows 0 0x0)],
    branch [
    reject 1,
    reject 1,
    share 0x394a801a64a126554857328958239875036416a7394862071397120 (packedPaletteRows 0 0x0),
    share 0x8394216907a84562a8459a27a57698705364a785693760121431820 (packedPaletteRows 0 0x0),
    share 0x365739672586a54a9343a80219536a029854a871549980121241630 (packedPaletteRows 0 0x0),
    share 0x94573195801475872462598362a98a4639751768a54472031306120 (packedPaletteRows 0 0x0),
    share 0x46812730957685264a78a029a9748350a74679a8435643121051320 (packedPaletteRows 0 0x0),
    share 0x64162a70273a6729387890451489945086a7a387456645123051320 (packedPaletteRows 0 0x0)],
    branch [
    reject 1,
    reject 1,
    reject 1,
    share 0x875a61986438732442607598543674a52639597431a6a0121205180 (packedPaletteRows 0 0x0),
    share 0x83624784789a5674a4173608931630562a9474a93126a5121203580 (packedPaletteRows 0 0x0),
    share 0x0a869241a57691447683590a51a87308a9464963827861232703210 (packedPaletteRows 0 0x0),
    share 0x6365a1445a7307890483975a52697290456a49a7612852131026130 (packedPaletteRows 0 0x0),
    share 0x06975a1549a28894685039171746736a0549428657a851232403210 (packedPaletteRows 0 0x0),
    share 0x803764a6a15209875762489a8497739a46054a71683862131053120 (packedPaletteRows 0 0x0)],
    branch [
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    share 0xa5843a07269812a7739526a48693967583046391548390121485120 (packedPaletteRows 0 0x0),
    share 0x569042317a3806a478065973759474015986891a564451232861230 (packedPaletteRows 0 0x0),
    share 0x1a597469345523878309a276516276438a5947a5861672031801420 (packedPaletteRows 0 0x0),
    share 0x6931a9556786725a74012698a8425876a439159873a472031301520 (packedPaletteRows 0 0x0)],
    branch [
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    share 0x0967252781356639a88a940745624a08956756847a38a2131704120 (packedPaletteRows 0 0x0),
    share 0x1456574a970586a963078a5298164623879a72a4831872031321450 (packedPaletteRows 0 0x0),
    share 0x6a46408326a873924915307a9875a57094865892746642131051230 (packedPaletteRows 0 0x0)],
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    branch [
    ],
    branch [
    ],
    branch [
    ],
    branch [
    ],
    reject 1]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify4232 : Classical.choose (branch_form_goal 1 5 [2180, 4232]) :=
  from_hybrid_multiple_tree 1 5 [2180, 4232] tree4232 (by decide +kernel)

private theorem checked : E19OutsideMaskedGroups0.H3 := by
  apply (Classical.choose_spec (cover_form_goal 1 5 [2180] [2320, 4114, 4226, 4232])).mpr
  intro m hm ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact (Classical.choose_spec (branch_form_goal 1 5 [2180, 2320])).mp certify2320 ht
  · exact (Classical.choose_spec (branch_form_goal 1 5 [2180, 4114])).mp certify4114 ht
  · exact (Classical.choose_spec (branch_form_goal 1 5 [2180, 4226])).mp certify4226 ht
  · exact (Classical.choose_spec (branch_form_goal 1 5 [2180, 4232])).mp certify4232 ht

end E19OutsideMaskedGroups3

namespace E19OutsideMaskedGroups4

/- Verify a bounded group of outside-star outside-star colorings. -/

open E19OutsideBoundedCoverage E19OutsideBoundedTree
open E19OutsideHybridTree (from_hybrid_multiple_tree)

private def packedPaletteRows : Nat → Nat → List (Nat × Nat)
  | 0, _ => []
  | n+1, bits => (bits &&& 8191, (bits >>> 13) &&& 15) :: packedPaletteRows n (bits >>> 17)

private def tree4108 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    branch [
    share 0x4597365783607452a64120a379882941a0485629a86862131103570 (packedPaletteRows 1 0x13c00),
    share 0x84639a71875234078a924502396a1385065748976a80a6121241730 (packedPaletteRows 3 0x1e800e4413120),
    share 0xa546797202a761853a1929304a63417965804789a54983121062530 (packedPaletteRows 2 0x138011240),
    share 0x48938314a79a37575a26540632961549057648a6924960121281730 (packedPaletteRows 2 0x168407220),
    share 0x837974830979a42156533240869a596358604716a47451521028130 (packedPaletteRows 1 0x15840),
    share 0x4a965a81937527887a362036495159a45806476245a670121421830 (packedPaletteRows 2 0xe900f420),
    share 0x78a44619703582a39678960347231a940756484a829a85121201530 (packedPaletteRows 2 0x1b2013420),
    share 0x6a7a3148608394a86325540732951a7607854698627745121201830 (packedPaletteRows 2 0xe8815420),
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    share 0x576806427146359497a543a908129784a1806585167851232032640 (packedPaletteRows 0 0x0),
    share 0x452826817063974795a3a6190848349aa405677a162643512051230 (packedPaletteRows 0 0x0),
    share 0x0a568176468704542a39749a3251592a57296096783852131301640 (packedPaletteRows 0 0x0),
    reject 1],
    branch [
    share 0x673a745a1084a23671289246950983a465084759768941321025130 (packedPaletteRows 2 0x172011480),
    share 0x48209563872730419a39484625a954a667a5805a789653121102340 (packedPaletteRows 2 0x27400f840),
    share 0x4697a8359a2546173a56302491476805674852149a7973121802530 (packedPaletteRows 4 0xad0046401a8051102),
    share 0x5a47239587a473810298590643253a49607548849a50a6121126730 (packedPaletteRows 1 0x7440),
    share 0x57963467a246485a9588502393a96105874698217a48a3121102730 (packedPaletteRows 3 0x3f0012500d202),
    share 0x5739a682023975014a5388640939746a08564749582846121172530 (packedPaletteRows 2 0xf8015900),
    share 0x38a29437a20608369a579324a7a1895607487485916085121162530 (packedPaletteRows 2 0x132009402),
    share 0x54a80726183641079a42954875187a37958078a3296643126052310 (packedPaletteRows 2 0x2b8009402),
    share 0x7423a367a568793a6898045219578a5860478621549a50321142630 (packedPaletteRows 1 0x9c00),
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    share 0x038a5496725508464a99823a7a7261497a804731895652131103420 (packedPaletteRows 0 0x0),
    share 0x06635a7485870211975591364854a9a4968043769a8891232203710 (packedPaletteRows 0 0x0),
    share 0x845a24763067894a68280a392976a1507a964391857652131103420 (packedPaletteRows 0 0x0),
    reject 1],
    branch [
    share 0x4a69872805aa73545963754210a3748905684724a69073121192630 (packedPaletteRows 4 0x6e00468022a00d220),
    share 0x463785a9429780654570672189a5687a0a3465a3264853121102370 (packedPaletteRows 2 0x2b2013500),
    share 0x653a4278420963477861959280a49a35056847a7964973121152630 (packedPaletteRows 3 0x5680168401280),
    share 0xa17596a764380a1581204369827945a36087455829a753421206130 (packedPaletteRows 1 0x13a00),
    share 0x4596328187276309615733a945838a54075846294a7750121462130 (packedPaletteRows 1 0x13c00),
    share 0x86a472814925403616803279a853647908574679a54a63121502130 (packedPaletteRows 2 0x1f2013480),
    share 0x4976531825340986197a982756349a67576840a5284683121042130 (packedPaletteRows 2 0x1f8015810),
    share 0x3649524858034989a36a7341265a7935568740786a9560121172830 (packedPaletteRows 2 0x1f0213420),
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    share 0x6504582173260a3441396864a5748697a9785095a838a2131702160 (packedPaletteRows 0 0x0),
    share 0x68544372970658472a6063a1498587a4a0925797635852131103240 (packedPaletteRows 0 0x0),
    share 0x536a847936097146715057834a2452a8a054811a986841232203970 (packedPaletteRows 0 0x0),
    reject 1],
    branch [
    shareMany (0xa94138524879a276756a963a154189a565082779638672031031240, (packedPaletteRows 5 0x9c005c802d08126011120)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    branch [
    color 0x45369672a4721a51a82834756758495087a486397512031036120,
    color 0x649458372927a98826a13269a61535806476a754a713021041830,
    color 0x963869a071428275543a287936a06854748275697213021549130,
    reject 1,
    reject 1,
    color 0x19a401a7349a2756a384698695750862796378127524031238140,
    color 0x2957695881a4676a432179a3219078356685347a9a13042402810,
    reject 1],
    shareMany (0x75443279360536a26875aa913821a874056847a8574981021241630, (packedPaletteRows 1 0x11420)) [] [exclude, exclude, exclude, exclude, exclude, exclude],
    share 0x59aa9732685846a063720754a746355087467284a19041321192830 (packedPaletteRows 2 0x229011202),
    share 0x34a8598776273964a73282941351a395560847245a88410210a1630 (packedPaletteRows 2 0x17200d480),
    share 0x4a7a39677298431595338426a35a895806476128a75851021042130 (packedPaletteRows 1 0x13900),
    share 0x618a537265318a89715926a83a5479580647a496275743021092130 (packedPaletteRows 2 0x268403402),
    share 0x897264720968135867953924157a640587461a49857643021152830 (packedPaletteRows 1 0x15402),
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    share 0x67461aa90482737589692135a4952a0586475a768949a2031341820 (packedPaletteRows 0 0x0),
    share 0xa45976784735196138a39241529a64580647967258a4a1032032810 (packedPaletteRows 0 0x0),
    reject 1],
    branch [
    share 0x74615329378253743986a81a69584a96a28047761a4640251051230 (packedPaletteRows 1 0x13420),
    share 0x4075a8a3367251946496347280a98456805a2919785851231203140 (packedPaletteRows 2 0x2b400d810),
    share 0x4978a6514732565a49819023a471645a60783589a76650321321840 (packedPaletteRows 3 0x3f00234015420),
    share 0x74980613848257a63752aa39704a68932a498669748641251051230 (packedPaletteRows 1 0x13c00),
    share 0x408a5629627315487a4624739089487a50793aa8165851321302140 (packedPaletteRows 1 0xf840),
    share 0x46397281a4619714865570349a27a5849735a656a28850321203140 (packedPaletteRows 0 0x0),
    share 0x736387470a28494953689a61357819a314678059a64642152051230 (packedPaletteRows 4 0xac204e04268415410),
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    share 0x3948071a7183524072369879a646934a4527a0a6891645216051230 (packedPaletteRows 0 0x0),
    share 0x06536294a74652418797530189a71a588a3756598a2871324203410 (packedPaletteRows 0 0x0),
    share 0x4735912908523a7a6488134a769678491874208a675642156051230 (packedPaletteRows 0 0x0),
    share 0x7208324949a56338a9685134a0796a1768124954786641257051230 (packedPaletteRows 0 0x0),
    reject 1],
    branch [
    share 0x53a497619383720472a4818635945869579a6418a67642012051230 (packedPaletteRows 5 0x15c009d0046100e8415220),
    share 0x89552416a9a6039828734152634a5760854718a7649493021721830 (packedPaletteRows 2 0x1b080b202),
    share 0x678472153a908656982591423a3954506748146a857843021271630 (packedPaletteRows 2 0x1e8413220),
    share 0x23678314a845790274523956a388367a9a786429467641051051230 (packedPaletteRows 1 0x11900),
    share 0x43279580a68602137a534967863475947a355183492781021524160 (packedPaletteRows 2 0x27200d840),
    share 0x78380264204a166573864a90173849065847192a5784a5321172530 (packedPaletteRows 1 0x13402),
    share 0x329a26738547067a632754a2912489397a464859a31641051051320 (packedPaletteRows 3 0x4f00230815420),
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    share 0x748938209706585839a362a74a17643a491891462354a1025512970 (packedPaletteRows 0 0x0),
    share 0x7aa6934795826a3257886143938a64148067459217a641052051230 (packedPaletteRows 0 0x0),
    share 0x25a273463894629354a6a90528291a17806446a1978641753051320 (packedPaletteRows 0 0x0),
    reject 1],
    branch [
    share 0x47962538455a249089a08134762a16876a03595768a831321021540 (packedPaletteRows 3 0x3f001b4015840),
    share 0x4577869164692350a543195a74a287867492132a7848a0231031650 (packedPaletteRows 2 0x178013840),
    share 0x46a7981a753986214578394263459a567480142685a860321027130 (packedPaletteRows 4 0xae004e8017020f202),
    share 0x467a5847597506a89520214973a831a4a0396836425891321201670 (packedPaletteRows 1 0xdc00),
    share 0x47696a155a53072486784936a9147aa289451243987850231301260 (packedPaletteRows 2 0x1f8015900),
    share 0x4625591a8785799167a024635a4856483a791792a48870321302150 (packedPaletteRows 4 0x6e004e402b020d402),
    share 0x45387a6972148a47165732809964750a9684185639a860231253170 (packedPaletteRows 0 0x0),
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    share 0x640657245773086981a9236a5a59817a14982198357851432302460 (packedPaletteRows 0 0x0),
    share 0x687a592458093615606a1745376a18901a783428a79871243304260 (packedPaletteRows 0 0x0),
    share 0x7a532a61049235879693480751857659086a24678a1851342041230 (packedPaletteRows 0 0x0),
    share 0x077253655a87199a668394207a897440865a314a825851423203170 (packedPaletteRows 0 0x0),
    reject 1],
    branch [
    share 0x5a74924a066135731653a279408953a4608745529a6041821872130 (packedPaletteRows 3 0x4e800f0215420),
    share 0x493a85067578425a93694380261a4950864781742a66a1321291530 (packedPaletteRows 2 0x26804f202),
    share 0x93a5759249403a56803248a198a359607845a784256481721102730 (packedPaletteRows 1 0x11202),
    share 0x58399623a74961a1589487250a364a58580746476596a1321042130 (packedPaletteRows 1 0xf410),
    share 0x4957a87324985053816362749496810657487a245616a0321192530 (packedPaletteRows 2 0x232013402),
    share 0x7839a6489a4523217927403a5657410758464a695715a3021126830 (packedPaletteRows 3 0x47001b2011402),
    share 0x357921a04316a93569a4237086a739068745127a456654821892130 (packedPaletteRows 1 0xfc00),
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    share 0x899aa43641713832816645a277598a5706486a27549461023025310 (packedPaletteRows 0 0x0),
    share 0x462957a632a4798215a13849681a977568408349567641032035210 (packedPaletteRows 0 0x0),
    branch [
    ],
    reject 1],
    branch [
    share 0x8374a9260996453a76358528319a745858604786274490121172630 (packedPaletteRows 1 0x7c00),
    share 0x857a630796a4028325863a145971594768754089a62953121421830 (packedPaletteRows 2 0x130801440),
    share 0x86294523a55437513684396a0873476a0786457a492760121892130 (packedPaletteRows 2 0x2a9013410),
    share 0x738361a44a95289523619264307a15730876456927a520821791830 (packedPaletteRows 1 0x9840),
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    share 0x2a329388470874a67564291603a197356a298785924645141051230 (packedPaletteRows 0 0x0),
    share 0x0664a287a9876547a32581043965194a42708a95837872131301260 (packedPaletteRows 0 0x0),
    share 0x0a69578459673242689681a430571a685024a9485a7852131301260 (packedPaletteRows 0 0x0),
    reject 1],
    branch [
    share 0x78982649a3a640975367841523a591480785467a6284a1021251730 (packedPaletteRows 2 0x1b0807420),
    share 0x9134741a594a283096758237aa598607854667a5491783021621430 (packedPaletteRows 1 0xb480),
    share 0x76a828aa393416873656247019748a065748152748a945321102530 (packedPaletteRows 1 0xd402),
    share 0x38167289a562432a936835a944398774608195a1486641052051230 (packedPaletteRows 1 0x15840),
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    share 0x5913618a274059789267a24357a456057846634a8714a2031631920 (packedPaletteRows 0 0x0),
    share 0x167418929835a042637957648798428467907a89361643251051320 (packedPaletteRows 0 0x0),
    reject 1],
    branch [
    share 0xa37346245a824973a895924380785961078546957a1786121106a30 (packedPaletteRows 1 0xb810),
    share 0x58a490296778436a78339421535a49568047429785aa70121152830 (packedPaletteRows 1 0xd480),
    share 0x8a56a73532714965843290a874a97507864579124a6940121862130 (packedPaletteRows 2 0xf0207480),
    share 0x459686a8621307a927a0593467839a3459783417582870121245160 (packedPaletteRows 2 0x178015810),
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    share 0x54037847186891a5a793964087a16406574a4659327861232203510 (packedPaletteRows 0 0x0),
    share 0x5807328764914875a6402a3594a627a650474197538852131306120 (packedPaletteRows 0 0x0),
    share 0x597a67386407524960a2439187524a8049754639587852131103620 (packedPaletteRows 0 0x0),
    reject 1],
    branch [
    share 0x964373438989657258a567214a317964586740a5729451021021830 (packedPaletteRows 2 0x22900d420),
    share 0x4575217893860a7a86264902339574068745684a5970a1321241830 (packedPaletteRows 2 0x26900b420),
    share 0x495864183996a525672103a48a4973068745a8574295a3021721630 (packedPaletteRows 2 0x1f0203410),
    share 0x81a737499234362579241a3083a98506874545916a7755621801630 (packedPaletteRows 1 0x15c00),
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    share 0x9a7593265872a981672038465794a56058475816349a62131403120 (packedPaletteRows 0 0x0),
    share 0x46471a84a935629871835962aa7528586740816a947952031031420 (packedPaletteRows 0 0x0),
    reject 1],
    branch [
    share 0x847127a02396143a79158928506a59786805478497aa53621062130 (packedPaletteRows 0 0x0),
    share 0x67a48530627519a3615a3249807956a8870645a2946543121072130 (packedPaletteRows 1 0x11900),
    share 0x8a9a243634358795768749a102316794780645892a6470121251830 (packedPaletteRows 0 0x0),
    share 0x25a8364248a7097492609751a3813a769672a429456643151051230 (packedPaletteRows 1 0x13810),
    share 0x475349a86a43125198386307492569788760459265aa90121257130 (packedPaletteRows 1 0x11810),
    share 0x58405427266a98104136535847967a857a9480a7936862131032150 (packedPaletteRows 0 0x0),
    share 0x6a4591373a0785459280548796a9542a8064727a493862131203150 (packedPaletteRows 0 0x0),
    share 0x07aa97565814794813a6425830797246485a696413a851232302170 (packedPaletteRows 0 0x0),
    share 0x556127690a463845783640a7291749a19045a88a473892131302560 (packedPaletteRows 0 0x0)],
    branch [
    reject 1,
    share 0x945720687a6a543291532849a87431685047592a671473021198530 (packedPaletteRows 1 0xd840),
    share 0x6343942059a163965177a520393a488705461267a49457821082130 (packedPaletteRows 0 0x0),
    share 0x5431806a9214a76913275283a85796785046a679584763021245130 (packedPaletteRows 2 0x232013840),
    share 0x94569a038a6412187a63528799a873785046416759a673021245130 (packedPaletteRows 1 0x11840),
    share 0x763a49243904161a5829238578a6595708469485a71682031173420 (packedPaletteRows 0 0x0),
    share 0x498a380414726aa8719a253966a9255680477394681962031173820 (packedPaletteRows 0 0x0),
    share 0x9379a24182034547286a267956429aa71694a365871641053501320 (packedPaletteRows 0 0x0)],
    branch [
    reject 1,
    reject 1,
    share 0x829a642084a709985451a3267659a17658407a81659543121072830 (packedPaletteRows 1 0xd900),
    share 0x942278a7317054546461905839462aa89672765389a650153312740 (packedPaletteRows 0 0x0),
    share 0x52645a349342a88971890367a581966780454a97512890321125430 (packedPaletteRows 0 0x0),
    share 0x06359a173a64502187678359419648974a50425897a851232403210 (packedPaletteRows 0 0x0),
    share 0x5976a157260a3448904629573742a580497a4a97318852131306120 (packedPaletteRows 0 0x0),
    share 0x5946373967251085a05a6928472a54480a9741a8693862131043120 (packedPaletteRows 0 0x0),
    share 0x3057476264a9108295938642a5a98797a8604168537862131035120 (packedPaletteRows 0 0x0)],
    branch [
    reject 1,
    reject 1,
    reject 1,
    share 0x48aa618536249537869413a029453a7608451a94258850721291730 (packedPaletteRows 0 0x0),
    share 0x45783604a798735a253492a6891634867540a684721861021251730 (packedPaletteRows 1 0x7810),
    share 0x5969a8203a425981762693405a8457750648743168aa52131073120 (packedPaletteRows 0 0x0),
    share 0x274478156529592374981a036695410687456a89347751032368210 (packedPaletteRows 0 0x0),
    share 0x897045939584a7612143927a862a878756408453a164a2031163520 (packedPaletteRows 0 0x0)],
    branch [
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    share 0x368a7985730a45237018563493a849149687749162a642152051230 (packedPaletteRows 0 0x0),
    share 0x3a108178825630493a72964784a26975946a76849a1645213051320 (packedPaletteRows 0 0x0),
    share 0x428a432a5769684719361580a1a86403189487694323a1527902750 (packedPaletteRows 0 0x0),
    share 0x29548706537a46a298a341697a9638179480786a425643152051230 (packedPaletteRows 0 0x0),
    share 0x72974605a234726854a30518998a760917468416a97641352501230 (packedPaletteRows 0 0x0)],
    branch [
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    share 0x916737a8a263093794224108a856474a85678579146645213051320 (packedPaletteRows 0 0x0),
    share 0x876a359804566157a75a39128412795768402698374a81032243610 (packedPaletteRows 0 0x0),
    share 0x4528564701a97653a964217389a718876540278936a681032342510 (packedPaletteRows 0 0x0)],
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    branch [
    ],
    branch [
    ],
    branch [
    ],
    branch [
    ],
    reject 1]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify4108 : Classical.choose (branch_form_goal 1 5 [2180, 4108]) :=
  from_hybrid_multiple_tree 1 5 [2180, 4108] tree4108 (by decide +kernel)

private def tree4116 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    reject 7,
    branch [
    share 0xa877658a20346509349782309a712a475438a998134052161162870 (packedPaletteRows 3 0x250826440b120),
    share 0x6047932a856a2398645830176985749a4036a726354952151107280 (packedPaletteRows 4 0x4e003e800f2011300),
    share 0x34987632723574906a5892814a6719a85678346a435941201051320 (packedPaletteRows 3 0x468012840b220),
    branch [
    color 0x9a78619867a034234942a359882a49687a3473564315601501720,
    color 0x87542164a239631790a758295a8a9508656783419324131805420,
    reject 1,
    reject 1,
    color 0x1365184548307a7956a7392289a963a8737486216724501021450,
    reject 1],
    share 0xa237921847686a426a938693a502825904735646357391781501420 (packedPaletteRows 0 0x0),
    share 0x8354638972670325618295748aa75948a97397a4361592101104620 (packedPaletteRows 1 0xd900),
    share 0x52614a381375067a6947921845897a4768358542796643102052310 (packedPaletteRows 2 0x2b2015420),
    branch [
    reject 1,
    reject 1,
    reject 1,
    color 0x46860354a28a59143964a0837a9a8392686592313720151156240],
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    share 0x8374a19265120756a946598042437895687a178439a472631053120 (packedPaletteRows 0 0x0),
    share 0x03a812794758414a5384609a3743568960173267598891252706140 (packedPaletteRows 0 0x0),
    reject 1],
    branch [
    share 0xa87723289496a37034a96951634835a869a25416457641201051230 (packedPaletteRows 3 0x470012840f220),
    share 0x8a29a94551536870347693281567283a87a9611634a311204062450 (packedPaletteRows 3 0x2e101e8113208),
    branch [
    color 0x392a8a3357064489674187632698272495a571896915201401530,
    color 0x8a75a68342095158341267a68a473967842579487431201206530,
    reject 1,
    reject 1,
    color 0x97a398a3540316899a82374823746426859614956451201052130,
    reject 1],
    share 0x45987236756143093a4566824a596a47278a151a987851203012360 (packedPaletteRows 3 0x4f001f2015420),
    share 0x7542681735960a242a89713684186573a8457964975453201901230 (packedPaletteRows 2 0x232011408),
    share 0x476a98513470456a728389762551837695684246a91a53201201430 (packedPaletteRows 2 0x232003408),
    share 0x54167a63732804a95688719a5383947684197a578a6642102051230 (packedPaletteRows 3 0x1e10128407408),
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    share 0x38a724765160594a893a430675625a4304186712348061792982150 (packedPaletteRows 0 0x0),
    share 0x1549318236487052349376a4588a7639958a746a921642701051230 (packedPaletteRows 0 0x0),
    share 0x5a3482149607a584517879561273a6822894659378aa51203603410 (packedPaletteRows 0 0x0),
    reject 1],
    branch [
    share 0x35269a457476130a481964a7285368799a845332589851201032170 (packedPaletteRows 2 0x27400f840),
    share 0x4527a978a1614530938316298a695a34a9583826574851207042710 (packedPaletteRows 2 0x2b400d840),
    shareMany (0x5a24a45965340767183906a85437699278a48132467971231802150, (packedPaletteRows 2 0x1e8415402)) [] [exclude, exclude, exclude, exclude, exclude, exclude],
    share 0x58274912742836097653a3a876494a85596a879a875641301051230 (packedPaletteRows 1 0x13900),
    share 0x453275264569730a68918a935714a89834a73a94712871206012650 (packedPaletteRows 2 0x270815402),
    share 0x3545489aa92076764136385749863a7369a5617253a871201205140 (packedPaletteRows 1 0x13500),
    share 0x54a3862a29370875849685374a19a6927a648749651641301051230 (packedPaletteRows 2 0x2b8005840),
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    branch [
    ],
    share 0x297a721447a36053896561378489a54589a6a564829641302051230 (packedPaletteRows 0 0x0),
    share 0x26571a98480567684953728691a741463a787592a34841302302510 (packedPaletteRows 0 0x0),
    reject 1],
    branch [
    share 0x349575233664789064a61285a37516838a4572a9427821201071430 (packedPaletteRows 1 0x13c00),
    share 0x4687697391532a60a581582a46325949a8363145679851207041720 (packedPaletteRows 1 0x15240),
    share 0x357485a28526909149278a3673a694463a756139475841201075120 (packedPaletteRows 1 0x15208),
    share 0x4589671834750349a7337698a5365a724a268995a828a1201201430 (packedPaletteRows 1 0xd900),
    share 0x46585943897a0426a6723a1784964375a9383178a59871201201540 (packedPaletteRows 4 0x6e004e402b080d402),
    share 0x71826529579346a63361a82789a147087596a758319960241408520 (packedPaletteRows 1 0xb900),
    share 0xa89647687830a5a452039746457639493682615842a951251201870 (packedPaletteRows 2 0x1f0807440),
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    share 0x56643a95a8720987454376a98196452184a773a2581491203013260 (packedPaletteRows 0 0x0),
    branch [
    ],
    share 0x354687a5570a36469a781945619572642978793a486841203201350 (packedPaletteRows 0 0x0),
    reject 1],
    branch [
    share 0x9462125813896aa2745a85724967a382a9076534756851034063120 (packedPaletteRows 2 0x12810f220),
    share 0x68379a28711923a6493716084543655a46872a56489981032057210 (packedPaletteRows 2 0x12440b202),
    share 0xa78056325449a16789038672128576a67049649a381879251105420 (packedPaletteRows 1 0x9402),
    share 0x92738a67125a827851a8460972a945635a916834765561034034120 (packedPaletteRows 3 0x17001aa005408),
    share 0x8939a67245703515a972841693248aa83465467831a346201108720 (packedPaletteRows 4 0xac803d40168413402),
    share 0x6a9372384658716a8a20956195247a0953781746398875241104320 (packedPaletteRows 2 0xea015402),
    share 0x7282636a59406a75897325848159725687345487961931301041620 (packedPaletteRows 2 0xa8409402),
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    share 0x9354274365a847951582074a2a695318a7348614a93371062062150 (packedPaletteRows 0 0x0),
    share 0x849305565247a97286108935563a78796a312381a97371042a41250 (packedPaletteRows 0 0x0),
    reject 1],
    branch [
    share 0x46a784587a390826923a45906218839a349567563475321a1107420 (packedPaletteRows 3 0x37001e9001440),
    share 0x76962a9958840a6223483247192847a37359a6473563a5101107520 (packedPaletteRows 2 0x13080d480),
    share 0x9863a2173457405978641965321a652858764345a98682301091720 (packedPaletteRows 2 0x229015408),
    share 0x475872610361986a78329a5074a84352490a17357468a2136045120 (packedPaletteRows 1 0xbc00),
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    share 0x746369446531509187a52738a43a287489a7265a986572101026140 (packedPaletteRows 0 0x0),
    share 0x93645324698720476895a1983271835a69a53453647582101071620 (packedPaletteRows 0 0x0),
    reject 1],
    branch [
    share 0x6a783198675a0682982a5293547125913a694757346751401403820 (packedPaletteRows 1 0x15480),
    share 0x847a287725350894638359a67136929346755a4631869210110a420 (packedPaletteRows 2 0x138015402),
    share 0x3967275726a06565a385a184323894834795419a387a92101401620 (packedPaletteRows 1 0xb420),
    share 0x50872355392864a439731a7602768a60a7596a18359762181901520 (packedPaletteRows 2 0x270809420),
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    share 0x75a4315638409a4a1796034728964869873a387a169871252205140 (packedPaletteRows 0 0x0),
    share 0x636974859476a0a5489518362729354358275a14739372101021460 (packedPaletteRows 0 0x0),
    reject 1],
    branch [
    share 0x37a941656285230985a29a874394758a58764339475481201031620 (packedPaletteRows 2 0x1f800d480),
    share 0x39562a87456a074264942a369535818375a65796381a82101103720 (packedPaletteRows 2 0x278009480),
    share 0x38675a3724a07648983a951245628995486a5798346a42101105720 (packedPaletteRows 1 0xdc00),
    share 0x9526372487650334710786957a8614934a653895a14450128192370 (packedPaletteRows 2 0x1a8815408),
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    share 0x7334647065913858752689a368a935a907628125467572141024130 (packedPaletteRows 0 0x0),
    share 0x7431446785a2033a965891475938a68679519256873671202051240 (packedPaletteRows 0 0x0),
    reject 1],
    branch [
    share 0x5897639a2540a767254218463a7a318656783468357981201401520 (packedPaletteRows 1 0x11420),
    share 0x39754697249036631288463527a59757a89641a8359a62101804120 (packedPaletteRows 0 0x0),
    share 0x59638a672570a4349271563aa5738249785661493583a2101806920 (packedPaletteRows 1 0x13c00),
    share 0x56a4649230a539257281347aa751945678434178369788201301620 (packedPaletteRows 2 0x1a8403402),
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    share 0x13671680543aa95244079568754a982849764a98721972031631250 (packedPaletteRows 0 0x0),
    reject 1],
    branch [
    share 0x624893198aa593022597636527486a5778563446381571701041920 (packedPaletteRows 2 0x232015840),
    share 0x4a2a91489598230698738724a565a72478654345a76573101031920 (packedPaletteRows 0 0x0),
    share 0x7524a91546370868a2983562a78197a578564368749a62301031420 (packedPaletteRows 1 0x9900),
    share 0x83692703a76952495a61a784027426811a4879537466a0135813520 (packedPaletteRows 1 0x5900),
    share 0x73a91954368702a937651948a21625a4786543a8796642501031720 (packedPaletteRows 0 0x0),
    share 0xa46839256708a42594a534187648a735756981251699713021032a0 (packedPaletteRows 0 0x0),
    share 0x6a58a7145796304739543956823514822874a6469a1861203021750 (packedPaletteRows 0 0x0),
    share 0xa7356a698412036859274328a1378a4997864134756462105017520 (packedPaletteRows 0 0x0)],
    branch [
    reject 1,
    share 0x49a16527469760427a828375a13891a83547a749386652501103420 (packedPaletteRows 0 0x0),
    share 0x685a948854406a369727125938a27976384549a13569a2101301420 (packedPaletteRows 0 0x0),
    share 0x8643719242970372a8635627a43a95785634943658169a101041820 (packedPaletteRows 1 0x5840),
    share 0x4a6277659704523791832a9465549393a847548631765820110a820 (packedPaletteRows 1 0x13840),
    share 0x6a3593a7280976456812476a83943a8413a73752941871205102560 (packedPaletteRows 0 0x0),
    share 0x345977895362a0a23856583147a5497a4861814237a471602061250 (packedPaletteRows 0 0x0),
    share 0x6935476a849012179845a869734a833726a968275a1a72501105240 (packedPaletteRows 0 0x0)],
    branch [
    reject 1,
    reject 1,
    share 0xa67538474643255a98309217129687a8794389a1364490261108a20 (packedPaletteRows 1 0x7900),
    share 0x3868260a657943537a937814932a6818506742795a6a90124412530 (packedPaletteRows 1 0xb840),
    share 0x476a476558031245929784a162a7895897341a96345a53201106320 (packedPaletteRows 1 0x11840),
    share 0xa46431535403788975602a94938a649a86255796218872171205140 (packedPaletteRows 0 0x0),
    share 0x9351872954a70667567438294825395698478436a15672101043120 (packedPaletteRows 0 0x0),
    share 0x39417a7635820935864835a97a96346a8725695a417572101026130 (packedPaletteRows 0 0x0)],
    branch [
    reject 1,
    reject 1,
    reject 1,
    share 0xa5649a75371468127892360a364582406a977198364942851305120 (packedPaletteRows 0 0x0),
    share 0x457917246045576a98a9563219528748793691a63876a8201301420 (packedPaletteRows 0 0x0),
    share 0x535476796a849685140625977936828a9145214a358471032203160 (packedPaletteRows 0 0x0),
    share 0x4437250763a994513593081638a547a984261689a24a72071168230 (packedPaletteRows 0 0x0)],
    branch [
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    share 0x34274226830a76a89a3728958519747865439a65471a81501031620 (packedPaletteRows 1 0xd840),
    share 0x636341a878098a37550423694579a3498a16a915728971072264130 (packedPaletteRows 0 0x0),
    share 0x1574a24835705a29639867a48713496982757841965642301051230 (packedPaletteRows 0 0x0),
    share 0x813a6936240a7639873a84958194374578a69812756645201051230 (packedPaletteRows 0 0x0)],
    branch [
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    share 0x6356948a53405142740659a89a785241a896a781692871032236150 (packedPaletteRows 0 0x0),
    share 0x4696a743758984a735183029183a5639405295214a6a72071621480 (packedPaletteRows 0 0x0)],
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    branch [
    ],
    branch [
    ],
    branch [
    ],
    reject 1]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify4116 : Classical.choose (branch_form_goal 1 5 [2180, 4116]) :=
  from_hybrid_multiple_tree 1 5 [2180, 4116] tree4116 (by decide +kernel)

private def tree4144 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    reject 7,
    reject 7,
    branch [
    share 0x765084a9374942152973635890a756906285748a674542311106230 (packedPaletteRows 2 0x234015900),
    share 0x3089a7634274720946a86a5801382a6904853754367a91521153420 (packedPaletteRows 2 0x23800f280),
    share 0x472036a7a62a41588a4993524018970675846541397873211903620 (packedPaletteRows 1 0xb402),
    share 0x862745a6302a843779846931503a26958063744789a035121195820 (packedPaletteRows 2 0x132015500),
    share 0x85633596725709244a1891786332a97489a66a173549a0121806520 (packedPaletteRows 1 0x15402),
    share 0x732a4582a894176372645a3019659570648357134a9a48211095720 (packedPaletteRows 1 0x7c00),
    share 0x5037287259425614688a974078a98504793649a1386943121603520 (packedPaletteRows 0 0x0),
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    share 0x43146908662347a7825920a87a19958a046381534a7672531051420 (packedPaletteRows 0 0x0),
    share 0x03548689354a1724756593a875a476029a433a89627472611103250 (packedPaletteRows 0 0x0),
    reject 1],
    branch [
    share 0x465579217a728341a938894a30316745329758486a7830216056210 (packedPaletteRows 0 0x0),
    share 0x853074a99a3682142356a04375683997620485458a6657211107230 (packedPaletteRows 0 0x0),
    share 0x69aa943543207551a88207694629730762894a1486a751231804130 (packedPaletteRows 0 0x0),
    share 0x37a9658a4656041393758529a742839a329a4767483870211102650 (packedPaletteRows 1 0x15c00),
    share 0xa03886945a67a53886749401727a39967205841954a741231201630 (packedPaletteRows 0 0x0),
    share 0x8432a59653a21479366854a33617899082657414859540211a08230 (packedPaletteRows 1 0xd408),
    share 0x74698535857034a498297a61613279a0862745864a59a1231206830 (packedPaletteRows 4 0x4e002e10128101404),
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    share 0x57640825093016437298765a462a7979a38605a8974862311145320 (packedPaletteRows 0 0x0),
    share 0x68043aa9594716286770354247295a75640a939578a852311103620 (packedPaletteRows 0 0x0),
    share 0x5a083295652a178461913704476a8974950a636798a861322043510 (packedPaletteRows 0 0x0),
    reject 1],
    branch [
    share 0x36458276a40a829357a67203959317709563a43a518854211104620 (packedPaletteRows 3 0x37002b0813204),
    share 0x5318a4a169975431469a972540856a2765847932586680213072310 (packedPaletteRows 2 0x2b4009240),
    share 0x635728194a724971a6a90356632a905683744a65318a90821875120 (packedPaletteRows 3 0x1f0016408f202),
    share 0x8a4375913909726a2a36a5420387a19680547318749376211048620 (packedPaletteRows 3 0x2700172015404),
    share 0x86124601a77598303a79925a64569172658438954a75a0213482310 (packedPaletteRows 4 0x4c803e1026880d402),
    share 0x31a6789a82421738699650437928907564836534a97870521435120 (packedPaletteRows 2 0x2b8003402),
    share 0x36a2870554392793a8924538486a78a90563456391a850211146720 (packedPaletteRows 1 0xdc00),
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    share 0x58690573a7418038a6a9245314967256940846a1978862311025730 (packedPaletteRows 0 0x0),
    share 0x0568837a572064a972a6248945187349a806497a613862311103720 (packedPaletteRows 0 0x0),
    share 0x076943a85a86143a5745072394a776920485425869a852311102630 (packedPaletteRows 0 0x0),
    reject 1],
    branch [
    share 0x5a4439502979233a68681a356172a490586473786a43a1021671920 (packedPaletteRows 2 0x2a808f208),
    share 0x5a17298a98821474627430658397165678944653798642013053210 (packedPaletteRows 4 0xae001d022a8053208),
    share 0xa033826745790854a792a364a2867894a6034765318859211103720 (packedPaletteRows 1 0xd202),
    share 0x38756a326a4289968391347a7a91259570648347935a81021051620 (packedPaletteRows 3 0x364022810b404),
    share 0x527849316915289a743840a971563a4a75688a62745643012053210 (packedPaletteRows 2 0x272015402),
    share 0x4873725846507462a7620953a3810396a4876941387385211109420 (packedPaletteRows 1 0x13402),
    share 0x8196a6252471a9573748a048a265908764537513896570321348120 (packedPaletteRows 0 0x0),
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    share 0x639452455134a87362197827681a89a37405487a963371052062410 (packedPaletteRows 0 0x0),
    share 0x48567295a0985347930184924315018a36578a79326351622601a40 (packedPaletteRows 0 0x0),
    reject 1],
    branch [
    share 0x79a3524432368a07763a201a94a1895267548347693690151581720 (packedPaletteRows 1 0x11440),
    share 0x872394a60235192aa184a9058637989586037487543a45121637120 (packedPaletteRows 2 0x1f8001480),
    share 0x5382495a24913571a3a6309884976290867453567a4430121a86120 (packedPaletteRows 0 0x0),
    share 0xa4853145649a73762a6298408a19629086547367813792511308520 (packedPaletteRows 2 0x128101404),
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    share 0xa314569045561912a862387089a36767803942873a9372451024150 (packedPaletteRows 0 0x0),
    share 0x6453405893170aa179629a487856328769520a9a647572131026130 (packedPaletteRows 0 0x0),
    reject 1],
    branch [
    share 0x59839146528a09246a574368a1328a97a5690446357461721703520 (packedPaletteRows 2 0x2b0801440),
    share 0x762951289708439234766a0845865708657457643a9941321501320 (packedPaletteRows 1 0x9440),
    share 0x87637924274365891695148a618a920685741a583969a0321407320 (packedPaletteRows 2 0x1e810f402),
    share 0x2483425936a298386551432095a147675483571a3498a6071071620 (packedPaletteRows 1 0x15440),
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    share 0x077463932116788a24890465a43179a80736962a5474a2519503210 (packedPaletteRows 0 0x0),
    share 0x84631964532640a58751a9871735a959a428497a583372061021460 (packedPaletteRows 0 0x0),
    reject 1],
    branch [
    share 0x40857345a66a921823699705246947957804634973a768211105820 (packedPaletteRows 2 0x2b0815480),
    share 0x9a645327463809725a69a20856938a7a53966879314538411104720 (packedPaletteRows 3 0x5520028815402),
    share 0x456239572497264968701853a69868a745939174356850121301420 (packedPaletteRows 0 0x0),
    share 0x64a848a5891624396720376a218379530a86a641375932511705420 (packedPaletteRows 1 0x9404),
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    share 0x538467506396a42a855819a049859a2086476174932472131021650 (packedPaletteRows 0 0x0),
    share 0x5469a06583a649795a52183083476370529a918372a372141021640 (packedPaletteRows 0 0x0),
    reject 1],
    branch [
    share 0x84693723a02164581678a95372549a907584639a754a41021389120 (packedPaletteRows 1 0xdc00),
    share 0x94823a772670343a5949165831948268973a678935a8a0121506720 (packedPaletteRows 1 0x9402),
    share 0x4a56981724208663788702594591035679489174356672311904320 (packedPaletteRows 4 0x5e0055202a8095402),
    share 0x32597144293a623748a2505a192490658473a3586194a8611705620 (packedPaletteRows 1 0x1404),
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    share 0x834163486a79715a56390295a764a29856736953718572041023140 (packedPaletteRows 0 0x0),
    reject 1],
    branch [
    share 0x628a387845593026a26959312721497a9487a675346940141601820 (packedPaletteRows 1 0x7900),
    share 0x96784197525203a63a7838629153483985760a763456a2141409720 (packedPaletteRows 2 0x23200b840),
    share 0x3798564a40a815a63249a270782a699570648337846062511197520 (packedPaletteRows 1 0x11900),
    share 0x3a48697a457216532723908a768429986504734a936670511138520 (packedPaletteRows 1 0x11900),
    share 0x5894364047326a682762a539895a2195670483a1584a30711195720 (packedPaletteRows 0 0x0),
    share 0x136947aa935987851652704676835a54260789a5819672431024130 (packedPaletteRows 0 0x0),
    share 0x8465407573289a638953716091a68439206587a7259672141031240 (packedPaletteRows 0 0x0),
    share 0x6134268494078598a75306918795a60a572683692a7572341103240 (packedPaletteRows 0 0x0)],
    branch [
    reject 1,
    share 0x5429a587644695327a69783250918737a4968a74316692011108420 (packedPaletteRows 1 0x15900),
    share 0x839542174576a25469503968a723899748a596783544a1021803120 (packedPaletteRows 0 0x0),
    share 0x5870a321817346657a2a984079a18559a8723486795642413052310 (packedPaletteRows 1 0x15900),
    share 0x5347274649a7822839263450259a81853a94875136aa69011105720 (packedPaletteRows 0 0x0),
    share 0x341087241967188a96a96405a543792a07869a36247872513053210 (packedPaletteRows 0 0x0),
    share 0x13693842045813a47657980662a4796079a878169a2472531052130 (packedPaletteRows 0 0x0),
    share 0x6754289aa483167983357640368957a39284534a729472011105260 (packedPaletteRows 0 0x0)],
    branch [
    reject 1,
    reject 1,
    share 0x8a4654a7699025517272594a78a3906374855971386a31231806120 (packedPaletteRows 1 0xd900),
    share 0x529a64184a3682635a45a2309751987054638153697637211097820 (packedPaletteRows 0 0x0),
    share 0x943897646705422a79a872535a814985a3078761394a63211108920 (packedPaletteRows 0 0x0),
    share 0x03614586948375a19756023a7a8974a602838193247372541206150 (packedPaletteRows 0 0x0),
    share 0x135618520497a67a8964390223a8389054a69a65318672451043120 (packedPaletteRows 0 0x0),
    share 0x5849247393601a59626a73584a8558472a03a385972372611104960 (packedPaletteRows 0 0x0)],
    branch [
    reject 1,
    reject 1,
    reject 1,
    share 0x4822576390429a3762480a64918795806473867a51907a511198520 (packedPaletteRows 0 0x0),
    share 0x357a972561244a1940876357348a634587a94a16375a88021605120 (packedPaletteRows 0 0x0),
    share 0x836694285417945a4a739635a468905a2687a728395572011103240 (packedPaletteRows 0 0x0),
    share 0x483574a9576246a760843193a1587632a894a829647672051103250 (packedPaletteRows 0 0x0)],
    branch [
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    share 0x724a2425379a69759a0426a968719856047367a1948365811108520 (packedPaletteRows 0 0x0),
    share 0x43554092961773a56543a86a873598a206747628439372011164250 (packedPaletteRows 0 0x0),
    share 0x7a7942438506463746283a65814980367592a397815392011152740 (packedPaletteRows 0 0x0),
    share 0x55369764928a58a663a0577a6195a47209834837219872011143260 (packedPaletteRows 0 0x0)],
    branch [
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    share 0xa34655796510278a50648a3489674932867a682a439872011134250 (packedPaletteRows 0 0x0),
    share 0x64a70943928637545187309816a55749a823a431579372061521460 (packedPaletteRows 0 0x0)],
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    branch [
    ],
    branch [
    ],
    branch [
    ],
    reject 1]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify4144 : Classical.choose (branch_form_goal 1 5 [2180, 4144]) :=
  from_hybrid_multiple_tree 1 5 [2180, 4144] tree4144 (by decide +kernel)

private def tree4240 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    branch [
    share 0x7494208372a83945764251260aa21356675384a98748601915a1720 (packedPaletteRows 0 0x0),
    share 0xa79462087371a455417250932a653895680374a5698082141396120 (packedPaletteRows 1 0x7840),
    share 0x3a9a680044763923594752a1728a519567048349853052161138920 (packedPaletteRows 1 0xb404),
    share 0x546843983927a872563546197a6295905863749748a370121104820 (packedPaletteRows 2 0x1b8015408),
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    share 0x83a46534527903a286516a3467948a0687419591a68471272015230 (packedPaletteRows 0 0x0),
    share 0x363179885720652a649534a89a48130869471545a96641272051230 (packedPaletteRows 0 0x0),
    reject 1],
    branch [
    share 0x2473839265984a77a52951860486714392687557829641031051230 (packedPaletteRows 2 0x270815420),
    share 0x781537134a6928026847a576394985a64587529a674643012051230 (packedPaletteRows 3 0x4700268811402),
    share 0x67a7823583465093463427a541963796871a28a9416a51502012830 (packedPaletteRows 1 0xf402),
    share 0x79639843981644a12842730667852956738484516393a2051075120 (packedPaletteRows 1 0x13420),
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    share 0x945367a862497a59235683018a74953187966128a37371042016240 (packedPaletteRows 0 0x0),
    share 0x16a93275748267348998670a951483a5924787914a5642031051230 (packedPaletteRows 0 0x0),
    reject 1],
    branch [
    share 0x3a84a704a7623484582953190a623990685374137a6075121951820 (packedPaletteRows 3 0x47001b0815404),
    share 0x4723769948950a2a462581a47335640538673a187659a2101831240 (packedPaletteRows 2 0x16880f420),
    share 0x85736958462490aa89a20431672890675384438a519092171137520 (packedPaletteRows 2 0x178007402),
    share 0x862a9167234a91597659802a87a5905873645a13867a60231358120 (packedPaletteRows 0 0x0),
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    share 0x5a6937823956748a25412a8737a47640395834156a9852101041620 (packedPaletteRows 0 0x0),
    share 0x84326979564086a974671435356a753928a451a8279472101051260 (packedPaletteRows 0 0x0),
    reject 1],
    branch [
    share 0x8392364250a139456948a02364958790875463a83654612717a8120 (packedPaletteRows 1 0x15840),
    share 0x36276a28348950a3474068358593614576929784561a50121192730 (packedPaletteRows 2 0x16810f402),
    share 0x702497a46a36825a27a8350936896908754a9574316855121104720 (packedPaletteRows 1 0x7840),
    share 0x746459aa52318136a2964565842790675483a813967530231709120 (packedPaletteRows 1 0x9402),
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    share 0xa49369a37520875658436a5168473614987a4287a31671202014250 (packedPaletteRows 0 0x0),
    share 0xa36178a6453a946756842917596852980a748945371472301021360 (packedPaletteRows 0 0x0),
    reject 1],
    branch [
    share 0x8274a129834956a5822309645837a290768354546a8491071637120 (packedPaletteRows 1 0x15420),
    share 0x48395a746208556297a9347192418a569a87a758316780321104520 (packedPaletteRows 1 0xd420),
    share 0x2598379424658487256104292879906573846a41937871031361520 (packedPaletteRows 2 0x17800b402),
    share 0x568249aa4910652834782a7256989087546387913a5461301357120 (packedPaletteRows 2 0xa810d402),
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    share 0x63527a94927546986154877538469786510a28a3519871032013240 (packedPaletteRows 0 0x0),
    reject 1],
    branch [
    share 0x76991821838756a4235653740869a7326a179853746830124409120 (packedPaletteRows 0 0x0),
    share 0x49aa5388607492a8729561473a317696705384a6985685121041920 (packedPaletteRows 1 0xf840),
    share 0x86754128a7930646753a4928641a2897805463586a1a52301931720 (packedPaletteRows 1 0x9900),
    share 0x24567a9628a14518299203563968a2957063847483a860171357120 (packedPaletteRows 0 0x0),
    share 0x2369892571328329155a069768547a96750483576437a0141436120 (packedPaletteRows 0 0x0),
    share 0x69aa6752759085328a5143677a61344032769849638932101841250 (packedPaletteRows 0 0x0),
    share 0x545297363984a36178a87654436a9771480935a3419871202052160 (packedPaletteRows 0 0x0),
    share 0x385966754327a67534648102719a863540897284395a72191021360 (packedPaletteRows 0 0x0)],
    branch [
    reject 1,
    share 0x5677124498352062a3878163a459a78a9654a986147643102051230 (packedPaletteRows 0 0x0),
    share 0x84a73286596021464853967aa935788a374665193a8391021705120 (packedPaletteRows 1 0xf900),
    share 0x47a3892a526a323167927405a58724857463763145a631081408120 (packedPaletteRows 0 0x0),
    share 0x72856058a74266a748941a02a5982367538448a3796561031391720 (packedPaletteRows 0 0x0),
    share 0x6365490830536258695492719a47581893a6371a428871702214350 (packedPaletteRows 0 0x0),
    share 0x9358a67347908a236964135885673aa965717185a29571402041230 (packedPaletteRows 0 0x0),
    share 0x6a34289746851591645a49076257a951a86397a8632871032302140 (packedPaletteRows 0 0x0)],
    branch [
    reject 1,
    reject 1,
    share 0x365a9325692087491748351a26858904657a51483a6684121703920 (packedPaletteRows 1 0x15900),
    share 0x798451a69342784162a2096787a5976083546a73418a60231389120 (packedPaletteRows 1 0x9900),
    share 0x47a91a9182437a856264025798569567038481756a9650231349120 (packedPaletteRows 0 0x0),
    share 0x8457314683607379646a29589a5845389a729275341572101021360 (packedPaletteRows 0 0x0),
    share 0xa3594877462095738665a13417a83285a974149a258472601031260 (packedPaletteRows 0 0x0),
    share 0x5945394a3870646a756a91424679576a29386128a57372101021540 (packedPaletteRows 0 0x0)],
    branch [
    reject 1,
    reject 1,
    reject 1,
    share 0x4275691a03842836a46297754a86965074836798415a80231375120 (packedPaletteRows 1 0xb900),
    share 0x268733949521a2874a0235a4592798650473714a586530181746120 (packedPaletteRows 0 0x0),
    share 0x83674157954a096556298a54a3866a8097429238417472131023150 (packedPaletteRows 0 0x0),
    share 0x74514a76352a939468a74546935832680a97a915873572801061240 (packedPaletteRows 0 0x0),
    branch [
    ]],
    branch [
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    share 0x346a4637964458272375897a932598570364871953a59120108a120 (packedPaletteRows 0 0x0),
    share 0xa36649342981795a502138657821485a736984a7659572071106420 (packedPaletteRows 0 0x0),
    share 0x6935a984a21279865671945814a740563a89842756a671032305210 (packedPaletteRows 0 0x0)],
    branch [
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    share 0x535618446794a926401823297513368907546734589971072235610 (packedPaletteRows 0 0x0),
    share 0x642a54382902713459467874958a65781903a687951571032316240 (packedPaletteRows 0 0x0)],
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    branch [
    ],
    branch [
    ],
    branch [
    ],
    reject 1]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify4240 : Classical.choose (branch_form_goal 1 5 [2180, 4240]) :=
  from_hybrid_multiple_tree 1 5 [2180, 4240] tree4240 (by decide +kernel)

private def tree4354 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    branch [
    share 0x85262196557840a247a87a064239a532786354a8491641031371820 (packedPaletteRows 1 0x15810),
    share 0x25a421367a9467267538389a02592a48865473a9534981081301620 (packedPaletteRows 0 0x0),
    reject 7,
    reject 7,
    share 0x256314a492763a425734a52908931a28785364938a15a6071801720 (packedPaletteRows 0 0x0),
    share 0x346398a6275036487a45a5781965927a2a836487394472011102350 (packedPaletteRows 0 0x0),
    reject 7,
    share 0x563a5a2948653369171357940847389a9475a248612a72071102630 (packedPaletteRows 0 0x0)],
    branch [
    reject 1,
    share 0x58a960745a37482427a9234a91356195870364a9865640211135720 (packedPaletteRows 1 0x7840),
    share 0x7692a543604289a4796873421a9387987653044a739835211106520 (packedPaletteRows 0 0x0),
    share 0x249a80a2562488a417675a9412923796875304169a3450151369820 (packedPaletteRows 1 0xf810),
    share 0x7964302a2039446a1935298a17a2579786530417364038151578620 (packedPaletteRows 1 0x5840),
    share 0x546519967a32480495383845978735873a6209a2471372161021650 (packedPaletteRows 0 0x0),
    share 0x74568403891a5a173693627a04a9744230795859438372611028160 (packedPaletteRows 0 0x0),
    share 0x65a4689a395044536a846a102948760389725a12587572131021340 (packedPaletteRows 0 0x0)],
    branch [
    reject 1,
    reject 1,
    reject 9,
    share 0x58469534aa8468627931257a751a239078536476894472011301820 (packedPaletteRows 0 0x0),
    share 0x65a4729781534391873895a28476a296850473a4396472011306120 (packedPaletteRows 0 0x0),
    share 0x935629472a34934758468319a5836760a7825986a57572011106230 (packedPaletteRows 0 0x0),
    share 0x4652a78830546769355483a1537a216a37942886479372011102650 (packedPaletteRows 0 0x0)],
    reject 7,
    reject 7,
    branch [
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    share 0x6365715748203843969a48519a5871a286970319a6717243102a640 (packedPaletteRows 0 0x0),
    reject 7,
    share 0x672379517044816a825a46397a4938a4986705659a7643211052130 (packedPaletteRows 0 0x0)],
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    branch [
    ],
    reject 7,
    branch [
    ],
    reject 1]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify4354 : Classical.choose (branch_form_goal 1 5 [2180, 4354]) :=
  from_hybrid_multiple_tree 1 5 [2180, 4354] tree4354 (by decide +kernel)

private def tree4356 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    branch [
    share 0x852a85537a7942876a949641320891a37863541795a392601061720 (packedPaletteRows 0 0x0),
    share 0x47629a9433982477548aa532062a9186675384375a4a51801061720 (packedPaletteRows 1 0x7840),
    reject 7,
    reject 7,
    share 0x376821345a2692347aa165370885a9439876414a689641702051230 (packedPaletteRows 2 0x170815810),
    share 0x54659a37573186a639488324058213956491a7a8647a71202012650 (packedPaletteRows 0 0x0),
    reject 7,
    share 0x8a79934431a688931537068a94a6237547062882675642151502130 (packedPaletteRows 0 0x0)],
    branch [
    reject 1,
    share 0x639548456a894125237925a731a68767048518a9354870231106920 (packedPaletteRows 1 0x15840),
    share 0x7654a79844890126278a216539496a786405a598374691231305720 (packedPaletteRows 0 0x0),
    share 0x63a5a94878125526897913426a716968740589473a5a40231503820 (packedPaletteRows 1 0xf810),
    share 0xa295a155896741789293048a25467387046585a431746623130a120 (packedPaletteRows 0 0x0),
    share 0x359384497580673a7862105649428aa523767631598872191201340 (packedPaletteRows 0 0x0),
    share 0x836529943726a36847a4513609a789148a73297a548471502015260 (packedPaletteRows 0 0x0),
    share 0x27a472a0837565493883069147984a7896a14816925641325501230 (packedPaletteRows 0 0x0)],
    branch [
    reject 1,
    reject 1,
    reject 9,
    share 0xa8246185438a97239661725a69a8720675841a95364594031701320 (packedPaletteRows 0 0x0),
    share 0x538214379a53089a676798433567488264a99478625642101051230 (packedPaletteRows 1 0xf840),
    share 0x436462524079a6958757a68118a596a85294a591834872071104260 (packedPaletteRows 0 0x0),
    share 0x3a3731a580496748626958738a149382a947469872a642015501230 (packedPaletteRows 0 0x0)],
    reject 7,
    reject 7,
    branch [
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    share 0xa35672694163a7538987530632a957418a96298475a571402012430 (packedPaletteRows 0 0x0),
    reject 7,
    share 0x5a21857463a47a86186497038a74395982a67186425643201051230 (packedPaletteRows 0 0x0)],
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    branch [
    ],
    reject 7,
    branch [
    ],
    reject 1]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify4356 : Classical.choose (branch_form_goal 1 5 [2180, 4356]) :=
  from_hybrid_multiple_tree 1 5 [2180, 4356] tree4356 (by decide +kernel)

private theorem checked : E19OutsideMaskedGroups0.H4 := by
  apply (Classical.choose_spec (cover_form_goal 1 5 [2180] [4108, 4116, 4144, 4240, 4354, 4356])).mpr
  intro m hm ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact (Classical.choose_spec (branch_form_goal 1 5 [2180, 4108])).mp certify4108 ht
  · exact (Classical.choose_spec (branch_form_goal 1 5 [2180, 4116])).mp certify4116 ht
  · exact (Classical.choose_spec (branch_form_goal 1 5 [2180, 4144])).mp certify4144 ht
  · exact (Classical.choose_spec (branch_form_goal 1 5 [2180, 4240])).mp certify4240 ht
  · exact (Classical.choose_spec (branch_form_goal 1 5 [2180, 4354])).mp certify4354 ht
  · exact (Classical.choose_spec (branch_form_goal 1 5 [2180, 4356])).mp certify4356 ht

end E19OutsideMaskedGroups4

private theorem E19OutsideMaskedGroups0.checked : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2_H3_R1_H4_R1.H2 := E19OutsideMaskedGroups0.main E19OutsideMaskedGroups1.checked E19OutsideMaskedGroups2.checked E19OutsideMaskedGroups3.checked E19OutsideMaskedGroups4.checked

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2_H3_R1_H4_R1.H2 := E19OutsideMaskedGroups0.checked
