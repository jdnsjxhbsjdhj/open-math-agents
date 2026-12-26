import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2_H3_R1_H1_R1_H3_R1

/-! Verify a bounded group of outside-star outside-star colorings. -/

open E19OutsideBoundedCoverage E19OutsideBoundedTree
open E19OutsideHybridTree (from_hybrid_multiple_tree)

private def packedPaletteRows : Nat → Nat → List (Nat × Nat)
  | 0, _ => []
  | n+1, bits => (bits &&& 8191, (bits >>> 13) &&& 15) :: packedPaletteRows n (bits >>> 17)

private def treecertify2240_2816 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    reject 1,
    reject 1,
    shareMany (0x24aa3791303868574653068796952a690a876849a21791142201430, (packedPaletteRows 8 0x5c08548816420712098502c24160a0b012)) [(0x42319a67304588196aa5670825a72969850778419a3573214043120, (packedPaletteRows 5 0x158102a1034a026220d082)), (0xa970283144a366379553067896539865a4708495671751122201430, (packedPaletteRows 5 0x13c00ac0844808a204b050))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 15,
    shareMany (0xa83972492613376a8574a8301a356702586794159a6682451014230, (packedPaletteRows 7 0x560122811322099084c82022081084)) [(0x738651a9108797546894067526795401598463a4283451322203170, (packedPaletteRows 6 0xe9015280a85054242a1115084)), (0x5814973510567a846a460597297a840649178336248691322203150, (packedPaletteRows 6 0x2380158108a805484262407090))] [exclude, exclude, exclude, exclude, exclude, color 0x9620a243753a96274a826505816530786943a5978571481104320, color 0x57436a24502287a639a5783671a62058794a25989a41981104230, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x423765569a491758385160a7a93718682a7594a2853370124046210, (packedPaletteRows 6 0x23020542089083c809a210d102)) [(0x3147629a685785931a53408149287a67894556a4397270122054610, (packedPaletteRows 6 0x2b0203408791034482a2213090)), (0x4233a516948787563651a8037963816829759a42567570124049210, (packedPaletteRows 6 0xa840f208390154482a21030a0))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 15,
    reject 15,
    shareMany (0x493782433650518962654a09a7239805a96814864a7671123054120, (packedPaletteRows 6 0x27800f240791054821e4091110)) [(0x947038a3736a268955307698695781865927042a594a51421104230, (packedPaletteRows 4 0x8c0214880e2407108)), (0x32440639a5875972686724a09a5873751a906483a95671123054120, (packedPaletteRows 2 0x230205408))] [color 0x325483aa4059684254067898973418a3925759637961271103240, exclude, exclude, exclude, color 0xa64087425392a5785a63093751852067894a89748512361104230, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x463529a38497974a8a58207672a81361845915734a9370123051420, (packedPaletteRows 8 0xac0835401a840d4086a012c88164105120)) [(0x473a8a6858699246a254907a1572936154786937148370123051620, (packedPaletteRows 5 0xf420290854822a4051120)), (0x364429869357178358519a7075a6916a2583a278346570124046210, (packedPaletteRows 3 0x1e04124105120))] [color 0x3420363284585a476405789598a475a7203725a37a19911103240, color 0x90a3578184773a46481069345a64678098263495a625122905710, color 0x45334648a06a983757a396192a3607845285a9769701122251430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 15,
    reject 15,
    shareMany (0x423a9573069782456140988473a175a62049695a437371123065210, (packedPaletteRows 5 0x5402a9205484224111108)) [(0x4238956534a076306827a95a3698a5198367794a815671124045120, (packedPaletteRows 4 0xac0215400a810f202)), (0x41372569546072696253078a3759058a9716694a13837a124048120, (packedPaletteRows 4 0x9c0844821e4045108))] [color 0x52374631590823041689739571a967a2034a8743a764125056210, exclude, exclude, reject 15, color 0x423354aa967a56189749847517592806a875693a6701123035210, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x4237a348650496587a60395289652705796a8384697571211103420, (packedPaletteRows 4 0xac0826010a8415210)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x4231774635a9a97488569a209836a26145876a81947570213036120, (packedPaletteRows 3 0x26040a8403220)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 15,
    reject 15,
    shareMany (0x36455a948230763061978a43192795a7406878a3594271212064510, (packedPaletteRows 5 0x78103c0235021a804b240)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x72a044325a875295307869163a7862987a04a861524983911104230, (packedPaletteRows 3 0x2e041b0089280)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0x3645105873a69a4728529074273968a697840584a96471213035120 (packedPaletteRows 3 0x46042b008d420),
    share 0x3541a6752078a3498758369a96a5346972388263a94470211106250 (packedPaletteRows 2 0x16880b420),
    reject 15,
    reject 15,
    share 0x40315384297a64786297a0a7892475a0698394a8563675211103520 (packedPaletteRows 2 0x130209804),
    share 0x4251334967a93855308679675a8378a6925498a5624860211104230 (packedPaletteRows 2 0x1f0085420),
    share 0x83a245026367583a29057816892a530968749831654754711104320 (packedPaletteRows 0 0x0),
    share 0x8604573592365a9122306897378945a591780673645671214408120 (packedPaletteRows 1 0x15804),
    share 0x359866452804a34791478a394a657363127872a3856570215106240 (packedPaletteRows 0 0x0),
    reject 15,
    reject 15,
    share 0x3572968a54675678430a5996853a06a93187a738916471122203150 (packedPaletteRows 1 0x11810),
    share 0x8a7354390698a276703a585961a7027586941629854a62411104230 (packedPaletteRows 0 0x0),
    share 0x761a223a702836a587a3066358710256789491856248a4451014230 (packedPaletteRows 0 0x0),
    share 0x366284543a7589a8570692a29178943786051a57394470211156320 (packedPaletteRows 2 0x230213804),
    share 0x948714756370189460524698a52834a6509756a9827362313025140 (packedPaletteRows 0 0x0),
    reject 15,
    share 0x9724326a30275680257869861592569a30743869714a91451014320 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2240_2816 : Classical.choose (branch_form_goal 1 4 [52, 2240, 2816]) :=
  from_hybrid_multiple_tree 1 4 [52, 2240, 2816] treecertify2240_2816 (by decide +kernel)

private def treecertify2240_4108 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x43a831862a260795654739073548a94369048a45a96952511102630, (packedPaletteRows 5 0xf440892044881e24150a0)) [(0x5428a69329737065a87164907a8a185361408969a24081215542670, (packedPaletteRows 4 0x3a8025080e50130a0)), (0x539944678a2076506a79370314882a7334a26956394082115152670, (packedPaletteRows 3 0x44c01224110a0))] [exclude, exclude, color 0x51643852827067a84343065741a952759488a164a732611902830, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x6a2744396538605872a905438a7897649052785a149972311103260, (packedPaletteRows 4 0xae00360412240b0a0)) [(0x57694a23839056081a750345987a7524703148814a6492612263150, (packedPaletteRows 5 0x159007a400d08264415110)), (0x87453453a02650668925a698047671847029a8a48939a2311173260, (packedPaletteRows 3 0x3d08164209120))] [color 0x6431254135a6507948692678796845a894787a939702311023560, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x487a63921932657194872a75813a545490687586a395a0213042610, (packedPaletteRows 5 0x11c006d001e402a440d102)) [(0x6938429133a5765169878417282a9425a0684276835570713042610, (packedPaletteRows 2 0x2a9013402)), (0x908421326269738645736a04837a5679a5403589a47745811102960, (packedPaletteRows 2 0x62045082))] [exclude, share 0x472b6a532b3548456b6975a798b980476598147297203111034b0 (packedPaletteRows 5 0xda00ac8054c0224043102), exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x308576543948a69458a77a32180298674702a56a739962116102580, (packedPaletteRows 3 0x56042a8815120)) [(0x35702683a6489754897379284a04698340329aa5163962116102580, (packedPaletteRows 3 0x2f00168415300)), (0x3580a6725a783644983672431807984a402a976495a952115102680, (packedPaletteRows 2 0x2b400d900))] [exclude, exclude, color 0x60748923423976a439450678a681438756a95a625a18251102340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x394a5286732756048319204a9a93847209485784a31096115152760, (packedPaletteRows 8 0xad004640228413402a9205488224045102)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x5938a1823570a6745667804a974a95409562a629845462311103270, (packedPaletteRows 5 0x13c007c0844901e2803102)) [(0x46a03183278a094456879a54654a679867525279a83752311103240, (packedPaletteRows 6 0x1b80134106a014c90024203102)), (0x687021823a659a4456430759859a42a64780a389762742311103650, (packedPaletteRows 2 0x268803102))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x4938282676a073565473a509428479867a0354854a7591211102360, (packedPaletteRows 7 0x1f002b02134809a204d080e4811220)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0x476a3a8224860573961582039573a42349688a96731975117102650 (packedPaletteRows 3 0x5102a4815220),
    share 0x68308a424267056a78a964038539a441a3095718932371215952160 (packedPaletteRows 1 0x13810),
    share 0x5183262465a657a6939a3850771394349a788971432a90211082650 (packedPaletteRows 1 0x9810),
    share 0x80a61527654589474563946032793a767389a078935392411102860 (packedPaletteRows 1 0x15c00),
    share 0x893a461265470651479a9a32879a34763089a258937350215872610 (packedPaletteRows 2 0x13200b480),
    share 0xa827987a360708593a04a3286396546140795461237631215542180 (packedPaletteRows 3 0x4e40130209402),
    share 0x73951258a7464547638a069258a3594a9783423a987930211102450 (packedPaletteRows 2 0x230207410),
    share 0x6345978227065a68435a930785918487a3691a769328902111a2650 (packedPaletteRows 1 0x7c00),
    share 0x46527273850768a9560a759489a8546803a9a164932981211402670 (packedPaletteRows 2 0xf0207480),
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    share 0x1475436105992388a4937806596a8768a740632574aa72511026390 (packedPaletteRows 0 0x0),
    share 0x74839231465a39856a2567a09294876318704a67981a71524051320 (packedPaletteRows 0 0x0),
    share 0x031429657843a7648395a0326867926785404956a78572311109420 (packedPaletteRows 0 0x0),
    reject 1]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2240_4108 : Classical.choose (branch_form_goal 1 4 [52, 2240, 4108]) :=
  from_hybrid_multiple_tree 1 4 [52, 2240, 4108] treecertify2240_4108 (by decide +kernel)

private def treecertify2240_4162 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x42a35a6144a81357983735608913856786295497254810621074230, (packedPaletteRows 6 0x1f0205420991054482a2215108)) [(0x34174a8396226028a7487935a4651487275683a8236560151013240, (packedPaletteRows 4 0xac804d04266015108))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x40728614aa9352a578295837409637726058942497a8a5161104230, (packedPaletteRows 4 0x9c081c841a240d110)) [(0x509483a46723a22a783825974025177360589483956679161104320, (packedPaletteRows 3 0x26802b2015420)), (0x21994473873216857a2064a298a29773650894865475a6351014320, (packedPaletteRows 4 0x1e004c882a4215120))] [exclude, exclude, exclude, exclude, exclude, exclude, color 0xa958124382337a588205679a675536089a437a546742161104320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa27689537845067a945465a8893164430289754a279593121103260, (packedPaletteRows 5 0xda00ac02150802808d220)) [(0x604392a947226396a53285705a819773506894378a9874151104320, (packedPaletteRows 5 0x15900aa0454880a2405108)), (0x5a9378a2605605284974793875a184483209764873a966121143250, (packedPaletteRows 5 0x7a00aa1055010e4101104))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x40559634871360a75716098529a1688a147095832949831222a4360, (packedPaletteRows 4 0x6c803e042b0095208)) [(0x4630a57911458685a857639024987371034895a7254983122204160, (packedPaletteRows 3 0x37002b400d408)), (0x81a61074a35729645a6538904983619387206529687752541013240, (packedPaletteRows 3 0x1e010e4207108))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0x6921a5383400574a6957953486562a943146878967aa40212723150 (packedPaletteRows 2 0x1f0203220),
    shareMany (0x9463219423705367a290486752291673508694a8649875181104320, (packedPaletteRows 3 0x56042b0087220)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0x4a513632897057749a6764a831a85498204367761436a5211803250 (packedPaletteRows 3 0x4e012a8081204),
    share 0xa423736269850885404795a6536a249601437814973791212a03150 (packedPaletteRows 3 0x46042b0091280),
    share 0x4629a54350a5601958636a4987782694731485187359a0212723160 (packedPaletteRows 2 0xf0211408),
    share 0x56828491a300654a965065a39827649318047575a847a3212423160 (packedPaletteRows 2 0x270083404),
    share 0xa13962737455705814a49568968a2438041967a6937470212283150 (packedPaletteRows 3 0x3640230091420),
    share 0x5468a274730075a65075a36838592483190467931a4641212283150 (packedPaletteRows 2 0x2b2013810),
    share 0x168739422317895a3537a806a1367872560894a8564964251014230 (packedPaletteRows 1 0xd420),
    share 0xa95426736078871a539487a668a92446193057a3195570212243180 (packedPaletteRows 4 0x3c085601268403404),
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    share 0x5934418204629067a5278309a686731505a874a8654952131174230 (packedPaletteRows 0 0x0),
    share 0x4a31578992456279a3665078a126876837409578a54892131014320 (packedPaletteRows 0 0x0),
    share 0x7509232a4325967a33a98750586197820567944a986684161104230 (packedPaletteRows 0 0x0),
    share 0x4aa42509412623a8635789a08693576257089486724981531014230 (packedPaletteRows 0 0x0),
    reject 1]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2240_4162 : Classical.choose (branch_form_goal 1 4 [52, 2240, 4162]) :=
  from_hybrid_multiple_tree 1 4 [52, 2240, 4162] treecertify2240_4162 (by decide +kernel)

private def treecertify2240_4164 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x3485127197356a9a436643709879864152a48362835861021057290, (packedPaletteRows 5 0x15810aa102c88164105120)) [(0x342581792675439168565730987a9532431a868a6948a2012047150, (packedPaletteRows 3 0x3604128409408)), (0x34859173254a68967a3659307472846967158a1a638822012095140, (packedPaletteRows 5 0x9c00ac082508164103120))] [color 0x35a6282a3118747965756309447854859a3943a88112061043260, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x4590a18394723a8a276730658984652784a9a652984963611104230, (packedPaletteRows 5 0xbc007c082d080a4403102)) [(0x416a89235247365827a7356089a941a47865691a784873051014230, (packedPaletteRows 5 0x3c002c8014882a4213120)), (0x16a284693241753792a72560894178485a6993a8764a75031014320, (packedPaletteRows 3 0x46801a8411102))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x283957a21765763948a7a308a6852461248314a9532544015032170, (packedPaletteRows 7 0x470027400d4088a014c821e240f108)) [(0x6829829149556714a877a3083726a4a37529561a832a54016032140, (packedPaletteRows 3 0x3d02264413202))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    branch [
    color 0x4566a9453782371a782309439824671985aa48958312016065120,
    color 0x74862a2371985a59541780a345656948785a7426a912033064210,
    shareSome 0xb5983872a42654562076b439b7878ba3576a1b489532011103a20 (packedPaletteRows 3 0x5f00168055202) [exclude, exclude, exclude, reject 1, exclude, exclude],
    color 0x5829a7329a64845678064324a7189a785435967a9432011103520,
    color 0x45626548962533a978140a9a748179a8638725168a12075016240,
    color 0x658aa432672584659075479418a3796a51a893728532011103640,
    color 0x568a42a9568456870453997815a392786137962a7932011103250,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    share 0x6754a5932a4928b6067851a287683745975816348a23011107320 (packedPaletteRows 0 0x0),
    share 0x482b63a67a958a530974873489649728a625471a8a13021104230 (packedPaletteRows 0 0x0),
    color 0x7529a8143569a5680935754376962718a98247a18a13024601230,
    reject 1],
    share 0x24a9869236756781a355973408624593581a2735a42a31016082190 (packedPaletteRows 6 0x1380094804a103d041e5013220),
    shareMany (0x9837a692418693651a951a6408435742583627456a9381027074210, (packedPaletteRows 5 0xfa005c0845082a8211402)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0x5724a31639865793786643086529a4781a431a94237a42015052160 (packedPaletteRows 4 0x7a403d02225009220),
    share 0x742369728576588a9a8940279385643a16422194a36651015032170 (packedPaletteRows 4 0x4e005604169007210),
    share 0x654729137856853a47943920a797a8635296343a245a81018042170 (packedPaletteRows 5 0x59006c08452016840b408),
    share 0x5636728427957681a94a925068a584791a529421a374a3013032160 (packedPaletteRows 1 0x3420),
    share 0x3765175268a038547632947a834a27a283562a69453a40411102570 (packedPaletteRows 0 0x0),
    share 0x95242a1389768537aa5860376428533a562737a9642761014042180 (packedPaletteRows 3 0x4e0412810b402),
    share 0x24989426735a58a7263075891543687628a98a91524763011104230 (packedPaletteRows 2 0x2b0215402),
    share 0xa258494628957456359a0274934a8770a85231679a8831611702640 (packedPaletteRows 2 0xb8005402),
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    share 0x638594814a3495127a91607835a762674389a926573572015023410 (packedPaletteRows 0 0x0),
    share 0x54733246a1899a587652970a276493694a15a816354371023056120 (packedPaletteRows 0 0x0),
    share 0x2493568678544197575a4093578a3969a2416328a71371028016250 (packedPaletteRows 0 0x0),
    reject 1]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2240_4164 : Classical.choose (branch_form_goal 1 4 [52, 2240, 4164]) :=
  from_hybrid_multiple_tree 1 4 [52, 2240, 4164] treecertify2240_4164 (by decide +kernel)

private def treecertify2240_4226 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    share 0x346578245a09638a1576978035732948483076197a4921212064150 (packedPaletteRows 4 0x5d0056042a840b208),
    shareMany (0x30257873318a42496a871495605249691047386a978941252801350, (packedPaletteRows 4 0xac0836012a880b220)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0x35942487a502a687156a60487192836508397446a53981212304510 (packedPaletteRows 2 0x1b0095240),
    shareMany (0x30a56298378647894684a5904736827510469a513a7941212205180, (packedPaletteRows 5 0x15c003c081e012a420b208)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa4364728a302897360685a73369517725068947a469581251104230, (packedPaletteRows 4 0xac024d08128213208)) [(0x43708592645a627855a46390983a1672056894a9478891231104230, (packedPaletteRows 2 0x2b0207420))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0x3846a2159a574915967750346a9673527a836431789480212203150 (packedPaletteRows 4 0xac80450822820d408),
    share 0x537226142a04378653773065895a38a4908562a79526a1411802430 (packedPaletteRows 1 0x13404),
    share 0x364582a9735364a58167135898a74276045893976a4480212207610 (packedPaletteRows 0 0x0),
    share 0x30a55796708543849694705a46a2397639140818a73941212286150 (packedPaletteRows 1 0x15c00),
    share 0x1a8a37452316938277496a0387196a6257089469875562451014230 (packedPaletteRows 3 0x1e402a8415404),
    share 0x594932373a06682a508539671657987206589478154874211104230 (packedPaletteRows 4 0xac0856012a8813420),
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    share 0x71a83a412950629a45705378a98637519068a482976672131508230 (packedPaletteRows 0 0x0),
    share 0x49573a615208a9816270458772849668a0741579846942133305120 (packedPaletteRows 0 0x0),
    share 0x29743a8245029a8670a439575698a162057983765a8851361103240 (packedPaletteRows 0 0x0),
    share 0x29435246013787a6557a9108785916653807a467a54961322084310 (packedPaletteRows 0 0x0),
    reject 1]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2240_4226 : Classical.choose (branch_form_goal 1 4 [52, 2240, 4226]) :=
  from_hybrid_multiple_tree 1 4 [52, 2240, 4226] treecertify2240_4226 (by decide +kernel)

private def treecertify2240_4228 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    share 0x32a975647a6507586a44203958a9528364289738647791011132650 (packedPaletteRows 3 0x2604228413220),
    shareMany (0x759834608a6058a34592546a3772546273984a92638381011172950, (packedPaletteRows 4 0x9e001604224413202)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0xa4756329a37506364a728a696321949074851987435940211152760 (packedPaletteRows 3 0x2e80164411202),
    shareMany (0x7532a46089605793636249a89a6823241397a182347481015752160, (packedPaletteRows 4 0x5e002d02168051202)) [(0x8352769aa96058463a32046796427327139851372487a1015852160, (packedPaletteRows 1 0x9208))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0x684292746a03936a273506893a5978a97826a285174581451104230 (packedPaletteRows 3 0x3e04228401210),
    share 0x267a3617247085546a904859a6a594635a029798342981813302160 (packedPaletteRows 3 0x1e40130209420),
    share 0xa94839748660757a9150512a78563472589a86a2934561413302910 (packedPaletteRows 1 0x7900),
    share 0x748325790665709a437a263836289423a497a9514378905111a2560 (packedPaletteRows 1 0x9c00),
    share 0x62387a4092806583a426a9379a3654714298a591438341015782160 (packedPaletteRows 2 0xa8105402),
    share 0x29464937a556789a4582409717852370328486217433a0611182650 (packedPaletteRows 3 0x2e04268113402),
    share 0x69825a3750867498a095324721a7937203963719246a44811602850 (packedPaletteRows 1 0x3408),
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    share 0x43957423a65186287a56a09787293a651894a945738371023014520 (packedPaletteRows 0 0x0),
    share 0x7334426a489a8967365218702a5986618357a576439971024051320 (packedPaletteRows 0 0x0),
    share 0x53942784815a4768575630943a9576642398298637a671021013250 (packedPaletteRows 0 0x0),
    reject 1]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2240_4228 : Classical.choose (branch_form_goal 1 4 [52, 2240, 4228]) :=
  from_hybrid_multiple_tree 1 4 [52, 2240, 4228] treecertify2240_4228 (by decide +kernel)

private def treecertify2240_4256 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x78264832a95607456a9075483589740a9348267a693461211103250, (packedPaletteRows 4 0x9c083e0126808d210)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0xa8702827a94965546963a47016394840862774513a8653211103290 (packedPaletteRows 2 0x27020b202),
    reject 15,
    reject 15,
    shareMany (0x6341526706789a5a759386983a54831097527a41392590214243160, (packedPaletteRows 4 0x4e005604230089202)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0x489798326a6097465732045aa7518402a863595a9285a3211103670 (packedPaletteRows 2 0x130091440),
    share 0x693218236a8097456a984576378a547a435675694235a0211103280 (packedPaletteRows 1 0x13408),
    reject 15,
    reject 15,
    share 0x37651723a898564684759a539a769a046328a829653890211103270 (packedPaletteRows 1 0x9410),
    share 0x98674356490a45603742a661a837320897545a374287a1211203560 (packedPaletteRows 4 0x8e004e04228815402),
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    share 0x095764386141a58497643a80876253507a642a914859a1322207130 (packedPaletteRows 0 0x0),
    reject 15,
    share 0x7a6943854608546089a51721897553017a9493724a6a41322201380 (packedPaletteRows 0 0x0),
    share 0x645782a54093564097814a294a789a1068738279153a81322301540 (packedPaletteRows 0 0x0),
    reject 1]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2240_4256 : Classical.choose (branch_form_goal 1 4 [52, 2240, 4256]) :=
  from_hybrid_multiple_tree 1 4 [52, 2240, 4256] treecertify2240_4256 (by decide +kernel)

private def treecertify2240_4354 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    share 0x61985475627056473a83a26098a51943738a9289745940211a32760 (packedPaletteRows 1 0x7810),
    share 0x8a7952a49603575476372049585384638042a768793942111102650 (packedPaletteRows 6 0x2b8007804aa401d102a8415410),
    share 0x67297a449780565839a43829941263251a03785284aa80116652790 (packedPaletteRows 1 0xf420),
    share 0x3678a439a28069384042a567451673a980735217849755211902860 (packedPaletteRows 2 0x1b8007810),
    share 0x69427a87248437928580639a25a6394567903835674890111156720 (packedPaletteRows 1 0x15804),
    share 0x72543a84480267a5209374568956a7520678936275a9a3111103240 (packedPaletteRows 0 0x0),
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    share 0x845359837402a66197a7652098a6735431a078a6893472114023150 (packedPaletteRows 0 0x0),
    share 0x045a6836577389469a8964a0372596892073a1a4257952115102860 (packedPaletteRows 0 0x0),
    share 0x567341a2025187a65a540986486a9762085793976a39a3241103240 (packedPaletteRows 0 0x0),
    reject 1]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2240_4354 : Classical.choose (branch_form_goal 1 4 [52, 2240, 4354]) :=
  from_hybrid_multiple_tree 1 4 [52, 2240, 4354] treecertify2240_4354 (by decide +kernel)

private def treecertify2240_4356 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    share 0x9526861389608579345451a2071a7943735a9273649a32018472610 (packedPaletteRows 3 0x260422900b408),
    share 0x235a9726a77056948a5a724508839486349a8164239431011982670 (packedPaletteRows 4 0x5e001d200e8407410),
    share 0x76859a3240507685a47a32683261842783951927a35a44011152760 (packedPaletteRows 3 0x37001a8413402),
    share 0x587396a4a770859462439706a2639421439864215383a1015582170 (packedPaletteRows 1 0x11c00),
    share 0x718546a49753546733a0298482956a9785636a18275960211302740 (packedPaletteRows 3 0x1e04068115402),
    share 0x4568714a706883567298304519a283542697621a347a30311752680 (packedPaletteRows 3 0x160416810b402),
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    share 0x947356a476825338195a4830639784652a915184976172017026530 (packedPaletteRows 0 0x0),
    share 0xa348597a813739625456938075493a627458248a697571021014230 (packedPaletteRows 0 0x0),
    reject 1]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2240_4356 : Classical.choose (branch_form_goal 1 4 [52, 2240, 4356]) :=
  from_hybrid_multiple_tree 1 4 [52, 2240, 4356] treecertify2240_4356 (by decide +kernel)

private def treecertify2240_4384 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    share 0x3826549a609078a85083a2465941836473095216749192711532780 (packedPaletteRows 1 0x9804),
    share 0x845a982a73508734972a9046297a646142959216835340118652170 (packedPaletteRows 2 0x1f0209402),
    reject 15,
    reject 15,
    share 0xa4765135825767973249061982a329056384931a648380811a42570 (packedPaletteRows 3 0x27002b0205804),
    share 0x31482a766059964475032878245306248a7927a6349a99511302650 (packedPaletteRows 3 0x1e01068103402),
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    share 0x5463694079832aa75952a0674683a5158409a815394372113024160 (packedPaletteRows 0 0x0),
    reject 15,
    share 0x7354a864427993504586a358673aa61509826a18752372117026140 (packedPaletteRows 0 0x0),
    reject 1]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2240_4384 : Classical.choose (branch_form_goal 1 4 [52, 2240, 4384]) :=
  from_hybrid_multiple_tree 1 4 [52, 2240, 4384] treecertify2240_4384 (by decide +kernel)

private def treecertify2240_4416 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    share 0x6a4575a328307826508734a619637552078694619759a4211104230 (packedPaletteRows 4 0x8c0845082a8115404),
    share 0xa423578780576a94559042368651a373a48919a3248382011192750 (packedPaletteRows 4 0x4e004e04128113402),
    reject 15,
    reject 15,
    share 0x274691252857a43630479836187445903a62185a432a89011362570 (packedPaletteRows 2 0x1f8011402),
    share 0x37598a338082a96046759a598173620578941426a78974211104230 (packedPaletteRows 3 0x1e041b008f420),
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    share 0x931465a678438a59375623093874a21679855291478472014026130 (packedPaletteRows 0 0x0),
    reject 15,
    share 0x636729a518a5437852790424a8693496a85778953a6471021016320 (packedPaletteRows 0 0x0),
    reject 1]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2240_4416 : Classical.choose (branch_form_goal 1 4 [52, 2240, 4416]) :=
  from_hybrid_multiple_tree 1 4 [52, 2240, 4416] treecertify2240_4416 (by decide +kernel)

private def treecertify2240_4610 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    share 0x6a374819488670135a6392a6055762a354329859348a80217952160 (packedPaletteRows 1 0x9900),
    share 0x52318796849083765430736a54729686905273567a9394211102840 (packedPaletteRows 1 0x15804),
    share 0x38a64977658560a495353149978a234612307532a47572118082690 (packedPaletteRows 0 0x0),
    share 0x634329a706869084a9a205371857930873625aa1548a55211182690 (packedPaletteRows 1 0x13810),
    share 0x4137829094262a856a68743096a381827605944a2896a3171014230 (packedPaletteRows 1 0xb810),
    share 0xa796217279609683a260384585a46343a057892a849583111492760 (packedPaletteRows 2 0x2b0209804),
    share 0x568493268950947a8025a347214873a9832065369486a7111052970 (packedPaletteRows 0 0x0),
    share 0x546a3150738a467924a452a08796874387950a38629672116025140 (packedPaletteRows 0 0x0),
    share 0x135046185aa8375a29447a903795647628305a98723972611026840 (packedPaletteRows 0 0x0),
    share 0x4345372806a4a721986a90426978a3951670848a597372113065120 (packedPaletteRows 0 0x0),
    share 0x523a6549094146873760a51897146a8430976558a79671322205310 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2240_4610 : Classical.choose (branch_form_goal 1 4 [52, 2240, 4610]) :=
  from_hybrid_multiple_tree 1 4 [52, 2240, 4610] treecertify2240_4610 (by decide +kernel)

private def treecertify2240_4612 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    reject 1,
    reject 17,
    share 0x4971a85354576073a68823099482635a49878239a47a36011172560 (packedPaletteRows 0 0x0),
    share 0x48a7263a0787608a523a49855928645412976215937971016542180 (packedPaletteRows 1 0x7810),
    share 0xa7512a47627545a6958390469168544970828419a32690311832750 (packedPaletteRows 2 0xb2015810),
    share 0x6951a32858608695392034574519238274962178946377011462850 (packedPaletteRows 1 0x15900),
    share 0x7a483265507647a53a24609862914353a8971582a47899011172560 (packedPaletteRows 1 0x7810),
    share 0x7351456a636928928a50437558a2976a784334792a8872011103650 (packedPaletteRows 0 0x0),
    share 0x43465928a8638a7936503a4935a1676785241924a58572011104230 (packedPaletteRows 0 0x0),
    share 0x5137a84636727348a64085395a34986592a79826547472011105230 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2240_4612 : Classical.choose (branch_form_goal 1 4 [52, 2240, 4612]) :=
  from_hybrid_multiple_tree 1 4 [52, 2240, 4612] treecertify2240_4612 (by decide +kernel)

private def treecertify2240_4640 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    share 0xa5896274726568962a0487149a63293405877951a43840311132560 (packedPaletteRows 1 0x15804),
    share 0x2397a230956098a3704128615473046a9378a825946584115762910 (packedPaletteRows 1 0x5804),
    share 0x286499a709584a6470238673a124a560247912465396a5811102580 (packedPaletteRows 1 0x7804),
    share 0x935341aa470798a6886035927542368675a9568924a472114205130 (packedPaletteRows 0 0x0),
    reject 15,
    share 0x83523069471647aa45698059783a761a05843a45197671223045120 (packedPaletteRows 0 0x0),
    share 0x5437173908795a8a6038452a8563549061a78642517971622204130 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2240_4640 : Classical.choose (branch_form_goal 1 4 [52, 2240, 4640]) :=
  from_hybrid_multiple_tree 1 4 [52, 2240, 4640] treecertify2240_4640 (by decide +kernel)

private def treecertify2240_4672 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    share 0x1398524713578a37256089981625386590746937584a74261014320 (packedPaletteRows 0 0x0),
    share 0x46a7374530a786363875093a489605964a87512a874892121014230 (packedPaletteRows 0 0x0),
    share 0x5366428463432795a750418938a751a59786892a176a71023106240 (packedPaletteRows 0 0x0),
    reject 15,
    share 0x834a39465871a48a69875446923a350761982719a63671022203140 (packedPaletteRows 0 0x0),
    share 0x863a4239729238a82570695127867a8650343659784a64151014320 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2240_4672 : Classical.choose (branch_form_goal 1 4 [52, 2240, 4672]) :=
  from_hybrid_multiple_tree 1 4 [52, 2240, 4672] treecertify2240_4672 (by decide +kernel)

private def treecertify2240_4736 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    share 0x46583958763784663419707392a4872403969567432a91215052810 (packedPaletteRows 0 0x0),
    share 0x9681a29703263a58965437085173695608747814259a92411054230 (packedPaletteRows 0 0x0),
    reject 15,
    share 0x7342a635989a763450398684631a26980475582791a671021154230 (packedPaletteRows 0 0x0),
    share 0x693a7540967624a847a23532159765930784a358419571021413620 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2240_4736 : Classical.choose (branch_form_goal 1 4 [52, 2240, 4736]) :=
  from_hybrid_multiple_tree 1 4 [52, 2240, 4736] treecertify2240_4736 (by decide +kernel)

private def treecertify2240_4864 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    share 0x5346247698236a973756a490a93186058a741479253372011154260 (packedPaletteRows 0 0x0),
    reject 15,
    share 0xa9a348763093267a6297088972610376859468139a4581421014320 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2240_4864 : Classical.choose (branch_form_goal 1 4 [52, 2240, 4864]) :=
  from_hybrid_multiple_tree 1 4 [52, 2240, 4864] treecertify2240_4864 (by decide +kernel)

private def treecertify2240_6148 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    ]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2240_6148 : Classical.choose (branch_form_goal 1 4 [52, 2240, 6148]) :=
  from_hybrid_multiple_tree 1 4 [52, 2240, 6148] treecertify2240_6148 (by decide +kernel)

private def treecertify2240_6400 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    ]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2240_6400 : Classical.choose (branch_form_goal 1 4 [52, 2240, 6400]) :=
  from_hybrid_multiple_tree 1 4 [52, 2240, 6400] treecertify2240_6400 (by decide +kernel)

private def treecertify2240_6656 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    ]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2240_6656 : Classical.choose (branch_form_goal 1 4 [52, 2240, 6656]) :=
  from_hybrid_multiple_tree 1 4 [52, 2240, 6656] treecertify2240_6656 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2240 : Classical.choose (branch_form_goal 1 5 [52, 2240]) := by
  apply from_cover_form_goal 1 4 [52, 2240] [2816, 4108, 4162, 4164, 4226, 4228, 4256, 4354, 4356, 4384, 4416, 4610, 4612, 4640, 4672, 4736, 4864, 6148, 6400, 6656] [1, 1, 4, 4, 0, 2, 2, 2, 0, 16, 0, 0, 16, 16, 0, 0, 16, 16, 0, 0, 0, 16, 16, 0, 0, 0, 0, 16, 16, 0, 0, 0, 0, 2, 2, 2, 2, 2, 2, 2, 2, 0, 16, 0, 0, 2]
  · decide +kernel
  · apply (Classical.choose_spec (cover_form_goal 1 4 [52, 2240] [2816, 4108, 4162, 4164, 4226, 4228, 4256, 4354, 4356, 4384, 4416, 4610, 4612, 4640, 4672, 4736, 4864, 6148, 6400, 6656])).mpr
    intro m hm ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (Classical.choose_spec (branch_form_goal 1 4 [52, 2240, 2816])).mp certify2240_2816 ht
    · exact (Classical.choose_spec (branch_form_goal 1 4 [52, 2240, 4108])).mp certify2240_4108 ht
    · exact (Classical.choose_spec (branch_form_goal 1 4 [52, 2240, 4162])).mp certify2240_4162 ht
    · exact (Classical.choose_spec (branch_form_goal 1 4 [52, 2240, 4164])).mp certify2240_4164 ht
    · exact (Classical.choose_spec (branch_form_goal 1 4 [52, 2240, 4226])).mp certify2240_4226 ht
    · exact (Classical.choose_spec (branch_form_goal 1 4 [52, 2240, 4228])).mp certify2240_4228 ht
    · exact (Classical.choose_spec (branch_form_goal 1 4 [52, 2240, 4256])).mp certify2240_4256 ht
    · exact (Classical.choose_spec (branch_form_goal 1 4 [52, 2240, 4354])).mp certify2240_4354 ht
    · exact (Classical.choose_spec (branch_form_goal 1 4 [52, 2240, 4356])).mp certify2240_4356 ht
    · exact (Classical.choose_spec (branch_form_goal 1 4 [52, 2240, 4384])).mp certify2240_4384 ht
    · exact (Classical.choose_spec (branch_form_goal 1 4 [52, 2240, 4416])).mp certify2240_4416 ht
    · exact (Classical.choose_spec (branch_form_goal 1 4 [52, 2240, 4610])).mp certify2240_4610 ht
    · exact (Classical.choose_spec (branch_form_goal 1 4 [52, 2240, 4612])).mp certify2240_4612 ht
    · exact (Classical.choose_spec (branch_form_goal 1 4 [52, 2240, 4640])).mp certify2240_4640 ht
    · exact (Classical.choose_spec (branch_form_goal 1 4 [52, 2240, 4672])).mp certify2240_4672 ht
    · exact (Classical.choose_spec (branch_form_goal 1 4 [52, 2240, 4736])).mp certify2240_4736 ht
    · exact (Classical.choose_spec (branch_form_goal 1 4 [52, 2240, 4864])).mp certify2240_4864 ht
    · exact (Classical.choose_spec (branch_form_goal 1 4 [52, 2240, 6148])).mp certify2240_6148 ht
    · exact (Classical.choose_spec (branch_form_goal 1 4 [52, 2240, 6400])).mp certify2240_6400 ht
    · exact (Classical.choose_spec (branch_form_goal 1 4 [52, 2240, 6656])).mp certify2240_6656 ht

private def treecertify2688_3328 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x264537a9a3024379a803578968593760a758a986251851412201430, (packedPaletteRows 8 0x9c2035201a840922049012c481e1055012)) [(0x4739883532a64a56490547a69647a86853706a92178271122051340, (packedPaletteRows 7 0x3d080e44072020888442802120b042)), (0x45a93633724607864a03675989285a6a5049249a751851182021430, (packedPaletteRows 4 0x5a1054841e240d082))] [exclude, exclude, color 0x46319583a48779a6363259763a5540761a1842678702218502130, exclude, exclude, exclude, color 0x3514364368a9564952801a79a816849a584a23966702123052410, reject 2, exclude, exclude, reject 2, exclude, exclude, exclude, reject 3, color 0x45a07316959a75265843907518a69a872269738a1703211364250, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 15,
    shareMany (0xa02459789a36754a8853972038761559608a72a8946671231102430, (packedPaletteRows 5 0x1581048824c2826110b084)) [(0x624a305746938a954537829031768594650a829a476751821012430, (packedPaletteRows 4 0x9c021d022a2215108)), (0x920544589a738476965a32803861757a059642698a7a71321102430, (packedPaletteRows 4 0x6c083d0122440b120))] [exclude, exclude, color 0x5a386634528729546987a23495764510798874954701123036120, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x39219434678575a6885a0362678529615793a834719570214403120, (packedPaletteRows 8 0x8c084d080a440d20818905440921115082)) [(0x3412473486a5a537165a890387534962789a96a5812570124062130, (packedPaletteRows 6 0x128053202288454281e120f082))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 15,
    reject 15,
    shareMany (0x3a52a394210876439854670a6598a70678953483569471121065320, (packedPaletteRows 9 0x138408c084d102a8415404791014480a2205108)) [(0x485267034879a6984763a0529235a13597a068549a8671121035420, (packedPaletteRows 3 0x26012a8405120)), (0x357a476481238693496258a02a8597053a7896469a7471121065320, (packedPaletteRows 5 0x138109a083c882a2401104))] [exclude, exclude, exclude, exclude, color 0x10a424681487a6759364084617a625098737289a9623391103240, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x457236a384919a67485916a0175a8662845964a8972370123052410, (packedPaletteRows 7 0x561023020b4205a014c881e4205108)) [(0x36a294745168576a315238709847136a539283746a9470124052610, (packedPaletteRows 5 0x13408a9085482224045102)), (0x4382a41356976297a756189098346a6a4587a976824570123034210, (packedPaletteRows 3 0x3d040e8051220))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 15,
    reject 15,
    shareMany (0x4258a3034679a74967850275324aa5640719691358a371123065120, (packedPaletteRows 6 0x13021580499084c44222111104)) [(0x4768490361284a3a58703992357a365970485389476271122065410, (packedPaletteRows 5 0x15810aa083482164055110)), (0x4a93430351284798695a0762879a75860a4356a8793271122056410, (packedPaletteRows 5 0x118107a021cc026408d108))] [reject 2, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    branch [
    reject 2,
    reject 2,
    reject 2,
    reject 2,
    reject 2,
    reject 3,
    reject 3,
    reject 3,
    reject 3,
    reject 3,
    color 0xa2476028539206a857339618552078694672a5849541391104230,
    reject 6,
    reject 6,
    reject 6,
    reject 6,
    reject 6,
    color 0x8942296a53967aa6408375789630567846a718297a21341104230,
    reject 15],
    reject 2,
    reject 2,
    reject 2,
    reject 2,
    reject 2,
    reject 2,
    reject 3,
    reject 3,
    reject 3,
    reject 3,
    reject 3,
    reject 3,
    share 0x8263760a14987a54a705895a9718036897521958a32a93421102340 (packedPaletteRows 2 0x1f080b408),
    reject 2,
    reject 2,
    reject 2,
    reject 2,
    reject 2,
    reject 2,
    reject 2,
    share 0x30542a846975a8596750869167214a9a37089468132461234102350 (packedPaletteRows 0 0x0),
    reject 15,
    share 0x7a4332310a2596703675895187969286a0741a286546a8941014230 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2688_3328 : Classical.choose (branch_form_goal 1 4 [52, 2688, 3328]) :=
  from_hybrid_multiple_tree 1 4 [52, 2688, 3328] treecertify2688_3328 (by decide +kernel)

private def treecertify2688_4108 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x57390213246452a3a67856a57809657878a409289a7384113061250, (packedPaletteRows 3 0x4c882224050a0)) [(0x563784150492546a392a77283608975367a098a6937481214021a50, (packedPaletteRows 5 0x138406a101c882224150c0)), (0x574a8256460398753a2977203a48743160519a14a82189218306570, (packedPaletteRows 3 0x35201a60090a0))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x54330278626549a98a37a49610365a327a269819482287115051730, (packedPaletteRows 5 0x158104a40250822600d0a0)) [(0x6729538243540a6a18490453928947a370a159a5687381216602140, (packedPaletteRows 5 0x115007a403d0822440b120))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x4a229345575892463a787561313a966940a716782a9380812061450, (packedPaletteRows 6 0x2b80139007a403c809e240b0a0)) [(0x41398275655631a3a46978a9296a846420385283794a80715047310, (packedPaletteRows 5 0x59001a101500a2240d082))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x36a852837079268427a978140a53976445a903461a9962116041280, (packedPaletteRows 6 0x2b800b9003c082cc022440b120)) [(0x30485219765874343685786a39094a8265074aa3691972112201580, (packedPaletteRows 2 0x166015210)), (0x3698528730a2968473a978140a5459637a235456173962116041280, (packedPaletteRows 4 0x5c80561022440b120))] [color 0x3647512352786045a97893548576372438aa68918602116041250, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x5732425a88423096a935748166492769573a9168a53a80112061540, (packedPaletteRows 6 0xf800f4207a011c900a4047120)) [(0x54281352664a903a74956134787a927968a57356289980312071540, (packedPaletteRows 4 0x2e0014c0224403102))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x35486215905a387873786a90434789729036476a521962115041280, (packedPaletteRows 4 0x3c0855102a4215102)) [(0x3048651395a84766a97239450578a36a0279476a821972118201650, (packedPaletteRows 3 0x5610164815102)), (0x35986217607895374a74a30864685a82a3044359721952115041260, (packedPaletteRows 3 0x36402a8211202))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x692813647582774a56a437096a6849709a512139a45480312523160, (packedPaletteRows 7 0x4f002b021342089104484224043120)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0x483654025a219709652a7602a932497679a648a3654081311734520 (packedPaletteRows 5 0x158405a40450822820b220),
    share 0x53274a265a378929158a69a74896417465808637952480213036510 (packedPaletteRows 3 0x561006840f220),
    shareMany (0x532764a85031892a56a4960378239676350a6792458281412074510, (packedPaletteRows 4 0xac084d040e8053202)) [(0x473556395021783a94869a0244298a7284093842657281615076310, (packedPaletteRows 1 0x15210))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0x51276344847299a615634950858a267958618639a57280312073140 (packedPaletteRows 5 0x15810aa100d009e4415210),
    reject 3,
    reject 3,
    reject 3,
    reject 3,
    share 0x542697823548a86a49640913736a497a85609127568380112721540 (packedPaletteRows 1 0x15810),
    reject 3,
    reject 3,
    reject 3,
    reject 3,
    reject 3,
    share 0x63246481249578137a35a79087a16376489092835a6780512526410 (packedPaletteRows 0 0x0),
    share 0x05643793a846352984671089737a5969824074518a6572115201430 (packedPaletteRows 0 0x0),
    share 0x647938aa535101785905a94872673961307889264a3372412024150 (packedPaletteRows 0 0x0),
    share 0x9433701635a24a85978569037a64986215802748591471724061230 (packedPaletteRows 0 0x0),
    reject 3]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2688_4108 : Classical.choose (branch_form_goal 1 4 [52, 2688, 4108]) :=
  from_hybrid_multiple_tree 1 4 [52, 2688, 4108] treecertify2688_4108 (by decide +kernel)

private def treecertify2688_4162 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x6a35021465493228759945260772395a79a80676a38384113076120, (packedPaletteRows 5 0x15c009c0845082a8211208)) [(0x60553912984657764a8a2397508a76137208957a428914131802430, (packedPaletteRows 4 0x2c0814c0164407120)), (0x43267319756a24a856356430a89a742375489692a67280112057130, (packedPaletteRows 2 0x228411208))] [exclude, exclude, exclude, exclude, color 0x64372562402862a81759a435843a77154926395798081167051a0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x35470829678269416a88673540947369351048a8459922112035170, (packedPaletteRows 7 0x2f002b0215804791054842a4095120)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x673812436517a959a74789622568a3a4250789a2935380413056410, (packedPaletteRows 6 0x1b00934207a044488062403108)) [(0x2837416a940657a49365708962591306542a87a2756973181102430, (packedPaletteRows 5 0x114208a042d011e440b208))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x50798a3296257856478a4560a67154428067a3489a3692131103250, (packedPaletteRows 6 0x13008750099084c82264091108)) [(0x9a67081394257a4654378650584a363a5920873297a872111043260, (packedPaletteRows 3 0x370027020d110))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0x4722395565346a8a613a657408348a9271a89689743680112027150 (packedPaletteRows 4 0x9c083d201e8107208),
    shareMany (0x342858353709469a41804726986a4576109238967a3682115502140, (packedPaletteRows 4 0xac0856012a840f204)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0x47293945863750a567471a34342169156389a7a5679680212021540 (packedPaletteRows 3 0x4520224411208),
    shareMany (0x532a687853092696a64a35787629450715394878a29284112407160, (packedPaletteRows 4 0x3a401d022a4101204)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 3,
    reject 3,
    reject 3,
    reject 3,
    share 0x587a443627907a968036529a218765a9560743948a7983121013420 (packedPaletteRows 2 0x1a8211404),
    reject 3,
    reject 3,
    reject 3,
    reject 3,
    reject 3,
    share 0x637565679540982a442508368739a2341a29862938a280117473150 (packedPaletteRows 0 0x0),
    share 0xa17478263923503789208493565916a756078465a97952141014230 (packedPaletteRows 0 0x0),
    share 0x03864174665a2919352a4870789a5195403a7276985572316204310 (packedPaletteRows 0 0x0),
    share 0x0581559360844769a743a08938762a6943a075a94659a2112275180 (packedPaletteRows 0 0x0),
    reject 3]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2688_4162 : Classical.choose (branch_form_goal 1 4 [52, 2688, 4162]) :=
  from_hybrid_multiple_tree 1 4 [52, 2688, 4162] treecertify2688_4162 (by decide +kernel)

private def treecertify2688_4164 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x39476254a5281458293167305aa1638773a86565a38482014076210, (packedPaletteRows 5 0x13c008a104d0426810f220)) [(0x36441283a63975956a8852709171596879263a78546582014042310, (packedPaletteRows 4 0xac085484124103120))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3746128a5512489a354469803764397359688276935582012076140, (packedPaletteRows 6 0x2b020f420a9804c88062403102)) [(0x31468239a56719953a64605738746379845a78a5429582012204160, (packedPaletteRows 5 0x158101a100d00aa4051120))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x4922a3857568135a3927490261725965a748136497a788011064320, (packedPaletteRows 5 0x13c003c801d008e4415108)) [(0x532293a744981a473656042316a835786592a194275688011502730, (packedPaletteRows 5 0x139007a103cc0262413108))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x342714895672396459508a745167487a568989a2351a82013301240, (packedPaletteRows 3 0x4e041a410f202)) [(0x31247465559237a68560a19884396a789a319382a47682014701250, (packedPaletteRows 4 0x3c080d00aa420f108))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0x6325546293142aa789474530894a97687628538a756981011036240 (packedPaletteRows 4 0x3a102c881e420b208),
    share 0x4a253977567a58864a9654980238247162493824a91281013061750 (packedPaletteRows 5 0x15c00aa082c88264207202),
    share 0x49253a73857289a6817749a675346a63420861a9243280115053170 (packedPaletteRows 6 0x2780114809a104d0222440b202),
    shareMany (0x5a26639853984a726948702626359771524a74a8315381013075190, (packedPaletteRows 6 0x2b8009810aa08250092410d202)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 3,
    reject 3,
    reject 3,
    reject 3,
    share 0x4625120395288794376a83409876547469a33548679580115376120 (packedPaletteRows 1 0x15410),
    reject 3,
    reject 3,
    reject 3,
    reject 3,
    reject 3,
    share 0x268434a38056716236574109a57682735a2434a8572580118274360 (packedPaletteRows 0 0x0),
    share 0x738145696517824a398093a464a759695a4258427a6a72017206810 (packedPaletteRows 0 0x0),
    share 0x53a64715769889723942306a485a926a18476497a18371025054120 (packedPaletteRows 0 0x0),
    reject 3]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2688_4164 : Classical.choose (branch_form_goal 1 4 [52, 2688, 4164]) :=
  from_hybrid_multiple_tree 1 4 [52, 2688, 4164] treecertify2688_4164 (by decide +kernel)

private def treecertify2688_4226 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x3a4567231264a065897951736878a1497238569647a480214053210, (packedPaletteRows 7 0x57002702154208a04448826420b208)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3048235556178a4a3697529a409a646a70483284796971211602850, (packedPaletteRows 4 0x3c0856012a8411220)) [(0x359884a60a193447653723409623576782905aa7685961211072830, (packedPaletteRows 3 0x2f002b0811220))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3560a84949a653839268034774538262187a097a689951215201640, (packedPaletteRows 4 0x4c201e012a880f208)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x30885475521364a97647093a4952677a64390836a98971212208150, (packedPaletteRows 3 0x36042b0095208)) [(0x3078456359632aa466a90874485a97781934064a913961212208150, (packedPaletteRows 3 0x2e102b020f204))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x34204625873989537653a7807169355709a628a4869961211804230, (packedPaletteRows 5 0x94104a0425012a420f208)) [(0x36277389416795a4615892038751495642938aa3654480217052610, (packedPaletteRows 2 0x2b0215220))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x743587a9a109246a74295843a616597825687328157890361103240, (packedPaletteRows 3 0x27002b0809408)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0x619932460a41835a67928306758a57740958627819aa13421502430 (packedPaletteRows 2 0x23020f804),
    share 0x324596874103788593a8326a7a6139678a495294a65960121102430 (packedPaletteRows 2 0x172015408),
    share 0x4650812956a73884a8326709139a74724a95067451a973211062530 (packedPaletteRows 2 0x130215440),
    share 0x41a98352147076a24037468aa874566258079391a85862391013240 (packedPaletteRows 2 0x6810b404),
    share 0x4391460586398536458a072497485163095872289a6762171102340 (packedPaletteRows 2 0x2b0095410),
    share 0x35a92a4684976a67583164835053619279543a13759480212201760 (packedPaletteRows 1 0x13900),
    share 0x5903a543764310485968476095a649a3092587678a2982121172340 (packedPaletteRows 1 0xd840),
    share 0x368521a874506994675739686973a215a98734354a1480212201560 (packedPaletteRows 0 0x0),
    share 0x388547290a25849657540a894a7936690437155a136961212307180 (packedPaletteRows 2 0x2b0807810),
    share 0x37a82463491691374456037a79458216859a7357a39680212205140 (packedPaletteRows 1 0xb810),
    share 0x34083846a59795a746a07293729a5159784a0694685851211602430 (packedPaletteRows 1 0x15810),
    share 0x5387291709153a9a3613740a98a6985206587487465651242204130 (packedPaletteRows 0 0x0),
    share 0x4505874a2706a396735816497192646a9517832a957863122301540 (packedPaletteRows 0 0x0),
    share 0x4602374585948a9175718a6079a6136907582426879951323306210 (packedPaletteRows 0 0x0),
    share 0x64782397a031493580829a64a58476830679527a685561251102340 (packedPaletteRows 0 0x0),
    share 0x2693a205a48775924a4837099674a152780963915268a1361013240 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2688_4226 : Classical.choose (branch_form_goal 1 4 [52, 2688, 4226]) :=
  from_hybrid_multiple_tree 1 4 [52, 2688, 4226] treecertify2688_4226 (by decide +kernel)

private def treecertify2688_4228 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x4a3364896215a75269885792a09827347643955a684781011053620, (packedPaletteRows 6 0x2b80058402a1055020e4205208)) [(0x572946aa431780283540635289a46952794053589a738161a076120, (packedPaletteRows 3 0x3d081e8105220))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x58376456927a84429a72453980a4367123586987a31381016021740, (packedPaletteRows 5 0x13840ac0845082a480d202)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x4a28574893621053a86659477169587956a42473a58680312024310, (packedPaletteRows 3 0x5700270803408)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0x493558a432160824aa6782947a29657596a48634795681013037120 (packedPaletteRows 4 0x9e0016102b0205208),
    shareMany (0x6429476a312816793853019728357970836479a8654380512524610, (packedPaletteRows 2 0x2b0215202)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 3,
    reject 19,
    share 0x5946327a72350826a897895a179536652148813a296384013041270 (packedPaletteRows 1 0x13c00),
    share 0x3465416a1a28079746734a8985739427a8367839652952015026140 (packedPaletteRows 1 0x15840),
    share 0x7893542a1267978a4645709813695aa65897a197853584031013240 (packedPaletteRows 2 0x1b0211408),
    share 0x543685826317194a374159a097826a7093453a75892680216245310 (packedPaletteRows 2 0x128109402),
    share 0x756587332a41063976484a0259a24987369a8554736961021815320 (packedPaletteRows 1 0x9810),
    share 0x4365704581902724793367984a5364923a677a168359a1021815240 (packedPaletteRows 2 0x172011840),
    share 0x4565320492684789a767418317569a6a2908a1982567803153a1240 (packedPaletteRows 1 0x5840),
    share 0x4523247853790439a96a457872689a738165895a321a86012061340 (packedPaletteRows 1 0x13810),
    share 0x53212534486961497762045a4897637a501236a82799808137a2140 (packedPaletteRows 0 0x0),
    share 0x54865632769a913a773901484872917594036347852a80216234510 (packedPaletteRows 0 0x0),
    share 0x9587364754830a4278546a891a2947619528a351967372013021540 (packedPaletteRows 0 0x0),
    share 0x743a3546952468a75853609a5a18366289742196a84471021013250 (packedPaletteRows 0 0x0),
    share 0xa34877942368259a475619a089523a6184575463178671023051420 (packedPaletteRows 0 0x0),
    share 0x5934a624510a7a9834538679a76583624789683297a371021016250 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2688_4228 : Classical.choose (branch_form_goal 1 4 [52, 2688, 4228]) :=
  from_hybrid_multiple_tree 1 4 [52, 2688, 4228] treecertify2688_4228 (by decide +kernel)

private def treecertify2688_4256 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x4086a539524a9318783694a037465879308612a5872951215206140, (packedPaletteRows 3 0x3e012a480f204)) [(0x30975463567089159645830a489a5282a4061363a49981217273150, (packedPaletteRows 2 0x2a808f208)), (0x354862a8091273653759486a43697562790a48a7963971211048250, (packedPaletteRows 1 0x7804))] [exclude, exclude, reject 3, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x394a612a4283975488529a6067539173645856843a7180211056420, (packedPaletteRows 5 0x13c003c083d02268055208)) [(0x3145526742983a83796a78307329567596188641975680214045120, (packedPaletteRows 4 0x9c0855042a4115202))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 15,
    reject 15,
    share 0x3a277543573a963941a8568659741642a0936891423480217061250 (packedPaletteRows 6 0x2b8013810aa04550096410f202),
    reject 3,
    reject 3,
    reject 3,
    reject 3,
    share 0x917416a9a278378635807984631578a526095829a64a63241054230 (packedPaletteRows 1 0x3402),
    share 0x152687859720465340896a932a8148a93567a651947670231143520 (packedPaletteRows 0 0x0),
    share 0x4a7573290825165498570a3434865a620a483738a96931211607250 (packedPaletteRows 1 0xd804),
    share 0x3805a32445671a739679a83072468398462a8a67592921215508130 (packedPaletteRows 3 0x564013080d810),
    reject 15,
    reject 15,
    share 0x37492658581393a843076961a34776594a285478962a80211204530 (packedPaletteRows 1 0x13900),
    share 0x37559a428a36136a498701147a85863427097568392680215247310 (packedPaletteRows 1 0x15810),
    share 0xa571a947463082295094638581365705769456a291767231180a230 (packedPaletteRows 0 0x0),
    reject 15,
    share 0x780a4035697446563a420893761a26958a044281759871321192530 (packedPaletteRows 0 0x0),
    share 0x844a61250394794972086aa91278096835746375814781321506320 (packedPaletteRows 0 0x0),
    share 0x0a3877256a49495479628082496196580a377a56483641321317520 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2688_4256 : Classical.choose (branch_form_goal 1 4 [52, 2688, 4256]) :=
  from_hybrid_multiple_tree 1 4 [52, 2688, 4256] treecertify2688_4256 (by decide +kernel)

private def treecertify2688_4288 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0xa972658248798a4266915a3246375a58490a6136754751017041820, (packedPaletteRows 4 0x3c024d08268105208)) [(0x4397a46672055a23806849a3a59176620579847a495952131104230, (packedPaletteRows 5 0x114103a043c881e4211208))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x64284378564a57a6323065919a2873790425a139587781018529460, (packedPaletteRows 5 0x78104a102500a64107202)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 15,
    reject 15,
    share 0x74284a6861329469367854a5294735790a86635729a281012035140 (packedPaletteRows 5 0x138105c022d0222410b202),
    reject 3,
    reject 3,
    reject 3,
    reject 3,
    reject 3,
    share 0x6285759302a63975307698346a8707a9846579816a49a4121104230 (packedPaletteRows 4 0x8e0015080a8085402),
    share 0x472623a23971a6379951486a1a594636490a5764327785012054310 (packedPaletteRows 1 0x13810),
    share 0x4535286937049a713864937a73a95675a6141647a95680212205130 (packedPaletteRows 0 0x0),
    reject 15,
    reject 15,
    share 0x57762a424597a8793650a1a36192369854a74829637281012036410 (packedPaletteRows 1 0x13810),
    share 0x543625269482a9423a8790a15823473018a91945a86980715731420 (packedPaletteRows 0 0x0),
    share 0x8306a419975396a8135a9780a5723606578471896a4581242204130 (packedPaletteRows 0 0x0),
    reject 15,
    share 0x42293786057a5290958627987a52530678946398a14851341104320 (packedPaletteRows 0 0x0),
    share 0x156243a537387a562750897a286105983a64a169784984291014320 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2688_4288 : Classical.choose (branch_form_goal 1 4 [52, 2688, 4288]) :=
  from_hybrid_multiple_tree 1 4 [52, 2688, 4288] treecertify2688_4288 (by decide +kernel)

private def treecertify2688_4354 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    reject 3,
    reject 3,
    reject 3,
    reject 3,
    reject 3,
    share 0x439687a7526a343a4252513a80826597724681483977801195014a0 (packedPaletteRows 0 0x0),
    share 0x465526a4625903897322783a0424980314957a386a9387116071520 (packedPaletteRows 0 0x0),
    share 0x34862378627094a32497412546785a159a738219638980516501340 (packedPaletteRows 1 0x5840),
    share 0x47a5373972130864a03a295695467a5689a04265498682117025130 (packedPaletteRows 1 0x9810),
    share 0x63a569598407957867a2630948372609721835453a8371214042160 (packedPaletteRows 0 0x0),
    share 0x64a9378160244a369782903529541a5784a693567349a0121157620 (packedPaletteRows 1 0xb804),
    share 0x960547833a5921782a667a53905738a60865742a784a82141104230 (packedPaletteRows 0 0x0),
    share 0x0a653876587492485a91973039768a8950243143568962116201570 (packedPaletteRows 0 0x0),
    share 0x3a08294657416425a840675957469a7598a2038a763972131103240 (packedPaletteRows 0 0x0),
    share 0x6694a39325168a137045a71854789a4579a80368479371222054610 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2688_4354 : Classical.choose (branch_form_goal 1 4 [52, 2688, 4354]) :=
  from_hybrid_multiple_tree 1 4 [52, 2688, 4354] treecertify2688_4354 (by decide +kernel)

private def treecertify2688_4356 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    reject 3,
    reject 3,
    reject 3,
    reject 3,
    reject 3,
    reject 3,
    reject 19,
    share 0x34a58227723698827397365046913a658a179a57648681014045230 (packedPaletteRows 0 0x0),
    share 0x4356232472a49087aa58947695a138712956897a631386013051240 (packedPaletteRows 1 0x15810),
    share 0x425673a5549291a87834206a3a6598760834687a319780115946120 (packedPaletteRows 0 0x0),
    share 0x46731612957a34895253a870a795637239486a24389988011026450 (packedPaletteRows 1 0xb810),
    share 0x93554738845a907a63473896a29163614728468a571672015021430 (packedPaletteRows 0 0x0),
    share 0x63954aa8946047526345789a7a13486283598139526571021013240 (packedPaletteRows 0 0x0),
    share 0x84a37923415047523953678a3649a86894756278594571021016230 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2688_4356 : Classical.choose (branch_form_goal 1 4 [52, 2688, 4356]) :=
  from_hybrid_multiple_tree 1 4 [52, 2688, 4356] treecertify2688_4356 (by decide +kernel)

private def treecertify2688_4384 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    reject 3,
    reject 3,
    reject 3,
    reject 3,
    reject 3,
    reject 3,
    reject 3,
    reject 3,
    reject 3,
    share 0x6223674359a258a84709517152683796584a5834976980112406310 (packedPaletteRows 1 0x15810),
    share 0x53479562870a765345a8792693459610a3478432916780112263150 (packedPaletteRows 1 0x13804),
    share 0x94358a0a132765683a63948065237916098447516a2572715024130 (packedPaletteRows 0 0x0),
    reject 15,
    share 0x2386750594284a674638905179a345a90768981a475a71321015230 (packedPaletteRows 0 0x0),
    share 0x55374883120658a647a80974693a06a34758a946573372112024510 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2688_4384 : Classical.choose (branch_form_goal 1 4 [52, 2688, 4384]) :=
  from_hybrid_multiple_tree 1 4 [52, 2688, 4384] treecertify2688_4384 (by decide +kernel)

private def treecertify2688_4416 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    reject 3,
    reject 3,
    reject 3,
    reject 3,
    reject 3,
    reject 3,
    reject 3,
    reject 3,
    reject 3,
    reject 3,
    share 0x6488297163a54674537a2837215a7a6530491a37659539011042680 (packedPaletteRows 1 0x5804),
    share 0x734513846259682a5945760856a873967a141a84372372013024150 (packedPaletteRows 0 0x0),
    reject 15,
    share 0x965363392416a8735487a6584a97741590868764519472012025130 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2688_4416 : Classical.choose (branch_form_goal 1 4 [52, 2688, 4416]) :=
  from_hybrid_multiple_tree 1 4 [52, 2688, 4416] treecertify2688_4416 (by decide +kernel)

private def treecertify2688_4864 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    reject 3,
    reject 3,
    reject 3,
    reject 3,
    reject 3,
    reject 3,
    share 0x68130754818965a54097861a5479397a652876892a3954231103240 (packedPaletteRows 1 0x15810),
    share 0xa8733913208a875920a43657657a190857647621459592461104230 (packedPaletteRows 0 0x0),
    reject 15,
    share 0x43657a8a26674892408953523a19a5963804869134a371021145620 (packedPaletteRows 0 0x0),
    share 0x827406a1952975a6459087186a94597a60839187623873421013240 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2688_4864 : Classical.choose (branch_form_goal 1 4 [52, 2688, 4864]) :=
  from_hybrid_multiple_tree 1 4 [52, 2688, 4864] treecertify2688_4864 (by decide +kernel)

private def treecertify2688_5376 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    share 0x5345569318a71962aa64980543a7828764098a41962672013234150 (packedPaletteRows 0 0x0),
    reject 15,
    share 0x5649467a539258a2387650891a7236407895714398a571021316420 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2688_5376 : Classical.choose (branch_form_goal 1 4 [52, 2688, 5376]) :=
  from_hybrid_multiple_tree 1 4 [52, 2688, 5376] treecertify2688_5376 (by decide +kernel)

private def treecertify2688_6148 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    ]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2688_6148 : Classical.choose (branch_form_goal 1 4 [52, 2688, 6148]) :=
  from_hybrid_multiple_tree 1 4 [52, 2688, 6148] treecertify2688_6148 (by decide +kernel)

private def treecertify2688_6208 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    ]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2688_6208 : Classical.choose (branch_form_goal 1 4 [52, 2688, 6208]) :=
  from_hybrid_multiple_tree 1 4 [52, 2688, 6208] treecertify2688_6208 (by decide +kernel)

private def treecertify2688_6400 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    ]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2688_6400 : Classical.choose (branch_form_goal 1 4 [52, 2688, 6400]) :=
  from_hybrid_multiple_tree 1 4 [52, 2688, 6400] treecertify2688_6400 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2688 : Classical.choose (branch_form_goal 1 5 [52, 2688]) := by
  apply from_cover_form_goal 1 4 [52, 2688] [3328, 4108, 4162, 4164, 4226, 4228, 4256, 4288, 4354, 4356, 4384, 4416, 4864, 5376, 6148, 6208, 6400] [2, 2, 2, 0, 0, 16, 0, 0, 16, 16, 0, 0, 16, 16, 0, 0, 0, 0, 16, 16, 0, 0, 4, 4, 4, 4, 4, 4, 0, 4, 4, 4, 4, 4, 4, 4, 0, 0, 16, 0, 0, 4]
  · decide +kernel
  · apply (Classical.choose_spec (cover_form_goal 1 4 [52, 2688] [3328, 4108, 4162, 4164, 4226, 4228, 4256, 4288, 4354, 4356, 4384, 4416, 4864, 5376, 6148, 6208, 6400])).mpr
    intro m hm ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (Classical.choose_spec (branch_form_goal 1 4 [52, 2688, 3328])).mp certify2688_3328 ht
    · exact (Classical.choose_spec (branch_form_goal 1 4 [52, 2688, 4108])).mp certify2688_4108 ht
    · exact (Classical.choose_spec (branch_form_goal 1 4 [52, 2688, 4162])).mp certify2688_4162 ht
    · exact (Classical.choose_spec (branch_form_goal 1 4 [52, 2688, 4164])).mp certify2688_4164 ht
    · exact (Classical.choose_spec (branch_form_goal 1 4 [52, 2688, 4226])).mp certify2688_4226 ht
    · exact (Classical.choose_spec (branch_form_goal 1 4 [52, 2688, 4228])).mp certify2688_4228 ht
    · exact (Classical.choose_spec (branch_form_goal 1 4 [52, 2688, 4256])).mp certify2688_4256 ht
    · exact (Classical.choose_spec (branch_form_goal 1 4 [52, 2688, 4288])).mp certify2688_4288 ht
    · exact (Classical.choose_spec (branch_form_goal 1 4 [52, 2688, 4354])).mp certify2688_4354 ht
    · exact (Classical.choose_spec (branch_form_goal 1 4 [52, 2688, 4356])).mp certify2688_4356 ht
    · exact (Classical.choose_spec (branch_form_goal 1 4 [52, 2688, 4384])).mp certify2688_4384 ht
    · exact (Classical.choose_spec (branch_form_goal 1 4 [52, 2688, 4416])).mp certify2688_4416 ht
    · exact (Classical.choose_spec (branch_form_goal 1 4 [52, 2688, 4864])).mp certify2688_4864 ht
    · exact (Classical.choose_spec (branch_form_goal 1 4 [52, 2688, 5376])).mp certify2688_5376 ht
    · exact (Classical.choose_spec (branch_form_goal 1 4 [52, 2688, 6148])).mp certify2688_6148 ht
    · exact (Classical.choose_spec (branch_form_goal 1 4 [52, 2688, 6208])).mp certify2688_6208 ht
    · exact (Classical.choose_spec (branch_form_goal 1 4 [52, 2688, 6400])).mp certify2688_6400 ht

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2_H3_R1_H1_R1_H3_R1.H4 := by
  apply (Classical.choose_spec (cover_form_goal 1 5 [52] [2240, 2688])).mpr
  intro m hm ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · exact (Classical.choose_spec (branch_form_goal 1 5 [52, 2240])).mp certify2240 ht
  · exact (Classical.choose_spec (branch_form_goal 1 5 [52, 2688])).mp certify2688 ht
