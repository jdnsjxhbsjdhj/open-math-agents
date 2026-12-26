import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2_H3_R1_H2_R1_H2_R1

/-! Verify a bounded group of outside-star outside-star colorings. -/

open E19OutsideBoundedCoverage E19OutsideBoundedTree
open E19OutsideHybridTree (from_hybrid_multiple_tree)

private def packedPaletteRows : Nat → Nat → List (Nat × Nat)
  | 0, _ => []
  | n+1, bits => (bits &&& 8191, (bits >>> 13) &&& 15) :: packedPaletteRows n (bits >>> 17)

private def treecertify2308_3088 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x480567396a230784a96435492a8485793a867076a53371121201640, (packedPaletteRows 6 0x2710114025848141096060f012)) [(0x4a7653825603859a8436990a4255a7860934a639478671121201350, (packedPaletteRows 5 0x9a00aa013c881e42050a0)), (0xa6750593899743a151a37214069247a87650484a857841322062530, (packedPaletteRows 4 0x9c2035081a8053042))] [exclude, exclude, exclude, color 0x5296347a48a5427875a98926926380a5943465376901181301420, exclude, exclude, exclude, color 0x58047a963230695a53844752a9956a8a984606786731121201350, color 0x91a6428702480697a5947a5868a27743a69457366a05211951420, color 0x48959726363708a68903a5275a6890475a67a5485731121201430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x457524336a038451976a8a679586975aa3096482987671212102450, (packedPaletteRows 7 0x262002881120879024c480e1407088)) [(0x37850a456124973045298a6957941576a394860267a671213021350, (packedPaletteRows 6 0x23400f404898044822a1095024)), (0x49a665425a0317285783609451742a3680574a6968a173211309820, (packedPaletteRows 5 0x15a009a4045011e21050a0))] [exclude, color 0x48733549566458a2967806293678132394a75a97a705121201480, color 0x5416358037483097a925471a3379aa95678041a59728212041530, exclude, exclude, exclude, color 0x465339463518715967605949725a424796a838a2a707211023150, exclude, exclude, color 0x51a8598a7486362439784a536275979502a684659602311027130, exclude, exclude, color 0x51645734703a9659868394a93a287683a27046a88727211401690, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x697580223554a079a4367a946813948274685a465373902118a1520, (packedPaletteRows 7 0x36802684034089a013c822220450a0)) [(0x9a7a63958216820721483329a58567a47865a346537350411049120, (packedPaletteRows 5 0xfa00aa8055009e440d120)), (0x82465727a662a809983459825a197a433a876535647a40191031620, (packedPaletteRows 6 0x1f10054202a042cc006210f0a0))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x389514776a0453693894465827a648279058a1273a9576121201340, (packedPaletteRows 7 0x4e800f10014408a014c822a2101050)) [(0x8a5272423705871438956a38929568a2439a07465373a1161906420, (packedPaletteRows 6 0x2aa001440aa01049016420d090)), (0x4735054a68539164689386370a239857470a969a785671122012430, (packedPaletteRows 3 0x56200a8115088))] [color 0x6954340857357648a592980a7a2193808a937a760714122312450, color 0x5897721386270944651036789348508954749a656412132503210, exclude, exclude, exclude, exclude, color 0x8567720249623088a9338594673481a69710597a4912145065280, exclude, color 0xa15224674240789a3986a52938a26603a95456378607811951420, exclude, exclude, exclude, exclude, color 0x4264856138a705194398a47794a35a57901973655706122312640, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3a7a9286240974a8893760355631a213506a8945637862141051420, (packedPaletteRows 7 0x3e8026a01540279803c821e4093102)) [(0x860753a35a2914874592346079628aa094578345637941211806520, (packedPaletteRows 5 0x78807a0435010a480f108))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x396415746250a87572a9a035947456830a934871846872121301250, (packedPaletteRows 5 0x135009a0434881a4095090)) [(0x396447a05a63754852931589065186797698a43243aa72211021450, (packedPaletteRows 3 0x1e80228401084)), (0x35749a26596450843862a380751795a30864a792674872211031650, (packedPaletteRows 3 0xd022a4209120))] [exclude, color 0x4675854683760a3a87502a7494968931056872955721123012340, exclude, color 0x59436426147a8061939a457a3578975832a04a388721217053190, color 0x60955a543374967436937420aa6858907a5646754712121201930, color 0x57a4693a592870281367845695a73816957a4456470132201a230, exclude, exclude, color 0x36675a0425980157298843576389a4a53610741aa712127063280, exclude, exclude, color 0x566593847865831a74730952a59437036a48194a3701122412650, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x79a21208a66a39523864594027684a27479a8137546490131571320, (packedPaletteRows 6 0x2310134209a044d00aa420d208)) [(0x849712362a38a9479253208976a5478235784137465590161601320, (packedPaletteRows 5 0x11a004a104c822a210d088)), (0x264aa979586591282654720a391a32673571683764557014103a420, (packedPaletteRows 5 0x13880891044482a2053088))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x894732679a6389457148a082564a750896a37226a79641153502310, (packedPaletteRows 4 0x9a100501124209204)) [(0x5a279217286350936a7186a049598a0986a52747685641133052310, (packedPaletteRows 3 0x250092204f090)), (0x23068724a93046554817a7429669a892a68304789a5641153502310, (packedPaletteRows 2 0xea011110))] [color 0x52728916773509364719a648546a2896a27452a76401133052310, exclude, exclude, exclude, exclude, color 0x4a16849355479023a65083969a7098417a3836a73752122018450, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x469a50876a812791762343582479868950346a35647a90211345120, (packedPaletteRows 6 0x1f101140499102c420a110f084)) [(0x38964756534138779a647a91a5298624809357563281702110254a0, (packedPaletteRows 7 0x4e8022841540849802440aa110d084)), (0x4726598a735a72891372539418945360a4958735647830211406a20, (packedPaletteRows 5 0x158806a0214822a140d084))] [exclude, exclude, exclude, exclude, exclude, color 0x7953348a481a52a8798534627936803754a35647a520211709120, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3a85506641490a568a73273a8992487659746a76934470122312580, (packedPaletteRows 5 0x11a007a010c9016240b102)) [(0x4625978621306a57594353049838a5973186748a642a70127412690, (packedPaletteRows 3 0x4d400a4107108)), (0x4a75876681309a565a43905a8723894761493a59364370122412680, (packedPaletteRows 3 0x15022a8051120))] [exclude, exclude, color 0x47653465a32804267839864843971a1793518a973750122015240, exclude, color 0x42353a64364895783589a767a169596a408871946701122051230, exclude, color 0x4368745923680a94236547865a914859a62716595710213021340, exclude, exclude, color 0x644570a325492a6745986033916573a6974761848901122731250, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x41357896a8372059382454601a57490468a79369a43a72211036820, (packedPaletteRows 5 0x118401a10350096220f102)) [(0x4135869695342a06a874a405738749076a829373268972211031640, (packedPaletteRows 3 0x2d102a420b140)), (0x4965368670384a554719a24378a976750a169382596172121302540, (packedPaletteRows 5 0x135000a2054840e2407102))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x31659686a2493a574238478aa7954658730962834754702110213a0, (packedPaletteRows 5 0x34085a0234882a4113102)) [(0x45857866a2309a596748a3751325466907834aa7946370211421850, (packedPaletteRows 3 0x468006810f108)), (0x4685370682309a595784647313a5767a2986545964aa70211421830, (packedPaletteRows 4 0x8d000d020e6013120))] [exclude, exclude, exclude, color 0x597354684357378a4a79581625aa49026874a9832701212031450, color 0x58773a6423940792843395637981aa98745451676410122051230, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x354597868143260973a309566492a70a63947876a8487221104a120, (packedPaletteRows 7 0x2d4006880b4085a022d00aa4213102)) [(0x674a03846532718a35a9406284193a985a043735647281122079510, (packedPaletteRows 4 0x6d002e10268095110))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3584795635478962a4134a6761a3792769a504a8629470211021530, (packedPaletteRows 7 0x46801680512208908448222408f102)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0x481648653a357092795805972a9247a67a301685684573122014390 (packedPaletteRows 6 0x1310158408a045490064403208),
    shareMany (0x4505639672384958964339a20737a6a0847569745a8671121201430, (packedPaletteRows 3 0x4e202a8095204)) [(0x7a5846968097a524629710a53814a880736a95357466a2211901720, (packedPaletteRows 3 0x2e800e804b220)), (0x732443a97580762625839a2847984a08961a37457368a1151609520, (packedPaletteRows 3 0x16802a9001204))] [exclude, color 0x43661a572395a064732567aa48670318945157425709129241360, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa979823848276a02a596425812a794538794a645637640611051320, (packedPaletteRows 5 0xfa003c400d0226804f220)) [(0x986742762281a50a69845a911937843749658a456375a0311037620, (packedPaletteRows 3 0x16102a8411402))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x370685954a40192348874a622a971859873a0465a79471123205310, (packedPaletteRows 4 0x9c4056101a8055240)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x725663489219a17a428027569428676073859a35764a90311853120, (packedPaletteRows 3 0x2e8013100b208)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0x48614965723a5895937a97630275a3263476513654aa70121201490 (packedPaletteRows 4 0x8a404508228111402),
    share 0x59a267783670981a261440a52859a30856a79237546861142405710 (packedPaletteRows 3 0x4d20268413402),
    share 0x34629a85014a5096538761745674a373468a92a8763970212132850 (packedPaletteRows 4 0x8c4025201e8089402),
    share 0x41687535863490a64997a085a5837270465a395a674072211321680 (packedPaletteRows 2 0x131003408),
    share 0x35624964753618935a1a3874a648397085a6929a786470212102530 (packedPaletteRows 2 0x22840b402),
    share 0x436a857230a767938a649085a68124185394a794357570121241360 (packedPaletteRows 1 0x11880),
    share 0x325786065143a079185a6498538792365972840aa97a74211042160 (packedPaletteRows 1 0x7a00),
    share 0x75a98735469a4121682a293807852a6767835147536a80141305420 (packedPaletteRows 2 0xf100d840),
    share 0x39647305624a598a4853748a092a9659a7326883675671211021340 (packedPaletteRows 1 0x13a00),
    share 0x3869422586401a7954a0365779463805793a825789447121a302160 (packedPaletteRows 1 0x11a00),
    share 0x56a9827299875a2354193628214683837a460537465460411501720 (packedPaletteRows 1 0xf880),
    share 0x48569362376a598743198a06a127483a08427573594570211421360 (packedPaletteRows 1 0x11a00),
    share 0x62385929a16501842789732646a387730685a937645a80411543120 (packedPaletteRows 2 0xb400b880),
    share 0x264769054578aa75365a094198143641370865895373613220192a0 (packedPaletteRows 0 0x0),
    share 0x925a4176437583549a0985a751874978a902168a624461233021350 (packedPaletteRows 0 0x0),
    share 0x978a3562403974783905126a61958aa40186978a657561324201430 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2308_3088 : Classical.choose (branch_form_goal 1 4 [642, 2308, 3088]) :=
  from_hybrid_multiple_tree 1 4 [642, 2308, 3088] treecertify2308_3088 (by decide +kernel)

private def treecertify2308_3200 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x42a90a898394706753a3a4165293697a67854058167761122041830, (packedPaletteRows 7 0x46100a840b40239082c409a1407090)) [(0xa3840735462a83291a773496018865976780456519a971122045230, (packedPaletteRows 4 0x8d001d0812084f012)), (0x926878440671a951937315a9248925a3678540a4186851325062730, (packedPaletteRows 6 0xa804d220390804501e20410c0))] [exclude, color 0x543982a9079413589aa87045a1786750849734a66412132052310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x6943497045a837562567a018217868647a38a6943715122052910, exclude, exclude, exclude, color 0x4817490570a91867a92685136a39457864069a845831322012730, color 0x2772809a674465921659a083184739a6274946576435311051230, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x92388470751a0867495659a4385813a9a95761046544a1322012730, (packedPaletteRows 7 0x3e100a8115404391034481a1415024)) [(0x34a5237604936885691602597a789a519607548278a571214102430, (packedPaletteRows 5 0x15a004a8044882a408d088)), (0x3a26903504582989571530a8766895a17640a293486471217163250, (packedPaletteRows 3 0x55081e8091024))] [exclude, exclude, color 0x534a0129896477a8919518a0485648490a5626a56412233052310, color 0x43159760382515182664389a78a94579463025a967a2217034180, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x53861a7423650872349754369a94167a79a465a8971640122051230, (packedPaletteRows 5 0x11a003a0444c0224411208)) [(0x817a93842346703a42879543a6a5367882657457a98640211051230, (packedPaletteRows 6 0x6811330098904c422a1105042)), (0x4813547678291029a85a569731375a46648531936a8a60122034270, (packedPaletteRows 4 0x7c20450216204d0a0))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 7,
    shareMany (0x5286a639037196a5877490a549718a73a0896535748641122052310, (packedPaletteRows 6 0x234005408490424422a2049088)) [(0x5439826a0a3417a793795046261a9897a056247549a641132052310, (packedPaletteRows 3 0x454022600f102)), (0x5237831903a497657a642a8548a62175836409a7489641126052310, (packedPaletteRows 4 0x2a010450021809088))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 7,
    reject 7,
    reject 7,
    shareMany (0x37a5954564783289a44183761a328949605327637298702110615a0, (packedPaletteRows 5 0x15a007a1035008a440b0a0)) [(0x314628a659367a47954793869a25347580a3268672a570211048190, (packedPaletteRows 5 0x3420490214482a1413088)), (0x3956243653798a6283418675179a467840293585749470211051260, (packedPaletteRows 4 0xaa1054880a20550a0))] [color 0x54263784179a863a53a459119526359642a98657a770211042830, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x38482765a3287745a815a394069173a46a9285a9467640211051230, (packedPaletteRows 5 0xb4408a044500a64105102)) [(0x38751a95731494936a286a730592438a768145a4869640122052130, (packedPaletteRows 5 0xb4408a103c881e4103102)), (0x543778623a946834a916953a07a689355a768497284640211051230, (packedPaletteRows 3 0xd040a480f108))] [exclude, exclude, exclude, reject 7, exclude, exclude, color 0x53776923540a926376a4385873149857496498676410122051230, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x4586672a3950826439051947283a879a7065347894a371213051620, (packedPaletteRows 6 0x2340158405a0144812a280d102)) [(0x532665793450a7a8460491a583798686302974a1276471214031250, (packedPaletteRows 5 0x138408a021d008a4413140)), (0x3526678a543078a9430431a6978a367950268491285471214051230, (packedPaletteRows 6 0x2b080d5005a1014881e408d102))] [exclude, exclude, color 0x36755808329494a52a1496883a584957306417a39621716031720, exclude, exclude, exclude, exclude, exclude, color 0x536514a3987894a234a790698676027538a972618704215132540, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3795693846107a3648652a3754a7392a765948182a9470214052130, (packedPaletteRows 7 0x4e80230803402892044501a210d102)) [(0x438576213940761a456538a9947a862a695873a7582570211032140, (packedPaletteRows 6 0x2340074203a014c821e2413108))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 7,
    reject 7,
    shareMany (0x4873495a85673631a42a94370832a569078a1564645971122082130, (packedPaletteRows 4 0xaa2045021e440f208)) [(0x578a6493689a0436782953074aa278350a541986476641122052130, (packedPaletteRows 3 0x46800f080f404)), (0x362685a7523a0548928451079693a456079843a1983471124031260, (packedPaletteRows 2 0x23020f240))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x362693485a742974830439a7654a8375890a16a2798571125061230, (packedPaletteRows 5 0x118408a2035081a8045220)) [(0x36265958437a2725340543896a7a3998470615a9457471128061230, (packedPaletteRows 2 0x23080d402)), (0x39263a7658302a4869047956a364a74a10978382941571125041260, (packedPaletteRows 1 0x5220))] [exclude, exclude, exclude, color 0x54674745698a192239a8576684a13968407981246703123203150, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x5a63873946820832a66148571756a329a47538753a9470211051260, (packedPaletteRows 2 0x270813240)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 7,
    reject 7,
    share 0x3861975a461599586225a43607745a8234718967489470123203150 (packedPaletteRows 2 0x2b0811500),
    share 0x7a403892a1576823514986130a498359a0847637645631522049210 (packedPaletteRows 2 0x2aa015402),
    share 0x4662538530894147a65367199728167849a523a9478370215102460 (packedPaletteRows 1 0x15402),
    reject 7,
    reject 7,
    share 0x37664a495821a7462534a70854938668a0159795176870123253140 (packedPaletteRows 1 0x15840),
    share 0x4569a2a03546736785758106a487951263809a24789271213041350 (packedPaletteRows 0 0x0),
    share 0x4839a262a943738a7418794506a156387852347486a570211601290 (packedPaletteRows 0 0x0),
    share 0x30a63194829752875357038a146473a7840195749a6891622506230 (packedPaletteRows 2 0x13080b810),
    share 0x465593713706a869456a8391952a182a894753a3257370214102460 (packedPaletteRows 0 0x0),
    reject 7,
    reject 7,
    share 0x527689623a0a9582314a07564683970a46879575948641321051230 (packedPaletteRows 1 0x13840),
    share 0x735946a6451894683724a8052a954708753a96897a6561322012340 (packedPaletteRows 0 0x0),
    reject 7,
    share 0x0547a15a936413893628970586a247790286459864a642311502130 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2308_3200 : Classical.choose (branch_form_goal 1 4 [642, 2308, 3200]) :=
  from_hybrid_multiple_tree 1 4 [642, 2308, 3200] treecertify2308_3200 (by decide +kernel)

private def treecertify2308_4108 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x802563a09a443896579a8193420757356157804664a651212172830, (packedPaletteRows 6 0x2340158804c2055402a4407120)) [(0x34205a56789648a715639a9342508a78430865477499a1212102630, (packedPaletteRows 4 0x3c40361022880f0a0)), (0x745a656783a043981395a692034788349608754679a6a1212102530, (packedPaletteRows 3 0x4620268413240))] [exclude, color 0x3820864a59a738a36919542307a93710785466799441212102830, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x5830237647a762a4968a390452343918576048a9216681215105730, (packedPaletteRows 6 0x1310115008a404500a6180f042)) [(0x754863a5087936401398a9204378375a07654849685a51212192630, (packedPaletteRows 3 0x36801a880d102))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x597a67534813694a831a93a20978687635086745a84691212402130, (packedPaletteRows 4 0x5d00262002420f120)) [(0x8473406a79329830627851a89546315964568740a42955211021730, (packedPaletteRows 4 0x3d0056042a60150a0)), (0x8964932a048a73026327a1247836518594567840a49755211061a30, (packedPaletteRows 4 0x9a804d082a60150a0))] [color 0x6a53794a42269038352a3128497439806874597a7a05211851630, exclude, color 0x7684a9793563947576a19204184358a086547a65a438212102630, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa793658048a457936357221439a6945a08764584a26950211261730, (packedPaletteRows 4 0x7e001e801e804b102)) [(0x6933854049a47526857322149368967306584776a98a70211281530, (packedPaletteRows 2 0x26840b102)), (0xa743796085a986236357221439a59a74086745498a7580211241630, (packedPaletteRows 3 0x1e802624110a0))] [exclude, exclude, exclude, color 0x38a442608367309685250a494531808654769548a571212172630, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0x782a33a8439874061569a94021365413078546495a7055212172830 (packedPaletteRows 6 0x2b40114208a014c901a440d102),
    shareMany (0x832594935773a80486597502a134a736078546a68940a1212162830, (packedPaletteRows 3 0x3500926015102)) [(0x7a2389466309758a8a76a9024136457307864585a47541212102830, (packedPaletteRows 4 0x3d0025400e6013102)), (0x847a5023a653a1679653984702a38a5957804671845921212048130, (packedPaletteRows 2 0x13800d140))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x94385396268a3765987a71029437453907864558a26760211241830, (packedPaletteRows 5 0x9c00ac080d04128055210)) [(0x612930844a8319a7563394a216897364568740865a74a5212072530, (packedPaletteRows 4 0x1a100d00a64415120))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x358724994306183a17a62a523807996782a57986654872411054130, (packedPaletteRows 4 0x9c4036102b020b420)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x635896aa82241790172862857a9a32969658a354736970711035120, (packedPaletteRows 6 0xf80158804c201d08128049220)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x273a5625a49713809874826095aa9582876a5165743811341036720, (packedPaletteRows 3 0x1620270809210)) [(0x5798a35025176948134382409a7a687287a09664735942411065120, (packedPaletteRows 2 0x2b4007810))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x38245637956923a78262a195873a792446a89063754980511041620, (packedPaletteRows 5 0x9a007c400d04228049220)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0x697a34984075342aa875221a583a589658704656794480211261730 (packedPaletteRows 2 0x278013420),
    share 0x8a57785641497038365032a491794a36087546549a89a1212602530 (packedPaletteRows 3 0x36200f0215480),
    share 0x3865a0948a2349673259a1632589a538587640548a7790211261430 (packedPaletteRows 2 0x131003410),
    share 0x96a6743207829a537268215493a4968558764079a46a83211051730 (packedPaletteRows 2 0x131003410),
    share 0x358408397478a591539764627a031914367680456496a1212052830 (packedPaletteRows 1 0x13880),
    share 0x354aa760735693287658282094348367875046825a7621211041530 (packedPaletteRows 1 0x9a00),
    share 0x38a70625a946a3908568935a2175943876854062874951211072630 (packedPaletteRows 2 0x1f4009840),
    share 0x8157a89724a62892a5325901648524a368574a47653640131301720 (packedPaletteRows 0 0x0),
    share 0x673575938430a79862a18a432651a659678540a4829590211241730 (packedPaletteRows 1 0x9840),
    share 0x38a629a272109514538546987a297a387863a065743870411346120 (packedPaletteRows 3 0x4e200b080b810),
    share 0x7a26054a944581928271638670519a56650749697a4971323083210 (packedPaletteRows 0 0x0),
    share 0x02958916416045537684a7823918379a5678407a536361232402510 (packedPaletteRows 0 0x0),
    share 0x895aa60a45297065837041286393694a0786459748a283121451730 (packedPaletteRows 0 0x0),
    share 0x5173487408795346a89692510a7a7956836254396489521a1021370 (packedPaletteRows 0 0x0),
    share 0x4586379053a70694a230a96152839428508964675433621718a1720 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2308_4108 : Classical.choose (branch_form_goal 1 4 [642, 2308, 4108]) :=
  from_hybrid_multiple_tree 1 4 [642, 2308, 4108] treecertify2308_4108 (by decide +kernel)

private def treecertify2308_4114 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    reject 7,
    shareMany (0x216a76433429a2568967583409724752a85874638a4750511083120, (packedPaletteRows 7 0x56800f10034209980548826410d108)) [(0x81642a973a24a859289459730426735286567384483930511067120, (packedPaletteRows 5 0xdc001a1054c02a2415108))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x4a203752579985038149684930a2786a907863543a43a2611647120, (packedPaletteRows 5 0xb8801a10550122240b0a0)) [(0x4a802627379a6530814a637a0245569a50987364458762911349120, (packedPaletteRows 5 0x3420aa02448822240b084))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x7431a809486923475a269214a508a9521868547357a980316731620, (packedPaletteRows 6 0x1b08054404a041488162405108)) [(0x4277559383398274856a22194a031a425668547348a930611061820, (packedPaletteRows 5 0x15a00aa043c881e4115120))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa54038a961329a4896254924730a713670695384367672115801520, (packedPaletteRows 4 0x4e003c81122811120)) [(0xa780783954942a67264a83162a09a25360895374978391513501820, (packedPaletteRows 3 0x26101e8409220))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x43826095569a41327829a46073a29846657904831488315130a5120, (packedPaletteRows 4 0x2d0054821e408f108)) [(0x80392496a8157a23157960a74372854965790483a86a62511408120, (packedPaletteRows 2 0xf8007300))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x8790636543a43865271529480398425150897463a95432117109720, (packedPaletteRows 7 0x3f002a6015220a90454812a2415108)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x309654a7215a30864573a8a473268149879542066979421182015a0, (packedPaletteRows 3 0x1e801f1015840)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3076a6475452903a851457a3694a359182964307398962112107250, (packedPaletteRows 4 0xad0055021a4111204)) [(0x3026779756549a638518a354094583a184092a673a8962112107250, (packedPaletteRows 2 0x2a4809208))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0x285074293167424958792354066a175950968374365743118601820 (packedPaletteRows 6 0x238015a00ac4055022a4415204),
    share 0x25983729427389a06a385a0653494159a2685473346a50117461820 (packedPaletteRows 2 0x1f0811440),
    share 0x904847237925836a527a12103498a98785960374381a31615604520 (packedPaletteRows 2 0x1f100f500),
    share 0x5097975a61683a426353a02798821697759804634a53a2113801520 (packedPaletteRows 1 0x9880),
    share 0xa23287004156499862764a32055a1632609583749533771185a1820 (packedPaletteRows 1 0x9880),
    share 0x6a7a53214867305967852094a3941872809654733697921158a1620 (packedPaletteRows 5 0x78804c2055082a8101404),
    share 0x6849397a3227a086746252130948162a838753643698a0511541720 (packedPaletteRows 1 0x9a00),
    share 0x932674032aa8956742a8950321467a6256980374793641814851920 (packedPaletteRows 1 0x15840),
    share 0x740596a4a313925887520649a365482758960473a34382811706120 (packedPaletteRows 1 0xf880),
    share 0x346a295097240a8294658234615a362896857304579761a11085920 (packedPaletteRows 1 0x7880),
    share 0xa30874275674329275820983a62139a885690374869396115a01520 (packedPaletteRows 1 0xb840),
    share 0x3642757019835aa1638430a62994a82667590483a940a2711947120 (packedPaletteRows 2 0x234007880),
    share 0x8396a6304545071a45851879a2792861427a3905749572611026480 (packedPaletteRows 0 0x0),
    share 0x639574215496083a78567350a98513a702873649892472114061250 (packedPaletteRows 0 0x0),
    share 0x04a9475693265137a286a074895386974872063a58a872113104290 (packedPaletteRows 0 0x0),
    share 0xa469586493567a5a781583270473845147038692634372112102650 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2308_4114 : Classical.choose (branch_form_goal 1 4 [642, 2308, 4114]) :=
  from_hybrid_multiple_tree 1 4 [642, 2308, 4114] treecertify2308_4114 (by decide +kernel)

private def treecertify2308_4116 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    reject 7,
    shareMany (0xa673442725a902589368781964325a969537a874365561011804720, (packedPaletteRows 4 0x3d0016202224130a0)) [(0x5922648a7917340835816861945a492aa5269887692641033052310, (packedPaletteRows 4 0xa980244812204f0a0))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x386642752517280a5a983a134792329697836a74356954011064820, (packedPaletteRows 5 0x11c00aa104500aa6015102)) [(0x7144567996a8932052a87238a54986355786348a576962011041720, (packedPaletteRows 4 0xac201c9012440d120))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x87a9658a45a72390356318264719247867854334769692011031520, (packedPaletteRows 3 0x250092210b102)) [(0xa68592787982370a2695a2489391a62454367874356344011051720, (packedPaletteRows 3 0x370006810b208))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x4963582a739046a894621894351a2758568734643a7582011701620, (packedPaletteRows 6 0xf40134089a011c821e2111102)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x6a378644723a190818396475832a5923a6569728456822011054130, (packedPaletteRows 4 0x9a044c901e440f208)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x287a5687434927066524a8132957a928948a3554736963011051420, (packedPaletteRows 4 0xad00450822804d220)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa39926585228160a739387245a45a879a8675354736761041034120, (packedPaletteRows 2 0x1a4809208)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0x3a92719864286a46a52875203992385758793653746750141031420 (packedPaletteRows 6 0x2b800d8806a1055022a8049220),
    share 0x49763896a3854a2072469913a278a583587634a6794582011041620 (packedPaletteRows 0 0x0),
    share 0x82729346941387a012a65a7829a968246875433a6944a5011056120 (packedPaletteRows 1 0xfc00),
    share 0x71465233875a90837a92847536a658245867434968a632011041920 (packedPaletteRows 2 0x68113402),
    share 0x874996321a680941a85284a7593a568257a36953746962011047120 (packedPaletteRows 3 0x3f002b080f408),
    share 0x4225734394976a8067328a976235819a62867543948a65011051420 (packedPaletteRows 1 0x7880),
    share 0x8a2656867912790491528923758a492a87a53675436a53011036120 (packedPaletteRows 0 0x0),
    share 0x833629769857401a435278a1969218766938747a6354a1052502310 (packedPaletteRows 0 0x0),
    share 0x966521734873927284a29a05865a2874790a5643567a80131461320 (packedPaletteRows 1 0x13880),
    share 0x597248a61805693145aa4827398a6752593a8467345942011307120 (packedPaletteRows 1 0xfa00),
    share 0x9187224862504947385329508a395167347a9854736750161631420 (packedPaletteRows 2 0x234015880),
    share 0x53a47193629360486a757238492a84956548179487a871021052130 (packedPaletteRows 0 0x0),
    share 0x738652a5641980185365426a79a64973938a454a758972011042160 (packedPaletteRows 0 0x0),
    share 0x15547436647a80a3465623a79879638585a3728a925972011021460 (packedPaletteRows 0 0x0),
    share 0x283296a9178402a136595687a293a586a7358456734834011049120 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2308_4116 : Classical.choose (branch_form_goal 1 4 [642, 2308, 4116]) :=
  from_hybrid_multiple_tree 1 4 [642, 2308, 4116] treecertify2308_4116 (by decide +kernel)

private def treecertify2308_4144 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    reject 7,
    reject 7,
    shareMany (0x67a03a32948715432a75964520469a50769483456a3352111906720, (packedPaletteRows 5 0x11a007a403d00a26011102)) [(0x576a7420348819a6923a345920a4599085746385637092111375820, (packedPaletteRows 4 0x6e0056802a4089102))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x7829aa7596459732a395614830146278586473536a9380211041520, (packedPaletteRows 5 0x98408a0134822a210d102)) [(0x23146792925a680179a45436898a71648576a99542764013a053210, (packedPaletteRows 4 0xac201d020e8051108))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x60a3992a8387153682675907a2475a75890463a7843532111609820, (packedPaletteRows 3 0x2680126013102)) [(0x5930a6a32784290a817581740362577089546334915471216586920, (packedPaletteRows 3 0x4f002b4015500)), (0x56a8207982a98327375631a60494a57569048334869961215031720, (packedPaletteRows 1 0x9402))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x8a35245752a8499a684130671492757089645367839970211631820, (packedPaletteRows 6 0xf8015500aa0455012a8049102)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x983054a5a778139697842a473032968a40825697546a42111602530, (packedPaletteRows 2 0x27100f840)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0x8a102494a57534168769605728918a6287059457894942133602310 (packedPaletteRows 4 0x7c201d102a8095402),
    share 0x52381164a99a71497887a90576583435478a6998a64640122053210 (packedPaletteRows 2 0x2b1007204),
    share 0x867240a23454179a2679689250a948725864739a534790311368120 (packedPaletteRows 4 0x5c200d101a810d402),
    share 0x452a6a3059784023159a93401a672980975463a8517931216746520 (packedPaletteRows 1 0xf840),
    share 0x496a7a839251263597754309a82654509874636458a83021174a120 (packedPaletteRows 2 0x268113402),
    share 0x5231a987061543847674a9084586198694735a798a6643122052310 (packedPaletteRows 2 0x271005408),
    share 0x48076733622965a832592048537a621485970463417a3911a107920 (packedPaletteRows 1 0x9880),
    share 0x379642129182407687955386795943812456a7765a4640183503210 (packedPaletteRows 2 0x2b4015880),
    share 0xa763920589368a52384a9078412a674a93065875346851211479320 (packedPaletteRows 0 0x0),
    share 0x4372a060795324785262a4502a476156089473648739a8111536820 (packedPaletteRows 0 0x0),
    share 0x362993a2875143a325a76042a9571668790453415a3750118469820 (packedPaletteRows 1 0x11840),
    share 0x2648334967a54276a8a3720892a85178960453a4639855111079620 (packedPaletteRows 2 0xb4007880),
    share 0xa403871593186785267043a565741972940a6339a484a2152603210 (packedPaletteRows 0 0x0),
    share 0x7456a29563147092485670a948369a03a427853a584872111035260 (packedPaletteRows 0 0x0),
    share 0x3446a759032751537860893a9753688a02695468297572114104230 (packedPaletteRows 0 0x0),
    share 0x03a9539756128484327082a973946a94750a3845736842111a07520 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2308_4144 : Classical.choose (branch_form_goal 1 4 [642, 2308, 4144]) :=
  from_hybrid_multiple_tree 1 4 [642, 2308, 4144] treecertify2308_4144 (by decide +kernel)

private def treecertify2308_4176 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x374a598296a09355984a814037126a875783648a549460211371520, (packedPaletteRows 6 0x1f800f4026904344826210d102)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0x49807a25573a260849769540a2163950897364769436a2111345720 (packedPaletteRows 3 0x54c0222415102),
    reject 7,
    shareMany (0x572a3a804380495917467860238695a3490875a2465692111572430, (packedPaletteRows 4 0x3d001d201e8115220)) [(0x683097334529a877285a804963917a834a290675465a72111604230, (packedPaletteRows 3 0x2e80169011404)), (0x693077334a80496a1957258a9378562342a57609456592111602430, (packedPaletteRows 1 0x11408))] [color 0x956a96637703844a839839a523175298a25764567502111206430, color 0x5734a94a889350a1549967023573a02a746894659762111062430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0x4187a5857669342925649a238779a8a069785463754852011401620 (packedPaletteRows 2 0xf1007402),
    reject 7,
    share 0x892548679a6039464928714035138725567384563893a0211751620 (packedPaletteRows 2 0x2a9013408),
    share 0x9a6a726389384a2148572173497961809573646589a572011306820 (packedPaletteRows 3 0x5520128415404),
    reject 7,
    share 0x87324a92584965a827613709197a5360987354368a49a0211531820 (packedPaletteRows 3 0x3f0013100f402),
    share 0x6723a4674692503938522193071547980975648397a3a8411081620 (packedPaletteRows 0 0x0),
    share 0x986a298a3453217723452a459886532a068a3435647541071706120 (packedPaletteRows 1 0xda00),
    share 0x493aa427283649a2a5895273168632659073849375a861016051920 (packedPaletteRows 1 0x9880),
    reject 7,
    share 0xa2734968469259328651a047154728675904838a576570311831920 (packedPaletteRows 0 0x0),
    share 0x537946784a2398769a2981453158271530847946753982061051620 (packedPaletteRows 1 0x15a00),
    share 0xa374923564957512a458a4968967a34680a37567823372011068190 (packedPaletteRows 0 0x0),
    share 0xa37859456284384a21569a731946a750729648479186720161052a0 (packedPaletteRows 0 0x0),
    share 0x73486359a7532859a77182a41a258950a4839763745982011401320 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2308_4176 : Classical.choose (branch_form_goal 1 4 [642, 2308, 4176]) :=
  from_hybrid_multiple_tree 1 4 [642, 2308, 4176] treecertify2308_4176 (by decide +kernel)

private def treecertify2308_4228 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x93a480737749a3262589a61398071596a8825a47465872011641230, (packedPaletteRows 4 0x3a101d02124409208)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0x31957785286310978a414a026879596443a2576a523922014635180 (packedPaletteRows 4 0x8c202604068055220),
    shareMany (0x531a7948a936287243a668530747839556a8918274a641021051230, (packedPaletteRows 5 0xfa009c203d02264815208)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 7,
    reject 7,
    share 0x42866a491829a54752969a058273678378046554361a71317301420 (packedPaletteRows 2 0xaa001410),
    share 0x8125697a63704a82894797852a9a82365a963774356560411301420 (packedPaletteRows 2 0xf0803408),
    reject 7,
    reject 7,
    share 0x82a6059398246659a894132a07165927785364436a5577011431820 (packedPaletteRows 3 0x17000f0805420),
    share 0x728937484451329195a296a283072369a78763546a4645011058120 (packedPaletteRows 1 0x15a00),
    share 0x75a43a6379835424927a16432908986a8763545697a6a2011051720 (packedPaletteRows 1 0x11840),
    share 0x74a3852586927342a673249a05169a28785463594a89a3011061720 (packedPaletteRows 1 0xd840),
    reject 7,
    reject 7,
    share 0x922a04137968a8a592453129076594728754631634aa37018451820 (packedPaletteRows 1 0xb810),
    share 0x6435857632319a49786a2a0983a813579601545a967471722015630 (packedPaletteRows 0 0x0),
    reject 7,
    share 0x7539768a4358996a432316a4078236a74965816a519471022012530 (packedPaletteRows 0 0x0),
    share 0xa59836723a7647214384367509369a81948a176459a471022015230 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2308_4228 : Classical.choose (branch_form_goal 1 4 [642, 2308, 4228]) :=
  from_hybrid_multiple_tree 1 4 [642, 2308, 4228] treecertify2308_4228 (by decide +kernel)

private def treecertify2308_4232 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    branch [
    color 0x379748a30862374569285196043a3752697a48a76452114051230,
    color 0x594886277309a6a35499173286a386a7852495468702411201530,
    color 0x40a798677913588326830a927567a86950a424659552311204130,
    color 0x4956879681571a832a20498373a69879a25644656702511204130,
    color 0x7348471729850a8239605968437a164a0641967a6451322051230,
    color 0x683a743285973a5429876890339a60a8726456457412411061230,
    share 0x78b257a7632890569463a0b7294a5a465b7826458b1231104a130 (packedPaletteRows 2 0x274009810),
    color 0x377648235a39684975962a8039357a29045765649412411062130,
    color 0x0569a4725697244728381560a68937409863a1a98423115301720,
    color 0x086458a469a34a31657106829719473a9084698a8613227207310,
    color 0x08457294572a796a543709812a3865389046768aa923114103520,
    color 0x46937332756a782a9831976056a840a72864549a6452118051230],
    share 0x9077aa48434127512967280394658a658903748936a455211308120 (packedPaletteRows 3 0x56800f080d204),
    shareMany (0x3587673426902a738602698a419458840937564a9179a2115105320, (packedPaletteRows 4 0x5e003e802a8055204)) [(0x3627aa3845902835470589421a98678709436a439a7942116106320, (packedPaletteRows 3 0x37001f400b240)), (0x3567294980a417273565298a31a86583549a0741587972116036420, (packedPaletteRows 1 0x15840))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x347a2598352347648514a6207915a880796354593a86a0211871320, (packedPaletteRows 3 0x2500aa4415204)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0x285aa49721308656125806947a233689a674857634558341170a120 (packedPaletteRows 2 0x268211402),
    share 0xa32694031897426562795a3408958370985364456a96412178a1720 (packedPaletteRows 3 0x4610028087402),
    share 0x5a8a423738254919566302a478468a7689045331769941215703120 (packedPaletteRows 4 0x6c0805042a8095402),
    share 0x8a9648736732852497127a0496193570896354946a33402115a1820 (packedPaletteRows 3 0x57002a8415404),
    share 0x4a930a5382094684579541726a396a7689530481473062116731820 (packedPaletteRows 3 0x2e042a8095402),
    share 0x9247a408004328a67a5413a675921396768953043743a8211961820 (packedPaletteRows 1 0xba00),
    share 0x7a2984326358407a28746410a3297629786354935a7460511591820 (packedPaletteRows 1 0x7840),
    share 0x9735640a514278371a288256a938a9586903748a964a30211975120 (packedPaletteRows 1 0x9840),
    share 0x529a8457323a80969506572a18927636407a9567354791411064320 (packedPaletteRows 1 0x15a00),
    share 0x980585a7339646a27842719a85932a76895304514733a2116401620 (packedPaletteRows 1 0x9810),
    share 0x578438546a92092a813a42761565937869530413a89a90217147820 (packedPaletteRows 2 0x1b0807810),
    share 0x23659a8640451784973569503a836aa143687937498871722012450 (packedPaletteRows 0 0x0),
    share 0xa46505363749841765236a7058218359840316384699717220124a0 (packedPaletteRows 0 0x0),
    share 0x9483965537408625a705167a988a563689a4277a624472113021350 (packedPaletteRows 0 0x0),
    share 0xa5539689412701a743734805a696830537892a87a69372411025140 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2308_4232 : Classical.choose (branch_form_goal 1 4 [642, 2308, 4232]) :=
  from_hybrid_multiple_tree 1 4 [642, 2308, 4232] treecertify2308_4232 (by decide +kernel)

private def treecertify2308_4240 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x5a37a64899673026487321938532587a48265a79546872011051430, (packedPaletteRows 2 0x27080d220)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0x3466a3545592407783a92a798491a60793a26581735972112061340 (packedPaletteRows 3 0x568017080d220),
    shareMany (0x3425653766432a984557861991a738897203457a853182011047260, (packedPaletteRows 3 0x2502128053208)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0x37649a324a1071375a592436926754608954735896aa42011569120 (packedPaletteRows 3 0x3f001e8051204),
    share 0x682750859294a733a627312405164a25586473973867a0a11361820 (packedPaletteRows 3 0x4700128811420),
    share 0x89a535047a6274954a72734208685370985364419850321138a1920 (packedPaletteRows 3 0x4f001b0813420),
    share 0x49a973a2686732189782459624768565890473a184357101504a120 (packedPaletteRows 3 0x1d40268113402),
    share 0x7843095a59a3053986810267127a85608974539748aa52311671920 (packedPaletteRows 1 0x9c00),
    share 0xa987456391684128632347594a597275980463573a88420110a7120 (packedPaletteRows 2 0xf0813402),
    share 0x833459874a2697172168976243952a6868790453438461015035120 (packedPaletteRows 1 0x5840),
    share 0x47a8684597962348259a319a041a6238785364347a89a0211301720 (packedPaletteRows 0 0x0),
    share 0x972a7435a362957458928312476a3858790364896a5a41014081920 (packedPaletteRows 2 0xb4007840),
    shareMany (0x764380aa3a941525718592366a2957586904731936a352018768120, (packedPaletteRows 2 0x134013840)) [] [exclude, exclude],
    share 0x5687246273a849527691402812538968095374739654a0311951620 (packedPaletteRows 1 0x11a00),
    share 0xa94738a164985986a25326a43689726759038485739532011047120 (packedPaletteRows 1 0x9a00),
    share 0x738565964260726a78487a5159143aa14583974a893371022014260 (packedPaletteRows 0 0x0),
    share 0x84a65614357095798a59a3261387566237a4897a981372014021450 (packedPaletteRows 0 0x0),
    share 0x358596aa3860576a434273192346895419786a67a48471022012530 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2308_4240 : Classical.choose (branch_form_goal 1 4 [642, 2308, 4240]) :=
  from_hybrid_multiple_tree 1 4 [642, 2308, 4240] treecertify2308_4240 (by decide +kernel)

private def treecertify2308_4354 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    share 0x34a6378211753a09716405649a8372a439974a26867645219052130 (packedPaletteRows 2 0x2b8011880),
    share 0x58375908249768a69234941a0537a792a6470825456723211061830 (packedPaletteRows 1 0x3410),
    share 0x8794856a59306723a7642137a8139a8456a08297456a60211291530 (packedPaletteRows 1 0xfc00),
    reject 7,
    reject 7,
    share 0x78827a462134968915830a96375436749a4a0728a78645211052130 (packedPaletteRows 1 0x15810),
    shareMany (0x5334a9a9291824725a81786150a45763876509344594a1628036210, (packedPaletteRows 1 0xf810)) [] [exclude, exclude, exclude, exclude],
    share 0x648a74082a256939a7357309863958a7589702a6645451211061230 (packedPaletteRows 0 0x0),
    reject 7,
    reject 7,
    share 0x599338a3817a918476764a9203a7658245076289645870211245130 (packedPaletteRows 2 0x17400d810),
    share 0x7584a7076981a43a93612509785819a6639805a7456461322052310 (packedPaletteRows 0 0x0),
    reject 7,
    share 0x258634647a3829726408159763587a197918054645a643129051230 (packedPaletteRows 0 0x0),
    share 0x73478913158064a93727936048926837081496a56a5645122052130 (packedPaletteRows 0 0x0),
    share 0x6a05084a720162897a9657a3815948734785930a654851322394210 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2308_4354 : Classical.choose (branch_form_goal 1 4 [642, 2308, 4354]) :=
  from_hybrid_multiple_tree 1 4 [642, 2308, 4354] treecertify2308_4354 (by decide +kernel)

private def treecertify2308_4360 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    share 0x3a92435827a658048926810497235a391935a7637459401617a1620 (packedPaletteRows 5 0xb8807c2015202a8415402),
    share 0x3a477546382039595a4751897294815682a34778a43180211206a90 (packedPaletteRows 4 0xae0036202a900d404),
    share 0x3064487295829318936912740576848506a7394a678951215306a20 (packedPaletteRows 2 0x1f1015402),
    share 0x34a9346854863796a1520a8493657a023a756981957951212702140 (packedPaletteRows 3 0x57001b1009420),
    share 0x3275966935a4801481570473a5965a838a407329368971212042150 (packedPaletteRows 2 0x1b1015840),
    share 0x18823575939a612517634679a8026a4536795865743930241408120 (packedPaletteRows 1 0xf880),
    share 0x8a494665296128437a19285376578a185704a656734740231305120 (packedPaletteRows 0 0x0),
    share 0x37623a7655a497285a098364126498897304a54a935941211086720 (packedPaletteRows 1 0xb840),
    share 0x14a5a83829235719545a60497296a893471a8565743430261706120 (packedPaletteRows 1 0x11880),
    share 0x36158374238a18469a74596203a736970652845179a680214257130 (packedPaletteRows 1 0x15a00),
    share 0x5a79756243761098369592a05714a802a74169986a4461233012350 (packedPaletteRows 0 0x0),
    share 0x2a6391563857974a814518a70657a60748a53986549981322043210 (packedPaletteRows 0 0x0),
    share 0x4a6785758016a71a49342018959863069478a585746961232302710 (packedPaletteRows 0 0x0),
    share 0x4868641375a097394556749082a586096728149274a892133021350 (packedPaletteRows 0 0x0),
    share 0xa8060a482701962385398256a794757398610a56734971241534120 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2308_4360 : Classical.choose (branch_form_goal 1 4 [642, 2308, 4360]) :=
  from_hybrid_multiple_tree 1 4 [642, 2308, 4360] treecertify2308_4360 (by decide +kernel)

private def treecertify2308_4368 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    share 0x5176374a23289a07432635876a89563768459a9a854642011051230 (packedPaletteRows 3 0x5620068115402),
    share 0x493584074a6132812879906274a6597596038486943682511735120 (packedPaletteRows 2 0xf8015840),
    share 0x58386a372941380a98a9742545629a70965483a7463692011457120 (packedPaletteRows 3 0xd10228111402),
    share 0x8124953673564983a273a0956a879270958463543a8450211687120 (packedPaletteRows 3 0x5620068415408),
    share 0x29378a45314a892a1926a5203852639796580374569837611075120 (packedPaletteRows 0 0x0),
    share 0x94a2257565a78102374938924a69384248957a45736871061036120 (packedPaletteRows 0 0x0),
    share 0x245a649688592a0327549732189257a367495845736781011036420 (packedPaletteRows 1 0xd880),
    share 0x53372682a798254587a6491225946aa985043764735941011036820 (packedPaletteRows 1 0x11880),
    share 0x3a74435298297629a4910a3816a534a780534943765960211581720 (packedPaletteRows 2 0x1f400b880),
    share 0x652aa57126483a172649027842675957890463846a5780311345120 (packedPaletteRows 1 0x13a00),
    share 0x936467765259028153513487549386478936a18a476371022014250 (packedPaletteRows 0 0x0),
    share 0x637513784269a294866a135734a697a594038158739471022051260 (packedPaletteRows 0 0x0),
    share 0x2356369947a856a738568219842a76713a0549a8937471024012360 (packedPaletteRows 0 0x0),
    share 0x68657a2821946193a87849a527a9459475063845736a63011037120 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2308_4368 : Classical.choose (branch_form_goal 1 4 [642, 2308, 4368]) :=
  from_hybrid_multiple_tree 1 4 [642, 2308, 4368] treecertify2308_4368 (by decide +kernel)

private def treecertify2308_4612 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    share 0x623708479593a21a574634826a098a6527786354a479a1015438120 (packedPaletteRows 1 0xb840),
    shareMany (0x27976a53084239a647523694210823958763549387aa81016541720, (packedPaletteRows 2 0x171009840)) [] [exclude, exclude, exclude],
    share 0x67373212a392467897a4a1930221a598685374954a8a44016801620 (packedPaletteRows 1 0xb880),
    reject 7,
    reject 7,
    share 0x54283a6792643a68729a8324052a4698785463659a1481017901720 (packedPaletteRows 1 0xf840),
    share 0x36a67130571a44539a27a4398682946348910798765641522052130 (packedPaletteRows 0 0x0),
    share 0x53664175a9405723978678a36246a318183547285a9871024201560 (packedPaletteRows 0 0x0),
    reject 7,
    share 0x78642830367983526415a3064981439590a87694728642511051230 (packedPaletteRows 0 0x0),
    share 0x67a8458847316694322345690aa39472539186965a7371021205140 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2308_4612 : Classical.choose (branch_form_goal 1 4 [642, 2308, 4612]) :=
  from_hybrid_multiple_tree 1 4 [642, 2308, 4612] treecertify2308_4612 (by decide +kernel)

private def treecertify2308_4616 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    share 0xa96957042384a215716a63a40972387578960354a68471215039120 (packedPaletteRows 1 0x11840),
    share 0x387548a59691428136728a2367057963a478957635446021150a120 (packedPaletteRows 2 0xf1013840),
    share 0x8260634a3345872a87467490a2a5796795038454a63731211081620 (packedPaletteRows 1 0x13880),
    share 0x59448a02483572185737120a96a79676980354639a4a62115034820 (packedPaletteRows 1 0x11840),
    share 0xa3660a02494535974a97a38162628775968304873a4342115891520 (packedPaletteRows 0 0x0),
    share 0x8546397398542a4628927086a1a7167689035459a14460213157320 (packedPaletteRows 1 0x7840),
    share 0x62763949a342078296289a716473288697530441a73a45115081520 (packedPaletteRows 1 0x7880),
    share 0x43607a95164583a38967639071a239a276058479514872112042530 (packedPaletteRows 0 0x0),
    share 0x846567a535047194a6031928a7a89170529864973646723112035a0 (packedPaletteRows 0 0x0),
    share 0xa5696a373150917986042738a582a484206a9749786672311042130 (packedPaletteRows 0 0x0),
    share 0x695865413642a48a7104a36789348789730256a7391372512105240 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2308_4616 : Classical.choose (branch_form_goal 1 4 [642, 2308, 4616]) :=
  from_hybrid_multiple_tree 1 4 [642, 2308, 4616] treecertify2308_4616 (by decide +kernel)

private def treecertify2308_4624 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    share 0x5a8094392863524467a574309897381a7598036457aa41216071520 (packedPaletteRows 2 0xf100d840),
    share 0x6894988a7531a29147627a5403a23756567a8975346350211608120 (packedPaletteRows 0 0x0),
    share 0x79840632484152918456679a32735665970384967a45a2011387120 (packedPaletteRows 1 0x7880),
    shareMany (0x9866044a9a327912537a325627a8647695048353a69341018578120, (packedPaletteRows 0 0x0)) [] [exclude, exclude],
    share 0xa379240465308456826a79413986727895630487593691211037520 (packedPaletteRows 1 0x15880),
    share 0x26490a7198352a1648572a4962785a758903645a3683a4011967120 (packedPaletteRows 0 0x0),
    share 0x56763848395a69a837a1927618a49267950483a5743792011301520 (packedPaletteRows 0 0x0),
    share 0x936627348089aa7385543961164a734a9652787541a872012104230 (packedPaletteRows 0 0x0),
    share 0x946a3277304568a5495278916589a1369487a2186a4472013102350 (packedPaletteRows 0 0x0),
    share 0x65798467308459a5325369282571364937a61864897371021201450 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2308_4624 : Classical.choose (branch_form_goal 1 4 [642, 2308, 4624]) :=
  from_hybrid_multiple_tree 1 4 [642, 2308, 4624] treecertify2308_4624 (by decide +kernel)

private def treecertify2308_4864 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    share 0xa23527436a281571696437a09298a76576980354978851415034120 (packedPaletteRows 1 0x15880),
    share 0xa861374132590954824279068a79a58679a153567438902413a7120 (packedPaletteRows 1 0x3840),
    share 0x478563821067596537569480a17643341a98757a483851022314260 (packedPaletteRows 0 0x0),
    share 0x685a43939478a5264774302993a72676950384a7956841211061520 (packedPaletteRows 0 0x0),
    reject 7,
    reject 7,
    share 0x3298448153a137a86a9043729a657276890453a5768850211469120 (packedPaletteRows 1 0xd810),
    share 0x836a65034659774319243a05279531a5718694496a7571022142630 (packedPaletteRows 0 0x0),
    reject 7,
    share 0x179497851968376106a827345867344628059a928a5642314052130 (packedPaletteRows 0 0x0),
    share 0x67856630149348972437a05192453858a47691796a8471022512630 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2308_4864 : Classical.choose (branch_form_goal 1 4 [642, 2308, 4864]) :=
  from_hybrid_multiple_tree 1 4 [642, 2308, 4864] treecertify2308_4864 (by decide +kernel)

private def treecertify2308_5122 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    share 0x456357856031967781a49402a6672498a3804951957971223012360 (packedPaletteRows 0 0x0),
    reject 7,
    share 0x66502854387605a27974315a96a94385849623079a8372113041250 (packedPaletteRows 0 0x0),
    share 0x68a9952a305616514a7490268334658908a3495237a472114302160 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2308_5122 : Classical.choose (branch_form_goal 1 4 [642, 2308, 5122]) :=
  from_hybrid_multiple_tree 1 4 [642, 2308, 5122] treecertify2308_5122 (by decide +kernel)

private def treecertify2308_5124 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    share 0x564983a63231069597187942a6465a7884735134758871021204360 (packedPaletteRows 0 0x0),
    reject 7,
    share 0x648781a093a48346a72a73096582534770184691658641522052130 (packedPaletteRows 0 0x0),
    share 0x88170a74596087549124a5691352346a85760994538691322032710 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2308_5124 : Classical.choose (branch_form_goal 1 4 [642, 2308, 5124]) :=
  from_hybrid_multiple_tree 1 4 [642, 2308, 5124] treecertify2308_5124 (by decide +kernel)

private def treecertify2308_5128 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    share 0x993328768045692864a3051479a6586309a78454736a82151701320 (packedPaletteRows 0 0x0),
    share 0x54676904343a838a47831706921395978a01566987aa71222016430 (packedPaletteRows 0 0x0),
    share 0x55603269478a582a67a347810595837940236a4a769672113041250 (packedPaletteRows 0 0x0),
    share 0x48a76930826543794253942178a3797538a6044693a952115801620 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2308_5128 : Classical.choose (branch_form_goal 1 4 [642, 2308, 5128]) :=
  from_hybrid_multiple_tree 1 4 [642, 2308, 5128] treecertify2308_5128 (by decide +kernel)

private def treecertify2308_5136 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    share 0x6925982a4a546a56138a2794387a927105896447635651031307120 (packedPaletteRows 0 0x0),
    share 0x4865976a354699354152387a479a5168a407937a284372013102650 (packedPaletteRows 0 0x0),
    share 0x495476a836a75589615732141358944268039767298372013102650 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2308_5136 : Classical.choose (branch_form_goal 1 4 [642, 2308, 5136]) :=
  from_hybrid_multiple_tree 1 4 [642, 2308, 5136] treecertify2308_5136 (by decide +kernel)

private def treecertify2308_5248 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    share 0x445619623684a73a82875906973a858904753135792571021231460 (packedPaletteRows 0 0x0),
    reject 7,
    share 0x56a7654892792341834a091576598339620874138a6472014136250 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2308_5248 : Classical.choose (branch_form_goal 1 4 [642, 2308, 5248]) :=
  from_hybrid_multiple_tree 1 4 [642, 2308, 5248] treecertify2308_5248 (by decide +kernel)

private def treecertify2308_5376 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    share 0x884537215426079a1516897347926a6578940356734a120a1348520 (packedPaletteRows 0 0x0),
    reject 7,
    share 0x60938714a65378a448379605654238a06731295982a872151209140 (packedPaletteRows 0 0x0),
    share 0x2649825309a9158767a93184578a3185a6720936745781042456210 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2308_5376 : Classical.choose (branch_form_goal 1 4 [642, 2308, 5376]) :=
  from_hybrid_multiple_tree 1 4 [642, 2308, 5376] treecertify2308_5376 (by decide +kernel)

private def treecertify2308_6160 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    ]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2308_6160 : Classical.choose (branch_form_goal 1 4 [642, 2308, 6160]) :=
  from_hybrid_multiple_tree 1 4 [642, 2308, 6160] treecertify2308_6160 (by decide +kernel)

private def treecertify2308_6272 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    ]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2308_6272 : Classical.choose (branch_form_goal 1 4 [642, 2308, 6272]) :=
  from_hybrid_multiple_tree 1 4 [642, 2308, 6272] treecertify2308_6272 (by decide +kernel)

private def treecertify2308_6656 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    ]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2308_6656 : Classical.choose (branch_form_goal 1 4 [642, 2308, 6656]) :=
  from_hybrid_multiple_tree 1 4 [642, 2308, 6656] treecertify2308_6656 (by decide +kernel)

private def treecertify2308_7168 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    ]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2308_7168 : Classical.choose (branch_form_goal 1 4 [642, 2308, 7168]) :=
  from_hybrid_multiple_tree 1 4 [642, 2308, 7168] treecertify2308_7168 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2308 : Classical.choose (branch_form_goal 1 5 [642, 2308]) := by
  apply from_cover_form_goal 1 4 [642, 2308] [3088, 3200, 4108, 4114, 4116, 4144, 4176, 4228, 4232, 4240, 4354, 4360, 4368, 4612, 4616, 4624, 4864, 5122, 5124, 5128, 5136, 5248, 5376, 6160, 6272, 6656, 7168] [4, 4, 0, 8, 0, 0, 0, 0, 8, 0, 8, 8, 8, 0, 0, 0, 0, 8, 8, 0, 0, 0, 8, 8, 0, 0, 0, 8, 8, 0, 0, 0, 0, 0, 8, 8, 0, 0, 0, 8, 0, 0, 0]
  · decide +kernel
  · apply (Classical.choose_spec (cover_form_goal 1 4 [642, 2308] [3088, 3200, 4108, 4114, 4116, 4144, 4176, 4228, 4232, 4240, 4354, 4360, 4368, 4612, 4616, 4624, 4864, 5122, 5124, 5128, 5136, 5248, 5376, 6160, 6272, 6656, 7168])).mpr
    intro m hm ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (Classical.choose_spec (branch_form_goal 1 4 [642, 2308, 3088])).mp certify2308_3088 ht
    · exact (Classical.choose_spec (branch_form_goal 1 4 [642, 2308, 3200])).mp certify2308_3200 ht
    · exact (Classical.choose_spec (branch_form_goal 1 4 [642, 2308, 4108])).mp certify2308_4108 ht
    · exact (Classical.choose_spec (branch_form_goal 1 4 [642, 2308, 4114])).mp certify2308_4114 ht
    · exact (Classical.choose_spec (branch_form_goal 1 4 [642, 2308, 4116])).mp certify2308_4116 ht
    · exact (Classical.choose_spec (branch_form_goal 1 4 [642, 2308, 4144])).mp certify2308_4144 ht
    · exact (Classical.choose_spec (branch_form_goal 1 4 [642, 2308, 4176])).mp certify2308_4176 ht
    · exact (Classical.choose_spec (branch_form_goal 1 4 [642, 2308, 4228])).mp certify2308_4228 ht
    · exact (Classical.choose_spec (branch_form_goal 1 4 [642, 2308, 4232])).mp certify2308_4232 ht
    · exact (Classical.choose_spec (branch_form_goal 1 4 [642, 2308, 4240])).mp certify2308_4240 ht
    · exact (Classical.choose_spec (branch_form_goal 1 4 [642, 2308, 4354])).mp certify2308_4354 ht
    · exact (Classical.choose_spec (branch_form_goal 1 4 [642, 2308, 4360])).mp certify2308_4360 ht
    · exact (Classical.choose_spec (branch_form_goal 1 4 [642, 2308, 4368])).mp certify2308_4368 ht
    · exact (Classical.choose_spec (branch_form_goal 1 4 [642, 2308, 4612])).mp certify2308_4612 ht
    · exact (Classical.choose_spec (branch_form_goal 1 4 [642, 2308, 4616])).mp certify2308_4616 ht
    · exact (Classical.choose_spec (branch_form_goal 1 4 [642, 2308, 4624])).mp certify2308_4624 ht
    · exact (Classical.choose_spec (branch_form_goal 1 4 [642, 2308, 4864])).mp certify2308_4864 ht
    · exact (Classical.choose_spec (branch_form_goal 1 4 [642, 2308, 5122])).mp certify2308_5122 ht
    · exact (Classical.choose_spec (branch_form_goal 1 4 [642, 2308, 5124])).mp certify2308_5124 ht
    · exact (Classical.choose_spec (branch_form_goal 1 4 [642, 2308, 5128])).mp certify2308_5128 ht
    · exact (Classical.choose_spec (branch_form_goal 1 4 [642, 2308, 5136])).mp certify2308_5136 ht
    · exact (Classical.choose_spec (branch_form_goal 1 4 [642, 2308, 5248])).mp certify2308_5248 ht
    · exact (Classical.choose_spec (branch_form_goal 1 4 [642, 2308, 5376])).mp certify2308_5376 ht
    · exact (Classical.choose_spec (branch_form_goal 1 4 [642, 2308, 6160])).mp certify2308_6160 ht
    · exact (Classical.choose_spec (branch_form_goal 1 4 [642, 2308, 6272])).mp certify2308_6272 ht
    · exact (Classical.choose_spec (branch_form_goal 1 4 [642, 2308, 6656])).mp certify2308_6656 ht
    · exact (Classical.choose_spec (branch_form_goal 1 4 [642, 2308, 7168])).mp certify2308_7168 ht

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2_H3_R1_H2_R1_H2_R1.H3 := by
  apply (Classical.choose_spec (cover_form_goal 1 5 [642] [2308])).mpr
  intro m hm ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl
  · exact (Classical.choose_spec (branch_form_goal 1 5 [642, 2308])).mp certify2308 ht
