import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1

/-! Verify a bounded group of outside-star outside-star colorings. -/

open E19OutsideBoundedCoverage E19OutsideBoundedTree
open E19OutsideHybridTree (from_hybrid_multiple_tree)

private def packedPaletteRows : Nat → Nat → List (Nat × Nat)
  | 0, _ => []
  | n+1, bits => (bits &&& 8191, (bits >>> 13) &&& 15) :: packedPaletteRows n (bits >>> 17)

private def treecertify2576_3136 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    color 0x30484a36592785a5714946301a78463022859a671752118603240,
    color 0x45093061584357a715964a869a17226a78428a398771203324510,
    color 0x74569048a5365a92740836736a8942419a7382749512105713260,
    color 0x453a314257905892737064a3a860687246459a781792115604230,
    color 0x3856491154a9a97458a76a2637846078576823492701223306410,
    color 0x738564aa92652281964205896783a09a61554376a411347073120,
    color 0x6a705123592468369448a65453754238697a4283381910707a210,
    color 0x3a1546953774384a2998a2837a9467805925a4876701221015430,
    color 0x4196354532a0893130947578a96068724245769a8772115604230,
    color 0x94737a2a93a256a9870524832891487164a345765816103061720,
    color 0x35947345a78a6768a364803a312676854124589a2701221014530,
    color 0x52493872913926837a0165845378352a69765843a816704045210,
    color 0x3a45268493257587926786718a316584974a3691970120a016420,
    color 0x5876353971a6864501a4545276967489a29a48169a12302023850,
    color 0x38447a2508359764a489671256416503a6a523179702172618340,
    color 0x380496256a652574a89487a72953446537aa3985a711201019620,
    color 0x35642395a88491497640a37a97546671373a81562701225603140,
    color 0x8236a44a68032a865965078492a943a7651783947917251014320,
    color 0x3474536534a0996880a7658729406781392581732711225603140,
    color 0x49a321753a68a9716098718649a067853357869a2751224403510,
    color 0x4653985489a7864a9a730a5127436750812a69352701221315640,
    color 0x32496548432a3489905a875162956a934185a3648701201615320,
    color 0x3504522536739679a8a467886479a468731a84699712105014320,
    color 0x459376753230a85719a6589693847682521946571702114406230,
    color 0x37047965928a5458a32a68962a7568439a4587139712107016520,
    color 0x46137085495793516aa637648122685439285764a701207324510,
    color 0x40230885496a745a58629392a71165748a1693479772103318420,
    color 0x46537958a0424a1996a487846a386520931586921702113326540,
    color 0x3243953887a71426a78464a567916897365a92135702105613240,
    color 0x54a49735798059a3620684a61528706347481a621623117204350,
    color 0x8454279805a65387a03693691a79570687a695182613221104530,
    color 0x600a84974182495a9a726732619357648a1496385612301837420]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2576_3136 : Classical.choose (branch_form_goal 1 3 [52, 196, 2576, 3136]) :=
  from_hybrid_multiple_tree 1 3 [52, 196, 2576, 3136] treecertify2576_3136 (by decide +kernel)

private def treecertify2576_3200 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    color 0x35704358445261a69871769881937693a64875939721204023510,
    color 0x32504736a75648a3658863a8a197396581297a524711204021530,
    color 0x43207589a8469795645728a819a62a68743643796512301013420,
    color 0x3492a53a85964637895607875640682798a196727912431012340,
    color 0x4a91328365614675a835728a9478690737536a895701224403610,
    color 0x352046a645372a7584947a88a3176761894845a66712103031520,
    color 0x3520418a45396794a8a8297769896475286374a56712103032410,
    color 0x4560374a851269a78502a269a431648573859674a772103314520,
    color 0x34504364951a762529a368792641657836a39587a772104013520,
    color 0x987364254a9823769a05a8652184767395a43657a511204071920,
    color 0x3524394685736a687994270695182687471483961702115054320,
    color 0x8363a975497125128a0651843652a9867a8479639612704043210,
    color 0x35148364253a77965aa79879634a6259194715684701204021530,
    share 0x8b2594734b61845603a8732879554793698764256711602023410 (packedPaletteRows 12 0xac2046012a8817410aa042d012a8055280a92054822a4095202),
    color 0x3a74734668a9548784209569184253897192637a6702116052340,
    color 0x3284095a45362a647909167753a2896a7514689a6711203831420,
    color 0x3794215385a97637a810846a84691643749856372701225504310,
    color 0xa353764909274965a374086587a84a39228416356511251028370,
    color 0x58a7592669203985076854a8237960a4536517847a14213304120,
    color 0x37548147536924a3647988a5964160837a9325712701225601340,
    color 0x3454919564072a89a034887623a1638a96a378192701225563140,
    color 0x3a568a24571976851376048193676083259347a86701294423510,
    color 0x35047a9825436a92878396775921a4687136549a6712105031420,
    color 0x325413a49560848a967469a1a97846823896a5236702115503240,
    color 0x3764325a05437859a620896497a967052a9514874712114602530,
    color 0x4813566495708a619847a3957212687a474a25635701235302610,
    color 0x320467894576a49aa527878a1639648525a384966712103032410,
    color 0x3294755953a71a86643a81a4639469028a5814698702115604230,
    color 0x3557491468a81a27239a09a2837769031a5348976702154413520,
    color 0x410485983576156a7472a546542a9a763a3297868621309032140,
    color 0x805437a5a2825a969624774618945796a694a1583612331104520,
    color 0x6247763481a4a951078598159a6a59423938647a5612306032410]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2576_3200 : Classical.choose (branch_form_goal 1 3 [52, 196, 2576, 3200]) :=
  from_hybrid_multiple_tree 1 3 [52, 196, 2576, 3200] treecertify2576_3200 (by decide +kernel)

private def treecertify2576_3328 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    color 0x345031457952687a8936378a846a3671589a4671a721204021530,
    color 0x38096457a54638634a8906a2a173916274848512a771205521430,
    color 0x3580474355a36a673898a171467a22671582a8966741204021530,
    color 0x37905146a5874a269583a91413726537959463274761204023510,
    color 0x32409749a6857a418656867835995364286753495711207023410,
    color 0x3840959374a5894836637a9526a732671485a628a711205021430,
    color 0x649a8293592712143a0a684564334829776a24898a17105056210,
    color 0x3980457374256439568a3647398265a915617894a711207021530,
    color 0x37589567a4265a4608431631798269834953a4764711207023510,
    color 0x352894a70594776945a492641a3688605a2763a86712113302540,
    color 0x3468946785347a7948589a0725a19651819325672701223031640,
    color 0x308a75469452329748a862069374670856145a875712113306420,
    color 0x394385a624795a389483665179316274874561895701205021430,
    color 0x3a5a1537740865160638a8764a196805342389576721224403510,
    color 0x39472459536a85167460216287956789461348798702113034520,
    color 0x3760854324895a6839038769567a31627489a6715741205a21430,
    color 0x3895753424786546a10a46546378962356578a13a711207023140,
    color 0x380a5471254899356aa9867a79616275875948a16741204021530,
    color 0x36071584947a526783961749a38a6938225849674751204023510,
    color 0x328474955625a192406a7a79538965a74146a8396701213304120,
    color 0x356a6924857a2198968707a92438547061763a954701213356120,
    color 0x35743a459382869560a97a6971216275897548618701204421530,
    color 0x38a79543240657a942076a9562178469083a96736712115503420,
    color 0x3254943685a037986aa4926619a82638446a15981702115504320,
    color 0x3648a569840299a7622957a3785068a3973514685712114403620,
    color 0x354894a72571619a76a3882631976839aa3958466701204423510,
    color 0x3948546775a0639a80739136a98068157a7528416721224401530,
    color 0x3786648369443a2554798a2491515903826857319701226501340,
    color 0x37655a14380821a3573894a3976a6907595421762701224645130,
    color 0x5860948745a69a4985704a32643182157195a6280631206321540,
    color 0x68042485a985319a71a9697216535467849a6728a612302037410,
    color 0x37048584a95a587269172246a97951a83571943a4612304031520]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2576_3328 : Classical.choose (branch_form_goal 1 3 [52, 196, 2576, 3328]) :=
  from_hybrid_multiple_tree 1 3 [52, 196, 2576, 3328] treecertify2576_3328 (by decide +kernel)

private def treecertify2576_4108 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x238617490a94a5126973587506868a179a588273594564132024310, (packedPaletteRows 8 0x3e0054901a440d20218903c242a0a15042)) [(0xa32283a41549091365761a7506897582865998a7354674172024310, (packedPaletteRows 6 0x2b080742089801480a22413012)), (0x31a87436924a07592a65186057897a16570828395a4594132204310, (packedPaletteRows 6 0x6880f12078814c281a120d012))] [exclude, exclude, exclude, shareMany (0x56381a4749aa71029b63870568ab619679883964b924132204310, (packedPaletteRows 5 0x7c005c200504024803120)) [(0x37a216484b3a8153b39a6650872751b58ab9b7240b54102624310, (packedPaletteRows 9 0xfc009c8046101e841130099104c50062413110))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude], exclude, exclude, exclude, color 0x3486679173292a43865a95672a148a9747132854a405102051360, exclude, color 0x35402732814a96a358770568a869558a9869a5249614132204310, exclude, exclude, exclude, color 0x82415749392036319a7750686581a3a79a9638745604152824310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2576_4108 : Classical.choose (branch_form_goal 1 3 [52, 196, 2576, 4108]) :=
  from_hybrid_multiple_tree 1 3 [52, 196, 2576, 4108] treecertify2576_4108 (by decide +kernel)

private def treecertify2576_4114 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x312a68708942453817649105679a327657964887a59062103532410, (packedPaletteRows 8 0x4c200d022a5015240a9104c822a40910a0)) [(0x62374810a951349a2985a4056787362551497aa4976051203631420, (packedPaletteRows 7 0x56201b008542079104482221111048))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2576_4114 : Classical.choose (branch_form_goal 1 3 [52, 196, 2576, 4114]) :=
  from_hybrid_multiple_tree 1 3 [52, 196, 2576, 4114] treecertify2576_4114 (by decide +kernel)

private def treecertify2576_4162 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x46838a40921479a1a567350678179285753896a5364062102254310, (packedPaletteRows 6 0x27100980479024448261413090)) [(0x48130329276a87459a548a379679165a56478256a48651201012430, (packedPaletteRows 5 0x1140839401c880e4101110)), (0x672349801a6439658371550678912a87a54836a9734082102524310, (packedPaletteRows 6 0x1f80099007a025481122113088))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2576_4162 : Classical.choose (branch_form_goal 1 3 [52, 196, 2576, 4162]) :=
  from_hybrid_multiple_tree 1 3 [52, 196, 2576, 4162] treecertify2576_4162 (by decide +kernel)

private def treecertify2576_4168 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x825343750418a9267391a5607884a6a647959a68574691132024310, (packedPaletteRows 6 0xb80118042a0154810e4053082)) [(0x72143207643284a9978655a48689a7a596838615a27061301513240, (packedPaletteRows 6 0x1f00854202a0224880e20530a0)), (0x82739360413a9462597a860497a487a289737521683061501153240, (packedPaletteRows 6 0x1310158042a4015082620490a0))] [exclude, exclude, exclude, exclude, color 0x834731627a9560297a58507688294a9866238574a641132504310, exclude, color 0x82944109a8337a6391605785294a648373a786940771102624310, exclude, exclude, exclude, color 0x25479a361320697a1360578874207368a3652874a541152904310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2576_4168 : Classical.choose (branch_form_goal 1 3 [52, 196, 2576, 4168]) :=
  from_hybrid_multiple_tree 1 3 [52, 196, 2576, 4168] treecertify2576_4168 (by decide +kernel)

private def treecertify2576_4176 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x49321283895a6154546a16576a892778046532976a4a50132708310, (packedPaletteRows 6 0x13100f8049a104d01062111082)) [(0xa3958617928474621a345657459a18650a972783654740132209310, (packedPaletteRows 6 0xf8011900ac404448222093082)), (0x842359a01508a761a67395679148a2678a452357684760132925310, (packedPaletteRows 5 0x9c004a4025080a40430a0))] [exclude, color 0x639527832a4a174a791565746a945086775a96249410132206310, exclude, color 0x7566498a9728435429788048a52179517a4345673a12106061920, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2576_4176 : Classical.choose (branch_form_goal 1 3 [52, 196, 2576, 4176]) :=
  from_hybrid_multiple_tree 1 3 [52, 196, 2576, 4176] treecertify2576_4176 (by decide +kernel)

private def treecertify2576_4226 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x705a3a684a649172291786803552397883791635467961204453120, (packedPaletteRows 5 0x11804a92054882a4115204)) [(0x97840251a63672935a89421a9839a82481476536457a41503071620, (packedPaletteRows 5 0xd8409c023d081e8101110))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2576_4226 : Classical.choose (branch_form_goal 1 3 [52, 196, 2576, 4226]) :=
  from_hybrid_multiple_tree 1 3 [52, 196, 2576, 4226] treecertify2576_4226 (by decide +kernel)

private def treecertify2576_4232 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x397a5208a47786214197208a34364525a3976243897841106563210, (packedPaletteRows 8 0x9e004d042a4815220a9012c4816220b102)) [(0x2739451048a36279863a950678428a67a435a987654081102524310, (packedPaletteRows 2 0x1e840d204)), (0x2855041776aa69283a86997a4346356824974392876791105054210, (packedPaletteRows 5 0x158408a081c88164041110))] [exclude, exclude, exclude, exclude, color 0x926734081a7928537960578a9263a7498a3682540214102864310, exclude, exclude, exclude, exclude, color 0xa7981347158a2639a150687a5769768348569a340642102254310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2576_4232 : Classical.choose (branch_form_goal 1 3 [52, 196, 2576, 4232]) :=
  from_hybrid_multiple_tree 1 3 [52, 196, 2576, 4232] treecertify2576_4232 (by decide +kernel)

private def treecertify2576_4240 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x49726830a151209435a986575a7198a58674823a654790132426310, (packedPaletteRows 6 0x1b20134049a01148222404d108)) [(0x63472310a751209848a91567596a2498a457a637854870132246310, (packedPaletteRows 4 0x6c021d081e4405102)), (0x4265a3185941289037a465676a79149a46757325a64890132025310, (packedPaletteRows 3 0x15020e4415140))] [exclude, color 0x42835046755240873a9457689761a7a8461238749a10132621350, exclude, color 0x978873a517562404566472936813456876a254834a101a2023510, exclude, exclude, color 0x42392766a96854079845657143a899817a1287348550123031260, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2576_4240 : Classical.choose (branch_form_goal 1 3 [52, 196, 2576, 4240]) :=
  from_hybrid_multiple_tree 1 3 [52, 196, 2576, 4240] treecertify2576_4240 (by decide +kernel)

private def treecertify2576_4256 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x37664710a34a253997850678248a61958a378a52974081102254310, (packedPaletteRows 6 0x132013804692034811a4049104)) [(0x489a3a1026425a97358506787462819378456579a34061102254310, (packedPaletteRows 5 0x11c008a011cc02a4115204)), (0x94a7280a394527315630657861875936894aa359264871102264310, (packedPaletteRows 6 0x13800b8404a043c811e4045108))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2576_4256 : Classical.choose (branch_form_goal 1 3 [52, 196, 2576, 4256]) :=
  from_hybrid_multiple_tree 1 3 [52, 196, 2576, 4256] treecertify2576_4256 (by decide +kernel)

private def treecertify2576_4354 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x6844a6727513918272a89095a45a3967a1794836457981203036120, (packedPaletteRows 6 0xf080d8048a404504124409208)) [(0x3750684a1435917282179403862a69789768a435647641205953120, (packedPaletteRows 3 0x56200f0095280))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2576_4354 : Classical.choose (branch_form_goal 1 3 [52, 196, 2576, 4354]) :=
  from_hybrid_multiple_tree 1 3 [52, 196, 2576, 4354] treecertify2576_4354 (by decide +kernel)

private def treecertify2576_4356 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x4397546981262a91128a705768a7485378a98639a745a2103034210, (packedPaletteRows 3 0x1f0013100d840)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2576_4356 : Classical.choose (branch_form_goal 1 3 [52, 196, 2576, 4356]) :=
  from_hybrid_multiple_tree 1 3 [52, 196, 2576, 4356] treecertify2576_4356 (by decide +kernel)

private def treecertify2576_4360 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x7520a0594723817269a71486a93465a648972a34867891103634210, (packedPaletteRows 8 0x5e001e1016900b4205a082d01168053280)) [(0x4055740967238172a84918a65936452968a762358477a1103936210, (packedPaletteRows 5 0x78402c02050416440b204)), (0x5673289a314285179a26704a8935644928378974263741605053210, (packedPaletteRows 3 0x56201a8095280))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2576_4360 : Classical.choose (branch_form_goal 1 3 [52, 196, 2576, 4360]) :=
  from_hybrid_multiple_tree 1 3 [52, 196, 2576, 4360] treecertify2576_4360 (by decide +kernel)

private def treecertify2576_4368 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x21855963a4949738a6845576724a8586a71993a7624670102021350, (packedPaletteRows 5 0x78804c200d20068103402)) [(0x927883a15637a459384595765a9642a316476921834460102021350, (packedPaletteRows 5 0x5c009c023c90224111204))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2576_4368 : Classical.choose (branch_form_goal 1 3 [52, 196, 2576, 4368]) :=
  from_hybrid_multiple_tree 1 3 [52, 196, 2576, 4368] treecertify2576_4368 (by decide +kernel)

private def treecertify2576_4384 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x8a259684631957a44650179829458167593a382a7647a1302023610, (packedPaletteRows 5 0x98808c0255202a820b202)) [(0x46223093a4859162a720576898461a867a45a958734781103354210, (packedPaletteRows 4 0x5c2035008a4085202))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2576_4384 : Classical.choose (branch_form_goal 1 3 [52, 196, 2576, 4384]) :=
  from_hybrid_multiple_tree 1 3 [52, 196, 2576, 4384] treecertify2576_4384 (by decide +kernel)

private def treecertify2576_4416 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x432a7406a84367713955067887251995a8362968354081102524310, (packedPaletteRows 6 0x1b1009804a9105482264095202)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2576_4416 : Classical.choose (branch_form_goal 1 3 [52, 196, 2576, 4416]) :=
  from_hybrid_multiple_tree 1 3 [52, 196, 2576, 4416] treecertify2576_4416 (by decide +kernel)

private def treecertify2576_4610 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x32547095a68613a89845709a4781329474a53646253a61201712580 (packedPaletteRows 2 0xf1005404)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2576_4610 : Classical.choose (branch_form_goal 1 3 [52, 196, 2576, 4610]) :=
  from_hybrid_multiple_tree 1 3 [52, 196, 2576, 4610] treecertify2576_4610 (by decide +kernel)

private def treecertify2576_4612 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x4872a3712a4350917186306578a9645234876539874985162204310, (packedPaletteRows 1 0x11408)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2576_4612 : Classical.choose (branch_form_goal 1 3 [52, 196, 2576, 4612]) :=
  from_hybrid_multiple_tree 1 3 [52, 196, 2576, 4612] treecertify2576_4612 (by decide +kernel)

private def treecertify2576_4616 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x7386a580594517a99a348840762764a465292193a85461231012370 (packedPaletteRows 1 0x7c00)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2576_4616 : Classical.choose (branch_form_goal 1 3 [52, 196, 2576, 4616]) :=
  from_hybrid_multiple_tree 1 3 [52, 196, 2576, 4616] treecertify2576_4616 (by decide +kernel)

private def treecertify2576_4640 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x50942a6182436157795750686431a9a4698583a57249a2103834210 (packedPaletteRows 1 0x7840)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2576_4640 : Classical.choose (branch_form_goal 1 3 [52, 196, 2576, 4640]) :=
  from_hybrid_multiple_tree 1 3 [52, 196, 2576, 4640] treecertify2576_4640 (by decide +kernel)

private def treecertify2576_4672 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x754092a1384261a98356057841582995a64783279542a3102764310 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2576_4672 : Classical.choose (branch_form_goal 1 3 [52, 196, 2576, 4672]) :=
  from_hybrid_multiple_tree 1 3 [52, 196, 2576, 4672] treecertify2576_4672 (by decide +kernel)

private def treecertify2576_4736 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x30a2698961539778a136507881742a5843a69753a24a74102254310 (packedPaletteRows 1 0x5900)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2576_4736 : Classical.choose (branch_form_goal 1 3 [52, 196, 2576, 4736]) :=
  from_hybrid_multiple_tree 1 3 [52, 196, 2576, 4736] treecertify2576_4736 (by decide +kernel)

private def treecertify2576_4864 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x763919283157a2358a1506782478a6a496358a57634064102254310 (packedPaletteRows 2 0x1f008d420)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2576_4864 : Classical.choose (branch_form_goal 1 3 [52, 196, 2576, 4864]) :=
  from_hybrid_multiple_tree 1 3 [52, 196, 2576, 4864] treecertify2576_4864 (by decide +kernel)

private def treecertify2576_5122 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x365078a692724316a59489a53847825978439a634578a1201017620 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2576_5122 : Classical.choose (branch_form_goal 1 3 [52, 196, 2576, 5122]) :=
  from_hybrid_multiple_tree 1 3 [52, 196, 2576, 5122] treecertify2576_5122 (by decide +kernel)

private def treecertify2576_5124 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x592930a7a14a26318a67307568128495698a3876594674102524310 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2576_5124 : Classical.choose (branch_form_goal 1 3 [52, 196, 2576, 5124]) :=
  from_hybrid_multiple_tree 1 3 [52, 196, 2576, 5124] treecertify2576_5124 (by decide +kernel)

private def treecertify2576_5128 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x62897605a32247184975630a766345a385477a32895081901413260 (packedPaletteRows 1 0xb880)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2576_5128 : Classical.choose (branch_form_goal 1 3 [52, 196, 2576, 5128]) :=
  from_hybrid_multiple_tree 1 3 [52, 196, 2576, 5128] treecertify2576_5128 (by decide +kernel)

private def treecertify2576_5136 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x52a67309a1829a34394a75678591461346877629384460102721350 (packedPaletteRows 2 0x17100b840)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2576_5136 : Classical.choose (branch_form_goal 1 3 [52, 196, 2576, 5136]) :=
  from_hybrid_multiple_tree 1 3 [52, 196, 2576, 5136] treecertify2576_5136 (by decide +kernel)

private def treecertify2576_5152 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x9340a276873246586458594754832a379a517826913a51102013640 (packedPaletteRows 2 0x1b1005840)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2576_5152 : Classical.choose (branch_form_goal 1 3 [52, 196, 2576, 5152]) :=
  from_hybrid_multiple_tree 1 3 [52, 196, 2576, 5152] treecertify2576_5152 (by decide +kernel)

private def treecertify2576_5184 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x3929843845aa67a3816560786245194589a77a56324061102724310, (packedPaletteRows 1 0x7804)) [] [exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2576_5184 : Classical.choose (branch_form_goal 1 3 [52, 196, 2576, 5184]) :=
  from_hybrid_multiple_tree 1 3 [52, 196, 2576, 5184] treecertify2576_5184 (by decide +kernel)

private def treecertify2576_5248 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x6479253a42736138a75560784a5829a59846879a354081102264310 (packedPaletteRows 1 0x13900)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2576_5248 : Classical.choose (branch_form_goal 1 3 [52, 196, 2576, 5248]) :=
  from_hybrid_multiple_tree 1 3 [52, 196, 2576, 5248] treecertify2576_5248 (by decide +kernel)

private def treecertify2576_5376 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x52a8319846a921769a3057688176a537a8542769534964102024310 (packedPaletteRows 1 0x7804)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2576_5376 : Classical.choose (branch_form_goal 1 3 [52, 196, 2576, 5376]) :=
  from_hybrid_multiple_tree 1 3 [52, 196, 2576, 5376] treecertify2576_5376 (by decide +kernel)

private def treecertify2576_6148 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x08964a74912132855961a87056a45367649835a2794752103384210 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2576_6148 : Classical.choose (branch_form_goal 1 3 [52, 196, 2576, 6148]) :=
  from_hybrid_multiple_tree 1 3 [52, 196, 2576, 6148] treecertify2576_6148 (by decide +kernel)

private def treecertify2576_6208 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x539742aa543a036958740967387619067854864195a271221104530 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2576_6208 : Classical.choose (branch_form_goal 1 3 [52, 196, 2576, 6208]) :=
  from_hybrid_multiple_tree 1 3 [52, 196, 2576, 6208] treecertify2576_6208 (by decide +kernel)

private def treecertify2576_6272 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    ]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2576_6272 : Classical.choose (branch_form_goal 1 3 [52, 196, 2576, 6272]) :=
  from_hybrid_multiple_tree 1 3 [52, 196, 2576, 6272] treecertify2576_6272 (by decide +kernel)

private def treecertify2576_6400 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x5338484962567a67195013797a9614a628539457386471204023510 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2576_6400 : Classical.choose (branch_form_goal 1 3 [52, 196, 2576, 6400]) :=
  from_hybrid_multiple_tree 1 3 [52, 196, 2576, 6400] treecertify2576_6400 (by decide +kernel)

private def treecertify2576_7168 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x9034835a7245168749253a97795268468a53a637498671201013420 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2576_7168 : Classical.choose (branch_form_goal 1 3 [52, 196, 2576, 7168]) :=
  from_hybrid_multiple_tree 1 3 [52, 196, 2576, 7168] treecertify2576_7168 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2576 : Classical.choose (branch_form_goal 1 4 [52, 196, 2576]) := by
  apply from_cover_form_goal 1 3 [52, 196, 2576] [3136, 3200, 3328, 4108, 4114, 4162, 4168, 4176, 4226, 4232, 4240, 4256, 4354, 4356, 4360, 4368, 4384, 4416, 4610, 4612, 4616, 4640, 4672, 4736, 4864, 5122, 5124, 5128, 5136, 5152, 5184, 5248, 5376, 6148, 6208, 6272, 6400, 7168] [2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  · decide +kernel
  · apply (Classical.choose_spec (cover_form_goal 1 3 [52, 196, 2576] [3136, 3200, 3328, 4108, 4114, 4162, 4168, 4176, 4226, 4232, 4240, 4256, 4354, 4356, 4360, 4368, 4384, 4416, 4610, 4612, 4616, 4640, 4672, 4736, 4864, 5122, 5124, 5128, 5136, 5152, 5184, 5248, 5376, 6148, 6208, 6272, 6400, 7168])).mpr
    intro m hm ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (Classical.choose_spec (branch_form_goal 1 3 [52, 196, 2576, 3136])).mp certify2576_3136 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [52, 196, 2576, 3200])).mp certify2576_3200 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [52, 196, 2576, 3328])).mp certify2576_3328 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [52, 196, 2576, 4108])).mp certify2576_4108 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [52, 196, 2576, 4114])).mp certify2576_4114 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [52, 196, 2576, 4162])).mp certify2576_4162 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [52, 196, 2576, 4168])).mp certify2576_4168 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [52, 196, 2576, 4176])).mp certify2576_4176 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [52, 196, 2576, 4226])).mp certify2576_4226 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [52, 196, 2576, 4232])).mp certify2576_4232 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [52, 196, 2576, 4240])).mp certify2576_4240 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [52, 196, 2576, 4256])).mp certify2576_4256 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [52, 196, 2576, 4354])).mp certify2576_4354 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [52, 196, 2576, 4356])).mp certify2576_4356 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [52, 196, 2576, 4360])).mp certify2576_4360 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [52, 196, 2576, 4368])).mp certify2576_4368 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [52, 196, 2576, 4384])).mp certify2576_4384 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [52, 196, 2576, 4416])).mp certify2576_4416 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [52, 196, 2576, 4610])).mp certify2576_4610 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [52, 196, 2576, 4612])).mp certify2576_4612 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [52, 196, 2576, 4616])).mp certify2576_4616 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [52, 196, 2576, 4640])).mp certify2576_4640 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [52, 196, 2576, 4672])).mp certify2576_4672 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [52, 196, 2576, 4736])).mp certify2576_4736 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [52, 196, 2576, 4864])).mp certify2576_4864 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [52, 196, 2576, 5122])).mp certify2576_5122 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [52, 196, 2576, 5124])).mp certify2576_5124 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [52, 196, 2576, 5128])).mp certify2576_5128 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [52, 196, 2576, 5136])).mp certify2576_5136 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [52, 196, 2576, 5152])).mp certify2576_5152 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [52, 196, 2576, 5184])).mp certify2576_5184 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [52, 196, 2576, 5248])).mp certify2576_5248 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [52, 196, 2576, 5376])).mp certify2576_5376 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [52, 196, 2576, 6148])).mp certify2576_6148 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [52, 196, 2576, 6208])).mp certify2576_6208 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [52, 196, 2576, 6272])).mp certify2576_6272 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [52, 196, 2576, 6400])).mp certify2576_6400 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [52, 196, 2576, 7168])).mp certify2576_7168 ht

private def tree2816 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    shareMany (0x382a497619145622a364056278374a2874855378a94986109037120, (packedPaletteRows 7 0x45082a481521059010444161043042)) [(0x3624a91547865349768a048952aa8769715653a2817782103032140, (packedPaletteRows 5 0xd4106a0124880222030a0)), (0x26398234a876543472960597a128a429745651679a8a81103051620, (packedPaletteRows 5 0x728088a04448022207082))] [color 0x492285a31475a636894267509237289768943a583815103071420, exclude, color 0x45290a137458a9792866437a654977162a3762196823105053140, exclude, color 0x3a2783689547a96154356423987467460152678a4802118052130, exclude, color 0x3058662945786a479857830419a398294a515a469621132201580, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x24370664a595867a138969a28485942317289a7251a583105032160, (packedPaletteRows 9 0x138404a1025011e500f220790454481a140d088)) [(0x31280395a764725a947674a6387658494689a253481582105023170, (packedPaletteRows 7 0x4e200f00834801a100d011a4811220)), (0x26350575a9941a789746786945a7438216438928a16483102023170, (packedPaletteRows 6 0x27080d5006a042c8816410b204))] [color 0x4a2396135871458967a67a093378275892a453795862104042160, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x293484a568759667a9104a3798725a4336172982576581105032140, (packedPaletteRows 8 0x9e0016200b020922088900444222111104)) [(0x34270784366594968a1251497a58a39267a581936a8a81103057640, (packedPaletteRows 6 0x12840940829083c82022205090)), (0x372203459878399a671845763a5698a2a615474a579681102024130, (packedPaletteRows 5 0x15804494004442a2089088))] [exclude, exclude, color 0x3428a35646590a32947250a5978a30715948649368171860741a0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x253807148a6a94a629365273984587971652794652a483104025130, (packedPaletteRows 9 0x138048910448122405512008880c281a1203082)) [(0x39256714a973a8a6837058346957a87614598429517482102025130, (packedPaletteRows 6 0x2780078809a1004441a20430a0)), (0x352949846a61377a621057289437651745a9a845796682103035120, (packedPaletteRows 5 0x11280991024480222110a0))] [exclude, exclude, exclude, exclude, color 0x4123585946a58a38626342a096a9778939764a385802115034120, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x312598845276a22a7466395aa78694450673693a784780118403120, (packedPaletteRows 8 0x3c400d0806804b22059042c80a62413104)) [(0x21334a642976a8a8295657287985a29576048456739580113034120, (packedPaletteRows 7 0x4e0106840340239043c421a140d088)), (0x283374a428759a59a37615939a4853450627162598a680118704230, (packedPaletteRows 2 0x2b100f102))] [color 0x342206598784a916544579273a819867925a34585861103032610, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2633a9749851239768504586a97a5436468a79245a7581102024130, (packedPaletteRows 5 0x722039083c822a2401110)) [(0x293a07784154864a58154639a732645986193757a28786102023140, (packedPaletteRows 6 0x278013420a92054822a4081110)), (0x3726a8768851269a432049723a2435a9465a9739748581101047620, (packedPaletteRows 4 0x3c201e011a4401110))] [color 0x432776a853169945a3056239885362478499a8746821101052730, color 0x309762766849748a595734a805843861049a58299521152201670, exclude, exclude, color 0x412985436953a2765307492658a73273064743a67808118624150, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2536a9673742968a579051834a64289742853874a59481106053710, (packedPaletteRows 5 0x58109c023480822215104)) [(0x39257a6828437221a640569471485aa75489473956a681103035210, (packedPaletteRows 6 0x2780158049a204d081e2401110)), (0x3425056a81593268795846279a7a86a71965936a175782103034120, (packedPaletteRows 5 0x158044a802501128041110))] [color 0x3077a543629454857a563a490689389106a598a19821172201730, exclude, exclude, exclude, color 0x4a22769873a819256357a02846995638a1463a895807114046120, exclude, color 0x512876a8943a5285a7a3096279238762565749287804114406130, exclude, color 0x30286587649875a958769a0a54379105643926a19721124401280, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3a265774924370415a365398894365958a671624597780112026130, (packedPaletteRows 7 0x5700270095440aa045500a24111108)) [(0x3522687a3947a5817a454836a65498463907194782a780112023150, (packedPaletteRows 6 0x27080b42029044c501a240d102))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3722866a594162473059a428a385475783a965498a7481106075120, (packedPaletteRows 5 0x78403c084c900a4101110)) [(0x3526076392497883a85a497346235aa715699485a16781102025130, (packedPaletteRows 5 0x1580469205481022209108)), (0x2936566491524785a0457938a784534713868a23196387102026150, (packedPaletteRows 5 0x13c009a044d012a4101110))] [color 0x30a768955630774367894324568298213974871a9521145208160, color 0x532986752346a136645790886a42979851a45873780411a035160, exclude, exclude, color 0x3725865a76943684169032a83919532a669753a24801187072510, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x31605528a67298a427945a89608364717803a5941a7942141705260, (packedPaletteRows 4 0x3c401e100f020b280)) [(0x3210758a66983496183460539783754275489a547a8a41212905130, (packedPaletteRows 4 0x7c021520024801204))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x312295437a68979643865738047456937a6885a4629480112025130, (packedPaletteRows 5 0x158401a100d008a4111202)) [(0x30299a516564287a8598470a3113468778354673295682106543210, (packedPaletteRows 4 0xac4054a0264213208)), (0x31243765354a2787a592596a089452a67698a876293680114043150, (packedPaletteRows 4 0x1a100d00a24409202))] [exclude, exclude, exclude, exclude, color 0x4123538965a6429a750462936a5747a3989674239802118703150, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3290a4851547a9938476184390472875098a8156a27a71262601540, (packedPaletteRows 4 0x3c401e101b0207804)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x21379948235694854267285a6a3572a675845467189480103037120, (packedPaletteRows 6 0x2710158041a200d08068095204)) [(0x2a36585237498a387297641397534616427a51a4728480105061230, (packedPaletteRows 6 0x2b8015480aa10348826410d202)), (0x312758473456295867163a51a9832797a4866452a87280102063410, (packedPaletteRows 3 0x1e01068113204))] [exclude, exclude, exclude, exclude, exclude, color 0x36295154897942a66734a756432273a591a58762a880108023140, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3150a49276482749352948608734a976089593568a7a8211a605120, (packedPaletteRows 4 0x3c201e040f0083402)) [(0x314036923587a489542975808a26797a05939548a63a72116603120, (packedPaletteRows 4 0x6c402e10068051208))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x21332459a672a5897746980a68572997a654847a635580113034120, (packedPaletteRows 6 0xb02138041a100d00925007208)) [(0x213329582769478a66457802a9653886a59754a6739780113045120, (packedPaletteRows 4 0x9c400d08068049220))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0x3240a46196187593a675a6890387645278941357294a512a2084160 (packedPaletteRows 2 0xf100f804),
    share 0x3a209168a5419624689657432a762a3873459572438488101057960 (packedPaletteRows 3 0x57002a8415402),
    share 0x32109467558a3696438640a89747297539a88574a12a71201812560 (packedPaletteRows 3 0x1e200f0205404),
    share 0x2739284a9654a7a173679823563a783608424825391180115502470 (packedPaletteRows 0 0x0),
    share 0x3140569a045298794573a48098563a7a0832893a562a82116623140 (packedPaletteRows 2 0x1b1003402),
    share 0x21357654a6238a2677409285496a27a7649598743a6380113504120 (packedPaletteRows 3 0x5601068403402),
    share 0x3a294768459a6147975320464965822605371836579580118723140 (packedPaletteRows 6 0x2b8015420aa0855022a8095402),
    share 0x23034567a8524946729940683a6a8547a783699a867781115503140 (packedPaletteRows 3 0x16200b0205804),
    share 0x2654a734a3526919872845729097258a7984a143586680113304120 (packedPaletteRows 0 0x0),
    share 0x243a51587461839a246039674298a5876a9252469a8687105027130 (packedPaletteRows 0 0x0),
    share 0x2334a947a85106a96586721918276457689a6293578780134402510 (packedPaletteRows 2 0xb1005804),
    share 0x25464748516273a860376a958627a9a7395451893a4389102024160 (packedPaletteRows 1 0x15804),
    share 0x2536a7485642a1642832076a4328a9974a361685374580115703120 (packedPaletteRows 1 0x13804),
    share 0x2339274a4768198536542390867a53568a024197258780117562130 (packedPaletteRows 1 0x15840),
    share 0x24395271392787a26465081a71854667854aa346857580103634210 (packedPaletteRows 2 0x271005804),
    share 0x73545358aa49681a7640643972824a6518739623178672105023140 (packedPaletteRows 0 0x0),
    share 0x4350875a434569a793863798921637261748698521a871205012430 (packedPaletteRows 0 0x0),
    share 0x23a5605477937859a845609a31476546938a9a14867671221014250 (packedPaletteRows 0 0x0),
    share 0x4368297a45835a9640562a8731a7691675487849a61972103051420 (packedPaletteRows 0 0x0),
    share 0x4a38596237549435a046793875964a56a87362a8795371201016240 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2816 : Classical.choose (branch_form_goal 1 4 [52, 196, 2816]) :=
  from_hybrid_multiple_tree 1 4 [52, 196, 2816] tree2816 (by decide +kernel)

private def tree4256 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x3055742a978714268696a3074949386a826435a9358961201153270, (packedPaletteRows 3 0x560423008b210)) [(0x3520650a96771842a3764759834398a68a92654859a981201145230, (packedPaletteRows 3 0x3e102b0081210))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x8245a5313964972854671a89403697a1783461748a3a60152023590, (packedPaletteRows 6 0xb80138402a041500a6410b202)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3055268a134672904897a9026463a889a7344765913941251173520, (packedPaletteRows 3 0x5604230081404)) [(0x357098426047125363962a80349a86853674487a1959a12a1158720, (packedPaletteRows 3 0x5504024801204)), (0x357068029a361457986748a962298a8534a746751839a1201143520, (packedPaletteRows 1 0x1210))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x981273a48637621945659a783587944a365167914a3a40102023680, (packedPaletteRows 5 0x5a009c022d020a4105202)) [(0x38147531a765692845696a479a843178539662975a3a40102023510, (packedPaletteRows 4 0x2a011490124089202))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x9216239a4697a4456a8537093875a276314957813644501520231a0, (packedPaletteRows 6 0x2302114082a0134841a4111202)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0x3017546853a76293a416893740482a9589402779842921215508130 (packedPaletteRows 3 0x56102b0215804),
    share 0x28a7963136575428564547908aa2859681a46947a13493102023150 (packedPaletteRows 1 0x11402),
    share 0x35240a391a779125857687a294643885436a49815a3971201083520 (packedPaletteRows 2 0x2b200d810),
    share 0x2a84790356941275564396a864813a367589532a861870102123540 (packedPaletteRows 3 0x5700272015404),
    share 0x984248235941a75867306589537a186a75942691754a60321104230 (packedPaletteRows 3 0x3e04228091402),
    share 0x9a1484a26279136817305698439285158a9765271a4820302754130 (packedPaletteRows 4 0x5c0255042a810b402),
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    share 0x3965a821457728a46458a490154a269378959137862561203031740 (packedPaletteRows 0 0x0),
    share 0x4759a3624138a317569870656a4159769a483285764951203084210 (packedPaletteRows 0 0x0),
    share 0xa3477523695896564694207a31a9875478a69618a538a1201013520 (packedPaletteRows 0 0x0),
    share 0x08542953a7652847663a07943685198273a44963718971201143250 (packedPaletteRows 0 0x0),
    share 0x08529875975a2176a692703434a68986143746571389a1205348120 (packedPaletteRows 0 0x0),
    reject 1]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify4256 : Classical.choose (branch_form_goal 1 4 [52, 196, 4256]) :=
  from_hybrid_multiple_tree 1 4 [52, 196, 4256] tree4256 (by decide +kernel)

private def tree4612 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    reject 1,
    share 0x5a9a46893878203575692687a159536463274217a6331101440a250 (packedPaletteRows 1 0x5840),
    share 0x359869412a54170394a784657876824971a5a871352580263302140 (packedPaletteRows 1 0xd900),
    share 0x859529063a2462a86457401385235a79a674a876419971302413650 (packedPaletteRows 0 0x0),
    share 0x28114530649a78815677368059596a329a7862a9854953412024130 (packedPaletteRows 1 0xf810),
    share 0x1a273856927164874a5546708962a938896795817a3a94302023140 (packedPaletteRows 1 0xb810),
    share 0x372198a2356042716a96487509268347538919a7583984012563140 (packedPaletteRows 1 0x15880),
    share 0x845986446317329a518795607867218579542a73564a91302024310 (packedPaletteRows 0 0x0),
    share 0x695872392a4789347564a36075a5143668a771965a2531201012940 (packedPaletteRows 0 0x0),
    share 0x926a36884850213a72924790a645a92774567354698681031174320 (packedPaletteRows 0 0x0),
    share 0x02330754146729357895496a8361543876592847651981802a21730 (packedPaletteRows 0 0x0),
    share 0x6a28763928563473158945a3703a964772954781a92581016402130 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify4612 : Classical.choose (branch_form_goal 1 4 [52, 196, 4612]) :=
  from_hybrid_multiple_tree 1 4 [52, 196, 4612] tree4612 (by decide +kernel)

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1.H4 := by
  apply (Classical.choose_spec (cover_form_goal 1 4 [52, 196] [2576, 2816, 4256, 4612])).mpr
  intro m hm ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact (Classical.choose_spec (branch_form_goal 1 4 [52, 196, 2576])).mp certify2576 ht
  · exact (Classical.choose_spec (branch_form_goal 1 4 [52, 196, 2816])).mp certify2816 ht
  · exact (Classical.choose_spec (branch_form_goal 1 4 [52, 196, 4256])).mp certify4256 ht
  · exact (Classical.choose_spec (branch_form_goal 1 4 [52, 196, 4612])).mp certify4612 ht
