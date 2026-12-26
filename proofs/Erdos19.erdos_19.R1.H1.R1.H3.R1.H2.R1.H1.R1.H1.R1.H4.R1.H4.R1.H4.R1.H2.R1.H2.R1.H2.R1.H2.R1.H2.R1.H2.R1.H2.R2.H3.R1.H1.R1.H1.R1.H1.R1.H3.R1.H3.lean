import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1

/-! Verify a bounded group of outside-star outside-star colorings. -/

open E19OutsideBoundedCoverage E19OutsideBoundedTree
open E19OutsideHybridTree (from_hybrid_multiple_tree)

private def packedPaletteRows : Nat → Nat → List (Nat × Nat)
  | 0, _ => []
  | n+1, bits => (bits &&& 8191, (bits >>> 13) &&& 15) :: packedPaletteRows n (bits >>> 17)

private def treecertify2320_2564 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x40863a3541905775b985a968a95b6b84a26719431613221203450, (packedPaletteRows 10 0x1e84014100a0234c022411120268903441260885042)) [(0x482947a53405b73b869b910675984670812a58375613225012340, (packedPaletteRows 13 0x15880aa4045041a809721098a01c48262093102a86054282a1217012)), (0x4a05863541b5a76794870a6989b369b7026719431613221203450, (packedPaletteRows 15 0x2d400e9015420aa0455012a8051208b8a02c48162113104b8605c14220905042))] [exclude, exclude, exclude, exclude, exclude, color 0x850462a8b39179a374207657389b67504586bab124321108430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x42a5b4750591648569b6ab03379ab960ab3216791613221032540, (packedPaletteRows 9 0x11420794044882a405112058822c409e140f090)) [(0x45206ba4859a1697645735806b953ba94341a9b61613221032450, (packedPaletteRows 14 0x23081144089203c840a4051140088254281e120f0508824441122084f012)), (0x4a25747a358604847a56580b9358106b7b2168a31613221032450, (packedPaletteRows 10 0x2a8213408aa025d00a64117202988434241e1053048))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x42a65385904876a5507a6785230487364728bb6132163102450, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    color 0x36a0418957227463879a545960a279550a98573a8614213301420,
    color 0x5278a954836643076894a95a08317650679a28967a14321012430,
    color 0x9a8754326957342a126a44087667a895636978158a02113105240,
    color 0x62a9057a938762a58743678640456598431a97854813221019360,
    color 0xa27176434a953a284958646785394605791732655302113801240,
    color 0x52794374650316a789a13350a86a395a069825467a11224402130,
    color 0x91a343258078290a645a706556a8305768915647a624113791420,
    color 0x81563299450384a7a844078679a65a75996173255722113301240,
    color 0x3190634459873554627407868a5949680a2173957522113801240,
    color 0x30563856742485699437a76a10a1793894aa98744711225201860,
    color 0x817a457496423780389a55648a2a8795692163576503112021340,
    color 0x7940586935a582312764886740a9450a732497654a13221109380,
    color 0x50325949133840659688a4799857aa68772836156a11223702140,
    color 0x3a9278941565031695a046875846a70a882736156541223302140,
    color 0x48903723a59a1428523896790334856756069758a512114047230,
    color 0x51328946259a70437a4590487656880756973825a732113601240,
    color 0x91a468a8948523072459670938754057673125a85762113031240,
    color 0x504254a7264310856796894a897369a67375a8927612113302540,
    color 0xa136a4247994857265a4086789a73580636798259802113531240,
    color 0x51934548a724052578940876876936a7976123859802113361240,
    color 0x239668730a4982a8694810a7957a350764a829567614312201430,
    color 0x62858245937940a8356720691223496906554637a411374701820,
    color 0x391485a8248a702925796569749a67365718356a6502113301840,
    color 0x4a683493580573a6287545407956470983697128a611226201340,
    color 0x865a3149822798437a695a606298a07653475a699a14213071420,
    color 0x432057978486731a645a45095a89479a032981576911223032140,
    color 0x8a52893427305a794a50486745a6990781763825a762113301240,
    color 0x9605843535a964a462840a976579889a017836257a22113301240,
    color 0x9a58471613740974968652083875a067583a1569a821423032140,
    color 0x24757a05346948358974869a8a16769809123657a613221012340,
    color 0x24871a540536973a1489870aa958167044625a835613225032410,
    color 0x24a6057474359864783961a0a5976890a32856175613225012340]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2320_2564 : Classical.choose (branch_form_goal 1 3 [52, 140, 2320, 2564]) :=
  from_hybrid_multiple_tree 1 3 [52, 140, 2320, 2564] treecertify2320_2564 (by decide +kernel)

private def treecertify2320_2624 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    reject 1,
    shareMany (0x4137590424b69a625862a0b756a65ba07a3b49575621331013420, (packedPaletteRows 13 0x98049a104504068103402798044841e2415102884844140a0911012)) [(0x43594776680b25ab487ba5a18640562871935826b621331013240, (packedPaletteRows 11 0x550226600b28059044c500a241310898823c281e1055048)), (0x413249569307a675468b048947b0572867586a29b621331018240, (packedPaletteRows 11 0x550806810340259401c880e404512058602c2426088f012))] [exclude, color 0x94862536508b8945a6307791a4053476a739226172821013580, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x41869b7374aab6199821069ab854262a4769b76021337302410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    color 0x314846a053692372897475986978a76a4505298457a1221016430,
    color 0x9675283a13905684a97024877a6143a50489874a4812621103560,
    color 0x3248467953a106671a4053877a6356845195874657a2112028430,
    color 0x6a8357079410659174643a0829a0564972963a458a12132523610,
    color 0x28a17493860954a74893a79583254076841625a869031122a1430,
    color 0x413605a564789084367a79835927496278aa83653721231012640,
    color 0x423834956369a4a86597a5954737615801a268795701223012640,
    color 0x314a0685765239837957086a29776395089543a64721241016320,
    color 0x32446506358a5783489a74a69477506831a378569702112126340,
    color 0x3644a775862089a15348903493a4706589a79a565711227206140,
    color 0x41326465433570a79587869a8a79669a8928a7455701221012430,
    color 0x41358a254872508a297063a994896570aa7946383761231016520,
    color 0x31476395368290827059836a87556740a295a476a741221016430,
    color 0x41335aa589647a243976036953756479882467952701221015430,
    share 0x324763053641a86a847a574b57a83b6850795a688712112025630 (packedPaletteRows 4 0x9c404e010a8117404),
    color 0x314653a5674079738949a43889643671a289a1565701225206140,
    color 0x32446905167308687a98947a586967a355a87396a712142024310,
    color 0x384613756890a417692513a945856a98223549684701234205610,
    color 0x6197619a508403a9650687237a608794a4258791a732312821430,
    color 0x3245a969603a864719768475861153a08a8743954702142125360,
    color 0x1291643584a937a98058767a6839a67055896a71a742312021430,
    color 0x588743647a2608425193a904a52890936a7463579a11218053620,
    color 0x35717454a3265893687a481081a6769a348536976701225204310,
    color 0x762053a98543975a8748490a6453a978092a63876811221012350,
    color 0x3475636578258aa359143949a178619a3186794a9701227246850,
    color 0x358934046aa76367548370195a4764985617582a5721221018630,
    color 0x3546855410a7a9678167a9879467648052a396849701223234510,
    color 0x3484375a2a07789a456398a159396508419458676701221215430,
    color 0x3454159023a8a7856719a6986174657808a367546701223234510,
    color 0x34765a051882499a27418960a9517640a4738a525621335023410,
    color 0x2460155843a97839a871065a981956a703946785a612332025410,
    color 0x9645843a3a795839772460a71860596a846725182612321014530]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2320_2624 : Classical.choose (branch_form_goal 1 3 [52, 140, 2320, 2624]) :=
  from_hybrid_multiple_tree 1 3 [52, 140, 2320, 2624] treecertify2320_2624 (by decide +kernel)

private def treecertify2320_2688 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    reject 1,
    reject 1,
    color 0x4255934a803671487953a8093468a76930512a981761221062540,
    color 0x6287052a6793a843a899a506316755a4890794588514321012430,
    color 0x354692786513a7a718328a097a46263841953a864702115056320,
    color 0x428906aa7a58963a47861750465763184592347887132290123a0,
    color 0x4738159245164356a38a7968479369207923a785a701254062310,
    color 0x315a024424975a7638987906685a3463870a19839752115031420,
    color 0xa341712298a34558a94567295a66574804695a218907312061430,
    color 0x425304a763149a86576508a91879638208a973525712154062310,
    color 0x9734a436a1081a87950687891250789533576a946825142204310,
    color 0x3a44637825960a872939580762978061783359465711254041320,
    color 0x5932788514876a7a69346a90614a96453a2936573701228042510,
    color 0x524a738603859a3186949601a4796370475943686711225052310,
    color 0xa382568969a47145606978978354517907218a345713223042160,
    color 0x3142a5585693a9837874019571a463a977238a496701225042310,
    color 0x35442586753690984a707a922a368a61904974a66712153031420,
    color 0x5248a7391308567539a6795aa8549632796a37424702114102350,
    color 0x324654970537848a52679a0269a4618a9a8371655712153031420,
    color 0xa692147a3825044768580683a7904586754398a79612513031420,
    color 0x3542830145967a74372890a659186a903934678a6712145052310,
    color 0x423a656854371947a876925a329960748758941a3702113106420,
    color 0x7149322a385086537057865721993a6076897514a541241064320,
    color 0x433a562709a2185289a6840579a868a6907546379511243034120,
    color 0x455798831360a79845662a94a794867252a365973702113102540,
    color 0x924247a6378165759a85987065404358a67a34928613126092310,
    color 0x3a4610799586202385495a563741857a38759a12a601426287140,
    color 0x9a0746a8469a354565084732798685920265891a8512113302640,
    color 0x344973a55819695a21a0877198a56870223a57498701234243510,
    color 0x355460148976a7834297a37368a864a20924a8566702115152430,
    color 0x45543423a798a863717096768a4863a109137a586701225251340,
    color 0x853174049425076a985462a8a1896965a537a8197621331023540,
    color 0x346728975704a94652850a8a192056a48413a8675612331013420,
    color 0x20a44934875a5683794506a716975368062a75188613221012340]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2320_2688 : Classical.choose (branch_form_goal 1 3 [52, 140, 2320, 2688]) :=
  from_hybrid_multiple_tree 1 3 [52, 140, 2320, 2688] treecertify2320_2688 (by decide +kernel)

private def treecertify2320_4114 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    color 0x30a62524481994183165a7506787a3579868795675a2123302410,
    color 0x903328274815486937a15950677965798306a4756512124402310,
    color 0x3524a962481a71035487057619658067984a74397862123302410,
    color 0x90a624278154819174865076a69355698a04a6978532123302410,
    color 0x785411a3a4223a079598460576a26988794673859661213301420,
    color 0xa59411a92838530943754a0657a7607498a685727821312201430,
    color 0x267011a9483a8345297505763a679754860592a75a41312201430,
    color 0x60154a1923a9438a689550673768a489760895468721312201430,
    color 0x342959294a11a7083a8476067571536754967a546882123302410,
    color 0x872494243963a1078658a10576a65076984873a9a612123302410,
    color 0x58296423490036471a9807657158946580a763a89812123352410,
    color 0xa319471586354897986a05768a6239684a75792a6701312201430,
    color 0x46299725a731054a57460576396a80748698439a5612123302410,
    color 0x53711a2939460287a8940675859630645878756a6841312201430,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    color 0x0a82725a64197148357a6950764693586909715a6912423302140,
    color 0x970343a642702652495885975681aa65479a69147513231103420,
    color 0x76a24269534071895384a0795397a078456489656512321102430,
    color 0x735930a26261847a458967509827a475a09a96856513231013420,
    reject 1]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2320_4114 : Classical.choose (branch_form_goal 1 3 [52, 140, 2320, 4114]) :=
  from_hybrid_multiple_tree 1 3 [52, 140, 2320, 4114] treecertify2320_4114 (by decide +kernel)

private def treecertify2320_4162 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    color 0x24a08329174756439678a3a06931a74056882a565981521102430,
    color 0x845043a9267631859a7605877162997835a786a45a12142204310,
    color 0x2719425694883a404a397852a6361755879968575701321012430,
    color 0x30956a468477286947983760533a4845390825a99221112105860,
    color 0xa46579681238024754608a593a91592708a38a947421341103250,
    color 0x2a416924983734809684a0257931675850a79a688a71321012430,
    color 0x6843a749260815037398150687a963a5869973a40912142254310,
    color 0x926383441a9546a339a75879658177405687258a5801221102430,
    color 0x9437374129361085a5750687761290589635a9646882142204310,
    color 0x85292811346370695480a2783176575460a78a659641321052430,
    color 0x9826a4167590433497505a8663817740568748a25821321102430,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    color 0x0536527479283a4598536860377a486786049a826421114102530,
    color 0x5603647a5582a3479387349032a848a0657982469821112106530,
    color 0x953845821a60747a52960932836a903186543567a621174708520,
    reject 1]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2320_4162 : Classical.choose (branch_form_goal 1 3 [52, 140, 2320, 4162]) :=
  from_hybrid_multiple_tree 1 3 [52, 140, 2320, 4162] treecertify2320_4162 (by decide +kernel)

private def treecertify2320_4164 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x574483977a621ba39b361650871852996a839b848620142204310, (packedPaletteRows 4 0x7a103d02126003208)) [(0x416387943baa3169576a160587987b2ba985b3848720142204310, (packedPaletteRows 5 0x9c001a041c88162417108))] [exclude, exclude, exclude, color 0x2a3478b5238452959a345764125a7014b8a748b013162701350, exclude, exclude, reject 1, reject 1, reject 1, reject 1, exclude, reject 1],
    color 0x2134a609983860245a746567a4589598a87132547403112251360,
    shareMany (0x3294654775b21839ba260587971abba28789b2a48510143304210, (packedPaletteRows 4 0x4d00350416210b102)) [(0x32a49a46b97681b362760587b183a87b27ba86948710143304210, (packedPaletteRows 8 0x2e00268016a00b4082a012c8416210b102))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 1, reject 1, reject 1, reject 1, exclude, reject 1],
    shareMany (0x36471892614598b39763b830564a56175a4b37245810281204760, (packedPaletteRows 5 0x17a00ac4055022e4217208)) [(0x3725448156369a3b8395240ba5956b77829a78136820146104250, (packedPaletteRows 5 0x17c007a403d081e8217210))] [exclude, exclude, exclude, exclude, reject 1, reject 1, reject 1, reject 1, exclude, exclude, reject 1],
    color 0x9751395a2388a0455847980647479769a41a37256a23112201380,
    color 0x96a7394072143268456458901865987a03198576a525143031720,
    color 0x84927241760319529a13550687a7598a378569a465301428a4310,
    color 0x2343974769051823a8561506876a97a9885732646910142254310,
    color 0x213769a387460942743595674657a48639a125348a05112201370,
    color 0x547238493109682a96560587756a182952a796348610143374210,
    color 0xa4975343156102189a5605872a67967a99532a847803142264310,
    color 0x214393968731a59758150678687525a9685a72947640142204310,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    color 0x6354a7296541984173a9280778a626a3885947a61720115056420,
    color 0x23346758a419a6a7594564084a8576538692735a8710221012340,
    reject 1]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2320_4164 : Classical.choose (branch_form_goal 1 3 [52, 140, 2320, 4164]) :=
  from_hybrid_multiple_tree 1 3 [52, 140, 2320, 4164] treecertify2320_4164 (by decide +kernel)

private def treecertify2320_4168 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    color 0x7489a3743a123065a18566058796206578a63a848521142204310,
    color 0xa678230931792048531a45678a646a57329386549801192426310,
    color 0x345092747312983a16a605878a67a63508a792549651142204310,
    color 0x357059a6417248634613a73480a98860349869759821152205610,
    color 0x309454812738613991a6565087a65689a837a6545772142204310,
    color 0x85302a8712367954456a06829a69a873036419856521751103420,
    color 0x74382846971260538193550687a79069578562949531142204310,
    color 0xa94327475312685a31986605875768a39586a2348701142204310,
    color 0xa3786814195603782a4361794655367a485943267401228205310,
    color 0xa4539643918690753a65067887507a98367532a47812142204310,
    color 0x3467234219a8535918a605878a78a7306956a7247801142264310,
    color 0x376136759208742a783896054564583a9514283a9801421216370,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    share 0x07395348425692a368a7974068ab657901b82a759a24113601240 (packedPaletteRows 0 0x0),
    color 0xa45307281536a971854659706a39624873974a828721153062410,
    color 0x23864a5464a590479380139758a968a01692538a5713225012640,
    reject 1]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2320_4168 : Classical.choose (branch_form_goal 1 3 [52, 140, 2320, 4168]) :=
  from_hybrid_multiple_tree 1 3 [52, 140, 2320, 4168] treecertify2320_4168 (by decide +kernel)

private def treecertify2320_4176 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    color 0xa52167039a4549a883a5665749287678043189249430112721350,
    share 0x36984479823a3524a735672ba59a74068782a6149250112106350 (packedPaletteRows 11 0x37002f40078046a0444c0224117204b90124422e2097102),
    shareSome 0x32445b35b3aa8671968a7ab489765675083728b57810221102340 (packedPaletteRows 5 0x178806c0254a0124409208) [color 0x34548b5126679537639b97863841906ba598687210271102540, exclude, exclude, exclude, reject 1, reject 1, reject 1, reject 1, exclude, exclude, exclude, exclude],
    color 0x23119a45843492864576a65768a53678582679a1a590312021430,
    shareMany (0x76326b351785879b4a953456546ab904392a6417b410221102350, (packedPaletteRows 5 0x7c007c0235081a8091280)) [(0x97a363757413820962b4a15054601698a29a5b76ab14227061340, (packedPaletteRows 7 0x468017101740439401c880e4087202))] [exclude, exclude, exclude, exclude, reject 1, reject 1, reject 1, reject 1, exclude, exclude, exclude, reject 1],
    shareMany (0x516828b37299742aba8a5b2973b645078941a5387840113301420, (packedPaletteRows 4 0x3c40560122410d204)) [(0xa2716644b8534ba6a97ba9397b5645078b183a957880113301420, (packedPaletteRows 6 0xb80138042a40150216808b280))] [exclude, exclude, exclude, exclude, reject 1, reject 1, reject 1, reject 1, exclude, exclude, exclude, reject 1],
    color 0x974a5688629812076947aa502879a0756a934567a314241015620,
    color 0x916aa7225498359a5a83757679452780682163746230112081350,
    color 0xa68993436924782a14a68567a564705a382375142570112109360,
    color 0x7a6391849255397845697a574a6285a0438247a66410213032890,
    color 0x69a57244836782148a65678726447093a23a9514a230112109360,
    color 0x32176a6548493259a48a699827564058747853618510213301420,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    color 0x0471512a829a968368a45a86974355067165a7298924713301240,
    color 0x23749154356a48689a571a89671a658095a289764710224062510,
    color 0x23765a45959738546838a76149a96a30437246194710221012350,
    reject 1]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2320_4176 : Classical.choose (branch_form_goal 1 3 [52, 140, 2320, 4176]) :=
  from_hybrid_multiple_tree 1 3 [52, 140, 2320, 4176] treecertify2320_4176 (by decide +kernel)

private def treecertify2320_4226 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    color 0x7294a3756368a150319a797583a86941489526745601226042130,
    color 0x6194a482515820399a378a056787107396a725647523142604310,
    color 0x369047883a574936854803924176a75a140569849621126201530,
    color 0x7239468857103a875a408a653a617654098925675641221102430,
    share 0x923446361a1857028b1a970586579ba5973a68946203142854310 (packedPaletteRows 4 0xbc2015402e8405408),
    color 0x9843694765a210833587170685a27057936375945812142204310,
    color 0x8243356978750493987a69a86357147698aa24675601221102430,
    color 0x934a4963700259818a9605875172a75a306687348712142254310,
    color 0x2489674310a30235a9650687765a9059736a3254a619142254310,
    color 0x724378356180a48579690675a981305a987625985641221102430,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    color 0x98034385a93647288629760a4575461765025a98592173110a240,
    color 0x9a64531543506931a464097878294a628076573103122157a2690,
    color 0x23049694a41237975a868a0945678756380a86575713221016340,
    reject 1]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2320_4226 : Classical.choose (branch_form_goal 1 3 [52, 140, 2320, 4226]) :=
  from_hybrid_multiple_tree 1 3 [52, 140, 2320, 4226] treecertify2320_4226 (by decide +kernel)

private def treecertify2320_4240 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    color 0x351276098446037567a524188a54995268a3862aa810213931640,
    color 0x197486364223a5896394517078a2645675219a46a203512071430,
    color 0x41782393973624087856256a4a75863799a186576520114041320,
    color 0x8021769a74394258956a6098a2774508661839a55642113301420,
    color 0x51a3970284308176a4356769184a64739935a7644720152265310,
    color 0x9784847a25261a09a9368a85562934356a8356473510271017420,
    color 0x947378026528049389a37576518a7436a3a62854a510192241370,
    color 0x5298a5363743160978295a47465046a783798a26671822101a350,
    color 0x3796619a27a435084565899a24625648748375165110213032790,
    color 0x56327499878104491865671a862867439925a364a430152025310,
    color 0x641295a8038924865a75069275a54068737469587812713301420,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    color 0x89183563a22740a597a48298567290576a1489377646113301420,
    color 0x644335a6372589289747837a16485960a5124876a710221016530,
    color 0x2395764a6412084756984a3984505a639863a579a717221013640,
    reject 1]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2320_4240 : Classical.choose (branch_form_goal 1 3 [52, 140, 2320, 4240]) :=
  from_hybrid_multiple_tree 1 3 [52, 140, 2320, 4240] treecertify2320_4240 (by decide +kernel)

private def treecertify2320_4256 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    color 0x365540689209214aa388790341a37723098473659621156875210,
    color 0xa94488a726321079625705865713a65988a793546521143304210,
    color 0x31674a57380253498a98064779a45908694162855926112201370,
    color 0x3485934576601a93a65087a178507a89376a52849a21142204310,
    color 0x304762958a5a1289a8585047495737264307436a9812119304250,
    color 0x324a43757959130a56870586891628a9796253846701142824310,
    color 0x84a426797a023981185506879a5a7509698532a47616142204310,
    color 0x752a8a7382240639394675a956845739a31825749806112401360,
    color 0x543898497321a5963605877a1263659782675a348701142204310,
    color 0x234659670a9123793605879186553a078a8392648541142204310,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    color 0x75a45403623691282598a9709187a0785486397567211433a4210,
    color 0xa42308669778545979350651a937564a062145978713221012430,
    color 0x240366588315477a5397065a37975648068294a5a719221012430,
    reject 1]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2320_4256 : Classical.choose (branch_form_goal 1 3 [52, 140, 2320, 4256]) :=
  from_hybrid_multiple_tree 1 3 [52, 140, 2320, 4256] treecertify2320_4256 (by decide +kernel)

private def treecertify2320_4288 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    color 0x3912459728581a8763174093a6572460a87a75485810235349120,
    color 0x30447939a151a8965a76508718679a38087926347852142204310,
    color 0x3084247698926391a5386057a1575396057392846721142504310,
    color 0x3129a769a758344564685775489579206631542986201130312a0,
    color 0x8279708a826a5395a6356391a9642631098356473510274417820,
    color 0x27473243a99320561a760587a1678598a85392649a01142864310,
    color 0x3479a642175832738965068757668a03929583a48610142254310,
    color 0xa4863a759a9035534865769756a73694861823748702112201350,
    color 0x374a4895109a3653a60587867a197380559623840812142274310,
    color 0x7143669153088793a605879a75109587638625945842142204310,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    color 0x9715a52439924376a45640878a376078531692855a20113861240,
    color 0x238675a4475378943546894189696530839256176710221012340,
    reject 1]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2320_4288 : Classical.choose (branch_form_goal 1 3 [52, 140, 2320, 4288]) :=
  from_hybrid_multiple_tree 1 3 [52, 140, 2320, 4288] treecertify2320_4288 (by decide +kernel)

private def treecertify2320_4354 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x39466885727184536a7494356025ba67b9a29ab8a801241102730, (packedPaletteRows 5 0x13c005c404d1026820b408)) [(0x384564b671923875753844963061b347ab6b7a18180218220b730, (packedPaletteRows 3 0x5e2027080b420))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    color 0x30a88662745937a84697a890345327513404a1679712192201a80,
    shareMany (0x32a4695896418b7a97a84b36843b56958a032b9a7501221102940, (packedPaletteRows 3 0x57000f0807804)) [(0x91789aa24b2384656b953a6bb6539540687519a88504112201430, (packedPaletteRows 4 0x7e0056200f0813804))] [reject 1, reject 1, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    color 0x81639135480239575699a0685873a74058676a456942712201430,
    color 0x352568943764316a298879627864917035894a754802124105360,
    color 0x36450372a1568489a539a850584792679a3328764801214162350,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    color 0xa4392a087487520148576690a45684a0689372657621331153240,
    color 0x6209545837a6048957aa420741a83750368716583712321812540,
    color 0x6249459a8403155a68708247a1876753069518a99612321702540,
    color 0x527635846490a14179a0a298a6517760843496579712325302410,
    reject 1]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2320_4354 : Classical.choose (branch_form_goal 1 3 [52, 140, 2320, 4354]) :=
  from_hybrid_multiple_tree 1 3 [52, 140, 2320, 4354] treecertify2320_4354 (by decide +kernel)

private def treecertify2320_4356 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    color 0x46863a83275a19802759435497793525a8447536a710261016820,
    color 0x729547a438631a50482a9874595646a38369872a9a10221017340,
    color 0x68294a973835927a7a584650273984576a1652475810312061430,
    color 0xa7499423100863a585660587857617a899368a245613142274310,
    color 0x7434a8127951239615a506876859a89a625376848603142204310,
    color 0x247994311583067568a60587961a26a8983762a45803142274310,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    color 0x248359357462a9a9746486a09a174635771a68396710221015340,
    color 0x2395485454179aa967886a70681a367387a259634710224062510,
    color 0xa485653a431290827493968a978656547269a4855710221016430,
    reject 1]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2320_4356 : Classical.choose (branch_form_goal 1 3 [52, 140, 2320, 4356]) :=
  from_hybrid_multiple_tree 1 3 [52, 140, 2320, 4356] treecertify2320_4356 (by decide +kernel)

private def treecertify2320_4360 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    color 0x3046a0687552846945a7376903937851790352a49a121a2241560,
    share 0x415978729a074ba5934b880746b59ba58a819b255862112201370 (packedPaletteRows 3 0x1e200f0807420),
    color 0x6a3875842a170386794a56795643a429558743a24502118102360,
    color 0x472654196a053182a958074615a93806464273955a32172907310,
    color 0x945a341287316a56183806579583679a57a356246702142204310,
    color 0x4689457902139a7586390a67a75853076376a2845612142204310,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    color 0x97153683473204a9a89450a367685507661a52895642112201430,
    color 0x25a39548317042682799086aa7904691851687348913253405120,
    color 0x2563159878094353a84087a671a4960758a26514a613221402530,
    color 0xa38008542713967951347a9046554097886741a565132262a4130,
    reject 1]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2320_4360 : Classical.choose (branch_form_goal 1 3 [52, 140, 2320, 4360]) :=
  from_hybrid_multiple_tree 1 3 [52, 140, 2320, 4360] treecertify2320_4360 (by decide +kernel)

private def treecertify2320_4384 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    color 0x35944567290512936a5730a84867a820367a38649612119704250,
    color 0xa09754781343296545686a403769a5a87532a9879212123801540,
    color 0x4526a568940519376318073234a794a8637265849312125804610,
    shareMany (0x317b92a528298456ba759a5a73b640587869a4377804613301420, (packedPaletteRows 4 0x1e001e200b0803402)) [(0x71a9b5829a2b84635b62ba96835540687341a5966804113301420, (packedPaletteRows 4 0x7e003e202f080b804))] [reject 1, reject 1, reject 1, exclude, exclude, exclude, exclude, exclude, exclude],
    color 0x36844996107532a8570586a976889260a57283940512143374210,
    color 0x40a93875682a434568964038497a5607971368529212123701540,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    color 0x87345676a56a41202a90978546289180753971829821334043160,
    color 0x8405062a392a9494665807712a696a3705618734a913251715320,
    color 0xa53a166282705a9459478672981680549531794a4612331803520,
    color 0x5615849349726a46502468a894165a780738915a9812321073540,
    reject 1]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2320_4384 : Classical.choose (branch_form_goal 1 3 [52, 140, 2320, 4384]) :=
  from_hybrid_multiple_tree 1 3 [52, 140, 2320, 4384] treecertify2320_4384 (by decide +kernel)

private def treecertify2320_4416 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    color 0x6574a58306a172243793804942895986a43365477510271918620,
    color 0x24a9941735812085769506877615937869237654a503142824310,
    color 0x96563543901247372855076846587a34621978347410221819350,
    color 0x715264467aa285846a2a892975664058798173455803113301420,
    color 0xa23253981719644656a5075847a4768a587a96237610432023910,
    color 0x94649531831978935506871786567a380357a2648502142274310,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    color 0x042574671889648a1597895046a85506752793169613223302140,
    color 0x63245683519789a154710a9a873764598527a948a710223042510,
    color 0x2346a4595a37675a33970676a31568479912564a4710221012530,
    reject 1]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2320_4416 : Classical.choose (branch_form_goal 1 3 [52, 140, 2320, 4416]) :=
  from_hybrid_multiple_tree 1 3 [52, 140, 2320, 4416] treecertify2320_4416 (by decide +kernel)

private def treecertify2320_4610 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x7562845491308297a3a428a806329635640a9136547951175706420 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2320_4610 : Classical.choose (branch_form_goal 1 3 [52, 140, 2320, 4610]) :=
  from_hybrid_multiple_tree 1 3 [52, 140, 2320, 4610] treecertify2320_4610 (by decide +kernel)

private def treecertify2320_4612 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x54a26247635a3198098a5105687198a287062673a54873142094310 (packedPaletteRows 1 0x9c00)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2320_4612 : Classical.choose (branch_form_goal 1 3 [52, 140, 2320, 4612]) :=
  from_hybrid_multiple_tree 1 3 [52, 140, 2320, 4612] treecertify2320_4612 (by decide +kernel)

private def treecertify2320_4616 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x64797a423968250313158a5078686a0a6397a382594981142204310 (packedPaletteRows 1 0x9c00)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2320_4616 : Classical.choose (branch_form_goal 1 3 [52, 140, 2320, 4616]) :=
  from_hybrid_multiple_tree 1 3 [52, 140, 2320, 4616] treecertify2320_4616 (by decide +kernel)

private def treecertify2320_4624 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x513a245496272930aa84972083a785045876971684a876113031420 (packedPaletteRows 1 0xb880)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2320_4624 : Classical.choose (branch_form_goal 1 3 [52, 140, 2320, 4624]) :=
  from_hybrid_multiple_tree 1 3 [52, 140, 2320, 4624] treecertify2320_4624 (by decide +kernel)

private def treecertify2320_4640 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x5069a38271572869a4563a78047a616890458537946941132203510 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2320_4640 : Classical.choose (branch_form_goal 1 3 [52, 140, 2320, 4640]) :=
  from_hybrid_multiple_tree 1 3 [52, 140, 2320, 4640] treecertify2320_4640 (by decide +kernel)

private def treecertify2320_4672 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x2439974361782608a139056871685a6a83097928534a55142024310 (packedPaletteRows 1 0x9c00)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2320_4672 : Classical.choose (branch_form_goal 1 3 [52, 140, 2320, 4672]) :=
  from_hybrid_multiple_tree 1 3 [52, 140, 2320, 4672] treecertify2320_4672 (by decide +kernel)

private def treecertify2320_4736 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x428594337a912603a78605687698a5563a087695a348a1142024310 (packedPaletteRows 3 0x17000a8105402)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2320_4736 : Classical.choose (branch_form_goal 1 3 [52, 140, 2320, 4736]) :=
  from_hybrid_multiple_tree 1 3 [52, 140, 2320, 4736] treecertify2320_4736 (by decide +kernel)

private def treecertify2320_4864 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x7148626393290a1a738550687681750957389a52764854142204310 (packedPaletteRows 2 0xf0803420)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2320_4864 : Classical.choose (branch_form_goal 1 3 [52, 140, 2320, 4864]) :=
  from_hybrid_multiple_tree 1 3 [52, 140, 2320, 4864] treecertify2320_4864 (by decide +kernel)

private def treecertify2320_6148 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    ]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2320_6148 : Classical.choose (branch_form_goal 1 3 [52, 140, 2320, 6148]) :=
  from_hybrid_multiple_tree 1 3 [52, 140, 2320, 6148] treecertify2320_6148 (by decide +kernel)

private def treecertify2320_6208 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x6324045957827343a9764960851a86865390781639aa71221015340 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2320_6208 : Classical.choose (branch_form_goal 1 3 [52, 140, 2320, 6208]) :=
  from_hybrid_multiple_tree 1 3 [52, 140, 2320, 6208] treecertify2320_6208 (by decide +kernel)

private def treecertify2320_6272 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x25930173a5468a7786954718069431a645898a25936371223062510 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2320_6272 : Classical.choose (branch_form_goal 1 3 [52, 140, 2320, 6272]) :=
  from_hybrid_multiple_tree 1 3 [52, 140, 2320, 6272] treecertify2320_6272 (by decide +kernel)

private def treecertify2320_6656 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x234699548a4130738276054a88a756567a39795a326671221015340 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2320_6656 : Classical.choose (branch_form_goal 1 3 [52, 140, 2320, 6656]) :=
  from_hybrid_multiple_tree 1 3 [52, 140, 2320, 6656] treecertify2320_6656 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2320 : Classical.choose (branch_form_goal 1 4 [52, 140, 2320]) := by
  apply from_cover_form_goal 1 3 [52, 140, 2320] [2564, 2624, 2688, 4114, 4162, 4164, 4168, 4176, 4226, 4240, 4256, 4288, 4354, 4356, 4360, 4384, 4416, 4610, 4612, 4616, 4624, 4640, 4672, 4736, 4864, 6148, 6208, 6272, 6656] [0, 0, 0, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 2, 2, 2, 0, 0, 0, 0, 2]
  · decide +kernel
  · apply (Classical.choose_spec (cover_form_goal 1 3 [52, 140, 2320] [2564, 2624, 2688, 4114, 4162, 4164, 4168, 4176, 4226, 4240, 4256, 4288, 4354, 4356, 4360, 4384, 4416, 4610, 4612, 4616, 4624, 4640, 4672, 4736, 4864, 6148, 6208, 6272, 6656])).mpr
    intro m hm ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (Classical.choose_spec (branch_form_goal 1 3 [52, 140, 2320, 2564])).mp certify2320_2564 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [52, 140, 2320, 2624])).mp certify2320_2624 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [52, 140, 2320, 2688])).mp certify2320_2688 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [52, 140, 2320, 4114])).mp certify2320_4114 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [52, 140, 2320, 4162])).mp certify2320_4162 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [52, 140, 2320, 4164])).mp certify2320_4164 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [52, 140, 2320, 4168])).mp certify2320_4168 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [52, 140, 2320, 4176])).mp certify2320_4176 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [52, 140, 2320, 4226])).mp certify2320_4226 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [52, 140, 2320, 4240])).mp certify2320_4240 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [52, 140, 2320, 4256])).mp certify2320_4256 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [52, 140, 2320, 4288])).mp certify2320_4288 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [52, 140, 2320, 4354])).mp certify2320_4354 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [52, 140, 2320, 4356])).mp certify2320_4356 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [52, 140, 2320, 4360])).mp certify2320_4360 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [52, 140, 2320, 4384])).mp certify2320_4384 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [52, 140, 2320, 4416])).mp certify2320_4416 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [52, 140, 2320, 4610])).mp certify2320_4610 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [52, 140, 2320, 4612])).mp certify2320_4612 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [52, 140, 2320, 4616])).mp certify2320_4616 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [52, 140, 2320, 4624])).mp certify2320_4624 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [52, 140, 2320, 4640])).mp certify2320_4640 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [52, 140, 2320, 4672])).mp certify2320_4672 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [52, 140, 2320, 4736])).mp certify2320_4736 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [52, 140, 2320, 4864])).mp certify2320_4864 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [52, 140, 2320, 6148])).mp certify2320_6148 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [52, 140, 2320, 6208])).mp certify2320_6208 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [52, 140, 2320, 6272])).mp certify2320_6272 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [52, 140, 2320, 6656])).mp certify2320_6656 ht

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1.H3 := by
  apply (Classical.choose_spec (cover_form_goal 1 4 [52, 140] [2320])).mpr
  intro m hm ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl
  · exact (Classical.choose_spec (branch_form_goal 1 4 [52, 140, 2320])).mp certify2320 ht
