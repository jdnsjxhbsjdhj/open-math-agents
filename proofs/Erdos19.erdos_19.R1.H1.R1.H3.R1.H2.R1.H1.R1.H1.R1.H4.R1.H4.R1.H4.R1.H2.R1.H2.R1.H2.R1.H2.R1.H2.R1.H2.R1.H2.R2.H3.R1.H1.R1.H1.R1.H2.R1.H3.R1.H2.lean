import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1

/-! Verify a bounded group of outside-star outside-star colorings. -/

open E19OutsideBoundedCoverage E19OutsideBoundedTree
open E19OutsideHybridTree (from_hybrid_multiple_tree)

private def packedPaletteRows : Nat → Nat → List (Nat × Nat)
  | 0, _ => []
  | n+1, bits => (bits &&& 8191, (bits >>> 13) &&& 15) :: packedPaletteRows n (bits >>> 17)

private def treecertify2564_3088 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    color 0x3406a197652290a485a78980a687523985793745a512413631420,
    color 0xa452870013a693479a83479a80367156058829568912421162430,
    color 0x598264149764837a627a8a90253a4966513a85267a01213031840,
    color 0x69038a2413574a5885479a9460869506926817357512321102340,
    color 0x7461839a3285a42058a67705953760657271a6988a31214041230,
    color 0x402973896a8a1543a89273015959367675057a267512124406830,
    color 0xa41985449a370825289a67647a539570682613a56501213371240,
    color 0x408286a3869510344796540a394577506a7215895612123372140,
    color 0x9a31a4830969037245a4608786594057a63127855821213761240,
    color 0x5468797932210854a952603a869874a8569645373412a14107520,
    color 0x7a9a2158746943702874a4896a39a686513689278601213031240,
    color 0x748a65963709218a382715920756469052749836a811324046310,
    color 0x7468121683a957348647aa76395485760238a9159302123052140,
    color 0x6929780783483951654a749051436850a34625717412123062890,
    color 0x74193a6495a593a8462064879a378568032817658621213701240,
    shareMany (0x964b57a42028053b596a3380768a3940b67826a5b611214481230, (packedPaletteRows 4 0x9c404e101e840d408)) [(0x3ab53924b308274a86a7968073786a9978b428654b11214061230, (packedPaletteRows 6 0x17200b4805a202d0816810b404))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    color 0x23a528975601793448573670a8946869a71a68595614321012340,
    color 0x4318695a83250749a952637a65a730756921a4857981214401230,
    color 0x843925237467a81954aa678096a840965587a6327611213302540,
    color 0x72159238456580a8639084678a769560a971a2356a41312071340,
    color 0x5236a135748052a75960847684679908a16729356a41213301240,
    color 0xa74a93643927804952a0867464375580623698a58611213051240,
    color 0x3254769645453a80a5837740818a79608a9923756712126012340,
    color 0xa847a16937387024789351498a245895691a62575605312201340,
    color 0x672a4595a607819345a3884076985a67437264a55412321012390,
    color 0x3495420a755863a1964780646a78989702361875a712123032140,
    color 0x2368277a454908486a1a840553a97075685216379716123032140,
    color 0xa39872454950a35a4160748674938605723867158712123602140,
    color 0x35a7451897543a19a8682670a6948075678693156824123302140,
    color 0x50243875a60a683857967549964a5a794892137a4612321102350,
    color 0x4624358405971a95a7280936368a27068a7986455612351103420,
    color 0x746585422458a0a39470679398a2669073a786915612315031420]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2564_3088 : Classical.choose (branch_form_goal 1 3 [52, 140, 2564, 3088]) :=
  from_hybrid_multiple_tree 1 3 [52, 140, 2564, 3088] treecertify2564_3088 (by decide +kernel)

private def treecertify2564_3136 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    color 0x5304281a9782930965738075468a495650796a587a14312261340,
    color 0x7a235649a85706698244639a055168405784a9328912321013760,
    color 0x46393817624a79a475325a0483879a43659621871701251502640,
    color 0xa49162358615076875939a480696a057873a92458521231043760,
    color 0x4362378a5915a486a92653171896770589a746285701234403210,
    color 0x463a814746209572a689a07238598340756827a58213124501630,
    color 0x487530869a20436a917574683269716a9a5178629701253325140,
    color 0x3a02493624568967a653178078914406a948532a8711259503210,
    color 0x4785346631a7924a82587946695841509369152aa701273025140,
    color 0xa68352798a4570549a20691832237683a09765349711417046520,
    color 0x7a4863592105763594a2540938836540969a24379611276702150,
    color 0x5438326a570869986538719a05654790327491a6a912124047350,
    color 0x35152324896790895a76743a94a7370454a86529a701261614530,
    color 0x4388590a179406654a64375878245596a27638196512132023140,
    color 0x374548a6576328371842530993a681a95591a8276701246024130,
    color 0x432a4309a6985282967a79583058a736507798a47811241014230,
    color 0xa714690925580769a549854a36a34382984671324321761082750,
    color 0x4263471568945aa83176924357a8670a8831927a3701235502140,
    color 0x4323589685074297a750a6188691aa796526a4936711234403210,
    color 0x45637895214a194a73607182a85297a9884356792701235603410,
    color 0x345423638a747a6892597086a819396a0174625a6701251512430,
    color 0x324a96458927754384598603a6184675018692575701231316240,
    color 0x3624699508540aa723446a083174a5989a3372890712165516240,
    color 0x326a2184a6580715479a290856763944994a51374601523732180,
    color 0x37a409159a503695687867450256a68174a173890721243324150,
    color 0x31547625a39a38639a168274a97867610824965a4701245502130,
    color 0x613a5248a795706457234098a8964098a578932a8921321013540,
    color 0x3464356a209479815857309aa49871a78981a7625701236623140,
    color 0x354a15736780a215826807a575439831a9a864234701264623150,
    color 0x406471359678521872454380569a4a08983a97619621316203750,
    color 0x3a8461974056946a8058934767492107875821965621352203140,
    color 0x3549a4568a70678520591873987a42609714286a4612314031250]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2564_3136 : Classical.choose (branch_form_goal 1 3 [52, 140, 2564, 3136]) :=
  from_hybrid_multiple_tree 1 3 [52, 140, 2564, 3136] treecertify2564_3136 (by decide +kernel)

private def treecertify2564_3200 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    color 0x438214a065872396a498a89640a958475066753a9612312071340,
    color 0xa450926606934875984287a3503671590a7825968513421172430,
    color 0x8a7643895574185497a239a076486a96535196281601231023540,
    color 0xa257942694a630974a346580798a6098736718528711321052340,
    color 0x74529318440a72683a9a9046a578107561296a879331231605240,
    color 0x3029a876a9684567534549017341a2784505462875121323016a0,
    color 0x305174a6941728a5489680358926a6750268953a7542132306140,
    color 0x3905a127896435469a809762258476a807856413451213530a120,
    color 0x6487431550a8587243890674154a90756a2396759721231603240,
    color 0x285a57026891244a896a97368032987930a467357611451035420,
    color 0x3596834669247a297a57a38490a4158658a597121501231023640,
    color 0x562a2584079183a893746a7905564970a34879627811321062350,
    color 0x83635a2406419776528a89059a718570aa9385261541231063240,
    color 0x382794034571694569837a505298aa5086a837247a11642023610,
    color 0x96a74175a8044983654096a3854a1075632689571621231307240,
    color 0x4235746a01569298725a748603713a88907689a55613241014230,
    color 0x3a7649964a281585a2405843a96876750295a8365811231306240,
    color 0x8439282753094aa856959748754a1075696a15231661231307240,
    color 0x60352678a84019546248a756965a74a955728a398a11723302160,
    color 0x583297a670139486764a085275a490756235a9871641321205340,
    color 0x96483a2671548a9673a84950a4879790a52316871701231523640,
    color 0x684336524a19a589497a428049568075626187351571321207340,
    color 0x3205a48964907398634460a97854821738a36a52a712165512340,
    color 0x5a36a5749780168914513279a44692a8525679386401236302510,
    color 0xa576a26434809594387059a31795a804643718262312132601450,
    color 0x7a4829582901343456250798987a5075685617a31661231307240,
    color 0x34947659054318a8326a0379832a7702aa9754686712165502130,
    color 0x791437859021584a636089456528707562136987a542132603140,
    color 0x7564079a368447a3865480a7869a2a59038276512812312051340,
    color 0x45346a67257180a8654a803489476012973298a59612357013240,
    color 0x72643785895a5489305a4276956a7a68039a16484612341102350,
    color 0x524704a43965985a6851a9703985767027a129834612314031250]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2564_3200 : Classical.choose (branch_form_goal 1 3 [52, 140, 2564, 3200]) :=
  from_hybrid_multiple_tree 1 3 [52, 140, 2564, 3200] treecertify2564_3200 (by decide +kernel)

private def treecertify2564_3328 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    color 0x872465a3837a904a958668490596a520576273986911312021340,
    color 0xa287a41a3380495473609328763961560977928a9716421102430,
    color 0x325a3156a4a6789418776840924976574658941387012350231a0,
    color 0x3a69a5640564397854a1429580578870a491638a0721213321650,
    color 0x324a874355416a593786875985a97603817946329701214602350,
    color 0x368a664354793279458458a270921460a98378a92711256501340,
    color 0x3274869364895aa3574571328569394a01a465785701216021430,
    color 0x495676848361403980543a927285aa5072a635983711236025140,
    color 0x3579564a4613629a12576038a948783791a347294701254025160,
    color 0x302676a964978286375451893097a53a835358a75712142401690,
    color 0x38a5453624597a643a796214807a49693167398a5701215021340,
    color 0x368595371480a67916a06a9423567a03942391585721245402160,
    color 0x471365a85396808695762a972376a95a4a8573213701213021560,
    color 0x38a57648046271a494509a2325769978a5163a876712136305120,
    color 0x3857649164a37296a9568a072a6481389a5498124701254025160,
    color 0x38730568245793a265456790186358a4a609276497112934a1250,
    color 0x30a6457374358252798869a310579985a2a849676711264401230,
    color 0x426a85a11307923857969475a6958758497826a3570123a306210,
    color 0x4725165803294a387a5073968916798755a392813761234401260,
    color 0x3a265683468247839150947373a95895762471989701246501230,
    color 0x3843632457019a158650a873726a8a67917864a25701254426130,
    color 0x4576246391408a739254a987a8965107897521a33701236652140,
    color 0x3294657054038a7683446a7081a865783a9a73620712125512340,
    color 0x376a2691147325a385745693809857a895264a878701241406230,
    color 0x30981694a481537396885632a0a366079546a2794721254502130,
    color 0x413a652923a0818962a65487a78697695987536a5701243304210,
    color 0x304625a8546713987869a3407829a9078a7351926712165502140,
    color 0x3746546169a817a3265a0792a289489519852a732701274405160,
    color 0x375064248693a2368659871096187873a13947524701254521360,
    color 0xa534756894016245a91405a763985097818623a98621346203150,
    color 0xa2548435593074869059a874681a7970a3179a824612321012350,
    color 0x78a24504615a58967653a9089574312073a671924621364032150]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2564_3328 : Classical.choose (branch_form_goal 1 3 [52, 140, 2564, 3328]) :=
  from_hybrid_multiple_tree 1 3 [52, 140, 2564, 3328] treecertify2564_3328 (by decide +kernel)

private def treecertify2564_4114 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x831a29a147950254637493858076a96748605776829561312201340, (packedPaletteRows 5 0x9880a94054882a4105108)) [(0x43a98912682402783aa456976a40529754750686a39561312071340, (packedPaletteRows 4 0x3a104448222111104)), (0x831a246147850294837a936570a969467560575792a561312201340, (packedPaletteRows 4 0xa94054820a21090a0))] [color 0x378484196725a372424a595680a99a6785693a86a601213031240, color 0x4973682a5a801084373416657049465869aa93270221512175340, exclude, color 0x93aa5612249478348596764a856974275062685a2501312071340, exclude, exclude, exclude, exclude, exclude, exclude, color 0x5319a2124699843a94356470854a2677056768a26201312571340, exclude, color 0x23a91849647283094583854a766894a7065627595601312721340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2564_4114 : Classical.choose (branch_form_goal 1 3 [52, 140, 2564, 4114]) :=
  from_hybrid_multiple_tree 1 3 [52, 140, 2564, 4114] treecertify2564_4114 (by decide +kernel)

private def treecertify2564_4162 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x925a82a9483664307678357392508317650679854965a1421012430, (packedPaletteRows 8 0x7c0854a02a4415210a90444422220890a0)) [(0x69224935518734089853767809236376150a6768a45a51421102430, (packedPaletteRows 5 0xf8109a104d02268089120)), (0x27334a920189548039658aa8203595a71660575a746891421162430, (packedPaletteRows 7 0x3f001e900f4207a081c880e4109120))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2564_4162 : Classical.choose (branch_form_goal 1 3 [52, 140, 2564, 4162]) :=
  from_hybrid_multiple_tree 1 3 [52, 140, 2564, 4162] treecertify2564_4162 (by decide +kernel)

private def treecertify2564_4164 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0xa4982574731a485396a7159702846369a75612698a5580123302140, (packedPaletteRows 8 0x2c805604128409408891044821a140f082)) [(0x749a358462194752a8a6159a03748267a9561389765580132203140, (packedPaletteRows 7 0x1e401b10094204a045480a2140d090)), (0x7495348a6814576299a815a603974257686513972a58a0132203140, (packedPaletteRows 6 0xf20094204a0434282a120d082))] [exclude, exclude, exclude, color 0x581786303722480949625692158a259a6a9356749613417041320, color 0x2573a324521318908a957086a495456806948a23911a631064250, color 0x726821354869a473a45915097639a5856132895a9a40123702140, color 0x293798a0513624094564a613873a97176a5247896415842023510, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2564_4164 : Classical.choose (branch_form_goal 1 3 [52, 140, 2564, 4164]) :=
  from_hybrid_multiple_tree 1 3 [52, 140, 2564, 4164] treecertify2564_4164 (by decide +kernel)

private def treecertify2564_4168 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0xa97241a7053940638864577820945458650738a2196591321162340, (packedPaletteRows 5 0x15880ac084d08268091220)) [(0x296841726735406387a4890529a474a5a86535791a6581321102340, (packedPaletteRows 5 0x13c009a02048422404d0a0)), (0x82a495420495736a8a793656870a96a865703186752791321012340, (packedPaletteRows 6 0xb800922049084c41262047082))] [exclude, color 0x81a3a3847966091294a6847895672650723571867904132253140, exclude, exclude, exclude, color 0x461a8978a3462849379269825746575602a13756920132101a340, color 0x5390a6471287098545686573428674a96673194aa421231103980, exclude, exclude, exclude, color 0x84234021358a96756896974a80a57596726817359601321152340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2564_4168 : Classical.choose (branch_form_goal 1 3 [52, 140, 2564, 4168]) :=
  from_hybrid_multiple_tree 1 3 [52, 140, 2564, 4168] treecertify2564_4168 (by decide +kernel)

private def treecertify2564_4176 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x94282614187a4a395759a459286a37565607386791a670123032140, (packedPaletteRows 5 0x9408891044820a20430a0)) [(0x81223746a3979a418789a55782445a966057965813a560123302140, (packedPaletteRows 4 0xac400d080a4047108)), (0x32897a421406530186748969a055a79606578136792a94123532140, (packedPaletteRows 4 0x2e003e402240430a0))] [color 0x84221379516a64899a7484852a798a560575a6195630123302140, exclude, exclude, color 0x52947a57a6040839a469528764319475667283599601123312540, exclude, color 0x82936879718a35464654725a564a96a0775a2416a510123032190, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2564_4176 : Classical.choose (branch_form_goal 1 3 [52, 140, 2564, 4176]) :=
  from_hybrid_multiple_tree 1 3 [52, 140, 2564, 4176] treecertify2564_4176 (by decide +kernel)

private def treecertify2564_4226 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x248a935253764198037516792308a8a463067598a76571124042130, (packedPaletteRows 6 0x1b080d240a9104c48262113104)) [(0x65a027394754982a39276a82631903164570569a875a51124401730, (packedPaletteRows 3 0x4604168411210)), (0x5a70421735929438a836a79a853603986570566a972641124201730, (packedPaletteRows 4 0xaa045501126009108))] [exclude, exclude, color 0x63254833a60714a889a15860734587970564265aa521124702130, exclude, color 0x842393265871435a917236a8099856a705696a576501124742130, color 0x96234a959707451881674463850978a7506836275821132023140, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2564_4226 : Classical.choose (branch_form_goal 1 3 [52, 140, 2564, 4226]) :=
  from_hybrid_multiple_tree 1 3 [52, 140, 2564, 4226] treecertify2564_4226 (by decide +kernel)

private def treecertify2564_4240 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x942814a285436150a59a87a7968a379460572837695750123632140, (packedPaletteRows 5 0x78404a104482062403102)) [(0x4922a375714180a457891aa48263568956076a79835850123362140, (packedPaletteRows 5 0x13c009a021480aa2115104)), (0x2788341a6a715290449568a3498a4286605795371a6570132623140, (packedPaletteRows 4 0x3c803d081e8111202))] [exclude, exclude, exclude, exclude, color 0xa2332984756408417a658469769456057952713a5710123a32140, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2564_4240 : Classical.choose (branch_form_goal 1 3 [52, 140, 2564, 4240]) :=
  from_hybrid_multiple_tree 1 3 [52, 140, 2564, 4240] treecertify2564_4240 (by decide +kernel)

private def treecertify2564_4256 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x9620281349537a498574a542760439657056876a319561123802140, (packedPaletteRows 4 0x3c2056042a4205102)) [(0x429a378654703159664a9a702848594a60575a21986761123302140, (packedPaletteRows 4 0x2e0044820e2107102)), (0x24a5178395794280174aa83940689265065731698a7766132023140, (packedPaletteRows 3 0x250216420b202))] [exclude, color 0x2367412a9443758646565289705a3798a95a6814a801123032170, exclude, color 0x457829a68338401aa7832975a3569605791275687501124642130, exclude, exclude, exclude, exclude, color 0x7842a388a92164945430796a96a48650737612985601132273140, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2564_4256 : Classical.choose (branch_form_goal 1 3 [52, 140, 2564, 4256]) :=
  from_hybrid_multiple_tree 1 3 [52, 140, 2564, 4256] treecertify2564_4256 (by decide +kernel)

private def treecertify2564_4288 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x23607814597489a4756aa9563809482660578a39257571132203140, (packedPaletteRows 4 0x3e0056042a420f108)) [(0x23694815498524aa769569a307854276056778a3695871132023140, (packedPaletteRows 5 0x7c0099043c80922409110)), (0x68323719a4586405a7489478a0542659056779a8623a51132023140, (packedPaletteRows 4 0x6c084502228087300))] [color 0x5a2394016a8512296387a098238726991a6357466310735857120, color 0x293a519a4682477654984a7350678a95638267595601132023140, exclude, exclude, exclude, exclude, exclude, exclude, color 0x40a592874338479a698104a68793a756063a18973112213605240, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2564_4288 : Classical.choose (branch_form_goal 1 3 [52, 140, 2564, 4288]) :=
  from_hybrid_multiple_tree 1 3 [52, 140, 2564, 4288] treecertify2564_4288 (by decide +kernel)

private def treecertify2564_4354 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0xa63352882752819707a1940182a9459a46950a47635491413035720, (packedPaletteRows 6 0x1b80158806a1035041a8087208)) [(0x42972a4854257869065a830618392a7963965a35647381314071520, (packedPaletteRows 3 0x15080a810f220)), (0x9514a23034232790889a56256189a7a846689536547a41714071320, (packedPaletteRows 1 0xb408))] [exclude, color 0xa985346278490521352a9429a82a976568a465378301741107520, exclude, color 0x379564215aa824a45789206837423a15a96376548701871103520, color 0x4763a27931285a259786843920584699087376458901531146720, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2564_4354 : Classical.choose (branch_form_goal 1 3 [52, 140, 2564, 4354]) :=
  from_hybrid_multiple_tree 1 3 [52, 140, 2564, 4354] treecertify2564_4354 (by decide +kernel)

private def treecertify2564_4356 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0xa7119a5274943287096485569748a38a69568362a51650213031240, (packedPaletteRows 5 0x98407a103d021e8047208)) [(0x26a9926541815347a78a4646928708475956375198aa70123032140, (packedPaletteRows 4 0x6a043500a64407202)), (0xa71186a249543287098647564798a3a459568392651650213031240, (packedPaletteRows 5 0xfc00ac403d021e8047208))] [exclude, exclude, exclude, exclude, color 0x9363a6284572405798a748a569a94785661827538510231013240, color 0x79152a48237485a496718674904a5795683192a55660213031240, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2564_4356 : Classical.choose (branch_form_goal 1 3 [52, 140, 2564, 4356]) :=
  from_hybrid_multiple_tree 1 3 [52, 140, 2564, 4356] treecertify2564_4356 (by decide +kernel)

private def treecertify2564_4360 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x54a7832a61837290528159897a601564067a694a382921324046310, (packedPaletteRows 5 0x9c005c083ca01e440f202)) [(0x25978723614a1396068a4987210a446506a84a53826941325057310, (packedPaletteRows 5 0xbc00ac203ca022420f202)), (0xa38292856138175a09a73807416a956479064695732651425042310, (packedPaletteRows 2 0xf8007404))] [exclude, exclude, exclude, color 0x4795043815632756984925860a4656a3828376918701127291350, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2564_4360 : Classical.choose (branch_form_goal 1 3 [52, 140, 2564, 4360]) :=
  from_hybrid_multiple_tree 1 3 [52, 140, 2564, 4360] treecertify2564_4360 (by decide +kernel)

private def treecertify2564_4368 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x947882915a43410a669a57a6289a874550672361987760123532140, (packedPaletteRows 4 0x3c2025080e4811220)) [(0x4829613789a357041a4896907486348a05761a25396532123602140, (packedPaletteRows 4 0x7c404501228053208))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2564_4368 : Classical.choose (branch_form_goal 1 3 [52, 140, 2564, 4368]) :=
  from_hybrid_multiple_tree 1 3 [52, 140, 2564, 4368] treecertify2564_4368 (by decide +kernel)

private def treecertify2564_4384 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x432a985871325796046503647989584a5a046923415761162023180, (packedPaletteRows 6 0x2310074083a0254a02a4215202)) [(0x9a325980713526748465468579087439350a72a6413641162023180, (packedPaletteRows 5 0x15c00aa4055042a8105208)), (0x378aa29071895376a45662547908a3544608296851a591123032170, (packedPaletteRows 3 0x36041e8105202))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2564_4384 : Classical.choose (branch_form_goal 1 3 [52, 140, 2564, 4384]) :=
  from_hybrid_multiple_tree 1 3 [52, 140, 2564, 4384] treecertify2564_4384 (by decide +kernel)

private def treecertify2564_4416 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x94277a31869a1246841534705a9a9645506723a9768860132523140, (packedPaletteRows 3 0x1e041e440f208)) [(0x63843a924755609a9741590a8649482a056771658238a1132203140, (packedPaletteRows 1 0x5880))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2564_4416 : Classical.choose (branch_form_goal 1 3 [52, 140, 2564, 4416]) :=
  from_hybrid_multiple_tree 1 3 [52, 140, 2564, 4416] treecertify2564_4416 (by decide +kernel)

private def treecertify2564_4610 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x629456a537907132a38576a4368099a7357506492878a1241014230 (packedPaletteRows 1 0x5420)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2564_4610 : Classical.choose (branch_form_goal 1 3 [52, 140, 2564, 4610]) :=
  from_hybrid_multiple_tree 1 3 [52, 140, 2564, 4610] treecertify2564_4610 (by decide +kernel)

private def treecertify2564_4616 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x328946545790a1428897a6a946307a8575066387295571231013240 (packedPaletteRows 1 0x5420)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2564_4616 : Classical.choose (branch_form_goal 1 3 [52, 140, 2564, 4616]) :=
  from_hybrid_multiple_tree 1 3 [52, 140, 2564, 4616] treecertify2564_4616 (by decide +kernel)

private def treecertify2564_4624 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x8a2247836151304694971a74a8575698065758237a6659123302140 (packedPaletteRows 3 0x57002a8115404)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2564_4624 : Classical.choose (branch_form_goal 1 3 [52, 140, 2564, 4624]) :=
  from_hybrid_multiple_tree 1 3 [52, 140, 2564, 4624] treecertify2564_4624 (by decide +kernel)

private def treecertify2564_4640 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x925083a634847a91276a5a14908a854676508972536311213075240 (packedPaletteRows 2 0x1b1009840)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2564_4640 : Classical.choose (branch_form_goal 1 3 [52, 140, 2564, 4640]) :=
  from_hybrid_multiple_tree 1 3 [52, 140, 2564, 4640] treecertify2564_4640 (by decide +kernel)

private def treecertify2564_4672 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x14976238407a891974a238a9465a561456072358a67670231153240 (packedPaletteRows 1 0x7810)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2564_4672 : Classical.choose (branch_form_goal 1 3 [52, 140, 2564, 4672]) :=
  from_hybrid_multiple_tree 1 3 [52, 140, 2564, 4672] treecertify2564_4672 (by decide +kernel)

private def treecertify2564_4736 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x8461425183a04896983a29a0746976a505675329618a77321102340 (packedPaletteRows 3 0x1604128409408)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2564_4736 : Classical.choose (branch_form_goal 1 3 [52, 140, 2564, 4736]) :=
  from_hybrid_multiple_tree 1 3 [52, 140, 2564, 4736] treecertify2564_4736 (by decide +kernel)

private def treecertify2564_4864 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x28746384a7a3905a948656189044a7520576625378a951312021340 (packedPaletteRows 2 0x228111404)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2564_4864 : Classical.choose (branch_form_goal 1 3 [52, 140, 2564, 4864]) :=
  from_hybrid_multiple_tree 1 3 [52, 140, 2564, 4864] treecertify2564_4864 (by decide +kernel)

private def treecertify2564_5122 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x6302594a9425a7863923867269a108a712307963745471154501320 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2564_5122 : Classical.choose (branch_form_goal 1 3 [52, 140, 2564, 5122]) :=
  from_hybrid_multiple_tree 1 3 [52, 140, 2564, 5122] treecertify2564_5122 (by decide +kernel)

private def treecertify2564_5124 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x79491a68325387a24a49871a5876068749562613a59560213301240 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2564_5124 : Classical.choose (branch_form_goal 1 3 [52, 140, 2564, 5124]) :=
  from_hybrid_multiple_tree 1 3 [52, 140, 2564, 5124] treecertify2564_5124 (by decide +kernel)

private def treecertify2564_5128 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x3a56284a438069735463a99840172654709a2597186851125201340 (packedPaletteRows 1 0x13810)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2564_5128 : Classical.choose (branch_form_goal 1 3 [52, 140, 2564, 5128]) :=
  from_hybrid_multiple_tree 1 3 [52, 140, 2564, 5128] treecertify2564_5128 (by decide +kernel)

private def treecertify2564_5136 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x3a47416184595830aa578979a0486a9707566382715592123032140 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2564_5136 : Classical.choose (branch_form_goal 1 3 [52, 140, 2564, 5136]) :=
  from_hybrid_multiple_tree 1 3 [52, 140, 2564, 5136] treecertify2564_5136 (by decide +kernel)

private def treecertify2564_5152 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x87032817362a548696452a09581697a39a704259a76561413302480 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2564_5152 : Classical.choose (branch_form_goal 1 3 [52, 140, 2564, 5152]) :=
  from_hybrid_multiple_tree 1 3 [52, 140, 2564, 5152] treecertify2564_5152 (by decide +kernel)

private def treecertify2564_5184 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x92813423759648aa16942475a0949a7556076a75138750123362140 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2564_5184 : Classical.choose (branch_form_goal 1 3 [52, 140, 2564, 5184]) :=
  from_hybrid_multiple_tree 1 3 [52, 140, 2564, 5184] treecertify2564_5184 (by decide +kernel)

private def treecertify2564_5248 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x743493a5708251998674a6598048926a57062685a736a1132023140 (packedPaletteRows 1 0xf810)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2564_5248 : Classical.choose (branch_form_goal 1 3 [52, 140, 2564, 5248]) :=
  from_hybrid_multiple_tree 1 3 [52, 140, 2564, 5248] treecertify2564_5248 (by decide +kernel)

private def treecertify2564_5376 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x8964a3a471304989a815425069757986067571236a8a72123302140 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2564_5376 : Classical.choose (branch_form_goal 1 3 [52, 140, 2564, 5376]) :=
  from_hybrid_multiple_tree 1 3 [52, 140, 2564, 5376] treecertify2564_5376 (by decide +kernel)

private def treecertify2564_6160 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x4a95813263505742a85a9407486a967376a93216785671213801240 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2564_6160 : Classical.choose (branch_form_goal 1 3 [52, 140, 2564, 6160]) :=
  from_hybrid_multiple_tree 1 3 [52, 140, 2564, 6160] treecertify2564_6160 (by decide +kernel)

private def treecertify2564_6208 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x84623650523579a9a478a63809437a484980719a425571261016230 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2564_6208 : Classical.choose (branch_form_goal 1 3 [52, 140, 2564, 6208]) :=
  from_hybrid_multiple_tree 1 3 [52, 140, 2564, 6208] treecertify2564_6208 (by decide +kernel)

private def treecertify2564_6272 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x0594823483a8672894a6a93065457a9176502a51798631231105240 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2564_6272 : Classical.choose (branch_form_goal 1 3 [52, 140, 2564, 6272]) :=
  from_hybrid_multiple_tree 1 3 [52, 140, 2564, 6272] treecertify2564_6272 (by decide +kernel)

private def treecertify2564_6400 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x635a70549942a3879456261847047396a8058516379371213021540 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2564_6400 : Classical.choose (branch_form_goal 1 3 [52, 140, 2564, 6400]) :=
  from_hybrid_multiple_tree 1 3 [52, 140, 2564, 6400] treecertify2564_6400 (by decide +kernel)

private def treecertify2564_7168 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x0a38646297463252a578659713087a49905853197a8371214401260 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2564_7168 : Classical.choose (branch_form_goal 1 3 [52, 140, 2564, 7168]) :=
  from_hybrid_multiple_tree 1 3 [52, 140, 2564, 7168] treecertify2564_7168 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2564 : Classical.choose (branch_form_goal 1 4 [52, 140, 2564]) := by
  apply from_cover_form_goal 1 3 [52, 140, 2564] [3088, 3136, 3200, 3328, 4114, 4162, 4164, 4168, 4176, 4226, 4240, 4256, 4288, 4354, 4356, 4360, 4368, 4384, 4416, 4610, 4616, 4624, 4640, 4672, 4736, 4864, 5122, 5124, 5128, 5136, 5152, 5184, 5248, 5376, 6160, 6208, 6272, 6400, 7168] [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  · decide +kernel
  · apply (Classical.choose_spec (cover_form_goal 1 3 [52, 140, 2564] [3088, 3136, 3200, 3328, 4114, 4162, 4164, 4168, 4176, 4226, 4240, 4256, 4288, 4354, 4356, 4360, 4368, 4384, 4416, 4610, 4616, 4624, 4640, 4672, 4736, 4864, 5122, 5124, 5128, 5136, 5152, 5184, 5248, 5376, 6160, 6208, 6272, 6400, 7168])).mpr
    intro m hm ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (Classical.choose_spec (branch_form_goal 1 3 [52, 140, 2564, 3088])).mp certify2564_3088 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [52, 140, 2564, 3136])).mp certify2564_3136 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [52, 140, 2564, 3200])).mp certify2564_3200 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [52, 140, 2564, 3328])).mp certify2564_3328 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [52, 140, 2564, 4114])).mp certify2564_4114 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [52, 140, 2564, 4162])).mp certify2564_4162 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [52, 140, 2564, 4164])).mp certify2564_4164 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [52, 140, 2564, 4168])).mp certify2564_4168 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [52, 140, 2564, 4176])).mp certify2564_4176 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [52, 140, 2564, 4226])).mp certify2564_4226 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [52, 140, 2564, 4240])).mp certify2564_4240 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [52, 140, 2564, 4256])).mp certify2564_4256 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [52, 140, 2564, 4288])).mp certify2564_4288 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [52, 140, 2564, 4354])).mp certify2564_4354 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [52, 140, 2564, 4356])).mp certify2564_4356 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [52, 140, 2564, 4360])).mp certify2564_4360 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [52, 140, 2564, 4368])).mp certify2564_4368 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [52, 140, 2564, 4384])).mp certify2564_4384 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [52, 140, 2564, 4416])).mp certify2564_4416 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [52, 140, 2564, 4610])).mp certify2564_4610 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [52, 140, 2564, 4616])).mp certify2564_4616 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [52, 140, 2564, 4624])).mp certify2564_4624 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [52, 140, 2564, 4640])).mp certify2564_4640 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [52, 140, 2564, 4672])).mp certify2564_4672 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [52, 140, 2564, 4736])).mp certify2564_4736 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [52, 140, 2564, 4864])).mp certify2564_4864 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [52, 140, 2564, 5122])).mp certify2564_5122 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [52, 140, 2564, 5124])).mp certify2564_5124 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [52, 140, 2564, 5128])).mp certify2564_5128 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [52, 140, 2564, 5136])).mp certify2564_5136 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [52, 140, 2564, 5152])).mp certify2564_5152 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [52, 140, 2564, 5184])).mp certify2564_5184 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [52, 140, 2564, 5248])).mp certify2564_5248 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [52, 140, 2564, 5376])).mp certify2564_5376 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [52, 140, 2564, 6160])).mp certify2564_6160 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [52, 140, 2564, 6208])).mp certify2564_6208 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [52, 140, 2564, 6272])).mp certify2564_6272 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [52, 140, 2564, 6400])).mp certify2564_6400 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [52, 140, 2564, 7168])).mp certify2564_7168 ht

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1.H2 := by
  apply (Classical.choose_spec (cover_form_goal 1 4 [52, 140] [2564])).mpr
  intro m hm ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl
  · exact (Classical.choose_spec (branch_form_goal 1 4 [52, 140, 2564])).mp certify2564 ht
