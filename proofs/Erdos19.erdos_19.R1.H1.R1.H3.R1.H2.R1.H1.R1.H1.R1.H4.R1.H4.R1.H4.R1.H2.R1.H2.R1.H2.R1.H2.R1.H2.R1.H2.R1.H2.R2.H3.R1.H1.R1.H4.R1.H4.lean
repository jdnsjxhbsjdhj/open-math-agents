import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2_H3_R1_H1_R1_H4_R1

/-! Verify a bounded group of outside-star outside-star colorings. -/

open E19OutsideBoundedCoverage E19OutsideBoundedTree
open E19OutsideHybridTree (from_hybrid_multiple_tree)

private def packedPaletteRows : Nat → Nat → List (Nat × Nat)
  | 0, _ => []
  | n+1, bits => (bits &&& 8191, (bits >>> 13) &&& 15) :: packedPaletteRows n (bits >>> 17)

private def treecertify2116_2192 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    branch [
    color 0x43576294a07896894a1a85746948a12071a685232651236035140,
    color 0x415793576a63016a25845a98247950894a39a8473621327024150,
    color 0x7455293800867a36826790a86a1939a4765274a50613421154230,
    color 0x7283459720675a65210176898a45308a76a938458511324403210,
    color 0x5947421a576a9a63785a838467261950a83294512601234031970,
    color 0x96724a57780365369430819894735043682298a4a815217102650,
    color 0x415264a458396a3578729a086a597978497631a43601326024150,
    color 0x8394264a01275583967065829a6a504976a537949a11231704320,
    color 0x5249858a0382596a7041667249aa609484a563983613213104520,
    color 0x41528967a52a236934607784a599784166397a185601235034120,
    color 0x32548845098a273a49a69076139a5971608a67385612145031420,
    color 0x485627699756aa187553480347582a219193a4872601236034150,
    color 0x3254a6035687a74938937808693a9062787594120612145152430,
    color 0x47536146a8540697a82a62a487153879681235979601321023540,
    color 0x9740561452a6893aa38702853974078363a142968a12512604150,
    color 0x5843a769168a52714379562485797820a19a64282601236034150,
    color 0x478613940a75253a7825048825964a09871435679712136601320,
    color 0x52439736104a567859a658985942787a69a318624602134102350,
    color 0x7a431836625905748906748962745807a2837a459a12132051360,
    color 0x43514726a086998a719a78759a26a784326438515602312103490,
    color 0xa875642671590a783980424317805749663485279412132036510,
    color 0x12883396751a69255076894a7824a59767531a946904231104320,
    color 0x57429a40986a17389865a638a2716305985a61323601324245170,
    color 0x4727963782940a63595480a3a128505a847435679a16231017620,
    color 0x453a7694840679a85318945265819628a5179a267601237201340,
    color 0xa3594027273686a875894a063454590a778a53913512613014260,
    color 0x45698814190367a8495a4243657a3957856a72893601326205140,
    color 0x840285a260719456a397832197497863a795a8264913152603510,
    color 0x4537aa14527987636908114895627948a83659a75601235204310,
    color 0x455a37396711698a9782068352481095a2a469857601324245130,
    color 0x455367246a8a8934198406748a99a0612813295a7601235251340,
    color 0x063469321575831a89a709a5428a0795675681942512342406130],
    reject 1,
    shareMany (0x734586912029457a89a654a7489934a66a0528176358a1123031240, (packedPaletteRows 6 0xf800ba006c803444021815012)) [(0x964068512254579a37984a48a90a738405673217985a81123301240, (packedPaletteRows 6 0x1a900d4406a1035041a80450a0)), (0x8a9053612284769439587a47a804796a0657621a9855a1123301240, (packedPaletteRows 5 0x7900388114281e084d012))] [exclude, exclude, color 0x3a90721749216983658a48a546957056771238a98541623301240, color 0x3a6548721324985091a38083a7479635607796a27912514042130, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x5392a842790375034465a1a958a76159684072489a6031213162450, (packedPaletteRows 7 0x46400e811112088844c28261095048)) [(0x329788a4146a60523a897550699a23170165787498a561243301420, (packedPaletteRows 6 0x1f400542088a0242826110d048)), (0x398298a144a65082372a987069a573160615784579a651243301420, (packedPaletteRows 5 0x134089a0214821618090a0))] [exclude, exclude, exclude, exclude, exclude, color 0x82934582930678055491a057a7563196a82a79430341213162450, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x7834531622039a48a2897950a764781557906aa6798061421153240, (packedPaletteRows 7 0x470022808922038881c420e20950a0)) [(0x735644162240a90852a8989576987a14a039757836a061321153240, (packedPaletteRows 7 0x1d021a440d20869022448122215084)), (0x743652109372683aa2368980a75a47198574069a865061421154230, (packedPaletteRows 2 0x1a4207088))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x63a8834980657724a957068a9316406a738572a99721421103240, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x6a9254a31389065771825073685a945607a89278645871124403210, (packedPaletteRows 7 0x26402a8415410aa0114a00e1087082)) [(0x34a847821962560761798073588a35a39607295a346591124043210, (packedPaletteRows 5 0xf900890244809e2055084)), (0xa24496381952650751a260735898a38367053a79846781124043210, (packedPaletteRows 4 0x6c801500a61413084))] [exclude, exclude, exclude, exclude, color 0xa712943a481506782579306186783a8696932a479651524403210, color 0xa26834714a2506771a960783685089537695284a9831124403210, color 0x96375891472507619830658834a0a839652a63478621124403210, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa7914284a65213798256aa6538914646708553897a4960123034210, (packedPaletteRows 6 0x1f800f4207a040c880a204d082)) [(0x325a41869715a3296925a874938746476085841a679590213034120, (packedPaletteRows 6 0x2b4005408a904548106240f0a0)), (0x72a19547a61438258961a8593426974670859538764a50213034120, (packedPaletteRows 3 0x150806404b120))] [exclude, color 0x37926154a295378a8426670815946a86763187959704123031240, shareMany (0x76886b4239759a6a7483456a25750a78b23b15874510231102360, (packedPaletteRows 8 0x9c805d401a840740239804c48262093102)) [(0x385b95a72b73a166a485456684520634aa2398479b10281102350, (packedPaletteRows 5 0xf500b98024882e4097202))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 1, reject 1, reject 1, reject 1, exclude, exclude, reject 1], exclude, exclude, color 0x7862532034a57495a9867464917860675618a235a810123351240, color 0x3a568a72027813981594395435659408796a4357791412606a210, exclude, exclude, exclude, exclude, exclude, color 0x72955a8313269a71955643a826764708586913579840213074120, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x386942576a559043743a66071845289a0389472a374a71215102360, (packedPaletteRows 6 0x238013a008a104c88264205104)) [(0x30425562397679a483475750189684a548a937a6834a71216102350, (packedPaletteRows 4 0xa2005010a4105204)), (0x394052673847a685837494081962a574a6293859a36571215102340, (packedPaletteRows 4 0x9e004d02024801204))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x564381702a6734a9a17984706892a47589562918465860213532170, (packedPaletteRows 4 0x3d0035080e4107202)) [] [color 0x67893a2851462932a549a96303176a84a59346578910278071420, color 0x3785a46227a1804641a88a3763465963725983744710125053210, color 0x4533854275726892a194670a1976394a598a61456710213035420, color 0x2a83a56291517085460469a639724258a978a5328914763032510, color 0xa783453a492055a1984067881267467852984a759710132526310, exclude, exclude, color 0xa5979375a44260868a27067862a53498731846957610213315420, color 0x52a30719349768a45635a4049765265a8a8231468417912023190, color 0x38a8294172679916856075815463a95a772938545604123304210, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x4213a5931a4095769726870648572a640879869a315a71231804320, (packedPaletteRows 5 0xb9002a201c8816240b104)) [(0x624013918539645a43578806477968a97245782a915571231a02360, (packedPaletteRows 3 0x490024087102)), (0x43758819386027a59a27376048592660459724a6715a91231104380, (packedPaletteRows 4 0x5d001d00964411120))] [exclude, exclude, color 0x6315498306840579a8657966a29291a85457132aa501234241360, exclude, color 0x9653a175478054a2398064729a40946a773896155721231106320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x49a25a91449738205a6876095238760675893817654681213034120, (packedPaletteRows 6 0x268055140a88854422a2095102)) [(0x73a23961446a250769a0875959a2866587944718536851213034120, (packedPaletteRows 3 0x4e400e8113102))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x42a95314a62360a7385057685189477945066812954861321074230, (packedPaletteRows 5 0x13a002a104c88264207108)) [(0x35629159041872925a640875a763597a469881a47366a0213384120, (packedPaletteRows 4 0x5a022d008a4103120)), (0x429a31739157627a256684053574a8568a498416937950213084120, (packedPaletteRows 5 0x15a002a0454842a4043120))] [color 0x4759a8652342a6973a28605a182493a1965345675910174071320, exclude, exclude, color 0x31608a824176982957a7059a63860578475419389742513304120, exclude, exclude, color 0x53a914839a127a685375608245a79760882795a49646132024310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0x794689a50734217a21a4835280567293a8934134567831156069420 (packedPaletteRows 2 0x1b4013410),
    share 0x4233a692a8587459956a46487051946aa1781678235750123031240 (packedPaletteRows 2 0xa8407208),
    share 0x92a4583606239708a895467a95435651849775123488311230712a0 (packedPaletteRows 3 0x26800a8409210),
    share 0x8a7254531366278091a789453482794896a5561a4387a0213094120 (packedPaletteRows 3 0x55102a8105220),
    share 0x796a3a59031527484563846041287687609a2a87491641512023950 (packedPaletteRows 4 0x9e0054a02a4815210),
    share 0x72a1496a402167a7986650788451395984a63872954960123354210 (packedPaletteRows 2 0xa8403220),
    share 0x97a8542605a6129329784389a0a637848350914365743127601a520 (packedPaletteRows 2 0x17200f480),
    share 0x689824a174531609a2978057681738a5650953296749a4123034210 (packedPaletteRows 1 0x11402),
    share 0x357a49258129047a289a77a31843560386476978354a41625603210 (packedPaletteRows 1 0xbc00),
    share 0x857a3912904496051875a647749a382a58766287135a50213362140 (packedPaletteRows 2 0xf200b408),
    share 0x307462132395809a4568a67445a816a97483968a421781512203950 (packedPaletteRows 3 0x3640028201404),
    share 0x329874a26493059165a0576858417647a809a6392748a1123034210 (packedPaletteRows 2 0x1f2005420),
    shareMany (0xa327958257683081a6947905243a690a64876941a28581312074130, (packedPaletteRows 2 0x272007420)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0x61a5494270613a97a5850678784135a40859358a974872123304210 (packedPaletteRows 1 0x3420),
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    share 0x2475726514a60938a94034878694a5918602a935716561235032140 (packedPaletteRows 0 0x0),
    share 0x35542a0472961878261875909a87646190a5a648973461234035120 (packedPaletteRows 0 0x0),
    reject 1]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2116_2192 : Classical.choose (branch_form_goal 1 4 [52, 2116, 2192]) :=
  from_hybrid_multiple_tree 1 4 [52, 2116, 2192] treecertify2116_2192 (by decide +kernel)

private def treecertify2116_2688 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    reject 1,
    branch [
    color 0x439076582147a849175486a09384a76a016528932651232035140,
    color 0xa2398738a46048a395760a961974205716862a575614132021340,
    color 0x532689295067892a4756308a67913870a45a47890614321154230,
    color 0xa083252a60998a6447905a8649863970521786537914321513240,
    color 0x46a297485613945857346156894528a079317a288601231037240,
    color 0x3948770483578394a530269256a3160a489a95685816271102730,
    color 0x47a549247989368785a36406857a128a935921671601231035240,
    color 0x3a596407138839276487039534629486746879257611251054230,
    color 0x4398591240676a4854897a532495a7618671a5832601232035140,
    color 0x80546573a9624a35481709678352903846835429a417216108270,
    color 0x469a658525a38735740968415a772846923a94181601231034250,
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
    color 0x5182a53096a2933985a0694167809854a26785147a43621014230,
    reject 2,
    reject 2,
    reject 2,
    reject 2,
    reject 2,
    reject 2,
    reject 2,
    color 0x46a70698a537a4697598051982632805789327141523141042360],
    shareMany (0x58306458761963a975a2264a790a39850715a142375374123204160, (packedPaletteRows 7 0x47002288114208a084500a6440d120)) [(0x364a85360895716798a326794a0a2753130712594a3574125024160, (packedPaletteRows 6 0x23200d42088a044442220530c0)), (0x5248736a0568719a968796a25307946a15081349a58473124023160, (packedPaletteRows 5 0x138102a1015009e220f102))] [color 0x56480314931795a752966a58702765386a0937863724123028150, color 0x6033241986956a97a53a540328a7853587986a495714126204130, color 0x5a4843567675a912a9563918128a48703293746a9706124028510, color 0x32568465879023947160673a943874a093aa49854715218105260, color 0x5246736594870a93a4661285a897659a8874159aa701127021460, color 0x68390497447869a2525163806387554a072516395731127021480, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x584313747a69084936a2609537a6529301a65757961472124205130, (packedPaletteRows 8 0x8e0045202284114088a020c481e1415048)) [(0x4a30256932756346928a60349887a159917a848576a571125401230, (packedPaletteRows 7 0x570002481120809023c300e1407088)), (0x98273a986446208a354947a509214657056178a9735571132021340, (packedPaletteRows 5 0x11c008a101cc01e440d0a0))] [exclude, color 0x32787412549a0698467946a856375486591a98235601123031240, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x985231097235a6a786947a683064371956a40897285061421154230, (packedPaletteRows 7 0x47000f201381029101c482a140f084)) [(0x34992103726a80a52986a80439835614578a69a6795061421153240, (packedPaletteRows 4 0x4a103c281e120f088)), (0xa9168532720763279a8476309a3814595409a7a8765061421514230, (packedPaletteRows 7 0x4f0023200d22069043481222211104))] [exclude, exclude, exclude, exclude, exclude, color 0x3067a726a134548932543697058978206439583a9512191406270, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x48521369673a08a17590625a49437a7984069a68317375123026150, (packedPaletteRows 6 0x2380114208a0814880a4043104)) [(0x674427a5325607862150317698983a93a807a8396455a1124043210, (packedPaletteRows 5 0xf4207a014c810a20510a0)), (0x9562638742065771a290539168a348870936398a547a81124403210, (packedPaletteRows 5 0xb4205a0214809a240d102))] [color 0x74932139278a3a62756307589a5878504698a6545a91421104230, color 0x594a637863517712492654089a95386a712395873704123026140, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 3, exclude, color 0x79a83a760133865263087594761059468125a9748525421104230, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x42331567848496596a767a896583a19a503771945a3a70121023460, (packedPaletteRows 6 0xa84054082a014428221091082)) [(0x524413687519a66a27963a94a965383870a49754832870125024160, (packedPaletteRows 6 0xa810720418900c4106204f088)), (0x3546951876a938293746742aa8562780a439437a918170121205360, (packedPaletteRows 6 0x27200b4805a022d009a440f084))] [exclude, exclude, exclude, exclude, exclude, exclude, color 0x67523268695a45a8934835a3457a4780631a42874810121076250, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x365054764239a8a958786071959843577239a6a8243471214106250, (packedPaletteRows 4 0x8c0804902a4401204)) [(0x36582496402a35a895376051985a3764930a7874893471214106250, (packedPaletteRows 4 0x6a023c840a2405104)), (0x30462568a7854353a978657390a74159920a639372a471214106250, (packedPaletteRows 4 0x8c083482264085120))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x43571365a61978a8649869204a243965748a928a543570125023160, (packedPaletteRows 7 0x46041e440f21079043c80862403102)) [(0x3857a416416a579728a5623089694738389a2a53947470124023160, (packedPaletteRows 5 0x11c00ac804500a64415110)), (0x48326573915a48a149736270a9768a5346899a51678570125026130, (packedPaletteRows 6 0x2380098108a1014880a4105202))] [exclude, color 0xa765452234a088a634491783634659867283957a6310125071240, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x37456523903a48489a7a60713956828a07692649a58971212106430, (packedPaletteRows 6 0x2b020f4407a012c8816420b204)) [(0x3a484526903a74789a39604185758965037a2639a87571212106340, (packedPaletteRows 6 0x2b8013810aa083c88224089120)), (0x30556427a8693798a16764895036a42708454935821a71213105260, (packedPaletteRows 1 0x9202))] [color 0xa93896714702a5a186078643545366095875a7897812412209140, color 0xa07843a6716836879546a9270436590473547a989312123204160, color 0x5a364855728909413661a93976426974517428658703218015230, exclude, exclude, exclude, exclude, exclude, exclude, color 0x32654a9537898714a745369742540387689a63217a01212106850, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x4a57532486380a3759664175193672869a342168493970212014850, (packedPaletteRows 8 0xae0055082a811540279203c811e404b108)) [(0x3641452699830a8a5976147525a847739a865783629a70212016340, (packedPaletteRows 6 0x6440320879020c80922809120))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x453a8567471940a89962508a2961780743a5182a937376121025460, (packedPaletteRows 5 0x119009c082d00aa4111104)) [(0x5148a3643059787a5962780a38129629504a7a39541476213012560, (packedPaletteRows 4 0xac804e04224091202)), (0x3758042344a6878a61694a309617a3239508a179652675217012540, (packedPaletteRows 2 0x224211202))] [color 0x40573927546a3a9469857403685a78106542468a9612123301270, exclude, color 0x40256a03672899677384960584a84a30936948519a12715154270, color 0x4635594a917362866827515978a74380627614898703121024350, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x523614688975a597676420a89a537647a958814a935370123024160, (packedPaletteRows 5 0x54202a041500862403104)) [(0xa1734532589a2957663a89759618a78460955276814760421014230, (packedPaletteRows 4 0x1e001c880e4109108)), (0xa0631942279863579839657a7a8316480a652576814955421104230, (packedPaletteRows 3 0xe40230201410))] [color 0x671992685785a43928610393487a289351635764a710247041520, exclude, exclude, color 0x49355678a813168962435259463643908172a4988707127024150, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x479365802917288693a28459605a2496a8405736457651131074320, (packedPaletteRows 4 0x7e0016041e8415204)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0x42335a6581954aa18768659307742936679897a1482670124023150 (packedPaletteRows 3 0x46040a8407202),
    shareMany (0x85a2796689750a429873967a0834560134977485231a51125031260, (packedPaletteRows 1 0x7810)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0x37425869613540a9873653798293575a71866149a82470124026130 (packedPaletteRows 2 0x1e8045220),
    shareMany (0x3246653839150a725a5698075a497308a496798a642471123026150, (packedPaletteRows 3 0x56040a810f202)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0x31425a3483a66547a862940776589497865aa971385570123029140 (packedPaletteRows 6 0x2302034201a0214880a4105202),
    reject 3,
    reject 3,
    reject 3,
    reject 3,
    reject 3,
    reject 3,
    share 0x4235450719a69a467a65783019278587a9466831a42370121628450 (packedPaletteRows 2 0x2b0205420),
    reject 3,
    reject 3,
    reject 3,
    reject 3,
    reject 3,
    reject 3,
    reject 3,
    share 0x344637a59018a5692157a2062197638674956358479970123254810 (packedPaletteRows 0 0x0),
    share 0x146a5287985706983723960a36a4520741a94a59817562135034120 (packedPaletteRows 0 0x0),
    share 0x548856942760a1674053497896348a7a901537a2516261232035140 (packedPaletteRows 0 0x0),
    reject 3]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2116_2688 : Classical.choose (branch_form_goal 1 4 [52, 2116, 2688]) :=
  from_hybrid_multiple_tree 1 4 [52, 2116, 2688] treecertify2116_2688 (by decide +kernel)

private def treecertify2116_4108 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x572a689323840493576591a70849a84a166705a5728031213162540, (packedPaletteRows 6 0x2b40139009a203d08264411120)) [(0xa9539782454a063758471a96480291a36405678293a031213612540, (packedPaletteRows 3 0x3e4022180b0a0)), (0x839a775429405673985198a68402aa1364506728a35031213612540, (packedPaletteRows 4 0xad00262012a00f120))] [exclude, exclude, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x47928612385340697945a603894a567518a0795a826561321103240, (packedPaletteRows 7 0x3f001e840f41029105448221415090)) [(0xa988129a74632745052a890743658194865607653a9651321013240, (packedPaletteRows 4 0x4c403e041e60090a0)), (0x4652a8123783580649764203497a594a170896a7598571321103240, (packedPaletteRows 5 0xdc00ad003504222415090))] [exclude, exclude, exclude, exclude, reject 3, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x904a18a1636249537687297a958584a6607557291a6754123301240, (packedPaletteRows 8 0x8c801e200a901522029011448222047082)) [(0xa378992470412635a7a1686258994a57560758a1697654213032140, (packedPaletteRows 7 0x1f002340034803a010c88262403102))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x403587213a2969a843819696a253076483506767a58871214402130, (packedPaletteRows 8 0x5d004e042a821524059103c501e240f110)) [(0x63793489146205a735183a7520a98a7659065785246a91214402130, (packedPaletteRows 3 0x46400e8211220))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3740967945219a783a851686a2058a9406575123867864213302140, (packedPaletteRows 3 0x3d08068043120)) [(0x60872341832184a95a9578756a0a469760571792a389a4213302140, (packedPaletteRows 1 0xb220)), (0x317069a84821649737a81595a2067398056789256a7a54213302140, (packedPaletteRows 3 0xd00a6240b102))] [exclude, exclude, color 0x698574199380458617a576384a82650671a356797a24312203140, reject 3, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x48206951236457a3948767a9480578a40567391a562791213302140, (packedPaletteRows 6 0x238011440aa084500aa4815102)) [(0x5947a67123244098a86906a5497783566057851a632a91213302140, (packedPaletteRows 2 0x26804f202))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x4732891a362a0488452905876499645a6057a5978636a1321103240, (packedPaletteRows 7 0x3f0027200b8107a102d00964405202)) [(0x978432a3952856459a768705649471a860576a28973a61321103240, (packedPaletteRows 4 0x4d000504124405120))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 3,
    reject 3,
    reject 3,
    reject 3,
    share 0x5a249a7235049684981a8960475863470756715823a671213302140 (packedPaletteRows 2 0x230215440),
    reject 0,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 0,
    share 0x87a439529a1304615698a727068a168965704398275761234042310 (packedPaletteRows 0 0x0),
    share 0x0879473293840155a8679a245677a8465698365a298651231102340 (packedPaletteRows 0 0x0),
    reject 0,
    reject 3,
    reject 1]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2116_4108 : Classical.choose (branch_form_goal 1 4 [52, 2116, 4108]) :=
  from_hybrid_multiple_tree 1 4 [52, 2116, 4108] treecertify2116_4108 (by decide +kernel)

private def treecertify2116_4114 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0xa49755231346806479548a6a079819a508a91673625672132201340, (packedPaletteRows 7 0x450122500f220790244481620870a0)) [(0x435829a81a193746056a746a7458495661507826385782132021340, (packedPaletteRows 6 0x27200742089104c48022095084))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3821879124954a30696a487496a8634825765a57a19560213032140, (packedPaletteRows 5 0x1544019103c501e240f108)) [(0x2693184a9534472069857aa4867571a59857162638a560132021340, (packedPaletteRows 5 0x11900aa8035080e4415208))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x49562a1378230786438456760459498570a296a5971561231102340, (packedPaletteRows 6 0x2780159008a1044902a2815120)) [(0x462358174832a0795746a97a95488a249506a798371561231102340, (packedPaletteRows 5 0x144039100481222411104))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x25795a413a38806298a78a065334796506457891827691412204130, (packedPaletteRows 6 0x1f800f208990254502a2115104)) [(0x214a69731a8970325a5857063835742906457898a16596412204130, (packedPaletteRows 4 0xa92054822a4093104))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x37912a6195342305a87976a80524536905647887516988412024130, (packedPaletteRows 6 0x1b200f408191034812a2115104)) [(0x4859aa138643079394688a075461549a061578762a8592132201340, (packedPaletteRows 3 0x4c812a2415104))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 3,
    reject 3,
    reject 3,
    reject 3,
    share 0x893a59146428760475a8768094a29735056378a2859651312023140 (packedPaletteRows 2 0x1e8413404),
    reject 0,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 0,
    share 0x64530a197678064438727a180335728a8043a19a435981225251670 (packedPaletteRows 0 0x0),
    reject 0,
    reject 3,
    reject 1]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2116_4114 : Classical.choose (branch_form_goal 1 4 [52, 2116, 4114]) :=
  from_hybrid_multiple_tree 1 4 [52, 2116, 4114] treecertify2116_4114 (by decide +kernel)

private def treecertify2116_4162 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x341586927483564a79a82a6740599a136739a562573870121013240, (packedPaletteRows 7 0x2e802b02055004a10250216440d120)) [(0x794238a74120856945796680937453814a6a07a6285063121153240, (packedPaletteRows 5 0x13c00ac804d020a4411120))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3640659832a559684917675184307a24804a733714a981212203650, (packedPaletteRows 4 0x7c083501162415104)) [(0x30458612975294384315a791a460a38786073986a93921252706510, (packedPaletteRows 2 0x1b2015210)), (0x305645817745a143468297239a808a95870324936a4911261207650, (packedPaletteRows 2 0x16240b110))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x64a932138952605772a9670468597a130754a686745853121104230, (packedPaletteRows 5 0x9c004a045488264095108)) [(0x60438128431960577a19595768836a2497a365957a3574212203140, (packedPaletteRows 4 0xaa1005012a4095108))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x9514a2348439739aa253867a05a9178678605425674876121014230, (packedPaletteRows 4 0x5e004e04168101104)) [(0x509387132487a945465435a698874a169608a325937672121103240, (packedPaletteRows 4 0xa0854842a210f104)), (0x47a93328186a5049465a908746634a2709763815973871212203140, (packedPaletteRows 2 0x170213208))] [exclude, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 3,
    reject 3,
    reject 3,
    reject 3,
    share 0x3178a6412307568539105693787a5283680754968a45a4212204130 (packedPaletteRows 0 0x0),
    reject 0,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 0,
    share 0x698238417a831960936757509442a9650a451857a48571232028360 (packedPaletteRows 0 0x0),
    share 0x7a32582a38804694637065419a417625601758659a7a51232901340 (packedPaletteRows 0 0x0),
    reject 0,
    reject 3,
    reject 1]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2116_4162 : Classical.choose (branch_form_goal 1 4 [52, 2116, 4162]) :=
  from_hybrid_multiple_tree 1 4 [52, 2116, 4162] treecertify2116_4162 (by decide +kernel)

private def treecertify2116_4168 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x3546208a1a346a97418797983450976887530a2958a971212025160, (packedPaletteRows 5 0xbc006d0055401a440d210)) [(0x351046529206a175438a97692830831a8450766a3849a1291746520, (packedPaletteRows 3 0x3e04168415120)), (0x306655921a4297a64197374a0683734585437a3a845921212805160, (packedPaletteRows 4 0x7c08550402808d220))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x753214819a256057678a90596318a7640a789832647863124403210, (packedPaletteRows 5 0x99005a102d008a4415120)) [(0x7216394a18620567a875906593187a8490765382a47893124403210, (packedPaletteRows 5 0x99002a1034881a4053102))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x719a43a6832156075a92867298457a6375989831645850214043120, (packedPaletteRows 4 0x4d000d082a4095202)) [(0x89453178221a56076a798a29383465378569761a345a50214043120, (packedPaletteRows 4 0x4e004d00964403120))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x371574a62451065798795301688a390a98366239a47a62124403210, (packedPaletteRows 5 0x138107a022c81164051104)) [(0x356714892419065775a9530168a37508a6396283a478a2124403210, (packedPaletteRows 5 0xfa009c082d0116804f204)), (0x95268431a4820567a753a902687389039756a619345861214403120, (packedPaletteRows 3 0x2f001f020f104))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 3,
    reject 3,
    reject 3,
    reject 3,
    share 0x43258947a87a30a1653635807963a40a46577921684561212024130 (packedPaletteRows 2 0x232013402),
    reject 0,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 0,
    share 0x065741927a3428763a9828a3505369670584846a159952131104720 (packedPaletteRows 0 0x0),
    share 0x38954692530657827a6096a12818745708a67a13945a71234401320 (packedPaletteRows 0 0x0),
    reject 0,
    reject 3,
    reject 1]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2116_4168 : Classical.choose (branch_form_goal 1 4 [52, 2116, 4168]) :=
  from_hybrid_multiple_tree 1 4 [52, 2116, 4168] treecertify2116_4168 (by decide +kernel)

private def treecertify2116_4176 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x5837a42189629165956a3425382749a36a904543576a61087074120, (packedPaletteRows 4 0x3e003e80228411408)) [(0x265874812a74a192a397542538596a3778a09443567391036064120, (packedPaletteRows 4 0x6e004d02224411208))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3249a893471576587831a697a35a264358094617925a56012024130, (packedPaletteRows 7 0x170023201322019010c48222111102)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x49768a9213428a70257896193734563650877a34598851524063210, (packedPaletteRows 6 0x2b201340469103480aa2401104)) [(0x5736a871242794a3265396a1984357a890569584a63491024061270, (packedPaletteRows 4 0x3e0046401e8407120))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x856a21a939417658a96438767248534850766174a29973012024130, (packedPaletteRows 6 0x178005a002a042d00aa4115204)) [(0x23aa3542154265788698596a894a724780656178934961013034120, (packedPaletteRows 5 0x74087a0254811e404b102))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 3,
    reject 3,
    reject 3,
    reject 3,
    share 0x635924632497a391a853a4785769a87085644851729871012204130 (packedPaletteRows 2 0xe8407408),
    reject 0,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 0,
    share 0x6593743145879a328a76725329a8648160975a46819471024025130 (packedPaletteRows 0 0x0),
    reject 0,
    reject 3,
    reject 1]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2116_4176 : Classical.choose (branch_form_goal 1 4 [52, 2116, 4176]) :=
  from_hybrid_multiple_tree 1 4 [52, 2116, 4176] treecertify2116_4176 (by decide +kernel)

private def treecertify2116_4226 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x27197a8162854a233a6944852390a9345665a834576630197078120, (packedPaletteRows 2 0x13020f408)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x5633748124990a67a149579a056478350953a6567238a2112203140, (packedPaletteRows 3 0x37001a8409220)) [(0xa94456712877508651894086a4393694803a57a9527672112203140, (packedPaletteRows 3 0x4f00268087204))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0x4a223941a9070568918a47345985673436a87989326580112723140 (packedPaletteRows 4 0xaa2055021a8085208),
    share 0x4560381572973a6494661473803a645880193772a59952125801260 (packedPaletteRows 3 0x56042a8115240),
    share 0x652394127a668448a39287190389572a94783134675730156051420 (packedPaletteRows 4 0xac082d082a4407208),
    share 0xa274456a839893206a8920215846382157506446357537113074a20 (packedPaletteRows 2 0x270213440),
    share 0xa27653918340a24541a677458069489668570a69a73853112023140 (packedPaletteRows 3 0x17002b0213500),
    share 0x6754582738a30294839a6a64282a5196a9367446357490115107320 (packedPaletteRows 3 0x3f001e8113404),
    share 0x40a352187696970a348752064837695285a70485a43962119435120 (packedPaletteRows 1 0x15c00),
    share 0x98584a0529326a7392467a298427415856780946375a40131175320 (packedPaletteRows 2 0x1b0207420),
    share 0x35865aa730682494a717405689a3496769035817853871212203140 (packedPaletteRows 3 0x260412840b408),
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    share 0x56640915a8274823491a7a735032974683a405738a4932116065120 (packedPaletteRows 0 0x0),
    share 0x560aa1785637824193675946a037649a80374548593982112205160 (packedPaletteRows 0 0x0),
    share 0x035417786620a94938a79650483a86578593047a943982112425160 (packedPaletteRows 0 0x0),
    reject 1]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2116_4226 : Classical.choose (branch_form_goal 1 4 [52, 2116, 4226]) :=
  from_hybrid_multiple_tree 1 4 [52, 2116, 4226] treecertify2116_4226 (by decide +kernel)

private def treecertify2116_4228 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    reject 0,
    share 0x469a5327712871947438a56a9480346586a72586937911021056240 (packedPaletteRows 4 0xad0054900e4415202),
    share 0x20a34731947750681968a6853986a92479a39185627654512203140 (packedPaletteRows 4 0xae001e802a4107202),
    share 0x6284a5397135764945639670a879265a58a38a17425a41012023160 (packedPaletteRows 5 0x5c003c084d02124209208),
    share 0x628a474191032a356877305689893a5669571a896549a0412724130 (packedPaletteRows 6 0xb800b4202a041500aa440b210),
    reject 3,
    share 0x52847a5279a845034a392937684134566937317689aa91025017240 (packedPaletteRows 1 0x5402),
    share 0x9147437a201856077a496a35495632a48567a981527650312283140 (packedPaletteRows 1 0x3420),
    share 0x4a657a367190872a4566904185573824904625a9463981312203a70 (packedPaletteRows 1 0x11440),
    share 0x784a32645017a39185663570892398a6a597a961254580412274130 (packedPaletteRows 3 0x3604068411402),
    share 0x4083932a1a467989a149754680629478608a7185623562312703140 (packedPaletteRows 1 0x3402),
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    branch [
    ],
    share 0x836443671519a07586a05629872a57369a08a278934371423024160 (packedPaletteRows 0 0x0),
    share 0x2334765a951486685a18657039a92547689394317a2471024023150 (packedPaletteRows 0 0x0),
    reject 1]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2116_4228 : Classical.choose (branch_form_goal 1 4 [52, 2116, 4228]) :=
  from_hybrid_multiple_tree 1 4 [52, 2116, 4228] treecertify2116_4228 (by decide +kernel)

private def treecertify2116_4232 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    reject 0,
    reject 0,
    share 0x71a3423a34965087591768075986540689a7a751826864212203140 (packedPaletteRows 3 0x4d080e4087202),
    share 0x359046a9825701431796a43179765886a3494327658952125806210 (packedPaletteRows 3 0x5604024201204),
    shareMany (0x6a579821a429a3273a993180753456065387386957a544124068210, (packedPaletteRows 5 0xfa006c085501228051210)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 3,
    reject 3,
    share 0x8493a23146a607581a48967459897475863a3159728570212203140 (packedPaletteRows 2 0x278015900),
    share 0x30a156295877140338a694310a76a889036446a7258982125546210 (packedPaletteRows 1 0x15c00),
    share 0x8697732627389a2495894a81653546402a5735a89275a0113107260 (packedPaletteRows 3 0x37001a8415410),
    share 0x6578432a408326a1967730658947954907582658174851312204130 (packedPaletteRows 2 0x168413404),
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    share 0x768a43a2945930125238707568869709463a3597864a82151104320 (packedPaletteRows 0 0x0),
    share 0x5906437296a87448793730a8597253834a693651a249a2112105670 (packedPaletteRows 0 0x0),
    share 0x5706a2538615494269a7984503438a86734939a7682981221017650 (packedPaletteRows 0 0x0),
    reject 1]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2116_4232 : Classical.choose (branch_form_goal 1 4 [52, 2116, 4232]) :=
  from_hybrid_multiple_tree 1 4 [52, 2116, 4232] treecertify2116_4232 (by decide +kernel)

private def treecertify2116_4240 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    reject 0,
    reject 0,
    reject 0,
    share 0xa72243a0531805675686437969a5434698a7917462a571012824130 (packedPaletteRows 1 0x5208),
    share 0x49226341a64a898539198057a3987560a7547156824580312724130 (packedPaletteRows 3 0x4d01068045208),
    reject 3,
    reject 3,
    reject 3,
    share 0x63842519742857062682a589493752576498968a137791013034120 (packedPaletteRows 1 0x7c00),
    share 0x61944a8183520687639367589a27455489a62596174a53012024130 (packedPaletteRows 1 0x3420),
    share 0x4972a4983608758156a8a43972956435097a5378126a51012623140 (packedPaletteRows 3 0x4d080a8113402),
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    share 0x24433651a38709698476725496584a859a675a17368a71023025140 (packedPaletteRows 0 0x0),
    share 0x84431656867a93395a76a985a275147530485347a12971021028360 (packedPaletteRows 0 0x0),
    reject 1]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2116_4240 : Classical.choose (branch_form_goal 1 4 [52, 2116, 4240]) :=
  from_hybrid_multiple_tree 1 4 [52, 2116, 4240] treecertify2116_4240 (by decide +kernel)

private def treecertify2116_4256 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    shareMany (0x547786314092578356350789a924389a486721a9564890112624130, (packedPaletteRows 2 0xf020f202)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 3,
    reject 3,
    reject 3,
    reject 3,
    share 0x473a89137849a246596084376a52943596a7261758aa50112203140 (packedPaletteRows 2 0x23200b404),
    share 0x52427a97339805596963580a68a3470679a57165824a84112024130 (packedPaletteRows 1 0x5408),
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    share 0x0a6835143299802597a45087a5297646a7085718436872113364120 (packedPaletteRows 0 0x0),
    share 0xa49374596051832a37682a0436751a6359a82186795571421026940 (packedPaletteRows 0 0x0),
    share 0xa3845361554670926752408996817a087a9427a9416471321028350 (packedPaletteRows 0 0x0),
    reject 1]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2116_4256 : Classical.choose (branch_form_goal 1 4 [52, 2116, 4256]) :=
  from_hybrid_multiple_tree 1 4 [52, 2116, 4256] treecertify2116_4256 (by decide +kernel)

private def treecertify2116_4288 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 3,
    reject 3,
    reject 3,
    reject 3,
    reject 3,
    share 0x842a51734a27986a17305869a684956590872916a84563012724130 (packedPaletteRows 2 0x138009404),
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    share 0x79064a128290a826157457a9a583615876496a49578851323304210 (packedPaletteRows 0 0x0),
    share 0x43848769a1355a9419526047762954651a7827563a8371023028140 (packedPaletteRows 0 0x0),
    share 0x83642865214734a594567039793a48a793862a69738971021016240 (packedPaletteRows 0 0x0),
    reject 1]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2116_4288 : Classical.choose (branch_form_goal 1 4 [52, 2116, 4288]) :=
  from_hybrid_multiple_tree 1 4 [52, 2116, 4288] treecertify2116_4288 (by decide +kernel)

private def treecertify2116_4736 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    share 0x284679152830791a80356879a325676a504887a1564954312024130 (packedPaletteRows 0 0x0),
    share 0x85a349263027686781a04795743a299a0846a195736532113604120 (packedPaletteRows 0 0x0),
    share 0x93607418a56348a393571920253a67549871764289a671026251830 (packedPaletteRows 0 0x0),
    reject 3]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2116_4736 : Classical.choose (branch_form_goal 1 4 [52, 2116, 4736]) :=
  from_hybrid_multiple_tree 1 4 [52, 2116, 4736] treecertify2116_4736 (by decide +kernel)

private def treecertify2116_6160 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    ]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2116_6160 : Classical.choose (branch_form_goal 1 4 [52, 2116, 6160]) :=
  from_hybrid_multiple_tree 1 4 [52, 2116, 6160] treecertify2116_6160 (by decide +kernel)

private def treecertify2116_6272 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    ]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2116_6272 : Classical.choose (branch_form_goal 1 4 [52, 2116, 6272]) :=
  from_hybrid_multiple_tree 1 4 [52, 2116, 6272] treecertify2116_6272 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2116 : Classical.choose (branch_form_goal 1 5 [52, 2116]) := by
  apply from_cover_form_goal 1 4 [52, 2116] [2192, 2688, 4108, 4114, 4162, 4168, 4176, 4226, 4228, 4232, 4240, 4256, 4288, 4736, 6160, 6272] [0, 1, 4, 0, 1, 2, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 4, 4, 4, 4, 4, 4, 0, 1, 2, 2, 2, 2, 2, 2, 2, 1, 0, 0, 1, 4, 2]
  · decide +kernel
  · apply (Classical.choose_spec (cover_form_goal 1 4 [52, 2116] [2192, 2688, 4108, 4114, 4162, 4168, 4176, 4226, 4228, 4232, 4240, 4256, 4288, 4736, 6160, 6272])).mpr
    intro m hm ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (Classical.choose_spec (branch_form_goal 1 4 [52, 2116, 2192])).mp certify2116_2192 ht
    · exact (Classical.choose_spec (branch_form_goal 1 4 [52, 2116, 2688])).mp certify2116_2688 ht
    · exact (Classical.choose_spec (branch_form_goal 1 4 [52, 2116, 4108])).mp certify2116_4108 ht
    · exact (Classical.choose_spec (branch_form_goal 1 4 [52, 2116, 4114])).mp certify2116_4114 ht
    · exact (Classical.choose_spec (branch_form_goal 1 4 [52, 2116, 4162])).mp certify2116_4162 ht
    · exact (Classical.choose_spec (branch_form_goal 1 4 [52, 2116, 4168])).mp certify2116_4168 ht
    · exact (Classical.choose_spec (branch_form_goal 1 4 [52, 2116, 4176])).mp certify2116_4176 ht
    · exact (Classical.choose_spec (branch_form_goal 1 4 [52, 2116, 4226])).mp certify2116_4226 ht
    · exact (Classical.choose_spec (branch_form_goal 1 4 [52, 2116, 4228])).mp certify2116_4228 ht
    · exact (Classical.choose_spec (branch_form_goal 1 4 [52, 2116, 4232])).mp certify2116_4232 ht
    · exact (Classical.choose_spec (branch_form_goal 1 4 [52, 2116, 4240])).mp certify2116_4240 ht
    · exact (Classical.choose_spec (branch_form_goal 1 4 [52, 2116, 4256])).mp certify2116_4256 ht
    · exact (Classical.choose_spec (branch_form_goal 1 4 [52, 2116, 4288])).mp certify2116_4288 ht
    · exact (Classical.choose_spec (branch_form_goal 1 4 [52, 2116, 4736])).mp certify2116_4736 ht
    · exact (Classical.choose_spec (branch_form_goal 1 4 [52, 2116, 6160])).mp certify2116_6160 ht
    · exact (Classical.choose_spec (branch_form_goal 1 4 [52, 2116, 6272])).mp certify2116_6272 ht

private def tree4108 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    branch [
    share 0x574690821254439567a8961370a87a617625803a4989a1234032510 (packedPaletteRows 1 0x11900),
    share 0xa43965823592157a8746a2650788193641a789a8463390123012450 (packedPaletteRows 4 0x6d003d0826440b120),
    reject 0,
    reject 0,
    reject 3,
    reject 3,
    share 0x902127533a648592739a567089a1867384716092487854152601430 (packedPaletteRows 1 0x7420),
    reject 0,
    reject 1,
    reject 1,
    reject 1,
    reject 0,
    share 0x865964a2782094854573620a596167a3a480377194a071321312450 (packedPaletteRows 0 0x0),
    share 0x546287246078190a4385760792595183a7369481a42091321a36450 (packedPaletteRows 0 0x0),
    reject 0,
    reject 3,
    reject 1],
    branch [
    share 0x57631a7328a434a054598629658179364856792849a690121012430 (packedPaletteRows 4 0xac803d080e4411120),
    share 0x469580a3151a2435879876524098769a3a674024978813121026350 (packedPaletteRows 3 0x4f002b200f810),
    reject 0,
    reject 0,
    reject 3,
    reject 3,
    share 0x3a258132a876943748696957a20739154065789a768964121102430 (packedPaletteRows 4 0x8c801e042a840b410),
    reject 0,
    reject 1,
    reject 1,
    reject 1,
    reject 0,
    share 0x067358346251940184197aa89367a295a8564796a75851232203410 (packedPaletteRows 0 0x0),
    share 0x0663529458831a7479367985630478265a01491a794871232205160 (packedPaletteRows 0 0x0),
    reject 0,
    reject 3,
    reject 1],
    branch [
    shareMany (0x463a2712984390457978a55968287361750496a5687561321102430, (packedPaletteRows 3 0x56801a8411220)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0xa8243619a7519a72448561279658a34760857394685952013031420 (packedPaletteRows 3 0x47000f4007402),
    reject 0,
    reject 0,
    reject 3,
    reject 3,
    share 0x98363192755a041a7968a2389657a3407568148a297784621102430 (packedPaletteRows 0 0x0),
    reject 0,
    reject 1,
    reject 1,
    reject 1,
    reject 0,
    share 0x526779684a319a54321769138a54388730943845672851025026710 (packedPaletteRows 0 0x0),
    reject 0,
    reject 3,
    reject 1],
    branch [
    share 0x7820393287441658a34759509239a137458760a6498566121102430 (packedPaletteRows 1 0x11420),
    share 0x4620a5917325318a676579432a0a478960789489475813121502630 (packedPaletteRows 2 0x2b4013810),
    share 0x56a37932289190375a8408245764615a3057687865aa64121102340 (packedPaletteRows 3 0x46041a8407220),
    shareMany (0x4325937289a610354a678398a275617a7a945848695560121102430, (packedPaletteRows 1 0xf500)) [] [exclude, exclude, exclude, exclude, exclude, exclude],
    share 0x457568313960a175249a790a28464a58680473a8796813121206350 (packedPaletteRows 3 0x561027020b410),
    share 0x482331947a2947563a58780529369a3157684a5768a560121102430 (packedPaletteRows 1 0x13500),
    share 0x95625a427a8491343a966794280864a53086577586a8a3121102340 (packedPaletteRows 3 0x3e0416840b410),
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    share 0x03795684a2881402547a9656379a219786574a93a68652131103420 (packedPaletteRows 0 0x0),
    share 0x5a046217531769446859780a36595a827894a0438a9891232203160 (packedPaletteRows 0 0x0),
    share 0x6a582463a029371489a773509467685440259a4738a871231105260 (packedPaletteRows 0 0x0),
    share 0x06597a3456453294986a7a36810a4178510487873a4871232201560 (packedPaletteRows 0 0x0),
    reject 1],
    branch [
    reject 0,
    share 0x45683a142717536944569876aa279872958039a8521982013031540 (packedPaletteRows 3 0x37001a4815202),
    share 0x5a296347182a3046948586a5953a964056784789652891321102430 (packedPaletteRows 2 0x2a840f402),
    reject 3,
    share 0x372449161825638075a489a51637a974986a8a52946651023032410 (packedPaletteRows 2 0x27200f402),
    share 0x2798914a73152745a469365898935645706841258a78a3012021430 (packedPaletteRows 1 0xf420),
    share 0x67139aa81523074a9836769585762940587684625a1954312201430 (packedPaletteRows 3 0x16101e840f402),
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    share 0x87367432207450a69a5382096a4859358a97a691835051421162340 (packedPaletteRows 0 0x0),
    share 0x597a25316647832462a853489439a58a149038964a2821027071650 (packedPaletteRows 0 0x0),
    share 0x6279843a2479016837a98762a43675509318a185439361524502170 (packedPaletteRows 0 0x0),
    reject 1],
    branch [
    reject 0,
    reject 0,
    share 0x241789534367a257a486957a424a98a618095896713650132023140 (packedPaletteRows 2 0x268213202),
    reject 3,
    reject 3,
    share 0x352a4981614743579a9406578a86395972868657921780213301240 (packedPaletteRows 1 0xd402),
    share 0x2581674950a23576a88917064429a6736a087a83195654312021340 (packedPaletteRows 3 0x5610270215402),
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    share 0x0a43897241995314a58a256704716868035779a5268571324602310 (packedPaletteRows 0 0x0),
    share 0x026a57394658249a4679482305718a5708a6493a175831231105620 (packedPaletteRows 0 0x0),
    share 0x596268a3507492683776a09437451850749a42a3715831231105260 (packedPaletteRows 0 0x0),
    share 0x6954a265802137449678240968697aa753084378295871321015360 (packedPaletteRows 0 0x0),
    reject 1],
    branch [
    reject 0,
    reject 0,
    reject 0,
    reject 3,
    reject 3,
    reject 3,
    share 0x8754122476394a685947a59809a867306758982a356593121102340 (packedPaletteRows 2 0x1a840f402),
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    share 0x760392184a18974649a5356708a76170458645639a88a1232203410 (packedPaletteRows 0 0x0),
    share 0x927a389467054489a704527a6645893706585a39218651321102340 (packedPaletteRows 0 0x0),
    share 0x63528942751a6456a37843069a4387a987543754982871021012560 (packedPaletteRows 0 0x0),
    reject 1],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 3,
    reject 3,
    reject 3,
    reject 3,
    branch [
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    share 0x81a92520348797954a945708689a7176350a6718352a63421012340 (packedPaletteRows 0 0x0),
    share 0x825039a419a41677a48957260361a89687056794238a61323052410 (packedPaletteRows 0 0x0),
    share 0xa678230489540954a7784952a761a830879652a9136051321162340 (packedPaletteRows 0 0x0),
    share 0x027726494a6357849a48695209a817350a78a356917651321102340 (packedPaletteRows 0 0x0),
    reject 3],
    reject 0,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 0,
    branch [
    ],
    branch [
    ],
    branch [
    ],
    reject 0,
    reject 3,
    reject 1]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify4108 : Classical.choose (branch_form_goal 1 5 [52, 4108]) :=
  from_hybrid_multiple_tree 1 5 [52, 4108] tree4108 (by decide +kernel)

private def tree4162 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    branch [
    share 0x3655284197678354497a17624950a986a186943a728842013032150 (packedPaletteRows 2 0x1a840b220),
    share 0x5a973124a384507667a8526598286a138025974962a873411102430 (packedPaletteRows 1 0x13c00),
    share 0x7039269812596a5754665873405731988a072646a898a2311103250 (packedPaletteRows 0 0x0),
    share 0x36295716875458064a783718a4939347643a9834915851022021670 (packedPaletteRows 1 0xd420),
    share 0x73a1681a389407565934a56378a769136207954825a892411502430 (packedPaletteRows 1 0x13420),
    share 0x8a696738127480955464a05297943182294a6576543752311103680 (packedPaletteRows 3 0x4604028215408),
    share 0x5239a81422a076a569894056787931a467a25867593674311103240 (packedPaletteRows 2 0xa8401410),
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    branch [
    ],
    share 0x784296a193508686574560143762a3747a859147a89951022321860 (packedPaletteRows 0 0x0),
    share 0x5286a47853085669a344539017a12734873196479a6391022621850 (packedPaletteRows 0 0x0),
    reject 1],
    branch [
    reject 0,
    share 0x3546782157a69354469a818467a268791540a33879a820122031560 (packedPaletteRows 3 0x4e01168413220),
    share 0x45803729198246836a77502469a5176937540874658863211105320 (packedPaletteRows 2 0x2b0213804),
    reject 3,
    share 0x361752066758943a42a9348a96598779481203a1783850125341260 (packedPaletteRows 2 0x27008d420),
    share 0x18786235524a1970546064a892a69879630a5491a73a42341013720 (packedPaletteRows 2 0x270091404),
    share 0x63259417975034783560498726a619930765826a835582811102340 (packedPaletteRows 2 0x130215804),
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    share 0x058467432a139a16789a5a630547762567980415879981322204130 (packedPaletteRows 0 0x0),
    share 0x630954921765a48248a6547a96281778053496537a8862311103520 (packedPaletteRows 0 0x0),
    share 0x5605234099a46743678789a06587516a728309489128712311a2350 (packedPaletteRows 0 0x0),
    share 0x26a149532a87263987a79a03855a638206579475846584911104230 (packedPaletteRows 0 0x0),
    reject 1],
    branch [
    reject 0,
    reject 0,
    share 0x906a849312458967456256705721947a308526a7589672311103840 (packedPaletteRows 3 0x4680270095208),
    reject 3,
    reject 3,
    share 0x4813372a97456982546a45676a1934923605a7975a3762011013240 (packedPaletteRows 3 0x4700228111404),
    share 0x54a31326840657685a487a69a2781376904a8554792872311102430 (packedPaletteRows 1 0x13404),
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    share 0x9584493712a36025a7983843a93a6187056784825975a2611104230 (packedPaletteRows 0 0x0),
    share 0x42367098a3058786493531697523149817456aa8547671022921830 (packedPaletteRows 0 0x0),
    share 0x7a4790457308565863926319625a84a632817919638891024421750 (packedPaletteRows 0 0x0),
    reject 1],
    branch [
    reject 0,
    reject 0,
    reject 0,
    reject 3,
    reject 3,
    reject 3,
    share 0x53926a15380927465946a785a751944a27306884963670211143250 (packedPaletteRows 2 0xf8007408),
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    share 0x0a536154526432799a878692a0478a1640378587945872311105360 (packedPaletteRows 0 0x0),
    share 0x670a54912a66387115849a704572897804395683645891322204310 (packedPaletteRows 0 0x0),
    share 0x5a06232043756a698743a058487a616792480548596851321174230 (packedPaletteRows 0 0x0),
    share 0x580543215796a0a876a3089447a28376091485679a5891322265130 (packedPaletteRows 0 0x0),
    reject 1],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 3,
    reject 3,
    reject 3,
    reject 3,
    branch [
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    share 0x3649715870237893605938466381958205679426587574211104230 (packedPaletteRows 2 0x2b0215804),
    share 0x71a8542633256a3687554839076a138956078497a26a72411014230 (packedPaletteRows 0 0x0),
    share 0x81853426273a90679a5560787a16820a97836463794a92411014320 (packedPaletteRows 0 0x0),
    share 0x4a8741875a29a269579305466971a49205678369a38563211103240 (packedPaletteRows 0 0x0),
    reject 3],
    reject 0,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 0,
    branch [
    ],
    branch [
    ],
    branch [
    ],
    reject 0,
    reject 3,
    reject 1]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify4162 : Classical.choose (branch_form_goal 1 5 [52, 4162]) :=
  from_hybrid_multiple_tree 1 5 [52, 4162] tree4162 (by decide +kernel)

private def tree4164 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    branch [
    share 0x352615647194a27847326768504938a6a978544a913891201035260 (packedPaletteRows 0 0x0),
    share 0x259953128674217aa73926a84974a89678640134657610135058320 (packedPaletteRows 1 0x9408),
    share 0x36954719a82128645a97243a0543756a8a147976839862106037120 (packedPaletteRows 2 0x27800ba00),
    share 0x3647562387a21694492767a38095845a9a583759a86851201013240 (packedPaletteRows 2 0x2b0213420),
    share 0x837a9417526159234a35996048681a743946a545367562101087320 (packedPaletteRows 2 0x1f8015420),
    share 0x36a85143574481765a9729603a43a6897158a227958892104023160 (packedPaletteRows 2 0x1b8013410),
    share 0xa47152439964a85a276739640591a8572586738591a863201013240 (packedPaletteRows 2 0x128403408),
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    share 0x523584a2346630186743a9865aa6759270a91389753781242109460 (packedPaletteRows 0 0x0),
    branch [
    ],
    share 0x84621739862485479a6350a971962317736548a3498781202503410 (packedPaletteRows 0 0x0),
    reject 1],
    branch [
    reject 0,
    share 0x672987a1932a1538a5784164a7435658640739a2748430123069210 (packedPaletteRows 2 0x23400b420),
    share 0x36451758a2428316a7978169049a47579a864326795862103035210 (packedPaletteRows 0 0x0),
    reject 3,
    share 0x7a423629308174a945a828974636455830679651a838a0121153240 (packedPaletteRows 3 0x364016840d402),
    share 0x352465787369452a8347a09451a796193a2446a1983862106107250 (packedPaletteRows 1 0x15810),
    share 0x7692324a750613849a696547083564a8345747852a3580121197260 (packedPaletteRows 0 0x0),
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    share 0x3487421659a903719513870568849a3a5847569a324761262204310 (packedPaletteRows 0 0x0),
    branch [
    ],
    share 0xa27463316694a84589785092474a537851969328516381203702140 (packedPaletteRows 0 0x0),
    reject 1],
    branch [
    reject 0,
    reject 0,
    share 0x582a74633519720a456196853a8791a34985219a483981062023470 (packedPaletteRows 1 0xfa00),
    reject 3,
    reject 3,
    share 0x7a659237418a0489456896a147312638067a6594a27891352203510 (packedPaletteRows 1 0x5900),
    share 0x52a49486a17652a92852576898123a638075615a493873041013420 (packedPaletteRows 1 0x3402),
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    share 0x4253875124a1686983a63a59764a95756038a792638981024047210 (packedPaletteRows 0 0x0),
    share 0x0332584a2597a357a697451071945668097aa237189981623601250 (packedPaletteRows 0 0x0),
    reject 1],
    branch [
    reject 0,
    reject 0,
    reject 0,
    reject 3,
    reject 3,
    reject 3,
    share 0x83a4286935167045669075a896837237198575912a4570142243160 (packedPaletteRows 3 0x57000e8207402),
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    branch [
    ],
    branch [
    ],
    share 0x3442a539451267839567a08395836a7698a4a267594681201014230 (packedPaletteRows 0 0x0),
    reject 1],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 3,
    reject 3,
    reject 3,
    reject 3,
    branch [
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    share 0x214a998561325a726835607963854a6258a797a6584784301014230 (packedPaletteRows 0 0x0),
    share 0xa3738695192a70681a95607824518669843797256347a1452024310 (packedPaletteRows 0 0x0),
    share 0x42659563750168a29540763a793a487a43868324a69381021174250 (packedPaletteRows 0 0x0),
    reject 3],
    reject 0,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 0,
    branch [
    ],
    branch [
    ],
    reject 0,
    reject 3,
    reject 1]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify4164 : Classical.choose (branch_form_goal 1 5 [52, 4164]) :=
  from_hybrid_multiple_tree 1 5 [52, 4164] tree4164 (by decide +kernel)

private def tree4226 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    branch [
    share 0x36a7295158592684483a6761439036a78423a979138851025071260 (packedPaletteRows 2 0x2b8013840),
    share 0x5a8193442347162079a163659867985a657893456379a2014075120 (packedPaletteRows 1 0x11c00),
    share 0x3587a61274652978a4971439a041a8634385a996248862016031270 (packedPaletteRows 2 0x16820b408),
    share 0x6572165389a294a4825890a7234a3871496a8537465950311107620 (packedPaletteRows 2 0x1f8011810),
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    share 0xa584613346619a70427a87589456247878153a3952a782016025140 (packedPaletteRows 0 0x0),
    share 0xa482563385269761a894697a0897426a75143839451381022014560 (packedPaletteRows 0 0x0),
    share 0x5462836462937078249a57698441537a739586a7513381021015240 (packedPaletteRows 0 0x0),
    reject 1],
    branch [
    share 0x35749485a261057846739723a649863a82563493a48860211102570 (packedPaletteRows 1 0xb420),
    reject 16,
    share 0x4517685362082a39714653490798a479460815a9468823212075130 (packedPaletteRows 2 0x2b0213804),
    share 0x2a64923187a3455768497425a65897830576929a618650131102340 (packedPaletteRows 5 0xf8108c023d08128215404),
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    share 0x640120a7135937684758678a94505842865049943a1853122291370 (packedPaletteRows 0 0x0),
    reject 16,
    share 0x5207415974823649a816a49720685775016894a6945861233305120 (packedPaletteRows 0 0x0),
    share 0x3649a7830956145793a4820597486a93076582a5236852711102340 (packedPaletteRows 0 0x0),
    reject 1],
    branch [
    share 0x7498104a729325766a934653805678314865a936547350211198420 (packedPaletteRows 1 0x15420),
    share 0x74261a839208347a85364a60598371940758627a458655211102430 (packedPaletteRows 2 0x270087440),
    share 0x357181a52762359446a4a69849826779645801834a7862013031520 (packedPaletteRows 2 0x270093408),
    share 0xa46239485712895a972583a69781658905647336547670211103420 (packedPaletteRows 4 0x4e00560112840f408),
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    share 0x38494183459650218a137a968357369a0756846a974671722204130 (packedPaletteRows 0 0x0),
    share 0x643268737594a093a58758438a1967a52649831935a581021016270 (packedPaletteRows 0 0x0),
    share 0x945a237472168553a78765a348736986234905586a4681021014270 (packedPaletteRows 0 0x0),
    reject 1],
    branch [
    share 0x36264377845102a99357a5896447a136948235a9583850211107260 (packedPaletteRows 1 0x15810),
    share 0x40152796535837696a179a054184a26348a709948a6871322204310 (packedPaletteRows 2 0x270215410),
    share 0x3627a454725109789a5856324381a676a38945843a9850211103720 (packedPaletteRows 1 0x15404),
    share 0x35879642091256a54754308a47615964928a7338a468a0211173250 (packedPaletteRows 2 0x1b0093404),
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    share 0x62035718a95a04274867986a134179569264833a894861325501270 (packedPaletteRows 0 0x0),
    share 0x640a7a6351583426798984704835a776058491179a5851322201630 (packedPaletteRows 0 0x0),
    share 0x0352871a87932549176a4530428967671049855a64885132260a130 (packedPaletteRows 0 0x0),
    share 0x0758284754260358963a045949576172649083196a8861321317250 (packedPaletteRows 0 0x0),
    reject 1],
    branch [
    share 0x76359248434a7249286860a795a8651925678378a639a0151103240 (packedPaletteRows 1 0x7c00),
    share 0xa26254398743a6658948795a20761593067582a9276584131102340 (packedPaletteRows 3 0x3e042b0081404),
    share 0x6953a3914882075a263768533857a6820756947645a794121104230 (packedPaletteRows 3 0x4d08268101404),
    share 0x6a15837a289847456435960a8769517263a95491427972031013280 (packedPaletteRows 4 0x1e002604168215408),
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    share 0x74618a239451025289a078365993a1860756846947aa92311504230 (packedPaletteRows 0 0x0),
    share 0x543269430573864618729a8481a54965802917a6357981023712640 (packedPaletteRows 0 0x0),
    share 0x9518334283676297a3675a807a8651820756946a459594211104230 (packedPaletteRows 0 0x0),
    reject 1],
    branch [
    reject 21,
    share 0xa32269748975201a5784393a583658298a563756347970411106420 (packedPaletteRows 1 0xd900),
    share 0x38557414566918377a976942a047963a169825a2845822013305170 (packedPaletteRows 1 0x13840),
    share 0x98486a072332144792572954082685a7a5789447356a50611196320 (packedPaletteRows 0 0x0),
    share 0x394837384109527564a5a8794616579a276583a2173962061103240 (packedPaletteRows 1 0xb810),
    share 0x716a53836434012559a788349a8471a9756283a5976982011206540 (packedPaletteRows 0 0x0),
    share 0x74582513680397639a1368479a5a634271456997685981022204130 (packedPaletteRows 0 0x0),
    branch [
    ],
    share 0x5547a34162a3193698a8694370a87254759683386757810222051a0 (packedPaletteRows 0 0x0)],
    branch [
    reject 1,
    reject 19,
    reject 19,
    reject 19,
    share 0x674a693208531736a4872905a4a76993078562893a6852511102340 (packedPaletteRows 0 0x0),
    share 0x012548673065739146a397849260a7542704a9941858931215a2360 (packedPaletteRows 0 0x0),
    reject 19,
    share 0x694483a1821360578290526749a9759357068445178862131054320 (packedPaletteRows 0 0x0),
    share 0x5623534a051698487a97928403a81768790542917a6871321062530 (packedPaletteRows 0 0x0),
    reject 19],
    branch [
    reject 1,
    reject 1,
    share 0x3485762a596183a2a962a1474358797694380176453852015104620 (packedPaletteRows 0 0x0),
    share 0x8675420278a3893a51413a547469a2a389701554367450216167820 (packedPaletteRows 0 0x0),
    share 0x325639560138a45749aa0789869137948057629a256684211102430 (packedPaletteRows 0 0x0),
    share 0x4769831a8439602161a7549a3775369a075684a9456a51522204130 (packedPaletteRows 0 0x0),
    share 0x745621a38994854a83775463a3654256039178617a8981022206140 (packedPaletteRows 0 0x0),
    branch [
    ],
    share 0x5327836a84a65774395754194876925639a8019413aa81022201370 (packedPaletteRows 0 0x0)],
    branch [
    reject 1,
    reject 1,
    reject 1,
    share 0x8a13457798632a8935364a07736859927506842a658651241014230 (packedPaletteRows 1 0x13804),
    share 0x196538246271a9465436087581a76457382a09a7489740231513260 (packedPaletteRows 1 0x15810),
    share 0x0956a84432574136a1878592a042879a1097837a593832316602140 (packedPaletteRows 0 0x0),
    share 0x5346728695094213897a0487476a2878093465675a98a2311105320 (packedPaletteRows 0 0x0),
    share 0x0645791538802a4a1695a8034a639778190645756948a1322246130 (packedPaletteRows 0 0x0),
    share 0x54225536078469a477960a8349731a6809742578914861321105230 (packedPaletteRows 0 0x0),
    share 0x752463950a31766a165a03484798a2760418955a947841322205130 (packedPaletteRows 0 0x0)],
    branch [
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    share 0x534657281a366932a3a578908791359260758486a74784211104230 (packedPaletteRows 2 0x2b0213804),
    share 0x915864a832327967835376490578956a560784a7268592141014230 (packedPaletteRows 0 0x0),
    share 0x616543735878697a52471965849a7295041236938a4482018201370 (packedPaletteRows 0 0x0),
    share 0x6724a316a825a385995078437a568158239764517968610219072a0 (packedPaletteRows 0 0x0),
    share 0x648a392474566597aa43897057a68182670593912a69a1231013240 (packedPaletteRows 0 0x0)],
    branch [
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    share 0xa8312437569082679a50a45693956781085674629a8892411104230 (packedPaletteRows 0 0x0),
    share 0x9359845331a27667a52076858261a9a648390569a84582411104320 (packedPaletteRows 0 0x0),
    share 0x46483758207a6894209736455a69149207568395168751231103240 (packedPaletteRows 0 0x0),
    share 0xa723057569a4874599230678691483a8579602a6814041321812530 (packedPaletteRows 0 0x0)],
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
    branch [
    ],
    reject 1]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify4226 : Classical.choose (branch_form_goal 1 5 [52, 4226]) :=
  from_hybrid_multiple_tree 1 5 [52, 4226] tree4226 (by decide +kernel)

private def tree4228 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    reject 0,
    reject 16,
    branch [
    reject 3,
    reject 16,
    share 0x4a6980778253784646515a4072493a2165986953a18851203312640 (packedPaletteRows 3 0x57000f0813402),
    share 0x91615348724a096839aa986774a8563576828267315a75201012340 (packedPaletteRows 1 0x3408),
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    share 0x69875a4805507654a69683494269132390853728a45041271132760 (packedPaletteRows 0 0x0),
    share 0x6254949853876a8a67375420a3287167a294715a648481301012630 (packedPaletteRows 0 0x0),
    reject 1],
    branch [
    reject 3,
    reject 19,
    share 0x68532a4701941802465a974643a9871798a62673958790132263140 (packedPaletteRows 1 0xbc00),
    share 0x71459742a963819a78307659268537a86159651a824580342204130 (packedPaletteRows 1 0x3c00),
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    share 0x74a68619a25a39085462854738571429746a813972a671203031950 (packedPaletteRows 0 0x0),
    share 0x6273a768529087456860954aa3419548a9279a83147471231103250 (packedPaletteRows 0 0x0),
    share 0x84307562a214697a356238a063598775843a7a65489381201915420 (packedPaletteRows 0 0x0),
    reject 1],
    branch [
    reject 3,
    reject 19,
    share 0x1a4793489261356798a38a607685392567848216479955201014230 (packedPaletteRows 3 0x27002a8115402),
    share 0x97a745814228a362883067594359a6594a07a296754563161104230 (packedPaletteRows 3 0x4604028205402),
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    share 0x467343191aa0576a98550768a869415946373785264971282204310 (packedPaletteRows 0 0x0),
    share 0x825636503124436976479a383948a7708465a472895781021a15230 (packedPaletteRows 0 0x0),
    reject 1],
    reject 3,
    reject 19,
    branch [
    reject 1,
    reject 1,
    reject 19,
    reject 19,
    share 0x91524728836109759648953758376a4768521a795466a3201012430 (packedPaletteRows 0 0x0),
    share 0x689837a5230657a4596254895a8214a326872941a37941041102650 (packedPaletteRows 0 0x0),
    share 0x8246257963a14849a7675940a45819638a529165a72581301032640 (packedPaletteRows 0 0x0),
    reject 19],
    branch [
    reject 1,
    reject 1,
    reject 1,
    share 0x65447898262730a299365078831549942a672786a547a1351014230 (packedPaletteRows 0 0x0),
    share 0xa358794052146864584793a049327a65897178a5291970132213540 (packedPaletteRows 1 0x5840),
    branch [
    ],
    share 0x9843927238750a456436a892716a49a596838a14567a71201013520 (packedPaletteRows 0 0x0),
    share 0x643a658132790a379a69537875483672851951a9642481204025130 (packedPaletteRows 0 0x0),
    branch [
    ]],
    branch [
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    share 0x13a7652160146548784705697153a82a79565692873a94231803240 (packedPaletteRows 1 0x11810),
    share 0x9377a41485512386391065782798a685a3743a86294a61062204310 (packedPaletteRows 0 0x0),
    share 0x423a9564634757863349a72825781a706293a823915981081102640 (packedPaletteRows 0 0x0),
    share 0x67253508398667943846297a9a7641785043421a953381021412560 (packedPaletteRows 0 0x0)],
    branch [
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    share 0x6a32145189305257896056872978a184976598637a4a51432204310 (packedPaletteRows 0 0x0),
    share 0x72a597480675a65439354028532a144a72962891a36481301162750 (packedPaletteRows 0 0x0),
    share 0x36550272a9832359a346879058136479625a624a715a81081716230 (packedPaletteRows 0 0x0)],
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
private theorem certify4228 : Classical.choose (branch_form_goal 1 5 [52, 4228]) :=
  from_hybrid_multiple_tree 1 5 [52, 4228] tree4228 (by decide +kernel)

private def tree4256 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    branch [
    reject 3,
    reject 3,
    reject 3,
    reject 3,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    share 0x3a6389150492a185a8249576a62795506874718463a961023734120 (packedPaletteRows 0 0x0),
    reject 15,
    share 0x7264939a5867a7864583025142634763589a8357419381021014720 (packedPaletteRows 0 0x0),
    reject 1],
    reject 3,
    reject 3,
    reject 3,
    reject 3,
    branch [
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    share 0x5143967aa65445662307983964824957830a9832574a80121213560 (packedPaletteRows 0 0x0),
    share 0x4848519207632195a5a783492637955608747a14586971032264130 (packedPaletteRows 0 0x0),
    reject 15,
    share 0x752893179a644678a9456336548196083527621a957571021308240 (packedPaletteRows 0 0x0),
    share 0x692a734543169848503672751398476958a26748159581021207430 (packedPaletteRows 0 0x0)],
    branch [
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    share 0x659876912a843045643089a773a125a758648162795571032241630 (packedPaletteRows 0 0x0),
    reject 15,
    share 0xa9287503582645643875a03641978426379a73a91469a1021143250 (packedPaletteRows 0 0x0),
    share 0x527306786904a86379a852a275918450973654138a6061421315420 (packedPaletteRows 0 0x0)],
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    branch [
    ],
    reject 15,
    branch [
    ],
    branch [
    ],
    branch [
    ],
    reject 1]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify4256 : Classical.choose (branch_form_goal 1 5 [52, 4256]) :=
  from_hybrid_multiple_tree 1 5 [52, 4256] tree4256 (by decide +kernel)

private def tree4288 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 3,
    reject 3,
    reject 3,
    reject 3,
    reject 3,
    branch [
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    share 0x943587316a7137968a8653406589a306758481a26577a1422204130 (packedPaletteRows 0 0x0),
    reject 15,
    share 0x3598266193738a992650788517423984657a17a8354674201014320 (packedPaletteRows 0 0x0)],
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    branch [
    ],
    reject 15,
    branch [
    ],
    branch [
    ],
    reject 1]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify4288 : Classical.choose (branch_form_goal 1 5 [52, 4288]) :=
  from_hybrid_multiple_tree 1 5 [52, 4288] tree4288 (by decide +kernel)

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
    share 0x8a4292961853a6597635908a5936a77685048a17624752341014230 (packedPaletteRows 0 0x0),
    reject 15,
    share 0x52699785707a6859437026293164632054985642138081481132570 (packedPaletteRows 0 0x0)],
    branch [
    ],
    reject 15,
    branch [
    ],
    branch [
    ],
    reject 3]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify4736 : Classical.choose (branch_form_goal 1 5 [52, 4736]) :=
  from_hybrid_multiple_tree 1 5 [52, 4736] tree4736 (by decide +kernel)

private def tree6148 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    ]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify6148 : Classical.choose (branch_form_goal 1 5 [52, 6148]) :=
  from_hybrid_multiple_tree 1 5 [52, 6148] tree6148 (by decide +kernel)

private def tree6208 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    ]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify6208 : Classical.choose (branch_form_goal 1 5 [52, 6208]) :=
  from_hybrid_multiple_tree 1 5 [52, 6208] tree6208 (by decide +kernel)

private def tree6272 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    ]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify6272 : Classical.choose (branch_form_goal 1 5 [52, 6272]) :=
  from_hybrid_multiple_tree 1 5 [52, 6272] tree6272 (by decide +kernel)

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2_H3_R1_H1_R1_H4_R1.H4 := by
  apply (Classical.choose_spec (cover_form_goal 1 5 [52] [2116, 4108, 4162, 4164, 4226, 4228, 4256, 4288, 4736, 6148, 6208, 6272])).mpr
  intro m hm ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (Classical.choose_spec (branch_form_goal 1 5 [52, 2116])).mp certify2116 ht
  · exact (Classical.choose_spec (branch_form_goal 1 5 [52, 4108])).mp certify4108 ht
  · exact (Classical.choose_spec (branch_form_goal 1 5 [52, 4162])).mp certify4162 ht
  · exact (Classical.choose_spec (branch_form_goal 1 5 [52, 4164])).mp certify4164 ht
  · exact (Classical.choose_spec (branch_form_goal 1 5 [52, 4226])).mp certify4226 ht
  · exact (Classical.choose_spec (branch_form_goal 1 5 [52, 4228])).mp certify4228 ht
  · exact (Classical.choose_spec (branch_form_goal 1 5 [52, 4256])).mp certify4256 ht
  · exact (Classical.choose_spec (branch_form_goal 1 5 [52, 4288])).mp certify4288 ht
  · exact (Classical.choose_spec (branch_form_goal 1 5 [52, 4736])).mp certify4736 ht
  · exact (Classical.choose_spec (branch_form_goal 1 5 [52, 6148])).mp certify6148 ht
  · exact (Classical.choose_spec (branch_form_goal 1 5 [52, 6208])).mp certify6208 ht
  · exact (Classical.choose_spec (branch_form_goal 1 5 [52, 6272])).mp certify6272 ht
