import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2_H3_R1_H4_R1_H1_R1

/-! Verify a bounded group of outside-star outside-star colorings. -/

open E19OutsideBoundedCoverage E19OutsideBoundedTree
open E19OutsideHybridTree (from_hybrid_multiple_tree)

namespace E19OutsideMaskedGroups0

private def H1 : Prop := Classical.choose (cover_form_goal 1 5 [644] [2320])
private def H2 : Prop := Classical.choose (cover_form_goal 1 5 [644] [2308])
private def H3 : Prop := Classical.choose (cover_form_goal 1 5 [644] [1284])
private def H4 : Prop := Classical.choose (cover_form_goal 1 5 [644] [4116, 4176, 4354, 4356, 4360, 4368, 4864, 5376, 6160, 6400])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2_H3_R1_H4_R1_H1_R1.H3 := by
  intro h1 h2 h3 h4
  apply (Classical.choose_spec (cover_form_goal 1 5 [644] [1284, 2308, 2320, 4116, 4176, 4354, 4356, 4360, 4368, 4864, 5376, 6160, 6400])).mpr
  intro m hm ht
  have hparts : ([1284, 2308, 2320, 4116, 4176, 4354, 4356, 4360, 4368, 4864, 5376, 6160, 6400] : List Nat).all (fun m => ([2320] ++ [2308] ++ [1284] ++ [4116, 4176, 4354, 4356, 4360, 4368, 4864, 5376, 6160, 6400]).contains m) = true := by decide +kernel
  have hx := List.contains_iff_mem.mp (List.all_eq_true.mp hparts m hm)
  simp only [List.mem_append, or_assoc] at hx
  rcases hx with h1m | h2m | h3m | h4m
  · exact (Classical.choose_spec (cover_form_goal 1 5 [644] [2320])).mp h1 m h1m ht
  · exact (Classical.choose_spec (cover_form_goal 1 5 [644] [2308])).mp h2 m h2m ht
  · exact (Classical.choose_spec (cover_form_goal 1 5 [644] [1284])).mp h3 m h3m ht
  · exact (Classical.choose_spec (cover_form_goal 1 5 [644] [4116, 4176, 4354, 4356, 4360, 4368, 4864, 5376, 6160, 6400])).mp h4 m h4m ht

end E19OutsideMaskedGroups0

namespace E19OutsideMaskedGroups1

/- Verify a bounded group of outside-star outside-star colorings. -/

open E19OutsideBoundedCoverage E19OutsideBoundedTree
open E19OutsideHybridTree (from_hybrid_multiple_tree)

private def packedPaletteRows : Nat → Nat → List (Nat × Nat)
  | 0, _ => []
  | n+1, bits => (bits &&& 8191, (bits >>> 13) &&& 15) :: packedPaletteRows n (bits >>> 17)

private def treecertify2320_3136 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x34a528764558099a261704268369876743598695713071210134520, (packedPaletteRows 8 0x3d004d08128055300a92054842a404f030)) [(0x3624a08854936743671579308975686594a27854a16071210125430, (packedPaletteRows 8 0x8c4055402a600522029015450261813042)), (0x3546a82971094683a622780a5479a55a07467653489641213051320, (packedPaletteRows 5 0x138809a4024841e20510a0))] [exclude, exclude, exclude, color 0x24563a178929695a422916782a556087481764a56401373051320, color 0x49a32a5548603364796097a2329a7674183573480715210165420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x347567a865a4075814209a5696853224386971a6398071120213450, (packedPaletteRows 9 0x7a008c40252026810f22079044c42260915044)) [(0x7046893936271a352a77580462a5185a87316438659a81420146320, (packedPaletteRows 8 0x9c402e0102a01112028604c2826110b044)), (0x36a679485453061a932783a5935a7224569718815a7074120214630, (packedPaletteRows 7 0x568023100d42079804430221413088))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3745a43546607a18963387959578236a58242961854870121204130, (packedPaletteRows 9 0xf4207a0154c02a2413108a8814c221a0905042)) [(0x3675504247a3969a68548903891a376875244596827071120214530, (packedPaletteRows 7 0x35022a480f220a8601422220915042)), (0x3654408a532398791648760395a32667a42884657a9071120215430, (packedPaletteRows 7 0x56202a901320878905428261105042))] [exclude, exclude, color 0x457318457609a946a89a6438356426a3829695373720121205140, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 11,
    shareMany (0x3a84965654530836720739489376265879417914a28071120214530, (packedPaletteRows 7 0x46802aa015408aa023d009a104b042)) [(0x97543616750389985386072497154630a7588279a64a51122042310, (packedPaletteRows 6 0x27008b20238813422221049044)), (0x764690a392235872358570a576198a37196459816a4081420146320, (packedPaletteRows 7 0x1e202a8113300888254220e1045048))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x5934072677593483a5648a984a368279183149a70761120216350, color 0x54a39864778651901a615462a86342a5728673540737120254310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 11,
    reject 11,
    reject 11,
    shareMany (0x3964a784563091356709382514a8864529a778a9261075120214630, (packedPaletteRows 6 0x2300955009a043c80aa2409082)) [(0x3596748456308194370738a35617248a165987a5942076210125430, (packedPaletteRows 5 0x13a00aa044cc01e2095088)), (0x39248357543094869a073256978116548792a786145076210125430, (packedPaletteRows 3 0x4d008a4055102))] [exclude, exclude, color 0x53637a8697025a401a92491359463825787564930714120253610, exclude, exclude, color 0x732395a588378a96214672a956a08935795673a85910621701320, exclude, exclude, reject 11, reject 11, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x39148066453784a71368a905758419a539284665347072120256310, (packedPaletteRows 5 0x158049a103d02064215104)) [(0x36a47486a53078591319748a985612453a926776945072120256310, (packedPaletteRows 5 0x15a00a9200c842a410f120)), (0x3574a08634579983272a68058726516543817a6a534071210146320, (packedPaletteRows 4 0x9a104c882a2813120))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x60792944685095781238654a43579358a416a326819451270136270, (packedPaletteRows 5 0x1410aa0154808a2095102)) [(0x37695037807159a82383a94754732a4981564658291a81260146270, (packedPaletteRows 3 0x1e0126840b120)), (0x378596a63560815379604598415724983a16489372a07a120214350, (packedPaletteRows 4 0x8d003d041e8089102))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x302479165650a84953a89648a69395684a325263784a71120342510, (packedPaletteRows 7 0x4e011ea00f30078a03c481e210f104)) [(0x354586964a6086a7190a939714237435286a293a574071120234510, (packedPaletteRows 6 0x22a00b420898044421e2091102))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x345410768736a769859104a9185495648a326385927072120235610, (packedPaletteRows 5 0x13804aa042500aa4115108)) [(0x39844756363086a970654258764925487391a593718071210125360, (packedPaletteRows 3 0x46802a8049102)), (0x9a460525665a73748032955896a3372986a12983416731410182450, (packedPaletteRows 2 0x2a8041140))] [exclude, color 0x4a538465980476a80713973958a5973a234197250712120235480, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x319457864766852a2367a979248385a09346a639548470211031520, (packedPaletteRows 7 0x4e8023008b5001a040d00aa4055102)) [(0x354579264702386560a289a8649384659a319a38754071210134520, (packedPaletteRows 6 0x23008f50099013c481e210f104))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x35167575983062a86360a459a649879483a71239a28074120214350, (packedPaletteRows 5 0x138045a102d02064403208)) [(0x351679856a307935a260745878459224a3879198361074120214350, (packedPaletteRows 3 0x46202a4803220))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0x3685a6247520975138904a8642786a687a35a497165071120354120 (packedPaletteRows 4 0x8d001e20268211202),
    shareMany (0x7424538a6607959762016758295aa50983463758419961321804320, (packedPaletteRows 4 0x8c403e012a8085240)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3576039544a86a43139708a75923846527a12914a75076120215630, (packedPaletteRows 3 0x4e20230091404)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3a5657749a813482608179961a5325469a38873962a074120236410, (packedPaletteRows 6 0x2a901140259102c8426410b202)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 11,
    reject 11,
    reject 11,
    reject 11,
    reject 11,
    share 0x376965348791856a8a906496a5722403a978a471253570121243160 (packedPaletteRows 1 0xf420),
    reject 11,
    reject 11,
    reject 11,
    reject 11,
    reject 11,
    reject 11,
    share 0x31469586903a379670a184875124264378594938726075120245310 (packedPaletteRows 1 0x13880),
    share 0x524a63459850a1479890837573a5197846a26894712063210123450 (packedPaletteRows 0 0x0),
    share 0x4148a2695077564a6079815791833586492aa289465062130352410 (packedPaletteRows 0 0x0),
    reject 11]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2320_3136 : Classical.choose (branch_form_goal 1 4 [644, 2320, 3136]) :=
  from_hybrid_multiple_tree 1 4 [644, 2320, 3136] treecertify2320_3136 (by decide +kernel)

private def treecertify2320_3200 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x34a5607514635a786a3832709a836765891a9742186072210142530, (packedPaletteRows 9 0x15a004a10250426805320298812c2822120b082)) [(0x43856a3953670a75691a02394492786954a72847516071210142530, (packedPaletteRows 7 0x46800e841130089104484261055012)), (0x89497a603a6524a32872786054a9876508495873194641213051320, (packedPaletteRows 5 0x78409a1024c02a1415030))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x7989607a4583a736a957680454186224316859a4529061120241370, (packedPaletteRows 7 0x468016810b20838901c282a1105024)) [(0x80a76982492356562377580475419a3547196889a57961320148320, (packedPaletteRows 7 0x5680130801500698054881a2105088)), (0x4027598631267aa59627580496a1548543916784a75761320148320, (packedPaletteRows 7 0x460102a01542039201482261115024))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3786489a0592345a7624a089265a8775068493416a5641123051320, (packedPaletteRows 7 0x46801ea0054087a014480922413082)) [(0x49856a7523540a312874967a76329163594aa769483170211036520, (packedPaletteRows 6 0x2340134208904548096140b082)), (0x3975a61614530787a95469814a9832685a47524389a270122046510, (packedPaletteRows 6 0x1e6011220790134221a1043048))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x498534aa13640783697098546a2749638a212579186075210152340, (packedPaletteRows 7 0x46801e820d208288154241a1115082)) [(0x23a7086496541378a672590486327a5a78645914a78641132052130, (packedPaletteRows 7 0x5680270813240a9084c50221113048)), (0x49358077136459369424960867a418682a79a526873075210132540, (packedPaletteRows 6 0x26805130039045440aa1043042))] [exclude, exclude, color 0x4793306856729a547823625896169845753471896701210153420, exclude, exclude, exclude, color 0x4175632379898563569a484397668047596475285702211041230, exclude, color 0xa79638563809a5348045729671550746a32456184821912107390, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x958a609378413597827580a6417247359a6828679a4051120246310, (packedPaletteRows 6 0x13008b4085a0154422a1107082)) [(0x509439824a26157a5667806527a9864a73517856134a71320148320, (packedPaletteRows 7 0x4e8023008150039804c809e1049048)), (0xa649906758431a8a3257802718698437296a398a574071120246310, (packedPaletteRows 8 0x5c20350096480920858a01c2096090b044))] [exclude, exclude, exclude, exclude, exclude, color 0x86499466320a5730785a582191583a96757389140772210158320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x53a6281979308874937620454297650254619845628641137052130, (packedPaletteRows 7 0x56800e8115300891054842a4109088)) [(0x5237981a639407a46806278947823a824071a99a724641136052130, (packedPaletteRows 4 0x5d002e010e4409088)), (0x542791889a3073816aa950477543980127598a79a26641326052130, (packedPaletteRows 5 0x95004a1025012a4205208))] [exclude, exclude, color 0x865aa27578465610938247a235939480756895a74721361093120, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x31842396563787a6845420a9a95672654378987a346470211051320, (packedPaletteRows 9 0x11a007a100d02068051210a90414482a1113082)) [(0x318423765934a769a35a6082952647649578a758964470211051320, (packedPaletteRows 6 0x2340034081a0144882a404f0a0))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x532998448530a74138a98076a76903729a58865a342641216052310, (packedPaletteRows 5 0x1521078904c409e1409090)) [(0x5328874a95a087163994706a69a7069274584a59632641213052310, (packedPaletteRows 4 0x8a804448222049082)), (0x5329873aa860374a91957048a549039a7528468279a641214052310, (packedPaletteRows 2 0xe8407402))] [exclude, exclude, exclude, exclude, color 0x342736897a40785a1954786a986896427568943a6401213052310, exclude, color 0x40951883a0963876a7653417a42682374099748a9121521402850, exclude, color 0x68190a5a4658517a13906348a386274597a534280521270763210, color 0x24929a98475a481857a096a78087a634978694326431312052310, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x354520a14978378695386a96378a86751492a496752670210142530, (packedPaletteRows 7 0x46012a804530049040c28061103082)) [(0x3656108954a93739a8a3748947a2a45672912714685470120251630, (packedPaletteRows 6 0x2b008d4208a042c88164105082)), (0x364510aa479532a3855761791628864327a593678a4570120246310, (packedPaletteRows 7 0x460122808922049044c409e1113082))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x709a47232a486896a25689036439572536147a27594a61810135280, (packedPaletteRows 5 0x13a003c20054016820b210)) [(0x49365346308a974a952a54768592a4a578139662758071210162340, (packedPaletteRows 3 0x560122810f220)), (0x35a6807647358495a32349069823617546918a689a7071210142530, (packedPaletteRows 4 0xad005484264111120))] [color 0x72867932a5489538759460a46139751647a4a2986401312051230, color 0xa9254606293a36872780941546881057469378156814723105320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x36962055473984a87578a30942368596a127a578916071210142530, (packedPaletteRows 5 0x13a008c023508124405102)) [(0x38a524954a3099368760837a6738765a14294927a65071210152430, (packedPaletteRows 4 0xad003d01228049202)), (0x372560a54a3988563a4396074876968514a2a642578071210142530, (packedPaletteRows 4 0x9c023d010a4211120))] [exclude, color 0x25768909342a463a889147575688a690492847566413132051230, exclude, exclude, exclude, exclude, exclude, exclude, color 0x35a80726397a248947a856974897a530143567a16412124051320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x4525983734608a68257a938146a23695a487137a654670211041520, (packedPaletteRows 6 0x2a841330078a04c48262113102)) [(0x407597483a90726854964a641a8516832759a128967573210361240, (packedPaletteRows 4 0x8c203c822a4045120)), (0x48267a513790a618944a635674323596478a9543687a70211085920, (packedPaletteRows 4 0x8a041d010a6005220))] [exclude, color 0x582143a6750932a76a984497612a639757168a456410324051320, exclude, exclude, exclude, exclude, exclude, exclude, color 0x31627a498aa573665299824566509348a839675a5704211401320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x4396a0413a5977a8648a09782694259786318532167075210132540, (packedPaletteRows 8 0x9d0035040e810f208990154422a2095102)) [(0x452580663a497834a4750993a748369517827682953071210132640, (packedPaletteRows 4 0x5a043d008a4213208)), (0x840a257a263487696853049a4367573698a13298517731912105240, (packedPaletteRows 3 0x4680170095140))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x416a230a6779856289a6982a595874603a4539878703211351420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x4a152892430897650569843645175a1493789287453786712031260, (packedPaletteRows 7 0x55402a84154103a045500864045120)) [(0x379648359a68127356782a2a594164307598158a934a70211054320, (packedPaletteRows 7 0x4e8012a00f4087a0124c0264405108)), (0x3a5626454a893876857932179a42748965036135a74470211031620, (packedPaletteRows 5 0x13420aa0855010a600b208))] [color 0x5494769035825363605277384a6069871a5579846a21812104930, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x36458670452735289aa0169724a3969675a381a9583871120341520, (packedPaletteRows 5 0x138046a104d01124409210)) [(0x3946655840279a27960813a4279a8375436891a8756671120341520, (packedPaletteRows 3 0x46102a4409208))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x32853a71479686a719486a05a4196565349796453a7570122042310, (packedPaletteRows 6 0xf40054082a014488224111202)) [(0x52969a4324560783461678a5a748397a89468512a79640132051230, (packedPaletteRows 4 0x9d001d100a8411202))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x9a843757a9083253960469187546360427594196257611821204380, (packedPaletteRows 6 0x1f0807804aa1055042a8095402)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3246a70645a0898a789435a3547985791406961857a571122062130, (packedPaletteRows 5 0x7a008c0215020a8049202)) [(0x392546404783a6a8587914a51976862759047348296671123052310, (packedPaletteRows 3 0x46012a8105208)), (0x32466380458737a9685a94a39576759a180494185a3571122042160, (packedPaletteRows 3 0x1e010a8105402))] [exclude, exclude, color 0x68a765a941083762a657692439805743a29487514701142592860, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3625a9868729517a53694872a645a471960819836a7470123053120, (packedPaletteRows 2 0x2b0085220)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0xa3768992478068437550289a49a2157514a93865734061210531720 (packedPaletteRows 1 0x7408),
    share 0x4566077a3495187a49394806a847953281a61859a62072210132540 (packedPaletteRows 4 0xac204e011aa00b420),
    share 0x386931a14095357349678a798a6245a6789362578a4270122406510 (packedPaletteRows 2 0x22a00b420),
    share 0x75987a261043536709368438749a4a297516a125397931420612580 (packedPaletteRows 2 0x1b0815402),
    share 0x3167a28493645769275a83a689729504786368453a9570211301420 (packedPaletteRows 4 0x9c022508068103402),
    share 0x3884429a638a2586759a0496a725069a47185346978641123051320 (packedPaletteRows 1 0xf410),
    share 0x345863724a879a465303765957a983968207a49a564671211041230 (packedPaletteRows 1 0x13804),
    share 0x50347561a69232a485908a4378639586017aa279186863412107240 (packedPaletteRows 0 0x0),
    share 0x42559390346757586a8047937a8116a2845967981a2a73210142630 (packedPaletteRows 0 0x0),
    share 0x49520865387a9792656708a4371286751349154986a073210134520 (packedPaletteRows 2 0x274011804),
    share 0x7810969650784357375a9448275323a4168952938a1a91620412670 (packedPaletteRows 1 0x11a00),
    share 0x38624375261965a85a497219a7486439a185a578693470210153620 (packedPaletteRows 1 0x11a00),
    share 0x4a6858394a7783463794059452a1153769282a79158076210132640 (packedPaletteRows 2 0x2b4011840),
    share 0x23649170284a3837691a806597a865409a71a652874645132051230 (packedPaletteRows 0 0x0),
    share 0x895503268a74576aa7450874a165642739183a28146061320142350 (packedPaletteRows 0 0x0),
    share 0x4287076a9035386a96a457354a1885142907a721948641236051230 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2320_3200 : Classical.choose (branch_form_goal 1 4 [644, 2320, 3200]) :=
  from_hybrid_multiple_tree 1 4 [644, 2320, 3200] treecertify2320_3200 (by decide +kernel)

private def treecertify2320_4108 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x54863704a219768a387a295760495874a39258a1345092110251370, (packedPaletteRows 7 0x27000f400d300992034880e18110a0)) [(0x759489836a1324708875a306754a9726362a9831649062110251370, (packedPaletteRows 6 0x178009a00ac4024c02a240d0a0))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x584983a4492673201936707657528436795875683a4062110158320, (packedPaletteRows 6 0x2b4015880aa804cc0264055042)) [(0x7894530262494238a68a15670a748663754857a6314082110157320, (packedPaletteRows 6 0x228053240a9014c50261813042)), (0x7633592a498a6420194830675a7629a573685793684042110157320, (packedPaletteRows 4 0x8d0045202a1811042))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x5270838aa3593246496576058731394a467029a7624761811408250, (packedPaletteRows 6 0xb80158802a804d082a1415090)) [(0x25409896a52a72544172970568334a893840a968374971611a06250, (packedPaletteRows 3 0x2d08222415090))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x73996208521a859412a6857646357157a2988a27963680410437210, (packedPaletteRows 6 0xf8007420aa010c8816140b082)) [(0x42a125089819852384975567374a6176942869a3274750310346210, (packedPaletteRows 5 0x15c00191054809620550a0)), (0x50998256346a3081a2478a75345376389760873a926764112109240, (packedPaletteRows 4 0x6a4034c02a44150a0))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x90a3549764642857582a175680364893732a6979614a82110139250, (packedPaletteRows 5 0x7a000a804508224809120)) [(0x9438570286369a84a2641657903746357a3298839140421101a7260, (packedPaletteRows 4 0x5d002d0422440b120)), (0x53642658410829a789546706853439563a247981734a92110731250, (packedPaletteRows 3 0x4d08264801140))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x812a47037a3972485368267545893a3420a8285a463450611961270, (packedPaletteRows 4 0xad004e1006804b120)) [(0x7988a2a4213972845237657643657a3690a8a416853650115031270, (packedPaletteRows 5 0x134204a0124c0224405102)), (0x3524628a7a8972437485967531378aa930281359264980611061270, (packedPaletteRows 3 0x2f00134015300))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x9833760582261847a987569047194a49a36846a75930a1510435210, (packedPaletteRows 5 0x58408a0114902a4045140)) [(0x9538a4a2760291638396078541684a8234a92795a83a51715407210, (packedPaletteRows 3 0x1f00024809102))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0x5392a74027659896425605873a754332a4898136924a40116831250 (packedPaletteRows 4 0x4a8024881e240f102),
    shareMany (0x3046a547815278944a7698906358532a96702a31a64962113201780, (packedPaletteRows 4 0xad003e20170815420)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x30578496a1578062a348743969637a2374904615932962115201580, (packedPaletteRows 3 0x56202a420f202)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0x453982a751a934a8746605873746a56472593a15964078110631280 (packedPaletteRows 4 0x2d0016200a4405202),
    share 0x328a852451a7340956872609753a39866432989a384091710761250 (packedPaletteRows 2 0xb8009880),
    share 0x82475033697934a26758a67535a7862a6098a1695849a0411841270 (packedPaletteRows 4 0x3c4015400a8403402),
    share 0x809a94332117352876a758604a1896627a89689a743432510659210 (packedPaletteRows 1 0x1500),
    share 0x94a50673274981728966095733a58665a34858329a4a32110145270 (packedPaletteRows 1 0x11402),
    share 0x7a6545238a23012875a608753563973724693927864089110169250 (packedPaletteRows 3 0x26202a8215402),
    share 0x863997407454a126758a1687503958a7a30869a5834a52112039270 (packedPaletteRows 2 0xf4009840),
    share 0x86625984322a3967a837576541a4984530981752843350711401260 (packedPaletteRows 0 0x0),
    share 0x4a09a6796862739583a8567049a43850847971524a3572112401260 (packedPaletteRows 0 0x0),
    share 0x640a4939723281219745678033456920a4898512364397115805270 (packedPaletteRows 1 0xda00),
    share 0x934807958a65235a281657903865a424376879a6814362110149250 (packedPaletteRows 2 0x134015840),
    share 0x32476a815a42866753276850459a374823a92a15493099110371260 (packedPaletteRows 2 0x23100b840),
    share 0x83a592654a53063628140729a7849a645893794a816072110134520 (packedPaletteRows 0 0x0),
    share 0x84357a99a306476548142769a7a6486325989625813072110132540 (packedPaletteRows 0 0x0),
    share 0x63359a51547603483a690a487a8672698a527214896072110421530 (packedPaletteRows 0 0x0),
    share 0xa547994353840a7463830716a68a596a17956915728071220261430 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2320_4108 : Classical.choose (branch_form_goal 1 4 [644, 2320, 4108]) :=
  from_hybrid_multiple_tree 1 4 [644, 2320, 4108] treecertify2320_4108 (by decide +kernel)

private def treecertify2320_4114 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x97286593451a482035967076541a578676498231897083210421350, (packedPaletteRows 7 0x36802b0815240a8a0543012110d048)) [(0x506933247894782a3a872576048765414369824a916621215105370, (packedPaletteRows 6 0x27401588099045450222115088))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x752369740368a0596853107564a98247430786496a34a1212182350, (packedPaletteRows 7 0x2f001f10114205a044482262415108)) [(0x6a734829059a5073937610576478a564360589463a9591212142370, (packedPaletteRows 5 0x9a00aa805508226011120))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x76a06a244394586a37a950567489575937018447819951212102360, (packedPaletteRows 6 0x23100d42039101c482a20910a0)) [(0x79508a244364835937a6507864a68769370154453175a1212102380, (packedPaletteRows 5 0x11a006c024d40268415104))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x837a56203676938a987a506854587459430176a45710a1212142380, (packedPaletteRows 4 0x3a10250126440d120)) [(0x34aa980527786493938765680482a554231a799365a071210142380, (packedPaletteRows 3 0x2e011a880f240))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x39a8253a95468307768078546257417542936a6493a071210162380, (packedPaletteRows 7 0x57002340098409a0454c0224109140)) [(0x852974735109a28795606854781564146a327938946a63210421350, (packedPaletteRows 3 0x46011a8081140))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x8a543640799682579860785418692a9a3702641a3570632112a1380, (packedPaletteRows 5 0x9a007a102c8816240f104)) [(0x567988a0a3385939a65078641245977943015653461044212172380, (packedPaletteRows 5 0xdc00aa805488222411108)), (0x38aa2094564263578a3078541497a8493802651354a987211521370, (packedPaletteRows 3 0x4c01a240d108))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0x97684032a34582a739a815760452974114958aa5483086120156320 (packedPaletteRows 5 0xfc009c403d082a4411208),
    shareMany (0x7213876468035492865a39a074a796953087644987a641521051320, (packedPaletteRows 3 0x5620270085420)) [(0x71842638320a45893567a78024a976953078a497a43642511051320, (packedPaletteRows 2 0x2b0813804))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x4086154879567a31693a0498218a5473480a59259a8951322302710, (packedPaletteRows 2 0x2a480d208)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa510485462839136198065748924a529470581a8394956123702360, (packedPaletteRows 3 0x56801f1015804)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0x816252005a739682637a808754896a394702657a6349a4211541380 (packedPaletteRows 2 0x1f0815480),
    share 0x50866a38a33415727955870446921a7348926594568a71210246310 (packedPaletteRows 2 0x271001500),
    share 0x945a67338928968365208754a6581413a20769194a3577214201380 (packedPaletteRows 1 0x9c00),
    share 0x4816923768a3747398508654a641923954027847389955121201360 (packedPaletteRows 0 0x0),
    share 0x46839065811247a3651397560478a52997628494875073210248310 (packedPaletteRows 1 0xb880),
    share 0x39564280738a62756893257604a69492403a87735897812110a1360 (packedPaletteRows 2 0x174015840),
    share 0x38845066a50942375737a48942789172a9685369a8597121032a610 (packedPaletteRows 1 0xd880),
    share 0x569a02674335a23728658064a1758969a3057293754478211091380 (packedPaletteRows 0 0x0),
    share 0x865470336a419237956578044862959538726a98673071210248310 (packedPaletteRows 2 0x2b0813804),
    share 0x631973294816977a36868504a748128543a27685a63075210245310 (packedPaletteRows 2 0x274009840),
    share 0x29429178a708354278a2368095359a47a069784689a645131051230 (packedPaletteRows 0 0x0),
    share 0x4605958389342578a12076845a36796274095816a47871231206130 (packedPaletteRows 0 0x0),
    share 0x495a6091147832983a556804a612758635a274a4869083210246310 (packedPaletteRows 0 0x0),
    share 0x086a7456194538732515870452489787942a617693a943210126350 (packedPaletteRows 0 0x0),
    share 0x075739a24369852381685704896a327809a5645a641a61321407120 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2320_4114 : Classical.choose (branch_form_goal 1 4 [644, 2320, 4114]) :=
  from_hybrid_multiple_tree 1 4 [644, 2320, 4114] treecertify2320_4114 (by decide +kernel)

private def treecertify2320_4116 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x5413876982a65403935179268427a84992476586295641031052130, (packedPaletteRows 5 0x1548079801c822a24110a0)) [(0x84a32524a3850a64639856879a17639869732517963972011501240, (packedPaletteRows 4 0x4e002508128115088)), (0x52883317467a950874a9354a36936824964785a2698641021052130, (packedPaletteRows 3 0x5488264115108))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x5274979282163a80341a7a697585468564929683452641013052310, (packedPaletteRows 6 0x2b100f300a8903c40a21415082)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x8a493625a5270a43537898479679138561784a78963391012601250, (packedPaletteRows 6 0x138005840aa80550812280d108)) [(0x29a4664557370a295238a5768978934593714a6894aa41012106250, (packedPaletteRows 4 0x3c20450222240d108))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0x407298253996380236478a36795634846a1768795147a1510145230 (packedPaletteRows 6 0xb401530029101480aa2415102),
    shareMany (0x784a2625369a0347389569871743856a72492178a63385011901250, (packedPaletteRows 6 0x138013840a980248212280d108)) [(0xa98766254a230a474895938a87436526793a3128967495011301250, (packedPaletteRows 3 0x3e80268103402))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x5a379624a87085275935369a84137661738919a8527984012601240, (packedPaletteRows 6 0xf8015500aa0434480e210d102)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x31985a67244a72305834a3a89695473882967a67954642011051230, (packedPaletteRows 4 0x7c405610068113208)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x78948455a1a1073435162a98677a955672a82368794941023208310, (packedPaletteRows 3 0x362012440d202)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x32958376a44609857695a8347845311a678986397a1951022102640, (packedPaletteRows 5 0x158804c2015020a804b202)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0x4670945839a074126873a654a843515a68393587169562712109240 (packedPaletteRows 5 0x13a008c404d201a8107202),
    share 0x483554676237092869481584671673a48a7125795a39a2013105240 (packedPaletteRows 1 0x11408),
    share 0x7135967294429a808a92558764846587536a524a873643011031290 (packedPaletteRows 3 0x56202a8403402),
    share 0x96a354736218092a79595768a8639523671475a8143872018103290 (packedPaletteRows 3 0x262012a00d402),
    share 0x86564275a770547a4834a836195368386a273189267a42011301250 (packedPaletteRows 2 0x271013408),
    share 0x519227632345904597aa697387a416786a25961a284643014051230 (packedPaletteRows 0 0x0),
    share 0x8a29604a39412a86547a88150696832545971a65437071320319420 (packedPaletteRows 0 0x0),
    share 0x3a82a237892905645398a513866453169a27987521a051470417230 (packedPaletteRows 1 0xd880),
    share 0x673a45618493052a795987465a4367537618a698315792012108240 (packedPaletteRows 1 0x11880),
    share 0x877252626a9045a8491384a569138746782594a87264a1019506210 (packedPaletteRows 2 0xf4007880),
    share 0x5289654816302a24786637454763584875393a59478739012109260 (packedPaletteRows 1 0x15a00),
    share 0x35675548097346a427930a85168375206a399148326462711901250 (packedPaletteRows 0 0x0),
    share 0x9324486a5407a665871758495a31296295a886a5931071320132640 (packedPaletteRows 0 0x0),
    share 0x0345976554a709691826a817218a366458a9a893624871320243510 (packedPaletteRows 0 0x0),
    share 0x24693853436a7035489a8716a875696745a1716a489571022012430 (packedPaletteRows 0 0x0),
    share 0x2595684643780262973075a178a3916a4985591a768071320315620 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2320_4116 : Classical.choose (branch_form_goal 1 4 [644, 2320, 4116]) :=
  from_hybrid_multiple_tree 1 4 [644, 2320, 4116] treecertify2320_4116 (by decide +kernel)

private def treecertify2320_4132 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    share 0x603875243945796163859806374953784a705656984782112104230 (packedPaletteRows 8 0xad0056202a6015210a90454422a1215088),
    shareMany (0xa53473a28219230471637085648a598645979458a73041210978210, (packedPaletteRows 6 0x17800da006c403480a6204d082)) [(0x57aa7623341948026179805764369565439a9825673431210985210, (packedPaletteRows 4 0xa0854c02a4215202))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3468a625528732465694a7381743a8507a96a138756780211901240, (packedPaletteRows 5 0x9c009c405440961113082)) [(0x79a38425653257688a9769a31763944073855128497830211401260, (packedPaletteRows 5 0x13c006c401c80aa2115102))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x974326256a5a60493a98087534a543713078a916829184211907250, (packedPaletteRows 5 0xfc005c20450422410d108)) [(0x75a0262569a906456a989487351843a743780619826834211701250, (packedPaletteRows 4 0x5e002d022a2807108))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x547329583a0a6728357670695489a36934878246713681210149250, (packedPaletteRows 6 0x138015840a9085480822813102)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x74203a74652a8954a697076596a3179360846952a14543112103270, (packedPaletteRows 7 0x468022881130089044480a22111102)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x367044259a5026189454783698137a8579047368249861213907210, (packedPaletteRows 6 0x2b400d408a98054842a4055102)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x308755a67452349823498a036549675147309a691a7962112107250, (packedPaletteRows 3 0x56202a8211210)) [(0x35678a46590246812a988053744835a9437a967943a972112105280, (packedPaletteRows 2 0x2480f208))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x795637a543a60849643804572989a59a536732796188a2112107340, (packedPaletteRows 3 0x2620128201210)) [(0x56297a83684a3079736104572996483041651543a68742a12105390, (packedPaletteRows 3 0x4e80171011480))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0x376083949552318a235068746457a97a609329456a39a8112106280 (packedPaletteRows 3 0x26201e900f402),
    share 0x4797526a2586a041839606593464a387a072853879a382114105260 (packedPaletteRows 2 0x27800f410),
    share 0x285743aa9438a20175927086549834a627955246793036110156280 (packedPaletteRows 2 0x271011480),
    shareMany (0x23845476a5890623a598947346a315376a89723891aa60112104250, (packedPaletteRows 1 0x13840)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0x386764a782a395965a508674a753965a82942597413940113108260 (packedPaletteRows 3 0x2540228111402),
    share 0x8297032453869168396597049a176457628371528a3044110357290 (packedPaletteRows 2 0x2b1015408),
    share 0x7506465634893a21789590375a5893a749708678946382112106250 (packedPaletteRows 0 0x0),
    share 0x935207a352478691618a6587047583843a967a469238a1210945210 (packedPaletteRows 1 0x9840),
    share 0x3997564a658570212a9883956a5374a8736923689a7740112106250 (packedPaletteRows 2 0xf4011840),
    share 0x5a07264a633654259145a80374935a4078911738926399612107250 (packedPaletteRows 1 0x11a00),
    share 0xa4490327385a7676a85679047a89145942869856a13862110159270 (packedPaletteRows 1 0x7840),
    share 0x2573a3a8573829a572876504a4937162549849286a3086110146270 (packedPaletteRows 0 0x0),
    share 0x83456095465a372789792304378a146a5982946781a072110126530 (packedPaletteRows 0 0x0),
    share 0x4365907a1453689a45a7840638429a625931569a172072710132540 (packedPaletteRows 0 0x0),
    share 0x9340a854648593587aa7960452461a6152891a38972072310621340 (packedPaletteRows 0 0x0),
    share 0x65853543237409987290a763367a18681a527419a58071420261430 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2320_4132 : Classical.choose (branch_form_goal 1 4 [644, 2320, 4132]) :=
  from_hybrid_multiple_tree 1 4 [644, 2320, 4132] treecertify2320_4132 (by decide +kernel)

private def treecertify2320_4144 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x3754763002668943a89405878165925942036793a54941211275380, (packedPaletteRows 6 0x2b4015880ac022482222115088)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x7546a3249233890498a107568759a29a5384a637854081210167320, (packedPaletteRows 7 0x27001b400f88049803482222113082)) [(0x7166998042352a38487a05765a246939a587a5369748a0211751320, (packedPaletteRows 5 0x98803a400d02068047202))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x4793750a6532a489687a56808297a82471368493167061210123450, (packedPaletteRows 6 0x278007a004c405601166013202)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x64889704a1123769a3975680961845539a4672752a4073210258310, (packedPaletteRows 5 0x9c005c0254821e2115104)) [(0x94872809a2653a24a3465680165a97a693817478614043210179320, (packedPaletteRows 5 0xfa005c202c8222210b104))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x79435a272a6a32047a89068554978364957a5193684491210851320, (packedPaletteRows 4 0x6c204601022815102)) [(0x58443a929336290767850685786a681349759a17684071210541320, (packedPaletteRows 3 0x54c02a208f102))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x5436287345924095a307867a8295978436513695784081210167320, (packedPaletteRows 6 0x1b40158044a0434822a4053104)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x40782547a65827a18694958034a29661a795483954a951233103720, (packedPaletteRows 4 0xac403601028095208)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x89403895233a2479584a07657125485a0389a753864496211601320, (packedPaletteRows 3 0xd02268055202)) [(0x801578446a237a9169735670691a845462877386254943120258310, (packedPaletteRows 3 0x55202a480b208))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x45765638630348a29a7119768759790516822a14975911324205430, (packedPaletteRows 5 0x11880ac02550082480d202)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x92104588537492a57406784621a576940358a839614583121706320, (packedPaletteRows 4 0x9c4036011a8115202)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0x53947436a20682a9a69408758692149718356a56374481210751320 (packedPaletteRows 2 0xf8015880),
    share 0xa6234768630412a9a451087589465748396279a3584981210527310 (packedPaletteRows 4 0xac402e010e900d402),
    share 0x759334a4215803348a086797625464a92758a675894081210276310 (packedPaletteRows 1 0xd804),
    share 0x57672491824a06368a0875984621185439676a578940a3210957320 (packedPaletteRows 2 0x131015402),
    share 0x398252a6a8073984436760954a693278046a35435a7961211501820 (packedPaletteRows 1 0x15880),
    share 0xa44853065937a168798156701872a46a24858657294790213245310 (packedPaletteRows 2 0x2b4007840),
    share 0x52366320a473a89294a6857097569850476a8675314a41211085320 (packedPaletteRows 2 0x1f0813804),
    share 0x768340959441869a617580a165299253a467687a324083210275310 (packedPaletteRows 1 0xb880),
    share 0x857340221429677459658069874a5948367198631540732101a8320 (packedPaletteRows 2 0x2b4015804),
    share 0x7889aa39143682a37157605142799243768a37598a4066210245310 (packedPaletteRows 2 0x2b1009840),
    share 0xa74860a3287a1359971a567053986442658a8659124051230248130 (packedPaletteRows 0 0x0),
    share 0x763a0a2a9296481894850754967297580a638371654681231053120 (packedPaletteRows 0 0x0),
    share 0x17a576250943a2a49607858215765a9387646398174963210841320 (packedPaletteRows 0 0x0),
    share 0x4361479a0a728126980865987526569a3174a637594871320534120 (packedPaletteRows 0 0x0),
    share 0x8749a564652913348a8570a637980a75496275268a4941231027130 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2320_4144 : Classical.choose (branch_form_goal 1 4 [644, 2320, 4144]) :=
  from_hybrid_multiple_tree 1 4 [644, 2320, 4144] treecertify2320_4144 (by decide +kernel)

private def treecertify2320_4162 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x89246539749706868725708953638405143967a1764341212501280, (packedPaletteRows 7 0x56802b0095300491054842a2415104)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0x45802a256aa93476398507641743857546028a18745873211601230 (packedPaletteRows 6 0x27009530099105448262113104),
    shareMany (0x5093842747a4156328960a8561a38972860a45a6957861219507210, (packedPaletteRows 6 0xf400f80449801c842a4109108)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0x571372942863479846a3a586079654a88a59429a672640131052130 (packedPaletteRows 3 0x16201e8107208),
    share 0x40978a553675938376418402658394623708912a673962114102750 (packedPaletteRows 2 0x171015804),
    shareMany (0x30869375425624794185069747583a72490631a3694962118108250, (packedPaletteRows 5 0x15a00ac403e012a420d208)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0x3584075492a674369827709583498582139467a6814a71210361250 (packedPaletteRows 3 0x2f0027100b420),
    share 0x3867412283546395a9877a8372356a9206745898752640191502130 (packedPaletteRows 2 0x2b0095420),
    share 0x90636273547105838785463947839658a49601859177a1212904230 (packedPaletteRows 1 0x15404),
    share 0x23578692a9274a64957098639184758342075a735a4540111a38290 (packedPaletteRows 4 0x6c4046010e8109404),
    share 0x429685a59483041185626780533a498732a49193764750217139280 (packedPaletteRows 1 0x15880),
    share 0x8226435754a037298461670983a86903926a5169a34395118105270 (packedPaletteRows 1 0xf880),
    share 0x8932756472370491698345675473186532149a85963940218105270 (packedPaletteRows 3 0x56802b100d804),
    share 0x7534526426a017528383096797a318038495a6489a5681217904210 (packedPaletteRows 0 0x0),
    share 0x63372545a986271583580679a69385982706a4729a4894111a04250 (packedPaletteRows 1 0xda00),
    share 0x51389a28695a4764130a6785842763475608297a894642131052130 (packedPaletteRows 1 0x15880),
    share 0x6374509452643a89864a872603a958175791a3a8275072110132460 (packedPaletteRows 0 0x0),
    share 0x098362a4562973745a58093645683a783402a1a9384972115108260 (packedPaletteRows 0 0x0),
    share 0x077a88659804249a23564a3831567a6a43750926547942111306280 (packedPaletteRows 0 0x0),
    share 0x8a6a5038794854731273960835697a59603a424739a951221246180 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2320_4162 : Classical.choose (branch_form_goal 1 4 [644, 2320, 4162]) :=
  from_hybrid_multiple_tree 1 4 [644, 2320, 4162] treecertify2320_4162 (by decide +kernel)

private def treecertify2320_4164 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    share 0x75643978a2946058a724605873a3167881569482a34051210931270 (packedPaletteRows 7 0x1e8016840740849805482262413108),
    shareMany (0x87345a504a62183319285069746a3479468524765a36a1012875210, (packedPaletteRows 4 0x7a101c882a2413102)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0x59328824682a057713650764175349a59286649a215a43411608230 (packedPaletteRows 5 0x13c009a103c48222111102),
    shareMany (0x2a31852676953411a99073856843575473693758924748012906210, (packedPaletteRows 6 0x2b8015500aa0855022a8043208)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0x34756976a3450a786a490284357a43188063758356a952112102640 (packedPaletteRows 3 0x56202a8115220),
    shareMany (0x5047834a3229056652788a59748974976a0591385a6472311601320, (packedPaletteRows 3 0x562006804f202)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0x34759386a8290a56a40579488a4976807965726518a962112107240 (packedPaletteRows 4 0x4e001e800f1015408),
    share 0x5a497503a682541287a4608573916873376194928a4471012396250 (packedPaletteRows 3 0x45082a8215408),
    share 0x5468827397394a12154870965359a87a598398a35246a1012307210 (packedPaletteRows 2 0x138009480),
    share 0x8695527937738451538286a44a9381406795a129463360211409280 (packedPaletteRows 3 0x3d201a840d408),
    share 0x43a5260a39713a429870865454671868479a6548723891012756210 (packedPaletteRows 3 0x1d40269007408),
    share 0x96438573694324596a708653a169472a579312579a43a2011701260 (packedPaletteRows 1 0xb880),
    share 0x5a7925643962a4767485860a39a41385807a5659687371912801240 (packedPaletteRows 1 0x9880),
    share 0x79360679423a94885a276785044a67a453985829a13451211036270 (packedPaletteRows 0 0x0),
    share 0x85a4426561a735476283076a6473893a74812319a84379019801260 (packedPaletteRows 0 0x0),
    share 0x97a654235a3196789143098618736a267359693825a7a2014504210 (packedPaletteRows 1 0x11880),
    share 0x328a54679032a4859676085315734843719a2798314a69612107250 (packedPaletteRows 1 0x11a00),
    share 0x8732945aa9542a583758706491453743a29814a7983792011081250 (packedPaletteRows 2 0xf400d880),
    share 0x93758a264736a3845942809aa1975264375815a9387572011041320 (packedPaletteRows 0 0x0),
    share 0x13974854468a3327567a302968539769845245a6798572011021430 (packedPaletteRows 0 0x0),
    share 0x7554383645967631a449a0172748a36a958192675a3371022012540 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2320_4164 : Classical.choose (branch_form_goal 1 4 [644, 2320, 4164]) :=
  from_hybrid_multiple_tree 1 4 [644, 2320, 4164] treecertify2320_4164 (by decide +kernel)

private def treecertify2320_4168 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x459079a2812340a84157706953638436247a8979684652115839210, (packedPaletteRows 4 0xad001e012aa015210)) [(0x86994a327862a0351876705983436a3a587269a6954032110759210, (packedPaletteRows 3 0x2680122409104))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x5a62784a31879327912a586336783926087a98356a46a0115095210, (packedPaletteRows 5 0x5a004c022540124405202)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x5a40978a758923076960897467533620a85991528638a2111365270, (packedPaletteRows 8 0x4e001e012a821540249802480922089102)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x30857a46a943985418928704266a78724605a9567a9962111207580, (packedPaletteRows 3 0x1e800f1007804)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x95275a6371398404613a0428758a7683a765873925a642114052310, (packedPaletteRows 2 0x274013880)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0x86253890135a748165a419075a343a709486798a623942162073210 (packedPaletteRows 3 0x2504164209202),
    share 0x738aa23061940826a14980975397649470326a57364432118657210 (packedPaletteRows 1 0xb804),
    share 0x4278a959352604a3a42704794736098736a551a6293766111305240 (packedPaletteRows 1 0x5404),
    share 0x972438543584072a968097646849069238575176893672111305240 (packedPaletteRows 2 0x2b1015804),
    share 0x635a7a71943202a158509684876404985673728a563984112637210 (packedPaletteRows 2 0xf8007420),
    share 0xa738432641264057216a50987346a325a83467a5294038110578210 (packedPaletteRows 2 0x1b1013804),
    share 0xa4476701352a1489862456870319565867948253a74760312395210 (packedPaletteRows 1 0x15a00),
    share 0x294882393154a7038146678a6798063a97457a96432645112052310 (packedPaletteRows 1 0x15880),
    share 0x83475981586132a16307695469a46943078595a4683342712079210 (packedPaletteRows 1 0x15804),
    share 0x239a692765302365a1706984a485a98472535287643044110739210 (packedPaletteRows 0 0x0),
    share 0x573844a1386978317994760595680953468776a8352642112052310 (packedPaletteRows 1 0x15880),
    share 0x8375906562459a84783a64a309627198157a1a45972072310142530 (packedPaletteRows 0 0x0),
    share 0x53a5304764389489759a680327a3846251796985172072110162530 (packedPaletteRows 0 0x0),
    share 0x036285a44a376314928509276a53759406384893756962111708420 (packedPaletteRows 0 0x0),
    share 0xa590313a47689562a843860987648615247a69147a2072310421530 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2320_4168 : Classical.choose (branch_form_goal 1 4 [644, 2320, 4168]) :=
  from_hybrid_multiple_tree 1 4 [644, 2320, 4168] treecertify2320_4168 (by decide +kernel)

private def treecertify2320_4176 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x3455a72673917482a18983679783a6a80534916492a841012905270, (packedPaletteRows 5 0xd8044a0434c0164115104)) [(0x563144269168975a5287a846795364870524914a937982013701260, (packedPaletteRows 3 0x1f002a2407108))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x5844760527812a32a17656836834a328647539a2574761010345210, (packedPaletteRows 9 0x13a009c02450822805330099104c4826208d102)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x8a4924269531478819687319a3456705249873586943a2013706210, (packedPaletteRows 6 0x1b0095500aa02550096404b104)) [(0x293196244165879a5947a378a3614705268937285a9a88013604210, (packedPaletteRows 2 0x16208d102))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x32a5984651751a389754769a76a9844607918348a63981022302150, (packedPaletteRows 4 0xae0026010a810b208)) [(0x31a469768453a89865a28359758432520643a979a64942011201680, (packedPaletteRows 3 0x5700068109220))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x9362306781478528a129576418574959378662985a3574010436210, (packedPaletteRows 5 0x5a00ac401d080e8115208)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x369953718aa435771a65246871984708635a856a327562012809310, (packedPaletteRows 4 0x4c0255202a4413202)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0x327540a4681498aa8296577625936854791a837915a951020176420 (packedPaletteRows 3 0x1e800f1007804),
    share 0x61a942778459362a3589645787a361340572895938a532011804260 (packedPaletteRows 2 0x1f1003420),
    share 0xa46750a932916388a5615873975a357942687892654681010347210 (packedPaletteRows 5 0x9c00ac4056010a9009420),
    share 0x67845279237456a196a6844683713a04279515a8497a52011908260 (packedPaletteRows 3 0x4700271007804),
    share 0x8976019253184519735874467a89a48972657a546233a2010456210 (packedPaletteRows 2 0x1a8113402),
    share 0x67854577844902113285a964a643985286a90169a78932313106240 (packedPaletteRows 0 0x0),
    share 0x839242559657a627a6839375687314a792452519438371018401260 (packedPaletteRows 0 0x0),
    share 0x76a59086234a7588726986453456582394a7459a127031310471260 (packedPaletteRows 2 0x2b4005880),
    share 0x590a4751466842539aa83474638a820631596598217382917107240 (packedPaletteRows 1 0x15a00),
    share 0x3492627786a51a149296438713647504268a2a58937465013807210 (packedPaletteRows 1 0x13a00),
    share 0x39184546687539158a498765a371870693a44a679237a2012304210 (packedPaletteRows 1 0xb880),
    share 0x43566087465193aa83729a35351487a56942274a581871020214630 (packedPaletteRows 0 0x0),
    share 0xa3966074514894731881755689238453296a2954a73371020256410 (packedPaletteRows 0 0x0),
    share 0x8376564560a424a39898a65768919543821a214a395071320215460 (packedPaletteRows 0 0x0),
    share 0x86a74654491077a562093443a892236589179573a68071520213640 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2320_4176 : Classical.choose (branch_form_goal 1 4 [644, 2320, 4176]) :=
  from_hybrid_multiple_tree 1 4 [644, 2320, 4176] treecertify2320_4176 (by decide +kernel)

private def treecertify2320_4226 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x473a29565394802526496078539836418a6197697a48a2110137250, (packedPaletteRows 6 0x1f8009a000a0854882a4215208)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0x8327489756970a449356045827a6919507316868359562112108340 (packedPaletteRows 5 0x7c00ad0056012a4415210),
    shareMany (0x30475788256923789585034643159a62190378a3689972114601250, (packedPaletteRows 4 0xad0056012a420f208)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0x3872aa96584325274860897373564994621a5896854450110136270 (packedPaletteRows 2 0xb4007804),
    share 0x69a980246327a45a845175890346891327896a36914485210136250 (packedPaletteRows 1 0x1500),
    share 0x479652773280a49a6984a8376583a78a16539483964930112401270 (packedPaletteRows 1 0x5840),
    share 0x5a3864746765a29985309a864853718275014924937972113104260 (packedPaletteRows 5 0x15c00aa8005042a8115404),
    share 0x972745664530a589a7608973a9475838a91456638940a2110136270 (packedPaletteRows 2 0xf0091420),
    share 0x983a08662a5844769a758903341a57a714326927694062110971280 (packedPaletteRows 4 0x5c024508168211408),
    share 0x8937920435372696854775680341876a58429369384a60211451270 (packedPaletteRows 0 0x0),
    share 0x72953a743834a275946867890369a506849257538644912110512a0 (packedPaletteRows 1 0x11840),
    share 0x2987574384a592134a856a391a53969436018723984a60712107250 (packedPaletteRows 1 0x11a00),
    share 0x7a036579384052aa97a986355693879674130a46897382112106250 (packedPaletteRows 1 0x9840),
    share 0x985a45753482626489370495649371839671a523956a70112103240 (packedPaletteRows 0 0x0),
    share 0x374a22376435a285a78679039a17486819245326394540110961270 (packedPaletteRows 1 0x15a00),
    share 0x1385a74643459609675302687a6a385280a43792385572711021460 (packedPaletteRows 0 0x0),
    share 0x53a570968438a2a1596971048146799463785a76a28071320246310 (packedPaletteRows 0 0x0),
    share 0x63504628496a575a844a37093497819572318a85972072110132540 (packedPaletteRows 0 0x0),
    share 0x3597163834605564a87081934a739264987251896a4071220241630 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2320_4226 : Classical.choose (branch_form_goal 1 4 [644, 2320, 4226]) :=
  from_hybrid_multiple_tree 1 4 [644, 2320, 4226] treecertify2320_4226 (by decide +kernel)

private def treecertify2320_4232 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x35764989802416a4175682357aa938763498056a359982112073410, (packedPaletteRows 3 0x2f002b008d210)) [(0x309767a465a2039482678a437548566214830a51a46952115301270, (packedPaletteRows 3 0x3e802b0815410))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0x78534a5640a7862532876078549a433641989267a13482110139250 (packedPaletteRows 3 0x5610228053202),
    shareMany (0x3097468835219a6514870a43a6436a43072848a5276962115208510, (packedPaletteRows 4 0x3d002e102b0095202)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0x42a377228865a758948069733984a91432575916724950110431280 (packedPaletteRows 4 0x3d0036011a4207202),
    share 0x842639aa50769829a458708953756a5312476887634652110341290 (packedPaletteRows 2 0x138015420),
    share 0x9176a07233a296748a95685398548543027a5a32984730611541260 (packedPaletteRows 3 0x46010a8803402),
    share 0x6494386a503a129173709854685752798a64825a743952110346210 (packedPaletteRows 1 0x15440),
    share 0x982a2a6746143a613570985437594570896a5947623640112597210 (packedPaletteRows 5 0x11c003c024540228411402),
    share 0x694379a0214878516370985435a64589326752846a3382110659210 (packedPaletteRows 2 0x2b0093402),
    share 0x58944a36283957a276956589036a540a32647876324371711081290 (packedPaletteRows 2 0x27400b804),
    share 0x6537a20a7429653289367658043a6838a1979a87513840112197260 (packedPaletteRows 0 0x0),
    share 0x46a22a6749a780379542465a5734582713966398a27890110156240 (packedPaletteRows 2 0xf400b804),
    share 0x973a46954641823138785904365a835097645948673a62112075210 (packedPaletteRows 1 0x11804),
    share 0x8349a5067a324248656859739a7897641a055279a64740112139280 (packedPaletteRows 0 0x0),
    share 0x73563824a7286a64756579038a53394a12878a92754059110149260 (packedPaletteRows 1 0x9840),
    share 0xa4954926883047553a87327a6468a975a1937536218072110132540 (packedPaletteRows 0 0x0),
    share 0x93653676758095842a4093a74a53741a69288a19275072110241630 (packedPaletteRows 0 0x0),
    share 0x5347a6a34960896385708954472a85261739685927a072110132640 (packedPaletteRows 0 0x0),
    share 0x859a36913460aa69514078538a27645897215746289072310142630 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2320_4232 : Classical.choose (branch_form_goal 1 4 [644, 2320, 4232]) :=
  from_hybrid_multiple_tree 1 4 [644, 2320, 4232] treecertify2320_4232 (by decide +kernel)

private def treecertify2320_4240 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x387566754a134086524a935191a572742893a6a9267281021037450, (packedPaletteRows 5 0x158404c024508228109240)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x5177268643a2490486379a858597168a79649314857640213051320, (packedPaletteRows 2 0x174007840)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x53971798a235649824a64587682a4a18059798a3471641023051320, (packedPaletteRows 5 0xfa00ac021d080a4815202)) [(0x74356688735270a89a52a26451649417865a18435976a2013041320, (packedPaletteRows 2 0x270095220))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x32946674171a80953685348415a65a78496363a4759a81022032710, (packedPaletteRows 6 0x27800f8405c0215020a8053208)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x81694a3a7328978293567434786a4732058929a7843a96011041260, (packedPaletteRows 5 0xba001a040d0096410b202)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0x465784527093a259837a08641a43975a2946781a685782311901230 (packedPaletteRows 4 0x6e0056011aa00d408),
    share 0x85244a579398274279856854138a953206741479a63736011061280 (packedPaletteRows 3 0x56012aa00b402),
    share 0x25638a4a7a8452189608654163579536047862a5894741312903210 (packedPaletteRows 1 0x13804),
    share 0x594667578a5242618908641a7369a91483757249135480312307260 (packedPaletteRows 0 0x0),
    share 0x82730497a8243a492858633168599263057a137a254455011a71280 (packedPaletteRows 2 0x27008d404),
    share 0x8607478a1a2356965128860479a35113054a7839785592312407260 (packedPaletteRows 0 0x0),
    share 0x93488475aa42169213967605189375653a8456a2874670312508210 (packedPaletteRows 1 0x15840),
    share 0x742368923392476a96377854754a95a4026346a29835610110a1270 (packedPaletteRows 1 0x11804),
    share 0x5849792643a58015470796a73684842563a16318574071210632590 (packedPaletteRows 2 0x274007840),
    share 0x97147656130242a39708658463a70584167962785944a5312908230 (packedPaletteRows 0 0x0),
    share 0x387569a5794a846237496581a76216590a74978413a642013051320 (packedPaletteRows 0 0x0),
    share 0xa913927a148593623a4978a5346a876807417856429645012051230 (packedPaletteRows 0 0x0),
    share 0x439586762940a5a2980674a8317274536189678a159071320143520 (packedPaletteRows 0 0x0),
    share 0x2381765549837675a98a644a69817546089396453a7371022042510 (packedPaletteRows 0 0x0),
    share 0x348676503a1545381a068468a427254a97134759123971720236580 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2320_4240 : Classical.choose (branch_form_goal 1 4 [644, 2320, 4240]) :=
  from_hybrid_multiple_tree 1 4 [644, 2320, 4240] treecertify2320_4240 (by decide +kernel)

private def treecertify2320_4256 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x35a7493570821566a884693541963a673a940585a47962112047210, (packedPaletteRows 3 0x570022420f208)) [(0x357786462049283a93830a7548679562091743437a6952115106280, (packedPaletteRows 3 0x56802b0095208))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0x612599a35487320a8770685483759aa863949624713370211469250 (packedPaletteRows 3 0x2e80130803408),
    shareMany (0x7594568a73480a5374046829a947630798518239617982112106340, (packedPaletteRows 4 0x6c022d00aa4215202)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0x948a2206a5142958806974651a3923690a5457964830a3118356210 (packedPaletteRows 7 0x27001f400f8047a0154841e4115202),
    share 0x9a655278302584a93837096561a359870632a4896747a2411401250 (packedPaletteRows 3 0x4e012aa003408),
    share 0x5723962a4063781183609854a594348a257689645a3481210579210 (packedPaletteRows 2 0x1f800f402),
    share 0x9a38627563a064772949857943151285947a5198a23470813501260 (packedPaletteRows 2 0xb0085500),
    share 0x247a7696882a3a38608954896374a93416759572a63340112107280 (packedPaletteRows 1 0x9402),
    share 0x8076a24a325766a2658904437689298413755928743749110138260 (packedPaletteRows 2 0xf0807408),
    share 0x53a6475786a09235898405767643a504a687917861a982112104250 (packedPaletteRows 0 0x0),
    share 0x32499805486a273975675904168a74739a857162853580211361240 (packedPaletteRows 1 0x9a00),
    share 0x643807453926a5151a78590468a789a237645279843431210968210 (packedPaletteRows 0 0x0),
    share 0x2a3575463647a28679859a8463751396054a5298a13a90412103270 (packedPaletteRows 0 0x0),
    share 0x488956a647642a2367598435178aa512380472485139a0117305260 (packedPaletteRows 0 0x0),
    share 0x3a75965493a826255769046837a5a7261389294a763940110137250 (packedPaletteRows 1 0x11a00),
    share 0x133567868749a3062a0573295a6971405768a294568972411028430 (packedPaletteRows 0 0x0),
    share 0x83a554665a204947308176629a78746831954731a65071220135420 (packedPaletteRows 0 0x0),
    share 0xa362968840a5796a4789355473a995671428754826a072110142630 (packedPaletteRows 0 0x0),
    share 0x4560769537648a8973a2069628418452a793a835794072110132560 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2320_4256 : Classical.choose (branch_form_goal 1 4 [644, 2320, 4256]) :=
  from_hybrid_multiple_tree 1 4 [644, 2320, 4256] treecertify2320_4256 (by decide +kernel)

private def treecertify2320_4288 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    share 0x37285377546354918a6894a791643756491308a4183182012062570 (packedPaletteRows 3 0x56802b0095208),
    share 0x4753862713450824565069731a73582367846817394069210941250 (packedPaletteRows 5 0x15a00aa0454882a4215202),
    shareMany (0x8451369a397039a541026948174a740a83593945867a72512802310, (packedPaletteRows 2 0x1b008d210)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x349646765825aa1307389581a5735a3809647893a64952112047210, (packedPaletteRows 2 0x2b008d208)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0x658593aa73a40a49567089538936173412986a27384091210681250 (packedPaletteRows 3 0x260112840b408),
    share 0x9768354395162a276150987447534780956a2a587436410123a8210 (packedPaletteRows 1 0x11404),
    share 0x38a942754895675483674917839a970532866129873a60211301240 (packedPaletteRows 1 0xb420),
    share 0x289592764a6205686089747163a543a81259579a183081310359260 (packedPaletteRows 3 0x2601228115404),
    share 0x268933a7234a9657708954345816541a036915a24934a0812761280 (packedPaletteRows 4 0x6e002e0126840d402),
    share 0x859a426369a0524785035a8657439132074a9829467a41711803250 (packedPaletteRows 1 0xd804),
    share 0x348246963893268a525068741a4356504398a1784537920115a1260 (packedPaletteRows 0 0x0),
    share 0x534637a76a8958952a65890479560928467a7426813981211047250 (packedPaletteRows 1 0x9a00),
    share 0x579664738958226495a7681a53648435019772389144a0a12103260 (packedPaletteRows 1 0x11804),
    share 0x5a9860a3442137288609743749187698035a2864753471a12359210 (packedPaletteRows 1 0xba00),
    share 0xa99536a786a6289506795415a64354720a898125793734211081260 (packedPaletteRows 0 0x0),
    share 0x139585a6448367649342657aa984727398053a27859572011021340 (packedPaletteRows 0 0x0),
    share 0x134576246a2973853a6972685a79754986038946a35572011031420 (packedPaletteRows 0 0x0),
    share 0x855376549624a38768a9721429839370854a7146a53372011041520 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2320_4288 : Classical.choose (branch_form_goal 1 4 [644, 2320, 4288]) :=
  from_hybrid_multiple_tree 1 4 [644, 2320, 4288] treecertify2320_4288 (by decide +kernel)

private def treecertify2320_4354 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    share 0x30a887653542967493a88509367548791405a6451a7971212601280 (packedPaletteRows 3 0x57001b1007804),
    share 0x2396648140a23894782a107978a93597a045615976a645132051230 (packedPaletteRows 4 0x8c4056100e8415404),
    share 0x3075a968952103424a84a76545871a7485960364583961212307210 (packedPaletteRows 2 0xf1015804),
    share 0x3427a5a654839796415647a397384115097a863a869680212105240 (packedPaletteRows 2 0xf1007804),
    share 0x348564769128a7362935936a07457816795143a3495580212104260 (packedPaletteRows 0 0x0),
    share 0x38545a7a30697844a398840925832a620457397953a951211201780 (packedPaletteRows 1 0xf880),
    share 0x36473965128504a74689137a89a726517a924385439940128201560 (packedPaletteRows 1 0x7a00),
    share 0x35646a58a02379157384965a4738967a834605987a3971212048210 (packedPaletteRows 2 0x1b4015804),
    share 0x3659a464928737865205789a84397a4a7603253a564951211204680 (packedPaletteRows 1 0x15804),
    share 0x36858976253787463947069519462a9435082717348580211241360 (packedPaletteRows 2 0x2b4013804),
    share 0x2a6574763541092942a80975a685a34606874963a78473121803120 (packedPaletteRows 0 0x0),
    share 0x24471a65760947a9610859a38514325a07386996a74981322305710 (packedPaletteRows 0 0x0),
    share 0x177a3840956a2529474958369837a482697a05a4687643211051230 (packedPaletteRows 0 0x0),
    share 0x38275144905677a652068a1987a462659a8471598a4962133103520 (packedPaletteRows 0 0x0),
    share 0x4a475673958647a5180829a48269376298037569a15951231302140 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2320_4354 : Classical.choose (branch_form_goal 1 4 [644, 2320, 4354]) :=
  from_hybrid_multiple_tree 1 4 [644, 2320, 4354] treecertify2320_4354 (by decide +kernel)

private def treecertify2320_4356 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    share 0x9767400853a28945a269609753495817510783872648412163a1290 (packedPaletteRows 2 0xf0815420),
    share 0x8a36952983a62047296a6087537869517893953a184071410431260 (packedPaletteRows 3 0x16202a820b402),
    share 0x5216983764273a0a352884968a47958564a194a6185641032051230 (packedPaletteRows 3 0x3e201e8805402),
    share 0xa0844a52947165372a75860486591a6285979a78423651310379210 (packedPaletteRows 1 0x5880),
    share 0x513445628829385279709564a96875764a839a864733a0211701250 (packedPaletteRows 3 0x3620068103402),
    share 0x6759933a0124a89964218576037a1685536a946a734a32012857210 (packedPaletteRows 1 0x9880),
    share 0x435928a272a6349796a4687503456854729a3527814971011035260 (packedPaletteRows 0 0x0),
    share 0x5773681894a253024697968598a4376198458512467643012051230 (packedPaletteRows 1 0x15840),
    share 0x397258687976105463a0624554931848a7964257938861210342710 (packedPaletteRows 0 0x0),
    share 0x548a3296783957895a05786441573a7602981968273392a11041250 (packedPaletteRows 1 0xd880),
    share 0x42390276a4583a81727569048943a16a238726a5873081910749210 (packedPaletteRows 1 0x7a00),
    share 0x8365a7546085774a690943a827148665921a9138a26a71320213540 (packedPaletteRows 0 0x0),
    share 0x14a56455328a76928a3896047362496a4578973586a472011031520 (packedPaletteRows 0 0x0),
    share 0x2714423a685208936795817456a7935492a17a29846641036051230 (packedPaletteRows 0 0x0),
    share 0xa4489567306522a56747938158274969a851657981a071320314620 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2320_4356 : Classical.choose (branch_form_goal 1 4 [644, 2320, 4356]) :=
  from_hybrid_multiple_tree 1 4 [644, 2320, 4356] treecertify2320_4356 (by decide +kernel)

private def treecertify2320_4360 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    share 0x85423693867054241975764a92984a09253687a8715163211708340 (packedPaletteRows 2 0x178015804),
    share 0x7198738230a26493a26460874a75438075a69578a34645211051320 (packedPaletteRows 3 0x56102a8403402),
    share 0x467236582865047a8609742545a97905348691473a6a53211801320 (packedPaletteRows 1 0x3402),
    share 0x394735895607a463a10267491a4868a43759a7493587a1212802310 (packedPaletteRows 1 0xb480),
    share 0x4a59478230382a93248765047a93657809653a85a49951211601820 (packedPaletteRows 1 0x9804),
    share 0x789554162429035537846728a94a78967a413687915840213106320 (packedPaletteRows 1 0x15880),
    share 0x4325a7879a8204371632461879563a6879545436a97910121805320 (packedPaletteRows 1 0x9880),
    share 0x3267787560641a349a8394259a185a8396044a36857981212507610 (packedPaletteRows 1 0x15804),
    share 0x894375763498a3a8659872641a9552643708146a8256a0211201390 (packedPaletteRows 2 0x1f100b804),
    share 0xa7946897590a61863504582757a8580439616235419863212104370 (packedPaletteRows 2 0x134015804),
    share 0x2871694a3329a7085327015869a8647086a9946a157645132051230 (packedPaletteRows 0 0x0),
    share 0x089316256384789a7475089347a547a50268675892a5a1321206130 (packedPaletteRows 0 0x0),
    share 0x75a745824903a82476406581a89609361a75563817a6a3122105340 (packedPaletteRows 0 0x0),
    share 0x0914564a82057962818a7265769474569a086357a14471233803120 (packedPaletteRows 0 0x0),
    share 0x08462a36503184a1755749a895478965420a7598126a41327209130 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2320_4360 : Classical.choose (branch_form_goal 1 4 [644, 2320, 4360]) :=
  from_hybrid_multiple_tree 1 4 [644, 2320, 4360] treecertify2320_4360 (by decide +kernel)

private def treecertify2320_4384 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    share 0x35896575904237647187405341683a623019a7a3296971218048250 (packedPaletteRows 3 0x56201b008b408),
    share 0x3069786845790311a7824563a5947589a403457a329941212308710 (packedPaletteRows 1 0x15880),
    shareMany (0x32179a684450967a6381348735a15638a974764358a940122502610, (packedPaletteRows 2 0xa8105402)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0x34277986351a9a51a547681986476405879a78a4523980212604210 (packedPaletteRows 2 0xf008b410),
    share 0x3578766a207a29595384903743a578526048a934965961211081270 (packedPaletteRows 2 0x2b1007804),
    share 0x32545a693456097864048a3779148a768a958a971269a1212701240 (packedPaletteRows 2 0xf400d880),
    share 0x3a529a7530426897948406a546256904783a4675819961211803720 (packedPaletteRows 2 0xf400f880),
    share 0x3549675832170a996751348413a667a94385723568a960122805710 (packedPaletteRows 1 0x9a00),
    share 0x3748595a626073190473a889a71569a48752785a492951210284610 (packedPaletteRows 3 0x1e802b1007804),
    share 0x35a468762803a36547539a7135245690748a147a652980211241630 (packedPaletteRows 1 0x15a00),
    share 0x1465645a74390868a40379a28537210a76597a95826962311205430 (packedPaletteRows 0 0x0),
    share 0x385a7162590844870a496191658a740a59828679a25491233203710 (packedPaletteRows 0 0x0),
    share 0x4a599761780a473903a25881657368049a727546a29953211206430 (packedPaletteRows 0 0x0),
    share 0x395a56147809275a0a84617496816504a8928647952941233203510 (packedPaletteRows 0 0x0),
    share 0x547a4533a50989760689257831a6690578a28a96241981231201430 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2320_4384 : Classical.choose (branch_form_goal 1 4 [644, 2320, 4384]) :=
  from_hybrid_multiple_tree 1 4 [644, 2320, 4384] treecertify2320_4384 (by decide +kernel)

private def treecertify2320_4416 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    share 0x643a26159457a81572509683a7493198632475a8764372010849210 (packedPaletteRows 2 0x27008f408),
    share 0x458298732a7682a7498096536749691245739356124061310451280 (packedPaletteRows 3 0x2f001f1015420),
    share 0x814223a73a09276a895673396784957a32812a79184490614801260 (packedPaletteRows 1 0xb804),
    share 0x56a33712481a356a809764a91865967a28537254893392010857210 (packedPaletteRows 3 0x260112900d402),
    share 0x284a36042940a5a726908753175836a35028692a984866711951270 (packedPaletteRows 1 0x7804),
    share 0x5a6257842604728a6907568373185a832594a6321544319109a1270 (packedPaletteRows 0 0x0),
    share 0x569a923248567a23896081a74753718a24962a15894041430761230 (packedPaletteRows 2 0x17400b804),
    share 0x32784026a482957a8467531645834537028a8132574970611531260 (packedPaletteRows 0 0x0),
    share 0x87234569a107447509873678163554286319439a285351920612470 (packedPaletteRows 3 0x56801b1015804),
    share 0x78962452a342617305896489a371493a05766479a83a41512069210 (packedPaletteRows 0 0x0),
    share 0x5386a5351407897a32791a3624386a872549a691758071620241530 (packedPaletteRows 0 0x0),
    share 0x13755844a9549623364785672483962378055837962872011061940 (packedPaletteRows 0 0x0),
    share 0x83542466a25476a939a8156283a775164809a459786571023013420 (packedPaletteRows 0 0x0),
    share 0x36a92453758a675960819479486a953628715817a63071420231540 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2320_4416 : Classical.choose (branch_form_goal 1 4 [644, 2320, 4416]) :=
  from_hybrid_multiple_tree 1 4 [644, 2320, 4416] treecertify2320_4416 (by decide +kernel)

private def treecertify2320_4610 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    share 0x7a4967381235684a25496795035983a76a9781827a4890112301250 (packedPaletteRows 1 0x5840),
    share 0x938496756574a828245967980337a906a237548a364341211501290 (packedPaletteRows 0 0x0),
    share 0x67a467782a34529396853a671543688235049719375540211801260 (packedPaletteRows 0 0x0),
    share 0x49265736a98702189480976351638a078431a9382457a2115405260 (packedPaletteRows 1 0x7880),
    share 0x46a24779a2064a948597865351638a68359704293743781125012a0 (packedPaletteRows 0 0x0),
    share 0x34576a756942a1a982678903416358a8203457593148a0211347260 (packedPaletteRows 1 0x13804),
    share 0x386a7941465726284557980393756a4259316896184850210139270 (packedPaletteRows 2 0x1f1015804),
    share 0x53667a9547498031824730762aa25986a51687681a5072410125430 (packedPaletteRows 0 0x0),
    share 0x4360643575392297a87014a3a8936794a5816217968871520214530 (packedPaletteRows 0 0x0),
    share 0x536698a740531a67438237a91792869547816a8a695072410152430 (packedPaletteRows 0 0x0),
    share 0x6368854437509a547660a78991243614952837891a2072710321560 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2320_4610 : Classical.choose (branch_form_goal 1 4 [644, 2320, 4610]) :=
  from_hybrid_multiple_tree 1 4 [644, 2320, 4610] treecertify2320_4610 (by decide +kernel)

private def treecertify2320_4616 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    share 0x73849704a6283a98642757960346373610498a631549a2112081270 (packedPaletteRows 0 0x0),
    share 0x4272a0859a816439853165970478a997568476854235a0112467210 (packedPaletteRows 0 0x0),
    share 0xa84629354290a587358a06745374071439864a87963839112701250 (packedPaletteRows 3 0x2e200b0815804),
    share 0x9430325a9871a63571659804687546a92873786a243382110749210 (packedPaletteRows 1 0xb880),
    share 0x69738492542a782a7457968349a57a1269082386194a30113601250 (packedPaletteRows 0 0x0),
    share 0x5472a063278917154a65980386744a63587992683a4a80112356210 (packedPaletteRows 1 0x7840),
    share 0x872849a7516a2397215896043479245936789257843066110458210 (packedPaletteRows 1 0x15804),
    share 0x746958a536309a81236436792a8317a417898927645072510125430 (packedPaletteRows 0 0x0),
    share 0x936762548750912756408263a478a54918766548139072310134520 (packedPaletteRows 0 0x0),
    share 0x946458853049a8697173a4852a57a57613281a52769072310132640 (packedPaletteRows 0 0x0),
    share 0x6a377585308464629a8a497378399416285a64951a2072110521630 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2320_4616 : Classical.choose (branch_form_goal 1 4 [644, 2320, 4616]) :=
  from_hybrid_multiple_tree 1 4 [644, 2320, 4616] treecertify2320_4616 (by decide +kernel)

private def treecertify2320_4624 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    share 0x6a545774659032117a829a76a463583286a54149865982019104270 (packedPaletteRows 2 0x1f1007804),
    share 0x4525467963809248379293a4174385a765899138576a32011801240 (packedPaletteRows 1 0xf880),
    share 0x38297a8462549077918203a5745351238a766a52918071460316240 (packedPaletteRows 1 0x15880),
    share 0xa468044890781357535a969a82163269a485675a243751210362410 (packedPaletteRows 1 0x7804),
    share 0xa73457863562464a9189a39613577806954a5248736341012908210 (packedPaletteRows 1 0x15880),
    share 0x98a5677a5032932581a6476543a776348a912769318844012106250 (packedPaletteRows 0 0x0),
    share 0x37897132596708234649879816240968351745738a6641524051320 (packedPaletteRows 2 0x2b1015804),
    share 0x43608965a540a3792351938a864a925718631756892a72710126540 (packedPaletteRows 0 0x0),
    share 0xa36081246047a84751975a51269375249368479a568671320532410 (packedPaletteRows 0 0x0),
    share 0x04667a3a368598a59718042943677581469a4598a26971320241530 (packedPaletteRows 0 0x0),
    share 0x6a0864803749a4a762695829a71675342918945178a871320231460 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2320_4624 : Classical.choose (branch_form_goal 1 4 [644, 2320, 4624]) :=
  from_hybrid_multiple_tree 1 4 [644, 2320, 4624] treecertify2320_4624 (by decide +kernel)

private def treecertify2320_4640 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    share 0x6924673a173402838508695757836187056239397a4a82114509210 (packedPaletteRows 0 0x0),
    share 0x3675909a12475832a57586046a938186a795a862493890112376210 (packedPaletteRows 1 0x5840),
    share 0x82737a03569485aa8978960459874a6027535946213951211043280 (packedPaletteRows 2 0x1b0809804),
    share 0x963657a29857423394a8671a53693724059871985a35a0211801260 (packedPaletteRows 1 0x11840),
    share 0x358480096637193a609854716a3454a9067884527939a2112758210 (packedPaletteRows 1 0x7804),
    share 0x3a4567967012a395a5049884a37505248a794758236761213804210 (packedPaletteRows 0 0x0),
    share 0xa845854195372691579604398a769236a78162a8943460210138250 (packedPaletteRows 1 0x15880),
    share 0x546a03953132a58a977896033926a76795a16758142072810126530 (packedPaletteRows 0 0x0),
    share 0x8367a19415308962604397248376a57421894698a75071520254130 (packedPaletteRows 0 0x0),
    share 0x53664a984230a781905463a68951158279a33a25698072410135240 (packedPaletteRows 0 0x0),
    share 0x66857499301a56983a7685a5273625734a195284a79071420312460 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2320_4640 : Classical.choose (branch_form_goal 1 4 [644, 2320, 4640]) :=
  from_hybrid_multiple_tree 1 4 [644, 2320, 4640] treecertify2320_4640 (by decide +kernel)

private def treecertify2320_4672 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    share 0x746467631a852372845987468513a618027a344983aa52015301260 (packedPaletteRows 2 0x271013804),
    share 0x9a38052648295492a865807353961a2436983812964a4101a631250 (packedPaletteRows 1 0xf880),
    share 0x6524a52a87394847297096838615187026543218564539013671290 (packedPaletteRows 1 0x15880),
    share 0x3a8547241982562598974a7943a6a256048143286a5850113603290 (packedPaletteRows 0 0x0),
    share 0x48a247935235839a89576457836aa7069831629841a391012607250 (packedPaletteRows 1 0x9804),
    share 0x4825279a463961823a68946583a126748a0983a9625a31015905210 (packedPaletteRows 0 0x0),
    share 0x47683863a2182164059763a17398793a05862837a946a9512057210 (packedPaletteRows 1 0x9804),
    share 0x936a59854487a4653730a9286172397459681a48265572011201430 (packedPaletteRows 0 0x0),
    share 0x736589654236a43535a9781954a8840a692391367a4472011201650 (packedPaletteRows 0 0x0),
    share 0x6657542390a9853740836a864a91a54986133a14859071220314520 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2320_4672 : Classical.choose (branch_form_goal 1 4 [644, 2320, 4672]) :=
  from_hybrid_multiple_tree 1 4 [644, 2320, 4672] treecertify2320_4672 (by decide +kernel)

private def treecertify2320_4864 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    share 0xa94875686290a6735840827a5374913746519a67435981210534620 (packedPaletteRows 1 0x7804),
    share 0x4795a816231941a62776850459743a5a73989257683830312405210 (packedPaletteRows 2 0x2b1005840),
    share 0x28320469a367289765679803a495794082533529714a51511034260 (packedPaletteRows 2 0x13100f804),
    share 0x376a4537a29468937a87541876935943026aa145283940211501270 (packedPaletteRows 0 0x0),
    share 0x57483a276590867560893494a6714965a328a953647081210342510 (packedPaletteRows 1 0x7880),
    share 0x4a65a3924816152480975314796a9834076526a7534577312809210 (packedPaletteRows 1 0x13804),
    share 0x492033627487a1825689048735416582a379246a753081910569210 (packedPaletteRows 1 0x9804),
    share 0x846795a635a0173596a02398398a726871451296485072410124630 (packedPaletteRows 0 0x0),
    share 0x4365652a3078691330489aa7839424968571982a165071720142630 (packedPaletteRows 0 0x0),
    share 0x7354928a7939267841860585a126098653a75618a47641324051320 (packedPaletteRows 0 0x0),
    share 0x63354538102975a6804a934a39872495a871a584761071720214530 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2320_4864 : Classical.choose (branch_form_goal 1 4 [644, 2320, 4864]) :=
  from_hybrid_multiple_tree 1 4 [644, 2320, 4864] treecertify2320_4864 (by decide +kernel)

private def treecertify2320_5122 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    share 0x95382768506a932362a773108948a9357018a685a76972144014230 (packedPaletteRows 0 0x0),
    share 0x3055a88a2593738a4960438749375a7642059829645982111701230 (packedPaletteRows 0 0x0),
    share 0x496482753087a7239809a625657a9115639a7456148872310156320 (packedPaletteRows 0 0x0),
    share 0x57a96780825643978587093646853a560392a7642759a2111301280 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2320_5122 : Classical.choose (branch_form_goal 1 4 [644, 2320, 5122]) :=
  from_hybrid_multiple_tree 1 4 [644, 2320, 5122] treecertify2320_5122 (by decide +kernel)

private def treecertify2320_5124 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    share 0x48593aa368769496753542081a387565a279619284a572011201630 (packedPaletteRows 0 0x0),
    share 0x485659953607a384a7a3789691326464852a1a68524472011201530 (packedPaletteRows 0 0x0),
    share 0x5a48642437a29867957853023195a66753981943786572011301420 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2320_5124 : Classical.choose (branch_form_goal 1 4 [644, 2320, 5124]) :=
  from_hybrid_multiple_tree 1 4 [644, 2320, 5124] treecertify2320_5124 (by decide +kernel)

private def treecertify2320_5128 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    share 0x4687a38750a34563654a570928982706893a487239a932111201650 (packedPaletteRows 0 0x0),
    share 0x64370594397a63469162980786a3857412391a23745072510125460 (packedPaletteRows 0 0x0),
    share 0x653854709417a39761608432a2967a892453436a859952110238710 (packedPaletteRows 0 0x0),
    share 0x3624849096a3545792573a265837754a83063a657489a2111801420 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2320_5128 : Classical.choose (branch_form_goal 1 4 [644, 2320, 5128]) :=
  from_hybrid_multiple_tree 1 4 [644, 2320, 5128] treecertify2320_5128 (by decide +kernel)

private def treecertify2320_5136 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    share 0x465857a6393284726398a96179461a730a85389a514471022105360 (packedPaletteRows 0 0x0),
    share 0x4a359675604a26a5489487418397268791a59718365071320213640 (packedPaletteRows 0 0x0),
    share 0x5a67a844387955943a57a1823596643108972794813371022102450 (packedPaletteRows 0 0x0),
    share 0x669775253890483a5669a41734a6345a1728a482173472010132560 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2320_5136 : Classical.choose (branch_form_goal 1 4 [644, 2320, 5136]) :=
  from_hybrid_multiple_tree 1 4 [644, 2320, 5136] treecertify2320_5136 (by decide +kernel)

private def treecertify2320_5152 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    share 0x58632994a13048636803a25969573a849561562a178a72410152430 (packedPaletteRows 0 0x0),
    share 0x35786391a017549804876a35a268689a42374761392762150243150 (packedPaletteRows 0 0x0),
    share 0x78960a5064259428537a8649387175893a4632576a9942110637210 (packedPaletteRows 0 0x0),
    share 0x962976a0571a9a458563474653185a873209347582a972114306210 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2320_5152 : Classical.choose (branch_form_goal 1 4 [644, 2320, 5152]) :=
  from_hybrid_multiple_tree 1 4 [644, 2320, 5152] treecertify2320_5152 (by decide +kernel)

private def treecertify2320_5184 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    share 0x654a3973456496a78538267492361a7519a415a7829472010123560 (packedPaletteRows 0 0x0),
    share 0x3765a45456a9738448279684a71315628a39328961a672010132540 (packedPaletteRows 0 0x0),
    share 0x49856396475a5941873a263a86711523a849537a489472010123560 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2320_5184 : Classical.choose (branch_form_goal 1 4 [644, 2320, 5184]) :=
  from_hybrid_multiple_tree 1 4 [644, 2320, 5184] treecertify2320_5184 (by decide +kernel)

private def treecertify2320_5248 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    share 0x57446a65346878a5293702949137429503a613895a6672011231540 (packedPaletteRows 0 0x0),
    share 0x5835646457967a94389205197a5894306872716283a472011231650 (packedPaletteRows 0 0x0),
    share 0x537665349a848723928a067158928460795319a4763672011351420 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2320_5248 : Classical.choose (branch_form_goal 1 4 [644, 2320, 5248]) :=
  from_hybrid_multiple_tree 1 4 [644, 2320, 5248] treecertify2320_5248 (by decide +kernel)

private def treecertify2320_5376 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    share 0x6659241934a754786aa816033974863a85928a31924071520231560 (packedPaletteRows 0 0x0),
    share 0x326935293078741940785354a318948765127a58649071620142630 (packedPaletteRows 0 0x0),
    share 0x547992a65489a67278160587214909167845548a739641323051320 (packedPaletteRows 0 0x0),
    share 0x1917206437a576a848a6939674387a9852018a16527642354501230 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2320_5376 : Classical.choose (branch_form_goal 1 4 [644, 2320, 5376]) :=
  from_hybrid_multiple_tree 1 4 [644, 2320, 5376] treecertify2320_5376 (by decide +kernel)

private def treecertify2320_6148 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    ]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2320_6148 : Classical.choose (branch_form_goal 1 4 [644, 2320, 6148]) :=
  from_hybrid_multiple_tree 1 4 [644, 2320, 6148] treecertify2320_6148 (by decide +kernel)

private def treecertify2320_6208 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    ]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2320_6208 : Classical.choose (branch_form_goal 1 4 [644, 2320, 6208]) :=
  from_hybrid_multiple_tree 1 4 [644, 2320, 6208] treecertify2320_6208 (by decide +kernel)

private def treecertify2320_6272 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    ]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2320_6272 : Classical.choose (branch_form_goal 1 4 [644, 2320, 6272]) :=
  from_hybrid_multiple_tree 1 4 [644, 2320, 6272] treecertify2320_6272 (by decide +kernel)

private def treecertify2320_6656 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    ]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2320_6656 : Classical.choose (branch_form_goal 1 4 [644, 2320, 6656]) :=
  from_hybrid_multiple_tree 1 4 [644, 2320, 6656] treecertify2320_6656 (by decide +kernel)

private def treecertify2320_7168 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    ]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2320_7168 : Classical.choose (branch_form_goal 1 4 [644, 2320, 7168]) :=
  from_hybrid_multiple_tree 1 4 [644, 2320, 7168] treecertify2320_7168 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2320 : Classical.choose (branch_form_goal 1 5 [644, 2320]) := by
  apply from_cover_form_goal 1 4 [644, 2320] [3136, 3200, 4108, 4114, 4116, 4132, 4144, 4162, 4164, 4168, 4176, 4226, 4232, 4240, 4256, 4288, 4354, 4356, 4360, 4384, 4416, 4610, 4616, 4624, 4640, 4672, 4864, 5122, 5124, 5128, 5136, 5152, 5184, 5248, 5376, 6148, 6208, 6272, 6656, 7168] [4, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  · decide +kernel
  · apply (Classical.choose_spec (cover_form_goal 1 4 [644, 2320] [3136, 3200, 4108, 4114, 4116, 4132, 4144, 4162, 4164, 4168, 4176, 4226, 4232, 4240, 4256, 4288, 4354, 4356, 4360, 4384, 4416, 4610, 4616, 4624, 4640, 4672, 4864, 5122, 5124, 5128, 5136, 5152, 5184, 5248, 5376, 6148, 6208, 6272, 6656, 7168])).mpr
    intro m hm ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (Classical.choose_spec (branch_form_goal 1 4 [644, 2320, 3136])).mp certify2320_3136 ht
    · exact (Classical.choose_spec (branch_form_goal 1 4 [644, 2320, 3200])).mp certify2320_3200 ht
    · exact (Classical.choose_spec (branch_form_goal 1 4 [644, 2320, 4108])).mp certify2320_4108 ht
    · exact (Classical.choose_spec (branch_form_goal 1 4 [644, 2320, 4114])).mp certify2320_4114 ht
    · exact (Classical.choose_spec (branch_form_goal 1 4 [644, 2320, 4116])).mp certify2320_4116 ht
    · exact (Classical.choose_spec (branch_form_goal 1 4 [644, 2320, 4132])).mp certify2320_4132 ht
    · exact (Classical.choose_spec (branch_form_goal 1 4 [644, 2320, 4144])).mp certify2320_4144 ht
    · exact (Classical.choose_spec (branch_form_goal 1 4 [644, 2320, 4162])).mp certify2320_4162 ht
    · exact (Classical.choose_spec (branch_form_goal 1 4 [644, 2320, 4164])).mp certify2320_4164 ht
    · exact (Classical.choose_spec (branch_form_goal 1 4 [644, 2320, 4168])).mp certify2320_4168 ht
    · exact (Classical.choose_spec (branch_form_goal 1 4 [644, 2320, 4176])).mp certify2320_4176 ht
    · exact (Classical.choose_spec (branch_form_goal 1 4 [644, 2320, 4226])).mp certify2320_4226 ht
    · exact (Classical.choose_spec (branch_form_goal 1 4 [644, 2320, 4232])).mp certify2320_4232 ht
    · exact (Classical.choose_spec (branch_form_goal 1 4 [644, 2320, 4240])).mp certify2320_4240 ht
    · exact (Classical.choose_spec (branch_form_goal 1 4 [644, 2320, 4256])).mp certify2320_4256 ht
    · exact (Classical.choose_spec (branch_form_goal 1 4 [644, 2320, 4288])).mp certify2320_4288 ht
    · exact (Classical.choose_spec (branch_form_goal 1 4 [644, 2320, 4354])).mp certify2320_4354 ht
    · exact (Classical.choose_spec (branch_form_goal 1 4 [644, 2320, 4356])).mp certify2320_4356 ht
    · exact (Classical.choose_spec (branch_form_goal 1 4 [644, 2320, 4360])).mp certify2320_4360 ht
    · exact (Classical.choose_spec (branch_form_goal 1 4 [644, 2320, 4384])).mp certify2320_4384 ht
    · exact (Classical.choose_spec (branch_form_goal 1 4 [644, 2320, 4416])).mp certify2320_4416 ht
    · exact (Classical.choose_spec (branch_form_goal 1 4 [644, 2320, 4610])).mp certify2320_4610 ht
    · exact (Classical.choose_spec (branch_form_goal 1 4 [644, 2320, 4616])).mp certify2320_4616 ht
    · exact (Classical.choose_spec (branch_form_goal 1 4 [644, 2320, 4624])).mp certify2320_4624 ht
    · exact (Classical.choose_spec (branch_form_goal 1 4 [644, 2320, 4640])).mp certify2320_4640 ht
    · exact (Classical.choose_spec (branch_form_goal 1 4 [644, 2320, 4672])).mp certify2320_4672 ht
    · exact (Classical.choose_spec (branch_form_goal 1 4 [644, 2320, 4864])).mp certify2320_4864 ht
    · exact (Classical.choose_spec (branch_form_goal 1 4 [644, 2320, 5122])).mp certify2320_5122 ht
    · exact (Classical.choose_spec (branch_form_goal 1 4 [644, 2320, 5124])).mp certify2320_5124 ht
    · exact (Classical.choose_spec (branch_form_goal 1 4 [644, 2320, 5128])).mp certify2320_5128 ht
    · exact (Classical.choose_spec (branch_form_goal 1 4 [644, 2320, 5136])).mp certify2320_5136 ht
    · exact (Classical.choose_spec (branch_form_goal 1 4 [644, 2320, 5152])).mp certify2320_5152 ht
    · exact (Classical.choose_spec (branch_form_goal 1 4 [644, 2320, 5184])).mp certify2320_5184 ht
    · exact (Classical.choose_spec (branch_form_goal 1 4 [644, 2320, 5248])).mp certify2320_5248 ht
    · exact (Classical.choose_spec (branch_form_goal 1 4 [644, 2320, 5376])).mp certify2320_5376 ht
    · exact (Classical.choose_spec (branch_form_goal 1 4 [644, 2320, 6148])).mp certify2320_6148 ht
    · exact (Classical.choose_spec (branch_form_goal 1 4 [644, 2320, 6208])).mp certify2320_6208 ht
    · exact (Classical.choose_spec (branch_form_goal 1 4 [644, 2320, 6272])).mp certify2320_6272 ht
    · exact (Classical.choose_spec (branch_form_goal 1 4 [644, 2320, 6656])).mp certify2320_6656 ht
    · exact (Classical.choose_spec (branch_form_goal 1 4 [644, 2320, 7168])).mp certify2320_7168 ht

private theorem checked : E19OutsideMaskedGroups0.H1 := by
  apply (Classical.choose_spec (cover_form_goal 1 5 [644] [2320])).mpr
  intro m hm ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl
  · exact (Classical.choose_spec (branch_form_goal 1 5 [644, 2320])).mp certify2320 ht

end E19OutsideMaskedGroups1

namespace E19OutsideMaskedGroups2

/- Verify a bounded group of outside-star outside-star colorings. -/

open E19OutsideBoundedCoverage E19OutsideBoundedTree
open E19OutsideHybridTree (from_hybrid_multiple_tree)

private def packedPaletteRows : Nat → Nat → List (Nat × Nat)
  | 0, _ => []
  | n+1, bits => (bits &&& 8191, (bits >>> 13) &&& 15) :: packedPaletteRows n (bits >>> 17)

private def treecertify2308_3088 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x4565301863238a957a359a98204946a74687978a146071120241530, (packedPaletteRows 7 0x462016804d22078901c441e1405042)) [(0x3545601a688473959674226790aa85769a357498123071120231460, (packedPaletteRows 6 0x2b10118405a102d00aa1051050)), (0x39a5456762640183547a92408a38974579658623579071120312640, (packedPaletteRows 4 0xad004d4022404f090))] [color 0x856a094378a673297315276504a87646598458a14521130218370, color 0x70a15869834a931562345760179a87658659a7248612240427310, exclude, exclude, exclude, exclude, exclude, color 0x327458a675a698931298047569753387aa4268131704121034250, color 0x497504835296a71a7952568703a1398431928a540a16120364270, exclude, exclude, color 0x65353624734a88a14578962394a37857a9675a144701120216530, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x578330494a4a3961a97836570464275825768985962071210125340, (packedPaletteRows 6 0x2340138806a0454882a2405024)) [(0x78a409348a6a37413726565704249865569a8758732951210128340, (packedPaletteRows 5 0xd8400a8054c02a4107024)), (0x64840933a8753a419728565704259648569a87a5762a81210126340, (packedPaletteRows 5 0x78807c2005401e48070a0))] [exclude, color 0x50a43697926a5809317660574652a899587485a34a12123712360, exclude, color 0x59647836343a702368479a4854596859a67716850712120251340, exclude, color 0x3a6750195a843835760675417a92696718448a197602123982350, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x4536648a5623807497a18759a2835926a937794a316170121205480, (packedPaletteRows 8 0xac402d008e6013220689054221e1045042)) [(0x758513936223a67094a6774a83463a959487a728495640121051230, (packedPaletteRows 5 0x11a005a102482062103102)), (0x4215059364530867974853489683a7219a14687a942a77120612530, (packedPaletteRows 3 0xc808e140b042))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3786907a581459639a462459034a58276a73621378a075120312640, (packedPaletteRows 8 0x8d00562012810521098844c40921103048)) [(0x3a854865646401795a93290a3472458a98539623758071120312640, (packedPaletteRows 6 0x2340155007a0455009e4105090)), (0x4a3587496553910867a32657a9648927864a73a6428071120214350, (packedPaletteRows 5 0x13880aa401cc026104b048))] [exclude, exclude, exclude, exclude, exclude, exclude, color 0x359868173904392a50578644a3598459112a9673a527120741280, exclude, exclude, color 0x475669153930876438742a9291584a58785a19270736120241630, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x5a3420946979824a4a835670658a2196358487631540a1210156320, (packedPaletteRows 9 0x7a007c2055012a804f24078a044209e090f044)) [(0x467508481a5692733965657095814a24178637a9684a71230124350, (packedPaletteRows 5 0x118800a803c820e4053088)), (0x5473094a98287531328565706a8249356a8786973a4971210164320, (packedPaletteRows 4 0xac4005401280850c0))] [color 0x40613a87529425654910698985247810a46694855812373703120, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2a95873081364974316978430538726554876956a42641912052130, (packedPaletteRows 5 0x15480aa1055022a8091120)) [(0xa2580a346154678371897940a6857239980a569a678641312052130, (packedPaletteRows 4 0xac402c88121409088)), (0x27a93860713a548431a993240584793659768a5876a641612052130, (packedPaletteRows 3 0x56801e8409220))] [exclude, color 0x9a3a78961897645613852a427843545076926a796401312052130, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x87391429456840359a820568744a836906976279a53a32151671280, (packedPaletteRows 6 0x1e840722009080c42062041090)) [(0x429875a05624107197348463a5a364898a013752a696a5192018240, (packedPaletteRows 5 0x5420aa041c809e220f108)), (0x35461a58435974676982209735a7835284a964379a8970121201450, (packedPaletteRows 5 0x11880a9040c42062055088))] [color 0x625484696a5294a895273a06493715876949a3784810128071250, exclude, exclude, color 0x36458496a4583986170532953a6817469193a468972012120a450, exclude, exclude, exclude, color 0x35499292a743086a30687541374690895a2514636472161851270, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x80463212973406853781a974569a469a740876295a8641153502310, (packedPaletteRows 6 0x234005880490154440e2045090)) [(0x29093274a334a85574187892066249a073488a36795641156502310, (packedPaletteRows 4 0x9a104d01228049082)), (0x297a3a24983096553187084276469a86a492a247685641153502310, (packedPaletteRows 5 0xfa009a104d00824207102))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x36844092536a1597456a6382983a62a9415715a7489570120213460, (packedPaletteRows 6 0x23400f42089803c881e1405082)) [(0x367450926a54168895a7845215389aa89137936742a470120213650, (packedPaletteRows 4 0x3c4035081a8085088)), (0x359440516a54268786a5783983a9712974a6a683491670210123450, (packedPaletteRows 5 0x7a007a102d021e24030a0))] [exclude, exclude, exclude, color 0x37965a15440398564725069a81675637a89a79630742120231450, color 0x5a843a1366059497642308a89a345839134189a50762120251460, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x4838a219352940a6a95227806475298107819446735951135047320, (packedPaletteRows 6 0x1a8415300391034482a2215108)) [(0x49856a1630386755739834072674981a154a936739aa72120241580, (packedPaletteRows 5 0x11a000a20448416240d108)), (0x38459716454930775a682685a36a7528a3649168427071120231450, (packedPaletteRows 4 0x8a024cc0262413108))] [exclude, exclude, exclude, exclude, color 0x465038698359609a715a69248458758a30924a151723121042360, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x8269392649487027a869054361645353a4874538a19a31710175260, (packedPaletteRows 4 0x2a1015010a8047120)) [(0x35692a7a8860594498620346a16453a325877428915951710137260, (packedPaletteRows 3 0x46100aa001110)), (0x4595a93632376058a7623a7849485a6894577641982071120241630, (packedPaletteRows 5 0x13a005a102d00a22415102))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x47856846a234609a3278a57495314836a597197a258570121031240, (packedPaletteRows 6 0x234005440990434481a210d102)) [(0x3272a846a07953253628976a41a97886490597164a8641513051320, (packedPaletteRows 3 0x15021e4401140)), (0x3965138682463a5a5297a7938496377a06854275986570121041230, (packedPaletteRows 4 0x7a022480862103102))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x543a798629343729a57a698763575048126a81796410126051230, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x5a8a4977579048a63505163438629523179a972a468641260132750, (packedPaletteRows 5 0x11a004a804c80822209108)) [(0x4535a086a2389149746a790387152a9478537349568071120235410, (packedPaletteRows 3 0x34841a2215102)), (0x5876091846309a75433245864285a19657a327a8349a41120362710, (packedPaletteRows 4 0x5d0045011e6001110))] [exclude, exclude, exclude, color 0x4385736a381949864952775648a967381197635a5702120216340, exclude, color 0x40534665732904987549a83a57687a16396283176712120315240, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x32a41486756739326853098468573a7a45698569427470121051230, (packedPaletteRows 8 0xad004d082a6013220a9085480862103102)) [(0x32a51376548297685a4607536438978964a597462a8570121041230, (packedPaletteRows 7 0x56800a8415300a9044c80862103102))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x5a9a34675348579897a2039a25248631760485768a4481121206730, (packedPaletteRows 7 0x4e801b1007840aa045501024213208)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x384508164643972a736876a502619a9a548325a1783075120231460, (packedPaletteRows 3 0x4d011e4209202)) [(0x378581965640392a67542407a89a155a89371396875074120231640, (packedPaletteRows 3 0x468027100d240)), (0x3a06392598403569756857a4238a37769a8565487a9471121201630, (packedPaletteRows 4 0x8c205520224801210))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x34a684857140563961542a9772839a5a73812579683670120312540, (packedPaletteRows 6 0x2b40118809a102502264415202)) [(0x4836a1153930786a9538925726a57475a481548792a076120241360, (packedPaletteRows 5 0x9a009c2045021e8087202))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3a75791642406a7835540289438195859a37961583a076120231640, (packedPaletteRows 5 0x15480aa044d009e420f202)) [(0x7053949a78467015644965a334a289283716a327658681250132740, (packedPaletteRows 4 0x9c405500a2480b208))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0x36843756a5437975a42689a3791482a8917615a6284470120216530 (packedPaletteRows 3 0x46800f1011220),
    share 0x426685a53530174167397906a5852479978a41a9862073120412350 (packedPaletteRows 3 0x56200a9013404),
    share 0x496603758136a545317938920a783985764aa254687072120412530 (packedPaletteRows 2 0x268093402),
    share 0x4661987522359743846a48a9a453688a0569972a365570121301240 (packedPaletteRows 0 0x0),
    share 0x675359938890a65346280745593a27461738a268439071120412650 (packedPaletteRows 3 0x46101ea00f402),
    share 0x34619485a4683635a9237698a8732597a406759642a570121201430 (packedPaletteRows 1 0x11880),
    share 0x42969753a4190183267a08696347a5078451a978324855132017260 (packedPaletteRows 2 0x131015402),
    share 0x35689a0536489017513993675a26758347a60982674a71212042130 (packedPaletteRows 0 0x0),
    share 0x41595736a03298724a6883a469538491415669235a7a77120615280 (packedPaletteRows 1 0x9a00),
    share 0x7288799a6659308a8513064519754a5a427835a6728411231027390 (packedPaletteRows 2 0x27100d840),
    share 0x30528a4636458977358359a47496a39a0675a947816571212602130 (packedPaletteRows 0 0x0),
    share 0x37615a45a4938598462097a393482684576aa756928670121201530 (packedPaletteRows 2 0xf4007880),
    share 0x735139603687a582638a0794a76495954a68497a825642121051230 (packedPaletteRows 0 0x0),
    share 0x42a338693274519572568703a3954168a4977a16984870120416250 (packedPaletteRows 1 0x13840),
    share 0x9855a4a460a8524679430761632184752a89387619a061230123540 (packedPaletteRows 0 0x0),
    share 0x94560245461a875693378904a284638a91671895a72062130312540 (packedPaletteRows 0 0x0),
    share 0x3a744566408535896786019a74a1829a725621389a7061230521340 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2308_3088 : Classical.choose (branch_form_goal 1 4 [644, 2308, 3088]) :=
  from_hybrid_multiple_tree 1 4 [644, 2308, 3088] treecertify2308_3088 (by decide +kernel)

private def treecertify2308_3200 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x4516a93795a4068295a036718248a7917869248637a673125043510, (packedPaletteRows 9 0x138405a010c880a4051120785004240a1053042)) [(0x2136984a052a37897a247580193a17647846745286a645319051230, (packedPaletteRows 5 0x5a001a014c40821809090)), (0x5326947a032a86768328953104a85a7997564a96857641124051230, (packedPaletteRows 5 0x118107a101480822813120))] [color 0x49756a053a4850a86418692475749815670328690612213172340, color 0x593746107135085874682a94148797a9084923656412236052310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x83a77a945a283029643354086794381707459685679641612051230, (packedPaletteRows 6 0x170815220a904144826110b048)) [(0x847632a095a376298479658403574918a8457659682641312051230, (packedPaletteRows 5 0xfa0038844c30260895024)), (0xa24978a097653437826643078559741a850496a6982641312051230, (packedPaletteRows 1 0x130c0))] [exclude, exclude, exclude, exclude, color 0x4572634059a71498365a9873865a2826509a89649621713103470, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3715a43284306a95416682749a4a985795866285913570127602140, (packedPaletteRows 8 0x8c203d081e805530098905440a21805088)) [(0x4296367a137580541a959412a87a856956748329746670123042310, (packedPaletteRows 7 0x4e800a811140238902c28221043048)), (0x3a95841564530776893682791a19a3283a562765a94470124062510, (packedPaletteRows 5 0x13a00aa8015009e4411102))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x57266598359064318a49a38158427a46564895a23710123042610, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 7,
    shareMany (0x5396241a025789786478a034865a717a659442376a5641132053210, (packedPaletteRows 8 0x9d001d0226601320849010430221101044)) [(0x5246381a03a94775a675a60896274174689a8379254641123052310, (packedPaletteRows 6 0x26811120208a04c22221041044)), (0x524a8a19089647526a93806a385941a659477493825641123053210, (packedPaletteRows 5 0xf40279013c40821801044))] [reject 7, exclude, exclude, exclude, exclude, exclude, exclude, color 0x5089a1794358a8369a20567578167058434a7569a721132602310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 7,
    reject 7,
    reject 7,
    shareMany (0x3545209a69731842a74a673193856a76298417a6945670210145230, (packedPaletteRows 6 0xf40114205a0244480a20510a0)) [(0x3624407a679537352158637a153a4889a64794a8521570210164230, (packedPaletteRows 4 0x6a043500a62053082)), (0x3526609749856164a858a293a374518a394294381a7470210132650, (packedPaletteRows 5 0xb420290134409e1415088))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x71354a983270a5326901943857a867399764a558146642621051230, (packedPaletteRows 6 0x2308095001a045482222809108)) [(0x7253a370514973a1898259043649a23698a4757648a641612052130, (packedPaletteRows 4 0x8c082502164411210)), (0x5686482739406247683405791a973a58a52386395a6071210135240, (packedPaletteRows 3 0x46802a8089108))] [exclude, color 0x153779452a867a238685a39816a97940675684916402321051230, reject 7, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x7835246526a09a57380619873474a84a7956921764a641312051230, (packedPaletteRows 4 0x8a0245008a2413102)) [(0x39764a515326081a2624530789798a0675a3a417896675214034120, (packedPaletteRows 4 0x9a80450826808f220)), (0x53a626774095a673a8438206199483958476845976a071210142530, (packedPaletteRows 4 0xad001d40224045102))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x54382765948324aa6790835947a7a094195a62816413126051230, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x197aa142539708a36297806548537a0587465269841643621051230, (packedPaletteRows 8 0x7d004d0812811340429203c80a22415102)) [(0x4535a86736209914256a174887946523869a6985a1317021703a240, (packedPaletteRows 5 0xb404a9801c880e4113120)), (0x31a5469247305846a96a289573821668a3759517683570214031420, (packedPaletteRows 5 0x15a009a013c822a4049102))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 7,
    reject 7,
    shareMany (0x4968a35a614523694a0975843225a7897805644798a851321207130, (packedPaletteRows 5 0x158400a084d0102420d208)) [(0x39545a405a943637822a16358984396278640568a74a61721201730, (packedPaletteRows 4 0xa204d0102480b220))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x89640aa21a87935721756938044563425817582974a071360146230, (packedPaletteRows 6 0xb08134207a084d010e440d202)) [(0x365683024a907a38628541a967576879350a9724853471124051260, (packedPaletteRows 3 0x46040a8815220))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x48653429351a87486a67a943a297461609585921678370123052140, (packedPaletteRows 3 0x4e102a810f220)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 7,
    reject 7,
    share 0x906437857926a27586658a2103a189547a849665734381213401720 (packedPaletteRows 2 0x168801404),
    share 0x3299768468a09a68125a07461945737354866948523081120537210 (packedPaletteRows 3 0x2610170215420),
    share 0x3461855247893863a95367a2a973657a058195a4261670124201430 (packedPaletteRows 1 0x9420),
    reject 7,
    reject 7,
    share 0x436921507a47a58953846a9296a478876105a513627670123253140 (packedPaletteRows 1 0x7408),
    share 0x35647a7645820a49650563819723158a9a38262967a871214031450 (packedPaletteRows 0 0x0),
    share 0x51779a8327906a423706134a85956814589748562a7642314051230 (packedPaletteRows 0 0x0),
    share 0xa87706262a985371299863a40545735278164829a17091340514230 (packedPaletteRows 2 0x2b400d840),
    share 0x4255a87137096846736329a598a615638972a673841370214102450 (packedPaletteRows 0 0x0),
    reject 7,
    reject 7,
    share 0x5179a426870346a906a5413885a34998a5767146859642312051230 (packedPaletteRows 0 0x0),
    share 0x43590775492862a4693628078691a7a5189467853a4061230143520 (packedPaletteRows 0 0x0),
    reject 7,
    share 0x932850269a448376867a49357a4915a179062476a81641352501230 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2308_3200 : Classical.choose (branch_form_goal 1 4 [644, 2308, 3200]) :=
  from_hybrid_multiple_tree 1 4 [644, 2308, 3200] treecertify2308_3200 (by decide +kernel)

private def treecertify2308_4108 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x74361309547921068894728572946a84678a10658a3061253215340, (packedPaletteRows 5 0x15a009c2054c02a4407120)) [(0x571644073768243909a86285924679a1858a5035897061231251340, (packedPaletteRows 4 0xac4055081224070a0))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x54139961872063841a789a8270595a67795675623a4641234052310, (packedPaletteRows 5 0x1188008a04c40a21055042)) [(0x53a4784198209136a7a9469207569a185784785234a641236052310, (packedPaletteRows 5 0x15c0089803c40821813082)), (0x541399a18720a3541576926a708768a987a97982364641234052310, (packedPaletteRows 4 0x8c4056102aa001140))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x4935762aa256490337659780394a1843156745a8462051210172630, (packedPaletteRows 5 0x13c00ac4046042224110a0)) [(0x7254a8a3931865903814602396475982a374a84678a641512052130, (packedPaletteRows 5 0xfa007c4055400222130a0)), (0x5943aa274276380568539780493a1698145746a6482071210162530, (packedPaletteRows 5 0x13c003d004604228415120))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x547983077314325662589291483a394857461846597890210621530, (packedPaletteRows 9 0x15a00ac4054c02a4415202a89054409e1415082)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x6483a892737418055a136a90652386578a567424697051210742130, (packedPaletteRows 6 0xf40138109a802508264415110)) [(0x786a4602323a7549937865893a401483a15647a6582051210172630, (packedPaletteRows 4 0x4d004c88122813120)), (0x23648923388a7504759460591876316793498aa7624641512051230, (packedPaletteRows 4 0xac2054c02a4415120))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x13849913a685a2097264365783948a7697842756841640521051230, (packedPaletteRows 6 0xf8015440a91054809e2413102)) [(0x6155a8038447286aa3675291408a45736547782a195043210721630, (packedPaletteRows 4 0x9d004cc0264413120))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x8a963954644718093562581a7347a286657072985a65a1312032940, (packedPaletteRows 5 0x98402c083c8082280f102)) [(0x4687a859640931787625703692a9847aa634314a258951210234170, (packedPaletteRows 5 0x15a006a012c84022815102)), (0x532498a274a89103637640a3259869a756477156948061210752130, (packedPaletteRows 5 0x7c009d005610268809300))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x90a3274a6236428395a471839028197a5746195648a645210781530, (packedPaletteRows 5 0x15c000a8054c01e240f102)) [(0x5031674a489a82a935787143902678145746475926a9a3210261530, (packedPaletteRows 4 0x6d00460402a003202)), (0x4a2867437338a06915a3804296759a846745912845a051210762130, (packedPaletteRows 4 0xae00448816240f102))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x4077a958916143a2231845389460a547a96897a8572981320235140, (packedPaletteRows 5 0x15a006c202e041a480f220)) [(0x7164543983892a60357a403967158a8963746a81a74642512051230, (packedPaletteRows 2 0x1f1015240))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0x2854769a3796a32032a8683517916a849876148795a640512051230 (packedPaletteRows 6 0x1f40158809c203d20124403202),
    shareMany (0x5294356a477a39804560612a8438a45165798a79265611321032740, (packedPaletteRows 4 0x9e003e10264811202)) [(0x4517a7985406358a8326704592a98a64a1982614793981320237150, (packedPaletteRows 2 0x2b400d210))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0x23643789715864729638a519034a73694a871952876640512051230 (packedPaletteRows 4 0x9c4046042a4409202),
    share 0x30a8795964823a455638a4719380284a3657462679a691210721530 (packedPaletteRows 3 0x5700130201500),
    share 0x125897489407a53243986a1076567a3894787861a94643521051230 (packedPaletteRows 3 0x55100a8405402),
    share 0x407976a8a15284363496348920a5687aa9673972415961213207180 (packedPaletteRows 2 0x23100b840),
    share 0xa5898349246a056187a740628399a5746745425918a051210762130 (packedPaletteRows 4 0x3c403e040ea00b420),
    share 0x247968310a872975842183590469a763a697921875a643514051230 (packedPaletteRows 2 0x2b0809402),
    share 0x5643a859836a47023a975790a413291378754662498071210261530 (packedPaletteRows 2 0x134011880),
    share 0x26499238a7059673357a43840a631694a89774a8125641512051230 (packedPaletteRows 1 0x11880),
    share 0x487362482356907185705423a895986a0367371a946971215602180 (packedPaletteRows 2 0x2b4009880),
    share 0x52984071744a98753866381a902943a576458126574093210621730 (packedPaletteRows 2 0x17400d810),
    share 0x1a4991370892467568283470a5968743874627569a1643521051230 (packedPaletteRows 0 0x0),
    share 0x298374870a542976a8317490a3581467a846925a168643512051230 (packedPaletteRows 1 0x15840),
    share 0x5736a029218a39147a893254806918a7654748a7569081230462310 (packedPaletteRows 0 0x0),
    share 0x94358164263408687a97a094521a8516574657a2398a81230275310 (packedPaletteRows 0 0x0),
    share 0x875974662601a463817a3140892a7598974545a8237041320235610 (packedPaletteRows 0 0x0),
    share 0x084a7321759418a6594863a27015689a46756735a299a1230263410 (packedPaletteRows 0 0x0),
    share 0x28a097a543a76198a5385943201451697546526798a091320382710 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2308_4108 : Classical.choose (branch_form_goal 1 4 [644, 2308, 4108]) :=
  from_hybrid_multiple_tree 1 4 [644, 2308, 4108] treecertify2308_4108 (by decide +kernel)

private def treecertify2308_4114 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    reject 7,
    shareMany (0x7233504696128a70a7423a573468591a83a60769875644112051230, (packedPaletteRows 4 0x8d004e20261411088)) [(0xa23580749612836085a235a93874341879970a6794a644112051230, (packedPaletteRows 5 0x138807a802c8226140f088)), (0xa2358079961293808546354638793a1476670987a45644112051230, (packedPaletteRows 6 0x2b40138802a80150816410f088))] [exclude, exclude, color 0xa5462677927a39849a536790528156486a7348a69520131041320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x53148871072956347a59668901a4924896085a47698641223052310, (packedPaletteRows 5 0x7c00ad0056200e8415300)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x69a83a8253520a914295884506737463368a9556374092110146a20, (packedPaletteRows 4 0x7d003cc01e440f120)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x408657247452679193a93a86043586a48a37597238a9a2110158260, (packedPaletteRows 4 0x6d0005402a808f108)) [(0x803943a7214923587a2a9247032618a77564834563aa75110891520, (packedPaletteRows 4 0x6d0005401a8113208))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x93885a7461a239246833a96485561384456a099a275640112051230, (packedPaletteRows 5 0xfa007a803c881e4115108)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x405327896358276a76a58a8047921654a90457a5943872131401320, (packedPaletteRows 3 0x36201a8407220)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0x309786562a5473a8895a54730641a39283642746879972110241850 (packedPaletteRows 4 0x6c402e102a9015208),
    share 0x84253369615a70a7843a540836381a790945766a948642112051230 (packedPaletteRows 4 0x9c403d0812810b208),
    share 0x7a954698250a782363a876207954156490658786a49582131401320 (packedPaletteRows 3 0x55200e8415404),
    share 0x84323052960428719a57a4935258927a756483736a9956110143620 (packedPaletteRows 2 0x231009408),
    share 0x381747628392547a38659a37645481a390a58762a57640121501230 (packedPaletteRows 1 0x15420),
    share 0x249768a10529737a62468497a55314689548077a896643112051230 (packedPaletteRows 2 0x231015420),
    share 0x783587693406a9282349a96a0738498315764a27a64645112051230 (packedPaletteRows 0 0x0),
    share 0x974a2866523608978425923901477a327653849178a081510541620 (packedPaletteRows 2 0x134007840),
    share 0x3a7963558404627149728a069545683a895a4278493952110128760 (packedPaletteRows 1 0x7a00),
    share 0x974809672a42a662953a0345985172488654738a397a33110581620 (packedPaletteRows 1 0x5880),
    share 0x86a220853926486a5974937a02514a277854633956a0a4110731820 (packedPaletteRows 1 0x7840),
    share 0x5127a468032487853928a6709476813597a654954a6643121051230 (packedPaletteRows 0 0x0),
    share 0x05537396784809472819264a35367541895a72a46579a2110126830 (packedPaletteRows 0 0x0),
    share 0x587a602a0924574369136879a534586189624a79a83972110148250 (packedPaletteRows 0 0x0),
    share 0x5670368705289443581396457a3475918a39268963a9a2110126870 (packedPaletteRows 0 0x0),
    share 0x7950367808564936a845316a7949275a8a3146789319a1220412850 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2308_4114 : Classical.choose (branch_form_goal 1 4 [644, 2308, 4114]) :=
  from_hybrid_multiple_tree 1 4 [644, 2308, 4114] treecertify2308_4114 (by decide +kernel)

private def treecertify2308_4116 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    reject 7,
    shareMany (0x52781316794385904698189a724554a6a67993248a6641023052310, (packedPaletteRows 4 0xac401c482a140f082)) [(0x57239298a147340841567861495a87a6a6858567392641032052310, (packedPaletteRows 5 0x13a00ac404d400e4415082))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x52872a94659471083182a93582648a93426a9546537431013075120, (packedPaletteRows 6 0x1f401530079103c821a240d108)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x58aa77244932780a46985341689a365456372139657681012031240, (packedPaletteRows 7 0x2e80228055300991054809e2413102)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3654294872780a5496743569288a92517654a873691591013103720, (packedPaletteRows 6 0x1b8005a006a0424808a2115102)) [(0x38a46529959768043542137a5627183a437669a3714741012062950, (packedPaletteRows 5 0x11c008a0124822a404b108))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x83992754726089a476138a26191a5892675447638a5655013103720, (packedPaletteRows 4 0x2d001d02264055120)) [(0x248a77924560549746232856a16398a267545a63894891013103720, (packedPaletteRows 5 0x15a003a0454c02a4407102))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x68539347422807a95a273198653491a86445677586a471021601230, (packedPaletteRows 4 0x3d005620228407208)) [(0x516834a4893a25707a4937398146951378768a87a95642012051230, (packedPaletteRows 2 0x2b0815420))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x321549869447a26078635673a894593835968675231981021071240, (packedPaletteRows 6 0x174015880aa2015082a4415202)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x6748753392951a60365362987429587384764a97685581021042130, (packedPaletteRows 4 0xac405500aa4809202)) [(0x3417a7389298a5403467829315256a739678569847aa61021052430, (packedPaletteRows 3 0x27001a804d208))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x409574665338a19237a2a857011628977985a5938467a2314106420, (packedPaletteRows 2 0x1b100b220)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0xa674425863259a607a3891829475958a21186447536591037014320 (packedPaletteRows 4 0x8c4016100e900d408),
    share 0x35497249584805a719a826a89125364176458673a946a2013103720 (packedPaletteRows 2 0x16a00b402),
    share 0x4a369247a8680a54469759812a395a2167541783694892013103620 (packedPaletteRows 2 0x171015402),
    share 0x239454846580929276a38a29151a278467458793154a56013103620 (packedPaletteRows 3 0x3e200e810f402),
    share 0x3a188293974530726a8563978487946a5691597612a641024051230 (packedPaletteRows 3 0x57002a9009440),
    share 0x238a40338256a2749758a4879102751269983a46735071610651320 (packedPaletteRows 2 0x2b400b840),
    share 0x87a376849806a2952394aa97038145634167921a746641520517230 (packedPaletteRows 1 0x7a00),
    share 0x437a8295290756a354690867436713a961749a27481a61250412530 (packedPaletteRows 0 0x0),
    share 0x6a54968495504a84627239781a392518765418a3694a82013103620 (packedPaletteRows 1 0xfa00),
    share 0x684aa56589024a1679443987523952817654548367a972013103620 (packedPaletteRows 0 0x0),
    share 0x56319a78932a8073562897315a8a47364785258a946641026051230 (packedPaletteRows 2 0x2b1013840),
    share 0x5326863942a74039a175749836489736458a718a692671021052130 (packedPaletteRows 0 0x0),
    share 0x43257198647809867456a137595938215a379265a38371024062410 (packedPaletteRows 0 0x0),
    share 0x843a67569308426598a6739852237196173549573a1571024201460 (packedPaletteRows 0 0x0),
    share 0x45536648730a12269476a379483589a678a4a478592871021205160 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2308_4116 : Classical.choose (branch_form_goal 1 4 [644, 2308, 4116]) :=
  from_hybrid_multiple_tree 1 4 [644, 2308, 4116] treecertify2308_4116 (by decide +kernel)

private def treecertify2308_4144 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    reject 7,
    reject 7,
    shareMany (0x9873a70553a5678132a925968046976937a8a283697062110124350, (packedPaletteRows 7 0x470013400988049802480922049082)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x304756329656708a5897723459489713892305a6518922114104670, (packedPaletteRows 4 0xad0054c02a4115108)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x26798726580a3249a48741092597588065745413678431313501620, (packedPaletteRows 6 0x1b8013a00ac2054c0264055102)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x52381347988169726a6950747a91454675a89548623640123053210, (packedPaletteRows 6 0x2b4015408a98054808e2115102)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x35976496470825a3a4757305a946a31780496583914952112106270, (packedPaletteRows 1 0x15208)) [(0x30a7946678582431735449085743579a8509366839a952112106270, (packedPaletteRows 2 0x2b800d880))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x9054710a1484315986a3625907698a670584398756a582132a62310, (packedPaletteRows 4 0x7d0056201e8087202)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0x52381697a889217a4694630531574a4a7586954826a640123053210 (packedPaletteRows 3 0x3e202a8091208),
    share 0x40a67346595923176582350986319548840976863a4912121704250 (packedPaletteRows 1 0x15c00),
    share 0x905284a461283159a87272065a92847604851853a79536313706120 (packedPaletteRows 1 0x9880),
    share 0x231a8240796a7189a497308445716996075a746932a645132053210 (packedPaletteRows 1 0x7408),
    share 0x53671892018a93467aa956747a9416975802453a672642134052310 (packedPaletteRows 2 0x231015408),
    share 0x3a685697140437828a139704864537a9801436436a5961225205170 (packedPaletteRows 1 0xf880),
    share 0x36417832730a769147a65280a4892145837a9a54836645129052310 (packedPaletteRows 1 0x15840),
    share 0x89022474676a3985289a7045925627780564951384a531313601820 (packedPaletteRows 2 0x131015840),
    share 0x93074a626424599a215029a762975887056456137a4741313506120 (packedPaletteRows 0 0x0),
    share 0x51294a6608951a4789a5897692178478360586a3274643124052310 (packedPaletteRows 0 0x0),
    share 0x5621787409a81285a9a5490649a6179746857294a53643123053210 (packedPaletteRows 1 0x11880),
    share 0x94074218a3168769a530a945584719a704833a86947792152503210 (packedPaletteRows 0 0x0),
    share 0x066979545a2487a345372a6043729185379638a6194972110136520 (packedPaletteRows 0 0x0),
    share 0x5864a75609a421985a370825329748806745436987a972113103620 (packedPaletteRows 0 0x0),
    share 0x63748546075a29945a83502438297187639a4a96137952110138620 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2308_4144 : Classical.choose (branch_form_goal 1 4 [644, 2308, 4144]) :=
  from_hybrid_multiple_tree 1 4 [644, 2308, 4144] treecertify2308_4144 (by decide +kernel)

private def treecertify2308_4176 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0xa4765203914375a32a97269a487a148285647394781935010861520, (packedPaletteRows 4 0x6d0014c01a4403208)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3a659854a1426756812773298a986370846594a3615152013709420, (packedPaletteRows 6 0x2aa0154044a0124c0164411102)) [(0x3248a9766876452532878912a6a74960847571935a4491013501320, (packedPaletteRows 4 0x2e005680224053120))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 7,
    share 0x35776834a19246593a78841a75168493807465a5689642012901230 (packedPaletteRows 4 0x5e001e202a440f208),
    share 0x341957a86549863234877635298795507a837a63421a81021201490 (packedPaletteRows 4 0x9d00362012808d202),
    reject 7,
    share 0x234540983261734693219825a7574862758463a6594981010675120 (packedPaletteRows 0 0x0),
    share 0x93a45878263254aa5829542a1676497064854163589681013901320 (packedPaletteRows 2 0xb1007420),
    reject 7,
    share 0x61a92938402a547a618460292683a9856374a948615055310348120 (packedPaletteRows 2 0x1f100f420),
    share 0x267a5099849a125852417248a6a957266783546a749451010867120 (packedPaletteRows 2 0xf4007880),
    share 0x35a446712a71058921a66359488762946475648379a7a0213903120 (packedPaletteRows 0 0x0),
    share 0x483990772aa2853a312637548943562415a765a8471571060614230 (packedPaletteRows 0 0x0),
    reject 7,
    share 0x7906942253486329654075a168a741870465561397848121350a320 (packedPaletteRows 0 0x0),
    share 0x79239a45217068a142508296625a39568374976513a063410475120 (packedPaletteRows 1 0x15880),
    share 0x73156275689a786a3941293549381234578a9a45837572016041620 (packedPaletteRows 0 0x0),
    share 0x43a0835a659745749641768296a32879a8342835719871020213560 (packedPaletteRows 0 0x0),
    share 0x64508459367a8a49766513a22836799a41858354219371020215460 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2308_4176 : Classical.choose (branch_form_goal 1 4 [644, 2308, 4176]) :=
  from_hybrid_multiple_tree 1 4 [644, 2308, 4176] treecertify2308_4176 (by decide +kernel)

private def treecertify2308_4226 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x35476347805187949a6369230a48654a8a357979a659a2112052140, (packedPaletteRows 2 0x2a808f220)) [(0x3567549790923764a2836184305776488345a9186a9941221051270, (packedPaletteRows 2 0x2b4015420))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x386a208419a35426745994160a123687756384a6983082510931520, (packedPaletteRows 3 0x4508124415208)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 7,
    reject 7,
    share 0x538a27839960452a4298492301a7a65386735419a86071710541820 (packedPaletteRows 4 0x6c2026040ea00d404),
    share 0x4a86605a459234897425713906361827756384379a4032110971520 (packedPaletteRows 6 0x23800b840aa8055082a8115404),
    reject 7,
    reject 7,
    share 0x974a26a528397895426302791a25683aa6038737645370114156420 (packedPaletteRows 3 0x270017080f420),
    share 0x735a9816a857301348a9086243a7426389659a97645641224052130 (packedPaletteRows 1 0x15a00),
    share 0x34687856751a30945a630792156849a78349a669a849a1221042350 (packedPaletteRows 1 0xb840),
    share 0x26430a9598a2743952744a320653128667538446895391710861720 (packedPaletteRows 1 0x11840),
    reject 7,
    reject 7,
    share 0x3657389951a80841a302346a79758463476589a6945642112052130 (packedPaletteRows 1 0x13840),
    share 0x734539765a40681543182803769a26738657a48a594071220142530 (packedPaletteRows 0 0x0),
    reject 7,
    share 0x48823a7236a799376406a1938531948575084698a47645112051230 (packedPaletteRows 0 0x0),
    share 0x7962469038295365a45473186945687184a2033854a951271037260 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2308_4226 : Classical.choose (branch_form_goal 1 4 [644, 2308, 4226]) :=
  from_hybrid_multiple_tree 1 4 [644, 2308, 4226] treecertify2308_4226 (by decide +kernel)

private def treecertify2308_4232 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x4087a96766329783a5895910a347784a85046931458952112401270, (packedPaletteRows 4 0xad0036102a8407220)) [(0x30578639764905848573513a4672149a8a360546529961221201870, (packedPaletteRows 3 0x3e802a8095210))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0x3a5283794479a82926a82817657965560748815963a640113051320 (packedPaletteRows 4 0xae003e102a8089240),
    shareMany (0x45978736a6381974630a328157195486094732468a9951225042610, (packedPaletteRows 4 0x7d00560416804f202)) [(0x3697438a258a2908a30251694775a3847539413586a962116041820, (packedPaletteRows 4 0x7d002e102a880f202))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x9677613a219863a28448017956356458a937859472aa30120457210, (packedPaletteRows 4 0x4c0835011a8045220)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0x78a35472305182949281a9206835759430a67853764981614607120 (packedPaletteRows 1 0x5410),
    share 0x859548a729a34263a859607a514768760485a763814642113107320 (packedPaletteRows 1 0xb402),
    share 0x90386a4455a20967893247581a9a288674057863a49472113103620 (packedPaletteRows 2 0x170815500),
    share 0x3027952844a6718a7985394a2696817684056783591495213103720 (packedPaletteRows 0 0x0),
    share 0x536887a420798924a68a956317467367a305a532964790112145280 (packedPaletteRows 3 0x1f000b0805420),
    share 0x387a645760156a84781554209a76a473804a3523498951221302170 (packedPaletteRows 1 0x15a00),
    share 0x53124897489256a91a583a94750268a474657563918a40213703120 (packedPaletteRows 1 0x11840),
    share 0x62945a25943689a356818574127a427804651473659a90813107320 (packedPaletteRows 0 0x0),
    share 0x3a617348659708189704591a62936480367a487592397122520a810 (packedPaletteRows 2 0x1b400b840),
    share 0x322654897456875a92a537269194728674056893514470113103820 (packedPaletteRows 1 0x15810),
    share 0x27732455964a84296a9a3846014573a923563a65917650110137240 (packedPaletteRows 0 0x0),
    share 0x07697135453608a45793945872a869834a053854926961221201370 (packedPaletteRows 0 0x0),
    share 0x74a5014653678893544327a09668946807533a26758571221032140 (packedPaletteRows 0 0x0),
    share 0x5467461850934a9785036857a286a77a649143a9821371223201450 (packedPaletteRows 0 0x0),
    share 0x79631760875a43987a5a82491656838a950442a5863931223402710 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2308_4232 : Classical.choose (branch_form_goal 1 4 [644, 2308, 4232]) :=
  from_hybrid_multiple_tree 1 4 [644, 2308, 4232] treecertify2308_4232 (by decide +kernel)

private def treecertify2308_4240 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    share 0x70593a7a44238656249868049339687a8605747561a582112107230 (packedPaletteRows 3 0x4e80130815220),
    shareMany (0x364a57971918642527696a4371384585049779286a5481023053210, (packedPaletteRows 6 0x2b40138402a1035012a4405202)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x354468a71926374a835794a68973517309866215983182012065240, (packedPaletteRows 3 0x4e10168089208)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0x7493602a73a4682769831905915a82658473169857a055210831620 (packedPaletteRows 5 0x9c004a0425008e4407202),
    share 0x60948593a9a68245267871a409782613a3748943756481215701520 (packedPaletteRows 1 0x1404),
    share 0x80495265862349a3a876a904527a9876048591a3476462113501320 (packedPaletteRows 1 0x15420),
    share 0x437958a26035728a97a2049869175a8065747183945952113401320 (packedPaletteRows 0 0x0),
    share 0x23a85466839258629a924a7567182470846541a3968940113501320 (packedPaletteRows 2 0x2b8007420),
    share 0x3a57912763204289a38137565683a987a591945678a641026051230 (packedPaletteRows 2 0x2b8009402),
    share 0x23677404658021948925a2894397382639a67446735861051537120 (packedPaletteRows 0 0x0),
    share 0x533778182a652044983714593686a43785792746198641026051230 (packedPaletteRows 2 0x274015840),
    share 0x39845078225706a7428915394a54734a9386a391487971021631250 (packedPaletteRows 0 0x0),
    share 0x480252aa413968589790547686971267058475439a1963213104320 (packedPaletteRows 0 0x0),
    share 0x620a5685874291a69737140589274a706485947365a493213508620 (packedPaletteRows 1 0x15a00),
    share 0x7893a6a4927832357859430aa4129667548331857a68a0110641720 (packedPaletteRows 1 0x9840),
    share 0x73245a96256086951458749386375494376a3186972471021032150 (packedPaletteRows 0 0x0),
    share 0x43a566154890387a3556487212594a3964a87a34829972017021350 (packedPaletteRows 0 0x0),
    share 0x957646443720a23a584869576a31588596a7a278961571021031240 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2308_4240 : Classical.choose (branch_form_goal 1 4 [644, 2308, 4240]) :=
  from_hybrid_multiple_tree 1 4 [644, 2308, 4240] treecertify2308_4240 (by decide +kernel)

private def treecertify2308_4354 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    share 0x54a27397336280a76a828319a045946708597a57196641214051230 (packedPaletteRows 4 0xae004e20230209420),
    share 0x5769938743a2460485a335098793a8150a796418a94641212051230 (packedPaletteRows 4 0x8c4056101e8115404),
    reject 7,
    reject 7,
    share 0x569a452736320a9498353416708a7849a5475652479a80121761230 (packedPaletteRows 1 0x13a00),
    share 0x42696a78a538794378450a317629459a850a4643165951212031870 (packedPaletteRows 3 0x36801f1015810),
    share 0xa8347a65951a643417626584937385a286057459872970121208130 (packedPaletteRows 1 0x7a00),
    reject 7,
    reject 7,
    share 0x59478388352067469a017a6493315a9796a584a8745642121051230 (packedPaletteRows 0 0x0),
    share 0x7407169a58921544938165430753976a607584a4739351232806210 (packedPaletteRows 0 0x0),
    reject 7,
    share 0x06544a5321896a9714452089738a97349708a5817a6671232305140 (packedPaletteRows 0 0x0),
    share 0x789387431560941783236940a59346280a798528647645121052130 (packedPaletteRows 0 0x0),
    share 0x054656874281939a87690753a186174347068a59a649a1232305210 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2308_4354 : Classical.choose (branch_form_goal 1 4 [644, 2308, 4354]) :=
  from_hybrid_multiple_tree 1 4 [644, 2308, 4354] treecertify2308_4354 (by decide +kernel)

private def treecertify2308_4360 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    share 0x25782603195630a4a9868634a9759174a4870689421647312051230 (packedPaletteRows 3 0x4e1006900b404),
    share 0x75152436702a3989478289604a68a7a86579836a951642131051320 (packedPaletteRows 1 0x9420),
    share 0x4062a87a26314798935940382697488704a335946a7971215305120 (packedPaletteRows 2 0x2b100b810),
    share 0x341785769534a9647524069378a9488563a757a6821680121201540 (packedPaletteRows 0 0x0),
    share 0x347a356580856a9479825294017a61748a263989a36971210241850 (packedPaletteRows 2 0xf4007880),
    share 0x34697856348a50778439271094659a823687863529a9501212a1340 (packedPaletteRows 0 0x0),
    share 0x356793163826a075497a415932185498567a4a56298780210241630 (packedPaletteRows 0 0x0),
    share 0x3a6598728072941a365802a467643584359a45169a3961210358120 (packedPaletteRows 0 0x0),
    share 0x36749a67153895364a12850349a8478462a99516827480210251630 (packedPaletteRows 0 0x0),
    share 0x3685897624709974611420a685368579a8344a37519580212143760 (packedPaletteRows 1 0x15a00),
    share 0x0674a668959381447a83205769895a85014734591789a1232102360 (packedPaletteRows 0 0x0),
    share 0x4654566a3a307a8974072149857a847956a13178596851232012340 (packedPaletteRows 0 0x0),
    share 0x058486452914a975137620583a69576a089431a7684471232306150 (packedPaletteRows 0 0x0),
    share 0x01649673596824a5787459a306485aa2498768a2471872131301250 (packedPaletteRows 0 0x0),
    share 0x58066923a57404697572815a934a78976801a928314841234312650 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2308_4360 : Classical.choose (branch_form_goal 1 4 [644, 2308, 4360]) :=
  from_hybrid_multiple_tree 1 4 [644, 2308, 4360] treecertify2308_4360 (by decide +kernel)

private def treecertify2308_4368 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    share 0x9a24977814a860327a89502496159a6286547346a71065310351820 (packedPaletteRows 2 0x1f100d404),
    share 0x8715a69630384922684a79a0535786a4758952987a6643121051230 (packedPaletteRows 3 0x4e201e8409404),
    share 0x648965372a516303751938742a7498879651752864a941024012630 (packedPaletteRows 3 0x1e2017080b402),
    share 0x69324678596521738a481935428731308675519367a850214a04620 (packedPaletteRows 4 0x7c404d08268113404),
    share 0x275984956480a623a827127396752a8164718967435861030315420 (packedPaletteRows 2 0x2b1009840),
    share 0xa883399643274802967851a39416547a6a794276158645012051230 (packedPaletteRows 1 0x13880),
    share 0x9a42598567106a23912768794a574352841624a8395641030315270 (packedPaletteRows 2 0x23100f840),
    share 0x65840a51298a543364749605a92587431786287196a031320672150 (packedPaletteRows 1 0x13840),
    share 0x275347a62840115a294023984a857278645381934a7053610687120 (packedPaletteRows 1 0x15880),
    share 0x4aa7659852041956826094a164275309647a1843695537218107820 (packedPaletteRows 1 0x11840),
    share 0x5346432570598968a448962771a6943a7518891736a671020213540 (packedPaletteRows 0 0x0),
    share 0x59a83489367a2273895413867a9645410578825174a641026051230 (packedPaletteRows 0 0x0),
    share 0x318796723a94042a63743a6985694706875a794a258645121051230 (packedPaletteRows 0 0x0),
    share 0x74464692365078a9735018a2583a296785919581a47071320251630 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2308_4368 : Classical.choose (branch_form_goal 1 4 [644, 2308, 4368]) :=
  from_hybrid_multiple_tree 1 4 [644, 2308, 4368] treecertify2308_4368 (by decide +kernel)

private def treecertify2308_4610 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    share 0x7a694721345826a56318681a2507829a717a9575634a40134509320 (packedPaletteRows 1 0x5880),
    share 0x7299876455a042829851a3124976a62187640543a95453113603820 (packedPaletteRows 1 0xd880),
    share 0x238a0997869a3247248aa6420535261786537447683061510751820 (packedPaletteRows 0 0x0),
    reject 7,
    reject 7,
    share 0x57395747208a683a61098623143124894937a663745682115405720 (packedPaletteRows 0 0x0),
    share 0x3a826982570a4a9362821a906592651854983a67534460117531720 (packedPaletteRows 0 0x0),
    share 0x09673965a5a138734a61205847481a298605377436a941224502610 (packedPaletteRows 0 0x0),
    reject 7,
    share 0x267874a52439093a6805193784795a1645a7688247a643112051230 (packedPaletteRows 0 0x0),
    share 0x578667a085314369455924a368438597849706938a7961221702150 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2308_4610 : Classical.choose (branch_form_goal 1 4 [644, 2308, 4610]) :=
  from_hybrid_multiple_tree 1 4 [644, 2308, 4610] treecertify2308_4610 (by decide +kernel)

private def treecertify2308_4616 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    share 0x43978367a052894356495204a167653a847239a6839961210721850 (packedPaletteRows 0 0x0),
    share 0x1828a67394a093257826093a185469a76a789147586642351501230 (packedPaletteRows 2 0x1f1015840),
    share 0x4866499723a975883a2554762118a47604855783419190213506320 (packedPaletteRows 1 0x7840),
    share 0x9755628290a29746a7261a453859687865044a73159683113401720 (packedPaletteRows 1 0x15840),
    share 0x985427579298415896364a5172368a8764056143a58740213603920 (packedPaletteRows 1 0x7810),
    share 0x497649a96542832a5682057439387a780465578391aa81213607120 (packedPaletteRows 0 0x0),
    share 0x9876a26750249391758a495312187a67340515a3467542418308620 (packedPaletteRows 0 0x0),
    share 0x02a61479454a923367589072848a568709a44368a75971231501320 (packedPaletteRows 0 0x0),
    share 0x58967a742605a4a7310a36189519538079463958642961223402710 (packedPaletteRows 0 0x0),
    share 0x6747938592046349a503a62187389a8036954186375982117501420 (packedPaletteRows 0 0x0),
    share 0xa76869a07315434698548912a77a18896a044273596961223502310 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2308_4616 : Classical.choose (branch_form_goal 1 4 [644, 2308, 4616]) :=
  from_hybrid_multiple_tree 1 4 [644, 2308, 4616] treecertify2308_4616 (by decide +kernel)

private def treecertify2308_4624 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    share 0x294423a386708198a276a4972337982a73598475436981061604120 (packedPaletteRows 1 0xb880),
    share 0x82a4a224117495869175368a02384972647575839a4a90513703120 (packedPaletteRows 0 0x0),
    share 0xa679781252916a489a27324a5626986804754a13879783013403120 (packedPaletteRows 0 0x0),
    share 0x6938354a5a70169743249835924a685846a77a82156341012602190 (packedPaletteRows 0 0x0),
    share 0x468a72972204579658548692217648806475584317a693113501320 (packedPaletteRows 0 0x0),
    share 0x59484a73a5796a2675605a434316927604856753481931213801720 (packedPaletteRows 0 0x0),
    share 0x172759a2a094784a2339a4879165834269577849251643081501230 (packedPaletteRows 2 0x171015840),
    share 0x73661485403792985348372635786a9a6754465928a571021204130 (packedPaletteRows 0 0x0),
    share 0x646413373089a25a675a8629971526a85413597a843371029201460 (packedPaletteRows 0 0x0),
    share 0x64a324573051856793538a62348762a7984568459a7871021204130 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2308_4624 : Classical.choose (branch_form_goal 1 4 [644, 2308, 4624]) :=
  from_hybrid_multiple_tree 1 4 [644, 2308, 4624] treecertify2308_4624 (by decide +kernel)

private def treecertify2308_4864 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    share 0xa8563704958a26249896721a0324a861596a8767534811031347520 (packedPaletteRows 2 0x1f1009840),
    share 0x29823149a763541368a73986055a479817468679a42640152502130 (packedPaletteRows 2 0xf100f810),
    share 0x238a5798a56907234a6409517856433649a79417623461012731250 (packedPaletteRows 2 0x171015840),
    share 0x18794a3092687248a93460a771548397458a8a97251645321051230 (packedPaletteRows 1 0x15880),
    reject 7,
    reject 7,
    share 0x5964a78a536a52830138a79491768487096a4897125642124051230 (packedPaletteRows 1 0xf840),
    share 0x436a950746a5838967573a02a147236794858951624571021241630 (packedPaletteRows 0 0x0),
    reject 7,
    share 0x58a6706a973425981748a953936418792a058172a46642314051230 (packedPaletteRows 0 0x0),
    share 0x65358546809879646301927a72586a94358129a3715071420312460 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2308_4864 : Classical.choose (branch_form_goal 1 4 [644, 2308, 4864]) :=
  from_hybrid_multiple_tree 1 4 [644, 2308, 4864] treecertify2308_4864 (by decide +kernel)

private def treecertify2308_5122 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    share 0x4756945680312794763258034a3a984586a9711a769971220318240 (packedPaletteRows 0 0x0),
    reject 7,
    share 0x36a764404a125358a15703968448759387962a5876a962110237140 (packedPaletteRows 0 0x0),
    share 0xa698784037a413215659360a2748739686594247598962110528130 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2308_5122 : Classical.choose (branch_form_goal 1 4 [644, 2308, 5122]) :=
  from_hybrid_multiple_tree 1 4 [644, 2308, 5122] treecertify2308_5122 (by decide +kernel)

private def treecertify2308_5124 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    share 0x654a584538306922173943087a39a471a5989817a52071720214530 (packedPaletteRows 0 0x0),
    reject 7,
    share 0x54634977460192157653980a24687a45a869a316287971023253140 (packedPaletteRows 0 0x0),
    share 0x7713a62936428389454138a907847635726a19684a5642051501230 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2308_5124 : Classical.choose (branch_form_goal 1 4 [644, 2308, 5124]) :=
  from_hybrid_multiple_tree 1 4 [644, 2308, 5124] treecertify2308_5124 (by decide +kernel)

private def treecertify2308_5128 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    share 0x83675894a89750363a91094827465149a267a4217650a1230124380 (packedPaletteRows 0 0x0),
    share 0x96a7a45780594342860369217a36288537494315968962110731520 (packedPaletteRows 0 0x0),
    share 0x8746a9309254a468375792813a324884750a35a78649a2116051620 (packedPaletteRows 0 0x0),
    share 0x97346a70428513a18258602497698a8074a54896531972113506320 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2308_5128 : Classical.choose (branch_form_goal 1 4 [644, 2308, 5128]) :=
  from_hybrid_multiple_tree 1 4 [644, 2308, 5128] treecertify2308_5128 (by decide +kernel)

private def treecertify2308_5136 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    share 0x35667435450327a896495781217896987364a631892871021204350 (packedPaletteRows 0 0x0),
    share 0x5748a97639045148566538195826a746a729a362187372013102450 (packedPaletteRows 0 0x0),
    share 0x4815456735a68287496471239a83746905a1536a298371023201540 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2308_5136 : Classical.choose (branch_form_goal 1 4 [644, 2308, 5136]) :=
  from_hybrid_multiple_tree 1 4 [644, 2308, 5136] treecertify2308_5136 (by decide +kernel)

private def treecertify2308_5248 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    share 0x5846976a360585734a4a052921584738467a7361298471021231650 (packedPaletteRows 0 0x0),
    reject 7,
    share 0x55a0624358a874199386750246a927619a48749681a371027246150 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2308_5248 : Classical.choose (branch_form_goal 1 4 [644, 2308, 5248]) :=
  from_hybrid_multiple_tree 1 4 [644, 2308, 5248] treecertify2308_5248 (by decide +kernel)

private def treecertify2308_5376 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    share 0xaa472734923587528175960438965756138464819a3951020146270 (packedPaletteRows 0 0x0),
    reject 7,
    share 0x5972178a50442378a971803658a4360925471486795642316051230 (packedPaletteRows 0 0x0),
    share 0x8a791163970874960a98634554738a458a769618452643212052130 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2308_5376 : Classical.choose (branch_form_goal 1 4 [644, 2308, 5376]) :=
  from_hybrid_multiple_tree 1 4 [644, 2308, 5376] treecertify2308_5376 (by decide +kernel)

private def treecertify2308_6160 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    ]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2308_6160 : Classical.choose (branch_form_goal 1 4 [644, 2308, 6160]) :=
  from_hybrid_multiple_tree 1 4 [644, 2308, 6160] treecertify2308_6160 (by decide +kernel)

private def treecertify2308_6272 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    ]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2308_6272 : Classical.choose (branch_form_goal 1 4 [644, 2308, 6272]) :=
  from_hybrid_multiple_tree 1 4 [644, 2308, 6272] treecertify2308_6272 (by decide +kernel)

private def treecertify2308_6656 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    ]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2308_6656 : Classical.choose (branch_form_goal 1 4 [644, 2308, 6656]) :=
  from_hybrid_multiple_tree 1 4 [644, 2308, 6656] treecertify2308_6656 (by decide +kernel)

private def treecertify2308_7168 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    ]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2308_7168 : Classical.choose (branch_form_goal 1 4 [644, 2308, 7168]) :=
  from_hybrid_multiple_tree 1 4 [644, 2308, 7168] treecertify2308_7168 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2308 : Classical.choose (branch_form_goal 1 5 [644, 2308]) := by
  apply from_cover_form_goal 1 4 [644, 2308] [3088, 3200, 4108, 4114, 4116, 4144, 4176, 4226, 4232, 4240, 4354, 4360, 4368, 4610, 4616, 4624, 4864, 5122, 5124, 5128, 5136, 5248, 5376, 6160, 6272, 6656, 7168] [4, 4, 0, 8, 0, 0, 0, 0, 8, 0, 8, 8, 8, 0, 0, 0, 0, 8, 8, 0, 0, 0, 8, 8, 0, 0, 0, 8, 8, 0, 0, 0, 0, 0, 8, 8, 0, 0, 0, 8, 0, 0, 0]
  · decide +kernel
  · apply (Classical.choose_spec (cover_form_goal 1 4 [644, 2308] [3088, 3200, 4108, 4114, 4116, 4144, 4176, 4226, 4232, 4240, 4354, 4360, 4368, 4610, 4616, 4624, 4864, 5122, 5124, 5128, 5136, 5248, 5376, 6160, 6272, 6656, 7168])).mpr
    intro m hm ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (Classical.choose_spec (branch_form_goal 1 4 [644, 2308, 3088])).mp certify2308_3088 ht
    · exact (Classical.choose_spec (branch_form_goal 1 4 [644, 2308, 3200])).mp certify2308_3200 ht
    · exact (Classical.choose_spec (branch_form_goal 1 4 [644, 2308, 4108])).mp certify2308_4108 ht
    · exact (Classical.choose_spec (branch_form_goal 1 4 [644, 2308, 4114])).mp certify2308_4114 ht
    · exact (Classical.choose_spec (branch_form_goal 1 4 [644, 2308, 4116])).mp certify2308_4116 ht
    · exact (Classical.choose_spec (branch_form_goal 1 4 [644, 2308, 4144])).mp certify2308_4144 ht
    · exact (Classical.choose_spec (branch_form_goal 1 4 [644, 2308, 4176])).mp certify2308_4176 ht
    · exact (Classical.choose_spec (branch_form_goal 1 4 [644, 2308, 4226])).mp certify2308_4226 ht
    · exact (Classical.choose_spec (branch_form_goal 1 4 [644, 2308, 4232])).mp certify2308_4232 ht
    · exact (Classical.choose_spec (branch_form_goal 1 4 [644, 2308, 4240])).mp certify2308_4240 ht
    · exact (Classical.choose_spec (branch_form_goal 1 4 [644, 2308, 4354])).mp certify2308_4354 ht
    · exact (Classical.choose_spec (branch_form_goal 1 4 [644, 2308, 4360])).mp certify2308_4360 ht
    · exact (Classical.choose_spec (branch_form_goal 1 4 [644, 2308, 4368])).mp certify2308_4368 ht
    · exact (Classical.choose_spec (branch_form_goal 1 4 [644, 2308, 4610])).mp certify2308_4610 ht
    · exact (Classical.choose_spec (branch_form_goal 1 4 [644, 2308, 4616])).mp certify2308_4616 ht
    · exact (Classical.choose_spec (branch_form_goal 1 4 [644, 2308, 4624])).mp certify2308_4624 ht
    · exact (Classical.choose_spec (branch_form_goal 1 4 [644, 2308, 4864])).mp certify2308_4864 ht
    · exact (Classical.choose_spec (branch_form_goal 1 4 [644, 2308, 5122])).mp certify2308_5122 ht
    · exact (Classical.choose_spec (branch_form_goal 1 4 [644, 2308, 5124])).mp certify2308_5124 ht
    · exact (Classical.choose_spec (branch_form_goal 1 4 [644, 2308, 5128])).mp certify2308_5128 ht
    · exact (Classical.choose_spec (branch_form_goal 1 4 [644, 2308, 5136])).mp certify2308_5136 ht
    · exact (Classical.choose_spec (branch_form_goal 1 4 [644, 2308, 5248])).mp certify2308_5248 ht
    · exact (Classical.choose_spec (branch_form_goal 1 4 [644, 2308, 5376])).mp certify2308_5376 ht
    · exact (Classical.choose_spec (branch_form_goal 1 4 [644, 2308, 6160])).mp certify2308_6160 ht
    · exact (Classical.choose_spec (branch_form_goal 1 4 [644, 2308, 6272])).mp certify2308_6272 ht
    · exact (Classical.choose_spec (branch_form_goal 1 4 [644, 2308, 6656])).mp certify2308_6656 ht
    · exact (Classical.choose_spec (branch_form_goal 1 4 [644, 2308, 7168])).mp certify2308_7168 ht

private theorem checked : E19OutsideMaskedGroups0.H2 := by
  apply (Classical.choose_spec (cover_form_goal 1 5 [644] [2308])).mpr
  intro m hm ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl
  · exact (Classical.choose_spec (branch_form_goal 1 5 [644, 2308])).mp certify2308 ht

end E19OutsideMaskedGroups2

namespace E19OutsideMaskedGroups3

/- Verify a bounded group of outside-star outside-star colorings. -/

open E19OutsideBoundedCoverage E19OutsideBoundedTree
open E19OutsideHybridTree (from_hybrid_multiple_tree)

private def packedPaletteRows : Nat → Nat → List (Nat × Nat)
  | 0, _ => []
  | n+1, bits => (bits &&& 8191, (bits >>> 13) &&& 15) :: packedPaletteRows n (bits >>> 17)

private def tree1284 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    branch [
    branch [
    shareMany (0x236a8077859ba7324130869958a14104759264a76413526051230, (packedPaletteRows 15 0x5d08128207408b910248426410f140889024442220570a098445c0c2e049300c)) [(0x13929a706a45a76b8457093758163b58a486a9716432621051230, (packedPaletteRows 13 0x3c003a4014880a4041140989044442621110904841441402088f00c)), (0x246b0895348189763279b649b543779b8a5124b86431512052130, (packedPaletteRows 9 0x15402a9010450022215102a84154108e0615012))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    color 0x719a3482520856374a6830547958794912a918369a61207632150,
    color 0x84a966243201292813a60587459a863a89158a967914305315240,
    color 0x35416253938a7989a209a7843a62873057284a654761214065130,
    color 0x80927541a491837a836508735461a4658786a9546a12320374210,
    color 0x935a7784586506419a09624782a3594485678a358412310263190,
    color 0x23771864019a7453a7a690248542386979a814576413526052130,
    color 0xa370683459675258a14a29806297498766851a437912103163520,
    color 0x47816324946576a987189a529a183a846827a3465a01302362710,
    color 0x375066438a0912689a89a56735a789446733278497121251052a0,
    color 0x394866573a7017628950a3694894608a32a398474712124103260,
    color 0x268a5769407651573a34086928a7449868a146323451712082150,
    color 0xa39258795610486a50a64877a1365074846817a39812123703250,
    color 0x958323a6320488a9214270a96768921a634467350615170147320,
    color 0x7a643260568072978437948a6456394a7538a7218a11502135260,
    color 0x4169a31240568698458037a3752948916724a836a851207362150,
    color 0xa91347604567a35627a98048a23746879759421349135210521a0,
    color 0x3652467897874156485306992647aa98513985475701213023160,
    color 0x65a7459029762a147326a3809392a617a68467358914105315420,
    color 0x745392808629729a3751069a83564a317364a5878a11402745290,
    color 0x578aa3663067549815049868a397419a59417a353421724502160,
    color 0x356aa94034a634567296803213749987669527148415102712530,
    color 0x32466534a5896513594706aa78452138973296a18701207124350,
    color 0x458697a0687937a8a904651625394896117962383a21203152740,
    color 0x58498a205648732654970185a26793a798554736a712301361420,
    color 0x6a21396788940a67540487569346551874398a719712320513260,
    color 0x35987426907568675303784286154a91354192364611204382970,
    color 0x58763719aa058346268049585a6234679632987a0a11320952710,
    color 0x362495348717a58167049a38397a558941486795a702126106230,
    color 0x67459131408a126808759633a92575a76758a6248a23201645130,
    color 0x3594767410879864546a092a63495875228593670612301253140,
    color 0x3594304487567825560781a2a58368a17a1467927612306213450,
    color 0x24056759417369a849586076879a3a81557839618612320315240],
    reject 2,
    reject 3,
    branch [
    reject 2,
    shareMany (0xb93247a5906a247906187431753a88b695a741296436512051230, (packedPaletteRows 9 0xf840392054882a240109048443c112a0611024)) [(0x839a14925b02547304398765913687694b6749a16476512051230, (packedPaletteRows 10 0xe8817402b901144802221510848605c20ae024f00c))] [exclude, exclude, exclude, exclude, color 0x59842a30643719a049a678726839a8646479564183217502130, exclude, color 0x59248963a0376190a1975454627459a4523766411723a052310, color 0x72b892365846a9589ba3a981341786571269464013542501230, exclude, exclude, exclude, color 0xba293a50b846548a2063678139847b564ab1906123105142530, exclude, reject 2, reject 2, reject 2, reject 2, reject 2, reject 3, reject 3, reject 3, reject 3, reject 3, reject 2, reject 2, reject 2, reject 2, reject 2, exclude],
    color 0x3a6412719507838234a03854679138a4978a65296452176501230,
    color 0x549039687a23642387a678504812975a956765386714201521340,
    color 0x45627052937801835639568a46498356aa1629478711237042150,
    color 0x864523a20514a9a87656807472518965a78a6534a711237042310,
    color 0x25684387935049148a74290a3a8632708649a26864115a9052130,
    color 0x2793a4866845a5362710943788a1653a794a81266407512501230,
    color 0x2518439a3867094317074219a25987a86a978456641a532052310,
    color 0x32a4757893782876a363914a913451a2791856476402549501230,
    color 0x56708249a28503a297296a871783261468a57634a814305134520,
    color 0x758364aa5240883746471809a46530627298a3759a12315071240,
    color 0x1367478835a0229563a379857139694a8a2891766402516051230,
    color 0x5683745071a49356270a684a9687395744275a698911302432510,
    color 0x68792a382077681505789633a54815a49196a754a443102169230,
    color 0x3850762940a8124859496735aa794836275635785712134106290,
    color 0x148829356234a9756401476836a797028a5618796432591051230,
    color 0x14973a25639a79582676843a15948204786479216403581051230,
    color 0x9387a268709a15646a80943294876457354a98320415120132560,
    color 0x89751645a7072643a380749319786098445a19866423162051230,
    reject 6,
    reject 6,
    reject 6,
    reject 6,
    reject 6,
    reject 6,
    reject 6,
    reject 6,
    reject 6,
    reject 6,
    color 0x5207746a8239468a8349605391587a974279145a6413162501230,
    color 0x6587594078a39a5103297484a912395782753891a314a23102540,
    color 0x35769542a8786412a467809289a31967447356910612305143520,
    reject 6],
    reject 2,
    reject 2,
    shareMany (0x216837919730a56343a728489a075946a896a758126645142051230, (packedPaletteRows 8 0x2e0046802a404114098504c208e0609012)) [(0x246389718310a86327a549a7460533a84796152a648645127051230, (packedPaletteRows 7 0x4e4026600114098884c40a21415090)), (0x2364a8319710825a47532aa860374a8463681476895645172051230, (packedPaletteRows 6 0x27101348008604c28261215012))] [exclude, exclude, color 0x7415906832a35a7496418827409373a680a8627a6412591052130, color 0x286433811745a8627329579a369a783989175a486405126501230, exclude, exclude, exclude, exclude, exclude, exclude, reject 2, exclude, exclude, reject 3, reject 3, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa29345160644852938a97565870491a4877a6537a96651201821340, (packedPaletteRows 7 0x1e802b10054202a041cc00e4411024)) [(0x48a96054734a7132937186657804298654589757926691230215340, (packedPaletteRows 6 0x238015240a8a054302a0915044)), (0x69107394a34842357235a95678044a215659787986a751201821340, (packedPaletteRows 5 0xdc006c805620230813408))] [exclude, exclude, exclude, color 0x247758618a0a6392352a939078686349587184676415124051230, color 0x369725648a0a567973840368a4389218397891349712125102560, exclude, exclude, reject 2, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x37926583473a24190a846069785318469387817a264649125017230, (packedPaletteRows 9 0xb900ac20549002220b108588154302a0a15048)) [(0x249861439a3a372085a9606987533a5749685876214687120154230, (packedPaletteRows 6 0x2821514018844c20aa0a15042)), (0xa95125673420739487a9668039a47638a164418a725892105415230, (packedPaletteRows 7 0x57000f10134089a0134841621010c0))] [exclude, exclude, exclude, exclude, color 0x637a3257847920866537098651a5643a74891a538a19402194260, color 0x1493a9827283a9065463367487813457956741296402518051230, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x8a1063a995254716a38470756865214940672657834791283402310, (packedPaletteRows 7 0x1e40269015408aa011440a6104b044)) [(0x72a36952831047189496a5706a694175467a5687234a91235042310, (packedPaletteRows 7 0x462022900540898810430221101044)), (0x8943a25163256a401698a56708415697095aa829534791238042310, (packedPaletteRows 3 0x14422a204d082))] [color 0x4560a62371397548468a0976a387a568072a89249712314203160, exclude, color 0x83952a749a64a9575814876507a3862a942691830612103123450, exclude, exclude, exclude, exclude, exclude, reject 2, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2578331a493a6470915477820693a9682508a74768a641521052130, (packedPaletteRows 7 0x46802a811122098901c42121209088)) [(0x50187283498a349739a15940a3677a2465a069296a5641271502130, (packedPaletteRows 5 0xb900891044842241090a0)), (0x2483786a5a3370469a1577062893a293450a466479a641512502130, (packedPaletteRows 5 0x134204a0844c0222411108))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2483a59471a6973283679109834aa7164849912a657640528501230, (packedPaletteRows 7 0x1e801f100940239042c4806220b108)) [(0x2785137a4623674a83427143609aa56938679a28157640518051230, (packedPaletteRows 5 0x1340259104c80921109082)), (0x23a417925766794aa835210a39878976434a9268154640518501230, (packedPaletteRows 5 0x7c003a4054481e204b088))] [exclude, exclude, color 0x3a18798aa724639725433407845316aa729174566410562051230, color 0x49562879876403a35438a207626719873728a3150315104152460, exclude, exclude, exclude, exclude, exclude, exclude, reject 3, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x5899a2314716a098378650645a7127a675a8a327948641243502310, (packedPaletteRows 5 0x11c000a084c882642090a0)) [(0x23948879561307a4a713908a1294624876899465a87641523502310, (packedPaletteRows 4 0xaa101d0082420b0a0)), (0x2895a31646a36807954a101982a672497986a379854641523052310, (packedPaletteRows 4 0x8e0025200e2401090))] [color 0x45762765a653487318a508739a44a988065a14659321123012670, exclude, exclude, exclude, reject 2, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x1725a46937a397a2852363184a963718269aa862957640518051230, (packedPaletteRows 6 0x1e840930059042448122109102)) [(0x3a84a623163479152975865873548a9398a68569a24790102146230, (packedPaletteRows 5 0x542049100c28061103082)), (0x1364973a5277432989264a6483a175682a749281a57640581501230, (packedPaletteRows 5 0x74803a042480a6204b0a0))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa95067829221486a384968a91402473a8569a165437541307137620, (packedPaletteRows 5 0x15a007c8016100e8413408)) [(0x94a283257284601a534967896052a97852698456734051103147320, (packedPaletteRows 4 0x3c803d042a4115108)), (0x28503698a7a729159a42873a4205362794483a47536541106136820, (packedPaletteRows 4 0x8e003640268415140))] [exclude, color 0x1427682965a389798543948078531460269a96416432571051230, color 0x4785936630a51724a96a08547367489836598a639521214208170, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa288667a374950123429a7a9806564539a675972684051105147230, (packedPaletteRows 5 0x5c004c201d080e4407120)) [(0x6798a27353482096954a8a67801345635a173a61759031402147280, (packedPaletteRows 4 0x2c804c880a2405102)), (0x5943a279377258a9a36126a73809654386574826a15061104154230, (packedPaletteRows 2 0x278013402))] [exclude, color 0x7935193672869a434a28863795463406782749516401512051230, exclude, color 0x9683a57791782259185048397356443a77429651a301620146280, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x183a6374865298037526a4397841589a96472a91746640521051230, (packedPaletteRows 7 0x56801e8411402a9803c880e2407108)) [(0x2a15647386835902384673796a94813a74961928a74640521051230, (packedPaletteRows 4 0xae002c8816410b202)), (0x1577a831210643782394a68097a946759a81485a921643526051230, (packedPaletteRows 6 0x23200b420aa0414881e4051108))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x69378a522a375498453529470687615a467226a7918041103162350, (packedPaletteRows 5 0x13c00ac8045022a2211108)) [(0x72a92697863680a945389420564561a75472a385217051103142360, (packedPaletteRows 5 0xfc003c204c82264051110)), (0x98a0728337549876564a291403645a933a717346a18461502152790, (packedPaletteRows 5 0x59006a0454840a2105102))] [exclude, exclude, exclude, color 0x72986543a21044965079863463195095a67125849a31182507230, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x8769a12373340925648085796339854148966a78124a95102167230, (packedPaletteRows 4 0x2a103d02264043120)) [(0x7249a493833a051762a0856973358149589aa978124866102174230, (packedPaletteRows 3 0x1700126015102)), (0x7a2654a343340929415068597337968558a498726a4891102176230, (packedPaletteRows 3 0x36802a8215408))] [exclude, reject 2, reject 2, exclude, exclude, reject 3, reject 3, reject 3, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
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
    share 0x5373872896524aa45730a8397681a6434085264a185641126051230 (packedPaletteRows 2 0x270813440),
    reject 2,
    reject 2,
    reject 2,
    reject 2,
    reject 2,
    reject 2,
    share 0x042593646769a372159694850a35a78258348a74153a71210324160 (packedPaletteRows 0 0x0),
    share 0xa44665250375985694a730896128376a9185398124a871207132460 (packedPaletteRows 0 0x0),
    reject 2,
    reject 3,
    reject 2],
    reject 7,
    branch [
    branch [
    shareMany (0x4931625048a76520658947193565ba874827a493b532101473260, (packedPaletteRows 11 0x4d0822805522089010c480620550a008483c120a0895030)) [(0x92486098751872aa05486573ab47b649136a1927b746132103250, (packedPaletteRows 12 0xaa082d020248092025884444086140d088384104112a0287012))] [color 0xb5a74806379875607568468459453969381b215232110492370, exclude, exclude, reject 7, exclude, reject 7, reject 7, reject 7, exclude, exclude, exclude, reject 7, reject 7, reject 2, reject 2, reject 2, reject 2, reject 2, reject 3, reject 3, reject 3, reject 3, reject 3, reject 2, reject 2, reject 2, reject 2, reject 2, exclude],
    color 0x3149085763590a97617a38246149a67305267a494722154032510,
    color 0x68904a737698537856576042157849432862694a5813201421370,
    color 0x39565142278a0a45796495373a46964254a168578702117036290,
    reject 7,
    color 0x49602854507968a4939873765a1678509a18734579132a1503420,
    reject 7,
    reject 7,
    reject 7,
    color 0xa79256a640928671905967493874534728a862a34513105183290,
    color 0x314676856a40a58394209a695639584378a413950722101352860,
    color 0x6375884056794983107659825641986a7a6915387524123102340,
    reject 7,
    reject 7,
    color 0x527979306795a84266480a5315784148936a14294a83152013270,
    color 0x82a7a644530818673068954719a659a7831587629754132012340,
    color 0x68a4a5305796369a7760412569494815a74a51395823102142360,
    reject 7,
    reject 7,
    reject 6,
    reject 6,
    reject 6,
    reject 6,
    reject 6,
    reject 6,
    reject 6,
    reject 6,
    reject 6,
    reject 6,
    color 0x35866749059a571276384a9483654830248152391702117342560,
    color 0x3929164405a8a79120687546573a9689178a59238a54123103240,
    color 0x24845970583652a63a801796a31a5679458914a70613202174530,
    reject 6],
    reject 2,
    shareMany (0x8297a92416440653a731505867485a975a893697a82576132102340, (packedPaletteRows 8 0x8c8046202a840121098a04c48061055030)) [(0x42685a247949067339a15057864895a4786967391a25a1132102340, (packedPaletteRows 7 0x4680224401210890154441a204f0a0)), (0x562a92748a47830917693057864915766a893186542984132012370, (packedPaletteRows 6 0x174015300a91054842a4041090))] [color 0x7659334852380794185a770564a21956a381a783a824121402350, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3675126378984905a385656704427816047985849a39a1212041360, (packedPaletteRows 8 0x5d001e200f0095420a91014481e1415024)) [(0x512398a708465a499815365074a94258470a81789a3742132012350, (packedPaletteRows 8 0x3d0055021a480d140686034121a0893024)), (0x6835148629490436359a860574a9821704a285a7958751213201360, (packedPaletteRows 5 0xb240a90424422a1113044))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x8365473a69205867a8915479061762a4a9489a24138472103182360, (packedPaletteRows 9 0xba003a104d0096600124059042c809e240f102)) [(0x86237762439086575491aa405817592459689584136a92130182370, (packedPaletteRows 6 0x13100d4800a2035020e440f120)), (0x547326918a1057867a9439804612579469589842735a82130652310, (packedPaletteRows 6 0x138007a000a2034421a20510a0))] [reject 7, color 0x3576479248a058629765685712a3917a8a8912439a10243103460, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 7,
    shareMany (0x687134253925087619a740989a76120a967879a8536a82134604320, (packedPaletteRows 8 0x4c802d100660032024884244096090b044)) [(0xa4983975341567085a1689401a685205976472469356221320a4380, (packedPaletteRows 6 0x2340158047a010c8226210f082)), (0x74a53a978530685796417a899513a23298071892643682114203450, (packedPaletteRows 6 0x138001440092054502a2051088))] [reject 7, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 7,
    reject 7,
    reject 7,
    shareMany (0x5364993a2504768891567862946a28752897042873aa71113042360, (packedPaletteRows 6 0x13400b8043a103d04022813108)) [(0x45327a89266835a81a730746959a6154390487453921a7121042360, (packedPaletteRows 5 0xbc009a0444880a4101110)), (0x97a842657304679129a66930843879154385766132aa55112043290, (packedPaletteRows 5 0x11a002c803d08226011220))] [exclude, exclude, reject 7, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x49629354246389a185a90576847684a806918a176527a5123012340, (packedPaletteRows 6 0xf20034209a011c48022207102)) [(0xa381295464596076793506578418647481954578932872123012360, (packedPaletteRows 5 0x7c00ad004e402b0083202)), (0x5a412384794597073895075684875a8a6194916a432692123012370, (packedPaletteRows 5 0x79005c0255082a8201110))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x43612894710756894835075665a194a597485867439782123902310, (packedPaletteRows 4 0x3e005601024803220)) [(0x352894a25406578a938604979a157417956278a6935682130712340, (packedPaletteRows 4 0x4c804482022809120)), (0x93482a74a105768461370689675194769a5818a9637582123902340, (packedPaletteRows 5 0x7c00092044882a2815108))] [reject 2, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 7,
    reject 7,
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
    share 0x63923874207597856205896497615a156a78a6971835a4123103240 (packedPaletteRows 3 0x46200e8115402),
    reject 2,
    reject 2,
    reject 2,
    reject 2,
    reject 2,
    reject 2,
    share 0x94837564655792068a12064983317496a5781a58732a72101234560 (packedPaletteRows 0 0x0),
    share 0x73549566a9084643a805849142a1533619a88a92763271202135640 (packedPaletteRows 0 0x0),
    reject 2,
    reject 3,
    reject 2],
    branch [
    branch [
    color 0xa795807413860924368591a73a68769a026187546412342051230,
    color 0x458892101a42762573608547964a8316875a35899a13204761320,
    color 0x8579aa86906574a67504689247913598a3825a477911220142560,
    reject 10,
    color 0x597487a053a6745986085a2956829467163721948611203142350,
    reject 10,
    reject 10,
    reject 10,
    color 0x354a5872a793463593897194378965842781a5426702110241530,
    color 0x52a624850679941a33049588756a379852483247a411630972160,
    color 0x3a5648a829371386946790a493696a2587152a480751201245130,
    color 0x3a445763280917a56a3798732a696428515987a40761201245130,
    color 0x3146528739a94737609484a35688672a99876a250751201246130,
    reject 10,
    reject 10,
    reject 10,
    reject 10,
    color 0x78484a06619829753a239069a6823537a81367543a12504514720,
    color 0x729569059768467233a870135648a195751a4729a613402415230,
    color 0xa875599105787648a036524675346937139267486811220342950,
    color 0x7459980881393565267042641576457383952748a816102742910,
    color 0x3245766839953875783a416a938a6719589714564702102156230,
    color 0xa86753203467a820589634a568738947171236849315120471250,
    reject 10,
    reject 10,
    reject 10,
    reject 10,
    reject 10,
    reject 10,
    color 0x45a463865067738a42a704598142a86971758a360632110251340,
    color 0x3425589170a69716901a445a6788562797a496250613203245310,
    reject 10],
    branch [
    color 0xa48703183367095362579a48a546968a021897566412124051230,
    color 0x964253a89439038576570647196580a7184768a5a511223012390,
    color 0x5394843950658716a3096746a214379582759148a311220872560,
    reject 11,
    color 0xa740982593814293867502584a945a681635a1748916203165320,
    reject 11,
    reject 11,
    reject 11,
    color 0x3a54748537a994a1665982963841682358235a176702107125a40,
    color 0x48a926370659a369469547872a853358706587425811312402190,
    color 0x8692954407695a738108a595974a7863171685344a31220312690,
    color 0x3459247307656835a3897896573a6850278596246711214204130,
    color 0x3a4845693728534967a0165987a16298471a96840751203216350,
    color 0x65a97208a24727a84418609394a287493a5476358915301351720,
    color 0x6a90249157862659a458701467334a795827349a7a11302354210,
    color 0x35495718a73563a899864765234260578426a7958701214062130,
    color 0x2894580661a84675a92037219453a954897a6548a813102532610,
    color 0x3a455778692346569825717682446780a95136a48702113041320,
    reject 11,
    reject 11,
    reject 11,
    reject 11,
    color 0x3946a843a08643772049567984525796151a79680712103521340,
    reject 11,
    reject 11,
    reject 11,
    reject 11,
    reject 11,
    reject 11,
    color 0x95764a5a4850a762813087521537a6198843762a0631204213450,
    color 0x24567695808795aa1076249732a65349838a95740612301341520,
    reject 11],
    branch [
    shareMany (0xb7984924036287508795334b567a59468156328458621103b1270, (packedPaletteRows 11 0x56011e900141099104c8206404d120282254092a028700c)) [(0x481b73586021a593409a8674159957463a6928450623102543210, (packedPaletteRows 14 0x270091408aa010c901a4117140b8905c442e2115102785034221e1047012)), (0x49618b350773b815017bab524a8a59487287b3a40613220452310, (packedPaletteRows 16 0xac024d201e84134109a044d009a480d220690834821a404310838222c0c16025700c))] [exclude, exclude, exclude, reject 14, exclude, reject 14, reject 14, reject 14, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 14, reject 14, reject 14, reject 14, reject 14, reject 14, reject 14, reject 14, reject 14, exclude, exclude],
    color 0x495a3862348a97391252760a769a567846a485190712103146320,
    color 0x9860a74689573238565680451768a354a79794524713201291380,
    color 0x256340875329aa783297086945716705881967456411326051230,
    color 0x3578a49061347698a9a738423568a590778291566411226052130,
    color 0x93404572167a389645870716584859362a9526846813201295370,
    color 0x52a40a965a9731968937805745a63894a628624a6413271052130,
    color 0x53269a7708a97a253067854189743869549125638923110561270,
    color 0x52a7a48934803651997605a4a7207a42585937646412193052310,
    color 0x347190263478257a49a088a9172a5097471536946452183051320,
    color 0x325a870498565a293940a78714392463718897a36711205341520,
    color 0x51987a2a4509437820894366a979685a1a5218676433124051230,
    color 0xa7964854138037505926432895798a67426574988711302462130,
    color 0x3145965274236a8780569a531988635a747165936702104931420,
    color 0x40969726a573a5764568903749a613a417532a848713120159260,
    color 0x325a830473695867a765983916a9652081a987246742114051230,
    color 0xa98826753940526987a8414769249675835187a96402113051320,
    color 0x7123942a3087975068954479a86a348758512a935964102a31260,
    color 0xa7223490428a62706795343176895348a18a397457681109a1260,
    color 0x3a598674258a4967503a5985796232603784a7626712114031450,
    color 0x38596914a072a691523a867768976584154637890742103143520,
    color 0x37289a5740324872509a616857905897aa3178656426113501320,
    color 0x2974536a832423a0698541a4587a40673741a6933586112071280,
    color 0x4923a79023783a505976413754827498a6a248738a58110491250,
    color 0x65582647210aa9415703692938746395781657340412140738520,
    color 0x5847258209a1378960935615673a3758463248579711420634210,
    color 0x5a29a702634875632409a395a4747a95884a19576418321051230,
    color 0x276958849a107547a0863a6147335764842873590813102462510,
    color 0x36a6294598739464768258a157695780415874395702113401320,
    color 0x26480856295289a74a036a7518415748698147a564331a2051230,
    color 0x361a4709287a8a623984635759164670a21a89576453192051230,
    color 0x549786382969413376508a8567445a79221785640613201245130,
    color 0x7a8132698a923760986544a639716057828597416451342051230],
    branch [
    color 0x37956470448291a68786a504349a76a232831567a751201235140,
    color 0x6941a9206897a32567760542578145709868a3967813213051320,
    color 0x389574647540829a5631964647392671a1628597a701223013540,
    reject 14,
    color 0x892a39745012a264970656a5874749a81a1958745713203418320,
    reject 14,
    reject 14,
    reject 14,
    color 0x3754a59458179a7263a651967a586319426348a76702102134250,
    color 0x382405135a68793a54073969a8763a64185468756711220542130,
    color 0xa323854807696a91497605361941485a3498a7317951220532860,
    color 0x36a51467402938908457a7a9863968235293a8568751201236140,
    color 0x3914756a8aa152865034986a193469385249865a5702102346210,
    color 0x904768a3569886927782a05253791657198756343a12140154620,
    color 0x57934a2802856319480564a5463a6983734871694911720637250,
    color 0x38a45373457819786563457269a960a8424815696701221042130,
    color 0x6085764397a864728a053759821a965735724a393a14120152480,
    color 0x3894537a65a3786498735145638569407271a8466702112041230,
    reject 14,
    reject 14,
    reject 14,
    reject 14,
    reject 14,
    color 0x35548468909345a20a85618965aa67294791a6344702113621350,
    reject 14,
    reject 14,
    reject 14,
    reject 14,
    color 0x865234708356819097654a2976436978515297639741201352140,
    color 0x31276a89039a9754126984a4a83757809a4712856451324052130,
    color 0x8a467545985928624801a9632a765a4983a951670612330143520,
    reject 14],
    shareMany (0xa930947a862645937a612578603538a78a596823914341124108270, (packedPaletteRows 7 0x161026840f22048902c441e140b012)) [(0x93a174856986247a2569407865349a8340797832594a55112031260, (packedPaletteRows 5 0x7c006a400c8082220f082)), (0x90a3462a452587937921a5687047546a64898465213a31130186270, (packedPaletteRows 5 0x13a002a201c881e140b030))] [exclude, exclude, color 0x43a65081a094a535724975068383957708917a848321124971250, color 0x27a18359587142a6451756736a83936a88276934a604102348210, exclude, exclude, color 0x54264281693543729585067493786328971954839701107831260, color 0x7358645049a24384791a56780383a6736899a514a821102195270, exclude, exclude, color 0x49635218392706789575086489473843921674830351102461250, exclude, color 0x523748198064a9379824a075593a895a8815a7296431172051230, exclude, color 0x694943a36870485472708563876a573695a617940521120391280, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x45706394847328a96821a675042a5716a5198439854981203165320, (packedPaletteRows 7 0x56010e2405108786044221e088d024)) [(0x974058a4583796216329a675042a819441a78659348a81203165320, (packedPaletteRows 6 0xf08138047a40150222240b088)), (0x35405a148969283a98271675042a6941467a8539854781203165320, (packedPaletteRows 5 0x15900a9801442221113024))] [exclude, exclude, color 0x50472374489356787695605845982680174981649612123102350, exclude, color 0x469765247014568198a809738194787a562537929821330213540, exclude, exclude, exclude, color 0x98a05247441795719a56804a9812548a276397866732103258310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x28637a160995348a75892790641a534780a941a7628645321051230, (packedPaletteRows 10 0xb40159009c204520228109402391024409e1413042)) [(0x524973a546790385854279a7631769346a98a316825630112801270, (packedPaletteRows 4 0x2e005500a64049082)), (0x18752a63724538202649849875391746897595741a6640316051230, (packedPaletteRows 7 0x5640228111402a98054482a2113082))] [exclude, exclude, exclude, color 0x5284a7139327908835a4178a95694967a9a127546410342051230, exclude, color 0xa6497253339204a682586731847966a7332197545980115041280, exclude, exclude, exclude, color 0x619985074a063a837567854371689789a8251a735320132a91260, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x8a3063247297826a5796568704175a94519864918534921031532a0, (packedPaletteRows 6 0x2b80119009a2055040e210f082)) [(0x83a0713492a9427856975786046958a1459778924634621031532a0, (packedPaletteRows 6 0xe8115240a8a00c409a1115050)), (0x34826859a97904237a38068754951a482a971a54763576110361280, (packedPaletteRows 4 0x4e003c900a4041110))] [color 0x37498a240a953829a58587064831794709a629434512115037280, color 0x5364807192a872619a7875304a684956775268496412143053210, exclude, exclude, exclude, color 0x57346320296a7a953607854183974439684169239802118541270, exclude, exclude, exclude, exclude, exclude, color 0x58694230a94721315a9658704398a869579a8253a712107458210, color 0x7484a2390892a47387676546579a3608419254635a02115681270, exclude, color 0x892450aa365943a65657804543a91729648612737621108138250, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x62a053148673928539275760a7854197458658671a4481203196320, (packedPaletteRows 6 0x270085408a90454420e2055088)) [(0x495083148663425a392475602a7851567a84786a194a91203178320, (packedPaletteRows 4 0x9a4015020e204d048)), (0x3410925479a8613478a657609851a75a94868369524641203285310, (packedPaletteRows 6 0x2a8809408a92014421e1055042))] [exclude, color 0x6340953442892a6687a75608a7251a5849861734a772103184320, exclude, exclude, exclude, color 0x536918934318086a9057625a1897a5386692537408a1220762310, exclude, exclude, color 0x82706146aa82449876570498217749a869376814a531203196320, exclude, exclude, exclude, color 0x47183095a819437485670829a16a679859a587346721203452310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x5462901aa3395743146787390a75639a976548a7465641221052130, (packedPaletteRows 5 0x114104a0444840a4111110)) [(0x52178094a6743803a51985a29449237692a80586a47641371052130, (packedPaletteRows 4 0x2a401d081e4415088)), (0x52348012a7a8390316748a537975983497580297684641241052130, (packedPaletteRows 3 0x4e012a1415088))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x642a98a339835045824706857315678976947a19264942110761250, (packedPaletteRows 8 0xa0854882a421520888812c280e1107082)) [(0x852a336494907a37325a085764178964489a69125834a2110681270, (packedPaletteRows 7 0x2f00168115210a90104440e210f0a0)), (0x8935a32442486036a27805867314386a6597761a954a92110751280, (packedPaletteRows 8 0x5d004d0802821340859041c4092140f082))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3264a091a75a763519a48952074679978645753469a641132052310, (packedPaletteRows 5 0x5c008a081500a24211110)) [(0x23543091a7a8930516739278549864876905765294a641142052310, (packedPaletteRows 4 0x8c0255200e80550a0)), (0x23647031a79a360516a98592749a749a57067259346641142052310, (packedPaletteRows 5 0x74208a084484222215082))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa94368544692735635285a67719a361389452a19748570172801260, (packedPaletteRows 7 0x46402b009348039014442121409088)) [(0x879962754642785354a84a691a8436653789a8137955a0112301240, (packedPaletteRows 6 0xb200f408998014480a2055082))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x13795a23476280a892460179455861734857a95a896642361051230, (packedPaletteRows 6 0x2740159003a103c502a2415108)) [(0x35849621a1a63898165303245797a3547604a245a79a52198072610, (packedPaletteRows 3 0x26800f0081110)), (0x3684a567a279304872a304531693816a7561845648aa41220185730, (packedPaletteRows 4 0xa08248826410b108))] [exclude, exclude, exclude, exclude, exclude, color 0x238a81370542a979842176a4a7963978501596746451324051230, exclude, exclude, color 0x34587902793a5829383745a7a36849687011a8696412124051230, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x7321958450a726464837a0528997a546927898a7634842113601350, (packedPaletteRows 7 0x1f0017201541009200c80962413102)) [(0x7632854150a167438a97804a9649659684574958637a51223702310, (packedPaletteRows 4 0x9c0204900a4047120)), (0x6a1944355853724398a67461058a690a628526187a9581273201340, (packedPaletteRows 4 0x9d005504266009120))] [exclude, color 0x5877162423564a36498958728799805a443986716401213051320, exclude, color 0x593a962486753a816726504148a021586681a7398a42173502340, exclude, color 0x742816960a8329352477a49978685760191673586452134051320, color 0xa3856375870a2464704896a9451729856579863296121132053a0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x36954417726a30986a03968595234178594a84a5671a51220184730, (packedPaletteRows 5 0xf8040a083502224053108)) [(0x35749657918063a68908529a9a3462725348841a576a62110284790, (packedPaletteRows 4 0x3e002680168101110)), (0x35a4967372895066790384a59861437418658425971a51220184730, (packedPaletteRows 3 0x364002820d102))] [exclude, exclude, exclude, color 0x80334287652981676590491736a697a855267a834712140953210, exclude, color 0x35a66989084a1584a73026975a98235a646378259512107237810, color 0x96a471854637904537a565296a125a79839257848701203142360, exclude, color 0x4a958012395757156890471a6989a487568245a387021264a6210, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x7489362a39045a629805678319537685349a3218a745a2110741260, (packedPaletteRows 7 0x27001b200f804aa102502264041110)) [(0x93216654837985a2960687548973a4a4079674a29634a2113501280, (packedPaletteRows 5 0x74200a080484064103202)), (0x376425a947936958460867536a1854a402931352984892117031260, (packedPaletteRows 5 0xb9007a103d021e8041110))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x568867202295048379a54179a279a8469a768345736a41301361520, (packedPaletteRows 4 0x2c202e01224409210)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x4786395592a38748293a0678544179360598154286395a112061270, (packedPaletteRows 5 0xfc002c2026011e840d220)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x352146960294083a763867548957a647a9839a82573780112341260, (packedPaletteRows 6 0x17800b4208a045488064103202)) [(0x1288a724335749aa96381567951a727305a85a71689640269051320, (packedPaletteRows 4 0x1c0225200a8407240))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x9240a76854813503466a927556197a359748795a368a61102742310, (packedPaletteRows 6 0xb80078048a4015020a8041210)) [(0x9583a642487690a356702914478a35a13789697814a041520172650, (packedPaletteRows 3 0x1e800e4207202)), (0x74a046935a2857967a5768048935611368979281743692102143250, (packedPaletteRows 3 0x1d20128115240))] [exclude, color 0x9356340827419a7565698041a984869756a874538a71123053210, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0x4866a737a37299452605786313495a320796291a384a85118041250 (packedPaletteRows 6 0x1300914208a041500a6440d202),
    share 0xa27943886581a70782a503796439654295461746735641203519820 (packedPaletteRows 2 0x2b8015804),
    share 0x672894703491a28869a5a8460145635164372a634593a1702517280 (packedPaletteRows 2 0x17008f402),
    share 0x53284a7a903462876a82a09518594797548a85137a6642113051320 (packedPaletteRows 2 0x270087420),
    share 0x627a7860a5487a9456869203a149569537484983715391102542760 (packedPaletteRows 3 0x17000a8105402),
    share 0xa9638747883946785905967434a156150387417a253542126031290 (packedPaletteRows 3 0x4f002b0093408),
    share 0x53786788a29044a675067953a9153794328615382646921104a1270 (packedPaletteRows 3 0x1f00170081410),
    share 0x9a3648167835924294a8587603745936071598879a4a41132057260 (packedPaletteRows 0 0x0),
    share 0x59674688a087a2972195a807544563341a6726537419a1302316280 (packedPaletteRows 1 0xb804),
    share 0x75132989a489702a7268675368547352648932956a4860110431270 (packedPaletteRows 1 0x9840),
    share 0x230778985397610346a982459a164545a763625a7835a1102432790 (packedPaletteRows 1 0x9804),
    share 0x3918a6784249a2754608657346987364089a73a2984975112031250 (packedPaletteRows 3 0x1e802b2007804),
    share 0x297518603249a58a36468a79953748865701a712865643142051230 (packedPaletteRows 1 0xfa00),
    share 0x34469575a235048a65876891a4891247927671a3965071203261340 (packedPaletteRows 0 0x0),
    share 0x93a52464a4075513970695343748627692a565719a8871201236140 (packedPaletteRows 0 0x0),
    share 0x54a5683936840479363107a5283975762a946942a78071201251630 (packedPaletteRows 0 0x0),
    share 0x357494853982091a356a05742658a486a291a476918071203216350 (packedPaletteRows 0 0x0),
    share 0x755486423697aa832595a604436175864732374a981071201231850 (packedPaletteRows 0 0x0)],
    reject 7,
    reject 2,
    reject 2,
    reject 3,
    reject 3,
    branch [
    reject 2,
    reject 2,
    branch [
    color 0x892705a3782a68473541a60976934765845a18976411324051230,
    color 0x398240274a372385539478a541396a854078a569641a712501230,
    color 0x127835309a8984627139465a3859457a647615286406241501230,
    reject 7,
    color 0x234a909751a9a787a680452194886359a78923656411342052310,
    reject 7,
    reject 7,
    reject 7,
    color 0x932872a978a7652198a5351a6934569781879a566406321501230,
    color 0x7a9831480a156494687305a523a89057824147696423261052130,
    color 0x83a72a6890685240149a357564356498792185764517312061230,
    color 0x59234a87697438271843687a965a6059116978256403124051230,
    reject 7,
    reject 7,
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
    reject 2,
    reject 2,
    reject 2,
    reject 2,
    reject 2,
    color 0x7984061a73364172735a049a926858a641574698645a321052130,
    color 0x59670a92364a57870a58934781587426a2619473a612413801250,
    reject 7],
    shareMany (0x23569061849762a624753297a087384a7534485a931781108431620, (packedPaletteRows 7 0x55082a440d20298902c4416120b030)) [(0x9378752a2860a3a43960517394896875a976482617a641124501230, (packedPaletteRows 6 0xf8001410a910244096140b082)), (0x4857956103698a63a571203a4799248175482a67945a83120432610, (packedPaletteRows 6 0x22841140208a034480a1043030))] [color 0x54967a123489a093a84a649827514977560a83760812213761340, exclude, color 0x5839431290a657415a0a97384663a986785a89626412214502130, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 6, exclude, reject 6, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x387942190926a87a35654867395318a7a852096a954641214501230, (packedPaletteRows 9 0x7880ac0205102284012407910244812210f024)) [(0x5264a8130289647962a7a5863435147a98750648795641312051230, (packedPaletteRows 7 0x4e011e840f22008a00430221411088)), (0x52a49817026a8378526859704a391a47a75468476a9641312051230, (packedPaletteRows 4 0x3a040450262401044))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 6, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x31497563820754623a95943a67a689737a452a64891480182501230, (packedPaletteRows 7 0xd200681152086890144096140b082)) [(0x29151a68753a40849628a79365368a7978a54768921640321051230, (packedPaletteRows 6 0x27801588049013c50062109082)), (0x216738546329a05329149a7618a7549875a29a86742480183027310, (packedPaletteRows 7 0x2d0806810d24058901c40aa110d048))] [exclude, exclude, exclude, exclude, exclude, color 0x24585693792a26874320859785914784291432673801163041650, exclude, exclude, exclude, exclude, exclude, exclude, reject 6, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 7,
    shareMany (0x5374986103864747a925970a295841a8964776a3258641123052310, (packedPaletteRows 6 0x17008520849010450262041044)) [(0x58994371037a844378207a692a8691a869477249a58641132502310, (packedPaletteRows 6 0x17100b804092014420e1041044)), (0x23a4a89107598a6a3762890458674198357a795236a641142052310, (packedPaletteRows 6 0xf800f40249010450221041044))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 7,
    reject 7,
    reject 7,
    shareMany (0x24567162412938695a3a8674597386375194a742985980180347160, (packedPaletteRows 6 0xb008b208a9015440961103082)) [(0x2467813a41956a234558297169a78297a835576398a380104527410, (packedPaletteRows 5 0x58044a0154481a2103088)), (0x2a449157692a48294631589763a581578a693876a52780103623410, (packedPaletteRows 6 0x2b8005804891024808e20430a0))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x6a4745709851a368525130862a293a8683719556734981204134720, (packedPaletteRows 5 0x15c006c0215021e4409108)) [(0x8495328672980972140168275a23796175a69856743a61403153420, (packedPaletteRows 4 0x5910048416410d140)), (0x564092871a826235a986291a0749287537985a56734a81304154320, (packedPaletteRows 5 0xf4406a1035021e4809108))] [exclude, exclude, reject 7, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x478833527a09661729596a70144653a543879256783061102345210, (packedPaletteRows 5 0x5840ac024d00a24413202)) [(0x529493606582a78639681a70454763347a95875a493a71102351260, (packedPaletteRows 6 0xb80054202a010490124411102)), (0x46273a506a928918a7537086144573a84396284537a871102345210, (packedPaletteRows 4 0x5c0835081a8053120))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x295436463a9481879a41a756578a21a705968356972780123052310, (packedPaletteRows 10 0x2780158046a204d021a4809220490424808e2411102)) [(0x98337a7275839a95461a984756413a45086714a9865640621051230, (packedPaletteRows 9 0x11c002c204e0122810340229201c882a240f102))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 7,
    reject 7,
    shareMany (0x13959870246a37298445a1607385a719a7568467a89642312051230, (packedPaletteRows 5 0x158043a042c88124211208)) [(0x13a598485719049a710628a73578943aa7489557a64642312052130, (packedPaletteRows 3 0x4e200e8409220)), (0x23654870914838967a958a627375296aa76508a7954641321052130, (packedPaletteRows 5 0x158044a401d02224413210))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x369975204738a48791570849134a69812a63235786aa61250135240, (packedPaletteRows 4 0x8c023508124413202)) [(0x37948432a0589568a2015a476346539614876825149a51720167230, (packedPaletteRows 3 0x46200b080f402)), (0xa7982435204983658a065341a946539164876823917431720167250, (packedPaletteRows 4 0xae002e102b008f480))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa197328256a795a846136a49845a734807599526487640321051230, (packedPaletteRows 4 0xac020d02068053202)) [(0x58971843274a9a2963135a8495a4764a05982a89657640312051230, (packedPaletteRows 2 0x22840f220)), (0x782516935472a96a871a8463a519384a0596274a895640312051230, (packedPaletteRows 4 0x8e003e010e8813220))] [exclude, reject 6, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 7,
    reject 7,
    reject 6,
    reject 6,
    reject 6,
    reject 6,
    reject 6,
    reject 6,
    reject 6,
    reject 6,
    reject 6,
    reject 6,
    share 0x362551240a7a8492645a31879168a34796058a57369780128345210 (packedPaletteRows 1 0x7804),
    share 0x42987a3098741371a928a59034a58746a8691942857645312052130 (packedPaletteRows 0 0x0),
    share 0x89490826537a9a7516596a033487515a24762135748741201638290 (packedPaletteRows 0 0x0),
    reject 7,
    share 0x35758234a604981294207a86a69857869a146a43915071203145320 (packedPaletteRows 0 0x0),
    reject 6],
    reject 2,
    reject 2,
    reject 2,
    branch [
    shareMany (0x9437465081732089a52984852794681456657095367071213621340, (packedPaletteRows 8 0xae0056802b2015420a98054882a24150c0)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x598823174920631a779587a02641a958a9657648a59641243502310, (packedPaletteRows 5 0x79000a2054500e2055082)) [(0x58a91396462031478978a20a576681957a59732a594641243502310, (packedPaletteRows 4 0x8e003d00824815102)), (0x597824173920341a6a9578602571a689a8697839a54641234502310, (packedPaletteRows 4 0xa2044c02a2815082))] [color 0x4627803a56915680a427a894371568a5980319a58721372013260, exclude, exclude, exclude, exclude, reject 3, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x536489120723578971536827a03698364a908596784641241052130, (packedPaletteRows 10 0x2b8015900ac4055202a8413300491054842a24150a0)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x29309368781a06538742618795363a4779505217986644142501230, (packedPaletteRows 7 0x5520268415402a9105480aa1415082)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3a2876529878463a593469a71830234a5965746a925041210571630, (packedPaletteRows 5 0x9440aa104488264209120)) [(0x7628439a8a530269439869a810372537486475965a4051210721630, (packedPaletteRows 5 0x158104a1054c0164809120)), (0x45a8762394736a0538596a8017392365786475798269512102a1430, (packedPaletteRows 4 0x4d002640028201140))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x1354698a728972047682aa951341769a26972a97658640541051230, (packedPaletteRows 6 0xf80114403a105500aa6009202)) [(0x13547936a989230778a268a51436983a2697278a459640541051230, (packedPaletteRows 5 0x3c00491014809e2415102))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x57a978233468307a5644628109385964157a264a715041302152780, (packedPaletteRows 5 0x15c009d004c809a2815102)) [(0x36971825480a39757645743092aa4936543845832169612102a8170, (packedPaletteRows 4 0x8c805610028815202)), (0x3748268a9a0189572745790342a64783a49841593a6951206326170, (packedPaletteRows 4 0x6c802d042a6011202))] [exclude, reject 2, exclude, exclude, exclude, color 0x53918263a873948a4a029753835647a6892745166401214502130, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x132439689687a3756288591074387436794a2497156640512051230, (packedPaletteRows 6 0x2b8015900aa105500a62415102)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 2,
    reject 2,
    reject 2,
    reject 2,
    reject 3,
    reject 3,
    reject 3,
    reject 3,
    share 0x193284a18607927245605786349617837a81286175a643549501230 (packedPaletteRows 4 0x9e0056202a8413402),
    reject 2,
    reject 2,
    reject 2,
    reject 2,
    reject 2,
    share 0x044798156239187a653a18627047a685a6857625349851230942310 (packedPaletteRows 0 0x0),
    share 0x39089524a257866854986a315076a78439a4516a732a71201432980 (packedPaletteRows 0 0x0),
    share 0x826875aa536908431670a938275579646a943724916971215032180 (packedPaletteRows 0 0x0),
    reject 2,
    reject 3,
    reject 2],
    branch [
    reject 7,
    shareMany (0x531a7863287298a47a295340796898613596a7695a7640121501230, (packedPaletteRows 7 0x56800e840930049102482122409108)) [(0x30746283814230a79285a56973847814599706a7964645112501230, (packedPaletteRows 4 0xad004d082a41130a0))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x5483683102a9380771596179685462799768059743a641224052310, (packedPaletteRows 8 0x5e0056802b2015804aa4054c00e4415120)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x371a952665872309694a35a24067651404a597479a59a2131071320, (packedPaletteRows 6 0x2308098048a204490124411140)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x359766415602789aa58a09584741a39587193682a43912120376250, (packedPaletteRows 4 0x8c022502124101140)) [(0x3657651247082a35a899857346419a87829706948a6972141061250, (packedPaletteRows 6 0xf8007a003c02549002280b108))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x5372691886247379543354098681374949687589625640121051230, (packedPaletteRows 11 0x57002b4015900ac0255082a8115300291054822a2415108)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 2,
    reject 2,
    reject 2,
    reject 3,
    reject 3,
    reject 3,
    share 0x5317889202853447396394706876913a96725858679642141051230 (packedPaletteRows 5 0x15c00ac4056012a9015420),
    reject 2,
    reject 2,
    reject 2,
    reject 2,
    share 0x4501a6279358a34232978308947689a3160457648a99a2116701230 (packedPaletteRows 0 0x0),
    share 0x675305a7a824353a81443970854528978902a31793a981241026150 (packedPaletteRows 0 0x0),
    share 0x7256673808971a459a65349768368294895107a18439a1242052160 (packedPaletteRows 0 0x0),
    reject 2,
    reject 3,
    reject 2],
    branch [
    reject 7,
    shareMany (0x3472a91786159607538a485142a9a48998757853a46641023052310, (packedPaletteRows 6 0xb401330029015448262055082)) [(0x548218a6921394703659775918a47a4696857a83452641023052310, (packedPaletteRows 6 0x2b2007420aa013c80aa1413082))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x17698873384257063926451649385341799a5845987642021051230, (packedPaletteRows 10 0x2b8015a00ac803d082a8115300a91054822a2415108)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x156987362a453a0787294743a9651489986aa954621643021051230, (packedPaletteRows 5 0x39008a103cc00a440f102)) [(0x8573192a342638704653858946a7978594a6a246791641012051230, (packedPaletteRows 4 0x7e002d009e2813120))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x9613a58138a5709456379862144a27634678239478a861025402510, (packedPaletteRows 5 0xf4406a0154501e210b102)) [(0x763843926a4580a94361794065926547a1785971238081205172340, (packedPaletteRows 5 0xb402898054822a4055140)), (0x26776451988310a65361983a743a2874a97693a7256a81025402510, (packedPaletteRows 3 0x2640264049102))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x1837547287659354361a9603873289649a879618274640214052130, (packedPaletteRows 10 0x2a8415408aa0154c02a4415208a90154482a2115102)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 2,
    reject 2,
    reject 2,
    reject 2,
    reject 3,
    reject 3,
    reject 3,
    reject 3,
    share 0xa938612759834035a79569a37474136a72654259861642014051230 (packedPaletteRows 4 0xae000e20228813408),
    reject 2,
    reject 2,
    reject 2,
    reject 2,
    reject 2,
    share 0xa40798179176583597a685230182465339872983647651402342910 (packedPaletteRows 0 0x0),
    share 0x9584239a5263a067a136308719345798798aa264875081402164230 (packedPaletteRows 0 0x0),
    reject 2,
    reject 3,
    reject 2],
    reject 7,
    branch [
    reject 7,
    reject 7,
    shareMany (0x3a99a54871883596537a74265067a962a9814261379062104124350, (packedPaletteRows 5 0x79003c023d202a8051300)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3655a74674021895a289987a644931a7863705795a3982121036240, (packedPaletteRows 5 0x7c00ad003502124101140)) [(0x351756846704a21969547430a6498753897356369589a2121038240, (packedPaletteRows 4 0xaa2054c02a4115108))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x5314789164039a71586a27509889469847657623854642123052310, (packedPaletteRows 6 0x2b8015900ac025500aa4815102)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa52277318a18a69584536074468a178627953742958640143053210, (packedPaletteRows 6 0x274013900ac024cc0264113108)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 2,
    reject 2,
    reject 2,
    reject 3,
    reject 3,
    reject 3,
    share 0x5893138a0647a16a45a7862941659892580a7298635642134502310 (packedPaletteRows 2 0x2a9001440),
    reject 2,
    reject 2,
    reject 2,
    reject 2,
    share 0x8563762592081a566897a490374758a39a813a14825972134014260 (packedPaletteRows 0 0x0),
    share 0x4a3865902787266518456a308247a9a7548651a8947761231043120 (packedPaletteRows 0 0x0),
    share 0x06546a33374a1892873567904879a5a194869785124782120146230 (packedPaletteRows 0 0x0),
    reject 2,
    reject 3,
    reject 2],
    reject 7,
    reject 7,
    reject 7,
    branch [
    shareMany (0x296a361278527498759a938a523a982178a315547365a1006136720, (packedPaletteRows 5 0x9c004c02250812810d108)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x425a77258a186946943564987a63459a3857578a921891002167240, (packedPaletteRows 4 0x3e0015080e8047120)) [(0x47a8529338724a9a378416a45946535816376591a87361002175240, (packedPaletteRows 4 0x2c804c808a2405102))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 7,
    reject 2,
    reject 2,
    reject 2,
    reject 3,
    reject 3,
    reject 3,
    share 0x75a8123664a87a1469937a4849278385976a9854a12643021052130 (packedPaletteRows 4 0x7e00162006840b408),
    reject 2,
    reject 2,
    reject 2,
    reject 2,
    share 0x28799744a75923686a524a6291615a37a9343416587a61008314820 (packedPaletteRows 0 0x0),
    share 0x62a456293897a2789653712a9a3872876391356a418781005135620 (packedPaletteRows 0 0x0),
    reject 2,
    reject 3,
    reject 2],
    branch [
    share 0x356472389092a86789638135947a46a395420818a56641271051230 (packedPaletteRows 5 0x15c00ac022d082a4809220),
    shareMany (0x25483967a9a712579246839265a27894360a7565734450114038120, (packedPaletteRows 2 0x1b0095208)) [(0x63273a658a491804582a9a276387946297568a65734580114037120, (packedPaletteRows 4 0x2e0025080e8115240))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 7,
    reject 7,
    share 0x365a7856901a7954216a524830677a848729a686439942114028150 (packedPaletteRows 3 0x1f000f0095440),
    share 0x5236729963708659a347183a4684a53948a59694825640112501230 (packedPaletteRows 2 0x2b2005420),
    reject 7,
    reject 7,
    share 0x386972aa52346946370135987a47183978026597a84642114051230 (packedPaletteRows 2 0x17080b420),
    share 0x377a6946a02857443289546318978a5685a6039653a981221031240 (packedPaletteRows 1 0x15a00),
    share 0x1549923387692045478a86a0598a5163078249184a7643261051230 (packedPaletteRows 2 0x2b4015804),
    reject 7,
    reject 7,
    share 0x724a8798309413735849239504a79832a68a6467a58645112052130 (packedPaletteRows 0 0x0),
    share 0x645a7835903a2674375878039a38416587465a16a84961221041230 (packedPaletteRows 0 0x0),
    reject 7,
    share 0x74695530a8294453865814a03739748683796568359961221071240 (packedPaletteRows 0 0x0),
    share 0x726758a04829535a265946317846983a8369059843a9a1214301270 (packedPaletteRows 0 0x0),
    share 0x6a7895653a419385640652487a4983a689073547589941221302160 (packedPaletteRows 0 0x0)],
    branch [
    reject 2,
    shareMany (0x158736a2629a874832477149354685450687975186a640321051230, (packedPaletteRows 4 0xac025510268053202)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0x36176715402a3693485498a7168a478947064259a839a2152035210 (packedPaletteRows 4 0x3c0255101a804f202),
    shareMany (0x287543859962393614360a481553747158966495287480120167230, (packedPaletteRows 5 0x15c00ac0255082a8055210)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 3,
    share 0x816371a7432965823749a89346a43745087697862a5640521501230 (packedPaletteRows 2 0x232003402),
    share 0x3782697615193485830a651479463a840a35438a762951229a02810 (packedPaletteRows 3 0x3f002b0201410),
    share 0x5a89214462798427893798604546359316a785a7361760102153240 (packedPaletteRows 4 0xae002e012a8407410),
    share 0xa52748606781979632693074a545634528173a49758832103154260 (packedPaletteRows 3 0x4e042b0093420),
    reject 6,
    share 0x378241749964a085a962a5871464536851977569a23a90120137240 (packedPaletteRows 2 0xb4007804),
    share 0x3861795a75290344a607196285572a856749438197a942103a81320 (packedPaletteRows 1 0xda00),
    share 0x245641797829a85364978a06416435a569377a982156a0120157240 (packedPaletteRows 0 0x0),
    share 0x847a672520864593a58651380a7456a3a7984713826932113041250 (packedPaletteRows 0 0x0),
    share 0x62567523708a36935486490a2717a4847a5649a1856971231041320 (packedPaletteRows 0 0x0),
    share 0x7667591a954063a571021935a84a63857649432a796931223042710 (packedPaletteRows 0 0x0),
    share 0x7a645855937013187a02413689698a8746a5482a765961223042710 (packedPaletteRows 0 0x0),
    share 0x7a674545983264328a0628a349693a8306543965871981217501720 (packedPaletteRows 0 0x0),
    share 0x726315758930448951046a9317367a8a63543a849729612204a2810 (packedPaletteRows 0 0x0)],
    branch [
    reject 2,
    reject 2,
    reject 10,
    shareMany (0x2584a37691a989381a726945a652738567091726458640341052130, (packedPaletteRows 4 0x2c020d00924409208)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 3,
    reject 3,
    reject 11,
    share 0x13870286436784793152340aa54639794568296a718645912052130 (packedPaletteRows 2 0x238015408),
    share 0x3918798425a8387236546a795a79167605182654798641024051230 (packedPaletteRows 3 0x1f002b0095408),
    reject 6,
    reject 6,
    reject 14,
    share 0x2658136a8540274a891a749381973697856a47296a8643021051230 (packedPaletteRows 1 0x13804),
    share 0x9372a834269540a28169a19287478932753a3657814871046013620 (packedPaletteRows 0 0x0),
    share 0x498308245067973a917894569a46735a8432321584aa51210732190 (packedPaletteRows 0 0x0),
    share 0x7453662328904412a759a27623475aa763496a74913981051035120 (packedPaletteRows 0 0x0),
    share 0x836476552490746a53592387275a1637a2697269831a81014021450 (packedPaletteRows 0 0x0),
    share 0x538547a923064a467546297848916a2689a7728a351681001721540 (packedPaletteRows 0 0x0)],
    reject 7,
    reject 7,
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
    branch [
    reject 2,
    reject 2,
    reject 2,
    reject 2,
    reject 2,
    share 0x3851786273974983093a76454a39859a028157642a1641264051230 (packedPaletteRows 1 0x15804),
    share 0x4639329a80264879350136875a9184a3964718a5679645721501230 (packedPaletteRows 0 0x0),
    share 0x0736a98283a91618a25976043418755a43867925463841420637210 (packedPaletteRows 0 0x0),
    reject 7,
    share 0x746569230148536203278a59695a78a7641338475a6581208137420 (packedPaletteRows 0 0x0),
    reject 6],
    reject 2,
    reject 2,
    reject 2,
    reject 2,
    reject 2,
    reject 2,
    branch [
    ],
    branch [
    ],
    reject 7,
    branch [
    ],
    reject 2,
    reject 3,
    reject 2]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1284 : Classical.choose (branch_form_goal 1 5 [644, 1284]) :=
  from_hybrid_multiple_tree 1 5 [644, 1284] tree1284 (by decide +kernel)

private theorem checked : E19OutsideMaskedGroups0.H3 := by
  apply (Classical.choose_spec (cover_form_goal 1 5 [644] [1284])).mpr
  intro m hm ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl
  · exact (Classical.choose_spec (branch_form_goal 1 5 [644, 1284])).mp certify1284 ht

end E19OutsideMaskedGroups3

namespace E19OutsideMaskedGroups4

/- Verify a bounded group of outside-star outside-star colorings. -/

open E19OutsideBoundedCoverage E19OutsideBoundedTree
open E19OutsideHybridTree (from_hybrid_multiple_tree)

private def packedPaletteRows : Nat → Nat → List (Nat × Nat)
  | 0, _ => []
  | n+1, bits => (bits &&& 8191, (bits >>> 13) &&& 15) :: packedPaletteRows n (bits >>> 17)

private def tree4116 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    reject 7,
    branch [
    share 0x5217987418a63a0446539a96215784a63769a558974643102052310 (packedPaletteRows 3 0x1700274011120),
    share 0x531478629899a80741737a1645564a28a6977623459642103053210 (packedPaletteRows 3 0x2e80266011102),
    share 0x3596274875168730439a682154976a981a6427749a6841203021350 (packedPaletteRows 4 0x9e005620168413220),
    share 0x5374a629824196708799a2374553a63685a971543a6641201053120 (packedPaletteRows 2 0x2b4011880),
    reject 3,
    reject 3,
    share 0x582713a643a50891487869714a7a69954762798a265642103052310 (packedPaletteRows 2 0x2b1009480),
    reject 3,
    reject 3,
    reject 3,
    share 0x574618a213a70935946891645782979478a57653842642103052310 (packedPaletteRows 1 0x15880),
    share 0x37588594035709a83674a215694a28627843719a643412101632750 (packedPaletteRows 0 0x0),
    share 0x3798a0465306975672a49362581549a278467825341a21201481790 (packedPaletteRows 0 0x0),
    reject 3,
    reject 3],
    branch [
    share 0x3915628a9385420a423767546839a8498796a569471641201051230 (packedPaletteRows 1 0xb220),
    share 0x4783625a369a18603575297834892354948567a4976571201042130 (packedPaletteRows 2 0x1b4015840),
    share 0x786952533982765a21710692482784a9a4719634657690130183520 (packedPaletteRows 1 0x15420),
    share 0xa821473884930a262a659564917376a569187417a48643502501230 (packedPaletteRows 3 0x3e40270811420),
    share 0x7a39541628950427436a78936516a75362a874978a1682401501230 (packedPaletteRows 1 0x7c00),
    share 0x17a83786923618a13946395a47492a355047684a298640521502130 (packedPaletteRows 2 0x22a00f408),
    share 0x57173886823540429a369371a534a679952671a6974641204051230 (packedPaletteRows 0 0x0),
    share 0x23a8412368750964874a2a46738579a3765298928a1641501501230 (packedPaletteRows 0 0x0),
    share 0x7689928a126807145365710934a52789396a74a64584a1320352610 (packedPaletteRows 0 0x0),
    share 0x6359a42127128449876586097226398581695757364870130453120 (packedPaletteRows 2 0x274015900),
    share 0x37812a93a5648042397695317a759483847251a7694641206051230 (packedPaletteRows 1 0xb840),
    share 0xa6438512935608985a624a95735784a3a2397697648681201072150 (packedPaletteRows 0 0x0),
    share 0x597873566325083429a41967a5486a37a38469a4593861201041270 (packedPaletteRows 0 0x0),
    share 0x63791a645804674783a75983a23a7512a9236486491851205201670 (packedPaletteRows 0 0x0),
    share 0x72549a7368450a38975a21387647869195231aa3894861204012570 (packedPaletteRows 0 0x0)],
    branch [
    share 0x359784a57862340a42679a1924536a986487a373598851201031720 (packedPaletteRows 2 0x27800b420),
    share 0x3577164581658490694423a917987aa327544a28536891206032510 (packedPaletteRows 2 0x2a804f202),
    share 0xa677392a2485274a936401893735461964872147896960150851230 (packedPaletteRows 1 0x7a00),
    reject 3,
    share 0x3572659a43716508a47a287943873994835a41925a6861206012570 (packedPaletteRows 1 0x13500),
    share 0x28a46319697628721a595a74183645508467a485796580132703210 (packedPaletteRows 1 0x9402),
    share 0x54a7186223560a83297815437678692978a5761284a643104051230 (packedPaletteRows 2 0x2b8009420),
    share 0x3a78625494569a07435787623a4171985281a49a538841203012570 (packedPaletteRows 0 0x0),
    share 0x3281a70998746a53537a938504a2695741689572a81581420412730 (packedPaletteRows 1 0xda00),
    share 0x374871a2295634a45966170a92598796407a93167a4642153051320 (packedPaletteRows 1 0x11a00),
    share 0x29581474835a207a389586739479a6a16458421987a643102051230 (packedPaletteRows 0 0x0),
    share 0x347552683a0a37a86756230149749875194a492a857081280142530 (packedPaletteRows 0 0x0),
    share 0xa69798357506246843723a4685436987a39541578a9541201201760 (packedPaletteRows 0 0x0),
    share 0x6278599a567a0443568498263a863151489a342a591871203012560 (packedPaletteRows 0 0x0),
    share 0x7958245467850a463a925a739171344a93783926714831206012650 (packedPaletteRows 0 0x0)],
    branch [
    share 0x351742985a674209653983a65447a538837a9626837861201041250 (packedPaletteRows 1 0x13208),
    share 0x354768257962340a78618a9453a2599647a3413a687851201031620 (packedPaletteRows 2 0x168053202),
    share 0x982a35496586733567061894674295498a717a832154a0120172360 (packedPaletteRows 3 0x1e80228115208),
    reject 3,
    reject 3,
    share 0x12384287a96731a15903a84784967576189271695a2640354502130 (packedPaletteRows 0 0x0),
    share 0x5262397181360a457a5786497834299a276547a6952641304052130 (packedPaletteRows 1 0x11840),
    share 0x3971543864628079a96856a13446a185a72489497a2851205201760 (packedPaletteRows 1 0x7a00),
    share 0x347857646a620a3839819523473a59a59768486195a851201201630 (packedPaletteRows 0 0x0),
    share 0x5729864136160a98aa2739547a392421796545a2876643104052130 (packedPaletteRows 2 0x174011900),
    share 0x52468297016378496358a04779a365780a548a54296641321052130 (packedPaletteRows 0 0x0),
    share 0x6875a423a3780646139a782541289a6594739a46751871201053620 (packedPaletteRows 0 0x0),
    share 0x63795a895a24077695a364984157636428a93824a61871201031250 (packedPaletteRows 0 0x0),
    share 0x046734397a2905678976a8454a89712158465832461861230513270 (packedPaletteRows 0 0x0),
    share 0x796341535a8079a4546a27394738a6259431395a421861206201570 (packedPaletteRows 0 0x0)],
    branch [
    share 0x8425496365719038a79a9823647a258357a86436745931201045120 (packedPaletteRows 3 0x55022a440f208),
    share 0x5a132a90984096768243467a8934758253a695a8671861201731240 (packedPaletteRows 4 0x5d0035080e4407202),
    share 0x75186273329a743464690835a4297559a6789856417481021052130 (packedPaletteRows 2 0x1b4015208),
    reject 3,
    reject 3,
    reject 3,
    share 0x5219387624709326867349857589a68925718a57291641304051230 (packedPaletteRows 1 0x15402),
    share 0x64388a9235980593a182a9641742576a57436943765511201604320 (packedPaletteRows 2 0x1f4015900),
    share 0x3a82419745870a546895846a9353646253a7a692851691201301240 (packedPaletteRows 0 0x0),
    share 0x2743a591641670537a8671546a8254854a677396a82541302082310 (packedPaletteRows 0 0x0),
    share 0x37821aa4853943572586034aa913879a428551489a7642017051230 (packedPaletteRows 0 0x0),
    share 0x9274a3785168862543586a7964573963047837a9624481021023150 (packedPaletteRows 0 0x0),
    share 0x63924a795a3171986487026a2765186072548246a95a81038534910 (packedPaletteRows 0 0x0),
    share 0x937285695a43a47654560a7957293876a93442a1763381021042150 (packedPaletteRows 0 0x0)],
    branch [
    reject 3,
    reject 3,
    reject 3,
    share 0x37725936135a8640459a761a789318934a628768a72892105021530 (packedPaletteRows 1 0x15840),
    share 0x3274943653516a70584851a9464a9578a9637186a97871202012350 (packedPaletteRows 1 0xd880),
    share 0x2156782a953907763488015269698a124a985734657054130731420 (packedPaletteRows 1 0x13880),
    share 0x3148269905367478a436730a898a5379798264528a4642151051230 (packedPaletteRows 0 0x0),
    share 0x82a534638573065a49763759417918a5417963694a8691202018250 (packedPaletteRows 0 0x0),
    branch [
    ],
    share 0x913a7764540928824935384967463857785a697623a682101501240 (packedPaletteRows 0 0x0),
    share 0x843057649863403a7852816a5952a987937146569a7651202912480 (packedPaletteRows 0 0x0)],
    branch [
    reject 3,
    reject 3,
    reject 3,
    reject 3,
    share 0x3a695677845194803a642a3967813a2743894529a71871205012560 (packedPaletteRows 1 0xda00),
    share 0x75a3829917420a8453290743863645286917294761a066150157230 (packedPaletteRows 1 0x7a00),
    share 0x3657149882340a7568252a7469817997a5464983671641203051320 (packedPaletteRows 0 0x0),
    share 0xa284379658065449a636571938637a7348197458192581202102460 (packedPaletteRows 0 0x0),
    share 0x9a3634536208178749672a6543678a4879157598431481202105960 (packedPaletteRows 0 0x0),
    share 0x74358859613a04965436137a8287697295845a46729482101027530 (packedPaletteRows 0 0x0),
    share 0x84395957a2360865384621734947a178a9167a94658481202017530 (packedPaletteRows 0 0x0)],
    branch [
    reject 3,
    reject 3,
    reject 3,
    reject 3,
    reject 3,
    share 0x42769785398a01534a0948566425a9163478984a261a73120162350 (packedPaletteRows 1 0xb880),
    share 0x47659282960a7143616709855926a4854371a8937547a3120152360 (packedPaletteRows 1 0x9a00),
    share 0x5463978973970815480952468a1362264a757846a51461230213790 (packedPaletteRows 0 0x0),
    share 0x3a7434696250146356715a8451a83750738442596a3a71292809210 (packedPaletteRows 0 0x0),
    share 0x513a7359940a6843a6284735635827782569874561a782101602130 (packedPaletteRows 0 0x0),
    share 0x9430545362904a4369a86731a718958571a632a98755a1202618240 (packedPaletteRows 0 0x0)],
    branch [
    reject 3,
    reject 3,
    reject 3,
    reject 3,
    reject 3,
    reject 3,
    share 0xa6739122178a14a7878630458296438a4967954876a643021052130 (packedPaletteRows 1 0xba00),
    share 0x42234a8563a7369185063217a876397954a26742a89781080192430 (packedPaletteRows 0 0x0),
    share 0x5239675347a84827a6034219365a927159349a78435a81080415720 (packedPaletteRows 0 0x0),
    share 0x9486745895635421667350897354927934866289714831021027150 (packedPaletteRows 0 0x0)],
    reject 3,
    reject 3,
    reject 3,
    reject 3,
    branch [
    reject 3,
    reject 3,
    reject 3,
    reject 3,
    share 0x1692739834065476859a147341897a7845967a58926642301051230 (packedPaletteRows 1 0x11840),
    share 0x6358192809767965a4a263585482737538498239547391401702160 (packedPaletteRows 0 0x0),
    share 0xa37470726a54519275438906685a396531a73961287981028263140 (packedPaletteRows 0 0x0),
    share 0x7584399256a7a79184a270367459686240532683519581081324170 (packedPaletteRows 0 0x0)],
    reject 3,
    reject 3,
    reject 3,
    reject 3,
    reject 3,
    branch [
    share 0x4459a53a6057396146093285a536948349a2912763a6a1271702150 (packedPaletteRows 0 0x0),
    share 0x75637335820a9548619864738639748429757294865642101051230 (packedPaletteRows 0 0x0),
    reject 3],
    branch [
    ],
    branch [
    ],
    branch [
    ],
    reject 3,
    reject 3]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify4116 : Classical.choose (branch_form_goal 1 5 [644, 4116]) :=
  from_hybrid_multiple_tree 1 5 [644, 4116] tree4116 (by decide +kernel)

private def tree4176 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    branch [
    share 0x5764213a34915781a367826405a89264a96475578a9640231052130 (packedPaletteRows 4 0x7e003d02224413208),
    share 0x351659076a284694312747a518938778643925498a3871200235610 (packedPaletteRows 2 0x2b008d220),
    reject 7,
    share 0x51814a2967362587983573a89441a78907a265a7645643204501230 (packedPaletteRows 4 0xac804e01268403404),
    reject 7,
    share 0x2539847816a9387516526a937986a446107985a4287643102052130 (packedPaletteRows 2 0x2b0093408),
    share 0x82463a49183917a967139382657a35485648797a864641502502130 (packedPaletteRows 1 0x15900),
    share 0x34675201638936146a981857a2435a79a8534258a49851200247610 (packedPaletteRows 1 0x13804),
    reject 7,
    share 0x37a128935a29046738653a195946739820754185467641286051230 (packedPaletteRows 1 0x15a00),
    share 0x5368a509749718676a35a832919a468397284517456861200214730 (packedPaletteRows 0 0x0),
    share 0x754a98349837583657719a6256728a38042a59a5364941201201370 (packedPaletteRows 0 0x0),
    share 0xa27605344168586397792365637a899572348159471391200812460 (packedPaletteRows 0 0x0),
    share 0x87a20635431575937a5a93616854923679a8216a894981200216750 (packedPaletteRows 0 0x0)],
    branch [
    share 0x3516524748623a746a937948a2a96579308564786958a1201051320 (packedPaletteRows 2 0x270095220),
    share 0x289a1826763a974438a9a74315574664879a7159a26641302051230 (packedPaletteRows 3 0x4f0022804b202),
    share 0x358747031951a68693241a75a5846a3524874782536861200247310 (packedPaletteRows 1 0x13804),
    reject 3,
    share 0x75363a19148a56098726708581740524769a87a2634644213052310 (packedPaletteRows 2 0x2b200b402),
    share 0x3527839659a727a4681859427846461085798491736642103051320 (packedPaletteRows 3 0x56012a840b402),
    share 0x39625a278475386438971a5492691474809a35465a8851201031720 (packedPaletteRows 2 0x1b4015900),
    share 0x57268a13283a7267489a8654929a749085164516397643104051320 (packedPaletteRows 1 0x15900),
    share 0x3a785942675241836926584a36a96780a5944597a63841201037120 (packedPaletteRows 2 0x272007804),
    share 0xa971684821943375198365a4543787405a964639587932102076210 (packedPaletteRows 1 0x15a00),
    share 0x627a59365785279419a83412a7a38480a3673984615871204016920 (packedPaletteRows 0 0x0),
    share 0x576409385683139165913274a784784592634357628861200247510 (packedPaletteRows 0 0x0),
    share 0x98a20534416755694873496a536a75a8312482a37953a1200712860 (packedPaletteRows 0 0x0),
    share 0x47682365296a836a19479538354795a037267429a16a31201074180 (packedPaletteRows 0 0x0)],
    reject 7,
    branch [
    reject 3,
    reject 3,
    share 0x468a396923804a1a53249870513294a51536a845673057120179620 (packedPaletteRows 0 0x0),
    share 0x3857203697148734a298594621681a7a65938459a63862100145720 (packedPaletteRows 2 0x271015804),
    reject 7,
    share 0x456a7926347898796521548a768342a9806475347565821010a1920 (packedPaletteRows 1 0x13804),
    share 0xa9353046a78627398a64149583837a195817a426547472100125630 (packedPaletteRows 0 0x0),
    share 0x5895314a438678719672358469783a360715944a596491202602180 (packedPaletteRows 0 0x0),
    share 0x5134945247a296a5876947829876a3870569343865a782101601520 (packedPaletteRows 0 0x0),
    share 0x69305a468276335a8269478174395a827459a1a1795951200814260 (packedPaletteRows 0 0x0)],
    branch [
    reject 3,
    reject 3,
    reject 3,
    reject 3,
    share 0x6954768327102944895a54109364533581679a73658081270316240 (packedPaletteRows 1 0x15a00),
    reject 7,
    share 0x16879842316a75436985934792576857986479a1842643201052130 (packedPaletteRows 0 0x0),
    share 0x9276453853874472a334a9613a987170a9845641a97281605106530 (packedPaletteRows 0 0x0),
    share 0x72403458319862a419695a136529a773462894a6328381500625410 (packedPaletteRows 0 0x0),
    share 0x3868493697a20645787523a9526978295a64a3914688a1041053170 (packedPaletteRows 0 0x0)],
    branch [
    reject 3,
    reject 3,
    reject 3,
    reject 3,
    share 0x36579047a5283696a44a921372856137495a49a5617852100137620 (packedPaletteRows 1 0x15880),
    share 0x874a3859692043479a403a51367591523684a684319052170168270 (packedPaletteRows 0 0x0),
    share 0x6186374a7348956795a45436215a920976833a72519582101203740 (packedPaletteRows 0 0x0),
    share 0x87953249940533a287a13659386a460725896579a84582171601230 (packedPaletteRows 0 0x0),
    share 0x923594537841a74a81613a726593a40765983a84625681202709410 (packedPaletteRows 0 0x0),
    share 0x52306654a27494538a6317297a8339a51784768935a841200916520 (packedPaletteRows 0 0x0)],
    reject 7,
    reject 3,
    reject 3,
    reject 3,
    branch [
    reject 3,
    reject 3,
    reject 3,
    reject 3,
    share 0x137896a6243948579846a38a6157520a9674a197485642301501230 (packedPaletteRows 1 0xb804),
    share 0x796806527349886a59389a125471a2a4675931864574a1200571620 (packedPaletteRows 0 0x0),
    share 0x82754345a9256918618a976927a193706a284a62783281304063410 (packedPaletteRows 0 0x0),
    share 0x76494258a034938620175a564a79a37541927389a14081260512360 (packedPaletteRows 0 0x0)],
    reject 3,
    reject 3,
    reject 3,
    reject 3,
    reject 3,
    branch [
    share 0x3785149869342852a726971367a935a386543168574571200461820 (packedPaletteRows 0 0x0),
    share 0x2476aa46018a71963467986982539518740a83957a2781052542160 (packedPaletteRows 0 0x0),
    reject 3],
    branch [
    ],
    branch [
    ],
    branch [
    ],
    reject 3,
    reject 3]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify4176 : Classical.choose (branch_form_goal 1 5 [644, 4176]) :=
  from_hybrid_multiple_tree 1 5 [644, 4176] tree4176 (by decide +kernel)

private def tree4354 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    reject 3,
    reject 3,
    reject 3,
    reject 3,
    branch [
    share 0x27435635a579046415896904a76419789716857a835961022812340 (packedPaletteRows 0 0x0),
    reject 7,
    share 0x746398a914a6381574752906833624878206498795a642511052130 (packedPaletteRows 0 0x0),
    share 0x6326853347a829875a4193a702718495796453a5498582011401620 (packedPaletteRows 0 0x0)],
    branch [
    share 0xa65984714039a56437655862a079978250481a21984872133021360 (packedPaletteRows 0 0x0),
    share 0x458a9776503168248a29a2047345396974a15861a49871230315620 (packedPaletteRows 0 0x0),
    share 0x45739869750744a612026951a8a4567a06254984a93861323203710 (packedPaletteRows 0 0x0),
    share 0xa6919750274a8421675648301aa8697830659483a57873122043210 (packedPaletteRows 0 0x0),
    share 0xa54964152768a48215039478168a79785609246594a861233023510 (packedPaletteRows 0 0x0)],
    branch [
    share 0x7a18360699285033247838974675914a64790847a65645122051230 (packedPaletteRows 0 0x0),
    share 0x468357563840a7a9845149328139273276918595867971020215640 (packedPaletteRows 0 0x0),
    share 0x187346636a027475835978417849519435862a93456682011209370 (packedPaletteRows 0 0x0),
    share 0x738975681274a3485964a251615239945607389a438582011306720 (packedPaletteRows 0 0x0)],
    reject 7,
    reject 7,
    branch [
    share 0x741387689250a39647086a1345759a43467a91a8967645122051230 (packedPaletteRows 0 0x0),
    share 0x4763797a210569a54858a9436948533560817a81396581022317240 (packedPaletteRows 0 0x0),
    reject 7,
    share 0x127a33948677369848913a058a74650a682471524a6645219051230 (packedPaletteRows 0 0x0)],
    branch [
    ],
    branch [
    ],
    reject 7,
    branch [
    ],
    branch [
    ],
    branch [
    ]]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify4354 : Classical.choose (branch_form_goal 1 5 [644, 4354]) :=
  from_hybrid_multiple_tree 1 5 [644, 4354] tree4354 (by decide +kernel)

private def tree4356 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    reject 3,
    reject 3,
    reject 3,
    reject 3,
    reject 3,
    reject 3,
    branch [
    share 0xa92587673537a087631408496546516948278469a27a81230129350 (packedPaletteRows 0 0x0),
    share 0x369258a8603a9984618647905251765743a949a75215a1202147380 (packedPaletteRows 0 0x0),
    share 0x385659964713a413757246180aa8397a8694a842753981202042510 (packedPaletteRows 0 0x0),
    share 0x2a46467280379869357914835a758a7864015982146641392501230 (packedPaletteRows 0 0x0)],
    branch [
    share 0x249803673687578691a5120331a5944a9567a526837031920742810 (packedPaletteRows 0 0x0),
    share 0x77162a8a236802587953964a4a53798956715691a78643102051230 (packedPaletteRows 0 0x0),
    share 0x5347569928604374824968a14685377136598259713681020315240 (packedPaletteRows 0 0x0)],
    reject 7,
    reject 7,
    branch [
    share 0x98360a55712847692156780493156a246897a854793081230793210 (packedPaletteRows 0 0x0),
    reject 7,
    share 0x623aa395478792831873940a91847678a4658471925645201051230 (packedPaletteRows 0 0x0)],
    branch [
    ],
    reject 7,
    branch [
    ],
    branch [
    ],
    branch [
    ]]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify4356 : Classical.choose (branch_form_goal 1 5 [644, 4356]) :=
  from_hybrid_multiple_tree 1 5 [644, 4356] tree4356 (by decide +kernel)

private def tree4360 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    reject 3,
    reject 3,
    reject 3,
    reject 3,
    reject 3,
    reject 3,
    branch [
    share 0x1329384670354a27a6297a608547a98073968957361645211051320 (packedPaletteRows 0 0x0),
    share 0x5363456a9740886a93876294a176491732587398521971020215360 (packedPaletteRows 0 0x0),
    share 0x284347678a015613989167453596a68594379568432371022902810 (packedPaletteRows 0 0x0),
    share 0x63498714286535238a5a19747861943a078539475a2a81022509310 (packedPaletteRows 0 0x0)],
    branch [
    share 0x9753086a5082a792975286401a1945a64897461a837871323416320 (packedPaletteRows 0 0x0),
    share 0x96a80457204527879a495632831a73619485475691a851320136720 (packedPaletteRows 0 0x0),
    reject 11,
    share 0x56721a40862591975974823aa9577694a5084357816831233064120 (packedPaletteRows 0 0x0),
    reject 11],
    branch [
    share 0x697394a5745624865962a304813a6158927484173a5581020217960 (packedPaletteRows 0 0x0),
    share 0x46989a96331788543775024968457a85216931765a8a71020216340 (packedPaletteRows 0 0x0),
    share 0x9863746a5684a795528014965a97973518a4a298347751022102360 (packedPaletteRows 0 0x0),
    share 0x732956856a764a82a19473255794946537083156498782011301620 (packedPaletteRows 0 0x0)],
    branch [
    share 0x576340751a3788359a3492a107293676918a48a5926682014124530 (packedPaletteRows 0 0x0),
    share 0xa74693503794664a875602a96541591a82474815a27871320215360 (packedPaletteRows 0 0x0),
    share 0x64935722a079768aa513489248938796410a7a19486641325015720 (packedPaletteRows 0 0x0),
    share 0x63587a12064671437415a938895735498a025a47892482016325610 (packedPaletteRows 0 0x0)],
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
    branch [
    ]]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify4360 : Classical.choose (branch_form_goal 1 5 [644, 4360]) :=
  from_hybrid_multiple_tree 1 5 [644, 4360] tree4360 (by decide +kernel)

private def tree4368 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    reject 3,
    reject 3,
    reject 3,
    reject 3,
    reject 3,
    reject 3,
    reject 3,
    reject 11,
    branch [
    share 0x82536aa43219757921a932569267835863743a71648761040458120 (packedPaletteRows 0 0x0),
    share 0x5934368250a2971370248aa24859764a18934a89671081650124650 (packedPaletteRows 0 0x0),
    reject 11],
    branch [
    share 0x37a9818024536928631a308535674990746186429a7645142051230 (packedPaletteRows 0 0x0),
    share 0x504a397057958741942583a7854342186a093912647731263602150 (packedPaletteRows 0 0x0),
    share 0x642575298a04138554761a65a78373a649812863479a81302016250 (packedPaletteRows 0 0x0)],
    branch [
    ],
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
private theorem certify4368 : Classical.choose (branch_form_goal 1 5 [644, 4368]) :=
  from_hybrid_multiple_tree 1 5 [644, 4368] tree4368 (by decide +kernel)

private def tree4864 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    reject 3,
    reject 3,
    reject 3,
    reject 3,
    reject 3,
    reject 3,
    branch [
    share 0x16a6748a093748510234785a27984604196a82a1679645932502130 (packedPaletteRows 0 0x0),
    share 0x89a05a217385a1836859049731468349527a79a2643041240579210 (packedPaletteRows 0 0x0),
    reject 7],
    branch [
    ],
    branch [
    ],
    reject 7,
    branch [
    ],
    branch [
    ]]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify4864 : Classical.choose (branch_form_goal 1 5 [644, 4864]) :=
  from_hybrid_multiple_tree 1 5 [644, 4864] tree4864 (by decide +kernel)

private def tree5376 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    branch [
    ],
    branch [
    ],
    reject 7,
    branch [
    ],
    reject 3]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify5376 : Classical.choose (branch_form_goal 1 5 [644, 5376]) :=
  from_hybrid_multiple_tree 1 5 [644, 5376] tree5376 (by decide +kernel)

private def tree6160 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    ]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify6160 : Classical.choose (branch_form_goal 1 5 [644, 6160]) :=
  from_hybrid_multiple_tree 1 5 [644, 6160] tree6160 (by decide +kernel)

private def tree6400 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    ]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify6400 : Classical.choose (branch_form_goal 1 5 [644, 6400]) :=
  from_hybrid_multiple_tree 1 5 [644, 6400] tree6400 (by decide +kernel)

private theorem checked : E19OutsideMaskedGroups0.H4 := by
  apply (Classical.choose_spec (cover_form_goal 1 5 [644] [4116, 4176, 4354, 4356, 4360, 4368, 4864, 5376, 6160, 6400])).mpr
  intro m hm ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (Classical.choose_spec (branch_form_goal 1 5 [644, 4116])).mp certify4116 ht
  · exact (Classical.choose_spec (branch_form_goal 1 5 [644, 4176])).mp certify4176 ht
  · exact (Classical.choose_spec (branch_form_goal 1 5 [644, 4354])).mp certify4354 ht
  · exact (Classical.choose_spec (branch_form_goal 1 5 [644, 4356])).mp certify4356 ht
  · exact (Classical.choose_spec (branch_form_goal 1 5 [644, 4360])).mp certify4360 ht
  · exact (Classical.choose_spec (branch_form_goal 1 5 [644, 4368])).mp certify4368 ht
  · exact (Classical.choose_spec (branch_form_goal 1 5 [644, 4864])).mp certify4864 ht
  · exact (Classical.choose_spec (branch_form_goal 1 5 [644, 5376])).mp certify5376 ht
  · exact (Classical.choose_spec (branch_form_goal 1 5 [644, 6160])).mp certify6160 ht
  · exact (Classical.choose_spec (branch_form_goal 1 5 [644, 6400])).mp certify6400 ht

end E19OutsideMaskedGroups4

private theorem E19OutsideMaskedGroups0.checked : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2_H3_R1_H4_R1_H1_R1.H3 := E19OutsideMaskedGroups0.main E19OutsideMaskedGroups1.checked E19OutsideMaskedGroups2.checked E19OutsideMaskedGroups3.checked E19OutsideMaskedGroups4.checked

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2_H3_R1_H4_R1_H1_R1.H3 := E19OutsideMaskedGroups0.checked
