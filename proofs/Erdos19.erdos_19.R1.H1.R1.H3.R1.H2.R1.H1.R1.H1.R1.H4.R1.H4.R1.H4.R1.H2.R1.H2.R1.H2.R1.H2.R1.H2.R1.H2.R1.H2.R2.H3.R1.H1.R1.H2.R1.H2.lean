import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2_H3_R1_H1_R1_H2_R1

/-! Verify a bounded group of outside-star outside-star colorings. -/

open E19OutsideBoundedCoverage E19OutsideBoundedTree
open E19OutsideHybridTree (from_hybrid_multiple_tree)

namespace E19OutsideMaskedGroups0

private def H1 : Prop := Classical.choose (cover_form_goal 1 4 [52, 2180] [2624, 4168, 4256, 4356, 4368, 4616, 6208])
private def H2 : Prop := Classical.choose (cover_form_goal 1 4 [52, 2180] [2816, 4164, 4226, 4288, 4416, 4672, 4736, 6400])
private def H3 : Prop := Classical.choose (cover_form_goal 1 4 [52, 2180] [2368, 4108, 4162, 4232, 4354, 4360, 4610, 4640, 4864, 6656])
private def H4 : Prop := Classical.choose (cover_form_goal 1 4 [52, 2180] [2320, 2576, 4114, 4176, 4240, 4384, 4612, 4624, 6160])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2_H3_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 h3 h4
  apply (Classical.choose_spec (cover_form_goal 1 5 [52] [2180])).mpr
  intro m hm ht
  obtain rfl := List.mem_singleton.mp hm
  have covered : Classical.choose
      (cover_form_goal 1 4 [52, 2180] ([2624, 4168, 4256, 4356, 4368, 4616, 6208] ++ [2816, 4164, 4226, 4288, 4416, 4672, 4736, 6400] ++ [2368, 4108, 4162, 4232, 4354, 4360, 4610, 4640, 4864, 6656] ++ [2320, 2576, 4114, 4176, 4240, 4384, 4612, 4624, 6160])) := by
    apply (Classical.choose_spec (cover_form_goal 1 4 [52, 2180] ([2624, 4168, 4256, 4356, 4368, 4616, 6208] ++ [2816, 4164, 4226, 4288, 4416, 4672, 4736, 6400] ++ [2368, 4108, 4162, 4232, 4354, 4360, 4610, 4640, 4864, 6656] ++ [2320, 2576, 4114, 4176, 4240, 4384, 4612, 4624, 6160]))).mpr
    intro m hm ht
    simp only [List.mem_append, or_assoc] at hm
    rcases hm with h1m | h2m | h3m | h4m
    · exact (Classical.choose_spec (cover_form_goal 1 4 [52, 2180] [2624, 4168, 4256, 4356, 4368, 4616, 6208])).mp h1 m h1m ht
    · exact (Classical.choose_spec (cover_form_goal 1 4 [52, 2180] [2816, 4164, 4226, 4288, 4416, 4672, 4736, 6400])).mp h2 m h2m ht
    · exact (Classical.choose_spec (cover_form_goal 1 4 [52, 2180] [2368, 4108, 4162, 4232, 4354, 4360, 4610, 4640, 4864, 6656])).mp h3 m h3m ht
    · exact (Classical.choose_spec (cover_form_goal 1 4 [52, 2180] [2320, 2576, 4114, 4176, 4240, 4384, 4612, 4624, 6160])).mp h4 m h4m ht
  have certified := from_cover_form_goal 1 4 [52, 2180] ([2624, 4168, 4256, 4356, 4368, 4616, 6208] ++ [2816, 4164, 4226, 4288, 4416, 4672, 4736, 6400] ++ [2368, 4108, 4162, 4232, 4354, 4360, 4610, 4640, 4864, 6656] ++ [2320, 2576, 4114, 4176, 4240, 4384, 4612, 4624, 6160])
    [0, 0, 0, 0, 0, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 2, 2, 2, 0, 0, 0, 0, 2] (by decide +kernel) covered
  exact (Classical.choose_spec (branch_form_goal 1 5 [52, 2180])).mp certified ht

end E19OutsideMaskedGroups0

namespace E19OutsideMaskedGroups1

/- Verify a bounded group of outside-star outside-star colorings. -/

open E19OutsideBoundedCoverage E19OutsideBoundedTree
open E19OutsideHybridTree (from_hybrid_multiple_tree)

private def packedPaletteRows : Nat → Nat → List (Nat × Nat)
  | 0, _ => []
  | n+1, bits => (bits &&& 8191, (bits >>> 13) &&& 15) :: packedPaletteRows n (bits >>> 17)

private def tree2624 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    reject 1,
    branch [
    color 0x53029741a5384938a8607459a57927850986a2716811432201340,
    color 0x903874952a37a694874a960786a29570681382a66811432201340,
    color 0x63971890065517a4a9450372a39740743862a4684715212623150,
    color 0x47a359483a55a39625840a7851679697a62741891601231024350,
    color 0x40928a7367581a94369142027565a068978619456913217503820,
    color 0x423571495368a5975968aa6148967408593865747601232024310,
    color 0x9547238291662a95a5693703a569707658487a548a14321104230,
    color 0x97083564057a8524369478247965396a8218439a641a121203570,
    color 0x41538762309967525849a6a2758859a64a9368577602131014320,
    color 0x4258a57093663475a690863879a981075a7958133611232025140,
    color 0xa94128520539766958307813a7606758427681547834121094230,
    color 0x459871a346929748086352a685942874a0336574a912161035720,
    color 0x41785a62859895a7657490aa59643426796a42783602131014250,
    color 0x4a0558389749184a7934610476230986a672395a2a12172603810,
    color 0x418436527a09276a58396a5987379a5866a298575603121014230,
    color 0x460551427898a6a50748694327a798a058567a323613123205140,
    color 0x815396a30a9268398704667893505678442987a57624121014230,
    color 0x367a2594761a254795872308369a50a3597936a45611246403120,
    color 0x4534a28609517a59854967a795a63871496184732601232304150,
    color 0x6987235a1907a459092634882a7358069563a8474a14271013520,
    color 0x46275a930489548254316876549a9865112596787601237301240,
    color 0x423768a05697958569a0793587a7a8016a9651835611232023140,
    color 0x4237660a78395a758a649a784955a498694685311601232524370,
    color 0x6148a3690729838793065a3719805867497651245924121074230,
    color 0x34850377a46679a295860a2263758a58309a68535612141013420,
    color 0x4654975256876a913549760897a2381a41a23498a602132304150,
    color 0x965aa9020477a8963a69758534648205787312940712131483260,
    color 0x43a6615984789a74548327592a61785032a718595603126203140,
    color 0x483a6a40798765a59072378649590216a24981a65612134302170,
    color 0x1471539068623aa685907398a710765849a721546924321084230,
    color 0x7328a62099645856a9408a16954085673192a6538543121013240,
    color 0x748a1970a639581a80957516482309287a6372946523146204310],
    shareMany (0x504423151537a84a9678963a470786a28096867a952673125203140, (packedPaletteRows 8 0x9c08248826420512018500c20a60a11012)) [(0x4859736551a0a23a3794264089794a750349376184a176121206350, (packedPaletteRows 7 0x470022881142099012c28161205012)), (0x30458564a969574789232670a531a378379a4a31829176121206450, (packedPaletteRows 6 0x23200144089802c882222150a0))] [exclude, color 0x6970314685a0564a597a52984738a146708847937912231123650, exclude, exclude, exclude, exclude, color 0x6839542a7658a429535140a6a5684937a26834794701128013250, color 0x6a24947312083a598a785302697389506576984a9a12141502430, exclude, exclude, color 0x52334827509aa1963160839775a43a65846a98258709124415230, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x364085129a578a647961607485a2637919a70858934572123302160, (packedPaletteRows 4 0x8c8024882224090a0)) [(0x45a072319143492a7986968a5029548a607581836a5871632201340, (packedPaletteRows 5 0xbc005a1054881e280f108)), (0x2a804a1359137966478a95864096578270658139275861432201340, (packedPaletteRows 5 0x15440aa04550112210b0a0))] [color 0x5a3294738469237846a658094467a5815892957a3701123015240, color 0x96a5724985005641a87538097873a096a8173624a721132213650, color 0x5149a35634067a2a78962a954752978305a984724763121013860, exclude, color 0x54382456a983a249569574a97a86461709562a853701128016240, color 0x4538524a7928653a28464538091673a6a3493a676701127019280, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x5699271882a0564a1653a50947a7539403748683a76761212403150, (packedPaletteRows 7 0x1e04264413204288444280e1211088)) [(0x9a708139295506564a735486076837144072852a589781231143260, (packedPaletteRows 8 0xae0055202a8215408aa0234822224050a0)), (0xa2869471830057518a905978467a93643640854365a461212523170, (packedPaletteRows 5 0x139002a043488262091088))] [exclude, exclude, exclude, exclude, exclude, color 0x423a517659687876946983a7456a9584a03a34853701212025160, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x4958234a763a7537258a634098519643869a1278a95670121014230, (packedPaletteRows 6 0x2780158109a102c821e120f088)) [(0x413a7546954a86368212607a896839a579348951724570125204160, (packedPaletteRows 5 0x15220a9013c481e21070a0)), (0x415823693a428758249764a059a937643658975a863670121013240, (packedPaletteRows 4 0x1a040d009e4205102))] [share 0x92568a72b7814a983548309653a458945676942a5410321106230 (packedPaletteRows 11 0x5e401f020f5002a105cc02a441721069045c482e2217108), exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x634931880a5a9527857a014256738a3411675a934707126263980, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x538696a7a2005789a164a5803643850743867692841291212143750, (packedPaletteRows 6 0xf80098103a014c44262095082)) [(0xa37595832405068976a46082972648064a896197543741231a13520, (packedPaletteRows 5 0x13900ac082c881640850a0)), (0x3647567a018506a8649890314724939a03862358746471252923510, (packedPaletteRows 5 0x1181079103c811624150a0))] [exclude, color 0x6387542362507845a92a9869a68a7698391873454902151013720, exclude, color 0x3085a5771838446395697023a9a36849607a69589612121207530, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x4953632573668a8a249647a518a742a780455149832270121015360, (packedPaletteRows 9 0x13c009a044d010e4407204689034421e140f082)) [(0x35491523a68a7449a6367495786a2180743563587912702121053a0, (packedPaletteRows 4 0x99404c82264083120)), (0x514863247965a4462986378a97a5363a9078a837529270121013460, (packedPaletteRows 3 0xd0206804f0a0))] [exclude, color 0x5138048749a37954a8695202a59763908372658a2764121016340, exclude, exclude, color 0x41375836a9765a62736584094627a9a8552498378702121014360, exclude, exclude, color 0x4299846a391263a518674a5768325657084854798210312074130, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x543324a985803a71869a69053296a87407619554768671124205130, (packedPaletteRows 5 0x1581039101c820a2405108)) [(0x514403867379a48a295963a2803287a5a6758959427276121016430, (packedPaletteRows 5 0xb8101a042488124081104)), (0x327984134a0926a62934530a875a8693607584847a9791121504230, (packedPaletteRows 3 0x46401a4091120))] [exclude, exclude, exclude, exclude, color 0x62354a2784aa879415043984598678107939a6279703126613240, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x39545467a90498a751686102373a82708a6928637a9671124203510, (packedPaletteRows 7 0x4f0023021342049012c5016208b102)) [(0x3945458a57063aa76197610248396280497a2a37659671123204510, (packedPaletteRows 5 0x13c009a202c88164089102)), (0x3954546aa90498a75168610237873270385a23875a9671124203510, (packedPaletteRows 5 0x13c008c084d08268089202))] [exclude, exclude, exclude, color 0x413a658867209754956430aa743049786692a7488725121016250, exclude, exclude, exclude, color 0x345243a9350789176568172a6897659a38795a636701124203510, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x4153234a7868098925a6a475a6793493687572965a8570121013240, (packedPaletteRows 4 0x1a040d008e4045140)) [(0x41362589a83205a45736734879436a867a95952674a570121016230, (packedPaletteRows 4 0x1a040d00aa4405120)), (0x41532348946208879566879aa65734736a589a26573570121013240, (packedPaletteRows 4 0x1a040d00aa4105120))] [color 0x78946732696832a9584179a341257658a0935746a310213041820, exclude, color 0x489562769914a2a198746a8347537280675a32616810315057240, exclude, exclude, exclude, color 0x3761923866057897a34a978248653109753a81429840125542160, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x5132346a497580759962807a4a72860837918945a21a76124013560, (packedPaletteRows 4 0x9c081c440e2107102)) [(0x314205695a53747849627a088a5296784391a93872147612501a360, (packedPaletteRows 3 0x4e04022801104)), (0x4132954a57863074856290877a8692093745a852493376121015460, (packedPaletteRows 3 0x4e40068103402))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x679498a25a23235683a48596a861375670848194657150121074230, (packedPaletteRows 7 0x3f000f020f42039084c48262113104)) [(0x71228a3945605987203576896a347848a579a762954983161014230, (packedPaletteRows 4 0x1a040d008a4091102)), (0x3752642335699168a16a8047849563487a51a947825570123014260, (packedPaletteRows 4 0x7a103d020a4415202))] [exclude, exclude, exclude, color 0x4533584a8298962564735a1579696a3041726438670712101a250, exclude, exclude, exclude, color 0x936281528748a49305463795796687034793a4814715212061850, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x60948a38613147a4952752869027694558079a37564941231508320, (packedPaletteRows 3 0x3e042a4409204)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3942689675723056a28150649845873614598a75493a70127314260, (packedPaletteRows 3 0x4f00268405202)) [(0x3742695a306275859a6150849341a378a49558724a6970127614230, (packedPaletteRows 1 0x5220)), (0x374862753429a0a853615034986198a35a644a29876970127614230, (packedPaletteRows 2 0x1e900f408))] [exclude, color 0x3546a449a8350a79351526987186a8369968234a6720124012350, exclude, exclude, color 0x54342782539975848619570798654a47116293843760123016250, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0x36946290172a89a75467453086364594a307582a3498a1121053260 (packedPaletteRows 1 0xf810),
    share 0x4935524a862430758946a7596138971796858627351370123016240 (packedPaletteRows 3 0x4f00268055280),
    share 0x92a7839018576945684537a068457a46a089391a546a51232023170 (packedPaletteRows 4 0x9c0815020a804d208),
    shareMany (0x4179843a86308a257356a047798a3605768462475a8562121014230, (packedPaletteRows 8 0x3c080d0206805328099104c84264093202)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0x324059873a5a19915788657304a84657469a0374689671212023150 (packedPaletteRows 2 0x230205408),
    share 0x3148564a569024739a146a893729378581366753982570125206140 (packedPaletteRows 2 0x232003402),
    share 0x3250413485769aa34875697a03a6959467088795641671212021430 (packedPaletteRows 1 0x5402),
    share 0x425539a30463097856a641581a68759637a4a784619870212124350 (packedPaletteRows 2 0xa8105402),
    share 0x385946714970a598726a013961358207a389a352647574125206410 (packedPaletteRows 4 0x8e004e40228211402),
    share 0xa58294aa730289765036957841839597286a1257694653141014230 (packedPaletteRows 3 0x16402b020b404),
    share 0x423566041a83a864996753a085917654a973793a541370212125460 (packedPaletteRows 3 0x4e040a8105402),
    share 0x4a085612547391946a363082a552378a38940653647a11271708420 (packedPaletteRows 2 0x23200d810),
    share 0x36864175a475a0135862549086483972a536a762193970127234180 (packedPaletteRows 0 0x0),
    share 0x63875492635017426a9089564a435695a8473a12897a91213708260 (packedPaletteRows 1 0xf900),
    share 0x35a64879102408194a5685474392657651985769a32870123236140 (packedPaletteRows 0 0x0),
    share 0x36924534857a63679054a178837912608a455748692a71123205610 (packedPaletteRows 0 0x0),
    share 0x39a487124630859a304a36876382955670847249a65961212054130 (packedPaletteRows 0 0x0),
    share 0x4532378759a4a8943963a0527165a36a49081456978870121216430 (packedPaletteRows 1 0x13810),
    share 0x3475457a237995268468590a1a9865690a87a182467870121614250 (packedPaletteRows 1 0x7810),
    share 0x05a14837466958874696091a318a524a92079357a48562135203410 (packedPaletteRows 0 0x0),
    share 0x249354618560a934705147897a68946780a138a9576561232021340 (packedPaletteRows 0 0x0),
    share 0x5a46929607849271a85a027375438960871a38a5169461234305120 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2624 : Classical.choose (branch_form_goal 1 4 [52, 2180, 2624]) :=
  from_hybrid_multiple_tree 1 4 [52, 2180, 2624] tree2624 (by decide +kernel)

private def tree4168 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x35461089287974a5423597538640654a8a93271a789972161016250, (packedPaletteRows 3 0x56042a8081104)) [(0x3690758135aa34284897675a1430489780567a76a98942112205630, (packedPaletteRows 2 0x1b8015410)), (0x367590a3297623984816a745810aa4758465091a849922112045670, (packedPaletteRows 3 0x2e802b2007810))] [exclude, color 0x3645a68157973a841936892a62653734208a87518502115042760, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x34291a835644867575a936924aa82757309621768356701a1012340, (packedPaletteRows 5 0x13a008c802508264055102)) [(0xa375328492a45067964a320758a879086392792183a894151102340, (packedPaletteRows 4 0x6a102c881a408b202))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x564088a23892957a54679a2460379490654a37a1568472131103520, (packedPaletteRows 5 0xdc00ac8055042a4051104)) [(0x572378a32944507a456690a58286950a9482a681793982131103750, (packedPaletteRows 3 0x36041e8089104)), (0x978a55a32a729076564870369a249804985a3681542462131103570, (packedPaletteRows 3 0x3500aa404d110))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x309568a16145209848275745369a485786a47939a48912121706250, (packedPaletteRows 4 0x7c080504028095204)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x7a281a936458746093a48468279a695257982168735590131012340, (packedPaletteRows 4 0x4c0855200e8415402)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0x8031a298349915379a61556780736a65078478452a9574212204130 (packedPaletteRows 3 0x56802a8403202),
    shareMany (0x50a8918773279a485463876a504369a609289253164462141103270, (packedPaletteRows 4 0x3c0835011a4211202)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0x30675819741a53264256865703a996a583a407a7348912121807250 (packedPaletteRows 0 0x0),
    share 0x941732a9025a74566384a84560799a6487055618932752131012340 (packedPaletteRows 2 0x230215500),
    share 0xa8786532459405a7394869a428467a72a9682671835560131102340 (packedPaletteRows 1 0x13420),
    share 0x3418052678aa64755466439a0293848753065a19387a62121013540 (packedPaletteRows 0 0x0),
    share 0x6a494375579024726899504a768a960386a726718535a3121103240 (packedPaletteRows 3 0x46042a8415402),
    share 0x9187293456301986157045386779385067847a86259654212204130 (packedPaletteRows 2 0x2b0203402),
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    share 0x84a87194426603255378a506786259075a946a931749a2131104320 (packedPaletteRows 0 0x0),
    share 0x5a086761398a54491377349180348280693a3754926972152206510 (packedPaletteRows 0 0x0),
    share 0x57081576338690498a569413a52a648347a93a94827962112027850 (packedPaletteRows 0 0x0),
    reject 1]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify4168 : Classical.choose (branch_form_goal 1 4 [52, 2180, 4168]) :=
  from_hybrid_multiple_tree 1 4 [52, 2180, 4168] tree4168 (by decide +kernel)

private def tree4256 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x36552429370718a9918780354248a3568a07497683a961216405120, (packedPaletteRows 3 0x55012a410b204)) [(0x4566232897071a58a1979046323854a98407367954a951215306120, (packedPaletteRows 1 0x15240)), (0x40662834a75319287197980a6432854a8437069a573971215506120, (packedPaletteRows 1 0xb840))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x24713164a80957a4968640579853a96280178195263983752203140, (packedPaletteRows 3 0x3604128115208)) [(0x216431974a89054281a6450897a39586a81757621a3973752203140, (packedPaletteRows 4 0x8c200510024209208))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x45803927986a124541872063a8693783560a374a691961219a03520, (packedPaletteRows 4 0x5e00561013020b402)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0x837a3942656a2807546596047a1893087a954197a58941213031260 (packedPaletteRows 2 0x1b0807402),
    shareMany (0x862193a44851297a84a50267586973705684a971368970213354120, (packedPaletteRows 2 0x1b8009810)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0x405359466067821918a762a04339487a835702a2845921219735160 (packedPaletteRows 0 0x0),
    share 0xa696173481014a8259684075967a52391a782789a53583452203140 (packedPaletteRows 4 0x9e0056041a810d402),
    share 0x40a9657243582a1618a723489089738603943964571931215504620 (packedPaletteRows 3 0x57001b200f810),
    share 0x6329871265458a0946587a02a536870a49625974a369a1213031480 (packedPaletteRows 3 0x1f001f2009840),
    share 0x47621349a4528385a6a0758939827a85607491a7564580213364120 (packedPaletteRows 2 0x1f8015810),
    share 0xa787925a6438074568614a053a674206249549356a2521213031970 (packedPaletteRows 2 0x1e8213402),
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    share 0x457923017867105aa5962809896a1408a635924768a5a1324342710 (packedPaletteRows 0 0x0),
    share 0x756a349241385084a072985a5176829650748a31946461231079320 (packedPaletteRows 0 0x0),
    share 0x694532519a0876a68a780642519a7404a5387234815841321705360 (packedPaletteRows 0 0x0),
    share 0x742538150324a9a79498a6055637818560746921a87a71321046230 (packedPaletteRows 0 0x0),
    reject 1]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify4256 : Classical.choose (branch_form_goal 1 4 [52, 2180, 4256]) :=
  from_hybrid_multiple_tree 1 4 [52, 2180, 4256] tree4256 (by decide +kernel)

private def tree4356 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    share 0x379484792a651028a629452083692a653783a936547861071513420 (packedPaletteRows 1 0xf420),
    share 0x791487a6075980232a5494a59381365448a7a235467851026617290 (packedPaletteRows 0 0x0),
    share 0x73458192944a73285867a6a35082a53667546524798a91012061730 (packedPaletteRows 3 0x1f00269007420),
    share 0x76493a292442189396a563a470a83765576427518a98a1012057130 (packedPaletteRows 3 0x2e040e820d402),
    share 0x724569346a28439a4183a76890632a575764a185794891012025130 (packedPaletteRows 2 0xf0205402),
    share 0x231a9455039876579a374068958a127460a59836a21654182201340 (packedPaletteRows 2 0x1f0215408),
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    branch [
    ],
    share 0x73645a9a6325873827556183098576949a3194128a7471024016250 (packedPaletteRows 0 0x0),
    share 0x245a9358531620a9537963a84787349a64854826a95671021014230 (packedPaletteRows 0 0x0),
    reject 1]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify4356 : Classical.choose (branch_form_goal 1 4 [52, 2180, 4356]) :=
  from_hybrid_multiple_tree 1 4 [52, 2180, 4356] tree4356 (by decide +kernel)

private def tree4368 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    share 0x834a983274029613619a53a0959672a8508674578a6761412204130 (packedPaletteRows 2 0xe8407408),
    share 0xa69354a2394807957a834684033168a2576457128a9940112261730 (packedPaletteRows 3 0x46101a840d402),
    share 0x325a7836344190a77a298475a84653508467a175926891021615230 (packedPaletteRows 1 0x13440),
    share 0xa29487286a3210a78957a6959583265076846451398751413304120 (packedPaletteRows 2 0xf0801404),
    share 0x21456813a9973296758a386585397650678469a2417780412204130 (packedPaletteRows 2 0x2a9003420),
    share 0x6193a417083a7275963480599a62855078642659a17874312204130 (packedPaletteRows 2 0x68415408),
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    share 0x64735a68547236a29736389a3912a458a4074158792271021018560 (packedPaletteRows 0 0x0),
    share 0x64532798931460a869467a382a97654578a38234a79371021012460 (packedPaletteRows 0 0x0),
    reject 1]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify4368 : Classical.choose (branch_form_goal 1 4 [52, 2180, 4368]) :=
  from_hybrid_multiple_tree 1 4 [52, 2180, 4368] tree4368 (by decide +kernel)

private def tree4616 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    reject 1,
    reject 1,
    share 0x61948a2a9525761858a67a7913536436850792374a8830124409210 (packedPaletteRows 1 0x9900),
    share 0x485764202867913a79393a48606a755760848591427291312054130 (packedPaletteRows 0 0x0),
    share 0x317426a289941385297a69071843659a68276285a74780143306210 (packedPaletteRows 1 0xb810),
    share 0x62a2560587149aa86793479a8654735428064983625980131315270 (packedPaletteRows 1 0xf840),
    share 0x6a2894305928a6a7428376a19446532863079135278830115571240 (packedPaletteRows 2 0x17080f810),
    share 0x64a4723934791260598a25607889a50a783437956a4a62151014320 (packedPaletteRows 0 0x0),
    share 0x046586469815374a97179831407239830946357a286972152206510 (packedPaletteRows 0 0x0),
    share 0x5642869508475a47a6375304898a138093643a674129a1221102650 (packedPaletteRows 0 0x0),
    share 0x957266a5054137473927a384029a4886a09735489a6981231016520 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify4616 : Classical.choose (branch_form_goal 1 4 [52, 2180, 4616]) :=
  from_hybrid_multiple_tree 1 4 [52, 2180, 4616] tree4616 (by decide +kernel)

private def tree6208 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    ]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify6208 : Classical.choose (branch_form_goal 1 4 [52, 2180, 6208]) :=
  from_hybrid_multiple_tree 1 4 [52, 2180, 6208] tree6208 (by decide +kernel)

private theorem checked : E19OutsideMaskedGroups0.H1 := by
  apply (Classical.choose_spec (cover_form_goal 1 4 [52, 2180] [2624, 4168, 4256, 4356, 4368, 4616, 6208])).mpr
  intro m hm ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (Classical.choose_spec (branch_form_goal 1 4 [52, 2180, 2624])).mp certify2624 ht
  · exact (Classical.choose_spec (branch_form_goal 1 4 [52, 2180, 4168])).mp certify4168 ht
  · exact (Classical.choose_spec (branch_form_goal 1 4 [52, 2180, 4256])).mp certify4256 ht
  · exact (Classical.choose_spec (branch_form_goal 1 4 [52, 2180, 4356])).mp certify4356 ht
  · exact (Classical.choose_spec (branch_form_goal 1 4 [52, 2180, 4368])).mp certify4368 ht
  · exact (Classical.choose_spec (branch_form_goal 1 4 [52, 2180, 4616])).mp certify4616 ht
  · exact (Classical.choose_spec (branch_form_goal 1 4 [52, 2180, 6208])).mp certify6208 ht

end E19OutsideMaskedGroups1

namespace E19OutsideMaskedGroups2

/- Verify a bounded group of outside-star outside-star colorings. -/

open E19OutsideBoundedCoverage E19OutsideBoundedTree
open E19OutsideHybridTree (from_hybrid_multiple_tree)

private def packedPaletteRows : Nat → Nat → List (Nat × Nat)
  | 0, _ => []
  | n+1, bits => (bits &&& 8191, (bits >>> 13) &&& 15) :: packedPaletteRows n (bits >>> 17)

private def tree2816 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    reject 1,
    reject 1,
    shareMany (0x523309a468465731a769967230a8a47914a07592814476125052130, (packedPaletteRows 8 0x8c204e0422480722088a00c282a1051050)) [(0x5233869a504162774836a6895035793a9a08672a194174121045230, (packedPaletteRows 5 0x158102a103c482220530a0)), (0x473a095861549638a759965827a253a71380264a183376124042150, (packedPaletteRows 6 0x27020f5007a011480822213012))] [exclude, color 0x6433a2079518938923a945a0868476a6740a58471725121054230, exclude, exclude, exclude, exclude, color 0x5133257549868a741764908526a938a919648a726704123032150, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x936a258140293464a9874807956479285086717635a751132201340, (packedPaletteRows 4 0x3a1054a02a410b204)) [(0xa345284190763429a83669078a674a5980765156978781132201340, (packedPaletteRows 3 0x2c880a21090a0)), (0x4157a28630346979783163980a3a579858a016946a5672124042130, (packedPaletteRows 3 0x3c812a240b104))] [color 0x563a7237841269287566538078a491549a7953a81704121043260, exclude, color 0x513a72493465088963a67890aa24705781984a794762124052160, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x93a642a837540987965769230a218763047a656a945581521012430, (packedPaletteRows 6 0xf8007420489054281e1215088)) [(0x73a468075546a98695396520a7218763a974052a948591321012430, (packedPaletteRows 5 0x7410491014421a20910a0)), (0x83a4520595879694563697208a2168737984056a745a71321012430, (packedPaletteRows 2 0x1b0207410))] [exclude, exclude, exclude, exclude, exclude, color 0x63472483754a95693a8a256216873a786059a4678a01521012430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x4a3626815529867849a164709359873a73a49523748370125041260, (packedPaletteRows 7 0x57002a8215402691034820a240b108)) [(0x483a32516562a87596a1675904647893a8752945378970123041260, (packedPaletteRows 6 0x238011420a90854822a404f0a0)), (0x324843619592a49832756740a8a569836a747a56319170121056280, (packedPaletteRows 5 0x78102a013c80922409102))] [color 0x5233494645a7898237761409387563967a1a92686710125051230, exclude, exclude, exclude, exclude, exclude, color 0x5a33405a41853965a46948042689a890587231951726121062340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa75892534895403495646a20976a870876a92167835691321012340, (packedPaletteRows 6 0x1f80098107a104488224213102)) [(0x645532073a96547a98689620a78a95938a062176835a71421012340, (packedPaletteRows 6 0x2302094204a082c88164087120)), (0x4256a30858946774a928763490a9749780563178625591231013240, (packedPaletteRows 5 0x5404691054442a2095102))] [exclude, color 0x5a849532675046498a76a499826327a8521678358a01391012340, color 0x7a85361325908465652a9073475072a4949827639a21161043850, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x31429569a5346157984628a57a3289486075a654789870123032410, (packedPaletteRows 8 0x1a100d021e410520278844c411a140d088)) [(0x4735268145829aa2976698371a34966470389568374370125054210, (packedPaletteRows 6 0x1e8115220590454480a20510a0)), (0x4237891535863a6795461a489a4271a45096568a942370123062510, (packedPaletteRows 6 0x1e408f202889044422220830a0))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x4237098a354827a6935861379095463a675a91a2865571124041230, (packedPaletteRows 6 0x23020542079103c821a4081104)) [(0x34902865982a135763aa5376406a378570856452a78861421104230, (packedPaletteRows 4 0xac084c90262805120)), (0x32404764981325587a3a9563806358a7708564926a7871121a04230, (packedPaletteRows 5 0x158102a104c90262809110))] [exclude, color 0x458679006a423349a57a3108967a88039541a3749712512241560, exclude, exclude, exclude, exclude, exclude, color 0x53448a4930576a93256137227893a76958157a488701124201530, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x52363498046527a8975965780aa45871a036872a491471124061250, (packedPaletteRows 7 0x4e040a840d22069011c480e2207102)) [(0x4359628a2348577648906a5749974a816a05a739561571123031240, (packedPaletteRows 3 0x1490264081110)), (0x3248a3759567204a68376890a3935a01a4866529841571125061230, (packedPaletteRows 5 0x138402a1024881e2215102))] [exclude, color 0x5849a56632759a6524361a480739a34852987a454701129031260, exclude, exclude, color 0x52395a7486986a2576148054573498a7637268a96701123031250, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x543829a51426036873167a89a146977695a39527683370124045210, (packedPaletteRows 5 0x9402890444810a2415108)) [(0x35482a36152a077629168974914386693487a756493470125053210, (packedPaletteRows 4 0x5a043c88224045102)), (0x38427693452607a58366a7931345a89158a767a2195570124041230, (packedPaletteRows 5 0x11c008a01148826408f120))] [exclude, color 0x593728314680a84a39679a33a2475147825671984760125052130, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x35467867057963a32963804282549aa149874923817271125054160, (packedPaletteRows 5 0x138105a0134822a4095104)) [(0x5246838543197097a065897aa6243597a0687a32984371123062150, (packedPaletteRows 3 0x150412480d202)), (0x3456026584179379a763280a28a3959a8706a946825571124046130, (packedPaletteRows 2 0x230809408))] [color 0x3048735582a6469a67843904a39717904365769a9612215107280, exclude, color 0x35477930569a48a586150a734589a632762147394712214061250, exclude, color 0x6233a7959248a674158068549a396748114628794705123031250, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3a42635961459758385267a3763a8919a08548721a9570124042130, (packedPaletteRows 8 0xae0046042a8411210290434481a208d102)) [(0x374298535146a38598695a735267a81a90734673192670124042150, (packedPaletteRows 4 0x8c083d082a4413108)), (0x314293a95864a9357762508186724a57a839658a379470124062310, (packedPaletteRows 4 0x1a100d020a404f110))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3655329494a0877864a4609a8184a635a2306978623071215153240, (packedPaletteRows 2 0x27080f220)) [(0x3a44395a659072279585608971785a348630a927683071214143250, (packedPaletteRows 4 0xae0055082a820d240)), (0x3844395a25a087679525607981795a36a6309828643071214143250, (packedPaletteRows 4 0x8e0045081a4409208))] [color 0x325a7945408629867a467390164538768a9376988701215153240, exclude, exclude, exclude, exclude, color 0x324a345790a75896560389196a758897623842676701214143250, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x41362a9825673058a9686795149a365854a7742839a370123041260, (packedPaletteRows 4 0x8c080d0206804b220)) [(0x5948275963154a4a68326347801679487a93382a179a70121062540, (packedPaletteRows 3 0x4f00268407202)), (0x3952a53764135aa7948164879072a31886948659472470123062510, (packedPaletteRows 2 0x278013408))] [exclude, color 0x36432838529a4a9547461a590a85356799781a635710218061240, color 0x92a9a13357284645a976580536479576178935a18340123061240, exclude, exclude, color 0x614a643086979681957208128453757a982a97535703124342610, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3247a59485609247a68061857456a39058a7a813679671213301240, (packedPaletteRows 5 0x118402a1015010a8053204)) [(0x324a079405879a86942461870356849a03675718329671215351240, (packedPaletteRows 4 0x2a0254882a420b202)), (0x38449a592573089a5477618504674a0268955317269671213031240, (packedPaletteRows 4 0x8e004508228055280))] [exclude, exclude, exclude, exclude, color 0x93a8a40270379316035a796657950768441692586712412254130, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x51378945a46178896576a4252596a367890432a1697470213032150, (packedPaletteRows 4 0xac200d081e4107202)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x46579278031a49a45a6498055863478257699315a82371213062140, (packedPaletteRows 4 0xac0835009e420f202)) [(0x325586949416703a706789a3a493858670a27a16284471215052130, (packedPaletteRows 3 0x4e100a820b202))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0xa490328925366a17538679a097a53850687471864a5851412204130 (packedPaletteRows 3 0x1e0412820b204),
    share 0x3244586a053672584a9961780a793154a75096a6785671213031240 (packedPaletteRows 3 0x4e040a8405404),
    branch [
    color 0x6432a827856919786425948704a97326a4874536871019330a120,
    color 0x46988537948a22a1696a951706543346752a7614a810218705290,
    color 0x4593546a310876857367582164a95a46827861948703121204350,
    color 0x2894731510726654365918a69a75876434658a978510392203410,
    color 0x354753847868a491264039176324a859191567281706127203540,
    color 0x56649931a273568aa4387502879157083793a4621704121234650,
    color 0x98a241a3086895730468957576a1406926a719527543271102340,
    color 0x75369a42a8043592a808765145879157a8279561a846123301240,
    color 0x24518695a62a958135049784a8357749698174367610232304150,
    color 0x57a498451a668a977596320324857a19626741384610234302150],
    share 0x35401a86259a746a75986249703826975a847684531471213031520 (packedPaletteRows 1 0x11810),
    share 0x423a586a1509645a879689276431789754a27948531370213102560 (packedPaletteRows 1 0x5402),
    share 0x5430185324896769aa6273909a87257958a33745618671214043120 (packedPaletteRows 2 0x170209408),
    share 0x364a382468731985775098a145396a2a745897a1524570216104230 (packedPaletteRows 3 0x1e041aa00d402),
    share 0x34528354039786a7476a408291546a197a68a763981670125251340 (packedPaletteRows 0 0x0),
    share 0x42a38642570891753a989a05722947860796a574536951131604320 (packedPaletteRows 1 0x9810),
    share 0x4653817a23597473849a5132809a653879a1894a567670126201430 (packedPaletteRows 1 0x15810),
    share 0x7925a42768049134689945078a546306a257a7965238a1131307240 (packedPaletteRows 1 0xd840),
    share 0x35829486743a8994763637121753a6a69408614a758570125201430 (packedPaletteRows 0 0x0),
    share 0x3a896043592478546463789029637178106a67952a1a81252013540 (packedPaletteRows 1 0x9810),
    share 0x3572aa34457919648467980294836a68301751a9783870125253140 (packedPaletteRows 0 0x0),
    share 0x46373a23560487549951783aa982171409856845792570126261430 (packedPaletteRows 1 0x13810),
    share 0x5a3987681203a9865467930573156906587415674a8872421014230 (packedPaletteRows 0 0x0),
    share 0x9486305715724a72a58138903a4719589a62a659487462134023510 (packedPaletteRows 0 0x0),
    share 0x34a482975370869a505246896719487a806291536a7561231012340 (packedPaletteRows 0 0x0),
    share 0x89a0452451677694845973a0a3476962a08537652a8561231013240 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2816 : Classical.choose (branch_form_goal 1 4 [52, 2180, 2816]) :=
  from_hybrid_multiple_tree 1 4 [52, 2180, 2816] tree2816 (by decide +kernel)

private def tree4164 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    branch [
    color 0x368597a213291864276a7456093348a48377a5488112051045260,
    share 0x978671249aa32572a8755098456384145675b9878631021109230 (packedPaletteRows 4 0xbe0055082e810d220),
    color 0x3675a924474917856a728306a4a2896386519a548512019032170,
    color 0x35146285a9827454923875680434a797a98367198712061016250,
    color 0x9a545231983179a389a4a073446385245677a4698662012205130,
    color 0x5a9a346837125748957609a834531684657742959721021106230,
    color 0x3259178364725562a984065797389619a35a56836741021103240,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    color 0x3742a50341925879a645607848592a69a17176355612032891340,
    share 0x5a49824152a96695b88607354b384717b5a13a79a812031603240 (packedPaletteRows 0 0x0),
    color 0x388942147295657a187608351963a749675a76896412034503210,
    reject 1],
    shareMany (0x3485a25183962795892a66154083763463497a16489941027071250, (packedPaletteRows 6 0x2b4009420aa012c882a2405102)) [(0x347562a1968837659243a615304a8a4991857a25348841027071260, (packedPaletteRows 4 0x5d0056402a804b220)), (0x34a56281a83927459326a61540987953983476194a3841027071250, (packedPaletteRows 6 0x2b800ba004a1054c0164405102))] [exclude, exclude, exclude, color 0x36985a173615a294759176043a8a98483464687984120722031a0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x297a489134862143435a93a60838976a57641625a946a7012027130, (packedPaletteRows 4 0x8c802c8822240b102)) [(0xa128449813a69235943a83a60437956857642657419687012027130, (packedPaletteRows 3 0xd0816404b108))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x5327948a1784923a645a645097613948562798a7561872013061240, (packedPaletteRows 5 0x7c00ac080d020e8043300)) [(0x48775581339a982654696a105732a9456247146a832622013071850, (packedPaletteRows 5 0x9810aa0854821e4055102))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x579a7628962a14384a1533459a02286945354a43576831017079120, (packedPaletteRows 4 0x6a403d022a500d208)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0x69a8798525126a344792851340a943651247326a987a41036071250 (packedPaletteRows 4 0x7d002e041e8411210),
    share 0x71896951648a3289594a35a704823675657427a4518a43012026130 (packedPaletteRows 5 0x94801a102488264113202),
    share 0x89274941539a128776467580a32a3685657418a5649a53012029130 (packedPaletteRows 5 0x9a006c084d021e410f202),
    share 0x4a292768573a4038786a408941a23179250a5834675831613501620 (packedPaletteRows 2 0x268215408),
    share 0x3659721a846a0493a836906985a7345620879a53781481514701260 (packedPaletteRows 2 0xb2007810),
    share 0x26a64971a3231425589a449078825367576414859a6953012086130 (packedPaletteRows 1 0xf500),
    share 0x28633a1873490a525466490758945687a7935762913a51412203180 (packedPaletteRows 1 0x11c00),
    share 0xa9468932a37148328a9678903a713659675415a7624584021016230 (packedPaletteRows 2 0xa8413402),
    share 0x79268483a41235485963a740962a35795764a697485651012027130 (packedPaletteRows 2 0x278007810),
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    branch [
    ],
    share 0x24633881a685243a796a59170375463979a156249a8471024051230 (packedPaletteRows 0 0x0),
    share 0x53841a69767451a89759503682245938a6373682497471024203150 (packedPaletteRows 0 0x0),
    reject 1]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify4164 : Classical.choose (branch_form_goal 1 4 [52, 2180, 4164]) :=
  from_hybrid_multiple_tree 1 4 [52, 2180, 4164] tree4164 (by decide +kernel)

private def tree4226 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x7a8435780691603734795643a285529134958a526a9860121142730, (packedPaletteRows 4 0xae004e102a8405408)) [(0x3914a8377684a510683255762983a2853951674962a290124047130, (packedPaletteRows 3 0x2e04268409208))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3075846a8665279a4a3897691340327885073419548921212401560, (packedPaletteRows 3 0x56042a840b220)) [(0x302697a5745a932643a95754139052a886047917648941212801650, (packedPaletteRows 3 0x36802b080d220))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0x712043814a9832653a9786783056327a80657497a156a4212504130 (packedPaletteRows 2 0x270803420),
    shareMany (0x4085327998671a533677920a683678a48a230551493951214402170, (packedPaletteRows 4 0x6c2055012a480b210)) [(0x3081a537a64215899459653a70749283870465681a4546212207130, (packedPaletteRows 2 0x2b4013810))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0x493592a45872033819606438798623957065841a765681212704130 (packedPaletteRows 4 0x5d00560426808b220),
    share 0x425731a53478034957698936827a692851465789765860121102430 (packedPaletteRows 2 0x270215500),
    share 0x36720a495a5628304a356783519482378946a51679a941212081630 (packedPaletteRows 3 0x5640170815420),
    share 0x738a5219a6934085654735937a47369280746565a74a61212201830 (packedPaletteRows 2 0x270801404),
    share 0x35740285966a481569a75a3602427a838327061a398961214047150 (packedPaletteRows 3 0x56102a820b408),
    share 0x52a349714816a593726365487981a3977065848562a680121904230 (packedPaletteRows 2 0x2b8009900),
    share 0x7494a3680823173869593504a667953a807654a5798562121104230 (packedPaletteRows 1 0xf810),
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    share 0x69387635a7850914946a85049647296a02a8758423a542131102360 (packedPaletteRows 0 0x0),
    share 0x6a423921970584873a5a8405195167820596a43a476941232806310 (packedPaletteRows 0 0x0),
    share 0x47053956321a74593617604a89681275867504a8465941232208310 (packedPaletteRows 0 0x0),
    share 0x06529854a84371435a8951a3603861728a0465796586a1232209410 (packedPaletteRows 0 0x0),
    reject 1]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify4226 : Classical.choose (branch_form_goal 1 4 [52, 2180, 4226]) :=
  from_hybrid_multiple_tree 1 4 [52, 2180, 4226] tree4226 (by decide +kernel)

private def tree4288 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x32559a8662871491873a79408273a2464a73984375684101505a120, (packedPaletteRows 4 0x2e001e040a840b208)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x1068329a7494217a94264507984358a7270928651a3953581103240, (packedPaletteRows 3 0x56042a8411220)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0x6758a92415761a9a25853976484365489037236879aa81021034250 (packedPaletteRows 3 0x1e041e8407402),
    share 0x807362a14a917398567a398056893a6507841948657754212204130 (packedPaletteRows 2 0xf4007220),
    share 0x3780a954635913a689648a705398a760578441729a5871212204130 (packedPaletteRows 2 0x2b4007810),
    share 0xa9135260249784637988609a327528614867a943765381051a15420 (packedPaletteRows 1 0x5900),
    share 0x615a3268341954549a174065984a396771a59817a63890282203140 (packedPaletteRows 3 0x1e401f0215408),
    share 0xa963578937812672a486978a5443653560a78a52473451021013290 (packedPaletteRows 1 0x5420),
    share 0x219354794a62519a86778360637859756084862a975a54312024130 (packedPaletteRows 2 0x68403402),
    share 0x5a9778194328455469436057625381368a9787269a1461012023a50 (packedPaletteRows 2 0x2b8005408),
    share 0x543489a39507368a70a7946378639a60758492a1568872121104230 (packedPaletteRows 2 0x170209402),
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    share 0x29836a411a53929a65874856a579317650844823679581023074210 (packedPaletteRows 0 0x0),
    share 0x2453a99a5617a1645765204837856448769a83421a9971023032150 (packedPaletteRows 0 0x0),
    share 0x43742aa36925275843567084a14958958673689371a571021013240 (packedPaletteRows 0 0x0),
    reject 1]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify4288 : Classical.choose (branch_form_goal 1 4 [52, 2180, 4288]) :=
  from_hybrid_multiple_tree 1 4 [52, 2180, 4288] tree4288 (by decide +kernel)

private def tree4416 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    share 0x2493574509a68261a9881a62399278a3a8034136457381075517420 (packedPaletteRows 2 0x138009420),
    share 0x436a2866073a8994135a793084279a3557647149a26590112247130 (packedPaletteRows 0 0x0),
    share 0x3984a69843720551a3949760a3387a6075847a14698062112524130 (packedPaletteRows 2 0x268095402),
    share 0x34a79548695732516834835993827660578429164a7760112204130 (packedPaletteRows 1 0x15c00),
    share 0x9a74238846613589a356a40779563260758445912a8581012274130 (packedPaletteRows 4 0xae001e042a8115404),
    share 0x13a95639370175286074598a98a1765067848274a96684221104230 (packedPaletteRows 4 0xae001d080e8207408),
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    share 0x3529318984a27169a27704658a17397056845439a68a71023654210 (packedPaletteRows 0 0x0),
    share 0x535a4793412627564864a9054873a936978592685a3671021013240 (packedPaletteRows 0 0x0),
    reject 1]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify4416 : Classical.choose (branch_form_goal 1 4 [52, 2180, 4416]) :=
  from_hybrid_multiple_tree 1 4 [52, 2180, 4416] tree4416 (by decide +kernel)

private def tree4672 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    share 0x154764817130a25970a635498a715657608448a26579832210a4230 (packedPaletteRows 1 0xd900),
    share 0xa874324693256981a35746908a5937560784419a768960112284130 (packedPaletteRows 1 0x7810),
    share 0x745a81942a962318259047856973588560743a84716972013364120 (packedPaletteRows 0 0x0),
    share 0x534a691754232784aa60584946395868951a89136a2371023206140 (packedPaletteRows 0 0x0),
    share 0x42359703571a986a556970824356983a1867a487193871024243150 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify4672 : Classical.choose (branch_form_goal 1 4 [52, 2180, 4672]) :=
  from_hybrid_multiple_tree 1 4 [52, 2180, 4672] tree4672 (by decide +kernel)

private def tree4736 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    share 0x85349429380778159479530637268a0678549247518561612024130 (packedPaletteRows 2 0xb0815810),
    share 0x26564933798a219a21746750318a95857064a7956385a1423084210 (packedPaletteRows 0 0x0),
    share 0x2467362984035a748450a869659a17a789538351a27371021156240 (packedPaletteRows 0 0x0),
    share 0x43563a94062728a41769483aa579483780168197652671025253140 (packedPaletteRows 0 0x0),
    share 0x693543a401268476a6573089265a7849a8735a87432371021215460 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify4736 : Classical.choose (branch_form_goal 1 4 [52, 2180, 4736]) :=
  from_hybrid_multiple_tree 1 4 [52, 2180, 4736] tree4736 (by decide +kernel)

private def tree6400 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    ]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify6400 : Classical.choose (branch_form_goal 1 4 [52, 2180, 6400]) :=
  from_hybrid_multiple_tree 1 4 [52, 2180, 6400] tree6400 (by decide +kernel)

private theorem checked : E19OutsideMaskedGroups0.H2 := by
  apply (Classical.choose_spec (cover_form_goal 1 4 [52, 2180] [2816, 4164, 4226, 4288, 4416, 4672, 4736, 6400])).mpr
  intro m hm ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (Classical.choose_spec (branch_form_goal 1 4 [52, 2180, 2816])).mp certify2816 ht
  · exact (Classical.choose_spec (branch_form_goal 1 4 [52, 2180, 4164])).mp certify4164 ht
  · exact (Classical.choose_spec (branch_form_goal 1 4 [52, 2180, 4226])).mp certify4226 ht
  · exact (Classical.choose_spec (branch_form_goal 1 4 [52, 2180, 4288])).mp certify4288 ht
  · exact (Classical.choose_spec (branch_form_goal 1 4 [52, 2180, 4416])).mp certify4416 ht
  · exact (Classical.choose_spec (branch_form_goal 1 4 [52, 2180, 4672])).mp certify4672 ht
  · exact (Classical.choose_spec (branch_form_goal 1 4 [52, 2180, 4736])).mp certify4736 ht
  · exact (Classical.choose_spec (branch_form_goal 1 4 [52, 2180, 6400])).mp certify6400 ht

end E19OutsideMaskedGroups2

namespace E19OutsideMaskedGroups3

/- Verify a bounded group of outside-star outside-star colorings. -/

open E19OutsideBoundedCoverage E19OutsideBoundedTree
open E19OutsideHybridTree (from_hybrid_multiple_tree)

private def packedPaletteRows : Nat → Nat → List (Nat × Nat)
  | 0, _ => []
  | n+1, bits => (bits &&& 8191, (bits >>> 13) &&& 15) :: packedPaletteRows n (bits >>> 17)

private def tree2368 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    branch [
    color 0x5347a53015624846a979876aa869576808914a731622131023450,
    color 0x4358926615049a58a496a057a2586a74083918431623121032450,
    color 0x69534302470565a298a670878a194026875786a98714231153240,
    color 0x524a673851876796a4430a991487aa59236859271602131023540,
    color 0x539648a912056a481705748a43586057972968432811232703610,
    color 0x48517255a46876329116997a482a4905339786a22603127034510,
    color 0x327046847932a58a93a9380813a65706584a92676a14121504230,
    color 0x3452637a37098896270659a85a3a7085492845675614121104230,
    color 0x96a52782005687916a409317a548043724895736a712165392810,
    color 0x524463859967073a810433817650a5982796482aa612136024910,
    color 0x38465749a0372593056781a9285430867a6831749722151104320,
    color 0x395835716607527a83a648348379a0a268129a475611245401230,
    color 0x4153675248a506489778a699325a69a41a7648132601232013450,
    color 0x305735912476886345589a02a696a08352986354a611242401370,
    color 0x49511526434a082679876a726586a8479739a8515603215031420,
    color 0x80a36a217a96545678940439781570486654397a9611232203510,
    color 0x32547a0858639a3861943606a953771602898a575612145024130,
    color 0x9a752039405864136a64307289a53049683a91427a15128682150,
    color 0x5374a36159280a679284076569409457a78a24352412131085360,
    color 0x435a857148260746049a75976849680a36a125381623121035240,
    color 0x47564759a86a2634961841a4837208536839a2153603217105240,
    color 0x3249678058947653803476a9874790263514a239a712151302580,
    color 0x405339692058a567a784678491364978516a48755623121104230,
    color 0x935a87052648326948420a979456a8a6901364573511275017820,
    color 0x453965a27634859a711489087624a8a91289367a7602136102340,
    color 0x4705a284726816348aa8760643530914772365a49611325507280,
    color 0x451237916849769a48a455846a27608a33789562a603121203740,
    color 0xa704632979a814567084534918665a9078367a495611232203a10,
    color 0x4553749a064a916884962289a75618073167839a7603125253140,
    color 0x45323048756a964194650168a946295a758a72317602138182340,
    color 0x4558120394587269267a094a368a8796161958a37601234341520,
    color 0x537142a7095a428909a689586742809618a651376514235301240],
    reject 1,
    shareMany (0x41583a920a676455798396250738759a317024a3198376124042150, (packedPaletteRows 8 0x8d004e04068411280892054482a220f042)) [(0x4732582316aa490987650618935a179656a8694572a573124043210, (packedPaletteRows 6 0x1e880f410291004442220430a0)), (0x324857969a10537a6954567208a87a54148913a2684476123032150, (packedPaletteRows 7 0x468022440f12078810430261213082))] [color 0x51483a720a196544873963498029468960a5a6376723125052140, exclude, color 0x52334a5871967a9a67464a3882439750449125871706121062530, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x40a8934121796346957a78a950a7486575068136587581232201340, (packedPaletteRows 7 0x44880e241510898601422260913044)) [(0x5746389238103549a84765409a42a756a67589193a7172121062340, (packedPaletteRows 6 0x1a4411108a88204300e1401044))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x43996a157845065618a650a437278394043786a7628871212203150, (packedPaletteRows 8 0x3e004cc0264413210990254422a208b0a0)) [(0x9265403748a507a48597893a06376914602485a98258a1231163270, (packedPaletteRows 5 0xba007c081508165009090)), (0x938a45182465076a1797a0593682965406348792a84461212703150, (packedPaletteRows 8 0x3e003e040ea007408a94054822a408b120))] [color 0x803374289569a6a273954a380765375068484a675912121104230, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x495832345a1470786a306258796725486a09a197864173121062350, (packedPaletteRows 7 0x4f002340135009a404d080a204b0a0)) [(0x31445527a69387276a4965a08479285a81968a36127670123039150, (packedPaletteRows 6 0x2702034204980248212404b120)), (0x3251458794a9377a2488615a04a36918796546825a9670123035210, (packedPaletteRows 3 0x46040644130a0))] [color 0x564238269175891746163407a7a83498a96597284730125053210, color 0x583643a25347a21a8796715089846697a725983aa710123065210, color 0x524634927a648758396895a915847a70683175921703121062340, exclude, exclude, color 0x50a71652591a4a9346893471042a8708942638753416232805610, color 0x56394978528a0271a462371316895a83774513981704215063420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x36756a389145077491a89014368a620a79842937845481252203710, (packedPaletteRows 8 0x6a4035081a808d40259802c882a2215102)) [(0x739589036245072a78505824966a58a4678987961434612311a3720, (packedPaletteRows 5 0xb20459014c481a1401090)), (0x5382971345105667a82062849797689605848a69743a11231403520, (packedPaletteRows 2 0x1e20890a0))] [color 0x40957721421673684a625a93084a68706a3a95849112351305720, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x439a84282092536a07a49637831506784169a4789876121104230, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x514a33547356989862a6279189174a4a80766728934270125064310, (packedPaletteRows 7 0x5680068415300a9011c480e208f0a0)) [(0x593243457836a587619618a2a219484a90366578a14170215064320, (packedPaletteRows 6 0x27801340229101c480e204f088)), (0x574234358596a79261468192a978313a80466147a83170215063420, (packedPaletteRows 5 0xf4207a0214822a21110a0))] [color 0x513842a68142792a746793a76589a693084574984730125053210, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x328879425403a6a75834a903755637a9706584a9628651121104230, (packedPaletteRows 5 0x98102a104482262413104)) [(0x49583a7267534071a53062589724965a381097a6923671124048150, (packedPaletteRows 6 0x278011a009a1044822a2207104)), (0x465533493487a07218506a7285a8657291806492734271123064150, (packedPaletteRows 2 0x1a8407108))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x41365052678a4579a319623a804986a819752786a95573124042130, (packedPaletteRows 6 0x270203402691034811e2401104)) [(0x413952a891654087a3506237a967587860a9a426875573124042130, (packedPaletteRows 7 0x4e800684034041a014cc0264413202)), (0x3452482a659067a786406379a4894a7a03866937825571121103240, (packedPaletteRows 2 0xa4411110))] [color 0x35607763478a94a83564239709286805a4349a589821121102570, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x4a3655728a8935947836584a219a743640787213469170121062350, (packedPaletteRows 8 0xae0055082a80954026910348216240b108)) [(0x315748233a56896a951641724829739750a6a964578270123064510, (packedPaletteRows 5 0x340879104448222095102))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x59324726470658a9386130a7a814694789a365a8324371125054210, (packedPaletteRows 6 0x2780118109a084d009e210f102)) [(0x4158302765946079a763a5922948a3a819565a26178673124048130, (packedPaletteRows 3 0x4680022201104))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x5133424a69527965886710a9a876534a876992587a4670123034210, (packedPaletteRows 6 0x1702034201a041c808a2413102)) [(0x49821a49342775a683a760956a31790657845182a64891321054230, (packedPaletteRows 5 0x134209a024d008a4415104)), (0x4136587948a49823a765109252a419a63587397a568270124065310, (packedPaletteRows 4 0x1a1034881a4111108))] [exclude, exclude, exclude, color 0x9245792a33a369a83086787631565078418467257640121154230, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0x304256a7a3a59492876867095153649769730a84263471214103250 (packedPaletteRows 2 0x230205204),
    shareMany (0x523144341668977a869865a7309628a497a5a759832370124052160, (packedPaletteRows 3 0x4604064403202)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x34594a6570a37879246860594168a462a097283596a071213135240, (packedPaletteRows 2 0x274011810)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0x31564785294370a63486417889a1457a5396982a365270212061340 (packedPaletteRows 1 0x3402),
    share 0x79a856723150975463640a5867a5840869134138967a91242203150 (packedPaletteRows 4 0x8d001e04268213408),
    share 0x37a785302a6849296489612a3054976aa6803136475491257015820 (packedPaletteRows 1 0xf480),
    share 0x4835248157a2697635a360478559a637a384672a439970121104250 (packedPaletteRows 4 0x8e004508228111402),
    share 0x79894a6062317567419864597035462580475237891a41213038260 (packedPaletteRows 1 0x13404),
    share 0x4935576a177035861a9652482a43891894a664a9327370123204150 (packedPaletteRows 1 0x13c00),
    share 0x41356939a10287485a65708976453a586a4987a2634372123046210 (packedPaletteRows 3 0x5604068203408),
    share 0x32a4649178369672347853a9a5389750678489254a6750121104230 (packedPaletteRows 0 0x0),
    share 0x3646957a23a5a25838503497174386798a055892146470121169230 (packedPaletteRows 3 0x46041a840d404),
    share 0x3246860745938325a15a379896438779a605a789516570214146230 (packedPaletteRows 3 0x15200a8085402),
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    share 0x149546369a75608a19438019387a52024786a725846562135023410 (packedPaletteRows 0 0x0),
    share 0x74a6968241602a854053489739a4589250a68573a96561231013240 (packedPaletteRows 0 0x0),
    reject 1]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2368 : Classical.choose (branch_form_goal 1 4 [52, 2180, 2368]) :=
  from_hybrid_multiple_tree 1 4 [52, 2180, 2368] tree2368 (by decide +kernel)

private def tree4108 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x342a55698031897435789a67520861679a6710a3472981243021450, (packedPaletteRows 6 0x2b400d9004a1054a016240d0a0)) [(0x65834051a4a09a3248a297524786071936056798375871213621540, (packedPaletteRows 5 0x7a009c203c482618090a0)), (0x653098142a2347a596974582687509a318076186a737a1243102450, (packedPaletteRows 4 0x3e0046400e50130a0))] [exclude, exclude, exclude, color 0x68a028414939248a79354389a017a2605675a7639351312601540, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x48532a3217a986043517860a389257654905679a756691214402130, (packedPaletteRows 6 0x2290132803910544826220f090)) [(0x58238a9714323608a61a3506a7295956840657594689a1214402130, (packedPaletteRows 4 0x7a8045080e420f0a0))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x80519a428746395185846a6a2757a936605791732a8674213302140, (packedPaletteRows 5 0x1590019101c409e1413082)) [(0x8051a69283463951a587496a27874a586057a193265974213302140, (packedPaletteRows 3 0xc881a240f082))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x526837a9237a450169748a084a659a5498065789327691321103240, (packedPaletteRows 5 0xf9004c201508128209220)) [(0x58738493224a45016697a8026a879456980657a97359a1231102340, (packedPaletteRows 4 0x7e001c88122409110)), (0x5832846297a940516a5784074638aa4798605793a256a1321103240, (packedPaletteRows 3 0x4e101f0205220))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x904716312592a948358a465a670759a66057328a751a74123301240, (packedPaletteRows 6 0x1b201142079104480a2280d102)) [(0x506a93a2142149685987462a4907853a50678157a36687213302140, (packedPaletteRows 4 0x3c8026102a4409120))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa235974134685029a9820751683748966057687a149963124a01230, (packedPaletteRows 5 0x99008c2056040a804b202)) [(0x485a398321927486076a0965173a4789970572156a86a3124041230, (packedPaletteRows 3 0x2f0016420b102)), (0xa188294235475018976109356724978a9056567a348472314a03120, (packedPaletteRows 4 0xac080d009a2213102))] [exclude, exclude, color 0x56a1294897410559706842a97a586056792613858734213302140, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x4a273951a7484161568969384a589752650789236a7570312023140, (packedPaletteRows 5 0x5c006c0855081e4405202)) [(0xa295871428360a99a45704763a869a5150676378129874321103240, (packedPaletteRows 5 0xba001c80150816420b202))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0x50276472493831a606813a3a650873896550a9a9742a71214452130 (packedPaletteRows 4 0x8c204e0426900f220),
    share 0x89619a28742340a196859a2a6877463550765173689a74213302140 (packedPaletteRows 3 0x1e10028803220),
    shareMany (0x8579498232a03614798646a07854569a06596173582751213302140, (packedPaletteRows 4 0xaa0854a0264213202)) [(0x3740292885a4a173664998a5470967450958a816392651213302140, (packedPaletteRows 4 0x7e002d201e804b210))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0x94aa3832674290871965056749a289a506575817263261312503140 (packedPaletteRows 5 0x9c004a104500aa4415202),
    share 0x94a28623578a384107195308357a99a46757066a452641214092130 (packedPaletteRows 2 0xf0807410),
    share 0x39291732a63854190785698a5277645a5706518a7396a4213082140 (packedPaletteRows 0 0x0),
    share 0x73264a8904aa413596789875260a46585706598127a651213032140 (packedPaletteRows 4 0x3e00460422a007402),
    share 0x47628915a435340698a50784269a7698560792a3865531213072140 (packedPaletteRows 3 0x46401e840f402),
    share 0x781536a170a4329a698554907a65742806572389651684132201340 (packedPaletteRows 1 0x11410),
    share 0x358567429941a37846a5a7642809846507566a293857a1213302140 (packedPaletteRows 1 0x13840),
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    share 0x9607592143a6812497a581583707965a0675283a679851324403210 (packedPaletteRows 0 0x0),
    share 0x789a293045342806945757064896719aa876825a173051321163240 (packedPaletteRows 0 0x0),
    share 0x74282a4535a09619864706943a765894a0788379625651321103240 (packedPaletteRows 0 0x0),
    share 0x43042387a5862a079584965873484561a697217659a651321013240 (packedPaletteRows 0 0x0),
    reject 1]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify4108 : Classical.choose (branch_form_goal 1 4 [52, 2180, 4108]) :=
  from_hybrid_multiple_tree 1 4 [52, 2180, 4108] tree4108 (by decide +kernel)

private def tree4162 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x35a046125488079546a89759340a397487203a86a72972161132650, (packedPaletteRows 3 0x5700168415220)) [(0x307685921876a274419a67a50639648384530a9a458922112305160, (packedPaletteRows 3 0x2e402b0215120)), (0x30a6758127a528a9481957965380594784063a9473a922112306150, (packedPaletteRows 2 0x2b800da00))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa513974253a54687687a56923a271683864095a8965970121012430, (packedPaletteRows 5 0x7a004c801c8812408f104)) [(0x907586a3254490564a3796298a267183a469858a475753121102430, (packedPaletteRows 4 0x8d00050116440d120))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x6927a8132765604945643095a8358a170a372484936a72181103250, (packedPaletteRows 6 0x2780098105a044d011e420b110)) [(0x402357132877a849546a896540849a656708236a9575621a1103240, (packedPaletteRows 5 0x7a009a081c8426410f108))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x8a5316290944750a768355732a6821678387654a5796a4121012430, (packedPaletteRows 5 0x7a009a4055082a8107280)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3065954671a78194473266a508933486897a05a8754911221205760, (packedPaletteRows 2 0x2b0215280)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0x3041a2398a4517a997653983607958236507846815a584212204130 (packedPaletteRows 3 0x56802a9003220),
    share 0x7380a175823509475469368a52642918a97865a6394462141103720 (packedPaletteRows 5 0x138103a041d01024201204),
    share 0x421982630a16345935617a39508764273a8a0978926577154042130 (packedPaletteRows 3 0x46402b0205410),
    share 0x3578021a794a87504a96565308a9642380376a46981961212231750 (packedPaletteRows 1 0x15420),
    share 0x5871a392934465804587a8a5792176837460a529456693121012430 (packedPaletteRows 2 0x2b2011404),
    share 0x4a7682312843609a1630843795398a526075845947a795112204130 (packedPaletteRows 3 0x5700268115404),
    share 0xa536452a4480796789507923a52671838046a5a9876983121102430 (packedPaletteRows 2 0x1f020f420),
    share 0x9a43a12542763058163376849583927a6057849756a760112284130 (packedPaletteRows 4 0x4e0055202a8415404),
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    share 0x57096a1378569a034315a46705368924804275a7893952119248160 (packedPaletteRows 0 0x0),
    share 0x055a326a98476142387748695036478987043598a43971221105260 (packedPaletteRows 0 0x0),
    share 0x57026371560a984378a64a850739672484013584a639a1292245170 (packedPaletteRows 0 0x0),
    reject 1]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify4162 : Classical.choose (branch_form_goal 1 4 [52, 2180, 4162]) :=
  from_hybrid_multiple_tree 1 4 [52, 2180, 4162] tree4162 (by decide +kernel)

private def tree4232 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x3540926a766a24354a7537601948187989540382973981212301560, (packedPaletteRows 4 0x5e0056101f0215420)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x35168562077930868a195462a185954a7948283a4199a0123432750, (packedPaletteRows 6 0x1f0809810aa1034882a420d202)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x365716258a947280894a77a395467a4189352391564580126041270, (packedPaletteRows 1 0x13840)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x36859692560a7184278750439248a98a043541a5368941216305120, (packedPaletteRows 4 0xac203e042a8095202)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0x903478a243529676a983478590863a6507842954176861521104230 (packedPaletteRows 2 0x2b0215220),
    share 0x3098645a70524689465787519043841a8a790332a789a1212231650 (packedPaletteRows 3 0x36401f0215404),
    share 0x359a2649844173059a68764073982876359a76513a28701211a2540 (packedPaletteRows 2 0x17800b420),
    share 0x371625916a6408759578473a89a4325834a98456932480126201570 (packedPaletteRows 0 0x0),
    share 0x365a5429a508721398772380498436843a5741678a5971216064120 (packedPaletteRows 1 0xdc00),
    share 0x31479234a65768459a386951438359508746761892a680212201730 (packedPaletteRows 1 0x13900),
    share 0x3516540924378a8a39597813606a29795168674a852480124271530 (packedPaletteRows 2 0x270215420),
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    share 0x063975982641a267a5748843507a25540a898351497972131103620 (packedPaletteRows 0 0x0),
    share 0xa40562341673987691546815709a76908a543578429571232204310 (packedPaletteRows 0 0x0),
    share 0x76374214680935495a88950764a69102a67853187a29a1231802340 (packedPaletteRows 0 0x0),
    share 0x355263874a08199758168a045796a504a7687149623871232203150 (packedPaletteRows 0 0x0),
    reject 1]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify4232 : Classical.choose (branch_form_goal 1 4 [52, 2180, 4232]) :=
  from_hybrid_multiple_tree 1 4 [52, 2180, 4232] tree4232 (by decide +kernel)

private def tree4354 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    share 0x64a25675933806219543283290452784a989a335647a40171187620 (packedPaletteRows 1 0xf408),
    share 0xa3753498641950827a31594870a3953a5086741a965066212274130 (packedPaletteRows 1 0x9810),
    share 0x41358497940a51369a71367a585867a26085746a894873212204130 (packedPaletteRows 2 0x2b0815420),
    share 0x30865646735921781a972a084343892a8473069a546942115506120 (packedPaletteRows 2 0x1f0215410),
    share 0xa59857632546382a98497820a1843a7260749534675730113195620 (packedPaletteRows 1 0x9408),
    share 0x897253852a65013a492740926862a784487a9546735560131147320 (packedPaletteRows 4 0x9e0056102a8413408),
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    share 0x6a069547035829a443265713603178968450729a835972119821460 (packedPaletteRows 0 0x0),
    share 0x0957a86673415a41a9575603893584278a47363948a982112206150 (packedPaletteRows 0 0x0),
    share 0x5654a6780a21394157374836053a78548340769648a982112026150 (packedPaletteRows 0 0x0),
    reject 1]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify4354 : Classical.choose (branch_form_goal 1 4 [52, 2180, 4354]) :=
  from_hybrid_multiple_tree 1 4 [52, 2180, 4354] tree4354 (by decide +kernel)

private def tree4360 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    share 0x847a394357023918713a694608a5a697508764864a7691212204130 (packedPaletteRows 0 0x0),
    share 0x3674257083852196539a276a5890465390a79186743a82114047250 (packedPaletteRows 1 0xd420),
    share 0x927438aa97380621453985673a35646a805774265985a0121147230 (packedPaletteRows 2 0x230805420),
    share 0x406959771353218634a6148390a649870a4338425a79a2125507210 (packedPaletteRows 0 0x0),
    share 0x4137a548a396129763536897459873705684541867a680212204130 (packedPaletteRows 2 0x2a9003420),
    share 0x7968352341268aa836434a97804573807456274a1966a0121197230 (packedPaletteRows 4 0x9e002e04268413404),
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    share 0x4354a78a9239602168937076582a450a357975693a4952161104320 (packedPaletteRows 0 0x0),
    share 0x03546586a342a749a727a20348761386940a3871956971251106520 (packedPaletteRows 0 0x0),
    share 0x0a4867505917a34653a6328540498687a043392768a961221312750 (packedPaletteRows 0 0x0),
    reject 1]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify4360 : Classical.choose (branch_form_goal 1 4 [52, 2180, 4360]) :=
  from_hybrid_multiple_tree 1 4 [52, 2180, 4360] tree4360 (by decide +kernel)

private def tree4610 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    share 0x64538522a79716a5728198269740584932a68774635a90113304120 (packedPaletteRows 1 0x7900),
    share 0x361048365a573690475a9750924885748976a3a7813981221412650 (packedPaletteRows 1 0x15810),
    share 0x739528a2749548703276983162a129864960a364537860115531420 (packedPaletteRows 0 0x0),
    share 0x48a527876205a6199486930a4234765880493a93a48962115507120 (packedPaletteRows 0 0x0),
    share 0xa26294178339606358905a8347872a6556708457a26981412054130 (packedPaletteRows 0 0x0),
    share 0x4899746a5a1286693a473a829023758987403663745360151517420 (packedPaletteRows 1 0x15840),
    share 0x872a852a6510499652829a67084879327935a656734360141417520 (packedPaletteRows 0 0x0),
    share 0x65856a97840a7516417350a79439642884023728a93942116302150 (packedPaletteRows 0 0x0),
    share 0x56a09186a50937487a374306853725948934a627489982112426150 (packedPaletteRows 0 0x0),
    share 0x0572974158967246583638a4503a8564870631138a9961292301750 (packedPaletteRows 0 0x0),
    share 0x3594776a05a928426a36a8530435869183406798437961221017250 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify4610 : Classical.choose (branch_form_goal 1 4 [52, 2180, 4610]) :=
  from_hybrid_multiple_tree 1 4 [52, 2180, 4610] tree4610 (by decide +kernel)

private def tree4640 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    share 0x2498a21574723097a08a643993758676508448a6257a51312094130 (packedPaletteRows 0 0x0),
    share 0xa4675385498702546379064a9a4276569a182739851680132213540 (packedPaletteRows 0 0x0),
    share 0x739830a43a5217859a598036526789875604217a584964112024130 (packedPaletteRows 1 0xf810),
    share 0x05aa328469361297865947a07365286a045994513a6592113704120 (packedPaletteRows 0 0x0),
    share 0xa350426953849717a5698a407693856715a43478621871223016290 (packedPaletteRows 0 0x0),
    share 0x04a8669157392473a7918430463a518a096732458a6961225508210 (packedPaletteRows 0 0x0),
    share 0xa5376681086925a89790843145317a830946325a476951225403210 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify4640 : Classical.choose (branch_form_goal 1 4 [52, 2180, 4640]) :=
  from_hybrid_multiple_tree 1 4 [52, 2180, 4640] tree4640 (by decide +kernel)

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
    share 0x97684a243910256a8570568746239805976a58793a4752113304120 (packedPaletteRows 0 0x0),
    share 0x6346437958a029a3595068477a1562a859344137a92571021214360 (packedPaletteRows 0 0x0),
    share 0x4659464301a86983aa52980676a2353a59788724593571021312460 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify4864 : Classical.choose (branch_form_goal 1 4 [52, 2180, 4864]) :=
  from_hybrid_multiple_tree 1 4 [52, 2180, 4864] tree4864 (by decide +kernel)

private def tree6656 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    ]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify6656 : Classical.choose (branch_form_goal 1 4 [52, 2180, 6656]) :=
  from_hybrid_multiple_tree 1 4 [52, 2180, 6656] tree6656 (by decide +kernel)

private theorem checked : E19OutsideMaskedGroups0.H3 := by
  apply (Classical.choose_spec (cover_form_goal 1 4 [52, 2180] [2368, 4108, 4162, 4232, 4354, 4360, 4610, 4640, 4864, 6656])).mpr
  intro m hm ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (Classical.choose_spec (branch_form_goal 1 4 [52, 2180, 2368])).mp certify2368 ht
  · exact (Classical.choose_spec (branch_form_goal 1 4 [52, 2180, 4108])).mp certify4108 ht
  · exact (Classical.choose_spec (branch_form_goal 1 4 [52, 2180, 4162])).mp certify4162 ht
  · exact (Classical.choose_spec (branch_form_goal 1 4 [52, 2180, 4232])).mp certify4232 ht
  · exact (Classical.choose_spec (branch_form_goal 1 4 [52, 2180, 4354])).mp certify4354 ht
  · exact (Classical.choose_spec (branch_form_goal 1 4 [52, 2180, 4360])).mp certify4360 ht
  · exact (Classical.choose_spec (branch_form_goal 1 4 [52, 2180, 4610])).mp certify4610 ht
  · exact (Classical.choose_spec (branch_form_goal 1 4 [52, 2180, 4640])).mp certify4640 ht
  · exact (Classical.choose_spec (branch_form_goal 1 4 [52, 2180, 4864])).mp certify4864 ht
  · exact (Classical.choose_spec (branch_form_goal 1 4 [52, 2180, 6656])).mp certify6656 ht

end E19OutsideMaskedGroups3

namespace E19OutsideMaskedGroups4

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
    color 0x74a0271a983264684a5819606783a0657952318a5615423301240,
    reject 16,
    color 0x5639a948210564a6193405827a834018375832a97912642503160,
    color 0x425386551837a98a47749066a794196a5a7139851602132025340,
    reject 16,
    reject 16,
    color 0x32689145a0a37a832643095591736706584456276119821704230,
    color 0x345a98664093a73819210787925803a746a758295611425204310,
    color 0x5142358847296a7645a98963724695a0883a67544601231013520,
    color 0x4156a38497250a390847a86275957a08439748659621231014320,
    color 0x4153a3972649875664a585a68478250a92986a377601231012340,
    reject 16,
    reject 16,
    reject 16,
    reject 16,
    reject 16,
    color 0x6344932877065a6984016385781948a029625a399812715501270,
    color 0x48596817520746a749346897395681a62a9312575601235203140,
    reject 16,
    reject 16,
    color 0x72831507a46a9546a49805a4938938056693841585126120231a0,
    color 0x69a16452306729a3506874829a13478a6a7531948508291174320,
    reject 16,
    color 0x9570683a2823929a584860aa49765635908345675611271017320,
    color 0x459634816748527a593807656812a5a971937425a601231203480,
    reject 16,
    reject 16,
    color 0x5402539786a74546a09583968a278a90583712944911632203160,
    color 0x45707961a85562388450aa98172924a0518362492631231049370,
    color 0x4535389847517a6269580a8796271609526417a39601234243180,
    reject 16,
    color 0x08256973795249a3a84209a678450a6837684a194512347306120],
    reject 1,
    shareMany (0x62a58042a19793485497a69860a539466a503716825851123031240, (packedPaletteRows 8 0x7c20150816440f140786054209e0a13012)) [(0x4250697a3a1574389a6247704863854a85608173625681123901240, (packedPaletteRows 4 0x2a804c4826204b0c0)), (0x326a59126480486a37a48940159794a5506789731265a1723301240, (packedPaletteRows 5 0x5420a90854809a1411012))] [exclude, color 0x76835419a72608a35a139037699a84550672675a8a12214402130, exclude, exclude, color 0x73a1324685a5170957a8494862713589682956476404123032510, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 16,
    shareMany (0xa51366254395478098a47098a62617838740a5a2967791321012430, (packedPaletteRows 6 0x16900b4205a081c881a240d104)) [(0x6413952493a5870679564a5209261783078945a6857871321012430, (packedPaletteRows 4 0x4e001c881e1413088)), (0x8713652493a74506a59680925a261873487a95a8746651321012430, (packedPaletteRows 5 0xf4207a081c88021213088))] [exclude, exclude, exclude, exclude, color 0x4560341678937623148a80634a598789a039a3579821512205160, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    branch [
    shareMany (0x465a787234a2917398a55068b2834954567ab5849810321104a30, (packedPaletteRows 7 0x37001f400f5006a1035022e2417108)) [(0xb18a64b2543289127b5a6078584137a95aba98b47a30123304210, (packedPaletteRows 4 0x1a1035042a420b120))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 1, reject 1, reject 1, reject 1, exclude, reject 1],
    shareSome 0xb9aa75428b91834479867069551676574824976b643012330b210 (packedPaletteRows 8 0xbe0015008a6015220a908548096240b102) [exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 1, reject 1, reject 1, exclude, exclude],
    color 0x459239a815a842782976476a31689760576a59386701123035240,
    color 0xa2438762a53198774a8970a431586564758a96249710123035210,
    color 0x36524759a363098a89678075174832526a99a6740714213142650,
    shareMany (0x6289ba5752134984738980647b8a54ab939741a55910231102380, (packedPaletteRows 4 0x6e005e800a8053210)) [(0x79524b967563a51483628604747a2ab46326ab455a1023110b370, (packedPaletteRows 6 0x2780134809a104d04268051210))] [exclude, exclude, exclude, exclude, reject 1, reject 1, reject 1, reject 1, exclude, reject 1],
    color 0x745269a320a8167759607859648a2a94551836948910213354120,
    color 0x671985692a482373a578a680924795a94a6346575a10231016320,
    color 0x57a8a278546138028653069a734659a079456728641432101a230,
    color 0x479a5496853a421a186409832187656748673a549820123307510,
    color 0x62949a04155823772a50786346891594aa6873948a10123364210,
    color 0x6a95240671293759815078638169a76a49283a548a40123354210,
    color 0x965494a078253a25875078624639a7945318a5948a10213364120,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    color 0x243694a657248954827950681375a87a663a57185610231013420,
    reject 1],
    reject 16,
    reject 16,
    shareMany (0x32578934a5068219a63284903a57a863806574496586a1721104230, (packedPaletteRows 4 0x79104c48262113104)) [(0x6012775663953a18489a7a2890391247870465a5847581321402630, (packedPaletteRows 2 0x270813140))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x305a42609756a843643788390772397869049258614471125152630, (packedPaletteRows 6 0x2b4015300a91054842a4095202)) [(0x346246395a9586077a35982063978a508716a752849071124142530, (packedPaletteRows 3 0x4e101a240d102)), (0x325549023a064938796a46a807735a480716a678952871125162430, (packedPaletteRows 1 0x9104))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x7014a941a9a9352637658930658a27560781287654a851842201430, (packedPaletteRows 5 0x922038904c42262093102)) [(0x387a64215709643a942689022a89656058715197386781543301420, (packedPaletteRows 6 0x2b4015300a91054812a4049102)), (0x3167a841252753984796aa86a32794594a0898654a7640213031520, (packedPaletteRows 4 0x1a040d009e4091120))] [exclude, exclude, exclude, exclude, color 0x91a254126683776a9598483974245780637468916450213031520, exclude, exclude, color 0x479562347261a09a8945a48356436895795283765810721013240, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x84629680547a3120967a0596317568078954523a794951123a34210, (packedPaletteRows 5 0x9c007c2025401a208d102)) [(0xa45296249603a1787a9960753185a9705864587342a861123304210, (packedPaletteRows 4 0x4e0025041a210d102)), (0x735430254026917386a96a5081937aa089545a24987691123784210, (packedPaletteRows 3 0x26800e8049210))] [exclude, exclude, exclude, color 0x84a272460591389757a8671639860587435867299601123354210, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x53a2394a7996121257a65087814563406857a976584760123834210, (packedPaletteRows 5 0x740229014c48262113104)) [(0x78412239a452a8a137950687697451470568368a794980132564310, (packedPaletteRows 3 0x45080a2105102))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 16,
    reject 16,
    reject 16,
    reject 16,
    reject 16,
    share 0x57a8043a29361a80294568564996578268795a36547491231017320 (packedPaletteRows 2 0x1f800f480),
    share 0xa89734213928156a6a18505687563a4975087289634954123074210 (packedPaletteRows 0 0x0),
    reject 16,
    reject 16,
    share 0x67a401883aa8269745696754293645359a08582791a491312023160 (packedPaletteRows 3 0x3f001e810f404),
    share 0x3967248a149206672957850a83a6970567844a958365a1123034210 (packedPaletteRows 2 0x268213404),
    share 0x41763a49783502a89715078686a2516489a72538794950132264310 (packedPaletteRows 0 0x0),
    reject 16,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    share 0x352407372886a96975a849059a145746a908a158436561231014320 (packedPaletteRows 0 0x0),
    share 0x9405a267351874435698a40672648aa798056823a95561231012340 (packedPaletteRows 0 0x0),
    reject 1]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2320 : Classical.choose (branch_form_goal 1 4 [52, 2180, 2320]) :=
  from_hybrid_multiple_tree 1 4 [52, 2180, 2320] tree2320 (by decide +kernel)

private def tree2576 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    reject 19,
    branch [
    color 0x2384674a057492a953850a186789a507698125376711932201340,
    reject 19,
    color 0x894a23579a0646358a7059827618308a9752976a5a14321102430,
    color 0x4236478959836a35945401716785471528567a299601236021340,
    reject 19,
    reject 19,
    color 0x39423a908251753a68a074365793a78056462a958a14621104230,
    color 0x94358767480658952460a8254790a913821743a9a713127201350,
    color 0x4612a853527497469aa6895486aa3970189251675601325031240,
    color 0x932439504719664575a0852867aa870546a978238511632023910,
    color 0x42135575a846497aa908793a861874a9278694235601235023410,
    color 0x847a6923718909648a250865a37120756a936547a912143035420,
    color 0x495768a751240a48673659a173a59a98683492672602132013450,
    color 0x3879235056a37a784969a8453a99107284a251875612145401230,
    color 0x51a425664305736298a4284719a905a834817a967602317931520,
    color 0x75069183a4256692498a0687431204789a7534968912153307210,
    color 0x4507a38574968a4570a4834982a9a630789567212612312103540,
    reject 19,
    reject 19,
    reject 19,
    reject 19,
    reject 19,
    color 0x54659340687839a52706a984312158796a6728517601324241530,
    color 0x4850825a497a672417a963416a863a80792651387601325531240,
    reject 19,
    reject 19,
    reject 19,
    reject 19,
    reject 19,
    reject 19,
    reject 19,
    color 0x50782370635379a88a469a9451898562746219756512341104230],
    shareMany (0x4280a7123648a49355986797480579a606577a58126691123301240, (packedPaletteRows 7 0x15082a6015120a8884c240e1053012)) [(0x439828a7514062549a7256746a88a973560796318a5651123031240, (packedPaletteRows 7 0x1f0022441320228810430020a0f012)), (0x638245175060a9824924a774086a36956097a798135891123531240, (packedPaletteRows 6 0xf800990029012c282a1055012))] [exclude, color 0x9634781932a64350571680835995a685607a72968512214042130, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x54809a59146925a26788046769874586027a13856a31123301240, exclude, exclude, exclude, color 0x35874921872035948a70a694658a9075627613a5a941123301240, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 19,
    shareMany (0x76983852934645a05a947027a82176834760958a965a51321012430, (packedPaletteRows 8 0x6a10350422441120438902c28261213088)) [(0x54796832356690a47854a0a597268173a0478527986891321102430, (packedPaletteRows 7 0x2700264413208990234481a20870a0)), (0xa45038a293667a546854a596802681738047952795a791321102430, (packedPaletteRows 5 0x9c0099401c48261413088))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa2394512643957a18a69550786174398956a36a8724760123804210, (packedPaletteRows 4 0x4c80150826404d088)) [(0x81423a544093a72198615570867689359a64a258694650123374210, (packedPaletteRows 4 0x1a0414880e2055082)), (0x978414a234675831a27855078661359a6a942356794830123904210, (packedPaletteRows 3 0x3d020624150a0))] [exclude, exclude, color 0x7543869578326a448216a49a3479867056192a759a01123035240, exclude, exclude, color 0x657359281482a3674869a8407365469a72a783969a10123071250, color 0x493587a689a415282645a0931827657647639a84a610213037520, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 19,
    reject 19,
    shareMany (0x627939854a05a41743678a6298897a63708465526975a1321102430, (packedPaletteRows 4 0x2a040490264413204)) [(0x95a068324686751a394a720759a279837684058954a451321102630, (packedPaletteRows 3 0x2d082a410d120)), (0xa96025a1464915383847a6285083297a7084655967a511321702430, (packedPaletteRows 4 0x4c204d08268213404))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x306624583745a396784a9a43879a728196049751a82571125201630, (packedPaletteRows 4 0xa0834881a4045120)) [(0x3748251794568097a35469065a53820a6349469a832671127201450, (packedPaletteRows 4 0x7a014488224085120)), (0x305826139654809aa69489a8473572674a3974a5362471125201680, (packedPaletteRows 4 0xa0805011e4045120))] [color 0x407665214592a7634987763908794890431a53849212152301560, color 0x5694648572810a6a851403285a3970945876539a9a31126203410, color 0x5684693579740567a684783384a309187a1573268321125201940, exclude, exclude, exclude, exclude, exclude, color 0xa4653195798a66238430784954373860a87423569421125a07210, color 0x95483680a164587314402732569a809732a453863571125902810, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x6952a715498a073518467a943264a147806576a2398540123382710, (packedPaletteRows 7 0x4f002308134209a044d012a2415104)) [(0x93a62841678324097859a7a5a9372605867141958a6561243031420, (packedPaletteRows 4 0x3a0134882a4105120)), (0x59676a1429290a738562a4853a19684780651853749a80213351720, (packedPaletteRows 4 0x9a104d011e440d102))] [exclude, exclude, color 0xa672357898926a33948aa453574543906918257678101270612a0, exclude, exclude, reject 19, color 0x628893158340a627962aa75475a696571a1347869a01234401320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x80549465a85a10349a868207276138749065327a695a61123372410, (packedPaletteRows 5 0x1390029042480a62213108)) [(0x863034a2942617937689865054318aa08759429568a791123504210, (packedPaletteRows 4 0x6a0435012a4087102)), (0x908863a250269713768460a571954aa4570832a4789571123394210, (packedPaletteRows 3 0x34421a208d102))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x5248a93396210869457a861537a708654a3426799301123754210, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x74a6348a7493205971a95608215986068574823765aa61132024310, (packedPaletteRows 4 0x4a0825009a4407120)) [(0x614232842aa931938a6560877596424057688a69754a80132754310, (packedPaletteRows 4 0x1a100d020a4047102)), (0xa4732614589a206259778a0683679506758459a8634981123034210, (packedPaletteRows 2 0x138005102))] [exclude, exclude, exclude, color 0x5384426456103971a8965a698376075847531a988902213a74120, exclude, exclude, exclude, reject 19, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x6a83a2904259673889a65215909714327580a635647431413071820, (packedPaletteRows 4 0x5c2055202a8215408)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa16235434987251079a815078648697aa7956782534950123364210, (packedPaletteRows 3 0x4610068105220)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0x4589645863759a2062894370a636540148372a73184a91125071260 (packedPaletteRows 5 0xf8405a014ca0264085202),
    shareMany (0x9261453479371092a87164a569523850876483465a7750213a84120, (packedPaletteRows 4 0x3c2015081a4103202)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0x357796a8132594804650a59698237163807a42976a8a81142023410 (packedPaletteRows 4 0x2c202d0216808b402),
    share 0x49a073518451308721a640783578695086747294365a82123694210 (packedPaletteRows 4 0x9e004d08268213404),
    reject 19,
    reject 19,
    reject 19,
    reject 19,
    reject 19,
    share 0x43127544a60932986a55608782596179a8541a36784650231714320 (packedPaletteRows 2 0x2b0807420),
    share 0xa1692246350a8989157057866783a29a0674789a314574213304120 (packedPaletteRows 1 0x7840),
    reject 19,
    reject 19,
    reject 19,
    reject 19,
    reject 19,
    reject 19,
    reject 19,
    share 0x895517a4261390a27866708a38a295058674136a584974213034120 (packedPaletteRows 0 0x0),
    share 0x0543426579625a6879479a609a5817a4078623a1894861321103250 (packedPaletteRows 0 0x0),
    share 0x3552664924780a8a795a1589964a750918637824136461324031250 (packedPaletteRows 0 0x0),
    reject 19]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2576 : Classical.choose (branch_form_goal 1 4 [52, 2180, 2576]) :=
  from_hybrid_multiple_tree 1 4 [52, 2180, 2576] tree2576 (by decide +kernel)

private def tree4114 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x218a3894165749238564a35380963297a57654a5641460712027130, (packedPaletteRows 7 0x56802720034209904444822210d088)) [(0x2475a39189a432148139a6493056a86735576462579680812027130, (packedPaletteRows 6 0x1f800ba004a102c881e2113088)), (0x67298891303474259487a64560782a14569a676578aa53112021340, (packedPaletteRows 4 0x99104c8222210b088))] [exclude, color 0x7a259941384652a94865970a446187376253a7686820113051240, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x6a39a7123394705465469a46057882a505783978619891221102340, (packedPaletteRows 5 0x9420aa0224a01e24070a0)) [(0x548768123934305463a968460578729505a79698a17691221102340, (packedPaletteRows 5 0xfa004a103c882a4091104))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x4857338197602947393a647054a641a56a05896829a562112201340, (packedPaletteRows 5 0x11420aa023c881e4087104)) [(0x35a61082375741958498a696410a329684760a8a793951225042810, (packedPaletteRows 4 0xae0036801f0815120))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa897294217648350a64564970231a659058a64a3847672113031820, (packedPaletteRows 5 0xb40459203c821e4093104)) [(0x6a2380a815474329046597548691a7688976a569275572113031240, (packedPaletteRows 4 0x3d0026100e4101104))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x96a3612944a5103a5783378569539a7880567481756782412204130, (packedPaletteRows 4 0x6a103502028083120)) [(0x2540713a4989132381958697309356788065747a825766412204130, (packedPaletteRows 2 0x178015500))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa978961463a084329586a74507862a154705a667825753112201340, (packedPaletteRows 4 0x4a204d08268111208)) [(0x786028413946a29374a758405768a186545a09769a5592113301240, (packedPaletteRows 2 0x269013240))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x4057382463a914578376a5798540a296a609378931a561221102340, (packedPaletteRows 2 0x27080f280)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x50469a833a423185967887596093a2768506749172a761412204130, (packedPaletteRows 3 0x16102a9015208)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0x2035a7497646932a18399a75309862a58506747185a651412204130 (packedPaletteRows 2 0xf800b220),
    share 0x73a8254160543970895a3448369aa169326754748268601122a1730 (packedPaletteRows 2 0xb200b420),
    share 0x43857324a970173649a65374980a695865a09718a65561221012340 (packedPaletteRows 2 0x238007404),
    share 0x2375189494303512aa3898065756972880756418a79766412204130 (packedPaletteRows 1 0x7408),
    share 0x32795a1404263896a73556398078563285607498265981412074130 (packedPaletteRows 3 0x17002b2015420),
    share 0x29a98163103425a375a6456087521498a387968a936684152021340 (packedPaletteRows 1 0xf420),
    share 0x5193a42547261933791a63859098627a807654a5768a70412284130 (packedPaletteRows 1 0xd440),
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    share 0x73653487a582960962a364307881496309a547a1297471521015230 (packedPaletteRows 0 0x0),
    share 0x647328091a534989854a65a047472356519a08a6731371223062140 (packedPaletteRows 0 0x0),
    share 0x54082376a69a85043675690a47382691809437159349a1221712560 (packedPaletteRows 0 0x0),
    reject 1]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify4114 : Classical.choose (branch_form_goal 1 4 [52, 2180, 4114]) :=
  from_hybrid_multiple_tree 1 4 [52, 2180, 4114] tree4114 (by decide +kernel)

private def tree4176 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x427935682355a019a543784a767689a480647597a25691321108230, (packedPaletteRows 4 0x2a100501264413204)) [(0x397046528a5a39185639465a73a4237680647587a52791421102830, (packedPaletteRows 4 0x2a804d02268085208))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3a41582645361938798a473a9687544260796721954582015072130, (packedPaletteRows 7 0x5700268415404aa010c88222091102)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa534814a246219879177256987395668705476a5834962013034120, (packedPaletteRows 3 0x1f000e4103102)) [(0x51642340548a219786189a769572386708547a965348720133a4120, (packedPaletteRows 2 0xf2003402)), (0x7144a3609a63271985a5624795823a670854591746a892013354120, (packedPaletteRows 2 0x2b4007102))] [exclude, color 0x43286a9574859761a6567806a148342a778315245702113034260, color 0x60417a158a924837892906462578567047a946184532513306120, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0x48a97325052673a8a68948410971643959a64834657391213071520 (packedPaletteRows 2 0x1a840d208),
    share 0x6134579380986042547869a814971235567428a6795740312251630 (packedPaletteRows 2 0x68049202),
    share 0x4692858983637a20a54696170a4356925a877a132983a1513071260 (packedPaletteRows 2 0xb4005220),
    branch [
    color 0x843a21428667395a79958a3569872705684954a66513012204130,
    color 0x5837a93a4220189a468794562a5375764915274a4901312605130,
    color 0x6439873394251676a84879aa26370658421845968551012204130,
    color 0x3549a92862175a8927a462673a9705684a1687356541013304120,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    color 0x9342748656293a8967a857543a1843079219a7843715021014250,
    reject 1],
    share 0x2387a569972a15484267a3582479a8328a309543567591061013620 (packedPaletteRows 1 0xd500),
    share 0x2869a31763580624498575a149173985567454a8297740312201630 (packedPaletteRows 2 0x2b2013420),
    share 0x41356a8334729a169a8757645879a3756084821497a562012024130 (packedPaletteRows 2 0x2b2003420),
    share 0x69348240a58573166937a934385a2970658421769a5591012274130 (packedPaletteRows 3 0x464012a013404),
    share 0x9a831598671263831a7a49353257896570842764958564012024130 (packedPaletteRows 3 0x55022a808f402),
    share 0x2396a44a851326a89754753996a8376075847546298581012204130 (packedPaletteRows 2 0xf8007420),
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    share 0x74232449a589316a8956157896153785706a5368742371023062410 (packedPaletteRows 0 0x0),
    share 0x84631759453a982a546678219638a7a09561756a329371023201580 (packedPaletteRows 0 0x0),
    reject 1]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify4176 : Classical.choose (branch_form_goal 1 4 [52, 2180, 4176]) :=
  from_hybrid_multiple_tree 1 4 [52, 2180, 4176] tree4176 (by decide +kernel)

private def tree4240 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    share 0x42775a683a361908a91258a4729823658465a753746531013047120 (packedPaletteRows 3 0x17001b080d204),
    shareMany (0x259865a403384029a67957318a91a367756478912566a0412271530, (packedPaletteRows 4 0x3c200d02224411208)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x253959748664a1294126a79a384375327806768a2318a1015057240, (packedPaletteRows 6 0x1b08154405a014c88264093202)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x679a5736184829a5546463873829469415072a749155a1032023160, (packedPaletteRows 4 0x8c2045022a4115204)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0x913348918a7605a58635a739876523605784549a716762412204130 (packedPaletteRows 2 0x68401404),
    share 0x369842892397150624a585327a8a7652576a8353746761041013420 (packedPaletteRows 2 0x1a8415408),
    share 0x249337168a8a54096a59446857a294167a389378521581062021340 (packedPaletteRows 1 0xf900),
    share 0x469a372936a614082734a387a545739a58767586429581021019230 (packedPaletteRows 1 0xd420),
    share 0x6792831a374a2908546843572a4756a689533856a19971012023140 (packedPaletteRows 3 0x26101e808f402),
    share 0x234a896495517a95713789366a3289706584178a625580412204130 (packedPaletteRows 2 0xf8015408),
    share 0x2349a68508a3277169357039958726607854894561a561412204130 (packedPaletteRows 3 0x1f002a8807408),
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    share 0x53946542982605871a66a5393678a4a1378928a9371471024013260 (packedPaletteRows 0 0x0),
    share 0x6473255a453209286946147887941a9a1876a983765371023061240 (packedPaletteRows 0 0x0),
    share 0x2364984595130a364a867a244a2568856379a897365571021012340 (packedPaletteRows 0 0x0),
    reject 1]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify4240 : Classical.choose (branch_form_goal 1 4 [52, 2180, 4240]) :=
  from_hybrid_multiple_tree 1 4 [52, 2180, 4240] tree4240 (by decide +kernel)

private def tree4384 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    share 0x309685a675543819138756042a4829a7827306a7428921219406150 (packedPaletteRows 1 0x7810),
    share 0x683741a249190483a85785396a9752a66754a9657244a0312207130 (packedPaletteRows 4 0x8a402d04228111402),
    share 0x25459600848391a537a4876390a8626085747194265963112274130 (packedPaletteRows 1 0x15810),
    share 0x472795aa94081932a65a487596528750876468143a9852113304120 (packedPaletteRows 1 0xf402),
    share 0x8946710453236065a037849a7a9265607584584a296a51312284130 (packedPaletteRows 2 0x278013404),
    share 0x8636a738459162456a9075382589a79a480331925a4570112243160 (packedPaletteRows 3 0x26101a820d408),
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    share 0x640598a452361927a86764907243a8a0765989173a5972113304120 (packedPaletteRows 0 0x0),
    share 0x35979638920a744566a20879576a180a84627841a23a21231103490 (packedPaletteRows 0 0x0),
    share 0x5364976a042859958651780a974a53a860718a27419471224016250 (packedPaletteRows 0 0x0),
    reject 1]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify4384 : Classical.choose (branch_form_goal 1 4 [52, 2180, 4384]) :=
  from_hybrid_multiple_tree 1 4 [52, 2180, 4384] tree4384 (by decide +kernel)

private def tree4612 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    reject 1,
    share 0x749a3265a22a547886359359817054638967631849a481014701250 (packedPaletteRows 1 0x5840),
    share 0x6432a91569390874786437438a9358a276544a75269a81012201630 (packedPaletteRows 1 0x5900),
    share 0x4379a8674886a125546386a59069312773982597341a51012203460 (packedPaletteRows 1 0x13900),
    share 0xa842791536630894a8745783093a56926574859a246691012245130 (packedPaletteRows 2 0xb2015810),
    share 0x761835421a296029a756475098587a34a976a182653954381013240 (packedPaletteRows 0 0x0),
    share 0x9253a2966a34287436537895405a19376754a524791481012701630 (packedPaletteRows 1 0xd840),
    share 0x68a972874359073a256a974086395614a4184391625a41023158270 (packedPaletteRows 0 0x0),
    share 0x235048996347a88942576583a031a74575985a16729471621016230 (packedPaletteRows 0 0x0),
    share 0x236a75916459207859a054367831a58770a6a628319871421043250 (packedPaletteRows 0 0x0),
    share 0x6637148984375aa984795a426074a8525a962659318371023206140 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify4612 : Classical.choose (branch_form_goal 1 4 [52, 2180, 4612]) :=
  from_hybrid_multiple_tree 1 4 [52, 2180, 4612] tree4612 (by decide +kernel)

private def tree4624 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    reject 1,
    reject 1,
    reject 1,
    share 0x32567499670632188a38530959382787605478124a6291412054130 (packedPaletteRows 0 0x0),
    share 0x39754269826370a3186a537986a93567508474915262814120a4130 (packedPaletteRows 1 0xb900),
    share 0x79a1436905a127a5796685039657a8578064812a497622412084130 (packedPaletteRows 0 0x0),
    share 0x36849a42972350781a35379a25a3788750645972618691412084130 (packedPaletteRows 0 0x0),
    share 0x835a45391608235a768647592649a547a16869184a2371023204150 (packedPaletteRows 0 0x0),
    share 0x5453647aa307988945661852263a159a14686892347371023201450 (packedPaletteRows 0 0x0),
    share 0x553a430a648709a3875651729462857638a12719438471024261350 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify4624 : Classical.choose (branch_form_goal 1 4 [52, 2180, 4624]) :=
  from_hybrid_multiple_tree 1 4 [52, 2180, 4624] tree4624 (by decide +kernel)

private def tree6160 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    ]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify6160 : Classical.choose (branch_form_goal 1 4 [52, 2180, 6160]) :=
  from_hybrid_multiple_tree 1 4 [52, 2180, 6160] tree6160 (by decide +kernel)

private theorem checked : E19OutsideMaskedGroups0.H4 := by
  apply (Classical.choose_spec (cover_form_goal 1 4 [52, 2180] [2320, 2576, 4114, 4176, 4240, 4384, 4612, 4624, 6160])).mpr
  intro m hm ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (Classical.choose_spec (branch_form_goal 1 4 [52, 2180, 2320])).mp certify2320 ht
  · exact (Classical.choose_spec (branch_form_goal 1 4 [52, 2180, 2576])).mp certify2576 ht
  · exact (Classical.choose_spec (branch_form_goal 1 4 [52, 2180, 4114])).mp certify4114 ht
  · exact (Classical.choose_spec (branch_form_goal 1 4 [52, 2180, 4176])).mp certify4176 ht
  · exact (Classical.choose_spec (branch_form_goal 1 4 [52, 2180, 4240])).mp certify4240 ht
  · exact (Classical.choose_spec (branch_form_goal 1 4 [52, 2180, 4384])).mp certify4384 ht
  · exact (Classical.choose_spec (branch_form_goal 1 4 [52, 2180, 4612])).mp certify4612 ht
  · exact (Classical.choose_spec (branch_form_goal 1 4 [52, 2180, 4624])).mp certify4624 ht
  · exact (Classical.choose_spec (branch_form_goal 1 4 [52, 2180, 6160])).mp certify6160 ht

end E19OutsideMaskedGroups4

private theorem E19OutsideMaskedGroups0.checked : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2_H3_R1_H1_R1_H2_R1.H2 := E19OutsideMaskedGroups0.main E19OutsideMaskedGroups1.checked E19OutsideMaskedGroups2.checked E19OutsideMaskedGroups3.checked E19OutsideMaskedGroups4.checked

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2_H3_R1_H1_R1_H2_R1.H2 := E19OutsideMaskedGroups0.checked
