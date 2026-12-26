import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2_H3_R1_H1_R1_H3_R1_H2_R1

/-! Verify a bounded group of outside-star outside-star colorings. -/

open E19OutsideBoundedCoverage E19OutsideBoundedTree
open E19OutsideHybridTree (from_hybrid_multiple_tree)

private def packedPaletteRows : Nat → Nat → List (Nat × Nat)
  | 0, _ => []
  | n+1, bits => (bits &&& 8191, (bits >>> 13) &&& 15) :: packedPaletteRows n (bits >>> 17)

private def tree82 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    branch [
    shareMany (0xb275a013a643469b018293731b596937b92a54568941216027430, (packedPaletteRows 26 0x2f800ba00bc02150216480b22079082c820222150c0a8503c242a110ec80760242902142109405488423021120a884b2a04148109416488)) [(0x6273a71395454680a182a3831750b958702a8456a841216027430, (packedPaletteRows 33 0xda006c4015020e4807208b8843c40a618130a098485c22261096d00b6405b102d820ec0495204a84252812910b4605a24151086540b29059440ca116502626021282c9216484))] [exclude, exclude, exclude, reject 7, reject 7, exclude, exclude, exclude, reject 7, reject 7, exclude, exclude, reject 7, exclude, reject 7, exclude, reject 7, exclude, exclude, reject 7, exclude, exclude, exclude, exclude, exclude, reject 7, reject 7, exclude, exclude, exclude, reject 7, reject 7, exclude, exclude, reject 7, reject 7, color 0x566971243828a095394868407699384702715b7132365501240, color 0x3968721a68ba30641439281a93b2ba83594659b041216207430, exclude, color 0x34952715b3816730a84929b5869387187945676001246245130, reject 7, reject 7, color 0x91634782357806861291697a0a426304277a9ba554213014560, color 0x1926854335784098317631078827b672b9456a7051214426530, exclude, exclude, reject 7, exclude, exclude, exclude, exclude],
    shareMany (0x9615317a34226480785496ab76807b905374849bb221512053460, (packedPaletteRows 29 0x13a009c204e0427008d5008a1035022a420312018881c240e1114d00160842900d4214a0464a042442918168908442515028a41051032825140ac9110484)) [(0x925537893411748066b4270236488694687a0a73b112521053790, (packedPaletteRows 30 0x2740138409c08550096440b20468901c220e1094c80a6205304158094a40a5081a812d28169106482523029121688492a0494824a214504a2605128289214488))] [reject 3, exclude, exclude, exclude, exclude, reject 16, reject 16, reject 16, reject 16, reject 16, exclude, exclude, exclude, reject 16, reject 16, reject 16, exclude, reject 16, exclude, exclude, reject 16, exclude, exclude, reject 16, exclude, exclude, exclude, color 0x4377629635650438b3a0b29769a4a1904754bb2152125107360, color 0x426795841570413a8749580278130375a8a9b12662321305460, reject 16, reject 16, reject 16, reject 16, reject 16, exclude, reject 16, exclude, color 0x5461781093750182367b298453a894873627b13654321024650, exclude, color 0x28533427b646b70867481053674b4378908a6a1112152053840, reject 16, reject 16, exclude, color 0x7853149423b809a14673146808560567386abb6221512053740, color 0x2a536921769840b5476053687a833417089b31b412152053460, reject 16, exclude, reject 16, exclude, exclude, reject 16, exclude, exclude],
    shareMany (0x45829653317026578b1895879072384a64b099b11346312024650, (packedPaletteRows 30 0x2b008b4105a0455011e4115204689054410e1407084a6805320298814c1086024a902d4094940a4600a2428a806520a284194128a0544c07250512428910e484)) [(0x94a25162a8382b05956a710157398a5630784b897436412103650, (packedPaletteRows 26 0x2740138109c02254012840940829040c40aa1815090a8423b10298214c04750232502d20848c074485a212ca80e52022841140ac980e490)), (0xa7b46628351b72056157b9046724a385308749a48112312304560, (packedPaletteRows 29 0x15900ac4056102b02158047a043d00ae480b204689034422620570c0385043402d9012c4096084b01254810a0494a04a4120a8105209284494120a0524a0))] [reject 3, reject 3, exclude, reject 11, exclude, exclude, exclude, reject 22, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x9218b64935480ab6386a4a248b980564375a1ba152321305680, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x3269a81827ba89193a4b1467864a673b90456a4021318036920, exclude, exclude, color 0x1528496938860934b16041734b25659a72a7827751213305640, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 7,
    reject 7,
    reject 3,
    reject 3,
    reject 3,
    reject 3,
    reject 3,
    shareSome 0x1a3769256450824a746b7ab791602b941357a0958912362031540 (packedPaletteRows 21 0x15c00bc080e01128415410aa043c820e409314098905c442e1208c8086204290294090940b4824230111216884) [exclude, exclude, exclude, exclude, reject 2, exclude, exclude, reject 3, exclude, color 0x379824b112609aa23799a0b53ba946045ab756513243640b210, reject 2, reject 2, exclude, exclude, color 0x37a48246156741989b37685270b1358768b55ab012321035640, color 0xa467457935b290a8975848b0146b82018637629112352301740, exclude, reject 7, reject 7, reject 2, reject 2, exclude, exclude, exclude, exclude, exclude, reject 3, reject 3, reject 3, color 0x523874966257807169386940197268048957a31145312024560, reject 2, exclude, exclude, exclude, reject 2, reject 2, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x316a42739830b4517789b58570965b6826a8b456b901294246130, (packedPaletteRows 20 0x1e0016400f08078109a400d082a6015240791054842a4105120588404301d6016a4014a02a44211814884)) [(0x32aa714396385b6a0578ba0b857461b857928456b801246421a30, (packedPaletteRows 21 0x5c001c801e100f02134802a10150202421520458900c442618130a098484c221e108cc8075201281152816890))] [exclude, exclude, reject 7, exclude, reject 7, reject 3, reject 3, reject 3, exclude, reject 3, reject 3, reject 3, exclude, exclude, exclude, reject 7, reject 7, color 0x84265147395617041697294b280a7b68078b539231325058140, exclude, exclude, reject 7, reject 7, reject 3, reject 3, reject 3, reject 3, reject 3, exclude, reject 3, reject 3, reject 3, reject 3, reject 3, reject 3, exclude, exclude, reject 7, exclude, exclude, reject 3, reject 3],
    shareSome 0x685920147a4349670b23695b1a83a852875964651931214028630 (packedPaletteRows 24 0x7c401e102290174208a015c88264213208b890044402208f0a078483c2229900ac40b6083b011d420e940b48852300d1210884) [exclude, exclude, exclude, reject 18, exclude, exclude, reject 3, exclude, reject 3, color 0xa59027313506896a4584728a585418479a984b4172123307950, exclude, exclude, exclude, exclude, color 0x58326974143a915772935627809456467b1b8ab013421026390, exclude, exclude, exclude, color 0x15263357b8964b74263267804456879b459b8a4011521028360, reject 18, exclude, exclude, exclude, reject 18, reject 3, exclude, exclude, exclude, reject 3, color 0x53b4369796075889271286940465718b94a2817013125524360, exclude, reject 3, reject 3, exclude, reject 3, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x719b521308383605a3498696a757692a284794566a01215247830, (packedPaletteRows 22 0x1f4003420aa025cc0224817220b9085c822e4085120a8822c22021096c8096205b01114096940b4825a302d1216884)) [(0x81a54213693ab497076892b67837b8592865b4560701214245930, (packedPaletteRows 17 0xba008c200d08268095240590854500a210d0c0785034220d9016c40a6021ac02d280a904))] [exclude, exclude, exclude, exclude, exclude, reject 3, reject 3, reject 3, exclude, reject 3, reject 3, reject 3, exclude, exclude, color 0x49269a13733604987186b8057289058726b6713241513502640, exclude, exclude, color 0x4837a155821ba807ab674b69031469057386567241321035840, exclude, exclude, exclude, exclude, reject 3, reject 3, reject 3, reject 3, reject 3, exclude, reject 3, reject 3, reject 3, reject 3, reject 3, reject 3, exclude, exclude, exclude, exclude, exclude, reject 3, reject 3],
    reject 7,
    reject 7,
    shareSome 0x47905281786a109353549ab3a647138a968a55469a21241208530 (packedPaletteRows 24 0x7e005e041e880f420ba083d021e808f40239100484024085120b88814420e1411090b6805b1025820eb00b5201a842d2810910) [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x248956a235b4a09659814390a5736b06788b4ab132152103890, exclude, exclude, reject 7, color 0x936a8a2554b214098a14645896a29378076857b1123a2035140, color 0x821657b33613975897285768940438175b546ab041261024530, exclude, exclude, exclude, reject 7, exclude, color 0x6423981556298760794a837560932407838a4a5112152073890, exclude, exclude, reject 7, color 0x6024954a7a3648179268590a3a8519967854627312124105630, exclude, exclude, exclude, exclude, exclude, exclude, color 0x54632618170b467649308793b457a19b05b3731825231205640, color 0x7b0a174513084ba645368a5b72138a87ba54695321261207430, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x8612314a53456287095b814710a84390b39687b9b956312024650, (packedPaletteRows 12 0x2d0035080a41031023850542229a004c40a5203a811d2808904)) [(0x437956824ba0b479818b7370a58b3a7a950345912312312105460, (packedPaletteRows 19 0x36402b008d50069804c8826421120868a034481a220d108b842134019880ec04858032902d2810904)), (0x6455312368a942087784930675279a63a0845b97a912312105460, (packedPaletteRows 16 0x6c20252012804b20818900c40a61811088b6805b102d8096b00b5204281212816904))] [exclude, exclude, reject 3, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x7184b469350698179372667055a6385039247b9821321205460, exclude, exclude, exclude, exclude, color 0x54a32864ab620a9413976b76532ba545377918b012312105460, exclude, exclude, exclude, color 0x5426287439489613a676075765a8a758349a189012312105460, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 7,
    shareMany (0x62773a4b9a339150418296b56a30894750a974565411264027130, (packedPaletteRows 19 0x17001b4017810ba0815020a808f210890454502a2411108a8814c24221116c80b6203b04214810a10)) [(0x52806492ba6894a5297531a739681a879607575a3213132106540, (packedPaletteRows 20 0xbc405d200a810540249800490024211140489024441221170c0b8505c242e111708446201b042d4808a10))] [reject 3, reject 3, exclude, reject 7, exclude, exclude, exclude, exclude, reject 7, reject 7, exclude, exclude, exclude, reject 7, reject 7, color 0x136a71562585a73447928a90687283a99a54697041215206430, exclude, exclude, reject 7, reject 7, exclude, exclude, exclude, exclude, exclude, reject 7, reject 7, exclude, color 0x165432536a79508a796934018398a7a16945679021245241630, exclude, reject 7, exclude, exclude, exclude],
    shareMany (0x54623629175b890a2786439086ab57904375887b3214312105460, (packedPaletteRows 15 0x5e10128815408b92014821a280d10888815c30061415088a6403310298094a04)) [(0x82a630345b4941873397a8b75a18257726980456a7112a4025930, (packedPaletteRows 15 0x36801710138402a105d041a480d220690834820228130c058425b20198092a04)), (0x1276aa470437815ba39b87b6858a31656820b4569b31241026730, (packedPaletteRows 14 0xb800b8042a105d040a81151205882544082180109088443b01154804a04))] [reject 3, reject 3, reject 3, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x6ab54831258496a3b6298507632869947a93b23014213105460, exclude, exclude, exclude, exclude, color 0x732919a58596a0187b607a8543824368076a9ab244312034650, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 7,
    reject 3,
    reject 3,
    reject 3,
    shareMany (0xb420288363807545a4b19ab8656159b19564aa937512123306480, (packedPaletteRows 15 0x27002f08178044a01048402408512028885440a214130908844332009820ec04)) [(0x52404613a3207858547b6a185798536b87624ab97b12413306250, (packedPaletteRows 15 0x36040a841340809084c82024089108b882544086141308896404b1025820ec04)), (0x726047b319257a88a5393a46576942a190864589a412132306870, (packedPaletteRows 16 0xbc405d2002480121048a024481220570c0b8505c241a111708466402b102d8216c04))] [reject 3, reject 3, reject 3, exclude, exclude, exclude, exclude, reject 7, reject 7, exclude, exclude, exclude, exclude, reject 7, reject 7, exclude, exclude, exclude, reject 7, reject 7, exclude, exclude, exclude, exclude, reject 7, reject 7, exclude, exclude, exclude, exclude, reject 7, exclude, exclude],
    reject 3,
    reject 3,
    reject 3,
    reject 3,
    shareMany (0x296447530a750843a9570645ba162a9752806876b811231326740, (packedPaletteRows 9 0x158409a204d04268091402a9201c4812210b088)) [(0x20835764715a03873a65b795a2a548946829334298116716023a0, (packedPaletteRows 10 0x2f02014100a02448822421711048822c40ae120d088))] [color 0x2683476b749268354a7a54601b8a24731817958015352031740, exclude, exclude, reject 7, reject 7, exclude, exclude, exclude, exclude, reject 7, reject 7, reject 3, reject 3, reject 3, reject 3, reject 3, color 0x2b4432854179a678137824065ba81608277ab58015635362140, reject 3, reject 3, reject 3, reject 3, reject 3, reject 3, reject 3, exclude, exclude, reject 7, exclude, reject 3],
    color 0x78692514343a314072758a3597a81a87982a94566a01251029430,
    color 0x4693678253592a06757a148504a6894014738a392a12152103760,
    color 0x504392137766258a9716858a5997458869043a861341312204650,
    reject 7,
    reject 7,
    color 0x937852647416a2908491a601479a2a389a3867055812312037640,
    color 0x172a3439674396450286199517a35927a6a854568a01214027630,
    color 0x92178a6386303897a6a287527409465349a50a594711621025380,
    color 0x8237a7843461643a99751a9a6769238521890456a501274028130,
    reject 7,
    reject 7,
    reject 3,
    reject 3,
    reject 3,
    reject 3,
    reject 3,
    color 0x1728436309713a4a9458396a858a61926897a5464a01251526730,
    reject 3,
    reject 3,
    reject 3,
    reject 3,
    reject 3,
    reject 3,
    reject 3,
    color 0x31542375667a0932967a193850847a9a679124569a01254241630,
    color 0x2564538047678054391a75a649203716aa79889a0212123316540,
    color 0x5465239087646287aa7149a960387a57804539180212312315460,
    reject 7,
    color 0x2403657455706187a896a697233698449853783a9812421103560,
    color 0x62545a0374783297a6389618728924525390a348a811a14065370,
    reject 3,
    reject 3],
    branch [
    reject 0,
    reject 16,
    shareMany (0x857126144393608579158ab5a828a950427a69317906213324650, (packedPaletteRows 27 0x5e042300974106890544092120908848415b402d9016c4076085b012d4814940a4825a302ca8165204284594110a0404c0b25049242c9116482)) [(0x4983226b1736507385268979628791a0147b5894a345123104560, (packedPaletteRows 26 0x26881340439041c8096240510268600c282e1054d00a6204304218094a4054a052412d1816890a2a051482ca114504528131240c9106482))] [reject 1, reject 3, exclude, reject 11, exclude, reject 2, reject 16, reject 16, reject 16, reject 16, exclude, exclude, reject 16, reject 16, exclude, exclude, reject 16, exclude, exclude, reject 16, exclude, exclude, exclude, exclude, exclude, reject 16, reject 16, reject 16, reject 16, reject 16, exclude, reject 16, color 0x53169a2846420a8b46503712983a6ba5a8b12b8143512503640, color 0x645a27383140577259a38755a8120268b8746a1164231906450, color 0x6952b80413038a96a685995b8329177ba66458a130254421630, exclude, reject 16, reject 16, color 0x39485609b28759a6645054778a936137a6b84ba130142713650, exclude, color 0x935841523607851792804172847a75ba84391a7660213234560, reject 16, exclude, reject 16, exclude, exclude, reject 16, exclude, exclude],
    reject 7,
    reject 7,
    reject 1,
    reject 3,
    reject 3,
    reject 3,
    reject 3,
    reject 2,
    shareSome 0x498195b636262b804b6529730b85a1348218529b0530154413260 (packedPaletteRows 22 0x1f02134407a084d0206440f210a9043c442a210f090a8441c209d900ec40a6083ac01d4812a1074a052441d180c890) [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 7, reject 7, reject 2, exclude, exclude, reject 2, reject 2, reject 3, exclude, exclude, exclude, reject 3, color 0x374a12b15609b48a135026b98ab8461595783496201343a2560, reject 2, exclude, exclude, reject 2, exclude, reject 2, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 18,
    shareMany (0x89b16295a28530786659710547473b5b76a3a8697110213234650, (packedPaletteRows 22 0x2b10118108c024d101281134043a010c808a2405108288254302a1415090484423200d8808c04a5202284252808904)) [(0x9144a3792655386076785905748a543a196b62a87220123314650, (packedPaletteRows 20 0x9c204e04068403408ba012480a2210710228505c20ad9010c4046025ac0294814a10b4a03a412d1816890))] [exclude, exclude, reject 18, reject 18, reject 3, reject 3, exclude, reject 3, reject 3, reject 3, exclude, exclude, exclude, exclude, exclude, reject 18, reject 18, reject 18, reject 18, reject 18, reject 3, reject 3, reject 3, reject 3, reject 3, color 0x6191b28445b60a9658b02735384983a6a8b2674350124213650, reject 3, reject 3, reject 3, reject 3, reject 3, reject 3, exclude, reject 18, exclude, exclude, reject 18, reject 3, reject 3],
    reject 7,
    reject 7,
    shareMany (0xa2306154758897a36694a7ba969682374084539a3212213105460, (packedPaletteRows 18 0x23080f8042a105d0402480121018905c4406204b08848415b401d8816c0455805a902d280a904)) [(0x97b0a154763b6983426498a8568a6255408453a93212213105460, (packedPaletteRows 22 0x1f8013a009c023d201e88054207a083d021e808f402092004842e280312018815c302da016c04758042900d2810904)), (0x4756916238938409a984ab0675ba58357b4a38b42312213105460, (packedPaletteRows 18 0x1ea00f4807a203d0802820f4087a0134901a440d208a9010c48062044d00b6025a9019280e904))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x6073978b54b39605876a64951a4784514382691120123234870, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 7,
    shareMany (0x3964827a6250a2758a894187063413567ba742895413145103260, (packedPaletteRows 15 0x4f0026a0134409a084d02268081240289034301a140ac8066205b042d4816a10)) [(0x9347548216a837604b24672a0859a937556659a80210123135640, (packedPaletteRows 19 0x3e802308174203a015c881e421520879015c4812220910818501424061116c80762023042d4810a10)), (0x40329b9a685956b738762176a042145673ba27595214125104360, (packedPaletteRows 14 0x1f02014408a100501224411120b8885c422e2055082864053042d4812a10))] [reject 3, reject 3, exclude, reject 7, exclude, exclude, exclude, exclude, reject 7, reject 7, exclude, exclude, exclude, reject 7, reject 7, exclude, exclude, exclude, reject 7, reject 7, color 0x53138a257805361672b26480747b589b8947307640125214360, exclude, exclude, exclude, exclude, reject 7, reject 7, exclude, exclude, exclude, reject 7, exclude, exclude, exclude],
    shareMany (0xa2695b781946704a34862a05767936854a983a473212213105460, (packedPaletteRows 18 0x2ea005408b9804c9026440121099015c502e241710858825c40861403082b6405b102d8096a40)) [(0x645582341a989a0b3b269406759b3a6a4087895b3212213105460, (packedPaletteRows 13 0xd8404a202500ae440b20828843c40a218030a018413b201d880ac04))] [reject 3, reject 3, exclude, exclude, exclude, color 0x76a92031573957802b65852894564b8989476a8143127024350, color 0x46852a93913547082794a56938677a288a17313014213026450, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x4a2686553b0843ba758a6a8706293120b314835114253021460, exclude, color 0xb9362a71549a3047724b9565b96a64794683b83012213106450, color 0x7539082624a405984654a1992a4756372985a8a130612613540, exclude, color 0x425783290643b719a4ba06597b6a7ba53587123614213105460, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 7,
    reject 3,
    reject 3,
    shareMany (0x203a46145658b9759478b6405a375a297188a92b781614220a950, (packedPaletteRows 17 0x5840bc084e010288174100a021c822240571103884244086140308836401b100d8206c04)) [(0x213a5204695780a856a93649b879541b7a8487656812261074a90, (packedPaletteRows 14 0x2708178041a205d0106804721049014c500e220b10408481b200d8806c04))] [reject 3, reject 3, reject 3, exclude, color 0x3527b86765a40243a78841630a6293074698598115782041530, exclude, exclude, reject 7, reject 7, exclude, exclude, exclude, exclude, reject 7, reject 7, exclude, exclude, exclude, reject 7, reject 7, exclude, exclude, color 0x360539a7780b16697b2a7286b645b54828a918b123521504360, exclude, reject 7, reject 7, exclude, color 0x24573646a93265a4b9516a4b3471a72b1932a38010753751240, exclude, exclude, reject 7, exclude, exclude],
    reject 3,
    reject 3,
    reject 3,
    reject 3,
    shareMany (0x251364a490528737b536b6790594758378b8329b4810462621350, (packedPaletteRows 13 0x15880bc08552002880321019040c809a20550c0785054242a1115082)) [(0x26347653b85a106b9248062839a89b4174993a514810425523160, (packedPaletteRows 12 0x6a1005041a810f300b9101c821e280f12078883c421e204b088))] [exclude, exclude, exclude, reject 7, reject 7, exclude, color 0x25634346457a297428a162790a8572798a96798011365051420, exclude, exclude, reject 7, reject 7, reject 3, reject 3, reject 3, reject 3, reject 3, exclude, reject 3, reject 3, reject 3, reject 3, reject 3, reject 3, reject 3, exclude, exclude, reject 7, exclude, reject 3],
    color 0x52798a61793836a077913841538a3829602a44656a15216025730,
    color 0x927840631853569845124942a790465719aa85766a13126027340,
    color 0x9a70462186573695a581a95074425378a97346982112213304650,
    reject 7,
    reject 7,
    color 0x6988270951303576446a3939a687a23482a754567410291128530,
    color 0x2036915758996a527468a2847063a13867872a941531145403260,
    color 0x521784658730954a63928a928a704654a706a934a611126027380,
    color 0x24795356386049a75a17826037638a989a2584917110214243560,
    reject 7,
    reject 7,
    reject 3,
    reject 3,
    reject 3,
    reject 3,
    reject 3,
    color 0x491852574260a793659803798aa821689a4754321261132304560,
    reject 3,
    reject 3,
    reject 3,
    reject 3,
    reject 3,
    reject 3,
    reject 3,
    color 0x415753983025897a89163674802967489a0742a51361132024560,
    color 0xa3954927684260489386a17a93055721a6585a620210132135640,
    color 0x532764859603846078a92170a576a92a5274931a0214213135460,
    reject 7,
    color 0x5334426970528a929a139617806817487407a532a816435056210,
    color 0x5234767360618248a549954a804973a2789639a8a811756053140,
    reject 3,
    reject 3],
    reject 15,
    reject 15,
    reject 7,
    reject 7,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    branch [
    shareMany (0x93875b4246384907b1246807656b95750a8a58312712213105460, (packedPaletteRows 13 0x7c003a201d022a805730079103c811e4057120b8825440921054c40)) [(0xb189534846284b30aa946b7a1053a98056762b132321523051640, (packedPaletteRows 13 0x13a007a080d0226501324079084c81264055120484824221d880ea40))] [exclude, reject 1, exclude, exclude, exclude, color 0x93a0546258a4738bb7ab86a82b37704554a7327112213105460, color 0x9085632b43498a8b241a5484a98b760513a9523612213105640, reject 16, reject 16, reject 16, reject 16, reject 16, exclude, exclude, reject 16, reject 16, exclude, exclude, exclude, reject 16, reject 1, reject 1, reject 1, reject 1, reject 1, reject 1, reject 1, reject 1, exclude, exclude, reject 1],
    reject 7,
    shareMany (0x625058133a787640979645147047a98a096b31a69b21523821640, (packedPaletteRows 10 0xa840540259805c8096210b104b8811c300e1117082)) [(0x8243198050676a439b694749a8937546587a75630721123125640, (packedPaletteRows 12 0x8c2015080a8057220a9010c480621170a058485420ada014c40))] [reject 19, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0xb2689543750347b67936b305a13998606198445121524021630, exclude, color 0x459a68bb37a648816a424707284a6a501732693312513012640, reject 19, reject 19, reject 19, reject 19, reject 19, color 0x8632649b049683157ba7056a731942079ab3739521153102460, exclude, reject 19, reject 19, reject 19, reject 19, reject 19, reject 19, reject 19, exclude, exclude, exclude, reject 19],
    reject 7,
    shareMany (0x364852753a534094957bb6729098b3101742a6b41712163062450, (packedPaletteRows 18 0x2b08178106a105d04225011240891044842641112048901545016220b10878603c221e1056c40)) [(0x354896a17b524a0492b37639046a5480b6828a361712135056240, (packedPaletteRows 14 0x2f080f4105a01449022441121098a03c4426211310428815c302a1415090))] [reject 1, reject 1, exclude, exclude, exclude, reject 7, reject 7, exclude, exclude, exclude, exclude, reject 7, reject 7, exclude, exclude, exclude, exclude, reject 7, reject 7, exclude, exclude, exclude, exclude, exclude, reject 7, reject 7, exclude, exclude, exclude, reject 7, exclude],
    reject 1,
    reject 1,
    reject 1,
    color 0x609488423a7a34965236a9957a133529476058575a12214107630,
    color 0x863355429a446081997286094a3787a7506a96732712231105640,
    color 0x4053892768276943a84a167204135a9a6986a7532351123105640,
    reject 7,
    reject 7,
    color 0x473278a3a545a98676294835619091a530867456861124a021730,
    color 0x6345a5794a8736280291678954a6a861917923451802143035260,
    color 0x386a849701347a538621545a4209546976a239877115128029340,
    color 0x6a903a4543287043692617487a15879579676a853221123105640,
    reject 7,
    reject 7,
    color 0x329664189358a5704a83977864a05723a0a974564511265021930,
    color 0x4613a2543795628707a586078634897624023a989815132014560,
    color 0x40899a18234639a75375298260575465a7374368a711124208390,
    color 0x524a19749684836a78a26478257958a6075a59323201123105640,
    reject 7,
    reject 7,
    color 0x3a1a542397258609867a683407167a40418475988725132014560,
    color 0x8425677890498a31629a975024a341560755a6822331123105640,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    color 0xa456683789047680325a9409a77132607149841a3a12253251460,
    reject 7,
    color 0x63542395a8541704a9870672a428743a180796513712365062140,
    color 0x2364a74590673585843a95628089627315074a93a712147012380,
    reject 1],
    reject 15,
    reject 7,
    reject 0,
    reject 0,
    reject 0,
    reject 3,
    reject 3,
    reject 3,
    branch [
    reject 1,
    reject 1,
    reject 1,
    shareSome 0x3851a742436086ab32b512609647a0679b3a53964721754051320 (packedPaletteRows 13 0x178108a1045042281114048a012c8806210310418813c282e1213088) [color 0x367958169304a54692546704382b04298171487512853032160, color 0x3416b5259608869ab942a81ba5296b89a845657012345041620, exclude, exclude, exclude, reject 7, exclude, exclude, exclude, reject 2, reject 2, reject 2, reject 3, reject 3, reject 3, reject 3, exclude, reject 3, color 0x345625973a9748364a920821a9760a91a365717012145546320, exclude, exclude, exclude, exclude, exclude, reject 2, reject 2, exclude, exclude, exclude],
    color 0x345014a7768152093a65576809a895676049a9688921432237150,
    color 0x354a127366534899174246890a2a698728a89563780171505a340,
    reject 15,
    reject 15,
    reject 7,
    reject 7,
    color 0x293647385461057a85293507a25a86307649a4a67811821203450,
    color 0x2a36425497543805827a865a17978357142167983801263061450,
    reject 15,
    reject 15,
    reject 7,
    reject 7,
    reject 3,
    reject 3,
    reject 3,
    reject 3,
    reject 3,
    reject 3,
    color 0x3524973456930a827417a386918652604188465a6801275721430,
    reject 3,
    reject 3,
    reject 3,
    reject 3,
    reject 3,
    reject 3,
    reject 3,
    color 0x2354267162a98387128749a0a586445a0899147a7801576654120,
    color 0x34413576aa59807562890615487296583a0876939721247021350,
    reject 15,
    reject 7,
    color 0x63973850518a37a6812487505942aa62509341974712673062180,
    reject 3],
    reject 0,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 0,
    shareMany (0xa5927043167875139a98473436a803a9656825a9465811241026730, (packedPaletteRows 7 0x168016840b41029101482022801104)) [(0x2847105133a93a789069a784835a6a2647976284546561251024930, (packedPaletteRows 5 0x138048a043c84022201104)), (0x5a67204133783a84958957a6831a042a69275986465911214026530, (packedPaletteRows 6 0x2a808f24079083c82022801104))] [exclude, color 0x305517964626230474198376845a4798973a52839821912a05340, exclude, reject 7, exclude, color 0x36a7721365889356a28197950a435948247a9465a801216204730, exclude, exclude, exclude, exclude, color 0x86312765335a71848a9794063aa98522a19804565701245246130, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x704489256937a682748631a65a938125a6170439a82235132105460, (packedPaletteRows 9 0x158407c08051002820922049014c50262413108)) [(0x4857938641a692085761a93069378a71247401235a9135132204560, (packedPaletteRows 6 0x1302114208a0445009e440f202)), (0x745623921a9403674881a629680575a9834057278a5a11123305460, (packedPaletteRows 4 0x4a1025009a4107102))] [exclude, exclude, color 0x694081a6915538796a5287769872a345047871531242213304560, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 15,
    reject 15,
    reject 7,
    reject 7,
    reject 0,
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
    reject 3,
    share 0x43525794927643081a78408792581a37a18560968a3236123015640 (packedPaletteRows 2 0x130215804),
    reject 0,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 0,
    share 0x8327542665a038540749a18a609749438178a976592021123136540 (packedPaletteRows 0 0x0),
    reject 15,
    reject 7,
    share 0x526423813505a374978a2769a508479a371209a6947481264061350 (packedPaletteRows 0 0x0),
    reject 0,
    reject 3,
    reject 1]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify82 : Classical.choose (branch_form_goal 1 4 [52, 76, 82]) :=
  from_hybrid_multiple_tree 1 4 [52, 76, 82] tree82 (by decide +kernel)

private def treecertify642_772 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    reject 1,
    reject 1,
    reject 1,
    shareMany (0xb72291489643a50b6ba5285309a251824a8357640106191438620, (packedPaletteRows 24 0x7e005e802f2017810ac023d101a840f4107a040c5026141109058444404a98806a4075083a3015120e850a2a0594824a210502)) [(0x273980184b691b48b65275724930a965216347568553178063120, (packedPaletteRows 26 0xb40098802c205d082a8113220a9045c482a21090a048445340298814c10a520228411281491094605224290a14540a290514420a110502))] [exclude, exclude, exclude, reject 7, reject 7, exclude, exclude, reject 7, exclude, reject 7, reject 3, reject 3, reject 3, reject 3, exclude, exclude, reject 7, color 0x56794231a8698a37259418249156828a3457649007143361720, exclude, exclude, reject 7, reject 7, color 0x27547835a0429a73982693a071868a93a946586105214145230, exclude, color 0x2155a9aa76b7029827b419b249b28676347564300411565a720, reject 7, reject 7, reject 3, reject 3, reject 3, reject 3, reject 3, reject 3, reject 3, reject 3, reject 3, exclude, exclude, exclude, reject 7, exclude, exclude, reject 3, reject 3],
    shareMany (0x7240815a5382b647397644b81760a426108b68359613252501370, (packedPaletteRows 20 0x7e001d082a410310258502404a9a008c0495204a8425281291094604a24251092850a2a049481ca214502)) [(0x928634a501b54a185b296829b350a9634671a8967630421123450, (packedPaletteRows 25 0x13880bc204e010a804d240591044842e2809120b8605c109da00ec407608430115480ea1074a03a441d108e85072a039481ca20e502))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x9621586b5384627a7b34b981629a31084893ab4014252a01360, color 0x8527315643145074867527a18699829763985a6014263032410, color 0x205ab36411a94589b276729b07695367b7a6389430521123540, exclude, exclude, exclude, color 0x847369604a192789b82a23a7b6056a87b3a497b124131036420, color 0xa2971575302843663a84b037938997a886a75b8116252501630, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x417625a5337841687a64694287018728a3495ba023151502360, color 0x65024975398372686314468707963708a934521125112805360, exclude, color 0x39541a501b87593ab8b5a94707b842768b9a3a8240231134250, color 0x2863901174568468758592370a7134767289696530421123450, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2071a63459485792b9658a1b70983b63467718698630412213450, (packedPaletteRows 21 0x59005c405d0806441320868885c28161115050a8092b102d8090a4055085a30251090850a2a0214828a114502)) [(0x2a55943701b68295946b8187507b3863467821766730412123450, (packedPaletteRows 25 0x15c00bc2055402a8813420aa0455012a805724059102c821228170c098505c142e0854a40850832502922148c0a442521424a80e520)), (0x478a982b572168591259b6523ab94729b18356470600134347120, (packedPaletteRows 23 0x27002b400f404a91034842a41031208888444222204b08858425340298092a1014a01a441d1094850b2a0514828a114502))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 7,
    reject 7,
    shareMany (0x95134672671832ba7483b03b6a87a67858ba0465ba25142045130, (packedPaletteRows 21 0xbc009d004e400b10138409c084e0122808720818a0344802220508808282404a18802c04252022840d120c884)) [(0x21467369537a0258598760179843a8397b96a4658b24112504630, (packedPaletteRows 20 0x3c801620068415408ba0204842a4107120a8844c302e108f0423640531029481494014884230151086850))] [exclude, exclude, exclude, reject 7, exclude, reject 7, reject 6, reject 6, reject 6, reject 6, reject 6, exclude, exclude, reject 7, exclude, exclude, exclude, color 0x135672ab793016ab6a43423875ab36a2b145676010245452130, reject 7, reject 7, exclude, exclude, reject 7, reject 7, reject 6, reject 6, reject 6, reject 6, reject 6, reject 6, reject 6, reject 6, reject 6, exclude, exclude, exclude, reject 7, exclude, exclude, reject 6, reject 6],
    shareMany (0x907ab4623b185297824b962a9380b867a843674551101313a6720, (packedPaletteRows 18 0x2780099009c0205202a48152206908548222240911028442b10118216a40b5084250092208884)) [(0x9b7ab1a4202819458a5937382ba0587645b347650120131387420, (packedPaletteRows 23 0x4f002710138106c025d102e840d404ba0154901e4215208388124281a108cc8066082b012d480ca10a4a01a4415180c890)), (0x543296102586a30791ab61a7b982a7b7b8a36745b725113035620, (packedPaletteRows 19 0x27002308094804a1025041280912402910445026140109008424410a1808ca4045082244111208884))] [color 0x47228b6951805761975438640ab853676582707130342423510, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x621a84294059768338157369750756859b5640b130214412830, exclude, color 0x97347286b51829359ab26297ab59a508346751a013161604320, exclude, exclude, exclude, exclude, color 0x41321bab07893a9b7485279a07a232679741b09550341412350, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x6417b8209398206aa821713a27274a6b798357465a03114643820, (packedPaletteRows 17 0x9c006c0255082e809324098a0444082109305098212a9015420a94054602a2415108a850)) [(0xb2842166ab839a40579b2a1852753840418347569505163631b20, (packedPaletteRows 21 0x17a00bc205e010a8107402491024841e410310868503c22220855012a6401b101d480ea1074603a241d108e850)), (0x7654613a270489239284b5b2872178581b434756b805163361420, (packedPaletteRows 20 0xac403e012a900d42009204c480218130a0a84854222a1092c80a6204b01254814a10a4a04a24251094850))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x597b178258a3b2498a93041a1247418337645ba025197305820, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 7,
    reject 7,
    shareMany (0x382b81696412b9407a1b350679a725845679437b0710532325410, (packedPaletteRows 17 0x17a008a80451022840b4108a0245009e4415208188434301a140d08828214b40158094884)) [(0x25497781830026951856aa78396a241456739586b610432324510, (packedPaletteRows 16 0x9d000c882a421320878a03c482a220f10878813422221095012b6805b202d8096884))] [exclude, exclude, exclude, exclude, exclude, reject 7, exclude, exclude, color 0x658142532140867795a6a69347199375a685789010324243510, reject 7, reject 7, exclude, exclude, exclude, reject 7, reject 7, exclude, exclude, reject 7, reject 7, exclude, exclude, color 0x3579a62680598378734a2857965497634a81602140221416350, exclude, reject 7, reject 7, color 0x2718a5139ab364b26a6279b356b15467b974a76010523325410, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x547b31869a810a3b214733b97502a35b775682940620146245130, (packedPaletteRows 13 0x9c0089205c882a21110c098504c22220a0d04276204b04294810910)) [(0x3944b25185197380a396b680a392b859a5a76b450620164245130, (packedPaletteRows 18 0x708174089a024d009a4209208289014420a20510a068483c0485a00ec40b5203a8429280e910))] [exclude, reject 7, exclude, reject 7, exclude, reject 7, exclude, exclude, reject 7, exclude, exclude, exclude, reject 7, reject 7, exclude, exclude, color 0x754061649637598389b78173083ba5b09a82415224115204630, reject 7, reject 7, exclude, exclude, reject 7, reject 7, exclude, exclude, exclude, color 0x84a96a85a250879395277493a96738754756206120146241530, reject 7, reject 7, color 0x279573189264034786680197519b5846a867306510432321450, color 0xa1b765763a810456a8042386726a737b8425918325141042530, exclude, reject 7, exclude, exclude, exclude],
    shareMany (0x26483052b7761b841a54843a90ab435578a357a89811226063740, (packedPaletteRows 11 0x35021a804f240890454422e141708496204b0119480a940)) [(0x234731525046b87ab863497b40864b76758a98350810212165340, (packedPaletteRows 18 0xb08074803a0255009e441321018904c440620570a058444c142a0254d00b6205301254812940)), (0x2b453062788514761674349630639849750379b5a811228059740, (packedPaletteRows 18 0x2f8013804ba805d202e8417410ba045d0122480b22059044c210e0854d00a62053010d4814940))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x5944612a076b8b896a6587071a5989b3a739408210542245310, exclude, exclude, exclude, exclude, color 0x46283635058b7a5713796509748637491b94808210212149350, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x255314370692567b59397b092673b7a4ab97608410212163450, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 7,
    shareMany (0x9178605752423a86685242a49ba6948589a34657b417113037520, (packedPaletteRows 10 0x270803420290804502a210f088b6401b102d8084a40)) [(0x3426408b819731ba19a735687027ba686507a684a913542045310, (packedPaletteRows 19 0x5e202e9009420692034880a411314028844c302e141709028445c21260a130422640131015808ea40)), (0xa1569065b24237808b2472a48997a24748a34756b815163031520, (packedPaletteRows 11 0x36802b080f8041a040d011a441310858504c220d880ea40))] [exclude, exclude, exclude, exclude, color 0x158350164246378087a4b6879ab673b7a84657a232115052430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x516683945732908a87438730a3927a09a74564a215162061530, exclude, color 0x91654562a3b2a098b5098b4ab238854743756b3216113046520, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 7,
    shareMany (0x214a36793685091a723515a247498a70735b89366814228504310, (packedPaletteRows 16 0x9c400d022e804f22088a05c40a218130a098484c212e084b012b6805b202d8816c04)) [(0x2644952139a630177a586b0a58813ba07545b3943816223704610, (packedPaletteRows 16 0x9c80561022810d402a92024821e241311098840c282e1211088b8282c1091a012c80))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x7413a6a8565084758a711494a7230276b18378b265213302540, color 0x760834623285761654579a039b78b9074829395141542203160, color 0x2457581366938a139432a748341947956547998016228705610, color 0x1987538a279859546158a606259a34672a46106470312123450, color 0x2546734a4089682ab9082a7b3971679896ab358113224703610, exclude, exclude, exclude, exclude, exclude],
    reject 7,
    shareMany (0x51672188b4789032928a5420b965a79630735467ba65113304820, (packedPaletteRows 12 0x4c080d08068215408691024842a410f14028844c282a1111084)) [(0x652975842a8b40a692ab71a0b289ab4150336457b416175701620, (packedPaletteRows 13 0xf9008c204d080e804524029044c480e20490a0484824210e0847012))] [exclude, reject 7, color 0x2748a63938b2396642874a91219a2bb4354768a017183601720, exclude, exclude, exclude, reject 7, reject 7, exclude, exclude, color 0x92787a8475a8692a328b24a6b1652a603564746014175051820, reject 7, reject 7, exclude, exclude, reject 7, reject 7, exclude, exclude, exclude, reject 7, reject 7, color 0x162841a4825b7a5728758932026374b537564570301a6463120, color 0xb2614a352896061829139082792548a63674589053114453620, exclude, reject 7, exclude, exclude, exclude],
    shareMany (0x94b47b5260826731a319858670186a965b3372b40710542245310, (packedPaletteRows 13 0x13a008c204e01128415220b9085c8222280f120188454280a1111042)) [(0xa474985260826931b31a958670196b865b33a2b40b10542245310, (packedPaletteRows 16 0x7d004e402b1015840ac02451012840f24079103c8226220310898815c280a1111042)), (0x6a13243495b2968136ba85867082a960ab398ba47b15242405310, (packedPaletteRows 9 0xd804aa400501064403208b86024282e0a0b012))] [exclude, exclude, exclude, color 0x47023956463812a1a67858670a67137982a749a214553304210, exclude, color 0x6482178372439063645b76592b4858947b984a9013112027360, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 7,
    shareMany (0x624375408b7593a983b1856270567b497863b649b411224081350, (packedPaletteRows 12 0x6c204e010a8407402a9103c481e20550a058440421220843012)) [(0x2a43563068457917826b926a50987ba8763358177a112240431b0, (packedPaletteRows 18 0x13400b900bc0855102a84174109a0455012a805721049042c4816211709008425c141a0847012))] [exclude, reject 7, exclude, exclude, exclude, exclude, reject 7, reject 7, exclude, exclude, color 0x968452012457638765b537027984569873986a7411232039140, reject 7, reject 7, exclude, exclude, reject 7, reject 7, exclude, exclude, exclude, exclude, reject 7, reject 7, exclude, exclude, exclude, reject 7, exclude, exclude],
    shareMany (0x2646903aa4578958a741539470395a8874bb726a7813116063250, (packedPaletteRows 13 0x5a002c4016100b008d408ba012482162413102585004212e0857012)) [(0x26063b581397868a9735473920738ba4709956a8a815121205630, (packedPaletteRows 9 0x17880ba4035081280970c0b8505c241e1109084)), (0x20b65345156a897a56883b9720938ba4796689baa813121203650, (packedPaletteRows 7 0x5e801e840140479102c4416210f0a0))] [exclude, reject 7, exclude, exclude, exclude, exclude, reject 7, reject 7, exclude, exclude, exclude, reject 7, reject 7, exclude, color 0x2478638340a299a86757416a9134162bb378978019273601240, reject 7, reject 7, exclude, exclude, exclude, exclude, reject 7, reject 7, exclude, exclude, exclude, reject 7, exclude, exclude],
    color 0x83951642467258730a198330479a7589a92a54560a10216614230,
    reject 7,
    color 0x257a84a17526a5898963a13298963246480345761307115064720,
    color 0x5768442378231a951238961920489a6128534567a90714a067320,
    color 0x52a78876353140a6a9624023a4787494608683959415221105670,
    color 0x75865213274a18099628a6a94282a96149834657a907135057120,
    reject 7,
    reject 7,
    color 0x7623693915a417088912423784095897308a74654a15226065130,
    color 0x78325890973a1478a284392a7540465546a45a986113121025370,
    color 0x952653124848679a179861a392798a3863034756a704115053420,
    reject 7,
    reject 7,
    color 0x6028431597a469587938181362a089425a6346759a17234502710,
    color 0x71a2867635382549948125928a289a4540743567a103116607320,
    reject 7,
    reject 7,
    color 0x9a3542387653976075a89210973aa789468255460610214412530,
    color 0x8a23418743172968a782562573a0516a996367549505141403820,
    color 0x82049a8563359871a7128216a47065467497a6484913225506310,
    color 0x62258497a3538970978a2841621472941a835647a700165651320,
    reject 7,
    reject 7,
    color 0x58297a3192564aa745663971508a56934671297a0640312123450,
    color 0x6a2319477239a5a2796194a5204952a5710357468504163631720,
    color 0x4856a262a074185939714637a4809a48556837a90510132236140,
    color 0x69033424719236187a1895876027965860358974a815242405310,
    reject 7,
    color 0x63492515782a038a6979287401591840a7834756a713265064310,
    color 0x42367958041792839a4235a0765928a67a0a65897814131035420,
    color 0xa74920347283a556739981456025a6834078379a6a18212914350,
    color 0x890726a374961026497537284a38749964845689a813151053670]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify642_772 : Classical.choose (branch_form_goal 1 3 [52, 76, 642, 772]) :=
  from_hybrid_multiple_tree 1 3 [52, 76, 642, 772] treecertify642_772 (by decide +kernel)

private def treecertify642_776 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    reject 1,
    reject 1,
    reject 1,
    reject 3,
    shareMany (0x14b9637872589164b589a847ba90603675821b73a934521013540, (packedPaletteRows 20 0x5c2025080a8053204088214409e140108428095310298094a4065081a8129220a9042448114808a210502)) [(0x1244793a58768a41879533a96240a02586761b98b961231302540, (packedPaletteRows 25 0xb8800a02248802408f14088904c4116180f05078211c04ad8816c1056022a901d4216a04b46052242d109685082a0394828a094502))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x984076a511657256384a72830b75084631586a6221431304520, reject 3, reject 3, reject 3, reject 3, reject 3, reject 3, color 0x2b38895a7609b47ab603a962857a063868a5716132115503420, exclude, exclude, exclude, exclude, color 0x7a99453251a807b4758980a49202576881957b1341231302540, exclude, exclude, exclude, exclude, color 0x1274356395648918973643920b0256879a17868782531102540, exclude, exclude, reject 3, reject 3, reject 3, reject 3, reject 3, reject 3, reject 3, reject 3, reject 3, color 0xba15326671ba8538b9382764080286757689aa9972331012540, exclude, exclude, exclude, exclude, exclude, reject 3, reject 3],
    shareMany (0xa6118b359254891a495ab7b6203a70537682b7698644321203540, (packedPaletteRows 26 0x2b40138807c0856011a840d4080a0204812e281710458604c2226108f05058213b10254810a1075021a4425208a884b428415024a40a502)) [(0x81653273ba74a6086948742793376054863a85b69151221045870, (packedPaletteRows 23 0x5e200aa0034401a0114482a20570a0b8440421120256d00b6024a902d4212a0494885a41251812884a2a019482ca086502)), (0x3216a5741448579a784a6b628097b0568378b617ab31521023540, (packedPaletteRows 23 0x17000f40054209a0415009a481721058905c4402209308808422414258084a1095024a502118128846428495028a416502))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x297675ab15a63923ba39710ab90458674127b6b144512204530, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x76115023945b896746523478b0b5836789089715a824321013940, (packedPaletteRows 25 0x138806a0835021a804521058601404a9a014c40a6085301254814a105502525029221290444605224191094850a2a0514428a094502)) [(0x2688ab740491a76532919258704565679a87954aa511324028310, (packedPaletteRows 26 0x2f20175006a083500ae2807120b8885c412e20530c008421b400d8816c1036025a902d420ca0434a01a412d1812890b4425a140ca806504))] [exclude, exclude, exclude, reject 11, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 11, reject 11, reject 11, reject 11, reject 11, reject 11, exclude, exclude, reject 11, color 0x1275396838418398479675274642360769a74a5052151042380, exclude, color 0x16a83078692174a465249a6505754930a798358322461013720, color 0x381166a45273409a9b29a75456796b5a9a38154022714016320, exclude, exclude, exclude, exclude, exclude, exclude, reject 11, reject 11, reject 11, reject 11, reject 11, reject 11, reject 11, reject 11, reject 11, exclude, exclude, exclude, reject 11, exclude, exclude, reject 11, reject 11],
    shareMany (0x412265836371399847bba570863ba056847a76828741521025430, (packedPaletteRows 27 0x5e0426840340229105c842e221510268503422021097050a8215c04a58212c04b5204a84254092940a4885a410d1212884a42819480ca214504)) [(0x182355a3799687276854769230a910357686a918b844221103540, (packedPaletteRows 24 0x1c80260422810140409022c5016204f088b6805b042d808aa40b5085a81292814910a4825a24251096850b29059442ca086502))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x1875432997814628ba632099b103675821a67ab456321073540, exclude, exclude, color 0x7395381420174854739a2607317b4b8024385ab662151052870, exclude, color 0x25134a34b7892465067849596269870389763b7105142263150, exclude, exclude, exclude, exclude, color 0x32ab5497890a36b942b980a81505683a981b56114a321025340, exclude, exclude, exclude, color 0x155348367026986479670347a4a9482039a8594211251053860, exclude, color 0x635722a4198a865434987607630573688a97298154121203540, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x43618a52986a59415a42782953a0975034786786b116321203450, (packedPaletteRows 21 0x98803a04050102409510478213c04ad9016c40b6085b01294816a1075023a501d2216904b4605a2425108e850)) [(0x165279bb934895a1a798532865705a80348768797623421103450, (packedPaletteRows 25 0x39004c205d201a880d4206a0405010a440120448a04c412e18150a0b8485c222e108701246025284294094940b4885a41091212884))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 6, reject 6, reject 6, reject 6, reject 6, reject 6, exclude, exclude, exclude, color 0x401a8892537801665749a725456772956895616323141402830, exclude, exclude, exclude, exclude, exclude, exclude, color 0x724926618451a795769a9a87083b036785a6218351321023540, color 0x9514672577235688a614a859069a036784a978a342312014350, exclude, reject 6, reject 6, reject 6, reject 6, reject 6, reject 6, reject 6, reject 6, reject 6, exclude, exclude, exclude, exclude, exclude, exclude, reject 6, reject 6],
    shareMany (0x47553972a936274b6a4b319b6a70b640186a46958232152051370, (packedPaletteRows 21 0x98104c023d0806820f40859104c4806220108438214320218810c109508428121281091084604224291090850)) [(0x84a53019622b86433146a14679506b4a98bb93a87252112085360, (packedPaletteRows 21 0xba003a102500aa409710298604c28261105042b8093b201d8814c10b5203a840d408e94074602a241d1096850))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x23b531586285764a84974167546b718a678b397042132031850, exclude, exclude, color 0x1a453475902763463417817098b6798b9268526352112085430, exclude, exclude, exclude, exclude, exclude, color 0x2715396488479ba485379652096aa6808562a45132151073890, exclude, color 0x581378972324690634584a158a961a742647949002152531780, exclude, color 0x61735a25316847b416328690784bb4789235449002135572160, exclude, exclude, exclude, exclude, color 0xa9539127467a88547375864a047902863a89268132151052370, color 0x230178516945865897897532058934769a476a7406321213450, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x13b5389962428630a64b80473974565780b29675b812112045630, (packedPaletteRows 21 0x74203a0454882a241110298503c22261089042a6405310158094a407508528129280a904a4605224291094850)) [(0x24653b435b08a692a941691874759698750826b51a32112085630, (packedPaletteRows 23 0x5e401290094084a022500aa441321008a054482e20870c038501c22020a13012b6403b100d4816a1075023a5011208e890))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x346b1a59b547093197ba7a89a40258767236b6a212513302540, exclude, exclude, exclude, exclude, exclude, exclude, color 0x59734a2687806351647332749a47436a6254881012115502670, exclude, exclude, color 0xb15376572a398278b9a256b89a698ba03456748002173635120, exclude, exclude, exclude, exclude, color 0x4753b682587091b4836a804786054637a653b9b212112045380, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x94b533526aa2760374901378498956758a0b29451a12112075630, (packedPaletteRows 21 0x9c009d004e01128109404a92034412e2051088a8285410ae024cc8086205b042d8090a0484882241211808890)) [(0x189533867272b6102489a57034b19063874a7b984b62151053620, (packedPaletteRows 18 0x1740114408a04550096441321098881c40ae111504256084b01294210940a4885224111084850)), (0x618533a85b4936027490147938b7a9458b6298a5ab62112045630, (packedPaletteRows 13 0x540299023c2802121108848214a901d420e94014883a4109180e884))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x13265536b0954689b4480975b843b90876432a4212113802650, exclude, exclude, exclude, color 0x82b72563416894563984ba5a981a360b9742664013142023180, exclude, exclude, exclude, color 0xa155316496a87843497682074a0237482879597362151052360, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x67539b72924b670a4397053b5a0548364259b3a162112045670, exclude, color 0x68342a24968b389aa1b648094b053786ba9251b515112205340, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x1738992574360826379480632ba93045786b86976b14121204530, (packedPaletteRows 23 0x2e201e811740289104c4426209710258602c282a1109012a640530415808aa4095084a8129221490474605224291094850)) [(0x3a14a27594941662397b2564a089b056783176a97635221015340, (packedPaletteRows 26 0x2f0215420ba0845022a809324049105c842e2201104884404212e0a17012864043042d8090a40850852811d221090484604224251090850)), (0x647531528502848349a79168039a6348709a9475b162112035460, (packedPaletteRows 20 0x2a402c8106240f110a8813c242a085501276405b042d8094a409508528129220a904b4605a242d1092850))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x4355316472b2a7096947a97680a8307183482945b912152053460, (packedPaletteRows 13 0xd4203a081d00964413210189034281e111104266805b20214094904)) [(0x9410485732620645b9518187a46baa7589b723955b32112307940, (packedPaletteRows 20 0x9d0046402710158044a1025022a80972200908048122281712088811c280e11070846640428119208e884)), (0x742599a6189a702b3178a806432b70458766ab97b611432304510, (packedPaletteRows 15 0x2e8022820940859202c880e2413110988214221a085101226402b01254094904))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x54a0416875916a46754998776a3207568235aa9232181302540, exclude, color 0x91763b54680793947b530898620458672a3b67b411532205410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x419965743885610aa348b2378904ba40576723b66822531012540, (packedPaletteRows 15 0xf0006810340299204c8826408b12078215b40258816c1015201a841d2814910)) [(0x18653294954517a07a45bb2760a9ab40283697b43471261062850, (packedPaletteRows 14 0x2380178108a8045202288114208a012c842e22130a098441a900d4210940)), (0x7245332ab74a8793894b619567406ba0384968baa811252051370, (packedPaletteRows 16 0x5d00151006820540859101c4802208710288505c2412084301256085290194204940))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x9a8044253630785215a97269479a64878736a5a111223304890, exclude, exclude, exclude, color 0x371842b938a0162b8756034a91460576a872bba425131605240, exclude, exclude, exclude, exclude, color 0x5321431986a80a698b4a9b0638b30567b461569215242045130, exclude, exclude, exclude, exclude, exclude, color 0x2a04b7974397658a25894817250983846b34985511223301b70, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2b55398a4789260ba3468648ba76a061749197453411252051980, (packedPaletteRows 15 0x5f000b2011440ba105d022e809740259104c48121101084680943400d4806a04)) [(0xa14972980382a316491a75687072a35760965374b615242045310, (packedPaletteRows 17 0x15a008c201e0106811324049104c841a20510c0882143402d8816c0435205a81252816904))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x28953b843661724154a7a83729473608ab6859a011252053b10, exclude, exclude, color 0x908573265a314564a97a6406348590a747892b4211323207510, exclude, exclude, color 0x842534337179620714a5a58632b86874ba847650112520b8410, color 0x1692a727545a7b2541a6160b39037568ab5679b344312013540, exclude, color 0x48553793684677a48b938b062806173417635b2211252051780, color 0x712358664243609984a3307488a5a928a795649011275571230, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x6145325a4b3786924367296450a690957b3b394a8a11221075360, (packedPaletteRows 15 0x3e040680532200882242202109704278094340218208c04b5083a81212210904)) [(0xb7653924653a80294b384265074b705873413749a711221085360, (packedPaletteRows 17 0x17a009c8046042f008f4201a014c5026208d0a06844440499a010c04a5084a81292214904)), (0x935a2149b748656287957698a08a60347687b2932a13421103450, (packedPaletteRows 18 0x2700874800a0254902a440b21009020c40ae140b090b8445c211e084cc1025085a8121220c904))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x8120497a67586b9512107543b575468b463785b232113304620, exclude, exclude, exclude, exclude, exclude, exclude, color 0x21553498a62837842686794974493670a467537011251059280, color 0x798045763458946536158705698907642b479a1123112203450, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x628539a324b49678864ba1957460a1903874b3287b12152051360, (packedPaletteRows 12 0x5d005c9016441112098811c300e1401084b8282b040d480ea10)) [(0xab453913624196b0274696b570a28a5038476a341952171075320, (packedPaletteRows 16 0xad0056102e90174208a045d012e804914098884c408e14110882640431021820ea10)), (0x48753143622916087a4399257604b950384a69386152171075320, (packedPaletteRows 14 0x2380115008a104502264215102b8445410aa0256c80b6205b04254814a10))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x89553069a4a2693384a541750148a3802738972612152041360, exclude, exclude, exclude, exclude, exclude, exclude, color 0x34a4962b51807568b5a452164896938ab283aa9012143302b50, exclude, exclude, exclude, exclude, exclude, exclude, color 0x46536b372b2469a9543b57460a7903842973b7b112152051360, exclude, color 0xba536b3266748a748b185674091a0387783a987212152051360, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x84993a70231b2a983ab8156870716ba573928b346712542045310, (packedPaletteRows 13 0x9c008c0225082e808324099104c842a2041084b6202b0119480ca04)) [(0x41753342a98b2605a6457658077ab0637949b843b912112063450, (packedPaletteRows 14 0x1740058808c204510068415220a890443026084d01286401310218096a40)), (0xa6753759b224960a31467b87038b50538464a9b51212112035a70, (packedPaletteRows 18 0x1b8015a009c4056011a820d4084a015c841e28130a09848442226108504248092310194810a04))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x6b753357a22467313498a86895458760268a4a8012112045730, exclude, exclude, exclude, exclude, exclude, exclude, color 0x21753a492a45687864756378079a6483389249a012112063570, exclude, exclude, color 0xb25934089138ab29ab8156870714a70b8ba94a2412652054310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x17824b23a9a4615694b46378209b80358766a18b8753521103540, (packedPaletteRows 16 0x2d003d201e880f4207a0405011e8055240291004812e208d10248485414259016a04)) [(0x2438705591165779b82b624380a743586706a2879b41321063540, (packedPaletteRows 14 0xb4009420ba085c44161417090a8445c1406085701216404301294214a04)), (0x2795345382a480b64379a860528190537946a8b41b12161065320, (packedPaletteRows 17 0xfc007a803d102e840f4107a043d00aa481722099085c480e18170a098284c0499420ea04))] [exclude, exclude, exclude, color 0x6294351848a63463a9587607820b3a87ab674ba121542705310, exclude, exclude, exclude, exclude, color 0x63749a98596707a139032867a54628a02154985112334042160, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x52383811ab960a54a4b634ba0278b620576789136124531702540, (packedPaletteRows 13 0x138404c084d100a80532408910544826180308898283c10a59012c10)) [(0x15849a2371a507847986a23a0486642075686317b621531302540, (packedPaletteRows 16 0x9c802d082a480922098a03c4826221310498811c282a0845012b6805b202d8816c10))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x691532aa4247693a6478185746072986438a989031252051370, exclude, color 0xa17542a6b84367128467b275a74a650436b94b1031221035670, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0xb21693578420683764b9641b78761a74394b894032152501360, exclude, exclude, exclude, color 0x7150b34289476138a47b2857460ab7903268919632151052340, color 0x728498386057b1454a799a053725b95225a98a1142131308470, color 0xa7501435b29367a764a267540b9745906a2489b123113065270, exclude, exclude, exclude, color 0x185703b491682864ba3a57960a4963049a67bb6223151053280, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x802b9b5194459718278453627078a53b086637b8a743221103540, (packedPaletteRows 13 0x3880b9102c81262413110988234408e120308868215340298814c04)) [(0x2b354521953846708a4976908578a061784a719b9713223061450, (packedPaletteRows 18 0x2f8009900ba805d202e88174206a085d022e808b22048811c3006110704268091b2011880cc04)), (0x1735458364091675a24b785094b686897a02a6839b23121023750, (packedPaletteRows 12 0x7e000e402e810f402591024411220550a0b8441c21119006c04))] [exclude, exclude, exclude, exclude, exclude, exclude, color 0x623519434681765ba45287a85747b609a724b7b023121083450, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x8325491345a799645867258a5647168078a492a013223071450, exclude, exclude, color 0x6054321431879273965687091a8790657a134b8a25841405320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xb1973855684ab18764967359b09630548672b76aa131421205430, (packedPaletteRows 9 0x178040a020d0082408712028812c220a0248c04)) [(0x658a4373211657b47698a362409ba05a39629a877141521203540, (packedPaletteRows 14 0x168401404a910448402409712088885c2822120708818213b40219010c04)), (0x748026589316473a782b27a35069ba40b7651b869131421205430, (packedPaletteRows 14 0x2f02158044a105d042a208510218604424221111084b8282b40218210c04))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x3684142609bb3a24752098697a54a687156a3a7025931135420, exclude, exclude, exclude, exclude, exclude, color 0x24715931857299a284a824760a03586743a1989663541103520, exclude, exclude, color 0x3a8a64472817362a2580796576945708619a318021531935420, color 0x7108b421657a587b2a8b34097ab507a84928768331521204530, color 0x750b21316473462a6275380a95540a769158aba831421205430, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x40ab9a2358b6758a596b4134867086260597a3292814132301540, (packedPaletteRows 15 0x4e401308174405a1054882a421520498a00c441e20570c0385034212e0a17042)) [(0xb75306324997264a6a4971947860a6b38a08b7354a12152051360, (packedPaletteRows 12 0x5d005e400b1017840bc083d0222805324059100c440e1091042)), (0x72584273496954878a9361346980b6a0765985a7a611232301540, (packedPaletteRows 10 0x1740054402a042c8802408912018485c221a0843012))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x4753b1083194687854799567420694862b938a1322151052370, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x97473591342863b7a3649587606820b59688b294b411542205310, (packedPaletteRows 12 0x2c203d081e81014047a01548802409512038821c408618030a0)) [(0xb239473a487362b11a7895867095b0876536b2848611542405310, (packedPaletteRows 14 0x2f4015880bc0215200a8101404391004811224150c0a84854222a108f042)), (0x42b3925184a682b3834a9586706b2059a363a8947b11542605310, (packedPaletteRows 11 0x26402b08014042a015c882e420120498880c30061415050))] [color 0x870543a129348697968247650536a6097848a69211323205410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0xa2b7451347826634895867086205b7a8b73a448311542a05310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa86b346432587615a87b873a1079b0637589ab462711524403510, (packedPaletteRows 13 0x15880ac025d042281014048a01348802408710248445c14260853012)) [(0x807a45214a5867b769226937806833750869634aa211524403510, (packedPaletteRows 10 0xf00974203a025c880a421712018500c24260845012)), (0x806a45294a587616792a73261078336508727348b211524403510, (packedPaletteRows 11 0x46200f00934803902544426181309098444c212a0a15012))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x37456a180578685b7a2a38b90a477ba5b85476b011324243510, exclude, exclude, color 0x804517b4a61238b75947820a9873b0a91847a9b322341105320, exclude, exclude, exclude, color 0x3a4629b7576276a4780943554a463a5996b4215013121203670, exclude, exclude, exclude, exclude, exclude, exclude, color 0x23a39824761b46255938a6019b0469736a18ba6855421103450, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x74a81260837b46589a4b92187039526540863ba49417213032670, (packedPaletteRows 11 0x56802f02174104a042c882a421520418900c40ae1211042)) [(0x64b3a290386a478a9b419287609b52754087389b5b16213032460, (packedPaletteRows 11 0x5640228409402b9200c842e4083110a8825440a61103012)), (0x245378661687049a4280526a9389aa9385035498ba11221035460, (packedPaletteRows 12 0x7c803d40128093220a9023c481e220f104788134281a1103042))] [exclude, exclude, color 0x467882a03854725a7452406375a74658536979a111223036810, color 0x4685287135a463895452439707a5924aa36989a011281032650, exclude, exclude, exclude, color 0x9b654756a18249a7786b930a86043768392ba8a523421013450, exclude, exclude, exclude, exclude, color 0xb58358043582a9b4489a2603b519640764ab5a2916223036180, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x19275a59b814289728953603590376488164bb6641321023450, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x9253348a178640894736a57093a36024897b78927612151052830, (packedPaletteRows 12 0x5d0026200a900d410ba012c881a2217102484824222e084d012)) [(0x89537a23178640354a7ba2708967406a83b2b8354b12151052370, (packedPaletteRows 11 0x2e802690134206a044d01268057210b88854301a1117050)), (0x2353784b164790a54360a86423ba34b680a926856812151052930, (packedPaletteRows 10 0x1740058049a0154881e240f11078823c40a21411088))] [exclude, exclude, exclude, color 0x73830684875696975412647509b79468a2439b4212113032870, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x876996335281856a271a809a925a689734765b1023113057620, color 0x477516883b4679a834695372039a248323418a5012551602470, exclude, exclude, color 0x32b5624468a4a6371705683a7308347585429ba712112805460, exclude, exclude, exclude, exclude, exclude, color 0x9a4536aa7687289468324908970386752789ab7413121023540, exclude, exclude, exclude, exclude, exclude, exclude],
    color 0x401389652736297088413656074a7a9537680823a914512215340,
    color 0x421599868533540a69a243278a097a60a8649456a613221018530,
    color 0x7255314646a91783674a9a369289732487098345a102151052460,
    color 0x417533642928370496458a15683978a9a81829576a02162071430,
    shareMany (0x634071592b4956a127946ba24730a530867a6b797b93521103540, (packedPaletteRows 16 0x8e000e4023080d8108a8045102284114103a0114882e421120488a01448222203102)) [(0x62458359b1198a46a7985b3a4290b02576896ab88a41231302540, (packedPaletteRows 13 0xda007c800e101b020f4200a022c902e420120478a01c481e2207102))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    color 0x63529786411a983597a582a596546438607a24788101321024350,
    color 0x87a0429635a625879a537491606844506385349a9217212103570,
    color 0x2930a5189485944627a67249807a635086787a63a613521103540,
    color 0x28304854796107487652a9a26735571364895a94a913221103870,
    color 0x4a553818626147933946729864a01692384973857a02151052360,
    color 0x439531685272469017436718939536a87542a485a802112075630,
    color 0x2345395a866197327457586a308a4071869428a99612152078130,
    color 0x657059a8241965a398728675a0781430876126749a34321104350,
    color 0x492315a5878647326347a3106849a697196784a52902152501730,
    color 0x247654381915809a96782907647a303586761278a831521203540,
    color 0x31246155734a85099489846a0387a0567847a962a923121027530,
    shareMany (0x82a2153694b7817569243972a0968540867a879bb734521104530, (packedPaletteRows 5 0x39006c404604028085402)) [(0x129745832564917b92883a6b90a76043867961826853421103450, (packedPaletteRows 4 0xbc405e012e8401404))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    color 0x93873424a5016973794a625730985a7a645905466816221015430,
    color 0x755331729642a7086348a0846971a946840926358412152059370,
    color 0x9204714386457892a578923896705860a54693a55712131306420,
    color 0x46536153520236a8a84978730479a9a48062a8958912112045630,
    color 0x82a46985737a902165435087642690341a84a1899613252503170,
    color 0x7853617a4267a03948625360848690248379543a4912151052760,
    color 0x32a94751154796276a556928a06a9046837916877881421023450,
    color 0x12a8459165897a246977a925609a8036784476188731321023450,
    color 0x0552a82349294a566a9784318670972879a763898714132301540,
    color 0x08a22a4431372968734895876059265a097963a48411542705310,
    color 0x0993254a4158766a792328a690473563087823477811524603510,
    color 0x8759239a0428694167895078316577a604534576a611232305410,
    color 0x84637329071594a348528675039a849580a524897512161062430,
    color 0x68062359297546514a793467807a4a45780439818213212013560,
    color 0x960a452a7528133658767823404388453202954aa817161069570]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify642_776 : Classical.choose (branch_form_goal 1 3 [52, 76, 642, 776]) :=
  from_hybrid_multiple_tree 1 3 [52, 76, 642, 776] treecertify642_776 (by decide +kernel)

private def treecertify642_784 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    reject 1,
    reject 1,
    reject 1,
    reject 3,
    reject 3,
    shareSome 0x49332594716758091798ba8bb8674056728216398b21513032540 (packedPaletteRows 27 0x26801308098109a044d010e410b120b884343002108d050a809534029880cc04a5205281292812904a46052211d0a085404290514228a094502) [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x4a1972635857804845a27263817a63508765a09104321213540, exclude, exclude, color 0x30489173a467a2869b83b5956498a3507693aab210512265340, color 0x3619b045752376881918042679759480a719686242513034520, exclude, color 0x8766724b301398649b689b532891248a09546a9103271172430, color 0xb68a4517213209824b854a58b53a1a8b3564757002173346120, exclude, exclude, color 0x74831b3926078879166392687404568719628a9514512204530, reject 3, exclude, reject 3, reject 3, reject 3, exclude, exclude, reject 3, reject 3, color 0x24831a79834b0b817949a37a4805678212a787a512513032540, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 11,
    shareMany (0x7a9826b8461ab55193a23498b769298641b354760400137376120, (packedPaletteRows 23 0x3e800708155002a0855022a80954025910448212140908828285b4009480aa0454a00a410d120a884a428114820a110502)) [(0x76a45a9b862394b86751b92852819915b64345670400173731620, (packedPaletteRows 23 0x3e200b08034103a01149012440920828a054482a2115104a8815c28221094c1016021a902120848908428414804a116502))] [exclude, color 0x526849aab132668a2542598b364209b43457678100153934120, exclude, reject 11, exclude, exclude, exclude, exclude, exclude, reject 11, reject 11, reject 11, reject 11, exclude, color 0x54902918736b54a7951856723679346708b6987103412123450, reject 11, exclude, exclude, exclude, color 0xa82265731739017a9694a4a36705674891827b8351412024530, exclude, exclude, exclude, exclude, exclude, exclude, reject 11, reject 11, reject 11, reject 11, reject 11, reject 11, reject 11, reject 11, reject 11, exclude, exclude, exclude, reject 11, exclude, exclude, reject 11, reject 11],
    shareMany (0x132a6954892784a56198a597608a267046873798ba43112023450, (packedPaletteRows 23 0x1f000720038105a081d022a409310808822428021085042b6405b102d8216c0465205a812d2816904b4605a240d1096850)) [(0xa38154b819945872569a7697502a6530347867b8b713412203450, (packedPaletteRows 21 0x15a00ac4056101b02158040a020c880240931404890144222141108868284c109a024c940b482123005120c884))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 6, reject 6, reject 6, reject 6, reject 6, exclude, exclude, exclude, exclude, exclude, exclude, color 0xa56679482438065891a7507275830248763a671112413302450, exclude, color 0x3472598189603a5672620971975404386771886524321104350, exclude, exclude, exclude, exclude, reject 6, reject 6, reject 6, reject 6, reject 6, reject 6, reject 6, reject 6, reject 6, exclude, exclude, exclude, exclude, exclude, exclude, reject 6, reject 6],
    shareMany (0x507b2642688193201243b98374a5789739a347564910165657120, (packedPaletteRows 17 0xba00aa0444902a4117204689054420a120508888214c04a98814c10a52052500d1094850)) [(0x5780a16672216893b1684495a08a73bab98347569402143357120, (packedPaletteRows 16 0x5d0016101700974207a085c882e240d08868421320218214a40b5021a301d120e884)), (0xab18654489927b106a782053782859a17a5357467b02134435120, (packedPaletteRows 21 0x159009c2056042e900d420ba0815022e8053240890234481a140908898284c10a59004c4036083290194090884))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x85364279812861698242b3579b36963b34576ab010147743120, color 0x5140163a2a9854b6a8b5b85902b658427693a9b802413312450, exclude, exclude, color 0x12853976523b489452647989674b476034765a5012153037120, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x1b8a5749826ba265aba49589a28365303547678010147469120, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x20189544761375909827a65382b7976931535647a820184436120, (packedPaletteRows 17 0x58800a025c82162409088b6405310298214c04a5203281292814904b4605a242d1094850)) [(0x671541783002a83929b8ab94269654b895635647a820173345120, (packedPaletteRows 19 0x370017400f4807a105d040a440314018900c41221211088b8285c04858802c0425205281152096884)), (0x458851a63092648b7926a2b19aba401769834756a620135351820, (packedPaletteRows 20 0x4c804e1013020980499203c882e4107102785014241a111304238095b041d808ea40948212300d120e850))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x7164283972108a3b8972684a9a6849a1356479a020173346120, exclude, exclude, exclude, color 0x23668959779a6a8234b425845653094a85a497a010326425310, exclude, exclude, exclude, exclude, color 0xa2835772a357894b974314086465138b8b3a79b012125501340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x80195736a81274804ab2453aa6849569b1434657b720138356120, (packedPaletteRows 18 0x2740154080a024c9026440f10878821424299016c40b6084b0109480ca0494a01230291092850)) [(0x162b428759937260a6b471288ba93590716347560650143341520, (packedPaletteRows 22 0x2f400d4089920448216408510838813c281e111305098215320298814c10a6024a810d2810904a4605224291094850))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x8214539065973b846184670a98625286097b673142313012540, exclude, exclude, color 0x418877327910a86ab3694a2264a8a96135647b6020138347120, exclude, exclude, exclude, color 0x951a4283026944b6167933865205486769b787b830512215430, exclude, exclude, exclude, color 0x75364a2b7297348616804a23b5856b4a34765b9012113085720, exclude, exclude, exclude, exclude, color 0x1a9527725382a598bab91805829b0378648b7ab434312014350, exclude, exclude, color 0x128543748263a755ba86b9b7626b508336547a7012114408320, color 0xa96394274142682a72a3842a691839a036754b6010176783120, color 0x4519568379806875718956459703768491726a2234312014350, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xb21a684579137247b98056486a5737958b0345679a02143365120, (packedPaletteRows 16 0x2e0046402f1017840bc0815080a81152404910548122210710216023281091810850)) [(0x275671a496849a5983201853b2a93a31480346579602176371420, (packedPaletteRows 23 0x16101e8417408aa02349016440d20858900c422218090a0b8444410ad9010c1056025a902d4090904b4604a24251096850)), (0x79ba68945a1392214b904685b25a3685b10345675a02143368120, (packedPaletteRows 22 0x1f800fa007c803e2007080f8049a084d02268093402a92054882a409110838815c222d9016c10860242810520848c0))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0xa47b495230529775a869a586853908367492486360812213450, exclude, color 0x5790268865b899841271aa25931a37b034576b1203165673820, exclude, exclude, color 0x62a42ab34b40656a18908386490538678b9a698153512103540, exclude, exclude, exclude, color 0x16a4585232730a2647967487ba58387a3476584012141065320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x271698460825a8b7ab37449bb8719173b06345679b32148031620, (packedPaletteRows 15 0x368016880b240691054482220410c0a850042419a00ac8056022a8129208a884)) [(0x9126a73954705842285a68a346718b5098a34567a612134307520, (packedPaletteRows 14 0x1f2013880bc020d08068081240490434811e209708488095b401d9010904)), (0xa532b861629ba7201b47a42397a357103ab345670750146643120, (packedPaletteRows 19 0x464022a00b4205a0214880a41111408890444222209110268443c212e0850c8086024281252090884))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x937835b24aa50946b6a911a497682a70576291b67620513132540, (packedPaletteRows 19 0x4680070207440ba101d020e80512408910348222408b120485024222a0845012768023040d4808940)) [(0x573b8265469407133a4970729aa968568a4147568a13225106430, (packedPaletteRows 19 0x2e800b20138407a043d01264817220b9045c810a2415108a8444c10860256d00b6201304214816940))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0xb076aa929368074253172961693a4a7674ba184314228109730, exclude, color 0x17425a9305369489841a6273a8290576895a168420313172540, exclude, color 0x164328a5a8341ab846259b6486b15076b239a96030521125340, color 0x83675b26723180ab8193a750b5a97809b845692113262057130, color 0x90546815323854a36a271a960a7894a074a6284623118209530, exclude, exclude, color 0x1b9a531576a303475804367269b375b0427596a922141042530, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x428753a195034a761a954869a769359026ab92576124113302540, (packedPaletteRows 17 0xfa002a045d0082480f22079021c40820a1704288094340218810c04b5205a811d280c904)) [(0x245980ba3979b45a87591160b2647630a7553167a743212163540, (packedPaletteRows 14 0xb20058406c0225081e481320899024448221407088a6804290214096904)), (0x6390798425a385b7b79611604b678720856521678a42313102540, (packedPaletteRows 21 0x7500aa201d022a481722049044c50262113104988154302e1405088a8285410a58812c0455205a810d280a904))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x7842a381203576957b4a1b89a6b5b08aa624761465113302450, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x27463156ab308295a8646a37b8794072438834b55810251174260, (packedPaletteRows 15 0x3d081e804d240991034820621031029850542202109101296084b01254094904)) [(0x284a34537590b26758a37b941697b062793b91755810251163240, (packedPaletteRows 21 0x15a008a4045102282114088a024500aa480d220a9045481122409108b88104210e0254d00a6085301194092904)), (0x2a4931538069a2584a9b65487b68a072893364ba4810241173250, (packedPaletteRows 16 0xae004e802f020f408aa022c881e410d14018840c4096141709038093b011d4092904))] [exclude, exclude, exclude, exclude, exclude, exclude, color 0x52443176730a99764289a54a95840657a885662312921105340, color 0x1347385147690296787806549a0625a39a34658a22184063170, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x24737890768528a645ba91a4b7a68540b513838610221154670, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa18b59724b61092a8921642638526497a403465706b0135354120, (packedPaletteRows 14 0x2b40158105a040d012e4811220b9043c8122240710288503c2121900ea40)) [(0xb76430558a642780286471a349a1b628ba6347569512135031720, (packedPaletteRows 12 0x7e005e202f08178107a02248212409510858444b2009880ea40)), (0x5a7b8038622b67847b9434310915467986b347566412135051820, (packedPaletteRows 18 0x2b800ba002c2055402a9015440aa1055042a8113404aa015c820228110a0984213201d8214a40))] [exclude, exclude, exclude, exclude, color 0x712ab053574637805a64b486a6947a9654465ba213127021530, color 0x5988435a133267026b9849768ba319609b46506120241145230, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa59850328742361a674678a0b6743741a80346759612153058120, (packedPaletteRows 13 0x58805a105d02124811208b88414280a110905096404b04258088a04)) [(0xa03128546256872976879810b164965b07337b469813524403510, (packedPaletteRows 13 0x15c00ad0026201f021580419105c820a241110888824440ae1116c04)), (0x8127303b79289a9a853496805b64264758034765a512131064720, (packedPaletteRows 14 0x2f100d8041a043c901e4413120b8605c2812120b088b8421c04998208a04))] [exclude, exclude, exclude, exclude, exclude, color 0x62194480a596b37268a2b40541b77538066788b135321015340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0xb43a821496587571a2a21603b46868532a3499801b524603510, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x34185692839503a7a89141765865a3902767a849b942113702450, (packedPaletteRows 10 0xb100950069042c482a1405088b6805b202d8816c10)) [(0x79b45a1235043568176bab9207347266a07a87968623114042530, (packedPaletteRows 16 0x5c804d402690134209a04350116240b10458815c242e0a15042a8090b40159016c40)), (0xb0192984725a376b3961518760a68b36a5875a828623114402530, (packedPaletteRows 12 0xbe0026201708178100a022c9026410510878812430121106c40))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x245a3711784390a5a1869862768b95267926116035814042350, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x76a9514681365354792847912863598b87426a9023171028530, exclude, color 0x4012533789b238ab42597b4648a975608a971a3120513915240, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x4298351783560b9b7851b50ab8574037b46a4b376129112024350, (packedPaletteRows 12 0x7c4026040a810540289021c482a204f0c09850534025900ec04)) [(0xb05743114256782a869689309368b398056a794b8612524403510, (packedPaletteRows 14 0x2f8017900bc023c881e410720448845440861403090184454109a0244c80)), (0x1048a5253641393a972278a069a17763094b54a99826151706320, (packedPaletteRows 16 0xac805d008e4411208890254412e204b0a0584824142e0857012b6805b20118216c04))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x3427153796578b7982961b08b46198ba5694828012324043510, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x8359b24a74bab36827a5871a8653687018a3b62014221015340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa685b272487892101374993a56526874956356470610138435120, (packedPaletteRows 15 0x56802b20158807c204e042ea00d420b8a05c482e2117104b88114280a1213012)) [(0x56241953a8ab05499287648976b768407658b3727610123321540, (packedPaletteRows 15 0x16800f10154404a083500aa4813220b90454500621070c0384404212a0a11042))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x785165b290927a3276b5540689ab3778364576ba12163304120, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x90a87154323a9587514a816068749b270952a3b78b42113302540, (packedPaletteRows 11 0x4e801f200d408ba0234822a408f12068845c41121817084)) [(0x6195b83a7581027b28b1953479328437890345670b20156643120, (packedPaletteRows 20 0x9d0036401b1009804ba805520068093240790424812e2117104b88154300a1415090a8445421220a11042)), (0x429a7513760246b915b6a80ab729456a70bab3576194112023540, (packedPaletteRows 13 0x78803a401500a6440b20478a03c482a204709038441c21220a11012))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x458319095250978286a168376293865716a4967720314143520, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa62943bb425867856a1728301a3860637583724b9b11524403510, (packedPaletteRows 14 0x2b40158807c0856011a82014046a011488024089108b8605c282e1117084)) [(0x60ba259487587675261398201394ba36089923468711524403510, (packedPaletteRows 11 0x36800b2009880aa025c901e4417204a8821c242a1093042)), (0x60a43524835867b59a19b820143898390b62b94a7911524603510, (packedPaletteRows 9 0x15a006c0854902e4415208a9021c40ae1413050))] [color 0x28069354925867a9281a380167433579a6a7478611524403510, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x80b73a1455876759ab23048ab73ab0587384992211224403510, color 0x791562a4365657b829407b78965364893a5464b013221013570, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x764584209a8356a5894294703796552960813a76b611213032840, (packedPaletteRows 11 0x3e801f200f8046a1024902a440920888814c302a1413042)) [(0x3a9b6a705798b68679525480b5324492607734a61611213032750, (packedPaletteRows 14 0xf08058104c0245082a8215408aa022c9026410920458a044481a2117088)), (0x5343642a827593b87a5785602b85407a638168a49611212074350, (packedPaletteRows 13 0x74203a015c8812408d140689034420220970a0a848542202108f012))] [exclude, exclude, color 0x8643562b2560aa78b9430947a50785461978525711212084630, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2575b0486394a79314b367108a973a74b02426591812a15052430, (packedPaletteRows 12 0xac02351016810d240791044822e281312088845c409a18130a0)) [(0x23a584351409286a859b79269264a76839056a780810154463120, (packedPaletteRows 14 0xb40178103a081d021e8087402a9203c8122210f104b8483c212e0a0b012)), (0x2b9765437325a03a8590658949a82854b9aa7b841812117074320, (packedPaletteRows 16 0x9d005d202e8817420ba085d02228087220490434500e240910868823440961115012))] [exclude, color 0x2637573865970a3245852431753994016bb8108410627421650, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    color 0x354a21a949065374896471187a7a3820728567698620513132540,
    color 0x642a551328a95047984760a648376817308659a78712321103540,
    color 0x67a3814823629a375176995aa2978870694435679502113408620,
    color 0x95175132a727a6806897284639a984680a9346570640135354120,
    color 0x751a3083a78296a46a72824890649962840346574911275053a10,
    color 0x653a749184026459971a648a7a623350867298768113512203540,
    color 0x691082a63554293635439a80a8694450387875a47211212408560,
    color 0x17a69382613507561a7a50984925a043768849679224312804350,
    color 0x652a58679393140a38621279084a9780178964568a13225057130,
    color 0x18a48577262309186253a94506a978371a5346575602148347120,
    color 0x16a7654540032817a9382827398a9971438437563920165564120,
    color 0x1a732962347520383696801a8972a04587648a699654512104530,
    color 0x91536a65741872829566408327849a39410437657802157a34120,
    shareMany (0x5419b6932727b8459a15878510685294376821961a03412603450, (packedPaletteRows 3 0x5e400f1009420)) [(0x957ba1486224079b7198415a98685b7897543567ba02116605420, (packedPaletteRows 5 0x79003c4016100f0207402))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    color 0x47382515700186948947669213a8992634834657a610275532410,
    color 0x85493162a1023759a83a387697a2845087669a817614512204530,
    color 0x157578396221a589a6363a892879aa90817345674a02135607120,
    color 0x755349aa866208793862791753839642a97805460610214415230,
    color 0x16782574a89215a0a398763a98596429a16356478700134436120,
    color 0x87539627966491a03a7482a857654450873a58340210221415360,
    color 0x126743128959a08798a75536739548a739635647a602114403820,
    color 0xa584327068276a9565491478437826305a97a6455910312213680,
    color 0x629841785694a22178a5a978a869417a069345767402154506120,
    color 0x2847a93194267074a6836a4889246036857618a91a51312023540,
    color 0x9648487375a2945467a6a9103896203578617a68a223512103540,
    color 0x0a9683474359736a6547242980368a18a592198aa811523201540,
    color 0x2a6294157335098a743a956746a58a98470893240810112726350,
    color 0x289a0544735876a728136980814a95967307a9426411524023510,
    color 0x065472a867183929a57892404598398704534657a511223304610,
    color 0x5276993624a860489a1650798327a374a05a78510813412123460,
    color 0x3772a0346a2785a18394857026498948306894315616212014370,
    color 0x45732346829340581a9963a7a5967270698645a10810214716230]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify642_784 : Classical.choose (branch_form_goal 1 3 [52, 76, 642, 784]) :=
  from_hybrid_multiple_tree 1 3 [52, 76, 642, 784] treecertify642_784 (by decide +kernel)

private def treecertify642_1282 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x8955932474a2760bb216304871a63b96a87904561631215054230, (packedPaletteRows 15 0x46401f10134409a104d042e440b208a8843c281e110d084b6023a81092088884)) [(0x86129536a591837037496b380275ba3024a1b4569b42165042130, (packedPaletteRows 17 0xdc008c804620230095480ba082cc00a4117110a86054282a120f088b80932c01d408e884))] [exclude, reject 2, reject 3, exclude, reject 2, reject 2, exclude, reject 7, exclude, exclude, exclude, reject 7, reject 7, reject 2, reject 2, reject 2, reject 2, reject 2, reject 3, reject 3, reject 3, reject 3, reject 3, exclude, reject 2, reject 2, reject 2, reject 2, reject 2, reject 2, exclude, exclude, reject 2, reject 3, reject 2],
    shareMany (0x574a7293683a94078356a03217981a983958a465b211224041630, (packedPaletteRows 16 0x5c802e101a900f4207a043d012a420512008485b102d8216b00b5205a842d2816910)) [(0x2945ba383508297a7a3981984073b312987ab4566a11242041530, (packedPaletteRows 15 0x2e802e811340459802c88164095110a88404302e110cc40658032902d420c940))] [exclude, reject 7, exclude, reject 7, exclude, exclude, reject 7, color 0x5496236887173904721598549069874b06575a3211323028140, reject 7, color 0x69b5874934384272736976138137868260465a9011254051230, exclude, exclude, reject 7, reject 7, color 0x6257479549b3a40a6b573971a821b62395456ba011274061530, exclude, exclude, reject 7, reject 7, exclude, color 0x70486a723436985975b8528697054639058baab111424201360, exclude, reject 7, reject 7, exclude, exclude, exclude, exclude, reject 7, reject 7, exclude, exclude, reject 7, exclude, exclude, exclude],
    shareMany (0x13765284a57b910356a98023789a837864950456ba41221064530, (packedPaletteRows 16 0x3e0016400e8411404692034820a24150c0984454211e0852c4076025a90254096940)) [(0x7b44632b681829a383a7957860a97150365879642915242045310, (packedPaletteRows 20 0xbe003e102e9003440ba105d042a811740439800c9012440110468503422021093012a6025ac00d4094940)), (0x35a67795b908b4a3a693587349931b41548074562411262061530, (packedPaletteRows 18 0x1b4011410a9103c501e2411110788404302a141708408284404898814c0475205a81092812904))] [reject 2, exclude, reject 3, exclude, exclude, reject 6, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x57218950546982714679160289439367a8a5767343212013540, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 7,
    reject 2,
    reject 2,
    reject 2,
    reject 3,
    reject 3,
    reject 3,
    shareMany (0x83696721270a58a984b13708495867a0ba739465b912346403210, (packedPaletteRows 10 0x23008740829202c822a240f0a058440c1415900ac04)) [(0x2391a9a55879317a692476528068754034876869b141321204350, (packedPaletteRows 17 0xb8403a100501064101204a8a054441a211510478504c2226108901256405b10198212c04))] [reject 2, reject 2, reject 2, exclude, exclude, reject 7, exclude, exclude, exclude, color 0x36a87611784022758a8375954a69a2569745695012334046210, reject 7, reject 7, exclude, exclude, exclude, reject 7, reject 7, reject 6, reject 6, reject 6, reject 6, reject 6, reject 6, reject 6, reject 6, reject 6, reject 6, color 0x1932aa6195b8269342856909417603678468a78543221014350, exclude, exclude, reject 7, exclude, reject 6],
    reject 2,
    reject 2,
    reject 2,
    reject 2,
    color 0x153924956528a0429781a467081529a730843676a731812603450,
    reject 7,
    color 0x9a7162578a34683178965293a7354896125904565801274042130,
    color 0x593a82471682a637729833741089653a4a7464561601215054230,
    color 0x315415a96a69851476a82289675078304376887aa794321203450,
    color 0x2457157a61648290a9587a6805823650376489a71833412023450,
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
    color 0x7596a41715a498a296562853903671a04387686a9824321103450,
    reject 2,
    reject 2,
    reject 2,
    reject 2,
    reject 2,
    reject 2,
    color 0x6a04a8573559483a27a6442867103914607988799711223301540,
    color 0x960749185aa32971318a47586078a295806376842a15342405310,
    reject 7,
    color 0x78032a45953617a295362a5840548794907363878719221104350,
    reject 2,
    reject 3,
    reject 2]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify642_1282 : Classical.choose (branch_form_goal 1 3 [52, 76, 642, 1282]) :=
  from_hybrid_multiple_tree 1 3 [52, 76, 642, 1282] treecertify642_1282 (by decide +kernel)

private def treecertify642_1284 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x462267195788504bb348909862915b6183434567a530175731420, (packedPaletteRows 12 0x6a1014c00a480522029043c48021211042a6404ac0194094884)) [(0x61254a789874802a29315b42508376271a4354670530156637120, (packedPaletteRows 18 0x2b200d8801a205d042e4215120a88854422a20530c098484c22261097012b6404ac0254090884))] [exclude, reject 3, exclude, reject 3, exclude, reject 7, exclude, exclude, exclude, reject 7, reject 7, exclude, exclude, exclude, reject 7, reject 7, reject 3, reject 3, reject 3, reject 3, reject 3, exclude, reject 3, reject 3, reject 3, reject 3, reject 3, reject 3, exclude, exclude, exclude, reject 3, reject 3],
    shareMany (0xa06647b535538a27ba38419374802783a9084ab24521145201630, (packedPaletteRows 16 0x7c800e042e840d300692034881a408f12078815c2816084cc4096085ac01d4212910)) [(0x736a425967198043b53a803b58a78a73496547264821154206130, (packedPaletteRows 17 0x15a001c2005042a4817220890454810a240511028845c281a1112c40b6085ac02d4816940))] [exclude, reject 7, exclude, reject 7, exclude, exclude, reject 7, color 0x5420427376863a10385913785ab6ab83a7564ba180254147230, reject 7, color 0x49635782a51309417853709368276906684a559221154406130, exclude, color 0x5014678546a7835183b64901283b27b7254979b326115204630, reject 7, reject 7, exclude, exclude, exclude, reject 7, reject 7, exclude, exclude, color 0x12a36725b857036347ba60839b385706a642774421145501230, reject 7, reject 7, exclude, exclude, exclude, exclude, reject 7, reject 7, exclude, exclude, reject 7, exclude, exclude, exclude],
    shareMany (0x1962304585758436346a9637904a8635794a7294b821128071560, (packedPaletteRows 10 0x27801340829105410aa0256c40b58052900d4096940)) [(0x246531546304798585164b970678b399780a19383812213072460, (packedPaletteRows 18 0x2700974104a012c8416410b204b8885440a2140d088b8285410aa0254c40a5804a90294094940)), (0x236139458a759604a84150573a57869b79041a396812216072450, (packedPaletteRows 17 0x13900bc021d200e84074084a0154882e4093120886044211e0852c40b5805a900d4096940))] [exclude, reject 3, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x164a36203358409b57869ab37798278b7b5a858421164072130, exclude, exclude, color 0x2745361a85187837a66a43916a7447603546798012235054210, exclude, exclude, exclude, exclude, exclude, color 0x29536530417a83798676509b485787694896a68112234045210, exclude, exclude, exclude, exclude, color 0x15832476b6059976847056bb493707455a9744832112320a160, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 7,
    shareMany (0x51b627b4a92864309a52782069b5942a63b346570410174751320, (packedPaletteRows 15 0x2e012282034083a01348822420d208a9024c4822121101236404310214806a04)) [(0x4688723a230a1984b964892b0717295534b347567b50161563820, (packedPaletteRows 16 0x6e0055202e8401240890214500a2403108a8504c242a111508438090b1025480ea04))] [reject 3, reject 3, exclude, exclude, exclude, color 0x15a680442347380a82757198539517857945697232164061230, color 0x193564379882a9427486693a58728470346576a021135051420, exclude, exclude, exclude, exclude, color 0xa6947266327847839a1298a5a28985a43456798031136071420, color 0x85665497204397639a6517208487a3798a456a2231124081530, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x578284027948a9a75315820429a5a95734756ba031134391720, exclude, exclude, exclude, exclude, color 0x1b74682355239a89769708b8934b49573457657021163604120, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 7,
    reject 3,
    reject 3,
    reject 3,
    shareMany (0x4860a93b384695624ba190742ab95345b867a6b82a21123301640, (packedPaletteRows 17 0x38105c0245202284114087a0104902e4101204a8843c40a6141308438213b201d880ac10)) [(0xa140843b290637ba5715897ba4374a87b896845197122133082a0, (packedPaletteRows 15 0x161017020b4106a015c880242012045888344092140b0904842340495900cc10))] [reject 3, reject 3, exclude, exclude, reject 7, color 0x7150383a906759b547847a1a7489568448539b2212213308570, exclude, color 0x246b537871045ab584780ab69a970548659b494112261802570, exclude, reject 7, reject 7, exclude, exclude, exclude, reject 7, reject 7, exclude, exclude, exclude, reject 7, reject 7, exclude, exclude, exclude, reject 7, reject 7, exclude, exclude, exclude, reject 7, exclude, exclude],
    reject 3,
    reject 3,
    reject 3,
    color 0x3719247385309a61762a59a9086356794164a465a820127524130,
    reject 7,
    color 0x2195387675843a526a82914296a2914984a354674600173731520,
    color 0x2589a192728460a97934801a87626158a3637654a640175451920,
    color 0x106749523789134669574a8296505614208348575723171802360,
    color 0x84356193a6748209294a751a239a782a194354676707156051420,
    reject 7,
    reject 7,
    color 0x4a1563a3780237596798a1a934089481278455468920162261530,
    color 0x15447966239378a07a23806938a28a5a857367458a21164041720,
    color 0x2736a74458169320a2897965288a256589a356479401173035120,
    reject 7,
    reject 7,
    reject 3,
    reject 3,
    reject 3,
    reject 3,
    reject 3,
    color 0x1278956a723a68892549483a20a49276340367454a01157531620,
    reject 3,
    reject 3,
    reject 3,
    reject 3,
    reject 3,
    reject 3,
    color 0x1342a798542983107284a986027a59682a9356740460143736120,
    color 0x0976243431823197379866578092865670958a64a815242405310,
    reject 7,
    color 0x245365130814294789687a930579a85a978354769210262673410,
    color 0x74a6832603a568953a425140796872957908974a4813118057360,
    reject 3,
    reject 3]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify642_1284 : Classical.choose (branch_form_goal 1 3 [52, 76, 642, 1284]) :=
  from_hybrid_multiple_tree 1 3 [52, 76, 642, 1284] treecertify642_1284 (by decide +kernel)

private def treecertify642_1288 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x97854173253b1984a62988460968706975b354674b22131067520, (packedPaletteRows 17 0x3900ba20550816480b220b8a054482a1401084b8211c048d9010c0435802281292094884)) [(0x26459153063874027a69ba928447ab71a65354679312193075620, (packedPaletteRows 20 0xbc0245102e809124059082c822e4083120a8885c4122180109008421c10aa0250c8046025ac0214090884))] [exclude, exclude, reject 3, exclude, reject 3, reject 3, exclude, exclude, exclude, color 0x6831958379258a07a6919740a2056748a26983a411532024510, exclude, exclude, exclude, color 0x56a3685045a94b88ba4321807b914b21a946592133256061430, exclude, exclude, exclude, exclude, reject 3, reject 3, reject 3, reject 3, reject 3, color 0x952651842750b381ba638a08260467857b684a3411332024510, reject 3, reject 3, reject 3, reject 3, reject 3, reject 3, exclude, exclude, exclude, reject 3, reject 3],
    shareMany (0x5893664b76183024a749b07b83a9ba94098247569121171206430, (packedPaletteRows 18 0x178007a005c802e042290114208a011c880e4115120688214048d8816c10b5803a84292806910)) [(0x97328874195b61303b96702a7984456a86b64a7bba41321028390, (packedPaletteRows 16 0x5c202d101e8085220a9022c5002221110258602c1416084d0126620130405480a910)), (0x6b837146950a185359486437028989776b924765ab23141207630, (packedPaletteRows 12 0x1c805d20028817420ba085d008e440909028210b1029480a940))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x38946028ba14798539b79873a505b5277a45215241131032480, exclude, color 0xa962357a41b37402b90284675456679b75369b935112102a340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2b6538413a157460a183b4870a96407495875ab36812236072510, (packedPaletteRows 15 0x5f000b0087480ba085d0116441114088814c22120252c40b5804a81252816904)) [(0x156a394273b5246a897363a9702540746a967b944821135051620, (packedPaletteRows 21 0x15a009c805e100700974408a102d00ae4811220a904444802208f0c088503c2202109705038095b012d4094904))] [exclude, exclude, reject 3, color 0x359606b28873016827a2756456b831757481b9b411324045360, exclude, exclude, exclude, exclude, color 0xb25140329a2b97334a67576808727a935039467a11542045310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x124736965957280a982334a46a8765a45a34738021131076520, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x185935427b678026b340624a93b58a79680349584821145061720, (packedPaletteRows 17 0x13a001c080e012284154043a014c90264413208a9023c282a108d04296021a8129220e904)) [(0x19463a52854857329ba26a48b0ba9073894764a95821165061320, (packedPaletteRows 19 0x4f002b20038101c024d101e804d220b9041c480220870a0884404211e0254c1076021ac01d4092904)), (0x16493a52b345792ab370625ba38493796057b46958211a4061720, (packedPaletteRows 17 0x13a00ac800e0407008d4207a0154c02644112087881042422111708408283b012d220e904))] [exclude, exclude, reject 3, reject 3, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x28463614556a4a1783538a7756179430b7a3438012286072150, exclude, color 0x21871a242949637b35789065b60459686b472b6833521015430, exclude, exclude, color 0x136a62424807aa93785897446578a9365789a97031121206340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x78664034352a38479a58218725095baab7834756b512164061320, (packedPaletteRows 13 0x58409a100d0422804d220a90204502624130a048444b20294804a10)) [(0x713b9489422853a0894266b7208957b086734765a616143037120, (packedPaletteRows 15 0x1610068803420b9805c902e440b208b902244416111308426402b10298204a10)), (0x659452aba2037289a8b96921607a1747690347658713153051b20, (packedPaletteRows 17 0x9a00bc405d201684093004920248812420920428905c302e1093012a6405b100d4810a10))] [reject 3, reject 3, exclude, exclude, exclude, exclude, color 0x42891745649630a37ba9a317b05b6709ab56467123246012930, color 0x5872a479422398b7b59691625138694034567a6016173031420, exclude, exclude, color 0x7a92b57a78529039b4854182a1a8485935647b8013173041520, exclude, exclude, color 0x6a882a45213750971b989a36708b7a064756459214125064130, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x738a2b96868a3925b73a1295870b259337654a9051176601320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x853679424a0129a849a8578304b27a57809347561921131037520, (packedPaletteRows 15 0x36802b008d300692034881a410d204988114282e110cc80662033012d480aa04)) [(0x2189347a47063b896953bb086a768876093356475912114407320, (packedPaletteRows 15 0x16800b1005840aa400d082e8213210990454282a1115084b80953012d4814a04))] [reject 3, reject 3, reject 3, exclude, exclude, exclude, color 0x635240b134219ab49a3857860a197863502949b818542025310, color 0x81559472384ab377948a3699abba730434657a7012185051420, exclude, exclude, color 0x9284a1053670239a987263886773198a3465756025145741a20, exclude, color 0x895a4132338245b78a2189a7b84a790b34675b9072153051420, exclude, color 0xa16789827278359692355a43045a93a43574693012167061820, color 0x7632634258197038a907482a879815403475659152163064120, color 0x48a92a79583b25983a20387143a7158034756b3012194741520, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x7635ab2097297b824a64ba392096aa6b903347651515141043720, (packedPaletteRows 16 0x4c083e0122840d410b9802c9016440b20488901c40a21410c8086084301214210a04)) [(0x6297458a5310348a2960769428ba94370a8347659821151507320, (packedPaletteRows 15 0x36802b100d8048a103c82162407102a86054242e1116c80b6084b012d4216a04)), (0x16746780a4a3952935783250969a259a74635674b521181034720, (packedPaletteRows 17 0x9a008c08350822820522049040430221201084a8285410a20248c80b6085b012d4216a04))] [reject 3, reject 3, reject 3, reject 3, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0xa7285b2b31a28683a55867209b6a6ba73576441031151067320, color 0x9284656571b79a623843b288935793603476571021141045620, exclude, exclude, exclude, color 0x243407951578669583863a0897a756983864776112234042510, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 3,
    reject 3,
    reject 3,
    shareMany (0x7840693b48975ab64782a76410357a20894518691912213302870, (packedPaletteRows 13 0x154045a015c882a409712068824c2826110904258092b2015820ac04)) [(0xa544b1327198546a947326b980839053786983672767521103540, (packedPaletteRows 18 0x2b1015840ac08560116840140449082482024097140b8905c412e2043088b6404b10118216c04))] [reject 3, reject 3, reject 3, exclude, exclude, exclude, color 0xa4702831506377a4599284535a5897a4b574692118223308710, color 0x2b609348a95b65a867681475076870a848a79a4112242701360, exclude, color 0x8055a34293a7591b67687506387a908637b69b2112212608a50, exclude, color 0xa2961156a959652842836708a40548765b819b8343221104530, exclude, exclude, color 0x89607324786b56748b15740a581508465462824321132301670, exclude, exclude, exclude, exclude, exclude, exclude, color 0x25163a9783682697493782079804687597256a8154421014530, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 3,
    reject 3,
    reject 3,
    reject 3,
    color 0x9813417653708492a46592690583789a207865466523151207a30,
    color 0x51772815045a6843396784329a709a669840a465a623171025830,
    color 0x214785768971329a69a8568412936a56904354674a02183037520,
    color 0x5286734937193804962a8729485a4566537a45768101121025390,
    color 0x5489129473149685a58397a23640a02675831a788667231012540,
    color 0x85246237791a83027a28396a4595864389534567a101171064320,
    color 0x3790664875a1849343a82695474569507385376a1821121205340,
    color 0x471278256a89415897263089729a519530834675a503164643120,
    color 0xa2592964795468a16a578368a52087a0374864977813321103450,
    color 0x579686a9268127302849347a2589a95435a357461a01161045320,
    color 0x79a6298a63138925463a94758a247854730357465801161047320,
    color 0xa617892453978602298027359a2a7869530357465414114063820,
    color 0xa934216758415215a86276039883a560893347656802174743120,
    reject 3,
    reject 3,
    reject 3,
    reject 3,
    reject 3,
    color 0x527699158a6514a89623892a7068a0347861a2767243321103450,
    reject 3,
    reject 3,
    reject 3,
    reject 3,
    reject 3,
    reject 3,
    color 0x73840a3956579284685974916730298576032568a614132021540,
    color 0x4994351078281793a3681786507a68365a95a7646212242045310,
    color 0xa30a48226575687215932689109748506375874a6711324403510,
    color 0x527563848a3690291a306792819a7a98306367544811225057310,
    color 0x035a3374746905987a129504a8a49627890897314612213182750,
    reject 3,
    reject 3]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify642_1288 : Classical.choose (branch_form_goal 1 3 [52, 76, 642, 1288]) :=
  from_hybrid_multiple_tree 1 3 [52, 76, 642, 1288] treecertify642_1288 (by decide +kernel)

private def treecertify642_1296 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x69a4915ba74b27808b2a92a57653b581093354670430146365120, (packedPaletteRows 22 0x1b40039009a2045081e81134024910248406280312078845430221405090a84454212e084ec8016025ac021408e884)) [(0x4197386267258014238abba894b7aa174b5354670520136637120, (packedPaletteRows 15 0x46402b0083420aa022c9026410b1408884444122204d08838094b20258096904))] [exclude, exclude, reject 3, exclude, reject 3, reject 3, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 3, reject 3, reject 3, reject 3, reject 3, color 0x2a34779650238183a246067a858697133456798012145547320, reject 3, reject 3, reject 3, reject 3, reject 3, reject 3, exclude, exclude, exclude, reject 3, reject 3],
    shareMany (0xb863917559987023a1697014864578660a4246577523115204930, (packedPaletteRows 19 0x5f000f4017900bc205e042284114048a011c880e4115120a8502422260845012a6204290114214940)) [(0x453298533aa78406978657860bb472806576ba521621114042530, (packedPaletteRows 18 0x2b0813420a9205c82262417108888244408e18070a038481c222a0a0f01236204ac0254812a10))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x7536415a9819b478650a3871627398702485989322141042530, color 0x357a7b3432607a818627a4b63b645a948465265021115204730, exclude, color 0x5968b31614780591b4879a63267b0576a723b7a224513302540, exclude, exclude, color 0x47a9b65a547935ba6937680914a70657b956126112224041530, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa546712932789a548ab47b404826a05637897b262613512103540, (packedPaletteRows 18 0x2b20158045a1005011a480d22009020c4806204708878284c04a58816c04958042900d4090940)) [(0x387a94b30a9a4763b94a11602b876526087651b77842213192540, (packedPaletteRows 22 0xf800b8040a404510228411402b91054842a410b20448842c412e140b08498284c1099808ab0055204a81152816904))] [exclude, exclude, reject 3, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x35872418440a5894a1908a79260563781296a6a273512103540, exclude, exclude, exclude, exclude, color 0x164a3524369502a7959478794a075689726a558321123071640, exclude, exclude, exclude, exclude, exclude, color 0x267494876402b1a976978a93620536878539bb1531112203540, exclude, exclude, color 0x172334553a5640864a274677940658797283ab8821123061540, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2a5731454336b0648a587904b7a380681979187a5812253062140, (packedPaletteRows 19 0x57000b0095480aa205d022a809340279803488062417108484444140e0856c0445804a84194092904)) [(0x1459354273a8b0265abb76956ba7506279a8936a3821143061250, (packedPaletteRows 16 0x9d005e04070089480aa20250812805324099104c8222204f0a008424404916012904)), (0x145833425ba6b09a45676985b756307268928a746821143071250, (packedPaletteRows 16 0x1c02252026841124089103c8422410714098905c420e2041084a8284a841d4096904))] [exclude, reject 3, reject 3, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x149a4031156872b957760732896853908764996322514043520, exclude, exclude, exclude, exclude, exclude, exclude, color 0x2753147543a6b8b4a7465809385b786aa687368012241102750, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x7586594836142069b1a34297a8a79b249b7347560610135357120, (packedPaletteRows 16 0x2c085d0816810d220290834821a4093120a8844c40a2141108888421c04ad9004c40)) [(0xb7349a825614209781279963485962a68a0346570710135536120, (packedPaletteRows 19 0x5f002f4005880bc205e041e810f40449802488124109204a8a0544816211510288501424260244c40)), (0x82a7354948167290b1a76496a8a69856907346570710135534120, (packedPaletteRows 16 0x2e0046800a90054202a041d00ae440f208b8905442261407012b6405310094806a10))] [reject 3, reject 3, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2136ba9796528085ab4983b4b857a46b085346750510137736120, (packedPaletteRows 16 0x2d0016200b02098041a100d011a420d208490224412a20510a098284c04a59014c04)) [(0x4238279576a5b09145b68324b852416b048346750510137736120, (packedPaletteRows 16 0x2a201508226011240891034841e21150c098502c212a0a1504296404b0129420ca04))] [reject 3, reject 3, reject 3, exclude, exclude, exclude, exclude, exclude, color 0x7188306634025659b79540895459603434567a4212171783620, color 0x894430975576821586670b8169a5b8707654862112224043510, exclude, exclude, exclude, exclude, exclude, color 0x286a547929a0818a48237576841497a03475607610135354120, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 3,
    reject 3,
    reject 3,
    shareMany (0x83712a41b28467649a5416809a8b20357865619b7b59312203540, (packedPaletteRows 13 0x15880ba201d02028097240191004810a20550c0a8484c222a108b042)) [(0x7460953b3456b72957618740b7459650841a16958212223301670, (packedPaletteRows 11 0x250812805720838a04c412a2047042a8095320298814c04)), (0x321b47286948751569a561908b926046783a96279853412013450, (packedPaletteRows 17 0xf8807a405500ae4817220b9085c81122401104a8813c281e1101084a8215404a98814c04))] [reject 3, reject 3, exclude, exclude, exclude, color 0x75a06438806452b586b87974b1846759b4736a6112223307510, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x86407399b8654a549826750b5659084242b3915321113302860, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 3,
    reject 3,
    reject 3,
    color 0x1327a57394a039617a6248596a685934970855648620121425730,
    color 0x412897135a365480395469374a68297057a69456a820112627530,
    color 0x2a6648397a88957317a69524928454950a6345675101113304620,
    color 0x97324159a8a127808962748326568747104346570660135534120,
    color 0xa14750133752398a8a25969450987478a90356479822113047a20,
    color 0x61881973434359a0574869a639627026758a26817a24513012540,
    color 0x862291451a53872993a4a86037a92054678958a1a673412104530,
    color 0xa28677922751081a938568328945a9165a0354670440134367120,
    color 0xa94157226562a4595869a81a70329680367841897843312013450,
    color 0x8a456386282197509142749238729657609357460510135346120,
    color 0xa7445378795269101268a692388a5981056356470620134347120,
    color 0x9a556348277120899864823626794641970346570710135354120,
    color 0x926635242aa873174a57498259a8787354034765a101116069320,
    reject 3,
    reject 3,
    reject 3,
    reject 3,
    reject 3,
    color 0x7191308345678258a468a6709237564790a3a691a225412013450,
    reject 3,
    reject 3,
    reject 3,
    reject 3,
    reject 3,
    reject 3,
    color 0x82760359435a63486427548a703a486786025a76a911123021540,
    color 0x23587a2a9782591019a4238a68795971084365470540135437120,
    color 0x495703464876858295a9a2703617975389025648a611324023510,
    color 0xa6058460538179729a52846043a97675804345679211223734510,
    color 0x632534279486208549a5793aa987506175972a563814132067140,
    reject 3,
    reject 3]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify642_1296 : Classical.choose (branch_form_goal 1 3 [52, 76, 642, 1296]) :=
  from_hybrid_multiple_tree 1 3 [52, 76, 642, 1296] treecertify642_1296 (by decide +kernel)

private def treecertify642_2128 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x7395684676a40328a581908935914a7b709245671821154207630, (packedPaletteRows 16 0x3e002e800e90074203a045d012a4417204888444412220490c068501404ada016b00)) [(0x56bba371493180254938a80694759ab078624567a423145207130, (packedPaletteRows 18 0x1b800ba006a4035081a8117300b9205c882e420f208b9021c422618110907844140485a00eb00)), (0xa563568147b8097497638180254379a098b24567b723154201630, (packedPaletteRows 9 0x15c00ad00564016840d1049850141085a008b00))] [exclude, exclude, exclude, reject 7, exclude, exclude, reject 7, reject 7, exclude, exclude, exclude, color 0x598637147543028865b3086179840b7524657ab321164207530, reject 7, reject 7, exclude, exclude, exclude, reject 7, reject 7, exclude, exclude, exclude, exclude, exclude, reject 7, reject 7, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x91ab4a6256285a046739b0398a285b94960345677512135031620, (packedPaletteRows 11 0x5e8006820340889205c842e4095120a8845440a21811042)) [(0x51a74a628b205897283794360a9758669a034567b81213503a120, (packedPaletteRows 12 0x7d002e2006880342099043c81122215108a8812424221096c80))] [exclude, color 0xb1964963a5302784475b8584b389768a2945658213156029130, reject 7, exclude, color 0x17967032369248a8a51948390584519434576a4265137076120, exclude, reject 7, reject 7, exclude, exclude, exclude, reject 7, reject 7, exclude, exclude, exclude, reject 7, reject 7, color 0x57ab2a6086ab9297836189b18952946843657b8012175571a20, exclude, exclude, exclude, exclude, reject 7, reject 7, exclude, exclude, exclude, exclude, exclude],
    reject 3,
    shareMany (0xb47031a38527898a57b756949b457140865294b36521132304870, (packedPaletteRows 12 0xac405e0102480121099041c482a1815090a844542116084cc80)) [(0x7a5057832206843941a6b839185969a1745b6a944921132305a80, (packedPaletteRows 8 0x7c40551002420120458882c40a21405042))] [reject 3, exclude, color 0xa4502863110748b743568578256957a6b4ba57b312231306480, reject 7, exclude, exclude, exclude, reject 7, reject 7, exclude, color 0xa9b062388765a6147535749725b4908654928b8121132309670, color 0xa540a937896b46b4122085665a491765b243917321123305480, exclude, reject 7, reject 7, exclude, exclude, exclude, reject 7, reject 7, exclude, exclude, exclude, exclude, reject 7, reject 7, exclude, exclude, exclude, exclude, exclude],
    reject 3,
    reject 3,
    shareMany (0x37546a2591803446287807b6a2b58065843b476a9712171305420, (packedPaletteRows 8 0xaa045d009a600b210688454222e0851012)) [(0xb154a843708742892ba209357ab1995ba78345676921134305820, (packedPaletteRows 10 0x2f10034201a020490164115140a8884c412a2049088))] [exclude, reject 7, color 0x3724565983796a69381830a9a5736284658a447012117025630, exclude, color 0x3474896b6957a182a553457a392568049258aa7012117024830, reject 7, reject 7, exclude, exclude, exclude, exclude, reject 7, reject 7, reject 3, reject 3, reject 3, reject 3, reject 3, exclude, reject 3, reject 3, reject 3, reject 3, reject 3, reject 3, reject 3, exclude, exclude, reject 3],
    color 0x5928a4813673054783726469a01879a74a605456a623128021430,
    reject 7,
    color 0x79586621436329a8a43851a20927a949853435765a04117076320,
    color 0x46879073257a98101a583524a94a98a1354354769123167064820,
    color 0x6182301269695a37a947545a7a982357890435675a82146041320,
    reject 7,
    reject 7,
    color 0x86596a2754139a08a3149074832a8577185904654912246067130,
    color 0xa275981275815a94364a9648309a6426973435678302185067120,
    color 0x625a9a64473987303a2797950846508135a5786a8411126025390,
    color 0x4657818223a57390a3968146926a5169a37345678902145041320,
    reject 7,
    reject 7,
    reject 3,
    reject 3,
    reject 3,
    reject 3,
    reject 3,
    color 0x371a92a499836015286504182483568a943435768502117674920,
    reject 3,
    reject 3,
    reject 3,
    reject 3,
    reject 3,
    reject 3,
    reject 3,
    color 0x417532682543909a85323489a79141790a535467890a186671520,
    color 0x788293163a406928654a2123702a786950753476a945138051420,
    color 0x8406a3716509872a7684180379524672490354679812235354610,
    color 0x736443051469785278338a098a594a6912795a16271223406a180,
    reject 3,
    reject 3]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify642_2128 : Classical.choose (branch_form_goal 1 3 [52, 76, 642, 2128]) :=
  from_hybrid_multiple_tree 1 3 [52, 76, 642, 2128] treecertify642_2128 (by decide +kernel)

private def treecertify642_2180 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x42875852133970a6a6895096a8943685ba7ba3526312913102540, (packedPaletteRows 14 0x1340098400a0815021e440f210790444412220430a0b8215c049d8816a40)) [(0x58a4b25367934ab03176503687b28a37650a97821612114042530, (packedPaletteRows 16 0x8e0026801708115008a105d022280853009920248226280d0c068444c142a0248c40)), (0x879964536a0a3489a15973805256a2bb086247561b12114206730, (packedPaletteRows 12 0x7e003d101e809321099044c812a2409108b8821c240d8808a40))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 7,
    shareMany (0x51a8372476427509b5a6894a06a36940978685a32613212013540, (packedPaletteRows 14 0x1308034201a011cc022481722089045c481e140f09078444c04ada016c40)) [(0x10995a2b8736854964715267104b28aa506ba9787842613102540, (packedPaletteRows 15 0x2e400f080744039204c8826411320438a02c408e18110a048441c108a0246d00))] [exclude, exclude, exclude, exclude, color 0x58731a3564617087284a9609a487056726953a1423121023540, exclude, exclude, exclude, exclude, exclude, color 0xb193265648574b0789454378952b87569a36527013212013640, color 0x32a695703581a077986547a864569638a843987124121024350, color 0x64a9508078953741879a61073a48590a32167a8242513132540, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 7,
    shareMany (0x68b052473417a67456b250648919435b587a68539213221308740, (packedPaletteRows 10 0x238011408aa01049002409710418445404ad8814c10)) [(0xb1609a8448573132485240657a6754aa986587937513221306840, (packedPaletteRows 11 0x5f002f08058101a040d008248012049890144426210d088)), (0x98707ab118564a325842407369a6457548b4b63562132213078a0, (packedPaletteRows 15 0x4f002290114020920548202408511078823c40ae18170a0b8485c2206084ac40))] [exclude, reject 7, exclude, reject 7, color 0x58a0266140685b4538927541547b798447b16a2313221307850, exclude, exclude, reject 7, reject 7, exclude, exclude, exclude, exclude, reject 7, reject 7, exclude, exclude, color 0x79436a15a3627275a66a4986549b4075b879219012313204760, reject 7, reject 7, exclude, exclude, exclude, exclude, reject 7, reject 7, exclude, exclude, exclude, reject 7, exclude],
    shareMany (0x48183a527425b760a64b8098a49a34b57b9b27836213512013540, (packedPaletteRows 10 0xea0114088a020c880222050c078503c241e1117012)) [(0x3b7914a857450a39a8493032686357a890b245679812115207430, (packedPaletteRows 12 0x7d002d202e88174206a045d009a410f20418903442121805042)), (0x43961a585869b03aba59303248a64b980a4246577812116204530, (packedPaletteRows 8 0x3a045c88264213204189034302e1405042))] [exclude, exclude, color 0x685a14374785423398a636876b8ab06924567a5012115207430, exclude, exclude, exclude, exclude, color 0x926b23976371a084816a8379ba97b3074a546ba141262049130, color 0x92037b4533a189749738798a08a25906b8a52a8142145502130, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x57b385a69a890a416706487938b486901a76326413512013540, color 0x468a27407a49818679894062378695a0a765236512313012540, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 7,
    shareMany (0x3a8542b4549370674381637098256a708a6768a29712115052430, (packedPaletteRows 13 0x11a00aa4055082a8205408890424411220570c068505c242e110b042)) [(0x394502a82679848ab79b463570647ab5b89724a81712131035260, (packedPaletteRows 15 0x5e042682134085a024d0092440d20849025c441a2101104a84834222e0a17012))] [exclude, reject 7, exclude, exclude, exclude, reject 7, reject 7, exclude, exclude, exclude, exclude, reject 7, reject 7, exclude, exclude, color 0x3b6a59054930765b93562182418513ab8a32947012464261350, reject 7, reject 7, color 0x366744597a8a8b4924a98109712b10898b72657012a67261340, exclude, exclude, exclude, exclude, reject 7, reject 7, exclude, exclude, reject 7, exclude],
    color 0x42965926873081375a743834750a381a98a905465716242019630,
    reject 7,
    color 0x40783a519936972415637180462658a7a46647a25a32119208730,
    color 0x2075a84935384716786549624a70a974682a36986913251102370,
    color 0x17594479360938246a519a1086a8657807a246575632114207930,
    reject 7,
    reject 7,
    color 0x65248a390629837a39564831a4909a128a7604657411252051630,
    color 0x9057861983238a56a73251a903473648aa654a926142118204530,
    color 0x32772854038a16979a864596a780456489069a32a615121025370,
    color 0x90745419a3238067153761965456a296a7574a528632118209730,
    reject 7,
    reject 7,
    color 0x856594176343a9671862a2104358378599a74829a902117205630,
    color 0x80a369177354283129458914a8507a4480235467a516293607210,
    color 0xa079831a9356872416457194502589a4a57746a26532118209730,
    reject 7,
    reject 7,
    color 0x269765a395081787425032a984485a67a0814765543122610a730,
    color 0x425365319507a923a947639078a424a97870a4567a11262601530,
    color 0xa99435184703874a763a818302698a593a6247656152114205730,
    color 0xa724086359453a10956a462475a85467a89327698113121027350,
    color 0x97a475398606a34939814302586578a405a246575112116207430,
    reject 7,
    reject 7,
    share 0xa495213a4791585ab89b8526a0378b50674789638b13421073450 (packedPaletteRows 3 0x36800b2015840),
    color 0x846a12a33794051789606137982a937985a468a27952114042530,
    color 0x8a48342950295074965a147086a368779a5671830213212163540,
    reject 7,
    color 0x43852996061238a9763645a807786a55a30275a33712141045260,
    color 0x2a659341a68025547183904761839a707587549a9713242603510,
    color 0x465382a6249a078237905a743874198958a376196712561015240]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify642_2180 : Classical.choose (branch_form_goal 1 3 [52, 76, 642, 2180]) :=
  from_hybrid_multiple_tree 1 3 [52, 76, 642, 2180] treecertify642_2180 (by decide +kernel)

private def treecertify642_2192 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x4156302a76b64938592b397b608347aa87b2a973371212404a160, (packedPaletteRows 11 0x5e100688034205910348216241110858505c10958812a40)) [(0x46593827340615b91789553b07b9658782b2a389a712136062140, (packedPaletteRows 11 0x26801308174086a014c812222010c038503c21160254a40)), (0x46573824a4b612052357807a98196a338909a5735712146069b20, (packedPaletteRows 15 0x5e102e880d40289805c901e410f204b8a044422220550c0a85054212e0846a40))] [exclude, exclude, exclude, exclude, color 0x415239260664807679838a783459b9757a3955731212404a160, exclude, color 0x41a852544380a79a8b95097ab31b57089b85163712323201540, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x42751387438574998b65b96864b25098a95b263021313102540, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x62548043195678ba172712b0a39843786508ba469a13524063510, (packedPaletteRows 12 0x2e0026800aa00f4102a015c882a41170a018443c049d8096a04)) [(0x415632378b3280b42890945797563a68905769585712143046120, (packedPaletteRows 14 0x2b00834201a025c881a4215204b89014422a2091088a8421c10a18092a04)), (0x4159382606372ba943754ab0287a576350aba5676712141045320, (packedPaletteRows 16 0x9d000d022e805130099204c84264113204889044441e209110238601c10ad8090a04))] [reject 3, exclude, exclude, exclude, color 0x415a35273672b6ab379462869576358094b67b7012141045320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 3,
    shareMany (0xa0151b433728566578a796a0938624360788a273b845112203450, (packedPaletteRows 10 0x2b008b20818900c4426211308848424404ada00cc04)) [(0x3148752656239a4a28997504689a4069a38a5486b712351016320, (packedPaletteRows 15 0xd0206804f300491044841e280f12078843c411e204b0a008424c04ada008c04)), (0x72940b5183b18914976578606a72598653738974a261242045310, (packedPaletteRows 9 0x544008825c30221411088b8281c1096024ad00))] [reject 11, exclude, exclude, reject 11, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 11, reject 11, reject 11, reject 11, exclude, reject 11, reject 11, reject 11, reject 11, reject 11, reject 11, reject 11, exclude, exclude, exclude, reject 11],
    shareMany (0x203a143949576896487816a06732ab780355a7237654112203540, (packedPaletteRows 13 0x17804ba025490264411210a9020c482e208d088b8424404ad8810c04)) [(0x6920365848a6518549aa48201b589290746b1a957a13231302680, (packedPaletteRows 10 0x130813410a9081c480e20490c058422410ae024ec40)), (0xb56274a84596ab1b759375908a9b5043867921766a31412103450, (packedPaletteRows 10 0x2f00814042920148202408f108a85054210e0252c40))] [exclude, exclude, exclude, exclude, color 0x5ab0341741759b947558a9258a87062448ba972213231308450, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x35984134769b578459160627980275869a687b8214213072540, exclude, color 0x28a0491758b136b54617079382540768b7128ab353412204530, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x47b32564540658399357a807141a693a08769a733712126201540, (packedPaletteRows 13 0x17a008a083d022e601724099105c842e411520428901440961091012)) [(0x4b93256438865079798340a51414b97a78567a395712126201340, (packedPaletteRows 14 0x274011840ba801d202e88174200a085d00a6408512028811c21220a11042))] [exclude, exclude, exclude, exclude, color 0x56497825527a096387b4806159b408679738bb6113232301750, color 0x67432b859374168267b57a086b47980b531a8a2114223035140, color 0x56231476b64a8a35b78a70395b26395a72a5b47012174032160, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x4083159a63a538b892a976b056b7976b0852569a3712123206140, (packedPaletteRows 9 0x9a004c80448422410f20418900c412e140f084)) [(0x361574925aa607b29a60548927839963750846574712341013620, (packedPaletteRows 11 0x4e012e8411402a9205c8806410f12058502c222a0a11042)), (0x47233a81925768a582113a708964a0769536a942b216524403510, (packedPaletteRows 10 0x1e900f4207a0405011e804120438841c40a618130a0))] [color 0x7016243a425768a5b71a2b0b6317397056b9492613524403510, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x45735468996a84733b0146359416083596835b7212179205840, exclude, exclude, exclude, exclude, exclude, color 0x365475449637a13915b8093427269750a8927870126a4215630, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x32549a63459207a764b06738b592a86b3707ab691712115053420, (packedPaletteRows 12 0x8c0225100a8411404b904448126241110448603422221089042)) [(0x35856247a436099647a09b38b23962649a07a4561712115052430, (packedPaletteRows 13 0x11a00ac202d0222601524089104482224097108b84454141e084f012)), (0x36259a4504b873a9428b075a8293756804974b981712113305420, (packedPaletteRows 11 0x35201a880d4206a0835021a8045240b9084c442221150a0))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    color 0x695210843a373a85941a788690569278427607a63a12413012450,
    color 0x2146335218a68a05958630798343796a765409a55871212074a30,
    color 0x47593a12404738051826a9a82a653561798863a73862143079120,
    color 0x572832451816a409a4987936a86153a76a9397544801225063710,
    color 0x42783651939841303a27578a055640965a7a98725a16424026310,
    color 0x9a108543207a65828674519027a6563470812a378236412914350,
    color 0x194738512867803649a0a64325a63a7293063a975842118072940,
    color 0x6378928791a863045a63705149295687524904564113218052730,
    color 0x4615369a9705348a2a94884056758367064a82793812123201a50,
    color 0x8276a587054938a779234a69404563614089a6585411325021370,
    color 0x471036545465973a8a5978a0968a3a70629237893812143201750,
    color 0x37182784034a26574565a960293a5695708a69879614112023840,
    color 0x45273564a864058a619039a737a94970536197a66821212103540,
    color 0x564382047a467850a57163956a236a87295187349801218132760,
    color 0x94a43825092316a77691a57860598658703a37948711242045310,
    color 0x357a16424824a589a9475697839a2650837925687801312103540,
    color 0x842a731663290384957a60955a4290689a535467941127470a810,
    color 0x5723245a9a7684485176387aa4798860435196543801212109570,
    color 0x3427580378a6299143865870592a7a67305869342911a42045310,
    color 0x694738255a2a63097596303178946a8a578964568214212014530,
    color 0x15a38412083675095943a9465a4a795796473a486822181072350,
    color 0x850367814994763a5a923a27505463a089573a892911224401360,
    color 0x4673512665958207a74989a329873073589843673812146041520,
    color 0x9a6728638502891454640a95578a2a13079395a67613162203180,
    color 0x4563123404798571853987a059168867509a69433821234076210,
    share 0x92541b7268a952ab64771830853ab436708248b6b735112063450 (packedPaletteRows 3 0xe401b0813804),
    color 0x194632a7872946748a16a78038a69056378239a19254512103540,
    color 0x24634512377684055a7840983a8697a3a9095a37a712126069140,
    color 0x072a3421435768569718a390718a693805769847a812524403510,
    color 0x637524548419a32a387a86073985a065a79473659712124065180,
    color 0x5a862a04296475a15977984047938358706935816813212013540,
    color 0x3523646a940613a398454078498a5065a98785a98712121205640]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify642_2192 : Classical.choose (branch_form_goal 1 3 [52, 76, 642, 2192]) :=
  from_hybrid_multiple_tree 1 3 [52, 76, 642, 2192] treecertify642_2192 (by decide +kernel)

private def treecertify642_2308 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    reject 3,
    reject 3,
    shareMany (0x76091288375a423929675b4920985a440ba35467a416113308620, (packedPaletteRows 11 0x3e8023100b8406a402c5006241711088484421160a17012)) [(0x51740394852748a9a8b23938a069a52876036457b921135071420, (packedPaletteRows 11 0x2e802a840340829203c881e410d10848503422121093012)), (0x870312565b2b9a70a6b98520989378ab097354674916113835620, (packedPaletteRows 5 0x58407a100c480a1807042))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x482538079937465641b8a67b07b942b57668236512313012540, exclude, exclude, exclude, exclude, color 0x9258943b0538904a415642a9667a3265156abb6012813312540, exclude, color 0x716a372a76b0823562988ba98ab589b634657b8025113507620, exclude, exclude, color 0x48ba3957a94021458a0974893a485780a295362213712013540, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 7,
    shareMany (0x94a35870345867b61a41524960276456b58831977612213032840, (packedPaletteRows 10 0x274015240b91054842a411520458902c40ae1401084)) [(0x416353ba058294945a376580bab9a258a90364b92721162061350, (packedPaletteRows 13 0x9a004c080d0406810d22079083c4426140f09088423c140e084f012)), (0x4683537935a2047964306148a914a98a890b72852721162061340, (packedPaletteRows 11 0x468016a00d4025980448816240b108b8813c280e0857012))] [exclude, reject 7, exclude, exclude, color 0x150360849675878436982a4307918a67a3716362425311a2540, exclude, reject 7, reject 7, exclude, exclude, exclude, reject 7, reject 7, exclude, exclude, exclude, reject 7, reject 7, exclude, exclude, color 0x74328b01942769a7153ab8570875a4a8b3954a5524132038170, exclude, exclude, reject 7, reject 7, exclude, exclude, reject 7, exclude],
    color 0x94228a3505953647878a9447986031647657aa698611323021540,
    reject 7,
    color 0xa17243468928532a7a986598a468a939650435675301173074120,
    color 0x9734826778a519421528a62a309882a9495345675a01134037120,
    color 0xa5165129670432898947a726803aa349870346754723151056920,
    color 0x54823a246379605497a82407683189a05676a7398711523901540,
    reject 7,
    reject 7,
    color 0x317626aa8349583059382842709a785940a474659a21126057130,
    color 0x267365295a792803a8597019782a49881a0437655813156061320,
    color 0x6198a279372463807423a8592aa85465a48436573701176059120,
    reject 7,
    reject 7,
    color 0x28547a3972160823a16945a3248969a856a345764301147705120,
    color 0x7a89057254542689375a8136847019669a0836a99641132031540,
    color 0x38466392a545a379768247148619487507697582a801123201540,
    reject 7,
    reject 7,
    color 0x25132a794a079697214198a432638a27a40347568406115653720,
    color 0x978639a4567341895896aa8257302a75805474566a12261012430,
    color 0x8743925763698732a9845251984015278a9346575401146601320,
    color 0x348928365957a108a5493482a709654035a974367a16221016380,
    color 0x28675788541390269143242638723a9a397364574601145507120,
    reject 7,
    reject 7,
    color 0x4a298535536a94748a612764806147a0857a26899831123021540,
    color 0x592a643272108918746a873206958376398367548601145453120,
    color 0x4583a602485734907a9517649892a86607a391620612513132540,
    reject 7,
    color 0x5a63218708249379534846109aa894643a0346759217252056710,
    color 0x0aa156858927344836723709a153a41794334756971226560a810,
    color 0x3563754696084a479a8a350127296830847745288712156201430]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify642_2308 : Classical.choose (branch_form_goal 1 3 [52, 76, 642, 2308]) :=
  from_hybrid_multiple_tree 1 3 [52, 76, 642, 2308] treecertify642_2308 (by decide +kernel)

private def treecertify642_2320 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    reject 3,
    reject 3,
    reject 3,
    shareMany (0xa89306758228477ab19b3a606528a157690345674612138035120, (packedPaletteRows 10 0x274015804ba084500a6481321099042c242e0a17012)) [(0x607458295615ab816b22487047b63ab907435476b821183304520, (packedPaletteRows 15 0x3e8027100d804aa023c882a408b12058821c40a618110a098484c222a1087042))] [exclude, reject 11, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x6278754b8820659342036546b7a7548034657b5112131037820, exclude, color 0x4565932672a82a197a439968a41a397034675a3012156054120, reject 11, reject 11, reject 11, reject 11, reject 11, color 0x3766243849669518a5307589b71508399475847012124253160, reject 11, reject 11, reject 11, reject 11, reject 11, reject 11, exclude, exclude, exclude, reject 11],
    shareMany (0x4a63382905b87a86b5357986b17a516350775b32272112a061380, (packedPaletteRows 10 0x1340098404c0255009a41010c098504c22261081050)) [(0x15a863727982a5495b837b108a32b036487b21489b45912103450, (packedPaletteRows 16 0xad003e10168101404ba0134c02a44152100902345012240d10868811c241e0847012))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x71458603478068479526975a5374692863b949b521113032870, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x3544691638784379708692865365973497243a7021512105480, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    color 0x81259358673a367094a278730879a1501869a465952a125021630,
    color 0x61942743043a29613a6875678028156a358097a49881542025310,
    color 0x61778264a92a423839a858938569493a506435675401174071a20,
    color 0x417683949473a261981a356780a29566538237948a01542025310,
    color 0x392240489a7681934193756780765a8537083a246711542025310,
    color 0x63874273a249620381a645675a8469345a7a95841701112085360,
    color 0x9744368223381a7996a567802a156065837a29648711542045310,
    color 0x8754904262298a61a83567809a167378650a37642a11542095310,
    color 0x2388526416071a98a9387957046a17356740a4567413221056830,
    color 0x81a455723972039696a87a2608672a8639a346575901145841320,
    color 0x487521398a19280475946034266a3a39680346576a25171073920,
    color 0x9155663672847203a840849a79a484a378034756a821115056320,
    color 0x95824158701286a93853a04914a6965794a437567a02131634520,
    shareMany (0x54a2234189b321a6a73b46587071a8268533b7848b01542605310, (packedPaletteRows 3 0x2700270813480)) [(0x917b5372488691b34b39665870a26815a69362747801542405310, (packedPaletteRows 2 0xb1003420))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    color 0x502794a49173a9868346a65870852369078a73242811542605310,
    color 0x91735672436802494a63856784925359487a29347201112805360,
    color 0x72520a448386137a48656870687913a965097624a411542025310,
    color 0x72520744316a39943a6568706975a3a8690a36848411542025310,
    share 0x387a326479a6216137a568701b259085763a29849441542085310 (packedPaletteRows 5 0x58803c205e01228411408),
    color 0x291407293867193a4a69156870a27567653806848a31542045310,
    color 0x894216374a23594852a7368520a1829169534567960a174701320,
    color 0xa8872733969430674a98570428654039a48649a55611126201370,
    color 0x432958775916209887613463963426a183434657a702175504120,
    color 0x655391a47908793268318406a4268743806364578922115054320,
    color 0x152a71647a284996428620538953254839634567a608171705420,
    color 0x3a64082627389a49a37567808715978536092764a911542045310,
    color 0x977a356268129089614a30942a4531369a8346574102175573620,
    color 0x7569214a820a6894987a5895025a3864a03436573613176071420,
    color 0x2a5891a04352388764a1849079382a16905345764962143061520,
    color 0x2556a34649810a679830185379a1498a360345678a12224095610,
    color 0x238474566478099536a5a903714a3069a37a89173712251012640,
    color 0x857863490364a89573643105a23972679056a5795712218012630]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify642_2320 : Classical.choose (branch_form_goal 1 3 [52, 76, 642, 2320]) :=
  from_hybrid_multiple_tree 1 3 [52, 76, 642, 2320] treecertify642_2320 (by decide +kernel)

private def treecertify642_2816 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    reject 3,
    reject 3,
    reject 3,
    shareMany (0x249870a715965ba673967580b8613763809694821853121023450, (packedPaletteRows 14 0x2b08094404a102501264413208a8a044482e21150c0b84454142a0847012)) [(0xa8041262798b546a919576807b326360894b67439735112203450, (packedPaletteRows 11 0x56100702158048a104502228047104b8812c281e1117012))] [exclude, reject 7, exclude, color 0x74a032465799172b3a9285067b5aba698b617b912133404a120, exclude, color 0x82109596748745867195063872b4836097326a6352412013450, reject 7, reject 7, exclude, exclude, exclude, color 0x76530348a56a5b7252470b47654a71082987a86112326041350, reject 7, reject 7, reject 3, reject 3, reject 3, reject 3, reject 3, reject 3, reject 3, reject 3, reject 3, reject 3, reject 3, exclude, exclude, exclude, reject 7],
    color 0x8560726392746854853a417580a7491150864a499231232301670,
    reject 7,
    color 0x84a057136456377152950784924a862984538691a921213308670,
    color 0x70662534928365395a78a30764a29385a49514a94811272701560,
    color 0x82704a68a346959548a19672401566a08517938a5231223301840,
    color 0x6820963448165a394a8478207a58125074615379a751231302680,
    reject 7,
    reject 7,
    color 0x31a638750467895847272406a5975a64608519a1a521323201870,
    color 0xa940813626a754425373976480754a9508a8179a5761231308240,
    color 0x3240758349a752a56876518a9065471049a984378712182901350,
    color 0x14709293a265476a815a89107562a34078691a878653412203450,
    reject 7,
    reject 7,
    color 0x85aa273626478539458150634997541289a417a86701237301250,
    color 0x794630253975861a498582641065445870981247a321313072960,
    shareMany (0xb64921232a8b545768b7b6a08a24735087679163a643512103540, (packedPaletteRows 5 0x3880bc022d081a8101404)) [(0x731a512925b6946791898760b6735430867942818654312203450, (packedPaletteRows 3 0x3e102aa001404))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 7,
    reject 7,
    color 0x960827383716545947128479a0475a91a084539562a1223308170,
    color 0x28064739a607354652894265183549658745784a8911223301760,
    color 0x9805261a85491773a84249168064536087946937a213225506310,
    color 0x240688377526a93a456673504952a570891a54899a11232301860,
    reject 7,
    reject 7,
    color 0x7606233489752983792578404769858034683516a511221406370,
    color 0x9108323786541a48664971a0465a72a0845a43955672113302870,
    color 0x039651647593a2a1639846793057a48a087387124721565208190,
    color 0x43a6725054a70678591568a996358862049391820712413132450,
    reject 7,
    color 0x3567485607a2864179470358a25840398562a6414812312103670,
    color 0x706a34347185429a7659a4208a459963570253975712621016340]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify642_2816 : Classical.choose (branch_form_goal 1 3 [52, 76, 642, 2816]) :=
  from_hybrid_multiple_tree 1 3 [52, 76, 642, 2816] treecertify642_2816 (by decide +kernel)

private def treecertify642_3328 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    color 0x2803379546435a7a748279826075698160943a695841125201370,
    reject 7,
    color 0x2473346495687a9a68778a53879a5562098a32941801131504670,
    color 0x26935764745891185a73574280496857214836a9a801236032150,
    color 0x29458375742a606a97403465a972416370956987a831152023140,
    color 0x268397577429063a2586312518549579681a56894801434031720,
    reject 7,
    reject 7,
    color 0x304a6129657084a6748563197a9a87674893a4988721312203460,
    color 0x684a27301846929284a27a3590a95844398367545901176763120,
    color 0x304795871285a9a52346a2843093675308a945378421141a07520,
    color 0x2834865a536274a596764a89476a2172540735a29801183031560,
    reject 7,
    reject 7,
    reject 3,
    reject 3,
    reject 3,
    reject 3,
    reject 3,
    color 0x2466383509729248a8475a0676a9117a829a93815801743341260,
    reject 3,
    reject 3,
    reject 3,
    reject 3,
    reject 3,
    reject 3,
    reject 3,
    color 0x573864a0a8307628a370495182618a2a903364579712146451320,
    color 0x943567540479826a719023862389aa98073364578712115503420,
    reject 7,
    color 0x974636358a27a769343518905397806a85484a971721512204630,
    reject 3]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify642_3328 : Classical.choose (branch_form_goal 1 3 [52, 76, 642, 3328]) :=
  from_hybrid_multiple_tree 1 3 [52, 76, 642, 3328] treecertify642_3328 (by decide +kernel)

private def treecertify642_4114 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x41253386a86397580a6a279a79103a9745018697456752125021630, (packedPaletteRows 9 0x9a004c40261013008340838901c42221411088)) [(0x93446126353a870a59679a2a10783a8597019786546752125201630, (packedPaletteRows 8 0x8c201d080e810924049102482124083108)), (0x621487269a430347595a136973a0839587978605546851214012630, (packedPaletteRows 8 0xac4015020a8089208789054302a1115084))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify642_4114 : Classical.choose (branch_form_goal 1 3 [52, 76, 642, 4114]) :=
  from_hybrid_multiple_tree 1 3 [52, 76, 642, 4114] treecertify642_4114 (by decide +kernel)

private def treecertify642_4176 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x6152381275978956a784a6a38949a642476a0834576a40135031720, (packedPaletteRows 8 0x2d000d020680852209904444222204b088)) [(0x975a76a2834661238289152957a8a3421806974357653015440a120, (packedPaletteRows 9 0x138801c023d081e8115204689034420e1407084))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify642_4176 : Classical.choose (branch_form_goal 1 3 [52, 76, 642, 4176]) :=
  from_hybrid_multiple_tree 1 3 [52, 76, 642, 4176] treecertify642_4176 (by decide +kernel)

private def treecertify642_4228 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x8a7561263a9941203234864329a587589418a43457669016707a120, (packedPaletteRows 7 0x2e802a811540259202c881e4103120)) [(0x6742918232a3a5498968a58517092a957318a443576570163061420, (packedPaletteRows 6 0x1b40078407a1014880a4103108)), (0x67a28971432815a271973a5243089a6984985a43567350136064120, (packedPaletteRows 5 0xda007a0414880a4113102))] [exclude, exclude, exclude, exclude, reject 7, exclude, color 0x926472197a310846492a85384287a523876643571805191507620, exclude, exclude, color 0x61897517526a39398a675418a0a269443762a1769a40312024350, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify642_4228 : Classical.choose (branch_form_goal 1 3 [52, 76, 642, 4228]) :=
  from_hybrid_multiple_tree 1 3 [52, 76, 642, 4228] treecertify642_4228 (by decide +kernel)

private def treecertify642_4232 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x28a01934575a86419579a649368209873507686125a761321203540, (packedPaletteRows 6 0x1302114208a015490262093102)) [(0x9280776953531a647a63245279a604a8650438431988a1221105370, (packedPaletteRows 2 0x27008f120)), (0x5018a47632a98415627684a43927084963570819a76763521213540, (packedPaletteRows 2 0x270811210))] [exclude, exclude, color 0x13697874357480268a364a187995a450638649a3a952112205670, exclude, color 0xa830129591849a42a6767528306817506482a7699635421705430, reject 3, exclude, color 0x5949613572a20695546038a24767836a07947a157821341103920, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify642_4232 : Classical.choose (branch_form_goal 1 3 [52, 76, 642, 4232]) :=
  from_hybrid_multiple_tree 1 3 [52, 76, 642, 4232] treecertify642_4232 (by decide +kernel)

private def treecertify642_4240 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x789a621743294180a647895a392152383869a4435675a0171063420, (packedPaletteRows 5 0x59008a0154882a4105120)) [(0x4915927a682753809a52976841287a361a678534567630143041520, (packedPaletteRows 5 0x59009a044d01268045108)), (0x8762419252a47580934987a9362917a6a1867453467650135031420, (packedPaletteRows 3 0x14880a4115204))] [color 0x58943807169230686a9234183737659a621974567a10245541230, color 0x961a6a828557201917943508347a594493743567830218646a120, exclude, exclude, color 0x718392a867326569a7440518a6298915760534768502143431720, exclude, exclude, exclude, color 0x675a41093248a5a3468817291985a37a084543768920165671420, color 0x4a5123869a86755478a7156089352630847179287603412213450, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify642_4240 : Classical.choose (branch_form_goal 1 3 [52, 76, 642, 4240]) :=
  from_hybrid_multiple_tree 1 3 [52, 76, 642, 4240] treecertify642_4240 (by decide +kernel)

private def treecertify642_4354 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0xa6136238045482a798794a5381a702a793759401456971262061430, (packedPaletteRows 5 0x158046a101c900e440b210)) [(0x261364358a5782a905748393810744982105a974456a91262061530, (packedPaletteRows 4 0x7c2035080e4807208)), (0x95687236a38082a47375a67a130494a981619470465241252051630, (packedPaletteRows 5 0xbc009c404488224211204))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify642_4354 : Classical.choose (branch_form_goal 1 3 [52, 76, 642, 4354]) :=
  from_hybrid_multiple_tree 1 3 [52, 76, 642, 4354] treecertify642_4354 (by decide +kernel)

private def treecertify642_4356 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x3955981a7622748398634a1472680a86941a73437656a0159051320, (packedPaletteRows 3 0x161026804b220)) [(0x81553a8976292741a4a2682738490a962416a334756690185053120, (packedPaletteRows 2 0x6840b208)), (0x1634529759898523aa236724198607a812a76334567860145041320, (packedPaletteRows 2 0x1a8109220))] [exclude, reject 3, exclude, reject 3, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify642_4356 : Classical.choose (branch_form_goal 1 3 [52, 76, 642, 4356]) :=
  from_hybrid_multiple_tree 1 3 [52, 76, 642, 4356] treecertify642_4356 (by decide +kernel)

private def treecertify642_4360 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x469263a5058a2784975384813792029398140734765571156061420, (packedPaletteRows 3 0x56102a4805220)) [(0x376a2a150856489729a63715239a048951978643657872134041620, (packedPaletteRows 3 0x1e202a4815204)), (0x297468530a884376962973596127045631a80571958a51224041360, (packedPaletteRows 2 0xf0093404))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify642_4360 : Classical.choose (branch_form_goal 1 3 [52, 76, 642, 4360]) :=
  from_hybrid_multiple_tree 1 3 [52, 76, 642, 4360] treecertify642_4360 (by decide +kernel)

private def treecertify642_4368 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x159a5a8474382179026978328a69a63268731934657460145053120, (packedPaletteRows 5 0xf8805a0454900a4415204)) [(0x47a89296253530789623a88146296217178a3034567a60145541320, (packedPaletteRows 3 0xe011e8411208))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify642_4368 : Classical.choose (branch_form_goal 1 3 [52, 76, 642, 4368]) :=
  from_hybrid_multiple_tree 1 3 [52, 76, 642, 4368] treecertify642_4368 (by decide +kernel)

private def treecertify642_4864 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x2616a2549a982501738a98041273479875a94343765870116564a20 (packedPaletteRows 1 0xd408)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify642_4864 : Classical.choose (branch_form_goal 1 3 [52, 76, 642, 4864]) :=
  from_hybrid_multiple_tree 1 3 [52, 76, 642, 4864] treecertify642_4864 (by decide +kernel)

private def treecertify642_5376 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x7443626588290131379291285072758958193735746a90164645320 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify642_5376 : Classical.choose (branch_form_goal 1 3 [52, 76, 642, 5376]) :=
  from_hybrid_multiple_tree 1 3 [52, 76, 642, 5376] treecertify642_5376 (by decide +kernel)

private def treecertify642_6148 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x0994683523a426718318475a8374084629709575a96a71132205140 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify642_6148 : Classical.choose (branch_form_goal 1 3 [52, 76, 642, 6148]) :=
  from_hybrid_multiple_tree 1 3 [52, 76, 642, 6148] treecertify642_6148 (by decide +kernel)

private def treecertify642_6160 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x453802142399a2186879a4675807a26157863063974a61542075310 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify642_6160 : Classical.choose (branch_form_goal 1 3 [52, 76, 642, 6160]) :=
  from_hybrid_multiple_tree 1 3 [52, 76, 642, 6160] treecertify642_6160 (by decide +kernel)

private def treecertify642_6272 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x27039a546a546186a97578352a05986334078948379821221103450 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify642_6272 : Classical.choose (branch_form_goal 1 3 [52, 76, 642, 6272]) :=
  from_hybrid_multiple_tree 1 3 [52, 76, 642, 6272] treecertify642_6272 (by decide +kernel)

private def treecertify642_6400 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x52467304373854939827951a6208a29627690864a28a81114056730 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify642_6400 : Classical.choose (branch_form_goal 1 3 [52, 76, 642, 6400]) :=
  from_hybrid_multiple_tree 1 3 [52, 76, 642, 6400] treecertify642_6400 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify642 : Classical.choose (branch_form_goal 1 4 [52, 76, 642]) := by
  apply from_cover_form_goal 1 3 [52, 76, 642] [772, 776, 784, 1282, 1284, 1288, 1296, 2128, 2180, 2192, 2308, 2320, 2816, 3328, 4114, 4176, 4228, 4232, 4240, 4354, 4356, 4360, 4368, 4864, 5376, 6148, 6160, 6272, 6400] [0, 0, 0, 8, 8, 2, 2, 2, 4, 4, 4, 4, 4, 0, 0, 0, 0, 8, 8, 0, 0, 0, 8, 0, 0, 8, 4, 4, 4, 0, 4, 4, 4, 4, 0, 0, 8, 0, 0, 0, 0, 8, 8, 0, 0, 0, 0, 8, 8, 4, 4, 4, 4, 4, 0, 4, 4, 4, 4, 4, 4, 4, 0, 0, 0, 8, 0, 0, 4, 4]
  · decide +kernel
  · apply (Classical.choose_spec (cover_form_goal 1 3 [52, 76, 642] [772, 776, 784, 1282, 1284, 1288, 1296, 2128, 2180, 2192, 2308, 2320, 2816, 3328, 4114, 4176, 4228, 4232, 4240, 4354, 4356, 4360, 4368, 4864, 5376, 6148, 6160, 6272, 6400])).mpr
    intro m hm ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (Classical.choose_spec (branch_form_goal 1 3 [52, 76, 642, 772])).mp certify642_772 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [52, 76, 642, 776])).mp certify642_776 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [52, 76, 642, 784])).mp certify642_784 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [52, 76, 642, 1282])).mp certify642_1282 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [52, 76, 642, 1284])).mp certify642_1284 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [52, 76, 642, 1288])).mp certify642_1288 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [52, 76, 642, 1296])).mp certify642_1296 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [52, 76, 642, 2128])).mp certify642_2128 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [52, 76, 642, 2180])).mp certify642_2180 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [52, 76, 642, 2192])).mp certify642_2192 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [52, 76, 642, 2308])).mp certify642_2308 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [52, 76, 642, 2320])).mp certify642_2320 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [52, 76, 642, 2816])).mp certify642_2816 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [52, 76, 642, 3328])).mp certify642_3328 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [52, 76, 642, 4114])).mp certify642_4114 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [52, 76, 642, 4176])).mp certify642_4176 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [52, 76, 642, 4228])).mp certify642_4228 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [52, 76, 642, 4232])).mp certify642_4232 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [52, 76, 642, 4240])).mp certify642_4240 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [52, 76, 642, 4354])).mp certify642_4354 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [52, 76, 642, 4356])).mp certify642_4356 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [52, 76, 642, 4360])).mp certify642_4360 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [52, 76, 642, 4368])).mp certify642_4368 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [52, 76, 642, 4864])).mp certify642_4864 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [52, 76, 642, 5376])).mp certify642_5376 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [52, 76, 642, 6148])).mp certify642_6148 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [52, 76, 642, 6160])).mp certify642_6160 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [52, 76, 642, 6272])).mp certify642_6272 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [52, 76, 642, 6400])).mp certify642_6400 ht

private def treecertify656_832 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 3,
    shareMany (0x315a246397b827b968b20a6897a0467585a481677141521025430, (packedPaletteRows 22 0xf40078803c201e040681152206904548112240108498415c10a58212c0464885241250a06520328819422ca094502)) [(0xa56273979b72429b66302b1b6a2054867b915a678114531305420, (packedPaletteRows 26 0x2b8015a00ac2056042b008b40809025c808e24031083881242826111308486804304118090a0484884a412d1090850729041441ca110502))] [reject 2, reject 2, reject 2, exclude, reject 8, exclude, exclude, exclude, exclude, reject 3, reject 3, reject 3, exclude, color 0x2755331b49a694b8a86a7b8265640857267b807134012125430, exclude, color 0x2a31451938662749a83b1682456807953a18689042531065420, exclude, exclude, exclude, exclude, exclude, color 0x862a9a891174a372547682981a3567347986a76032041145320, exclude, color 0x25661a293a98a26770247912054876187456a78315431304520, exclude, reject 3, reject 3, reject 3, reject 3, reject 3, reject 3, reject 3, reject 3, reject 3, exclude, exclude, exclude, exclude, exclude, exclude, reject 3, reject 3],
    reject 2,
    reject 2,
    reject 2,
    reject 8,
    reject 8,
    shareMany (0x49336715296ba482b4a108ab928054867584b1366820513135420, (packedPaletteRows 17 0xf9007a804d102684134109a024d008e410f12078883c421e20570c00842528129208e884)) [(0x958b2369a3173826a178021a64905487642385676a15423704510, (packedPaletteRows 17 0x13a009c022d082e440320809025c808e21150c0285054212a1056d00b64023011d2096884))] [exclude, reject 8, exclude, exclude, exclude, reject 8, color 0x924624105a6a98834a1563a8290673848a92478135012136450, reject 8, exclude, exclude, color 0x32a92743670635836b69b465b7580941b957281151421024360, exclude, exclude, reject 8, reject 8, reject 8, reject 8, reject 8, exclude, exclude, exclude, reject 8, exclude, exclude, color 0x277458369b397b6893406645038914923784a8b150127521360, exclude, reject 8, reject 8, exclude, reject 8, exclude, exclude, reject 8, exclude, exclude],
    shareMany (0x69ba35948234a5782a6170264713a05762351978ba10423671540, (packedPaletteRows 15 0x2e402688134201a084d02268095204a9012c480e1811088b6805b102d8204910)) [(0x23784581a01a4996a4bb38764ab9205766b3278a7610532235140, (packedPaletteRows 17 0xb9002c205e040e8411220890444811a405711058842c4092110d082b8280c109d8812c10)), (0x48b19a5137734a9ab7826048b6834057652a8b176710523325140, (packedPaletteRows 16 0x8e0026802b20058109a104501064413120a88854422a20930a038415b402d8816c10))] [exclude, exclude, exclude, exclude, color 0x80123562b83b799a134457674986698035928a2154012615340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x893265a73b6a72938a702b167b20548674531976b914531105420, (packedPaletteRows 18 0x238005a008c80460426a0134409a084d0226808120458842420aa0246c1046025a81092214904)) [(0x1725943b3a0984a6725678b1658a40795951a4736762031315420, (packedPaletteRows 14 0x2b00914207a0444882e411112038505c2226105301286804301114090904)), (0x805b291342683a967276a019358547086a4621987634521105430, (packedPaletteRows 17 0x11a009c805c882e4117204a9014c442620890a0a8415410ada016c10b60252811d2216904))] [reject 8, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x57896273a96648973543a718840a63123864742015221103650, exclude, color 0x71a3526484b837a602678a5b87806b9783a6561531421205340, exclude, exclude, color 0x65183767a38976240528624958489b0535674b4124113035720, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 8,
    reject 8,
    shareMany (0x51643827ab6478b48a5270498a6b305769871236ab25113302540, (packedPaletteRows 13 0x3c003c800d0826805722049044c80a6204f0a078444c2099a012c80)) [(0x568439b8127409b76a527a8b1987b0567a3726199325331102540, (packedPaletteRows 17 0xdc006a2035041a8109220490454808e240310888604428221091082a8215b40118814c10))] [exclude, reject 8, exclude, reject 8, color 0xa39041523487a978a9167309638a50762968462142512105430, reject 8, color 0x2169a4978594347829b8183a6150763a7826963015423201540, exclude, exclude, exclude, exclude, exclude, reject 8, reject 8, reject 8, reject 8, reject 8, exclude, exclude, reject 8, exclude, color 0x1854237656598a4789397502689a61916732884031442203150, exclude, exclude, reject 8, reject 8, color 0x57498217408297b416849a48730567836592739623513105240, reject 8, exclude, reject 8, exclude, reject 8, exclude],
    shareMany (0x92a645734082ab54ba67ab34b641a0765152b7986710132321540, (packedPaletteRows 14 0x2740139003c4046102702114402a042c882a409520288601c280e104f050)) [(0x29831945403a587b6894b729b84670756a3972b86710123231540, (packedPaletteRows 14 0x23400b8809a045500ae4111204a9010c4206204b0a0b8442c20920a15012))] [exclude, reject 8, exclude, exclude, color 0x259b137688a49b98677804b467a3653258b7a67010123321540, exclude, exclude, exclude, reject 8, reject 8, reject 8, reject 8, reject 8, exclude, exclude, exclude, reject 8, exclude, exclude, exclude, reject 8, reject 8, exclude, reject 8, exclude, reject 8, exclude, reject 8, exclude],
    shareMany (0x461b9a02850243b843a56789a2b36a984736b984a915012216350, (packedPaletteRows 14 0x1320078046a405d081a810f402191044820e408320298904c441e2045082)) [(0x23a69406580843153745678a72b73b48ab6137244715012216350, (packedPaletteRows 17 0x15a009c80162026a00f404a91044822a405312098884c42262093102684434212e0857012)), (0x93478401650342a7318567789246b98732613784b815012296350, (packedPaletteRows 7 0x4e102a8409220490254482222150a0))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 8,
    shareMany (0x25844327b6949361a07691145ab350a696b973a5a810274752310, (packedPaletteRows 12 0xbc20160116880b42089100c820e409120248813c281a1057050)) [(0x29341356768aa478387041b719445a86056a28430810532275610, (packedPaletteRows 13 0x58409a204d082682174089a024d00ae4103120b88434282e110f042)), (0x27965343648585b6405627b3596a703b949782131810821273460, (packedPaletteRows 12 0x9d0056011e840f408aa024c882a408920258822c40ae1115084))] [color 0x2385637914525ba18705878425064b8761b37a8410632246150, exclude, exclude, exclude, exclude, exclude, exclude, color 0x25961377463a9704621a8156750469497826338810528245710, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x296753472a823943a50695a71560938574a6978011887365120, exclude, exclude, exclude, exclude, exclude],
    reject 8,
    color 0x473812859206947317465a985693806857a9a652a710312215430,
    reject 8,
    color 0x1432635872a893a7961762627a854087685314699a04513105420,
    color 0x2a6638a78935249542a0741848a57740865374655910213137620,
    color 0xa47810259a9815265975398a63978407618a34727634021213450,
    color 0xa299881a6345793547a5706846564873076a98140210221146350,
    color 0x526473a7958296465018977a8646305879321856a810312123540,
    color 0x42893517a320897a6675387a625054867365847aa914231105420,
    reject 8,
    reject 8,
    reject 8,
    reject 8,
    reject 8,
    color 0x351872907a29689274385034485a9a47985354766a10231415720,
    color 0x216871593447013864a64928a748653675a198678a03521205340,
    color 0x70326a8591a5942791a9627145634a807864937a4813025526310,
    reject 8,
    color 0x84456129682a975398a720383789209a37474365a710156651420,
    color 0x955221814278694a9658a7903467837566983712a604321103540,
    color 0x239857061a45987823489267645364a97a6789340411025526310,
    color 0x8439a179a25730291562066879305684745631877312413084520,
    reject 8,
    reject 8,
    color 0x2736418379085973668a93a697204586784125679a15412204530,
    reject 8,
    color 0x28976543405697a549802674418367a857a619388a10123321540,
    color 0x6946527a53084671894567289a79705483a189248413012215360,
    reject 8,
    color 0x027a58a396473617a8796047835638042213985aa412415508270,
    reject 8,
    color 0x096a752385163864793624427387452802a35497a710aa1412560,
    color 0x5478a9a03794459676985a873160647982384567a510153638410]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify656_832 : Classical.choose (branch_form_goal 1 3 [52, 76, 656, 832]) :=
  from_hybrid_multiple_tree 1 3 [52, 76, 656, 832] treecertify656_832 (by decide +kernel)

private def treecertify656_1296 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareSome 0x973351824625870925698a8946a04687561957b8b724113034520 (packedPaletteRows 18 0x720138047a103d020e480720839010c4802108908268213404ad9014c04a5805281292096884) [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x4588901a23a17982936776549a7680342765ab7162425054310, color 0xb74025837a8297054663b7a4a3681b28693ba4a110552123870, color 0xb2168a4ba48031975274628305746835a167b86520113374520, reject 2, reject 2, reject 2, exclude, reject 2, exclude, reject 3, exclude, reject 3, exclude, color 0x48751932057861a8756364a75b9068a16943879224113304520, reject 2, reject 2, exclude, exclude, reject 2, reject 2, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x175a44935463a5799861a370892a306752198746ba22114062530, (packedPaletteRows 15 0x36101e840f408890454812a404910808822c2822110b08236205ac0214816940)) [(0x549ab2839b837405765933a9b317a05761a956b26711024241530, (packedPaletteRows 19 0x27000b20114404a040501128055300892054882a4085120b88444301e141308888284410a16008a40)), (0xb46837852a543a0797635328184960576a9128676711024241530, (packedPaletteRows 16 0xbe005e802f200b840bc08050112805122089023c422a20450a058215404956012a40))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x6199a83284079378257384319605678451762ab516024241530, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x63443025895678921a6b701796aa856302a873467a11224043510, (packedPaletteRows 15 0x5e04229007408490454812624110a088445c1416085701256022ac02d4092904)) [(0xa28140359a57687592b67043897359760b6375498211224043510, (packedPaletteRows 17 0x15a00ac8036042b00894082a010c88064117202b8811c212e085701286025ac02d408c904))] [reject 2, reject 3, exclude, reject 6, exclude, exclude, exclude, color 0x35b29486709159a714746823796710936a279a6123542403150, exclude, exclude, exclude, exclude, color 0x82a4395385678b51296b014936596a938b54aa2011224043510, color 0x24b14350856789a6253603b665980b823694ba8711224043510, exclude, color 0x274856a3b5616729437a31956804379a3b64257011025243610, exclude, exclude, exclude, exclude, color 0x429738176569164a1375a3798634906752348b2010225853610, color 0x27b53045678a2178980138b6368a078526a4767411324023510, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 2,
    reject 2,
    reject 3,
    reject 3,
    shareMany (0x2533b14785b2604ab3897aa275676108968a731b0810532627150, (packedPaletteRows 13 0x138104a104490124409120a8845c4106141508888283404919012c40)) [(0x2849b7514326a036a2b0785ab86a635096b43a911815214045320, (packedPaletteRows 16 0xac023d202284114048a011c88264117140b88234409e18070a078443c211e104d012))] [reject 2, reject 2, exclude, exclude, color 0x95a78641503a9a85273684987a0879652458927114221604530, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 6, reject 6, reject 6, reject 6, reject 6, reject 6, reject 6, reject 6, reject 6, reject 6, exclude, exclude, exclude, exclude, exclude, reject 6],
    reject 2,
    reject 2,
    reject 2,
    color 0x174596244383507a6a51897496237082675185a98629013312540,
    color 0x306289156795370a589637284738184a67524a86a914021124530,
    color 0x6732891535a2563818a62a8694754078649371a8a702413104520,
    color 0x8a397325694920687849a5a124685045813634576510276173920,
    color 0x325794a58704a38619a63829a62796809918245a6153114402530,
    color 0x436a8237570186595239889a45697a0137948a316210224147350,
    color 0x36904823749678a35645a44371a2189607a59618a810253152640,
    color 0x4385a1396590786985397386374057468a1627587124112204530,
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
    color 0x245a77960478a21a965839a329856978098413576132114043520,
    reject 2,
    reject 2,
    reject 2,
    reject 2,
    reject 2,
    reject 2,
    color 0x2582345436097685739a8683a831990675179a429610124421530,
    color 0x274558316a04879385679693867726905a4128576131214042530,
    color 0x28590643a4785661a95920793188356a7a6289474713124023510,
    color 0x746258a30a5814493659363694a85a032285793aa712771102560,
    reject 2,
    reject 3,
    reject 2]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify656_1296 : Classical.choose (branch_form_goal 1 3 [52, 76, 656, 1296]) :=
  from_hybrid_multiple_tree 1 3 [52, 76, 656, 1296] treecertify656_1296 (by decide +kernel)

private def treecertify656_1344 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareSome 0x1a8534522976857298194bb37940456783941a788720013134520 (packedPaletteRows 17 0x15c00aa1055042a811540459105c8216404d0c028441c10999016c04a5803281292092884) [exclude, exclude, exclude, exclude, exclude, exclude, color 0x527894176b39483469165ab237748b699584706130012125430, exclude, color 0x5896aa4223349269849abb23954850174537603110863165420, color 0x94a13a286164783a193962795a5674586942a78010532235410, exclude, color 0x6284a51375986654378732940397688467921a4150012123650, exclude, reject 10, reject 10, reject 10, reject 10, reject 10, exclude, reject 3, exclude, exclude, reject 3, color 0xb52654318b7a72b82463b849046785784365b68110023324510, reject 3, exclude, exclude, exclude, exclude, reject 3, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x216945814a8a73b46797524938a960756a9235186710023325140, (packedPaletteRows 16 0x9d000d0822481722099025c4816211510248605c2812110f012560842c0114816910)) [(0x3a7281b9455640745386480791b46067583162b9b912332071540, (packedPaletteRows 17 0x15c002d002e102a9015420aa084d022a809540229040c44222053088582142c0194814910)), (0x2179358145654938796a9468b9842065783627b17610032231540, (packedPaletteRows 20 0x2c2056042a8203408b9044c8126404b120a8885c421620490a0b8444420aa0a15012460852c0114816910))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa2b956843a56b5276863a746317734a5b17b35420710021123560, (packedPaletteRows 18 0xb8013a008a084cc026481322099043c8126405712048444414220252c10460222c0252210904)) [(0x76226183493083a72530a8a5896057468b852a769a14721105430, (packedPaletteRows 17 0xd420aa045d00ae404b11018840c40921409082b8215c04898216c04b58022812d220a904)), (0x642851a237567a45629537a8b45986370b3762480710a21183650, (packedPaletteRows 21 0x9c004a4025041280974028920448826408310898820c408e1113084b8415c10ae0252c10b6021a810d2214904))] [reject 10, exclude, reject 3, exclude, reject 14, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 10,
    reject 10,
    reject 3,
    reject 3,
    shareMany (0x264984381542a765157168ba32636589a79a45630810072273410, (packedPaletteRows 16 0xba041d0126481322099043c80a224111083882444092141708848421b202d8208c04)) [(0x24359b4765821842a37269a59b8761a8989b761a0810045657120, (packedPaletteRows 18 0x2f10174804a08550212804f20459014c480e2215108b8600c282e108705038091b202d8206c04))] [reject 3, reject 3, exclude, exclude, reject 14, exclude, color 0x375584621789b342682344861b0648b534657ab120031176520, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 14, reject 14, reject 14, reject 14, reject 14, reject 14, reject 14, reject 14, reject 14, reject 14, exclude, exclude, exclude, reject 14, exclude, reject 14],
    reject 3,
    reject 3,
    reject 3,
    color 0x854760149a129a8391a737606285345697082947a713512025430,
    reject 10,
    color 0x179a22354a5896938a77296a17954678031468a58604331015420,
    color 0x92664a273541288a934587933981a7a4389354760710061165420,
    color 0x2a837158415627459a67139096a38374662173a88a04512023450,
    color 0x98572683a73165a39764629a6450395a82a813955710021128360,
    color 0x951877236324976543a4186948a037a6848692a5a810052253710,
    color 0x92542638146a8637978309189a70476585914672a731521025430,
    reject 10,
    reject 10,
    reject 10,
    reject 10,
    reject 10,
    reject 3,
    reject 3,
    reject 3,
    reject 3,
    reject 3,
    color 0x4129376381302746837a06a86750567846512a789854221015430,
    reject 3,
    reject 3,
    reject 3,
    reject 3,
    reject 3,
    reject 3,
    color 0x65384217a90641289a494a57a47957a0851673828313023265140,
    color 0x3a43752568a459879135679678208463762891342710012146350,
    reject 10,
    color 0x046756aa753837412893704583692608328947a1a31251a106250,
    reject 10,
    reject 3,
    reject 3]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify656_1344 : Classical.choose (branch_form_goal 1 3 [52, 76, 656, 1344]) :=
  from_hybrid_multiple_tree 1 3 [52, 76, 656, 1344] treecertify656_1344 (by decide +kernel)

private def treecertify656_2128 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x51864320a9b459b7a9152b768371a06572ab95637631024243510, (packedPaletteRows 11 0xd201288073006910348222211108848211404a1a014b00)) [(0x9142b8301b24a7583567aa6b79a260756584a3616712034341520, (packedPaletteRows 14 0x274011900ba400d0222600522088904444222111104b8605c281e110b082)), (0x495a75a0183674893ab97216b483a06571862b577613024241530, (packedPaletteRows 14 0x2780134109a044d01268055240391054812a404b120b8843430221416d00))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x5266a7a20998304a483b8544b958b15934567741321a6065320, exclude, exclude, exclude, exclude, color 0x9473a209586026a143a95738a90576215869786113442275130, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x54614827391b0a562953898a7a9620567a7895466712034341520, (packedPaletteRows 13 0x7880ba2025022e480522019040c80a22811108b8601c20ae0856c80)) [(0x23485573971604a5a96b21b8ba16305764692b7a7613024241530, (packedPaletteRows 16 0x8d004e200e84112408910448222409120258902c40a618150a098444c21060250c80))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x8122586395498b06a937ba7348507676b945297013124421530, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x48689312704b527619a369b2780576143a76b67532014143520, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 3,
    shareMany (0x354b8095308634678921ab7634ba6192729471b64712054261830, (packedPaletteRows 15 0x4e202b008b5005a102d041680572207904548122209110298604c222a1096c04)) [(0x324893056b14a749b78a751a26976890465741985712351026430, (packedPaletteRows 14 0x2e88054202a021500a2481120869015c502622010c0b8213404ad9010c04)), (0x3046a375658091475289a5b586286947a21789461712331206450, (packedPaletteRows 14 0x230081410ba0405012e4115140489054422a204f0c048503c22119012c04))] [reject 3, exclude, exclude, exclude, color 0x758927a90245861a934a036785a946303546785113215067920, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 3,
    reject 3,
    shareMany (0x3b7593543048b728a491566217886a40147256a8a712057621430, (packedPaletteRows 16 0x8c025d20028817420ba085d022e809740299804c5026221310888824c40961403012)) [(0x396574a485019724981b3615726467802863b9470712035236410, (packedPaletteRows 14 0x2b10154809a084d0226808b14078902c302a1415088a8425420960851012))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 3, reject 3, reject 3, reject 3, reject 3, exclude, reject 3, reject 3, reject 3, reject 3, reject 3, reject 3, reject 3, exclude, exclude, reject 3],
    color 0x8679351274a830485245a1567a296a69807364970512013136420,
    color 0xa814823750625607392a57a46419854698a3a6989712331014520,
    color 0x967764521a82a903a389689a51384085a69453673411274075620,
    color 0x784582351a73076812985064a1479590a4a693589661223304510,
    color 0x527720318839547a39a678a44654963a0a8196376116521028350,
    color 0xa712804317892a8446589a6597a4367903a469715916312023480,
    color 0xa41231825969a68a69370397142645708539a1783602431874520,
    color 0xa46389072179852a8a24952869a587359a4345670514016167320,
    color 0x7498346116503687685299a0317a48790a2498562a51223034510,
    color 0x4027398468385a01362792a54655a9837975a438a716021124360,
    color 0x42a51792695960a8789521a76843508671374a568602314413520,
    color 0x62983804413072984567569a6755a6739389a751a514012123840,
    color 0x7129845153697438461a792a57845068764239858901032325410,
    reject 3,
    reject 3,
    reject 3,
    reject 3,
    reject 3,
    color 0xa936475827508986251602419a60548672859a673911423a04510,
    reject 3,
    reject 3,
    reject 3,
    reject 3,
    reject 3,
    reject 3,
    reject 3,
    color 0xa25849457083762a651840731899657a039428576911223034510,
    color 0x593a6412452765089a687839271a90756a8971460612034431520,
    color 0xa475036155948027a4941a3297486329a68357a99712615026840,
    color 0xa345469463590a593a187572a8526089368237410712014126350,
    reject 3,
    reject 3]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify656_2128 : Classical.choose (branch_form_goal 1 3 [52, 76, 656, 2128]) :=
  from_hybrid_multiple_tree 1 3 [52, 76, 656, 2128] treecertify656_2128 (by decide +kernel)

private def treecertify656_2180 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x97338406145a2487257a86a989a560657a892537b712013136240, (packedPaletteRows 12 0x5c203d020a44072084890244206140308258283404ad8808a40)) [(0xa8937264179b1a067a984452b315950b764598370412043235610, (packedPaletteRows 15 0x47000f40114408a08450222808d202289014420a20430a0b8444c142d880ea40)), (0x3670a52974a90b351b57a8a62348bb87695641724612314102530, (packedPaletteRows 15 0x35201a840d4089a01148202409514058823c22261051050a8214404a58810a40))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x76349578a8039a4167982317258950256497a04112043235610, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x3ab8264717806b7a844528375a50b7645983704112043235610, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x436798531209b69824725067b48955b07a752b386213421105340, (packedPaletteRows 14 0x1f4007420aa013c822a405710888825440a6140308818415410aa0254c10)) [(0x5088725346a409724b89b3466b981b96717b63283612531105240, (packedPaletteRows 15 0x4e042a88014100a0214c0224811204988854301e1409088a8285410a60246c10)), (0x4357a8b31204989824a2705ab98a55a07a7529386213421105340, (packedPaletteRows 9 0x742079203c881e411312088820c2206104cc10))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x5923743a47a408ba92667589814650869168593a2613221015340, (packedPaletteRows 15 0x4f002e841340879801c881e280f12078843c411e20550c0485034142da016c10)) [(0x52340495b794707ab26875ab6178aa89b16a35293612331015240, (packedPaletteRows 13 0x11810ba40248812410111068840441261817088b8414414220252d00)), (0x41857b32ba64a039a820569bab845857092b583a2613421015340, (packedPaletteRows 16 0x7c803d4006810340239104c809a280f12078883c421e204d0c0b8504c209a084ec10))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0xb0374584157681ab37a6210867a28b395264b67215334402510, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x384ab24175920a6b8a7065841764b53792ab38179712381053240, (packedPaletteRows 11 0x47001a841520859023c501a2417110b882242825880cc10)) [(0x35428296a5376018a74061487a9386980b76a1294712315059230, (packedPaletteRows 14 0x2b080b4085a0114882e4051102a8603c222e1055050b8215c04918816c10)), (0x364a9853759b06ba36846152276ba0b5a15427388712047241360, (packedPaletteRows 13 0x1404792054809e281312098884c4226209310258502c22061052c40))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x34756a559311837926387b952767b98164b2947012445206130, color 0x3482665807953698b6102a75861ba37ab413547012447251360, color 0x241094972857b961871909634265b05271863ab353412073540, exclude, exclude, exclude],
    shareMany (0x541a8403633b94a575824278a86b7075696b582ab712013216540, (packedPaletteRows 11 0x46400f080940819100c80a22093102a8444c208e0853012)) [(0xb416a9246837025a259748b49a785075656837ba7512013316240, (packedPaletteRows 13 0x17a00ac801e1012811530019100c80aa240110438603422220a0b012)), (0xa6933407487954b32415758289b26075613a958bb512013216740, (packedPaletteRows 9 0x159007c203500a6441120899021c4212110f042))] [exclude, exclude, exclude, exclude, exclude, color 0x982554219064b3579b60743697ab7836a7b9273112413062540, exclude, exclude, exclude, exclude, color 0x805a4193549786a9a7380623a9a905182745671232114402530, exclude, color 0x3916804ba48297b92447b547380756268973a8aa12013316240, exclude, exclude, exclude, exclude, color 0x80b268a35a956541b8742b387467501673b85a5412013217640, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x451765399474803982b087b6b864786b0a2576392613221015340, (packedPaletteRows 16 0x4c082d2016820b4085a0255008e4403208190134482a20530c098445420aa0855012)) [(0x56340a3798a96472a46894204a197b9651528a362613521015340, (packedPaletteRows 10 0x23020f4206a045d010e441720408824c28261051050))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0xb069783924761872932465a45679a03542a97a2135021145360, color 0x42653529a7460897b5749a61985798138765236012331012540, exclude, color 0x421573234488a39678549a89575978978a52363012a31015240, exclude, exclude, exclude, exclude, color 0x52a0b32899778ba49754b1a78ba7853b17a2863412331015240, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x41972260497893a475408a854957869a7853262313a21015340, exclude, exclude, exclude],
    shareMany (0x348556936493077692b26578b71861079a8435210712054241360, (packedPaletteRows 14 0x234009408aa0144882e4111204a9012c482e211510298444c20aa0855012)) [(0x3a640b75450389265a4164279b74187a55317628b712063231540, (packedPaletteRows 12 0xaa4055102a82134088a0255009a601320889024c4202208f0a0)), (0x365476a34591089a82726487857a9b8391ba36290712065253140, (packedPaletteRows 10 0xf020d42099105c8116404914078823c40921803082))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x372595b6498309862764786b534578a34782517012113045260, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    color 0x452783106a40792838349137562a37668a465a849615012125430,
    color 0x7415609638245870a9257927863a149637a892a32815421013540,
    color 0x47a38a521693597426a976831368a507691548678201224401530,
    color 0x90574432646a38953651721980872a65a078a547a812314102530,
    color 0x5498628a37045918a84959a3676a4607532579687213221103540,
    color 0x529438a377948023a9601496a5846706536219a86712513105240,
    color 0x7155346218a3602a987694a787a9606753987a51a291223031540,
    color 0x6512376592498a068a924784a23978a078434756a415113037520,
    color 0x213a48758536084a9a7247a8655931646461a9726701023231450,
    color 0x93647283a58401a9718532896545667905a692370511024246380,
    color 0x3a549841786735048679a49a17869506791356870621023231540,
    color 0x6817a43902495268456389a0a638757409a624752713112053480,
    color 0x3148960343a927a648567a9428146056772518639851032721540,
    color 0x5078a429413280672367886a199675a69a843657791321550a320,
    color 0x321885a7476a54399831a5702879a48361429376a402114602350,
    color 0x50699a867138970427839a12464566a474321a588413025521390,
    color 0x2875380452035967456a612446a98798a6a273899a14013312750,
    color 0x2a759a51484907648727864a1348650768162a590631023231540,
    color 0x475a323a974058a95840964a81497507628975316211223301540,
    color 0x759224758a619802586a33826446a97a078436570619031317520,
    color 0x714538476883509a579a4a49262a8676596215781602113302540,
    color 0x246798637a367109589724a958546058aa3428578913021214360,
    color 0x944361953805378aa19757a98a239576015827467822114042530,
    color 0x23688793485a6702546a476874a23904a3a157490915012213560,
    color 0x95524731788a04a4695649a71a48906753796a518a21332021540,
    color 0x19859a136254707695807348a872957603a285962843112063540,
    color 0x933485a9854a072689542a79789a6057657628316711023231540,
    color 0xa8344a27675309842581996284a9576509325178051201313a740,
    color 0x387a2540459480a23678409a6a871579a96518230612631135240,
    color 0x4325a638647a09a6981862959572670855947a310712014142360,
    color 0x53a4964805481a27956860293a479710396a81276712564203150,
    color 0x457346572403599a18336928639a88670a5894710712015216430]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify656_2180 : Classical.choose (branch_form_goal 1 3 [52, 76, 656, 2180]) :=
  from_hybrid_multiple_tree 1 3 [52, 76, 656, 2180] treecertify656_2180 (by decide +kernel)

private def treecertify656_2240 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareSome 0x4297316983048b9ba425b8a6ba58960b5a5637293621431105240 (packedPaletteRows 17 0xfa005c083cc002480f22079043c81162203108188144282e110d084884104142a084ec10) [exclude, color 0x852374967320839b4163706a627968b049b87061545121a5430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x80a9574317263827465a054a86a6052915a8767124813305240, color 0x3a841970526b3a428745067981568721538767b124331065240, color 0x567a81904295a3542649803a28739a683476574131241058620, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa473b0129556876259a7802a468893a5b1b7834ab132114043520, (packedPaletteRows 12 0x4e00460126900d220390404411a141308898412c109d808ca04)) [(0x36425a5189074b5278a93aba84216897071a64354721654036120, (packedPaletteRows 14 0xf40078046a0414902e4101140a8822c282e110f08208283c04a18092a04)), (0x347a402189568761597b301a7369ab35025683477961224043510, (packedPaletteRows 13 0x114804a0454c02a481522099025480a2141108888425c142e024ec04))] [reject 3, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x324453060786aa57929608a26756987a7a95807121341143520, exclude, color 0x7365b472a402882a34657b670a786b983a614a8123051156320, color 0xa3874094a876a45656169372012a472583147b7123053152460, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 3,
    shareMany (0x3548b8a67349672419617b1a7640526ab29358644712583035210, (packedPaletteRows 13 0x13810ba802d02224417120b88404410a20550a0084254209e0848c04)) [(0x36442a8571505984715368a7691960a84b8356470712032236410, (packedPaletteRows 15 0x4e012e804f24099025c809e280510828814422261097082b8215c04ad8216c04))] [exclude, exclude, exclude, exclude, color 0x3542866893aa7b2161b1a84745270a7345b8ab7012563035210, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0xa1309406578872168609263856a8073816547792523144a3520, exclude, exclude, exclude, exclude, color 0x3244679a3809a71405187b9a8679a068a7294b7121643036210, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x4b05637254a049269ab97a4675b1a8a5613687253621331105240, (packedPaletteRows 12 0x9c085d402e8813410ba013c8202408d108285044212a0853012)) [(0x406723a154b8a419478a57809586770568659a133612932205140, (packedPaletteRows 10 0x130217440692034882e280510828810c282e0a17042)), (0x431b28b58409479763175096ba94550a9a57631b6312a32205140, (packedPaletteRows 11 0x2604229007410198014420a20510a088444421221055042))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x8a75b414058671b8a393780b1a2748259364a67021235352410, exclude, color 0x963430a032467a19266a05918a70584526789ba121534745210, color 0x2684602325897456975aba9637078547358217a131042143860, exclude, color 0xa8b741a375032627b40658429468405643567b7131271608320, exclude, exclude, exclude, exclude, exclude, exclude, color 0x53a064745a76b8a95bb36a842a9580238165767121231032540, exclude, color 0x5092741458b76b827b09ab94389a5b365a92161123613305240, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3675947259a860158a786b4298a06413b2b45817b712372013590, (packedPaletteRows 14 0x27200d480aa2035081a810d402a9204c50262413110484404212a0a15042)) [(0x36a524b64970b8b81968349375b567408148756b0712012215630, (packedPaletteRows 13 0x7a005a0254c02a4815220990454812a40451082881242812110f050)), (0xa494021573587627a95830196783758a9b238a476961224043510, (packedPaletteRows 11 0x1e0112811740299200c82264041104b8815c20960857012))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3614b59a80745b9717638b47826a5960b25367940712032236510, (packedPaletteRows 13 0x158048a2025022e6003240190454812e2115104b8812c28121111042)) [(0x3464257310b98974b95b83b637856710aa58b1640712042265130, (packedPaletteRows 12 0x9c082520228415402691054808a210510258423c20aa0853012)), (0x35942b7307138a67b15468b6a51a6b709493a5676712042245310, (packedPaletteRows 15 0x4e800f00814408a102d0126601324089104c82222405108288144281e1115084))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x34846795b935a116758a6125650738283967457012042246310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    color 0x3265172540883204163787a9a9762674895a98679a14312015430,
    color 0x827410532a65763a58776940618795489a0469589312331014520,
    color 0xa87623814596751a968429751a4934a062387a464901327023810,
    color 0x3a16524034981a497688675476493073819598635812052273140,
    color 0x93a43027157685a9568871a01469a589352a89462661224043510,
    color 0x534410782a7685a27682619076a985a10695374a8a12334041520,
    color 0x415725a294a06895606a473641798703583176526721321803540,
    color 0x97a376585240298693a21948a8529654a08346750413017175320,
    color 0x814475233556876a918798a0a9187a3692759a439201224043510,
    color 0x4392a85902816a6a82795860456567308a6435927213124045310,
    color 0x9344a325075678291657808169a76a908a5876496211224043510,
    color 0x731436825aa960456097a58597398675062839742512142043610,
    color 0x52832a3886567496564a9719a4793075aa7519424701021123560,
    color 0x2587361904926aa9583846704a827637408346757911251054320,
    shareMany (0x8365541b207586ab68519a20487a9379892a36476201324473510, (packedPaletteRows 4 0x8c085d080e8113402)) [(0x752b9463496785b8615361b01a9835b788352a492801224403510, (packedPaletteRows 3 0x4e400f0215408))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    color 0xa286847a3173019a4674109a45607683a59728466215225508310,
    color 0x85360214347685978697804a396a5893092a654327112240a3510,
    color 0x3769184a42978a4362759aa36595408679872a466201321105430,
    color 0x342a590a5687a578997860614a7783506879354a2911324043510,
    color 0x947856026a0369a237927841491a5316984437568a12075514320,
    color 0x82154a13536875a569793a80369747a687982a462601224403510,
    color 0x23486973950815349a27568a546a697035a628398714021216340,
    color 0x844305219a5786295a798073a98a65730389754a6a11224043510,
    color 0x3468278357469054691567791a305349a8a75413a912082213460,
    color 0x78231634496554a2639207a58938460a76a972489201521183650,
    color 0xa4160925578626785781a04931883597068a37499231224043510,
    color 0x3749520256879a7656a98084197783506256a947a611324043510,
    color 0x7a05638151a69443698985a084a27075629873163612432205140,
    color 0x237594620945a85a8377a9319548641056847315a712672016890,
    color 0x23a469643078975a8568298924a75a80945637a10712014156320,
    color 0x43a4250879a32579a356706a985567309812635997124410162a0,
    color 0x6423453a9580a318775864579a646037886a94710712012216350]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify656_2240 : Classical.choose (branch_form_goal 1 3 [52, 76, 656, 2240]) :=
  from_hybrid_multiple_tree 1 3 [52, 76, 656, 2240] treecertify656_2240 (by decide +kernel)

private def treecertify656_2308 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    reject 3,
    shareMany (0x45170836a28b4973b965879026ba99750a3867523612413012540, (packedPaletteRows 14 0x23080b480ba10550086440520819015c481a18170a0684244142a0855012)) [(0x481535a267793b0ab46950b6927435a90a937b526312413012540, (packedPaletteRows 13 0x98408a8045202288114208a04450122804322019014c221e0a15012)), (0x452307b9516a4530b874679b19a63869ba3657913621423021540, (packedPaletteRows 15 0x4e2016840b404aa011488064111204290104442a20530a0884254209a0a15012))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x3075605a8485971971b663046989a0b249367a9112234342510, exclude, exclude, color 0x471658293b890a45b609a82b4a59ab9b3a85263312413012540, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x5923ab764284607398b47a0bb615a078915697233612531015240, (packedPaletteRows 14 0x128213408a98014882e4115140a89024442a20510c068503421220a11042)) [(0x481a5342740ba69237a65a04b97657560a6593273612931015240, (packedPaletteRows 11 0x45402290114208a0845021e809140219040c80ae2117088)), (0x59230378427496489a3b7460a6147658017659233612531015240, (packedPaletteRows 13 0x11880bc084d04268113404291054822e22110c088444420ae0a17012))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3595647804739626b39468127918bb083136a785a712057251340, (packedPaletteRows 8 0x9d002d082e8093204990104501a21050a0)) [(0x349567aa84b106ba685569b276492108b25b19a80712054243160, (packedPaletteRows 13 0x7a008c201e0422880940299204c881e4113204588844301e1115084)), (0x347460b90586975693aa69822a17613a8b7812348712047241360, (packedPaletteRows 14 0xf40158104a105d0096440b120a8882c28261113084984154142e0855012))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x362aab90b75365398171068ab842850a975a246182314102530, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x37699143a805a368450362684aa816625a49887012259452130, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    color 0x65228497031954037a79587a083618a70658569a8911423321540,
    color 0x85a022744596479a96a82a4260386a17056385796713321103540,
    color 0x845367942987a953a352737891a345076168a5496401124201530,
    color 0x26557a03943a987278a23482169728a8a96346570614015154320,
    color 0x72835a49a3896a755a789429601743656612583a9301123021540,
    color 0x976a24284587905a247a80a87414650671a592366831123301540,
    color 0x46319375a9954a06578721938a3615067a8425760721024241530,
    color 0x379149856553808476927146a697150676a328790841023231540,
    color 0x78904a62a595673453a816107832847a756498a24612314102530,
    color 0x5a30495217485769749368764082460a8926751a3612331102540,
    color 0x649133558174096338a79a788649705769a68251a721024241530,
    color 0x8249a5436807a862967a57844653960755129a367112113305240,
    color 0x3941504281a83646a2982a74679840567a3895717651023231540,
    color 0x842470253a961832a73966984a26a893968364570715071514320,
    color 0xa94868a2535967347a92846078813975617659a23701123201540,
    color 0x459590628381a37576829a274945668a4314a7680a13021214350,
    color 0x9576a072536a148945648a677832a0987365982184130522139a0,
    color 0xa1264528749a319786a24986684a35076361928a7801523305140,
    color 0x4a98475337648a81679918a027364057612a38566352213012540,
    color 0x9625526623719a088a93734892a5189048a345674a17031715620,
    color 0x5a34468a287639a5876542847091a375615723866701123201540,
    color 0x36670934a8a105875a8622947645685a373125989514021214360,
    color 0xa35887a9543609474865292a7936105762619a876711023231540,
    color 0x743198225a0854a75468a7565287360744396821a213012613450,
    color 0x53966248744890467817850a39a7507562815936a911223035140,
    color 0x2398523a347568897a6a984016473056771a85926741123091540,
    color 0x63847485358a90a4659296047a9620756523a7689a12113032540,
    color 0x73244a9652370854865194869837a59a8a5761920612013132540,
    color 0x4a28385597674082a739630875691609aa9318270312431165240,
    color 0x73650638840796459a35641291a87398a2a17938a712057251360,
    color 0x7365a9484509735a492261483468aa98586537290712013216540,
    color 0x54a3963485a302981452658976a5840693986a410712013216450]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify656_2308 : Classical.choose (branch_form_goal 1 3 [52, 76, 656, 2308]) :=
  from_hybrid_multiple_tree 1 3 [52, 76, 656, 2308] treecertify656_2308 (by decide +kernel)

private def treecertify656_2320 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    reject 3,
    reject 3,
    reject 3,
    shareMany (0x351564924693074b639738b98738607b5a7b58690712021215630, (packedPaletteRows 15 0x460116820b4088a025500924403208190144412a20450a0b8441420aa0855012)) [(0x361495b853a679b48a27a349a875687042796a4b0712021215630, (packedPaletteRows 13 0x7a008c4035201a840320859020c80a62409108988244302e1411082)), (0x2903432a5257686a819b70186748705a3369574a7a18124403510, (packedPaletteRows 9 0x135009a084d022680950c0685054222e0a07012))] [exclude, exclude, exclude, exclude, color 0x3294165546b0875689874a389269745827b3947012153032610, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3575081b14087546b92639876b99643582943768a712027263510, (packedPaletteRows 11 0x4e0116840b402990224480220970c048505c212e1043050)) [(0x4292a15303964a1a8b980b74a9b578026b6138596156413302540, (packedPaletteRows 13 0x13a002a0815020a804f20899025c809e2115104a8810c280e1111050)), (0xa257b914357809683a58a696b4372095a15a2b470b13014472530, (packedPaletteRows 11 0x56102ea0074402a0815021a441714068905c411a1403012))] [exclude, color 0x4b059a75758362396867036417760a5496b2aab112321204530, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x3765048461aa418b198658a3458370235b47ab7012726263410, color 0x346925473607b543a099517685371916937b567012426251340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    color 0x65743985213340a65a4819988a946752608673a90812013172540,
    color 0x954637a581279083a82373064391a057849679582812421104530,
    color 0x23496a95657802344a871685749798a0312368740751012126350,
    color 0x5263889647928170a17490547492649a508345676a11236035820,
    color 0xa853603a3448029597581567294579a8712968347461012126350,
    color 0x92a4303765349180a195768545685769a56823797211224046310,
    color 0x539470836783a179456760a19239826a02589a646a11243042810,
    color 0x2348396aa780241953865742659a784037a981340951012126350,
    color 0x341758324396504aa69780976a8598704a17a5835812625201460,
    color 0x72609783a58307461a564489946a789a2a1298566152113302540,
    color 0x8364a237955386909a8630174566791082798146a215224041350,
    color 0x523346a91748059a4657568a756678902a9274380a12013132950,
    color 0x93783966426043a8941567452a77845091a735840221012185360,
    color 0x65493878324208979a324213792a6a87509345670715016615420,
    color 0x97a5326243a24309489a16575649a604719a76840781012186350,
    color 0x32a7034154840296a93685677894958a37895a349861012125360,
    color 0x92a2469348834a05381657a985678043a173a9240751012126350,
    color 0x342903715640828735a65728a6776a493a9628349751012146350,
    color 0xa2628193754908678143a649632830795953a6270854012173540,
    color 0x49a8047237610298829a43659a1867a8469635475612031317420,
    color 0x64734022533294a6a78615679567aa53412a57840781012185360,
    color 0x45578032940681533a96896a64563987a734a698a812021214350,
    color 0x8a26957456047a383951a9a398757086272149586112314402530,
    color 0x2a5989296707564346574a3217aa1680268734124815093312650,
    color 0x82366a51983984a947356727896743a059573a244701012125360,
    color 0x8225743937940813967576987544308a5a5681240661012125370,
    color 0x782564a504278687a52309a63785630a79a843576112114403520,
    color 0x78a905687335974a623752604a819059651284679a13124421530,
    color 0x639545354708a2326988a728479a6970374a81950712051164320,
    color 0x43950582346170687a57a9a7249861a9729613a55712453062140,
    color 0x5387964205a648368a7719a945396823024369784712514012650,
    color 0x5390864a45917334752a688596776843923648a90712021216450]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify656_2320 : Classical.choose (branch_form_goal 1 3 [52, 76, 656, 2320]) :=
  from_hybrid_multiple_tree 1 3 [52, 76, 656, 2320] treecertify656_2320 (by decide +kernel)

private def treecertify656_2368 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    reject 3,
    reject 3,
    reject 3,
    shareMany (0x34b4561210a37358a865ab9a8b6659308a863b540712042246310, (packedPaletteRows 12 0xbd00460412840f22099045c811e240b108785014220a1043050)) [(0x36549b871093b437945836a365286910525b14890712042265130, (packedPaletteRows 12 0x8c0235082a810d402a904244426210f0c0b8503c221e108f082)), (0x35742381a0b3b867595642642b74673088b5a4670721051164320, (packedPaletteRows 14 0x27020b500aa204d041e4805120988854302e140308818414c14220851012))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x32649a0465bb586995a08a4b8586b15a896ab57112294041620, color 0x32643b41830a751375689b4a686b17598467187012254056320, exclude, exclude, exclude, color 0x408765b89a66529a2a8109268756403834576a9112417704520, exclude, exclude, exclude, exclude, color 0x325348b9aa964816ab0b5819940b8368a953457012265461320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    color 0x7142585903256786982568304a3763876093a674a991124043510,
    color 0xa71485409605672657334a908216a0987a49a3576712231314520,
    color 0x712844373845679725659a6a389a3659028965435901128023410,
    color 0xa144302965567868257729308a673357a6035a469721124043510,
    color 0x34aa9258595678615929723018476873a832674a7201124043510,
    color 0x71a3404935567828576a2780983863a50926a7436841124023510,
    color 0x3284a04397657812692a70198a6a736507659a438651124023510,
    color 0x672285403a5698a6434087137a98a9436a6391424701521123650,
    color 0x3294665581078a95a367a043a41936480a9a74688112251304620,
    color 0xa14978503256876a29589320473a6856929a68477231124043510,
    color 0x31442a05908567a75637629089a07985696782436821134342510,
    color 0x2144589032567889625a703a8767653099325748a861124043510,
    color 0x417358906485676a1a39709316a79a40352739466221225053410,
    color 0x67490875828039958632a9353124a43a59735476a512061614720,
    color 0x913a42535065875927628630a738478698a6924772011244a3510,
    color 0x574aa8392665871957a38a2016306395882795462741124043510,
    color 0x304a2a449865871729673016983a8379579356428751124203510,
    color 0x732659743a56a74692408714a388a634768921439801521103650,
    color 0x91475032568727598829604a986a8360568279437631124043510,
    color 0x8a210467564098628795498a98a52a65493534673912071715620,
    color 0x29359704735876a198586230168a9365a752684a6801124423510,
    color 0x87349a27a5a0195287662458564469703239486a0913021614350,
    color 0x79483560345876a12856a016a4785730963598479a21124023510,
    color 0x458a08353a67945469167aa345237069824169837612012213850,
    color 0x93627834a556a9847284673649157a90312758438401021123560,
    color 0x23790547576891865a827018396856a303928a466441124023510,
    color 0x644970535867812593768019368937506a5832497221124043510,
    color 0x640a518759a0944319698a468547275682863a153612332205140,
    color 0x1354046a5635804938779a6a2598627a378a34269721145026810,
    color 0x53843a179650a2945068742169375430969754134712281083520,
    color 0xa330a645876a96478561844956275894324859370712012215360,
    color 0x5364a2487965a6159457388a7933604879387a410712012213650]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify656_2368 : Classical.choose (branch_form_goal 1 3 [52, 76, 656, 2368]) :=
  from_hybrid_multiple_tree 1 3 [52, 76, 656, 2368] treecertify656_2368 (by decide +kernel)

private def treecertify656_2816 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    reject 3,
    reject 3,
    reject 3,
    shareMany (0x3a7264945803895a6b683a53a491502986198a250721064451230, (packedPaletteRows 15 0x4e102f0217410aa023c901e440f208790234808a241711018422420a60a17012)) [(0x347961540ab7ba28365831a1879267908894ab270721034346210, (packedPaletteRows 14 0x1688174204a042c901e440b14098904c440a208b0c01850542216084d012)), (0x137042496857a7b86961a0826baba89605a1982b6852412013540, (packedPaletteRows 12 0x4c205e010ea0074103a041d010e805522079043c81164057084))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 3, reject 3, reject 3, reject 3, reject 3, reject 3, reject 3, reject 3, reject 3, reject 3, reject 3, exclude, exclude, exclude, exclude],
    color 0x213395046458a376724872a05a981764809946a1a881521029450,
    color 0x9548726136095aa6785327a848a1905a698954762813421104530,
    color 0x24379aa47594286153976885a4216087538961a55801332207140,
    color 0x2a3684527493a0462579670858793071a295932a3811463061240,
    color 0x382795615439074a5732543a194a276a2a7285196801881042730,
    color 0x30256974245a038194596751a787583a9a3476984811062627310,
    color 0x39226364748a0165205792a16824758a01a945685881391073420,
    color 0x2439855941a33679a67028584a7a675011a642957801324265130,
    color 0x3517745824a067835a607958a6849960a3226a936812154401270,
    color 0x243a635914082a8a59776589924a67861619527a5801054746130,
    color 0x319065734278a1a24397649087a6a0374859463a9421291a05320,
    color 0x917364250428767961aa89a32975609a38a739566125114403520,
    color 0x35203849654a9765a168709a481a70856716458a4821234701520,
    color 0x243a66497a211268a86179983a5750842354278a5801063734210,
    color 0x3240645156074a875a261598a36877a9418876329812023a31450,
    color 0x37223a416504981a9469648749a527603582693a0881015572340,
    color 0x31809594420a58a78617534653767a98382476919421012623850,
    color 0x6834598a250867716172a936a92049685a4971387952013134520,
    color 0x263478417a299435a750933578216893559a6314a801642206170,
    color 0x284706520798313726859482a5329843597753469311061645720,
    color 0x237a784695263a68957461203a861728915342785801543401760,
    color 0xa44765393801978a34265284654963708278365a0712021516340,
    color 0x2554863484a07291a57795a93653627a91742a637801814603250,
    color 0x23340a51048a93786769258745917a938948a2716851024271350,
    color 0x24972536564119a68a7189485a986309a65837a43801275702610,
    color 0x245786132469a9742375206729145390781354769801881635420,
    color 0x24515763198448a698729aa324696a852357a8267801073635140,
    color 0x43308546a579411a678762a889237079361859239721065523140,
    color 0x437a065834589252319a6726487869a7397631a80712014146320,
    color 0x0376824693753249a96438a715385a609519482a4712041516230,
    color 0x437a6524190a58a72052976a459967580398175a8712634046120,
    color 0x40a635340682a21492586979a5856489a86934a19712013315420]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify656_2816 : Classical.choose (branch_form_goal 1 3 [52, 76, 656, 2816]) :=
  from_hybrid_multiple_tree 1 3 [52, 76, 656, 2816] treecertify656_2816 (by decide +kernel)

private def treecertify656_3328 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    color 0x237449835059687583a476346412aa608717a5929811032261540,
    color 0x25a342843581069643736a846457a17089296a120871035752140,
    color 0x28a346943572a87249a745569873690251a872936801118503240,
    color 0x25430a5384079a64839768533792897a18465429a811052271430,
    color 0x25840756938a67645a9369247a6987034431825aa811028231560,
    color 0x298334630472a94a678176532a975018aa8761596851062521430,
    color 0x2643026754a18229a378697985aa5079884679359811064547120,
    color 0x2a7384537296386795460814856467598952374a6801132025710,
    color 0x3057426748609aa36817150384a736582a0a34529412814152670,
    color 0x2634a13485097aa3149769839a5287286586971a4801045752130,
    color 0x301a54785420919547a793a89856549838a34975a8212a1703420,
    color 0x2695a348837642a923575a4a7291638905438a967801154061320,
    color 0x3012a4695470824516527a967537a86458a46731a721813306420,
    color 0x25143739728a469a265a29a825496054184675133801037765120,
    reject 3,
    reject 3,
    reject 3,
    reject 3,
    reject 3,
    color 0x2467391427a597a28a56308a4766708523526a875801134346210,
    reject 3,
    reject 3,
    reject 3,
    reject 3,
    reject 3,
    reject 3,
    reject 3,
    color 0x043a9546158a033a768762499328a9871641592a8721065524130,
    color 0x5149635763087172946459a873446a508862a9470721023325610,
    color 0xa543793503981985a45367629a486410778241a90721052624130,
    color 0x4a359664a1093968115328987a37605388546a390721024245610,
    reject 3]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify656_3328 : Classical.choose (branch_form_goal 1 3 [52, 76, 656, 3328]) :=
  from_hybrid_multiple_tree 1 3 [52, 76, 656, 3328] treecertify656_3328 (by decide +kernel)

private def treecertify656_4114 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x3680a72945122408a6436176759a593889a56442897971312105430, (packedPaletteRows 8 0x5c401e101a810f30009023c421e2095088)) [(0x29a065123a84643279487a33760359877508466a928871512105430, (packedPaletteRows 7 0x4f00268413404491054302a1115084)), (0x51449860323a9725a4a6175194867a9808365757296723012813540, (packedPaletteRows 4 0x49102482222405088))] [exclude, exclude, color 0x5a2294307469784655a9198a643a9083657751a27613012123540, exclude, exclude, exclude, exclude, color 0x65139534a2938a49416876a97a683840576789560821012215430, exclude, exclude, exclude, reject 3, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify656_4114 : Classical.choose (branch_form_goal 1 3 [52, 76, 656, 4114]) :=
  from_hybrid_multiple_tree 1 3 [52, 76, 656, 4114] treecertify656_4114 (by decide +kernel)

private def treecertify656_4162 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x401a726355895a470659a4724093814793608a7892a891321213540, (packedPaletteRows 6 0x2b400d220a90414481a140b084)) [(0x42658a139075570648a459720493478193860a9278a691321123540, (packedPaletteRows 5 0x159002a1054c0164095108)), (0x391a75608284539707562902a46461378475a684957691321214530, (packedPaletteRows 6 0x2b40134109a044d012a4415208))] [exclude, color 0x431980523a6257685a279a69808147945a07a9538321431014520, exclude, color 0x476971283855407689542093686a391306782397a251421103540, exclude, color 0x43602149582358769753aa8079461650784a65978921321104530, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify656_4162 : Classical.choose (branch_form_goal 1 3 [52, 76, 656, 4162]) :=
  from_hybrid_multiple_tree 1 3 [52, 76, 656, 4162] treecertify656_4162 (by decide +kernel)

private def treecertify656_4176 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x2753183451a99382661a956a1a8673540768469a258970412204530, (packedPaletteRows 7 0x46401e900f4207a011c88222403082)) [(0x14628923569a5267389a17a78389a25407687534196a30413104520, (packedPaletteRows 6 0x128105220988234281a110b084)), (0x8a169374523563289127982964832a546807971a6587a0413014520, (packedPaletteRows 6 0x170095420aa0234881a4107102))] [exclude, exclude, exclude, exclude, exclude, exclude, color 0x42152567073654399a348a7946573890439a86726818126021350, exclude, reject 3, reject 3, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify656_4176 : Classical.choose (branch_form_goal 1 3 [52, 76, 656, 4176]) :=
  from_hybrid_multiple_tree 1 3 [52, 76, 656, 4176] treecertify656_4176 (by decide +kernel)

private def treecertify656_4226 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x569368172484208a524a93a82597a93297540a35467031016167420, (packedPaletteRows 8 0xac0835020e480f20839024448222111104)) [(0x8a664072153325a897985a491a0279485a839045367911216064520, (packedPaletteRows 5 0x78408c0855021e440d208)), (0x296640721954a79837a348851a038a5758379a45367a11216065420, (packedPaletteRows 6 0xb08134209a084d021a4101104))] [exclude, exclude, color 0xa58352716467249a218699687a938439780364579101215053420, exclude, color 0x742a9a7848352929416516283a69598075a354678501013137420, exclude, exclude, exclude, exclude, color 0x3825a4497903284a7165168a2789598547036547a701213135420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify656_4226 : Classical.choose (branch_form_goal 1 3 [52, 76, 656, 4226]) :=
  from_hybrid_multiple_tree 1 3 [52, 76, 656, 4226] treecertify656_4226 (by decide +kernel)

private def treecertify656_4228 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0xa571874922103675884a69260193a986980a9263a48614513302450, (packedPaletteRows 11 0x2f002b08158105a102d0206440320278903c441e210f102)) [(0x6210432a937594768a8154176808567a80a4498163a7a9513302450, (packedPaletteRows 5 0xb8402a0815020a8047108)), (0x7a89139153205487669a4886729462a920762568a311a5413302540, (packedPaletteRows 5 0x15440aa080490264047108))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify656_4228 : Classical.choose (branch_form_goal 1 3 [52, 76, 656, 4228]) :=
  from_hybrid_multiple_tree 1 3 [52, 76, 656, 4228] treecertify656_4228 (by decide +kernel)

private def treecertify656_4232 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x4369503812958749aa487387a265646103a72176439791025251380, (packedPaletteRows 5 0x98104c024c88264081140)) [(0x6a54327819704173a739a5816094655a98633259687981224046310, (packedPaletteRows 5 0x5900aa085500924045120)), (0x43295287178016a39743a689104564a397605a893766a1225058310, (packedPaletteRows 5 0x9a004c024c880a2405102))] [exclude, color 0x23154391a8690387a59729572a46576a38a765417601024241390, color 0xa1394172597826303a89625a456698a535638a498602114045320, exclude, exclude, exclude, exclude, exclude, exclude, color 0x7319246914a8955748a2a8606a7650738851a2799804321213540, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify656_4232 : Classical.choose (branch_form_goal 1 3 [52, 76, 656, 4232]) :=
  from_hybrid_multiple_tree 1 3 [52, 76, 656, 4232] treecertify656_4232 (by decide +kernel)

private def treecertify656_4256 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x3a60872415929538639591730486a75407688159276671412204530, (packedPaletteRows 5 0x15c00aa2055042a8095402)) [(0x12a06a7859368523a7927269039842450768843169a935413104520, (packedPaletteRows 5 0x38104c0254c02a2115104)), (0x2813407916749056a5645a638a49287538a96a78321981012253740, (packedPaletteRows 3 0x1e800e4101104))] [color 0x30856294756971a81a58a4354a37971390468a479412026263150, exclude, exclude, color 0x28749895a1032768a62409a68377650a934176586115213304520, color 0x58228354469a784567619549a759731a0376894a6a01362023850, reject 3, reject 3, exclude, color 0x9825217339860749a7659253a826407583a845910741013165420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify656_4256 : Classical.choose (branch_form_goal 1 3 [52, 76, 656, 4256]) :=
  from_hybrid_multiple_tree 1 3 [52, 76, 656, 4256] treecertify656_4256 (by decide +kernel)

private def treecertify656_4288 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0xa480331529253986a87582690976a35407682954a67761421104530, (packedPaletteRows 6 0x2b4015810ac0225020e2407110)) [(0x617039254a48691438a2798308a6715407682918746a13521205430, (packedPaletteRows 4 0x5c024c48262113104)), (0x43106598134a6978a461a8730958a765074879a2681172512205430, (packedPaletteRows 3 0x1d080e810b102))] [exclude, exclude, exclude, exclude, exclude, reject 3, reject 3, reject 3, reject 3, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify656_4288 : Classical.choose (branch_form_goal 1 3 [52, 76, 656, 4288]) :=
  from_hybrid_multiple_tree 1 3 [52, 76, 656, 4288] treecertify656_4288 (by decide +kernel)

private def treecertify656_4354 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x968567a943232780a8972121584a425775034834567041016165320, (packedPaletteRows 6 0x2710138409c084e011a8115208)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify656_4354 : Classical.choose (branch_form_goal 1 3 [52, 76, 656, 4354]) :=
  from_hybrid_multiple_tree 1 3 [52, 76, 656, 4354] treecertify656_4354 (by decide +kernel)

private def treecertify656_4356 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x294195a2381835076a76840786956a9760727283941614513302450, (packedPaletteRows 3 0x1604268403220)) [(0x3516292425747a859861a41a8707956a4376a493826960312013450, (packedPaletteRows 4 0x5a102d041a4815202)), (0x26335491817495876546899715078965624a1a72438a80213032450, (packedPaletteRows 3 0x35041a8047208))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify656_4356 : Classical.choose (branch_form_goal 1 3 [52, 76, 656, 4356]) :=
  from_hybrid_multiple_tree 1 3 [52, 76, 656, 4356] treecertify656_4356 (by decide +kernel)

private def treecertify656_4360 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x8723a30445306a791a8679945684565769a8298573a691021125340, (packedPaletteRows 4 0x7a081c880e4085202)) [(0x957416a3723840659689752568a4560317983982a71a81024241360, (packedPaletteRows 4 0x9c082d01168049202)), (0x68945853a26743109379a12a1684655307989a82365071024245310, (packedPaletteRows 3 0x3601228409202))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify656_4360 : Classical.choose (branch_form_goal 1 3 [52, 76, 656, 4360]) :=
  from_hybrid_multiple_tree 1 3 [52, 76, 656, 4360] treecertify656_4360 (by decide +kernel)

private def treecertify656_4368 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x35aa927474147309568539608243680527868915a67911214602530 (packedPaletteRows 6 0xf1015240a91054822a4091202)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify656_4368 : Classical.choose (branch_form_goal 1 3 [52, 76, 656, 4368]) :=
  from_hybrid_multiple_tree 1 3 [52, 76, 656, 4368] treecertify656_4368 (by decide +kernel)

private def treecertify656_4384 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x782346984136a0278456536a9a765909a7452593741951012123460, (packedPaletteRows 8 0x8e003e042282114088a0245008e4107204)) [(0x30226a93513a58907456895766745847a8699678a21781012123a50, (packedPaletteRows 5 0x78103c0205012a4805208)), (0x70269493413268a054568a6593786a58a479952a847a51012123460, (packedPaletteRows 4 0x7d003e201f0801404))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify656_4384 : Classical.choose (branch_form_goal 1 3 [52, 76, 656, 4384]) :=
  from_hybrid_multiple_tree 1 3 [52, 76, 656, 4384] treecertify656_4384 (by decide +kernel)

private def treecertify656_4416 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x562373844139a079486a1809387952045678a921687762512105430, (packedPaletteRows 5 0xd4106a041c880e4115202)) [(0x17339a544726a8386a19a8069597360546786829147922512105430, (packedPaletteRows 5 0x98801c083d080e4401204))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify656_4416 : Classical.choose (branch_form_goal 1 3 [52, 76, 656, 4416]) :=
  from_hybrid_multiple_tree 1 3 [52, 76, 656, 4416] treecertify656_4416 (by decide +kernel)

private def treecertify656_4864 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0xa614237592650a44a65809847847925308763756a91971312203540 (packedPaletteRows 4 0xac0856011a820d408)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify656_4864 : Classical.choose (branch_form_goal 1 3 [52, 76, 656, 4864]) :=
  from_hybrid_multiple_tree 1 3 [52, 76, 656, 4864] treecertify656_4864 (by decide +kernel)

private def treecertify656_5376 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x35276578a027396189358430aa96735964a092a1457614112024530 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify656_5376 : Classical.choose (branch_form_goal 1 3 [52, 76, 656, 5376]) :=
  from_hybrid_multiple_tree 1 3 [52, 76, 656, 5376] treecertify656_5376 (by decide +kernel)

private def treecertify656_6148 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x462859749516a0938a9564728a43a687570682a1376071023321540 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify656_6148 : Classical.choose (branch_form_goal 1 3 [52, 76, 656, 6148]) :=
  from_hybrid_multiple_tree 1 3 [52, 76, 656, 6148] treecertify656_6148 (by decide +kernel)

private def treecertify656_6160 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x68a703489532903544a591567572a886947a3291684741012126350 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify656_6160 : Classical.choose (branch_form_goal 1 3 [52, 76, 656, 6160]) :=
  from_hybrid_multiple_tree 1 3 [52, 76, 656, 6160] treecertify656_6160 (by decide +kernel)

private def treecertify656_6208 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x390843a25425768a8519726909167a650a83879564a261124403510 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify656_6208 : Classical.choose (branch_form_goal 1 3 [52, 76, 656, 6208]) :=
  from_hybrid_multiple_tree 1 3 [52, 76, 656, 6208] treecertify656_6208 (by decide +kernel)

private def treecertify656_6272 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x73245243905169a859a2462079876367a810a618439381523074150 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify656_6272 : Classical.choose (branch_form_goal 1 3 [52, 76, 656, 6272]) :=
  from_hybrid_multiple_tree 1 3 [52, 76, 656, 6272] treecertify656_6272 (by decide +kernel)

private def treecertify656_6400 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x523467234750689a7896963426a23847890a895a741081015153760 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify656_6400 : Classical.choose (branch_form_goal 1 3 [52, 76, 656, 6400]) :=
  from_hybrid_multiple_tree 1 3 [52, 76, 656, 6400] treecertify656_6400 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify656 : Classical.choose (branch_form_goal 1 4 [52, 76, 656]) := by
  apply from_cover_form_goal 1 3 [52, 76, 656] [832, 1296, 1344, 2128, 2180, 2240, 2308, 2320, 2368, 2816, 3328, 4114, 4162, 4176, 4226, 4228, 4232, 4256, 4288, 4354, 4356, 4360, 4368, 4384, 4416, 4864, 5376, 6148, 6160, 6208, 6272, 6400] [1, 1, 1, 9, 0, 2, 2, 2, 2, 2, 2, 4, 4, 3, 3, 3, 0, 11, 0, 0, 0, 0, 0, 0, 0, 4, 4, 0, 4, 4, 4, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 4, 4, 4, 4, 0, 4, 4, 4, 4, 4, 4, 4, 0, 0, 0, 0, 0, 0, 4, 4]
  · decide +kernel
  · apply (Classical.choose_spec (cover_form_goal 1 3 [52, 76, 656] [832, 1296, 1344, 2128, 2180, 2240, 2308, 2320, 2368, 2816, 3328, 4114, 4162, 4176, 4226, 4228, 4232, 4256, 4288, 4354, 4356, 4360, 4368, 4384, 4416, 4864, 5376, 6148, 6160, 6208, 6272, 6400])).mpr
    intro m hm ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (Classical.choose_spec (branch_form_goal 1 3 [52, 76, 656, 832])).mp certify656_832 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [52, 76, 656, 1296])).mp certify656_1296 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [52, 76, 656, 1344])).mp certify656_1344 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [52, 76, 656, 2128])).mp certify656_2128 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [52, 76, 656, 2180])).mp certify656_2180 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [52, 76, 656, 2240])).mp certify656_2240 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [52, 76, 656, 2308])).mp certify656_2308 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [52, 76, 656, 2320])).mp certify656_2320 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [52, 76, 656, 2368])).mp certify656_2368 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [52, 76, 656, 2816])).mp certify656_2816 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [52, 76, 656, 3328])).mp certify656_3328 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [52, 76, 656, 4114])).mp certify656_4114 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [52, 76, 656, 4162])).mp certify656_4162 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [52, 76, 656, 4176])).mp certify656_4176 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [52, 76, 656, 4226])).mp certify656_4226 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [52, 76, 656, 4228])).mp certify656_4228 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [52, 76, 656, 4232])).mp certify656_4232 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [52, 76, 656, 4256])).mp certify656_4256 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [52, 76, 656, 4288])).mp certify656_4288 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [52, 76, 656, 4354])).mp certify656_4354 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [52, 76, 656, 4356])).mp certify656_4356 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [52, 76, 656, 4360])).mp certify656_4360 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [52, 76, 656, 4368])).mp certify656_4368 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [52, 76, 656, 4384])).mp certify656_4384 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [52, 76, 656, 4416])).mp certify656_4416 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [52, 76, 656, 4864])).mp certify656_4864 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [52, 76, 656, 5376])).mp certify656_5376 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [52, 76, 656, 6148])).mp certify656_6148 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [52, 76, 656, 6160])).mp certify656_6160 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [52, 76, 656, 6208])).mp certify656_6208 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [52, 76, 656, 6272])).mp certify656_6272 ht
    · exact (Classical.choose_spec (branch_form_goal 1 3 [52, 76, 656, 6400])).mp certify656_6400 ht

private def tree2128 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    branch [
    shareMany (0x4653577961280bb89218b590a126503b89a7b8622612376035410, (packedPaletteRows 11 0x27000e44072083901544216208b10278503c242a1113042)) [(0x47526a58419740ab63186b0ab15970295943b6853613267025410, (packedPaletteRows 11 0x3f001ea00f402291044840a410520288885c22261053012))] [exclude, reject 7, exclude, exclude, exclude, reject 7, reject 7, exclude, exclude, exclude, exclude, reject 7, reject 7, exclude, color 0x5347546507b6a19a87a18306a7b884826a15bb6213216023570, exclude, exclude, reject 7, reject 7, color 0x41563756709a96523a4912897680a294385a676013247243510, exclude, exclude, exclude, exclude, reject 7, reject 7, exclude, exclude, exclude],
    reject 1,
    color 0x341285684a29937047a12865708563707a993a686a15213015420,
    reject 7,
    color 0x4650a38a139a27462986a912755839470657529a8112314405630,
    color 0x7295345128aa74863617503869a696570849a7529412134032510,
    color 0xa952139053a4a78961875692783a45706126475a8702314412530,
    reject 7,
    reject 7,
    color 0xa96695a302758149812733450827a84758934567481123606a120,
    color 0x4781a5a359832670214966478a85913659326785a602143045210,
    color 0x8293a436a17768505a17848205456054a679843a9713126024310,
    color 0x2a495613734507483825a28617a896507891a5674701324621530,
    reject 7,
    reject 7,
    color 0x4a26587379486a202859a35208648a20176345769a13154013720,
    color 0x7a8a4927815249a669813506371748a5636259789602134305210,
    color 0xa5938714235607343a82907698456960a48967a27811524201350,
    color 0xa283651245a04596976823707a8495670394a7868711234031520,
    reject 7,
    reject 7,
    color 0x7a8a89135098635794842076236a7607536524789612143402510,
    color 0x95756a83a06895a14766472029381789042659a83a12143042510,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    color 0x348579054921a628a61a16487938a6a7046257895612345037210,
    color 0x253496784418099325a0a516647a1a79886a75395613254027310,
    reject 1],
    reject 0,
    reject 3,
    branch [
    reject 1,
    shareMany (0x4516b9602a97b7638a0751895233580747a985b62612362305410, (packedPaletteRows 8 0xba100c90064403208a8884c28261213084)) [(0x475ab860b85969385b4607139243584909574b282612372034510, (packedPaletteRows 11 0x3d082a6003208a8a034482a2215108a8825440861113012))] [exclude, reject 7, color 0x39467a52180a45987860b85b47057839ba27526112462053140, exclude, exclude, exclude, reject 7, reject 7, reject 2, reject 2, reject 2, reject 2, reject 2, reject 2, reject 3, reject 3, reject 3, reject 3, reject 3, reject 3, exclude, reject 2, reject 2, reject 2, reject 2, reject 2, reject 2, reject 2, exclude],
    color 0x32468539760a3781846917a495a13a69205784a64751243025610,
    reject 7,
    color 0x30546423aa9857739a59867324796567a14658248712132106590,
    color 0x51327456a348a9a95388630567984624998a16744701217026a50,
    color 0x30461563a71a4959873970858498639a7a5724864721254206a10,
    color 0x46321546981493a7935a5898a76762308358a4765701254026310,
    reject 7,
    reject 7,
    color 0x46859727201a39a97588490a2a6843658a0345679a11271064520,
    color 0x423651876345a08947557a48a82646a391573a869701271026340,
    color 0x826645953073a87a469a1807456938a7039784524511925021360,
    color 0x394751343176898a296658254675628406897543a701237025910,
    reject 7,
    reject 7,
    reject 3,
    reject 3,
    reject 3,
    reject 3,
    reject 3,
    reject 3,
    color 0x32451489a53065a9779486a376916027557843618701283621590,
    reject 3,
    reject 3,
    reject 3,
    reject 3,
    reject 3,
    reject 3,
    reject 3,
    color 0x3495343756102a5896947aa689256802781745a31701241263590,
    color 0x3579425860468a19374419a05a4628a076721598a621315032740,
    color 0x84a29470518a695a851740963517538093a475292612342037810,
    reject 3],
    reject 0,
    reject 1,
    reject 1,
    reject 0,
    shareMany (0x6840591a2792346a38a948106752385658794a576493a1213105420, (packedPaletteRows 8 0x7c40360102480120498843c301e140f088)) [(0x30a562183a74249763729a1607565a988974563849a981213105420, (packedPaletteRows 5 0xba000a2005010a2115084)), (0x4a17a05235982348962714a6570639879856a49463a831213015420, (packedPaletteRows 7 0x3e802a810f2407902045002208b088))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, exclude, exclude, reject 3, reject 3, exclude, color 0x631aa82945598309816747067a3490564787653a8721213014520, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 7,
    shareMany (0x37a2542619260978561a94843a09385aa7890354367541145073620, (packedPaletteRows 6 0x1e840f408292014880a4205208)) [(0x8246a07125974538a9a45838190768325379a435467a11216067520, (packedPaletteRows 5 0xda008c021508022801104)), (0x3756804219628a390219689845a43a855697a445367a11213074620, (packedPaletteRows 6 0x1f800f4407a103d02022201104))] [exclude, color 0x359057a883a846324891767359176740165649789621192205430, exclude, reject 7, exclude, color 0x5976295aa6780345a298338419632788a64453764301215106a20, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa52984613941672083658a83497187a67a6529a7356730132024510, (packedPaletteRows 7 0x2f0013201324099104c82122109102)) [(0x325a692414a2065781983760983714a98706487562a895132304510, (packedPaletteRows 6 0x2b4005408a9205488262813102)), (0x254971604a1567028a365939a84481a656878a39256780132234510, (packedPaletteRows 4 0x9d004c90264103120))] [exclude, exclude, color 0x9832a751418605871972a4924a36967047249638a205123634510, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x92682053184aa97833a976586975464375a07134562671421025390, (packedPaletteRows 6 0xa841122089024480822801110)) [(0x492280613586647833a97485a976545374a073159a2a71126025380, (packedPaletteRows 6 0x2780134409a021488022801110)), (0xa84290513896934a73a87472a9565463578057163844116210253a0, (packedPaletteRows 6 0xb401141029101480822801110))] [reject 0, reject 0, exclude, color 0x3055692743a89036a28748017466789a0463895a9a12215154320, exclude, exclude, exclude, color 0x58317213a9734a584a5967a5564970463a6984126401621207350, exclude, color 0x9524830779a3163a965482a0465a6789426348797801521124350, color 0x23793142305629891a7a60484a77504866a295839a51132804510, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa5732953131a065782a789062184a6784065628473a864123904510, (packedPaletteRows 9 0x13900ac022d0816804720898a04c42262093102)) [(0x3917987426a50583726a91061624a3547068a815967184213304520, (packedPaletteRows 8 0x5c024d1026811340479103c82222411108))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 7,
    reject 7,
    reject 0,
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
    reject 3,
    share 0x243415269136708871a60824769a849a58707a39256a85123034510 (packedPaletteRows 2 0x128089402),
    reject 0,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 0,
    share 0x274335a27851648909658a0371689a7286095196378a91234041520 (packedPaletteRows 0 0x0),
    share 0x7423658435967a031a760913aa59184628078a69457571235028410 (packedPaletteRows 0 0x0),
    reject 0,
    reject 3,
    reject 1]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2128 : Classical.choose (branch_form_goal 1 4 [52, 76, 2128]) :=
  from_hybrid_multiple_tree 1 4 [52, 76, 2128] tree2128 (by decide +kernel)

private def tree4114 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0xa296448521a307493697a18507648785a936073892a865112105340, (packedPaletteRows 8 0x2e0015100a810d22069041c50122409108)) [(0x2a13948256480437a26819356470895a673760923a68a5112015340, (packedPaletteRows 4 0xaa103c90122409108))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x5870961326534a2859394a124a876654a30674a7983942115107320, (packedPaletteRows 6 0x1f80114208a0204901a240f104)) [(0x3a88192134754630595947a50a68756407498667a317a1221208350, (packedPaletteRows 5 0x139006c201e012a8815404))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x9386443921590627a448150a7685738a826057a5683a72113105240, (packedPaletteRows 6 0x2708138047a043c901a4109108)) [(0x129633a545a294078378974018676a290835678971aa64512105340, (packedPaletteRows 4 0x2e0046010a8811140))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x371566754830208986139589a76a932694a7054a827094112215430, (packedPaletteRows 5 0xf4207a042c820a210d104)) [(0x3512796a389423644718656873a7295a6485074a257a90112015430, (packedPaletteRows 3 0x4501222413104)), (0x40758912a6322934346813576802a935856074845a6697112105430, (packedPaletteRows 5 0x15804aa0454c0262413104))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 3,
    reject 3,
    reject 3,
    reject 3,
    share 0x5137042995789a52971a61658702863a8a4370a2684624312013450 (packedPaletteRows 1 0x15804),
    reject 0,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 0,
    share 0x9235795a03146849355a246471680467898607381a7871223021540 (packedPaletteRows 0 0x0),
    share 0x95a684034270386934728385760519a378645aa1957071221215430 (packedPaletteRows 0 0x0),
    share 0xa89275349a6403a7328643760598671347508645981061221125430 (packedPaletteRows 0 0x0),
    reject 0,
    reject 3,
    reject 1]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify4114 : Classical.choose (branch_form_goal 1 4 [52, 76, 4114]) :=
  from_hybrid_multiple_tree 1 4 [52, 76, 4114] tree4114 (by decide +kernel)

private def tree4176 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0xa816207214a864a907693595387375425897a334576431214068a20, (packedPaletteRows 7 0x2e01228113404991034821a4081104)) [(0x5783a02177921a980a263436895641539654a835467891271065a20, (packedPaletteRows 4 0x7a1025020e4081104))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2438951046a585a371736958791a92844607726a894673012124350, (packedPaletteRows 5 0x13a009a04448816240b108)) [(0x21541930584a6392756879987a67a6854706a934281673012214350, (packedPaletteRows 4 0x1a104488124111108))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x72163a531954a79809827a6470865404a89339a6712481521026350, (packedPaletteRows 4 0x2e003e0122840d204)) [(0x98a2106133567948042a78578a965458379aa495732741621025360, (packedPaletteRows 5 0x5a003a0245008e6001104))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 7,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 3,
    reject 3,
    reject 3,
    reject 3,
    share 0x1273a94249a673893a866a953386714508676541297725021105430 (packedPaletteRows 2 0xa8411408),
    reject 0,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 0,
    branch [
    ],
    share 0x43523486637589aa742969a146a978852107917a238781043051260 (packedPaletteRows 0 0x0),
    reject 0,
    reject 3,
    reject 1]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify4176 : Classical.choose (branch_form_goal 1 4 [52, 76, 4176]) :=
  from_hybrid_multiple_tree 1 4 [52, 76, 4176] tree4176 (by decide +kernel)

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2_H3_R1_H1_R1_H3_R1_H2_R1.H4 := by
  apply (Classical.choose_spec (cover_form_goal 1 4 [52, 76] [82, 642, 656, 2128, 4114, 4176])).mpr
  intro m hm ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact (Classical.choose_spec (branch_form_goal 1 4 [52, 76, 82])).mp certify82 ht
  · exact (Classical.choose_spec (branch_form_goal 1 4 [52, 76, 642])).mp certify642 ht
  · exact (Classical.choose_spec (branch_form_goal 1 4 [52, 76, 656])).mp certify656 ht
  · exact (Classical.choose_spec (branch_form_goal 1 4 [52, 76, 2128])).mp certify2128 ht
  · exact (Classical.choose_spec (branch_form_goal 1 4 [52, 76, 4114])).mp certify4114 ht
  · exact (Classical.choose_spec (branch_form_goal 1 4 [52, 76, 4176])).mp certify4176 ht
