import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1

/-! Check one small group of Case 5 profiles. -/

private def codes25_3_9 : List (Nat × Nat) := [
  (64,0x360400801b00a0141002003e07c088110500440881602c0580780f0200400780f01e0181e00f00c06c0d8100200400d80500a0401300f01e0181000f00c0800302004004008010040014100050480801180e00a08010020),
  (64,0x2c038080050400801400600c0180300603e07c0f81f0800a0140230220440b01602004408816020030060110220440881602c0580780f0200400780f01e0fc0781b036040080100360f81e80e0420440881602c0400701b),
  (64,0x2fc5ecbd97b2f65f8bf17b2f65f8c197b2f65ecc197b2f660cbd97b2f65f8bf17b2f65f4be97b3025ecbd97b2f65ecc798f31e63cbd97b2f65ecbf17b2f65ecbd97b2f65ecbf17b2f65f4bd97b2f65ec1401601c0301f83e),
  (64,0x316618c598731662cc398730e604c9181302610c018030261cc098130261cc0981328650c218432860cc118330860cc118130660cc018730e61cca182304608c9982304608c118f31e604c9181302604c91813025ecbd97b),
  (64,0x3045f8bf1823065f4bf17d31e63cc0992302604c918145e8bcbd97b2f65f8bd97b2f65ecbf17b2f660d1417e2fc5f9139832fa6111917b2f65ecbf17b2f65f4bda234465f8bf17e4465f4be97d4468c51317e2fa5f8bea31),
  (64,0x2f688cbf17d4465f8c5986316618c598b46062cc398144c6051318430261cc0987308610c0180302600c098132460517a2f328650c218432860cca183308650c198345060ccf98344e60cc39934666051318144c5f8bf183),
  (64,0x45e650ca18430860cca183308650c198345060ccf98330661cc998144c6051317e2fc60cc117e2fc608c197d2fc5f4c7981324604c09812f65ecbd97e2f65ecbd97e2f65ecc1a282fc5f8bf1833085ecbd97b2fc5ecbd97d),
  (64,0x2fa9651917b2f65ecbf17b2f6970bda5c2fc970bea5c2fa88cbf17d4b862cc098430260cc19812fc5f8c197e2fa604bd97b2f65ecc598b30c62cc598b302898c0a26308604c398130e610c2180300604c0181302648c0a2f),
  (64,0x4b46052d18145e8bcca1944b2964ca183328964ca18345060d2f98344e60cc3a5b4666051318144c5f8bf1833045f8bf1823065f4bf25c31e6052d181302604bd97b2f65f8bd97b2f65ecbf17b2f660d2c17e2fc5f92c183),
  (64,0x4e69cd2ca594e69cd2ca594e69cd2c2584be97d2fa584b29cd39a594b29cd39a5c4e69712e25f4be97d402714c296d2e1814b2604c19833025f8bf1832fc970c097b2f65ecbd97b302898c0a264b2604c39874b2600c0181),
  (64,0x4e69cd4728e51ca394728e526a1d30a5a4b49852ca614b49852ca8a520a3d2d28f4b49693526a5129652ca824b2a092fa5f4be9852da614b496930a594b29612c25f4be9612c2804b29713fa7f51e9692d28f4b49693526a),
  (64,0x59eb95672ce5b6b6d642e15b6b2165ace5b4b9d732e659eb9967adb5b6b39672db5b6b39672db590b6d6dac85c2b6d642ce5b6b6d672ce5b6b0d6d2c35b6b0d61ac358ea4d2d2594b49652d2594be9612ca5c4b496539a59),
  (64,0xc0180300600cc1567ace59eb3964acf59cb21642ce5b4b3d672c859cb0d61adc5b8b716e3055ccb9967ae559cb99732e559cb29652e65ccb99732cf5cab9564ac959cb3964ac959cb25742e85c2b8570b04606b79732e6),
  (64,0x2fc5f8c11832fa5f8be98f302648c09813025ecbd97b2fc5ecbd97b2f65f8bd97b3068a0bf17e2fc89cc197d3088c8bd97b2f65f8bd97b2fa5ed1197e4465f4be97d4465f8be97d02c0380603f07c0580701000a08010028),
  (64,0x30660cc097e2fc60cbf17d3025ecbd97b2f65ecc0a26302898c218130e604c3984308600c0181300604c09923028bd17994328610c2194306650c198432860cc1a2830667cc1a2730661cc9a33302898c0a262fc5f8c1982),
  (64,0x1c0301f81601c040028200400a00300600c018032cf59cb3d672c959eb39642c859cb6967ace590b3961ac34b49652d2594b49652fa584b29712d2594e696539a734b260cc197e2fc60cbf25c2f65ecbd97b2f6604c2181),
  (64,0x30e64cc0a26302898bf17e306608bf17e30460cbe97e2fa63cc7981324604c09923028bd1797b2f65ecbf17b2f65ecbf17b2f660d1417e2fc5f8c19842f65ecbd97e2f65ecbe97b44688cbf17e2fc5f511a262fc5f814016),
  (64,0x4b8604bd97b2f65ecbd98b302610c09833025f8bf1832fc5f4c097b2f65ecbd97b316618c598631662d1818b30e6051318144c610c098730261cc2184300600c0980302604c918145e8bcca184308650c198445060ccf983),
  (64,0x306604bf17e3065f8be9812fc60cbf17d4620580701000a0801000a0780141e00504ac1567ace59eb3967ace590b21672da59eb39642ce586b0d49a5a4b49692ca5f4b29712d2594b29cd399814b2604c19812fc5f8c197e),
  (35,0xb3d672e1596b396d2cf59cb8d672e38b49692ca5f4b29712d2594b2a022897e2fc60cbf25c2fc60cbf17d462604c2181)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked25_3_9 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1.certificate_spec (25, 3, 9)).mpr
    (E19Case5Ordered.W025.verifyStream 3 9 codes25_3_9 (by decide +kernel))

private def codes25_9_12 : List (Nat × Nat) := [
  (64,0x1982c45b8b71b2360228d808a36c228db06a3381a8ce16e2e4670ce16e34c608351820d4608351722e45b8c71682dc690b718e2dc690c817c2d05a0b41a2320670be1a02e4670cf19c2dc5b8b616a2d05a0b11982c45b8b7),
  (64,0x406604c09c43586b0d61ac3067fcc199f3066b1061833586b0d60d91b01146c04508a0d46703516e2e4670cf19c2dc5b8d31820d46083506a2dc638b41a42dc638c816e348640b41902e4670cf19c2dc5b8b616a2d05a0b1),
  (64,0x30e604c398130e604d61ac3586b0cf209302720c0981302720c098135881ccd1ac35881cc19ac35860ccf20938861cc39c430e61ce218730e61ce421040e668cd19a40681ccd19a33480d03a0340e83501a0341e668cd19a),
  (64,0x30667cc598738861cc09c83026e8dd1ac35860d0798333e60cc3a0340667cc598738861cc09c83026e8dd1ac35860d0398333e60cc3a0340667cc598b31662cc598730e66cc398140a604c0a05302710c09ac358604c3981),
  (64,0x6d4dedbdb7a6d4a6530a5a4b297d30a5f51ca654caa54c298547a5a4b49a9352594b29c92fa5f4be9852da614be61cc09ac30660d2fa034c261cc09c83026e8dd1ac35860d391834be60d3918330e80d01a5f40661cc09ac),
  (64,0x4060d46703516e2e4670cf19c2dc5b8d31820d46083506a2dc638b41a42dc638c816e348640b41902e4670cf19c2dc5b8b616a2d05a0b11982c45b8b76d4da9b636a6d4dcdbf36a6d4de5c0b6a6d4da9c036c6eadfdb536a),
  (64,0x1902dc5a0b919c33c670b716e2d85a8b41682c4660b116e2ddb536a6d8da9bab6a6f49852d2594be9852fa7435860cc1a5f40661cc09ac30660ccfa0338861cc09c83026e8dd1ac35860d0398333e60d0698330e80d0199f),
  (64,0x4c296930a5f30e604d61834c297d019c830e604d618338867cc59c839061ce2187302720c09ba3746b0d620730667cc1987406710cf8d91b01146c04508a0d46703516e2e4670cf19c2dc5b8d31820d46083506a31c5a0c7),
  (55,0x11b9bb3764d497d2fa8045e604cd18345e67d190351940d45a0b91822e45a4301820d46083517c2d05f0be1682e45dc2e1722d05a8b616a2d05a0b11982c45a8b1702da9b536c6d4da9b5299)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked25_9_12 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1.certificate_spec (25, 9, 12)).mpr
    (E19Case5Ordered.W025.verifyStream 9 12 codes25_9_12 (by decide +kernel))

private def codes25_5_18 : List (Nat × Nat) := [
  (64,0x3846acd585b0b6190320640c8544380760d21a4350730ac1583b0762b21582b06a0d41b0398730ea1cc398760d21a4348730ea1cc3985c0b616c2d85b0b61582b0690ac1583506a0d81cc398560d81582b0560ac1d439873),
  (64,0x3b0710e3243388710d59d83886acd91bb390720d91c839090cd59c23566acd59ab3ac764ec1c83b4764e29c8390720e29c8390710dd9c638c710dd9c6388708d59b2376760ec1c43b0730e21c435675cd59ab3566ace41c8),
  (64,0x536a6d522a44c6a6d2f2433886ace41c83846ace21c8356720e42433886ace41c83846ace29c8390720e29c8390761219c4388761219c43886acd59b2390720e41b2390721219c23566ace11ab356758ec9c8390714e41c8),
  (64,0x486710d59c8390708d5a43388760e21ab3906c8e41c8486708d59ab3561d8348690d41cc2b0560ec1d8ac8560ac1a83506c0e61cc3a8730e61d8348690d21cc3a8730e6cf19e33b676f6998330674ce99e33b660ce95baa5),
  (55,0x90d21c22842cf19db3054a710e41c839090ce21c8390720e29c8390761219c43b0710e41c839090c2d85b0c8190320642a21c0348690d41583b1590ac1a8350690d21a59db30674a6d521ab)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked25_5_18 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1.certificate_spec (25, 5, 18)).mpr
    (E19Case5Ordered.W025.verifyStream 5 18 codes25_5_18 (by decide +kernel))

private def codes25_18_0 : List (Nat × Nat) := [
  (64,0x680d0458821162084588211622c1582b1283d8090f61ec0ac158940560ac1582b1382504a10f21e22c1d08b1160ac1589c0560ac878821162084582b0560ac1582b0562b84a0440560ac220121ec2087b03010420841082),
  (64,0x3e87d0fa19b3e87d0f11dc3b8614c298a30a62cc398730e61d1798730e8bccd9973e87d0cd9f43e8788ee1dc314770c298531661cc39873d462ccb98733661cc39dc3b8770c39851280ac158941160ac158340560ac1582b),
  (64,0x560ac1a034056250c398545e770ee18530a22c458821162084108b1163d8090f6690e81cdb4c690d216e348604c09a634c5eea554aa95566a554aa9530e615179dc3b8614c39873e8614c398731661cc398730e8bcc399b),
  (13,0x1873e861cc398730e7d0fa1f41280ac4a02b)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked25_18_0 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1.certificate_spec (25, 18, 0)).mpr
    (E19Case5Ordered.W025.verifyStream 18 0 codes25_18_0 (by decide +kernel))

private def codes25_5_20 : List (Nat × Nat) := [
  (64,0x4c2720dd1c438a720e41ba388710e41ba3886a0d51c83906a0d51c838a720e41ba3906e8e21c636c710e21bb36c710e21ab356760ec1c43566ac2d85b2b4568a885b0b61dc3b8560ac1a83506c0ac1583506a0d816c2b06c),
  (42,0x21133d54a720dd1c43906e8e205b0b6568ad1510b616c3b8770ac1a8350560d41a8e21c40ac1583506a0d81582b06a0d41b19eb3d7b6add52a61)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked25_5_20 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1.certificate_spec (25, 5, 20)).mpr
    (E19Case5Ordered.W025.verifyStream 5 20 codes25_5_20 (by decide +kernel))

private def codes35_6_24 : List (Nat × Nat) := [
  (23,0x180ca6530182592c32994c060304b0d66b359acd660351a8c060)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked35_6_24 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1.certificate_spec (35, 6, 24)).mpr
    (E19Case5Ordered.W035.verifyStream 6 24 codes35_6_24 (by decide +kernel))

private def codes35_24_0 : List (Nat × Nat) := [
  (2,0x13a9d)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked35_24_0 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1.certificate_spec (35, 24, 0)).mpr
    (E19Case5Ordered.W035.verifyStream 24 0 codes35_24_0 (by decide +kernel))

private def codes25_3_33 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked25_3_33 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1.certificate_spec (25, 3, 33)).mpr
    (E19Case5Ordered.W025.verifyStream 3 33 codes25_3_33 (by decide +kernel))

private def codes25_3_34 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked25_3_34 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1.certificate_spec (25, 3, 34)).mpr
    (E19Case5Ordered.W025.verifyStream 3 34 codes25_3_34 (by decide +kernel))

private def codes25_3_36 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked25_3_36 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1.certificate_spec (25, 3, 36)).mpr
    (E19Case5Ordered.W025.verifyStream 3 36 codes25_3_36 (by decide +kernel))

private def codes25_3_40 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked25_3_40 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1.certificate_spec (25, 3, 40)).mpr
    (E19Case5Ordered.W025.verifyStream 3 40 codes25_3_40 (by decide +kernel))

private def codes25_3_48 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked25_3_48 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1.certificate_spec (25, 3, 48)).mpr
    (E19Case5Ordered.W025.verifyStream 3 48 codes25_3_48 (by decide +kernel))

private def codes25_5_3 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked25_5_3 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1.certificate_spec (25, 5, 3)).mpr
    (E19Case5Ordered.W025.verifyStream 5 3 codes25_5_3 (by decide +kernel))

private def codes25_5_33 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked25_5_33 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1.certificate_spec (25, 5, 33)).mpr
    (E19Case5Ordered.W025.verifyStream 5 33 codes25_5_33 (by decide +kernel))

private def codes25_5_34 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked25_5_34 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1.certificate_spec (25, 5, 34)).mpr
    (E19Case5Ordered.W025.verifyStream 5 34 codes25_5_34 (by decide +kernel))

private def codes25_5_36 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked25_5_36 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1.certificate_spec (25, 5, 36)).mpr
    (E19Case5Ordered.W025.verifyStream 5 36 codes25_5_36 (by decide +kernel))

private def codes25_5_40 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked25_5_40 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1.certificate_spec (25, 5, 40)).mpr
    (E19Case5Ordered.W025.verifyStream 5 40 codes25_5_40 (by decide +kernel))

private def codes25_5_48 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked25_5_48 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1.certificate_spec (25, 5, 48)).mpr
    (E19Case5Ordered.W025.verifyStream 5 48 codes25_5_48 (by decide +kernel))

private def codes25_6_3 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked25_6_3 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1.certificate_spec (25, 6, 3)).mpr
    (E19Case5Ordered.W025.verifyStream 6 3 codes25_6_3 (by decide +kernel))

private def codes25_6_5 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked25_6_5 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1.certificate_spec (25, 6, 5)).mpr
    (E19Case5Ordered.W025.verifyStream 6 5 codes25_6_5 (by decide +kernel))

private def codes25_6_33 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked25_6_33 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1.certificate_spec (25, 6, 33)).mpr
    (E19Case5Ordered.W025.verifyStream 6 33 codes25_6_33 (by decide +kernel))

private def codes25_6_34 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked25_6_34 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1.certificate_spec (25, 6, 34)).mpr
    (E19Case5Ordered.W025.verifyStream 6 34 codes25_6_34 (by decide +kernel))

private def codes25_6_36 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked25_6_36 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1.certificate_spec (25, 6, 36)).mpr
    (E19Case5Ordered.W025.verifyStream 6 36 codes25_6_36 (by decide +kernel))

private def codes25_6_40 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked25_6_40 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1.certificate_spec (25, 6, 40)).mpr
    (E19Case5Ordered.W025.verifyStream 6 40 codes25_6_40 (by decide +kernel))

private def codes25_6_48 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked25_6_48 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1.certificate_spec (25, 6, 48)).mpr
    (E19Case5Ordered.W025.verifyStream 6 48 codes25_6_48 (by decide +kernel))

private def codes25_9_3 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked25_9_3 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1.certificate_spec (25, 9, 3)).mpr
    (E19Case5Ordered.W025.verifyStream 9 3 codes25_9_3 (by decide +kernel))

private def codes25_9_5 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked25_9_5 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1.certificate_spec (25, 9, 5)).mpr
    (E19Case5Ordered.W025.verifyStream 9 5 codes25_9_5 (by decide +kernel))

private def codes25_9_6 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked25_9_6 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1.certificate_spec (25, 9, 6)).mpr
    (E19Case5Ordered.W025.verifyStream 9 6 codes25_9_6 (by decide +kernel))

private def codes25_9_33 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked25_9_33 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1.certificate_spec (25, 9, 33)).mpr
    (E19Case5Ordered.W025.verifyStream 9 33 codes25_9_33 (by decide +kernel))

private def codes25_9_34 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked25_9_34 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1.certificate_spec (25, 9, 34)).mpr
    (E19Case5Ordered.W025.verifyStream 9 34 codes25_9_34 (by decide +kernel))

private def codes25_9_36 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked25_9_36 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1.certificate_spec (25, 9, 36)).mpr
    (E19Case5Ordered.W025.verifyStream 9 36 codes25_9_36 (by decide +kernel))

private def codes25_9_40 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked25_9_40 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1.certificate_spec (25, 9, 40)).mpr
    (E19Case5Ordered.W025.verifyStream 9 40 codes25_9_40 (by decide +kernel))

private def codes25_9_48 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked25_9_48 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1.certificate_spec (25, 9, 48)).mpr
    (E19Case5Ordered.W025.verifyStream 9 48 codes25_9_48 (by decide +kernel))

private def codes25_10_3 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked25_10_3 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1.certificate_spec (25, 10, 3)).mpr
    (E19Case5Ordered.W025.verifyStream 10 3 codes25_10_3 (by decide +kernel))

private def codes25_10_5 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked25_10_5 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1.certificate_spec (25, 10, 5)).mpr
    (E19Case5Ordered.W025.verifyStream 10 5 codes25_10_5 (by decide +kernel))

private def codes25_10_6 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked25_10_6 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1.certificate_spec (25, 10, 6)).mpr
    (E19Case5Ordered.W025.verifyStream 10 6 codes25_10_6 (by decide +kernel))

private def codes25_10_9 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked25_10_9 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1.certificate_spec (25, 10, 9)).mpr
    (E19Case5Ordered.W025.verifyStream 10 9 codes25_10_9 (by decide +kernel))

private def codes25_10_33 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked25_10_33 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1.certificate_spec (25, 10, 33)).mpr
    (E19Case5Ordered.W025.verifyStream 10 33 codes25_10_33 (by decide +kernel))

private def codes25_10_34 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked25_10_34 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1.certificate_spec (25, 10, 34)).mpr
    (E19Case5Ordered.W025.verifyStream 10 34 codes25_10_34 (by decide +kernel))

private def codes25_10_36 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked25_10_36 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1.certificate_spec (25, 10, 36)).mpr
    (E19Case5Ordered.W025.verifyStream 10 36 codes25_10_36 (by decide +kernel))

private def codes25_10_40 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked25_10_40 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1.certificate_spec (25, 10, 40)).mpr
    (E19Case5Ordered.W025.verifyStream 10 40 codes25_10_40 (by decide +kernel))

private def codes25_10_48 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked25_10_48 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1.certificate_spec (25, 10, 48)).mpr
    (E19Case5Ordered.W025.verifyStream 10 48 codes25_10_48 (by decide +kernel))

private def codes25_33_0 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked25_33_0 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1.certificate_spec (25, 33, 0)).mpr
    (E19Case5Ordered.W025.verifyStream 33 0 codes25_33_0 (by decide +kernel))

private def codes25_34_0 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked25_34_0 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1.certificate_spec (25, 34, 0)).mpr
    (E19Case5Ordered.W025.verifyStream 34 0 codes25_34_0 (by decide +kernel))

private def codes25_36_0 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked25_36_0 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1.certificate_spec (25, 36, 0)).mpr
    (E19Case5Ordered.W025.verifyStream 36 0 codes25_36_0 (by decide +kernel))

private def codes25_40_0 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked25_40_0 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1.certificate_spec (25, 40, 0)).mpr
    (E19Case5Ordered.W025.verifyStream 40 0 codes25_40_0 (by decide +kernel))

private def codes25_48_0 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked25_48_0 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1.certificate_spec (25, 48, 0)).mpr
    (E19Case5Ordered.W025.verifyStream 48 0 codes25_48_0 (by decide +kernel))

private def codes35_3_33 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked35_3_33 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1.certificate_spec (35, 3, 33)).mpr
    (E19Case5Ordered.W035.verifyStream 3 33 codes35_3_33 (by decide +kernel))

private def codes35_3_34 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked35_3_34 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1.certificate_spec (35, 3, 34)).mpr
    (E19Case5Ordered.W035.verifyStream 3 34 codes35_3_34 (by decide +kernel))

private def codes35_3_36 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked35_3_36 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1.certificate_spec (35, 3, 36)).mpr
    (E19Case5Ordered.W035.verifyStream 3 36 codes35_3_36 (by decide +kernel))

private def codes35_3_40 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked35_3_40 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1.certificate_spec (35, 3, 40)).mpr
    (E19Case5Ordered.W035.verifyStream 3 40 codes35_3_40 (by decide +kernel))

private def codes35_3_48 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked35_3_48 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1.certificate_spec (35, 3, 48)).mpr
    (E19Case5Ordered.W035.verifyStream 3 48 codes35_3_48 (by decide +kernel))

private def codes35_5_3 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked35_5_3 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1.certificate_spec (35, 5, 3)).mpr
    (E19Case5Ordered.W035.verifyStream 5 3 codes35_5_3 (by decide +kernel))

private def codes35_5_33 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked35_5_33 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1.certificate_spec (35, 5, 33)).mpr
    (E19Case5Ordered.W035.verifyStream 5 33 codes35_5_33 (by decide +kernel))

private def codes35_5_34 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked35_5_34 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1.certificate_spec (35, 5, 34)).mpr
    (E19Case5Ordered.W035.verifyStream 5 34 codes35_5_34 (by decide +kernel))

private def codes35_5_36 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked35_5_36 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1.certificate_spec (35, 5, 36)).mpr
    (E19Case5Ordered.W035.verifyStream 5 36 codes35_5_36 (by decide +kernel))

private def codes35_5_40 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked35_5_40 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1.certificate_spec (35, 5, 40)).mpr
    (E19Case5Ordered.W035.verifyStream 5 40 codes35_5_40 (by decide +kernel))

private def codes35_5_48 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked35_5_48 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1.certificate_spec (35, 5, 48)).mpr
    (E19Case5Ordered.W035.verifyStream 5 48 codes35_5_48 (by decide +kernel))

private def codes35_6_3 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked35_6_3 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1.certificate_spec (35, 6, 3)).mpr
    (E19Case5Ordered.W035.verifyStream 6 3 codes35_6_3 (by decide +kernel))

private def codes35_6_5 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked35_6_5 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1.certificate_spec (35, 6, 5)).mpr
    (E19Case5Ordered.W035.verifyStream 6 5 codes35_6_5 (by decide +kernel))

private def codes35_6_33 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked35_6_33 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1.certificate_spec (35, 6, 33)).mpr
    (E19Case5Ordered.W035.verifyStream 6 33 codes35_6_33 (by decide +kernel))

private def codes35_6_34 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked35_6_34 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1.certificate_spec (35, 6, 34)).mpr
    (E19Case5Ordered.W035.verifyStream 6 34 codes35_6_34 (by decide +kernel))

private def codes35_6_36 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked35_6_36 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1.certificate_spec (35, 6, 36)).mpr
    (E19Case5Ordered.W035.verifyStream 6 36 codes35_6_36 (by decide +kernel))

private def codes35_6_40 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked35_6_40 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1.certificate_spec (35, 6, 40)).mpr
    (E19Case5Ordered.W035.verifyStream 6 40 codes35_6_40 (by decide +kernel))

private def codes35_6_48 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked35_6_48 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1.certificate_spec (35, 6, 48)).mpr
    (E19Case5Ordered.W035.verifyStream 6 48 codes35_6_48 (by decide +kernel))

private def codes35_9_3 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked35_9_3 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1.certificate_spec (35, 9, 3)).mpr
    (E19Case5Ordered.W035.verifyStream 9 3 codes35_9_3 (by decide +kernel))

private def codes35_9_5 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked35_9_5 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1.certificate_spec (35, 9, 5)).mpr
    (E19Case5Ordered.W035.verifyStream 9 5 codes35_9_5 (by decide +kernel))

private def codes35_9_6 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked35_9_6 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1.certificate_spec (35, 9, 6)).mpr
    (E19Case5Ordered.W035.verifyStream 9 6 codes35_9_6 (by decide +kernel))

private def codes35_9_33 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked35_9_33 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1.certificate_spec (35, 9, 33)).mpr
    (E19Case5Ordered.W035.verifyStream 9 33 codes35_9_33 (by decide +kernel))

private def codes35_9_34 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked35_9_34 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1.certificate_spec (35, 9, 34)).mpr
    (E19Case5Ordered.W035.verifyStream 9 34 codes35_9_34 (by decide +kernel))

private def codes35_9_36 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked35_9_36 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1.certificate_spec (35, 9, 36)).mpr
    (E19Case5Ordered.W035.verifyStream 9 36 codes35_9_36 (by decide +kernel))

private def codes35_9_40 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked35_9_40 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1.certificate_spec (35, 9, 40)).mpr
    (E19Case5Ordered.W035.verifyStream 9 40 codes35_9_40 (by decide +kernel))

private def codes35_9_48 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked35_9_48 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1.certificate_spec (35, 9, 48)).mpr
    (E19Case5Ordered.W035.verifyStream 9 48 codes35_9_48 (by decide +kernel))

private def codes35_33_0 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked35_33_0 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1.certificate_spec (35, 33, 0)).mpr
    (E19Case5Ordered.W035.verifyStream 33 0 codes35_33_0 (by decide +kernel))

private def codes35_34_0 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked35_34_0 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1.certificate_spec (35, 34, 0)).mpr
    (E19Case5Ordered.W035.verifyStream 34 0 codes35_34_0 (by decide +kernel))

private def codes35_36_0 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked35_36_0 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1.certificate_spec (35, 36, 0)).mpr
    (E19Case5Ordered.W035.verifyStream 36 0 codes35_36_0 (by decide +kernel))

private def codes35_40_0 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked35_40_0 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1.certificate_spec (35, 40, 0)).mpr
    (E19Case5Ordered.W035.verifyStream 40 0 codes35_40_0 (by decide +kernel))

private def codes35_48_0 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked35_48_0 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1.certificate_spec (35, 48, 0)).mpr
    (E19Case5Ordered.W035.verifyStream 48 0 codes35_48_0 (by decide +kernel))

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1.H3 := by
  intro key hk
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checked25_3_9
  · exact checked25_9_12
  · exact checked25_5_18
  · exact checked25_18_0
  · exact checked25_5_20
  · exact checked35_6_24
  · exact checked35_24_0
  · exact checked25_3_33
  · exact checked25_3_34
  · exact checked25_3_36
  · exact checked25_3_40
  · exact checked25_3_48
  · exact checked25_5_3
  · exact checked25_5_33
  · exact checked25_5_34
  · exact checked25_5_36
  · exact checked25_5_40
  · exact checked25_5_48
  · exact checked25_6_3
  · exact checked25_6_5
  · exact checked25_6_33
  · exact checked25_6_34
  · exact checked25_6_36
  · exact checked25_6_40
  · exact checked25_6_48
  · exact checked25_9_3
  · exact checked25_9_5
  · exact checked25_9_6
  · exact checked25_9_33
  · exact checked25_9_34
  · exact checked25_9_36
  · exact checked25_9_40
  · exact checked25_9_48
  · exact checked25_10_3
  · exact checked25_10_5
  · exact checked25_10_6
  · exact checked25_10_9
  · exact checked25_10_33
  · exact checked25_10_34
  · exact checked25_10_36
  · exact checked25_10_40
  · exact checked25_10_48
  · exact checked25_33_0
  · exact checked25_34_0
  · exact checked25_36_0
  · exact checked25_40_0
  · exact checked25_48_0
  · exact checked35_3_33
  · exact checked35_3_34
  · exact checked35_3_36
  · exact checked35_3_40
  · exact checked35_3_48
  · exact checked35_5_3
  · exact checked35_5_33
  · exact checked35_5_34
  · exact checked35_5_36
  · exact checked35_5_40
  · exact checked35_5_48
  · exact checked35_6_3
  · exact checked35_6_5
  · exact checked35_6_33
  · exact checked35_6_34
  · exact checked35_6_36
  · exact checked35_6_40
  · exact checked35_6_48
  · exact checked35_9_3
  · exact checked35_9_5
  · exact checked35_9_6
  · exact checked35_9_33
  · exact checked35_9_34
  · exact checked35_9_36
  · exact checked35_9_40
  · exact checked35_9_48
  · exact checked35_33_0
  · exact checked35_34_0
  · exact checked35_36_0
  · exact checked35_40_0
  · exact checked35_48_0
