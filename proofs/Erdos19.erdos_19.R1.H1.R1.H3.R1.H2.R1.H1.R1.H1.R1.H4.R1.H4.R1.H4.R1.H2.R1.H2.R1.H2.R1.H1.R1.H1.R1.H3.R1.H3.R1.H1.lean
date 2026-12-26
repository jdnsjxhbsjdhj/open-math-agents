import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1

/-! Check the compact inside-star color certificates. -/

open OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1

private def part42_656_0 (α : Type) (skip color : Nat → α) (branch : List α → α) : α :=
  branch [branch [branch [color 0xb291a312b800, color 0x13299a312b800, color 0x43211ab15b800, color
  0x1b291a312b800, color 0x3da11aa933800, color 0x5b211ab123800, color 0x6201bc848a501, color 0x4b81d4848a501,
  color 0x55a11ac933800], branch [color 0x31902312b800, skip 15, color 0x431903312a000, color 0x132982312b800,
  color 0x3d9902a932000, color 0x532101b12b800, color 0x359903312a000, color 0x1051b31d0a605, color
  0x4b1903312a000], branch [skip 15, color 0x18291a312b800, color 0x30211ac933800, color 0x58211ab123800, color
  0x58211ab15b800, color 0x38211ab15b800, color 0x50211ac933800], branch [skip 15, skip 15, color
  0x38a91b312a000, color 0x50a119b12b800, color 0x58a91b312a000, color 0x38a91b312a000, color 0x48a91b312a000],
  skip 15, skip 15, branch [skip 15, skip 15, color 0x341922c933800, color 0x1c211ab15b800, color
  0x5c291b312a000, color 0x5c192ab15a000, color 0x602c093c03209], skip 15, skip 15, skip 15, branch [color
  0x53a119a933800, color 0x5ba91b312a000, color 0x5b992ac932000, skip 15], branch [], branch [], branch [],
  branch [], skip 15, skip 15], branch [branch [color 0x23c11a312b800, skip 15, color 0x2bc91a312b800, color
  0x2b591a312b800, color 0x6391b8020e501, skip 15, skip 15], branch [color 0xb211c312b800, color
  0x10c19b312a000, color 0x40a11b315b800, color 0x18c91b312a000, color 0x38c91a2933800, color 0x58a11b312b800,
  color 0x30a11b315b800, color 0x4a91b8050a101, color 0x50c91a4933800], branch [color 0x13598231ab800, skip 15,
  color 0x5091b8021e501, color 0x5b49023129800, color 0x5d11b8020e501, color 0x6511b8020e501, color
  0x3541893b05404, color 0x481bbc81d4582], branch [skip 15, color 0x1cd91a312b800, color 0x21c91a4933800, color
  0x21d91a312b800, color 0x59a11b315b800, color 0x39c11a315b800, color 0x51c91a4933800], branch [skip 15, skip
  15, color 0x6511b8020e501, color 0x511b8020e501, color 0x3d11d0020e501, color 0x1521b8020e501], skip 15, skip
  15, branch [skip 15, skip 15, color 0x6011ba3208501, color 0x5c211b312ba00, color 0x2b4c513909b04, color
  0x811ba3208501], skip 15, skip 15, skip 15, branch [color 0x5aa11b312ba00, color 0x591b8020e501, skip 15],
  branch [], branch [], branch [], skip 15, skip 15], branch [branch [color 0x3db11a312c000, color
  0x5ce51a1298583, color 0xdb11a312b800, color 0x4db8ccbb1d582, color 0x15b19a312b800, color 0x6239b8048a501,
  color 0x959d43c01304, color 0x13b1d0048a501], branch [skip 15, color 0x5036380209d01, color 0x2598331d09605,
  color 0x183e380209d01, color 0x53e380209d01, color 0x483e380209d01, color 0x1036380209d01], branch [skip 15,
  color 0x6031ba020e501, color 0x10399a312b800, color 0x2b09d43c01304, color 0x4839ba020e501, color
  0x1031ba020e501], skip 15, branch [skip 15, skip 15, color 0x343923492b800, color 0x14399b312a000, color
  0x2539b8020e501, color 0x2b09d13904304, color 0x8363a3208501], skip 15, skip 15, skip 15, branch [color
  0x5ab91b312a000, color 0x4389d5e181304, color 0x298e513c01b04, skip 15], branch [], branch [], branch [],
  branch [], skip 15, skip 15], branch [branch [color 0xd91b312a000, color 0xb591a312b800, color
  0x40d91b312a000, color 0x10d99b312a000, color 0x28d91b312a000, color 0x18d11b312a000, color 0x30d11b312a000,
  color 0x52ce38050a101, color 0x48d11b312a000], branch [color 0x1b591a312b800, skip 15, color 0x5c9d2212e0583,
  color 0x34d638050a181, color 0x5a51b8048a501, color 0x6251b8048a501, color 0x4d2985ba8c908, color
  0x4151b43c01304], branch [skip 15, color 0x14d99a312b800, color 0x39d91b312a000, color 0x59d11a312b800, color
  0x29d11b312a000, color 0x39d11b312a000, color 0x49d11b312a000], branch [skip 15, skip 15, color
  0x6051ba020cd01, color 0x2b51b43c01304, color 0x18563a020cd01, color 0x1051ba020cd01], skip 15, skip 15,
  branch [skip 15, skip 15, color 0x5bd6316101c04, color 0x5a511a312b980, color 0x2dd1b13904304, color
  0x8563a3208501], skip 15, skip 15, skip 15, branch [color 0x5ad11a312b980, color 0x5d638020cd01, skip 15],
  branch [], branch [], branch [], skip 15, skip 15], branch [branch [color 0x43891b315a000, color
  0x13899b312a000, color 0x13899c4932000, color 0x1b891b312a000, color 0x1b891b315a000, color 0x5b891b312a000,
  color 0x3c091b315a000, color 0x53891c4932000], branch [color 0x100ac3312a000, color 0x8311a4933800, color
  0x2029ba020d101, color 0x10099b315a000, color 0x5029ba020d101, color 0x380943315a000, color 0x1029ba020e501],
  branch [color 0x28b144315a000, color 0x38919b33aa000, color 0x5129b8020d101, color 0x58919b33a9000, color
  0x2129b8020d101, color 0x3892c331aa000, color 0x152638010a501], branch [color 0xc311a4933800, color
  0x3092c349aa000, color 0x38b1442932000, color 0x58b11a315b800, color 0x20b144312a000, color 0x30924331db800,
  color 0x40b1444932000], branch [color 0x9419b312a000, color 0x328944495a000, color 0x390ac3312a000, color
  0x59099b312a000, color 0x510ac1b12a000, color 0x310ac3312a000, color 0x410ac3312a000], branch [color
  0x3c091c4932000, color 0x320944495a000, color 0x232e38020d101, color 0x5c091b315a000, color 0x520941b15a000,
  color 0xa903318ca285, color 0x82e3a3208101], branch [color 0x50b119c932000, color 0x58b11c312a000, color
  0x33891c4932000, color 0x4899443931800], branch [color 0x59099a4933800, color 0x1c06523c01304, color
  0x6029ba5208101, color 0x4d09443932000], branch [color 0x59891b312a000, color 0x1b2d38050a101, color
  0x522e38020d101, color 0x4b093b192a000], branch [color 0x5b891c2932000, color 0x1b40bcc9bd582, color
  0x1b86516401b04, color 0x4b893c2932000], branch [], branch [], branch [], branch [], branch [], branch []],
  branch [branch [color 0x5021bc848a501, color 0x9d91a4933800, color 0x3021bc848a501, color 0x59b11a315b800,
  color 0x5021bc848a281, color 0x4821bc848a501, color 0x1021bc848a501], branch [skip 15, color 0x5021b8048a501,
  color 0x33d91a4934000, color 0x3021b8048a501, color 0x5021b8048a281, color 0x183e500209d01, color
  0x103e500209d01], branch [skip 15, color 0x312538048a181, color 0x2921b8048a501, color 0x58b19a33ac100, color
  0x192638048a501, color 0x1521b8048a501], skip 15, branch [color 0x364d38050a181, color 0x2d09b804e2501, color
  0x1d3e413b01c04, color 0x5ab19231db900, color 0x6521b8048a501, color 0xe39d0048a501], branch [color
  0x3049ba1a08501, color 0x2b21b8048a501, color 0x3521b8048a501, color 0x5a319a33dc100, color 0x2d21b8048a501,
  color 0x839d23208501], branch [color 0x13599a4933800, color 0x51be50048a281, color 0x6321b8048a501, color
  0x4db13a315c000], branch [color 0x52b9d0048a281, color 0x62a1b8048a501, color 0x1abe50048a501], branch [color
  0x4846513b29c04, color 0x6321b8048a501, color 0x1b3e50048a501], branch [color 0x35a1b8048a501, color
  0x1c16543981304, color 0x39b45163a9b04], branch [], branch [], branch [], branch [], branch []], branch
  [branch [skip 15, color 0x9b1033129800, color 0x14b282312b800, color 0x59318331a9000, color 0x513201b1ab800,
  color 0x39328331aa000, color 0x54b103312a000], branch [skip 15, skip 15, color 0x59b103312a000, color
  0x501e380209d01, color 0x51b102312b980, color 0xd81b31d09605, color 0x1056380209d01], branch [skip 15, color
  0x583102312b800, color 0x2851ba020e501, color 0x2051ba020e501, color 0x3809d2021e501, color 0x1051ba020e501],
  skip 15, skip 15, branch [color 0x5c3103312a000, color 0x28563a3208501, color 0x501e3a3208501, color
  0x5c318331aa100, color 0x523102312b980, color 0x8563a3208501], branch [color 0x15b183312a000, color
  0x55b101b12a000, color 0x12c51992e0203, color 0x4db103312a000], branch [color 0x50b102312b980, color
  0x4d03bcc9d0d82, color 0x4503bcc9d0d82], branch [color 0x59318231ab900, color 0x3c61d23c01304, color
  0x3461d23b01404], branch [color 0x5ab18331aa100, color 0x52b102312b980, color 0xa81b31d0a605], branch [],
  branch [], branch [], branch [], branch []], branch [skip 15, skip 15, branch [color 0x50c919c932000, color
  0x58991b312a000, color 0x58991b315a000, color 0x38991b315a000], branch [color 0x1549994932000, color
  0x5049ba5208281, color 0x1508331d0a605, color 0x4d123b31dc000], branch [color 0x59c91b312a000, color
  0x3a49b8020e501, color 0x130833150a605, color 0x82e513c29b04], branch [color 0x5b991b315a000, color
  0x2649b8020e501, color 0xa01b318ca605, color 0xdae513c29b04], branch [], branch [], branch [], branch [],
  branch [], branch []], branch [skip 15, skip 15, skip 15, skip 15, branch [color 0x5d3999312c200, color
  0xd58331d09605, color 0xad8131d0a605], branch [color 0x51b91b312a180, color 0x256380209d01, color
  0x3a06500209d01], branch [color 0x52391b315a180, color 0x5b391b492c200, color 0x9d8332d09605], branch [],
  branch [], branch [], branch [], branch []], branch [skip 15, skip 15, skip 15, skip 15, branch [color
  0x3201ba020e501, color 0x3a01d2020e501, color 0x3a01d2020e501], branch [color 0x2601ba020e501, color
  0x5601ba020d281, color 0x3e01d2020e501], branch [], branch [], branch [], branch [], branch []], branch [skip
  15, skip 15, skip 15, skip 15, skip 15, branch [color 0x5b099b4baa100, color 0x2611b8020e501, color
  0xa40331d0a605], branch [], branch [], branch [], branch [], branch []], skip 15, skip 15, skip 15, branch
  [skip 15, skip 15, skip 15, skip 15, branch [color 0x5bc19b325b900, color 0x5341224933980, color
  0x5bc123312ba00], branch [], branch [], branch [], branch [], branch []], skip 15, skip 15, skip 15, skip 15,
  skip 15, branch [branch [], branch [], branch [], branch [], skip 15], branch [], branch [], branch [],
  branch [], branch [], skip 15, skip 15]

private def part42_656_1 (α : Type) (skip color : Nat → α) (branch : List α → α) : α :=
  branch [branch [branch [color 0x50e2380235d01, skip 15, color 0x2cba1b312b800, color 0x5d3b406242c86, color
  0x15e2112298583, skip 15, skip 15], branch [color 0xb3a9a312b800, color 0x3c102ab1d3d82, color
  0x413a1b33dc000, color 0x5c102ac9d3d82, color 0x5b6238020e501, color 0x5d229b312a000, color 0x353a1b315b800,
  color 0xcd4513c29b04, color 0x14b1d1632c384], branch [color 0x13398231ab800, skip 15, color 0x233982312b800,
  color 0x32183312a000, color 0x2b3982312b800, skip 383, color 0x35b982312b800, color 0x1c5a112298603, color
  0x4b2183312a000], branch [skip 15, color 0x193a9a33ac000, color 0x31ba1b495b800, color 0x21ba9a312b800, color
  0x5939aa31db800, color 0x1ce238020e501, color 0x49ba1b315b800], branch [skip 15, skip 15, color
  0x20ba9a312b800, skip 383, color 0x58ba9a312b800, color 0x38a29b312a000, color 0x48ba9a312b800], skip 15,
  skip 15, branch [skip 15, skip 15, color 0x3439a24933800, skip 383, color 0x5a3a9a312b800, color
  0x5a39aa315b800, color 0x4c3a1b315b800], skip 15, skip 15, skip 15, branch [skip 383, color 0x5aba1b3123800,
  color 0x5ba1ab315a000, skip 15], skip 383, branch [], branch [], branch [], skip 15, skip 15], branch [branch
  [color 0x4493d13b01c04, color 0xb429a312b800, color 0x508638030a501, color 0x4491d26301384, color
  0x5b0238020e501, skip 383, color 0x650238020e501, color 0x20311e129a583, color 0x4c382a81cbd82], branch
  [color 0x4a0638028a501, skip 15, color 0x23429a312b800, color 0x9b12212e0583, color 0x1b94516301b84, skip
  383, color 0x3b11d43c01304, color 0xb11d43c01304, color 0x4db84c81d3d82], branch [skip 15, color
  0x548238020e501, color 0x628238020e501, skip 383, color 0x248638028a501, color 0x39c29b312a000, color
  0x148238020e501], branch [skip 15, skip 15, color 0x4611d16304384, skip 383, color 0x2b11d43c01304, color
  0x38429a312b800, color 0x49b84c80d3d82], skip 15, skip 15, branch [skip 15, skip 15, color 0x39c2a33129800,
  skip 383, skip 383, color 0x2b13d13901b04, color 0x4a384c81d3d82], skip 15, skip 15, skip 15, branch [skip
  383, skip 383, color 0x2993d13c01b04, skip 15], skip 383, skip 383, branch [], branch [], skip 15, skip 15],
  branch [branch [color 0xb29a312b800, color 0x40b29a312b800, color 0x52da38020e501, color 0x10b29a312b800,
  color 0x38ca9b312a000, skip 383, color 0x62d03a020dd01, color 0x11d5b49d0a605, color 0x50ca9b312a000], branch
  [color 0x1db29a312b800, skip 15, color 0x25b29a312b800, color 0x2a191d92e0203, color 0x3db29a312b800, skip
  383, skip 383, skip 383], branch [skip 15, color 0x11ca9a312b800, color 0x39ca9b312a000, skip 383, skip 383,
  skip 399, color 0x51ca9b312a000], branch [skip 15, skip 15, color 0x20329a312b800, skip 383, skip 383, skip
  383], skip 15, skip 15, branch [skip 15, skip 15, color 0x344a9b212b800, skip 383, skip 383, skip 383], skip
  15, skip 15, skip 15, branch [skip 383, skip 383, skip 15], skip 383, skip 383, skip 383, skip 15, skip 15],
  branch [branch [color 0x418a1b315b800, color 0x118a9b312a000, color 0x118a1b315b800, color 0x1b8a9b312a000,
  skip 383, skip 383, color 0x3cde40028a501, color 0x14de38028a501], branch [color 0x400a1b315b800, color
  0x280a1b315b800, color 0x380a1b315c000, color 0x180a9a312b800, skip 383, skip 383, color 0x380a1b315b800,
  color 0x480a1b315b800], branch [color 0x40929b33aa000, color 0xdcd3498b2605, color 0xca9b312a000, color
  0x30ca9a492b800, skip 383, skip 383, color 0xdcb5498b2505, color 0x50ca9b312a000], branch [color
  0x140a1b315b800, color 0x1c0a9b312a000, color 0xae3a1208501, skip 383, skip 383, color 0x60aa3e1208501, color
  0x12b1a1642d384], branch [color 0x40a1b315b800, color 0x1c0a9a312b800, color 0x3c0a1b295b800, skip 383, skip
  383, color 0x340a1b315b800, color 0x4c0a1b315b800], branch [color 0x10a9b312a000, color 0x23d04cb1d3d82,
  color 0x3b0a9b492a000, skip 383, skip 383, color 0x28cd3498b2605, color 0x4b0a9b412a000], branch [color
  0x1ad4308cb2605, color 0x4399226129b84, color 0x1c0a9b312a000, skip 383, skip 383, skip 383, color
  0x131ba13929b04], branch [skip 383, skip 383, color 0x63aa38020e501, skip 399], branch [skip 383, skip 383,
  color 0x350a1b315b800, skip 399], branch [skip 383, skip 383, color 0x318a9b312a000, skip 399], branch [skip
  383, skip 383, skip 383, color 0x4b89bb295a000], skip 383, skip 383, skip 383, branch [], branch [], branch
  []], branch [branch [color 0x9921b355b800, color 0x11ba9b312a000, color 0x11ba1b315c000, color
  0x193a9b352a000, skip 383, skip 383, skip 399, color 0x13b238020e501], branch [skip 15, color
  0x10329a312b800, color 0xc49d1632c384, color 0x18329a312b800, skip 383, skip 383, skip 383], branch [skip 15,
  color 0x1d0a38020e501, color 0x493238020e501, color 0x32159e1298203, skip 383, skip 383, skip 383], skip 15,
  branch [color 0x404baac9e5582, color 0x1c329a312b800, color 0x598a38020e501, skip 383, skip 383, skip 383],
  branch [color 0x43c82ab1d3d82, color 0x51942632cb84, color 0x5d0a38020e501, skip 383, skip 383, skip 383],
  branch [color 0x100e3a3208501, color 0x143a1b315c000, color 0x1c3a9b312a000, skip 383, skip 383, skip 383],
  branch [skip 383, skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383], branch [skip 383,
  skip 383, skip 383], branch [skip 383, skip 383, skip 383], skip 383, skip 383, skip 383, skip 383, skip
  383], branch [branch [skip 15, color 0x3a304cb1d3d82, color 0x4491bb6329384, color 0x31da9a492b800, skip 383,
  skip 383, skip 399, color 0x13a63c848a501], branch [skip 15, color 0x11b29a312b800, color 0x14a03e028a501,
  color 0x1db29a312b800, skip 383, skip 383, skip 383], branch [skip 15, skip 15, color 0x49263c848a501, color
  0x52654bc8a501, skip 383, skip 383, skip 383], skip 15, skip 15, branch [color 0x150e3c84e2501, color
  0x1329a312b800, color 0x3b5a9a492b800, skip 383, skip 383, skip 383], branch [color 0x13263c848a501, color
  0x32654bc8a501, color 0x1a329a312b800, skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383,
  skip 383], branch [skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383], branch [skip 383,
  skip 383, skip 383], skip 383, skip 383, skip 383, skip 383, skip 383], branch [branch [skip 15, skip 15,
  color 0x1318331aa000, color 0x31da824929800, skip 383, skip 383, skip 399, color 0x4d3183312a000], branch
  [skip 15, skip 15, color 0x14d638028a501, color 0x13b182312c000, skip 383, skip 383, skip 383], branch [skip
  15, skip 15, color 0x41bb04c883d82, color 0x3832823129800, skip 383, skip 383, skip 383], skip 15, skip 15,
  skip 15, branch [color 0x423b04c983d82, color 0x43183312a000, color 0x325982492b800, skip 383, skip 383, skip
  383], branch [skip 383, skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383], branch [skip
  383, skip 383, skip 383], branch [skip 383, skip 383, skip 383], skip 383, skip 383, skip 383, skip 383, skip
  383], branch [skip 15, skip 15, skip 15, branch [skip 383, skip 383, skip 383, skip 399], branch [skip 383,
  skip 383, skip 383, skip 399], branch [skip 383, skip 383, skip 383, skip 399], branch [skip 383, skip 383,
  skip 383, skip 399], skip 383, skip 383, skip 383, skip 383, skip 399, branch []], branch [skip 15, skip 15,
  skip 15, skip 15, branch [skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383], branch [skip
  383, skip 383, skip 383], skip 383, skip 383, skip 383, skip 383, skip 383], branch [skip 15, skip 15, skip
  15, skip 15, skip 15, branch [skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383], skip 383,
  skip 383, skip 383, skip 383, skip 383], branch [skip 15, skip 15, skip 15, skip 15, skip 15, skip 15, branch
  [skip 383, skip 383, skip 383], skip 383, skip 383, skip 383, skip 383, skip 383], skip 15, skip 15, skip 15,
  skip 15, branch [skip 15, skip 15, skip 15, skip 15, branch [skip 383, skip 383, skip 383], skip 383, skip
  383, skip 383, skip 383, skip 383], skip 15, skip 15, skip 15, skip 15, skip 15, branch [skip 383, skip 383,
  skip 383, skip 383, skip 15], skip 383, skip 383, skip 383, skip 383, skip 383, skip 15, skip 15]

private def part42_656_2 (α : Type) (skip color : Nat → α) (branch : List α → α) : α :=
  branch [branch [branch [color 0x33a1a312b800, color 0x1c0dd13b01c04, color 0x413b1b33aa000, color
  0x11b232492b800, color 0x293b1b33aa000, color 0x5d3219b12b800, color 0x653db8020e501, color 0x21009e1298583,
  color 0x4c382a81d3d82], branch [color 0x1db21a312b800, skip 15, color 0x45b21a312b800, color 0x5b21a312b800,
  color 0x2db21a312b800, skip 383, color 0x35ba1a312b800, color 0x24809a1298583, color 0x4db21a312b800], branch
  [skip 15, color 0x11ba1a312b800, color 0x64b5b8028a501, color 0x51ba1a312b800, color 0x29bb1b312a000, color
  0x4d38b8020e501, color 0x14b5b80238d01], branch [skip 15, skip 15, color 0x38321a312b800, skip 383, color
  0x28321a312b800, color 0xb5c513c01b04, color 0x483a1a312b800], skip 15, skip 15, branch [skip 15, skip 15,
  color 0x3439a3492b800, skip 383, color 0x543a19b12b800, color 0x2c3b1b312a000, color 0xd35ba0238d01], skip
  15, skip 15, skip 15, branch [skip 383, color 0x52ba19b12b800, color 0x5abb1b312a000, skip 15], skip 383,
  branch [], branch [], branch [], skip 15, skip 15], branch [branch [color 0xb21a312b800, color
  0x40b21a312b800, color 0x52de08020d101, color 0x10b21a312b800, color 0x28cb1b312a000, color 0x50b219b12b800,
  color 0x62d5b8020e101, color 0x3ad588050a101, color 0x50cb1b312a000], branch [color 0x1db21a312b800, skip 15,
  color 0x525e08048a501, color 0x5b4a1a312b800, color 0x5a5638048a501, color 0x63d5d0020e501, color
  0x1bd588048a501, color 0x13d5d0048a501], branch [skip 15, color 0x11ca1a312b800, color 0x39cb1b312a000, color
  0x18563a020dd01, color 0x4d638020dd01, color 0x4850ba020dd01, color 0x10563a020dd01], branch [skip 15, skip
  15, color 0x6055ba020e501, color 0x385652020dd01, color 0x1850ba020dd01, color 0x10563a020dd01], skip 15,
  skip 15, branch [skip 15, skip 15, color 0x6350b8020dd01, color 0x1d58b8020e501, color 0x558b8020e501, color
  0x1350b8020dd01], skip 15, skip 15, skip 15, branch [color 0x52ca1a312b980, color 0x5d638020dd01, skip 15],
  branch [], branch [], branch [], skip 15, skip 15], branch [branch [color 0x9b21a315b800, color
  0x118b1b312a000, color 0x118a1a4933800, color 0x190b1b33aa000, color 0x518a1a315b800, color 0x590b1b33aa000,
  color 0x398b1b315a000, color 0x518b1c4932000], branch [color 0x400b1b315a000, color 0x280a1a315b800, color
  0x300a1a4933800, color 0x180a1a312b800, skip 383, color 0x580a1b3123800, color 0x380a1a315b800, color
  0x500a1a4933800], branch [color 0x40931b33aa000, color 0x40b21a312b800, color 0x931b33aa000, color
  0x309a324929800, skip 383, color 0x50b219b12b800, color 0x38c31b312a000, color 0x1525be010a501], branch
  [color 0x140a324931800, color 0x3409b3192a000, color 0x3b09c42932000, color 0x540b19b15a000, color
  0x5c0b1b312a000, color 0x612d88020d101, color 0x4309c44932000], branch [color 0x9a324931800, color
  0x18b21a312b800, color 0x389a322931800, skip 383, color 0x5a8a1b3123800, color 0x340a1a315b800, color
  0x489a324131800], branch [color 0x10b1b312a000, color 0x3289b24993800, color 0x2b09c3492a000, skip 383, color
  0x1a8a1a315b800, color 0x3289c3315a000, color 0x4309c3492a000], branch [color 0x409b44932000, color
  0x3209b2495b800, color 0x3409b3192a000, skip 383, color 0x1c0a1a315b800, color 0x5c0b1b312a000, color
  0x5409b44932000], branch [color 0x500a19c933800, color 0x580b1b312a000, color 0x3009b44932000, color
  0x480b443931800], branch [skip 383, color 0x5d0a1b3123800, color 0x350a1a4933800, color 0x4d0a323931800],
  branch [skip 383, color 0x518a19b12b800, color 0x522dba020d101, color 0x4b09b3192a000], branch [skip 383,
  color 0x538a19a933800, color 0x5a8b1b312a000, color 0x4b89b42932000], skip 383, branch [], branch [], branch
  [], branch [], branch []], branch [branch [color 0x9b21a315b800, color 0x11bb1b312a000, color
  0x11b21a4933800, color 0x1cbb1b312a000, color 0x51b21a315b800, color 0x59bb1b312a000, color 0x39d31b315a000,
  color 0x49bb1b315a000], branch [skip 15, color 0x855ba0260d01, color 0x58321a4933800, color 0x2035ba020e501,
  color 0x2855ba020e501, color 0x180dba020e501, color 0x1035ba020e501], branch [skip 15, color 0x1950b8020e501,
  color 0x58bb1b312a000, color 0x5135b8020e501, color 0x50b21a312b980, color 0x395588020e501, color
  0x1535b8020e501], skip 15, branch [color 0x58b21a4933800, color 0x5043aac9e5582, color 0x59b0b8020e501, color
  0x58d31b312ba00, color 0x618db8020e501, color 0x498d61298203], branch [color 0x5a91b349da000, color
  0x23c02ab1d3d82, color 0x58b6380260d01, color 0x51321a312b980, color 0x60d5b80260d01, color 0x4bc62ab1d3802],
  branch [color 0x5c3b1b315a000, color 0x45c9d1392dc04, color 0x20358a3208501, color 0x54321a315b980, color
  0x5c531b312ba00, color 0x100dba3208501], branch [color 0x55b219c933800, color 0x5035ba1d08281, color
  0x35b9b3495a000, color 0x4dd31b315a000], branch [color 0x59531b312ba00, color 0x3c49d13c2db04, color
  0x23009e129a583], branch [color 0x51b21a312b980, color 0x6235b8020e501, color 0x45c82ac9d3d82], branch [color
  0x53b21a2933980, color 0x5ad31b312ba00, color 0x3db0d0020e501], branch [], branch [], branch [], branch [],
  branch []], branch [branch [skip 15, color 0x29b21a315b800, color 0x1da1a4933800, color 0x1cb21a312b800, skip
  383, color 0x59b21a312b800, color 0x39b21a315b800, color 0x51da1a4933800], branch [skip 15, color
  0x6520b8028a501, color 0x31da1a4933800, color 0x3525b8028a501, color 0x52a5b8048a281, color 0x18258e028a501,
  color 0x1025be028a501], branch [skip 15, skip 15, color 0x58b21a312b800, color 0x125d63c8a501, skip 383,
  color 0x19258e048a501, color 0x1525be048a501], skip 15, skip 15, branch [color 0x5ab21a315b800, color
  0x1bd84cb1d3d82, color 0x5d20be048a501, skip 383, color 0x65258e048a501, color 0xd3d8e048a501], branch [color
  0x345a1a4933800, color 0x3258e3c8a501, color 0x35258e048a501, skip 383, color 0x2d258e048a501, color
  0xb258e048a501], branch [skip 383, color 0x2359b2492b800, color 0x61a5bc848a501, color 0x4b5a323931800],
  branch [color 0x503dd63c8a281, color 0x603dd23a0e501, color 0x183d8e3c8a501], branch [skip 383, color
  0x6325be048a501, color 0x1b3d8e048a501], branch [skip 383, color 0x55a63e048a281, color 0x1da0be048a501],
  skip 383, branch [], branch [], branch [], branch []], branch [branch [skip 15, skip 15, color
  0x1318331aa000, color 0x34d982492b000, skip 383, color 0x51b2023129800, color 0x39db033129800, color
  0x54b183312a000], branch [skip 15, skip 15, color 0x59318331aa000, color 0x501dbe028a501, color
  0x51b202312b980, color 0x38558e028a501, color 0x1055be028a501], branch [skip 15, skip 15, color
  0x583182312b800, color 0x1d80b089b2605, skip 383, color 0x51923290b1b8a, color 0x1be04c883d82], skip 15, skip
  15, skip 15, branch [color 0x5c3183312a000, color 0x3558a3a0e501, color 0x530dba0218d01, skip 383, color
  0x51b202312b980, color 0xb558a020e501], branch [skip 383, color 0x55b181b12a000, color 0x3581b3492a000, color
  0x4db183312a000], branch [color 0x535a1a012b980, color 0x63d5b8020e501, color 0x453e04c983d82], branch [skip
  383, color 0x651dba020e501, color 0x453e04a183d82], branch [skip 383, color 0x52b202312b980, color
  0x433e04b985582], skip 383, branch [], branch [], branch [], branch []], branch [skip 15, skip 15, skip 15,
  branch [color 0x504a19c933800, color 0x5b981b012c200, color 0x581b1b315a000, color 0x4811bb31da000], branch
  [skip 383, color 0x5d1a1b3123800, color 0x5d1a1a4933800, color 0x4d1a1a3934000], branch [skip 383, color
  0x51ca19b12b800, color 0x29cb1b312a000, color 0x3a48d2020e501], branch [skip 383, color 0x534a19c933800,
  color 0x5b9b1b312a000, color 0x4b9b1b315a000], skip 383, branch [], branch [], branch [], branch [], branch
  []], branch [skip 15, skip 15, skip 15, skip 15, branch [color 0xa54b360da806, color 0x5a44b360da806, color
  0x3c59d260a9304], branch [color 0x51da1a312b980, color 0x255b8028a501, color 0x3a5588020e501], branch [color
  0x531a1a4933980, color 0x5b9b1b312ba00, color 0x3e058e028a501], branch [], branch [], branch [], branch [],
  branch []], branch [skip 15, skip 15, skip 15, skip 15, skip 15, branch [skip 383, color 0x4d983cc8d6582,
  color 0x3834516429b04], branch [skip 383, color 0x5625be050a281, color 0x3db4516429b04], skip 383, branch [],
  branch [], branch [], branch []], branch [skip 15, skip 15, skip 15, skip 15, skip 15, skip 15, branch [skip
  383, color 0x538a1a312b980, color 0x3e158a020e501], skip 383, branch [], branch [], branch [], branch []],
  skip 15, skip 15, skip 15, skip 15, branch [skip 15, skip 15, skip 15, skip 15, branch [skip 383, color
  0x53421a2133980, color 0x5bc31b312ba00], skip 383, branch [], branch [], branch [], branch []], skip 15, skip
  15, skip 15, skip 15, skip 15, branch [skip 383, branch [], branch [], branch [], skip 15], skip 383, branch
  [], branch [], branch [], branch [], skip 15, skip 15]

private def part42_656_3 (α : Type) (skip color : Nat → α) (branch : List α → α) : α :=
  branch [branch [branch [color 0x40ad13b01c04, color 0x5c0ad13901c04, color 0x4c382a8c9bd82, color
  0x34392acb9d582, skip 383, color 0x398ad43c01304, color 0x9dad43c01304, color 0x4c392a849bd82], branch [color
  0x9ba1b312a000, color 0x3c123060c2b86, skip 383, color 0x4be38028a501, color 0x1cbe38020e501, color
  0x14bb38020e501], branch [skip 15, skip 15, color 0x400ad13b01c04, skip 383, color 0x2bb21bb12a000, color
  0x49be3a020e501, color 0x11bb3a020e501], skip 15, branch [skip 15, skip 15, color 0x343a23492b800, skip 383,
  skip 383, color 0x430ad13901b04, color 0xd3b3a020e501], skip 15, skip 15, skip 15, branch [skip 383, skip
  383, color 0x438ad46181304, skip 15], skip 383, skip 383, branch [], branch [], skip 15, skip 15], branch
  [branch [color 0x38b21c312a000, color 0x20b3c4312a000, color 0xb4a1c312a000, color 0x28961d9498203, skip 383,
  color 0x22d638050a101, color 0x1ad638050a101, color 0x48e14c81d3d82], branch [color 0x9cb9a312b800, color
  0x64d338020e501, skip 383, color 0x2563800b2501, color 0x1a0e3800b2501, color 0x12563800b2501], branch [skip
  15, skip 15, color 0x605338020dd01, color 0x1d638020dd01, color 0x185638020dd01, color 0x105338020dd01], skip
  15, branch [skip 15, skip 15, color 0x60533a3208501, skip 383, color 0x50e380236501, color 0x8533a3208501],
  skip 15, skip 15, skip 15, branch [skip 383, color 0x2961d9498203, skip 15], skip 383, branch [], branch [],
  skip 15, skip 15], branch [branch [color 0x10da1b33aa000, color 0x40da1b312a000, color 0x40da1b312a000, color
  0xda1b312a000, color 0x28da1b312a000, skip 383, color 0x30d21b312a000, color 0x1ad63a050c901, color
  0x48d21b312a000], branch [color 0x1b5b9a312b800, skip 15, color 0x5c52b13901c04, color 0x14502ac993d82, color
  0x5b5638020cd01, color 0x3cd2b13c01b04, color 0x20491e129a583, color 0x4c382a8194d82], branch [skip 15, color
  0x1db9a312b800, color 0x21db9a312b800, skip 383, color 0x29d39a312b800, color 0x39d21b312a000, color
  0x49d39a312b800], branch [skip 15, skip 15, color 0x60533a020cd01, color 0x2d638020cd01, color
  0x18563a020cd01, color 0x10533a020cd01], skip 15, skip 15, branch [skip 15, skip 15, color 0x20dab11d0a605,
  skip 383, color 0x45b2d13901b04, color 0xb563a020cd01], skip 15, skip 15, skip 15, branch [skip 383, color
  0x43b2d46181304, skip 15], skip 383, branch [], branch [], skip 15, skip 15], branch [branch [color
  0x138a43312a000, color 0x9939a4c33800, color 0x202b3a020d101, skip 383, color 0x2ca638028a101, color
  0x3c0a43315a000, color 0x14a338028a501], branch [color 0x438a1b315a000, color 0x2b8a1b315a000, color
  0x38a1c4932000, color 0x1b8a1b312a000, skip 383, color 0x5b8a1b312a000, color 0x3c0a1b315a000, color
  0x538a1c4932000], branch [color 0x92e38020d101, color 0x12b523a0e101, color 0x38b21c312a000, skip 383, skip
  383, color 0x38b244312a000, color 0x15233e010a501], branch [color 0xb121c4c32000, color 0x30ae38050a101,
  color 0x3b0a442932000, skip 383, color 0x50ae38050a101, color 0x20ae38050a101, color 0x430a444932000], branch
  [color 0x10a43312a000, color 0xac21b315a000, color 0x2b0a43492a000, skip 383, skip 383, color
  0x328a43315a000, color 0x428a43315a000], branch [color 0x20bc44932000, color 0xa339a4933800, color
  0x320bc3192a000, skip 383, skip 383, color 0x5a0bc3312a000, color 0x420bc44932000], branch [skip 383, color
  0x53ab38050a101, color 0x63ab38020d101, color 0x480a443932000], branch [skip 383, color 0x58b21c312a000,
  color 0x338a1c4932000, color 0x489a443931800], branch [skip 383, skip 383, color 0x522b3a020d101, color
  0x4b0a3b192a000], branch [skip 383, skip 383, color 0x1c02d43981304, color 0x4b8a3c2932000], skip 383, skip
  383, branch [], branch [], branch [], branch []], branch [branch [color 0xa563800b2501, color 0x9b39a4933800,
  color 0x24b63800b2501, skip 383, color 0x54a63800b5281, color 0x180e3a020e501, color 0x12363800b2501], branch
  [skip 15, color 0x500e38020e501, color 0x1b63a1a08501, color 0x205338020e501, color 0x502638050e281, color
  0x180e38020e501, color 0x103638020e501], branch [skip 15, color 0x1533a1a08501, color 0x295338020e501, skip
  383, color 0x190e38020e501, color 0x153638020e501], skip 15, branch [color 0x4bc12ab1d3d82, color
  0x4bc02a89d3d82, color 0x4bc12ab1d3d82, skip 383, color 0x53c12ab1d3d82, color 0x4bc12ab1d3802], branch
  [color 0x300e3a1a08501, color 0x280b3a3208501, color 0x200b3a3208501, skip 383, color 0x2d0e38030a501, color
  0x100b3a3208501], branch [skip 383, color 0x51b638050a281, color 0x3e1b553b29404, color 0x4dd23b315a000],
  branch [color 0x52b638050a281, color 0x3acc513c29b04, color 0x32c5513b29c04], branch [skip 383, color
  0x625338020e501, color 0x45c92ac9d3d82], branch [skip 383, color 0x63412ac9d3d82, color 0x3995546429b04],
  skip 383, branch [], branch [], branch [], branch []], branch [branch [skip 15, color 0x4b382312b800, color
  0x9b3823129800, skip 383, skip 383, color 0x1a5638809a501, color 0x54b382312b800], branch [skip 15, color
  0x59338231ab800, color 0x2d1b38028a501, skip 383, color 0x1d0e38029a501, color 0x151b38028a501], branch [skip
  15, skip 15, color 0x59b382312b800, color 0x1cb904c983d82, skip 383, color 0x1a563a018e501, color
  0x12533a018e501], skip 15, skip 15, branch [color 0x5a3382312b800, color 0x51b3a320e501, color
  0x2d1b3a020e501, skip 383, skip 383, color 0xd1b3a020e501], branch [skip 383, skip 383, color
  0x61d33a020e501, color 0x4db203312a000], branch [skip 383, color 0x639b38020e501, color 0x3462d33b01404],
  branch [skip 383, color 0x629b3a020e501, color 0x44b80489d3d82], branch [skip 383, skip 383, color
  0x3c62d46181304], skip 383, skip 383, branch [], branch [], branch []], branch [skip 15, skip 15, branch
  [skip 383, color 0x53833a020d281, color 0x382356380a501, color 0x48123b31da000], branch [skip 383, color
  0x209b9a312b800, color 0x589b9a4933800, color 0x489b9a3934000], branch [skip 383, skip 383, color
  0x3a4e5080b2501, color 0x1a4e3880b2501], branch [skip 383, skip 383, color 0x564b3a020d281, color
  0x1e0b3a020e501], skip 383, skip 383, branch [], branch [], branch [], branch []], branch [skip 15, skip 15,
  skip 15, branch [color 0x58939b33ac200, color 0x22833e028a501, color 0x3adc5160a9b04], branch [skip 383,
  color 0x25338028a501, color 0x1a5338020e501], branch [skip 383, color 0x56033a020d281, color
  0x1e033e028a501], skip 383, branch [], branch [], branch [], branch []], branch [skip 15, skip 15, skip 15,
  skip 15, skip 15, branch [skip 383, color 0x3a1b52020e501, color 0x1a533a020e501], branch [skip 383, color
  0x561b3a020d281, color 0x3e1b52020e501], skip 383, branch [], branch [], branch [], branch []], branch [skip
  15, skip 15, skip 15, skip 15, skip 15, branch [skip 383, skip 383, color 0x1e133a020e501], skip 383, skip
  383, branch [], branch [], branch []], skip 15, skip 15, skip 15, branch [skip 15, skip 15, skip 15, skip 15,
  branch [skip 383, skip 383, color 0x5b43a3492ba00], skip 383, skip 383, branch [], branch [], branch []],
  skip 15, skip 15, skip 15, skip 15, skip 15, branch [skip 383, skip 383, branch [], branch [], skip 15], skip
  383, skip 383, branch [], branch [], branch [], skip 15, skip 15]

private def part42_656_4 (α : Type) (skip color : Nat → α) (branch : List α → α) : α :=
  branch [branch [branch [color 0x18b59a312b800, color 0x40b59a312b800, color 0x20b41a312b800, color
  0xb49a312b800, color 0x28b49a312b800, skip 383, color 0x30bd9a312b800, color 0x9dca43c01304, color
  0x50b49a312b800], branch [color 0x1b3d9a312b800, skip 15, color 0x233c1a312b800, color 0x44982ac9d3d82, color
  0x2b3c9a312b800, skip 383, skip 383, skip 383], branch [skip 15, color 0x1bc9a312b800, color 0x21b49a312b800,
  skip 383, skip 383, skip 399, color 0x51bc9a312b800], branch [skip 15, skip 15, color 0x21b49a312b800, skip
  383, skip 383, skip 383], skip 15, skip 15, branch [skip 15, skip 15, color 0x3a341a312b800, skip 383, skip
  383, skip 383], skip 15, skip 15, skip 15, branch [skip 383, skip 383, skip 15], skip 383, skip 383, skip
  383, skip 15, skip 15], branch [branch [color 0x4a0138028a101, color 0x18c5c3312a000, color 0x20c59b312a000,
  color 0x50b83c4a51d82, color 0x5ad13a020d101, skip 383, color 0x62d13a020d101, color 0x1ad13e050a101, color
  0x48b84c01cbd82], branch [color 0x4d0138020e501, skip 15, color 0x508138030a501, color 0x14382ac9d3d82, color
  0x5b0138020e501, color 0x650138020e501, color 0x21359e1298583, color 0x4c382a81cbd82], branch [skip 15, color
  0x1b5a9c908618b, color 0x4290d13b01c04, skip 383, color 0x420104b90ad88, color 0x39c59a312b800, color
  0x4e384c01cbd82], branch [skip 15, skip 15, color 0x650138028a501, color 0x250138028a501, color
  0x1d0138020e501, color 0x150238020e501], skip 15, skip 15, branch [skip 15, skip 15, color 0x5b94116301c04,
  skip 383, color 0x2b14513901b04, color 0x4a384c01cbd82], skip 15, skip 15, skip 15, branch [skip 383, color
  0x4b383cc9d4582, skip 15], skip 383, branch [], branch [], skip 15, skip 15], branch [branch [color
  0x10b59a33ac000, color 0x58b41a312b800, color 0x21341a342b800, color 0x4ad138050a101, color 0x29349a33ac000,
  skip 383, skip 383, skip 383], branch [color 0x10b59a33ac000, skip 15, color 0x52d938020e501, color
  0x58b49a312b800, color 0x5ad138020dd01, color 0x62d138020dd01, color 0x31d4093b01c04, color 0x4be04c01d3d82],
  branch [skip 15, color 0x48513a020dd01, color 0x21b49a312b800, skip 383, skip 383, skip 383], branch [skip
  15, skip 15, color 0x58929d9298203, skip 383, skip 399, color 0x13d238020dd01], skip 15, skip 15, branch
  [skip 15, skip 15, color 0x63503a020dd01, skip 383, skip 383], skip 15, skip 15, skip 15, branch [skip 383,
  skip 15], skip 383, skip 383, skip 15, skip 15], branch [branch [color 0x418a1b315b800, color
  0x298a1b315b800, color 0x18c9a4933800, color 0x318c9b492a000, skip 383, skip 383, color 0x398a1b315b800,
  color 0x518c9a4933800], branch [color 0x1b8a433159800, color 0x11b41a312b800, color 0x48213e028a101, color
  0x1b949b342a000, skip 383, skip 383, skip 383], branch [color 0x18b5c23129800, color 0xd2039010a501, color
  0x4d293a020d101, color 0x54083c4a51d82, skip 383, skip 383, skip 383], branch [color 0x18cc24931800, color
  0x318cc24929800, color 0x398cc22931800, skip 383, skip 383, skip 383, color 0x498c5a4131800], branch [color
  0x48ae10050a101, color 0x1c349a312b800, color 0x3c349a2933800, skip 383, skip 383, skip 383], branch [color
  0x4d293e050a101, color 0x1341a312b800, color 0x3ab41a4933800, skip 383, skip 383, skip 383], branch [color
  0x4b293a020d101, color 0x2341a4933800, color 0x1a341a312b800, skip 383, skip 383, skip 383], branch [skip
  383, skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip
  383], branch [skip 383, skip 383, skip 383], skip 383, skip 383, skip 383, skip 383, skip 383], branch
  [branch [color 0x190c4a31db800, color 0x298c4a3159800, color 0x18c9a4933800, color 0x1c8d9a312b800, skip 383,
  skip 383, color 0x398c4a3159800, color 0x518c9a4933800], branch [skip 15, color 0x655938028a501, color
  0x318c9a4933800, color 0x255938028a501, skip 383, color 0x18593e028a501, color 0x105bd6028a501], branch [skip
  15, color 0x92a380209501, color 0x58ca1b312b800, color 0x529523a0e501, skip 383, color 0x1d293a020e501, color
  0x152bd2020e501], skip 15, branch [color 0x5b0c1a4933800, color 0x522d9a9498203, color 0x58aa380209501, skip
  383, color 0x60a83a0209501, color 0x22d9a9498203], branch [color 0x5a8c1a315b800, color 0x1bd04c31d3d82,
  color 0x5d293a020e501, skip 383, color 0x65293a020e501, color 0x4bd04c31d3802], branch [color
  0x320c1a4933800, color 0x329523a0e501, color 0x23293a020e501, skip 383, skip 383, color 0xb293a020e501],
  branch [skip 383, skip 383, color 0x358c9a4933800, skip 399], branch [skip 383, color 0x63a938020e501, skip
  399], branch [skip 383, color 0x62293a020e501, skip 399], branch [skip 383, skip 383, color 0x1da93a020e501],
  skip 383, skip 383, branch [], branch [], branch []], branch [branch [skip 15, color 0x11b41a312b800, color
  0x14b238020e501, color 0x1cb59a312b800, skip 383, skip 383, skip 383], branch [skip 15, color
  0x3a402ab1d3d82, color 0x59b49a4933800, color 0x5b402ac9d3d82, skip 383, skip 399, color 0x13b238020e501],
  branch [skip 15, skip 15, color 0x5363a1a08501, color 0x153238020e501, skip 383, skip 383], skip 15, skip 15,
  branch [color 0x59341a312b800, color 0x43c82ab1d3d82, color 0x5d0a38020e501, skip 383, skip 383], branch
  [color 0x5a341a4933800, color 0x100e3a3208501, color 0x200e3a3208501, skip 383, skip 383], branch [skip 383,
  skip 383, skip 383], branch [skip 383, skip 383, skip 383], branch [skip 383, skip 383], branch [skip 383,
  skip 383], skip 383, skip 383, skip 383, skip 383], branch [branch [skip 15, skip 15, color 0x4a5138809a501,
  color 0x1348231ab800, skip 383, skip 383, skip 383], branch [skip 15, skip 15, color 0x59b4823129800, color
  0x1b3c844983d82, skip 383, skip 399, color 0x339844983d82], branch [skip 15, skip 15, color 0x59348231ab800,
  color 0x151e38028a501, skip 383, skip 383], skip 15, skip 15, skip 15, branch [color 0x59b4023129800, color
  0x3239844983d82, color 0x5101bcc9d4582, skip 383, skip 383], branch [skip 383, skip 383, skip 383], branch
  [skip 383, skip 383, skip 383], branch [skip 383, skip 383], branch [skip 383, skip 383], skip 383, skip 383,
  skip 383, skip 383], branch [skip 15, skip 15, skip 15, branch [skip 383, skip 383, skip 383, skip 383],
  branch [skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383], branch [skip 383, skip 383,
  skip 383], skip 383, skip 383, skip 383, skip 383, skip 383], branch [skip 15, skip 15, skip 15, skip 15,
  branch [skip 383, skip 383, skip 399], branch [skip 383, skip 383, skip 399], branch [skip 383, skip 383,
  skip 399], skip 383, skip 383, skip 383, skip 399, branch []], branch [skip 15, skip 15, skip 15, skip 15,
  skip 15, branch [skip 383, skip 383], branch [skip 383, skip 383], skip 383, skip 383, skip 383, skip 383],
  branch [skip 15, skip 15, skip 15, skip 15, skip 15, skip 15, branch [skip 383, skip 383], skip 383, skip
  383, skip 383, skip 383], skip 15, skip 15, skip 15, skip 15, branch [skip 15, skip 15, skip 15, skip 15,
  branch [skip 383, skip 383], skip 383, skip 383, skip 383, skip 383], skip 15, skip 15, skip 15, skip 15,
  skip 15, branch [skip 383, skip 383, skip 383, skip 15], skip 383, skip 383, skip 383, skip 383, skip 15,
  skip 15]

private def part42_656_5 (α : Type) (skip color : Nat → α) (branch : List α → α) : α :=
  branch [branch [branch [color 0x410d9b33aa000, color 0x9b59a312b800, color 0x10d9b33aa000, color
  0x318d9a492b800, skip 383, skip 383, color 0x398d1b312a000, color 0x498d1b312a000], branch [color
  0x1b8dc33129800, color 0x41959a342b800, color 0x48253e028a101, color 0x11b59a312b800, skip 383, skip 383,
  skip 383], branch [color 0x180dc23129800, color 0x40159b33aa000, color 0x4a2d3e050a101, color
  0x38159b33aa000, skip 383, skip 383, skip 383], branch [color 0x18dc33129800, color 0x318dc24929800, color
  0x298dc33129800, skip 383, skip 383, skip 383, color 0x418d433129800], branch [color 0x48ad38050a101, color
  0x14359a312b800, color 0x2c159b33aa000, skip 383, skip 383, skip 383], branch [color 0x49ad3a050c901, color
  0x4359a312b800, color 0x3ab59a4933800, skip 383, skip 383, skip 383], branch [color 0x4b2d3a020c901, color
  0x4159b33aa000, color 0x32459a492b800, skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383,
  skip 383], branch [skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383], branch [skip 383,
  skip 383, skip 383], skip 383, skip 383, skip 383, skip 383, skip 383], branch [branch [color
  0x410d9b33aa000, color 0x418d9a312b800, color 0x18d9b312a000, color 0x318d9a492b800, skip 383, skip 383,
  color 0x398d1b312a000, color 0x498d1b312a000], branch [skip 15, color 0x182d3a020cd01, color 0x318d9dc92a000,
  color 0x41d2238a9404, skip 383, color 0x359d213881c04, color 0x102d3a020cd01], branch [skip 15, color
  0x82d3a020cd01, color 0x300d9a492b800, color 0x461d233b01404, skip 383, color 0x415a9420d990d, color
  0x161b243c01304], skip 15, branch [color 0x232c9994e0583, color 0x429d223b01404, color 0x58ad38020cd01, skip
  383, color 0x60ad38020cd01, color 0x4dd3cc81d1582], branch [color 0x328d9a4933800, color 0x18513cc9e5582,
  color 0x59ad3a020cd01, skip 383, color 0x61ad3a020cd01, color 0x2983dab091b8a], branch [color
  0x352cba020e501, color 0x18d2b0acb2605, color 0x3183aa8091b8a, skip 383, skip 383, color 0xb2d3a020cd01],
  branch [skip 383, skip 383, color 0x358d1b312a000, skip 399], branch [skip 383, color 0x63ad38020cd01, skip
  399], branch [skip 383, color 0x3c1b223c01304, skip 399], branch [skip 383, skip 383, color 0x541b21b8a4911],
  skip 383, skip 383, branch [], branch [], branch []], branch [branch [skip 15, color 0x41b59a312b800, color
  0x10353a020cd01, color 0x11b59a312b800, skip 383, skip 383, skip 383], branch [skip 15, color
  0x50949e1298203, color 0x1343aac9d1582, color 0x39d323ca9404, skip 383, skip 399, color 0x13b538020cd01],
  branch [skip 15, skip 15, color 0x303d9a492c000, color 0x10353a020cd01, skip 383, skip 383], skip 15, skip
  15, branch [color 0x10452ac9e1582, color 0x404baac9d1582, color 0x598d38020cd01, skip 383, skip 383], branch
  [color 0x30cba1a08501, color 0x130d38020cd01, color 0x35949e1298203, skip 383, skip 383], branch [skip 383,
  skip 383, skip 383], branch [skip 383, skip 383, skip 383], branch [skip 383, skip 383], branch [skip 383,
  skip 383], skip 383, skip 383, skip 383, skip 383], branch [branch [skip 15, skip 15, color 0x14a53880ca501,
  color 0x1b59a312b800, skip 383, skip 383, skip 383], branch [skip 15, skip 15, color 0x3245b498aa605, color
  0x4495336381404, skip 383, skip 399, color 0x13a53e048a501], branch [skip 15, skip 15, color 0x1824bc828a501,
  color 0x10253e028a501, skip 383, skip 383], skip 15, skip 15, skip 15, branch [color 0x1b4d3a020cd01, color
  0x13253e048a501, color 0x52193ccb51d82, skip 383, skip 383], branch [skip 383, skip 383, skip 383], branch
  [skip 383, skip 383, skip 383], branch [skip 383, skip 383], branch [skip 383, skip 383], skip 383, skip 383,
  skip 383, skip 383], branch [skip 15, skip 15, skip 15, branch [skip 383, skip 383, skip 383, skip 383],
  branch [skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383], branch [skip 383, skip 383,
  skip 383], skip 383, skip 383, skip 383, skip 383, skip 383], branch [skip 15, skip 15, skip 15, skip 15,
  branch [skip 383, skip 383, skip 399], branch [skip 383, skip 383, skip 399], branch [skip 383, skip 383,
  skip 399], skip 383, skip 383, skip 383, skip 399, branch []], branch [skip 15, skip 15, skip 15, skip 15,
  skip 15, branch [skip 383, skip 383], branch [skip 383, skip 383], skip 383, skip 383, skip 383, skip 383],
  branch [skip 15, skip 15, skip 15, skip 15, skip 15, skip 15, branch [skip 383, skip 383], skip 383, skip
  383, skip 383, skip 383], skip 15, skip 15, skip 15, skip 15, branch [skip 15, skip 15, skip 15, skip 15,
  branch [skip 383, skip 383], skip 383, skip 383, skip 383, skip 383], skip 15, skip 15, skip 15, skip 15,
  skip 15, branch [skip 383, skip 383, skip 383, skip 15], skip 383, skip 383, skip 383, skip 383, skip 15,
  skip 15]

private def part42_656_6 (α : Type) (skip color : Nat → α) (branch : List α → α) : α :=
  branch [branch [branch [color 0x3b109c4bb2000, color 0x42b8d23b29404, color 0x20d2b8020d101, skip 383, skip
  383, skip 383, color 0x4310c449b2000], branch [color 0x934449b2000, color 0x3c189a0934000, color
  0x21d2ba020d101, skip 383, skip 383, skip 383, color 0x40d3444932000], branch [color 0x290c331da000, color
  0x3a989b315a000, color 0x23b0ccb1d3d82, skip 383, skip 383, skip 383, color 0x42d0c3315a000], branch [skip
  383, skip 383, skip 383, color 0x4850c43932000], branch [skip 383, skip 383, skip 383, color
  0x48d1c43931800], branch [skip 383, skip 383, skip 383, color 0x4b50c4395a000], branch [skip 383, skip 383,
  skip 383, color 0x4b50bb192a000], skip 383, skip 383, skip 383, skip 383, branch [], branch []], branch
  [branch [color 0x9b94449b2000, color 0x15c0c24933800, color 0x35b8c3192a000, skip 383, skip 383, skip 383,
  color 0x4590c449b2000], branch [color 0x49823a828a101, color 0x3c191a0bb4000, color 0x32b94349da000, skip
  383, skip 383, skip 383], branch [color 0x4d023e028a101, color 0x391c1b312a000, color 0x32c1424993800, skip
  383, skip 383, skip 383], branch [skip 383, skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip
  383], branch [skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383], skip 383, skip 383, skip
  383, skip 383, skip 383], branch [branch [color 0x1b8c44931800, color 0x31b8c24959800, color 0x31b8c34929800,
  skip 383, skip 383, skip 383, color 0x4db89c4132000], branch [color 0x4882b8020d101, color 0x133c1a4934000,
  color 0x1c391b342a000, skip 383, skip 383, skip 383], branch [color 0x4a9a3e050a101, color 0x43b1a4934000,
  color 0x1c3b1a312c000, skip 383, skip 383, skip 383], branch [color 0x4e52ba020e101, color 0x13c1b312a000,
  color 0x32bc1a495c000, skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383, skip 383], branch
  [skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383],
  skip 383, skip 383, skip 383, skip 383, skip 383], branch [branch [color 0x3580c44932000, color
  0x3980c24931800, color 0x3580c3192a000, skip 383, skip 383, skip 383, color 0x4580c44932000], branch [color
  0x4882ba020d101, color 0x3b01c24931800, color 0x2082ba1208501, skip 383, skip 383, skip 383], branch [color
  0x4d22be050a101, color 0x390344312a000, color 0x3a841b315a000, skip 383, skip 383, skip 383], branch [skip
  383, skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip
  383], branch [skip 383, skip 383, skip 383], skip 383, skip 383, skip 383, skip 383, skip 383], branch
  [branch [color 0x5894331aa000, color 0x3d89c33129800, color 0x5212ba020d101, skip 383, skip 383, skip 383,
  color 0x458b44312a000], branch [color 0x4892b8020d101, color 0x28d238010a501, color 0xd2ba1208501, skip 383,
  skip 383, skip 383], branch [color 0x4992ba020d101, color 0x1d256390a501, color 0x29d23e010a501, skip 383,
  skip 383, skip 383], branch [skip 383, skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383],
  branch [skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383], skip 383, skip 383, skip 383,
  skip 383, skip 383], branch [branch [skip 383, skip 383, skip 383, skip 383], branch [skip 383, skip 383,
  skip 383, skip 383], branch [skip 383, skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383,
  skip 383], branch [skip 383, skip 383, skip 383, skip 383], skip 383, skip 383, skip 383, skip 383, skip 383,
  branch []], branch [branch [skip 383, skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383],
  branch [skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383], branch [skip 383, skip 383,
  skip 383], skip 383, skip 383, skip 383, skip 383, skip 383], branch [branch [skip 383, skip 383, skip 383,
  skip 383], branch [skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383], branch [skip 383,
  skip 383, skip 383], branch [skip 383, skip 383, skip 383], skip 383, skip 383, skip 383, skip 383, skip
  383], branch [branch [skip 383, skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383], branch
  [skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383],
  skip 383, skip 383, skip 383, skip 383, skip 383], branch [branch [skip 383, skip 383, skip 383, skip 383],
  branch [skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383], branch [skip 383, skip 383,
  skip 383], branch [skip 383, skip 383, skip 383], skip 383, skip 383, skip 383, skip 383, skip 383], branch
  [skip 383, skip 383, skip 383, skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383, skip 383,
  skip 383], branch [skip 383, skip 383, skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383,
  skip 383, skip 383], branch [skip 383, skip 383, skip 383, skip 383, skip 383], branch [skip 383, skip 383,
  skip 383, skip 383, skip 383], skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383]

private def tree42_656 (α : Type) (skip color : Nat → α) (branch : List α → α) : α :=
  branch [(part42_656_0 α skip color branch), (part42_656_1 α skip color branch), (part42_656_2 α skip color
  branch), (part42_656_3 α skip color branch), (part42_656_4 α skip color branch), branch [branch [branch
  [color 0xac9b498b2605, color 0x9939b33aa000, color 0x54ab38020e501, skip 383, skip 383, color
  0x4d2bb8020e501, color 0x14ab38020e501], branch [color 0x2818a13b01c04, color 0x438b1a312c000, color
  0xdc9b498b1605, color 0x51ab3a020e501, skip 383, skip 383, color 0x4d2bba020e501, color 0x152b3a020e501],
  branch [color 0x2c18a13b01c04, color 0x4618a13b01c04, color 0x84b1a312b800, skip 383, skip 383, color
  0xb1da43c01304, color 0x49d3cc80d3d82], branch [color 0x2d18a13b01c04, color 0x4298a13b01c04, color
  0xab3a1208501, skip 383, skip 383, color 0x60abba1208501, color 0x4dd3cc81d3d82], branch [color
  0x1acb308d5a605, color 0xc4b1a312b800, color 0x62c8b498b2605, skip 383, skip 383, color 0x61abba020e501,
  color 0x4e39cc81d3d82], branch [color 0x52b3a320e501, color 0xc4b9b312a000, color 0x4118a23b01404, skip 383,
  skip 383, skip 383, color 0xd2b3a020e501], branch [skip 383, skip 383, color 0x63ab38020e501, skip 399],
  branch [skip 383, skip 383, color 0x30cb9b312a000, skip 399], branch [skip 383, skip 383, color
  0x652b3a020e501, skip 399], branch [skip 383, skip 383, skip 383, color 0x4a8bbb312a000], skip 383, skip 383,
  skip 383, branch [], branch [], branch []], branch [branch [color 0x1bc0d13b01c04, color 0x9939b33aa000,
  color 0x4398d23b01404, skip 383, skip 383, skip 399, color 0x13d338020e501], branch [skip 15, color
  0x2c339a315b800, color 0x105338020e501, color 0x4048d13b01c04, skip 383, skip 383, skip 383], branch [skip
  15, color 0x10533a020e501, color 0x38131a33ac000, skip 383, skip 383, skip 383], skip 15, branch [color
  0x9c5d13b01c04, color 0x4841aa89d3d82, color 0x34c1aab9d4d82, skip 383, skip 383, skip 383], branch [color
  0x100b3a3208501, color 0x280b3a3208501, color 0x500b3a3208501, skip 383, skip 383, skip 383], branch [skip
  383, skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip
  383], branch [skip 383, skip 383, skip 383], skip 383, skip 383, skip 383, skip 383, skip 383], branch
  [branch [skip 15, color 0x4390d33b01404, color 0x9db1a312b800, skip 383, skip 383, skip 399, color
  0x154b3a020d381], branch [skip 15, color 0x14a338028a501, color 0x39db1a312c000, skip 383, skip 383, skip
  383], branch [skip 15, skip 15, color 0x11a33c848a501, color 0x3db1a312c000, skip 383, skip 383, skip 383],
  skip 15, skip 15, branch [color 0x15233c848a501, color 0x5233bb48a501, color 0x3a5b1a312c000, skip 383, skip
  383, skip 383], branch [skip 383, skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383],
  branch [skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383], skip 383, skip 383, skip 383,
  skip 383, skip 383], branch [skip 15, skip 15, branch [skip 383, skip 383, skip 383, skip 399], branch [skip
  383, skip 383, skip 383, skip 399], branch [skip 383, skip 383, skip 383, skip 399], branch [skip 383, skip
  383, skip 383, skip 399], skip 383, skip 383, skip 383, skip 383, skip 399, branch []], branch [skip 15, skip
  15, skip 15, branch [skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383], branch [skip 383,
  skip 383, skip 383], skip 383, skip 383, skip 383, skip 383, skip 383], branch [skip 15, skip 15, skip 15,
  skip 15, skip 15, branch [skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383], skip 383,
  skip 383, skip 383, skip 383, skip 383], branch [skip 15, skip 15, skip 15, skip 15, skip 15, branch [skip
  383, skip 383, skip 383], skip 383, skip 383, skip 383, skip 383, skip 383], skip 15, skip 15, skip 15,
  branch [skip 15, skip 15, skip 15, skip 15, branch [skip 383, skip 383, skip 383], skip 383, skip 383, skip
  383, skip 383, skip 383], skip 15, skip 15, skip 15, skip 15, skip 15, branch [skip 383, skip 383, skip 383,
  skip 383, skip 15], skip 383, skip 383, skip 383, skip 383, skip 383, skip 15, skip 15], branch [branch
  [branch [color 0xb944331aa000, color 0x2ca038028a101, color 0x54a038028a101, skip 383, skip 383, color
  0x390c4331aa000, color 0x14a038028a501], branch [color 0x1b8c43312a000, color 0xbb41c312a000, color
  0x548bbcca51d82, color 0x4009523b01404, skip 383, skip 383, color 0x398c43312a000, color 0x4d8bcc81d3d82],
  branch [color 0x82d3a020d101, color 0x51c3bcc8d1d82, color 0x50c3cc89d3d82, skip 383, skip 383, color
  0x380c43312a000, color 0x498bcc8253d82], branch [color 0x9b444312a000, color 0x130c44492a000, color
  0x3b0c442932000, skip 383, skip 383, color 0x50a838020d101, color 0x530c44492a000], branch [color
  0xb444312a000, color 0xab41a315b800, color 0x3a8c43315a000, skip 383, skip 383, color 0x328c43315a000, color
  0x48b444312a000], branch [color 0x32d523a06101, color 0x398c433129800, color 0x320c44492a000, skip 383, skip
  383, skip 383, color 0xb2d3a020d101], branch [skip 383, skip 383, color 0x602d523a06101, color
  0x480c3b312a000], branch [skip 383, skip 383, color 0x62a53e050a101, color 0x489c3b3129800], branch [skip
  383, skip 383, color 0x3c01523c01304, color 0x4d0c3b312a000], branch [skip 383, skip 383, skip 383, color
  0x4a8c3b312a000], skip 383, skip 383, skip 383, branch [], branch [], branch []], branch [branch [color
  0x1c8838020e501, color 0x2cb038020e501, color 0x54b038020e501, skip 383, skip 383, color 0x48d038020e501,
  color 0x14b038020e501], branch [skip 15, color 0x298838020e501, color 0x14c3aac9d3d82, color 0x51b038020e501,
  skip 383, color 0x60931e1298203, color 0x153038020e501], branch [skip 15, color 0x11c3aac8d3d82, color
  0x54c3aa89d3c82, skip 383, color 0x60131e1298203, color 0x49c3aa80cbd82], skip 15, branch [color
  0x1c131e1298203, color 0x4843aa89d3c82, color 0x34c3aab9e5482, skip 383, color 0x618838020e501, color
  0x4e43aa81cbd82], branch [color 0x35083a1a08501, color 0x2d083a3208501, color 0x530838020e501, skip 383, skip
  383, color 0x15083a3208501], branch [skip 383, skip 383, color 0x63503a1a08501, color 0x4dd43b312a000],
  branch [skip 383, color 0x62b038020e501, color 0x454baa89d3c82], branch [skip 383, color 0x653038020e501,
  color 0x4d43aaa1cbd82], branch [skip 383, skip 383, color 0x4b43aab9cd582], skip 383, skip 383, branch [],
  branch [], branch []], branch [branch [skip 15, color 0x42b9533b01404, color 0x42b9513b01c04, skip 383, skip
  383, color 0xab1543c01304, color 0x4e33cc81d3d82], branch [skip 15, color 0x1ca038028a501, color
  0x2d2038028a501, skip 383, color 0x1d2038028a501, color 0x152038028a501], branch [skip 15, skip 15, color
  0x6039513b01c04, color 0x549bbccb51d82, skip 383, color 0x20ce1a1298583, color 0x4db3cc81d3d82], skip 15,
  skip 15, branch [color 0x1dce1a1298583, color 0x511bbccb51d82, color 0x5233cc89d3d82, skip 383, skip 383,
  color 0x4a33cc81d3d82], branch [skip 383, skip 383, color 0x233d549c82601, color 0x4db43a312c000], branch
  [skip 383, color 0x63a038048a501, color 0x3412d33b01404], branch [skip 383, color 0x4d33cc89d3d82, color
  0x455bcc89d3d82], branch [skip 383, skip 383, color 0x39b1516381b04], skip 383, skip 383, branch [], branch
  [], branch []], branch [skip 15, skip 15, branch [skip 383, skip 383, color 0x384d023a0d001, color
  0x48143b31aa000], branch [skip 383, skip 383, color 0x4d638cc9d3d82, color 0x389c1b312a000], branch [skip
  383, skip 383, color 0x18d154b8d9a0e, color 0x13a88d483909], branch [skip 383, skip 383, skip 383, color
  0xda9513c01b04], skip 383, skip 383, skip 383, branch [], branch [], branch []], branch [skip 15, skip 15,
  skip 15, branch [skip 383, color 0x22d038028a501, color 0x454bc809d3c82], branch [skip 383, color
  0x382d02520e001, color 0x454bc821cbd82], branch [skip 383, skip 383, color 0x3e5050028a501], skip 383, skip
  383, branch [], branch [], branch []], branch [skip 15, skip 15, skip 15, skip 15, skip 15, branch [skip 383,
  color 0x2c01523c01304, color 0x3c02d26401304], branch [skip 383, skip 383, color 0x3d81516401b04], skip 383,
  skip 383, branch [], branch [], branch []], branch [skip 15, skip 15, skip 15, skip 15, skip 15, branch [skip
  383, skip 383, color 0x3db1546401304], skip 383, skip 383, branch [], branch [], branch []], skip 15, skip
  15, skip 15, branch [skip 15, skip 15, skip 15, skip 15, branch [skip 383, skip 383, skip 383], skip 383,
  skip 383, skip 383, branch [], branch []], skip 15, skip 15, skip 15, skip 15, skip 15, branch [skip 383,
  skip 383, skip 383, branch [], skip 15], skip 383, skip 383, skip 383, branch [], branch [], skip 15, skip
  15], branch [branch [branch [color 0x290b4431da000, color 0x390c9b33aa000, color 0x530bbcc9a5582, skip 383,
  skip 383, color 0x390b4431aa000, color 0x13ad38020e501], branch [color 0x1b8b443129800, color
  0x2bc31a315c000, color 0x482d38020d901, color 0x13b49c312a000, skip 383, skip 383, skip 383], branch [color
  0x580b44312a000, color 0x4a2d38050a101, color 0x38149b33aa000, skip 383, skip 383, skip 383], branch [color
  0x994c331aa000, color 0x158cc3312a000, color 0x2d8cc3312a000, skip 383, skip 383, skip 383, color
  0x458cc3312a000], branch [color 0x49ad38050a101, color 0x500a4c89d3d82, color 0x3a94c331da000, skip 383, skip
  383, skip 383], branch [color 0x482d3a3208101, color 0x3c149b33aa000, color 0x1234c4312a000, skip 383, skip
  383, skip 383], branch [skip 383, skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383],
  branch [skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383], skip 383, skip 383, skip 383,
  skip 383, skip 383], branch [branch [color 0x18ad38020e501, color 0x390c9b33aa000, color 0x35291d9498203,
  skip 383, skip 383, color 0x48ad38020e501, color 0x14ad38020e501], branch [skip 15, color 0x182d38020dd01,
  color 0x5b8c9b312a000, color 0x502db8020e501, skip 383, color 0x382d50020dd01, color 0x102d38020dd01], branch
  [skip 15, color 0x302d3a1a08501, color 0x285d3a020dd01, skip 383, color 0x182d3a020e501, color
  0x102d3a020e501], skip 15, branch [color 0x1c291d9498203, color 0x503a4c89d3d82, color 0x4102dcc93c587, skip
  383, color 0x61ad38020e501, color 0x4e3a4c81d3d82], branch [color 0x302d3a1a08501, color 0x2b5d38020dd01,
  color 0x35a91d9498203, skip 383, skip 383, color 0x82d3a3208501], branch [skip 383, skip 383, color
  0x602d3a1a08501, skip 399], branch [skip 383, color 0x62dd38020dd01, skip 399], branch [skip 383, color
  0x13299d94e0203, skip 399], branch [skip 383, skip 383, color 0x339d216301c04], skip 383, skip 383, branch
  [], branch [], branch []], branch [branch [skip 15, color 0x10253c848a501, color 0x39dc9b312a000, skip 383,
  skip 383, skip 383], branch [skip 15, color 0x63c5513b01c04, color 0x60a11d9298203, skip 383, skip 399, color
  0x13a538048a501], branch [skip 15, skip 15, color 0x5bb49a312c000, color 0x102538048a501, skip 383, skip
  383], skip 15, skip 15, branch [color 0x304d3a1a08501, color 0x132538048a501, color 0x2b2538048a501, skip
  383, skip 383], branch [skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383], branch [skip
  383, skip 383], branch [skip 383, skip 383], skip 383, skip 383, skip 383, skip 383], branch [skip 15, skip
  15, branch [skip 383, skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383], branch [skip 383,
  skip 383, skip 383], branch [skip 383, skip 383, skip 383], skip 383, skip 383, skip 383, skip 383, skip
  383], branch [skip 15, skip 15, skip 15, branch [skip 383, skip 383, skip 399], branch [skip 383, skip 383,
  skip 399], branch [skip 383, skip 383, skip 399], skip 383, skip 383, skip 383, skip 399, branch []], branch
  [skip 15, skip 15, skip 15, skip 15, skip 15, branch [skip 383, skip 383], branch [skip 383, skip 383], skip
  383, skip 383, skip 383, skip 383], branch [skip 15, skip 15, skip 15, skip 15, skip 15, branch [skip 383,
  skip 383], skip 383, skip 383, skip 383, skip 383], skip 15, skip 15, skip 15, branch [skip 15, skip 15, skip
  15, skip 15, branch [skip 383, skip 383], skip 383, skip 383, skip 383, skip 383], skip 15, skip 15, skip 15,
  skip 15, skip 15, branch [skip 383, skip 383, skip 383, skip 15], skip 383, skip 383, skip 383, skip 383,
  skip 15, skip 15], (part42_656_5 α skip color branch), (part42_656_6 α skip color branch), branch [branch
  [branch [color 0xc191b33da000, color 0xcaba1208501, color 0x2082ba1208501, skip 383, skip 383, skip 383,
  color 0x10cab8020e501], branch [color 0x18ad23a0e501, color 0x3c189a0934000, color 0x218aba020e501, skip 383,
  skip 383, skip 383, color 0x118aba020e501], branch [color 0xa2d0b8e2501, color 0x3b189b492a000, color
  0x50a2b880e2501, skip 383, skip 383, skip 383, color 0x10a2b880e2501], branch [skip 383, skip 383, skip 383,
  color 0x4810bb31da000], branch [skip 383, skip 383, skip 383, color 0x4b989b315a000], branch [skip 383, skip
  383, skip 383, color 0xc29a23c29304], branch [skip 383, skip 383, skip 383, color 0x4a0aba020e501], skip 383,
  skip 383, skip 383, skip 383, branch [], branch []], branch [skip 15, branch [color 0x304aba1a08501, color
  0x2985ba020e501, color 0x2182ba020e501, skip 383, skip 383, color 0x982ba020e501], branch [color
  0x54aba1a08501, color 0x2e55b8028a501, color 0x5602ba020e501, skip 383, skip 383, color 0xe52b8020e501],
  branch [skip 383, skip 383, skip 383, skip 399], branch [skip 383, skip 383, color 0x3a85d6028a501], branch
  [skip 383, skip 383, color 0x3c59a160a9b04], branch [skip 383, skip 383, color 0x3a52d0020e501], skip 383,
  skip 383, skip 383, branch [], branch []], branch [skip 15, branch [color 0x5c389b315a000, color
  0x9aba1208501, color 0x20d2ba1208501, skip 383, skip 383, color 0x1082b8020e501], branch [color
  0x30c49a4933800, color 0x29dd23a0e501, color 0x21d2ba020e501, skip 383, skip 383, color 0xa9dba020e501],
  branch [color 0x5b389b492a000, color 0x28d9b098b1605, color 0x561aba020e501, skip 383, skip 383, color
  0xe52ba020e501], branch [skip 383, skip 383, skip 383, skip 399], branch [skip 383, skip 383, skip 399],
  branch [skip 383, skip 383, color 0x23da060daa06], branch [skip 383, skip 383, color 0x3c81a16401b04], skip
  383, skip 383, skip 383, branch [], branch []], branch [skip 15, branch [color 0x1882ba1208501, color
  0x2885ba1208501, color 0x2082ba1208501, skip 383, skip 383, color 0x1082ba020e501], branch [color
  0x30acb498b2605, color 0x4561a13b01c04, color 0x4b9d0cb4d3d82, skip 383, skip 383, color 0x4b9d4cb0d3802],
  branch [skip 383, skip 383, skip 383, skip 399], branch [skip 383, skip 383, skip 399], branch [skip 383,
  skip 383, skip 399], branch [skip 383, skip 383, color 0x3831a46429304], skip 383, skip 383, skip 383, branch
  [], branch []], branch [skip 15, branch [color 0x92ba1208501, color 0x2895ba1208501, color 0x92ba1208501,
  skip 383, skip 383, color 0xd12ba1208501], branch [color 0x3192ba020e501, color 0x192d23a0e501, color
  0x2995ba020e501, skip 383, skip 383, color 0x992ba020e501], branch [skip 383, skip 383, skip 383, skip 399],
  branch [skip 383, skip 383, skip 399], branch [skip 383, skip 383, skip 399], branch [skip 383, skip 383,
  skip 399], skip 383, skip 383, skip 383, branch [], branch []], skip 15, branch [branch [skip 383, skip 383,
  skip 383, color 0x600aba1208501], branch [skip 383, skip 383, color 0x628dba1208501], branch [skip 383, skip
  383, color 0x600aba1208501], branch [skip 383, skip 383, color 0x620aba1208501], branch [skip 383, skip 383,
  skip 383], skip 383, skip 383, skip 383, branch [], branch []], branch [branch [skip 383, skip 383, skip 383,
  color 0x631aba020e501], branch [skip 383, skip 383, color 0x639ab8020e501], branch [skip 383, skip 383, color
  0x629dba020e501], branch [skip 383, skip 383, color 0x621aba020e501], branch [skip 383, skip 383, skip 383],
  skip 383, skip 383, skip 383, branch [], branch []], branch [branch [skip 383, skip 383, skip 383, color
  0x6352ba020e501], branch [skip 383, skip 383, color 0x63d2b8020e501], branch [skip 383, skip 383, color
  0x62d5ba020e501], branch [skip 383, skip 383, color 0x4a3d4cb1d3d82], branch [skip 383, skip 383, skip 383],
  skip 383, skip 383, skip 383, branch [], branch []], branch [branch [skip 383, skip 383, skip 383, skip 383],
  branch [skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383], branch [skip 383, skip 383,
  skip 383], branch [skip 383, skip 383, skip 383], skip 383, skip 383, skip 383, skip 383, branch []], branch
  [skip 383, skip 383, skip 383, skip 383, branch [], skip 399], branch [skip 383, skip 383, skip 383, branch
  [], skip 399], branch [skip 383, skip 383, skip 383, branch [], skip 399], branch [skip 383, skip 383, skip
  383, branch [], skip 399], branch [skip 383, skip 383, skip 383, branch [], skip 399], branch [skip 383, skip
  383, skip 383, skip 383, branch []], skip 383, skip 383, skip 383, skip 383, branch [], branch [], branch
  []], branch [branch [skip 15, branch [color 0x11c8b8020e501, color 0x3c1b0a4931800, color 0x218b38020e501,
  skip 383, skip 383, skip 383], branch [color 0x10a33800e2501, color 0x3b191b4baa000, color 0x50a33800e2501,
  skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383, skip 383], branch [skip 383, skip 383,
  skip 383], branch [skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383], skip 383, skip 383,
  skip 383, skip 383, skip 383], branch [skip 15, branch [color 0x2c09d61298203, color 0x48242a89e3d82, color
  0x54891e1298203, skip 383, skip 383, color 0x11b8b8020e501], branch [color 0x13a42ab1d3d82, color
  0x4b242a89d3d82, color 0x4b242aa1d3d82, skip 383, skip 383, color 0x1538ba0a60501], branch [skip 383, skip
  383, skip 383, skip 399], branch [skip 383, skip 383, skip 399], branch [skip 383, skip 383, skip 399],
  branch [skip 383, skip 383, skip 399], skip 383, skip 383, skip 383, skip 399, branch []], branch [skip 15,
  skip 15, branch [color 0x5c3b1a4934000, color 0x1180b8020e501, color 0x2180b8020e501, skip 383, skip 383],
  branch [color 0x59439b312a000, color 0x1500b8020e501, color 0x5600b8020e501, skip 383, skip 383], branch
  [skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383], branch [skip 383, skip 383], branch
  [skip 383, skip 383], skip 383, skip 383, skip 383, skip 383], branch [skip 15, skip 15, branch [color
  0x3500ba1a08501, color 0x1500ba020e501, color 0x2d00ba020e501, skip 383, skip 383], branch [skip 383, skip
  383, skip 383], branch [skip 383, skip 383, skip 383], branch [skip 383, skip 383], branch [skip 383, skip
  383], skip 383, skip 383, skip 383, skip 383], branch [skip 15, skip 15, branch [color 0x3050ba1a08501, color
  0x11d0b8020e501, color 0x29d0b8020e501, skip 383, skip 383], branch [skip 383, skip 383, skip 383], branch
  [skip 383, skip 383, skip 383], branch [skip 383, skip 383], branch [skip 383, skip 383], skip 383, skip 383,
  skip 383, skip 383], skip 15, skip 15, branch [branch [skip 383, skip 383, skip 383], branch [skip 383, skip
  383, skip 383], branch [skip 383, skip 383], branch [skip 383, skip 383], branch [skip 383, skip 383], skip
  383, skip 383, skip 383, skip 383], branch [branch [skip 383, skip 383, skip 383], branch [skip 383, skip
  383, skip 383], branch [skip 383, skip 383], branch [skip 383, skip 383], branch [skip 383, skip 383], skip
  383, skip 383, skip 383, skip 383], branch [branch [skip 383, skip 383, skip 383], branch [skip 383, skip
  383, skip 383], branch [skip 383, skip 383], branch [skip 383, skip 383], branch [skip 383, skip 383], skip
  383, skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383, skip 383, skip 383], branch [skip
  383, skip 383, skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383, skip 383], branch [skip
  383, skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383, skip 383], branch [skip 383, skip
  383, skip 383, skip 383], skip 383, skip 383, skip 383, skip 383, skip 383, skip 383], branch [branch [skip
  15, skip 15, branch [color 0x150a3c848a501, color 0x60a54bc8a501, color 0x3b1d9b492a000, skip 383, skip 383,
  skip 383], branch [skip 383, skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383], branch
  [skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383], skip 383, skip 383, skip 383, skip
  383, skip 383], branch [skip 15, skip 15, branch [color 0x289c9a1298583, color 0x5321bccb51d82, color
  0x53a5cc89b3d82, skip 383, skip 383, color 0xd3a3e048a501], branch [skip 383, skip 383, skip 383, skip 399],
  branch [skip 383, skip 383, skip 399], branch [skip 383, skip 383, skip 399], branch [skip 383, skip 383,
  skip 399], skip 383, skip 383, skip 383, skip 399, branch []], branch [skip 15, skip 15, branch [color
  0x1d023c828a501, color 0x165238028a501, color 0x2e5238028a501, skip 383, skip 383], branch [skip 383, skip
  383, skip 383], branch [skip 383, skip 383, skip 383], branch [skip 383, skip 383], branch [skip 383, skip
  383], skip 383, skip 383, skip 383, skip 383], branch [skip 15, skip 15, skip 15, branch [color
  0x5ac31a315b800, color 0x151a3e048a501, color 0x61a563c8a501, skip 383, skip 383], branch [skip 383, skip
  383, skip 383], branch [skip 383, skip 383, skip 383], branch [skip 383, skip 383], branch [skip 383, skip
  383], skip 383, skip 383, skip 383, skip 383], branch [skip 15, skip 15, skip 15, branch [skip 383, skip 383,
  skip 383], branch [skip 383, skip 383, skip 383], branch [skip 383, skip 383], branch [skip 383, skip 383],
  skip 383, skip 383, skip 383, skip 383], skip 15, skip 15, skip 15, branch [branch [skip 383, skip 383, skip
  383], branch [skip 383, skip 383, skip 383], branch [skip 383, skip 383], branch [skip 383, skip 383], branch
  [skip 383, skip 383], skip 383, skip 383, skip 383, skip 383], branch [branch [skip 383, skip 383, skip 383],
  branch [skip 383, skip 383, skip 383], branch [skip 383, skip 383], branch [skip 383, skip 383], branch [skip
  383, skip 383], skip 383, skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383, skip 383, skip
  383], branch [skip 383, skip 383, skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383, skip
  383], branch [skip 383, skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383, skip 383],
  branch [skip 383, skip 383, skip 383, skip 383], skip 383, skip 383, skip 383, skip 383, skip 383, skip 383],
  branch [branch [skip 15, skip 15, skip 15, branch [skip 383, skip 383, skip 383, skip 383], branch [skip 383,
  skip 383, skip 383], branch [skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383], skip 383,
  skip 383, skip 383, skip 383, skip 383], branch [skip 15, skip 15, skip 15, branch [skip 383, skip 383, skip
  383, skip 399], branch [skip 383, skip 383, skip 399], branch [skip 383, skip 383, skip 399], branch [skip
  383, skip 383, skip 399], skip 383, skip 383, skip 383, skip 399, branch []], branch [skip 15, skip 15, skip
  15, branch [skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383], branch [skip 383, skip
  383], branch [skip 383, skip 383], skip 383, skip 383, skip 383, skip 383], branch [skip 15, skip 15, skip
  15, skip 15, branch [skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383], branch [skip 383,
  skip 383], branch [skip 383, skip 383], skip 383, skip 383, skip 383, skip 383], branch [skip 15, skip 15,
  skip 15, branch [skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383], branch [skip 383, skip
  383], branch [skip 383, skip 383], skip 383, skip 383, skip 383, skip 383], skip 15, skip 15, skip 15, skip
  15, branch [branch [skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383], branch [skip 383,
  skip 383], branch [skip 383, skip 383], branch [skip 383, skip 383], skip 383, skip 383, skip 383, skip 383],
  branch [skip 383, skip 383, skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383, skip 383,
  skip 383], branch [skip 383, skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383, skip 383],
  branch [skip 383, skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383, skip 383], skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383], branch [skip 15, skip 15, skip 15, skip 15, branch [skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383, skip 383, skip
  383], branch [skip 383, skip 383, skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383, skip
  383, skip 383], branch [skip 383, skip 383, skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip
  383, skip 383, skip 383], skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383], branch [skip
  15, skip 15, skip 15, skip 15, skip 15, branch [skip 383, skip 383, skip 383, skip 383, skip 399], branch
  [skip 383, skip 383, skip 383, skip 383, skip 399], branch [skip 383, skip 383, skip 383, skip 383, skip
  399], branch [skip 383, skip 383, skip 383, skip 383, skip 399], branch [skip 383, skip 383, skip 383, skip
  383, skip 399], skip 383, skip 383, skip 383, skip 383, skip 383, skip 399, branch []], branch [skip 15, skip
  15, skip 15, skip 15, skip 15, skip 15, branch [skip 383, skip 383, skip 383, skip 383], branch [skip 383,
  skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383, skip 383], branch [skip 383, skip 383,
  skip 383, skip 383], skip 383, skip 383, skip 383, skip 383, skip 383, skip 383], branch [skip 15, skip 15,
  skip 15, skip 15, skip 15, skip 15, skip 15, skip 15, branch [skip 383, skip 383, skip 383, skip 383], branch
  [skip 383, skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383, skip 383], skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383], branch [skip 15, skip 15, skip 15, skip 15, skip 15, skip 15,
  skip 15, skip 15, branch [skip 383, skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383, skip
  383], skip 383, skip 383, skip 383, skip 383, skip 383, skip 383], branch [skip 15, skip 15, skip 15, skip
  15, skip 15, skip 15, skip 15, skip 15, skip 15, branch [skip 383, skip 383, skip 383, skip 383], skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383], skip 15, skip 15, skip 15, skip 15, skip 15, branch [skip
  15, skip 15, skip 15, skip 15, skip 15, skip 15, branch [skip 383, skip 383, skip 383, skip 383], skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383], skip 15, skip 15, skip 15, skip 15, skip 15, skip 15, skip
  15, branch [skip 383, skip 383, skip 383, skip 383, skip 383, skip 15], skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 15, skip 15]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 35000000 in
private def checked42_656 := need_of_tree (42,656) tree42_656 (by decide +kernel)

private def part42_146_0 (α : Type) (skip color : Nat → α) (branch : List α → α) : α :=
  branch [branch [branch [color 0x1b413a3129800, color 0x23d9423129800, skip 7, skip 7, color 0x2b593a3129800,
  color 0x384c093c09b04, color 0x84c093c09b04, skip 7], branch [color 0x1859423129800, color 0x2859423129800,
  color 0x584199390d404, skip 7, skip 7, color 0x3841993c0d304, color 0x3041993b0d404, skip 7], branch [color
  0x11dac23129800, color 0x41219b33da800, skip 7, skip 7, color 0x21d9423129800, color 0x59a12b3159800, color
  0x39a142b159800, skip 7], branch [color 0x28d9423129800, color 0x2de1d298b0605, skip 7, skip 7, color
  0x58a9423159a80, color 0x10d9d29ab0605, skip 7], branch [color 0x1ac9423129800, color 0x344922c931800, color
  0x2b5a2ba098583, color 0x22d9423129800, color 0x5b412a5131800, color 0x3cc1893c0d304, color 0x4d59424131800],
  branch [skip 7, color 0x449995b04384, color 0x3c49996304384, color 0x5929c2315ba80, color 0x3c499c3c01304,
  color 0x659d29a88605], branch [skip 7, skip 7, color 0x3d4999630c384, color 0x5c211b312ba00, color
  0x3b41993c0d304, color 0x154999630c384], branch [skip 7, skip 7, skip 7, color 0x5c21433129a00, color
  0x5c21433159a80, color 0x43c999130c384], skip 7, skip 7, skip 7, skip 7, branch [], branch [], branch [],
  branch [], skip 7], branch [branch [color 0x1db142312b800, color 0x4313a3129800, color 0x25b13c312a000, skip
  7, skip 7, color 0x15b2ba3129800, color 0x35b943312a000, color 0xb5c393c01b04, skip 7], branch [color
  0x9b943312a000, color 0x43b11c312a000, skip 7, skip 7, color 0x51b941b12a000, color 0x59b92b312a000, color
  0x39a93b315a000, skip 7], branch [color 0x2839423129800, color 0x40313c312a000, skip 7, skip 7, color
  0x58391233a9800, color 0x58312a312b800, color 0x38293b315a000, skip 7], branch [color 0x1029ba4932800, color
  0x3029244931800, color 0x38293c2931800, color 0x18293a3159800, color 0x58312c3129800, color 0x2d90a060dab86,
  color 0x48293c4131800], branch [skip 7, color 0x20b142312b800, color 0x38a93c2932000, color 0x10a9bb315a000,
  color 0x58b12a312b800, color 0x3b099c3c01304, color 0x48a93a4132800], branch [skip 7, skip 7, color
  0x3b293c2932000, color 0x59b13c3129800, color 0x543139b12a000, color 0x34293b315a000, color 0x4b293c4132000],
  branch [skip 7, skip 7, skip 7, color 0x1439c3312a000, color 0x523941b12a000, color 0x5c392b312a000, color
  0x4c3943312a000], skip 7, skip 7, skip 7, skip 7, branch [], branch [], branch [], branch [], branch [], skip
  7], branch [branch [color 0x1b29423151800, color 0x2b59423129800, color 0x49950a22c8583, skip 7, skip 7,
  color 0x3b54393c01b04, color 0x1328429a8a505, skip 7], branch [color 0x9a9423151800, color 0x41299ab3d2000,
  skip 7, skip 7, color 0x51d9423129800, color 0x5951ab33aa000, color 0x39a942b151800, skip 7], branch [color
  0x2859423129800, color 0x29d85298b2605, skip 7, skip 7, color 0x2b519c3c01304, color 0x34519e3b01404, skip
  7], branch [color 0x12d9c24932800, color 0x342922c931800, color 0x3ad9433129800, color 0x1ad1423129800, color
  0x5c512b3129800, color 0x134a0ba298583, color 0x452942b151800], branch [skip 7, color 0x1d4415b01b84, color
  0x39d4416301b84, color 0x58a9423151a80, color 0x3b519c3c01304, color 0x43519c3c01304], branch [skip 7, skip
  7, color 0x28d82b1d0a605, color 0x51d943312a180, color 0x3b51993d04304, color 0x1531996304384], branch [skip
  7, skip 7, skip 7, color 0x525943312a180, color 0x5c29433151a80, color 0x3db1991405304], skip 7, skip 7, skip
  7, skip 7, branch [], branch [], branch [], branch [], skip 7], branch [branch [color 0x1b1423159800, color
  0xe4d0a2298583, skip 7, skip 7, skip 416, color 0x215ac333aa000, color 0x60cd522298583, skip 7], branch
  [color 0x31d9425132800, color 0xb4d0a2298583, skip 7, skip 7, color 0x5bb1643129a00, color 0x634d0a2298583,
  skip 7], branch [color 0x28d943312a000, color 0x1a4d0a2298583, skip 7, skip 7, color 0x58b2c233a9900, color
  0x10b0429ac2505, skip 7], branch [color 0xb59424931800, color 0x32d943492a000, color 0x3b59424932800, color
  0x1359c25132800, color 0x22b142315a800, color 0x5339993b2d404, color 0x4b59424132800], branch [skip 7, color
  0x3509a004a6101, color 0x1bc619632c384, color 0xd4c293b00d89, color 0xb28431b0a285, color 0x1cd0a2298583],
  branch [skip 7, skip 7, color 0x289d0a24e0583, color 0x20cd0a2298583, color 0x10cd0a2298583, color
  0xcd0a2298583], branch [skip 7, skip 7, skip 7, skip 416, color 0x1dcd0a22e0583, color 0x5cd0a2298583], skip
  7, skip 7, skip 7, skip 7, branch [], branch [], branch [], branch [], skip 7], branch [branch [color
  0x1b1433129800, color 0x902c333aa000, skip 7, skip 7, skip 416, color 0x5102c1b3aa000, color 0x3902c333aa000,
  skip 7], branch [color 0x298143312a000, color 0x2db053190a285, skip 7, skip 7, color 0x51b143312a180, color
  0x3381993b2d404, skip 7], branch [color 0x283143312a000, color 0x5209a0051e101, skip 7, skip 7, color
  0x3b019c3c29304, color 0x34019e3b29404, skip 7], branch [color 0xb0142c931800, color 0x328142495a800, color
  0x2b0142c932000, color 0x5a81433129800, color 0x528141b12a000, color 0x328143312a000, color 0x4b0142c132000],
  branch [skip 7, color 0x5301d29a8a605, color 0x1b8619632c384, color 0x52b143312a180, color 0xb01d29a8a305,
  color 0x2b01d2828a605], branch [skip 7, skip 7, color 0x39e4416301b84, color 0x4b01993b2d404, color
  0x3b0411bc2d304, color 0x1361996304384], branch [skip 7, skip 7, skip 7, color 0x5c32c333a9900, color
  0x523143312a180, color 0x1361993904304], skip 7, skip 7, skip 7, skip 7, branch [], branch [], branch [],
  branch [], skip 7], branch [branch [color 0x1049c24932800, color 0x1849433129800, color 0x301922c931800,
  color 0x5019423159800, color 0x5819433129800, color 0x58192b3159800, color 0x481942c131800], branch [skip 7,
  color 0x1ae19632c384, color 0x30c122c933800, skip 416, color 0x2092c333aa000, color 0x58c12a315b800, color
  0x50c9424132800], branch [skip 7, skip 7, color 0x3942a3312b800, skip 416, color 0x529241b3da800, color
  0x5942ab312a000, color 0x52c942c132000], branch [skip 7, skip 7, skip 7, skip 416, color 0x4329993c2d304,
  color 0x901d318ca285, color 0x534942c132000], skip 7, skip 7, skip 7, skip 7, skip 416, branch [], branch [],
  branch [], branch [], skip 7], branch [branch [color 0x44b999602c384, color 0x1ab9433129800, color
  0x3b1922c933800, color 0x1d39423159800, color 0x5a9943312a000, color 0x5b1942d132000, color 0x4d1942c132000],
  branch [skip 7, color 0x1bc016329b84, color 0x41be19582c384, color 0x58b9433129a00, color 0x58b9423159a80,
  color 0x433999382c304], branch [skip 7, skip 7, color 0x1526606509901, color 0x511ac3312a180, color
  0x5a9943315a280, color 0x3151bdba88108], branch [skip 7, skip 7, skip 7, color 0x51b942b15a180, color
  0x5c391b312c200, color 0x133999382c304], skip 7, skip 7, skip 7, skip 7, branch [], branch [], branch [],
  branch [], skip 7], branch [branch [color 0x3c010a4931800, color 0x134d0ba298583, color 0x3b0122c933800, skip
  416, color 0x228142315a800, color 0x5b012a5133800, color 0x4d01424132800], branch [skip 7, color
  0x3521a0050e101, color 0x43e1995b2c384, color 0x5ac1433129a00, color 0x13185b1d0a285, color 0x43b19c6429304],
  branch [skip 7, skip 7, color 0x1521e0650a101, skip 416, color 0x5ac143315a280, color 0x3c319c6401304],
  branch [skip 7, skip 7, skip 7, skip 416, color 0x1d34193c05304, color 0x154199632c384], skip 7, skip 7, skip
  7, skip 7, skip 416, branch [], branch [], branch [], skip 7], branch [branch [color 0x3a890b3129800, color
  0x128a43315a800, color 0x328923492b800, color 0x5a891333a9800, color 0x528941b12a000, color 0x5c092b312a000,
  color 0x4d0942c132000], branch [skip 7, color 0x3db4b9b288108, color 0x2340529a8a605, color 0x528943312a180,
  color 0x5a89433159a80, color 0x45b1bdb288108], branch [skip 7, skip 7, color 0x22c0531a8a605, color
  0x5c0ac233a9900, color 0x5a8943315a280, color 0x2c1d31a8a605], branch [skip 7, skip 7, skip 7, skip 416,
  color 0x2108529ab2605, color 0x141d318da285], skip 7, skip 7, skip 7, skip 7, branch [], branch [], branch
  [], branch [], skip 7], branch [branch [color 0x18d1424931800, color 0x58a9433129800, color 0x58b142c931800,
  color 0x52b199632c384], branch [color 0x5951c24932800, color 0x252942315a800, color 0x5d312a4933800, color
  0x543199632c384], branch [color 0x59d142c931800, color 0x9350ba298583, color 0x5b412b492a000, color
  0x5031994b2c384], branch [skip 416, color 0x534121c932800, color 0x5b2923492b800, color 0x33c122c933800],
  branch [skip 416, color 0x5bd141a932000, color 0x5ba943312a000, color 0x5bb142a932000], branch [], branch [],
  branch [], branch [], branch [], branch []], branch [skip 7, branch [color 0x5d29433129a00, color
  0x12b05b1d0a285, color 0x543999632c384], branch [color 0x51a943312a180, color 0x59a9433159a80, color
  0x503999632c384], branch [color 0x5341244932980, color 0x5b29434929a00, color 0x55b999632c384], branch [color
  0x343999632c384, color 0x5ba9433129a00, color 0x29be19632c384], branch [], branch [], branch [], branch [],
  branch []], branch [skip 7, skip 7, branch [color 0x4831993b2d404, color 0x5b0943495a280, color
  0x403199632c384], branch [color 0x5b0a22cc31900, color 0x5a0943312ba00, color 0x3c1e193dac304], branch [color
  0x3c1e193b2d404, color 0x5a8943312ba00, color 0x5b8943315a280], branch [], branch [], branch [], branch [],
  branch []], branch [skip 7, skip 7, skip 7, branch [skip 424, color 0x5212c3312a180, color 0x215660650a101],
  branch [color 0x5a91c333aa100, color 0x529243315a980, color 0x5ba943315a280], branch [], branch [], branch
  [], branch [], branch []], branch [skip 7, skip 7, skip 7, skip 7, branch [skip 416, color 0x53b142a932180,
  color 0x5ab143492ba00], skip 416, branch [], branch [], branch [], branch []], branch [skip 7, skip 7, skip
  7, skip 7, skip 7, skip 416, branch [], branch [], branch [], branch []], skip 7, skip 7, skip 7, skip 7,
  skip 7, skip 7, branch [], branch [], branch [], branch [], branch [], branch [], skip 7]

private def part42_146_1 (α : Type) (skip color : Nat → α) (branch : List α → α) : α :=
  branch [branch [branch [color 0x1b2a3c313a000, color 0x42a3b3139800, color 0x242bbb315a000, skip 7, skip 7,
  skip 383, color 0x352a3b313a000, color 0x9da943c05304, skip 7], branch [color 0x3aa3b3139800, color
  0x43aa3b313a000, skip 7, skip 7, skip 383, color 0x2bb23c312a000, color 0x3c2a3b313a000, skip 7], branch
  [color 0x41aa3b313a000, color 0x1c2a3b3139800, skip 7, skip 7, skip 383, color 0x29b23c312a000, color
  0x39aa3b313a000, skip 7], branch [color 0xc2a3b3139800, color 0x342a3b493a000, color 0x3c2a3b293a000, skip
  383, color 0x5c2a3b313a000, color 0x1306092298583, color 0x4c2a3b313a000], branch [skip 7, color
  0x302a23c931800, color 0x382a3b2939800, skip 383, color 0x582a3b3139800, color 0x2b15a060c2b86, color
  0x402a3b3139800], branch [skip 7, skip 7, color 0x3b2a3b293a000, skip 383, skip 383, color 0x342a3b313a000,
  color 0x4b2a3b413a000], branch [skip 7, skip 7, skip 7, skip 383, skip 383, color 0x2c323c312a000, color
  0x4c2a3b313a000], skip 7, skip 7, skip 7, skip 7, skip 383, skip 383, branch [], branch [], branch [], skip
  7], branch [branch [color 0x548e2000b5901, color 0x4d1d8912e0203, skip 7, skip 7, skip 383, skip 416, color
  0xbd29c3c01304, skip 7], branch [color 0x435e092298583, color 0x4b16159098203, skip 7, skip 7, color
  0x35e092298583, color 0x343a813b01c04, skip 7], branch [color 0xaca433129800, color 0x32ca23492b800, color
  0x3aca43312a000, skip 383, color 0x5d322c312a000, color 0x135e0ba290583, color 0x42ca43312a000], branch [skip
  7, color 0x155b60050a101, color 0x5d0e200535901, color 0x50e200535901, color 0x250e200535901, color
  0xd5b20050e101], branch [skip 7, skip 7, color 0x2c96159098203, skip 383, color 0x149d8912e0203, color
  0x4991590e0203], branch [skip 7, skip 7, skip 7, skip 383, color 0x4de092298583, color 0x4de094298203], skip
  7, skip 7, skip 7, skip 7, skip 383, branch [], branch [], branch [], skip 7], branch [branch [color
  0x1b2bc23151800, color 0x2b5a453129800, color 0x4996092298583, skip 7, skip 7, color 0x3cb2993c05304, color
  0x3452993b04c04, skip 7], branch [color 0x41abc23151800, color 0x4d15891298203, skip 7, skip 7, skip 383,
  skip 416, color 0x39d2433129800, skip 7], branch [color 0x295bc233a9800, color 0x2cbbdb908308, skip 7, skip
  7, color 0x2c35413881b04, color 0x3452b13881c04, skip 7], branch [color 0x2da433129800, color
  0x342a234951800, color 0x3ada433129800, skip 383, color 0x5c522b3129800, color 0x144e0ba290583, color
  0x42d2433129800], branch [skip 7, color 0x2d4415b01b84, color 0xd320158cd01, color 0x10d620100cd01, color
  0x134e092298583, color 0x215c92898203], branch [skip 7, skip 7, color 0x294e092498583, skip 383, color
  0x312e5118b2285, color 0x495891298203], branch [skip 7, skip 7, skip 7, skip 383, color 0x496092298583, color
  0x495894298203], skip 7, skip 7, skip 7, skip 7, skip 383, branch [], branch [], branch [], skip 7], branch
  [branch [color 0x1b3c23159800, color 0xc9e092298583, skip 7, skip 7, skip 383, color 0x59524333aa000, color
  0x39524333da000, skip 7], branch [color 0x31ba455132000, color 0xb1e092298583, skip 7, skip 7, color
  0x59d3c3312ba00, color 0x33c519382cc04, skip 7], branch [color 0x28ba43312a000, color 0x510e20050e101, skip
  7, skip 7, skip 383, color 0x2896529ab2105, skip 7], branch [color 0x2cc519632cb84, color 0x53190ba298583,
  color 0x2b1e092498583, skip 383, color 0x5ad243312a000, color 0x353a43315a000, color 0x31d894298203], branch
  [skip 7, color 0x350e20050e101, color 0x1bcc19632c384, color 0x2d0e20050e101, color 0xb16529a8a105, color
  0x21d894298203], branch [skip 7, skip 7, color 0x289e092498583, skip 383, color 0x109e092298583, color
  0x9d894298203], branch [skip 7, skip 7, skip 7, skip 383, color 0x5a53c3312ba00, color 0x49d894298203], skip
  7, skip 7, skip 7, skip 7, skip 383, branch [], branch [], branch [], skip 7], branch [branch [color
  0x41024333aa000, color 0x1b3c23129800, skip 7, skip 7, skip 383, skip 383, color 0xb829c3c51304, skip 7],
  branch [color 0x2c03c2312b800, color 0x520e20029e101, skip 7, skip 7, skip 383, color 0x34051938ad404, skip
  7], branch [color 0x2983c2312b800, color 0x2b85193b2d404, skip 7, skip 7, skip 383, color 0x2d81529a89605,
  skip 7], branch [color 0x2b243312a000, color 0xa82433129800, color 0x3a8243312a000, skip 383, skip 383, color
  0x328243312a000, color 0x428243312a000], branch [skip 7, color 0x121d892cc0203, color 0x9b20158e501, skip
  383, color 0x131e0922c0583, color 0x31d892cc0203], branch [skip 7, skip 7, color 0x1be2c16301b84, skip 383,
  color 0xb06529a8a105, color 0x21d8942e0203], branch [skip 7, skip 7, skip 7, skip 383, skip 383, color
  0xd1b52320e101], skip 7, skip 7, skip 7, skip 7, skip 383, skip 383, branch [], branch [], skip 7], branch
  [branch [color 0xc1bc24931800, color 0x30ce2010a6501, color 0x234bc24933800, skip 383, color 0x5c124333aa000,
  skip 416, color 0x544a43315a000], branch [skip 7, color 0x184bc23129800, color 0x201bc24931800, skip 383,
  color 0x201bc23129800, skip 416, color 0x481bc24131800], branch [skip 7, skip 7, color 0x3ac223315b800, skip
  383, skip 383, skip 416, color 0x42ca43315a000], branch [skip 7, skip 7, skip 7, skip 383, skip 383, color
  0x1cd58912e0203, color 0x534a43415a000], skip 7, skip 7, skip 7, skip 7, skip 383, skip 383, branch [], skip
  416, branch [], skip 7], branch [branch [color 0x3c120b33d9800, color 0x1346092298583, color 0x2343c24933800,
  skip 383, color 0x22c3c2312b800, skip 416, color 0x4d43c24133800], branch [skip 7, color 0x352620050e101,
  color 0x43dd1958ac384, color 0x5a93c333a9a00, skip 416, color 0x43dd1960ac304], branch [skip 7, skip 7, color
  0x150356628a101, skip 383, skip 416, color 0x3c5a996084304], branch [skip 7, skip 7, skip 7, skip 383, color
  0x1b5a993884304, color 0x13a6200ab6501], skip 7, skip 7, skip 7, skip 7, skip 383, branch [], skip 416,
  branch [], skip 7], branch [branch [color 0xc36092298583, color 0x1aba433129800, color 0x231bc24933800, skip
  383, color 0x229bc2312b800, skip 416, color 0x4d1bc24133800], branch [skip 7, color 0x1235892c98203, color
  0x5a36092c98203, color 0x5c1bc3312ba00, skip 416, color 0x235894298203], branch [skip 7, skip 7, color
  0x151b62620d101, skip 383, skip 416, color 0x3c029c6401304], branch [skip 7, skip 7, skip 7, skip 383, color
  0x1b3c413829b04, color 0x133c413829b04], skip 7, skip 7, skip 7, skip 7, skip 383, branch [], skip 416,
  branch [], skip 7], branch [branch [color 0x28a43312a000, color 0x3a8a0b3129800, color 0x328a23492b800, skip
  383, skip 383, color 0x5c0a2b312a000, color 0x428a43312a000], branch [skip 7, color 0x1325892c98203, color
  0x200ad11ab2605, skip 383, color 0x10d620100e501, color 0x2e5894298203], branch [skip 7, skip 7, color
  0x59a6092298583, skip 383, skip 416, color 0x265894298203], branch [skip 7, skip 7, skip 7, skip 383, skip
  383, color 0x4e5891298203], skip 7, skip 7, skip 7, skip 7, skip 383, skip 383, branch [], branch [], skip
  7], branch [branch [skip 383, color 0x582a43312a000, color 0x58322c4932000, color 0x3c651b3b29404], branch
  [skip 383, color 0x58aa433129800, skip 416, color 0x42cb416329b84], branch [skip 383, skip 383, color
  0x5b422b492a000, color 0x15460ba290583], branch [skip 383, skip 383, color 0x5b2a23492b800, color
  0x3253c24933800], branch [skip 383, skip 383, color 0x5baa43312a000, skip 416], skip 383, skip 383, branch
  [], branch [], branch [], branch []], branch [skip 7, branch [color 0x2925892c98203, color 0x128b20100e501,
  color 0x43ab19632c384], branch [skip 383, color 0x130e20100e501, color 0x1535892c98203], branch [skip 383,
  color 0x560b20150e281, color 0x3c2d193dac304], branch [skip 383, color 0x5ac3c3312ba00, color
  0x100b20158e501], skip 383, branch [], branch [], branch [], branch []], branch [skip 7, skip 7, branch [skip
  383, skip 416, color 0x403ac16349b84], branch [skip 383, color 0x5bc2306242c86, color 0x45bb416329b84],
  branch [skip 383, color 0x1c3ac16301b84, skip 416], skip 383, branch [], skip 416, branch [], branch []],
  branch [skip 7, skip 7, skip 7, branch [skip 383, skip 383, color 0x615362620d101], branch [skip 383, skip
  383, color 0x28e092498583], skip 383, skip 383, branch [], branch [], branch []], branch [skip 7, skip 7,
  skip 7, skip 7, branch [skip 383, skip 383, color 0x5ab3c3492ba00], skip 383, skip 383, branch [], branch [],
  branch []], branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 383, skip 383, branch [], skip 416, branch
  []], skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 383, skip 383, branch [], branch [], branch [],
  branch [], skip 7]

private def part42_146_2 (α : Type) (skip color : Nat → α) (branch : List α → α) : α :=
  branch [branch [skip 32, branch [color 0x1935ba3429800, color 0x59343a3429800, color 0x2435ba3129800, skip 7,
  skip 7, skip 383, skip 383, skip 7], branch [color 0x41bdc23129800, color 0x41ba1b312b800, skip 7, skip 7,
  skip 383, skip 383, color 0x39aa3b3159800, skip 7], branch [color 0x593a4333a9800, color 0x1bb43a3129800,
  skip 7, skip 7, skip 383, skip 383, skip 7], branch [color 0x5ac3a4931800, color 0x25b43a3129800, color
  0x3dac3a2931800, skip 383, skip 383, skip 383, color 0x4dac3a4131800], branch [skip 7, color 0x2434ba3129800,
  color 0x3c2cba2931800, skip 383, skip 383, skip 383], branch [skip 7, skip 7, color 0x29b43a3129800, skip
  383, skip 383, skip 383], branch [skip 7, skip 7, skip 7, skip 383, skip 383, skip 383], skip 7, skip 7, skip
  7, skip 7, skip 383, skip 383, skip 383, skip 383, skip 7], branch [branch [skip 32, color 0x2b45c23129800,
  color 0x49b58e2298583, skip 7, skip 7, color 0x11b58e2298583, color 0x3494193b05404, skip 7], branch [color
  0x508210120e501, color 0x82db15480a09, skip 7, skip 7, skip 383, skip 416, color 0x39c5c23129800, skip 7],
  branch [color 0x2945c233a9800, color 0x5594193b00c04, skip 7, skip 7, skip 416, color 0x35ac193b00c04, skip
  7], branch [color 0x2c4c23129800, color 0x32c4a34929800, color 0x3ac4c23129800, skip 383, skip 416, color
  0x50b84551cbd82, color 0x52c4c23129800], branch [skip 7, color 0x294995b04384, color 0x588210120e501, skip
  416, color 0x608210120e501, color 0x2358ac298203], branch [skip 7, skip 7, color 0x32383cb9d4582, skip 383,
  color 0x3b149c3c01304, color 0x4a383c01cd582], branch [skip 7, skip 7, skip 7, skip 383, skip 416, color
  0x4a384481d3d82], skip 7, skip 7, skip 7, skip 7, skip 383, skip 416, branch [], branch [], skip 7], branch
  [skip 32, branch [color 0x3ad4090309c04, color 0x41329c33ca000, skip 7, skip 7, skip 383, skip 383, skip 7],
  branch [color 0x30958ba298583, color 0x54bc193b05404, skip 7, skip 7, skip 383, color 0x34bc193b05404, skip
  7], branch [color 0x2b15abc898203, color 0x32cc234929800, color 0x3acdc23129800, skip 383, skip 383, skip
  383], branch [skip 7, color 0x4054995b04384, color 0x183c996304384, skip 383, skip 383, color
  0x49a04481d3d82], branch [skip 7, skip 7, color 0x1d3c996304384, skip 383, skip 383], branch [skip 7, skip 7,
  skip 7, skip 383, skip 383], skip 7, skip 7, skip 7, skip 7, skip 383, skip 383, skip 383, skip 7], skip 32,
  branch [skip 32, skip 32, branch [color 0x321d8ba298583, color 0x261d8e0299583, skip 7, skip 7, skip 383,
  skip 7], branch [color 0x2b1dabc898203, color 0x1ab4c23129800, skip 32, skip 383, skip 32, skip 383], branch
  [skip 7, color 0x350920250e101, skip 32, skip 383, skip 32, color 0x201a8e4298583], branch [skip 7, skip 7,
  color 0x3c1cc16305384, skip 383, skip 383], skip 32, skip 7, skip 7, skip 7, skip 7, skip 383, skip 32, skip
  383, skip 7], branch [branch [color 0x5982433129800, color 0x4185c23129800, skip 7, skip 7, skip 383, skip
  383, skip 7], branch [color 0x2985c23129800, color 0x309d8aa2c0583, skip 7, skip 7, skip 383, color
  0x1205d29a88605, skip 7], branch [color 0x2b85c23129800, color 0x3d84190328c04, skip 7, skip 7, skip 383,
  skip 7], branch [color 0x2c1dabc8c0203, color 0x2b4c23129800, color 0x3a84c23129800, skip 383, skip 383, skip
  383], branch [skip 7, color 0x5201c49a53d82, color 0x1864c16301b84, skip 383, skip 383, color
  0x4a01c481d3d82], branch [skip 7, skip 7, color 0x9e10158a501, skip 383, skip 383], branch [skip 7, skip 7,
  skip 7, skip 383, skip 383], skip 7, skip 7, skip 7, skip 7, skip 383, skip 383, skip 383, skip 7], branch
  [branch [color 0x59cc24931800, color 0x1dca433129800, color 0x259cc24931800, skip 383, skip 383, skip 383,
  color 0x559cc24131800], branch [skip 7, color 0x1c4dc23129800, color 0x231cc24931800, skip 383, skip 383,
  skip 383], branch [skip 7, skip 7, color 0x3a9c233159800, skip 383, skip 383, skip 383], branch [skip 7, skip
  7, skip 7, skip 383, skip 383, skip 383], skip 7, skip 7, skip 7, skip 7, skip 383, skip 383, skip 383, skip
  383, skip 7], branch [branch [color 0xb628ba298583, color 0x140a8ba298583, color 0x231cc24931800, skip 383,
  skip 383, skip 383, color 0x4d1dc24131800], branch [skip 7, color 0x120d8aac98203, color 0x2b0d8aa498583,
  skip 383, skip 383, color 0x20d8ac298203], branch [skip 7, skip 7, color 0x362dd29a08605, skip 383, skip 383,
  color 0x4b204481d3d82], branch [skip 7, skip 7, skip 7, skip 383, skip 383, color 0x133c9c3c09304], skip 7,
  skip 7, skip 7, skip 7, skip 383, skip 383, skip 383, branch [], skip 7], branch [branch [color
  0x2b45abc898203, color 0x1abcc23129800, color 0x233cc24931800, skip 383, skip 383, skip 383], branch [skip 7,
  color 0x352120250e101, color 0x5bc4990328c04, skip 383, skip 383, color 0x435c99030c384], branch [skip 7,
  skip 7, color 0x45c995b00b84, skip 383, skip 383], branch [skip 7, skip 7, skip 7, skip 383, skip 383], skip
  7, skip 7, skip 7, skip 7, skip 383, skip 383, skip 383, skip 7], branch [branch [color 0x2c25abc898203,
  color 0x13228ba298583, color 0x5c228ba298583, skip 383, skip 383, skip 383], branch [skip 7, color
  0x5240449a53d82, color 0x2045d29a88605, skip 383, skip 383, color 0x1253920a16501], branch [skip 7, skip 7,
  color 0x60d210120e501, skip 383, skip 383], branch [skip 7, skip 7, skip 7, skip 383, skip 383], skip 7, skip
  7, skip 7, skip 7, skip 383, skip 383, skip 383, skip 7], branch [branch [skip 383, skip 383, skip 383, skip
  383], branch [skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383], branch [skip 383, skip
  383, skip 383], branch [skip 383, skip 383, skip 383], skip 383, skip 383, skip 383, skip 383, skip 383],
  branch [skip 7, branch [skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383], branch [skip
  383, skip 383, skip 383], branch [skip 383, skip 383, skip 383], skip 383, skip 383, skip 383, skip 383,
  branch []], branch [skip 7, skip 7, branch [skip 383, skip 383], branch [skip 383, skip 383], branch [skip
  383, skip 383], skip 383, skip 383, skip 383, skip 383], branch [skip 7, skip 7, skip 7, branch [skip 383,
  skip 383], branch [skip 383, skip 383], skip 383, skip 383, skip 383, skip 383], branch [skip 7, skip 7, skip
  7, skip 7, branch [skip 383, skip 383], skip 383, skip 383, skip 383, skip 383], branch [skip 7, skip 7, skip
  7, skip 7, skip 7, skip 383, skip 383, skip 383, skip 383], skip 7, skip 7, skip 7, skip 7, skip 7, skip 7,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 7]

private def tree42_146 (α : Type) (skip color : Nat → α) (branch : List α → α) : α :=
  branch [(part42_146_0 α skip color branch), skip 32, (part42_146_1 α skip color branch), (part42_146_2 α skip
  color branch), branch [skip 32, skip 32, branch [branch [color 0x415bc333aa000, color 0x1c33a3129800, skip 7,
  skip 7, skip 383, skip 383, color 0x3d5b42312b800, skip 7], branch [color 0x5bc33a312c000, color
  0x3c33a3129800, skip 7, skip 7, skip 383, skip 383, skip 7], branch [color 0x59c33a312c000, color
  0x43db423129800, skip 7, skip 7, skip 383, skip 383, skip 7], branch [color 0x5c33a312c000, color
  0xdc33a3129800, color 0x3dc2bb295a000, skip 383, skip 383, skip 383, color 0x4dc2bb315a000], branch [skip 7,
  color 0x2d0b2014be501, color 0x3b5abc2932000, skip 383, skip 383, skip 383], branch [skip 7, skip 7, color
  0x3842ba2931800, skip 383, skip 383, skip 383], branch [skip 7, skip 7, skip 7, skip 383, skip 383, skip
  383], skip 7, skip 7, skip 7, skip 7, skip 383, skip 383, skip 383, skip 383, skip 7], branch [branch [color
  0xc1bc33129800, color 0xd352520e101, color 0x3413c34baa000, skip 383, skip 383, skip 383, color
  0x4c53c3312a000], branch [skip 7, color 0x20339cca1bd82, color 0x381b243129800, skip 383, skip 383, skip 383,
  color 0x401bc33129800], branch [skip 7, skip 7, color 0x1c0c15b01b84, skip 383, skip 383, skip 383, color
  0x48d2bc4132000], branch [skip 7, skip 7, skip 7, skip 383, skip 383, skip 383, color 0x4b53c3412a000], skip
  7, skip 7, skip 7, skip 7, skip 383, skip 383, skip 383, skip 383, branch [], skip 7], branch [branch [color
  0xd9bc3312a000, color 0x15c3c2312b800, color 0x3d9324342b800, skip 383, skip 383, skip 383, color
  0x4593c333aa000], branch [skip 7, color 0x1043c23129800, color 0x3813243429800, skip 383, skip 383, skip
  383], branch [skip 7, skip 7, color 0x243b3a312c000, skip 383, skip 383, skip 383], branch [skip 7, skip 7,
  skip 7, skip 383, skip 383, skip 383], skip 7, skip 7, skip 7, skip 7, skip 383, skip 383, skip 383, skip
  383, skip 7], branch [branch [color 0x59bc3312a000, color 0x50339ca49bd82, color 0x3dc3243129800, skip 383,
  skip 383, skip 383, color 0x459bc3312a000], branch [skip 7, color 0x141bc3312a000, color 0x3c1ac3315a000,
  skip 383, skip 383, skip 383], branch [skip 7, skip 7, color 0x241b3a312c000, skip 383, skip 383, skip 383],
  branch [skip 7, skip 7, skip 7, skip 383, skip 383, skip 383], skip 7, skip 7, skip 7, skip 7, skip 383, skip
  383, skip 383, skip 383, skip 7], branch [branch [color 0x5c3c3312a000, color 0xd83c23129800, color
  0x258342312b800, skip 383, skip 383, skip 383, color 0x4d82bc4132000], branch [skip 7, color 0x3c028a4931800,
  color 0x2403c3312a000, skip 383, skip 383, skip 383], branch [skip 7, skip 7, color 0x22833a3129800, skip
  383, skip 383, skip 383], branch [skip 7, skip 7, skip 7, skip 383, skip 383, skip 383], skip 7, skip 7, skip
  7, skip 7, skip 383, skip 383, skip 383, skip 383, skip 7], branch [branch [skip 383, skip 383, skip 383,
  skip 383], branch [skip 383, skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383, skip 383],
  branch [skip 383, skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383, skip 383], skip 383,
  skip 383, skip 383, skip 383, skip 383, branch []], branch [skip 7, branch [skip 383, skip 383, skip 383],
  branch [skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383], branch [skip 383, skip 383,
  skip 383], skip 383, skip 383, skip 383, skip 383, skip 383], branch [skip 7, skip 7, branch [skip 383, skip
  383, skip 383], branch [skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383], skip 383, skip
  383, skip 383, skip 383, skip 383], branch [skip 7, skip 7, skip 7, branch [skip 383, skip 383, skip 383],
  branch [skip 383, skip 383, skip 383], skip 383, skip 383, skip 383, skip 383, skip 383], branch [skip 7,
  skip 7, skip 7, skip 7, branch [skip 383, skip 383, skip 383], skip 383, skip 383, skip 383, skip 383, skip
  383], branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 383, skip 383, skip 383, skip 383, skip 383], skip
  7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip
  7], branch [skip 32, branch [skip 32, branch [color 0x2db442312b800, color 0x12c0ce53b10c, skip 7, skip 7,
  skip 383, color 0x35c1393881c04, skip 7], branch [color 0x2bb4423129800, color 0x2c39013b01c04, skip 7, skip
  7, skip 383, color 0x3439013b01c04, skip 7], branch [color 0x2dc43312a000, color 0xab4423129800, color
  0x3adc43312a000, skip 383, skip 383, color 0x32dc43312a000, color 0x4adc43312a000], branch [skip 7, color
  0x559bb48a53d82, color 0x1ab9196304384, skip 383, color 0x50a050148a601, color 0x4d9bb48253d82], branch [skip
  7, skip 7, color 0x305bb4c9d3d82, skip 383, skip 416, color 0x602c09453b20c], branch [skip 7, skip 7, skip 7,
  skip 383, skip 383, color 0x4a5bb481d3d82], skip 7, skip 7, skip 7, skip 7, skip 383, skip 383, branch [],
  branch [], skip 7], skip 32, branch [branch [color 0x3a940b33a9800, color 0x12dc42312b800, color
  0x3294234c2b800, skip 383, skip 383, skip 416, color 0x4abc43312a000], branch [skip 7, color 0x504bc821cbd82,
  color 0x152860050a101, skip 383, skip 416, color 0xd2020050e101], branch [skip 7, skip 7, color
  0x1d9195884384, skip 383, skip 416, color 0x435ac1b885104], branch [skip 7, skip 7, skip 7, skip 383, skip
  383, color 0x135a993884304], skip 7, skip 7, skip 7, skip 7, skip 383, skip 383, skip 416, branch [], skip
  7], branch [branch [color 0x29c43312a000, color 0x44ba816301b84, color 0x329c23492b800, skip 383, skip 383,
  skip 416, color 0x4a9c43312a000], branch [skip 7, color 0x9d52520e101, color 0x2b9195b04384, skip 383, skip
  416, color 0x3d82996405304], branch [skip 7, skip 7, color 0x41b9015b01b84, skip 383, skip 416, color
  0x41ba843b01904], branch [skip 7, skip 7, skip 7, skip 383, skip 383, color 0x133a813c01b04], skip 7, skip 7,
  skip 7, skip 7, skip 383, skip 383, skip 416, branch [], skip 7], branch [branch [color 0x3a8443312a000,
  color 0x3a840a3129800, color 0x328423492b800, skip 383, skip 383, skip 416, color 0x4a8443312a000], branch
  [skip 7, color 0x3dc2992b04384, color 0x2c1195b04384, skip 383, skip 416, color 0x45e29c3b05104], branch
  [skip 7, skip 7, color 0x3c1415b01b84, skip 383, skip 416, color 0x43e2c16301b84], branch [skip 7, skip 7,
  skip 7, skip 383, skip 383, color 0x43611c3c01304], skip 7, skip 7, skip 7, skip 7, skip 383, skip 383, skip
  416, branch [], skip 7], branch [branch [skip 383, skip 383, skip 416, color 0x10c30ba298583], branch [skip
  383, skip 383, skip 416, skip 416], branch [skip 383, skip 383, skip 416, color 0x3c329a3b01404], branch
  [skip 383, skip 383, skip 383, skip 416], branch [skip 383, skip 383, skip 383, skip 416], skip 383, skip
  383, skip 383, skip 416, branch [], branch []], branch [skip 7, branch [skip 383, skip 416, color
  0x53da992b04384], branch [skip 383, skip 416, color 0x600d52520e101], branch [skip 383, skip 383, color
  0x3829193d84304], branch [skip 383, skip 383, skip 416], skip 383, skip 383, skip 416, branch [], branch []],
  branch [skip 7, skip 7, branch [skip 383, skip 416, skip 416], branch [skip 383, skip 383, skip 416], branch
  [skip 383, skip 383, skip 416], skip 383, skip 383, skip 416, skip 416, branch []], branch [skip 7, skip 7,
  skip 7, branch [skip 383, skip 383, color 0x3819413d81b04], branch [skip 383, skip 383, skip 416], skip 383,
  skip 383, skip 416, branch [], branch []], branch [skip 7, skip 7, skip 7, skip 7, branch [skip 383, skip
  383, skip 383], skip 383, skip 383, skip 383, skip 416, branch []], branch [skip 7, skip 7, skip 7, skip 7,
  skip 7, skip 383, skip 383, skip 383, skip 416, branch []], skip 7, skip 7, skip 7, skip 7, skip 7, skip 7,
  skip 383, skip 383, skip 383, skip 416, branch [], branch [], skip 7], branch [skip 32, branch [skip 32, skip
  32, branch [color 0x2bdb423129800, color 0x234d8a0299583, skip 7, skip 7, skip 383, skip 7], branch [color
  0x2b190bcad8203, color 0x501a0c8a53d82, color 0x3adcc3312a000, skip 383, skip 383, skip 383], branch [skip 7,
  color 0x501a348a53d82, color 0x1843996304384, skip 383, skip 383, color 0x49da3481d3d82], branch [skip 7,
  skip 7, color 0x305a34c9d3d82, skip 383, skip 383], branch [skip 7, skip 7, skip 7, skip 383, skip 383], skip
  7, skip 7, skip 7, skip 7, skip 383, skip 383, skip 383, skip 7], skip 32, skip 32, branch [branch [color
  0x2c310bca98203, color 0x12bcc23129800, skip 32, skip 383, skip 32, skip 383], branch [skip 7, color
  0x21d52520d901, skip 32, skip 383, skip 32, color 0x3b05196303c04], branch [skip 7, skip 7, color
  0x4183995b04384, skip 383, skip 383], skip 32, skip 7, skip 7, skip 7, skip 7, skip 383, skip 32, skip 383,
  skip 7], branch [branch [color 0x2b4d8bc819203, color 0x3a848a3129800, color 0x3284a3492b800, skip 383, skip
  383, skip 383], branch [skip 7, color 0x2843996304384, color 0x4063995b04384, skip 383, skip 383, color
  0x4063996304384], branch [skip 7, skip 7, color 0x3c5415b01b84, skip 383, skip 383], branch [skip 7, skip 7,
  skip 7, skip 383, skip 383], skip 7, skip 7, skip 7, skip 7, skip 383, skip 383, skip 383, skip 7], branch
  [branch [skip 383, skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383], branch [skip 383,
  skip 383, skip 383], branch [skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383], skip 383,
  skip 383, skip 383, skip 383, skip 383], branch [skip 7, branch [skip 383, skip 383, skip 383], branch [skip
  383, skip 383, skip 383], branch [skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383], skip
  383, skip 383, skip 383, skip 383, branch []], branch [skip 7, skip 7, branch [skip 383, skip 383], branch
  [skip 383, skip 383], branch [skip 383, skip 383], skip 383, skip 383, skip 383, skip 383], branch [skip 7,
  skip 7, skip 7, branch [skip 383, skip 383], branch [skip 383, skip 383], skip 383, skip 383, skip 383, skip
  383], branch [skip 7, skip 7, skip 7, skip 7, branch [skip 383, skip 383], skip 383, skip 383, skip 383, skip
  383], branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 383, skip 383, skip 383, skip 383], skip 7, skip
  7, skip 7, skip 7, skip 7, skip 7, skip 383, skip 383, skip 383, skip 383, skip 383, skip 7], branch [skip
  32, skip 32, branch [skip 32, skip 32, branch [color 0x2bb5c23129800, color 0x3c053100a9c04, skip 7, skip 7,
  skip 383, skip 7], branch [color 0x2c214bc898203, color 0x35ac24931800, color 0x3b5ac22931800, skip 383, skip
  383, skip 383], branch [skip 7, color 0x501bb49a51582, color 0x2a1c8a04e1583, skip 383, skip 383, color
  0x20190a42c8583], branch [skip 7, skip 7, color 0x2b194a20c8583, skip 383, skip 383], branch [skip 7, skip 7,
  skip 7, skip 383, skip 383], skip 7, skip 7, skip 7, skip 7, skip 383, skip 383, skip 383, skip 7], skip 32,
  skip 32, branch [branch [color 0x2b414bc898203, color 0x12bdc23129800, skip 32, skip 383, skip 32, skip 383],
  branch [skip 7, color 0x405d316081b84, skip 32, skip 383, skip 32, color 0x385b196084304], branch [skip 7,
  skip 7, color 0x1c5315881b84, skip 383, skip 383], skip 32, skip 7, skip 7, skip 7, skip 7, skip 383, skip
  32, skip 383, skip 7], branch [branch [color 0x2c494bc898203, color 0x3a85c23129800, color 0x3c02a33151800,
  skip 383, skip 383, skip 383], branch [skip 7, color 0x40651b6301384, color 0x200ad2a9b2605, skip 383, skip
  383, color 0x4063416301b84], branch [skip 7, skip 7, color 0x5e5316401b84, skip 383, skip 383], branch [skip
  7, skip 7, skip 7, skip 383, skip 383], skip 7, skip 7, skip 7, skip 7, skip 383, skip 383, skip 383, skip
  7], branch [branch [skip 383, skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383], branch
  [skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383],
  skip 383, skip 383, skip 383, skip 383, skip 383], branch [skip 7, branch [skip 383, skip 383, skip 383],
  branch [skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383], branch [skip 383, skip 383,
  skip 383], skip 383, skip 383, skip 383, skip 383, branch []], branch [skip 7, skip 7, branch [skip 383, skip
  383], branch [skip 383, skip 383], branch [skip 383, skip 383], skip 383, skip 383, skip 383, skip 383],
  branch [skip 7, skip 7, skip 7, branch [skip 383, skip 383], branch [skip 383, skip 383], skip 383, skip 383,
  skip 383, skip 383], branch [skip 7, skip 7, skip 7, skip 7, branch [skip 383, skip 383], skip 383, skip 383,
  skip 383, skip 383], branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 383, skip 383, skip 383, skip 383],
  skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 383, skip 383, skip 383, skip 383, skip 383, skip 7],
  skip 32, skip 32, branch [skip 32, skip 32, skip 32, skip 32, branch [branch [color 0x2c648bca98203, color
  0x13648a2298583, skip 32, skip 383, skip 32, skip 383], branch [skip 7, color 0x5241b49a53d82, skip 32, skip
  383, skip 32, color 0x4a41b48253d82], branch [skip 7, skip 7, color 0x55c1b48a53d82, skip 383, skip 383],
  skip 32, skip 7, skip 7, skip 7, skip 7, skip 383, skip 32, skip 383, skip 7], branch [branch [skip 383, skip
  32, skip 383, skip 32], branch [skip 383, skip 383, skip 383], skip 32, branch [skip 383, skip 383, skip
  383], skip 32, skip 383, skip 32, skip 383, skip 32, skip 383], branch [skip 7, branch [skip 383, skip 383,
  skip 383], skip 32, branch [skip 383, skip 383, skip 383], skip 32, skip 383, skip 32, skip 383, skip 32,
  branch []], branch [skip 7, skip 7, branch [skip 383, skip 40], branch [skip 383, skip 383], branch [skip
  383, skip 383], skip 383, skip 383, skip 383, skip 383], skip 32, branch [skip 7, skip 7, skip 7, skip 7,
  branch [skip 383, skip 40], skip 383, skip 383, skip 383, skip 383], skip 32, skip 7, skip 7, skip 7, skip 7,
  skip 7, skip 7, skip 383, skip 32, skip 383, skip 32, skip 383, skip 7], branch [skip 32, skip 32, skip 32,
  skip 32, branch [branch [color 0x2c498bcac0203, color 0x3a8343312a000, skip 32, skip 383, skip 32, skip 383],
  branch [skip 7, color 0x43e019032d404, skip 32, skip 383, skip 32, color 0x13b0410629b04], branch [skip 7,
  skip 7, color 0x3dc6192b04384, skip 383, skip 383], skip 32, skip 7, skip 7, skip 7, skip 7, skip 383, skip
  32, skip 383, skip 7], branch [branch [skip 383, skip 383, skip 383, skip 383], branch [skip 383, skip 383,
  skip 383], branch [skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383], branch [skip 383,
  skip 383, skip 383], skip 383, skip 383, skip 383, skip 383, skip 383], branch [skip 7, branch [skip 383,
  skip 383, skip 383], branch [skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383], branch
  [skip 383, skip 383, skip 383], skip 383, skip 383, skip 383, skip 383, branch []], branch [skip 7, skip 7,
  branch [skip 383, skip 383], branch [skip 383, skip 383], branch [skip 383, skip 383], skip 383, skip 383,
  skip 383, skip 383], branch [skip 7, skip 7, skip 7, branch [skip 383, skip 383], branch [skip 383, skip
  383], skip 383, skip 383, skip 383, skip 383], branch [skip 7, skip 7, skip 7, skip 7, branch [skip 383, skip
  383], skip 383, skip 383, skip 383, skip 383], branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 383, skip
  383, skip 383, skip 383], skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 383, skip 383, skip 383, skip
  383, skip 383, skip 7], skip 32, skip 32, skip 32, skip 32, skip 32, branch [branch [branch [skip 383, skip
  32, skip 383, skip 32], branch [skip 383, skip 383, skip 383], skip 32, branch [skip 383, skip 383, skip
  383], skip 32, skip 383, skip 32, skip 383, skip 32, skip 383], branch [skip 7, branch [skip 383, skip 383,
  skip 383], skip 32, branch [skip 383, skip 383, skip 383], skip 32, skip 383, skip 32, skip 383, skip 32,
  branch []], branch [skip 7, skip 7, branch [skip 383, skip 40], branch [skip 383, skip 383], branch [skip
  383, skip 383], skip 383, skip 383, skip 383, skip 383], skip 32, branch [skip 7, skip 7, skip 7, skip 7,
  branch [skip 383, skip 40], skip 383, skip 383, skip 383, skip 383], skip 32, skip 7, skip 7, skip 7, skip 7,
  skip 7, skip 7, skip 383, skip 32, skip 383, skip 32, skip 383, skip 7], branch [branch [skip 383, skip 32,
  skip 383, skip 383, skip 32, skip 32], branch [skip 383, skip 383, skip 383, skip 383, skip 383], skip 32,
  branch [skip 383, skip 383, skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383, skip 383,
  skip 383], skip 32, skip 32, skip 383, skip 32, skip 383, skip 383, skip 32, skip 32, skip 383], branch [skip
  7, branch [skip 383, skip 383, skip 383, skip 383, skip 383], skip 32, branch [skip 383, skip 383, skip 383,
  skip 383, skip 383], branch [skip 383, skip 383, skip 383, skip 383, skip 383], skip 32, skip 32, skip 383,
  skip 32, skip 383, skip 383, skip 32, skip 32, branch []], branch [skip 7, skip 7, branch [skip 383, skip
  383, skip 40, skip 40], branch [skip 383, skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip
  383, skip 383], branch [skip 383, skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383, skip
  383], skip 383, skip 383, skip 383, skip 383, skip 383, skip 383], skip 32, branch [skip 7, skip 7, skip 7,
  skip 7, branch [skip 383, skip 383, skip 383, skip 383], branch [skip 383, skip 40, skip 383, skip 40],
  branch [skip 383, skip 383, skip 383, skip 383], skip 383, skip 383, skip 383, skip 383, skip 383, skip 383],
  branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 40, branch [skip 383, skip 40, skip 383, skip 40], skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383], skip 32, skip 32, skip 7, skip 7, skip 7, skip 7,
  skip 7, skip 7, skip 7, skip 7, skip 383, skip 32, skip 383, skip 383, skip 32, skip 32, skip 383, skip 7]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 35000000 in
private def checked42_146 := need_of_tree (42,146) tree42_146 (by decide +kernel)

private def part42_52_0 (α : Type) (skip color : Nat → α) (branch : List α → α) : α :=
  branch [branch [branch [color 0xb9932312b800, color 0x1329ba312c000, color 0x23192a315b800, skip 7, skip 7,
  color 0x23293a3129800, color 0x33992a315b800, color 0x309db93b2d404, skip 7], branch [skip 3, skip 15, color
  0x40193b312a000, skip 7, skip 7, color 0x502931b12a000, color 0x30193b312a000, color 0x28518c9d30105, skip
  7], skip 3, skip 3, skip 15, skip 15, branch [skip 7, skip 7, color 0x3b193aa932000, color 0x51a131b15a800,
  color 0x59a93b3129800, color 0x3b0dd13d09b04, skip 15], skip 3, skip 7, skip 7, skip 7, skip 3, branch [],
  branch [], branch [], skip 3, skip 15, skip 7], branch [branch [color 0x3b1323129800, color 0xdb1323129800,
  color 0x43393b3129800, skip 7, skip 7, color 0x1db1323129800, color 0x35b93b3129800, color 0x959d13c05b04,
  skip 7], branch [skip 3, skip 15, color 0x23b132312b800, skip 7, skip 7, color 0x21812a2290583, color
  0x11852a2290583, color 0x30d9d13b05c04, skip 7], skip 3, skip 3, skip 15, skip 15, branch [skip 7, skip 7,
  color 0x2b393b492a000, color 0x11b2b3b129800, color 0x350dd13b01c04, color 0x3b0dd13d01b04, skip 15], skip 3,
  skip 7, skip 7, skip 7, skip 3, branch [], branch [], branch [], skip 3, skip 15, skip 7], branch [branch
  [color 0xb1233129800, color 0x28b1233151800, color 0x40b13b3129800, skip 7, skip 7, color 0x50b11b312a000,
  color 0x30d13b3129800, color 0x300d313b01c04, skip 7], branch [skip 3, skip 15, color 0x59c92a2290583, skip
  7, skip 7, color 0x53b1d13b05c04, color 0x1321e11d28085, skip 7], skip 3, skip 3, skip 15, skip 15, branch
  [skip 7, skip 7, color 0x28d9811d2a085, color 0x59d132312b980, color 0x3d35d13b01c04, skip 15], skip 3, skip
  7, skip 7, skip 7, skip 3, branch [], branch [], skip 3, skip 15, skip 7], branch [branch [color
  0xbb1323159800, color 0x1409bb312a000, skip 7, skip 7, color 0x518931b15a000, color 0x59893b312a000, color
  0x39893b315a000, skip 7], branch [color 0x389233159800, color 0x100abb312a000, skip 7, skip 7, color
  0x1009b2315b800, color 0x20093b312a000, color 0x38093b315a000, skip 7], branch [color 0x91bb33aa000, color
  0x40b132312b800, skip 7, skip 7, color 0x10b2b43129800, color 0x5092b1b3aa000, color 0x38c13b312a000, skip
  7], branch [color 0x100b3a4931800, color 0x18093b3129800, color 0x38093c2931800, color 0x1809323159800, color
  0x58093b3129800, color 0x30093b3159800, color 0x48093c4131800], branch [skip 7, color 0x340932492b800, color
  0x3c093a2934000, color 0x10b1b2315b800, color 0x20b132312b800, color 0x3093b433da000, color 0x54893c4132000],
  branch [skip 7, skip 7, color 0x390abb312a000, color 0x1289bb315a000, color 0x510ab1b12a000, color
  0x310abb312a000, color 0x4b093b412a000], branch [skip 7, skip 7, skip 7, color 0x1409bb315a000, color
  0x520931b15a000, color 0x5c093b312a000, color 0x54093c4932000], skip 7, skip 7, skip 7, skip 7, branch [],
  branch [], branch [], branch [], branch [], skip 7], branch [skip 3, branch [skip 15, color 0x2e58a36092806,
  skip 7, skip 7, color 0x1b15413c01b04, color 0x3415d13b09c04, skip 7], branch [skip 15, color 0x358a360c2806,
  skip 7, skip 7, color 0x50d932312b980, color 0x50cd86342a06, skip 7], skip 15, branch [skip 7, color
  0x195d13b09c04, color 0x4195d13b09c04, color 0x58b13b3129a00, color 0x3995413c09b04, color 0x4195413c09b04],
  branch [skip 7, skip 7, color 0x2d8a660c2806, color 0x515ab2312b980, color 0x2d8ca66242806, color
  0x42dca66240806], branch [skip 7, skip 7, skip 7, color 0x525932315b980, color 0x5c313b3129a00, color
  0x1358900a36501], skip 7, skip 7, skip 7, skip 7, branch [], branch [], branch [], branch [], skip 7], branch
  [skip 3, skip 3, branch [skip 15, skip 15, skip 7, skip 7, color 0x26192a2290583, color 0x10b1e11c58085, skip
  7], skip 15, skip 15, branch [skip 7, skip 7, color 0x28992a2490583, color 0x20992a2290583, color
  0x109d2a2290583, color 0x1509900cb6501], branch [skip 7, skip 7, skip 7, color 0x25cd2a2298583, color
  0x1dc92a2290583, color 0x1309900cb6501], skip 7, skip 7, skip 7, skip 7, branch [], branch [], branch [],
  branch [], skip 7], branch [skip 3, skip 3, skip 3, skip 15, skip 15, skip 15, branch [skip 7, skip 7, skip
  7, color 0x1a83091d30605, color 0x523132312b980, color 0x1365d13901b04], skip 7, skip 7, skip 7, skip 7,
  branch [], branch [], branch [], branch [], skip 7], skip 3, skip 3, skip 3, skip 3, skip 15, skip 15, skip
  15, skip 15, branch [skip 7, skip 7, skip 7, skip 7, branch [color 0x4bb1bb29da100, color 0x4bb13a2934180,
  color 0x5ab13b492c200], branch [], branch [], branch [], branch [], skip 15], skip 3, skip 7, skip 7, skip 7,
  skip 7, skip 7, skip 3, branch [], branch [], branch [], branch [], skip 3, skip 15, skip 7]

private def tree42_52 (α : Type) (skip color : Nat → α) (branch : List α → α) : α :=
  branch [(part42_52_0 α skip color branch), skip 768, branch [branch [branch [color 0x40bbb3129800, color
  0x458b32312b800, skip 7, skip 7, color 0x118bbb312a000, color 0x538b31b12a000, color 0x3c0b33b12a000, skip
  7], branch [color 0x418bbb312a000, color 0x2b8b323139800, skip 7, skip 7, color 0x9b3bb312a000, color
  0x518b31b12a000, color 0x398b33b12a000, skip 7], branch [color 0x400bbb312a000, color 0x38b323129800, skip 7,
  skip 7, color 0x83b32312b800, color 0x4c18d13b01c04, color 0x380b32312b800, skip 7], branch [color
  0x4c0b33b129800, color 0x4c0b31312a000, color 0x2c0bbb312a000, color 0x140b33b129800, color 0x540b31b12a000,
  color 0x340bbb312a000, color 0x4c0b33b12a000], branch [skip 7, color 0x480b323129800, color 0x280bbb3129800,
  color 0x598d13b01c04, color 0x500b31b12a000, color 0x300bbb3129800, color 0x400b33b129800], branch [skip 7,
  skip 7, color 0x2c0b32312b800, color 0x318d13b01c04, color 0x4b18d13b01c04, color 0x340bb2312b800, color
  0x548b3a412b000], branch [skip 7, skip 7, skip 7, color 0xc33bb312a000, color 0x4b18d13901b04, color
  0x520b31b12a000, color 0x4c0bbb312a000], skip 7, skip 7, skip 7, skip 7, branch [], branch [], branch [],
  branch [], branch [], skip 7], branch [skip 3, branch [skip 15, color 0x2c3b323139800, skip 7, skip 7, color
  0x51bb31b12a000, color 0x39d333b12a000, skip 7], branch [skip 15, color 0x403b323129800, skip 7, skip 7,
  color 0x103b323129800, color 0x385332312b800, skip 7], skip 15, branch [skip 7, color 0x45c8d13b01c04, color
  0x2813bb33a9800, color 0x1853323129800, color 0x3053bb3129800, color 0x405333b129800], branch [skip 7, skip
  7, color 0x2c3b3a492b000, color 0x12d3323139800, color 0x3453b2312b800, color 0x4c5332312b800], branch [skip
  7, skip 7, skip 7, color 0x1453bb3129800, color 0x523b31b12a000, color 0x4c53bb312a000], skip 7, skip 7, skip
  7, skip 7, branch [], branch [], branch [], branch [], skip 7], branch [skip 3, skip 3, branch [skip 15, skip
  15, skip 7, skip 7, color 0x1e502ca290583, color 0x385b323129800, skip 7], skip 15, skip 15, branch [skip 7,
  skip 7, color 0x2c3b323129800, color 0x1c502ca290583, color 0x345bb23129800, color 0x4c5b323129800], branch
  [skip 7, skip 7, skip 7, color 0x1cd02ca290583, color 0x1a3b323129800, color 0x4c33bb3129800], skip 7, skip
  7, skip 7, skip 7, branch [], branch [], branch [], branch [], skip 7], branch [skip 3, skip 3, skip 3, skip
  15, skip 15, skip 15, branch [skip 7, skip 7, skip 7, color 0x4d982a2290583, color 0x24982a2290583, color
  0x423b32312b800], skip 7, skip 7, skip 7, skip 7, branch [], branch [], branch [], branch [], skip 7], skip
  3, skip 3, skip 3, skip 3, skip 15, skip 15, skip 15, skip 15, branch [skip 7, skip 7, skip 7, skip 7, branch
  [color 0x1a902ca490583, color 0x4a9bbb3129800, color 0x4ab3a1c92b000], branch [], branch [], branch [],
  branch [], skip 15], skip 3, skip 7, skip 7, skip 7, skip 7, skip 7, skip 3, branch [], branch [], branch [],
  branch [], skip 3, skip 15, skip 7], skip 768, branch [branch [branch [color 0x18b343129800, color
  0x290b3233cc000, skip 7, skip 7, color 0x118b343129800, color 0x510b31b3aa000, color 0x390b3433aa000, skip
  7], branch [color 0x598b34312a000, color 0x29933233cc000, skip 7, skip 7, color 0x519331b3aa000, color
  0x39933433aa000, skip 7], branch [color 0x580b32312b800, color 0x40133233a9800, skip 7, skip 7, color
  0x4c03d13b01c04, color 0x38133233ac000, skip 7], branch [color 0xdc4bb3129800, color 0x158b32312b800, color
  0x2d8cbb312a000, color 0x158b343129800, color 0x558b21b12b800, color 0x5303d10309c04, color 0x530cbb412a000],
  branch [skip 7, color 0x4843213129800, color 0x2814bb33a9800, color 0x504321b12b800, color 0x2528880535e01,
  color 0x5044bb3129800], branch [skip 7, skip 7, color 0x2c133233ac000, color 0x12c3323149800, color
  0x5303993b05404, color 0x4ac332314b800], branch [skip 7, skip 7, skip 7, color 0x4b03d13901b04, color
  0x521331b3aa000, color 0x5434b4312a000], skip 7, skip 7, skip 7, skip 7, branch [], branch [], branch [],
  branch [], skip 7], branch [skip 3, branch [skip 15, color 0x9a611930085, skip 7, skip 7, color
  0x518b32312b980, color 0x301bd13b01c04, skip 7], branch [skip 15, color 0x5c1bd13b01c04, skip 7, skip 7,
  color 0x4c1bd13b01c04, color 0x341bd13b01c04, skip 7], skip 15, branch [skip 7, color 0x1229c334d8203, color
  0x3d9d516301c04, color 0x540b32312b980, color 0x250d900530e01, color 0x159d513b01c04], branch [skip 7, skip
  7, color 0x281a611d30085, color 0x4b1d513b01c04, color 0x531bd13b01c04, color 0x4a945c498203], branch [skip
  7, skip 7, skip 7, color 0x4b1bd13901b04, color 0x520b32312b980, color 0x131bd13901b04], skip 7, skip 7, skip
  7, skip 7, branch [], branch [], branch [], branch [], skip 7], branch [skip 3, skip 3, branch [skip 15, skip
  15, skip 7, skip 7, color 0x3413d13b01c04, skip 7], skip 15, skip 15, branch [skip 7, skip 7, color
  0x4193d13b01c04, color 0x5193c13c01b04, color 0x4e420401d3d82], branch [skip 7, skip 7, skip 7, color
  0x523b32312c180, color 0x49420401d3d82], skip 7, skip 7, skip 7, skip 7, branch [], branch [], branch [],
  skip 7], branch [skip 3, skip 3, skip 3, skip 15, skip 15, skip 15, branch [skip 7, skip 7, skip 7, color
  0x249daa2290583, color 0x5c92dc298203], skip 7, skip 7, skip 7, skip 7, branch [], branch [], branch [], skip
  7], skip 3, skip 3, skip 3, skip 3, skip 15, skip 15, skip 15, skip 15, branch [skip 7, skip 7, skip 7, skip
  7, branch [color 0x4bb5516185b04, color 0x53b4ba2934180], branch [], branch [], branch [], skip 15], skip 3,
  skip 7, skip 7, skip 7, skip 7, skip 7, skip 3, branch [], branch [], branch [], skip 3, skip 15, skip 7],
  skip 768, branch [branch [branch [color 0xb193c4bb1800, color 0x1338a44933800, color 0x3410bb4baa000, color
  0x1418bb3159800, color 0x5410b1b3da000, color 0x5c10bb33aa000, color 0x4b50bc4132000], skip 772, branch [skip
  7, skip 7, color 0x3438a3492b800, color 0xc3b32315b800, skip 772, color 0x2438a3312b800, color
  0x48d33c4132000], branch [skip 7, skip 7, skip 7, color 0x9543b312a000, skip 772, color 0x52b8a1b15b800,
  color 0x4b50bb412a000], skip 7, skip 7, skip 7, skip 7, branch [], skip 772, branch [], branch [], branch [],
  skip 7], branch [branch [color 0xb593c4bb1800, color 0x3b40a14933800, color 0x35b8bb492a000, color
  0x15b8bb3159800, color 0x55b8b1b15a000, color 0x185950b881304, color 0x4b38bc4132000], branch [skip 7, color
  0x3843214931800, color 0x18413b33a9800, color 0x183b323159800, color 0x58193b33aa000, color 0x483b3c4131800],
  branch [skip 7, skip 7, color 0x34593a4bab000, color 0x143b323159800, color 0x5a93343423800, color
  0x54bb3c4132000], branch [skip 7, skip 7, skip 7, color 0x12bc3b3159800, color 0x513b31b12a000, color
  0x4b413b43aa000], skip 7, skip 7, skip 7, skip 7, branch [], branch [], branch [], branch [], skip 7], branch
  [branch [color 0x340bc4931800, color 0x3b40a44931800, color 0x1dc0bb3129800, color 0xd993b33da000, color
  0x1db8a33159800, color 0x1858d13809b04, color 0x4b40bc4131800], branch [skip 7, color 0x3c1b214933800, color
  0x34193b4baa000, color 0x541931b3da000, color 0x5c193b33aa000, color 0x4b413c43b1800], branch [skip 7, skip
  7, color 0x1c3b323129800, color 0x4358983809304, color 0x241b32312b800, color 0x54c33a4131800], branch [skip
  7, skip 7, skip 7, color 0x4de2a1e242806, color 0x1abb323159800, color 0x4b1c3b412a000], skip 7, skip 7, skip
  7, skip 7, branch [], branch [], branch [], branch [], skip 7], branch [branch [skip 784, skip 784, color
  0x3580b2492b800, color 0xd813b33da000, color 0x4b40d10309c04, color 0x2580bb312a000, color 0x4b00bc4132000],
  branch [skip 7, color 0x34013a4bb1800, color 0x34013b4baa000, color 0x1403323159800, color 0x24013b33aa000,
  color 0x4b013c43b2000], branch [skip 7, skip 7, color 0x1c03323129800, color 0x2b09649ab0085, color
  0x203b323129800, color 0x54833a4131800], branch [skip 7, skip 7, skip 7, color 0x2e1b0c9ab0105, color
  0xe5b1a9a88105, color 0x4a833c4132000], skip 7, skip 7, skip 7, skip 7, branch [], branch [], branch [],
  branch [], skip 7], branch [branch [skip 784, skip 784, skip 784, color 0x1860aca290583, color
  0xadb029a8a105, color 0x558b31b12a000, color 0x4b0c3b412a000], branch [skip 7, color 0x55c0840a53d82, color
  0x1364c2a898203, color 0x2364c2a090583, color 0x1b64c2a090583, color 0x364c2a890203], branch [skip 7, skip 7,
  color 0x530ae11d30085, color 0x2b090c9ab0605, color 0x18d2da010e501, color 0x2b090a9ab0605], branch [skip 7,
  skip 7, skip 7, color 0x290b0c9ab0105, color 0x610b0a9ab0105, color 0x290b0a9ab0105], skip 7, skip 7, skip 7,
  skip 7, branch [], branch [], branch [], branch [], skip 7], branch [skip 784, skip 784, skip 784, skip 784,
  branch [color 0xbdb3c2932000, skip 784, color 0x4bb0a1a933800, color 0x5ab0bb492a000], branch [], skip 784,
  branch [], branch [], branch [], skip 784], branch [skip 7, branch [color 0x4b4139cc32000, color
  0x5cc13b3429800, color 0x34c13b33d9800], branch [color 0x1543214931800, color 0x24c331312a000, color
  0x34c13b33da000], branch [color 0x49c13b3429000, color 0x4b4131cc2a000, color 0x1534c2a890203], branch [color
  0x4bb13c2c31000, color 0x4bc321a933800, color 0x5ac13b33aa000], branch [], branch [], branch [], branch [],
  branch []], branch [skip 7, skip 7, branch [color 0x1aa4c33098203, color 0x2483323129800, color
  0x35043a4931800], branch [color 0x211aaca098583, color 0x498331b12a000, color 0x31843b3129800], branch [color
  0x42b10c9d30285, color 0x4b8321a933800, color 0x5a843b3129800], branch [], branch [], branch [], branch [],
  branch []], branch [skip 7, skip 7, skip 7, branch [color 0x1942acd098203, color 0x49c3323129800, color
  0x3818d13b09c04], branch [color 0x43b0986189304, color 0x4bc33a2931800, color 0x22c332312b800], branch [],
  branch [], branch [], branch [], branch []], branch [skip 7, skip 7, skip 7, skip 7, branch [color
  0x4842a1e25a806, color 0x4ab43b4929800, color 0x4bab21c933800], branch [], branch [], branch [], branch [],
  branch []], branch [skip 7, skip 7, skip 7, skip 7, skip 7, branch [], branch [], branch [], branch [],
  branch []], skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, branch [], branch [], branch [], branch [],
  branch [], branch [], skip 7], skip 768, branch [skip 3, skip 3, branch [skip 15, skip 15, branch [skip 7,
  skip 7, color 0x14a9c65498203, color 0x5c1bbb312c200, color 0x4a9c64498203], branch [skip 7, skip 7, skip 7,
  color 0x511b32312b980, color 0x4b5c0284d3d82], skip 7, skip 7, skip 7, skip 7, branch [], branch [], branch
  [], skip 7], branch [skip 15, skip 15, branch [skip 7, skip 7, color 0x5c4d13b09c04, color 0x5c3d033129a00,
  color 0x229c64498203], branch [skip 7, skip 7, skip 7, color 0x1e290e29b0105, color 0x1461d13b05c04], skip 7,
  skip 7, skip 7, skip 7, branch [], branch [], branch [], skip 7], branch [skip 15, skip 15, branch [skip 7,
  skip 7, skip 784, color 0x2309e11d30085, color 0x261ae4290203], branch [skip 7, skip 7, skip 7, color
  0x24e1ae2290583, color 0x4e1ae4290203], skip 7, skip 7, skip 7, skip 7, branch [], branch [], branch [], skip
  7], skip 15, skip 15, branch [skip 7, skip 7, skip 784, skip 784, branch [color 0x53cb3a2934180, color
  0x5ac3bb3129a00], branch [], branch [], branch [], skip 784], branch [skip 7, skip 7, skip 7, branch [color
  0x5949ae5298203, color 0x1549ae2290583], branch [color 0x22c9ae2498583, color 0x5ac3bb312c200], branch [],
  branch [], branch [], branch []], branch [skip 7, skip 7, skip 7, skip 7, branch [color 0x4a953b33a9900,
  color 0x4a9332312b980], branch [], branch [], branch [], branch []], branch [skip 7, skip 7, skip 7, skip 7,
  skip 7, branch [], branch [], branch [], branch []], skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, branch
  [], branch [], branch [], branch [], branch [], skip 7], skip 768, branch [skip 3, skip 3, skip 3, skip 3,
  branch [skip 15, skip 15, skip 15, skip 15, skip 7, skip 7, skip 7, skip 7, branch [], skip 768, branch [],
  skip 7], skip 15, skip 15, skip 15, skip 15, branch [skip 7, skip 7, skip 7, skip 7, branch [color
  0x3c1546181304, skip 768], branch [], skip 768, branch [], branch []], branch [skip 7, skip 7, skip 7, skip
  7, skip 7, branch [], skip 768, branch [], branch []], skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, branch
  [], skip 768, branch [], branch [], branch [], skip 7], branch [skip 3, skip 3, skip 3, skip 3, skip 3, skip
  15, skip 15, skip 15, skip 15, skip 15, branch [skip 7, skip 7, skip 7, skip 7, skip 7, branch [], skip 768,
  branch [], branch []], skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, branch [], skip 768, branch [], branch
  [], branch [], skip 7], skip 3, skip 3, skip 3, skip 3, skip 3, skip 3, skip 15, skip 15, skip 15, skip 15,
  skip 15, skip 15, branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, branch [branch [], skip 768, branch
  [], branch []], branch [], skip 768, branch [], branch [], branch [], skip 15], skip 3, skip 7, skip 7, skip
  7, skip 7, skip 7, skip 7, skip 7, skip 3, branch [], skip 768, branch [], branch [], branch [], skip 3, skip
  15, skip 7]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 35000000 in
private def checked42_52 := need_of_tree (42,52) tree42_52 (by decide +kernel)

private def part168_592_0 (α : Type) (skip color : Nat → α) (branch : List α → α) : α :=
  branch [branch [branch [color 0x31905312a000, color 0xb1905312a000, color 0x431905312a000, color
  0x132185312b800, color 0x2b1905312a000, color 0x5b1905312a000, color 0x5303aab481582, color 0x4063aab4d1582,
  color 0x4b1905312a000], branch [color 0x1e430a1298203, color 0x1821354929800, color 0x3019324953800, color
  0x6183aab489582, color 0x18230a2298583, color 0x60230a2298583, color 0x501935495a000], branch [skip 786,
  color 0xb03aab451582, color 0x10a1b5492b800, color 0x309935492a000, color 0x1b042ab451382, color
  0x1303aab451582, color 0x4303aab451582, color 0x509935492a000], skip 786, branch [skip 786, skip 786, color
  0x3083aacbb1582, color 0x1883aab4b9582, skip 786, color 0x3d59b13b2cc04, skip 786], branch [skip 786, skip
  786, color 0x341935215b800, color 0x1a0392b4bd582, color 0x541925312b800, color 0x4a30a2298583, color
  0x541935495a000], skip 786, skip 786, skip 786, branch [color 0x1ba1352959800, skip 786, color
  0x2a30a2498583, skip 786], branch [], skip 786, branch [], branch [], skip 786, skip 786], branch [branch
  [color 0x15e253020cd01, color 0x11842ab493d82, color 0x35e4d3048a501, color 0x3c842ab193d82, skip 1631, color
  0x25e4e3048a501, color 0x1de4cb048a501, color 0x15e4e3048a501], skip 863, branch [color 0xd842ab493d82, color
  0x30625084a6501, color 0x5b2609a2e0583, skip 1631, color 0x15842ab493d82, color 0x18624b048e501, color
  0x4b42acb13d82], skip 863, branch [color 0x4b842a8c93d82, skip 863, color 0x48b3aabb14d82, skip 383, skip
  863, color 0x18b42ab493d82, color 0x13e3608cb0501], branch [color 0x49042a8b13d82, skip 863, color
  0x28db4a5c98203, skip 383, skip 863, color 0x12342ab493d82, color 0x1032608b48501], branch [skip 1631, color
  0x14842a8c93d82, color 0x1c842a8b13d82, color 0x48842ab493d82], skip 863, branch [skip 383, skip 863, color
  0x1e342acb13d82, color 0x1b64c8e4b0501], branch [skip 383, skip 863, color 0x13b42acb13d82, color
  0x4bb42ab493d82], skip 383, skip 863, branch [], branch [], branch [], branch []], branch [branch [color
  0xb842ab4d1582, color 0x1303aab4d1582, skip 882, color 0x3b042acb51582, color 0x13842ab4d1582, color
  0x1b03aab4d1582, skip 882, skip 882], branch [color 0x3503aab4c1582, color 0x4e230ba298583, color
  0x3294d084a6501, color 0x2e230ba498583, skip 383, color 0x53c9b13b0d404, color 0x1a5b0ba298583, color
  0x2a30bc498203], branch [color 0x1b21053129800, color 0x5b21053129800, color 0x4321053129800, color
  0x2c5a09a2e0583, color 0x2b21053129800, skip 383, skip 383, skip 383], branch [color 0x18db0a1298203, color
  0x10ab0a2298583, color 0x58ab0a2298583, skip 383, skip 383, color 0x60db0a2298583, color 0x4b03aa84b1582],
  branch [color 0x6495508564a01, color 0xb042ab4c1582, color 0x4303aab4c1582, color 0x4b042ab451582, skip 383,
  skip 383, skip 383], branch [color 0x3615508564a01, color 0x58ab4a02e1a03, color 0x28db4a04e1a03, skip 383,
  skip 383, skip 383, color 0x4983aa84b1582], branch [color 0x49ab0a1298203, color 0x31419d49aa000, color
  0x30842acbb1582, skip 383, skip 383, skip 383], branch [color 0x2da30e4a98203, color 0x204b50b4e0501, color
  0x24ab0e5a98203, skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383, skip 383], branch [skip
  383, skip 383, skip 383], branch [skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383], skip
  383, skip 383, skip 383, skip 383, skip 383], branch [branch [color 0x4d82508264d01, color 0xd91c5312a000,
  color 0x558664830a501, color 0x55835084e2501, color 0x5c8250824e501, skip 383, color 0x6582508264d01, color
  0x4d865084e2501, color 0x15835084e2501], branch [skip 882, color 0xdb3aab4d1582, color 0x34bc2acb51582, color
  0x28e3322498583, skip 383, color 0x15b3aab4d1582, color 0x648b322298583, color 0x4b3aacb51582], branch [color
  0x39b42ab0d1582, color 0x9cbaac8b1582, color 0x3204d66488501, skip 383, color 0x11b3aab0d1582, color
  0x381245312b800, color 0x49b3aab0d1002], skip 882, branch [skip 882, skip 882, color 0x30cbaacbb1582, skip
  383, skip 383, color 0x50b3aab4d1582, skip 882], branch [skip 882, skip 882, color 0x3062566488501, skip 383,
  skip 383, color 0x1233aab4d1582, color 0x1062508b48501], skip 882, skip 882, skip 882, branch [skip 383, skip
  383, color 0x13b42acb51582, skip 882], skip 383, skip 383, branch [], branch [], skip 882, skip 882], branch
  [branch [color 0x5b3aab4e1582, color 0x232e0bb498203, color 0x302a5084a6501, skip 383, skip 383, color
  0x1ca30ba298583, color 0x4db3aa84b1582], branch [color 0x9b3aac8b1582, color 0x51b3aac8b1582, skip 383, skip
  383, color 0x18630a2298583, color 0x49b3aa80b1582], branch [color 0x44e30a2298583, color 0x4c33aa8cb1582,
  color 0x3453aacb51582, skip 383, skip 383, color 0x4353aab451582, color 0x4b53aab451002], branch [color
  0x2c1934bb29c04, color 0x31acd084a6501, color 0x2c630a2498583, skip 383, skip 383, color 0x3c1934bb29c04,
  color 0x52b0a4498203], branch [color 0x4a34128cb3d82, color 0x35ae0a2498583, color 0x352a608324d01, skip 383,
  skip 383, skip 383, color 0x102a608b48501], branch [skip 383, skip 383, color 0x48b3aacd31582, color
  0x18230be29a583], branch [skip 383, skip 383, color 0x3c19323b29c04, color 0xc19323b29c04], branch [skip 383,
  skip 383, color 0x632a5084a6501, color 0x45d3aab4d1582], branch [skip 383, skip 383, skip 383, color
  0x1ae30a2498583], skip 383, skip 383, skip 383, branch [], branch [], branch []], branch [branch [color
  0x21baab4e1582, color 0x209b0e3298203, color 0x534baac9b1582, skip 383, skip 383, color 0x18cb0a2298583,
  color 0x34baac9b1582], branch [color 0xe1b4a2298583, color 0x31cbaac8b1582, color 0x24db508264d01, skip 383,
  skip 383, skip 383], branch [color 0x10b9dd312a000, color 0x1cda508264d01, color 0x495a508264d01, color
  0x54da508264d01, skip 383, skip 383, skip 383], branch [color 0x204baac9b1582, color 0x355ca2048d201, color
  0x304baac9b1582, skip 383, skip 383, skip 383, color 0x24baac9b1582], branch [color 0x404baac9b1582, color
  0x31dcd084e2501, color 0x304c2ac9b1582, skip 383, skip 383, skip 383], branch [color 0x105a64b208501, color
  0x234c12c9b3d82, color 0x235e508264d01, skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383,
  skip 383], branch [skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383], branch [skip 383,
  skip 383, skip 383], skip 383, skip 383, skip 383, skip 383, skip 383], branch [branch [color 0x9320533ac000,
  color 0x9b1053129800, color 0x30c609a2e0583, skip 383, skip 383, color 0x3d3105312a000, color
  0x4d3105312a000], branch [color 0x59b105312a000, color 0x41b105312a000, color 0x10321881e4d01, color
  0x13b185312a000, skip 383, skip 383, skip 383], branch [color 0x583105312a000, color 0x1234d0849e501, color
  0x3831053129800, skip 383, skip 383, skip 383], branch [color 0xdb1053129800, color 0x15b205312b800, color
  0x2db105312a000, skip 383, skip 383, skip 383, color 0x45b105312a000], branch [color 0x12b4d0849e501, color
  0x2e34d0849e501, color 0x2c3105312a000, skip 383, skip 383, skip 383], branch [color 0x103250b4e0501, color
  0x3c31053129800, color 0x143205312b800, skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383,
  skip 383], branch [skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383], branch [skip 383,
  skip 383, skip 383], skip 383, skip 383, skip 383, skip 383, skip 383], branch [branch [color
  0x4823aa8cb1582, color 0x5323aacb61582, color 0x2c0b0a2498583, skip 383, skip 383, skip 383, color
  0x4e23aa84b1582], branch [color 0x4b23aa8cb1582, color 0x318e0a1298203, color 0x30a3aacb51582, skip 383, skip
  383, skip 383, color 0x48a3aa84b1582], branch [skip 383, skip 383, skip 383, color 0x44a3aa8cb1582], branch
  [skip 383, skip 383, skip 383, color 0xc39b4bb29404], branch [skip 383, skip 383, skip 383, color
  0x4b3a5084a6501], branch [skip 383, skip 383, skip 383, color 0x180b0a2298583], skip 383, skip 383, skip 383,
  skip 383, branch [], branch []], branch [branch [color 0x30ce1a02e3203, color 0x2603508564a01, color
  0x28b64a04e1a03, skip 383, skip 383, skip 383, color 0xb64a4298203], branch [color 0x304baacb61582, color
  0x31825084a6501, color 0x305c2ae4b1582, skip 383, skip 383, skip 383], branch [color 0x29cb0a1298203, color
  0x31ce0a1298203, color 0x31399d49aa000, skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383,
  skip 383], branch [skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383], branch [skip 383,
  skip 383, skip 383], skip 383, skip 383, skip 383, skip 383, skip 383], branch [branch [color 0x81baac8b1582,
  color 0x264b508564a01, color 0x321baac8b1582, skip 383, skip 383, skip 383, color 0x4a1baa80b1582], branch
  [color 0x431baac8b1582, color 0xb1c2ac8b1582, color 0x531c2ac8b1582, skip 383, skip 383, skip 383], branch
  [skip 383, skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383], branch [skip 383, skip 383,
  skip 383], branch [skip 383, skip 383, skip 383], skip 383, skip 383, skip 383, skip 383, skip 383], branch
  [branch [color 0x4843aa8cb1582, color 0x5613508564a01, color 0x3514e6048d201, skip 383, skip 383, skip 383,
  color 0xe13508564a01], branch [color 0x2c4b0a4a98203, color 0x3c118d30aa000, color 0x5c4b0a2298583, skip 383,
  skip 383, skip 383], branch [color 0x40b3aab451582, color 0x48b42ab451582, color 0x20b42ab451582, skip 383,
  skip 383, skip 383], branch [skip 383, skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383],
  branch [skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383], skip 383, skip 383, skip 383,
  skip 383, skip 383], branch [branch [skip 383, skip 383, skip 383, skip 383], branch [skip 383, skip 383,
  skip 383, skip 383], branch [skip 383, skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383,
  skip 383], branch [skip 383, skip 383, skip 383, skip 383], skip 383, skip 383, skip 383, skip 383, skip 383,
  branch []], branch [branch [skip 383, skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383],
  branch [skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383], branch [skip 383, skip 383,
  skip 383], skip 383, skip 383, skip 383, skip 383, skip 383], branch [branch [skip 383, skip 383, skip 383,
  skip 383], branch [skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383], branch [skip 383,
  skip 383, skip 383], branch [skip 383, skip 383, skip 383], skip 383, skip 383, skip 383, skip 383, skip
  383], branch [branch [skip 383, skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383], branch
  [skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383],
  skip 383, skip 383, skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383], branch [skip 383, skip 383, skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383,
  skip 383, skip 383], branch [skip 383, skip 383, skip 383, skip 383, skip 383], branch [skip 383, skip 383,
  skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383, skip 383, skip 383], skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383]

private def tree168_592 (α : Type) (skip color : Nat → α) (branch : List α → α) : α :=
  branch [(part168_592_0 α skip color branch), skip 767, skip 18, skip 18, skip 95, skip 95, branch [skip 18,
  skip 18, branch [branch [color 0x18924c3129800, color 0x58924c3129800, color 0x41324c33a9800, color
  0x4ab15084e5901, color 0x29324c33a9800, skip 383, skip 383, skip 383], skip 767, branch [skip 18, color
  0x19324d33a9800, color 0x2d120e2298583, color 0x39924d3129800, skip 383, skip 383, skip 383], skip 767, skip
  18, skip 18, branch [skip 18, skip 18, color 0x29920e1498583, skip 383, skip 18], branch [skip 18, skip 18,
  color 0x2d920da498583, skip 383, skip 383], skip 18, skip 18, skip 18, branch [skip 383, skip 18], skip 383,
  skip 383, skip 18, skip 18], branch [branch [color 0x318a0aa498583, color 0x1b082aca31582, color
  0x35295084a6101, skip 383, skip 383, color 0x1ba94c850e101, color 0x4b082a8233d82], branch [color
  0xc6219a0e0583, color 0x34882aca31582, color 0x500c2aca31582, skip 383, skip 383, skip 383], branch [color
  0x24a9508564901, color 0x5b082ab241582, color 0x43082ab243d82, color 0x1b082ab241582, skip 383, skip 383,
  skip 383], branch [skip 882, skip 882, color 0x31882aca33d82, skip 383, skip 383, skip 383, skip 882], branch
  [color 0x45882aca31582, color 0x55882aca31582, color 0x35882aca31582, skip 383, skip 383, skip 383], branch
  [color 0x430812ca33d82, color 0x1b0812ca33d82, color 0x530812ca33d82, skip 383, skip 383, skip 383], branch
  [skip 383, skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383], branch [skip 383, skip 383,
  skip 383], branch [skip 383, skip 383, skip 383], skip 383, skip 383, skip 383, skip 383, skip 383], skip
  767, branch [branch [skip 114, color 0x11b2053129800, color 0x2d6209a2c0583, color 0x1b2053129800, skip 383,
  skip 383, skip 383], skip 767, branch [skip 114, skip 114, color 0x59b205312b800, skip 767, skip 383, skip
  383], skip 114, skip 114, branch [skip 114, skip 114, color 0x2b1a0aa4c0583, skip 383, skip 114], branch
  [color 0x5a34053129800, skip 767, color 0x19042acb51582, skip 383, skip 383], branch [skip 383, skip 383,
  skip 383], skip 767, branch [skip 383, skip 383], branch [skip 383, skip 383], skip 383, skip 383, skip 383,
  skip 383], branch [skip 114, skip 114, branch [color 0x29d20e1298583, color 0x298c308d28605, color
  0x51e20e1298583, skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383, skip 383], branch [skip
  383, skip 383, skip 383], branch [skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383], skip
  383, skip 383, skip 383, skip 383, skip 383], skip 767, branch [skip 114, skip 114, branch [skip 114, skip
  114, color 0x52628992e0583, skip 383, skip 383], skip 114, skip 114, branch [skip 383, skip 114], branch
  [skip 383, skip 383], skip 383, skip 383, skip 383, skip 383], branch [skip 114, skip 114, skip 114, branch
  [skip 114, skip 114, color 0x1cb02ab451582, skip 383, skip 383], skip 114, skip 114, branch [skip 383, skip
  114], branch [skip 383, skip 383], skip 383, skip 383, skip 383, skip 383], skip 114, skip 114, skip 114,
  branch [skip 114, skip 114, skip 114, skip 114, branch [skip 383, skip 114], skip 383, skip 114, skip 383,
  skip 114], branch [skip 114, skip 114, skip 114, skip 114, branch [skip 383, skip 114], skip 383, skip 383,
  skip 383, skip 383], skip 114, skip 114, skip 114, skip 114, skip 114, branch [skip 383, skip 114, skip 383,
  skip 114], skip 383, skip 114, skip 383, skip 383, skip 114, skip 114], skip 18, skip 18, skip 18, branch
  [branch [branch [color 0x4db0aa8a31582, color 0x25b0aaca31582, color 0x3152d084a6101, skip 383, skip 383,
  skip 383, color 0x4db0aa8231582], skip 95, branch [skip 383, skip 383, skip 383, color 0x4b3ae4850b901],
  branch [skip 383, skip 383, skip 383, color 0x44b0aa8a33d82], skip 95, skip 95, skip 383, skip 383, skip 95,
  skip 95, branch [], branch []], branch [branch [color 0x4a00aa8a31582, color 0x21c8aaca31582, color
  0x3204d082a4901, skip 383, skip 383, skip 383, skip 1554], branch [color 0x498362850c901, color
  0x4b00aa8a61582, color 0x5b48aaca51582, skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383,
  skip 383], branch [skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383], branch [skip 383,
  skip 383, skip 383], skip 383, skip 383, skip 383, skip 383, skip 383], branch [branch [color
  0x3202e4850b901, color 0x2048aaca33d82, skip 882, skip 383, skip 383, skip 383, skip 1554], branch [color
  0x35c8aaca31582, color 0x131c664953800, color 0x1c39653429800, skip 383, skip 383, skip 383], branch [color
  0x3048aaca33d82, color 0x1848aaca31582, color 0x5848aab253d82, skip 383, skip 383, skip 383], branch [skip
  383, skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip
  383], branch [skip 383, skip 383, skip 383], skip 383, skip 383, skip 383, skip 383, skip 383], skip 95, skip
  95, branch [skip 786, skip 786, skip 95, skip 95, branch [skip 383, skip 383, skip 95, skip 95], skip 383,
  skip 383, skip 95, skip 95, skip 383, skip 786], branch [branch [skip 383, skip 383, skip 383, skip 383],
  branch [skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383], branch [skip 383, skip 383,
  skip 383], branch [skip 383, skip 383, skip 383], skip 383, skip 383, skip 383, skip 383, skip 383], skip 95,
  branch [branch [skip 383, skip 383, skip 95, skip 95], branch [skip 383, skip 383, skip 383], branch [skip
  383, skip 383, skip 383], skip 95, skip 95, skip 383, skip 383, skip 95, skip 95, skip 383], branch [skip
  383, skip 383, skip 95, skip 95, skip 383, skip 383], branch [skip 383, skip 383, skip 383, skip 383, skip
  383], branch [skip 383, skip 383, skip 383, skip 383, skip 383], skip 95, skip 95, branch [skip 383, skip
  383, skip 95, skip 95, skip 383], skip 383, skip 383, skip 95, skip 95, skip 383, skip 383, skip 383], skip
  767, branch [branch [skip 18, branch [color 0x29d20e2298583, color 0x23298e2c98583, color 0x12d18e2298583,
  skip 383, skip 383, skip 383], branch [color 0x2c518e2298583, color 0x1a8b66350a605, color 0x145209a2d0583,
  skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383, skip 383], branch [skip 383, skip 383,
  skip 383], branch [skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383], skip 383, skip 383,
  skip 383, skip 383, skip 383], skip 767, branch [skip 18, skip 18, branch [skip 114, skip 114, color
  0x5b04aac9d1582, skip 383, skip 383], branch [skip 383, skip 383, skip 383], skip 767, branch [skip 383, skip
  383], branch [skip 383, skip 383], skip 383, skip 383, skip 383, skip 383], branch [skip 18, skip 18, branch
  [skip 18, skip 18, color 0x559caac8b1582, skip 383, skip 383], branch [skip 383, skip 383, skip 383], skip
  767, branch [skip 383, skip 383], branch [skip 383, skip 383], skip 383, skip 383, skip 383, skip 383],
  branch [skip 18, skip 18, branch [skip 18, skip 18, color 0x55c4aaa1b1582, skip 383, skip 383], branch [skip
  114, skip 114, color 0x5034a9b451582, skip 383, skip 383], branch [skip 383, skip 383, skip 383], skip 767,
  branch [skip 383, skip 383], branch [skip 383, skip 383], skip 383, skip 383, skip 383, skip 383], skip 18,
  skip 18, branch [skip 18, skip 18, skip 18, skip 18, branch [skip 383, skip 18], skip 383, skip 18, skip 383,
  skip 18], branch [skip 114, skip 114, skip 114, skip 114, branch [skip 383, skip 114], skip 383, skip 114,
  skip 383, skip 114], branch [branch [skip 383, skip 383, skip 383], skip 767, branch [skip 383, skip 383],
  branch [skip 383, skip 383], branch [skip 383, skip 383], skip 383, skip 383, skip 383, skip 383], branch
  [skip 383, skip 383, skip 383, skip 383, skip 383], skip 767, branch [skip 383, skip 383, skip 383, skip
  383], branch [skip 383, skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383, skip 383],
  branch [skip 383, skip 383, skip 383, skip 383], skip 383, skip 383, skip 383, skip 383, skip 383, skip 383],
  skip 95, branch [skip 18, skip 18, skip 18, branch [branch [skip 383, skip 383, skip 95, skip 95], branch
  [skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383], skip 95, skip 95, skip 383, skip 383,
  skip 95, skip 95, skip 383], branch [skip 383, skip 383, skip 95, skip 95, skip 383, skip 383], branch [skip
  383, skip 383, skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383, skip 383, skip 383], skip
  95, skip 95, branch [skip 383, skip 383, skip 95, skip 95, skip 383], skip 383, skip 383, skip 95, skip 95,
  skip 383, skip 383, skip 383], skip 767, branch [skip 18, skip 18, skip 18, branch [skip 18, skip 18, branch
  [skip 383, skip 18], branch [skip 383, skip 383], branch [skip 383, skip 114], skip 383, skip 383, skip 383,
  skip 383], skip 18, skip 18, branch [skip 383, skip 18, skip 383, skip 18], branch [skip 383, skip 383, skip
  383, skip 383], branch [skip 383, skip 114, skip 383, skip 114], branch [skip 383, skip 383, skip 383, skip
  383], skip 383, skip 383, skip 383, skip 383, skip 383, skip 383], branch [skip 18, skip 18, skip 18, skip
  18, branch [skip 18, skip 18, branch [skip 383, skip 18], branch [skip 383, skip 114], skip 114, skip 383,
  skip 383, skip 383, skip 383], skip 18, skip 18, branch [skip 383, skip 18, skip 383, skip 18], branch [skip
  383, skip 114, skip 383, skip 114], skip 114, branch [skip 383, skip 383, skip 383, skip 383], skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383], skip 95, skip 95, skip 18, skip 18, skip 18, skip 18, branch
  [skip 18, skip 18, skip 18, skip 18, skip 18, skip 18, branch [skip 383, skip 18, skip 95, skip 18], skip
  383, skip 18, skip 95, skip 18, skip 383, skip 18], branch [skip 18, skip 18, skip 18, skip 18, skip 18, skip
  18, branch [skip 383, skip 18, skip 95, skip 18], skip 383, skip 383, skip 95, skip 95, skip 383, skip 383],
  skip 18, skip 18, skip 18, skip 18, skip 18, skip 18, skip 18, branch [skip 383, skip 18, skip 95, skip 18,
  skip 383, skip 18], skip 383, skip 18, skip 95, skip 18, skip 383, skip 383, skip 18, skip 18]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 35000000 in
private def checked168_592 := need_of_tree (168,592) tree168_592 (by decide +kernel)

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1.H1 := by
  intro key h
  rw [group1_eq] at h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · exact checked42_656
  · exact checked42_146
  · exact checked42_52
  · exact checked168_592
