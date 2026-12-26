import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1

/-! Check the compact inside-star color certificates. -/

open OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1

private def part42_148_0 (α : Type) (skip color : Nat → α) (branch : List α → α) : α :=
  branch [branch [branch [color 0xd9932312b800, color 0x15a9b2312b800, skip 800, skip 7, skip 7, color
  0x259932312b800, skip 800, color 0xb45993c2d304, skip 7], branch [color 0x59932312b800, color 0x81932312b800,
  color 0x401933312a000, skip 7, skip 7, color 0x502131b12b800, color 0x301933312a000, color 0x584488655aa06,
  skip 7], skip 800, branch [color 0x202cc154b8a09, skip 800, skip 7, skip 7, color 0x3b4adb6250806, skip 800,
  color 0x54ad86358a06, skip 7], branch [color 0x1c599632d384, color 0x3099224932800, color 0x39c599632d384,
  color 0x1b4599bc01304, color 0x58992a315b800, color 0x51bc193c2d304, color 0x431dc1632d384], branch [skip 7,
  skip 808, color 0x5921c5ba88108, color 0x3dcadb6250806, color 0x5929b3312a000, color 0x2d3c15480a09, color
  0x35a1c5ba88108], skip 800, skip 800, skip 7, skip 7, skip 7, skip 7, branch [], branch [], skip 800, skip
  800, branch [], skip 7], branch [branch [color 0x1b41323129800, color 0x23c14a3129800, skip 7, skip 7, color
  0x2b59323129800, color 0x38cc193c05304, color 0xdcc193c05304, skip 7], branch [color 0x922b333a9800, color
  0x10c1b2312b800, color 0x40a1333159800, skip 7, skip 7, color 0x58a1333129800, color 0x30a1333159800, color
  0x94d9c3c09304, skip 7], branch [color 0x105ab233a9800, color 0x3041325129800, color 0x2b09831c82085, skip 7,
  skip 7, color 0xb59831d02605, color 0x1359831d02085, skip 7], branch [color 0x11c2ca3129800, color
  0x19434a33d9800, skip 7, skip 7, color 0x21d94a3129800, color 0x59b14a3159800, color 0x39c14a3159800, skip
  7], branch [color 0x364253a298583, color 0x1de28b2d08605, skip 7, skip 7, color 0x3558a660b2806, color
  0x560d860b2a06, skip 7], branch [color 0x132a53a298583, color 0x2341324931800, color 0x2b422ba498583, color
  0x25414a3129800, color 0x5b41325131800, color 0x3cc5993c0d304, color 0x4d414a4131800], branch [skip 7, color
  0x5c4e193b05404, color 0x1c4d993b05404, color 0x2c4d9c3c01304, color 0x3c4d9c3c01304, color 0x35b9c5ba88108],
  branch [skip 7, skip 7, color 0x1d45993b0d404, color 0x59a1333129a00, color 0x3b4c193c0d304, color
  0x1345993c0d304], branch [skip 7, skip 7, skip 7, color 0x5c214b3129a00, color 0x2b4c19390d304, color
  0x3b4599140d304], skip 7, skip 7, skip 7, skip 7, branch [], branch [], branch [], branch [], skip 7], branch
  [branch [color 0x1db132312b800, color 0x5b1323129800, color 0x25b132312b800, skip 7, skip 7, color
  0x15b1b2312b800, color 0x35b932312b800, color 0xb5c193c05304, skip 7], branch [color 0x180d993b05404, color
  0x1c39333129800, skip 7, skip 7, color 0x300c193b05584, color 0x29b933312a000, color 0x300d993b05404, skip
  7], branch [color 0x5c09a63b01404, color 0x540d9e3b01404, skip 7, skip 7, color 0x583a9233a9800, color
  0x283132312b800, color 0xb5c193c05304, skip 7], branch [color 0x5038d4a49bd82, color 0x5038e4c9d3d82, color
  0x5d36580238d01, color 0x3589a5bb01404, color 0x2d89a13c05304, color 0x6538d8020e501, color 0x25c1c5b288108],
  branch [skip 7, color 0x48b122312b800, color 0x418d993b05404, color 0x498d993b05404, color 0x28b132312b800,
  color 0x398c193c05304, color 0x4e38d4849bd82], branch [skip 7, skip 7, color 0x2cb933312a000, color
  0x4d0d993b05404, color 0x350d993b05404, color 0x3b0d993c05304, color 0x48be5481d3d82], branch [skip 7, skip
  7, skip 7, color 0x5c399333aa000, color 0x358c193b05584, color 0x2c3933312a000, color 0x4938d481d3d82], skip
  7, skip 7, skip 7, skip 7, branch [], branch [], branch [], branch [], branch [], skip 7], branch [branch
  [color 0xd9323129800, color 0x40d9323129800, color 0x40d9333129800, skip 7, skip 7, color 0x18d1323129800,
  color 0x30d1333129800, color 0x835993c05304, skip 7], branch [color 0x2029c4ba88108, color 0x31cd2222e0583,
  color 0x59cd2222e0583, skip 7, skip 7, color 0x53b4193c05304, color 0x4829c53a88108, skip 7], branch [color
  0x464a552298583, color 0x195ab333a9800, skip 7, skip 7, color 0x4ab4193c05304, color 0x2951b333aa000, color
  0xab5993c05304, skip 7], branch [color 0x364a53a298583, color 0x1da80b2d0a605, skip 7, skip 7, color
  0x2b541e3c01304, color 0x34559e3b01404, skip 7], branch [color 0x344a53a298583, color 0x2b4a53a498583, color
  0x2b4a53a498583, color 0x1860d4d1b9582, color 0x2d59333129800, color 0x134a53a298583, color 0x48e3d481d1582],
  branch [skip 7, color 0x483d64e1d1582, color 0x41d6313985c04, color 0x29b4193c05304, color 0x39b4193c05304,
  color 0x4e13d481d6582], branch [skip 7, skip 7, color 0x1029c5ba88108, color 0x59d132312b980, color
  0x3d35993c05304, color 0x4b965481d3d82], branch [skip 7, skip 7, skip 7, color 0x4db4193c05304, color
  0x2b55993904304, color 0x4963d481d1582], skip 7, skip 7, skip 7, skip 7, branch [], branch [], branch [],
  branch [], skip 7], branch [branch [color 0xc11b333da000, color 0x1389b3312a000, skip 7, skip 7, color
  0x518931b15a000, color 0x598933312a000, color 0x398933315a000, skip 7], branch [color 0x4009323159800, color
  0x100a33312b800, skip 7, skip 7, color 0x580a1333d9800, color 0x200933312a000, color 0x380933315a000, skip
  7], branch [color 0x91b333aa000, color 0x4092b333aa000, skip 7, skip 7, color 0x5891b333a9000, color
  0x5092b1b3aa000, color 0x38c133312a000, skip 7], branch [color 0x1009b24933800, color 0x1809333129800, color
  0x3809342931800, color 0x1809323159800, color 0x5809333129800, color 0x3009333159800, color 0x4809344131800],
  branch [skip 7, color 0x340932492b800, color 0x3c09322933800, color 0x5c09323159800, color 0x5a89333123800,
  color 0x340932315b800, color 0x48c1324133800], branch [skip 7, skip 7, color 0x390ab3312a000, color
  0x5909b3312a000, color 0x510a31b12b800, color 0x310ab3312a000, color 0x4b0933412a000], branch [skip 7, skip
  7, skip 7, color 0x5c09333159800, color 0x520931b15a000, color 0x5c0933312a000, color 0x5409344932000], skip
  7, skip 7, skip 7, skip 7, branch [], branch [], branch [], branch [], branch [], skip 7], branch [branch
  [color 0x821dc848a501, color 0x42bd993b05404, skip 7, skip 7, color 0x59319234db800, color 0x215ab333aa000,
  color 0xab4193c2d304, skip 7], branch [color 0x33d9325131800, color 0xb4d222298583, skip 7, skip 7, color
  0x1834193c05304, color 0x60cd222298583, skip 7], branch [color 0x30d932512b800, color 0x512188048a501, skip
  7, skip 7, color 0x4d58a4e0b2806, color 0x54a8b6358206, skip 7], branch [color 0xb59324931800, color
  0x645993b2d404, color 0x3b59322933800, color 0x1359b25133800, color 0x255932312b800, color 0x533d993b2d404,
  color 0x4b59324133800], branch [skip 7, color 0x3509d804a0d01, color 0x58a1d8048a501, color 0x1db4213c01b04,
  color 0x60a1d8048a501, color 0x1cd222298583], branch [skip 7, skip 7, color 0x1c3d993b05404, color
  0x20cd3a2298583, color 0x3c159c3c01304, color 0x1435993c05304], branch [skip 7, skip 7, skip 7, color
  0x25cd3a2298583, color 0x1db4193905304, color 0x133d99392c304], skip 7, skip 7, skip 7, skip 7, branch [],
  branch [], branch [], branch [], skip 7], branch [branch [color 0x4102b333a9800, color 0x902b333aa000, skip
  7, skip 7, color 0x59019333aa000, color 0x5102b1b3aa000, color 0x3902b333aa000, skip 7], branch [color
  0x5d084d183d82, color 0xc55b625a806, skip 7, skip 7, color 0x51d932312b980, color 0x3c08060daa06, skip 7],
  branch [color 0x340132512b800, color 0x5009da0218d01, skip 7, skip 7, color 0x60b01b1d5a085, color
  0xe0231109e58b, skip 7], branch [color 0x85384d186582, color 0x1302b2492b800, color 0x2b1d43a4c0583, color
  0x1501b3312a000, color 0x5d0131b12a000, color 0x350133312a000, color 0x450133312a000], branch [skip 7, color
  0x45e1a23b01404, color 0x3de1a16185404, color 0x543103312a180, color 0x2840a060dac86, color 0x15e1a13c05304],
  branch [skip 7, skip 7, color 0x41e5993b05404, color 0x62b01b1d5a085, color 0x28448b625a806, color
  0x11e4193c05304], branch [skip 7, skip 7, skip 7, color 0xab01b1c8a605, color 0x525932312b980, color
  0x1365993904304], skip 7, skip 7, skip 7, skip 7, branch [], branch [], branch [], branch [], skip 7], branch
  [branch [color 0x45ae213b29c04, color 0x2548d8020e501, color 0x3819233159800, color 0x20c9d8020e501, color
  0x50a658050a281, color 0x5819333159800, color 0x3dae216429b04], branch [skip 7, color 0x1ad993b2d404, color
  0x30c9224933800, color 0x58919233dc000, color 0x1b2c193c05304, color 0x58923334db800, color 0x432d99bc29304],
  branch [skip 7, skip 7, color 0x394aa3312b800, color 0x591a9333a9800, color 0x342d993b05404, color
  0x5921c4ba88108, color 0x4b60d481d3d82], branch [skip 7, skip 7, skip 7, color 0x4d2d993b2d404, color
  0x5b2c193c2d304, color 0x1b2d993c05304, color 0x132d993c2d304], skip 7, skip 7, skip 7, skip 7, branch [],
  branch [], branch [], branch [], branch [], skip 7], branch [branch [color 0x340a53a298583, color
  0x130a53a298583, color 0x2b0a53a498583, color 0xc3253a298583, color 0x1c85993c05304, color 0x5d1933315a000,
  color 0x30a53a298403], branch [skip 7, color 0x4985993b05404, color 0x59c6193b2d404, color 0x1b04193c05304,
  color 0x2b5c19bc29304, color 0x435e19bc29304], branch [skip 7, skip 7, color 0x4951c5ba88108, color
  0x4c059c3c01304, color 0x643ad86258c86, color 0x3151c5ba88108], branch [skip 7, skip 7, skip 7, color
  0x51c132315b980, color 0x59b9333129a00, color 0x135e193c2d304], skip 7, skip 7, skip 7, skip 7, branch [],
  branch [], branch [], branch [], skip 7], branch [branch [color 0x634a53a298583, color 0x645993b2d404, color
  0x3b01224933800, color 0x5d019233dc000, color 0x609bd4d48e582, color 0x5b01325133800, color 0x46359c3c29304],
  branch [skip 7, color 0x25018a020e501, color 0x6081da020e501, color 0x5081da020d281, color 0x2db41e3c29304,
  color 0x1081da020e501], branch [skip 7, skip 7, color 0x3aa0a36092806, color 0x4c359c3c01304, color
  0x2c359c3c01304, color 0x4b1e5480d3d82], branch [skip 7, skip 7, skip 7, color 0x59c23333d9900, color
  0x1d34193c05304, color 0x15359c3c29304], skip 7, skip 7, skip 7, skip 7, branch [], branch [], branch [],
  branch [], skip 7], branch [branch [color 0x50438c89d6582, color 0x25328b625c806, color 0x6490bb30d990d,
  color 0x5d099333aa000, color 0x18c3d4d1be582, color 0x2d0933312a000, color 0x4d40d481d3d82], branch [skip 7,
  color 0x5091d8020e501, color 0x6510d8020e501, color 0x251188020e501, color 0x510d8020e501, color
  0x45b1c5b288108], branch [skip 7, skip 7, color 0x38350b625a806, color 0x62881b1d5a085, color
  0x60348b625a806, color 0x4e43d481d6582], branch [skip 7, skip 7, skip 7, color 0x598ab333a9900, color
  0x21080b1d5a605, color 0x4bc65481d3d82], skip 7, skip 7, skip 7, skip 7, branch [], branch [], branch [],
  branch [], skip 7], branch [branch [color 0x1883d4d1be582, color 0xd060c89d3d82, color 0x48d1333159800, color
  0x3acd993c2d304], branch [color 0x53423ba298583, color 0x1c659a3c01304, color 0x4d32314933800, color
  0x3c659a3c29304], branch [color 0x51323ba298583, color 0x5864193c2d304, color 0x2b5133492a000, color
  0x3865993c2d304], branch [color 0x5cd1233159800, color 0x5b5121c933800, color 0x5cd123312b800, color
  0x33d123315b800], branch [color 0x52b23ba498583, color 0x1b0bd4d1be582, color 0x1bb5996305404, color
  0x4bd133295a000], branch [], branch [], branch [], branch [], branch [], branch []], branch [skip 7, branch
  [color 0x6203d4c9d6582, color 0x2c5e213c29b04, color 0x3c5e213c29b04], branch [color 0x1d03d4c9be582, color
  0x158654c9d3d82, color 0x6250d8020e501], branch [color 0x5341224933980, color 0x5cc1333129a00, color
  0x2b80a060dac86], branch [color 0x2589d8020e501, color 0x558e58050a281, color 0x2bd9a161ac304], branch [],
  branch [], branch [], branch [], branch []], branch [skip 7, skip 7, branch [color 0x481d993b2d404, color
  0x281c193c2d304, color 0x381c193c2d304], branch [color 0x4c1d993b2d404, color 0x5a0933312ba00, color
  0x3d9c193c2d304], branch [color 0x4c1d993b2d404, color 0x1c35c1b981304, color 0x2c1dc139ad304], branch [],
  branch [], branch [], branch [], branch []], branch [skip 7, skip 7, skip 7, branch [color 0x3c2d86258c86,
  color 0x5492a2312b980, color 0x2bc5206558c86], branch [color 0x62d580258c86, color 0x5bc1c16185304, color
  0x6242a00558c86], branch [], branch [], branch [], branch [], branch []], branch [skip 7, skip 7, skip 7,
  skip 7, branch [color 0x5bc9b329da100, color 0x53c9322933980, color 0x5ac933312ba00], branch [], branch [],
  branch [], branch [], branch []], branch [skip 7, skip 7, skip 7, skip 7, skip 7, branch [], branch [],
  branch [], branch [], branch []], skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, branch [], branch [],
  branch [], branch [], branch [], branch [], skip 7]

private def part42_148_1 (α : Type) (skip color : Nat → α) (branch : List α → α) : α :=
  branch [branch [branch [color 0x193a3333aa000, color 0x5c0a993b04c04, color 0x413a3333aa000, skip 7, skip 7,
  color 0x153233b129800, color 0x353a33312a000, color 0x95a9c3c05304, skip 7], branch [color 0x1ba3b312a000,
  color 0x540a993885404, skip 7, skip 7, color 0x593a1333a9800, color 0x293a3333aa000, color 0xc5a993885304,
  skip 7], branch [color 0x41ba3b312a000, color 0x1c3a333129800, skip 7, skip 7, color 0x9ba3b312a000, color
  0x29ba33312a000, color 0x85a9c3c01304, skip 7], branch [color 0x458a993b02c04, color 0x4c3233b12a000, color
  0x2c3a3b312a000, color 0x50be08150a301, color 0x2c3233b12a000, color 0x3a8c193c05304, color 0x458a993c05304],
  branch [skip 7, color 0x483233b129800, color 0x283a3b3129800, color 0x58aa13c01b04, color 0x283233b129800,
  color 0x6538da0230d01, color 0x458a9c3c01304], branch [skip 7, skip 7, color 0x3cb233a95a000, color
  0x30a993c05304, color 0x59b233b129800, color 0x3b0ad13c01b04, color 0x44b233b12a000], branch [skip 7, skip 7,
  skip 7, color 0xc3a3b312a000, color 0x5c3a3b3129800, color 0x2c3a33312a000, color 0x4c3a3b312a000], skip 7,
  skip 7, skip 7, skip 7, branch [], branch [], branch [], branch [], branch [], skip 7], branch [branch [color
  0x18b3b2312b800, color 0xb2343129800, color 0x20b3b2312b800, skip 7, skip 7, color 0x10b2343129800, color
  0x503a993c05304, color 0x8529c3c01304, skip 7], branch [color 0x50de08020e501, color 0x1852892d0a605, skip 7,
  skip 7, color 0x4abc193c05304, color 0x2933b234ab800, color 0xabc193c05304, skip 7], branch [color
  0x483a993b05404, color 0x503a993b05404, skip 7, skip 7, color 0x283c193c05304, color 0x303a993b05404, skip
  7], branch [color 0x44d2993b05c04, color 0x4652d93b01c04, color 0x1e3a993b05404, color 0x23593ba298583, color
  0x3053a26540486, color 0x533a993b05404, color 0x454a3b312a000], branch [skip 7, color 0x502164c9d3d82, color
  0x58d358020e501, color 0x2dd4213c01b04, color 0x6558d80230d01, color 0x45d29c3c01304], branch [skip 7, skip
  7, color 0x1d3a993b05404, color 0x54993d92e0203, color 0x533a993c05304, color 0x4ba15481d3d82], branch [skip
  7, skip 7, skip 7, color 0x433a993c05304, color 0x2b3c193904304, color 0x130e080a36501], skip 7, skip 7, skip
  7, skip 7, branch [], branch [], branch [], branch [], skip 7], branch [branch [color 0x10da3333a9800, color
  0x40db3a3129800, color 0x40da333129800, skip 7, skip 7, color 0xb523c3129800, color 0x30d2333129800, color
  0x8329c3c01304, skip 7], branch [color 0x195bb233a9800, color 0xc3852d196582, color 0x5c52993904c04, skip 7,
  skip 7, color 0x3cb2993c05304, color 0x3452993b04c04, skip 7], branch [color 0x41da3b3129800, color
  0x22bc4b908308, skip 7, skip 7, color 0x9d23b3129800, color 0x29d3b23129800, color 0x39d23b3129800, skip 7],
  branch [color 0x4c52b13881c04, color 0x455ba360c2806, skip 7, skip 7, color 0x2c35193885304, color
  0x3452b13881c04, skip 7], branch [color 0x48b8555491d82, color 0x48d064d193d82, color 0x30b854d196582, color
  0xd5a3b3129800, color 0x2d5b3a3129800, color 0x50e054d193d82, color 0x455a3b3129800], branch [skip 7, color
  0x45d2d93b01c04, color 0xd308120cd01, color 0x2db51c3c01304, color 0x3ab4193c05304, color 0x45b2993c05304],
  branch [skip 7, skip 7, color 0x45ba360c2806, color 0x532993c05304, color 0x95a891b0a605, color
  0x4be0548193d82], branch [skip 7, skip 7, skip 7, color 0x5b2993c05304, color 0x45b2993904304, color
  0x13560a0a34d01], skip 7, skip 7, skip 7, skip 7, branch [], branch [], branch [], branch [], skip 7], branch
  [skip 800, skip 800, branch [color 0x40923333aa000, skip 800, skip 7, skip 7, color 0x4b2ba1e0c2806, skip
  800, color 0x38c233312a000, skip 7], branch [color 0xb12344c31800, color 0x340a33492a000, color
  0x3b0a342932000, color 0x140b3a3159800, color 0x5c0a33312a000, color 0x340a33315a000, color 0x4b0a344132000],
  skip 800, branch [skip 7, skip 7, color 0x2b0a33492a000, color 0x94233312a000, color 0x5a8a333159800, color
  0x328a33315a000, color 0x4b0a33412a000], skip 800, skip 7, skip 7, skip 7, skip 7, branch [], skip 800,
  branch [], skip 800, branch [], skip 7], branch [branch [color 0x193b233d9800, color 0x293a3334da000, skip 7,
  skip 7, color 0x59531233d9800, color 0x59523333aa000, color 0x39523333da000, skip 7], branch [color
  0x31ba355132000, color 0x404a993b05404, skip 7, skip 7, color 0x59d3b3312ba00, color 0x35c5193b2cc04, skip
  7], branch [color 0x30ba35512a000, color 0x510e58020e501, skip 7, skip 7, color 0x5893b233a9900, color
  0x109ae11d32085, skip 7], branch [color 0x2cc5193b2cc04, color 0x645193b2d404, color 0x1e45193b2d404, color
  0x231c3ba298583, color 0x1b42993b05404, color 0x353a33315a000, color 0x46151c3c2d304], branch [skip 7, color
  0x584152c9d3d82, color 0x58b658020e501, color 0x1dcaa13c01b04, color 0x3dcc193c2d304, color 0x15cc193c2d304],
  branch [skip 7, skip 7, color 0x2d3a360c2806, color 0x20993e2298583, color 0x3c129c3c05304, color
  0x61ae11d32085], branch [skip 7, skip 7, skip 7, color 0x5a13b233d9900, color 0x5a53b3312ba00, color
  0x134519392d304], skip 7, skip 7, skip 7, skip 7, branch [], branch [], branch [], branch [], skip 7], branch
  [branch [color 0x41023333aa000, color 0x4183b23129800, skip 7, skip 7, color 0x9023333aa000, color
  0x59831233a9800, color 0x4923c4ba88308, skip 7], branch [color 0x3403b2512b800, color 0x528e580218d01, skip
  7, skip 7, color 0x59323b35a9900, color 0x4538060c2a06, skip 7], branch [color 0x3183b2512b800, color
  0xa5608118e501, skip 7, skip 7, color 0x209944a2c0583, color 0x1082911d32085, skip 7], branch [color
  0xb1943a2c0583, color 0x448a993b05c04, color 0x2b03b2492b800, color 0xd033a312c000, color 0x5d033a3129800,
  color 0x3503b2312b800, color 0x4d033a412b000], branch [skip 7, color 0x45e2993b02c04, color 0x9b08158a501,
  color 0x389e08150a301, color 0x2853a360c2806, color 0x12e4193c05304], branch [skip 7, skip 7, color
  0x5d0b5a0218d01, color 0x4b03d9e242806, color 0x6518da0230d01, color 0x15e29c3c01304], branch [skip 7, skip
  7, skip 7, color 0x3483a1e0c2806, color 0x5c83a360c2806, color 0x13560a0a1e501], skip 7, skip 7, skip 7, skip
  7, branch [], branch [], branch [], branch [], skip 7], branch [branch [color 0x3c1a0b3159800, color
  0x250b08120e501, color 0x344ba24933800, color 0x5c139233d9800, color 0x5c123b34aa000, color 0x5c123333da000,
  color 0x544a3b315a000], branch [skip 7, color 0x184a3b3129800, color 0x301ba24931800, color 0x81a3b3159800,
  color 0x581a3b3129800, color 0x581bb23159800, color 0x401a3b3159800], branch [skip 7, skip 7, color
  0x3acb22315b800, color 0xa923b34da000, color 0x5a9b9233d9800, color 0x5923c4b908308, color 0x42ca3b315a000],
  branch [skip 7, skip 7, skip 7, color 0x432d193c2d304, color 0x4b2c513c29b04, color 0x1b2c513c01b04, color
  0x534a3b415a000], skip 7, skip 7, skip 7, skip 7, branch [], branch [], branch [], branch [], branch [], skip
  7], branch [branch [color 0x2cc51938ad404, color 0x6451938ad404, color 0x2343b24933800, color
  0x153a3b3159800, color 0x5d3a3b312a000, color 0x5b43b25133800, color 0x453a3b315a000], branch [skip 7, color
  0x2500da0230d01, color 0x60835e028a501, color 0x50865a020d281, color 0xae58020e501, color 0x10835a020e501],
  branch [skip 7, skip 7, color 0x3ad42360da806, color 0x593a3b35a9900, color 0x2c5d193884304, color
  0x15060a0a36501], branch [skip 7, skip 7, skip 7, color 0x5993b233d9900, color 0x1b42c13881b04, color
  0x13ae080a36501], skip 7, skip 7, skip 7, skip 7, branch [], branch [], branch [], branch [], skip 7], branch
  [branch [color 0x44dd1b3b29404, color 0x4e02993b05c04, color 0x231bb24933800, color 0xd1a3b315a000, color
  0x5d1a3b312a000, color 0x5b1bb25133800, color 0x451a3b315a000], branch [skip 7, color 0x2518d81230d01, color
  0x609b08120e501, color 0x509e08120d281, color 0x209e08100a501, color 0x42dd1c3c29304], branch [skip 7, skip
  7, color 0x5c02993b05c04, color 0x45a9c3c01304, color 0x2c03193b05c04, color 0x151e0a0a36501], branch [skip
  7, skip 7, skip 7, color 0x435d193c28304, color 0x59c3b33129a00, color 0x139e0a0a36501], skip 7, skip 7, skip
  7, skip 7, branch [], branch [], branch [], branch [], skip 7], branch [branch [color 0x6533a358c2806, color
  0x420ac91d32085, color 0x230bb2492b800, color 0x4d33a1e0c2806, color 0x5d0a3b3129800, color 0x2d0bb2312b800,
  color 0x450a3b312a000], branch [skip 7, color 0x400ac91d32085, color 0x609308120e501, color 0x209608120d301,
  color 0x209608100a501, color 0xd1308120e501], branch [skip 7, skip 7, color 0x6510da0230d01, color
  0x2510d80230d01, color 0x5833a360c2806, color 0xd165a0230d01], branch [skip 7, skip 7, skip 7, color
  0x4c33a1e0c2806, color 0x598bb233a9900, color 0x13d60a0a36501], skip 7, skip 7, skip 7, skip 7, branch [],
  branch [], branch [], branch [], skip 7], branch [branch [color 0x10523b3159800, color 0x58523b312a000, color
  0x48533a495b000, color 0x3b64193c2d304], branch [color 0x42cd193c2d304, color 0x58d23b3129800, color
  0x48d33a3159800, color 0x3c4a9c3c51304], branch [color 0x4065193c2d304, color 0x59d23b3129800, color
  0x2b5233492a000, color 0x38629c3c49304], branch [color 0xcd322315b800, color 0x5cd3223159800, color
  0x24d322312b800, color 0x3253b24933800], branch [color 0xbd23b295a000, color 0x5bd23b2959800, color
  0x5ad23b312a000, color 0x4bd33a295b000], branch [], branch [], branch [], branch [], branch [], branch []],
  branch [skip 7, branch [color 0x1c2d193c05304, color 0x2c5d1c3c29304, color 0x3adc193c2d304], branch [color
  0x3b0e08150a301, color 0x285d1c3c29304, color 0x620b08120e501], branch [color 0x4dac193c2d304, color
  0x560b08150a281, color 0x260b08150a601], branch [color 0x200e08120d301, color 0x500b08150a281, color
  0x200b08158a501], branch [], branch [], branch [], branch [], branch []], branch [skip 7, skip 7, branch
  [color 0x405aa13c49b04, color 0x285c213c29b04, color 0x6250da0230d01], branch [color 0x338259e242806, color
  0x560b5e050a281, color 0x3c5aa13dd1b04], branch [color 0x258b58020e501, color 0x558b5a020d281, color
  0x29dc213c29b04], branch [], branch [], branch [], branch [], branch []], branch [skip 7, skip 7, skip 7,
  branch [color 0x5c2993c05304, color 0x4dc29c3c01304, color 0x3dc29c3c01304], branch [color 0x3c2c16185304,
  color 0x4bc2c46181304, color 0x29c3193b05c04], branch [], branch [], branch [], branch [], branch []], branch
  [skip 7, skip 7, skip 7, skip 7, branch [color 0x43b54161ad304, color 0x5bcb3a29db100, color
  0x5acbb3312ba00], branch [], branch [], branch [], branch [], branch []], branch [skip 7, skip 7, skip 7,
  skip 7, skip 7, branch [], branch [], branch [], branch [], branch []], skip 7, skip 7, skip 7, skip 7, skip
  7, skip 7, branch [], branch [], branch [], branch [], branch [], branch [], skip 7]

private def part42_148_2 (α : Type) (skip color : Nat → α) (branch : List α → α) : α :=
  branch [branch [branch [color 0x1935b233a9800, color 0x5c8c19032d404, color 0x23b4323129800, skip 7, skip 7,
  color 0x353db23129800, color 0xcdc193c05304, skip 7], branch [color 0x41bdca3129800, color 0x45102360ba806,
  skip 7, skip 7, color 0x9bdca3129800, color 0x29b5b23129800, color 0xbdc9c3c01304, skip 7], branch [color
  0x593c4a33a9800, color 0x1bb4323129800, skip 7, skip 7, color 0x2935b233a9800, color 0xc5c98b881304, skip 7],
  branch [color 0x4a181c1cd3d82, color 0x24b4323129800, color 0x2dbc4a3129800, color 0x2405aca498583, color
  0x2db4323129800, color 0x3d8c9c0429304, color 0x4a385404d3982], branch [skip 7, color 0x2434b23129800, color
  0x2c3dca3129800, color 0x2c35b23129800, color 0x60ba08120e501, color 0x23042aac98403], branch [skip 7, skip
  7, color 0x29b4323129800, color 0x19042ca498583, color 0x31bc323129800, color 0x49b4323129800], branch [skip
  7, skip 7, skip 7, color 0x25842ca498583, color 0x2a34323129800, color 0x4a3c4a3129800], skip 7, skip 7, skip
  7, skip 7, branch [], branch [], branch [], branch [], skip 7], branch [skip 800, branch [color
  0x1bb5ca3129800, color 0xc3852d1cbd82, color 0x49b5ae2618583, skip 7, skip 7, color 0x11b5ae2498583, color
  0x31ac113b04c04, skip 7], branch [color 0x5009589082501, color 0x45d02360da806, skip 7, skip 7, color
  0x25342ca498583, color 0x29b5ca3129800, color 0x39c5ca3129800, skip 7], branch [color 0x839d451cbd82, color
  0x55ac113881c04, skip 7, skip 7, color 0x2c14993885304, color 0x35ac193885404, skip 7], branch [color
  0x18b85451cbd82, color 0x2344b24929800, color 0x30b85451cbd82, color 0xd45ca3129800, color 0x2d45b23129800,
  color 0x50b85451cbd82, color 0x4d45ca3129800], branch [skip 7, color 0x5a94193b05404, color 0x5095a1200d01,
  color 0x2d949c3c01304, color 0x65095a1200d01, color 0x235aaac98203], branch [skip 7, skip 7, color
  0x24502360da806, color 0x1935aca498583, color 0x3b2c113c01b04, color 0x4be05401cbd82], branch [skip 7, skip
  7, skip 7, color 0x32c193c05304, color 0x2b14993904304, color 0x150bda3200d01], skip 7, skip 7, skip 7, skip
  7, branch [], branch [], branch [], branch [], skip 7], branch [skip 800, branch [color 0x5abc19030d404,
  color 0x19343233a9800, skip 7, skip 7, color 0x2935b233a9800, color 0x5d62360a0486, skip 7], branch [color
  0x30942ba498583, color 0x54bc193b05404, skip 7, skip 7, color 0x2cbc193c05304, color 0x34bc193b05404, skip
  7], branch [color 0x4b142ba498583, color 0x234c324929800, color 0x2b142ba498583, color 0x2d34323129800, color
  0x135c2ba498583, color 0x454dca3129800], branch [skip 7, color 0x4054d93b01c04, color 0x183c193b05404, color
  0x2dd49c0409304, color 0x55bc19040d304, color 0x49a05401d3d82], branch [skip 7, skip 7, color
  0x1d3c193b05404, color 0x533c193c05304, color 0x13549c3c01304], branch [skip 7, skip 7, skip 7, color
  0x433c993904304, color 0xd5a08320e501], skip 7, skip 7, skip 7, skip 7, branch [], branch [], branch [], skip
  7], skip 800, branch [skip 800, skip 800, branch [color 0x321c2ba498583, skip 800, skip 7, skip 7, color
  0x621dae2498583, skip 7], branch [color 0x4b1c2ba498583, color 0x131c2ba498583, color 0x2b1c2ba498583, color
  0x25344a3129800, color 0x353c323159800, color 0x4354b24931800], skip 800, branch [skip 7, skip 7, color
  0x2e18e61d30085, color 0x3c491c3c05304, color 0x2e15e61d30085], skip 800, skip 7, skip 7, skip 7, skip 7,
  branch [], skip 800, branch [], skip 7], branch [branch [color 0x5984323129800, color 0x4105b233a9800, skip
  7, skip 7, color 0x251c2ca4e0583, color 0x3984323129800, skip 7], branch [color 0x3184325129800, color
  0x309dc2a2c0583, skip 7, skip 7, color 0x209dc4a2c0583, color 0x545836082a06, skip 7], branch [color
  0x3384325129800, color 0x5d402310da806, skip 7, skip 7, color 0x545836082a06, skip 7], branch [color
  0x4b04325129800, color 0x35c324929800, color 0x2b04324929800, color 0x6051845183d82, color 0x3504323129800,
  color 0x4b04324129800], branch [skip 7, color 0x4a51841c83d82, color 0x1864193b05c04, color 0x201dc4a2c0583,
  color 0x2dc02310da806, color 0x4a01d401d3d82], branch [skip 7, skip 7, color 0x9e08158a501, color
  0x650a581218d01, color 0x4d81d401d3d82], branch [skip 7, skip 7, skip 7, color 0x249dc4a2c0583, color
  0xd1b8a320e501], skip 7, skip 7, skip 7, skip 7, branch [], branch [], branch [], skip 7], branch [branch
  [color 0x59c4a4931800, color 0x1dcc4a3129800, color 0x231c4a4931800, color 0xd9c4a3159800, color
  0x259c4a3129800, color 0x31582360da806, color 0x4d9c4a4131800], branch [skip 7, color 0x1c4dca3129800, color
  0x231c324931800, color 0x241dca3129800, color 0x5c1b4a3159800, color 0x541dca4931800], branch [skip 7, skip
  7, color 0x3a9b223159800, color 0x32d821e0da806, color 0x5a9c323159800, color 0x4a9c4a4131800], branch [skip
  7, skip 7, skip 7, color 0x1ce42c9518203, color 0x95e081d32485, color 0x549c324131800], skip 7, skip 7, skip
  7, skip 7, branch [], branch [], branch [], branch [], skip 7], branch [branch [color 0xb642ba498583, color
  0x148c2ba498583, color 0x231c324931800, color 0xd1c4a3159800, color 0x251c4a3129800, color 0x5b1c325131800,
  color 0x4d1c4a4131800], branch [skip 7, color 0x120daaac98203, color 0x5abc193b0d404, color 0x5c1a4b3129a00,
  color 0x20b908100a501, color 0x20daaac98203], branch [skip 7, skip 7, color 0x5c3c993b05c04, color
  0x20e5aca498583, color 0x2c3c9c3c01304, color 0x4b205401d3d82], branch [skip 7, skip 7, skip 7, color
  0x1c8dac91e0203, color 0x59d2333129a00, color 0x133c9c3c09304], skip 7, skip 7, skip 7, skip 7, branch [],
  branch [], branch [], branch [], skip 7], branch [branch [color 0x4b45aba498583, color 0x1345aba498583, color
  0x233c324931800, color 0x253c4a3129800, color 0x5b1c325133800, color 0x4d3c4a4131800], branch [skip 7, color
  0x485c193885404, color 0x5bc499030d404, color 0x185c193885304, color 0x2bdc9c0409304, color 0x43dc9c0409304],
  branch [skip 7, skip 7, color 0x22c05b60da806, color 0x345c993885404, color 0x4b01d401d3d82], branch [skip 7,
  skip 7, skip 7, color 0x59ba333129a00, color 0x135c9c3c09304], skip 7, skip 7, skip 7, skip 7, branch [],
  branch [], branch [], skip 7], branch [branch [color 0x4c25aba498583, color 0x13242ba498583, color
  0x5ca42ba498583, color 0x4b242ba498583, color 0x4a42ba498583, color 0x48c05401d3d82], branch [skip 7, color
  0x4a401c1cd3d82, color 0x3db02310da806, color 0x2065aca498583, color 0x35d02310da806, color 0x12538a0a16501],
  branch [skip 7, skip 7, color 0x60d208120e501, color 0x20d388100a501, color 0x325aaac98203], branch [skip 7,
  skip 7, skip 7, color 0x1925aca498583, color 0x45b02360da806], skip 7, skip 7, skip 7, skip 7, branch [],
  branch [], branch [], skip 7], branch [branch [color 0x24b42ba498583, color 0x2cc5aba498583, color
  0x5b544a4931800, color 0x3c64893c09b04], branch [color 0x20544a3129800, color 0x4834324931800, color
  0x3b4c193c0d304], branch [color 0x21342ba498583, color 0x29b4324929800, color 0x154c2ba498583], branch [color
  0x18342ba498583, color 0x5a34324929800, color 0x3254324931800], branch [color 0x22b42ba498583, color
  0x22d44a3129800, color 0x4bb4322931800], branch [], branch [], branch [], branch [], branch []], branch [skip
  7, branch [color 0x64a01c1cd3d82, color 0x2b5c19040d304, color 0x533c19040d304], branch [color
  0x2105aca498583, color 0x285c9c3c09304, color 0x385c9c3c09304], branch [color 0x5a284829a583, color
  0x5a4c333129a00, color 0x3c5c9c0589304], branch [color 0x2285aca498583, color 0x5aca5b3129a00, color
  0x2c3cc40189304], branch [], branch [], branch [], branch [], branch []], branch [skip 7, skip 7, branch
  [color 0x125aaac98203, color 0x630a08120e501], branch [color 0x5cc2333129a00, color 0x260b88150a601], branch
  [color 0x5ac24b3129a00, color 0x258b88100a501], branch [], branch [], branch [], branch []], branch [skip 7,
  skip 7, skip 7, branch [color 0x5c4993c05304, color 0x3dc49c3c01304], branch [color 0x3c4c16185304, color
  0x32282360da806], branch [], branch [], branch [], branch []], branch [skip 7, skip 7, skip 7, skip 7, branch
  [color 0x43b4c1618d304, color 0x5a9a333129a00], branch [], branch [], branch [], branch []], branch [skip 7,
  skip 7, skip 7, skip 7, skip 7, branch [], branch [], branch [], branch []], skip 7, skip 7, skip 7, skip 7,
  skip 7, skip 7, branch [], branch [], branch [], branch [], branch [], skip 7]

private def part42_148_3 (α : Type) (skip color : Nat → α) (branch : List α → α) : α :=
  branch [skip 800, branch [branch [color 0x415bb333aa000, skip 800, skip 7, skip 7, color 0xd5b32312b800, skip
  800, color 0x3d5b32312b800, skip 7], branch [color 0x438993885404, color 0x1db32312b800, skip 7, skip 7,
  color 0x59339233a9800, color 0x3c5b32312b800, skip 7], branch [color 0x40ce222298583, color 0x43db323129800,
  skip 7, skip 7, color 0x231824a2e0583, color 0x39db32312b800, skip 7], branch [color 0x4db32312b800, color
  0xcdb323129800, color 0x2cdb32312b800, color 0x4030993c05304, color 0x5448222298583, color 0x38109c3c01304,
  color 0x44db32312b800], branch [skip 7, color 0x2d0b5814b8d01, color 0x2c5bb3312a000, color 0x145b323129800,
  color 0x345bb3312a000, color 0x4c5b36312a000], branch [skip 7, skip 7, color 0x285b323129800, color
  0x1c48222298583, color 0x305bb23129800, color 0x405b323129800], branch [skip 7, skip 7, skip 7, color
  0x338993904304, color 0x5a339233a9800, color 0x425b32312b800], skip 7, skip 7, skip 7, skip 7, branch [],
  branch [], branch [], branch [], skip 7], branch [branch [color 0x2db8993b05404, color 0x42b8993b05404, color
  0x4c13b333aa000, color 0x5c1b9333a9800, color 0x32b8993b05404, color 0x2c53b3312a000, color 0xd3b08120e501],
  skip 800, branch [skip 7, skip 7, color 0x41b8d93b01c04, color 0x1b8993c05304, color 0x589b9233a9800, color
  0x28d332312b800, color 0x11bb0a0a3e501], skip 800, skip 7, skip 7, skip 7, skip 7, branch [], skip 800,
  branch [], skip 800, branch [], skip 7], branch [branch [color 0xc9bdb312a000, color 0x14c3da312b800, color
  0x4d93a333ac000, color 0x4858993884304, color 0x33c09900ad404, color 0x2d93b333aa000, color 0x54c3db312a000],
  branch [skip 7, color 0x50cb58020e501, color 0x481ba3312b800, color 0x1d4b88020e501, color 0x281bb3312a000,
  color 0xd035a0238d01], branch [skip 7, skip 7, color 0x3c5b22312b800, color 0x5c139233a9800, color
  0x2c5b32312b800, color 0x41d8993884304], branch [skip 7, skip 7, skip 7, color 0x59939333a9800, color
  0x5b40993885304, color 0x4493b331aa000], skip 7, skip 7, skip 7, skip 7, branch [], branch [], branch [],
  branch [], skip 7], branch [branch [color 0x49bdb312a000, color 0x501bd4a49bd82, color 0x4d9ba3312b800, color
  0x40e04829b203, color 0x30409dbb01404, color 0x2d9bb3312a000, color 0x449bdb312a000], branch [skip 7, color
  0x51b5a1238d01, color 0x4c1bb3312a000, color 0x209b88120e501, color 0x2c1bb3312a000, color 0x3d80996405304],
  branch [skip 7, skip 7, color 0x3c1b22312b800, color 0x4180993c05304, color 0x2c1b32312b800, color
  0x430099bc01304], branch [skip 7, skip 7, skip 7, color 0x358993c05304, color 0x51bb31b12a000, color
  0x4b439b412a000], skip 7, skip 7, skip 7, skip 7, branch [], branch [], branch [], branch [], skip 7], branch
  [branch [color 0x4c3da312b800, color 0xc83da3129800, color 0x248332312b800, color 0x4030993c05304, color
  0x524e00029a583, color 0x2d8332312b800, color 0x4483da312b800], branch [skip 7, color 0x45e0993b02c04, color
  0x2403b3312a000, color 0x5c039233a9800, color 0x2c03b3312a000, color 0xd030a120e501], branch [skip 7, skip 7,
  color 0x3c03223129800, color 0x5b0a13c01b04, color 0x2c03323129800, color 0x45b09c3c01304], branch [skip 7,
  skip 7, skip 7, color 0x530993c05304, color 0x5983323129800, color 0x448332312b800], skip 7, skip 7, skip 7,
  skip 7, branch [], branch [], branch [], branch [], skip 7], branch [branch [color 0x25039c9cd3d82, color
  0x4d23999cd3d82, color 0x15239c9cd3d82, color 0x3b00993c05304], branch [color 0x65039c8cd3d82, color
  0x3d019c8cd3d82, color 0x1405cc9d32085, color 0x3a80993c05b04], branch [color 0x651bd4a49bd82, color
  0x25039ca49bd82, color 0x2d4b32312b800, color 0x3c009a3c01304], branch [color 0x5b0993b05404, color
  0x4d80993c05b04, color 0x524b31b12a000, color 0x34dba3312b800], branch [color 0xacbdb312a000, color
  0x5acb9333a9800, color 0x52cbd9b12a000, color 0x5acbb3312a000], branch [], branch [], branch [], branch [],
  branch [], branch []], branch [skip 7, branch [color 0x3458993b02c04, color 0x1429cc9d32085, color
  0x2c11cc9d32085], branch [color 0x4c589a3c01304, color 0x2d4331312a000, color 0x650b08120e501], branch [color
  0x4a015bbd5a806, color 0x524331b12a000, color 0x34c3b3312a000], branch [color 0x5ac39333a9800, color
  0x180b08158a501, color 0x4ac3b3312a000], branch [], branch [], branch [], branch [], branch []], branch [skip
  7, skip 7, branch [color 0x6201d4c9d3d82, color 0x2d03323129800, color 0x650b5a020e501], branch [color
  0x4a0159e53a806, color 0x548321b12b800, color 0x3483a33129800], branch [color 0x25d3580238d01, color
  0x1dd35a0238d01, color 0x4a83b33129800], branch [], branch [], branch [], branch [], branch []], branch [skip
  7, skip 7, skip 7, branch [color 0x598993c05304, color 0x5cc3223129800, color 0x34c3a2312b800], branch [color
  0x418c13985304, color 0x5ac39233a9800, color 0x4ac332312b800], branch [], branch [], branch [], branch [],
  branch []], branch [skip 7, skip 7, skip 7, skip 7, branch [color 0x3b0c16185304, color 0x5a9bb33129800,
  color 0x53cb31a95a000], branch [], branch [], branch [], branch [], branch []], branch [skip 7, skip 7, skip
  7, skip 7, skip 7, branch [], branch [], branch [], branch [], branch []], skip 7, skip 7, skip 7, skip 7,
  skip 7, skip 7, branch [], branch [], branch [], branch [], branch [], branch [], skip 7]

private def part42_148_4 (α : Type) (skip color : Nat → α) (branch : List α → α) : α :=
  branch [skip 800, skip 800, branch [branch [color 0x50a008148a501, skip 800, skip 7, skip 7, color
  0x2b1193c05304, skip 800, color 0xab11c3c01304, skip 7], branch [color 0x33dc32512c000, color 0xd2058028a501,
  skip 7, skip 7, color 0x4c31193885304, color 0x343a913881c04, skip 7], branch [color 0x31dc32512b800, color
  0x51a0de1480d01, skip 7, skip 7, color 0x209b24a2e0583, color 0x303a913b01c04, skip 7], branch [color
  0x35c32492b800, color 0xb5c324929800, color 0x2b5c32492b800, color 0xd5c32312b800, color 0x185bd551cbd82,
  color 0x355c32312b800, color 0x4b5c32412b800], branch [skip 7, color 0x2dc1193b05404, color 0x45ba913985404,
  color 0x45b2913c01b04, color 0x60a008148a501, color 0x4d9bd484d3d82], branch [skip 7, skip 7, color
  0x305bccc9d3d82, color 0x5b2913c01b04, color 0x11ce222298583, color 0x4592a43b01904], branch [skip 7, skip 7,
  skip 7, color 0x339193904304, color 0x55ce222298583, color 0x4a33d481d3d82], skip 7, skip 7, skip 7, skip 7,
  branch [], branch [], branch [], branch [], skip 7], branch [branch [color 0x4280bc9d32605, color
  0x50c808120e501, color 0x3c4b23312b800, color 0x3d00d89082501, color 0x1d0808120e501, color 0x20cd0e150a001,
  color 0xd4808120e501], skip 800, branch [skip 7, skip 7, color 0x38cb22312b800, color 0x1280bc9d32605, color
  0x589c1233a9800, color 0x1280bc9d32605, color 0x3b4299e304104], skip 800, skip 7, skip 7, skip 7, skip 7,
  branch [], skip 800, branch [], skip 800, branch [], skip 7], branch [branch [color 0x84bd551c8582, color
  0x50cbd021cbd82, color 0x5e0a913b01c04, color 0x5d141333a9800, color 0x5b42993885404, color 0x2d3c33312a000,
  color 0x3b5a996085404], branch [skip 7, color 0x504bc821cbd82, color 0x60d058028a501, color 0x18d058020e501,
  color 0x20d058028a501, color 0x1500da0a06501], branch [skip 7, skip 7, color 0x59c1193885404, color
  0x49c2993885304, color 0x29c1193885304, color 0x435a99b884104], branch [skip 7, skip 7, skip 7, color
  0x59943333a9900, color 0x5b41193885304, color 0x135a913881b04], skip 7, skip 7, skip 7, skip 7, branch [],
  branch [], branch [], branch [], skip 7], branch [branch [color 0x2a58bc9930e05, color 0x44829a3b01404, color
  0x485bd551cbd82, color 0x4da993c05304, color 0x5c829c3c01304, color 0x2d1c33312a000, color 0x15d0da0a06501],
  branch [skip 7, color 0x509808120e501, color 0x60d008120e501, color 0x3d18da1200d01, color 0x20d008100a501,
  color 0x3d82996405304], branch [skip 7, skip 7, color 0x485bd4e1d3d82, color 0x4182993c05304, color
  0x2b0119bc01304, color 0x11d0da0a06501], branch [skip 7, skip 7, skip 7, color 0x35a913c01b04, color
  0x51bc33312a180, color 0x13d0da0a06501], skip 7, skip 7, skip 7, skip 7, branch [], branch [], branch [],
  branch [], skip 7], branch [branch [color 0x489bd550c9d82, color 0x81bd550cbd82, color 0x3b0422492b000, color
  0x309bd550cbd82, color 0x5d041233a9800, color 0x2d0432312b800, color 0x489bd550cb802], branch [skip 7, color
  0x45e2993b02c04, color 0x5ac1193b05404, color 0x45b29c3c01304, color 0x20850e150a001, color 0x45e2c43b01904],
  branch [skip 7, skip 7, color 0x501bccc8d3d82, color 0x5b2a13c01b04, color 0x2db11c3c01304, color
  0x45e2a43b01904], branch [skip 7, skip 7, skip 7, color 0x532913c01b04, color 0x40bd85b902988, color
  0x4b9e5480d3d82], skip 7, skip 7, skip 7, skip 7, branch [], branch [], branch [], branch [], skip 7], branch
  [branch [color 0x2483d551cbd82, color 0x1c8e5551be482, color 0x285433312a000, color 0x548bd551cbd82], branch
  [color 0x4883d551cbd82, color 0x1883d551cbd82, color 0x28d4333129800, color 0x4883d551cbd82], branch [color
  0x4a0bd551cbd82, color 0x1a03d551cbd82, color 0x2d3432492b800, color 0x4a0bd551cbd82], branch [color
  0xcd323312b800, color 0x5cd3233129800, color 0x5cd321b12b800, color 0x33d423312b800], branch [color
  0x4b0bd551cbd82, color 0x5ad41333a9800, color 0x1b0bd551cbd82, color 0x4ad433312a000], branch [], branch [],
  branch [], branch [], branch [], branch []], branch [skip 7, branch [color 0x4c5a993c02b04, color
  0x5a3e50625ac86, color 0x2c00bd9d32605], branch [color 0x4c5a9a3c01304, color 0x2c591a3c01304, color
  0x650808120e501], branch [color 0x4da9193c05304, color 0x54c322312b980, color 0x260808150a601], branch [color
  0x2050da1200d01, color 0x43dac16185304, color 0x200d0e150a001], branch [], branch [], branch [], branch [],
  branch []], branch [skip 7, skip 7, branch [color 0x6203ccc9d3d82, color 0x4a03d4c9d3d82, color
  0x4a03ccc9d3d82], branch [color 0x6503ccc9d3d82, color 0x54c322312b980, color 0x4d03ccc9d3d82], branch [color
  0x25d008020e501, color 0x1b064cc9d6382, color 0x4b03d4c9d3d82], branch [], branch [], branch [], branch [],
  branch []], branch [skip 7, skip 7, skip 7, branch [color 0x59a913c01b04, color 0x1c83d4e1d3d82, color
  0x3d9a913c01b04], branch [color 0x41ac13985304, color 0x4c32c1b981304, color 0x2c3141b981304], branch [],
  branch [], branch [], branch [], branch []], branch [skip 7, skip 7, skip 7, skip 7, branch [color
  0x3b2916184304, color 0x5acc3331aa100, color 0x53cc322933980], branch [], branch [], branch [], branch [],
  branch []], branch [skip 7, skip 7, skip 7, skip 7, skip 7, branch [], branch [], branch [], branch [],
  branch []], skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, branch [], branch [], branch [], branch [],
  branch [], branch [], skip 7]

private def tree42_148 (α : Type) (skip color : Nat → α) (branch : List α → α) : α :=
  branch [(part42_148_0 α skip color branch), skip 800, (part42_148_1 α skip color branch), (part42_148_2 α
  skip color branch), (part42_148_3 α skip color branch), (part42_148_4 α skip color branch), branch [skip 800,
  branch [skip 800, skip 800, branch [color 0x4349222298583, skip 800, skip 7, skip 7, color 0x6349222298583,
  skip 7], branch [color 0xe45193b05c04, color 0x42354c9d5a085, color 0x2b5cb2492b800, color 0x155b323129800,
  color 0x5343993b05404, color 0x455b32312b800], branch [skip 7, color 0x505a1c8cd3d82, color 0x1843993b05404,
  color 0x5049222298583, color 0x45b39903ac304, color 0x49da5481d3d82], branch [skip 7, skip 7, color
  0x58a558048a501, color 0x652588048a501, color 0x1c9222298583], branch [skip 7, skip 7, skip 7, color
  0x55c9222298583, color 0x49325481d3d82], skip 7, skip 7, skip 7, skip 7, branch [], branch [], branch [],
  skip 7], skip 800, skip 800, branch [branch [color 0xc83993b05404, color 0x4483993b05404, color
  0x5c83993b05404, color 0x4483993c05304, color 0x600d5a6258486, color 0x3c85196405b04], skip 800, branch [skip
  7, skip 7, color 0x485a54e1d3d82, color 0x300d236522806, color 0x4e1a5484d3d82], skip 800, skip 7, skip 7,
  skip 7, skip 7, branch [], skip 800, branch [], skip 7], branch [branch [color 0xe43993b05404, color
  0x44e3993b05404, color 0x3b04a2492b000, color 0x23013ba298583, color 0x2d0332312b800, color 0x4d0a5481d3d82],
  branch [skip 7, color 0x501a1c8cd3d82, color 0x5843993b05404, color 0x4033993c05304, color 0x2833993c05304,
  color 0x4a1e1c80d3d82], branch [skip 7, skip 7, color 0x65058a020e501, color 0x15c2c4c0bd587, color
  0xd058a020e501], branch [skip 7, skip 7, skip 7, color 0x59c33233a9900, color 0x1533993c05304], skip 7, skip
  7, skip 7, skip 7, branch [], branch [], branch [], skip 7], branch [branch [color 0x52b13bca98203, color
  0x1c0a54d1be582, color 0x28e5193c05b04, color 0x50e3993c05304], branch [color 0x188254d1be582, color
  0x5c154c9d32085, color 0x2c154c9d32085], branch [color 0x1c865551a3d82, color 0x295332312b800, color
  0x548e5551a3d82], branch [color 0x1354a34929800, color 0x5cd321b12b800, color 0x33d4a3312b800], branch [color
  0x5ad49333a9800, color 0x1b0a54d1be582, color 0x5ad4b3312a000], branch [], branch [], branch [], branch [],
  branch []], branch [skip 7, branch [color 0x1d021c8cd6382, color 0x15021c8cd3d82, color 0x5283993c05304],
  branch [color 0x4c051a3c01304, color 0x2c051a3c01304, color 0x5403993c05304], branch [color 0x4d85193c05b04,
  color 0x524b32312b980, color 0x5583993c05304], branch [color 0x4b85416185b04, color 0x5c03c13985304, color
  0x2b85416185b04], branch [], branch [], branch [], branch [], branch []], branch [skip 7, skip 7, branch
  [color 0x150654c9a3d82, color 0x650dd8020e501], branch [color 0x5244b3312a180, color 0x560dd8020d601], branch
  [color 0x1d8d58020e501, color 0x58d58020e501], branch [], branch [], branch [], branch []], branch [skip 7,
  skip 7, skip 7, branch [color 0x1c8654e1d2582, color 0x559b993c05304], branch [color 0x4c1bc13985304, color
  0x32052360a2806], branch [], branch [], branch [], branch []], branch [skip 7, skip 7, skip 7, skip 7, branch
  [color 0x5a9cb333a9900, color 0x52cb32312b980], branch [], branch [], branch [], branch []], branch [skip 7,
  skip 7, skip 7, skip 7, skip 7, branch [], branch [], branch [], branch []], skip 7, skip 7, skip 7, skip 7,
  skip 7, skip 7, branch [], branch [], branch [], branch [], branch [], skip 7], branch [skip 800, skip 800,
  branch [skip 800, skip 800, branch [color 0x341ca222e0583, skip 800, skip 7, skip 7, color 0x343d313881c04,
  skip 7], branch [color 0x2c1ca222e0583, color 0x131ca222e0583, color 0x2c1ca224e0583, color 0x231ca3a2e0583,
  color 0x141ca222e0583, color 0x435d324929800], branch [skip 7, color 0x50591c9cd3d82, color 0x1582c5ba88508,
  color 0x201ca4a2e0583, color 0x101ca222e0583, color 0x49de5481d3d82], branch [skip 7, skip 7, color
  0xa508148a501, color 0x60a508148a501, color 0x4d995484d3d82], branch [skip 7, skip 7, skip 7, color
  0x259ca4a2e0583, color 0x4a365481d3d82], skip 7, skip 7, skip 7, skip 7, branch [], branch [], branch [],
  skip 7], skip 800, skip 800, branch [branch [color 0xcdd313881c04, color 0x4c53138a9c04, color
  0x5c8d193b05c04, color 0x188654d1b9582, color 0x2d1db3312a000, color 0x48815481d3d82], skip 800, branch [skip
  7, skip 7, color 0x59c5313881c04, color 0x41db193884304, color 0x4e015481d3d82], skip 800, skip 7, skip 7,
  skip 7, skip 7, branch [], skip 800, branch [], skip 7], branch [branch [color 0x3525a36092806, color
  0x44e51b3b01404, color 0x3b05a24929800, color 0x4b51c3c01304, color 0x2d05b23129800, color 0x4d0e5481d3d82],
  branch [skip 7, color 0x50191c98d3d82, color 0x4dbac5b908508, color 0x26484829a583, color 0x2843193b05c04,
  color 0x4a1e1c80d3d82], branch [skip 7, skip 7, color 0x60850a120cd01, color 0x449a5ab091b8a, color
  0x45e31c3c01304], branch [skip 7, skip 7, skip 7, color 0x543193b05404, color 0x291a5ab091b8a], skip 7, skip
  7, skip 7, skip 7, branch [], branch [], branch [], skip 7], branch [branch [color 0xcb193c05304, color
  0x58cb1c3c01304, color 0x2cd5b33129800, color 0x38cb193c05b04], branch [color 0x49865551b9582, color
  0x2855b33129800, color 0x3b4d193c05b04], branch [color 0x44b193c05304, color 0x2d35b24929800, color
  0x3c4b1a3c01304], branch [color 0x5cb193c05304, color 0x5cb521d12b000, color 0x33d5a33129800], branch [color
  0x3cb416185304, color 0x5c4b443981304, color 0x4ad5b33129800], branch [], branch [], branch [], branch [],
  branch []], branch [skip 7, branch [color 0x1d039c9cd1382, color 0x15039c9cd1582, color 0x3b05193c05b04],
  branch [color 0x32484829a583, color 0x2c031a3c01304, color 0x3c031a3c01304], branch [color 0x2a484849a583,
  color 0x5a4d32312b980, color 0x3d83193c05b04], branch [color 0x2a484849a583, color 0x5acd5a312b980, color
  0x2b83416185b04], branch [], branch [], branch [], branch [], branch []], branch [skip 7, skip 7, branch
  [color 0x2a309e085aa0e, color 0x600d0a120cd01], branch [color 0x5a4533312a180, color 0x260d08150a601], branch
  [color 0x180d08120cd01, color 0x200d08158a501], branch [], branch [], branch [], branch []], branch [skip 7,
  skip 7, skip 7, branch [color 0x648154e1d3d82, color 0x548654e1d3d82], branch [color 0x41b413985304, color
  0x2b9a5ab091b8a], branch [], branch [], branch [], branch []], branch [skip 7, skip 7, skip 7, skip 7, branch
  [color 0x3d3416185304, color 0x5a9d32312b980], branch [], branch [], branch [], branch []], branch [skip 7,
  skip 7, skip 7, skip 7, skip 7, branch [], branch [], branch [], branch []], skip 7, skip 7, skip 7, skip 7,
  skip 7, skip 7, branch [], branch [], branch [], branch [], branch [], skip 7], skip 800, skip 800, branch
  [skip 800, skip 800, skip 800, skip 800, branch [branch [color 0x4b0db2512b800, color 0x454de48c35587, color
  0x6424a22298583, color 0x3054a1e0b0486, color 0x5424a22298583, color 0x48c35481d3d82], skip 800, branch [skip
  7, skip 7, color 0x28d208148a501, color 0x38d208148a501, color 0x4dc1d48353d82], skip 800, skip 7, skip 7,
  skip 7, skip 7, branch [], skip 800, branch [], skip 7], branch [branch [color 0xcb5b25133800, skip 808,
  color 0x24d5b2312b800, skip 808], branch [color 0x1035b24931800, color 0x2035b2492b800, color
  0x3055b24933800], branch [color 0x2c134c1d5a085, color 0x1c491c3c01304, color 0x33d5b24931800], branch [color
  0x4063193c2d304, color 0x5144a22298583, color 0x4063194bac304], branch [color 0x41e3193c2d304, color
  0x52c23ba498583, color 0x22b5b2492b800], branch [], branch [], branch [], branch [], branch []], skip 800,
  branch [skip 7, skip 7, branch [color 0x1c5b193c02b04, skip 808], branch [color 0x3b50d814a0d01, color
  0x630a08148a501], branch [color 0x300a08148a501, color 0x500a08148a281], branch [], branch [], branch [],
  branch []], skip 800, branch [skip 7, skip 7, skip 7, skip 7, branch [color 0x1c3193c05304, skip 808], branch
  [], branch [], branch [], branch []], skip 800, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, branch [],
  skip 800, branch [], skip 800, branch [], skip 7], branch [skip 800, skip 800, skip 800, skip 800, branch
  [branch [color 0x4b4032512b800, color 0x345b2492b800, color 0x3b40324929800, color 0x4b01c3a2c0583, color
  0x5d40323129800, color 0x4b4032412b800], skip 800, branch [skip 7, skip 7, color 0x2d00da1218d01, color
  0x2500da1218d01, color 0xd018a120e501], skip 800, skip 7, skip 7, skip 7, skip 7, branch [], skip 800, branch
  [], skip 7], branch [branch [color 0xcd033312a000, color 0x5cd0333129800, color 0x5cd031b12a000, color
  0x34d033312a000], branch [color 0x1055b33129800, color 0x5b5031c92a000, color 0x33d033312a000], branch [color
  0x608504d183d82, color 0x188504d183d82, color 0x33d0333129800], branch [color 0x4b41c3a2c0583, color
  0x5d30324929800, color 0x3c609a3c01304], branch [color 0x4ab1c3a4c0583, color 0x5ad0333129800, color
  0x52b031c92a000], branch [], branch [], branch [], branch [], branch []], branch [skip 7, branch [color
  0x65201c9cd3d82, color 0x1ca51b9c85582, color 0x3b06193c05304], branch [color 0x65201c8cd3d82, color
  0x50cdb2312b980, color 0x3a86193c05b04], branch [color 0x45e193c05304, color 0x4c061a3c01304, color
  0x3c061a3c01304], branch [color 0x3de416185304, color 0x4b86416185b04, color 0x52cdb2312b980], branch [],
  branch [], branch [], branch [], branch []], branch [skip 7, skip 7, branch [color 0x4c5e193c02b04, color
  0x628d08120e501], branch [color 0x4c5e1a3c01304, color 0x650988120e501], branch [color 0x300d08158a501, color
  0x52c5b3312a180], branch [], branch [], branch [], branch []], branch [skip 7, skip 7, skip 7, branch [color
  0x45e213c01b04, color 0x6509da020e501], branch [color 0x258d58020e501, color 0x52c302492b180], branch [],
  branch [], branch [], branch []], branch [skip 7, skip 7, skip 7, skip 7, branch [color 0x41e413985304, color
  0x4c3641b981304], branch [], branch [], branch [], branch []], branch [skip 7, skip 7, skip 7, skip 7, skip
  7, branch [], branch [], branch [], branch []], skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, branch [],
  branch [], branch [], branch [], branch [], skip 7], skip 800, skip 800, skip 800, skip 800, skip 800, branch
  [branch [branch [color 0x43aa415480a09, skip 808, color 0x1b0c54d1be582, skip 808], branch [color
  0x51323ba298583, color 0x1c8c5554b9d82, color 0x382a415300a09], branch [color 0x2c10cc9d32085, color
  0x188454d1be582, color 0x5c10cc9d32085], branch [color 0x4a5321e0da806, color 0x62909c9d32085, color
  0x32052360d8486], branch [color 0x392a415300a09, color 0x50423ba298583, color 0x1c8c54d1be582], branch [],
  branch [], branch [], branch [], branch []], skip 800, branch [skip 7, skip 7, branch [color 0x2410cd9d32085,
  skip 808], branch [color 0x200d0a120e501, color 0x200d0e100a501], branch [color 0x260d08120e501, color
  0x1e0d08120e501], branch [], branch [], branch [], branch []], skip 800, branch [skip 7, skip 7, skip 7, skip
  7, branch [color 0x129a22a091b8a, skip 808], branch [], branch [], branch [], branch []], skip 800, skip 7,
  skip 7, skip 7, skip 7, skip 7, skip 7, branch [], skip 800, branch [], skip 800, branch [], skip 7], branch
  [branch [branch [], skip 808, branch [], branch [], skip 808, skip 808], branch [branch [], branch [], branch
  [], branch [], branch []], branch [branch [], branch [], branch [], branch [], branch []], branch [branch [],
  branch [], branch [], branch [], branch []], branch [branch [], branch [], branch [], branch [], branch []],
  branch [branch [], branch [], branch [], branch [], branch []], branch [branch [], branch [], branch [],
  branch [], branch []], branch [], branch [], branch [], branch [], branch [], branch [], branch []], skip
  800, branch [skip 7, skip 7, branch [branch [], branch [], skip 808, skip 808], branch [branch [], branch [],
  branch [], branch []], branch [branch [], branch [], branch [], branch []], branch [branch [], branch [],
  branch [], branch []], branch [branch [], branch [], branch [], branch []], branch [], branch [], branch [],
  branch [], branch [], branch []], skip 800, branch [skip 7, skip 7, skip 7, skip 7, branch [branch [], branch
  [], branch [], branch []], branch [branch [], skip 808, branch [], skip 808], branch [branch [], branch [],
  branch [], branch []], branch [], branch [], branch [], branch [], branch [], branch []], branch [skip 7,
  skip 7, skip 7, skip 7, skip 7, skip 808, branch [branch [], skip 808, branch [], skip 808], branch [],
  branch [], branch [], branch [], branch [], branch []], skip 800, skip 800, skip 7, skip 7, skip 7, skip 7,
  skip 7, skip 7, skip 7, skip 7, branch [], skip 800, branch [], branch [], skip 800, skip 800, branch [],
  skip 7]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 35000000 in
private def checked42_148 := need_of_tree (42,148) tree42_148 (by decide +kernel)

private def part42_208_0 (α : Type) (skip color : Nat → α) (branch : List α → α) : α :=
  branch [branch [branch [color 0xb195a312b800, color 0x1329da312b800, color 0x23195a3152800, skip 7, skip 7,
  color 0x23195a312b800, color 0x53c1b13c2d304, color 0x4c2db6200c86, skip 7], branch [color 0x1029da312b800,
  color 0x18215ab151800, skip 7, skip 7, color 0x20195a312b800, color 0x2b39b43c29304, color 0x38195a3152800,
  skip 7], branch [color 0x40995a312b800, color 0x18a95b3129800, skip 7, skip 7, color 0x50a159b12b800, color
  0x58992ab152000, color 0x38995b312a000, skip 7], branch [color 0x18a95a3129800, color 0x20995a4932800, color
  0x38995a2933800, color 0x20995a312b800, color 0x995a3153a80, color 0x5339b43c29304, color 0x48995a4132800],
  branch [skip 7, color 0x32995ac932000, color 0x3a995ac932000, color 0x512a59b12b800, color 0x591aab3152000,
  color 0x5339c13b05404, color 0x4a995ac132000], branch [skip 7, skip 7, color 0x3b195aa932000, color
  0x59a159b152800, color 0x51a95b3129800, color 0x28409860dac86, color 0x4b195ac132000], branch [skip 7, skip
  7, skip 7, color 0x5a195a3152800, color 0x54195b312a000, color 0x4195b3152280, color 0x54195ac932000], skip
  7, skip 7, skip 7, skip 7, branch [], branch [], branch [], branch [], branch [], skip 7], branch [branch
  [color 0x1b413a3129800, color 0x23c15a3129800, skip 7, skip 7, color 0x2b513a3129800, color 0x38cc313c01b04,
  color 0xdb4093c01b04, skip 7], branch [color 0x922db33a9800, color 0x10a1db312b800, color 0x40a15b3151800,
  skip 7, skip 7, color 0x50a15b3129800, color 0x30a15b3151800, color 0x9cc313c09b04, skip 7], branch [color
  0x11c2da3129800, color 0x19425b33d1800, skip 7, skip 7, color 0x21d15a3129800, color 0x1059831d0a605, color
  0x39c15a3151800, skip 7], branch [color 0x365a4ba298583, color 0x1ae00328da605, skip 7, skip 7, color
  0x2b4c093c01b04, color 0x12d8031d0a605, skip 7], branch [color 0x132a4ba298583, color 0x23415a4931800, color
  0x1cc6093b29c04, color 0x25415a3129800, color 0x184094d483d82, color 0x3cc1b13c0d304, color 0x4d415a4131800],
  branch [skip 7, color 0x5c4e093b01c04, color 0x1c4e093b01c04, color 0x2b4c093c01b04, color 0x3b4c093c01b04,
  color 0x434e093c01b04], branch [skip 7, skip 7, color 0x301bbc3981582, color 0x51a15b3129a00, color
  0x3d4c313c09b04, color 0x154c313c09b04], branch [skip 7, skip 7, skip 7, color 0x54215b3129a00, color
  0x2b49b1390c304, color 0x3b4c311409b04], skip 7, skip 7, skip 7, skip 7, branch [], branch [], branch [],
  branch [], skip 7], branch [branch [color 0x1db13a312c000, color 0x45b1023129800, color 0x23395a312b800, skip
  7, skip 7, color 0x55b13a3129800, color 0x11854a22c0583, color 0x959b43c01304, skip 7], branch [color
  0x9b95a312b800, color 0x1c395b3129800, skip 7, skip 7, skip 479, color 0x29b95b312a000, color 0x859b13c05304,
  skip 7], branch [color 0x4039023129800, color 0x5409b63e01404, skip 7, skip 7, color 0x1039da312b800, color
  0x28315a312b800, color 0xb59b43c01304, skip 7], branch [color 0x50389ca481582, color 0x2298331d0a605, color
  0x2c39033129800, skip 479, color 0x1298331d0a605, color 0x15a1adba08408, color 0x45a1adb208108], branch [skip
  7, color 0x20b15a312b800, color 0x28b95a312b800, color 0x4b09e13b05404, color 0x28b15a312b800, color
  0x3b09b43c01304, color 0x4e389c84d1582], branch [skip 7, skip 7, color 0x2b395b492a000, color
  0x3509e13b05404, skip 479, color 0x3d09b13c05304, color 0x150e313c01b04], branch [skip 7, skip 7, skip 7,
  color 0x1439db312a000, skip 479, color 0x2c395b312a000, color 0x4c395b312a000], skip 7, skip 7, skip 7, skip
  7, branch [], skip 479, branch [], branch [], branch [], skip 7], branch [branch [color 0xbb15a3151800, color
  0x1389db312a000, skip 7, skip 7, color 0x598959b152000, color 0x51895b312a000, color 0x39895b3152000, skip
  7], branch [color 0x4009023151800, color 0x100a5b312b800, skip 7, skip 7, color 0x1009db3152000, color
  0x20095b312a000, color 0x38095b3152000, skip 7], branch [color 0x40928333a9800, color 0x40b15a312b800, skip
  7, skip 7, color 0x5091db33a9000, skip 479, color 0x38c15b312a000, skip 7], branch [color 0x1409833152000,
  color 0x1c09033129800, color 0x3c09032951800, color 0x1c09023151800, color 0x5409033129800, color
  0x3409033151800, color 0x4c09033151800], branch [skip 7, color 0x34095a492b800, color 0x38b15a2933800, color
  0x50b15a3151800, color 0x20b15a312b800, color 0x34095a3153800, color 0x48b15c4132000], branch [skip 7, skip
  7, color 0x390adb312a000, color 0x5109db312a000, skip 479, color 0x310adb312a000, color 0x4b095b412a000],
  branch [skip 7, skip 7, skip 7, color 0x54095b3151800, color 0x5a0959b152000, color 0x54095b312a000, color
  0x54095c4932000], skip 7, skip 7, skip 7, skip 7, branch [], branch [], branch [], branch [], branch [], skip
  7], branch [branch [color 0x41b1023151800, color 0xc9d4a22c0583, skip 7, skip 7, color 0x51b15a3151800, color
  0x2132da33ac000, color 0x649d4a22c0583, skip 7], branch [color 0x33d9625131800, color 0xb1d4a22c0583, skip 7,
  skip 7, color 0x51d963312ba00, color 0x609d4a22c0583, skip 7], branch [color 0x36454a2298583, color
  0x5109c8021e501, skip 7, skip 7, color 0x50b2da33a9900, color 0x34e12ce53b20c, skip 7], branch [color
  0x22cc295300a09, color 0x131d4a22c0583, color 0x4639b139ad404, color 0x1531da3153800, color 0x25315a312b800,
  color 0x2cc295300a09, color 0x45315a3153800], branch [skip 7, color 0x3509a0049e501, color 0x62c0331d0a605,
  color 0x5459033129a00, color 0x2b48db6082c86, color 0x24d1a42e0583], branch [skip 7, skip 7, color
  0x4639b13985404, color 0x209d4a22c0583, color 0x109d4a22c0583, color 0x1609d00c9a501], branch [skip 7, skip
  7, skip 7, color 0x5231da33d4100, color 0x313c193b05184, color 0x1309c80a1e501], skip 7, skip 7, skip 7, skip
  7, branch [], branch [], branch [], branch [], skip 7], branch [branch [color 0x1449823153800, color
  0x1c49033129800, color 0x3c19033151800, color 0x5c19023151800, color 0x5419033129800, color 0x5c19033151800,
  color 0x4c19033151800], branch [skip 7, color 0x1a28e1ac0a610, color 0x20c95a4933800, color 0x50995a3151800,
  color 0x2092db33aa000, color 0x4021dcbaa0108, color 0x50c95a4133800], branch [skip 7, skip 7, color
  0x394adb312a000, color 0x511adb3129800, skip 479, color 0x4149ddba08108, color 0x414adb312a000], branch [skip
  7, skip 7, skip 7, color 0x3529e13b2d404, color 0x5d2c313c29b04, color 0x3529993b05404, color
  0x53495b4152000], skip 7, skip 7, skip 7, skip 7, branch [], branch [], branch [], branch [], branch [], skip
  7], branch [branch [color 0x340a4ba298583, color 0x130a4ba298583, color 0x12d1cdbaa0108, color
  0x1d395a3151800, color 0x5395b3129a00, color 0x30a4ba298583, color 0x45195b3152000], branch [skip 7, color
  0xa15e0aa13e10, color 0x1039cdbaa0108, color 0x50b95b3129a00, color 0xbadb6200c86, color 0x3439adba48108],
  branch [skip 7, skip 7, color 0x5e01c13b05404, color 0x511ada312b980, color 0x2b01c13b05404, color
  0x3b06416301c04], branch [skip 7, skip 7, skip 7, color 0x59c15a3153980, color 0x51b95b3129a00, color
  0x403a986258c86], skip 7, skip 7, skip 7, skip 7, branch [], branch [], branch [], branch [], skip 7], branch
  [branch [color 0x634a4ba298583, color 0x134d4ba298583, color 0x23015a4933800, color 0x1501da3153800, color
  0x25015a312b800, color 0x1b054ba298583, color 0x4d015a4133800], branch [skip 7, color 0x55b9adb208108, color
  0x1a8833352a605, color 0xae4513c80d89, color 0x1298331d0a605, color 0x45b9adb248108], branch [skip 7, skip 7,
  color 0x5e41b13e05404, color 0x52c1923053900, color 0x2c31b43c01304, color 0x1601d20a1cd01], branch [skip 7,
  skip 7, skip 7, color 0x51c25b3381900, color 0x35419e3b01404, color 0x1531b43c29304], skip 7, skip 7, skip 7,
  skip 7, branch [], branch [], branch [], branch [], skip 7], branch [branch [color 0x50408489d1582, color
  0x34654ba298583, color 0x3228231d0ae05, color 0x1509db312a000, skip 479, color 0x2d095b312a000, color
  0x45095b312a000], branch [skip 7, color 0x3db4a9b208108, color 0x22c0331d0a605, skip 479, color
  0x1288331d2a605, color 0x45b1adb208108], branch [skip 7, skip 7, color 0x32c0231d0ae05, color
  0x540ada33a9900, color 0x4a28e2aa0db10, color 0x592499c95b40d], branch [skip 7, skip 7, skip 7, color
  0x518adb33a9900, skip 479, color 0x4052986258c86], skip 7, skip 7, skip 7, skip 7, branch [], skip 479,
  branch [], branch [], skip 7], branch [branch [color 0x58d159c932000, color 0xd15b3129a00, color
  0x18324ba29d583, color 0x3ace313c29b04], branch [color 0x53424ba298583, color 0x2152da312b800, color
  0x3454ba298583, color 0x3c61b23c29304], branch [color 0x11d2db3129800, skip 479, color 0x2b515b492a000, color
  0x3861b13c2d304], branch [color 0x1351db4952000, color 0x523159c932000, color 0x5b5123492b800, color
  0x33d15b3152000], branch [color 0x13d1db2952000, color 0x5bd159a932000, color 0x2d15b312ba00, color
  0x2bb1b161ad404], branch [], branch [], branch [], branch [], branch [], branch []], branch [skip 7, branch
  [color 0x5d42813129a00, color 0x4a0394c985582, color 0x2a30db6082c86], branch [color 0x51c103312a180, color
  0x4d0394c985582, color 0x193b32b5b9c8a], branch [color 0x5a41033152180, color 0x5341034929a00, color
  0x9a833350a605], branch [color 0x5bc1032952180, color 0x52c1033129a00, color 0x4b0394c985582], branch [],
  branch [], branch [], branch [], branch []], branch [skip 7, skip 7, branch [color 0x301e613b29c04, color
  0x281c313c29b04, color 0x381c313c29b04], branch [color 0x4d9c313c29b04, color 0x52095b312ba00, color
  0x3d9c313c29b04], branch [color 0x4c31b139ac304, color 0x52895b312ba00, color 0x2c31b139ac304], branch [],
  branch [], branch [], branch [], branch []], branch [skip 7, skip 7, skip 7, branch [color 0x4db1c13b05404,
  skip 479, color 0x3de1b13c05304], branch [color 0x5291db33aa100, skip 479, color 0x2be1b14185304], branch [],
  skip 479, branch [], branch [], branch []], branch [skip 7, skip 7, skip 7, skip 7, branch [color
  0x53b1db29d2100, color 0x53b15a2933980, color 0x52b15b492ba00], branch [], branch [], branch [], branch [],
  branch []], branch [skip 7, skip 7, skip 7, skip 7, skip 7, branch [], branch [], branch [], branch [],
  branch []], skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, branch [], branch [], branch [], branch [],
  branch [], branch [], skip 7]

private def part42_208_1 (α : Type) (skip color : Nat → α) (branch : List α → α) : α :=
  branch [skip 95, branch [branch [color 0x44a9913b05404, color 0xb41d2312b800, color 0x49b14e2298583, skip 7,
  skip 7, skip 383, color 0x11b24e2298583, color 0xca9913c05304, skip 7], branch [color 0x41b14a22c0583, color
  0x984d0148a501, color 0x2341da312b800, skip 7, skip 7, skip 383, color 0x3929b43c01304, color 0x929b43c01304,
  skip 7], branch [color 0xdc1da312b800, color 0x1bc2db3129800, skip 7, skip 7, skip 383, color
  0x2893b13c01b04, color 0x3dc1db312a000, skip 7], branch [color 0x5c2bb13e01c04, color 0x1842da3129800, skip
  7, skip 7, skip 383, color 0x2b11b43c01304, color 0x3841da312b800, skip 7], branch [color 0x45a9b26401384,
  color 0x6291b15c05384, color 0x588250120cd01, skip 383, color 0x2d91b13c05304, color 0x608250120cd01, color
  0x29043c850a605], branch [skip 7, color 0x20c1da312b800, color 0x28c1da312b800, skip 383, color
  0x58c1aa3153800, color 0x3b2c31bc01304, color 0x48c1da312b800], branch [skip 7, skip 7, color
  0x39c2db3129800, skip 383, skip 383, color 0x31c2db3129800, color 0x4b41db412a000], branch [skip 7, skip 7,
  skip 7, skip 383, skip 383, color 0x2b13b13901b04, color 0x4a3b0481d3d82], skip 7, skip 7, skip 7, skip 7,
  skip 383, skip 383, branch [], branch [], branch [], skip 7], branch [branch [color 0xb1da312b800, color
  0x40b1da312b800, color 0x59d3b13901c04, skip 7, skip 7, skip 383, color 0x985d49b0a605, color 0x5d420655aa06,
  skip 7], branch [color 0xc194a21e0583, color 0x151bbbb01404, color 0x4c194a22e0583, skip 7, skip 7, skip 383,
  skip 383, skip 7], branch [color 0x20e2d15480a09, color 0x22dd498b2605, skip 7, skip 7, skip 383, skip 383,
  color 0xcd3b13c01b04, skip 7], branch [color 0x453b13e01c04, color 0x1832da3129800, skip 7, skip 7, skip 383,
  skip 383, skip 7], branch [color 0x15c9da312b800, color 0x35c9db492a000, color 0x2dc9db312a000, skip 383,
  skip 383, skip 383, color 0x45c9db312a000], branch [skip 7, color 0x2431da312b800, color 0x3ac9da4933800,
  skip 383, skip 383, skip 383], branch [skip 7, skip 7, color 0x39cadb3129800, skip 383, skip 383, skip 383],
  branch [skip 7, skip 7, skip 7, skip 383, skip 383, skip 383], skip 7, skip 7, skip 7, skip 7, skip 383, skip
  383, skip 383, skip 383, skip 7], branch [branch [color 0x4589da3153800, color 0x1389db312a000, skip 7, skip
  7, skip 383, skip 383, color 0x3c09db3152000, skip 7], branch [color 0x4009da3153800, color 0x2809da3153800,
  skip 7, skip 7, skip 383, skip 383, color 0x3809da3153800, skip 7], branch [color 0x4092db33a9800, color
  0x2062d15338a09, skip 7, skip 7, skip 383, skip 383, color 0x55cc060daa06, skip 7], branch [color
  0x1309da4933800, color 0x1c0adb3129800, color 0x3c09db2952000, skip 383, skip 383, color 0x3409db3152000,
  color 0x4c09db3152000], branch [skip 7, color 0x1c0ada3129800, color 0x3c09da2933800, skip 383, skip 383,
  color 0x3409da3153800, color 0x50c9da4133800], branch [skip 7, skip 7, color 0x2b09db492a000, skip 383, skip
  383, color 0x3289db3152000, color 0x4b09db412a000], branch [skip 7, skip 7, skip 7, skip 383, skip 383, skip
  383, color 0x4c09db3152000], skip 7, skip 7, skip 7, skip 7, skip 383, skip 383, skip 383, branch [], branch
  [], skip 7], branch [branch [color 0x9ba5b3151800, color 0x11bad33129800, skip 7, skip 7, skip 383, skip 383,
  color 0x3d11db33d2000, skip 7], branch [color 0x5831da3153800, color 0x1031d2312b800, skip 7, skip 7, skip
  383, skip 383, skip 7], branch [color 0x58b9d3312a000, color 0x42194e2298583, skip 7, skip 7, skip 383, skip
  383, skip 7], branch [color 0x15b1da3153800, color 0x121cd60299583, color 0x2da3515300a09, skip 383, skip
  383, skip 383, color 0x45d1db3152000], branch [skip 7, color 0x1c32d23129800, color 0x3c31d22933800, skip
  383, skip 383, skip 383], branch [skip 7, skip 7, color 0x2939d3312a000, skip 383, skip 383, skip 383],
  branch [skip 7, skip 7, skip 7, skip 383, skip 383, skip 383], skip 7, skip 7, skip 7, skip 7, skip 383, skip
  383, skip 383, skip 383, skip 7], branch [branch [color 0x41b25e3151800, color 0xe414a21e0583, skip 7, skip
  7, skip 383, skip 383, color 0x3d31da3153800, skip 7], branch [color 0x5c31da3153800, color 0x1431da312b800,
  skip 7, skip 7, skip 383, skip 383, skip 7], branch [color 0x58b1da312b800, color 0xc9a50120cd01, skip 7,
  skip 7, skip 383, skip 383, skip 7], branch [color 0x5b1da3153800, color 0x1db2da3129800, color
  0x3db1da2953800, skip 383, skip 383, skip 383, color 0x45b1da3153800], branch [skip 7, color 0x1c32da3129800,
  color 0x3c31da2953800, skip 383, skip 383, skip 383], branch [skip 7, skip 7, color 0x3ab1da3153800, skip
  383, skip 383, skip 383], branch [skip 7, skip 7, skip 7, skip 383, skip 383, skip 383], skip 7, skip 7, skip
  7, skip 7, skip 383, skip 383, skip 383, skip 383, skip 7], branch [branch [color 0x141a5b3151800, color
  0x1c12db33a9800, color 0x3411db4bd2000, skip 383, skip 383, skip 383, color 0x4c51db3152000], branch [skip 7,
  color 0x1cc316429b84, color 0x389a5b3151800, skip 383, skip 383, skip 383, color 0x48d1da4133800], branch
  [skip 7, skip 7, color 0x3b1adb4929800, skip 383, skip 383, skip 383, color 0x42d1db3152000], branch [skip 7,
  skip 7, skip 7, skip 383, skip 383, skip 383, color 0x4b51db4152000], skip 7, skip 7, skip 7, skip 7, skip
  383, skip 383, skip 383, skip 383, branch [], skip 7], branch [branch [color 0x15c1da4933800, color
  0x1dbadb3129800, color 0x3dc1db3152000, skip 383, skip 383, skip 383, color 0x45b9db3152000], branch [skip 7,
  color 0x1c3ada3129800, color 0x2459da4933800, skip 383, skip 383, skip 383], branch [skip 7, skip 7, color
  0x3941db312a000, skip 383, skip 383, skip 383], branch [skip 7, skip 7, skip 7, skip 383, skip 383, skip
  383], skip 7, skip 7, skip 7, skip 7, skip 383, skip 383, skip 383, skip 383, skip 7], branch [branch [color
  0x5c1da4933800, color 0x1d82da3129800, color 0x2581da4933800, skip 383, skip 383, skip 383, color
  0x4d81da4133800], branch [skip 7, color 0x1c02da3129800, color 0x2301da4933800, skip 383, skip 383, skip
  383], branch [skip 7, skip 7, color 0x2281da3153800, skip 383, skip 383, skip 383], branch [skip 7, skip 7,
  skip 7, skip 383, skip 383, skip 383], skip 7, skip 7, skip 7, skip 7, skip 383, skip 383, skip 383, skip
  383, skip 7], branch [branch [color 0x589db312a000, color 0xda2d15480a09, color 0x3d89db312a000, skip 383,
  skip 383, skip 383, color 0x4589db312a000], branch [skip 7, color 0x50ca50120cd01, color 0x60ca50120cd01,
  skip 383, skip 383, skip 383], branch [skip 7, skip 7, color 0x484304e1d3d82, skip 383, skip 383, skip 383],
  branch [skip 7, skip 7, skip 7, skip 383, skip 383, skip 383], skip 7, skip 7, skip 7, skip 7, skip 383, skip
  383, skip 383, skip 383, skip 7], branch [branch [skip 383, skip 383, skip 383, skip 383], branch [skip 383,
  skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383, skip 383], branch [skip 383, skip 383,
  skip 383, skip 383], branch [skip 383, skip 383, skip 383, skip 383], skip 383, skip 383, skip 383, skip 383,
  skip 383, branch []], branch [skip 7, branch [skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip
  383], branch [skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383], skip 383, skip 383, skip
  383, skip 383, skip 383], branch [skip 7, skip 7, branch [skip 383, skip 383, skip 383], branch [skip 383,
  skip 383, skip 383], branch [skip 383, skip 383, skip 383], skip 383, skip 383, skip 383, skip 383, skip
  383], branch [skip 7, skip 7, skip 7, branch [skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip
  383], skip 383, skip 383, skip 383, skip 383, skip 383], branch [skip 7, skip 7, skip 7, skip 7, branch [skip
  383, skip 383, skip 383], skip 383, skip 383, skip 383, skip 383, skip 383], branch [skip 7, skip 7, skip 7,
  skip 7, skip 7, skip 383, skip 383, skip 383, skip 383, skip 383], skip 7, skip 7, skip 7, skip 7, skip 7,
  skip 7, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 7]

private def part42_208_2 (α : Type) (skip color : Nat → α) (branch : List α → α) : α :=
  branch [skip 95, branch [branch [color 0xb1da312b800, color 0x40b1da312b800, color 0x40b1dc312a000, skip 7,
  skip 7, skip 479, color 0x5039b13c05304, color 0x855b13c01b04, skip 7], branch [color 0x5190c222c8583, color
  0x3190c222c8583, color 0x4990c222c8583, skip 7, skip 7, color 0x11d8c222c8583, color 0x5b5482625a806, skip
  7], branch [color 0x6558360a2806, color 0x1d828ca832085, skip 7, skip 7, skip 479, color 0x1580dc980a605,
  color 0xab9b13c05304, skip 7], branch [color 0x3490c3a298583, color 0x4e10c59298203, skip 7, skip 7, color
  0x2b39b13c05304, color 0x3439b13e05404, skip 7], branch [color 0x48138551a6582, color 0x48a064d181582, color
  0x2b10c3a498583, skip 479, color 0x310c3a298583, color 0x54b9b13c05304, color 0x4549db312a000], branch [skip
  7, color 0x482384e1d1582, color 0x41bdb13985404, color 0x29d4313c01b04, color 0x51bc313c01b04, color
  0x4e238481d1582], branch [skip 7, skip 7, color 0x1e3dd13b01c04, skip 479, color 0x533dd13c01b04, color
  0x4ba60481d1582], branch [skip 7, skip 7, skip 7, skip 479, color 0x2b39b13904304, color 0x1558d0320cd01],
  skip 7, skip 7, skip 7, skip 7, skip 479, branch [], branch [], branch [], skip 7], branch [branch [color
  0xc11b333d2000, color 0x1389b3312a000, skip 7, skip 7, skip 479, color 0x5109b333aa000, color
  0x3909b333d2000, skip 7], branch [color 0x400a323151800, color 0x2809b33152000, skip 7, skip 7, skip 383,
  skip 479, color 0x3809b33152000, skip 7], branch [color 0x40935b33a9800, color 0x28c1b23153800, skip 7, skip
  7, skip 383, skip 479, color 0x38c1b3312a000, skip 7], branch [color 0x140a323151800, color 0x1c0b5b3129800,
  color 0x3c09b32952000, skip 479, color 0x5409b3312a000, color 0x3409b33152000, color 0x4c09b33152000], branch
  [skip 7, color 0x1a8a323151800, color 0x3b09b22953800, skip 383, skip 479, color 0x3409b23153800, color
  0x4b09b44152000], branch [skip 7, skip 7, color 0x3a89b33152000, skip 383, skip 479, color 0x3289b33152000,
  color 0x4289b33152000], branch [skip 7, skip 7, skip 7, skip 383, skip 479, color 0x5409b3312a000, color
  0x4c09b33152000], skip 7, skip 7, skip 7, skip 7, skip 383, skip 479, branch [], branch [], branch [], skip
  7], branch [branch [color 0x9ba323151800, color 0x11bb533129800, skip 7, skip 7, skip 479, color
  0x59bb533129800, color 0x39d35b3151800, skip 7], branch [color 0x303a525131800, color 0x1c3aab0d1582, skip 7,
  skip 7, color 0x1b4c313c01b04, color 0x6018c62298583, skip 7], branch [color 0x30b9b5512a000, color
  0x4a18c62298583, skip 7, skip 7, skip 479, color 0x6218c62298583, skip 7], branch [color 0x48c02aa181582,
  color 0x58c02ad181582, color 0x30c02ad181582, skip 479, color 0x843aad181582, color 0x3539b33152000, color
  0x4843aad181582], branch [skip 7, color 0x1498c65298203, color 0x2c98c62498583, color 0x58d1b3312ba00, color
  0x39cc313c29b04, color 0x498c64298203], branch [skip 7, skip 7, color 0x4843aab1d1582, skip 479, color
  0x5043aab1d1582, color 0x4843aab1d1002], branch [skip 7, skip 7, skip 7, skip 479, color 0x5439b3312c200,
  color 0x498c64298203], skip 7, skip 7, skip 7, skip 7, skip 479, branch [], branch [], branch [], skip 7],
  branch [branch [color 0x41da323151800, color 0x29da323151800, skip 7, skip 7, skip 383, skip 479, color
  0x39da323151800, skip 7], branch [color 0x3418c222c8583, color 0x45b9b13885404, skip 7, skip 7, skip 479,
  color 0x3439b138ad404, skip 7], branch [color 0x30d9b2512b800, color 0x510dc81218d01, skip 7, skip 7, skip
  383, color 0x6218c222c8583, skip 7], branch [color 0x359b24953800, color 0x1b5a324929800, color
  0x3b59b22953800, skip 383, skip 479, color 0x3559b23153800, color 0x4b59b24153800], branch [skip 7, color
  0x350da01498d01, color 0xa588149a501, skip 479, color 0x609dc8120e501, color 0x298c222c8583], branch [skip 7,
  skip 7, color 0x2c98c224e0583, skip 383, color 0x1498c222e0583, color 0x160dd60c9a501], branch [skip 7, skip
  7, skip 7, skip 383, skip 479, color 0x130dca0a1e501], skip 7, skip 7, skip 7, skip 7, skip 383, skip 479,
  branch [], branch [], skip 7], branch [branch [color 0x141a5a4931800, color 0x2085d2120cd01, color
  0x3c49b33152000, skip 479, color 0x5411db33aa000, color 0x5c11b333d2000, color 0x5449db3152000], branch [skip
  7, color 0x18ca5a3129800, color 0x20c9b23153800, skip 383, skip 479, color 0x589a323151800, color
  0x489a5a4131800], branch [skip 7, skip 7, color 0x3ac9b33152000, skip 383, skip 479, color 0x105adc982a085,
  color 0x42c9db3152000], branch [skip 7, skip 7, skip 7, skip 383, skip 479, color 0x1b2dd13c01b04, color
  0x5349db4152000], skip 7, skip 7, skip 7, skip 7, skip 383, skip 479, branch [], branch [], branch [], skip
  7], branch [branch [color 0x34c0c3a298583, color 0x1340c3a298583, color 0x4883e4d181582, skip 479, color
  0x541db312ba00, color 0x5d39b33152000, color 0x4539db3152000], branch [skip 7, color 0x49c5b13881c04, color
  0x61c5b138a9c04, color 0x50c1db312ba00, color 0x2b41b138ad304, color 0x4359b1b8a9304], branch [skip 7, skip
  7, color 0x2c0a32b211b8a, skip 479, color 0x2b59c13885304, color 0x15058a0a64d01], branch [skip 7, skip 7,
  skip 7, skip 479, color 0x51bb5b3129a00, color 0x1559b138ac304], skip 7, skip 7, skip 7, skip 7, skip 479,
  branch [], branch [], branch [], skip 7], branch [branch [color 0xb4a43a298583, color 0x1448c3a298583, color
  0x2301b24953800, skip 383, skip 479, color 0x5d01b23153800, color 0x4d025a4131800], branch [skip 7, color
  0x2085d2120cd01, color 0x60858a121cd01, skip 479, color 0x18a588101a501, color 0x42b1b13c2d304], branch [skip
  7, skip 7, color 0x5e41c13b05c04, skip 383, color 0x2c35b13c01b04, color 0x4b1e0480d3d82], branch [skip 7,
  skip 7, skip 7, skip 383, skip 479, color 0x1634313c29b04], skip 7, skip 7, skip 7, skip 7, skip 383, skip
  479, branch [], branch [], skip 7], branch [branch [color 0x1320c3a298583, color 0x2d320360da806, color
  0x48c064d183d82, skip 383, skip 479, color 0x2d09b3312a000, color 0x4509db312a000], branch [skip 7, color
  0x95d2120cd01, color 0x6510d0120cd01, skip 479, color 0x2095d0100a501, color 0xd15d0120cd01], branch [skip 7,
  skip 7, color 0x38320360da806, skip 383, color 0x58348360da806, color 0x4e438481d6582], branch [skip 7, skip
  7, skip 7, skip 383, skip 479, color 0x4bc60481d3d82], skip 7, skip 7, skip 7, skip 7, skip 383, skip 479,
  branch [], branch [], skip 7], branch [branch [skip 479, color 0x2930c3a298583, color 0x5851b33152000, color
  0x3b49b13c2d304], branch [skip 383, skip 479, color 0x5b51b24953800, color 0x3c4db13c29b04], branch [skip
  383, skip 479, color 0x29d35b3129800, color 0x1540c3a298583], branch [skip 383, skip 479, color
  0x5b51a3492b800, color 0x33d1b33152000], branch [skip 383, skip 479, color 0x2d1db312ba00, color
  0x5bd1b32952000], skip 383, skip 479, branch [], branch [], branch [], branch []], branch [skip 7, branch
  [color 0x5141db312ba00, color 0x180d8a101cd01, color 0x600d8a121cd01], branch [skip 479, color
  0x2cd9b13c05304, color 0x6250d0120cd01], branch [skip 479, color 0x5341a3492ba00, color 0x3da9b13c2d304],
  branch [skip 479, color 0x52c1db312ba00, color 0x2bd9b161ac304], skip 479, branch [], branch [], branch [],
  branch []], branch [skip 7, skip 7, branch [skip 383, color 0x2c9c313c01b04, color 0x3c9c313c01b04], branch
  [skip 383, skip 479, color 0x3d9c313c29b04], branch [skip 383, skip 479, color 0x2c31b1b9a9304], skip 383,
  skip 479, branch [], branch [], branch []], branch [skip 7, skip 7, skip 7, branch [skip 383, skip 479, color
  0x3de1b13c05b04], branch [skip 383, skip 479, color 0x4b8614b1d3d82], skip 383, skip 479, branch [], branch
  [], branch []], branch [skip 7, skip 7, skip 7, skip 7, branch [skip 383, skip 479, color 0x529b5b3129a00],
  skip 383, skip 479, branch [], branch [], branch []], branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip
  383, skip 479, branch [], branch [], branch []], skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 383,
  skip 479, branch [], branch [], branch [], branch [], skip 7]

private def part42_208_3 (α : Type) (skip color : Nat → α) (branch : List α → α) : α :=
  branch [skip 95, skip 95, branch [branch [color 0x10b25c33a9800, color 0x58b45a3129800, color
  0x21345a33a9800, skip 7, skip 7, skip 383, skip 383, skip 7], branch [color 0x18b5ca3129800, color
  0x821d45181582, color 0x59bc093901c04, skip 7, skip 7, color 0x51bb093c01b04, color 0x31d4093b01c04, skip 7],
  branch [color 0x2bc093b01c04, color 0x19345a33a9800, skip 7, skip 7, skip 383, skip 383, skip 7], branch
  [color 0x3095cba298583, color 0x54bc093b01c04, skip 7, skip 7, skip 383, color 0x34bc093b01c04, skip 7],
  branch [color 0x2b15cbca98203, color 0x234c5a4929800, color 0x1cbc093b01c04, skip 383, skip 383, skip 383],
  branch [skip 7, color 0x5854093b01c04, color 0x183c093b01c04, skip 383, skip 383, color 0x150bd80d1ca01],
  branch [skip 7, skip 7, color 0x3021bc3981582, skip 383, skip 383], branch [skip 7, skip 7, skip 7, skip 383,
  skip 383], skip 7, skip 7, skip 7, skip 7, skip 383, skip 383, skip 383, skip 7], branch [branch [color
  0x410a5b33d1800, color 0x298a5b3151800, skip 7, skip 7, skip 383, skip 383, color 0x398a5b3151800, skip 7],
  branch [color 0x5b8a5b3151800, color 0x13c25b3129800, skip 7, skip 7, skip 383, skip 383, skip 7], branch
  [color 0x58c25b3129800, color 0xcaa10120cd01, skip 7, skip 7, skip 383, skip 383, skip 7], branch [color
  0x58c5a4931800, color 0x1d8c5a3129800, color 0x3d8c5a2931800, skip 383, skip 383, skip 383, color
  0x4d8c5a4131800], branch [skip 7, color 0x1c34da3129800, color 0x3c34da2931800, skip 383, skip 383, skip
  383], branch [skip 7, skip 7, color 0x3ab45a4931800, skip 383, skip 383, skip 383], branch [skip 7, skip 7,
  skip 7, skip 383, skip 383, skip 383], skip 7, skip 7, skip 7, skip 7, skip 383, skip 383, skip 383, skip
  383, skip 7], branch [branch [color 0x410a5b33d1800, color 0x298c5a3151800, skip 7, skip 7, skip 383, skip
  383, color 0x398c5a3151800, skip 7], branch [color 0x338c5a5131800, color 0x459cb13881c04, skip 7, skip 7,
  skip 383, color 0x359c3138a9c04, skip 7], branch [color 0xc01d45183d82, color 0x92a50120cd01, skip 7, skip 7,
  skip 383, color 0x1a035ab190b8a, skip 7], branch [color 0x30c5a4931800, color 0x1b0c5a4929800, color
  0x3b0c5a2931800, skip 383, skip 383, color 0x350c5a3151800, color 0x4b0c5a4131800], branch [skip 7, color
  0x122cd2ac98203, color 0x429c893b29c04, skip 383, color 0x3a9c313c09b04, color 0x129c313c09b04], branch [skip
  7, skip 7, color 0x461c893b01c04, skip 383, color 0x3c1b0c3c01304, color 0x141b0c3c01304], branch [skip 7,
  skip 7, skip 7, skip 383, skip 383, color 0x131c313909b04], skip 7, skip 7, skip 7, skip 7, skip 383, skip
  383, branch [], branch [], skip 7], branch [branch [color 0x59b45a3151800, color 0x11b4523129800, skip 7,
  skip 7, skip 383, skip 383, skip 7], branch [color 0x31bc525131800, color 0x241aab1d1582, skip 7, skip 7,
  skip 383, color 0x609dce2298583, skip 7], branch [color 0x321dcba298583, color 0x261dce029a583, skip 7, skip
  7, skip 383, skip 7], branch [color 0x4049aad181582, color 0x5841aad181582, color 0x3041aad181582, skip 383,
  skip 383, skip 383], branch [skip 7, color 0x121ace029a583, color 0x2a1dce061a583, skip 383, skip 383, color
  0x201ace4298583], branch [skip 7, skip 7, color 0x4841aab1d1582, skip 383, skip 383], branch [skip 7, skip 7,
  skip 7, skip 383, skip 383], skip 7, skip 7, skip 7, skip 7, skip 383, skip 383, skip 383, skip 7], branch
  [branch [color 0x59c5a4931800, color 0x1dcc5a3129800, color 0x259c5a4931800, skip 383, skip 383, skip 383,
  color 0x4d9c5a4131800], branch [skip 7, color 0x1c4a5b3129800, color 0x231c5a4931800, skip 383, skip 383,
  skip 383], branch [skip 7, skip 7, color 0x229c5a3151800, skip 383, skip 383, skip 383], branch [skip 7, skip
  7, skip 7, skip 383, skip 383, skip 383], skip 7, skip 7, skip 7, skip 7, skip 383, skip 383, skip 383, skip
  383, skip 7], branch [branch [color 0xb62cba298583, color 0x140acba298583, color 0x231c5a4931800, skip 383,
  skip 383, skip 383, color 0x4d1c5a4131800], branch [skip 7, color 0x120cd2ac98203, color 0x2b0dcaa1c0583,
  skip 383, skip 383, color 0x20dcac298203], branch [skip 7, skip 7, color 0x5e3c093b01c04, skip 383, skip 383,
  color 0x163a560a1cd01], branch [skip 7, skip 7, skip 7, skip 383, skip 383, color 0x163cb43c09304], skip 7,
  skip 7, skip 7, skip 7, skip 383, skip 383, skip 383, branch [], skip 7], branch [branch [color
  0x2b45cbca98203, color 0x1342cba298583, color 0x233c5a4931800, skip 383, skip 383, skip 383], branch [skip 7,
  color 0x485c313881c04, color 0x63dc090329c04, skip 383, skip 383, color 0x43dcb10409b04], branch [skip 7,
  skip 7, color 0x5e44b13881c04, skip 383, skip 383], branch [skip 7, skip 7, skip 7, skip 383, skip 383], skip
  7, skip 7, skip 7, skip 7, skip 383, skip 383, skip 383, skip 7], branch [branch [color 0x2c25cbca98203,
  color 0x1322cba298583, color 0x5c22cba298583, skip 383, skip 383, skip 383], branch [skip 7, color
  0x4841841cd1582, color 0x4db12db908508, skip 383, skip 383, color 0x4a418401d3d82], branch [skip 7, skip 7,
  color 0x32c6259d08605, skip 383, skip 383], branch [skip 7, skip 7, skip 7, skip 383, skip 383], skip 7, skip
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

private def tree42_208 (α : Type) (skip color : Nat → α) (branch : List α → α) : α :=
  branch [(part42_208_0 α skip color branch), (part42_208_1 α skip color branch), (part42_208_2 α skip color
  branch), skip 95, (part42_208_3 α skip color branch), skip 95, skip 95, skip 95, branch [branch [branch
  [color 0x3b10dc4bb1800, color 0x3410d94bd2000, color 0x3410db4baa000, skip 383, skip 383, skip 383, color
  0x4b50dc4132000], branch [skip 7, skip 103, color 0x3418834929800, skip 383, skip 383, skip 383, color
  0x4c18833151800], skip 95, skip 95, skip 7, skip 7, skip 7, skip 7, skip 383, skip 383, skip 95, skip 95,
  branch [], skip 7], branch [branch [color 0xd995c4bb2000, color 0x15c0da4933800, color 0x35b8db492a000, skip
  383, skip 383, skip 383, color 0x4db8dc4132000], branch [skip 7, color 0x143b023151800, color
  0x1c39033429800, skip 383, skip 383, skip 383], branch [skip 7, skip 7, color 0x34595b4baa000, skip 383, skip
  383, skip 383], branch [skip 7, skip 7, skip 7, skip 383, skip 383, skip 383], skip 7, skip 7, skip 7, skip
  7, skip 383, skip 383, skip 383, skip 383, skip 7], branch [branch [color 0x5b8dc4931800, color
  0x35b8da4951800, color 0x1db8db3129800, skip 383, skip 383, skip 383, color 0x4db8dc4131800], branch [skip 7,
  color 0x143b5a4931800, color 0x1c395b3429800, skip 383, skip 383, skip 383], branch [skip 7, skip 7, color
  0x1c3b5a3129800, skip 383, skip 383, skip 383], branch [skip 7, skip 7, skip 7, skip 383, skip 383, skip
  383], skip 7, skip 7, skip 7, skip 7, skip 383, skip 383, skip 383, skip 383, skip 7], skip 95, skip 95,
  branch [branch [skip 383, skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383, skip 383],
  skip 95, skip 95, branch [skip 383, skip 383, skip 95, skip 95], skip 383, skip 383, skip 95, skip 95, skip
  383, branch []], branch [skip 7, branch [skip 383, skip 383, skip 383], branch [skip 383, skip 103, skip
  383], branch [skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383], skip 383, skip 383, skip
  383, skip 383, skip 383], branch [skip 7, skip 7, skip 103, branch [skip 383, skip 103, skip 383], branch
  [skip 383, skip 383, skip 383], skip 383, skip 383, skip 383, skip 383, skip 383], skip 95, skip 95, branch
  [skip 7, skip 7, skip 7, skip 7, skip 7, skip 383, skip 383, skip 95, skip 95, skip 383], skip 7, skip 7,
  skip 7, skip 7, skip 7, skip 7, skip 383, skip 383, skip 95, skip 95, skip 383, skip 383, skip 7], branch
  [branch [branch [color 0xc195b33d1800, color 0x1348da4933800, color 0x3448db492a000, skip 383, skip 383, skip
  383, color 0x4c10db33d2000], branch [skip 7, skip 103, color 0x1c48833129800, skip 383, skip 383, skip 383,
  color 0x4c18833151800], skip 95, skip 95, skip 7, skip 7, skip 7, skip 7, skip 383, skip 383, skip 95, skip
  95, branch [], skip 7], branch [branch [color 0x2cd9b138a9c04, color 0x1340da4933800, color 0x1342d3a498583,
  skip 383, skip 383, skip 383, color 0x4538db3152000], branch [skip 7, color 0x13205a80b1b8a, color
  0x3505a2028cd01, skip 383, skip 383, color 0x29a032b09538a], branch [skip 7, skip 7, color 0x4dd01cd416587,
  skip 383, skip 383, color 0x1341b138a9b04], branch [skip 7, skip 7, skip 7, skip 383, skip 383, color
  0x1659b13881b04], skip 7, skip 7, skip 7, skip 7, skip 383, skip 383, skip 383, branch [], skip 7], branch
  [branch [color 0x294515300a09, color 0x235e2b091b8a, color 0x140ad3a498583, skip 383, skip 383, skip 383,
  color 0x4518db3152000], branch [skip 7, color 0x3240328091b8a, color 0x30d2a0118cd01, skip 383, skip 383,
  color 0x2a305ab091b8a], branch [skip 7, skip 7, color 0x51b05ab091b8a, skip 383, skip 383, color
  0x40ba5b6082c86], branch [skip 7, skip 7, skip 7, skip 383, skip 383, color 0x4b5d0481d3d82], skip 7, skip 7,
  skip 7, skip 7, skip 383, skip 383, skip 383, branch [], skip 7], skip 95, skip 95, branch [branch [skip 383,
  skip 383, skip 383, color 0x3050db3152000], branch [skip 383, skip 383, skip 383, color 0x33d0db3151800],
  skip 95, skip 95, branch [skip 383, skip 383, skip 95, skip 95], skip 383, skip 383, skip 95, skip 95, branch
  [], branch []], branch [skip 7, branch [skip 383, skip 383, color 0x3ad9b13c29b04], branch [skip 383, skip
  103, color 0x3c29b13c29b04], branch [skip 383, skip 383, color 0x620ad0120cd01], branch [skip 383, skip 383,
  skip 383], skip 383, skip 383, skip 383, branch [], branch []], branch [skip 7, skip 7, skip 103, branch
  [skip 383, skip 103, color 0x2352a2050ce01], branch [skip 383, skip 383, skip 383], skip 383, skip 383, skip
  383, branch [], branch []], skip 95, skip 95, branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 383, skip
  383, skip 95, skip 95, branch []], skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 383, skip 383, skip
  95, skip 95, branch [], branch [], skip 7], branch [branch [branch [color 0xd9bdb3151800, color
  0x15cb5a3153800, color 0x35cbd3492a000, skip 383, skip 383, skip 383, color 0x45cbdb3152000], branch [skip 7,
  color 0x141b023151800, color 0x184bd33129800, skip 383, skip 383, skip 383], branch [skip 7, skip 7, color
  0x344bd2492c000, skip 383, skip 383, skip 383], branch [skip 7, skip 7, skip 7, skip 383, skip 383, skip
  383], skip 7, skip 7, skip 7, skip 7, skip 383, skip 383, skip 383, skip 383, skip 7], branch [branch [color
  0xb1bd54931800, color 0x48a42aa181582, color 0x58a42ad181582, skip 383, skip 383, skip 383, color
  0x4353d54932000], branch [skip 7, color 0x48242aa181582, color 0x50242ac981582, skip 383, skip 383, color
  0x209ce4298203], branch [skip 7, skip 7, color 0x1489ce5298203, skip 383, skip 383, color 0x489ce4298203],
  branch [skip 7, skip 7, skip 7, skip 383, skip 383, color 0x4b242a81d1582], skip 7, skip 7, skip 7, skip 7,
  skip 383, skip 383, skip 383, branch [], skip 7], branch [branch [color 0x305c2ad181582, color
  0x1343d24931800, color 0x1b43d54929800, skip 383, skip 383, skip 383], branch [skip 7, color 0x485c2aa181582,
  color 0x1209ce029a583, skip 383, skip 383, color 0x2009ce4298583], branch [skip 7, skip 7, color
  0x14b1ce5298203, skip 383, skip 383], branch [skip 7, skip 7, skip 7, skip 383, skip 383], skip 7, skip 7,
  skip 7, skip 7, skip 383, skip 383, skip 383, skip 7], branch [branch [color 0x309c2ad081582, color
  0x3b01524bb1800, color 0x589c2ad081582, skip 383, skip 383, skip 383], branch [skip 7, color 0x6249ce029a583,
  color 0x63c1b1062d404, skip 383, skip 383, color 0x13b1b1042d304], branch [skip 7, skip 7, color
  0x501c2ac881582, skip 383, skip 383], branch [skip 7, skip 7, skip 7, skip 383, skip 383], skip 7, skip 7,
  skip 7, skip 7, skip 383, skip 383, skip 383, skip 7], branch [branch [color 0x30c4aad181582, color
  0x5044aa8981582, color 0x50c4aaa181582, skip 383, skip 383, skip 383], branch [skip 7, color 0x5044aa8981582,
  color 0x51c4aaa181582, skip 383, skip 383, color 0x2823dab091b8a], branch [skip 7, skip 7, color
  0x5044aaa181582, skip 383, skip 383], branch [skip 7, skip 7, skip 7, skip 383, skip 383], skip 7, skip 7,
  skip 7, skip 7, skip 383, skip 383, skip 383, skip 7], branch [branch [skip 383, skip 383, skip 383, skip
  383], branch [skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383], branch [skip 383, skip
  383, skip 383], branch [skip 383, skip 383, skip 383], skip 383, skip 383, skip 383, skip 383, skip 383],
  branch [skip 7, branch [skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383], branch [skip
  383, skip 383, skip 383], branch [skip 383, skip 383, skip 383], skip 383, skip 383, skip 383, skip 383,
  branch []], branch [skip 7, skip 7, branch [skip 383, skip 383], branch [skip 383, skip 383], branch [skip
  383, skip 383], skip 383, skip 383, skip 383, skip 383], branch [skip 7, skip 7, skip 7, branch [skip 383,
  skip 383], branch [skip 383, skip 383], skip 383, skip 383, skip 383, skip 383], branch [skip 7, skip 7, skip
  7, skip 7, branch [skip 383, skip 383], skip 383, skip 383, skip 383, skip 383], branch [skip 7, skip 7, skip
  7, skip 7, skip 7, skip 383, skip 383, skip 383, skip 383], skip 7, skip 7, skip 7, skip 7, skip 7, skip 7,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 7], skip 95, branch [branch [branch [skip 383, skip
  383, skip 383, skip 383], branch [skip 383, skip 383, skip 383, skip 383], skip 95, skip 95, branch [skip
  383, skip 383, skip 95, skip 95], skip 383, skip 383, skip 95, skip 95, skip 383, branch []], branch [skip 7,
  branch [skip 383, skip 383, skip 383], branch [skip 383, skip 103, skip 383], branch [skip 383, skip 383,
  skip 383], branch [skip 383, skip 383, skip 383], skip 383, skip 383, skip 383, skip 383, skip 383], branch
  [skip 7, skip 7, skip 103, branch [skip 383, skip 103, skip 383], branch [skip 383, skip 383, skip 383], skip
  383, skip 383, skip 383, skip 383, skip 383], skip 95, skip 95, branch [skip 7, skip 7, skip 7, skip 7, skip
  7, skip 383, skip 383, skip 95, skip 95, skip 383], skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 383,
  skip 383, skip 95, skip 95, skip 383, skip 383, skip 7], branch [branch [branch [skip 383, skip 383, skip
  383, skip 383], branch [skip 383, skip 383, skip 383, skip 383], skip 95, skip 95, branch [skip 383, skip
  383, skip 95, skip 95], skip 383, skip 383, skip 95, skip 95, skip 383, branch []], branch [skip 7, branch
  [skip 383, skip 383, skip 383], branch [skip 383, skip 103, skip 383], branch [skip 383, skip 383, skip 383],
  branch [skip 383, skip 383, skip 383], skip 383, skip 383, skip 383, skip 383, branch []], branch [skip 7,
  skip 7, skip 103, branch [skip 383, skip 103, skip 383], branch [skip 383, skip 383, skip 383], skip 383,
  skip 383, skip 383, skip 383, branch []], skip 95, skip 95, branch [skip 7, skip 7, skip 7, skip 7, skip 7,
  skip 383, skip 383, skip 95, skip 95, branch []], skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 383,
  skip 383, skip 95, skip 95, skip 383, branch [], skip 7], branch [branch [branch [skip 383, skip 383, skip
  383, skip 383], branch [skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383], branch [skip
  383, skip 383, skip 383], branch [skip 383, skip 383, skip 383], skip 383, skip 383, skip 383, skip 383, skip
  383], branch [skip 7, branch [skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383], branch
  [skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383], skip 383, skip 383, skip 383, skip
  383, branch []], branch [skip 7, skip 7, branch [skip 383, skip 383], branch [skip 383, skip 383], branch
  [skip 383, skip 383], skip 383, skip 383, skip 383, skip 383], branch [skip 7, skip 7, skip 7, branch [skip
  383, skip 383], branch [skip 383, skip 383], skip 383, skip 383, skip 383, skip 383], branch [skip 7, skip 7,
  skip 7, skip 7, branch [skip 383, skip 383], skip 383, skip 383, skip 383, skip 383], branch [skip 7, skip 7,
  skip 7, skip 7, skip 7, skip 383, skip 383, skip 383, skip 383], skip 7, skip 7, skip 7, skip 7, skip 7, skip
  7, skip 383, skip 383, skip 383, skip 383, skip 383, skip 7], branch [branch [branch [skip 383, skip 383,
  skip 383, skip 383], branch [skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383], branch
  [skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383], skip 383, skip 383, skip 383, skip
  383, skip 383], branch [skip 7, branch [skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383],
  branch [skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383], skip 383, skip 383, skip 383,
  skip 383, branch []], branch [skip 7, skip 7, branch [skip 383, skip 383], branch [skip 383, skip 383],
  branch [skip 383, skip 383], skip 383, skip 383, skip 383, skip 383], branch [skip 7, skip 7, skip 7, branch
  [skip 383, skip 383], branch [skip 383, skip 383], skip 383, skip 383, skip 383, skip 383], branch [skip 7,
  skip 7, skip 7, skip 7, branch [skip 383, skip 383], skip 383, skip 383, skip 383, skip 383], branch [skip 7,
  skip 7, skip 7, skip 7, skip 7, skip 383, skip 383, skip 383, skip 383], skip 7, skip 7, skip 7, skip 7, skip
  7, skip 7, skip 383, skip 383, skip 383, skip 383, skip 383, skip 7], skip 95, skip 95, branch [branch [skip
  383, skip 383, skip 95, skip 95, skip 383, skip 383], branch [skip 383, skip 383, skip 383, skip 383, skip
  383], branch [skip 383, skip 383, skip 383, skip 383, skip 383], skip 95, skip 95, branch [skip 383, skip
  383, skip 95, skip 95, skip 383], branch [skip 383, skip 383, skip 95, skip 95, skip 383], skip 383, skip
  383, skip 95, skip 95, skip 383, skip 383, skip 383], branch [skip 7, branch [skip 383, skip 383, skip 383,
  skip 383, skip 383], branch [skip 383, skip 383, skip 383, skip 383, skip 383], skip 95, skip 95, branch
  [skip 383, skip 383, skip 95, skip 95, skip 383], branch [skip 383, skip 383, skip 95, skip 95, skip 383],
  skip 383, skip 383, skip 95, skip 95, skip 383, skip 383, branch []], branch [skip 7, skip 7, branch [skip
  383, skip 383, skip 383, skip 383], branch [skip 383, skip 103, skip 383, skip 383], branch [skip 383, skip
  383, skip 383, skip 383], branch [skip 383, skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip
  383, skip 383], skip 383, skip 383, skip 383, skip 383, skip 383, skip 383], branch [skip 7, skip 7, skip 7,
  skip 103, branch [skip 383, skip 103, skip 383, skip 383], branch [skip 383, skip 383, skip 383, skip 383],
  branch [skip 383, skip 383, skip 383, skip 383], skip 383, skip 383, skip 383, skip 383, skip 383, skip 383],
  skip 95, skip 95, branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, branch [skip 383, skip 383, skip
  95, skip 95], skip 383, skip 383, skip 95, skip 95, skip 383, skip 383], branch [skip 7, skip 7, skip 7, skip
  7, skip 7, skip 7, skip 7, skip 383, skip 383, skip 95, skip 95, skip 383, skip 383], skip 7, skip 7, skip 7,
  skip 7, skip 7, skip 7, skip 7, skip 7, skip 383, skip 383, skip 95, skip 95, skip 383, skip 383, skip 383,
  skip 7]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 35000000 in
private def checked42_208 := need_of_tree (42,208) tree42_208 (by decide +kernel)

private def part42_642_0 (α : Type) (skip color : Nat → α) (branch : List α → α) : α :=
  branch [branch [branch [color 0xb291a3129800, color 0x13299a312b800, color 0x2419325132800, color
  0x1b291a3129800, color 0x3b211aa959800, color 0x5b211ab121800, color 0xb500a9a8a305, color 0x5419323932800,
  color 0x4b211ab159800], branch [color 0x3211b3129800, skip 15, color 0x40291b3129800, color 0x10219c4932800,
  color 0x38291b3129800, color 0x18211b3129800, color 0x30291b3129800, color 0x50291b3129800, color
  0x48291b3129800], branch [skip 15, color 0x18211b3129800, color 0x30211ac931800, color 0x58211ab121800, color
  0x180d339098203, color 0x50211ab931800, color 0x50211ac931800], branch [skip 15, skip 15, color
  0x30a91b4929800, color 0x18a11b3129800, color 0x289932d132000, color 0x38a91b3129800, color 0x48a91b3129800],
  skip 15, skip 15, branch [skip 15, skip 15, color 0x341922c932000, color 0x1c211ad131800, color
  0x5c291b3129800, color 0x48d339098203, color 0x48d13c098203], skip 15, skip 15, skip 15, branch [color
  0x1ba11aa931800, color 0x5ba91b3129800, color 0x28d339098203, skip 15], branch [], branch [], branch [],
  branch [], skip 15, skip 15], branch [branch [color 0x43a11b3129800, skip 15, color 0x2ba11b3129800, color
  0x2b211c3129800, color 0x1b808c521bd82, skip 15, skip 15], branch [color 0x10229b33a9800, color
  0x5849b1390d404, color 0x58211b3129800, color 0x184e613b09c04, color 0x3849e43d09304, color 0x215d4b9098583,
  color 0x104e613b09c04], branch [skip 15, color 0x1ca11b3129800, color 0x21499a4c33800, color 0x59229b33a9800,
  skip 639, color 0x51c1423931800, color 0x51499a4c33800], branch [skip 15, color 0x24598b1d08285, color
  0x25d339098203, color 0x625d4b9098203, color 0x4c03bc8254582], skip 15, branch [skip 15, skip 15, color
  0x2cdd5b9098203, color 0x5c211b3129a00, color 0x4dd339098203, color 0x5ad4b9098203], skip 15, skip 15, skip
  15, branch [color 0x5aa11b3129a00, color 0x2dd339098203, skip 15], branch [], branch [], branch [], skip 15,
  skip 15], branch [branch [color 0x3b11a3129800, color 0xc311a3129800, color 0x45b91b3129800, color
  0x15b19a312b800, color 0x2db91b3129800, skip 479, color 0x35b91b3129800, color 0x54311c3129800, color
  0x4db11c3129800], branch [color 0x1b391a312b800, skip 15, color 0x24311a312b800, color 0x5598bc8a53d82, color
  0x2b391a312b800, color 0x21852390e0583, color 0x1b388cd21bd82, color 0x54311a312b800, color 0x4db88cd21b802],
  branch [skip 15, color 0x11ba1b312b800, color 0x31b91b492a000, skip 479, color 0x29b91b312a000, color
  0x51b91b312a000, color 0x49b91b312a000], branch [skip 15, skip 15, color 0x20311a312b800, color
  0x10399a312b800, color 0x28311a312b800, color 0x50391b312a000, color 0x48391b312a000], skip 15, skip 15,
  branch [skip 15, skip 15, color 0x34391b492a000, color 0x14399b312a000, skip 479, skip 639, color
  0x4c391b312a000], skip 15, skip 15, skip 15, branch [color 0x12b99b312a000, skip 479, color 0x2bb11c312a000,
  skip 15], branch [], skip 479, branch [], branch [], skip 15, skip 15], branch [branch [color 0x3598c9d0a285,
  color 0x5a4d4b9098203, color 0x4d1da1d0c901, color 0x18563163a9c04, color 0xb580a9a8a305, color
  0x21cd4a10e0583, color 0x4598b1d0a285], branch [skip 15, color 0x50598b1d0a285, color 0x2d6313d81c04, color
  0x19521b33a9800, skip 639, skip 655, color 0x49519b33aa000], branch [skip 15, color 0x451b63d81404, color
  0x11d80b1d0a285, color 0x604a4b9098583, color 0xd98b1d2a605], skip 15, branch [skip 15, skip 15, color
  0x3d6315901c04, color 0x59d142312b980, skip 639, color 0x2d98b1d0a285], skip 15, skip 15, skip 15, branch
  [color 0x1b53bcd239582, color 0x2bb1b16185404, skip 15], branch [], branch [], branch [], skip 15, skip 15],
  branch [branch [color 0x9b9325131800, color 0x14399b312a000, color 0x14d99a4933800, color 0x1cb91b3129800,
  color 0x51599a53b4000, color 0x593a9b3429800, skip 655, color 0x54b91c4931800], branch [color 0xcd24b9098583,
  color 0x30391a4931800, color 0xc34c330d990d, color 0xce4015300d89, color 0x60524b9098583, color
  0x4258986092c86], branch [color 0x560a4b9298583, color 0x58b91b3129800, color 0x151da520e101, color
  0x509932512b980, color 0x62054b909a583, color 0x455a986258c86], branch [color 0x30c11a4931800, color
  0x150a4ba298583, color 0x1de285a0d101, color 0x5c190b312ba00, color 0x3b14193c29b04, color 0x50a4b9298583],
  branch [color 0x5b1943492a000, color 0x30d24b9098583, color 0xde505a65101, color 0x511ac2312b980, color
  0x10d24b9098583, color 0x10d4bc298203], branch [color 0x34391c4931800, color 0x358d4b9298203, color
  0x3d6314929c04, color 0x5219325133980, color 0x5c391b3129a00, color 0x15d6313929c04], branch [color
  0x1b591a4931800, color 0x5d1934492a000, color 0x35391c4931800, skip 655], branch [color 0x5b1ab1492ba00,
  color 0x6039da520e101, color 0x230d4b9298583], branch [color 0x531932492b980, color 0x3016313d29c04, color
  0x4da986258c86], branch [color 0x5399322933980, color 0x5ab91b3129a00, skip 655], branch [], branch [],
  branch [], branch [], branch []], branch [branch [skip 15, color 0x14329a312b800, color 0xcb11a3159800, color
  0x30418b150a285, color 0x589a2392e0503, color 0x21329c33aa000, skip 655, color 0x54b11a315b800], branch
  [color 0xb254b9098203, color 0x59b11a315b800, color 0x509a2392e0583, color 0x5bb11c3129a00, color
  0x634a239098583, color 0x9a2392e0583], branch [skip 15, color 0x58b11a312b800, color 0x261d2390a0583, color
  0x261d2390a0583, color 0x10a80b1d42285, color 0x61d2390a0583], skip 15, branch [color 0x59329a312b800, color
  0x209d4b90e0203, color 0x355ba4bcb5582, color 0x58a54b9098203, color 0x109d4b90e0203, color 0x4d5bbc8235582],
  branch [color 0x32411a4933800, color 0x65a54b9098203, color 0x159d4a20e0583, color 0x25cd239098583, color
  0x5a411b312ba00, color 0x59d4b90e0203], branch [color 0x15319a315b800, color 0x25311a312b800, color
  0x2039d21c8d101, skip 655], branch [color 0x58b11c3129a00, color 0x32be313d29c04, color 0x201d4b90e2583],
  branch [color 0x63400b1509a85, color 0x303e313d29c04, skip 751], branch [color 0x3039d05c8d101, color
  0x5ab11c312ba00, skip 655], branch [], branch [], branch [], branch [], branch []], branch [branch [skip 15,
  skip 15, color 0x9019b33aa000, color 0x31029c4baa000, color 0x1182b45129800, skip 479, skip 655, color
  0x54811b312a000], branch [skip 15, color 0x59811b312a000, color 0x4056613b01c04, skip 479, color
  0x63124b9098583, color 0x1056613b01c04], branch [skip 15, color 0x58311b312a000, color 0x2c06613b29c04, color
  0x4c01e13b2d404, color 0x60154b9098203, color 0x1406613b29c04], skip 15, skip 15, branch [color
  0x5c011b312a000, color 0x2dd6313901c04, color 0x35954b9098203, color 0x4dd1b13905404, skip 479, color
  0x1356613901b04], branch [color 0x15019b312a000, skip 479, color 0x35011b312a000, skip 655], branch [skip
  479, color 0x3a86613d29b04, color 0x20154b909a583], branch [color 0x4c51e13b05404, color 0x3c01e23d29304,
  skip 751], branch [color 0x4bd1b16185404, skip 479, skip 655], branch [], skip 479, branch [], branch [],
  branch []], branch [skip 15, skip 15, skip 15, branch [color 0x18c91a4931800, color 0x58919b33aa000, skip
  639, skip 655], branch [color 0x1549994932000, color 0x25129b33aa000, skip 639, skip 655], branch [color
  0x11ca9b3129800, skip 479, skip 639, skip 655], branch [color 0x13499c4932000, color 0x52491a4933800, color
  0x5b491b492a000, skip 655], branch [], branch [], branch [], skip 639, skip 655, branch []], branch [skip 15,
  skip 15, skip 15, branch [color 0x5d191b312ba00, skip 639, skip 751], branch [color 0x9581218b1285, color
  0x50a339298583, color 0x65324b9098583], branch [color 0x5219324933980, color 0x5b191b492ba00, skip 655],
  branch [], branch [], branch [], branch [], branch []], branch [skip 15, skip 15, skip 15, skip 15, branch
  [color 0x61180b1d0a285, skip 735, skip 751], branch [color 0x63180b2509a85, color 0x1836313d81c04, skip 655],
  branch [], branch [], skip 735, skip 751, branch []], branch [skip 15, skip 15, skip 15, skip 15, skip 15,
  branch [color 0x1a400b1d0a285, skip 479, skip 655], branch [], skip 479, skip 735, branch [], branch []],
  skip 15, skip 15, skip 15, branch [skip 15, skip 15, skip 15, skip 15, branch [color 0x4dbe316129c04, color
  0x53a1324933980, color 0x5b411b492ba00], branch [], branch [], branch [], skip 639, branch []], skip 15, skip
  15, skip 15, skip 15, skip 15, branch [branch [], branch [], branch [], skip 639, skip 15], branch [], branch
  [], branch [], branch [], branch [], skip 15, skip 15]

private def part42_642_1 (α : Type) (skip color : Nat → α) (branch : List α → α) : α :=
  branch [skip 95, branch [branch [color 0x1c383ad0cbd82, color 0x9c243312b800, color 0x1bc2c33129800, color
  0x41a94a6304b84, color 0x34380ad24bd82, skip 383, color 0x54380ad24bd82, skip 655, color 0x4c3d0ad24b802],
  branch [color 0x5bb0d524bd82, skip 15, color 0x23429a3129800, color 0x1db80d524bd82, color 0x4b380d524bd82,
  skip 383, color 0x1b380d524bd82, skip 655, color 0x4db80d024bd82], branch [skip 15, color 0x346093a098583,
  color 0x483b0d524bd82, skip 383, skip 639, skip 655, color 0x483b0d524b802], branch [skip 15, skip 15, color
  0x49b83d50cbd82, skip 383, skip 639, skip 655, color 0x49bb3d50cb802], skip 15, skip 15, branch [skip 15,
  skip 15, color 0x31c2a34929800, skip 383, skip 383, skip 639, color 0x49c2c33129800], skip 15, skip 15, skip
  15, branch [skip 383, skip 383, skip 639, skip 15], skip 383, skip 383, skip 639, branch [], skip 15, skip
  15], branch [skip 255, branch [color 0x1a1093a098583, skip 15, color 0x24329a3129800, color 0x2a1093a098583,
  color 0x3b4a9a3129800, skip 383, skip 383, skip 383], branch [skip 15, color 0x11ca1b3129800, color
  0x314a9b4ba9800, skip 383, skip 383, skip 399, color 0x514a9b33a9800], branch [skip 15, skip 15, color
  0x304a1b4929800, skip 383, skip 383, skip 383], skip 15, skip 15, branch [skip 15, skip 15, color
  0x31caa34929800, skip 383, skip 383, skip 383], skip 15, skip 15, skip 15, branch [skip 383, skip 383, skip
  15], skip 383, skip 383, skip 383, skip 15, skip 15], skip 255, branch [branch [color 0x939b451b2000, color
  0x11ba9b3129800, color 0x11b21c4931800, color 0x3139b449aa000, skip 383, skip 383, skip 399, color
  0x5139b449b2000], branch [skip 15, color 0x103a1b3129800, color 0x2e1893a098583, color 0x18321c3129800, skip
  383, skip 383, skip 383], branch [skip 15, color 0x42194b9098203, color 0x2a1893a098583, color
  0x361a13a098583, skip 383, skip 383, skip 383], skip 15, branch [color 0x2c18cb9098203, color
  0x1b128c49aa000, color 0x3c118a29b3800, skip 383, skip 383, skip 383], branch [color 0x43c80ab253d82, color
  0x12b1c24933800, color 0x2939c3312a000, skip 383, skip 383, skip 383], branch [color 0x2c9893a098583, color
  0x1231c24933800, color 0x31bac34929800, skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383,
  skip 383], branch [skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383], branch [skip 383,
  skip 383, skip 383], skip 383, skip 383, skip 383, skip 383, skip 383], branch [branch [skip 15, color
  0x29c21b3159800, color 0x1321c33d9800, color 0x11a093a098583, skip 383, skip 383, skip 399, color
  0x49b21c3159800], branch [skip 15, color 0x13b29a3129800, color 0x2c2093a098583, color 0x1bb29a3129800, skip
  383, skip 383, skip 383], branch [skip 15, skip 15, color 0x2618a390a0583, color 0x26192390a0583, skip 383,
  skip 383, skip 383], skip 15, skip 15, branch [color 0x43d80cd233d82, color 0x1329a3129800, color
  0x3ab19231db800, skip 383, skip 383, skip 383], branch [color 0x2da0cb9098203, color 0x241b24933800, color
  0x1a329a3129800, skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383, skip 383], branch [skip
  383, skip 383, skip 383], branch [skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383], skip
  383, skip 383, skip 383, skip 383, skip 383], branch [branch [skip 15, skip 15, color 0x39029b33a9800, color
  0x31829a4929800, skip 383, skip 383, skip 399, color 0x49829b3129800], branch [skip 15, skip 15, color
  0x403b04d203d82, color 0x13821b3129800, skip 383, skip 383, skip 383], branch [skip 15, skip 15, color
  0x40bb04d203d82, color 0x38321b3129800, skip 383, skip 383, skip 383], skip 15, skip 15, skip 15, branch
  [color 0x423b04d483d82, color 0x3c029b3129800, color 0x32029a4929800, skip 383, skip 383, skip 383], branch
  [skip 383, skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383], branch [skip 383, skip 383,
  skip 383], branch [skip 383, skip 383, skip 383], skip 383, skip 383, skip 383, skip 383, skip 383], branch
  [skip 15, skip 15, skip 15, branch [skip 383, skip 383, skip 383, skip 399], branch [skip 383, skip 383, skip
  383, skip 399], branch [skip 383, skip 383, skip 383, skip 399], branch [skip 383, skip 383, skip 383, skip
  399], skip 383, skip 383, skip 383, skip 383, skip 399, branch []], branch [skip 15, skip 15, skip 15, skip
  15, branch [skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383], branch [skip 383, skip 383,
  skip 383], skip 383, skip 383, skip 383, skip 383, skip 383], branch [skip 15, skip 15, skip 15, skip 15,
  skip 15, branch [skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383], skip 383, skip 383,
  skip 383, skip 383, skip 383], branch [skip 15, skip 15, skip 15, skip 15, skip 15, skip 15, branch [skip
  383, skip 383, skip 383], skip 383, skip 383, skip 383, skip 383, skip 383], skip 15, skip 15, skip 15, skip
  15, branch [skip 15, skip 15, skip 15, skip 15, branch [skip 383, skip 383, skip 383], skip 383, skip 383,
  skip 383, skip 383, skip 383], skip 15, skip 15, skip 15, skip 15, skip 15, branch [skip 383, skip 383, skip
  383, skip 383, skip 15], skip 383, skip 383, skip 383, skip 383, skip 383, skip 15, skip 15]

private def tree42_642 (α : Type) (skip color : Nat → α) (branch : List α → α) : α :=
  branch [(part42_642_0 α skip color branch), (part42_642_1 α skip color branch), branch [skip 95, branch
  [branch [skip 255, color 0x5990cb90d8203, skip 271, color 0x2990a390e0583, color 0x11d8a390e0583, skip 655,
  color 0x4de03c8253d82], skip 255, branch [skip 15, color 0x439b13d85404, skip 639, skip 655, color
  0x49e03c80d3d82], skip 15, branch [skip 15, skip 15, color 0x2c90db9098203, skip 479, skip 639, color
  0x49203c8253d82], skip 15, skip 15, skip 15, branch [skip 479, skip 639, skip 15], skip 479, skip 639, branch
  [], skip 15, skip 15], branch [skip 255, branch [color 0x39c022b0d3d82, skip 271, color 0x4c51c93b04c04,
  color 0x61c02cd20bd82, skip 655, color 0x1451c93b2cc04], branch [color 0x5210cb9098203, skip 271, color
  0x509e129ab2085, skip 479, skip 655, color 0x4c382c8256582], branch [skip 271, color 0x1518cba098583, color
  0x1b0a85d0e101, color 0x58c19b312ba00, color 0x18462cd263d82, color 0x48462cd263802], branch [skip 271, color
  0x23c02cb253d82, color 0x4bc02cb253d82, skip 479, color 0x53c02cb253d82, color 0x4bc62cb253802], branch [skip
  271, color 0x3598cb9098203, color 0x3c9b1492d404, skip 479, color 0x5c319c312ba00, skip 655], skip 271,
  branch [color 0x5b11b449ab200, skip 639, skip 655], branch [skip 479, color 0x3cd1c93b04c04, skip 655],
  branch [skip 479, color 0x5ab99c492b200, skip 655], skip 479, branch [], branch [], skip 655, branch []],
  branch [skip 255, branch [color 0x5439b13885404, skip 271, color 0x4c01b138ad404, skip 479, skip 655, color
  0x1439b138ad404], branch [skip 15, skip 271, color 0x2618a390a0583, skip 383, skip 655, color
  0x4c303c8253d82], skip 15, branch [skip 271, color 0x50dda3ce0901, color 0x355824bcb5582, skip 383, skip 735,
  skip 751], branch [skip 271, color 0x2598cb90e0203, color 0x55a0cb9098203, skip 383, skip 479, skip 655],
  skip 271, branch [skip 479, skip 735, skip 655], branch [skip 383, skip 735, skip 655], branch [skip 383,
  skip 479, skip 655], skip 383, skip 479, skip 735, skip 655, branch []], branch [skip 255, branch [skip 15,
  skip 271, color 0x255dd5298901, skip 479, skip 655, color 0x483e04d203d82], branch [skip 15, skip 271, color
  0x49b8055083d82, skip 383, skip 655, color 0x49b804d083d82], skip 15, skip 15, branch [skip 271, color
  0x4938055203d82, color 0x4a38055483d82, skip 383, skip 479, skip 655], skip 271, branch [skip 479, color
  0x54b8055203d82, skip 655], branch [skip 383, skip 735, skip 655], branch [skip 383, skip 479, skip 655],
  skip 383, skip 479, branch [], skip 655, branch []], skip 255, branch [skip 15, skip 15, skip 15, branch
  [color 0x5d119c4bab200, skip 639, skip 655], branch [skip 479, skip 639, skip 655], branch [skip 479, color
  0x5b119b4c2ba00, skip 655], skip 479, branch [], skip 639, skip 655, skip 655], branch [skip 15, skip 15,
  skip 15, skip 15, branch [skip 383, skip 639, skip 655], branch [skip 383, skip 479, skip 655], skip 383,
  skip 479, skip 639, skip 655, skip 751], branch [skip 15, skip 15, skip 15, skip 15, skip 15, branch [skip
  383, skip 479, skip 655], skip 383, skip 479, skip 639, skip 655, branch []], skip 15, skip 15, skip 15,
  branch [skip 15, skip 15, skip 15, skip 15, branch [skip 383, skip 479, color 0x5b419b492ba00], skip 383,
  skip 479, branch [], skip 639, skip 655], skip 15, skip 15, skip 15, skip 15, skip 15, branch [skip 383, skip
  479, branch [], skip 639, skip 15], skip 383, skip 479, branch [], skip 639, branch [], skip 15, skip 15],
  skip 95, branch [skip 95, skip 95, branch [skip 255, skip 255, skip 255, skip 15, branch [skip 15, skip 15,
  color 0x2c95db9098203, skip 383, skip 383], skip 15, skip 15, skip 15, branch [skip 383, skip 15], skip 383,
  skip 383, skip 15, skip 15], skip 255, branch [skip 255, skip 255, branch [skip 15, skip 271, skip 271, skip
  383, skip 383], skip 15, branch [skip 271, skip 271, color 0x291d8ba498583, skip 383, skip 383], branch [skip
  255, skip 255, color 0x5592cb9098203, skip 383, skip 255], skip 271, skip 271, branch [skip 383, skip 383],
  branch [skip 383, skip 383], skip 383, skip 383, skip 383, skip 383], branch [skip 255, skip 255, branch
  [skip 15, skip 271, skip 271, skip 383, skip 383], skip 15, skip 15, branch [skip 255, skip 255, color
  0x2592cb9098203, skip 383, skip 383], skip 271, skip 271, branch [skip 383, skip 383], branch [skip 383, skip
  383], skip 383, skip 383, skip 383, skip 383], skip 255, skip 255, branch [skip 15, skip 15, skip 15, skip
  15, branch [skip 383, skip 383], skip 271, skip 383, skip 383, skip 383, skip 383], branch [skip 15, skip 15,
  skip 15, skip 15, skip 15, branch [skip 383, skip 367], skip 383, skip 383, skip 383, skip 383], skip 15,
  skip 15, skip 15, branch [skip 15, skip 15, skip 15, skip 15, skip 255, skip 383, skip 383, skip 255, skip
  255], skip 15, skip 15, skip 15, skip 15, skip 15, branch [skip 383, skip 383, skip 383, skip 15], skip 383,
  skip 383, skip 383, skip 383, skip 15, skip 15], skip 95, skip 95, skip 95, branch [skip 255, branch [skip
  255, skip 255, branch [skip 15, skip 255, skip 255, skip 383, skip 383], skip 15, branch [skip 111, skip 111,
  color 0x30452cba61582, skip 383, skip 111], skip 255, skip 255, skip 255, branch [skip 383, skip 383], branch
  [skip 383, skip 255], skip 383, skip 383, skip 383, skip 383], skip 95, skip 255, skip 255, branch [skip 15,
  skip 15, skip 15, skip 15, branch [skip 383, skip 111], skip 255, skip 383, skip 383, skip 383, skip 383],
  skip 95, skip 15, skip 15, skip 15, skip 255, skip 15, skip 15, skip 15, skip 15, skip 15, branch [skip 383,
  skip 95, skip 255, skip 15], skip 383, skip 95, skip 383, skip 383, skip 15, skip 15], skip 255, branch [skip
  255, skip 255, branch [skip 15, branch [skip 111, skip 111, color 0x1531cba098583, skip 383, skip 255],
  branch [skip 255, skip 255, color 0x4b5c3aa4d3d82, skip 383, skip 383], skip 255, skip 255, skip 255, branch
  [skip 383, skip 255], skip 383, skip 383, skip 255, skip 255], branch [skip 15, branch [skip 255, skip 255,
  color 0x581c22c8d3d82, skip 383, skip 255], branch [skip 255, skip 255, color 0x531c3a8a53d82, skip 383, skip
  383], skip 255, skip 255, branch [skip 383, skip 383], branch [skip 383, skip 383], skip 383, skip 383, skip
  383, skip 383], branch [skip 15, skip 255, branch [skip 111, skip 111, color 0x5044ba8a53d82, skip 383, skip
  367], skip 255, skip 255, branch [skip 383, skip 255], branch [skip 383, skip 383], skip 383, skip 383, skip
  383, skip 383], skip 15, skip 255, branch [skip 111, skip 111, skip 111, skip 111, skip 255, skip 383, skip
  111, skip 255, skip 111], branch [skip 255, skip 255, skip 255, branch [skip 383, skip 255], skip 255, skip
  383, skip 383, skip 383, skip 383], skip 255, skip 255, skip 255, skip 255, skip 255, branch [skip 383, skip
  383, skip 255, skip 255], skip 255, skip 383, skip 383, skip 383, skip 255, skip 255, skip 255], branch [skip
  255, skip 255, branch [skip 15, skip 111, branch [skip 111, skip 111, color 0x4559313881c04, skip 383, skip
  383], skip 255, skip 255, skip 255, branch [skip 383, skip 255], skip 383, skip 383, skip 255, skip 255],
  branch [skip 15, skip 15, branch [skip 111, skip 111, color 0x214d4b8a98203, skip 383, skip 383], skip 255,
  skip 255, skip 271, branch [skip 383, skip 383], skip 383, skip 383, skip 383, skip 383], branch [skip 15,
  skip 15, skip 111, skip 255, skip 255, skip 271, branch [skip 383, skip 367], skip 383, skip 383, skip 383,
  skip 383], skip 15, skip 15, skip 111, branch [skip 111, skip 111, skip 111, skip 111, skip 255, skip 383,
  skip 111, skip 383, skip 111], skip 255, skip 255, skip 255, skip 271, branch [skip 383, skip 383, skip 367,
  skip 367], branch [skip 383, skip 383, skip 383, skip 383], skip 255, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383], skip 95, skip 95, skip 255, skip 255, skip 255, branch [skip 15, skip 15, skip 15, skip
  15, skip 15, skip 15, skip 15, skip 111, branch [skip 383, skip 111, skip 255, skip 111], skip 255, skip 383,
  skip 383, skip 383, skip 255, skip 255, skip 255], skip 95, skip 95, skip 15, skip 15, skip 15, skip 15, skip
  15, skip 255, skip 15, skip 15, skip 15, skip 15, skip 15, skip 15, skip 15, skip 255, skip 383, skip 383,
  skip 95, skip 95, skip 255, skip 255, skip 15, skip 15]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 35000000 in
private def checked42_642 := need_of_tree (42,642) tree42_642 (by decide +kernel)

private def tree42_84 (α : Type) (skip color : Nat → α) (branch : List α → α) : α :=
  branch [branch [branch [branch [color 0xb19323142800, color 0x2b19323142800, color 0x2319323142800, skip 7,
  skip 7, color 0x5319223142800, color 0x53b1913b2d404, color 0x13502c9d5a085, skip 7], skip 770, skip 3, skip
  3, skip 15, skip 15, branch [skip 7, skip 7, color 0x3b1932a942000, color 0x51a132b141800, skip 770, color
  0x3d31913b2d404, skip 15], skip 3, skip 7, skip 7, skip 7, skip 3, branch [], skip 770, branch [], skip 3,
  skip 15, skip 7], branch [branch [color 0x5589913b05404, skip 3, skip 7, skip 3, color 0x2b51423129800, skip
  3, skip 15, skip 7], branch [color 0x922b333a9800, color 0x28a1333141800, color 0x40a1333141800, skip 7, skip
  7, color 0x50b1223129800, color 0x30a1333141800, color 0x30c9913b0d404, skip 7], branch [skip 3, skip 15,
  color 0x5949b13b05404, skip 7, skip 7, color 0x3949b13b05404, color 0x3149b13b05404, skip 7], skip 3, skip 3,
  skip 15, skip 15, branch [skip 7, skip 7, color 0x454991398d404, color 0x51a1333129a00, color
  0x3b4c113d09b04, skip 15], skip 3, skip 7, skip 7, skip 7, skip 3, branch [], branch [], skip 3, skip 15,
  skip 7], branch [branch [color 0x5b9323129800, color 0xdb1423129800, color 0x45b9333129800, skip 7, skip 7,
  color 0x55b141b12a000, color 0x35b9333129800, color 0xb59913c05304, skip 7], skip 866, skip 3, skip 3, skip
  15, skip 15, branch [skip 7, skip 7, color 0x2b3933492a000, color 0x3509913b05404, skip 866, color
  0x3b0d913d01b04, skip 15], skip 3, skip 7, skip 7, skip 7, skip 3, branch [], skip 866, branch [], skip 3,
  skip 15, skip 7], branch [branch [color 0xbb1323141800, color 0x2989333142000, skip 7, skip 7, color
  0x518931b142000, color 0x518933312a000, color 0x3989333142000, skip 7], branch [color 0x4009323141800, color
  0x2809333142000, skip 7, skip 7, color 0x1009b33142000, color 0x200933312a000, color 0x3809333142000, skip
  7], branch [color 0x92b333a9800, color 0x28c1333142000, skip 7, skip 7, color 0x5091b333a9000, color
  0x5092b1b3aa000, color 0x3892b333aa000, skip 7], branch [color 0x100c323141800, color 0x1809333129800, color
  0x3809332941800, color 0x1809323141800, color 0x5009233129800, color 0x3009333141800, color 0x4009333141800],
  branch [skip 7, color 0x3289434952000, color 0x3c09332952000, color 0x10b1b23143800, color 0x2289333142000,
  color 0x30943333c2000, color 0x4c09333152000], branch [skip 7, skip 7, color 0x2c0933312a000, color
  0x1289b33142000, color 0x510ab1b12a000, color 0x3289333142000, color 0x4289333142000], branch [skip 7, skip
  7, skip 7, color 0x5409333141800, color 0x520931b142000, color 0x540933312a000, color 0x4c09333142000], skip
  7, skip 7, skip 7, skip 7, branch [], branch [], branch [], branch [], branch [], skip 7], branch [skip 3,
  branch [skip 15, color 0x1381ddba84908, skip 7, skip 7, color 0xce4295300d89, color 0x3411b63b15404, skip 7],
  branch [skip 15, color 0x25611e10c258b, skip 7, skip 7, color 0x50d932312b980, color 0xd611e10c258b, skip 7],
  skip 15, branch [skip 7, color 0x1c5913b29c04, color 0x4195b139ad404, color 0x50d9333129a00, color
  0x3b1c113c2d304, color 0x4315b1bb2c104], branch [skip 7, skip 7, color 0x5901ddba84908, color
  0x515ab2312b980, color 0x3b1d913c05304, color 0x131d913c05304], branch [skip 7, skip 7, skip 7, color
  0x5259323143980, color 0x5439333129a00, color 0x13580a0a04d01], skip 7, skip 7, skip 7, skip 7, branch [],
  branch [], branch [], branch [], skip 7], branch [skip 3, skip 3, branch [skip 15, skip 15, skip 7, skip 7,
  color 0x50b2b233a9900, color 0x549a5ab091b8a, skip 7], skip 15, skip 15, branch [skip 7, skip 7, color
  0x2c9b0a24e0583, color 0x249b0a22e0583, color 0x149b0a22e0583, color 0x15080a0c86501], branch [skip 7, skip
  7, skip 7, color 0x52343233c1900, color 0x1db4113901b04, color 0x13080a0c86501], skip 7, skip 7, skip 7, skip
  7, branch [], branch [], branch [], branch [], skip 7], branch [skip 3, skip 3, skip 3, skip 15, skip 15,
  skip 15, branch [skip 7, skip 7, skip 7, color 0x5432c333a9900, color 0x523143312a180, color
  0x15b1913905304], skip 7, skip 7, skip 7, skip 7, branch [], branch [], branch [], branch [], skip 7], skip
  3, skip 3, skip 3, skip 3, skip 15, skip 15, skip 15, skip 15, branch [skip 7, skip 7, skip 7, skip 7, branch
  [color 0x53b1b329c2100, color 0x53b1322943980, color 0x53b1332943a00], branch [], branch [], branch [],
  branch [], skip 15], skip 3, skip 7, skip 7, skip 7, skip 7, skip 7, skip 3, branch [], branch [], branch [],
  branch [], skip 3, skip 15, skip 7], skip 770, skip 95, branch [skip 95, branch [branch [color
  0x10b24433a9800, color 0x58c2333129800, color 0x41324433a9800, skip 7, skip 7, color 0x5038913b01c04, color
  0x853113b01c04, skip 7], skip 770, skip 3, skip 3, skip 15, skip 15, branch [skip 7, skip 7, color
  0x453c913985404, color 0x433c913d01b04, skip 15], skip 3, skip 7, skip 7, skip 7, skip 3, branch [], skip 3,
  skip 15, skip 7], branch [branch [color 0x410b4233d1800, skip 870, skip 7, skip 7, color 0x9953233c1800, skip
  870, color 0x398d323141800, skip 7], branch [color 0x438a333141800, color 0x2c123333c1800, skip 7, skip 7,
  color 0x21953333aa000, color 0x3c35323141800, skip 7], branch [color 0x5c0a333129800, color 0x364c22a098583,
  skip 7, skip 7, color 0x10b5aa9ab0085, color 0x3c353230a9800, skip 7], branch [skip 882, skip 882, color
  0x3c0a332941800, color 0xdb4323151800, skip 882, color 0x340a333141800, skip 882], branch [skip 7, color
  0x1c34b23129800, color 0x3c34b22941800, color 0x2435323129800, color 0x34153233c1800, color 0x5434b23141800],
  branch [skip 7, skip 7, color 0x3ab4323151800, color 0x40b113b01c04, color 0x32c5323141800, color
  0x42b4b23141800], branch [skip 7, skip 7, skip 7, color 0x458b103909b04, color 0x5234223129800, color
  0x4234b23141800], skip 7, skip 7, skip 7, skip 7, branch [], branch [], branch [], branch [], skip 7], skip
  866, branch [skip 3, skip 3, branch [skip 15, skip 15, skip 7, skip 7, color 0x649da62298583, skip 7], skip
  15, skip 15, branch [skip 7, skip 7, color 0x3c1c916305404, color 0x3c1b113b04c04, skip 882], branch [skip 7,
  skip 7, skip 7, color 0x523c333129a00, color 0x159b11390cb04], skip 7, skip 7, skip 7, skip 7, branch [],
  branch [], branch [], skip 7], skip 866, skip 3, skip 3, skip 3, skip 3, skip 15, skip 15, skip 15, skip 15,
  branch [skip 7, skip 7, skip 7, skip 7, branch [color 0x43d311618d304, skip 866], branch [], skip 866, branch
  [], skip 15], skip 3, skip 7, skip 7, skip 7, skip 7, skip 7, skip 3, branch [], skip 866, branch [], skip 3,
  skip 15, skip 7], skip 95, skip 95, branch [branch [branch [color 0x3c10b333c1800, color 0x3410b14bc2000,
  color 0x3410c34baa000, color 0x1418b33141800, color 0x5410b1b3c2000, color 0x5410b333aa000, color
  0x4c10b333c2000], skip 774, skip 95, skip 95, skip 7, skip 7, skip 7, skip 7, branch [], skip 774, skip 95,
  skip 95, branch [], skip 7], branch [branch [color 0x3c10b333c1800, color 0x1438b33142000, color
  0x35b8c3492a000, color 0x1438b33141800, color 0x5438b1b142000, color 0x5458a3312b800, color 0x4c38b33142000],
  branch [skip 7, color 0x103b323141800, color 0x18413333a9800, color 0x503b31b142000, color 0x50412333a9800,
  color 0x48413333c1800], branch [skip 7, skip 7, color 0x32c1434bd2000, color 0x54193233d1000, color
  0x22c13333c2000, color 0x4b593443d2000], branch [skip 7, skip 7, skip 7, color 0x52c11333c1800, color
  0x513b31b12a000, color 0x4ac13333c2000], skip 7, skip 7, skip 7, skip 7, branch [], branch [], branch [],
  branch [], skip 7], branch [branch [color 0x418b33142000, color 0x3418b24943800, skip 882, color
  0xc193333c2000, color 0x5418b1b142000, color 0x5418a3312b800, color 0x4c18b33142000], branch [skip 7, color
  0x143b323141800, color 0x1c39333429800, color 0x541931b3c2000, color 0x54193333aa000, color 0x4c193333c2000],
  branch [skip 7, skip 7, color 0x1abb323141800, color 0x41b0903829b04, color 0x52bb223141800, color
  0x4c1b323153800], branch [skip 7, skip 7, skip 7, color 0x358913829b04, color 0x529b31b142000, color
  0x4a9c333142000], skip 7, skip 7, skip 7, skip 7, branch [], branch [], branch [], branch [], skip 7], skip
  95, skip 95, branch [skip 786, skip 786, skip 95, skip 95, branch [color 0xbdc332942000, skip 786, skip 95,
  skip 95], branch [], skip 786, skip 95, skip 95, branch [], skip 786], branch [skip 7, branch [color
  0x5d4331b142000, color 0x5d41233429800, color 0x33c13333c1800], branch [color 0x1543313141800, skip 103,
  color 0x35413333c2000], branch [color 0x51c1333429000, color 0x5d4331b12a000, color 0x35413333aa000], branch
  [color 0x53c1332c51000, color 0x53c331a942000, color 0x52c13333aa000], branch [], branch [], branch [],
  branch [], branch []], branch [skip 7, skip 7, skip 103, branch [color 0x6580ccca51582, skip 103, color
  0x3184333129800], branch [color 0x42b12a9d32085, color 0x538331a942000, color 0x5284233129800], branch [],
  branch [], branch [], branch [], branch []], skip 95, skip 95, branch [skip 7, skip 7, skip 7, skip 7, skip
  7, branch [], branch [], skip 95, skip 95, branch []], skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, branch
  [], branch [], skip 95, skip 95, branch [], branch [], skip 7], skip 770, branch [skip 3, skip 3, branch
  [skip 15, skip 15, branch [skip 7, skip 7, color 0x1549b62298583, color 0x5a9bb33154200, color
  0x549b64298203], skip 774, skip 7, skip 7, skip 7, skip 7, branch [], skip 774, branch [], skip 7], branch
  [skip 15, skip 15, branch [skip 7, skip 7, color 0x581c4ac8d1582, color 0x35c1913b04984, color
  0x45e1343b29904], skip 99, skip 7, skip 7, skip 7, skip 7, branch [], skip 99, branch [], skip 7], branch
  [skip 15, skip 15, branch [skip 7, skip 7, color 0x34e1a62298583, color 0x1ce02622c9d83, color
  0x4e1a62298583], skip 870, skip 7, skip 7, skip 7, skip 7, branch [], skip 870, branch [], skip 7], skip 15,
  skip 15, branch [skip 7, skip 7, skip 119, skip 786, branch [color 0x53c3322943980, skip 786], branch [],
  skip 786, branch [], skip 786], branch [skip 7, skip 7, skip 7, skip 111, branch [color 0x4c3111b9ad304, skip
  111], branch [], skip 111, branch [], skip 111], branch [skip 7, skip 7, skip 7, skip 7, branch [color
  0x52c13333a9900, skip 882], branch [], skip 882, branch [], skip 882], branch [skip 7, skip 7, skip 7, skip
  7, skip 7, branch [], branch [], branch [], branch []], skip 7, skip 7, skip 7, skip 7, skip 7, skip 7,
  branch [], branch [], branch [], branch [], branch [], skip 7], skip 770, skip 95, skip 95, skip 3, skip 3,
  skip 3, skip 3, skip 3, skip 3, skip 15, skip 15, skip 15, skip 15, skip 15, skip 15, branch [skip 7, skip 7,
  skip 7, skip 7, skip 7, skip 7, branch [branch [], skip 770, skip 95, skip 95], branch [], skip 770, skip 95,
  skip 95, branch [], skip 15], skip 3, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 3, branch
  [], skip 770, skip 95, skip 95, branch [], skip 3, skip 15, skip 7]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 35000000 in
private def checked42_84 := need_of_tree (42,84) tree42_84 (by decide +kernel)

private def tree168_336 (α : Type) (skip color : Nat → α) (branch : List α → α) : α :=
  branch [branch [branch [branch [color 0x9965312a000, color 0x8196530aa000, skip 806, skip 7, skip 7, color
  0x18216530a9800, skip 806, color 0x30d9813b2cc04, skip 7], skip 31, branch [color 0x18a16530a9800, color
  0x30996248d3000, color 0x3c1965290a000, color 0x20996530aa000, color 0x40b222298583, color 0x240b4a2298583,
  color 0x4c1965310a000], skip 774, skip 31, skip 31, skip 7, skip 7, skip 7, skip 7, branch [], skip 774, skip
  31, skip 31, branch [], skip 7], branch [branch [color 0x2da163b0d1800, color 0x45a163b0d1800, skip 7, skip
  7, skip 1631, color 0x352163b0d1800, color 0x562ca91c0a105, skip 7], skip 863, branch [color 0x182163b0a9800,
  color 0x302163c8d1800, color 0x382163a8d1800, skip 1631, color 0x502163b0d1800, color 0x5339a4bb29404, color
  0x402163b0d1800], skip 863, branch [skip 7, skip 7, color 0x3b2163a8d2000, skip 383, skip 863, color
  0x3b51b4bd29404, color 0x4b2163c0d2000], branch [skip 7, skip 7, skip 7, skip 383, skip 863, skip 415, color
  0x4c2163b0d2000], skip 7, skip 7, skip 7, skip 7, skip 383, skip 863, branch [], branch [], branch [], skip
  7], branch [branch [color 0x18a14530a9800, skip 870, skip 7, skip 7, skip 415, skip 870, color
  0x328984bb15404, skip 7], skip 31, branch [color 0x821553129800, color 0x58216530a9800, color
  0x40216530a9800, skip 7, skip 7, skip 383, skip 383, skip 7], branch [color 0x10a1d5312b800, color
  0x18a1553159800, skip 7, skip 7, skip 383, skip 383, color 0x38a1553159800, skip 7], branch [color
  0x1da16530a9800, color 0x35c16248d1800, color 0x3da16528d9800, skip 383, skip 383, skip 383, color
  0x45a16530d9800], branch [skip 7, color 0x2141e530aa000, color 0x2941e530aa000, skip 383, skip 383, skip
  383], branch [skip 7, skip 7, color 0x39a16528d9800, skip 383, skip 383, skip 383], branch [skip 7, skip 7,
  skip 7, skip 383, skip 383, skip 383], skip 7, skip 7, skip 7, skip 7, skip 383, skip 383, skip 383, skip
  383, skip 7], branch [skip 31, skip 870, branch [color 0x1009c530aa000, color 0x30094548a9800, color
  0x28094530a9800, skip 383, skip 415, skip 1734, color 0x40094530a9800], skip 870, branch [skip 7, skip 7,
  color 0x3b096528c2000, skip 383, skip 383, skip 415, color 0x4b094540aa000], skip 870, skip 7, skip 7, skip
  7, skip 7, skip 383, skip 383, skip 415, skip 870, branch [], skip 7], skip 31, skip 31, branch [skip 31,
  branch [color 0x580965312a000, color 0x40316530a9800, skip 7, skip 7, skip 383, skip 383, skip 7], branch
  [color 0xd816530a9800, color 0x15826530ab800, color 0x2d816530aa000, skip 383, skip 383, skip 383, color
  0x45816530aa000], branch [skip 7, color 0x1401e530aa000, color 0x2c016530a9800, skip 383, skip 383, skip
  383], branch [skip 7, skip 7, color 0x3a8165310a000, skip 383, skip 383, skip 383], branch [skip 7, skip 7,
  skip 7, skip 383, skip 383, skip 383], skip 7, skip 7, skip 7, skip 7, skip 383, skip 383, skip 383, skip
  383, skip 7], skip 31, skip 31, branch [branch [skip 383, skip 383, skip 31, skip 31], branch [skip 383, skip
  383, skip 383, skip 383], branch [skip 383, skip 383, skip 383, skip 383], skip 31, skip 31, skip 383, skip
  383, skip 383, skip 31, skip 31, branch []], branch [skip 7, branch [skip 383, skip 383, skip 383], branch
  [skip 383, skip 383, skip 383], skip 31, skip 31, skip 383, skip 383, skip 31, skip 31, skip 383], branch
  [skip 7, skip 7, branch [skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 39], branch [skip
  383, skip 383, skip 383], skip 383, skip 383, skip 383, skip 383, skip 383], branch [skip 7, skip 7, skip 7,
  skip 39, branch [skip 383, skip 383, skip 39], skip 383, skip 383, skip 383, skip 383, skip 383], skip 31,
  skip 31, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 383, skip 383, skip 383, skip 31, skip 31, skip
  383, skip 7], skip 767, skip 6, skip 6, skip 95, skip 95, branch [skip 6, skip 6, branch [skip 31, skip 31,
  skip 6, skip 6, branch [color 0x4b12a62298583, color 0x5b12a62298583, skip 6, skip 383, skip 6, skip 383],
  skip 767, branch [skip 7, skip 7, color 0x2492c992a0583, skip 383, skip 383], skip 6, skip 7, skip 7, skip 7,
  skip 6, skip 383, skip 6, skip 383, skip 7], skip 31, skip 31, branch [skip 38, skip 38, branch [color
  0x344da1a2c0583, skip 767, skip 7, skip 7, skip 383, skip 7], branch [color 0x2c4da1a2c0583, color
  0x134aa1a2c0583, skip 230, skip 383, skip 230, skip 383], skip 767, branch [skip 7, skip 7, color
  0x2b1da2a4c0583, skip 383, skip 383], skip 230, skip 7, skip 7, skip 7, skip 7, skip 383, skip 230, skip 383,
  skip 7], skip 38, skip 38, skip 102, branch [branch [skip 383, skip 102, skip 383, skip 102], branch [skip
  383, skip 383, skip 383], skip 102, branch [skip 383, skip 383, skip 383], skip 102, skip 383, skip 102, skip
  383, skip 102, skip 383], skip 767, branch [skip 7, skip 7, branch [skip 383, skip 110], branch [skip 383,
  skip 383], branch [skip 383, skip 383], skip 383, skip 383, skip 383, skip 383], skip 102, branch [skip 7,
  skip 7, skip 7, skip 7, branch [skip 383, skip 110], skip 383, skip 383, skip 383, skip 383], skip 102, skip
  7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 383, skip 102, skip 383, skip 102, skip 383, skip 7], skip 6,
  skip 6, skip 6, skip 31, skip 31, skip 31, skip 95, skip 6, skip 6, skip 6, skip 6, branch [branch [skip 383,
  skip 6, skip 95, skip 6, skip 31, skip 6], branch [skip 383, skip 383, skip 383, skip 31, skip 31], skip 6,
  skip 95, skip 6, skip 31, skip 6, skip 383, skip 6, skip 95, skip 6, skip 31, skip 6, skip 383], skip 767,
  branch [skip 7, skip 7, branch [skip 383, skip 14, skip 31, skip 14], branch [skip 383, skip 103, skip 383,
  skip 383], branch [skip 383, skip 110, skip 383, skip 110], skip 31, skip 31, skip 383, skip 383, skip 383,
  skip 31, skip 31, skip 383], skip 6, skip 95, skip 6, skip 31, skip 6, skip 7, skip 7, skip 7, skip 6, skip
  7, skip 6, skip 7, skip 6, skip 383, skip 6, skip 95, skip 6, skip 31, skip 6, skip 383, skip 7]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 35000000 in
private def checked168_336 := need_of_tree (168,336) tree168_336 (by decide +kernel)

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1.H3 := by
  intro key h
  rw [group3_eq] at h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact checked42_148
  · exact checked42_208
  · exact checked42_642
  · exact checked42_84
  · exact checked168_336
