import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2

/-! Check the finite inside-star colorings. -/

open OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2

namespace E19InsideZeroBalanced

private def part82_140_0 (α : Type) (skip color : Nat → α) (branch : List α → α) : α :=
  branch [branch [color 0x244b862299583, color 0x42d0060499203, color 0x1ac0b2b1cbd82, color 0x638dc214b9d01,
  skip 799, color 0x2ab09ab183d82, skip 799, skip 799, skip 799, color 0x12b09ab1c3d82, skip 7, skip 7, skip 7,
  skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 383, color 0x54ae33153a00, skip 799, skip 799, color
  0x634d3b30d2a00, color 0x43a0c61489d01, color 0x4ba0b60489d01, color 0x62d3ca2498583, color 0x45ba313b0c184,
  skip 799, skip 799, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7], branch [color 0x1acb822061583, color
  0x43a0bb048d201, color 0x1ab52c3093c82, color 0x63c5bb148a501, color 0x38b29c5193d82, color 0x38b29c3183d82,
  color 0x204bbab152480, color 0x53c33e148a501, color 0x53c33a0489d01, color 0x28b29c3193d82, skip 7, skip 7,
  skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 383, color 0x4bbab154200, skip 1567, color
  0x604bbab55a100, skip 1731, color 0x1bc33e148a501, color 0x4bbabd32100, color 0x384bbab152180, color
  0x2ab09c318bd82, color 0x3829bb3152280, color 0x59abca24e0103, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7],
  branch [color 0x43a5060490a01, color 0x51c80102e5203, color 0x2a289db1c3c82, color 0x3ab09ad1c3c82, color
  0x3ab09ab183c82, color 0x244d3ab0d2480, color 0x424b822299583, color 0x1a4b822299583, color 0x613a31bb09404,
  skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 383, skip 1733, skip 1567, color
  0x644d3ab0d2100, skip 1733, color 0x624b822299583, color 0x44d3ab0d2100, color 0x4c5d3ab8b2180, color
  0xab09ab1c3c82, color 0x3c29bb30d2280, color 0x5a4b822299603, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7],
  branch [color 0x44a5be0510a01, color 0x524801029d203, color 0x1a30a831c3c82, color 0x2a309851c3d82, color
  0x2a301ab183d82, color 0x2309ad1c3d82, color 0x5a48060299203, color 0x54cdba0309d01, color 0x45ab822019583,
  skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, color 0x5d4bab0cc200, color
  0x5b54bab0ca100, color 0x354bab0ca180, color 0x64cb822299583, color 0x5d4bab0ca100, color 0x4dd4bab8b2180,
  color 0x4dd4bab8b4200, color 0x3da9bb30ca280, color 0xdba313b09c04, skip 7, skip 7, skip 7, skip 7, skip 7,
  skip 7], branch [color 0x620dc204b9501, color 0x5410be048d201, color 0x1e254604b8a01, color 0x34253880ce201,
  color 0x3420be0489201, color 0x4520be030ca01, color 0x34253e0490a01, color 0x4c20bb048d201, color
  0x4c250604b8a01, color 0x2520c3848e201, color 0x384232b153d80, color 0x4420be048d201, color 0x4253898ce201,
  color 0x4c20be050ca01, color 0xc48060299203, color 0x1a39b1030c384, color 0x4420bd050ca01, color
  0x1420be050ca01, skip 383, color 0x4abb3154200, skip 1567, color 0x5420b60489a01, color 0x6240ba048e501, color
  0x1420be048d201, skip 1584, color 0x4c20be050ca01, color 0x4a0d4204be281, color 0x3829bb3152280, color
  0x4a48ba030e501, color 0x4520c3848e201, skip 1584, color 0x1420be048d201, color 0xa0d4204be281, color
  0xa064204b8d01, color 0x1448060299203], branch [color 0x62a5bb150ca01, color 0x3830ac5213982, color
  0x1830ac3493982, color 0x25cbbab152480, color 0x2b253e130ca01, color 0x1aa53b030ca01, color 0x1850b2b413982,
  skip 7, color 0x4d48060299203, color 0x3aa5c3248e501, color 0x22c3bb3152580, color 0x42a1bb248e501, color
  0x2acbbb3152480, color 0x3d48060299203, color 0x38309a9c94582, color 0x3830ac8c94182, color 0x2a33d558ca01,
  color 0x12a33e258cd01, skip 383, color 0x2cbbb3152a00, skip 1567, color 0x153801029d203, color 0x5cbbab152180,
  color 0x32cbbb30d2a00, color 0x1aa43b148d201, color 0x4aa53b048e201, skip 1743, color 0x4ba9bb3152280, color
  0x5d48060299203, color 0x28289c1c93b02, color 0x12353e2c8a301, skip 1743, color 0x5548060299203, color
  0x2830ac6493982, color 0x1548060299203], branch [color 0x31d0ac51b3c82, color 0x5b28038499203, color
  0x1c0b2b1cbd82, color 0x5425060309a01, color 0x9c0b2b1e3c82, skip 7, skip 7, color 0x29a8b431dbc82, color
  0x214c3ab142580, color 0x29c0b2b183c82, color 0x425389884a01, color 0x29c0b2b1cbd82, color 0x39b0a831cc582,
  color 0x39d0ac89b4582, color 0x44253e5584a01, color 0x39d0b2b1c3c82, skip 383, color 0x14abb3154200, skip 1567,
  color 0x21c0b2b1cbd82, color 0x51c0b2b1bd482, color 0x48b49ab1c3d82, color 0x1e243e1504a01, color
  0x4c2506048b201, skip 1745, color 0x3929bb3142280, color 0x5b48060299203, color 0x19d0ba81b4482, color
  0x29d0ba81b4482, color 0x29d0ab81b4482, skip 1745, color 0xc253e600ca01, color 0x51d0ba81b4482], branch [color
  0x32a89c51b3d82, color 0x364dc090ba501, color 0x5325be130ca01, color 0x1b4dba0309501, color 0x434dba130e501,
  skip 7, skip 7, skip 7, color 0x466539148a181, color 0x21e5ba6489501, color 0x64d4090ba181, color
  0x1aba314309b84, color 0x38cd022299583, color 0x3aa89c89b4582, color 0x2dc4d31d08605, color 0x3db09ab1c3d82,
  color 0x4cabb3154200, skip 1567, color 0x1e4dba150b601, color 0x654bab14a180, color 0x3654bab0cc200, color
  0x14a5be048b501, color 0x4e5cbab152180, color 0x3ca9bb3152280, color 0x4b4dba130e501, color 0x1aa89c01b3d82,
  color 0x2ac09c89b2002, color 0x4654bab14a180, color 0x28ad1c59b3802, color 0xe65ba100cd01, color
  0x52a89c01b3d82], branch [skip 255, color 0x42cd03909aa03, color 0x33ad4e1098203, color 0xab09c51e3d82, color
  0x13289c51b3d82, skip 7, skip 7, skip 7, skip 7, color 0x28309ad183d82, color 0x2d41bb3152480, color
  0x3bad4e1098203, color 0x3bad4e1098203, color 0x44ba313809c04, color 0x3ad4e1098203, color 0x3ab09cd1c3d82,
  skip 383, color 0x2c1bb3152a00, skip 1567, color 0x6549bab452100, color 0x52b09cd1bc582, color 0x3541bb30d2a00,
  color 0x1dbc41148a501, color 0x549bab452100, color 0x3ab09c51e3d82, color 0x3949d45432a00, skip 639, color
  0xd9443bc8a501, color 0x4549bab452100, color 0xb954654ba581, color 0x2ab09c51db802, skip 639, color
  0x112d03c099203], branch [color 0x1d49bab15a480, color 0x29b0ac3483982, color 0x5439e2130cd01, color
  0x1c39e2030cd01, color 0xab09ab183d82, skip 7, skip 7, skip 7, skip 7, skip 7, color 0x3a1c61d8cd01, color
  0x2ab09ab183d82, color 0x1ab01ab384582, color 0x3ab09a8984582, color 0x22b09ab183d82, color 0x3ab09ab183d82,
  skip 383, skip 1567, color 0x22b09ab183d82, color 0x4ab09ab183d82, color 0x3149bb30d2a00, color
  0x49bc46148a501, color 0x4c39e2048b501, color 0x3ab09ab183d82, color 0x5c2bce1498203, color 0x9bc463c8a501,
  color 0x28409a89b3802, color 0x28309cb1bc002, color 0x28309ab1db802, color 0xc49be600a501, color
  0x50509ab9b4002], branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 259, color 0x3dce022298d03,
  color 0x1322cb989404, color 0x3abca2498503, color 0x53abca2498503, skip 383, color 0x4cabb3154200, skip 1567,
  color 0x134bba2298503, color 0xdabca2498503, color 0x25ab822499283, color 0x1b244090bcd01, color
  0x1dbe4a2298503, color 0x2e309c51e3d82, color 0x65ab822499283, skip 643, color 0x25ce03c298d03, color
  0x113a2cbb09c04, color 0x132540d0bcd81, color 0x55cd2bc298203, color 0x5dcd03c299203, skip 643], branch [skip
  7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, color 0xdc8060299203, color 0x433a310489b84, color
  0x4253e530ca01, color 0x25c8060299203, skip 383, color 0x22d233153a80, skip 1567, color 0x15b806029d203, color
  0x24d3ab152180, color 0x1da8020249283, color 0x1d243e130ca01, color 0x59b8020299603, color 0x5a4d3ab152180,
  color 0x65c8060299203, skip 1795, color 0x433a310409b84, color 0x133a310409b84, color 0x424d3ab152180, color
  0xd4a26233d281, color 0x5dc8060299203, skip 1795], branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip
  7, skip 7, color 0x5a144539c8108, color 0x3c4b82b019203, color 0x3c4b822299583, skip 383, color 0x24abb3154200,
  color 0x143d4a2298583, color 0xaab822019583, color 0x22ab822499283, color 0x1c3d022299583, color
  0x544b822299583, color 0x2c4b822299583, color 0x3a29bb3154280, color 0xd4c3a130e501, color 0x5c49b1d0a605,
  color 0x444b82b299203, color 0x544b822299583, color 0x5aab864499203, color 0x12ab864499203], branch [skip 7,
  skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, color 0x3dabc83019203, color 0x3b4b822299583,
  skip 383, color 0x24ae33153a00, skip 1567, color 0xb2b822019583, color 0x154d3a0309a81, color 0x49cc3a0309501,
  color 0x534b822299583, color 0x4d4d3a0309a81, color 0x3a29e33153a80, color 0xd4c3a0309d01, color
  0x413a313b09e04, color 0x29309c01bcd82, color 0x254d3a0309a81, color 0xd063a0309d01, color 0x134b864299203],
  branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, color 0x253ce5298203,
  skip 383, skip 482, skip 1567, color 0x5139b63b09404, color 0x211a363b09184, color 0x1c4c3a130e501, color
  0x939b63b09404, color 0x28b09ab1e3d82, color 0x93a31bb09404, color 0x18b09a81e3b02, color 0x28b09a81e3d82,
  color 0x28b09c81bc582, color 0x28b09a81e3d82, color 0x28b09a8163d82, color 0x50b09a81e3d82], branch [skip 7,
  skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 383, skip 482, skip 1567,
  color 0x21309ab1c3d82, color 0x49309ab1bc582, color 0x1ccc3a130e501, color 0x29309ab1c3d82, color
  0x29309cb1c3d82, color 0x3929bb30d2280, color 0x19409a81b3d82, color 0x29409a89b3802, color 0x29309cb1bc002,
  color 0x29309ab1c3802, color 0x29309ab1c3802, color 0x51309ab1c3802], skip 7, skip 7, skip 7, skip 7, skip 7,
  skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 383, branch [skip 482, skip 482, skip 482, skip
  482, skip 482, skip 482, skip 482, skip 7, skip 7, skip 7, skip 7], skip 1567, branch [color 0x4e24361489d01,
  color 0x50bd022299583, color 0x612bca2498283, color 0x3e4abb31d2100, skip 7, skip 7, skip 7, skip 7], branch
  [color 0x60ab822019583, color 0x18ab822019583, color 0x2cb09ab18bd82, color 0x384abb3152180, skip 7, skip 7,
  skip 7, skip 7], branch [color 0x19243e148d281, color 0x49253e048b281, color 0x524b822299583, color
  0x2b49bb30d2a00, skip 7, skip 7, skip 7, skip 7], branch [color 0x41a43e148b501, color 0x9d44614ba501, color
  0x21a43e148d281, color 0x3e2a3b3154280, color 0x164b822299583], branch [skip 7, color 0x22b09a81bc582, color
  0x24a53e048b281, color 0x382a3b3154280, color 0x11bd022299583], branch [skip 7, skip 7, color 0x2c309a81bc582,
  color 0x3cda3ab154180, color 0x3c309a81bc582], branch [skip 7, skip 7, skip 7, color 0xce53a600ca81, color
  0x50c09a81b3d82], branch [skip 7, skip 7, skip 7, skip 7, color 0x43a9bb3152280], branch [skip 7, skip 7, skip
  7, skip 7, skip 7], skip 7, skip 7, skip 7, skip 7, skip 7, skip 7]

private def part82_140_1 (α : Type) (skip color : Nat → α) (branch : List α → α) : α :=
  branch [skip 102, branch [color 0x1c85be0510a01, color 0x524bd80299203, color 0x1a5d2830c3c82, color
  0x3a5d2850c3d82, color 0x122bc82061d83, color 0x224bde1298203, color 0x2a4032b083d82, color 0x25d2cd0c3d82,
  color 0x5a4bd80299203, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 1567, color
  0x65c4bab0ca180, color 0x5c4e2b0cba00, color 0x624b82a019583, color 0x4d84bab0ca100, color 0x4dc4bab8b2180,
  color 0x3dc4e2b0cba00, color 0x3dc1bb30ca280, color 0x5a2bc82019603, skip 7, skip 7, skip 7, skip 7, skip 7,
  skip 7], branch [skip 18, color 0x5c00be0509a01, color 0x3c00be0489a01, color 0x4180be018ca01, color
  0x4180be030ca01, color 0x1c00be0309201, color 0x4500be0309a01, color 0x4180bb050ca01, skip 18, color
  0x2180c3850ca01, color 0x3a8232b153d80, color 0x6400be0509a01, color 0x4400bd0489a01, color 0x4180be018ca01,
  color 0x4400ba050c981, color 0x4c00be0509a01, color 0x3c48060298a03, color 0x1400be0509a01, skip 383, skip
  1567, color 0x4842bb3152180, color 0x482e33153a00, skip 387, skip 486, skip 1584, color 0x540bc80299203, color
  0x4c00be0509a01, color 0x3c81bb3152280, color 0x4980ba030cd01, color 0x4400be0509a01, skip 1584, color
  0x1400bd0509a01, color 0xd00c60539a01, color 0x5c2bc80319203, color 0x1448060299203], branch [skip 111, color
  0x3858ac5213982, color 0x22833e0509a01, color 0x385d2c3093982, color 0x22c3d3313a480, color 0x1ac53b130ca01,
  color 0x1858b2b413982, skip 7, skip 111, color 0x285d3c9894582, color 0x24c3e2b13a580, color 0x285d3ae094182,
  color 0x62c53b5489a01, color 0x42c33a218cd01, color 0x2ac3bb3152480, color 0x3d48060299203, color
  0x38dd281894582, color 0x42933a2589d01, skip 383, skip 1567, color 0x64c3bab152180, color 0x2c3bb3152a00, skip
  387, skip 486, color 0x4ac43b1509a01, color 0x4a83360509a01, skip 1743, color 0x3cc1bb3152280, color
  0x5813ce2298103, color 0x28dd2c0093182, color 0x28dd3a8094182, skip 1743, color 0x58dd2c0093982, color
  0x28dd2c0093982, color 0x50dd2c0093982], branch [color 0x3b5cac50cb982, color 0x29dcb2b0cbd82, color
  0x29dd2c30e3c82, color 0x1b5cac50cbd82, color 0x1c453e1304a01, skip 7, skip 7, color 0x2b5cbc18cd582, color
  0x21443ab152580, color 0x29dcb2b0cbd82, color 0x44553e5481a01, color 0x41c53e6184a01, color 0x445389884a01,
  color 0x29dc32b0cbd82, color 0x3b5ca818cc582, color 0x39dd32b0c3c82, skip 383, skip 1567, color
  0x4942bb3152180, color 0x142e33153a00, skip 387, skip 486, color 0x4e443e1501a01, color 0x29dcb2b0cbd82, skip
  1745, color 0x3941bb3152280, color 0x5e4bb00299203, color 0x19dcb2b0cb802, color 0x2b5cba80cc182, color
  0x2b5d2c80bc182, skip 1745, color 0xc453e6009a01, color 0x535cba80cc182], branch [color 0xbaace1498203, color
  0x29cbd81065203, color 0x3e45ba1489d01, color 0x33aac82019503, color 0x1b453e1309a01, skip 7, skip 7, skip 7,
  color 0x4645b9150c981, color 0x4381b62b09384, color 0x5645ba1489d01, color 0x41c5ba118cd01, color
  0x645ba150c981, color 0x1a82364309384, color 0x38ce02a019583, color 0x3ddd32b0c3d82, skip 1567, color
  0x4cc2bb3152180, color 0x4e42bb3054a00, skip 387, skip 486, skip 402, skip 495, color 0x3cc1bb3152280, color
  0x1b45ba1309d01, color 0x20aa84c019583, color 0x1381b1430ab84, color 0x2add3430a3802, color 0x2645ba1509a81,
  color 0xe45ba1009d01, color 0x662cd58189305], branch [skip 255, color 0x42ae4b9098203, color 0x13d8acb243d82,
  skip 7, skip 7, skip 7, skip 7, color 0x3ae48109d203, color 0x12e4bb098203, color 0x6058ac5203d82, color
  0x2d41bb3152480, color 0x392e4ba098583, color 0x3bae481018a03, color 0x3bd8acd243d82, skip 383, skip 1567,
  color 0x4d42bb3152180, color 0x2c1bb3152a00, skip 387, skip 486, color 0x22ce03901ad83, color 0x4b81e2b452100,
  color 0x2bd8ac5263d82, color 0x3d41e33152a00, skip 639, color 0x23ae481018d83, color 0x14e2313809c04, color
  0x2bd8acd23c002, color 0x5bd8ac520b802, skip 639, color 0x112e4bc098203], branch [color 0x1c81bab152480, color
  0x1a053e0309a01, color 0x42cb829061a03, color 0x12c89ab1c3d82, skip 7, skip 7, skip 7, skip 7, skip 7, color
  0x54063a0489d01, color 0x24063a018cd01, color 0x2c81bb3152480, color 0x392d482061d83, color 0x392d482018d83,
  color 0x5ac89ab9c5582, skip 383, color 0x5c82bb3152180, color 0x5ac1e2b053a00, skip 387, skip 486, color
  0x62cb829061a03, color 0x1d0bc81061a03, color 0x3c81e2b153a00, color 0x1c053a0309e01, color 0x212b84c018d83,
  color 0x1502313b09c04, color 0x2add1c00bcd82, color 0x2ac89a818bd82, color 0x5b2bc81061a03, color
  0x112bc84061a03], branch [color 0x18c1bab152480, color 0x582bce1498203, color 0x422ace1498203, color
  0x12dd2cb0c3d82, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, color 0x28dd3ae484582, color 0x28c1bb3152480,
  color 0x2add2cb8e4582, color 0x1add2838e4582, color 0x5ac0acbce5582, skip 383, skip 1567, skip 482, skip 387,
  skip 486, color 0x4bc43a1489d01, color 0x1e2bca1498583, color 0x38c1e33152a00, color 0x5e2bca2118603, color
  0x1add2c00e3b02, color 0x2a88bc8ce4002, color 0x28dd2c84bc582, color 0x2ad8bc848c582, color 0x28dd2c04e3d82,
  color 0x52dd2cb8e4002], branch [color 0x1941bab052480, color 0x2bdd2c3083982, color 0x5441ba130cd01, skip 7,
  skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, color 0x2941bb3052480, color 0x2adc32b083d82, color
  0x1ad832b083d82, color 0x3ac0b2b483d82, skip 383, skip 1567, color 0x4942bb3052180, skip 387, skip 486, color
  0x1bc462118cd01, color 0x141bab052100, color 0x2bdd2c3083d82, color 0x5c2bce1498203, color 0x1bdd2c3083d82,
  color 0x2add32b083d82, color 0x285d2cb0bc002, color 0x2858b2b48b802, color 0x9c63a6009d01, color
  0x52d8b2b384582], branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 259, color
  0x34e03a298d03, color 0x32e4ba498503, skip 383, skip 1567, color 0x4a42bb3152180, color 0x4c2e33153a00, skip
  387, skip 486, color 0x632a83a019503, color 0x1b2bb82019503, color 0x2e5d2c50e3d82, color 0x634e2ba298503, skip
  643, color 0x232b84c018d03, color 0x3e02291309c04, color 0x14553a5309d81, color 0x534e2bc298203, color
  0x5dae4bc318203, skip 643], branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7,
  color 0x3dc8060298a03, color 0x25c8060299203, skip 383, skip 1567, color 0x4a453ab152180, color 0x2453b3152280,
  skip 387, skip 486, color 0x49c43e1309a01, color 0x4985360309a01, color 0x4a453ab152180, color 0x28aab4348b982,
  skip 1795, color 0x204b864298d83, color 0x1602310309b84, color 0x42553ab15a180, color 0x28aadc048b982, color
  0x582bce4318203, skip 1795], branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7,
  skip 7, color 0x3c4b82a019583, skip 383, skip 1567, color 0x4e42bb3152180, color 0x242e33153a00, skip 486,
  color 0x1c4b82a019583, color 0x540b82a019583, color 0x49c53a130ca81, color 0x3e41bb3152280, color
  0x9c43a130cd01, color 0x1602312b09b84, color 0x28dd2804bc582, color 0x21c53a130ca81, color 0xb463a1009d01,
  color 0x12cb864019203], branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7,
  skip 7, skip 383, skip 1567, color 0x4942bb30d2180, skip 482, skip 387, color 0x1c143a130cd01, color
  0x294d32b0c3d82, color 0x2958ac3463d82, color 0x3941bb30d2280, color 0x195d3a80c3582, color 0x295d32b0c3802,
  color 0x295d2cb0bc002, color 0x2958b2b40b802, color 0xb163a6009d01, color 0x515d32b0c3802], skip 7, skip 7,
  skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 383, skip 1567, branch
  [skip 387, skip 479, color 0x3cc2bb3152180, color 0x4c2bb3152180, color 0x3cc2a33153980, color 0x34c2bb3952180,
  skip 7, skip 7, skip 7, skip 7], branch [skip 387, skip 482, skip 482, skip 482, skip 482, skip 7, skip 7, skip
  7, skip 7], skip 387, skip 486, branch [skip 399, skip 399, color 0x24c43a1509a81, color 0x3e42633153a80, color
  0x44e43a1589d01], branch [skip 7, color 0x2ca52c80bc582, skip 402, color 0x3c82633153a80, color
  0x11bbce4298203], branch [skip 7, skip 7, skip 495, color 0x3cc262b153980, color 0x3ad0ac84bc582], branch [skip
  7, skip 7, skip 7, color 0xcc53a6009a81, color 0x52d8b2b48b802], branch [skip 7, skip 7, skip 7, skip 7, color
  0x43a9bb3152280], branch [skip 7, skip 7, skip 7, skip 7, skip 7], skip 7, skip 7, skip 7, skip 7, skip 7, skip
  7]

private def part82_140_2 (α : Type) (skip color : Nat → α) (branch : List α → α) : α :=
  branch [branch [color 0x3d4dc60138a01, color 0x3c48ba850e201, color 0x1d4dc60538a01, color 0x5448be030d201,
  color 0x2c48be030d201, skip 18, color 0x1448bd050aa01, skip 18, color 0x385a32b0d3d80, color 0x654dc60538a01,
  color 0x654dc50538a01, color 0x5c20060299203, color 0x285cbb30d2580, color 0x4c58be050ca01, color
  0x2c48be0509a01, color 0x4458bd050ca01, skip 383, skip 386, skip 479, color 0x5cb2b0d3a00, skip 390, skip 483,
  skip 1584, color 0x585cbab8b2180, color 0x485cbab8b4200, color 0x3859bb30d2280, color 0x5834bab8d2300, color
  0xd4c46050ba01, skip 1584, color 0x405cb2b0d2180, color 0xd2dc60538a01, color 0xd4dc60538a01, color
  0x4034baa8d2300], branch [color 0x3820acd413982, color 0x22cdbb050e201, color 0x2820b2b013982, color
  0x25cbbab0d2480, color 0x52cd3b0309a01, skip 7, color 0x154b3aad0e201, skip 111, color 0x22dbbb310a580, color
  0x5020ac8c13982, color 0x2820ace413982, color 0x2820bae015182, color 0x2acbbb30d2480, color 0x3d20060299203,
  color 0x3820ac8c15182, color 0x44b3ad58e201, skip 383, skip 386, skip 479, color 0x5dbbab10c200, skip 390, skip
  483, color 0x1a943b150ca01, color 0x5dbbab8b2100, skip 1743, color 0x4bd9bb310a280, color 0x5d20060299203,
  color 0x18ac9c13b02, color 0x45db8ab0ba100, skip 1743, color 0x5520060299203, color 0x2820ace413982, color
  0x1523c94298203], branch [skip 114, color 0x43cd92010e501, color 0x2a0b034c3d82, color 0x4a0ad54c3d82, color
  0x59980602c9203, skip 7, skip 7, skip 122, color 0x404d92190e501, color 0x52a09809c3d82, color 0x2cc0a864a3d82,
  color 0x2aa03c6404d82, color 0x4db89896501, color 0x499b8622c9583, color 0x3ca0a80cc5582, color
  0x39a3d83049203, skip 386, skip 479, color 0x2dabb30cc200, skip 390, skip 483, skip 399, skip 498, color
  0x3ad9bb30ca280, color 0x20da21b8a9404, skip 407, color 0x40dcbab0ca100, color 0x42dcbb30ca180, skip 506, color
  0x2ca0bae4c5002, color 0x54a0a804c3d82], branch [color 0x3b40a8524b982, color 0x49a0a831cbd82, color
  0x29a0a83463c82, color 0x320ad544b982, color 0x544d060309a01, color 0x1a532b0e3c82, skip 7, skip 7, skip 7,
  color 0x215c3ab0c2580, color 0x444dbe6502a01, color 0x29c8a83423c82, color 0x6020a8304b982, color
  0x295cbb30c2580, color 0x29a0a8344bd82, color 0x3b20a80c4d182, color 0x21c4a830cbd82, skip 383, skip 386, skip
  479, color 0x15cbab0d4200, skip 390, skip 483, color 0x1e143e1504a01, color 0x5c4bab8b2100, skip 1745, color
  0x3941bb30d2280, color 0x41a0a8354bd82, color 0x2b18a8044b182, color 0x45c48ab0d2100, color 0x45c4ba90b2180,
  skip 1745, color 0xc4dbe600d201, color 0x5320a8044b982], branch [skip 255, color 0x1b35ba010cd01, color
  0x3a0acd463d82, skip 7, skip 7, skip 7, skip 7, color 0x5ba54e1098203, color 0x2bc0a854a3d82, color
  0x6020acd403d82, color 0x5d49baa8b2480, color 0x39264ba098583, color 0x2c4dba5909d01, color 0x44dba590e501,
  skip 383, skip 386, skip 479, color 0x2d9bc50b2a00, skip 390, skip 483, color 0x63a2dc9098203, color
  0x559bab8b2100, color 0x2ba0a85463d82, color 0x4959bc38b2a00, skip 639, color 0xdcc3a390e501, color
  0x41dc8ad0b2100, color 0x455cbab0d2180, color 0x51264ba098283, skip 639, color 0x11264bc098203], branch [color
  0x1d49bab0d2480, color 0x5235be038ca01, color 0x454dba830a501, skip 7, skip 7, skip 7, skip 7, skip 7, color
  0x2123ce3298203, color 0x51238622c1d83, color 0x3cdc098ba501, color 0x4923ce2298583, color 0x35a2138a9c04,
  color 0x3923c8301d203, skip 383, skip 479, color 0x4859bb30d2a00, skip 390, skip 483, color 0x612384a2e1d83,
  color 0x1d238612c9a03, color 0x4badc2050ca81, color 0x4c35ba050ce01, color 0x412384a298d83, color
  0x135a2138a9c04, color 0x2ac09801a3d82, color 0x142dba050ca81, color 0x5923ce4298203, color 0x1123ce4298203],
  branch [color 0x1d49bab0da480, color 0x5a20060299203, color 0x53cdba0309d01, skip 7, skip 7, skip 7, skip 7,
  skip 7, skip 7, color 0x223ce1298203, color 0x58c9baa932480, color 0x2aa0a83c65582, color 0x3aa0a80c65582,
  color 0x22b8a83c65582, skip 383, skip 386, skip 482, skip 390, skip 483, color 0x1b943a148e501, color
  0xdcbab9b2100, color 0x48d9bab934200, color 0x265bca1298583, color 0x2a98a80463b02, color 0x40dc8ab1d2100,
  color 0x41dcbab10a180, color 0x2aa0b80465582, color 0x5a23ce1298203, color 0x52a0acbc65002], branch [color
  0x1949bab0d2480, color 0x2a0b2b403982, color 0x53b5c2018cd01, color 0xaa032b403d82, skip 7, skip 7, skip 7,
  skip 7, skip 7, skip 7, skip 7, color 0x5949baa8b2480, color 0x2aa032b403d82, color 0x3aa032b400d82, color
  0x22c032b083d82, skip 383, skip 386, skip 479, skip 390, skip 483, color 0x42a032b403d82, color 0x159bab8b2100,
  color 0x3aa032b403d82, color 0x42a032b483d82, color 0x298b2b403d82, color 0x41598ab0d2100, color
  0x415cbab0d2180, color 0x2b80b2b45b802, color 0x2a0b2b403d82, color 0x2a032b403d82], branch [skip 7, skip 7,
  skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 259, color 0x2b4dc0d8b9d01, color 0x44dba5b0e501, skip
  383, skip 386, skip 479, color 0x4a4bab0d4200, skip 390, skip 483, color 0x1b144090bcd01, color 0x25cbab8b2100,
  color 0x2820acd463d82, color 0x4924bb30d2a00, skip 643, color 0x45a384a298d03, color 0x425c8ad0b2100, color
  0x425cbad0b2180, color 0x22564bc298503, color 0x5da603c299203, skip 643], branch [skip 7, skip 7, skip 7, skip
  7, skip 7, skip 7, skip 7, skip 7, skip 7, color 0x35a3138a9c04, color 0x45d3e530ca01, skip 383, skip 386, skip
  479, color 0x5a4bb30d2a00, skip 390, skip 483, color 0x1d143e130ca01, color 0x25cbab0d2100, color
  0x5a54bab10a180, color 0x4924bb30d2a00, skip 1795, color 0x45a0048298a03, color 0x425c8ab0d2100, color
  0x425cbab0d2180, color 0x152dba230ca81, color 0x5da0060299203, skip 1795], branch [skip 7, skip 7, skip 7, skip
  7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, color 0x544dba0309d01, skip 383, skip 386, skip 479, color
  0x25ce2b0d3a00, skip 483, color 0x1d143a030cd01, color 0x5323ce2298583, color 0x4a5cbab8b4200, color
  0x3a59e330d3a80, color 0xd4c3a0309d01, color 0x425c8b30d2900, color 0x425ce2b0d3980, color 0x11ad3a030ca81,
  color 0xd4dba0309d01, color 0x154dba0309d01], branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7,
  skip 7, skip 7, skip 7, skip 7, skip 383, skip 386, skip 479, skip 482, skip 390, color 0x1a943a130cd01, color
  0x32cdba030e501, color 0x48a4bb3152a00, color 0x38d9bb3152280, color 0x2898a80463b02, color 0x2840ba8ce2002,
  color 0x40dcbab152180, color 0x28a0b80465582, color 0x28a0a80163d82, color 0x50a0a80463d82], skip 7, skip 7,
  skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 383, skip 386, skip 479,
  branch [skip 390, skip 482, skip 482, skip 482, skip 482, skip 482, skip 7, skip 7, skip 7, skip 7], skip 390,
  skip 483, branch [skip 399, skip 399, skip 399, color 0x3e5cbb30d2280, color 0x142384a299583], branch [skip 7,
  skip 402, skip 402, color 0x385cbab0d2100, color 0x4034baa8d2100], branch [skip 7, skip 7, skip 495, color
  0x3ada3b310a980, color 0x4334baa8d2180], branch [skip 7, skip 7, skip 7, color 0x3cdcbb30d2a00, color
  0x44b4baa8d4200], branch [skip 7, skip 7, skip 7, skip 7, color 0x43d9bb30d2280], branch [skip 7, skip 7, skip
  7, skip 7, skip 7], skip 7, skip 7, skip 7, skip 7, skip 7, skip 7]

private def part82_140_3 (α : Type) (skip color : Nat → α) (branch : List α → α) : α :=
  branch [skip 18, branch [color 0x5140be030ca01, color 0x45d0be030ca01, color 0x3540be010ca01, skip 18, skip 18,
  skip 18, skip 18, skip 18, skip 18, skip 18, skip 255, color 0x4d40be038ca01, color 0x940038299203, skip 18,
  color 0x45c0bd050ca01, skip 18, skip 383, skip 18, skip 1567, color 0x6502bb3152180, color 0x501b2b153a00, skip
  1567, color 0x3501bab452100, color 0x6450ba050cd81, color 0x3501bb30d2a00, skip 18, skip 18, skip 18, skip 639,
  skip 18, skip 18, skip 18, skip 18, skip 18, color 0x4501baa952300], branch [color 0x1881b2b152480, color
  0x33c0ba848d201, color 0x33c0be050ca01, skip 18, skip 18, skip 18, skip 18, color 0x2081b2b152580, color
  0x622d4604b8a01, color 0x43c0be050ca01, color 0x2881bb3152480, color 0x4bc0be050ca01, color 0x1ae0a83ce5182,
  color 0x3c0be2c89a01, color 0x43c0bd050ca01, color 0x13c0be050ca01, skip 383, skip 383, skip 1567, color
  0x81b2b153a00, skip 1567, color 0x6398ba048b501, color 0x63c0ba048e501, color 0x3081bb3152a00, skip 1584, color
  0x3881b2b153a00, color 0x4bc0ba030cd01, color 0x43d0c6048ba01, skip 1584, color 0x53c0be048d201, color
  0x23c0ba048d281, color 0x5a43ce1298203, color 0x4081baa952300], skip 18, branch [skip 18, skip 18, skip 18,
  skip 18, skip 263, color 0xa0232b153c80, color 0x520232b15bc80, color 0x3a0232b153c80, skip 259, color
  0xdc0038299203, color 0x518be5b0ca01, color 0x5c0bd530ca01, color 0x1540be030ca01, skip 383, skip 383, skip
  1567, color 0x6202bb3152180, color 0x482bb3154200, skip 1567, color 0x6518b6030ca01, color 0x6540ba030cd81,
  color 0x1540ba030ca81, skip 1584, color 0x5d40be030ca01, color 0x4d40be030ca01, skip 643, color
  0x4540be030ca01, skip 1584, color 0x5540be030ca01, color 0x2540ba030ca81, color 0xd453e030ca01, skip 643],
  branch [skip 18, skip 18, skip 18, skip 18, skip 18, color 0x6540be030aa01, color 0x6340bd050ca01, color
  0x4540be030ca01, color 0x340ba150c981, color 0x4b40be050ca01, color 0x2b40be0509a01, color 0x4340bd050ca01,
  color 0x1340be050ca01, skip 383, skip 383, skip 1567, color 0x6582bb3152180, color 0x202bb3154200, color
  0x6518b2030cd01, color 0x6540ba030cd01, color 0x2940ba030cd01, color 0x2540ba830cd01, color 0x4d40ba030ca81,
  color 0x3d81bb3152280, color 0x1540be030ca01, skip 1584, color 0x5540be030ca01, color 0x2540ba030ca81, color
  0x540be130ca01, color 0x1458060299203], branch [skip 18, skip 18, skip 18, skip 18, skip 18, skip 18, color
  0x6450bd030ca01, color 0x4450be030ca01, color 0x4040be1b0ca01, color 0x4c50be030ca01, color 0x3ce52818e4d82,
  color 0x4018be2b0ca01, color 0x1450be030ca01, skip 383, skip 383, skip 1567, color 0x6022bb3154180, color
  0x1c50be030ca01, skip 1567, color 0x6418b2030cd01, color 0x1450ba030ca81, skip 1584, color 0x4c50ba030ca81,
  color 0x4831bb3952280, color 0x4450c3830ca01, skip 1584, color 0x5450be030ca01, color 0xc50be032ca01, color
  0x2ce53a80e4982, color 0x54e53a80e4982], branch [skip 18, skip 18, skip 18, skip 18, skip 18, skip 18, color
  0x6340bd048e201, skip 18, color 0x3654098bca01, color 0x4b40be050ca01, color 0x20c0060298a03, color
  0x232594329b84, color 0x4340bd050ca01, skip 383, skip 383, skip 1567, color 0x6102bb30d2180, color
  0x102bb30d4200, skip 1567, color 0x1e40b2030cd01, color 0x6460ba030cd01, skip 1584, color 0x24c0be030cd01,
  color 0x3901bb30d2280, color 0x4350c3850ca01, skip 1584, color 0xb50c5053ca01, color 0x1340be050ca01, color
  0xb453e600ca01, color 0x1640ba030cd01], skip 18, skip 18, skip 18, skip 18, skip 18, skip 18, skip 18, skip 18,
  branch [skip 383, skip 18, skip 1567, color 0x6282b1b152480, color 0x282a33153c80, skip 1567, color
  0x61c0b60509a01, color 0x5c40ba050c981, color 0x1040ba1d0ca81, skip 18, skip 18, skip 18, color
  0x2a81bb3152480, skip 651, skip 18, skip 18, skip 18, skip 18, skip 18], branch [skip 383, skip 18, skip 1567,
  color 0x6502bb2952180, color 0x502bb2954200, skip 1567, color 0x1cc0be050b201, color 0x30532a952180, color
  0x32853b30d2a00, skip 18, skip 18, skip 18, color 0x3d01bb3152280, skip 1803, skip 18, skip 18, skip 18, skip
  18, skip 18], branch [skip 383, skip 383, skip 1567, color 0x23c0060298d83, color 0x2bc0060418a03, color
  0x3940060298a03, color 0x943c80298a03, color 0x2140060298d83, skip 1584, color 0x2be0a81cbd582, color
  0x63c0060298a03, color 0x3a81bb3152280, color 0x5940060298a03, skip 1584, color 0x5d50c3858ca01, color
  0x53c0060298a03, color 0x5bc0060298a03], skip 18, branch [skip 383, skip 383, skip 1567, color 0x6282bb3152180,
  color 0x282bb3154200, skip 1567, color 0x1c40b5050ca01, color 0x1440bd050ca01, skip 1584, color
  0x5440be050ca01, color 0x4c40bd050ca01, color 0x3a81bb3152280, color 0x4c40bd030ca01, color 0xc543d050ca01,
  skip 1584, color 0xc50c5053ca01, color 0xc463d050ca01], skip 18, skip 383, skip 18, skip 1567, branch [skip
  387, skip 390, skip 479, skip 18, color 0x3e02a33153980, color 0x3602bb3952180, color 0x4632bb0152180, skip
  1584, color 0x1e02b1b153a00, color 0x3602bb2952180], branch [skip 387, skip 390, skip 482, skip 18, color
  0x2802a33153980, color 0x3002bb3954200, color 0x4032bb015d200, skip 1584, color 0x4002a33153980, color
  0x3002bb2954200], skip 1567, branch [skip 18, skip 18, skip 18, color 0x3b01bb3152280, color 0x41c0b3850ca01,
  color 0x51c0be050b201, color 0x21c0b2050ca81, color 0x6040b60509a01], branch [skip 18, skip 18, color
  0x3802bb3152180, skip 18, skip 18, color 0x2640ba050ca81, color 0x6040be050ca01], branch [skip 18, skip 18,
  color 0x2b01bb30d2a00, skip 18, skip 18, color 0x5140ba050ca81, color 0x6140ba050ca81], skip 18, skip 18, skip
  18, branch [skip 18, skip 18, skip 18, skip 18, skip 2175], branch [skip 18, skip 18, skip 18, skip 18, skip
  2183], skip 18, skip 18, skip 18, skip 18, skip 18, branch []]

private def part82_140_4 (α : Type) (skip color : Nat → α) (branch : List α → α) : α :=
  branch [skip 111, branch [color 0x2c353e130ca01, color 0x1c2d3b030ca01, color 0x1b80acb213982, skip 7, skip
  111, skip 111, skip 111, skip 111, skip 111, skip 111, color 0x28a9bc5132480, color 0x4c2d3b5b8ca01, color
  0x1b80acd213982, color 0x3b852cd210982, skip 111, skip 111, skip 383, skip 111, skip 1567, color
  0x60dabb3152180, color 0xa9bb3152a00, skip 1567, color 0x60abbb31d2100, color 0xabbb3152180, color
  0x30a9bb310aa00, skip 111, skip 111, skip 111, skip 639, skip 111, skip 111, skip 111, skip 111, skip 111,
  color 0x53d0ac8213982], branch [color 0x1d59bab152480, color 0x2a353e030ca01, color 0x322b3e050ca01, skip 7,
  skip 111, skip 111, skip 111, color 0x25a9bb3152580, color 0x522e3b048d201, color 0x4229bb050ca01, color
  0x2da9bb3152480, color 0x4a2d3b038ca01, color 0x1980babc95182, color 0x4233e2d89d01, color 0x422b3d050ca01,
  color 0x122b3e050ca01, skip 383, skip 383, color 0x62dbbab152180, color 0x5829bb3152a00, skip 1567, color
  0x65abbb31d2100, color 0x3583bab152180, color 0x35a9bb30d2a00, color 0x122c3b050ca01, skip 1743, color
  0x4c2a3b030cd01, color 0xa2c3b050ca01, color 0x45abbb09d2100, skip 1743, color 0xa2b3e0534a01, color
  0xa2e3b050ca01, color 0x5180babc95182], skip 111, branch [skip 7, skip 111, skip 111, skip 111, color
  0x522a3b3152c80, color 0x522a3b0952c80, color 0x3a2a3b3152c80, color 0x522a3b315ac80, skip 259, color
  0x2a2bbb3152480, color 0x2a2bd3093a480, color 0x2a5bd3313a480, color 0x1a2bbb30d2480, skip 383, skip 383, skip
  1567, color 0x625abb3152180, color 0x4dad3313c200, skip 1567, color 0x625bbab4d2100, color 0x25bbab152180,
  color 0x30abbb310aa00, color 0xa2bbb3152480, color 0x22bbb34d2100, skip 1743, skip 643, color 0x22bb8b152480,
  color 0x422bbb0cd2100, skip 1743, color 0xd3540a0bca81, color 0x2e00acd493982, skip 643], branch [skip 7, skip
  111, skip 111, skip 111, skip 111, color 0x42b53e130ca01, color 0x55363a930ca01, color 0x4529bb130ca01, color
  0x2a2bbb3152c80, color 0x4d2b3e158ca01, color 0x29ab3e150ca01, color 0x2c33d150ca01, color 0x152b3a258cd01,
  skip 383, skip 383, skip 1567, color 0x625abb3154180, color 0x22bbb3152a00, color 0x51ad3b130ca01, color
  0x25bbab154180, color 0x322bbb30d2a00, color 0x52b536030ca01, skip 1743, color 0x4db9bb3152280, color
  0xd2c3b130ca01, color 0x2858ba8c95002, skip 1743, color 0xab53e132ca01, color 0xd2e3b100ca01, color
  0x1453c92298583], branch [skip 7, skip 111, skip 111, skip 111, skip 111, color 0x41ad3b030ca01, skip 111,
  color 0x41a9bb030ca01, color 0x2a2bbb3152c80, color 0x49ad3b030ca01, color 0x3900ba9c95582, color
  0x41ab3d050ca01, color 0x11ad3b030ca01, skip 383, skip 383, skip 1567, color 0x622bbb3152980, color
  0x22bbb3152a00, skip 1567, color 0x305bbab152180, color 0x325be2b0bc200, color 0x11ac3b030ca01, skip 1743,
  color 0x4a39bb3154280, color 0x9ac3b030ca01, color 0x2900ba8c95182, skip 1743, color 0xd353e0329a01, color
  0x9ad3b030ca01, color 0x1350060299203], branch [skip 7, skip 111, skip 111, skip 111, skip 111, color
  0x432e3b650ca01, skip 111, skip 111, color 0x292bbb30d2480, color 0x2980b2b413982, color 0x1900b2b463982, color
  0x398532b410982, color 0x42d3b530ca01, skip 383, skip 383, skip 1567, color 0x615bbab0d2180, color
  0x12bbb30d2a00, skip 1567, color 0x615bbab0d2100, color 0x15bbab0d2180, color 0x1cac3b130ca01, color
  0x15bbab0d2100, color 0x4939bb30d2280, color 0x2980acb413982, color 0x415b8ab0ba100, skip 1743, color
  0x13633a250ca81, color 0xb2d3b600ca01, color 0x5180b2b413982], skip 7, skip 111, skip 111, skip 111, skip 111,
  skip 111, skip 111, skip 111, branch [skip 383, skip 111, skip 1567, color 0x62dab9b152480, color
  0x2daa3313c480, skip 1567, color 0x635bbaa932480, color 0x2abb9b152480, color 0x32aba330bac80, skip 111, skip
  111, skip 111, color 0x2ab9bb3152480, skip 651, skip 111, skip 111, skip 111, skip 111, skip 111], branch [skip
  383, skip 111, skip 1567, color 0x655bbaa932180, color 0x55bbaa934200, skip 1567, color 0x3cd3ce2298103, color
  0x55bbaa932180, color 0x355bbaa90c200, skip 111, skip 111, skip 111, color 0x4d39bb3152280, skip 1803, skip
  111, skip 111, skip 111, skip 111, skip 111], branch [skip 383, skip 383, skip 1567, color 0x62abbb3152180,
  color 0x2abbb3154200, color 0x2500ac9c93d82, color 0x35bbaa932180, color 0x5b5bbaa8b4200, color
  0x2b80ac9c95302, color 0x2b80ba9c95582, skip 1743, color 0x4ab9bb3152280, color 0x5bd0010298a03, color
  0x2800ba8c95182, skip 1743, color 0x2800ba9c95582, color 0x2800ace493982], branch [skip 383, skip 383, skip
  1567, color 0x62dbba8932180, color 0x2dbba8934200, skip 1567, color 0x2dbba8932180, color 0x32db8ab0bc200,
  color 0x2b80ac8c93182, color 0x48253e2d89b01, skip 1743, color 0x4ab9bb0952280, color 0x1d00ac8c93d82, color
  0x2b80ac8c93182, skip 1743, color 0x2d80ba8c95182, color 0x2b852ce490982], skip 111, skip 111, skip 383, skip
  111, skip 1567, branch [skip 387, skip 390, skip 479, color 0x60babb3152180, color 0x65bbab152180, skip 111,
  color 0x365bbab932180, color 0x65ab8b152180, color 0x465bba8932180, skip 487, color 0x365bbaa932180], branch
  [skip 387, skip 390, skip 482, skip 111, color 0x385ba3313c280, color 0x205ba3313c280, color 0x402bb8b152a00,
  color 0x402bbb0952a00, skip 490, color 0x305bbaa934200], skip 1567, branch [skip 111, skip 111, color
  0x4e39bb3152280, skip 398, skip 111, color 0x9ab3a2534e01, color 0x2a00ace493982], branch [skip 111, skip 111,
  skip 111, color 0x285bbab152180, color 0x32bb8b152180, color 0x405bba8932180, skip 111, color 0x2d0d2c8093982],
  branch [skip 111, skip 111, color 0x4b39a330d3a80, skip 111, color 0x435b8ab0ba100, skip 111, color
  0x235ba330bc280], skip 111, skip 111, skip 111, branch [skip 111, skip 111, skip 111, skip 111, color
  0x44b9bb3152280], branch [skip 111, skip 111, skip 111, skip 111, color 0x3b3a3b2154280], skip 111, skip 111,
  skip 111, skip 111, skip 111, branch []]

private def part82_140_5 (α : Type) (skip color : Nat → α) (branch : List α → α) : α :=
  branch [skip 114, branch [color 0x3ac8b43263d82, color 0x3615c080bcd01, color 0x5315be030ca01, skip 7, skip 7,
  skip 122, color 0x1615ba050c981, color 0x2ac89c09e3d82, color 0x6655ba0489501, color 0x2da8b43483d82, color
  0x605ba150c981, color 0x2ac8b434e3d82, color 0x1ac8b034e3d82, color 0x3ad8b48ce4582, color 0x22cd3430e3d82,
  color 0x3dc8b2b4c3d82, skip 1567, color 0x4caabb3152180, color 0x64cbab154200, skip 1567, color
  0x1e15ba050b601, color 0x3604bab14a180, color 0x364cbab0d4200, color 0x3ca9bb3152280, color 0x4b15ba030cd01,
  skip 407, skip 410, skip 503, skip 506, color 0xe05ba100cd01, color 0x52c8b434e3802], branch [skip 255, color
  0x3c8ac5263d82, color 0x13d0acb243d82, skip 7, skip 7, skip 122, color 0x1bc8ac5263d82, color 0x2bc89a89e3d82,
  color 0x2bc8ac5263d82, color 0x6048ac5203d82, color 0x28a9bb3152480, color 0x2d48ac3a65582, color
  0x1d48a83a64582, color 0x3bc8ad0a64582, color 0x24d53ab8e4582, color 0x3bc8ad5243d82, skip 383, skip 1567,
  color 0x48aabb3152180, color 0xc9bb3152a00, skip 1567, color 0x60a9bb3452100, color 0x4cb8ad5264582, color
  0x30c9bb310aa00, skip 399, skip 498, skip 639, skip 407, skip 410, skip 503, skip 506, skip 639, color
  0x5548ac3a65002], branch [color 0x1849bab152480, color 0x5339c6038ca01, color 0x2b91c2030cd01, skip 7, skip 7,
  skip 122, color 0x1ba8b43483d82, color 0x11be42050c981, color 0x53a89c0983d82, color 0x6451ba048e501, color
  0x2829bb3152480, color 0x4c61ba038cd01, color 0x1ac832b384582, color 0x439e22d8cd01, color 0x43d1c2058cd01,
  color 0x1439e2058cd01, skip 383, skip 1567, color 0x482abb3152180, skip 1567, color 0x54653a018b601, color
  0x53c8ac3483d82, color 0x3049bb30d2a00, skip 399, color 0x4c39e2030cd01, skip 407, skip 410, skip 503, skip
  506, color 0xb81c2600cd01, color 0x5028b433e4802], branch [skip 7, skip 7, skip 122, color 0x1e48ac54e3d82,
  color 0x524a3b3152c80, color 0xa4a3b3152c80, color 0x524a3ab15c480, color 0x524a3b315ac80, skip 259, color
  0x1848ac54e3d82, color 0x3e50ac8ce4582, color 0x264d2c50e3d82, color 0x3e48ad54c3d82, skip 383, skip 1567,
  color 0x4a2abb3152180, color 0x4aabb3154200, skip 387, color 0x2648ac54e3d82, color 0x65453a030cd81, skip 486,
  skip 399, skip 498, skip 643, skip 407, skip 410, skip 503, skip 506, color 0x2e48ac5163802, skip 643], branch
  [skip 7, skip 7, skip 122, color 0x2ac8bc1ce5582, color 0x222d3b3152580, color 0x2ac8ba8ce4182, color
  0x25980602c9203, color 0x2ac8bae484182, skip 267, color 0x2848a81ce3d82, color 0x3ac8ac0ce5182, color
  0x3d980602c9203, color 0x25980602c9203, skip 383, skip 1567, color 0x624d3ab152180, color 0x22d233153a80, skip
  1567, color 0x5019b13b0e404, color 0x32053ab152180, color 0x1d980604a9203, skip 399, skip 498, skip 1795, skip
  407, skip 410, skip 503, skip 506, color 0x2ac8ba8164182, skip 1795], branch [skip 7, skip 7, skip 122, color
  0x2515ba830cd01, color 0x12953a030c981, color 0x42963a030cd01, color 0x52963a030cd01, color 0x4291ba030cd01,
  color 0x2853a130c981, color 0x4c1bcaa2e0583, color 0x3dc8a80ce4582, color 0x3c1b82b049203, color
  0x3a1bcad2e0203, skip 383, skip 1567, color 0x4a2abb3154180, color 0x22abb3154200, color 0x5295320309e01, color
  0xc1b82a049583, skip 486, skip 498, color 0x3a29bb3154280, skip 407, skip 410, skip 503, skip 506, color
  0xa863a100cd01, color 0x141bcaa2e0583], branch [skip 7, skip 7, skip 122, color 0x1948b2b4c3d82, color
  0x436512010c981, color 0x29489a89c3d82, color 0x5128bc6434d82, color 0x2928b43403d82, color 0x3e289494c3d82,
  color 0x2948b2b4c3d82, color 0x1948a834c3d82, color 0x394d32b4c0d82, color 0x214d32b0c3d82, skip 383, skip
  1567, color 0x492abb30d2180, skip 482, skip 387, color 0x2148b2b4c3d82, color 0x16453a030ce01, skip 399, color
  0x3929bb30d2280, skip 407, skip 410, skip 503, skip 506, color 0xb063a600cd01, color 0x13653a058ce01], skip 7,
  skip 7, skip 122, branch [color 0x599b8650c9203, color 0x52a89c09e3d82, color 0x63d5c2048e501, color
  0x385c098a4d01, color 0x481bde52c8a03, color 0x59c8ac0ce3d82, color 0x3d1bd83048a03, skip 1567, color
  0x61ccba8132180, color 0x49c83a8134200, skip 1567, color 0x101bde52c8a03, color 0x1ccba8132180, color
  0x31ccba80d4200, skip 399, skip 498, color 0x3d29bb1948280, color 0x581bde52c8a03, skip 410, skip 503, color
  0x29c8ac64db802, color 0x51c8ac04e3d82], branch [skip 263, color 0x4031d11b28b84, color 0x192e3a050c981, color
  0x41563a050c981, color 0x14063a1d8cd01, skip 383, skip 1567, color 0x4a2abb3152180, color 0x3aa233153a80, skip
  1567, color 0x5019b13b0e404, color 0x61463a050c981, color 0x11063a1d0ca81, skip 399, skip 498, skip 647, color
  0x49063a1b0cd01, skip 407, skip 410, skip 503, skip 506, skip 647], branch [color 0x2d4a3b0952c80, color
  0x4c2e3a058cd01, color 0x2c2e3a058cd01, color 0x542e3a058cd01, color 0x122e3a058cd01, skip 383, color
  0x5d4a3a8934180, color 0x22abb0954200, skip 1567, color 0x25289c09e3d82, color 0x54a3b0952980, color
  0x142e3a050ca81, skip 399, skip 498, color 0x38a9bb3152280, color 0x4c2e3a030cd01, skip 407, skip 503, skip
  506, color 0x642e3a058cd01], branch [color 0x2d2a3b315c480, color 0x4a1b8632c9203, color 0xa1b8632c9203, color
  0x3ac8ac0ce5582, color 0x3a1bce32d0203, skip 383, skip 1567, skip 482, skip 1567, color 0x5605325489e01, color
  0x35023ab15c180, color 0x16553a048e281, skip 399, skip 498, color 0x392a3b31d4280, color 0x4e553a030ce01, skip
  407, skip 410, skip 506, color 0x60d64205bcd01], branch [color 0x1d4a3aa934480, color 0x481bce52c0203, color
  0x1ac83ae484582, color 0x5e48ac0c83d82, color 0x5441ba058cd01, skip 383, skip 1567, color 0x654a3ab15c180, skip
  1567, color 0x22c8bae484582, color 0x354a3ab104180, color 0x1aa8bc6404d82, skip 399, skip 498, color
  0x1aa3b3154280, color 0x4aa8bce504582, skip 407, skip 410, skip 503, color 0x5048ac64db802], branch [skip 383,
  skip 1567, color 0x4aaabb3152180, color 0x2aabb3154200, skip 387, color 0x18053a1d8b601, color 0x64453a058c981,
  skip 486, skip 399, skip 498, color 0x3aa9bb3152480, skip 651, skip 407, skip 410, skip 503, skip 506, skip
  651], branch [skip 383, skip 1567, color 0x654abb2952180, color 0x54abb2954200, skip 1567, color
  0x3c9b8622c9583, color 0x32853ab152180, color 0x32cd3b30d2a00, skip 399, skip 498, color 0x3d29bb3152280, skip
  1803, skip 407, skip 410, skip 503, skip 506, skip 1803], branch [skip 383, skip 1567, color 0x209b8622c9583,
  color 0x289bce24c0583, color 0x391b8622c8d83, color 0x91bc82060d83, skip 486, skip 399, skip 498, color
  0x3aa9bb0152280, color 0xc1a3131a8b84, skip 410, skip 503, skip 506, color 0x29c8a804e3d82], branch [skip 383,
  skip 1567, color 0x62cabb0952180, color 0x2cae30953a00, skip 387, color 0x53c8ac0cbd582, skip 486, skip 399,
  skip 498, color 0x3a89bb3152280, color 0x299425324a907, skip 407, skip 503, skip 506, color 0x2bc8ac0ce5002],
  branch [skip 383, skip 1567, color 0x4a82bb3152180, skip 482, skip 387, color 0x1d453a058b601, skip 486, skip
  399, skip 498, color 0x3a81bb3152280, color 0x4d453a030ce01, skip 407, skip 410, skip 506, color
  0xd463a058cd01], branch [skip 383, skip 1567, color 0x61cabb28d2180, skip 482, skip 387, color 0x3a1b8652c9203,
  color 0x14453a058ce01, skip 399, skip 498, color 0x39a9bb30d2280, color 0x5a1b8652c9203, skip 407, skip 410,
  skip 503, color 0x2bc8ac645b802], skip 383, skip 1567, branch [skip 387, skip 390, skip 479, skip 399, skip
  479, color 0x34aabb3952180, skip 407, skip 410, skip 487, color 0x364abb2952180], branch [skip 387, skip 390,
  skip 482, skip 399, skip 482, skip 407, skip 410, skip 482, skip 482], skip 1567, branch [skip 390, skip 390,
  color 0x3e2abb31d2100, skip 398, skip 503, skip 398, color 0x2a48ac04e3d82], branch [skip 399, skip 483, color
  0x382abb3152180, skip 407, skip 410, skip 491, color 0x2d48ac64bd002], branch [skip 399, skip 486, skip 407,
  skip 410, skip 486, skip 486], skip 399, skip 498, branch [skip 407, skip 410, skip 503, skip 506, color
  0x43a9bb3152280], branch [skip 407, skip 410, skip 503, skip 506, color 0x3b2a3b2154280], skip 407, skip 410,
  skip 503, skip 506, branch [], branch []]

private def part82_140_6 (α : Type) (skip color : Nat → α) (branch : List α → α) : α :=
  branch [branch [color 0x3b0ad524b982, color 0x53c5060309a01, color 0xbb0ad524b982, skip 7, skip 7, skip 7, skip
  114, skip 114, skip 114, skip 114, skip 257, color 0x4653e5b84a01, color 0x1bb0a8524b982, color
  0x3bb4ad5248982, skip 114, skip 114, skip 383, skip 383, skip 1567, color 0x6512bb3142180, color
  0x291bb3142a00, skip 1567, color 0x655c3ab1c2100, color 0x5143ab142180, color 0x3511bb30c2a00, skip 114, skip
  114, skip 114, skip 639, skip 114, skip 114, skip 114, skip 114, skip 114, color 0x3511baa932400], branch
  [color 0x1d11bab142480, color 0x53c206030cd01, color 0x426506030ca01, skip 7, skip 7, skip 7, skip 114, color
  0x2591bab142580, color 0x5298b2b1cbd82, color 0x23c186050ca01, color 0x2d91bb3142480, color 0x4a3d06038ca01,
  color 0x3b98a831cd582, color 0x3a9cb2b1c8d82, color 0x424506058ca01, color 0x124506058ca01, skip 383, skip 383,
  color 0x6592bb3142180, color 0x291bab154200, skip 1567, color 0x2298b2b1cbd82, color 0x49cd32b0bc982, color
  0x3591bab0d4200, color 0x126406050ca01, skip 1745, color 0x4a4502030ce01, color 0xa6403850ca01, color
  0x2cb09a89cb802, color 0x2c89ab1bcd82, skip 1745, color 0xa053e600ca01, color 0x5298b2b1cb802], skip 114,
  branch [skip 7, skip 7, skip 7, skip 114, color 0x3a12433152c80, color 0xa123b3142c80, color 0x521252b143c80,
  color 0x52123b3142c80, skip 259, color 0xdb0038299203, color 0x2c123481a9384, color 0x434538d084a01, color
  0x134538d884a01, skip 383, skip 383, skip 1567, color 0x6212bb3142180, color 0x492bb3154200, skip 1567, color
  0x158633a298503, color 0x4d1cb2b0bd582, color 0x1d0cb2b44bd82, color 0x1b64389084a01, color 0x4b450080bb201,
  skip 1745, skip 643, color 0x25b0038298d03, color 0x11322c8311b84, color 0xb453e5084a01, skip 1745, color
  0x34538e084a01, skip 643], branch [skip 7, skip 7, skip 7, skip 114, skip 114, color 0x45463a1302d01, color
  0x55463a1304d01, color 0x6541be1304a01, color 0x345389084981, color 0x3453e1584a01, color 0x2b453e1581a01,
  color 0x43453e1584a01, color 0x3453e158ca01, skip 383, skip 383, skip 1567, color 0x6212bb3154180, color
  0x212bb3154200, color 0x51c5361304a01, color 0x501cb2b0cbd82, color 0x16453a1304a81, color 0x1c30060299203,
  skip 1745, color 0x3a11bb3154280, color 0xd64439304a01, color 0x14123100a9b84, color 0x2818acb4bd002, skip
  1745, color 0xd463a130c801, color 0x1283ce4498203], branch [skip 7, skip 7, skip 7, skip 114, skip 114, color
  0x4545060309a01, color 0x5546020309d01, skip 114, color 0x1d450080b9a01, color 0x4d45060309a01, color
  0x3db0060298a03, color 0x4545060309a01, color 0x1545060309a01, skip 383, skip 383, skip 1567, color
  0x6212bb3154180, color 0x212bb3154200, skip 1567, color 0x494d32b0bc982, color 0x1545020309a81, color
  0x14e4060309a01, skip 1745, color 0x3a11bb3154280, color 0x9e403830ca01, color 0x1012313b29c04, color
  0x5545060309a01, skip 1745, color 0xd45060309a01, color 0x1083b64298203], branch [skip 7, skip 7, skip 7, skip
  114, skip 114, color 0x44653e2b04a01, skip 114, skip 114, color 0x465389884a01, color 0x2898b2b4e3d82, color
  0x181d32b0e3c82, color 0x389d32b4e0d82, color 0x3898b2b45bc82, skip 383, skip 383, skip 1567, color
  0x2898abb165482, color 0x884b2b14b982, skip 1567, color 0x2098b2b563c82, color 0x4898b2b463d82, color
  0x1c643e1304a01, color 0x346506030ca01, color 0x2898b2b163c82, color 0x1898b2b4e3802, color 0x28b53a84e0982,
  color 0xc653e5304a01, skip 1745, color 0x2898b2b14b802, color 0x50b0ac84e3982], skip 7, skip 7, skip 7, skip
  114, skip 114, skip 114, skip 114, skip 114, branch [skip 383, skip 383, skip 1567, color 0x6292b9b142480,
  color 0x292a33143c80, skip 1567, color 0x1845389883201, color 0x5845389884a01, color 0x1045389884a01, skip 114,
  skip 114, skip 114, color 0x2a91bb3142480, skip 651, skip 114, skip 114, skip 114, skip 114, skip 114], branch
  [skip 383, skip 383, skip 1567, color 0x6512bb2942180, color 0x512bb2954200, skip 1567, color 0x2298b2b54bd82,
  color 0x2953ab142180, color 0x32953b30c2a00, skip 114, skip 114, skip 114, color 0x3d11bb3142280, skip 1803,
  skip 114, skip 114, skip 114, skip 114, skip 114], branch [skip 383, skip 383, skip 1567, color
  0x2bb0a81cbd582, color 0x118832b483982, color 0x2198a8354bd82, color 0x3d34a818cbd82, color 0x1d30a81c4bd82,
  color 0x23b0048298d83, color 0x1bb0060298a03, skip 1745, color 0x3a91bb3142280, color 0x5930060298a03, color
  0x3c30060298a03, color 0x29b0a804bd182, skip 1745, color 0x5bb0060298a03], branch [skip 383, skip 383, skip
  1567, color 0x6292bb3142180, color 0x292bb3154200, skip 1567, color 0x539d32b4b8d82, color 0x1b8cb2b448d82,
  color 0x429ce3610a505, color 0x1b83b66298203, skip 1745, color 0x3a91bb3142280, color 0x5903b66298203, color
  0x20b0048299583, color 0x2bb52c84b8982, skip 1745, color 0x3d2918123ae06], skip 114, skip 114, skip 383, skip
  383, skip 1567, branch [skip 387, skip 390, skip 479, skip 399, color 0x65a933142180, color 0x3612bb3942180,
  skip 407, color 0x465a933142180, skip 487, color 0x3612bb2942180], branch [skip 387, skip 390, skip 482, color
  0x3812bb3154200, skip 114, skip 114, color 0x3012bb3954200, color 0x4012bb3145200, skip 410, skip 490, color
  0x3012bb2954200], skip 1567, branch [skip 114, skip 114, color 0x3e5abb31c2100, skip 398, color
  0x5218b2b54b802, skip 114, color 0xd45366009a01], branch [skip 114, skip 114, color 0x3812bb3142180, skip 411,
  color 0x2d1d32b4b8802, skip 114, color 0xe463a600cd01], branch [skip 114, skip 114, skip 114, color
  0x2b11bab0d4200, color 0x318cb29c4b802, skip 114, skip 114, color 0x9453a600ca81], skip 114, skip 114, skip
  114, branch [skip 114, skip 114, skip 114, skip 114, skip 2177], branch [skip 114, skip 114, skip 114, skip
  114, color 0x3b123b2154280], skip 114, skip 114, skip 114, skip 114, skip 114, branch []]

private def part82_140_7 (α : Type) (skip color : Nat → α) (branch : List α → α) : α :=
  branch [branch [skip 255, color 0x1935ba030cd01, color 0x43b5c2130cd01, skip 7, skip 7, skip 7, skip 7, color
  0x58bd4e1298203, color 0x2ba8b4b4a3d82, color 0x6058acb203d82, color 0x2d49bb3152480, color 0x4c65ba138cd01,
  color 0x3b8ace1098203, color 0x4ba314329b84, color 0xbace1498203, color 0x38a2cb9498203, skip 383, skip 386,
  skip 479, color 0x2c9bb3152a00, skip 1567, skip 390, skip 483, color 0x3149bb30d2a00, skip 402, skip 495, skip
  639, skip 407, skip 410, skip 503, skip 506, skip 639, color 0x113a8e4098203], branch [color 0x1d49bab152480,
  color 0x3a353e030ca01, color 0x43b5c2030cd01, skip 7, skip 7, skip 7, skip 7, color 0x1465ba050c981, color
  0x52b89ab1a4d82, color 0x62b89ab184d82, color 0x465ba150c981, color 0x4c65ba038cd01, color 0x391d5e0ac8203,
  color 0x53a314329b84, color 0x391ad8304d203, color 0x391b8622cd583, skip 383, skip 479, color 0x5849bb3152a00,
  skip 1567, skip 390, skip 483, color 0x6415ba050ca81, skip 495, color 0x4c35ba030cd01, skip 407, skip 410, skip
  503, skip 506, color 0xc65ba100cd01, color 0x111b8642cd203], branch [color 0x18c9bab152480, color
  0x53b5be130ca01, color 0x1bb5ba030cd01, skip 7, skip 7, skip 7, skip 7, color 0x43e5ba150c981, color
  0x2e289c89b3d82, color 0x439dba148e501, color 0x28c9bb3152480, color 0x2ae0acbcb5582, color 0x1ae0a83cb5582,
  color 0x3abd2cb4e0d82, color 0x20ad34b4e3d82, color 0x3ad8acb463d82, skip 383, skip 386, skip 482, skip 1567,
  skip 390, skip 483, color 0x3649bb30d2a00, skip 402, color 0x4bb5ba130cd01, skip 407, skip 410, skip 503, skip
  506, color 0xbe5ba100cd01, color 0x52e0acbcb5002], branch [skip 7, skip 7, skip 7, skip 7, color
  0x524a3b3152c80, color 0xa4a3b3152c80, color 0x524a3b315ac80, color 0x524a3b315ac80, skip 259, color
  0xbdbce2298503, color 0x13a34c1a9384, color 0x5b5c090bcd01, color 0x5b65b890a4d01, skip 383, skip 386, skip
  479, color 0x4a4bab154200, skip 387, skip 390, skip 483, skip 486, skip 402, skip 495, skip 643, skip 407, skip
  410, skip 503, skip 506, color 0xb65ba100cd01, skip 643], branch [skip 7, skip 7, skip 7, skip 7, color
  0x2264bab152580, color 0x4535be130ca01, color 0x6535bd130ca01, color 0x4521be130ca01, skip 267, color
  0x3d35be130ca01, color 0x33a3144a9b84, color 0x435bd130ca01, color 0x5d25be130ca01, skip 383, skip 386, skip
  479, color 0x124bb355aa00, skip 1567, skip 390, skip 483, color 0x3124bb30d2a00, skip 402, skip 495, skip 1795,
  skip 407, skip 410, skip 503, skip 506, color 0xd35be100ca01, skip 1795], branch [skip 7, skip 7, skip 7, skip
  7, color 0x11b53a030c981, color 0x4035ba1309d01, color 0x5035ba1309d01, color 0x401dba118cd01, color
  0x1b53a130c981, color 0x49b5ba030cd01, color 0x3b5ace0c98203, color 0x41b5ba030cd01, color 0x11b5ba030cd01,
  skip 383, skip 386, skip 479, color 0x624bab154200, skip 387, skip 483, skip 486, skip 495, color
  0x3e49bb3152280, skip 407, skip 410, skip 503, skip 506, color 0x9b5ba100cd01, color 0x10dbce4298203], branch
  [skip 7, skip 7, skip 7, skip 7, color 0x44353a130c981, color 0x4435ba130cd01, color 0x5435ba130cd01, color
  0x4431ba130cd01, color 0x4353a130c981, color 0x4c35ba130cd01, color 0x182d34b0e3d82, color 0x3da8b48ce5582,
  color 0x5c35ba130cd01, skip 383, skip 386, skip 479, skip 482, skip 387, skip 390, skip 486, skip 402, color
  0x40a8b4b163d82, skip 407, skip 410, skip 503, skip 506, color 0xc35ba100cd01, color 0x50a8b4b4e3802], skip 7,
  skip 7, skip 7, skip 7, branch [skip 263, color 0x380ace2098583, color 0x1c65ba150c981, color 0x465ba150c981,
  color 0x5c65ba150c981, skip 383, skip 386, skip 479, color 0x3ca233153a80, skip 1567, skip 390, skip 483, color
  0x64153a190ca81, skip 402, skip 495, skip 647, color 0x4c353a130c981, skip 407, skip 410, skip 503, skip 506,
  skip 647], branch [color 0x28ca3b3152c80, color 0x1c42313b29c04, color 0x3d8d4e2298583, color 0xaa89cb1a3d82,
  color 0x5c3a312b49b84, skip 383, skip 479, color 0xe4bb3152a00, skip 1567, skip 390, skip 483, color
  0x32648ab0d3a00, skip 402, skip 495, color 0x38c9bb3152280, color 0x4c35ba130cd01, skip 407, skip 503, skip
  506, color 0x2e64d5850a305], branch [color 0x2d4a3b315ac80, color 0x22a8b4b4a3d82, color 0x5665c2148bd01, color
  0x5665ba1489d01, color 0x3d58b2b423d82, skip 383, skip 386, skip 482, skip 1567, skip 390, skip 483, color
  0x3564ba90dc200, skip 402, skip 495, color 0x6549be3932280, color 0x4d35ba130cd01, skip 407, skip 410, skip
  506, color 0x56653a158ce01], branch [color 0x1d4a3aa934480, color 0x4c61ba158cd01, color 0x1ad832b483d82, color
  0x5ad8b28c83d82, color 0x461ba158cd01, skip 383, skip 386, skip 479, skip 1567, skip 390, skip 483, color
  0x3264bb30d2a00, skip 402, skip 495, color 0x39e4bb3152280, color 0x4c31ba130cd01, skip 407, skip 410, skip
  503, color 0x6461ba158cd01], branch [skip 383, skip 386, skip 479, color 0x2e4bb3152a00, skip 387, skip 390,
  skip 483, skip 486, skip 402, skip 495, color 0x2ac9bb3152480, skip 651, skip 407, skip 410, skip 503, skip
  506, skip 651], branch [skip 383, skip 386, skip 479, color 0x534baa954200, skip 1567, skip 390, skip 483,
  color 0x32e4bb30d2a00, skip 402, skip 495, color 0x3d49bb3152280, skip 1803, skip 407, skip 410, skip 503, skip
  506, skip 1803], branch [skip 383, skip 386, skip 479, color 0x4ae03b3154200, skip 390, skip 483, skip 486,
  skip 402, skip 495, color 0x3ac9bb3152280, color 0x4db542130be01, skip 410, skip 503, skip 506, color
  0x5b8ace4498203], branch [skip 383, skip 386, skip 479, color 0x2cae33153a00, skip 387, skip 483, skip 486,
  skip 402, skip 495, color 0x3ac9bb3152280, color 0x62d4e3190a505, skip 407, skip 503, skip 506, color
  0x283a314329b84], branch [skip 383, skip 386, skip 479, skip 482, skip 387, skip 390, skip 486, skip 402, skip
  495, color 0x3ac9bb3152280, color 0x4835ba130cd01, skip 407, skip 410, skip 506, color 0xc65ba100cd01], branch
  [skip 383, skip 386, skip 479, skip 482, skip 387, skip 390, skip 483, skip 402, skip 495, color
  0x39c9bb30d2280, color 0x4db5ba130cd01, skip 407, skip 410, skip 503, color 0xde5ba100cd01], skip 383, skip
  386, skip 479, branch [skip 387, skip 390, skip 482, skip 402, skip 482, skip 482, skip 407, skip 410, skip
  482, skip 482], skip 1567, skip 390, skip 483, branch [skip 402, skip 486, skip 486, skip 407, skip 410, skip
  486, skip 486], skip 402, skip 495, branch [skip 407, skip 410, skip 503, skip 506, color 0x43c9bb3152280],
  branch [skip 407, skip 410, skip 503, skip 506, color 0x3b4a3b2154280], skip 407, skip 410, skip 503, skip 506,
  branch [], branch []]

private def part82_140_8 (α : Type) (skip color : Nat → α) (branch : List α → α) : α :=
  branch [skip 255, branch [skip 7, skip 7, skip 7, skip 7, skip 7, color 0x455e3a130ad01, color 0x55463a130cd01,
  color 0x4559ba130cd01, skip 255, color 0x3c2e4b9098203, color 0x4d8aab1d09605, color 0x42e4b9098203, color
  0x3a2e4b9098203, skip 383, skip 383, skip 1567, color 0x61d2bb3152180, color 0x229bb3152a00, color
  0x6251bb3452900, color 0xc2e4b9498203, color 0x3251bb30d2a00, color 0x251bb3452900, color 0x2838acd263d82,
  color 0x6251bb3152a00, color 0xd5c3a130cd01, color 0x4251bb3452900, color 0x442e4b9098203, color
  0x5412cba098583, skip 639, color 0x12964bc098203], branch [skip 7, skip 7, skip 7, skip 7, skip 7, color
  0x455e3a0309d01, color 0x55463a0309d01, color 0x45363a018cd01, skip 255, color 0x399603a099583, color
  0xb1603a299583, color 0x3b3e481061a03, color 0x3b1603a099583, skip 383, skip 383, skip 386, color
  0x6252e33153980, color 0x229bb3152a00, skip 1567, color 0x61c53a030cd81, color 0x3251bb30d2a00, color
  0x1d143a030cd01, color 0x2938acd263d82, color 0x3a51e33152a00, color 0x9dc3a030cd01, color 0x4251bb3452900,
  color 0x51c53a030cd81, color 0x21c53a030ca81, skip 639, color 0x131603c099203], branch [skip 7, skip 7, skip 7,
  skip 7, skip 7, color 0x445e3a2b0cd01, color 0x28b8acd263d82, color 0x6080acd203d82, skip 255, color
  0x28b8acd263d82, color 0x1838acd263d82, color 0x38bd2cd260d82, color 0x38b8acd263d82, skip 383, skip 383, skip
  1567, skip 479, skip 482, skip 1567, color 0x6309bad45a100, color 0x30d1bb3152a00, color 0x1c5c3a130cd01, color
  0x3809d2d432100, color 0x28b8b2b263d82, color 0xc5c3a3b0cd01, color 0x28ad3cd260802, color 0xc3d42533cd81,
  color 0x58b8acd263802, skip 639, color 0x50d0baba65002], branch [skip 7, skip 7, skip 7, skip 7, skip 7, color
  0x435e3a610cd01, color 0x53463a610cd01, color 0x4359ba610cd01, skip 257, color 0x3a0e4b9298203, color
  0x23960b8a98203, color 0x44a313b29c04, color 0x20e4b9298203, skip 383, skip 383, skip 386, skip 479, skip 482,
  skip 1567, color 0x6151bab0d2100, color 0x4938b2b23d582, color 0x1cbc42130cd01, color 0x151bab0d2100, color
  0x2938acb263d82, color 0xb5c3a390cd01, color 0x41518ab0d2100, color 0xb3d42513cd81, color 0x2938b2b25b802, skip
  639, color 0x16453a5b0ce01], skip 7, skip 7, skip 7, skip 7, skip 7, branch [skip 255, color 0x3dbd4e1098203,
  color 0xdbd4e1298203, color 0x383e48109d203, color 0x25bd4e1098203, skip 383, skip 383, color 0x58aa3b3152980,
  color 0xa9bb3152a00, skip 1567, color 0x60d23b31d2900, color 0xd23b3152980, color 0x32518b30d2a00, skip 399,
  skip 402, skip 495, skip 498, skip 639, color 0x25bd049298d83, color 0x40d23b3152980, color 0x2d289c89db802,
  color 0x15954bc098203], branch [skip 255, color 0x4d463a5b8cd01, color 0xa164bb298203, color 0x33964a2098583,
  color 0x3a164bb098203, skip 383, skip 383, skip 1567, skip 482, skip 1567, color 0x61523b31d2900, color
  0x1523b3452980, color 0x3151bb30d2a00, skip 399, skip 402, skip 495, skip 498, skip 639, color 0xd5c3a3c8e501,
  color 0x41523b31d2900, color 0x26453a548e281, color 0x12164bb098203], branch [skip 255, color 0x2b80acd203d82,
  color 0x1b80acd203d82, color 0x5b80ac8a03d82, color 0x23852cd083d82, skip 383, skip 383, skip 386, skip 479,
  skip 1567, color 0x651a3b345a900, color 0x1d23b3152980, color 0x3251bb18d2a00, skip 399, skip 402, skip 495,
  skip 498, skip 639, color 0x1e00acd203b02, color 0x451a3b345a900, color 0x41d23b3152980, color
  0x5050baba5d002], branch [skip 383, skip 383, skip 1567, color 0x62cabb3152180, color 0x2c9bb3152a00, skip 255,
  color 0x62c9bb3452100, color 0x351baa932480, color 0x32c9bb30d2a00, skip 255, skip 255, color 0x1a89bc3932480,
  color 0x3a91d45432a00, skip 255, skip 255, skip 255, skip 255, color 0x5ac9bc1932a00, skip 255], branch [skip
  383, skip 383, skip 1567, color 0x6552bb2952180, color 0x2a9bb3152a00, skip 1567, color 0x6551baac32100, color
  0x5c453a5b8ce01, color 0x32d1bb30d2a00, color 0x1cdc3a138cd01, color 0x2d1bab452100, color 0x2ab8acd263c02,
  color 0x3d11d2ac33a00, skip 639, color 0xcc3ba3d8cd01, color 0x4551baac32100, color 0x2a38ac84bd582, color
  0x62d1bb1952a00, skip 639], branch [skip 383, skip 383, skip 1567, color 0x62d1bb3152280, color 0x2a9bb3154200,
  color 0x6351baac32100, color 0xbbe481018a03, color 0x5b51baa8b4200, color 0x23be049298d83, color
  0x2d1bb3452100, color 0x29b8a85263d82, color 0x3a91d45433a00, skip 639, color 0x42d1bb3452100, color
  0x29b8a8023d582, color 0x1838acd25b802, skip 639], branch [skip 383, skip 383, skip 386, color 0x62d2bb3152180,
  color 0x2a9e33153a00, skip 1567, color 0x53bd2cd238d82, color 0x30d1baa954200, color 0x92ca53448107, skip 402,
  color 0x2bbd2cd238d82, color 0x3ad1e2b153a00, skip 639, color 0x20be649298583, color 0x2bbd2cd238802, color
  0xdd0acba5d002, skip 639], branch [skip 383, skip 383, skip 1567, skip 479, skip 482, skip 1567, color
  0x6151baac32100, color 0x3151bb30d2a00, color 0x183c42158cd01, color 0x151baac32100, skip 495, skip 498, skip
  639, color 0x201384b298d83, color 0x4151baac32100, color 0x20453a558ca81, skip 639], branch [skip 383, skip
  383, skip 386, skip 479, skip 482, skip 1567, color 0x61d1baa8b2100, color 0x5c453a590ce01, color
  0x2bb8acd25bb02, skip 402, skip 495, skip 498, skip 639, color 0x29d0acba5b002, color 0x41d18aa8b2100, color
  0x2bb8acd25b802, skip 639], skip 383, skip 383, skip 1567, branch [skip 387, skip 390, skip 479, skip 399, skip
  402, skip 479, skip 479, skip 407, skip 410, skip 479, skip 479], branch [skip 387, skip 390, skip 482, skip
  399, skip 402, skip 482, skip 482, skip 407, skip 410, skip 482, skip 482], skip 1567, branch [skip 390, skip
  390, skip 390, skip 398, skip 398, skip 398, skip 639], branch [skip 399, skip 402, skip 483, skip 411, skip
  414, skip 491, skip 639], branch [skip 399, skip 402, skip 486, skip 411, skip 414, skip 494, skip 639], branch
  [skip 399, skip 399, skip 399, skip 399, skip 399], branch [skip 402, skip 402, skip 402, skip 402, skip 402],
  branch [skip 407, skip 410, skip 495, skip 495, skip 495], branch [skip 407, skip 410, skip 498, skip 498, skip
  498], skip 639, branch [], branch [], branch [], branch [], skip 639, branch []]

private def part82_140_9 (α : Type) (skip color : Nat → α) (branch : List α → α) : α :=
  branch [branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, color 0x51a1bab15c480, color 0x5201ba9932480,
  skip 259, color 0x29d1bb0152480, color 0x29d1bab152480, color 0x29d1bb3152480, color 0x1a51baa8b2480, skip 383,
  skip 383, color 0x59a9bb3152280, color 0x1a9bab154200, skip 387, skip 390, skip 483, skip 486, skip 403, skip
  499, skip 502, color 0x41d1ba8132480, color 0x41d1bab4d2100, color 0x41d1bab152480, color 0xb453880a4a81, color
  0x5d9503c2c9a03, skip 643], branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, color 0x53a63a030cd01,
  color 0x23c1be030ca01, skip 267, color 0x3990060298a03, color 0x43523104a9b84, color 0x43a53e030ca01, color
  0x13a53e030ca01, skip 383, skip 383, color 0x5a2d3ab152180, color 0x59853b3152a00, skip 1567, color
  0x625d3ab1d2100, color 0x305d3ab152180, color 0x31dd3b30d2a00, color 0x13a43e030ca01, color 0x23c23e030cd01,
  color 0x4ba53a030ca81, color 0xba443830ca01, color 0x425d3ab1d2100, color 0x425d3ab152180, color
  0x23a53a030ca81, color 0xba53e030ca01, skip 1795], branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7,
  color 0x55463a030cd01, color 0x2541ba030cd01, color 0x3453a158c981, color 0x4993ce2298583, color
  0x118425424e107, color 0x3a93c83061a03, color 0x3c13ce2298583, skip 383, skip 383, color 0x5a29bb3154280, color
  0x5a01bab154200, color 0x51bd32030ce01, color 0xa93c82061d83, color 0x29453a030ce01, color 0x1c538612c9a03,
  color 0x6293ce2498283, color 0xd3c43830a501, color 0x2c9e35850a185, color 0x2ca89801bd582, color
  0x5413ce2298583, color 0xb463a100cd01, color 0x1293ce4498203], branch [skip 7, skip 7, skip 7, skip 7, skip 7,
  skip 7, color 0x543e42030cd01, color 0x2451ba030cd01, color 0x38a89291e3d82, color 0x2cac1ab8e4d82, color
  0x1cad1838e4d82, color 0x3ca89a89e4d82, color 0x2cbcc3118a605, skip 383, skip 383, color 0x5829bb3152280, color
  0x29bab154200, skip 1567, color 0x543d320309e01, color 0x143d42030ca81, color 0x14543a030cd01, color
  0x4c3d42030ca81, color 0xc543a030cd01, color 0x2cb89a89e4802, color 0x28a89c81bd582, color 0x243d42030ca81,
  color 0xc563a030cd01, color 0x54ad1ab8e4802], branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, color
  0x20db863299203, color 0x29389ab184d82, color 0x20939e1ac8503, color 0x4893ce2298583, color 0x3a154e0a98203,
  color 0x252314329b84, color 0x3893c83061a03, skip 383, skip 383, color 0x5929bb30d2280, color 0x5901bb30d2a00,
  skip 1567, color 0x563d320309e01, color 0x49289ab1bcd82, color 0x193c42030cd01, color 0x49289ab1bcd82, color
  0x2213848ae1d83, color 0x3a42311329c04, color 0x29289cb1bd002, color 0x29289ab1db802, color 0xb463a600cd01,
  color 0x16453a030ce01], skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, branch [color 0x563d4080ba181, color
  0x5cc63a038cd01, color 0x53d642048bd01, color 0x33954a2298583, color 0x15463a058cd01, skip 383, skip 383, color
  0x5902bb31d4200, skip 1567, color 0x653e320489d01, color 0xa13c83061a03, color 0x16453a048e281, skip 399, color
  0x4b289ae1bcd82, color 0x4e453a048e281, color 0x4d463a030cd01, color 0xbd43e048a501, color 0x5a13ce3298203,
  skip 506, color 0x65463a058cd01], branch [color 0x1d01baa932480, color 0x4a41ba038cd01, color 0x1e281abc85582,
  color 0x3e289a8984d82, color 0x4241ba058cd01, skip 383, skip 383, color 0x59823ab154180, skip 1567, color
  0x65023ab1dc100, color 0x1823ab154180, color 0x3201bb18d2a00, skip 399, color 0x4ab89ae184d82, color
  0x1a41ba050ca81, color 0x4a41ba030cd01, color 0x1ab89a81dcb02, color 0x45023b31da900, skip 503, color
  0x6241ba058cd01], branch [skip 383, skip 383, color 0x5aa9bb3152480, color 0x5a81bb3152a00, skip 395, skip 398,
  skip 491, skip 494, color 0x62b9db3152480, color 0x1ab9db3152480, color 0x483d4098ba281, skip 651, skip 411,
  skip 414, skip 507, skip 510, skip 651], branch [skip 383, skip 383, color 0x5aad3ab152180, color
  0x5d01baa934200, skip 1567, color 0x54c5320389e01, color 0x5c453a038ce01, color 0x14c53a038ca81, color
  0x14d43a038cd01, color 0x4aa89ab9e4c02, color 0x4cc53a038ca81, skip 1803, color 0xcd43a038cd01, color
  0x3c93ce4298203, color 0x2a289c81bd582, color 0x24c53a038ca81, skip 1803], branch [skip 383, skip 383, color
  0x5aa9bb0152280, color 0x5aa83b0154200, color 0x3913862298d83, color 0x913c82018d83, color 0x2113862498a83,
  color 0x1b9504a298d83, color 0x49a8983ce5582, color 0x63954e0a98203, color 0x54233130a9b84, color
  0x3893ce4298203, color 0x2ba89801bcd82, color 0x28289ab9dc802, color 0x5b95064298a03], branch [skip 383, skip
  383, color 0x4ba89a89bcd82, color 0x5a81e2b153a00, skip 1567, color 0x4ba89a89bcd82, color 0x5052213b2c184,
  color 0x18543a158cd01, color 0x4ba89a89bcd82, color 0x852314329b84, color 0x29c4a53249407, color
  0x8543a3d89d01, color 0x2ba89c89bd002, color 0x2ba89a89dc802, color 0x2852313b29c04], branch [skip 383, skip
  383, color 0x5aa9bb3152280, color 0x5902bb2984200, skip 1567, color 0x543d320589e01, color 0x14453a058ca81,
  color 0x14543a058cd01, color 0x4a2d1ab8e4d82, color 0x4c3d42058ca81, color 0x4c453a030ce01, color
  0xc543a058cd01, color 0x3813ce3298203, color 0x24453a058ca81, color 0xc463a058cd01], branch [skip 383, skip
  383, color 0x59a9bb30d2280, color 0x5981baa8b4200, skip 1567, color 0x513d320589e01, color 0x813c822e1d83,
  color 0x11543a058cd01, color 0x1a53ce12d0203, color 0x493d42058ca81, color 0x49453a030ce01, color
  0x93c23858cd01, color 0x2bb89a89dc802, color 0x4213ce3298203, color 0x9463a058cd01], skip 383, skip 383, branch
  [skip 387, skip 390, skip 479, skip 399, skip 479, color 0x1da9bb3152280, skip 407, skip 410, skip 487, color
  0x45a9bb3152280], branch [skip 387, skip 390, skip 482, skip 399, skip 482, color 0x3581bab934200, skip 407,
  skip 410, skip 490, color 0x3581baa934200], skip 1567, branch [skip 390, skip 390, skip 390, skip 398, skip
  398, skip 398, color 0x5933ce1298203], branch [skip 399, skip 483, skip 411, skip 414, skip 491, color
  0x54a89a81bcd82], branch [skip 399, skip 486, skip 411, skip 414, skip 494, color 0x2329a330d3a80], branch
  [skip 399, skip 399, skip 399, skip 399, skip 399], branch [skip 407, skip 410, skip 495, color
  0x39a9bb3152280, color 0x54a89ab9e4802], branch [skip 407, skip 410, skip 498, color 0x23a9a33153a80, color
  0x1613ce4298203], branch [color 0xcd43a030cd01, color 0x659386429d203, color 0x54c53a030ce01, color
  0x24c53a030ca81, skip 2183], branch [], branch [], branch [], branch [], branch [], branch []]

private def tree82_140 (α : Type) (skip color : Nat → α) (branch : List α → α) : α :=
  branch [(part82_140_0 α skip color branch), branch [skip 6, branch [skip 111, color 0x3858acd213982, color
  0x2298bb038ca01, color 0x2828b2b493982, color 0x55a3b2b13c480, color 0x5298bb130ca01, color 0x1810b2b413982,
  color 0x1518bb2d0ca01, color 0x44bb15298203, color 0x2828bc9c95582, color 0x3ad263313ad80, color
  0x6028ba8c95182, color 0x62d0bb5489a01, color 0x2828dae493982, color 0x2ad3bb3152480, color 0x3828ba9c95582,
  color 0x2c0bb5589a01, color 0x1298ba258cd01, skip 383, skip 383, skip 1567, color 0x65d2e3313a180, color
  0x5d2e33153a00, skip 1567, color 0x5d3b2b13a180, color 0x65b3bab10c200, color 0x1a98bb150ca01, color
  0x5298bb050ca01, skip 1743, color 0x4bd1bb3152280, color 0x5c13c92298603, color 0x1e28ba8495302, color
  0xa38c62d09b01, skip 1743, color 0x2e28ba8495182, color 0x2e28ba8495182, color 0x45abe2a93a300], branch [skip
  6, color 0x2ca8b434e3d82, skip 799, color 0x3e38c2018cd01, skip 806, color 0x2918ba030cd01, color
  0x14a8b2b4c3d82, skip 7, skip 14, color 0x41bce5298a03, skip 807, color 0x54a89a89e3d82, color 0x6538c20489d01,
  color 0x2ca8bae484582, skip 814, color 0xc1bce2298583, color 0x5418ba058cd01, color 0x241bce5298203, skip 383,
  skip 1567, color 0x4ad2bb3152180, color 0x2d2e33153a00, skip 1567, color 0x348532b152180, color
  0x64b53b30d2a00, skip 399, skip 498, color 0x3ad1bb3152280, color 0x1c2bce2498583, color 0x1cd8ac04e3b02, color
  0x2ca0ba8ce4002, color 0x2ca8bc04e5582, color 0x2ca8ba84e4582, color 0x2ca8ba84e4582, color 0x432d3aa952300],
  skip 6, skip 6, skip 799, skip 799, branch [skip 6, skip 6, color 0x12a8b4b463d82, skip 7, skip 7, skip 7, skip
  7, skip 7, skip 7, color 0x49da313b29c04, skip 14, skip 14, skip 799, color 0x5aa8bcbc65582, skip 383, skip
  383, skip 799, color 0xd1b2b153a00, skip 799, skip 799, color 0x60d1b2b153a00, color 0x1c98ba138cd01, color
  0x4b98ba048b501, color 0x38d1b2b153a00, skip 799, color 0x1ad8ac84e3b02, color 0xb98ba2c8b501, color
  0x2ba8bc84e5582, color 0x2aa8bc84e5582, skip 799, skip 799], branch [skip 6, skip 6, color 0xaa8b2b483d82, skip
  7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 14, skip 14, color 0x22a8b2b385582, skip 14, skip 383,
  skip 383, skip 806, color 0x3aa8b2b483d82, skip 806, color 0x52a8b2b483d82, skip 806, color 0x1bb8c2118cd01,
  skip 806, color 0x2ba8b3b485582, skip 806, color 0x4438e2398cd01, skip 806, color 0x2858acb4bd002, color
  0x2828b2b4db802, skip 806, skip 806], skip 6, skip 6, skip 6, skip 6, skip 7, skip 7, skip 6, skip 6, skip 7,
  skip 7, skip 7, skip 7, skip 6, skip 6, skip 6, skip 6, skip 383, skip 6, skip 799, branch [skip 6, color
  0x3652bb30d2180, color 0x3e52bb3152180, color 0x652bb3152180, color 0x3e52a33153980, skip 799, skip 7, skip 7,
  skip 7, skip 7], branch [skip 6, color 0x3052b1b153a00, color 0x6052e33153a00, skip 806, color 0x2852bb3152180,
  skip 806, skip 7, skip 7, skip 7, skip 7], skip 6, skip 6, skip 6, branch [color 0x1631d92cb0384, color
  0x2c58ac84bd302, color 0x2198ba150ca81, skip 799, skip 799], skip 6, branch [skip 7, skip 7, color
  0x49d99dbb29404, color 0x3ad23b3152980, color 0x432d32a952180], skip 6, skip 799, skip 6, skip 7, skip 6, skip
  7, skip 6, skip 7, skip 6], branch [skip 99, branch [skip 18, color 0x4540bb038ca01, color 0x4538bb050ca01,
  color 0x1d40bb038ca01, color 0x2283b2b13a480, color 0x5438bb030ca01, color 0x4538bb030ca01, color
  0x1438bb050ca01, color 0x4c0083050ca01, color 0x2438bb050ca01, color 0x2283b2b13a580, color 0x6438bb050ca01,
  color 0x4438bb048d201, color 0x4438bb050ca01, color 0x2a83bb3152480, color 0x3d40bb050ca01, color
  0x41b8bb050ca01, color 0x1438bb050ca01, skip 383, skip 383, skip 1567, skip 1731, color 0x283b2b13c200, skip
  1567, color 0x6283b2b53a100, skip 1731, skip 1584, color 0x3a83b2b152180, color 0x3a83b2b154200, color
  0x3851bb315a280, color 0x253bab95c300, color 0x4438bb050ca01, skip 1584, color 0x4283b2b13a180, color
  0xc3b3e0530a01, color 0xd46430538a01, color 0x4053baa95a300], branch [skip 99, color 0x64ad2c3093d82, color
  0x5bc342038cd01, color 0x4641ba038cd01, color 0x2483bab152480, color 0x429a862049583, color 0x148d32b4c3d82,
  skip 7, skip 107, color 0x1abd95048a03, color 0x143b3a050c981, color 0x528a9c0993d82, color 0x543b3a048e501,
  color 0x2c8d3ae484582, color 0x2a83bb3152480, color 0x3c2b3a058cd01, color 0x42bb3a0589d01, color
  0x143b3a058cd01, skip 383, skip 1567, skip 1731, color 0x483bb3152a00, skip 1567, color 0x6483bab55a100, skip
  1731, skip 399, skip 498, color 0x3a81bb3152280, color 0x4c3d3a030ce01, color 0x1cad2c0093b02, color
  0x4483ba8d32100, color 0x4483bab152180, color 0x243b3a050ca81, color 0x2cad2c6093802, color 0x2c8aac0493d82],
  skip 99, skip 99, branch [color 0x54433a138cd01, color 0x1c433a038cd01, color 0x2b8ab4b213d82, skip 7, skip 7,
  skip 7, skip 7, color 0x538a9c8993d82, color 0x33a2acd093d82, color 0x600aacd203d82, color 0x2983bb3152480,
  color 0x1b82acd093d82, color 0x3b8aacd210d82, color 0x443b3a590cd01, skip 383, skip 383, skip 1567, skip 1731,
  color 0x281bb3152a00, skip 1567, color 0x6503bab1d2100, skip 1731, color 0x618552d132380, color 0x183babc32100,
  color 0x3883bab152180, color 0x3903d451b2a00, skip 639, color 0x1b8aac8213b02, color 0x4503bab1d2100, color
  0x4503bab152180, color 0x5ba8acd20b802, skip 639, color 0x2b8aac8213d02], branch [skip 99, color
  0x54433a038cd01, color 0x34433a038cd01, skip 7, skip 7, skip 7, skip 7, skip 7, color 0x54433a038cd01, color
  0x2441bb038a501, skip 107, color 0x3c433a058cd01, color 0x453b3a0589d01, color 0x14433a038cd01, skip 383, skip
  383, skip 1731, color 0x5801bab154200, skip 1567, color 0x1c4332038cd01, skip 1731, color 0x14433a038cd01,
  color 0x651bc91281a03, color 0x4c433a038ca81, color 0x4c433a038cd01, color 0xc433a038cd01, color
  0x2c8d1a8993802, color 0xc433a03b4d01, color 0x24433a038ca81, color 0xc433a038cd01, color 0x2ad09ab994802],
  branch [skip 99, color 0x542b3a138cd01, color 0x543b3a0489d01, skip 99, skip 7, skip 7, skip 7, skip 7, skip 7,
  skip 7, color 0x2828bce495582, skip 107, color 0x1a80acbc95582, color 0x443b3a2c89d01, skip 107, skip 383, skip
  383, skip 1567, color 0x81bab154200, skip 1567, color 0x6083bab1d2100, skip 1731, color 0x1cc33a138cd01, color
  0x83bab1d2100, color 0xa8d2cb493d82, color 0x5a13ce1298203, color 0xc3b3a3c8e501, color 0x4083bab1d2100, color
  0x4083bab152180, color 0x521bc912e0203, color 0x28ad2ce493802, color 0x2ad0acbc95002], branch [skip 99, skip
  99, color 0x1bb9c2030cd01, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 107, skip 107, color
  0x2a8d32b380d82, skip 107, skip 383, skip 383, skip 1567, skip 1731, skip 1567, color 0x6103bab1d2100, skip
  1731, color 0x41c33a138cd01, color 0x103bab1d2100, color 0x3953bab05a180, color 0x2b90b2b483d82, color
  0x1bad2cb083d82, color 0x4103bab1d2100, color 0x4113bab052180, color 0x582d2cb093802, color 0x9bb3a600cd01,
  color 0x2850b2b493802], skip 99, skip 99, skip 99, skip 99, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7,
  skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 383, skip 99, skip 1567, skip 1731, branch [skip 99, color
  0x6003bb3152a00, color 0x6003a3313c280, color 0x3803a3313c280, color 0x2803a3313a980, color 0x2003a3313c280,
  skip 7, skip 7, skip 7, skip 7], skip 99, skip 99, skip 99, branch [skip 399, color 0x3e03bab152180, color
  0x21bb3a150ca81, color 0x3e053b3152280, color 0x41bb3a158cd01], branch [skip 7, skip 107, color
  0x3803a3355a900, color 0x38023ab55c100, color 0x3003baad32100], skip 99, skip 99, branch [skip 7, skip 7, skip
  7, skip 7, color 0x4381bb3152280], skip 99, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7], (part82_140_1 α
  skip color branch), branch [branch [skip 18, color 0x5400be010ca01, color 0x3c00be050ca01, color
  0x1c00be038ca01, color 0x204532b0d2480, color 0x1400be030ca01, color 0x4500be030ca01, color 0x543883050ca01,
  color 0x1400bd050ca01, skip 18, color 0x385232b0c3d80, color 0x6400be050ca01, color 0x543886048d201, color
  0x443886050ca01, color 0x28453b30d2480, color 0x3c00be050ca01, color 0x2c98ba8c4d582, color 0x4400bd050ca01,
  skip 383, skip 383, skip 1567, color 0x604532b0d2180, skip 1733, skip 1567, color 0x60353ab0c2100, skip 1733,
  skip 1584, color 0x58453ab8b2180, color 0x381532b0c3a00, color 0x3841bb30d2280, color 0x4c3882030cd01, color
  0x443883850ca01, skip 1584, color 0x404532b0d2180, color 0x401d32b0d3a00, color 0x2ca8ba844d182, color
  0x1400be050ca01], skip 102, branch [color 0x4aa0b43463c82, color 0x3ca8c2d263c82, color 0x4601ba038cd01, skip
  102, skip 102, skip 7, skip 7, color 0x219b8652c8a03, color 0x400612190cd01, color 0x2ca89a89c3c82, color
  0x34a8bae4c5582, color 0x2ac8bc6404d82, skip 102, skip 102, skip 102, skip 102, skip 383, skip 1567, color
  0x64c53ab0d2180, skip 1733, skip 102, skip 102, skip 102, skip 399, skip 102, color 0x3ac1bb310a280, skip 102,
  skip 407, color 0x44c50ab0d2100, skip 102, skip 102, color 0x2aa8bc644d002, skip 102], branch [color
  0x4605ba138cd01, color 0x4105ba038cd01, color 0x2ba0adb465482, skip 102, skip 102, skip 102, skip 7, skip 7,
  skip 7, color 0x41053a610c981, color 0x4424b13b29c04, color 0x2ac8b4b423d82, color 0x2da0b2b403c82, skip 102,
  skip 102, skip 102, skip 102, skip 383, skip 1567, color 0x6492bb30c2180, skip 1733, skip 102, skip 102, skip
  102, skip 402, skip 102, color 0x3c91bb30c2280, skip 102, color 0x1b20ad844bb02, skip 410, skip 102, skip 102,
  color 0xe3dc2150c801, skip 102], branch [color 0x229e4b90e0203, color 0x591e33a0c8583, color 0xbc8acd263d82,
  skip 7, skip 7, skip 7, skip 7, color 0x2ba89a89cbd82, color 0x211e4bb0e0203, color 0x6048acd203d82, color
  0x2d41bb30d2480, color 0x1aa8b83a4d582, color 0x33214bca9c04, color 0x252cbab8cd582, skip 383, skip 383, skip
  1567, color 0x6542bb30d2180, skip 1733, skip 1567, color 0x6541bab0d2100, skip 1733, color 0x1d843a138cd01,
  color 0x541bab0d2100, color 0x2bc8acd263d82, color 0x3911c330d2a00, skip 639, color 0x551bab0da400, color
  0x45418ab0d2100, color 0x45543ab0da180, color 0x451c3b18d2a00, skip 639, color 0x3551baa8b2400], branch [skip
  102, color 0x1923ce2298583, color 0x1d23c81061d83, skip 7, skip 7, skip 7, skip 7, skip 7, color
  0x54063a038cd01, color 0x2401ba038cd01, skip 110, color 0x1aa8983c4d582, color 0x3aa89a89cd582, color
  0x22a89ab9cd582, skip 383, skip 383, color 0x5ac53ab0d2180, skip 1733, skip 1567, color 0x5405320389e01, skip
  1733, color 0x15043a038cd01, color 0x1d1b8612c9a03, color 0x4c053a038ca81, color 0x4c053a030ce01, color
  0xd043a038cd01, color 0x2ca89a89cb802, color 0x2aa89c81bd582, color 0x14053a038ca81, color 0xc063a038cd01,
  color 0x14053a038ce01], branch [skip 102, color 0x4223ce1298583, color 0x1a33ce1298203, skip 7, skip 7, skip 7,
  skip 7, skip 7, skip 7, color 0x21bce12c0203, skip 110, color 0x1aa8b83c65482, color 0x3ac8ac8c65582, skip 110,
  skip 383, skip 383, skip 1567, skip 1733, skip 1567, color 0x60c53ab1d2100, skip 1733, color 0x1c843a138cd01,
  color 0xc53ab1d2100, color 0xac8acb463d82, color 0x5e23ca1298603, color 0x1aa8bb044d582, color 0x40c50ab1d2100,
  color 0x41c53ab0d2180, color 0x40d1ba9934200, color 0x2e28ba844d582, color 0x2ac8acbc65002], branch [skip 102,
  color 0x5381c2130cd01, skip 102, skip 102, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 110,
  color 0x1ba832b403c82, skip 110, skip 110, skip 383, skip 383, skip 1567, color 0x61453ab0d2180, skip 1567,
  color 0x6141bab0d2100, skip 1733, color 0x4c01ba138e501, color 0x141bab0d2100, color 0x3828b2b463c82, color
  0x43a8b2b503c82, color 0x1ba8b2b403c82, color 0x41418ab0d2100, color 0x41453ab0d2180, color 0x4151ba98b4200,
  color 0x9be42650c801, color 0x53a8b2b403c82], skip 102, skip 102, skip 102, skip 102, skip 7, skip 7, skip 7,
  skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 383, skip 383, skip 1567, branch
  [skip 387, color 0x1642bb30d2180, color 0x3e42bb30d2180, color 0x642b9b0d2100, color 0x3e1522b0c3980, color
  0x36453ab8b2180, skip 7, skip 7, skip 7, skip 7], skip 1733, skip 102, skip 102, skip 102, branch [skip 399,
  skip 399, color 0x439d3b30d2a00, color 0x3e423b30d4280, color 0x5428ba844d302], branch [skip 7, color
  0x404539b0d2100, skip 110, color 0x38423ab0d4100, color 0x30453aa8b2100], skip 102, skip 102, branch [skip 7,
  skip 7, skip 7, skip 7, color 0x43d1bb30c2280], skip 102, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7],
  (part82_140_2 α skip color branch), (part82_140_3 α skip color branch), (part82_140_4 α skip color branch),
  (part82_140_5 α skip color branch), (part82_140_6 α skip color branch), (part82_140_7 α skip color branch),
  (part82_140_8 α skip color branch), (part82_140_9 α skip color branch), branch [branch [skip 7, skip 7, skip 7,
  skip 7, skip 7, skip 7, skip 7, color 0x5209ba9932480, skip 259, color 0x2989bb3152480, color 0x2989bab152480,
  color 0x2989bb3152480, color 0x1a51baa8b2480, skip 383, skip 383, skip 1567, skip 482, skip 387, skip 390, skip
  483, skip 486, skip 403, skip 406, skip 498, color 0x189bab152480, color 0x4189bab4d2100, color
  0x4189bab152480, color 0x5e28acd4e3802, color 0x2e50ac8163d82, skip 643], branch [skip 7, skip 7, skip 7, skip
  7, skip 7, skip 7, skip 7, color 0x2a80bae4dd182, skip 267, color 0x1828a83ce5182, color 0x29a8bc8be5582, color
  0x43d3e530ca01, color 0x29a8bcbc65582, skip 383, skip 383, skip 1567, skip 482, skip 1567, color
  0x620d3ab1d2100, color 0x20d3ab152180, color 0x318d3b3152a00, color 0x1d3c3e130ca01, color 0x20d3ab1d2100, skip
  498, color 0x19a8ac84e3b02, color 0x420d3ab1d2100, color 0x420d3ab152180, color 0x29a8bc84e5582, color
  0x5da3ce1298203, skip 1795], branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, color
  0x42b9ba130cd01, color 0x5a09baa934480, color 0x5abcba130e501, color 0x3da8a80ce5582, color 0x2028acbce5582,
  color 0x2423ce1298203, skip 383, skip 383, skip 1567, skip 482, skip 390, color 0xc23ce1298203, color
  0x3261bb30d2a00, skip 406, skip 498, color 0xabc3a130cd01, color 0x2828bc8ce5002, color 0x4423ce1298203, color
  0x22bd3a130ca81, color 0xabe3a100cd01, color 0x5028acbce5002], branch [skip 7, skip 7, skip 7, skip 7, skip 7,
  skip 7, skip 7, color 0x41b9ba030cd01, color 0x2a09bb3152c80, color 0x5d3cba0309d01, color 0x1928a83ce5582,
  color 0x214d3ab8e4d82, color 0x5948babc64d82, skip 383, skip 383, skip 1567, skip 482, skip 387, color
  0xb23ce1298203, color 0x3209e2b153a00, skip 403, skip 498, color 0x9bc3a030cd01, color 0x2928bc8ce5002, color
  0x2938ac84e3d82, color 0x21bd3a030ca81, color 0xd3e3a0309d01, color 0x5128acbce5002], branch [skip 7, skip 7,
  skip 7, skip 7, skip 7, skip 7, skip 7, color 0x2960b2b403d82, color 0x3e28949433d82, color 0x2928acb463d82,
  color 0x1928a83463d82, color 0x392d2cb460d82, color 0x210d32b463d82, skip 383, skip 383, skip 1567, skip 482,
  skip 1567, color 0x2128acb463d82, skip 483, color 0x1cbc3a130cd01, color 0x2948b2b463d82, color
  0x1928ac8433d82, color 0x2928bc8c35002, color 0x2938acb463802, color 0x2928b4b45b802, color 0xb3e3a600cd01,
  color 0x5128acb463802], skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, branch [color 0x1d09baa932480,
  color 0x2ba8ace483d82, color 0x1ba82ce483d82, color 0x5ae0ba8b85582, color 0x23ad2ce083d82, skip 383, skip 383,
  skip 1567, skip 1567, color 0x650a3ab1dc100, color 0x318a3ab054180, color 0x3209bb1952a00, skip 399, color
  0x50a3ab9b4100, skip 498, color 0x1043ca2298583, color 0x1e28ac84dbb02, skip 410, skip 503, color
  0x5380ace4db802], branch [skip 383, skip 383, skip 1567, skip 482, skip 395, skip 398, skip 491, skip 494,
  color 0x3a89bb3152480, color 0x289bb34d2100, skip 498, skip 651, skip 411, skip 414, skip 507, skip 510, skip
  651], branch [skip 383, skip 383, skip 1567, skip 482, skip 1567, color 0x628d3ab1d2100, color 0x28d3ab152180,
  color 0x3289bb3152a00, color 0x1ccc3a138cd01, color 0x28d3ab1d2100, skip 498, skip 1803, color 0x1aa8ac83e5302,
  color 0x428d3ab1d2100, color 0x428d3ab152180, color 0x6289ba9934200, skip 1803], branch [skip 383, skip 383,
  skip 1567, skip 482, skip 398, color 0x39a8a83ce5582, color 0x5b09baa934200, color 0x41a8a83ce5302, color
  0x49a8a83ce5582, skip 498, color 0x58a3ce1298203, skip 414, color 0x39a8a804e3d82, color 0x1828acbcdd002, color
  0x58a3ce1298203], branch [skip 383, skip 383, skip 1567, skip 482, skip 395, color 0x5c3d3a2c89e01, color
  0x3089baa954200, color 0x43a8ac8ce5302, color 0x4ba8ac8ce5582, skip 498, color 0x5923ce6298203, skip 411, color
  0x2bb8ac8ce5002, color 0x2da8bc8bdd002, color 0x283a319b29384], branch [skip 383, skip 383, skip 1567, skip
  482, skip 1567, color 0x503d325489e01, skip 494, color 0x183c3a158cd01, color 0x2a4d3ab8e4d82, skip 498, color
  0x483d3a530ce01, color 0x8543a3d8cd01, color 0x2a28bc8be5002, skip 510, color 0x2a0d2c84e3d82], branch [skip
  383, skip 383, skip 1567, skip 482, skip 1567, color 0x25a8acbc65582, skip 491, color 0x43a8acdc63b02, color
  0x1a63ca1298583, skip 498, color 0x1263ca5298583, color 0x29a8acbc5b002, color 0x3a23ce1298203, skip 507, color
  0x5a23ce1298203], skip 383, skip 383, skip 1567, skip 482, skip 1567, branch [skip 390, skip 390, skip 398,
  skip 398, skip 398, color 0x5228ac84e3d82], branch [skip 399, skip 406, skip 483, skip 411, skip 414, skip 491,
  color 0x2d3d2c80e3d82], branch [skip 399, skip 406, skip 411, skip 414, skip 494, color 0x2329a330d3a80],
  branch [skip 399, skip 399, skip 399, skip 399, skip 399], branch [skip 402, skip 402, skip 402, color
  0x380a3ab1d4100, color 0x54a8acbce5002], skip 498, branch [color 0xd4c3a3b0ce01, color 0x6163ca2298583, color
  0x4163ca2298583, color 0x5163ca2298583, skip 2183], branch [], branch [], branch [], branch [], branch [],
  branch []], branch [branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 259, color
  0x29d03b315a480, color 0x29d1bab15a480, color 0x1191baa832480, color 0x1a11baa8b2480, skip 383, skip 383, skip
  386, skip 479, skip 387, skip 390, skip 483, skip 486, skip 403, skip 402, skip 495, color 0x41d03ab15a480,
  color 0x4191bab4d2100, color 0x41d1bab15a480, color 0x45be4b9298203, color 0xb39c2600cd01, skip 643], branch
  [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 267, color 0x1828b2b483982, color
  0x3abd32b480982, color 0x3c1bd530ca01, color 0x13c1ba230cd01, skip 383, skip 383, skip 386, skip 479, skip
  1567, color 0x62153ab1d2100, color 0x32153ab052180, color 0x31953b30d2a00, color 0x539c3e130ca01, skip 402,
  skip 495, color 0xd1c43bb0ca01, color 0x42153ab1d2100, color 0xbc1e5533ca01, color 0xb9d42233ca81, color
  0xbb1be600ca01, skip 1795], branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, color
  0x31d4090bc981, color 0x4b41ba138cd01, color 0x2d39c2130cd01, color 0x539c2130cd01, color 0x3828b2b403d82, skip
  383, skip 383, skip 386, skip 479, skip 390, skip 483, color 0x3211bb30d2a00, skip 402, skip 495, color
  0xd39c2130bd01, color 0x2828b28c83d82, color 0xd41e2133cd01, color 0x2539c2130ca81, color 0xb41ba100cd01, color
  0x5028b2b483d82], branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, color
  0x2a01bb3152c80, color 0x49b9c2030cd01, color 0x192832b384d82, color 0x41b9c2030cd01, color 0x11b9c2030cd01,
  skip 383, skip 383, skip 386, skip 479, skip 387, color 0x61b9c2030cd01, skip 486, skip 403, skip 495, color
  0xd3442018bd01, color 0x2928b28c83d82, color 0x9c1e2033cd01, color 0x21b9c2030ca81, color 0xd363a018cd01, color
  0x5128b2b384d82], branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, color 0x431c098bcd01,
  color 0x28a8b2b483d82, color 0x18a832b483d82, color 0x38ad32b480d82, color 0x38a8b2b403d82, skip 383, skip 383,
  skip 386, skip 479, skip 387, color 0x20a8b2b483d82, skip 486, skip 403, skip 402, color 0xc1c3a3b0cd01, color
  0x2880b2b4e3802, color 0x2880acb4e3802, color 0x2880b2b4db802, color 0xc31ba600cd01, color 0x5080b2b4e3802],
  skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, branch [skip 383, skip 383, skip 386, skip 479,
  skip 395, skip 398, skip 491, skip 494, color 0x481c4090bd181, skip 402, skip 495, skip 651, skip 411, skip
  414, skip 507, skip 510, skip 651], branch [skip 383, skip 383, skip 386, skip 479, skip 1567, color
  0x62953ab1d2100, color 0x32953ab052180, color 0x3291bb30d2a00, color 0x44b9c2158cd01, skip 402, skip 495, skip
  1803, color 0xc9bba3d8cd01, color 0x42953ab1d2100, color 0x2a00acb4bd002, color 0x6291ba9d34200, skip 1803],
  branch [skip 383, skip 383, skip 386, skip 479, skip 398, skip 491, color 0x5b103aa8b4200, color
  0x41a83abc85302, skip 402, skip 495, color 0x5943ce0a98203, skip 414, skip 507, color 0x1983aa934200, color
  0x2923b31d4280], branch [skip 383, skip 383, skip 386, skip 479, skip 395, color 0x3d28b28c83d82, skip 494,
  color 0x2bb8ac8c85302, skip 402, skip 495, color 0x5943ce6298203, skip 411, color 0x2b852cb4b8802, skip 510,
  color 0x3ad32b480d82], branch [skip 383, skip 383, skip 386, skip 479, skip 395, color 0x6111baa832100, skip
  494, color 0x4039c2158cd01, skip 402, skip 495, color 0x4841ba530ce01, skip 411, color 0x4111baa832100, skip
  510, color 0xc39c2600cd01], branch [skip 383, skip 383, skip 386, skip 479, skip 1567, skip 398, skip 491,
  color 0x2bc0acdc83b02, skip 402, skip 495, color 0x43a8b2b483d82, color 0x941ba3d8cd01, skip 414, skip 507,
  color 0x939c2600cd01], skip 383, skip 383, skip 386, skip 479, skip 1567, branch [skip 390, skip 390, skip 398,
  skip 398, skip 398, color 0x9b9c2600b501], branch [skip 399, skip 402, skip 411, skip 414, skip 491, color
  0xe39c2600cd01], branch [skip 399, skip 402, skip 486, skip 411, skip 414, skip 494, color 0x2311a330d3a80],
  branch [skip 399, skip 399, skip 399, skip 399, skip 399], skip 402, skip 495, branch [color 0xcc1ba3b0cd01,
  color 0x65c3ce1298203, color 0xc9d42533ce01, color 0x55c3ce1298203, skip 2185], branch [], branch [], branch
  [], branch [], branch [], branch []], branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7,
  skip 7, skip 259, branch [skip 383, skip 383, skip 1567, color 0x20de4ba298503, color 0x9802cd103d82, skip 390,
  skip 483, skip 486, skip 403, skip 406, skip 499, skip 502, skip 643, skip 414, skip 507, skip 510, color
  0x2c2a3b2152c80], branch [skip 383, skip 383, skip 386, color 0x62a2bb3152180, color 0x2cae33153a00, skip 387,
  skip 483, skip 486, skip 403, skip 406, skip 499, skip 502, skip 643, skip 411, skip 507, skip 510, color
  0x2c223b3152c80], branch [skip 383, skip 383, skip 1567, skip 479, skip 482, skip 387, skip 390, skip 486, skip
  403, skip 406, skip 499, skip 502, skip 643, skip 411, skip 414, skip 510, color 0x2c223b3152c80], branch [skip
  383, skip 383, skip 386, skip 479, skip 482, skip 387, skip 390, skip 483, skip 403, skip 406, skip 499, skip
  502, skip 643, skip 411, skip 414, skip 507, color 0x29a23b30d2c80], skip 383, skip 383, skip 1567, branch
  [skip 387, skip 390, skip 479, skip 399, skip 402, skip 479, skip 407, skip 410, skip 479, skip 479], branch
  [skip 387, skip 390, skip 482, skip 399, skip 402, skip 482, skip 407, skip 410, skip 482, skip 482], skip 387,
  skip 390, skip 483, skip 486, skip 403, skip 406, skip 499, skip 502, skip 643, branch [], branch [], branch
  [], branch [], branch [], skip 643], branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7,
  skip 7, skip 7, branch [skip 383, skip 383, skip 1567, color 0x6522bb2952180, color 0x55abb2954200, skip 398,
  skip 491, skip 494, color 0x1bd43e130ca01, color 0x5b98060298a03, color 0x5aa53b3152180, color 0x63d8060298a03,
  skip 1795, skip 414, skip 507, skip 510, color 0x5bd8060298a03], branch [skip 383, skip 383, skip 1567, color
  0x65253aa932180, color 0x52d62b153a00, skip 395, skip 491, skip 494, color 0x32313ca9c04, color
  0x5b9bce6298203, color 0x5aa53a8932180, color 0x3d2d62b153a00, skip 1795, skip 411, skip 507, skip 510, color
  0x29323104a9b84], branch [skip 383, skip 383, skip 1567, color 0x65253aa932180, color 0x52d3b315aa00, skip 395,
  skip 398, skip 494, color 0x18543d130ca01, color 0x4d453e058b201, color 0x5d253aa932180, color 0x5d2d3ab934200,
  skip 1795, skip 411, skip 414, skip 510, color 0x8463d530ca01], branch [skip 383, skip 383, skip 1567, color
  0x61a53aa8b2180, color 0x1ad3b30d2a00, skip 395, skip 398, skip 491, color 0x63a0048299583, color
  0x1a53aa8b2100, color 0x59a53aa8b2180, color 0x59953b30d2a00, skip 1795, skip 411, skip 414, skip 507, color
  0x2ba8ac815b982], skip 383, skip 383, skip 1567, branch [skip 387, skip 390, skip 479, skip 399, skip 402, skip
  479, skip 407, skip 410, skip 487, skip 1795], branch [skip 387, skip 390, skip 482, skip 399, skip 402, skip
  482, skip 407, skip 410, skip 490, skip 1795], skip 1567, branch [skip 390, skip 390, skip 390, skip 1795, skip
  398, skip 398, skip 398, color 0x595bce4298203], branch [skip 403, skip 406, skip 483, skip 1795, skip 411,
  skip 414, skip 491, color 0x2d28ac813d182], branch [skip 403, skip 406, skip 486, skip 1795, skip 411, skip
  414, skip 494, color 0x23252330d3a80], branch [skip 399, skip 399, skip 399, color 0x3e253b3152280, skip 1795],
  branch [skip 402, skip 402, skip 402, color 0x3822bb355a100, skip 1795], branch [skip 407, skip 410, skip 495,
  color 0x3da53ab152180, skip 1795], branch [skip 407, skip 410, skip 498, color 0x23a5233153a80, skip 1795],
  skip 1795, branch [], branch [], branch [], branch [], branch [], skip 1795], branch [skip 7, skip 7, skip 7,
  skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, branch [skip 383, skip 383, skip 1567, color
  0x62e2bb3152180, color 0x2a2e33153a00, skip 483, skip 486, skip 406, skip 499, skip 502, color 0x3ae1bb3152280,
  skip 411, skip 507, skip 510, color 0xab63a1009d01], branch [skip 383, skip 383, skip 1567, color
  0x62a2bb3154180, color 0x2a2bb3154200, skip 390, skip 486, skip 406, skip 499, skip 502, color 0x3aa1bb3154280,
  skip 411, skip 414, skip 510, color 0xc363a100cd01], branch [skip 383, skip 383, skip 1567, color
  0x61a2bb28d4180, color 0x1a2bb28d4200, skip 390, skip 483, skip 406, skip 499, skip 502, color 0x39a9bb30d2280,
  skip 411, skip 414, skip 507, color 0x5ba3ce4298203], skip 383, skip 383, skip 1567, branch [skip 390, skip
  479, skip 402, skip 479, skip 407, skip 410, skip 487, skip 487], branch [skip 390, skip 482, skip 402, skip
  482, skip 407, skip 410, skip 490, skip 490], skip 390, skip 483, skip 486, skip 406, skip 499, skip 502,
  branch [skip 407, skip 410, skip 503, skip 506, skip 2175], branch [], branch [], branch [], branch [], branch
  [], branch []], branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7,
  skip 7, branch [skip 383, skip 383, skip 386, skip 487, color 0x282e33153a00, skip 387, skip 486, skip 403,
  skip 499, skip 502, color 0x3a81bb3152280, skip 411, skip 414, skip 510, color 0xd463a0309d01], branch [skip
  383, skip 383, skip 386, color 0x61a2e328d3980, skip 490, skip 387, skip 483, skip 403, skip 499, skip 502,
  color 0x39a9bb30d2280, skip 411, skip 414, skip 507, color 0x9563a0309d01], skip 383, skip 383, skip 386,
  branch [skip 387, skip 479, skip 399, skip 479, skip 407, skip 410, skip 487, skip 487], branch [skip 387, skip
  482, skip 399, skip 482, skip 407, skip 410, skip 490, skip 490], skip 387, skip 483, skip 486, skip 403, skip
  499, skip 502, branch [skip 407, skip 410, skip 503, skip 506, skip 2175], branch [], skip 414, branch [],
  branch [], branch [], branch []], branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip
  7, skip 7, skip 7, skip 7, skip 7, branch [skip 383, skip 383, skip 1567, skip 479, skip 482, skip 387, skip
  390, skip 403, skip 406, skip 502, color 0x39a9bb30d2280, skip 411, skip 414, skip 507, color 0x2b88ace15b802],
  skip 383, skip 383, skip 1567, skip 479, skip 482, skip 387, skip 390, skip 486, skip 403, skip 406, skip 502,
  branch [skip 407, skip 410, skip 503, skip 506, skip 2175], branch [], branch [], skip 507, skip 510, branch
  [], branch []], branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7,
  skip 7, skip 7, skip 7, skip 383, skip 383, skip 386, skip 479, skip 482, skip 387, skip 390, skip 483, skip
  403, skip 406, skip 499, branch [skip 407, skip 410, skip 503, skip 506, skip 2177], branch [], skip 414, skip
  507, skip 510, branch [], branch []], skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7,
  skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 383, skip 383, skip 1567, branch [skip 387, skip 390, skip
  479, skip 399, skip 402, skip 479, skip 479, skip 7, skip 7, skip 7, skip 7], branch [skip 387, skip 390, skip
  482, skip 399, skip 402, skip 482, skip 482, skip 7, skip 7, skip 7, skip 7], skip 1567, branch [skip 390, skip
  390, skip 390, skip 390, skip 7, skip 7, skip 7, skip 7], branch [skip 399, skip 402, skip 483, skip 483, skip
  7, skip 7, skip 7, skip 7], branch [skip 399, skip 402, skip 486, skip 486, skip 7, skip 7, skip 7, skip 7],
  branch [skip 399, skip 399, skip 399, skip 399, skip 399], branch [skip 7, skip 402, skip 402, skip 402, skip
  402], branch [skip 7, skip 7, skip 495, skip 495, skip 495], branch [skip 7, skip 7, skip 7, skip 498, skip
  498], branch [skip 7, skip 7, skip 7, skip 7, branch []], branch [skip 7, skip 7, skip 7, skip 7, skip 7], skip
  7, skip 7, skip 7, skip 7, skip 7, skip 7]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
private def cert82_140 := need_of_pair_third (82,140) tree82_140 (by
  rw [thirdPool_eq]
  decide +kernel)

private def tree82_176 (α : Type) (skip color : Nat → α) (branch : List α → α) : α :=
  branch [skip 2, branch [skip 3, skip 2, skip 3, skip 2, skip 15, skip 2, skip 15, skip 2, branch [skip 255,
  color 0x55c93e130a501, skip 2, skip 95, skip 2, skip 7, skip 2, skip 7, skip 2, skip 255, color 0x5b13e1c8a501,
  color 0x28229cb984582, color 0x5db143bc8a501, skip 2, skip 95, skip 2, skip 383, skip 2, skip 95, skip 2, skip
  383, skip 2, skip 95, skip 2, skip 383, skip 383, skip 2, skip 95, skip 2, skip 383, skip 383], branch [skip
  259, color 0x545a3e130ca01, skip 2, skip 95, skip 2, skip 7, skip 2, skip 7, skip 2, skip 7, color
  0x29cdbb3152480, color 0x283b2cbc84182, color 0x5c3243bc8d201, skip 2, skip 95, skip 2, skip 383, skip 2, skip
  95, skip 2, skip 383, skip 2, skip 95, skip 2, skip 1791, skip 391, skip 2, skip 95, skip 2, skip 1791, color
  0x503b2cbc84182], branch [skip 7, skip 2, skip 7, skip 2, skip 7, skip 7, skip 259, color 0x382b1cd184582, skip
  2, skip 95, skip 2, skip 383, skip 2, skip 95, skip 2, skip 383, skip 2, skip 95, skip 2, skip 383, skip 383,
  skip 2, skip 95, skip 2, skip 383, skip 383], branch [skip 7, skip 2, skip 7, skip 2, skip 7, skip 7, skip 7,
  color 0x281b2c1c83d82, skip 2, skip 95, skip 2, skip 383, skip 2, skip 95, skip 2, skip 383, skip 2, skip 95,
  skip 2, skip 383, skip 391, skip 2, skip 95, skip 2, skip 391, skip 1795], branch [skip 7, skip 7, skip 7, skip
  7, skip 7, skip 7, skip 7, skip 7, color 0x2d34ba118e501, color 0x55d3a130cd01, color 0x5d0cc2133e501, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip
  383, skip 383], skip 2, skip 95, skip 2, skip 7, skip 2, skip 7, skip 2, skip 7, skip 7, skip 7, skip 7, skip
  7, skip 2, skip 7, skip 2, skip 383, skip 2, skip 95, skip 2, skip 383, skip 2, skip 95, skip 2, skip 383, skip
  383, skip 7, skip 2, skip 7, skip 2, skip 7, skip 7], skip 3, skip 3, skip 3, skip 6, branch [skip 15, skip 6,
  skip 15, skip 6, branch [skip 255, color 0x1dcb96010a501, skip 98, skip 7, skip 7, skip 7, skip 7, skip 255,
  color 0x65cc93b90a501, skip 98, color 0x3da16190cd01, color 0x4bdc92590e501, color 0x2bcc92590e501, skip 98,
  skip 383, skip 98, skip 383, skip 98, skip 383, skip 383, skip 98, skip 98, skip 383, skip 383, skip 383, skip
  98, skip 98, skip 383, skip 383], branch [skip 6, color 0x325c820299583, skip 98, skip 7, skip 7, skip 7, skip
  7, skip 7, color 0x5824de1298203, skip 98, skip 14, color 0x29a3183cc5582, color 0x39a3180cc5582, skip 98, skip
  383, skip 98, skip 383, skip 98, skip 383, skip 383, skip 98, skip 98, skip 1791, skip 391, skip 391, skip 98,
  skip 98, skip 1791, color 0x51a31cbcc5002], branch [skip 6, skip 6, color 0x1d4cba0309501, color
  0x45123a930cd01, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, color 0x2513c6148a501, skip 14, skip 14, color
  0x2d13c6148a501, color 0x513c6148a501, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383], skip 98, skip 6, skip 6, skip 6, skip 6, skip 7,
  skip 6, skip 7, skip 6, skip 7, skip 7, skip 7, skip 7, skip 6, skip 6, skip 6, skip 6, skip 383, skip 98, skip
  6, skip 6, skip 383, skip 6, skip 98, skip 6, skip 383, skip 6, skip 7, skip 6, skip 7, skip 6, skip 7, skip
  6], skip 15, skip 15, skip 15, skip 18, branch [branch [skip 255, color 0x195bc20489501, skip 98, skip 7, skip
  7, skip 7, skip 7, skip 18, skip 18, skip 18, color 0x3d94090ba501, color 0x5bd946148a501, color
  0x5dbbc1148a501, skip 18, skip 98, skip 18, skip 383, skip 98, skip 383, skip 383, skip 98, skip 98, skip 18,
  skip 18, skip 383, skip 18, skip 18, skip 18, skip 18, skip 18, skip 383], branch [skip 259, color
  0x1a63c20489501, skip 98, skip 7, skip 7, skip 7, skip 7, skip 18, skip 18, skip 18, color 0x29ccbb3152480,
  color 0x4a63c2158cd01, color 0x5c6243948d201, skip 18, skip 98, skip 18, skip 383, skip 98, skip 383, skip 383,
  skip 98, skip 98, skip 18, skip 18, skip 1791, skip 18, skip 18, skip 18, skip 18, skip 18, color
  0x533d2c83b4182], branch [skip 7, skip 7, skip 7, skip 7, color 0x135a4098b9501, color 0x224cbb3152480, color
  0x635a4090cbd01, skip 98, skip 259, color 0x5b64c090ba501, color 0x43ba92b09b84, skip 98, skip 98, skip 383,
  skip 98, skip 383, skip 383, skip 98, skip 98, skip 383, skip 98, skip 383, skip 383, skip 383, skip 98, skip
  98, skip 383, skip 383], branch [skip 7, skip 7, skip 7, skip 7, skip 18, color 0x2daca2498583, color
  0x653243930ca01, skip 98, skip 267, color 0x5d6243948d201, color 0x403bb12b09b84, skip 98, skip 98, skip 383,
  skip 98, skip 383, skip 383, skip 98, skip 98, skip 383, skip 98, skip 383, skip 391, skip 391, skip 98, skip
  98, color 0x5d84dac299203, skip 1795], branch [skip 7, skip 7, skip 7, skip 7, skip 18, skip 18, color
  0x61b4ba0309501, color 0x2564ba0189501, color 0x1d624080b9501, color 0x49e4ba0589501, color 0x59e2438489501,
  color 0x41e53a0489501, color 0x11e4ba0589501, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383], skip 98, skip 7, skip 7, skip 7, skip 7, skip
  18, skip 18, skip 18, skip 18, branch [skip 383, skip 98, skip 383, skip 383, skip 98, skip 98, skip 18, skip
  18, skip 383, skip 383, skip 18, skip 18, skip 18, skip 18, skip 18], branch [skip 383, skip 98, skip 383, skip
  383, skip 98, skip 98, skip 18, skip 18, skip 383, skip 383, skip 18, skip 18, skip 18, skip 18, skip 18],
  branch [skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383], skip 18, skip 98, skip 18, skip 383, skip 98, skip 383, skip 383, skip 98, skip
  98, skip 18, skip 18, skip 383, skip 383, skip 18, skip 18, skip 18, skip 18, skip 18, skip 383], branch [skip
  255, branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 255, color 0x3d5cb9130a501, color 0x255e39148a501,
  color 0x5593e148a501, color 0x4d5cb9138a501, color 0x2d5bc1148a501, color 0x55d39148a501, color
  0x1513c25c89501, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383], branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip
  255, color 0x39d93a030cd01, color 0x25593a018cd01, color 0x1d593e048a501, color 0x49d93a038cd01, color
  0xb22cb9498583, color 0x41d93e048a501, color 0x11d93e048a501, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383], skip 98,
  skip 98, skip 7, skip 7, skip 7, skip 7, skip 7, skip 255, branch [skip 267, color 0x5e5943bc8a501, color
  0xe24e39298583, color 0x55943bc8a501, color 0x165943bc8a501, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383], skip 98,
  branch [skip 383, skip 383, skip 98, skip 383, skip 383, skip 98, skip 98, skip 383, skip 383, skip 98, skip
  98, skip 383, skip 383, skip 383, skip 98, skip 98, skip 383], branch [skip 383, skip 383, skip 98, skip 383,
  skip 383, skip 98, skip 98, skip 383, skip 383, skip 98, skip 98, skip 383, skip 383, skip 383, skip 98, skip
  98, skip 383], branch [skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip
  383], skip 98, skip 98, skip 383, skip 383, skip 98, skip 383, skip 383, skip 98, skip 98, skip 383, skip 383,
  skip 98, skip 98, skip 383, skip 383, skip 383, skip 98, skip 98, skip 383, skip 383], branch [skip 259, branch
  [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, color 0x654243930ca01, color 0x2543c6148a501, color
  0x2a1cbb3154480, color 0x4d423e138ca01, color 0x2d423e158ca01, color 0x5423e158ca01, color 0x1543c22489501,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 391, skip 391,
  skip 391, skip 391, skip 1791, color 0x1424820299583], branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7,
  color 0x61c243830ca01, color 0x2543c6018ca01, color 0x2a1cdb3153c80, color 0x49c23e038ca01, color
  0x3b04821298d83, color 0x41c23d050ca01, color 0x11c23e050ca01, skip 383, skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 391, skip 391, skip 391, skip 391, skip 1791, color
  0x1304822299583], skip 98, skip 98, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, branch [color
  0x2b9cbb3152480, skip 1035, color 0xa02ce1498203, color 0x6423d3d0ca01, color 0x1244c3bd8d201, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 1791, skip 391, skip
  391, skip 391, color 0x60c243bd0ca01], skip 98, branch [skip 383, skip 383, skip 98, skip 383, skip 383, skip
  98, skip 98, skip 383, skip 383, skip 98, skip 98, skip 651, skip 391, skip 391, skip 98, skip 98, skip 391],
  branch [skip 383, skip 383, skip 98, skip 383, skip 383, skip 98, skip 98, skip 383, skip 383, skip 98, skip
  98, skip 1791, skip 391, skip 391, skip 98, skip 98, skip 1791], branch [skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 1791, skip 391, skip 391, skip 391, skip
  391], branch [skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip
  383, skip 1791, skip 391, skip 391, skip 391, skip 391], skip 98, skip 98, skip 383, skip 383, skip 98, skip
  383, skip 383, skip 98, skip 98, skip 383, skip 383, skip 98, skip 98, skip 1791, skip 391, skip 391, skip 98,
  skip 98, skip 1791, branch []], branch [branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, color
  0x2354c090ba501, skip 259, color 0x3da4829298a03, color 0x34b292c09b84, color 0x4353a158cd01, color
  0x1354b8d8a1501, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383], branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7,
  skip 7, color 0x23d3c6130ca01, skip 267, color 0x3d23c6130ca01, color 0x5bd0c589c8508, color 0x3b23d150ca01,
  color 0x13d4ba2309501, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip
  383, skip 391, skip 391, skip 391, skip 391, skip 391, skip 1795], branch [skip 7, skip 7, skip 7, skip 7, skip
  7, skip 7, skip 7, color 0x2534ba0189501, color 0x1d34ba0589501, color 0x49b4ba0389501, color 0x3b24829298a03,
  color 0x41d4ba0309501, color 0x11d4ba0309501, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383], branch [skip 7, skip 7, skip 7, skip 7, skip
  7, skip 7, skip 7, color 0x24563a130cd01, color 0x454ba130e501, color 0x4c53c2130cd01, color 0x182b1cb8e4582,
  color 0x3db89a89e4582, color 0x2a54e1498203, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383], branch [skip 7, skip 7, skip 7, skip 7, skip
  7, skip 7, skip 7, color 0x2154ba6309501, color 0x353c090ca501, color 0x4bd3c2130cd01, color 0x1353c63c8a501,
  color 0x393a9c89b4582, color 0x453e2130cd01, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383], skip 7, skip 7, skip 7, skip 7, skip 7, skip
  7, skip 7, branch [skip 106, skip 106, skip 106, skip 106, skip 106, skip 383, skip 383, skip 383, skip 106,
  skip 106, skip 383, skip 383, skip 383, skip 383, skip 106, skip 106, skip 106, skip 106], branch [skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383], branch [skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383],
  branch [skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383], skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383], skip 98, branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7,
  skip 7, skip 259, branch [skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip
  383], skip 98, skip 98, skip 383, skip 383, skip 98, skip 383, skip 383, skip 98, skip 98, skip 383, skip 383,
  skip 98, skip 98, skip 383, skip 383, skip 383, skip 98, skip 98, skip 383, skip 383], branch [skip 7, skip 7,
  skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, branch [skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 391, skip 391, skip 391, skip 391],
  branch [skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 391, skip 391, skip 391, skip 391], skip 98, skip 98, skip 383, skip 383, skip 98, skip 383,
  skip 383, skip 98, skip 98, skip 383, skip 383, skip 98, skip 98, skip 383, skip 391, skip 391, skip 98, skip
  98, skip 391, skip 1795], branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip
  7, skip 7, branch [skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 106,
  skip 383, skip 106, skip 383, skip 383, skip 383, skip 383, skip 106, skip 106, skip 106, skip 106], skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383], branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip
  7, skip 7, skip 7, skip 7, skip 7, branch [skip 383, skip 383, skip 106, skip 383, skip 106, skip 383, skip
  383, skip 383, skip 383, skip 106, skip 106, skip 106, skip 106], skip 106, skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip
  383, skip 383], skip 98, skip 98, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip
  7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 383, skip 383, skip 98, skip 383, skip 383, skip 98, skip 98,
  skip 383, skip 383, skip 98, skip 98, skip 383, skip 383, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
private def cert82_176 := need_of_pair_third (82,176) tree82_176 (by
  rw [thirdPool_eq]
  decide +kernel)

private def tree82_648 (α : Type) (skip color : Nat → α) (branch : List α → α) : α :=
  branch [skip 3, skip 3, branch [skip 7, skip 6, skip 7, skip 7, skip 6, skip 6, skip 7, skip 7, branch [skip 6,
  skip 6, color 0x2e1bbe030a501, color 0x461d3e030a501, color 0x121d3a030cd01, skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 15, skip 15, skip 15, skip 15, skip 15, skip 383], branch [skip 6, skip
  6, skip 6, color 0x161d3a030cd01, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383], branch [skip 6, skip 6, skip 6, color 0x2294bab885582,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383], skip 6, skip 6, skip 6, skip 6, skip 6, skip 383, skip 6, skip 383, skip 383, skip 383,
  skip 6, skip 6, skip 6, skip 383, skip 6, skip 383, skip 6, skip 383, skip 6, skip 383, skip 6], branch [skip
  7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 15, branch [skip 11, skip 11, color
  0x562bba130cd01, color 0x56453a130cd01, skip 99, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 15, skip 15, skip 15, skip 15, skip 15, skip 383], branch [skip 11, skip 11, skip 99, color
  0x5b8aace483d82, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383], skip 11, skip 11, skip 99, skip 99, skip 99, skip 383, skip 99, skip 383,
  skip 383, skip 383, skip 99, skip 99, skip 99, skip 383, skip 99, skip 383, skip 383, skip 99, skip 99, skip
  383, skip 99], branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 15, skip 15, branch
  [skip 11, skip 11, color 0x16353a3d8cd01, skip 14, skip 102, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 15, skip 15, skip 15, skip 15, skip 15, skip 383], skip 11, skip 11, skip 102, skip
  30, skip 102, skip 383, skip 383, skip 383, skip 383, skip 383, skip 102, skip 102, skip 102, skip 383, skip
  102, skip 383, skip 383, skip 102, skip 102, skip 383, skip 102], skip 7, skip 7, skip 7, skip 7, skip 7, skip
  7, skip 7, skip 7, skip 15, skip 15, skip 15, skip 11, skip 11, branch [skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 11, skip 11, skip 11, skip 15, skip 15, skip 15, skip 383, skip 11, skip 11, skip 11, skip 11],
  branch [skip 383, skip 14, skip 383, skip 383, skip 383, skip 14, skip 14, skip 14, skip 15, skip 15, skip 15,
  skip 383, skip 14, skip 14, skip 14, skip 14], branch [skip 383, skip 107, skip 383, skip 383, skip 383, skip
  107, skip 107, skip 107, skip 15, skip 15, skip 15, skip 383, skip 15, skip 15, skip 15, skip 15], branch [skip
  383, skip 383, skip 383, skip 383, skip 383, skip 110, skip 110, skip 110, skip 15, skip 15, skip 15, skip 383,
  skip 15, skip 15, skip 15, skip 15], skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip
  383, skip 383, skip 15, skip 15, skip 15, skip 383, skip 15, skip 15, skip 15, skip 15, skip 15, skip 383]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
private def cert82_648 := need_of_pair_third (82,648) tree82_648 (by
  rw [thirdPool_eq]
  decide +kernel)

private def part84_176_0 (α : Type) (skip color : Nat → α) (branch : List α → α) : α :=
  branch [skip 255, branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 255, color 0x3d5c891302501, color
  0x255b891482501, skip 255, color 0x55c891382501, color 0x2d5b891482501, color 0x455b891482501, color
  0x55b8914a6501, skip 383, color 0x155b8e134a001, color 0x21c333153a00, color 0x621db33453900, color
  0x1e4333152180, color 0x5a1db330c3a00, color 0x2643331d3900, color 0x498c333152180, color 0x62143331d3a00,
  color 0x21c333153c00, color 0x41e5b33452100, color 0x41e5b33152180, color 0x4264331953a00, skip 639, color
  0x431dc42952300], branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 255, color 0x39d902030cd01, color
  0x255902018cd01, skip 255, color 0x49d902038cd01, color 0x194c603a4d582, color 0x41d906048a501, color
  0x11d906048a501, skip 383, color 0x21d9060348d01, color 0x621d833143a00, color 0x5b1e44515a300, color
  0x181e44515a300, color 0x621db330c3a00, color 0x405b891482501, color 0x4a0db33143980, color 0x49d102048d281,
  color 0x21c333153c00, color 0x421db33453900, color 0x11db86048a501, color 0x421c333153a00, skip 639, color
  0x431dc42952300], branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 255, color 0x64590a3b04d01, color
  0x14a0aa9ab0085, skip 255, color 0x28bc6551cbd82, color 0x383c6550c9d82, color 0x4130b19829404, color
  0x38bc6551dbc82, skip 383, color 0x30bae4514bd82, color 0x884655103c82, color 0x48bc6051cbd82, color
  0x130e4451da300, color 0x309dc33153a00, color 0x4c5b891482501, color 0x380c3331d2100, color 0x28bc6551b3c82,
  color 0xc590e3c82501, color 0x145b8e2c82501, color 0x418db33152180, color 0x28bc6551cb802, skip 639, color
  0x430dc42952300], branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 255, color 0x635be23900d01, color
  0x235be26100d01, skip 255, color 0x413c2d51b3c82, color 0x393c605231c82, color 0x393c6489b5582, color
  0x213c6550b3c82, skip 383, color 0x313ae451b3c82, color 0x2143330d3a00, color 0x513c6051b3c82, color
  0x611c3330d2100, color 0x513c64d0b3d82, color 0x435b891482501, color 0x11c3330d2100, color 0x490db3340a180,
  color 0x11c3330d2400, color 0x411db330c2100, color 0x293c6501b3c82, color 0x42143318d3a00, skip 639, color
  0x4315c428d2300], skip 7, skip 7, skip 7, skip 7, skip 7, skip 255, branch [skip 255, skip 271, color
  0x3e3ae509cc582, color 0x45590e3c82501, color 0x25b8e3924d01, skip 383, color 0x581d333143a00, color
  0x5b9d44515a300, color 0x63d43331d2100, color 0x3d4333152180, color 0x321dc330d3a00, color 0x43de091482501,
  color 0x3a543331d0100, color 0x4b8d333142180, color 0x4e51623c80a81, skip 639, color 0x4255b331c3900, color
  0x4255b33153980, color 0x4254331953a00, skip 655], branch [skip 255, skip 1134, color 0x1b84655203c82, color
  0x5b84650983c82, color 0x2384655083c82, skip 383, color 0x328462d183c82, color 0x1522c39098583, color
  0x56045cd183a02, color 0xd24c39298583, color 0x321dc330d3a00, color 0x425b891482501, color 0x4a5906048a501,
  color 0x498c333152180, color 0x1a51626480a81, skip 639, color 0x41db33152400, color 0x283c6509cb802, color
  0x1c1db33152400, color 0x341db32952400], skip 255, branch [skip 383, color 0x24d10e5bcd001, color
  0x51c332953a00, color 0x5d1dc42952300, color 0x351dc32c52100, color 0x51dc42952300, color 0x351dc428d3200,
  color 0x40148a4b81501, color 0x51dc42c32100, color 0x4d0c332952180, color 0x48510a5b84a81, skip 639, color
  0x51c332952400, color 0x451db32c52100, color 0x651c332952400, color 0x419c332953a00, skip 639], branch [skip
  383, color 0x31ac603a4d582, color 0xb84655201c82, color 0x631db42c52100, color 0x181dc42952300, color
  0x5b1dc428b3a00, color 0x43bc605249d82, color 0x29cc603a4d582, color 0x2bbc605239c82, color 0xbbc605231c82,
  skip 639, color 0x12db8e3c82501, color 0xd590e3c82501, color 0x419c332953a00, skip 639], branch [skip 383,
  color 0x33bae509cc582, color 0xb84648985582, color 0x5b1dc42950b00, color 0x31dc42952300, color
  0x609db32943a00, color 0x4ba8850d4a388, color 0x1ba2b39098583, color 0x2bbc6489bd582, color 0x2bbc6489b5582,
  skip 639, color 0x41db32950c00, color 0x2bbc6489bd002, color 0x2dbc6509cb802, skip 639], branch [skip 383,
  color 0x323ae450cbd82, color 0x591c332853a00, color 0x5b1dc42952300, color 0x611db32c52100, color
  0x311dc428d3200, color 0x445b891482501, color 0x299333452100, color 0x4a8c333152180, color 0x4c590d5482281,
  skip 639, color 0x41db32952400, color 0x411db32c52100, color 0x429c333153a00, skip 639], branch [skip 383,
  color 0x20538e5924801, color 0x19c3328d3a00, color 0x99dc42952300, color 0x619c3328d2100, color 0x31dc4289a300,
  color 0x405b8914a6501, color 0x19c3328d2100, color 0x498c33290a180, color 0x4853e2590ca81, skip 639, color
  0x19c3328d2400, color 0x419db328c2100, color 0x1c1c3328d2400, skip 639], skip 383, branch [skip 1183, color
  0xd4333152180, color 0x309dc33153a00, color 0xd43331d2100, color 0x2b8d333142180, color 0xb3ae451b3c82, skip
  639, color 0x40d5b331c2100, color 0x40d5b33152180, color 0x40d4331953a00, skip 639], branch [color
  0x581c333153a00, color 0x601c333153a00, skip 1345, color 0x601c333153a00, color 0x4e1d843c32100, color
  0x280c333152180, skip 639, color 0x59c333153a00, color 0x401da45433900, color 0x401db33153a00, skip 737],
  branch [color 0x31dc43c32100, color 0x4d8c333152180, color 0x3595c439d3200, color 0xd9db33452100, color
  0x2cbc6551cb802, color 0x459c333153a00, skip 639], branch [color 0x3e643331d2100, color 0x4e0c31b1d2100, color
  0x361dc33c52100, color 0x61c333152400, color 0x161c333152400, color 0x461c333153a00, skip 639], branch [color
  0x3864333152180, color 0x301dc43c32100, color 0x3015c33c52180, color 0x19c333152400, color 0x301dc45432100,
  color 0x181c333153a00, skip 639], branch [color 0x609c333153a00, color 0x31c2330d3900, color 0x4b0c23310b980,
  color 0x41c3330d3a00, color 0x431da330c3900, color 0x431dc330d3a00, skip 639], branch [skip 1199, color
  0x43e5b33152180, color 0x461c333153a00, skip 639, skip 639], branch [skip 1200, color 0x4019333452100, color
  0x401da45433900, skip 639, skip 640], branch [color 0x48c333152180, color 0x3c8c333152180, skip 1359, skip 639,
  skip 735], branch [color 0xc510a3c85281, color 0x411db33143a00, skip 1361, skip 639, skip 737], skip 639,
  branch [], branch [], branch [], branch [], skip 639, branch []]

private def part84_176_1 (α : Type) (skip color : Nat → α) (branch : List α → α) : α :=
  branch [branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, color 0x2353889082501, skip 259, color
  0x42cb1130a9c04, color 0x34b11298dc04, color 0x45b3889082501, color 0x5b38890a4d01, skip 383, color
  0x49d333143a00, color 0x5a1d46515a300, color 0x4a55b331c2100, color 0x21d333142180, color 0x31d5c330d3a00,
  color 0x23d3331c2100, color 0x4a1d333142180, color 0x649d333143a00, color 0x433a089084d01, color
  0x42653331c2100, color 0x421db33152180, color 0x44d5b31953a00, skip 643, skip 643], branch [skip 7, skip 7,
  skip 7, skip 7, skip 7, skip 7, skip 7, color 0x23d38e1304a01, skip 267, color 0x3d238e1304a01, color
  0x3abc6289cd582, color 0x43b20d1504a01, color 0x5320e13cd201, skip 383, color 0x1e5333143a00, color
  0x63d38a1304d01, color 0x62653331c2100, color 0x21d333142180, color 0x31e55b30c3a00, color 0x23d3331c2100,
  color 0x4a1d333142180, color 0x59e5333143a00, color 0xbb20e1483a01, color 0x42653331c2100, color
  0x421db33152180, color 0x41e5b33153a00, color 0x5320e1384a01, skip 1795], branch [skip 7, skip 7, skip 7, skip
  7, skip 7, skip 7, skip 7, color 0x2533820189501, color 0x1d33820489501, color 0x59b3820489501, color
  0xc24b29298203, color 0x41b3820489501, color 0x11b3820489501, skip 383, color 0x5a1d033143a00, color
  0x61d3820309501, color 0x21d333143980, color 0x621d3330c3a00, color 0x4a1d333143980, color 0x621d333143a00,
  color 0x9d3820309501, color 0x42653331c3900, color 0x421db33153980, color 0x4265b31953a00, color
  0x9d00e134a001, color 0x431dc62952300], branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, color
  0x24538a1304d01, color 0x433889082501, color 0x4538a1304d01, color 0x461b1130adc04, color 0x3db8e289cc582,
  color 0x4538e1324d01, skip 383, color 0x4338a154e281, color 0x42d38a1304d01, color 0x1c538a1304d01, color
  0x309dc33153a00, color 0x483d3331c2100, color 0x4c338a1485281, color 0xc538a1304d01, color 0x14538a2b04d01,
  color 0x41e5b33152180, color 0x24338a1485281, color 0xc538e134a001, color 0x431dc62952300], branch [skip 7,
  skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, color 0x21538a6301501, color 0x353889082501, color
  0x353ca1480d01, color 0x1353e23c80d01, color 0x393ae409b5482, color 0x54538a1304d01, skip 383, color
  0x11d3330c3a00, color 0x16538a1304d01, color 0x611d3330c2100, color 0x11d3330c2180, color 0x11d3330c2100, color
  0x491d3330c2180, color 0x9538a3b01501, color 0x411d3330c2100, color 0x411db330d2180, color 0x4165b318d3a00,
  color 0xb53e6148a001, color 0x411dc628d2300], skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, branch
  [skip 874, skip 874, skip 874, skip 874, skip 874, skip 383, color 0x528462d983c82, color 0x6565b331c2100, skip
  874, skip 874, color 0x4d3d8331c2100, color 0x49bd333142180, color 0x621d333143a00, color 0x4a538a1304d01, skip
  874, skip 874, skip 874, skip 874], branch [skip 383, color 0x1853889082281, color 0x6053889082501, color
  0x1852089083501, color 0x31d362942180, color 0x1053889082281, color 0x485382148b501, color 0x4852089084d01,
  color 0x4853889082281, skip 651, color 0x403a089084d01, color 0x1052089883501, color 0x8538a1084d01, color
  0x599d332943a00, skip 651], branch [skip 383, color 0x51d332943a00, color 0x5d1dc62952300, color
  0x65653329c2100, color 0x51d332942180, color 0x351dc628d3200, color 0x53d3329c2100, color 0x4d1d332942180,
  color 0x651d332943a00, skip 1803, color 0x8538a1584d01, color 0x45653329c2100, color 0x641d332942180, color
  0x619d332943a00, skip 1803], branch [skip 383, color 0x982e4bc84582, color 0x631d462db2100, color
  0x581d332942180, color 0x5b1d3628c3a00, color 0x240b11318dc04, color 0xc319118adc04, color 0x9c2e03cb5582,
  color 0x540b11318dc04, color 0x12d38a3c83501, color 0xd3d0e1482501, color 0x41e5b32953a00, color
  0x3da8b33429904], branch [skip 383, color 0xbbae40985482, color 0x5b1dc62950b00, color 0x31dc32952180, color
  0x609d332943a00, color 0x18538a1483501, color 0x5bbae409bd482, color 0x2bbae409b5482, color 0x631dc62952300,
  color 0x1bbae409cd002, color 0xd538e1482501, color 0x2bbadc09cd002, color 0x2bbc6289cd002], branch [skip 383,
  color 0x591d332843a00, color 0x5b1dc62952300, color 0x61653329c2100, color 0x311dc628d3200, color
  0x13d3329c2100, color 0x4a9d333142180, color 0x629d333143a00, color 0x4c538a1304d01, color 0xc538a1486501,
  color 0x41653329c2100, color 0x42e5b31953a00, color 0x8538e15ca001], branch [skip 383, color 0x19d3328c3a00,
  color 0x599dc628d2300, color 0x619d3328c2100, color 0x19d3328c2180, color 0x19d3328c2100, color
  0x499d3328c2180, color 0x619d3328c3a00, color 0x48538e1324d01, color 0x9538a3c81501, color 0x419d3328c2100,
  color 0x419db328d2180, color 0x8538e15a4801], skip 383, branch [color 0x581d333143a00, color 0x60653331c2100,
  skip 1345, color 0x4dbd0331c2100, color 0x281d333142180, color 0x301db33954200, color 0x59d333143a00, color
  0x40652331c3900, color 0x401db33152180, color 0x301d332943a00], branch [color 0x5bd3331c2100, color
  0x4b1d30b142180, color 0x659d333143a00, color 0xc653331c2100, color 0x459db33152180, color 0x45e5b31953a00,
  color 0x34bae001cc582], branch [color 0x4e1d333142180, color 0x631d133143a00, color 0x4653331c2100, color
  0x466131b1d2100, color 0x4665b31953a00, color 0x1d38a1483501], branch [color 0x381d333142180, color
  0x601d333142180, color 0x401d333142180, color 0x406531b1c2100, color 0x4065b19953a00, color 0x6538a1486501],
  branch [color 0x31d2330c3900, color 0x4b1d2330c3980, color 0x9d333143a00, color 0x431d2330c3900, color
  0x431da330d3980, color 0x1538e1482281], branch [skip 1200, color 0x403931b1d2100, color 0x4065a331d3900, color
  0x38653331c2100, color 0x303d3329c2100], branch [color 0x49d30b142180, color 0x3cb8b189c2100, skip 1359, color
  0x3a9d333142180, color 0x349d332942180], branch [color 0x61d333143a00, color 0x3e3d3331c2100, skip 1361, color
  0x3e1d333143a00, color 0x361d332943a00], branch [color 0xcd38a1304d01, color 0x43653339c2100, color
  0x431db33952180, color 0x4365b31953a00, skip 1411], branch [], branch [], branch [], branch [], branch [],
  branch []]

private def tree84_176 (α : Type) (skip color : Nat → α) (branch : List α → α) : α :=
  branch [skip 95, branch [skip 3, skip 3, skip 3, skip 95, skip 15, skip 15, skip 15, skip 95, branch [skip 255,
  color 0x55cb891302501, color 0x55b102018cd01, skip 95, skip 95, skip 7, skip 7, skip 7, skip 7, skip 255, skip
  255, color 0x2822e53984482, color 0x5db10e3c82501, color 0x3822e50984482, skip 95, skip 95, color
  0x59d5c4514a300, color 0x6545b331ca100, skip 95, skip 95, color 0x45b3891482501, color 0x3d458331ca100, skip
  95, skip 95, skip 639, color 0x1c533314a400, color 0x4545b331ca100, skip 95, skip 95, skip 639, color
  0x41d5c4294a300], skip 770, branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 259, color
  0x384ae55184482, color 0x138b4b9a9404, skip 95, skip 95, color 0x504c62d183c82, color 0x4a5644d15a300, skip 95,
  skip 95, color 0x4332089084d01, color 0x4b5a06048b501, skip 95, skip 95, skip 643, color 0x338b4bc29904, color
  0x4338b4bc29904, skip 95, skip 95, color 0x5de2c3c498203, skip 643], skip 770, branch [skip 7, skip 7, skip 7,
  skip 7, skip 7, skip 7, skip 7, skip 7, color 0x2d348a1186501, color 0x455d0a1304d01, color 0x384ae45983c82,
  color 0x62653335c3900, color 0x5a5d333043980, color 0x5a653330c3a00, color 0x4a650335c3900, color
  0x4a5d333143980, color 0x4a5d333143a00, color 0x1cdb8a134d001, color 0xd5c8a1303d01, color 0x42653335c3900,
  color 0x425d33314b980, color 0x425d33314ba00, color 0x55e0a1304d01, color 0x435d46294a300], skip 770, skip 95,
  skip 95, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, branch
  [color 0x54dc82050b601, color 0x4b5d30b142180, color 0x4dd5b33143a00, color 0x214ac21418303, skip 7, skip 7,
  skip 7, skip 7], skip 770, skip 95, skip 95, branch [skip 1199, color 0x43e533314a180, color 0x44e533314ba00,
  color 0x465cc22298303, color 0x43d5c6294a300], skip 770, skip 95, skip 95, branch [skip 7, skip 7, skip 7, skip
  7, skip 1407], branch [skip 7, skip 7, skip 7, skip 7, skip 7], skip 7, skip 7, skip 7, skip 7, skip 7, skip
  7], skip 3, skip 3, skip 3, skip 99, branch [skip 15, skip 15, skip 15, skip 99, branch [skip 255, color
  0x1dcb86010a501, color 0xba46051cbd82, skip 7, skip 7, skip 7, skip 7, skip 255, color 0x63cae05241c82, color
  0x5222c39098583, skip 255, color 0x43a42851cbd82, color 0x3ba46009cd582, color 0x23c46050cbd82, color
  0x33a2e051c3c82, color 0x1c43330cba00, color 0x59c43330ca100, color 0x1b5c450ca300, color 0x45910e1482501,
  color 0x1c43330ca100, color 0x48c433310a180, color 0x49443330d3a00, skip 639, color 0x1c43330ca400, color
  0x41c5b330ca100, color 0x2bc46001a3c82, color 0x419c3330cba00, skip 639, color 0x41b5c428ca300], skip 866,
  branch [skip 99, skip 99, color 0x1d1382030cd01, color 0x2d138a1304d01, skip 7, skip 7, skip 7, skip 7, skip 7,
  skip 7, color 0x25138e1482501, skip 107, skip 107, color 0x2d138e1482501, color 0x45138e1482501, color
  0x1c53330cba00, color 0x59c53330ca100, color 0x1c53330ca180, color 0x1c53330ca100, color 0x49c533310a180, color
  0x61c53330cba00, color 0x4d138a1304d01, color 0xd138a1486501, color 0x41c53330ca100, color 0x41c53330ca180,
  color 0x461d3318cba00, color 0x5138e1482501, color 0x41b54628ca300], skip 866, skip 99, skip 99, skip 99, skip
  99, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, branch
  [skip 1183, color 0xc533314a180, color 0x3c53330ca100, color 0x2bc530b0ca180, color 0x4b8d333144a00, color
  0x5e4cda2298303, skip 7, skip 7, skip 7, skip 7], skip 866, skip 99, skip 99, branch [skip 1199, color
  0x43c5b330ca180, color 0x449db330cba00, color 0x34246001cbd82, color 0x43b5c628ca300], skip 774, skip 99, skip
  99, branch [skip 7, skip 7, skip 7, skip 7, skip 1407], skip 99, skip 7, skip 7, skip 7, skip 7, skip 7, skip
  7], skip 15, skip 15, skip 15, skip 111, branch [branch [skip 255, color 0x195b820489501, color
  0x45e3891482501, skip 7, skip 7, skip 7, skip 7, skip 111, skip 111, skip 111, skip 255, color 0x5e4891382501,
  color 0x5de3891482501, color 0x4338912831c04, skip 111, skip 111, color 0x55c3e1148a001, color 0x1cc333153a00,
  color 0x59b5c4514a300, color 0x664c3331d2100, color 0x64c333152180, color 0x3165c450cb200, skip 111, skip 111,
  skip 639, skip 111, skip 111, skip 111, skip 111, skip 111, color 0x41b5c4294a300], skip 786, branch [skip 7,
  skip 7, skip 7, skip 7, skip 259, color 0x224cb33142480, color 0x635a089083d01, color 0x235c889082501, skip
  259, color 0x5b62089083d01, color 0x140b2a9b9404, color 0x435c889082501, color 0x5b62089084d01, color
  0x53420890ce001, color 0x4a5b33143a00, color 0x4a35c6514a300, color 0x4a3594d142300, color 0x24db33142180,
  color 0x4925b330c3a00, color 0x4b5a0080c9501, color 0x624db33142180, skip 643, color 0x4358e21483881, color
  0xb5ce09082501, color 0x4265b3314a180, color 0x44a5b3314ba00, color 0xb5e08954a001, skip 643], skip 866, branch
  [skip 7, skip 7, skip 7, skip 7, skip 111, skip 111, color 0x61b0820349501, color 0x2564820189501, color
  0x1e4889082501, color 0x49e4820589501, color 0x3c5cb28a98203, color 0x41e5020489501, color 0x11e4820589501,
  color 0x51b00a1364801, color 0x624d833143a00, color 0x61c08204e1501, color 0x604db33142180, color
  0x624db330c3a00, color 0x624db33143980, color 0x51c866148a001, color 0x9c2060489501, color 0x294ca401b3c82,
  color 0x4265b3314b980, color 0x4625b3314ba00, color 0x9e6021048d01, color 0x4635c6294a300], skip 866, skip 7,
  skip 7, skip 7, skip 7, skip 111, skip 111, skip 111, skip 111, branch [color 0x2044889086501, color
  0x1862089084a81, color 0x4db5c6294a300, color 0x1864889082501, color 0x365b4a942180, color 0x4b65b4a8c3a00,
  skip 111, skip 111, color 0x4863889082501, skip 651, skip 111, skip 111, skip 111, skip 111, skip 111], skip
  786, branch [color 0x55c266148b801, color 0x1de48a1503a81, color 0x634d962942300, color 0x304db62942180, color
  0x5b4db628c3a00, color 0x15ca06048bd01, color 0x4de20a9483d01, color 0x55cbe2148d001, color 0x65c8e21483d01,
  color 0x438ce22298583, color 0xd650a1483d01, color 0x41e5b3294ba00, color 0xde60a154b801], skip 786, skip 111,
  skip 111, branch [skip 1183, color 0xcd333142180, color 0x364dc330d3a00, color 0x4d4062148b001, color
  0x2bcd30b142180, color 0x54b0e2134d001, color 0xd4266148b001, color 0x40e533314a180, color 0x40e533314ba00,
  color 0x40b546294a300], skip 866, branch [skip 111, skip 111, color 0x2db5c6394a300, color 0x2a342589cb802,
  color 0x45e5b3314a180, color 0x45e5b3314ba00, color 0xd44e6160a001], branch [skip 111, color 0x2e4db331c2100,
  color 0x9c0e21483d01, skip 111, color 0x436593314ba00, color 0x1e60a1504e01], skip 866, skip 866, skip 111,
  skip 111, branch [skip 111, skip 111, skip 111, skip 111, skip 1407], branch [skip 111, skip 111, skip 111,
  skip 111, skip 1411], skip 111, skip 111, skip 111, skip 111, skip 111, branch []], (part84_176_0 α skip color
  branch), skip 866, (part84_176_1 α skip color branch), skip 866, branch [skip 7, skip 7, skip 7, skip 7, skip
  7, skip 7, skip 7, skip 7, skip 7, skip 259, branch [skip 383, color 0x3382e45149d82, color 0xb84655101c82,
  color 0x38b2b22498583, color 0x4825b32942180, color 0x20bcaa2298583, color 0xc2b1130a9c04, color
  0x2410b331a9404, color 0x2b8464d4b9d82, color 0xb8464d4b1d82, skip 643, color 0x12b208d883d01, color
  0xd348a5883d01, color 0x41cdb32953a00, skip 659], branch [skip 383, color 0x4ab09139a8404, color
  0x2833113c0d984, color 0x62b488d882501, color 0x325c32952180, color 0x634dc328d3a00, color 0x384ce1d25a806,
  color 0x183208d884d01, color 0x2be46489bd582, color 0x840913b2c184, skip 643, color 0x20b2b3c498583, color
  0x153208d884d01, color 0x20b22e5c85081, skip 660], branch [skip 383, color 0x503208d0ce001, color
  0x614db32843a00, color 0x643488d882501, color 0x1c3488d882501, color 0x314dc328d3a00, color 0x4434889082501,
  color 0x4c3506048a501, color 0x4aa5b33142180, color 0x4c3488d082281, skip 643, color 0xc348a5883d01, color
  0x143488d882501, color 0x42cdb33153a00, skip 755], branch [skip 383, color 0x503208d894801, color
  0x1cdb328c3a00, color 0x613488d882501, color 0x49a5b328c2100, color 0x1a5b328c2180, color 0x40348890a6501,
  color 0x1a5b328c2100, color 0x49a5b328c2180, color 0x483208d894a81, skip 643, color 0x203208d893d01, color
  0x41a5b328c2100, color 0x41a5b328d2180, color 0x83208dc95001], skip 383, branch [skip 1183, color
  0xa5333142180, color 0x30cdc33153a00, color 0x4b320080ce501, color 0x2ba530b142180, color 0x625caba298303,
  color 0x425ae3a498303, color 0x40a5b33152180, color 0x40cdb33153a00, skip 643], branch [color 0x584db33143a00,
  color 0x604db33143a00, skip 1345, color 0x604db33143a00, color 0x64db33143a00, color 0x2825b33142180, color
  0x404db33143a00, color 0x404db33143a00, color 0x4025b33152180, skip 643], branch [color 0x34d20080cd601, color
  0x4b25b0b142180, color 0xd0464d1b3d82, skip 643, color 0x2cd46001cbd82, color 0x45a5b33152180, color
  0x45cdb33153a00, skip 643], branch [color 0x41b2089084d01, color 0x4e25b33142180, color 0x164db33143a00, skip
  643, color 0x1532b3c498203, color 0x1425b33142180, color 0x464db33153a00, skip 644], branch [color
  0x3825b33142180, color 0x3825b33142180, color 0x304dc1b953200, skip 643, color 0x4025b33142180, color
  0x4025b33142180, color 0x4025a33153980, skip 739], branch [color 0x634dc330d3a00, color 0x24db330c2100, color
  0x4b25a330c3980, skip 643, color 0xcdb33143a00, color 0x424db330c2100, color 0x4325a330d3980, skip 741], branch
  [skip 1199, color 0x43a5c65132180, color 0x464db33153a00, skip 643, skip 643], branch [skip 1200, color
  0x1025b33142180, color 0x404db33153a00, skip 644, skip 643], branch [color 0x4a5b0b142180, color
  0x3ca0b30942180, skip 1359, skip 739, skip 643], branch [color 0x90b33b14184, color 0x414db33143a00, skip 1361,
  skip 741, skip 643], skip 643, branch [], branch [], branch [], branch [], branch [], skip 643], skip 866,
  branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, branch [skip
  383, color 0x33dae0094c582, color 0x1ad48a1586281, color 0x365c32952180, color 0x58a5b32943a00, color
  0x18520e1482d01, color 0x4ad20a9584d01, color 0x4ad2661480a81, color 0x52cb8a15cd001, color 0xad20e1483d01,
  color 0xad50e1482501, color 0x22d48a1586281, color 0x2d60a1584d01], branch [skip 383, color 0x50420e5349001,
  color 0x6125b32843a00, color 0x3166432dd2100, color 0x5925b328c3a00, color 0x2a13335c3900, color
  0x4aa5b33143980, color 0x62a5b33143a00, color 0x504a0e15cd001, color 0xc550a1483d01, color 0x42a13335c3900,
  color 0x42a5b33153a00, color 0x8550e15ca001], branch [skip 383, color 0x20348e15a5001, skip 874, color
  0x61a5b328c3900, skip 874, color 0x1a5b328c3900, color 0x49a5b328c3980, color 0x61a5b328c3a00, color
  0x48538e15a4801, skip 874, skip 874, skip 874, skip 874], skip 383, branch [skip 1183, color 0xa5333143980,
  color 0xda5333143a00, color 0xa53335c3900, color 0x2da530b143980, color 0x60a5333143a00, color 0x46253335c0900,
  color 0x40a5b33153980, color 0x40a5b33153a00, color 0x40b5c62952300], branch [color 0x30262335c3900, skip 1345,
  color 0x4e25833143a00, color 0x2825a33143980, color 0x4025b33143a00, color 0x4025b33143a00, color
  0x4025a33153980, color 0x3025b32943a00], branch [color 0x4e25b33143980, color 0x6325933143a00, color
  0x2e25b331c3900, color 0x4663335c2100, color 0x462131b5d3900, color 0x43262335d3900, color 0x1d48e1602501],
  branch [color 0x4825b33143980, color 0x6025a33143980, color 0x281db33142180, color 0x4025b33143980, color
  0x4025b33143980, color 0x4025a33153980, color 0x234c3d9d28085], branch [color 0x325a330c3900, color
  0x4b25a330c3980, color 0x2d9db330c3a00, color 0x5a5b330c3a00, color 0x4325a330c3900, color 0x4325a330d3980,
  color 0x1548e1602281], branch [skip 1200, color 0x402131b5d3900, color 0x4025b33153a00, color 0xb480e154a001,
  color 0x4035c62952300], branch [color 0x4a5b0b143980, color 0x44a0b18dc3900, skip 1359, color 0x3aa5b33143980,
  color 0x34a5b32943980], branch [color 0x625b33143a00, color 0x4625933143a00, skip 1361, color 0x3e25b33143a00,
  color 0x3625b32943a00], branch [color 0xcd38a104e501, color 0x42a5b331c3900, color 0x429dc63932180, color
  0x42a5b31953a00, skip 1407], branch [], branch [], branch [], branch [], branch [], branch []], branch [skip 7,
  skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, branch [skip 383, color
  0x54180e534a001, skip 874, color 0x641d02058cd01, skip 874, color 0x44050e1482501, color 0x4a85b33142180, color
  0x4c1a06048d281, color 0x4c180d55ca001, skip 874, skip 874, skip 874, skip 874], skip 874, skip 383, branch
  [color 0x6085333142180, color 0x60a5333143a00, color 0x2ba5b0b154180, color 0x44980a034d281, color
  0x109c82030e501, color 0x40a5b33153980, color 0x40a5b33153a00, color 0x534c62814bd82], branch [color
  0x5e25833143a00, skip 1345, color 0x6025b33143a00, color 0x2e25833143980, color 0x4625830143a00, color
  0x4625833143a00, color 0x4025b33153980, color 0x3625832943a00], branch [color 0x4b25b0b143980, color
  0x46188204e5281, color 0x2142b21318583, color 0xc263335c3900, color 0x45a5b33153980, color 0x45a5b33153a00,
  color 0x354c60014bd82], branch [color 0x3e05b33142180, color 0x2605b33142180, color 0x2e05b33142180, color
  0x4035c30152180, color 0x4605b33142180, color 0x4605a33153980, color 0x81c86060a501], branch [color
  0x6325c330d3a00, color 0x4e25b330c3980, color 0x2e25b330c3a00, color 0x4625b300c3a00, color 0x4625b330c3900,
  color 0x4625b330d3980, color 0x91c82060d281], branch [skip 1199, color 0x4625b33153980, color 0x4625b33153a00,
  color 0xc180e154a001, color 0x43b5c62952300], branch [color 0x3ca5b0b140180, color 0x44a0b30943980, skip 1359,
  color 0x3aa5b33143980, color 0x34a5b32943980], branch [color 0xc1a06048ba81, color 0x4125b33143a00, skip 1361,
  color 0xc9e02048d281, color 0x4325c32953a00], branch [color 0xc980e3d4a001, color 0x42a5b331c3900, color
  0x42a5b33153980, color 0x42a5b31953a00, skip 1407], branch [], branch [], branch [], branch [], branch [],
  branch []], skip 866, skip 866, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7,
  skip 7, skip 7, skip 7, skip 7, skip 7, skip 383, branch [skip 1183, branch [color 0x380d333142180, color
  0x300da33954180, skip 7, skip 7], branch [color 0x33da330d4100, color 0x2b3da0b0d4180, skip 7, skip 7], branch
  [color 0x100d333142180, color 0x400db33153a00, color 0x400d3332c2100], branch [skip 7, skip 1359, color
  0x433d30a942180], branch [skip 7, skip 7, color 0x430dc32953a00], branch [skip 7, skip 7, skip 7], skip 7, skip
  7, skip 7, skip 7], skip 866, branch [branch [color 0x1045b33142180, color 0x405db33153a00, color
  0xd4e020548e01], branch [skip 7, skip 1359, color 0x3ab5b0b142180], branch [skip 7, skip 7, color
  0x4660a6504a81], branch [skip 7, skip 7, skip 7], skip 7, skip 7, skip 7, skip 7], branch [branch [color
  0x13c5b33142180, color 0x43e5b33154200, color 0x41c8e1602501], branch [skip 7, skip 1359, color
  0x3ac5b33142180], branch [skip 7, skip 7, color 0x3945b33143a00], branch [skip 7, skip 7, skip 7], skip 7, skip
  7, skip 7, skip 7], skip 866, skip 866, branch [skip 1199, branch [], branch [], branch [], branch []], branch
  [skip 7, branch [], skip 874, branch [], branch []], skip 866, skip 866, branch [skip 7, skip 7, skip 7, skip
  7, skip 1407], branch [skip 7, skip 7, skip 7, skip 7, skip 7], skip 7, skip 7, skip 7, skip 7, skip 7, skip 7]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
private def cert84_176 := need_of_pair_third (84,176) tree84_176 (by
  rw [thirdPool_eq]
  decide +kernel)

private def tree84_2184 (α : Type) (skip color : Nat → α) (branch : List α → α) : α :=
  branch [skip 1183, branch [branch [color 0x4380b33152180], skip 99, skip 7, skip 7], branch [branch [color
  0x4033c1b0d2100], skip 870, skip 7, skip 7], branch [skip 119, skip 786, branch []], branch [skip 7, skip 111,
  branch []], branch [skip 7, skip 7, branch []], branch [skip 7, skip 7, skip 7], skip 7, skip 7, skip 7, skip
  7]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
private def cert84_2184 := need_of_pair_third (84,2184) tree84_2184 (by
  rw [thirdPool_eq]
  decide +kernel)

private def part140_194_0 (α : Type) (skip color : Nat → α) (branch : List α → α) : α :=
  branch [skip 193, skip 225, branch [color 0x2d0453018e201, color 0x1d4acc3083d82, color 0x1c035a0189501, color
  0x43831a048e501, color 0x1d04560309a01, color 0x51041a030e501, color 0x1c031a010e501, skip 48, color
  0x24da8c5203d82, color 0x532e382019583, color 0x24035e018bd01, color 0x5c8a8c0a03d82, color 0x2c898a8a03d82,
  color 0x1403620489d01, color 0x450352058e181, color 0x44031a058e501, color 0x1cda845083d82, color
  0x44031a010e501, skip 383, skip 383, skip 1567, skip 479, skip 387, skip 577, skip 399, color 0x42c80d523c582,
  color 0x1c0352018e281, color 0x4c4a8d5203d82, color 0x1d04520309e01, skip 432, skip 432, color 0x140352018e581,
  color 0x240352018e281, color 0x4da8c5203d82, color 0x132e384019203], branch [color 0x1d035901b8a01, color
  0x3d030e0489a01, color 0x51830e018d201, color 0x318309018d201, color 0x1d010e0309a01, skip 7, color
  0x41830e018d201, color 0x45030e0509a01, color 0x21830b818d201, color 0x642cb800c1a03, color 0x15030e0509a01,
  color 0x15030d0489a01, color 0x1d030e0509a01, color 0x45030e0509a01, color 0xc2e3804c1a03, color
  0x45010e0509a01, skip 383, skip 383, skip 1567, skip 479, skip 387, skip 577, skip 1584, color 0x54083e2298583,
  color 0x1e030a018d281, color 0x1d030e0509a01, color 0x49830e018d201, skip 1584, skip 1584, color
  0x11830e018d201, color 0x21830a018d281, color 0x15030e0509a01, color 0x142e3800c1a03], branch [skip 111, color
  0x1a8356018ca01, color 0x2283b6018d201, color 0x615a8c5203982, color 0x42803e009aa03, color 0x19440ab203982,
  skip 7, skip 7, skip 975, color 0x28da541883d82, color 0x28080a8a13982, color 0x8dad46203982, color
  0x12d3565489a01, color 0x2e39a0c0503, color 0x48283e2098583, color 0x38da849884582, color 0x4291322589d01, skip
  383, skip 383, skip 1567, skip 479, skip 387, skip 577, color 0x50282ca098583, color 0x1a8356018b201, skip
  1743, color 0x3028161098203, color 0x5491929a88305, color 0x28dad41883d82, color 0x28d8528260982, skip 1743,
  skip 1743, color 0xdad46083982, color 0x50d85280e3982], branch [color 0x29cb8ab183c82, skip 289, color
  0x25c9433042480, color 0x1dad43083c82, skip 7, skip 7, skip 7, color 0x2b5a541883c82, color 0x2b080a8a4b982,
  color 0x518a8c0983c82, color 0x11d3565481a01, color 0x39dad43083c82, color 0x29dad43083c82, color
  0x3b5a841885482, color 0x4111a258e501, skip 383, skip 383, skip 1567, skip 479, skip 387, skip 577, color
  0x29dad43083c82, color 0x3843c3305a100, skip 1745, color 0x29dbd2b083c82, color 0x1852cc30cbd82, color
  0x2b5ad41883c82, color 0x298a8c0a03c82, skip 1745, skip 1745, color 0x1dad43083c82, color 0x51dad43083c82],
  branch [color 0x39835a0189501, color 0xe5ad43203d82, color 0x2d8063a09ad03, color 0x41bb59118d201, skip 7, skip
  7, skip 7, skip 7, color 0x5a8a0c0c83d82, color 0x2a898c0a03d82, color 0x11d35a6189501, color 0x3ada543083d82,
  color 0x41bb59118e501, color 0x1ada043083d82, color 0x41915a118e501, skip 383, skip 1567, skip 479, skip 387,
  skip 577, color 0x643cb304a100, skip 495, color 0x42da543083d82, color 0x1e63591509e01, color 0x1ada543083d82,
  color 0x2ada543082582, color 0x9d35911be501, color 0x5ada0c348b802, color 0x2da543083d82, color
  0x52da543083d82], branch [color 0x39831a048e501, color 0x495ad43083d82, color 0x418356018ca01, color
  0x594a843083d82, skip 7, skip 7, skip 7, skip 7, skip 7, color 0x118362018cd01, color 0x118362018cd01, color
  0x19831880bcd01, color 0x41831a058cd01, color 0x39a8e02040d83, color 0x41831a010cd01, skip 383, skip 1567, skip
  479, skip 387, skip 577, color 0x1c83420189501, color 0x42c80ab23c582, color 0x43da8c3204d82, color
  0x498352018ce01, color 0x98342018bd01, color 0x1633213809c04, color 0x2ad85400bcd82, color 0x9835201bca81,
  color 0x98362018cd01, color 0x10a83e4098203], branch [color 0x18439b3102480, color 0x1a03d60309a01, color
  0x510399030a501, color 0x1b831e010a501, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, color 0x1383620489d01,
  color 0x1b831e058a501, color 0x45031e038a501, color 0x1ac982b884582, color 0x43821e010a501, skip 383, skip 383,
  skip 479, skip 387, skip 577, skip 1599, color 0x1d083e12c0203, color 0x4c11b305ba00, color 0x1d039e030a501,
  color 0xb8343818a501, color 0x44839b345a100, color 0x2ad80c01bcd82, color 0x238356018a281, color
  0x432e381041a03, color 0x52cb8ab984582], branch [color 0x18c39b3102480, color 0x2283e1098203, color
  0x42282e1098203, color 0x24283e1098203, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, color
  0x42e3a1098503, color 0x28dbd2ba04582, color 0x18db82ba04582, color 0x5ac38cba05582, skip 383, skip 383, skip
  1567, skip 387, skip 577, color 0x52282c9098203, color 0xe39c3832100, skip 673, color 0x5a283e1098203, color
  0x18d8328263d82, color 0x44e39c0832100, color 0x28d854823c582, color 0x2ad80c020bd82, color 0x2db8c6203d82,
  color 0x505b8aba64002], branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 259, color
  0x2a43833102480, color 0x431118d8a6501, skip 383, skip 383, skip 1567, skip 479, skip 387, skip 577, color
  0x63282ba098503, color 0x2cdad45083a02, color 0x2e5a8c5203d82, color 0x632863a098283, skip 643, color
  0x4243833102480, color 0x132e213809c04, color 0xb50d251be581, color 0x432863a098283, skip 643, skip 643],
  branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, color 0x285a8c1a03d82, color
  0x143b1a258e501, skip 383, skip 383, skip 1567, skip 479, skip 387, skip 577, color 0x1d3b41118d201, color
  0x243d3305a100, color 0x4a43d33102180, color 0x394153305ba00, skip 1695, color 0x2ada8c1a03d82, color
  0x2a8a8c0a03982, color 0x28d82c823c182, color 0x28a82c020b982, skip 1795, skip 1795], branch [skip 7, skip 7,
  skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, color 0x45111a130e501, skip 383, skip 383, skip
  1567, skip 479, skip 577, color 0x1c282e2098583, color 0x54083aa298583, color 0x85a8c3203d82, skip 1695, color
  0x42803ca418d83, color 0x280a8c0c83a02, color 0x28dad0023c582, color 0x28d852820bd82, color 0x44282e5898203,
  color 0x14282e2098583], branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7,
  skip 7, skip 383, skip 383, skip 1567, skip 479, skip 387, color 0x4991421309d01, color 0x1c031a010b501, color
  0x2c580cb23c582, skip 705, color 0x22283cc098583, color 0x1466213809c04, color 0x42303e3288203, color
  0x58da8cb243802, color 0x991626009d01, color 0x12283e4098203], skip 7, skip 7, skip 7, skip 7, skip 7, skip 7,
  skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 383, skip 383, skip 1567, skip 479, skip 387, skip 577,
  branch [skip 1199, color 0x41d341118e501, color 0x2c580a820bd82, color 0x46282ca098583, color 0x44e3411589d01],
  branch [skip 7, color 0x2ca05480bc202, color 0x218352018b281, color 0x4043ab305a100, color 0x11a83e4098203],
  branch [skip 7, skip 7, skip 1359, color 0x42c3ab3102180, color 0x3c500a823c582], branch [skip 7, skip 7, skip
  7, color 0x43c12b305ba00, color 0x50da8c3203d82], branch [skip 7, skip 7, skip 7, skip 7, skip 1407], branch
  [skip 7, skip 7, skip 7, skip 7, skip 7], skip 7, skip 7, skip 7, skip 7, skip 7, skip 7]

private def part140_194_1 (α : Type) (skip color : Nat → α) (branch : List α → α) : α :=
  branch [branch [skip 111, color 0x2b041e130d201, color 0x32e41b010d201, skip 48, skip 111, skip 111, skip 111,
  skip 111, skip 111, skip 111, color 0x5a841898b5201, color 0x4ac31e058d201, color 0x18280cd263982, color
  0x2d453598e201, skip 111, skip 111, skip 383, skip 111, skip 383, skip 1567, skip 479, skip 1567, skip 1567,
  skip 577, skip 577, skip 111, skip 111, color 0x40280cd263982, color 0x4ad41b030e201, skip 111, skip 111, skip
  111, skip 111, skip 111, color 0x55480a8263982], branch [skip 289, color 0x56041a1306501, color 0x84a8d324b982,
  skip 48, skip 977, color 0x16431d050e201, color 0x25c31e050ba01, skip 146, color 0x54b28c8a03982, color
  0x56431e048d201, color 0x431898bd201, color 0x4e431e058d201, color 0x1cd284b203982, color 0x3cd2d4b200982,
  color 0x46431e058d201, color 0x4031e590d201, skip 383, skip 383, skip 383, skip 1567, skip 479, skip 1567, skip
  1567, skip 577, skip 577, skip 399, skip 1745, color 0x48394331c2280, color 0x49d28cb203d82, skip 432, skip
  432, skip 1745, skip 1745, color 0xc031e600d201, color 0x54d28cb203982], branch [color 0x3dc31a048e501, color
  0x53459e030d201, color 0x43041a130e501, skip 48, color 0x22d20cb483d82, color 0x2ab20c0c83d82, color
  0x34b28d5203c82, color 0x35d28c8a03d82, color 0x2ab18c8a03d82, color 0x55c31a048e501, color 0x1c35890bd181,
  color 0x4dc31a058e501, color 0x1ad204b483d82, color 0x1c35a118e501, color 0x45c31a058e501, color
  0x59431a010e501, skip 383, skip 383, skip 1567, skip 479, skip 1567, skip 1567, skip 577, skip 577, skip 495,
  color 0x6394c51b2280, color 0x4b459a030e501, skip 432, skip 432, color 0x462bcd5132180, color 0x25c31a050e281,
  color 0xd831a100e501, color 0x52d20cb483d82], branch [color 0x53c31e048d201, color 0x2b841a130e501, color
  0x33c11a048e501, skip 48, color 0x4d3b1a048e501, color 0x13ab1a048e501, color 0x43c31a048e501, color
  0x23c31e048bd01, color 0x43ab1a048e501, color 0x43ab1e048a501, color 0x5bc352048e181, color 0x5bc31a048e501,
  color 0x1cd382ba04d82, color 0x3c31a2c8e501, color 0x543b1a048e501, color 0x13c31a048e501, skip 383, skip 383,
  skip 383, skip 1567, skip 1567, skip 1567, skip 577, skip 577, skip 399, skip 673, color 0x54c39a030d601, skip
  432, skip 432, color 0xd3b1a04be501, color 0x23c31a048d281, color 0xbc31a048e501, color 0x50538aba64802],
  branch [skip 48, color 0x53541b050e201, color 0x2aca8c0a03982, color 0x2ca80cd25b982, color 0x25459b830d201,
  color 0x2ac80a8a5b982, color 0x52ca8d0a03982, color 0x55431e048d201, skip 180, color 0x3d041e5b0d201, skip 180,
  color 0x4041e5b0d201, color 0x15041e5b0d201, skip 383, skip 383, skip 383, skip 1567, skip 479, skip 1567, skip
  1567, skip 577, skip 577, skip 399, color 0x5a2bd43932180, color 0x139545432a00, skip 1695, skip 432, skip 432,
  color 0x422bd3315a180, color 0xd041a233d281, skip 1795, skip 1795], branch [skip 48, color 0x204a8d5203d82,
  color 0x55141a030ad01, color 0x5041a130e501, color 0x25459e030bd01, color 0x292624c8b1b84, color
  0x65041e130a501, color 0x55041a130e501, color 0x34352158e181, color 0x4d041a130e501, color 0x3431a158ad01,
  color 0x5041a130e501, color 0x15041a5b0e501, skip 383, skip 383, skip 383, skip 1567, skip 479, skip 468, skip
  577, skip 577, color 0x5a841a130e501, color 0x1ce41a030d281, skip 1695, skip 432, skip 432, color
  0xd041a133e501, color 0x25041a130e281, color 0xb031a100e501, color 0x12d863c098203], branch [skip 48, color
  0x20ca8d5203d82, color 0x142c1a030e501, color 0x5ca84550e3c82, color 0x18aa0cd483d82, color 0x2cd00a8a63d82,
  color 0x642c1e030a501, color 0x45431a048e501, color 0x5c5452030e181, color 0x4c041a5b0e501, color
  0x18ca855203d82, color 0x402c1a5b0e501, color 0x40431a590e501, skip 383, skip 383, skip 383, skip 1567, skip
  479, skip 1567, skip 1567, skip 577, skip 399, color 0x1c641a030d281, color 0x48239c5133a80, skip 432, skip
  432, color 0x54541a030e581, color 0x24541a030e281, color 0x4023a45133a80, color 0x50c80a8263d82], branch [skip
  48, color 0x4a08393098203, color 0x620863b098203, color 0x5cd40ab203c82, color 0x23459e010bd01, color
  0x31528c8a03d82, color 0x620853d898203, color 0x53461a010e501, color 0x5b5452010e181, color 0x4b041a590e501,
  color 0x23d8638a98203, color 0x1c31a590e501, color 0x43411a058e501, skip 383, skip 383, skip 383, skip 1567,
  skip 479, skip 1567, skip 1567, skip 577, skip 399, color 0x4c500ab23cd82, skip 705, skip 432, skip 432, color
  0xb641a013d581, color 0x13641a010d281, color 0x4123a450b3a80, color 0x16411a030e501], skip 48, branch [skip
  119, color 0x2a480a8a13d82, color 0x2a498a8a03d82, skip 233, color 0x1a4a855203d82, color 0x3a4ac55200d82,
  color 0x3a4a8d5203d82, skip 383, skip 383, skip 383, skip 1567, skip 479, skip 1567, skip 1567, skip 577, skip
  577, skip 399, skip 1751, skip 1751, color 0x4a2b8cd203c02, color 0x55041a4b0d601, skip 432, skip 432, skip
  1751, color 0x24a8d5203d82, color 0x3521c9050b285], branch [color 0x5ad28c0a03c82, color 0x1aca8a0a03d82, skip
  233, color 0x49431a058e501, color 0x29431a058bd01, color 0x15431a058e501, skip 383, skip 383, skip 1567, skip
  479, skip 1567, skip 1567, skip 577, skip 577, skip 399, skip 495, color 0x19431a050e281, color
  0x42ca8c0a03d82, color 0x4ac28c8a03d02, skip 407, color 0x21431a050e281, color 0x2ca8c0a03d82, color
  0x51431a058d601], branch [color 0x2dd18a8a03c82, skip 297, skip 233, color 0x4c431a058bd01, color
  0x18a61cc829384, color 0x54431a058e501, skip 383, skip 383, skip 383, skip 1567, skip 479, skip 1567, skip
  1567, skip 577, skip 577, skip 399, skip 1753, skip 1753, color 0x63c1d1932280, color 0x50041a4b0d601, skip
  432, skip 432, skip 1753, color 0x48a5a4bb29904, color 0x40a624bb29904], branch [color 0x29ca0a8983d82, color
  0x52431e048bd01, skip 233, color 0x3dc31a058bd01, color 0x2435e598bd01, color 0x45c31a058bd01, skip 383, skip
  383, skip 1567, skip 479, skip 1567, skip 1567, skip 577, skip 577, skip 399, skip 495, color 0x1abcc3930200,
  color 0x3b9cc1930280, color 0x4a459e030bd01, skip 432, skip 503, color 0x29aa0cd4db802, color 0x1aaa0cd483d82],
  branch [color 0x2b49a4db1384, skip 233, color 0x2bcac55200d82, color 0x2bc31a058cd01, color 0x52a163118ca85,
  skip 383, skip 383, skip 1567, skip 479, skip 1567, skip 1567, skip 577, skip 577, skip 399, skip 495, skip
  530, color 0x2acb8a8a03d82, color 0x4c531a050ce01, skip 432, color 0x54531a050cd81, color 0x4aa61cbdb1404,
  color 0x42a624c9b1384], branch [skip 233, color 0x4e431e058a501, color 0x2e431b858a501, color 0x45431e058a501,
  color 0x16421e058a501, skip 383, skip 383, skip 383, skip 479, skip 1567, skip 1567, skip 577, skip 577, skip
  399, skip 495, color 0x1e431e050a281, skip 560, color 0x4d298c8a03d02, skip 432, color 0x40aba55133980, color
  0x26431e050a281, color 0x52c98a8a03d82], branch [skip 233, color 0x5d431a048e501, color 0x56431a048bd01, color
  0x543625c89d01, color 0x15431a048e501, skip 383, skip 383, skip 383, skip 1567, skip 1567, skip 1567, skip 577,
  skip 577, skip 399, skip 495, color 0x1d431a048d281, color 0x13e1c5432280, color 0x55431a048d601, skip 432,
  skip 432, skip 681, color 0x65431a048e501], branch [skip 383, skip 383, skip 383, skip 1567, skip 233, skip
  233, skip 1567, skip 233, skip 233, skip 399, color 0x5dc35080be181, color 0x1dc31880bd281, skip 651, skip 564,
  skip 233, skip 233, skip 233, skip 233, skip 233], branch [skip 383, skip 383, skip 383, skip 1567, skip 479,
  skip 1567, skip 1567, skip 577, skip 577, skip 399, color 0x5cc31a058e501, color 0x2abd45133a00, skip 1803,
  skip 1803, skip 432, skip 432, color 0x42abd3315a180, color 0x61abd45133a00, skip 1703], branch [skip 383, skip
  383, skip 383, skip 1567, skip 479, skip 1567, skip 577, skip 577, skip 399, color 0x29ca855203d82, color
  0x2ab845133a00, color 0x29d382ba04d82, color 0xc262331a9384, skip 432, color 0x42ab850132180, color
  0x1ab845133a00, skip 1703], branch [skip 383, skip 383, skip 383, skip 1567, skip 479, skip 1567, skip 577,
  skip 577, skip 399, color 0x58431a2d8e501, color 0x184352598e281, color 0x2bd38a8a04d82, skip 564, skip 432,
  color 0x5d431a058e501, color 0x204352598e281, color 0x2825a4b9a9404], branch [skip 383, skip 383, skip 383,
  skip 1567, skip 479, skip 1567, skip 1567, skip 577, skip 399, skip 495, color 0x1c431a058d281, color
  0x2a53d2b884d82, color 0x48041a5b0e501, skip 432, skip 432, color 0x24431a058d281, color 0xc031a580e501],
  branch [skip 383, skip 383, skip 383, skip 1567, skip 479, skip 1567, skip 1567, skip 577, skip 399, skip 495,
  color 0x19431a058d281, color 0x1b89c5132280, color 0x49041a5b0e501, skip 432, skip 432, color 0x59431a058e501,
  skip 713], skip 383, skip 383, skip 383, skip 1567, skip 479, skip 1567, skip 1567, skip 577, skip 577, skip
  399, branch [skip 432, skip 432, skip 495, skip 495, skip 495], branch [skip 432, skip 432, skip 1361, color
  0x402bac5133a00, color 0x50d28cb203d82], branch [skip 432, skip 432, color 0x402bad3932180, color
  0x3829ac1933a00, skip 1407], branch [skip 432, skip 432, color 0x54d41a030e581, color 0x24d41a030e281, skip
  1411], skip 432, skip 432, branch [], branch [], branch [], branch []]

private def part140_194_2 (α : Type) (skip color : Nat → α) (branch : List α → α) : α :=
  branch [branch [color 0x39e30e048d201, skip 225, color 0x41d35e0538a01, skip 7, color 0x51e35e0538a01, color
  0x16531d0538a01, color 0x42031e1500a01, color 0x2d8a52b483982, color 0x61d35e0538a01, color 0x66531d04b8a01,
  skip 233, color 0x49d35e0538a01, color 0x59d30b850e201, color 0x1e35611b8a01, color 0x46531d0538a01, color
  0x5a511e0538a01, skip 383, skip 383, skip 1567, skip 479, skip 1567, skip 1567, skip 577, skip 577, skip 495,
  color 0x51e35e1038a01, color 0x49d35e0538a01, skip 1584, skip 1584, color 0x4603cb3412180, color
  0xa531e0538a01, color 0x9e3561038a01, color 0x4303cc295a300], branch [skip 225, color 0x33d30a848e201, color
  0x33e10e048d201, skip 7, color 0x4bd30d048e201, color 0x13ab0e048d201, color 0x43831a2480d01, color
  0x23d30e048ba01, color 0x2ce00a8a5b982, color 0x622b1e04b8a01, skip 233, color 0x2ce38aba04982, color
  0x1ce382ba04982, color 0x3d30e2c89a01, color 0x54531e04b8a01, color 0x22403e1098203, skip 383, skip 383, skip
  383, skip 1567, skip 1567, skip 1567, skip 577, skip 577, skip 1584, skip 673, color 0x5a403e1098203, skip
  1584, skip 1584, color 0x2ce00b8264982, color 0xbd31e04a8a01, color 0x2ce00a8263982, color 0x40839c295a300],
  skip 225, branch [skip 7, color 0x12c03e3098203, color 0x13530d050aa01, color 0x43031e1500a01, color
  0x23530e050ba01, color 0x62c03e00c1a03, color 0x63531e0538a01, color 0x63531d04b8a01, skip 233, color
  0x4b531e0538a01, color 0x2b530e0509a01, color 0x43531d0538a01, color 0x13531e0538a01, skip 383, skip 383, skip
  383, skip 1567, skip 479, skip 1567, skip 577, skip 577, color 0x1ac03e00c1a03, color 0x1b531e0538a01, skip
  1695, skip 1584, skip 1584, color 0xb531d0538a01, color 0xb531e0538a01, color 0xb531e1038a01, color
  0x12d83e4098203], branch [skip 7, color 0x43531d0538a01, color 0x142b1d0538a01, color 0x44531e0538a01, color
  0x24530e050ba01, color 0x2ce00a8a5b982, color 0x642b1e0538a01, color 0x64531d04b8a01, skip 233, color
  0x4c531e0538a01, color 0x38e2881864d82, color 0x4530e2d09a01, color 0x14531e0538a01, skip 383, skip 383, skip
  383, skip 1567, skip 479, skip 1567, skip 1567, skip 577, skip 1584, color 0x1c531e0528a01, color
  0x30403e1098203, skip 1584, skip 1584, color 0xc531d0538a01, color 0xc531e0528a01, color 0xc531e0538a01, color
  0x50e00a8263982], branch [skip 7, color 0x53611b0538a01, color 0x13511d0538a01, color 0x43511e0538a01, color
  0x23511b8560a01, color 0x290c52b203982, color 0x63511e0538a01, color 0x63511d04b8a01, skip 233, color
  0x4b511e0538a01, color 0x20c03e0298a03, color 0x398c52b204982, color 0x43511d0538a01, skip 383, skip 383, skip
  383, skip 1567, skip 479, skip 1567, skip 1567, skip 577, skip 1584, color 0x29e28bb204982, skip 705, skip
  1584, skip 1584, color 0xb511d0538a01, color 0xb511e0538a01, color 0xb511e6038a01, color 0x13611a05b8d01], skip
  7, branch [skip 119, color 0x49403e3098203, color 0x2a198a8a03d82, skip 233, color 0x9403e3298203, color
  0x31403e00c1a03, color 0x21403e3098203, skip 383, skip 383, skip 383, skip 1567, skip 479, skip 1567, skip
  1567, skip 577, skip 577, skip 1584, skip 1680, skip 1751, skip 1712, color 0x59403e3098203, skip 1584, skip
  1584, skip 1751, color 0x10d31d0538a01, color 0x50d31d05b8a01], branch [color 0x41531d0538a01, color
  0x21530d050ba01, skip 233, skip 233, color 0x29530d050ba01, color 0x22a61a0309404, skip 383, skip 383, skip
  1567, skip 479, skip 1567, skip 1567, skip 577, skip 577, skip 1584, skip 1680, color 0x19531d0538a01, color
  0x19530d050e201, color 0x49531d0538a01, skip 407, color 0x9531d0538a01, color 0x9531d0538a01, color
  0x51531d05b8a01], branch [color 0x24531e0538a01, skip 297, skip 233, color 0x4c530e050ba01, color
  0x41b0a2186501, color 0x54531e05b8a01, skip 383, skip 383, skip 383, skip 1567, skip 479, skip 1567, skip 1567,
  skip 577, skip 577, skip 1584, skip 1753, skip 1682, skip 1714, color 0x4c531e0538a01, skip 1584, skip 1584,
  skip 1753, color 0x10831a2038d01, color 0x55c80a824b982], branch [color 0x62530e050ba01, color 0x62530d048ba01,
  skip 233, skip 233, color 0x59b0a218bd01, color 0x42530d050ba01, skip 383, skip 383, skip 1567, skip 479, skip
  1567, skip 1567, skip 577, skip 577, skip 1584, color 0x59b3840132180, color 0x1b3cc3930200, color
  0x1a530e050ba01, color 0x4a530e050ba01, skip 1584, skip 503, color 0xa531e050ba01, color 0x4003cc295a300],
  branch [color 0x26403e3098203, skip 233, skip 233, color 0x2bd30b850ca01, color 0x3e44b800c1a03, skip 383, skip
  383, skip 1567, skip 479, skip 1567, skip 1567, skip 577, skip 577, skip 1584, color 0x2ae00b8a5c982, skip
  1682, color 0x36403e1098203, color 0x5e448600c1a03, skip 1584, color 0x50d30e053ca01, color 0x10d30e053ca01,
  color 0x528852825b982], branch [skip 233, skip 233, color 0x2e531e0538a01, color 0x46531d0538a01, color
  0x12531e0538a01, skip 383, skip 383, skip 383, skip 479, skip 1567, skip 1567, skip 577, skip 577, skip 1584,
  color 0x4ae00a8a3c982, color 0x1e531e0538a01, skip 1695, color 0x4e531e0538a01, skip 1584, color
  0x4083a3315b980, color 0xa531e0538a01, color 0x4083a4295bb00], branch [skip 233, skip 233, color
  0x56530b848e201, color 0x561b0d018e201, color 0x16531d04b8a01, skip 383, skip 383, skip 383, skip 1567, skip
  1567, skip 1567, skip 577, skip 577, skip 1584, color 0x4e531d04b8a01, color 0x1e531d04b8a01, color
  0x4e531d0538a01, color 0x4e531d0538a01, skip 1584, skip 1584, skip 681, color 0x4503a4295bb00], skip 233,
  branch [skip 383, skip 383, skip 383, skip 1567, skip 233, skip 233, skip 1567, skip 233, skip 233, skip 1584,
  color 0x5a83d43932180, color 0x2b3d3395c200, skip 1695, skip 1716, skip 233, skip 233, skip 233, skip 233, skip
  233], branch [skip 383, skip 383, skip 383, skip 1567, skip 479, skip 1567, skip 577, skip 577, skip 1584,
  color 0x5ab3840132180, color 0x5ab3840133a00, skip 1695, color 0x5aa384015bb00, skip 1584, color
  0x42b383015a180, color 0x1b3842933a00, skip 1703], branch [skip 383, skip 383, skip 383, skip 1567, skip 479,
  skip 1567, skip 577, skip 577, skip 1584, color 0x4be00a8a3c982, color 0x1b8ad4b206582, skip 1695, skip 1716,
  skip 1584, color 0x5d1b0d018e201, color 0x81b0a21bd281, color 0x2da6590329c04], branch [skip 383, skip 383,
  skip 383, skip 1567, skip 479, skip 1567, skip 1567, skip 577, skip 1584, color 0x50403e3098203, color
  0x1c531d0538a01, color 0x1c530d050e201, color 0x4c531d0538a01, skip 1584, skip 1584, color 0xc531d0538a01,
  color 0xc531d0538a01], branch [skip 383, skip 383, skip 383, skip 1567, skip 479, skip 1567, skip 1567, skip
  577, skip 1584, color 0x1a403e50c0203, color 0x19531e0538a01, color 0x32403e1098203, color 0x49531e0538a01,
  skip 1584, skip 1584, color 0x9531d0538a01, skip 713], skip 383, skip 383, skip 383, skip 1567, skip 479, skip
  1567, skip 1567, skip 577, skip 577, skip 1584, branch [skip 1359, skip 1584, skip 1359, color 0x4283ac3932180,
  color 0x3ce00a823c982], branch [skip 1584, skip 1584, skip 1361, color 0x4033ab395c200, color 0x16403e2098283],
  branch [skip 1584, skip 1584, skip 1712, color 0x3c81ac1933a00, skip 1407], branch [skip 1584, skip 1584, color
  0xcd31d0538a01, color 0xcd31e0520a81, skip 1411], skip 1584, skip 1584, branch [], branch [], branch [], branch
  []]

private def part140_194_3 (α : Type) (skip color : Nat → α) (branch : List α → α) : α :=
  branch [skip 111, branch [skip 225, color 0x362b1e050ca01, skip 7, skip 7, color 0x162b1d050ca01, skip 975,
  color 0x262b1e050ba01, color 0x29800a8a13982, color 0x662b1d050ca01, skip 233, skip 233, color 0x1a800ab213982,
  color 0x1e31a2d8cd01, color 0x462b1d050ca01, color 0x162b1e050ca01, skip 383, skip 383, skip 1567, skip 479,
  skip 1567, skip 1567, skip 577, skip 577, color 0x162b1e050ca01, color 0x48592b31d2380, color 0x4e2b1e050ca01,
  color 0xe2b1e050ba01, color 0x131e210329c04, skip 1743, skip 1743, color 0xe2b1e050ca01, color
  0x52800ab213982], branch [skip 225, color 0x2a339e030d201, color 0x322b9b010d201, skip 7, skip 7, color
  0x122b9b050e201, skip 975, color 0x222b9b050ba01, color 0x23ab1e050ca01, color 0x522b9b048d201, skip 233, skip
  233, color 0x19838ab864982, color 0x523b6298a501, color 0x422b9b058d201, color 0x122b9b058d201, skip 383, skip
  383, skip 383, skip 479, skip 1567, skip 1567, skip 577, skip 577, skip 1599, skip 1743, color 0x4a2b9b030d201,
  color 0xa2b9b050ba01, color 0x402b9c0c32100, skip 1743, skip 1743, color 0xa2b9b050e201, color
  0x51800aba64982], skip 225, branch [skip 7, skip 7, color 0x532b19150aa01, skip 975, color 0x232b1e150ba01,
  color 0x28100a8a5b982, color 0x632b1e150aa01, color 0x63531a948d201, skip 233, skip 233, color 0x2d331a958e201,
  color 0x3431a958d201, color 0x132b1a258e501, skip 383, skip 383, skip 383, skip 1567, skip 479, skip 1567, skip
  577, skip 577, color 0x54b31a850b201, skip 1743, skip 1695, color 0xb2b1e150ba01, color 0x28128c8a03982, skip
  1743, skip 1743, color 0xb2b1e100d201, color 0x12d03e4098203], branch [skip 7, skip 7, color 0x11ab1d050e201,
  skip 975, color 0x252b56018ba01, color 0x29000a8a13982, color 0x51928c8a03982, color 0x61ab1d048e201, skip 233,
  skip 233, color 0x3c92849a05582, color 0x41ab1d050e201, color 0x152b560589a01, skip 383, skip 383, skip 383,
  skip 1567, skip 479, skip 1567, skip 577, skip 577, color 0x482b461509a01, skip 1743, color 0x51ab9b030d201,
  color 0xd2b46018ba01, color 0x2c928c8a03982, skip 1743, skip 1743, color 0x4928ce103982, color
  0x54900a8263982], branch [skip 7, skip 7, color 0x13511b2d0e201, skip 975, color 0x29800cb25b982, color
  0x29000a8a5b982, color 0x29940a8a03982, color 0x532e1b610d201, skip 233, skip 233, color 0x1812883263982, color
  0x399452b200982, color 0x4291b530e201, skip 383, skip 383, skip 383, skip 1567, skip 479, skip 1567, skip 1567,
  skip 577, color 0x43291b150e201, color 0x128bb343a100, skip 705, color 0x29928cb203982, color 0x4128bb0c3a100,
  skip 1743, skip 1743, color 0xb291b600d201, color 0x51940ab203982], skip 7, skip 7, branch [skip 233, color
  0x21531e2d0ba01, skip 233, skip 233, color 0x51531aad8ba01, color 0x152b1a258e501, skip 383, skip 383, skip
  1567, skip 479, skip 1567, skip 1567, skip 577, skip 577, color 0x452b19150e201, skip 1776, skip 1743, color
  0x1953b6280d201, color 0x49331d2d0e201, skip 407, skip 1743, color 0x9531e280d201, color 0x51531e2d8d201], skip
  975, branch [color 0x29800a8a5b982, color 0x622b1d548ba01, skip 233, skip 233, color 0x59800a8a5b982, color
  0x22b1d558ba01, skip 383, skip 383, skip 1567, skip 479, skip 1567, skip 1567, skip 577, skip 577, color
  0x422b1e150ba01, color 0x39ab840432100, skip 1743, color 0x4ba9841932380, color 0x5d503e0298a03, color
  0x41ab840c32100, skip 503, color 0xbab1a200e501, color 0x52800c9a63d82], branch [color 0x32800a8a13982, skip
  233, skip 233, color 0x2bab1a258cd01, color 0x22800a8c93982, skip 383, skip 383, skip 1567, skip 479, skip
  1567, skip 1567, skip 577, skip 577, color 0x42800a8a13982, color 0x4a800a8a13982, skip 1743, color
  0x4bd9ac0932380, color 0x1a800a8a13d82, color 0x32800a8a13982, skip 1743, color 0x5e503e4098203, color
  0x52800a8a13982], branch [skip 233, skip 233, color 0x1a800a8a63982, color 0x6431e2d8d201, color
  0x16221b2d8a501, skip 383, skip 383, skip 383, skip 479, skip 1567, skip 1567, skip 577, skip 577, color
  0x2d5a8c8a03982, color 0xaba3345b900, skip 1743, color 0x1e23b6280a501, color 0x1a918a8a03d82, skip 1607, skip
  1743, skip 1743, color 0x52800a8a63982], branch [skip 233, skip 233, color 0x3b000a9a65582, color
  0x3b000a8a65182, color 0x162b1d548e201, skip 383, skip 383, skip 383, skip 1567, skip 1567, skip 1567, skip
  577, skip 577, color 0x63ae20b15c380, color 0x12e3b343a100, skip 1743, skip 1871, color 0x33ae23215c380, color
  0xe2b1d548ba01, color 0x412e3b0c3a100, skip 681, color 0x60ab1d54be201], skip 233, skip 233, branch [skip 383,
  skip 383, skip 383, skip 1567, skip 479, skip 1567, skip 577, skip 577, color 0x43800a9a65582, color
  0x3aab840432100, skip 1743, color 0x29800aba65182, color 0x59503e0298a03, color 0x42ab840c32100, skip 1743,
  skip 1743, skip 1703], branch [skip 383, skip 383, skip 383, skip 1567, skip 479, skip 1567, skip 577, skip
  577, color 0x2bda8c8a05182, color 0x18231e2d8b501, skip 1743, color 0x2b800a8a65182, color 0x1d128c8a03d82,
  color 0x33800a8a65182, skip 1743, skip 1743, color 0x2b800a8a65182], branch [skip 383, skip 383, skip 383, skip
  1567, skip 479, skip 1567, skip 1567, skip 577, color 0x402b1e158d201, color 0x542b1d050b201, skip 1743, color
  0x1c2bd3500e201, skip 1875, color 0x82b1d558ba01, color 0x50431d2d0b201, skip 1743, color 0xc2b1d500e201],
  branch [skip 383, skip 383, skip 383, skip 1567, skip 479, skip 1567, skip 1567, skip 577, color
  0x112b1a258e501, color 0x1d8bb2c3a100, skip 1743, color 0x49d89c2932380, color 0x492b1a258e501, color
  0x92b1a258bd01, color 0x41a8bb0c3a100, skip 1743, skip 713], skip 383, skip 383, skip 383, skip 1567, skip 479,
  skip 1567, skip 1567, skip 577, skip 577, branch [skip 1199, skip 1367, skip 1743, color 0xc2b1e100d201, color
  0x54580a8263982], branch [skip 1200, skip 1743, skip 1743, color 0xd2b1e050b201, color 0x11d03e4098203], skip
  1743, branch [color 0xc2b1bb80d201, color 0x3cbbac09b2100, skip 1743, skip 1465, skip 1407], branch [color
  0x31900a8263d82, color 0x29928c8c83a02, skip 1743, skip 1743, skip 1411], branch [], branch [], skip 1743, skip
  1743, branch [], branch []]

private def tree140_194 (α : Type) (skip color : Nat → α) (branch : List α → α) : α :=
  branch [skip 36, skip 799, skip 193, (part140_194_0 α skip color branch), skip 193, skip 225, skip 225,
  (part140_194_1 α skip color branch), (part140_194_2 α skip color branch), (part140_194_3 α skip color branch),
  branch [skip 225, branch [skip 225, skip 225, skip 7, skip 7, skip 7, skip 233, color 0x2dca0a8c83d82, color
  0x562a0c0983d82, color 0x11d35a0489501, skip 233, skip 233, color 0x1e2a843203d82, color 0x1e35a2989501, color
  0x46531a0589501, color 0x59935a010e501, skip 383, skip 1567, skip 479, skip 1567, skip 1567, skip 577, skip
  577, color 0x43aa8c3204d82, color 0x49e35a0509601, color 0x1aca0c34e3802, color 0x464bcc0c32100, color
  0x464bcb3412180, color 0x21e35a0509281, color 0x9835a6009501, color 0x52ca0c34e3802], skip 225, skip 225,
  branch [skip 7, skip 7, skip 7, skip 233, color 0x41e3ad2c0a03, color 0x28480a8a63d82, color 0x54a9840a03d82,
  color 0x12d31a0489501, skip 233, skip 233, color 0x32b19158e501, color 0x42d31a0589501, color 0x12931a058e501,
  skip 383, skip 383, skip 1567, skip 479, skip 1567, skip 577, skip 577, color 0x1ae31a0509281, skip 1695, color
  0x1caa880263d82, color 0x284a8c0c83a02, color 0x44282e3098203, color 0x22931a050e281, color 0xa8319100e501,
  color 0x54aa880263d82], branch [skip 7, skip 7, skip 7, skip 225, color 0x52183e0ac0203, color 0x29480a8a43d82,
  color 0x60d03e5a98203, skip 225, skip 225, skip 225, skip 225, color 0x11a91a030e501, skip 225, skip 383, skip
  383, skip 1567, skip 225, skip 225, skip 1567, skip 225, skip 399, skip 225, color 0x22183c8ac0583, color
  0x141a193b0e404, color 0x42183e3288203, skip 225, skip 225, skip 225], skip 7, skip 7, skip 7, skip 233, branch
  [color 0x1e2a8c0a03d82, color 0x12531e048bd01, skip 233, skip 233, color 0x39aa8c0a04d82, color
  0x45d31a058bd01, skip 383, skip 1567, skip 479, skip 1567, skip 1567, skip 577, skip 577, skip 399, color
  0x1cbcc3930200, color 0x1a035bb80e501, color 0x30814a92b2605, color 0x418b83044a100, skip 503, color
  0x29aa0c64db802, color 0x1aa80c0263d82], branch [color 0x32c80a8a63d82, skip 233, skip 233, color
  0x2bab1a058cd01, color 0x23aa8c8c84582, skip 383, skip 1567, skip 479, skip 1567, skip 1567, skip 577, skip
  577, skip 399, color 0x1ae31a050ca81, color 0x2ac38a8a03d82, color 0x4ac00a8a63d82, color 0x1ac80a8263d82,
  color 0x2c80a8a3c582, color 0x5e183e40c8203, color 0x53aa8c0a5c802], branch [skip 233, skip 233, color
  0x292b1b858a501, color 0x412b1e058a501, skip 233, skip 383, skip 383, skip 479, skip 1567, skip 1567, skip 577,
  skip 577, skip 399, color 0x192b1e050a281, color 0x4ac18a8a03d82, color 0x492b1e060a501, skip 1607, color
  0x40cba3315b980, color 0x212b1e050a281, color 0x612b1e058a501], branch [skip 233, skip 233, color
  0x51531a048bd01, color 0x512b620489d01, skip 233, skip 383, skip 383, skip 1567, skip 1567, skip 1567, skip
  577, skip 577, skip 399, color 0x19631a048d281, color 0x432a8c6203d82, color 0x4b2a8c6203d82, color
  0x9531a048bd01, color 0x414ba40c33900, skip 681, color 0x61531a048e501], skip 233, skip 233, branch [skip 383,
  skip 383, skip 1567, skip 479, skip 1567, skip 577, skip 577, skip 399, color 0x3ac9040433a00, color
  0x41aa843a04d82, color 0xc1e233189404, color 0x428b840432100, color 0x42cb83015a180, color 0x1cb842933a00, skip
  1703], branch [skip 383, skip 383, skip 1567, skip 479, skip 1567, skip 577, skip 577, skip 399, color
  0xbaa8c3204d82, color 0x3b1a2d8e501, color 0x4baa8c0a04d82, color 0x1baa8c0a64802, color 0x152b1a058e501, color
  0x5baa8c0a64802, color 0x3aa8c0a04d82], branch [skip 383, skip 383, skip 1567, skip 479, skip 1567, skip 1567,
  skip 577, skip 399, color 0x1c631a058d281, color 0x2a4bd2b884582, color 0x4c531a058e501, color 0xc531a058bd01,
  color 0x142b1a058b501, color 0x24531a050e281, color 0xc531a058e501], branch [skip 383, skip 383, skip 1567,
  skip 233, skip 233, skip 1567, skip 233, skip 399, color 0x19631a058d281, color 0x32183e10c0203, color
  0x5a183e50c0203, skip 233, skip 233, skip 233, skip 233], skip 383, skip 383, skip 1567, skip 479, skip 1567,
  skip 1567, skip 577, skip 577, skip 399, branch [color 0x43c9008433a00, color 0x11ab1a050b281, skip 1361, skip
  1457, color 0x50aa8c3263802], branch [color 0xc031a380e501, color 0x384bac09b2100, color 0x404bab315a180, skip
  1465, skip 1407], branch [color 0x1ca80c0263d82, color 0x132b1a050b601, color 0x54a80c023cd82, color
  0x2ca80c0263d82, skip 1411], branch [], branch [], branch [], branch [], branch [], branch []], skip 225,
  branch [branch [skip 225, skip 225, color 0x45339e030a501, skip 7, skip 7, skip 7, skip 7, skip 7, color
  0x2cba0a8985582, color 0x539b5e048a501, skip 233, skip 233, color 0x1ab982b204d82, color 0x39b5e118a501, color
  0x22b9a2b084d82, skip 233, skip 383, skip 383, skip 479, skip 1567, skip 1567, skip 577, skip 577, skip 495,
  color 0x4d339e030a501, color 0x1aba0ab184d82, color 0x4063cb31da100, color 0x4063cb3412180, color
  0x239b5e050a281, color 0xb9b5e100a501, color 0x52b98ab204d82], branch [skip 225, skip 225, color
  0x53e35a0489d01, skip 7, skip 7, skip 7, skip 7, skip 7, color 0x2b580a8a63d82, color 0x639b5e148a501, skip
  225, skip 225, skip 225, color 0x3ae3d4b200d82, skip 225, skip 225, skip 383, skip 383, skip 1567, skip 225,
  skip 1567, skip 225, skip 225, color 0xe3cc39b2100, skip 225, color 0xbc31a148bd01, color 0x464b9c0c32100,
  color 0x40e3cb315a180, skip 225, skip 225, skip 225], skip 225, skip 225, branch [skip 7, skip 7, skip 7, skip
  7, skip 7, color 0x295a0a8c83d82, color 0x651b5e018a501, color 0x50365a1309d01, skip 233, skip 233, color
  0x1daa04b483d82, color 0x451b5a018e501, skip 233, skip 383, skip 383, skip 1567, skip 479, skip 1567, skip 577,
  skip 577, skip 495, color 0x1d635a1009d01, color 0xd1b42018bd01, color 0x4163cb345a100, color 0x4263cb3413980,
  color 0x81b5a11bd281, color 0xd635a1009d01, color 0x55aa0cb483d82], branch [skip 7, skip 7, skip 7, skip 7,
  skip 7, color 0x28da0ab483d82, color 0x28e18ab203d82, color 0x54361a130e501, skip 233, skip 233, color
  0x18e284b203d82, color 0x3de28c8a05582, skip 233, skip 383, skip 383, skip 1567, skip 479, skip 1567, skip
  1567, skip 577, color 0x3863cb345a100, color 0x1c33da100e501, color 0x18aa0cb4e3802, color 0x28e28cb483a02,
  color 0x41614b3402180, color 0x241b5a150e281, color 0xc361a100e501, color 0x50aa0cb4e3802], skip 7, skip 7,
  skip 7, skip 7, skip 7, branch [skip 233, skip 233, skip 233, color 0x2be31a158cd01, color 0x22da0a8c83d82,
  skip 383, skip 1567, skip 479, skip 1567, skip 1567, skip 577, skip 577, color 0x563cc3c32100, skip 495, color
  0x2adb8a8a03d82, color 0x52814a928a305, color 0x1ab20a8cdb802, color 0x4563cb315a180, color 0xe1b5a100cd01,
  color 0x53aa54b4d8802], branch [skip 233, skip 233, color 0x2e631b958a501, color 0x22aa0c8983d82, skip 233,
  skip 383, skip 383, skip 479, skip 1567, skip 1567, skip 577, skip 577, color 0xe3cc3c32100, skip 495, color
  0x42aa0c8983d82, color 0x5201d29a8cb05, skip 1607, color 0x40e3cb3412180, color 0x261b5e150a281, color
  0x52a98c8a03d82], branch [skip 233, skip 233, skip 233, skip 233, skip 233, skip 383, skip 383, skip 1567, skip
  233, skip 1567, skip 233, skip 233, color 0x163cc3c32100, skip 495, color 0x4d1b5a100e501, color
  0x4d361a130e501, skip 233, skip 233, skip 233, skip 233], skip 233, skip 233, branch [skip 383, skip 383, skip
  1567, skip 479, skip 1567, skip 577, skip 577, color 0x3acb840432100, skip 495, color 0x41ab84b203d82, color
  0x4de31a150be01, color 0x42cb83345a100, color 0x42cb833412180, color 0x1cb842933a00, skip 1703], branch [skip
  383, skip 383, skip 1567, skip 479, skip 1567, skip 577, skip 577, color 0x18635a118b501, skip 495, color
  0x43bad4b200d82, color 0x5481cb190a285, color 0x1baa54b480d82, color 0xd1b5a11be501, color 0x2d8a52b4db802,
  color 0x3aa54b480d82], branch [skip 383, skip 383, skip 1567, skip 479, skip 1567, skip 1567, skip 577, color
  0x163cc2832100, skip 495, color 0x422ba4b083d82, color 0x48631a158d601, color 0x8431a158bd01, color
  0x4163cc2832100, color 0x20631a158d281, color 0xc1b5a100e501], skip 233, skip 383, skip 383, skip 1567, skip
  479, skip 1567, skip 1567, skip 577, skip 577, branch [skip 1200, color 0x4063c9bc32100, color 0x38614b345ba00,
  color 0x81b5a100b501, color 0x3063cc2c32100], skip 495, branch [color 0x9e342100bd01, color 0x44e3ac39b2100,
  color 0x44e3ab3412180, skip 1465, skip 1407], branch [color 0xcc31a150be01, color 0x4363cc3c32100, color
  0x4363cb3c12180, color 0x249b5a150e281, skip 1411], branch [], branch [], branch [], branch [], branch [],
  branch []], branch [skip 225, skip 225, skip 225, branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, color
  0x28118a8a03d82, skip 233, skip 233, skip 233, color 0x2b1b1a058cd01, color 0x43631a058cd01, skip 233, skip
  383, skip 383, skip 1567, skip 479, skip 1567, skip 577, skip 577, color 0x48100ab23cd82, skip 1695, color
  0x18128cb203d82, color 0x28128c8c83a02, color 0x28128db23c802, color 0x23631a050ca81, color 0xb631a100cd01,
  color 0x50128cb203d82], branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, color 0x28918ab203d82, skip
  225, skip 225, skip 225, skip 225, color 0x41b1a2d8cd01, skip 225, skip 383, skip 383, skip 1567, skip 225,
  skip 225, skip 1567, skip 225, color 0x28928cb203d82, skip 225, color 0x18928cb263802, color 0x28928cb483a02,
  color 0x28928cb23d002, skip 225, skip 225, skip 225], skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, branch
  [skip 233, skip 233, color 0x1d29828a03d82, skip 233, skip 233, skip 383, skip 383, skip 479, skip 1567, skip
  1567, skip 577, skip 577, color 0x35298a8a03d82, color 0x4d298a8a03d82, color 0x45298a8a03d82, color
  0x4a918a8a03d82, skip 1607, color 0x4083a33153980, color 0xa631e0524a81, color 0x50a9d2b203d82], skip 233, skip
  233, skip 233, branch [skip 383, skip 383, skip 1567, skip 479, skip 1567, skip 577, skip 577, color
  0x2398648ac0583, color 0x49a80ab23cd82, color 0x41ab82b203d82, color 0x499284b203d82, color 0x4293830452100,
  color 0x4283833152180, color 0x40883e2418283, skip 1703], branch [skip 383, skip 383, skip 1567, skip 479, skip
  1567, skip 577, skip 577, color 0x186342118cd01, color 0x4ba80a8a3cd82, color 0x43ab8a8a04d82, color
  0x4d128c8a03d82, color 0x20983e42c8583, color 0xd1b1a05bcd01, color 0x4831a13b29c04, color 0x81b62618cd01],
  branch [skip 383, skip 383, skip 1567, skip 233, skip 233, skip 1567, skip 233, color 0x14631a058cd01, color
  0x4a2852b0bcd82, color 0x422bd2b083d82, color 0x4c631a058cd01, skip 233, skip 233, skip 233, skip 233], skip
  233, skip 383, skip 383, skip 1567, skip 479, skip 1567, skip 1567, skip 577, skip 577, branch [skip 1199, skip
  1199, color 0x21631a050ca81, skip 2001, color 0x11882ca098583], branch [skip 1207, color 0x65083e4098203, skip
  1359, color 0x4283a33153980, color 0x3ca80a823cd82], branch [color 0xc631a380cd01, color 0x3c83ab31d2100, color
  0x4483ab3152180, skip 1465, skip 1407], branch [color 0xce31a050be01, color 0x2c928c8d03a02, color
  0x54e31a050ce01, color 0x24e31a050ca81, skip 1411], branch [], branch [], branch [], branch [], branch [],
  branch []], branch [skip 225, skip 225, branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip
  225, skip 225, skip 225, color 0x2b3b1e058a501, skip 225, skip 225, skip 383, skip 383, skip 383, skip 225,
  skip 1567, skip 225, skip 225, color 0x1c502e10c0203, skip 225, color 0x1562330a9c04, color 0x42039b345b900,
  color 0x2cba8801bd582, skip 225, skip 225, skip 225], skip 225, skip 225, skip 7, skip 7, skip 7, skip 7, skip
  7, skip 7, skip 7, skip 233, skip 233, skip 233, branch [skip 383, skip 383, skip 383, skip 233, skip 1567,
  skip 233, skip 233, skip 1599, color 0x49a982ba04d82, color 0x2b90331dc200, color 0x49a982ba04d82, skip 233,
  skip 233, skip 233, skip 233], branch [skip 383, skip 383, skip 383, skip 479, skip 1567, skip 577, skip 577,
  skip 1599, color 0x4ba80a89bcd82, color 0x2bcb8a8985582, color 0x4ba98a8a04d82, color 0x85343b98a501, color
  0x5d3b1e058a501, color 0x2ba98a8a5c802, color 0x3ab8a8984d82], skip 233, skip 233, skip 383, skip 383, skip
  383, skip 479, skip 1567, skip 1567, skip 577, skip 577, skip 1599, branch [skip 1207, color 0x39839c0c32100,
  skip 1359, color 0x4283ac3932180, color 0x54ab8ab9e4802], branch [color 0x38390331dc200, color 0x40139c3c32100,
  skip 1361, skip 1457, color 0x33811c2c33a00], branch [color 0xcd39a030bd01, color 0x43039c3c32100, color
  0xcbb1d053a601, color 0x24d39a030e281, skip 1411], branch [], branch [], branch [], branch [], branch [],
  branch []], skip 225, skip 225, skip 225, skip 225, branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7,
  skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 225, skip 225, skip 383, skip 383, skip 383, skip 1567,
  skip 225, skip 225, skip 225, skip 225, branch [skip 1199, skip 1199, color 0x218342118d281, skip 1999, color
  0x11b02ca098583], branch [skip 1207, color 0x28480a8a63d82, skip 1359, color 0x42a3a3315b980, color
  0x3ac80c8263d82], skip 225, skip 225, branch [], branch [], branch [], skip 225, skip 225, skip 225], skip 225,
  skip 225, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip
  7, skip 7, skip 7, skip 383, skip 383, skip 383, skip 1567, skip 225, skip 225, skip 1567, skip 225, skip 225,
  branch [skip 1199, skip 1199, branch [], branch [], branch []], branch [skip 7, branch [], branch [], skip 233,
  branch []], branch [skip 7, skip 7, skip 1359, skip 233, skip 233], skip 225, skip 225, skip 225, skip 7, skip
  7, skip 7, skip 7, skip 7, skip 7]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
private def cert140_194 := need_of_pair_third (140,194) tree140_194 (by
  rw [thirdPool_eq]
  decide +kernel)

private def part140_208_0 (α : Type) (skip color : Nat → α) (branch : List α → α) : α :=
  branch [branch [color 0x2e498c5403d82, color 0x50818e0514a01, color 0x28c53b303a480, color 0x1e42d2b083c82,
  color 0x2e598c3403d82, color 0x50c39b3052480, color 0x8c39b3052480, color 0x20c3d33052480, color
  0x424838251ad83, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 383, skip 479,
  skip 387, color 0x622828251cd83, color 0x182cbe2518583, color 0x600cbd2298583, color 0xe428ab183d82, color
  0x28c39b3052480, color 0x5a4838229d603, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7], skip 799, branch
  [color 0x4a4282d083d82, skip 799, color 0x520486029d203, color 0x2a4184b083d82, color 0x25a883043c82, skip 799,
  color 0x2204be129d203, skip 799, skip 799, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip
  7, color 0x5dc4ab3082180, color 0x6204baa29d583, color 0x5c54b304a100, color 0x4dc54b3082180, color
  0x4dc54b3083a00, skip 799, skip 799, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7], branch [skip 111, color
  0x1d0456018ca01, color 0x1e045a0189501, color 0x4bda8ad184582, color 0x45041e030ca01, color 0x4da8ad183d82,
  color 0x1e041a030cd01, skip 48, color 0x24dac2d083d82, color 0x14da8ad183d82, color 0x5adcd45083c82, color
  0x532ce3a018d83, color 0x1401e2050c981, color 0x34da8ad183d82, color 0x4501d2058c981, color 0x2cdac2d083d82,
  color 0x1cda82d083d82, color 0x14021a058cd01, skip 383, color 0x4ac5ab3052180, skip 387, color 0x150452018ca81,
  skip 399, skip 495, color 0x1d0452018ca81, color 0x3d459b3052280, color 0x1d041a030ce01, skip 432, skip 432,
  color 0x150452018cd81, color 0x250452018ca81, color 0x2c90c5183d82, color 0x132cd3c019203], skip 799, branch
  [skip 111, skip 111, color 0x385a8ad193d82, color 0x22c5bb3052480, color 0x450482829d203, color
  0x105a8ab1c3d82, skip 7, skip 7, skip 217, skip 975, color 0x5504860298a03, color 0x22c53b3102580, color
  0x42d4d3518e201, color 0x1b009e0329404, color 0x3d0486029d203, color 0x385a8a9814582, color 0x429232218cd01,
  skip 383, color 0x64c5ab3052180, skip 387, color 0x32c5bb3085200, color 0x602caca01d583, color 0x2c5bb3052100,
  skip 1743, color 0x502c961318203, color 0x5d0486029d203, color 0x28da9c1893802, color 0x1180a10329c04, skip
  1743, skip 1743, color 0x28d95280e3d82, color 0x50dad28093d82], branch [color 0x53da8ab183d82, color
  0xaa9ac3483982, color 0x2d9d43083d82, skip 7, skip 7, skip 7, skip 209, color 0x53c8380a9da03, skip 807, color
  0x2ad9d43083d82, color 0x3ad9d43083d82, color 0x2ad9c4b083d82, color 0x1ad9843083d82, color 0x3ad98c3403d82,
  skip 383, color 0x4943ab3052180, skip 387, color 0x18528ab40bd02, skip 399, color 0x42c9d43083d82, skip 495,
  color 0x42d90c3183d82, color 0x52d9d43083d82, color 0x1ad9d43083d82, color 0x2ad9d43083d82, skip 593, skip 593,
  color 0x2d90c3183d82, color 0x52d9d43083d82], branch [skip 799, color 0x85ad2b1e3c82, color 0x33ace3a518583,
  color 0x85ac8304bd82, skip 7, skip 7, skip 7, skip 7, color 0xb0486029d203, skip 807, color 0x41d6565184a01,
  color 0x385acab0cbd82, skip 807, color 0x3b5a829884482, color 0x4121a258cd01, skip 383, color 0x4945ab3052180,
  skip 387, color 0x8528ab1c3c82, color 0x405acab0cbd82, color 0x1c0356018ca01, skip 1745, color 0x18594ab0cbd82,
  color 0x1852cab0cbd82, color 0x335a9a9883c82, color 0x1304210309c04, skip 1745, skip 1745, color
  0x2b594a80cbd82, color 0x535aca80cbd82], branch [skip 799, color 0x2e5b8cb184582, skip 799, skip 799, skip 7,
  skip 7, skip 7, skip 7, skip 7, skip 807, color 0x41d65a118cd01, skip 807, skip 807, color 0x3c04e28a9d203,
  color 0x41925a118cd01, color 0x4cc5ab3052180, skip 387, color 0x6454b30cba00, color 0x6414b304a100, skip 495,
  color 0x42d90c3183d82, color 0x1b61da130cd01, color 0x20acacc01d583, color 0x1384212b09c04, color
  0x14009a3b29404, color 0x5da8ab18bd82, color 0x2d90c3183d82, color 0x66284d8189305], skip 799, branch [skip
  799, skip 799, skip 799, color 0x10428ab1e3d82, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip
  799, skip 799, skip 799, color 0x5ac38cb985582, skip 383, skip 387, color 0x30c59b3053a00, color
  0x242cac901d583, color 0xc59b3052100, color 0xc5a8ab183d82, skip 799, color 0x18dab281e3d82, color
  0x44e59b0852100, color 0x28dad481bc582, color 0x2adb8c818c582, skip 799, skip 799], skip 799, skip 799, skip
  799, branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 383,
  color 0x4945ab3052180, skip 387, color 0x1c11c2130cd01, color 0x414a8ab183d82, color 0x29428cb183d82, skip 799,
  color 0x195a8ab1c3802, color 0x290c0a8983d82, color 0x295a8cb1bc002, color 0x59428ab18b802, skip 799, skip
  799], skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 383,
  branch [skip 387, skip 479, color 0x3cc5ab3052180, color 0x4c5a9b052100, color 0xc590ab183d82, skip 799, skip
  7, skip 7, skip 7, skip 7], skip 387, branch [color 0x1c11c2150ca81, color 0x190352018ca81, color
  0x520abe2498283, skip 799, skip 7, skip 7, skip 7, skip 7], branch [skip 1199, skip 1199, color
  0x42ad3ca498583, skip 799, skip 799], branch [skip 7, color 0x245a8a81bcd82, color 0x218352018ca81, skip 799,
  skip 799], branch [skip 7, skip 7, skip 1359, color 0x3ac5ab3052180, color 0x3c528a81bc582], branch [skip 7,
  skip 7, skip 7, skip 807, color 0x50da8ab183d82], skip 799, skip 799, skip 7, skip 7, skip 7, skip 7, skip 7,
  skip 7]

private def part140_208_1 (α : Type) (skip color : Nat → α) (branch : List α → α) : α :=
  branch [branch [skip 111, color 0x65041880bca01, color 0x2d618cb403d82, color 0xd081ab152480, color
  0x22d05330da480, color 0x50341890ba501, color 0xae18cd403d82, skip 48, color 0x12883b313a480, color
  0x2ce18c0c03d82, color 0x44021880bcd01, color 0x3a9d8300d2480, color 0x3a88233153c80, color 0x550822b15bc80,
  color 0x2ad05330da480, color 0x2a8b830152480, color 0x3d428a8984d82, color 0x22b98cd403d82, skip 383, skip 383,
  skip 479, skip 387, skip 614, skip 483, skip 399, skip 495, color 0x1d0c1a053ca81, color 0x4b881b3152280, color
  0x4d341880ba601, skip 432, skip 432, color 0xd0c1a053cd81, color 0x150c1e0524a81, color 0x2990cd403d82, color
  0x150c1a053ce01], branch [color 0x1c203e02c5d03, skip 927, color 0x80b9b3152480, color 0x200bdb3154480, color
  0x453098853ca01, skip 7, color 0x100d3b313a480, color 0x51c28a8983d82, color 0x45020e050ca01, color
  0x3b1d8300d2480, color 0x3d88233153c80, color 0x558823315bc80, color 0x280bd33152480, color 0x2b0b830152480,
  color 0x39c28a8984d82, color 0x3824382049d03, skip 383, skip 383, skip 479, skip 387, skip 614, skip 483, skip
  1584, color 0x1c203d02c1d83, color 0x9c28ab183d82, skip 1695, color 0x4d3098853ca01, skip 1584, skip 1584,
  color 0x29c28c81bd582, color 0x150a1e0538a01, color 0x4424be2298503, color 0x1424be2298503], branch [skip 111,
  color 0x528b9b3152480, color 0x228d3b313c480, color 0x22e03b30bc480, skip 7, skip 7, color 0x3a8d3b095a480,
  skip 975, color 0x3a9d8330d2480, color 0x3a8d23315bc80, color 0x3a8da33153c80, color 0x558d3b293a480, color
  0x2a8d03313a480, color 0xde53b290a480, color 0x158d3b283a480, skip 383, skip 383, skip 479, skip 387, skip 614,
  skip 483, color 0xa8d3b313a480, color 0x3a883b34ba100, skip 1743, color 0x4a8b9b3152380, color 0x328dbb3952480,
  color 0x428d03313a480, color 0x428d3b0cba100, skip 1743, skip 1743, color 0x618ae413982, color
  0x358d3b293a480], branch [color 0x2c98c3463982, color 0x629c0c3483d82, color 0x54881b3152480, color
  0x2488533152480, color 0x41a4baa2c0503, skip 7, skip 7, skip 7, color 0x49a53e22c0503, color 0x3c9d8300d2480,
  color 0x3c88233153c80, color 0x548823315bc80, color 0x2c88533152480, color 0x2c8b830152480, color
  0x3ae18c0c04d82, color 0x3d04be2298503, skip 383, skip 479, skip 387, skip 614, skip 483, skip 399, color
  0xc428ab183d82, color 0x2c881b3152480, color 0x51a4bd22c0583, color 0x448b830152480, color 0x2ce18a8cc3802,
  color 0x2c9a8e04c3d82, color 0x2ce18a84c3d82, color 0x2ce10ae1c3802, color 0x54ba8a81c3d82], branch [skip 293,
  color 0x90b9b3142480, color 0x210bdb3154480, color 0x5401d080bca01, skip 293, skip 7, skip 7, skip 7, skip 7,
  color 0x1d938330c2480, color 0x390d233143c80, color 0x15952330c3c80, skip 1077, color 0x290b833142480, color
  0x39c2d2b180c82, color 0x21ba8ab183c82, skip 383, skip 383, skip 479, skip 387, skip 614, skip 483, color
  0x41c28ab183c82, color 0x4c031880bd201, skip 1745, color 0x2d939b30c2480, color 0x41e28ab183c82, color
  0x45938330c2480, color 0x2b498a8c03982, skip 1745, skip 1745, color 0x4061e650ca01, color 0x51ba8ab183c82],
  branch [color 0x548b9b3152480, color 0x64939b30d2480, color 0x2493d330d2480, color 0x5131d880ba501, color
  0xae18cb403d82, skip 7, skip 7, skip 7, skip 7, skip 7, color 0x3c8da33153c80, color 0x5493a610b4480, color
  0x2c93d330d2480, color 0x2c8b833152480, color 0x3ae1d4b400d82, color 0x22b98cb403d82, skip 383, skip 479, skip
  387, skip 614, skip 483, color 0x3c94b30d2100, skip 495, color 0x2c939b30d2480, color 0x42e18cb483d82, color
  0x44938330d2480, color 0x46494b30d2100, color 0x4613cb10d2180, color 0x28e1d2b45b802, color 0x98e5e103a501,
  color 0x52b98cb403d82], branch [skip 255, skip 255, color 0x25081b3153c80, color 0x8418ad203d82, skip 7, skip
  7, skip 7, skip 7, skip 7, skip 7, color 0x150da331d3c80, skip 255, color 0x298b833152480, color
  0xd639b2952480, color 0x150b9b2852480, skip 383, skip 383, skip 479, skip 387, skip 614, skip 483, color
  0x638d9b3152480, color 0x48b9c3c32100, color 0x1b8d9b3152480, skip 677, skip 639, color 0x418b833152480, color
  0x448b9b3452100, color 0x450b9b3152480, color 0x2ac18cd25b802, skip 639, skip 639], branch [color
  0x208b9b3152480, color 0x208b9b3154480, color 0x20881b3153c80, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7,
  skip 7, color 0x508b9b2952480, color 0x288b833152480, color 0x8e39b2952480, color 0x108b9b2852480, skip 383,
  skip 383, skip 387, skip 614, skip 483, color 0x388b9b3152480, color 0x8b9b34d2100, color 0x388d9b3153a00,
  color 0x308b9b3952480, color 0x408b833152480, color 0x408b9b34d2100, color 0x408b9b3152480, color
  0x2ac18c84e3d82, color 0x2c10ce183d82, color 0x308b9b2952480], branch [skip 7, skip 7, skip 7, skip 7, skip 7,
  skip 7, skip 7, skip 7, color 0x520b832952480, color 0x5263d328d2480, color 0x120bd32852480, skip 383, skip
  383, skip 479, skip 387, skip 614, skip 483, skip 1599, color 0x3a085334d2100, color 0x5a0bd33152180, color
  0x3c8dd33153a00, skip 1695, color 0x420b833152480, color 0x420bd334d2100, color 0x420bd33152180, color
  0x153a1a230ca81, skip 1795, skip 1795], branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7,
  skip 7, color 0x3de1828c05582, color 0x3c04be2298503, skip 383, skip 383, skip 479, skip 614, skip 483, color
  0x1c23ae2498503, color 0x62a4bd2418583, color 0x8618ab403d82, skip 1695, color 0x420d833153c80, color
  0x28618a8c03d82, color 0x4424be2298503, color 0xd321890bca81, color 0x4424ae2598503, color 0x1424be2298503],
  branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, color 0x3b04be2298503,
  skip 383, skip 383, skip 479, skip 387, skip 483, color 0x14b1c080ba501, color 0x1b24bd22c0583, color
  0x4d31d080ba281, color 0x2a601b30d3c80, color 0x42658300d3c80, color 0x29618a8c03d82, color 0x29618c843d582,
  color 0x11b21a050ca81, color 0xd09e2033cd01, color 0x1531d080ba601], branch [skip 7, skip 7, skip 7, skip 7,
  skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 383, skip 383, skip 479, skip 387, skip 614, color
  0x6504bca298503, color 0x5d203822c1d03, skip 677, color 0x3504be1298203, color 0x18c18a84e3d82, color
  0x2e418a8c83d82, color 0x28c18c84e3d82, color 0x2e418a848bd82, color 0xc10ae183d82, color 0x50b98a8463d82],
  skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 383, skip
  383, skip 479, skip 387, skip 614, skip 483, branch [skip 1199, skip 1199, color 0x450a1a153ca81, skip 1999,
  color 0x1624bca298503], branch [skip 7, color 0x22e18a843cd82, color 0x150b1e0524a81, color 0x380da334d3900,
  color 0x148b1e05ba501], branch [skip 7, skip 7, skip 1359, color 0x3a8da33153980, color 0x52b98c8463d82],
  branch [skip 7, skip 7, skip 7, color 0x2395ab30d2480, skip 1461], branch [skip 7, skip 7, skip 7, skip 7, skip
  1407], branch [skip 7, skip 7, skip 7, skip 7, skip 7], skip 7, skip 7, skip 7, skip 7, skip 7, skip 7]

private def part140_208_2 (α : Type) (skip color : Nat → α) (branch : List α → α) : α :=
  branch [branch [skip 111, color 0x4d228ab183c82, color 0x2ac8d51e3c82, color 0x50041a130cd01, color
  0xaac8d5183c82, skip 48, color 0x22ac8d5183c82, color 0x52ac0c0983c82, color 0x12ac8d5183c82, color
  0x2aa48d5401c82, color 0x650452010c981, color 0x2aac8d5183c82, color 0x52c05330d2480, color 0x3aac855401c82,
  color 0x3d4a8a8984d82, color 0x22ac8d5183c82, skip 383, skip 383, skip 1733, skip 1567, skip 1567, skip 1733,
  skip 399, skip 495, color 0x515d2b0c3a00, color 0x3d401b30d2280, color 0x4d041a030ce01, skip 432, skip 432,
  color 0x454052b0d2180, color 0x451852b0d3a00, color 0x2a90d5183c82, color 0x15041a050ce01], branch [color
  0x4d298ab403982, color 0x49a28ab183c82, skip 927, color 0x23848e038d201, color 0x52405330d3c80, color
  0x259c0602c9a03, color 0x1c248602c1d83, skip 7, color 0x141c8602b1a03, color 0x51ac0a8983c82, color
  0x381dd330c2580, color 0x2aa48c9c03d82, color 0x2055c330c2580, color 0x65048d050e201, color 0x241cb99ac0503,
  color 0x2c82881c4bd82, color 0x39ac8a8985482, color 0x3c1c8602b1a03, skip 383, skip 383, skip 1733, skip 1567,
  skip 1567, skip 1733, skip 1584, color 0x5845d3310a180, color 0x5b105338d4200, skip 1695, color
  0x5c1c8602c1a03, skip 1584, skip 1584, color 0x45c05330d2180, color 0x45985330d3a00, color 0x29a90a81cbd82,
  color 0x141c8602c1a03], branch [skip 111, skip 111, color 0x384a8ad193d82, skip 1093, color 0x251c8602c5203,
  color 0x5281d3030ca01, skip 7, skip 7, color 0x502c0a8993c82, skip 217, color 0x251c8602c0a03, color
  0x22c53b310a580, color 0x32ca8ce183d82, color 0x1d24be2298583, color 0x2a82881c13c82, color 0x384a8a8995582,
  color 0x381cbe32c0203, skip 383, skip 383, skip 1733, skip 1567, skip 1567, skip 1733, color 0x651cbca2c0583,
  color 0x3ac03b30d2100, skip 1743, color 0x6524961298303, skip 1861, color 0x2aca8c9c13802, color
  0x42c53b30da100, skip 1743, skip 1743, color 0x2ac90c81e3d82, color 0x2aca8c8193d82], branch [color
  0x52c8ab1c3c82, color 0x4aa40c3183c82, color 0x5b811a038cd01, color 0x24c05330d2480, color 0x419cbaa2c0583,
  skip 7, skip 7, skip 7, color 0x51cb99ac0203, color 0x219cbe52c0203, color 0x2aac0c6183c82, color
  0x34ac0ae183c82, color 0x251cb99ac0503, color 0xd24be2298583, color 0x3cac0a8985482, color 0x53cd63298203, skip
  383, skip 1733, skip 1567, skip 1567, skip 1733, skip 399, color 0x495d330c3a00, color 0x6524be1298303, color
  0x1d24be2298583, color 0x1cac0a81e3c82, color 0x40c05330d2100, color 0x44c05330d2180, color 0x44985330d3a00,
  color 0x2ca90a81c3c82, color 0x54ac0a81e3c82], branch [color 0x53a98ab403c82, color 0x2c98cb403d82, color
  0x14a98ab403d82, skip 309, skip 7, skip 7, skip 7, skip 7, color 0x18228ab1dbc82, color 0x52c98cb203d82, color
  0x28298d5433c82, skip 309, color 0x1ac984b403d82, color 0x2ac9acb400d82, color 0x22c9acb083d82, skip 383, skip
  383, skip 1733, skip 1567, skip 1567, skip 1733, skip 399, color 0x3c15330d2100, skip 495, color
  0x2ba90ab183c82, color 0x54298ab403c82, color 0x1ac98cb403d82, color 0x45415330da100, skip 593, skip 593, color
  0x2c90cb183d82, color 0x2ac98cb403d02], branch [color 0x3a28ab185482, color 0x2e238db185482, color
  0x2495d330c2480, color 0x5101da030cd01, color 0xe228ab183c82, skip 7, skip 7, skip 7, skip 7, skip 7, color
  0x11065e650a181, color 0x51865e148a501, color 0x1e241abcb1404, color 0x18228ab04bd82, color 0x624493b29c04,
  color 0x23cd63298203, skip 383, skip 1733, skip 1567, skip 1567, skip 1733, color 0x6414b30d2100, skip 495,
  color 0x2c210ab183c82, color 0x2c228ab183c82, color 0x1b228a81cbd82, color 0x46414b30d2100, color
  0x4615cb10d2180, color 0x4615cb30d3a00, color 0x2a10db183c82, color 0x123cd64298203], branch [skip 255, color
  0x102c8ad183c82, color 0x84a8ad183d82, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, color 0x204a8ad183d82,
  skip 255, color 0x382b8ad201c82, color 0x384ad2d180d82, color 0x202b8ab985482, skip 383, skip 383, skip 1733,
  skip 1567, skip 1567, skip 1733, color 0x284a8cd183d82, color 0x3d401b30d2100, color 0x284a8cd183d82, color
  0x82b8ab185482, skip 639, color 0x5541b30da400, color 0x45459b30d2100, color 0x284a8cd183d82, color
  0x419d4550b3a00, skip 639, skip 639], branch [color 0x18c51b315a480, color 0x53849a930a501, color
  0x1b849e030a501, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, color 0x2acb8cb985582, color
  0x2a83883c61c82, color 0x384a8a89e5582, color 0x202b8ab9e5482, skip 383, skip 383, skip 1567, skip 1567, skip
  1733, color 0x251cac9240583, color 0x38c05331d2100, color 0x82b8ab1e5482, color 0x5d1cba1240603, color
  0x2aab8c8461d82, color 0x40c5d331d2100, color 0x41c5d3310a180, color 0x409dd31953a00, color 0x2e290a81cbd82,
  color 0x52ab8c81e5582], branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, color
  0x2a450330da480, color 0x5245d328d2480, color 0x1205d328c2480, skip 383, skip 383, skip 1733, skip 1567, skip
  1567, skip 1733, color 0x3a45d330d2480, color 0x3a405330d2100, color 0x2c4a8cd183d82, color 0x2515d330c2480,
  skip 643, color 0x42450330da480, color 0x4245d330d2100, color 0x4245d330d2180, color 0x449dd330d3a00, skip 643,
  skip 643], branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, color
  0x3dca828985582, color 0x23cd63298203, skip 383, skip 383, skip 1733, skip 1567, skip 1733, color
  0x3a405330d4100, color 0x5424be2298583, color 0x6215d330c3a00, skip 1695, color 0x1a828801cbd82, color
  0x4245d330d3900, color 0x4245d330d3980, color 0x421dd330d3a00, color 0x2a810801cbd82, color 0x52828801cbd82],
  branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, color 0x1b4be3298203,
  skip 383, skip 383, skip 1733, skip 1567, skip 1733, color 0x1501c2030cd01, color 0x51a4be2298583, color
  0x215d330c3a00, color 0x659b3e12c0203, color 0xd01c2030bd01, color 0x42405330d3900, color 0x42405330d3980,
  color 0x42185330d3a00, color 0xd18620309d01, color 0x1501d2030ce01], branch [skip 7, skip 7, skip 7, skip 7,
  skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 383, skip 383, skip 1733, skip 1567, skip 1567,
  color 0x242539d480909, color 0xc5d33052100, skip 1829, color 0xb1321bca9404, color 0x18ca8a81e3d82, color
  0x40c0d33052100, color 0x40c5d33102180, color 0x409dd33103a00, color 0x28a90a81e3c82, color 0x28ca8a81e3d82],
  skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 383, skip
  383, skip 1733, skip 1567, skip 1567, skip 1733, branch [skip 1199, skip 1199, color 0x461dd330d3a00, skip
  1999, color 0x161cbca2c0583], branch [skip 7, color 0x43c051b0d2100, color 0x43985330d2100, color
  0x38452330db900, color 0x33c05328d2100], branch [skip 7, skip 7, skip 1359, color 0x3ac523310b980, color
  0x3aca8c81e3d82], branch [skip 7, skip 7, skip 7, color 0x1861e650a281, skip 2229], branch [skip 7, skip 7,
  skip 7, skip 7, skip 1407], branch [skip 7, skip 7, skip 7, skip 7, skip 7], skip 7, skip 7, skip 7, skip 7,
  skip 7, skip 7]

private def part140_208_3 (α : Type) (skip color : Nat → α) (branch : List α → α) : α :=
  branch [branch [skip 111, color 0x32a4855183c82, color 0x4828ad1e3d82, color 0x4a28ad183d82, color
  0xca282d183d82, skip 48, color 0x24a282d183d82, color 0x54a2828983d82, color 0x254c5e050a181, color
  0x42a4855183c82, color 0x154c5e050a181, color 0x34a282d183d82, color 0x5d4c5e050a181, color 0x2ca282d183d82,
  color 0x284c5e598a501, color 0x24c282d083d82, skip 383, skip 479, skip 1567, skip 483, skip 399, skip 495,
  color 0x4d584ab8b4200, color 0x3d581b30d2280, color 0x4d341a050ce01, skip 432, skip 432, color 0x42d84d50b2180,
  color 0x142a1a050ca81, color 0x2a10cd183d82, color 0x155c1a050ce01], branch [color 0x2d2184b403982, skip 927,
  color 0x25240602c9a03, color 0x204d5b30da480, color 0x45a406029d203, skip 7, color 0x142486029d203, color
  0x51a2828983d82, color 0x185bcb30d2580, color 0x542486029d203, color 0x5c248180c5203, color 0x242486029d203,
  color 0x5b485b28d2480, color 0x39a406029d203, color 0x2d598e050ca01, color 0x3c2486029d203, skip 383, skip 479,
  skip 1567, skip 483, skip 1584, color 0x585d4b310a180, color 0x4dd84b30d3a00, skip 1695, color 0x5c2486029d203,
  skip 1584, skip 1584, color 0x45d84b30d2180, color 0x152a0e050ca01, color 0x442486029d203, color
  0x142486029d203], branch [skip 111, color 0x38028ad193d82, color 0xacd3b310a480, color 0x5349d2830e201, skip 7,
  skip 7, color 0x50028a8993d82, skip 217, skip 975, color 0x22dd3b310a580, color 0x30028ae193d82, color
  0x5dcdbb28d2480, color 0x3d2486029d203, color 0x38028a8995582, color 0x3d2486029d203, skip 383, skip 479, skip
  1567, skip 483, color 0x652484829d203, color 0x3ad83b30d2100, skip 1743, color 0x312486029d203, color
  0x5d2486029d203, color 0x228a9813d82, color 0x11a36100a9c04, skip 1743, skip 1743, color 0x28ae193d82, color
  0x152486029d203], branch [color 0x4a18ab043d82, color 0x4a2883043c82, color 0x2a38cd184582, color
  0x4a282d183d82, color 0x1d2486029da03, skip 7, skip 7, skip 7, color 0x524b99ac0203, color 0x49a53e52c0203,
  color 0x2aa4046183d82, color 0x34a282e183d82, color 0x253ce19ac0503, color 0x4d24be2298583, color
  0x3ca2828984582, color 0x524be3298203, skip 479, skip 1567, skip 483, skip 399, color 0x4dd4b310ba00, color
  0x3524be1298203, color 0xb20e13b29c04, color 0x1ca28801c3d82, color 0x40d84b30ca100, color 0x44d84b310a180,
  color 0x2a840c01e3d82, color 0x2c810ae1c3802, color 0x54a28801c3d82], branch [color 0x52a184b403d82, color
  0x2a18cb403982, color 0x5349de030a501, color 0xaa184b403d82, skip 7, skip 7, skip 7, skip 7, skip 209, color
  0x15ce5e650a181, color 0x2aa184b403d82, color 0x3aa184b403d82, color 0x2aa184b403d82, color 0x3aa184b400d82,
  color 0x22c184b083d82, skip 383, skip 479, skip 1567, skip 483, skip 399, color 0x3d94d50b2100, skip 495, color
  0x2ba102b183d82, color 0x42a184b483d02, color 0x1aa184b403d82, color 0x2aa184b400d82, skip 593, skip 593, color
  0xdce1e600a501, color 0x2a184b403d02], branch [color 0x3228ad183c82, color 0x2823883065482, color
  0x214d5b30c2480, color 0x5449de030a501, color 0x822883063c82, skip 7, skip 7, skip 7, skip 7, skip 7, color
  0x215d4330c2580, color 0x5042883023c82, color 0x594d5b28c2480, color 0x282288304bd82, color 0x3b22828985482,
  color 0x204288304bd82, skip 383, skip 479, skip 1567, skip 483, color 0x282288304bd82, color 0x38414b30d2100,
  skip 1745, color 0x182108304bd82, color 0x182288304bd82, color 0x3228a9c03c82, color 0x45c14b30d2100, skip
  1745, skip 1745, color 0xc4e1e650a001, color 0x53228801cbd82], branch [skip 255, color 0x5331da010cd01, color
  0x8228ad183d82, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, color 0x20228ad183d82, skip 255, skip 255,
  color 0x3ba282d180d82, color 0x2042a2d083d82, skip 383, skip 479, skip 1567, skip 483, color 0x2ba284d183d82,
  color 0x1dd4c38b2100, color 0x2ba284d183d82, color 0x495d1c50b3a00, skip 639, color 0x228ad401d82, color
  0x41dd4c50b2100, color 0x2b828cd1a3802, color 0x43a4d61098203, skip 639, skip 639], branch [color
  0x18cd1b315a480, color 0x5a2486029d203, color 0x53c9da830a501, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7,
  skip 7, color 0x58cd9b2952480, color 0x2aa384b985582, color 0x38028a89e5582, color 0x20ba82b985582, skip 383,
  skip 1567, skip 483, color 0x5224bc9298203, color 0x38d84b31d2100, color 0x8028ab1e3d82, color 0x2444ba1298583,
  color 0x2aa3880461d82, color 0x28038a89e2002, color 0x41dd4b310a180, color 0x2aa38801e5582, color
  0x2a10ce183d82, color 0x50028ab9e5002], branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7,
  skip 259, color 0x382282d180d82, color 0x204282d083d82, skip 383, skip 479, skip 1567, skip 483, color
  0x282284d183d82, color 0x25d4d38b2100, color 0x282284d183d82, color 0x4925cb30d3a00, skip 643, color
  0x424d8330d2480, color 0x425d4d50b2100, color 0x425d4d50b2180, color 0x45a4d3a418283, skip 643, skip 643],
  branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, color 0x39a2828c05582, color
  0x3da486029d203, skip 383, skip 479, skip 1567, skip 483, skip 1599, color 0x3a584b30d2100, color
  0x5a5d4b310a180, color 0x4925cb30d3a00, skip 1695, color 0x228a9c03d82, color 0x13234900a9c04, color
  0x2ac28801a3d82, color 0x152a1a230ca81, skip 1795, skip 1795], branch [skip 7, skip 7, skip 7, skip 7, skip 7,
  skip 7, skip 7, skip 7, skip 7, skip 7, color 0x4549de030a501, skip 383, skip 479, skip 483, color
  0x1d11c2030cd01, color 0x5324be2298583, color 0x4a584b30d3a00, color 0x6324be1298203, color 0xd49c2030bd01,
  color 0x42584b30d3900, color 0x42584b30d3980, color 0x1529d2030ca81, color 0xd49de030a501, color
  0x1549de030a501], branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip
  7, skip 383, skip 479, skip 1567, color 0x5424bca298583, color 0x38584b30d2100, color 0x48a54b3103a00, color
  0x3424be101d203, color 0x30828a8461d82, color 0x40d8cb3052100, color 0x40dd4b3102180, color 0x4424be201d283,
  color 0xa10ae183d82, color 0x50a28801e3d82], skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7,
  skip 7, skip 7, skip 7, skip 7, skip 383, skip 479, skip 1567, skip 483, branch [skip 1199, skip 1199, color
  0x419242150ca81, skip 1999, color 0x1424bca298583], branch [skip 7, color 0x405d49b8b2100, color
  0x14aa1a050b281, color 0x59a4be4298203, color 0x33d84b28d2100], branch [skip 7, skip 7, skip 1359, color
  0x3add2b310a180, color 0x3aa28801e3d82], branch [skip 7, skip 7, skip 7, color 0x3cda2b30d3a00, color
  0xa282b183d82], branch [skip 7, skip 7, skip 7, skip 7, skip 1407], branch [skip 7, skip 7, skip 7, skip 7,
  skip 7], skip 7, skip 7, skip 7, skip 7, skip 7, skip 7]

private def part140_208_4 (α : Type) (skip color : Nat → α) (branch : List α → α) : α :=
  branch [skip 111, branch [color 0x26541e050ca01, color 0x56041e1304a01, color 0x46541e030ca01, skip 48, skip
  977, skip 1010, skip 146, skip 146, color 0x5128233143d80, color 0x54061e6485201, color 0x654189884a01, color
  0x6041e5d04a01, color 0x3cd282b184d82, color 0x1d4565984a01, color 0x46541e050ca01, color 0x14021e5d04a01, skip
  383, skip 383, color 0x59282b3142180, skip 1567, skip 1567, color 0x66541a050cd81, color 0x16541a050ca81, skip
  399, skip 495, color 0x39501b3142280, color 0x49d452030ce01, skip 432, skip 432, skip 1745, skip 1745, color
  0x8541e600ca01, color 0x54d28ab183d82], branch [color 0x3d841e148a501, color 0x53041e130ca01, color
  0x43641a030cd01, skip 48, skip 983, color 0x61acd3b2c0203, color 0x41d25a050c981, color 0x34b28ad183c82, color
  0x11d45a050c981, color 0x55841e148a501, color 0x1d45a150c981, color 0x4de41a058cd01, color 0x1ba32330a9384,
  color 0x1e45a118cd01, color 0x45e41a058cd01, color 0x15c21a058cd01, skip 383, color 0x5ca82b3152180, skip 1567,
  skip 1567, color 0x3655cab052180, color 0x36504ab0d3a00, skip 495, color 0x3cd01b3152280, color
  0x4b641a030cd01, skip 432, skip 432, skip 1367, color 0x25d41a050ca81, color 0xd841a100cd01, color
  0x28264d9d0ab05], branch [color 0x3a541e030ca01, color 0x53c49a830a501, color 0x154a8ab183d82, skip 48, color
  0x204a8ad193d82, color 0x13ac1e048a501, color 0x23d456048a181, color 0x43c21a048e501, color 0x2acb8d5481d82,
  color 0x13d456048a181, color 0x28d01b3152480, color 0x4bc49e058a501, color 0x1d4a82bc85582, color
  0x3ac1e5c8a501, color 0x3841e5c8a501, color 0x13841e5c8a501, skip 383, skip 383, skip 1567, skip 1567, color
  0x63d41a048e581, color 0x35281b30dba00, skip 399, color 0xad1d5133a00, color 0x4bc49e030a501, skip 432, skip
  432, color 0x53d41e048a581, color 0x23d41e048a281, color 0x28290cd1e3802, color 0x50528ab9e4802], branch [skip
  48, color 0x53541b050ca01, color 0x52ca8a8983d82, color 0x1a5052b152580, color 0x45421e030ca01, color
  0x51dc838298a03, skip 263, color 0x55449e030d201, skip 180, skip 180, skip 180, color 0x4041d530ca01, color
  0x15421e030ca01, skip 383, skip 383, color 0x5a5052b152180, skip 1567, skip 1567, color 0x3255d2b052180, color
  0x15241e030ca81, skip 399, skip 495, color 0x1d641a030ca81, skip 1695, skip 432, skip 432, color
  0x425052b152180, color 0x25241e030ca81, skip 1795, skip 1795], branch [skip 48, color 0x204a8ad183d82, color
  0x55041a130ad01, color 0x1d021a130cd01, color 0x45421a030cd01, color 0x25041e130bd01, skip 263, color
  0x55449e030a501, color 0x35452158c981, color 0x4d041a130cd01, color 0x2d041a130cd01, color 0x5041a130cd01,
  color 0x15421a030cd01, skip 383, skip 383, color 0x5a282b3153980, skip 468, color 0x65041a130cd01, color
  0x29541a030ce01, skip 495, color 0x1cd41a030e281, skip 1695, skip 432, skip 432, color 0x55041a130cd81, color
  0x25041a130ca81, color 0xb041a100cd01, color 0x13dcd64298203], branch [skip 48, color 0x20ca8ad183d82, color
  0x142c1a030cd01, color 0x445252030c981, color 0x5cacc55083c82, color 0x391b1b3429384, color 0x145452030c981,
  color 0x45449e030a501, color 0x5c5452030c981, color 0x4c041a5b0cd01, color 0x38ca82d481d82, color
  0x42c1a5b0cd01, color 0x14021a5b0cd01, skip 383, skip 383, color 0x58282b3152180, skip 1567, skip 1567, color
  0x14541a030ca81, skip 399, color 0x1c541a030ca81, color 0x38201b3153a80, skip 432, skip 432, color
  0x54541a030cd81, color 0x24541a030ca81, color 0x28a90cd1e3802, color 0x50ca8a81e3d82], branch [skip 48, color
  0x214a8ab183d82, color 0x51328a8983d82, color 0x29518cb403d82, color 0x41528ab183c82, color 0x525ce38a98203,
  color 0x635452010c981, color 0x53461e048a501, color 0x5b545080e2181, color 0x4b641a058cd01, color
  0x194a82b403d82, color 0x1e41a5b0cd01, color 0x43641a058cd01, skip 383, skip 383, color 0x59282b30d2180, skip
  1567, skip 1567, color 0x63541a050cd81, skip 399, skip 495, color 0x39201b30d3a80, skip 432, skip 432, color
  0x53541a050cd81, color 0x13421a050ca81, color 0xb041e600a501, color 0x16041a5b0cd01], skip 48, branch [skip
  119, skip 119, color 0x155432050c981, color 0x29503b3152480, color 0x3a4a82d481d82, color 0x3a528a8984d82,
  color 0x3a4a8ad183d82, skip 383, skip 383, color 0x59503ab152180, skip 1567, skip 1567, color 0x3155bab052180,
  color 0x31503b30d2a00, skip 399, skip 495, skip 1751, color 0x39501b3152280, color 0x4d541b030a601, skip 432,
  skip 432, skip 1751, color 0x2290cd183d82, color 0x524a8a8193d82], branch [color 0x154a8a8983d82, color
  0x5c528a8983c82, color 0x254a8a8983d82, color 0x165462050c981, color 0x3d4a8a8983d82, color 0x244a8a8983d82,
  color 0x3d4a828984582, color 0x15421a058cd01, skip 383, color 0x4d282b315a180, skip 1567, skip 1567, color
  0x61541a050cd81, color 0x11541a050ca81, skip 399, skip 495, skip 1394, color 0x2ac90c0983d82, color
  0x49541a030ce01, skip 407, color 0x21541a050ca81, color 0x2c90c0983d82, color 0x51541a058ce01], branch [color
  0x645252048e181, color 0x4c5252058c981, color 0x394a82d481d82, color 0x1c5252058c981, color 0x545252058c981,
  skip 383, skip 383, color 0x5ba82b3152180, skip 1567, skip 1567, color 0x61c21a050cd81, color 0x11c21a050ca81,
  skip 399, skip 495, skip 530, color 0x4db81b1952280, color 0x49c21a030cd01, skip 407, skip 432, skip 503, color
  0x59d0233153a80, color 0x101cd3c298203], branch [color 0x144262050c981, color 0x54421a048e501, color
  0x44250d884981, color 0x4c421a058bd01, color 0x4c421a058e501, color 0x54421a058cd01, skip 383, skip 383, color
  0x5e282b3142180, skip 1567, skip 1567, color 0x64421a050cd81, color 0x14421a050ca81, skip 399, skip 495, skip
  1753, color 0x3e501b1942280, color 0x4c421a030cd01, skip 432, skip 432, skip 1753, color 0x28290d51dbc82, color
  0x40a324b9ac104], branch [color 0x11c25a050b981, color 0x324a8ad481d82, color 0x1b2d05015a480, color
  0x3cc21a058bd01, color 0x5bd28a8984d82, color 0x45c21a058bd01, skip 383, color 0x59a82b0152180, skip 1567, skip
  1567, color 0x3055cab052180, color 0x31d58280d3a00, skip 399, skip 495, skip 530, color 0x39d04b0152280, color
  0x53256094dab05, skip 432, skip 503, color 0x1d5a33150280, color 0x1bca8ad481d82], branch [skip 263, skip 263,
  skip 935, color 0x104655d0a181, color 0x15c262050c981, skip 383, skip 383, color 0x2d28233153980, skip 1567,
  skip 1567, color 0x528233153980, color 0x11541a050ca81, skip 399, skip 495, color 0x495462050c981, skip 560,
  skip 647, skip 432, skip 432, color 0x4528233153980, color 0x215462050c981, skip 647], branch [color
  0x2dd0233152c80, color 0x4d449e058a501, color 0x56041a5c8bd01, color 0x56449a058e501, color 0x12041e5c8a501,
  skip 383, skip 383, skip 1567, skip 1567, color 0x3155a2b053980, color 0x16541a050ca81, skip 399, skip 495,
  color 0x1d641a048d281, color 0x39502331d3a80, color 0x4d449e030a501, skip 432, skip 432, color 0x25541e048a281,
  color 0x65041e5c8a501], branch [skip 383, skip 383, color 0x5ad02b3152180, skip 1567, skip 468, color
  0x64541a050cd81, color 0x15841a1d0ca81, skip 399, skip 495, color 0x48541a1d0ca81, skip 651, skip 564, skip
  432, skip 432, color 0x50d41a050cd81, color 0x18c21a050ca81, skip 651], branch [skip 383, skip 383, color
  0x5d502b2952180, skip 1567, skip 1567, color 0x32d5d2b052180, color 0x32d052b0d3a00, skip 399, skip 495, color
  0x2d5d2b934200, skip 1803, skip 1803, skip 432, skip 432, color 0x42d052b152180, color 0x61d052a933a00, skip
  1703], branch [skip 383, skip 383, color 0x2aad830152180, skip 1567, color 0x5aad033102180, color
  0x5aad0500b3a00, skip 399, skip 495, color 0x2ad833153a00, color 0x3ad5830152280, color 0xc232331a9384, skip
  432, color 0x42ad830152180, color 0x1ad055133a00, skip 1703], branch [skip 383, skip 383, color
  0x5ad02b3152180, skip 1567, color 0x585452598ce01, color 0x105452598ca81, skip 399, skip 495, color
  0x185452598ca81, color 0x3ad01b3152280, skip 564, skip 432, color 0x2bd28b8984d82, color 0x205452598ca81, color
  0x3d10a8984d82], branch [skip 383, skip 383, color 0x6155ab2852180, skip 1567, skip 1567, color
  0x14541a050ca81, skip 399, skip 495, color 0x1c541a050ca81, color 0x39559b3052280, color 0x48041a5b0cd01, skip
  432, skip 432, color 0x24541a050ca81, color 0xc041a580cd01], branch [skip 383, skip 383, color 0x59d02b28d2180,
  skip 1567, skip 1567, color 0x61421a050cd81, skip 399, skip 495, color 0x19421a050ca81, color 0x39d01b30d2280,
  color 0x49421a030cd01, skip 432, skip 432, color 0x59421a058cd01, color 0x9021a580cd01], skip 383, skip 383,
  branch [skip 479, skip 479, skip 479, skip 399, color 0x62dab3152180, color 0x35a82b3952180, skip 432, skip
  432, color 0x1da829b153a00, color 0x35d02b2952180], skip 1567, skip 1567, branch [skip 399, color
  0x1e541a050ca81, color 0x3b2d2d305a180, skip 432, skip 432, color 0x26541a050ca81, color 0x8541a050cd81],
  branch [skip 399, skip 495, color 0x2b501ab0d3a00, skip 432, skip 432, color 0x51541a050ca81, color
  0x9541a050ca81], skip 399, skip 495, branch [skip 432, skip 432, skip 1361, color 0x382a2b3153a00, color
  0x50ca8ab183d82], branch [skip 432, skip 432, color 0x43a82b3152180, color 0x2c290cd1db802, skip 1407], branch
  [skip 432, skip 432, color 0x54d41a030cd81, color 0x24d41a030ca81, skip 1411], skip 432, skip 432, branch [],
  branch [], branch [], branch []]

private def part140_208_5 (α : Type) (skip color : Nat → α) (branch : List α → α) : α :=
  branch [branch [color 0x2bd18cb483982, color 0x53609e033ca01, color 0x43509e033ca01, skip 7, skip 209, skip
  242, skip 209, skip 914, color 0x3905245133d80, color 0x66509d04be201, color 0x5e50a0853c981, color
  0x4e209a05bcd01, color 0x1ad184b483982, color 0x3ad18c8c86182, color 0x46509d053ca01, color 0x16209a05bcd01,
  skip 383, skip 383, skip 479, skip 1567, skip 1567, color 0x66209a053cd81, color 0x16209a053ca81, skip 399,
  skip 495, skip 1695, color 0x4b209a033cd01, skip 1584, skip 1584, skip 593, skip 593, color 0x2d10cb483982,
  color 0x52d18cb483982], branch [skip 927, color 0x4b9a8ab184d82, color 0x5360988364a01, color 0x43209a0364d01,
  skip 7, skip 983, color 0x11d0dd0564a01, color 0x1e03cb3152580, color 0x41825e1500a01, color 0x2605cb3152580,
  color 0x61d48d050e201, color 0x1d0d89562181, color 0x39c48602c5203, color 0x38c486029d203, color
  0x6218a158cd01, color 0x41d0dd0564a01, color 0x59520e050ca01, skip 383, color 0x5cd82b3152180, skip 1567, skip
  1567, color 0x6584b3152180, color 0x36584b30d3a00, skip 495, skip 1695, color 0x4b209a0364d01, skip 1584, skip
  1584, color 0x46584b3152180, color 0x9d25a0560a81, color 0x9d65e100ca01, color 0x11c48602c5203], skip 927,
  branch [color 0x18a01b3153c80, color 0x32548a850e201, color 0x149a8ab183d82, skip 7, color 0x4a548b050e201,
  color 0x122c8d050e201, color 0x38b01b1952580, color 0x43d21e0548a01, color 0x22548e050ba01, color
  0x20859b3152580, color 0x250989d4e201, color 0x4a3c8e038d201, color 0x3ae3849c85582, color 0x2518e2d0ca01,
  color 0x42548d050e201, color 0x13d21e0548a01, skip 383, skip 383, skip 1567, skip 1567, color 0xa44860141a03,
  color 0x35851b310ba00, skip 1584, color 0x58b01b3954200, color 0x4ba48a030e501, skip 1584, skip 1584, color
  0xa509d054e201, color 0x23a09a04ae501, color 0x4990ae183d82, color 0x501a8ab9e4802], branch [skip 7, color
  0x12583b3152480, color 0x549a8a8983d82, color 0x2520d0833c981, color 0x43520e050ca01, color 0x1a35830152480,
  skip 259, color 0x525823315bc80, skip 259, skip 948, skip 276, color 0x249ad2d083d82, color 0x13520e050ca01,
  skip 383, skip 383, color 0x5ca02b3153980, skip 1567, skip 1567, color 0x549ad2d083d82, color 0x2a5c0384e1d03,
  skip 1584, color 0x2c9a8d5183d82, color 0x1d60988364a01, skip 643, skip 1584, skip 1584, color 0x2c9a8d51bc802,
  color 0x558453a4e1a83, skip 643, skip 643], branch [skip 7, color 0x145c0602c9a03, color 0x501a8a8983d82, color
  0x1d209e0324d01, color 0x45021e1300a01, color 0x545c060298a03, skip 263, color 0x63548d050e201, color
  0x5a305b2953c80, color 0x3c5c0602c9a03, color 0x1d18e130aa01, color 0x3c5c0602c9a03, color 0x13520e050ca01,
  skip 383, skip 383, color 0x5da02b3153980, skip 1567, color 0x5a055b3103980, color 0x32055b30dba00, color
  0x5a305b3954180, color 0x5a305b3954200, skip 1695, skip 1584, skip 1584, color 0x42055b315b980, color
  0x42c4be2418283, skip 2183, color 0x145c0602c9a03], branch [skip 7, color 0x10543e3298203, color
  0x549a8a8983d82, color 0x1c209a033cd01, color 0x44520e030ca01, color 0x5054062298d83, color 0x289e0c9183d82,
  color 0x64548d030e201, color 0x389a8a9183d82, color 0x39c48602c1a03, color 0x3ce2829884d82, color
  0x4518e2b0ca01, color 0x14520e030ca01, skip 383, skip 383, color 0x58202b3153980, skip 1567, skip 1567, color
  0x14209a032cd01, skip 1584, color 0x1c509e032ca01, skip 1695, skip 1584, skip 1584, color 0x289a8c81bd582,
  color 0x24209a032cd01, color 0x9a8ae103d82, color 0x509a8a81e3d82], branch [skip 7, color 0x53609b0564a01,
  color 0x53609e0514a01, color 0x2350a6053c981, color 0x43520e050ca01, color 0x20c4860298a03, color
  0x1b560e010ca01, color 0x63548d050e201, color 0x350989d64a01, color 0x4b209a05e4d01, color 0x191a82b403d82,
  color 0x391a8a8984d82, color 0x43509d0564a01, skip 383, skip 383, color 0x59202b30d3980, skip 1567, skip 1567,
  color 0x491a8ab183d82, skip 1584, color 0x291a8bb184d82, skip 1695, skip 1584, skip 1584, color 0xb509d0564a01,
  color 0x13520e050ca01, color 0xb561e600ca01, color 0x13209a05e4d01], skip 7, branch [skip 119, skip 119, color
  0x2105bb3152580, color 0x1285bb34d2580, color 0x3944860298a03, color 0x4d18b601b5201, color 0x21448602c1a03,
  skip 383, skip 383, color 0x59582b3152180, skip 1567, skip 1567, color 0x1583b3152180, color 0x31583b30d4200,
  skip 1584, skip 1680, skip 1751, skip 1695, color 0x4d209a0534e01, skip 1584, skip 1584, skip 1751, color
  0x2a1e0a8193d82, color 0x50d09d05b4a01], branch [color 0x2150a5053c981, color 0x41520d050ca01, color
  0x251a8a8983d82, color 0xdc8233153d80, color 0x3d1a8a8983d82, color 0x241a8a8983d82, color 0x3d1a828984582,
  color 0x15209e05a4d01, skip 383, color 0x4d482b315a180, skip 1567, skip 1567, color 0x4d1a8a8983d82, color
  0x2231a1030c184, skip 1584, skip 1680, color 0x19509d0564a01, skip 1695, color 0x4d1a8a8983d82, skip 407, color
  0x29520d050ca01, color 0x2990c0983d82, color 0x14063e32c9a03], branch [color 0x5983a33154580, color
  0x1e03d32952580, color 0x29b3830152580, color 0x19a0a218cd01, color 0x4250a5053c981, skip 383, skip 383, skip
  487, skip 1567, skip 1567, color 0x9c03802c1a03, color 0x11d20a050ca81, skip 1584, skip 601, skip 601, skip
  1695, color 0x49a09a033cd01, skip 407, skip 1584, skip 503, color 0x9d21e0538a01, color 0x1044b99ac0203],
  branch [color 0x2185433142580, color 0x64021d5480a01, color 0x400989d04a01, color 0x4c520e050ba01, color
  0x4c520e0509a01, color 0x44820d5584a01, skip 383, skip 383, color 0x5e052b3142180, skip 1567, skip 1567, color
  0xd448602c1a03, color 0x14520a050ca81, skip 1584, skip 1753, skip 1682, skip 1695, color 0x4c020a2304d01, skip
  1584, skip 1584, skip 1753, color 0xc021a200cd01, color 0x13c48602c1a03], branch [color 0x21b5040132580, color
  0x62548d050ba01, color 0x1805cb2952580, color 0x3cd20e050ba01, color 0x59a0a218bd01, color 0x45d20d050ba01,
  skip 383, color 0x59b02b0152180, skip 1567, skip 1567, color 0x1b5830152180, color 0x31b58300d3a00, skip 1584,
  color 0x59b5830152180, color 0x49b5830153a00, skip 1695, color 0x5d44860298a03, skip 1584, skip 503, color
  0x4544860298a03, color 0x13c4860298a03], branch [skip 263, skip 263, skip 935, color 0x2905233403d80, color
  0x16520a050c981, skip 383, skip 383, color 0x2dd8233153980, skip 1567, skip 1567, color 0x5d8233153980, color
  0x2dc48600c1a03, skip 1584, color 0x5db0243935180, color 0x49560e050a181, skip 647, skip 647, skip 1584, skip
  1584, color 0x5c58233153980, color 0x2405a33153d80, skip 647], branch [color 0x15b0232cd3d80, color
  0x4e548d050e201, color 0x56248a058bd01, color 0x561c8d018e201, color 0x16520d050ca01, skip 383, skip 383, skip
  1567, skip 1567, color 0x55823315b980, color 0x16548d050a281, skip 1584, color 0x4e548d050e201, color
  0x1d560e048a281, skip 1695, color 0x4d248a030e501, skip 1584, skip 1584, color 0xe521d0548a01, color
  0x65248a058e501], branch [skip 383, skip 383, color 0x50989d4e201, skip 1567, skip 1567, color 0x5d236101adc04,
  color 0x2a04399ce5583, skip 1584, color 0x260810925a806, color 0x4850989d64a01, skip 651, skip 651, skip 1584,
  skip 1584, color 0x2b9a8c81bd582, color 0x18d20e050ca01, skip 651], branch [skip 383, skip 383, color
  0x5d302b2952180, skip 1567, skip 1567, color 0x358532952180, color 0x32d85330d3a00, skip 1584, color
  0x5a85d33152180, color 0x5ab0533954200, skip 1695, skip 1716, skip 1584, skip 1584, color 0x42d8533152180,
  color 0x61b0532953a00, skip 1703], branch [skip 383, skip 383, color 0x2ab5830152180, skip 1567, color
  0x2b5830152180, color 0x32b58300d3a00, skip 1584, color 0x5ab5830152180, color 0x2b5833954200, skip 1695, skip
  1716, skip 1584, color 0x42b5830152180, color 0x1b5832953a00, skip 1703], branch [skip 383, skip 383, color
  0x2b990b8984d82, skip 1567, color 0x4b9a8a8984d82, color 0x51b261032c184, skip 1584, color 0x2b9a8b8984d82,
  color 0x2b98d28984d82, skip 1695, skip 1716, skip 1584, color 0x5d218a058cd01, color 0x281a0a218cd01, skip
  1703], branch [skip 383, skip 383, color 0x6105ab2852180, skip 1567, skip 1567, color 0x23843e2049a83, skip
  1584, color 0x1bc48602c1a03, color 0x1c509d0564a01, skip 1695, color 0x5bc48602c1a03, skip 1584, skip 1584,
  color 0x5384be2041a83, color 0x5b843e3049a03], branch [skip 383, skip 383, color 0x59b02b28d2180, skip 1567,
  skip 1567, color 0x59520e050ca01, skip 1584, color 0x1a448602c1a03, color 0x19520e050ca01, skip 1695, color
  0x49520e030ca01, skip 1584, skip 1584, color 0x59520d050ca01, color 0x9521e050ca01], skip 383, skip 383, branch
  [skip 479, skip 479, skip 479, skip 1584, color 0x5e302b3952180, color 0x35d82b3952180, skip 1584, skip 1584,
  color 0x1dd829b153a00, color 0x35b02b2952180], skip 1567, skip 1567, branch [skip 1584, color 0xc9a8ab183d82,
  skip 1695, skip 1584, skip 1584, color 0x5084be2041a83, color 0x2c995280bcd82], branch [skip 1584, color
  0x1a448602c1d83, skip 1695, skip 1584, skip 1584, color 0x4244be2298583, color 0x4244be2298583], skip 1584,
  branch [skip 1207, skip 1584, skip 1359, color 0x3ad8233153980, color 0x3c9a8a81bcd82], branch [skip 1584, skip
  1584, skip 1361, color 0x3d822b3153a00, color 0x509a8ab183d82], skip 1695, branch [skip 1584, skip 1584, color
  0x549a8a81bcd82, color 0x55c48602c1a03, skip 1411], skip 1584, skip 1584, branch [], branch [], branch [],
  branch []]

private def part140_208_6 (α : Type) (skip color : Nat → α) (branch : List α → α) : α :=
  branch [skip 111, skip 111, branch [skip 255, color 0x55a9d3030ca01, color 0x10528ab183d82, skip 7, skip 7,
  color 0x53828a8993d82, skip 217, skip 975, skip 975, skip 367, skip 255, skip 255, color 0x3b828a9815582, color
  0x3b82d2d190d82, color 0x23828ad193d82, color 0x3b828ad193d82, skip 383, skip 383, color 0x60ddab3152180, skip
  1567, skip 1567, color 0x30ad3c3102180, color 0x30ad1b310ba00, color 0x2b828cd193d82, color 0xad3c39b2100, skip
  1743, skip 639, color 0x33d28a9a13802, color 0x40ad3c51b2100, skip 1743, skip 1743, skip 639, skip 639], branch
  [skip 7, skip 7, color 0x3a2dbb0952480, skip 217, skip 975, color 0x1a2d833152480, skip 259, color
  0x3a2da33153c80, skip 259, color 0x2a2d833152480, color 0x3e02d2d190d82, skip 371, color 0x1a5dbb28d2480, skip
  383, skip 383, color 0x625dab3152180, skip 1567, skip 1567, color 0x22dbb3152180, color 0x30ad3b310c200, color
  0x622d38b932480, color 0x3a283b34d2100, skip 1743, skip 643, color 0x422d80b152480, color 0x422dbb0cd2100, skip
  1743, skip 1743, skip 643, skip 643], branch [skip 7, skip 7, color 0x50128a8983d82, skip 217, skip 975, color
  0x58128a9c83d82, color 0x25adbb3152580, color 0x62d49b130d201, color 0x5addbb3152480, color 0x3c5486029d203,
  color 0x29a9b6150ca01, color 0x3c04be3298203, color 0x152a1a230cd01, skip 383, skip 383, color 0x625dab3153980,
  skip 1567, color 0x5a2d3b3104180, color 0x322d3b310c200, color 0x3a283b35d4100, skip 1743, skip 1695, color
  0x305a8a9c93802, color 0x110621b8b2c04, skip 1743, skip 1743, color 0x110ae183d82, color 0x145486029d203],
  branch [skip 7, skip 7, color 0x1529d3030ca01, skip 217, skip 975, color 0x2529d3030ba01, color
  0x22283b3154580, color 0x6529d3030ca01, color 0x1d29d3030ca01, color 0x4d29d3030ca01, color 0x39028a9814d82,
  color 0x4529d3030ca01, color 0x11aa1b030ca01, skip 383, skip 383, color 0x62582b3153980, skip 1567, color
  0x2283b3154180, color 0x32283b30d4200, color 0x14a9c3030d201, skip 1743, color 0x6354961298203, color
  0xd29c3030ba01, color 0x101e213b29c04, skip 1743, skip 1743, color 0xd29d3030ca01, color 0x54928a81e3d82],
  branch [skip 7, skip 7, color 0x5102d2b1c0d82, skip 217, skip 975, color 0x20d4860298a03, color
  0x212d3b340a580, color 0x532e1b648d201, color 0x16028ab193d82, color 0x412a8cb183d82, color 0x39028a9865582,
  color 0x3902d2b1e0d82, color 0x210ad2b083d82, skip 383, skip 383, color 0x615dab30d2180, skip 1567, skip 1567,
  skip 1843, color 0x41028ab1e3d82, color 0x39283b30d2100, color 0x2c110ab183d82, color 0x31028a9c63d82, color
  0x412dbb30d2100, skip 1743, skip 1743, color 0xb2e1b600ca01, color 0x51028ab1e3d82], skip 7, skip 7, branch
  [skip 217, skip 975, skip 975, color 0x23ad3c0932580, color 0x13adbb0cd2580, color 0x24028a8993d82, color
  0x1d028a8813d82, color 0x152a1a258cd01, skip 383, color 0x63cdab0952180, skip 1567, skip 1567, color
  0x3adbb0952180, color 0x30adbb30d4200, skip 2063, skip 1776, skip 1743, color 0x45028a8993d82, color
  0x1d028a8c93d82, skip 407, skip 1743, color 0x5028a8993d82, color 0x32904b050a605], skip 217, skip 975, branch
  [color 0x202dbb3152580, color 0x32028ae193d82, color 0x182dbb3152480, color 0x3caa1a258bd01, color
  0x5b828a8995582, color 0x5aa1b558ba01, skip 383, color 0x602dbb3152180, skip 1567, skip 1567, color
  0x2dbb3152180, color 0x31ad8330d3a00, color 0x4c2a1b150ba01, color 0x4a2b1b050ba01, skip 1743, color
  0x2a810c9ce3d82, color 0x5d54860298a03, color 0x131e210329c04, skip 503, color 0x6028a9c93d82, color
  0x53828a9c95582], branch [skip 263, skip 263, skip 935, color 0x122d3b3402580, color 0x1a2d3b310a580, skip 383,
  skip 383, color 0x625dab3152180, skip 1567, skip 1567, color 0x22dbb3152180, color 0x35aa3b30d4200, color
  0x622d38b932580, color 0x3a283b3452100, skip 1743, skip 647, skip 647, color 0x422d80b152580, color
  0x40adbb3452100, skip 1743, skip 1743, skip 647], branch [color 0x13ada334d3d80, color 0x4e2c9b558e201, color
  0x3b028a9815582, color 0x56549b2d8e201, color 0x162a1b558ca01, skip 383, skip 383, skip 1567, skip 1567, color
  0x3ada33153980, color 0x312a3b30d4200, color 0x462c9b150e201, color 0x4d231e048a301, skip 1743, skip 1871,
  color 0x4e2c9b530e201, color 0x1b028ae193d82, color 0x56531b2c8e201, skip 1743, color 0x60ac9d55b6201], branch
  [skip 383, skip 383, color 0x2c9b1d8d201, skip 1567, skip 1567, color 0x35d39a932480, color 0x219b210429d04,
  color 0x14a549d380a89, color 0x502b1b1d0ca01, skip 1743, skip 651, skip 651, color 0x2b828c9c93d82, color
  0x119e210329c04, skip 1743, skip 1743, skip 651], branch [skip 383, skip 383, color 0x655dab2952180, skip 1567,
  skip 1567, skip 1843, color 0x355d3b290c200, color 0x2a828cc193d82, color 0x54ab1b050ca01, skip 1743, skip
  1803, skip 1803, skip 1607, color 0x3cd4be4298203, skip 1743, skip 1743, skip 1703], branch [skip 383, skip
  383, color 0x62ad833152180, skip 1567, color 0x582d3b3102180, color 0x32ad03310ba00, color 0x43828a9815582,
  color 0x3aa83b05d2100, skip 1743, color 0x43828a9815582, color 0x5954860298a03, color 0x18028a8993d82, skip
  1743, skip 1743, skip 1703], branch [skip 383, skip 383, color 0x4b810a89bd582, skip 1567, color
  0x3d028a8993d82, color 0x30dd3b290c200, color 0x43828a8995582, color 0x18231e2d0a301, skip 1743, color
  0x43828a8995582, color 0x1d028a8c93d82, color 0x1b828a8995582, skip 1743, skip 1743, color 0x382d2e190d82],
  branch [skip 383, skip 383, color 0x615dab2852180, skip 1567, skip 1567, color 0x315d3b280c200, color
  0x6054bca298583, color 0x12dbb3052100, skip 1743, color 0x42028ab995582, skip 1875, color 0x320a9a9893802,
  color 0x412dbb0852100, skip 1743, color 0x2a095280e3d82], branch [skip 383, skip 383, color 0x61dd2b290a180,
  skip 1567, skip 1567, color 0x1ddbb28d2180, color 0x112a1a258cd01, color 0x39a83b30d2100, skip 1743, color
  0x192a32200cd01, color 0x492a1a230cd01, color 0x92a1a258bd01, color 0x41ddbb28d2100, skip 1743, color
  0x92a1a200cd01], skip 383, skip 383, branch [skip 479, skip 479, skip 479, color 0x60bdab3152180, color
  0x5e382b3152180, skip 479, skip 2207, color 0x462d80b152180, color 0x465dab0952180, skip 487, color
  0x365dab2952180], skip 1567, skip 1567, branch [color 0x632db8b052180, color 0x32db9b052100, skip 1743, skip
  2211, color 0x32db8b052180, color 0x432db98852100, skip 1743, color 0x2c895280e3d82], branch [color
  0x632db8b0d4200, color 0x3b283b30d2100, color 0x3b2d1b310ba00, color 0x432d80b0d3a00, color 0x432dbb30d2100,
  skip 1743, color 0x4254be2298583], branch [skip 1199, skip 1199, skip 1743, skip 1999, color 0x1654bca298583],
  branch [skip 1200, skip 1743, skip 1743, color 0xd2b1b050ca01, color 0x11d4be4298203], skip 1743, branch [skip
  2007, color 0x3cbdab09d2100, skip 1743, skip 1743, skip 1407], branch [color 0x31928a84e1d82, color
  0x51928a8ce3802, skip 1743, skip 1743, skip 1411], branch [], branch [], skip 1743, skip 1743, branch [],
  branch []]

private def part140_208_7 (α : Type) (skip color : Nat → α) (branch : List α → α) : α :=
  branch [branch [color 0x28498ab4e3982, color 0x2c98c3483d82, skip 7, skip 7, skip 7, skip 209, color
  0x184a8ab1e3d82, color 0x52c98c3203d82, color 0x604a8ad1b3d82, color 0x3e4a8ab183d82, color 0x2ac98c3483d82,
  color 0x1ac9843483d82, color 0x3ad18c8c84582, color 0x22c9d43083d82, color 0x384a8ab1c3d82, skip 383, skip 479,
  skip 1567, skip 1567, color 0x48528ab1bc502, color 0x184a8ab463d02, skip 399, color 0x42c90c3183d82, color
  0x48428ab1e3d02, skip 1207, color 0x2ac98c0ce3802, skip 593, skip 593, color 0x2ac90c31e3802, color
  0x52c98c34e3802], branch [color 0x34a8ad183c82, color 0x634a8ad183c82, color 0x482c883063c82, skip 7, skip 7,
  skip 7, skip 217, color 0x282c8c31dbc82, color 0x204d433142580, color 0x54261e6485201, color 0x384a8ab1e3c82,
  color 0x284a8ab1e3c82, color 0x384a881864482, color 0x421d62d84a01, color 0x204ad2b0e3c82, color
  0x14621a058cd01, skip 383, color 0x59482b3142180, skip 1567, skip 1567, color 0x504ad2b0bc482, color
  0x484a8ab1c3d82, skip 399, color 0x28410ab1e3c82, color 0x18428ab563c82, color 0x1b4a8a81e3c82, color
  0x14231e2d04a01, skip 1745, skip 1745, color 0xc061e600ca01, color 0x534a8a81e3c82], branch [color
  0x3ca8ab184582, color 0x4e528ab183d82, color 0x2e4a8ab183d82, skip 7, skip 7, skip 7, color 0x15ca8ab183d82,
  color 0x5e4a8ab183c82, color 0x11965e050a181, color 0x51865a6489501, color 0x3e4a8ab183d82, color
  0x2e4a8ab183d82, color 0x3e4a82b184582, color 0x3e4a8a8984582, color 0x264a8ab183d82, color 0x16121a058cd01,
  color 0x5e482b3152180, skip 1567, skip 1567, color 0x6484b3152180, color 0x36484b30d3a00, color
  0x2bc10ab184d82, color 0x4e428ab183d82, skip 1207, color 0x13b4212b09c04, skip 1367, color 0x9925a0564a81,
  color 0x9865e100a501, color 0x564a8ab183d82], branch [skip 255, skip 255, color 0x104a8ab183d82, skip 7, skip
  7, skip 7, color 0x10298c5203d82, color 0x584a8ad183c82, color 0x282b8c5201d82, color 0x204a8ad183d82, skip
  255, skip 255, color 0x184a8aba04582, color 0x384a8a8984582, color 0x204a8ab984582, color 0x384a8ad183d82, skip
  383, color 0x58c82b3152180, skip 1567, skip 1567, color 0x483a8ad184582, color 0x30c81b310ba00, skip 399, color
  0xcd1c5133a00, skip 639, color 0x2bca8c5261802, color 0x40c81b3452100, color 0x2bca8d51bc002, color
  0x2cab8d51dc002, skip 639, skip 639], branch [skip 7, skip 7, skip 7, color 0x164a8ad183d82, color
  0x5e4a8ad183c82, color 0x1a4d830152480, skip 259, color 0x524823315bc80, skip 259, color 0x2a4d830152480, color
  0x3e4a8a8984582, color 0x264a8ad183d82, color 0x3e4a8ad183d82, skip 383, color 0x5a482b3152180, skip 1567, skip
  1567, color 0x564a8ad183d82, color 0x251ad3a4c0283, skip 399, color 0xcc28ab183d82, skip 643, color
  0x424d008132480, color 0x113624bb09c04, color 0x2e4a8c51e3802, color 0x5e4a8ad1e3802, skip 643, skip 643],
  branch [skip 7, skip 7, skip 7, color 0x1a48533152580, color 0x51d48602c1a03, color 0x51d4860298a03, skip 263,
  color 0x55249e030d201, skip 267, color 0x384a8a9c84582, color 0x1a1d62b0ca01, color 0x1d4be3298203, color
  0x21d48602c1a03, skip 383, color 0x5a482b3152180, skip 1567, skip 1567, color 0x248533152180, color
  0x1dd48602c1a03, skip 399, color 0xac28ab183d82, skip 1695, color 0x32ca8a9ce3802, color 0x13189904ae404, color
  0x4248533152180, color 0x559c8602c5203, skip 1795, skip 1795], branch [skip 7, skip 7, skip 7, color
  0x1a921a030cd01, color 0x42921a030cd01, color 0x541cbaa2c0583, color 0x5c2ca998c0203, color 0x55149a830a501,
  color 0x384a8a9183d82, color 0x3c1cd2a2c0583, color 0x384a8a8984582, color 0x3c54bab041a03, color
  0x12921a030cd01, skip 383, color 0x5a482b3153980, skip 1567, color 0xc54baa041d83, color 0x22d2be2418283, color
  0x8428ab183d82, skip 1695, color 0x42d4bca418583, color 0x113621bb0ac04, color 0x4454bab298203, color
  0xa921a032cd01, color 0x290c6183d82, color 0x141cbaa2c0583], branch [skip 7, skip 7, skip 7, color
  0x29298c3403d82, color 0x414a8ab183c82, color 0x292c0c3183d82, color 0x292c0c3183d82, color 0x53061e648a501,
  color 0x3e4a8a9183d82, color 0x294a8ab183d82, color 0x384a8831c5582, color 0x394a8a8984582, color
  0x214a8ab183d82, skip 383, color 0x59482b30d2180, skip 1567, skip 1567, color 0x514a8ab183d82, skip 399, color
  0x49428ab183d82, color 0x194a8ab1c3802, color 0x294c0a89e3802, color 0x294a8bb1e4002, color 0x13621a050ca81,
  color 0xb061e600a501, color 0x514a8ab1c3802], skip 7, skip 7, skip 7, branch [color 0x61d21a048e501, color
  0x3854d19ac0203, color 0x854b99ac0203, color 0x394a8a8984582, color 0x41d21a058cd01, skip 383, skip 487, skip
  1567, skip 1567, color 0x854b99ac0203, color 0x2054b99ac0583, skip 399, skip 601, color 0x3054b992c0203, color
  0x4aa98c1503d82, skip 407, skip 634, skip 503, color 0x29298c64db802, color 0x514a8a81e3d82], branch [color
  0x45ca8ae183c82, color 0x64521a048e501, color 0x4021a1d8cd01, color 0xc9d3e52c0203, color 0x4c2a1a058e501,
  color 0x44d21a058cd01, skip 383, color 0x5e482b3142180, skip 1567, skip 1567, color 0xc9d3e52c0203, color
  0x2554be2298583, skip 399, skip 1753, color 0x2dc90ac183c82, color 0x50021a4b0d601, color 0x1dca8a81e3c82,
  color 0x561bd642c8203, skip 1753, color 0x2dc90a81e3c82, color 0x55ca8a81e3c82], branch [color 0x5d54b998c0203,
  color 0x324a8ae183d82, color 0x5821a1d8bd01, color 0x4b9cd652c0203, color 0x5bca8a8984582, color
  0x45d21a058bd01, color 0x59c82b0152180, skip 1567, skip 1567, color 0x1cd830152180, color 0x31cd8300d3a00, skip
  399, color 0x1cd833153a00, color 0x3554be1298203, color 0x53305094aa305, color 0x1330a13b29c04, skip 503, color
  0x1aa90c64d9802, color 0x1bca8a84e1d82], branch [skip 263, skip 263, skip 935, color 0x5d4b998c0203, color
  0x16021a1d8cd01, skip 383, color 0x2dc8233153980, skip 1567, skip 1567, color 0x5c8233153980, color
  0x2dd4b998c0203, skip 399, color 0x49061e1d0a281, skip 647, skip 647, skip 1207, color 0x45c8230c53900, color
  0x5c48233153980, color 0x45d2b998c8203, skip 647], branch [color 0x5654d2058e181, color 0x4e549a058e501, color
  0x56549a058bd01, color 0x562c9a058e501, color 0x16521a048e501, skip 383, skip 1567, skip 1567, color
  0x54823315b980, color 0x16549a050e281, skip 399, color 0x1d4e1e048a281, color 0x2b410ae183d82, color
  0x4e549a030e501, color 0x1b4a8ae183d82, color 0x152b1e048a501, color 0x26549a050e281, color 0x534a8ae183d82],
  branch [skip 383, color 0x20049e1d8a501, skip 1567, skip 1567, color 0x5d30a19b29404, color 0x2a54b99d40583,
  skip 399, color 0xbc28ab183d82, skip 651, skip 651, skip 1211, color 0x10ab52058c981, color 0x2bca8e01bc582,
  color 0x8021898acd01, skip 651], branch [skip 383, color 0x5d482b2952180, skip 1567, skip 1567, color
  0x2c8533152180, color 0x32c85330d3a00, skip 399, color 0x2cdd33153a00, skip 1803, skip 1803, skip 1607, color
  0x14ab1a058cd01, color 0x42c8533152180, color 0x61c8532953a00, skip 1703], branch [skip 383, color
  0x2acd830152180, skip 1567, color 0x2cd830152180, color 0x32cd03010ba00, skip 399, color 0x2cd833153a00, color
  0x29c902bc84582, color 0xc1321b1a8c04, color 0x12ab1a058bd01, color 0x42cd830152180, color 0x1cd832953a00, skip
  1703], branch [skip 383, color 0x4ba90b8984582, skip 1567, color 0x53ca8a8984582, color 0x2031a13b0c184, skip
  399, color 0x2bc8d28984582, color 0x2bc90a8984582, color 0x4bc28a8984d82, color 0x1bca8a89e4002, color
  0x2bca8b89e4002, color 0x2da8d409db802, color 0x2ba90c09e4802], branch [skip 383, color 0x4905ab2852180, skip
  1567, skip 1567, color 0x23d2be2041a83, skip 399, color 0xa428ab183d82, color 0x2a490ab984582, color
  0x5854be3298203, color 0x1a4a8a81e3d82, color 0x142b1a058cd01, color 0xc521a05acd01, color 0x2290c6183d82],
  branch [skip 383, color 0x59c82b28d2180, skip 1567, skip 1567, color 0xa1cbe52c0203, skip 399, color
  0x19621a050ca81, color 0x321cbe12c0203, color 0x5a1cbe52c0203, color 0x1bca8a81c3d82, color 0x212b1a058cd01,
  color 0x59521a058cd01, color 0x2bc90ae1c3802], skip 383, branch [skip 479, skip 479, skip 479, skip 399, skip
  479, color 0x35c82b3952180, skip 487, color 0x45c82b0952180, skip 487, color 0x35c82b2952180], skip 1567, skip
  1567, branch [skip 399, color 0xcc28ab183d82, color 0x38482b3152180, color 0x304d008132180, color
  0x548a8a81bc582, color 0x409d3e52c8203, color 0x2ca90c61bc802], branch [skip 399, color 0x2b481b30d3a00, color
  0x434d8080d3a00, color 0x121e213b0c184, color 0x4254be2298583, color 0x4254be2298583], skip 399, branch [skip
  1207, color 0x11ab1a050ca81, skip 1361, color 0x384a2b3153a00, color 0x50c28ab1e3802], branch [skip 2007, color
  0x43882b31d2100, color 0x43c82b3152180, color 0x2c290c01e3d82, skip 1407], branch [color 0x1cc28a81e3d82, color
  0x132b1a050ce01, color 0x54c28a81bcd82, color 0x55d4be4298203, skip 1411], branch [], branch [], branch [],
  branch [], branch [], branch []]

private def part140_208_8 (α : Type) (skip color : Nat → α) (branch : List α → α) : α :=
  branch [branch [color 0x2d398ab483982, color 0x53b49a930a501, color 0x1bb49e030a501, skip 7, skip 7, skip 7,
  skip 7, skip 209, color 0x1d3a8ab183d82, color 0x139e1e648a501, color 0x39c98d8e2501, color 0x2d3a8ab183d82,
  color 0x1a818cd033d82, color 0x383ad2b1e0d82, color 0x4639a5c8e501, color 0x13e21a5c8e501, skip 383, skip 383,
  skip 1567, skip 1567, color 0x4d3a8ab183d02, skip 1445, skip 399, color 0x4be31a048e501, color 0x52b98cb483d82,
  color 0x283a8cd4b1802, color 0x282bd4d1b0802, skip 593, skip 593, color 0x28290cd1b3802, color
  0x503a8ab1e3802], branch [skip 7, skip 7, skip 7, skip 7, skip 209, color 0x2a818cb4db982, skip 263, color
  0x55361e630ca01, skip 267, color 0x18298cb483982, color 0x3a9ad2b180d82, color 0x20a9acb483982, skip 341, skip
  383, skip 383, skip 479, skip 1567, skip 1567, color 0x213d33152180, color 0x3153d330dc200, skip 399, color
  0x4a9a8ab183d82, skip 495, skip 1695, color 0x1a9a8ab183d82, color 0x29a9acb480d82, skip 593, skip 593, skip
  1795, skip 1795], branch [skip 7, skip 7, skip 7, skip 7, skip 209, color 0x3d321a130cd01, color
  0x15361e1b0a501, color 0x55361a130cd01, color 0x38128ab183d82, color 0x28298cb483d82, color 0x3da984b480d82,
  color 0x2029d4b083d82, color 0x15321a5b0cd01, skip 383, skip 383, skip 479, skip 1567, color 0x4d2985b083d02,
  color 0x22bcbe2418283, color 0x48298cb483d82, skip 495, skip 1695, color 0x18298cb483d82, color
  0x28298c8c83d82, skip 593, skip 593, color 0xd361e100a501, color 0x52984b483d02], branch [skip 7, skip 7, skip
  7, skip 7, skip 209, color 0x3d325a018cd01, color 0x1531d2030c981, color 0x51b61a030cd01, color
  0x5d31d080ba181, color 0x29298cb483d82, color 0x192984b483d82, color 0x2129d4b083d82, color 0x11b21a030cd01,
  skip 383, skip 383, skip 479, skip 1567, color 0x6531d2030cd81, color 0x1531d2030ca81, skip 399, skip 495,
  color 0x44a90cb183d82, color 0xd31c2030bd01, color 0x29298c8c83d82, skip 593, skip 593, color 0x9b61a030cd01,
  color 0x51298cb483d82], branch [skip 7, skip 7, skip 7, skip 7, skip 209, color 0x18828ab1e3d82, color
  0x143656630a181, color 0x54349e630a501, color 0x38928ab183d82, color 0x28a98cb483d82, color 0x18a984b483d82,
  color 0x38a9d4b480d82, color 0x14321a5b0cd01, skip 383, skip 383, skip 479, skip 1567, skip 1567, skip 693,
  skip 399, color 0x48a98cb483d82, color 0x40a90cb183d82, color 0x18a98cb4e3802, color 0x28a98cb4e3802, skip 593,
  skip 593, color 0xc361e600a501, color 0x50a98cb4e3802], skip 7, skip 7, skip 7, skip 7, skip 209, branch [color
  0x11da5a650b981, color 0x23de1e648a501, color 0x1b95832952480, color 0x2ba98cb485582, color 0x5ba9d4b480d82,
  color 0x23a98cb485582, skip 383, skip 479, skip 1567, skip 1567, color 0x3013cd305a180, color 0x31958330d3a00,
  skip 399, skip 1298, skip 495, color 0x1a5bdbb80cd01, color 0x5864d38a9da03, color 0x503cbe0a9da03, skip 503,
  color 0xbda1a600cd01, color 0x1ba98cb485582], branch [skip 263, skip 263, skip 935, color 0x11e1e658a501, color
  0x121e1e658a501, skip 383, skip 383, skip 479, skip 1567, skip 1567, color 0x395a33153980, color
  0x111e1e650a281, skip 399, color 0x539233453900, skip 495, skip 647, skip 647, color 0x18298cb203d82, color
  0x40d123345b900, skip 593, skip 593, skip 647], branch [color 0x664d2558e181, color 0x22a98cb483d82, color
  0x1aa984b483d82, color 0x3aa9d4b480d82, color 0x15621a5c8e501, skip 383, skip 383, skip 1567, skip 1567, color
  0x311525305b980, color 0x223cbe3298583, skip 399, color 0x4d631a048e501, skip 495, color 0x4d3e1e600a501, color
  0x4d349e630a501, color 0x18298cd4b3802, color 0x20298c8cb3802, skip 593, color 0x52a98cb483d82], branch [skip
  383, skip 383, skip 479, skip 1567, skip 1567, color 0x53a98cb483d82, skip 693, skip 399, color
  0x4de35080ba181, skip 495, skip 651, skip 651, color 0x29a98cb483d82, color 0x2ba98c8c83d82, skip 593, skip
  593, skip 651], branch [skip 383, skip 383, skip 479, skip 1567, skip 1567, color 0x293d33152180, color
  0x3295d330d3a00, skip 399, color 0x4ce31a058e501, skip 495, skip 1803, skip 1803, skip 1607, color
  0x3cbcbe4298203, skip 593, skip 593, skip 1703], branch [skip 383, skip 383, skip 479, skip 1567, color
  0x293833152180, color 0x32938330d4200, skip 399, color 0x2b90555b2100, skip 495, color 0x41a904b483d82, color
  0x51a984b483d82, color 0x29a984b480d82, skip 593, skip 593, skip 1703], branch [skip 383, skip 383, skip 479,
  skip 1567, color 0x3d298c8c83d02, color 0x1d28d48c03d82, skip 399, color 0x4ba9d4b480d82, skip 495, color
  0x2bb952b180d82, color 0x53a9d4b480d82, skip 1609, skip 593, skip 593, color 0x3a954b180d82], branch [skip 383,
  skip 383, skip 479, skip 1567, skip 1567, skip 693, skip 399, color 0x4c631a058e501, skip 495, color
  0x42290cb183d82, color 0x5229d4b083d82, color 0x1a29d4b083d82, color 0x2a29d4b083d82, skip 593, color
  0x2290cb183d82], branch [skip 383, skip 383, skip 479, skip 1567, skip 1567, color 0x4b828ab1dbd02, skip 399,
  color 0x49621a058b501, skip 495, color 0x43a90cb183d82, skip 725, color 0x1ba98cb45b802, color 0x2ba98c8c5b802,
  skip 593, color 0x9621a580cd01], skip 383, skip 383, skip 479, skip 1567, skip 1567, branch [skip 399, color
  0x56631a050cd81, color 0x4b13ad305a180, color 0x4013833152180, color 0x2d298c8c83d82, skip 593, color
  0x5290cb183d82], branch [skip 399, color 0x51631a050ca81, skip 495, skip 1445, color 0x43158330d3a00, color
  0x29a8d48c03d82, skip 593, color 0x1a90cb403d02], skip 399, branch [skip 1200, skip 593, skip 593, color
  0x4a90cb183d82, color 0x54a98cb483d82], skip 495, branch [skip 2007, color 0x3cb92b31d2100, skip 593, skip 593,
  skip 1407], branch [color 0x1d298cb483d82, color 0x2d298c8c83d82, skip 593, skip 593, skip 1411], branch [],
  branch [], skip 593, skip 593, branch [], branch []]

private def part140_208_9 (α : Type) (skip color : Nat → α) (branch : List α → α) : α :=
  branch [branch [skip 255, skip 927, color 0x8328ad183c82, skip 7, skip 7, skip 7, skip 7, skip 7, color
  0x28338d5201c82, color 0x55c61e6485201, skip 255, skip 255, skip 257, color 0x3832d2d180c82, color
  0x2032d2d083c82, skip 369, skip 383, skip 383, color 0x5d142b3152180, skip 1567, skip 1567, color
  0x315d453042180, color 0x35141b30d3a00, color 0x40328ad183c82, color 0x3d014331c2100, skip 1745, skip 639,
  color 0x5141b3152400, color 0x45594331c2100, skip 1745, skip 1745, skip 639, skip 639], branch [color
  0x18951b3142480, color 0x2a449e1305201, color 0x1a449e030d201, skip 7, skip 7, skip 7, skip 7, skip 7, color
  0x2a838cb4e1d82, color 0x20951b3142580, color 0x244989885201, color 0x2b028ab9e5482, color 0x3a83881835482,
  color 0x3b028a89e5482, color 0x42449d5586201, color 0x3c21a258cd01, skip 383, skip 383, skip 1567, skip 1567,
  color 0x5382d2b0e3c82, color 0x35951b30c3a00, color 0x42838db1e5482, color 0x4a431e048d201, color
  0x1a838cb4e5582, color 0x1ab38c81e5582, color 0x2ab3d481e0d82, skip 1745, skip 1745, color 0xbc61a650c801,
  color 0x53028ab9e5482], branch [skip 7, skip 7, skip 7, skip 7, skip 7, color 0x1a15033142480, skip 259, color
  0x5215a33143c80, skip 259, color 0x2a15033142480, color 0x2b132481a9404, color 0x5b4e3a298503, skip 373, skip
  383, skip 383, color 0x5a152b3142180, skip 1567, skip 1567, color 0x4d02cab0bd582, color 0x4d0acab183d82, color
  0x65b4bca298503, color 0x53431e050ca01, skip 1745, skip 643, color 0x4215033142480, color 0x1134248311c04, skip
  1745, skip 1745, skip 643, skip 643], branch [skip 7, skip 7, skip 7, skip 7, skip 7, color 0x58328a9c83d82,
  color 0x2595433142580, color 0x63449d1506201, color 0x5a955b3142480, color 0x3c3486029d203, color
  0x29c1d61304a01, color 0x2082c8304bd82, color 0x3421e150ca01, skip 383, skip 383, color 0x5a152b3143980, skip
  1567, color 0x5a155b3043980, color 0x32155b30c3a00, color 0x53431e1504a01, skip 1745, skip 1695, color
  0x30328a9c83d82, color 0x14132100a9c04, skip 1745, skip 1745, color 0x5461e1304a01, color 0x143486029d203],
  branch [skip 7, skip 7, skip 7, skip 7, skip 7, color 0x2541d6030ba01, color 0x2205433143d80, color
  0x60449d5306201, color 0x1d41d6030ca01, color 0x4d41d6030ca01, color 0x394a82b184d82, color 0x4041d65304a01,
  color 0x11c21e030ca01, skip 383, skip 383, color 0x5a102b3143980, skip 1567, color 0x51028ab1bd482, color
  0x1541d2030ca81, skip 1601, skip 1745, color 0x51c01e030ca01, color 0xd61c6030ba01, color 0x29348a8983c82, skip
  1745, skip 1745, color 0x9c01e030ca01, color 0x514a8ab183d82], branch [skip 7, skip 7, skip 7, skip 7, skip 7,
  color 0x5034be0a98203, color 0x141e566304a01, color 0x64649d5306201, color 0x3e32d29083c82, color
  0x28828ab1e3c82, color 0x3882881865482, color 0x3882d2b1e0c82, color 0x14621a2304d01, skip 383, skip 383, color
  0x28810bb1e5482, skip 1567, skip 1567, skip 1845, color 0x40828ab1e3c82, color 0x54631e050ca01, color
  0x18828ab163c82, color 0x18b28a81e3c82, color 0x1614210329c04, skip 1745, skip 1745, color 0x41e566304a01,
  color 0x50b28a81e3c82], skip 7, skip 7, skip 7, skip 7, skip 7, branch [color 0x2015433142580, color
  0x52461e6483a01, color 0x1d15832942480, color 0x4c21a2583d01, color 0x5b82d2b1d8c82, color 0x5c21d558ba01, skip
  383, skip 487, skip 1567, skip 1567, color 0x195033142180, color 0x31950330c3a00, skip 1777, skip 2066, skip
  1745, color 0x2ab10c9c83d82, color 0x58b486029d203, color 0x50b4be4298203, skip 503, color 0xa1e56600ba01,
  color 0x1bb28a8559c82], branch [skip 263, skip 263, skip 935, color 0x1215432842580, color 0x1a154328c2580,
  skip 383, skip 383, color 0x5a152b3142180, skip 1567, skip 1567, color 0x594233153980, color 0x35924330c3a00,
  color 0x3a15433142580, color 0x5d81233453900, skip 1745, skip 647, skip 647, color 0x594233153c00, color
  0x5894233153c00, skip 1745, skip 1745, skip 647], branch [color 0x1595232cc3d80, color 0x4c61d5584a01, color
  0x3d02881835482, color 0x3b328a8985482, color 0x16421d5584a01, skip 383, skip 383, skip 1567, skip 1567, color
  0x515a33143980, color 0x15461e6482281, color 0x4d461e1485201, color 0x4e431d5486201, skip 1745, color
  0x20461d548a001, color 0x4e449d5306201, color 0x40c61d5483a01, color 0x50c61d6483201, skip 1745, color
  0x60c61d5584a01], branch [skip 383, skip 383, color 0x5844989885201, skip 1567, skip 1567, color
  0x53828ab1bd482, color 0x4b8acab183d82, color 0x43828ab1cbd82, color 0x4843189885201, skip 1745, skip 651, skip
  651, color 0x33b28a9c83d82, color 0x11b4210329c04, skip 1745, skip 1745, skip 651], branch [skip 383, skip 383,
  color 0x5d152b2942180, skip 1567, skip 1567, color 0x295d33142180, skip 1845, color 0x5ab28ac183c82, color
  0x54c31e050ca01, skip 1745, skip 1803, skip 1803, skip 1607, color 0x3cb4be4298203, skip 1745, skip 1745, skip
  1703], branch [skip 383, skip 383, color 0x2a95033142180, skip 1567, color 0x58155b2902180, color
  0x32950330c3a00, color 0x43b2829c85582, color 0x2d90335c2100, skip 1745, skip 2177, color 0x1b82883049d82,
  color 0x42d90335c2100, skip 1745, skip 1745, skip 1703], branch [skip 383, skip 383, color 0x2bb10b8985482,
  skip 1567, color 0x3d328a8983c82, color 0x4d30ca8983d82, color 0x43b28a8985482, color 0x1bb28a8985482, skip
  1745, color 0x2bb10a8985482, color 0x1d328a8c83d82, skip 1609, skip 1745, skip 1745, color 0x2bb14a81c8d82],
  branch [skip 383, skip 383, color 0x59152b2842180, skip 1567, skip 1567, color 0x4a028ab18bd82, color
  0x4202cab0cbd82, color 0x54431d050ca01, skip 1745, color 0x2a310ab985482, color 0x1a02cab0cbd82, color
  0x32329a9883c82, color 0x20b2ca81c8d82, skip 1745, color 0x4461d6504a01], branch [skip 383, skip 383, color
  0x59952b28c2180, skip 1567, skip 1567, color 0x61421a2584d01, color 0x50421e150ca01, color 0x49421e050b201,
  skip 1745, skip 2289, skip 1877, color 0x8421a258bd01, color 0x3a34be4298203, skip 1745, color 0x8421a250c801],
  skip 383, skip 383, branch [skip 479, skip 479, skip 479, skip 479, color 0x3d902b3142180, color
  0x35952b3942180, skip 487, color 0x45952b3142180, skip 487, color 0x35952b2942180], skip 1567, skip 1567,
  branch [color 0x45028ab1bd482, color 0x1d028ab1bd482, color 0x38152b3142180, color 0x4015033142180, color
  0x54b2ca81b8d82, skip 1745, color 0xe461a600cd01], branch [color 0x5c0ad2b183c82, color 0x21431a050ca81, skip
  1745, skip 2213, color 0x43150330c3a00, color 0x2cb0ca8983d82, skip 1745, color 0x1461e6504a01], branch [skip
  1199, skip 1199, skip 1745, skip 1999, color 0x54328a81cbd82], branch [skip 1200, skip 1745, skip 1745, color
  0xd031e600ca01, color 0x51ca8ab183d82], skip 1745, branch [skip 2007, color 0x43d92b31c2100, skip 1745, skip
  1745, skip 1407], branch [color 0x31b28a8549d82, color 0x51b2ca8548d82, skip 1745, skip 1745, skip 1411],
  branch [], branch [], skip 1745, skip 1745, branch [], branch []]

private def part140_208_10 (α : Type) (skip color : Nat → α) (branch : List α → α) : α :=
  branch [branch [skip 255, skip 927, color 0x8628ab183d82, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, color
  0x515e1e648a501, skip 255, skip 255, color 0x183a8ab205582, color 0x383aa2b180d82, color 0x203a8ab185582, color
  0x385a8ab183d82, skip 383, skip 479, skip 1567, skip 1567, color 0x31654c3402180, color 0x314d9b30d3a00, color
  0x5614b31d2100, skip 495, skip 639, color 0x283a8cb201d82, color 0x45614b31d2100, skip 1367, color
  0x2d0ba2b1dd002, skip 639, skip 639], branch [color 0x18cd9b3152480, color 0x3a349e130d201, color
  0x1bb49a030e501, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, color 0x139e56648a181, color 0x39cde150a181,
  color 0x2ae38cb185582, color 0x3ae384b481d82, color 0x383ad2b1e0d82, color 0x20e2d2b183d82, color
  0x5b9a5a148e501, skip 383, skip 1567, skip 1567, color 0xe5cb3152180, color 0x364d9b30d3a00, color
  0xe14b31d2100, color 0x4bb49e130a501, color 0x183a8ab1e5002, color 0x40e14b31d2100, color 0x40e5cb3152180,
  color 0xb9a5a14e5281, color 0xb9e5a100cd01, color 0x50628ab9b5002], branch [skip 7, skip 7, skip 7, skip 7,
  skip 7, skip 7, skip 259, color 0x535e1890ca501, skip 259, color 0x2a4d833152480, color 0x14324b9a9404, color
  0x3dcbe2298503, color 0x5b1a5890e4d01, skip 383, skip 479, skip 1567, skip 1567, color 0x31654d305a180, color
  0x3125cb30d3a00, color 0x4b5b1880e2501, skip 495, skip 643, color 0x424d833152480, color 0x12e4213b29c04, skip
  1371, color 0xb1a5090e4a81, skip 643, skip 643], branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip
  263, color 0x65349d130e201, skip 267, color 0x3d8c86029d203, color 0x433b2104a9c04, color 0x385cbe3298203,
  color 0x5d321e130ca01, skip 383, skip 479, skip 1567, skip 1567, color 0x265cb3152180, color 0x3125cb30d3a00,
  color 0x3a604b355a100, skip 495, skip 1695, color 0x2ab28c9c83d82, color 0x42614b355a100, color
  0x4265cb3152180, color 0xd321a1364a81, skip 1795, skip 1795], branch [skip 7, skip 7, skip 7, skip 7, skip 7,
  skip 7, color 0x6031d2130c981, color 0x5034da1309d01, color 0x531d2130c981, color 0x4d31da030cd01, color
  0x3b44d60a98203, color 0x4531da030cd01, color 0x11b21a030cd01, skip 383, skip 479, skip 1567, color
  0x2604b3153980, color 0x36204b30d3a00, skip 495, skip 1697, color 0xd31c2030bd01, color 0x4146213b29e04, color
  0x42604b3153980, color 0x2531d2030ca81, color 0xd31da100cd01, color 0x10dcbe4298203], branch [skip 7, skip 7,
  skip 7, skip 7, skip 7, skip 7, color 0x141e52630c981, color 0x54361a130cd01, color 0x38e28a9183d82, color
  0x28e28ab183d82, color 0x38e282b185582, color 0x3de28a8985582, color 0x5c321a130cd01, skip 383, skip 479, skip
  1567, skip 1567, color 0x30a5cb3053a00, color 0x48e28ab182582, color 0x28e10ab183d82, color 0x18e28ab183d82,
  color 0x1646213b29c04, color 0x4165cb3052180, color 0xc1a521364a81, color 0xc361e100a501, color
  0x50e28ab183d82], skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, branch [skip 263, skip 263, skip 935, color
  0x11e5d650a181, color 0x5e1a5a150c981, skip 383, skip 479, skip 1567, skip 1567, color 0x265cb3152180, color
  0x35e24b30d3a00, color 0x2614b3452100, skip 495, skip 647, skip 647, color 0x91e42650b981, color
  0x40e14b3452100, skip 1367, color 0x5c624b3153a00, skip 647], branch [color 0x61cdd150a181, color
  0x1a43393ca9c04, color 0x56649a158bd01, color 0x561cda118e501, color 0x5a1e5e148a501, skip 383, skip 1567, skip
  1567, color 0x314d26305b980, color 0x35624b10dba00, color 0x4d1e5a048b501, skip 495, color 0x4d1e5a100cd01,
  color 0x4d361a130cd01, color 0xd1e46148a501, color 0x1264393b29c04, color 0xd1a5a14e5281, color
  0x651e5e148a501], branch [skip 383, skip 479, skip 1567, skip 1567, color 0x5d6422b9b1404, color
  0x2541a2bc31184, color 0x501b5a150c981, skip 495, skip 651, skip 651, color 0x3642139ab404, color
  0x11e4213b29c04, skip 1371, color 0x18621a150ca81, skip 651], branch [skip 383, skip 479, skip 1567, skip 1567,
  color 0x565cb2952180, color 0x3565cb28d3a00, color 0x3ae04b355a100, skip 495, skip 1803, skip 1803, skip 1607,
  color 0x42e14b355a100, color 0x4565cb2952180, color 0x61cdd32953a00, skip 1703], branch [skip 383, skip 479,
  skip 1567, color 0x58654b2902180, color 0x32cd8330d3a00, color 0x2c90335d2100, skip 495, color 0x29b902b385582,
  color 0x5944be0a98203, color 0x42c90335d2100, color 0x42cd833152180, color 0x1cd832953a00, skip 1703], branch
  [skip 383, skip 479, skip 1567, color 0x583c2629b1404, color 0x30e5cb2953a00, color 0x18635a118cd01, skip 495,
  color 0x2bb952b180d82, color 0x52864d990a305, skip 1609, color 0x10436239a9404, color 0x2dd8d28983d82, skip
  1705], branch [skip 383, skip 479, skip 1567, skip 1567, color 0x31654b2883a00, color 0x1614b2852100, skip 495,
  color 0x42290cb183d82, color 0x62864dd18a305, color 0x200cbcb298583, color 0x41614b2852100, color
  0x81a5a1564a81, color 0xc1e5e100a501], branch [skip 383, skip 479, skip 1567, skip 1567, color 0x1e5cb28d2180,
  color 0x1e14b28d2100, skip 495, color 0x1de25a100cd01, color 0x4db21a130cd01, color 0x1bda8ab183d82, color
  0x41e14b28d2100, skip 1371, color 0xd9a5a100cd01], skip 383, skip 479, skip 1567, skip 1567, branch [color
  0x36149b052100, color 0x384dab3152180, color 0x465cb3052180, color 0x436149b052100, color 0x1b65c9b053a00,
  color 0xe1e5a100cd01], branch [color 0x3614b30d2100, skip 495, color 0x2b4d9b30d3a00, color 0x434d8330d3a00,
  color 0x43614b30d2100, skip 1371, color 0x91e52100ca81], branch [skip 1200, skip 1367, color 0x25631a050ca81,
  color 0x81b5a100cd01, color 0x4264213b29e04], skip 495, branch [skip 2007, color 0x43c92b31d2100, skip 1367,
  color 0xd1a5a1064a81, skip 1407], branch [color 0x15e4bc8a98203, color 0x1464213b29e04, skip 1371, color
  0xc9a521364a81, skip 1411], branch [], branch [], branch [], branch [], branch [], branch []]

private def tree140_208 (α : Type) (skip color : Nat → α) (branch : List α → α) : α :=
  branch [skip 36, skip 799, skip 799, (part140_208_0 α skip color branch), (part140_208_1 α skip color branch),
  (part140_208_2 α skip color branch), (part140_208_3 α skip color branch), (part140_208_4 α skip color branch),
  (part140_208_5 α skip color branch), (part140_208_6 α skip color branch), (part140_208_7 α skip color branch),
  (part140_208_8 α skip color branch), (part140_208_9 α skip color branch), (part140_208_10 α skip color branch),
  branch [skip 255, skip 255, skip 927, branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, color
  0x20828ad183d82, skip 255, skip 255, skip 255, color 0x3882d2d180d82, color 0x38828ad183d82, skip 383, skip
  383, skip 479, skip 1567, skip 1567, color 0x30d59b3103a00, color 0x28828cd183d82, color 0x38081b3452100, color
  0x28838ab185582, color 0x28ba8cd261802, color 0x2883d2d180a02, color 0x28ba8cd1e3802, color 0x58ba8ad1e3802,
  skip 639, skip 639], branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, color 0x535c9e610a501,
  skip 255, skip 255, skip 257, color 0x3902d2b180d82, color 0x21028ab183d82, skip 383, skip 383, skip 479, skip
  1567, skip 1567, color 0x49028ab183d02, color 0x29028cb183d82, color 0x39501b30d2100, color 0x29028cb183d82,
  color 0x19028ab183d82, color 0x41559b30d2100, color 0x293a8cb1bd002, color 0x29538ab1dd002, skip 639, skip
  639], skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, branch [skip 255, skip 255, skip 255, color
  0x3a02d2d180d82, color 0x3a028ad183d82, skip 383, skip 383, skip 1567, skip 1567, color 0x3155a43403980, color
  0x31521b30d3a00, color 0x2a028cd183d82, color 0x155a331d3900, skip 751, skip 1489, skip 639, color
  0x2b028cd201d82, color 0x4155a331d3900, color 0x5424d39098283, skip 639], skip 255, skip 255, branch [skip 383,
  skip 383, color 0x2ad5833152180, skip 1567, color 0x355842932180, color 0x5b1d0428b3a00, skip 255, skip 255,
  color 0x29c283ba05582, color 0x9ba82b203d82, skip 255, skip 255, skip 255, color 0x19d042933a00, skip 255],
  branch [skip 383, skip 383, color 0x3b8152d180d82, skip 1567, color 0x3d028a8983d02, color 0x60d59c2933a00,
  color 0x4382d2d180d82, color 0x4b82d2d180a02, color 0x2b82d3d180d82, color 0xb82d2b180d82, skip 639, skip 1609,
  color 0x2bbad4d1b8802, color 0xdba8ad1db802, skip 639], branch [skip 383, skip 383, skip 479, skip 1567, skip
  1567, color 0x31559b2883a00, color 0x2a028cd183d82, color 0x1559c2832100, color 0x2a028cd183d82, color
  0xa028ab183d82, skip 639, color 0x3202d2b881d82, color 0x41559c2832100, color 0x5a3a8ad18b802, skip 639],
  branch [skip 383, skip 383, skip 479, skip 1567, skip 1567, color 0x5c521a590ce01, color 0x2b828cd183d82, color
  0x39d01b28d2100, color 0x2b828cd183d82, color 0xb828ab183d82, skip 639, color 0x2bba8cd259802, color
  0x41d59c28b2100, color 0x2bba8cd1db802, skip 639], skip 383, skip 383, branch [skip 479, skip 479, skip 479,
  skip 479, skip 479, skip 479, skip 479, skip 479, skip 479, skip 479, skip 479], skip 1567, skip 1567, branch
  [color 0x44828ad183d82, color 0x1d59c3832100, color 0x31959b3854200, color 0x4055833152180, color
  0x41d59b3402100, color 0x31d59b1903a00, skip 639], branch [color 0x30d59c3935200, color 0x3b501b30d2100, color
  0x1b0d1b310ba00, color 0x409d833153a00, color 0x43559b30d2100, color 0x43559b30d3a00, skip 639], branch [skip
  1199, skip 1199, color 0x455a1a150ca81, skip 639, skip 639], branch [skip 1200, color 0x43d01b3452100, color
  0x255b1a050ca81, skip 639, skip 639], branch [skip 1207, color 0x418d1c3c32100, skip 1359, skip 639, skip 639],
  branch [color 0x18828ab183d82, color 0x41559c3935200, skip 1361, skip 639, skip 639], skip 639, branch [],
  branch [], branch [], branch [], skip 639, skip 639], branch [branch [skip 7, skip 7, skip 7, skip 7, skip 7,
  skip 7, skip 7, skip 7, skip 259, color 0x298d833152480, color 0x3e02d2d1e0d82, color 0x118d9b2852480, color
  0x1a0d1b295a480, skip 383, skip 383, skip 1567, skip 1567, skip 739, skip 1477, color 0x618d1d3932480, color
  0x39881b34d2100, color 0x218d9b3152480, color 0x418d833152480, color 0x418d9b34d2100, color 0x418d9b3152480,
  color 0x5e028ad1e3802, skip 643, skip 643], branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7,
  skip 7, skip 267, color 0x282b8cbc81d82, color 0x29abd4bc80d82, color 0x3a49d530e201, color 0x29ab8cbc05582,
  skip 383, skip 383, skip 1567, skip 1567, skip 1891, skip 2245, skip 1599, color 0x3a085331d2100, color
  0xa828ab1e3d82, color 0xd249e3b0d201, color 0x420dd331d2100, color 0x420dd33152180, color 0xd3a1a234d281, skip
  1795, skip 1795], branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, color
  0x5a0d9b2953c80, color 0x4d3c9a930a501, color 0x2d3c9a930a501, color 0x53c9a930a501, color 0x3a44be1298203,
  skip 383, skip 383, skip 1567, color 0x653c9a930a501, color 0x32651b310ba00, color 0x20d1e3db4100, color
  0x620d9b3153a00, color 0xabc9a130bd01, color 0x282b8c89e5002, color 0x4424be1298203, color 0x22bc9a130d281,
  skip 2183, color 0x502b8cb9e5002], branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7,
  color 0x1d3c9e030a501, color 0x49bc9a030e501, color 0x194a883864d82, color 0x41bc9e030a501, color
  0x11ba1a030cd01, skip 383, skip 383, skip 1567, color 0x61bc9a030e501, color 0x32081b3153a00, skip 1601, color
  0x20d9b3153a00, color 0x9bc9a030bd01, color 0x29038a89e4802, color 0x294a8b81e4d82, color 0x21bc9a030d281,
  color 0x9bc9a030e501, color 0x51028ab9e4802], branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7,
  skip 7, color 0x33c9e1d8a501, color 0x29028ab1e3d82, color 0x392b84b401d82, color 0x3902d2b1e0d82, color
  0x210ad2b183d82, skip 383, skip 383, skip 1567, skip 1567, color 0x493a8ab183d82, color 0x41028ab1e3d82, color
  0x294b8ab184d82, color 0x19028ab1e3802, color 0x2903d2b1e0802, color 0x29028cb1e3802, color 0x59028ab1e3802,
  color 0xb3c9e600a501, color 0x51028ab1e3802], skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7,
  branch [skip 383, skip 383, skip 1567, skip 1567, skip 747, color 0x103c9e1d0a281, color 0x483cc6150a181, color
  0x483b1e1c8a501, color 0x283c9e1d8a501, skip 651, color 0x83c9a1d8bd01, color 0x2b838a89e5002, skip 763, color
  0x83a1898cd281, skip 651], branch [skip 383, skip 383, skip 1567, skip 1567, skip 1899, color 0x350d9b2953a00,
  color 0x44bc9e158a501, color 0x3a885331d2100, color 0x1dbc9e4d0a281, skip 1803, skip 1607, color
  0x428dd331d2100, skip 1915, color 0x628d9b1953a00, skip 1703], branch [skip 383, skip 383, skip 1567, color
  0x5a8d033102180, color 0x328d833153a00, color 0x41ab84bc85582, color 0x28d8331d2100, color 0xbab84b481d82,
  color 0x58a4be1298203, color 0x428d8331d2100, color 0x428d833152180, color 0x28d831953a00, skip 1703], branch
  [skip 383, skip 383, skip 1567, color 0x4d3a8a8983d82, color 0x308d9b2953a00, color 0x43828a89e5582, color
  0x183b1e2c8a501, color 0xb82d2b1e0d82, color 0x503521b9a9404, skip 1609, color 0x5d3c9e2d8a501, color
  0x2d80d289db802, skip 1705], branch [skip 383, skip 383, skip 1567, skip 1567, color 0x310d9b2853a00, color
  0x403c9e158a501, color 0x10d9b2852100, color 0x183c9d558a281, color 0x483c9d530a601, color 0x8449e3d8a501,
  color 0x410d9b2852100, color 0x83a1a55ce281, color 0x2a010ab9e5002], branch [skip 383, skip 383, skip 1567,
  skip 1567, color 0xa24be1298203, color 0x53c4aa1218583, color 0x493a1a048b501, color 0xb828ab1e3d82, color
  0x1244ba5298583, color 0x5224bc9298203, color 0x213b1a2c8e501, color 0x2bba8c81e3d82, color 0x2b810ae1db802],
  skip 383, skip 383, skip 1567, skip 1567, branch [color 0x10c4aa2118583, color 0x18d9b3052100, color
  0x318d9b3854200, color 0x431d00b102180, color 0x418d9b3052100, color 0x318d9b1853a00, color 0x2c810ae1bd002],
  branch [color 0xb659b30d3a00, color 0x30d9b3153a00, color 0x408d833153a00, color 0x430d9b3153a00, color
  0x430d9b3153a00, color 0x5a44ba2118283], branch [skip 1199, skip 1199, color 0x44ba1a148d281, skip 1999, color
  0x54028ab9e5002], branch [skip 1200, color 0x23ca8a81bcd82, color 0x24bb1a048d281, color 0x380da331d3900, color
  0x52838ab9e4802], branch [color 0x18828ab1e3802, color 0x410d9b3153a00, skip 1361, color 0x9be1a600ca81, color
  0x430d9b2953a00], branch [color 0x15a4bcc118203, color 0x65a4be1298203, color 0x45a4be3118203, color
  0x45c4ba2118283, skip 1411], branch [], branch [], branch [], branch [], branch [], branch []], branch [skip 7,
  skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 259, branch [skip 383, skip 383, color
  0x2aa5833152180, skip 1567, color 0x5aa5033102180, color 0x32cd8330d3a00, skip 659, skip 1332, color
  0x2be2885039d82, color 0x2295053db2480, skip 643, color 0x42a58334d2100, color 0x42a5833152180, color
  0x1cd832953a00, skip 643], branch [skip 383, skip 383, color 0x381324b9a9404, skip 1567, color 0x4bd28a8985582,
  color 0x2011a4bb29184, skip 1331, skip 660, color 0x2be2d3d180d82, color 0x811a4bb29184, skip 643, skip 1609,
  color 0x435ce3a298503, color 0x4534e3a298503, skip 643], branch [skip 383, skip 383, skip 479, skip 1567, skip
  1567, color 0x205ce3a298503, color 0x603cbca298503, color 0x4c331e058a501, skip 755, skip 1493, skip 643, color
  0x42a5033102480, color 0x385cd3b298203, color 0x405cd3b298203, skip 643], branch [skip 383, skip 383, skip 479,
  skip 1567, skip 1567, color 0x59521a5b0ce01, color 0x2bc28cd183d82, color 0x315a1a030cd01, skip 1491, skip 757,
  skip 643, color 0x41a58328d2480, color 0x213318d8a4d01, color 0x43dce3a298503, skip 643], skip 383, skip 383,
  branch [skip 479, skip 479, skip 479, skip 479, skip 479, skip 479, skip 479, skip 479, skip 479, skip 479],
  skip 1567, skip 1567, branch [color 0x60dcbca298503, color 0x56331a050cd81, skip 1475, skip 643, color
  0x4025833152180, color 0x54d2d281b8d82, color 0x40dd63a498283, skip 643], branch [color 0x2a5cbca298503, color
  0x51331a050ca81, skip 1477, skip 643, color 0x434d8330d3a00, color 0x1211a4bb2c184, color 0x425ce3a298503, skip
  643], branch [skip 1199, skip 1199, color 0x41d242130ca81, skip 643, skip 643], branch [skip 1200, color
  0x54b31e050a581, color 0x25331a050ca81, skip 643, skip 643], branch [skip 1207, color 0x645be3a298503, skip
  1359, skip 643, skip 643], branch [color 0x245cbc8a98503, color 0x645bd3a498283, skip 1361, skip 643, skip
  643], skip 643, branch [], branch [], branch [], branch [], skip 643, skip 643], branch [skip 7, skip 7, skip
  7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, branch [skip 383, skip 383, color 0x2d25832952180,
  skip 1567, color 0x5d25032902180, color 0x355d8328d3a00, skip 1599, skip 2100, color 0x5aa5833152180, color
  0xa828cb183d82, skip 1695, color 0x182a8a8983d82, color 0x4525832952180, color 0x1dd832953a00, skip 1703],
  branch [skip 383, skip 383, color 0x6525ab2952180, skip 1567, color 0x525d32952180, color 0x352dd330d3a00, skip
  1599, skip 1812, color 0x5d25d30952180, color 0xbaad2b180d82, skip 1695, skip 1607, color 0x4525d32952180,
  color 0x2da8d289db802, skip 1703], branch [skip 383, skip 383, color 0x5d252b2902180, skip 1567, skip 1567,
  color 0x312dd33083a00, skip 1599, color 0x125d32852100, skip 1907, color 0xa2a8ab183d82, skip 1695, color
  0x322a9a9883d82, color 0x4125d32852100, color 0x4384be3298203, skip 1795], branch [skip 383, skip 383, color
  0x61a5ab28d2180, skip 1567, skip 1567, color 0x1a5d328d2180, skip 1599, color 0x39a05328d2100, color
  0x59a5d3290a180, skip 1909, skip 1695, color 0x33aa8a9c5b802, color 0x41a5d328d2100, color 0x41a5d328d2180,
  skip 1795], skip 383, skip 383, branch [skip 479, skip 479, skip 479, skip 479, skip 479, skip 479, skip 487,
  skip 487, skip 487, skip 1795], skip 1567, skip 1567, branch [skip 1599, color 0x325d1b052100, skip 2243, skip
  1695, color 0x4025833152180, color 0x4325d1b052100, color 0x5084be4298203, skip 1795], branch [skip 1599, color
  0x3b205330d2100, skip 2245, skip 1695, color 0x11dc8482c0a03, color 0x4325d330d2100, color 0x4325d330d2180,
  skip 1795], skip 1599, branch [skip 1200, color 0x13a0533152180, color 0x559b8602c1a03, skip 1795, skip 1795],
  branch [skip 1207, color 0x3da5d30952180, skip 1359, skip 1795, skip 1795], branch [color 0x18aa8ab183d82,
  color 0x645b86029d203, skip 1361, skip 1795, skip 1795], skip 1695, branch [], branch [], branch [], branch [],
  skip 1795, skip 1795], branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7,
  skip 7, branch [skip 383, skip 383, color 0x22b49e100a501, color 0x5a99d2130ce01, color 0x1299d2130ca81, color
  0x1ab31a058cd01, color 0x2bda838985582, color 0x4a99d2130ca81, skip 1695, skip 1607, color 0x2b828c89bd002,
  color 0x2299d2130ca81, skip 1703], branch [skip 383, skip 383, color 0x6125ab2853980, skip 1567, color
  0x2044be2298583, color 0x4c331e058a501, color 0x5044be3298203, color 0xa028ab183d82, skip 1695, color
  0x43acbcb018a03, color 0x3844be3298203, color 0x4044be3298203, skip 2183], branch [skip 383, skip 383, color
  0x61a5ab28d3980, skip 1567, color 0x5c521a130cd01, color 0x31521a030cd01, color 0x53c4be2298583, color
  0xb828ab183d82, skip 1695, color 0x53a4bcc298203, color 0x53a4be4298203, color 0x43a4be3298203, skip 2185],
  skip 383, skip 383, branch [skip 479, skip 479, skip 479, skip 479, skip 487, skip 487, skip 487, skip 487],
  skip 1567, branch [color 0x18c3ae2498583, color 0xc828ab183d82, skip 1695, color 0x45a5033103980, color
  0x54828a8983d82, color 0x40acbe2418283, skip 2183], branch [color 0x54931a050ca81, color 0x522cbe2418283, skip
  1695, color 0x43258330d3a00, color 0x29331a150ce01, color 0x4244be2298583, skip 2185], branch [skip 1200, color
  0x41c3ae3498203, color 0x25331a050ca81, skip 2183, color 0x11abd64498203], branch [skip 1207, color
  0x652bd64498203, skip 1359, skip 2183, color 0x1544be2298583], branch [color 0x4625833153a00, color
  0x642cbe2418283, skip 1361, skip 2185, color 0x50828ab183d82], skip 1695, branch [], branch [], branch [],
  branch [], branch [], branch []], branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip
  7, skip 7, skip 7, skip 7, branch [skip 383, skip 383, skip 487, skip 1567, color 0x1451d2030ca81, skip 1601,
  color 0x505cbe3298203, color 0x4c51d2030ca81, skip 1695, color 0xc51c2030bd01, color 0x385cbe3298203, color
  0x2451d2030ca81, color 0xc51e2030cd01], branch [skip 383, skip 383, color 0x59a02b28d3980, skip 1567, color
  0x591a1a030cd01, skip 1601, color 0x1a34be52c0203, color 0x194a1a030d281, skip 1697, color 0x91a1a030bd01,
  color 0x211b1a058cd01, color 0x591a1a030cd01, color 0x91a1a030cd01], skip 383, skip 383, branch [skip 479, skip
  479, skip 479, skip 479, skip 487, skip 487, skip 487, skip 487], skip 1567, branch [skip 1599, color
  0x4e51d2030ca81, skip 1695, color 0x4025830153980, color 0x54928a89bc802, color 0x2651d2030ca81, color
  0x851e2030cd01], branch [skip 1601, color 0x2951d2030ce01, skip 1697, color 0x43258300d3a00, color
  0x291b1a050ce01, color 0x5151d2030ca81, color 0x951d2030ca81], skip 1601, branch [skip 1207, color
  0x6534be4298203, skip 1359, color 0x3aa0233153980, color 0x3c928a81bcd82], branch [color 0x4025833153a00, color
  0x618bd642c8203, skip 1361, color 0x3825ab3153a00, color 0x50928ab183d82], skip 1697, branch [], branch [],
  branch [], branch [], branch [], branch []], branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7,
  skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, branch [skip 383, skip 383, skip 479, skip 1567, skip 1567,
  color 0x229d394200a89, color 0x31421a030cd01, color 0x438a8ab183d82, color 0x5821d04b10a06, color
  0x1b8a8a81e3d82, color 0x21431a2d8cd01, color 0x2b8a8c81e3d82, color 0x2b890ae1db802], skip 383, skip 383, skip
  479, skip 1567, skip 1567, branch [color 0x1a11a63b29404, color 0x51431a050ca81, color 0x2b0d9b3053a00, color
  0x430d033103a00, color 0x4261a1132e184, color 0x1261c23b29184, color 0x10a8ae183d82], branch [skip 1199, skip
  1199, color 0x41c242130ca81, skip 1999, color 0x540a8a81e3d82], branch [skip 1200, color 0x248a8a81e3d82, color
  0x25431a050ca81, color 0x2890ae183d82, color 0x548a8a81e3d82], branch [color 0x1b0a8a81e3d82, color
  0x80a8ab1e3d82, skip 1361, color 0x1c61a630ca81, color 0x500a8ab1e3d82], branch [skip 2007, color
  0x2c090a81e3d82, color 0x439dab3052180, color 0x2c090a81e3d82, skip 1407], branch [], branch [], branch [],
  branch [], branch [], branch []], branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip
  7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 383, skip 383, skip 479, skip 1567, skip 1567, branch [color
  0x44928ab183d82, color 0x4d128ab183d82, color 0x3815ab30d2180, color 0x40158330d2180, color 0x5492d2b1b8802,
  color 0x5c928ab18b802, color 0x8461e630a501], branch [skip 1199, skip 1199, color 0x41ca42130ca81, skip 1999,
  color 0x54128ab183d82], branch [skip 1200, color 0x24928ab1bd002, color 0x134a1a030ca81, color 0x3815a320d3900,
  color 0x164b1a058cd01], branch [skip 1207, color 0x6524be4288203, skip 1359, color 0x3a95a320d3980, color
  0x3a928cb1e3802], branch [skip 2007, color 0x3a959b30d2100, color 0x4395ab30d2180, color 0x28c152b1db802, skip
  1407], branch [], branch [], branch [], branch [], branch [], branch []], skip 7, skip 7, skip 7, skip 7, skip
  7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 383, skip 383, branch
  [skip 479, skip 479, skip 479, skip 479, skip 479, skip 479, skip 479, skip 7, skip 7, skip 7, skip 7], skip
  1567, skip 1567, branch [branch [skip 1199, color 0x45621a150ca81, skip 1999], branch [skip 7, color
  0x25631a050ca81, color 0x3835a1b053900], branch [skip 7, skip 7, color 0x2345ab3852180], branch [skip 7, skip
  7, skip 7], skip 7, skip 7, skip 7, skip 7], branch [branch [skip 1199, skip 1199, skip 1999], branch [skip 7,
  color 0x54931e050a281, color 0x3835a330d3900], branch [skip 7, skip 7, color 0x3ab5a330d3980], branch [skip 7,
  skip 7, skip 7], skip 7, skip 7, skip 7, skip 7], branch [skip 1199, skip 1199, branch [], skip 1999, branch
  []], branch [skip 7, branch [], branch [], branch [], branch []], branch [skip 7, skip 7, skip 1359, branch [],
  branch []], branch [skip 7, skip 7, skip 7, branch [], branch []], branch [skip 7, skip 7, skip 7, skip 7, skip
  1407], branch [skip 7, skip 7, skip 7, skip 7, skip 7], skip 7, skip 7, skip 7, skip 7, skip 7, skip 7]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
private def cert140_208 := need_of_pair_third (140,208) tree140_208 (by
  rw [thirdPool_eq]
  decide +kernel)

private def part140_328_0 (α : Type) (skip color : Nat → α) (branch : List α → α) : α :=
  branch [skip 111, skip 111, branch [skip 255, skip 7, skip 7, color 0x2a820c8cc3d82, skip 111, skip 111, color
  0x2b820a8c13d82, skip 799, skip 367, skip 367, skip 255, skip 255, skip 799, skip 367, skip 383, skip 383, skip
  799, skip 479, skip 1665, skip 799, skip 483, color 0x1da943150e201, color 0xadbb318a100, skip 1743, skip 639,
  color 0x33d20a9c63802, color 0x40adbb318a100, skip 1743, skip 1743, skip 639, skip 639], branch [color
  0xdac9b310a480, skip 7, skip 7, color 0x52820a89c3d82, skip 111, skip 111, color 0x23acdb050aa01, color
  0x25ad9b310a580, color 0x32840ae1a3d82, color 0x5d120602c1a03, color 0x5dac9b310a480, color 0x4a3db2838d201,
  color 0x2a2db60509a01, color 0x4255b2850e201, skip 383, skip 383, skip 479, skip 1665, skip 1567, skip 483,
  skip 1599, skip 1743, color 0x4a335a850e201, skip 1607, color 0x40adbb318a100, skip 1743, skip 1743, color
  0x5d1206029da03, color 0x13a5b2850a601], branch [color 0xcad9b310a480, color 0x5431d2830e201, skip 7, skip 7,
  skip 111, skip 111, skip 111, color 0x2b820a8813d82, color 0x212dbb318a580, color 0x52800a89e3d82, color
  0x52800ab423d82, color 0x595cbb298a480, color 0x43aa04b483d82, color 0x3a8252b060d82, color 0x228c02b083d82,
  skip 383, skip 383, skip 1567, skip 479, skip 1567, skip 483, color 0x41e132950e201, color 0x12dbb318a100,
  color 0x1a9202b403d82, color 0x2820a9863d82, color 0x412dbb318a100, skip 1743, skip 1743, color 0x2800ab463d82,
  color 0x2820ab463d82], branch [skip 7, skip 7, skip 979, skip 111, skip 111, color 0xa29bb30d2480, skip 259,
  color 0x8aca3210bc80, skip 371, color 0x281202d403d82, skip 259, color 0xa2cbb310a480, skip 371, skip 383, skip
  383, skip 1567, skip 479, skip 1665, skip 1567, skip 483, color 0x5a2cb8b8b2480, color 0x22cbd38b2100, skip
  1743, skip 643, color 0x22cb8d0b2480, color 0x422cbd50b2100, skip 1743, skip 1743, skip 643, skip 643], branch
  [skip 7, skip 7, color 0x11ab5d050aa01, skip 111, skip 111, color 0x29020a8c13d82, color 0x222dcb310bd80, color
  0x62b35a8509a01, color 0x51b35a848d201, color 0x4531d2830e201, color 0x5a5cbb290c480, color 0x49b35a850e201,
  color 0x41b35a850e201, skip 383, skip 383, skip 1567, skip 479, skip 1665, skip 483, skip 1599, skip 1743, skip
  1695, color 0x9b342850ba01, color 0x2c920a8c63802, skip 1743, skip 1743, color 0x9b35a850e201, color
  0x11b35a850e201], skip 7, skip 7, branch [skip 111, skip 111, skip 111, skip 111, color 0x10acbdd8b2480, color
  0x4955b2ad0e201, skip 383, skip 1567, skip 479, skip 1665, skip 1567, skip 483, skip 111, skip 111, skip 111,
  color 0x2a820c0c63d82, color 0x49335aad0e201, skip 111, skip 111, skip 111, color 0x2820c0c63d82], skip 111,
  skip 111, branch [skip 807, color 0x32820a8c13d82, color 0x18acbb30d2480, color 0x42820a8c93d82, color
  0x22840a8c93d82, skip 383, skip 1567, skip 479, skip 1665, skip 1567, skip 483, color 0x42820a8c13d82, skip
  1776, skip 1743, color 0x2a820a8c13d82, color 0x1a820a8c13d82, skip 407, skip 503, color 0x5e523e4298203, color
  0x2820a8c13d82], branch [skip 263, skip 263, skip 807, skip 383, skip 383, skip 807, skip 479, skip 1665, skip
  807, skip 483, color 0xa2dbb310a580, color 0x22dbb340a100, skip 1743, skip 647, skip 647, skip 807, skip 807,
  skip 807, skip 807, skip 647], branch [color 0xbaca3310c480, color 0x42820a89e3d82, color 0xa840ae1a3d82, skip
  383, skip 383, skip 479, skip 1665, skip 1567, skip 483, skip 1599, color 0x1a820a89e3d82, skip 1743, color
  0x1a820a8c63d82, color 0x4e235aad0a601, skip 1607, skip 1743, skip 1743, color 0x1625b2ad0a601], branch [color
  0x13aca5d8b3c80, color 0x232a886423d82, color 0x5655b2ac89a01, skip 383, skip 383, skip 1567, skip 1665, skip
  1567, skip 483, color 0x1d2943148d201, color 0x2b040ae4a3d82, skip 1743, skip 1871, skip 1875, color
  0x3040a9ca3d82, color 0x23040a8ca3d82, skip 1743, color 0x162dd3548e201], branch [color 0x1adb0a0b5181, color
  0x42aa04e483d82, color 0x2c2db2218e501, color 0x228c02e083d82, skip 383, skip 383, skip 1567, skip 479, skip
  1567, skip 483, color 0x44291b150e201, color 0x1dd206029da03, skip 1743, skip 1871, color 0x1a9202e403d82,
  color 0x30020a9c63d82, color 0x28020a8c63d82, skip 1743, color 0x15d23e4298203], branch [skip 383, skip 383,
  skip 1567, skip 479, skip 1665, skip 1567, skip 483, color 0x65dcb8a8b2480, color 0x5acbb30da100, skip 1743,
  skip 651, skip 651, color 0x5dcb8a8b2480, color 0x40acbb310a480, skip 1743, skip 1743, skip 651], branch [skip
  383, skip 383, skip 1567, skip 479, skip 1665, skip 1567, skip 483, skip 1599, color 0x2ddbb350a100, skip 1743,
  skip 1695, skip 1803, skip 1607, skip 1820, skip 1743, skip 1743, skip 1703], branch [skip 383, skip 383, skip
  1567, skip 479, skip 1665, skip 483, color 0x4aa9431509a01, color 0x52adb60509a01, skip 1743, color
  0x2b820a8c65582, color 0x1d020a8c63d82, skip 1607, skip 1743, skip 1743, skip 1703], branch [skip 383, skip
  383, skip 1567, skip 479, skip 1665, skip 1567, color 0x184132958d201, color 0x542db5050e201, skip 1743, skip
  1871, skip 1875, color 0x82c35558ba01, color 0x5045b2ad0e201, skip 1743, color 0xc2dd3500e201], skip 383, skip
  383, skip 1567, skip 479, skip 1665, skip 1567, skip 483, branch [skip 399, skip 399, skip 399, skip 1599, skip
  1599], branch [skip 407, skip 503, skip 1743, skip 1703, color 0x11d23e4298203], skip 1743, branch [skip 1607,
  skip 1695, skip 1743, skip 1743, skip 1407], branch [skip 1607, color 0x29920a8c63802, skip 1743, skip 1743,
  skip 1411], branch [], branch [], skip 1743, skip 1743, branch [], branch []]

private def part140_328_1 (α : Type) (skip color : Nat → α) (branch : List α → α) : α :=
  branch [branch [color 0x2ca0834c3982, skip 7, skip 7, skip 7, skip 209, color 0x639a3e52c8203, skip 807, color
  0x2aca0809c3d82, color 0x2aca085433d82, color 0x284a0ab043d82, color 0x605d0d896181, color 0x2aca0834c3d82,
  color 0x3aca5034c0d82, color 0x22d3d030c4d82, skip 383, skip 1567, skip 479, skip 1665, skip 1567, skip 483,
  skip 399, color 0x42ca0834c3d82, color 0x4b665a030d601, skip 407, color 0x40cdcd50b2100, skip 503, skip 593,
  color 0x2ad20cb4c3802, color 0x2ca0834c3d02], branch [skip 799, color 0x2c63588095201, skip 7, skip 7, skip 7,
  skip 217, color 0x1404daad0e201, skip 807, color 0x532a0809c3c82, color 0x332c886423c82, color 0x282a083043c82,
  color 0x405d09896201, color 0x2caa083463d82, color 0x3b2a080c65482, color 0x24abd030c4d82, skip 383, skip 1567,
  skip 479, skip 1665, skip 1567, skip 483, skip 399, color 0x44aa0834c3d82, color 0x4c665a830d201, skip 407,
  color 0x458c4b30ca100, skip 1745, skip 1745, color 0x2b2a0c644b802, color 0x532a080463c82], skip 799, branch
  [color 0x104c9d50b2480, color 0x2c3b1a838d201, skip 7, skip 7, skip 7, color 0x282a0834c3d82, color
  0x43aa08305bc82, color 0x284a080cc3d82, skip 807, color 0xbaa043183d82, color 0x53aa043403d82, color
  0x584c9b290a480, color 0x4c3d9a038e501, color 0x382a080cc5582, color 0x202bd030c4d82, skip 383, skip 1567, skip
  479, skip 1567, skip 483, skip 399, color 0x4c3e1a030d601, skip 407, color 0x404dcb318a100, color
  0x404dcb310a180, color 0x143a9a050e281, color 0x2bc80ab4c3802, color 0x143e1a058d601], branch [skip 7, skip 7,
  skip 7, color 0x2283589896501, color 0x402a0c545bc82, color 0x132cd880a6501, skip 259, color 0x8cca3210bc80,
  color 0x124ca550b3c80, color 0x282a045403d82, skip 259, color 0x158358a891d01, color 0x42d3588096501, skip 383,
  skip 1567, skip 479, skip 1665, skip 1567, skip 483, skip 399, color 0x82a0cb4c3d82, skip 643, skip 407, color
  0x420dcd50b2100, color 0x40cdcb310a180, color 0x2caa0c545b802, skip 643, skip 643], branch [skip 7, skip 7,
  skip 7, color 0x3a49cb310a580, color 0x91a190328c04, color 0x152cde030d201, skip 263, color 0x62a35e050aa01,
  color 0x62d352848e201, color 0x282a0c6403d82, skip 267, color 0x11add60309a01, color 0x12d5d2830e201, skip 383,
  skip 1567, skip 479, skip 1665, skip 1567, skip 483, skip 399, color 0x594a4b350ba00, skip 1695, skip 407,
  color 0x424dcb350a100, color 0x424dcb310a180, color 0x1502da230d281, skip 1703, skip 1795], skip 7, skip 7,
  skip 7, branch [skip 807, color 0x32ac0864a3d82, color 0x4819be22d0183, color 0x5aaa080cc3d82, color
  0x381a3e32d0203, skip 383, skip 1567, skip 479, skip 1665, skip 1567, skip 483, skip 399, skip 601, color
  0x301a3e12d0203, color 0x42aa0814c3d82, skip 407, skip 634, skip 503, color 0x15ca0ae4c3802, color
  0x52aa0804c3d82], branch [skip 807, skip 807, color 0x342c886423c82, color 0x4b9a6552e0203, color
  0x5c2a080c5bc82, color 0x51a3e22b0583, skip 383, skip 1567, skip 479, skip 1665, skip 1567, skip 483, skip 399,
  skip 1753, color 0x89a193b28c04, color 0x89a193b28c04, skip 407, skip 1786, skip 1753, color 0x2c2a08045bc82,
  color 0x542a08045bc82], branch [skip 807, color 0x32ca080c63d82, color 0x292cda050e181, color 0x42ca080cc3d82,
  color 0x22cb880cc5582, skip 1567, skip 479, skip 1665, skip 1567, skip 483, skip 399, color 0x4d09cb30dba00,
  color 0x2aca080cc3d82, color 0x512cda030d601, skip 407, skip 503, color 0x904da280e501, color 0x53aa0c0c5c802],
  skip 807, branch [skip 807, skip 807, skip 807, skip 383, skip 479, skip 1665, skip 807, skip 483, skip 399,
  color 0xd2a0831c3d82, color 0x452a0809c3d82, color 0x4e035aad0a601, skip 407, skip 807, skip 807, skip 807],
  branch [color 0x154ca5a8b3c80, color 0x232a886423d82, color 0x152de20489d01, skip 383, skip 1567, skip 1665,
  skip 1567, skip 483, skip 399, color 0xac2086433d82, color 0x2b440864a3d82, color 0x4b2c086523d82, skip 407,
  color 0x410dcb30ca100, color 0x1652d2048e281, color 0x532b8c6424802], branch [color 0x405989896501, color
  0x42aa046483d82, color 0x3aaa048c84582, color 0x22ab846084d82, skip 383, skip 1567, skip 479, skip 1567, skip
  483, skip 399, color 0x249cb310ba00, color 0x4aaa046403d82, color 0x42aa046483d82, skip 407, color
  0x2e480a8c5a002, skip 507, color 0x52c80ae4c3802], branch [skip 383, skip 1567, skip 479, skip 1665, skip 1567,
  skip 483, skip 399, color 0xbaa0834c3d82, skip 651, skip 651, skip 407, color 0x12add08093181, skip 507, color
  0x802d89895281, skip 651], branch [skip 383, skip 1567, skip 479, skip 1665, skip 1567, skip 483, skip 399,
  color 0xaaa0834e3c02, skip 1695, skip 1803, skip 407, skip 1820, color 0x454dcb290a180, color 0x6549cb290ba00,
  skip 1703], branch [skip 383, skip 1567, skip 479, skip 1665, skip 483, skip 399, color 0xbaa5034c0d82, color
  0x43aa080cc5582, color 0x192dd20309e01, skip 407, skip 507, color 0x212ada0509a81, skip 1703], branch [skip
  383, skip 1567, skip 479, skip 1665, skip 1567, skip 399, color 0x4a85cb310ba00, color 0x422bd038c4d82, color
  0x9a21e3b09404, skip 407, color 0x4105cb28ca100, color 0x2152da050e281, color 0x282b8c6424802], skip 383, skip
  1567, skip 479, skip 1665, skip 1567, skip 483, skip 399, branch [skip 407, color 0x414dcb310ba00, skip 503,
  color 0x28ca0ab4c3802, color 0x434dcb290ba00], branch [skip 407, skip 1695, skip 507, color 0x2c2a0804c3d82,
  skip 1407], branch [skip 407, color 0x430dcb38ca100, skip 507, color 0x2c2a0804c3d82, skip 1411], skip 407,
  branch [], branch [], branch [], branch [], branch []]

private def tree140_328 (α : Type) (skip color : Nat → α) (branch : List α → α) : α :=
  branch [branch [skip 111, skip 146, branch [skip 180, skip 48, skip 119, color 0x34aa080c63d82, color
  0x2aca085463d82, color 0x44aa08545bc82, color 0x2aca080c63d82, skip 263, color 0x34aa0809e3d82, color
  0x2e2a04d403d82, color 0x5d2c9b30da480, color 0x2caa083c64d82, color 0x3caa080c64d82, color 0x24abd038e4d82,
  skip 383, skip 383, skip 1567, skip 1665, skip 1567, skip 483, skip 399, skip 530, color 0x53c35a048d601, skip
  407, skip 432, skip 503, color 0x13c2da048d281, color 0x2caa0d5463802, color 0x4aa083c64d02], branch [skip 180,
  color 0xaca02b403d82, skip 48, skip 119, color 0x2ab2040c03d82, color 0x2bd204b403d82, color 0x42d202b403c82,
  color 0x32ca028c03d82, skip 263, color 0xaca02b183d82, color 0x52ca02b403d82, color 0x582c9d50b2480, color
  0x4c059a5b8e501, color 0x3aca02b400d82, color 0x22bb82b084d82, skip 383, skip 383, skip 1567, skip 479, skip
  1567, skip 483, skip 399, skip 495, color 0x4dc61a030d601, skip 407, skip 432, skip 503, color 0x15c29a050e281,
  color 0x2ca0ab403d82, color 0x2ca02b403d02], skip 180, branch [skip 48, skip 119, color 0x284a0c0c63d82, color
  0x42d35a050e181, color 0x44aa5050dbc82, color 0x442cda030e501, skip 263, color 0x284a0a89e3d82, color
  0x42c35a048e501, color 0x28aa04d403d82, color 0x42d5d2030e181, color 0x282a44d0e3d82, color 0x3caa080c64d82,
  skip 383, skip 383, skip 1567, skip 479, skip 1665, skip 1567, skip 399, skip 530, color 0x38259b310ba80, skip
  407, skip 432, skip 503, color 0x1452d2030e281, color 0x282a0cd163802, color 0x50aa080463d82], skip 48, skip
  119, branch [color 0x2d4c080ca3d82, color 0x5c2c880c23c82, skip 263, color 0x62ca040c03d82, color
  0x2845d0d092981, color 0x242a880c23d82, skip 383, skip 1567, skip 479, skip 1665, skip 1567, skip 483, skip
  399, skip 495, skip 530, color 0x2ac4080ca3d82, color 0x49435a050ae01, skip 407, color 0x2142da050e281, color
  0x2d4c0a8ca3802, color 0x2cb880ca4502], branch [color 0x581a53a298583, color 0x32cc0854a3d82, color
  0x181a63a298583, color 0x5221cc8a9384, color 0x381a3e3298203, skip 383, skip 383, skip 1567, skip 479, skip
  1665, skip 1567, skip 483, skip 399, skip 495, skip 530, color 0x49bd9d50b2280, color 0x4c535a050e181, skip
  407, skip 432, skip 503, color 0x12ca0d545b802, color 0x101a63c298203], branch [skip 263, color
  0x542a0809dbc82, color 0x2c2c885423c82, color 0x445d0d886181, color 0x5c2a080c5bc82, color 0x242cd050dbc82,
  skip 383, skip 383, skip 1567, skip 479, skip 1665, skip 1567, skip 483, skip 399, skip 495, skip 530, color
  0x4c2a08544bd82, color 0x4c2a08544bd82, skip 407, skip 432, skip 503, color 0x2c4a0ad44b802, color
  0x542a08044bd82], branch [skip 263, color 0x32cc080ca3d82, color 0x2c54da050a981, color 0x4aa0a4b9b1404, color
  0xacbd05420d82, skip 383, skip 1567, skip 479, skip 1665, skip 1567, skip 483, skip 399, skip 495, skip 530,
  color 0x38d59b18d2280, color 0x4c535a050ae01, skip 407, skip 503, color 0x2ba09ccb29384, color
  0x1454da050ae01], skip 263, branch [color 0xbaca55134480, color 0x1c20a4bb29404, color 0xacbd051a0d82, skip
  383, skip 383, skip 479, skip 1665, skip 1567, skip 483, skip 399, skip 495, skip 530, skip 560, skip 564, skip
  407, skip 503, color 0x1642de050a281, color 0x421ce50dbc107], branch [color 0x592ca550b3c80, color
  0x22aa885423d82, color 0x2d45e20489d01, skip 383, skip 383, skip 1567, skip 1665, skip 1567, skip 483, skip
  399, skip 495, skip 530, color 0x42ac0854a3d82, color 0x55435a048d601, skip 407, skip 432, color
  0x1542da048d281, color 0x52ab880424d82], branch [color 0x1c5e0d8a5181, color 0x2e2a04d403d82, color
  0x445e2598ad01, color 0x22ac04d083d82, skip 383, skip 383, skip 1567, skip 479, skip 1567, skip 483, skip 399,
  skip 495, skip 530, color 0x4aaa04d403d82, color 0x4aaa04d403d82, skip 407, skip 432, skip 503, color
  0x2aa04d403d82], branch [skip 383, skip 383, skip 464, skip 479, skip 1665, skip 468, skip 483, skip 399, skip
  495, skip 530, skip 560, skip 564, skip 407, skip 432, skip 503, color 0xdc2d880a5181, skip 651], branch [skip
  383, skip 383, skip 1567, skip 479, skip 1665, skip 1567, skip 483, skip 399, skip 495, skip 530, skip 1695,
  skip 1803, skip 407, skip 432, skip 503, color 0x62a9cd50b3a00, skip 1703], branch [skip 383, skip 383, skip
  1567, skip 479, skip 1665, skip 483, skip 399, skip 495, skip 530, skip 560, skip 564, skip 407, skip 503,
  color 0x1042da5d09a81, skip 1703], branch [skip 383, skip 383, skip 1567, skip 479, skip 1665, skip 1567, skip
  399, skip 495, skip 530, color 0x301263a298583, color 0x32c250615aa06, skip 407, skip 432, color
  0x1442da050e281, color 0x284c52d0a3802], skip 383, skip 383, skip 1567, skip 479, skip 1665, skip 1567, skip
  483, skip 399, skip 495, skip 530, branch [skip 407, skip 432, skip 503, color 0x2caa0cd45b802, skip 560],
  branch [skip 407, skip 432, skip 503, color 0x14c2da030d281, skip 564], skip 407, skip 432, skip 503, branch
  [], branch [], branch []], skip 799, (part140_328_0 α skip color branch), (part140_328_1 α skip color branch),
  branch [skip 799, branch [color 0x2ba085433982, color 0x53db5a0489d01, skip 7, skip 7, skip 7, skip 7, skip
  209, color 0x2aba080c33d82, skip 807, skip 807, color 0x362a04d403d82, color 0x5d0c9b28da480, color
  0x2aba085433d82, color 0x3aba505430d82, color 0x22bc5050b3d82, skip 383, skip 383, skip 1567, skip 689, skip
  1567, skip 483, skip 399, skip 626, color 0x452a0834e3d02, skip 407, color 0x2d2a0c8c33802, skip 503, skip 593,
  color 0x2e2a0cd433802, color 0x552a080433d82], branch [skip 7, skip 7, skip 7, skip 7, skip 209, color
  0x65ba06029da03, skip 263, skip 799, color 0x555b5e648d201, skip 341, skip 267, skip 799, skip 341, skip 383,
  skip 383, skip 799, skip 479, skip 1665, skip 799, skip 483, skip 399, skip 626, skip 495, skip 799, skip 407,
  color 0x1345a100a9c84, skip 503, skip 593, skip 799, skip 799], branch [skip 7, skip 7, skip 7, skip 7, skip
  209, color 0x60ba3e2298583, skip 807, skip 807, color 0x555b5a0489d01, color 0x455b5a018e501, color
  0x59e35880bd181, color 0x48ba3e2298583, color 0x38ba383061a03, skip 383, skip 383, skip 1567, skip 479, skip
  1665, skip 483, skip 399, skip 495, skip 1695, skip 407, color 0x1245a138a9e04, skip 503, skip 593, color
  0xd5b5a6009d01, color 0x15365a0309d01], branch [skip 7, skip 7, skip 7, skip 7, skip 209, color 0x43a38501da03,
  skip 807, skip 807, color 0x282a0cd433d82, color 0x60aa04b403d82, color 0x2e358d8bd181, color 0x282a44b0e3d82,
  color 0x82a0cb463d82, skip 383, skip 383, skip 1567, skip 479, skip 689, skip 1567, skip 399, skip 626, color
  0x283a0ab163d82, skip 407, color 0x282a0c8c63802, skip 503, skip 593, color 0x282a0cb163802, color
  0x12b65a5b0d601], skip 7, skip 7, skip 7, skip 7, skip 209, branch [skip 807, color 0x25ba3e3298203, color
  0x563a3e2298583, skip 807, color 0xbac5034a0d82, skip 383, skip 1567, skip 479, skip 1665, skip 1567, skip 483,
  skip 399, skip 626, skip 495, color 0x306263929da03, color 0x583a3e629da03, skip 407, skip 503, color
  0x5e3a3e4298203, color 0x53aa54b458802], skip 807, skip 807, branch [color 0x5914a528b3c80, skip 807, color
  0x2d65e25c89d01, skip 383, skip 383, skip 1567, skip 689, skip 1567, skip 483, skip 399, skip 626, skip 495,
  skip 721, color 0x52ac0834a3d82, skip 407, color 0x22ac0c8ca3802, skip 593, color 0x2ac0834a3d02], branch
  [color 0x1b94a528b3c80, skip 807, color 0x3e2a04b400d82, color 0x262c04b083d82, skip 383, skip 383, skip 1567,
  skip 479, skip 1567, skip 483, skip 399, skip 626, skip 495, skip 721, skip 725, skip 407, color
  0x43b1cd50da100, skip 503, color 0x62a04b403d02], branch [skip 383, skip 383, skip 1567, skip 479, skip 689,
  skip 1567, skip 483, skip 399, skip 626, skip 495, skip 651, skip 651, skip 407, color 0x11c5a138a9e04, skip
  503, skip 593, skip 651], branch [skip 383, skip 383, skip 807, skip 479, skip 1665, skip 807, skip 483, skip
  399, skip 626, skip 495, skip 1695, skip 1803, skip 407, skip 807, skip 503, skip 593, skip 807], branch [skip
  383, skip 383, skip 1567, skip 479, skip 1665, skip 483, skip 399, skip 626, skip 495, color 0x560d4b195a605,
  color 0x1ab65a5b09d01, skip 407, skip 503, skip 593, skip 1703], branch [skip 383, skip 383, skip 1567, skip
  479, skip 1665, skip 1567, skip 399, skip 626, skip 495, color 0x3062639298203, skip 725, skip 407, color
  0x202c0c8ca3802, skip 593, color 0x282c54b0a3802], skip 383, skip 383, skip 1567, skip 479, skip 1665, skip
  1567, skip 483, skip 399, skip 626, skip 495, branch [skip 407, skip 1695, skip 503, skip 593, skip 721],
  branch [skip 407, color 0x3b3dcd50b2100, skip 503, skip 593, skip 725], skip 407, branch [], skip 503, skip
  593, branch [], branch []], branch [skip 799, skip 799, branch [color 0x1d149b30c2480, color 0x53c3528489a01,
  skip 7, skip 7, skip 7, skip 7, skip 7, color 0x2ab2080c5bc82, skip 807, skip 807, color 0x628208305bc82, color
  0x58949b2942480, skip 807, color 0x3ab2080c65482, color 0x43c5d2d486201, skip 383, skip 383, skip 1567, skip
  1665, skip 1567, skip 483, color 0x1be1429485201, color 0x1a323e1298203, color 0x2635ba1298583, color
  0x1ab208044bd82, color 0x2ab2480448d82, skip 1745, skip 1745, color 0x2e3208044bd82, color 0x52b2080463c82],
  branch [skip 7, skip 7, skip 7, skip 7, skip 7, color 0x28320a8c5bc82, skip 259, skip 799, color
  0x1214a330c3c80, skip 373, skip 259, skip 799, skip 373, skip 383, skip 383, skip 799, skip 479, skip 1665,
  skip 799, skip 483, color 0x1b59409085201, color 0x25c4d38b2100, skip 1745, skip 643, color 0x320a9c4bd82,
  color 0x425c4d50b2100, skip 1745, skip 1745, skip 643, skip 643], branch [skip 7, skip 7, skip 7, skip 7, skip
  7, color 0x1c4da230ad01, skip 807, skip 807, color 0x60435d5481a01, color 0x401b5e6501a01, color
  0x1d45d60309a01, skip 807, color 0x41c35d050e201, skip 383, skip 383, skip 1567, skip 479, skip 1665, skip 483,
  skip 1599, skip 1745, skip 1695, color 0x9e346050ba01, color 0x2cb20a8c4b802, skip 1745, skip 1745, color
  0xd03566009a01, color 0x15465a0309d01], branch [skip 7, skip 7, skip 7, skip 7, skip 7, color 0x28320a8c5bc82,
  skip 807, skip 807, color 0x45435ae485201, color 0x288208305bc82, color 0x2c3589885201, skip 807, color
  0x38320a8c65482, skip 383, skip 383, skip 1567, skip 479, skip 1665, skip 1567, color 0x1c61429305201, color
  0x34635a850e201, skip 2289, color 0x30324a98cb802, color 0x28320a8c4b802, skip 1745, skip 1745, color
  0xac35e600d201, color 0x50b2080463c82], skip 7, skip 7, skip 7, skip 7, skip 7, branch [skip 807, color
  0x32b4880c23c82, skip 807, skip 807, color 0x22b4880c5bc82, skip 383, skip 1567, skip 479, skip 1665, skip
  1567, skip 483, skip 1777, skip 1778, skip 1745, color 0x2ab2080c5bc82, color 0x1ab2080c5bc82, skip 407, skip
  503, color 0xe44da250a801, color 0x52b20a8c4b802], skip 807, skip 807, branch [skip 807, skip 807, color
  0x2d45e26481d01, skip 383, skip 383, skip 1567, skip 1665, skip 1567, skip 483, color 0x1d61461485201, color
  0x14da330c3900, skip 1745, skip 1873, color 0x55435e6485201, color 0x1ab4880423c82, color 0x414da330c3900, skip
  1745, color 0x52b4880423c82], branch [skip 807, skip 807, color 0x5ab2028c03c82, color 0x228408305bc82, skip
  383, skip 383, skip 1567, skip 479, skip 1567, skip 483, color 0x42da02b403c82, color 0x2a8408305a482, skip
  1745, skip 1873, skip 1877, color 0x328208185bc82, color 0x2e0408085a482, skip 1745, color 0x10c61a2585601],
  branch [skip 383, skip 383, skip 807, skip 479, skip 1665, skip 807, skip 483, color 0x2061409085181, color
  0x5045d09883201, skip 1745, skip 651, skip 651, skip 807, skip 807, skip 807, skip 807, skip 651], skip 807,
  branch [skip 383, skip 383, skip 1567, skip 479, skip 1665, skip 483, color 0x4ae1461501a01, color
  0x2bb2080c4d582, skip 1745, color 0x2bb2080c4d582, color 0x1d32080c4bd82, skip 1607, skip 1745, skip 1745, skip
  1703], branch [skip 383, skip 383, skip 1567, skip 479, skip 1665, skip 1567, color 0x1c61461585201, color
  0x18623e3298203, skip 1745, color 0x2a33c838cd582, skip 1877, color 0x86456558ba01, color 0x20b4880423c82, skip
  1745, color 0x2a344800cbd82], skip 383, skip 383, skip 1567, skip 479, skip 1665, skip 1567, skip 483, branch
  [skip 399, skip 399, skip 399, skip 1599, skip 1599], branch [skip 407, skip 503, skip 1745, skip 1703, color
  0x15465a050b601], skip 1745, branch [skip 1607, skip 1695, skip 1745, skip 1745, skip 1407], branch [skip 1607,
  color 0x29b20a8c4b802, skip 1745, skip 1745, skip 1411], branch [], branch [], skip 1745, skip 1745, branch [],
  branch []], branch [skip 799, branch [skip 799, skip 799, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip
  807, skip 807, color 0x64aa02b403d82, skip 807, skip 807, color 0x3caa080c34d82, color 0x24abd038b4d82, skip
  383, skip 1567, skip 1665, skip 1567, skip 483, skip 399, color 0x63cb5a048e501, color 0x1caa0ab463802, color
  0x4095cb31d2100, color 0x2caa0bb464802, color 0x13e2da050ca81, color 0x2caa0ae433802, color 0x54aa0abc34802],
  skip 799, skip 799, branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 807, skip 807, color
  0x601452b0a3d82, color 0x289202b403d82, skip 807, skip 807, color 0x2c64da0309d01, skip 383, skip 1567, skip
  479, skip 1665, skip 1567, skip 399, color 0x2892083163d82, color 0xae4c2030bd01, color 0x400dcb30d2100, color
  0x281453b0a4802, color 0x1462d2030ca81, color 0x28120ab163802, color 0x12e5d2030ce01], skip 7, skip 7, skip 7,
  skip 7, skip 7, skip 7, skip 807, skip 807, branch [skip 807, skip 807, skip 807, skip 383, skip 1567, skip
  1665, skip 1567, skip 483, skip 399, skip 495, color 0x42ac0834a3d82, color 0x4d635a060cd01, color
  0x1d2c0ab4a3802, color 0x4115cb30d2100, color 0x1662da050ca81, color 0x52ac0cb4a3802], branch [skip 807, skip
  807, skip 807, color 0x262b82b084d82, skip 383, skip 1567, skip 479, skip 1567, skip 483, skip 399, skip 495,
  color 0x4e2a02b403d82, color 0x4c631a060cd01, color 0x1e280ab45b802, color 0x4501a330db900, color
  0x4501a310db980, color 0x14659a060cd01], skip 807, skip 807, branch [skip 383, skip 807, skip 479, skip 1665,
  skip 483, skip 399, skip 495, color 0x820a13b29c04, color 0x1ae4da0309d01, skip 807, skip 807, skip 807, skip
  807], branch [skip 383, skip 1567, skip 479, skip 1665, skip 1567, skip 399, skip 495, color 0x300a3e1298203,
  color 0x4c65d2030ce01, color 0xc64c2058bd01, color 0x4115cb28d2100, color 0x1462da050ca81, color
  0x282b8ab424802], skip 383, skip 1567, skip 479, skip 1665, skip 1567, skip 483, skip 399, skip 495, branch
  [skip 1607, skip 1695, color 0x2bac0cb4a3802, color 0x2cba0ab45c802, skip 1407], branch [skip 1607, color
  0x4315cb38d2100, color 0x54e35a050ce01, color 0x14e2d2030ca81, skip 1411], branch [], branch [], branch [],
  branch [], branch [], branch []], skip 799, skip 799, branch [skip 799, skip 799, skip 799, skip 7, skip 7,
  skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, branch [skip 799, skip 799, skip 799, color
  0x23ac04e083d82, skip 383, skip 383, skip 1567, skip 1567, skip 483, color 0x44391a148e501, color
  0x2aca02e403d82, color 0x4a09cb195ba00, color 0x22443a1298583, color 0x1a800ae45b802, color 0x2e000a8c5a002,
  color 0x5a800ae423802, color 0x52800ae45b802], skip 799, skip 799, skip 799, skip 799, skip 383, skip 383, skip
  799, skip 1665, skip 799, skip 483, branch [skip 399, skip 399, skip 399, skip 799, skip 799], branch [skip
  407, skip 503, color 0x153ad2048b281, skip 799, skip 799], branch [skip 407, color 0x2c2a0c8c33802, skip 503,
  color 0x3cad9b310ba00, color 0x50aa0cb463802], skip 799, branch [], branch [], branch [], branch [], skip 799,
  skip 799], branch [skip 799, skip 799, skip 799, branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip
  7, skip 7, skip 7, skip 7, skip 799, skip 799, skip 799, skip 383, skip 383, skip 799, skip 479, skip 799,
  color 0x4a9942130e501, color 0x95cb3182100, color 0xa9c5a3b0e501, color 0x4095cb3182100, color 0x418dcb3102180,
  color 0x28b80ab45b802, skip 799, skip 799], skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7,
  skip 7, skip 7, skip 807, skip 807, skip 807, branch [skip 383, skip 383, skip 807, skip 479, skip 807, color
  0x48411a158e501, color 0x1159b2882100, color 0x3a2c02b083d82, color 0x452a02b083d82, skip 807, skip 807, skip
  807, skip 807], skip 383, skip 383, skip 1567, skip 479, skip 1567, skip 483, branch [skip 399, skip 399, skip
  399, skip 1599, skip 1599], branch [skip 407, skip 503, color 0x15429a050b281, skip 1703, color
  0x16461a058b501], branch [skip 407, skip 495, skip 495, color 0x3acda3310b980, color 0x53a80ab463802], branch
  [skip 1607, color 0x282a028c03d82, color 0x54280ab4a3802, color 0x2c380ab4db802, skip 1411], branch [], branch
  [], branch [], branch [], branch [], branch []], skip 799, skip 799, skip 799, skip 799, skip 7, skip 7, skip
  7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 383,
  skip 383, skip 799, skip 479, skip 1665, skip 799, skip 483, branch [skip 399, skip 399, skip 399, skip 799,
  skip 799], branch [skip 7, skip 503, branch [], skip 799, skip 799], branch [skip 7, skip 7, skip 495, branch
  [], branch []], branch [skip 7, skip 7, skip 7, skip 807, branch []], skip 799, skip 799, skip 7, skip 7, skip
  7, skip 7, skip 7, skip 7]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
private def cert140_328 := need_of_pair_third (140,328) tree140_328 (by
  rw [thirdPool_eq]
  decide +kernel)

private def tree140_584 (α : Type) (skip color : Nat → α) (branch : List α → α) : α :=
  branch [skip 799, skip 799, branch [skip 799, skip 799, branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7,
  color 0x292d8c8cb3d82, skip 263, skip 807, color 0x403b5a1309d01, skip 807, skip 807, color 0x1dae083cb5582,
  color 0x453b5a0309d01, color 0x153b5a0309d01, skip 383, skip 383, skip 1567, color 0x20c9b315ba00, skip 387,
  skip 483, color 0x32649b310ba00, skip 407, color 0x410e4b31da100, skip 503, color 0x253b520309a81, skip 1703,
  color 0x55ae0cbcb5002], skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, branch [skip 263, skip 807, skip 807,
  color 0x1aab880bb5582, color 0x22b58a8ce3d82, skip 383, skip 1567, color 0x52c9e0933a00, skip 1567, skip 1567,
  skip 483, color 0x30e49b18d3a00, color 0x509ce39b2100, color 0x16653a2298583, skip 407, skip 503, color
  0x5e253e1298203, color 0x52abd4b3d8802], skip 263, skip 807, branch [skip 807, skip 807, color 0x5c3e1a148bd01,
  color 0x5ae3d2b380d82, color 0x439da148e501, skip 383, skip 383, skip 1567, skip 1567, skip 1567, skip 483,
  color 0x32649b190ba00, color 0x2ae38ab482582, color 0x4c3b1a130e501, skip 407, color 0x282b8c8cb2002, skip 503,
  color 0x6439da148e501], skip 807, skip 807, branch [skip 383, skip 383, skip 1567, skip 1673, skip 1567, skip
  483, color 0x5b0c9e2933a00, color 0x28e4b31da100, color 0x4dbb52130be01, color 0x428e4b31da100, skip 503, color
  0x25bad2148ba81, skip 1703], branch [skip 383, skip 383, skip 1567, color 0xbabd4b480d82, skip 1195, skip 483,
  color 0x30e49b290ba00, color 0x183e5a148b501, color 0x503421b9a9404, skip 407, skip 503, color 0xdabd4b3d8802,
  skip 1703], branch [skip 383, skip 383, skip 1567, skip 2145, skip 1567, skip 1567, color 0x32e49b3093a00,
  color 0x10e4b29da100, color 0x483b5a130e501, skip 407, color 0x410e4b29da100, color 0x203e5a148d281, skip
  2183], branch [skip 383, skip 383, skip 1567, skip 2145, skip 1567, skip 1567, skip 483, color 0x1e49b28da100,
  color 0x4dbb5a130e501, skip 407, color 0x41e49b28da100, skip 503, skip 2185], skip 383, skip 383, skip 1567,
  branch [skip 387, skip 1567, skip 483, skip 1665, skip 1665, skip 407, skip 1673, skip 503, skip 1673], skip
  1567, skip 1567, skip 483, branch [color 0x3649b30da100, skip 407, color 0x43649b30da100, skip 503, skip 1705],
  branch [skip 407, skip 503, color 0x253e52048b281, skip 1703, color 0x300e4b29da100], branch [skip 407, color
  0x430e4b39da100, skip 503, color 0x24bb5a130d281, skip 1411], skip 407, branch [], skip 503, branch [], branch
  [], branch []], skip 799, skip 799, branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, branch [skip 263,
  color 0x56535a0309d01, skip 807, skip 807, color 0x3e35ae0c98203, color 0x5a95d2b0a3d82, skip 383, skip 1567,
  skip 479, color 0x524ab315ba00, skip 387, skip 483, color 0x30e24b30d3a00, skip 495, skip 1695, skip 407, skip
  503, skip 1703, color 0x5392d4b4d8802], skip 263, skip 807, branch [skip 807, skip 807, skip 807, color
  0x5d035a1309d01, skip 383, skip 383, skip 1567, color 0x524ab315ba00, skip 387, skip 483, color
  0x35624b10dba00, skip 495, skip 1695, skip 407, color 0x41164b325b900, color 0xe035d1321a81, color
  0x65535a0309d01], branch [skip 807, skip 807, color 0x5c01e2118bd01, color 0x54035a1309d01, skip 383, skip 383,
  skip 1567, skip 479, skip 387, skip 483, color 0x32264b30dba00, skip 495, skip 1695, skip 407, color
  0x285a8c8cda002, skip 503, color 0x64535a0309d01], skip 807, skip 807, branch [skip 383, skip 383, skip 1567,
  skip 479, skip 1673, skip 483, color 0x32e24b00dba00, skip 495, skip 1695, color 0x3c35be0a98203, skip 503,
  color 0x259b52030ba81, skip 1703], branch [skip 383, skip 383, skip 1567, skip 479, color 0x4ae22b3013a00, skip
  387, color 0x32824b3093a00, skip 495, skip 1695, skip 407, color 0x20da8cb4a3802, color 0x2403521309a81, skip
  1703], branch [skip 383, skip 383, skip 1567, skip 479, skip 2153, skip 387, skip 483, skip 495, skip 1695,
  skip 407, color 0x41964b28da100, skip 503, skip 1703], skip 383, skip 383, skip 1567, skip 479, branch [skip
  387, skip 483, skip 495, skip 407, skip 1673, skip 503, skip 1673], skip 387, skip 483, branch [skip 495, skip
  1695, skip 407, color 0x42164b30da100, skip 503, skip 1703], skip 495, skip 1695, skip 407, branch [], skip
  503, branch [], skip 1703, branch []], branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, branch [skip
  807, color 0x56435a130cd01, skip 807, skip 807, skip 807, skip 383, skip 1567, skip 479, color 0x1ac352100ca81,
  skip 387, skip 1567, color 0x308a4b3153a00, color 0x4a8d8ab4e2582, skip 2175, skip 407, skip 503, color
  0xe435a100cd01, color 0x528e0ab4db802], skip 807, skip 807, branch [skip 807, skip 807, skip 807, color
  0x56435a1309d01, color 0x5d435a130e501, skip 383, skip 383, skip 1567, color 0x4d122b305ba00, skip 387, skip
  1567, color 0x35124b30dba00, color 0x5164b325b900, skip 2175, skip 407, color 0x45164b0a5b900, color
  0x25435a130d281, color 0x65435a130e501], branch [skip 807, skip 807, color 0x5c2b1a130bd01, color
  0x5a8d8ab483d82, skip 383, skip 383, skip 1567, skip 479, skip 387, skip 1567, color 0x320e4b3103a00, color
  0x3441da030e501, skip 2175, skip 407, color 0x280e0ab4da002, skip 503, color 0x64431a130e501], skip 807, skip
  807, branch [skip 383, skip 383, skip 1567, skip 479, skip 1673, skip 1567, color 0x302a4b310ba00, color
  0x4982d4b0e2582, skip 1695, color 0x2982d4b0e2002, skip 503, color 0x25ab52130ba81, skip 1703], branch [skip
  383, skip 383, skip 1567, skip 479, color 0x2bde0a8905582, skip 387, color 0x30aa4b310ba00, color
  0x30465a1309d01, skip 1695, skip 407, skip 503, color 0x2bd8d2b0e5802, skip 1703], branch [skip 383, skip 383,
  skip 1567, skip 479, skip 2153, skip 387, skip 1567, color 0x39864b28da100, skip 2175, skip 407, color
  0x41ae4b30da100, skip 503, skip 2185], skip 383, skip 383, skip 1567, skip 479, branch [skip 387, skip 1567,
  skip 1665, skip 407, skip 1673, skip 503, skip 1673], skip 387, skip 1567, branch [color 0x3b024b30dc100, skip
  1697, skip 407, color 0x430a4b315ba00, skip 503, skip 1705], branch [skip 407, skip 503, color 0x23465a030d281,
  skip 1703, color 0x548a8cb4e2002], skip 2175, skip 407, branch [], skip 503, branch [], branch [], branch []],
  skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, branch [skip 807, branch [skip 807, skip 807, skip 807, skip
  383, skip 1567, skip 2153, skip 1567, skip 1567, skip 483, color 0x350e4b10dba00, color 0x4b2d8a8ca3d82, skip
  495, color 0x2b2d8a8ca3d82, color 0x4d635a130cd01, skip 407, color 0x532d8a8ca3802], skip 807, skip 807, skip
  807, branch [skip 383, skip 1567, skip 479, color 0x4ad62b3013a00, skip 387, skip 1567, color 0x310e4b28d3a00,
  color 0x48ad8ab4a3d82, skip 495, color 0x28abd2b3a0d82, color 0x53294dc98a305, skip 407, skip 2183], skip 383,
  skip 1567, skip 479, branch [skip 387, skip 1567, skip 483, skip 1665, skip 495, skip 1665, skip 407, skip 503,
  skip 1673], skip 1567, skip 1567, skip 483, branch [color 0x30e4b30d2100, skip 495, skip 1697, skip 407, skip
  503, skip 1705], branch [skip 407, skip 503, skip 1703, color 0x54ba8c8cda002], skip 495, branch [skip 407,
  skip 503, skip 1407], branch [skip 407, skip 503, skip 1411], skip 407, skip 503, branch [], branch []], skip
  807, skip 807, branch [skip 807, skip 807, skip 807, branch [skip 383, skip 383, skip 1567, skip 2153, skip
  387, skip 483, color 0x30d64b295ba00, color 0x1d665a048b501, skip 495, skip 1695, color 0x1e535a1309d01, skip
  407, color 0x2566521489a81], branch [skip 383, skip 383, skip 1567, skip 2153, skip 1567, skip 1567, skip 483,
  color 0x194a628b3900, skip 495, skip 2175, color 0x4dd35a130e501, skip 407, color 0x41964b28da100], skip 383,
  skip 383, skip 1567, branch [skip 387, skip 1567, skip 483, skip 1665, skip 495, skip 1665, skip 407, skip
  1673, skip 1673], skip 1567, skip 1567, skip 483, branch [color 0x314a330db900, skip 495, skip 1697, skip 407,
  color 0x2314a330db900], branch [skip 407, color 0x10564b315ba00, color 0x24aa8cb4a3802], skip 495, branch [skip
  407, skip 1695, skip 2175, skip 1407], branch [skip 407, color 0x63565a148b501, color 0x24d35a130d281], skip
  407, branch [], branch [], branch []], branch [skip 807, skip 807, skip 807, branch [skip 383, skip 383, skip
  1567, skip 479, skip 387, skip 483, color 0x30a64b295ba00, color 0x18465a118b501, skip 495, skip 1695, color
  0x1e435a1309d01, skip 407, skip 503], branch [skip 383, skip 383, skip 1567, skip 479, skip 387, skip 1567,
  color 0x32964b3083a00, color 0x294a3305b900, skip 495, skip 2177, color 0x48431a130e501, skip 407, color
  0x42964b305a100], skip 383, skip 383, skip 1567, skip 479, skip 1567, skip 1567, skip 483, branch [color
  0x3264b30da100, skip 495, skip 1697, skip 407, color 0x43264b30da100, skip 503], branch [skip 407, skip 503,
  color 0x54828cb4da002], skip 495, skip 2177, branch [skip 407, color 0x63461a160b501, skip 503], skip 407,
  branch [], skip 503, branch []], skip 807, skip 807, branch [skip 383, skip 383, skip 807, skip 479, skip 1673,
  skip 807, skip 483, branch [color 0x32e4b30da100, skip 495, skip 1695, skip 807, skip 503, skip 807], branch
  [skip 503, color 0x2c80d2b4da002, skip 1703], skip 495, skip 1695, branch [skip 807, skip 503, color
  0x24db52130ba81, skip 807], skip 807, skip 503, skip 807, skip 807], branch [skip 383, skip 383, skip 1567,
  skip 479, branch [skip 387, skip 483, skip 1665, skip 495, skip 1665, skip 407, skip 503], skip 387, skip 483,
  branch [color 0x30e4b295ba00, skip 495, skip 1695, skip 407, skip 503, skip 1703], branch [skip 407, skip 503,
  color 0x25065a1509a81, skip 1703], skip 495, skip 1695, branch [skip 407, skip 503, color 0x36424b295ba00, skip
  1411], skip 407, skip 503, branch [], skip 1703], branch [skip 383, skip 383, skip 1567, skip 479, branch [skip
  387, skip 1567, skip 1665, skip 495, skip 1665, skip 407, skip 1673], skip 387, skip 1567, branch [color
  0x3164b28da100, skip 495, skip 1697, skip 407, color 0x43164b28da100, skip 1705], branch [skip 407, color
  0x10464b295ba00, skip 1703], skip 495, branch [skip 407, skip 1695, skip 2177], branch [skip 407, color
  0x53065a150b601, color 0x24835a130d281, skip 1411], skip 407, branch [], branch [], skip 2183], branch [skip
  383, skip 383, skip 1567, skip 479, skip 2153, skip 387, skip 1567, skip 483, branch [skip 407, skip 503, skip
  1703], skip 495, branch [skip 407, skip 1695, skip 503], branch [skip 407, color 0x3b1e4b28da100, skip 503,
  skip 1411], skip 407, branch [], skip 503, skip 2185], skip 383, skip 383, skip 1567, skip 479, branch [skip
  387, skip 1567, skip 483, skip 1665, skip 495, skip 1665, skip 407, skip 1673, skip 503, skip 1673], skip 1567,
  skip 1567, skip 483, branch [branch [skip 407, skip 503, skip 1703], skip 495, skip 1697, skip 407, branch [],
  skip 503, skip 1705], branch [skip 407, skip 503, branch [], skip 1703, branch []], skip 495, branch [skip 407,
  skip 1695, skip 503, skip 2177, skip 1407], branch [skip 407, branch [], skip 503, branch [], skip 1411], skip
  407, branch [], skip 503, branch [], branch [], branch []]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
private def cert140_584 := need_of_pair_third (140,584) tree140_584 (by
  rw [thirdPool_eq]
  decide +kernel)

private def tree146_560 (α : Type) (skip color : Nat → α) (branch : List α → α) : α :=
  branch [skip 111, branch [branch [skip 32, skip 7, skip 7, skip 7, skip 119, color 0x2bb4ac1a5d482, color
  0x2262961504a01, skip 40, color 0x1203e55489201, color 0x2cb2bc5985482, skip 168, color 0x4a63d1038e201, color
  0x3cb2b81a64482, color 0x262961585201, color 0x4263951506201, color 0x1263d1058e201, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 1877, skip 391, skip 391, skip 391, skip 1745, skip
  424, color 0x54b2bdb9cc002], skip 262, branch [skip 7, skip 7, skip 7, skip 119, color 0x22e2161503a01, color
  0x42e2161504a01, skip 40, color 0x628251130ba01, color 0x1282655489201, color 0x605ac5b183c82, skip 168, color
  0x4ae216058d201, color 0x562129586201, color 0x42e2151506201, color 0x12e216058d201, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 416, skip 391, skip 391, skip 391, skip 1745, skip
  424, color 0x54b2c001cbd82], skip 7, skip 7, skip 7, skip 119, branch [skip 40, color 0x620215548ba01, color
  0x2992c30142580, color 0x3a6216050ba01, color 0x262162d03a01, color 0x426215050ba01, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 416, skip 1877, skip 391, skip 391, skip
  424, color 0x1bcacc3259802], branch [skip 40, color 0x2462162d03a01, color 0x5462162c85201, color
  0x1d128b0942580, color 0x462162d04a01, color 0x2c6216050ba01, color 0x426295050ca01, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 416, skip 1877, skip 391, skip 391, skip
  424, color 0x34128b0952400], skip 40, branch [skip 40, color 0x2e34c29a63c82, color 0x606122d8bd01, color
  0x466215050ba01, color 0x126216050ba01, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 416, skip 1877, skip 391, skip 391, skip 1745, color 0x3394a32958400], branch [color
  0x1594a42c33d80, skip 1109, color 0x516252848ba01, color 0x562162c85201, color 0x156216048d201, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 416, skip 1877, skip 391, skip
  391, skip 1745, color 0x3414a3295bc00], branch [color 0x1d84a42933d80, skip 1109, color 0x3e02c0185d482, color
  0x262162985201, color 0x426216058d201, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 416, skip 1877, skip 391, skip 391, skip 391, color 0x3404a3295bc00], branch [skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 416, skip
  552, skip 391, skip 391, skip 391, skip 654, skip 424], branch [skip 383, skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 416, skip 1803, skip 391, skip 391, skip 391, skip
  1745, skip 424], branch [skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip
  383, skip 416, skip 1877, skip 391, skip 391, skip 1745, skip 424], branch [skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 416, skip 1877, skip 391, skip 391, skip 1745, skip
  424], branch [skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip
  416, skip 1877, skip 391, skip 391, skip 1745, skip 424], branch [skip 383, skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 416, skip 1877, skip 391, skip 391, skip 391, skip 424], skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 416, skip
  1877, skip 391, skip 391, skip 391, skip 1745, skip 424, branch []], branch [skip 32, branch [skip 7, skip 7,
  skip 7, skip 119, color 0x3581090e2501, color 0x405a9090a4d01, skip 40, skip 160, color 0x605d21148e501, color
  0x635e2080a1501, skip 160, skip 160, skip 160, color 0x535c16058a501, color 0x135e2080a1501, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383], branch [skip 7, skip 7, skip 7, skip 119, skip 1117, color 0x31dacc0a63d82, skip 40,
  color 0x653251030ba01, color 0x1562650489201, color 0x61dacc3203d82, skip 168, color 0x5ae212850ba01, color
  0x41ba810309b84, color 0x385d0ab298203, color 0x29dac4b243d82, skip 383, skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 391, skip 391, skip 391, color 0x29e2cc325b802, skip 424,
  skip 1795], skip 7, skip 7, skip 7, skip 119, branch [color 0x1b2cac625bc82, color 0x206061148a501, skip 270,
  color 0x4de122858bd01, color 0x5b4ac589e3c82, color 0x25cac5b0e3c82, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 424, skip 1885],
  branch [skip 40, color 0x2b5acc09e3d82, color 0x1262e20489501, color 0x46021158cd01, color 0x4c6021158cd01,
  color 0x2c62a1058bd01, color 0x462a1158cd01, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383], skip 40, branch [skip 40, skip 40, color
  0x161622d8bd01, color 0x456561058a501, color 0x39dcc2b243d82, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383], branch [color 0x160621c89501,
  color 0x5965620489501, color 0x5d6162848a501, color 0x5162e20489501, color 0x5a1516048a501, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383],
  branch [color 0x260621d89501, color 0x4a6061158a501, color 0x3e5acc3185582, color 0x262e1118a501, color
  0x5264620589501, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383], branch [skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383], branch [skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383], branch [skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip
  383], branch [skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383], skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383], skip 32, branch [skip 32,
  skip 32, branch [skip 7, skip 7, skip 7, skip 119, color 0x5cbac5b1c5482, color 0x235621010bd01, color
  0x1352a1010cd01, skip 32, color 0x1153e20309501, color 0x2353e1010a501, skip 32, skip 32, skip 32, skip 32,
  skip 32, skip 383, skip 383, skip 383, skip 383, skip 32, skip 32, skip 32, skip 383, skip 32, skip 383, skip
  383, skip 32, skip 32], skip 7, skip 7, skip 7, skip 119, branch [color 0x205061148a501, skip 32, color
  0x483812958a501, color 0x3dbcac09e5482, color 0x405016158a501, skip 383, skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 416, skip 1885],
  branch [skip 32, color 0x3a5021148bd01, skip 32, skip 32, color 0x5d292158bd01, color 0x55d412058bd01, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip
  383, skip 383], branch [skip 32, color 0x1252e20489501, skip 32, skip 32, color 0x2a3a92058cd01, color
  0x425292058cd01, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383], skip 32, branch [skip 32, skip 32, skip 32, skip 32, color 0x1253e1048a501,
  skip 383, skip 383, skip 383, skip 32, skip 32, skip 32, skip 383, skip 383, skip 32, skip 383, skip 32, skip
  383, skip 32], branch [skip 32, skip 32, skip 32, skip 32, color 0x425396058a501, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383], skip 32,
  skip 32, skip 32, skip 32, skip 32, branch [skip 383, skip 383, skip 383, skip 383, skip 32, skip 32, skip 32,
  skip 383, skip 32, skip 383, skip 32, skip 383, skip 32], skip 383, skip 383, skip 383, skip 383, skip 32, skip
  32, skip 32, skip 383, skip 383, skip 32, skip 383, skip 32, skip 383, skip 383, skip 32, skip 32], branch
  [branch [skip 7, skip 7, skip 7, skip 119, skip 262, color 0xd419390d0203, color 0x431a9080a4d01, skip 40, skip
  160, color 0x531b96048a501, skip 160, skip 160, skip 160, color 0x431b96058a501, skip 262, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383], branch [skip 7, skip 7, skip 7, skip 119, skip 1117, color 0x239a16050ba01, color
  0x251a96038ca01, skip 40, color 0x3b9a16030d201, color 0x551a16038d201, skip 168, color 0x3a9a12858d201, color
  0x51a162b8d201, color 0x451a16038d201, color 0x151a16038d201, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 391, skip 391, skip 391, color 0xd1a1603ad201, skip 424, skip
  1795], branch [skip 7, skip 7, skip 7, skip 119, color 0x584abc3185482, color 0x583acc3183d82, color
  0x303acc0983d82, skip 40, color 0x629e21030bd01, color 0x129be20489501, skip 168, color 0x4d1b92838a501, color
  0x29b96158a501, color 0x451b92858a501, color 0x151b92858a501, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383], skip 7, skip 7, skip 7, skip
  119, branch [color 0x65acbab184482, color 0x261b96048a501, skip 270, color 0x481812bd8a501, color
  0x5b02bc09dd482, color 0x25cabc3085482, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 424, skip 1885], branch [skip 40, color
  0x3e1d12048bd01, color 0x598163d8a501, color 0x4d9b96038a501, color 0x59e122d8bd01, color 0x459d12058bd01, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip
  383, skip 383], branch [skip 40, color 0x1b62bc0a04d82, color 0x241a96048a501, color 0x41810a8a4d01, color
  0x4a1a92038cd01, color 0x2a1a92058bd01, color 0x421a92058cd01, skip 383, skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383], skip 40, branch [skip 40,
  skip 40, skip 40, color 0x451d12058bd01, color 0x161e12058bd01, skip 383, skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383], branch [skip 268, color
  0x5c9b96038a501, color 0x539d12848a501, color 0x51b962c8a501, color 0x121b96048a501, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383],
  branch [skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383], branch
  [skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383], branch [skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383], branch [skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383],
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383], branch [skip 7, skip 7, skip 7, skip 119, branch [skip 160,
  color 0x25e2b451e3c82, skip 160, skip 160, color 0x403010d8a6501, skip 383, skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip
  424, skip 544], branch [skip 40, color 0x123526048bd01, skip 160, skip 160, color 0x55b412058bd01, skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383], branch [skip 40, skip 160, color 0x54329080a4d01, skip 160, skip 160, color
  0x423292058cd01, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383], skip 40, skip 160, branch [skip 160, skip 160, skip
  160, color 0x123516048a501, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383], branch [skip 160, skip 160, skip 160,
  color 0x523416058a501, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383], skip 160, skip 160, skip 160, branch [skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383], skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383], branch [skip 7, skip 7, skip 7, skip 119, branch [color
  0x1a9cc2e25bc82, skip 1117, skip 168, color 0x4a2a12858bd01, skip 1142, skip 1117, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 391, skip
  391, skip 391, skip 424, skip 1795], branch [skip 40, color 0x625215048ba01, skip 168, color 0x252162d8ba01,
  color 0x3a5215058ba01, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 391, skip 391, skip 424, skip 1795], branch [skip 40, color 0x245216030ba01,
  color 0x545216048d201, skip 168, color 0x3c2a12850ca01, color 0x425295058ca01, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 391, skip 391, skip 424,
  skip 1795], skip 40, branch [skip 40, skip 40, skip 40, color 0x125216030ba01, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 391, skip 391, color
  0xa5216032ba01, skip 424], branch [skip 168, color 0x3d2a12848d201, color 0x552162c8d201, color
  0x155216048d201, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip
  383, skip 383, skip 391, skip 391, color 0xd521604ad201, skip 1795], branch [skip 168, color 0x3a2a12858d201,
  color 0x25216298d201, color 0x425216058d201, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 391, skip 391, skip 391, skip 1795], skip 168, branch [skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip
  391, skip 391, color 0xbaa1605ad201, skip 424], branch [skip 383, skip 383, skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 391, skip 391, color 0x2d9acc0a5b802, skip 424],
  branch [skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 391, skip 391, color 0xc521605ad201, skip 424], branch [skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 391, skip 391, skip 391, skip 424],
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 391, skip 391, skip 391, branch [], skip 424, skip 1795], branch [skip 7, skip 7, skip 7, skip
  119, branch [skip 40, color 0x205012948a501, skip 168, color 0x285012958a501, color 0x405012958a501, skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 424, skip 1885], branch [skip 40, color 0x525122848bd01, skip 168, color 0x3a5122858bd01, color
  0x2a5012958bd01, color 0x55ac12058bd01, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383], branch [skip 40, color 0x122962030bd01, color
  0x122d620489501, skip 168, color 0x4a2812158cd01, color 0x522c12058cd01, skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383], skip 40, branch
  [skip 40, skip 40, skip 40, skip 40, color 0x165122830bd01, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383], branch [skip 168, color
  0x5d5162848a501, color 0x562821148e501, color 0x125162848a501, skip 383, skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383], branch [skip 168, color
  0x4a5162858a501, color 0x2a5012918a501, color 0x522c16058a501, skip 383, skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383], skip 168, branch [skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383], branch [skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip
  383, skip 383], skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383], branch [skip 7, skip 7, skip 7, skip 119,
  branch [skip 40, color 0x263516048a501, skip 270, color 0x45cac031c3c82, color 0x5b4ac489c3d82, color
  0x244acc30e3d82, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 424, skip 1885], branch [skip 40, color 0x523026610bd01, color
  0x1236208093d01, color 0x3db612058bd01, color 0x1232a6058bd01, color 0x523426010bd01, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383],
  branch [skip 40, skip 40, color 0x513062290cd01, color 0x230109894d01, color 0x4932a6010cd01, color
  0x2932a6010bd01, color 0x4132a6010cd01, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383], skip 40, branch [skip 40, skip 40, skip 40, skip
  40, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383], branch [skip 268, color 0x5d3016648a501, color 0x513522848bd01, color 0x53296648a501,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383], branch [skip 270, color 0x4a3016658a501, color 0x1e02c03243d82, color 0x23296618a501,
  color 0x123416058a501, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383], branch [skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383], branch [skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip
  383, skip 383], skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383], skip 7, skip 7, skip 7, skip 119, branch
  [skip 40, branch [skip 268, color 0xcb18a22d0583, color 0x5200162c8a501, skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip
  1885], skip 270, branch [skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 424], branch [skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip
  424], branch [skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 424], skip 383, skip 383, skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip
  424, skip 1885], branch [skip 40, branch [skip 268, color 0x3e5d12048bd01, color 0x565a92048bd01, skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383], branch [skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383],
  branch [skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383], skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383],
  branch [skip 40, skip 40, branch [skip 268, color 0x5a4296048a501, color 0x2d2292048bd01, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383],
  branch [skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383], branch
  [skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383], branch [skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383], skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383], skip 40,
  branch [skip 40, skip 40, skip 40, skip 40, skip 40, skip 383, skip 383, skip 383, skip 383, skip 40, skip 40,
  skip 40, skip 383, skip 383, skip 383, skip 383, skip 383, skip 40, skip 40, skip 40, skip 40], branch [skip
  268, branch [skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383], branch [skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip
  383], branch [skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383], skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383], branch [branch [skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 270, skip 383, skip 383, skip 270, skip 383, skip 270, skip 270,
  skip 270, skip 270, skip 383], branch [skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383], branch [skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383],
  branch [skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383], skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383],
  branch [skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383], branch [skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383],
  branch [skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383], branch [skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383], skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
private def cert146_560 := need_of_pair_third (146,560) tree146_560 (by
  rw [thirdPool_eq]
  decide +kernel)

private def tree146_580 (α : Type) (skip color : Nat → α) (branch : List α → α) : α :=
  branch [skip 32, branch [skip 32, branch [skip 7, skip 7, skip 7, skip 7, skip 7, color 0x2526529483a01, color
  0x2526561482a01, skip 40, skip 40, color 0x253e529486201, skip 40, skip 1109, color 0x2d26529486201, color
  0x4526529486201, color 0x52652948e201, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 391, skip 391, skip 391, skip 1745, skip 424, color 0x14530a2298583], branch [skip 7,
  skip 7, skip 7, skip 7, skip 7, color 0x21a656048ba01, color 0x2934bc89e5582, skip 40, skip 40, color
  0x55c30a1298583, skip 40, skip 1109, color 0xdd30a1298583, color 0x218cb4b4e3d82, color 0x59b4bcba65582, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 391, skip 391, skip
  391, skip 1745, skip 424, color 0x320963295bc00], skip 7, skip 7, skip 7, skip 7, skip 7, branch [skip 40, skip
  40, skip 1109, color 0xbd3121298583, color 0x4226565483a01, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 1877, skip 391, skip 391, skip 424, color
  0x10d30a2298583], branch [skip 40, skip 40, skip 40, skip 1109, color 0x2a26563d84a01, color 0x4226562d84a01,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 1877,
  skip 391, skip 391, skip 424, color 0x34590b0952400], skip 40, skip 40, branch [skip 40, skip 1109, color
  0x1be030305bc82, color 0x5be03489b3d82, color 0x238834b1e3d82, skip 383, skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 1877, skip 391, skip 391, skip 391, color
  0x340923195bc00], skip 40, skip 1109, branch [skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 416, skip 391, skip 391, skip 1745, skip 424], branch [skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 416, skip 391, skip
  391, skip 1745, skip 424], branch [skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 416, skip 391, skip 391, skip 1745, skip 424], branch [skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 1877, skip 391, skip 391, skip
  391, skip 424], skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip
  383, skip 383, skip 1877, skip 391, skip 391, skip 391, skip 1745, skip 424, branch []], skip 32, branch [skip
  7, skip 7, skip 7, skip 7, skip 7, branch [skip 40, color 0x5652621483d01, skip 40, skip 1109, color
  0x2a56561583a01, color 0x4256561583a01, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 416, skip 391, skip 391, skip 424, color 0x13b14100a9b84], branch [skip 40,
  skip 40, color 0x2456561482a01, skip 40, skip 1109, color 0x4256561582a01, skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 416, skip 391, skip 391, skip 424, color
  0x34210b2953c00], skip 40, skip 40, branch [skip 40, skip 40, color 0x3a5b3009cd582, color 0x23c14100a9b84,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 416,
  skip 391, skip 391, skip 391, skip 424], branch [skip 40, skip 1109, color 0x1c410100cab84, color
  0x19203dbaa0508, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip
  383, skip 416, skip 391, skip 391, skip 391, color 0x345923215bc00], skip 40, skip 1109, branch [skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 416, skip 391, skip
  391, skip 1745, skip 424], branch [skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 416, skip 391, skip 391, skip 1745, skip 424], branch [skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 416, skip 391, skip 391, skip
  391, skip 424], skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip
  383, skip 383, skip 416, skip 391, skip 391, skip 391, skip 1745, skip 424, branch []], branch [skip 7, skip 7,
  skip 7, skip 7, skip 7, branch [skip 40, color 0x261865548ba01, skip 40, skip 1109, color 0x4206565583a01, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 416, skip
  391, skip 391, skip 424, color 0x13c1010329b84], branch [skip 40, skip 40, color 0x241e65050ca01, skip 40, skip
  40, color 0x2a1e56058ba01, color 0x4206565584a01, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 416, skip 391, skip 391, skip 424, skip 424], skip 40, skip 40,
  branch [skip 40, skip 40, color 0x4314020091b84, color 0x43a1010329b84, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 416, skip 391, skip 391, skip 391, skip 424],
  branch [skip 40, skip 1109, color 0x3e1848304d582, color 0x4410239a9404, skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 416, skip 391, skip 391, skip 391, color
  0x342823215bc00], skip 40, skip 1150, branch [skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 416, skip 391, skip 391, skip 391, skip 424], branch [skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 416, skip 391, skip
  391, skip 1745, skip 424], branch [skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 416, skip 391, skip 391, skip 391, skip 424], skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 416, skip 391, skip 391, skip
  391, skip 1745, skip 424, branch []], branch [skip 7, skip 7, skip 7, skip 7, skip 7, branch [skip 40, color
  0x55830a0a98583, skip 40, skip 40, color 0x1be1018329384, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 416, skip 391, skip 391, skip 424, skip 424], branch
  [skip 40, skip 40, color 0x2446652d04a01, skip 40, skip 40, color 0x2c46262583d01, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 416, skip 391, skip 391, skip
  424, skip 424], skip 40, skip 40, branch [skip 40, skip 40, color 0x3a0b3061cd582, color 0x439c020311b84, color
  0x3d030a2298583, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip
  383, skip 416, skip 391, skip 391, skip 391, skip 424], branch [skip 40, skip 1109, color 0x5c191b00a9384,
  color 0x1c310185a9384, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip
  383, skip 383, skip 416, skip 391, skip 391, skip 391, color 0x3429232103c00], skip 40, skip 1109, branch [skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 416, skip
  391, skip 391, skip 391, skip 424], branch [skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 416, skip 391, skip 391, skip 391, skip 424], branch [skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 416, skip 391, skip
  391, skip 391, skip 424], skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 416, skip 391, skip 391, skip 391, skip 1745, skip 424, branch []], skip 7, skip
  7, skip 7, skip 7, skip 7, branch [skip 40, branch [skip 40, skip 40, color 0x433c0105a9b84, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 416, skip
  1877, skip 391, skip 424], skip 40, skip 40, branch [skip 383, skip 383, skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 416, skip 1877, skip 391, skip 424], branch [skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip
  416, skip 1877, skip 391, skip 424], skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 416, skip 1877, skip 391, skip 391, skip 424, skip 424],
  branch [skip 40, skip 40, branch [skip 40, skip 40, color 0x2a46655483a01, skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 416, skip 1877, skip 391, skip
  424], skip 40, skip 40, branch [skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 416, skip 1877, skip 391, skip 424], branch [skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 416, skip 1877, skip 391,
  skip 424], skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 416, skip 1877, skip 391, skip 391, skip 424, skip 424], skip 40, skip 40, branch
  [skip 40, skip 40, branch [skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 416, skip 416, skip 391, skip 391], branch [skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 416, skip 416, skip 391, skip
  391], branch [skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip
  383, skip 383, skip 416, skip 1877, skip 391, skip 391], skip 383, skip 383, skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 416, skip 1877, skip 391, skip 391, skip
  391, skip 424], branch [skip 40, skip 40, branch [skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 416, skip 416, skip 391, skip 391], branch [skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 416,
  skip 416, skip 391, skip 391], branch [skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 416, skip 1877, skip 391, skip 391], skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 416, skip 1877,
  skip 391, skip 391, skip 391, skip 424], skip 40, branch [skip 383, skip 383, skip 383, skip 40, skip 383, skip
  383, skip 40, skip 40, skip 40, skip 383, skip 383, skip 383, skip 383, skip 416, skip 1109, skip 40, skip 40,
  skip 40, skip 40, skip 40], branch [skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 416, skip 416, skip 391, skip 391, skip 391, skip 424],
  branch [skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 416, skip 416, skip 391, skip 391, skip 391, skip 424], branch [skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 416,
  skip 416, skip 391, skip 391, skip 391, skip 424], branch [skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 416, skip 1877, skip 391, skip 391,
  skip 391, skip 424], skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 416, skip 1877, skip 391, skip 391, skip 391, skip 1745, skip 424,
  branch []]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
private def cert146_580 := need_of_pair_third (146,580) tree146_580 (by
  rw [thirdPool_eq]
  decide +kernel)

private def tree146_584 (α : Type) (skip color : Nat → α) (branch : List α → α) : α :=
  branch [skip 32, branch [skip 32, skip 32, branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, color
  0x2933bc89e5582, skip 32, skip 32, color 0x5b418a12d0583, skip 32, skip 32, skip 32, skip 32, color
  0x23558a1298583, skip 383, skip 383, skip 32, skip 383, skip 32, skip 32, skip 383, skip 383, skip 32, skip
  383, skip 383, skip 32, skip 32], skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, branch [skip 40, skip 40,
  skip 40, skip 40, color 0x5c3e22948bd01, color 0x228db4b1e3d82, skip 383, skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383], skip 40, skip 40, branch
  [skip 40, skip 40, color 0x5a3e62948a501, color 0x5b85b489b3d82, color 0x238db4b183d82, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383],
  skip 40, skip 40, branch [skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383],
  branch [skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383], skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383], skip 32, skip 32, branch [skip
  7, skip 7, skip 7, skip 7, skip 7, skip 7, branch [skip 32, skip 32, color 0x2295b489b3d82, skip 32, skip 32,
  color 0x34138128b1b84, color 0x4338229b1384, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383], skip 32, skip 32, branch [skip 32, skip 32,
  skip 32, color 0x2393814329b84, skip 383, skip 383, skip 32, skip 383, skip 32, skip 32, skip 383, skip 383,
  skip 32, skip 383, skip 32, skip 383, skip 32], branch [skip 32, skip 32, skip 32, color 0x4428239c9404, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip
  383, skip 383], skip 32, skip 32, skip 32, skip 32, branch [skip 383, skip 383, skip 32, skip 383, skip 383,
  skip 32, skip 32, skip 383, skip 32, skip 383, skip 32, skip 383, skip 32], skip 383, skip 383, skip 32, skip
  383, skip 383, skip 32, skip 32, skip 383, skip 383, skip 32, skip 383, skip 32, skip 383, skip 383, skip 32,
  skip 32], branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, branch [skip 40, skip 40, color
  0x628db4b1a3d82, skip 40, skip 40, color 0x3413b198a9384, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383], skip 40, skip 40, branch [skip
  40, skip 40, color 0x5d4662948a501, skip 40, color 0x3e0db4b1a3d82, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383], branch [skip 40,
  skip 40, color 0x5c129b18c9384, color 0x433991dcab84, skip 383, skip 383, skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383], skip 40, skip 40, branch [skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383], branch [skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383], skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383], skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, branch [skip 40, skip 40, branch [skip 40, skip 40,
  color 0x5d2662148ad01, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383], skip 40, skip 40, branch [skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383], branch [skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383], skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383], skip 40, skip 40, branch [skip 40, skip 40, branch
  [skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383], skip 40, branch [skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383], skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383],
  branch [skip 40, skip 40, branch [skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383], skip 40, branch [skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383], skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383], skip 40, skip 40, branch [skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383],
  branch [skip 383, skip 383, skip 40, skip 383, skip 383, skip 40, skip 40, skip 383, skip 383, skip 383, skip
  383, skip 383, skip 40, skip 40, skip 40, skip 40], branch [skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383],
  branch [skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383], skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
private def cert146_584 := need_of_pair_third (146,584) tree146_584 (by
  rw [thirdPool_eq]
  decide +kernel)

private def tree176_592 (α : Type) (skip color : Nat → α) (branch : List α → α) : α :=
  branch [branch [skip 255, branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 255, skip 255,
  skip 257, skip 255, skip 255, skip 255, color 0x45163a0489501, color 0x15163a0489501, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383],
  branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 255, skip 271, skip 351, skip 255, skip
  255, color 0x18494538b4d82, color 0x45e162c8a501, skip 351, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383], skip 7, skip 7, skip 7, skip
  7, skip 7, skip 7, skip 7, skip 255, branch [skip 255, skip 255, skip 271, skip 271, color 0x13de16048a501,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383], branch [skip 255, skip 255, color 0x1b82c4b203d82, color 0x26192598cd01, skip 369, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip
  383, skip 383], skip 255, skip 255, branch [skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383], branch [skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip
  383, skip 383], branch [skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383], skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383], branch [skip
  259, branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 263, skip 1023, skip 1025, skip 267,
  skip 1023, skip 1023, color 0x4546260489201, color 0x1546260489201, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 391, skip 391, skip 391, skip 391, skip 1791, skip 1791], branch [skip 7,
  skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 263, skip 1039, skip 1119, skip 267, skip 1023, color
  0x38315418b4d82, color 0x456262d8ca01, skip 1119, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 391, skip 391, skip 391, skip 391, skip 1791, skip 1791], skip 7, skip 7, skip 7, skip 7, skip
  7, skip 7, skip 7, skip 263, branch [skip 267, skip 1023, skip 1039, skip 1039, color 0x12423e050ca01, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 1791, skip 391, skip 391, skip
  391, skip 1791], branch [skip 267, skip 1023, color 0x3e02cc3185582, color 0x451a6618ca01, skip 1137, skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 1791, skip 391, skip 391, skip 391,
  skip 1791], skip 267, skip 1023, branch [skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 1791, skip 391, skip 391, skip 391, skip 1791], branch [skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 1791, skip 391, skip 391, skip 391, skip 1791], branch [skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 1791, skip 391, skip 391, skip 391,
  skip 1791], branch [skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 1791,
  skip 391, skip 391, skip 391, skip 1791], skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 1791, skip 391, skip 391, skip 391, skip 391, skip 1791, skip 1791], branch [branch
  [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 259, skip 259, color 0x20563e130a501, skip 259,
  skip 259, skip 259, skip 259, skip 261, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383], branch [skip 7, skip 7, skip 7, skip 7, skip 7,
  skip 7, skip 7, skip 263, skip 1027, color 0x63b23e0489201, skip 267, skip 1027, skip 1027, skip 1027, skip
  1029, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 391, skip 391, skip 391, skip
  391, skip 1795, skip 1795], branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 279, skip
  1047, color 0x24563a0309501, skip 379, skip 1147, color 0x1ca94038b4d82, color 0x4363e148a501, color
  0x41363a0489501, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip
  383, skip 383], skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, branch [skip 263, skip 263, skip 264,
  skip 279, skip 281, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383], branch [skip 267, skip 1031, skip 1032, skip 1047, skip 1049, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip
  383, skip 1799], branch [color 0x1d63e148a501, color 0x5a563a0489501, color 0x1b82c2b483d82, color
  0x251ba118cd01, color 0x42563a0489501, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383], branch
  [skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383],
  branch [skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383], branch [skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383], branch [skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383], skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383], branch [skip 7, skip 7, skip 7, skip 7, skip 7,
  skip 7, skip 7, skip 259, skip 259, branch [skip 259, skip 276, skip 371, color 0x16362080cbd01, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip
  383], branch [skip 259, color 0x3e01453184d82, skip 278, skip 371, skip 383, skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383], skip 259, branch [skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip
  383, skip 383], branch [skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383], skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383], branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7,
  skip 263, skip 1027, branch [skip 267, skip 1044, skip 1139, color 0x12524e030ba01, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 391, skip 391, skip 391, skip 1795],
  branch [skip 267, color 0x3e524e058d201, skip 1046, skip 1139, skip 383, skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 391, skip 391, skip 391, skip 1795], skip 267, branch [skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 391, skip 391, skip
  391, skip 1795], branch [skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip
  383, skip 391, skip 391, skip 391, skip 1795], branch [skip 383, skip 383, skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 391, skip 391, skip 391, skip 1795], branch [skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 391, skip 391, skip 391, skip 1795], skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 391, skip
  391, skip 391, skip 391, skip 1795, skip 1795], branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7,
  branch [skip 263, skip 264, skip 359, skip 361, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383], branch [skip 267, skip 1032, skip 1127,
  skip 1129, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 1799], branch [skip 267, skip 1035, color 0x2e564a0309501, color 0x46564a0309501,
  color 0x16564a0309501, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383], branch [skip 285, skip 1053, color 0x251ca118ad01, color 0x4256520489501, skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383], branch
  [skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383], branch [skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383], skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383],
  branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, branch [skip 263, skip 263, skip 264, skip 361,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383], branch [skip 267, skip 1031, skip 1032, skip 1129, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 1799], branch [skip 267,
  skip 1035, color 0x6464a2b0bd01, color 0x16464a030bd01, skip 383, skip 383, skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383], branch [skip 365, skip 1133, color 0x3e094c3185582,
  color 0x241e2298cd01, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383], branch [skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383], branch [skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383], branch [skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383], branch
  [skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383],
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383], skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, branch [skip 263, branch
  [skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383], branch [skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383], branch [skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383],
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383], branch [skip 267, branch [skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383], branch [skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip
  383, skip 383], branch [skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383], skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip
  383, skip 1799], branch [branch [skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383], branch [skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383], branch [skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383],
  branch [skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383], skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383], branch [branch [skip 383, skip 383, skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383],
  branch [skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383], branch [skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383], branch [skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383], skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383], branch [skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383],
  branch [skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383], branch [skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383], skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
private def cert176_592 := need_of_pair_third (176,592) tree176_592 (by
  rw [thirdPool_eq]
  decide +kernel)

private def tree208_648 (α : Type) (skip color : Nat → α) (branch : List α → α) : α :=
  branch [skip 259, skip 1027, branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7,
  skip 7, branch [skip 103, skip 103, color 0x53831a148bd01, color 0x15531a058cd01, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383], skip 267, skip 1035, branch
  [skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383],
  branch [skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383], branch [skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383], skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383], branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip
  7, skip 7, skip 7, skip 7, branch [skip 103, skip 103, color 0x5643ca930a501, color 0x56451a130cd01, skip 103,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383],
  skip 267, skip 1035, branch [skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383], skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383], branch [skip 7, skip 7, skip
  7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, branch [skip 103, skip 103, skip 103, color
  0x56351a158cd01, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip
  383, skip 383], skip 267, skip 1035, branch [skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383], skip 383, skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383], skip 7, skip 7,
  skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, branch [skip 103, skip 103, skip 103, skip 103,
  skip 103, skip 383, skip 103, skip 383, skip 383, skip 103, skip 103, skip 383, skip 383, skip 383, skip 383,
  skip 103, skip 103, skip 103, skip 103], skip 267, skip 1035, branch [skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383], branch
  [skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383],
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
private def cert208_648 := need_of_pair_third (208,648) tree208_648 (by
  rw [thirdPool_eq]
  decide +kernel)

end E19InsideZeroBalanced

open E19InsideZeroBalanced

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2.H4 := by
  intro x hx
  rw [bucket4_eq] at hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cert82_140
  · exact cert82_176
  · exact cert82_648
  · exact cert84_176
  · exact cert84_2184
  · exact cert140_194
  · exact cert140_208
  · exact cert140_328
  · exact cert140_584
  · exact cert146_560
  · exact cert146_580
  · exact cert146_584
  · exact cert176_592
  · exact cert208_648
