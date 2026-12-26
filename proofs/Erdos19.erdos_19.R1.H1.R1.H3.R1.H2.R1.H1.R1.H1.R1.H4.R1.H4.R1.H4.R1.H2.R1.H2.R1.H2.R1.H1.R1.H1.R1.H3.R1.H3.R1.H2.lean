import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1

/-! Check the compact inside-star color certificates. -/

open OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1

private def part42_176_0 (α : Type) (skip color : Nat → α) (branch : List α → α) : α :=
  branch [branch [branch [color 0x3195a312b800, color 0x8195a312b800, color 0x40195b312a000, skip 7, skip 7,
  color 0x18295a3129800, color 0x30195b312a000, color 0x1051c31d08605, skip 7], branch [color 0x1029da312b800,
  color 0x5409be3b09404, skip 7, skip 7, color 0x58195ab123800, color 0x58192a315b800, color 0xb41be3c09304,
  skip 7], branch [color 0x40995a312b800, color 0x18a95b3129800, skip 7, skip 7, color 0x18a95a3129800, color
  0x28995b312a000, color 0x38995b312a000, skip 7], branch [color 0x18a95a3129800, color 0x20995a4932800, color
  0x38995a2933800, color 0x58995ab123800, color 0x58992a315b800, color 0x3b099c3c09304, color 0x48995a4132800],
  branch [skip 7, color 0x3129db492a000, color 0x3929db312a000, color 0x192a5b3129800, color 0x5a992b315a000,
  color 0x2d4295480a09, color 0x4129db312a000], branch [skip 7, skip 7, color 0x3b195aa932000, color
  0x4b0c393c09b04, color 0x59a95b3129800, color 0x3b09b93d0c304, color 0x4b195ac132000], branch [skip 7, skip
  7, skip 7, color 0x4b0c393c09b04, color 0x5c195b312a000, color 0x5c192b315a000, color 0x54195ac932000], skip
  7, skip 7, skip 7, skip 7, branch [], branch [], branch [], branch [], branch [], skip 7], branch [branch
  [color 0x9b95a312b800, color 0x1c395b3129800, skip 7, skip 7, color 0x51b959b12a000, color 0x29b95b312a000,
  color 0x60852a2498583, skip 7], branch [color 0x40395a3129800, color 0x53898e3b01404, skip 7, skip 7, color
  0x1039da312b800, color 0x28315a312b800, color 0xb598c3c01304, skip 7], branch [color 0x1531a0048e501, color
  0x2359c31d08605, color 0x28395b3129800, color 0x1539d8048a501, color 0x21852a2498583, color 0x859c49d0a305,
  color 0x1536248cb8501], branch [skip 7, color 0x20b15a312b800, color 0x28b95a312b800, color 0x2405522298583,
  color 0x28b15a312b800, color 0x1405522298583, color 0x4e38c4849bd82], branch [skip 7, skip 7, color
  0x2b395b492a000, color 0x21052a2498583, color 0x9052a2498583, color 0x3b09893d04304, color 0x41052a2498583],
  branch [skip 7, skip 7, skip 7, color 0x1439db312a000, color 0x523959b12a000, color 0x2c395b312a000, color
  0x4c395b312a000], skip 7, skip 7, skip 7, skip 7, branch [], branch [], branch [], branch [], branch [], skip
  7], branch [branch [color 0xd9423129800, color 0xb59423129800, color 0x40d9433129800, skip 7, skip 7, color
  0x18d1423129800, color 0x30d1433129800, color 0x831893c05304, skip 7], branch [color 0x464d2a2498583, color
  0x264d2a1498583, skip 7, skip 7, color 0x1952da33a9800, color 0x29d15b3129800, color 0x39d15b3129800, skip
  7], branch [color 0x364a23a298583, color 0x264d2a1498583, skip 7, skip 7, color 0x2bb18c3c01304, color
  0x604d2a2498583, skip 7], branch [color 0x48389c24d1582, color 0x2b4a23a498583, color 0x2b4d2a2498583, color
  0x1850c4d1b9582, color 0x34a23a298583, color 0x134a23a298583, color 0x4d38c481d1582], branch [skip 7, color
  0x41d6093b01c04, color 0x43d6099b01404, color 0x2b518c3c01304, color 0x3b518c3c01304, color 0x4e139c84d4582],
  branch [skip 7, skip 7, color 0x2a4d2a1498583, color 0xa4d2a1498583, color 0x124d2a1498583, color
  0x14d2a2498583], branch [skip 7, skip 7, skip 7, color 0xdcd2a2498583, color 0x2db1893904304, color
  0x3db1891384304], skip 7, skip 7, skip 7, skip 7, branch [], branch [], branch [], branch [], skip 7], branch
  [branch [color 0xbb1423159800, color 0x1389c3312a000, skip 7, skip 7, color 0x518941b15a000, color
  0x598943312a000, color 0x398943315a000, skip 7], branch [color 0x1e4d2a2098583, color 0x100ac3312a000, skip
  7, skip 7, color 0x5809423159800, color 0x200943312a000, color 0x380943315a000, skip 7], branch [color
  0x92c333a9800, color 0x40b15a312b800, skip 7, skip 7, color 0x5891c333a9000, color 0x50b141b12a000, color
  0x3892c333aa000, skip 7], branch [color 0x1009c24933800, color 0x1809433129800, color 0x38095c2931800, color
  0x1809423159800, color 0x5809433129800, color 0x3009433159800, color 0x48095c4131800], branch [skip 7, color
  0x34095a492b800, color 0x3c89422933800, color 0x58b1423159800, color 0x228943315a000, color 0x3b0c11bc0d304,
  color 0x54895c4132000], branch [skip 7, skip 7, color 0x390ac3312a000, color 0x5909c3312a000, color
  0x510ac1b12a000, color 0x310ac3312a000, color 0x4b0943412a000], branch [skip 7, skip 7, skip 7, color
  0x5c09433159800, color 0x520941b15a000, color 0x5c0943312a000, color 0x54095c4932000], skip 7, skip 7, skip
  7, skip 7, branch [], branch [], branch [], branch [], branch [], skip 7], branch [branch [color
  0x41815b3129800, color 0x902db33aa000, skip 7, skip 7, color 0x1182db3129800, color 0x5102d9b3aa000, color
  0x3902db33aa000, skip 7], branch [color 0x309a23a2c0583, color 0x489d5222c0583, skip 7, skip 7, color
  0x51b15a312b980, color 0x609d2a24c0583, skip 7], branch [color 0x34015a512b800, color 0x3281c32988605, skip
  7, skip 7, color 0x201d2a24c0583, color 0x601d2a24c0583, skip 7], branch [color 0x2b1a23a2c0583, color
  0x1302da492b800, color 0x2b1d2a24c0583, color 0x1501db312a000, color 0x530159d12a000, color 0x35015b312a000,
  color 0x45015b312a000], branch [skip 7, color 0x1509a0049e501, color 0x2b01c31d08605, color 0x54315b312a180,
  color 0xb01c31b08605, color 0x21d2a44e0583], branch [skip 7, skip 7, color 0x2c9d2a24c0583, color
  0x249d5222c0583, color 0x149d5222c0583, color 0x1289a00c9e501], branch [skip 7, skip 7, skip 7, color
  0x1ab0031d0a605, color 0x52315a312b980, color 0x1361893904304], skip 7, skip 7, skip 7, skip 7, branch [],
  branch [], branch [], branch [], skip 7], branch [branch [color 0x1049da4933800, color 0x18495b3129800, color
  0x180ab02d0a605, color 0x2809c01d0a605, color 0x58195b3129800, color 0x1e52a2498583, color 0x22d2a4498583],
  branch [skip 7, color 0x142d2a2498583, color 0x20c95a4933800, color 0x24652a2498583, color 0x2092db33aa000,
  color 0x4652a2498583, color 0x50c95a4133800], branch [skip 7, skip 7, color 0x394adb312a000, color
  0x20e52a2498583, color 0x3c298c3c01304, color 0xe52a2498583, color 0x414adb312a000], branch [skip 7, skip 7,
  skip 7, color 0x24e52a1518583, color 0xce52a1518583, color 0x19652a24e0283, color 0x4ad2a1518583], skip 7,
  skip 7, skip 7, skip 7, branch [], branch [], branch [], branch [], branch [], skip 7], branch [branch [color
  0x2c0d233298203, color 0x130a23a298583, color 0x2b0a23a498583, color 0x1d39623159800, color 0x5d195b312a000,
  color 0x5d1963315a000, color 0x451963315a000], branch [skip 7, color 0x148d522298583, color 0x5c8d522298583,
  color 0x58b95b3129a00, color 0x48d2a2318583, color 0x48d522298583], branch [skip 7, skip 7, color
  0x4951953a88108, color 0x511ada312b980, color 0xb52a2498583, color 0xb52a2498583], branch [skip 7, skip 7,
  skip 7, color 0x51c162315b980, color 0x59b95b3129a00, color 0x20d2a1498583], skip 7, skip 7, skip 7, skip 7,
  branch [], branch [], branch [], branch [], skip 7], branch [branch [color 0x2b4a23a298583, color
  0x13652a2498583, color 0x23015a4933800, color 0x530223a298583, color 0x5d015b3123800, color 0x1b052a2498583,
  color 0x4d015a4133800], branch [skip 7, color 0x55cc4540b2907, color 0x59e52a2498583, color 0x829c329ca605,
  color 0x21852a2498583, color 0x2652a4498583], branch [skip 7, skip 7, color 0x58e52a2498583, color
  0x20852a2498583, color 0x18852a2498583, color 0xe52a2498583], branch [skip 7, skip 7, skip 7, color
  0x4d39c13b0d404, color 0x19052a24e0283, color 0x1536146389b04], skip 7, skip 7, skip 7, skip 7, branch [],
  branch [], branch [], branch [], skip 7], branch [branch [color 0x5040c489d3d82, color 0x35409c2353d82, color
  0x3241c31d08605, color 0x1509db312a000, color 0xb652a2498583, color 0x2d095b312a000, color 0x45095b312a000],
  branch [skip 7, color 0x30439ca354582, color 0x2341c31d08605, color 0x54095b312a180, color 0x1a52a2498583,
  color 0x2652a4218583], branch [skip 7, skip 7, color 0x5ce5522298583, color 0x24e5522298583, color
  0x4e5522298583, color 0x4e439c8354582], branch [skip 7, skip 7, skip 7, color 0x24e52a1218583, color
  0xce52a1218583, color 0x4e52a1218583], skip 7, skip 7, skip 7, skip 7, branch [], branch [], branch [],
  branch [], skip 7], branch [branch [color 0x48d159c932000, color 0x58d15b3129800, color 0x2b223a298583, color
  0x52c98963ac304], branch [color 0x4951da4933800, color 0x5cd2593123800, color 0x3452a2498583, color
  0x3c618a3c29304], branch [color 0x49d15b3129800, color 0x9352a2498583, color 0x2b515b492a000, color
  0x5061894bac304], branch [color 0x503223a298583, color 0x4b5121c933800, color 0x5b515b492a000, color
  0x3de1893c2d304], branch [color 0x22b52a2498583, color 0x4bd159a932000, color 0x5ad15b312a000, color
  0x2b52a2498583], branch [], branch [], branch [], branch [], branch [], branch []], branch [skip 7, branch
  [color 0x5cc1d9312ba00, color 0x29d233298203, color 0x2101d0548a601], branch [color 0x49c15a312b980, color
  0x11d2a2498583, color 0x901c31d0a605], branch [color 0x4a415a4933980, color 0x5b415b4929a00, color
  0x9b2c32b08605], branch [color 0x4bc15a2933980, color 0x5ac15b3129a00, color 0x29d2a2498583], branch [],
  branch [], branch [], branch [], branch []], branch [skip 7, skip 7, branch [color 0x214d522298583, color
  0x14d522298583, color 0x40318963ac304], branch [color 0x204d522298583, color 0x5a095b312ba00, color
  0x543611db8c304], branch [color 0x22cd2a2498583, color 0x5a895b312ba00, color 0x2cd2a2498583], branch [],
  branch [], branch [], branch [], branch []], branch [skip 7, skip 7, skip 7, branch [color 0x200d2a2498583,
  color 0x4a12da312b980, color 0x100d2a2498583], branch [color 0x4a91db33aa100, color 0x4b92da312b980, color
  0x28d2a2498583], branch [], branch [], branch [], branch [], branch []], branch [skip 7, skip 7, skip 7, skip
  7, branch [color 0x49b6093c29b04, color 0x4bb15a2933980, color 0x5ab15b492ba00], branch [], branch [], branch
  [], branch [], branch []], branch [skip 7, skip 7, skip 7, skip 7, skip 7, branch [], branch [], branch [],
  branch [], branch []], skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, branch [], branch [], branch [],
  branch [], branch [], branch [], skip 7]

private def part42_176_1 (α : Type) (skip color : Nat → α) (branch : List α → α) : α :=
  branch [branch [branch [color 0x1a05412d08605, color 0x5ba8b93b01c04, skip 7, skip 7, color 0x2d418bbc01304,
  color 0x15e2292498583, color 0xd298bbc01304, skip 7], branch [color 0xb39da312b800, color 0x9a12e2490583,
  color 0x59e2292498583, skip 7, skip 7, color 0x5d21bb312a000, color 0x3521bb315a000, color 0xca9b93c0d304,
  skip 7], branch [color 0x5839da312b800, color 0x4022bb3129800, color 0x2039da312b800, skip 7, skip 7, skip
  383, color 0x3039da312b800, color 0x502dc49d08105, skip 7], branch [color 0x1439da312b800, color
  0x4c65a11298203, skip 7, skip 7, color 0x25b9da312b800, color 0x5ba1ab315a000, color 0x3c21bb315a000, skip
  7], branch [color 0x40a2bb3129800, color 0x18bada3129800, skip 7, skip 7, skip 383, color 0x28b9da312b800,
  color 0x38a1bb312a000, skip 7], branch [color 0x1c22bb3129800, color 0x3421be4932000, color 0x3c21be2932000,
  color 0x5c22bb3129800, color 0x5c21ab315a000, color 0x52c3893c29b04, color 0x5421be4932000], branch [skip 7,
  color 0x32a1bb495a000, color 0x3aa1bb315a000, skip 383, color 0x5aa1ab315a000, color 0x10e2292498583, color
  0x42a1bb315a000], branch [skip 7, skip 7, color 0x3b21bb295a000, skip 383, color 0x59a2bb3129800, color
  0x3b28bc3c09304, color 0x4b21bb415a000], branch [skip 7, skip 7, skip 7, skip 383, color 0x5a39da312b800,
  color 0x5a39aa315b800, color 0x4a39da4133800], skip 7, skip 7, skip 7, skip 7, skip 383, branch [], branch
  [], branch [], branch [], skip 7], branch [branch [color 0x61b12a2498583, color 0xb41da312b800, color
  0x49b1262298583, skip 7, skip 7, skip 383, color 0x11b22e2498583, color 0xc91893c05304, skip 7], branch
  [color 0xdc1da312b800, color 0x1bc2db3129800, skip 7, skip 7, skip 383, color 0x4612a2498303, color
  0x3dc1db312a000, skip 7], branch [color 0x34e122a298583, color 0x1842da3129800, skip 7, skip 7, skip 383,
  color 0x18612a2498303, color 0x3841da312b800, skip 7], branch [color 0x2a31233298203, color 0x5a91896304384,
  color 0x2b612a2498583, skip 383, color 0x2d90b93c01b04, color 0x55ab893c01b04, color 0x23122c298203], branch
  [skip 7, color 0x20c1da312b800, color 0x28c1da312b800, skip 383, color 0x28c1da312b800, color
  0x3b2c09bc01304, color 0x48c1da312b800], branch [skip 7, skip 7, color 0x39c2db3129800, skip 383, skip 383,
  color 0x31c2db3129800, color 0x4b41db412a000], branch [skip 7, skip 7, skip 7, skip 383, skip 383, color
  0x2b13893901b04, color 0x4a383401cbd82], skip 7, skip 7, skip 7, skip 7, skip 383, skip 383, branch [],
  branch [], branch [], skip 7], branch [branch [color 0xb1ca312b800, color 0x40b1ca312b800, color
  0x59d3893901c04, skip 7, skip 7, skip 383, color 0x51b8b93c01b04, color 0x9d10bbc01b04, skip 7], branch
  [color 0x40d9522298583, color 0x20992a11e0583, skip 7, skip 7, skip 383, skip 383, color 0xcd3893c01b04, skip
  7], branch [color 0x3c50b90309c04, color 0x1832da3129800, skip 7, skip 7, skip 383, skip 383, skip 7], branch
  [color 0x15c9da312b800, color 0x35c9db492a000, color 0x2dc9db312a000, skip 383, skip 383, skip 383, color
  0x45c9db312a000], branch [skip 7, color 0x2431da312b800, color 0x2c49da312b800, skip 383, skip 383, skip
  383], branch [skip 7, skip 7, color 0x39cadb3129800, skip 383, skip 383, skip 383], branch [skip 7, skip 7,
  skip 7, skip 383, skip 383, skip 383], skip 7, skip 7, skip 7, skip 7, skip 383, skip 383, skip 383, skip
  383, skip 7], branch [branch [color 0x4589ca315b800, color 0x1389cb312a000, skip 7, skip 7, skip 383, skip
  383, color 0x3c09cb315a000, skip 7], branch [color 0x4009cb315a000, color 0x2809ca315b800, skip 7, skip 7,
  skip 383, skip 383, color 0x3809ca315b800, skip 7], branch [color 0x4092cb33a9800, color 0x4621522298583,
  skip 7, skip 7, skip 383, skip 383, color 0x10cd449d30605, skip 7], branch [color 0x1309ca4933800, color
  0x1c0acb3129800, color 0x3b09ce2932000, skip 383, skip 383, color 0x3409cb315a000, color 0x4b09ce4132000],
  branch [skip 7, color 0x1c0aca3129800, color 0x3c09ca2933800, skip 383, skip 383, color 0x3409ca315b800,
  color 0x5489da4133800], branch [skip 7, skip 7, color 0x2b09cb492a000, skip 383, skip 383, color
  0x3289cb315a000, color 0x4b09cb412a000], branch [skip 7, skip 7, skip 7, skip 383, skip 383, skip 383, color
  0x4c09cb315a000], skip 7, skip 7, skip 7, skip 7, skip 383, skip 383, skip 383, branch [], branch [], skip
  7], branch [branch [color 0x409a2e2498583, color 0x11badb3129800, skip 7, skip 7, skip 383, skip 383, color
  0x609a2e2498583, skip 7], branch [color 0x3c18b9030cc04, color 0x1031da312b800, skip 7, skip 7, skip 383,
  skip 383, skip 7], branch [color 0x58b9db312a000, color 0x42192a2498583, skip 7, skip 7, skip 383, skip 383,
  skip 7], branch [color 0x15b1da4933800, color 0x121aa60299583, color 0x1bc8b90309c04, skip 383, skip 383,
  skip 383, color 0x401aa62298583], branch [skip 7, color 0x1c32da3129800, color 0x3c31da2933800, skip 383,
  skip 383, skip 383], branch [skip 7, skip 7, color 0x2939db312a000, skip 383, skip 383, skip 383], branch
  [skip 7, skip 7, skip 7, skip 383, skip 383, skip 383], skip 7, skip 7, skip 7, skip 7, skip 383, skip 383,
  skip 383, skip 383, skip 7], branch [branch [color 0x4182db3129800, color 0x982da3129800, skip 7, skip 7,
  skip 383, skip 383, color 0x3d01db312a000, skip 7], branch [color 0x5b81db312a000, color 0x4581da312b800,
  skip 7, skip 7, skip 383, skip 383, skip 7], branch [color 0x5c01da312b800, color 0x40325b3129800, skip 7,
  skip 7, skip 383, skip 383, skip 7], branch [color 0x5b1db312a000, color 0x4d81da312b800, color
  0x2d81db312a000, skip 383, skip 383, skip 383, color 0x4581db312a000], branch [skip 7, color 0x14025b3129800,
  color 0x2c01db312a000, skip 383, skip 383, skip 383], branch [skip 7, skip 7, color 0x2c01da312b800, skip
  383, skip 383, skip 383], branch [skip 7, skip 7, skip 7, skip 383, skip 383, skip 383], skip 7, skip 7, skip
  7, skip 7, skip 383, skip 383, skip 383, skip 383, skip 7], branch [branch [color 0x141a5e4931800, color
  0x1c12db33a9800, color 0x3411de4bb2000, skip 383, skip 383, skip 383, color 0x5411de4bb2000], branch [skip 7,
  color 0x5409522298583, color 0x5c0ad22298583, skip 383, skip 383, skip 383, color 0x48d1da4133800], branch
  [skip 7, skip 7, color 0x3b1adb4929800, skip 383, skip 383, skip 383, color 0x4b203401d3d82], branch [skip 7,
  skip 7, skip 7, skip 383, skip 383, skip 383, color 0x1338b93c09b04], skip 7, skip 7, skip 7, skip 7, skip
  383, skip 383, skip 383, skip 383, branch [], skip 7], branch [branch [color 0x15c1da4933800, color
  0x1dbadb3129800, color 0x5b89b9030d404, skip 383, skip 383, skip 383, color 0x3b58b90309c04], branch [skip 7,
  color 0x1c3ada3129800, color 0x2459da4933800, skip 383, skip 383, skip 383], branch [skip 7, skip 7, color
  0x3941db312a000, skip 383, skip 383, skip 383], branch [skip 7, skip 7, skip 7, skip 383, skip 383, skip
  383], skip 7, skip 7, skip 7, skip 7, skip 383, skip 383, skip 383, skip 383, skip 7], branch [branch [color
  0x5c1da4933800, color 0x1d82da3129800, color 0x2581da4933800, skip 383, skip 383, skip 383, color
  0x4d81da4133800], branch [skip 7, color 0x1c025b3129800, color 0x2301da4933800, skip 383, skip 383, skip
  383], branch [skip 7, skip 7, color 0x3a81a3315b800, skip 383, skip 383, skip 383], branch [skip 7, skip 7,
  skip 7, skip 383, skip 383, skip 383], skip 7, skip 7, skip 7, skip 7, skip 383, skip 383, skip 383, skip
  383, skip 7], branch [branch [color 0x589db312a000, color 0x4d89da312b800, color 0x3d89db312a000, skip 383,
  skip 383, skip 383, color 0x4589db312a000], branch [skip 7, color 0xd654948a501, color 0x2b2122a498583, skip
  383, skip 383, skip 383], branch [skip 7, skip 7, color 0x484344e1d3d82, skip 383, skip 383, skip 383],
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

private def part42_176_2 (α : Type) (skip color : Nat → α) (branch : List α → α) : α :=
  branch [branch [branch [color 0x3b2323129800, color 0x1c0d893b01c04, color 0x4139db33aa000, skip 7, skip 7,
  color 0x5d31b1b12a000, color 0x3539db312a000, color 0xcd9893c05304, skip 7], branch [color 0xc39da312b800,
  color 0x1c3b5b3129800, skip 7, skip 7, color 0x55b9d9b12a000, color 0x2db9db312a000, color 0x6400aa2498583,
  skip 7], branch [color 0x4039db312a000, color 0x1832323129800, skip 7, skip 7, skip 383, color
  0x2831b2312b800, color 0xb5c093c01b04, skip 7], branch [color 0xb154948a501, color 0x60b120148e501, color
  0x2c39db312a000, color 0x18b958148a501, color 0x2c31b6312a000, color 0x20b920148e501, color 0xd3120148e501],
  branch [skip 7, color 0x20b1b2312b800, color 0x28b9da312b800, skip 383, color 0x28b1b2312b800, color
  0x1400d22298583, color 0x11b58c8cba501], branch [skip 7, skip 7, color 0x29bb5b3129800, skip 383, color
  0x51b231b12b800, color 0x1200aa1498583, color 0x13b58c8cba501], branch [skip 7, skip 7, skip 7, skip 383,
  color 0x5239d9b12a000, color 0x2c39db312a000, color 0x4c39db312a000], skip 7, skip 7, skip 7, skip 7, skip
  383, branch [], branch [], branch [], branch [], skip 7], branch [branch [color 0xb1b2312b800, color
  0x28b1b2314b800, color 0x40b1b4312a000, skip 7, skip 7, color 0x50b1b1b12a000, color 0x109a2a24e0583, color
  0x855893c01b04, skip 7], branch [color 0x4510aa2498583, color 0x2510aa1498583, skip 7, skip 7, color
  0xd122a2498583, color 0x2931b4b3aa000, color 0x6510aa2498583, skip 7], branch [color 0x3490a3a298583, color
  0x4e10a59298203, skip 7, skip 7, color 0x1810aa2498583, color 0x6010aa2498583, skip 7], branch [color
  0x48b84551a6582, color 0x2b10a3a498583, color 0x2b10aa2498583, color 0x18a044d1be582, color 0x310a3a298583,
  color 0x54b9893c05304, color 0x4549db312a000], branch [skip 7, color 0x4823e4e1d4582, color 0x2c90aa2498583,
  color 0x490d22298583, color 0x14d8d22298583, color 0x4e204481d3d82], branch [skip 7, skip 7, color
  0x2a10aa1498583, color 0x51b232312b980, color 0x1218aa14e0583, color 0x4ba04481d3d82], branch [skip 7, skip
  7, skip 7, color 0xd922a2498583, color 0x2b39893904304, color 0x1558a0348e501], skip 7, skip 7, skip 7, skip
  7, branch [], branch [], branch [], branch [], skip 7], branch [branch [color 0x4589b2315b800, color
  0x1389c3312a000, skip 7, skip 7, color 0x5389b1b15a000, color 0x5909c333aa000, color 0x3c09c3315a000, skip
  7], branch [color 0x400a323159800, color 0x2809b2315b800, skip 7, skip 7, skip 383, color 0x2009c3312a000,
  color 0x3809b2315b800, skip 7], branch [color 0x40934333a9800, color 0x40b1da312b800, skip 7, skip 7, skip
  383, color 0x50b1c1b12a000, color 0x38c1db312a000, skip 7], branch [color 0x130a424931800, color
  0x1c0b433129800, color 0x3b09dc2932000, color 0x5409b1b15a000, color 0x5c09c3312a000, color 0x3409c3315a000,
  color 0x4b09dc4132000], branch [skip 7, color 0x1c0a323129800, color 0x3c8a422931800, skip 383, color
  0x20b1c2312b800, color 0x3409b2315b800, color 0x548a424131800], branch [skip 7, skip 7, color
  0x2b09c3492a000, skip 383, color 0x5289b1b15a000, color 0x3289c3315a000, color 0x4b09c3412a000], branch [skip
  7, skip 7, skip 7, skip 383, color 0x5209b1b15a000, color 0x5c09c3312a000, color 0x5409dc4932000], skip 7,
  skip 7, skip 7, skip 7, skip 383, branch [], branch [], branch [], branch [], skip 7], branch [branch [color
  0x9ba323159800, color 0x11bb5b3129800, skip 7, skip 7, color 0x51ba323159800, color 0x59bb5b3129800, color
  0x6498aa2518583, skip 7], branch [color 0x303a5a5131800, color 0xe1a2a2498583, skip 7, skip 7, color
  0x1860aa24e0283, color 0x6018aa2498583, skip 7], branch [color 0x30b9b5512a000, color 0x4a18aa2498583, skip
  7, skip 7, color 0x58d232312b980, color 0x6218aa2498583, skip 7], branch [color 0x2c18a33298203, color
  0x1318a3a298583, color 0x2b18a3a498583, color 0x1b525a5131800, color 0x1b20aba4e0283, color 0x3c9d893c2cb04,
  color 0x318a3a298403], branch [skip 7, color 0x1498a65298203, color 0x2c98aa2498583, color 0x58d1db312ba00,
  color 0x39cc143c09b04, color 0x498a64298203], branch [skip 7, skip 7, color 0x289a2a2498583, color
  0x595232312b980, color 0x109a2a2498583, color 0x1535880ce2501], branch [skip 7, skip 7, skip 7, color
  0x543a32315c180, color 0x5c51db312ba00, color 0x498a64298203], skip 7, skip 7, skip 7, skip 7, branch [],
  branch [], branch [], branch [], skip 7], branch [branch [color 0x41835b3129800, color 0x982323129800, skip
  7, skip 7, skip 383, color 0x5182323129800, color 0x39835b3129800, skip 7], branch [color 0x3418a3a2c0583,
  color 0xc05a360da806, skip 7, skip 7, color 0x51da32312b980, color 0x544a4e082a06, skip 7], branch [color
  0x3401b2512b800, color 0x8510a121e501, skip 7, skip 7, skip 383, color 0x6018aa24c0583, skip 7], branch
  [color 0xb1a4222e0583, color 0x4b01b2512b800, color 0x2c18aa24c0583, skip 383, color 0x5d01b1b12a000, color
  0x3501db312a000, color 0x4501db312a000], branch [skip 7, color 0x9956148a501, color 0xd120148e501, color
  0x545a32312b980, color 0x20d120148e501, color 0x4d864481d3d82], branch [skip 7, skip 7, color
  0x2c98aa24c0583, skip 383, color 0x1498d222c0583, color 0x12d58e0c9a501], branch [skip 7, skip 7, skip 7,
  skip 383, color 0x545a32312b980, color 0x4a064481d3d82], skip 7, skip 7, skip 7, skip 7, skip 383, branch [],
  branch [], branch [], skip 7], branch [branch [color 0x141a5a4931800, color 0x250920148e501, color
  0x3b49de4932000, color 0x18815c948a501, color 0x5c11db33aa000, color 0x5c11b633da000, color 0x5449de4932000],
  branch [skip 7, color 0x18ca5a3129800, color 0x309a5a4931800, skip 383, color 0x589a5b3121800, color
  0x589a323159800, color 0x489a5a4131800], branch [skip 7, skip 7, color 0x3b49db492a000, skip 383, color
  0x3c2d893c01b04, color 0xd22a2498583, color 0x150d8c8ce2501], branch [skip 7, skip 7, skip 7, skip 383, color
  0xa542a1498583, color 0x1a50aa14e0283, color 0x228aa1498403], skip 7, skip 7, skip 7, skip 7, skip 383,
  branch [], branch [], branch [], branch [], skip 7], branch [branch [color 0x2cc0a33298203, color
  0x1340a3a298583, color 0x2b40a3a498583, color 0x1883c4d1be582, color 0x5d39db312a000, color 0x340a3a298583,
  color 0x340a3a298403], branch [skip 7, color 0x1c5c138a9c04, color 0x5bc1c1630d404, color 0x58c1db312ba00,
  color 0x29dc143c09b04, color 0x3b5c19638d304], branch [skip 7, skip 7, color 0x3ac5a4e0da806, color
  0x511a5a312b980, color 0x5ac4a4e0da806, color 0x4b064481d3d82], branch [skip 7, skip 7, skip 7, color
  0x51c232315b980, color 0x59bb5b3129a00, color 0x13598963ac304], skip 7, skip 7, skip 7, skip 7, branch [],
  branch [], branch [], branch [], skip 7], branch [branch [color 0xb4aa3a298583, color 0x1448a3a298583, color
  0x2301da4933800, skip 383, color 0x5d01db3123800, color 0x5d01b2315b800, color 0x4d025a4131800], branch [skip
  7, color 0x1260a2ac98203, color 0x5a60a2ac98203, color 0x508126148d281, color 0x1b00a2a298583, color
  0x248a2c298203], branch [skip 7, skip 7, color 0x58e22a2498583, skip 383, color 0x18822a2498583, color
  0x4b184480d3d82], branch [skip 7, skip 7, skip 7, skip 383, color 0x59c35b3129a00, color 0x260aa1498583],
  skip 7, skip 7, skip 7, skip 7, skip 383, branch [], branch [], branch [], skip 7], branch [branch [color
  0xb22a3a298583, color 0x30c01c2353d82, color 0x2c20a3a498583, skip 383, color 0x1d0a5a3129800, color
  0x2d09db312a000, color 0x4509db312a000], branch [skip 7, color 0x95d6148a501, color 0x6510a0148e501, color
  0x540a5a312b980, color 0x510a0148e501, color 0xd15a0148e501], branch [skip 7, skip 7, color 0x48439ce354582,
  skip 383, color 0x4a0d22298583, color 0x11d58e0c92501], branch [skip 7, skip 7, skip 7, skip 383, color
  0x518a32312b980, color 0x13d58e0c92501], skip 7, skip 7, skip 7, skip 7, skip 383, branch [], branch [],
  branch [], skip 7], branch [branch [color 0x4851d9c932000, color 0x5851db312a000, color 0xb2a3a298583, color
  0x53498963ac304], branch [skip 383, color 0x5cd1db3123800, color 0x5d31b2495b800, color 0x2158d4d48a601],
  branch [skip 383, color 0x49d25a3129800, color 0x29d35b3129800, color 0x1540a3a298583], branch [skip 383,
  color 0x4b51a1c933800, color 0x5b51db492a000, color 0x3dc9893c2db04], branch [skip 383, color
  0x4bd1d9a932000, color 0x5ad1db312a000, color 0x2c0aa2498583], skip 383, branch [], branch [], branch [],
  branch [], branch []], branch [skip 7, branch [color 0x5d41d9492b200, color 0x2a0a33298203, color
  0x200956148a501], branch [color 0x49c25a492b180, color 0x30920148e501, color 0x620920148e501], branch [color
  0x4b425a4933980, color 0x5b41de492b200, color 0x260920148e501], branch [color 0x4bc25a2933980, color
  0x5ac1de492b200, color 0x58920148e501], branch [], branch [], branch [], branch [], branch []], branch [skip
  7, skip 7, branch [skip 383, color 0x148d22298583, color 0x1548d22298583], branch [skip 383, color
  0x5a09db312ba00, color 0x3d9c143c09b04], branch [skip 383, color 0x5a89db312ba00, color 0x2c8aa2498583], skip
  383, branch [], branch [], branch [], branch []], branch [skip 7, skip 7, skip 7, branch [skip 383, color
  0x4b2a5a4933980, color 0x100a2a2498583], branch [skip 383, color 0x4baa5a4933980, color 0x28a2a2498583], skip
  383, branch [], branch [], branch [], branch []], branch [skip 7, skip 7, skip 7, skip 7, branch [skip 383,
  color 0x4bb21a2933980, color 0x5a9b5b3129a00], skip 383, branch [], branch [], branch [], branch []], branch
  [skip 7, skip 7, skip 7, skip 7, skip 7, skip 383, branch [], branch [], branch [], branch []], skip 7, skip
  7, skip 7, skip 7, skip 7, skip 7, skip 383, branch [], branch [], branch [], branch [], branch [], skip 7]

private def part42_176_3 (α : Type) (skip color : Nat → α) (branch : List α → α) : α :=
  branch [branch [branch [color 0x193a5b33aa000, color 0x3618411d08605, color 0x413a5b33aa000, skip 7, skip 7,
  skip 383, color 0x353a3b312a000, color 0x9da893c05304, skip 7], branch [color 0x1ba3b312a000, color
  0x545a90b881c04, skip 7, skip 7, skip 383, color 0x2dba3b312a000, color 0x64012a2498583, skip 7], branch
  [color 0x41ba3b312a000, color 0x1c3a3b3129800, skip 7, skip 7, skip 383, color 0x29ba3b312a000, color
  0x60812a2498583, skip 7], branch [color 0x458a892b01c04, color 0x60b120148e501, color 0x2c3a3b312a000, skip
  383, color 0x2c325bb12a000, color 0x20b920148e501, color 0x153e200cb1501], branch [skip 7, color
  0x653124848e501, color 0x283a3b3129800, skip 383, color 0x28325bb129800, color 0x253924848e501, color
  0xd3124848e501], branch [skip 7, skip 7, color 0x2b3a3b492a000, skip 383, skip 383, color 0x3b0a8c3c01304,
  color 0x153e3c8cb2501], branch [skip 7, skip 7, skip 7, skip 383, skip 383, color 0x2c3a3b312a000, color
  0x4c3a3b312a000], skip 7, skip 7, skip 7, skip 7, skip 383, skip 383, branch [], branch [], branch [], skip
  7], branch [branch [color 0x18b3c2312b800, color 0xb23c3129800, color 0x20b3c2312b800, skip 7, skip 7, skip
  383, color 0x109e2a2490583, color 0x8528c3c01304, skip 7], branch [color 0x52092000b5d01, color
  0x4e192d9560203, skip 7, skip 7, skip 383, color 0x2933da33ac000, color 0x65592a2498583, skip 7], branch
  [color 0x30d923a298583, color 0x4896259298203, skip 7, skip 7, color 0xd92a2318583, color 0x60d92a2498583,
  skip 7], branch [color 0x50214489d3d82, color 0x5b192a24e0583, color 0x2b592a2498583, skip 383, color
  0x3592a2498583, color 0x135e2a2490583, color 0x454a3b312a000], branch [skip 7, color 0x65092004b5d01, color
  0x5d092004b5d01, color 0x5092004b5d01, color 0x25092004b5d01, color 0xd5920048e501], branch [skip 7, skip 7,
  color 0x291e2a2490583, skip 383, color 0x533a893c01b04, color 0x150e380cb2501], branch [skip 7, skip 7, skip
  7, skip 383, color 0x5992a24e0583, color 0x130e200cb6501], skip 7, skip 7, skip 7, skip 7, skip 383, branch
  [], branch [], branch [], skip 7], branch [branch [color 0x10da3b3429800, color 0x40da3b3129800, color
  0x40da3b3129800, skip 7, skip 7, skip 383, color 0x30d23b3129800, color 0x8328c3c01304, skip 7], branch
  [color 0x1b5bd23129800, color 0xc502cd193d82, color 0x59c92a2498583, skip 7, skip 7, color 0x39b2893c04b04,
  color 0x3452893b01c04, skip 7], branch [color 0x41da3b3129800, color 0x25492a1498583, skip 7, skip 7, skip
  383, color 0x29d3da3129800, color 0x39d23b3129800, skip 7], branch [color 0x8531c5313d82, color
  0x1aa04128b0605, skip 7, skip 7, color 0x3c52b13881b04, color 0x3452c13b00c04, skip 7], branch [color
  0x18d044d193d82, color 0x48d044d193d82, color 0x38d01c5313d82, skip 383, color 0x2d5a3b3129800, color
  0x18d01c5313d82, color 0x455a3b3129800], branch [skip 7, color 0x60d120148e501, color 0xd120158cd01, color
  0xd120148e501, color 0x60d148120e501, color 0x24922c298203], branch [skip 7, skip 7, color 0x2a492a1498583,
  skip 383, color 0x124e2a1498583, color 0x4bd0448193d82], branch [skip 7, skip 7, skip 7, skip 383, color
  0x5c92a2498583, color 0x13564a0a36501], skip 7, skip 7, skip 7, skip 7, skip 383, branch [], branch [],
  branch [], skip 7], branch [branch [color 0x38a3b3159800, color 0x138a3b312a000, skip 7, skip 7, skip 383,
  color 0x590a4333aa000, color 0x3c0a3b315a000, skip 7], branch [color 0x418a3b315a000, color 0x298a3b315a000,
  skip 7, skip 7, skip 383, color 0x598a3b312a000, color 0x398a3b315a000, skip 7], branch [color
  0x40924333aa000, color 0xc23b3129800, skip 7, skip 7, skip 383, skip 383, color 0x38c23b312a000, skip 7],
  branch [color 0xc323e4931800, color 0x340a3b492a000, color 0x3b0a3c2932000, skip 383, color 0x5c0a3b312a000,
  color 0x340a3b315a000, color 0x4b0a3c4132000], branch [skip 7, color 0x180a3b3129800, color 0x380a3c2931800,
  skip 383, color 0x580a3b3129800, color 0x300a3b3159800, color 0x480a3c4131800], branch [skip 7, skip 7, color
  0x2b0a3b492a000, skip 383, skip 383, color 0x328a3b315a000, color 0x4b0a3b412a000], branch [skip 7, skip 7,
  skip 7, skip 383, skip 383, color 0x5c0a3b312a000, color 0x4a0bdc4132000], skip 7, skip 7, skip 7, skip 7,
  skip 383, skip 383, branch [], branch [], branch [], skip 7], branch [branch [color 0x3098411d08605, color
  0xd192a2498583, skip 7, skip 7, skip 383, color 0x59525b33aa000, color 0xa9b893c2d304, skip 7], branch [color
  0x31ba5d5132000, color 0xb192a2498583, skip 7, skip 7, color 0x59d3db312ba00, color 0x609a2e2498583, skip 7],
  branch [color 0x30ba5d512a000, color 0x510e20048e501, skip 7, skip 7, skip 383, color 0x2890461d30105, skip
  7], branch [color 0x2b1a63a298583, color 0x53192a2498583, color 0x2b1e2a2498583, skip 383, color
  0x1b42893b01c04, color 0x5343893b29c04, color 0x31dabc498203], branch [skip 7, color 0x350920048e501, color
  0x2b18411d08605, color 0x2d0920048e501, color 0xb10461b08105, color 0x100e200cb6501], branch [skip 7, skip 7,
  color 0x28992a2498583, skip 383, color 0x109e2a2490583, color 0x150e200cb6501], branch [skip 7, skip 7, skip
  7, skip 383, color 0x5a53db312ba00, color 0x130e200cb6501], skip 7, skip 7, skip 7, skip 7, skip 383, branch
  [], branch [], branch [], skip 7], branch [branch [color 0x41025b33aa000, color 0x4183da3129800, skip 7, skip
  7, skip 383, skip 383, color 0x65192a24c0583, skip 7], branch [color 0x3403da512b800, color 0x520920029e501,
  skip 7, skip 7, skip 383, color 0x12b0411d08605, skip 7], branch [color 0x3183da512b800, color
  0xa5118148e501, skip 7, skip 7, skip 383, color 0x60992a24c0583, skip 7], branch [color 0xb192a24c0583, color
  0x2c1923a2c0583, color 0x2b03da492b800, skip 383, skip 383, color 0x3503da312b800, color 0x45023b312a000],
  branch [skip 7, color 0x289920148e501, color 0x9920148e501, skip 383, color 0x209920148e501, color
  0x150b200c99501], branch [skip 7, skip 7, color 0x6302c11d08605, skip 383, color 0xb02c11b08605, color
  0x2192a44e0583], branch [skip 7, skip 7, skip 7, skip 383, skip 383, color 0x5992a24c0583], skip 7, skip 7,
  skip 7, skip 7, skip 383, skip 383, branch [], branch [], skip 7], branch [branch [color 0xc1bda4931800,
  color 0x250920148e501, color 0x234bda4933800, skip 383, color 0x5c125b33aa000, color 0xa120148e501, color
  0x544a3e4932000], branch [skip 7, color 0x184bda3129800, color 0x201bda4931800, skip 383, color
  0x201bda3129800, color 0x581a3b3159800, color 0x481bda4131800], branch [skip 7, skip 7, color
  0x234bda492b800, skip 383, skip 383, color 0xd12a2498583, color 0x52cbda4133800], branch [skip 7, skip 7,
  skip 7, skip 383, skip 383, color 0x1955aa2490283, color 0x534bda4133800], skip 7, skip 7, skip 7, skip 7,
  skip 383, skip 383, branch [], branch [], branch [], skip 7], branch [branch [color 0x6342a3a298583, color
  0x53412a2498583, color 0x2343da4933800, skip 383, color 0x2543da312b800, color 0x5d3a3b315a000, color
  0x4d43da4133800], branch [skip 7, color 0x352120048e501, color 0x1b28412d08605, color 0x5c13db33a9a00, color
  0x1328411d08605, color 0x1026200cb6501], branch [skip 7, skip 7, color 0x3c5ac15881c04, skip 383, color
  0x2c5bc13881b04, color 0x1526200cb6501], branch [skip 7, skip 7, skip 7, skip 383, color 0x1b42c13881b04,
  color 0x13a6200ab6501], skip 7, skip 7, skip 7, skip 7, skip 383, branch [], branch [], branch [], skip 7],
  branch [branch [color 0xc32a3a298583, color 0x140aa3a298583, color 0x231bda4933800, skip 383, color
  0x251bda312b800, color 0x5b1be25133800, color 0x4d43da4131800], branch [skip 7, color 0x209920148e501, color
  0x609920148e501, color 0x5c1bdb312ba00, color 0x9920148e501, color 0x20da2c298203], branch [skip 7, skip 7,
  color 0x3c02895b01c04, skip 383, color 0x3c028c3c01304, color 0x4b18448353d82], branch [skip 7, skip 7, skip
  7, skip 383, color 0x59c3db3129a00, color 0x20e2a1498583], skip 7, skip 7, skip 7, skip 7, skip 383, branch
  [], branch [], branch [], skip 7], branch [branch [color 0xb612a2498583, color 0x50431c0b53d82, color
  0x230bda492b800, skip 383, skip 383, color 0x2d0bda312b800, color 0x450bda312b800], branch [skip 7, color
  0x632122ac98203, color 0x60d120148e501, skip 383, color 0xd120148e501, color 0xd1320148e501], branch [skip 7,
  skip 7, color 0x59a12a2498583, skip 383, color 0x251602048e501, color 0x2612a4218583], branch [skip 7, skip
  7, skip 7, skip 383, skip 383, color 0x4bc31c0353d82], skip 7, skip 7, skip 7, skip 7, skip 383, skip 383,
  branch [], branch [], skip 7], branch [branch [skip 383, color 0x58523b312a000, color 0x58523b315a000, color
  0x3b64093c29b04], branch [skip 383, color 0x58d23b3129800, color 0x58d23b3159800, color 0x42cb8963a9b04],
  branch [skip 383, skip 383, color 0x2b523b492a000, color 0x15462a2490583], branch [skip 383, skip 383, color
  0x5b523b492a000, color 0x3253da4933800], branch [skip 383, skip 383, color 0x22d3da312b800, color
  0x5bd23b295a000], skip 383, skip 383, branch [], branch [], branch [], branch []], branch [skip 7, branch
  [color 0x2a312a2c98583, color 0x28920148e501, color 0x545a8c2bd1304], branch [skip 383, color 0x30920148e501,
  color 0x620920148e501], branch [skip 383, color 0x560920148d281, color 0x260920148e501], branch [skip 383,
  color 0x5ac3db312ba00, color 0x2b62a2498583], skip 383, branch [], branch [], branch [], branch []], branch
  [skip 7, skip 7, branch [skip 383, color 0x5192a2498583, color 0x902c11d0a605], branch [skip 383, color
  0x28195a2298583, color 0xc02b11d0a605], branch [skip 383, color 0x5ac3db3129a00, color 0x29e2a2498583], skip
  383, branch [], branch [], branch [], branch []], branch [skip 7, skip 7, skip 7, branch [skip 383, skip 383,
  color 0x100ada2290583], branch [skip 383, skip 383, color 0x2892a2498583], skip 383, skip 383, branch [],
  branch [], branch []], branch [skip 7, skip 7, skip 7, skip 7, branch [skip 383, skip 383, color
  0x5ab3db492ba00], skip 383, skip 383, branch [], branch [], branch []], branch [skip 7, skip 7, skip 7, skip
  7, skip 7, skip 383, skip 383, branch [], branch [], branch []], skip 7, skip 7, skip 7, skip 7, skip 7, skip
  7, skip 383, skip 383, branch [], branch [], branch [], branch [], skip 7]

private def part42_176_4 (α : Type) (skip color : Nat → α) (branch : List α → α) : α :=
  branch [branch [branch [color 0x18bcb312a000, color 0x458b4a312b800, skip 7, skip 7, skip 383, skip 383,
  color 0x3598893b01c04, skip 7], branch [color 0x418bcb312a000, color 0x418b4a312b800, skip 7, skip 7, skip
  383, skip 383, color 0x60a02a2498583, skip 7], branch [color 0x400bcb312a000, color 0x400b4a3129800, skip 7,
  skip 7, skip 383, skip 383, color 0x380b4a312b800, skip 7], branch [color 0x4c0b5e3129800, color
  0x4c0b59312a000, color 0x2c0bcb312a000, skip 383, skip 383, color 0x340bcb312a000, color 0x4c0b4e312a000],
  branch [skip 7, color 0x480b5a3129800, color 0x280bcb3129800, skip 383, skip 383, color 0x300bcb3129800,
  color 0xd2b24848e501], branch [skip 7, skip 7, color 0x2c0b4a312b800, skip 383, skip 383, color
  0x340bca312b800, color 0x4c0b4a312b800], branch [skip 7, skip 7, skip 7, skip 383, skip 383, skip 383, color
  0x4c0bcb312a000], skip 7, skip 7, skip 7, skip 7, skip 383, skip 383, skip 383, branch [], branch [], skip
  7], branch [branch [color 0x193db33a9800, color 0x933da33ac000, skip 7, skip 7, skip 383, skip 383, color
  0x60982a2498583, skip 7], branch [color 0x5993db33aa000, color 0x41bb5a312c000, skip 7, skip 7, skip 383,
  skip 383, skip 7], branch [color 0x5833da312b800, color 0x403b5a3129800, skip 7, skip 7, skip 383, skip 383,
  skip 7], branch [color 0x5043ac8cd3982, color 0x51c3aca49bd82, color 0x2d93db33aa000, skip 383, skip 383,
  skip 383, color 0x150b200cbd201], branch [skip 7, color 0x2041cac9d3d82, color 0x2813db33a9800, skip 383,
  skip 383, skip 383], branch [skip 7, skip 7, color 0x2c33da312b800, skip 383, skip 383, skip 383], branch
  [skip 7, skip 7, skip 7, skip 383, skip 383, skip 383], skip 7, skip 7, skip 7, skip 7, skip 383, skip 383,
  skip 383, skip 383, skip 7], branch [branch [color 0xc1bdb3129800, color 0x4c13d933aa000, color
  0x3413db4baa000, skip 383, skip 383, skip 383, color 0x4c53db312a000], branch [skip 7, color 0x481bda3129800,
  color 0x301bdb4929800, skip 383, skip 383, skip 383, color 0x401bdb3129800], branch [skip 7, skip 7, color
  0x5c0e522298583, skip 383, skip 383, skip 383, color 0x40d3da312b800], branch [skip 7, skip 7, skip 7, skip
  383, skip 383, skip 383, color 0x4b53db412a000], skip 7, skip 7, skip 7, skip 7, skip 383, skip 383, skip
  383, skip 383, branch [], skip 7], branch [branch [color 0xd9bdb312a000, color 0x4dc3d9312a000, color
  0x35c3db492a000, skip 383, skip 383, skip 383, color 0x4dc3db312a000], branch [skip 7, color 0x1043da3129800,
  color 0x301bdb492a000, skip 383, skip 383, skip 383], branch [skip 7, skip 7, color 0x24c35a312b800, skip
  383, skip 383, skip 383], branch [skip 7, skip 7, skip 7, skip 383, skip 383, skip 383], skip 7, skip 7, skip
  7, skip 7, skip 383, skip 383, skip 383, skip 383, skip 7], branch [branch [color 0x59bdb312a000, color
  0x4d9bda312b800, color 0x359bdb492a000, skip 383, skip 383, skip 383, color 0x459bdb312a000], branch [skip 7,
  color 0x141bdb312a000, color 0x3c1b5e312a000, skip 383, skip 383, skip 383], branch [skip 7, skip 7, color
  0x241b5a312b800, skip 383, skip 383, skip 383], branch [skip 7, skip 7, skip 7, skip 383, skip 383, skip
  383], skip 7, skip 7, skip 7, skip 7, skip 383, skip 383, skip 383, skip 383, skip 7], branch [branch [color
  0x5c3da312b800, color 0xd83da3129800, color 0x25835a312b800, skip 383, skip 383, skip 383, color
  0x4583da312b800], branch [skip 7, color 0x4c03da3129800, color 0x2403db312a000, skip 383, skip 383, skip
  383], branch [skip 7, skip 7, color 0x24035a3129800, skip 383, skip 383, skip 383], branch [skip 7, skip 7,
  skip 7, skip 383, skip 383, skip 383], skip 7, skip 7, skip 7, skip 7, skip 383, skip 383, skip 383, skip
  383, skip 7], branch [branch [skip 383, skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383,
  skip 383], branch [skip 383, skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383, skip 383],
  branch [skip 383, skip 383, skip 383, skip 383], skip 383, skip 383, skip 383, skip 383, skip 383, branch
  []], branch [skip 7, branch [skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383], branch
  [skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383], skip 383, skip 383, skip 383, skip
  383, skip 383], branch [skip 7, skip 7, branch [skip 383, skip 383, skip 383], branch [skip 383, skip 383,
  skip 383], branch [skip 383, skip 383, skip 383], skip 383, skip 383, skip 383, skip 383, skip 383], branch
  [skip 7, skip 7, skip 7, branch [skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383], skip
  383, skip 383, skip 383, skip 383, skip 383], branch [skip 7, skip 7, skip 7, skip 7, branch [skip 383, skip
  383, skip 383], skip 383, skip 383, skip 383, skip 383, skip 383], branch [skip 7, skip 7, skip 7, skip 7,
  skip 7, skip 383, skip 383, skip 383, skip 383, skip 383], skip 7, skip 7, skip 7, skip 7, skip 7, skip 7,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 7]

private def part42_176_5 (α : Type) (skip color : Nat → α) (branch : List α → α) : α :=
  branch [branch [branch [color 0x18c43312a000, color 0xdb442312b800, skip 7, skip 7, skip 383, skip 383, color
  0x390c4333aa000, skip 7], branch [color 0xd2010148a501, color 0x9b442312b800, skip 7, skip 7, skip 383, skip
  383, color 0x398c43312a000, skip 7], branch [color 0xa2810148a501, color 0x5482a93b00a09, skip 7, skip 7,
  skip 383, skip 383, color 0x380c43312a000, skip 7], branch [color 0xb145c4c29800, color 0x130c46492a000,
  color 0x3b0c5c2932000, skip 383, skip 383, color 0x60a010148a501, color 0x4b0c5c412a000], branch [skip 7,
  color 0x480c423129800, color 0x280c433129800, skip 383, skip 383, color 0x300c433129800, color
  0x480c433129800], branch [skip 7, skip 7, color 0x2c8c43312a000, skip 383, skip 383, color 0x328c43315a000,
  color 0x548c43312a000], branch [skip 7, skip 7, skip 7, skip 383, skip 383, skip 383, color 0x4a0bc481d3d82],
  skip 7, skip 7, skip 7, skip 7, skip 383, skip 383, skip 383, branch [], branch [], skip 7], branch [branch
  [color 0x1bc5b3129800, color 0x9345a33ac000, skip 7, skip 7, skip 383, skip 383, color 0x39545b33aa000, skip
  7], branch [color 0x31bc5d512a000, color 0x489b2a2498583, skip 7, skip 7, skip 383, color 0x609b2a2498583,
  skip 7], branch [color 0x303c5d512a000, color 0x1ca32e2618583, skip 7, skip 7, skip 383, color
  0x601b2a2498583, skip 7], branch [color 0x504bc289d3c82, color 0x50cbc2a1cbd82, color 0x2b3c5d492a000, skip
  383, skip 383, color 0x353c5b312a000, color 0x48c3ad51cb802], branch [skip 7, color 0x150820048e501, color
  0x5d0820048e501, skip 383, color 0x250820048e501, color 0x150820048e501], branch [skip 7, skip 7, color
  0x2c9b2a2498583, skip 383, color 0x149b2a2498583, color 0x4e43ac81d3d82], branch [skip 7, skip 7, skip 7,
  skip 383, skip 383, color 0x150820348e501], skip 7, skip 7, skip 7, skip 7, skip 383, skip 383, branch [],
  branch [], skip 7], branch [branch [color 0x625322ac98203, color 0x50a020148e501, color 0x3b4c5e492a000, skip
  383, skip 383, color 0x3562a2498303, color 0xd2020148e501], branch [skip 7, color 0x481c5a3129800, color
  0x381c5b3129800, skip 383, skip 383, color 0x281c5b3129800, color 0x481c5b3129800], branch [skip 7, skip 7,
  color 0x20cc5a312b800, skip 383, skip 383, color 0x4562a2498303, color 0x50cc5a312b800], branch [skip 7, skip
  7, skip 7, skip 383, skip 383, skip 383, color 0x534c5b412a000], skip 7, skip 7, skip 7, skip 7, skip 383,
  skip 383, skip 383, branch [], branch [], skip 7], branch [branch [color 0x504bc509c8582, color
  0x30cbc021d3c82, color 0x30cbc051cbd82, skip 383, skip 383, color 0x2d3c5b312a000, color 0x4d3c5b312a000],
  branch [skip 7, color 0x152020048e501, color 0x652020028e501, skip 383, color 0x252806048a501, color
  0xd2020048e501], branch [skip 7, skip 7, color 0x39c1095b01c04, skip 383, color 0x29c1413881b04, color
  0x435a89bb04104], branch [skip 7, skip 7, skip 7, skip 383, skip 383, color 0x3b59096381b04], skip 7, skip 7,
  skip 7, skip 7, skip 383, skip 383, branch [], branch [], skip 7], branch [branch [color 0x140b23a298583,
  color 0x301bc5234bd82, color 0x305bc551cbd82, skip 383, skip 383, color 0x2d1c5b312a000, color
  0x4d1c5b312a000], branch [skip 7, color 0x509820148e501, color 0x60d020148e501, skip 383, color
  0x30e22a298303, color 0x20b22c298203], branch [skip 7, skip 7, color 0x485b9c6353c82, skip 383, color
  0x48e522298303, color 0x4e1bc48353d82], branch [skip 7, skip 7, skip 7, skip 383, skip 383, color
  0x10e2a2498583], skip 7, skip 7, skip 7, skip 7, skip 383, skip 383, branch [], branch [], skip 7], branch
  [branch [color 0x18b39c50cbd82, color 0x50338c09d3c82, color 0x23045a492b800, skip 383, skip 383, color
  0x2d045a312b800, color 0x4d045a312b800], branch [skip 7, color 0x2b4e22a298583, color 0x5ae32a2498583, skip
  383, color 0x1b062a2498303, color 0x2e32a2498583], branch [skip 7, skip 7, color 0x304b9c48d3d82, skip 383,
  color 0x21862a2498303, color 0x5cc134a159c0d], branch [skip 7, skip 7, skip 7, skip 383, skip 383, color
  0x433a8c3c01904], skip 7, skip 7, skip 7, skip 7, skip 383, skip 383, branch [], branch [], skip 7], branch
  [branch [skip 383, skip 383, color 0x28545b312a000, color 0x548bc55349d82], branch [skip 383, skip 383, color
  0x28d45b3129800, color 0x4d03c509cbd82], branch [skip 383, skip 383, color 0x2d345a492b800, color
  0x1b0b9c2353c82], branch [skip 383, skip 383, skip 383, color 0x33d45b312a000], branch [skip 383, skip 383,
  skip 383, color 0x2bd45b312a000], skip 383, skip 383, skip 383, branch [], branch [], branch []], branch
  [skip 7, branch [skip 383, color 0x155bc489d3d82, color 0x162322ac98203], branch [skip 383, color
  0x14db9c24d3d82, color 0x250820148e501], branch [skip 383, skip 383, color 0x260820148e501], branch [skip
  383, skip 383, color 0x2b62a2498303], skip 383, skip 383, branch [], branch [], branch []], branch [skip 7,
  skip 7, branch [skip 383, color 0x4a03c4c9d3d82, color 0x5303cc21d3c82], branch [skip 383, skip 383, color
  0x4b03cc49d3d82], branch [skip 383, skip 383, color 0x4b03c4c9d3d82], skip 383, skip 383, branch [], branch
  [], branch []], branch [skip 7, skip 7, skip 7, branch [skip 383, skip 383, color 0x104e522298583], branch
  [skip 383, skip 383, color 0x2ce2a2498303], skip 383, skip 383, branch [], branch [], branch []], branch
  [skip 7, skip 7, skip 7, skip 7, branch [skip 383, skip 383, skip 383], skip 383, skip 383, skip 383, branch
  [], branch []], branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 383, skip 383, skip 383, branch [],
  branch []], skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 383, skip 383, skip 383, branch [], branch
  [], branch [], skip 7]

private def part42_176_6 (α : Type) (skip color : Nat → α) (branch : List α → α) : α :=
  branch [branch [branch [color 0x10b5c33a9800, color 0x410b5a33ac000, skip 7, skip 7, skip 383, skip 383,
  color 0x390b5c33aa000, skip 7], branch [color 0x598b5c312a000, color 0x41935a33ac000, skip 7, skip 7, skip
  383, skip 383, skip 7], branch [color 0x580b42312b800, color 0x40135a33a9800, skip 7, skip 7, skip 383, skip
  383, skip 7], branch [color 0xdc4db3129800, color 0x4d8b41312a000, color 0x2d8cc3312a000, skip 383, skip 383,
  skip 383, color 0x458cc3312a000], branch [skip 7, color 0x1034c23129800, color 0x2814c333a9800, skip 383,
  skip 383, skip 383], branch [skip 7, skip 7, color 0x3ab4c24933800, skip 383, skip 383, skip 383], branch
  [skip 7, skip 7, skip 7, skip 383, skip 383, skip 383], skip 7, skip 7, skip 7, skip 7, skip 383, skip 383,
  skip 383, skip 383, skip 7], branch [branch [color 0x10b5cb3a9800, color 0x410b4a33ac000, skip 7, skip 7,
  skip 383, skip 383, color 0x390b5cb3aa000, skip 7], branch [color 0x30a12a2498583, color 0x48a1522298583,
  skip 7, skip 7, skip 383, color 0x60a12a2498583, skip 7], branch [color 0x20cd44a9b0605, color
  0x1e212a2498583, skip 7, skip 7, skip 383, color 0x341b893b01c04, skip 7], branch [color 0x2c9d093b01c04,
  color 0x130cca492b800, color 0x1e3d093b01c04, skip 383, skip 383, color 0x531b893b01c04, color
  0x450ccb312a000], branch [skip 7, color 0x152da0048e501, color 0x38324c49d3d82, skip 383, color
  0x252da0048e501, color 0xd2da0048e501], branch [skip 7, skip 7, color 0x41bd093b01c04, skip 383, color
  0x531b89bc01304, color 0x4e524481d3d82], branch [skip 7, skip 7, skip 7, skip 383, skip 383, color
  0x49324481d3d82], skip 7, skip 7, skip 7, skip 7, skip 383, skip 383, branch [], branch [], skip 7], branch
  [branch [color 0xd9cdb3129800, color 0x31ca1c2353d82, color 0x3594db4baa000, skip 383, skip 383, skip 383,
  color 0x4594db33aa000], branch [skip 7, color 0x101cda3129800, color 0x381cdb3129800, skip 383, skip 383,
  skip 383], branch [skip 7, skip 7, color 0x244b5a312b800, skip 383, skip 383, skip 383], branch [skip 7, skip
  7, skip 7, skip 383, skip 383, skip 383], skip 7, skip 7, skip 7, skip 7, skip 383, skip 383, skip 383, skip
  383, skip 7], branch [branch [color 0x50324489d3d82, color 0x30a51c5323d82, color 0x5e3d093b01c04, skip 383,
  skip 383, skip 383, color 0x4514db33aa000], branch [skip 7, color 0x30254c49a3d82, color 0x2b901ab210b8a,
  skip 383, skip 383, color 0xd3da0048e501], branch [skip 7, skip 7, color 0x5c89522298583, skip 383, skip 383,
  color 0x4e324481d3d82], branch [skip 7, skip 7, skip 7, skip 383, skip 383, color 0x4bb24481d3d82], skip 7,
  skip 7, skip 7, skip 7, skip 383, skip 383, skip 383, branch [], skip 7], branch [branch [color
  0x2b0923ca98203, color 0x301d44d323d82, color 0x2c3123a498583, skip 383, skip 383, skip 383], branch [skip 7,
  color 0x301a44a353d82, color 0x5b85090329c04, skip 383, skip 383, color 0x20092a4498583], branch [skip 7,
  skip 7, color 0x485a1c6353d82, skip 383, skip 383], branch [skip 7, skip 7, skip 7, skip 383, skip 383], skip
  7, skip 7, skip 7, skip 7, skip 383, skip 383, skip 383, skip 7], branch [branch [color 0x2b492bc81da03,
  color 0x50320c09d3d82, color 0x2304da492b800, skip 383, skip 383, skip 383], branch [skip 7, color
  0x50320c09d3d82, color 0x5843893b01c04, skip 383, skip 383, color 0x49b21c00d3d82], branch [skip 7, skip 7,
  color 0x304a1c48d3d82, skip 383, skip 383], branch [skip 7, skip 7, skip 7, skip 383, skip 383], skip 7, skip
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

private def part42_176_7 (α : Type) (skip color : Nat → α) (branch : List α → α) : α :=
  branch [branch [branch [color 0x418dc33129800, color 0x9b5c23129800, skip 7, skip 7, skip 383, skip 383,
  color 0x398d433129800, skip 7], branch [color 0x3d809080a9c04, color 0x2c15c233d1800, skip 7, skip 7, skip
  383, skip 383, skip 7], branch [color 0x398c13b01c04, color 0x4035c23129800, skip 7, skip 7, skip 383, skip
  383, skip 7], branch [color 0x500bc49a51582, color 0x4018923b01c04, color 0x1b80b16381c04, skip 383, skip
  383, skip 383, color 0x458d433129800], branch [skip 7, color 0x1435c23129800, color 0x2c35c63129800, skip
  383, skip 383, skip 383], branch [skip 7, skip 7, color 0x3ab5c24931800, skip 383, skip 383, skip 383],
  branch [skip 7, skip 7, skip 7, skip 383, skip 383, skip 383], skip 7, skip 7, skip 7, skip 7, skip 383, skip
  383, skip 383, skip 383, skip 7], branch [branch [color 0x418dcb3129800, color 0x418dca3129800, skip 7, skip
  7, skip 383, skip 383, color 0x398d4b3129800, skip 7], branch [color 0x3424aa2498583, color 0x1c3d413b00c04,
  skip 7, skip 7, skip 383, color 0x359d313881c04, skip 7], branch [color 0x300dca5129800, color
  0x82d4a120e501, skip 7, skip 7, skip 383, color 0x6024aa2498583, skip 7], branch [color 0xb24aa2498583, color
  0x498c23b29404, color 0x2c24aa2498583, skip 383, skip 383, color 0x350dcb3129800, color 0x450dcb3129800],
  branch [skip 7, color 0x4dd39c24d1582, color 0xad20158cd01, skip 383, color 0x60ad48120e501, color
  0x4dd3c481d1582], branch [skip 7, skip 7, color 0x2d24aa2498583, skip 383, color 0x1524aa2498583, color
  0x4e539c84d4582], branch [skip 7, skip 7, skip 7, skip 383, skip 383, color 0x159b093901b04], skip 7, skip 7,
  skip 7, skip 7, skip 383, skip 383, branch [], branch [], skip 7], branch [branch [color 0x251cae049a583,
  color 0x41b5d23129800, skip 7, skip 7, skip 383, skip 383, skip 7], branch [color 0x309ca3a298583, color
  0x509caa2498583, skip 7, skip 7, skip 383, color 0x609caa2498583, skip 7], branch [color 0x303dd25129800,
  color 0x3c4d090329c04, skip 7, skip 7, skip 383, skip 7], branch [color 0x2b1ca3ca98203, color
  0x48411aa4d3d82, color 0x2b1ca3a498583, skip 383, skip 383, skip 383], branch [skip 7, color 0x48439aa4d1582,
  color 0x2a1cae049a583, skip 383, skip 383, color 0x4a43ac81d1582], branch [skip 7, skip 7, color
  0x2d1caa2498583, skip 383, skip 383], branch [skip 7, skip 7, skip 7, skip 383, skip 383], skip 7, skip 7,
  skip 7, skip 7, skip 383, skip 383, skip 383, skip 7], branch [branch [color 0x122caa0498d83, color
  0x3828c26301404, color 0x5828b16381c04, skip 383, skip 383, skip 383, color 0x459d5b3129800], branch [skip 7,
  color 0xcd4a120e501, color 0x60cd48120e501, skip 383, skip 383, skip 383], branch [skip 7, skip 7, color
  0x3c1da33129800, skip 383, skip 383, skip 383], branch [skip 7, skip 7, skip 7, skip 383, skip 383, skip
  383], skip 7, skip 7, skip 7, skip 7, skip 383, skip 383, skip 383, skip 383, skip 7], branch [branch [color
  0x130ca3a298583, color 0x30239ca354582, color 0x2c0ca3a498583, skip 383, skip 383, skip 383, color
  0x40ca3a298583], branch [skip 7, color 0x2a0ca33298203, color 0x2b0ca2a498583, skip 383, skip 383, color
  0x20ca2c298203], branch [skip 7, skip 7, color 0x48239ce354582, skip 383, skip 383, color 0x4e239c8354582],
  branch [skip 7, skip 7, skip 7, skip 383, skip 383, color 0x10caa2498583], skip 7, skip 7, skip 7, skip 7,
  skip 383, skip 383, skip 383, branch [], skip 7], branch [branch [color 0x2b44a3ca98203, color
  0x30811c2353d82, color 0x2b44a3a498583, skip 383, skip 383, skip 383], branch [skip 7, color 0x31811c2353d82,
  color 0x385d315881c04, skip 383, skip 383, color 0x4a03c481d1582], branch [skip 7, skip 7, color
  0x59c5316380c04, skip 383, skip 383], branch [skip 7, skip 7, skip 7, skip 383, skip 383], skip 7, skip 7,
  skip 7, skip 7, skip 383, skip 383, skip 383, skip 7], branch [branch [color 0x2c64a3ca98203, color
  0x1364a3a298583, color 0x5c64a3a298583, skip 383, skip 383, skip 383], branch [skip 7, color 0x48339c18d1582,
  color 0x4dba85b90cd08, skip 383, skip 383, color 0x49b39c80d4582], branch [skip 7, skip 7, color
  0x60854a120e501, skip 383, skip 383], branch [skip 7, skip 7, skip 7, skip 383, skip 383], skip 7, skip 7,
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
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 7]

private def tree42_176 (α : Type) (skip color : Nat → α) (branch : List α → α) : α :=
  branch [(part42_176_0 α skip color branch), (part42_176_1 α skip color branch), (part42_176_2 α skip color
  branch), (part42_176_3 α skip color branch), (part42_176_4 α skip color branch), (part42_176_5 α skip color
  branch), (part42_176_6 α skip color branch), (part42_176_7 α skip color branch), branch [branch [branch
  [color 0x3b10dc4bb1800, color 0x4c10c133da000, color 0x3410c34baa000, skip 383, skip 383, skip 383, color
  0x4b50dc4132000], branch [skip 7, color 0x4818c23159800, color 0x3018c34929800, skip 383, skip 383, skip 383,
  color 0x4818dc4131800], branch [skip 7, skip 7, color 0x1428aa21d0583, skip 383, skip 383, skip 383, color
  0x48d35c4132000], branch [skip 7, skip 7, skip 7, skip 383, skip 383, skip 383, color 0x4b50c3412a000], skip
  7, skip 7, skip 7, skip 7, skip 383, skip 383, skip 383, skip 383, branch [], skip 7], branch [branch [color
  0xd995c4bb2000, color 0x15c0c24933800, color 0x35b8c3492a000, skip 383, skip 383, skip 383, color
  0x4db8dc4132000], branch [skip 7, color 0x103b424931800, color 0x18414333a9800, skip 383, skip 383, skip
  383], branch [skip 7, skip 7, color 0x34595b4baa000, skip 383, skip 383, skip 383], branch [skip 7, skip 7,
  skip 7, skip 383, skip 383, skip 383], skip 7, skip 7, skip 7, skip 7, skip 383, skip 383, skip 383, skip
  383, skip 7], branch [branch [color 0x5b8dc4931800, color 0x4db8c23159800, color 0x1db8c33129800, skip 383,
  skip 383, skip 383, color 0x4db8dc4131800], branch [skip 7, color 0x143b424931800, color 0x1c3b463129800,
  skip 383, skip 383, skip 383], branch [skip 7, skip 7, color 0x1c3b5a3129800, skip 383, skip 383, skip 383],
  branch [skip 7, skip 7, skip 7, skip 383, skip 383, skip 383], skip 7, skip 7, skip 7, skip 7, skip 383, skip
  383, skip 383, skip 383, skip 7], branch [branch [color 0x3580c24933800, color 0x3d80c24931800, color
  0x3580c3492a000, skip 383, skip 383, skip 383, color 0x4d80dc4132000], branch [skip 7, color 0x3c03424931800,
  color 0x3401434baa000, skip 383, skip 383, skip 383], branch [skip 7, skip 7, color 0x1c83423129800, skip
  383, skip 383, skip 383], branch [skip 7, skip 7, skip 7, skip 383, skip 383, skip 383], skip 7, skip 7, skip
  7, skip 7, skip 383, skip 383, skip 383, skip 383, skip 7], branch [branch [color 0x5894333aa000, color
  0x3d8c5b3129800, color 0x4d8b42312b800, skip 383, skip 383, skip 383, color 0x4d8c5b312a000], branch [skip 7,
  color 0x28d210148a501, color 0xd214948a501, skip 383, skip 383, skip 383], branch [skip 7, skip 7, color
  0x30409c2353d82, skip 383, skip 383, skip 383], branch [skip 7, skip 7, skip 7, skip 383, skip 383, skip
  383], skip 7, skip 7, skip 7, skip 7, skip 383, skip 383, skip 383, skip 383, skip 7], branch [branch [skip
  383, skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383, skip 383], branch [skip 383, skip
  383, skip 383, skip 383], branch [skip 383, skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip
  383, skip 383], skip 383, skip 383, skip 383, skip 383, skip 383, branch []], branch [skip 7, branch [skip
  383, skip 383, skip 383], branch [skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383],
  branch [skip 383, skip 383, skip 383], skip 383, skip 383, skip 383, skip 383, skip 383], branch [skip 7,
  skip 7, branch [skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383], branch [skip 383, skip
  383, skip 383], skip 383, skip 383, skip 383, skip 383, skip 383], branch [skip 7, skip 7, skip 7, branch
  [skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383], skip 383, skip 383, skip 383, skip
  383, skip 383], branch [skip 7, skip 7, skip 7, skip 7, branch [skip 383, skip 383, skip 383], skip 383, skip
  383, skip 383, skip 383, skip 383], branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 383, skip 383, skip
  383, skip 383, skip 383], skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 7], branch [branch [branch [color 0x3b18ce4931800, color 0x1348ca4933800, color
  0x3448cb492a000, skip 383, skip 383, skip 383, color 0x5348ce4132000], branch [skip 7, color 0x3018ca4959800,
  color 0x1848cb3129800, skip 383, skip 383, skip 383, color 0x4018cb3159800], branch [skip 7, skip 7, color
  0x3448ca492b800, skip 383, skip 383, skip 383, color 0x5448ca4933800], branch [skip 7, skip 7, skip 7, skip
  383, skip 383, skip 383, color 0x5348cb412a000], skip 7, skip 7, skip 7, skip 7, skip 383, skip 383, skip
  383, skip 383, branch [], skip 7], branch [branch [color 0x63422a2498583, color 0x1340ca4933800, color
  0x65990b8a9c04, skip 383, skip 383, skip 383, color 0x4538cb315a000], branch [skip 7, color 0x4dc0454632d87,
  color 0x3525a0028e501, skip 383, skip 383, color 0x45e24860dac86], branch [skip 7, skip 7, color
  0x1c3c138a9c04, skip 383, skip 383, color 0x135991e38c304], branch [skip 7, skip 7, skip 7, skip 383, skip
  383, color 0x42e52060dac86], skip 7, skip 7, skip 7, skip 7, skip 383, skip 383, skip 383, branch [], skip
  7], branch [branch [color 0xc322a2498583, color 0x4b38da5131800, color 0x140a2a2498583, skip 383, skip 383,
  skip 383, color 0x4518cb315a000], branch [skip 7, color 0x9ad6148a501, color 0x20d2a0148e501, skip 383, skip
  383, color 0x20aa2ac98203], branch [skip 7, skip 7, color 0x148a522298583, skip 383, skip 383, color
  0x48a522298583], branch [skip 7, skip 7, skip 7, skip 383, skip 383, color 0x4b5d4481d3d82], skip 7, skip 7,
  skip 7, skip 7, skip 383, skip 383, skip 383, branch [], skip 7], branch [branch [color 0x340ca4933800, color
  0x3b00ca4931800, color 0x639893b29c04, skip 383, skip 383, skip 383, color 0x4b00ca4133800], branch [skip 7,
  color 0x632a02249ad83, color 0x136282249ad83, skip 383, skip 383, color 0x36282249ad83], branch [skip 7, skip
  7, color 0x584b1c48d3d82, skip 383, skip 383, color 0x1e22a2498583], branch [skip 7, skip 7, skip 7, skip
  383, skip 383, color 0x4b1d4480d3d82], skip 7, skip 7, skip 7, skip 7, skip 383, skip 383, skip 383, branch
  [], skip 7], branch [branch [color 0x2a09c09d30605, color 0x50434489d3d82, color 0x30c51c2353d82, skip 383,
  skip 383, skip 383, color 0x450cdb312a000], branch [skip 7, color 0x2895a0148e501, color 0x92d6148a501, skip
  383, skip 383, color 0xd12a0148e501], branch [skip 7, skip 7, color 0x30451c2353d82, skip 383, skip 383,
  color 0x1e22a2498583], branch [skip 7, skip 7, skip 7, skip 383, skip 383, color 0x4e451c0353d82], skip 7,
  skip 7, skip 7, skip 7, skip 383, skip 383, skip 383, branch [], skip 7], branch [branch [skip 383, skip 383,
  skip 383, color 0x3050cb315a000], branch [skip 383, skip 383, skip 383, color 0x33d0cb3159800], branch [skip
  383, skip 383, skip 383, color 0x3c618a3c29304], branch [skip 383, skip 383, skip 383, color
  0x3861893c29b04], branch [skip 383, skip 383, skip 383, skip 383], skip 383, skip 383, skip 383, skip 383,
  branch [], branch []], branch [skip 7, branch [skip 383, skip 383, color 0x228da0148e501], branch [skip 383,
  skip 383, color 0x200ad6148a501], branch [skip 383, skip 383, color 0x620aa0148e501], branch [skip 383, skip
  383, skip 383], skip 383, skip 383, skip 383, branch [], branch []], branch [skip 7, skip 7, branch [skip
  383, skip 383, color 0x2a35c860dac86], branch [skip 383, skip 383, color 0x4d834c49d3d82], branch [skip 383,
  skip 383, skip 383], skip 383, skip 383, skip 383, branch [], branch []], branch [skip 7, skip 7, skip 7,
  branch [skip 383, skip 383, color 0x154ad22498583], branch [skip 383, skip 383, skip 383], skip 383, skip
  383, skip 383, branch [], branch []], branch [skip 7, skip 7, skip 7, skip 7, branch [skip 383, skip 383,
  skip 383], skip 383, skip 383, skip 383, branch [], branch []], branch [skip 7, skip 7, skip 7, skip 7, skip
  7, skip 383, skip 383, skip 383, skip 383, branch []], skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip
  383, skip 383, skip 383, skip 383, branch [], branch [], skip 7], branch [branch [branch [color
  0x6229ae049a583, color 0x15cb5a4933800, color 0x35cbdb492a000, skip 383, skip 383, skip 383, color
  0x4029aa2498583], branch [skip 7, color 0x101b5a4931800, color 0x184bdb3129800, skip 383, skip 383, skip
  383], branch [skip 7, skip 7, color 0x344bdb492a000, skip 383, skip 383, skip 383], branch [skip 7, skip 7,
  skip 7, skip 383, skip 383, skip 383], skip 7, skip 7, skip 7, skip 7, skip 383, skip 383, skip 383, skip
  383, skip 7], branch [branch [color 0xb195d4bb1800, color 0x3409aa2498583, color 0x1309aa2498583, skip 383,
  skip 383, skip 383, color 0x43515d4bb2000], branch [skip 7, color 0x298e233298203, color 0x58244ac9d3d82,
  skip 383, skip 383, color 0x209ae4498203], branch [skip 7, skip 7, color 0x1489ae5498203, skip 383, skip 383,
  color 0x489ae4498203], branch [skip 7, skip 7, skip 7, skip 383, skip 383, color 0x4b242c81d3d82], skip 7,
  skip 7, skip 7, skip 7, skip 383, skip 383, skip 383, branch [], skip 7], branch [branch [color
  0x2b09a3ca98203, color 0x1343da4931800, color 0x1b43dd4929800, skip 383, skip 383, skip 383], branch [skip 7,
  color 0x3209ae049a583, color 0x1209ae049a583, skip 383, skip 383, color 0x2009aa4498583], branch [skip 7,
  skip 7, color 0x14a9a65498203, skip 383, skip 383], branch [skip 7, skip 7, skip 7, skip 383, skip 383], skip
  7, skip 7, skip 7, skip 7, skip 383, skip 383, skip 383, skip 7], branch [branch [color 0x2b49abce18203,
  color 0x4b03da5131800, color 0x1361aa2498583, skip 383, skip 383, skip 383], branch [skip 7, color
  0x622986049a583, color 0x3e4096329c04, skip 383, skip 383, color 0x13b1c1038d304], branch [skip 7, skip 7,
  color 0x58341ac8d3d82, skip 383, skip 383], branch [skip 7, skip 7, skip 7, skip 383, skip 383], skip 7, skip
  7, skip 7, skip 7, skip 383, skip 383, skip 383, skip 7], branch [branch [color 0x2b61aa4a18583, color
  0x5044c289d3d82, color 0x30c4c2a1d3d82, skip 383, skip 383, skip 383], branch [skip 7, color 0x5044c289d3d82,
  color 0x31c4c2a1d3d82, skip 383, skip 383, color 0x1250a00c96501], branch [skip 7, skip 7, color
  0x3044c2a1d3d82, skip 383, skip 383], branch [skip 7, skip 7, skip 7, skip 383, skip 383], skip 7, skip 7,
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
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 7], branch [branch [branch [color 0x3dc85b312a000,
  color 0xd985b3129800, color 0x35c85a492b800, skip 383, skip 383, skip 383, color 0x45c85b312a000], branch
  [skip 7, color 0x3c185b3129800, color 0x14485b312a000, skip 383, skip 383, skip 383], branch [skip 7, skip 7,
  color 0x4c185a3129800, skip 383, skip 383, skip 383], branch [skip 7, skip 7, skip 7, skip 383, skip 383,
  skip 383], skip 7, skip 7, skip 7, skip 7, skip 383, skip 383, skip 383, skip 383, skip 7], branch [branch
  [color 0xb2c2a21e0583, color 0x648c2a21e0583, color 0x638c23b29404, skip 383, skip 383, skip 383, color
  0x48c2bc498203], branch [skip 7, color 0x55a04489d3d82, color 0x3289aa24c0583, skip 383, skip 383, color
  0x289aa24c0583], branch [skip 7, skip 7, color 0x34a01c2353d82, skip 383, skip 383, color 0x209aa44e0583],
  branch [skip 7, skip 7, skip 7, skip 383, skip 383, color 0x489d222c0583], skip 7, skip 7, skip 7, skip 7,
  skip 383, skip 383, skip 383, branch [], skip 7], branch [branch [color 0x2b41aa24c0583, color
  0x2b41a3a2c0583, color 0x13405a492b800, skip 383, skip 383, skip 383], branch [skip 7, color 0x52484009d3d82,
  color 0x405e093b01c04, skip 383, skip 383, color 0x105e096381b04], branch [skip 7, skip 7, color
  0x3149c9a0db10d, skip 383, skip 383], branch [skip 7, skip 7, skip 7, skip 383, skip 383], skip 7, skip 7,
  skip 7, skip 7, skip 383, skip 383, skip 383, skip 7], branch [branch [color 0x2c09a3cac0203, color
  0x1431a3a2c0583, color 0x4b385a5129800, skip 383, skip 383, skip 383], branch [skip 7, color 0x5258449b53d82,
  color 0x31d81c2353d82, skip 383, skip 383, color 0x4a584481d3d82], branch [skip 7, skip 7, color
  0x518d6149a501, skip 383, skip 383], branch [skip 7, skip 7, skip 7, skip 383, skip 383], skip 7, skip 7,
  skip 7, skip 7, skip 383, skip 383, skip 383, skip 7], branch [branch [color 0x2ce42a2498583, color
  0x3b405a492c000, color 0x3b405a4929800, skip 383, skip 383, skip 383], branch [skip 7, color 0x403e093b01c04,
  color 0x51b00c09d3d82, skip 383, skip 383, color 0x13b6410389b04], branch [skip 7, skip 7, color
  0x55b00c09d3d82, skip 383, skip 383], branch [skip 7, skip 7, skip 7, skip 383, skip 383], skip 7, skip 7,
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
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 7], branch [branch [branch [skip 383, skip 383, skip
  383, skip 383], branch [skip 383, skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383, skip
  383], branch [skip 383, skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383, skip 383], skip
  383, skip 383, skip 383, skip 383, skip 383, branch []], branch [skip 7, branch [skip 383, skip 383, skip
  383], branch [skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383], branch [skip 383, skip
  383, skip 383], skip 383, skip 383, skip 383, skip 383, skip 383], branch [skip 7, skip 7, branch [skip 383,
  skip 383, skip 383], branch [skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383], skip 383,
  skip 383, skip 383, skip 383, skip 383], branch [skip 7, skip 7, skip 7, branch [skip 383, skip 383, skip
  383], branch [skip 383, skip 383, skip 383], skip 383, skip 383, skip 383, skip 383, skip 383], branch [skip
  7, skip 7, skip 7, skip 7, branch [skip 383, skip 383, skip 383], skip 383, skip 383, skip 383, skip 383,
  skip 383], branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 383, skip 383, skip 383, skip 383, skip 383],
  skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 7], branch [branch [branch [skip 383, skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip
  383, skip 383], branch [skip 383, skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383, skip
  383], branch [skip 383, skip 383, skip 383, skip 383], skip 383, skip 383, skip 383, skip 383, skip 383,
  branch []], branch [skip 7, branch [skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383],
  branch [skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383], skip 383, skip 383, skip 383,
  skip 383, branch []], branch [skip 7, skip 7, branch [skip 383, skip 383, skip 383], branch [skip 383, skip
  383, skip 383], branch [skip 383, skip 383, skip 383], skip 383, skip 383, skip 383, skip 383, branch []],
  branch [skip 7, skip 7, skip 7, branch [skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383],
  skip 383, skip 383, skip 383, skip 383, branch []], branch [skip 7, skip 7, skip 7, skip 7, branch [skip 383,
  skip 383, skip 383], skip 383, skip 383, skip 383, skip 383, branch []], branch [skip 7, skip 7, skip 7, skip
  7, skip 7, skip 383, skip 383, skip 383, skip 383, branch []], skip 7, skip 7, skip 7, skip 7, skip 7, skip
  7, skip 383, skip 383, skip 383, skip 383, skip 383, branch [], skip 7], branch [branch [branch [skip 383,
  skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383],
  branch [skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383], skip 383, skip 383, skip 383,
  skip 383, skip 383], branch [skip 7, branch [skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip
  383], branch [skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383], skip 383, skip 383, skip
  383, skip 383, branch []], branch [skip 7, skip 7, branch [skip 383, skip 383], branch [skip 383, skip 383],
  branch [skip 383, skip 383], skip 383, skip 383, skip 383, skip 383], branch [skip 7, skip 7, skip 7, branch
  [skip 383, skip 383], branch [skip 383, skip 383], skip 383, skip 383, skip 383, skip 383], branch [skip 7,
  skip 7, skip 7, skip 7, branch [skip 383, skip 383], skip 383, skip 383, skip 383, skip 383], branch [skip 7,
  skip 7, skip 7, skip 7, skip 7, skip 383, skip 383, skip 383, skip 383], skip 7, skip 7, skip 7, skip 7, skip
  7, skip 7, skip 383, skip 383, skip 383, skip 383, skip 383, skip 7], branch [branch [branch [skip 383, skip
  383, skip 383, skip 383], branch [skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383],
  branch [skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383], skip 383, skip 383, skip 383,
  skip 383, skip 383], branch [skip 7, branch [skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip
  383], branch [skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383], skip 383, skip 383, skip
  383, skip 383, branch []], branch [skip 7, skip 7, branch [skip 383, skip 383], branch [skip 383, skip 383],
  branch [skip 383, skip 383], skip 383, skip 383, skip 383, skip 383], branch [skip 7, skip 7, skip 7, branch
  [skip 383, skip 383], branch [skip 383, skip 383], skip 383, skip 383, skip 383, skip 383], branch [skip 7,
  skip 7, skip 7, skip 7, branch [skip 383, skip 383], skip 383, skip 383, skip 383, skip 383], branch [skip 7,
  skip 7, skip 7, skip 7, skip 7, skip 383, skip 383, skip 383, skip 383], skip 7, skip 7, skip 7, skip 7, skip
  7, skip 7, skip 383, skip 383, skip 383, skip 383, skip 383, skip 7], branch [branch [branch [skip 383, skip
  383, skip 383, skip 383], branch [skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383],
  branch [skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383], skip 383, skip 383, skip 383,
  skip 383, skip 383], branch [skip 7, branch [skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip
  383], branch [skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383], skip 383, skip 383, skip
  383, skip 383, branch []], branch [skip 7, skip 7, branch [skip 383, skip 383], branch [skip 383, skip 383],
  branch [skip 383, skip 383], skip 383, skip 383, skip 383, skip 383], branch [skip 7, skip 7, skip 7, branch
  [skip 383, skip 383], branch [skip 383, skip 383], skip 383, skip 383, skip 383, skip 383], branch [skip 7,
  skip 7, skip 7, skip 7, branch [skip 383, skip 383], skip 383, skip 383, skip 383, skip 383], branch [skip 7,
  skip 7, skip 7, skip 7, skip 7, skip 383, skip 383, skip 383, skip 383], skip 7, skip 7, skip 7, skip 7, skip
  7, skip 7, skip 383, skip 383, skip 383, skip 383, skip 383, skip 7], branch [branch [branch [skip 383, skip
  383, skip 383, skip 383], branch [skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383],
  branch [skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383], skip 383, skip 383, skip 383,
  skip 383, skip 383], branch [skip 7, branch [skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip
  383], branch [skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383], skip 383, skip 383, skip
  383, skip 383, branch []], branch [skip 7, skip 7, branch [skip 383, skip 383], branch [skip 383, skip 383],
  branch [skip 383, skip 383], skip 383, skip 383, skip 383, skip 383], branch [skip 7, skip 7, skip 7, branch
  [skip 383, skip 383], branch [skip 383, skip 383], skip 383, skip 383, skip 383, skip 383], branch [skip 7,
  skip 7, skip 7, skip 7, branch [skip 383, skip 383], skip 383, skip 383, skip 383, skip 383], branch [skip 7,
  skip 7, skip 7, skip 7, skip 7, skip 383, skip 383, skip 383, skip 383], skip 7, skip 7, skip 7, skip 7, skip
  7, skip 7, skip 383, skip 383, skip 383, skip 383, skip 383, skip 7], branch [branch [skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383, skip 383, skip 383], branch
  [skip 383, skip 383, skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383, skip 383, skip
  383], branch [skip 383, skip 383, skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383, skip
  383, skip 383], branch [skip 383, skip 383, skip 383, skip 383, skip 383], skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383], branch [skip 7, branch [skip 383, skip 383, skip 383, skip 383, skip
  383], branch [skip 383, skip 383, skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383, skip
  383, skip 383], branch [skip 383, skip 383, skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip
  383, skip 383, skip 383], branch [skip 383, skip 383, skip 383, skip 383, skip 383], skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383, branch []], branch [skip 7, skip 7, branch [skip 383, skip 383, skip 383,
  skip 383], branch [skip 383, skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383, skip 383],
  branch [skip 383, skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383, skip 383], skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383], branch [skip 7, skip 7, skip 7, branch [skip 383, skip
  383, skip 383, skip 383], branch [skip 383, skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip
  383, skip 383], branch [skip 383, skip 383, skip 383, skip 383], skip 383, skip 383, skip 383, skip 383, skip
  383, skip 383], branch [skip 7, skip 7, skip 7, skip 7, branch [skip 383, skip 383, skip 383, skip 383],
  branch [skip 383, skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383, skip 383], skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383], branch [skip 7, skip 7, skip 7, skip 7, skip 7, branch
  [skip 383, skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383, skip 383], skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383], branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, branch
  [skip 383, skip 383, skip 383, skip 383], skip 383, skip 383, skip 383, skip 383, skip 383, skip 383], branch
  [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383], skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 7]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 35000000 in
private def checked42_176 := need_of_tree (42,176) tree42_176 (by decide +kernel)

private def part42_644_0 (α : Type) (skip color : Nat → α) (branch : List α → α) : α :=
  branch [branch [branch [color 0xb191a312b800, color 0x5b191a312b800, color 0x23191a315a800, color
  0x1b291a3129800, color 0x3b191a315a800, color 0x23191a312b800, color 0x4139bc0529304, color 0x5b191a315a800,
  color 0x4b191a315a800], branch [color 0x3191a312b800, skip 15, color 0x40191b312a000, color 0x101a9a312b800,
  color 0x38191aa932000, color 0x502119b12b800, color 0x30191b312a000, color 0x58191b312a000, color
  0x48191b312a000], branch [skip 15, color 0x18291a3129800, color 0x20191a4932800, color 0x20191a312b800, color
  0x3140d8125ac86, color 0x58191a3932800, color 0x50191a4932800], branch [skip 15, skip 15, color
  0x38991b312a000, color 0x50a119b12b800, color 0x28991b312a000, color 0x38991b312a000, color 0x48991b312a000],
  skip 15, skip 15, branch [skip 15, skip 15, color 0x34191aa133800, color 0x52191a315a800, color
  0x5c191b312a000, color 0x2db9b1012d404, color 0x54191ac932000], skip 15, skip 15, skip 15, branch [color
  0x53991a2933800, color 0x5a991b312a000, color 0x4b991aa932000, skip 15], branch [], branch [], branch [],
  branch [], skip 15, skip 15], branch [branch [color 0x23c11a3129800, skip 15, color 0x2bc91a3129800, color
  0x3164d8125ab86, color 0x2960d8125ab86, skip 15, skip 15], branch [color 0x9229b33a9800, color
  0x10a29b3129800, color 0x40a11b3159800, color 0x18a11b3129800, color 0x38c91a2931800, color 0x58a11b3129800,
  color 0x30a11b3159800, color 0x58c11a3931800, color 0x50c91a4931800], branch [color 0x18211b3129800, skip 15,
  color 0x3d49b1010d404, color 0x30491a4929800, color 0x338504bcd4582, color 0x3d49e1030d404, color
  0x3549e1030d404, color 0x4b850c04d3d82], branch [skip 15, color 0x194a9a33a9800, color 0x21c91a4931800, color
  0x59a11b3129800, color 0x35e0d8125ac86, color 0x59c11a3931800, color 0x51c91a4931800], branch [skip 15, skip
  15, color 0x24581b450a605, color 0x3558d81232c86, color 0xde29b2d08605, color 0x4c050c04d3d82], skip 15, skip
  15, branch [skip 15, skip 15, color 0x6211c0350e201, color 0x5c211b3129a00, color 0x2bc9b1010d404, color
  0xa11c0350e201], skip 15, skip 15, skip 15, branch [color 0x5aa11b3129a00, color 0x2bc9b1018d404, skip 15],
  branch [], branch [], branch [], skip 15, skip 15], branch [branch [color 0x3b11a3129800, color
  0x41b10a312b800, color 0x41b94b312a000, color 0x15b1ca312b800, color 0x29b94b312a000, color 0x51b149b12a000,
  color 0x31b94b312a000, color 0x592a01558b86, color 0x4d38bc84d3982], branch [color 0x1b391a312b800, skip 15,
  color 0x23391a312b800, color 0x55b8bc8cd3982, color 0x2b391a312b800, color 0x21850212e0583, color
  0x11850212e0583, color 0x1498431d0a605, color 0x4dbd0c84d3982], branch [skip 15, color 0x11ba9a312b800, color
  0x49b91b312a000, color 0x51b919b12a000, color 0x29b91b312a000, color 0x59b91b312a000, color 0x49b91b312a000],
  branch [skip 15, skip 15, color 0x20311a312b800, color 0x103a9a3129800, color 0x28311a312b800, color
  0x58391a312b800, color 0x48391a312b800], skip 15, skip 15, branch [skip 15, skip 15, color 0x34391b212b800,
  color 0x143a9b3129800, color 0x523919b12a000, color 0x2c391b312a000, color 0x4c391b312a000], skip 15, skip
  15, skip 15, branch [color 0x12b9cb312a000, color 0x52b919b12a000, color 0x4ab91b312a000, skip 15], branch
  [], branch [], branch [], branch [], skip 15, skip 15], branch [branch [color 0x40d1863b01404, color
  0xa9e5ba88108, skip 1023, color 0x40d1823b01404, color 0x343d0cba51582, color 0x18d11a3129800, color
  0x30d11b3129800, color 0x58d11b3129800, color 0x48d11b3129800], branch [color 0x4d9c318aa605, skip 15, color
  0x59cd0212e0583, color 0x34d1c01d0ca01, color 0x4dbd0cbb51582, color 0x3931bc0529304, color 0x21cd0212e0583,
  color 0x4dbd0c84d1582], branch [skip 15, color 0x505c9b40aa605, color 0x205c9b40aa605, color 0x19521b33a9800,
  color 0x29d11b3129800, color 0x39d11b3129800, color 0x49d11b3129800], branch [skip 15, skip 15, color
  0x21d81b450a605, color 0x13a9e5ba88508, color 0x9d85318aa605, color 0x49bd3c80d1582], skip 15, skip 15,
  branch [skip 15, skip 15, color 0x5bd6310129c04, color 0x59d14a312b980, color 0x2db1b13905404, color
  0xa5640350ca01], skip 15, skip 15, skip 15, branch [color 0x5ad14a312b980, color 0x133d0cbcd1582, skip 15],
  branch [], branch [], branch [], skip 15, skip 15], branch [branch [color 0xbb11a3159800, color
  0x118a9b312a000, skip 1023, color 0x1b891b3129800, color 0x518919b15a000, color 0x59891b312a000, skip 1023,
  skip 1023], branch [color 0x40091a3159800, color 0x100a1b312b800, color 0x38091a4931800, color
  0x30094b192a000, color 0x100a1b3159800, color 0x20091b312a000, color 0x58091c3932000, color 0x50091a4933800],
  branch [skip 1023, color 0x40b10a312b800, color 0x38929b33a9800, color 0x10b29a312b800, color
  0x109acb3129800, color 0x509299b3aa000, color 0x38c11b312a000, color 0x48929b33aa000], skip 1023, branch
  [skip 1023, color 0x35c10a192b800, skip 1023, color 0x14318a315b800, color 0x24091b312a000, skip 1023, skip
  1023], branch [skip 1023, color 0x158a1b312b800, skip 1023, color 0x15899331aa000, color 0x510a19b12b800,
  color 0x35891b312a000, color 0x4b091b412a000], skip 1023, skip 1023, skip 1023, branch [color
  0x118a9b3129800, color 0x530949992a000, skip 1023, skip 1023], skip 1023, branch [], branch [], branch [],
  skip 1023, skip 1023, skip 1023], branch [branch [color 0x9b91a3159800, color 0x59399331aa000, color
  0x14b9da4934000, color 0x1cb91b3129800, color 0x5159ca31db800, color 0x591acb33aa000, color 0x59b91b3159800,
  color 0x49b91b3159800], branch [skip 15, color 0x13a9e5b908508, color 0x30391a4931800, color 0x53a965b908508,
  color 0xe43b15480d89, color 0x23b0baac23b10, color 0x416186109a58b], branch [skip 15, color 0x3a8165c10ad08,
  color 0x58994b312a000, color 0x1b2965b908508, color 0x50994a312b980, color 0x50cd8135aa06, color
  0x4522d81358c86], skip 15, branch [color 0x34190a4933800, color 0x4816193b29c04, color 0x301b8cbce5582, color
  0x58994b312ba00, color 0x3b14190429b04, color 0x1354198429304], branch [color 0x591acb312a000, color
  0x239d0cb4d3d82, color 0x3d11b16185404, color 0x55994a312b980, color 0x3d11c13d04304, color 0x42a5581558c86],
  branch [color 0x5c194b315a000, color 0x259c5350e201, color 0x4bd6310129c04, color 0x52194a315b980, color
  0x5c194b312ba00, color 0x13d6310129c04], branch [color 0x535919c932000, color 0x2b3d401d0e201, color
  0x35994b315a000, color 0x4d995b315a000], branch [color 0x5d1ac9312ba00, color 0x341e320529404, color
  0x2a4d81558a06], branch [color 0x51d94a312b980, color 0x3016313d29c04, color 0x4a2d81558a06], branch [color
  0x53994a2933980, color 0x5a994b312ba00, color 0x620d810daa06], branch [], branch [], branch [], branch [],
  branch []], branch [branch [skip 15, color 0x59329231ab800, color 0x9b11a3159800, color 0x161d0222e0583,
  color 0x261d0212e0583, color 0x2132ca31ab800, color 0x64d221298583, color 0x54b11a315b800], branch [skip 15,
  color 0x3db50cb4d3d82, color 0x59b11a315b800, color 0x109d0222e0583, color 0xbb558125ac86, color
  0x20cd021298583, color 0x9d0212e0583], branch [skip 15, skip 15, color 0x58b11a312b800, color
  0x621d0212e0583, color 0x1d88431d42605, color 0x64d221298583, color 0x4c5d0c8353d82], skip 15, skip 15,
  branch [color 0x59329a312b800, color 0x20cd021298583, color 0x289d0214e0583, color 0x23dd0cb4d3d82, color
  0x1bb50cb4d3d82, color 0x1509c00ce5201], branch [color 0x5a311a315b800, color 0x25cd021298583, color
  0x15cd022298583, color 0x25cd021298583, color 0x1dcd0212e0583, color 0xa39c0348d201], branch [color
  0x15b1ca315b800, color 0x25b11a312b800, color 0x6039c49c8d201, color 0x4db11a315b800], branch [color
  0x2a1d0212e0583, color 0x3a91bc0529304, color 0x24d221298583], branch [color 0x211d0222e0583, color
  0x2339c0248e501, color 0x51401b2d0a605], branch [color 0x229d0214e0583, color 0x1b963c6181304, color
  0x629d0214e0583], branch [], branch [], branch [], branch [], branch []], branch [branch [skip 15, skip 15,
  color 0x9811b3129800, color 0x14829a312b800, color 0x11829b3129800, color 0x510299b3aa000, color
  0x39029b33aa000, color 0x54811b312a000], branch [skip 15, skip 15, color 0x59811b312a000, color
  0x4051e23b01404, color 0x51b14a312b980, color 0x3051e13b05404, color 0x4d850c84d3d82], branch [skip 15, skip
  15, color 0x58311a312b800, color 0x2c51e63b01404, color 0x4c51e1032d404, color 0x3451e63b01404, color
  0x49bd0c84d3d82], skip 15, skip 15, skip 15, branch [color 0x5c011b312a000, color 0x2dd6313901c04, color
  0x5209c0351e201, color 0x4dd1b13905404, color 0x52314a312b980, color 0x493d0c84d3d82], branch [color
  0x15829b3129800, color 0x530119c92a000, color 0x35811b312a000, color 0x4d811b312a000], branch [color
  0x50b14a312b980, color 0x3ad1e13b05404, color 0x32d1e13b05404], branch [color 0x4c51e13b05404, color
  0x3c51e23b01404, color 0x3451e23b01404], branch [color 0x4bd1b16185404, color 0x52b14a312b980, color
  0x435384bc85582], branch [], branch [], branch [], branch [], branch []], branch [skip 15, skip 15, skip 15,
  branch [color 0x50c919c932000, color 0x58991b3129800, color 0x48991b3159800, color 0x38991b3159800], branch
  [color 0x151a194931800, color 0x25129b33aa000, color 0x4d122b31db800, color 0x5d4a193934000], branch [color
  0x11ca9b3129800, color 0x9049b40da605, color 0x2b494b192a000, color 0x9029ca8b2605], branch [color
  0x13c9cb315a000, color 0x524919c932000, color 0x5bc91b312a000, color 0x5b491b395a000], branch [], branch [],
  branch [], branch [], branch [], branch []], branch [skip 15, skip 15, skip 15, skip 15, branch [color
  0x5d1a99312ba00, color 0xd581b4509605, color 0xd581b2d09605], branch [color 0x51b94b312a180, color
  0x3b52402009d01, color 0x9581b2d09605], branch [color 0x52194a315b980, color 0x5b991b312ba00, color
  0xb581b2d09605], branch [], branch [], branch [], branch [], branch []], branch [skip 15, skip 15, skip 15,
  skip 15, skip 15, branch [color 0x19581b450a605, color 0x3b21c0200e501, color 0x92853298a605], branch [color
  0x1b581b450a605, color 0xa181b40ca605, color 0xb2853298a605], branch [], branch [], branch [], branch [],
  branch []], branch [skip 15, skip 15, skip 15, skip 15, skip 15, skip 15, branch [color 0x1a401b450a605,
  color 0x52094a312b980, color 0xa401b2d0a605], branch [], branch [], branch [], branch [], branch []], skip
  15, skip 15, skip 15, skip 15, branch [skip 15, skip 15, skip 15, skip 15, branch [color 0x4db9b1012d404,
  color 0x53414a2133980, color 0x5bc11b312ba00], branch [], branch [], branch [], branch [], branch []], skip
  15, skip 15, skip 15, skip 15, skip 15, branch [branch [], branch [], branch [], branch [], skip 15], branch
  [], branch [], branch [], branch [], branch [], skip 15, skip 15]

private def part42_644_1 (α : Type) (skip color : Nat → α) (branch : List α → α) : α :=
  branch [skip 95, branch [branch [color 0x3599a312b800, color 0xb419a312b800, color 0x43d99b312a000, color
  0x13599a312b800, color 0x2bd99b312a000, color 0x535a19b12b800, color 0x33d99b312a000, color 0x5d419b312a000,
  color 0x4d599b312a000], branch [color 0x3b599a312c000, skip 15, color 0x23419a312b800, color 0x3599a312b800,
  color 0x2b599a312b800, color 0xb599a312b800, color 0x3901bc0529304, color 0x5b419a312b800, color
  0x4b599a312b800], branch [skip 15, color 0x13d99a312c000, color 0x4bd99b312a000, color 0x51da9a312b800, color
  0x2bd99b312a000, color 0x5bc19b312a000, color 0x4bd99b312a000], branch [skip 15, skip 15, color
  0x20599a312b800, color 0x8599a312b800, color 0x28599a312b800, color 0x38419a312b800, color 0x48599a312b800],
  skip 15, skip 15, branch [skip 15, skip 15, color 0x3c599b312a000, color 0xc599b312a000, color
  0x52419a312b800, color 0x2c599b312a000, color 0x4c599b312a000], skip 15, skip 15, skip 15, branch [color
  0xad99b312a000, color 0x52d99a312b800, color 0x4ad99b312a000, skip 15], branch [], branch [], branch [],
  branch [], skip 15, skip 15], branch [branch [color 0xa190591e0203, color 0x4a190592e0203, color
  0x2a190592e0203, color 0x2b499a312b800, color 0x3139b40529384, color 0x24d9021298583, color 0x53499a312b800],
  branch [skip 15, color 0x11caca3129800, color 0x39cacb3129800, color 0x5bd35cb809a0e, color 0x3b60895483209,
  color 0xa559ca8b2505, color 0x51499b33aa000], branch [skip 15, color 0x20319a312b800, color 0x28319a312b800,
  color 0x9d59ca8b2505, color 0x50499a312b800], skip 15, branch [skip 15, skip 15, color 0x34499b212b800, color
  0xad5cc98b2605, color 0x10d5cc9d0a605, color 0x54499b312a000], skip 15, skip 15, skip 15, branch [color
  0x52c99a312b800, color 0x2bc99b312a000, skip 15], branch [], branch [], branch [], skip 15, skip 15], branch
  [branch [color 0x41318a31db800, color 0x5939cb31aa000, skip 1023, color 0x193a9b3529800, color
  0x51319a33dc000, color 0x59519b33aa000, skip 1023, skip 1023], branch [color 0x10319a312b800, color
  0x48319a315b800, color 0x18329a3129800, color 0x20319a312b800, color 0x58319a3934000, color 0x50319a4933800],
  branch [color 0x4219061298203, color 0x48b99b312a000, color 0x3219061298203, color 0x5a19061298203, color
  0x6219061298203, color 0x219061298203], branch [color 0x4c318a315b800, color 0x1c329a3129800, color
  0x3c319a2933800, color 0x24319a312b800, color 0x34519a315b800, color 0x4db19a4133800], branch [color
  0x2899061298203, color 0x15b19a312b800, color 0x2d91cb31aa000, color 0x513219b12b800, color 0x31399b312a000,
  color 0x41519b312a000], branch [skip 1039, color 0x12319a4933800, color 0x1c3a9b3129800, color
  0x52319a315b800, color 0x5c399b312a000, color 0x4c399b315a000], branch [color 0x54b19a315b800, color
  0x5cd19b312a000, color 0x34b99b315a000, color 0x5cd19b315a000], branch [color 0x253199312a000, color
  0x3539994932000, color 0x4d31993932000], branch [color 0x51b219b12b800, color 0x31ba9b3129800, color
  0x4b519b392a000], branch [color 0x53b219a933800, color 0x5ab99b312a000, color 0x4bd19b295a000], branch [],
  branch [], branch [], branch [], branch []], branch [skip 1119, branch [color 0x14319a312b800, color
  0x4db19a315b800, color 0x1bb29a3129800, color 0x25b19a312b800, color 0x3c319a315b800, color 0x4db19a315b800],
  branch [skip 15, color 0x48b19a312b800, color 0x18cc188c32605, color 0x1e21049298203, color 0x2649021218583,
  color 0x2190212e0583], skip 15, branch [skip 1135, color 0x1319a312b800, color 0x2db19a312b800, color
  0x11a2482e1583, color 0x3c11bc0529304, color 0x45b19a312b800], branch [skip 1039, color 0x2319a315b800, color
  0x1a329a3129800, color 0x1ca5849298203, color 0x5a319a312b800, color 0x42319a315b800], branch [color
  0xcb19a315b800, color 0x24b19a312b800, skip 1135, skip 1135], branch [color 0x20319a312b800, color
  0x3411b30529384, color 0x48319a315b800], branch [color 0x1d21049298203, color 0x3c91bc0529304, color
  0x49b29a3129800], branch [color 0x1aa5849498203, color 0x22b19a312b800, color 0x4bb19a295b800], branch [],
  branch [], branch [], branch [], branch []], branch [branch [skip 15, skip 15, color 0x39019b33aa000, color
  0x52041cc0b2605, color 0xd019b312a000, color 0x1d029a3129800, color 0x3d019b312a000, color 0x4d019b312a000],
  branch [skip 15, skip 1039, color 0x15819a312b800, color 0x558219b12b800, color 0x3c019b312a000, color
  0x4b819b312a000], branch [skip 15, color 0x48319a312b800, color 0x38329a3129800, color 0x1841049298203, color
  0x3c019a312b800, color 0x48319a312b800], skip 15, skip 15, branch [skip 1039, color 0x3c019b312a000, color
  0x32019a492b800, color 0x1cc1049298203, color 0x52019a312b800, color 0x4c019b312a000], branch [color
  0xc819b312a000, color 0x548219b12b800, color 0x34819b312a000, color 0x5c819b312a000], branch [color
  0x503219b12b800, color 0x33819b312a000, color 0x48319b312a000], branch [color 0x1b41049298203, color
  0x35019a312b800, color 0x4d019a312b800], branch [color 0x635004bc85302, color 0x52819a312b800, color
  0x3a819b312a000], branch [], branch [], branch [], branch [], branch []], branch [skip 15, skip 15, skip 15,
  skip 1023, skip 1023, branch [color 0x9d29b3129800, color 0x59d219b12b800, skip 1023, skip 1023], skip 1023,
  branch [], branch [], branch [], skip 1023, skip 1023, skip 1023], branch [skip 15, skip 15, skip 15, branch
  [color 0x21599a312b800, color 0x4d39994932000, color 0x4d39993932000], branch [color 0x51da19b12b800, color
  0x49ba9b3129800, color 0x49ba9b3129800], branch [color 0x535a19c933800, color 0x5cb99b312a000, color
  0x4bc19b315a000], branch [], branch [], branch [], branch [], branch []], branch [skip 15, skip 15, skip 15,
  skip 15, branch [color 0x2501049298583, color 0x49829a3129800, color 0x39829a3129800], branch [color
  0x1a85849498203, color 0x23819a312b800, color 0x3a019a4933800], branch [], branch [], branch [], branch [],
  branch []], branch [skip 15, skip 15, skip 15, skip 15, skip 15, branch [color 0x1aa1049498203, color
  0xa451cc0b2605, color 0xa5c1ca8b2505], branch [], branch [], branch [], branch [], branch []], skip 15, skip
  15, skip 15, branch [skip 15, skip 15, skip 15, skip 15, branch [color 0x132d4c98b2405, color
  0x534219a133800, color 0x5bc19b312a000], branch [], branch [], branch [], branch [], branch []], skip 15,
  skip 15, skip 15, skip 15, skip 15, branch [branch [], branch [], branch [], branch [], skip 15], branch [],
  branch [], branch [], branch [], branch [], skip 15, skip 15]

private def part42_644_2 (α : Type) (skip color : Nat → α) (branch : List α → α) : α :=
  branch [skip 95, branch [skip 1023, branch [color 0x5210859298203, skip 15, color 0x4a10859298203, color
  0x5b4a1a3129800, color 0x2a10859498203, color 0x12188592e0203, color 0x2490821298583, color 0x4de03c84d3d82],
  branch [skip 15, color 0x11ca1a3129800, color 0x39cb1b3129800, color 0xd14059298203, color 0x65d4da125a806,
  color 0x1050d498b2605, color 0x5149cb31aa000], branch [skip 15, skip 15, color 0x5e10859298203, color
  0x1810859298203, color 0x6010859298203, color 0x49e03c80d3d82], skip 15, skip 15, branch [skip 15, skip 15,
  color 0x6250c0350da01, color 0xc95859298203, color 0x2db9b13905404, color 0xa5608350da01], skip 15, skip 15,
  skip 15, branch [color 0x53ca4a2933980, color 0x2bd1b16185c04, skip 15], branch [], branch [], branch [],
  skip 15, skip 15], skip 1023, branch [branch [color 0x9321a33d9800, color 0x59399331aa000, skip 1023, color
  0x3491b31baa000, color 0x19321a33d9800, color 0x59531b33a9800, skip 1023, skip 1023], branch [skip 15, color
  0xc95861298203, color 0x58321a4931800, color 0x533a02b091b8a, color 0xe38315480d89, color 0x6018861298203,
  color 0x2018861298583], branch [skip 15, color 0x4a10861298203, color 0x58bb1b3129800, color 0x3210861298203,
  color 0x509a4a312b980, color 0x6210861298203, color 0x4c503a84d3d82], skip 15, branch [color 0x341a0a4933800,
  color 0x5490861298203, color 0x2c98861498203, color 0x5c518b312ba00, color 0x3b159c0529b04, color
  0x49c03a84e3d82], branch [color 0x591b4b312a000, color 0x3095861298203, color 0x2892061498583, color
  0x511a4a312b980, color 0x109a061298583, color 0x118864298203], branch [skip 1039, color 0x20dc5530e201, color
  0x350dc0230e501, color 0x541a4a315b980, color 0x5c3b1b3129a00, color 0xa3588350e201], branch [color
  0x55b219c933800, color 0x5035c21d0e281, color 0x35b9cb315a000, color 0x4dd31b3159800], branch [color
  0x5d31c9312ba00, color 0x3449b1052dc04, color 0x318e61298203], branch [color 0x51b24a312b980, color
  0x1518861298203, color 0x510e61298203], branch [color 0x539a322933980, color 0x5abb1b3129a00, color
  0x6298861498203], branch [], branch [], branch [], branch [], branch []], branch [skip 1119, branch [skip 15,
  color 0x5439b13885404, color 0x59b21a315b800, color 0x439b138ad404, color 0xc34dc925a806, color
  0x5e34a4945a806, color 0x1431b900ad304], branch [skip 15, skip 15, color 0x58b21a3129800, color
  0x54583c9b53d82, color 0x1e20849298203, color 0x2648821218583, color 0x4c583c8353d82], skip 15, skip 15,
  branch [skip 1135, color 0x50dc23ce0d01, color 0x289a0214e0583, color 0x18a5849298203, color 0x10ca021298583,
  color 0x4bd03484b3d82], branch [skip 1039, color 0xdca021298583, color 0x55c8821298583, color
  0x1ca0849298203, color 0x1dc88212e0583, color 0xa3d8e348d201], branch [color 0xdb21a3159800, color
  0x25b1ca312b800, skip 1135, skip 1135], branch [color 0x283dc63c8d201, color 0x603dc63c8d201, color
  0x183d8e3c8d201], branch [color 0x1d20849298203, color 0x233dc2248e501, color 0x1b3d8a248e501], branch [color
  0x1aa0849498203, color 0xa34dc955a806, color 0x22988214e0583], branch [], branch [], branch [], branch [],
  branch []], branch [branch [skip 15, skip 15, color 0x39831b3129800, color 0x31821a4929800, color
  0x9031b33a9800, color 0x51821a3129800, color 0x39831b3129800, color 0x49831b3129800], branch [skip 15, skip
  15, skip 1039, color 0x255c55298a01, color 0x51b24a312b980, color 0x3dd1b100ad404, color 0x465258125ac86],
  branch [skip 15, skip 15, color 0x58321a3129800, color 0x1d8c0089b2605, color 0x1810849298203, color
  0x4bade5b908508, color 0x49853c80d3d82], skip 15, skip 15, skip 15, branch [skip 1039, color 0x1a80988cb2605,
  color 0x520dc63518a01, color 0x1c90849298203, color 0x51b24a312b980, color 0x4a053c84d3d82], branch [color
  0xd831b3129800, color 0x530219c92b000, color 0x3581cb312a000, color 0x4d831b3129800], branch [color
  0x1cd3839c85582, color 0x4d3e049d03d82, color 0x453e049c83d82], branch [color 0x1b10849298203, color
  0x3461b23d01404, color 0x1d3e04a483d82], branch [color 0x635384bc85582, color 0x52b24a312b980, color
  0x435384bc85582], branch [], branch [], branch [], branch [], branch []], branch [skip 15, skip 15, skip 15,
  skip 1023, skip 1023, branch [color 0x2560849298583, color 0x51ca1a3129800, skip 1023, skip 1023], skip 1023,
  branch [], branch [], branch [], skip 1023, skip 1023, skip 1023], branch [skip 15, skip 15, skip 15, skip
  15, branch [color 0x5d11cb31aba00, color 0x3825c5500e201, color 0x3c59b200a9404], branch [color
  0x51da4a312b980, color 0x3b25c0200e501, color 0x3cd9b100ad404], branch [color 0x539a324933980, color
  0x5b9b1b312ba00, color 0x264d8145aa06], branch [], branch [], branch [], branch [], branch []], branch [skip
  15, skip 15, skip 15, skip 15, skip 15, branch [color 0x2500849298583, color 0x34a2db6514806, color
  0x4a2db2510486], branch [color 0x1d80849298203, color 0xba4db6512806, color 0x3a2db2510486], branch [],
  branch [], branch [], branch [], branch []], branch [skip 15, skip 15, skip 15, skip 15, skip 15, skip 15,
  branch [color 0x1aa0849498203, color 0x538a4a312b980, color 0x254d8135aa06], branch [], branch [], branch [],
  branch [], branch []], skip 15, skip 15, skip 15, skip 15, branch [skip 15, skip 15, skip 15, skip 15, branch
  [color 0x1848dc9298203, color 0x539a322133980, color 0x5bc31b3129a00], branch [], branch [], branch [],
  branch [], branch []], skip 15, skip 15, skip 15, skip 15, skip 15, branch [branch [], branch [], branch [],
  branch [], skip 15], branch [], branch [], branch [], branch [], branch [], skip 15, skip 15]

private def tree42_644 (α : Type) (skip color : Nat → α) (branch : List α → α) : α :=
  branch [(part42_644_0 α skip color branch), (part42_644_1 α skip color branch), (part42_644_2 α skip color
  branch), skip 95, branch [skip 95, skip 95, branch [skip 1023, skip 1023, skip 1023, skip 15, branch [skip
  15, skip 15, color 0x5c92859298203, color 0x34d5d81522c86, color 0xa53c0350da01], skip 15, skip 15, skip 15,
  branch [color 0x3255d81522c86, skip 15], branch [], branch [], skip 15, skip 15], skip 1023, branch [skip
  1023, skip 1023, branch [skip 15, skip 1039, skip 1039, color 0x6215861298203, color 0x212861298203], skip
  15, branch [skip 1039, skip 1039, color 0x291d862498583, color 0x2c3658125ac86, color 0x11a864298203], branch
  [skip 1023, skip 1023, color 0x5492861298203, color 0x5c3a1b3129a00, skip 1023], skip 1039, skip 1039, branch
  [color 0x151a861298203, color 0x512e61298203], branch [color 0x5aba1b3129a00, color 0x629d861498203], branch
  [], branch [], branch [], branch []], branch [skip 1023, skip 1023, branch [skip 15, skip 1039, skip 1039,
  color 0x3c54b100a9c04, color 0x1454b13881c04], skip 15, skip 15, branch [skip 1023, skip 1023, color
  0x43d4b10109c04, color 0x1c95849298203, color 0x13e4b10109c04], skip 1039, skip 1039, branch [color
  0x3464b33d01404, color 0x11b6188d58605], branch [color 0x635404bc85582, color 0x1b5404bc85582], branch [],
  branch [], branch [], branch []], skip 1023, skip 1023, branch [skip 15, skip 15, skip 15, skip 15, branch
  [color 0x323c0228e501, color 0x3844b160a9c04], skip 1039, branch [], branch [], branch [], branch []], branch
  [skip 15, skip 15, skip 15, skip 15, skip 15, branch [color 0x1da2849298203, skip 1135], branch [], branch
  [], branch [], branch []], skip 15, skip 15, skip 15, branch [skip 15, skip 15, skip 15, skip 15, skip 1023,
  branch [], branch [], skip 1023, skip 1023], skip 15, skip 15, skip 15, skip 15, skip 15, branch [branch [],
  branch [], branch [], skip 15], branch [], branch [], branch [], branch [], skip 15, skip 15], skip 95, skip
  95, skip 95, branch [skip 1023, branch [skip 1023, skip 1023, branch [skip 15, skip 1023, skip 1023, color
  0x6014861298203, color 0x4235906512c86], skip 15, branch [skip 111, skip 111, color 0x2d14861498203, color
  0x151c861298203, skip 111], skip 1023, skip 1023, skip 1023, branch [color 0x3c4b313d01c04, color
  0x314e61298203], branch [color 0x5a9d4a312b980, skip 1023], branch [], branch [], branch [], branch []], skip
  95, skip 1023, skip 1023, branch [skip 15, skip 15, skip 15, skip 15, branch [color 0x382545500ca01, skip
  111], skip 1023, branch [], branch [], branch [], branch []], skip 95, skip 15, skip 15, skip 15, skip 1023,
  skip 15, skip 15, skip 15, skip 15, skip 15, branch [branch [], skip 95, skip 1023, skip 15], branch [], skip
  95, branch [], branch [], skip 15, skip 15], skip 1023, branch [skip 1023, skip 1023, branch [skip 15, branch
  [skip 111, skip 111, color 0x54b1061298203, color 0x5c1b9b312c200, skip 1023], branch [skip 1023, skip 1023,
  color 0x193ae5b908508, color 0x511b4a312b980, color 0x131864298203], skip 1023, skip 1023, skip 1023, branch
  [color 0x59bd4b312a180, skip 1023], branch [], branch [], skip 1023, skip 1023], branch [skip 15, branch
  [skip 1023, skip 1023, color 0x3520c0050e201, color 0x59c54b312ba00, skip 1023], branch [skip 1023, skip
  1023, color 0x6149862298583, color 0x2101862298583, color 0x149864298203], skip 1023, skip 1023, branch
  [color 0x2a01061298203, color 0x6201861298203], branch [color 0x5d01061298203, color 0x6501061298203], branch
  [], branch [], branch [], branch []], branch [skip 15, skip 1023, branch [skip 111, skip 111, color
  0x64a1061298203, color 0x5ca1061298203, skip 1135], skip 1023, skip 1023, branch [color 0x5e21061298203, skip
  1023], branch [color 0x5b21061298203, color 0x361661298203], branch [], branch [], branch [], branch []],
  skip 15, skip 1023, branch [skip 111, skip 111, skip 111, skip 111, skip 1023, branch [], skip 111, skip
  1023, skip 111], branch [skip 1023, skip 1023, skip 1023, branch [color 0x2311862298583, skip 1023], skip
  1023, branch [], branch [], branch [], branch []], skip 1023, skip 1023, skip 1023, skip 1023, skip 1023,
  branch [branch [], branch [], skip 1023, skip 1023], skip 1023, branch [], branch [], branch [], skip 1023,
  skip 1023, skip 1023], branch [skip 1023, skip 1023, branch [skip 15, skip 111, branch [skip 111, skip 111,
  color 0x62545528e201, color 0x5141ca312b980, color 0x4b051c84d3d82], skip 1023, skip 1023, skip 1023, branch
  [color 0x51dbca312c180, skip 1023], branch [], branch [], skip 1023, skip 1023], branch [skip 15, skip 15,
  branch [skip 111, skip 111, color 0xc132ca09a911, color 0x190504a298583, color 0x4b1d1c80d3d82], skip 1023,
  skip 1023, skip 1039, branch [color 0x190504a298583, color 0x4a0d86512a06], branch [], branch [], branch [],
  branch []], branch [skip 15, skip 15, skip 111, skip 1023, skip 1023, skip 1039, branch [color
  0x1b25049298203, skip 1135], branch [], branch [], branch [], branch []], skip 15, skip 15, skip 111, branch
  [skip 111, skip 111, skip 111, skip 111, skip 1023, branch [], skip 111, branch [], skip 111], skip 1023,
  skip 1023, skip 1023, skip 1039, branch [branch [], branch [], skip 1135, skip 1135], branch [branch [],
  branch [], branch [], branch []], skip 1023, branch [], branch [], branch [], branch [], branch [], branch
  []], skip 95, skip 95, skip 1023, skip 1023, skip 1023, branch [skip 15, skip 15, skip 15, skip 15, skip 15,
  skip 15, skip 15, skip 111, branch [branch [], skip 111, skip 1023, skip 111], skip 1023, branch [], branch
  [], branch [], skip 1023, skip 1023, skip 1023], skip 95, skip 95, skip 15, skip 15, skip 15, skip 15, skip
  15, skip 1023, skip 15, skip 15, skip 15, skip 15, skip 15, skip 15, skip 15, skip 1023, branch [], branch
  [], skip 95, skip 95, skip 1023, skip 1023, skip 15, skip 15]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 35000000 in
private def checked42_644 := need_of_tree (42,644) tree42_644 (by decide +kernel)

private def part168_560_0 (α : Type) (skip color : Nat → α) (branch : List α → α) : α :=
  branch [branch [branch [color 0x3194d312a000, color 0x40194d312a000, color 0x1021cd312b800, color
  0x28194d312a000, color 0x18214d3129800, color 0x30194d312a000, color 0x518b1a22c0583, color 0x48194d312a000],
  branch [skip 784, color 0x821453159800, color 0x18214d3129800, color 0x38214a3159800, color 0x20194d312a000,
  color 0x180b422298583, color 0x381945315a000, color 0x48194d315a000], branch [color 0x18b1453129800, skip
  784, color 0x38994d312a000, color 0x58994d312a000, color 0x28994d312a000, color 0x389945312a000, color
  0x48994d312a000], skip 784, branch [skip 784, skip 784, color 0x389945295a000, color 0x509941b15a000, color
  0x589945312a000, color 0x309945315a000, skip 784], branch [skip 784, skip 784, color 0x34194d215b000, color
  0x1c214d3159800, color 0x5c194d312a000, color 0x48b422298583, color 0x4c194d315a000], skip 784, skip 784,
  skip 784, branch [color 0x1ba14d2959800, color 0x5a994d312a000, color 0x13e402cb63d82, skip 784], branch [],
  branch [], branch [], branch [], skip 784, skip 784], branch [branch [color 0xd14bb048e501, color
  0x5ce31a2290583, color 0x3204b11d08605, color 0x3d1402cb61582, color 0x2d094bb129800, color 0x38a99cbb01404,
  color 0x1d14cb048e501, color 0x4d094bb129800], branch [color 0xda14bb129800, color 0x158a43b129800, color
  0x258943b159800, color 0x1d894bb129800, color 0x3d894ba959800, color 0x25894bb129800, color 0x35894bb159800,
  color 0x1a5b562298603, color 0x4d894bb159800], branch [color 0x18094bb12a000, color 0x200943b12a000, color
  0x48210bb129800, color 0x28094bb12a000, skip 383, color 0x30094bb12a000, color 0x51931a22c0583, color
  0x48094bb12a000], branch [color 0x138a43b129800, color 0x1b8943b159800, color 0x1b894bb129800, color
  0x21894bb15a000, color 0x21894bb12a000, color 0x51894bb15a000, color 0x398943b15a000, color 0x49894bb15a000],
  branch [color 0x2d62388496501, color 0x38a10bb129800, color 0x38a14d312a000, skip 383, color 0x28a14bb12a000,
  color 0x38a143b12a000, color 0x48a14bb12a000], branch [color 0x4909c3892a000, color 0x230943c92a000, color
  0x290a45312b800, skip 383, color 0x290a45312b800, color 0x2514e3048d601, color 0x410a45312b800], branch
  [color 0x4989438959800, color 0x30a143992a000, color 0x3b0943a95a000, skip 383, color 0x58a143b12a000, color
  0x30a143b15a000, color 0x40a143b15a000], branch [color 0x3a09438959800, color 0x5213ac4b65582, color
  0x3a0942315b800, skip 383, color 0x5a0943b12a000, color 0x520943b15a000, color 0x420943b15a000], branch
  [color 0x5ca10bb129800, color 0x54a10bb159800, color 0x2164ab048e501, color 0x48a143b159800], branch [skip
  383, color 0x12b1a52e0203, color 0x1d13ac4b65582, color 0x512b1a22d0583], branch [skip 383, color
  0x5a094d3123800, color 0x32094bb15a000, color 0x4a093d315a000], branch [skip 383, color 0x5b894d2923800,
  color 0x53894ba95a000, color 0x4b8943a95a000], skip 383, branch [], branch [], branch [], branch [], branch
  []], branch [branch [color 0x38a91c3b04c04, color 0x49e3522298583, color 0x158352048e501, color
  0x34bc02c9d3d82, skip 383, color 0x11e3522298583, color 0x34a909bb05404, color 0x4bc02c9d3d82], branch [color
  0x9c145312a000, color 0x15021d048e501, color 0x4dbc02e353d82, skip 383, color 0xb61a22e0583, color
  0x39c145312a000, color 0x4bc02cb53d82], branch [color 0x84145312a000, color 0x50cb828b54582, color
  0x31bc2e48d3d82, skip 383, color 0x18361a22e0583, color 0x384145312a000, color 0x2b61a44e0203], branch [color
  0x9c1453129800, color 0x48c145312a000, color 0x28c145312a000, skip 383, skip 383, color 0x30c145312a000,
  color 0x48c145312a000], branch [color 0x15022c830e501, color 0x4a4145312a000, color 0x493c2e6353d82, skip
  383, skip 383, color 0x4b61a22e0583, color 0x4b61a42e0203], branch [skip 383, color 0x14bc028cd3d82, color
  0x54bc028b53d82, color 0x48c1453129800], branch [skip 383, color 0x28119cbb09404, color 0x1b4bac4b65582,
  color 0x494245312b800], branch [skip 383, skip 383, color 0x54bc2e6353d82, color 0x4b4145392a000], branch
  [skip 383, skip 383, color 0x2b61a24e0583, color 0x3ac145312a000], skip 383, skip 383, branch [], branch [],
  branch [], branch []], branch [branch [color 0x4389993b04c04, color 0x5b8911b904c04, color 0x2a1b21b2e0583,
  color 0x3d1402cb53d82, skip 383, color 0x30d14d3129800, color 0x524b1ba2e0583, color 0x48d14d3129800], branch
  [color 0x18cb261298203, color 0x43899cbb01404, color 0x3c89996304c04, skip 383, skip 383, color
  0x39d1453129800, color 0x49d14d3129800], branch [color 0x3c519c8309404, color 0x5389993b04c04, color
  0x319382c8d4582, color 0x319402c8d3d82, skip 383, skip 383, skip 383], branch [color 0x519382a4e4582, color
  0x5809993b04c04, color 0x3a1402cb53d82, skip 383, skip 383, skip 383, color 0x40d1453129800], branch [color
  0x29cb261298203, color 0x509402a4e3d82, color 0x489402bb54d82, skip 383, skip 383, skip 383], branch [color
  0x321382cb54582, color 0x349402a353d82, color 0x4a1402e353d82, skip 383, skip 383, skip 383], branch [skip
  383, skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip
  383], branch [skip 383, skip 383, skip 383], skip 383, skip 383, skip 383, skip 383, skip 383], branch
  [branch [color 0x1389c5312a000, color 0x1389cd315a000, color 0x1b894d3129800, skip 383, skip 383, color
  0x398945315a000, color 0x49894d315a000], branch [color 0x100a45312b800, color 0x38090d3159800, color
  0x51b3ac48e5582, skip 383, skip 383, color 0x380945315a000, color 0x48094d315a000], branch [color
  0x38c90d3129800, color 0x10ca4d312b800, skip 383, skip 383, color 0x2899349d40605, color 0x50c94d312a000],
  branch [color 0x4b09450929800, color 0x490a45312b800, color 0x2b0945492a000, skip 383, skip 383, color
  0x328945315a000, color 0x4b094d412a000], branch [color 0x3c090d3159800, color 0x4c0925315b800, color
  0x5953ac4b65582, skip 383, skip 383, skip 383, color 0x4c094d315a000], branch [skip 383, skip 383, color
  0x33890d3159800, color 0x1aa363a298583], branch [skip 383, skip 383, color 0x310a4d315b800, color
  0x490a45315b800], branch [skip 383, skip 383, color 0x4dd3ac4b65582, color 0x4b0945392a000], branch [skip
  383, skip 383, skip 383, color 0x4b8945295a000], skip 383, skip 383, skip 383, branch [], branch [], branch
  []], branch [branch [color 0x29b9453159800, color 0x11ba4d3159800, color 0x5b4c02c9d3d82, skip 383, skip 383,
  color 0x39d9453159800, color 0x49b94d3159800], branch [color 0x839453159800, color 0x1039c5312a000, color
  0x431b82c8e4582, color 0x18394d3129800, skip 383, skip 383, skip 383], branch [color 0x58b9453129800, color
  0x344b82c9d4582, color 0x2a1b523298203, skip 383, skip 383, skip 383], branch [color 0x10d9c5315a000, color
  0x18d9453129800, color 0x38d9452959800, skip 383, skip 383, skip 383, color 0x40d9453159800], branch [color
  0x289b524a98203, color 0x4959c5312a000, color 0x2939c5312a000, skip 383, skip 383, skip 383], branch [color
  0x314b82c9e4582, color 0x4a39453159800, color 0x1c394d3129800, skip 383, skip 383, skip 383], branch [skip
  383, skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip
  383], branch [skip 383, skip 383, skip 383], skip 383, skip 383, skip 383, skip 383, skip 383], branch
  [branch [color 0x39810d3129800, color 0x289b1a32c0203, skip 383, skip 383, color 0x3d0145312a000, color
  0x4d014d312a000], branch [color 0x98145312a000, color 0x348402cb53d82, color 0x1381cd312a000, skip 383, skip
  383, skip 383], branch [color 0xc0105312a000, color 0x2e1b1a22c0583, color 0x38310d3129800, skip 383, skip
  383, skip 383], branch [color 0x4881453129800, color 0x488145312a000, color 0x288145312a000, skip 383, skip
  383, skip 383, color 0x408145312a000], branch [color 0x2c9b1a22c0583, color 0x3c010d3129800, color
  0x4c0125312b800, skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383, skip 383], branch [skip
  383, skip 383, skip 383], branch [skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383], skip
  383, skip 383, skip 383, skip 383, skip 383], branch [branch [color 0x3a99450959800, color 0x4a9241155b800,
  color 0x4b23ac6354d82, skip 383, skip 383, skip 383, color 0x42d145315a000], branch [color 0x3899453159800,
  color 0x48924131db800, color 0x50a3ac4b65582, skip 383, skip 383, skip 383, color 0x40d145315a000], branch
  [skip 383, skip 383, skip 383, color 0x3899453159800], branch [skip 383, skip 383, skip 383, color
  0x3c9241355b800], branch [skip 383, skip 383, skip 383, color 0x652442cb63d82], branch [skip 383, skip 383,
  skip 383, color 0x4b5145395a000], skip 383, skip 383, skip 383, skip 383, branch [], branch []], branch
  [branch [color 0x489945315a000, color 0x18b9453129800, color 0x389945315a000, skip 383, skip 383, skip 383,
  color 0x409945315a000], branch [color 0x434b82cb54582, color 0x4939c5312a000, color 0x3941cd312a000, skip
  383, skip 383, skip 383], branch [color 0x30cb82cb64582, color 0x49b9453159800, color 0x31b9454929800, skip
  383, skip 383, skip 383], branch [skip 383, skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip
  383], branch [skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383], skip 383, skip 383, skip
  383, skip 383, skip 383], branch [branch [color 0x3881453159800, color 0x521bac48e5582, color
  0x388142315b800, skip 383, skip 383, skip 383, color 0x408145315a000], branch [color 0x431bac48e5582, color
  0x3901c5092a000, color 0x390245312b800, skip 383, skip 383, skip 383], branch [color 0x309bac4b65582, color
  0x3981450959800, color 0x14e31a22d0583, skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383,
  skip 383], branch [skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383], branch [skip 383,
  skip 383, skip 383], skip 383, skip 383, skip 383, skip 383, skip 383], branch [branch [color
  0x3d89450929800, color 0x4d8945312a000, color 0x3d8945312a000, skip 383, skip 383, skip 383, color
  0x458945312a000], branch [color 0x12d2388496501, color 0x29a3261298203, color 0x2ce31e12a0583, skip 383, skip
  383, skip 383], branch [skip 383, skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383],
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

private def part168_560_1 (α : Type) (skip color : Nat → α) (branch : List α → α) : α :=
  branch [branch [branch [color 0x623451a2e0583, color 0x1a342e2298583, color 0x23c0c33129800, color
  0x1c3c82c9d3d82, color 0x343c82c9d3d82, skip 383, color 0x11e4562298583, color 0x3e2daa5300a09, color
  0x4c384a81d3d82], branch [color 0xdc345312b800, color 0x54b84a8b50482, color 0x22982590b9d8b, skip 383, color
  0x54013dc108588, color 0x3dc0c5312b800, color 0x40ab1cbb05104], branch [skip 16, color 0x1bc0c33129800, color
  0x1cb82ccb53d82, color 0x4db84ae353c82, skip 383, color 0x538105b90ad88, color 0x39c0c5312b800, color
  0xe2a64298583], skip 16, branch [skip 16, skip 16, color 0x3b40c52933800, skip 383, skip 16, color
  0x3b109cbd01304, skip 16], branch [skip 16, skip 16, color 0x3a40c3312b800, skip 383, skip 383, color
  0x2a40c3312b800, color 0x4a40c5312b800], skip 16, skip 16, skip 16, branch [skip 383, skip 16, color
  0x2c109cb981304, skip 16], skip 383, skip 16, branch [], branch [], skip 16, skip 16], branch [branch [color
  0x1930cd33ac000, color 0x4130a4b3ac000, color 0x2a141ba2e0583, color 0x3cb0cd295b800, skip 383, color
  0x161c1ba2e0583, color 0x11a4b61d08605, color 0x54b0cd312b800], branch [color 0x1bb0cd3129800, color
  0x324be1d08605, color 0x4994562298583, color 0x2994562298583, color 0x2bcb4d3129800, skip 383, skip 383, skip
  383], branch [color 0xaa4b61d08605, color 0x39c8cd0929800, color 0x2148cb352b800, skip 383, skip 383, color
  0x50941e22d8603, color 0x5148cd33ac000], branch [color 0x505e1c850e201, color 0x1b14261298583, color
  0x34d02ccb63d82, color 0x21cb4d312b800, skip 383, skip 383, skip 383], branch [color 0x15302c850da01, color
  0x25c8c3312b800, color 0x2dc8c5312b800, skip 383, skip 383, skip 383, color 0x45c8c5312b800], branch [color
  0x29d306350a605, color 0x2994261298583, color 0x28a4361d08605, skip 383, skip 383, skip 383], branch [color
  0x2c945e2298583, color 0x5124828b53d82, color 0x3a4b45312b800, skip 383, skip 383, skip 383], branch [skip
  383, skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip
  383], branch [skip 383, skip 383, skip 383], skip 383, skip 383, skip 383, skip 383, skip 383], skip 16,
  branch [branch [color 0x140b45312b800, color 0x3dc8cd0931800, color 0x162c1ba4d0583, skip 383, skip 383,
  color 0x3c0b45315b800, color 0x55c8cb315b800], branch [color 0x438b4d3159800, color 0x2b8b453159800, color
  0x1c8cb315b800, color 0x1bc8cb3129800, skip 383, skip 383, color 0x398b45315b800, color 0x51c8cb315b800],
  branch [color 0x289cb61d40605, color 0xcb4d312b800, color 0x38cb0d3129800, skip 383, skip 383, color
  0x10d4b61c58605, color 0x50cb4d312b800], branch [color 0x4c0b0d3159800, color 0x132c1ba4d0583, color
  0x3b48c52933800, skip 383, skip 383, color 0xa9cb61b08605, color 0x5348cd4133800], branch [color
  0x148c3312b800, color 0x4a8b450959800, color 0x2b48c3492b800, skip 383, skip 383, color 0x10e41ba2e0583,
  color 0x5348cb412b800], branch [color 0x448a54933800, color 0x3a48c50931800, color 0x3448a3492b800, skip 383,
  skip 383, skip 383, color 0x5248cd4133800], branch [skip 383, skip 383, color 0x3048cb315b800, skip 400],
  branch [skip 383, skip 383, color 0x33c8cd0931800, skip 400], branch [skip 383, skip 383, color
  0x15629ba2e0583, skip 400], branch [skip 383, skip 383, skip 383, color 0x4b8b45295b800], skip 383, skip 383,
  skip 383, branch [], branch [], branch []], branch [branch [color 0x41b8cb3159800, color 0x29b8c33159800,
  color 0x1b8cb3159800, color 0x5b4482c9d3d82, skip 383, skip 383, skip 400, color 0x49b8cb3159800], branch
  [skip 16, color 0x143b453129800, color 0x304482c9e3d82, color 0x1dbb4d3129800, skip 383, skip 383, skip 383],
  branch [skip 16, color 0x321c52a498583, color 0x341c82cb53d82, color 0x541c82cb53d82, skip 383, skip 383,
  skip 383], skip 16, branch [skip 16, skip 16, color 0x3c5b4d2959800, skip 383, skip 383, skip 16], branch
  [color 0x289c562298583, color 0x15b453129800, color 0x3adb453159800, skip 383, skip 383, skip 383], branch
  [color 0x324482c9e3d82, color 0x23b453159800, color 0x1a3b453129800, skip 383, skip 383, skip 383], branch
  [skip 383, skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383], branch [skip 383, skip 383,
  skip 383], branch [skip 383, skip 383, skip 383], skip 383, skip 383, skip 383, skip 383, skip 383], branch
  [branch [skip 16, color 0x3900cb33ac000, color 0x3980cb0929800, skip 383, skip 383, skip 400, color
  0x4d00cb312b800], branch [skip 16, color 0x241630625ab06, color 0x3d830d3129800, skip 383, skip 383, skip
  383], branch [skip 16, skip 16, color 0x358482cb53d82, color 0x39834d312c000, skip 383, skip 383, skip 383],
  skip 16, skip 16, branch [color 0x4d9a9e22c0583, color 0x3c0325312c000, color 0x3a03450929800, skip 383, skip
  383, skip 383], branch [skip 383, skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383],
  branch [skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383], skip 383, skip 383, skip 383,
  skip 383, skip 383], branch [skip 16, skip 16, branch [color 0x310c549b3800, color 0x3b18c50931800, color
  0x148a9e21d0583, skip 383, skip 383, skip 383, color 0x4b50cd4133800], branch [skip 383, skip 383, skip 383,
  skip 400], branch [skip 383, skip 383, skip 383, skip 400], branch [skip 383, skip 383, skip 383, skip 400],
  branch [skip 383, skip 383, skip 383, skip 400], skip 383, skip 383, skip 383, skip 383, skip 400, branch
  []], branch [skip 16, skip 16, branch [skip 16, color 0x39c3450959800, color 0x14c29e22d0583, skip 383, skip
  383, skip 383], skip 16, branch [skip 383, skip 383, skip 16], branch [skip 383, skip 383, skip 383], branch
  [skip 383, skip 383, skip 383], skip 383, skip 383, skip 383, skip 383, skip 383], branch [skip 16, skip 16,
  skip 16, branch [skip 16, color 0x1bb453159800, color 0x58c82ccb53d82, skip 383, skip 383, skip 383], skip
  16, branch [skip 383, skip 383, skip 16], branch [skip 383, skip 383, skip 383], branch [skip 383, skip 383,
  skip 383], skip 383, skip 383, skip 383, skip 383, skip 383], branch [skip 16, skip 16, branch [skip 16, skip
  16, skip 16, skip 383, skip 383, skip 383], skip 16, skip 16, skip 16, branch [skip 383, skip 383, skip 383],
  skip 383, skip 383, skip 383, skip 383, skip 383], skip 16, skip 16, skip 16, branch [skip 16, skip 16, skip
  16, skip 16, branch [skip 383, skip 16, skip 383], skip 383, skip 16, skip 383, skip 383, skip 16], branch
  [skip 16, skip 16, skip 16, skip 16, branch [skip 383, skip 16, skip 383], skip 383, skip 383, skip 383, skip
  383, skip 383], skip 16, skip 16, skip 16, skip 16, skip 16, branch [skip 383, skip 16, skip 383, skip 383,
  skip 16], skip 383, skip 16, skip 383, skip 383, skip 383, skip 16, skip 16]

private def tree168_560 (α : Type) (skip color : Nat → α) (branch : List α → α) : α :=
  branch [(part168_560_0 α skip color branch), skip 767, skip 16, skip 16, (part168_560_1 α skip color branch),
  skip 767, branch [branch [branch [color 0x498b8d312b800, color 0x158bcd312b800, skip 383, skip 383, color
  0x54601ba2e0583, color 0x4d8bcd312b800], branch [color 0x418bcd312b800, color 0x18bcd312b800, color
  0x34d182cb53d82, skip 383, skip 383, color 0x50a01ba2e0583, color 0x498bcd312b800], branch [color
  0x400bcd312b800, color 0x9cb361d08605, color 0x480b8d3129800, skip 383, skip 383, color 0x12d334a988605,
  color 0x480bcd312b800], branch [color 0x4dd3828cd3d82, color 0x429b349d08605, color 0x2c0bcd312b800, skip
  383, skip 383, color 0x340bcd312b800, color 0x4e53ad84d3d82], branch [color 0x40bcd312b800, color
  0x4c0b8d3129800, color 0x4c0ba5312b800, skip 383, skip 383, skip 383, color 0x4c0bcd312b800], branch [skip
  383, skip 383, color 0x300bcd312b800, skip 400], branch [skip 383, skip 383, color 0x348b8d3129800, skip
  400], branch [skip 383, skip 383, color 0x12e01ba2e0583, skip 400], branch [skip 383, skip 383, skip 383,
  color 0x4a8bc5312b800], skip 383, skip 383, skip 383, branch [], branch [], branch []], branch [branch [color
  0x41dbcd3129800, color 0x1dbcd3129800, color 0x534182c9e3d82, skip 383, skip 383, skip 400, color
  0x49dbcd3129800], branch [skip 16, color 0x304382c9d3d82, color 0x11dbcd312b800, skip 383, skip 383, skip
  383], branch [skip 16, color 0x405bcd3129800, color 0x30c182c9d3d82, color 0x534182c8d1d82, skip 383, skip
  383, skip 383], skip 16, branch [skip 16, skip 16, color 0x2c5bcd3129800, skip 383, skip 383, skip 16],
  branch [color 0x324382c9d3d82, color 0x45bcd3129800, color 0x4c5ba53129800, skip 383, skip 383, skip 383],
  branch [skip 383, skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383], branch [skip 383,
  skip 383, skip 383], branch [skip 383, skip 383, skip 383], skip 383, skip 383, skip 383, skip 383, skip
  383], branch [skip 16, branch [color 0x93c531ab800, color 0x489bc53129800, color 0x28a3361d08605, skip 383,
  skip 383, skip 383, color 0x40d3c5312b800], branch [skip 383, skip 383, skip 383, skip 400], branch [skip
  383, skip 383, skip 383, skip 400], branch [skip 383, skip 383, skip 383, skip 400], branch [skip 383, skip
  383, skip 383, skip 400], skip 383, skip 383, skip 383, skip 383, skip 400, branch []], branch [skip 16,
  branch [skip 16, color 0x49c3c50929800, color 0x1343c5492b800, skip 383, skip 383, skip 383], skip 16, branch
  [skip 383, skip 383, skip 16], branch [skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383],
  skip 383, skip 383, skip 383, skip 383, skip 383], branch [skip 16, skip 16, branch [skip 16, color
  0x1c3cd3129800, color 0x30c982a353d82, skip 383, skip 383, skip 383], skip 16, branch [skip 383, skip 383,
  skip 16], branch [skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383], skip 383, skip 383,
  skip 383, skip 383, skip 383], branch [skip 16, skip 16, branch [skip 16, skip 16, skip 16, skip 383, skip
  383, skip 383], skip 16, skip 16, skip 16, branch [skip 383, skip 383, skip 383], skip 383, skip 383, skip
  383, skip 383, skip 383], skip 16, skip 16, branch [skip 16, skip 16, skip 16, skip 16, branch [skip 383,
  skip 16, skip 383], skip 383, skip 16, skip 383, skip 383, skip 16], branch [skip 16, skip 16, skip 16, skip
  16, branch [skip 383, skip 16, skip 383], skip 383, skip 383, skip 383, skip 383, skip 383], skip 16, skip
  16, skip 16, skip 16, skip 16, branch [skip 383, skip 16, skip 383, skip 383, skip 16], skip 383, skip 16,
  skip 383, skip 383, skip 383, skip 16, skip 16], skip 767, branch [branch [branch [color 0x390b0c33a9800,
  color 0x3245029d0a285, skip 383, skip 383, color 0x3d0b4c312b800, color 0x4d0b4c312b800], branch [color
  0x5b8b4c3129800, color 0x348d02ca63d82, color 0x348d02cb23d82, skip 383, skip 383, skip 383], branch [color
  0x580b4c312b800, color 0x20a932615ab06, color 0x38130c33a9800, skip 383, skip 383, skip 383], branch [color
  0x4d8b0c3129800, color 0x158b4c312b800, color 0x2d8b4c312b800, skip 383, skip 383, skip 383, color
  0x458b4c312b800], branch [color 0x1ab502b50a285, color 0x3c130c33a9800, color 0x4c132533ac000, skip 383, skip
  383, skip 383], branch [skip 383, skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383],
  branch [skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383], skip 383, skip 383, skip 383,
  skip 383, skip 383], skip 767, branch [branch [color 0x9bb453129800, color 0x2d19562298583, color
  0x11bb4d3129800, skip 383, skip 383, skip 383], skip 767, branch [color 0xb1a02d0e3d82, skip 767, color
  0x583b4d3129800, skip 767, skip 383, skip 383], branch [color 0x40ca02c9d3d82, color 0x50c202a1e3d82, color
  0x30c202c9d3d82, skip 383, skip 383, skip 383], skip 767, branch [color 0x5c3b4d3129800, skip 767, color
  0x314202a1d3d82, skip 383, skip 383], branch [skip 383, skip 383, skip 383], skip 767, branch [skip 383, skip
  383], branch [skip 383, skip 383], skip 383, skip 383, skip 383, skip 383], branch [branch [color
  0x389cc53129800, color 0x4282361d08605, color 0x38cb45312b800, skip 383, skip 383, skip 383, color
  0x4094cd33ac000], branch [color 0x609b259301d8b, color 0x39cb450929800, color 0x418a362d08605, skip 383, skip
  383, skip 383], branch [skip 383, skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383],
  branch [skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383], skip 383, skip 383, skip 383,
  skip 383, skip 383], skip 767, branch [branch [color 0x30ca02cb53d82, color 0x30ca02a353d82, color
  0x48da02e353d82, skip 383, skip 383, skip 383], skip 767, branch [color 0x59bb453129800, skip 767, color
  0x34da02a353d82, skip 383, skip 383], branch [skip 383, skip 383, skip 383], skip 767, branch [skip 383, skip
  383], branch [skip 383, skip 383], skip 383, skip 383, skip 383, skip 383], branch [branch [color
  0x309a52c8e3d82, color 0x4d0a028b53d82, color 0x309a2e48d3d82, skip 383, skip 383, skip 383], skip 767,
  branch [color 0x5b4485492b800, skip 767, color 0x549a028b53d82, skip 383, skip 383], branch [skip 383, skip
  383, skip 383], skip 767, branch [skip 383, skip 383], branch [skip 383, skip 383], skip 383, skip 383, skip
  383, skip 383], branch [branch [skip 383, skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip
  383], branch [skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383], branch [skip 383, skip
  383, skip 383], skip 383, skip 383, skip 383, skip 383, skip 383], skip 767, branch [branch [skip 383, skip
  383, skip 383], skip 767, branch [skip 383, skip 383], branch [skip 383, skip 383], branch [skip 383, skip
  383], skip 383, skip 383, skip 383, skip 383], branch [branch [skip 383, skip 383, skip 383], skip 767,
  branch [skip 383, skip 383], branch [skip 383, skip 383], branch [skip 383, skip 383], skip 383, skip 383,
  skip 383, skip 383], branch [skip 383, skip 383, skip 383, skip 383, skip 383], skip 767, branch [skip 383,
  skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383, skip 383], branch [skip 383, skip 383,
  skip 383, skip 383], branch [skip 383, skip 383, skip 383, skip 383], skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383], skip 16, branch [branch [branch [color 0x3b10c50bd9800, color 0x34a0ada363d82, color
  0x13289aa1d0583, skip 383, skip 383, skip 383, color 0x4350c5495b800], branch [color 0x310c54c2b800, color
  0x3b18cc0929800, color 0x5324029d0a285, skip 383, skip 383, skip 383, color 0x4b50cc412b800], branch [skip
  383, skip 383, skip 383, color 0x3850cc315b800], branch [skip 383, skip 383, skip 383, color
  0x4b988c3159800], branch [skip 383, skip 383, skip 383, color 0x3cd0c5315b800], branch [skip 383, skip 383,
  skip 383, color 0x3b50c5492b800], skip 383, skip 383, skip 383, skip 383, branch [], branch []], branch
  [branch [color 0x4db88c3159800, color 0x15c0c5315b800, color 0x35c0c5492b800, skip 383, skip 383, skip 383,
  skip 1552], branch [color 0x42d85a3b00a09, color 0x3b594c0ba9800, color 0x495c45312b800, skip 383, skip 383,
  skip 383], branch [skip 383, skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383], branch
  [skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383], skip 383, skip 383, skip 383, skip
  383, skip 383], branch [branch [color 0x5b8cc3159800, color 0x4db8c53159800, color 0x1db8cc3129800, skip 383,
  skip 383, skip 383, skip 1552], branch [color 0x488294850e101, color 0x4c39653459800, color 0x1c394d3429800,
  skip 383, skip 383, skip 383], branch [color 0x434882ca53d82, color 0x13c453129800, color 0x4abc453159800,
  skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383, skip 383], branch [skip 383, skip 383,
  skip 383], branch [skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383], skip 383, skip 383,
  skip 383, skip 383, skip 383], branch [branch [skip 784, skip 784, color 0x35c085492b800, skip 383, skip 383,
  skip 383, skip 1552], branch [color 0x48a294850e101, color 0x3b01450bd9800, color 0x13629820d2d83, skip 383,
  skip 383, skip 383], branch [color 0x2e0b061ab2605, color 0x310445492b800, color 0x3b04450929800, skip 383,
  skip 383, skip 383], branch [skip 383, skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383],
  branch [skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383], skip 383, skip 383, skip 383,
  skip 383, skip 383], branch [branch [skip 784, skip 784, skip 784, skip 383, skip 383, skip 383, skip 1552],
  branch [color 0x489294850e101, color 0x54c0828a53d82, color 0x34c0ada353d82, skip 383, skip 383, skip 383],
  branch [skip 383, skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383], branch [skip 383,
  skip 383, skip 383], branch [skip 383, skip 383, skip 383], skip 383, skip 383, skip 383, skip 383, skip
  383], branch [skip 784, skip 784, skip 784, skip 784, branch [skip 383, skip 383, skip 383, skip 383], skip
  383, skip 383, skip 383, skip 383, skip 383, skip 784], branch [branch [skip 383, skip 383, skip 383, skip
  383], branch [skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383], branch [skip 383, skip
  383, skip 383], branch [skip 383, skip 383, skip 383], skip 383, skip 383, skip 383, skip 383, skip 383],
  branch [branch [skip 383, skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383], branch [skip
  383, skip 383, skip 383], branch [skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383], skip
  383, skip 383, skip 383, skip 383, skip 383], branch [branch [skip 383, skip 383, skip 383, skip 383], branch
  [skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383],
  branch [skip 383, skip 383, skip 383], skip 383, skip 383, skip 383, skip 383, skip 383], branch [skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383, skip 383, skip 383],
  branch [skip 383, skip 383, skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383, skip 383,
  skip 383], branch [skip 383, skip 383, skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383,
  skip 383, skip 383], skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383], skip 767, branch
  [branch [skip 16, branch [color 0x2329a2ac98583, color 0x141bcd3159800, color 0x1c4bcd3129800, skip 383, skip
  383, skip 383], branch [color 0x28d1d62298583, color 0x11bc53129800, color 0x4a9bc53159800, skip 383, skip
  383, skip 383], branch [skip 383, skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383],
  branch [skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383], skip 383, skip 383, skip 383,
  skip 383, skip 383], skip 767, branch [skip 16, skip 16, branch [color 0x5943c53129800, skip 767, color
  0x230402c9d3d82, skip 383, skip 383], branch [skip 383, skip 383, skip 383], skip 767, branch [skip 383, skip
  383], branch [skip 383, skip 383], skip 383, skip 383, skip 383, skip 383], branch [skip 16, skip 16, branch
  [skip 16, skip 16, color 0x559c02c8e3d82, skip 383, skip 383], branch [color 0x5b43854929800, skip 767, color
  0x531c02c8d1d82, skip 383, skip 383], branch [skip 383, skip 383, skip 383], skip 767, branch [skip 383, skip
  383], branch [skip 383, skip 383], skip 383, skip 383, skip 383, skip 383], branch [skip 16, skip 16, branch
  [skip 16, skip 16, skip 16, skip 383, skip 383], branch [skip 383, skip 383, skip 383], skip 767, branch
  [skip 383, skip 383], branch [skip 383, skip 383], skip 383, skip 383, skip 383, skip 383], skip 16, skip 16,
  branch [skip 16, skip 16, skip 16, skip 16, branch [skip 383, skip 383], skip 383, skip 383, skip 383, skip
  16], branch [branch [skip 383, skip 383, skip 383], skip 767, branch [skip 383, skip 383], branch [skip 383,
  skip 383], branch [skip 383, skip 383], skip 383, skip 383, skip 383, skip 383], branch [branch [skip 383,
  skip 383, skip 383], skip 767, branch [skip 383, skip 383], branch [skip 383, skip 383], branch [skip 383,
  skip 383], skip 383, skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383, skip 383, skip
  383], skip 767, branch [skip 383, skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383, skip
  383], branch [skip 383, skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383, skip 383], skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383], branch [branch [skip 16, skip 16, branch [skip 383,
  skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383],
  branch [skip 383, skip 383, skip 383], skip 383, skip 383, skip 383, skip 383, skip 383], skip 767, branch
  [skip 16, skip 16, branch [skip 383, skip 383, skip 383], skip 767, branch [skip 383, skip 383], branch [skip
  383, skip 383], skip 383, skip 383, skip 383, skip 383], branch [skip 16, skip 16, skip 16, branch [skip 383,
  skip 383, skip 383], skip 767, branch [skip 383, skip 383], branch [skip 383, skip 383], skip 383, skip 383,
  skip 383, skip 383], branch [skip 16, skip 16, skip 16, branch [skip 383, skip 383, skip 383], skip 767,
  branch [skip 383, skip 383], branch [skip 383, skip 383], skip 383, skip 383, skip 383, skip 383], skip 16,
  skip 16, skip 16, branch [branch [skip 383, skip 383, skip 383], skip 767, branch [skip 383, skip 383],
  branch [skip 383, skip 383], branch [skip 383, skip 383], skip 383, skip 383, skip 383, skip 383], branch
  [skip 383, skip 383, skip 383, skip 383, skip 383], skip 767, branch [skip 383, skip 383, skip 383, skip
  383], branch [skip 383, skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383, skip 383],
  branch [skip 383, skip 383, skip 383, skip 383], skip 383, skip 383, skip 383, skip 383, skip 383, skip 383],
  branch [skip 16, skip 16, skip 16, branch [branch [skip 383, skip 383, skip 383, skip 383], branch [skip 383,
  skip 383, skip 383], branch [skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383], branch
  [skip 383, skip 383, skip 383], skip 383, skip 383, skip 383, skip 383, skip 383], branch [skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383, skip 383, skip 383],
  branch [skip 383, skip 383, skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383, skip 383,
  skip 383], branch [skip 383, skip 383, skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383,
  skip 383, skip 383], skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383], skip 767, branch
  [skip 16, skip 16, skip 16, branch [skip 16, skip 16, branch [skip 383, skip 383], branch [skip 383, skip
  383], branch [skip 383, skip 383], skip 383, skip 383, skip 383, skip 383], skip 16, skip 16, branch [skip
  383, skip 383, skip 383, skip 16], branch [skip 383, skip 383, skip 383, skip 383], branch [skip 383, skip
  383, skip 383, skip 383], branch [skip 383, skip 383, skip 383, skip 383], skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383], branch [skip 16, skip 16, skip 16, skip 16, branch [skip 16, skip 16, branch [skip
  383, skip 383], branch [skip 383, skip 383], branch [skip 383, skip 383], skip 383, skip 383, skip 383, skip
  383], skip 16, skip 16, branch [skip 383, skip 383, skip 383, skip 16], branch [skip 383, skip 383, skip 383,
  skip 383], branch [skip 383, skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383, skip 383],
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383], branch [skip 16, skip 16, skip 16, skip 16,
  branch [skip 16, skip 16, skip 16, skip 16, branch [skip 383, skip 383], skip 383, skip 383, skip 383, skip
  383], skip 16, skip 16, skip 16, skip 16, branch [skip 383, skip 383, skip 383, skip 383], branch [skip 383,
  skip 383, skip 383, skip 383], skip 383, skip 383, skip 383, skip 383, skip 383, skip 383], branch [skip 16,
  skip 16, skip 16, branch [skip 16, skip 16, skip 16, skip 16, skip 16, skip 383, skip 383, skip 383, skip
  383], skip 16, skip 16, skip 16, skip 16, skip 16, branch [skip 383, skip 383, skip 383, skip 383], skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383], skip 16, skip 16, skip 16, skip 16, branch [skip 16, skip
  16, skip 16, skip 16, skip 16, skip 16, branch [skip 383, skip 16, skip 383, skip 383], skip 383, skip 16,
  skip 383, skip 383, skip 383, skip 16], branch [skip 16, skip 16, skip 16, skip 16, skip 16, skip 16, branch
  [skip 383, skip 16, skip 383, skip 383], skip 383, skip 383, skip 383, skip 383, skip 383, skip 383], skip
  16, skip 16, skip 16, skip 16, skip 16, skip 16, skip 16, branch [skip 383, skip 16, skip 383, skip 383, skip
  383, skip 16], skip 383, skip 16, skip 383, skip 383, skip 383, skip 383, skip 16, skip 16]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 35000000 in
private def checked168_560 := need_of_tree (168,560) tree168_560 (by decide +kernel)

private def part168_208_0 (α : Type) (skip color : Nat → α) (branch : List α → α) : α :=
  branch [branch [branch [color 0x1021dd312b800, color 0x1821353159800, skip 7, skip 7, color 0x50195d3123800,
  color 0x581935315a000, color 0x600b422298583, skip 7], skip 770, branch [color 0x18a15d3129800, color
  0x30995a4953000, color 0x2c0b422498583, color 0x50995d3123800, color 0x589935315a000, color 0x28490360da806,
  color 0x40b422298403], skip 770, branch [skip 7, skip 7, color 0x3083bab981582, color 0x5c8b421298203, skip
  770, color 0x2c491860da806, color 0x48b421298203], branch [skip 7, skip 7, skip 7, color 0xca3422298583, skip
  770, color 0x5c1935315a000, color 0x48b422298403], skip 7, skip 7, skip 7, skip 7, branch [], skip 770,
  branch [], branch [], branch [], skip 7], branch [branch [color 0x2ba15bb151800, color 0x1ba15bb151800, skip
  7, skip 7, skip 1631, color 0x51a15bb152000, color 0x39a15bb152000, skip 7], skip 863, branch [color
  0x182153b129800, color 0x342103c951800, color 0x3c2103a951800, skip 1631, color 0x542103b151800, color
  0x2b385b6082c86, color 0x4c2103b151800], skip 863, branch [skip 7, skip 7, color 0x3b215ba952000, skip 383,
  skip 863, color 0x28391b6082c86, color 0x4b215bc152000], branch [skip 7, skip 7, skip 7, skip 383, skip 863,
  color 0x54215bb152000, color 0x4c215bb152000], skip 7, skip 7, skip 7, skip 7, skip 383, skip 863, branch [],
  branch [], branch [], skip 7], branch [branch [color 0x1c215d3129800, color 0x4e5b4a2298583, skip 7, skip 7,
  color 0x35a49a2c0583, color 0x165b4a2298583, color 0xac98c3b01404, skip 7], branch [color 0x921dd33ac000,
  color 0x10a1dd312b800, color 0x4e2349a2c0583, skip 7, skip 7, skip 383, color 0x39c90c3b29c04, color
  0x9c90c3b29c04, skip 7], branch [color 0x11c25d3129800, color 0x40a34992c0203, skip 7, skip 7, skip 383, skip
  383, color 0x60db4a2298583, skip 7], branch [color 0x58a15d3129800, color 0x44db2192c0203, skip 7, skip 7,
  skip 383, skip 383, skip 7], branch [color 0x1da15d3129800, color 0x35c15a4951800, color 0x43c9b40189404,
  skip 383, skip 383, skip 383, color 0x402b4a2298583], branch [skip 7, color 0x2141dd312a000, color
  0x2941dd312a000, skip 383, skip 383, skip 383], branch [skip 7, skip 7, color 0x301c3ab981582, skip 383, skip
  383, skip 383], branch [skip 7, skip 7, skip 7, skip 383, skip 383, skip 383], skip 7, skip 7, skip 7, skip
  7, skip 383, skip 383, skip 383, skip 383, skip 7], branch [branch [color 0x9c15d312a000, color
  0x1bc15d3129800, skip 7, skip 7, skip 383, color 0xe2362298303, color 0x39c15d312a000, skip 7], skip 866,
  branch [color 0x1041dd312a000, color 0x30415d4929800, color 0x28415d3129800, skip 383, color 0x28415d3129800,
  color 0x3ad515480a09, color 0x48415d3129800], skip 866, branch [skip 7, skip 7, color 0x2b415d492a000, skip
  383, skip 383, color 0x14634a1298203, color 0x4b415d412a000], branch [skip 7, skip 7, skip 7, skip 383, skip
  383, color 0x4e34a2298583, color 0xd0254b20e501], skip 7, skip 7, skip 7, skip 7, skip 383, skip 383, branch
  [], branch [], branch [], skip 7], branch [branch [color 0x418965315a000, color 0x1389dd312a000, skip 7, skip
  7, skip 383, skip 383, color 0x398965315a000, skip 7], branch [color 0x4009053159800, color 0x100a5d312b800,
  skip 7, skip 7, skip 383, skip 383, color 0xb99343e29c04, skip 7], branch [color 0x40918533aa000, color
  0x40925d33ac000, skip 7, skip 7, skip 383, skip 383, color 0x2881449d2a605, skip 7], branch [color
  0x140985315a000, color 0x1c09053129800, color 0x3c09052959800, skip 383, skip 383, color 0x3409053159800,
  color 0x4c09053159800], branch [skip 7, color 0x34095d492a000, color 0x41b93439ad404, skip 383, skip 383,
  color 0x23d295300a09, color 0x42b92a5300a09], branch [skip 7, skip 7, color 0x2b095d492a000, skip 383, skip
  383, color 0x10e34a2298583, color 0x4b095d412a000], branch [skip 7, skip 7, skip 7, skip 383, skip 383, skip
  383, color 0x4e34a4298203], skip 7, skip 7, skip 7, skip 7, skip 383, skip 383, skip 383, branch [], branch
  [], skip 7], branch [branch [color 0x141a053159800, color 0x148b522298583, color 0x3c19053159800, skip 383,
  skip 383, skip 383, color 0x4c19053159800], branch [skip 7, color 0x140b4a5298203, color 0x5c0b4a2298583,
  skip 383, skip 383, skip 383, color 0x50b4a4298203], branch [skip 7, skip 7, color 0x28e34a21c0583, skip 383,
  skip 383, skip 383, color 0x163a508a4e501], branch [skip 7, skip 7, skip 7, skip 383, skip 383, skip 383,
  color 0x40b4a1298203], skip 7, skip 7, skip 7, skip 7, skip 383, skip 383, skip 383, skip 383, branch [],
  skip 7], branch [branch [color 0x15b9e5315a000, color 0x1db95d3129800, color 0x3d9965315a000, skip 383, skip
  383, skip 383, color 0x459965315a000], branch [skip 7, color 0x1c395d3129800, color 0x3c195a3153800, skip
  383, skip 383, skip 383], branch [skip 7, skip 7, color 0x3941dd312a000, skip 383, skip 383, skip 383],
  branch [skip 7, skip 7, skip 7, skip 383, skip 383, skip 383], skip 7, skip 7, skip 7, skip 7, skip 383, skip
  383, skip 383, skip 383, skip 7], branch [branch [color 0x2be1b403a9404, color 0x63c1b483a9404, color
  0x3d815a3153800, skip 383, skip 383, skip 383, color 0x124b488a1e501], branch [skip 7, color 0x1c01053129800,
  color 0x3c01023151800, skip 383, skip 383, skip 383], branch [skip 7, skip 7, color 0x3a815a3153800, skip
  383, skip 383, skip 383], branch [skip 7, skip 7, skip 7, skip 383, skip 383, skip 383], skip 7, skip 7, skip
  7, skip 7, skip 383, skip 383, skip 383, skip 383, skip 7], branch [branch [color 0x3d895d3129800, color
  0x158a5d312b800, color 0x3d895d312a000, skip 383, skip 383, skip 383, color 0x45895d312a000], branch [skip 7,
  color 0x24e3263298203, color 0x2ca31a24c0583, skip 383, skip 383, skip 383], branch [skip 7, skip 7, color
  0x5c634a2298583, skip 383, skip 383, skip 383], branch [skip 7, skip 7, skip 7, skip 383, skip 383, skip
  383], skip 7, skip 7, skip 7, skip 7, skip 383, skip 383, skip 383, skip 383, skip 7], branch [branch [skip
  383, skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383, skip 383], branch [skip 383, skip
  383, skip 383, skip 383], branch [skip 383, skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip
  383, skip 383], skip 383, skip 383, skip 383, skip 383, skip 383, branch []], branch [skip 7, branch [skip
  383, skip 383, skip 383], branch [skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383],
  branch [skip 383, skip 383, skip 383], skip 383, skip 383, skip 383, skip 383, skip 383], branch [skip 7,
  skip 7, branch [skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383], branch [skip 383, skip
  383, skip 383], skip 383, skip 383, skip 383, skip 383, skip 383], branch [skip 7, skip 7, skip 7, branch
  [skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383], skip 383, skip 383, skip 383, skip
  383, skip 383], branch [skip 7, skip 7, skip 7, skip 7, branch [skip 383, skip 383, skip 383], skip 383, skip
  383, skip 383, skip 383, skip 383], branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 383, skip 383, skip
  383, skip 383, skip 383], skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 7]

private def tree168_208 (α : Type) (skip color : Nat → α) (branch : List α → α) : α :=
  branch [(part168_208_0 α skip color branch), skip 767, skip 2, skip 2, skip 95, skip 95, branch [skip 2, skip
  2, branch [branch [color 0x18b2543129800, color 0x58b2543129800, color 0x41325433a9800, skip 7, skip 7, skip
  383, skip 383, skip 7], skip 767, branch [color 0xd2861d0a605, color 0x19325d33a9800, skip 7, skip 7, skip
  383, skip 383, skip 7], skip 767, branch [color 0x2b124e2298583, color 0x5b1249a2c0583, color
  0x6252861d0a605, skip 383, skip 383, skip 383], skip 767, branch [skip 7, skip 7, color 0x3021bab981582, skip
  383, skip 383], branch [skip 7, skip 7, skip 7, skip 383, skip 383], skip 7, skip 7, skip 7, skip 7, skip
  383, skip 383, skip 383, skip 7], branch [branch [color 0x410a5e33d1800, skip 98, skip 7, skip 7, skip 383,
  skip 98, color 0x398a5c3151800, skip 7], branch [color 0x5b8a5c3151800, color 0x11c255b12b800, skip 7, skip
  7, skip 383, skip 383, skip 7], skip 98, branch [color 0x58a5c3151800, skip 98, color 0x3d8a5c2951800, skip
  383, skip 98, skip 383, color 0x458a5c3151800], branch [skip 7, color 0x1b425d4929800, color 0x3b425e2951800,
  skip 383, skip 383, skip 383], skip 98, branch [skip 7, skip 7, skip 7, skip 383, skip 98, skip 383], skip 7,
  skip 7, skip 7, skip 7, skip 383, skip 98, skip 383, skip 383, skip 7], skip 767, branch [branch [color
  0x982862d0a605, skip 98, color 0x3402861d0a605, skip 383, skip 98, skip 383, color 0x40524e2298583], branch
  [skip 7, color 0x1c4a5d3129800, color 0x3c1a5e3151800, skip 383, skip 383, skip 383], skip 98, branch [skip
  7, skip 7, skip 7, skip 383, skip 98, skip 383], skip 7, skip 7, skip 7, skip 7, skip 383, skip 98, skip 383,
  skip 383, skip 7], skip 767, branch [branch [color 0x2b624c2298583, color 0x13624c2298583, color
  0x5b4249a2c0583, skip 383, skip 383, skip 383], skip 767, branch [skip 7, skip 7, color 0x362c261d08605, skip
  383, skip 383], branch [skip 7, skip 7, skip 7, skip 383, skip 383], skip 7, skip 7, skip 7, skip 7, skip
  383, skip 383, skip 383, skip 7], skip 98, branch [branch [skip 383, skip 98, skip 383, skip 383], branch
  [skip 383, skip 383, skip 383], skip 98, branch [skip 383, skip 98, skip 383], branch [skip 383, skip 98,
  skip 383], skip 383, skip 98, skip 383, skip 383, skip 383], skip 767, branch [skip 7, skip 7, branch [skip
  383, skip 383], branch [skip 383, skip 383], branch [skip 383, skip 383], skip 383, skip 383, skip 383, skip
  383], skip 98, branch [skip 7, skip 7, skip 7, skip 7, branch [skip 383, skip 98], skip 383, skip 98, skip
  383, skip 383], branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 383, skip 98, skip 383, skip 383], skip
  7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 383, skip 98, skip 383, skip 383, skip 383, skip 7], skip 2,
  skip 2, skip 2, branch [branch [branch [color 0x3c10de33d1800, color 0x329c49a0c0583, color 0x3410dd4c2b800,
  skip 383, skip 383, skip 383, color 0x4b50dc4153800], skip 2, skip 95, skip 2, skip 7, skip 2, skip 7, skip
  2, skip 383, skip 2, skip 95, skip 2, branch [], skip 7], branch [branch [color 0x3d90dc33d1800, color
  0x402b2e1d0a285, color 0x3590d44dab800, skip 383, skip 383, skip 383, color 0x4062c9a0c0583], branch [skip 7,
  color 0x34c29e20c0583, color 0x18595433a9800, skip 383, skip 383, skip 383], branch [skip 7, skip 7, color
  0x34595d4c2b800, skip 383, skip 383, skip 383], branch [skip 7, skip 7, skip 7, skip 383, skip 383, skip
  383], skip 7, skip 7, skip 7, skip 7, skip 383, skip 383, skip 383, skip 383, skip 7], skip 2, skip 95, skip
  2, branch [branch [skip 383, skip 383, skip 383, skip 383], skip 2, skip 95, skip 2, branch [skip 383, skip
  2, skip 95, skip 2], skip 383, skip 2, skip 95, skip 2, skip 383, branch []], branch [skip 7, branch [skip
  383, skip 10, skip 383], branch [skip 383, skip 103, skip 383], branch [skip 383, skip 106, skip 383], branch
  [skip 383, skip 383, skip 383], skip 383, skip 383, skip 383, skip 383, skip 383], skip 2, skip 95, skip 2,
  branch [skip 7, skip 7, skip 2, skip 7, skip 2, skip 383, skip 2, skip 95, skip 2, skip 383], skip 7, skip 7,
  skip 2, skip 7, skip 2, skip 7, skip 383, skip 2, skip 95, skip 2, skip 383, skip 383, skip 7], skip 767,
  branch [branch [branch [skip 383, skip 383, skip 383, skip 383], skip 2, skip 95, skip 2, branch [skip 383,
  skip 2, skip 95, skip 2], skip 383, skip 2, skip 95, skip 2, skip 383, branch []], branch [skip 7, branch
  [skip 383, skip 10, skip 383], branch [skip 383, skip 103, skip 383], branch [skip 383, skip 106, skip 383],
  branch [skip 383, skip 383, skip 383], skip 383, skip 383, skip 383, skip 383, skip 383], skip 2, skip 95,
  skip 2, branch [skip 7, skip 7, skip 2, skip 7, skip 2, skip 383, skip 2, skip 95, skip 2, skip 383], skip 7,
  skip 7, skip 2, skip 7, skip 2, skip 7, skip 383, skip 2, skip 95, skip 2, skip 383, skip 383, skip 7], skip
  767, branch [branch [branch [skip 383, skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383],
  branch [skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383], branch [skip 383, skip 383,
  skip 383], skip 383, skip 383, skip 383, skip 383, skip 383], skip 767, branch [skip 7, skip 7, branch [skip
  383, skip 383], branch [skip 383, skip 383], branch [skip 383, skip 383], skip 383, skip 383, skip 383, skip
  383], branch [skip 7, skip 7, skip 7, branch [skip 383, skip 383], branch [skip 383, skip 383], skip 383,
  skip 383, skip 383, skip 383], branch [skip 7, skip 7, skip 7, skip 7, branch [skip 383, skip 383], skip 383,
  skip 383, skip 383, skip 383], branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 383, skip 383, skip 383,
  skip 383], skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 7], skip 2, skip 95, skip 2, branch [branch [skip 383, skip 2, skip 95, skip 2, skip 383, skip 383],
  branch [skip 383, skip 383, skip 383, skip 383, skip 383], skip 2, skip 95, skip 2, branch [skip 383, skip 2,
  skip 95, skip 2, skip 383], branch [skip 383, skip 2, skip 95, skip 2, skip 383], skip 383, skip 2, skip 95,
  skip 2, skip 383, skip 383, skip 383], skip 767, branch [skip 7, skip 7, branch [skip 383, skip 10, skip 383,
  skip 383], branch [skip 383, skip 103, skip 383, skip 383], branch [skip 383, skip 106, skip 383, skip 383],
  branch [skip 383, skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383, skip 383], skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383], skip 2, skip 95, skip 2, branch [skip 7, skip 7, skip 7,
  skip 2, skip 7, skip 2, branch [skip 383, skip 2, skip 95, skip 2], skip 383, skip 2, skip 95, skip 2, skip
  383, skip 383], branch [skip 7, skip 7, skip 7, skip 2, skip 7, skip 2, skip 7, skip 383, skip 2, skip 95,
  skip 2, skip 383, skip 383], skip 7, skip 7, skip 7, skip 2, skip 7, skip 2, skip 7, skip 7, skip 383, skip
  2, skip 95, skip 2, skip 383, skip 383, skip 383, skip 7]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 35000000 in
private def checked168_208 := need_of_tree (168,208) tree168_208 (by decide +kernel)

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1.H2 := by
  intro key h
  rw [group2_eq] at h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · exact checked42_176
  · exact checked42_644
  · exact checked168_560
  · exact checked168_208
