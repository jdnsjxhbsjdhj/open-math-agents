import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1

/-! Check the compact inside-star color certificates. -/

open OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1

private def part42_648_0 (α : Type) (skip color : Nat → α) (branch : List α → α) : α :=
  branch [branch [branch [color 0xb191a312b800, color 0x131a9a312b800, color 0x23191a315a800, color
  0x1b291a312b800, color 0x3b191aa95a000, color 0x23191a312b800, color 0x35191ab15a000, color 0x24dd621298603,
  color 0x4b191a315a800], branch [color 0x3191a312b800, skip 15, color 0x40191b312a000, color 0x101a9a312b800,
  color 0x38191aa932000, color 0x50191a312b800, color 0x30191b312a000, color 0x24152e1498583, color
  0x48191b312a000], branch [skip 15, color 0x18291a312b800, color 0x20191a4932800, color 0x20191a312b800, color
  0x50191a315a800, color 0x38191a315a800, color 0x50191a4932800], branch [skip 15, skip 15, color
  0x38991b312a000, color 0x50991a312b800, color 0x28991b312a000, color 0x38991b312a000, color 0x48991b312a000],
  skip 15, skip 15, branch [skip 15, skip 15, color 0x34191aa133800, color 0x52191a315a800, color
  0x5c191b312a000, color 0x54191ab15a000, color 0x54191ac932000], skip 15, skip 15, skip 15, branch [color
  0x53991a2933800, color 0x5a991b312a000, color 0x53991aa932000, skip 15], branch [], branch [], branch [],
  branch [], skip 15, skip 15], branch [branch [color 0x23c11a312b800, skip 15, color 0x2bc91a312b800, color
  0x185d329298203, color 0x105d2e1498203, skip 15, skip 15], branch [color 0xb211c312b800, color
  0x10c21b312b800, color 0x40a11b315b800, color 0x18a11b312b800, color 0x38c91a2933800, color 0x58a11b312b800,
  color 0x30a11b315b800, color 0x20dd629298583, color 0x50c91a4933800], branch [color 0x18211b312b800, skip 15,
  color 0x495d2e1618203, color 0x58491a312b800, color 0x311d0158e501, color 0x165d2e1498203, color
  0x215d629298583, color 0x1dd12c2e0203], branch [skip 15, color 0x1ca11b312b800, color 0x21c91a4933800, color
  0x59a11b312b800, color 0x51a11b315b800, color 0x39c11a315b800, color 0x51c91a4933800], branch [skip 15, skip
  15, color 0x5a2d2e1498203, color 0x3d11d0100e501, color 0x265d629298583, color 0x4c038a84d4582], skip 15,
  skip 15, branch [skip 15, skip 15, color 0x2cdd12de18203, color 0x5c211b312ba00, color 0x4dd329298203, color
  0x4dd12ae18203], skip 15, skip 15, skip 15, branch [color 0x5aa11b312ba00, color 0x3d91d0100e501, skip 15],
  branch [], branch [], branch [], skip 15, skip 15], branch [branch [color 0x5b11a312b800, color
  0xdb11a312b800, color 0x45b91b312a000, color 0x15b29a312b800, color 0x2db91b312a000, color 0x1db11a312b800,
  color 0x35b91b312a000, color 0x95ad13c01b04, color 0x4502962c98203], branch [color 0x1b391a312b800, skip 15,
  color 0x23391a312b800, color 0x55b8ac8c9bd82, color 0x2b391a312b800, color 0x15329a312b800, color
  0x35391b312a000, color 0x2b18149d0a605, color 0x4d311a312b800], branch [skip 15, color 0x11ba9a312b800, color
  0x31b91b492a000, color 0x51b91a312b800, color 0x29b91b312a000, color 0x60852e1498203, color 0x49b91b312a000],
  branch [skip 15, skip 15, color 0x20311a312b800, color 0x103a9a312b800, color 0x28311a312b800, color
  0x64852e1618203, color 0x48391a312b800], skip 15, skip 15, branch [skip 15, skip 15, color 0x34391b212b800,
  color 0x143a9b312a000, color 0x52391a312b800, color 0x2c391b312a000, color 0x4c391b312a000], skip 15, skip
  15, skip 15, branch [color 0x383150158b501, color 0x52b91a312b800, color 0x52b91b312a000, skip 15], branch
  [], branch [], branch [], branch [], skip 15, skip 15], branch [branch [color 0x4052d13b01c04, color
  0x40cd2e1498203, color 0x52c908130e501, color 0x4052d13b01c04, color 0x2d150158cd01, color 0x18d11b312a000,
  color 0x30d11b312a000, color 0x20cd2e1498583, color 0x48d11b312a000], branch [color 0x2bd1d13b04c04, skip 15,
  color 0x5a4d2e1498203, color 0x64d2d13b01c04, color 0x1bd2d13b01c04, color 0x23d150148e501, color
  0x1bd108148e501, color 0x14b2d13b01c04], branch [skip 15, color 0x42d6513b01c04, color 0x35a01498b2e05, color
  0x59d11a312b800, color 0x29d11b312a000, color 0x39d11b312a000, color 0x49d11b312a000], branch [skip 15, skip
  15, color 0x21d81318aa605, color 0x3a5150100cd01, color 0x604d2e1498203, color 0x3c32d16301c04], skip 15,
  skip 15, branch [skip 15, skip 15, color 0x5bd2d16101c04, color 0x5a511a312b980, color 0x4db1a93904b04, color
  0x2cd164498203], skip 15, skip 15, skip 15, branch [color 0x5ad11a312b980, color 0x3dd150100cd01, skip 15],
  branch [], branch [], branch [], skip 15, skip 15], branch [branch [color 0x9b11a315b800, color
  0x118a9b312a000, color 0x1389b24934000, color 0x1b891b312a000, color 0x51891b315a000, color 0x59891b312a000,
  color 0x39891b315a000, color 0x51891c4932000], branch [color 0x40091b315a000, color 0x100a1b312b800, color
  0x8311a4933800, color 0x300932192b800, color 0x100a1b315b800, color 0x20091b312a000, color 0x38091b315a000,
  color 0x50091a4933800], branch [color 0xc11b312a000, color 0x40b11a312b800, color 0x38929b33aa000, color
  0x10b29a312b800, color 0x10b29c312a000, color 0x50929b33aa000, color 0x38c11b312a000, color 0x48929b33aa000],
  branch [color 0x1009b24933800, color 0x18091b312a000, color 0x38091c2932000, color 0x18091b315a000, color
  0x58091b312a000, color 0x30091b315a000, color 0x48091c4132000], branch [color 0xc311a4933800, color
  0x340932192b800, color 0x38b11a2933800, color 0x140a1b315b800, color 0x20b11a312b800, color 0x34091a315b800,
  color 0x48b11c4132000], branch [color 0x9429b312a000, color 0x128a1b315b800, color 0x390a9b312a000, color
  0x12899331da000, color 0x510a1b312b800, color 0x310a9b312a000, color 0x4b091b412a000], branch [color
  0x3c091c4932000, color 0x140a1c4933800, color 0x340934192a000, color 0x248d162298583, color 0x52091b315a000,
  color 0x5c091b312a000, color 0x54091c4932000], branch [color 0x18b11a4933800, color 0x58b11c312a000, color
  0x33891c4932000, color 0x4899343931800], branch [color 0x150a194933800, color 0x590a1b3123800, color
  0x35091a4933800, color 0x4d091c3932000], branch [color 0x118a9b312a000, color 0x530931992a000, color
  0x150a962c98203, color 0x4b093b192a000], branch [color 0x1389b42932000, color 0x53891a2933800, color
  0x5a891b312a000, color 0x4b891c2932000], branch [], branch [], branch [], branch [], branch [], branch []],
  branch [branch [color 0x9d91a315b800, color 0x11ba9b312a000, color 0x14d9b24933800, color 0x1cb91b312a000,
  color 0x51d91a315b800, color 0x59b91b312a000, color 0x39d91b315a000, color 0x49b91b315a000], branch [skip 15,
  color 0x60510a120e501, color 0x30591a4933800, color 0x205952120e501, color 0x503952120e281, color
  0x18390a120e501, color 0x2052962c98583], branch [skip 15, color 0x1d5908120e501, color 0x58b91b312a000, color
  0x5159d0120e501, color 0x50d91a312b980, color 0x3d5908120e501, color 0x252962c98203], skip 15, branch [color
  0x30d91a4933800, color 0x14d2965298203, color 0x1d908120e501, color 0x51b908150a281, color 0x61b908120e501,
  color 0x4d9b8a84e5582], branch [color 0x355908150a181, color 0x30d2962c98203, color 0x65108158a501, color
  0x515a9a312b980, color 0x653908120e501, color 0xd2964298203], branch [color 0x5c391b315a000, color
  0x3590a120e501, color 0x255908130a501, color 0x52591a315b980, color 0x5c391b312c200, color 0xb3908120e501],
  branch [color 0x531931c932000, color 0x29d2162298583, color 0x35b91b315a000, color 0x4d993b315a000], branch
  [color 0x5b1ab1492ba00, color 0x603952120e501, color 0x23052e149a583], branch [color 0x51d91a312b980, color
  0x623950120e501, color 0x2102962c9a583], branch [color 0x53d91a2933980, color 0x5ab91b312c200, color
  0x385908120e501], branch [], branch [], branch [], branch [], branch []], branch [branch [skip 15, color
  0x29321631db800, color 0x9b11a315b800, color 0x32495010a6501, color 0x11d21b315b800, color 0x2132e231ab800,
  color 0x39526331db800, color 0x54b11a315b800], branch [skip 15, color 0xb4d261298203, color 0x59b11a315b800,
  color 0x10a2962c98203, color 0x59d11b312ba00, color 0x20e52a1498583, color 0xa2962c98203], branch [skip 15,
  skip 15, color 0x58b11a312b800, color 0x621a9222e0583, color 0x5e252e1498203, color 0x1d3908148e501, color
  0x61aa612a0583], skip 15, skip 15, branch [color 0x59329a312b800, color 0x20caa61298203, color
  0x28cd261618203, color 0x58cd261298203, color 0x253908148e501, color 0xd3908148e501], branch [color
  0x5a311a315b800, color 0x25caa61298203, color 0x35093014a6501, color 0x5ca52e1618203, color 0x5a511b312ba00,
  color 0xb3908148e501], branch [color 0x1351b24933800, color 0x25b11a312b800, color 0x35d11a4933800, color
  0x4b511e3932000], branch [color 0x58d11b312ba00, color 0x22b950148e501, color 0x1ab908148e501], branch [color
  0x5922962c98203, color 0x623950148e501, color 0x1b3908148e501], branch [color 0x303950148e501, color
  0x5ad11b312ba00, color 0x183908148e501], branch [], branch [], branch [], branch [], branch []], branch
  [branch [skip 15, skip 15, color 0x9811b312a000, color 0x14829a312b800, color 0x11829b312a000, color
  0x51029b33aa000, color 0x39029b33aa000, color 0x54811b312a000], branch [skip 15, skip 15, color
  0x59811b312a000, color 0x53152118e501, color 0x51b11a312b980, color 0x60952e1498203, color 0xe2964298203],
  branch [skip 15, skip 15, color 0x58311a312b800, color 0x2c61d13b04c04, color 0x58152e1498203, color
  0x60152e1498203, color 0x1462d13b01c04], skip 15, skip 15, skip 15, branch [color 0x5c011b312a000, color
  0x24952e1618203, color 0x5190a130e501, color 0x24e5162298583, color 0x52311a312b980, color 0x4e2964298203],
  branch [color 0x15829b312a000, color 0x55811a312b800, color 0x35811b312a000, color 0x4d811b312a000], branch
  [color 0x50b11a312b980, color 0x12652e1498203, color 0x20152e149a583], branch [color 0x5b152e1498203, color
  0x13652e1498203, color 0x3462d13b01c04], branch [color 0x383118158b501, color 0x52b11a312b980, color
  0x383108158e501], branch [], branch [], branch [], branch [], branch []], branch [skip 15, skip 15, skip 15,
  branch [color 0x50991a4933800, color 0x58991b312a000, color 0x50991b315a000, color 0x38991b315a000], branch
  [color 0x151a194933800, color 0x214a9a312b800, color 0x514a1b315b800, color 0x3d4a194933800], branch [color
  0x11ca9b312a000, color 0x1b215010a6501, color 0x53492b192a000, color 0x3b215010a6501], branch [color
  0x2052962298583, color 0x524931c932000, color 0x5bc91b312a000, color 0x3d491b315a000], branch [], branch [],
  branch [], branch [], branch [], branch []], branch [skip 15, skip 15, skip 15, skip 15, branch [color
  0x5d1a99312ba00, color 0x381952100e501, color 0x630d2e1498203], branch [color 0x51b91b312a180, color
  0x3a51501009d01, color 0x610a962c98203], branch [color 0x52191a4933980, color 0x5b991b312ba00, color
  0x600d2e1498203], branch [], branch [], branch [], branch [], branch []], branch [skip 15, skip 15, skip 15,
  skip 15, skip 15, branch [color 0x5902962c98203, color 0x3b2150100e501, color 0x6102962c98203], branch [color
  0x2582962298583, color 0x2d852e1498203, color 0x65852e1498203], branch [], branch [], branch [], branch [],
  branch []], branch [skip 15, skip 15, skip 15, skip 15, skip 15, skip 15, branch [color 0x2062962298583,
  color 0x52091a312b980, color 0xa401598b2605], branch [], branch [], branch [], branch [], branch []], skip
  15, skip 15, skip 15, skip 15, branch [skip 15, skip 15, skip 15, skip 15, branch [color 0x204a962298583,
  color 0x53411a2133980, color 0x5bc11b312ba00], branch [], branch [], branch [], branch [], branch []], skip
  15, skip 15, skip 15, skip 15, skip 15, branch [branch [], branch [], branch [], branch [], skip 15], branch
  [], branch [], branch [], branch [], branch [], skip 15, skip 15]

private def part42_648_1 (α : Type) (skip color : Nat → α) (branch : List α → α) : α :=
  branch [branch [branch [color 0x4de2291618583, skip 15, color 0x2cb99a312b800, color 0x195b612d8203, color
  0x15e2291498583, skip 15, skip 15], branch [color 0x58399a312b800, color 0x20399a312b800, color
  0x3219b312a000, color 0x28399a312b800, skip 383, color 0x30399a312b800, color 0x532d849d0a105, color
  0x48219b312a000], branch [skip 15, color 0x1dba9a312b800, color 0x25b99a4933800, color 0x25b99a312b800, color
  0x55b99a315b800, color 0x3c219b315a000, color 0x55b99a4933800], branch [skip 15, color 0x20b99a312b800, skip
  383, color 0x28b99a312b800, color 0x38a19b312a000, color 0x48b99a312b800], skip 15, branch [skip 15, skip 15,
  color 0x34399a2133800, skip 383, color 0x5a399a312b800, color 0x52399a315b800, color 0x4a399a4133800], skip
  15, skip 15, skip 15, branch [skip 383, color 0x22b99a312b800, color 0x53a19b295a000, skip 15], skip 383,
  branch [], branch [], branch [], skip 15, skip 15], branch [branch [color 0x62312c1498203, color
  0x23419a312b800, color 0xa312e1498203, color 0x2a612e1498203, skip 383, color 0x1265ae1498203, color
  0xcab11d300909, color 0x4db82c84d3d82], branch [skip 15, color 0x34612e1498203, color 0x2e31142498583, skip
  383, color 0x631341298203, color 0x3dc19b312a000, color 0x483b2c84d3d82], branch [skip 15, color
  0x5e10895483209, skip 383, color 0x18612e1498203, color 0x38419a312b800, color 0x49b82c80d3d82], skip 15,
  branch [skip 15, skip 15, color 0x39c2a33129800, skip 383, skip 383, color 0x4e1162298303, color
  0x4a382c84d3d82], skip 15, skip 15, skip 15, branch [skip 383, skip 383, color 0x2e12e1498203, skip 15], skip
  383, skip 383, branch [], branch [], skip 15, skip 15], branch [branch [color 0xb19a312b800, color
  0x40b19a312b800, color 0x59abd13901c04, color 0x10b19a312b800, color 0x28c99b312a000, skip 383, color
  0x51abd13b01c04, color 0x29dd149d0a605, color 0x50c99b312a000], branch [color 0xa612d9498203, skip 15, color
  0x5ce1259298203, color 0x2995a612d8203, color 0x2b499a312b800, skip 383, skip 383, skip 383], branch [skip
  15, color 0x11ca9a312b800, color 0x39ca9b312a000, skip 383, skip 383, skip 399, color 0x51499b33aa000],
  branch [skip 15, skip 15, color 0x20319a312b800, skip 383, skip 383, skip 383], skip 15, skip 15, branch
  [skip 15, skip 15, color 0x34499b212b800, skip 383, skip 383, skip 383], skip 15, skip 15, skip 15, branch
  [skip 383, skip 383, skip 15], skip 383, skip 383, skip 383, skip 15, skip 15], branch [branch [color
  0x45899a315b800, color 0x13899b312a000, color 0x15899a4933800, color 0x1b8a9b312a000, skip 383, skip 383,
  color 0x3c099b315a000, color 0x4b899b315a000], branch [color 0x28099a315b800, color 0x30099a4933800, color
  0x180a9a312b800, skip 383, skip 383, color 0x38099a315b800, color 0x50099a4933800], branch [color
  0x42612e1498203, color 0xc99b312a000, color 0x30c99a492b800, skip 383, skip 383, color 0xdcd1498b2605, color
  0x50c99b312a000], branch [color 0x4099a4933800, color 0x1c0a9a312b800, color 0x3c099a2933800, skip 383, skip
  383, color 0x34099a315b800, color 0x50c99a4133800], branch [color 0x1099b312a000, color 0x3289b24993800,
  color 0x2b099b492a000, skip 383, skip 383, color 0x32899b315a000, color 0x4b099b412a000], branch [color
  0x4099b315a000, color 0x32099a495b800, color 0x1c0a9b312a000, skip 383, skip 383, skip 383, color
  0x4c099b315a000], branch [skip 383, skip 383, color 0x30099b315a000, skip 399], branch [skip 383, skip 383,
  color 0x35099a4933800, skip 399], branch [skip 383, skip 383, color 0x318a9b312a000, skip 399], branch [skip
  383, skip 383, skip 383, color 0x4b899b295a000], skip 383, skip 383, skip 383, branch [], branch [], branch
  []], branch [branch [color 0x29b21e315b800, color 0x131e231db800, color 0x50a12e1498203, skip 383, skip 383,
  skip 399, color 0x4d319a315b800], branch [skip 15, color 0x14319a312b800, color 0x2e25ac1498203, color
  0x1db29a312b800, skip 383, skip 383, skip 383], branch [skip 15, color 0x2e212e1498203, color
  0x2a61122298583, skip 383, skip 383, skip 383], skip 15, branch [color 0x43d82cb4d3d82, color 0x1319a312b800,
  color 0x3ab19a315b800, skip 383, skip 383, skip 383], branch [color 0x2ca5ae1618203, color 0x2319a315b800,
  color 0x1a329a312b800, skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383, skip 383], branch
  [skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383],
  skip 383, skip 383, skip 383, skip 383, skip 383], branch [branch [skip 15, color 0x39019b33aa000, color
  0x31829a492b800, skip 383, skip 383, skip 399, color 0x4d019b312a000], branch [skip 15, skip 15, color
  0x2e412c1498203, color 0x15819a312b800, skip 383, skip 383, skip 383], branch [skip 15, color
  0x5884149d32605, color 0x38319b312a000, skip 383, skip 383, skip 383], skip 15, skip 15, branch [color
  0x2cc12e1618203, color 0x3c019b312a000, color 0x32019a492b800, skip 383, skip 383, skip 383], branch [skip
  383, skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip
  383], branch [skip 383, skip 383, skip 383], skip 383, skip 383, skip 383, skip 383, skip 383], branch [skip
  15, skip 15, branch [skip 383, skip 383, skip 383, skip 399], branch [skip 383, skip 383, skip 383, skip
  399], branch [skip 383, skip 383, skip 383, skip 399], branch [skip 383, skip 383, skip 383, skip 399], skip
  383, skip 383, skip 383, skip 383, skip 399, branch []], branch [skip 15, skip 15, skip 15, skip 15, branch
  [skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383],
  skip 383, skip 383, skip 383, skip 383, skip 383], branch [skip 15, skip 15, skip 15, skip 15, branch [skip
  383, skip 383, skip 383], branch [skip 383, skip 383, skip 383], skip 383, skip 383, skip 383, skip 383, skip
  383], branch [skip 15, skip 15, skip 15, skip 15, skip 15, branch [skip 383, skip 383, skip 383], skip 383,
  skip 383, skip 383, skip 383, skip 383], skip 15, skip 15, skip 15, branch [skip 15, skip 15, skip 15, skip
  15, branch [skip 383, skip 383, skip 383], skip 383, skip 383, skip 383, skip 383, skip 383], skip 15, skip
  15, skip 15, skip 15, skip 15, branch [skip 383, skip 383, skip 383, skip 383, skip 15], skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 15, skip 15]

private def part42_648_2 (α : Type) (skip color : Nat → α) (branch : List α → α) : α :=
  branch [branch [branch [color 0x5b399a312b800, color 0x23399a312b800, color 0x4489d13b04c04, color
  0x2b399a312b800, skip 383, color 0x35399b312a000, color 0x2480e21298583, color 0x4d319a312b800], branch [skip
  15, color 0x15b99a312b800, color 0x35b99b492a000, color 0x55b99a312b800, color 0x2db99b312a000, color
  0x2600ac1498583, color 0x4db99b312a000], branch [skip 15, color 0x20319a312b800, skip 383, color
  0x28319a312b800, color 0x6480ae1618203, color 0x48399a312b800], skip 15, branch [skip 15, skip 15, color
  0x34399b212b800, skip 383, color 0x52399a312b800, color 0x2c399b312a000, color 0x4c399b312a000], skip 15,
  skip 15, skip 15, branch [skip 383, color 0x52b99a312b800, color 0x52b99b312a000, skip 15], skip 383, branch
  [], branch [], branch [], skip 15, skip 15], branch [branch [color 0xb19a312b800, color 0x40b19a312b800,
  color 0x40b19c312a000, color 0x10b19a312b800, color 0x28c99b312a000, color 0x50b19a312b800, color
  0x3829d13b04c04, color 0x2490ae1098583, color 0x50c99b312a000], branch [color 0x5610a59298203, skip 15, color
  0x5c90a59298203, color 0x5b499a312b800, color 0x4db82cbb56582, color 0x1260ad9498203, color 0x1bd088148dd01,
  color 0x4de02c84d3d82], branch [skip 15, color 0x11ca1a312b800, color 0x39cb1b312a000, color 0xd142d9498203,
  color 0x510ae1498203, color 0x6510ae1498203, color 0x51499b33aa000], branch [skip 15, skip 15, color
  0x5e10ad9498203, color 0x1810ad9498203, color 0x6010ad9498203, color 0x49e02c80d3d82], skip 15, skip 15,
  branch [skip 15, skip 15, color 0x653088130dd01, color 0x1d5888130e501, color 0x3d5888100e501, color
  0xd3608130dd01], skip 15, skip 15, skip 15, branch [color 0x52ca1a312b980, color 0x3db650100dd01, skip 15],
  branch [], branch [], branch [], skip 15, skip 15], branch [branch [color 0xc119b33da000, color
  0x13899b312a000, color 0x15899a4933800, color 0x1b8b1b312a000, color 0x1d8a1a315b800, color 0x59099b33aa000,
  color 0x3c099b315a000, color 0x53899c4932000], branch [color 0x28099b315a000, color 0x30099a4933800, color
  0x180a1a312b800, skip 383, color 0x20099b312a000, color 0x38099b315a000, color 0x50099a4933800], branch
  [color 0x40b19a312b800, color 0x919b33aa000, color 0x309a324929800, skip 383, color 0x50b19a312b800, color
  0x38c19b312a000, color 0x48b19c312a000], branch [color 0x9a324931800, color 0x18b21a312b800, color
  0x389a322931800, skip 383, color 0x20b19a312b800, color 0x34099a315b800, color 0x489a324131800], branch
  [color 0x1099b312a000, color 0x3289b24993800, color 0x2b099b492a000, skip 383, color 0x1a8a1a315b800, color
  0x32899b315a000, color 0x4b099b412a000], branch [color 0x4099c4932000, color 0x32099a495b000, color
  0x1c0b1b312a000, skip 383, color 0x52099b315a000, color 0x5c099b312a000, color 0x498b344131800], branch
  [color 0x50099a4933800, color 0x58099b312a000, color 0x30099c4932000, color 0x480b343931800], branch [skip
  383, color 0x25099b312a000, color 0x35099a4933800, color 0x4d0a323931800], branch [skip 383, color
  0x518a1a312b800, color 0x150c2e1498203, color 0x4b09bb192a000], branch [skip 383, color 0x53899a2933800,
  color 0x5a899b312a000, color 0x4b899c2932000], skip 383, branch [], branch [], branch [], branch [], branch
  []], branch [branch [color 0x29b21a315b800, color 0x4b19a315b800, color 0x1cb21a312b800, skip 383, color
  0x59d21b3123800, color 0x39b21a315b800, color 0x54b19a315b800], branch [skip 15, color 0xe4a122298583, color
  0x5bb19a315c000, color 0x12a0962c98203, color 0x5bd19b312c200, color 0x1a3888128e501, color 0x2a0962c98203],
  branch [skip 15, color 0x58b19a312b800, color 0xe25ae1498203, skip 383, color 0x19388a148e501, color
  0x4c582c8353d82], skip 15, branch [color 0x5ab19a315b800, color 0x350db814e0d01, color 0x4bb05ab3d6582, skip
  383, color 0x20bdd214e0d01, color 0xd3d8a148e501], branch [color 0x5a319a315b800, color 0x2dc8a61298203,
  color 0x350db614a0d01, skip 383, color 0x5a519b312ba00, color 0xb3d8a148e501], branch [skip 383, color
  0x25b19a312b800, color 0x35d19a4933800, color 0x4b52323931800], branch [color 0x5d319e312ba00, color
  0x203dd2148bd01, color 0x18388a148bd01], branch [skip 383, color 0x233dd614a0d01, color 0x1b0dd614a0d01],
  branch [skip 383, color 0x5ad19b312ba00, color 0x1db88a148e501], skip 383, branch [], branch [], branch [],
  branch []], branch [branch [skip 15, color 0x3c819b312a000, color 0x34819a492b000, skip 383, color
  0x51821a312b800, color 0x39831b312a000, color 0x54819b312a000], branch [skip 15, skip 15, color
  0x5b819b312a000, color 0x5035d21298d01, color 0x55b21a312b980, color 0x3a5088128e501, color 0x483e5a84d3d82],
  branch [skip 15, color 0x58319a312b800, color 0x986159d32085, skip 383, color 0x6010ae1498203, color
  0x49b85a80d3d82], skip 15, skip 15, branch [color 0x5c019b312a000, color 0x2490ae1618203, color
  0x45e1923b04c04, skip 383, color 0x54321a312b980, color 0x4a385a84d3d82], branch [skip 383, color
  0x1d821a312b800, color 0x35819b312a000, color 0x4d819b312a000], branch [color 0x5d321a312b980, color
  0x1260ae1498203, color 0x2010ae149a583], branch [skip 383, color 0x350e059d32085, color 0x44b85aa483d82],
  branch [skip 383, color 0x52b21a312b980, color 0x43385abc85582], skip 383, branch [], branch [], branch [],
  branch []], branch [skip 15, skip 15, branch [color 0x50499a4933800, color 0x58499b312a000, color
  0x50499b315a000, color 0x38499b315a000], branch [skip 383, color 0x25499a312b800, color 0x53499a495b000,
  color 0x4d1a1a3934000], branch [skip 383, color 0x51ca1a312b800, color 0x29cb1b312a000, color
  0x3b20d090a6501], branch [skip 383, color 0x5249b1c932000, color 0x5bc99b312a000, color 0x3d499b315a000],
  skip 383, branch [], branch [], branch [], branch [], branch []], branch [skip 15, skip 15, skip 15, skip 15,
  branch [color 0x5d3999492b200, color 0x382dd2100e501, color 0x6328962c98203], branch [color 0x51da1a312b980,
  color 0x3b25d01020d01, color 0x6128962c98203], branch [color 0x535a1a4933980, color 0x5d399b312c200, color
  0x3b2088128e501], branch [], branch [], branch [], branch [], branch []], branch [skip 15, skip 15, skip 15,
  skip 15, branch [skip 383, color 0x1d00ae1498203, color 0x6500ae1498203], branch [skip 383, color
  0x2d80ae1498203, color 0x6580ae1498203], skip 383, branch [], branch [], branch [], branch []], branch [skip
  15, skip 15, skip 15, skip 15, skip 15, branch [skip 383, color 0x538a1a312b980, color 0x6020ae1498203], skip
  383, branch [], branch [], branch [], branch []], skip 15, skip 15, skip 15, branch [skip 15, skip 15, skip
  15, skip 15, branch [skip 383, color 0x53421a2133980, color 0x5bc19b312ba00], skip 383, branch [], branch [],
  branch [], branch []], skip 15, skip 15, skip 15, skip 15, skip 15, branch [skip 383, branch [], branch [],
  branch [], skip 15], skip 383, branch [], branch [], branch [], branch [], skip 15, skip 15]

private def part42_648_3 (α : Type) (skip color : Nat → α) (branch : List α → α) : α :=
  branch [branch [branch [color 0x15ba1b33aa000, color 0x45ba1b312a000, color 0x5b21bb12a000, color
  0x2dba1b312a000, skip 383, color 0x35ba1b312a000, color 0x25012e1498583, color 0x4db21bb12a000], branch [skip
  15, color 0xdba1b312a000, color 0x3db21bb12a000, skip 383, color 0x2dba1b312a000, color 0x64012e1498203,
  color 0x4dba1b312a000], branch [skip 15, color 0x39b21bb12a000, skip 383, color 0x29ba1b312a000, color
  0x60812e1498203, color 0x49ba1b312a000], skip 15, branch [skip 15, skip 15, color 0x343a1b212b800, skip 383,
  skip 383, color 0x2c3a1b312a000, color 0x4c3a1b312a000], skip 15, skip 15, skip 15, branch [skip 383, skip
  383, color 0x52ba1b312a000, skip 15], skip 383, skip 383, branch [], branch [], skip 15, skip 15], branch
  [branch [color 0x18b39a312b800, color 0xb21c312a000, color 0x20b39a312b800, color 0xb4a1c312a000, color
  0x28ca1b312a000, skip 383, color 0x382b513b01c04, color 0x82b513b01c04, color 0x50ca1b312a000], branch [color
  0x1db39a312b800, skip 15, color 0x525e08130e501, color 0x2d192e14d8203, color 0x5b650120e501, color
  0x392c513c01b04, color 0x25592e1498583, color 0x49e05a84d3d82], branch [skip 15, color 0x9cb9a312b800, color
  0x24b39a312b800, skip 383, color 0x29339a33ac000, color 0x1a0e5010b6501, color 0x514a1b33aa000], branch [skip
  15, skip 15, color 0x58e12d9498203, color 0x39de50100e501, color 0x20e12d9498603, color 0xe115ac98203], skip
  15, skip 15, branch [skip 15, skip 15, color 0x5c9e15ae10203, skip 383, color 0x3d0e301036501, color
  0xd3608130e501], skip 15, skip 15, skip 15, branch [skip 383, color 0x383650158e501, skip 15], skip 383,
  branch [], branch [], skip 15, skip 15], branch [branch [color 0x15652128cd01, color 0x514e0a130e501, color
  0x2d3123d0c901, color 0x30b85aba15582, skip 383, color 0x30d21b312a000, color 0x20c92e1498583, color
  0x48d21b312a000], branch [color 0x2563890b4d01, color 0x32565090b4d01, skip 383, color 0x29d39a312b800, color
  0x39d21b312a000, color 0x49d39a312b800], branch [skip 15, skip 15, color 0x605352128cd01, color
  0x3a5650100cd01, color 0x3452d13881c04, color 0x48393a84d1582], skip 15, branch [skip 15, skip 15, color
  0x5ac9162498583, skip 383, color 0x5c92e1498203, color 0x4a502c8493d82], skip 15, skip 15, skip 15, branch
  [skip 383, color 0x3dd352100cd01, skip 15], skip 383, branch [], branch [], skip 15, skip 15], branch [branch
  [color 0x38a1b315a000, color 0x138a1b312a000, color 0xdb39a4933800, color 0x358bb2192b800, skip 383, color
  0x590a1b33aa000, color 0x3c0a1b315a000, color 0x558b9a4933800], branch [color 0x298a1b315a000, color
  0x18b9a4933800, color 0x1b8a1b312a000, skip 383, color 0x598a1b312a000, color 0x398a1b315a000, color
  0x518b9a4933800], branch [color 0xc21b312a000, color 0x921b33aa000, color 0x38b21c312a000, skip 383, skip
  383, color 0x38c21b312a000, color 0x48b39a312b800], branch [color 0x300a1c4932000, color 0x180a1b312a000,
  color 0x380a1c2932000, skip 383, color 0x580a1b312a000, color 0x300a1b315a000, color 0x480a1c4132000], branch
  [color 0x10a1b312a000, color 0xac21b315a000, color 0x2b0a1b492a000, skip 383, skip 383, color
  0x328a1b315a000, color 0x4b0a1b412a000], branch [color 0x20b9a4933800, color 0xa1bb24931800, color
  0x320bb2192b800, skip 383, skip 383, color 0x5c0a1b312a000, color 0x4a0b9c4132000], branch [skip 383, color
  0x580a1b312a000, color 0x300b9a4933800, color 0x480a1c3932000], branch [skip 383, color 0x58b21c312a000,
  color 0x309bb24931800, color 0x489a343931800], branch [skip 383, skip 383, color 0x150d962c90203, color
  0x4b0a3b192a000], branch [skip 383, skip 383, color 0x5a8a1b312a000, color 0x4b8a1c2932000], skip 383, skip
  383, branch [], branch [], branch [], branch []], branch [branch [color 0x29db9a315b800, color
  0x1db9a4933800, color 0x1cdb9a312b800, skip 383, color 0x21db9a312b800, color 0x39da1b315a000, color
  0x51db9a4933800], branch [skip 15, color 0x505e0b128a501, color 0x315b9a4bb4000, color 0x205e53128a501, color
  0x503e52120e281, color 0x183e0b128a501, color 0x2d5962c98203], branch [skip 15, color 0x58ba1b312a000, color
  0x15b52120bd01, skip 383, color 0x193e0a120e501, color 0x4c185a84d3d82], skip 15, branch [color
  0x4b985ab4d3d82, color 0x4b985ab4d3d82, color 0x5e530a120e501, skip 383, color 0x53985ab4d3d82, color
  0x4b9ddab4d3802], branch [color 0x325b9a4933800, color 0x35e0a120bd01, color 0x255e0b130a501, skip 383, color
  0x2d3e0b130a501, color 0xb3e0a120e501], branch [skip 383, color 0x29d1162298583, color 0x359bb24933800, color
  0x4d9a3b315a000], branch [color 0x505b3e150a281, color 0x605b52120bd01, color 0x3415513b29c04], branch [skip
  383, color 0x623b52120e501, color 0x25012e149a583], branch [skip 383, color 0x55bb52120e281, color
  0x1dbb0a120e501], skip 383, branch [], branch [], branch [], branch []], branch [branch [skip 15, color
  0x4b39a312b800, color 0x9839a312b800, skip 383, skip 383, color 0x3a1e5090b6501, color 0x54839a312b800],
  branch [skip 15, skip 15, color 0x5b821b312a000, color 0x2a1b50128e501, skip 383, color 0x3a1e08128e501,
  color 0x2e1162c18203], branch [skip 15, color 0x59839a312b800, color 0x53652118bd01, skip 383, color
  0x1d0e5211b6501, color 0x4db85a84d3d82], skip 15, skip 15, branch [color 0x5a039a312b800, color
  0x51b0a130bd01, color 0x2d1b0a130e501, skip 383, skip 383, color 0xd1b0a130e501], branch [skip 383, skip 383,
  color 0x35839a312b800, color 0x4d821b312a000], branch [skip 383, color 0x10e5ae1498203, color
  0x3462d33b01404], branch [skip 383, color 0x1d385a8cd3d82, color 0x45385a8cd3d82], branch [skip 383, skip
  383, color 0x6295ae1498203], skip 383, skip 383, branch [], branch [], branch []], branch [skip 15, skip 15,
  branch [skip 383, color 0x204b9a312b800, color 0x504b9a4933800, color 0x4813ba31dc000], branch [skip 383,
  color 0x209b9a312b800, color 0x509b9a4933800, color 0x489b9a3934000], branch [skip 383, skip 383, color
  0x2b4bb2192b800, color 0x1b265090a6501], branch [skip 383, skip 383, color 0x5a4b9a312b800, color
  0x3d4a1b315a000], skip 383, skip 383, branch [], branch [], branch [], branch []], branch [skip 15, skip 15,
  skip 15, skip 15, branch [color 0x58939b33ac200, color 0x3aa350100e501, color 0x622d962c98203], branch [skip
  383, color 0x3a2b50100e501, color 0x652d962c90203], branch [skip 383, color 0x5a139b33ac200, color
  0x1e2308128e501], skip 383, branch [], branch [], branch [], branch []], branch [skip 15, skip 15, skip 15,
  skip 15, branch [skip 383, color 0x3a1b52100e501, color 0x650d962c90203], branch [skip 383, color
  0x5a1b9b312ba00, color 0x600dae1498203], skip 383, branch [], branch [], branch [], branch []], branch [skip
  15, skip 15, skip 15, skip 15, skip 15, branch [skip 383, skip 383, color 0xa429598b2105], skip 383, skip
  383, branch [], branch [], branch []], skip 15, skip 15, skip 15, branch [skip 15, skip 15, skip 15, skip 15,
  branch [skip 383, skip 383, color 0x5d239b312ba00], skip 383, skip 383, branch [], branch [], branch []],
  skip 15, skip 15, skip 15, skip 15, skip 15, branch [skip 383, skip 383, branch [], branch [], skip 15], skip
  383, skip 383, branch [], branch [], branch [], skip 15, skip 15]

private def part42_648_4 (α : Type) (skip color : Nat → α) (branch : List α → α) : α :=
  branch [branch [branch [color 0x58ba1b312b800, color 0x20b41a312b800, color 0xb49a312b800, color
  0x28b49a312b800, skip 383, color 0x30ba1b312b800, color 0x2cb5949d08605, color 0x50b49a312b800], branch
  [color 0x1bc9a312b800, color 0x21b49a312b800, skip 383, skip 383, skip 399, color 0x51bc9a312b800], branch
  [skip 15, skip 15, color 0x25b49a312b800, skip 383, skip 383, skip 383], skip 15, branch [skip 15, skip 15,
  color 0x3a341a312b800, skip 383, skip 383, skip 383], skip 15, skip 15, skip 15, branch [skip 383, skip 383,
  skip 15], skip 383, skip 383, skip 383, skip 15, skip 15], branch [branch [color 0x60b5ac1498203, color
  0x18c2433129800, color 0x2d1123d06101, color 0x30b85aba54482, skip 383, color 0x10e5ae1498203, color
  0xa2d91d300909, color 0x48b83a824c582], branch [color 0xd32ae1498203, color 0x5d62ae1498203, skip 383, color
  0x565ae1498203, color 0x39c21b312b800, color 0x4e382c04d3d82], branch [skip 15, skip 15, color
  0x320150128e501, color 0x385152128e001, color 0x342cd13881c04, color 0x483c2c84d3d82], skip 15, branch [skip
  15, skip 15, color 0x2ce592de18203, skip 383, color 0x4e592a298303, color 0x4a382c04d3d82], skip 15, skip 15,
  skip 15, branch [skip 383, color 0x2e5ae1498203, skip 15], skip 383, branch [], branch [], skip 15, skip 15],
  branch [branch [color 0x10b21c342b800, color 0x58b41a312b800, color 0x21341a342b800, color 0x2895ae1498203,
  color 0x294a1b342b800, skip 383, skip 383, skip 383], branch [color 0x18b21cb12b800, skip 15, color
  0x52d908130e501, color 0x58b49a312b800, color 0x2b150158e501, color 0x161d92a2e0583, color 0x31acd13b01c04,
  color 0x4be02c04d3d82], branch [skip 15, color 0x2d15ae1498203, color 0x39ca1b312b800, skip 383, skip 383,
  skip 383], branch [skip 15, skip 15, color 0x5892ad9498203, skip 383, skip 399, color 0x4b602c04d3d82], skip
  15, skip 15, branch [skip 15, skip 15, color 0x5ce295ae18203, skip 383, skip 383], skip 15, skip 15, skip 15,
  branch [skip 383, skip 15], skip 383, skip 383, skip 15, skip 15], branch [branch [color 0x298a1b315b800,
  color 0x10c9a4c33800, color 0x318cb2192b800, skip 383, skip 383, color 0x398a1b315b800, color
  0x518c9a4933800], branch [color 0x5c0a1b315b800, color 0x15c21b312b800, color 0x4a3150128e501, color
  0x1db21c312b800, skip 383, skip 383, skip 383], branch [color 0x58c21b312b800, color 0x2a0dae1498203, color
  0x262d962898203, skip 383, skip 383, skip 383], branch [color 0x18c324931800, color 0x318c324929800, color
  0x398c322931800, skip 383, skip 383, skip 383, color 0x498c324131800], branch [color 0x43882c3253d82, color
  0x1341a312b800, color 0x3a9c324931800, skip 383, skip 383, skip 383], branch [color 0x4d8a962c98203, color
  0x194324bb1800, color 0x1a341a312b800, skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383,
  skip 383], branch [skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383], branch [skip 383,
  skip 383, skip 383], skip 383, skip 383, skip 383, skip 383, skip 383], branch [branch [color
  0x298c1a315b800, color 0x18c9a4933800, color 0x318cb2192b800, skip 383, skip 383, color 0x398c1a315b800,
  color 0x518c9a4933800], branch [skip 15, color 0x525908128e501, color 0x358c9a4933800, color 0x325950128e501,
  skip 383, color 0x1a5908128e501, color 0x62d92ac98203], branch [skip 15, color 0x58ca1b312b800, color
  0xa62ae1498203, skip 383, color 0xdd61598b0605, color 0x4c382c04d3d82], skip 15, branch [color
  0x5a8c1a315b800, color 0x1bd02c34d3d82, color 0x4bd05ab3d4582, skip 383, color 0x1bd02c34d3d82, color
  0x4bd02c34d3802], branch [color 0x320c1a4933800, color 0xde2ae1498203, color 0x25290a130e501, skip 383, skip
  383, color 0x4ad92ae18203], branch [skip 383, skip 383, color 0x358c9a4933800, skip 399], branch [skip 383,
  color 0x3c1cb13d09b04, skip 399], branch [skip 383, color 0x1562ae1498203, skip 399], branch [skip 383, skip
  383, color 0x22e5ae1498583], skip 383, skip 383, branch [], branch [], branch []], branch [branch [skip 15,
  color 0x4a3150909e501, color 0x1b49a312b800, skip 383, skip 383, skip 383], branch [skip 15, color
  0x59849a312b800, color 0x992ae1498203, skip 383, skip 399, color 0x4b382c04d3d82], branch [skip 15, skip 15,
  color 0x5b849b312a000, color 0x2e15c29298203, skip 383, skip 383], skip 15, skip 15, branch [color
  0x5a041a312b800, color 0x4de2962c98203, color 0x351e083b09501, skip 383, skip 383], branch [skip 383, skip
  383, skip 383], branch [skip 383, skip 383, skip 383], branch [skip 383, skip 383], branch [skip 383, skip
  383], skip 383, skip 383, skip 383, skip 383], branch [skip 15, skip 15, branch [skip 383, skip 383, skip
  383, skip 383], branch [skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383], branch [skip
  383, skip 383, skip 383], skip 383, skip 383, skip 383, skip 383, skip 383], branch [skip 15, skip 15, skip
  15, branch [skip 383, skip 383, skip 399], branch [skip 383, skip 383, skip 399], branch [skip 383, skip 383,
  skip 399], skip 383, skip 383, skip 383, skip 399, branch []], branch [skip 15, skip 15, skip 15, skip 15,
  skip 15, branch [skip 383, skip 383], branch [skip 383, skip 383], skip 383, skip 383, skip 383, skip 383],
  branch [skip 15, skip 15, skip 15, skip 15, skip 15, branch [skip 383, skip 383], skip 383, skip 383, skip
  383, skip 383], skip 15, skip 15, skip 15, branch [skip 15, skip 15, skip 15, skip 15, branch [skip 383, skip
  383], skip 383, skip 383, skip 383, skip 383], skip 15, skip 15, skip 15, skip 15, skip 15, branch [skip 383,
  skip 383, skip 383, skip 15], skip 383, skip 383, skip 383, skip 383, skip 15, skip 15]

private def part42_648_5 (α : Type) (skip color : Nat → α) (branch : List α → α) : α :=
  branch [branch [branch [color 0x10b1c33aa000, color 0x410b1a342b800, color 0x390c9b33aa000, color
  0x310c994baa000, skip 383, skip 383, color 0x390b1c33aa000, color 0x510c9b33aa000], branch [color
  0x598b1c312a000, color 0x41931a342b800, color 0x2b092e1498203, color 0x11b49a312b800, skip 383, skip 383,
  skip 383], branch [color 0x580b1a312b800, color 0x40131a342b800, color 0x2e092d9498203, color
  0x38149b33aa000, skip 383, skip 383, skip 383], branch [color 0xdc49b312a000, color 0x158b1a312b800, color
  0x2d8c9b312a000, skip 383, skip 383, skip 383, color 0x458c9b312a000], branch [color 0x4d2b08050d901, color
  0x10431a312b800, color 0x28149b33aa000, skip 383, skip 383, skip 383], branch [color 0x2c492d9098203, color
  0x500a5a8a53d82, color 0x2c131a342b800, skip 383, skip 383, skip 383], branch [color 0x4d1308130e501, color
  0x3c149b33aa000, color 0x12431a312b800, skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383,
  skip 383], branch [skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383], branch [skip 383,
  skip 383, skip 383], skip 383, skip 383, skip 383, skip 383, skip 383], branch [branch [color
  0x24e11e1298203, color 0x410b4a31ab800, color 0x390c9b33aa000, color 0x148b1a312b800, skip 383, skip 383,
  color 0xa9bd13b01c04, color 0x510c9b33aa000], branch [skip 15, color 0x48e12d9498203, color 0x598c9b312a000,
  color 0x30e12d9498203, skip 383, color 0x20e12e1498583, color 0x4dbe5a84d3d82], branch [skip 15, color
  0x24e12e1059a03, color 0x580b1a312b800, color 0x2c1bd13b01c04, skip 383, color 0x341ad13b01c04, color
  0x49be5a80d3d82], skip 15, branch [color 0x580c9b312a000, color 0x483a5aa4d3d82, color 0x52b0a1588501, skip
  383, color 0x23ad0a1508601, color 0x2291e1498203], branch [color 0x5c0b1a312b800, color 0x503a5a8cd3d82,
  color 0x1ab08158e501, skip 383, color 0x14e1ad94e0203, color 0x4e3a5a84d3d82], branch [color 0x5c0c9b312a000,
  color 0x2d5b08130dd01, color 0x52b0a130e501, skip 383, skip 383, color 0xd2b08130e501], branch [skip 383,
  skip 383, color 0x358c9b312a000, skip 399], branch [skip 383, color 0x529bd13b01c04, skip 399], branch [skip
  383, color 0x1361ad94e0203, skip 399], branch [skip 383, skip 383, color 0x382b08158e501], skip 383, skip
  383, branch [], branch [], branch []], branch [branch [skip 15, color 0x41db1a312b800, color 0x485b52120e501,
  color 0x11db1a312b800, skip 383, skip 383, skip 383], branch [skip 15, color 0x48d12d9498203, color
  0x59bc9b312a000, color 0x30d12d9498203, skip 383, skip 399, color 0xd12e1498203], branch [skip 15, skip 15,
  color 0x583c9b312a000, color 0x2e512d9498203, skip 383, skip 383], skip 15, skip 15, branch [color
  0x32dc9a4933800, color 0x2cd12d9498203, color 0x1d308120dd01, skip 383, skip 383], branch [color
  0x5c3c9b312a000, color 0x155b08320e501, color 0x3558a120e501, skip 383, skip 383], branch [skip 383, skip
  383, skip 383], branch [skip 383, skip 383, skip 383], branch [skip 383, skip 383], branch [skip 383, skip
  383], skip 383, skip 383, skip 383, skip 383], branch [branch [skip 15, skip 15, color 0x2d61259298203, color
  0x39b4e23129800, skip 383, skip 383, skip 383], branch [skip 15, skip 15, color 0x5934e231ab800, color
  0x20e1259298203, skip 383, skip 399, color 0x4b5e2c84d3d82], branch [skip 15, skip 15, color 0x59b49a312b800,
  color 0x28e1259298203, skip 383, skip 383], skip 15, skip 15, skip 15, branch [color 0x5a349a312b800, color
  0x2dc9259298203, color 0x514a5a8b53d82, skip 383, skip 383], branch [skip 383, skip 383, skip 383], branch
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

private def part42_648_6 (α : Type) (skip color : Nat → α) (branch : List α → α) : α :=
  branch [branch [branch [color 0x30109c4bb2000, color 0x3018b24959800, color 0x3018c3192a000, skip 383, skip
  383, skip 383, color 0x48189c4132000], branch [color 0x931a4c33800, color 0x3c18b20931800, color
  0x141a962898203, skip 383, skip 383, skip 383, color 0x48d31c4132000], branch [color 0x2909331da000, color
  0x3a989b315a000, color 0x23b0dab253d82, skip 383, skip 383, skip 383, color 0x4b509b412a000], branch [skip
  383, skip 383, skip 383, color 0x48109c3c32000], branch [skip 383, skip 383, skip 383, color
  0x48d1b43931800], branch [skip 383, skip 383, skip 383, color 0x4b509c395a000], branch [skip 383, skip 383,
  skip 383, color 0x3b50c3192a000], skip 383, skip 383, skip 383, skip 383, branch [], branch []], branch
  [branch [color 0x3d909c4bb2000, color 0x15c09a4933800, color 0x35b8c3192a000, skip 383, skip 383, skip 383,
  color 0x4db89c4132000], branch [color 0x482108128e501, color 0x1039b24931800, color 0x18411b33aa000, skip
  383, skip 383, skip 383], branch [color 0x49810a128e501, color 0x3c59320bb1800, color 0x3459321c2b800, skip
  383, skip 383, skip 383], branch [color 0x4d2108128e501, color 0x395c1b312a000, color 0x12c31a315b800, skip
  383, skip 383, skip 383], branch [skip 383, skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip
  383], branch [skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383], skip 383, skip 383, skip
  383, skip 383, skip 383], branch [branch [color 0x5989c4932000, color 0x31b8b24959800, color 0x1db89b312a000,
  skip 383, skip 383, skip 383, color 0x4d989c4132000], branch [color 0x4c0a962c98203, color 0x41b1a4933800,
  color 0x1c3b1a312c000, skip 383, skip 383, skip 383], branch [color 0x43d8dab253d82, color 0x11c1b312a000,
  color 0x32c1b24b91800, skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383, skip 383], branch
  [skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383],
  skip 383, skip 383, skip 383, skip 383, skip 383], branch [branch [color 0x35809a4933800, color
  0x3980b24931800, color 0x3580b2192b800, skip 383, skip 383, skip 383, color 0x4d809c4132000], branch [color
  0x2a489e1298203, color 0x31814249b3800, color 0x318432492b800, skip 383, skip 383, skip 383], branch [color
  0x439a5ab0d3d82, color 0x1431a312b800, color 0x3a841b315a000, skip 383, skip 383, skip 383], branch [skip
  383, skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip
  383], branch [skip 383, skip 383, skip 383], skip 383, skip 383, skip 383, skip 383, skip 383], branch
  [branch [color 0x5891b33aa000, color 0x3d8c1b312a000, color 0x358c1a492b800, skip 383, skip 383, skip 383,
  color 0x4d8c1b312a000], branch [color 0x4d128a050e101, color 0x305288390e501, color 0x2040daca53d82, skip
  383, skip 383, skip 383], branch [color 0x4c62962898203, color 0x31d288390e501, color 0x5040da8a53d82, skip
  383, skip 383, skip 383], branch [skip 383, skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip
  383], branch [skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383], skip 383, skip 383, skip
  383, skip 383, skip 383], branch [branch [skip 383, skip 383, skip 383, skip 383], branch [skip 383, skip
  383, skip 383, skip 383], branch [skip 383, skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip
  383, skip 383], branch [skip 383, skip 383, skip 383, skip 383], skip 383, skip 383, skip 383, skip 383, skip
  383, branch []], branch [branch [skip 383, skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip
  383], branch [skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383], branch [skip 383, skip
  383, skip 383], skip 383, skip 383, skip 383, skip 383, skip 383], branch [branch [skip 383, skip 383, skip
  383, skip 383], branch [skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383], branch [skip
  383, skip 383, skip 383], branch [skip 383, skip 383, skip 383], skip 383, skip 383, skip 383, skip 383, skip
  383], branch [branch [skip 383, skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383], branch
  [skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383],
  skip 383, skip 383, skip 383, skip 383, skip 383], branch [branch [skip 383, skip 383, skip 383, skip 383],
  branch [skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383], branch [skip 383, skip 383,
  skip 383], branch [skip 383, skip 383, skip 383], skip 383, skip 383, skip 383, skip 383, skip 383], branch
  [skip 383, skip 383, skip 383, skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383, skip 383,
  skip 383], branch [skip 383, skip 383, skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383,
  skip 383, skip 383], branch [skip 383, skip 383, skip 383, skip 383, skip 383], branch [skip 383, skip 383,
  skip 383, skip 383, skip 383], skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383]

private def tree42_648 (α : Type) (skip color : Nat → α) (branch : List α → α) : α :=
  branch [(part42_648_0 α skip color branch), (part42_648_1 α skip color branch), (part42_648_2 α skip color
  branch), (part42_648_3 α skip color branch), (part42_648_4 α skip color branch), branch [branch [branch
  [color 0x40b9b312a000, color 0x458b1a312b800, color 0xdcb9b312a000, color 0x158b1a312b800, skip 383, skip
  383, color 0x3598d13881c04, color 0x4d8b9b312a000], branch [color 0x418b1a312b800, color 0x18b9b312a000,
  color 0x318b9a492b800, skip 383, skip 383, color 0x20e02e1498583, color 0x498b9b312a000], branch [color
  0x400b1a312b800, color 0x380b1a312c000, color 0x84b1a312b800, skip 383, skip 383, color 0x380b1a312b800,
  color 0x480b1a312b800], branch [color 0x2d9b0c9d0a605, color 0x4853daa49bd82, color 0x280b9b312a000, skip
  383, skip 383, color 0x300b9b312a000, color 0x42281e1498203], branch [color 0x40b1a312b800, color
  0xc4b1a312b800, color 0x2c0b1a312b800, skip 383, skip 383, color 0x340b9a312b800, color 0x4c0b1a312b800],
  branch [color 0x40b9b312a000, color 0xc4b9b312a000, color 0x320b9a492b800, skip 383, skip 383, skip 383,
  color 0x4c0b9b312a000], branch [skip 383, skip 383, color 0x300b9b312a000, skip 399], branch [skip 383, skip
  383, color 0x30cb9b312a000, skip 399], branch [skip 383, skip 383, color 0x350b9a312b800, skip 399], branch
  [skip 383, skip 383, skip 383, color 0x4a8b9b312a000], skip 383, skip 383, skip 383, branch [], branch [],
  branch []], branch [branch [color 0x9db1a312b800, color 0x15b9b33aa000, color 0x31db9a492b800, skip 383, skip
  383, skip 399, color 0x49db9b312a000], branch [skip 15, color 0x45bb1a312c000, color 0x485b56128a501, color
  0x15bb1a312c000, skip 383, skip 383, skip 383], branch [skip 15, color 0x58e3149d5a605, color
  0x385b1a312c000, skip 383, skip 383, skip 383], skip 15, branch [color 0xa95993b04c04, color 0x45b1a312b800,
  color 0x2c5b1a312b800, skip 383, skip 383, skip 383], branch [color 0x4d5b0e130a501, color 0x45b9b312a000,
  color 0x325b9a492b800, skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383, skip 383], branch
  [skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383],
  skip 383, skip 383, skip 383, skip 383, skip 383], branch [branch [skip 15, color 0x133e231ab800, color
  0x9b39a312b800, skip 383, skip 383, skip 399, color 0x4d339a312b800], branch [skip 15, skip 15, color
  0x253140623ab06, color 0x2a4b50128e501, skip 383, skip 383, skip 383], branch [skip 15, color
  0x1d3385d89b10d, color 0x1b39a312b800, skip 383, skip 383, skip 383], skip 15, skip 15, branch [color
  0x4d0b3214be501, color 0x2339a312b800, color 0x2d4b0a130e501, skip 383, skip 383, skip 383], branch [skip
  383, skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip
  383], branch [skip 383, skip 383, skip 383], skip 383, skip 383, skip 383, skip 383, skip 383], branch [skip
  15, skip 15, branch [skip 383, skip 383, skip 383, skip 399], branch [skip 383, skip 383, skip 383, skip
  399], branch [skip 383, skip 383, skip 383, skip 399], branch [skip 383, skip 383, skip 383, skip 399], skip
  383, skip 383, skip 383, skip 383, skip 399, branch []], branch [skip 15, skip 15, skip 15, skip 15, branch
  [skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383],
  skip 383, skip 383, skip 383, skip 383, skip 383], branch [skip 15, skip 15, skip 15, skip 15, branch [skip
  383, skip 383, skip 383], branch [skip 383, skip 383, skip 383], skip 383, skip 383, skip 383, skip 383, skip
  383], branch [skip 15, skip 15, skip 15, skip 15, skip 15, branch [skip 383, skip 383, skip 383], skip 383,
  skip 383, skip 383, skip 383, skip 383], skip 15, skip 15, skip 15, branch [skip 15, skip 15, skip 15, skip
  15, branch [skip 383, skip 383, skip 383], skip 383, skip 383, skip 383, skip 383, skip 383], skip 15, skip
  15, skip 15, skip 15, skip 15, branch [skip 383, skip 383, skip 383, skip 383, skip 15], skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 15, skip 15], branch [branch [branch [color 0x38c1b312a000, color
  0xd941b33aa000, color 0x2a1050128e501, color 0x4b512528e101, skip 383, skip 383, color 0x390c1b33aa000, color
  0x28b142c98203], branch [color 0x9b41a312b800, color 0x230e2e1498203, color 0x352c45d89b10d, skip 383, skip
  383, color 0x398c1b312a000, color 0x4d8bda824bd82], branch [color 0x180c43312a000, color 0x3228103d0e101,
  color 0x518bda8a53c82, skip 383, skip 383, color 0x380c1b312a000, color 0x49c3da80cbd82], branch [color
  0x18c43312a000, color 0x300c324929800, color 0x280c1b312a000, skip 383, skip 383, color 0x300c1b312a000,
  color 0x480c1b312a000], branch [color 0xb41a312b800, color 0xab41a315b800, color 0x3a8c1a4933800, skip 383,
  skip 383, color 0x328c1b315a000, color 0x4a8c1c4132000], branch [color 0x32d0a3d06101, color 0x398c433129800,
  color 0x320c1a492b800, skip 383, skip 383, skip 383, color 0x4a0bda84d3d82], branch [skip 383, skip 383,
  color 0x202d123d06101, color 0x480c1b312a000], branch [skip 383, skip 383, color 0x4d0bda8a4bd82, color
  0x489c3b3129800], branch [skip 383, skip 383, color 0x632c45d89b10d, color 0x4d0c1b312a000], branch [skip
  383, skip 383, skip 383, color 0x3a8c1b312a000], skip 383, skip 383, skip 383, branch [], branch [], branch
  []], branch [branch [color 0x9dc1a312b800, color 0x34d850120bd01, color 0x2c9c45d89b10d, skip 383, skip 383,
  color 0x39dc1b312a000, color 0x2d6162c98203], branch [skip 15, color 0x1d5808128a501, color 0x34d850128a501,
  color 0x52d850120e501, skip 383, color 0x3d5808128a501, color 0x2d3162c98203], branch [skip 15, color
  0x49d00c2064894, color 0x4649513b01c04, skip 383, color 0x20562e1498583, color 0x2056162c98583], skip 15,
  branch [color 0x30dc1a492b800, color 0xcd32e1498203, color 0x303cdab9e5582, skip 383, color 0x14d62e1498203,
  color 0x4e1bda84d3d82], branch [color 0x1cd62e1618203, color 0x355808120bd01, color 0x45c9123b01c04, skip
  383, skip 383, color 0x4d6162e18203], branch [skip 383, skip 383, color 0x11d62e1498203, color
  0x4d9c3b312a000], branch [skip 383, color 0x635850120bd01, color 0x20832e149a583], branch [skip 383, color
  0xa9c45dd1b10d, color 0x449bdaa4d3d82], branch [skip 383, skip 383, color 0x22d62e1498583], skip 383, skip
  383, branch [], branch [], branch []], branch [branch [skip 15, color 0xd63122298583, color 0x231dbd90bd18b,
  skip 383, skip 383, color 0x3ca91d300909, color 0x4e5bac8353d82], branch [skip 15, skip 15, color
  0x1a4850128e501, color 0x54dbba8b50482, skip 383, color 0x1a3808128e501, color 0x2e3122498583], branch [skip
  15, color 0x18a62e1498203, color 0xb262e1498203, skip 383, color 0x20ce621298583, color 0x4db3da84d3d82],
  skip 15, skip 15, branch [color 0x5a341a312b800, color 0xdcb261298203, color 0x524bda8b53c82, skip 383, skip
  383, color 0x4a5bac8353d82], branch [skip 383, skip 383, color 0x5893cb90a9c8a, color 0x4db41a312b800],
  branch [skip 383, color 0x233850148bd01, color 0x1b3808148bd01], branch [skip 383, color 0x1d4bda8b53c82,
  color 0x455bac8cd3d82], branch [skip 383, skip 383, color 0x539acab091b8a], skip 383, skip 383, branch [],
  branch [], branch []], branch [skip 15, skip 15, branch [skip 383, skip 383, color 0x3b2050100bd01, color
  0x384c1b312a000], branch [skip 383, skip 383, color 0x22e2e1498203, color 0x389c1b312a000], branch [skip 383,
  skip 383, color 0xacc45dd1b10d, color 0x3d4c1a312b800], branch [skip 383, skip 383, skip 383, color
  0x3d4c1b312a000], skip 383, skip 383, skip 383, branch [], branch [], branch []], branch [skip 15, skip 15,
  skip 15, skip 15, branch [skip 383, color 0x3a8552128e001, color 0x4503ac8cd3d82], branch [skip 383, color
  0x3d2050100e501, color 0x3c5ad26081304], branch [skip 383, skip 383, color 0x3b2008128e501], skip 383, skip
  383, branch [], branch [], branch []], branch [skip 15, skip 15, skip 15, skip 15, branch [skip 383, color
  0x4c01293b01c04, color 0x9291d480909], branch [skip 383, skip 383, color 0x200e2e1498583], skip 383, skip
  383, branch [], branch [], branch []], branch [skip 15, skip 15, skip 15, skip 15, skip 15, branch [skip 383,
  skip 383, color 0x5ca91d300909], skip 383, skip 383, branch [], branch [], branch []], skip 15, skip 15, skip
  15, branch [skip 15, skip 15, skip 15, skip 15, branch [skip 383, skip 383, skip 383], skip 383, skip 383,
  skip 383, branch [], branch []], skip 15, skip 15, skip 15, skip 15, skip 15, branch [skip 383, skip 383,
  skip 383, branch [], skip 15], skip 383, skip 383, skip 383, branch [], branch [], skip 15, skip 15],
  (part42_648_5 α skip color branch), branch [branch [branch [color 0x418cae1498203, color 0xd321498b5a85,
  color 0x52359498b2285, skip 383, skip 383, color 0x398d1b312a000, color 0x498d1b312a000], branch [color
  0x521488128d201, color 0x1c05513881c04, color 0x481552128cd01, color 0x23556128cd01, skip 383, skip 383, skip
  383], branch [color 0x2b21498b5a85, color 0x58b2149d35a85, color 0x4605513b01c04, skip 383, skip 383, skip
  383], branch [color 0x152c883d0e101, color 0x2832149d0da85, color 0x2a0cae1498583, skip 383, skip 383, skip
  383, color 0x458d1b312a000], branch [color 0x2c0c964a98203, color 0x242c962898203, color 0x2d8a149d0da85,
  skip 383, skip 383, skip 383], branch [color 0x228c964e18583, color 0x52c8a130bd01, color 0x2cb21498b5a85,
  skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383, skip 383], branch [skip 383, skip 383,
  skip 383], branch [skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383], skip 383, skip 383,
  skip 383, skip 383, skip 383], branch [branch [color 0x4564ae1498203, color 0x81a1498b2e05, color
  0x504a1498b2e05, skip 383, skip 383, color 0x398d1b312a000, color 0x498d1b312a000], branch [skip 15, color
  0x185d0a128cd01, color 0x305d52128cd01, color 0x25d56128cd01, skip 383, color 0x385d0a128cd01, color
  0x4853ba84d1582], branch [skip 15, color 0x35ca1498b2e05, color 0x461d513b01c04, skip 383, color
  0x2064ae1498583, color 0x5c52c5c89b10d], skip 15, branch [color 0x1c2c962c98203, color 0xd2c962c98203, color
  0x3053dabce5582, skip 383, color 0x21ad0a150ce01, color 0x4dbd2c84e3d82], branch [color 0x352c8a130e501,
  color 0xae4962498583, color 0x32d59598aa605, skip 383, skip 383, color 0x2e4964498203], branch [skip 383,
  skip 383, color 0x358d1b312a000, skip 399], branch [skip 383, color 0x232d38150ce01, skip 399], branch [skip
  383, color 0xb55959b0a605, skip 399], branch [skip 383, skip 383, color 0x22e4ae1498583], skip 383, skip 383,
  branch [], branch [], branch []], branch [branch [skip 15, color 0x58421498b2e05, color 0xdc21498b2e05, skip
  383, skip 383, skip 383], branch [skip 15, color 0x35421498b2e05, color 0x44bd513b01c04, skip 383, skip 399,
  color 0x2359598aa605], branch [skip 15, skip 15, color 0x184d52128cd01, color 0x3c4d516081c04, skip 383, skip
  383], skip 15, skip 15, branch [color 0x1da4ae1498203, color 0x2da4ae1498203, color 0x2de4922298583, skip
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
  skip 15, skip 15], (part42_648_6 α skip color branch), branch [branch [branch [color 0x38189b315a000, color
  0x30189a495b800, color 0x18489b312a000, skip 383, skip 383, skip 383, color 0x40189b315a000], branch [color
  0x4489a4933800, color 0x3c18b20931800, color 0x3448b2192b800, skip 383, skip 383, skip 383, color
  0x54489a4933800], branch [color 0x1489b312a000, color 0x3b189b492a000, color 0x32c8b24993800, skip 383, skip
  383, skip 383, color 0x53489b412a000], branch [skip 383, skip 383, skip 383, color 0x38109b33da000], branch
  [skip 383, skip 383, skip 383, color 0x4b989b315a000], branch [skip 383, skip 383, skip 383, color
  0x3d489a4933800], branch [skip 383, skip 383, skip 383, color 0x3b489b492a000], skip 383, skip 383, skip 383,
  skip 383, branch [], branch []], branch [skip 15, branch [color 0x30389dc932000, color 0x322e1e1498203, color
  0x35258e1288501, skip 383, skip 383, color 0xba58e1288501], branch [color 0x34589a4933800, color
  0x29858a128e501, color 0x14ae162c98203, skip 383, skip 383, color 0x4ae162c98203], branch [color
  0x59389b312a000, color 0x2d2588128e501, color 0x30ae162c98203, skip 383, skip 383, color 0xae162c98203],
  branch [skip 383, skip 383, skip 383, skip 399], branch [skip 383, skip 383, color 0x3aa588128e501], branch
  [skip 383, skip 383, color 0x3c59d260a9304], branch [skip 383, skip 383, color 0x3859d160a9b04], skip 383,
  skip 383, skip 383, branch [], branch []], branch [skip 15, branch [color 0x34189a4933800, color
  0x248e2e1498203, color 0x148a962c98203, skip 383, skip 383, color 0x48a962c98203], branch [color
  0x5b189b492a000, color 0x4bdd5ab4d3d82, color 0x4b5bdaa4d3d82, skip 383, skip 383, color 0x4bdd2cb4d3802],
  branch [skip 383, skip 383, skip 383, skip 399], branch [skip 383, skip 383, skip 399], branch [skip 383,
  skip 383, color 0xa951598b2605], branch [skip 383, skip 383, color 0x610a962c98203], skip 383, skip 383, skip
  383, branch [], branch []], branch [skip 15, branch [color 0x34009a4933800, color 0xa4e1e1298203, color
  0x581bdac8d3d82, skip 383, skip 383, color 0x24e1e1298203], branch [color 0x5a809a315b800, color
  0x4b9d5ab0d3d82, color 0x531bda8cd3d82, skip 383, skip 383, color 0x4b9d2cb0d3802], branch [skip 383, skip
  383, skip 383, skip 399], branch [skip 383, skip 383, skip 399], branch [skip 383, skip 383, skip 399],
  branch [skip 383, skip 383, color 0x6102962c98203], skip 383, skip 383, skip 383, branch [], branch []],
  branch [skip 15, branch [color 0x580c9b312a000, color 0xa629e1498203, color 0x4843daa4d3d82, skip 383, skip
  383, color 0x1a2962c98203], branch [color 0x5c0c9a312b800, color 0xce2962c98203, color 0x5043da8cd3d82, skip
  383, skip 383, color 0x4e43da84d3d82], branch [skip 383, skip 383, skip 383, skip 399], branch [skip 383,
  skip 383, skip 399], branch [skip 383, skip 383, skip 399], branch [skip 383, skip 383, skip 399], skip 383,
  skip 383, skip 383, branch [], branch []], skip 15, branch [branch [skip 383, skip 383, skip 383, color
  0x35809b315a000], branch [skip 383, skip 383, color 0x233a8a1508601], branch [skip 383, skip 383, color
  0xab5159b0a605], branch [skip 383, skip 383, color 0x15229e1498203], branch [skip 383, skip 383, skip 383],
  skip 383, skip 383, skip 383, branch [], branch []], branch [branch [skip 383, skip 383, skip 383, color
  0x35c09a4933800], branch [skip 383, skip 383, color 0x231a88150be01], branch [skip 383, skip 383, color
  0xc2d159b0a605], branch [skip 383, skip 383, color 0x154e2e1498203], branch [skip 383, skip 383, skip 383],
  skip 383, skip 383, skip 383, branch [], branch []], branch [branch [skip 383, skip 383, skip 383, color
  0x35a89b315a000], branch [skip 383, skip 383, color 0x235288150be01], branch [skip 383, skip 383, color
  0x120e2e1498203], branch [skip 383, skip 383, color 0x1cb3daa4d3d82], branch [skip 383, skip 383, skip 383],
  skip 383, skip 383, skip 383, branch [], branch []], branch [branch [skip 383, skip 383, skip 383, skip 383],
  branch [skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383], branch [skip 383, skip 383,
  skip 383], branch [skip 383, skip 383, skip 383], skip 383, skip 383, skip 383, skip 383, branch []], branch
  [skip 383, skip 383, skip 383, skip 383, branch [], skip 399], branch [skip 383, skip 383, skip 383, branch
  [], skip 399], branch [skip 383, skip 383, skip 383, branch [], skip 399], branch [skip 383, skip 383, skip
  383, branch [], skip 399], branch [skip 383, skip 383, skip 383, branch [], skip 399], branch [skip 383, skip
  383, skip 383, skip 383, branch []], skip 383, skip 383, skip 383, skip 383, branch [], branch [], branch
  []], branch [branch [skip 15, branch [color 0x498d8a120e501, color 0x41d9a4933800, color 0x1c4d9a312b800,
  skip 383, skip 383, skip 383], branch [color 0x48a5d090e2501, color 0x11b9b312a000, color 0x32cdb24993800,
  skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383, skip 383], branch [skip 383, skip 383,
  skip 383], branch [skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383], skip 383, skip 383,
  skip 383, skip 383, skip 383], branch [skip 15, branch [color 0x309d9a4933800, color 0xc9d2e1498203, color
  0x148d162c98203, skip 383, skip 383, color 0x9bd8a120e501], branch [color 0x5b1b9b492a000, color
  0x209d162c98203, color 0x4b21daa4d3d82, skip 383, skip 383, color 0xe3d0a120e501], branch [skip 383, skip
  383, skip 383, skip 399], branch [skip 383, skip 383, skip 399], branch [skip 383, skip 383, skip 399],
  branch [skip 383, skip 383, skip 399], skip 383, skip 383, skip 383, skip 399, branch []], branch [skip 15,
  skip 15, branch [color 0x345b9a4934000, color 0x24ad162c98583, color 0x21850a928a501, skip 383, skip 383],
  branch [color 0x59439b312a000, color 0x48ad162c98203, color 0x56058e128a501, skip 383, skip 383], branch
  [skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383], branch [skip 383, skip 383], branch
  [skip 383, skip 383], skip 383, skip 383, skip 383, skip 383], branch [skip 15, skip 15, branch [color
  0x5a839b315a000, color 0x43c9dab0d3d82, color 0x36050a120bd01, skip 383, skip 383], branch [skip 383, skip
  383, skip 383], branch [skip 383, skip 383, skip 383], branch [skip 383, skip 383], branch [skip 383, skip
  383], skip 383, skip 383, skip 383, skip 383], branch [skip 15, skip 15, branch [color 0x31d58a120e501, color
  0x2ca52e1498203, color 0x1d58a120bd01, skip 383, skip 383], branch [skip 383, skip 383, skip 383], branch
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
  15, skip 15, branch [color 0x28d4a61298203, color 0x14b1a312b800, color 0x3a9b623159800, skip 383, skip 383,
  skip 383], branch [skip 383, skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383], branch
  [skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383], skip 383, skip 383, skip 383, skip
  383, skip 383], branch [skip 15, skip 15, branch [color 0x4ba35ab4d3d82, color 0x1ba35ab4d3d82, color
  0x53a5ac8cb3d82, skip 383, skip 383, color 0x4ba32cb4d3802], branch [skip 383, skip 383, skip 383, skip 399],
  branch [skip 383, skip 383, skip 399], branch [skip 383, skip 383, skip 399], branch [skip 383, skip 383,
  skip 399], skip 383, skip 383, skip 383, skip 399, branch []], branch [skip 15, skip 15, skip 15, branch
  [color 0x59431a312b800, color 0x28e4922298583, color 0x534dba8b50582, skip 383, skip 383], branch [skip 383,
  skip 383, skip 383], branch [skip 383, skip 383, skip 383], branch [skip 383, skip 383], branch [skip 383,
  skip 383], skip 383, skip 383, skip 383, skip 383], branch [skip 15, skip 15, branch [color 0x5a9b1a315b800,
  color 0x43db5ab4d3d82, color 0x2934a60a98203, skip 383, skip 383], branch [skip 383, skip 383, skip 383],
  branch [skip 383, skip 383, skip 383], branch [skip 383, skip 383], branch [skip 383, skip 383], skip 383,
  skip 383, skip 383, skip 383], branch [skip 15, skip 15, skip 15, branch [skip 383, skip 383, skip 383],
  branch [skip 383, skip 383, skip 383], branch [skip 383, skip 383], branch [skip 383, skip 383], skip 383,
  skip 383, skip 383, skip 383], skip 15, skip 15, skip 15, branch [branch [skip 383, skip 383, skip 383],
  branch [skip 383, skip 383, skip 383], branch [skip 383, skip 383], branch [skip 383, skip 383], branch [skip
  383, skip 383], skip 383, skip 383, skip 383, skip 383], branch [branch [skip 383, skip 383, skip 383],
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
  15, skip 15, branch [skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383], branch [skip 383,
  skip 383], branch [skip 383, skip 383], skip 383, skip 383, skip 383, skip 383], branch [skip 15, skip 15,
  skip 15, branch [skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383], branch [skip 383, skip
  383], branch [skip 383, skip 383], skip 383, skip 383, skip 383, skip 383], branch [skip 15, skip 15, skip
  15, branch [skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383], branch [skip 383, skip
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
  15, skip 15, skip 15, skip 15, skip 15, skip 15, branch [skip 383, skip 383, skip 383, skip 383], branch
  [skip 383, skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383, skip 383], branch [skip 383,
  skip 383, skip 383, skip 383], skip 383, skip 383, skip 383, skip 383, skip 383, skip 383], branch [skip 15,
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
private def checked42_648 := need_of_tree (42,648) tree42_648 (by decide +kernel)

private def part42_140_0 (α : Type) (skip color : Nat → α) (branch : List α → α) : α :=
  branch [branch [branch [color 0x4995be12d8203, color 0x22b9ca315b800, skip 7, skip 7, color 0x2b21bab15a000,
  color 0x15e2392298583, color 0xd29993b04c04, skip 7], branch [color 0x5821bb312a000, color 0x2821bb312a000,
  color 0x4021bb312a000, skip 7, skip 7, color 0x50218b312a000, color 0x3021bb312a000, color 0x30a9993b04c04,
  skip 7], branch [color 0x1421bb312a000, color 0x1c3a12b3d9800, skip 7, skip 7, color 0x59a2bb312a000, color
  0x55b9aa315b800, color 0x3c21bab15a000, skip 7], branch [color 0x28a1bb312a000, color 0x18a2bb3129800, skip
  7, skip 7, color 0x50b98a312b800, color 0x50b9aa312b800, color 0x38a1bb312a000, skip 7], branch [color
  0x1c22bb3129800, color 0x3421bac932000, color 0x3c21baa932000, color 0x5aa1bb312a000, color 0x5421bab15a000,
  color 0x3ab1993b2cc04, color 0x5421bac932000], branch [skip 7, color 0x4aa1bab15a000, color 0x3aa1bac932000,
  color 0x51218b312a000, color 0x52a1bab15a000, color 0x10e2392298583, color 0x4aa1bac132000], branch [skip 7,
  skip 7, color 0x3b219aa932000, color 0x4d31993b2d404, color 0x59aa3b3121800, color 0x3b41993d2cb04, color
  0x4b219ac132000], branch [skip 7, skip 7, skip 7, color 0x54218ab15a000, color 0x5c21bb312a000, color
  0x5239aa315b800, color 0x5421bac932000], skip 7, skip 7, skip 7, skip 7, branch [], branch [], branch [],
  branch [], branch [], skip 7], branch [branch [color 0x5b299233c2800, color 0x2c91993b04c04, color
  0x5ce13a2298583, skip 7, skip 7, color 0x53298a3142800, color 0x3c91993b04c04, color 0xc91993b04c04, skip 7],
  branch [color 0xc2992b3c2000, color 0x1dc29333a9800, skip 7, skip 7, color 0x55a992b3c2000, color
  0x55a992b3c2000, color 0x3c2992b3c2000, skip 7], branch [color 0x402992b3c2000, color 0x14e23e2298583, skip
  7, skip 7, color 0x50298ab142000, color 0x18613e2298303, color 0xc2ba13b01c04, skip 7], branch [color
  0x48b852a4d3d82, color 0x4c29a2b143800, color 0x2b612e2498583, color 0x35a9993b04c04, color 0x4a91993b04c04,
  color 0x13622e2498583, color 0x48b85284d3d82], branch [skip 7, color 0x48aa22b141800, color 0x2c613e2498583,
  color 0x50a98ab142000, color 0x50c1aa312b800, color 0x14623e2298583, color 0x4e380a84d3d82], branch [skip 7,
  skip 7, color 0x3b299aa932000, color 0x51c28b3129800, color 0x21354b1d0a605, color 0x14e23e1298583, color
  0x4b299ac132000], branch [skip 7, skip 7, skip 7, color 0x54298ab142000, color 0xce13e2298583, color
  0x4e13e2298303, color 0x4a380a84d3d82], skip 7, skip 7, skip 7, skip 7, branch [], branch [], branch [],
  branch [], branch [], skip 7], branch [branch [color 0x1329ca355b800, color 0x5b29ca315b800, color
  0x2329ca315b800, skip 7, skip 7, color 0x3529ca315b800, color 0xcd1993b04c04, skip 7], branch [color
  0x929ca355b800, color 0x48921e1298583, skip 7, skip 7, color 0x5129cb33da000, color 0x2931cab3da000, color
  0x3929cb33da000, skip 7], branch [color 0x5829ca315b800, color 0x1832ca3129800, skip 7, skip 7, color
  0x5031aa312b800, color 0x3829ca315b800, skip 7], branch [color 0x15a9ca4933800, color 0x4ab1a2b15b800, color
  0x3da9cb295a000, color 0x55a9ca315b800, color 0x52b1cab15a000, color 0x533999032cb84, color 0x45a9cb315a000],
  branch [skip 7, color 0x2431ca312b800, color 0x3c29ca2933800, color 0x5431aa312b800, color 0x145a3e2298583,
  color 0x5429ca4933800], branch [skip 7, skip 7, color 0x3b499aa932000, color 0x51b249b12b800, color
  0x3b51993d04b04, color 0x53499ac132000], branch [skip 7, skip 7, skip 7, color 0x5229ca315b800, color
  0x2c31cab15a000, color 0x4c29cb315a000], skip 7, skip 7, skip 7, skip 7, branch [], branch [], branch [],
  branch [], skip 7], branch [branch [color 0x41b212b3d9800, color 0x29b252b159800, skip 7, skip 7, color
  0x51318a33da800, color 0x21b2d23129800, color 0x39b252b159800, skip 7], branch [color 0x5c319233da800, color
  0x14329233a9800, skip 7, skip 7, color 0x25b29233a9800, color 0x3c319233da800, skip 7], branch [color
  0x264906029a583, color 0x32493a2298583, skip 7, skip 7, color 0x1e213ca298583, color 0x62493a2298583, skip
  7], branch [color 0x464999032cb84, color 0x524906029a583, color 0x3e11a401a9384, color 0x55b18a315a800, color
  0x18493a22e0583, color 0x433999032cb84, color 0x404a262298583], branch [skip 7, color 0x53212e2c98203, color
  0x2b4a262618583, color 0x1b493a22e0583, color 0x345192b3da000, color 0x2a5be4298203], branch [skip 7, skip 7,
  color 0x3c11a46181384, color 0x449993b04c04, color 0x3c49993b04c04, color 0x14499c6301384], branch [skip 7,
  skip 7, skip 7, color 0x52319233da800, color 0x1dc93a22e0583, color 0x4a5be4298203], skip 7, skip 7, skip 7,
  skip 7, branch [], branch [], branch [], branch [], skip 7], branch [branch [color 0x41829333a9800, color
  0x982d23129800, skip 7, skip 7, color 0x51018b33aa000, color 0x518251b12b800, color 0x3982d33129800, skip 7],
  branch [color 0x2c019333aa000, color 0x45829233a9800, skip 7, skip 7, color 0x51829333aa000, color
  0x3c019333aa000, skip 7], branch [color 0x24c106029a583, color 0x40329233a9800, skip 7, skip 7, color
  0x50329233a9800, color 0x60413e2298583, skip 7], branch [color 0x4a500a9c83d82, color 0x49d00aa483d82, color
  0x2a4106049a583, color 0x52818b312a000, color 0xa4106029a583, color 0x10423e2298583, color 0x24106429a583],
  branch [skip 7, color 0x4dd00aa483d82, color 0x2c019333aa000, color 0x3589993b04c04, color 0x32819333aa000,
  color 0x2413e4298203], branch [skip 7, skip 7, color 0x2cc13e2498583, color 0x25193ca2c0583, color
  0x14c23e2298583, color 0x4c13e4298203], branch [skip 7, skip 7, skip 7, color 0x54019333aa000, color
  0x1ce13e22c0583, color 0x4a030a84d3d82], skip 7, skip 7, skip 7, skip 7, branch [], branch [], branch [],
  branch [], skip 7], branch [branch [color 0x141a12cbb1800, color 0x1c12d333a9800, color 0x3411d2cbb2000,
  color 0x541a12b3d9800, color 0x5ad19333aa000, color 0x5411ab33da000, color 0x5411d2cbb2000], branch [skip 7,
  color 0x140dbe5298203, color 0x309a22c931800, color 0x50918ab3da000, color 0x589a52b121800, color
  0x509a2b3159800, color 0x489a52c131800], branch [skip 7, skip 7, color 0x3b1aa34929800, color 0x9519333aa000,
  color 0x529a51b15a800, color 0xe11e2298583, color 0x4b200a84d3d82], branch [skip 7, skip 7, skip 7, color
  0x1c8a3c9298583, color 0xce59e1298203, color 0x9256318da485, color 0x4b519ac132000], skip 7, skip 7, skip 7,
  skip 7, branch [], branch [], branch [], branch [], branch [], skip 7], branch [branch [color
  0x15c1924bb2800, color 0x1cc29333a9800, color 0x35c1a2c933800, color 0x55c192b3da000, color 0x5ac19333aa000,
  color 0x55b9ab315a000, color 0x54c192c3b2000], branch [skip 7, color 0x1c5a9233a9800, color 0x3459a2c933800,
  color 0x5ac19333a2800, color 0x5459aa315b800, color 0x5459924bb2800], branch [skip 7, skip 7, color
  0x3941a3312b800, color 0x19429233a9800, color 0x5139ab312a000, color 0x494192c3b2000], branch [skip 7, skip
  7, skip 7, color 0x51c212b3d9800, color 0x59c29333a9800, color 0x4b3992c1b2000], skip 7, skip 7, skip 7, skip
  7, branch [], branch [], branch [], branch [], skip 7], branch [branch [color 0x3d81924bb2800, color
  0x524906029a583, color 0x3581a2c933800, color 0x55818a315a800, color 0x1843a13b01c04, color 0x5581aa315b800,
  color 0x404a3e2298583], branch [skip 7, color 0x1c029233a9800, color 0x3b01a2c933800, color 0x22819233ac000,
  color 0x5401aa315b800, color 0x5401924bb2800], branch [skip 7, skip 7, color 0x3a81a2b15b800, color
  0x51029233a9800, color 0x5281aa315b800, color 0x4b185080d3d82], branch [skip 7, skip 7, skip 7, color
  0x518212b3d9800, color 0x92d3618b2485, color 0x4b019a4132800], skip 7, skip 7, skip 7, skip 7, branch [],
  branch [], branch [], branch [], skip 7], branch [branch [color 0x2899333aa000, color 0x49c00aa4d3d82, color
  0x3a89a3312b800, color 0x52898b312a000, color 0xa6106029a583, color 0x5589ab312a000, color 0x4a400a84d3d82],
  branch [skip 7, color 0x48c052a4d3d82, color 0x2b213e2498583, color 0x210d1c9d32605, color 0x3212e2498583,
  color 0x48c05284d3d82], branch [skip 7, skip 7, color 0x50430ae4d3d82, color 0x54213ca298583, color
  0x4213e2298583, color 0x4e400a84d3d82], branch [skip 7, skip 7, skip 7, color 0x1ca13c9298203, color
  0x5ca13e1298203, color 0x48c05284d3d82], skip 7, skip 7, skip 7, skip 7, branch [], branch [], branch [],
  branch [], skip 7], branch [branch [color 0x1ca00a9cbd582, color 0x64a0529cd3882, color 0x5049ab315a000,
  color 0x563199032cb84], branch [color 0x51598a4932800, color 0x649852a4d3882, color 0x4d59aa4933800, color
  0x3c319a0329404], branch [color 0x51ca8b3129800, color 0xd2106029a583, color 0x51caab3129800, color
  0x15023e2298583], branch [color 0x53598ac932000, color 0x535a21c932800, color 0x5ca9a3312b800, color
  0x33d9a2c933800], branch [color 0x53c98aa932000, color 0xa823e2498583, color 0xa84631d5a485, color
  0x53c9ab295a000], branch [], branch [], branch [], branch [], branch [], branch []], branch [skip 7, branch
  [color 0x648852a4d3882, color 0x4d31a94932000, color 0x545999632cb84], branch [color 0x5d212e2c98203, color
  0x49c2ab3129800, color 0x15322e2498583], branch [color 0x5d3221c932800, color 0x5ca9a3312b800, color
  0x354192cbb2000], branch [color 0x4c59a139acb04, color 0x5ac19333aa000, color 0x4bb192cab2000], branch [],
  branch [], branch [], branch [], branch []], branch [skip 7, skip 7, branch [color 0x5145bcd298203, color
  0x49c2aa3129800, color 0x15423e2298583], branch [color 0x5341a0c932800, color 0x5cc1a2b123800, color
  0x33c1a2c933800], branch [color 0x52c23ca498583, color 0x1c33a1b981304, color 0x4bc1aa2933800], branch [],
  branch [], branch [], branch [], branch []], branch [skip 7, skip 7, skip 7, branch [color 0x5491a3312b800,
  color 0x54a9a2b15b800, color 0x33a9a2c933800], branch [color 0x52919333aa000, color 0x4bc1a46181304, color
  0x4ab1ab492a000], branch [], branch [], branch [], branch [], branch []], branch [skip 7, skip 7, skip 7,
  skip 7, branch [color 0x53b19aa932000, color 0x53b19a2933800, color 0x5ac99b312a000], branch [], branch [],
  branch [], branch [], branch []], branch [skip 7, skip 7, skip 7, skip 7, skip 7, branch [], branch [],
  branch [], branch [], branch []], skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, branch [], branch [],
  branch [], branch [], branch [], branch [], skip 7]

private def part42_140_1 (α : Type) (skip color : Nat → α) (branch : List α → α) : α :=
  branch [branch [branch [color 0x1dba1333aa000, color 0x45b2ba3139800, color 0x25b2ba3139800, skip 7, skip 7,
  color 0x55b28a3139800, color 0x35ba3b3129800, color 0x95aa13c01b04, skip 7], branch [color 0x43a3b3129800,
  color 0x540aa13881c04, skip 7, skip 7, color 0x11ba3b312a000, color 0x55ba2b312a000, color 0x64013e2298583,
  skip 7], branch [color 0x29ba3b312a000, color 0x1bb2ba3139800, skip 7, skip 7, color 0x51ba0b312a000, color
  0x51ba2b312a000, color 0x60813e2298583, skip 7], branch [color 0x2d8d193b04c04, color 0x5e0aa13b01c04, color
  0x2c3a3b312a000, color 0x23013e2298583, color 0x54322bb12a000, color 0x3a8b213b01c04, color 0x48b952849bd82],
  branch [skip 7, color 0x2032ba3139800, color 0x283a3b3129800, color 0x315d1e242b86, color 0x5032ba3139800,
  color 0x2b15d06242b86, color 0x25c3b5b288108], branch [skip 7, skip 7, color 0x3cb29a293c000, color
  0x1c813c9298203, color 0x5c813e1298203, color 0x1485961298203, color 0x44b29a315b800], branch [skip 7, skip
  7, skip 7, color 0x543a0b312a000, color 0x24813e2298583, color 0x543a2b312a000, color 0x4c3a3b312a000], skip
  7, skip 7, skip 7, skip 7, branch [], branch [], branch [], branch [], branch [], skip 7], branch [branch
  [color 0x18b3ca312b800, color 0xb23c3129800, color 0x20b3ca312b800, skip 7, skip 7, color 0x10b23c3129800,
  color 0x30aa3b315a000, color 0x852a13b01c04, skip 7], branch [color 0x15b39233a9800, color 0x35aa3d5131800,
  color 0x4d593e2298583, skip 7, skip 7, color 0x513a993c04b04, color 0x3152a13b01c04, skip 7], branch [color
  0x12b9233d9800, color 0x4d613d9298203, skip 7, skip 7, color 0x11ab9233d9800, color 0x29339234ab800, color
  0x392a1333da000, skip 7], branch [color 0x30d963a298583, color 0x48e13d9298203, skip 7, skip 7, color
  0xd93e2298583, color 0x60d93e2298583, skip 7], branch [color 0x50210a8cd3d82, color 0x234abd4932000, color
  0x2b5963a498583, color 0x152a3b3159800, color 0x532a3d5132000, color 0x533aa13b01c04, color 0x454aba4934000],
  branch [skip 7, color 0x29d93e2498583, color 0x13ac9b3288108, color 0x1d93e2298583, color 0x2509b00535e01,
  color 0x2593e4298203], branch [skip 7, skip 7, color 0x2ce13d9618203, color 0x5c993e12d8203, color
  0x433a9c3d01304, color 0x4ba10a84d3d82], branch [skip 7, skip 7, skip 7, color 0x24d93e2298583, color
  0x4d93e2298583, color 0x4a610a84d3d82], skip 7, skip 7, skip 7, skip 7, branch [], branch [], branch [],
  branch [], skip 7], branch [branch [skip 799, color 0x30c93e2298583, color 0x58c93e2298583, skip 7, skip 7,
  color 0xb523c3129800, color 0x30d23b3129800, color 0x832a13b01c04, skip 7], branch [color 0xa51b010b4d01,
  color 0x82b491d0a605, skip 7, skip 7, color 0x9539233a9800, color 0x29d23b3129800, color 0x39d23b3129800,
  skip 7], branch [color 0x36493c2298583, color 0xadb191d0a605, skip 7, skip 7, color 0x4c32993884b04, color
  0x3452a13881c04, skip 7], branch [color 0x18d00ad493d82, color 0x5c4963a298583, color 0x30d00ad493d82, color
  0x60d00ad493d82, color 0x2b523d5129800, color 0x18d00ad493d82, color 0x48d00a8493d82], branch [skip 7, color
  0x5a492e2c98203, color 0xd1b0158cd01, color 0x3493e2298583, color 0x20d1b0150ce01, color 0x24dbe4290203],
  branch [skip 7, skip 7, color 0x60dab11d0a605, color 0x532993b04c04, color 0x28a64b1b0a905, color
  0x4bd00a8493d82], branch [skip 7, skip 7, skip 7, color 0x25c93ca298583, color 0x5c93e2298583, color
  0x4a500a8493d82], skip 7, skip 7, skip 7, skip 7, branch [], branch [], branch [], branch [], skip 7], branch
  [skip 799, skip 799, branch [color 0x28c21333aa000, color 0xc23b3129800, skip 7, skip 7, color
  0x50920b33aa000, color 0x26093e2298583, color 0x38c23b312a000, skip 7], branch [color 0xb123c4c31800, color
  0x328a3b492a000, skip 799, color 0x140a3b3159800, color 0x5a8a3b312a000, skip 799, color 0x4b0a3c4132000],
  branch [skip 7, color 0x180a3b3129800, skip 799, color 0x50420b3159800, color 0x580a3b3129800, skip 799,
  color 0x480a3c4131800], branch [skip 7, skip 7, color 0x2b0a3b492a000, color 0x51420b312a000, color
  0x20c93e2098583, color 0x328a3b315a000, color 0x4b0a3b412a000], skip 799, skip 7, skip 7, skip 7, skip 7,
  branch [], branch [], branch [], skip 799, branch [], skip 7], branch [branch [color 0x415b9233d9800, color
  0x29da3b3159800, skip 7, skip 7, color 0x515b8a33d9800, color 0x21daba3159800, color 0x39da3b3159800, skip
  7], branch [color 0x345b9253b1800, color 0x4592993884c04, skip 7, skip 7, color 0x1c12993884b04, color
  0x34151938acc04, skip 7], branch [color 0x30daba5131800, color 0x951b0120e501, skip 7, skip 7, color
  0x50da3b3129880, color 0x62513e2298583, skip 7], branch [color 0x35a3d4931800, color 0x1b5aba4931800, color
  0x3b5a3d2931800, color 0xb5a3d5131800, color 0x235aba5131800, color 0x355a3b3159800, color 0x4b5a3d4131800],
  branch [skip 7, color 0x1255ae2c98203, color 0xd9b0120e501, color 0x50d9b0150a281, color 0x60d9b0120e501,
  color 0x255be4298203], branch [skip 7, skip 7, color 0x28d13e2498583, color 0x515a3b3129880, color
  0x3c12a13c01b04, color 0xd5be4290203], branch [skip 7, skip 7, skip 7, color 0x545a3b3159880, color
  0x1cd5be2610283, color 0x1359b20a36501], skip 7, skip 7, skip 7, skip 7, branch [], branch [], branch [],
  branch [], skip 7], branch [branch [color 0x29021333aa000, color 0x41823b3129800, skip 7, skip 7, color
  0x51020b33aa000, color 0x25413e2298583, color 0x64c13e2298503, skip 7], branch [color 0x34023d512a000, color
  0x500e1a029e501, skip 7, skip 7, color 0x58d3c06241486, color 0x52861b1d0a105, skip 7], branch [color
  0x3382ba5131800, color 0x1d0e3011b6501, skip 7, skip 7, color 0x51b23b312a080, color 0x60993e22c0583, skip
  7], branch [color 0x18d10ad483d82, color 0xb02ba4931800, color 0x2b023d492a000, color 0xd023b312a000, color
  0x241963a2c0583, color 0x35023b312a000, color 0x45023b312a000], branch [skip 7, color 0x55810a8cd3d82, color
  0xd318158e501, color 0x3d0e18151e301, color 0x9029b1b0a105, color 0x29dbe4290203], branch [skip 7, skip 7,
  color 0x29e13e2498583, color 0x54323b3129880, color 0xb02cb1b0a105, color 0x21dbe4290203], branch [skip 7,
  skip 7, skip 7, color 0x54323b312a080, color 0x24e13e2298583, color 0x150b1a0b1e501], skip 7, skip 7, skip 7,
  skip 7, branch [], branch [], branch [], branch [], skip 7], branch [branch [color 0xc13924bb1800, color
  0x30a1b010a6501, color 0x2313924bb4000, color 0x141b9233d9800, color 0x5a921333aa000, color 0x54121333da000,
  color 0x4c121333da000], branch [skip 7, color 0x184a3b3129800, color 0x481ba33159800, color 0x50138a33d9800,
  color 0x201aba3159800, color 0x501baa3159800, color 0x401a3b3159800], branch [skip 7, skip 7, color
  0x234aba495c000, color 0x52920b33da000, color 0x20cdbe2290503, color 0xcdbe2290503, color 0x42ca3b315a000],
  branch [skip 7, skip 7, skip 7, color 0x1cd5949298203, color 0x6102b498b2105, color 0x1955be2490283, color
  0x534b9a4133800], skip 7, skip 7, skip 7, skip 7, branch [], branch [], branch [], branch [], branch [], skip
  7], branch [branch [color 0x2cc51938acc04, color 0x53613c2298583, color 0x4b43a55133800, color
  0x15423b3159800, color 0x5d423b312a000, color 0x5343aa5133800, color 0x455b924bb4000], branch [skip 7, color
  0x53949b3288108, color 0x4d939b32d8108, color 0x5b0bd06242c86, color 0x5b2e1b1d0a105, color 0x45939b32d8108],
  branch [skip 7, skip 7, color 0x262b191d0a605, color 0x4c5a993885304, color 0x2c5d213881b04, color
  0x3c5aa16081b04], branch [skip 7, skip 7, skip 7, color 0x4d431938ad404, color 0x1b42a13881b04, color
  0x13a1b00ab6501], skip 7, skip 7, skip 7, skip 7, branch [], branch [], branch [], branch [], skip 7], branch
  [branch [color 0x453da48c25907, color 0x540963a298583, color 0x4b1ba55133800, color 0xd3a3b3159800, color
  0x253aba3159800, color 0x531baa5133800, color 0x451a3b315a000], branch [skip 7, color 0x520dae2c90203, color
  0x305a9b1d09605, color 0x5ac39333a9a00, color 0x58129b1d0a105, color 0x20dae2c98203], branch [skip 7, skip 7,
  color 0x5c02a13b01c04, color 0x513a3b3129880, color 0x4c02a13b01c04, color 0x3c02a16301c04], branch [skip 7,
  skip 7, skip 7, color 0x51ba3b3159880, color 0x190dbe2490283, color 0x48d961298203], skip 7, skip 7, skip 7,
  skip 7, branch [], branch [], branch [], branch [], skip 7], branch [branch [color 0xb6163a298583, color
  0x642163a298583, color 0x230aba4934000, color 0x53613ca298583, color 0x246163a298583, color 0x2d0a3b312a000,
  color 0x450a3b312a000], branch [skip 7, color 0x6325ae2c90203, color 0x5b612e2c98203, color 0x23613e2298583,
  color 0x3613e2298583, color 0x2e5be4290203], branch [skip 7, skip 7, color 0x29a13e2498583, color
  0x540a3b3129880, color 0x1a13e2298583, color 0x265be4290203], branch [skip 7, skip 7, skip 7, color
  0x1ce13c9298203, color 0x5ca13e1298203, color 0x4e5964290203], skip 7, skip 7, skip 7, skip 7, branch [],
  branch [], branch [], branch [], skip 7], branch [branch [color 0x10523b3159800, color 0x58523b312a000, color
  0x48322d4932000, color 0x3c651b3b29404], branch [color 0x4ae3213b29c04, color 0x20d2ba3159800, color
  0x48b22d4931800, color 0x3acb213b29c04], branch [color 0x4d3163a298583, color 0x254163a298583, color
  0x4b522b492a000, color 0x38631cbb29404], branch [color 0xd323d4932000, color 0x65cb193b2cc04, color
  0x5cd2a33123800, color 0x34d3a3315b800], branch [color 0xbd23b295a000, color 0x644b2139acc04, color
  0x5ad23b312a000, color 0x4bb22d2932000], branch [], branch [], branch [], branch [], branch [], branch []],
  branch [skip 7, branch [color 0x2a35ae2c90203, color 0x235ae2c98203, color 0x3adb193b2cc04], branch [color
  0x5d212e2c98203, color 0x535ae2c90203, color 0x1535ae2c90203], branch [color 0x4dab193b2d404, color
  0x5609b0150e281, color 0x3dab213b29c04], branch [color 0x3809d0158e301, color 0x5009b0158d281, color
  0x2c5d2439a9304], branch [], branch [], branch [], branch [], branch []], branch [skip 7, skip 7, branch
  [color 0x51c23b3129880, color 0x5193e2298583, color 0x2cb2506242c86], branch [color 0x54c23b3159880, color
  0x28193e2298583, color 0x2bb2506242c86], branch [color 0x53c23b2959880, color 0x832506242c86, color
  0x5e32cb1d0a105], branch [], branch [], branch [], branch [], branch []], branch [skip 7, skip 7, skip 7,
  branch [color 0x54923b312a080, color 0x20093e2298583, color 0x3dc2a13b01c04], branch [color 0x52923b312a080,
  color 0x22893e2498583, color 0x2893e2498583], branch [], branch [], branch [], branch [], branch []], branch
  [skip 7, skip 7, skip 7, skip 7, branch [color 0x53b21b295a080, color 0x63b42161acb04, color
  0x5acb9b312ba00], branch [], branch [], branch [], branch [], branch []], branch [skip 7, skip 7, skip 7,
  skip 7, skip 7, branch [], branch [], branch [], branch [], branch []], skip 7, skip 7, skip 7, skip 7, skip
  7, skip 7, branch [], branch [], branch [], branch [], branch [], branch [], skip 7]

private def part42_140_2 (α : Type) (skip color : Nat → α) (branch : List α → α) : α :=
  branch [branch [branch [color 0x29bc1233a9800, color 0xa5e4b1d08605, skip 7, skip 7, color 0x9ba1333a9800,
  color 0x51ba2b3129800, color 0x6085be2298583, skip 7], branch [color 0x2dbc1233a9800, color 0x1db41233a9800,
  skip 7, skip 7, color 0x51ba2b312b800, color 0x6405be2298583, skip 7], branch [color 0x4a180a9cd3d82, color
  0x580ca13b01c04, color 0x1858a13b01c04, color 0x520584829a583, color 0x55b42a3129800, color 0x120586029a583,
  color 0x4a380a84d3982], branch [skip 7, color 0x5e0ca13b01c04, color 0x2c3c9233a9800, color 0x1b05baa298583,
  color 0x1305baa298583, color 0x48985284d3d82], branch [skip 7, skip 7, color 0x2cb41a312b800, color
  0x1c85bc9298203, color 0x1485be1298203, color 0x54b41a312b800], branch [skip 7, skip 7, skip 7, color
  0x523c1233a9800, color 0x52342a3129800, color 0x4a180a84d3d82], skip 7, skip 7, skip 7, skip 7, branch [],
  branch [], branch [], branch [], skip 7], branch [skip 799, branch [color 0x412a1333c1800, color
  0x4d65be1298203, skip 7, skip 7, color 0x512a0b33c1800, color 0x565be2298303, color 0x3adb95480a09, skip 7],
  branch [color 0x4e35bc2298583, color 0x5414a13881c04, skip 7, skip 7, color 0x2c14a13881b04, color
  0x342ca13881c04, skip 7], branch [color 0xc32e3a298583, color 0x4b2a255131800, color 0x2c65be2498583, color
  0x2435bca298583, color 0x53422d5129800, color 0x1465be2298583, color 0x48b80a84d3d82], branch [skip 7, color
  0x5a32ae2c98203, color 0x2b65baa498583, color 0x2d94a13b01c04, color 0x1365baa298583, color 0x235bac298203],
  branch [skip 7, skip 7, color 0x2ce5be1618203, color 0x1cb5bc9298203, color 0x14e5be1298203, color
  0x135cb1d08605], branch [skip 7, skip 7, skip 7, color 0x522c1233d9880, color 0x4e5be2298303, color
  0x4a380a84d3d82], skip 7, skip 7, skip 7, skip 7, branch [], branch [], branch [], branch [], skip 7], branch
  [skip 799, branch [color 0x59ac4a3149800, color 0x192a1333c9800, skip 7, skip 7, color 0x51aa4b3149800, color
  0x39ac4a3149800, skip 7], branch [color 0x3095e3a298583, color 0x48959e1298203, skip 7, skip 7, color
  0x959e2298583, color 0x6095be2298583, skip 7], branch [color 0x2b15e3ca98203, color 0x232c4a4931800, color
  0x2b15e3a498583, color 0x2d344a3129800, color 0x5338993b04c04, color 0x4d2c4a3149800], branch [skip 7, color
  0x5a1286029a583, color 0x2a1586049a583, color 0x1815be2298583, color 0x533ca10309c04, color 0x49a00a84d3d82],
  branch [skip 7, skip 7, color 0x2c95be1618203, color 0x433ca13d01b04, color 0x492bd9298203], branch [skip 7,
  skip 7, skip 7, color 0x495be2298583, color 0x49200a84d3d82], skip 7, skip 7, skip 7, skip 7, branch [],
  branch [], branch [], skip 7], skip 799, branch [branch [color 0x24c586029a503, color 0x29041233a9800, skip
  7, skip 7, color 0x51021333a9800, color 0x64c5be2298503, skip 7], branch [color 0x3184525129800, color
  0x309dbaa2c0583, skip 7, skip 7, color 0x51b21333a9880, color 0x609dbe22c0583, skip 7], branch [color
  0x35841253a9800, color 0x2b59b1d08605, skip 7, skip 7, color 0x12b59b1d08605, skip 7], branch [color
  0x2c1de3cac0203, color 0x18540ad483d82, color 0x30540ad483d82, color 0x60540ad483d82, color 0x18540ad483d82,
  color 0x48540ad483d82], branch [skip 7, color 0x48540a9c83d82, color 0x2a6586049a583, color 0x201dbca2c0583,
  color 0x1065be2298583, color 0x49840a84d3d82], branch [skip 7, skip 7, color 0x2b1dbaa4c0583, color
  0x131dbaa2c0583, color 0x4d840a84d3d82], branch [skip 7, skip 7, skip 7, color 0x249dbca2c0583, color
  0x4a040a84d3d82], skip 7, skip 7, skip 7, skip 7, branch [], branch [], branch [], skip 7], branch [branch
  [color 0x594124bb1800, color 0x124a86029a503, color 0x3c9a233159800, color 0x55940a33d9800, color
  0x1b2ca10309c04, color 0x559c2a3159800, color 0x404abe2298503], branch [skip 7, color 0x1a941233a9800, color
  0x2314124bb1800, color 0x22941233a9800, color 0x54121333d9800, color 0x5414924bb1800], branch [skip 7, skip
  7, color 0x3b1a234929800, color 0x511c1233a9800, color 0x529c2a3159800, color 0x4b600a84d3d82], branch [skip
  7, skip 7, skip 7, color 0x51941233d9800, color 0x1955be24a8583, color 0x4b1c1a4133800], skip 7, skip 7, skip
  7, skip 7, branch [], branch [], branch [], branch [], skip 7], branch [branch [color 0xb2de3a498583, color
  0x140ae3a298583, color 0x231c524931800, color 0xd1c1233d9800, color 0x251c523129800, color 0x531c2a5131800,
  color 0x4d1c524131800], branch [skip 7, color 0x120dbaac98203, color 0x5a0a9e2c98203, color 0x5a9a1333a9a00,
  color 0x30d9aa298583, color 0x20dbaac98203], branch [skip 7, skip 7, color 0x58e29e2298583, color
  0x511c1233a9880, color 0xe59e2298583, color 0x4b200a84d3d82], branch [skip 7, skip 7, skip 7, color
  0x1c8dbc9298203, color 0x1c8dbe11a8203, color 0x48a9e1298203], skip 7, skip 7, skip 7, skip 7, branch [],
  branch [], branch [], branch [], skip 7], branch [branch [color 0x2b65bc4a98203, color 0x1362bc2298583, color
  0x3b42254931800, color 0x255c1233a9800, color 0x533c2a5131800, color 0x4d5c1243b1800], branch [skip 7, color
  0x644a13b09c04, color 0x5bc4a10309c04, color 0x5ac21333a9a00, color 0x2bc4a100a9b04, color 0x3e44a100a9b04],
  branch [skip 7, skip 7, color 0x262d9b1d08605, color 0x4c591c3884b04, color 0x4b040a84d3d82], branch [skip 7,
  skip 7, skip 7, color 0x59c21333a9a00, color 0x1344a138a9b04], skip 7, skip 7, skip 7, skip 7, branch [],
  branch [], branch [], skip 7], branch [branch [color 0x2c25e3ca98203, color 0x1322e3a298583, color
  0x5c22e3a298583, color 0x5325bca298583, color 0x425e3a298583, color 0x48c00a84d3d82], branch [skip 7, color
  0x4a400a9cd3d82, color 0x5a6286029a583, color 0x528c1233a9880, color 0x1825be2298583, color 0x49c00a84d3d82],
  branch [skip 7, skip 7, color 0x5b22ae2c98203, color 0x325baa298583, color 0x325baac98203], branch [skip 7,
  skip 7, skip 7, color 0x1ca5bc9298203, color 0x4a2be1298203], skip 7, skip 7, skip 7, skip 7, branch [],
  branch [], branch [], skip 7], branch [branch [color 0x22b5e3a298483, color 0x2cc5e3a298583, color
  0x54b42a5131800, color 0x38b4a13b09c04], branch [color 0x2935e3a298583, color 0x48342a4931800, color
  0x3c34a13b09c04], branch [color 0x2132bca298583, color 0x49b42a4929800, color 0x1542e3a298583], branch [color
  0x1832bca298583, color 0x5cd2233129800, color 0x33d2233159800], branch [color 0x22b5bca498583, color
  0x1c48a43981304, color 0x4bb42a2931800], branch [], branch [], branch [], branch [], branch []], branch [skip
  7, branch [color 0x64a00a9cd3d82, color 0x18a286029a583, color 0x3c34a10309c04], branch [color
  0x2102bca298583, color 0x1902be2298583, color 0x1502be2298583], branch [color 0x54da233159880, color
  0x1a85be24a8583, color 0x3db4a10309c04], branch [color 0x2285bca498583, color 0x1be4a40189304, color
  0x1a85be2498583], branch [], branch [], branch [], branch [], branch []], branch [skip 7, skip 7, branch
  [color 0x125baac98203, color 0x1525baac98203], branch [color 0x2835baa298583, color 0x3de4a13b09c04], branch
  [color 0x5ac21333a9a00, color 0x2b5baa498583], branch [], branch [], branch [], branch []], branch [skip 7,
  skip 7, skip 7, branch [color 0x5c4a13b01c04, color 0x3dc4a13b01c04], branch [color 0x3c4a46181304, color
  0x4bc1246184b04], branch [], branch [], branch [], branch []], branch [skip 7, skip 7, skip 7, skip 7, branch
  [color 0x1acdbc9618203, color 0x5aca1b312ba00], branch [], branch [], branch [], branch []], branch [skip 7,
  skip 7, skip 7, skip 7, skip 7, branch [], branch [], branch [], branch []], skip 7, skip 7, skip 7, skip 7,
  skip 7, skip 7, branch [], branch [], branch [], branch [], branch [], skip 7]

private def part42_140_3 (α : Type) (skip color : Nat → α) (branch : List α → α) : α :=
  branch [skip 799, branch [branch [color 0x2933d633aa000, color 0x1b3d23129800, skip 7, skip 7, color
  0x51338a352b800, color 0x20e01a2298583, color 0x60c81a2298583, skip 7], branch [color 0x2db39233ac000, color
  0x4339233a9800, skip 7, skip 7, color 0x15d31233a9800, color 0x3dd31233ac000, skip 7], branch [color
  0x3848a10329c04, color 0x2c339233a9800, skip 7, skip 7, color 0x51b39233ac000, color 0x3038a13b01c04, skip
  7], branch [color 0x4a598a9cd3d82, color 0x505b8a8cd3982, color 0x1838a13b01c04, color 0x10499b1d0a405, color
  0x48109c3b01604, color 0x104e3a2298583, color 0x118b548cbe201], branch [skip 7, color 0x42c99b1d0a605, color
  0x2c339633aa000, color 0x23483a2298583, color 0x32d39333aa000, color 0x48d9d284d3d82], branch [skip 7, skip
  7, color 0x29ce3a2618583, color 0x51a03ca298583, color 0x11c83a2298583, color 0x41c83a2298583], branch [skip
  7, skip 7, skip 7, color 0x52339233ac000, color 0x25c83a2298583, color 0x4a598a8353d82], skip 7, skip 7, skip
  7, skip 7, branch [], branch [], branch [], branch [], skip 7], branch [branch [color 0xa9b9333a9800, color
  0x48a3d2a49bd82, skip 799, color 0x129b9333a9800, color 0x5ad391b3aa000, skip 799, color 0x42d39333aa000],
  branch [skip 7, color 0x48238aa49bd82, skip 799, color 0x81b9333a9800, color 0x501bd1b12a000, skip 799, color
  0x401bd33129800], branch [skip 7, skip 7, color 0x59b8a13b01c04, color 0x50938b33aa000, color
  0x24083e2298583, color 0x1c083e2298583, color 0x4e238a849bd82], skip 799, skip 7, skip 7, skip 7, skip 7,
  branch [], branch [], branch [], skip 799, branch [], skip 7], branch [branch [color 0xac39333a9800, color
  0x12c39333aa000, color 0x4ac3a3312b800, color 0x12c39333a9800, color 0x52c391b3aa000, color 0x55c3ab312a000,
  color 0x4ac39333aa000], branch [skip 7, color 0x10439233a9800, color 0x4843a33129800, color 0x18439233a9800,
  color 0x501bab312a000, color 0x48439333a9800], branch [skip 7, skip 7, color 0x4c5ba3312b800, color
  0x145b9233a9800, color 0x545b2a312b800, color 0x4c5b9333aa000], branch [skip 7, skip 7, skip 7, color
  0x11c39333a9800, color 0x5ce03c1298203, color 0x4b439341aa000], skip 7, skip 7, skip 7, skip 7, branch [],
  branch [], branch [], branch [], skip 7], branch [branch [color 0x29b9333aa000, color 0x4600a13b01c04, color
  0x4a9ba3312b800, color 0x529b8b312a000, color 0x4b00a10329c04, color 0x559bab312a000, color 0x420806029a583],
  branch [skip 7, color 0x12c39233a9800, color 0x4a9ba3312b800, color 0x529b91b3aa000, color 0x541bab312a000,
  color 0x429b9333aa000], branch [skip 7, skip 7, color 0x4c1ba3312b800, color 0x541b90b3aa000, color
  0x541b2a312b800, color 0x3980a16301c04], branch [skip 7, skip 7, skip 7, color 0x51c39333a9800, color
  0x2958cb18a1605, color 0x4b1b9b412a000], skip 7, skip 7, skip 7, skip 7, branch [], branch [], branch [],
  branch [], skip 7], branch [branch [color 0x2c39333aa000, color 0x500b8a8cd3982, color 0x4a83a3312b800, color
  0x52838a312b800, color 0x24e38029a583, color 0x55832a312b800, color 0x489bd080d3982], branch [skip 7, color
  0x234e28281e203, color 0x4a83a3312b800, color 0x12839233a9800, color 0x5403ab312a000, color 0x42839333aa000],
  branch [skip 7, skip 7, color 0x4c03a33129800, color 0x54039233a9800, color 0x54032a3129800, color
  0x6280b93cc0a09], branch [skip 7, skip 7, skip 7, color 0x1ce03c9298203, color 0x21483e2298583, color
  0x44831a312b800], skip 7, skip 7, skip 7, skip 7, branch [], branch [], branch [], branch [], skip 7], branch
  [branch [color 0x24838a9cd3d82, color 0x3ca18a9cd3d82, color 0x14a38a9cd3d82, color 0x54a38a9cd3d82], branch
  [color 0x4d038a8cd3982, color 0x4d038a8cd3982, color 0x5d038a8cd3982, color 0x162006029a583], branch [color
  0x648bd2a4d3982, color 0x24838aa4d3982, color 0x4d5b2a312b800, color 0x548bd2a4d3982], branch [color
  0x5b0a13b01c04, color 0x6580993b04c04, color 0x54ab21b12b800, color 0x34aba3312b800], branch [color
  0x52cb8b312a000, color 0x6380a16184b04, color 0x5c00a43981304, color 0x52cbab312a000], branch [], branch [],
  branch [], branch [], branch [], branch []], branch [skip 7, branch [color 0x5a302e2c98203, color
  0x1a302e2c98203, color 0x16202e2c98203], branch [color 0x2489d2a4d3d82, color 0x4d4329312a000, color
  0x5489d2a4d3d82], branch [color 0x22b03e2498583, color 0x54ab21b12b800, color 0x34aba3312b800], branch [color
  0x12c39333a9800, color 0x52c391b3aa000, color 0x4ac3ab312a000], branch [], branch [], branch [], branch [],
  branch []], branch [skip 7, skip 7, branch [color 0x64818aa4d3d82, color 0x4d032a3129800, color
  0x54818aa4d3d82], branch [color 0x22983ca498583, color 0x548321b12b800, color 0x3483a33129800], branch [color
  0x52839333a9800, color 0x503150623ac86, color 0x4a83ab3129800], branch [], branch [], branch [], branch [],
  branch []], branch [skip 7, skip 7, skip 7, branch [color 0x54c320b12b800, color 0x25018ae4d3d82, color
  0x34c3a3312b800], branch [color 0x52c390b3aa000, color 0x22c03e2498583, color 0x4ac32a312b800], branch [],
  branch [], branch [], branch [], branch []], branch [skip 7, skip 7, skip 7, skip 7, branch [color
  0x52cb9331aa000, color 0x22903e2498583, color 0x52cb1a312b800], branch [], branch [], branch [], branch [],
  branch []], branch [skip 7, skip 7, skip 7, skip 7, skip 7, branch [], branch [], branch [], branch [],
  branch []], skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, branch [], branch [], branch [], branch [],
  branch [], branch [], skip 7]

private def part42_140_4 (α : Type) (skip color : Nat → α) (branch : List α → α) : α :=
  branch [skip 799, skip 799, branch [branch [color 0x41329633c2000, color 0x1ca63e2298503, skip 7, skip 7,
  color 0x9529333c2000, color 0x4ab9213b01c04, color 0xab9213b01c04, skip 7], branch [color 0x464b3a2298583,
  color 0x1e4b3a2298583, skip 7, skip 7, color 0x261b3a22e0583, color 0x3439213881c04, skip 7], branch [color
  0x5d38ad34bd82, color 0x30ce3a2298583, skip 7, skip 7, color 0x51b29233dc080, color 0x3039213b01c04, skip 7],
  branch [color 0xc4b3a2298583, color 0x505b8a8cd3d82, color 0x48d38ad34bd82, color 0x1c4b3a2298583, color
  0x4b129cbb01404, color 0x18d38ad34bd82, color 0x48db8a84d3d82], branch [skip 7, color 0x2dc9193b04c04, color
  0x2b4e2a2618583, color 0x4d929c3b01604, color 0x134e3a2298583, color 0x2cb3e4298203], branch [skip 7, skip 7,
  color 0x385c8acb53d82, color 0x51a33ca298583, color 0x11ce3a2298583, color 0x305585ba83108], branch [skip 7,
  skip 7, skip 7, color 0x52341233ac080, color 0x25ce3a2298583, color 0x4a538a834bd82], skip 7, skip 7, skip 7,
  skip 7, branch [], branch [], branch [], branch [], skip 7], branch [branch [color 0xc129333c1800, color
  0x144a9333c2000, skip 799, color 0x141a9333c1800, color 0x541291b3c2000, skip 799, color 0x4c129333c2000],
  branch [skip 7, color 0x1a3e33013a8a, skip 799, color 0x50128b33c1800, color 0x3183e23193a8a, skip 799, color
  0x24e3e4298203], branch [skip 7, skip 7, color 0x38caa33143800, color 0x541290b3da000, color 0x244e3e2298503,
  color 0x44e3d2298303, color 0x42e3e2498503], skip 799, skip 7, skip 7, skip 7, skip 7, branch [], branch [],
  branch [], skip 799, branch [], skip 7], branch [branch [color 0x64c363a298583, color 0x34c63e2298583, color
  0x3b42a54933800, color 0x15429333c1800, color 0x5d4291b3c2000, color 0x533c2d512a000, color 0x4d429333c2000],
  branch [skip 7, color 0x1b959db288108, color 0x4d901db288108, color 0x541a9333c2180, color 0x581185ba83108,
  color 0x43159dba88108], branch [skip 7, skip 7, color 0x59c1213881c04, color 0x49c2993885304, color
  0x29d91c3881304, color 0x41daa43881904], branch [skip 7, skip 7, skip 7, color 0x4b59193885304, color
  0x5b41213881b04, color 0x135aa13881b04], skip 7, skip 7, skip 7, skip 7, branch [], branch [], branch [],
  branch [], skip 7], branch [branch [color 0x140b63a298583, color 0x44829a3b01404, color 0x3b1aa54933800,
  color 0xd429333c1800, color 0x4b02a13b01c04, color 0x531c2d512a000, color 0x48e3e4298203], branch [skip 7,
  color 0x320e2e2c98203, color 0x2b0e3e2498583, color 0x541a9333c2180, color 0x30e2e2498303, color
  0x20b2e2c98203], branch [skip 7, skip 7, color 0x505b8ae4d3d82, color 0x50c29233c1880, color 0x48e3e2298303,
  color 0x48e3e4298203], branch [skip 7, skip 7, skip 7, color 0x51c29333c1880, color 0x5c8e3e1298203, color
  0x48e3e1298203], skip 7, skip 7, skip 7, skip 7, branch [], branch [], branch [], branch [], skip 7], branch
  [branch [color 0x489bd2d0cbd82, color 0x81bc8d0cbd82, color 0x3b02a54933800, color 0xd029333c2000, color
  0x201bc8d0cbd82, color 0x53042a512b800, color 0x489bcad0cb802], branch [skip 7, color 0x624b2e2e18203, color
  0x5b4e2e2e18203, color 0x23062e2498583, color 0x1b062e2498303, color 0x2cb3e4298203], branch [skip 7, skip 7,
  color 0x501bcac8d3d82, color 0x42e3a13c80a89, color 0x1ce3e2298303, color 0x24e3e4298203], branch [skip 7,
  skip 7, skip 7, color 0x1c833c9298203, color 0x5c863e1298203, color 0x4b9d4a80cbd82], skip 7, skip 7, skip 7,
  skip 7, branch [], branch [], branch [], branch [], skip 7], branch [branch [color 0x20c363a298583, color
  0x94363a298583, color 0x48542b312a000, color 0x10c363a298583], branch [color 0x4d038a8cd3d82, color
  0x1d038a8cd3d82, color 0x48d42b3129800, color 0x4d038a8d4bd82], branch [color 0x648b8aa4d3d82, color
  0x24838aa4d3d82, color 0x4d342a492b800, color 0x1d0b8aa54bd82], branch [color 0xcd2a33143800, color
  0x65b1193b04c04, color 0x5d32a1c933800, color 0x33d2a33143800], branch [color 0xad41333aa000, color
  0x22c63e2498583, color 0xac63e2498583, color 0x4ad42b312a000], branch [], branch [], branch [], branch [],
  branch [], branch []], branch [skip 7, branch [color 0x323dd06252c86, color 0x155b8a8cd3d82, color
  0x16232e2c98203], branch [color 0x4c5a993b05404, color 0x14db8aa4d3d82, color 0x132e3e2298583], branch [color
  0x202b3e2298583, color 0x54c2a33143980, color 0x10362e2c98203], branch [color 0x22b62e2498583, color
  0xab62e2498583, color 0x2b62e2498303], branch [], branch [], branch [], branch [], branch []], branch [skip
  7, skip 7, branch [color 0x64838aa4d3d82, color 0x1b3aba8091b0a, color 0x1d038aa54bd82], branch [color
  0x54c2a33141880, color 0x54c2a33143980, color 0x101e3e2298583], branch [color 0x9359dba88108, color
  0x3835d06252c86, color 0x29e3e2498303], branch [], branch [], branch [], branch [], branch []], branch [skip
  7, skip 7, skip 7, branch [color 0x548aa33143880, color 0x25038ae4d3d82, color 0x104e3e2298583], branch
  [color 0x528c1333aa080, color 0x22ce3e2498583, color 0x2ce3e2498303], branch [], branch [], branch [], branch
  [], branch []], branch [skip 7, skip 7, skip 7, skip 7, branch [color 0x53b29329c2080, color 0x22963e2498583,
  color 0xace3e1618203], branch [], branch [], branch [], branch [], branch []], branch [skip 7, skip 7, skip
  7, skip 7, skip 7, branch [], branch [], branch [], branch [], branch []], skip 7, skip 7, skip 7, skip 7,
  skip 7, skip 7, branch [], branch [], branch [], branch [], branch [], branch [], skip 7]

private def tree42_140 (α : Type) (skip color : Nat → α) (branch : List α → α) : α :=
  branch [(part42_140_0 α skip color branch), skip 799, (part42_140_1 α skip color branch), (part42_140_2 α
  skip color branch), (part42_140_3 α skip color branch), (part42_140_4 α skip color branch), branch [skip 799,
  skip 799, branch [skip 799, skip 799, branch [color 0x43493a2298583, color 0x20c906029a583, skip 7, skip 7,
  color 0x63493a2298583, skip 7], branch [color 0x2b493dca98203, color 0x505a0a8cd3d82, color 0x2b613a2498583,
  color 0x1532ca3159800, color 0x134dba2298583, color 0x4352ca4933800], branch [skip 7, color 0x505a0a8cd3d82,
  color 0x183d213b01c04, color 0x20493a2298583, color 0x104dba2298583, color 0x49da0a84d3d82], branch [skip 7,
  skip 7, color 0x29e13a2498583, color 0x11cdba2298583, color 0x1a13dc298203], branch [skip 7, skip 7, skip 7,
  color 0x25c93a2298583, color 0x495a0a8353d82], skip 7, skip 7, skip 7, skip 7, branch [], branch [], branch
  [], skip 7], skip 799, skip 799, branch [branch [color 0x2b0963ca98203, color 0x4483993b04c04, color
  0x3b1aa54933800, color 0x1d3aca3159800, color 0x531acd5132000, color 0x451c9333aa000], branch [skip 7, color
  0x320906029a583, color 0x2a0906049a583, color 0x559aca315b980, color 0x1a0906029a583, color 0x20906429a583],
  branch [skip 7, skip 7, color 0x505a0ae4d3d82, color 0x4b13e2298583, color 0x4b13dc298203], branch [skip 7,
  skip 7, skip 7, color 0x51c34a312b980, color 0x4b13e1298203], skip 7, skip 7, skip 7, skip 7, branch [],
  branch [], branch [], skip 7], branch [branch [color 0x2b493dca98203, color 0x500a0a8cd3d82, color
  0x2302ca4933800, color 0x1502ca3159800, color 0x2d034a312b800, color 0x4d02ca4133800], branch [skip 7, color
  0x501a0a8cd3d82, color 0x5843a13b01c04, color 0x20493e2298583, color 0x18493e2298583, color 0x4a1e5280d3d82],
  branch [skip 7, skip 7, color 0x59c93e2298583, color 0x31813e2298583, color 0x2493dc298203], branch [skip 7,
  skip 7, skip 7, color 0x5c813d9298203, color 0x4e13d9298203], skip 7, skip 7, skip 7, skip 7, branch [],
  branch [], branch [], skip 7], branch [branch [color 0x2b163ca9da03, color 0xab13dca98203, color
  0x2b163ca98203, color 0x50b3a13b01c04], branch [color 0x1d020a8cd3d82, color 0x15020a8cd3d82, color
  0xc151c9d0a305], branch [color 0x24850ad4a3d82, color 0x49532a312b800, color 0x1c8d0ad4a3d82], branch [color
  0x1354a34929800, color 0x5d34a1c92b800, color 0x33d4a3312b800], branch [color 0x12d49333a9800, color
  0x5ad491b3aa000, color 0x4bd29332da000], branch [], branch [], branch [], branch [], branch []], branch [skip
  7, branch [color 0x50daca4933980, color 0x15020a8cd3d82, color 0x5283993b04c04], branch [color
  0x24860aa4d3d82, color 0x501b5d500e201, color 0x549a0aa4d3d82], branch [color 0x22813e2498583, color
  0x522b4a312b980, color 0x5583a13b01c04], branch [color 0x22813e2498583, color 0x53daca2933980, color
  0x1a813e2498583], branch [], branch [], branch [], branch [], branch []], branch [skip 7, skip 7, branch
  [color 0x14820aa4d3d82, color 0x1d060acd23d82], branch [color 0x5242cb315a180, color 0xa351b1b0a605], branch
  [color 0x52c49333aa180, color 0x2993e2498583], branch [], branch [], branch [], branch []], branch [skip 7,
  skip 7, skip 7, branch [color 0x25060ae4d3d82, color 0x104dbe2298583], branch [color 0x22c93e2498583, color
  0x2c93e2498583], branch [], branch [], branch [], branch []], branch [skip 7, skip 7, skip 7, skip 7, branch
  [color 0x2c93e161da03, color 0x53b2ca2933980], branch [], branch [], branch [], branch []], branch [skip 7,
  skip 7, skip 7, skip 7, skip 7, branch [], branch [], branch [], branch []], skip 7, skip 7, skip 7, skip 7,
  skip 7, skip 7, branch [], branch [], branch [], branch [], branch [], skip 7], branch [skip 799, branch
  [skip 799, skip 799, skip 799, branch [color 0x2c24e3ca98203, color 0x1324e3a298583, color 0x2c24e3a498583,
  color 0x1b24bca298583, color 0x1424e3a298583, color 0x424e3a298583], branch [skip 7, color 0x485b8a9cd1582,
  color 0x6042cb1d0a605, color 0x1824bca298583, color 0x1064ba2298583, color 0x201cba42e0583], branch [skip 7,
  skip 7, color 0x2b64aa2498583, color 0x1364ba2298583, color 0x2a4be4298203], branch [skip 7, skip 7, skip 7,
  color 0x1da4bca298583, color 0x5a4be4298203], skip 7, skip 7, skip 7, skip 7, branch [], branch [], branch
  [], skip 7], skip 799, skip 799, skip 799, branch [branch [color 0x2c64e3ca98203, color 0x1364e3a298583,
  color 0x5c64e3a298583, color 0x2304bca298583, color 0x1c04e3a298583, color 0x464e3a298583], branch [skip 7,
  color 0x481bd298d1582, color 0x205acb298a605, color 0x2064bca298583, color 0x1a0486029a583, color
  0x3843216301c04], branch [skip 7, skip 7, color 0x5e45213b01c04, color 0x1b04ae2498583, color
  0x2304ae2c98583], branch [skip 7, skip 7, skip 7, color 0x1904bca298583, color 0x2104be4298583], skip 7, skip
  7, skip 7, skip 7, branch [], branch [], branch [], skip 7], branch [branch [color 0x22b4e3a298483, color
  0xac4e3ca98203, color 0x2c4e3ca98203, color 0x12c4e3ca98203], branch [color 0x49850ad4b9582, color
  0x48352d4929800, color 0x1034e3a298d83], branch [color 0x64810aa4d3d82, color 0x4c631a3b01404, color
  0x3c4b1a3b01404], branch [color 0x1834bca298583, color 0x5cb521d12b800, color 0x1044e3a298583], branch [color
  0x22b4bca498583, color 0x5c4b243981304, color 0x4ab52d4929800], branch [], branch [], branch [], branch [],
  branch []], branch [skip 7, branch [color 0x1c838a9cd1382, color 0x14838a9cd1582, color 0x54838a9cd1582],
  branch [color 0x64838aa4d1582, color 0x2c03213b01c04, color 0x3c03213b01c04], branch [color 0x1a84bca498583,
  color 0x5cad23312b980, color 0x1284be2498583], branch [color 0x2284bca498583, color 0xa84be2498583, color
  0x1a84be2498583], branch [], branch [], branch [], branch [], branch []], branch [skip 7, skip 7, branch
  [color 0x324ae2c98203, color 0x1324ae2c98203], branch [color 0x5cad23312b980, color 0x1024ae2c98203], branch
  [color 0x5ac51333aa180, color 0x2b4ae2498583], branch [], branch [], branch [], branch []], branch [skip 7,
  skip 7, skip 7, branch [color 0x4d010ae4d3d82, color 0x1054be2298583], branch [color 0x22d4bca498583, color
  0x2d4be2498583], branch [], branch [], branch [], branch []], branch [skip 7, skip 7, skip 7, skip 7, branch
  [color 0x1a94bca498583, color 0xa95cb18aa605], branch [], branch [], branch [], branch []], branch [skip 7,
  skip 7, skip 7, skip 7, skip 7, branch [], branch [], branch [], branch []], skip 7, skip 7, skip 7, skip 7,
  skip 7, skip 7, branch [], branch [], branch [], branch [], branch [], skip 7], skip 799, skip 799, branch
  [skip 799, skip 799, skip 799, skip 799, branch [branch [color 0x2c64e3ca98203, color 0x1364ba2298583, color
  0x50448a8b53d82, color 0x1b64ba2298583, color 0x2464ba2298583, color 0x48c58a8353d82], skip 799, branch [skip
  7, skip 7, color 0x55c48a8b53d82, color 0x2364ba2298583, color 0x4dc30a84d3d82], branch [skip 7, skip 7, skip
  7, color 0x51a4ba2298583, color 0x1e23e4298203], skip 7, skip 7, skip 7, skip 7, branch [], branch [], branch
  [], skip 7], branch [branch [color 0x1ab4ba2298483, color 0x5ac263ca98203, color 0x1ac4e3cae0203, skip 807],
  branch [color 0x2034ba2298d83, color 0x2934ba2298583, color 0x3c611b3b29404], branch [color 0x1834a3a29e583,
  color 0xd058a8cd3d82, color 0xc13649d0a305], branch [color 0x1934ba2298583, color 0x2144ba2298583, color
  0x1544ba2298583], branch [color 0x1ab623a498583, color 0x22c63a2498583, color 0x1c61243981304], branch [],
  branch [], branch [], branch [], branch []], skip 799, branch [skip 7, skip 7, branch [color 0x2834ba229e583,
  skip 799], branch [color 0x59322e2c98203, color 0x1534ae2e18203], skip 799, branch [], branch [], skip 799,
  branch []], branch [skip 7, skip 7, skip 7, branch [color 0x1b50c004a6501, color 0x1d848acb53d82], skip 799,
  branch [], branch [], skip 799, branch []], branch [skip 7, skip 7, skip 7, skip 7, branch [color
  0x3c1246181304, color 0x61c3993b04c04], branch [], branch [], branch [], branch []], skip 799, skip 7, skip
  7, skip 7, skip 7, skip 7, skip 7, branch [], branch [], branch [], skip 799, branch [], skip 7], branch
  [skip 799, skip 799, skip 799, skip 799, branch [branch [color 0x309d42d083d82, color 0x3b40154baa000, color
  0x81d0ad483d82, color 0x53401253ac000, color 0x200d0ad483d82, color 0x489d0ad483d82], skip 799, branch [skip
  7, skip 7, color 0x55980a8cd3d82, color 0x23063e2298583, color 0x2ce3e4298203], branch [skip 7, skip 7, skip
  7, color 0x21863ca298583, color 0x1ce3e4298203], skip 7, skip 7, skip 7, skip 7, branch [], branch [], branch
  [], skip 7], branch [branch [color 0x4c0d0ad483d82, color 0x24050ad483d82, color 0x1c0d0ad483d82, color
  0x12c1e3cac0203], branch [color 0x24850ad483d82, color 0x498d0ad483d82, color 0x33d01333aa000], branch [color
  0x48850ad483d82, color 0x18850ad483d82, color 0x1641e3a2c0583], branch [color 0x648d0aa483d82, color
  0x24850aa483d82, color 0x1c8d0aa483d02], branch [color 0x4b0d0ad483d82, color 0x23050ad483d82, color
  0x1b0d0ad483d82], branch [], branch [], branch [], branch [], branch []], branch [skip 7, branch [color
  0x24850a9c83d82, color 0x5d2b02312b980, color 0x10863e2298583], branch [color 0x4d200a8cd3d82, color
  0x3d180a8cd3d82, color 0x1601be22c0583], branch [color 0x649d0aa483d82, color 0x24850aa483d82, color
  0x3c061a3b01404], branch [color 0x52cb1333aa080, color 0x22863e2498583, color 0xa863e2498583], branch [],
  branch [], branch [], branch [], branch []], branch [skip 7, skip 7, branch [color 0x1d580a8cd3d82, color
  0x12362e2c98203], branch [color 0x24dd0aa483d82, color 0x1cdd0aa483d82], branch [color 0x380b18158b501, color
  0x52c31333aa180], branch [], branch [], branch [], branch []], branch [skip 7, skip 7, skip 7, branch [color
  0x64850aa483d82, color 0x1c850aa483d82], branch [color 0x229e3ca498583, color 0x5a34506052c86], branch [],
  branch [], branch [], branch []], branch [skip 7, skip 7, skip 7, skip 7, branch [color 0x1ad63ca498583,
  color 0x22ce3e2498583], branch [], branch [], branch [], branch []], branch [skip 7, skip 7, skip 7, skip 7,
  skip 7, branch [], branch [], branch [], branch []], skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, branch
  [], branch [], branch [], branch [], branch [], skip 7], skip 799, skip 799, skip 799, skip 799, skip 799,
  branch [branch [branch [color 0x52b663a298483, color 0x22c663a298583, color 0xac663ca98203, skip 807], branch
  [color 0x213663a298583, color 0x2290989d32605, color 0x13663a298583], branch [color 0x35040a8cd3d82, color
  0x1d040a8cd3d82, color 0x64263a298583], branch [color 0x348c0aa4d3d82, color 0x24840aa4d3d82, color
  0x12a44b1d0a605], branch [color 0x18363ca298583, color 0x204663a298583, color 0x2a144b1d0a605], branch [],
  branch [], branch [], branch [], branch []], skip 799, branch [skip 7, skip 7, branch [color 0x5e322e2c98203,
  skip 799], branch [color 0x5b262e2c98203, color 0x14dc0aa4d3d82], skip 799, branch [], branch [], skip 799,
  branch []], branch [skip 7, skip 7, skip 7, branch [color 0x34840aa4d3d82, color 0x12b44b1d0a605], skip 799,
  branch [], branch [], skip 799, branch []], branch [skip 7, skip 7, skip 7, skip 7, branch [color
  0x18563ca298583, color 0x25040ae4d3d82], branch [], branch [], branch [], branch []], skip 799, skip 7, skip
  7, skip 7, skip 7, skip 7, skip 7, branch [], branch [], branch [], skip 799, branch [], skip 7], branch
  [branch [branch [], branch [], branch [], branch [], skip 807, skip 807], branch [branch [], branch [],
  branch [], branch [], branch []], branch [branch [], branch [], branch [], branch [], branch []], branch
  [branch [], branch [], branch [], branch [], branch []], branch [branch [], branch [], branch [], branch [],
  branch []], branch [branch [], branch [], branch [], branch [], branch []], branch [branch [], branch [],
  branch [], branch [], branch []], branch [], branch [], branch [], branch [], branch [], branch [], branch
  []], skip 799, branch [skip 7, skip 7, branch [branch [], branch [], skip 799, skip 799], branch [branch [],
  branch [], branch [], branch []], branch [branch [], branch [], branch [], branch []], skip 799, skip 799,
  branch [], branch [], branch [], skip 799, skip 799, branch []], branch [skip 7, skip 7, skip 7, branch
  [branch [], branch [], branch [], branch []], branch [branch [], branch [], branch [], branch []], skip 799,
  skip 799, branch [], branch [], branch [], skip 799, skip 799, branch []], branch [skip 7, skip 7, skip 7,
  skip 7, branch [branch [], branch [], branch [], branch []], branch [branch [], branch [], branch [], skip
  807], branch [branch [], branch [], branch [], branch []], branch [], branch [], branch [], branch [], branch
  [], branch []], branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 807, branch [branch [], branch [],
  branch [], skip 807], branch [], branch [], branch [], branch [], branch [], branch []], skip 799, skip 799,
  skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, branch [], branch [], branch [], branch [],
  skip 799, skip 799, branch [], skip 7]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 35000000 in
private def checked42_140 := need_of_tree (42,140) tree42_140 (by decide +kernel)

private def tree42_82 (α : Type) (skip color : Nat → α) (branch : List α → α) : α :=
  branch [branch [branch [branch [color 0x922ab33d1800, color 0x10a1ab3153800, color 0x40a13ab151800, skip 7,
  skip 7, color 0x58a9233151800, color 0x30a13ab151800, color 0x30c9b13b0d404, skip 7], branch [skip 3, skip
  15, color 0x29e05b1d02605, skip 7, skip 7, color 0x9e05b1b02605, color 0x1029db1d08605, skip 7], skip 3, skip
  3, skip 15, skip 15, branch [skip 7, skip 7, color 0x3d49b46189384, color 0x59a13ab151a00, color
  0x3d49b13b0d404, skip 15], skip 3, skip 7, skip 7, skip 7, skip 3, branch [], branch [], skip 3, skip 15,
  skip 7], branch [branch [color 0x9b13ab152000, color 0x1389ab3152000, skip 7, skip 7, color 0x598939b152000,
  color 0x51893b312a000, color 0x39893ab152000, skip 7], branch [color 0x40093a3151800, color 0x100a2b3153800,
  skip 7, skip 7, color 0x1009bab152000, skip 482, color 0x38093ab152000, skip 7], branch [color 0xb92b3151800,
  color 0x28b92b3152000, skip 7, skip 7, skip 386, skip 479, color 0x38c12b3152000, skip 7], branch [color
  0x1009bab152000, color 0x18092b3151800, color 0x38093aa931800, color 0x18093a3151800, color 0x5009233129800,
  color 0x30093ab151800, color 0x48093ac131800], branch [skip 7, color 0x32892b4952000, color 0x38b13aa932000,
  color 0x10b1bab152000, skip 482, color 0x34093ab152000, color 0x48b13ac132000], branch [skip 7, skip 7, color
  0x3b092b2952000, skip 386, skip 479, color 0x310aab3152000, color 0x4b092b4152000], branch [skip 7, skip 7,
  skip 7, color 0x54093ab151800, color 0x5a0939b152000, color 0x540923312b800, color 0x4c093ab152000], skip 7,
  skip 7, skip 7, skip 7, branch [], branch [], branch [], branch [], branch [], skip 7], branch [skip 3,
  branch [skip 15, color 0xcd2482019583, skip 7, skip 7, color 0x652482019283, color 0x64d2482019583, skip 7],
  branch [skip 15, color 0x5d409860b2b86, skip 7, skip 7, color 0x58b92b3152180, color 0x3591b13b05404, skip
  7], skip 15, branch [skip 7, color 0x194316329b84, color 0x3994316329b84, color 0x50d93b3129a00, color
  0x3b11b13b2d404, color 0x4e1bac8499582], branch [skip 7, skip 7, color 0x1d96314301b84, color
  0x515abb312a180, color 0x5591b14305384, color 0x159e316304384], branch [skip 7, skip 7, skip 7, color
  0x52593ab15a180, color 0x54593ab159a00, color 0x135e400a3cd01], skip 7, skip 7, skip 7, skip 7, branch [],
  branch [], branch [], branch [], skip 7], branch [skip 3, skip 3, branch [skip 15, skip 15, skip 7, skip 7,
  color 0x53b1aa30d3900, color 0x649d1222e0583, skip 7], skip 15, skip 15, branch [skip 7, skip 7, color
  0x289d1224e0583, color 0x209d1222c8583, color 0x109d1222c8583, color 0x1509c00cbe501], branch [skip 7, skip
  7, skip 7, color 0x5231ba33d2900, skip 482, color 0x1309c00cbe501], skip 7, skip 7, skip 7, skip 7, branch
  [], skip 482, branch [], branch [], skip 7], branch [skip 3, skip 3, skip 3, skip 15, skip 15, skip 15,
  branch [skip 7, skip 7, skip 7, skip 386, skip 479, color 0x1361b16105384], skip 7, skip 7, skip 7, skip 7,
  skip 386, skip 479, branch [], branch [], skip 7], skip 3, skip 3, skip 3, skip 3, skip 15, skip 15, skip 15,
  skip 15, branch [skip 7, skip 7, skip 7, skip 7, branch [color 0x53b1baa9b2100, color 0x53b13aa932180, color
  0x5bb12b2953a00], branch [], branch [], branch [], branch [], skip 15], skip 3, skip 7, skip 7, skip 7, skip
  7, skip 7, skip 3, branch [], branch [], branch [], branch [], skip 3, skip 15, skip 7], skip 2, skip 95,
  branch [skip 2, branch [branch [color 0x10ba2b33c9800, color 0x58b42a3149800, color 0x43b22c3149800, skip 7,
  skip 7, skip 383, skip 383, skip 7], branch [skip 3, skip 15, color 0x59bcb13901c04, skip 7, skip 7, color
  0x51bcb13b01c04, color 0x31d4b13b01c04, skip 7], skip 3, skip 3, skip 15, skip 15, branch [skip 7, skip 7,
  color 0x453cb46181384, skip 383, skip 15], skip 3, skip 7, skip 7, skip 7, skip 3, skip 383, skip 3, skip 15,
  skip 7], branch [branch [color 0x410a3b33d1800, skip 98, skip 7, skip 7, skip 383, skip 98, color
  0x398a3b3151800, skip 7], branch [color 0x5b8a3b3151800, color 0x143a2b3151800, skip 7, skip 7, skip 383,
  skip 383, skip 7], skip 98, branch [color 0x58c3a3151800, skip 98, color 0x3d8c3a2931800, skip 383, skip 98,
  skip 383, color 0x4d8c3a4131800], branch [skip 7, color 0x1c34aa3151800, color 0x3c34ba2931800, skip 383,
  skip 383, skip 383], skip 98, branch [skip 7, skip 7, skip 7, skip 383, skip 98, skip 383], skip 7, skip 7,
  skip 7, skip 7, skip 383, skip 98, skip 383, skip 383, skip 7], branch [skip 3, branch [skip 15, color
  0x5c1cb14081b84, skip 7, skip 7, skip 383, color 0x341cb13b09c04, skip 7], skip 98, skip 15, branch [skip 7,
  color 0x522c92ac98203, color 0xa938158cd01, skip 383, color 0x20a938150ce01, skip 407], skip 98, branch [skip
  7, skip 7, skip 7, skip 383, skip 98, color 0x139cb46309384], skip 7, skip 7, skip 7, skip 7, skip 383, skip
  98, branch [], branch [], skip 7], branch [skip 3, skip 3, branch [skip 15, skip 15, skip 7, skip 7, skip
  383, skip 7], skip 15, skip 15, branch [skip 7, skip 7, color 0x2c9d962498583, skip 383, skip 114], branch
  [skip 7, skip 7, skip 7, skip 383, skip 383], skip 7, skip 7, skip 7, skip 7, skip 383, skip 383, skip 383,
  skip 7], skip 98, skip 3, skip 3, skip 3, skip 3, skip 15, skip 15, skip 15, skip 15, branch [skip 7, skip 7,
  skip 7, skip 7, branch [skip 383, skip 98], skip 383, skip 98, skip 383, skip 15], skip 3, skip 7, skip 7,
  skip 7, skip 7, skip 7, skip 3, skip 383, skip 98, skip 383, skip 3, skip 15, skip 7], skip 2, skip 2, branch
  [branch [branch [color 0xc193b33d1800, color 0x3410b94bd2000, color 0x3c10ab33d2000, skip 383, skip 383, skip
  383, color 0x4c10bb33d2000], skip 2, skip 95, skip 2, skip 7, skip 2, skip 7, skip 2, skip 383, skip 2, skip
  95, skip 2, branch [], skip 7], branch [branch [color 0xd993b33d2000, color 0x15b8bb3152000, color
  0x3d90ab33d2000, skip 383, skip 383, skip 383, color 0x45b8bb3152000], branch [skip 7, color 0x103b3a3151800,
  color 0x1843ab3151800, skip 383, skip 383, skip 383], branch [skip 7, skip 7, color 0x3ac12b33d2000, skip
  383, skip 383, skip 383], branch [skip 7, skip 7, skip 7, skip 383, skip 383, skip 383], skip 7, skip 7, skip
  7, skip 7, skip 383, skip 383, skip 383, skip 383, skip 7], skip 2, skip 95, skip 2, branch [branch [skip
  383, skip 383, skip 383, skip 383], skip 2, skip 95, skip 2, branch [skip 383, skip 2, skip 95, skip 2], skip
  383, skip 2, skip 95, skip 2, skip 383, branch []], branch [skip 7, branch [skip 383, skip 10, skip 383],
  branch [skip 383, skip 103, skip 383], branch [skip 383, skip 106, skip 383], branch [skip 383, skip 383,
  skip 383], skip 383, skip 383, skip 383, skip 383, skip 383], skip 2, skip 95, skip 2, branch [skip 7, skip
  7, skip 2, skip 7, skip 2, skip 383, skip 2, skip 95, skip 2, skip 383], skip 7, skip 7, skip 2, skip 7, skip
  2, skip 7, skip 383, skip 2, skip 95, skip 2, skip 383, skip 383, skip 7], branch [skip 3, branch [skip 15,
  branch [skip 7, color 0x43d9b160a9b84, color 0x2505ba028cd01, skip 383, skip 383, color 0x1025c00abcd01],
  branch [skip 7, skip 7, color 0x51a012b0d9b8a, skip 383, skip 383, color 0x1341b160a9b84], branch [skip 7,
  skip 7, skip 7, skip 383, skip 383, color 0x42d218645ab86], skip 7, skip 7, skip 7, skip 7, skip 383, skip
  383, skip 383, branch [], skip 7], skip 2, skip 95, skip 2, skip 15, branch [skip 7, branch [skip 383, skip
  10, color 0x228db8150ce01], branch [skip 383, skip 103, color 0x200aba150ce01], branch [skip 383, skip 106,
  color 0x230ab8150ce01], branch [skip 383, skip 383, skip 383], skip 383, skip 383, skip 383, branch [], skip
  407], skip 2, skip 95, skip 2, branch [skip 7, skip 7, skip 2, skip 7, skip 2, skip 383, skip 2, skip 95,
  skip 2, branch []], skip 7, skip 7, skip 2, skip 7, skip 2, skip 7, skip 383, skip 2, skip 95, skip 2, branch
  [], branch [], skip 7], branch [skip 3, skip 3, branch [skip 15, skip 15, branch [skip 7, skip 7, color
  0x14b1ce5298203, skip 383, skip 383], skip 6, skip 7, skip 7, skip 7, skip 6, skip 383, skip 6, skip 383,
  skip 7], branch [skip 15, skip 15, branch [skip 7, skip 7, color 0x504c3ac899582, skip 383, skip 383], skip
  99, skip 7, skip 7, skip 7, skip 7, skip 383, skip 99, skip 383, skip 7], branch [skip 15, skip 15, branch
  [skip 7, skip 7, color 0x201cbacc51582, skip 383, skip 383], skip 102, skip 7, skip 7, skip 7, skip 7, skip
  383, skip 102, skip 383, skip 7], skip 15, skip 15, branch [skip 7, skip 7, skip 18, skip 18, branch [skip
  383, skip 18], skip 383, skip 18, skip 383, skip 18], branch [skip 7, skip 7, skip 7, skip 111, branch [skip
  383, skip 111], skip 383, skip 111, skip 383, skip 111], branch [skip 7, skip 7, skip 7, skip 7, branch [skip
  383, skip 114], skip 383, skip 114, skip 383, skip 114], branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip
  383, skip 383, skip 383, skip 383], skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 7], skip 2, skip 95, skip 2, skip 3, skip 3, skip 3, skip 2, skip 3, skip 2,
  skip 15, skip 15, skip 15, skip 2, skip 15, skip 2, branch [skip 7, skip 7, skip 7, skip 2, skip 7, skip 2,
  branch [skip 383, skip 2, skip 95, skip 2], skip 383, skip 2, skip 95, skip 2, skip 383, skip 15], skip 3,
  skip 7, skip 7, skip 7, skip 2, skip 7, skip 2, skip 7, skip 3, skip 383, skip 2, skip 95, skip 2, skip 383,
  skip 3, skip 15, skip 7]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 35000000 in
private def checked42_82 := need_of_tree (42,82) tree42_82 (by decide +kernel)

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1.H4 := by
  intro key h
  rw [group4_eq] at h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl
  · exact checked42_648
  · exact checked42_140
  · exact checked42_82
