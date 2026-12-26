import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2

/-! Check the finite inside-star colorings. -/

open OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2

namespace E19InsideZeroBalanced

private def part52_194_0 (α : Type) (skip color : Nat → α) (branch : List α → α) : α :=
  branch [skip 15, skip 15, branch [color 0x132042809da03, color 0x1823c83043982, color 0x183e4b243d82, color
  0xb202b829c203, color 0x4824d83043982, color 0x84a603043982, skip 7, skip 7, color 0x284a100843982, color
  0x51c244b483d82, color 0xb202e029c203, color 0x43a5d10309c04, color 0x3ba5d10309c04, color 0x6098e1905201,
  color 0x403a283045182, color 0x384a580845182, color 0x3b20a8029c203, skip 1648, color 0x4b202e009c203, color
  0x5dc3bb30ca100, skip 577, color 0x35c3bb30ca100, color 0x5940bb304a180, color 0x4940c3314a380, color
  0x4843bb30ca100, skip 1746, color 0x2940c3314a380, color 0x5930c3b94a300, color 0x5c13b30ca400, color
  0x45c3bb30ca100, color 0x43413b10ca180, color 0x4118c3314ba00, color 0x439891d30285, color 0x45b143a8ca300],
  branch [color 0x464b8e0135201, color 0x514be10130d01, color 0x28394b243d82, color 0x360d8a0134d01, color
  0x36493e0530a01, color 0xac214b483d82, skip 7, skip 7, skip 7, color 0x42c214b483d82, color 0x2a9a143403d82,
  color 0x62a1940c03d82, color 0x22a414b483d82, color 0x16598a0094d01, color 0x2aba143404d82, color
  0x11c90a01b2d01, color 0x22ba143084d82, color 0x2ac214b483d82, color 0x585bbb30ca100, skip 577, color
  0x305bbb30ca100, color 0x5cb083b052180, color 0x4858b4314a380, color 0x485933b40a180, color 0x2858b4314a380,
  color 0x42a414b483d82, color 0x1a8214b4c3802, color 0x405bbb30ca100, color 0x40593b10ca180, color
  0xe290a0534a81, color 0x2c214b483d82, color 0x40313c28ca300], branch [skip 357, color 0x135a0100a9c04, color
  0x655a190328c04, skip 7, skip 7, skip 7, skip 7, color 0x501bd29a03d82, color 0x6023d40c03982, color
  0x14402a2098583, color 0x59c8b4293a480, color 0x403a2c3c85182, color 0x3823dc0c05182, color 0x45be55130a01,
  color 0x24d8b3b1cc100, color 0x49202e009c203, color 0x5cd8b431ba100, skip 577, color 0x64b0b3b1ca100, color
  0x4b0b3b14a180, color 0x49d8b4314a380, color 0x3858cb31ba100, color 0x5bd8cb313a180, color 0x49d8cb313c200,
  color 0x59b0bc394a300, color 0x1a541c03d82, color 0x44d8b431ba100, color 0x44d8bb314a180, color
  0x142be2210d281, color 0x150891db0285, color 0x41b0cba95a300], branch [color 0x35138a10b6501, color
  0x35133a138e501, color 0x53138a01b6501, color 0x42a628101c203, skip 7, skip 7, skip 7, skip 7, skip 7, color
  0x5c20429098203, color 0x65138a14b6501, color 0x510e215b0d01, color 0x4d593a13b0d01, color 0x2d5be111b0d01,
  color 0x513e215b0d01, color 0x21dbbb30cc100, color 0x59d8b4343a100, skip 577, color 0x31dbbb30ca100, color
  0x1b0b3b14a180, color 0x3d8b431ba100, color 0x49d8b4313a180, color 0x49d8b4313ca00, color 0x5c20429098203,
  color 0x42a02c9098203, color 0x41d8b4343a100, color 0x41d8bb314a180, color 0x4420429098203, color
  0xd13e21030d01, color 0x41b3bc28ca300], branch [color 0x350b8e0132501, color 0x4050891a82605, color
  0x35261938adc04, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, color 0x14402a2098583, color 0x13d9e08092501,
  color 0x4d5bbe010a501, color 0x29dbe20130d01, color 0x455be20130d01, color 0x2058b3b1cc100, color
  0x4c202e1098203, skip 577, color 0x5830b3b1ca100, color 0x30b3b14a180, color 0x4858b4314a380, color
  0x4858b4313a180, color 0x4858b4313ca00, color 0x50a6513b09c04, color 0x44202c9098203, color 0x4058b431ba100,
  color 0x4058bb314a180, color 0xd2be20130a81, color 0x2850891d82605, color 0x4030bc294a300], branch [color
  0x6003e4d243d82, color 0x24402a1098583, color 0x34402a1098583, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7,
  skip 7, color 0x3d8e21c90d01, color 0x4003acba45582, color 0x13d92a29b0d01, color 0x20ba64bc84582, color
  0x20de33b1cc100, color 0x4a202e1098203, color 0x5ade33b18a100, color 0x60b633b1ca100, color 0x1b0b3b14a180,
  color 0xbd8b4314a380, color 0xde33b1ca100, color 0x38de33b14c200, color 0x24402a1098583, color 0x42202c9098203,
  color 0x40de3431ba100, color 0x41dbbb310a180, color 0x2140424098283, color 0x41402a2098583, color
  0x40b3bc294a300], branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, color
  0x4b58ba5930d01, color 0x13590a58b2d01, color 0x358e25930d01, color 0x224bb430d3900, color 0x4926503a89404,
  color 0x5a5bbb30ca100, skip 577, color 0x325bbb30ca100, color 0x4a30b4303a180, color 0x4a58b4314a380, color
  0x25bb430ca100, color 0x4a48b4313a180, color 0x4923b430dba00, skip 741, color 0x22402bc098583, color
  0x425bbb30ca100, color 0x4258b3b14a180, color 0x45a043a098283, color 0x5da02bc098203, color 0x4233bc28ca300],
  branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, color 0x283a5c0c05182, color
  0x235e5100a9c04, color 0x4da3bb30d4100, color 0x4c202e009c203, color 0x5a58b4343a100, skip 577, color
  0x325bbb30ca100, color 0x230b3b14a180, color 0x4a58b4314a380, color 0x25bbc38b2100, color 0x5a58b3b14a180,
  color 0x392133b0cc200, color 0x29d8b4314a380, color 0x1a2c1c03d82, color 0x4258b4343a100, color
  0x4258bb314a180, color 0xb293a2530a81, color 0x451891a30285, color 0x4233bc28ca300], branch [skip 7, skip 7,
  skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, color 0x15596201b0d01, color 0x25bb430cb900,
  color 0x4b202e2098583, color 0x258b4343c900, skip 577, color 0x5a3083b04c180, color 0x4e58b4314a380, color
  0x3a5bb4310b980, color 0x258b4313ca00, color 0x926513809c04, color 0x43202ca098583, color 0x425bb430cb900,
  color 0x425bbb30cc180, color 0xd296201b0a81, color 0x151891db0285, color 0x435bbc28ca300], branch [skip 7, skip
  7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, color 0x48a0b3b054100, color
  0x4c202e2098583, color 0x58d8b4303a100, skip 577, color 0x60b0b3b04a100, color 0x48d8b43102380, color
  0x38d883303a100, color 0x38a0b3b04c200, color 0x28d8b43102380, color 0x311a6000c3d82, color 0x40d8b4303a100,
  color 0x40d8bb3102180, color 0x294064820bd82, color 0xc264e103d82, color 0x40b0bc284a300], skip 7, skip 7, skip
  7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, branch [color 0xa5bb4344b900, skip
  577, skip 1636, color 0x4bd8b3b44a100, skip 1648, color 0x2bd8b3b1ca100, color 0x235bbb30ca100, skip 7, skip 7,
  skip 7, skip 7], branch [color 0x30dbbb344a100, color 0xdbbb314a180, color 0x3d8b4343a100, color
  0xbd8b4313a180, color 0x38d934344ba00, color 0xca6503b09404, skip 7, skip 7, skip 7, skip 7], branch [color
  0x1db0b3b04a100, color 0x4bd8b3b44a100, color 0x2bd8b1b43a100, color 0x4bd8b4343a100, color 0x35dbbc38b2100,
  skip 7, skip 7, skip 7, skip 7], skip 577, branch [color 0x3b5bbb30ca100, color 0x4e30b3b15a180, color
  0x3e30b3b44a100, color 0x2e30b3b1ca100, skip 7, skip 7, skip 7, skip 7], branch [color 0x4830b3b14a180, color
  0x39b083b04a100, color 0x3830b3b14a180, color 0x2830b3b14a180, skip 7, skip 7, skip 7, skip 7], branch [color
  0xcdbbc38b2100, color 0x44d8b3b14a180, color 0x3c98b4314ba00, color 0x44d8b4314a380, color 0x43b3bc28ca300],
  branch [skip 7, color 0x4058b1b43a100, color 0x3818b3b44a100, color 0x405bbc38b2100, color 0x4033b428ca100],
  branch [skip 7, skip 7, color 0x3c98b3b15a180, color 0x3ad8b3b14a180, color 0x44b0b3a95a180], branch [skip 7,
  skip 7, skip 7, color 0x3cd8b4313ca00, color 0x43b133a8cc200], branch [skip 7, skip 7, skip 7, skip 7, color
  0x43b0bc294a300], branch [skip 7, skip 7, skip 7, skip 7, skip 7], skip 7, skip 7, skip 7, skip 7, skip 7, skip
  7]

private def part52_194_1 (α : Type) (skip color : Nat → α) (branch : List α → α) : α :=
  branch [skip 15, skip 15, branch [color 0x5613091184a01, color 0x26490601b0a01, color 0x1c3dc3213c82, color
  0x19605d3243c82, color 0x5349621180d01, color 0xe105c324b982, skip 7, skip 7, color 0x3e490a2186501, color
  0x41c0543213c82, color 0x6342941a03c82, color 0x6341940a03c82, color 0x66490d5186201, color 0x6108e1d04a01,
  color 0x41b82c3215482, color 0x3b405c1a15482, color 0x1649565180a01, skip 479, color 0x49c2943203d82, color
  0x5d93bb30c2100, skip 577, color 0x49c4943203d82, color 0x133bb30c2180, color 0x6160c33152380, color
  0x4813bb30c2100, skip 1746, color 0x2960c33152380, color 0x5429891930285, color 0x5c13b30d2400, color
  0x459433b0d2100, color 0x43413b10d2180, color 0x4160c33153a00, color 0x44dc3213982, color 0x45b143a8d2300],
  branch [color 0x4613e1118ca01, color 0x511b8a0134d01, color 0x3e496211b0d01, color 0x35990a10b4d01, color
  0x36493a11b0d01, color 0x46496211b0d01, skip 7, skip 7, skip 7, color 0x411e626130d01, color 0x62c2143483d82,
  color 0x114e6261b0d01, color 0x56496211b0d01, color 0x610e111b0d01, color 0x5e493a11b0d01, color
  0x5e496211b0d01, color 0x6496211b0d01, color 0x14130a103cd01, color 0x5c93bb30d2100, skip 577, color
  0x14610a11b4d01, color 0x4e0b3b152180, color 0x493bb30d2100, color 0x4be0b43152180, color 0x2be0b4314a380,
  color 0x64b13c38d2300, color 0xc490a11b3d01, color 0x4493bb30d2100, color 0x44e13b10d2180, color
  0xe496211b0a81, color 0xe19621030d01, color 0x44b13c28d2300], branch [skip 357, color 0x5413e1118ca01, color
  0x11da018309404, skip 7, skip 7, skip 7, skip 7, color 0x6419633d0ca01, color 0x501b940a03982, color
  0x641b8d5134a01, color 0x409e09d14a01, color 0x402b943a05182, color 0x1843943a05182, color 0x4190d55b4a01, skip
  479, color 0x4c482e1098203, color 0x5ce0b3b1d2100, skip 577, color 0x14402c9098203, color 0x4e0b3b152180, color
  0x61e0cb3152380, color 0x3860cb31ba100, color 0x4be0b3b152180, color 0x3960cb31d3a00, color 0x5332013809c04,
  color 0xc1963bd0ca01, color 0x44e0b3b1d2100, color 0x44e0bb3152180, color 0xc490a21b5281, color
  0x2941a90532085, color 0x41b0cba952300], branch [color 0x35190a10b4d01, color 0x5313b9118ca01, color
  0x43138911b4d01, skip 7, skip 7, skip 7, skip 7, skip 7, color 0x65138911b2501, color 0x65138911b4d01, color
  0x5118910b4d01, color 0x4d193a13b0d01, color 0x154b623990d01, color 0x5138911b4d01, skip 479, color
  0x59e3bb30d2100, skip 577, color 0x65138911b4d01, color 0x1e0b3b152180, color 0x1e0b3b452100, color
  0x49e0b3b152180, color 0x39e0b43153a00, color 0x61b0bc3952300, color 0xd1b61390cd01, color 0x41e3bb30d2100,
  color 0x41e0bb3152180, color 0xd130911a4a81, color 0xd190a1034d01, color 0x41b3bc28d2300], branch [color
  0x31938a00b4d01, color 0x32190e03b4a01, color 0x51cbe1010a501, color 0x351be2010cd01, skip 7, skip 7, skip 7,
  skip 7, skip 7, skip 7, color 0x651b8a0134d01, color 0x19938a00b4d01, color 0x4d193a038cd01, color
  0x1cb9943a05582, color 0x13990a05b4d01, skip 479, color 0x251be3010cd01, skip 577, color 0x651be20130d01, color
  0x60b3b152180, color 0x6060b43152380, color 0x4860b3b152180, color 0x3860b43153a00, color 0x4d1be2010cd01,
  color 0xd1be2010bd01, color 0x4060b3b1d2100, color 0x4060bb3152180, color 0xbc90a01b5281, color 0xd1be2010cd01,
  color 0x4030bc2952300], branch [color 0x6043945263d82, color 0x24482a1098583, color 0x2bc96211b0d01, skip 7,
  skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, color 0x3988a1d94d01, color 0x402be43a15582, color
  0x1843e43a15582, color 0x20c3943c85582, skip 479, color 0x4a482e1098203, color 0x5ae0b3b1d2100, color
  0x12402c9098203, color 0x1e0b3b152180, color 0xbe0b43152380, color 0x3e0b431d2100, color 0x38e13431d3a00, color
  0x24482a1098583, color 0x22482c9098583, color 0x408e33b1d2100, color 0x41e0bb3152180, color 0x4128422098283,
  color 0x41482a2098583, color 0x40b3bc2952300], branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7,
  skip 7, color 0x4b18ba5930d01, color 0x183c14d204582, color 0x3188a5934d01, skip 479, color 0x4b482ba098583,
  color 0x5a63bb30d2100, skip 577, color 0xa30bc515a300, color 0x260b3b152180, color 0x6260b43152380, color
  0x263bb30d2100, color 0x4a60b3b152180, color 0x3ca0b43153a00, skip 741, color 0x22482bc098583, color
  0x4263bb30d2100, color 0x4260bb3152180, color 0x432843a098283, color 0x5b482bc098203, color 0x4233bc28d2300],
  branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, color 0x382c149a04582, color
  0x33965518ca01, skip 479, color 0x35b010489c04, color 0x5a63bb30d2100, skip 577, color 0x14482c809c203, color
  0x230d3313a180, color 0x6260b43152380, color 0x263bb30d2100, color 0x4a50b4313a180, color 0x39213430d3a00,
  color 0x29e0b43152380, color 0x31402c0213982, color 0x4263bb30d2100, color 0x4260bb3152180, color
  0xb390a21b4a81, color 0x2941a90532085, color 0x4233bc28d2300], branch [skip 7, skip 7, skip 7, skip 7, skip 7,
  skip 7, skip 7, skip 7, skip 7, skip 7, color 0x5496211b0d01, skip 479, color 0x131362100cd01, color
  0x5a63b430d3900, skip 577, color 0x260b43153980, color 0x263b430d3900, color 0x3a60b43153980, color
  0x3e20b43153a00, color 0x29e0b43152380, color 0xd490a11b3d01, color 0x460bbb3452100, color 0x4263bb30d4180,
  color 0xd496211b0a81, color 0xd190a1034d01, color 0x4633bc28d2300], branch [skip 7, skip 7, skip 7, skip 7,
  skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 479, color 0x495b183809404, color 0x58e0b3b052100,
  skip 577, color 0x1404a8209c583, color 0x60e0b43102380, color 0x38e083303a100, color 0x38a0b43103a00, color
  0x28e0b43102380, color 0x18c0640213d82, color 0x40e0b3b052100, color 0x40e0bb3102180, color 0x28c0140263d82,
  color 0x9464e203d82, color 0x40b0bc2852300], skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7,
  skip 7, skip 7, skip 7, skip 7, skip 479, branch [color 0xb3bb3152180, color 0x3e0b4343a100, color
  0xbe0b4313a180, color 0x38e1343453a00, color 0x36482ca098583, skip 7, skip 7, skip 7, skip 7], branch [color
  0x35e3b430d2100, color 0x1de0b3b052100, color 0x3de3bb30d2100, color 0x2be0b3b152180, color 0x3d90b3b452100,
  color 0x35e3bb38d2100, skip 7, skip 7, skip 7, skip 7], skip 577, branch [color 0x5b3bb30d2100, color
  0xb60b3b152180, color 0x38e0b43153a00, color 0x28b0bc3952300, skip 7, skip 7, skip 7, skip 7], branch [color
  0x6060b3b152180, color 0x39b083303a100, color 0x3860b3b152180, color 0x2860b3b152180, skip 7, skip 7, skip 7,
  skip 7], branch [color 0xbe3bb30d2100, color 0x4660b3b152180, color 0x3e60b43153a00, color 0x4660b43152380,
  color 0x43b3bc28d2300], branch [skip 7, color 0x406093313a180, color 0x3860b3b452100, color 0x4063bb30d2100,
  color 0x3063b428d2100], branch [skip 7, skip 7, color 0x1be0b1b153a00, color 0x3ae0b3b152180, color
  0x34e0b3a952180], branch [skip 7, skip 7, skip 7, color 0x43e13430d3a00, color 0x43613428d3a00], branch [skip
  7, skip 7, skip 7, skip 7, color 0x43b0bc2952300], branch [skip 7, skip 7, skip 7, skip 7, skip 7], skip 7,
  skip 7, skip 7, skip 7, skip 7, skip 7]

private def part52_194_2 (α : Type) (skip color : Nat → α) (branch : List α → α) : α :=
  branch [branch [color 0x5363891085201, color 0x51630601b8a01, color 0x4533e11300a01, skip 7, skip 7, skip 784,
  skip 784, color 0x539ac5b205482, color 0x593046009aa03, color 0x6563511480a01, color 0x561891086201, color
  0x563391380a01, color 0x3900c28a98203, color 0x3ab3dc0a05182, color 0x4563511580a01, color 0x5638915b6201, skip
  479, skip 1648, color 0x126331100d201, skip 577, color 0x143044809aa03, color 0x5563091183201, color
  0x193bb3142180, color 0x3193c330dba00, color 0x4b844331ba100, skip 1746, color 0x4d33e11300a01, color
  0x193bb315a400, color 0x42b02e1098203, color 0x4193bb315a180, color 0x4193c3315ba00, color 0xd63891036201,
  color 0x419443a95a300], skip 784, branch [color 0x601be4324bd82, color 0x4230429098203, color 0x4863dc324b982,
  skip 7, skip 7, skip 784, skip 784, skip 784, skip 784, skip 784, color 0x3e08e1c85201, skip 784, color
  0x181be43a35482, skip 784, color 0x209ce43385582, color 0x3e10a24b6501, skip 479, skip 784, color
  0x329be43203c82, color 0x58dc4331ba100, color 0x481be4324bd82, color 0x30dc4331ba100, color 0x9443313a180,
  color 0x3093c3315ba00, skip 784, skip 784, color 0x14302a2098583, skip 784, skip 784, skip 784, skip 784, skip
  784, color 0x409443a95a300], branch [skip 7, skip 7, skip 784, skip 784, color 0x393443525bc80, color
  0x8b02bda98203, color 0x153660e085201, color 0x1360d65480a01, skip 373, color 0xdb02b829c203, color
  0x2b16013809c04, color 0x360d65d30a01, color 0x53160d8bd201, skip 479, skip 1648, color 0x4dc02ba098303, color
  0x5a5bbc5432100, skip 577, color 0x5a1443d15a300, color 0x325bbc5432100, color 0x213bb3142180, skip 609, color
  0x621443315a380, color 0x4a03bc3c32100, skip 1746, skip 741, color 0x213bb315a400, color 0x425bbc5432100, color
  0x4213bb315a180, color 0x4493c3315ba00, color 0x153662603d081, color 0x421443a95a300], branch [skip 7, skip 7,
  skip 784, skip 784, skip 784, color 0x1536636300a01, color 0x5c3042a098583, color 0x5536611480a01, color
  0x531e09881201, color 0x4c3042a098583, color 0x3834dc0a05182, color 0x3c30c0049aa03, color 0x5216215b0d01, skip
  479, skip 1648, color 0x13630e103d201, color 0x5400c2a298303, skip 577, color 0x54160100a9c04, color
  0x593bb3142180, color 0x3213c330dba00, color 0x4d83bc3c32100, skip 1746, color 0x299443315a380, color
  0x593bb315a400, color 0x443062a098583, color 0x4593bb315a180, color 0x4213c3315ba00, color 0xd36611038a01,
  color 0x431443a95a300], branch [skip 7, skip 7, skip 784, skip 784, skip 784, color 0x65630201b8d01, skip 784,
  color 0x11b60504b8a01, color 0x1d608605b0a01, color 0x1816093b29c04, color 0x4016533189404, color
  0x30b0a802c1a03, color 0x5310221b8d01, skip 479, skip 1648, color 0x55300301b8a01, color 0x103bb345a100, skip
  577, color 0x14302c80c1a03, color 0x301443b102180, color 0x32014330dba00, color 0x4d9ccc3203d82, skip 1746,
  color 0x4483dc314b982, color 0x34b05c024b982, color 0x4103bb345a100, color 0x4203bb315c180, color
  0x4203c3315ba00, color 0xd600601b0a01, color 0x430443a95a300], branch [skip 7, skip 7, skip 784, skip 784, skip
  784, skip 784, skip 784, color 0x1436655480a01, color 0x431e09885201, color 0x291ce43083d82, color
  0x191ce43083d82, color 0x39305c0a4d182, color 0x4316225b8d01, skip 479, skip 1648, color 0x489ae43103d82, color
  0x191ce43083a02, skip 577, color 0x491ce43083d82, color 0x21605c30cb982, color 0x3090c33103a00, color
  0x22b004809ad83, color 0x485bbc3c32100, color 0x409be43103c82, color 0x3134e41883d82, color 0x291ce43083a02,
  color 0x41593b3402180, color 0x291864020bc82, color 0xc36626538801, color 0x431443a85a300], skip 7, skip 7,
  skip 784, skip 784, skip 784, skip 784, skip 784, skip 784, branch [skip 479, skip 1648, color 0x50618b1886201,
  color 0x1060b61d00a01, skip 577, color 0x41c6513b09804, color 0x4b5bbc2c32100, color 0x4b5933ac02180, skip 617,
  color 0x4061891085201, color 0x5060861d30a01, skip 1746, color 0x50618e1885201, color 0x4b1443a932580, color
  0x413bb2942580, color 0x10618e1885201, color 0x5c13bb2942180, color 0x4193c3295ba00, skip 749], skip 784,
  branch [skip 479, skip 1648, color 0x48c02e2298303, color 0x3ae1891d30285, skip 577, color 0x635bbc2c32100,
  color 0x5813bb2902180, color 0x21c65300a9184, color 0x23b0428298d83, color 0x2bb4cc1a05582, skip 1746, color
  0xc56130309c04, color 0x5b1443a95a300, color 0x1ae1890532285, color 0x43b0288a98203, color 0x193c3295ba00,
  color 0x413bb295a400], skip 784, branch [skip 479, skip 784, color 0x50635255b8801, color 0x5933bb2842100, skip
  577, color 0x5ad9439402300, color 0x3133bb2842100, color 0x2b14390db200, skip 784, skip 784, skip 784, color
  0x2ab1431182380, color 0x32d9431402380, skip 784, skip 784, skip 784, skip 784], branch [skip 479, skip 784,
  color 0x50630a213e001, color 0x59b3bb28c2100, skip 577, color 0x990c3a95a300, color 0x31b3bb28c2100, color
  0x1b13b28c2180, skip 784, skip 784, skip 784, color 0x2990c3315a380, color 0x3190c3295a380, skip 784, skip 784,
  skip 784, skip 784], skip 479, skip 784, branch [color 0x5482dc324b982, color 0x93bb3142180, skip 609, color
  0x4883bc3c32100, skip 1746, color 0x5e402ca098303, color 0x44c02e2098303, color 0x4093bb315a180, color
  0x4093c3315ba00, color 0x409443a95a300], branch [color 0x15402ca098303, color 0x35dc41b03a100, skip 609, color
  0x65dbbc3c32100, skip 1746, color 0x35dbbc3c32100, color 0x593bb315a400, color 0x1413bb3142180, color
  0x4593c3315ba00, color 0x459443a95a300], skip 577, branch [skip 784, skip 784, color 0x2d9443b95a300, color
  0xd93bb315a400, color 0x4593bb315a180, color 0x4593c3315ba00, color 0x41402ca098303], branch [skip 784, skip
  784, color 0x2b5bbb31c2100, color 0x313bb315a400, color 0x1313bb3142180, color 0x4313c3315ba00, color
  0x63dba01244a86], branch [skip 784, skip 784, color 0x2813bb3142180, skip 784, skip 784, color 0x1813b1b143a00,
  color 0x4313bc305a180], branch [skip 784, skip 784, skip 784, skip 609, skip 784, skip 784, skip 784, skip
  617], skip 784, skip 784, skip 784, branch [skip 784, skip 784, skip 784, skip 784, color 0x429443315a380],
  branch [skip 784, skip 784, skip 784, skip 784, color 0xcb6626538801], skip 784, skip 784, skip 784, skip 784,
  skip 784, branch []]

private def part52_194_3 (α : Type) (skip color : Nat → α) (branch : List α → α) : α :=
  branch [branch [skip 357, color 0x5463e101b0a01, color 0x103a54b084182, skip 7, skip 7, skip 7, color
  0x285b940a03982, color 0x3c63611538a01, color 0x603a548c84182, color 0x1463e55489201, color 0x460e11530a01,
  color 0x4c63b91530a01, color 0x5c63e11530a01, color 0x383a548c84182, color 0x463e55589201, color
  0x5c23e11530a01, color 0x24e3bb31cc100, color 0x456309103d201, color 0x5ce3bb31ca100, skip 577, color
  0x503a54b484182, color 0x34e3bb31ca100, color 0x34e13c304a180, color 0x3148cb31dba00, color 0x4863bb31ca100,
  color 0x5ce3bb314a180, color 0x4c63e11530a01, color 0x4463e11530a01, color 0x44e3bb31ca100, color
  0x44e3bb314a180, color 0xc23e11530a01, color 0xc63e11030a01, color 0x41b3bc294a300], branch [color
  0x315b8900b2501, color 0x3163b90530a01, color 0x14b9e43085582, skip 7, skip 7, skip 7, color 0x2cba140985582,
  color 0x44ba543186582, color 0x14182e0ac0203, color 0x1563e20489501, color 0x3e1e098b1501, color
  0x4d63ba0589501, color 0x3ac0428c18203, color 0x563e111b0d01, color 0x4563e20589501, color 0x5be2090132501,
  color 0x584bbb31d2100, color 0x15438b1062501, skip 577, color 0x10c0429298203, color 0x3063bb31ca100, color
  0x63bb314a180, color 0x3060b3b14c200, color 0x3863b4314a180, color 0x4963890532601, color 0x2288429098583,
  color 0x4063bb31ca100, color 0x4063bb314a180, color 0x962610530a81, color 0xd63e11030d01, color
  0x4033bc294a300], branch [color 0x33d8e114b0d01, color 0x103a2cb4e4182, color 0x5163e201b0d01, skip 7, skip 7,
  skip 7, color 0x2b58140a63d82, color 0x463a543486582, color 0x62ba64b484582, color 0x6163aa2cb0d01, color
  0x3e0e114b0d01, color 0x283a44b3e5582, color 0x5963e23cb0d01, color 0x3b63e48a04582, color 0x563e114b0d01,
  color 0x5be16214b0d01, color 0x20cbb431d3900, color 0x32e3e43203d82, color 0x58e3b431ca100, color
  0x1240429098203, color 0x60e3b431ca100, color 0xe3b4314a180, color 0x364934318ba00, color 0xe3b431ca100, color
  0x14582a2098583, color 0x9438a3cb1501, color 0x464bbb09da100, color 0x40ce33b15a180, color 0x2863e45a33802,
  color 0x33a64e484582, color 0x40b3bc294a300], branch [skip 7, skip 7, skip 7, color 0x60b842a298583, color
  0x224934343a480, color 0x135e60e0b3d01, color 0x63658910b2501, color 0x135e60e0b1501, color 0x4b65b8d8b1501,
  color 0x5b658910b3d01, color 0x1b3e51280dc04, color 0x365e0d8b1501, color 0x1365e0d8a1501, color
  0x224bb43453900, color 0x1340e21030d01, color 0x5a63bb344a100, skip 577, color 0x4a33bc514a300, color
  0x3263bb344a100, color 0x4a4934303a180, skip 609, color 0x233b43c4a100, color 0x3a63b4314a180, skip 741, color
  0x4365e11533881, color 0x4263bb344a100, color 0x4263bb314a180, color 0xb658910a5281, color 0x135e626031081,
  color 0x4233bc294a300], branch [skip 7, skip 7, skip 7, color 0x2ada140c83982, color 0x4ad842a098583, color
  0x153663e30d201, color 0x5ad842a098583, color 0x22d842b098203, color 0x360b91530a01, color 0x381a2cb484182,
  color 0x1b4601380ac04, color 0x3ad8c0049aa03, color 0x5b213e1530a01, color 0x4a63bb3452100, color
  0x5343611038a01, color 0x5a63bb344a100, skip 577, color 0x12c042809da03, color 0x3263bb344a100, color
  0x263b4314a180, color 0x312133b0cc200, color 0x263bb344a100, color 0x5a63bb314a180, color 0x29393431ca380,
  color 0x228842c098583, color 0x4263bb344a100, color 0x4263bb314a180, color 0x295a2c3483982, color
  0x5ad842c098203, color 0x4233bc294a300], branch [skip 7, skip 7, skip 7, color 0x62d842a098583, color
  0x4a9842d8e0203, color 0x15360a01be501, color 0x5ad842a098583, color 0x20d842b298203, color 0x560e111b0d01,
  color 0x4a981aa0c0583, color 0x3b40428a98203, color 0x38d8a83041a03, color 0x59616201b0d01, color
  0x14bbb3452100, color 0x11c3621038d01, color 0x163bb344a100, skip 577, color 0x12c042a098583, color
  0x326103b04c180, color 0x362133b0cc200, color 0x3a63b4314b980, color 0x6393431ca380, color 0x2358428a98583,
  color 0x4163bb344a100, color 0x4263bb314c180, color 0x52d842c098203, color 0x58d842c298203, color
  0x4633bc294a300], branch [skip 7, skip 7, skip 7, color 0x295a640c83d82, color 0x4162543083d82, color
  0x1436626338d01, color 0x8e1e43203d82, color 0x22d8c0301aa03, color 0x460e115b0d01, color 0x2962643083d82,
  color 0x1962643083d82, color 0x396264b084582, color 0x43616215b8d01, color 0x296064348ba02, color
  0x1343621038d01, color 0x20e1e43103d82, skip 577, color 0x4962643083d82, color 0x2162643083d82, color
  0x30a0b3b04c200, color 0x4863bb344a100, color 0x1c63e11030d01, color 0x1962643083d82, color 0x2962643082582,
  color 0x41613b304a180, color 0x295a64348b802, color 0xe2643103d82, color 0x43613c284a300], skip 7, skip 7, skip
  7, branch [color 0x42da140c83d82, color 0x62da128c83d82, color 0x32d8140ca3d82, color 0x3ada140c83d82, color
  0x2bda140c85582, color 0x1ada140c83d82, color 0x22da143083d82, color 0x2ab2140c83d82, color 0x5d63bb344a100,
  skip 577, color 0x52b2140c83d82, color 0x3563bb344a100, color 0x563b4314a180, color 0x30c933b0d4200, color
  0x563bb344a100, color 0x4b63bb0952180, color 0x2bb1b4194a380, color 0x52810a92b2605, color 0x1ab2140cdb802,
  color 0x4563bb314a180, color 0x2da140c83d82, color 0x434bbc2952300], branch [skip 365, color 0x3cc0428a98203,
  color 0x58bdd12809c04, color 0x5d59891ab0605, color 0x5c16626130d01, color 0x4be233b452100, color
  0x1446621030d01, color 0x4a63bb344a100, skip 577, color 0x15c042a098483, color 0x3263bb344a100, color
  0x32494bb05a180, color 0x33e133b0cc200, color 0x263bb344a100, color 0x3a63b4314a180, color 0x2a393431ca380,
  color 0x52d9891cb0605, color 0x5c8842c098203, color 0x4263bb344a100, color 0x4263bb314a180, color
  0x63c94b345ba00, color 0x4233bc294a300], branch [color 0x5e18a18b1501, color 0x2c2a44b483d82, color
  0xd8842a298583, color 0x5636115b8d01, color 0x3da0428a98203, color 0x486233b452100, color 0x5863bb344a100, skip
  577, color 0x15c02c8a98203, color 0x3063bb344a100, color 0x63b4314a180, color 0x306133b0cc200, color
  0x4a63bb3448100, color 0x3863b4314a180, color 0x28393431ca380, color 0x303934245cb80, color 0x4063bb344a100,
  color 0x4063bb314a180, color 0x263b4314ba00, color 0x4033bc294a300], branch [color 0x6618a18b1501, color
  0x18bdd12b09c04, color 0x3dc0428a98203, color 0x2a59891d30285, color 0x5a16626130d01, color 0x58ca33b452100,
  color 0x16430e103a501, skip 577, color 0x15c042a098583, color 0x30e3bb344a100, color 0xe3b4314a180, color
  0x326133b0cc200, color 0xe3bb344a100, color 0x48e3bb315a180, color 0x28b93431ca380, color 0x30b934245cb80,
  color 0x588842c298203, color 0x40e3bb314a180, color 0xe62091532281, color 0x40b3bc294a300], branch [color
  0x560e114b0d01, color 0x1845893b29c04, color 0x3a40428a98203, color 0x5bbdd12809c04, color 0x5d616214b0d01,
  color 0x214bb43453900, color 0x1546621030d01, color 0x5963b4344a100, color 0x65466114b0d01, color
  0x6163b4344a100, color 0x3b134144a180, color 0x33e13410cba00, color 0x163b4344a100, color 0x63be34314a180,
  color 0x2bb13411ca380, color 0x33b934144a380, color 0xd4661148bd01, color 0x4163b4344a100, color
  0x54282a2098583, color 0x3059891d30285], branch [color 0x3061e21d09281, color 0x1040e215b0d01, color
  0x2061e21d09301, skip 577, color 0x4db3bc294a300, color 0x4b33b42c4a100, color 0x4b3134283a180, skip 617, color
  0x5061e21d09301, color 0x1060e21db0d01, color 0x1860e115b0d01, color 0x4b31342c4a380, color 0x4061e21d31081,
  color 0x861e1158d301, color 0x5c63bca932180, color 0x59e3bca934200, skip 749], branch [color 0x4d63bb2c52100,
  color 0x14c3621038d01, color 0x5d63bb32ca100, skip 577, color 0x5d33bc294a300, color 0x3563bb2c4a100, color
  0x533b4294a180, color 0x356133a8cc200, color 0x563bb2c4a100, color 0x4d63bb295a180, color 0x2d393431ca380,
  color 0x3539342c4a380, color 0x248842c098583, color 0x4563bb2c4a100, color 0x4563bb294a180, color
  0x61cbbb295c200, color 0x5d9891a30285], branch [color 0x2bc0428a98203, color 0x15c30a1063d01, color
  0x53c0428a98203, skip 577, color 0x6363b42c4a100, color 0x5b6133a84a180, color 0x5b6133a8cc200, color
  0x1bc0428a98203, color 0x29e2643483d82, color 0x15e3e23809501, color 0x5940428a98203, color 0x43c0628a98203,
  color 0x43c0288a98203, color 0x1e3bb294c200, color 0x43c0428a98203], branch [color 0x61c331380a984, color
  0x283e502989404, color 0x2c3e512809c04, skip 577, color 0x5b33bc2948b00, color 0x363bb294a180, color
  0x60b0b3a94c200, color 0x639842a0e0583, color 0x2be2638c84582, color 0x83e512b09c04, color 0x6333bc294a300,
  color 0x208842c298583, color 0x103e522989404, color 0x49c651380a984, color 0x2dadd13809c04], branch [color
  0x214bbb2854100, color 0x1443621038d01, color 0x5963bb284a100, skip 577, color 0x5ab13c104a300, color
  0x3163bb284a100, color 0x32c8b3b014200, color 0x396383284a100, color 0x493133ac02180, color 0x2ab1341182380,
  color 0x32b934104a380, color 0x200842b098583, color 0x4163bb284a100, color 0x43a8a8301da03, color
  0x2d9891d30285], branch [color 0x21cbbb28d4100, color 0x15c3621038d01, color 0x59e3bb28ca100, skip 577, color
  0x9b0bc294a300, color 0x31e3bb28ca100, color 0x1b0b3a94a180, color 0x1e3bb28ca100, color 0x49b133ac0a180, color
  0x29b8b4314a380, color 0x31b8b4294a380, color 0x238842c098583, color 0x41e3bb28ca100, color 0x41cbbb2892180,
  color 0xde1621030d01], branch [color 0xa4bbb345d100, skip 577, color 0x5b4bbb3452100, skip 1636, skip 1648,
  color 0x2bc933b1d4200, color 0x3123bb394c200, skip 2042, skip 1656, color 0x24e3bb3452100, color
  0x314bbb2954200], branch [color 0x30e3bb344a100, color 0xe3b4314a180, skip 609, color 0xe3bb344a100, color
  0x28e3bb314a180, color 0x4943621038d01, color 0x40e3bb344a100, color 0x40e3bb314a180, color 0x20c309103d281,
  color 0x40b3bc294a300], branch [color 0x35e3b4344a100, color 0x1de3b4304a100, skip 609, color 0x2de3bb314a180,
  color 0x15b934344a380, color 0x5e3bb344a100, color 0x45e3b1b44a100, color 0x962091032281, color
  0x45e3bb32ca100], skip 577, branch [color 0x5b3bc394a300, color 0x3b63b0b14a180, color 0x2db13c39ca300, color
  0x45e3bb3448900, color 0x45e3bb314a180, color 0x412844a098283, color 0xe46611030d01], branch [color
  0x3e63b4314a180, color 0x2b63bb31ca100, color 0x363bb344a100, color 0x436393314a180, color 0x13aa23e2c4806,
  color 0x63aa23bac4806], branch [color 0x136103b04a180, color 0x2863b4314a180, color 0x46133b04a180, color
  0x41e3b4304a100, color 0x1c4931b05ba00, color 0x43613c304a180], branch [color 0x360b3b44a100, skip 609, skip
  609, color 0x36133b0cc200, color 0x4363bb30ca100, skip 617, skip 617], branch [color 0x3ce3bb3448100, color
  0x386393314a180, color 0x386134344ba00, color 0x651891d30285, color 0x4033bc294a300], branch [color
  0x3e3b0b14a180, color 0x44e3bb095a180, color 0x1be3b1b14ba00, color 0x42e3bb314a180, color 0x34e3bb295a180],
  branch [color 0x2b93431ca380, color 0x42e3bb31ca100, color 0x42e3bb314a180, color 0x3ab1b4194ba00, color
  0x43b13c29ca300], branch [color 0x158842c098203, color 0x413934344a380, color 0x4363bb394a180, color
  0x42d842a098583, color 0x5d1891d30285], branch [], branch [], branch [], branch [], branch [], branch []]

private def part52_194_4 (α : Type) (skip color : Nat → α) (branch : List α → α) : α :=
  branch [branch [skip 357, color 0x482b943203982, color 0x102bd43083982, skip 7, skip 7, skip 7, skip 7, color
  0x643b0b8564a01, color 0x14638e0534a01, color 0x143e6504b0a01, color 0x439e098b4a01, color 0x4c63be050ca01,
  color 0x182b943203982, color 0x382b940a04982, color 0x4463d6050ca01, color 0x14638e0534a01, skip 479, color
  0x483a943205182, color 0x5c83bb31d2100, skip 577, color 0x482b943203982, color 0x3483bb31d2100, color
  0x34813c3052180, color 0x3100cb31d3a00, color 0x60394b31d2380, color 0x5c83bb3152180, color 0x4c638e0534a01,
  color 0xc638e0533a01, color 0x4483bb31d2100, color 0x4483bb3152180, color 0xc638e0534a01, color 0xc638e0534a01,
  color 0x4183bc2952300], branch [color 0x35638a00b1501, color 0x356339038ca01, color 0xcba943205582, skip 7,
  skip 7, skip 7, skip 7, color 0x44ba943205582, color 0x63a9928a04582, color 0x153e0a04b1501, color
  0x5398910b4d01, color 0x4d633a0389501, color 0x183a943204d82, color 0x51b0911bcd01, color 0x45630a05b9501,
  color 0x153b0905a4d01, skip 479, color 0x5983bb3452100, skip 577, color 0x483a943205582, color 0x3183bb3452100,
  color 0x183b43152180, color 0x318133b0d4200, color 0x4983bb3152180, color 0x654be20309501, color
  0x1cba943205582, color 0x4183bb3452100, color 0x4183bb3152180, color 0x9630a053ca81, color 0xd3e091034d01,
  color 0x4183bc2952300], branch [color 0x64ab943203d82, color 0x14b82c3214982, color 0x29638a04b1501, skip 7,
  skip 7, skip 7, skip 7, color 0x44a8543213d82, color 0x64ba943204d82, color 0xca9943203d82, color
  0x3e18a18b4d01, color 0x2cab943203d82, color 0x1cab943203d82, color 0x3ca8140a34d82, color 0x45638a05b4d01,
  color 0x3ca8643213d82, skip 479, color 0x34ba943204d82, color 0x588633b1d2100, color 0x4cab943203d82, color
  0x608633b1d2100, color 0x8633b152180, skip 609, color 0xb813431d2380, color 0x482be43213d82, color
  0x182be43213802, color 0x408633b1d2100, color 0x4083bb3152180, color 0x286394325b802, color 0x83e6264b0d01,
  color 0x4083bc2952300], branch [skip 7, skip 7, skip 7, skip 7, color 0x220133b452480, color 0x2cae143203d82,
  color 0xca9943203d82, color 0x34ae145203d82, color 0x4b60ba05b0d01, color 0x4136533989404, color
  0x3188a59b4d01, color 0x43608a05b4d01, color 0x13608a05b4d01, skip 479, color 0x48982ba2c0583, color
  0x5a03bb3452100, skip 577, color 0x5a03bc515a300, color 0x3203bb3452100, color 0x4a0133b052180, skip 609, color
  0x6201343452380, color 0x4a03bb3152180, skip 741, color 0x20982bc2c8583, color 0x4203bb3452100, color
  0x4203bb3152180, color 0x23608a0534a81, color 0x4ae143103d82, color 0x4203bc2952300], branch [skip 7, skip 7,
  skip 7, skip 7, color 0x4128543213982, color 0x6192ac3203d82, color 0x61182c0a13982, color 0x2cab9c9243006,
  color 0x361b898b4a01, color 0x2e31a91d58085, color 0x39285c0a14982, color 0x39c0a802c9a03, color
  0x39ac14b203d82, skip 479, color 0x4992ac3103d82, color 0x213bb3452100, skip 577, color 0x11882c80c1a03, color
  0x3203bb3452100, color 0x310153b05a180, color 0x31013430d3a00, color 0x6101343452380, color 0x4a03bb3152180,
  color 0x29013431d2380, color 0x21882cc098583, color 0x4203bb3452100, color 0x4203bb3152180, color
  0x443651030d984, color 0x1191a5ba48308, color 0x4203bc2952300], branch [skip 7, skip 7, skip 7, skip 7, color
  0x4028543213d82, color 0x2c0ae0c49a03, color 0x6029940a03d82, color 0x240842b098203, color 0x5618a18b1501,
  color 0x282844b213d82, color 0x436512b09c04, color 0x3ac0a83049a03, color 0x382c14b203d82, skip 479, color
  0x13630a103cd01, color 0x5a03b43453900, skip 577, color 0x3603bb3452100, color 0x5a01343053980, color
  0x32013430d3a00, color 0x3a03b43153980, color 0x2981343452380, color 0x42c02c8c18203, color 0x4203b43453900,
  color 0x4203bb3154180, color 0x440842a098583, color 0x440842d898203, color 0x4303bc2952300], branch [skip 7,
  skip 7, skip 7, skip 7, color 0x40a8543213d82, color 0x60e2943203d82, color 0x8a9943203d82, color
  0x24a8643093d82, color 0x4618a18b4d01, color 0x28a8643213d82, color 0x1828643093d82, color 0x3ca8640a14d82,
  color 0x43610e05a4d01, skip 479, color 0x48e2943103d82, color 0x13bb3452100, skip 577, color 0x4828643093d82,
  color 0x3013bb3452100, color 0xa0833153a00, color 0x603930b452380, color 0x28393431d2380, color
  0x18a8640213d82, color 0x4013bb0c52100, color 0x40313b1452180, color 0x2ce014020bd82, color 0x4e1891d30285,
  color 0x43013c2852300], skip 7, skip 7, skip 7, skip 7, branch [skip 365, color 0x1c28543213d82, color
  0x4c1e6201b0d01, color 0x2428543093d82, color 0x4c610a05b4d01, skip 479, color 0x4d2842b213d82, color
  0x4a03bb3452100, skip 577, color 0x4c28543213d82, color 0x3203bb3452100, color 0x32014bb052180, color
  0x3380cb3153a00, color 0x62014b3452380, color 0x4a03bb3152180, color 0x2a014b31d2380, color 0x4e2854b213c02,
  color 0x1c28540213d82, color 0x4203bb3452100, color 0x4203bb3152180, color 0x63814b3453a00, color
  0x4203bc2952300], branch [color 0x6618a18b3d01, color 0x4e633a058cd01, color 0x840ae22c9d83, color
  0x45630a05bcd01, color 0x16630b85a4d01, skip 479, color 0x513bb0452100, skip 577, color 0x5d33bc0152300, color
  0x3513bb0452100, color 0x533bb0152180, color 0x300133b0d4200, color 0x6239343450380, color 0x4803bb3152180,
  color 0x2393431d0380, color 0x33b9342450380, color 0x4513bb0452100, color 0x4533bb0152180, color
  0xe630b8524a81, color 0x4233bc2950300], branch [color 0x1618e18b2501, color 0x2c29940a03d82, color
  0x1e29940a03d82, color 0x2629940c83d82, color 0x3e29940a03d82, skip 479, color 0x2e29940a03d82, skip 577, color
  0x4e29940a03d82, color 0x3083bb3452100, color 0x83b43152180, color 0x3083b43153a00, color 0x6201343450b80,
  color 0x4883bb3152180, color 0x28813431d2380, color 0x4e29940a03d82, color 0x1e29940a03d82, color
  0x4083bb3152180, color 0x9620e0532281, color 0x4083bc2952300], branch [color 0x1618a18b4d01, color
  0x2a2844b493d82, color 0x3035d23989404, color 0x511e0a01b4d01, color 0x3a2c14b483d82, skip 479, color
  0x4a082e3098203, color 0x590633b452100, color 0x12082cb098203, color 0x610633b452100, color 0x33b1041052180,
  skip 617, color 0x6386343152380, color 0x4b86343152180, color 0x2b813411d2380, color 0x3381341452380, color
  0x1a281404b3d82, color 0x410633b452100, color 0x54082a2098583, color 0x52281404b3d82], branch [skip 479, color
  0x2ba9143203d82, color 0x608a1d3cb01, skip 577, color 0x60618a18b4d01, color 0x4b03b42c52100, color
  0x4b3103a852180, skip 617, color 0x40618910b4d01, color 0x43a814b23c582, color 0x398a18b4d01, color
  0x4b01342c52380, color 0x8618a18b3d01, color 0x10e18a053cb01, color 0x5c03bb2952180, color 0x5983bb2954200,
  skip 749], branch [skip 479, color 0x4aa842b213d82, color 0x5d03bb32d2100, skip 577, color 0x5d03bc2952300,
  color 0x3503bb2c52100, color 0x353103a852180, color 0x35013428d3a00, color 0x6501342c52380, color
  0x4d03bb2952180, color 0x5393429d2380, color 0x3501342c52380, color 0x1aa8448213d82, color 0x4503bb2c52100,
  color 0x4503bb2952180, color 0x6183d3295ba00, color 0x5e1891a30285], branch [skip 479, color 0x4b982e0ac0203,
  color 0x49a9943203d82, skip 577, color 0x6313b40452100, color 0x5b3103a852180, color 0x5b0133a8d4200, color
  0x2398428ac8583, color 0x49a814323cd82, color 0x41ab943203d82, color 0xc36533989404, color 0x14633130a9c04,
  color 0x29a814023cd82, color 0x1b3bb2950200, color 0x2e1a89d30605], branch [skip 479, color 0x4836503989404,
  color 0x13a9dc0c85202, skip 577, color 0x5b03bc2950b00, color 0x303bb2952180, color 0x3080b42953a00, color
  0x218b302851404, color 0x4ba8140a3cd82, color 0x43ab940a04d82, color 0x32e1891930285, color 0x20982cc2e0583,
  color 0x3a8140a3cd82, color 0x41b651380d984, color 0x81e6261b0d01], branch [skip 479, color 0x48082e3098203,
  color 0x5913832852100, skip 577, color 0x5ab1039052300, color 0x3113832852100, color 0x3100b42853a00, color
  0x62b1031052380, color 0x3931032852180, color 0x2b10311d2380, color 0x333842952300, color 0x2398a83040d83,
  color 0x4113832852100, color 0x438aa83049a03, color 0x43c0a83049a03], branch [skip 479, color 0x4bac12b203d82,
  color 0x193bb28d2100, skip 577, color 0x980bc2952300, color 0x3183bb28d2100, color 0x180b3a952180, color
  0x6180b42952380, color 0x4980b3a952180, color 0x1b8b42952380, color 0x3180b42952380, color 0x1bac14b25b802,
  color 0x4183bb28d2100, color 0x4103bb28d2180, color 0x3ac14b203d82], skip 479, branch [color 0x3083bb3452100,
  color 0x83b43152180, skip 609, color 0x2883bb3152180, color 0x3601891d32285, color 0x4083bb3452100, color
  0x4083bb3152180, color 0x40e30e0524a81, color 0x4083bc2952300], branch [color 0x5813bb3452100, color
  0x1d83b43052100, skip 609, color 0x3d83bb3452100, color 0x2d83bb3152180, color 0x1581343452380, color
  0x4013bb0452100, color 0x4583b1b452100, color 0x8620e0532281, color 0x4583bb32d2100], skip 577, branch [color
  0x3b03b0b152180, color 0x2d813c39d2300, color 0x4583bb3450900, color 0x4583bb3152180, color 0x410844a098283,
  color 0x59082cc098203], branch [color 0x3b03bb3452100, color 0x4b03bb3152180, color 0x2b03bb31d2100, color
  0x4313bb0452100, color 0x4303933152180, color 0x5d285c0493a02, color 0x81e62018cb01], branch [color
  0x633903b052180, color 0x2b3903b052180, color 0x4033bb0152180, color 0x4183b43052100, color 0x1c0131b053a00,
  color 0x43013c3052180], branch [color 0x6083b43153a00, skip 609, skip 609, color 0x83b43153a00, color
  0x4303bb30d2100, skip 617, skip 617], branch [color 0x4383bb3450900, color 0x4383bb3152180, color
  0x3e01343453a00, color 0xc4e611030d01, color 0x4383bc2952300], branch [color 0x383b0b152180, color
  0x4483bb0952180, color 0x1b83b1b153a00, color 0x4283bb3152180, color 0x3483bb2952180], branch [color
  0x2813431d2380, color 0x4283bb31d2100, color 0x4283bb3152180, color 0x3a81b41953a00, color 0x4033bc2952300],
  branch [color 0x15982c8ac0203, color 0x4101343452380, color 0x4303bb3952180, color 0x410e313b2d984, color
  0x361891d30285], branch [], branch [], branch [], branch [], branch [], branch []]

private def part52_194_5 (α : Type) (skip color : Nat → α) (branch : List α → α) : α :=
  branch [skip 357, branch [skip 7, skip 7, skip 7, skip 7, skip 7, color 0x6543e33b09201, color 0x601bd40a03d82,
  color 0x6543d114b0a01, color 0x5a1bbb295c480, color 0x4d43b915b0a01, color 0x2d43e111b0a01, color
  0x543d115b0a01, color 0x1543e22589501, skip 479, color 0x224bb431d3900, color 0x4353891035201, color
  0x5dcbbb31da100, skip 577, color 0x35cbbb31da100, color 0x59cbbb3102180, color 0x3218cb315ba00, color
  0x4d83bc39b2100, color 0x59cbbc3932180, color 0x62394b31dba00, color 0x42c02c9098203, color 0x45cbbb31da100,
  color 0x41cbbb315a180, color 0x4428429098203, color 0xd43e11030a01, color 0x431bbc295a300], branch [skip 7,
  skip 7, skip 7, skip 7, skip 7, color 0x61c3e3030ba01, color 0x1523e201b0d01, color 0x11c3e504b0a01, color
  0x1d40e205b0d01, color 0x49c3be0530a01, color 0x1c83dc3a05182, color 0x41c3e50530a01, color 0x11c38e05b5201,
  skip 479, color 0x203cb31d3900, color 0x41d3e3030d201, color 0x5a03cb31db900, skip 577, color 0x6543e201b0d01,
  color 0x304bbc3102180, color 0x3200cb315ba00, color 0x4843e1118d201, color 0x3a03cb315b980, color
  0x3a014b31dba00, color 0xd438e01b3a01, color 0x4203cb31db900, color 0x4203cb315b980, color 0xd43e201b0a81,
  color 0xd43e201b0d01, color 0x4303bc295a300], branch [skip 7, skip 7, skip 7, skip 7, skip 7, color
  0x6453e33b0d201, color 0x6103d40a03982, color 0x3083d46203982, color 0x451e098b5201, color 0x2883e43a05182,
  color 0x1883e43a05182, color 0x3903dc0a05182, color 0x4343e22590d01, skip 479, color 0x6303513e0d984, color
  0x48402e1098203, color 0x1c90891d30285, skip 577, color 0x10402c9098203, color 0x651e010309c04, skip 609, color
  0x2028429098583, color 0x481bbc3c32100, color 0x2883d43203982, color 0x3083d41a03d82, color 0xb43aa2d0e301,
  color 0x41cbbb3102180, color 0x4e0651130d984, color 0x93d46203982, color 0x431bbc2902300], branch [skip 7, skip
  7, skip 7, skip 7, skip 7, color 0x6343e3390d201, color 0x6183d40a03982, color 0x13466554b8a01, color
  0x341e09895201, color 0x4183ac3203982, color 0x3983d43206182, color 0x3983dc0a05182, color 0x343e55590a01, skip
  479, color 0x211bcb30d3900, color 0x2983d43103982, color 0x5948b431ba100, skip 577, color 0x4983d43203982,
  color 0x6148b431ba100, color 0x148b4343a180, color 0x6148b431da380, color 0x3900cb31ba100, color
  0x58b94b343a180, color 0x1983d43203d82, color 0x4148b431ba100, color 0x414bbb30da180, color 0x1343e2210d281,
  color 0xb438e6015201, color 0x4318cc293a300], skip 7, skip 7, skip 7, skip 7, skip 7, branch [color
  0x6418b98b5201, color 0x4e43bb3d8d201, color 0x3d03d28a04182, color 0x643e53d30a01, color 0x1643e33d8d201, skip
  479, color 0x204bb431d3900, color 0x584bbb31da100, skip 577, color 0x1d02d41a03d82, color 0x304bbb31da100,
  color 0x304bbc3102180, color 0x3018cb315ba00, color 0x4e43891533a01, color 0x4a03bc39b0100, color
  0x584bbc3932180, color 0x38493431dba00, color 0x4e43e33b0d201, color 0x404bbb31da100, color 0x404bbb315a180,
  color 0x249b4195ba00, color 0x401bbc295a300], branch [color 0x141e098b5201, color 0x2c03d40a03982, color
  0x29438e3db5201, color 0x143e555b0a01, color 0x16422625b0d01, skip 479, color 0x58da4b31ba100, color
  0x4e02d40a03982, skip 577, color 0x4e03d40a03982, color 0x30cbbb31da100, color 0x30cbbc3102180, color
  0x3218cb315ba00, color 0x4603d48a03982, color 0x4883bc39b2100, color 0x58cbbc3932180, color 0x38d94b31dba00,
  color 0x1e01d40a03d82, color 0x3183d40a03982, color 0x40cbbb315a180, color 0x943e22530a81, color
  0x409bbc295a300], branch [color 0x139e342c5a480, color 0x5943bd54b0a01, color 0x5143d63cb0a01, color
  0x3b03dc0a05182, color 0x16438d54b6201, skip 479, color 0x214bb431d3900, color 0x5143d65030a01, color
  0x594e3431ba100, color 0x6143e554b0a01, color 0x614e3431ba100, color 0x14e34343a180, skip 617, color
  0x639e4b315a380, color 0x39064b31ba100, color 0x593e4b343a180, color 0x394e3431dba00, color 0x339e4c215b380,
  color 0x943e5548ba01, color 0x414e3431ba100, color 0x943d224b0a81, color 0x439e4c295a300], branch [skip 479,
  color 0x3041e21d0ca81, color 0x40518e18b5201, color 0x1041e098b5201, skip 577, color 0x5b1bbc2932480, color
  0x4b1bbc2c32100, color 0x31bb9a932480, skip 617, color 0x48418910b5201, color 0x5040b61d38a01, color
  0x985513b29c04, color 0x4405513b0d984, color 0x4b1bbc2932580, color 0x41bbb295a480, color 0x841e098b5201, color
  0x5c1bb9a932480, color 0x599bcc2933a00, skip 749], branch [skip 479, color 0x254bbb29d4100, color
  0x4a83c2ba05182, color 0x5d4bbc29b2100, skip 577, color 0x5d1bbc295a300, color 0x354bbc29b2100, color
  0x34bbb295a180, color 0x3518cc293b200, color 0x55c3be4d09201, color 0x4d03bc29b2100, color 0x5d4bbc2932180,
  color 0x5d394c29b3a00, skip 1791, color 0x44c3be3d30a01, color 0x454bbc29b2100, color 0x454bbb295a180, color
  0x61c9b4295ba00, skip 1803], branch [skip 479, color 0x2983943a05182, color 0x4983d2ba04182, color
  0x1b83d49c84202, skip 577, color 0x634bbc29b2100, color 0x584bbb2902180, color 0x5b18cc2933a00, color
  0x5983d4ba04182, color 0x2983d43a04982, color 0x2983e43a05182, color 0x983d43203982, color 0x5b1bbc295a300,
  color 0xac3b63d8d201, color 0xd43d63db0a01, color 0x1c9b4295ba00, color 0x290890d30285], branch [skip 479,
  color 0xb83940a05182, color 0x4b83d28a04182, color 0x2383dc0c85182, skip 577, color 0x5b1bbc2958b00, color
  0x34bbc2932180, color 0x3098cc293b200, color 0x4383d48a05982, color 0x2b83d40a04982, color 0x2b83dc0a05182,
  color 0x2b83dc0a05182, color 0x1b83d48a04582, color 0x3383dc0a05182, color 0x2b83dc0a05182, color
  0x2d83d40a03982, color 0x2dd5810309c04], branch [skip 479, color 0x211bcb2853900, color 0x5443d65030a01, color
  0x594bbb2982100, skip 577, color 0x5b1bbc2902300, color 0x314bbb2982100, skip 617, color 0x4843d1150e201, color
  0x4903bb2982100, color 0x5acbbb3102180, color 0x39194c2833a00, color 0x4843e555b0a01, color 0x843e5558ba01,
  color 0x414bbb2982100, color 0x843d22530a81, color 0xc43e55030a01], branch [skip 479, color 0x219bcb28d3900,
  color 0x4a402e1098203, color 0x499bbc28b2100, skip 577, color 0x998cc293a300, color 0x319bbc28b2100, color
  0x1c8b4293a180, color 0x6198cc2932380, color 0x19bbc28b2100, color 0x49b8b4293a180, color 0x3998cc2933a00,
  color 0x3198cc2932380, color 0x9438e3db5201, color 0x419bbc28b2100, color 0x41c8bb295a180, color
  0x943e22030d01], skip 479, branch [color 0xa4bb431d3900, skip 577, color 0x5b4bbb31d2100, skip 1636, color
  0x624bb431d3900, skip 1648, color 0x234bbb31d2100, color 0x24bb431d3900, skip 1656, color 0x424bb431d3900,
  color 0x434bbb29d2100], branch [color 0x30cbbb31da100, color 0x30cbbc3102180, skip 609, color 0x4883bc39b2100,
  color 0x28cbbc3932180, color 0x38c93431dba00, skip 1791, color 0x40cbbb31da100, color 0x40cbbb315a180, color
  0x40c38a2035281, color 0x409bbc295a300], branch [color 0x5cdbbb31da100, color 0x35cbb9b182100, skip 609, color
  0x65cbbc39b2100, color 0x2dcbb9b9b2100, color 0x5cb95b31bc200, skip 1792, color 0x44bbb31da100, color
  0x45cbb1b1da100, color 0x9438a2035281, color 0x344bbc29b2100], skip 577, branch [color 0x4b03bc39b2100, color
  0x5b4bb8b932180, color 0x3b493431dba00, color 0xc4bbb31da100, color 0x45cbbb315a180, color 0x35c9b4195ba00,
  color 0x59402c9098203], branch [color 0x634bbc39b2100, color 0x5b4bb9b9b2100, color 0x59394b31bc200, color
  0x34bbb31da100, color 0x464bb1b1da100, color 0x3649b41c3a100, color 0x434bbb31da100], branch [color
  0x3b4bbc3102180, color 0x4b03b9b182100, color 0x3b493c3402180, color 0x44bbb3102180, color 0x434bb9b182100,
  color 0x344bb19903a00, color 0x434bbc3102180], branch [color 0x6318cb315ba00, color 0x3b00cb31ba100, skip 609,
  color 0x318cb315ba00, color 0x4348b431ba100, skip 617, skip 617], branch [color 0x464bbc39b0900, color
  0x43cbbb315a180, color 0x3e39cc1933a00, skip 1807, color 0x439bbc295a300], branch [color 0x483bc39b2100, color
  0x4483b9b9b2100, color 0x3839cb9c32100, skip 1808, color 0x4303bc29b2100], branch [color 0x5cbb8b932180, color
  0x45cbb989b2100, color 0x3db9cc1933a00, skip 1903, color 0x35cbbc2932180], branch [color 0x3c93431dba00, color
  0x3db94b31bc200, color 0x3db94991b3a00, skip 1905, color 0x43393429dba00], branch [color 0x15902cc098203, color
  0x434bbc39b2100, skip 2276, color 0x3b39cc1933a00, skip 1791], branch [], branch [], branch [], branch [],
  branch [], branch []]

private def part52_194_6 (α : Type) (skip color : Nat → α) (branch : List α → α) : α :=
  branch [branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, color 0x63538910b2501, color 0x63538910b6501,
  skip 373, color 0xda82b9418203, color 0x1b4e51280dc04, color 0x350e115b0d01, color 0x1353e0d8a1501, skip 479,
  color 0x2253b431d3900, color 0x5a1bbc5432100, skip 577, color 0x5a1bbc515a300, color 0x321bbc5432100, color
  0x4a1bb43102180, skip 609, color 0x253bc39b2100, color 0x4a1bbc3932180, color 0x3cd13431dba00, color
  0xb538910b3d01, color 0x421bbc5432100, color 0x421bbd5132180, color 0xd338910a5281, color 0xb53e11030d01, skip
  757], branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, color 0x6323b91530a01, color 0x63535114b8a01,
  skip 381, color 0x3b536115b8a01, color 0x393aac0a05182, color 0x3535115b8a01, color 0x13533a2389501, skip 479,
  color 0x221bb43453900, color 0x5a1bbb345a100, skip 577, color 0x63b3e11530a01, color 0x321bbb345a100, color
  0x321bbc3102180, color 0x135339138e201, color 0x21bbc3c32100, color 0x4a1bbc3932180, color 0x391934345ba00,
  color 0xb5339138e201, color 0x421bbb345a100, color 0x421bbb315a180, color 0xb533913a0a81, color 0xb53611038a01,
  color 0x421bbc295a300], branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, color 0x65138e01b2501, color
  0x15338a01b1501, color 0x1d338a00b1501, color 0x49d33a0389501, color 0xb40429298203, color 0x45338a01b1501,
  color 0x11d30e05a1501, skip 479, color 0x61bbb3452100, color 0x61bbb345a100, skip 577, color 0x6533e101b0d01,
  color 0x301bbc3102180, color 0x3218b4315ba00, color 0x4e1bbc3932180, color 0x21bb4315ba00, color
  0x8338911b3d01, color 0x461bbb345a100, color 0x461bbb315a180, color 0xd130a01be281, color 0xd338a01b1501, color
  0x431bbc295a300], branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, color 0x6453a9130a501, color
  0x5433e114b0d01, color 0x430e115b0d01, color 0x4c33b915b0d01, color 0x1883e2ba04582, color 0x393ae48a04582,
  color 0x43536115a0d01, skip 479, color 0x3453e1130ca81, color 0x1433e1100a301, skip 577, color 0x14282c9098203,
  color 0x63530911bb501, skip 609, color 0x481bbc3c32100, color 0x1c33e11530a81, color 0xc53e23b09501, color
  0xc33aa2d09301, color 0x28a864823c582, color 0xc53e11320a81, color 0xc33e11030d01, color 0x431bbc2902300],
  branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, color 0x1156616338d01, color 0x53616214b8d01, color
  0x350e115b8d01, color 0x4bb13a15b0d01, color 0x1353e23d90d01, color 0x4d80891902285, color 0x433e115b0d01, skip
  479, color 0x211bb430d3900, color 0x5918b4343a100, skip 577, color 0x1651621338d01, color 0x6118b4343a100,
  color 0x118b4343a180, color 0x138b431ba100, color 0x4918b3b45a180, color 0x953e23b09501, color 0x4118b4343a100,
  color 0x411bbb30da180, color 0x521042c098203, color 0xb51621038d01, color 0x43193c28da300], skip 7, skip 7,
  skip 7, skip 7, skip 7, skip 7, branch [color 0x6518910b2501, color 0x4e53b915b0d01, color 0x2e538915b2501,
  color 0x6538915b2501, color 0x25282e1098203, skip 479, color 0x589a33b452100, skip 577, color 0x15a82c9098203,
  color 0x309bbb345a100, color 0x309bbc3102180, color 0x3218b4315ba00, color 0x9bbc3c32100, color
  0x489bbc3932180, color 0x609bb4315ba00, color 0x4e33891532601, color 0x24282c9098583, color 0x409bbb315a180,
  color 0x559042c098203, color 0x409bbc295a300], branch [color 0x6518910b6501, color 0x5e53b914b0d01, color
  0x563b0914be501, color 0x56538911b6501, color 0x3a282e1098203, skip 479, color 0x2163b431d3900, color
  0x591e34343a100, color 0x5613d254b0e01, color 0x611e34343a100, color 0x51e34313a180, skip 609, color
  0x13e3431ba100, color 0x4d1e34313a180, color 0x651bb43413a00, color 0x4d33e11630d01, color 0xe538914b3d01,
  color 0x411e34343a100, color 0xe535114a0a81, color 0x451bbc295a300], branch [skip 479, color 0x3011e21d0ca81,
  color 0x1051e1158a301, skip 577, color 0x6050e115b0d01, color 0x4b1bbc2c32100, color 0x4b1bb42902180, skip 609,
  color 0x50108a1d3e301, color 0x10518a18b1501, color 0x1850e115b0a81, skip 765, color 0x4039e21d31081, color
  0x851e1158b501, color 0x591bbc2c32180, color 0x851e115a0a81, skip 749], branch [skip 479, color
  0x251bbb2c5d100, color 0x5d1bbc2c32100, skip 577, color 0x5d1bbc295a300, color 0x351bbc2c32100, color
  0x31bbb295a180, color 0x3518b4295ba00, color 0x51bbc2c32100, color 0x4d1bbc2932180, color 0x651bb4295ba00,
  color 0x4dd3b9130e501, color 0xcd339138e501, color 0x451bbc2c32100, color 0x411bbb2c5a180, color
  0x619bbb295c200, color 0xcd3b91030d01], branch [skip 479, color 0x298392bc84202, color 0x50c0429298203, skip
  577, color 0x631bbc2c32100, color 0x581bbb2902180, skip 609, color 0x18c0429298203, color 0x2982e3ba04582,
  color 0x28c0429298203, color 0x58c0429298203, color 0xad3e1158bb01, color 0xd3b6115b8d01, color
  0x40c0429298203, color 0x58c0429298203], branch [skip 479, color 0xbba940c85202, color 0x1babdc0c85202, skip
  577, color 0x5b1bbc2958b00, color 0x31bbc2932180, color 0x3098b4295ba00, color 0x185361118b501, color
  0x2bbae48a04582, color 0xe01891902285, color 0x631bbc295a300, color 0x209042c298583, color 0xd53e111b0d01,
  color 0x600891532285, color 0x2e11928532085], branch [skip 479, color 0x211bbb2854100, color 0x591bbc2832100,
  skip 577, color 0x5b1bbc2902300, color 0x311bbc2832100, skip 609, color 0x391b842832100, color 0x4a9bbb3102180,
  color 0x3919342c03a00, color 0x4833e115b0d01, color 0x8538915b3d01, color 0x411bbc2832100, color
  0x8535115a0a81, color 0xc53e11030d01], branch [skip 479, color 0x219bbb28d4100, color 0x599bbc28b2100, skip
  577, color 0x998bc295a300, color 0x319bbc28b2100, color 0x198b4293a180, color 0x19bbc28b2100, color
  0x4998b3a95a180, color 0x3998b4295ba00, color 0x3198b4295a380, color 0x9530bbda1501, color 0x419bbc28b2100,
  color 0x4198bb295a180, color 0x42282e1098203], skip 479, branch [skip 577, color 0x5b1bbb3452100, skip 1636,
  skip 1648, color 0x231bbb3452100, color 0x21bb43453900, skip 1656, color 0xb53e1100ca81, color
  0x431bbb2954200], branch [color 0x359bb4345a100, color 0x1d9bbb3402100, skip 609, color 0x2d9bbc3c32100, color
  0x659bb4345a100, color 0x359bbc3c32100, color 0x59bbb345a100, color 0x459bbb345a100, color 0x953311020a81,
  color 0x359bbc2c32100], skip 577, branch [color 0x31bbc3c32100, color 0x4b1bb8b932180, color 0x631bb4315ba00,
  color 0x459bbb3458900, color 0x459bbb315a180, color 0x41282c9098203, color 0xe53e11030d01], branch [color
  0x4b1bbc3c32100, color 0x61393431da380, color 0x31bbb345a100, color 0x431bbb345a100, color 0xd533111a0a81,
  color 0x9d361100b501], branch [color 0x19bbb3402100, color 0x399934305ba00, color 0x41bbb3102180, color
  0x419bbb3402100, color 0x181bb4315ba00, color 0x431bbc3102180], branch [skip 609, skip 609, skip 609, skip 609,
  skip 609, skip 609], branch [color 0x3c9bbc0432100, color 0x401bbb345a100, color 0x3839bc1c32100, color
  0x85361100b501, color 0x301bbc2c32100], branch [color 0x49bb8b932180, color 0x449bbc0c32100, color
  0x1b9bb4315ba00, color 0x429bbc3932180, color 0x349bbc2932180], branch [color 0x61bb4315ba00, color
  0x3e1bb4345a100, color 0x46393191bc200, color 0x461bb4315ba00, color 0x431bb4295ba00], branch [color
  0xcd3e23b09501, color 0x431bbc3c32100, color 0x431bbb395a180, color 0x3239b4195a380, color 0xcb3e11030d01],
  branch [], branch [], branch [], branch [], branch [], branch []]

private def part52_194_7 (α : Type) (skip color : Nat → α) (branch : List α → α) : α :=
  branch [branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, color 0x1353e080b2501, skip 374, color
  0xdc02b9298203, color 0x31be0d8b2501, color 0x4353e080b2501, color 0x133a6080b2501, skip 479, color
  0x5a03bb31d2100, color 0x4dc02b9098203, skip 577, color 0x5983bc515a300, color 0x3203bc51b2100, color
  0x4a03bb3102180, skip 609, color 0x43138900b2501, color 0x4a03bc3932180, color 0x3c813431dba00, color
  0xb538a00b3d01, color 0x4203bc51b2100, color 0x4203bb315a180, color 0xb538a00b6281, color 0x1353e080b2501, skip
  758], branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, color 0x1323be048d201, skip 382, color
  0x3b23be0530a01, color 0x391bac0a04982, color 0x4323be058d201, color 0x1323be0530a01, skip 479, color
  0x5a03bb31d2100, color 0x5523bb030e201, skip 577, color 0x15c01c90c0203, color 0x3203bb31da100, color
  0x3203bc3102180, color 0x3180b4315ba00, color 0x4323be0509201, color 0x4a03bc3932180, color 0x39013431dba00,
  color 0x4323be0530a01, color 0x4203bb31da100, color 0x4203bb315a180, color 0xb522603b0a81, color
  0xb23be0530a01, color 0x4183bc295a300], branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, color
  0x5513e1048a501, color 0x5398910b2501, color 0x4d13b9058a501, color 0x2d13e1018a501, color 0x4513e1058a501,
  color 0x15120905b2501, skip 479, color 0x5983bb3452100, color 0x13538e1032501, skip 577, color 0x3603bb31da100,
  color 0x5983bb3102180, color 0x3180b4313da00, color 0x4983bc3932180, color 0x62013431bda00, color
  0x42c02c9098203, color 0x4183bb345a100, color 0x4183bb315a180, color 0x4428429098203, color 0x4428429098203,
  color 0x4183bc295a300], branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, color 0x1453e204b0d01,
  color 0x439e098b2501, color 0x4b53be058a501, color 0x1949e4b884582, color 0x353ae298a501, color
  0x433a0e013a501, skip 479, color 0x631b513e0c184, color 0x4956183b09404, skip 577, color 0x14502c9098203, color
  0x6453b6018a501, skip 609, color 0x1ad0449098203, color 0x20393431da380, color 0x65619130dc04, color
  0x400bbb31da100, color 0x4183bb3102180, color 0xc3a0e0532281, color 0x139e46084d82, color 0x4303bc2902300],
  branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, color 0x533e620138d01, color 0x1339e08092501,
  color 0x4bd13a05b0d01, color 0x4246533189404, color 0x1353e20190d01, color 0x5453e20130d01, skip 479, color
  0x5900b3b1d2100, color 0x4a402e1098203, skip 577, color 0x12082c9298203, color 0x6100b431ba100, color
  0x3103bc3082180, color 0x6100b431da380, color 0x4900b3b45a180, color 0xb53e2010bd01, color 0x4100b431ba100,
  color 0x4103bb30da180, color 0xb3a0e013a281, color 0xb53e26010d01, color 0x4103bc28da300], skip 7, skip 7, skip
  7, skip 7, skip 7, skip 7, skip 7, branch [color 0x1388e1cb2501, color 0x5953be048a501, color 0x5153e2048bd01,
  color 0x511be204b0d01, color 0x16538a04b6501, skip 479, color 0x590233b1d2100, color 0x4a402e1098203, color
  0x6153e204b0d01, color 0x61063431ba100, color 0x38634315a180, skip 617, color 0x61063431da380, color
  0x4b8634315a180, color 0x3b86343193a00, color 0x4953e20630d01, color 0x953e2048bd01, color 0x41063431ba100,
  color 0x93a0d04b2281, color 0x4103bc29da300], branch [skip 479, color 0x3039e21d0ca81, color 0x2000e31db8d01,
  skip 577, color 0x6038e21db0d01, color 0x4b05b429ba100, color 0x4b05b3a902180, skip 617, color 0x40398910b2501,
  color 0x9d6593b29c04, color 0x440d513b0c184, skip 766, color 0x4039e39d32081, color 0x5c03bb29da100, color
  0x5905b42c3a180, color 0x20b9e20530a81, skip 749], branch [skip 479, color 0x5d03bb29d2100, color
  0x24d3be05b0d01, skip 577, color 0x5d03bc295a300, color 0x3503bc29b2100, color 0x303bb295a180, color
  0x3500b4295ba00, color 0x4493b9058a501, color 0x4d03bc2932180, color 0x3d013429dba00, color 0x4ab9c4c205582,
  color 0xbd3e2058bd01, color 0x4503bc29b2100, color 0x4503bb295a180, color 0x6181b4295ba00, color
  0xcd3be058a501], branch [skip 479, color 0x29c9943a05582, color 0x4bc02e1098203, skip 577, color
  0x5b03bc29b2100, color 0x5803bb2902180, color 0x5b00bc2935a00, color 0x18a8429418203, color 0x29c1e3ba04d82,
  color 0x418e513b0c184, color 0x540e533189404, color 0xad3e2058bb01, color 0x1553e2058bd01, color
  0x181b4293da00, color 0xa81891d02285], branch [skip 479, color 0xbcb940985202, color 0x6600891902285, skip 577,
  color 0x5b03bc2958b00, color 0x303bc2932180, color 0x3080b4295ba00, color 0x4053e1118a501, color
  0x2bc1e38a04d82, color 0x418e51380c184, color 0x540e513809c04, color 0x4053e239b0d01, color 0xd1be205b0d01,
  color 0x600891932285, color 0x610891d30285], branch [skip 479, color 0x5903bb2982100, color 0x48402e1098203,
  skip 577, color 0x5903bc2982300, color 0x3103bb2982100, skip 617, color 0x4453e20589501, color 0x4a83bb3102180,
  color 0x3901342983a00, color 0x4c53e205b0d01, color 0xc53e2058bd01, color 0x4103bb2982100, color
  0xc3a0d0532281, color 0xc53e205b0d01], branch [skip 479, color 0x5983bb28d2100, color 0x2153e305a0d01, skip
  577, color 0xb00bc195a300, color 0x6300b429ba100, color 0x180b4293a180, color 0x6180b4295a380, color
  0x4980b3a95a180, color 0x3980b4295ba00, color 0x3180b4295a380, color 0x93a0b85b2501, color 0x4180b42c3a100,
  color 0x4180bb295a180, color 0x953e205b0d01], skip 479, branch [color 0xd83bb31d2100, skip 577, color
  0x5b03bb31d2100, skip 1636, color 0x3d83bb31d2100, skip 1648, color 0x2303bb31d2100, color 0x583bb31d2100, skip
  1656, color 0x458233b1d2100, color 0x4303bb29d2100], branch [color 0x3083bb31da100, color 0x3083bc3102180, skip
  609, color 0x2883bc3932180, color 0x38813431dba00, color 0x59402c9098203, color 0x4083bb31da100, color
  0x4083bb315a180, color 0x40ba0e0532281, color 0x4083bc295a300], skip 577, branch [color 0x4b03b8b932180, color
  0x3393431bda00, color 0xc03bb31da100, color 0x4583bb315a180, color 0x3581b4195ba00, color 0x59402c9098203],
  branch [color 0x6303bc39b2100, color 0x4b03b9b9b2100, color 0x390133b1dc200, color 0x303bb31da100, color
  0x4603b1b1da100, color 0x3601b41c3a100, color 0x4303bb31da100], branch [color 0x3b03bc3102180, color
  0x3b013c3402180, color 0x403bb3102180, color 0x4303b9b182100, color 0x3403b19903a00, color 0x4303bc3102180],
  branch [skip 609, skip 609, skip 617, color 0x4300b431ba100, skip 617, skip 617], branch [color
  0x4603bc39b0900, color 0x4383bb315a180, color 0x3e01b4195ba00, color 0xc53e1100a501, color 0x4383bc295a300],
  branch [color 0x483b8b932180, color 0x4483b989b2100, color 0x3c81b4195ba00, color 0x4283bc3932180, color
  0x3483bc2932180], branch [color 0x38393431b8200, color 0x3813b431da100, color 0x40393191bc200, color
  0x43813431dba00, color 0x43013429dba00], branch [color 0x25c02c9098603, color 0x4303bc39b2100, color
  0x4303bb395a180, color 0x3b01b4195ba00, color 0xcd3e20630d01], branch [], branch [], branch [], branch [],
  branch [], branch []]

private def part52_194_8 (α : Type) (skip color : Nat → α) (branch : List α → α) : α :=
  branch [branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 373, color 0xd202b9298203,
  color 0x2936519809404, color 0x338e25cb0d01, color 0x1338e25cb0d01, skip 479, color 0x220bb431d3900, color
  0x3612e45203d82, color 0x5a0e3431ba100, color 0x598bbc515a300, color 0x4a0e3431ba100, color 0x4a0e33b102180,
  skip 609, color 0x61be30b15a380, color 0x20e3431ba100, color 0x3c893431dba00, color 0x25202b9098583, color
  0x420e3431ba100, color 0x420bbb315a180, color 0x2e03e4525b802, color 0x613e45203d82, skip 757], branch [skip 7,
  skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 381, color 0x1903acba64182, color 0x2903dc0a63982,
  color 0x290be4ba04182, color 0x2903ac3a5d182, skip 479, color 0x220bb431d3900, color 0x4da02e1098203, color
  0x5a0e3431ba100, color 0x14202c9098203, color 0x620e3431ba100, color 0x20e34313a180, skip 609, color
  0x61be30b15a380, color 0x20e3431ba100, color 0x39093431dba00, color 0x3103ac1a63802, color 0x420e3431ba100,
  color 0x420bbb315a180, color 0x4590422098283, color 0x293e46203982, color 0x418bbc295a300], branch [skip 7,
  skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, color 0x2b8e114b0d01, color 0x4c20429098203, color
  0x1b61938d2c04, color 0x2d3e114b0d01, color 0x2420429098203, skip 479, color 0x220bb431d3900, color
  0x4c20429098203, color 0x598e34343a100, color 0x618e34343a100, color 0x598bb43102180, skip 609, color
  0x20bb431db900, color 0x618bb4315ba00, color 0xa93e23c89501, color 0x4263bc09db100, color 0x418e33b15a180,
  color 0x4290422098283, color 0x13e46203d82, color 0x418bbc295a300], branch [skip 7, skip 7, skip 7, skip 7,
  skip 7, skip 7, skip 7, skip 7, color 0x1d38e204b0d01, color 0x2c83c4ba65582, color 0xb402a1298583, color
  0x41d3e204b0d01, color 0x5c83e4ba45582, skip 479, color 0x20bb431d3900, color 0x4b202e1098203, color
  0x20bb431db900, color 0x13202c9098203, color 0x600bbb3102180, skip 609, color 0xe3e34315a380, color
  0x20bb4315ba00, color 0x23202c9098583, color 0x420bb431db900, color 0x420bbb315c180, color 0x4310422098283,
  color 0x493e46203d82, color 0x430bbc295a300], branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7,
  skip 7, color 0x338e21c90d01, color 0x4283acb243d82, color 0x1833e03a45582, color 0x11b92a2cb0d01, color
  0x238c64b483d82, skip 479, color 0x210bb431d3900, color 0x4a402e1098203, color 0x592e33b18a100, color
  0x10a02c9298203, color 0x610e3431ba100, color 0x11e33b40a180, color 0x93e34318a380, color 0x10e33b1da100, color
  0x20a02c9298583, color 0x410e3431ba100, color 0x40993b145a180, color 0x2090424218283, color 0xb3e626010d01,
  color 0x430bbc295a300], skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, branch [skip 479, color
  0x3039e21d0ca81, color 0x49b5183a89404, color 0x1039e21c8d301, color 0x6038e21cb0d01, color 0x4b0e33a9da100,
  color 0x4b0e33a902180, skip 609, color 0x4038e114b0d01, color 0x5048e21d38b01, color 0x2838e21cb0d01, skip 765,
  color 0x4039e21cb3881, color 0x839aa1c8d301, color 0x590e342c3a180, color 0x8398e18a5281, skip 749], branch
  [skip 479, color 0x250bb429d3900, color 0x32abe43a05582, color 0x5d0e3429ba100, color 0x5d0bbc295a300, color
  0x350bbc29b2100, color 0x50e34293a180, skip 609, color 0x653e30a95a380, color 0x50e3429ba100, color
  0x3d093429dba00, color 0x350e34295a380, color 0x1a83c4ba65002, color 0x450e3429ba100, color 0x650e34293a180,
  color 0x6189b4295ba00, color 0x2e3c4ba05582], branch [skip 479, color 0x2983e4bc94202, color 0x31abe4ba04582,
  color 0x50c02a1298583, color 0x630e33a9da100, color 0x580e33a902180, skip 609, color 0x20c02c9298583, color
  0x29c3e4bc84202, color 0x9c3e4b203d82, color 0x10c02a2298583, color 0x38902a2298583, color 0xd53e23cb0d01,
  color 0x189b4295ba00, color 0x40902a2298583], branch [skip 479, color 0xb83dc0c95202, color 0x33abe48a04582,
  color 0x1b83dc8ce4202, color 0x5b0bbc2958b00, color 0x631bbb0902180, skip 609, color 0x4d89a53a40308, color
  0x184baa298d301, color 0x2bb3e48a04582, color 0x503e519b09404, color 0x1b83dc8a64002, color 0xd53aa29b0d01,
  color 0x2d83e40a5b802, color 0x2db5d19809404], branch [skip 479, color 0x210bb42983900, color 0x322be4b884582,
  color 0x590e33a982100, color 0x590bbc2982300, color 0x610e33a982100, skip 609, color 0x613e30a982380, color
  0x10bbb2982100, color 0x3909342983a00, color 0x310e342982380, color 0x4053e23cb0d01, color 0x410e33a982100,
  color 0x2a03e4bc8c002, color 0x20be4bc84582], branch [skip 479, color 0x218bbc2c53100, color 0x4a202e1098203,
  color 0x598e342c3a100, color 0xb09bc195a300, color 0x630e3429ba100, color 0x19e33a90a180, color 0x9be34290a380,
  color 0x1be3428da100, color 0x398e34295ba00, color 0x31be34290a380, color 0x3183e4ba5c002, color
  0x408e3429ba100, color 0x419bbb290a180, color 0x42102a5098583], skip 479, branch [skip 2018, color
  0x320bb431d3900, skip 1636, skip 2034, color 0x238e33b1d2100, color 0x20bb431d3900, skip 1656, color
  0x420bb431d3900, color 0x320bb429d3900], branch [color 0x60ae3431ba100, color 0x9e34313a180, skip 609, color
  0x3ae30b1ba100, color 0x38a93431dba00, color 0x59202c9098203, color 0x40ae3409ba100, color 0x409bbb315a180,
  color 0x44a02e1098203, color 0x532be4ba04582], branch [color 0x35ae30b1ba100, color 0x1d8bb43402100, skip 609,
  color 0x63ae30b1ba100, color 0x3d8e33b1da100, color 0x358bbc39b2100, color 0x42e30b1ba100, color
  0x458e31b1ba100, color 0x4510422098283, color 0x340e3429ba100], branch [color 0x30e3431ba100, color
  0x3b093431dba00, color 0x430e3431b8900, color 0x431e30b13a180, color 0x3589b4195ba00, color 0x41202c9098203],
  branch [color 0x3e0e3431ba100, color 0x3e0e33b1da100, color 0x40e3431ba100, color 0x460e31b1ba100, color
  0x3609b41c3a100, color 0x460e3431ba100], branch [color 0x381e30b13a180, color 0x30bb9b182100, color
  0x3b0e3c3102180, color 0x41bb0b102180, color 0x401e340c3a100, color 0x340bb19903a00, color 0x430bbc305a180],
  skip 609, branch [color 0x438e3431b8900, color 0x439e30b13a180, color 0x38b9b4195ba00, color 0x462e30b15a380,
  color 0x438bbc295a300], branch [color 0x3c8e3431b8100, color 0x400e31b1ba100, color 0x3809bc1c32100, color
  0x380e3431ba100, color 0x300e3429ba100], branch [color 0x3893431dba00, color 0x438e33b1da100, color
  0x438e3b315a180, color 0x438e34315ba00, color 0x430bb4295ba00], branch [color 0x15902a2098603, color
  0x3b3e3409da100, color 0x418e31b15a380, color 0x3b09b4195ba00, color 0x143e4e203d82], branch [], branch [],
  branch [], branch [], branch [], branch []]

private def tree52_194 (α : Type) (skip color : Nat → α) (branch : List α → α) : α :=
  branch [skip 3, skip 3, branch [skip 15, skip 15, branch [skip 225, color 0x5103ba0130d01, color
  0x3e39621480d01, skip 225, color 0x16013a01b0d01, color 0x162a643083c82, skip 7, skip 7, color 0x2dca140c03d82,
  skip 233, color 0x62ca2c3403d82, color 0x43de512b09c04, color 0x51063a6130d01, skip 233, color 0x3e013a15b0d01,
  color 0x3de512b09c04, color 0x46013a15b0d01, skip 1636, color 0x4aca2c3403d82, color 0x5e43bb30ca100, skip 577,
  color 0x14013a1530e01, color 0x64b3bb30c2100, skip 1734, color 0x643bb30ca100, color 0x4e13bb30c2180, color
  0x2b90c331ca380, color 0x4e313a1500e01, color 0x613bb30ca400, color 0x4643bb30ca100, color 0x4613bb10ca180,
  color 0x4613c330cba00, color 0x93e626130801, color 0x431443a8ca300], skip 772, skip 225, branch [skip 225,
  color 0x51033a0190d01, skip 225, skip 7, skip 7, skip 7, skip 7, skip 7, color 0x65013a13b0d01, skip 225, skip
  225, skip 225, color 0x3bac5a8a04482, skip 225, skip 479, skip 1636, color 0x59c0b4353a100, skip 225, skip 225,
  color 0x61b3bb30c2100, skip 225, color 0x3c0b431ba100, color 0x49c0b3b15a180, skip 225, skip 225, color
  0x153b623900d01, color 0x41c0b4353a100, color 0x41c0bb315a180, skip 225, skip 225, skip 225], branch [skip 225,
  color 0x153106038a501, skip 225, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 233, skip 233, color
  0x3d03be010a501, skip 780, skip 233, skip 479, skip 1636, color 0x23b8060130d01, skip 577, color
  0x6503ba0130d01, skip 998, skip 998, color 0x6040b4315a380, color 0x4843bc38b2180, skip 998, skip 998, color
  0xd03e2010bd01, color 0x4040b431ba100, color 0x4043bb30da180, skip 998, skip 998, skip 998], skip 225, skip
  225, skip 225, skip 772, skip 225, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip
  7, skip 7, skip 7, skip 479, skip 772, branch [color 0x60b3bb345a100, skip 225, color 0x3c0b4353a100, color
  0xbc0b4313a180, skip 225, skip 225, skip 7, skip 7, skip 7, skip 7], branch [color 0x35c3b430da100, skip 225,
  color 0x65c3bc38b2100, color 0x2dc3b9b8b2100, skip 998, skip 998, skip 7, skip 7, skip 7, skip 7], skip 225,
  skip 225, skip 772, skip 225, branch [color 0xe43bc38b2100, color 0x43c3bb30da180, color 0x439bbb30dc200, color
  0x4640b4315a380, color 0x46344328da380], skip 772, branch [skip 7, skip 7, color 0x439bb1b10ba00, skip 233,
  skip 233], skip 225, skip 225, skip 225, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7], (part52_194_0 α skip
  color branch), (part52_194_1 α skip color branch), skip 15, skip 15, (part52_194_2 α skip color branch),
  (part52_194_3 α skip color branch), (part52_194_4 α skip color branch), (part52_194_5 α skip color branch),
  (part52_194_6 α skip color branch), (part52_194_7 α skip color branch), (part52_194_8 α skip color branch),
  branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, branch [skip 479, color
  0x2523bc2c53100, color 0x4cb82e2098583, color 0x5d23bc2c32100, skip 577, color 0x5d23bc295a300, color
  0x4b23bc2c32100, color 0x4b23bb2902180, skip 373, color 0x44b0b915b0d01, color 0x523bc2c32100, skip 373, skip
  373, skip 373, skip 373, color 0x4523bc2c32100, skip 373, skip 373, skip 373], branch [skip 479, color
  0x38d843a418283, color 0x48b82e2298583, color 0x6412d33189404, skip 577, color 0x4b23bc2c32100, color
  0x4823bb2902180, skip 609, color 0xc16503189404, color 0x18d82ba298603, color 0x29e064d23c582, color
  0x60d843a418283, skip 741, color 0x38d82bc298203, color 0x43d828b098203, color 0x1cbbb295c200, color
  0x10b08a5833d01], branch [skip 479, color 0x2bb043a098583, color 0x4992d03809404, color 0x33b02ba098583, skip
  577, color 0x5b23bc2958b00, color 0x4b23bb2902180, skip 609, color 0x3e4d81d03aa06, color 0x18508a59bd301,
  color 0x2be0648a3c582, color 0x41b651380d984, skip 741, color 0x40b0e259b3d01, color 0xd30e259b0d01, color
  0x20b0e259b5281, color 0x45b02ba098583], branch [skip 479, color 0x2123bb2854100, color 0x48582bb098203, color
  0x5923bb3282100, skip 577, color 0x5b23bc2902300, color 0x3123bc2832100, skip 609, color 0x4030e115b0d01, color
  0x3923842832100, color 0x4aa3bb3102180, color 0x394934285ba00, skip 741, color 0x20382cb098583, color
  0x4123bc2832100, color 0x2030d25d30a81, color 0x10b0e25830d01], branch [skip 479, color 0x21a3bb28d4100, color
  0x4d382e2098583, color 0x59a0b432ba100, skip 577, color 0x9a0bc295a300, color 0x31a3bc28b2100, color
  0x49a0b3a902180, color 0x61a0b4295a380, color 0x1a3bc28b2100, color 0x49a0b3a95a180, color 0x39c8b4295ba00,
  skip 741, color 0x40b1625d33881, color 0x41a3bc28b2100, color 0x41a0bb295a180, color 0x5a582bc098203], skip
  479, branch [color 0xa23b43453900, skip 577, color 0x5b4bbb3154200, skip 1636, color 0x6223bc3c53100, skip
  1648, skip 741, color 0x223bc545b100, skip 1656, color 0x424bb43253900, skip 757], branch [color
  0x30a3bc5432100, color 0x48a3b43102180, skip 609, color 0xa3bc3c32100, color 0x28a3bc3932180, color
  0x38c93c545b200, color 0x40a3bc5432100, color 0x40a3bd5132180, color 0x54d82bc098203, skip 757], branch [color
  0x35a3bc5432100, color 0x4da3b1b402100, skip 609, color 0x65a3bc3c32100, color 0x2da3b9bc32100, color
  0x15cbbb315c200, color 0x5a3bc5432100, color 0x45a3b9d432100, color 0x54582bc098203, skip 757], skip 577,
  branch [color 0x323bc3c32100, color 0x4b23b8b932180, color 0x35cbbc395b200, skip 643, color 0x4323bc5430900,
  color 0x45a3bb315a180, color 0x35cbbb515c200, color 0x45a3bc515a300], branch [color 0x34a3bc3c32100, color
  0x4b23b9bc32100, color 0x134bbb315c200, skip 644, color 0x323bc5432100, color 0x4323b9d432100, color
  0x34a3bb545a100, color 0x464bb4325b900], branch [color 0x3ca3bb3102180, color 0x34a381b832100, color
  0x34a134503a180, skip 739, color 0x423bb3102180, color 0x44a3b1b402100, color 0x1c4bb1b103a00, color
  0x44a3bb3102180], skip 609, branch [color 0x4623bc3c30900, color 0x43a3bb315a180, color 0x2430e11530a81, color
  0x5a282bc098603, skip 659], branch [color 0x3ca3bc5430100, color 0x4023b9bc32100, color 0x2530e20530a81, color
  0x404bbb325c100, skip 660], branch [color 0x4a3b8b932180, color 0x44a3b98c32100, color 0x1bcbb1b15ba00, color
  0x42a3bc3932180, skip 755], branch [color 0x3c93c545b200, color 0x414bbc395b200, color 0x424bbb315a180, color
  0x11b0e26030a81, skip 757], skip 741, branch [], branch [], branch [], branch [], branch [], branch []], branch
  [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, branch [skip 479, color
  0x61b35100ab184, color 0x4a82ac1903d82, color 0x2381ac1905582, skip 577, color 0x6323bc2c32100, color
  0x5823bb2902180, skip 617, color 0x23a8428418d83, color 0xc36530189404, color 0x2b80641a3d582, color
  0x9b65300a9184, color 0x1183ac3a05182, color 0x143651018dc04, color 0x3802c1a3d582, color 0x1dbbb295c200, color
  0x65b00104bd089], branch [skip 479, color 0x6523bb2c52100, color 0x4baadc0905182, color 0x2399ac0905582, skip
  577, color 0x5b23bc2958b00, color 0x323bc2932180, color 0x60b0bc295b200, color 0x1b601380ac04, color
  0x9b601380dc04, color 0x2a905c0a3d182, color 0x9b601382d984, color 0x4393ac0a05182, color 0x4036533989004,
  color 0x2b905c023d182, color 0xb902c025d182, color 0x2db5811009c04], branch [skip 479, color 0x2123d3285b900,
  color 0x5433565038a01, color 0x5923bc2832100, skip 577, color 0x5b23bc2902300, color 0x3123bc2832100, skip 617,
  color 0x238042b098583, color 0x3923842832100, color 0x4aa3bb3102180, color 0x5d13b42813a00, color
  0x1c33bd5030a01, color 0x23802cb098583, color 0x4123bc2832100, color 0x2a102c048b982, color 0x2d198905b2605],
  branch [skip 479, color 0x21a3d328db900, color 0x4cb651398d804, color 0x59a3bc28b2100, skip 577, color
  0x9a0bc295a300, color 0x31a3bc28b2100, color 0x1a0b4293a180, color 0x61a0b4295a380, color 0x1a3bc28b2100, color
  0x49a0b3a95a180, color 0x39913428dba00, color 0x29a0b4315a380, color 0xbb162258bd01, color 0x41a3bc28b2100,
  color 0x41a0bb295a180, color 0x1219a5d2b0388], skip 479, branch [color 0xa23b43453900, skip 577, skip 2022,
  skip 1636, skip 2038, skip 1648, color 0x2a23b431d3900, color 0x223b43453900, skip 1656, color 0x1599a5ba48308,
  color 0x4333d3295ba00], branch [color 0x30a3bb345a100, color 0x30a3bc3102180, skip 609, color 0xa3bc3c32100,
  color 0x28a3bc3932180, color 0x389134345ba00, color 0x40a3bb345a100, color 0x40a3bb315a180, color
  0x40b33a200d281, color 0x40a3bc295a300], branch [color 0x35a3b4345a100, color 0x1da3b43402100, skip 609, color
  0x65a3bc3c32100, color 0x2da3b9bc32100, color 0x259134345a380, color 0x5a3bb345a100, color 0x45a3b1b45a100,
  color 0x932262030a81, skip 2204], skip 577, branch [color 0x323bc3c32100, color 0x4b23b8b932180, color
  0x3b1134345ba00, skip 1795, color 0x45a3bb3458900, color 0x45a3bb315a180, color 0x28102c025b982, color
  0x59582cc098203], branch [color 0x6323bc3c32100, color 0x4b23b9bc32100, color 0x1633bc395b200, skip 1796, color
  0x323bb345a100, color 0x4623b1b45a100, color 0x2d102c025b982, color 0x63cba01244a86], branch [color
  0x3b23bc3102180, color 0x3983b43402100, color 0x399134305ba00, skip 1891, color 0x423bb3102180, color
  0x41a3b43402100, color 0x2c902b820c182, color 0x4033bc215b180], branch [skip 609, color 0x320b4343a100, skip
  609, skip 609, skip 617, color 0x4320b4343a100, skip 617, skip 617], branch [color 0x4623bc3c30900, color
  0x43a3bb315a180, color 0x2d902c025b982, color 0x422844809ad83, skip 1811], branch [color 0x3ca3bc0432100, color
  0x4023b9bc32100, color 0x2c102c025b982, color 0x1d1893258285, skip 1812], branch [color 0x4a3b8b932180, color
  0x44a3b98c32100, color 0x2c102b825c182, color 0x42a3bc3932180, skip 1907], branch [color 0x39134345ba00, color
  0x421134345a380, color 0x421133b45a180, color 0x9b63a6030a81, skip 1909], branch [color 0x41b3be3830a01, skip
  2176, skip 2272, skip 2274, skip 1795], branch [], branch [], branch [], branch [], branch [], branch []],
  branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, branch [skip
  479, color 0xb805c0c95202, color 0x12b3621038d01, color 0x33c042a098583, skip 577, color 0x5b63bb2902180, skip
  609, color 0x1bc042a098583, color 0x2b80648a3c582, color 0x418e51380a984, color 0x1acbe11030d01, color
  0x40a82ca418583, color 0x434062a098583, color 0x649891930285, color 0x45c042a098583], branch [skip 479, color
  0x2123bb2854100, color 0x1433621038d01, color 0x5923bb285c100, skip 577, color 0x6133bc2832100, skip 609, color
  0x4923842833900, color 0x4aa3bb3104180, color 0x3921342c03a00, color 0x1c4be11030d01, color 0x40282cb098203,
  color 0x4123bc2c03100, color 0x43c2c0301aa03, color 0x404042b098203], branch [skip 479, color 0x21a3bb28d4100,
  color 0x4bc042a098583, color 0x59a3bb28dc100, skip 577, color 0x61b3bc28b2100, color 0x59b0b3a902180, color
  0x1a3bb28dc100, color 0x39a3b4290b980, color 0x39a0b4295ba00, color 0x33a0429098203, color 0x43a82ca098583,
  color 0x41a3bc28db100, color 0x41a3bb28dc180, color 0x5ba042c098203], skip 479, branch [color 0xa23b43453900,
  skip 577, skip 1636, skip 1648, color 0x2a23b431d3900, color 0x223b43453900, skip 1656, color 0x42c042d898203,
  color 0x4323bb2954200], branch [color 0x30e3bb345a100, color 0x58a3b43103980, skip 609, color 0xa3bc3c5b100,
  color 0x28a3b4315b980, color 0x60a3b4315ba00, color 0x40a3b4345b900, color 0x40a3bb315c180, color
  0x40b3091025281, color 0x40b3bc295a300], branch [color 0x1da3b43403900, skip 609, color 0x2da3b9bc5b100, color
  0x63a134343da00, color 0x5a3b4345b900, color 0x45a3b1b45b900, color 0x952091032281, color 0x45a3b432db900],
  skip 577, branch [color 0x4e33b9bc32100, color 0x1623b4315ba00, color 0x2e33bc39b2100, color 0x363bb345a100,
  color 0x4363b9b45a100, color 0x42c042a098583, color 0x4363bb325c100], branch [color 0x5a3b1b403900, color
  0x65a3b43103980, color 0x2d9bbb3102180, color 0x5a3b43103980, color 0x45a3b1b403900, color 0x1c23b1b103a00,
  color 0x45b3b42103980], skip 609, branch [color 0x3ca3bb3458100, color 0x4023b9bc5b100, color 0x41c042a098583,
  color 0x41c042a098583, color 0x3023bc2c5b100], branch [color 0x4a3b8b934180, color 0x44a3b98c5b100, color
  0x1ca3b9b934200, color 0x42a3b4315b980, color 0x44b3bc2932180], branch [color 0x623b4315ba00, color
  0x4123b4315ba00, color 0x3e23b4315b980, color 0x4623b4315ba00, color 0x4323bb295c200], branch [color
  0x94be23809501, color 0x429bbc3c32100, color 0x429bbb315a180, color 0x3aa1b4195ba00, color 0x429bbc395a300],
  branch [], branch [], branch [], branch [], branch [], branch []], branch [skip 7, skip 7, skip 7, skip 7, skip
  7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, branch [skip 479, color 0x6123832853900, color
  0x48582e3098203, color 0x5923842833900, skip 577, color 0x5b03bc2902300, skip 609, color 0x182842a098583, color
  0x4a83bb3102180, color 0x12104283b200, color 0x1c53e205b0d01, color 0x20582cb098583, color 0x412384285b100,
  color 0x53daa83041a03, color 0x291891d30285], branch [skip 479, color 0x1a3bb28d4100, color 0x4bb02e2098583,
  color 0x1a3bb28dc100, skip 577, color 0x9b0bc295a300, color 0x1a0b4295b980, color 0x1ba842a098583, color
  0x39a3b4290b980, color 0x1a13428dba00, color 0x1953e205b0d01, color 0x23b02cc098583, color 0x41a3bc28db100,
  color 0x41a3bb28dc180, color 0x5419d4a3dac07], skip 479, branch [color 0x823b43453900, skip 577, skip 2022,
  skip 1636, skip 2038, skip 1648, color 0x2823b431d3900, color 0x4623bb3450100, skip 1656, color
  0x2023b43453900, color 0x3023bb2954200], branch [color 0x3083bc3102180, skip 609, color 0x28a3b4315b980, color
  0xa3b4315ba00, color 0x40a3b4345b900, color 0x40a3bb315c180, color 0xd536201b8a81, color 0x40b3bc295a300],
  branch [color 0x3023b4345b900, color 0x1d83b43402100, skip 609, color 0x3863bb345a100, color 0x2823b9bc5b100,
  color 0x1023b4315ba00, color 0x45a3bb3458100, color 0x4023b1b45b900, color 0x8320e01b2281, color
  0x4023b432db900], skip 577, branch [color 0x4db3b8b932180, color 0x323b4315ba00, color 0x5b3bc395a300, color
  0x45a3bb3458900, color 0x45a3bb315c180, color 0x413044a098283, color 0x59302cc098203], branch [color
  0x3b03bc3102180, color 0x32104305b980, color 0x2b03bc3102180, color 0x3033bc0132180, color 0x4183b43402100,
  color 0x1c03b1b103a00, color 0x4033bb215c180], branch [skip 609, skip 609, skip 609, skip 609, skip 609, skip
  609, skip 609], branch [color 0x4623bc3c30900, color 0x43e3bb315a180, color 0x41a842a098583, color
  0x41a842a098583, color 0x43b3bc295a300], branch [color 0x44a3b8b930180, color 0x44a3b98c5b100, color
  0x1ca3b9b934200, color 0x42a3b4315b980, color 0x44b3bc2932180], branch [color 0x3823bb3158200, color
  0x4023b4315ba00, color 0x3823b4315b980, color 0x4023b4315ba00, color 0x3023bb295c200], branch [color
  0x41d3e23830d01, color 0x4023b431db900, color 0x3823b4315b980, color 0x3821b4195ba00, color 0x4033bc295a300],
  branch [], branch [], branch [], branch [], branch [], branch []], branch [skip 7, skip 7, skip 7, skip 7, skip
  7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, branch [skip 479, color 0x2188b42853900,
  color 0x61cd891502285, color 0x5988b4283a100, skip 577, color 0x59b3b8a882300, color 0x6188b4283a100, color
  0x6188b42902380, color 0x398883a832100, color 0x3988b42903a00, color 0x2988b43102380, color 0x3188648243d82,
  color 0x4188b3ac02100, color 0x4188bb2902180, color 0x38c64e103d82], skip 479, branch [skip 2018, skip 577,
  skip 2022, skip 2038, color 0xe33513e0d984, skip 2046, skip 1656, color 0x181d890532285, color
  0x4333bc2852100], branch [color 0x5496183809404, skip 609, color 0x4883bc3c32100, color 0xc92e43083d82, color
  0x10b32a280b501, color 0x2c8864013d582, color 0x2c9062820bd82, color 0x40b3bc2902300], branch [color
  0x15402ca098583, skip 609, color 0x2896183b09404, color 0x2c09e43103a02, color 0x819890532285, color
  0x298864813c202, color 0x299064048ba02, color 0x45b3bc285a100], skip 577, branch [color 0x4db380b85a100, color
  0x25b3b8b902300, color 0xdb3b8b902300, color 0x35b3b88c02100, color 0x280864823c582, color 0x281064020bd82,
  color 0x45b3b8a104300], branch [color 0xe33bc3c02100, color 0x2633bc3c02100, color 0x2e33bc3982100, color
  0x1d105c00e3a02, color 0x2d906400bd202, color 0x2d106400dba02, color 0x4633bc205b100], skip 609, branch [color
  0x622844c098583, color 0x2c0864823d582, color 0x2c1064820bd82, color 0x5a2844c098603, color 0x43b3b8a902300],
  branch [color 0x4483b8bc30100, color 0x4483b9bc32100, color 0x2c1064048ba02, color 0x4483b4325b900, color
  0x432b843832100], branch [color 0x1a9064020bd82, color 0xa9064048ba02, color 0x421133b05a180, color
  0x9c6626030a81, color 0x43a934305ba00], branch [color 0x41c3e23830d01, color 0x9b3aa280d301, color
  0x429bbb3102180, color 0x289064020bd82, color 0x42b3bc3902300], branch [], branch [], branch [], branch [],
  branch [], branch []], branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7,
  skip 7, skip 7, skip 7, skip 7, skip 479, branch [skip 2018, skip 577, skip 2022, skip 1636, skip 2038, skip
  1648, color 0x2b90b3b1d2100, skip 2046, skip 1656, color 0x4213bb20d4100, color 0x3213b428d3900], branch [color
  0x3093bb345a100, color 0x3093bc3402180, color 0x390b4343a100, color 0x2b8930b43a180, color 0xc13bb30da100,
  color 0x4093bb345a180, color 0x54a02e4098203, color 0x40b3bc295a300], branch [color 0xd90b4343a100, color
  0x1d90b4303a100, color 0x6593bc38b2100, color 0x2b8934343a180, color 0x590b4343a100, color 0x4590b1b43a100,
  color 0x4c4651130d984, color 0x3413bc28b2100], skip 577, branch [color 0x90b4343a100, color 0x4b0930b43a180,
  color 0x2890bc39da300, color 0x4310b43438900, color 0x45b13390da180, color 0x410844a418283, color
  0xe36626010d01], branch [color 0x3e10b4343a100, color 0x490934343a180, color 0x2e10b431ba100, color
  0x610b4343a100, color 0x46311310ba180, color 0x494651100d984, color 0x4313bb20dc100], branch [color
  0x3810b4343a180, color 0x398083343a100, color 0x2810b4343a180, color 0x410b3b05a180, color 0x4190b4303a100,
  color 0x1c2131b083a00, color 0x40313420db980], branch [color 0xe13bc38b2100, color 0x4393bb30da180, color
  0x3e20b4315ba00, color 0xc36611038d01, color 0x43b13c28da300], branch [color 0x3c93bc00b2100, color
  0x4013b9b8b2100, color 0x3810b3b45a100, color 0x3810b4343a100, color 0x3010b42c3a100], branch [color
  0x48930b43a180, color 0x3c8934343a180, color 0x1ba3b1b10ba00, color 0x3a90b3b45a180, color 0x44b0b3a95a180],
  branch [color 0x290b431da380, color 0x3a90b431ba100, color 0x4293bb30da180, color 0x3a91b418dba00, color
  0x43b0bc295a300], branch [], branch [], branch [], branch [], branch [], branch []], skip 7, skip 7, skip 7,
  skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 479,
  branch [branch [skip 1636, skip 1648, skip 2018, skip 7, skip 7], skip 577, branch [skip 1648, skip 2022, skip
  7, skip 7], skip 1636, branch [skip 1656, skip 2034, skip 2034], skip 1648, branch [skip 7, skip 7, color
  0x42b3bb31d2100], branch [skip 7, skip 7, skip 7], skip 7, skip 7, skip 7, skip 7], branch [branch [color
  0x2b0bb9bc32100, color 0x160bb4315ba00, skip 7, skip 7], branch [color 0x18bb43402100, color 0x3b093c3402180,
  skip 7, skip 7], skip 609, branch [color 0x400bb9bc32100, color 0x250b62050b281, color 0x300bbc3ab2100], branch
  [skip 7, color 0x1a8bb9b934200, color 0x34c3b8a932180], branch [skip 7, skip 7, color 0x430bb4295ba00], branch
  [skip 7, skip 7, skip 7], skip 7, skip 7, skip 7, skip 7], branch [branch [color 0x29dbb8bc32100, color
  0x135bb4315ba00, skip 7, skip 7], branch [color 0x39dbb43402100, color 0x385933b45a180, skip 7, skip 7], skip
  609, branch [color 0x465bb9bc32100, color 0xc12091032281, color 0x3643bc3ab2100], branch [skip 7, color
  0x1adbb9bc32100, color 0x32c3b9bab2100], branch [skip 7, skip 7, color 0x43d933b2dc200], branch [skip 7, skip
  7, skip 7], skip 7, skip 7, skip 7, skip 7], skip 577, branch [branch [color 0x4033b9bc32100, color
  0x305bbb3c5a100, color 0x405bbc395a300], branch [skip 7, color 0x1bb3b0b15ba00, color 0x42b3b8b932180], branch
  [skip 7, skip 7, color 0x435bbc395b200], branch [skip 7, skip 7, skip 7], skip 7, skip 7, skip 7, skip 7],
  branch [branch [color 0x4633b9bc32100, color 0x3643bc395b200, color 0x5a3042c098603], branch [skip 7, color
  0x1bc3b1b15ba00, color 0x42b3bc3932180], branch [skip 7, skip 7, color 0x4163b4315ba00], branch [skip 7, skip
  7, skip 7], skip 7, skip 7, skip 7, skip 7], branch [branch [color 0x439bb43400900, color 0x1e43b1b103a00,
  color 0x43b3bc305a180], branch [skip 7, color 0x1833b9b402100, color 0x431b843832100], branch [skip 7, skip 7,
  color 0x43b23c3102180], branch [skip 7, skip 7, skip 7], skip 7, skip 7, skip 7, skip 7], branch [skip 609,
  skip 609, skip 609, skip 609, skip 7, skip 7, skip 7, skip 7], branch [branch [], branch [], branch [], branch
  [], branch []], branch [skip 7, branch [], branch [], branch [], branch []], branch [skip 7, skip 7, branch [],
  branch [], branch []], branch [skip 7, skip 7, skip 7, branch [], branch []], branch [skip 7, skip 7, skip 7,
  skip 7, branch []], branch [skip 7, skip 7, skip 7, skip 7, skip 7], skip 7, skip 7, skip 7, skip 7, skip 7,
  skip 7]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
private def cert52_194 := need_of_pair_third (52,194) tree52_194 (by
  rw [thirdPool_eq]
  decide +kernel)

private def part52_200_0 (α : Type) (skip color : Nat → α) (branch : List α → α) : α :=
  branch [branch [color 0x3565bb038ca01, color 0x483a943205582, color 0x83a943204d82, skip 7, skip 7, skip 7,
  skip 7, color 0x402b92b204582, color 0x82a12b183d82, color 0x282b923204582, color 0x59e58a00b4d01, color
  0x4de33a038cd01, color 0x182a12b384582, color 0x382b928a04582, color 0x202a12b083d82, color 0x5de08b0124d01,
  color 0x59853b344a100, color 0x29053b344a180, color 0x59053c51ca300, color 0x31853b344a100, color
  0x31053c304a180, color 0x31053430cba00, color 0x403a94b205582, color 0x48853b315a180, color 0x4b608a0534e01,
  color 0x183a943204d82, color 0x41853b344a100, color 0x41053b3412180, color 0xde30e0524a81, color
  0x282b92b204582, color 0x41853c294a300], skip 784, branch [color 0x33e58a00b4d01, color 0x53e08b034d201, color
  0x2be08a04b1501, skip 7, skip 7, skip 7, skip 7, skip 784, skip 784, skip 784, color 0x3e58a18b4d01, skip 784,
  color 0x5be08a04b3d01, skip 784, color 0x43e08a05b4d01, color 0x13e08b05a4d01, color 0x58853b31ca100, color
  0x4cab603013d82, color 0x30853b31ca100, color 0x853b314a180, color 0x30853b314c200, skip 784, color
  0x63cde204b0d01, skip 784, skip 784, skip 784, skip 784, skip 784, color 0x503ae43394802], branch [skip 7, skip
  7, skip 7, skip 7, color 0x13658a00b4d01, color 0x2204bb3152480, color 0xcae12b183d82, color 0x53658a00b4d01,
  color 0x4de5ba030cd01, color 0x3d9c2e0ac8203, color 0x31d8a58b4d01, color 0x43658a00b4d01, color
  0x5b630a0094d01, color 0x5358a00e4b01, color 0x2a053b314a180, color 0x5a053cd15a300, color 0x4a053cd15a300,
  color 0x494d03305a180, color 0x31053b30cc200, color 0x434d8a00b1501, color 0x4a053b315a180, color
  0x1b658a00b4d01, color 0xb658a00b3d01, color 0x15358a00e4b01, color 0x42053b314a180, color 0xd658b00a4a81,
  color 0x4ae12b103d82, color 0x42053ca95a300], branch [skip 7, skip 7, skip 7, skip 7, color 0x22053b314a580,
  skip 784, color 0x6192ac0c83d82, color 0x6365bd04b0a01, color 0x565bb1b0ca01, color 0x3d65bb030ca01, color
  0x3992ac0c85582, color 0x43633d050ca01, color 0x1565bb030ca01, color 0x535bb030ca01, color 0x2a053b314a180,
  color 0x6565bb030ca01, color 0x651b3a018cb01, color 0x2053b314a180, color 0x31055330cba00, color
  0x154dbb030d201, color 0x5a053b314a180, color 0x1d4dbb030d201, color 0xd65bb030ca01, color 0xd35bb030ca01,
  color 0x42053b314a180, color 0x2565ba030ca81, color 0xd65bb030ca01, color 0x2992ac3483d82], branch [skip 7,
  skip 7, skip 7, skip 7, skip 784, skip 784, color 0x82e12b183d82, color 0x53608a04b1501, color 0x3658a18b1501,
  color 0x4d65ba0309501, color 0x2b188a01b1501, color 0x43608a05b1501, color 0x5d108b0324d01, color
  0x2153b35cc100, color 0x2a053b314c180, color 0x561b620189301, color 0x5a053b304c180, color 0x32053b30cc200,
  color 0x4a053b315c180, color 0x1b608a1034d01, color 0x42c62c8c18203, color 0xd65b20309501, color
  0x42053b314c180, color 0xd658b0321281, color 0xb658a1034d01, color 0x158c42c298203], branch [skip 7, skip 7,
  skip 7, skip 7, skip 784, skip 784, skip 784, color 0x64e2943083d82, color 0x4658a18b4d01, color
  0x4c65ba030cd01, color 0x1ce2943083d82, color 0x31b2a298cd01, color 0x5c608a0314d01, color 0x435e2050cb01,
  color 0x284d3b315a180, color 0x42e08a0534e01, color 0x531b62018cb01, color 0x30a503304ba00, color
  0x48e2943483d82, color 0x40ba943104d82, color 0x1ce2943083d82, color 0xb632a050cb01, color 0x41053b304a180,
  color 0xc658b0324a81, color 0x2cae62b093802, color 0x54e2943083d82], skip 7, skip 7, skip 7, skip 7, skip 784,
  skip 784, skip 784, skip 784, branch [color 0x63361d8a501, color 0x658a18b4d01, color 0x60658a18b4d01, color
  0x519b62058cb01, color 0x3053ca932180, color 0x4b053ca8b4200, color 0x40658a10b4d01, color 0x2be2943483d82,
  color 0x658a18b4d01, color 0x48658a18b4d01, color 0x8658a18b3d01, color 0x10e332058cd01, color 0x1060d21d34881,
  color 0x59853ca934200, color 0x18e08a05b4d01], skip 784, branch [color 0x539c2e0ac8203, color 0x5e08a04b3d01,
  color 0x65988a01b3d01, color 0x58353b2902180, color 0x15e08a0533a81, color 0x639c2c8ae0203, color
  0x29e290303c582, color 0x1de08a3834d01, color 0x65c88a0363d01, color 0xae332058bd01, color 0x15608a05b3d01,
  color 0x1b53b2948200, color 0x1ae12b483d82], skip 784, branch [color 0x591503284a100, color 0x62b503104a180,
  color 0x64608a05b4d01, color 0x311503284a100, color 0x2b50310cba00, skip 784, skip 784, color 0x1c608a05b4d01,
  color 0x4c608a05b4d01, skip 784, skip 784, skip 784, skip 784], branch [color 0x1953b28ca100, color
  0x29853b28ca180, color 0x61608b05a4d01, color 0x31853b28ca100, color 0x1853b28ca180, skip 784, skip 784, color
  0x19608b05a4d01, color 0x4de08a0314d01, skip 784, skip 784, skip 784, skip 784], branch [color 0x148c2ca298583,
  color 0x359501b04a100, color 0x35853b30ca100, color 0x404b620509301, color 0x2d853b314a180, color
  0x4865b2030cd01, color 0x24c62c8a98583, color 0x458513314a180, color 0x8658e0523281, color 0x45853b32ca100],
  branch [color 0x5a853b314a180, color 0x32853b314a180, color 0x32853b30ca180, skip 784, color 0x32853b394a180,
  color 0x42b03b014a180, color 0x42853b314a180, color 0x1a8531b14ba00, color 0x32853b294a180], branch [skip 784,
  color 0x453a94b484582, color 0x410c2ca298583, color 0x45853b314a180, color 0x46608b0524a81, color
  0x282e12b483d82], branch [skip 784, skip 784, color 0x2b053b31ca100, color 0xd1b62018bb01, color
  0x430513314a180, color 0xd1b3601a0a81, color 0x81b62018cb01], branch [skip 784, color 0x28053b314a180, skip
  784, skip 784, color 0x1c0531b04ba00, color 0x8658a0634d01], branch [skip 784, skip 784, color 0x2b053b30cc200,
  skip 784, skip 784, skip 784, color 0x61608a0534a81], skip 784, skip 784, branch [skip 784, skip 784, skip 784,
  skip 784, color 0x503a943384d82], branch [skip 784, skip 784, skip 784, skip 784, color 0xce58a0634d01], skip
  784, skip 784, skip 784, skip 784, skip 784, branch []]

private def part52_200_1 (α : Type) (skip color : Nat → α) (branch : List α → α) : α :=
  branch [branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 255, color 0x61022c0983d82, color 0x13b5e554b0a01,
  skip 255, color 0x1902acba04582, color 0x3902ac8a04582, color 0x3d5e35b0d201, color 0x13d5e35b0d201, color
  0x221d53344b900, color 0x19822c5103a02, color 0x1102ac5203d82, color 0x4902ac5203d82, color 0x51022c5483a02,
  color 0x49022c5083d82, color 0x29022c5403d82, color 0x43d5e1130d201, color 0x355b3e038d201, color
  0x3902ac5203d82, color 0x902ac3203d82, color 0x3102ac1a03d82, color 0x208091d32285, color 0xb5b3d53d8a01, color
  0xd35ba23b0a81, color 0x12bacd204582, color 0x2902acba04582], branch [skip 7, skip 7, skip 7, skip 7, skip 7,
  skip 271, color 0x42dc3909aa03, color 0x5535e114b0d01, color 0x515e21b09501, color 0x4d15ba5b09501, color
  0x2d13625989501, color 0x515e25b09501, color 0x5d59631320d01, color 0x221d34344b900, color 0x155b61100a301,
  color 0x29d63b314a180, color 0x3535e111b0d01, color 0x655889135e501, color 0x1358891536281, color
  0x5493620509301, color 0x283ae45203d82, color 0x1cd5e1130d281, color 0xd15e23b09501, color 0x45ac2b9098203,
  color 0x45ac2b9098203, color 0x2358891536281, color 0xd35e11030d01, color 0x45ac2b9098203], branch [skip 7,
  skip 7, skip 7, skip 7, skip 7, color 0x4535e201b0d01, color 0x1535e201b0d01, color 0x1535e201b0d01, color
  0x5d35e201b0d01, color 0x4d35ba01b0d01, color 0x5d5b62018bd01, color 0x4535e201b0d01, color 0x5d5b620190d01,
  color 0x21d34344b900, color 0x35362018d301, color 0x535e201b0d01, color 0x6535e201b0d01, color 0x65308a01b6501,
  color 0x1d588a0316281, color 0x4513620189501, color 0x5d35e201b0d01, color 0x1d35e201b0a81, color
  0xd5b62018bd01, color 0xb5362018d301, color 0xd35e201b0d01, color 0x9d58b0325281, color 0xd35e201b0d01, color
  0x3108090532285], branch [skip 7, skip 7, skip 7, skip 7, skip 7, color 0x4082d45203d82, color 0x88262d183d82,
  color 0x3082e25203d82, color 0x4358a18b6501, color 0x4c35ba5bb0d01, color 0x1882e4ba04582, color
  0x3882e4d204582, color 0x3882e45203d82, color 0x290262d083a02, color 0x188262d103a02, color 0x2882645103d82,
  color 0x490262d083d82, color 0x51025ad083a02, color 0x902e45203d82, color 0x2902645083d82, color
  0x290262d083a02, color 0x2883e2b204582, color 0x190262d083d82, color 0xb5b2a2d0e301, color 0x293ae450a3802,
  color 0x593ae4520b802, color 0xaa645103d82, color 0x5082e4ba04582], branch [skip 7, skip 7, skip 7, skip 7,
  skip 7, color 0x4a0dab9298203, color 0x620dab9298203, color 0x535e626490d01, color 0x31d8a5896501, color
  0x4283acb204582, color 0xa0c2b9298203, color 0x4e08091932285, color 0x435e25930d01, color 0x211d3430cb900,
  color 0x520e2b9298203, color 0x8b22b9298203, color 0x5b10bc51ca300, color 0x5a0e2b9298203, color
  0xa0e2b9298203, color 0x5a0e2b9298203, color 0x53588a0516301, color 0x2c02e43203d82, color 0x220e2b9298583,
  color 0x420e2b9298203, color 0x420e2b9288203, color 0x420e2b9298203, color 0xb5e626010d01, color
  0x16508a5b15601], skip 7, skip 7, skip 7, skip 7, skip 7, branch [skip 267, color 0x1d03c2ba05582, skip 1048,
  color 0x250242b885582, color 0x4503c2ba05582, color 0x2254bb31d4100, color 0x5a1cbc5432100, color
  0x2a54bb315a180, color 0x5a1cbc515a300, color 0x321cbc5432100, color 0x3254bc3102180, color 0x339a3430cba00,
  color 0x5e02d4d203c02, color 0x254bc39b2100, color 0x4a0cbc3932180, color 0x4b924c51b3a00, color
  0x5502c4c203d82, color 0x1e02c4d203d82, color 0x421cbc5432100, color 0x4254bb315a180, color 0x639a34314ba00,
  color 0x421cbc295a300], branch [color 0x11de0d8b2501, color 0x2e02428983d82, color 0x5c48d331a9404, color
  0x2a08091d34a85, color 0x592ba58a30388, color 0x48d23b31d4100, color 0xe35ab9298203, color 0x3a08091d34285,
  color 0x52825a8983a02, color 0x3208091d5ca85, color 0x309a34314ba00, color 0x202dc3909ad83, color
  0x3865ab90c1a03, color 0x2882645183d82, color 0x489a3d3934200, color 0x5865ab909e203, color 0xa08090534285,
  color 0x208091d34a85, color 0x4dc9d13b0c184, color 0x3208090534a85], branch [color 0x11de25cb0d01, color
  0x2b02c23a05582, color 0x51588a3cb6501, color 0x3625ab9098583, color 0x2125abb098583, color 0x49523431d3900,
  color 0x515b65500a301, color 0x11242bb098583, color 0x195b52548e301, color 0x825ab9298583, color
  0x311a3430cba00, color 0x45588914b6501, color 0x2a83a4d204582, color 0x2b02e25203d82, color 0x4b92343193a00,
  skip 735, color 0x41588a3cb6501, color 0x95b52548e301, color 0x95b6554a0a81, color 0x50d5d25cb0e01], branch
  [color 0x301de25d0ca81, color 0x15d362180d301, color 0x1de25cb0d01, color 0x3b0d081832285, color
  0x1853621d8d301, color 0x60558a18b5581, color 0x1053621d8d281, color 0x4013621d89501, color 0x1e0d08305a285,
  color 0x2b82e45203d82, color 0x18558a58b5281, skip 639, color 0x4058e21d33881, color 0x853621d8d301, color
  0x1050e21db5081, color 0x5c51bc9934200, skip 651], branch [color 0x4d1d3b2c5a100, color 0x14d33a580d301, color
  0x1282c3ba05582, color 0x54d5ba5bb0e01, color 0x64d33a598d301, color 0x5cd5ba5bb0e01, color 0x14d33a5b8d281,
  color 0x45933a4b89501, color 0x54db3a038e301, color 0x2a82e4d203c02, color 0x1dd5ba4bb0a81, color
  0x55b5ba4bb0e01, color 0x1a83c2ba05582, color 0xcd33a5b8d301, color 0x2a2bc4bca5002, color 0x61d1bb294c200,
  color 0x2abc4ba05582], branch [color 0x298212d384202, color 0x15d362380d301, color 0x15db623858d01, color
  0x63503429ca100, color 0x35034294a180, color 0x5b183d28b4200, color 0x23ac2c9098583, color 0x55db62050bb01,
  color 0x2982e3ba04582, color 0x1dd88a3d36281, color 0x58e42b9298203, color 0xddb623d0ab01, color
  0x1448d231a9404, color 0x451bb195ca00, color 0x15d88a3836501], branch [color 0xb82128c84202, color
  0x2b825a8984202, color 0x284bd13b09c04, color 0x1e0d4bb29404, color 0x360d091902285, color 0x21b1d4b809184,
  color 0x5608091932285, color 0x185362598d301, color 0x2b82e38a04582, color 0x41b1d4b809184, color
  0x5488091932285, color 0xe08090132285, color 0x2bbadc8ca4002, color 0x49b1d4b809184, color 0x60d091930285],
  branch [color 0x211d3b284c100, color 0x145b65500a301, color 0x8362b9298203, color 0x3a88091d32285, color
  0x52025ab884202, color 0x5261d4bb09184, color 0x202e2b9098583, color 0x1a880931d2285, color 0x2a0263b884582,
  color 0x5288091d32285, color 0x4835d25d30e01, color 0xa880901b2285, color 0x2882a4ba04582, color
  0x28d0911b0285, color 0x4035ab9098203], branch [color 0x219d3b28cc100, color 0x115362580d301, color
  0xbb22b9298203, color 0x5998bc294a300, color 0x6351bb18ca100, color 0x351bb28ca180, color 0x222e2b9098583,
  color 0x55db620510b01, color 0x2b82e45203d82, color 0x238e2b9298583, color 0x49508b5b25601, color
  0x25d88b3926501, color 0x40d1bb1c4a100, color 0x1234d23989404, color 0x4235ab9098203], branch [skip 1632, skip
  1636, skip 1636, skip 1648, skip 1648, color 0x349d3c395b200, skip 1656, skip 1656, color 0x44d23431d3900,
  color 0x431d3b294c200], branch [color 0x15342b9098203, color 0x10b62b9298203, color 0x2d362b9098203, color
  0x415361100a301, color 0x3a8262d183a02, color 0x3d0e2b9298203, skip 640, color 0x45d03b31ca100, color
  0xdb65500a301, color 0x54362b9098203, color 0x3c362b9098203], branch [color 0x10b42b9298203, color
  0x51025ad483a02, color 0x29322b9098203, color 0x3ad63b314a180, color 0x505b6204d8b01, color 0xab6421098583,
  skip 735, color 0x42d03b314a180, color 0x40b62b9298203, color 0x40b6421498283, color 0x1508a5cb5601], branch
  [color 0x19642b9098203, color 0x2c82e45203d82, color 0x610c2b9298203, color 0x1b88090532285, color
  0x15c8d03b29404, color 0x35d1bb194c200, skip 655], branch [color 0x2d025c5483a02, color 0x2d025c5483a02, color
  0xd025ab483a02, color 0x43503b31ca100, color 0xe5b5251d8b01, color 0x3651bb1c4a100, skip 656], branch [color
  0x212e2b9098583, color 0x56588a055e301, color 0x45b1d4bd09184, color 0x40503b314a180, color 0x1b080901da285,
  color 0x31d1bb184c200, skip 751], branch [color 0x4b18b4314ba00, color 0x515b32050e281, color 0x2c02e45203d82,
  color 0x318b4314ba00, color 0x1249d13b0d984, color 0x1249d23b09184, skip 753], branch [color 0x422e2b9098583,
  color 0x422e2b9098583, color 0xc5b611520a81, skip 655, color 0x122e2bc098583], branch [color 0x38503b31ca100,
  color 0xd5b620558b01, color 0x25588a0536281, skip 656, color 0x3188090532285], branch [color 0x438835314a180,
  color 0x2b82628c83a02, color 0x2baa6454db802, skip 751, color 0x3abae4d23c002], branch [color 0x3c983d5134200,
  color 0x438e2b9298203, color 0x1449d23b09184, skip 753, color 0x140e2ba298583], branch [skip 639, skip 640,
  skip 735, skip 737, skip 639], branch [], branch [], branch [], branch [], branch [], branch []]

private def part52_200_2 (α : Type) (skip color : Nat → α) (branch : List α → α) : α :=
  branch [branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 1024, skip 1120, skip 259, skip 259, color
  0x494d101832085, skip 355, color 0x1a1cbd28b2480, color 0x221cbb3154480, color 0x5a1cbd5132480, color
  0x2a1cb9d132480, color 0x5a1cbd515a300, color 0x4a1cbd515a300, color 0x4a1cb9d102300, color 0x231cbd50b2480,
  color 0x621cbd3932480, color 0x4a04bd39b2100, color 0x5a3ccd5132180, color 0x5c9ccd5133a00, color
  0x42183d5132480, color 0x421cbd5132480, color 0x421cb9d132480, color 0xb458a20b5281, color 0x4585ab9298203,
  color 0x421cbd295a300], branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, color 0x63408e1532a01, color
  0x6545d3130e201, color 0x5a1cbb295c480, color 0x4b45be138d201, color 0x2b408e11b5201, color 0x545d3130e201,
  color 0x5d408b1326501, color 0x224d3b31cc100, color 0x254332100e501, color 0x29ce3b314a180, color
  0x6345b6118d201, color 0x65408b135e201, color 0x321ccb30dba00, color 0x4d84bb31da100, color 0x24c08a935e501,
  color 0x621ccb315ba00, color 0xd45e33b09201, color 0xd45e3130aa01, color 0x55408b135e201, color 0xd45e31320a81,
  color 0xb458e1035201, color 0x4583c29298203], branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, color
  0x6535a601b0d01, color 0x51c5e3030d201, color 0x1d358a00b6501, color 0x49c5bb030d201, color 0x5d308e01b3a01,
  color 0x41c5e3030d201, color 0x11c5e3030d201, color 0x204bb31d4100, color 0x5a04cb31db900, color
  0x2a04cb315b980, color 0x61d463030d201, color 0x204cb315b980, color 0x3204cb30dba00, color 0x4d34630189201,
  color 0x3a04cb315b980, color 0x21ccb315ba00, color 0xd3463018ba01, color 0x4204cb31db900, color
  0x4204cb315b980, color 0x9c58b0325281, skip 1808, color 0x1303ae4298203], branch [skip 7, skip 7, skip 7, skip
  7, skip 7, skip 7, color 0x6435ae2d30a01, color 0x6435d3548e201, color 0x455e31b0d201, color 0x2902e43885582,
  color 0x5c308abd36201, color 0x3903d28c84582, color 0x4343622590d01, skip 2018, color 0x5043ae1298203, color
  0x2043ae1298583, color 0x141384829c203, color 0x5843ae1298203, color 0x309ccb3103a00, color 0x4c5463130d201,
  color 0x3455e3030d201, color 0x902d43083d82, color 0xc54633b0d201, color 0xc55ab2b0d201, color 0x4043ae1298203,
  color 0xc35e22530a81, skip 1904, color 0x5103d2b884582], branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip
  7, color 0x5883ae1298203, color 0x6345d35490a01, color 0x3458b1895201, color 0x42842cb385582, color
  0x5b408b3d16201, color 0x43251398dc04, color 0x4308b5596201, skip 2018, color 0x591cbb30da100, color
  0x2203ae1288583, color 0x1093ac829c203, color 0x311cbb30da100, color 0xa03ae1298203, color 0x2c03d4b484582,
  color 0x4904bb30da100, color 0x2c02d43483d82, color 0x4345e33d10a01, color 0x411cbb30da100, color
  0x4203ae1288203, color 0xb45e22510a81, color 0xb45e36010a01, color 0x5382d43403d82], skip 7, skip 7, skip 7,
  skip 7, skip 7, skip 7, branch [color 0x6458e18b5201, color 0x2e03c28985582, color 0x5e408e3d32a01, color
  0x2602d40983d82, color 0x16422625b0d01, color 0x48ca3b31d4100, color 0x28dcbb315a180, color 0x4a83d28984582,
  color 0x30dcbb31da100, color 0xdcbb315a180, color 0x309a5b314ba00, color 0x2a83d48984582, color
  0x4884bb31da100, color 0x48dcbb315a180, color 0x589a5b314ba00, skip 1792, color 0x1a83d28984582, color
  0x40dcbb315a180, color 0xe42262530a81, color 0x5602d40983d82], branch [color 0x545e31c8d201, color
  0x5cc5bd53b0a01, color 0x5645d33c8e201, color 0x3b03d28c84582, color 0x1645d3548e201, skip 2018, color
  0x5045e5548b201, color 0x5645d3548e201, color 0x1e45d2548b601, color 0x56408b54de201, color 0x311a3b30cc200,
  color 0x4d45e3148d201, color 0x4904bb31da100, color 0x4e45d3548e201, color 0x5d1a3b314c200, skip 1888, color
  0xd45e33c8d201, color 0xe45d3548e201, color 0xd458a24b5281, color 0x60c5e554b0a01], branch [color
  0x3045e31d0ca01, color 0x2043621d8d301, color 0x408e1cb5201, color 0x6054631d8d201, color 0x1843621d8d301,
  color 0x31cb9a932480, color 0x1043621d8d281, color 0x4845e31d09201, color 0x3621021042d86, color
  0x39c99c9022d87, color 0xb82d43483d82, color 0x4845e31b0d201, color 0x845e31d0ba01, color 0x843361d8d201, color
  0x1040e21db5081, color 0x59c9bca934200, color 0xc08e1db5201], branch [color 0x254d3b29cc100, color
  0x5d1cbb32da100, color 0x1282c3bc85582, color 0x5282d4bc84582, color 0x631cbb2d5a100, color 0x51cb9a95a300,
  color 0x351ccb28dba00, color 0x4cd43b138d201, color 0x4d04bb29da100, color 0x25c5be4bb0d01, color
  0x1dc5bb4b8d201, skip 1791, color 0xcd43b3d8d201, color 0x4383ae1298203, color 0xcc5bd53b0a01, color
  0x61c9bb294c200, skip 1803], branch [color 0x2382941c85582, color 0x25c362380d301, color 0x5c08b3cdd201, color
  0x65c336398d201, color 0x31839a94a300, color 0x2dc08b3d16201, color 0x4dc08e3d31201, color 0x55c336050ba01,
  color 0x2b82d01cbc582, color 0x1dc08a3d36281, color 0x1d03d2bc84582, color 0xdc3363d0aa01, color
  0xdc3653d58a01, color 0x19cbb295c200, color 0x2806529b84582], branch [color 0xb82940c82582, color
  0x2b83d28982582, color 0x1382d38c84582, color 0x5383d28c84582, color 0x31cb9a95a300, color 0x631ccb28dba00,
  color 0x2b83d48c84582, color 0x2b82d40c82582, color 0x2b82d38c84582, color 0x2b83d28c84582, color
  0x1b83d28c84582, color 0x1b83d28c84582, color 0x2b82d38c84582, color 0x2b83d28c84582, color 0x2b83d28c84582],
  branch [skip 2018, color 0x591cbb3282100, color 0x445e554b0a01, color 0x40408d55b6201, color 0x311cbb285a100,
  color 0x311ccb2883a00, color 0x4845d3150e201, color 0x4904bb2982100, color 0x5abccb3102180, color
  0x5a9ccb3103a00, skip 2276, color 0x845d33d0e201, color 0x411cbb285a100, color 0x845d22530a81, color
  0xc45e55030a01], branch [skip 2018, color 0x599cbb28da100, color 0x5dc3622010d01, color 0x1213ac829c203, color
  0x6349bb18ca100, color 0x349bb28ca180, color 0x4943622589501, color 0x4984bb28da100, color 0x59bccb290a180,
  color 0x1dc3622510a81, color 0x4dc08a2316501, color 0x45c08b3d16201, color 0x419cbb28da100, color
  0x59408d55b6201, color 0xdc3622010d01], branch [skip 1632, skip 1636, skip 1636, skip 1648, skip 1648, skip
  2018, skip 1656, skip 1656, skip 2018, skip 2018], branch [color 0x1513ac829c203, color 0x359cb9b05a100, color
  0x359cbb30da100, color 0x65bccb31da100, color 0x2bdcc9b9b2100, color 0x159ccb315ba00, skip 1792, color
  0x45c83b31ca100, color 0x345e55030a01, color 0xa458a2035281, color 0x459cbb32da100], branch [color
  0x1493ae029c203, color 0x903ae1298203, color 0x329cb1b0dba00, color 0x3ace3b314a180, color 0x4a84b9b9b2100,
  color 0x5a9cb9b934200, skip 1887, color 0x42c83b314a180, color 0x2902d38c82582, color 0x1a9cb1b15ba00, color
  0x429cb9a95a300], branch [color 0x4d84bb31da100, color 0x4b3cb0b15a180, color 0x359cbb395c200, color
  0x2802d40c82582, color 0x4103ac9298203, color 0x35c9bb194c200, skip 1807], branch [color 0x633ccb31da100, color
  0x4e1cb9b95a300, color 0x131ccb315ba00, color 0x43483b31ca100, color 0xd45e551b0a01, color 0x3649bb194c200,
  skip 1808], branch [color 0x603ccb315a180, color 0x4b04b9b182100, color 0x5b1cc9b103a00, color 0x40483b314a180,
  color 0x431cb9b05a100, color 0x31c9bb184c200, skip 1903], branch [color 0x3b18bb314c200, color 0x4b04bb30da100,
  color 0x5b3ccb310a180, color 0x318bb314c200, color 0x431cbb30da100, color 0x431cb1b0dba00, skip 1905], branch
  [color 0xe3ccb31da100, color 0x3e3ccb315a180, color 0xa45e31520a81, skip 1807, color 0x5283d4bc84582], branch
  [color 0x38483b31ca100, color 0x4484b9b9b2100, color 0xd45e30520a81, skip 1808, color 0x4304bb29da100], branch
  [color 0x3db830b14a180, color 0x3dbcc989b2100, color 0x1c9cb9b934200, skip 1903, color 0x449cb9a95a300], branch
  [color 0x3d983b314c200, color 0x411ccb315ba00, color 0x3d94b1b193a00, skip 1905, color 0x431ccb295ba00], branch
  [skip 1791, skip 1792, skip 1887, skip 1889, skip 1791], branch [], branch [], branch [], branch [], branch [],
  branch []]

private def part52_200_3 (α : Type) (skip color : Nat → α) (branch : List α → α) : α :=
  branch [branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, color 0x533de080b2501, skip 276, color
  0xdc62b9298203, color 0x31de0d8b2501, color 0x45bde3030a501, color 0x5b3b0e0092501, color 0x5a053b31ca100,
  color 0x33de080b2501, color 0x4985bd514a300, color 0x633b36018a501, color 0x633d8a00b6501, color
  0x153de3030a281, color 0x403de3130a501, color 0x5b3de080b2501, color 0x1b3d8a00b5281, color 0x855e33b0a501,
  color 0xb3de080b2501, color 0x133de080b2501, color 0xd3d8b00a5281, color 0x5dc62b9298203, color
  0xdbde3030a501], branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, color 0x5325bb038d201, skip
  1044, color 0x3d25bb030d201, color 0x394aac0985582, color 0x4525bb030d201, color 0x1525bb030d201, color
  0x22055331cb900, color 0x325bb038d201, color 0x5325bb038e201, color 0x65233a018d301, color 0x6525bb030d201,
  color 0x13233a038d281, color 0x4325bb0389201, color 0x23d5e3030a501, color 0x1d25bb030d201, color
  0xd25bb030d201, color 0xd233a038d301, color 0xb25bd03b0a01, color 0xb25bb03a0a81, color 0xd25bb030d201, skip
  1812], branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, color 0x553de20309501, color
  0x53de21b09501, color 0x4b55ba0389501, color 0x2d3b620189501, color 0x453de20309501, color 0x59388b0312501,
  color 0x22053b31cc100, color 0x2985bb314a180, color 0x3605bb31ca100, color 0x5985bb3102180, color
  0x3185bb30cc200, color 0x12bde20309501, color 0x6185bb314c200, color 0xd3de20309501, color 0xb3de20509301,
  color 0x4185bb314a180, color 0x253de20309281, color 0xd3de20309501, color 0x45ac429498203], branch [skip 7,
  skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, color 0x543de3030a501, color 0x43de31b0a501, color
  0x4c55bb030a501, color 0x194ae4b884582, color 0x43dab298a501, color 0x5c388b0312501, color 0x343de2030ca81,
  color 0x43de3030a501, color 0x643de2830a501, color 0x643b36018a501, color 0x143de3030a281, color
  0x4c3de20309501, color 0x1c3de3030a281, color 0xc3de3030a501, color 0xb3b2e050a301, color 0x143de3030a501,
  color 0x243de3030a281, color 0xc3de3030a501, color 0x514ae4b884582], branch [skip 7, skip 7, skip 7, skip 7,
  skip 7, skip 7, skip 7, color 0x53388b0492501, color 0x33d8b1892501, color 0x4b508b0392501, color
  0x4240d331a9404, color 0x11b88b0312501, color 0x54388b0312501, color 0x59053b30ca100, color 0x3388b0492501,
  color 0x56388b0312601, color 0x16308a0195301, color 0x14388b035a501, color 0x413de20309501, color
  0x2c3ae3b184582, color 0x22462c8a98583, color 0x133de20510b01, color 0x12545a3b09404, color 0x23388b0512281,
  color 0xb3de26010d01, color 0x163de3030a501], skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, branch
  [color 0x53de31c8a501, color 0x5cd5bb038a501, color 0x53d5e3048a501, color 0x56188a04b6501, color
  0x5a388b0492501, color 0x49023b31d4100, color 0x653de204b0d01, color 0x1d3b62048d301, color 0x65388b04da501,
  color 0x31023b30cc200, color 0x453b620489501, color 0x4d388e04b2501, color 0x4d023b3194200, color
  0x4d3de3030a501, color 0xd3de3048a501, color 0xe3b52048e301, color 0xe3b0d04a6281, color 0x653de3048a501],
  branch [color 0x303de31d0a281, color 0x20008e1cb2501, color 0x603de098b2501, color 0x619b36058a501, color
  0x583de098b2501, color 0x103de31d0a281, color 0x403b621d89501, color 0x4db2a0025bb08, color 0x4409d13b0c184,
  color 0x483de31b0a501, color 0x4050e21db3881, color 0x10bb62058d301, color 0x1038e51d32081, color
  0x5981bca934200, color 0x18b88e05b2501], branch [color 0x5d053b29ca100, color 0x5b88e04b2501, color
  0x64d5ba03b0d01, color 0x649b3a038d301, color 0x5cd5bb038a501, color 0x14d5bb038a281, color 0x44d33a0389501,
  color 0x4aabe2b984c02, color 0x1cb88e0532281, skip 2196, color 0xcd5bb038a501, color 0xcbb62058d301, color
  0xcd5ba03b0d01, color 0x6181bb294c200, skip 2184], branch [color 0x21ab92bc84582, color 0x25d08e3832501, color
  0x65d332018bd01, color 0x5805bb2902180, color 0x15b88e0532281, color 0x18c62c9298203, color 0x41abe2bc84582,
  color 0x1db88e0532281, color 0x3280890d02605, color 0xdbb62050ab01, color 0x155362058bd01, color
  0x185bb294c200, color 0xa85091d82605], branch [color 0xbca940982582, color 0x2853d93b09c04, color
  0x62bde201b0d01, color 0x2b05091902605, color 0x19188b0512281, color 0x403de3118a501, color 0x2bc2e38984d82,
  color 0x4009d13b0c184, color 0x3485091902605, color 0x855e3398a501, color 0x15388e01b2501, color
  0x605091932605, color 0x615091d82605], branch [color 0x49053b2982100, color 0x4388e04b2501, color
  0x45388e05b2501, color 0x641b56050a301, color 0x143dd3050a281, color 0x443b620589501, color 0x2a42e3b884d82,
  color 0x1c3dd20530a81, color 0x4c3de3030a501, color 0xc5362058bd01, color 0xc3b65050a301, color 0xc3dd30520a81,
  color 0x3045ae1298203], branch [color 0x59853b28ca100, color 0x5b88b0492501, color 0x12462c9298203, color
  0x6301bb18ca100, color 0x301bb28ca180, color 0x41388b05a1501, color 0x4dc325ba28308, color 0x1db88b0512281,
  color 0x4db88b0312501, color 0x21508b05a3d01, color 0x15bb620510b01, color 0x21388e05b2501, color
  0x21388e05b2501], branch [skip 1632, skip 1636, skip 1636, skip 1648, skip 1648, color 0x23053b31ca100, skip
  1656, skip 1656, skip 2026, color 0x43053b29ca100], branch [color 0x603de204b0d01, color 0x5bb62018d301, color
  0x10388a04b5281, color 0x3a863b314a180, color 0x18388b04da281, color 0x483de3030a501, color 0x42508e3832501,
  color 0x83b62048d301, color 0x83d8e04b2281, color 0x58388e04b2501], branch [color 0x4b05b8b932180, color
  0x1cb88e0532281, color 0xc05bb31ca100, color 0x41462c9298203, color 0x3581bb194c200, color 0x59462c9298203],
  branch [color 0x463b320189501, color 0x3b1d093158605, color 0x1d3b36018a281, color 0xe3b36018a501, color
  0x153b65018a301, color 0x3601bb194c200, color 0x83b36018a501], branch [color 0x4c388a0531601, color
  0x1e388b055a281, color 0x9462c9298203, color 0x16388a055e301, color 0x3181bb1904200, color 0x83de20630d01],
  branch [color 0x3b00bb314c200, color 0x29388b055a601, color 0x300bb314c200, color 0x93b36050a281, color
  0x93dd20530a81, color 0x93de3050a281], branch [color 0xc3b620509301, color 0x41c62c9298203, color
  0x44b88b0521281, color 0xc3de3100a501, color 0x11c62ca298583], branch [color 0x3cb830815a180, color
  0x2cbae409ba002, color 0x48d1d93b2c184, color 0x2c3e62e1bc002, color 0x52c2e3b984d82], branch [color
  0x41b88e0532281, color 0x9bb36050a281, color 0x9bb520558a81, color 0x3c823b315c200, color 0x4509d13b0c184],
  branch [color 0xcbde3030a501, color 0xcbde3030a501, color 0x14bde3030a501, color 0x24bde3030a281, color
  0xcbde3030a501], branch [], branch [], branch [], branch [], branch [], branch []]

private def part52_200_4 (α : Type) (skip color : Nat → α) (branch : List α → α) : α :=
  branch [branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 371, color
  0x182be4bc84582, color 0x3e2be48c84582, color 0x33de25cb0d01, color 0x133de25cb0d01, skip 2018, color
  0x1e12e45482582, color 0x502be4d484582, color 0x562be45482582, color 0x4e3ae45083d82, color 0x5d422b9298203,
  color 0x433de214b0d01, color 0x2e42e4d482582, color 0xe42e4b483d82, color 0x1e2be4d484582, color
  0xd3b2a2c8d301, color 0x1338d254b6081, color 0x2e03e2d4dc002, color 0x62e645103d82, skip 755], branch [skip 7,
  skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 1139, color 0x282be49c84582, color
  0x292be48c84582, color 0x33de554b0a01, color 0x5b3b622490d01, skip 2018, color 0x631bd10489c04, color
  0x1c262c811c203, color 0x5053993b0dc04, color 0x8462a1298583, color 0x2a462a1498583, color 0x454dbb130d201,
  color 0x354b3e038d201, color 0x942acb483d82, color 0xd35be3c8d201, color 0xb3b2e2c8d201, color 0xb3de554b0a01,
  color 0xb3d8a24b5281, color 0x1ae646103d82, skip 1908], branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7,
  skip 7, skip 7, color 0x2bb621c89501, color 0x5abde214b0d01, color 0x2b3de211b0d01, color 0x2bde214b0d01, color
  0x5d3b6294a0d01, skip 2018, color 0x5a0e3b31cc100, color 0x320e3b31cc100, color 0x598e3b304a180, color
  0x318e3b314c200, color 0x20e3b31cc100, color 0x498e3b315c200, color 0xab5e23c89501, color 0x420e3b31dc900,
  color 0x418e3b314a180, color 0xabd8b1325281, color 0xabde21030d01, color 0x502be4bc84582], branch [skip 7, skip
  7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, color 0x1d3de204b0d01, color 0x4d3de201b0d01, color
  0x5d3b62018bd01, color 0x453de201b0d01, color 0x5d3b620190d01, skip 2018, color 0x33b62018d301, color
  0x653de201b0d01, color 0x65388a01b6501, color 0x11b88a04b5281, color 0x453b620189501, color 0x1d3de201b0a81,
  color 0xd3b62018bd01, color 0xb3b2a018d301, color 0xd3de201b0d01, color 0x9bd8b0325281, color 0xd3de201b0d01,
  color 0x13162a2298583], branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, color
  0x33de21c90d01, color 0x4283e2b4c5582, color 0x1bac64b483d82, color 0x11bb2a2c90d01, color 0x238ae43403d82,
  skip 2018, color 0x50c22e1298203, color 0x502b6034c3d82, color 0x58c22e1298203, color 0x15c22e1288203, color
  0x58c22c9298203, color 0x533de20490b01, color 0x25962c8a18583, color 0xb38aa2c95301, color 0x45922e3288203,
  color 0x2096424218283, color 0xb3de26010d01, color 0x5382e4b4c3802], skip 7, skip 7, skip 7, skip 7, skip 7,
  skip 7, skip 7, skip 7, branch [skip 2018, color 0x203b621c8d301, color 0x603de21cb0d01, color 0x183b321c8e501,
  color 0x583de21cb0d01, color 0x10388a1cb5281, color 0x403b621c89501, color 0x99bd13b09c04, color
  0x283de21cb0d01, skip 1523, color 0x4038e21cb3881, color 0x83b2a1c8d301, color 0x1038e21cb5081, color
  0x5989bca934200, skip 1511], branch [skip 2018, color 0x1aabe43c82582, color 0x52abe4bc84582, color
  0x52abe43c82582, color 0x3aabe43885582, color 0x2c03acbcc5582, color 0x44cb3a138e501, color 0x54cb3a038e301,
  color 0x1dbde24d30a81, skip 2292, color 0x1a83c2bce5002, color 0xdbb2a2c8d301, color 0x2a02c3bca5002, color
  0x6189bb294c200, skip 2280], branch [skip 2018, color 0x19abe43c82582, color 0x51abe43c82582, color
  0x30839a94a300, color 0x20c62a1298583, color 0x45bb62148bd01, color 0x55bb62048bb01, color 0x1dc88a3d36281,
  color 0x58a42e1298203, color 0xdbb2a2c8bb01, color 0xd55e23cb0d01, color 0x409bb195ca00, color 0x1ae64e384582],
  branch [skip 2018, color 0x1babe40c82582, color 0x53abe48c84582, color 0x53bae48c84582, color 0x193b2a2c90d01,
  color 0x2bc3e48c84582, color 0x183b2a298d301, color 0x2bb3e28c84582, color 0x5033d1b989404, color
  0x1b83da8ce4002, color 0xd3daa29b0d01, color 0x2b83e28cdc002, color 0x2b83da8ce4002], branch [skip 2018, color
  0x503b65548a301, color 0x403dd254b0e01, color 0x183b52548e301, color 0x103dd254b0a81, color 0x403de214b0d01,
  color 0x2a4ae43882582, color 0x183dd254b0a81, color 0x10462a2298583, color 0x4055e23cb0d01, color
  0x83b2a2c8d301, color 0x83dd354a0a81, color 0x22be4b884582], branch [skip 2018, color 0x53c22e1298203, color
  0x12242c9298203, color 0x55abe43c02582, color 0x309bb294a180, color 0x45b88b14a6501, color 0x55bb620490b01,
  color 0xbc2e4b483d82, color 0x23962a5298583, color 0x23962cc218583, color 0x93b2a2c8d301, color
  0x2a02e3bcdc002, color 0x2b8662e4c3802], skip 2018, branch [color 0x15242c9298203, color 0xd462a1298583, color
  0x25462a1298583, color 0x4bae30b1ca100, color 0xc2be43182582, color 0x15462a2298583, color 0x45a830b1ca100,
  color 0xbb65500a301, color 0x4516422498283, color 0x51abe43c82582], branch [color 0x19242c9298203, color
  0xd42e4b483d82, color 0xe3b2a2c8d301, color 0xd3dd254b0e01, color 0x3589bb194c200, color 0x302e646483d82],
  branch [color 0x4e3e30b1ca100, color 0xa42e4b483d82, color 0x43083b31ca100, color 0xe3b5251d8b01, color
  0x3609bb194c200, color 0x52be46482582], branch [color 0x3b1e38b04a180, color 0x54bb620558b01, color
  0xcbae43083d82, color 0x401830b14a180, color 0xe3b2a2c8d301, color 0x3189bb184c200, color 0x2c8662e0bc002],
  branch [color 0x48be30b14ba00, color 0x513de2048b281, color 0x40883b315ca00, color 0x93b2a2c8d301, color
  0x93dd254b0a81, color 0x4215c22498283], branch [color 0x3cbe3089ca100, color 0x439e30b14a180, color
  0x44b88b14a5281, color 0xc3de21030d01, color 0x52c3e4bc84582], branch [color 0x3cb83081ca100, color
  0xd3b6204d8b01, color 0xd3de304a0a81, color 0x42be46482582, color 0x52c2e4bc82582], branch [color
  0x3cb830b15c200, color 0x9bb2a2c8d301, color 0x9bb5254d8a81, color 0x3c8a3b315c200, color 0x5083e2bcb4002],
  branch [color 0x15962a2298603, color 0xd3b2a2c8d301, color 0x45962a2298603, color 0x41462a2298583, color
  0x12e646483d82], branch [], branch [], branch [], branch [], branch [], branch []]

private def tree52_200 (α : Type) (skip color : Nat → α) (branch : List α → α) : α :=
  branch [skip 3, skip 3, skip 3, skip 3, branch [skip 15, skip 15, skip 15, skip 15, branch [color
  0x182a12d403d82, color 0x559361118cd01, color 0x842945203d82, skip 7, skip 7, skip 7, skip 7, color
  0x4042945203d82, color 0x2842128983d82, color 0x3042925203d82, color 0x59b0a1894d01, color 0x283a94ba04582,
  color 0x5d9b62390cd01, color 0x203a12b884582, color 0x59e53b30ca100, color 0x3842945203d82, color
  0x59b0bc514a300, color 0x1b53c50ca300, color 0x459361118cd01, color 0x1e53b30ca100, color 0x48e53b310a180,
  color 0x49653c38b4a00, color 0x50a8091932285, color 0xd9b62390cd01, color 0x41e53b30ca100, color
  0x2bc2da5213802, color 0x2ada14d4c3802, color 0x2bc65ad213802, color 0x41b53c28ca300], branch [color
  0x21e4bb30d2480, color 0x5315e3118ca01, color 0x44bae1298203, skip 7, skip 7, skip 7, skip 7, skip 7, color
  0x5042940983d82, color 0x64488b5196201, color 0x4188b1d14a01, skip 780, color 0x5c488b3995201, color
  0x415d3518ca01, color 0x59e4bb30d2100, color 0x2ce53b30ca180, color 0x114bac829c203, color 0x4b53b30ca180,
  color 0x5415e3118ca01, color 0x4864bb30d2100, color 0x5ce53b30ca180, color 0x5964bb30d4200, color
  0x584bae1298203, color 0xd1463398ca01, color 0x41e4bb30d2100, color 0x44e53b30ca180, color 0xc4b0a2195281,
  color 0x404bae1298203, color 0x503a943c05582], branch [skip 772, skip 772, color 0x13c88b0192501, color
  0x43c88b0192501, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, color 0x53908a01b4d01, skip 780, skip 780,
  color 0x5bc88b0192501, color 0x43c88b0192501, color 0x28653b30ca180, color 0x63cb620190d01, color
  0x353b30ca180, color 0x13c88b0192501, color 0x48653b310a180, color 0x48653b30dc200, color 0x4b95e3018a501,
  color 0x43c88b0192501, color 0x40653b30ca100, color 0x40653b30ca180, color 0xb958b01a4a81, color
  0xbcd8b0192501, color 0x13c88b0192501], branch [skip 772, skip 772, skip 772, skip 7, skip 7, skip 7, skip 7,
  skip 7, skip 7, skip 7, skip 780, skip 780, skip 780, color 0x20ba943c05582, color 0x5ae53b30ca100, color
  0x14422c9298203, color 0x60b53b304a180, color 0x43908a11b4d01, color 0xe53b31ca100, color 0x48e53b315c200,
  color 0x244e2a1298583, color 0x1ac3e40495582, color 0x408d3b31ca100, color 0x41e53b30ca180, color
  0x2adbe40415582, color 0x28465ae493802, color 0x503adc3c15002], skip 772, skip 772, skip 772, skip 772, skip 7,
  skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, branch [color
  0x134c2ca298583, color 0x35e539b04a100, color 0x3de53b30ca100, color 0x2be531b0ca100, color 0x4d953b30da100,
  color 0x35e53b38ca100, skip 7, skip 7, skip 7, skip 7], branch [skip 772, color 0x3ae53b30ca180, color
  0x2e531b0ca100, color 0x4ae53b30da180, color 0x32e53b38ca180, skip 7, skip 7, skip 7, skip 7], skip 772, skip
  772, branch [color 0xbe53b30ca100, color 0x43e53b30ca180, color 0x44908b11a5281, color 0xc1362100cd01, color
  0x543a9484c5582], skip 772, branch [skip 7, skip 7, color 0x1be531b0cba00, color 0x3ae53b30ca180, skip 772],
  branch [skip 7, skip 7, skip 7, color 0x3ce23b30d4200, skip 772], branch [skip 7, skip 7, skip 7, skip 7, color
  0x543adc3c95002], skip 772, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7], skip 15, skip 15, skip 15, skip
  15, (part52_200_0 α skip color branch), (part52_200_1 α skip color branch), (part52_200_2 α skip color branch),
  (part52_200_3 α skip color branch), (part52_200_4 α skip color branch), branch [skip 7, skip 7, skip 7, skip 7,
  skip 7, skip 7, skip 7, skip 7, skip 7, branch [color 0x4d4d3b295c200, color 0x24d33a580d301, color
  0x5cb33a580e501, color 0x5282c4d483d82, color 0x64d33a598d301, color 0x5cb5b8d8b6501, color 0x14d5ba5b0d281,
  color 0x44ddba130e501, color 0x55833a4d0e301, color 0x5db5b8c8b6501, color 0x1db5b8c8b5281, color
  0x1db5ba4830d01, color 0x43b0e25d33881, color 0x14b0ba5d36081, color 0x14b0ba55b6081, color 0xcb338d8a5281,
  color 0x4b0ba5d36081], branch [color 0x2182945483d82, color 0x50bc2e2298583, color 0x20bc2e2298583, color
  0x4b203d294a300, color 0x3203ca932180, color 0x5b483d28b4200, color 0x60bc42a298583, color 0x18bc2e2298583,
  color 0x2982e45483d82, color 0x63dc2e0a98203, skip 643, color 0x10b5e25d32881, color 0x10b5d25d33881, color
  0x20d5e25b0ba81, color 0xb5e25d33881], branch [color 0x5bb643a498283, color 0x33b62ba298583, color
  0x4833d13a89c04, color 0x62b5e259b0d01, color 0x2c95101832085, color 0x19330a5895281, color 0x5480159932085,
  color 0x185362598d301, color 0x2be2e38c84582, color 0x4011d4bb09184, color 0xc95081831605, color
  0x40b0e259b3881, color 0x10b0d251b6081, color 0x28d0e359a5081, color 0xb0e259b5081], branch [color
  0x21253b284c100, color 0x545b65500a301, color 0x435e25cb0d01, color 0x40358a58b6501, color 0x1835d25d0b601,
  color 0x1055e25b0d281, color 0x40358a58b1501, color 0x345d8a00b6501, color 0x2a62e45083d82, color
  0x185dd25360a81, skip 739, color 0x4030d25d33881, color 0x1030d25d36081, color 0x2030d255b6081, color
  0x50b0e25835081], branch [color 0x21a53b28cc100, color 0x215362580d301, color 0x13365dca0d01, color
  0x49a0bd294a300, color 0x1935e0d8a3501, color 0x5c330a5896501, color 0x413360d8a1501, color 0x315de30320d01,
  color 0x2be2e45403d82, color 0x19330e58a5281, skip 741, color 0x40d5e25b13881, color 0x10b5e25d13081, color
  0x58ddd25316081, color 0xd5e25b15081], branch [skip 1632, skip 1636, skip 1636, skip 1648, skip 1648, skip
  2018, skip 1656, skip 1656, skip 2026, color 0x434d3b294c200], branch [color 0x2980091d32605, color
  0x2b80191d32085, color 0x255e43a498283, color 0x425362100d301, color 0x11e2e3d102582, color 0x3d5e43a498283,
  color 0x980091d32605, color 0x330d5d032081, color 0x545e2bc298203, skip 660], branch [color 0x5cb3d93ad0c04,
  color 0xa362ba298583, color 0x2391d4ba89184, color 0x3aa635314a180, color 0x5035e2048b581, color
  0xa5e43a498283, color 0x42a03b314a180, color 0x2cb3d11289c04, color 0x545e2bc298203, skip 755], branch [color
  0x34d58a00b5601, color 0x2d02e45483d82, color 0x615c43a498283, skip 643, color 0x280091d32605, color
  0x1535d0d0b6581, color 0x515c2bc298203, color 0x595c2bc298203], branch [color 0x31d5b2130d601, color
  0x2a62e45483d82, color 0x3db62ba298603, skip 644, color 0x44a03d514a300, color 0x11b58a50b6581, color
  0x55b62bc298203, color 0x5b5e2bc298203], branch [color 0x4c358a10b5581, color 0x563332050e581, color
  0x95e43a498283, skip 739, color 0x40203b314a180, color 0x2801949b2085, color 0x50de2bc298203, color
  0x58de2bc298203], branch [color 0x6348b5314ba00, color 0x5135e2050b281, color 0x2c62e45483d82, skip 741, color
  0x43483530cba00, color 0x425e63a498283, color 0x935d250b6281, color 0x5ade2bc498203], branch [color
  0x63de42c298203, color 0x54358a10b5581, color 0xc558b10a5281, color 0xc35e21030d01, skip 659], branch [color
  0x4530e20533881, color 0x1530e2055b081, color 0xd35e080a3281, color 0x59de2bc298203, skip 660], branch [color
  0x43a030b14a180, color 0x15b0aa2d36081, color 0x5ae2e4d4bc002, color 0x296662d13c002, skip 755], branch [color
  0x245e438c98283, color 0x63de2bc298203, color 0x11b58a50b6281, color 0x9b5e26030a81, skip 757], branch [skip
  643, skip 644, skip 739, skip 741, skip 643], branch [], branch [], branch [], branch [], branch [], branch
  []], branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, branch [color
  0x4d5853295ba00, color 0x5d203b32ca100, color 0x2d203b294a180, color 0x2382ac1c85582, color 0x5203b294a180,
  color 0x5d303b28cc200, color 0x43d5bb130d201, color 0x33d33e058d201, color 0x5d203b294a180, color
  0x4d583b295c200, skip 1795, color 0x43c42e0298a03, color 0x45203b294a180, color 0xbb5ba2530a81, color
  0x382ac1905582], branch [color 0xa9a940c82582, color 0x1b9aac0902582, color 0x4b9aab8904582, color
  0x5382ac8c84582, color 0x5392ab8c84582, color 0x2b942c8c85582, color 0x4392ac8c85582, color 0x4392ac0c82582,
  color 0x4392ab8c84582, color 0xb92ac3485582, skip 1796, color 0x1b92ac0c85582, color 0x3a92dc0ca3802, color
  0x3981d1130d984, color 0x39aac0905582], branch [skip 2018, color 0x5435bd500b201, color 0x5435be5030a01, color
  0x40333d558e201, color 0x5035bd518b201, color 0x10333d558e201, color 0x4055bb130d201, color 0x34533e058d201,
  color 0x3ad5211e30085, color 0x18333d55e0a01, skip 1892, color 0x83365558ba01, color 0x8333d558e201, color
  0x835ba2530a81, color 0xc35bd5030a01], branch [skip 2018, color 0x21533a200d301, color 0x5db33a2010d01, color
  0x12462c829c203, color 0x6135ba21b0d01, color 0x64333a2590d01, color 0x41333a2589501, color 0x5135bb050e201,
  color 0x39a21c9452b07, color 0x1db33a2510a81, skip 1893, color 0x93362258bd01, color 0x9533a258d301, color
  0x59333d558e201, color 0xdb33a2010d01], branch [skip 1632, skip 1636, skip 1636, skip 1648, skip 1648, skip
  2018, skip 1656, skip 1656, skip 2018, skip 2018], branch [color 0x15462c829c203, color 0x5648126142806, color
  0x2631d1048c184, color 0x42533a100d301, color 0x39d5211db0085, color 0xc12ac3182582, color 0x45a03b354a100,
  color 0x335bd5030a01, color 0xa35ba2030a81, skip 1812], branch [color 0x14c42e029da03, color 0x5a83d13b09c04,
  color 0x22b1d1048d984, color 0x3aa63b314a180, color 0x5035bb048e201, color 0xc1aabb104582, color
  0x42a03b314a180, color 0x12b3d10489c04, color 0x835ba24b0a81, skip 1907], branch [color 0x34d5bb030d201, color
  0x51462c829c203, color 0xd02ac3483d82, skip 1795, color 0x5012ac0c82582, color 0x52902b84a4582, color
  0x4655ba230d281, color 0x4145ac829c203], branch [color 0x46533a118d301, color 0x3a55091930605, color
  0xa12ac3483d82, skip 1796, color 0x43203b354a100, color 0xd35bd51b0a01, color 0xd35ba21b0a81, color
  0x2499bcbc22d07], branch [color 0x4c55bb130d201, color 0x3655bb030d201, color 0xc92abb084582, skip 1891, color
  0x40203b314a180, color 0x5492ac00ba582, color 0xe35ba2530a81, color 0x2d162c80bc582], branch [color
  0x4155bb130d201, color 0x3155bb030d201, color 0xa31d104ad984, skip 1893, color 0x32942c9c83d82, color
  0x5212ac8cc2002, color 0x52942b84a5582, color 0x425dc62498283], branch [color 0xc55bb130d201, color
  0x5455bb130d201, color 0x44d5bb130d201, color 0xc35bb100d201, skip 1811], branch [color 0x38203b354a100, color
  0x1355bb030d201, color 0x2355ba030d281, color 0xb55bb030d201, skip 1812], branch [color 0x43a030b14a180, color
  0xb55ae2b0d201, color 0x38b1d104ad984, color 0x291e62e13c002, skip 1907], branch [color 0x3d903b354c200, color
  0x13c1d1030d984, color 0x92abb4a4582, color 0x3d923b354c200, skip 1909], branch [skip 1795, skip 1796, skip
  1891, skip 1893, skip 1795], branch [], branch [], branch [], branch [], branch [], branch []], branch [skip 7,
  skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, branch [color 0x1ad332118ca81,
  color 0x1ab5e2100d301, color 0x2b5e211b0d01, color 0x5ab5e211b0d01, color 0x12b5e2118d281, color
  0x1acb620189301, color 0x2b82e38c84582, color 0x1ab08a11b5281, color 0x1ab5e21030d01, color 0xad362118bd01,
  color 0x5d308a11b2d01, color 0xab58e11a5281, color 0xab5e21030d01], branch [color 0x21253b284c100, color
  0x245352100e301, color 0x29263b284c180, color 0x185352158e301, color 0x105352158e281, color 0x544b620509301,
  color 0x505c42a298583, color 0x1835d21530a81, color 0x1c35e21030d01, color 0x845e2130bd01, color
  0x835d2150ab01, color 0x835e51520a81, color 0xc35e21030d01], branch [color 0x21a53b28cc100, color
  0x25b08e1025301, color 0x29a63b28cc180, color 0x15d08b11a6501, color 0x1455e31320d01, color 0x514b620509301,
  color 0x53dc42a298583, color 0x1dc88b1325281, color 0x1dc88b1026501, color 0x25d08b1323d01, color
  0xdd0e31322d01, color 0x43a42e3298203, color 0x5d08b1326501], branch [skip 1632, skip 1636, skip 1648, skip
  2018, skip 1656, skip 1656, skip 2026, skip 2026], branch [color 0x5925bb304c180, color 0x3125bb30cc200, color
  0x322de2100b501, color 0x1a4b32100d281, color 0xa5362100bb01, color 0xd356100a301, color 0x20b5b2100d281, color
  0xd5b6130a501], branch [color 0x32a63b314c180, color 0x32a63b30cc180, color 0x2a63b314c180, color
  0x4aa63b315c180, color 0x42a036314b980, color 0x42a63b315c980, color 0x1aa631b14ba00, color 0x32a63b294c180],
  branch [color 0x36288a11db501, color 0x1e4b32118d281, color 0x31cdb2100e501, color 0xe5332118bd01, color
  0x56308a11dd301, color 0x2635b2118d281, color 0x9d332100e501], branch [color 0x164db2030e501, color
  0x1e488a135d281, color 0x1e308a1036501, color 0x40203b315c980, color 0xe55b2130ad01, color 0xe558b1326281,
  color 0x835e21630d01], branch [color 0x514db20309281, color 0x29488a135e501, color 0x194b62100d281, color
  0x320bb314c200, color 0x955b2130ad01, color 0x51508a135e281, color 0x935e2100d281], branch [color
  0xd4b620509301, color 0x154b620509301, color 0x214db2030d281, color 0xd4b620509301, color 0x11dc42a298583],
  branch [color 0x43a030b14b980, color 0x94b2a2d09301, color 0xacde31320d01, color 0x290662e13c002, color
  0x155c42a298583], branch [color 0x3e203b314c200, color 0x9cdb2130d281, color 0x51c88a135d281, color
  0x9b58a1035281, color 0x12dc42a298583], branch [color 0x9cb623809501, color 0x9cb62100ab01, color
  0x1b5e21030d01, color 0x9cd8b1025281, color 0x1b08a15b6501], branch [], branch [], branch [], branch [], branch
  [], branch []], branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7,
  skip 7, branch [color 0x612503284b900, color 0x41b56050a301, color 0x455e201b0d01, color 0x6455e201b0d01, color
  0x141de2030d281, color 0x4453620189501, color 0x3a950951b0605, color 0x1c55e201b0a81, color 0x1c508a05b6501,
  color 0xc5362018bd01, color 0xc3362018d301, color 0xc1b650520a81, color 0xc55e201b0d01], branch [skip 2026,
  color 0x13362018d301, color 0x5d3620190d01, color 0x65d3620190d01, color 0x5c53620190d01, color
  0x41188b0321501, color 0x4d3325b9a8308, color 0x1dd3620190a81, color 0x1955e30320d01, color 0x25988b0313d01,
  color 0x93362018d301, color 0xdd3620190d01, color 0xdd3620190d01], branch [skip 1632, skip 1636, skip 1636,
  skip 1648, skip 1648, skip 2018, skip 1656, skip 1656, skip 2026, skip 2026], branch [color 0x3055b6018a501,
  color 0x23362018d301, color 0x101db2030d281, color 0x4033620189301, color 0x3055e2018b501, color
  0x18308a01b5281, color 0x83362018bb01, color 0x103356018a301, color 0x8358b01a5281, color 0x29b5091930605],
  branch [color 0x6055e201b0d01, color 0x10188a04b5281, color 0x3ae63b314a180, color 0x1855e201b0a81, color
  0x42a03b015c980, color 0x83362018d301, color 0x81d8b0325281, color 0x5855e201b0d01], branch [color
  0x51342ca298583, color 0x1ce08a01b5281, color 0x31442c9298203, color 0xe5332018ad01, color 0xe55e201b0d01,
  color 0x46188b0325281, color 0xe55e201b0d01], branch [color 0x4c508a01b1501, color 0x1e508a01b6281, color
  0x18508a035e501, color 0x40303b014a180, color 0xb55e2018b501, color 0xe1d8b0325281, color 0x855e201b0d01],
  branch [color 0x3b20bb314c200, color 0x2955e201b0d01, color 0x511de2030d281, color 0x4320bb3148200, color
  0x91db2030d281, color 0x511de2030d281, color 0x91d8a0635281], branch [color 0xc33620189301, color
  0x14508a01b1501, color 0x44988b0321281, color 0xc53620189501, color 0x11b642a298583], branch [color
  0x43a030814b980, color 0xb55aa018b501, color 0xad5e201b0d01, color 0x294e5ae13c002, color 0x2835091930605],
  branch [color 0x3ca03b015c200, color 0x11b08a01b5281, color 0x9d5e201b0a81, color 0x38223b314c200, color
  0x4091d13b2d984], branch [color 0x9d5e2030bd01, color 0xd3362018d301, color 0x11d08a035e501, color
  0xd1d8b0325281, color 0x2835091930605], branch [], branch [], branch [], branch [], branch [], branch []],
  branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7,
  branch [skip 2018, color 0x51a26510bac87, color 0x58634a4a12806, color 0x12442cd298203, color 0x634d191958085,
  color 0x4dc08b1326501, color 0x5433620510b01, color 0x438ae43403d82, color 0x421ccc0bdb10d, color
  0x1b92e480c3d82, color 0x14332a2d10b01, color 0x2b8ae40423d82, color 0x2b8e62e143802], skip 2018, branch [color
  0x15442ca298583, color 0x2661d13b0c184, color 0x423362100d301, color 0x992e43082582, color 0x2bc81901b2085,
  color 0xb365500a301, color 0x3e61d1130c184, color 0x2bc81901b2085], branch [color 0x12442ca298583, color
  0x5ae3d13b09c04, color 0x22e1d13b0d984, color 0x4845e214b0d01, color 0x50336204d8b01, color 0xc12e3b084582,
  color 0x180ae4813c582, color 0xdb32a280d301, color 0x3ae1d1130d984, color 0x380ae4813c582], branch [color
  0x19442ca298583, color 0xc92e43083d82, color 0x31442c9298203, color 0xc332a2d0e301, color 0x2c906380a4582,
  color 0x2d1062848bd82, color 0x48ae46103d82], branch [color 0x31c5b2130e501, color 0xa12e43083d82, color
  0x9cd091930605, color 0x29c8108132605, color 0xe335251d8b01, color 0x3961d1130d984, color 0x20ae46103d82],
  branch [color 0x3b08bb304c200, color 0x3145e2030d281, color 0xa31d13d0d984, color 0x308bb304c200, color
  0x945aa2b0e501, color 0x940d2535e281, color 0x289662e4c3802], branch [color 0xc332a2d09301, color
  0x44d08a135e501, color 0x24c5e2130d281, color 0xcc5e21030d01, color 0x15ae44a01ae03], branch [color
  0xd3362050bb01, color 0xd33620558b01, color 0x2345e2030d281, color 0x292e46082582, color 0x2b481901b2085],
  branch [color 0x1892e43083d82, color 0x11b32a2d60b01, color 0x9c5d25360a81, color 0x9c5e26030a81, color
  0x5092e43083d82], branch [color 0x41c5e23830d01, color 0x9b32a280d301, color 0x2b8ae40123d82, color
  0x2893e2848c582, color 0x500be2b904582], branch [], branch [], branch [], branch [], branch [], branch []],
  branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7,
  skip 7, skip 2018, branch [color 0x150c2ca298583, color 0x5e64513b09c04, color 0x4235e2100d301, color
  0x11c2e3b102582, color 0x45903b30ca100, color 0x5308d5012301, color 0x3e41d1130c184, color 0x29e5091db0605],
  branch [color 0x120c2ca298583, color 0x5ac3d13b09c04, color 0x3a963b30ca180, color 0x5035e20490b01, color
  0x42903b30ca180, color 0x2cc3d11309c04, color 0x545e2a2288583, color 0x145a2e4288203], branch [color
  0x34e5e20310d01, color 0xdb0bb394a180, color 0x310c2c9298203, color 0x410c2ca298583, color 0xd65d25310e01,
  color 0x410e44a418283, color 0xe35e26010d01], branch [color 0x416362118d301, color 0x2a42e43483d82, color
  0x139aa33a10188, color 0x43103b30ca100, color 0x963525190b01, color 0x3941d1130d984, color 0x91b626010b01],
  branch [color 0x4830bb394a180, color 0x6145b20360d01, color 0xad6091db0605, color 0x410bb304a180, color
  0x1a1a51a0bac87, color 0x3dc1d1130d984, color 0x945e26030d01], branch [color 0x658e42c298203, color
  0x45a62cb288203, color 0xc35e31520a81, color 0x935e26010d01, color 0x158e42a298603], branch [color
  0x38103b30ca100, color 0xd35e20510b01, color 0x25308a0513281, color 0x835e26010b01, color 0x1535e20510b01],
  branch [color 0x439030b0ca180, color 0x2842e40cba582, color 0x5ac2e4b4bc002, color 0x294662b13c002, color
  0x3ac2e4b4bc002], branch [color 0x41b5e23810d01, color 0xd6091d82605, color 0x2856091db0605, color
  0x38c1d1130d984, color 0x2865091db0605], branch [], branch [], branch [], branch [], branch [], branch []],
  skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7,
  skip 7, branch [skip 1632, skip 1636, skip 1636, skip 1648, skip 1648, skip 2018, skip 2018, skip 7, skip 7,
  skip 7, skip 7], branch [branch [color 0x2b3db0b14a180, color 0x615444a498283, skip 7, skip 7], branch [color
  0x4c2362100d301, color 0x4589d13b0c184, skip 7, skip 7], branch [color 0x3b58bb314c200, color 0xa61d13b2c184,
  skip 7, skip 7], branch [color 0x40b56100a301, color 0x240b32100d281, color 0x40b62158d301], branch [skip 7,
  color 0x48e1d13b2c184, color 0x3ac2e401ba582], branch [skip 7, skip 7, color 0x4609d13b0c184], branch [skip 7,
  skip 7, skip 7], skip 7, skip 7, skip 7, skip 7], branch [branch [color 0x56036204d8b01, color 0x94c2a2298583,
  skip 7, skip 7], branch [color 0x3b2e3b314a180, color 0xb2e422498583, skip 7, skip 7], branch [color
  0x3b2e3b30ca180, color 0x5105e204b0a81, skip 7, skip 7], branch [color 0xbae3b314a180, color 0x1cae31b14ba00,
  color 0x33ae3b294a180], branch [skip 7, color 0xd033604a0a81, color 0x5d036204d8b01], branch [skip 7, skip 7,
  color 0x10c62a2298583], branch [skip 7, skip 7, skip 7], skip 7, skip 7, skip 7, skip 7], branch [branch [color
  0xd4b620558b01, color 0xd4de30520a81, color 0x4195aca298583], branch [skip 7, color 0x2c506284bc582, color
  0x2c5062e4bc002], branch [skip 7, skip 7, color 0x3cda3b315c200], branch [skip 7, skip 7, skip 7], skip 7, skip
  7, skip 7, skip 7], branch [branch [color 0xc536211d8b01, color 0xc55e311a0a81, color 0xc1b32100e501], branch
  [skip 7, color 0x48d1993b2dc04, color 0x2c265ae4bc002], branch [skip 7, skip 7, color 0x39323b314c200], branch
  [skip 7, skip 7, skip 7], skip 7, skip 7, skip 7, skip 7], branch [branch [color 0x620e42c298583, color
  0xcc5e21530a81, color 0xcc5e21030d01], branch [skip 7, color 0x25608a055b281, color 0xd03620558b01], branch
  [skip 7, skip 7, color 0x3cc23b3104180], branch [skip 7, skip 7, skip 7], skip 7, skip 7, skip 7, skip 7],
  branch [branch [color 0xbb0bb314c200, color 0x43b0bb314a180, color 0x3cb23b30cc200], branch [skip 7, color
  0xd15e20530a81, color 0x38323b30cc100], branch [skip 7, skip 7, color 0x3ab23b30cc180], branch [skip 7, skip 7,
  skip 7], skip 7, skip 7, skip 7, skip 7], branch [branch [], branch [], branch [], branch [], branch []],
  branch [skip 7, branch [], branch [], branch [], branch []], branch [skip 7, skip 7, branch [], branch [],
  branch []], branch [skip 7, skip 7, skip 7, branch [], branch []], branch [skip 7, skip 7, skip 7, skip 7,
  branch []], branch [skip 7, skip 7, skip 7, skip 7, skip 7], skip 7, skip 7, skip 7, skip 7, skip 7, skip 7]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
private def cert52_200 := need_of_pair_third (52,200) tree52_200 (by
  rw [thirdPool_eq]
  decide +kernel)

private def tree52_672 (α : Type) (skip color : Nat → α) (branch : List α → α) : α :=
  branch [skip 3, skip 3, skip 3, skip 3, branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7,
  skip 7, skip 7, branch [skip 11, skip 11, skip 11, skip 11, color 0x2638e43403d82, skip 479, skip 768, color
  0x4a092e5298203, skip 768, color 0x12092cd298203, skip 768, color 0x1b0bb215c180, skip 15, skip 15, skip 15,
  skip 15, skip 15, color 0x10b3e26490d01], skip 11, skip 11, skip 11, skip 11, branch [skip 479, skip 768, color
  0x3238e2b143d82, skip 768, color 0x6120bb2984200, color 0x5b0938a9da300, skip 768, skip 27, skip 27, skip 27,
  skip 27, skip 27, color 0x433e26490d01], skip 479, skip 768, branch [color 0x3092bb318a100, color
  0x89bb315a180, color 0x392b8b8b2100, color 0x4092bb318a100, color 0x4089bb315a180, color 0x548a2e1298203, color
  0x533ae4b143802], skip 768, branch [color 0x3012b0b0dba00, skip 768, color 0x621bb310a180, color
  0x822b6310ba00, skip 768, color 0xa2b0b15ba00, skip 768, color 0x4021bb3092180, color 0x2822bb310c200], branch
  [color 0x313b0b0da100, color 0xc10bb31da100, color 0x45b1b090da180, color 0x30a0bb195c200, color
  0xe33e26010d01], skip 768, branch [color 0x3011b8b8b2180, skip 768, color 0x4011b0b0da180, skip 768, color
  0x3020b1995ba00, color 0x833e26490d01], branch [color 0xe13b0b0da100, color 0x4611b8b8b2180, color
  0x2433e2148d281, color 0x933e26010d01, color 0x439638a8da300], skip 768, branch [], skip 768, branch [], branch
  [], branch [], branch []], skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip
  15, skip 11, skip 11, skip 11, skip 11, branch [skip 479, skip 768, branch [color 0x3092bb31da100, color
  0x3092bb318c200, color 0x4b9280b9b2100, color 0x4503d254b0a81, color 0x4503d254b0e01, color 0x4092bb09da100,
  color 0xd03d354a0a81], skip 768, branch [skip 11, skip 11, skip 15, skip 15, color 0x2e10bb3184200, skip 27,
  skip 27], skip 11, skip 11, skip 11, skip 15, skip 15, skip 15, branch [skip 11, skip 11, skip 11, color
  0xcc3d25030e01], skip 11, skip 11, skip 11, skip 11], branch [skip 479, skip 768, branch [color
  0x235ae4bcc5582, color 0x99bb290a180, color 0x39ab8b8b2100, color 0xb9ab8b8db200, color 0xbb2b8995a300, color
  0x408abb31da100, color 0x4099bb290a180], skip 768, branch [color 0x5832b098dba00, skip 768, color
  0x2e18b1a903a00, skip 15, skip 15, color 0x301abb390c200, color 0x618bb295c200, skip 768, color
  0x4019bb290a180], branch [skip 15, skip 15, color 0x3408bb29d8900, color 0x4319b8a8b2180, color
  0x59212cc298203], skip 768, branch [skip 15, skip 15, skip 15, skip 15, skip 15, color 0x2819bb310a180], skip
  15, skip 15, skip 15, branch [skip 15, skip 15, skip 15, color 0x5a392a4298603], skip 15, skip 15, skip 15,
  skip 15], skip 479, skip 768, branch [branch [color 0x133ab8b934200, color 0x460ab1b1da100, color
  0x360abb195c200], branch [color 0x303ab8b9b2100, color 0x3039b0b95a180, color 0x300ab989b2100, color
  0x301ab0995ba00], branch [color 0x30abb318a100, color 0x430abb318a100, color 0x4309bb310a180], branch [skip
  784, skip 784, color 0x283ab8b9b2100], branch [color 0x93ab8b934200, color 0x44bd25030a81, color
  0x4338bb295c200], branch [color 0x433ab889b2100, color 0x4339b8b932180, color 0x514e2a2298583], branch [],
  branch [], branch [], branch []], skip 768, branch [branch [skip 15, color 0x3402b889b2100, color
  0x4301b0b15a180], skip 768, branch [skip 15, skip 15, color 0x461b0b102180, skip 768], skip 15, skip 15, branch
  [color 0x4302b8b95b200, skip 768, color 0x4180b9b934200], branch [], skip 768, branch [], branch []], branch
  [skip 15, skip 15, branch [], branch [], branch [], branch []], skip 768, branch [skip 15, skip 15, skip 15,
  skip 15, skip 15, branch [], branch []], branch [skip 15, skip 15, skip 15, skip 15, skip 15, branch []], skip
  15, skip 15, skip 15, branch [skip 15, skip 15, skip 15, skip 15, branch []], skip 15, skip 15, skip 15, skip
  15, skip 15, branch []]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
private def cert52_672 := need_of_pair_third (52,672) tree52_672 (by
  rw [thirdPool_eq]
  decide +kernel)

private def tree52_2120 (α : Type) (skip color : Nat → α) (branch : List α → α) : α :=
  branch [skip 479, skip 479, skip 3, skip 3, skip 15, skip 15, skip 479, skip 3, skip 7, skip 7, skip 7, skip 3]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
private def cert52_2120 := need_of_pair_third (52,2120) tree52_2120 (by
  rw [thirdPool_eq]
  decide +kernel)

private def tree52_2208 (α : Type) (skip color : Nat → α) (branch : List α → α) : α :=
  branch [skip 3, skip 3, branch [skip 15, skip 15, skip 7, skip 7], skip 15, skip 15, branch [skip 7, skip 7,
  branch []], branch [skip 7, skip 7, skip 7], skip 7, skip 7, skip 7, skip 7]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
private def cert52_2208 := need_of_pair_third (52,2208) tree52_2208 (by
  rw [thirdPool_eq]
  decide +kernel)

private def tree52_2240 (α : Type) (skip color : Nat → α) (branch : List α → α) : α :=
  branch [skip 3, skip 3, skip 3, skip 15, skip 15, skip 15, branch [skip 7, skip 7, skip 7], skip 7, skip 7,
  skip 7, skip 7]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
private def cert52_2240 := need_of_pair_third (52,2240) tree52_2240 (by
  rw [thirdPool_eq]
  decide +kernel)

private def tree52_2688 (α : Type) (skip color : Nat → α) (branch : List α → α) : α :=
  branch [skip 7, skip 7, skip 7, skip 7, branch []]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
private def cert52_2688 := need_of_pair_third (52,2688) tree52_2688 (by
  rw [thirdPool_eq]
  decide +kernel)

private def tree82_642 (α : Type) (skip color : Nat → α) (branch : List α → α) : α :=
  branch [skip 255, branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 15, branch [skip 255, color
  0x4e513a3b0cd01, color 0x2e513a3b0cd01, color 0x6513a3b0cd01, color 0x16513a3b0cd01, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 15, skip 15, skip 15, skip 15, skip 15, skip 15,
  skip 383], branch [skip 255, color 0x2e55ba138ad01, color 0x553c2158ad01, skip 18, skip 383, skip 18, skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 18, skip 18, skip 18, skip 18, skip 18, skip 18, skip
  383], branch [skip 255, color 0x4d55ba138cd01, color 0x2d53c2158cd01, skip 111, skip 383, skip 111, skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 111, skip 111, skip 111, skip 111, skip 111, skip 111,
  skip 383], branch [skip 255, color 0x2e03acd203d82, color 0x5e03ac8a03d82, skip 114, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 114, skip 114, skip 114, skip 114, skip 114, skip
  114, skip 383], skip 255, branch [skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383], branch [skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383], branch [skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383], skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383], skip 2, skip
  95, skip 2, skip 7, skip 2, skip 7, skip 7, skip 2, skip 2, skip 15, skip 15, skip 2, skip 15, skip 2, branch
  [skip 383, skip 2, skip 383, skip 2, skip 95, skip 2, skip 11, skip 2, skip 11, skip 2, skip 15, skip 2, skip
  15, skip 2, skip 255, skip 11, skip 2, skip 11, skip 2, skip 11], branch [skip 383, skip 2, skip 383, skip 2,
  skip 95, skip 2, skip 383, skip 2, skip 95, skip 2, skip 15, skip 2, skip 15, skip 2, skip 383, skip 15, skip
  2, skip 15, skip 2, skip 15], branch [skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 15, skip 15, skip 15, skip 15, skip 383, skip 15, skip 15, skip 15, skip 15], skip 2,
  skip 95, skip 2, skip 383, skip 2, skip 383, skip 2, skip 95, skip 2, skip 383, skip 2, skip 95, skip 2, skip
  15, skip 2, skip 15, skip 2, skip 383, skip 15, skip 2, skip 15, skip 2, skip 15, skip 383]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
private def cert82_642 := need_of_pair_third (82,642) tree82_642 (by
  rw [thirdPool_eq]
  decide +kernel)

private def tree82_644 (α : Type) (skip color : Nat → α) (branch : List α → α) : α :=
  branch [skip 3, branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, branch [skip 11, skip 1023,
  color 0x2e3443950ca01, color 0x3b43d150ca01, color 0x163443bd0ca01, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 15, skip 15, skip 15, skip 15, skip 15, skip 15, color
  0x60b443950ca01], branch [skip 11, skip 1023, color 0x5543e158aa01, skip 18, skip 383, skip 18, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 18, skip 18, skip 18, skip 18, skip 18, skip 18, color
  0x64523a158ad01], branch [skip 11, skip 1023, color 0x2d543e158ca01, skip 111, skip 383, skip 111, skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 111, skip 111, skip 111, skip 111, skip 111, skip 111,
  color 0x65543e158ca01], branch [skip 11, skip 1023, color 0x5bb82c8c85182, skip 114, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 114, skip 114, skip 114, skip 114, skip 114, skip
  114, color 0x60d44615bca01], skip 11, skip 1023, branch [skip 383, skip 383, skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 391, skip 391, skip 391, skip 1791], branch [skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip
  391, skip 391, skip 391, skip 1791], branch [skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 391, skip 391, skip 391, skip 1791], skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 391, skip
  391, skip 391, skip 391, skip 1791, branch []], skip 2, skip 95, skip 2, skip 7, skip 2, skip 7, skip 7, skip
  2, skip 2, skip 7, skip 15, skip 2, skip 15, skip 2, skip 11, branch [skip 383, skip 2, skip 383, skip 2, skip
  95, skip 2, skip 11, skip 2, skip 11, skip 2, skip 15, skip 2, skip 15, skip 2, skip 1023, skip 11, skip 2,
  skip 11, skip 2, skip 11], branch [skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip
  383, skip 383, skip 15, skip 15, skip 15, skip 15, skip 387, skip 15, skip 15, skip 15, skip 15], skip 2, skip
  95, skip 2, skip 383, skip 2, skip 383, skip 2, skip 95, skip 2, skip 383, skip 2, skip 95, skip 2, skip 15,
  skip 2, skip 15, skip 2, skip 1791, skip 15, skip 2, skip 15, skip 2, skip 15, branch []]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
private def cert82_644 := need_of_pair_third (82,644) tree82_644 (by
  rw [thirdPool_eq]
  decide +kernel)

private def tree84_2688 (α : Type) (skip color : Nat → α) (branch : List α → α) : α :=
  branch [skip 7, skip 7, skip 7, skip 7, skip 1407]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
private def cert84_2688 := need_of_pair_third (84,2688) tree84_2688 (by
  rw [thirdPool_eq]
  decide +kernel)

private def part140_322_0 (α : Type) (skip color : Nat → α) (branch : List α → α) : α :=
  branch [skip 111, branch [skip 293, color 0x16405080be201, skip 293, skip 48, skip 119, skip 146, skip 146,
  skip 146, color 0x3928a45133c80, color 0x928a33143c80, color 0x15a92550b3c80, color 0x38292330c3c80, skip 293,
  color 0x1b2b88544b982, color 0x3b4e4ad448982, skip 293, skip 383, skip 383, skip 383, skip 1567, skip 479, skip
  581, skip 387, skip 1567, skip 483, skip 399, skip 495, color 0x4db91d50b2280, color 0x4e405080be201, skip 407,
  skip 432, skip 1745, skip 1745, color 0x2b498ad44b802, color 0x140650d886201], branch [color 0x64a91d50b2480,
  color 0x24a95330da480, color 0x4300da133e501, skip 48, skip 119, color 0x2ab18c0c23d82, color 0x41405880a6501,
  color 0x3a2c1cc329384, color 0x3ca8a45133c80, color 0xca8a55133c80, color 0x54a92610b3c80, color
  0x3ca92550b3c80, color 0x2ca95330da480, color 0x43a59b30a9384, color 0x645d890b9d01, color 0x4145d880be501,
  skip 383, skip 383, skip 1567, skip 479, skip 581, skip 387, skip 1567, skip 483, skip 495, color
  0x4e391d50b2280, color 0x49465a030e501, skip 407, skip 432, skip 503, color 0x2140da053e281, color
  0x62c3203d23586, color 0x1145d880be501], branch [skip 325, color 0x20a89d5133c80, skip 48, color
  0x10a89b313a480, color 0xca89d5132480, color 0x65299b18c2480, color 0x3d299b18d8480, color 0x3d099a98b2480,
  color 0x20a89c5132480, color 0x20a89d5133c80, color 0x3d299b190a480, color 0x28a89d5132480, color
  0x28a89d0132480, color 0x2d0e1ab0da480, color 0x28a89d5132480, skip 383, skip 383, skip 383, skip 1567, skip
  581, skip 387, skip 1567, skip 483, skip 399, skip 677, skip 709, skip 407, skip 432, color 0x40a89d5132480,
  color 0x2ca98d545b802, color 0x2ca98d5463802, color 0x40a89b315a480], branch [skip 325, color 0x20291d50b3c80,
  color 0xac98ab403d82, skip 48, color 0x10291b30ba480, color 0x2ab18c0c03d82, color 0x60291b18c2480, color
  0x1ca8850132480, color 0x8291b18d2480, skip 265, color 0x20291d50b3c80, color 0x5028a33193c80, skip 333, color
  0x29288501b2480, color 0x82e1d5132480, color 0x11289b305a480, skip 383, skip 383, skip 383, skip 1567, skip
  479, skip 387, skip 1567, skip 483, skip 399, skip 495, skip 709, skip 407, skip 432, color 0x40291d10b2480,
  color 0x14389a053e281, color 0x2c98ab403d82, skip 717], branch [skip 48, color 0x1520bb313ac80, color
  0x52ce0a8cc3982, skip 301, color 0x3a29d330d8480, color 0xa51d2b0d2480, skip 180, skip 180, color
  0x5528a3215bc80, skip 325, skip 180, skip 180, color 0x5020d2a933c80, skip 383, skip 383, skip 383, skip 1567,
  skip 479, skip 581, skip 387, skip 1567, skip 483, skip 399, skip 495, color 0x5cb8d2d134200, skip 1695, skip
  407, skip 432, color 0x44a0d2d133980, color 0x2ac98ad45b802, skip 1703, skip 1795], branch [skip 48, color
  0x1228bb313c480, color 0x28518c8cc3d82, color 0x44a988545bc82, color 0x15435880a3d01, color 0x45a63a299503,
  skip 263, color 0x45036090ba501, color 0x245a2bb498503, color 0x41431880a6501, color 0x2a28d3315bc80, color
  0x2a59cb8a9404, color 0x3a583e3298203, skip 383, skip 383, skip 383, skip 464, skip 479, skip 581, skip 468,
  skip 483, skip 495, color 0x14c35080be281, skip 1695, skip 407, skip 432, color 0x51435080be581, color
  0x9435080a6281, skip 1703, color 0x125bbe4298203], branch [skip 48, skip 123, color 0xe29d4d0c3d82, skip 301,
  color 0x28a98cd463d82, color 0x2cd18a8c63d82, color 0x3828a42133c80, color 0x820a2d133c80, color
  0x5028a3215bc80, color 0x3828a52133c80, color 0x2820d2d133c80, color 0x18ab885463d82, color 0x3cd18a8c64d82,
  skip 383, skip 383, skip 383, skip 1567, skip 479, skip 581, skip 387, skip 1567, skip 399, skip 677, color
  0x48209d3934280, skip 407, skip 432, skip 507, skip 685, color 0x28a98cd163802, color 0x50c98a8463d82], skip
  48, branch [skip 119, skip 119, color 0x2128bb313a480, color 0x928bb313a480, skip 123, skip 123, skip 123, skip
  383, skip 123, skip 383, skip 1567, skip 479, skip 581, skip 387, skip 1567, skip 483, skip 123, skip 123, skip
  123, color 0x49289d5132380, color 0x3120bab934480, skip 123, skip 123, skip 123, color 0x5ab449050a605, skip
  123], branch [color 0x45298c0c5bc82, color 0x2d298c0c23d82, color 0x51416080bd181, color 0x62c98c0c03d82, color
  0x22d18c8cc3d82, color 0x1acb880cc3d82, skip 383, skip 383, skip 1567, skip 479, skip 581, skip 387, skip 1567,
  skip 483, skip 399, skip 495, skip 530, color 0x2ac18c8cc3d82, color 0x45498a8cc3d02, skip 407, color
  0x5ad18c8cc3802, color 0x2d498a8cc3802, color 0x52d18c8cc3802], branch [skip 265, color 0x9a8a33143c80, skip
  301, color 0x1c2b88545bc82, color 0x5c518a8c5bc82, skip 301, skip 383, skip 383, skip 383, skip 1567, skip 479,
  skip 581, skip 387, skip 1567, skip 483, skip 399, skip 495, skip 1753, color 0x4e399b18c2280, color
  0x4c298d544bd82, skip 407, skip 432, skip 1753, color 0x2c498ad44b802, color 0x54518a845bc82], branch [skip
  265, color 0x9a8a50133c80, color 0x13a9a550b0480, color 0x2ba9d330d8480, color 0x3c5d8d8a1d01, color
  0x43c5d880a6501, skip 383, skip 383, skip 1567, skip 479, skip 581, skip 387, skip 1567, skip 483, skip 399,
  skip 495, skip 530, color 0x4bb99d18b0280, color 0x4bc35880a6501, skip 432, skip 503, color 0x29ac0cd4db802,
  color 0x10c5de00a3d01], branch [skip 265, color 0x10d1a2b0d3c80, color 0x28d1d2b0d2480, color 0x42a59b30c9384,
  color 0x22a5a4c9b1384, skip 383, skip 383, skip 1567, skip 479, skip 581, skip 387, skip 1567, skip 483, skip
  399, skip 495, skip 530, color 0x3bd09b1952280, color 0x4c535080a4e01, skip 407, skip 503, color
  0x4ab21cbab1404, color 0x1450d205bce01], branch [skip 263, skip 263, skip 263, skip 265, skip 383, skip 383,
  skip 383, skip 464, skip 479, skip 581, skip 265, skip 1567, skip 483, skip 265, skip 495, color
  0x3ba8a45133c80, skip 265, skip 265, skip 265, skip 265, color 0x5928a45433980, skip 265, skip 265], branch
  [color 0x28a8a55133c80, color 0x28a8a50133c80, color 0x28a8a55133c80, skip 383, skip 383, skip 383, skip 479,
  skip 581, skip 387, skip 1567, skip 483, skip 399, skip 495, color 0x38a8a55133c80, skip 560, skip 564, skip
  407, color 0x40a8a55133980, color 0x20a8a55133c80, color 0x30a8a55133c80], branch [skip 333, color
  0x2d28a3015bc80, color 0xd2e23315bc80, skip 383, skip 383, skip 383, skip 1567, skip 581, skip 387, skip 1567,
  skip 483, skip 399, skip 495, color 0x39292550b3c80, color 0x4d389b315a280, color 0x3538a2a134480, skip 407,
  skip 432, skip 685, skip 717], branch [skip 333, color 0x2ba98500b2480, color 0xba9a55133c80, color
  0x13a9a33083c80, skip 383, skip 383, skip 383, skip 1567, skip 479, skip 387, skip 1567, skip 483, skip 399,
  skip 495, color 0x3b922d0b4480, color 0x3b89d1932280, skip 709, skip 407, skip 432, skip 507, skip 717], branch
  [skip 383, skip 383, skip 383, skip 1567, skip 479, skip 581, skip 387, skip 1567, skip 483, skip 399, skip
  495, color 0x3aa8d3315ba00, skip 1695, skip 1803, skip 407, skip 432, color 0x42a8d3315a180, color
  0x61a8d3315ba00, skip 1703], branch [skip 383, skip 383, skip 383, skip 1567, skip 479, skip 581, skip 468,
  skip 483, skip 399, skip 495, color 0xc219b30a9384, skip 1695, skip 564, skip 432, skip 507, color
  0x182b8cd45b802, skip 1703], branch [skip 383, skip 383, skip 383, skip 1567, skip 479, skip 581, skip 387,
  skip 483, skip 399, skip 495, color 0x82424c1a9384, skip 560, skip 564, skip 407, skip 507, color
  0x2bd18a8c5c802, skip 1703], branch [skip 383, skip 383, skip 383, skip 1567, skip 479, skip 581, skip 387,
  skip 1567, skip 399, skip 495, skip 677, color 0x4ab89d5132280, color 0x23d83e3298503, skip 407, skip 432, skip
  685, color 0x2c28a55133c80], skip 383, skip 383, skip 383, skip 1567, skip 479, skip 581, skip 387, skip 1567,
  skip 483, skip 399, skip 495, branch [skip 407, skip 432, skip 503, color 0x23a92d50b2480, skip 677], branch
  [skip 407, skip 432, skip 507, color 0x3ab89a9934200, skip 560], branch [skip 407, skip 432, skip 507, skip
  685, skip 564], skip 407, skip 432, branch [], branch [], branch [], branch []]

private def part140_322_1 (α : Type) (skip color : Nat → α) (branch : List α → α) : α :=
  branch [branch [skip 255, color 0x64811b30da480, color 0x41635880bd201, skip 7, skip 119, color
  0x1150dd0538a01, color 0x41605880bd201, color 0x624486029da03, color 0x3c80a45933c80, color 0xc80a3315bc80,
  color 0x54812610b3c80, color 0x3c812330dbc80, color 0x2c815330da480, color 0x38c206029dd03, color
  0x2c02213b29c04, color 0x4150dd0538a01, skip 383, skip 383, skip 1567, skip 479, skip 581, skip 387, skip 1567,
  skip 483, skip 495, skip 1695, color 0x4950de0338a01, skip 1584, skip 1584, skip 503, color 0x1250de0538a01,
  color 0x950de6038a01, color 0x1150de0538a01], skip 255, branch [color 0x20809b315bc80, skip 7, color
  0x10809b313a480, color 0xc809b315a480, color 0x30809b1942480, color 0x38809b195a480, color 0x30809b1952480,
  color 0x20809c5932480, color 0x20809b315bc80, color 0x38809b195a480, color 0x50809b295a480, color
  0x28b09b015a480, color 0x8861b295a480, color 0x28809b315a480, skip 383, skip 383, skip 383, skip 1567, skip
  581, skip 387, skip 1567, skip 483, skip 1584, skip 677, skip 709, skip 1584, skip 1584, color 0x40809b315a480,
  color 0x2ce60a845b982, color 0x2ce18a8463d82, color 0x30809b295a480], branch [color 0x58211b30dbc80, color
  0x43e31880e5201, skip 7, color 0x38311b10da480, color 0x14509d0538a01, color 0x60311b18c2480, color
  0x1cb083015a480, color 0x8311b18d2480, color 0x20309c5932480, color 0x20591b30dbc80, color 0x50311b10da480,
  skip 333, color 0x29308301da480, color 0x8361b295a480, color 0x11009b285a480, skip 383, skip 383, skip 383,
  skip 1567, skip 479, skip 387, skip 1567, skip 483, skip 1584, color 0x1b811b30da480, skip 709, skip 1584, skip
  1584, color 0x40311b10da480, color 0x14509e0538a01, color 0xc509e6038a01, skip 717], branch [skip 7, skip 987,
  color 0x11508d033aa01, color 0x43005090be201, color 0x21530e050ba01, color 0x645a3e2298503, skip 263, color
  0xd80a3215bc80, color 0x5580a62133c80, color 0x3d81a320dbc80, color 0x2a00d3315bc80, color 0x29530e0509a01,
  color 0x41530d050e201, skip 383, skip 383, skip 383, skip 1567, skip 479, skip 581, skip 1567, skip 483, color
  0x62c23d2498583, color 0x14e28e030d201, skip 1695, skip 1584, skip 1584, color 0x9508d033e201, color
  0x11530a050e281, skip 1703, color 0x145a3e2298503], branch [skip 7, skip 987, color 0x14288e033d201, skip 301,
  color 0x24530e050ba01, color 0x2ce60a8c5b982, color 0x3830a42133c80, color 0x830a3215bc80, color
  0x5030a3215bc80, color 0x3830a3215bc80, color 0x2820d3315bc80, color 0x3ce1d018e4d82, color 0x4530e2d09a01,
  skip 383, skip 383, skip 383, skip 1567, skip 479, skip 581, skip 387, skip 1567, skip 1584, skip 677, skip
  1695, skip 1584, skip 1584, color 0xc508d033e201, skip 685, color 0x28e40a8163982, color 0x50e38a8463982], skip
  7, branch [skip 119, skip 119, color 0x2100bb313a480, color 0x900bb313a480, color 0x3901a330dbc80, skip 987,
  skip 987, skip 383, skip 383, skip 383, skip 1567, skip 479, skip 581, skip 387, skip 1567, skip 483, skip
  1584, skip 1680, skip 1682, skip 1695, skip 1716, skip 1584, skip 1584, skip 1751, color 0xe50b50530a01, color
  0x3100bb293a480], branch [color 0x410050d0be201, color 0x23d0dd0510a01, skip 937, color 0x46509d0510a01, color
  0x49538d050e201, color 0x53d08e0592a01, skip 383, skip 383, skip 1567, skip 479, skip 581, skip 387, skip 1567,
  skip 483, skip 399, skip 1680, skip 1682, skip 1695, color 0x49530d050e201, skip 407, color 0x28d08d0516201,
  color 0xe50e50510a01, color 0x10d08d0516201], branch [skip 301, color 0x980a33143c80, skip 301, color
  0x4c500e050ba01, color 0x4188a2586501, skip 301, skip 383, skip 383, skip 383, skip 1567, skip 479, skip 581,
  skip 387, skip 1567, skip 483, skip 1584, skip 1680, skip 1682, skip 1695, skip 1718, skip 1584, skip 1584,
  skip 1753, color 0xc50e22538801, color 0xc000a258e501], branch [skip 937, color 0x9b0a3015bc80, color
  0x13b1a300dc480, color 0x2bb1d300da480, color 0x5988a25be501, color 0x4250dd0538a01, skip 383, skip 383, skip
  1567, skip 479, skip 581, skip 387, skip 1567, skip 483, skip 1584, skip 495, skip 1682, skip 1695, color
  0x4a530e050ba01, skip 1584, skip 503, color 0xa50de0538a01, color 0x1250de0538a01], branch [skip 937, color
  0x1081a330d3c80, color 0x2881d330d2480, color 0x2644860298a03, color 0x3e02382049d03, skip 383, skip 383, skip
  1567, skip 479, skip 581, skip 387, skip 1567, skip 483, skip 1584, skip 1680, skip 1682, skip 1695, color
  0x5e423e2298503, skip 407, skip 503, color 0x2e0c5284db982, color 0x528bd2845b982], skip 937, branch [color
  0x5080a3295bc80, color 0x28b0a3015bc80, color 0x2880a3315bc80, skip 383, skip 383, skip 383, skip 479, skip
  581, skip 387, skip 1567, skip 483, skip 1584, color 0x5b80a18934480, color 0x3880a3315bc80, skip 1695, skip
  1716, skip 1584, color 0x4080a3315b980, color 0x2080a3315bc80, color 0x3080a3295bc80], branch [skip 333, color
  0x2d30a3015bc80, color 0xd0623295bc80, skip 383, skip 383, skip 383, skip 1567, skip 581, skip 387, skip 1567,
  skip 483, skip 1584, color 0x5d00a1b934480, color 0x3d012310dbc80, skip 1695, color 0x3500a3215bc80, skip 1584,
  skip 1584, skip 685, skip 717], branch [skip 333, color 0x2bb18300da480, color 0xb81a3295bc80, color
  0x1381a32883c80, skip 383, skip 383, skip 383, skip 1567, skip 479, skip 387, skip 1567, skip 483, skip 1584,
  color 0x5b81a3310bc80, color 0x1c509e0538a01, skip 1695, skip 709, skip 1584, skip 1584, color 0x4380a3315b980,
  skip 717], branch [skip 383, skip 383, skip 383, skip 1567, skip 479, skip 581, skip 387, skip 1567, skip 483,
  skip 1584, color 0x5a80d1b932480, color 0x3a80d3315ba00, skip 1695, skip 1716, skip 1584, skip 1584, color
  0x4280d3315a180, color 0x6180d3295ba00, skip 1703], branch [skip 383, skip 383, skip 383, skip 1567, skip 479,
  skip 581, skip 1567, skip 483, skip 1584, color 0x2be1881c3cd82, color 0x63c2060298d03, skip 1695, skip 1716,
  skip 1584, color 0xbc2060298d03, color 0x53c2060298d83, skip 1703], branch [skip 383, skip 383, skip 383, skip
  1567, skip 479, skip 581, skip 387, skip 483, skip 1584, color 0x4be60a8c3c982, color 0x982213b2d984, skip
  1695, skip 1716, skip 1584, color 0xd18d605b8a01, color 0x10508a2539a81, skip 1703], branch [skip 383, skip
  383, skip 383, skip 1567, skip 479, skip 581, skip 387, skip 1567, skip 1584, color 0x63c03d2298583, skip 677,
  skip 1695, color 0x4c530d050e201, skip 1584, skip 1584, skip 685, color 0x2c00a3315bc80], skip 383, skip 383,
  skip 383, skip 1567, skip 479, skip 581, skip 387, skip 1567, skip 483, skip 1584, branch [skip 407, skip 1363,
  skip 495, color 0x3a80a3315b980, color 0x3ce60a843c982], branch [skip 1584, skip 1584, skip 503, color
  0x23812b30da480, skip 677], skip 1695, branch [skip 1584, skip 1584, skip 1716, skip 685, skip 709], skip 1584,
  skip 1584, branch [], branch [], branch [], branch []]

private def part140_322_2 (α : Type) (skip color : Nat → α) (branch : List α → α) : α :=
  branch [skip 111, skip 111, branch [skip 255, skip 255, skip 7, skip 7, color 0x3d289c0932480, skip 111, skip
  111, color 0x3d289b8932480, skip 367, skip 367, skip 367, skip 255, skip 255, skip 367, skip 367, skip 383,
  skip 383, skip 383, skip 1567, skip 479, skip 581, skip 387, skip 614, skip 367, color 0xca89c5132380, color
  0x4a89bbc32100, skip 367, skip 367, skip 367, color 0x44a89b8c32100, skip 367, skip 367, skip 367, skip 367],
  branch [color 0x1da8bb313a480, skip 7, skip 7, color 0x3ca89b095a480, skip 111, skip 111, color 0xda99b18ba480,
  color 0x25a89b313a480, color 0x55a89b313a480, color 0x38299b98b2480, skip 1133, color 0x2da89b013a480, color
  0xdae1b310a480, color 0x2d809b313a480, skip 383, skip 383, skip 383, skip 479, skip 581, skip 387, skip 1567,
  skip 483, skip 1599, skip 1743, color 0x4ba89b315a380, skip 1607, color 0x45a8bb09ba100, skip 1743, skip 1743,
  color 0x5d123e2298503, color 0x45a89b313a480], branch [color 0x5928bb31ba480, color 0x202e1b310bc80, skip 7,
  skip 7, color 0x928bb31ba480, skip 111, skip 111, color 0x9299b18ba480, color 0x2128bb31ba480, color
  0x3da89b8932480, color 0x50a93b11ba480, skip 333, color 0x29288331ba480, color 0x8de1ba932480, color
  0x11589b283a480, skip 383, skip 383, skip 383, skip 1567, skip 479, skip 387, skip 1567, skip 483, color
  0xba91b348a380, color 0x38289b34ba100, skip 709, color 0x41288331ba480, color 0x4128bb09ba100, skip 1743, skip
  1743, color 0xba89e6035201, skip 717], branch [skip 7, skip 7, color 0xda8bb313a480, skip 111, skip 111, color
  0xa29bb30bc480, skip 263, color 0x2228bb093c480, color 0x3da8a62133c80, color 0x3da9a3210bc80, skip 1133, color
  0xdae3b310a480, color 0x2a58bb313c480, skip 383, skip 383, skip 383, skip 1567, skip 479, skip 581, skip 1567,
  skip 483, color 0x5a8bb34ba100, skip 1743, skip 1695, color 0x5a8bb313a480, color 0x45a8bb0cba100, skip 1743,
  skip 1743, skip 1703, color 0x45a8bb313a480], branch [skip 7, skip 7, color 0xcae3b30ba480, skip 111, skip 111,
  color 0xa29bb30bc480, color 0x3a2e23310bc80, color 0xa2e23310bc80, color 0x3a2e23310bc80, color
  0x3a29a3310bc80, skip 1133, color 0x2a2e3b30b8480, color 0x105e3b28ba480, skip 383, skip 383, skip 383, skip
  1567, skip 479, skip 581, skip 387, skip 483, skip 1599, skip 1743, skip 1695, color 0x422e38b0b8480, color
  0x40ae3b348a100, skip 1743, skip 1743, color 0xd28d30339a01, color 0x325e3b28bc480], skip 7, skip 7, branch
  [skip 111, skip 111, color 0x38a8a45933c80, color 0x38a9a330dbc80, skip 1133, color 0x28a8bb313a480, skip 383,
  skip 383, skip 1567, skip 479, skip 581, skip 387, skip 1567, skip 483, skip 399, skip 1776, skip 1743, color
  0x4ba89b095a380, color 0x33a8bb095a480, skip 407, skip 1743, color 0xe50e32815201, color 0x3428bb093a480], skip
  111, skip 111, branch [color 0x3d28a40933c80, color 0x10a9a330d3c80, skip 1133, color 0x28a9bb30ba480, color
  0x10d9bb28ba480, skip 383, skip 383, skip 1567, skip 479, skip 581, skip 387, skip 1567, skip 483, color
  0x60a9b8b0ba480, skip 1776, skip 1743, color 0x4ba89b0952380, color 0x30a9bb38d2480, skip 407, skip 503, color
  0x5e54be4298203, color 0x30d9bb28ba480], branch [skip 263, skip 263, skip 263, color 0x2a58bb313a480, skip 383,
  skip 383, skip 383, skip 1567, skip 479, skip 581, skip 387, skip 622, skip 483, color 0xba8a45933c80, color
  0x3a8a45c33900, skip 677, skip 647, skip 647, color 0x228bb313a480, color 0x4228bb0c3a100, skip 1743, skip 685,
  skip 647], branch [skip 1133, color 0x2a28bb093c480, color 0x2bd8a38934480, skip 383, skip 383, skip 383, skip
  479, skip 581, skip 387, skip 1567, skip 483, skip 1599, color 0x3a8a3095c380, skip 1743, color
  0x4ba89b095a380, color 0x30a8a3215c380, skip 1607, skip 1743, skip 1743, color 0x43ab23b0dc480], branch [skip
  333, color 0x2d28bb313a480, color 0xbde23290bc80, skip 383, skip 383, skip 383, skip 1567, skip 581, skip 387,
  skip 1567, skip 483, color 0xba8a3315c380, color 0x3a8a3315c380, skip 1743, skip 1871, skip 1875, color
  0x528bb313a480, color 0x4128bb0cba100, skip 685, skip 717], branch [skip 333, color 0x2829bb30ba480, color
  0xbd9a3290bc80, color 0x13d9a32883c80, skip 383, skip 383, skip 383, skip 1567, skip 479, skip 387, skip 1567,
  skip 483, color 0xba9a3310c380, color 0x3a9a3348b900, skip 1743, skip 1871, skip 709, color 0x4029b8b0ba480,
  color 0x40a9bb34ba100, skip 1743, skip 717], skip 1133, branch [skip 383, skip 383, skip 383, skip 1567, skip
  479, skip 581, skip 1567, skip 483, color 0xaa8bb313a480, color 0x3aa8bb04ba100, skip 1743, skip 1695, color
  0x5aa8bb313a480, color 0x42a8bb0cba100, skip 1743, skip 1743, skip 1703], branch [skip 383, skip 383, skip 383,
  skip 1567, skip 479, skip 581, skip 387, skip 483, color 0x60ae38b13a480, color 0xae3b348a100, skip 1743, color
  0x48de1b290a380, color 0x30de3b290a480, skip 1607, skip 1743, skip 1743, skip 1703], branch [skip 383, skip
  383, skip 383, skip 1567, skip 479, skip 581, skip 387, skip 1567, color 0xad8bb313a480, color 0x3900bb2cba100,
  skip 677, skip 1871, skip 1875, color 0x4058bb293a480, color 0x4128bb0cba100, skip 685, color 0x2c28bb313a480],
  skip 383, skip 383, skip 383, skip 1567, skip 479, skip 581, skip 387, skip 1567, skip 483, branch [skip 399,
  skip 399, skip 1743, skip 1599, color 0x435b38a8ba480], branch [skip 407, skip 1371, skip 1743, color
  0x3858ab34ba100, color 0x3058bb2cba100], skip 1743, branch [skip 1607, color 0x43d8ab09ba100, skip 1743, skip
  1469, skip 717], branch [color 0xab38b13a480, color 0x3b28bb0cba100, skip 1743, skip 685, skip 709], branch [],
  branch [], skip 1743, skip 1743, branch [], branch []]

private def part140_322_3 (α : Type) (skip color : Nat → α) (branch : List α → α) : α :=
  branch [branch [skip 293, color 0x2c605080b9201, skip 7, skip 7, skip 7, color 0x2460508093a01, color
  0x14285080bca01, skip 293, color 0x948a33143c80, color 0x55c92310c3c80, color 0x38492330c3c80, skip 293, color
  0x19ab88344bd82, color 0x1428508091a01, skip 293, skip 383, skip 383, skip 1567, skip 479, skip 581, skip 387,
  skip 1567, skip 483, skip 399, color 0x2dc91b30c2480, color 0x41ce0ab543c82, skip 407, color 0x1428508093201,
  skip 1745, skip 1745, color 0x40060e095201, color 0x532b8c044b982], branch [color 0xe491b340a480, color
  0x26495330da480, skip 7, skip 7, skip 7, color 0x44a98c345bc82, color 0x2dc98a8cc3d82, color 0x3e4923340bc80,
  color 0xe48a3315bc80, color 0x56492310dbc80, color 0x3e49a3310bc80, color 0x2e495330da480, color
  0x1e2b8834c3d82, color 0x3ad9d4b4c0d82, color 0x2629d4b0c3d82, skip 383, skip 1567, skip 479, skip 581, skip
  387, skip 1567, skip 483, color 0x3e492b318a480, color 0x13665a0309501, skip 407, color 0x460ccb30da100, skip
  503, color 0x2e298c345b802, color 0x2e298cb4c3802, color 0x56298cb4c3802], branch [skip 255, skip 255, skip 7,
  skip 7, skip 7, skip 301, color 0x3d489c1930480, color 0x3d089b1952480, color 0x3d489c0932480, color
  0x11c8a45433c80, color 0x3d489c1932480, skip 255, skip 255, color 0x8ce1b290a480, color 0x15009c2c32480, skip
  383, skip 383, skip 1567, skip 479, skip 581, skip 387, skip 614, skip 483, skip 399, skip 677, skip 639, skip
  407, color 0x45489c0c32100, color 0x45489b315a480, skip 685, skip 639, skip 639], branch [skip 325, color
  0x20491b30dbc80, skip 7, skip 7, skip 7, color 0x60491b18c2480, color 0x38499b1908480, color 0x38091b18d2480,
  color 0x384923318bc80, color 0x84923318bc80, color 0x504923118bc80, skip 333, color 0x29488301da480, color
  0x84e1b290a480, color 0x11009b285a480, skip 383, skip 383, skip 1567, skip 479, skip 387, skip 1567, skip 483,
  skip 399, skip 709, skip 407, color 0x40489b0cda100, color 0x40491b10da480, color 0x24389a0516281, color
  0x28298cb4c3802, skip 717], branch [skip 7, skip 7, skip 7, skip 301, color 0x3a49d3010a480, color
  0x3a09d330d2480, skip 263, color 0x2248d3095bc80, color 0x32ce0ae4c3982, skip 325, color 0x2a48d3015a480, color
  0xa4e53290a480, color 0x5200d3295a480, skip 383, skip 383, skip 1567, skip 479, skip 581, skip 387, skip 1567,
  skip 483, skip 399, color 0x3948d334dba00, skip 1695, skip 407, color 0x4248d30cda100, color 0x4248d3315a180,
  color 0x2ace0a845b982, skip 1703, skip 1795], branch [skip 7, skip 7, skip 7, color 0x44a9885c63c82, color
  0x12935880a3d01, color 0x28498a8cc3d82, skip 263, color 0x50298c8cc3d82, color 0x30298ce4c3d82, color
  0x42931880a6501, color 0x2a48d3315bc80, color 0x3da9880cc5582, color 0x3c283e2298503, skip 383, skip 383, skip
  1567, skip 479, skip 581, skip 1567, skip 483, color 0x12e35080b9281, skip 1695, skip 407, color
  0x28498a8cc3802, color 0x2e49880463d82, color 0xa935080a6281, skip 1703, color 0x56298804c3d82], skip 7, skip
  7, skip 7, branch [skip 301, color 0x9c8a33143c80, skip 301, color 0xd1a3d22e0583, color 0x5c298c0c5bc82, skip
  301, skip 383, skip 383, skip 1567, skip 479, skip 581, skip 387, skip 1567, skip 483, skip 399, skip 1753,
  color 0x2e499b18c2480, color 0x551a3d22e0583, skip 407, skip 1786, skip 1753, color 0x2c298c045bc82, color
  0x54298c045bc82], branch [color 0x39c8a3015bc80, color 0xbc9a33108480, color 0x53c9a33108480, color
  0x2bc9d3010a480, color 0x59ab8c8cc3d82, color 0x3a183e32d0203, skip 383, skip 1567, skip 479, skip 581, skip
  387, skip 1567, skip 483, skip 399, color 0x39cccb010ba00, color 0x2bc99b1908480, color 0x501a3e22d0d83, color
  0x4389cb00ca100, skip 503, color 0x29ce0ae4c3802, color 0x51ab8c84c3d82], branch [color 0x3d48a40933c80, color
  0x10c9a330d3c80, color 0x2b89d330d2480, color 0x1acb880cc3d82, color 0x22c98a8cc3d82, skip 383, skip 1567, skip
  479, skip 581, skip 387, skip 1567, skip 483, skip 399, color 0x28c98ab4c3d82, color 0x2b899b18d2480, color
  0x492b5080a4e01, skip 407, skip 503, color 0x900e2283cd01, color 0x53a98c0c5c802], branch [skip 263, skip 263,
  skip 263, color 0x1380a42c33c80, skip 383, skip 383, skip 1567, skip 479, skip 581, skip 387, skip 622, skip
  483, skip 399, skip 677, skip 647, skip 647, skip 407, color 0x43c8a40c33900, color 0x4148a3345b980, skip 685,
  skip 647], branch [color 0x50c8a3295bc80, color 0x2b88a33158480, color 0x2880a3315bc80, skip 383, skip 383,
  skip 479, skip 581, skip 387, skip 1567, skip 483, skip 399, color 0x38c8a3315bc80, color 0x2a089b315bc80,
  color 0x30c8a3215bc80, skip 407, color 0x40c8a3315b980, color 0x20c9a3310bc80, color 0x30c8a3295bc80], branch
  [skip 333, color 0x2d48a3015bc80, color 0xd4e23290bc80, skip 383, skip 383, skip 1567, skip 581, skip 387, skip
  1567, skip 483, skip 399, color 0x3d492310dbc80, color 0x2d489b315a480, color 0x3548a3215bc80, skip 407, color
  0x4148a30cdb900, skip 685, skip 717], branch [skip 333, color 0x2bc983010a480, color 0xbc9a3290bc80, color
  0x1381a3280bc80, skip 383, skip 383, skip 1567, skip 479, skip 387, skip 1567, skip 483, skip 399, color
  0x3c9a3310bc80, color 0x3c99b190a480, skip 709, skip 407, color 0x43c9a3348b900, color 0x43c8a3315b980, skip
  717], branch [skip 383, skip 383, skip 1567, skip 479, skip 581, skip 387, skip 1567, skip 483, skip 399, color
  0x3ac953348ba00, skip 1695, skip 1803, skip 407, color 0x42c8d30cda100, color 0x42c8d3315a180, color
  0x62c9d3310ba00, skip 1703], branch [skip 383, skip 383, skip 1567, skip 479, skip 581, skip 1567, skip 483,
  skip 399, color 0x9ab8834c3d82, skip 1695, color 0x509a3d22e0583, color 0x28498a8cc3802, color 0x2bc988043d582,
  color 0x29ab8804c3d82, skip 1703], branch [skip 383, skip 383, skip 1567, skip 479, skip 581, skip 387, skip
  483, skip 399, color 0xba9d4b4c0d82, color 0x28ce1b310a480, color 0x192b508091e01, skip 407, color
  0x2bc98e0cbc002, color 0x2128d20591a81, skip 1703], branch [skip 383, skip 383, skip 1567, skip 479, skip 581,
  skip 387, skip 1567, skip 399, skip 677, color 0x2a809b315a480, color 0x53983d32e0203, skip 407, color
  0x2a498a8cc3802, skip 685, color 0x2c00a3315bc80], skip 383, skip 383, skip 1567, skip 479, skip 581, skip 387,
  skip 1567, skip 483, skip 399, branch [skip 407, color 0x28c98ab4c3802, skip 503, skip 1461, skip 677], branch
  [skip 407, color 0x4388ab31da100, color 0x43c8ab315a180, skip 1469, skip 717], branch [skip 407, color
  0x14ab508093601, color 0x54298c84c3d82, skip 685, skip 709], skip 407, branch [], branch [], branch [], branch
  [], branch []]

private def part140_322_4 (α : Type) (skip color : Nat → α) (branch : List α → α) : α :=
  branch [branch [skip 255, skip 255, color 0xd491b345a480, skip 7, skip 7, skip 7, skip 7, skip 7, color
  0x9499c18b2480, color 0x9489c5432480, color 0x56489b315a480, color 0x39499c18b2480, skip 255, skip 255, color
  0xd4e1c2932480, color 0x2d489b315a480, skip 383, skip 383, skip 1567, skip 479, skip 581, skip 387, skip 614,
  skip 483, color 0x5489c3c32100, skip 495, skip 639, color 0x1489c5432480, color 0x44e09c5432100, skip 503, skip
  685, skip 639, skip 639], branch [color 0x25c89b315a480, color 0x43935880ba501, skip 7, skip 7, skip 7, skip 7,
  skip 7, color 0x423a1aab49404, color 0x6390da013d181, color 0x5390de04ba501, color 0x38491b18da480, color
  0x4b93d880e2501, color 0x423a1b30a9404, color 0x542213b29c04, color 0x2545a639a9404, skip 383, skip 383, skip
  479, skip 581, skip 387, skip 1567, skip 483, skip 495, color 0x4b935880ba501, skip 1607, color
  0x41649b30da100, skip 503, color 0x2390de053a281, color 0xb90de603a501, color 0x13965880ba501], branch [skip
  325, color 0x264e1b310bc80, skip 7, skip 7, skip 7, skip 7, skip 7, color 0xe491b18d2480, color
  0x3e4923318bc80, color 0x26489b095bc80, color 0x3e491b18da480, color 0x56491b28da480, color 0x2e491b30da480,
  color 0xe4e1b290a480, color 0x2e491b10da480, skip 383, skip 383, skip 1567, skip 581, skip 387, skip 1567, skip
  483, color 0x63ccb318a100, skip 709, color 0x64918b0da480, color 0x46489b0cda100, skip 503, color
  0x2ae18cb45b802, color 0x2e298c8433d82, color 0x36491b28da480], branch [skip 7, skip 7, skip 7, skip 7, skip 7,
  color 0xa495330d2480, skip 263, color 0x948a3255bc80, color 0x1148a3255bc80, skip 325, color 0x2a495330da480,
  color 0xa4e53295a480, color 0x2a495310da480, skip 383, skip 383, skip 1567, skip 479, skip 581, skip 387, skip
  1567, skip 483, color 0x23ccb30da100, skip 495, skip 1695, color 0x2495330da480, color 0x4264cb30da100, skip
  503, color 0xd235890bd201, skip 1703, skip 1795], branch [skip 7, skip 7, skip 7, skip 7, skip 7, color
  0x60da3e2298503, color 0x3e48a42133c80, color 0xe48a3215bc80, color 0x524e233093c80, color 0x3e492320dbc80,
  color 0x62495328dbc80, color 0x15635880b9d01, color 0x45135880b9d01, skip 383, skip 383, skip 1567, skip 479,
  skip 581, skip 387, skip 483, skip 495, skip 1695, color 0xd134200b9d01, color 0x4164cb30da100, skip 503, color
  0xd135080a1a81, color 0xd30da1039d01, color 0x15135880b9d01], branch [skip 7, skip 7, skip 7, skip 7, skip 7,
  color 0x28d98ab463d82, color 0x38c9242433c80, color 0x64635890ba501, color 0x5430da133e501, color
  0x38c9a32103c80, color 0x4c33da130e501, color 0x18ab883463d82, color 0x3da98c8c65582, skip 383, skip 383, skip
  1567, skip 479, skip 581, skip 387, skip 1567, color 0x3864cb30da100, color 0x38c92b31da480, color
  0xc30c21363d01, color 0x28a98cb462002, skip 503, skip 685, color 0xc30da103e501, color 0xc365a130e501], skip 7,
  skip 7, skip 7, skip 7, skip 7, branch [color 0x38c92330d3c80, color 0x50c92610b3c80, color 0x18c95328d2480,
  color 0x5624be0a98203, color 0xad98ab423d82, skip 383, skip 1567, skip 479, skip 581, skip 387, skip 1567, skip
  483, color 0xb9cb30d2100, skip 495, color 0x28b91b18d2480, color 0x5824be629da03, skip 407, skip 503, color
  0x5e24be4298203, color 0x53a9d4b458802], branch [skip 263, skip 263, skip 263, color 0x2948a33413c80, skip 383,
  skip 383, skip 1567, skip 479, skip 581, skip 387, skip 622, skip 483, color 0x264cc38b2100, skip 495, skip
  647, skip 647, color 0x3c8a3315bc80, color 0x4264cb30da100, skip 503, skip 685, skip 647], branch [color
  0x50c8a3295bc80, color 0x28c8a3315bc80, color 0x28c8a3315bc80, skip 383, skip 383, skip 479, skip 581, skip
  387, skip 1567, skip 483, color 0x3bca330dc100, skip 495, color 0x28b89b315a480, color 0x30c8a3215bc80, skip
  1607, skip 503, color 0x20c8a3315bc80, color 0x30c8a3295bc80], branch [skip 333, color 0x2d492610b3c80, color
  0xd4e23295bc80, skip 383, skip 383, skip 1567, skip 581, skip 387, skip 1567, skip 483, color 0x148a63cb4100,
  skip 495, color 0x2d48a33193c80, color 0x35492610b3c80, color 0x5492610b3c80, color 0x4164cb30da100, skip 685,
  skip 717], branch [skip 333, color 0x1bc90328da480, color 0xbc9a3295bc80, color 0x2949a33083c80, skip 383, skip
  383, skip 1567, skip 479, skip 387, skip 622, skip 483, color 0x3c9a330db900, skip 495, color 0x29c92330dbc80,
  skip 709, color 0x43c90330da480, color 0x43e1cb30da100, skip 503, skip 717], branch [skip 383, skip 383, skip
  1567, skip 479, skip 581, skip 387, skip 1567, skip 483, color 0x53ccb28da100, skip 495, skip 1695, skip 1803,
  skip 1607, color 0x4564cb28da100, skip 503, color 0x61c8d3295ba00, skip 1703], branch [skip 383, skip 383, skip
  1567, skip 479, skip 581, skip 1567, skip 483, color 0x2bccb30da100, skip 495, skip 1695, color
  0x590a3e2298503, color 0x42e4cb30da100, skip 503, color 0x180bd2b45b802, skip 1703], branch [skip 383, skip
  383, skip 1567, skip 479, skip 581, skip 387, skip 483, color 0x2042213b29c04, skip 495, color 0x28be1b315a480,
  color 0x64d44d990a305, skip 1607, skip 503, color 0x2d89d2b45b802, skip 1703], branch [skip 383, skip 383, skip
  1567, skip 479, skip 581, skip 387, skip 1567, color 0x13ccb28da100, skip 495, color 0x3ac8ab3192480, color
  0x48365a130e501, color 0x23883cb298503, color 0x4164cb28da100, skip 685, color 0x2c492310dbc80], skip 383, skip
  383, skip 1567, skip 479, skip 581, skip 387, skip 1567, skip 483, branch [skip 407, skip 503, color
  0x3861cb30da100, color 0x383cab30da100, color 0x303ccb28da100], skip 495, branch [skip 1607, color
  0x43c8ab31da100, skip 503, skip 1469, skip 717], branch [color 0xcb642130bd01, color 0x4364cb38da100, skip 503,
  skip 685, skip 709], branch [], branch [], skip 503, branch [], branch [], branch []]

private def tree140_322 (α : Type) (skip color : Nat → α) (branch : List α → α) : α :=
  branch [(part140_322_0 α skip color branch), (part140_322_1 α skip color branch), (part140_322_2 α skip color
  branch), (part140_322_3 α skip color branch), branch [skip 293, branch [color 0x25909b3143c80, skip 293, skip
  7, skip 7, skip 7, skip 7, color 0x3d919b18c0480, color 0xd919b18c2480, skip 293, color 0x55909b3142480, color
  0x3d811b18c2480, skip 293, color 0x2d909b0142480, color 0xd961b2942480, skip 293, skip 383, skip 383, skip 383,
  skip 479, skip 581, skip 387, skip 1567, skip 483, skip 1599, skip 1745, color 0x35909b3942480, skip 1607,
  color 0x41589b34c2100, skip 1745, skip 1745, color 0x3c060e0ba501, color 0x35909b2942480], skip 293, branch
  [skip 7, skip 7, skip 7, skip 7, color 0x23405090e3a01, color 0x28360a8c4b982, skip 263, color 0xd90a32143c80,
  color 0x5590a32143c80, color 0x3d91a320c3c80, skip 293, color 0x2b405090b9a01, skip 293, skip 383, skip 383,
  skip 383, skip 1567, skip 479, skip 581, skip 1567, skip 483, color 0x51405080bb201, skip 1745, skip 1695,
  color 0xd60c39306201, color 0x28318a8c4b802, skip 1745, skip 1745, skip 1703, color 0xb46509586201], branch
  [skip 7, skip 7, skip 7, skip 7, color 0x25405080b9a01, color 0x29358a8c4b982, skip 293, color 0xa10a33143c80,
  color 0x52592310c3c80, color 0x3a012330c3c80, skip 293, color 0x1c9b88344bd82, skip 293, skip 383, skip 383,
  skip 383, skip 1567, skip 479, skip 581, skip 387, skip 483, skip 1599, skip 1745, skip 1695, color
  0x9e043830d201, color 0x2cb18a8c4b802, skip 1745, skip 1745, color 0xd40508339a01, color 0xd40508339a01], skip
  293, skip 7, skip 7, skip 7, skip 7, branch [skip 293, color 0x990a33143c80, color 0x51d92310c3c80, skip 293,
  color 0x59b38a8c4b982, skip 293, skip 383, skip 383, skip 1567, skip 479, skip 581, skip 387, skip 1567, skip
  483, skip 1777, skip 1778, skip 495, color 0x2bd91b18c2480, color 0x4bc358a086501, color 0x43d9cb30c2100, skip
  503, color 0xc05a20e3d01, color 0x10c65a2083d01], branch [skip 293, color 0x50d92310c3c80, skip 293, color
  0x1ab3880c4b982, skip 293, skip 383, skip 383, skip 1567, skip 479, skip 581, skip 387, skip 1567, skip 483,
  skip 1777, skip 1778, skip 1745, color 0x28d91b18c2480, color 0x42b60a8d4b982, skip 407, skip 503, color
  0xe40e2253c801, color 0x529b8a8c4b802], skip 293, branch [skip 293, color 0x2890a33143c80, skip 293, skip 383,
  skip 383, skip 383, skip 479, skip 581, skip 387, skip 1567, skip 483, skip 1599, color 0xd8a334c3900, skip
  1745, color 0x2bd91b30c2480, color 0x3090a32143c80, skip 1607, skip 1745, skip 1745, color 0x3090a32943c80],
  branch [skip 293, color 0x2d592310c3c80, color 0xd16232943c80, skip 383, skip 383, skip 383, skip 1567, skip
  581, skip 387, skip 1567, skip 483, color 0x65592310c3c80, color 0x158a334c3900, skip 1745, skip 1873, color
  0x35592310c3c80, color 0x5592310c3c80, color 0x4158a334c3900, skip 685, skip 717], branch [skip 293, color
  0x1bd90328c2480, color 0xb91a32943c80, skip 293, skip 383, skip 383, skip 383, skip 1567, skip 479, skip 387,
  skip 622, skip 483, color 0x63d92330c3c80, color 0x3d9a330c3900, skip 1745, skip 1873, skip 709, color
  0x43d90330c2480, color 0x43d9a330c3900, skip 1745, skip 717], skip 293, branch [skip 383, skip 383, skip 383,
  skip 1567, skip 479, skip 581, skip 1567, skip 483, color 0x299b88344bd82, color 0x299b88344bd82, skip 1745,
  skip 1695, color 0x419b88354bd82, color 0x29b3c80448982, skip 1745, skip 1745, skip 1703], branch [skip 383,
  skip 383, skip 383, skip 1567, skip 479, skip 581, skip 387, skip 483, color 0x43b60a8c4d182, color
  0x2bb60a8c4d182, skip 1745, color 0x28961b3142480, color 0x1d338a8c4bd82, skip 1607, skip 1745, skip 1745, skip
  1703], skip 293, skip 383, skip 383, skip 383, skip 1567, skip 479, skip 581, skip 387, skip 1567, skip 483,
  branch [skip 399, skip 399, skip 1745, skip 1599, skip 2001], branch [skip 407, skip 1371, skip 1745, color
  0x3858ab34c2100, color 0x15405080bb201], skip 1745, branch [skip 1607, skip 2177, skip 1745, skip 1469, skip
  717], branch [color 0x31b60a844bd82, color 0x29b60a8c4b802, skip 1745, skip 685, skip 709], branch [], branch
  [], skip 1745, skip 1745, branch [], branch []], (part140_322_4 α skip color branch), branch [branch [skip 255,
  skip 255, color 0xd11b340a480, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, color 0x9509b345a480, color
  0x51d12410b3c80, color 0x39019c18b2480, skip 255, skip 255, color 0x9561c2c32480, color 0x11509c2c32480, skip
  383, skip 383, skip 1567, skip 479, skip 581, skip 387, skip 614, skip 483, skip 399, skip 495, skip 639, color
  0x41509d0432480, color 0x44909b3452100, color 0x41509b3412480, skip 685, skip 639, skip 639], branch [skip 325,
  color 0x4a91883463d82, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, color 0x2ca98e6233d82, color
  0x54ac0a89b3d82, color 0x38809b1952480, color 0x2ca98abc34d82, color 0x1cab883c34d82, color 0x3ca98a8c34d82,
  color 0x24a9d2b8b4d82, skip 383, skip 383, skip 1567, skip 581, skip 387, skip 1567, skip 483, skip 399, skip
  709, color 0x1ca98ab463802, color 0x40909b34d2100, color 0x2ca98e343c802, color 0x2cb98ab45c802, color
  0x2ca98ae433802, color 0x54a98abc34802], branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 263,
  color 0xa58d33152480, color 0x55636080bca01, skip 325, color 0x98a3e2298503, color 0x2a35c90329c04, color
  0x5463d6030ca01, skip 383, skip 383, skip 1567, skip 479, skip 581, skip 387, skip 1567, skip 483, skip 399,
  skip 495, skip 1695, color 0xd63c6030ba01, color 0x4210d334d2100, color 0x2960ab43c982, color 0x2a918ab45b802,
  skip 1703, skip 1795], branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 263, color 0x5c0a2e2498503,
  color 0x51636080bcd01, color 0x41631880a4d01, color 0x498a3e2298503, color 0x2a32138a9c04, color
  0x40a3e2298503, skip 383, skip 383, skip 1567, skip 479, skip 581, skip 1567, skip 483, skip 495, skip 1695,
  color 0x9634200bcd01, color 0x12a32138a9c04, color 0x28118db43c802, color 0x9635080a4a81, skip 1703, color
  0x96352058ce01], branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, color 0x646352010c981, color
  0x50092320d3c80, color 0x54636080bcd01, color 0x3881232053c80, color 0x28918ab463d82, color 0x3891883464d82,
  color 0x3c918a8c64d82, skip 383, skip 383, skip 1567, skip 479, skip 581, skip 387, skip 614, skip 399, color
  0x28391b30d2480, color 0xc634200bcd01, color 0x2c918a8c63802, color 0x2c91d630bc802, skip 685, color
  0xc60e2033cd01, color 0xc6352058ce01], skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, branch [skip 263, skip
  263, skip 263, color 0x466152058c981, skip 383, skip 383, skip 1567, skip 479, skip 581, skip 387, skip 622,
  skip 483, skip 399, skip 495, skip 647, skip 647, color 0xe6142050b981, color 0x4390a33453900, color
  0x50e162050c981, skip 685, skip 647], branch [color 0x4d8a3e2298503, color 0xd8a3e2298503, color
  0x4560e205bcd01, skip 383, skip 383, skip 479, skip 581, skip 387, skip 1567, skip 483, skip 399, skip 495,
  color 0x2d391b30d2480, color 0x35392320d4480, skip 1607, color 0x52c0a89bcd82, color 0x1260e2053ca81, color
  0x158a3e2298503], branch [skip 333, color 0xb8ce23218503, color 0x3d298a8c34d82, skip 383, skip 383, skip 1567,
  skip 581, skip 387, skip 1567, skip 483, skip 399, skip 495, color 0x2d391b10da480, color 0x31392320d4480,
  color 0x1d298a8433d82, color 0x4110a334d3900, skip 685, skip 717], branch [skip 333, color 0x1b810328d2480,
  color 0xb81a32953c80, color 0x1380a32853c80, skip 383, skip 383, skip 1567, skip 479, skip 387, skip 622, skip
  483, skip 399, skip 495, color 0x29812330d3c80, skip 709, color 0x43810330d2480, color 0x4381a330d3900, color
  0x43812310d3980, skip 717], branch [skip 383, skip 383, skip 1567, skip 479, skip 581, skip 387, skip 1567,
  skip 483, skip 399, skip 495, skip 1695, skip 1803, skip 1607, color 0x4290d334d2100, color 0x2a298cb43d002,
  color 0xce3d080a4a81, skip 1703], branch [skip 383, skip 383, skip 1567, skip 479, skip 581, skip 1567, skip
  483, skip 399, skip 495, skip 1695, color 0x588a3e2298503, color 0x388a3e2298503, color 0x28298cb43d002, color
  0x182b8ab45b802, skip 1703], branch [skip 383, skip 383, skip 1567, skip 479, skip 581, skip 387, skip 483,
  skip 399, skip 495, color 0x28be1b3152480, color 0x2035a13b29c04, skip 1607, color 0x2ba9d4b438802, color
  0x2b898ab45c802, skip 1703], branch [skip 383, skip 383, skip 1567, skip 479, skip 581, skip 387, skip 622,
  skip 399, skip 495, color 0x2ab91b10d2480, color 0x4c6352058ce01, color 0xc60c205bcd01, color 0x380a3e2298503,
  skip 685, color 0xc60e205bcd01], skip 383, skip 383, skip 1567, skip 479, skip 581, skip 387, skip 1567, skip
  483, skip 399, skip 495, branch [skip 1607, color 0x4390ab31d2100, color 0x44b92b10d2180, skip 1469, skip 717],
  branch [color 0xce34200bcd01, color 0x658a3e2298503, color 0x54e35080bce01, skip 685, skip 709], branch [],
  branch [], branch [], branch [], branch [], branch []], branch [skip 255, skip 255, skip 255, branch [skip 7,
  skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, color 0x28b9d2d260d82, color 0x28b98cd263d82, color
  0x38a19b1902480, skip 255, skip 255, color 0xa8e1b310a480, skip 383, skip 383, skip 383, skip 1567, skip 479,
  skip 581, skip 387, skip 614, color 0x1c3942130e501, color 0x38489c5432100, skip 677, color 0xc5b42390e501,
  color 0x28b98a8463a02, color 0x41d09b315a480, skip 685, skip 639, skip 639], skip 7, skip 7, skip 7, skip 7,
  skip 7, skip 7, skip 7, branch [skip 255, skip 255, color 0x10d0a429b3c80, skip 383, skip 383, skip 383, skip
  479, skip 581, skip 387, skip 614, skip 483, skip 655, skip 656, skip 751, skip 677, skip 639, skip 1607, color
  0x40c8a55133980, skip 685, skip 639], branch [skip 255, skip 255, color 0x9561c2c32480, skip 383, skip 383,
  skip 383, skip 1567, skip 581, skip 387, skip 614, skip 483, color 0x61509c3c32480, color 0x1489c3c32100, skip
  751, skip 677, skip 639, color 0x418a55133c80, color 0x41489c5432100, skip 685, skip 639], branch [skip 255,
  skip 255, color 0xbd19c1932480, color 0x2bd09b1902480, skip 383, skip 383, skip 383, skip 1567, skip 479, skip
  387, skip 614, skip 483, color 0x3bd09c1932480, color 0x3c89c1c32100, skip 751, skip 677, skip 639, color
  0x3d09c1932480, color 0x43c89c1c32100, color 0x41c8a55133980, skip 639], skip 255, skip 255, branch [skip 383,
  skip 383, skip 383, skip 640, skip 479, skip 581, skip 387, skip 483, color 0x60be1c2932480, skip 656, skip
  751, skip 677, skip 639, skip 1607, color 0x40d61b295a480, skip 685, skip 639], branch [skip 383, skip 383,
  skip 383, skip 1567, skip 479, skip 581, skip 387, skip 614, color 0x62d09c3932480, color 0x1389c2c32100, skip
  751, skip 677, skip 639, color 0x1509c2c32480, color 0x41489c2c32100, skip 685, skip 639], skip 383, skip 383,
  skip 383, skip 1567, skip 479, skip 581, skip 387, skip 614, skip 483, branch [skip 399, skip 399, skip 685,
  skip 639, skip 639], branch [skip 407, skip 1367, skip 685, skip 639, skip 639], branch [skip 407, skip 751,
  skip 495, skip 639, skip 639], skip 677, skip 639, branch [], branch [], branch [], skip 685, skip 639, skip
  639], branch [branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, color 0x51d8a3215bc80,
  skip 325, color 0x2a589b015a480, color 0xa5e1b295a480, color 0x50589b295a480, skip 383, skip 383, skip 383,
  skip 479, skip 581, skip 387, skip 1567, skip 483, skip 1599, color 0x1a389b315a480, color 0x39589b34dba00,
  skip 1607, color 0x42589b34da100, color 0x4258d3315a180, color 0xd3b2080a5281, skip 1703, skip 1795], branch
  [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, color 0x513b6080ba501, color 0x3a019b18dbc80,
  color 0x1aa2093b29c04, color 0x2d22138a9c04, color 0x22a59e38a9404, skip 383, skip 383, skip 383, skip 479,
  skip 581, skip 1567, skip 483, color 0x1a389b315c480, color 0x62389b315c200, skip 1607, color 0x12d22138a9c04,
  color 0x2cac0801bd582, color 0x93b5080ba281, skip 1703, color 0x93b5085ba601], branch [skip 7, skip 7, skip 7,
  skip 7, skip 7, skip 7, skip 7, skip 7, color 0x50209b315bc80, color 0x38209b195bc80, color 0x28ab8ab9e4d82,
  color 0x1cabd038e4d82, color 0x3cac0a89e4d82, skip 383, skip 383, skip 383, skip 479, skip 581, skip 387, skip
  614, skip 1599, skip 677, skip 1607, color 0x40089b34da100, color 0x28ac0e01bcd82, skip 685, color
  0x28b98a8164d82, color 0x143b5080ba601], skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, branch
  [skip 333, color 0x43a59a30a9404, color 0x6515cb1c0a605, skip 383, skip 383, skip 383, skip 581, skip 387, skip
  614, skip 483, skip 1599, color 0x1d389b315a480, color 0xba4424329184, color 0x35389b215c480, skip 1607, color
  0x1252193b2e404, skip 685, skip 717], branch [skip 333, color 0x2b819b18da480, color 0xb819b195a480, color
  0x13819b1882480, skip 383, skip 383, skip 383, skip 479, skip 387, skip 614, skip 483, skip 1599, color
  0x1b819b310a480, color 0x3a011b18dba00, skip 709, skip 1607, color 0x43819b18da100, color 0x4180a3315b980, skip
  717], branch [skip 383, skip 383, skip 383, skip 479, skip 581, skip 387, skip 1567, skip 483, skip 1599, color
  0x1d389b295a480, color 0x4452210b2c184, skip 1803, skip 1607, skip 1820, color 0x2a2a8c81bd582, color
  0x14bbd6058a281, skip 1703], branch [skip 383, skip 383, skip 383, skip 479, skip 581, skip 1567, skip 483,
  skip 1599, color 0x1ab89b015a480, color 0x9c22330a9184, color 0x32b89b015a480, color 0x14522130a9c04, color
  0x29ae08043cd82, color 0x182b8abc59802, skip 1703], branch [skip 383, skip 383, skip 383, skip 479, skip 581,
  skip 387, skip 483, skip 1599, color 0x18be1b290a480, color 0x852213b2c184, color 0x30be1b295a480, skip 1607,
  color 0x2bac0c89bd002, color 0x2bac0a89dc802, skip 1703], branch [skip 383, skip 383, skip 383, skip 479, skip
  581, skip 387, skip 614, skip 1599, color 0x2b89b315a480, skip 677, color 0x2b89b315a480, skip 1607, color
  0x1255a13b29c04, skip 685, color 0x393308423ad86], skip 383, skip 383, skip 383, skip 479, skip 581, skip 387,
  skip 1567, skip 483, skip 1599, branch [skip 407, skip 1363, skip 495, color 0x2cbc0ae1bc802, skip 1518],
  branch [skip 1207, color 0x41389b315a480, skip 503, skip 1461, skip 677], branch [skip 1607, color
  0x1255a13b29c04, skip 1510, skip 685, skip 709], skip 1607, branch [], branch [], branch [], branch [], branch
  []], branch [skip 325, branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, color
  0x3a619b190bc80, color 0x52089e2933c80, color 0xa661b290bc80, color 0x2a089b315bc80, skip 383, skip 383, skip
  383, skip 1567, skip 581, skip 614, skip 483, color 0x2089b34db900, skip 677, color 0x2089b315bc80, color
  0x42609b0cdb900, color 0x42089b315bc80, color 0x22bb52148e281, skip 1703, color 0x32089b295bc80], branch [skip
  7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, color 0x3a089b195bc80, color
  0x52089b295bc80, color 0x2a089b015bc80, color 0x28089b315a480, skip 383, skip 383, skip 383, skip 1567, skip
  581, skip 387, skip 483, skip 1599, skip 677, color 0x42089b015bc80, color 0x42089b34db900, color
  0x42089b315bc80, color 0x153b520489a81, color 0xd3b620489d01, color 0x32089b295bc80], skip 7, skip 7, skip 7,
  skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, branch [skip 333, color 0x1b8883295a480, color 0xb899b195a480,
  color 0x2b889b1902480, skip 383, skip 383, skip 383, skip 1567, skip 387, skip 614, skip 483, color
  0x3be19898b2480, color 0x388a331db900, skip 677, skip 709, color 0x40089b195a480, color 0x43889b1cda100, color
  0x4188a3315b980, skip 717], branch [skip 383, skip 383, skip 383, skip 1567, skip 581, skip 387, skip 614, skip
  483, color 0x3d089e2932480, color 0x2889b34da100, skip 677, skip 709, skip 1607, skip 1820, skip 1915, color
  0x62889b195ba00, skip 1703], branch [skip 383, skip 383, skip 383, skip 1567, skip 581, skip 614, skip 483,
  color 0x3a889b315a480, color 0x2889b34da100, skip 677, skip 709, color 0x42889b34da100, color 0x42889b315a480,
  color 0x182b8cbc5d002, skip 1703], branch [skip 383, skip 383, skip 383, skip 1567, skip 581, skip 387, skip
  483, color 0x38e618a932480, color 0x8e1b2cda100, skip 677, skip 709, skip 1607, color 0x408e1b295a480, color
  0x2da98c8c5b802, skip 1703], branch [skip 383, skip 383, skip 383, skip 1567, skip 581, skip 387, skip 614,
  color 0x3a889b315a480, color 0x1089b2cda100, skip 677, skip 709, color 0x40089b295a480, color 0x41089b2cda100,
  skip 685, color 0x2c089b315a480], skip 383, skip 383, skip 383, skip 1567, skip 581, skip 387, skip 614, skip
  483, branch [skip 399, skip 399, skip 1199, skip 1599, color 0x436318a8da480], branch [skip 407, skip 1367,
  color 0x38089b195ba00, skip 2183, color 0x30089b2cda100], skip 677, skip 709, branch [], branch [], branch [],
  branch [], branch [], branch []], branch [skip 325, branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7,
  skip 7, skip 7, skip 7, skip 7, skip 333, color 0x2d3b1a158e501, color 0x12109b285bc80, skip 383, skip 383,
  skip 383, skip 1567, skip 479, skip 614, skip 483, color 0x2109b34db900, color 0x1a391b30dbc80, color
  0x42108331dbc80, color 0x42109b34db900, color 0xd431a10be501, color 0xd3b1890a6281, skip 1703, skip 717],
  branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 333, color
  0x2a160300dbc80, color 0x2a061b3093c80, skip 383, skip 383, skip 383, skip 1567, skip 479, skip 387, skip 483,
  skip 1599, color 0x1a061b310bc80, color 0x42160300dbc80, color 0x41061b30da100, color 0x42061b3093c80, color
  0x9bb1880a5281, color 0xd18e20339d01, skip 717], branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip
  7, skip 7, skip 7, skip 7, skip 333, color 0x18ab82b403d82, color 0xa961b300a480, skip 383, skip 383, skip 383,
  skip 1567, skip 479, skip 387, skip 614, color 0x60b91b305a480, color 0x38109b34da100, color 0x18818ab463802,
  color 0x28818ab463802, color 0x41891b105a480, skip 685, color 0x28818ab163802, skip 717], skip 7, skip 7, skip
  7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 333, branch [skip 383, skip 383, skip 383, skip
  1567, skip 479, skip 614, skip 483, color 0x62b883315a480, color 0x2908331da100, color 0x1ab903318a480, skip
  709, color 0x42908331da100, color 0x42908334da180, color 0x4108329dba00, skip 1703], branch [skip 383, skip
  383, skip 383, skip 1567, skip 479, skip 387, skip 483, color 0x60be1b295a480, color 0x961b2cda100, color
  0x18be1b290a480, skip 709, skip 1607, color 0x2b81d4b438802, color 0x2d818a8c5b802, skip 1703], branch [skip
  383, skip 383, skip 383, skip 1567, skip 479, skip 387, skip 614, color 0x62b89b3012480, color 0x1109b2c82100,
  color 0x1ab89b3012480, skip 709, color 0x4110832982480, color 0x41109b2c82100, skip 685, color
  0x2910a33183c80], skip 383, skip 383, skip 383, skip 1567, skip 479, skip 387, skip 614, skip 483, branch [skip
  399, skip 399, color 0x3e119b18dba00, skip 1599, skip 717], branch [skip 407, skip 1367, color 0x39011b18dba00,
  skip 2185, skip 717], branch [skip 407, skip 1359, skip 495, color 0x3a90a334db980, skip 717], skip 709, branch
  [], branch [], branch [], branch [], branch [], skip 717], branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip
  7, skip 7, skip 7, skip 7, skip 7, skip 7, branch [skip 383, skip 383, skip 383, skip 1567, skip 479, skip 581,
  skip 1567, skip 483, skip 1599, skip 1812, color 0x5aa0d1b932480, color 0x3ac8d3315ba00, skip 1695, color
  0x42a0d334da100, color 0x42a0d3315a180, color 0x28298a9c5b802, skip 1703], branch [skip 383, skip 383, skip
  383, skip 1567, skip 479, skip 581, skip 387, skip 483, skip 1599, skip 1812, color 0x58a653290a180, color
  0x38ce53295ba00, skip 1695, skip 1607, color 0x40a653295a180, color 0x2d9b8a8c5b802, skip 1703], branch [skip
  383, skip 383, skip 383, skip 1567, skip 479, skip 581, skip 387, skip 622, skip 1599, skip 1812, skip 1907,
  skip 677, skip 1695, skip 1607, color 0x4120d32cda100, skip 685, skip 1703], skip 383, skip 383, skip 383, skip
  1567, skip 479, skip 581, skip 387, skip 1567, skip 483, skip 1599, branch [skip 407, skip 1371, skip 1814,
  skip 1703, skip 1795], branch [skip 407, skip 1363, skip 495, skip 1703, skip 1517], branch [color
  0x3c8d3315ba00, color 0x3920d3315a480, skip 503, skip 1461, skip 677], skip 1695, branch [], branch [], branch
  [], branch [], skip 1703, skip 1795], branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7,
  skip 7, skip 7, skip 7, skip 7, branch [skip 383, skip 383, skip 383, skip 1567, skip 479, skip 581, skip 483,
  color 0x1bc23e2298503, color 0x2bd9880c3d582, color 0x829a138a9c04, skip 1695, skip 1607, color
  0x2b818c8c3d002, color 0x22b0d215b9a81, skip 1703], branch [skip 383, skip 383, skip 383, skip 1567, skip 479,
  skip 581, skip 614, color 0x1bc03e2298503, color 0x63c03d2298583, skip 677, skip 1695, color 0x85342158bd01,
  color 0x3c203e3298203, skip 685, skip 1703], skip 383, skip 383, skip 383, skip 1567, skip 479, skip 581, skip
  1567, skip 483, branch [skip 407, skip 1371, color 0xd135080a3281, skip 1703, color 0xd1352058b601], branch
  [skip 407, skip 1363, skip 495, skip 1703, skip 1517], branch [skip 1211, color 0x62c23e2298503, skip 503, skip
  1461, skip 677], skip 1695, branch [], branch [], branch [], branch [], skip 1703, branch []], branch [skip 7,
  skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, branch [skip
  383, skip 383, skip 383, skip 1567, skip 479, skip 581, skip 387, skip 1599, color 0x63b03d2298583, skip 677,
  skip 1695, color 0xc1b42058bd01, color 0x3b5a382061d03, skip 685, color 0x29062320dbc80], skip 383, skip 383,
  skip 383, skip 1567, skip 479, skip 581, skip 387, skip 483, skip 1599, branch [skip 407, skip 1363, skip 495,
  color 0x3aa623310b980, skip 1517], branch [skip 1211, color 0x620abe4498503, skip 503, skip 1461, skip 677],
  skip 1695, branch [], branch [], branch [], branch [], branch [], branch []], branch [skip 7, skip 7, skip 7,
  skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 383, skip 383,
  skip 383, skip 1567, skip 479, skip 581, skip 387, skip 614, branch [skip 399, skip 399, skip 685, skip 1599,
  color 0x9c342158e501], branch [skip 407, skip 1371, skip 685, skip 2183, color 0xd4352058b601], skip 677,
  branch [skip 1607, skip 2175, color 0x4398ab315a180, skip 685, skip 717], branch [], branch [], branch [], skip
  685, branch [], branch []], skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7,
  skip 7, skip 7, skip 7, skip 7, skip 7, skip 383, skip 383, skip 383, skip 1567, skip 479, skip 581, skip 387,
  skip 1567, skip 483, branch [skip 399, skip 399, skip 1199, skip 1599, branch []], branch [skip 7, skip 1367,
  branch [], branch [], branch []], branch [skip 7, skip 7, skip 495, branch [], skip 1517], branch [skip 7, skip
  7, skip 7, skip 1461, skip 677], branch [skip 7, skip 7, skip 7, skip 7, skip 717], branch [skip 7, skip 7,
  skip 7, skip 7, skip 7], skip 7, skip 7, skip 7, skip 7, skip 7, skip 7]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
private def cert140_322 := need_of_pair_third (140,322) tree140_322 (by
  rw [thirdPool_eq]
  decide +kernel)

private def part140_336_0 (α : Type) (skip color : Nat → α) (branch : List α → α) : α :=
  branch [skip 111, skip 146, branch [color 0x21b0e392c8203, skip 180, color 0x4164da0309d01, skip 48, skip 119,
  color 0x2ab40c0ca3d82, color 0x4154da050e181, color 0x42dc8d345bc82, skip 263, color 0x59b0d3a2c8583, color
  0x3bb21a4329384, color 0x4144da018e501, color 0x5944d880e5181, color 0x39b0e3a2c8583, color 0x21b0e38ac8203,
  color 0x1b0e3a2c8583, skip 383, skip 1567, color 0x64ae2b30d2180, skip 1665, skip 387, skip 483, skip 495,
  color 0x3cd61b30d2280, color 0x1944da0309d01, skip 407, skip 432, skip 503, color 0x2144da0509a81, color
  0xe04da1009d01, color 0x1144da0509e01], branch [skip 180, color 0x5ca9085463d82, skip 48, skip 119, color
  0x32cc0c0ce3d82, color 0x14ad8d5463d82, color 0x44ac8d545bc82, color 0x2cad8d5463d82, skip 263, color
  0x5a34d39298203, color 0x43c19a048e501, color 0x28d61b3152480, color 0x2cd38abc64d82, color 0x1cab883c64d82,
  color 0x24d3d2b8e4d82, skip 383, skip 383, skip 1567, skip 1665, skip 387, skip 483, skip 399, skip 530, color
  0x1bc4d20309e01, skip 407, skip 432, skip 503, color 0x2cad8d5463802, color 0x5a34e39298203, color
  0x13c4d20589e01], branch [skip 180, color 0x14619a030cd01, color 0xac90ab403d82, skip 48, skip 119, color
  0x2ab40c0c83d82, color 0x12cd8ab403d82, color 0x42d48ab403c82, color 0x2bad8cb403d82, skip 263, color
  0x5bb0d39298203, color 0x56419a048e501, color 0x28561b30d2480, color 0x4c619a038cd01, color 0x1ab382bc04d82,
  color 0x44619a058cd01, skip 383, skip 383, skip 1567, color 0x602e2b30d2180, skip 387, skip 483, skip 399, skip
  495, color 0x4c619a030cd01, skip 407, skip 432, skip 503, color 0x1454d2018e281, color 0x984e26009d01, color
  0x14619a058cd01], skip 180, branch [skip 48, skip 119, color 0x28510c8cc3d82, color 0x4154d2030e181, color
  0x44a908545bc82, color 0x11c4da030bd01, skip 263, color 0x4504e21309d01, color 0x5144e20309d01, color
  0x41419a030cd01, color 0x5944d2030e181, color 0x3c31e3a2c8583, color 0x25ce3b298203, skip 383, skip 383, skip
  464, color 0x622e2b30d3980, skip 1665, skip 483, skip 495, skip 530, skip 560, skip 407, skip 432, skip 503,
  color 0x1144d20309a81, skip 1703, color 0x1344d20589e01], branch [skip 48, skip 119, color 0x28c90d54c3d82,
  color 0x4454d2030e181, color 0x40a90d545bc82, color 0x28a90cd463d82, skip 263, color 0x442ce20309d01, color
  0x4544e20309d01, color 0x28a90cd403d82, color 0x5c54d2030e181, color 0x28a90cd463d82, color 0x18a9085463d82,
  skip 383, skip 383, skip 1567, color 0x602e2b30d2180, skip 1665, skip 387, skip 399, skip 530, color
  0x38261b30d3a80, skip 407, skip 432, skip 503, color 0x1454d20309a81, color 0x28a90cd463802, color
  0x1454d20309e01], skip 48, skip 119, branch [color 0x12d58c8cc3d82, color 0x452c8c0c5bc82, color
  0x2d2d8c0c23d82, skip 263, color 0x454162018cd01, color 0x5144d2058e181, color 0x254a8a8cc3d82, color
  0x1acbd054c0d82, skip 383, skip 1567, color 0x4d2e2b30da180, skip 1665, skip 387, skip 483, skip 399, skip 495,
  skip 530, color 0x3364e39298203, color 0x1d41520309e01, skip 407, color 0x2d4d8a8cc3802, color 0x3634e3c298203,
  color 0x5144d20589e01], branch [color 0x5034b99ae0203, color 0x201ce3b298203, color 0x4c53d2058c981, color
  0x1bc4d2058b981, color 0x525456058c981, skip 383, skip 383, skip 1567, color 0x63ae2b30d2180, skip 1665, skip
  387, skip 483, skip 399, skip 495, skip 530, color 0x4dbe1b18d2280, color 0x1c54d20309e01, skip 407, skip 432,
  skip 503, color 0x581ce3c298203, color 0x1454d2058e181], branch [skip 263, color 0x2c548a89dbc82, color
  0x5440620489d01, color 0x5c405080a4981, color 0x1c2c88545bc82, color 0x242c8d545bc82, skip 383, skip 383, skip
  1567, color 0x662c2b30d2180, skip 1665, skip 387, skip 483, skip 399, skip 495, skip 530, color
  0x3e541b18d2280, color 0x1c04d24b01e01, skip 407, skip 432, skip 503, color 0x2c4d8ad44b802, color
  0x1440520589e01], branch [skip 263, color 0x5b4d3a298d83, color 0x32ad8cd423d82, color 0x5a44de050b981, color
  0x3d31e3a2c8583, color 0x5aab8d5424d82, skip 383, skip 1567, color 0x61ae2b00d2180, skip 1665, skip 387, skip
  483, skip 399, skip 495, skip 530, color 0x39d64b00d2280, color 0x1a44de0309d01, skip 432, skip 503, color
  0x5a34e3c298203, color 0x15c4d20589e01], skip 263, branch [color 0x2bd62330d2c80, color 0x3cb1d3a2c8583, color
  0xdb4d3a298583, color 0x4544e20589d01, skip 383, skip 383, color 0x5bd622b0d4180, skip 1665, skip 387, skip
  483, skip 399, skip 495, skip 530, skip 560, skip 564, skip 407, skip 503, color 0x1244e20509a81, color
  0x1644d20589e01], branch [color 0x152e2330dbc80, color 0x4bb1e222c8583, color 0xbb4e22298583, skip 383, skip
  383, skip 1567, skip 1665, skip 387, skip 483, skip 399, skip 495, skip 530, color 0x39561b30d2280, color
  0x1d44e20309d01, skip 407, skip 432, color 0x10c4e50521a81, color 0x1544e20589d01], branch [color
  0x1d5622a8b3c80, color 0x4c419a058cd01, color 0x1aad84d403d82, color 0x54419a058cd01, skip 383, skip 383, skip
  1567, color 0x2d2e2330db980, skip 387, skip 483, skip 399, skip 495, skip 530, color 0x1d62330d3a80, color
  0x4c419a030cd01, skip 407, skip 432, skip 503, color 0x14419a058cd01], branch [skip 383, skip 383, skip 464,
  color 0x62d62b30d2180, skip 1665, skip 387, skip 483, skip 399, skip 495, skip 530, skip 560, skip 564, skip
  407, skip 432, skip 503, color 0x10c4d2058e181, skip 651], branch [skip 383, skip 383, skip 1567, color
  0x65562b28d2180, skip 1665, skip 387, skip 483, skip 399, skip 495, skip 530, skip 1695, skip 1803, skip 407,
  skip 432, skip 503, color 0x61ad5330dba00, skip 1703], branch [skip 383, skip 383, skip 1567, color
  0x20b4e3a298583, skip 1665, skip 483, skip 399, skip 495, skip 530, skip 1695, skip 564, skip 432, skip 503,
  color 0x282b8d545c802, skip 1703], branch [skip 383, skip 383, skip 1567, color 0x61562b28d2180, skip 1665,
  skip 387, skip 399, skip 495, skip 530, color 0x39561b30d2280, color 0x1804525309e01, skip 407, skip 432, color
  0x1554520589a81, color 0xd04625809d01], skip 383, skip 383, skip 1567, branch [skip 387, skip 399, skip 530,
  color 0x362e2b38d2180, skip 407, skip 432, skip 1351, color 0x36562b28d2180], skip 1665, skip 387, skip 483,
  skip 399, skip 495, skip 530, branch [skip 407, skip 432, skip 503, color 0x5314e3c298203, skip 560], branch
  [skip 407, skip 432, skip 503, color 0x11c4d20309a81, skip 564], skip 407, skip 432, skip 503, branch [],
  branch [], branch []]

private def part140_336_1 (α : Type) (skip color : Nat → α) (branch : List α → α) : α :=
  branch [branch [color 0x29c90ab4c3d82, color 0x2d10cb4c3d82, skip 7, skip 7, skip 7, skip 209, color
  0x1ad58cb4c3d82, skip 807, color 0x2ad1d4b4c0d82, color 0x2acc0c54b3d82, color 0x62cd8c3403d82, color
  0x60150d8bc981, color 0x2ad38c3464d82, color 0x1acb8834c5582, color 0x22d38c3464d82, skip 383, skip 1567, skip
  479, skip 1665, skip 387, skip 483, skip 399, color 0x42cc0c34e3d82, color 0x1b61520309e01, skip 407, color
  0x2acc0c0ce3802, skip 503, skip 593, color 0x2acc0c34e3802, color 0x52d38c3464802], branch [skip 799, color
  0x3460508091a01, color 0x1c1052830ca01, skip 7, skip 7, skip 7, skip 217, color 0x2b2c8c1c5bc82, skip 807,
  color 0x2b4c0a89e3c82, color 0x5460620489d01, color 0x418156618ca01, color 0x1c60508091a01, color
  0x2cab8c3464d82, color 0x3b2c881c65482, color 0x1450560589a01, skip 383, skip 1567, color 0x614c2b30d2180, skip
  1665, skip 387, skip 483, skip 399, color 0x44ac0c34e3d82, color 0x1c60520309e01, skip 407, color
  0x2b4c0a8ce3802, skip 503, skip 1745, color 0xc01566009a01, color 0x1460520589e01], branch [skip 799, color
  0x3615a1309d01, color 0x1b14d60309a01, skip 7, skip 7, skip 7, color 0x164d8ab4c3d82, color 0x462c8c345bc82,
  skip 807, color 0x2acc0c09e3d82, color 0x66515a0489d01, color 0x41815a118cd01, color 0x6015a150c981, color
  0x464a8ab4c3d82, color 0x1acb8834c5582, color 0x265bd2b0c4d82, skip 1567, color 0x2acc0c34e3d82, skip 1665,
  skip 387, skip 483, color 0x42cc0c34e3d82, color 0x1b14da0309d01, skip 407, color 0x46094b30ca100, skip 503,
  color 0x1614da0509a81, color 0xe015a1009d01, color 0x1614da0509e01], skip 799, branch [color 0x104e1b30d2480,
  color 0x54391e030ca01, color 0x2c399a0309501, skip 7, skip 7, skip 7, color 0x13ad8c3403d82, color
  0x42cd8ab403c82, color 0x24395e018cd01, skip 807, color 0x53ac0c0983d82, color 0x543962018cd01, color
  0x401989894d01, color 0x4c391a038cd01, color 0x182b8834c5582, color 0x44391a058cd01, skip 383, skip 1567, color
  0x604e2b30d2180, skip 387, skip 483, skip 399, color 0x1c391a030cd01, skip 407, color 0x40091b30d2100, skip
  503, color 0x243952018ca81, color 0x981626009d01, color 0x14399a058cd01], branch [skip 7, skip 7, skip 7, color
  0x2e290c94c3d82, color 0x46290c545bc82, color 0x2e290cd4c3d82, skip 259, color 0x520e2330d3c80, color
  0x124e2330d3c80, color 0x524e2330dbc80, skip 259, color 0x18290cd4c3d82, color 0x262954d0c3d82, skip 383, skip
  1567, color 0x60ce2b310a180, skip 1665, skip 387, skip 483, skip 399, color 0x4d61520309a81, skip 643, skip
  407, color 0x2e490a8cc3802, skip 503, color 0x2ca90c545b802, skip 643, skip 643], branch [skip 7, skip 7, skip
  7, color 0x1a4d53310a580, color 0x932218329404, color 0x2ac90c1c63d82, skip 263, color 0x61a1560309a01, color
  0x31c90ae4c3d82, color 0x4181622309d01, skip 267, color 0x2829081cc3d82, color 0x41d1560309a01, skip 383, skip
  1567, skip 1663, skip 1665, skip 387, skip 483, skip 399, color 0x594a5330d3a00, skip 1695, skip 407, color
  0x420e5330d2100, skip 503, color 0x1184d22309a81, skip 1703, skip 1795], branch [skip 7, skip 7, skip 7, color
  0x2194d2830e181, color 0x40290c5c63c82, color 0x1294da0309d01, skip 263, color 0x2dc90809c3d82, color
  0x5294e20309d01, color 0x428162118cd01, color 0x18152130c981, color 0x3c1ce2a2e0583, color 0x22cbe3298203, skip
  383, skip 1567, skip 1663, skip 1665, skip 483, color 0x4ae1520309a81, skip 1695, skip 407, color
  0x28490a8cc3802, skip 503, color 0x1294d20309a81, skip 1703, color 0x1294d20309e01], skip 7, skip 7, skip 7,
  branch [skip 807, color 0x314d8ae4c3d82, color 0x181cbe22d0583, color 0x81cbe22d0583, color 0x425156058c981,
  skip 383, skip 1567, skip 487, skip 1665, skip 387, skip 483, skip 399, skip 601, color 0x301cbe12d0203, color
  0x42a90c94c3d82, skip 407, skip 634, skip 503, color 0x294d8ae4c3802, color 0x514d8a84c3d82], branch [skip 807,
  skip 807, color 0x342c8c645bc82, color 0x4d1b3d22c8583, color 0xd1b3e22c8583, color 0x51b3e32c8203, skip 383,
  skip 1567, color 0x664c2b30d2180, skip 1665, skip 387, skip 483, skip 399, skip 1753, color 0x621b3e12c8303,
  color 0x1801524b09e01, skip 407, skip 1786, skip 503, color 0x2c2c8c045bc82, color 0x542c8c045bc82], branch
  [skip 807, skip 807, color 0x32ad8c6423d82, color 0x204d89893d01, color 0x4b9a233189404, color 0x3a34be5018a03,
  skip 1567, color 0x61ce2b00d2180, skip 1665, skip 387, skip 483, skip 399, color 0xaad8cb4c3d82, color
  0x321cbe12d0203, color 0x221dbe52c8583, color 0x418e4b00ca100, skip 503, color 0x2e4d8a84c3d82, color
  0x1aad8c84c3d82], skip 807, branch [skip 807, skip 807, skip 807, skip 807, skip 383, color 0x2d0e2330d3980,
  skip 1665, skip 387, skip 483, skip 399, color 0x2acc0a89e3d82, skip 1695, color 0x1e29520309e01, skip 407,
  skip 503, skip 807, skip 807], branch [color 0x154e2328dbc80, color 0x234a8ae4c3d82, color 0x1b2b8864c5582,
  skip 383, skip 1567, skip 1665, skip 387, skip 483, skip 399, color 0x4e51520489a81, color 0x631cba1260583,
  color 0x1d49620309d01, skip 407, color 0x410e2330d3900, color 0x2651520489a81, color 0x10d4e20591d01], branch
  [color 0x1d4e23290bc80, color 0x42ad8c6483d82, color 0x1aab846404d82, color 0x14519a058cd01, skip 383, skip
  1567, color 0x2d4e23310b980, skip 387, skip 483, skip 399, color 0x1c6152018ca81, color 0x4aad8c6403d82, color
  0x42a90c6483d82, skip 407, color 0x450e2330db900, skip 503, color 0x504d8ae4c3802], branch [skip 383, skip
  1567, color 0x39b2213a89c04, skip 1665, skip 387, skip 483, skip 399, color 0x49e1520589a81, skip 651, skip
  651, skip 407, color 0x10acd2058b181, skip 503, color 0x2001521d8ca81, skip 651], branch [skip 383, skip 1567,
  skip 1671, skip 1665, skip 387, skip 483, skip 399, color 0x4ce1520589a81, skip 1695, skip 1803, skip 407, skip
  1820, skip 503, color 0x61cd53290ba00, skip 1703], branch [skip 383, skip 1567, skip 1671, skip 1665, skip 483,
  skip 399, color 0x9ab8834c5582, skip 1695, color 0xc1221b1a8c04, color 0x284b8a8cc5002, skip 503, color
  0x29ad8804c3d82, skip 1703], branch [skip 383, skip 1567, color 0x49062b28d2180, skip 1665, skip 387, skip 399,
  color 0x4c51520589a81, color 0x2a4b8abcc5582, color 0x1c51520309e01, skip 407, color 0x2a4b8a8cc5002, color
  0x2451520589a81, color 0xc51620589d01], skip 383, skip 1567, branch [skip 387, skip 399, skip 479, skip 1663,
  skip 407, color 0x448e29b0d2100, skip 487, skip 1671], skip 1665, skip 387, skip 483, skip 399, branch [skip
  407, color 0x28cc0ab4e3802, skip 503, color 0xc81526009a81, color 0x12e4d20589e01], branch [skip 407, skip
  1695, skip 503, color 0x2c4d8a84c3d82, skip 1407], branch [skip 407, color 0x11acd20309e01, skip 503, color
  0x2c490a84c3d82, skip 1411], skip 407, branch [], skip 503, branch [], branch [], branch []]

private def tree140_336 (α : Type) (skip color : Nat → α) (branch : List α → α) : α :=
  branch [(part140_336_0 α skip color branch), skip 799, branch [skip 111, skip 111, branch [skip 255, skip 7,
  skip 7, skip 111, skip 111, skip 111, skip 111, skip 255, skip 367, skip 367, skip 255, skip 255, skip 255,
  skip 367, skip 383, skip 383, skip 799, color 0x60de2b310a180, skip 1665, skip 387, skip 483, color
  0x4dacc31509a01, color 0x52e1b30d2100, skip 1743, skip 639, color 0xd2cc33909a01, color 0x452e1b30d2100, skip
  1743, skip 1743, skip 639, skip 639], branch [color 0x1d2e1b30d2480, color 0x122cd30309a01, skip 7, skip 7,
  skip 111, skip 111, skip 111, skip 111, skip 263, color 0x622cb50509a01, color 0x422ce3018d201, color
  0x1a2cb60509a01, color 0x5a2cd30389a01, color 0x19838abc14d82, color 0x422cb50509a01, skip 383, skip 383, color
  0x65ae3b30d2180, skip 1665, skip 387, skip 483, skip 1599, skip 1743, color 0x1baca30309d01, skip 1607, color
  0x45ae1b30d2100, skip 1743, skip 1743, skip 1703, color 0x122cb60509a01], branch [skip 371, color
  0x2c619b130ca01, skip 7, skip 7, skip 111, skip 111, skip 111, skip 111, color 0x212e3b318a580, color
  0x64619b2d0ca01, color 0x642cd3518e201, color 0x4299b1d0ca01, color 0x43828ab493d82, color 0x1a838ab015582,
  color 0x42cd3518e201, skip 383, skip 383, skip 1567, skip 1839, skip 387, skip 483, color 0x1c2cb6118d201,
  color 0x38291b30d2100, skip 1875, color 0xc2cb6398d201, color 0x412e1b30d2100, skip 1743, skip 1743, color
  0xc299b600ca01, color 0x52838ab415582], branch [skip 7, skip 7, skip 111, skip 111, skip 111, skip 111, skip
  259, color 0x522e2330d3c80, skip 371, color 0x50ae23210bc80, skip 259, color 0x2a2e3b30d2480, skip 371, skip
  383, skip 383, skip 1567, color 0x60de2b310a180, skip 1665, skip 387, skip 483, color 0xa2e3b30d2480, color
  0x22e3b30d2100, skip 1743, skip 643, color 0x22e38b0d2480, color 0x422e3b30d2100, skip 1743, skip 1743, skip
  643, skip 643], branch [skip 7, skip 7, skip 111, skip 111, skip 111, skip 111, skip 263, color
  0x62b4d61309a01, color 0x61b4d2930e201, color 0x45299b130ca01, color 0x5ade3b30d2480, color 0x5ab4d61309a01,
  color 0x2c4b51509a01, skip 383, skip 383, skip 1567, skip 2143, skip 1665, skip 483, color 0x5ae3b30d2100, skip
  1743, skip 1695, skip 1607, color 0x45ae3b30d2100, skip 1743, skip 1743, skip 1703, color 0x5591080463d82],
  skip 7, skip 7, skip 111, skip 111, skip 111, skip 111, branch [skip 263, skip 263, skip 807, skip 383, skip
  383, skip 807, color 0x625e2b310a180, skip 1665, skip 387, skip 483, color 0xa2e3b310a580, color
  0x22e3b30d2100, skip 1743, skip 647, skip 647, skip 807, skip 807, skip 807, skip 807, skip 647], branch [color
  0xd2e23310bc80, color 0x45028a8993d82, color 0x1a83d2e410d82, color 0x644b52d09a01, skip 383, skip 383, color
  0x5d2e2330d3980, skip 1665, skip 387, skip 483, skip 1599, color 0x52e2330d3900, skip 1743, skip 1695, color
  0x1e34a62b09d01, skip 1607, skip 1743, skip 1743, color 0x1624b62d89d01], branch [color 0x13ae2330d3c80, color
  0x23028ae413d82, color 0x1b038ae415582, skip 383, skip 383, skip 1567, skip 1665, skip 387, skip 483, color
  0x4e2cc31509a01, color 0x12e2330d3900, skip 1743, skip 1871, skip 1875, color 0x120331b5a8404, color
  0x412e3b30d2100, skip 1743, color 0x162cd35589a01], branch [color 0x1d2e23310bc80, color 0x5c2cb2218e501, color
  0x1a858ae013d82, color 0x42cd3518e201, skip 383, skip 383, skip 1567, skip 1839, skip 387, skip 483, color
  0x1c2ce3118d201, color 0x52e2330db900, skip 1743, skip 1871, color 0x4c299a230cd01, color 0xc2cb2218bd01, color
  0x452e2330db900, skip 1743, color 0x14299a258cd01], branch [skip 383, skip 383, skip 1567, color 0x2cb61d8d201,
  skip 1665, skip 387, skip 483, color 0x402cb2150e181, color 0x51acb60509a01, skip 1743, skip 651, skip 651,
  color 0x82cc31d0ba01, color 0x40ae3b310a480, skip 1743, skip 1743, skip 651], branch [skip 383, skip 383, skip
  1567, skip 1671, skip 1665, skip 387, skip 483, skip 1599, color 0x52e3b30d2100, skip 1743, skip 1695, skip
  1803, skip 1607, skip 1820, skip 1743, skip 1743, skip 1703], branch [skip 383, skip 383, skip 1567, skip 2143,
  skip 1665, skip 483, skip 1599, color 0x2ae3b30d2100, skip 1743, skip 1695, color 0x45010a9ce3d82, color
  0x42ae3b30d2100, skip 1743, skip 1743, skip 1703], branch [skip 383, skip 383, skip 1567, skip 1839, skip 1665,
  skip 387, color 0x402cb51509a01, color 0x12e3b30d2100, skip 1743, skip 1871, skip 1875, color 0x82cc35589a01,
  color 0x415e3b28d2100, skip 1743, color 0xc2cd35009a01], skip 383, skip 383, skip 1567, branch [skip 387, skip
  1663, skip 2143, skip 479, skip 1663, skip 1671, skip 2143, skip 487, skip 1671], skip 1665, skip 387, skip
  483, branch [skip 399, skip 399, skip 399, skip 1599, skip 1599], branch [skip 407, skip 503, skip 1743, skip
  1703, color 0x402e3b30d2100], skip 1743, branch [skip 1607, skip 1695, skip 1743, skip 1743, skip 1407], branch
  [skip 1607, color 0x432e3b38d2100, skip 1743, skip 1743, skip 1411], branch [], branch [], skip 1743, skip
  1743, branch [], branch []], (part140_336_1 α skip color branch), branch [skip 799, branch [skip 341, color
  0x2b90cd433d82, skip 7, skip 7, skip 7, skip 7, skip 209, color 0x1abd8cd433d82, skip 807, skip 807, color
  0x362d8cd403d82, color 0x3ba0e19248503, color 0x42ba8cd4b3d82, color 0x1d2b883c35582, color 0x252b8cbc35582,
  skip 383, skip 383, skip 1567, skip 689, skip 387, skip 483, skip 399, skip 626, skip 725, skip 407, color
  0x45091b30da100, skip 503, skip 593, color 0x5a38be1298203, color 0x552b8cbc35002], branch [skip 7, skip 7,
  skip 7, skip 7, skip 209, color 0x39b4da2309d01, skip 263, skip 799, color 0x51b3e26309d01, skip 341, skip 267,
  skip 799, skip 341, skip 383, skip 383, skip 799, skip 479, skip 1665, skip 387, skip 483, skip 399, skip 626,
  skip 495, skip 799, skip 407, color 0x42515330da100, skip 503, skip 593, skip 799, skip 799], branch [skip 7,
  skip 7, skip 7, skip 7, skip 209, color 0x21b4de130bd01, skip 263, skip 807, color 0x5534e21309d01, color
  0x45319a130cd01, color 0x1b4d2130e181, color 0x4c38be2298583, color 0x238be3298203, skip 383, skip 383, skip
  1567, skip 479, skip 1665, skip 483, skip 626, skip 495, skip 1695, skip 407, color 0x114324b8a9e04, skip 503,
  skip 593, skip 1703, color 0x1634d25b09e01], branch [skip 7, skip 7, skip 7, skip 7, skip 209, color
  0x18a90cb463d82, skip 807, skip 807, color 0x5434e26309d01, color 0x4434e26309d01, color 0x434d25b0e181, color
  0x28a90cb463d82, color 0x18290cb463d82, skip 383, skip 383, skip 1567, skip 479, skip 689, skip 387, skip 399,
  skip 626, skip 721, skip 407, color 0x28a90cb463802, skip 503, skip 593, color 0xc34e26009d01, color
  0x1434d25b09e01], skip 7, skip 7, skip 7, skip 7, skip 209, branch [skip 807, skip 807, color 0x29ad8cb423d82,
  color 0x3e4d8d8a5181, skip 807, color 0x59ab8cb425582, skip 383, skip 1567, skip 479, skip 1665, skip 387, skip
  483, skip 399, skip 626, skip 495, color 0x3260e38a98203, color 0x41a90cb4dbd02, color 0x41d14b30da100, skip
  503, color 0xa5cdbe009d01, color 0x51ab8cb45d002], skip 807, skip 807, branch [color 0x1556232893c80, skip 807,
  color 0xa3cbe3298203, skip 383, skip 383, skip 1567, skip 689, skip 387, skip 483, skip 399, skip 626, skip
  495, skip 721, color 0x1d34e26309d01, skip 407, color 0x41512330db900, skip 593, color 0x52ab8c8435582], branch
  [color 0x1b962328d3c80, skip 807, color 0x1e2d84b403d82, color 0x262d8cb403d82, skip 383, skip 383, skip 1567,
  skip 479, skip 387, skip 483, skip 399, skip 626, skip 495, skip 721, skip 725, skip 407, color
  0x43d12330db900, skip 503, color 0x14619a5e0cd01], branch [skip 383, skip 383, skip 1567, skip 479, skip 689,
  skip 387, skip 483, skip 399, skip 626, skip 495, skip 651, skip 651, skip 407, color 0x3a38b9c2c8503, skip
  503, skip 593, skip 651], branch [skip 383, skip 383, skip 807, skip 479, skip 1665, skip 387, skip 483, skip
  399, skip 626, skip 495, skip 1695, skip 1803, skip 407, skip 807, skip 503, skip 593, skip 807], branch [skip
  383, skip 383, skip 1567, skip 479, skip 1665, skip 483, skip 399, skip 626, skip 495, skip 1695, color
  0x5960e38a98203, color 0x3a38be0a98203, skip 503, skip 593, skip 1703], branch [skip 383, skip 383, skip 1567,
  skip 479, skip 689, skip 387, skip 399, skip 626, skip 495, color 0x3060e39298203, skip 725, skip 407, color
  0x3838be3298203, skip 593, color 0xc64e25809d01], skip 383, skip 383, skip 1567, skip 479, skip 1665, skip 387,
  skip 483, skip 399, skip 626, skip 495, branch [skip 407, skip 1695, skip 503, skip 593, skip 721], branch
  [skip 407, color 0x65e0e3c298203, skip 503, skip 593, skip 725], skip 407, branch [], skip 503, skip 593,
  branch [], branch []], branch [skip 799, skip 799, branch [skip 373, color 0x2bc4d61301a01, skip 7, skip 7,
  skip 7, skip 7, skip 7, color 0x2ab58c9c63d82, skip 807, skip 807, color 0x63c19a2486501, color 0x3c4d09886201,
  skip 807, color 0x1ab3883c65482, color 0x43c4d65581a01, skip 383, skip 383, skip 1567, skip 1665, skip 387,
  skip 483, color 0x4be4c61501a01, color 0x4bc0560489a01, skip 1877, color 0x2230bc8a98583, color
  0x18bacb0459605, skip 1745, skip 1745, color 0xbc4d66009a01, color 0x52b38cbc65002], branch [skip 7, skip 7,
  skip 7, skip 7, skip 7, color 0x233c838298a03, skip 259, skip 799, color 0x12142330d3c80, skip 373, skip 259,
  skip 799, skip 373, skip 383, skip 383, skip 799, color 0x62142b30d2180, skip 1665, skip 387, skip 483, color
  0x4b64c09081a01, color 0x3540560309a01, skip 1745, skip 643, color 0x2320bc8a98503, color 0x1132a48311c04, skip
  1745, skip 1745, skip 643, skip 643], branch [skip 7, skip 7, skip 7, skip 7, skip 7, color 0x21c4d61303a01,
  skip 263, skip 807, color 0x5544e21301d01, color 0x65419e1304a01, color 0x1c4d09086181, skip 807, color
  0x4144d65301a01, skip 383, skip 383, skip 1567, skip 1663, skip 1665, skip 483, color 0x3140560309a01, skip
  1745, skip 1695, skip 1607, color 0x28310a8c4b802, skip 1745, skip 1745, skip 1703, color 0x55b108044bd82],
  branch [skip 7, skip 7, skip 7, skip 7, skip 7, color 0x28b10c9c63d82, skip 807, skip 807, color
  0x4544d66301a01, color 0x441cd66301a01, color 0x464d09886201, skip 807, color 0x38b1081c65482, skip 383, skip
  383, skip 1567, skip 2143, skip 1665, skip 387, color 0x4c64c61301a01, color 0x3460560309a01, skip 1873, color
  0x30b10a9c4b802, color 0x28b10a8463c82, skip 1745, skip 1745, color 0x28b10ae44b802, color 0x50b10a8463c82],
  skip 7, skip 7, skip 7, skip 7, skip 7, branch [skip 807, skip 807, color 0x36358a9c23c82, skip 807, skip 807,
  color 0x4244d65581a01, skip 383, skip 1567, skip 487, skip 1665, skip 387, skip 483, skip 399, skip 1778, skip
  495, color 0x5244de3809a01, color 0x5a63060298a03, color 0x41d94b30c2100, skip 503, color 0xa44d66009a01, color
  0x10c4da2501e01], skip 807, skip 807, branch [skip 807, skip 807, color 0x3a34860298a03, skip 383, skip 383,
  skip 1567, skip 1665, skip 387, skip 483, color 0x4e64c51501a01, color 0x1592330c3900, skip 1745, skip 1873,
  color 0x1e44d25301e01, color 0x40c4e56501a01, color 0x41592330c3900, skip 1745, color 0x10c6655481a01], branch
  [skip 807, skip 807, color 0x3ab5829c05482, color 0x46419d5584a01, skip 383, skip 383, skip 1567, skip 1351,
  skip 387, skip 483, color 0x4e1cc61185201, color 0x5592330c3900, skip 1745, skip 1873, skip 1877, color
  0x409cd66183a01, color 0x45592330c3900, skip 1745, color 0x10c19a2584d01], branch [skip 383, skip 383, skip
  807, color 0x5844d09886201, skip 1665, skip 387, skip 483, color 0x2064c09085181, color 0x5044d09883201, skip
  1745, skip 651, skip 651, skip 807, skip 807, skip 807, skip 807, skip 651], skip 807, branch [skip 383, skip
  383, skip 1567, skip 1671, skip 1665, skip 483, skip 1599, color 0x1a30be0a98203, skip 1745, skip 1695, color
  0x5930be0a98203, color 0x2833ca9c48802, skip 1745, skip 1745, skip 1703], branch [skip 383, skip 383, skip
  1567, skip 2143, skip 1665, skip 387, color 0x4c64c51501a01, color 0x1c44d65583201, skip 1745, skip 2289, skip
  1877, color 0xc64c55581a01, color 0x2a338a8c4d002, skip 1745, color 0x844d25589801], skip 383, skip 383, skip
  1567, branch [skip 387, skip 479, skip 1663, skip 1343, skip 487, skip 1671, skip 487, skip 1351], skip 1665,
  skip 387, skip 483, branch [skip 399, skip 399, skip 399, skip 1599, skip 1599], branch [skip 407, skip 503,
  skip 1745, skip 1703, color 0x14c0560589a01], skip 1745, branch [skip 1607, skip 1695, skip 1745, skip 1745,
  skip 1407], branch [skip 1607, color 0x29b10a8c4b802, skip 1745, skip 1745, skip 1411], branch [], branch [],
  skip 1745, skip 1745, branch [], branch []], branch [skip 799, skip 799, branch [skip 799, skip 799, skip 7,
  skip 7, skip 7, skip 7, skip 7, skip 7, skip 807, skip 807, color 0x439cda118e501, skip 807, skip 807, color
  0x1ae3883c35582, color 0x22e38cbc35582, skip 383, skip 1567, skip 1665, skip 387, skip 483, color
  0x6491b30d2100, color 0x1bb4da1309d01, skip 407, color 0x46491b30d2100, skip 503, color 0x23e4da1509a81, color
  0xbe4da1009d01, color 0x52e38cbc35002], skip 799, skip 799, branch [skip 7, skip 7, skip 7, skip 7, skip 7,
  skip 7, skip 807, skip 807, color 0x5434da1309d01, color 0x441cda118e501, skip 807, skip 807, color
  0x18a9083463d82, skip 383, skip 1567, skip 479, skip 1665, skip 387, color 0x38614b30d2100, color
  0x10c10ab463d82, skip 407, color 0x2da90c8c62002, skip 503, color 0x2434d21309a81, color 0xc34da1009d01, color
  0x50a90cb463802], skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 807, skip 807, branch [skip 807, skip
  807, skip 807, skip 383, skip 1567, skip 1665, skip 387, skip 483, color 0x1492330d3900, skip 495, color
  0x4d64da1009d01, color 0x1d34da1309d01, skip 407, color 0x41614b30d2100, color 0x2664da1509a81, color
  0x15165a6489d01], branch [skip 807, skip 807, skip 807, color 0x41cda118e501, skip 383, skip 1567, skip 479,
  skip 387, skip 483, color 0x5492330db900, skip 495, color 0x1c61da100cd01, color 0x1c34da1309d01, skip 407,
  color 0x45492330db900, skip 503, color 0x641cda118e501], skip 807, skip 807, branch [skip 383, skip 807, skip
  479, skip 1665, skip 483, color 0x2e14b30d2100, skip 495, skip 1695, color 0x1db4d21309e01, skip 807, skip 503,
  skip 807, skip 807], branch [skip 383, skip 1567, skip 479, skip 1665, skip 387, color 0x2e14b30d2100, skip
  495, color 0x6020ae1318203, color 0x1834da1309d01, skip 407, color 0x42e14b30d2100, color 0x2064da1509a81,
  color 0xc64da1009d01], skip 383, skip 1567, skip 479, skip 1665, skip 387, skip 483, branch [skip 407, skip
  503, color 0x2194da050b281, skip 1703, color 0x30614b28d2100], skip 495, branch [skip 407, skip 1695, skip 503,
  color 0x2564da1009a81, skip 1407], branch [skip 407, color 0x43614b38d2100, skip 503, color 0x21b4d21309a81,
  skip 1411], skip 407, branch [], skip 503, branch [], branch [], branch []], skip 799, skip 799, branch [skip
  799, skip 799, skip 799, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, branch [skip
  799, skip 799, skip 799, color 0x228dd2e403d82, skip 383, skip 383, skip 1567, skip 387, skip 483, color
  0x44399a148e501, color 0x50e2331db900, color 0x4c399a650ca81, color 0x2244ba5118583, color 0x5424bc9298203,
  color 0x4508a331db900, color 0x451e2330db980, color 0x52838abc5d002], skip 799, skip 799, skip 799, skip 799,
  skip 383, skip 383, skip 799, skip 1665, skip 387, skip 483, branch [skip 399, skip 399, skip 399, skip 799,
  skip 799], branch [skip 407, skip 503, color 0x2cad8c8463d82, skip 799, skip 799], branch [skip 407, color
  0x41089b3153a00, skip 503, color 0xabce26009d01, color 0x430e1b2953a00], skip 799, branch [], branch [], branch
  [], branch [], skip 799, skip 799], branch [skip 799, skip 799, skip 799, branch [skip 7, skip 7, skip 7, skip
  7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 799, skip 799, skip 799, skip 383, skip 383, skip 799,
  skip 479, skip 387, color 0x1c34c2118e501, color 0x961b3052100, color 0xc34c2398e501, color 0x40961b3052100,
  color 0x28810cb463802, color 0x28810ab45b802, skip 799, skip 799], skip 7, skip 7, skip 7, skip 7, skip 7, skip
  7, skip 7, skip 7, skip 7, skip 7, skip 807, skip 807, skip 807, branch [skip 383, skip 383, skip 807, skip
  479, skip 387, color 0x48419a158e501, color 0x1161b2852100, color 0x3a2b8ab405582, color 0x1844d25309e01, skip
  807, skip 807, skip 807, skip 807], skip 383, skip 383, skip 1567, skip 479, skip 387, skip 483, branch [skip
  399, skip 399, skip 399, skip 1599, skip 1599], branch [skip 407, skip 503, color 0x11c4d2018b281, skip 1703,
  color 0x33811b28d2100], branch [skip 407, skip 495, skip 495, color 0x3a962330d3980, color 0x52838bb465002],
  branch [skip 1607, color 0x43161b38d2100, color 0x54010ab4bd002, color 0x2c010ab4db802, skip 1411], branch [],
  branch [], branch [], branch [], branch [], branch []], skip 799, skip 799, skip 799, skip 799, skip 7, skip 7,
  skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip
  383, skip 383, skip 799, branch [skip 387, skip 479, skip 479, skip 479, skip 479, skip 7, skip 7, skip 7, skip
  7], skip 1665, skip 387, skip 483, branch [skip 399, skip 399, skip 399, skip 799, skip 799], branch [skip 7,
  skip 503, branch [], skip 799, skip 799], branch [skip 7, skip 7, skip 495, branch [], branch []], branch [skip
  7, skip 7, skip 7, skip 807, branch []], skip 799, skip 799, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
private def cert140_336 := need_of_pair_third (140,336) tree140_336 (by
  rw [thirdPool_eq]
  decide +kernel)

private def part140_530_0 (α : Type) (skip color : Nat → α) (branch : List α → α) : α :=
  branch [branch [skip 180, skip 48, skip 119, color 0x53e2da0489501, color 0x43e05a148d181, color
  0x32db0cd4e3d82, color 0x2adb0c8cb3d82, skip 263, color 0x2d2b0c89b3d82, color 0x43dc1a048e501, color
  0x5be05a148d181, color 0x2cbb0ad3b4d82, color 0x1abb0853b4d82, color 0x3e2da1489d01, color 0x24e352b8b4d82,
  color 0x5b945a048e501, skip 383, skip 383, skip 1567, color 0xca9d5133a00, skip 1567, skip 1567, color
  0xe2cd5132180, color 0x354a9b310ba00, color 0x4bb45a030e501, skip 407, skip 432, skip 503, color
  0x23e45a048d281, color 0x2e2b0cd4b3802, color 0x552b0cbcb5002], skip 180, branch [skip 48, skip 119, color
  0x5432da0309501, color 0x44365a030d181, color 0x44305a1306501, color 0x4032da130cd01, skip 263, color
  0x4032de130a501, color 0x45345a030e501, color 0x44301a130e501, color 0x58345a130d181, color 0x4c305a130e501,
  color 0x1cad5030e3d82, color 0x4032da1309d01, color 0x5c305a130e501, skip 383, skip 383, skip 1567, color
  0x604a2d5133980, color 0x22ad5133a00, skip 387, skip 1567, color 0x3022cb310ba00, color 0x384a1d5133a80, skip
  407, skip 432, skip 503, color 0x24365a030d281, color 0xc305a100e501, color 0x54ad55b0e3802], skip 48, skip
  119, branch [color 0x32ac8c0ca3d82, color 0x32ab0c0ca3d82, skip 263, color 0x62ab0c0c83d82, color
  0x5d645a0509181, color 0x22ab0c0ca3d82, color 0x1aab080ca3d82, color 0x3aab0c0c23d82, skip 383, skip 1567,
  color 0x5645a0489501, color 0x18645a100d281, skip 1567, skip 1567, color 0x50ac8bb4a4582, color
  0x15645a0509281, skip 495, color 0x42ab0c0ca3d82, color 0x4d345a0309501, skip 407, color 0x25645a0509281, color
  0xd58626009501, color 0x52ab0c0ca3802], branch [color 0x5839d62298583, color 0x54605a148d181, color
  0x4c5d52058e181, color 0x3809ae2498583, color 0x1c5d52058e181, color 0x45852158e181, skip 383, skip 383, skip
  1567, color 0x63caad5132180, color 0x1caad5133a00, skip 1567, skip 1567, color 0x3e2cd5132180, color
  0x31e2cb30dba00, skip 495, skip 562, skip 566, skip 407, skip 432, skip 503, color 0xc605a100d181, color
  0x53ad0cb4db802], branch [skip 263, color 0x2b4b0a89dbc82, color 0x2b5a8cd4a3d82, color 0x5c60589085181, color
  0x40ba1b30a9384, color 0xba24c1a9384, color 0x234b42d0dbc82, skip 383, skip 383, skip 1567, color
  0x664aab3142180, color 0x1caab3143a00, skip 1567, skip 1567, color 0x632cd5142180, color 0x31e2cb30c3a00, skip
  495, color 0x2b4b0ad4dbc02, color 0x4c305a1306501, skip 407, skip 432, skip 503, color 0x2b2b0cd4db802, color
  0x40c224bb29904], branch [skip 263, color 0x2b2d0c8ca3d82, color 0x5c5d5080a4981, color 0x1aba2144b1b84, color
  0x1b3a2340a9384, color 0xadc8ab4a3d82, skip 383, skip 1567, color 0x654aab315a180, color 0x54aab315ba00, skip
  1567, skip 1567, color 0x562cb315a180, color 0x30e54ab0d3a00, skip 495, color 0x36392e2498583, color
  0x4c365a030cd01, skip 407, skip 503, color 0xc605a100cd01, color 0x532d0c8cdb802], skip 263, branch [color
  0x45e62158d181, color 0x1c4224bb29404, color 0x2c5862158bd01, color 0xaad54b1a0d82, color 0x41ba24cb29384, skip
  383, skip 383, color 0x28caa55133980, color 0xcaad5133a00, skip 1567, skip 468, color 0xcaa55133980, color
  0x3262cb30dba00, skip 495, skip 560, skip 564, skip 407, skip 503, color 0xaad0cb1db802, color
  0x2cb665850a305], branch [color 0x5d605a148d181, color 0x22ad0cb4a3d82, color 0x56605a148bd01, color
  0x56605a1489d01, color 0x5d145a048e501, skip 383, skip 383, skip 1567, color 0x54aab315ba00, skip 1567, skip
  1567, color 0x54aa3315b980, color 0x3562cb3093a00, skip 495, color 0x42ad0cb4a3d82, color 0x4d345a030e501, skip
  407, skip 432, color 0x25645a048d281, color 0x56605a148d601], branch [color 0x41c5890a5181, color
  0x4c5c1a058e501, color 0x1e2d04b483d82, color 0x45c621589d01, color 0x545c1a058e501, skip 383, skip 383, skip
  1567, color 0x5c581a100e501, skip 1567, skip 1567, color 0x645c1a050e581, color 0x3262cb30dba00, skip 495,
  color 0x462d0cb483d82, color 0x4c341a030e501, skip 407, skip 432, skip 503, color 0x645c1a058e501], branch
  [skip 383, skip 383, skip 464, color 0x5e05a148d181, color 0x1de05a100d281, skip 387, skip 468, color
  0x362cd5132180, color 0x4b62cd50b3a00, skip 495, skip 560, skip 564, skip 407, skip 432, skip 503, color
  0x59e2cd5133a00, skip 651], branch [skip 383, skip 383, skip 1567, color 0x2ae2cd5132180, color 0x2e2cd5133a00,
  skip 1567, skip 1567, color 0x2e2cd5132180, color 0x32e2cb30dba00, skip 495, skip 1695, skip 1803, skip 407,
  skip 432, skip 503, color 0x61cad3315ba00, skip 1703], branch [skip 383, skip 383, skip 464, color
  0x2ae2cd0132180, color 0x4ae2850133a00, skip 468, color 0x2e2cd0132180, color 0x5ae2cd00b3a00, skip 495, skip
  560, skip 564, skip 432, skip 503, color 0x280cd2b4db802, skip 1703], branch [skip 383, skip 383, skip 464,
  color 0x62ce2d5132180, color 0x2ce2d5133a00, skip 387, color 0x2b64ad15a180, color 0x62b64ad0dba00, skip 495,
  skip 560, skip 564, skip 407, skip 503, color 0x20645a1509a81, skip 1703], branch [skip 383, skip 383, skip
  1567, color 0x62caad5132180, color 0x4ae2ab3013a00, skip 387, skip 1567, color 0x32e2cb3093a00, skip 495, color
  0x30612ba498583, color 0x48305a130e501, skip 407, skip 432, color 0x245c52058e281, color 0x4323e28391b0a],
  branch [skip 383, skip 383, skip 1567, color 0x61caad50b2180, color 0x1caad50b3a00, skip 387, skip 1567, color
  0x1e2cd50b2180, skip 495, color 0x33e12ba498583, color 0x4db05a130e501, skip 407, skip 432, skip 503, color
  0x2bad0cb45b802], skip 383, skip 383, skip 1567, branch [skip 387, skip 479, skip 479, color 0x364aad3932180,
  skip 407, skip 432, color 0x1e4aa9d133a00, color 0x2e4aad5132180], branch [skip 387, skip 1567, skip 483, skip
  495, color 0x3022ad5133a00, skip 407, skip 432, skip 503, color 0x284aad5133a00], skip 1567, skip 1567, branch
  [color 0x4862ad3932180, skip 407, skip 432, color 0x3062cb515a180, color 0xe5862100d581], branch [skip 495,
  color 0x3b4a9b30dba00, skip 407, skip 432, skip 503, color 0x9605a100d281], skip 495, branch [skip 407, skip
  432, skip 503, color 0x25605a100d281, skip 560], branch [skip 407, skip 432, skip 503, color 0x24b45a030d281,
  skip 564], skip 407, skip 432, skip 503, branch [], branch [], branch []]

private def part140_530_1 (α : Type) (skip color : Nat → α) (branch : List α → α) : α :=
  branch [skip 180, branch [skip 48, skip 119, color 0x302c8c0ce3d82, color 0x42bd52030e181, color
  0x42bc4a030e501, color 0x253c5a830bd01, color 0x28548a8ce3d82, skip 263, color 0x453862930a501, color
  0x42bc1a030e501, color 0x5a8a1d5133c80, color 0x5abc4a030e501, color 0x3dacd054e0d82, color 0x204d52b8e4d82,
  color 0x384a8d5463d82, skip 383, skip 383, skip 383, skip 464, color 0x20a9d5133a00, skip 468, color
  0x62bc52030e581, color 0x5a629d50b3a00, skip 530, skip 407, skip 432, skip 503, color 0x22bc52030e281, skip
  1703, color 0x50528cbce5002], branch [skip 48, skip 119, color 0x60a5e39298203, color 0x433d52048e181, color
  0x34b28d545bc82, color 0x233c5e048bd01, color 0x294b0a8c33d82, skip 263, color 0x60a5d39298203, color
  0x433c1a048e501, color 0x29521b30dac80, color 0x42d30abcb5582, color 0x1bab085433d82, color 0x231a4c1a9384,
  color 0x23ab0cd433d82, skip 383, skip 383, skip 383, skip 1567, color 0x2529b310ba00, skip 1567, skip 1567,
  color 0x643d52030e581, skip 399, skip 407, skip 432, skip 503, color 0x133c52048e281, color 0x58a5e39298203,
  color 0x53d48ab463802], skip 48, skip 119, branch [color 0x413ad2048e181, color 0x562163b298203, color
  0x213ade048bd01, skip 263, color 0x413a9a048e501, color 0x13c522c8e181, color 0x5952ca038e501, color
  0x1b2b880be4582, color 0x3b2d0c8cc3d82, skip 383, skip 383, skip 464, color 0xca9d5133a00, skip 1567, skip 468,
  color 0x513ad2048e581, color 0x30ca9b30dba00, skip 399, skip 530, color 0x532c0c8ce3d82, skip 407, color
  0x213c52048e281, color 0x2b528c0ce3802, color 0x52cb8c0be4802], branch [color 0x243ae2048d181, skip 349, color
  0x1bca8853e4d82, color 0x43d522c8e181, color 0x43852548e181, skip 383, skip 383, skip 383, skip 1567, skip 697,
  skip 1567, skip 1567, color 0x6443d2048e181, skip 701, skip 399, skip 530, color 0x544bd2030e181, skip 407,
  skip 432, skip 503, skip 729, skip 733], branch [skip 263, color 0x2dcd0a89e3c82, skip 381, color
  0xba163d298203, color 0x43c4a2d81d01, color 0x4c3c4a058e501, skip 383, skip 383, skip 383, skip 1567, skip
  1849, skip 1567, skip 1567, color 0x643c52048e581, skip 1853, skip 399, skip 530, color 0x4c3c4a030e501, skip
  407, skip 432, skip 503, skip 1881, skip 1885], branch [skip 263, color 0x423ade048bd01, color 0x1b0a9d015a480,
  color 0x3a3c5e048bd01, color 0x23c5e2c89d01, color 0x423c5e048bd01, skip 383, skip 383, skip 1567, color
  0x480a9d1933a00, skip 1567, skip 1567, color 0x18acd0132180, color 0x31d2cb010ba00, skip 399, skip 530, color
  0x4a3c5e030bd01, skip 432, skip 503, color 0xa3c5e048bd01, color 0x1aca8d3d5c802], branch [skip 263, color
  0x1d509aa932480, color 0x2bcd0a8be4d82, color 0x1aab880be4d82, color 0x22cb8a8be4d82, skip 383, skip 383, skip
  464, color 0x5509a9933a00, skip 1567, skip 1567, color 0x643ad2048e581, color 0x35509a98dba00, skip 399, skip
  530, color 0x4c3ad2030ce01, skip 407, skip 503, color 0xc3862280cd01, color 0x52cb8a8bdc802], skip 263, branch
  [color 0x2a509b315ac80, color 0x2b548a89e3d82, color 0x2c3ae2048bd01, color 0xacd0ab9e4d82, color
  0x3ad48a89e3d82, skip 383, skip 383, skip 383, color 0x2289d5132a00, skip 1567, skip 468, color 0x39aa50934180,
  color 0x32509ab10ba00, skip 399, skip 530, skip 564, skip 407, skip 503, color 0x243d52048e281, color
  0x52d48a89e3802], branch [color 0x59bc62048d181, color 0x5c3c1a048e501, color 0x1acb82d384d82, color
  0x43c622c89d01, color 0x543c1a048e501, skip 383, skip 383, skip 383, skip 1567, skip 1567, skip 1567, color
  0x318aa5305b980, color 0x32529b190ba00, skip 399, skip 530, color 0x4c3c1a030e501, skip 407, skip 432, skip
  503, color 0x643c1a048e501], branch [skip 383, skip 383, skip 383, skip 464, color 0x1804521c8e281, skip 651,
  skip 468, skip 747, skip 749, skip 399, skip 530, skip 564, skip 407, skip 432, skip 503, skip 765, skip 651],
  branch [skip 383, skip 383, skip 383, skip 1567, color 0x28a9d5133a00, skip 1567, skip 1567, skip 1899, skip
  1901, skip 399, skip 530, skip 1803, skip 407, skip 432, skip 503, skip 1917, skip 1703], branch [skip 383,
  skip 383, skip 383, skip 464, color 0x628a850133a00, skip 468, color 0x51cad050bcd82, color 0x32d29b00dba00,
  skip 399, skip 530, skip 564, skip 432, skip 503, color 0x284b8ad3dc802, skip 1703], branch [skip 383, skip
  383, skip 383, skip 464, color 0x2a89d5133a00, skip 1567, color 0x643ad20489d81, color 0x32d09ab0dba00, skip
  399, skip 530, skip 564, skip 407, skip 503, color 0x203c525c89a81, skip 1703], branch [skip 383, skip 383,
  skip 383, skip 464, color 0x628a9b3103a00, skip 1567, skip 1567, color 0x32d29b310ba00, skip 399, skip 530,
  color 0x4a0bd2d3e4d82, skip 407, skip 432, color 0x243c52048e281, color 0x2a4d52b8e4802], branch [skip 383,
  skip 383, skip 383, skip 1567, color 0x1d29b310ba00, skip 1567, skip 1567, color 0x613c52048e581, skip 399,
  skip 530, color 0x43ac8d54e3d82, skip 407, skip 432, skip 503, color 0x2be28cd45b802], skip 383, skip 383, skip
  383, skip 1567, branch [skip 387, skip 1567, skip 483, skip 399, skip 2145, skip 407, skip 432, skip 503, color
  0x280a9d5133a00], skip 1567, skip 1567, branch [skip 399, skip 530, skip 407, skip 432, color 0x300a9b511ba00,
  skip 2183], branch [skip 399, skip 407, skip 432, skip 503, color 0x93c62048d281], skip 399, skip 530, branch
  [skip 407, skip 432, skip 503, color 0x24bc52030e281, skip 564], skip 407, skip 432, skip 503, branch [],
  branch [], branch []]

private def part140_530_2 (α : Type) (skip color : Nat → α) (branch : List α → α) : α :=
  branch [skip 180, branch [skip 48, skip 119, color 0x55461a0309501, color 0x1d381a130e501, color
  0x5401a130e501, color 0x255c1e030bd01, color 0x302c8a8c83d82, skip 263, color 0x65401a130ad01, color
  0x55641a030e501, color 0x5a821d5133c80, color 0x4d301a138e501, color 0x5461a130ad01, color 0x5401a130e501,
  color 0x15401a5b0e501, skip 383, skip 383, skip 383, skip 464, color 0x61822d5133980, skip 468, color
  0x65401a130e501, color 0x5a029d50b3a00, skip 495, skip 407, skip 432, skip 503, color 0x25401a130e281, skip
  1703, color 0x53a84b483d02], branch [skip 48, skip 119, color 0x15429a030e501, color 0x441bd2030e181, color
  0x5cad42b083c82, color 0x28ba8cb483d82, color 0x2cbd52b083d82, skip 263, color 0x44629e030a501, color
  0x45641a030e501, color 0x5c1d52030e181, color 0x43b41a058e501, color 0x18ab82b384d82, color 0x40429a5b0e501,
  color 0x38ac8ab403d82, skip 383, skip 383, skip 383, skip 1567, color 0x61922d5033980, skip 387, skip 468,
  color 0x30129b30dba00, skip 399, skip 407, skip 432, skip 503, color 0x241d52030e281, color 0x28848ab163802,
  color 0x50838ab3e4802], skip 48, skip 119, branch [color 0x32ac8c0c83d82, color 0x32ab0c0c83d82, color
  0x22ab0c0c83d82, skip 263, color 0x511c52058e181, color 0x49401a5b8e501, color 0x51461a058ad01, color
  0x3aab0c0c03d82, skip 383, skip 383, skip 464, color 0x1461a048d581, skip 1567, skip 468, color
  0x61451a050e581, color 0x11451a050e281, skip 399, skip 495, color 0x52ab0c0c83d82, skip 407, color
  0x21451a050e281, color 0x2ab0c0c83d82, color 0x52ab0c8b84582], branch [color 0x532c8a8983d82, color
  0x541be2048d181, skip 349, color 0x1bad02b384d82, color 0x1c1bd2058e181, color 0x541bd2058e181, skip 383, skip
  383, skip 383, skip 1567, color 0x6382ad5132180, skip 1567, skip 1567, color 0x61bc1a050e581, skip 701, skip
  399, skip 495, color 0x49c39a030d601, skip 407, skip 432, skip 503, skip 729, skip 733], branch [skip 263,
  color 0x2b3b0a8983c82, color 0x54641a048e501, skip 381, color 0x48401a3d8e501, color 0x5b2b42d380c82, color
  0x25ad42b083c82, skip 383, skip 383, skip 383, skip 1567, color 0x6602ab3142180, skip 1567, skip 1567, color
  0x55ad42b083c82, skip 1853, skip 399, skip 495, color 0x60401a4b0e501, skip 407, skip 432, skip 503, skip 1881,
  skip 1885], branch [skip 263, color 0x562b0a8983d82, color 0x3e5c1a048bd01, color 0x184a9d5132480, color
  0x3dc61a058bd01, color 0x5bab0a8b84d82, color 0x45c61a058bd01, skip 383, skip 383, skip 1567, color
  0x29ca850132180, skip 1567, skip 1567, color 0x3012cd305a180, color 0x30129b18dba00, skip 399, skip 495, color
  0x4a5c1e030bd01, skip 432, skip 503, color 0xa401e600bd01, color 0x1aba8cb483d02], branch [skip 263, color
  0x52b48a8c83d82, color 0x1d029b315a480, color 0x2b2b8a8b84d82, color 0x1b2b828b84d82, color 0x232b8a8b84d82,
  skip 383, skip 383, skip 1567, color 0x6502ab315a180, skip 1567, skip 1567, color 0x532c8a8c83d82, color
  0x30851a98d3a00, skip 399, skip 495, color 0x4c1d52030ce01, skip 407, skip 503, color 0xc1862600cd01, color
  0x52830a8bdc802], skip 263, branch [color 0x41d56658a181, color 0x4e401e5b8a501, color 0x2c1e62058bd01, color
  0x45641e058a501, color 0x12641a058e501, skip 383, skip 383, skip 383, color 0x2882a55133980, skip 1567, skip
  468, color 0x3092a5305b980, color 0x32029b30dba00, skip 399, skip 495, skip 564, skip 407, skip 503, color
  0x26451e050a281, color 0x53ab0a8984d82], branch [color 0x1502a33193c80, color 0x5ce41a038e501, color
  0x53c01a5c8bd01, color 0x51c625c89d01, color 0x15641a048e501, skip 383, skip 383, skip 383, skip 1567, skip
  1567, skip 1567, color 0x502a3315b980, color 0x35029b3093a00, skip 399, skip 495, color 0x4d641a030e501, skip
  407, skip 432, color 0x25641a048d281, color 0x65641a048e501], branch [skip 383, skip 383, skip 383, skip 464,
  color 0x461a1c8d581, skip 651, skip 468, skip 747, skip 749, skip 399, skip 495, skip 564, skip 407, skip 432,
  skip 503, skip 765, skip 651], branch [skip 383, skip 383, skip 383, skip 1567, color 0x6502ab315a180, skip
  1567, skip 1567, skip 1899, skip 1901, skip 399, skip 495, skip 1803, skip 407, skip 432, skip 503, skip 1917,
  skip 1703], branch [skip 383, skip 383, skip 383, skip 464, color 0x39ac82b483d82, skip 468, color
  0x39ac82b083d02, color 0x5a928500b3a00, skip 399, skip 495, skip 564, skip 432, skip 503, color 0x19a855133a00,
  skip 1703], branch [skip 383, skip 383, skip 383, skip 464, color 0x3bacd2b480d82, skip 1567, color
  0x64451a050e581, color 0x60829d5133a00, skip 399, skip 495, skip 564, skip 407, skip 503, color
  0x204552598e281, skip 1703], branch [skip 383, skip 383, skip 383, skip 1567, color 0x6112ad5032180, skip 1567,
  skip 1567, color 0x32829b3093a00, skip 399, skip 495, color 0x48401a5b0e501, skip 407, skip 432, color
  0x24461a058d281, color 0xc401a580e501], branch [skip 383, skip 383, skip 383, skip 1567, color 0x6182ad50b2180,
  skip 1567, skip 1567, color 0x61451a050e581, skip 399, skip 495, color 0x49401a5b0e501, skip 407, skip 432,
  skip 503, color 0x9401a580e501], skip 383, skip 383, skip 383, skip 1567, branch [skip 387, skip 479, skip 479,
  skip 399, skip 2143, skip 407, skip 432, color 0x1e02a9d133a00, color 0x2e02ad5132180], skip 1567, skip 1567,
  branch [skip 399, skip 407, skip 432, color 0x34129b501ba00, color 0xe401a600d581], branch [skip 399, skip 495,
  skip 407, skip 432, skip 503, skip 2185], skip 399, skip 495, branch [skip 407, skip 432, skip 503, skip 1430,
  skip 564], skip 407, skip 432, skip 503, branch [], branch [], branch []]

private def tree140_530 (α : Type) (skip color : Nat → α) (branch : List α → α) : α :=
  branch [skip 111, skip 146, (part140_530_0 α skip color branch), (part140_530_1 α skip color branch),
  (part140_530_2 α skip color branch), skip 180, branch [skip 48, skip 119, branch [color 0x641bab298203, color
  0x5645bab298203, color 0x23d45e0309501, skip 263, color 0x45541a0309501, color 0x2d34520589181, color
  0x4e1dbab298203, color 0x3a850c8cc3d82, skip 383, skip 383, skip 464, color 0x13452048ad81, color
  0x1834525009281, skip 468, color 0x52850c8cbc582, color 0x291452030ae01, skip 495, skip 530, skip 560, skip
  407, color 0x2d028c0cdb802, skip 1703, color 0x513452058ae01], branch [color 0x245062130a981, color
  0x543062148d181, color 0x4c3552058e181, color 0x41d52130a981, color 0x43052158e181, skip 383, skip 383, skip
  383, skip 464, color 0x63a2ad5133980, color 0x1a2ad5133a00, skip 468, color 0x845b99ae0203, skip 701, skip 495,
  skip 530, skip 560, skip 407, skip 432, skip 503, skip 1703, color 0x52850c94db802], branch [skip 263, color
  0x2450621302d01, color 0x54504a1306501, color 0x434509086181, color 0x9224a891b84, color 0x3c5e3b298203, skip
  383, skip 383, skip 383, skip 464, color 0x6622ab3143980, color 0x1a2ab3143a00, skip 468, color
  0x58e21cc8a9384, color 0x252de3a498283, skip 495, skip 530, skip 560, skip 407, skip 432, skip 503, skip 1703,
  color 0x13ade3c498203], branch [skip 263, color 0x62545e030ad01, color 0x52545e030bd01, color 0x5b452158b981,
  color 0x3a505e130bd01, color 0x2a505e1309d01, color 0x2505e130bd01, skip 383, skip 383, skip 464, color
  0x61a2ad0133980, color 0x1a2ad0133a00, skip 468, color 0x1b24a8133980, color 0x59a2cd00b3a00, skip 495, skip
  530, skip 560, skip 432, skip 503, skip 1703, color 0x1a828cd4db802], branch [skip 263, color 0x545062130ad01,
  color 0x2c3552058a981, color 0x1aca2138b1c04, color 0x645e3b298203, skip 383, skip 383, skip 464, color
  0x6522ab315b980, color 0x522ab315ba00, skip 468, color 0x4a850a8d3cd82, color 0x2c1552030ae01, skip 495, skip
  530, skip 560, skip 407, skip 503, skip 1703, color 0x52848a8cdb802], skip 263, branch [color 0x58aa255133c80,
  color 0x2c5062130ad01, color 0x45062130ad01, color 0x125462030ad01, skip 383, skip 383, skip 383, color
  0x58a2ad5133980, color 0xa2ad5133a00, skip 468, color 0xb2a52133980, color 0x2e1452030ae01, skip 495, skip 530,
  skip 560, skip 407, skip 503, color 0x2a5462030ad01, color 0x645062130ad01], branch [color 0x5d2a23315bc80,
  color 0x5d544a030e501, color 0x2d30621489d01, color 0x3a25abb498203, skip 383, skip 383, skip 383, skip 464,
  color 0x522ab315ba00, skip 468, color 0x532a62133980, color 0x153462048d281, skip 495, skip 530, skip 560, skip
  407, skip 432, color 0x253462048d281, color 0x1245abb498203], branch [color 0x1b462158d181, color
  0x4c501a130e501, color 0x4541a130ad01, color 0x4501a130e501, skip 383, skip 383, skip 383, skip 464, color
  0x4541a030e501, skip 468, color 0x64541a030e501, color 0x14341a060d281, skip 495, skip 530, skip 560, skip 407,
  skip 432, skip 503, color 0x64501a130e501], branch [skip 383, skip 383, skip 383, skip 464, color
  0x65a2ad5133980, color 0x5a2ad5133a00, skip 468, color 0x643552058e181, color 0x2d9452030e181, skip 495, skip
  530, skip 560, skip 407, skip 432, skip 503, color 0x20b452058e181, skip 651], branch [skip 383, skip 383, skip
  383, skip 464, color 0x2aa2e55133980, color 0x522ab315ba00, skip 468, skip 1899, skip 1901, skip 495, skip 530,
  skip 560, skip 407, skip 432, skip 503, color 0x61a2d3315ba00, skip 1703], branch [skip 383, skip 383, skip
  383, skip 464, color 0x62e22d5133980, color 0x2a62d5133a00, color 0x641d52030ad81, color 0x12b4520589a81, skip
  495, skip 530, skip 560, skip 407, skip 503, color 0x22b4520589a81, skip 1703], branch [skip 383, skip 383,
  skip 383, skip 464, color 0x62a2ad5133980, color 0x2a2ad5133a00, skip 468, color 0x143452058e281, skip 495,
  skip 530, skip 560, skip 407, skip 432, color 0x243452058e281, skip 1703], branch [skip 383, skip 383, skip
  383, skip 464, color 0x61a2ad50b3980, color 0x1a2ad50b3a00, skip 468, color 0x641452030e581, skip 495, skip
  530, skip 560, skip 407, skip 432, skip 503, skip 1703], skip 383, skip 383, skip 383, skip 464, branch [skip
  468, skip 479, skip 530, skip 407, skip 432, color 0x1e22a9d133a00, color 0x46322d2933980], branch [skip 468,
  skip 483, skip 495, skip 407, skip 432, skip 503, color 0x2822ad5133a00], skip 468, branch [skip 530, skip 560,
  skip 407, skip 432, color 0x2d028cd48b802, skip 1703], branch [skip 495, skip 560, skip 407, skip 432, skip
  503, skip 1703], skip 495, skip 530, skip 560, skip 407, skip 432, skip 503, branch [], skip 1703, branch []],
  branch [skip 48, skip 119, branch [color 0x4142d2030e181, color 0x58cad450e3c82, color 0x2142de030bd01, skip
  263, color 0x41429a030e501, color 0x5104522b0e181, color 0x20caac50e3d82, color 0x1882d450e3d82, color
  0x3a8c8d54c3d82, skip 383, skip 383, skip 464, color 0x48822d5133980, color 0x82ad5133a00, skip 387, skip 468,
  color 0x115452030e281, skip 399, skip 530, color 0x38821d5133a80, skip 407, color 0x215452030e281, color
  0x2d4a8c0963802, color 0x50cd5280e3d82], branch [color 0x2442e2030d181, color 0x644552030e181, skip 349, color
  0x1b84d290e3d82, color 0x1c05522b0e181, skip 383, skip 383, skip 383, skip 1567, color 0x63822d5133980, skip
  697, skip 387, skip 468, skip 701, skip 399, skip 530, color 0x3b821d1933a80, skip 407, skip 432, skip 503,
  skip 729, skip 733], branch [skip 263, color 0x2dcd0a89e3c82, color 0x64544a030e501, skip 381, color
  0x1dcac050e3c82, color 0x63b3e5299203, skip 383, skip 383, skip 383, skip 1567, color 0x6602ab3142180, skip
  1849, skip 387, skip 468, skip 1853, skip 399, skip 530, color 0x3e021b1943a80, skip 407, skip 432, skip 503,
  skip 1881, skip 1885], branch [skip 263, color 0x4242de030bd01, color 0x42545e030bd01, color 0x5a4556030b981,
  color 0x3a405e5b0bd01, color 0x4202de5b09d01, skip 383, skip 383, skip 1567, color 0x61824ad130180, color
  0x4802ad5133a00, skip 387, skip 468, color 0x3182cb3108200, skip 399, skip 530, color 0x39824d5130280, skip
  432, skip 503, color 0x2e0a8cd15b802, color 0x1a8a8cd4db802], branch [skip 263, color 0x5442e2030cd01, color
  0x5c05522b0c981, color 0x2bcac550e4d82, color 0x1a84d2d0e3d82, skip 383, skip 383, skip 464, color
  0x65022d0933980, color 0x502ad0933a00, skip 387, skip 468, color 0x12c552030ca81, skip 399, skip 530, color
  0x3d009d1932280, skip 407, skip 503, color 0xc4062280cd01, color 0x52cd5280e3d82], skip 263, branch [color
  0x2580a2a933c80, color 0x2d4a8d09e3d82, color 0x2c42e2030bd01, color 0x3acd0a89e3d82, skip 383, skip 383, skip
  383, color 0x588222d133980, color 0x202ad0933a00, skip 387, skip 468, color 0x144552030e281, skip 399, skip
  530, skip 560, skip 407, skip 503, color 0x244556030a281, color 0x52cd0a89e3802], branch [color
  0x2d0223315ac80, color 0x5c544a030e501, color 0x542c62030bd01, color 0x5404622b09d01, color 0x3a8a8cd463d82,
  skip 383, skip 383, skip 383, skip 464, color 0x502ab315ba00, skip 387, skip 468, color 0x145462030d281, skip
  399, skip 530, color 0x39022551b3a80, skip 407, skip 432, color 0x245462030d281, color 0x534d5280e3d82], branch
  [color 0x59c552030e181, color 0x4c401a5b0e501, color 0x1aca855083d82, color 0x442e25b09d01, skip 383, skip 383,
  skip 383, skip 1567, color 0x4451a030e581, skip 387, skip 468, color 0x14451a030e281, skip 399, skip 530, color
  0x3982255133a80, skip 407, skip 432, skip 503, color 0x64401a5b0e501], branch [skip 383, skip 383, skip 383,
  skip 464, color 0x62822d5133980, color 0x2822d5133c80, skip 387, skip 468, skip 749, skip 399, skip 530, skip
  560, skip 407, skip 432, skip 503, skip 765, skip 651], branch [skip 383, skip 383, skip 383, skip 1567, color
  0x65022d2933980, color 0x502ab315ba00, skip 387, skip 468, skip 1901, skip 399, skip 530, skip 1695, skip 407,
  skip 432, skip 503, skip 1917, skip 1703], branch [skip 383, skip 383, skip 383, skip 464, color
  0x602a2d5133980, color 0x98a84d103d82, skip 468, color 0x9828cd463d82, skip 399, skip 530, skip 560, skip 432,
  skip 503, color 0x2984d2d0db802, skip 1703], branch [skip 383, skip 383, skip 383, skip 464, color
  0x62822d0933980, color 0x280ad5133a00, skip 387, color 0x1405525b09a81, skip 399, skip 530, skip 560, skip 407,
  skip 503, color 0x2405525b09a81, skip 1703], branch [skip 383, skip 383, skip 383, skip 1567, color
  0x61822d28b3980, color 0x182ad50b3a00, skip 387, skip 468, skip 399, skip 530, color 0x39821d50b3a80, skip 407,
  skip 432, skip 503, color 0x2b8a8cd15b802], skip 383, skip 383, skip 383, skip 1567, branch [skip 387, skip
  468, skip 479, skip 399, skip 530, skip 407, skip 432, color 0x1e02a9d133a00, color 0x36022d2933980], branch
  [skip 387, skip 468, skip 399, skip 407, skip 432, skip 503, color 0x2802ad5133a00], skip 387, skip 468, branch
  [skip 399, color 0x3b029b310ba00, skip 407, skip 432, skip 503, color 0x94552030e281], skip 399, skip 530,
  branch [skip 407, skip 432, skip 503, color 0x2c0a8cd15b802, skip 560], skip 407, skip 432, skip 503, branch
  [], branch [], branch []], branch [skip 48, skip 119, branch [color 0x609e3b298203, color 0x344b0a8c5bc82,
  color 0x5625e38a98203, skip 263, color 0x22c21ccb09384, color 0x513452058e181, color 0x22ab0c8cc3d82, color
  0x263de38a98203, skip 383, skip 383, skip 464, color 0x13452048e581, color 0x193052500e281, skip 387, skip 468,
  color 0x516452030e581, skip 399, skip 495, color 0x360de39298203, skip 407, color 0x560de3b298203, color
  0x5e0de3b298203, color 0x160de3b298203], branch [color 0x6009d3da98203, color 0x563462048d181, skip 349, color
  0x2039e38a98203, color 0x1c3552058e181, color 0x543552058e181, skip 383, skip 383, skip 383, skip 1567, color
  0x63922d50b3980, skip 697, skip 387, skip 1567, color 0x825b99ae0203, skip 399, skip 495, skip 562, skip 407,
  skip 432, skip 503, skip 729, skip 733], branch [skip 263, color 0x2b4b0a89dbc82, color 0x2c4a8d5433c82, skip
  381, color 0x1c4a88345bc82, color 0x5b4b0a8c5bc82, color 0x244d52b0dbc82, skip 383, skip 383, skip 383, skip
  1567, color 0x6612ab30c2180, skip 1849, skip 387, skip 1567, color 0x544d52b0dbc82, skip 399, skip 495, color
  0x3e121b18c3a80, skip 407, skip 432, skip 503, skip 1881, skip 1885], branch [skip 263, color 0x5a5d38a99203,
  color 0x56345a048bd01, color 0x5a345e050b981, color 0x3a5c5e030bd01, color 0xd3b63a298583, color
  0x425c5e030bd01, skip 383, skip 383, skip 1567, color 0x61924a80b3980, color 0x192ad00b3a00, skip 387, skip
  1567, color 0x1924a80b3980, skip 399, skip 495, color 0x39924d00b3a80, skip 432, skip 503, color
  0xa305e600bd01, color 0x10dc5a0363d01], branch [skip 263, color 0x52930a8c33d82, color 0x5c355080a4981, color
  0x4aa324c1b1384, color 0x263de38a98203, color 0x60de3b298203, skip 383, skip 383, skip 1567, color
  0x6092ab30d2180, color 0x92ab30d3a00, skip 387, skip 1567, color 0x4a930a8c5bd02, skip 399, skip 495, color
  0x38921b18d3a80, skip 407, skip 503, color 0xc3062600cd01, color 0x146552030ce01], skip 263, branch [color
  0x2b922550b2c80, color 0x1c4224bb29404, color 0x2c3662058bd01, color 0x60dd3b298203, skip 383, skip 383, skip
  383, color 0x2b92a520b4180, color 0x212ad50b3a00, skip 387, skip 468, color 0x3922550b2980, skip 399, skip 495,
  skip 560, skip 407, skip 503, color 0x500dd3c299203, color 0x100dd3c299203], branch [color 0x29122550b2c80,
  color 0x22ab0cd433d82, color 0xa25e3b298203, color 0x534625c89d01, skip 383, skip 383, skip 383, skip 464,
  color 0x522ab3093a00, skip 387, skip 1567, color 0x11222d0b3980, skip 399, skip 495, color 0x39121d50b3a80,
  skip 407, skip 432, color 0x153462048d281, color 0x120de3b298203], branch [color 0x1b460d8a5181, color
  0x4c341a058e501, color 0x23c5e38a98203, color 0x41c625b09d01, color 0x6401a5b0e501, skip 383, skip 383, skip
  383, skip 1567, color 0x4341a048e501, skip 387, skip 1567, color 0x66461a030d581, skip 399, skip 495, color
  0x1922550b3a80, skip 407, skip 432, skip 503, color 0x14641a030e501], branch [skip 383, skip 383, skip 383,
  skip 464, color 0x62922d50b3980, color 0x2922d50b3c80, skip 387, skip 468, skip 747, skip 399, skip 495, skip
  560, skip 407, skip 432, skip 503, skip 765, skip 651], branch [skip 383, skip 383, skip 383, skip 1567, color
  0x65122d28b3980, color 0x512ab30dba00, skip 387, skip 1567, skip 1899, skip 399, skip 495, skip 1695, skip 407,
  skip 432, skip 503, skip 1917, skip 1703], branch [skip 383, skip 383, skip 383, skip 464, color
  0x49c22330a9384, color 0x2a3de38c18203, skip 468, color 0x925e38a98203, skip 399, skip 495, skip 560, skip 432,
  skip 503, color 0x5425e38a98203, skip 1703], branch [skip 383, skip 383, skip 383, skip 464, color
  0x62922d50b3980, color 0xa2ad5133a00, skip 387, color 0x5c65520309e01, skip 399, skip 495, skip 560, skip 407,
  skip 503, color 0x184224c9a9384, skip 1703], branch [skip 383, skip 383, skip 383, skip 1567, color
  0x62922d50b3980, color 0x2a2ab3093a00, skip 387, skip 468, skip 399, skip 495, color 0x3a921d50b3a80, skip 407,
  skip 432, color 0x104052530e281, color 0x580de3b298203], skip 383, skip 383, skip 383, skip 1567, branch [skip
  387, skip 468, skip 399, skip 407, skip 432, color 0x1e12a9d0b3a00, color 0x36122d28b3980], branch [skip 387,
  skip 1567, skip 483, skip 399, skip 495, skip 407, skip 432, skip 503, color 0x2812ad50b3a00], skip 387, skip
  1567, branch [skip 399, color 0x4812ad38b2180, skip 407, skip 432, color 0x164552030e281, color
  0xe3062600d581], skip 399, skip 495, branch [skip 407, skip 432, skip 503, skip 1426, skip 560], skip 407, skip
  432, skip 503, branch [], branch [], branch []], skip 48, skip 119, branch [branch [skip 350, color
  0x2b9452058b981, skip 383, skip 383, skip 464, skip 487, color 0x1c1052180e281, skip 1567, skip 468, skip 491,
  color 0x1dd48a8cc3d02, skip 399, skip 495, skip 530, skip 562, skip 566, skip 407, skip 730, skip 734], branch
  [skip 263, skip 382, color 0x40aa233190b84, skip 383, skip 383, skip 464, color 0x41452048e581, color
  0x181052500e281, skip 1567, skip 468, color 0x58aa24cb11b84, color 0x4c528c0c5bd02, skip 399, skip 495, skip
  530, color 0x336163a298583, color 0x4dc50a8d4bc02, skip 407, color 0x212a1ccb09384, color 0x409224bb29904],
  branch [skip 263, color 0x5a145d050b981, color 0x22c28c8ca3d82, skip 383, skip 464, color 0x2145e048bd01, color
  0x1a105d500ba81, skip 1567, skip 468, color 0x3182cd314a180, color 0x12145d050ba81, skip 399, skip 495, skip
  530, color 0x42d28c0ca3d82, color 0x4a145e030bd01, color 0x2e528c0ca3802, color 0x559452058be01], skip 263,
  branch [color 0x519462058d181, color 0x4c141a058e501, color 0x2c141a058bd01, skip 383, skip 383, skip 464,
  color 0x4141a048e501, skip 1567, skip 468, color 0x54141a060d581, color 0x14141a060d281, skip 399, skip 495,
  skip 530, color 0x2e2c8c0c83d82, color 0x4c141a030e501, skip 407, color 0x64141a058e501], branch [skip 383,
  skip 383, skip 464, color 0x612cad54b2180, color 0x12cad54b3a00, skip 387, skip 468, color 0x651452058e181,
  color 0x151452058e181, skip 399, skip 495, skip 530, skip 560, skip 564, skip 407, skip 766, skip 651], branch
  [skip 383, skip 383, skip 464, skip 1671, skip 1673, skip 1567, skip 468, color 0x2a528c8cbc502, color
  0x149452058e281, skip 399, skip 495, skip 530, skip 1695, skip 1803, skip 407, color 0x61c2d3315ba00, skip
  1703], branch [skip 383, skip 383, skip 464, color 0x29452048bd81, color 0x1a9052500ba81, skip 468, color
  0x529452058be01, color 0x129452058ba81, skip 399, skip 495, skip 530, skip 560, skip 564, color
  0x229452058ba81, skip 1703], branch [skip 383, skip 383, skip 464, color 0x15452048e581, color 0x190452500e281,
  skip 387, skip 468, color 0x4bd48a8c5bd02, skip 399, skip 495, skip 530, color 0x2bac0c8cc3d82, color
  0x43d48a8cc3d02, skip 407, color 0x2bd48a8cc3802], skip 383, skip 383, skip 464, branch [skip 387, skip 468,
  skip 479, skip 399, skip 530, color 0x481452030e581, skip 407, skip 1351, skip 2151], branch [skip 387, skip
  468, skip 483, skip 399, skip 495, color 0x499052500e281, skip 407, skip 2153], skip 1567, skip 468, branch
  [skip 399, skip 530, skip 2175, skip 407, skip 1355, skip 2183], branch [skip 399, skip 495, color
  0x326163a118283, skip 407, color 0x91052500e281], skip 399, skip 495, skip 530, branch [skip 407, color
  0x2c528c0cdb802, skip 560], branch [skip 407, color 0x249452030e281, skip 564], skip 407, branch [], branch [],
  branch []], branch [branch [skip 350, color 0x2c2563850a181, color 0x420655d0a181, skip 383, skip 383, skip
  383, skip 487, color 0x9aad5133a00, skip 1567, skip 468, skip 491, color 0x142556060a181, skip 399, skip 495,
  skip 530, skip 560, skip 564, skip 407, skip 503, skip 734], branch [skip 349, color 0xa01e3b298203, color
  0x1d40625c8d181, skip 383, skip 383, skip 383, skip 464, skip 697, skip 1567, skip 468, skip 491, skip 701,
  skip 399, skip 495, skip 530, skip 562, color 0x4e4552030e181, skip 407, skip 432, skip 733], branch [skip 383,
  skip 383, skip 383, skip 1567, color 0x653aab315a180, color 0x1baad5133a00, skip 1567, skip 1567, skip 350,
  skip 350, skip 399, skip 350, skip 350, skip 350, skip 350, skip 407, skip 350, skip 350, skip 350], branch
  [skip 383, skip 383, skip 383, skip 464, skip 487, skip 697, skip 468, skip 491, skip 701, skip 399, skip 495,
  skip 530, skip 560, skip 564, skip 432, skip 503, skip 1703], branch [skip 383, skip 383, skip 383, skip 464,
  skip 487, color 0x19c052580e281, skip 387, skip 491, skip 701, skip 399, skip 495, skip 530, skip 560, skip
  564, skip 407, skip 503, skip 730], branch [skip 383, skip 383, skip 383, skip 464, skip 487, skip 697, skip
  387, skip 468, skip 701, skip 399, skip 495, skip 530, skip 562, skip 566, skip 407, skip 432, skip 729], skip
  383, skip 383, skip 383, skip 1567, branch [skip 387, skip 468, skip 479, skip 399, skip 487, skip 487, skip
  407, skip 432, skip 487], branch [skip 387, skip 468, skip 483, skip 399, skip 495, skip 566, skip 407, skip
  432, skip 503, skip 697], skip 1567, skip 1567, branch [skip 399, skip 491, skip 491, skip 407, skip 432, skip
  491], branch [skip 399, skip 495, skip 562, skip 407, skip 432, skip 503, skip 701], skip 399, skip 495, skip
  530, skip 562, skip 566, skip 407, skip 432, skip 503, branch [], branch []], branch [skip 263, branch [skip
  382, color 0x4a4462058ad01, color 0x134c08525ab06, skip 383, skip 383, skip 383, color 0x58e2ab3142180, color
  0x9aab3143a00, skip 1567, skip 468, color 0xe2a33143980, color 0x4ac48a89dbd02, skip 399, skip 495, skip 530,
  skip 560, skip 564, skip 407, skip 503, color 0x52dc8a89cb802], branch [skip 381, color 0x56444a058bd01, color
  0x544625c81d01, skip 383, skip 383, skip 383, skip 464, skip 1849, skip 1567, skip 468, color 0x562a33143980,
  skip 1853, skip 399, skip 495, skip 530, color 0x34b13a2298583, color 0x4d444a030e501, skip 407, skip 432, skip
  1885], branch [skip 383, skip 383, skip 383, skip 464, color 0x61e2ab311a480, color 0x1e2ab3143a00, skip 651,
  skip 468, color 0x584450d886181, skip 382, skip 399, skip 382, skip 382, skip 382, skip 382, skip 407, skip
  382, skip 382, skip 382], branch [skip 383, skip 383, skip 383, skip 464, color 0x61e2ab3140180, color
  0x1e2ab3140200, skip 468, color 0x598a2330a9384, color 0x14c452058ba81, skip 399, skip 495, skip 530, skip 560,
  skip 564, skip 432, skip 503, skip 1703], branch [skip 383, skip 383, skip 383, skip 464, color
  0x5844525c89801, color 0x61aab3143a00, skip 1567, color 0x93b63a298583, color 0x5d448a8c4bd02, skip 399, skip
  495, skip 530, skip 560, skip 564, skip 407, skip 503, skip 1703], branch [skip 383, skip 383, skip 383, skip
  464, color 0x61e2ab3142180, skip 1849, skip 1567, skip 468, skip 1853, skip 399, skip 495, skip 530, color
  0x2a5ccad0cbc02, color 0x4a5acd50cbc02, skip 407, skip 432, skip 1881], skip 383, skip 383, skip 383, skip
  1567, branch [skip 387, skip 468, skip 479, skip 399, skip 530, color 0x3662ab3942180, skip 407, skip 432, skip
  1885], branch [skip 387, skip 1567, skip 483, skip 399, skip 495, skip 1849, skip 407, skip 432, skip 503, skip
  1849], skip 1567, skip 1567, branch [skip 399, skip 530, color 0x3862ab3142180, skip 407, skip 432, skip 1881],
  branch [skip 399, skip 495, skip 1853, skip 407, skip 432, skip 503, skip 1853], skip 399, skip 495, skip 530,
  branch [skip 407, skip 432, skip 503, skip 560], branch [skip 407, skip 432, skip 503, skip 564], skip 407,
  skip 432, skip 503, branch [], branch []], branch [skip 263, branch [color 0x18b2a5015bc80, color
  0x3a5c62058bd01, color 0x425c62058bd01, skip 383, skip 383, color 0x589aad0132180, color 0x489a850133a00, skip
  1567, skip 468, color 0x9aa50133980, color 0x321acb30d8200, skip 399, skip 495, skip 530, skip 560, skip 564,
  skip 503, color 0x625c62058bd01], branch [color 0x5e205d548b981, color 0x3d5c62048bd01, color 0x5245e5c89d01,
  skip 383, skip 383, skip 464, color 0x4d1a83015ba00, skip 1567, skip 468, color 0x51aa3015b980, color
  0x311acb30d8200, skip 399, skip 495, skip 530, color 0x432a8cd4a3d82, color 0x4d245e030bd01, skip 432, color
  0x655c62048bd01], branch [skip 383, skip 383, skip 464, color 0x61b2ad011a480, color 0x4982ad5133a00, skip 387,
  skip 468, color 0x31acd0132180, color 0x4b1acd00b3a00, skip 399, skip 495, skip 530, skip 560, skip 564, skip
  432, skip 503, skip 651], branch [skip 383, skip 383, skip 1567, skip 1671, skip 1673, skip 1567, skip 1567,
  skip 1899, skip 1901, skip 399, skip 495, skip 530, skip 1695, skip 1803, skip 432, skip 503, skip 1703],
  branch [skip 383, skip 383, skip 464, color 0x245e5c89d01, color 0x18245e5d09a81, skip 387, color
  0x301acd315a180, color 0x609acd0133a00, skip 399, skip 495, skip 530, skip 560, skip 564, skip 503, skip 1703],
  branch [skip 383, skip 383, skip 464, color 0x629aad0132180, color 0x4a9a833103a00, skip 387, skip 468, color
  0x301acb30d8200, skip 399, skip 495, skip 530, color 0x305163a298583, color 0x4c245e030bd01, skip 432, color
  0xc205e580bd01], skip 383, skip 383, skip 1567, branch [skip 387, skip 468, skip 479, skip 399, skip 530, color
  0x361a4ab930180, skip 432, skip 2151], branch [skip 387, skip 1567, skip 483, skip 399, skip 495, color
  0x3482ad5133a00, skip 432, skip 503, skip 2153], skip 1567, skip 1567, branch [skip 399, skip 530, color
  0x381aad0132180, skip 432, color 0x8245e060bd01], branch [skip 399, skip 495, skip 2177, skip 432, skip 503,
  skip 2185], skip 399, skip 495, skip 530, branch [skip 432, skip 503, skip 560], branch [skip 432, skip 503,
  skip 564], skip 432, skip 503, branch [], branch []], branch [skip 263, branch [color 0x5e4050d0a4981, color
  0x4a2a1cbdb1404, color 0x2d40625c8bd01, skip 383, skip 383, skip 464, color 0x522ab315ba00, skip 1567, skip
  468, color 0x564552048e581, color 0x162c52048e281, skip 399, skip 495, skip 530, color 0x636123a298583, color
  0x4e4552030ce01, skip 407, color 0x564552058ce01], branch [skip 383, skip 383, skip 464, color 0x61d2ab311a480,
  color 0x1d2ab315ba00, skip 387, skip 468, color 0x60455098a4d81, color 0x102c521d8ca81, skip 399, skip 495,
  skip 530, skip 560, skip 564, skip 407, skip 503, skip 651], branch [skip 383, skip 383, skip 464, skip 1671,
  skip 1673, skip 1567, skip 468, color 0x2d2d3315a180, color 0x318d52a8d3a00, skip 399, skip 495, skip 530, skip
  1695, skip 1803, skip 407, skip 503, skip 1703], branch [skip 383, skip 383, skip 464, color 0x61d2ad0132180,
  color 0x1d2ad0133a00, skip 468, color 0x39ac880cdbd02, color 0x12c552058ba81, skip 399, skip 495, skip 530,
  skip 560, skip 564, skip 503, skip 1703], branch [skip 383, skip 383, skip 464, color 0x61d2ab315a180, color
  0x2d2ab315ba00, skip 387, skip 468, color 0x142c52058ca81, skip 399, skip 495, skip 530, color 0x306163a298583,
  color 0x484052530ce01, skip 407, color 0xd4062580cd01], skip 383, skip 383, skip 464, branch [skip 387, skip
  468, skip 479, skip 399, skip 530, color 0x3652ad3932180, skip 407, skip 2151], branch [skip 387, skip 468,
  skip 483, skip 399, skip 495, color 0x3052ad3934200, skip 407, skip 503, skip 2153], skip 1567, skip 468,
  branch [skip 399, skip 530, color 0x4852ad3932180, skip 407, color 0x84562050cd81], branch [skip 399, skip 495,
  skip 2177, skip 407, skip 503, skip 2185], skip 399, skip 495, skip 530, branch [skip 407, skip 503, skip 560],
  branch [skip 407, skip 503, skip 564], skip 407, skip 503, branch [], branch []], skip 263, branch [branch
  [skip 383, skip 383, skip 383, color 0x5c552048e181, color 0x1dc062180d281, skip 387, skip 468, color
  0x30aa55133980, color 0x30daa3315bc80, skip 399, skip 495, skip 530, skip 560, skip 564, skip 407, skip 503,
  skip 766], branch [skip 383, skip 383, skip 383, skip 1671, skip 1673, skip 1567, skip 468, skip 1899, skip
  1901, skip 399, skip 495, skip 530, skip 560, skip 564, skip 407, skip 503, color 0x618ad3315ba00], branch
  [skip 383, skip 383, skip 383, color 0x2a8aa50133980, color 0x5a8a850133a00, skip 468, color 0x28aa50133980,
  color 0x12e452058ba81, skip 399, skip 495, skip 530, skip 560, skip 564, skip 503, color 0x22c562050ba81],
  branch [skip 383, skip 383, skip 383, color 0x5a8aa55133980, color 0x590aad5033a00, skip 1567, skip 468, color
  0x146456058a281, skip 399, skip 495, skip 530, skip 560, skip 564, skip 407, color 0x2040655d0a281], branch
  [skip 383, skip 383, skip 383, color 0x298aa55133980, color 0x1a2ad50b3a00, skip 1567, skip 468, color
  0x18aa55133980, skip 399, skip 495, skip 530, skip 560, skip 564, skip 407, skip 503], skip 383, skip 383, skip
  383, branch [skip 387, skip 468, skip 479, skip 399, skip 530, skip 564, skip 407, skip 1351, skip 2151],
  branch [skip 387, skip 468, skip 483, skip 399, skip 495, skip 564, skip 407, skip 503, skip 2153], skip 1567,
  skip 468, branch [skip 399, skip 530, skip 560, skip 407, skip 1355], branch [skip 399, skip 495, skip 560,
  skip 407, skip 503], skip 399, skip 495, skip 530, skip 560, skip 564, skip 407, skip 503, branch [], branch
  []], branch [branch [skip 383, skip 383, skip 383, skip 464, color 0x152ab34dba00, skip 387, skip 468, skip
  747, skip 749, skip 399, skip 495, skip 530, skip 560, skip 564, skip 407, skip 432, skip 765], branch [skip
  383, skip 383, skip 383, skip 464, skip 1673, skip 1567, skip 468, skip 1899, skip 1901, skip 399, skip 495,
  skip 530, skip 1695, skip 1803, skip 407, skip 432, skip 1917], branch [skip 383, skip 383, skip 383, skip 464,
  color 0x62d283015ba00, skip 468, color 0x2d2a3015b980, color 0x1c221b30a9384, skip 399, skip 495, skip 530,
  skip 560, skip 564, skip 432, color 0x28328cd4db802], branch [skip 383, skip 383, skip 383, skip 464, color
  0x1d00525c89a81, skip 387, color 0x6544520489d81, color 0x1064525489a81, skip 399, skip 495, skip 530, skip
  560, skip 564, skip 407, color 0x2064525489a81], branch [skip 383, skip 383, skip 383, skip 464, color
  0x192ad50b3a00, skip 1567, skip 468, color 0x192a550b3980, skip 399, skip 495, skip 530, color 0x63b123a298583,
  color 0x34bc48655aa06, skip 407, skip 432], skip 383, skip 383, skip 383, skip 464, branch [skip 387, skip 468,
  skip 483, skip 399, skip 495, skip 2145, skip 407, skip 432, skip 2153], skip 1567, skip 468, branch [skip 399,
  skip 530, skip 2175, skip 407, skip 432, skip 1355], branch [skip 399, skip 495, skip 2177, skip 407, skip
  432], skip 399, skip 495, skip 530, branch [skip 407, skip 432, skip 1426, skip 560], branch [skip 407, skip
  432, skip 1430], skip 407, skip 432, branch [], branch []], branch [branch [skip 383, skip 383, skip 383, skip
  464, color 0x59c62048d181, skip 387, skip 468, skip 747, skip 749, skip 399, skip 495, skip 530, skip 560, skip
  564, skip 407, skip 432, skip 503], branch [skip 383, skip 383, skip 383, skip 1567, skip 1671, skip 1567, skip
  1567, skip 1899, skip 1901, skip 399, skip 495, skip 530, skip 1695, skip 1803, skip 407, skip 432, skip 503],
  branch [skip 383, skip 383, skip 383, skip 464, color 0x2982a55130180, skip 468, color 0x182a55130180, color
  0x59a28500b3a00, skip 399, skip 495, skip 530, skip 560, skip 564, skip 432, skip 503], branch [skip 383, skip
  383, skip 383, skip 464, color 0x44625c89d01, skip 387, color 0x3d2c8a8c83d02, color 0x1644620509a81, skip 399,
  skip 495, skip 530, skip 560, skip 564, skip 407, skip 503], branch [skip 383, skip 383, skip 383, skip 464,
  color 0x5441a048e501, skip 387, skip 468, color 0x15441a058d281, skip 399, skip 495, skip 530, color
  0x422d52b884d82, color 0x4d441a030e501, skip 407, skip 432], skip 383, skip 383, skip 383, skip 1567, branch
  [skip 387, skip 468, skip 479, skip 399, skip 530, skip 2143, skip 407, skip 432, skip 2151], skip 1567, skip
  1567, branch [skip 399, skip 530, skip 2175, skip 407, skip 432], branch [skip 399, skip 495, skip 2177, skip
  407, skip 432, skip 503], skip 399, skip 495, skip 530, branch [skip 407, skip 432, skip 503, skip 560], branch
  [skip 407, skip 432, skip 503], skip 407, skip 432, skip 503, branch []], branch [skip 383, skip 383, skip 383,
  skip 464, branch [skip 387, skip 468, skip 479, skip 399, skip 530, skip 564, skip 407, skip 432, skip 765],
  branch [skip 387, skip 468, skip 483, skip 399, skip 495, skip 564, skip 407, skip 432, skip 503], skip 387,
  skip 468, branch [skip 399, skip 530, skip 560, skip 407, skip 432, skip 747, skip 651], branch [skip 399, skip
  495, skip 560, skip 407, skip 432, skip 503, skip 651], skip 399, skip 495, skip 530, skip 560, skip 564, skip
  407, skip 432, skip 503, branch [], skip 651], branch [skip 383, skip 383, skip 383, skip 1567, branch [skip
  387, skip 468, skip 479, skip 399, skip 530, skip 1671, skip 407, skip 432, skip 1351], branch [skip 387, skip
  1567, skip 483, skip 399, skip 495, skip 1673, skip 407, skip 432, skip 503], skip 1567, skip 1567, branch
  [skip 399, skip 530, skip 1695, skip 407, skip 432, skip 1355, skip 1703], branch [skip 399, skip 495, skip
  1695, skip 407, skip 432, skip 503, skip 1703], skip 399, skip 495, skip 530, skip 1695, skip 1803, skip 407,
  skip 432, skip 503, branch [], skip 1703], branch [skip 383, skip 383, skip 383, skip 464, branch [skip 468,
  skip 479, skip 399, skip 530, skip 564, skip 432, skip 1351], branch [skip 468, skip 483, skip 399, skip 495,
  skip 564, skip 432, skip 503], skip 468, branch [skip 399, skip 530, skip 560, skip 432, skip 1355, skip 1703],
  branch [skip 399, skip 495, skip 560, skip 432, skip 503, skip 1703], skip 399, skip 495, skip 530, skip 560,
  skip 564, skip 432, skip 503, branch [], skip 1703], branch [skip 383, skip 383, skip 383, skip 464, branch
  [skip 387, skip 479, skip 399, skip 530, skip 564, skip 407, skip 1351], branch [skip 387, skip 483, skip 399,
  skip 495, skip 564, skip 407, skip 503], skip 387, branch [skip 399, skip 530, skip 560, skip 407, skip 1355,
  skip 1703], branch [skip 399, skip 495, skip 560, skip 407, skip 503, skip 1703], skip 399, skip 495, skip 530,
  skip 560, skip 564, skip 407, skip 503, branch [], skip 1703], branch [skip 383, skip 383, skip 383, skip 464,
  branch [skip 387, skip 468, skip 479, skip 399, skip 530, skip 2143, skip 407, skip 432, skip 1351], branch
  [skip 387, skip 468, skip 399, skip 495, skip 2145, skip 407, skip 432], skip 387, skip 468, branch [skip 399,
  skip 495, skip 2177, skip 407, skip 432, skip 2185], skip 399, skip 495, skip 530, branch [skip 407, skip 432,
  skip 1426], branch [skip 407, skip 432, skip 1430, skip 564], skip 407, skip 432, branch [], branch []], branch
  [skip 383, skip 383, skip 383, skip 1567, branch [skip 387, skip 468, skip 399, skip 530, skip 2143, skip 407,
  skip 432], branch [skip 387, skip 468, skip 483, skip 399, skip 495, skip 2145, skip 407, skip 432, skip 503],
  skip 387, skip 468, branch [skip 399, skip 530, skip 2175, skip 407, skip 432, skip 2183], skip 399, skip 495,
  skip 530, branch [skip 407, skip 432, skip 503], branch [skip 407, skip 432, skip 503, skip 564], skip 407,
  skip 432, skip 503, branch []], skip 383, skip 383, skip 383, skip 1567, branch [skip 387, skip 468, skip 479,
  skip 399, skip 530, branch [skip 407, skip 432, skip 1351], skip 407, skip 432, skip 1351, branch []], branch
  [skip 387, skip 468, skip 483, skip 399, skip 495, branch [skip 407, skip 432, skip 503], skip 407, skip 432,
  skip 503, branch []], skip 1567, skip 1567, branch [skip 399, skip 530, branch [skip 407, skip 432, skip 1355],
  skip 407, skip 432, skip 1355, branch []], branch [skip 399, skip 495, skip 2177, skip 407, skip 432, skip 503,
  branch []], skip 399, skip 495, skip 530, branch [skip 407, skip 432, skip 503, skip 1426, skip 560], branch
  [skip 407, skip 432, skip 503, skip 1430, skip 564], skip 407, skip 432, skip 503, branch [], branch [], branch
  []]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
private def cert140_530 := need_of_pair_third (140,530) tree140_530 (by
  rw [thirdPool_eq]
  decide +kernel)

private def tree140_578 (α : Type) (skip color : Nat → α) (branch : List α → α) : α :=
  branch [skip 799, branch [skip 341, branch [skip 7, skip 7, skip 7, skip 7, skip 209, color 0x253b5a930bd01,
  color 0x282b8c8cb3d82, skip 263, skip 807, color 0x42bb1a130e501, color 0x5a091d2933c80, color 0x5abb4a130e501,
  color 0x3dabd054b0d82, color 0x202bd4d0b3d82, color 0x38528cb463d82, skip 383, skip 383, skip 383, skip 1567,
  skip 689, skip 1567, skip 483, skip 693, skip 626, skip 407, color 0x28528c8cb3802, skip 503, skip 593, skip
  1703, color 0x50528cb4e3802], branch [skip 7, skip 7, skip 7, skip 7, skip 209, color 0x3d3b5a0309d01, color
  0x59528c8cb3d82, skip 263, skip 807, color 0x453b620309d01, color 0x59bb52030e181, color 0x5d3b4a0309d01, color
  0x1cd28833e5582, color 0x24abd4d0b3d82, color 0x5cd28cbc35582, skip 383, skip 383, skip 383, skip 1567, skip
  689, skip 387, skip 483, skip 693, skip 399, skip 407, color 0x1c89cb0559605, skip 503, skip 593, skip 1703,
  color 0x54d38ab3e5002], skip 7, skip 7, skip 7, skip 7, skip 209, branch [skip 807, skip 807, color
  0x1b891d2932480, color 0x29ab8cd4b3d82, color 0x59abd4d3b0d82, color 0x243de5c8bd01, skip 383, skip 383, skip
  1567, skip 689, skip 1567, skip 1567, skip 483, skip 693, skip 399, skip 626, skip 725, color 0x4389cd51b2100,
  skip 503, color 0xa3dde600bd01, color 0x51d28cb4db802], branch [skip 807, color 0x1b891b2952480, color
  0x2bd2c4b3e0d82, color 0x1aabd053b0d82, color 0x22ab8c8cb3d82, skip 383, skip 383, skip 1567, skip 689, skip
  1567, skip 1567, skip 483, skip 693, skip 399, skip 626, skip 725, skip 407, skip 503, color 0x5e23be1298203,
  color 0x52abd4b3d8802], skip 807, skip 807, branch [color 0x1b891d2932480, color 0x4c639a5b8e501, color
  0x1ba80cd033d82, color 0x5ae052d3b0d82, color 0x4539a5c8e501, skip 383, skip 383, skip 383, skip 1567, skip
  1567, skip 1567, skip 483, skip 693, skip 399, skip 626, skip 725, skip 407, color 0x4389a551b3900, skip 503,
  color 0x64639a5c8e501], branch [skip 383, skip 383, skip 383, skip 1567, skip 689, skip 1195, skip 1567, skip
  483, skip 693, skip 399, skip 626, skip 651, skip 407, skip 670, skip 503, skip 593, skip 651], branch [skip
  383, skip 383, skip 383, skip 1567, skip 689, skip 1567, skip 1567, skip 483, skip 693, skip 399, skip 626,
  skip 725, skip 407, skip 1820, skip 503, skip 593, skip 1703], branch [skip 383, skip 383, skip 383, skip 1567,
  skip 689, skip 1567, skip 483, skip 693, skip 399, skip 626, skip 725, color 0x282bd4d3b0802, skip 503, skip
  593, skip 1703], branch [skip 383, skip 383, skip 383, skip 1567, skip 689, skip 1195, skip 483, skip 693, skip
  399, skip 626, skip 725, skip 407, skip 503, skip 593, skip 1703], branch [skip 383, skip 383, skip 383, skip
  1567, skip 689, skip 1567, skip 1567, skip 693, skip 399, skip 626, skip 725, skip 407, color 0x2a528c8cb3802,
  skip 593, skip 2183], branch [skip 383, skip 383, skip 383, skip 1567, skip 689, skip 1567, skip 1567, skip
  483, skip 399, skip 626, skip 725, skip 407, color 0x41d09b28da100, skip 503, skip 2185], skip 383, skip 383,
  skip 383, skip 1567, skip 689, skip 1567, skip 1567, skip 483, skip 693, skip 399, skip 626, skip 725, skip
  407, branch [], skip 503, skip 593, branch [], branch []], branch [skip 7, skip 7, skip 7, skip 7, skip 209,
  skip 341, skip 341, skip 263, skip 799, skip 341, skip 341, skip 267, skip 341, skip 341, skip 341, skip 341,
  skip 383, skip 383, skip 383, skip 799, skip 479, skip 689, skip 799, skip 799, skip 341, skip 341, skip 399,
  skip 626, skip 341, skip 341, skip 341, branch [], skip 341, skip 341, skip 341, skip 341], branch [skip 7,
  skip 7, skip 7, skip 7, skip 209, branch [skip 263, skip 807, color 0x56535a130bd01, color 0x5b65090a3981,
  color 0x3a535e130bd01, color 0x2a1b5e130bd01, color 0x2535e130bd01, skip 383, skip 383, skip 1567, skip 479,
  skip 689, skip 1567, skip 483, skip 693, skip 626, skip 495, skip 721, color 0x29828c8cda002, skip 503, skip
  1703, color 0x51828cb4db802], branch [skip 263, color 0x565362130ad01, color 0x5643be2298583, color
  0x4e43be2298583, color 0x643be3298203, skip 383, skip 383, skip 1567, skip 479, skip 689, skip 1567, skip 483,
  skip 693, skip 626, skip 495, skip 721, skip 407, skip 503, skip 1703, color 0x5382d4b4d8802], skip 263, skip
  807, branch [color 0x5d29262133c80, skip 807, color 0x2d53621309d01, color 0x3a828cd433d82, skip 383, skip 383,
  skip 383, skip 1567, skip 689, skip 1567, skip 483, skip 693, skip 626, skip 495, skip 721, skip 407, color
  0x22828c8cb3802, skip 593, color 0x1243ae3498203], branch [color 0x1ba9252133c80, color 0x4c531a130e501, color
  0x2c53621309d01, color 0x4531a130e501, skip 383, skip 383, skip 383, skip 1567, skip 479, skip 1567, skip 483,
  skip 693, skip 626, skip 495, skip 721, skip 407, color 0x28028c8cdb802, skip 503, color 0x64531a130e501],
  branch [skip 383, skip 383, skip 383, skip 1567, skip 479, skip 689, skip 652, skip 483, skip 693, skip 626,
  skip 495, skip 651, skip 407, skip 668, skip 503, skip 593, skip 651], branch [skip 383, skip 383, skip 383,
  skip 1567, skip 479, skip 689, skip 1567, skip 483, skip 693, skip 626, skip 495, skip 1695, skip 407, skip
  1820, skip 503, skip 593, skip 1703], branch [skip 383, skip 383, skip 383, skip 1567, skip 479, skip 689, skip
  483, skip 693, skip 626, skip 495, skip 1695, skip 407, skip 503, skip 593, skip 1703], branch [skip 383, skip
  383, skip 383, skip 1567, skip 479, skip 689, skip 1567, skip 693, skip 626, skip 495, skip 721, skip 407,
  color 0x3843be3298203, skip 593, skip 1703], branch [skip 383, skip 383, skip 383, skip 1567, skip 479, skip
  689, skip 1567, skip 483, skip 626, skip 495, skip 721, skip 407, color 0x2b828c8c5b802, skip 503, skip 1703],
  skip 383, skip 383, skip 383, skip 1567, skip 479, skip 689, skip 1567, skip 483, skip 693, skip 626, skip 495,
  skip 1695, skip 407, branch [], skip 503, skip 593, skip 1703, branch []], branch [skip 7, skip 7, skip 7, skip
  7, skip 209, branch [skip 263, skip 807, color 0x561b5a030bd01, color 0x5a1b56030b981, skip 807, color
  0x421b5e030bd01, skip 383, skip 383, skip 1567, skip 479, skip 689, skip 387, skip 483, skip 693, skip 399,
  skip 495, skip 721, color 0x1949c88132605, skip 503, skip 1703, color 0x59d28cb4db802], branch [skip 263, color
  0x5653620309d01, color 0x560bb99ac8203, color 0x4e0bbe2298583, color 0xe33be2298583, color 0x380bb83049a03,
  skip 383, skip 383, skip 1567, skip 479, skip 689, skip 387, skip 483, skip 693, skip 399, skip 495, skip 722,
  skip 407, skip 503, skip 1703, color 0x5392d4b4d8802], skip 263, skip 807, branch [color 0x5d0360e0bd181, skip
  807, color 0xa5bbe3298203, color 0x1503625b09d01, skip 383, skip 383, skip 383, skip 1567, skip 689, skip 387,
  skip 483, skip 693, skip 399, skip 495, skip 721, skip 407, color 0x5a0bbe3298203, skip 593, color
  0x60d3620339d01], branch [color 0x1ba1252933c80, color 0x4c03625b09d01, color 0x833be5a98203, color
  0x5403625b09d01, skip 383, skip 383, skip 383, skip 1567, skip 479, skip 387, skip 483, skip 693, skip 399,
  skip 495, skip 721, skip 407, color 0x580bbe4298203, skip 503, color 0x60d3620339d01], branch [skip 383, skip
  383, skip 383, skip 1567, skip 479, skip 689, skip 387, skip 483, skip 693, skip 399, skip 495, skip 651, skip
  407, skip 668, skip 503, skip 593, skip 651], branch [skip 383, skip 383, skip 383, skip 1567, skip 479, skip
  689, skip 387, skip 483, skip 693, skip 399, skip 495, skip 1695, skip 407, skip 1820, skip 503, skip 593, skip
  1703], branch [skip 383, skip 383, skip 383, skip 1567, skip 479, skip 689, skip 483, skip 693, skip 399, skip
  495, skip 1695, color 0x3c33be0a98203, skip 503, skip 593, skip 1703], branch [skip 383, skip 383, skip 383,
  skip 1567, skip 479, skip 689, skip 387, skip 693, skip 399, skip 495, skip 721, skip 407, color
  0x380bbe3298203, skip 593, skip 1703], branch [skip 383, skip 383, skip 383, skip 1567, skip 479, skip 689,
  skip 387, skip 483, skip 399, skip 495, skip 721, skip 407, color 0x2bca8c8c5b802, skip 503, skip 1703], skip
  383, skip 383, skip 383, skip 1567, skip 479, skip 689, skip 387, skip 483, skip 693, skip 399, skip 495, skip
  1695, skip 407, branch [], skip 503, skip 593, skip 1703, branch []], branch [skip 7, skip 7, skip 7, skip 7,
  skip 209, branch [skip 265, skip 807, color 0x52435e630bd01, color 0x243565b0b981, skip 807, color
  0x598a8cb4e3d82, skip 383, skip 383, skip 1567, skip 479, skip 689, skip 387, skip 1567, skip 693, skip 399,
  skip 626, skip 721, color 0x298a8cb4da002, skip 503, color 0xa435e600bd01, color 0x518a8cb4db802], branch [skip
  807, color 0x5643622b0cd01, color 0x3a890ab4e3d82, skip 807, color 0x1b8ad034e0d82, skip 383, skip 383, skip
  1567, skip 479, skip 689, skip 387, skip 1567, skip 693, skip 399, skip 626, skip 721, skip 407, skip 503,
  color 0xe4362280cd01, color 0x538ad4b4d8802], skip 807, skip 807, branch [color 0x252923315bc80, skip 807,
  color 0x542b625b0bd01, color 0x3a8ad4d4b0d82, color 0x3a8a8cd433d82, skip 383, skip 383, skip 383, skip 1567,
  skip 689, skip 387, skip 1567, skip 693, skip 399, skip 626, skip 721, skip 407, color 0x228ad4d4b0802, skip
  593, color 0x528a8ce4b3802], branch [color 0x1ba9252033c80, color 0x4c431a5b0e501, color 0x1e0a84b483d82, color
  0x5e0a8cb483d82, skip 383, skip 383, skip 383, skip 1567, skip 479, skip 387, skip 1567, skip 693, skip 399,
  skip 626, skip 721, skip 407, color 0x280a8cb4db802, skip 503, color 0x64431a5b0e501], branch [skip 383, skip
  383, skip 383, skip 1567, skip 479, skip 689, skip 387, skip 1567, skip 693, skip 399, skip 626, skip 651, skip
  407, skip 668, skip 503, skip 593, skip 651], branch [skip 383, skip 383, skip 383, skip 1567, skip 479, skip
  689, skip 387, skip 1567, skip 693, skip 399, skip 626, skip 721, skip 407, skip 1820, skip 503, skip 593, skip
  1703], branch [skip 383, skip 383, skip 383, skip 1567, skip 479, skip 689, skip 1567, skip 693, skip 399, skip
  626, skip 721, color 0x2982d4b0e3802, skip 503, skip 593, skip 1703], branch [skip 383, skip 383, skip 383,
  skip 1567, skip 479, skip 689, skip 387, skip 693, skip 399, skip 626, skip 721, skip 407, skip 503, skip 593,
  skip 1703], branch [skip 383, skip 383, skip 383, skip 1567, skip 479, skip 689, skip 387, skip 1567, skip 399,
  skip 626, skip 721, skip 407, color 0x2b8a8cb45b802, skip 503, skip 2185], skip 383, skip 383, skip 383, skip
  1567, skip 479, skip 689, skip 387, skip 1567, skip 693, skip 399, skip 626, skip 721, skip 407, branch [],
  skip 503, skip 593, branch [], branch []], skip 7, skip 7, skip 7, skip 7, skip 209, branch [skip 265, skip
  807, branch [color 0x1d3923295c480, skip 807, color 0x563e5a5c89d01, skip 383, skip 383, skip 1567, skip 689,
  skip 1567, skip 1567, skip 483, skip 693, skip 399, skip 626, skip 495, skip 721, skip 725, color
  0x229a8c8ca3802, color 0x653e5a5c8e501], branch [skip 383, skip 383, skip 1567, skip 479, skip 689, skip 387,
  skip 654, skip 483, skip 693, skip 399, skip 626, skip 495, skip 651, skip 651, skip 670, skip 503, skip 651],
  skip 807, branch [skip 383, skip 383, skip 1567, skip 479, skip 689, skip 387, skip 483, skip 693, skip 399,
  skip 626, skip 495, skip 721, skip 725, skip 503, skip 1703], branch [skip 383, skip 383, skip 1567, skip 479,
  skip 689, skip 387, skip 1567, skip 693, skip 399, skip 626, skip 495, skip 721, skip 725, color
  0x209a8cb4a3802, skip 2183], skip 383, skip 383, skip 1567, skip 479, skip 689, skip 1567, skip 1567, skip 483,
  skip 693, skip 399, skip 626, skip 495, skip 721, skip 725, branch [], skip 503, branch [], branch []], branch
  [skip 265, branch [color 0x1d3923295c480, skip 807, color 0x1abad054b0d82, skip 383, skip 383, skip 1567, skip
  689, skip 1567, skip 1567, skip 483, skip 693, skip 399, skip 626, skip 495, skip 721, skip 725, skip 407,
  color 0x52bad4b4d8802], branch [skip 383, skip 383, skip 1567, skip 479, skip 689, skip 387, skip 654, skip
  483, skip 693, skip 399, skip 626, skip 495, skip 651, skip 651, skip 407, skip 503, skip 651], skip 807,
  branch [skip 383, skip 383, skip 1567, skip 479, skip 689, skip 1567, skip 483, skip 693, skip 399, skip 626,
  skip 495, skip 721, skip 725, skip 503, skip 1703], branch [skip 383, skip 383, skip 1567, skip 479, skip 689,
  skip 387, skip 1567, skip 693, skip 399, skip 626, skip 495, skip 721, skip 725, skip 407, skip 2183], skip
  383, skip 383, skip 1567, skip 479, skip 689, skip 1567, skip 1567, skip 483, skip 693, skip 399, skip 626,
  skip 495, skip 721, skip 725, skip 407, skip 503, branch [], branch []], skip 807, skip 807, branch [branch
  [skip 383, skip 383, skip 383, skip 1567, skip 689, skip 387, skip 652, skip 483, skip 693, skip 399, skip 626,
  skip 495, skip 651, skip 651, skip 407, skip 670, skip 593], skip 807, branch [skip 383, skip 383, skip 383,
  skip 1567, skip 689, skip 1567, skip 483, skip 693, skip 399, skip 626, skip 495, skip 721, skip 725, color
  0x202a8c8cb3802, skip 593], branch [skip 383, skip 383, skip 383, skip 1567, skip 689, skip 387, skip 483, skip
  693, skip 399, skip 626, skip 495, skip 721, skip 725, skip 407, skip 593], branch [skip 383, skip 383, skip
  383, skip 1567, skip 689, skip 1567, skip 1567, skip 483, skip 399, skip 626, skip 495, skip 721, skip 725,
  skip 407, color 0x41932528db900], skip 383, skip 383, skip 383, skip 1567, skip 689, skip 1567, skip 1567, skip
  483, skip 693, skip 399, skip 626, skip 495, skip 721, skip 725, skip 407, branch [], skip 593, branch []],
  branch [branch [skip 383, skip 383, skip 383, skip 1567, skip 479, skip 387, skip 654, skip 483, skip 693, skip
  399, skip 626, skip 495, skip 651, skip 651, skip 407, skip 670, skip 503], skip 807, branch [skip 383, skip
  383, skip 383, skip 1567, skip 479, skip 1567, skip 483, skip 693, skip 399, skip 626, skip 495, skip 721, skip
  725, color 0x29828c8cdb802, skip 503], branch [skip 383, skip 383, skip 383, skip 1567, skip 479, skip 387,
  skip 483, skip 693, skip 399, skip 626, skip 495, skip 721, skip 725, skip 407, skip 503], branch [skip 383,
  skip 383, skip 383, skip 1567, skip 479, skip 387, skip 1567, skip 693, skip 399, skip 626, skip 495, skip 721,
  skip 725, skip 407, color 0x413b25285b900], skip 383, skip 383, skip 383, skip 1567, skip 479, skip 1567, skip
  1567, skip 483, skip 693, skip 399, skip 626, skip 495, skip 721, skip 725, skip 407, branch [], skip 503,
  branch []], branch [skip 383, skip 383, skip 383, skip 1567, skip 479, skip 689, skip 387, skip 1567, skip 483,
  skip 693, skip 399, skip 626, skip 495, skip 651, skip 651, skip 407, skip 670, skip 503, skip 593, skip 651],
  branch [skip 383, skip 383, skip 383, skip 807, skip 479, skip 689, skip 807, skip 807, skip 483, skip 693,
  skip 399, skip 626, skip 495, skip 1695, skip 1803, skip 407, skip 807, skip 503, skip 593, skip 807], branch
  [skip 383, skip 383, skip 383, skip 1567, skip 479, skip 689, skip 1567, skip 483, skip 693, skip 399, skip
  626, skip 495, skip 721, skip 725, branch [], skip 503, skip 593, skip 1703], branch [skip 383, skip 383, skip
  383, skip 1567, skip 479, skip 689, skip 387, skip 483, skip 693, skip 399, skip 626, skip 495, skip 1695, skip
  725, skip 407, skip 503, skip 593, skip 1703], branch [skip 383, skip 383, skip 383, skip 1567, skip 479, skip
  689, skip 387, skip 1567, skip 693, skip 399, skip 626, skip 495, skip 721, skip 725, skip 407, branch [], skip
  593, skip 2183], branch [skip 383, skip 383, skip 383, skip 1567, skip 479, skip 689, skip 387, skip 1567, skip
  483, skip 399, skip 626, skip 495, skip 721, skip 725, skip 407, branch [], skip 503, skip 2185], skip 383,
  skip 383, skip 383, skip 1567, skip 479, skip 689, skip 1567, skip 1567, skip 483, skip 693, skip 399, skip
  626, skip 495, branch [skip 407, skip 721, skip 503, skip 593, skip 721], branch [skip 407, skip 725, skip 503,
  skip 593, skip 725], skip 407, branch [], skip 503, skip 593, branch [], branch []]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
private def cert140_578 := need_of_pair_third (140,578) tree140_578 (by
  rw [thirdPool_eq]
  decide +kernel)

private def tree140_832 (α : Type) (skip color : Nat → α) (branch : List α → α) : α :=
  branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7,
  skip 7, skip 7, skip 7, skip 7, skip 383, skip 383, skip 383, skip 799, skip 479, skip 1665, skip 387, skip
  799, skip 483, skip 403, branch [skip 407, skip 503, branch [], skip 799, skip 799], skip 499, skip 799, branch
  [], branch [], skip 507, branch [], skip 799, skip 799]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
private def cert140_832 := need_of_pair_third (140,832) tree140_832 (by
  rw [thirdPool_eq]
  decide +kernel)

private def tree140_2208 (α : Type) (skip color : Nat → α) (branch : List α → α) : α :=
  branch [skip 387, skip 479, skip 479, skip 399, skip 479, skip 479, skip 479, skip 7, skip 7, skip 7, skip 7]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
private def cert140_2208 := need_of_pair_third (140,2208) tree140_2208 (by
  rw [thirdPool_eq]
  decide +kernel)

private def tree140_2240 (α : Type) (skip color : Nat → α) (branch : List α → α) : α :=
  branch [skip 387, skip 799, skip 483, skip 399, skip 1665, skip 495, skip 1665, skip 7, skip 7, skip 7, skip 7]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
private def cert140_2240 := need_of_pair_third (140,2240) tree140_2240 (by
  rw [thirdPool_eq]
  decide +kernel)

private def tree140_2368 (α : Type) (skip color : Nat → α) (branch : List α → α) : α :=
  branch [skip 399, branch [skip 7, skip 503, skip 799], skip 495, skip 799, skip 7, skip 7, skip 7, skip 7]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
private def cert140_2368 := need_of_pair_third (140,2368) tree140_2368 (by
  rw [thirdPool_eq]
  decide +kernel)

private def tree140_2568 (α : Type) (skip color : Nat → α) (branch : List α → α) : α :=
  branch [skip 399, skip 399, skip 399, skip 399, skip 399]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
private def cert140_2568 := need_of_pair_third (140,2568) tree140_2568 (by
  rw [thirdPool_eq]
  decide +kernel)

private def tree140_2576 (α : Type) (skip color : Nat → α) (branch : List α → α) : α :=
  branch [skip 7, skip 503, branch [], skip 799, skip 799]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
private def cert140_2576 := need_of_pair_third (140,2576) tree140_2576 (by
  rw [thirdPool_eq]
  decide +kernel)

private def tree140_2592 (α : Type) (skip color : Nat → α) (branch : List α → α) : α :=
  branch [skip 7, skip 7, skip 495, skip 495, skip 495]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
private def cert140_2592 := need_of_pair_third (140,2592) tree140_2592 (by
  rw [thirdPool_eq]
  decide +kernel)

private def tree140_2624 (α : Type) (skip color : Nat → α) (branch : List α → α) : α :=
  branch [skip 7, skip 7, skip 7, skip 807, branch []]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
private def cert140_2624 := need_of_pair_third (140,2624) tree140_2624 (by
  rw [thirdPool_eq]
  decide +kernel)

private def tree146_328 (α : Type) (skip color : Nat → α) (branch : List α → α) : α :=
  branch [skip 15, skip 64, skip 111, branch [skip 111, branch [color 0x2639129506201, skip 373, skip 7, skip 7,
  skip 7, skip 119, color 0x1624d6010aa01, skip 168, color 0x2b2a4061c3c82, color 0x332c4061a3c82, color
  0x602a403043c82, color 0x292cc330c2580, color 0x4e25d2810e201, color 0x625d2a906201, color 0x4625d2d106201,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 544, skip 1877, skip 391, skip 391,
  skip 391, skip 1745, skip 552, color 0x162592850e201], skip 160, branch [skip 160, color 0x2a3912830d201, skip
  7, skip 7, skip 7, color 0x12a099ad0203, color 0x44aa3859e4482, color 0x153ca1010ad01, skip 168, color
  0x653912848a501, color 0x282a3c6184d82, color 0x505a1190e501, color 0x4d3912838a501, color 0x2d3da1010e501,
  color 0x453da1010e501, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383], branch [color 0x482a3831c4d82, color 0x182a4034c3d82, skip 7,
  skip 7, skip 7, color 0x282a4031c3d82, color 0x44aa38305c482, color 0x11bca6010ad01, skip 168, color
  0x1e2a3c3404d82, color 0x23aa343183d82, color 0x11bda08096501, color 0x49bd92838a501, color 0x29bda2810e501,
  color 0x41bda2810e501, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383], branch [skip 7, skip 7, skip 7, color 0x1300a29926501, color
  0x402a4551dbc82, color 0x432c908092501, skip 160, color 0x282a44d4c1d82, color 0x6350928492501, color
  0x602a44d183d82, skip 160, skip 160, color 0x52c5908092501, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383], branch
  [skip 7, skip 7, skip 7, color 0x1a2dbb310a580, color 0x91a410328b84, color 0x12a4d6010aa01, skip 168, color
  0x62a352810ba01, color 0x302c4061a3d82, color 0x1435529a08605, skip 168, color 0x2d25d2810e201, color
  0x42a5d2810e201, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip
  391, skip 391, skip 391, color 0x1502a6210d281, skip 552, skip 1795], skip 7, skip 7, skip 7, branch [skip 168,
  color 0x29aa4061c3d82, skip 123, skip 123, skip 123, skip 123, skip 383, skip 383, skip 383, skip 383, skip
  383, skip 383, skip 123, skip 123, skip 383, skip 383, skip 123, skip 123, skip 123, skip 383, skip 123],
  branch [color 0x45ca2861c3c82, color 0x25aa3061c3c82, skip 381, color 0x5c2a4009dbc82, color 0xba2191b28c04,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 552, skip 1885], branch [skip 168, color 0x6104a2a90bd01, color 0x6154a2810e501, color
  0x204909892d01, color 0x292da6010cd01, color 0x5145a2810cd01, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383], skip 168, branch [skip 168,
  color 0x41aac06243d82, color 0x3aaa4009c4d82, color 0x5645a2810bd01, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383], branch [color
  0x505e2990a501, color 0x4e55a2810e501, color 0x2e55a2810e501, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383], branch [color 0x205e2990a501,
  color 0x2c2a4c6183d82, color 0x1205e2a98a501, color 0x5245e2810a501, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383], branch [skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383], branch [skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383],
  branch [skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383], skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383], branch [skip 160, branch [skip
  341, color 0x1d133e010a501, color 0x45313a930a501, skip 7, skip 7, skip 7, skip 7, skip 111, color
  0x528a139098203, skip 168, color 0x55c13e148a501, color 0x602a1cb403d82, color 0x5413890ba501, color
  0x4d15be590a501, color 0x2d15be590a501, color 0x515be590a501, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383], branch
  [skip 341, color 0x4b2c185263d82, skip 7, skip 7, skip 7, skip 7, skip 111, skip 209, skip 168, color
  0x2e2a305431d82, color 0x362a1cd403d82, color 0x3c5a2990e501, color 0x4bc5a2d90e501, color 0x2bc5a2d90e501,
  color 0x545bad90a501, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383], skip 341, branch [skip 7, skip 7, skip 7, skip 7,
  skip 111, color 0x41b4a6010ad01, skip 168, color 0x5b58838a99203, color 0x24aa3051b3d82, color 0x64ac1cb203d82,
  skip 168, color 0x498a03a099583, color 0x3dba083019203, skip 383, skip 383, skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383], branch [skip 7,
  skip 7, skip 7, skip 7, skip 111, skip 213, skip 168, color 0x28299cb0e3d82, color 0x202a1cd0b3d82, color
  0x60aa1cb403d82, skip 341, color 0x4c35a2d90e501, color 0x42b5a6590ad01, skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip
  383], skip 7, skip 7, skip 7, skip 7, skip 111, branch [skip 168, color 0x23c4e3e10ad01, color 0x5244e2610ad01,
  skip 213, color 0x2cc5a6590ad01, color 0xb2c1854a3d82, skip 383, skip 383, skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383], skip 168,
  branch [skip 168, color 0x48388e0a99203, color 0xd8a03a299583, color 0x545a6590bd01, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip
  383, skip 383], branch [color 0x545e098ba501, color 0x232c1854a3d82, color 0x3b2c180ca5582, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383], branch [skip 341, color 0x2e2a1cb403d82, color 0x5e2a1c8c03d82, color 0x262c1cb083d82,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383],
  branch [skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383], branch [skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383], skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383], branch [branch [skip 160, color 0x5ab20e0499203, color 0x4261529306201, skip 7, skip 7,
  skip 7, skip 7, skip 7, color 0x4564a62102d01, skip 168, color 0x22b25e0099203, color 0x605a2db183c82, skip
  168, color 0x43aa2831cd582, color 0x3bb22809cd582, color 0x22b3b838cd582, skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 1877, skip 391, skip 391, skip 391, skip 1745, skip 552,
  color 0x52b23db9cd002], branch [skip 373, color 0x35258a1218583, skip 7, skip 7, skip 7, skip 7, skip 7, color
  0x2264d2a906201, skip 168, color 0x62b4301a63c82, color 0x54240a1218583, color 0x2d9443310a580, color
  0x432a3839e5482, color 0x1b42018094384, color 0x4265d2d106201, skip 383, skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 1877, skip 391, skip 391, skip 391, skip 1745, skip 552, color
  0x25238a1298583], skip 373, branch [skip 7, skip 7, skip 7, skip 7, skip 7, color 0x21e4d6010aa01, skip 168,
  color 0x64b4281a4bd82, color 0x3940820311b84, color 0x618248304bd82, skip 168, color 0x41abc8324d582, color
  0x2410810329b84, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 544, skip
  391, skip 391, skip 391, skip 1745, skip 552, color 0x51b448024bd82], branch [skip 7, skip 7, skip 7, skip 7,
  skip 7, color 0x2464d2a906201, skip 168, color 0x60b4281a63c82, color 0x20b23061cbd82, color 0x43109905ac384,
  color 0x2d9443310a580, skip 1109, color 0x1b42018094384, skip 383, skip 383, skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 544, skip 391, skip 391, skip 391, skip 1745, skip 552, color 0x11924100a9b84],
  skip 7, skip 7, skip 7, skip 7, skip 7, branch [skip 168, color 0x5d308e0299203, color 0x2464e55102a01, color
  0x1894c328c2580, color 0x464a62102d01, color 0x4264d65102a01, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 544, skip 1877, skip 391, skip 391, skip 552, color
  0x34118b2952400], skip 168, branch [skip 168, color 0x4632a81a4bd82, color 0x39b4280a4d582, color
  0x26342818cbd82, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip
  544, skip 1877, skip 391, skip 391, skip 391, color 0x35142328dbc00], branch [color 0x1594a428b3d80, color
  0x422a3031cbd82, color 0x3a323009cd582, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 544, skip 1877, skip 391, skip 391, skip 391, color 0x345c232893c00], branch [color
  0x1d94a428b3d80, skip 1109, color 0x1c3881032bc04, color 0x243899032bc04, skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 544, skip 1877, skip 391, skip 391, skip 391, color
  0x3411a328dbc00], branch [skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip
  383, skip 383, skip 544, skip 552, skip 391, skip 391, skip 391, skip 391, skip 552], branch [skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 544, skip 1803, skip
  391, skip 391, skip 391, skip 1745, skip 552], branch [skip 383, skip 383, skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 544, skip 1877, skip 391, skip 391, skip 391, skip 552], branch [skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 544, skip 1877, skip
  391, skip 391, skip 391, skip 552], skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 544, skip 1877, skip 391, skip 391, skip 391, skip 1745, skip 552, branch []],
  branch [skip 160, branch [skip 160, color 0x3a4156030ca01, color 0x456322810cd01, skip 7, skip 7, skip 7, skip
  7, skip 7, skip 7, skip 168, color 0x2bac3031a4d82, color 0x602a3ab184d82, skip 168, color 0x4d4126038cd01,
  color 0x54126158ad01, color 0x4545a6010cd01, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383], branch [color 0x33c0a28164d01, color
  0x2a44d2810e201, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 168, color 0x63c4a2810bd01, color
  0x23c4e2810a501, color 0x3c5a2990cd01, color 0x4bc5a2810cd01, color 0x2bc5a2810cd01, color 0x43c5a2810cd01,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383], branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 160, skip 160, color
  0x5344e080e2501, color 0x1344e080e2501, skip 160, skip 160, color 0x4345a6010cd01, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip
  383, skip 383], branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 168, color 0x98a4e0299203, color
  0x3b3a3100a9b84, color 0x433a3100a9b84, skip 168, color 0x2d45d6010ca01, color 0x4545d6010ca01, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 391, skip 391, skip 391, skip
  391, skip 552, skip 1795], branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 168, color
  0x646322810bd01, color 0x5044e2e10a501, color 0x2044e2e10a501, color 0x42c5a6010cd01, color 0x4c65a2810cd01,
  color 0x2c65a2810cd01, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383], skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 168, branch
  [skip 168, color 0x3dc4e2010bd01, color 0x2dc4e2010bd01, color 0x4544e2010bd01, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383], branch
  [color 0x545a6190cd01, color 0x4d45e2010cd01, color 0x2d45e2010cd01, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383], branch [color
  0x145a098a4d01, color 0x4a45e2010cd01, color 0x2a1de2010cd01, color 0x4245e2010cd01, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383],
  branch [skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383], branch
  [skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383], branch [skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383], skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383], skip 160,
  branch [skip 160, branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, color
  0x22920e3498203, color 0x52c2161098203, skip 168, color 0x4c15559e0a285, color 0x282bb838a5582, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 391, skip 391, skip 391, skip
  391, skip 391, skip 1795], branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, color
  0x232a161098203, color 0x532a0e1418203, skip 168, color 0x49aa161098203, color 0x32a161098203, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip
  383], branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, color 0x543162948a501, color
  0x245162930a501, skip 168, color 0x4c3122938e501, color 0x42d126130ad01, skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383], skip 7, skip 7,
  skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, branch [skip 168, color 0x232bb839a5582, color 0x3b3c2809a5582,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383], branch [skip 168, color 0x2c023ab985582, color 0x5b822c8983d82, color 0x2283bab885582,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383], skip 168, branch [skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383], branch [skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383],
  branch [skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383], skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383], branch [branch [skip 7, skip
  7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, color 0x55220b9298203, skip 160, skip 160, color
  0x33da2d90e501, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383], branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7,
  skip 7, skip 7, skip 7, color 0x22440a1298583, skip 168, color 0x41b20100a9b84, color 0x2a5d2d10e201, skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 391, skip 391, skip 391,
  skip 391, skip 391, skip 1795], branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7,
  color 0x53440a1218583, skip 168, color 0x49bda2810e501, color 0x41bda2810e501, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383], skip 7,
  skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, branch [color 0x23de2990a501, color
  0x2c6234b985582, color 0x5be2348983d82, color 0x238c34e183d82, skip 383, skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383], branch [skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383], branch [skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383],
  branch [skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383], skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383], branch [branch [skip 7, skip
  7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 160, skip 160, color 0x58a139298203,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383], branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip
  7, skip 7, skip 7, skip 168, color 0x43420100a9b84, color 0x2983b830a5582, skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 391, skip 391, skip 391, skip 391, skip 391, skip
  1795], branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 168, color
  0x19520140a9b84, color 0x2508241a9384, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383], branch [skip 7, skip 7, skip 7, skip 7, skip 7,
  skip 7, skip 7, skip 7, skip 7, skip 7, color 0x10823831e5582, color 0x28823831e5582, color 0x4140819b29384,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383], skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, branch
  [skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383], branch [skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383], branch [skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383], skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383], branch [skip 7, skip
  7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 160, skip 160, branch [skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383], skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383],
  branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, branch
  [skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 391, skip 391, skip 391, skip 391], branch [skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 391, skip 391, skip 391, skip 391], skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 391,
  skip 391, skip 391, skip 391, skip 391, skip 1795], branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7,
  skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, branch [skip 383, skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383], skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383], branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip
  7, skip 7, skip 7, skip 7, skip 7, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383], skip 7, skip 7, skip 7,
  skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip
  383, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
private def cert146_328 := need_of_pair_third (146,328) tree146_328 (by
  rw [thirdPool_eq]
  decide +kernel)

private def tree146_592 (α : Type) (skip color : Nat → α) (branch : List α → α) : α :=
  branch [skip 32, skip 32, branch [skip 32, skip 32, branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7,
  skip 7, skip 32, skip 32, color 0x253c62848a501, skip 32, skip 32, skip 32, skip 32, color 0x153c22858cd01,
  skip 383, skip 383, skip 32, skip 383, skip 32, skip 32, skip 383, skip 383, skip 32, skip 383, skip 383, skip
  32, skip 32], skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 40, skip 40, branch [skip 40, skip
  40, color 0x1e4ab03834d82, skip 40, color 0x423c62058cd01, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383], skip 40, skip 40, branch [skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip
  383, skip 383], skip 40, branch [skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383], skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383], skip 32, skip 32, branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7,
  skip 32, skip 32, branch [skip 32, skip 32, skip 32, color 0x155462058cd01, skip 383, skip 383, skip 32, skip
  383, skip 32, skip 32, skip 383, skip 383, skip 32, skip 383, skip 32, skip 383, skip 32], branch [skip 32,
  skip 32, skip 32, color 0x25462158cd01, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383], skip 32, skip 32, skip 32, skip 32, branch [skip
  383, skip 383, skip 32, skip 383, skip 383, skip 32, skip 32, skip 383, skip 32, skip 383, skip 32, skip 383,
  skip 32], skip 383, skip 383, skip 32, skip 383, skip 383, skip 32, skip 32, skip 383, skip 383, skip 32, skip
  383, skip 32, skip 383, skip 383, skip 32, skip 32], branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7,
  skip 7, skip 40, skip 40, branch [skip 40, skip 40, skip 40, skip 40, color 0x154626058cd01, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip
  383], branch [skip 40, skip 40, color 0x5c131b18a9384, skip 40, skip 383, skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383], skip 40, skip 40, branch
  [skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383], skip 40, branch [skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383], skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383],
  skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 40, skip 40, branch [skip 40, skip 40, skip 40,
  skip 40, branch [skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383], skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383], branch [skip 40, skip 40,
  skip 40, skip 40, branch [skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383], skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383], skip 40, skip
  40, branch [skip 383, skip 383, skip 40, skip 383, skip 383, skip 40, skip 40, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 40, skip 40, skip 40, skip 40], skip 40, branch [skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip
  383, skip 383], branch [skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383], skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
private def cert146_592 := need_of_pair_third (146,592) tree146_592 (by
  rw [thirdPool_eq]
  decide +kernel)

private def tree146_704 (α : Type) (skip color : Nat → α) (branch : List α → α) : α :=
  branch [skip 32, skip 32, skip 32, skip 32, branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7,
  skip 7, skip 7, skip 7, skip 7, skip 32, skip 32, skip 32, skip 32, branch [skip 383, skip 383, skip 383, skip
  32, skip 383, skip 32, skip 32, skip 383, skip 32, skip 383, skip 32, skip 383, skip 32], skip 383, skip 383,
  skip 383, skip 32, skip 383, skip 32, skip 32, skip 383, skip 383, skip 32, skip 383, skip 32, skip 383, skip
  383, skip 32, skip 32], skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7,
  skip 40, skip 40, skip 40, skip 40, branch [skip 383, skip 383, skip 383, skip 40, skip 383, skip 40, skip 40,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 40, skip 40, skip 40, skip 40], branch [skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383], skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip
  383]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
private def cert146_704 := need_of_pair_third (146,704) tree146_704 (by
  rw [thirdPool_eq]
  decide +kernel)

private def tree146_832 (α : Type) (skip color : Nat → α) (branch : List α → α) : α :=
  branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7,
  skip 7, skip 7, skip 7, skip 7, skip 383, skip 383, skip 383, skip 32, skip 383, skip 383, skip 32, skip 32,
  skip 32, skip 383, skip 32, skip 383, skip 32, skip 383, skip 32, skip 383, skip 383, skip 32, skip 32]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
private def cert146_832 := need_of_pair_third (146,832) tree146_832 (by
  rw [thirdPool_eq]
  decide +kernel)

private def tree148_328 (α : Type) (skip color : Nat → α) (branch : List α → α) : α :=
  branch [skip 15, skip 15, skip 111, branch [skip 111, skip 111, skip 256, branch [skip 260, skip 928, skip 7,
  skip 7, skip 7, skip 119, color 0x44aa5059e3c82, color 0x2aca5009c3d82, skip 264, color 0x65110a848a501, color
  0x282a546183d82, color 0x5010a958a501, skip 936, color 0x5290e158a501, color 0x45110a858a501, skip 383, skip
  479, skip 479, skip 387, skip 483, skip 495, skip 1696, skip 407, skip 407, skip 503, color 0x2ae254d9c3802,
  skip 1704, color 0x52e255b9c4802], branch [color 0x94c83318a480, skip 928, skip 7, skip 7, skip 7, skip 119,
  color 0x5baa403043c82, color 0x284a5009c3d82, skip 264, color 0x2baa543183d82, color 0x602c5031a3d82, color
  0x594c83298a480, skip 936, color 0x143d8a818a501, color 0x202bd030c4d82, skip 383, skip 383, skip 479, skip
  387, skip 483, skip 399, color 0x49be0a850a601, skip 407, skip 407, skip 503, color 0x11ba8e050a281, skip 1704,
  color 0x11be0a858a501], branch [skip 7, skip 7, skip 7, skip 119, color 0x582a4551c3c82, color 0x284a5509c3d82,
  skip 259, color 0x38cca32108480, color 0x10cca3258bc80, color 0x602a545183d82, skip 259, skip 260, color
  0x43508a8592501, skip 383, skip 383, skip 479, skip 479, skip 387, skip 483, skip 399, skip 495, skip 643, skip
  407, skip 407, skip 503, color 0x2caa5551c3802, skip 643, skip 643], skip 928, skip 7, skip 7, skip 7, skip
  119, branch [skip 264, color 0x2daa4061c3c82, skip 123, skip 123, skip 123, skip 123, skip 383, skip 383, skip
  479, skip 479, skip 387, skip 483, skip 123, skip 123, skip 1696, color 0x208919b8adc04, skip 123, skip 123,
  skip 123, skip 1704, skip 123], branch [skip 264, color 0x62ca5009c3d82, color 0x32ca5009c3d82, color
  0x2008a1d92d01, skip 936, color 0x412c8e058a501, skip 383, skip 479, skip 479, skip 387, skip 483, skip 399,
  skip 495, skip 1696, color 0x42ca5009c3d82, skip 407, skip 503, skip 1704, color 0x122c8a058e501], skip 264,
  branch [skip 268, skip 936, color 0x3aaa5009c4d82, color 0x22abd060c1d82, skip 383, skip 479, skip 479, skip
  387, skip 483, skip 399, skip 495, skip 1696, color 0x42aa5061c3d82, skip 407, skip 503, color 0x2d4a62e1c3802,
  skip 1704], branch [color 0x594ca328dbc80, skip 936, color 0x152d8e048a501, skip 383, skip 383, skip 479, skip
  387, skip 483, skip 399, skip 495, skip 1696, color 0x4b2c5061a3d82, skip 407, skip 407, skip 507, color
  0x16558a848a501], branch [color 0x1dcc83290a480, skip 936, color 0x122de20190d01, color 0x1a20d93b29c04, skip
  383, skip 383, skip 479, skip 387, skip 483, skip 399, skip 495, skip 1696, color 0x43a99d564c587, skip 407,
  skip 407, skip 503, color 0x502a54e1c3802], branch [skip 383, skip 383, skip 479, skip 479, skip 387, skip 483,
  skip 399, skip 495, skip 651, skip 651, skip 407, skip 407, skip 503, skip 507, skip 651], skip 936, branch
  [skip 383, skip 383, skip 479, skip 479, skip 483, skip 399, skip 495, skip 1696, skip 1696, skip 407, skip
  503, skip 507, skip 1704], branch [skip 383, skip 383, skip 479, skip 479, skip 387, skip 399, skip 495, skip
  1696, color 0x49558a850a601, skip 407, skip 407, skip 507, skip 1704], skip 383, skip 383, skip 479, skip 479,
  skip 387, skip 483, skip 399, skip 495, skip 1696, branch [skip 407, skip 407, skip 503, skip 507, skip 1411],
  skip 407, skip 407, skip 503, branch [], skip 1704, branch []], skip 111, branch [skip 256, branch [skip 260,
  color 0x241561300a01, color 0x42610a9305201, skip 7, skip 7, skip 7, skip 7, skip 7, color 0x22410e1502a01,
  skip 264, color 0x6241551480a01, color 0x285a52b183c82, color 0x5994db28c2480, skip 936, color 0x2a41561580a01,
  color 0x42410d1506201, skip 383, skip 383, skip 479, skip 479, skip 387, skip 483, skip 1600, skip 495, skip
  1696, skip 407, skip 1608, skip 503, skip 1745, skip 1704, color 0x52b21dbc4d002], branch [skip 373, color
  0xd25820261d83, skip 7, skip 7, skip 7, skip 7, skip 7, skip 977, skip 264, color 0x52e2181c33c82, color
  0x5d24421218583, color 0x5894db2942480, skip 936, color 0x3b62180c4d582, color 0x4245d2d480a01, skip 383, skip
  383, skip 383, skip 479, skip 387, skip 483, skip 399, skip 1600, skip 1877, skip 407, skip 1608, skip 503,
  skip 1745, skip 1704, color 0x53621803cd582], skip 373, branch [skip 7, skip 7, skip 7, skip 7, skip 7, color
  0x21c48e050aa01, skip 264, color 0x2cb2181c4bd82, color 0x51cc6034a3d82, color 0x648218305bc82, skip 268, skip
  936, color 0x41c58d050e201, skip 383, skip 383, skip 383, skip 479, skip 479, skip 483, skip 399, skip 495,
  skip 1696, skip 407, skip 1608, skip 503, skip 1745, skip 1704, skip 1704], branch [skip 7, skip 7, skip 7,
  skip 7, skip 7, skip 981, skip 264, color 0x50321a98e3c82, color 0x60e45031a3c82, color 0x608218305bc82, skip
  381, skip 936, color 0x38e218344d582, skip 383, skip 383, skip 383, skip 479, skip 479, skip 387, skip 399,
  skip 1600, skip 1696, skip 407, skip 1608, skip 503, skip 1745, skip 1704, skip 1877], skip 7, skip 7, skip 7,
  skip 7, skip 7, branch [skip 264, color 0x62b25009dbc82, color 0x32b45009a3c82, skip 981, skip 936, color
  0x2448d558aa01, skip 383, skip 383, skip 479, skip 479, skip 387, skip 483, skip 399, skip 1600, skip 495, skip
  1696, skip 1877, skip 407, skip 503, skip 1704, color 0x10c4a22582d01], skip 264, branch [skip 268, skip 936,
  color 0x3ab26009cd582, color 0x22b39818cd582, skip 383, skip 383, skip 479, skip 479, skip 387, skip 483, skip
  399, skip 1600, skip 495, skip 1696, skip 1877, skip 1608, skip 503, skip 1745, skip 1704], branch [color
  0x5914a328c3c80, skip 936, color 0x2e45d55480a01, skip 383, skip 383, skip 383, skip 479, skip 387, skip 483,
  skip 399, skip 1600, skip 495, skip 1696, skip 1877, skip 407, skip 1608, skip 1745, color 0x10c5d55480a01],
  branch [skip 381, skip 936, color 0x2a45d66180a01, color 0x4245e56500a01, skip 383, skip 383, skip 383, skip
  479, skip 387, skip 483, skip 399, skip 1600, skip 495, skip 1696, skip 1877, skip 407, skip 1608, skip 503,
  skip 1877], branch [skip 383, skip 383, skip 383, skip 479, skip 479, skip 387, skip 483, skip 399, skip 1600,
  skip 495, skip 651, skip 651, skip 407, skip 668, skip 503, skip 765, skip 651], skip 936, branch [skip 383,
  skip 383, skip 383, skip 479, skip 479, skip 483, skip 399, skip 1600, skip 495, skip 1696, skip 1696, skip
  407, skip 503, skip 1745, skip 1704], branch [skip 383, skip 383, skip 383, skip 479, skip 479, skip 387, skip
  399, skip 1600, skip 495, skip 1696, skip 1877, skip 407, skip 1608, skip 1745, skip 1704], skip 383, skip 383,
  skip 383, skip 479, skip 479, skip 387, skip 483, skip 399, skip 1600, skip 495, skip 1696, skip 1877, skip
  407, skip 1608, skip 503, skip 1745, skip 1704, branch []], branch [skip 256, branch [skip 260, skip 928, color
  0x45610a830a501, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 264, color 0x2bac5031a4d82, color
  0x602a52b183d82, skip 936, skip 936, color 0x2d610e058a501, color 0x45610e058a501, skip 383, skip 479, skip
  479, skip 387, skip 483, skip 495, skip 1696, skip 407, skip 1608, skip 503, color 0x2cba52b1de002, skip 1704,
  color 0x15648e058a501], branch [color 0x4925551b3d82, skip 928, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7,
  skip 264, color 0x2caa5061b3d82, color 0x250c421298583, color 0x3e58a9c8a501, skip 936, color 0x2be58a848a501,
  color 0x43e58a848a501, skip 383, skip 383, skip 479, skip 387, skip 483, skip 399, color 0x53ce0a848a601, skip
  407, skip 1608, skip 503, color 0x13e28e048a281, skip 1704, color 0x13e58a848a501], branch [skip 7, skip 7,
  skip 7, skip 7, skip 7, skip 7, skip 259, skip 928, color 0x1134a320d3c80, color 0x601254b183d82, skip 259,
  skip 260, color 0x43648e058a501, skip 383, skip 383, skip 479, skip 479, skip 387, skip 483, skip 399, skip
  495, skip 643, skip 407, skip 1212, skip 503, skip 1373, skip 643, skip 643], skip 928, branch [skip 7, skip 7,
  skip 7, skip 7, skip 7, skip 7, skip 264, color 0x64648a830a501, color 0x60945031a3d82, color 0x609254b183d82,
  color 0x4648a9d8a501, skip 936, color 0x2c648a858a501, skip 383, skip 383, skip 479, skip 479, skip 387, skip
  399, skip 1696, skip 407, skip 1608, skip 503, skip 1373, skip 1704, color 0x14648a858a501], skip 7, skip 7,
  skip 7, skip 7, skip 7, skip 7, skip 264, branch [skip 268, skip 936, color 0x2e648a058bd01, color
  0x45648e058a501, skip 383, skip 479, skip 479, skip 387, skip 483, skip 399, skip 495, skip 1696, skip 1698,
  skip 1208, skip 503, color 0x16628a050ba81, skip 1704], branch [color 0x5934a328d3c80, skip 936, color
  0x2d658e048a501, skip 383, skip 383, skip 479, skip 387, skip 483, skip 399, skip 495, skip 1696, color
  0x564e0d048a601, skip 407, skip 1608, skip 1369, color 0x15648e058a501], branch [color 0x1d84a5a8b3c80, skip
  936, color 0x2a1d8a018cd01, color 0x42648e058a501, skip 383, skip 383, skip 479, skip 387, skip 483, skip 399,
  skip 495, skip 1696, color 0x461254b183d82, skip 407, skip 1608, skip 503, color 0x12648e058a501], branch [skip
  383, skip 383, skip 479, skip 479, skip 387, skip 483, skip 399, skip 495, skip 651, skip 651, skip 407, skip
  668, skip 503, skip 765, skip 651], skip 936, branch [skip 383, skip 383, skip 479, skip 479, skip 483, skip
  399, skip 495, skip 1696, skip 1696, skip 407, skip 503, color 0x12e48e050a281, skip 1704], branch [skip 383,
  skip 383, skip 479, skip 479, skip 387, skip 399, skip 495, skip 1696, color 0x4c658d050a601, skip 407, skip
  1608, skip 1373, skip 1704], skip 383, skip 383, skip 479, skip 479, skip 387, skip 483, skip 399, skip 495,
  skip 1696, branch [skip 407, skip 1212, skip 503, skip 1373, skip 1411], skip 407, skip 1608, skip 503, branch
  [], skip 1704, branch []], skip 256, branch [skip 260, skip 928, branch [skip 7, skip 7, skip 7, skip 7, skip
  7, skip 7, skip 7, skip 7, color 0x51b10e048a501, color 0x25310e018a501, skip 268, skip 936, color
  0x41d10e030a501, skip 383, skip 383, skip 479, skip 479, skip 483, skip 495, color 0x11d28e030a281, skip 407,
  skip 1608, skip 503, color 0x21d10e030a281, skip 1704, skip 1704], branch [skip 7, skip 7, skip 7, skip 7, skip
  7, skip 7, skip 7, skip 7, color 0x64510a930a501, color 0x24510a930a501, skip 936, skip 936, color
  0x2c510a930a501, skip 383, skip 383, skip 479, skip 479, skip 387, skip 1600, color 0x2c510a930a501, skip 407,
  skip 1608, skip 503, color 0x22d10e130a281, skip 1704, skip 1706], skip 7, skip 7, skip 7, skip 7, skip 7, skip
  7, skip 7, skip 7, branch [skip 936, skip 936, color 0x56510a148ad01, skip 383, skip 383, skip 479, skip 387,
  skip 483, skip 1600, skip 495, color 0xabc5031a6582, skip 1696, skip 407, skip 1608, color 0x26510a148e281,
  skip 1704], branch [skip 936, skip 936, color 0x2a510e118a501, color 0x2510e158a501, skip 383, skip 383, skip
  479, skip 387, skip 483, skip 1600, skip 495, color 0xa8252b183d82, skip 1696, skip 407, skip 1608, skip 503,
  skip 1706], skip 936, skip 936, branch [skip 383, skip 383, skip 479, skip 479, skip 483, skip 1600, skip 495,
  color 0x4009c13b2d984, skip 1696, skip 407, skip 503, color 0x22d10e158a281, skip 1704], branch [skip 383, skip
  383, skip 479, skip 479, skip 387, skip 1600, skip 495, color 0x422bd0318e582, skip 1696, skip 407, skip 1608,
  color 0x20510e158a281, skip 1704], skip 383, skip 383, skip 479, skip 479, skip 387, skip 483, skip 1600, skip
  495, branch [skip 407, skip 407, skip 495, skip 1489, skip 1493], skip 1696, skip 407, skip 1608, skip 503,
  branch [], skip 1704, skip 1706], branch [branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip
  7, skip 7, color 0x198ca3215bc80, skip 259, skip 260, color 0x33d8adc8a501, skip 383, skip 383, skip 383, skip
  479, skip 387, skip 483, skip 399, skip 660, skip 757, skip 407, skip 1608, skip 503, color 0x3b1a4110ad984,
  skip 643, skip 643], skip 928, branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7,
  color 0x2354421298583, skip 268, skip 936, color 0x41bd8a848a501, skip 383, skip 383, skip 383, skip 479, skip
  483, skip 399, color 0x91a2138ac184, skip 407, skip 1608, skip 503, color 0x11ba8a048d281, skip 1704, skip
  1704], skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, branch [color 0x1d8ca5a933c80,
  skip 936, color 0x5be2548983d82, color 0x260bd4b986582, skip 383, skip 383, skip 383, skip 387, skip 483, skip
  399, skip 1600, color 0x1a3a8e648a281, color 0x2254421298583, skip 407, skip 1608, skip 503, color
  0x560054b9de002], branch [skip 383, skip 383, skip 383, skip 479, skip 387, skip 483, skip 399, skip 1600, skip
  1493, skip 651, skip 407, skip 668, skip 503, skip 765, skip 651], skip 936, branch [skip 383, skip 383, skip
  383, skip 479, skip 483, skip 399, skip 1600, color 0x819c138ad984, skip 1696, skip 407, skip 503, color
  0x4819c138ad984, skip 1704], branch [skip 383, skip 383, skip 383, skip 479, skip 387, skip 399, skip 1600,
  color 0x2a0c5031e3d82, color 0x450bd039a6582, skip 407, skip 1608, color 0x103a8d548a281, skip 1704], skip 383,
  skip 383, skip 383, skip 479, skip 387, skip 483, skip 399, skip 1600, branch [skip 407, skip 407, skip 495,
  skip 1489, skip 1493], branch [skip 407, skip 1340, skip 503, skip 1501, skip 1411], skip 407, skip 1608, skip
  503, branch [], skip 1704, branch []], branch [branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7,
  skip 7, skip 7, skip 7, skip 259, skip 260, color 0x203c54b083d82, skip 383, skip 383, skip 383, skip 479, skip
  387, skip 483, skip 399, skip 660, skip 495, skip 407, skip 1608, skip 503, skip 757, skip 643, skip 643], skip
  928, branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 268, skip
  936, color 0x45458e018a501, skip 383, skip 383, skip 383, skip 479, skip 483, skip 399, skip 495, skip 407,
  skip 1608, skip 503, color 0x15428e018a281, skip 1704, skip 1704], branch [skip 7, skip 7, skip 7, skip 7, skip
  7, skip 7, skip 7, skip 7, skip 7, skip 7, color 0x38ba549183d82, skip 936, color 0x83a54b1e3d82, skip 383,
  skip 383, skip 383, skip 479, skip 387, skip 399, skip 1600, skip 407, skip 1608, skip 503, color
  0x280a54b1db802, skip 1704, color 0x508254b1e3802], skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7,
  skip 7, skip 7, skip 7, branch [skip 383, skip 383, skip 383, skip 479, skip 387, skip 483, skip 399, skip
  1600, skip 495, skip 651, skip 407, skip 668, skip 503, skip 765, skip 651], skip 936, branch [skip 383, skip
  383, skip 383, skip 479, skip 483, skip 399, skip 1600, skip 495, skip 1696, skip 407, skip 503, color
  0x2d825489db802, skip 1704], branch [skip 383, skip 383, skip 383, skip 479, skip 387, skip 399, skip 1600,
  skip 495, color 0x481e0d558a601, skip 407, skip 1608, color 0x101a8d558a281, skip 1704], skip 383, skip 383,
  skip 383, skip 479, skip 387, skip 483, skip 399, skip 1600, skip 495, branch [skip 407, skip 1340, skip 503,
  skip 1501, skip 1411], skip 407, skip 1608, skip 503, branch [], skip 1704, branch []], branch [skip 7, skip 7,
  skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 259, skip 260, branch [skip 383,
  skip 383, skip 383, skip 479, skip 479, skip 387, skip 399, skip 660, skip 495, skip 757, skip 643, skip 407,
  skip 1608, skip 757, skip 643], skip 383, skip 383, skip 383, skip 479, skip 479, skip 387, skip 483, skip 399,
  skip 660, skip 495, skip 757, skip 643, skip 407, skip 1608, skip 503, branch [], skip 643, skip 643], skip
  928, branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7,
  skip 7, branch [skip 383, skip 383, skip 383, skip 479, skip 479, skip 399, skip 495, color 0x2a4c50318bd82,
  skip 1696, skip 407, skip 1608, color 0x141a8d050a281, skip 1704], skip 383, skip 383, skip 383, skip 479, skip
  479, skip 483, skip 399, skip 495, branch [skip 407, skip 407, skip 495, skip 1489, skip 1493], skip 1696, skip
  407, skip 1608, skip 503, branch [], skip 1704, skip 1704], branch [skip 7, skip 7, skip 7, skip 7, skip 7,
  skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 383, skip 383, skip 383, skip 479,
  skip 479, skip 387, skip 399, skip 1600, branch [skip 407, skip 407, skip 495, skip 1489, skip 1493], skip
  1696, skip 407, skip 1608, skip 503, branch [], skip 1704, branch []], skip 7, skip 7, skip 7, skip 7, skip 7,
  skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 383, skip 383, skip 383,
  skip 479, skip 479, skip 387, skip 483, skip 399, skip 1600, skip 495, branch [skip 7, skip 7, skip 7, skip
  1489, skip 1493], skip 1696, branch [skip 7, skip 7, skip 7, skip 7, skip 7], skip 7, skip 7, skip 7, skip 7,
  skip 7, skip 7]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
private def cert148_328 := need_of_pair_third (148,328) tree148_328 (by
  rw [thirdPool_eq]
  decide +kernel)

private def tree148_704 (α : Type) (skip color : Nat → α) (branch : List α → α) : α :=
  branch [skip 262, skip 800, skip 800, skip 800, branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7,
  skip 7, skip 7, skip 7, skip 7, skip 268, skip 800, skip 800, skip 800, branch [skip 383, skip 383, skip 383,
  skip 383, skip 479, skip 387, skip 387, skip 399, skip 403, skip 407, skip 800, skip 503, skip 800], skip 383,
  skip 383, skip 383, skip 383, skip 479, skip 387, skip 387, skip 483, skip 399, skip 403, skip 407, skip 800,
  skip 503, skip 1369, skip 800, skip 800], skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip
  7, skip 7, skip 7, skip 270, skip 808, skip 808, skip 808, branch [skip 383, skip 383, skip 383, skip 383, skip
  479, skip 387, skip 395, skip 491, skip 399, skip 1600, skip 495, skip 1698, skip 407, skip 411, skip 507, skip
  808], branch [skip 383, skip 383, skip 383, skip 383, skip 479, skip 387, skip 1568, skip 483, skip 399, skip
  1600, skip 495, skip 1698, skip 407, skip 1608, skip 503, skip 1704], skip 383, skip 383, skip 383, skip 383,
  skip 479, skip 387, skip 1568, skip 483, skip 1349, skip 399, skip 1600, skip 495, skip 1698, skip 407, skip
  1608, skip 503, skip 1369, skip 1704, skip 2190]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
private def cert148_704 := need_of_pair_third (148,704) tree148_704 (by
  rw [thirdPool_eq]
  decide +kernel)

private def tree148_832 (α : Type) (skip color : Nat → α) (branch : List α → α) : α :=
  branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7,
  skip 7, skip 7, skip 7, skip 7, skip 383, skip 383, skip 383, skip 383, skip 479, skip 479, skip 387, skip 387,
  skip 483, skip 399, skip 403, skip 495, skip 800, skip 407, skip 800, skip 503, skip 507, skip 800, skip 800]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
private def cert148_832 := need_of_pair_third (148,832) tree148_832 (by
  rw [thirdPool_eq]
  decide +kernel)

private def tree148_2368 (α : Type) (skip color : Nat → α) (branch : List α → α) : α :=
  branch [skip 399, skip 399, skip 483, skip 483, skip 7, skip 7, skip 7, skip 7]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
private def cert148_2368 := need_of_pair_third (148,2368) tree148_2368 (by
  rw [thirdPool_eq]
  decide +kernel)

private def tree148_2624 (α : Type) (skip color : Nat → α) (branch : List α → α) : α :=
  branch [skip 7, skip 7, skip 7, skip 495, skip 495]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
private def cert148_2624 := need_of_pair_third (148,2624) tree148_2624 (by
  rw [thirdPool_eq]
  decide +kernel)

private def tree176_328 (α : Type) (skip color : Nat → α) (branch : List α → α) : α :=
  branch [skip 15, skip 15, skip 15, skip 15, skip 99, skip 99, branch [branch [skip 255, color 0x45e4ba810a501,
  skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 255, color 0x3de4ce010a501, color 0x25e4be010a501, skip
  255, skip 255, color 0x2de4be010a501, color 0x45e4be010a501, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383], branch [skip 99, color
  0x49925030c3d82, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 263, color 0x2b2a481c33d82, color
  0x602a4c3183d82, skip 267, skip 1023, color 0x1464a6050aa01, color 0x1465a5050ca01, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 1791, skip 391, skip 391, skip 391, skip 391, skip 1791, skip 1791],
  branch [skip 99, skip 99, color 0x45613a830a501, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, color
  0x6514b9010a501, color 0x45613e048a501, color 0x25613e048a501, color 0x5613e148a501, color 0x4d613a058cd01,
  color 0x2d15ba048e501, color 0x1565ba0489501, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383], skip 99, skip 99, skip 99, skip 7, skip 7, skip 7, skip 7, skip
  7, skip 7, branch [skip 263, color 0x1e6592048ad01, color 0x4165d6048a501, skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383], branch [skip
  99, color 0x1465a6048ad01, color 0x1465d6048a501, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 1799], branch [skip 99, skip 99, color
  0x1664ca058ad01, color 0x1665d2048bd01, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383], branch [skip 99, skip 99, color 0x121cca018ad01, skip 99, skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383], skip 99,
  skip 99, skip 99, skip 99, skip 383, skip 383, skip 99, skip 99, skip 383, skip 99, skip 383, skip 99, skip
  383, skip 383, skip 99, skip 99, skip 383, skip 99], branch [skip 255, branch [skip 7, skip 7, skip 7, skip 7,
  skip 7, skip 7, skip 7, skip 255, color 0x61b312048bd01, color 0x648244d183d82, skip 255, skip 255, color
  0x41ddbe010a501, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383], branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 255,
  color 0x64333ab90a501, skip 351, skip 255, skip 255, color 0x145dbaac8a501, skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383], skip 7, skip 7,
  skip 7, skip 7, skip 7, skip 7, skip 7, skip 255, branch [skip 107, skip 255, color 0x165dba3c8ad01, color
  0x55dbe390a501, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383], branch [skip 107, skip 255, color 0x5b82448983d82, color 0x238444d083d82,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383], skip 255, skip 255, branch [skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383], skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383], branch [skip 99, branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip
  7, skip 7, skip 7, color 0x39c326048d201, color 0x53042a1218583, skip 107, skip 1023, color 0x11c5a6048d201,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 391, skip 391, skip 391, skip 391,
  skip 1791, skip 1791], branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, color
  0x645322bc8d201, skip 1119, skip 107, skip 1023, color 0x1455a2ac8d201, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 391, skip 391, skip 391, skip 391, skip 1791, skip 1791], skip 7, skip 7,
  skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, branch [skip 107, skip 107, color 0x1625ba3c8ad01, color
  0x645a5548ba01, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 1791, skip
  391, skip 391, skip 391, skip 491], branch [skip 107, skip 107, color 0x5b82540983d82, color 0x245bd548e201,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 1791, skip 391, skip 391,
  skip 391, skip 491], skip 107, skip 1023, branch [skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 483, skip 391, skip 391, skip 391, skip 391], branch [skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 483, skip 391, skip 391, skip 391, skip 391], skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 1791, skip 391, skip 391,
  skip 391, skip 391, skip 1791, skip 1791], branch [skip 99, skip 99, branch [skip 7, skip 7, skip 7, skip 7,
  skip 7, skip 7, skip 7, skip 7, skip 7, color 0x21d33a0489501, skip 107, skip 107, color 0x11d33a0489501, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383],
  branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, color 0x24513a930a501, skip 99,
  skip 99, skip 99, skip 383, skip 383, skip 99, skip 383, skip 99, skip 383, skip 383, skip 99, skip 99, skip
  383, skip 99], skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, branch [skip 107, skip
  107, color 0x2a513e118a501, skip 107, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383], skip 107, skip 107, branch [skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 107,
  skip 383, skip 383, skip 383, skip 383, skip 107, skip 107, skip 107, skip 107], skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383],
  branch [skip 99, skip 99, branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip
  7, skip 99, skip 99, skip 99, skip 383, skip 383, skip 99, skip 383, skip 99, skip 383, skip 383, skip 99, skip
  99, skip 383, skip 99], skip 99, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip
  7, skip 107, skip 107, branch [skip 383, skip 383, skip 107, skip 383, skip 383, skip 383, skip 383, skip 107,
  skip 107, skip 107, skip 107], skip 107, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383], skip 99, skip 99, skip 99, skip 99, skip
  7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip
  7, skip 383, skip 383, skip 383, skip 99, skip 99, skip 383, skip 383, skip 99, skip 99, skip 383, skip 99,
  skip 7, skip 7, skip 7, skip 7, skip 7, skip 7]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
private def cert176_328 := need_of_pair_third (176,328) tree176_328 (by
  rw [thirdPool_eq]
  decide +kernel)

private def tree176_584 (α : Type) (skip color : Nat → α) (branch : List α → α) : α :=
  branch [branch [skip 255, branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 111, skip 111, skip 256,
  color 0x2515ba0189501, skip 255, skip 255, skip 256, color 0x4195ba0489501, color 0x1195ba0489501, skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383], branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 111, skip 111, color 0x3c5b61130a501,
  skip 111, skip 255, skip 255, color 0x5ade39148a501, color 0x3dbe0c89b4582, skip 351, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383], skip
  7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 111, skip 111, skip 111, skip 111, skip 255, skip 255, branch
  [skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383], branch [skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383], skip 111, skip 111, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 111, skip 111, skip 383, skip 111, skip 111, skip 111, skip 111, skip 111,
  skip 383], branch [skip 259, branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 111, skip 111, skip
  1024, color 0x41d2260489201, skip 267, skip 1023, skip 1024, color 0x41c6250489201, color 0x11c2260489201, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 391, skip 391, skip 391, skip 391, skip
  1791, skip 1791], branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 111, skip 111, color
  0x3c53266309201, skip 111, skip 267, skip 1023, color 0x5c5622948ba01, color 0x3db38c89b4582, skip 1119, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 391, skip 391, skip 391, skip 391, skip
  1791, skip 1791], skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 111, skip 111, skip 111, skip 111, skip
  267, skip 1023, branch [skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip
  1791, skip 391, skip 391, skip 391, skip 1791], branch [skip 383, skip 383, skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 1791, skip 391, skip 391, skip 391, skip 1791], skip 111, skip 111, skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 111, skip 111, skip 1791, skip 111, skip 111,
  skip 111, skip 111, skip 111, skip 1791], branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 111,
  skip 259, skip 259, branch [skip 259, skip 276, color 0x635d2148bd01, color 0x15db266309501, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip
  383], branch [skip 259, color 0x5a3662148bd01, color 0x5d2baa2498583, skip 371, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383], skip 259,
  branch [skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383], branch [skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383], skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383], branch [skip 7, skip 7, skip 7, skip 7, skip 7,
  skip 7, skip 111, skip 111, skip 1027, branch [skip 267, skip 1044, color 0x5d325130ba01, color
  0x15d2266309201, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip
  391, skip 391, skip 391, skip 1795], branch [skip 267, color 0x5e5226148ba01, color 0x5b2dc48983d82, skip 1139,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 391, skip 391,
  skip 391, skip 1795], skip 267, branch [skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 391, skip 391, skip 391, skip 1795], branch [skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 391, skip 391, skip 391, skip 1795], branch [skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 391, skip 391, skip 391,
  skip 495], branch [skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 391, skip 391, skip 391, skip 495], skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 391, skip 391, skip 391, skip 391, skip 1795, skip 1795], branch [skip 7,
  skip 7, skip 7, skip 7, skip 7, skip 7, skip 111, skip 111, skip 111, branch [skip 267, skip 1035, color
  0x458352130bd01, color 0x159b620309501, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383], branch [color 0x1a56620489501, color 0x5a1e620489501, color
  0x5a56620189501, skip 111, skip 383, skip 383, skip 383, skip 383, skip 383, skip 111, skip 383, skip 111, skip
  111, skip 111, skip 383], branch [skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383], branch [skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383], branch [skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383],
  branch [skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383], skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383], branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 111, skip
  111, skip 111, branch [skip 267, skip 1035, color 0x3e5a8c89b4582, skip 111, skip 383, skip 383, skip 383, skip
  383, skip 383, skip 111, skip 383, skip 111, skip 111, skip 111, skip 383], skip 111, branch [skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip
  383], branch [skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383], skip 383, skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383], skip 7, skip 7,
  skip 7, skip 7, skip 7, skip 7, skip 111, skip 111, skip 111, skip 111, skip 111, branch [skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 111, skip 111, skip 383, skip 383, skip 111, skip 111,
  skip 111, skip 111, skip 111], branch [skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 111, skip 111, skip 383, skip 383, skip 111, skip 111, skip 111, skip 111, skip 111], branch [skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383], branch [skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383], skip 111, skip 111, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 111, skip 111, skip 383, skip 383, skip 111, skip 111, skip 111,
  skip 111, skip 111, skip 383]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
private def cert176_584 := need_of_pair_third (176,584) tree176_584 (by
  rw [thirdPool_eq]
  decide +kernel)

private def tree176_642 (α : Type) (skip color : Nat → α) (branch : List α → α) : α :=
  branch [skip 255, branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 255, skip 255,
  skip 255, skip 255, skip 255, skip 255, skip 255, skip 255, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 255, skip 383, skip 383, skip 255, skip 255, skip 255, skip 383, skip 255, skip 255],
  branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 255, skip 256, skip 258, skip 255,
  skip 255, skip 256, skip 256, skip 258, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383], branch [skip 7, skip
  7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 255, skip 271, skip 351, skip 255, skip 255, skip 351,
  skip 352, skip 351, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383], branch [skip 7, skip 7, skip 7, skip 7,
  skip 7, skip 7, skip 7, skip 7, skip 255, skip 271, skip 353, skip 255, skip 255, skip 353, skip 354, skip 353,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383], skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip
  7, skip 255, skip 271, branch [skip 255, skip 255, skip 369, skip 370, skip 369, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383], skip 255, skip 255, branch [skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383], branch
  [skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383],
  branch [skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383], skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
private def cert176_642 := need_of_pair_third (176,642) tree176_642 (by
  rw [thirdPool_eq]
  decide +kernel)

private def tree176_644 (α : Type) (skip color : Nat → α) (branch : List α → α) : α :=
  branch [skip 259, branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 1023,
  skip 1023, skip 267, skip 1023, skip 1023, skip 1023, skip 1023, skip 383, skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 391, skip 391, skip 391, skip 391, skip 1023, skip
  1023], branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 1024, skip 1026,
  skip 267, skip 1023, skip 1024, skip 1024, skip 1026, skip 383, skip 383, skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 391, skip 391, skip 391, skip 391, skip 1791, skip 1791],
  branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 1039, skip 1119, skip 267,
  skip 1023, skip 1119, skip 1120, skip 1119, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 391, skip 391, skip 391, skip 391, skip 1791, skip 1791], branch [skip
  7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 1039, skip 1121, skip 267, skip 1023,
  skip 1121, skip 1122, skip 1121, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 391, skip 391, skip 391, skip 391, skip 1791, skip 1791], skip 7, skip 7, skip 7,
  skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 1039, branch [skip 267, skip 1023, skip 1137, skip 1138,
  skip 1137, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 1791, skip 391, skip 391, skip 391, skip 1791], skip 267, skip 1023, branch [skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 1427, skip 391,
  skip 391, skip 391, skip 391], branch [skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 1791, skip 391, skip 391, skip 391, skip 391], branch [skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 1523,
  skip 391, skip 391, skip 391, skip 391], branch [skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 1791, skip 391, skip 391, skip 391, skip 391], skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 1791, skip 391, skip 391, skip 391, skip 391, skip 1791, skip 1791]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
private def cert176_644 := need_of_pair_third (176,644) tree176_644 (by
  rw [thirdPool_eq]
  decide +kernel)

private def tree176_648 (α : Type) (skip color : Nat → α) (branch : List α → α) : α :=
  branch [skip 259, skip 1027, branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7,
  skip 7, branch [skip 284, skip 1052, color 0x5e482cb984582, color 0x421b3a0489501, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383], skip 284, skip 1052,
  branch [skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383], branch [skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383], branch [skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383], skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383], branch [skip 7, skip 7, skip 7, skip 7, skip 7,
  skip 7, skip 7, skip 7, skip 7, skip 7, branch [skip 365, skip 1133, color 0x1e082cbc84582, color
  0x5a8e42b985582, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip
  383, skip 383], skip 379, skip 1147, branch [skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383], skip 383, skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383], branch [skip 7,
  skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, branch [skip 365, skip 1133, color
  0x12353e3c8a501, color 0x121b3e648a501, color 0x2433e148a501, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383], skip 381, skip 1149, branch [skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383], branch [skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383], branch
  [skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383],
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383], skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7,
  branch [skip 365, skip 1133, branch [skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383], skip 383, skip 383, skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383], branch [skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383], branch [skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383], branch [skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383],
  branch [skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383], skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
private def cert176_648 := need_of_pair_third (176,648) tree176_648 (by
  rw [thirdPool_eq]
  decide +kernel)

private def tree176_704 (α : Type) (skip color : Nat → α) (branch : List α → α) : α :=
  branch [branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip
  259, skip 275, skip 276, skip 357, skip 357, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383], branch [skip 7,
  skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 267, skip 1043, skip 1044,
  skip 1125, skip 1125, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 391, skip 391, skip 391, skip 391, skip 391, skip 1795], branch [skip 7, skip 7, skip 7, skip 7,
  skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 283, skip 1051, branch [skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383], branch [skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383], branch [skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383], skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383], branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip
  7, skip 7, skip 284, skip 1052, branch [skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383], skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383], branch [skip 7, skip
  7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 379, skip 1147, branch [skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383],
  branch [skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383], branch [skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383], skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383], skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip
  7, skip 7, skip 7, skip 7, branch [skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383], branch [skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip
  383], branch [skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383], skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
private def cert176_704 := need_of_pair_third (176,704) tree176_704 (by
  rw [thirdPool_eq]
  decide +kernel)

private def tree176_770 (α : Type) (skip color : Nat → α) (branch : List α → α) : α :=
  branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip
  259, skip 275, skip 276, skip 371, branch [skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 373, skip 373, skip 373, skip 373, skip 383, skip 373, skip 373], skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
private def cert176_770 := need_of_pair_third (176,770) tree176_770 (by
  rw [thirdPool_eq]
  decide +kernel)

private def tree176_772 (α : Type) (skip color : Nat → α) (branch : List α → α) : α :=
  branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7,
  skip 1043, skip 1044, skip 1139, branch [skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 391, skip 391, skip 391, skip 391], skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 391, skip 391, skip 391, skip 391, skip 391, skip 1795]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
private def cert176_772 := need_of_pair_third (176,772) tree176_772 (by
  rw [thirdPool_eq]
  decide +kernel)

private def tree176_776 (α : Type) (skip color : Nat → α) (branch : List α → α) : α :=
  branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7,
  skip 7, branch [skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383], branch [skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip
  383, skip 383], skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
private def cert176_776 := need_of_pair_third (176,776) tree176_776 (by
  rw [thirdPool_eq]
  decide +kernel)

private def tree176_784 (α : Type) (skip color : Nat → α) (branch : List α → α) : α :=
  branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7,
  skip 7, skip 7, branch [skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383], skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
private def cert176_784 := need_of_pair_third (176,784) tree176_784 (by
  rw [thirdPool_eq]
  decide +kernel)

private def tree176_800 (α : Type) (skip color : Nat → α) (branch : List α → α) : α :=
  branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7,
  skip 7, skip 7, skip 7, branch [skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383], skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
private def cert176_800 := need_of_pair_third (176,800) tree176_800 (by
  rw [thirdPool_eq]
  decide +kernel)

private def tree176_832 (α : Type) (skip color : Nat → α) (branch : List α → α) : α :=
  branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7,
  skip 7, skip 7, skip 7, skip 7, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
private def cert176_832 := need_of_pair_third (176,832) tree176_832 (by
  rw [thirdPool_eq]
  decide +kernel)

private def tree208_642 (α : Type) (skip color : Nat → α) (branch : List α → α) : α :=
  branch [skip 255, skip 255, skip 256, skip 95, skip 95, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7,
  skip 7, skip 255, skip 255, skip 95, skip 255, skip 255, branch [skip 383, skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 255, skip 255, skip 383, skip 383, skip 255, skip 255, skip 255, skip 383, skip
  255], branch [skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383], skip 95, skip 95, skip 383, skip 95, skip
  383, skip 95, skip 383, skip 383, skip 95, skip 95, skip 383, skip 383, skip 95, skip 95, skip 383, skip 383,
  skip 383, skip 95, skip 95, skip 383, skip 383]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
private def cert208_642 := need_of_pair_third (208,642) tree208_642 (by
  rw [thirdPool_eq]
  decide +kernel)

private def tree208_644 (α : Type) (skip color : Nat → α) (branch : List α → α) : α :=
  branch [skip 259, skip 1023, skip 1024, skip 95, skip 95, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip
  7, skip 7, skip 7, skip 1023, skip 95, skip 267, skip 1023, branch [skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 1023, skip 391, skip 391, skip 391,
  skip 391], branch [skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 1412, skip 391, skip 391, skip 391, skip 391], skip 95, skip 95, skip 383, skip 95,
  skip 383, skip 95, skip 383, skip 383, skip 95, skip 95, skip 383, skip 383, skip 95, skip 95, skip 1791, skip
  391, skip 391, skip 95, skip 95, skip 1791, skip 1791]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
private def cert208_644 := need_of_pair_third (208,644) tree208_644 (by
  rw [thirdPool_eq]
  decide +kernel)

private def tree208_770 (α : Type) (skip color : Nat → α) (branch : List α → α) : α :=
  branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip
  259, skip 259, skip 260, skip 95, skip 95, skip 383, skip 95, skip 383, skip 95, skip 383, skip 383, skip 95,
  skip 95, skip 383, skip 383, skip 95, skip 95, skip 383, skip 383, skip 383, skip 95, skip 95, skip 383, skip
  383]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
private def cert208_770 := need_of_pair_third (208,770) tree208_770 (by
  rw [thirdPool_eq]
  decide +kernel)

private def tree208_772 (α : Type) (skip color : Nat → α) (branch : List α → α) : α :=
  branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7,
  skip 1027, skip 1028, skip 95, skip 95, skip 383, skip 95, skip 383, skip 95, skip 383, skip 383, skip 95, skip
  95, skip 383, skip 383, skip 95, skip 95, skip 383, skip 391, skip 391, skip 95, skip 95, skip 391, skip 1795]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
private def cert208_772 := need_of_pair_third (208,772) tree208_772 (by
  rw [thirdPool_eq]
  decide +kernel)

private def tree208_776 (α : Type) (skip color : Nat → α) (branch : List α → α) : α :=
  branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7,
  skip 7, branch [skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383], branch [skip 383, skip 103, skip 383, skip 103, skip 383, skip
  103, skip 383, skip 383, skip 383, skip 383, skip 103, skip 103, skip 103, skip 103], branch [skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip
  383, skip 383], skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
private def cert208_776 := need_of_pair_third (208,776) tree208_776 (by
  rw [thirdPool_eq]
  decide +kernel)

private def tree208_784 (α : Type) (skip color : Nat → α) (branch : List α → α) : α :=
  branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7,
  skip 7, skip 7, skip 103, branch [skip 383, skip 103, skip 383, skip 103, skip 383, skip 103, skip 383, skip
  383, skip 383, skip 383, skip 103, skip 103, skip 103, skip 103], skip 383, skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip
  383, skip 383]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
private def cert208_784 := need_of_pair_third (208,784) tree208_784 (by
  rw [thirdPool_eq]
  decide +kernel)

private def tree648_784 (α : Type) (skip color : Nat → α) (branch : List α → α) : α :=
  branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, branch [skip
  11, skip 11, branch [skip 383, skip 383, skip 383, skip 383, skip 383, skip 11, skip 11, skip 15, skip 15, skip
  11, skip 11], branch [skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 15, skip 15,
  skip 15, skip 15], branch [skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 15, skip
  15, skip 15, skip 15], skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 15,
  skip 15, skip 15, skip 15, skip 15, skip 383], branch [skip 11, skip 11, branch [skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 27, skip 27, skip 27, skip 27], branch [skip 383, skip 103, skip
  383, skip 383, skip 103, skip 383, skip 103, skip 383, skip 383, skip 103, skip 103], skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip
  383], branch [skip 11, skip 11, branch [skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 27, skip 27, skip 27, skip 27], branch [skip 383, skip 107, skip 383, skip 383, skip 383, skip 107, skip
  107, skip 383, skip 383, skip 107, skip 107], skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383], skip 11, skip 11, branch [skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 27, skip 27, skip 27, skip 27, skip
  27, skip 383], branch [skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383], skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
private def cert648_784 := need_of_pair_third (648,784) tree648_784 (by
  rw [thirdPool_eq]
  decide +kernel)

private def tree648_800 (α : Type) (skip color : Nat → α) (branch : List α → α) : α :=
  branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 15, branch
  [skip 11, skip 11, branch [skip 383, skip 99, skip 383, skip 383, skip 103, skip 11, skip 11, skip 15, skip 15,
  skip 11, skip 11], branch [skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 15, skip
  15, skip 15, skip 15], skip 99, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 15, skip 15, skip 15, skip 15, skip 15, skip 383], branch [skip 11, skip 11, skip 99, branch [skip 383,
  skip 99, skip 383, skip 383, skip 383, skip 99, skip 99, skip 383, skip 99, skip 383, skip 99], skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip
  383, skip 383], skip 11, skip 11, skip 99, skip 99, skip 99, skip 383, skip 99, skip 383, skip 383, skip 383,
  skip 383, skip 99, skip 99, skip 99, skip 383, skip 99, skip 383, skip 383, skip 99, skip 99, skip 383, skip
  99]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
private def cert648_800 := need_of_pair_third (648,800) tree648_800 (by
  rw [thirdPool_eq]
  decide +kernel)

private def tree648_832 (α : Type) (skip color : Nat → α) (branch : List α → α) : α :=
  branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 15, skip
  15, branch [skip 11, skip 11, branch [skip 383, skip 383, skip 383, skip 383, skip 383, skip 11, skip 11, skip
  15, skip 15, skip 11, skip 11], branch [skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 15, skip 15, skip 15, skip 15], skip 107, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip
  383, skip 383, skip 15, skip 15, skip 15, skip 15, skip 15, skip 383], skip 11, skip 11, branch [skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 27, skip 27, skip 27, skip 27, skip 27,
  skip 383], branch [skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383], skip 123, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
private def cert648_832 := need_of_pair_third (648,832) tree648_832 (by
  rw [thirdPool_eq]
  decide +kernel)

private def tree648_1288 (α : Type) (skip color : Nat → α) (branch : List α → α) : α :=
  branch [skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 11, skip 11, skip 11, skip 15, skip
  15, skip 15, skip 383, skip 11, skip 11, skip 11, skip 11]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
private def cert648_1288 := need_of_pair_third (648,1288) tree648_1288 (by
  rw [thirdPool_eq]
  decide +kernel)

private def tree648_1296 (α : Type) (skip color : Nat → α) (branch : List α → α) : α :=
  branch [skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 15, skip
  15, skip 15, skip 383, skip 15, skip 15, skip 15, skip 15]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
private def cert648_1296 := need_of_pair_third (648,1296) tree648_1296 (by
  rw [thirdPool_eq]
  decide +kernel)

private def tree648_1312 (α : Type) (skip color : Nat → α) (branch : List α → α) : α :=
  branch [skip 383, skip 107, skip 383, skip 383, skip 383, skip 383, skip 107, skip 107, skip 107, skip 15, skip
  15, skip 15, skip 383, skip 15, skip 15, skip 15, skip 15]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
private def cert648_1312 := need_of_pair_third (648,1312) tree648_1312 (by
  rw [thirdPool_eq]
  decide +kernel)

private def tree648_1344 (α : Type) (skip color : Nat → α) (branch : List α → α) : α :=
  branch [skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 15, skip
  15, skip 15, skip 383, skip 15, skip 15, skip 15, skip 15]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
private def cert648_1344 := need_of_pair_third (648,1344) tree648_1344 (by
  rw [thirdPool_eq]
  decide +kernel)

private def tree656_832 (α : Type) (skip color : Nat → α) (branch : List α → α) : α :=
  branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip
  15, branch [skip 11, skip 11, skip 11, branch [skip 383, skip 99, skip 383, skip 383, skip 103, skip 11, skip
  11, skip 15, skip 15, skip 11, skip 11], skip 99, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 15, skip 15, skip 15, skip 15, skip 15, skip 383], skip 11, skip 11, skip 11, skip 99,
  skip 99, skip 383, skip 99, skip 383, skip 383, skip 383, skip 383, skip 99, skip 99, skip 99, skip 383, skip
  99, skip 383, skip 383, skip 99, skip 99, skip 383, skip 99]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
private def cert656_832 := need_of_pair_third (656,832) tree656_832 (by
  rw [thirdPool_eq]
  decide +kernel)

private def tree656_1296 (α : Type) (skip color : Nat → α) (branch : List α → α) : α :=
  branch [skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 11, skip 11, skip 11, skip 15, skip
  15, skip 15, skip 383, skip 11, skip 11, skip 11, skip 11]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
private def cert656_1296 := need_of_pair_third (656,1296) tree656_1296 (by
  rw [thirdPool_eq]
  decide +kernel)

private def tree656_1344 (α : Type) (skip color : Nat → α) (branch : List α → α) : α :=
  branch [skip 383, skip 107, skip 383, skip 383, skip 383, skip 383, skip 107, skip 107, skip 107, skip 15, skip
  15, skip 15, skip 383, skip 15, skip 15, skip 15, skip 15]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
private def cert656_1344 := need_of_pair_third (656,1344) tree656_1344 (by
  rw [thirdPool_eq]
  decide +kernel)

end E19InsideZeroBalanced

open E19InsideZeroBalanced

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2.H3 := by
  intro x hx
  rw [bucket3_eq] at hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cert52_194
  · exact cert52_200
  · exact cert52_672
  · exact cert52_2120
  · exact cert52_2208
  · exact cert52_2240
  · exact cert52_2688
  · exact cert82_642
  · exact cert82_644
  · exact cert84_2688
  · exact cert140_322
  · exact cert140_336
  · exact cert140_530
  · exact cert140_578
  · exact cert140_832
  · exact cert140_2208
  · exact cert140_2240
  · exact cert140_2368
  · exact cert140_2568
  · exact cert140_2576
  · exact cert140_2592
  · exact cert140_2624
  · exact cert146_328
  · exact cert146_592
  · exact cert146_704
  · exact cert146_832
  · exact cert148_328
  · exact cert148_704
  · exact cert148_832
  · exact cert148_2368
  · exact cert148_2624
  · exact cert176_328
  · exact cert176_584
  · exact cert176_642
  · exact cert176_644
  · exact cert176_648
  · exact cert176_704
  · exact cert176_770
  · exact cert176_772
  · exact cert176_776
  · exact cert176_784
  · exact cert176_800
  · exact cert176_832
  · exact cert208_642
  · exact cert208_644
  · exact cert208_770
  · exact cert208_772
  · exact cert208_776
  · exact cert208_784
  · exact cert648_784
  · exact cert648_800
  · exact cert648_832
  · exact cert648_1288
  · exact cert648_1296
  · exact cert648_1312
  · exact cert648_1344
  · exact cert656_832
  · exact cert656_1296
  · exact cert656_1344
