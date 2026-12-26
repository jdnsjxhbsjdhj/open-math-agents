import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2

/-! Check the finite inside-star colorings. -/

open OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2

namespace E19InsideZeroBalanced

private def part52_76_0 (α : Type) (skip color : Nat → α) (branch : List α → α) : α :=
  branch [branch [color 0x4015808092501, color 0x18bb42b13a480, color 0x513b0e1082501, color 0x220da91298503,
  color 0x408229129dd03, skip 99, skip 99, skip 99, skip 99, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip
  7, skip 7, skip 7, color 0x4c3a32b0bc100, color 0x8bbb4314a280, color 0x5c2b43b0ca180, color 0x42b43b0dca00,
  skip 99, skip 99, skip 99, color 0x4cc432b0da380, color 0x43b42b0ba100, skip 99, skip 99, color
  0x38c433b14a280, skip 99, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7], branch [color 0x2c1a5c3213c82, color
  0x130ba9029d203, color 0x2b4da91098203, color 0x232dc11098203, color 0x43a5c3195482, color 0x348a292298503,
  color 0x5b49a900cd203, color 0x430a292298583, color 0x131956380dc04, skip 7, skip 7, skip 7, skip 7, skip 7,
  skip 7, skip 7, skip 7, skip 7, color 0xe443b314a280, color 0x5e433ab0c2180, color 0x6433ab0c4a00, color
  0x230daca298103, color 0x64432b0ca180, color 0x542a959930085, color 0x64432b0ca100, color 0x3e4432b0ca180,
  color 0x4e4432b0d3a00, color 0x3e443b30ca280, color 0x5b0a292298603, skip 7, skip 7, skip 7, skip 7, skip 7,
  skip 7], branch [color 0xaba54324e182, color 0x2895ab9098203, skip 111, color 0x12c22d324b982, color
  0x4dd3891ab0605, color 0x1355311ad8085, color 0x129a6430cbd82, skip 111, skip 111, skip 111, skip 111, skip
  111, color 0x4158a5885181, color 0x2a9a45324bd82, color 0x3b05a90a9c203, color 0x6655129930085, skip 111, skip
  111, color 0x4d3b42b43a100, color 0x93bb4314a280, color 0x59433ab142180, color 0x1433ab144a00, color
  0x593bc2d14a300, color 0x633bb2d44a100, color 0x13bb2b142180, color 0x313bc330caa00, skip 111, skip 111, skip
  111, color 0x39443b314a280, color 0x314432d14a380, skip 111, skip 111, skip 111, skip 111, skip 111, color
  0x413bc2a94a300], branch [color 0x4615860530a01, color 0xaba4ab194582, color 0x3c158204b0d01, color
  0x34158080b2501, color 0x3415860530a01, color 0x4ac2483193d82, color 0xaca1431cbd82, skip 7, color
  0x42ca543193d82, color 0x1ac24ab213d82, color 0x54158204b0d01, color 0x62ca143183d82, color 0x4158098b2501,
  color 0x4c158205b0d01, color 0x1ac2483213d82, color 0x3aca1409cd582, color 0x44158205b0d01, color
  0x5c20860124d01, color 0xcc43b3152280, color 0x5cc33ab142180, color 0x58433ab144a00, color 0x4ac2483193d82,
  color 0x1c1582050cb01, color 0x34c302b142180, color 0x34c43b30d2a00, color 0x4aca1431cbd82, color
  0x3cc432b152180, color 0x3cc43b3152280, color 0x4c15820530e01, color 0x1aca1401cbb02, color 0x410b3ab44a100,
  color 0x44c432b152180, color 0x44c1bb3152a00, color 0x815e2650c801, color 0x43443aa94a300], branch [color
  0x21c33ab142480, color 0x410ba9029d203, color 0x1c15860530a01, color 0x50ba91298203, color 0x90ba9029d203, skip
  7, skip 7, color 0x6415e33d00a01, color 0x64158d5486201, color 0x510ba9029d203, color 0x29c42b315a480, color
  0x28ba5439ce582, color 0x38ba501a4c582, color 0x4303d1018dc04, color 0x4415e55580a01, color 0x415e22590d01,
  color 0x4cc33ab1c2100, color 0x9c43b314a280, color 0x5cac3b314a180, color 0x1ac5b314ba00, color
  0x492bc1009d203, color 0x34c33ab1c2100, color 0x4c33ab142180, color 0x31c432b0cba00, color 0x210bac8299583,
  color 0x4c33ab1c2100, color 0x5cc33ab142180, color 0x49c34ab143a00, color 0x580ba91298203, color
  0x18ba5401ce302, color 0x448b3ab1c2100, color 0x44c33ab14a180, color 0x44c1ba994b200, color 0x41a45b314ba80,
  color 0x41c43aa94a300], branch [color 0x3513609082501, color 0x5210bb1305201, color 0x5130a1301d01, color
  0x45158b1302501, color 0x2295ae1098203, skip 7, skip 7, skip 7, color 0x65158b1482501, color 0x52dda91098203,
  color 0x5158b1082181, color 0x5133a1380d01, color 0x3a95ae1098203, color 0x6155129ab0085, color
  0x45158b1582501, color 0x5158e15b2501, color 0x49c432b153a00, color 0x59ab3c314a180, color 0x1c33ab144a00,
  color 0x1295ac9098203, color 0x128da91498203, color 0x1c432b14a180, color 0x31c43b30caa00, color
  0x3c432b1ca100, color 0x39c432b14a180, color 0x61c432b14ba00, color 0x4d158b1302501, color 0x22962c9098583,
  color 0x418b3ab44a100, color 0x41c432b14a180, color 0x41c33ab15ca00, color 0x41a43b315ca80, color
  0x41c43aa94a300], branch [color 0x520da91298203, color 0x5a09a902e5203, color 0x53958a9482501, color
  0x5395820489d01, color 0xa0da91298203, skip 7, skip 7, skip 7, skip 7, color 0x5a0d291298203, color
  0x3958e1882501, color 0x4a2dc11098203, color 0xa0da91298203, color 0x4381519b0db84, color 0x20ba3439e5482,
  color 0x220d291298203, color 0x48c232b1c3900, color 0xac43b314a280, color 0xc33ab144a00, color 0x492dc22098103,
  color 0x30c33ab1c2100, color 0xc432b14a180, color 0x30c43b314aa00, color 0x1b958e1482501, color 0xc432b1ca100,
  color 0x48c33ab144a00, color 0x5a0da91298203, color 0x53b9b3b0c104, color 0xb90aa2c85301, color
  0x40c432b14a180, color 0x40c1b2994ba00, color 0x40a43b315ca80, color 0x40c43aa94a300], branch [color
  0x5c0da91298203, color 0x13c22cb183d82, color 0x2c0da91498203, color 0x340da91298203, color 0xbc264b183d82,
  skip 7, skip 7, skip 7, skip 7, skip 7, color 0x1d44514309b84, color 0x4c2dc11098203, color 0x3c0da90a98203,
  color 0x544514309b84, color 0x40da91298203, color 0x240d291298203, color 0x494232b1c3900, color 0x9443b31ca280,
  color 0x592c3b344a180, color 0x4c0da91298203, color 0x614432b1ca100, color 0x31433ab042180, color
  0x31443b30caa00, color 0x2095c29298603, color 0x384432b1ca100, color 0x2bc263b185482, color 0x5c0da91298203,
  color 0x4543d03b09904, color 0x410b3ab1c2100, color 0x440da91288203, color 0x41c33ab15ca00, color
  0x41243b31dca80, color 0x41443aa9ca300], branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, color
  0x315b8d882501, color 0xb8da92298503, color 0x2b1bd1380dc04, color 0x4315e0d882501, color 0x315e0d892501, color
  0x4cc432b153a00, color 0xa4435314a280, color 0x5a2b3c314a180, color 0x4c33ab144a00, color 0x4a443ad14a300,
  color 0x4a443ad14a300, color 0x2433ab142180, color 0x34c43b30caa00, color 0x1b15e09082501, color
  0x1d8da92298503, color 0x4a433ab142180, color 0x658dc12498283, color 0x39c43b314a280, color 0x258da94298503,
  color 0x420b3ab44a100, color 0x424432b14a180, color 0x44c1bb314aa00, color 0x44a43b215ca80, color
  0x42443aa94a300], branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, color 0x3842281a4d582, color
  0x4103d10309c04, color 0x4315bd5580a01, color 0x5b223e2100d01, color 0x3dc9a900cd203, color 0xa443b314a280,
  color 0x5a433ab142180, color 0x2443b314a280, color 0x1c0dac829c103, color 0x130da9029d203, color
  0x2433ab142180, color 0x2d89a904e5203, color 0x1b15be1500a01, color 0x5315860530a01, color 0x4a433ab142180,
  color 0x65a9c100ad203, color 0x39c43b314a280, color 0x4143d13b09804, color 0x420b3ab44a100, color
  0x42433ab14a180, color 0xb15ba2500a81, color 0x42245b314ba80, color 0x42443aa94a300], branch [skip 7, skip 7,
  skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, color 0x2d158a1581d01, color 0x45158e1582501, color
  0x5158e15b2501, color 0x224432b5cb900, color 0xa443b315ca80, color 0x622b3c315c980, color 0x2433ab144a00, color
  0x36433ab5c2100, color 0x24432b14b980, color 0x324432b0cba00, color 0x2433ab5c4900, color 0x3a4432b14b980,
  color 0x624432b14ba00, color 0x39c43b314a280, color 0x11b933b28c04, color 0x420b3ab44d900, color
  0x424432b14b980, color 0x4241b2b14ba00, color 0x42243b315ca80, color 0x43443aa94a300], branch [skip 7, skip 7,
  skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, color 0x5415820589d01, color 0x5d20860121d01, color
  0x5a4432b14ba00, color 0xa443b315ca80, color 0x5a633ab14c180, color 0x2433ab144a00, color 0x103d13b09c04, color
  0x324302b143980, color 0x324432b0cba00, color 0x1b0da92298603, color 0x3a4432b14b980, color 0x4a433ab144a00,
  color 0x3a443b315ca80, color 0x4141503009b84, color 0x420c3b344a900, color 0x42443b314a980, color
  0x4241bb314aa00, color 0x5b0da94298203, color 0x43443aa94a300], branch [skip 7, skip 7, skip 7, skip 7, skip 7,
  skip 7, skip 7, skip 7, skip 7, skip 7, color 0x162cc24a58806, color 0x3e19b13b0dc04, color 0x491bd03b09404,
  color 0x2939563b09c04, color 0x2943d63b09184, color 0x3cd5091ad8305, color 0x631bd1380dc04, color
  0x30c43b314aa00, color 0x52adc12098603, color 0x531586050a301, color 0x294264b18bd82, color 0x91bd63b09404,
  color 0x464118130db84, color 0xb10aa2d06301, color 0x28c26481bd582, color 0x294264818bd82, color
  0x411bd63b0c104, color 0x43443aa94a300], branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip
  7, skip 7, skip 7, skip 7, color 0x494232b0c3900, color 0x488a292298303, color 0x59433ab0c2180, color
  0x1433ab0c4a00, color 0x588a2ca298103, color 0x614432b0ca100, color 0x14432b0ca180, color 0x588a292298603,
  color 0x14432b0ca100, color 0x394432b0ca180, color 0x39443b30ca280, color 0x1144104309b84, color
  0x410b3ab44a100, color 0x414432b0ca180, color 0x4141bb30caa00, color 0x41243b20dca80, color 0x41443aa8ca300],
  skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, branch [color
  0xdc33ab144a00, color 0x5caa3b3154180, color 0x34c232b5c3900, color 0x4c232b143980, color 0x64c432b153a00,
  color 0x3cc232b143980, color 0x2cc232b1c3900, color 0x34c43ab953200, skip 7, skip 7, skip 7, skip 7], branch
  [color 0x30ac3b344a100, color 0xc33ab142180, color 0x30c43b314aa00, color 0xac3b344a100, color 0x2bab38b142180,
  color 0x48c33ab144a00, color 0x30c43b394a280, skip 7, skip 7, skip 7, skip 7], branch [color 0x5e433ab142180,
  color 0x35c33ab142180, color 0x35aa3b30cc180, color 0x2dab3c314a180, color 0x5c33ab142180, color
  0x4bc232b143980, color 0x35c33ab942180, skip 7, skip 7, skip 7, skip 7], branch [color 0x58433ab144a00, color
  0x30433ab144a00, color 0x5aa3b3144980, color 0x38433ab144a00, color 0x28433ab144a00, color 0x282a3b314c180,
  color 0x20443b314a280, skip 7, skip 7, skip 7, skip 7], branch [color 0x3443abdb2100, color 0x3dc328b142180,
  color 0x4dc33ab144a00, color 0x3dc43b314a280, skip 7, skip 7, skip 7, skip 7], branch [color 0x4e443ab94a300,
  color 0x3e4432b14a180, color 0x164432b14ba00, color 0x2b433ab1c2100, skip 7, skip 7, skip 7, skip 7], branch
  [color 0x384432b14a180, color 0x3b4302b142180, color 0x484232b143980, color 0x28433ab142180, skip 7, skip 7,
  skip 7, skip 7], branch [color 0x3b443b30caa00, color 0x34232b0c3900, color 0x3b4232b0c3980, color
  0x2b443b30caa00, skip 7, skip 7, skip 7, skip 7], branch [color 0x438b3ab44a100, color 0x3cc432b14a180, color
  0x43c1bb314aa00, color 0x3cc43b314a280, color 0x43c43aa94a300], branch [skip 7, color 0x384312b142180, color
  0x4041bb314aa00, color 0x38443b314a280, color 0x40443aa94a300], branch [skip 7, skip 7, color 0x43c232b14b980,
  color 0x3aab3c314a180, color 0x33c432a94a180], branch [skip 7, skip 7, skip 7, color 0x3cc33ab144a00, color
  0x434432a94ba00], branch [skip 7, skip 7, skip 7, skip 7, color 0x43c43b314a280], branch [skip 7, skip 7, skip
  7, skip 7, skip 7], skip 7, skip 7, skip 7, skip 7, skip 7, skip 7]

private def tree52_76 (α : Type) (skip color : Nat → α) (branch : List α → α) : α :=
  branch [branch [branch [color 0x2baa14524b982, color 0x3aa14524bd82, skip 2, skip 95, skip 2, skip 15, skip 15,
  skip 2, skip 15, skip 2, color 0x53d8a5884981, color 0x2baa455213c82, color 0x1baa10524bd82, skip 2, skip 95,
  skip 2, color 0x9d3b4314a280, skip 2, skip 95, skip 2, color 0x59d3c2d14a300, skip 2, skip 95, skip 2, skip 15,
  skip 2, skip 15, skip 2, color 0x31d342d14a380, skip 15, skip 2, skip 15, skip 2, skip 15, color
  0x41d3c2a94a300], skip 768, branch [skip 3, skip 3, color 0x1d3b020309501, color 0x453b0a1304d01, skip 769,
  skip 7, skip 7, skip 15, skip 15, skip 15, skip 11, skip 11, color 0x3a85a91498a03, color 0x2952931d58085,
  color 0x453b0a1584d01, skip 769, color 0x5abc2b31ca100, color 0x61b3c2b14a180, skip 769, color 0x128594949c203,
  color 0x12b5a91498203, color 0x1b43ab14a180, skip 769, skip 15, skip 15, skip 15, color 0x4d3b0a1304d01, skip
  15, skip 15, skip 15, skip 15, skip 15, color 0x50ba1283cc582], skip 2, skip 95, skip 2, skip 3, skip 3, skip
  3, skip 2, skip 3, skip 2, skip 7, skip 7, skip 7, skip 2, skip 7, skip 2, skip 3, skip 3, skip 3, skip 2, skip
  3, skip 2, branch [color 0x30e43b314a280, color 0xb43ab14a180, skip 769, color 0x1e05aca299303, color
  0x3ab3a8b142180, skip 769, color 0x5e05aca299303, skip 7, skip 7, skip 7, skip 7], skip 2, skip 95, skip 2,
  skip 3, skip 2, skip 3, skip 2, skip 15, skip 2, skip 15, skip 2, branch [skip 7, skip 2, skip 7, skip 2, color
  0x542a1403cd582], skip 3, skip 7, skip 2, skip 7, skip 2, skip 7, skip 3], (part52_76_0 α skip color branch),
  skip 95, branch [skip 3, skip 3, skip 15, skip 15, branch [color 0x283a155184482, color 0x5acc2b9098203, color
  0x55898201b4d01, skip 95, skip 95, skip 7, skip 7, color 0x4062145183c82, color 0x2862145183c82, skip 95, color
  0x383a155184482, color 0x283a143985482, color 0x383a155184482, color 0x430bb13829c04, skip 95, skip 95, color
  0x283a155184482, skip 95, color 0x503a145186482, color 0x31dc3b344a100, skip 95, skip 95, color
  0x583a155184482, color 0x49843b344a100, skip 95, skip 95, color 0x560bb13b29c04, color 0x183a155184482, color
  0x41dc3b344a100, skip 95, skip 95, color 0x3e2145183c82, color 0x503a143985482], branch [color 0x21cc3b3152480,
  color 0x414bc2829d203, color 0x54098601b4a01, skip 95, skip 95, skip 7, skip 7, skip 7, color 0x6409e33d04a01,
  skip 95, color 0x409e09d04a01, color 0x283a143985482, color 0x38ba501814482, color 0x450b810329c04, skip 95,
  skip 95, color 0x5043ac9298203, skip 95, color 0x1143ac829d203, color 0x35cc3b31d2100, skip 95, skip 95, color
  0x214bc2829d583, color 0x5c843b31ca100, skip 95, skip 95, color 0x560bb10329c04, color 0x18ba540196482, color
  0x45cc3b31d2100, skip 95, skip 95, color 0x10d291d30085, color 0x50ba540196482], branch [color 0x5ac5ab9498203,
  color 0x3209bb1384a01, color 0x509e31182501, color 0x4509e31302501, color 0x10aa12b183c82, skip 7, skip 7, skip
  7, skip 7, color 0x518de31482501, color 0x18b609502181, color 0x18cbb1382501, color 0x182a12bc84582, color
  0x3baa128984482, color 0x4509e31582501, color 0x5218a15b4d01, color 0x29d43b314a180, color 0x12c5ac9498203,
  color 0x6509b61182501, color 0x1d43b314a180, color 0x31dc3b30d4a00, color 0x3d43b31ca100, color
  0x49dc3b3152180, color 0x49dc3b3154a00, color 0x4d09e31302501, color 0x18aa1281cbd82, color 0x9b0e21504b01,
  color 0x41d43b314a180, color 0x9a30a1504a81, color 0x28ba1281cc582, color 0x50aa12b984482], skip 95, branch
  [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, color 0x4dc1aba2c8503, color 0xdcc2ba298503, color
  0x30bb139adc04, skip 95, skip 95, color 0x4dc5aba298303, skip 95, color 0x15cc2ba298503, color 0x5b45aba298503,
  skip 95, skip 95, color 0x503b291d02085, color 0x2cca145183d82, skip 95, skip 95, color 0x35c5ab9298203, color
  0x25c5abc298503, color 0x45cdaba298503, skip 95, skip 95, color 0x5dc5aba298303, color 0x425c3ca952300], branch
  [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, color 0x410bb10329c04, color 0x410b810329c04, skip 95,
  skip 95, color 0x55c9ac82c5a03, skip 95, color 0x1445ac829d203, color 0x510b810329c04, skip 95, skip 95, color
  0x4309be1504a01, color 0x5309860534a01, skip 95, skip 95, color 0x953b10309c04, color 0x4333d30409904, color
  0x110bb10329c04, skip 95, skip 95, color 0x3c82181240e06, color 0x130bd101adc04], branch [skip 7, skip 7, skip
  7, skip 7, skip 7, skip 7, skip 7, skip 7, color 0x2d09e21184d01, color 0x4509e21584d01, color 0x521e2158cd01,
  color 0x1b0de21534801, color 0x2a5c3b3154980, color 0x6509b21184d01, color 0x5a5c3b3104980, color
  0x325c3b30d4a00, color 0x1c4dc2a298603, color 0x4a5c3b3154980, color 0x4a5c3b3154a00, color 0x1d09e21034d01,
  color 0x25cc2cc298583, color 0x45cc62a298583, color 0x425c3b3154980, color 0x4259c3314ba00, color
  0x444dc2da98203, color 0x2c8389052a305], branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip
  7, skip 7, skip 103, color 0x5d09820194d01, color 0x2501e3018cd01, color 0x2a043b3154980, color
  0x65098201b4d01, color 0x2043b3154980, color 0x32043b30d4a00, color 0x4009e21184d01, color 0x4a043b3154980,
  color 0x4a043b3154a00, color 0x953b13b09c04, color 0xd098201b3d01, color 0xb1d82050cb01, color 0x42043b3154980,
  color 0x4201bb314c200, color 0xd01e2018cd01, color 0x514a5c0193c82], skip 95, skip 95, skip 7, skip 7, skip 7,
  skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, branch [color 0x4d35aca298303, color
  0xd43b314a180, color 0x32dc3b30d4a00, color 0x51b582050cb01, color 0x4ad338b142180, color 0x48dc3b3154a00,
  color 0x5d45aca298303, skip 7, skip 7, skip 7, skip 7], skip 95, branch [color 0x194c2ca298583, color
  0x4ddb38b142180, color 0x4ddc3b3154a00, color 0x314c2c9298203, skip 7, skip 7, skip 7, skip 7], branch [color
  0x4609b21184d01, color 0x4b5c3b3152180, color 0x135c3b3154a00, color 0x2b5c3b31ca100, skip 7, skip 7, skip 7,
  skip 7], skip 95, skip 95, branch [color 0x1663b12b09c04, color 0x43dc3b314a180, color 0x44d9c3314ba00, color
  0x5a4dc2c298303, color 0x124dc2c298603], branch [skip 7, skip 103, color 0x4481bb314c200, color 0xd01e2050cb01,
  color 0x420bb139ac604], skip 95, skip 95, branch [skip 7, skip 7, skip 7, skip 7, color 0x503a143985482],
  branch [skip 7, skip 7, skip 7, skip 7, skip 7], skip 7, skip 7, skip 7, skip 7, skip 7, skip 7], skip 3, skip
  3, skip 3, skip 15, skip 15, skip 15, branch [branch [skip 7, skip 7, skip 7, color 0x413a2c524bd82, color
  0x655dbb3b00a01, color 0x613a2c09cbd82, skip 95, skip 95, color 0x521b3ca942580, color 0x383a281a4c582, color
  0x393a2c0a4d582, skip 95, skip 95, color 0x4d1a433453900, color 0x49aa2c514bd82, color 0x5a1c3b344a100, skip
  95, skip 95, color 0x483a28524bd82, color 0x321c3b344a100, skip 95, skip 95, color 0x1b50b91385201, color
  0x21c3b344a100, skip 95, skip 95, color 0x435dbe3d00a01, color 0x421c3b344a100, skip 95, skip 95, color
  0x5db1ab90e0203, color 0x293a2c524b802], branch [skip 7, skip 7, skip 7, skip 15, color 0x655b091303d01, color
  0x45dc2909d203, color 0x555de11480d01, color 0x5dac2b9098203, color 0x55d891086181, color 0x55db91380d01, color
  0x648b891930285, color 0x42dab9098203, color 0x242d2b9098203, color 0x221c3b3454900, color 0x135de21530801,
  color 0x5a1c3b345c900, color 0x29e43b314a180, color 0x21c3b315ca00, color 0x361c3b344a100, color
  0x142dab9098203, color 0x321c3b30dca00, color 0x21c3b345c900, color 0x498c3b315a180, color 0x4a143b31dca00,
  color 0x4133d038a9904, color 0x421c3b345c900, color 0x442dab9098203, color 0x4219c3314ba00, color
  0xd5de11030d01, color 0x348b891d30285], branch [skip 7, skip 7, skip 7, skip 15, skip 15, color 0x35dab90e1a03,
  skip 111, color 0x64825c5203c82, color 0x59d08200b5181, color 0x4d5d820389d01, color 0x3133d13809c04, color
  0x13152398dc04, color 0x5d58860121d01, color 0x4a1a433453900, color 0x4db5ab9098203, color 0x5a1c3b345c900,
  color 0x15588204b1d01, color 0x21c3b315ca00, color 0x133d13d09c04, color 0x54ba5c50be482, color
  0x321c3b30dca00, color 0x1b2dab9098203, color 0x4a0c3b315c980, color 0x4a143b31dca00, color 0x1cba5c524b802,
  color 0x421c3b345c900, color 0x2cbcda523c002, color 0x4219c3314ba00, color 0x5db5ab9098203, color
  0x2b0b129908605], skip 95, skip 95, skip 7, skip 7, skip 7, skip 15, skip 15, skip 15, skip 15, skip 15, branch
  [color 0x30558a1884a81, color 0x4bb5ae1098203, color 0x1050e21885301, skip 95, skip 95, skip 11, skip 11, skip
  11, skip 11, skip 15, skip 15, skip 15, skip 15, color 0x485d8a1886501, skip 11, skip 11, skip 11, skip 11,
  skip 11], branch [color 0x4d1a432c53900, color 0x4aaa453a4e582, color 0x5d1c3b32ca100, skip 95, skip 95, color
  0x5055ba5b80e01, color 0x351c3b2c4a100, skip 95, skip 95, skip 15, skip 15, skip 15, skip 15, color
  0x505dba4b80e01, skip 15, skip 15, skip 15, skip 15, skip 15], branch [color 0x4a9c3b3452100, color
  0x4bb5ae1098203, color 0x5a9c3b344a100, color 0x15d0e23cb5001, color 0x29c3b315ca00, color 0x329c3b344a100,
  color 0x5b33d13d09c04, color 0x329c3b30dca00, skip 15, skip 15, skip 15, skip 15, color 0xb33d13d09c04, skip
  15, skip 15, skip 15, skip 15], branch [color 0xbbcdc0c95202, color 0x49b390380dc04, color 0x53b5ab9098203,
  color 0x13ba5c0a3d482, color 0xb825c0a05482, color 0x1b3d13d28c04, color 0x5bba0d50bc482, color
  0x309c3b295ca00, skip 15, skip 15, skip 15, skip 15, color 0x51b3d1380dc04, skip 15, skip 15, skip 15, skip
  15], skip 95, skip 95, branch [skip 1922, skip 95, skip 1922, skip 95, skip 15, skip 15, color 0x231c3b344a100,
  skip 15, skip 15, skip 15, color 0x431c3b2954a00], branch [color 0x30d43b31ca100, color 0xd43b314a180, color
  0xa9b3c315ca00, color 0xd43b31ca100, color 0x2b8b3c314a180, color 0x489b3d3144a00, color 0x5935ab9098203, color
  0x42d43b31c8900, color 0x40d43b314a180, color 0x4099b4314ba00, color 0x409c3d294a300], branch [color
  0x1535ab9098203, color 0x59c3b344a100, color 0x359a3b30cc100, skip 15, skip 111, color 0x4d9a3c3c34900, color
  0x359c3b3c4a100, color 0x59c3b344a100, color 0x459c3b344a100, color 0x4599bb344a100, color 0x459c3b32ca100],
  skip 95, skip 95, branch [skip 15, skip 15, skip 15, color 0x459c3b3448900, color 0x2433d038a9904, color
  0x4599c3314ba00, color 0x5935ab9098203], branch [skip 15, skip 15, skip 15, skip 15, skip 111, color
  0x4319c3314ba00, color 0x5b35ab9098203], skip 95, skip 95, skip 15, skip 15, skip 15, skip 15, branch [skip 15,
  skip 15, skip 15, skip 15, color 0x5935abc098203], skip 15, skip 15, skip 15, skip 15, skip 15, branch []],
  branch [skip 3, branch [skip 7, skip 7, skip 7, skip 7, color 0x65458b1303a01, color 0x42bc2949d203, color
  0x5545e21480d01, color 0x5c03c29298203, skip 11, color 0x545be1380a01, color 0x2d458e1581a01, color
  0x4545d61580a01, color 0x545e215b0d01, color 0x224dbb31cc100, color 0x43558e1035201, color 0x4a2dc331cb900,
  color 0x49acbb3142180, color 0x1adc3314ba00, color 0x35cc3b31ca100, color 0x1cc3b314a180, color
  0x321dc330cba00, color 0x23dc331cb900, color 0x59bdc3314a180, color 0x61bdc3314ba00, color 0x4583c29298203,
  color 0x45cc3b31ca100, color 0x41cc3b314a180, color 0x4249c3194ba00, color 0xd45e21030d01, color
  0x4583c29298203], branch [skip 7, skip 7, skip 7, skip 7, skip 15, color 0x61c5860530a01, skip 111, color
  0x111d3134d8085, skip 11, color 0x4bc5860509a01, color 0x59c0860533a01, color 0x41c5850530a01, color
  0x11c5860530a01, skip 1922, color 0x5545830309a01, color 0x4a2c5b31cb900, color 0x622c4b315b980, color
  0x21c4b315ba00, color 0x1313ac829c203, color 0x24c3b315c980, color 0x321c4b30dba00, color 0x11c5860530a01,
  color 0x4a3cc3315b980, color 0x4a1c4b315ba00, color 0x41c5860530a01, color 0x424c3b31dc900, color
  0x424c3b315c980, color 0x4249c3194ba00, color 0x9c5860530a01, color 0x548a5403ce582], skip 95, skip 95, skip 7,
  skip 7, skip 7, skip 7, skip 15, skip 15, skip 15, skip 15, skip 11, branch [color 0x4d4a3b29d4100, color
  0x4c83ae1298203, color 0x5d4c3b29ca100, skip 95, skip 95, skip 11, skip 11, skip 11, skip 11, skip 15, skip 15,
  skip 15, skip 15, color 0x5045be4b80a01, skip 11, skip 11, skip 11, skip 11, skip 11], branch [color
  0x22cdbb31cc100, color 0x4893ae029c203, color 0x4aacbb31c2100, color 0x4aacbb3142180, color 0x29dc3314ba00,
  color 0x32cc3b31ca100, color 0x584dbb2942180, color 0x329dc330cba00, skip 15, skip 15, skip 15, skip 15, color
  0xb33d10509c04, skip 15, skip 15, skip 15, skip 15], branch [skip 1922, color 0x2033d1398dc04, color
  0x2c3381018dc04, color 0x2853d93b09c04, color 0xb82548c84582, color 0x1d3810328c04, color 0x34c3b294a180, color
  0x631c4b28dba00, skip 15, skip 15, skip 15, skip 15, color 0x5033d1398dc04, skip 15, skip 15, skip 15, skip
  15], skip 95, skip 95, branch [skip 1922, skip 95, skip 1922, skip 95, skip 15, skip 15, skip 1922, skip 15,
  skip 15, skip 15, skip 1922], branch [color 0x30ac3b31ca100, color 0xac3b314a180, color 0x329c4b30dba00, color
  0xac3b31ca100, color 0x4bab38b142180, color 0x489c4b315ba00, color 0x5903ac9298203, color 0x44ac3b31c8900,
  color 0x40ac3b314a180, color 0x40a9c3194ba00, color 0x548a5283cc582], branch [color 0x5cac3b31ca100, color
  0x4ab39b1c2100, color 0x349c3b30ca100, skip 15, skip 111, color 0x4daa4b31c3900, color 0x34ac3b39ca100, color
  0x4ac3b31ca100, color 0x44ab39b1ca100, color 0x44a9bb31ca100, color 0x35cc3b29ca100], skip 95, skip 95, branch
  [skip 15, skip 15, skip 15, color 0x45cc3b31c8900, color 0x45cc3b314a180, color 0x35c9bb194c200, color
  0x5903ac9298203], branch [skip 15, skip 15, skip 15, skip 15, skip 111, color 0x4349bb31ca100, color
  0x43d3dcbca2907], skip 95, skip 95, skip 15, skip 15, skip 15, skip 15, branch [skip 15, skip 15, skip 15, skip
  15, skip 1792], skip 15, skip 15, skip 15, skip 15, skip 15, branch []], branch [skip 3, skip 3, branch [skip
  7, skip 7, skip 7, skip 7, skip 7, color 0x60530a1301d01, color 0x60530a1301d01, color 0x5b2d2e1498203, skip
  11, skip 11, color 0x583b0a1301d01, color 0x40530a1301d01, color 0x5950820311d01, color 0x621c3b3154a00, color
  0x5e2c3b31ca100, color 0x2e1c3b314a180, color 0x21c3b315ca00, color 0x60530a1301d01, color 0x61c3b314a180,
  color 0x321c3b30dca00, color 0x4e1c3b315a180, color 0x4a1c3b315ca00, color 0x83b0a1301d01, color
  0x830e21501b01, color 0x461c3b314a180, color 0x21d3020309281, color 0x853621309801, color 0x1315c2c298203],
  branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 15, color 0x5435e21480d01, color 0x293a62d884482, skip 11,
  skip 11, skip 99, skip 99, skip 99, color 0x34558a1304a81, color 0x2435e2100d301, color 0x61ac3b314a180, color
  0x1c358a1035281, skip 99, skip 99, skip 99, color 0x483c3b31ca100, skip 99, color 0xc530a1303d01, color
  0xc30aa1506301, skip 99, skip 99, color 0xc35e21530801, skip 99], branch [skip 7, skip 7, skip 7, skip 7, skip
  7, skip 15, skip 15, color 0x58ad2e1498203, skip 11, skip 11, color 0x59530a3b01501, color 0x4d95159d30085,
  skip 123, color 0x491a3b30d4100, color 0x591c3b30ca100, color 0x291c3b30ca180, color 0x11c3b30dca00, color
  0x1653621300d01, color 0x311c3b30ca100, color 0x11c3b30ca180, color 0x11c3b30ca100, color 0x491c3b30da180,
  color 0x9530a3b01501, color 0x411c3b30ca100, color 0x411c3b30ca180, color 0x5095c2c298203, color
  0x953626309001, color 0x1095c2c298203], skip 7, skip 7, skip 7, skip 7, skip 7, skip 15, skip 15, skip 15, skip
  11, skip 11, branch [color 0x4a9c3b315d200, color 0x25d3623809501, color 0x2a9c3b314a180, color 0x29c3b315ca00,
  skip 11, skip 11, skip 11, skip 15, skip 15, skip 15, color 0x4dd30a1303d01, skip 11, skip 11, skip 11, skip
  11], branch [color 0x2b9642a298583, color 0x53adae1318203, color 0x382bd13b09c04, color 0x2863d13b0a984, color
  0x62d30a1581d01, color 0x31c3b294a180, color 0x631c3b28dca00, skip 15, skip 15, skip 15, color 0x5495159e30085,
  skip 15, skip 15, skip 15, skip 15], branch [color 0x4a9c133153a00, color 0x592c3b31ca100, color
  0x629c3b314a180, color 0x29c3b315ca00, skip 107, skip 107, skip 107, skip 15, skip 15, skip 15, color
  0x4c53621300d01, skip 15, skip 15, skip 15, skip 15], branch [color 0x499a3b28d4100, color 0x599c3b28ca100,
  color 0x299c3b28ca180, color 0x19c3b28dca00, color 0x1055e315a0d01, color 0x319c3b28ca100, color
  0x19c3b28ca180, skip 15, skip 15, skip 15, color 0x4dd3621300d01, skip 15, skip 15, skip 15, skip 15], branch
  [skip 1922, skip 1922, skip 1922, skip 15, skip 1926, skip 15, skip 15, skip 15, skip 1934], branch [color
  0x6355e3100a501, color 0x5ab39b1c2100, color 0x359a3b30cc100, color 0x4dab39b1c2100, color 0x65aa3b31cc100,
  color 0x35ac3b39ca100, color 0x5ac3b31ca100, color 0x45ac31b1ca100, color 0x45a9bb31ca100, color
  0x2dac3b31ca100], branch [color 0x5a9c3b314a180, color 0x362b39b1c2100, color 0x329a3b30cc180, skip 15, color
  0x629a3b314c180, color 0x329c3b394a180, color 0x29c3b314a180, color 0x462c31b1ca100, color 0x429a43314b980,
  color 0x329c3b294a180], branch [color 0x581c3b315ca00, color 0x302a3b31cc100, color 0x302b39b14c200, skip 15,
  skip 15, color 0x301c3b395ca00, color 0x9d362100ba81, color 0x402c3b31ca100, color 0x401c3b314a180, color
  0x301c3b295ca00], branch [skip 15, skip 15, skip 15, color 0x412dac9498203, color 0x459c3b314a180, color
  0x512dac9498203, color 0xe55e21030d01], branch [skip 15, skip 15, skip 15, color 0x431c13314a180, color
  0x52adc64118203, color 0xe55b21009d01], branch [skip 15, skip 15, skip 15, skip 15, color 0x401a43314b980,
  color 0x855e21630d01], branch [skip 15, skip 15, skip 15, skip 15, skip 15, color 0x153621600a81], skip 15,
  skip 15, skip 15, branch [skip 15, skip 15, skip 15, skip 15, color 0xcb58a1635001], skip 15, skip 15, skip 15,
  skip 15, skip 15, branch []], branch [skip 3, skip 3, skip 3, skip 99, branch [skip 7, skip 7, skip 7, skip 7,
  skip 7, skip 7, skip 15, color 0x64ba4c3185582, skip 11, skip 11, skip 11, skip 99, skip 99, skip 1922, color
  0x4caa4ab143d82, color 0x5b3d820490d01, color 0x339820510a81, skip 99, skip 99, skip 99, color 0x18aa429498583,
  skip 99, color 0x143d33b09904, color 0x133d820510b01, skip 99, skip 99, color 0xb05e26510801, skip 99], skip 7,
  skip 7, skip 7, skip 7, skip 7, skip 7, skip 15, skip 15, skip 11, skip 11, skip 11, branch [skip 1922, color
  0x660d311958085, color 0x13ca5c09bd482, color 0xbca5c0985482, skip 11, skip 11, skip 11, skip 15, skip 15, skip
  15, color 0x500bd13b09c04, skip 11, skip 11, skip 11, skip 11], skip 107, branch [skip 1922, color
  0x213d8305a0d01, color 0x593d8204b0d01, color 0x5b9820510a81, skip 107, skip 107, skip 107, skip 15, skip 15,
  skip 15, color 0x493d8205b0d01, skip 15, skip 15, skip 15, skip 15], skip 1922, branch [color 0x623d860509b01,
  color 0x45bb020558e01, color 0x23d830510a81, color 0x4abc30b15a180, color 0x423d860530a81, color
  0x4a3d83030e501, color 0x10bd86050a301, color 0x2cae4b81a4582, color 0x20bd83050a281, color 0x2e0d311d58085],
  branch [color 0x65bd8204b0d01, color 0x65b88204b1d01, color 0x5b8820495281, skip 15, color 0x4aba43315c980,
  color 0x55bd8204b0e01, color 0xd858a3cb5001, color 0xdbd82048d301, color 0x20b88204b5281, color
  0x58bd8204b0d01], branch [color 0x6039820530a81, color 0x35823b31c4900, color 0x5823b3144980, skip 15, skip 15,
  color 0x483986050a281, color 0x45803b3144a00, color 0x45843b31ca100, color 0x45843b314a180, color
  0x2885091d02305], branch [skip 15, skip 15, color 0xe3d82050ab01, color 0x2cbe4801a4582, color 0xe3d820530a81,
  color 0x1ab421c258806], branch [skip 15, skip 15, skip 15, skip 15, color 0x11bd85050a301, color
  0x263d820509a81, color 0xe3d820509b01], branch [skip 15, skip 15, skip 15, skip 15, color 0xe3d820530a81, color
  0x83de20630d01], branch [skip 15, skip 15, skip 15, skip 15, skip 15, color 0x83d820510a81], skip 15, skip 15,
  skip 15, branch [skip 15, skip 15, skip 15, skip 15, color 0xcbd820630d01], skip 15, skip 15, skip 15, skip 15,
  skip 15, branch []], skip 95, skip 95, skip 3, skip 3, skip 3, skip 3, skip 3, skip 3, skip 7, skip 7, skip 7,
  skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 3, skip 3, skip 3, skip 3, skip 3, skip 3, branch [skip
  1922, skip 95, skip 3, skip 3, skip 15, skip 15, skip 1922, skip 3, skip 7, skip 7, skip 7, skip 3], branch
  [branch [color 0x4b2b38b142180, color 0x130c3b315ca00, skip 7, skip 7], branch [color 0x480c3b314a180, skip 99,
  skip 7, skip 7], branch [color 0x32a3b30cc100, color 0x3b2a30b0c3980, skip 7, skip 7], branch [skip 119, color
  0x4009c3314ba00, color 0x400c3b32ca100], branch [skip 7, skip 111, color 0x432b38a942180], branch [skip 7, skip
  7, color 0x430c3b295ca00], branch [skip 7, skip 7, skip 7], skip 7, skip 7, skip 7, skip 7], branch [skip 3,
  skip 99, branch [skip 15, skip 99, skip 7, skip 7], skip 15, skip 111, branch [skip 7, skip 7, color
  0x44da3b32c4900], branch [skip 7, skip 7, skip 7], skip 7, skip 7, skip 7, skip 7], skip 95, skip 95, skip 3,
  skip 3, skip 3, skip 3, skip 15, skip 15, skip 15, skip 15, branch [skip 7, skip 7, skip 7, skip 7, branch []],
  skip 3, skip 7, skip 7, skip 7, skip 7, skip 7, skip 3]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
private def cert52_76 := need_of_pair_third (52,76) tree52_76 (by
  rw [thirdPool_eq]
  decide +kernel)

private def tree52_648 (α : Type) (skip color : Nat → α) (branch : List α → α) : α :=
  branch [skip 3, skip 3, branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, branch [skip
  11, skip 11, color 0x2b9d620309501, color 0x451b620589501, color 0x121d620309501, color 0x6261bb3148a00, color
  0x20e23b31d4100, color 0x28e1be2134180, color 0xa1bb315c200, color 0x15b2ac9498203, color 0xe1bb315a180, color
  0x3261bb30dc200, skip 15, skip 15, skip 15, skip 15, skip 15, color 0x609d620309501], branch [skip 11, skip 11,
  skip 772, color 0x161d0b0321501, color 0x6521bb314c200, color 0x21623b31d4100, color 0x59623b31dc100, color
  0x3a1b6315ba00, color 0x5d31be215c300, color 0x531be2134180, color 0x3121b630dba00, color 0x4d61be3932180,
  color 0x6521be3934200, color 0xd1be20309501, color 0x41623631db900, color 0xe1b0d04a1281, color
  0x4531be295a300], branch [skip 11, skip 11, skip 772, skip 772, color 0x6221bb314c200, color 0x5623b31dc100,
  color 0x253620189301, color 0x29e23b315c180, color 0x2930159d02085, color 0x1e23b315c180, color
  0x3221bb30dc200, color 0x49e3bb315a180, color 0x221bb315c200, color 0x20d38b01a1501, color 0x10b56301a0d01,
  color 0x41e23b315c180, color 0x609d0b0321501], skip 11, skip 11, skip 772, skip 772, skip 772, branch [skip
  479, skip 479, skip 479, skip 479, skip 487, skip 487, skip 487, skip 491], skip 772, branch [color
  0x601d320309501, color 0x5e1bb315a180, color 0x25e1bb30da100, color 0x2de3b1b1da100, color 0x2593bb31da100,
  color 0xa1b62100bb01, color 0x45a193315b980, color 0x201d320309281, color 0x45e1bb32da100], branch [skip 772,
  color 0x22e1bb30da180, color 0x22e1be3932180, color 0x42e1be0132180, color 0x42a631b1db900, color
  0x1aa631b15ba00, color 0x42b1be2932180], branch [skip 772, skip 772, color 0x2861bb315a180, color
  0x4021bb3158200, color 0x99b320509281, color 0x4061bb315a180, color 0x3021bb295c200], skip 772, skip 772, skip
  772, branch [color 0x3ce1b88132180, skip 772, color 0x1ca3b1b15c200, color 0x3ae1bb315a180, skip 772], branch
  [color 0x3e21bb3158200, skip 772, color 0x4261bb315a180, color 0x3e21bb315c200, skip 772], branch [], skip 772,
  branch [], branch [], branch [], skip 772], branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7,
  skip 7, skip 15, branch [skip 11, skip 11, color 0x53ab62148bd01, color 0x56432a2c89501, color 0x46530a14b6501,
  color 0x454362148d281, color 0x364552130ca81, color 0x204352148e301, color 0x1d4362100d281, color
  0x5d31b8a15c300, color 0x31623b31dc100, color 0x3389b6315ba00, skip 15, skip 15, skip 15, skip 15, skip 15,
  color 0x4531be295a300], branch [skip 11, skip 11, color 0x1a9062b884582, color 0x5b92e46083d82, color
  0x1da944d062a03, color 0x64e1b13b0d984, color 0x324563100a501, color 0x299e3b2104180, color 0x4a9062e083d82,
  color 0x2293e2e084582, color 0x3209bb3104200, color 0x4983bb325c100, color 0x1e45631320a81, color
  0x20c50b1323d01, color 0x10c32e2d20b01, color 0x419a3b3104180, color 0x60c5631320d01], skip 11, skip 11, branch
  [skip 483, color 0x2982e4b894582, color 0x53c2ae1018a03, color 0x281e3b295a180, color 0x29bb315c200, color
  0x5bc2ae1018a03, color 0x3029bb310c200, skip 27, skip 27, skip 27, skip 27, skip 27, color 0x5bc2ae1018a03],
  branch [skip 483, skip 796, color 0x53a9462318583, color 0x4bdbe2893c582, color 0xbdbe28904582, color
  0x5b29b8895a300, color 0x30a9bb310c200, skip 796, skip 796, skip 796, skip 796, skip 796, color
  0x2b93da8ce4002], branch [skip 483, skip 1652, color 0x59a9bb30da100, color 0x2989be2932180, color
  0x1a9bb310c200, color 0x59b1b8a8da300, color 0x31a9bb30da100, color 0x39a98330da100, color 0x61a9bb310c200,
  color 0xc150b3b21501, color 0x41a9bb30da100, color 0x41a9bb310a180, color 0x2b8e62d943802], branch [skip 479,
  skip 479, skip 479, skip 479, skip 483, skip 483, skip 483, skip 483], branch [skip 1632, skip 1632, skip 1640,
  skip 1640, skip 1640, skip 1644], branch [color 0x422b32100e501, color 0x3589bb315c200, color 0x2a4362100d301,
  color 0xa4362100bb01, color 0xc356100a301, color 0xa430a102d301, color 0xc536130a501], branch [color
  0x329e30b15a180, color 0x32e1bb315a180, color 0x229e3b310a180, color 0x4a8639b9b2100, color 0x229bbb315a180,
  color 0x29e30b15a180, color 0x429e3b095a180, color 0x1a9e3b315c200, color 0x329e3b295a180], branch [color
  0x41ab0a1035281, color 0x61c3321028d01, color 0x4803bb31da100, color 0x9c362100ba81, color 0x28c30a102d301,
  color 0x1c362100d281, color 0x4029bb315c200], branch [color 0x4b03b0b1da100, color 0x65b1b8b95b200, color
  0x45b1b8895a300, color 0x4598bb315a180, color 0xc2d631320a81, color 0xc2b621030d01], branch [color
  0x31c5321328d01, color 0x9c532130bd01, color 0x9c3521530e01, color 0x9c5631320a81, color 0x9c332100e501],
  branch [color 0x4a03bb318a100, color 0x309bb315c200, color 0x9452a2b09501, color 0x4209bb315a180, color
  0x9430a1035281], branch [color 0x483b0b1da100, color 0x3c83b1b1da100, color 0x2345620309281, color
  0x3c823b31dc100, color 0x4303bb29da100], branch [color 0xac5623b09501, color 0xb4532130e281, color
  0x421bbb315a180, color 0xac3621030d01, color 0x4629bb315c200], branch [], branch [], branch [], branch [],
  branch [], branch []], branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 15, skip
  15, branch [skip 11, skip 11, color 0x1635623d90d01, color 0x5e0aae1498203, color 0x645631320d01, skip 1253,
  color 0x21923b30d4100, color 0x59923b30dc100, color 0x29963b20dc180, color 0x2958091d02605, color
  0x31923b30dc100, color 0x1923b30dc180, skip 15, skip 15, skip 15, skip 15, skip 15, color 0x60b56315a0d01],
  skip 11, skip 11, branch [skip 1253, skip 2022, color 0x2135623810b01, color 0x135623c90d01, color
  0x1935623810a81, color 0x1963623d10b01, color 0x5945623b10d01, skip 27, skip 27, skip 27, skip 27, skip 27,
  color 0x935623810d01], branch [skip 1253, skip 796, color 0x5891bb32da100, color 0x28e1be2932180, color
  0xa1bb295c200, color 0x12e36215b0d01, color 0x311bb28da180, skip 796, skip 796, skip 796, skip 796, skip 796,
  color 0x935626010d01], branch [skip 507, skip 1660, color 0x5a91bb30da100, color 0x6291bb30da180, color
  0x2a1bb3094200, color 0x10436215b0d01, color 0x6131bb28da100, color 0x3a918330da100, color 0x4a91bb30da180,
  color 0x84562130bd01, color 0x4291bb30da100, color 0x843521530a81, color 0xd43621030d01], skip 1253, branch
  [skip 1632, skip 1632, skip 1632, skip 1632, skip 1640, skip 1640, skip 1640, skip 1644], branch [color
  0x126362100d301, color 0x591bb30da100, color 0x2d93b1b0da100, color 0x591bb30da100, color 0x4591bb30da100,
  color 0xa35631020a81, color 0x3591bb28da100], branch [color 0x5a91bb30da180, color 0x629631b0da100, color
  0x29639b8b2100, color 0x291bb30da180, color 0x429631b0da100, color 0x1a9631b0dba00, color 0x3291be28b2180],
  branch [color 0x5811bb30dc200, color 0x3011bb30da100, color 0x1811bb30dc200, color 0x4811bb30da100, color
  0x2821bb310a180, color 0xa1bb315c200, color 0x4011bb30da100, color 0x4021bb3092180, color 0x3011bb28dc200],
  branch [color 0x591bb30da100, color 0x4b11b8b8b2180, color 0xc11bb30da100, color 0x45b1bb10da180, color
  0x965631320a81, color 0x963621030d01], branch [color 0x4e13b1b18a100, color 0x311bb30da100, color
  0x4311bb30da100, color 0x965631320a81, color 0x93532100e501], branch [color 0x4813b1b0da100, color
  0x4011bb30da180, color 0x4011bb30da100, color 0x1811bb30dc200, color 0x943621030d01], branch [color
  0x3811bb30da100, color 0x3813b1b0da100, color 0xb150b0321281, color 0x3811bb30da100, color 0x3011bb28da100],
  branch [color 0x491b8b8b2180, color 0x3c93b1b0da100, color 0x1ca3b1b10c200, color 0x3a91bb30da180, color
  0x44b1bb290a180], branch [], branch [], branch [], branch [], branch [], branch []], skip 7, skip 7, skip 7,
  skip 7, skip 7, skip 7, skip 7, skip 7, skip 15, skip 15, skip 15, skip 11, skip 11, branch [branch [skip 479,
  skip 479, skip 11, skip 11, skip 15, skip 15, skip 483, skip 11, skip 11, skip 11], branch [skip 1632, skip 11,
  skip 15, skip 1636, skip 11, skip 11], branch [color 0x1d81bb32da100, color 0x2a15623810b01, color
  0x650942a298583, color 0x2d39428a98203, color 0x5d0e429298203, color 0x2dc1bb32da100, color 0x3d0942c298203],
  branch [skip 11, color 0x5ab1be28b2180, skip 15, color 0x2e092a2288583, color 0x2bb1b6395a180, skip 27, color
  0x1ac639a95b200], branch [skip 11, skip 11, skip 15, skip 15, color 0x5e0c429298203, skip 27, skip 27], skip
  11, skip 11, skip 11, skip 15, skip 15, skip 15, branch [skip 11, skip 11, skip 11, color 0xce3623809501], skip
  11, skip 11, skip 11, skip 11], branch [branch [skip 479, skip 479, skip 479, skip 15, skip 15, skip 483, skip
  15, skip 15], skip 780, branch [color 0x632d63100a501, color 0x5b1bb295a180, color 0x65b1bb28da100, color
  0x42bbe289bc582, color 0x2b3942a298583, color 0x65b3bb29da100, color 0x5c1bb32d8900, color 0x2d91bb32da100,
  color 0x52b942c318203], branch [skip 780, color 0x62b1be28b2180, skip 15, color 0x4382d13b0d984, color
  0x62b1be2932180, skip 796, color 0x1ac639a95b200], branch [skip 780, skip 780, skip 15, skip 15, color
  0x6031bb295c200, skip 796, skip 796], skip 780, skip 780, skip 780, skip 15, skip 15, skip 15, branch [skip 15,
  skip 15, skip 15, color 0x9e30a1035601], skip 15, skip 15, skip 15, skip 15], branch [branch [skip 479, skip
  479, skip 479, skip 15, skip 15, skip 483, skip 15, skip 15], branch [skip 1632, skip 1632, skip 15, skip 1636,
  skip 15, skip 15], branch [color 0x634563100a501, color 0x3591bb28da100, color 0x4d93b9a9b2100, color
  0x6593bb29da100, color 0x3593bb29da100, color 0x591bb32da100, color 0xa45531020a81], branch [color
  0x5ab1be295a180, color 0x329639a9b2100, color 0x3291bb28da180, skip 15, color 0x63a9b6315a180, color
  0x3629bb395a180, color 0x4281be2932180, color 0x429639a9b2100, color 0x1ac639a934200], branch [color
  0x5829bb315c200, color 0x3011bb32da100, skip 15, skip 15, color 0x3029bb395c200, color 0x9c3d25009281, color
  0x4011bb32da100], branch [skip 15, skip 15, skip 15, color 0xc0552158ab01, color 0x35c1bb295c200, color
  0xc056215b0d01], branch [skip 15, skip 15, skip 15, color 0x364193295ba00, color 0x9c562100b501], branch [skip
  15, skip 15, skip 15, skip 15, color 0x2b11bb30dc200], skip 15, skip 15, skip 15, branch [skip 15, skip 15,
  skip 15, color 0xcc3621030d01], skip 15, skip 15, skip 15, skip 15], branch [skip 1261, branch [skip 1632, skip
  1632, skip 1632, skip 15, skip 1636, skip 15, skip 15, skip 15], branch [color 0xd99bb32da100, color
  0x5b1bb289a100, color 0x4d9bb9a8b2100, color 0x6599bb28da100, color 0x2d99bb30da100, color 0x599bb28da100,
  color 0x4599bb28da100], branch [color 0x3299be28b2180, color 0x62b1b6289a100, skip 15, color 0x6299be28b2180,
  color 0x3299be28b2180, color 0x299be28b2180, color 0x429e31a8da100], branch [color 0x5819bb28dc200, color
  0x3019bb28da100, color 0x2819bb28da180, skip 15, skip 15, color 0x2819bb30dc200, color 0x99bb295c200, color
  0x4019bb28da100, color 0x4019bb28da180], branch [skip 15, skip 15, skip 15, color 0xc19bb28da100, color
  0x4599bb28da180, color 0x5922ac9498203], branch [skip 15, skip 15, skip 15, color 0x4631bb289a100, color
  0x2b19bb30da100], branch [skip 15, skip 15, skip 15, skip 15, color 0x2819bb30da180], skip 15, skip 15, skip
  15, branch [skip 15, skip 15, skip 15, color 0x5a3942c298603], skip 15, skip 15, skip 15, skip 15], branch
  [skip 479, skip 479, skip 479, skip 479, skip 15, skip 15, skip 483, skip 15, skip 15, skip 15, skip 491],
  branch [skip 1632, skip 1632, skip 1632, skip 15, skip 1636, skip 15, skip 15, skip 15, skip 1644], branch
  [branch [color 0x2b58b9b9b2100, color 0x6593bb31dc200, color 0x1459bb315a180, color 0x228d36100a501], branch
  [color 0x1059bb315a180, color 0x4059bb315a180, color 0x1859bb315c200], branch [color 0x2b59bb310a180, color
  0x359bb30da100, color 0x43599330da180], branch [color 0x2d8b9b9b2100, color 0x1adbb1b1da100, color
  0x34dbb9a9b2100], branch [color 0x65bbb31da100, color 0x413993315a180, color 0x435bbb29da100], branch [color
  0x448b32100bd01, color 0x433993395a180, color 0x248b32100d281], branch [], branch [], branch [], branch []],
  branch [branch [skip 15, color 0x6329be3932180, color 0xb2e31b1da100, color 0x342e31995ba00], branch [color
  0x1329be3932180, color 0x42e31b1da100, color 0x342e31995ba00], branch [skip 15, color 0x329bb30da180, color
  0x432e31b0da100], skip 15, branch [color 0x629be3932180, color 0x4129be3932180, color 0x3629be2932180], branch
  [color 0x329be3932180, color 0x432e39b9b2100, color 0x3229b6395a180], branch [], branch [], branch [], branch
  []], branch [branch [skip 15, skip 15, color 0x4581bb3158a00, color 0x4581bb315a180], branch [skip 15, color
  0xe1bb2100d281, color 0x430193315a180], branch [skip 15, color 0xc1d62100ba81, color 0xe1d32100e281], skip 15,
  skip 15, branch [color 0xc9b62100ba81, color 0x4203bb31da100, color 0x4201bb315a180], branch [], branch [],
  branch [], branch []], branch [skip 15, skip 15, skip 15, branch [], branch [], branch [], branch []], branch
  [skip 15, skip 15, skip 15, branch [], branch [], branch []], branch [skip 15, skip 15, skip 15, skip 15,
  branch [], branch []], branch [skip 15, skip 15, skip 15, skip 15, skip 15, branch []], skip 15, skip 15, skip
  15, branch [skip 15, skip 15, skip 15, skip 15, branch []], skip 15, skip 15, skip 15, skip 15, skip 15, branch
  []]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
private def cert52_648 := need_of_pair_third (52,648) tree52_648 (by
  rw [thirdPool_eq]
  decide +kernel)

private def tree52_2184 (α : Type) (skip color : Nat → α) (branch : List α → α) : α :=
  branch [branch [branch [color 0x1ac0b1b15ba00], branch [skip 7], skip 7, skip 7], branch [branch [color
  0x1cb081b15ba00], branch [skip 7], skip 7, skip 7], branch [branch [skip 784], branch [skip 7], skip 7, skip
  7], branch [skip 784, skip 784, branch []], branch [skip 7, branch [], branch []], branch [skip 7, skip 7,
  branch []], branch [skip 7, skip 7, skip 7], skip 7, skip 7, skip 7, skip 7]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
private def cert52_2184 := need_of_pair_third (52,2184) tree52_2184 (by
  rw [thirdPool_eq]
  decide +kernel)

private def part84_140_0 (α : Type) (skip color : Nat → α) (branch : List α → α) : α :=
  branch [branch [color 0x43cc32b142480, skip 866, color 0x202bc62098583, color 0x431086048a501, skip 866, color
  0x1b158e1482501, color 0x23cc333142480, skip 866, color 0x33118e1482501, color 0x531082018cd01, skip 866, skip
  866, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 383, skip 1567, color
  0x530a113829c04, skip 866, skip 577, color 0x43118e1482501, color 0x4b1082048b501, skip 866, skip 866, color
  0x202bc21098303, color 0x582bc22098603, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7], branch [skip 132,
  color 0x234bde2298503, color 0x5e4bb2b142480, color 0x2da8e451b3c82, color 0x2e28b431cbd82, skip 799, color
  0x2dc0b2b183c82, skip 799, skip 799, skip 799, color 0x1450b2b1c3c82, skip 7, skip 7, skip 7, skip 7, skip 7,
  skip 7, skip 7, skip 7, skip 7, skip 383, color 0x4d2b33143a00, skip 420, skip 799, color 0x214baa2298503,
  color 0x40a0c61481d01, color 0x48a0860489d01, color 0x552bb22498583, color 0xe40b2b1cbd82, skip 799, skip 799,
  skip 7, skip 7, skip 7, skip 7, skip 7, skip 7], branch [skip 99, color 0xc8a113b29c04, color 0x43a083048e501,
  color 0x28ad643193c82, color 0x2ac565b093c82, color 0x38c52ad193c82, color 0x28c512b183c82, color
  0x204bb33142480, color 0x648a113b29c04, color 0x1ba083030cd01, color 0x28c562b193c82, skip 7, skip 7, skip 7,
  skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 383, color 0x5c4ab33053a00, skip 1567, skip 2052, skip
  1731, color 0x1ba40b1486501, color 0x4bb33542100, color 0x384bb33142180, color 0x2ad094318bc82, color
  0xcd2113b09c04, color 0x51c6291cb0085, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7], branch [color
  0x2e30ccd1c3d82, color 0x28cbb3313a480, color 0x604d8890ba501, color 0x50c9b33142480, color 0x2c40e2b183c82,
  color 0x20cd333142480, color 0x12325ab891c04, color 0x50c8820311d01, color 0x1209b63b29404, skip 7, skip 7,
  skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 383, skip 581, skip 1567, color 0x54bd322298583,
  skip 581, color 0x18240890bcd01, color 0x48a0860493501, color 0xa1a35bb29404, color 0xcd0e2b1c3d82, color
  0x28c9b33142480, color 0x5446281cb2085, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7], branch [color
  0x2a30e051c3c82, color 0x42485e029c203, color 0x2a28e051b3c82, color 0x3a28e051c3c82, color 0x2a4062b183c82,
  color 0x250e2d1c3c82, color 0x42485e029c203, color 0x54c8820309d01, color 0x62339138a9c04, skip 7, skip 7, skip
  7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, color 0x452b330cba00, color 0x5c54b330ca100, color
  0x454b330ca180, color 0xa339138a9c04, color 0x454b330ca100, color 0x4c54b3310a180, color 0x4dd4b330c3a00, color
  0x324bde1298203, color 0xa0b913b29c04, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7], branch [color
  0x2c2083048d201, color 0x5c20860489501, color 0x1c3886048a501, color 0x542086030ca01, color 0x5448820309501,
  color 0xab0e451cbd82, color 0x12c8e451b3c82, color 0x4c5083048a501, color 0x450d0204be181, color
  0x242086048bd01, color 0x641082048d181, color 0x2ab0e45183c82, color 0x5c2086048d181, color 0x4c4882058e501,
  color 0x3ab0e051cc582, color 0x3cb0e289cc582, color 0x4050c65c82501, color 0x144882058e501, skip 383, color
  0x5aca833143a00, skip 1567, color 0x6420860489d01, color 0x654082048e581, color 0x142086048d281, skip 432,
  color 0x4c2086050cd81, color 0x4c2086048d281, color 0x3d29b33142280, color 0x4c4882030e501, color
  0x442086048bd01, skip 432, color 0x145086048a501, color 0x242086048d281, color 0x2ab0e451cb802, color
  0x54b0e281cbd82], branch [skip 111, color 0x62a58b1504a01, color 0x2850e45193c82, color 0x2e4092b183c82, color
  0x22cbb33142480, color 0x2b250e1304a01, color 0x1aa083030ca01, color 0x1050e2b1c3c82, skip 7, color
  0x1acbb3313a580, color 0x2828e41c93d82, color 0x22cbb33142580, color 0x42e1a22480d01, color 0x2a3089884a01,
  color 0x3c284e049d203, color 0x3850e29c94582, color 0x3850e28994482, color 0x42a30d5584a01, color
  0x28b222496501, skip 383, color 0x4d2b33143a00, skip 1567, color 0x530991032dc04, color 0x2cbb33142180, color
  0x32cbdb310c200, color 0x1aa40b1485201, color 0x4aa083048d201, skip 1743, color 0x398a110329c04, color
  0x543e291cb0085, color 0x1e409281cbd82, color 0x12350e2c82301, skip 1743, color 0x42cbb33154200, color
  0x2e409281cbd82, color 0x56409281cbd82], branch [color 0x29c0e2d1b3c82, color 0x5348e61302501, color
  0x5348820309d01, color 0xaa8e451b3c82, skip 7, skip 7, color 0x1aa8e451b3c82, color 0x52a8e431cbd82, color
  0x2840e2b1dbc82, color 0x62508d884981, color 0x2aa8e451b3c82, color 0x3aa8e051b4482, color 0x3aa8e509b4482,
  color 0x22ad6450b3c82, color 0x3aa8e531c3c82, skip 383, color 0x14ab33143a00, skip 1567, color 0x22a8e451b3c82,
  color 0x52a8e4b1bc582, color 0x4aa8e4b1c3d02, color 0x32a8e451b3c82, color 0x42a8e451b3c82, skip 593, color
  0x42a8e451b3c82, color 0x52a8e431cbd82, color 0x1aa8e401b3c82, color 0x2ac0e489b3802, color 0x2a8e451b3c82,
  skip 593, color 0x2ad0e401b3c82, color 0x52a8e401b3c82], branch [color 0x3aa8e451b3c82, color 0x364d889082501,
  color 0x53258e1304a01, color 0x1b48820309501, color 0x434d8a1306501, skip 7, skip 7, skip 7, color
  0x6625891485181, color 0x41a5e61480d01, color 0x64d089082181, color 0x2aa8e431cbd82, color 0x3aa8e031cc582,
  color 0x3aa8e409b5482, color 0x22ace430cbd82, color 0x3dd0e2b1c3c82, color 0x4cab33143a00, skip 1567, color
  0x1e4d8a1503601, color 0x654b33142180, color 0x3654c330cba00, color 0x14a086048b501, color 0x4e54b33142180,
  color 0x54b8e6148a001, color 0x4b4d8a1306501, color 0xc0de21483d01, color 0x2ad0a401b3c82, color
  0x4654b3314a180, color 0x4654b3314ba00, color 0x2ad0e401b3c82, color 0x4354c6294a300], branch [skip 255, color
  0x2d0e451cbd82, color 0x1d9082030cd01, color 0xad0e451cbd82, color 0x12d0e451b3c82, skip 7, skip 7, skip 7,
  skip 7, color 0x2840e2d183c82, skip 255, color 0x2d40e2b9cd582, color 0x1d28e03a4c582, color 0x3bd0e289cc582,
  color 0x2544e2b8cd582, color 0x3bd0e2d1c3c82, skip 383, color 0x1cab33143a00, skip 1567, color 0x654c3331c2100,
  color 0x54c333142180, color 0x3549c330d3a00, color 0x1dbc091482501, color 0x54c3331c2100, color
  0x48d4333142180, color 0xbc0e2d1b3c82, skip 639, color 0x541b33152400, color 0x454c3331c2100, color
  0x454c333152180, color 0x4541b31953a00, skip 639, color 0x4549c42952300], branch [color 0x1d49b33142480, color
  0x2bc0e2b183c82, color 0x54398a1304d01, color 0x1c3882030cd01, color 0xac0e2b183c82, skip 7, skip 7, skip 7,
  skip 7, skip 7, color 0x439889882501, color 0x2ac0e2b183c82, color 0x3ad062b184482, color 0x3ad0e28984482,
  color 0x22c0e2b183c82, color 0x3ac0e2b183c82, skip 383, skip 1567, color 0x22c0e2b183c82, color
  0x52c562b083c82, color 0x3149c330d3a00, color 0x4c39e21480d01, color 0x49b882048b501, color 0x3ac0e2b183c82,
  color 0x5e4bc61298203, color 0x4439e23c80d01, color 0x2840e289b3802, color 0x2ad0e381b4482, color
  0x5ac0e281b3c82, color 0xc39e6648a001, color 0x5050e2b9b4002], branch [skip 7, skip 7, skip 7, skip 7, skip 7,
  skip 7, skip 259, color 0x3850e2d1cc582, color 0x10a34b9a9404, color 0x50463b1ca8085, color 0x2844bb1558085,
  skip 383, color 0x4cab33143a00, skip 1567, color 0x5b3e322298503, color 0x590a34bb11c04, color 0x25cbaa2298503,
  color 0x1b24089084d01, color 0x4b2086048b501, color 0x4650e2d1bc482, color 0x65cbaa2298503, skip 643, color
  0x30a34bc29904, color 0x45ca3ba298503, color 0x132508d084d81, color 0x55cd2bc298203, color 0x430a34bda9904,
  skip 643], branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, color 0x430a1101ab404, color
  0x3ad0e289cc582, color 0x2cc62b1d58085, color 0x490a310329c04, skip 383, color 0x35abc22498283, skip 1567,
  color 0x5b483e029d203, color 0x24d333142180, color 0x1a482e02a5583, color 0x1d240e1304a01, color
  0x352086030ca01, color 0x5a4d333142180, color 0xac0e2b1cbd82, skip 1795, color 0x1ac0e281cbd82, color
  0x2ac0e289cb802, color 0x424d333152180, color 0xd48a22305281, color 0x29c0aa814bd82, skip 1795], branch [skip
  7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, color 0x3da8e009cc582, color 0x55c63b1ca8085, color
  0x3850e2d9c3c82, skip 383, color 0x24ab33143a00, color 0x2dc4bb1928085, color 0x5e321138a9c04, color
  0x244baa2298583, color 0x34c8820309501, color 0x93211b8adc04, color 0x4d20e61304a81, color 0x288a113b29c04,
  color 0xd4c0a1303d01, color 0x2840e289cb802, color 0x11319238adc04, color 0x2840e2d9cb802, color
  0x642564bcd8806, color 0x2dc4bb052a085], branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip
  7, skip 7, color 0x4548820309d01, color 0x1548820309d01, skip 383, color 0x5a4a833143a00, skip 1567, color
  0x6548820309d01, color 0x11c882030d281, color 0x41c8820309501, color 0x4d20860309d01, color 0x49c882030d281,
  color 0x49b882030cd01, color 0x41c882030bd01, color 0xd48820309d01, color 0x1548820309d01, color
  0x21c882030d281, color 0xd4e020309d01, color 0x5140e281cbd82], branch [skip 7, skip 7, skip 7, skip 7, skip 7,
  skip 7, skip 7, skip 7, skip 7, skip 7, color 0x3a4bd65298203, skip 383, color 0x2e1a113b0c184, skip 1567,
  color 0x561a113b0dc04, color 0x261a113b0c184, color 0x1c4c0a1306501, color 0x344882030e501, color
  0x28c0e2b1cbd82, color 0x91a363b09404, color 0x18c0e281cbd82, color 0x28c4e281c8d82, color 0x28d0e481bc582,
  color 0x28c0e281dbc82, color 0x28c0e2e14b802, color 0x50c0e281cbd82], branch [skip 7, skip 7, skip 7, skip 7,
  skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 383, color 0x14ab330c3a00, skip 1567, color
  0x2150e2b1c3c82, color 0x5140e2b1bd482, color 0x1ccc0a1306501, color 0x34c882030e501, color 0x4150e2b1bc482,
  color 0x2950e2b1c3c82, color 0x1940e281b3c82, color 0x2940e281b3c82, color 0x2950e381b4482, color
  0x2940e281b3c82, color 0xb25666490801, color 0x5140e281b3c82], skip 7, skip 7, skip 7, skip 7, skip 7, skip 7,
  skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 383, branch [skip 1567, color 0x604ab33143a00, skip 1345,
  color 0x384ab33154200, color 0x5cab33143a00, color 0x284aa33143980, color 0x304ab33954200, skip 7, skip 7, skip
  7, skip 7], skip 1567, branch [color 0x4e240e1481d01, color 0x50bd322298583, color 0xa40e2b1cbd82, color
  0x3e4ab331c2100, skip 7, skip 7, skip 7, skip 7], branch [color 0x3d4d61e210806, color 0x18cd3a2298583, color
  0x2d28e3b18c482, color 0x384ab33142180, skip 7, skip 7, skip 7, skip 7], branch [color 0x19240e1485281, color
  0x492086048b281, color 0x524baa2298583, color 0x2b49c330d3a00, skip 7, skip 7, skip 7, skip 7], branch [skip
  1199, color 0x9d40e1482501, color 0x21a40e1485281, color 0x2c40e281cbd82, color 0x5440e281cbd82], branch [skip
  7, color 0x14d082048b501, color 0x24a086048b281, color 0x2cc0e281cbd82, color 0x52c0e281cbd82], branch [skip 7,
  skip 7, skip 1359, color 0x3aca333143980, color 0x3c50e281bc482], branch [skip 7, skip 7, skip 7, color
  0x4a0e66485281, color 0x50c0e281b3c82], branch [skip 7, skip 7, skip 7, skip 7, skip 1407], branch [skip 7,
  skip 7, skip 7, skip 7, skip 7], skip 7, skip 7, skip 7, skip 7, skip 7, skip 7]

private def part84_140_1 (α : Type) (skip color : Nat → α) (branch : List α → α) : α :=
  branch [branch [color 0x43c32b142480, skip 38, color 0x5e43b2b13a480, color 0x4c3c02b142480, color
  0x4c3c32b142480, skip 38, color 0xc39b2b142480, skip 38, skip 38, color 0x5483b62098503, skip 38, skip 7, skip
  7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 383, skip 383, skip 38, skip 577, skip 38,
  color 0x43c32b142180, skip 38, color 0x3c3c32b142480, skip 38, color 0x6083b52298583, color 0x3c1432b4c3a00,
  skip 38, skip 38, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7], skip 866, branch [color 0x2283b62098583,
  color 0x40309a018cd01, skip 866, color 0x2da5643083c82, color 0x38309a018cd01, skip 866, color 0x243c333052480,
  skip 866, color 0x2c03b62098583, skip 866, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip
  7, skip 383, skip 1567, skip 577, skip 1567, skip 577, color 0x6282b4a098583, color 0x3c3c033052100, skip 866,
  skip 866, color 0x3283b61098203, color 0x529c8b1902285, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7], branch
  [color 0x44b1820138d01, skip 866, color 0x1a03c620c8583, color 0x3cb086010a501, skip 866, color
  0x24bc3330c2480, skip 866, color 0x531082018cd01, skip 866, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7,
  skip 7, skip 7, skip 7, skip 383, skip 1567, skip 577, skip 1958, skip 866, color 0x6202c4a098583, color
  0x3dbc0330c2100, skip 866, skip 866, color 0x3203c61098203, color 0xde2113b29c04, skip 7, skip 7, skip 7, skip
  7, skip 7, skip 7], branch [color 0x2d4083050ca01, skip 786, color 0x3c3082048e501, color 0x2ca8e55203982,
  color 0x50418a1304d01, color 0xa80ccd263d82, color 0x3641820138d01, color 0x2280e55213c82, color
  0x2d28e40a03c82, color 0x1a80e5525bc82, color 0x2d18e28a03c82, color 0x54318204b8d01, color 0x2d3c033142480,
  color 0x4c3082058cd01, color 0x1ca8655203d82, color 0x4309a5984d01, color 0x443082058cd01, color 0x30c2590cd01,
  skip 383, skip 383, skip 1567, skip 577, skip 1567, color 0x62bc055142300, color 0x353c02b042180, skip 577,
  skip 432, color 0x4a80cd5263d82, color 0x3ad4033143a00, color 0x3c1833152280, color 0x4d4082030ce01, color
  0x1ca8e55203b02, skip 432, color 0x453c02b152180, color 0x453c033152a00, color 0x453a033143a80, color
  0x453c02a942300], skip 866, branch [color 0x4aa8e43203c82, color 0x24bc033142480, skip 866, color
  0x4183c2a0c8583, skip 866, skip 7, skip 7, color 0x44bde5298a03, color 0x52a8e40983c82, skip 866, color
  0x318898bcd01, skip 866, color 0x983c622c8583, color 0x3aa8e40a05482, skip 866, skip 866, skip 383, skip 1567,
  skip 577, skip 1567, color 0x51b191380dc04, skip 866, skip 577, color 0x5183c2a0c8583, skip 866, color
  0x3183c610c8203, color 0x301caa9ab2085, color 0x1a80e4024bd82, color 0x2e28cc0a03d82, skip 866, skip 866, color
  0x2a80e4024bd82, color 0x5280e4024bd82], branch [color 0x2ca0e2b183c82, skip 866, color 0x24bc333142480, skip
  866, color 0x51b082018cd01, skip 866, skip 7, skip 7, skip 7, color 0x2aa0e58983c82, skip 866, color
  0x1b5089084981, skip 866, color 0x1aa064b483d82, color 0x3aa564b480d82, skip 866, skip 866, skip 383, skip
  1567, skip 577, skip 1567, color 0x663cb33452100, skip 866, skip 577, color 0x63cb33452100, skip 866, color
  0x1e358a153c801, color 0x4e318a1504e01, color 0x63cb33152400, color 0x463cb33452100, skip 866, skip 866, color
  0x9b58a153c801, color 0x433cc42952300], branch [color 0x1839b33142480, color 0x523086038ca01, color
  0x489baa9ab2085, color 0x453882030cd01, color 0x353882010cd01, skip 7, skip 7, skip 7, skip 7, color
  0x53b086048a501, color 0x3b1889882501, color 0x4d3082038cd01, color 0x1a9862ba05482, color 0x3ab8e28985482,
  color 0x43b082058cd01, color 0x13b082058cd01, skip 383, skip 383, skip 577, skip 1567, color 0x603c3331c2100,
  color 0x3c333142180, skip 577, color 0x2561b03b29404, color 0x1d03c610c8203, color 0x3841b33153a00, color
  0x4d3882030cd01, color 0x39b33152400, color 0x403c3331c2100, color 0x403c333152180, color 0x4039b31953a00,
  color 0x2c80e281cbd82, color 0x4039c42952300], skip 866, branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip
  7, skip 259, color 0x2a38333142480, color 0x2b62113829c04, color 0x123c332842480, color 0x1a3c3328c2480, skip
  383, skip 383, skip 1567, skip 577, skip 1567, color 0x623c3334c2100, color 0x23c333142180, skip 577, color
  0x3a3c333142480, color 0x3a3c0334c2100, color 0x2e28e55203c82, color 0x3cd4333143a00, skip 643, color
  0x4238333142480, color 0x423c3334c2100, color 0x423c333152180, color 0x44bc333153a00, color 0x423a333143c80,
  skip 643], skip 866, branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, color
  0x2b309a1184d01, color 0x43318a1584d01, color 0x5118e1324d01, skip 383, skip 383, skip 1567, skip 577, color
  0x63309a1184d01, color 0x5a3c333043980, skip 577, color 0x1c02be2098583, color 0x5402c62098583, color
  0x623c333143a00, color 0x3402c61098203, color 0x4283c4a098583, color 0x2828e58a03c82, color 0x423c333153980,
  color 0x423c333153a00, color 0xb318a153c801, color 0x1283c64098203], branch [skip 7, skip 7, skip 7, skip 7,
  skip 7, skip 7, skip 7, skip 7, skip 7, color 0x453082018cd01, skip 874, skip 383, skip 383, skip 1567, skip
  577, skip 1567, color 0x23c033143980, skip 577, color 0x153082018cd01, color 0x1d83b620c0583, color
  0x23c333143a00, color 0x1cb8820309d01, color 0x453082018bd01, color 0xb3082018cd01, color 0x423c033153980,
  color 0x423c033153a00, color 0x153082018cd01, color 0x5100e2824bd82], skip 866, skip 866, skip 7, skip 7, skip
  7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 383, skip 383, skip 1567, skip
  577, skip 1567, branch [color 0x1cb40a1183501, color 0x5083b62298583, color 0x163c333143a00, color
  0x4e3ab331c2100, skip 7, skip 7, skip 7, skip 7], skip 866, skip 577, branch [skip 1199, color 0x43bc333152180,
  color 0x463c333153a00, color 0xc318a153c801, color 0x5400e2824bd82], branch [skip 7, color 0x13bc033142180,
  skip 874, color 0x2c80e2824bd82, color 0x5280e2824bd82], skip 866, skip 866, branch [skip 7, skip 7, skip 7,
  skip 7, skip 1407], branch [skip 7, skip 7, skip 7, skip 7, skip 7], skip 7, skip 7, skip 7, skip 7, skip 7,
  skip 7]

private def part84_140_2 (α : Type) (skip color : Nat → α) (branch : List α → α) : α :=
  branch [skip 870, branch [color 0x2a4d6050c3c82, color 0x420036029c203, color 0x2a5d6030c3c82, color
  0x2cda6050c3c82, color 0x2201b638a9404, color 0x2243b61298203, color 0x2a4062b083c82, color 0x25d62d0c3c82,
  color 0x420036029c203, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 1567, color
  0x65c2b330ca180, color 0x5c2b330cba00, color 0x6243b2a298583, color 0x3c04b330ca100, color 0x4dc4b3310a180,
  color 0x4dc4b330d3a00, color 0x3243b61298203, color 0xa01913b28c04, skip 7, skip 7, skip 7, skip 7, skip 7,
  skip 7], branch [skip 111, skip 786, color 0x2cdce450cbd82, color 0x464082018cd01, color 0x1c38860309a01, color
  0x2dce450cbd82, color 0x4610820309d01, color 0x22cd645093c82, skip 786, color 0x2acd6450dbc82, color
  0x154082050c981, color 0x2cdce2d0cbd82, color 0x4450820489d01, color 0x44009a018cd01, color 0x54508d884981,
  color 0x4438820589d01, color 0x1adce050cbd82, color 0x4410820589d01, skip 383, skip 1567, color
  0x4a82b33142180, color 0x282b33143a00, skip 1567, color 0x1540820509a81, skip 432, color 0x42dd4cd0bc582, color
  0x4d00c20509a81, color 0x3d01b33142280, color 0x1c60820309d01, color 0x1cdce280cbb02, skip 432, color
  0x1540820509d81, color 0x2540820509a81, color 0x2adce450cb802, color 0x54dce280cbd82], branch [skip 111, skip
  111, color 0x385d62d093c82, color 0x22830e0531a01, color 0x28dd12b083c82, color 0x22c3b33152480, color
  0x428036049aa03, color 0x105d62b0c3c82, skip 7, skip 111, color 0x285d641893c82, color 0x22c3b33152580, color
  0x285d62e093c82, color 0x42d50b5481a01, color 0x28dd12e083c82, color 0x1982110309c04, color 0x44bb62298583,
  color 0x38dd601894482, color 0x42930a2581d01, skip 383, skip 1567, color 0x64c2b33152180, color 0x4c2b33153a00,
  skip 1567, color 0x62c3b3310d200, color 0x528034849aa03, color 0x4a80b30509a01, skip 1743, color
  0x6029361318203, color 0x53ac891958305, color 0x18dd628093c82, color 0x28dd628093c82, skip 1743, color
  0x42c3b3315d200, color 0x28dd628093c82, color 0x50dd628093c82], branch [color 0x52dce430cbd82, color
  0x2bdd6450b3c82, color 0x1aaae430cbd82, color 0x2dce430cbd82, skip 7, skip 7, color 0x1adce430cbd82, color
  0x52dce430cbd82, color 0x2adce430cbd82, color 0x2add6450b3c82, color 0x285ce2b0cbd82, color 0x3adce430cbd82,
  color 0x2adce430cbd82, color 0x1adce030cbd82, color 0x3add64b0c3d82, skip 383, skip 1567, color
  0x4942b33152180, color 0x142b33153a00, skip 1567, color 0x1ad0e4340bc82, color 0x42dce530cbd82, color
  0x42dce430cbd82, skip 593, color 0x42dce430cbd82, color 0x52dce430cbd82, color 0x1adce430cb802, color
  0x2adce430cb802, color 0x2add64b0bc002, skip 593, color 0x2adce430cb802, color 0x52dce430cb802], branch [color
  0x3ada6430cbd82, color 0x2bdce2b0cc582, color 0x2bdce430cd582, color 0x33ce32a298503, color 0x1b3d0e1301a01,
  skip 7, skip 7, skip 7, color 0x2ada6430cbd82, color 0x2adce430cbd82, color 0x46558a1481d01, color
  0x2ddd62b083c82, color 0x3adce430cbd82, color 0x638ca1581d01, color 0x1adce030cbd82, color 0x3ddd62b0c3c82,
  skip 1567, color 0x4cc2b33152180, color 0x4e42b33053a00, skip 1567, color 0x16658a1501a81, color
  0x42dca430cbd82, color 0x4e44b33152180, color 0x2bdce2b0cc582, color 0x1b658a1301d01, color 0x1adce430cb802,
  color 0x2adca430cb802, color 0x2add6400a3c82, color 0x4644b3314ba00, color 0x2adce430cb802, color
  0x52dce430cb802], branch [skip 255, color 0x2dce450cbd82, color 0x13dd62b0c3c82, skip 7, skip 7, skip 7, skip
  7, color 0x2b88e289cbd82, color 0x22dce450cbd82, color 0x285d62d083c82, skip 255, color 0x2d5ce2b8cc582, color
  0x1adce038cc582, color 0x3bdd62d0c3c82, skip 383, skip 1567, color 0x4d42b33152180, color 0x1c2b33153a00, skip
  1567, color 0x6541b330d3a00, color 0x2bdce450cbd82, color 0x3d043331c2100, color 0x48c4333152180, color
  0x2bd8e2b20bc82, skip 639, color 0x541b33152400, color 0x2bdce280cba02, color 0x2ad8e5023c482, color
  0x4541b31953a00, skip 639, color 0x4531c42952300], branch [color 0x1c81b33142480, color 0x1a38860309a01, color
  0x42cbb29061a03, color 0x4390820309d01, skip 7, skip 7, skip 7, skip 7, skip 7, color 0x43d0820489d01, color
  0x23809a018cd01, color 0x1d02113b09c04, color 0x4500ca0389d01, color 0x1adce038cc582, color 0x4390820589d01,
  skip 383, color 0x5c82b33142180, color 0x5cc1833053a00, skip 1567, color 0x6481b330c3a00, color
  0x62cbb29061a03, color 0x1d0bb612c8203, color 0x4b80e20509a81, color 0x1be0820309d01, color 0x1adce280cbd82,
  color 0x2b88e289cc002, color 0x2ac8e401bd482, color 0x4481b31953a00, color 0x2bdce280cc582, color
  0x52dce2b8cc002], branch [color 0x18c9b33142480, color 0x584bb61298203, color 0x424bb29298203, color
  0x12dd64b0c3d82, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, color 0x28dd62e483d82, color 0x1982113b09c04,
  color 0x2adce438cd582, color 0x1adce038cc582, color 0x224bb61298203, skip 383, skip 1567, color
  0x60c1b33053a00, skip 1567, color 0x64c1b330d3a00, color 0x524bb29298203, color 0x1e4bb21298583, color
  0x2c58e2b48bd82, color 0x5a4bb61298203, color 0x1adb6400cbd82, color 0x2adce400cbd82, color 0x28dd6484bc582,
  color 0x40c1b31953a00, color 0x2e5ce280cbd82, color 0x52dce438cd002], branch [color 0x1941b33052480, color
  0x1bdd2ab083c82, color 0x2dd62b083c82, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, color
  0x4089a1d84d01, color 0x2adc62b083c82, color 0x1ad862b083c82, color 0x3ac55ab083c82, skip 383, skip 1567, color
  0x4942b33052180, skip 1567, color 0x6141b33053a00, color 0x42dd62b083c82, color 0x3941833052100, color
  0x3add62b083c82, color 0x5c4bb61298203, color 0x1add62b083c82, color 0x2add62b083c82, color 0x2add6480bc582,
  color 0x4141b31853a00, color 0x2dd62b083c82, color 0x52dd62b083c82], branch [skip 7, skip 7, skip 7, skip 7,
  skip 7, skip 7, skip 7, skip 7, skip 259, color 0x185ce2d0cbd82, color 0x3b4e33a298503, skip 383, skip 1567,
  color 0x4a42b33152180, color 0x4c2b33153a00, skip 1567, color 0x234e2ba298503, color 0x632ab3a498503, color
  0x2cdce2d0cbd82, color 0x465d62d0bc482, color 0x634e2ba298503, skip 643, color 0x232bb4c498503, color
  0x434e33a298503, color 0xb550a5081d81, color 0x534e2bc298203, color 0x5dae33c318203, skip 643], branch [skip 7,
  skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, color 0x285ca818cbd82, color 0x384bb62298583,
  skip 383, skip 1567, color 0x4a52b33142180, color 0x282bb62318583, skip 1567, color 0x202bb62498283, color
  0x49bc0e1301a01, color 0x31b8860309a01, color 0x4a45333152180, color 0x28aae4348bd82, skip 1795, color
  0x32dce298cb802, color 0x29dce280cbd82, color 0x425533315a180, color 0x29aae400dbc82, color 0x29dcaa80cbd82,
  skip 1795], branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, color
  0x385d62d8c3c82, skip 383, skip 1567, color 0x4e42b33152180, color 0x242b33153a00, color 0x11e50a1304a81, color
  0x1c4bb2a298583, color 0x540bb2a298583, color 0x2858e2b48bd82, color 0x344bb29298203, color 0x42c3b4a018d83,
  color 0x444bb2a298583, color 0x28dd6004bc582, color 0x2858e2dc8b802, color 0x28dce0014bd82, color
  0x12c3b64498203], branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip
  7, skip 383, skip 1567, color 0x4942b330d2180, color 0x142b330d3a00, skip 1567, color 0x1c140a1304d01, color
  0x3410820309d01, color 0x415d62b0bc482, color 0x295d62b0c3c82, color 0x195d6280c3c82, color 0x295d6280c3c82,
  color 0x2958e4043d482, color 0x295d6280c3c82, color 0xc15626309801, color 0x515d6280c3c82], skip 7, skip 7,
  skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 383, skip 1567, branch
  [skip 1567, skip 1343, color 0x3cc2b33152180, color 0x4c2b33152180, color 0xc5d62b0bc482, color
  0x34c2b33952180, skip 7, skip 7, skip 7, skip 7], branch [skip 1567, color 0x6042b33153a00, color
  0x3802b33154200, color 0x2842b33152180, color 0x3042b3395d200, skip 7, skip 7, skip 7, skip 7], skip 1567,
  branch [color 0x4c140a1501a81, color 0x1c9082050b281, color 0x520bb62498283, color 0x2e41b330d3a00, skip 7,
  skip 7, skip 7, skip 7], branch [skip 1199, color 0x2c58e484bd582, color 0x2c58e2dc8b802, color
  0x2c5ce280cbd82, color 0x44e40a1581d01], branch [skip 7, color 0x22cd6280bc482, color 0x2c4d6280dbc82, color
  0x2c5ce280cbd82, color 0x52dce280cbd82], branch [skip 7, skip 7, skip 1359, color 0x3ac2b33152180, color
  0x3c556280bc482], branch [skip 7, skip 7, skip 7, color 0x28dce2b0cb802, color 0x52d8e2b48b802], branch [skip
  7, skip 7, skip 7, skip 7, skip 1407], branch [skip 7, skip 7, skip 7, skip 7, skip 7], skip 7, skip 7, skip 7,
  skip 7, skip 7, skip 7]

private def part84_140_3 (α : Type) (skip color : Nat → α) (branch : List α → α) : α :=
  branch [branch [skip 111, color 0x2ca0e0544bd82, color 0x2ba032b405482, color 0x544886030d201, color
  0x2c4882030e501, skip 119, color 0x52c8e00c23c82, skip 786, color 0x644882010d181, color 0x2ca0e009cbd82, color
  0x2ac8e05423c82, color 0x2aa0655403c82, color 0x45d08d884981, color 0x2aa0e0544bd82, color 0x2c48820589d01,
  color 0x444882058e501, skip 383, skip 1567, color 0x62c2b330d2180, color 0x4ac28330d3a00, skip 1958, color
  0x544b2b0d2180, skip 432, color 0x4aa0c85463d82, color 0x4d44b330d2a00, color 0x3d41b330d2280, color
  0x4c3082050ce01, color 0x1aa0e0044bb02, skip 432, color 0x4544b2b0d2180, color 0x451cb2b0d3a00, color
  0x2ca0e2d44b802, color 0x4534c2a8d2300], branch [skip 111, color 0x3840e2d213c82, color 0x22cb060530a01, color
  0x2820e2b013c82, color 0x22cbb330c2480, color 0x1ac883030d201, skip 7, color 0x154b0aad06201, skip 111, color
  0x22c3b3310a580, color 0x2820e28993c82, color 0x3020e2e413c82, color 0x2820e2e013c82, color 0x5dcbb328c2480,
  color 0x3c204e029c203, color 0x3820e28c15482, color 0x42cd0b5586201, skip 383, skip 1567, color
  0x62c3b330d2180, color 0x5c2b330d3a00, skip 1958, color 0x2c3b330d2180, color 0x1a940b1504a01, color
  0x2c3b330d2100, skip 1743, color 0x34215e1298203, color 0x5c205e029c203, color 0x1e2090044bd82, color
  0x42c3b330d2100, skip 1743, color 0x429cb330d3a00, color 0x2e2090044bd82, color 0x562090044bd82], branch [skip
  882, color 0x5bc882010e501, color 0x2ca062b403c82, color 0x2a0e4544bd82, color 0x5c201e02cda03, skip 7, skip 7,
  skip 890, color 0x2ac8e06243c82, color 0x52a0e009c3c82, color 0x32c8e06423c82, color 0x2aa0e06043c82, color
  0x4d889896501, color 0x4c239e22c8583, color 0x12c8820589d01, color 0x154882058e501, skip 1567, color
  0x64c2b330d2180, color 0x4cc28330d3a00, skip 1958, color 0x5844b330ca180, color 0x1c23daa298603, color
  0x4e2d820510a81, color 0x3423de1298203, color 0x209231b8adc04, color 0x1aa0e0044bd82, color 0x40c4b330ca100,
  color 0x44c4b330d2180, color 0x449cb330d3a00, color 0x2aa0e4644b802, color 0x52a0e0044bd82], branch [color
  0x4aa0e031cbd82, color 0x2ba0e05433c82, color 0x2a0e0344b982, color 0x5348820309d01, color 0x2a4e530cbd82, skip
  7, skip 7, skip 7, color 0x15cde26500981, color 0x2aa4e031c8d82, color 0x2ac8e03423c82, color 0x2820e2b05bc82,
  color 0x65d08d884981, color 0x2aa0e0344bd82, color 0x3aa4e03448d82, color 0x22c4e030cbd82, skip 383, skip 1567,
  color 0x6142b330d2180, color 0x142b330d3a00, skip 1958, color 0x144b330d2180, color 0x42a0e0344bd82, color
  0x3c4b330d2100, skip 593, color 0x2ba0e0344bd82, color 0x52a0e0344bd82, color 0x2a98e5344b802, color
  0x455cb330c2100, color 0x4144b330d2180, skip 593, color 0xdcde26538801, color 0x4134c528da300], branch [skip
  255, color 0x1b3082010cd01, color 0x3a4e2d0cbd82, skip 7, skip 7, skip 7, skip 7, color 0x2ba0e009cbd82, color
  0x32c8e05423c82, color 0x2840e2d203c82, skip 255, color 0x42b8a83a4d582, color 0x3ac4e05248d82, color
  0x22c26050cbd82, skip 383, skip 1567, color 0x6542b330d2180, color 0x1c2b330d3a00, skip 1958, color
  0x55c3330c2180, color 0x2bc0e0524bd82, color 0x541b330d2100, color 0x2bc0e0524bd82, color 0x4941b330d3a00, skip
  639, color 0x541b330d2400, color 0x4541b330d2100, color 0x455c3330d2180, color 0x451c3318d3a00, skip 639, color
  0x4531c428d2300], branch [color 0x1d49b330c2480, color 0x523086038ca01, color 0x43c882830a501, skip 7, skip 7,
  skip 7, skip 7, skip 7, color 0x250b913b29c04, color 0x5c23d61298203, color 0x3cd889882501, color
  0x4d5882038cd01, color 0x2bc8820589d01, color 0x43c886058a501, skip 383, color 0x4a239138a9c04, color
  0x4841b330d3a00, skip 1958, color 0x5d0a113b29c04, color 0xa219138adc04, color 0x1d23de12c8203, color
  0x4bc1b330dd200, color 0x4bb082050ce01, color 0x1aa0e001cbd82, color 0x2bc0a289cd002, color 0x2ac0e001a3c82,
  color 0x13a882050ca81, color 0x2ca0e001cbd82, color 0x13c886058a501], branch [color 0x1d49b330c2480, color
  0x4223de1298203, color 0x53c8820309d01, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, color 0x2800e2e45bc82,
  color 0x58c1b32952480, color 0x2aa0e03c4d582, color 0x3aa0e00c4d582, color 0x22bce038cd582, skip 383, skip
  1567, color 0xc1b33153a00, skip 1958, color 0x1c4b330d2180, color 0x1b940a1486501, color 0xc4b331d2100, color
  0x48c1b33153a00, color 0x5a23de1298203, color 0x1aa0e0044bd82, color 0x40c4b331d2100, color 0x41c4b330d2180,
  color 0x40d9b31953a00, color 0x2e20e0044bd82, color 0x52a0e0044bd82], branch [color 0x1949b330c2480, color
  0x3a0aab403c82, color 0x543082018cd01, color 0xaa062b403c82, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7,
  skip 7, color 0x5941b328d2480, color 0x2aa062b385482, color 0x3aa062b400c82, color 0x22c062b083c82, skip 383,
  skip 1567, color 0x6142b330d2180, skip 1958, color 0x5944b33052180, color 0x42a062b403c82, color
  0x39418330d2100, color 0x3aa062b403c82, color 0x42a062b503c82, color 0x2a0e2b403c82, color 0x4141b330d2100,
  color 0x4144b330d2180, color 0x4159b318d3a00, color 0x2a0e2b403c82, color 0x2a062b403c82], branch [skip 7, skip
  7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 259, color 0x2b4d88d881d01, color 0x434d88d886501, skip
  383, skip 1567, color 0x624ab330c2180, color 0x4a2b330c3a00, skip 1958, color 0x244b330d2180, color
  0x1b14089084d01, color 0x244b330d2100, color 0x2820e5544bd82, color 0x4924b330c3a00, skip 643, color
  0x20e2d44bd82, color 0x4244b330d2100, color 0x4244b330d2180, color 0x449cb330d3a00, color 0x2820e2d14bd82, skip
  643], branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, color 0x3820a80c4d582,
  color 0x3823de3298203, skip 383, skip 1567, color 0x2a54b330c2180, color 0x5a2b330c3a00, skip 1958, color
  0x254b330c2180, color 0x1d140e1304a01, color 0x254b330c2100, color 0x5a44b3310a180, color 0x4924b330c3a00, skip
  1795, color 0x32a0e29c4b802, color 0x4254b330c2100, color 0x4244b330d2180, color 0x459cb330d3a00, color
  0x29a0a8014bd82, skip 1795], branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7,
  skip 7, color 0x4548820309d01, skip 383, skip 1567, color 0x6242b330d3980, color 0x4a428330d3a00, color
  0x5844b330d2180, color 0x18140a1304d01, color 0x5423b62298583, color 0x4a44b330d3a00, color 0x3423b61298203,
  color 0x9cc02030bd01, color 0x4244b330d3900, color 0x4244b330d3980, color 0x421cb330d3a00, color
  0xd4d820309d01, color 0x1548820309d01], branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7,
  skip 7, skip 7, skip 7, skip 383, skip 1567, color 0x60c2b33152180, color 0x48a2b33043a00, skip 1958, color
  0x1a940a1304d01, color 0x3844b330d2100, color 0x48a4b33143a00, color 0x3423de1298203, color 0x18a0e0044bd82,
  color 0x2820e28c4b802, color 0x40c4b33152180, color 0x409cb33153a00, color 0x2824e2e0cb802, color
  0x50a0e0044bd82], skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip
  7, skip 383, skip 1567, branch [skip 1663, color 0x3e42b330d2180, color 0x642b1b0d2100, color 0x4e42b330d2180,
  color 0x3642b338d2180, skip 7, skip 7, skip 7, skip 7], branch [skip 1665, skip 1345, color 0x4842b330d3a00,
  color 0x3cc28330d2100, color 0x2842b330d2180, color 0x3022b338d4200, skip 7, skip 7, skip 7, skip 7], skip
  1958, branch [color 0x3844b330d2180, color 0x344b1b0d2100, color 0x4844b330d2180, color 0x3842b330d2180, skip
  7, skip 7, skip 7, skip 7], branch [skip 1199, color 0x43c4b330d2180, color 0x461cb330d3a00, color
  0x2c20e0044bd82, color 0x52a0e0044bd82], branch [skip 7, color 0x4044b1b0d2100, color 0x401ca330d3900, color
  0x3842b330d2100, color 0x3044b328d2100], branch [skip 7, skip 7, skip 1359, color 0x3ac2b330d2180, color
  0x3aa0e0043d482], branch [skip 7, skip 7, skip 7, color 0x3cc2b330d3a00, color 0x34c4b328d3a00], branch [skip
  7, skip 7, skip 7, skip 7, skip 1407], branch [skip 7, skip 7, skip 7, skip 7, skip 7], skip 7, skip 7, skip 7,
  skip 7, skip 7, skip 7]

private def part84_140_4 (α : Type) (skip color : Nat → α) (branch : List α → α) : α :=
  branch [skip 111, skip 786, branch [color 0x53c086030ca01, color 0x2b80c21304d01, color 0x33c082048e501, skip
  119, skip 786, skip 786, skip 786, color 0x13c082048d181, color 0x6380c62c82501, color 0x43c18604a0d01, color
  0x28d1b33142480, color 0x380c25c86501, color 0x1d28c83ce5582, color 0x3a8c25c81d01, color 0x43c082058cd01,
  color 0x13c082058cd01, skip 383, skip 383, skip 1567, color 0xa9b33143a00, skip 1567, color 0x60a9c5515a300,
  color 0xa9c5515a300, color 0x3529c330dba00, skip 432, color 0x4bc082048d281, color 0x4bc082030cd01, color
  0x43c082048bd01, skip 432, color 0xb85425480d81, color 0x40d1b29953a00, color 0x2d28cc84e3d82, color
  0x40d1c2a952300], skip 786, branch [skip 119, skip 786, skip 786, skip 786, skip 263, color 0x654086030ca01,
  color 0x654085030ca01, color 0x454086030ca01, skip 267, color 0x38450e5b04a01, color 0x1c50e5b01a01, color
  0x4580c55304a01, color 0x10450e5b04a01, skip 383, skip 383, skip 1567, color 0x622ab33142180, color
  0x52ab33143a00, skip 1567, color 0x61b0820309d01, color 0x302532b143980, color 0x154082030ca81, skip 432, color
  0x5a5532b142180, color 0x4d4086030ca01, skip 1795, color 0x454086030ba01, skip 432, color 0x425532b152180,
  color 0x254082030ca81, color 0x29c8aad14b802, skip 1795], branch [skip 119, skip 786, skip 786, skip 786, skip
  786, color 0x45060a1302d01, color 0x554082030cd01, color 0x454082030cd01, color 0x345089084981, color
  0x500c21304d01, color 0x2980c21304d01, color 0x4500c21304d01, color 0x1500c25b04d01, skip 383, skip 383, skip
  1567, color 0x622ab33143980, color 0x22ab33143a00, color 0x6180c21304d01, color 0x6500c21304d01, color
  0x1500c21304a81, color 0x5a80c21304d01, color 0x4d4082030ca81, color 0x3a51b33143a80, color 0xd040a1303d01,
  skip 432, color 0xd00c21304d01, color 0x254082030ca81, color 0xb5642150c801, color 0x412234b8a9904], branch
  [skip 119, skip 786, skip 786, skip 786, skip 786, skip 786, color 0x454082030cd01, color 0x2cd562e083c82,
  color 0x45508d884981, color 0x400c25b04d01, color 0x184ce2d0cbd82, color 0x428c25b01d01, color 0x1400c25b04d01,
  skip 383, skip 383, skip 1567, color 0x602ab33142180, color 0x2ab33143a00, skip 1567, color 0x1c3082030cd01,
  color 0x145082030ca81, skip 432, color 0x4c5082030ca81, color 0x3821b33143a80, color 0x1cd54a80e3b02, skip 432,
  color 0xc050a5304d81, color 0x245082030ca81, color 0x28c8e2d14b802, color 0x54d54a80e3d82], branch [skip 119,
  skip 786, skip 786, skip 786, skip 786, skip 786, color 0x5040e2630cd01, skip 786, color 0x5b4082050c981, color
  0x4860c25b0cd01, color 0x1928b0344bd82, color 0x394cb2b448d82, color 0x546082030cd01, skip 383, skip 383, skip
  1567, color 0x612ab330c2180, color 0x12ab330c3a00, skip 1567, color 0x1e3082030cd01, color 0x646082030cd01,
  skip 432, color 0x5cc082030cd01, color 0x3921b330c3a80, color 0x1948b2b44b802, skip 432, color 0x865425360d81,
  color 0x134082050ca81, color 0x85542630c801, color 0x164082030cd01], skip 119, skip 786, skip 786, skip 786,
  skip 786, skip 786, skip 786, skip 786, branch [skip 383, skip 383, skip 1567, color 0x62d2b33142180, color
  0x2d2b33143a00, skip 1567, color 0x1845089883601, color 0x6045089884d81, color 0x1045089884a81, skip 432, color
  0x5dc082050c981, color 0x4dc082050c981, color 0x2ad1b33142480, skip 651, color 0x4055421d83881, skip 432, color
  0xd850a5084981, color 0x20c082050c981, skip 651], skip 786, branch [skip 383, skip 383, skip 1567, color
  0x29a8c854be582, color 0x9a84cd483d82, color 0x10b63ba298583, color 0x49ad6050bcd82, color 0x1c22333091b84,
  skip 432, color 0x49a8c854e3d82, color 0x9a21138ab184, color 0x3ad1b30142280, color 0xc223331a9384, skip 432,
  color 0x5d4082058bd01, color 0x2828ccd4db802, color 0x62a4b3052e085], skip 786, branch [skip 383, skip 383,
  skip 1567, color 0x62aab33142180, color 0x2aab33143a00, skip 1567, color 0x1c4082058b501, color
  0x1400c25d04a81, skip 432, color 0x5c4082058cd01, color 0x4c4082050ca81, color 0x3ad1b33142280, color
  0x4c00c25b04d01, color 0x454082058bd01, skip 432, color 0x244082050ca81, color 0x856425d0c801], skip 786, skip
  383, skip 383, skip 1567, branch [skip 1567, skip 1663, skip 1343, skip 432, color 0x484082048d281, color
  0x362ab33942180, color 0x62ab33142180, skip 432, color 0x462aa33153980, color 0x2e2ab33142180], branch [skip
  1567, skip 1665, skip 1345, skip 432, color 0x2852b33142180, color 0x302ab33954200, color 0x402ab33140200, skip
  432, color 0x402ab33152180, color 0x282ab33143a00], skip 1567, branch [skip 432, skip 786, skip 786, color
  0x3e51b33142280, color 0x41c082050b601, color 0x51c082050b581, color 0x21c082050b281, color 0x2a48e2854bd82],
  branch [skip 432, skip 786, color 0x382ab33142180, skip 786, skip 432, color 0x264082050ca81, color
  0x604082050cd81], branch [skip 432, skip 786, color 0x2b51c330d2a00, skip 786, skip 432, color 0x514082050ca81,
  color 0x242aa550dbb00], skip 432, skip 786, skip 786, branch [skip 786, skip 432, skip 786, skip 786, skip
  1407], branch [skip 786, skip 432, skip 786, skip 786, skip 1411], skip 786, skip 432, skip 786, skip 786, skip
  786, branch []]

private def part84_140_5 (α : Type) (skip color : Nat → α) (branch : List α → α) : α :=
  branch [skip 111, skip 111, branch [color 0x2db50e1304a01, color 0x1d2883030ca01, color 0x1380e2b24bd82, skip
  7, skip 111, skip 111, skip 111, skip 111, skip 111, skip 111, skip 255, color 0x528cb5b85201, color
  0x1b80e2d213c82, color 0x3b8562d210c82, skip 111, skip 111, skip 383, skip 111, skip 1567, color
  0x60abb33142180, color 0xa9b33143a00, skip 1567, color 0x60abb331c2100, color 0xabb33142180, color
  0x30a9c3310ba00, skip 111, skip 111, skip 111, skip 639, skip 111, skip 111, skip 111, skip 111, skip 111,
  color 0x40d9c42952300], branch [color 0x1d29b33142480, color 0x2a350e1304a01, color 0x322883050ca01, skip 7,
  skip 111, skip 111, skip 111, color 0x25a9b33142580, color 0x522883048d201, color 0x422883050ca01, color
  0x228831d0ca01, color 0x4a2883038ca01, color 0x3a80ca9c95582, color 0x2030e2d31a01, color 0x422883050ca01,
  color 0x122883050ca01, skip 383, skip 383, color 0x65abb33142180, color 0x5829b33143a00, skip 1567, color
  0x65abb331c2100, color 0x5abb33142180, color 0x35a9c330d3a00, color 0x122883050ca01, skip 1743, color
  0x4a2883030ca01, color 0x422883050ba01, color 0x45abb309c2100, skip 1743, color 0x45a9b31953a00, color
  0xa2e03050ca01, color 0x52c8e28193d82], skip 111, branch [skip 7, skip 111, skip 111, skip 111, skip 259, color
  0xa2a333143c80, color 0x3a2a333143c80, color 0x522a333143c80, skip 259, color 0x2a2bb33142480, color
  0x3e0562d490d82, color 0x2a5bb33142480, color 0x1a2bb330c2480, skip 383, skip 383, skip 1567, color
  0x625ab33142180, color 0x4dab33143a00, skip 1567, color 0x622bc5515a300, color 0x22bb33142180, color
  0x30abc3310d200, color 0xa2bb33142480, color 0x22bb334c2100, skip 1743, skip 643, color 0x22bb0b142480, color
  0x422bb30cc2100, skip 1743, color 0x44abb33154200, color 0x2e10e2d14b802, skip 643], branch [skip 7, skip 111,
  skip 111, skip 111, skip 111, color 0x62b50e1304a01, color 0x55360a9304a01, color 0x45298b1304a01, color
  0x5a5bb32954480, color 0x52b0e1584a01, color 0x29ab0e1504a01, color 0x42d30e1504a01, color 0x52b0e15b4a01, skip
  383, skip 383, skip 1567, color 0x625ab33143980, color 0x25ab33143a00, color 0x51ad0b1304a01, color
  0x22bb33154180, color 0x5a2bb3310c200, color 0x52b50e1304a01, skip 1743, color 0x54ab0e1035201, color
  0xd2c0b1303a01, color 0xd28b31302a01, skip 1743, color 0x422bb33154200, color 0x2b50e1304a01, color
  0x41023198ad904], branch [skip 7, skip 111, skip 111, skip 111, skip 111, color 0x60350e2b01a01, skip 111,
  color 0x41a883030ca01, color 0x1d28830309a01, color 0x49a883030ca01, color 0x3900ca9c95582, color
  0x41a883030ca01, color 0x11a883030ca01, skip 383, skip 383, skip 1567, color 0x625ab33143980, color
  0x25ab33143a00, skip 1567, color 0x22bb33154180, color 0x622bb330d4200, color 0x182c0b1304a01, skip 1743, color
  0x51a883030ca01, color 0x9ac03030ba01, color 0x9a883030ca01, skip 1743, color 0x422bb33154200, color
  0x9ad03030ca01, color 0x5160ca8493d82], branch [skip 7, skip 111, skip 111, skip 111, skip 111, color
  0x2904e2b1c8d82, skip 111, skip 111, color 0x32b089884a01, color 0x2900e2b44bd82, color 0x1900e2b44bd82, color
  0x3904e2b448d82, color 0x428e3530ca01, skip 383, skip 383, skip 1567, color 0x615ab330c2180, color
  0x15ab330c3a00, skip 1567, color 0x612bb330c2100, color 0x12bb330c2180, color 0x1cac0b1304a01, color
  0x12bb330c2100, color 0x2c0092b163c82, color 0x3100e29c4bd82, color 0x412bb330c2100, skip 1743, color
  0x412bb330d4200, color 0x32b666500a01, color 0x5100e2b44bd82], skip 7, skip 111, skip 111, skip 111, skip 111,
  skip 111, skip 111, skip 111, branch [skip 383, skip 111, skip 1567, color 0x2b0898b4a01, color
  0x1823089884a81, skip 1567, color 0x1823089884d01, color 0x35bb1a942480, color 0x1023089884a81, skip 111, skip
  111, skip 111, color 0x502b089884a01, skip 651, skip 111, skip 111, skip 111, skip 111, skip 111], branch [skip
  383, skip 111, skip 1567, color 0x655ab32942180, color 0x55ab32943a00, skip 1567, color 0x635bd32d42100, color
  0x55bb32942180, color 0x355bc3290d200, skip 111, skip 111, skip 111, color 0x55a8ca4b8d001, skip 1803, skip
  111, skip 111, skip 111, skip 111, skip 111], branch [skip 383, skip 383, skip 1567, color 0x62abb33142180,
  color 0x2abb33154200, color 0x2500e29c93d82, color 0x582bb33142180, color 0x5aabb3310c200, color
  0x4380e29c95582, color 0x2b80ca9c95582, skip 1743, color 0x2b80e29c95582, color 0xb123181a9404, color
  0x2800e28c93d82, skip 1743, color 0x41dbb32954200, color 0x2800e29c93d82], branch [skip 383, skip 383, skip
  1567, color 0x1380928cbd582, color 0x2be0928c85582, skip 1567, color 0x32bc30952180, color 0x60dbb3290c200,
  color 0x4380e28c95582, color 0x4800b32d09a01, skip 1743, color 0x2b80e28c95582, color 0x1d00e28c93d82, color
  0x3385629c90d82, skip 1743, color 0x2de50a8c93802, color 0x2b8562e490d82], skip 111, skip 111, skip 383, skip
  111, skip 1567, branch [skip 1567, skip 1663, skip 1343, color 0x60bab33142180, color 0x63ab33142180, skip 111,
  color 0x33dab33942180, color 0x65ab0b142180, color 0x465ab30942180, skip 1840, color 0x365ab32942180], branch
  [skip 1567, skip 1665, skip 1345, skip 111, color 0x385ab33154200, color 0x305ab33954200, color
  0x405ab0b143a00, color 0x405ab30943a00, skip 1743, color 0x305ab32943a00], skip 1567, branch [skip 111, skip
  111, color 0x4e3ab331c2100, skip 1609, skip 111, color 0x462bb33154200, color 0x2a00e2e493d82], branch [skip
  111, skip 111, skip 111, color 0x483ab33142180, color 0x32bb0b142180, color 0x402bb30942180, skip 111, color
  0x2d0e1280bd482], branch [skip 111, skip 111, color 0x3b29c330d3a00, skip 111, color 0x432ba330c5100, skip 111,
  color 0x2c80e2e413d82], skip 111, skip 111, skip 111, branch [skip 111, skip 111, skip 111, skip 111, skip
  1407], branch [skip 111, skip 111, skip 111, skip 111, skip 1411], skip 111, skip 111, skip 111, skip 111, skip
  111, branch []]

private def part84_140_6 (α : Type) (skip color : Nat → α) (branch : List α → α) : α :=
  branch [skip 882, branch [color 0x4ba8e5324c582, color 0x365889084d01, color 0x531086030ca01, skip 7, skip 7,
  skip 890, color 0x161082050c981, color 0x59c3e2a2c8583, color 0x6650820489501, color 0x2da8cc3483d82, color
  0x615889884d01, color 0x4e1082058cd01, color 0x39c65a8ac8203, color 0x3ad8cc8ce4582, color 0x4650820589501,
  color 0x161082058cd01, skip 1567, color 0x664ab33142180, color 0x64ab33143a00, skip 1567, color
  0x1e1082050b601, color 0x64cb33142180, color 0x364cc330d3a00, color 0x43a8ccb4e4582, color 0x4b1082030cd01,
  color 0x1b28cc04e3d82, color 0x2ac8a40ce3802, color 0x464cb33152180, color 0x464cb33153a00, color
  0x59abde42c8203, color 0x11abde42c8203], branch [skip 255, color 0x2d9082030cd01, color 0x35b882010cd01, skip
  7, skip 7, skip 890, color 0x2ba8e4525bc82, color 0xbace451cbd82, color 0x15b882048e501, color 0x2828e45203c82,
  skip 255, color 0x4db882038cd01, color 0x1ca8e03a4c582, color 0x3bd0e28a4c582, color 0x24d562b8cc582, color
  0x3bc8e2d243c82, skip 383, skip 1567, color 0x60cab33142180, color 0xc9b33143a00, skip 1567, color
  0x60cc3331c2100, color 0xcc333142180, color 0x30c9c3310ba00, color 0x4ba8e4524bd82, color 0x4db882050ca81, skip
  639, color 0x549b0b152400, color 0x40cc3331c2100, color 0x40cc333152180, color 0x40c9b31953a00, skip 639, color
  0x40b1c42952300], branch [color 0x1849b33142480, color 0x51b886030ca01, color 0x29b8820309501, skip 7, skip 7,
  skip 890, color 0x2ba8cc3483d82, color 0x11b882050c981, color 0x52c8e28983c82, color 0x5439e26480d01, color
  0x439889884d01, color 0x49b882038cd01, color 0x1ac862b384482, color 0x4389a2984d01, color 0x41b882058cd01,
  color 0x11b882058cd01, skip 383, skip 1567, color 0x604ab33142180, skip 1567, color 0x643882018b501, color
  0x52cd62b083c82, color 0x31498330c3a00, color 0x4ac0cab483d82, color 0x49b882030cd01, color 0x1828cc34e3802,
  color 0x2ae0ca8c83d82, color 0x2860cc34bd002, color 0x4049b31953a00, color 0xc01e2650c801, color
  0x5028ccb3e4002], branch [skip 7, skip 7, skip 890, color 0x2e28cc54e3d82, skip 259, color 0xa4a333143c80,
  color 0x524a333143c80, color 0x524a033143c80, skip 259, color 0x1828cc54e3d82, color 0x3e28cc8ce4582, color
  0x45d082030cd01, color 0x3e28e4545bc82, skip 383, skip 1567, color 0x624ab33142180, color 0x4d2b33143a00, skip
  1567, color 0x2628cc54e3d82, color 0x564d62d0bc482, color 0x259e2ba2c8503, color 0x4628ccd4e3d82, color
  0x4d6082030ca81, skip 643, color 0x1e28cc54e3802, color 0x2e50ca8ce3802, color 0x135082050cd81, color
  0x2e28cc54db802, color 0x2ca8e4514b802, skip 643], branch [skip 7, skip 7, skip 890, color 0x51c05e0298a03,
  color 0x224c333142580, color 0x60250e2b04a01, color 0x25c39e32c8203, color 0x29a8cc6483d82, skip 267, color
  0x2848a81ce3d82, color 0x39c8aa8ce4582, color 0x38439e32c8203, color 0x25c39e52c8203, skip 383, skip 1567,
  color 0x624ab33142180, color 0x31c3ae2298583, skip 1567, skip 1958, color 0x24d333142180, color
  0x21c3ae2298583, color 0x1d1086030ca01, color 0x4d6082030ca81, skip 1795, color 0x19c8aa84e3d82, color
  0xd2886030ca01, color 0x424d333152180, color 0x29a8cc04e3d82, color 0x29a8e4614b802, skip 1795], branch [skip
  7, skip 7, skip 890, color 0x251082830bd01, color 0x129082030c981, color 0x629086030a501, color
  0x529082030cd01, color 0x429082030cd01, color 0x290821b0cd01, color 0x4a9082030cd01, color 0x299082030cd01,
  color 0x429082030cd01, color 0x129082030cd01, skip 383, skip 1567, color 0x624ab33143980, color 0x24ab33143a00,
  color 0x1a9082030cd01, color 0x629082030cd01, color 0x129082030ca81, color 0x4a9082030ca81, color
  0x2b882130cd01, color 0x129082030bd01, color 0xa9082030cd01, color 0x12d0820309501, color 0x229082030ca81,
  color 0xa9602030cd01, color 0x11b2113b28c04], branch [skip 7, skip 7, skip 890, color 0x2928e4345bc82, color
  0x636082010c981, color 0x2948e289c3c82, color 0x5366020490d01, color 0x2948e2b403c82, color 0x360821d8cd01,
  color 0x4b6082058cd01, color 0x1928e0344bd82, color 0x1328820589d01, color 0x145082030cd01, skip 383, skip
  1567, color 0x614ab330c2180, color 0x14ab330c3a00, skip 1567, color 0x1360820509e01, color 0x146082030cd01,
  color 0x1c9082030cd01, color 0x2960cab4c3d82, color 0x1928e4344b802, color 0x2960ca8cc3802, color
  0x2948e4043d482, color 0x136082050ca81, color 0xb060a6514801, color 0x136082058cd01], skip 7, skip 7, skip 890,
  branch [color 0x5d43d998c8203, color 0x52a8e409dbc82, color 0x32a8cc64a3d82, color 0x53c6599ac8203, color
  0x4d439e22c8583, color 0x5aa8cc0ce3d82, color 0x45d082058bd01, skip 1567, color 0x61cab30142180, color
  0x1cab30143a00, skip 1567, color 0x5319913b0dc04, color 0x1ccb30142180, color 0x31ccc330d0200, color
  0x1d43daa298603, color 0xaa8cc34e3d82, color 0x3543de1298203, color 0x53050894aa305, color 0x451be622c8583,
  color 0x41ccb30152180, color 0x5d1bde42c8203, color 0x1aa8e4055bc82], branch [skip 263, color 0x1aa8e0624bd82,
  color 0x192882050c981, color 0x415082050c981, color 0x1060a1d94d01, skip 383, skip 1567, color 0x624ab33142180,
  color 0x19060a1d2c801, skip 1567, color 0x4aa8e4654ba02, color 0x24c333142180, color 0x4aa8e4e243d82, color
  0x411082050c981, color 0x4966020528981, skip 647, color 0x4aa8e4124bd82, color 0x1aa8e4624b802, color
  0x408a333453900, color 0x5c4a333143980, color 0x5aa8e4624b802, skip 647], branch [color 0x628861d8a501, color
  0x4e2886058a501, color 0x2e2882058bd01, color 0x452882058cd01, color 0x122882058cd01, skip 383, color
  0x2bca330954180, color 0x24ab30943a00, skip 1567, color 0x1e2882050b601, color 0x3ca330954180, color
  0x162886050a281, color 0x4ac0e289cbd82, color 0x4e2886050a281, color 0x4ac0e289cbd82, color 0x4e2886030a501,
  color 0x1d28e409cb802, color 0x454a330953980, color 0x262882050ca81, color 0x60ae02058cd01], branch [color
  0x565082058c981, color 0x4e5082058cd01, color 0x565082048bd01, color 0x5628820489d01, color 0x165082058cd01,
  skip 383, skip 1567, color 0x654a833143a00, skip 1567, color 0x1e5082048b501, color 0x54a333143980, color
  0x16550204a8e01, color 0x1d4c0a1486501, color 0x4d6082048d281, color 0xa35913b09c04, color 0x4e5082030cd01,
  color 0x465082048bd01, color 0x10d60a2c83501, color 0x265082048e281, color 0x60d60205c8d01], branch [color
  0x1d4a032943c80, color 0x5cb2099b29404, color 0x1aa8e0605bc82, color 0x3aa8cc0c85582, color 0x22cd62e083c82,
  skip 383, skip 1567, color 0x2d4a033143980, skip 1567, color 0x22c8dae503c82, color 0x54a033143980, color
  0x4aa8e46403d82, color 0x4aa8cc6483d82, color 0x1c6082050ca81, color 0x42a8cc6483d82, color 0x4aa8cc6503d82,
  color 0x1828cc64db802, color 0x2860ca8cdb802, color 0x454a03315b980, color 0x5028cc64db802], branch [skip 383,
  skip 1567, color 0x39b2113a89c04, color 0x18898acd01, skip 1567, color 0x5199913b0dc04, color 0x5d1a363989404,
  color 0x10050898ace01, color 0x4814089886501, color 0x4860821d0ca81, color 0x38821d8cd01, skip 651, color
  0x1ba8cc04e3d82, color 0x10a882050b181, color 0x10d082050c981, color 0x2ba8cc04e3d82, skip 651], branch [skip
  383, skip 1567, color 0x654ab32942180, color 0x54ab32943a00, skip 1567, skip 1966, color 0x34d432952180, color
  0x32cd4330d3a00, color 0x18144a4d80d01, color 0x4ce082050ca81, color 0x5580ca4b8d001, skip 1803, color
  0x1aa8cc04e3d82, color 0xca882058b501, color 0x42cd333152180, color 0x41cd332953a00, skip 1803], branch [skip
  383, skip 1567, color 0x3c1a1131a8c04, color 0x309bae22c0583, color 0x38c3b62298583, color 0x5c1a1131a8c04,
  color 0x20c3ae2298583, color 0xc1a11398b404, color 0x9a8c834e3d82, color 0x41a8c83ce4582, color 0xc1a1131a8c04,
  color 0xaa882058b501, color 0x155082058bd01, color 0x29a8c804e3d82, color 0x29a8c804e3d82], branch [skip 383,
  skip 1567, color 0x2be0cc0cbd582, color 0x13a8cc0c85582, skip 1567, color 0x5bc8e28d3c482, color
  0x4bcc8a8d46582, color 0x182c0a1584d01, color 0x4860aa2d81d01, color 0x43a8cc8ce4582, color 0x4ba8cc8d64582,
  color 0x1ba8cc8ce4002, color 0x1528820589d01, color 0x2ba8cc0cdd002, color 0x2ba8cc8ce4002], branch [skip 383,
  skip 1567, color 0x4a82b33142180, color 0x282b33143a00, skip 1567, color 0x1c5082058b501, color
  0x145082050ca81, color 0x1c540a1584d01, color 0x4c5082050ca81, color 0x2a44e2b8cd582, color 0x4c5082030cd01,
  color 0xc5402058bd01, color 0xc2882058b501, color 0x245082050ca81, color 0xc5602058cd01], branch [skip 383,
  skip 1567, color 0x61cab328c2180, color 0x1cab328c3a00, skip 1567, color 0x3a43b65298203, color
  0x2b04ab11da085, color 0x191082058cd01, color 0x496082050ca81, color 0x5284b3165a085, color 0x53062b14da085,
  color 0x1bc8e2845bc82, color 0x92882058b501, color 0x595082058cd01, color 0x2bc8e2845bc82], skip 383, skip
  1567, branch [skip 1567, skip 1663, skip 1343, color 0x38cab33142180, color 0x486082050ca81, color
  0x364ab33942180, color 0x464ab08142180, color 0x464ab30942180, color 0x464aa33153980, color 0x364ab32942180],
  branch [skip 1567, skip 1665, skip 1345, color 0x384ab0b154200, color 0x304ab33954200, color 0x404ab08143a00,
  color 0x404ab30943a00, color 0x404ab33152180, color 0x304ab32943a00], skip 1567, branch [skip 1601, color
  0x49e082050b281, color 0x3e4ab331c2100, skip 1609, color 0x11d082050b601, color 0x2a48e2855bc82, color
  0x2a28e4654b802], branch [color 0x1c1082050ce01, color 0xd4d62b0bc482, color 0x384ab33142180, color
  0x1d4d6280bc482, color 0x2d0d6280bc482, color 0x2d4d6280dbc82, color 0x2d4d6280bc482], branch [color
  0x191082050ca81, color 0x2b49c330d3a00, color 0x1cc8e28543d82, color 0x92882050b281, color 0x95082052ce01,
  color 0x2cc8e2e543802], branch [skip 1199, color 0x2ce0cc04bd582, color 0x219082050ca81, color 0x2ca8cc04e3d82,
  color 0x54a8cc04e3d82], branch [color 0x44e082050ba81, color 0xca882050b281, skip 1361, color 0xc8562600ca81,
  color 0x50a8cc34e3802], branch [color 0x1c28cc04e3d82, color 0x438ab331c2100, color 0x43cab33152180, color
  0x42c9b31953a00, skip 1407], branch [color 0x1cc0e2854bd82, color 0xca882030cd01, color 0x14d082030cd01, color
  0x2cc0e2854bd82, skip 1411], branch [], branch [], branch [], branch [], branch [], branch []]

private def part84_140_7 (α : Type) (skip color : Nat → α) (branch : List α → α) : α :=
  branch [branch [color 0x3a3086030ca01, color 0x53b082030cd01, color 0x43b082030cd01, skip 7, skip 7, skip 7,
  skip 882, color 0x163882050c981, color 0x53e60204b8d01, color 0x2cb8e2b183c82, color 0x5be50080ba181, color
  0x4d3882038cd01, color 0x3ba8e031cd582, color 0x3abce2b1c8d82, color 0x453882058cd01, color 0x153882058cd01,
  skip 383, skip 383, color 0x5d12b33142180, color 0x5811b33143a00, skip 1567, color 0x22b8e2b1cbd02, color
  0x63e082050cd81, color 0x3511c330d3a00, color 0x42b8e2b1cbd82, skip 593, color 0x4bb082030cd01, color
  0x1ab8e2b1cb802, color 0x2d3ce2b1c8802, color 0x53e082050cd81, skip 593, color 0xd3e02600cd01, color
  0x4511c5295a300], skip 882, branch [skip 7, skip 7, skip 7, skip 882, color 0x3d12442133d80, color
  0x2a9ce2b1c8d82, color 0x5530be6304a01, color 0x4530be6304a01, skip 267, color 0x3d30be5b04a01, color
  0x1c91b48329404, color 0x430bd530ca01, color 0x1530be5b04a01, skip 383, skip 383, skip 1567, color
  0x6212b33142180, color 0x512b33143a00, skip 1567, skip 1958, color 0x215333142180, color 0x31554330dba00, color
  0x1d30be1304a01, color 0x4d3086030d201, skip 593, skip 1795, color 0x11325c8311c04, color 0x45b03b829e203,
  color 0x4215333152180, skip 593, color 0xd363a630c801, skip 1795], branch [skip 7, skip 7, skip 7, skip 882,
  skip 882, color 0x282ce531c8d82, color 0x55360a1304d01, color 0x45318a1304d01, color 0x365089084981, color
  0x530ba1304d01, color 0x2d30e21301d01, color 0x530e2130cd01, color 0x530e2130cd01, skip 383, skip 383, skip
  1567, color 0x6212b33143980, color 0x212b33143a00, skip 1958, color 0x6530e21304d01, color 0x16350a1304a81,
  color 0x356082030cd01, skip 593, color 0x54b0e2130d001, color 0xd340a1303d01, color 0xd30e21302d01, color
  0xd30e21304d01, skip 593, color 0xd360a133c801, color 0x414234b8a9904], branch [skip 7, skip 7, skip 7, skip
  882, skip 882, color 0x6530820309d01, color 0x51b082030cd01, skip 882, color 0x59b082030c981, color
  0x49b082030cd01, color 0xc3bb62298583, color 0x41b082030cd01, color 0x11b082030cd01, skip 383, skip 383, skip
  1567, color 0x6212b33143980, color 0x212b33143a00, skip 1567, color 0x61b082030cd01, color 0x11b082030ca81,
  color 0x14b0820309d01, skip 593, color 0x2cb8e2b14bd82, color 0x41b082030bd01, color 0x9b082030cd01, color
  0x9b082033cd01, skip 593, color 0x835626309801, color 0x10bbb64298203], branch [skip 7, skip 7, skip 7, skip
  882, skip 882, color 0x28ace531c8d82, skip 882, skip 882, color 0x43508d884981, color 0x430ba5b04d01, color
  0x182ce530cbd82, color 0x31231b9a9404, color 0x430e25b0cd01, skip 383, skip 383, skip 1567, color
  0x28a8e55133c82, color 0x48a8e4b103d82, skip 1567, color 0x20a8e5354bd82, color 0x1d28e4b40bd02, color
  0x1c340a1304d01, color 0x346082030cd01, color 0x28b8e2b14bd82, color 0x142333b29904, color 0xc30e22b04d01,
  color 0xc350a5304d81, skip 593, color 0xc3562630c801, color 0x414234bb29904], skip 7, skip 7, skip 7, skip 882,
  skip 882, skip 882, skip 882, skip 882, branch [skip 383, skip 383, skip 1567, color 0x586508d884981, color
  0x1865089884a81, skip 1567, color 0x506508d883181, color 0x586508d884981, color 0x106508d884981, color
  0x4864089085181, color 0x4de082050b181, skip 593, color 0x9d234ba91c04, skip 651, color 0x8640a5883981, color
  0x43b639a2c8503, skip 1371, skip 593, skip 651], skip 882, branch [skip 383, skip 383, skip 1567, color
  0x29a8e054b3d82, color 0x9a864b483d82, skip 1966, color 0x39ace030cbd02, color 0x1d28e0344bd02, color
  0xb325cb891c04, color 0x18b63ba298583, skip 593, color 0x41a8e033cd582, color 0xc123331a9404, color
  0x3c33e60a98203, color 0x2828e4b4bd002, skip 593, color 0x629ce3052a085], branch [skip 383, skip 383, skip
  1567, color 0x2bad63d4b0d82, color 0x13ad0c8c86582, skip 1567, color 0x53ad64b4b8d82, color 0x1d2c8d0c4bd82,
  color 0x48321139adc04, color 0x1be633a298583, skip 593, color 0x8325cbb11c04, color 0x629ce34d29085, color
  0x20bbb4c298583, color 0x2bad64b4b8802, skip 593, color 0x284234bb29904], skip 882, skip 882, skip 383, skip
  383, skip 1567, branch [skip 1567, skip 1663, skip 1343, color 0x3e12b33142180, color 0x63a933142180, color
  0x3612b33942180, color 0x612b33142180, color 0x4652933142180, skip 593, color 0x3612b32942180], branch [skip
  1567, skip 1665, skip 1345, color 0x3812b33154200, skip 882, skip 593, color 0x3012b33954200, color
  0x4012b33143a00, color 0x4052933143a00, skip 689, color 0x3012b32943a00], skip 1567, branch [skip 882, skip
  593, color 0x4e3ab331c2100, skip 1609, color 0x2a28e5354b802, skip 593, color 0x2a28e5354b802], branch [skip
  882, skip 882, color 0x3812b33142180, color 0x1d28e4b4bd002, color 0x2d2d64b4b8802, skip 593, color
  0x2d28e4b4bd002], branch [skip 882, skip 882, skip 593, color 0x2b11c330d3a00, color 0x29a8e5344b802, skip 882,
  skip 693, color 0x2412a550dbb00], skip 882, skip 882, skip 593, branch [skip 882, skip 882, skip 882, skip 593,
  skip 1407], branch [skip 882, skip 882, skip 882, skip 593, skip 1411], skip 882, skip 882, skip 882, skip 593,
  skip 882, branch []]

private def part84_140_8 (α : Type) (skip color : Nat → α) (branch : List α → α) : α :=
  branch [branch [skip 255, color 0x193082030cd01, color 0x45b0e21304d01, skip 7, skip 7, skip 7, skip 7, color
  0x2d3a62b1c8d82, color 0x2ba8e25233c82, color 0x2858e2b203c82, skip 255, color 0x165ca5b80d01, color
  0x1ba8e0324bd82, color 0x3d3ce2b248d82, color 0x23aa6530cbd82, color 0x3ba8e5325bc82, skip 383, skip 1567,
  color 0x654ab33142180, color 0x1cab33143a00, skip 1567, color 0x654c3331c2100, color 0x54c333142180, color
  0x3149c330d3a00, color 0x54c3331c2100, color 0x3c28e5324bd82, skip 639, color 0x549b33152400, color
  0x454c3331c2100, color 0x454c333152180, color 0x4549b31953a00, skip 639, color 0x4531c42952300], branch [color
  0x1d49b33142480, color 0x2350e1304a01, color 0x43b082030cd01, skip 7, skip 7, skip 7, skip 7, color
  0x63e58a1504981, color 0x52c8e2b1a3c82, color 0x2cd8e2b183c82, color 0x3e5089082181, color 0x565ca1380d01,
  color 0x3ba8e031cd582, color 0x3abce2b1c8d82, color 0x43e082058cd01, color 0x13e082058cd01, skip 383, color
  0x3e58204d8d01, color 0x5849b33143a00, skip 1567, color 0x6164b331c2100, color 0x52c8e2b1bd482, color
  0x639082050ca81, color 0x5ac8e2b1bd482, color 0x4bb082030cd01, color 0x1ca8e5b1cb802, color 0x4164b331c2100,
  color 0x2ca8e581a3c82, color 0x23e58a1504a81, color 0xbe582100cd01, color 0x54a8e5b1cb802], branch [color
  0x18c9b33142480, color 0x53b58e1304a01, color 0x1bb082030cd01, skip 7, skip 7, skip 7, skip 7, color
  0x63e58a1504981, color 0x2e28e589b3c82, color 0x439de21480d01, color 0x3e5089084981, color 0x3e5ca1480d01,
  color 0x1ab8e033cd582, color 0x3ab8e48cb5582, color 0x20bce2b3cd582, color 0x2253de1298203, skip 383, skip
  1567, color 0xc9b33143a00, skip 1567, color 0x60e4b331c2100, color 0xe4b33142180, color 0x3649c330d3a00, color
  0xe4b331c2100, color 0x4bb58a1304d01, color 0xbe40a1483d01, color 0x40e4b331c2100, color 0x40e4b33152180, color
  0x40c9b31953a00, color 0x2e28e484b3d82, color 0x40b1c62952300], branch [skip 7, skip 7, skip 7, skip 7, skip
  259, color 0xa4a333143c80, color 0x524a333143c80, color 0x524a333143c80, skip 259, color 0x3a8ade2498503, color
  0x13a32a995c04, color 0x45b5889084d01, color 0x5b58890a4d01, skip 383, skip 1567, color 0x624ab33142180, color
  0x4a2b33143a00, skip 1567, color 0x6234955142300, color 0x254b33142180, color 0x4924b330c3a00, color
  0x3065889084d01, color 0x5b65889084d01, skip 643, color 0x4535621303881, color 0x42dabba498503, color
  0x4264b33152180, color 0x44a4b33153a00, color 0xd35089364801, skip 643], branch [skip 7, skip 7, skip 7, skip
  7, color 0x224c333142580, color 0x65358e1304a01, color 0x65358d1304a01, color 0x45218e1304a01, skip 267, color
  0x3d358e1304a01, color 0x142313b29c04, color 0x45358d1304a01, color 0x5d258e1304a01, skip 383, skip 1567, color
  0x624ab33142180, color 0x122b33543a00, skip 1567, skip 1958, color 0x264b33142180, color 0x3124c330d3a00, color
  0x264b33542100, color 0x5a64b33142180, skip 1795, color 0xd340e1303a01, color 0x4264b33542100, color
  0x4264b33152180, color 0x4124b3355ba00, color 0xd35e2130c801, skip 1795], branch [skip 7, skip 7, skip 7, skip
  7, color 0x11b082030c981, color 0x6530820309d01, color 0x51b5820348d01, color 0x40359a1180d01, color
  0x1b5089084981, color 0x49b082030cd01, color 0x59b082030bd01, color 0x41b082030cd01, color 0x11b082030cd01,
  skip 383, skip 1567, color 0x624ab33143980, color 0x24ab33143a00, skip 1567, color 0x264b33143980, color
  0x3624c330d3a00, color 0x4960cab4bd582, color 0x5030e21309801, color 0x11b082030bd01, color 0x9b082030cd01,
  color 0x4264b33153980, color 0x4624b33153a00, color 0x835621309801, color 0x10dbb64298203], branch [skip 7,
  skip 7, skip 7, skip 7, color 0x64350a1304981, color 0x64358e1302501, color 0x54358a1304d01, color
  0x44318a1304d01, color 0x435089084981, color 0x430e21304d01, color 0x5ab0e21303d01, color 0x33a31a995c04, color
  0x5c358a1304d01, skip 383, skip 1567, color 0x5c350a1364801, color 0x41d0a1364a81, skip 1567, color
  0x1c358a1304d01, color 0x30a4c33153a00, color 0x346082030cd01, color 0x5430e2130c801, color 0xc340a1303d01,
  color 0xc30e21304d01, color 0xc358a1304d01, color 0x24350a1304a81, color 0xc3562130c801, color
  0x4192363b29904], skip 7, skip 7, skip 7, skip 7, branch [skip 263, color 0x1aa8e0324bd82, color
  0x1e658a1504981, color 0x46658a1504981, color 0x5e658a1504981, skip 383, skip 1567, color 0x624ab33142180,
  color 0x18658a1504a81, skip 1567, color 0x6264b33452100, color 0x24c333142180, color 0x66150a1904a81, color
  0x264b33452100, color 0x55e3d9a288603, skip 647, color 0x49358a1b04d01, color 0x264b33152400, color
  0x40e4b33452100, color 0x5c4a333143980, color 0x5c64b33143a00, skip 647], branch [color 0x665089082181, color
  0x1c42113b29c04, color 0x3aace031c8d82, color 0xaa8e5b1a3c82, color 0x210e2658cd01, skip 383, color
  0x28ca333143980, color 0xcab33143a00, skip 1567, color 0x1e658a1503601, color 0xca333143980, color
  0x3264c330d3a00, color 0x659d3e22c8583, color 0x3a54bb1d2e085, color 0x42bce2b1c8d82, color 0x4e358e1302501,
  color 0x1ab0e289cb802, color 0x40ca333153980, color 0x40e4b33153a00, color 0x52a8e589cb802], branch [color
  0x665089084981, color 0x565ca1480d01, color 0x56658a1483d01, color 0x56658a1481d01, color 0x5d15e26480d01, skip
  383, skip 1567, color 0x54ab33143a00, skip 1567, color 0x65658a1481d01, color 0x54a333143980, color
  0x3564c310dba00, color 0x4d658a1483501, color 0x654a333143980, color 0x5048e2148d001, color 0x4d358a1304d01,
  color 0xd458a1483d01, color 0x22a8e48ca3802, color 0x4564b3315ba00, color 0x453246295bb00], branch [color
  0x1d4a332943c80, color 0x418e21584d01, color 0x1a80e2b05bc82, color 0x5ad8e28c83d82, color 0x54618a1584d01,
  skip 383, skip 1567, color 0x2d4a333143980, skip 1567, color 0x641d8a1183501, color 0x54a333143980, color
  0x3264c330d3a00, color 0x2ac8a2b483d82, color 0x2ad8e4b483d82, color 0x184de61520801, color 0x4c318a1304d01,
  color 0x1828e4b4db802, color 0x2828a48cdb802, color 0x454a33315b980, color 0x64618a1584d01], branch [skip 383,
  skip 1567, color 0x5865089084981, color 0x1865089084a81, skip 1567, color 0x5065089083181, color
  0x5865089084981, color 0x1065089084981, color 0x504de21500981, color 0x3e54e31d2a085, color 0x504d889085181,
  skip 651, color 0x8450a1083981, color 0x11b9b2ab15c04, color 0x5065089084981, color 0x41e4b32953a00, skip 651],
  branch [skip 383, skip 1567, color 0x654ab32942180, color 0x54ab32943a00, skip 1567, skip 1966, color
  0x364c32952180, color 0x3564c328d3a00, color 0x2e4b33542100, color 0x5aa8e4b4bd402, color 0x55e0ca138d001, skip
  1803, color 0x4060ca1583d01, color 0x42e4b33542100, color 0x4564b32952180, color 0x41e4b32953a00, skip 1803],
  branch [skip 383, skip 1567, color 0x2ae4b33142180, color 0x4ae0333143a00, skip 1966, color 0x5864b32942180,
  color 0x5ae4b330c3a00, color 0x1b8abe2498583, color 0x3ad4e31d2a085, color 0x41a8e033cd582, color
  0x4db0e21303d01, color 0x3c0be62298583, color 0x42e4b33152180, color 0x41e4b32953a00, color 0x5b8ade4498203],
  branch [skip 383, skip 1567, color 0x2bad64b4b8d82, color 0x13a8e48c85582, skip 1567, color 0x364c32952180,
  color 0x30e4c32953a00, color 0x1848e21583501, color 0x3ad4e31d29085, color 0x842113b29c04, color
  0x62d4e31d29085, color 0x208bb4c298583, color 0x2ba8e38ca5002, color 0x2d8d62b4db802, color 0x2842113b29c04],
  branch [skip 383, skip 1567, color 0x62cab33142180, color 0x4962b32843a00, skip 1567, color 0x1c658a1503601,
  color 0x3164c328d3a00, color 0x4c6082058b501, color 0x3adcab61d2085, color 0x5048e2158d001, color
  0x4c358a1304d01, color 0xc640a1583d01, color 0x20a8e4b4a3802, color 0x42e4b33153a00, color 0x2a2ce5b0cb802],
  branch [skip 383, skip 1567, color 0x61cab328c2180, color 0x1cab328c3a00, skip 1567, color 0x61e4b328c2100,
  color 0x1e4b328c2180, color 0x1e4b328c2100, color 0x2bc0e3b45d482, color 0x5048e2158d001, color
  0x4db58a1304d01, color 0x2040e6158bd01, color 0x41e4b328c2100, color 0x4164b328d2180, color 0x815e66520801],
  skip 383, skip 1567, branch [skip 1567, skip 1663, skip 1343, color 0x64a933142180, color 0x364ab33942180,
  color 0x64ab33142180, color 0x464a933142180, color 0x464aa33153980, color 0x364ab32942180], branch [skip 1567,
  skip 1665, skip 1345, color 0x104ab33143a00, color 0x284aa33143980, color 0x3022b33954200, color
  0x404ab33143a00, color 0x404a933143a00, color 0x404ab33152180, color 0x304ab32943a00], skip 1567, branch [color
  0x3ad4e3192a085, skip 1697, skip 1609, color 0x1364933142180, color 0x4364933153a00, skip 1705], branch [color
  0x1064b33142180, color 0x384ab33142180, color 0x4064b33142180, color 0x4064933142180, color 0x4064a33153980,
  color 0x8658a165cd01], branch [color 0x364a330c3900, color 0x614de21500a81, color 0x2b49c330d3a00, color
  0x464b330d3a00, color 0x4364a330c3900, color 0x3464b190d3a00, color 0x1658a1504a81], branch [skip 1200, color
  0x1064933142180, color 0x4064933153a00, color 0xd4de2150b001, color 0x4242113b29e04], branch [color
  0xe4b33142180, color 0x2de0a28cbd002, skip 1359, color 0x3aca333143980, color 0x3da8e4b4bd002], branch [color
  0xc4de2150b801, color 0x43cab331c2100, color 0x43cab33152180, color 0x42c9b31953a00, skip 1407], branch [color
  0xcb40a1303d01, color 0xcb0e21304d01, color 0x4364b33952180, color 0x4324b33954200, skip 1411], branch [],
  branch [], branch [], branch [], branch [], branch []]

private def part84_140_9 (α : Type) (skip color : Nat → α) (branch : List α → α) : α :=
  branch [skip 255, branch [skip 7, skip 7, skip 7, skip 7, skip 7, color 0x2838e289cbd82, color 0x555e0a1304d01,
  color 0x45598a1304d01, skip 255, skip 255, color 0x3dace05248d82, color 0x203ce2d0cbd82, color 0x3838e2d25bc82,
  skip 383, skip 383, skip 1567, color 0x61d2b33142180, color 0x21ab33143a00, skip 1958, color 0x1d4333142180,
  color 0x5a51b330c3a00, color 0x2543331c3900, color 0x3840e2d24bd82, color 0x6251b33143a00, color
  0x251b33153c00, color 0x42543331c3900, color 0x41d4333152180, color 0x4251b31953a00, skip 639, color
  0x4351c42952300], branch [skip 7, skip 7, skip 7, skip 7, skip 7, color 0x6558820309d01, color 0x51d882030cd01,
  color 0x453082018cd01, skip 255, skip 255, color 0x1928e0524bd82, color 0x41d882030cd01, color 0x11d882030cd01,
  skip 383, skip 383, skip 1567, color 0x6252b33143980, color 0x21ab33143a00, skip 1567, color 0x254333143980,
  color 0x6251b330c3a00, color 0x185c0a1304d01, color 0x3940cad263d82, color 0x49d082030ca81, color
  0x251b33153c00, color 0x42543331c3900, color 0x4254333153980, color 0x4251b31953a00, skip 639, color
  0x4351c42952300], branch [skip 7, skip 7, skip 7, skip 7, skip 7, color 0x28bce2d1c8d82, color 0x30b8e2d24bd82,
  color 0x2880e2d203c82, skip 255, skip 255, color 0x183ce2d0cbd82, color 0x38bce2d248d82, color 0x38b8e2d25bc82,
  skip 383, skip 383, skip 1567, color 0x618ab33142180, color 0x2880e2d103c82, skip 1567, color 0x630c3551c2100,
  color 0x30d1c33153a00, color 0x1c5c0a1304d01, color 0x380c3331c2100, color 0x28b8e2b24bd82, color
  0xc5c0a3b04d01, color 0x28bce2d248802, color 0x418c333152180, color 0x28b8e2d24b802, skip 639, color
  0x4309c42952300], branch [skip 7, skip 7, skip 7, skip 7, skip 7, color 0x293ce2b1c8d82, color 0x535e0a6104d01,
  color 0x4359e26100d01, skip 255, skip 257, color 0x1928e0324bd82, color 0x393ce2b248d82, color 0x5430e25904d01,
  skip 383, skip 383, skip 1567, color 0x6152b330c2180, color 0x11ab330c3a00, skip 1567, color 0x6151b330c2100,
  color 0x1543330c2180, color 0x1cdc0a1304d01, color 0x151b330c2100, color 0x3940e2b24bd82, color 0x151b330d2400,
  color 0x4151b330c2100, color 0x41543330d2180, color 0x4211b318d3a00, skip 639, color 0x4311c428d2300], skip 7,
  skip 7, skip 7, skip 7, skip 7, branch [skip 255, skip 255, color 0x1d2ce03a48d82, color 0x22b8e289cbd82, color
  0x3ab8e289dbc82, skip 383, skip 383, color 0x58d2b33142180, color 0x9ab33143a00, skip 1567, skip 1966, color
  0xd2333143980, color 0x30d1c33153a00, color 0x42b8e289cbd82, color 0xd23331c3900, color 0x2abd64d1b8d82, color
  0x2abc8a89cbd82, skip 639, color 0x251b33150c00, color 0x40d2333153980, color 0x40d1b31953a00, color
  0x40d1c42952300], branch [skip 255, skip 255, color 0x1b28e0524bd82, color 0x3b3ce2d248d82, color
  0x3b38e2d25bc82, skip 383, skip 383, skip 1567, color 0x51ab33143a00, skip 1567, color 0x61523331c3900, color
  0x152333453980, color 0x3151c330d3a00, color 0x1d5c0a1486501, color 0x1523331c3900, color 0x3b40e2d24bd82,
  color 0x4e5d625480a81, skip 639, color 0x451b33152400, color 0x41523331c3900, color 0x41543331d3a00, color
  0x41524429d3b00], branch [skip 255, skip 255, color 0x1a80e2d203c82, color 0x3a80da8a05482, color
  0x228562d083c82, skip 383, skip 383, skip 1567, color 0x29d2333143980, skip 1567, color 0x61d2333453900, color
  0x1d2333143980, color 0x3251c418d3200, color 0x4280e2d203c82, color 0x51a443c35100, color 0x3a80e2d203c82,
  color 0x1c59e26500a81, skip 639, color 0x451b31952400, color 0x41d2333453900, color 0x41d2333153980, color
  0x41d2442953b00], skip 255, branch [skip 383, skip 383, skip 1567, color 0x6552b32942180, color 0x29c333143a00,
  skip 255, skip 1966, color 0x554332942180, color 0x3551c428d3200, skip 255, skip 255, color 0x3aa8e5524bc02,
  color 0x4850e25b84a81, skip 255, skip 255, skip 255, skip 255, color 0x419c332953a00, skip 255], branch [skip
  383, skip 383, skip 1567, color 0x2ad4333142180, color 0x2d1b33143a00, skip 1966, color 0x5854332942180, color
  0x5ad1b330c3a00, color 0x29b8e0524bd82, color 0x2d43331c2100, color 0x29b8e0524bd82, color 0x9a8e0324bd82, skip
  639, color 0x42d43331c2100, color 0x42d4333152180, color 0x42d1b31953a00, skip 639], branch [skip 383, skip
  383, skip 1567, color 0x2bbce55238d82, color 0x1380e28a05482, skip 1567, color 0x351c42952300, color
  0x60d1b32943a00, color 0x43bce2d248d82, color 0x2bbce2d248d82, color 0x2bbd64d238d82, color 0x2bbc8a8a4d582,
  skip 639, color 0x451b32950c00, color 0x2bad648238d82, color 0x2bb8da8a4d002, skip 639], branch [skip 383, skip
  383, skip 1567, color 0x6152b32c52180, color 0x29ab33143a00, skip 1567, color 0x61543329c2100, color
  0x3151c428d3200, color 0x423ce2d0cbd82, color 0x1543329c2100, color 0x3a44e2d0cbd82, color 0x2a40e2b38d482,
  skip 639, color 0x451b32952400, color 0x41543329c2100, color 0x42d1b31953a00, skip 639], branch [skip 383, skip
  383, skip 1567, color 0x61d2b328c2180, color 0x19ab328c3a00, skip 1567, color 0x61d1b328c2100, color
  0x1d43328c2180, color 0x43b8e2d25bc82, color 0x1d1b328c2100, color 0x3bc0e2d25bc82, color 0x4850e2590ca81, skip
  639, color 0x1d1b328d2400, color 0x41d1b328c2100, color 0x41d43328d2180, skip 639], skip 383, skip 383, skip
  1567, branch [skip 1567, skip 1663, skip 1343, color 0x3e52b33142180, color 0x652b1b1c2100, color
  0xbc0e2d233c82, skip 639, color 0x452b33152180, color 0x4652b1b1c2100, color 0x1c1ab33153a00, color
  0x3452b32952180], branch [skip 1567, skip 1665, skip 1345, color 0x381ab33154200, color 0x3852b331c2100, color
  0x280aa33143980, skip 639, color 0x401ab33143a00, color 0x4052a331c3900, color 0x4052b33152180, color
  0x301ab32943a00], skip 1567, branch [skip 1601, color 0x1e0c3331c2100, color 0x1651b33143a00, skip 1609, color
  0x4651b33452100, color 0x4651b31953a00, skip 639], branch [color 0x3854333142180, color 0x385431b1c2100, color
  0x3054233945180, color 0x454333152180, color 0x405431b1c2100, color 0x4051b31953a00, skip 639], branch [color
  0x38d1b33154200, color 0x351a330c3900, color 0x1b09c4390b200, color 0xd1b33143a00, color 0x4351a330c3900, color
  0x43542330d3980, skip 639], branch [skip 1199, color 0x43d4333152180, color 0x4651b31953a00, skip 639, skip
  655], branch [skip 1200, color 0x4051b33452100, color 0x40543331d2100, skip 639, color 0x30543329c2100], branch
  [color 0xd4333142180, color 0x398c3331c2100, skip 1359, skip 639, color 0x430c352942180], branch [color
  0xc5c0a3d04a81, color 0x3951b33154200, skip 1361, skip 639, color 0x4351c42953200], skip 639, branch [], branch
  [], branch [], branch [], skip 639, branch []]

private def part84_140_10 (α : Type) (skip color : Nat → α) (branch : List α → α) : α :=
  branch [branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, color 0x51a1b33143c80, color 0x51a1833143c80,
  skip 259, color 0x29d1b30142480, color 0x3cace2d1c8d82, color 0x29d1b33142480, color 0x1a51b328c2480, skip 383,
  skip 383, color 0x5a52b33142180, color 0x5981b33143a00, skip 1567, skip 1958, color 0x1d1b33142480, color
  0x31d1c330d3a00, color 0x61b9b33142480, color 0x1a39b33142480, color 0x21b9b33142480, color 0x41d1b30142480,
  color 0x41d1b334c2100, color 0x41d1b33152480, color 0x44d1b31953a00, color 0x2c90e2d1cb802, skip 643], branch
  [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, color 0x63a085030ca01, color 0x43a086030ca01, skip 267, color
  0x3d2086030ca01, color 0x3ac8e289cd582, color 0x40250e5304a01, color 0x13a086030ca01, skip 383, skip 383, color
  0x625ab33142180, color 0x5982b33143a00, skip 1567, skip 1958, color 0x25d333142180, color 0x31dd4330d3a00,
  color 0x18240e1304a01, color 0x5a3d333142180, color 0x59bd333154200, color 0x8238e3b04a01, color
  0x425d3331c2100, color 0x425d333152180, color 0x41dd333153a00, skip 2183, skip 1795], branch [skip 7, skip 7,
  skip 7, skip 7, skip 7, skip 7, color 0x553882030cd01, color 0x253882030cd01, color 0x33d089082181, color
  0x538ce1302501, color 0x29b882030cd01, color 0x453882030cd01, color 0x153882030cd01, skip 383, skip 383, color
  0x53882030cd01, color 0x5a01b33143a00, skip 1958, color 0x653882030cd01, color 0x293882030cd01, color
  0x3d8bb31caa085, color 0x6239b33154200, color 0xd3c0a1304d01, color 0xd3882030ad01, color 0x2ca8e001bd482,
  color 0x253882030ca81, color 0xd060a1304d01, color 0x5028e2b9cd002], branch [skip 7, skip 7, skip 7, skip 7,
  skip 7, skip 7, color 0x543882030cd01, color 0x243882030cd01, color 0x438821b0cd01, color 0x4c3882030cd01,
  color 0x182ce2b8cd582, color 0x3ca8ca89e5582, color 0x143882030cd01, skip 383, skip 383, color 0x43882030cd01,
  color 0x1c3882030ca81, skip 1567, skip 1958, color 0x143882030ca81, color 0x1c3c0a1304d01, color
  0x4c3882030ca81, color 0xc540a3b04d01, color 0xc3882030cd01, color 0x28a8e381cd582, color 0x243882030ca81,
  color 0xc3e02030cd01, color 0x50a8e2b9cd002], branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, color
  0x5038e6630a501, color 0x2038e6630a501, color 0x338821d8cd01, color 0x4b5082038cd01, color 0x1928e0344bd82,
  color 0x392ce2b1c8d82, color 0x543882030cd01, skip 383, skip 383, color 0x33886048a501, color 0x5901b330c3a00,
  skip 1567, skip 1958, color 0x643882030cd01, color 0x193882030cd01, color 0x4928cab1bd582, color
  0x4050e63b0a501, color 0x2948e289cb802, color 0x2928cc81bd582, color 0x133882050ca81, color 0x83d66630a001,
  color 0x163882030cd01], skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, branch [color 0x563882048d181, color
  0x5cd082038cd01, color 0x53d082048bd01, color 0x5638820489d01, color 0x123886048a501, skip 383, skip 383, color
  0x5d01b33143a00, skip 1567, skip 1958, color 0x643882048e501, color 0x153882048d281, color 0x1d3c0e1482501,
  color 0x4d3886048a501, color 0x4d3882048d281, color 0x4d3882030cd01, color 0xe540a3c86501, color
  0xd3882048b501, color 0x253882048d281, color 0x653886048a501], branch [color 0x1d01b32942480, color
  0x4a5082038cd01, color 0x1ac8e0385d482, color 0x3e28da8985482, color 0x423882058cd01, skip 383, skip 383, color
  0x2982333143980, skip 1567, skip 1958, color 0x182333143980, color 0x3201c318d3a00, color 0x42c8e2d983c82,
  color 0x3ac8e2e183c82, color 0x239b31954200, color 0x4a3882030cd01, color 0x1ac8e281dbc82, color
  0x45023331c3900, color 0x4182333153980, color 0x623882058cd01], branch [skip 383, skip 383, color
  0x38861c8a501, color 0x1805089882281, skip 1567, skip 1958, color 0x6038821d8cd01, color 0x103d089882281, color
  0x483c089082181, color 0x3e0cb31d2a085, color 0x4838821d0ca81, skip 651, color 0x8540a3884981, color
  0x838821d8b501, color 0x83d0a5084981, color 0x20b882050c981, skip 651], branch [skip 383, skip 383, color
  0x4d082038cd01, color 0x5d01b32943a00, skip 1567, skip 1958, color 0x5c5082038cd01, color 0x14b882050ca81,
  color 0x18540a1384d01, color 0x2ac8e3b9cd402, color 0x4cb882050ca81, skip 1803, color 0x8538a3d84d01, color
  0xcd082038b501, color 0x5cd082038cd01, color 0x24b882050ca81, skip 1803], branch [skip 383, skip 383, color
  0x2c52333091c04, color 0x5a81b33143a00, skip 1958, color 0x3d2ce038c9d82, color 0x21d2333094184, color
  0xc52333091c04, color 0x49a8c83ce5582, color 0xba8e031cd582, color 0x5421b33095c04, color 0xab882058b501, color
  0x5d3882058cd01, color 0x2828e2b9cd002, color 0x2848e2b9cd002], branch [skip 383, skip 383, color
  0x4ba8ca89bd582, color 0x13a8e28985482, skip 1567, color 0x53a8e289bd482, color 0x2052113b2c184, color
  0x183c0a1584d01, color 0x4ba8ca89bd582, color 0x2bc8e289cd582, color 0x4d28e289cbd82, color 0x8540a3d81d01,
  color 0x5d38820589d01, color 0x2ba8da89cd002, color 0x2bc8e289cd002], branch [skip 383, skip 383, color
  0x20050e55ca001, color 0x5902b32983a00, skip 1567, skip 1958, color 0x143d0a5584a81, color 0x1c3c0a1584d01,
  color 0x2a48e3b9cd582, color 0x4c3885050a281, color 0x4c3882030cd01, color 0xc540a3d84d01, color
  0xc3882058b501, color 0x243885050a281, color 0xc3e02058cd01], branch [skip 383, skip 383, color 0x13886048a501,
  color 0x5981b328c3a00, skip 1567, skip 1958, color 0x613882058cd01, color 0x113882058cd01, color
  0x3a8cb3155a085, color 0x493882050ca81, color 0x493882030cd01, color 0x413882058cd01, color 0x93882058b501,
  color 0x593882058cd01, color 0x213882058cd01], skip 383, skip 383, branch [skip 1567, skip 1663, skip 1343,
  color 0x65bab33142180, color 0x483882048d281, color 0x483882030cd01, color 0xa040e3d4a001, color
  0x83882048b501, color 0x203882048d281, color 0x583886048a501], branch [skip 1567, skip 1665, skip 1345, color
  0x2d81b33143a00, color 0x2d82a33143980, color 0x3581b33954200, color 0x581b33143a00, color 0x4582a331c3900,
  color 0x4582b33152180, color 0x3581b32943a00], skip 1567, skip 1958, branch [color 0x1c3c0a1504e01, color
  0x4e3882050ca81, color 0xc3c02050ce01, color 0x2d3d6281b8c82, color 0x263882050ca81, color 0x2d38e281bd482],
  branch [color 0x60b9b33154200, color 0x1b39c3310d200, color 0x413882050ca81, color 0x93882050b281, color
  0x513882050ca81, color 0x613882050ca81], branch [skip 1199, color 0x2ba8e581bd482, color 0x4639b31954200, color
  0x9bc02100cd01, color 0x5428e2b9cd002], branch [color 0x1ca8ca81bd582, color 0x2cb8ca81bd582, skip 1359, color
  0x2cb8ca81bd582, color 0x3ca8ca81bd582], branch [color 0x44b882050ca81, color 0x4139b33145200, skip 1361, color
  0xcbd02600ca81, color 0x4339c3295d200], branch [color 0xcd40a3b04d01, color 0xcb882030cd01, color
  0xcbd0a5304e01, color 0x4339b31954200, skip 1411], branch [], branch [], branch [], branch [], branch [],
  branch []]

private def part84_140_11 (α : Type) (skip color : Nat → α) (branch : List α → α) : α :=
  branch [branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, color 0x5189b32143c80, skip 259, color
  0x2989b33142480, color 0x13231b9a9404, color 0x2989b33142480, color 0x1a51b328c2480, skip 383, skip 383, skip
  1567, color 0x189b33143a00, skip 1567, color 0x6189c5515a300, color 0x189c5515a300, color 0x3189c33153a00,
  color 0x3989b33142480, color 0x189b334c2100, color 0x2189b33142480, color 0x189b33142480, color
  0x4189b334c2100, color 0x4189b33152480, color 0x4489b31953a00, color 0x2e50e2814bd82, skip 643], branch [skip
  7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, color 0x493a318315c04, skip 267, color 0x2828a81be5482,
  color 0x39a8ac8ce5582, color 0x21a8acbce5582, color 0x49323181a9404, skip 383, skip 383, skip 1567, color
  0x18ab33143a00, skip 1567, skip 1958, color 0x20d333142180, color 0x318d433153a00, color 0x1d3c0e1304a01, color
  0x20d3331c2100, color 0x5909b33543a00, color 0x19a8ac84e3d82, color 0x420d3331c2100, color 0x420d333152180,
  color 0x418d333153a00, skip 2183, skip 1795], branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7,
  color 0x42b98a1304d01, color 0x5a09b32943c80, color 0x2bc8a1306501, color 0x1b21138adc04, color
  0x1932363891c04, color 0x2b8c8d9432605, skip 383, skip 383, skip 1567, color 0x209b33143a00, skip 1958, color
  0x5e1a1138a9c04, color 0x5a61b330c3a00, color 0x32b882030cd01, color 0x6209b33143a00, color 0xabc0a1303d01,
  color 0x4423e61298203, color 0x213231b8ad904, color 0x4209b31953a00, color 0xabe0a134d001, color
  0x4309c62952300], branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, color 0x41b882030cd01, color
  0x1d38820309d01, color 0x49b882030cd01, color 0x1928c83ce5582, color 0x41b882030cd01, color 0x11b882030cd01,
  skip 383, skip 383, skip 1567, color 0x209b33143a00, skip 1567, color 0x61b882030cd01, color 0x6209b33143a00,
  color 0x14b8820309d01, color 0x49b882030ca81, color 0x41b882030bd01, color 0x9b882030cd01, color
  0xd38820349d01, color 0x4209b31953a00, color 0xd3e020309d01, color 0x5128ccbce5002], branch [skip 7, skip 7,
  skip 7, skip 7, skip 7, skip 7, skip 7, color 0x4339e26480d01, color 0x338e21d84d01, color 0x4128acb4e3d82,
  color 0x1928e03c35482, color 0x3928e48c35582, color 0x210ce2b44bd82, skip 383, skip 383, skip 1567, color
  0x129b330c3a00, skip 1567, color 0x58a3b61298203, color 0x513ce2b0cbd82, color 0x1cbc0a1304d01, color
  0x34b882030cd01, color 0x1928e48433d82, color 0xb38e22c83501, color 0x2938e48433d82, color 0x4209b31953a00,
  color 0x2960e28433c82, color 0x5128e48433d82], skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, branch
  [color 0x1d09b32942480, color 0x2ba8e4e483d82, color 0x1ba8e0605bc82, color 0x5a8562e3d8c82, color
  0x228562e0dbc82, skip 383, skip 383, skip 1567, skip 1567, color 0x650a3331c3900, color 0x18a333143980, color
  0x3209c31953a00, color 0x44398a1486501, color 0x50a3331c3900, color 0x1c39e26480a81, color 0x549a113b29c04,
  color 0x1a80e2e4db802, color 0x450a3331c3900, color 0x418a333153980, color 0x5280e2e4db802], branch [skip 383,
  skip 383, skip 1567, color 0x183d089884a81, skip 1567, color 0x183d089883601, color 0x583d089884e01, color
  0x103d089884a81, color 0x483c089085181, color 0x4838821c8b501, color 0x483d089884a81, skip 651, color
  0x83c0a1883d01, color 0x12b231b995c04, color 0x83d0a5084981, color 0x4189b32953a00, skip 651], branch [skip
  383, skip 383, skip 1567, color 0x509b32943a00, skip 1567, skip 1966, color 0x30d432952180, color
  0x3509c32953a00, color 0x184c0a1384d01, color 0x28d3331c2100, color 0x283ce24d80d01, skip 1803, color
  0x23a64c9298583, color 0x428d3331c2100, color 0x640d332942180, color 0x4289b31953a00, skip 1803], branch [skip
  383, skip 383, skip 1567, color 0x6288333143a00, skip 1966, color 0x39ace038cd582, color 0x5a89b33143a00, color
  0xc1a1130a9c04, color 0x23319118adc04, color 0x9a8e03cb5582, color 0xc1a113b29c04, color 0x29ace003c8d82, color
  0x39a8e003cd582, color 0x4289b31953a00, color 0x29e0e003cd582], branch [skip 383, skip 383, skip 1567, color
  0x13a8e48c85582, skip 1567, color 0x53a8e48cbd582, color 0x6089b32943a00, color 0xa9201a4ad109, color
  0x1be3b21298583, color 0x81a113b2d984, color 0x503231b9a9404, color 0x20a3b49298583, color 0x3a8e48cbd582,
  color 0x2da8e48bdd002, color 0x283231b9ad904], branch [skip 383, skip 383, skip 1567, color 0x6109b32843a00,
  skip 1567, color 0x543d0a5481e01, color 0x3289c33153a00, color 0x1c3c0a1584d01, color 0x4c3882048b501, color
  0x4c3d625480a81, color 0x4c3d0a5304e01, color 0xc540a3d84d01, color 0x2a0ce283c8d82, color 0x4289b31953a00,
  color 0x83d0a55ce001], branch [skip 383, skip 383, skip 1567, color 0x189b32943a00, skip 1567, color
  0x3a23b61298203, color 0x2b0cab11c2085, color 0x183c0e15a4d01, color 0x493882048b501, color 0x99a113b2d984,
  color 0x530e2b14c2085, color 0x3321139ab404, color 0x2ba8e48c5b802, color 0x4a3231b9ad904, color
  0x2be0e2845bc82], skip 383, skip 383, skip 1567, branch [skip 1567, skip 1665, skip 1345, color
  0x6029b0b143a00, color 0x380ab331c2100, color 0x3009b33954200, color 0x462830b143a00, color 0x400aa331c3900,
  color 0x400ab33152180, color 0x3009b32943a00], skip 1567, branch [skip 1599, skip 1958, skip 1609, color
  0xd3d0a5481e01, skip 1966, skip 1705], branch [color 0x1c3c0a1486501, color 0x4e3882048b501, color
  0x3009c3395d200, color 0x1d3b6280cbd82, color 0x2d0d6284b8d82, color 0x4009b31953a00, color 0x2d3ce2e0cb802],
  branch [color 0xb61c330d3a00, color 0x309c33153a00, color 0x89b33143a00, color 0x938aa2c83501, color
  0x4309c33153a00, color 0x40925ba4a9b0a], branch [skip 1199, color 0x9bc0a1486501, color 0x4609b31953a00, color
  0x9bc0a154e001, color 0x43e1c0a952300], branch [skip 1200, color 0x23a8cc84bd582, color 0x4009b31953a00, color
  0x380a3331c3900, color 0x52c8ca83e5582], branch [color 0xc4c0a3d04a81, color 0x3909b33154200, skip 1361, color
  0x4be0a6504a81, color 0x4309c32953a00], branch [color 0xd4c0a3b04e01, color 0x4163e22298583, color
  0xcbd0a5304e01, color 0x4309b31953a00, skip 1411], branch [], branch [], branch [], branch [], branch [],
  branch []]

private def part84_140_12 (α : Type) (skip color : Nat → α) (branch : List α → α) : α :=
  branch [branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 259, color
  0x29d0333142480, color 0x15234b9a9404, color 0x1191b32842480, color 0x1a11b328c2480, skip 383, skip 383, skip
  1567, color 0x6252b33142180, skip 1567, color 0x31d1933142480, color 0x1a11c55482300, color 0x3191c330d3a00,
  color 0x39d1b33142480, color 0x191b334c2100, color 0x1a51b33142480, color 0x41d0333142480, color
  0x4191b334c2100, color 0x41d1b3315a480, color 0x4191b334d3a00, color 0x541e26304881, skip 643], branch [skip 7,
  skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 267, color 0x1828e2b385482, color 0x29ad62b380c82,
  color 0x43c18d5304a01, color 0x13c18a2304d01, skip 383, skip 383, skip 1567, color 0x6212b33542180, skip 1567,
  skip 1958, color 0x51bd2ab083c82, color 0x31954330d3a00, color 0x539c0e1304a01, color 0x3a053331c2100, color
  0x2980acb4bd582, color 0xd1b8e3b04a01, color 0x42153331c2100, color 0xbc18d5304a01, color 0xb98e22304a81, skip
  2185, skip 1795], branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, color 0x31d089084981,
  color 0x318e21384d01, color 0x2d309a1184d01, color 0x45418a1304d01, color 0x518e2130cd01, skip 383, skip 383,
  skip 1567, color 0x5d418a134e001, skip 1958, color 0x65418a1304d01, color 0x5a11b330c3a00, color
  0x351882030cd01, color 0x3828e2b483d82, color 0xd418a1303d01, color 0xd18e21302d01, color 0xd418a1304d01, color
  0x25418a1304a81, color 0xd41e2130c801, color 0x5028e2b483d82], branch [skip 7, skip 7, skip 7, skip 7, skip 7,
  skip 7, skip 7, skip 7, color 0x1d18820309d01, color 0x4b98820309d01, color 0x192862b385482, color
  0x41c082030cd01, color 0x11c082030cd01, skip 383, skip 383, skip 1567, color 0x6202b33143980, skip 1567, color
  0x653082018cd01, color 0x6201b330c3a00, color 0x153082018cd01, color 0x3928cab483d82, color 0x453082018bd01,
  color 0xd3082018b501, color 0xd308201e4d01, color 0x4201b31953a00, color 0x8351a618c801, color
  0x5128e2b385482], branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, color 0x431889884d01,
  color 0x28a8e2b385482, color 0x18a862b385482, color 0x38ad62b480d82, color 0x38a8e2b403c82, skip 383, skip 383,
  skip 1567, color 0x6192b33042180, skip 1567, color 0x20a8e2b503c82, color 0x3091c33053a00, color
  0x4c1c621300d01, color 0x341882030cd01, color 0xc1c0a3b04d01, color 0xc18e22b04d01, color 0x2880e4b4bd002,
  color 0x2880e2b4db802, color 0xc1d62630c801, color 0x50a8e2b483d82], skip 7, skip 7, skip 7, skip 7, skip 7,
  skip 7, skip 7, skip 7, branch [skip 383, skip 383, skip 1567, color 0x5841889884d01, skip 1567, color
  0x1841889883501, color 0x5841889884d01, color 0x1041889884a81, color 0x481c089085181, color 0x4841889883501,
  color 0x3ba8e2b483d82, skip 651, color 0x4041e21d03881, color 0x841e09883501, color 0x5041e21d04881, color
  0x4191b32cd3a00, skip 651], branch [skip 383, skip 383, skip 1567, color 0x3aa8e2b483d82, skip 1567, skip 1958,
  color 0x3d3c2ab083c82, color 0x3511c328d3a00, color 0x4018e21384d01, color 0x3a853331c2100, color
  0x3aa8e2b483c02, skip 1803, color 0x81b8a3d84d01, color 0x42953331c2100, color 0x3a28e2b385482, color
  0x6291b31d43a00, skip 1803], branch [skip 383, skip 383, skip 1567, color 0x39a8e03835482, skip 1958, color
  0x31041a9d2300, color 0x5a903330c3a00, color 0x41a862b385482, color 0x2903331c2100, color 0x39a862b385482,
  color 0x5963c60a98203, color 0x42903331c2100, color 0xd418a3d84d01, color 0x198332943a00, color
  0x1a8e2b483d82], branch [skip 383, skip 383, skip 1567, color 0x3bad62b480d82, skip 1567, color
  0x38a8e2b503c82, color 0x6311c328d3a00, color 0x43ad62b480d82, color 0x2bb8ca8c85582, color 0x3bad62b480d82,
  color 0x500a113b29c04, color 0x1bad62b480d82, color 0x2b8564b4b8802, color 0x2d848a8bcd002, color
  0x3ad62b480d82], branch [skip 383, skip 383, skip 1567, color 0x6112b32842180, skip 1567, color
  0x6111b32842100, color 0x3111c32853a00, color 0x4c418a1586501, color 0x111b32842100, color 0x3a2d62b083c82,
  color 0x4c418a5304e01, color 0xc418a3d84d01, color 0x4111b32842100, color 0x4111b31853a00, color
  0x841e2650c801], branch [skip 383, skip 383, skip 1567, color 0x6192b328c2180, skip 1567, skip 1958, color
  0x53ad62b083c82, color 0x4018e2158cd01, color 0x3981b328c2100, color 0x3ba8e2b403c82, color 0x43a8e2b503c82,
  color 0x9418a3d84d01, color 0x4191b328c2100, color 0x5b80e2b44b802, color 0x841e2650c801], skip 383, skip 383,
  skip 1567, branch [skip 1567, skip 1663, skip 1343, color 0x4598e2148d001, color 0x3e02b1b1c2100, color
  0x13a8e2b503c82, color 0x4598e23c8d001, color 0x4612b1b1c2100, color 0x461aa33153980, color 0x4612c1a9d2300],
  skip 1567, branch [skip 1601, skip 1958, skip 1609, skip 1958, skip 1958, skip 1705], branch [color
  0x54418a1504e01, color 0x191b33042100, color 0xc418a3d04e01, color 0x4191b33042100, color 0x4191b31853a00,
  color 0xe41e2650c801], branch [color 0x6311c330d3a00, color 0x3b01a330d4100, color 0x1b11c330d3a00, color
  0x411b330d3a00, color 0x4311a330c3900, color 0x4311c330d3a00, color 0x141e26500a81], branch [skip 1199, color
  0x2b80e4b4bd002, color 0x25418a1504a81, color 0x4518e2150c801, color 0x5428e2b483d82], branch [skip 1200, color
  0x2280cab4bd002, color 0x4101b31953a00, color 0x38123331c3900, color 0x52c8e2b385482], branch [color
  0x1a80e4b4bd002, color 0x2ba8e28c83d82, skip 1359, color 0x3a8e2b483d82, color 0x53a8e2b483d82], branch [color
  0xcc18a3b04d01, color 0x65e3c61298203, color 0xcc18a5304e01, color 0x5163c64298203, skip 1411], branch [],
  branch [], branch [], branch [], branch [], branch []]

private def tree84_140 (α : Type) (skip color : Nat → α) (branch : List α → α) : α :=
  branch [skip 32, (part84_140_0 α skip color branch), (part84_140_1 α skip color branch), branch [skip 99, skip
  38, branch [skip 111, skip 111, color 0xac1b33142480, color 0x5ae1b33142480, color 0x15e3b2b1c2480, color
  0x65a3b2b145480, color 0x15e3b2b0c2480, color 0x3de3b28942480, color 0x1de3b2b13a480, color 0x1de3b2b142480,
  color 0x25c3b2b142480, color 0x3b62428953480, color 0x3de232b143c80, color 0x55e232b143c80, color
  0x55e3b2a942480, color 0x2ae3b33142480, color 0x2de3b33142480, color 0x1de3b2a8c2480, skip 383, skip 383, skip
  420, color 0x65e2b33142180, color 0x5e3b2b154200, skip 420, color 0x5e3b2b142180, color 0x65b3c2b10d200, color
  0x62e3b0b142480, color 0x5e3b2b4c2100, skip 1743, color 0x4be1b33142280, color 0x4de3c2b952300, color
  0x2e3b0b142480, color 0x45e3b28cc2100, skip 1743, color 0x42e3b33152a00, color 0x5d4bb14298203, color
  0x45e3c2a952300], branch [skip 774, color 0x2ce0b434e3d82, skip 799, color 0x4e1b2b142480, skip 38, color
  0x2908820309d01, color 0x14d8b2b463c82, skip 7, skip 782, color 0x544bb62298503, skip 807, color
  0x3ce2328954480, color 0x54e232b143c80, color 0x54e202b143c80, skip 46, color 0xc4bb62298503, color
  0x5408820589d01, color 0x3c4bb62298503, skip 383, skip 420, color 0x4acab33142180, color 0x2cab33143a00, skip
  420, color 0xc13b62298503, color 0x2413ae2298503, color 0x61cbb2a2c8503, color 0x4e08820509a81, color
  0x3ac9b33142280, color 0x5193b522c8583, color 0x1ad8cc04e3b02, color 0x41cbb622c8503, color 0x41cbb622c8503,
  color 0x2ae0cc04e3d82, color 0x2ac8e4064bd82, color 0x52e0cc04e3d82], skip 774, skip 774, skip 38, skip 38,
  branch [skip 38, skip 38, color 0x12e0b4b463d82, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, color
  0x50e1b29942480, skip 46, skip 46, skip 799, color 0x18e1b2a942480, skip 383, skip 383, skip 420, color
  0xe1b2b143a00, skip 420, skip 799, color 0x60b1c2b153a00, color 0x38e1b2b142480, color 0xe1b2b4c2100, color
  0xae0b4b4e3d82, skip 799, color 0xe1b2b142480, color 0x40e1b2b4c2100, color 0x40e1b2b152480, color
  0x40e1b29953a00, skip 799, skip 799], branch [skip 38, skip 38, color 0x62dd32b083c82, skip 7, skip 7, skip 7,
  skip 7, skip 7, skip 7, skip 7, skip 38, skip 38, color 0x1161b2a842480, skip 38, skip 383, skip 383, skip 38,
  color 0x6162b1b1c2480, skip 38, color 0x1961b2b042480, skip 38, color 0x1c089a1184d01, skip 38, color
  0x3ae0b2b483d82, skip 38, color 0x416032b1c2480, skip 38, color 0x2858b4b4bd002, color 0x4161b29cd3a00, skip
  38, skip 38], skip 38, skip 38, skip 774, skip 38, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip
  7, skip 7, skip 7, skip 7, skip 7, skip 383, skip 383, skip 38, branch [skip 38, skip 1343, color
  0x3e62b33142180, color 0x662b33142180, color 0xae0b4b4bd582, skip 799, skip 7, skip 7, skip 7, skip 7], branch
  [skip 38, skip 1345, color 0x3862b33154200, skip 38, color 0x2862b1b143a00, skip 38, skip 7, skip 7, skip 7,
  skip 7], skip 38, skip 774, skip 38, branch [skip 1199, color 0x2c58e484bd302, color 0x24d4089081a81, skip 799,
  skip 799], skip 38, branch [skip 7, skip 7, skip 1359, color 0x3ae2333142980, color 0x52b8e484bd582], skip 774,
  skip 38, skip 38, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7], branch [skip 99, skip 99, branch [skip 786,
  color 0x3c430204b0d01, color 0x1c030a03b4d01, color 0x5038c21304d01, color 0x463882030cd01, color
  0xaa2e45093c82, color 0x243883050c981, color 0x2aad4cd093d82, color 0x143882050c981, color 0x650d2a8993c82,
  color 0x443b0204b0d01, color 0x2aae155083c82, color 0x2d03b33142480, color 0x3c4082058cd01, color
  0x3aad4cd096582, color 0x143882058cd01, skip 383, skip 383, skip 1567, skip 1731, color 0x282b33143a00, skip
  1567, color 0x6283b33542100, skip 1731, skip 432, color 0x543b2b152180, color 0x4c3882050ca81, color
  0x3d01b33142280, color 0x553c2b95a300, color 0x1aad4c8093b02, skip 432, color 0x4503b2b152180, color
  0x450532b153a00, color 0x2aad4c8093d82, color 0x4503c2a952300], branch [skip 99, color 0x2cad643093c82, color
  0x5bc082038cd01, color 0x43818a03b4d01, color 0x2483b33142480, color 0x293882030cd01, color 0x463882030cd01,
  skip 7, skip 107, color 0x542b9e2048d83, color 0x2cad646093c82, color 0x28ad646093c82, color 0x453b0204b0d01,
  color 0x2cad146083c82, color 0x3b0898b4d01, color 0x19ca3330a9404, color 0x3a8acc0c95582, color
  0x3c2b9e24d0583, skip 383, skip 1567, skip 1731, color 0x42b33153a00, skip 1567, color 0x6483b33542100, skip
  1731, color 0x1c2b9e204ad83, color 0x4e3b020530a81, color 0x9c9b63b09404, color 0x1c139e22c8583, color
  0x1cad640093c82, color 0x4483b30d42100, color 0x4483b33152180, color 0x4485333153a00, color 0x2cad640093c82,
  color 0x2ad2e40093c82], skip 99, skip 99, branch [color 0x55c30a1384d01, color 0x1db882030cd01, color
  0x2b8d62b213c82, skip 7, skip 7, skip 7, skip 7, color 0x638d2a8993c82, color 0x33a52ad093c82, color
  0x282e155083c82, skip 255, color 0x1aa8e03a15482, color 0x3bd8aa8a15482, color 0x3b8d2ad213c82, skip 383, skip
  383, skip 1567, skip 1731, color 0x182b33143a00, skip 1567, color 0x6183b33452100, skip 1731, color
  0x1dc30a1384d01, color 0x183c43c32100, color 0x3883b33142180, color 0x2ba895320bc82, skip 639, color
  0x183b33152400, color 0x4183b33452100, color 0x4503b33152180, color 0x4501b31953a00, skip 639, color
  0x4183c42952300], branch [skip 99, color 0x53b883030a501, color 0x43b883030a501, skip 7, skip 7, skip 7, skip
  7, skip 7, color 0x654082038cd01, color 0x254083038a501, skip 107, color 0x3bc083058a501, color
  0x3cd8aa8995482, color 0x154083038a501, skip 383, skip 383, skip 1731, color 0x5841b33103a00, skip 1567, skip
  1958, skip 1731, color 0x154083038a501, color 0x3c5333152180, color 0x4d4083038a281, color 0x4bb883030a501,
  color 0x454083038a501, color 0xd4082038cb01, color 0xd408203b4d01, color 0xd408303a4a81, color 0xd4302038cd01,
  color 0x2bd0aa8195482], branch [skip 99, color 0x542b0a1384d01, color 0x3c30820489d01, skip 99, skip 7, skip 7,
  skip 7, skip 7, skip 7, skip 7, color 0x284d62e093d82, skip 107, color 0x1a80acbc95582, color 0x2a8d648c93d82,
  skip 107, skip 383, skip 383, skip 1567, skip 2114, skip 1567, skip 2052, skip 1731, color 0x1cc30a1384d01,
  color 0x83b331c2100, color 0xa8d2cb493d82, color 0x51ca113b29c04, color 0xc3b0a3c86501, color 0x4083b331c2100,
  color 0x4083b33152180, color 0x4081b31953a00, color 0x2e4d2a8093d82, color 0x28d4aa8395582], branch [skip 99,
  skip 99, color 0x51b8820309d01, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 107, skip 107,
  color 0x2add12b083c82, skip 107, skip 383, skip 383, skip 1567, skip 1731, skip 1567, color 0x3103c331d2100,
  skip 1731, color 0x41830a13b4d01, color 0x3803b331c2100, color 0x3943b33052180, color 0x2b952ab083c82, color
  0x1bcd2a8093d82, color 0x4141b33052100, color 0x4113b33052180, color 0x4141b31853a00, color 0x9c362638c801,
  color 0x2854aab093802], skip 99, skip 99, skip 99, skip 99, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7,
  skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 383, skip 99, skip 1567, skip 1731, branch [skip 99, skip
  1665, skip 2114, skip 2114, skip 2114, skip 2114, skip 7, skip 7, skip 7, skip 7], skip 99, skip 99, skip 99,
  branch [skip 1199, color 0x3e03b33142180, color 0x4605333153a00, color 0x9bb0a1534801, color 0x41bb0a1584d01],
  branch [skip 7, skip 107, color 0x4003b3355a100, color 0x3802b33542100, color 0x3003b32d42100], skip 99, skip
  99, branch [skip 7, skip 7, skip 7, skip 7, skip 1407], skip 99, skip 7, skip 7, skip 7, skip 7, skip 7, skip
  7], (part84_140_2 α skip color branch), branch [branch [skip 111, skip 786, color 0xa89b33142480, color
  0x291b330c2480, color 0x22d53330c2480, color 0x140882033cd01, color 0x649ce2d0cbd82, color 0x128bb3313a480,
  color 0x5298cc8cc3d82, skip 786, color 0x3a8a333143c80, color 0xa8a333143c80, color 0x550a32b143c80, color
  0x3a9a0330c3c80, color 0x2ad53330c2480, color 0x1ab8e0544bd82, color 0x3c9ce2d448d82, color 0x44088205bcd01,
  skip 383, skip 383, skip 1567, color 0x628ab33142180, skip 581, skip 1567, color 0x1d00c2050b601, skip 581,
  skip 432, color 0x4a98cd5463d82, color 0x4c050880bca81, color 0x4b89b33142280, color 0x4c0882033cd01, color
  0xc040a00bcd01, skip 432, color 0xc050a00bcd81, color 0x14050880a4a81, color 0x2c98e2d44b802, color
  0xd00c2050ce01], skip 870, branch [color 0x61058880bcd01, color 0x5489b33142480, color 0x491b330c2480, skip
  870, skip 870, skip 7, skip 7, color 0x244bdd5298203, color 0x3c8a333143c80, color 0x3c8a330954480, color
  0x548a333143c80, color 0x3c9a0330c3c80, skip 870, skip 870, skip 870, skip 870, skip 383, skip 1567, color
  0x648ab33142180, skip 581, skip 870, skip 870, skip 581, color 0x19040880bcd01, skip 870, color
  0x2c89b33142480, skip 870, color 0x1a98e4044bd82, color 0x2e18ca8cc3802, skip 870, skip 870, color
  0x2c98e28643c82, skip 870], branch [color 0x14c1b330d2480, color 0x39058880ba501, color 0x6491b330c2480, skip
  870, skip 870, skip 870, skip 7, skip 7, skip 7, color 0x3c923330c3c80, color 0x3c923330d4480, color
  0x54923310c3c80, color 0x3c923330c3c80, skip 870, skip 870, skip 870, skip 870, skip 383, skip 1567, color
  0x648ab33142180, skip 581, skip 870, skip 870, skip 581, color 0x3ccb330c2100, skip 870, color 0x2b91b330c2480,
  skip 870, color 0xe040a10bcd01, color 0x464cb330c2100, skip 870, skip 870, color 0x6058890bcd01, skip 870],
  branch [skip 255, color 0x2509b33143c80, color 0x2561b330c3c80, color 0xd41b33152480, skip 7, skip 7, skip 7,
  skip 7, color 0x98a333143c80, color 0x518a333143c80, color 0x398a333143c80, color 0x298c333142480, color
  0x2d09b33142480, color 0xd41b32952480, color 0x1541b328d2480, skip 383, skip 383, skip 1567, color
  0x648ab33142180, skip 581, skip 1567, color 0x6489b33452100, skip 581, color 0x6389b33142480, color
  0x389b33452100, color 0x1b89b33142480, color 0x3c89b33143a00, skip 639, color 0x489b33152400, color
  0x4489b33452100, color 0x448c333152180, color 0x4489b31953a00, skip 639, color 0x3489b32952400], branch [skip
  870, color 0x138882033cd01, color 0x438882033cd01, skip 7, skip 7, skip 7, skip 7, skip 7, color
  0x53860880ba501, color 0x3819b318c2480, skip 878, color 0x1ab8e03c4d582, color 0x3ac0e289cd582, color
  0x43888205bcd01, skip 383, skip 383, color 0x3888604ba501, skip 581, skip 1567, color 0x1b850880ba601, skip
  581, color 0x6389b33142480, color 0x1b89b33142480, color 0x4b850880ba281, color 0x4b8882033cd01, color
  0xb840a00bcd01, color 0x2cc0e289cb802, color 0x2ac0cc81bd582, color 0x13850880a4a81, color 0x2c98e2844bd82,
  color 0x13888205bcd01], branch [skip 870, color 0x2089b33143c80, color 0x2089b33143c80, skip 7, skip 7, skip 7,
  skip 7, skip 7, skip 7, color 0x3889b31942480, skip 878, color 0x2889b33142480, color 0x8e1b32942480, skip 878,
  skip 383, skip 383, skip 1567, skip 581, skip 1567, color 0x6089b334c2100, skip 581, color 0x3889b33142480,
  color 0x89b334c2100, color 0x3889b33143a00, color 0x3089b33942480, color 0x89b33142480, color 0x4089b334c2100,
  color 0x4089b33152480, color 0x4089b31953a00, color 0x2e18e2844bd82, color 0x3089b32942480], branch [skip 870,
  color 0x53018890bcd01, skip 870, skip 870, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 878,
  color 0x29083331c2480, skip 878, skip 878, skip 383, skip 383, skip 1567, color 0x610ab334c2180, skip 1567,
  color 0x3161c330d2100, skip 581, color 0x6391b330c2480, color 0x109b334c2100, color 0x1b91b330c2480, color
  0x4298e2b503c82, color 0x41083331c2480, color 0x4109b334c2100, color 0x2a98e4b403d82, color 0x4119b318d3a00,
  color 0x40188e0bcd01, color 0x5298e2b403c82], skip 870, skip 870, skip 870, skip 870, skip 7, skip 7, skip 7,
  skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 383, skip 383, skip 1567, branch
  [skip 613, color 0x3662c1b0d2100, color 0x3e0ab33142180, color 0x60ab33142180, color 0x3e0ab1b143a00, color
  0x4e0ab33142180, skip 7, skip 7, skip 7, skip 7], skip 581, skip 870, skip 870, skip 581, branch [skip 1199,
  color 0x9840a10bcd01, color 0x41840890a4a81, color 0x3a8a333143c80, color 0x9840895bcd01], branch [skip 7,
  color 0x2298e2843d482, skip 878, color 0x380a3334c3900, color 0x14888205bb501], skip 870, skip 870, branch
  [skip 7, skip 7, skip 7, skip 7, skip 1407], skip 870, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7],
  (part84_140_3 α skip color branch), (part84_140_4 α skip color branch), (part84_140_5 α skip color branch),
  (part84_140_6 α skip color branch), (part84_140_7 α skip color branch), (part84_140_8 α skip color branch),
  (part84_140_9 α skip color branch), (part84_140_10 α skip color branch), (part84_140_11 α skip color branch),
  (part84_140_12 α skip color branch), branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7,
  skip 7, skip 259, branch [skip 383, skip 383, skip 1567, color 0x2980e5514bd82, color 0x98062d103c82, skip
  1966, color 0x3984e2d0cbd82, color 0x21923330a9184, color 0xc1232b091c04, color 0x18de3ba298503, color
  0x4c1a1130a9c04, color 0x9b21138ab184, skip 643, color 0x40de3ba298503, color 0x213234b8a9904, color
  0x20d50a5b03a81, color 0x2c22333143c80], branch [skip 383, skip 383, skip 1567, color 0x3832113ab1c04, color
  0x281234bb15984, skip 1567, color 0x581234b9a9404, color 0x201234bb29184, color 0x481232a995c04, color
  0x1bb633a298503, color 0x2be564d4b8d82, color 0x81234bb29184, skip 643, color 0x20b3b4c298503, color
  0x433be62298503, color 0x20d52a5b01881, color 0x2c22333143c80], branch [skip 383, skip 383, skip 1567, color
  0x62a2b33142180, color 0x2cab33143a00, skip 1567, color 0x1c3508d083601, color 0x143508d084a81, color
  0x1c34089084d01, color 0x345882030cd01, color 0x2a64e550cbd82, color 0x4c3508d084a81, skip 643, color
  0xc340a5883d01, color 0x405e3bb298203, color 0x243508d084a81, color 0x2c22333153c80], branch [skip 383, skip
  383, skip 1567, color 0x61a2b328c2180, color 0x1cab328c3a00, skip 1567, skip 1966, color 0x593508d884e01, color
  0x113408d884d01, color 0x315882030cd01, color 0x2be0e5545bc82, color 0x483508d8a4a81, skip 643, color
  0x9340a5883d01, color 0x455e3ba298503, color 0x9350a5084d81, color 0x29a23330c3c80], skip 383, skip 383, skip
  1567, branch [skip 1567, skip 1663, skip 1343, color 0x3e22b33142180, color 0x622b33142180, color
  0x264ab33142180, color 0x622b33142180, color 0x4622b33142180, color 0x4622a33153980, skip 643], branch [skip
  1567, skip 1665, skip 1345, color 0x384ab33154200, color 0x384ab33154200, color 0x2822a33143980, color
  0x404ab33143a00, color 0x404ab33143a00, color 0x404ab1b153a00, skip 643], skip 1567, branch [skip 1601, color
  0x38b3b52298583, skip 1958, skip 643, skip 1609, color 0x9b50a5083581, skip 1966, skip 1705], branch [color
  0x1c34089084d01, color 0x365082030cd81, color 0xcd4e2b0bd582, skip 643, color 0x1cd4e280bd582, color
  0x2cd4e280bd582, color 0x2cd4e280bd582, skip 739], branch [color 0x1934089084a81, color 0x315082030ca81, color
  0x4a1219bb29404, skip 643, color 0x212333b29184, color 0x425e3ba498283, color 0x9350a5084a81, color
  0x2422a550dbb00], branch [skip 1199, color 0x9b40a1084d01, color 0x21b4089084a81, skip 659, skip 643], branch
  [skip 1200, color 0xb050a5084d81, color 0x235082030ca81, skip 660, skip 643], branch [color 0x1ae0e484bd582,
  color 0x286562d4b8d82, skip 1359, skip 755, skip 643], branch [color 0x92333b15984, color 0x465e3ba298503, skip
  1361, color 0x3a12b33243c80, skip 643], skip 643, branch [], branch [], branch [], branch [], branch [], skip
  643], branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, branch [skip 383,
  skip 383, skip 1567, color 0x6522b32942180, color 0x55ab32943a00, skip 1958, color 0x5825332942180, color
  0x32dd4330d3a00, color 0x1bd40e1304a01, color 0x33d086030ca01, color 0x5aa5333142180, color 0x9b21100ab184,
  skip 1795, color 0x43c03e0298a03, color 0x42a5333152180, color 0x41dd332953a00, skip 2183], branch [skip 383,
  skip 383, skip 1567, color 0x6522b32942180, color 0x52d333143a00, skip 1567, color 0x525332942180, color
  0x65354328d3a00, color 0x12313b29c04, color 0x5b9bb66298203, color 0x5d25330942180, color 0x5d2d333143a00, skip
  1795, color 0x20b3e4c298583, color 0x4525332952180, color 0x452d333153a00, skip 2183], branch [skip 383, skip
  383, skip 1567, color 0x6522b32942180, color 0x52d333143a00, skip 1567, skip 1958, color 0x312d4330d3a00, color
  0x1c540d1304a01, color 0x4c050e5583201, color 0x5aa5333142180, color 0x5d2d333143a00, skip 1795, color
  0xbc50e5303a01, color 0x2a1ce280cbd82, color 0x452d33315ba00, skip 2183], branch [skip 383, skip 383, skip
  1567, color 0x61a2b328c2180, color 0x1ad3330c3a00, skip 1567, skip 1958, color 0x1a53328c2180, color
  0x492313b29c04, color 0x1a53328c2100, color 0x59a53328c2180, color 0x59953328c3a00, skip 1795, color
  0x33a8e29c4b802, color 0x41a53328c2100, color 0x41a53328d2180, skip 2185], skip 383, skip 383, skip 1567,
  branch [skip 1567, skip 1663, skip 1343, color 0x3e22b33142180, color 0x622b1b542100, color 0x5e22b33142180,
  color 0x622b33142180, color 0x4622b1b542100, color 0x4622b33152180, skip 1795], branch [skip 1567, skip 1665,
  skip 1345, color 0x4c518e1305201, color 0x3822b33542100, color 0x2822b33142180, color 0x32a8e29903c82, color
  0x4022b33542100, color 0x4022b33152180, skip 1795], skip 1567, skip 1958, branch [color 0x3825333142180, color
  0x3825333142180, color 0x5825333142180, skip 1795, color 0x4025333142180, color 0x4025333142180, color
  0x4025333152180, skip 1891], branch [color 0x19540a1304a81, color 0x3254330d2100, color 0x5b254330d2180, skip
  1795, color 0x1a98e2844bd82, color 0x529c8a8c4b802, color 0x43254330d2180, skip 1893], branch [skip 1199, color
  0x43a5333152180, color 0x41d40e1304a01, skip 1811, skip 1795], branch [skip 1200, color 0x1025333142180, color
  0x235082030ca81, skip 1812, skip 1795], branch [color 0x5a530b142180, color 0x3da5330942180, skip 1359, skip
  1907, skip 1795], branch [color 0x1092330315984, color 0x109219032dc04, skip 1361, skip 1909, skip 1795], skip
  1795, branch [], branch [], branch [], branch [], branch [], skip 1795], branch [skip 7, skip 7, skip 7, skip
  7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, branch [skip 383, skip 383, skip 1567, color
  0x5a9d0a134e001, color 0x1a9d0a1304a81, color 0x5a9d0a1304e01, color 0x129d0a1304a81, color 0x32c8820309d01,
  color 0x2bd8e00cbd582, color 0x4a9d0a1304a81, color 0x2bd8e0094d582, color 0xa9c0a1303d01, color
  0x2b80e48cbd002, color 0x229d0a1304a81, color 0x2d60a1301d01], branch [skip 383, skip 383, skip 1567, color
  0x62a2b33143980, color 0x2a2b33143a00, skip 1958, color 0x14350a1584a81, color 0x345082030cd01, color
  0x52bcad9d32085, color 0x4c350a1584a81, color 0x1204e2b8cd582, color 0xc540a1303d01, color 0x3843e63298203,
  color 0x24350a1584a81, color 0x4560a1304d01], branch [skip 383, skip 383, skip 1567, color 0x61a2b328c3980,
  color 0x1a2b328c3a00, skip 1958, color 0x2b5cab11da085, color 0x315082030cd01, color 0x3adc8b155a605, color
  0x4830e2150ca81, color 0xadc8b155a605, color 0x8540e1323d01, color 0x2b80e28c4b802, color 0x2b80e5dc4b802,
  color 0x8350e15a4801], skip 383, skip 383, skip 1567, branch [skip 1663, skip 1343, color 0x622b33143980, color
  0x4db50a1064a81, color 0x622b33143980, color 0x4622b33143980, color 0x4622a33153980, color 0x3622b32943980],
  branch [skip 1665, skip 1345, color 0x3822b33154200, color 0x2822a33143980, color 0x4022b33143a00, color
  0x4022b33143a00, color 0x4022a33153980, color 0x3022b32943a00], skip 1958, branch [color 0x365082030cd01, color
  0x4e50e21304a81, color 0x381ab33142180, color 0xc540a1303d01, color 0x2d00e28cbd002, color 0x280d62848bd82,
  color 0x6560a1304d01], branch [color 0x314d0a1306281, color 0x1a0a113b29c04, color 0x2da1b330c3a00, color
  0x9540a1303a81, color 0x950aa1304d01, color 0xa950a5304e01, color 0x1350a1604a81], branch [skip 1200, color
  0x41c2be3498203, color 0x234882030d281, color 0x8560a1304d01, color 0x11c2be2498583], branch [color
  0x13231b8a9404, color 0x2d80e28cbd002, skip 1359, color 0x3aa2b33143980, color 0x2bdcab055a085], branch [color
  0xc4c0a1303a81, color 0xb50e21304a81, skip 1361, color 0x3e22b33143a00, color 0x10c21138ad984], branch [color
  0x2923330a9904, color 0x43a2b331c3900, color 0x439ab33152180, color 0x42a1b31953a00, skip 1407], branch [],
  branch [], branch [], branch [], branch [], branch []], branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7,
  skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, branch [skip 383, skip 383, skip 1567, color 0x6282b33142180,
  color 0x282b33143a00, skip 1567, color 0x14050a5301a81, color 0x1c040a1304d01, color 0x505bb63298203, color
  0x4c1882030ca81, color 0x2a14e2b8cd582, color 0x451882030bd01, color 0xc1882030cd01, color 0x241882030ca81,
  color 0xc56020309d01], branch [skip 383, skip 383, skip 1567, color 0x61a2b328c3980, color 0x1a2b328c3a00, skip
  1567, color 0x591882030cd01, color 0x1148820309d01, color 0x1a5bb652c8203, color 0x491882030ca81, color
  0x2dc8e2b94d582, color 0x411882030bd01, color 0x91882030cd01, color 0x591882030cd01, color 0x956020309d01],
  skip 383, skip 383, skip 1567, branch [skip 1567, skip 1343, color 0x3e22b33154180, color 0x481882030ca81,
  color 0x4622b30143980, color 0x4622b33143980, color 0x4622b33153980, color 0x3622b32943980], branch [skip 1567,
  skip 1345, color 0x3822b33154200, color 0x2822b33143980, color 0x4022b30143a00, color 0x4022b33143a00, color
  0x4022b33153980, color 0x3022b32943a00], skip 1567, branch [color 0x1c040a1304d01, color 0x4e1882030ca81, color
  0x3822b33143980, color 0x461882030bd01, color 0xe1882030cd01, color 0x261882030ca81, color 0x601882030cd01],
  branch [color 0x19040a1304a81, color 0x2948820309d01, color 0x2e21b330c3a00, color 0x91c02030ba81, color
  0x91882030ca81, color 0x9050a5301a81, color 0x91d02030ca81], branch [skip 1199, color 0x9840a1304d01, color
  0x211882030ca81, color 0x1840a1304d01, color 0x11dbb4a298583], branch [color 0x1c90ca84bd582, color
  0x2c90ca8cbd002, skip 1359, color 0x3aa2333143980, color 0x3c90ca84bd582], branch [color 0xc1c02030ba81, color
  0xb1882030ca81, skip 1361, color 0xc9d02030ca81, color 0x160bb64298203], branch [color 0x84c0a3b01d01, color
  0x43a2b331c3900, color 0x43a2b33153980, color 0x42a1b31953a00, skip 1407], branch [], branch [], branch [],
  branch [], branch [], branch []], branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip
  7, skip 7, skip 7, skip 7, skip 7, branch [skip 383, skip 383, skip 1567, color 0x61aab330c2180, color
  0x1aab330c3a00, skip 1567, skip 1958, color 0x18440e1324d01, color 0x314082030cd01, color 0x2b88e2b45bc82,
  color 0xacc8b11da605, color 0x1b88e2845bc82, color 0x2b88e2845bc82, color 0x2b88e3845d482, color
  0x2b88e2e14b802], skip 383, skip 383, skip 1567, branch [skip 1567, skip 1663, skip 1343, color
  0x1dc40a134d001, color 0x3e02b33142180, color 0x1488e2b13d582, color 0x1b08e2813d482, color 0x2c8d628138d82,
  color 0x2c88e2813d582, color 0x462ab33142180], branch [skip 1567, skip 1665, color 0x49c40a1305281, color
  0x3802b33154200, color 0x1808e2814bd82, color 0x9c0aa2b0c801, color 0x9c50a532c801, color 0x402ab33143a00],
  skip 1567, branch [skip 1599, skip 1958, skip 1695, skip 1609, skip 1958, skip 1958, skip 1703], branch [color
  0x19440a1304a81, color 0x314082030ca81, color 0x2b09c33153a00, color 0x26211132d984, color 0x940aa2b04d01,
  color 0x9450a5304a81, color 0x2908e2e44b802], branch [skip 1199, color 0x9c40a1304d01, color 0x21c40a1304a81,
  color 0x1c40a1304d01, color 0x284cab1d5a085], branch [skip 1200, color 0x22cd4a80be582, color 0x234082030ca81,
  color 0xb4602030cd01, color 0x52cd4a80e3d82], branch [color 0x91b33b1d904, color 0xb40aa2b04d01, skip 1361,
  color 0x4c50a6304a81, color 0x409219b9ad904], branch [color 0x1a88e2814bd82, color 0x2c0ce28148d82, color
  0x439ab33152180, color 0x2c08e2815bc82, skip 1407], branch [], branch [], branch [], branch [], branch [],
  branch []], branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7,
  skip 7, skip 7, skip 7, skip 383, skip 383, skip 1567, branch [skip 1567, skip 1663, color 0x3e12b330c2180,
  color 0x612b1b0c2100, color 0x612b330c2180, color 0x4612b1b0c2100, color 0x4612a330d3980, color
  0x3612b328c2180], branch [skip 1567, skip 1665, skip 1345, color 0x3812b330d4200, color 0x2012b330c3900, color
  0x2812a330c3980, color 0x4012b330c3a00, color 0x4012a330c3900, color 0x4022b310d2180, color 0x3012b328c3a00],
  skip 1567, skip 1958, branch [color 0x1c4c0a1304d01, color 0x364082030cd01, color 0x3812b330c2180, color
  0x1d14e2b0cb802, color 0x2d15628438c82, color 0x2d10e2840bc82, color 0xe4562630c801], branch [skip 1199, color
  0x9cc0a1304d01, color 0x21cc0a1304a81, color 0x9cc62130c801, color 0x5410e2b44b802], branch [skip 1200, color
  0xb48820364d01, color 0x134882030ca81, color 0x38123320c3900, color 0x134882030cd01], branch [color
  0x1810e2b44bd82, color 0x281562b438c82, skip 1359, color 0x3a923320c3980, color 0x3810e2b44bd82], branch [color
  0xc4d623b0c801, color 0x3a91b330c2100, color 0x4392b330d2180, color 0x4291b318d3a00, skip 1407], branch [],
  branch [], branch [], branch [], branch [], branch []], skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7,
  skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 383, skip 383, skip 1567, branch [skip
  1567, skip 1663, skip 1343, branch [skip 1199, color 0x43e2b33152180, color 0x33e2b32942180], branch [skip 7,
  color 0x4062a33153980, color 0x3062b32942180], branch [skip 7, skip 7, color 0x4362a32943980], branch [skip 7,
  skip 7, skip 7], skip 7, skip 7, skip 7, skip 7], branch [skip 1567, skip 1665, skip 1345, branch [skip 1199,
  color 0x4382b33152180, color 0x3382b32954200], branch [skip 7, color 0x1382b33142180, color 0x3382b32954200],
  branch [skip 7, skip 7, color 0x4282b1b143a00], branch [skip 7, skip 7, skip 7], skip 7, skip 7, skip 7, skip
  7], skip 1567, branch [skip 1599, skip 1958, skip 1958, skip 1695, skip 7, skip 7, skip 7, skip 7], branch
  [branch [skip 1199, color 0x21c40a1504a81, color 0x3a82333143980], branch [skip 7, color 0x24e082050b281, color
  0x3842333153980], branch [skip 7, skip 7, color 0x2302a33954180], branch [skip 7, skip 7, skip 7], skip 7, skip
  7, skip 7, skip 7], branch [branch [skip 1199, color 0x9940a1504a81, color 0x3e42b330d3a00], branch [skip 7,
  color 0x549082050b281, color 0x38423330d3900], branch [skip 7, skip 7, color 0x3ac23330d3980], branch [skip 7,
  skip 7, skip 7], skip 7, skip 7, skip 7, skip 7], branch [skip 1199, branch [], branch [], branch [], branch
  []], branch [skip 7, branch [], branch [], branch [], branch []], branch [skip 7, skip 7, skip 1359, branch [],
  branch []], branch [skip 7, skip 7, skip 7, branch [], branch []], branch [skip 7, skip 7, skip 7, skip 7, skip
  1407], branch [skip 7, skip 7, skip 7, skip 7, skip 7], skip 7, skip 7, skip 7, skip 7, skip 7, skip 7]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
private def cert84_140 := need_of_pair_third (84,140) tree84_140 (by
  rw [thirdPool_eq]
  decide +kernel)

private def part140_176_0 (α : Type) (skip color : Nat → α) (branch : List α → α) : α :=
  branch [skip 36, skip 799, skip 193, skip 193, branch [color 0x2a1b045403d82, color 0x4202be009d203, color
  0x5202be009d203, skip 225, color 0x64b49e010a501, skip 225, skip 225, color 0x51b15a048e501, skip 225, skip 7,
  skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 383, skip 1567, skip 225, color
  0x41311e148a501, color 0x5bdcc38b2100, color 0x4dbc4b310a180, skip 225, skip 225, skip 225, skip 7, skip 7,
  skip 7, skip 7, skip 7, skip 7], branch [color 0x41b49a010e501, color 0x51921e04b8a01, color 0x5482be009d203,
  color 0x1cd0ab243982, color 0x193259118cd01, color 0x3482ba2098503, color 0x5c82be009d203, color
  0x51949a130e501, color 0x1360a1b829404, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7,
  skip 383, skip 1567, skip 577, color 0x193241118cd01, color 0x49b21e010b501, color 0x5482ba2098583, color
  0x9ad0c3203d82, color 0x2482ba1098583, color 0x5c82ba2098603, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7],
  branch [color 0x2c311e048d201, color 0x64311e048d201, color 0x5c311e048a501, color 0x54311e048d201, color
  0x50411e130a501, color 0xa9b0c5203d82, color 0x2143a4c309b84, skip 48, color 0x4c311e048a501, color
  0x44211e048a501, color 0x24311e048bd01, color 0x24311a048e501, color 0x5c3156048a181, color 0x5c311e048a501,
  color 0x1a9b045203d82, color 0x4311e5c8a501, color 0x44311e048a501, color 0x14211e048a501, skip 383, skip 383,
  skip 1567, skip 1567, skip 577, skip 577, skip 399, color 0x4c311e048a501, color 0x1c311a048d281, color
  0x3e29c5132280, color 0x54311a048d601, skip 432, skip 432, color 0x14351e048a501, color 0x24311a048d281, color
  0xc301e048a501, color 0x2a1c4a9d08305], branch [color 0x1e30d904bd201, color 0x35091e04b8a01, color
  0x35320e0489201, color 0x45311e04b8a01, color 0x35121e04b8a01, skip 7, color 0x4d311d04b8a01, color
  0x45311e04b8a01, color 0x25310e048ba01, color 0x25311e04b8a01, color 0x5091e1cb8a01, color 0x4d311e0538a01,
  color 0x3c02d60418a03, color 0x399c0a8a04d82, color 0x45311d04b8a01, color 0x15311e04b8a01, skip 383, skip 383,
  skip 1567, skip 1567, skip 577, skip 577, skip 1584, color 0x4d311e04b8a01, color 0x1a309a04bd281, color
  0x4d301e0538a01, color 0x52310a048d601, skip 1584, skip 1584, color 0xd311d04b8a01, color 0x22310a048d281,
  color 0xd301e04b8a01, color 0x1402be009d203], branch [color 0x62b219148d201, color 0x62b11e050ca01, color
  0x22e43b313a480, color 0x32b11e148d201, color 0x52b1560489a01, color 0x18050ab243982, skip 7, skip 7, skip 975,
  color 0x3ab11a248e501, color 0x28040a8a13982, color 0x2891e1cb5201, color 0x4d02be009d203, color
  0x38050a9a64582, color 0x38050a8a64182, color 0x2b11d548e201, color 0x12b11a248e501, skip 383, skip 383, skip
  1567, skip 1567, skip 577, skip 577, color 0x42b219148d201, color 0x2e4bb343a100, skip 1743, color
  0x4ae39b315a380, color 0x5d02be009d203, color 0x28028c1a63d82, color 0x42e0bb0c3a100, skip 1743, skip 1743,
  color 0x5d02be4098203, color 0x1502be4098203], branch [color 0x213cc33142480, color 0x3432191485201, color
  0x51b1560489a01, color 0x82d0c324b982, skip 7, skip 7, skip 7, color 0x3c311a2486501, color 0x2b040a8a4b982,
  color 0x431189885201, color 0x29ad0c3183c82, color 0x3b1d029a04482, color 0x3b050a8a4c182, color
  0x4311d548e201, color 0x4311a248e501, skip 383, skip 383, skip 1567, skip 1567, skip 577, skip 577, color
  0x4c32191485201, color 0x54311e048b201, skip 1745, color 0x29bc0ab183c82, color 0x181c0ab24bd82, color
  0x331c0a9a03c82, color 0x29844a81b0a02, skip 1745, skip 1745, color 0xc311e648a001, color 0x51840a81b3c82],
  branch [color 0x36591890ba501, color 0x563219148d201, color 0x51b15e018a501, color 0x41b15e148a501, skip 7,
  skip 7, skip 7, skip 7, color 0x21b15a148e501, color 0x1b15090ba181, color 0x2a9a8c3203d82, color
  0x5e311b948a501, color 0x3a9a8c8a04582, color 0x63519148a501, color 0x59a15e148a501, skip 383, skip 1567, skip
  1567, skip 577, skip 577, color 0x63dcc3c32100, color 0x63e44b314a180, color 0x4e3399100a501, color
  0x61b15e148a501, color 0xc311b948a501, color 0x463dcb344a100, color 0x463dcb314a180, color 0x26311a148d281,
  color 0xe3619100a501, color 0x529a8c3203d82], branch [color 0x36091e04ba501, color 0x56311e048d201, color
  0x36321e0489501, color 0x46311e048a501, skip 7, skip 7, skip 7, skip 7, skip 7, color 0x6311898ba501, color
  0x5e311e048a501, color 0x1a9c02b203d82, color 0x3a9c8a8a04582, color 0x46311e048a501, color 0x16211e048a501,
  skip 383, skip 1567, skip 1567, skip 577, skip 577, color 0x14b11e048a501, color 0x4e311e048a501, color
  0x429c8ab203d82, color 0x64b11e048a501, color 0xe311b848a501, color 0x16321e048b501, color 0x16351e048a501,
  color 0x26311e048a281, color 0xe301e048a501, color 0x529c0ab203d82], branch [skip 7, skip 7, skip 7, skip 7,
  skip 7, skip 7, skip 259, color 0x2a3c845132480, color 0x296024b989404, color 0x3091e5cba501, color
  0x13211e5c8a501, skip 383, skip 383, skip 1567, skip 1567, skip 577, skip 577, color 0x43091e14ba501, color
  0x2cac8c5183a02, color 0x2e1c0cd203d82, color 0x6082ba2498283, skip 643, color 0x423c055132480, color
  0x1160a4bb29c04, color 0xb091d54ba581, color 0x4582ba2098283, skip 643, skip 643], branch [skip 7, skip 7, skip
  7, skip 7, skip 7, skip 7, skip 7, color 0x281a8c1a03d82, color 0x3aad0c8a04182, color 0x4311d548e201, color
  0x2582be009d203, skip 383, skip 383, skip 1567, skip 1567, skip 577, skip 577, color 0x453219148d201, color
  0x23cd43c32100, color 0x5a3cd43932180, color 0x3914d3345ba00, skip 1695, color 0x2a9a8c1a03d82, color
  0x423cd3345a100, color 0x423cd3315a180, color 0xd211e233d281, skip 1795, skip 1795], branch [skip 7, skip 7,
  skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, color 0x2b311e148a501, color 0x33519148a501, color
  0x3a82ba2098583, skip 383, skip 383, skip 1567, skip 577, skip 577, color 0x35311e048a501, color
  0x4b311a948a501, color 0x1b311a148d281, color 0x4b3399100a501, color 0xb311b948a501, color 0x282c0c8983a02,
  color 0xb351914ba501, color 0x23311a148d281, color 0xb3619100a501, color 0x1282be4098203], branch [skip 7, skip
  7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, color 0x41b11e048a501, color 0x11a11e030a501, skip
  383, skip 383, skip 1567, skip 577, skip 577, color 0x153146018a501, color 0x49b11e048a501, color
  0x1d3156018a281, color 0x49b81e030a501, color 0xd3143818a501, color 0x11b21e048b501, color 0x11b51e048a501,
  color 0x21b11a048d281, color 0xd30620489d01, color 0x1302be4098203], branch [skip 7, skip 7, skip 7, skip 7,
  skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, color 0x3a02be5098203, skip 383, skip 383, skip 1567, skip
  1567, skip 577, color 0x4c311e148a501, color 0x34311e048a501, color 0x289c0ab203d82, color 0xc9bcb1d08285,
  color 0x18840a81e3d82, color 0x14321e2c8b501, color 0x28850c81bc582, color 0x28840a81e3d82, color
  0x9c0ae103d82, color 0x50840a81e3d82], branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7,
  skip 7, skip 7, skip 7, skip 383, skip 383, skip 1567, skip 1567, skip 577, color 0x2c1a8c3203d82, color
  0x2c2c8c3183a02, color 0x2c1c0cb203d82, color 0x142d0c3183d82, color 0x2202bc8c98583, color 0x1460a13b29c04,
  color 0x4202be3488203, color 0x4082ba2498283, color 0x5a02be4098203, color 0x1202be4098203], skip 7, skip 7,
  skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 383, skip 383, skip 1567,
  skip 1567, skip 577, skip 577, branch [skip 1199, color 0xc351914ba501, color 0x24311a148d281, color
  0xc3619100a501, color 0x1602ba2098583], branch [skip 7, color 0x2c020c01bca02, color 0x25311a048b281, color
  0x3864ab345a100, color 0x1182ba2098583], branch [skip 7, skip 7, skip 1359, color 0x42bcac3932180, color
  0x3c050a81bc582], branch [skip 7, skip 7, skip 7, color 0x43e4ab315ba00, color 0x509c0ab203d82], branch [skip
  7, skip 7, skip 7, skip 7, skip 1407], branch [skip 7, skip 7, skip 7, skip 7, skip 7], skip 7, skip 7, skip 7,
  skip 7, skip 7, skip 7]

private def part140_176_1 (α : Type) (skip color : Nat → α) (branch : List α → α) : α :=
  branch [branch [color 0x5a8cbd5132480, color 0x6402508096201, color 0x2b428cd1b3d82, color 0x2949d50b2480,
  color 0x228cd3315a480, color 0x2e30cd1c3d82, color 0xae30cd1c3d82, skip 48, color 0x128cbb313a480, color
  0x4402488096501, color 0x240a5e0493d01, color 0x2ce30a89c3d82, color 0x3a8ca45133c80, color 0x3a9ca550b3c80,
  color 0x2a8cd3315a480, color 0x3ae30851c4d82, color 0x3d630a89c4d82, color 0x22bb0cd1c3d82, skip 383, skip 383,
  skip 581, skip 1567, skip 1567, skip 483, skip 399, color 0x2c630cd1c3d82, color 0xb440ad1b3d82, color
  0x4b8a9d5132280, color 0x42e30cd1c3d82, skip 432, skip 432, color 0x2ac30cd1bc002, color 0x2ae30cd1c3802, color
  0x2a9b0cd4c3802, color 0x54bb0a81c3d82], branch [color 0x160a5604b8a01, color 0x500c1b315a480, color
  0x5949b30da480, color 0x200cdb315bc80, color 0x54002602a1d03, skip 7, color 0x100cbb313a480, color
  0x45024e0510a01, color 0x250a5b8490a01, color 0x150a0e053ca01, color 0x380ca45933c80, color 0x381ca330dbc80,
  color 0x280cd3315a480, color 0x2b0cdb015a480, color 0x150a0e0491a01, color 0x450a0d0496201, skip 383, skip 383,
  skip 581, skip 1567, skip 1567, skip 483, skip 1584, color 0x6422a52498583, color 0x9e48ab1c3d82, color
  0x280c9b315a480, color 0x5c22a62498503, skip 1584, skip 1584, color 0xd0a0d0496201, color 0x2208d20496281,
  color 0xa08620490d01, color 0x51bc8a81c3d82], branch [color 0x4a94bb30ba480, color 0x5a94bb30ba480, color
  0x528c1b313a480, color 0x5a949b30ba480, color 0x228cbb313c480, color 0x4ae5bb30ba480, skip 7, skip 7, skip 975,
  color 0x1a8cbb313a480, color 0xa9cbb30ba480, color 0x228c3b313a480, color 0x3a9ca3310bc80, color
  0x558cbb293a480, color 0x2a8cbb313a480, color 0xde4bb290a480, color 0x2d8cbb313a480, skip 383, skip 383, skip
  581, skip 1567, skip 1567, skip 483, color 0xa8cbb313a480, color 0x28dbb34ba100, skip 1743, color
  0x4a8b9b315a380, color 0x328cbb395a480, color 0x28cbb313a480, color 0x4288bb0cba100, skip 1743, skip 1743,
  color 0x28650ae4c3982, color 0x358cbb293a480], branch [color 0x55949b30c2480, color 0x210cdb3143c80, color
  0x5402508091a01, color 0x9e50ab1c3c82, skip 7, skip 7, skip 7, color 0x3c0258a096501, color 0x1404a0a0be501,
  color 0x2594c330c2480, color 0x3d94a330c3c80, color 0x2d94d330c2480, color 0x290cdb3142480, color
  0x39c50a89b4482, color 0x440250d096201, skip 383, skip 383, skip 581, skip 1567, skip 1567, skip 483, color
  0x1e024090bd201, color 0x5402508093201, skip 1745, color 0x2d949b30c2480, color 0x41e50ab1c3c82, color
  0x19c40a81b3c82, color 0x29c40a81b3c82, skip 1745, skip 1745, color 0x40260e095201, color 0x51bc0a81b3c82],
  branch [color 0x648c9c5132480, color 0x2494d330da480, color 0x51325880b9d01, color 0xae28cb1c3d82, skip 7, skip
  7, skip 7, skip 7, color 0x2dc40a89b3d82, color 0x3c942330dbc80, color 0x3c94a330dbc80, color 0x5494e328da480,
  color 0x3ae28831c5582, color 0x3ac28c89b4582, color 0x22ba8cb1c3d82, skip 383, skip 581, skip 1567, skip 1567,
  skip 483, color 0x42e28cb1c2582, color 0x6395cb30ca180, color 0x2c949e38b2480, color 0x4b625890be501, color
  0x1ae28cb1c3802, color 0x2ac40c89b2002, color 0x4615cb10ca180, color 0x5ae28cb1c3802, color 0x2a9d0cb4c3802,
  color 0x52ba8cb1c3802], branch [color 0x150c9b345a480, color 0x2594d330d2480, color 0x1648ab1c3d82, color
  0x9648ab1c3d82, skip 7, skip 7, skip 7, skip 7, skip 7, color 0x66115080ba181, color 0x3814a330d3c80, color
  0x2abc8ab1c3d82, color 0x3ae50831c4d82, color 0x3ac48a89b4582, color 0x22bc8ab1c3d82, skip 383, skip 581, skip
  1567, skip 1567, skip 483, color 0x1c8a4604b9501, color 0x42c48ab1bc582, color 0x2b949b30d2480, color
  0x4e34d08092601, color 0xe0a460493d01, color 0x1320a13b29c04, color 0x2ae50c31bc802, color 0x5ae48ab1c3802,
  color 0x2ae48ab1c3802, color 0x52bc8ab1c3802], branch [skip 255, color 0x260c9c5133c80, color 0x250c1b315bc80,
  color 0x4d0c1b315a480, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, color 0x3d0c9c1932480, skip 255, color
  0x2d0c1b315a480, color 0xd649c2932480, color 0x150c9c2c32480, skip 383, skip 383, skip 581, skip 1567, skip
  1567, skip 483, color 0x650c9c3932480, color 0x50c9c3c32100, color 0x1d0c9c3932480, color 0x390c9c5433a00, skip
  639, color 0x50c1b315a480, color 0x448d9c5432100, color 0x450c9b315a480, color 0x2b9a8cd243802, skip 639, skip
  639], branch [color 0x210cd331da480, color 0x26149b30dbc80, color 0x20149b30dbc80, color 0xac40ab183d82, skip
  7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, color 0x290cd331da480, color 0x290c8331da480, color
  0x3ac50a8984582, color 0x110c9b285a480, skip 383, skip 383, skip 1567, skip 1567, skip 483, color
  0x63949b30da480, color 0x10149b30da480, color 0x1b949b30da480, color 0x429c0ab483d82, color 0x410c8331da480,
  color 0x28440a89b3802, color 0x28450cb1bc002, color 0x28650ab1c3802, color 0xc0b9e6012501, color
  0x503d0ab9b4002], branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, color
  0x520cdb295a480, color 0xa64d3295a480, color 0x520cd3295a480, skip 383, skip 383, skip 581, skip 1567, skip
  1567, skip 483, color 0x3a0cd3315a480, color 0x20cd3315a480, color 0x5a0cd1b932480, color 0x3c94d330dba00, skip
  1695, color 0x20cd3315a480, color 0x420cd3315a480, color 0x420cd3315a180, color 0x2ae50a84c3982, skip 1795,
  skip 1795], branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, color
  0x3de28809c5582, color 0x3a82ba2498503, skip 383, skip 383, skip 581, skip 1567, skip 483, color
  0x1c23a2a298503, color 0x62a2a52498583, color 0xc628831c3d82, color 0x2a0c9e3934480, color 0xd3246148bd01,
  color 0x28650a89c3802, color 0x22a2a63498503, color 0x28628cd9c3802, color 0x5aa2a62498503, color
  0x12a2a62498503], branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, color
  0x3b02ba2498503, skip 383, skip 383, skip 581, skip 1567, skip 483, color 0x4932408091d01, color
  0x6322a52498583, color 0xc648ab1c3d82, color 0x2a649b30dbc80, color 0xd32438489d01, color 0x2ce50a89c3802,
  color 0x2cc50c81bc582, color 0xd32508091a81, color 0xd08620311d01, color 0xd32508491e01], branch [skip 7, skip
  7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 383, skip 383, skip 581, skip
  1567, skip 1567, color 0x1c324090be501, color 0x1d03d22298583, color 0x2c650ab18bd82, color 0x3202bd1498203,
  color 0x1e1ab480c3d82, color 0x2e1d0a8cc3802, color 0x28c40c81e3d82, color 0x28e50a81c3d82, color
  0x289d0ae143802, color 0x50ba8c81c3d82], skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip
  7, skip 7, skip 7, skip 7, skip 383, skip 383, skip 581, skip 1567, skip 1567, skip 483, branch [skip 1199,
  color 0x98d4614ba501, color 0x218a4614bd281, color 0x3a8ca3315bc80, color 0x543d0a81c3d82], branch [skip 7,
  color 0x22c48a81bc582, color 0x250a560493281, color 0x380ca3315bc80, color 0x52bc8a81c3d82], branch [skip 7,
  skip 7, skip 1359, color 0x3a8ca3315b980, color 0x3a9c0c84e3d82], branch [skip 7, skip 7, skip 7, color
  0x2394ab30da480, color 0x50bd0ab1c3802], branch [skip 7, skip 7, skip 7, skip 7, skip 1407], branch [skip 7,
  skip 7, skip 7, skip 7, skip 7], skip 7, skip 7, skip 7, skip 7, skip 7, skip 7]

private def part140_176_2 (α : Type) (skip color : Nat → α) (branch : List α → α) : α :=
  branch [branch [skip 111, color 0x42e21b048d201, color 0x52c2360489201, color 0x32c236048d201, skip 48, skip
  217, skip 975, color 0x22c253048ba01, color 0x42d253048e201, color 0x24adbc5132580, color 0x42c21b048d201,
  color 0x2adcbd5132480, color 0x5ac236048d201, color 0x382b0cd1e4582, color 0x2c2535c89a01, color
  0x42c236048d201, color 0x12c236048d201, skip 383, skip 383, color 0x5acad5133a00, skip 1567, skip 1567, color
  0x5acbd5132180, color 0x35acbb310c200, skip 399, skip 1743, color 0x52c036048d201, color 0x52c236048d201, skip
  432, skip 432, skip 1743, skip 1743, color 0xac063048d201, color 0x552b0c01e3d82], branch [color
  0x3642560489201, color 0x4b2b5450e3c82, skip 48, skip 977, skip 146, color 0x25c256048ba01, skip 146, color
  0x212cc55132580, color 0x46421e048d201, color 0x64250d886181, color 0x2cac8c51b3d82, color 0x3cac8851b4582,
  color 0x642565c81a01, color 0x24ac8c51b3d82, color 0x3b2b0d51c3c82, skip 383, skip 383, color 0x582cab3143a00,
  skip 1567, skip 1567, color 0x645452048e581, color 0x48cb4ab1c3d02, skip 399, skip 1745, color 0x2cb40ad1b3d82,
  color 0x1cb28c54b3d82, skip 432, skip 432, skip 1745, skip 1745, color 0xc5056648a001, color 0x54ac8c01b3d82],
  branch [color 0x53425e0309201, color 0xab28c51b3d82, skip 48, color 0x4dc5320489501, color 0x25c2560489181,
  color 0x5cac8c51b3c82, color 0x2db40a89b3d82, color 0x15c6520489181, color 0x25c61a0489501, color
  0x5dc2560489181, color 0x2ab28c51b3d82, color 0x3ab28851b4582, color 0x3ab28c89b4582, color 0x46455a0489501,
  color 0x3ab28c51b3d82, skip 383, color 0x62dab314ba00, skip 1567, skip 1567, color 0x62dcd5132180, color
  0x362dcb30cba00, skip 495, color 0x42b28c51b3d82, color 0x4b425e0309501, skip 432, skip 432, color
  0x462dcd5132180, color 0x25c2560489281, color 0xe405a0489501, color 0x52b28c01b3d82], branch [color
  0x53421e038d201, color 0x54639a0309501, color 0xabb0ab184582, skip 48, color 0x4c639b048a501, color
  0x21c3d6048a181, color 0x5bab0c3183c82, color 0x25c21e048bd01, color 0x2b4c0a8983d82, color 0x41e162048d181,
  color 0x59c3d6048a181, color 0x2abb0ab184582, color 0x1abb02b384582, color 0x3acb0a8984582, color
  0x4039e5c8a501, color 0x14039e5c8a501, skip 383, skip 383, skip 1567, skip 1567, color 0x64639a048d581, color
  0x302c9b30dba00, skip 399, color 0x4c639a048d581, color 0x63439e048a501, skip 432, skip 432, color
  0x14539e048a581, color 0x24639a048d281, color 0xc039e600a501, color 0x50348ab9b4002], branch [skip 48, color
  0x4d4236048d201, color 0x2aca8c14db982, color 0x45424e030d201, color 0x25425e030ba01, color 0x51dc838299203,
  skip 263, color 0x45421e030d201, skip 180, color 0x9da838499203, skip 180, color 0x39d83e0299203, color
  0x3acb0ad1c3d82, skip 383, skip 383, color 0x52cab315ba00, skip 1567, skip 1567, color 0x3024d2b15b980, color
  0x29ab0cd4c3d82, skip 399, color 0x42cb0ad1bc582, color 0xab40ad1b3d82, skip 1695, skip 432, skip 432, color
  0x422cd3315a180, color 0x2acb0ad1db802, skip 1795, skip 1795], branch [skip 48, color 0x4d45320489501, color
  0x2342560489181, color 0x45424e0309501, color 0x25425e0309501, color 0x542cba2298583, color 0x1346520489181,
  color 0x25461a0309501, color 0x5b42560489181, color 0x5d424e0309501, color 0x123a4ab09b84, color
  0x3c583ab299203, color 0x382b0cd1c3d82, skip 383, skip 383, color 0x22cad5133a00, skip 1567, color
  0x6354520489581, color 0x1342560489281, color 0x14c2528309581, color 0x8340ad1b3d82, color 0x32dad39498203,
  skip 432, skip 432, color 0x1342560489581, color 0x2342560489281, color 0xd40620309501, color 0x12dad3c498203],
  branch [skip 48, color 0x434536048a501, color 0x28ca8c11e3d82, color 0x5cab5450e3c82, color 0x28ab0c51e3d82,
  color 0x2cd30a89e3d82, color 0x445156030a181, color 0x28ab0c5183d82, color 0x4054565b0a181, color
  0x28ab0c51e3d82, color 0x38ab0851e4582, color 0x3cab0c09e4d82, color 0x38ab0cd1c3d82, skip 383, skip 383, color
  0x2cad5133a00, skip 1567, skip 1567, color 0xcab0d51c3d82, skip 399, color 0x2cc30ab18bd82, color
  0x38229d5133a80, skip 432, skip 432, color 0x28ab0cd1bc002, color 0x28ab0c51db802, color 0x28ab0c5163802, color
  0x50ab0c01e3d82], branch [skip 48, color 0x4b4536048a501, color 0xdab99ce0203, color 0x5cd30ab1c3c82, color
  0x23425e048bd01, color 0x29340a89b3d82, color 0x436162048d181, color 0x4a13a4c309b84, color 0x5b42508096181,
  color 0x42b40ad1b3d82, color 0x23dad38c98203, color 0x213a4c309b84, color 0xdad3b498203, skip 383, skip 383,
  color 0x12cad50b3a00, skip 1567, skip 1567, color 0x145456030a581, skip 399, color 0x2c4b0d31bc582, color
  0x39229d50b3a80, skip 432, skip 432, color 0x40dad3b498203, color 0x50dad3c498203, color 0x58dad3c498203, color
  0x10dad3c498203], skip 48, branch [skip 119, skip 119, color 0x24c532048e501, color 0x64c153048a181, color
  0x24c51b048a501, color 0x54c236048d181, color 0x54c532048bd01, color 0x54c2360489d01, color 0x14c536048a501,
  skip 383, skip 383, color 0x12cad5133a00, skip 1567, skip 1567, color 0x12cbd5132180, color 0x312cbb30dc200,
  skip 399, skip 1751, skip 1751, color 0x3112ba2498583, color 0x4d424b030d601, skip 432, skip 432, skip 1751,
  color 0xcc063048a501, color 0x2d24491d08305], branch [color 0x181aba2498583, color 0x81aba2498583, color
  0x523a14b09b84, color 0x20456548a181, skip 383, skip 383, color 0x1acad5133a00, skip 1567, skip 1567, color
  0x645452048e181, color 0x1aca8d54c3d82, skip 399, skip 601, skip 530, color 0x4dba9d1932280, color
  0x4ac28c91dbd02, skip 432, skip 432, skip 503, color 0xc5052048e181, color 0x101ad3c498203], branch [color
  0x644152048e181, color 0x44248d885181, color 0x40a0a331a9384, color 0xa0a4cb11b84, color 0x4c454e058a501, skip
  383, skip 383, color 0x1acab3143a00, skip 1567, skip 1567, color 0x645452048e581, color 0x20a0a4bb29184, skip
  399, skip 1753, skip 1753, color 0x2dcb0ad1cbc02, color 0x4dab0d51cbc02, skip 432, skip 432, skip 1753, color
  0x2dab0c51cb802, color 0x40a0a4bb29904], branch [color 0x425156048b981, color 0x5a4256048b981, color
  0x3a425e048bd01, color 0x2425e5c89d01, color 0x42425e048bd01, skip 383, color 0x602dab314ba00, skip 1567, skip
  1567, color 0x1adcd0132180, color 0x31adcb30c8200, skip 399, color 0x49adcd0132180, color 0x49adcd3930200,
  color 0x3512ba2498583, color 0x4a425e030bd01, skip 432, skip 503, color 0xa405e048bd01, color 0x1aab0c54d9802],
  branch [color 0x624152048e181, color 0x5c54d080a6181, color 0x4aa39cbb09404, color 0x42a3a33189384, color
  0x52a44b1188605, skip 383, color 0x52cab315ba00, skip 1567, skip 1567, color 0x625452048e581, color
  0x22a3a4bb09184, skip 399, color 0x42cb0a89bc582, skip 530, color 0x3514ba2298583, color 0x4ac30a89dbd02, skip
  432, color 0x5acb0a89bc002, color 0x42a3a14b09b84, color 0x52cb0a89db802], branch [skip 263, skip 263, color
  0x1dc162048d181, color 0x40156548a181, color 0x15c162048d181, skip 383, skip 383, color 0x5acac5133a00, skip
  1567, skip 1567, color 0x5aca45133980, color 0x164152048e181, skip 399, color 0x4dac255133980, color
  0xab48c51b3d82, skip 560, skip 647, skip 432, skip 432, color 0x5c2ca55133980, color 0x264152048e181, skip
  647], branch [color 0x1daca55133c80, color 0x2e2b0c5183d82, color 0x3aab04d184582, color 0x3acb0a8984582, color
  0x42451e048a501, skip 383, skip 383, skip 1567, skip 1567, color 0x62541a048e581, color 0x12461a048d281, skip
  399, color 0x4a461a048d581, color 0x1a461a048d281, color 0x42ab0c5183d82, color 0x4a461a030d601, skip 432, skip
  432, color 0x12451e048a501, color 0x28244b1508605], branch [skip 383, skip 383, color 0x2cdad5133a00, skip
  1567, skip 1567, color 0x5c5456048a181, color 0x211aba2498283, skip 399, color 0x43ab0cd1bc582, color
  0xbb40ad1b3d82, skip 651, skip 564, skip 432, skip 432, color 0x2bab0cd1bc002, color 0x2bab0c51db802, skip
  651], branch [skip 383, skip 383, color 0x52cab315ba00, skip 1567, skip 1567, color 0x2acd3315a180, color
  0x32acd330dba00, skip 399, color 0x4aab0d51e3c02, color 0xab40ad1b3c02, skip 1803, skip 1803, skip 432, skip
  432, color 0x42acd3315a180, color 0x61acd3315ba00, skip 1703], branch [skip 383, skip 383, color
  0x5aac850133a00, skip 1567, color 0x4bab0851bc582, color 0x2423a33189384, skip 399, color 0x43ab0851bc582,
  color 0xbb28851b4582, color 0x3092ba2498583, color 0xc23a33189384, skip 432, color 0x282b0cd1bc002, color
  0x282b0c51db802, color 0x45a3a33189384], branch [skip 383, skip 383, color 0x1842565c89a81, skip 1567, color
  0x5854525c89e01, color 0x1042565c89a81, skip 399, color 0x4842562c89d81, color 0x2bb48a89b4582, color
  0x822a4b989404, color 0x593653e298203, skip 432, color 0x1542560489d81, color 0x2042565c89a81, color
  0x28239cbb09404], branch [skip 383, skip 383, color 0x592cad5033a00, skip 1567, skip 1567, color
  0x100456548a281, skip 399, color 0x4d5456048a581, color 0x2a430ab18bd82, color 0x3012ba2498583, color
  0x32a4631c88505, skip 432, skip 432, color 0x200456548a281, color 0x4653a0ba83609], branch [skip 383, skip 383,
  color 0x1acad50b3a00, skip 1567, skip 1567, color 0x145456048a581, skip 399, color 0x2bc30cd1c3d82, color
  0xbb40ad1b3d82, color 0x2bc30ad1c3d82, color 0x43ab0cd1c3d82, skip 432, skip 432, color 0x2bab0cd1c3802, color
  0x2bab0cd1c3802], skip 383, skip 383, branch [skip 1567, skip 1567, skip 1345, skip 399, color 0x482dad3932180,
  color 0x302cad5133a00, skip 432, skip 432, color 0x402cad5132180, color 0x282cad5133a00], skip 1567, skip 1567,
  branch [skip 399, color 0x2cc30ab18bd02, color 0x482dad3932180, skip 432, skip 432, color 0x265452048e281,
  color 0xe4062048d581], branch [skip 399, color 0x4c2b0d51bc582, color 0x3b2c9b30dba00, skip 432, skip 432,
  color 0x1223a4bb09184, color 0x94062048d281], skip 399, branch [skip 432, skip 432, skip 1359, color
  0x3cada55133980, color 0x3c4b0a81bc502], branch [skip 432, skip 432, skip 1361, color 0x28b40ad1b3802, color
  0x50b40a81b3d82], branch [skip 432, skip 432, color 0x44adad3932180, color 0x2c2b0c51db802, skip 1407], branch
  [skip 432, skip 432, color 0x2cab0c81bc502, color 0x2cab0c51db802, skip 1411], skip 432, skip 432, branch [],
  branch [], branch [], branch []]

private def part140_176_3 (α : Type) (skip color : Nat → α) (branch : List α → α) : α :=
  branch [skip 111, branch [color 0x55aa31148d201, color 0x24acbd5132480, color 0x1e2a530309201, skip 7, skip 7,
  skip 111, skip 111, skip 111, skip 111, skip 111, color 0x62a531c89201, color 0x2a828c31e3d82, color
  0x5e2a53148ba01, color 0x3e050a89b4582, skip 111, skip 111, skip 383, color 0x62dcb314ba00, skip 1567, skip
  1567, color 0x62dbb314a180, color 0x362dcb30cba00, skip 111, color 0x4e2a5b100d201, color 0x4e2a5b130d201, skip
  111, skip 111, skip 111, skip 111, skip 111, color 0x52da8c31e3802], branch [color 0x5e2936050ca01, color
  0x25acbb3152480, color 0x562a360489201, skip 7, skip 7, skip 217, skip 975, color 0x262a53048ba01, color
  0x25ac3b3152580, color 0x462a1b048d201, color 0x62a361d0ca01, color 0x4e2a36050ca01, color 0x3a848ab194582,
  color 0x624b62d89d01, color 0x462a35050ca01, color 0x162a53058ca01, skip 383, color 0x585cab3153a00, skip 1567,
  skip 1567, color 0x5acbb3152180, color 0x35acbb310c200, color 0x1caa430489201, color 0x54a836048d201, color
  0x4e2a53030ca01, color 0xe2a43048ba01, color 0x162a56048b201, skip 1743, skip 1743, color 0xe2863050ca01, color
  0x52b40a8193d82], branch [skip 799, skip 799, color 0x20d2939498203, skip 7, skip 7, skip 217, skip 975, color
  0x25295b3c8d201, color 0x2b840a8993d82, color 0x45a91a248e501, skip 255, skip 255, skip 799, skip 799, skip
  799, color 0x1529365c8d201, skip 383, skip 383, color 0xac9c5133a00, skip 799, skip 799, skip 799, color
  0x30ac1b310ba00, color 0x1d2a31148d201, color 0xacbc39b2100, skip 1743, skip 639, color 0xd29433c8d201, color
  0x4528bc09b2100, skip 1743, skip 1743, skip 639, skip 639], branch [color 0x1dab9d5132480, color
  0x2c621b130d201, color 0x1c2a1b030d201, skip 7, skip 7, skip 217, skip 975, color 0x242a1b3c8d201, color
  0x24639b2c8d201, color 0x142a1b1c8d201, color 0x42a1b1c8d201, color 0x2a840ab1e3d82, color 0x3a850a9834582,
  color 0x3a850a89b4582, color 0x42a1b548e201, color 0x142b9a248e501, skip 383, skip 383, skip 1567, skip 1567,
  color 0x4a850ab1bc582, color 0x35ac9b310ba00, color 0x4c2a1b148d201, color 0x382cbb31da100, color
  0x1a940ab483d82, color 0xc2a1b3c8d201, color 0x4128bb09da100, skip 1743, skip 1743, color 0xc2a1b600d201, color
  0x50350ab9e4002], branch [skip 7, skip 7, skip 217, skip 975, color 0x1a2cbd5132480, color 0x5228bd0932480,
  skip 259, color 0x432a18a0b6501, skip 259, color 0x2a2cbd5132480, color 0x3e028c89e4582, color 0x2a5cbd5132480,
  color 0x1a5cbd28b2480, skip 383, skip 383, color 0x4dcad5133a00, skip 1567, skip 1567, color 0x22cbd5132180,
  color 0x30acbb310c200, color 0xa2cbd3932480, color 0x22dbd3cb2100, skip 1743, skip 643, color 0x22cb8d132480,
  color 0x4228bd0cb2100, skip 1743, skip 1743, skip 643, skip 643], branch [skip 7, skip 7, skip 217, skip 975,
  color 0x252a5b130ba01, color 0x252ca3130ad01, color 0x652132948a181, color 0x42b21e130d201, color
  0x5a5cbe2934480, color 0x5ab24e130d201, color 0x2d2a361489a01, color 0x2c236148d201, color 0x152a362489501,
  skip 383, skip 383, color 0x22cdb315ba00, skip 1567, color 0x5acbb315a180, color 0x322cbb310c200, color
  0x22cbe3db4100, skip 1743, color 0x54aa36100d201, color 0xd2a43130ba01, color 0x132352ac8a301, skip 1743, skip
  1743, color 0xd2632900a501, color 0x142d06049aa03], branch [skip 7, skip 7, skip 217, skip 975, color
  0x21aa53030ba01, color 0x252cd30309a01, color 0x11aa63030d181, color 0x41aa1b030d201, color 0x1d2a530309a01,
  color 0x59aa4b030d201, color 0x3b52860498a03, color 0x452a350489a01, color 0x152a530309a01, skip 383, skip 383,
  color 0x24e2b315ba00, skip 1567, color 0x602cbb315a180, color 0x322cbb310c200, color 0x49aa430309201, skip
  1743, color 0x4d28530309a01, color 0x9aa43030ba01, color 0x152a530309a01, skip 1743, skip 1743, color
  0xd28530309a01, color 0x54940a81e3d82], branch [skip 7, skip 7, skip 217, skip 975, color 0x20d2860498a03,
  color 0x1362532c8e201, color 0x212cbb340a580, color 0x432a1b648d201, color 0x32a309895201, color
  0x42850ab1c3d82, color 0x20d2860498a03, color 0x1362532c89a01, color 0x32a53548e201, skip 383, skip 383, color
  0x25cab310ba00, skip 1567, skip 1567, color 0x12cbb30da180, color 0x1b2a43148d201, color 0x12cbb30da100, color
  0x1c040ab163d82, color 0x20a2848218d83, color 0x412cbb30da100, skip 1743, skip 1743, color 0xb2a63600d201,
  color 0x10d2be4498203], skip 7, skip 7, skip 217, skip 975, branch [skip 807, color 0x22a531c8ba01, color
  0x3daa36248bd01, color 0x5a828c09e3d82, color 0x22a53548ba01, skip 383, color 0x61ad83314ba00, skip 1567, skip
  1567, color 0x1adbb314a180, color 0x31adcb30cba00, color 0x1a2a43148ba01, color 0x522a53048ba01, skip 1743,
  color 0x4a2a5b380d201, color 0x5d52860498a03, color 0x10aa3624b3d01, skip 1743, color 0xae3224b3d01, color
  0x52828c1ce3d82], branch [skip 807, color 0x1da8bb0952480, color 0x2b850a8994582, color 0x3a850a8994582, color
  0x244b52d0e201, skip 383, color 0x548ab095ba00, skip 1567, skip 1567, color 0x528bb095a180, color
  0x30acbb30d4200, color 0x1a2cc3150e201, color 0x4a2b26048d301, skip 1743, color 0x4a23b6280cd01, color
  0x1a840a8c93d82, color 0x1a840a8993d82, skip 1743, color 0x5d54be4298203, color 0x52840a8993d82], branch [skip
  263, skip 807, skip 807, skip 807, skip 807, skip 383, skip 383, color 0x5cc2b315ba00, skip 807, skip 807, skip
  807, color 0x35acbb310c200, color 0xa2cbc3932580, color 0x22cbc3c32100, skip 1743, skip 647, skip 647, skip
  807, skip 807, skip 807, skip 807, skip 647], branch [color 0x42a1b1c8d201, color 0x5c2a1b248e501, color
  0x3a850a9864582, color 0x5a840a89e3d82, color 0x42a1b548e201, skip 383, skip 383, skip 1567, skip 1567, color
  0x642a1b248e501, color 0x322cbb310c200, color 0x442a1b148d201, color 0x52231e048a301, skip 1743, color
  0x4c2b9a200e501, color 0x4c2a1b230e501, color 0xc2a1b248bd01, color 0x142b1a248d301, skip 1743, color
  0x642a1b248e501], branch [skip 383, skip 383, color 0x182a361c8d201, skip 1567, skip 1567, color
  0x35cb9a932480, color 0x102a361c8d201, color 0x202a43148d181, color 0x502a561c8b201, skip 1743, skip 651, skip
  651, color 0x82a431c8ba01, color 0x102a531c8e201, skip 1743, skip 1743, skip 651], branch [skip 383, skip 383,
  color 0x54bab295c200, skip 1567, skip 1567, color 0x52cbb315a180, color 0x32dcd3310ba00, color 0x1daa43148d201,
  color 0x55aa4e050b201, skip 1743, skip 1803, skip 1803, color 0x29ad0c04e1d82, color 0x42c8bb0d5a100, skip
  1743, skip 1743, skip 1703], branch [skip 383, skip 383, color 0x62ac83315ba00, skip 1567, color
  0x2acbb315a180, color 0x32acbb310c200, color 0x2b828c9ce4582, color 0x2b850a9ce4582, skip 1743, color
  0x2b850a9ce4582, color 0x5952860498a03, color 0x18040a89e3d82, skip 1743, skip 1743, color 0x28040a9ce3d82],
  branch [skip 383, skip 383, color 0x2b850a89e4582, skip 1567, color 0x4b850a89bc582, color 0x30cdbb290c200,
  color 0x2b828c89e4582, color 0x5023562c89b01, skip 1743, color 0x2b850a89e4582, color 0x1b850a8ce4582, color
  0x1b850a89e4582, skip 1743, skip 1743, color 0x2b850a89e4582], branch [skip 383, skip 383, color
  0x5adcab3103a00, skip 1567, skip 1567, color 0x32dcbb310c200, color 0x182a43148d201, color 0x242b26048d301,
  skip 1743, color 0x4c2a53500e201, color 0x482a53530e201, color 0x82a43548ba01, color 0x1042362c8d201, skip
  1743, color 0x82a53548e201], branch [skip 383, skip 383, color 0x1dcab290ba00, skip 1567, skip 1567, color
  0x1dcbb290a180, color 0x192a432489501, color 0x1acbb30da100, skip 1743, color 0x492bb2200e501, color
  0x5bd2ba2498603, color 0x92a43248bd01, color 0x41acbb30da100, skip 1743, color 0x2b850ae1c3d82], skip 383, skip
  383, branch [skip 1567, skip 1567, skip 1345, color 0x83cab315ba00, color 0x583cab315ba00, color
  0x304bab395c200, color 0x462c80b15ba00, color 0x4048ab095ba00, skip 1743, color 0x304bab295c200], skip 1567,
  skip 1567, branch [color 0x302cb8b932180, color 0x382cbb315a180, skip 1743, color 0x584bab315a180, color
  0x32cb8b15a180, color 0x4028bb095a180, skip 1743, color 0x2c850ae1bc582], branch [color 0xb2cbb30dc200, color
  0x32cbb30da100, color 0x3b2c9b310ba00, color 0x32cbb310c200, color 0x432cbb30da100, skip 1743, color
  0x5a52ba2498283], branch [skip 1199, skip 1743, skip 1743, color 0x9aa43100d201, color 0x152d3a2298583], branch
  [skip 1200, skip 1743, skip 1743, color 0xd2056048a301, color 0x11e3d22298583], skip 1743, branch [color
  0xcaa43380d201, color 0x3cb8ab09da100, skip 1743, skip 1743, skip 1407], branch [color 0x31940a84e1d82, color
  0x1532562c8b201, skip 1743, skip 1743, skip 1411], branch [], branch [], skip 1743, skip 1743, branch [],
  branch []]

private def part140_176_4 (α : Type) (skip color : Nat → α) (branch : List α → α) : α :=
  branch [branch [skip 7, skip 7, skip 7, skip 209, color 0x2a9a8c51b3d82, color 0x2a9c0a89b3d82, skip 263, color
  0x45321e630d201, skip 267, skip 799, skip 799, skip 799, color 0x3a9a8c51b3d82, skip 383, skip 383, color
  0x514ab315ba00, skip 799, skip 799, skip 799, color 0x2d1a8cb1c3d82, color 0x1d3246130d201, color
  0x429a8c51b3d82, skip 495, skip 799, color 0x1a9a8c51b3802, color 0x2a9c0a89b3802, skip 593, skip 593, skip
  799, skip 799], branch [skip 7, skip 7, skip 7, skip 209, color 0x25325e130bd01, color 0x543cba2298583, skip
  807, color 0x25361a6309501, color 0x36250d8b9181, color 0x282a8c51b3d82, color 0x382a8c89b4582, color
  0x202a8c51b3d82, color 0x382a8c51b3d82, skip 383, skip 383, color 0x214ad5133a00, skip 1567, color
  0x4d2a8831bc502, color 0x182a8cb4c3d02, color 0x402a8c51b3d82, skip 495, color 0x102a8c51b3d82, color
  0xd3246130bd01, color 0x282c0c89b3802, skip 593, skip 593, color 0x282c0cd133802, color 0x12babe4498203],
  branch [skip 7, skip 7, skip 7, skip 209, color 0x25325b8309d01, color 0x592a8c09b3d82, skip 807, color
  0x64aa8c3183d82, color 0x59b25080be181, color 0x5d324e0309d01, color 0x3caa8851b4582, color 0x24aad450b3d82,
  color 0x3caa8c51b3d82, skip 383, skip 383, color 0x214ad5133a00, skip 1567, color 0x5caa8cb1bc502, color
  0x1532560309a81, color 0x49b2460309501, skip 495, color 0x44aa8c5133d82, color 0xd32438309d01, color
  0x2cac0c89b3802, skip 593, skip 593, color 0xd30620309d01, color 0x54aa8c01b3d82], branch [skip 7, skip 7, skip
  7, skip 209, color 0x18aa8c51b3d82, color 0x41309cbb29404, skip 807, color 0x28840ad1b3d82, color
  0x43250d8be181, color 0x28aa8c51b3d82, color 0x382a8cd1b4582, color 0x38aad451b0d82, color 0x38aa8cb1c3d82,
  skip 383, skip 383, color 0x18aa8c3103d82, skip 1567, skip 1567, skip 693, color 0x30aa8c51b3d82, color
  0x40aa8c51b3d82, color 0x10aa8c51b3d82, color 0x18aa8c51b3802, color 0x28ac0cd1b3802, skip 593, skip 593, color
  0x28ac0cd133802, color 0x50aa8c31e3802], skip 7, skip 7, skip 7, skip 209, branch [skip 807, color
  0x2625bdc8d181, skip 807, color 0x39aa8c89b4582, color 0x3e55a5c8e501, skip 383, color 0x6015ab314ba00, skip
  1567, skip 1567, color 0x195cd5132180, color 0x3195cb30cba00, skip 625, color 0x41aa8c51b2582, skip 495, color
  0x4a5a5bb80e501, color 0x5862d38c9da03, color 0x29ac0c89b2002, skip 503, color 0xa5a5e600bd01, color
  0x1baa8c04b1d02], branch [skip 807, color 0x264d0d8be181, skip 807, color 0x39aa8809b4582, color
  0x23aa8c89b4582, skip 383, color 0x394ab3154200, skip 1567, skip 1567, color 0xd3cba2298583, color
  0x18aa8cb4c3d02, color 0x653cba2298583, skip 626, skip 495, color 0x2abc0a89b3d82, color 0x5d3cbe6298203, color
  0x29aa8c09b3802, skip 593, color 0x5d3cbe4298203, color 0x53aa8c89b4002], skip 807, branch [color
  0x1b94a52933c80, skip 807, color 0x3e2a84b184582, color 0x3b2a8c8984582, color 0x2651a5c8e501, skip 383, skip
  383, skip 1567, skip 1567, color 0x3394a5305b980, color 0x1e2a8c3403d02, color 0x462a8cb183d82, color
  0x462a8c3183d82, skip 495, color 0x4a3b9e600a501, color 0x562a8c3183d82, color 0x182a8c51b3802, color
  0x282c0c89b3802, skip 593, color 0x502a8c31db802], branch [skip 383, skip 383, color 0x18625098be281, skip
  1567, skip 1567, color 0x586250d8be181, color 0x106250d8be181, color 0x48624090bd181, color 0x55e25080bb181,
  skip 495, skip 651, skip 651, color 0x86243dc8d181, color 0x106250d8bb181, skip 593, skip 593, skip 651],
  branch [skip 383, skip 383, color 0x514ad2933a00, skip 807, skip 807, skip 807, color 0x3294d330dba00, color
  0x32aa8cd1b3c02, color 0x4aaa8cd1b3c02, skip 495, skip 1803, skip 1803, skip 807, skip 807, skip 593, skip 593,
  skip 807], branch [skip 383, skip 383, color 0x5a94855133a00, skip 1567, color 0x4baa8831bc502, color
  0x1baa8834c1d02, color 0x33aa8851b4582, color 0x4baa8851b4582, skip 495, color 0x41aa883cb4582, color
  0x5962d38c98203, color 0x182a8c09b3802, skip 593, skip 593, color 0x282c0cd1b3802], branch [skip 383, skip 383,
  color 0xbaad43180d82, skip 1567, color 0x3d2a8c09b3d02, color 0x1d2a8c0c33d02, color 0x33aa8c89b4582, color
  0x43aa8c09b4d82, skip 495, color 0x43aa8c89b4582, color 0x53aa8c89b4582, color 0x1baa8c89b4002, skip 593, skip
  593, color 0x2bad0c89b4002], branch [skip 383, skip 383, color 0x6114ab285ba00, skip 1567, skip 1567, color
  0x1a2a8c340bd02, color 0x1865425c89501, color 0x422a8c51b3d82, skip 495, color 0x422a8cb9b4582, color
  0x5862d3b498203, color 0x865425c8bd01, color 0x2a2c0c89b3802, skip 593, color 0x2a2c0cd1b3802], branch [skip
  383, skip 383, color 0x194ad28b3a00, skip 1567, skip 1567, color 0x4baa8c31dbd02, color 0x33aa8c51b3d82, color
  0x43aa8c51b3d82, skip 495, color 0x43aa8c51b3d82, color 0x43aa8cb1c3d02, color 0x96243dc8e501, color
  0x2bac0c89b3802, skip 593, color 0x2bad0cb1c3802], skip 383, skip 383, branch [skip 1567, skip 1567, skip 1345,
  color 0x6014ad5133a00, color 0x394ad5133a00, skip 495, color 0x3014ad5133a00, color 0x4594855133a00, color
  0x4014ad5133a00, skip 593, color 0x3014ad2933a00], skip 1567, skip 1567, branch [color 0x34aad450b3d82, color
  0x44aa8c31bcd02, color 0x4815ad3932180, color 0x2caab380b1d02, color 0x2cac0d09b3802, skip 593, color
  0x2cad0c01b3d02], branch [color 0x41aa8cb4c3d02, color 0x41aa8cb4c3d02, skip 495, color 0x2b149b30dba00, color
  0x29aa8c0431d02, color 0x29ac0c8cb3802, skip 593, color 0x29ad0c0433d02], branch [skip 1199, skip 593, skip
  593, color 0x2b2c0cd1b3802, color 0x532a8c01b3d82], branch [skip 1200, skip 593, skip 593, color
  0x2c2c8c51b3802, color 0x542a8c01b3d82], skip 495, branch [color 0xce3c2380e501, color 0x3cbdad51b2100, skip
  593, skip 593, skip 1407], branch [color 0x1d2a8c01b3d82, color 0x2d2c0c89b3802, skip 593, skip 593, skip
  1411], branch [], branch [], skip 593, skip 593, branch [], branch []]

private def part140_176_5 (α : Type) (skip color : Nat → α) (branch : List α → α) : α :=
  branch [skip 799, branch [skip 7, skip 7, skip 7, skip 7, color 0xdb283849d203, color 0x65b483829d203, skip
  259, color 0x234618e085201, skip 259, skip 799, skip 799, skip 799, color 0x134250d886201, skip 383, skip 383,
  color 0x494ab3143a00, skip 799, skip 799, skip 799, color 0x4d0d4ab1c3d82, color 0x1b62409085201, color
  0x534256048b201, skip 1745, skip 643, color 0x25b2bc8c98503, color 0x1140a48311e04, skip 1745, skip 1745, skip
  643, skip 643], branch [skip 7, skip 7, skip 7, skip 7, color 0x2342561483a01, color 0x2544a61302d01, skip 807,
  color 0x431a566481201, color 0x5a14db2943c80, skip 807, color 0x2b42561481a01, color 0x4342565481201, color
  0x385d0ab1c3c82, skip 383, skip 383, color 0x214ab3143a00, skip 1567, color 0x214db3143980, color
  0x3214db30c3a00, color 0x34c2560309201, skip 1745, skip 2177, color 0xb62461483a01, color 0x28340a89cb802, skip
  1745, skip 1745, color 0x342566481201, color 0x12b2be4498203], branch [skip 7, skip 7, skip 7, skip 7, color
  0x2542560309a01, color 0x2544d60309a01, skip 807, color 0x401a566301a01, color 0x1d42560309a01, skip 807, color
  0x3db2860498a03, color 0x4042565301a01, color 0x1542560309a01, skip 383, skip 383, color 0x5a04ab3143a00, skip
  1567, color 0x51ca8cb4bc582, color 0x1542560309a01, color 0x4862461301a01, skip 1745, color 0x4d40560309a01,
  color 0x9e246030ba01, color 0x1542560309a01, skip 1745, skip 1745, color 0xd40560309a01, color
  0x51cc0a84b3d82], branch [skip 7, skip 7, skip 7, skip 7, color 0x28b28c1ce3d82, color 0x6034be5298203, skip
  807, color 0x28840ab1dbc82, color 0x462509886201, skip 807, color 0x38351a98e4482, color 0x4011a61b09404, color
  0x20353e5298203, skip 383, skip 383, color 0x28840ab163c82, skip 1567, skip 1567, color 0x2032ba2498283, color
  0x1c62461305201, color 0x546256048b201, color 0x20353a1298583, color 0x18b40a81cbd82, color 0x1462562c83201,
  skip 1745, skip 1745, color 0x28b40ae14b802, color 0x50b40a81e3c82], skip 7, skip 7, skip 7, skip 7, branch
  [skip 807, skip 807, skip 807, color 0x5bb50a89dc482, color 0x2425d548ba01, skip 383, color 0x5994833143a00,
  skip 1567, skip 1567, color 0x195cb3142180, color 0x3195cb30c3a00, skip 2065, color 0x524256048b201, skip 1745,
  color 0x52425e3c8d001, color 0x58b286049d203, color 0x10c25e2483501, skip 1745, color 0xe4652248b801, color
  0x53b50a81cc582], branch [skip 807, skip 807, skip 807, color 0x3ab50809dc482, color 0x22b40a89dbc82, skip 383,
  color 0x514ab3143a00, skip 1567, skip 1567, color 0x52b0d289bc482, color 0x4ab50a89c3d82, color
  0x32dc0a89b3c82, skip 2066, skip 1745, color 0x2ab40a89dbc82, color 0x1ab40a8d5bc82, color 0x1ab40a89cb802,
  skip 1745, color 0x5d34be4298203, color 0x52b40a89cb802], skip 807, branch [skip 807, skip 807, color
  0x3e02881834482, color 0x5a840a89b3c82, color 0x46421d5486201, skip 383, skip 383, skip 1567, skip 1567, color
  0x52840ab1bd482, color 0x14661a2485281, color 0x441a566481201, color 0x541a566483201, skip 1745, skip 2289,
  color 0x1a840ab55bc82, color 0x409a566483a01, color 0x10c21e6483201, skip 1745, color 0x52b40a81dbc82], branch
  [skip 383, skip 383, color 0x421e1c8d201, skip 807, skip 807, skip 807, color 0x1042509886201, color
  0x2062409085181, color 0x5042509883201, skip 1745, skip 651, skip 651, skip 807, skip 807, skip 807, skip 807,
  skip 651], skip 807, branch [skip 383, skip 383, color 0x5a94833143a00, skip 1567, color 0x5814db2942180, color
  0x3294db30c3a00, color 0x60b2ba2498583, color 0x2bcd081cb4582, skip 1745, color 0x20b2ba1498583, color
  0x5932860498a03, color 0x18340a89cb802, skip 1745, skip 1745, color 0x2bb50801cc582], branch [skip 383, skip
  383, color 0x2bb50a8984482, skip 1567, color 0x5bb50a89bc482, color 0x4d328c89c3d82, color 0x43b40a89cd582,
  color 0x1bcc8a89b4582, skip 1745, color 0x2bb50a89cc582, color 0x2d621014d8a06, color 0x1bb50a89cc002, skip
  1745, skip 1745, color 0x2bb50a89cc002], branch [skip 383, skip 383, color 0x5914ab2843a00, skip 1567, skip
  1567, color 0x4a0d4ab0c3d82, color 0x1c62461485201, color 0x544256048b201, skip 1745, color 0x2043d6548a001,
  color 0x5862be3498203, color 0xc62455483a01, color 0x1442565483201, skip 1745, color 0x2a344a80cbd82], branch
  [skip 383, skip 383, color 0x194ab28c3a00, skip 1567, skip 1567, color 0xa303e029d203, color 0x186246148d201,
  color 0x514256048b201, skip 1745, color 0x5043a6248d001, color 0x5bb2ba2498603, color 0x86246248bd01, color
  0x2bb50a81c3c82, skip 1745, color 0x2bb50a81c3c82], skip 383, skip 383, branch [skip 1567, skip 1567, skip
  1345, color 0x6014ab3143a00, color 0x1584ab3143a00, skip 1745, color 0x3014ab395c200, color 0x4594833143a00,
  color 0x4014ab3143a00, skip 1745, color 0x3014ab2943a00], skip 1567, skip 1567, branch [color 0x1c62461485201,
  color 0x1ccc0ab1bcd82, color 0x3814ab3142180, color 0x35345280b9c82, color 0x2d340a81bd482, skip 1745, color
  0x2d340a81bd482], branch [color 0x1962461485201, color 0x514256048b201, skip 1745, color 0x2b149b30c3a00, color
  0x2c8a9c1c33802, color 0x2cb50a89c3802, skip 1745, color 0x2c8d4ab1c3802], branch [skip 1199, skip 1745, skip
  1745, color 0x9e642148d001, color 0x54340a81cbd82], branch [skip 1200, skip 1745, skip 1745, color
  0xd4056048b201, color 0x51cc0a81b3d82], skip 1745, branch [color 0xa63c23c8d001, color 0x43dcab31c2100, skip
  1745, skip 1745, skip 1407], branch [color 0x31b40a8549d82, color 0x29b40a8d4b802, skip 1745, skip 1745, skip
  1411], branch [], branch [], skip 1745, skip 1745, branch [], branch []]

private def tree140_176 (α : Type) (skip color : Nat → α) (branch : List α → α) : α :=
  branch [(part140_176_0 α skip color branch), skip 36, skip 799, skip 799, (part140_176_1 α skip color branch),
  skip 799, branch [branch [color 0x2a30cd1c3d82, color 0x32a30851c3c82, color 0x2ba302b184582, color
  0x54325e048d201, color 0xaa30851c3d82, skip 48, color 0x32c40851a3d82, color 0x2ca28851c3d82, color
  0x5aa30851c3c82, color 0x2ca30809c3d82, color 0x32a48851c3d82, color 0x2aa3045183d82, color 0x5c0a5e0495181,
  color 0x2aa30851c3d82, color 0x3aa30809c4d82, color 0x22bb5050c4d82, skip 383, color 0x2dcad50b3a00, skip 1567,
  color 0x2ddcd50b2180, skip 399, color 0x4addcb310a180, color 0x4addcd50b3a00, color 0x42a30851c3d82, color
  0x42a30851c3d82, skip 432, skip 432, color 0x42ddcd50b2180, color 0x142a5e048d281, color 0x2aa30cd1c3802, color
  0x52a30801c3d82], skip 799, branch [skip 111, color 0x28240ab193d82, color 0x38228cd1c3d82, color
  0x28050ab1c3d82, color 0xaccbb310a480, color 0x5332528489a01, skip 7, skip 7, skip 217, skip 975, color
  0x28240a8993d82, color 0x22dc3b310a580, color 0x28050ae1c3d82, color 0x5dccbb290a480, color 0x3d2286049d203,
  color 0x38250a89e4582, color 0x45a32d48e201, skip 383, color 0x5dcab310ba00, skip 1567, color 0x2dcbb310a180,
  color 0x1a9243148d201, color 0x2ddbb30ca100, skip 1743, color 0x312506029da03, color 0x255a82049d583, color
  0x250a9cc3d82, color 0x42ddbb30ca100, skip 1743, skip 1743, color 0x28250ae1c3d82, color 0x152286049d203],
  branch [color 0x2a2885433982, color 0x55b25e0489d01, color 0x2a28cb1c3d82, skip 7, skip 7, skip 7, skip 209,
  color 0x53a4be2298583, skip 807, color 0x62a2843183d82, color 0x65a50d896181, color 0x2aa28851b3d82, color
  0x3aa28809b4582, color 0x22c28851b3d82, skip 383, color 0x15cad50b3a00, skip 1567, skip 483, color
  0x32a28851b3d82, color 0x3ddcd50b2100, skip 495, color 0x2ba40851b3d82, color 0x42a28831c3d02, color
  0x2aa28c5431802, color 0x435dcd50ca100, skip 593, skip 593, color 0x2aa40cd1b3802, color 0x52a28801b3d82],
  branch [skip 799, color 0x214cdb30c2480, color 0x5432560489a01, color 0x43203e029d203, skip 7, skip 7, skip 7,
  skip 7, color 0x2b250809c3c82, skip 807, color 0x6022883043c82, color 0x594cdb28c2480, skip 807, color
  0x3b228809c5482, color 0x3b203e029d203, skip 383, skip 2145, skip 1567, color 0x15dcb30c2180, color
  0x1e12461485201, color 0x5c5cb30ca100, skip 1745, color 0x632286049d203, color 0x235a82049d583, color
  0x1b228801c3c82, color 0x45c5cb30ca100, skip 1745, skip 1745, color 0x2b250801c3c82, color 0x53228801c3c82],
  branch [skip 799, skip 799, skip 799, color 0x464cda830a501, skip 7, skip 7, skip 7, skip 7, skip 7, skip 807,
  color 0x62a402b183d82, skip 807, skip 807, color 0x3aa48809b4582, color 0x22bd0831c4d82, color 0x605d2b30cba00,
  skip 1567, color 0x4ddcb30d2180, color 0x42a48831c3d82, color 0x42a48831bc582, color 0x42a48831c3d82, color
  0x564cda030d601, color 0x1aa48ab1c3802, color 0x415d4b30ca100, color 0x44dd4b3092180, color 0x162a5e048d281,
  color 0x2aa48ab1c3802, color 0x52a48ab1c3802], skip 799, branch [skip 799, skip 799, skip 799, color
  0x2a502b0c3d82, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 807, skip 807, skip 807, color
  0x22bd02b084582, skip 383, skip 1567, skip 1347, color 0x4993c6148a501, color 0x385d9b30ca100, color
  0x3aa402b183d82, color 0x42a402b183d82, color 0x1a850ab1c3802, color 0x415d9b30ca100, color 0x415dcb30ca180,
  color 0x5a850ab1c3802, color 0x2b850ab1c3802, color 0x50250ab9b4002], skip 799, skip 799, skip 799, skip 799,
  skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 383,
  branch [skip 799, skip 483, skip 1665, skip 1665, skip 1665, skip 1665, skip 7, skip 7, skip 7, skip 7], skip
  799, skip 799, branch [skip 1199, color 0x43ddcb30ca180, color 0x219246148d281, skip 799, skip 799], branch
  [skip 7, color 0x405949b8b2100, color 0x152a56048b281, skip 799, skip 799], branch [skip 7, skip 7, skip 1359,
  color 0x3adca3310b980, color 0x34ddcb290a180], branch [skip 7, skip 7, skip 7, skip 807, color
  0x435dcb28cba00], skip 799, skip 799, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7], branch [branch [color
  0x2c12530489a01, color 0x6402560489a01, color 0x2b428c51b3d82, color 0x2cc30ab183d82, color 0x1c12560309a01,
  color 0x4a930851c3d82, color 0xa930cd1c3d82, skip 48, color 0x4c15320489d01, color 0x12db0cd1c3d82, color
  0x5acb0d51c3c82, color 0x24125e0489d01, color 0x5b4ab998e0203, color 0x2ac30c5183d82, color 0x5c4a508096181,
  color 0x44ab0ad1c3d82, color 0x4233a33189384, color 0x22bb0d51c4d82, skip 383, color 0x2e4ab30d3a00, skip 1567,
  color 0x6514520489d81, skip 399, color 0x4c12560489d81, color 0x4c12560489a81, color 0x3d629b30d2280, color
  0x1c14d20309e01, skip 432, skip 432, color 0x1412560489d81, color 0x2412560489a81, color 0xc10620489d01, color
  0x553b0a81c4d82], skip 799, branch [skip 111, color 0x6292531489a01, color 0x38428c5193d82, color
  0x38428c3193d82, color 0x22e4bb30d2480, color 0x5292361489a01, skip 7, skip 7, skip 217, skip 975, color
  0x285a8c1c13d82, color 0x22e43b310a580, color 0x429263218cd01, color 0x2923098b4a01, color 0x3d4a82021d583,
  color 0x38428c1c95582, color 0x292355489a01, skip 383, color 0x5e4ab30d3a00, skip 1567, color 0x2e4bb30d2180,
  color 0x4a92431489a01, color 0x2e4bb30d2100, skip 1743, color 0x354a921218583, color 0x5d4a82021d603, color
  0x28428c1c93d82, color 0x42e4bb30d2100, skip 1743, skip 1743, color 0x28450ae193d82, color 0x154aba4218583],
  branch [color 0x29928c51b3d82, color 0x2928c51b3d82, color 0xa928cb1c3d82, skip 7, skip 7, skip 7, skip 209,
  color 0x1ac28c51b3d82, skip 807, color 0x62c28c3183d82, color 0x61250d8bc981, color 0x2a9a8c5433d82, color
  0x1ac28854b3d82, color 0x229a8c5433d82, skip 383, color 0x164ab30d3a00, skip 1567, color 0x5a9a8cb4c3d02, color
  0x329a8c5433d82, color 0x429a8c5433d82, skip 495, color 0x2b9d0ad433d82, color 0x42928cb1c3d02, color
  0x1a9a8c5433802, color 0x2a9c0c8cb3802, skip 593, skip 593, color 0x2a9c0cd4b3802, color 0x529a8cb4c3802],
  branch [skip 799, color 0x5b0cba2298503, color 0x3412561481a01, color 0x230c86029d203, skip 7, skip 7, skip 7,
  skip 7, color 0x2b5a8c9cc3d82, skip 807, color 0x4192566481a01, color 0x412509884a01, skip 807, color
  0x230cbe0a98203, color 0x4412565481a01, skip 383, color 0x144ab30d3a00, skip 1567, color 0xb483e029d203, color
  0x4e12461481a01, color 0x4c02560489a01, skip 1745, color 0x620aba1218303, color 0x5b0cba2298603, color
  0x1b450a81cbd82, color 0x2b450a89cb802, skip 1745, skip 1745, color 0xc16526489801, color 0x533a8c81c5582],
  branch [skip 799, skip 799, skip 799, color 0x4314da1309d01, skip 7, skip 7, skip 7, skip 7, skip 7, skip 807,
  color 0x21965a118cd01, skip 807, skip 807, color 0x1aba8834c5582, color 0x6155a1489d01, color 0x4e4ab30d3a00,
  skip 1567, color 0x4ac28c31bd582, color 0x6154b30ca100, color 0x4b65ce38d2180, color 0x4e13da1009d01, color
  0x1b14da1309d01, color 0xc125e1489d01, color 0x46154b30ca100, color 0x43654e10ca180, color 0x2614da1509a81,
  color 0xe14da1009d01, color 0x52ba8cb1c5002], skip 799, branch [skip 799, skip 799, skip 799, color
  0xa940ab183d82, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 807, skip 807, skip 807, color
  0x22bd0ab184582, skip 383, skip 1567, color 0x4bc28c3183d82, color 0x1c93c2118cd01, color 0x38149b30d2100,
  color 0x43c28cb183d82, color 0x42940ab183d82, color 0x993c23c89d01, color 0x41649b30d2100, color
  0x2ac50c3183d82, color 0x285d0ab1c3802, color 0x993e26009d01, color 0x503d0ab9b4002], skip 799, skip 799, skip
  799, skip 799, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7,
  skip 383, branch [skip 799, skip 1345, color 0x6064ab30d3a00, color 0x3864ab30d2100, color 0x2864ab30d2180,
  color 0x3024ab38d4200, skip 7, skip 7, skip 7, skip 7], skip 799, skip 799, branch [skip 1199, color
  0x32c28c01bd582, color 0x2492461489a81, skip 799, skip 799], branch [skip 7, color 0x22c50a81bcd82, color
  0x2492560489a81, skip 799, skip 799], branch [skip 7, skip 7, skip 1359, color 0x3ae4a330d3980, color
  0x543a8b81e4582], branch [skip 7, skip 7, skip 7, skip 807, color 0x50ba8cb1c5002], skip 799, skip 799, skip 7,
  skip 7, skip 7, skip 7, skip 7, skip 7], (part140_176_2 α skip color branch), skip 799, (part140_176_3 α skip
  color branch), (part140_176_4 α skip color branch), (part140_176_5 α skip color branch), branch [skip 799, skip
  799, skip 799, branch [skip 7, skip 7, skip 7, skip 7, skip 7, color 0x21b4da0309501, skip 807, color
  0x21b61a0309501, skip 807, skip 807, color 0x3b5ad60c98203, color 0x41b55a0309501, color 0x11b25e0309501, skip
  383, color 0x625ab314ba00, skip 1567, color 0x6065cb314a180, color 0x3625cb30cba00, color 0x4a664b315b980,
  color 0x49b05a0309501, color 0x9b2460309501, color 0x15325e0309d01, color 0x4265cb314b980, color
  0x21b2560309281, color 0x9b05a0309501, color 0x54aa8c01b3d82], branch [skip 7, skip 7, skip 7, skip 7, skip 7,
  color 0x2434da2b09501, skip 807, color 0x24361a6309501, skip 807, skip 807, color 0x38aa8831e4582, color
  0x3de50a89b4582, color 0x38dd0ab1c3d82, skip 383, color 0x1c325e100d281, skip 1567, skip 1567, color
  0x30a5cb314ba00, color 0x40aa8c31e2582, color 0x4c33de100a501, color 0xc3246130bd01, color 0x28ac0cb1e2002,
  color 0xc355e135a501, color 0x24325e130d281, color 0x4365a6309501, color 0x50aa8c31e3802], skip 7, skip 7, skip
  7, skip 7, skip 7, branch [skip 807, skip 807, skip 807, skip 807, color 0xbaa8cb1a4582, color 0x565ab314ba00,
  skip 1567, skip 1567, color 0x565cb314a180, color 0x30e54b30cba00, color 0x42dc8a89b2582, skip 495, color
  0x4a63da100cd01, color 0x4a34da130e501, color 0x1adc0a89b3802, color 0x4565cb314a180, color 0xa665a100cd01,
  color 0x53aa8c89b4002], skip 807, branch [skip 807, skip 807, skip 807, color 0x5b2a8c0983d82, color
  0x21d5e148a501, skip 383, skip 1567, skip 1567, color 0x4e2a8bb184582, color 0x3265cb30cba00, color
  0x12661a048b501, skip 495, color 0x4a1bde100a501, color 0x4a361a6309501, color 0xa461a148bd01, color
  0x24661a148b501, color 0x241d5e148a501, color 0x502a8c59b3802], skip 807, skip 807, branch [skip 383, color
  0x2e5cb314ba00, skip 807, skip 807, color 0x32e5cb30cba00, color 0x1be3d20a98583, color 0x43aa8831bc582, color
  0x41aa883cb4582, color 0x5962ba0c98603, skip 807, skip 807, skip 807, skip 807], branch [skip 383, color
  0xbaad48984582, skip 1567, color 0x4baa8b89b4582, color 0x30e5cb294ba00, color 0x43aa8c09b2582, color
  0x43aa8b89b4582, color 0x2bbd0a89b4582, color 0x64d44d9908305, color 0x1baa8c89b4002, color 0x2bac0b89a5002,
  color 0x5baa8c89b4002, color 0x2bac0c89b5002], branch [skip 383, color 0x5accab3013a00, skip 1567, skip 1567,
  color 0x32e5cb3093a00, color 0x14655a048b501, skip 495, color 0x422a8cb9b4582, color 0x48355e130a501, color
  0x86542148bd01, color 0x20aa8c31a3802, color 0x20655a5489281, color 0x2a2d0c01b3d82], branch [skip 383, color
  0x1e5ab28cba00, skip 1567, skip 1567, color 0x1e5cb28ca180, color 0x1e5cb28ca100, skip 495, color
  0x2bdd0ab1c3d82, color 0x43dd0ab1c3d82, color 0xdc25e148bd01, color 0x41e5cb28ca100, color 0x41e5cb2892180,
  color 0x2bad0cb1c3802], skip 383, branch [skip 1567, skip 1567, skip 1345, color 0x1065ab314ba00, skip 495,
  color 0x3025ab394c200, color 0x4065ab314ba00, color 0x4065ab314ba00, color 0x4065ab314a180, color
  0x3065ab294ba00], skip 1567, skip 1567, branch [color 0x1065cb314a180, color 0x3865ab314a180, color
  0x4065cb314a180, color 0x4065cb314a180, color 0x1865c9b14ba00, color 0x8665a148d601], branch [color
  0x365cb30ca100, skip 495, color 0x2b659b30cba00, color 0x365cb30cba00, color 0x4365cb30ca100, color
  0x4365cb3092180, color 0x9665a100d281], branch [skip 1200, color 0x1065cb314a180, color 0x2c0ad459b2002, color
  0x8665a100b501, color 0x542a8c01b2582], branch [skip 495, skip 495, skip 495, skip 495, skip 495], branch
  [color 0xcc3da100e501, color 0x43e5ab31ca100, color 0x43e5ab314a180, color 0x24e3da100d281, skip 1407], branch
  [color 0xcb246130bd01, color 0x65e3d2c298203, color 0x4365cb394a180, color 0x24b25e130d281, skip 1411], branch
  [], branch [], branch [], branch [], branch [], branch []], branch [skip 799, skip 799, skip 799, skip 799,
  branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 807, color 0x24649e030a501, skip 807, skip 807,
  skip 807, color 0x3c940a89b4d82, color 0x38948ab1c3d82, skip 383, color 0x24ab3153a00, skip 1567, skip 1567,
  color 0x1464d6030a281, color 0x1c64c20309501, color 0x28940ab163d82, color 0xc64c2030bd01, color
  0x2c940a89b3802, color 0x28950c31bc802, color 0x2464d6030a281, color 0xc6062030cd01, color 0x50940ab1e3802],
  skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 807, branch [skip 807, skip 807, skip 807, skip 807, color
  0x42651e048a501, skip 383, skip 1567, skip 1567, color 0x504a3315b980, color 0x12649a060d281, color
  0x424e1a0489501, color 0x462c8ab183d82, color 0x24b9e648a501, color 0x4a649e030a501, color 0xc621e048bd01,
  color 0x14621e048b501, color 0x4504a3315b980, color 0x62649e058a501], skip 807, skip 807, skip 807, branch
  [skip 383, color 0x13ac8a8984582, skip 807, skip 807, color 0x4020a13b2c184, color 0x4862461489d01, color
  0x43ac8a89b4582, color 0x43ac8a89b4582, color 0x4b948a89b4582, skip 807, skip 807, skip 807, skip 807], branch
  [skip 383, color 0x5904ab2853a00, skip 1567, skip 1567, color 0x1464d6058a281, color 0x1c4d420489501, color
  0x422c8ab1bc582, color 0x422c8ab9b4582, color 0x580cbe3298203, color 0xc6546048a501, color 0x20ac0a81b3d82,
  color 0x2464d6058a281, color 0xc6062058cd01], branch [skip 383, color 0x5984ab28d3a00, skip 1567, skip 1567,
  color 0x53ac8ab1c3d82, color 0x194a460489501, color 0x4bad0ab1c3d82, color 0x43ac8ab1c3d82, color
  0x43948ab1c3d82, color 0x96246048bd01, color 0x3a0cbe4298203, color 0x5bac8ab1c3802, color 0x96062058cd01],
  skip 383, branch [skip 1567, skip 1567, skip 1345, color 0x6584ab3153a00, color 0x2d84ab3152180, color
  0x3584ab3954200, color 0x4584833153a00, color 0x4584ab3153a00, color 0x4584ab3152180, color 0x3584ab2953a00],
  skip 1567, skip 1567, branch [color 0x1c4a460489501, color 0x3cac0ab1bcd82, color 0xc6246048bd01, color
  0x54ac0a89b3802, color 0x5cac0ab18b802, color 0x2cac0ab1bc802], branch [color 0x194a460489281, color
  0x4c2c0ab1bcd82, color 0x328aba1218583, color 0x96246048ba81, color 0x1420a13b2c184, color 0x409aba3248283,
  color 0x96062050ca81], branch [skip 1199, color 0x11cd420489501, color 0x21ca460489281, color 0x9e4c6100a501,
  color 0x532c0a81b3d82], branch [color 0xce246048bd01, color 0x651cbe4288203, skip 1359, color 0x2c2c8ab1bc002,
  color 0x3c2c8ab1bc002], branch [color 0xce3c6380a501, color 0x4394ab31d2100, color 0x2bad0c31bc802, color
  0x2c3c8ab1dc002, skip 1407], branch [color 0xce4c2030bd01, color 0x2c940a89b3802, color 0x2c950c31bc802, color
  0x24e4d6030a281, skip 1411], branch [], branch [], branch [], branch [], branch [], branch []], skip 799,
  branch [skip 799, skip 799, skip 799, skip 799, branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7,
  skip 7, skip 799, skip 799, skip 799, skip 799, color 0x38850ab1c3d82, skip 383, skip 383, skip 799, skip 799,
  color 0x30949b305ba00, color 0x4c1bc6130a501, color 0x34c39e030a501, color 0xc1bc63b0a501, color
  0x14339a2c8b501, color 0x28850cb1bc002, color 0x28840ab1db802, skip 799, skip 799], skip 7, skip 7, skip 7,
  skip 7, skip 7, skip 7, skip 7, skip 7, skip 807, skip 807, skip 807, skip 807, branch [skip 383, skip 383,
  skip 807, skip 807, color 0x31149b2883a00, color 0x48439e148a501, color 0x1149b285a100, color 0x3a2c0ab183d82,
  color 0x48439d530a601, skip 807, skip 807, skip 807, skip 807], branch [skip 383, skip 383, skip 1567, skip
  1567, color 0x4bac0ab183d82, color 0x43ac0ab183d82, color 0x39849b28da100, color 0x3bac0ab183d82, color
  0x43ac0ab183d82, color 0x9439e3c8a501, color 0x41949b28da100, color 0x5b850ab1c3802, color 0x9439e600a501],
  skip 383, skip 383, skip 1567, skip 1567, branch [color 0x4c439e148a501, color 0x1949b305a100, color
  0xc439e3c8a501, color 0x41949b305a100, color 0x31949b185ba00, color 0x8439e648a501], branch [color
  0x63149b30dba00, color 0x3b049b30da100, color 0x1b149b30dba00, color 0x43148330dba00, color 0x43149b30da100,
  color 0x43149b30dba00, color 0x1439e648a281], branch [skip 1199, color 0x2b850cb1bc002, color 0x24c39a148d281,
  color 0xcc39e100a501, color 0x52828cb9b4002], branch [skip 1200, color 0x22848ab1bc002, color 0x25439a048b281,
  color 0x3814a331db900, color 0x52848ab9b4002], branch [color 0xcc39e3c8a501, color 0x14c39a2c8b501, skip 1359,
  color 0xcc39e600a501, color 0x3c050ab1bc002], branch [color 0xcc39e3b0a501, color 0x65c3d61298203, color
  0x14c39d530a601, color 0x55c2ba2118283, skip 1411], branch [], branch [], branch [], branch [], branch [],
  branch []], skip 799, skip 799, skip 799, skip 799, skip 799, branch [skip 7, skip 7, skip 7, skip 7, skip 7,
  skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 383, skip 383, branch [skip 799,
  skip 799, skip 1345, color 0x6014ab30dba00, color 0x2014ab30db900, color 0x2824ab310a180, color
  0x46148330dba00, color 0x4014ab30da100, color 0x4024ab3092180, color 0x3014ab28dba00], skip 799, skip 799, skip
  799, branch [skip 1199, color 0x2dc50cb1bc002, color 0x21b246148d281, skip 799, skip 799], branch [skip 1200,
  color 0x22c48ab1bc002, color 0x153256048b281, skip 799, skip 799], branch [color 0x1ac50cb1bc002, color
  0x28440a89b3d82, skip 1359, color 0x3a94ab320b980, color 0x3ac50cb1bc002], skip 799, branch [], branch [],
  branch [], branch [], skip 799, skip 799], skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip
  7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 383, skip 383, branch [skip 799, skip 799, skip 1345,
  branch [skip 1199, color 0x4384ab315a180, color 0x4304ae2933a00], branch [skip 7, color 0x1384ab315a180, color
  0x3064ab295ba00], branch [skip 7, skip 7, color 0x4284ab315a180], branch [skip 7, skip 7, skip 7], skip 7, skip
  7, skip 7, skip 7], skip 799, skip 799, skip 799, branch [branch [skip 1199, color 0x519246148d281, skip 799],
  branch [skip 7, color 0x22c48a81bc582, skip 799], branch [skip 7, skip 7, color 0x3ab4a3310b980], skip 799,
  skip 7, skip 7, skip 7, skip 7], branch [skip 1199, branch [], branch [], skip 799, skip 799], branch [skip 7,
  branch [], branch [], skip 799, skip 799], branch [skip 7, skip 7, skip 1359, branch [], branch []], branch
  [skip 7, skip 7, skip 7, skip 807, branch []], skip 799, skip 799, skip 7, skip 7, skip 7, skip 7, skip 7, skip
  7]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
private def cert140_176 := need_of_pair_third (140,176) tree140_176 (by
  rw [thirdPool_eq]
  decide +kernel)

private def tree140_548 (α : Type) (skip color : Nat → α) (branch : List α → α) : α :=
  branch [skip 111, skip 111, skip 111, branch [skip 255, skip 255, skip 367, skip 7, skip 7, skip 111, skip 111,
  skip 111, skip 111, skip 111, skip 111, skip 111, skip 111, skip 255, skip 255, skip 255, skip 255, skip 111,
  skip 111, skip 383, skip 111, skip 383, skip 799, branch [skip 255, skip 479, skip 479, color 0xbd5ac3932180,
  color 0x389ac39b2100, skip 111, skip 255, skip 367, color 0x4655a989b2100, skip 367, skip 255], branch [skip
  255, skip 738, skip 483, skip 111, color 0x380dac51b2100, skip 255, skip 975, color 0x4055ac09b2100, skip 367,
  skip 255], skip 255, skip 799, skip 367, branch [skip 111, skip 111, skip 111, color 0x430abb318a100, skip 111,
  skip 255], skip 111, skip 111, skip 111, skip 255, skip 111, skip 111, skip 111, skip 111, skip 111, skip 255],
  branch [branch [skip 7, skip 7, skip 111, skip 111, skip 111, skip 111, skip 111, skip 259, skip 371, skip 371,
  skip 259, color 0x29da9d0132480, color 0x523562b09a01, skip 371, skip 371, skip 383, skip 383, skip 383, color
  0x625abd5132180, color 0x59829d5133a00, skip 643, skip 644, color 0x25abd5132180, color 0x30da9b310ba00, skip
  659, skip 1743, skip 1607, color 0x425abd09b2100, skip 1743, skip 1743, skip 643, skip 643], branch [skip 7,
  skip 7, skip 111, skip 111, skip 111, skip 111, skip 111, skip 263, color 0x553a62830a501, color
  0x42a31e030d201, color 0x5a5a9b315bc80, color 0x4aa3b6038d201, color 0x1a2b6150aa01, color 0x52a436058d201,
  color 0x153a32858a501, skip 383, skip 383, skip 383, color 0x61dabb315a180, color 0x25a9b315ba00, skip 1567,
  color 0x1dabb315a180, color 0x325a9b310ba00, skip 1743, skip 1607, color 0x458abb31da100, skip 1743, skip 1743,
  skip 1703, color 0x50290ab9e4802], branch [skip 7, skip 7, skip 111, skip 111, skip 111, skip 111, skip 111,
  skip 263, color 0x5322e3048d201, color 0x43229b050e201, color 0x322b61d8d201, color 0x4b22b6038d201, color
  0x1b980ab463d82, color 0x326532d89a01, color 0x4322b6058d201, skip 383, skip 383, skip 383, skip 1839, color
  0x5a029b310ba00, skip 1567, skip 1567, skip 1843, skip 1599, skip 1607, color 0x410abb318a100, skip 1743, skip
  1743, skip 1703, color 0x1322b6058d201], skip 7, skip 7, skip 111, skip 111, skip 111, skip 111, skip 111, skip
  263, branch [color 0x13daa331dbc80, color 0x5d22cb038d201, color 0x53a532848ba01, color 0x5622d30489a01, color
  0x1522e3048d201, skip 383, skip 383, skip 383, color 0x63829b315ba00, skip 1567, skip 1567, skip 1843, color
  0x33da9b310ba00, skip 1599, skip 1743, skip 1875, skip 1607, color 0x415abb09da100, skip 1743, color
  0x6522e3048d201], branch [color 0x4229b1d8d201, color 0x4c229b038d201, color 0x3ab80a9864d82, color
  0x23a63298a501, color 0x54229b058d201, skip 383, skip 383, skip 383, skip 1839, skip 1567, skip 1567, skip
  1843, color 0x32029b190ba00, skip 1599, skip 1743, skip 1875, skip 1607, color 0x243a9a050e301, skip 1743,
  color 0x64229b058d201], branch [skip 383, skip 383, skip 383, color 0x22b61c8d201, color 0x1802361d0a281, skip
  651, skip 652, color 0x6022d31d8e201, color 0x103a3098aa501, skip 1599, skip 1743, skip 651, skip 667, skip
  668, skip 1743, skip 1743, skip 651], branch [skip 383, skip 383, skip 383, skip 1671, skip 1673, skip 1567,
  skip 1567, skip 1843, skip 1901, skip 1599, skip 1743, skip 1803, skip 1607, skip 1820, skip 1743, skip 1743,
  skip 1703], branch [skip 383, skip 383, skip 383, color 0x62dabb015a180, color 0x2da9b015ba00, skip 1567, color
  0x2dabb015a180, color 0x32da9b010ba00, skip 1599, skip 1743, color 0x4d29081be4d82, color 0x428abb01da100, skip
  1743, skip 1743, skip 1703], branch [skip 383, skip 383, skip 383, color 0x3a362c89d01, color 0x183a362d89d01,
  skip 1567, color 0x5824362d09a01, color 0x30da9b310ba00, skip 1599, skip 1743, color 0x183a362d89d01, skip
  1607, skip 1743, skip 1743, skip 1703], branch [skip 383, skip 383, skip 383, skip 1839, color 0x5905ab2983a00,
  skip 1567, skip 1567, color 0x32d81b310ba00, skip 1599, skip 1743, skip 1875, skip 1607, color 0x41083b29da100,
  skip 1743, skip 1703], branch [skip 383, skip 383, skip 383, skip 1839, color 0x59859b290ba00, skip 1567, skip
  1567, skip 1843, skip 1599, skip 1743, skip 1875, skip 1607, color 0x41da9b30da100, skip 1743, skip 1703], skip
  383, skip 383, skip 383, branch [skip 387, skip 479, skip 479, skip 1599, skip 479, skip 1663, skip 1607, color
  0x465ab989b2100, skip 487, skip 1671], branch [skip 387, skip 1567, skip 483, skip 1599, skip 1665, skip 1607,
  color 0x405abb09da100, skip 503, skip 1673], skip 1567, skip 1567, branch [skip 1599, skip 483, skip 1607,
  color 0x405ab989b2100, skip 491, skip 1703], branch [skip 1599, skip 1607, color 0x430abb318a100, skip 507,
  skip 1703], skip 1599, skip 1743, branch [skip 1607, skip 1876, skip 1743, skip 1743, skip 1411], skip 1607,
  branch [], skip 1743, skip 1743, skip 1703, branch []], skip 111, branch [skip 7, skip 7, skip 111, skip 111,
  skip 111, skip 111, skip 111, skip 259, branch [skip 259, skip 979, skip 371, skip 371, skip 383, skip 383,
  skip 383, color 0x58caa52133980, color 0x24dad0933a00, skip 643, skip 644, color 0xb2a52133980, color
  0x308abb310c200, skip 659, skip 660, skip 1743, skip 643, skip 1607, skip 1743, skip 1743, skip 643], skip 371,
  skip 371, skip 259, skip 979, skip 1107, skip 371, skip 371, skip 383, skip 383, skip 383, skip 1567, branch
  [skip 387, skip 479, skip 479, skip 1599, color 0x3a5ad3932180, skip 479, color 0x625a8d132180, color
  0x4625ad0932180, skip 487, skip 643], branch [skip 387, skip 646, skip 483, skip 2063, color 0x384dad5134200,
  color 0x404da8d133a00, color 0x4025ad0cb2100, skip 503, skip 643], skip 1567, skip 1567, skip 1107, skip 1107,
  branch [skip 399, skip 399, skip 399, skip 643, skip 643], branch [skip 407, skip 503, skip 662, skip 643, skip
  643], skip 1107, skip 643, skip 1107, branch [], skip 1107, skip 1107, skip 643, skip 643], branch [skip 7,
  skip 7, skip 111, skip 111, skip 111, skip 111, skip 111, skip 111, branch [color 0x5a22db095bc80, color
  0x4e52b6158aa01, color 0x552e3130aa01, color 0x1652a3230ad01, skip 383, skip 383, skip 383, skip 2143, color
  0x222db095ba00, skip 1567, color 0x222db095b980, color 0x30a2bb310c200, color 0xdabb325c100, skip 1743, skip
  1695, skip 1607, skip 1743, skip 1743, color 0x52810a89e3802], branch [color 0x5bada62133c80, color
  0x5e2d4b130d201, color 0x2d52b61489a01, skip 111, skip 383, skip 111, skip 383, skip 1567, color
  0x522bb315c200, skip 1567, skip 1843, color 0x3522bb310c200, skip 111, skip 111, skip 1695, skip 111, skip 111,
  skip 111, color 0x50b56294b5201], branch [color 0x1aa36158d181, color 0x4c2b1e130d201, color 0x2c1ae3130d201,
  color 0x42c1b130d201, skip 383, skip 383, skip 383, skip 1567, skip 1839, skip 1567, skip 1843, color
  0x3222bb310c200, color 0x344a9b030d201, skip 1743, skip 1695, skip 1607, color 0x28010a8cdb802, skip 1743,
  color 0x642b1e130d201], branch [skip 383, skip 383, skip 383, skip 1567, skip 2143, color 0x5a2bb315c200, skip
  652, color 0x5b5b9a932480, color 0x25adbb310a480, color 0x5a2bb34dc100, skip 1743, skip 651, skip 667, skip
  668, skip 1371, skip 1743, skip 651], branch [skip 383, skip 383, skip 383, skip 1567, skip 1671, skip 1673,
  skip 1567, skip 1843, skip 1901, skip 1780, skip 1743, skip 1695, skip 1607, skip 1820, skip 1743, skip 1743,
  skip 1703], branch [skip 383, skip 383, skip 383, skip 1567, skip 2143, color 0x1ad2361009a81, color
  0x5a9c32950e201, color 0x30a5bb290c200, color 0x32cab60509a01, skip 1743, skip 1695, skip 1607, skip 1743, skip
  1743, skip 1703], branch [skip 383, skip 383, skip 383, skip 1567, skip 1839, color 0x122bb32dc200, skip 1567,
  color 0x32a5bb310c200, color 0x354c32858d201, skip 1743, skip 1695, skip 1607, color 0x5052b6158aa01, skip
  1743, skip 1703], branch [skip 383, skip 383, skip 383, skip 1567, skip 1839, color 0x1a5ab290ba00, skip 1567,
  skip 1843, color 0x1dabb30da100, skip 1743, skip 1695, skip 1607, color 0x41dabb30da100, skip 1743, skip 1703],
  skip 383, skip 383, skip 383, skip 1567, skip 2143, branch [skip 1567, skip 483, color 0x3822bb315c200, skip
  1607, color 0x2b529b100e201, skip 503, skip 1673], skip 1567, branch [skip 1780, skip 483, skip 1695, skip
  1607, color 0x405abb095a180, skip 491, skip 1703], branch [color 0x25abb30da100, skip 1695, skip 1607, color
  0x425abb30da100, skip 507, skip 1703], branch [skip 407, skip 503, skip 1743, skip 1703, skip 1780], skip 1743,
  skip 1695, skip 1607, branch [], skip 1743, skip 1743, skip 1703, branch []], branch [skip 7, skip 7, skip 111,
  skip 111, skip 111, skip 111, skip 111, skip 111, branch [color 0x652361d8a501, color 0x4e52d30309a01, color
  0x2e52d30309a01, color 0x4505632b09a01, color 0x1252d30309a01, skip 383, skip 383, skip 383, color
  0x60a2a3315b980, color 0xa2bb315c200, skip 1567, color 0xa2a3315b980, color 0x320abb310c200, skip 1599, skip
  1743, skip 1695, skip 1607, skip 1743, skip 1743, color 0x52c90a89e3802], skip 111, branch [color
  0x19ae2230d181, color 0x4c1a9b030d201, color 0x3ac80a9865582, skip 111, skip 383, skip 111, skip 383, skip
  1567, skip 1839, skip 1567, skip 1843, color 0x3222bb310c200, skip 111, skip 111, skip 1695, skip 111, skip
  111, skip 111, color 0x641a9b030d201], branch [skip 383, skip 383, skip 383, skip 1567, color 0x1d2d30309a01,
  color 0x19d23080a9d01, skip 651, color 0x325b9a934480, color 0x11d23080a9d01, skip 1599, skip 1743, skip 651,
  skip 667, skip 668, skip 1743, skip 1743, skip 651], branch [skip 383, skip 383, skip 383, skip 1567, skip
  1671, skip 1673, skip 1567, skip 1843, skip 1901, skip 1599, skip 1743, skip 1695, skip 1607, skip 1820, skip
  1743, skip 1743, skip 1703], branch [skip 383, skip 383, skip 383, skip 1567, skip 2143, color 0x2a2bb3158200,
  color 0x2a2bb3158180, color 0x32a2bb3108200, skip 1599, skip 1743, skip 1695, color 0x38b53e4298203, skip 1743,
  skip 1743, skip 1703], branch [skip 383, skip 383, skip 383, skip 1567, skip 1839, color 0x2a02b315ba00, skip
  1567, color 0x32a03b310c200, skip 1599, skip 1743, skip 1695, skip 1607, color 0x5432b50509a01, skip 1743, skip
  1703], branch [skip 383, skip 383, skip 383, skip 1567, skip 1839, color 0x1a5ab290ba00, skip 1567, skip 1843,
  skip 1599, skip 1743, skip 1695, skip 1607, color 0x2bc90a8c5b802, skip 1743, skip 1703], skip 383, skip 383,
  skip 383, skip 1567, branch [skip 387, skip 479, skip 1599, skip 479, skip 1607, skip 2143, skip 487, skip
  1671], branch [skip 387, skip 483, skip 1599, skip 1607, color 0x2b1a9b050e201, skip 503, skip 1673], skip
  1567, branch [skip 403, skip 483, skip 1695, skip 1607, color 0x2dc90a8d63802, skip 491, skip 1703], branch
  [skip 1599, skip 1695, skip 1607, color 0x2952d30309a01, skip 507, skip 1703], skip 1599, skip 1743, skip 1695,
  skip 1607, branch [], skip 1743, skip 1743, skip 1703, branch []], branch [skip 7, skip 7, skip 111, skip 111,
  skip 111, skip 111, skip 111, skip 111, branch [color 0xd95bb2a0c480, color 0x4e32362d8a501, color
  0x258d060298a03, skip 111, skip 383, skip 111, skip 383, skip 1839, color 0xa5ab310ba00, skip 1567, skip 1567,
  skip 1843, skip 111, skip 111, skip 1695, skip 111, skip 111, skip 111, color 0x1632362d8a501], skip 111, skip
  111, branch [skip 383, skip 383, skip 383, skip 1567, skip 1839, color 0x18363098ad201, skip 1567, skip 1567,
  skip 747, color 0x4032b2158d181, color 0x5032d61d8b201, skip 651, color 0x832c31d0ba01, color 0x4092bb348a100,
  skip 763, skip 765, skip 651], branch [skip 383, skip 383, skip 383, skip 1567, skip 1671, skip 1673, skip
  1567, skip 1567, skip 1843, skip 1599, skip 1780, skip 1695, skip 1607, skip 1820, skip 1743, skip 1743, skip
  1703], branch [skip 383, skip 383, skip 383, skip 1567, skip 1839, color 0x2a2bb310c200, skip 1567, skip 1843,
  skip 1599, color 0x292bb30da100, skip 1695, color 0x4292bb30da100, skip 1743, skip 1743, skip 1703], branch
  [skip 383, skip 383, skip 383, skip 1567, skip 1839, color 0xa5ab290ba00, skip 1567, skip 1843, skip 1599,
  color 0x1836322d8e501, skip 1695, skip 1607, skip 1743, skip 1743, skip 1703], branch [skip 383, skip 383, skip
  383, skip 1567, skip 1839, color 0x2a5ab3093a00, skip 1567, skip 1567, color 0x1842c3130d201, color
  0x3a903b30da100, skip 1871, color 0x842c3530ba01, color 0x5043562d8b201, skip 1743, color 0xc32e3600d201], skip
  383, skip 383, skip 383, skip 1567, skip 1839, branch [skip 387, skip 1567, skip 483, skip 1601, color
  0x2013ab30db900, skip 1609, color 0x4012bb30da100, skip 503, skip 1673], skip 1567, skip 1567, skip 1843,
  branch [skip 399, skip 399, skip 399, skip 1599, skip 1599], branch [skip 407, skip 503, skip 1743, skip 1703,
  skip 1780], skip 1871, branch [], branch [], skip 1743, skip 1743, branch [], branch []], skip 7, skip 7, skip
  111, skip 111, skip 111, skip 111, skip 111, skip 111, skip 111, skip 111, skip 111, branch [skip 383, skip
  111, skip 383, skip 1567, branch [skip 387, skip 479, skip 479, skip 1599, skip 1776, skip 111, skip 651, skip
  407, color 0x29380a8ce3d82, skip 487], branch [skip 387, skip 654, skip 483, skip 111, color 0x182361d8d281,
  skip 651, color 0xc021b1d0ba81, color 0x288a1e182d301, skip 503], skip 1567, skip 1567, branch [skip 111, skip
  111, skip 111, skip 651, skip 411, skip 668, skip 111, skip 651], branch [skip 111, skip 111, skip 651, skip
  111, color 0x430abb310a480, skip 111, skip 651], skip 111, skip 111, skip 111, skip 651, skip 651, skip 111,
  skip 111, skip 111, skip 111, skip 111], branch [skip 383, skip 111, skip 383, skip 1567, skip 1671, skip 1673,
  skip 1567, skip 1567, skip 1843, skip 1901, skip 111, skip 111, skip 111, skip 1695, skip 1803, skip 111, skip
  111, skip 111, skip 111, skip 111], branch [skip 383, skip 383, skip 383, skip 1567, skip 2143, branch [skip
  1567, skip 483, skip 1599, color 0x382abb3158200, skip 1665, color 0x2898528863d82, skip 503], skip 1567,
  branch [skip 403, skip 1780, skip 483, skip 1695, color 0x402abb095a180, skip 491, skip 1703], branch [skip
  1599, color 0x32abb30da100, skip 1695, color 0x432abb30da100, skip 507, skip 1703], skip 1599, branch [skip
  503, skip 1743, skip 1703], skip 1743, skip 1695, branch [skip 1876, skip 1743, skip 1743, skip 1411], branch
  [], skip 1743, skip 1743, skip 1703], branch [skip 383, skip 383, skip 383, skip 1567, branch [skip 387, skip
  479, skip 1599, skip 1776, skip 479, skip 1663, skip 407, skip 487], branch [skip 387, skip 483, skip 1599,
  color 0x5182562d89b01, skip 1665, skip 1607, skip 503], skip 1567, branch [skip 403, skip 1780, skip 483, skip
  1695, skip 411, skip 491, skip 1703], branch [skip 1599, color 0x30abb310c200, skip 1695, skip 1607, skip 507,
  skip 1703], skip 1599, branch [skip 407, skip 503, skip 1743, skip 1703], skip 1743, skip 1695, branch [skip
  1607, skip 1743, skip 1743, skip 1411], skip 1607, skip 1743, skip 1743, skip 1703], skip 111, skip 111, skip
  383, skip 111, skip 383, skip 1567, branch [skip 387, skip 479, skip 479, skip 1599, skip 1776, skip 111, skip
  1663, skip 1607, skip 2143, skip 487, skip 1671], branch [skip 387, skip 1567, skip 483, skip 111, branch [skip
  111, skip 111, skip 1673], skip 1665, skip 1609, branch [], skip 503, skip 1673], skip 1567, skip 1567, branch
  [skip 111, skip 111, skip 111, skip 1695, branch [], branch [], skip 111, skip 1703], branch [skip 111, skip
  111, skip 1697, skip 111, branch [], skip 111, skip 1705], skip 111, skip 111, skip 111, branch [skip 111, skip
  111, skip 111, skip 111, skip 1407], branch [skip 111, skip 111, skip 111, skip 111, skip 1411], skip 111, skip
  111, skip 111, skip 111, skip 111, branch []]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
private def cert140_548 := need_of_pair_third (140,548) tree140_548 (by
  rw [thirdPool_eq]
  decide +kernel)

private def part140_560_0 (α : Type) (skip color : Nat → α) (branch : List α → α) : α :=
  branch [skip 799, branch [skip 7, skip 7, skip 7, color 0x25365080b9181, color 0x364a8c54e3d82, color
  0x2e5c8a8ce3d82, skip 259, color 0xa64a55133c80, color 0x5264a3315bc80, color 0x431e5880a1501, skip 259, color
  0x182c8c34e3d82, color 0x5b2da1309d01, color 0x45b55a0309501, color 0x15b65880a1501, skip 383, skip 1567, color
  0x6264ad5132180, color 0x124ad54b3a00, skip 387, skip 1567, skip 483, color 0x4924cd50b3a00, skip 643, skip
  407, color 0x2e2c8c0ce2002, skip 503, color 0x2536520309281, skip 643, skip 643], branch [skip 7, skip 7, skip
  7, color 0x25315e030d181, color 0x45215e030d201, color 0x29dc8a8ce3d82, skip 263, color 0x65325e0309201, color
  0x65315d030e201, color 0x45201e6309201, skip 267, color 0x5ab152830ba01, color 0x1b2d61309a01, color
  0x45365d0309201, color 0x15215e030d201, skip 383, skip 1567, skip 1663, skip 1665, skip 1567, skip 1567, skip
  1891, skip 1893, skip 1695, skip 407, color 0x4260cb354a100, skip 503, color 0xd215e032d201, skip 1703, skip
  1795], skip 7, skip 7, skip 7, branch [color 0x52da8c09e3d82, color 0x62605d5489181, skip 349, color
  0x1ada8834e3d82, color 0x5bac8c0ce3d82, color 0x22dad430e3d82, skip 383, skip 1567, skip 479, skip 697, skip
  1567, skip 1567, skip 483, skip 701, color 0x42da8c34e3d82, color 0x4a315e030d181, skip 407, skip 634, skip
  503, skip 729, skip 733], branch [skip 265, color 0x2b648a89dbc82, color 0x64655a0489501, skip 1117, color
  0x3d09e2a2e0583, color 0x3b5c8a8ce4582, color 0x25cac5b0e3c82, skip 383, skip 1567, color 0x251abe2288303, skip
  2153, skip 1567, skip 1567, color 0x55e4d2b0bc482, color 0x31e4cb30c3a00, color 0x2dcc0ab4e3c02, color
  0x4c365a0309501, skip 407, skip 1786, skip 503, skip 2185, color 0x55ca8c34e3802], branch [skip 807, color
  0x32dc8a8ca3d82, color 0x395a8c0ce3d82, color 0x2bdc8a8ce4582, color 0x1bda880ce4582, color 0xbda8cb4a4582,
  skip 1567, color 0x6564ab095a180, color 0x560ab314ba00, skip 1567, skip 1567, color 0x560cb314a180, color
  0x3560cb30cba00, color 0x2adc0a8ce3d82, color 0x4adc0a8d63d82, skip 407, skip 503, color 0x5e51bac2c8203, color
  0x53e28c8cdc002], skip 807, branch [skip 807, skip 807, color 0x3aac8809e4582, color 0xd628c31a3d82, color
  0x3adc8a89c3d82, skip 383, color 0x6264ab095b980, color 0x260ab314ba00, skip 1567, skip 1567, color
  0x3e0a3314c180, color 0x3260cb30cba00, skip 1695, color 0x4e32da0309501, skip 407, skip 503, color
  0x2662da0509281, color 0x52ac8c09e3802], branch [color 0x5665520489181, color 0x25628c34a3d82, color
  0x56655a0489501, color 0x5662da0489501, color 0x16655a0489501, skip 383, skip 1567, color 0x564ab315ba00, skip
  1567, skip 1567, color 0x564a3315b980, color 0x3564cb3093a00, color 0x2d640ab4a3d82, color 0x4e355a0309501,
  skip 407, color 0x1562da048b501, color 0x2665520489281, color 0x5665520489601], branch [color 0x4185890a5181,
  color 0x4c1e620589501, color 0x1ada843483d82, color 0x41e5a2989501, color 0x541e620589501, skip 383, skip 1567,
  skip 479, skip 1567, skip 1567, color 0x52da8c3483d82, color 0x3264cb310ba00, color 0x42da8c3483d82, color
  0x4c1e5a0309501, skip 407, color 0x28648a8cda002, skip 503, color 0x641e620589501], branch [skip 383, skip
  1567, color 0x2bac8e34bc582, color 0x18605a1d09281, skip 387, skip 1567, skip 483, color 0x10605890ad181, skip
  651, skip 651, skip 407, skip 1340, skip 503, skip 1501, skip 651], branch [skip 383, skip 1567, skip 1671,
  skip 1673, skip 1567, skip 1567, skip 1899, skip 1901, skip 1695, skip 1803, skip 407, skip 1820, skip 503,
  color 0x5a8ac4b4e3802, skip 1703], branch [skip 383, skip 1567, color 0x2ae4cb015a180, color 0x4ae483015ba00,
  skip 1567, skip 483, color 0x32e4cb010ba00, skip 1695, color 0x4db6520309601, color 0x282c8c0ce2002, skip 503,
  color 0x28628c34db802, skip 1703], branch [skip 383, skip 1567, color 0x62da1489d01, color 0x1862da1509a81,
  skip 387, skip 483, color 0x30e4cb290ba00, skip 1695, color 0x1832da1309d01, skip 407, skip 503, color
  0x2062da1509a81, skip 1703], branch [skip 383, skip 1567, skip 479, color 0x4ae02b3013a00, skip 387, skip 1567,
  color 0x31604b28cba00, color 0x422c8c33e5582, color 0x4c355a0309501, skip 407, color 0x20e28c34a3802, color
  0x24655a0509281, color 0x2a2cd430e3802], branch [skip 383, skip 1567, skip 479, color 0x1e4ab290ba00, skip 387,
  skip 1567, skip 483, color 0x2bdc8ab4c3d82, color 0x49365a0309501, skip 407, color 0x41e0cb28ca100, skip 503,
  color 0x2be28c345b802], skip 383, skip 1567, branch [skip 387, skip 479, skip 479, skip 479, skip 407, skip
  479, skip 479, skip 479], branch [skip 387, skip 1567, skip 483, skip 1665, skip 407, color 0x4060ab314ba00,
  skip 503, skip 1673], skip 1567, skip 1567, branch [skip 483, skip 407, skip 483, skip 483, skip 483], branch
  [skip 1697, skip 407, color 0x4360cb30ca100, skip 503, skip 1705], branch [skip 407, skip 1695, skip 503, color
  0x25605a100d281, skip 1407], branch [skip 407, color 0x14b2da030e501, skip 503, color 0x24b6520309281, skip
  1411], skip 407, branch [], skip 503, branch [], branch [], branch []]

private def part140_560_1 (α : Type) (skip color : Nat → α) (branch : List α → α) : α :=
  branch [branch [skip 7, skip 7, skip 7, color 0x3a049d1932480, color 0x61849b3142480, color 0x1a148501b2480,
  color 0x51849d0932480, skip 259, color 0x39809d2134480, color 0x5104a32193c80, skip 259, color 0x29849d5130480,
  color 0x5c39a2b0e501, color 0x11901d2832480, color 0x19049d28b2480, skip 383, skip 383, skip 1567, skip 1343,
  skip 387, skip 1567, skip 739, skip 741, skip 399, skip 407, color 0x41849d0cb2100, skip 503, color
  0xd339880a5281, skip 643, skip 643], branch [skip 7, skip 7, skip 7, color 0x1d439e030d201, color
  0x45339e038d201, color 0x251bbe030d201, color 0x29bc8a8c83d82, skip 263, color 0x63c21e030d201, color
  0x55439e030d201, skip 267, color 0x3ac39a830d201, color 0x1b3d62b89a01, color 0x54339e038d201, color
  0x15339e038d201, skip 383, skip 383, skip 1567, skip 1663, skip 1567, skip 1567, skip 1891, skip 1893, skip
  399, skip 407, color 0x4204d309da100, skip 503, color 0xd439e032d201, skip 1703, skip 1795], branch [skip 7,
  skip 7, skip 7, color 0x229bd60309181, color 0x2c01a130e501, color 0x25439a8309501, color 0x283c8a8c83d82, skip
  263, color 0x62c39a0309501, color 0x52c39a0309501, color 0x5a049b295bc80, color 0x4ab39a0389501, color
  0x2c39a130e501, color 0x42c39a0309501, color 0x12c39a0309501, skip 383, skip 383, skip 1567, color
  0x6184ab315a180, skip 1567, color 0x62c39a0309501, color 0x32049b310ba00, skip 407, color 0x15439a030ad01, skip
  503, color 0x22c39a0309281, skip 1703, color 0x54828db3e4002], skip 7, skip 7, skip 7, branch [color
  0x52ba8c0983d82, color 0x561be2048d181, skip 349, color 0x1bac82b384582, color 0x1c39a2d8e501, color
  0x41c39a058e501, skip 383, skip 383, skip 1567, skip 487, skip 1567, skip 1567, skip 491, skip 701, skip 399,
  color 0x49c39a030d601, skip 407, skip 634, skip 503, skip 729, skip 733], branch [skip 265, color
  0x432c8a8983c82, color 0x56439a048e501, skip 381, color 0x48401a3d8e501, color 0x5b048a8bdc482, color
  0x25acc2b083c82, skip 383, skip 383, skip 1567, color 0x6604ab3142180, skip 1567, skip 1567, color
  0x55acc2b083c82, skip 1853, skip 399, color 0x60401a4b0e501, skip 407, skip 1786, skip 503, skip 1881, skip
  1885], branch [skip 807, color 0x52ba8c0983d82, color 0x3e451a048bd01, color 0x1c058b8a5181, color
  0x3dc61a058bd01, color 0x5c61a2d8bd01, color 0x45c51a058bd01, skip 383, skip 1567, color 0x6184ab3158180, skip
  1567, skip 1567, color 0x184cb3158180, color 0x3184cb3108200, skip 399, color 0x4aba8c3503d82, color
  0x41908301ca100, skip 503, color 0xa401e600bd01, color 0x1a828c34db802], branch [skip 807, color
  0x52b48a8c83d82, color 0x1d009b295a480, color 0x5cc29a038e501, color 0x1bac828b84582, color 0x23ac8a8b84582,
  skip 383, skip 1567, color 0x6504ab095a180, skip 1567, skip 1567, color 0x52838a8ce4582, color 0x30849b18d3a00,
  skip 399, color 0x4abc0a8d03d82, skip 407, skip 503, color 0xe401a280cd01, color 0x53828c0bdc802], skip 807,
  branch [skip 807, skip 807, skip 807, color 0x5439e2d8a501, color 0x16429e058a501, skip 383, skip 383, color
  0x2b84a3095c180, skip 1567, skip 1567, color 0x84a3315b980, color 0x30849b310ba00, skip 399, color
  0x4e429e030a501, skip 407, skip 503, color 0x26429e050a281, color 0x53828c09e4802], branch [color
  0x1504a32993c80, color 0x4d439a038e501, color 0x53c51a048bd01, color 0x51be22c89d01, color 0x15439a048e501,
  skip 383, skip 383, skip 1567, skip 1567, skip 1567, color 0x504a3315b980, color 0x35049b3093a00, skip 399,
  color 0x4d439a030e501, skip 407, color 0x45012309db900, color 0x25439a048d281, color 0x65439a048e501], branch
  [skip 383, skip 383, skip 1567, color 0x58401a1c8e501, skip 1195, skip 1567, skip 747, skip 749, skip 399, skip
  651, skip 407, skip 1340, skip 503, skip 765, skip 651], branch [skip 383, skip 383, skip 1567, skip 1671, skip
  1567, skip 1567, skip 1899, skip 1901, skip 399, skip 1803, skip 407, skip 1820, skip 503, skip 1917, skip
  1703], branch [skip 383, skip 383, skip 1567, color 0x49ab82b384582, skip 1567, color 0x49ab82b084582, color
  0x32849b3108200, skip 399, color 0x49ac02b384d82, color 0x42908301da100, skip 503, color 0x19c83295ba00, skip
  1703], branch [skip 383, skip 383, skip 1567, color 0x439a2c8e501, skip 1567, color 0x60439a2d8e501, color
  0x30849b290ba00, skip 399, color 0x18439a2b0e501, skip 407, skip 503, color 0x20439a2d8e501, skip 1703], branch
  [skip 383, skip 383, skip 1567, color 0x49102b285a180, skip 1567, skip 1567, color 0x32881b3013a00, skip 399,
  color 0x4c439a030e501, skip 407, color 0x41101b085a100, color 0x24439a058d281, color 0xc439a058e501], branch
  [skip 383, skip 383, skip 1567, color 0x6184ab290a180, skip 1567, skip 1567, color 0x61439a058e501, skip 399,
  color 0x49439a030e501, skip 407, color 0x41809b28da100, skip 503, skip 2185], skip 383, skip 383, skip 1567,
  branch [skip 387, skip 479, skip 479, skip 399, skip 1343, skip 407, color 0x4604a989b2100, skip 487, skip
  1671], skip 1567, skip 1567, branch [skip 399, skip 407, color 0x41901b085a100, skip 491, skip 1703], branch
  [skip 399, skip 407, color 0x43009b30da100, skip 503, skip 1705], skip 399, branch [skip 407, color
  0x14c29a030e501, skip 503, color 0x24c39a030d281, skip 1411], skip 407, branch [], skip 503, branch [], branch
  [], branch []]

private def tree140_560 (α : Type) (skip color : Nat → α) (branch : List α → α) : α :=
  branch [branch [branch [skip 7, skip 7, skip 7, skip 209, color 0x25365b830d201, color 0x2a9c8a8ce3d82, skip
  263, color 0x2a9c8a89e3d82, skip 341, skip 341, skip 267, color 0x3ab052db0e201, color 0x1b2d65b09a01, skip
  341, skip 341, skip 383, skip 383, skip 1567, skip 479, skip 689, skip 1567, skip 1567, skip 483, skip 693,
  skip 399, skip 1695, skip 407, color 0x2a9c8a8ce3802, skip 503, skip 593, skip 1703, skip 1795], branch [skip
  7, skip 7, skip 7, skip 209, color 0x25315a830bd01, color 0x6439bad2c8203, skip 263, color 0x282c8c09e3d82,
  color 0x52b6620309501, color 0x42b61a0309501, color 0x5ab6520309181, color 0x282c8c34e3d82, color
  0x382d0c8ce4582, color 0x202cd430e3d82, color 0x382d0cb4c3d82, skip 383, skip 383, skip 1567, skip 479, skip
  689, skip 1567, skip 483, skip 693, skip 1695, skip 407, color 0x282c8c0ce3802, skip 503, skip 593, skip 1703,
  color 0x502c8c34e3802], skip 7, skip 7, skip 7, skip 209, branch [skip 807, color 0x29ac8c09e3d82, color
  0x565e5a048bd01, color 0x3e058d8a5181, color 0x29ac8c34e3d82, color 0x59ac8c0ce3d82, color 0x21acd430e3d82,
  skip 383, skip 1567, skip 479, skip 689, skip 1567, skip 1567, skip 483, skip 693, skip 399, color
  0x41ac8c34e3d82, color 0x4bb65a030d601, color 0x29ac8c0cda002, skip 503, color 0xa585e600bd01, color
  0x51ac8c34db802], branch [skip 807, color 0x2639be32c8203, color 0x392c8c0ce3d82, color 0x2bacd434e0d82, color
  0x1bac880ce4582, color 0x23a8d4b0e4582, skip 383, skip 1567, skip 479, skip 689, skip 1567, skip 1567, skip
  483, skip 693, skip 399, color 0x2abc0a8ce3d82, color 0x5e39be52c8203, skip 407, skip 503, color
  0x5e39be42c8203, color 0x53ad0c8cdc002], skip 807, branch [color 0x66050a8ba181, color 0x2c2c8c09e3d82, color
  0x3aac8809e4582, color 0xaac8c31e3d82, color 0x3aad54b1c0d82, skip 383, skip 383, skip 479, skip 689, skip
  1567, skip 1567, skip 483, skip 693, skip 399, skip 1695, color 0x4aad0c09e3d02, skip 407, skip 503, skip 593,
  color 0x52ac8c09e3802], branch [color 0x560625c8d181, color 0x22ac8c54b3d82, color 0x1aac8854b3d82, color
  0x562e25c89d01, color 0x3aac8c5433d82, skip 383, skip 383, skip 1567, skip 689, skip 1567, skip 1567, skip 483,
  skip 693, skip 399, skip 721, skip 725, skip 407, color 0x1562e2048b501, skip 593, color 0x52ac8c64b3802],
  branch [color 0x1b94a52933c80, color 0x2e2c8c3483d82, color 0x1e2c843483d82, color 0x5e2c8c0c83d82, color
  0x262cd43083d82, skip 383, skip 383, skip 1567, skip 479, skip 1567, skip 1567, skip 483, skip 693, skip 399,
  skip 721, skip 725, skip 407, color 0x282c8c0cdb802, skip 503, color 0x502c8c34db802], branch [skip 383, skip
  383, skip 1567, skip 479, skip 689, skip 387, skip 1567, skip 483, skip 693, skip 399, skip 651, skip 651, skip
  407, skip 670, skip 503, skip 593, skip 651], branch [skip 383, skip 383, skip 1567, skip 479, skip 689, skip
  1567, skip 1567, skip 483, skip 693, skip 399, skip 1695, skip 1803, skip 407, skip 1820, skip 503, skip 593,
  skip 1703], branch [skip 383, skip 383, skip 1567, skip 479, skip 689, skip 1567, skip 483, skip 693, skip 399,
  skip 1695, color 0x51ac0834e3d82, color 0x282c8c0ce3802, skip 503, skip 593, skip 1703], branch [skip 383, skip
  383, skip 1567, skip 479, skip 689, skip 387, skip 483, skip 693, skip 399, skip 1695, color 0x1836522b09e01,
  skip 407, skip 503, skip 593, skip 1703], branch [skip 383, skip 383, skip 1567, skip 479, skip 689, skip 387,
  skip 1567, skip 693, skip 399, skip 721, skip 725, skip 407, color 0x2a28d430e3802, skip 593, color
  0x2a2cd430e3802], branch [skip 383, skip 383, skip 1567, skip 479, skip 689, skip 387, skip 1567, skip 483,
  skip 399, skip 721, skip 725, skip 407, color 0x2bac8c0c5b802, skip 503, color 0x2bac8c345b802], skip 383, skip
  383, skip 1567, skip 479, skip 689, skip 1567, skip 1567, skip 483, skip 693, skip 399, branch [skip 407, skip
  722, skip 503, skip 593, skip 721], branch [skip 407, skip 726, skip 503, skip 593, skip 725], skip 407, branch
  [], skip 503, skip 593, branch [], branch []], branch [skip 257, branch [skip 7, skip 7, skip 7, skip 217,
  color 0x2e328c1ce3d82, color 0x2e348a8ce3d82, skip 259, color 0xa14a33143c80, skip 373, skip 373, skip 259,
  color 0x38348a9ce4582, color 0x34650a881a01, skip 373, skip 373, skip 383, skip 383, skip 1567, color
  0x6214ab3142180, skip 2145, skip 1187, skip 1567, skip 1347, color 0x4e0ccab463d02, skip 399, skip 643, skip
  407, color 0x104650a883201, skip 503, skip 1745, skip 643, skip 643], branch [skip 7, skip 7, skip 7, skip 217,
  color 0x25415a830ba01, color 0x28348a8ce3d82, skip 263, color 0x62c2560309201, color 0x6345528489201, color
  0x65461a8309201, color 0x2c052130e181, color 0x4b46528589201, color 0x29c6528309201, color 0x42c5560309201,
  color 0x1346528589201, skip 383, skip 383, skip 1567, color 0x6594ab3142180, skip 2145, skip 1567, color
  0x504a8cb4bc582, color 0x12c6520309281, skip 1695, skip 407, color 0x28348a8ce3802, skip 503, skip 1745, skip
  1703, color 0x504a8c34e3802], skip 7, skip 7, skip 7, skip 217, branch [skip 807, color 0x62425e2d03a01, color
  0x62405d548ba01, color 0x246509883a01, color 0x2bb48a9ce4582, color 0x5ab28c0ce3d82, color 0x42465d050ba01,
  skip 383, skip 1567, color 0x6194ab0142180, skip 2145, skip 1567, skip 1567, color 0x194cb0142180, color
  0x3194cb30c0200, skip 399, skip 2177, color 0x4ab28c1d4bd82, color 0x1242de050b201, skip 503, color
  0xa4056600ba01, color 0x52b28c1cdb802], branch [skip 807, color 0x32b48a8ce3d82, color 0x39328c0ce3d82, color
  0x2bb48a8ce4582, color 0x1bb2880ce4582, color 0x4045562d8ca01, skip 383, skip 1567, color 0x6514ab0942180, skip
  2145, skip 1567, skip 1567, color 0x52b48a8cbc582, color 0x4ab48a8d43d82, skip 399, skip 2177, color
  0x4842d2230ce01, skip 407, skip 503, color 0xe4056280ca01, color 0x53b28c8cdc002], skip 807, branch [color
  0x640562d8a181, skip 807, color 0x2e4256058ba01, color 0x22b48a89e3c82, color 0x3ab48a89c3c82, skip 383, skip
  383, color 0x5b94ab0942180, skip 2145, skip 1567, skip 1567, color 0x94a33143980, color 0x4a8ccab1c0d82, skip
  399, skip 1695, color 0x1ab40a8d63c82, skip 407, skip 503, skip 1745, color 0x50b2cc61cb802], branch [color
  0x1514a32cc3d80, color 0x5404e658d201, color 0x3d4a881cb4582, color 0x546622c81d01, color 0x3b348ae45bc82, skip
  383, skip 383, skip 1567, skip 1841, skip 1567, skip 1567, color 0x514a33143980, skip 1845, skip 399, skip
  1873, skip 1877, skip 407, color 0x10c2e55483201, skip 1745, color 0x564a8c04b3d82], branch [color
  0x1c660a085181, color 0x6401a258e501, color 0x1a8288305bc82, color 0x41ad66581a01, color 0x46401d558e201, skip
  383, skip 383, skip 1567, color 0x58401a248d001, skip 1567, skip 1567, color 0x5284d2b0dbc82, skip 1845, skip
  399, skip 1873, skip 1877, skip 407, color 0x10c29e6503201, skip 503, color 0x64601a258e501], branch [skip 383,
  skip 383, skip 1567, color 0x502e108a5ae06, skip 2145, skip 1195, skip 1567, skip 1355, color 0x6028509896201,
  skip 399, skip 651, skip 651, skip 407, color 0x104650a883181, skip 503, skip 1745, skip 651], branch [skip
  383, skip 383, skip 1567, skip 1671, skip 1673, skip 1567, skip 1567, skip 1899, skip 1845, skip 399, skip
  1695, skip 1803, skip 407, skip 1820, skip 503, skip 1745, skip 1703], branch [skip 383, skip 383, skip 1567,
  color 0x2bb4881cbc582, skip 2145, skip 1567, color 0x53b2d018bc482, color 0x498ac83543d82, skip 399, skip 1695,
  color 0x4bb2881d4c582, color 0x12c2d6058b201, skip 503, skip 1745, skip 1703], branch [skip 383, skip 383, skip
  1567, color 0x5846522c89801, skip 2145, skip 1567, color 0x5bb48a8d3c482, color 0x6142d60589a01, skip 399, skip
  1695, color 0x1846522b01e01, skip 407, skip 503, skip 1745, skip 1703], branch [skip 383, skip 383, skip 1567,
  color 0x4a902b3142180, skip 1841, skip 1567, skip 1567, skip 1845, skip 399, skip 1873, skip 1877, skip 407,
  color 0x1445562d83201, skip 1745, color 0xc4062658d001], branch [skip 383, skip 383, skip 1567, color
  0x6194ab28c2180, skip 1841, skip 1567, skip 1567, color 0x4bcad3b0c4d82, skip 399, skip 1873, skip 1877, skip
  407, color 0x1040562d8b201, skip 503, color 0x84062258d001], skip 383, skip 383, skip 1567, branch [skip 387,
  skip 479, skip 479, skip 399, skip 1663, skip 407, color 0x4614ab0942180, skip 487, skip 1671], skip 2145, skip
  1567, skip 1567, branch [skip 399, skip 1695, skip 407, color 0x2d30d280e3c82, skip 491, skip 1703], branch
  [skip 399, skip 1697, skip 407, skip 1846, skip 503, skip 1705], skip 399, skip 2177, branch [skip 407, skip
  1878, skip 503, skip 1745, skip 1411], skip 407, branch [], skip 503, skip 1745, branch [], branch []],
  (part140_560_0 α skip color branch), skip 799, (part140_560_1 α skip color branch), branch [skip 7, skip 7,
  skip 7, branch [color 0x59a4a50933c80, color 0x51a4a3315bc80, skip 259, color 0x1a828c14e3d82, color
  0x1a3050a8be181, color 0x423050d0be181, skip 383, skip 383, skip 1567, skip 487, skip 697, skip 387, skip 1567,
  skip 491, skip 701, skip 399, skip 601, skip 643, skip 407, skip 634, skip 503, skip 643, skip 643], branch
  [skip 259, color 0x9a4a33143c80, color 0x51a4a33143c80, color 0xbd1e3a2d0583, color 0x91a4b9a9404, color
  0x25e4c2d0e3c82, skip 383, skip 383, skip 1567, color 0x6624ab3142180, skip 2153, skip 387, skip 1567, skip
  1347, color 0x4c628c5463d82, skip 399, skip 1753, skip 643, skip 407, skip 1786, skip 503, skip 643, skip 643],
  branch [skip 259, color 0x39a0a55130480, color 0x51a4a3015bc80, skip 259, color 0x3ae28c8ce4582, color
  0x425d5e030bd01, skip 383, skip 1567, color 0x61a4ad0132180, color 0x1a4ad0132480, skip 387, skip 1567, skip
  1347, color 0x49b4cd00b3a00, skip 399, skip 1493, skip 643, color 0x10b2de00a3501, skip 503, skip 643, skip
  643], branch [skip 259, color 0xd24a3315bc80, skip 259, color 0x1a848a8ce3d82, color 0x22c8d2d0e3d82, skip 383,
  skip 1567, color 0x6524ad0932180, color 0x548ab315ba00, skip 387, skip 1567, skip 1347, color 0x2659e3a2c8503,
  skip 399, skip 1494, skip 643, skip 407, skip 503, skip 643, skip 643], skip 259, branch [skip 259, skip 807,
  skip 807, color 0x188ca3210bc80, skip 383, skip 383, color 0x28a4a55133980, color 0x248ad5133a00, skip 387,
  skip 644, skip 1347, color 0x208ca3210bc80, skip 399, color 0xacc0ab1e3d82, skip 643, skip 407, skip 503, color
  0x20a4a55133c80, skip 643], branch [skip 259, color 0x2d24a3015bc80, color 0x532e25c89d01, color
  0x1924a528b3c80, skip 383, skip 383, skip 1567, color 0x524a3315bc80, skip 387, skip 1567, skip 739, skip 741,
  skip 399, skip 757, skip 643, skip 407, color 0x4124a50cb3900, color 0x2524a3315bc80, skip 643], branch [skip
  259, color 0x1824a52930480, color 0x432e0d8a1d01, color 0x543018d8a6501, skip 383, skip 383, skip 1567, color
  0x4aca8c5103d82, skip 387, skip 1567, skip 739, skip 741, skip 399, skip 757, skip 643, skip 407, color
  0x14329880a3501, skip 503, skip 643], skip 259, branch [skip 383, skip 383, skip 1567, color 0x49ca88513c582,
  color 0x982845103d82, skip 644, skip 1347, color 0x20d9e3a4a8503, skip 399, color 0x9840ab4e3d82, skip 643,
  color 0x28648a8ce3802, skip 503, color 0x20d0525b0ba81, skip 643], branch [skip 383, skip 383, skip 1567, color
  0x4bca8d093c582, color 0x1852d25b09a81, skip 387, skip 1347, color 0x1052d25b09a81, skip 399, color
  0xbe48ab4e4582, skip 643, skip 407, skip 503, color 0x2052d25b09a81, skip 643], branch [skip 383, skip 383,
  skip 1567, color 0x4aa02d5132180, color 0x2c82d5133a00, skip 387, skip 1567, skip 741, skip 399, skip 757, skip
  643, skip 407, color 0x2a48d2d0e3802, color 0x245852530e281, skip 643], branch [skip 383, skip 383, skip 1567,
  color 0x618cab290a180, color 0x18cab290ba00, skip 387, skip 1567, skip 739, skip 399, skip 757, skip 643, skip
  407, color 0x2be48a8c5b802, skip 503, skip 643], skip 383, skip 383, skip 1567, branch [skip 387, skip 479,
  skip 479, skip 399, skip 479, skip 407, color 0x4624ad0932180, skip 487, skip 643], branch [skip 387, skip 646,
  skip 483, skip 399, skip 407, color 0x4024ad0cb2100, skip 503, skip 643], skip 387, skip 1567, skip 1347,
  branch [skip 399, skip 643, skip 407, color 0x1352d08093281, skip 503, skip 643], skip 399, branch [skip 407,
  skip 758, skip 503, skip 643, skip 643], skip 643, skip 407, branch [], skip 503, branch [], skip 643, skip
  643], branch [skip 7, skip 7, skip 7, branch [color 0x625226030d181, color 0x32ac8c14db982, color
  0x1a828814db982, color 0x5bac8a8cdb982, color 0x23acd290db982, skip 383, skip 383, skip 1567, skip 487, skip
  697, skip 1567, skip 1567, skip 491, skip 701, skip 399, skip 601, skip 1695, skip 407, skip 634, skip 503,
  skip 1703, skip 1795], branch [skip 263, skip 807, color 0x64054a2306501, skip 267, color 0x3a82881ce4582,
  color 0x5a9a8c0ce3d82, color 0x4b980652b1a03, skip 383, skip 383, skip 1567, skip 1663, skip 1665, skip 1567,
  skip 1567, skip 1891, skip 1853, skip 399, skip 1753, skip 1695, skip 407, skip 1786, skip 503, skip 1703, skip
  1795], branch [skip 263, color 0x62525e030ba01, color 0x362c8a9ca3d82, skip 267, color 0x3a1ad60309a01, color
  0x3a4556030ba01, skip 383, skip 1567, skip 1663, skip 1665, skip 1567, skip 1567, skip 1891, skip 1893, skip
  399, color 0xaac8c1ce3d82, skip 1695, color 0x41a0cb054a100, skip 503, skip 1703, skip 1795], branch [skip 263,
  color 0x329c8a8ce3d82, skip 267, color 0x1b82880ce4582, color 0x239a8c8ce4582, skip 383, skip 1567, skip 1663,
  skip 1665, skip 1567, skip 1567, skip 1891, skip 1893, skip 399, skip 2262, skip 1695, skip 407, skip 503, skip
  1703, skip 1795], skip 263, branch [skip 267, skip 807, skip 807, color 0x3aac8a89c3d82, skip 383, skip 383,
  skip 1663, skip 1665, skip 1567, skip 1567, skip 1891, skip 1893, skip 399, color 0xaac0ab1e3d82, skip 1695,
  skip 407, skip 503, color 0x265226030d281, skip 1795], branch [skip 267, color 0x3e2d52830e201, color
  0x3b1a8c8ce4582, color 0x2b1c8ae4c3d82, skip 383, skip 383, skip 1567, skip 1665, skip 1567, skip 1567, skip
  1891, skip 1893, skip 399, skip 1909, skip 1695, skip 407, color 0x231a8c0ce3802, color 0x2b1a8c64db802, skip
  1795], branch [skip 267, color 0x3c281a230e501, color 0x41ae22309d01, color 0x54401a230e501, skip 383, skip
  383, skip 1567, skip 1663, skip 1567, skip 1567, skip 1891, skip 1893, skip 399, skip 1909, skip 1695, skip
  407, color 0x14529e030d201, skip 503, skip 1795], skip 267, branch [skip 383, skip 383, skip 1567, skip 1663,
  skip 1665, skip 1567, skip 1891, skip 1893, skip 399, skip 1909, skip 1695, color 0x281c8a8ce3802, skip 503,
  color 0x282c8a9cdb802, skip 1703], branch [skip 383, skip 383, skip 1567, skip 1663, skip 1665, skip 1567, skip
  1891, skip 1893, skip 399, color 0x2a9c0a8ce3d82, skip 1695, skip 407, skip 503, color 0x2d9a8c0cdb802, skip
  1703], branch [skip 383, skip 383, skip 1567, skip 1663, skip 1665, skip 1567, skip 1567, skip 1893, skip 399,
  skip 1909, skip 1695, skip 407, color 0x1045562d8b201, color 0x2a0aac048bd82, skip 1703], branch [skip 383,
  skip 383, skip 1567, skip 1663, skip 1665, skip 1567, skip 1567, skip 1891, skip 399, skip 1909, skip 1695,
  skip 407, color 0x41a0d328da100, skip 503, skip 1703], skip 383, skip 383, skip 1567, skip 1663, skip 1665,
  skip 1567, skip 1567, skip 1891, skip 1893, skip 399, branch [skip 407, skip 1910, skip 503, skip 1703, skip
  1795], skip 1695, skip 407, branch [], skip 503, branch [], skip 1703, skip 1795], branch [skip 7, skip 7, skip
  7, branch [skip 807, color 0x6235528489181, skip 1149, color 0x2a1852930e181, color 0x422d560309181, skip 383,
  skip 383, skip 1567, skip 487, skip 697, skip 1567, skip 491, skip 701, skip 601, skip 1695, skip 407, skip
  634, skip 503, skip 1703, skip 1533], branch [skip 263, skip 807, color 0x642d4a0309501, skip 381, color
  0x9aa13b48c04, color 0x3c1e2b2d0203, skip 383, skip 383, skip 1567, skip 1663, skip 2153, skip 1567, color
  0xd42be2298583, color 0x142952030e281, skip 1753, skip 1695, skip 407, skip 1786, skip 503, skip 1703, skip
  2301], branch [skip 263, color 0x62505aab09501, color 0x52515a830bd01, color 0x5a852130b981, color
  0x3a515a830bd01, color 0x2a185a930bd01, color 0x42515a830bd01, skip 383, skip 1567, skip 1663, color
  0x1a4ab015ba00, skip 1567, color 0x59a04b314b980, color 0x31a4cb010ba00, color 0x61a4cb3158200, skip 1695,
  color 0x1252de030bd01, skip 503, skip 1703, color 0x1a828c5ce3802], branch [skip 263, color 0x32848a8ce3d82,
  color 0x39028c0ce3d82, color 0x2b848a8ce4582, color 0x23828c8ce4582, skip 383, skip 1567, skip 1663, color
  0x524ab095ba00, skip 1567, color 0x52848a8cbc582, color 0x12a952030ca81, color 0x4aa952030ca81, skip 1695, skip
  407, skip 503, skip 1703, color 0x53828c8cdc002], skip 263, branch [skip 807, skip 807, skip 807, color
  0x1252e20309501, skip 383, skip 383, skip 1663, color 0x224ab095ba00, skip 1567, color 0x554a8809bc582, color
  0x162956030a281, color 0x2a840a89e3d82, skip 1695, skip 407, skip 503, color 0x262956030a281, color
  0x52848a89e3802], branch [color 0x5d2ca62133c80, color 0x5e2d4a0309501, color 0x532e21489d01, color
  0x3b048ae4c3d82, skip 383, skip 383, skip 1567, color 0x524ab315ba00, skip 1567, color 0x5d30262133980, color
  0x162d520309281, color 0x2d4e620309501, skip 1695, skip 407, color 0x1552e2048b501, color 0x262d520309281,
  color 0x562d520309601], branch [color 0x1a862130d181, color 0x4c291a030e501, color 0x4529a130e501, color
  0x54291a030e501, skip 383, skip 383, skip 1567, skip 1663, skip 1567, color 0x64291a030e501, color
  0x14291a030d281, color 0x1c2e1a0309281, skip 1695, skip 407, color 0x14529a030e501, skip 503, color
  0x64291a030e501], branch [skip 383, skip 383, skip 1567, skip 1663, color 0x5a4ab295ba00, skip 652, skip 1355,
  color 0x1028521b09281, color 0x284852130e181, skip 651, skip 407, skip 668, skip 503, skip 765, skip 651],
  branch [skip 383, skip 383, skip 1567, skip 1663, skip 1673, skip 1567, skip 1899, skip 1901, color
  0x62a4d3315ba00, skip 1695, skip 407, skip 1820, skip 503, skip 1917, skip 1703], branch [skip 383, skip 383,
  skip 1567, skip 1663, color 0x1ab1520589a81, color 0x53848a8cbc582, color 0x129952030e281, color
  0x2bdc880ce4582, skip 1695, skip 407, skip 503, color 0x229952030e281, skip 1703], branch [skip 383, skip 383,
  skip 1567, skip 1663, color 0x2a02b315ba00, skip 1567, color 0x142d520309281, color 0x2a040ab48bd82, skip 1695,
  skip 407, color 0x2a048a8ce3802, color 0x242d520309281, skip 1703], branch [skip 383, skip 383, skip 1567, skip
  1663, color 0x1a4ab290ba00, skip 1567, color 0xba2be5298203, color 0xbc28834c3d82, skip 1695, skip 407, color
  0x2b848a8c5b802, skip 503, skip 1703], skip 383, skip 383, skip 1567, skip 1663, branch [skip 1567, skip 483,
  skip 407, color 0x4024ab095ba00, skip 503, skip 1673], skip 1567, branch [skip 483, skip 1695, skip 407, color
  0x2d048a8cbc002, skip 491, skip 1703], branch [skip 1695, skip 407, color 0x152299389e404, skip 503, skip
  1703], branch [skip 407, color 0x134ad2030e281, skip 503, skip 1703, color 0x50828c34e3802], skip 1695, skip
  407, branch [], skip 503, branch [], skip 1703, branch []], branch [skip 7, skip 7, skip 7, branch [skip 807,
  color 0x563662048d181, skip 349, color 0x452121b1a8c04, color 0x49604b190a605, color 0x3809be32d0203, skip 383,
  skip 383, skip 1567, skip 487, skip 697, skip 387, skip 1567, skip 491, skip 399, color 0x4ac28c3163d82, skip
  407, skip 634, skip 503, skip 729, skip 733], branch [skip 265, skip 807, color 0x544a8c345bc82, skip 381,
  color 0x1c4a88345bc82, color 0x5b4a8c0c5bc82, color 0x244ad430dbc82, skip 383, skip 383, skip 1567, color
  0x6614ab30c2180, skip 1849, skip 387, skip 1567, skip 1347, skip 399, skip 2177, skip 407, skip 1786, skip 503,
  skip 1881, skip 1885], branch [skip 807, skip 807, color 0x56365a048bd01, color 0x230589893d01, color
  0x43ac8ab4e4582, color 0x3a1a33189404, color 0x12455e030bd01, skip 383, skip 1567, color 0x6194ab00da180, color
  0x1a4ab010ba00, skip 387, skip 1567, skip 1347, skip 399, skip 2177, color 0x4190cb00ca100, skip 503, color
  0xa305e600bd01, color 0x15b652058be01], branch [skip 807, color 0x52948a8c33d82, color 0x13050a8a4981, color
  0x42948a8cc3d82, color 0x1a94880cc3d82, color 0x2290d2b0c3d82, skip 383, skip 1567, color 0x6094ab30d2180,
  color 0x94ab30d3a00, skip 387, skip 1567, skip 1347, skip 399, color 0x2a948a8cc3d82, skip 407, skip 503, color
  0x93062280cd01, color 0x53928c0c5c802], skip 807, branch [skip 807, skip 807, skip 807, skip 807, skip 383,
  skip 383, color 0x5894ab320b980, color 0xa4ab310ba00, skip 387, skip 1567, skip 1347, skip 399, skip 1695, skip
  407, skip 503, color 0x5589be44a8203, color 0x158d3e4298203], branch [color 0x2114a328dbc80, color
  0x252c8ae433d82, color 0xba1e232e0583, color 0x536622c89d01, skip 383, skip 383, skip 1567, skip 2145, skip
  387, skip 1567, skip 1347, skip 399, color 0x4d428c6133d82, skip 407, color 0x4110a320db900, color
  0x153662048d281, color 0x1389a632a0583], branch [color 0x1b060e095181, color 0x462c8ab483d82, color
  0x1a828834c3d82, color 0x41e622b09d01, color 0x16451a030e501, skip 383, skip 383, skip 1567, color
  0x3d219cc5b2907, skip 387, skip 1567, skip 1347, skip 399, skip 2177, skip 407, color 0x5e09be52c0203, skip
  503, color 0x14361a058d601], branch [skip 383, skip 383, skip 1567, color 0x4be28c1433d82, color
  0x1830521d8e281, skip 387, skip 1567, skip 747, skip 399, skip 651, skip 407, skip 1340, skip 503, skip 765,
  skip 651], branch [skip 383, skip 383, skip 1567, skip 1671, skip 1673, skip 387, skip 1567, skip 1347, skip
  399, skip 1695, skip 407, skip 1820, skip 503, skip 1917, skip 1703], branch [skip 383, skip 383, skip 1567,
  color 0x2c21a33189404, skip 2145, skip 1567, skip 1347, skip 399, skip 1695, color 0x1421a131a8c04, skip 503,
  color 0x5421be0ca8203, skip 1703], branch [skip 383, skip 383, skip 1567, color 0x5ce04b1c09605, color
  0xa4ab290ba00, skip 387, skip 1347, skip 399, skip 1695, skip 407, skip 503, color 0x932d20591a81, skip 1703],
  branch [skip 383, skip 383, skip 1567, color 0x4a902b30da180, skip 2145, skip 387, skip 1567, skip 399, color
  0x2a3c8ab143d82, skip 407, color 0x212621b989404, color 0x214552030e281, skip 2183], skip 383, skip 383, skip
  1567, branch [skip 387, skip 479, skip 399, skip 407, color 0x4490a9b0da100, skip 487, skip 1671], branch [skip
  387, skip 1567, skip 483, skip 399, skip 407, skip 2145, skip 503, skip 1673], skip 387, skip 1567, skip 1347,
  skip 399, branch [skip 407, skip 1695, skip 503, skip 2177, skip 1407], skip 407, branch [], skip 503, branch
  [], branch [], branch []], skip 7, skip 7, skip 7, branch [skip 807, branch [skip 349, color 0xa01be32d0203,
  color 0x5b2a8c0ce3d82, skip 383, skip 383, skip 1567, skip 697, skip 1567, skip 1567, skip 491, skip 701, skip
  399, skip 601, color 0x2301ba12d0583, color 0x4b2a8c1563d82, skip 407, skip 634, skip 733], branch [skip 383,
  skip 383, skip 1567, skip 487, skip 697, skip 1567, skip 1567, skip 491, skip 701, skip 399, skip 601, skip
  1695, skip 1803, skip 407, skip 634, skip 503, skip 1703], branch [skip 383, skip 383, skip 1567, skip 487,
  skip 697, skip 1567, skip 491, skip 701, skip 399, skip 601, skip 1695, color 0x49aa881563d82, skip 634, skip
  503, skip 1703], branch [skip 383, skip 383, skip 1567, skip 487, skip 697, skip 387, skip 491, skip 701, skip
  399, skip 601, skip 1695, color 0x4daa8c0d63d82, skip 407, skip 503, skip 1703], branch [skip 383, skip 383,
  skip 1567, skip 487, skip 697, skip 387, skip 1567, skip 701, skip 399, skip 601, color 0x422ad4b8e4582, color
  0x4a2ad410e3d82, skip 407, skip 634, skip 729], skip 383, skip 383, skip 1567, skip 487, skip 697, skip 1567,
  skip 1567, skip 491, skip 701, skip 399, skip 601, branch [skip 407, skip 634, skip 503, skip 733], branch
  [skip 407, skip 634, skip 503, skip 729], skip 407, skip 634, skip 503, branch [], branch []], branch [skip
  265, skip 807, branch [skip 381, color 0x56454a058bd01, color 0x5642ca0589d01, skip 383, skip 383, skip 1567,
  skip 1849, skip 1567, skip 1567, color 0x564a33143980, skip 1853, skip 399, skip 1753, color 0x24b1ba12d0583,
  color 0x4e454a030e501, skip 407, skip 1786, skip 1885], branch [skip 383, skip 383, skip 1567, color
  0x61e4ab291a480, skip 2153, skip 1195, skip 1567, skip 1355, color 0x1040521d8e281, skip 399, skip 1753, skip
  651, skip 651, skip 407, skip 1340, skip 503, skip 651], branch [skip 383, skip 383, skip 1567, skip 1671, skip
  1673, skip 1567, color 0x5c09a33190c04, color 0x20d1be24a8583, skip 399, skip 1753, skip 1695, color
  0xc0921b1a8c04, skip 1786, skip 503, skip 1703], branch [skip 383, skip 383, skip 1567, color 0x5e304b1d09605,
  skip 2153, skip 1567, color 0x5bdc8a8d3c482, color 0x5d448a8c63c82, skip 399, skip 1753, skip 1695, color
  0x1842d24b01e01, skip 407, skip 503, skip 1703], branch [skip 383, skip 383, skip 1567, skip 2151, skip 1849,
  skip 1567, skip 1567, skip 1853, skip 399, skip 1753, color 0x2a5c52b8e4c02, color 0x32b04b118a605, skip 407,
  skip 1786, skip 1881], skip 383, skip 383, skip 1567, branch [skip 387, skip 479, skip 479, skip 399, skip 479,
  skip 1663, skip 407, skip 1786, skip 1671], skip 2153, skip 1567, skip 1567, branch [skip 399, skip 483, skip
  1695, skip 407, skip 1786, skip 1703], branch [skip 399, skip 1697, skip 407, skip 1786, skip 503, skip 1705],
  skip 399, skip 1753, branch [skip 407, skip 1695, skip 503, skip 1407], branch [skip 407, skip 1786, skip 503,
  skip 1411], skip 407, skip 1786, skip 503, skip 2185, branch []], branch [skip 807, skip 807, branch [color
  0x565d52048b981, color 0x3e5d4a058bd01, color 0x5b2a8c0ca3d82, skip 383, skip 1567, color 0x4d1c83015ba00, skip
  1567, skip 1567, skip 491, color 0x351ccb010ba00, skip 399, color 0x2d665a048bd01, color 0x432a8c64a3d82, color
  0x4e205d530be01, color 0x1522de048b501, color 0x565d52048be01], branch [skip 383, skip 1567, skip 487, color
  0x4984ab295ba00, skip 387, skip 1567, skip 491, color 0x1058521d8ba81, skip 399, color 0x28205898e3d01, skip
  651, skip 651, skip 1340, skip 503, skip 651], branch [skip 383, skip 1567, skip 1671, skip 1673, skip 1567,
  skip 1567, skip 1899, skip 1901, skip 399, color 0xabc0ab4dd402, skip 1695, skip 1803, skip 1820, skip 503,
  skip 1703], branch [skip 383, skip 1567, skip 487, color 0x2dbc8a8c84582, skip 387, skip 491, color
  0x309ccb2908200, skip 399, color 0x2dbc8a8ce4582, skip 1695, color 0x4daa8c0d63d82, skip 503, skip 1703],
  branch [skip 383, skip 1567, skip 487, color 0x2982b314ba00, skip 387, skip 1567, color 0x31184b28cba00, skip
  399, color 0x4a984b315ba00, color 0x422ad4b8e4582, color 0x4c255e030bd01, color 0x2a3c8a8cda002, skip 2183],
  skip 383, skip 1567, branch [skip 387, skip 479, skip 479, skip 399, skip 479, skip 487, skip 487, skip 487],
  branch [skip 387, skip 1567, skip 483, skip 399, skip 1665, color 0x4018ab3148200, skip 503, skip 1673], skip
  1567, skip 1567, branch [skip 399, skip 483, skip 491, skip 491, skip 491], branch [skip 399, skip 1697, color
  0x4318cb00ca100, skip 503, skip 1705], skip 399, branch [color 0x3918cb3148200, skip 503, color 0xaa05e600bd01,
  color 0x431ccb2958200], branch [skip 1695, skip 503, skip 1407], branch [color 0x14a2de030bd01, skip 503, skip
  1411], branch [], skip 503, branch [], branch []], branch [skip 807, branch [color 0x18d4a3295bc80, color
  0x233a8c8ce4582, color 0x1b3a880ce4582, skip 383, skip 1567, color 0xa4ab3153a00, skip 1567, skip 1567, color
  0xd4a3315b980, color 0x162d52048e281, skip 399, color 0x4d62e2048d281, color 0x2b2c0a8ce3d82, color
  0x4b2c0a8d63d82, skip 407, color 0x533a8c8cdc002], branch [skip 383, skip 1567, color 0x61d0ab291a480, color
  0x1d0ab295ba00, skip 387, skip 1567, skip 1355, color 0x1028521d8ca81, skip 399, color 0x48285098a4a81, skip
  651, skip 651, skip 407, skip 503, skip 651], branch [skip 383, skip 1567, skip 1671, skip 1673, skip 1567,
  skip 1567, skip 1899, skip 1901, skip 399, color 0x4cae52058ca81, skip 1695, skip 1803, skip 407, skip 503,
  skip 1703], branch [skip 383, skip 1567, skip 1671, skip 1673, skip 1567, color 0x51ac880cbc582, color
  0x20e1be22c8583, skip 399, color 0x29bc880ce4582, skip 1695, color 0x49ba880d64582, skip 503, skip 1703],
  branch [skip 383, skip 1567, skip 2151, color 0x2d02b095ba00, skip 387, skip 1567, color 0x142d52058ca81, skip
  399, color 0x4c2d52058ca81, color 0x2a2c0a8be4d82, color 0x4a3a8c8d64582, skip 407, skip 2183], skip 383, skip
  1567, branch [skip 387, skip 479, skip 479, skip 399, skip 479, skip 1663, skip 407, skip 1671], branch [skip
  387, skip 1567, skip 483, skip 399, skip 1665, skip 407, skip 503, skip 1673], skip 1567, skip 1567, branch
  [skip 399, skip 483, skip 1695, skip 407, skip 1703], branch [skip 399, skip 1697, skip 407, skip 503, skip
  1705], skip 399, branch [skip 407, skip 503, color 0xca852600ca81, color 0x52bc8a8cdc002], branch [skip 407,
  skip 503, skip 1407], branch [skip 407, skip 503, skip 1411], skip 407, skip 503, branch [], branch []], skip
  807, branch [skip 807, skip 807, skip 807, skip 807, skip 807, skip 383, skip 383, branch [skip 387, skip 479,
  skip 479, skip 399, skip 479, skip 1663, skip 407, skip 487, skip 807], branch [skip 387, skip 807, skip 483,
  skip 399, skip 1665, skip 407, skip 503, skip 1673], skip 807, skip 807, skip 807, branch [skip 399, skip 1695,
  skip 407, skip 503], skip 399, branch [skip 407, skip 503, color 0x52ac0a89e3802], skip 1695, branch [skip 407,
  skip 503, color 0x24e2d6030a281], skip 407, skip 503, skip 807, skip 807], branch [branch [skip 383, skip 383,
  skip 1567, color 0x154ab2cdba00, skip 387, skip 652, skip 747, skip 749, skip 399, color 0x285062648d181, skip
  651, skip 651, skip 407, skip 1340, skip 765], branch [skip 383, skip 383, skip 1567, skip 1673, skip 1567,
  skip 1567, skip 1899, skip 1901, skip 399, color 0xa540ae4b3c02, skip 1695, skip 1803, skip 407, skip 1820,
  skip 1917], branch [skip 383, skip 383, skip 1567, skip 1673, skip 1567, color 0x2d4a3015b980, color
  0x20b9e224e0283, skip 399, color 0x9ac0864b3d82, skip 1695, color 0xc39b23189404, color 0x12d2e2048b501, color
  0x250d6204abd01], branch [skip 383, skip 383, skip 1567, color 0x1d62d20489a81, skip 387, color
  0x5d42e20489d01, color 0x1562d20489a81, skip 399, color 0x2bd48a8cb4582, skip 1695, color 0x1e52e20309d01, skip
  407, color 0x2562d20489a81], branch [skip 383, skip 383, skip 1567, skip 2153, skip 1567, skip 1567, skip 1355,
  skip 399, color 0xbac8c6433d82, color 0x2bb48ae4c3d82, color 0x43b48ae4c3d82, skip 407, color 0x4190a328db900],
  skip 383, skip 383, skip 1567, branch [skip 387, skip 1567, skip 483, skip 399, skip 1665, skip 407, color
  0x1054ab095ba00, skip 1673], skip 1567, skip 1567, branch [skip 399, skip 483, skip 1695, skip 407, color
  0x145023095b980, skip 491], branch [skip 399, skip 1697, skip 407, color 0x2310a330db900], skip 399, branch
  [skip 407, color 0x12d662048b501, color 0x566552048e281], branch [skip 407, skip 1695, color 0x24e052500e281,
  skip 1407], branch [skip 407, color 0x1352e2048b501, color 0x24e552030e281], skip 407, branch [], branch [],
  branch []], branch [branch [skip 383, skip 383, skip 1567, skip 1351, skip 387, skip 1567, skip 747, skip 749,
  skip 399, color 0x281862658d181, skip 651, skip 651, skip 407, skip 1340, skip 503], branch [skip 383, skip
  383, skip 1567, skip 1671, skip 1567, skip 1567, skip 1899, skip 1901, skip 399, color 0x1a4d3295ba00, skip
  1695, skip 1803, skip 407, skip 1820, skip 503], branch [skip 383, skip 383, skip 1567, skip 1351, skip 1567,
  color 0x184a32958180, color 0x31a483010ba00, skip 399, color 0x1a483295ba00, skip 1695, color 0x49aa846503d82,
  color 0x12c29a058b501, skip 503], branch [skip 383, skip 383, skip 1567, skip 1351, skip 387, color
  0x3d2a8c0c83d82, color 0x1942d20589a81, skip 399, color 0x1842e26509a81, skip 1695, color 0x1e42e20309d01, skip
  407, skip 503], branch [skip 383, skip 383, skip 1567, skip 1351, skip 387, skip 1567, color 0x16451a050e281,
  skip 399, color 0x1d461a058d281, color 0x422cd2b884582, color 0x4e451a030e501, skip 407, color
  0x15429a058b501], skip 383, skip 383, skip 1567, branch [skip 387, skip 479, skip 479, skip 399, skip 479, skip
  1351, skip 407, skip 1351, skip 1351], skip 1567, skip 1567, branch [skip 399, skip 483, skip 1695, skip 407,
  color 0x2d048a8cdb802], branch [skip 399, skip 1697, skip 407, color 0x61429a050b281, skip 503], skip 399,
  branch [skip 407, color 0x11c29a050b281, skip 503, color 0x61c61a058d281], branch [skip 407, skip 1695, skip
  503, skip 1407], branch [skip 407, color 0x13429a060b501, skip 503], skip 407, branch [], skip 503, branch []],
  branch [skip 383, skip 383, skip 1567, branch [skip 387, skip 479, skip 479, skip 399, skip 479, skip 651, skip
  407, skip 1340, skip 487], branch [skip 387, skip 654, skip 483, skip 399, skip 651, skip 407, skip 1340, skip
  503], skip 387, skip 1567, skip 1355, branch [skip 399, skip 651, skip 407, skip 670, skip 503, skip 651], skip
  399, branch [skip 407, skip 670, skip 503, skip 651], skip 651, skip 651, skip 407, skip 1340, skip 503, branch
  [], skip 651], branch [skip 383, skip 383, skip 1567, skip 1671, skip 1673, skip 1567, skip 1567, skip 1899,
  skip 1901, skip 399, branch [skip 407, skip 1820, skip 503, skip 1703], skip 1695, skip 1803, skip 407, skip
  1820, skip 503, branch [], skip 1703], branch [skip 383, skip 383, skip 1567, skip 1671, branch [skip 1567,
  skip 483, skip 399, skip 1665, skip 1673, skip 503], skip 1567, branch [skip 399, skip 483, skip 1695, color
  0x2d048a8cbc002, skip 491, skip 1703], branch [skip 399, skip 1695, color 0x3a09be24a8583, skip 503, skip
  1703], skip 399, branch [color 0x28840ab4e3802, skip 503, skip 1703], skip 1695, branch [color 0x132ad2058b601,
  skip 503, color 0x2c9a880563d82, skip 1411], branch [], skip 503, branch [], skip 1703], branch [skip 383, skip
  383, skip 1567, branch [skip 387, skip 479, skip 399, skip 479, skip 1663, skip 407, skip 487], branch [skip
  387, skip 483, skip 399, skip 1665, skip 407, skip 503], skip 387, branch [skip 399, skip 483, skip 1695, skip
  407, skip 491, skip 1703], branch [skip 399, skip 1695, skip 407, skip 503, skip 1703], skip 399, branch [skip
  407, skip 503, skip 1703], skip 1695, branch [skip 407, skip 503, color 0x2cda8c0d5b802, skip 1411], skip 407,
  skip 503, branch [], skip 1703], branch [skip 383, skip 383, skip 1567, branch [skip 387, skip 479, skip 479,
  skip 399, skip 479, skip 1663, skip 407, skip 2151, skip 487], branch [skip 387, skip 1567, skip 399, skip
  1665, skip 407, color 0x10282b095ba00], skip 387, skip 1567, branch [skip 399, skip 1697, skip 407, color
  0x5142d2058b281, skip 1705], skip 399, branch [skip 407, color 0xaa40ab48b802, skip 2183], branch [skip 407,
  skip 1695, color 0x2003d2558e281], branch [skip 407, color 0x1342d2058b601, color 0x24c552030e281, skip 1411],
  skip 407, branch [], branch [], skip 2183], branch [skip 383, skip 383, skip 1567, branch [skip 387, skip 479,
  skip 399, skip 479, skip 1663, skip 407, color 0x4498a9a8b2100], branch [skip 387, skip 1567, skip 483, skip
  399, skip 1665, skip 407, skip 2153, skip 503], skip 387, skip 1567, skip 1355, skip 399, branch [skip 407,
  color 0x2c3c8a8c5b802, skip 503, skip 2185], branch [skip 407, skip 1695, skip 503], branch [skip 407, color
  0x543a8c0cdb802, skip 503, skip 1411], skip 407, branch [], skip 503, branch []], skip 383, skip 383, skip
  1567, branch [skip 387, skip 479, skip 479, skip 399, skip 479, skip 1663, skip 407, branch [], skip 487, skip
  1671], branch [skip 387, skip 1567, skip 483, skip 399, skip 1665, skip 407, branch [], skip 503, skip 1673],
  skip 1567, skip 1567, branch [skip 399, skip 483, skip 1695, skip 407, branch [], skip 491, skip 1703], branch
  [skip 399, skip 1697, skip 407, branch [], skip 503, skip 1705], skip 399, branch [skip 407, branch [], skip
  503, branch [], branch []], branch [skip 407, skip 1695, skip 503, branch [], skip 1407], branch [skip 407,
  branch [], skip 503, branch [], skip 1411], skip 407, branch [], skip 503, branch [], branch [], branch []]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
private def cert140_560 := need_of_pair_third (140,560) tree140_560 (by
  rw [thirdPool_eq]
  decide +kernel)

private def tree140_580 (α : Type) (skip color : Nat → α) (branch : List α → α) : α :=
  branch [skip 257, skip 799, branch [skip 373, branch [skip 7, skip 7, skip 7, skip 7, skip 7, color
  0x233c529483a01, color 0x282b0c8ce3d82, skip 263, skip 807, color 0x62bc1e1305201, color 0x5a091b2943c80, skip
  807, color 0x2b3c529481a01, color 0x433c529486201, color 0x33c52948e201, skip 383, skip 383, skip 383, skip
  1567, skip 1665, skip 1567, color 0x633c529486201, skip 1845, color 0x52bc561483201, skip 1607, color
  0x282b0c8ce3802, skip 1745, skip 1745, skip 1703, color 0x502b0cbce5002], branch [skip 7, skip 7, skip 7, skip
  7, skip 7, color 0x253c560309a01, color 0x53c562b09a01, skip 263, skip 807, color 0x4039d66301a01, color
  0x1d3c560309a01, skip 807, color 0x1bac8834e5582, color 0x403c565301a01, color 0x153c560309a01, skip 383, skip
  383, skip 383, skip 1567, skip 1841, skip 1187, color 0xd833e1298203, skip 1845, skip 1203, skip 1607, color
  0x1019213b29c04, skip 1745, skip 1745, skip 1703, color 0x54ab0c83e5582], skip 7, skip 7, skip 7, skip 7, skip
  7, branch [skip 807, skip 807, color 0x23c509883a01, skip 807, color 0x5aab549be0d82, color 0x42545e3c85201,
  skip 383, skip 383, skip 1567, skip 1841, skip 1567, skip 1567, skip 491, skip 1845, skip 399, skip 1778, skip
  1877, color 0x418dcb31c2100, skip 503, color 0xe3c52248b801, color 0x52ab0c9cdb802], branch [skip 807, color
  0x1d091b2942480, skip 807, color 0x1aab080bdd482, color 0x22ab0c8ce3d82, skip 383, skip 383, skip 1567, skip
  1841, skip 1567, skip 1567, color 0x52bb0a8ce3d82, skip 1845, skip 399, skip 1778, skip 1877, skip 407, skip
  503, color 0xe3c56280ca01, color 0x52ab0c8bdd002], skip 807, skip 807, branch [color 0x1bc60a085181, skip 807,
  color 0x1ba808305bc82, color 0x5ae052b3d8c82, color 0x463c1d5486201, skip 383, skip 383, skip 383, skip 1567,
  skip 1567, skip 1567, color 0x189233143980, skip 1845, skip 1777, skip 1778, skip 1877, color 0x40b9d66483a01,
  color 0x2e030a8cdb802, skip 1367, color 0x60bc1a2486501], branch [skip 383, skip 383, skip 383, skip 1567, skip
  1841, skip 1195, skip 1567, skip 747, skip 749, skip 2001, color 0x503c509883201, skip 651, skip 1211, color
  0x2bab0c8ce3802, skip 763, skip 765, skip 651], skip 807, branch [skip 383, skip 383, skip 383, skip 1567, skip
  1673, skip 1567, color 0x3d2b4818cbd82, skip 1845, skip 1599, color 0x4bab081ce5582, skip 1877, color
  0x29ab4803c8d82, skip 1745, skip 1745, skip 1703], branch [skip 383, skip 383, skip 383, skip 1567, skip 1841,
  skip 1195, color 0x3d2b0c8ce3d82, skip 1845, skip 1599, skip 2070, skip 1877, skip 1211, skip 1745, skip 1745,
  skip 1703], branch [skip 383, skip 383, skip 383, skip 1567, skip 1841, skip 1567, skip 1567, skip 1845, skip
  2001, color 0x543c56048b201, skip 1877, color 0xc56463c85201, color 0x543c562c83201, skip 1745, skip 2183],
  branch [skip 383, skip 383, skip 383, skip 1567, skip 1841, skip 1567, skip 1567, skip 1355, skip 1781, skip
  1782, skip 1877, color 0x93e422483d01, color 0x2bab0c8c5b802, skip 1371, skip 2185], skip 383, skip 383, skip
  383, skip 1567, skip 1841, skip 1567, skip 1567, branch [skip 403, color 0x3d2c8cb4bd582, skip 411, color
  0x2d3b5280e3c82, skip 491, skip 1355], skip 1845, skip 2001, branch [skip 407, skip 503, skip 1745, skip 1703,
  skip 1782], skip 1877, branch [], branch [], skip 1745, skip 1745, branch [], branch []], branch [skip 7, skip
  7, skip 7, skip 7, skip 7, skip 373, skip 1109, skip 259, skip 373, skip 373, skip 373, skip 259, skip 373,
  skip 373, skip 373, skip 373, skip 383, skip 383, skip 383, skip 799, branch [skip 387, skip 479, skip 479,
  skip 399, color 0x6212b3142180, skip 407, color 0x46212b3142180, skip 373, skip 373], skip 2145, skip 799, skip
  799, skip 799, skip 373, skip 1203, branch [skip 407, skip 373, skip 373, skip 373, skip 373], skip 373, skip
  373, skip 373, branch [], skip 373, skip 373, skip 373, skip 373], branch [skip 7, skip 7, skip 7, skip 7, skip
  7, branch [skip 263, skip 807, color 0x62345d1483a01, color 0x1da94b3142580, skip 807, color 0x2a34561581a01,
  color 0x2345d150ba01, skip 383, skip 383, skip 1567, skip 487, skip 1665, skip 1567, skip 491, skip 2213, skip
  1778, skip 495, skip 1695, color 0x13b12100a9c04, skip 503, skip 1703, color 0x1a858db54b802], branch [skip
  263, color 0x5652621302d01, color 0x56433e2298583, skip 807, color 0x6433e2298583, skip 383, skip 383, skip
  1567, skip 1663, skip 1665, skip 1567, color 0x52830a8cbd582, skip 2213, skip 1778, skip 495, skip 1695, skip
  407, skip 503, skip 1703, color 0x52830a8cdb802], skip 263, skip 807, branch [skip 807, skip 807, color
  0x2d34621481d01, color 0x3a233e5a98203, skip 383, skip 383, skip 383, skip 1567, skip 1665, skip 1567, color
  0x559232143980, skip 1845, color 0x1a462e3498203, skip 1745, skip 1695, skip 1607, color 0x50b4651482a01, skip
  1745, color 0x122b3e4498203], branch [color 0x1b2609085181, skip 807, color 0x2c31d61581a01, color
  0x46341e1585201, skip 383, skip 383, skip 383, skip 1567, skip 1351, skip 1567, color 0x64521a1306501, skip
  1845, skip 1778, skip 1745, skip 1695, skip 1607, color 0x28030a8cdb802, skip 1367, color 0x60b41e1585201],
  branch [skip 383, skip 383, skip 383, skip 1567, skip 1663, skip 1665, skip 652, skip 1355, skip 2213, color
  0x504c509083181, skip 1363, skip 651, skip 667, skip 668, skip 763, skip 765, skip 651], skip 807, branch [skip
  383, skip 383, skip 383, skip 1567, skip 1663, skip 1665, color 0x5ae4521301e01, skip 2213, skip 2070, skip
  1745, skip 1695, skip 1211, skip 1745, skip 1745, skip 1703], branch [skip 383, skip 383, skip 383, skip 1567,
  skip 1663, skip 1665, skip 1567, skip 1845, color 0x544c561583201, skip 1745, skip 1695, skip 1607, color
  0x5434561582a01, skip 1745, skip 1703], branch [skip 383, skip 383, skip 383, skip 1567, skip 1663, skip 1665,
  skip 1567, skip 1355, skip 1782, skip 1745, skip 1695, skip 1607, color 0x2b830a8c4b802, skip 1371, skip 1703],
  skip 383, skip 383, skip 383, skip 1567, skip 1663, skip 1665, skip 1567, branch [skip 483, skip 1347, skip
  411, color 0x2d030a8cbd002, skip 491, skip 1355], skip 2213, branch [skip 407, skip 503, skip 1745, skip 1703,
  skip 1782], skip 1745, skip 1695, skip 1607, branch [], skip 1745, skip 1745, skip 1703, branch []], branch
  [skip 7, skip 7, skip 7, skip 7, skip 7, branch [skip 263, skip 807, color 0x62045d5301a01, skip 807, skip 807,
  color 0x421c5d030ba01, skip 383, skip 383, skip 1567, skip 487, skip 2145, skip 1187, skip 491, skip 2213, skip
  399, skip 495, skip 1695, color 0x1401213b29c04, skip 503, skip 1703, color 0x5acb0c9d5b802], branch [skip 263,
  color 0x5604622301d01, color 0x560b0602c9a03, skip 807, color 0x3e5b060298a03, color 0x401c56530ca01, skip 383,
  skip 383, skip 1567, color 0x65212b3143980, skip 2145, skip 1187, color 0x4a930a8d3cd82, color 0x12d2520309a81,
  skip 399, skip 495, skip 1695, skip 407, skip 503, skip 1703, color 0x5a930a8d4b802], skip 263, skip 807,
  branch [skip 807, skip 807, color 0x3a5b060298a03, color 0x1504622301d01, skip 383, skip 383, skip 383, skip
  1567, skip 1841, skip 1187, color 0x6501232143980, skip 1845, skip 1203, skip 1745, skip 1695, skip 1607, color
  0x50b46504e1a01, skip 1745, color 0x6084565301a01], branch [color 0x19c60a085181, skip 807, color
  0x1ac808305bc82, color 0x450656309a01, skip 383, skip 383, skip 383, skip 1567, skip 1351, skip 1187, color
  0x6401e22301d01, skip 1845, skip 1203, skip 1745, skip 1695, skip 1607, color 0x5e0b3e4298203, skip 1367, color
  0x6451d60309a01], branch [skip 383, skip 383, skip 383, skip 1567, color 0x1d4560309a01, skip 2145, skip 651,
  skip 1355, color 0x11d4520309a81, skip 1203, skip 1745, skip 651, skip 667, skip 668, skip 764, skip 766, skip
  651], skip 807, branch [skip 383, skip 383, skip 383, skip 1567, skip 1671, skip 1673, color 0x3d4b4818cbd82,
  color 0x215b3e0a98583, skip 1203, skip 1745, skip 1695, color 0x3c5b3e0a98203, skip 1745, skip 1745, skip
  1703], branch [skip 383, skip 383, skip 383, skip 1567, skip 2143, skip 1841, skip 1187, skip 1845, skip 1203,
  skip 1745, skip 1695, skip 1607, color 0x5434560589a01, skip 1745, skip 1703], branch [skip 383, skip 383, skip
  383, skip 1567, skip 2143, skip 1841, skip 1187, skip 1355, skip 1203, skip 1745, skip 1695, skip 1607, color
  0x2bcb0a8c4b802, skip 1371, skip 1703], skip 383, skip 383, skip 383, skip 1567, branch [skip 387, skip 479,
  skip 399, skip 407, skip 2143, skip 487, skip 1351], skip 2145, skip 1187, branch [skip 403, skip 1347, skip
  411, color 0x2c8b0a853cd82, skip 491, skip 1355], branch [skip 403, skip 499, skip 1695, skip 1607, skip 1846,
  skip 507, skip 1703], skip 1203, skip 1745, skip 1695, skip 1607, branch [], skip 1745, skip 1745, skip 1703,
  branch []], branch [skip 7, skip 7, skip 7, skip 7, skip 7, branch [skip 265, skip 807, color 0x62465d5303a01,
  skip 807, skip 807, color 0x5b8b529ce0d82, skip 383, skip 383, skip 1567, skip 487, skip 1841, skip 1567, skip
  1567, skip 1845, skip 399, skip 1778, skip 1873, color 0x13e1210329c04, skip 503, skip 2185, color
  0x528b0c9cdb802], branch [skip 807, color 0x4654562b04a01, skip 807, skip 807, color 0x3a834a98cd582, skip 383,
  skip 383, skip 1567, skip 2143, skip 1841, skip 1567, skip 1567, skip 1845, skip 399, skip 1778, skip 1873,
  skip 407, skip 503, color 0xe42522b0c801, color 0x528b0a84e3d82], skip 807, skip 807, branch [skip 807, skip
  807, color 0x542c626303d01, color 0x32033e5a98203, color 0x3b0b0ae45bc82, skip 383, skip 383, skip 383, skip
  1567, skip 1841, skip 1567, skip 1567, skip 1845, skip 2001, skip 2066, skip 1873, color 0xe46455303a01, color
  0x50d4562c83201, skip 1745, color 0x530b0a84e3d82], branch [color 0x1c260e085181, skip 807, color
  0x1a8808305bc82, color 0x5a8b0ae483d82, skip 383, skip 383, skip 383, skip 1567, skip 1351, skip 1567, skip
  1567, skip 1845, skip 1777, skip 1778, skip 1873, skip 2009, color 0x280b0ae4db802, skip 1367, color
  0x60c61a2306501], branch [skip 383, skip 383, skip 383, skip 1567, skip 2143, skip 1841, skip 1195, skip 1324,
  skip 749, skip 1203, color 0x5046509883201, skip 651, skip 667, skip 668, skip 763, skip 765, skip 651], skip
  807, branch [skip 383, skip 383, skip 383, skip 1567, skip 1671, skip 1673, skip 1567, skip 1845, skip 1599,
  color 0x2b834a98cd582, skip 1695, color 0x2b834a98cd002, skip 1745, skip 1745, skip 1703], branch [skip 383,
  skip 383, skip 383, skip 1567, skip 2143, skip 1841, skip 1195, skip 1845, skip 1599, skip 2070, skip 1695,
  skip 1211, skip 1745, skip 1745, skip 1703], branch [skip 383, skip 383, skip 383, skip 1567, skip 2143, skip
  1841, skip 1567, skip 1567, skip 1781, skip 1782, skip 1873, color 0x946422303d01, color 0x2b8b0a845bc82, skip
  1371, skip 2185], skip 383, skip 383, skip 383, skip 1567, skip 2143, skip 1841, skip 1567, skip 1567, skip
  1845, skip 2001, branch [skip 407, skip 503, skip 1745, skip 1703, skip 1782], skip 1873, branch [], branch [],
  skip 1745, skip 1745, branch [], branch []], skip 7, skip 7, skip 7, skip 7, skip 7, branch [skip 265, skip
  807, branch [skip 807, skip 807, color 0x5b630a8ca3d82, skip 383, skip 383, skip 1567, skip 1841, skip 1567,
  skip 1567, skip 491, skip 1845, skip 399, skip 1778, skip 495, skip 1873, skip 1877, color 0x50a45d6483201,
  color 0x50a45d6483a01], skip 807, skip 807, branch [skip 383, skip 383, skip 1567, skip 487, skip 2145, skip
  1195, skip 491, skip 2213, skip 399, skip 1778, skip 495, skip 1695, skip 1877, skip 503, skip 1703], branch
  [skip 383, skip 383, skip 1567, skip 487, skip 1841, skip 1567, skip 1567, skip 1845, skip 399, skip 1778, skip
  495, skip 1873, skip 1877, color 0x2a3b4a98ca002, skip 2183], skip 383, skip 383, skip 1567, skip 487, skip
  2145, skip 1567, skip 1567, skip 491, skip 2213, skip 399, skip 1778, skip 495, skip 1873, skip 1877, branch
  [], skip 503, skip 2185, branch []], branch [skip 265, branch [skip 807, skip 807, color 0x2d64622483d01, skip
  383, skip 383, skip 1567, skip 1841, skip 1567, skip 1567, color 0x5464565604a01, skip 1845, skip 399, skip
  1778, skip 495, skip 1873, skip 1877, skip 407, color 0x50e4522584e01], skip 807, skip 807, branch [skip 383,
  skip 383, skip 1567, skip 1671, skip 1673, skip 1567, color 0x39ab080d5bc82, skip 2213, skip 399, skip 1778,
  skip 495, skip 1695, skip 1878, skip 503, skip 1703], branch [skip 383, skip 383, skip 1567, skip 2143, skip
  1841, skip 1567, skip 1567, skip 1845, skip 399, skip 1778, skip 495, skip 1873, skip 1877, skip 407, skip
  2183], skip 383, skip 383, skip 1567, branch [skip 387, skip 479, skip 479, skip 399, skip 1663, skip 1343,
  skip 407, skip 1351], skip 2145, skip 1567, skip 1567, branch [skip 399, skip 1778, skip 1347, skip 407, skip
  1355], branch [skip 399, skip 1778, skip 495, skip 1697, skip 407, skip 503, skip 1705], skip 399, skip 1778,
  skip 495, skip 1874, skip 1878, skip 407, skip 503, skip 2185, branch []], skip 807, skip 807, branch [skip
  807, skip 807, branch [skip 383, skip 383, skip 383, skip 1567, skip 1673, skip 1567, color 0x5851232943980,
  skip 1845, skip 1599, skip 2066, skip 1745, skip 1695, skip 1877, color 0x528c656483201, skip 1745], branch
  [skip 383, skip 383, skip 383, skip 1567, skip 1841, skip 1195, color 0x5e44655481a01, skip 1845, skip 1599,
  skip 2066, skip 1745, skip 1695, skip 1877, skip 1211, skip 1745], branch [skip 383, skip 383, skip 383, skip
  1567, skip 1841, skip 1567, skip 1567, skip 1355, skip 1781, skip 1782, skip 1745, skip 1873, skip 1877, skip
  2009, color 0x4195a328c3900], skip 383, skip 383, skip 383, skip 1567, skip 1841, skip 1567, skip 1567, branch
  [skip 403, skip 1782, skip 1347, skip 411, skip 491, skip 491], skip 1845, skip 2001, skip 2066, skip 1745,
  skip 1873, skip 1877, branch [], branch [], skip 1745, branch []], branch [skip 807, skip 807, branch [skip
  383, skip 383, skip 383, skip 1567, skip 1351, skip 1567, color 0x181232943980, skip 1845, skip 1599, skip
  1778, skip 1745, skip 1695, skip 1877, color 0x29e008085bc82, skip 1367], branch [skip 383, skip 383, skip 383,
  skip 1567, skip 1351, skip 1195, color 0x3d2852b0dbc82, skip 1845, skip 1599, skip 1778, skip 1745, skip 1695,
  skip 1877, skip 1211, skip 1367], branch [skip 383, skip 383, skip 383, skip 1567, skip 1351, skip 1567, skip
  1567, skip 1845, skip 1777, skip 1778, skip 1745, skip 1873, skip 1877, skip 2009, color 0x4295a33043900], skip
  383, skip 383, skip 383, skip 1567, skip 1351, skip 1567, skip 1567, branch [skip 403, skip 1778, skip 1347,
  skip 411, skip 491], skip 1845, skip 1777, skip 1778, skip 1745, skip 1873, skip 1877, skip 2009, branch [],
  skip 1367, branch []], branch [skip 383, skip 383, skip 383, skip 807, branch [skip 387, skip 479, skip 479,
  skip 399, skip 1663, skip 651, skip 407, skip 487, skip 487], skip 2145, skip 807, skip 807, skip 807, branch
  [skip 403, skip 750, skip 499, skip 651, skip 411, skip 670, skip 507, skip 651], skip 2001, branch [skip 407,
  skip 503, skip 766, skip 651], skip 1745, skip 651, skip 651, skip 807, skip 807, skip 807, skip 807, skip
  651], skip 807, branch [skip 383, skip 383, skip 383, skip 1567, skip 1671, skip 1673, skip 1567, branch [skip
  403, skip 483, skip 1347, skip 491, skip 491, skip 1355], skip 2213, skip 1599, skip 2066, skip 1745, skip
  1695, skip 2293, branch [], skip 1745, skip 1745, skip 1703], branch [skip 383, skip 383, skip 383, skip 1567,
  branch [skip 387, skip 479, skip 399, skip 1663, skip 1343, skip 407, skip 487], skip 2145, skip 1195, branch
  [skip 403, skip 483, skip 1347, skip 411, skip 491, skip 1355], branch [skip 403, skip 1782, skip 499, skip
  1695, skip 411, skip 507, skip 1703], skip 1599, skip 2066, skip 1745, skip 1695, skip 2293, skip 1211, skip
  1745, skip 1745, skip 1703], branch [skip 383, skip 383, skip 383, skip 1567, skip 2143, skip 1841, skip 1567,
  skip 1567, skip 1845, skip 2001, skip 2066, skip 1745, skip 1873, skip 1877, branch [], branch [], skip 1745,
  skip 2183], branch [skip 383, skip 383, skip 383, skip 1567, skip 2143, skip 1841, skip 1567, skip 1567, skip
  1355, skip 1781, skip 1782, skip 1745, skip 1873, skip 1877, skip 2009, branch [], skip 1371, skip 2185], skip
  383, skip 383, skip 383, skip 1567, branch [skip 387, skip 479, skip 479, skip 399, skip 1663, skip 1343, skip
  407, skip 1671, skip 487, skip 1351], skip 2145, skip 1567, skip 1567, branch [skip 403, skip 1782, skip 1347,
  skip 411, branch [], skip 491, skip 1355], branch [skip 403, skip 1782, skip 499, skip 1697, skip 1609, skip
  1846, skip 507, skip 1705], skip 2001, skip 2066, skip 1745, skip 2177, branch [skip 1211, skip 1878, skip
  1371, skip 1745, skip 1411], branch [], branch [], skip 1745, skip 1745, branch [], branch []]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
private def cert140_580 := need_of_pair_third (140,580) tree140_580 (by
  rw [thirdPool_eq]
  decide +kernel)

private def tree140_672 (α : Type) (skip color : Nat → α) (branch : List α → α) : α :=
  branch [skip 799, skip 799, skip 799, skip 799, branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7,
  skip 7, skip 7, skip 7, branch [skip 799, skip 799, skip 799, skip 799, color 0x22be0ab403d82, skip 383, skip
  383, skip 383, skip 1567, skip 1567, skip 1567, skip 483, color 0x44339a148e501, color 0x2ac60ab483d82, color
  0xc339a648bd01, color 0x5c0a3e1298203, skip 503, color 0x52b80ab45b802], skip 799, skip 799, skip 799, skip
  799, skip 799, skip 383, skip 383, skip 383, skip 799, skip 1665, skip 799, skip 799, skip 483, branch [skip
  399, skip 399, skip 399, skip 399, skip 799], branch [skip 407, skip 503, color 0x1533d2048b281, skip 799, skip
  799], branch [], branch [], skip 1367, branch [], skip 799, skip 799], skip 7, skip 7, skip 7, skip 7, skip 7,
  skip 7, skip 7, skip 7, skip 7, skip 7, branch [skip 799, skip 799, skip 799, skip 799, branch [skip 383, skip
  383, skip 383, skip 799, skip 395, skip 799, color 0x32a09b1903a00, skip 399, color 0x118a3285b900, color
  0x18439a648d281, skip 799, color 0x8451a3c8e501, color 0x4118a3285b900], skip 383, skip 383, skip 383, skip
  1567, skip 1567, skip 1567, skip 1347, branch [skip 399, color 0x3209b195ba00, skip 411, color 0x43209b195ba00,
  skip 503], skip 399, branch [skip 407, skip 503, color 0x52a80ae3dc802], branch [skip 407, color
  0x41209b195ba00, skip 503, color 0x43209b195ba00], branch [skip 1211, color 0x63439a2c8b501, skip 503], branch
  [], branch [], skip 503, branch []], skip 799, skip 799, skip 799, skip 799, skip 799, branch [skip 383, skip
  383, skip 383, skip 799, skip 1673, skip 799, skip 799, skip 491, branch [skip 399, skip 399, skip 399], branch
  [skip 407, skip 503, skip 799], branch [skip 407, color 0x41089b195ba00, skip 503, skip 1705], skip 799, branch
  [], branch [], skip 507, skip 799], skip 383, skip 383, skip 383, skip 799, skip 2145, skip 799, skip 799, skip
  799, branch [skip 399, branch [skip 407, skip 503, skip 799], skip 411, branch [], skip 507, skip 799], branch
  [skip 399, skip 399, skip 399, skip 399, skip 399], branch [skip 407, skip 503, branch [], skip 799, skip 799],
  branch [skip 407, branch [], skip 503, skip 2183, branch []], skip 799, branch [], branch [], skip 1367, branch
  [], skip 799, skip 799]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
private def cert140_672 := need_of_pair_third (140,672) tree140_672 (by
  rw [thirdPool_eq]
  decide +kernel)

private def tree146_322 (α : Type) (skip color : Nat → α) (branch : List α → α) : α :=
  branch [skip 15, skip 32, skip 99, branch [skip 99, branch [skip 32, skip 99, skip 7, skip 7, skip 7, skip 99,
  color 0x46292080a1501, skip 40, color 0x16116080ba501, color 0x51009664ba501, color 0x26116080ba501, skip 99,
  skip 99, skip 99, skip 99, skip 383, skip 383, skip 383, skip 383, skip 99, skip 99, skip 99, skip 383, skip
  99, skip 383, skip 383, skip 99, skip 99, skip 383, skip 99], skip 32, branch [skip 32, skip 7, skip 7, skip 7,
  skip 107, color 0x3d392080a1501, color 0x41292080a4d01, skip 32, color 0x6538920496501, color 0x25113880ba501,
  skip 32, skip 32, skip 32, skip 32, skip 383, skip 383, skip 383, skip 383, skip 32, skip 32, skip 32, skip
  383, skip 32, skip 383, skip 32, skip 383, skip 383, skip 32, skip 32], branch [skip 130, color
  0x29e12080b9501, skip 7, skip 7, skip 7, skip 107, color 0x39b92080a6501, color 0x41a92080a4d01, skip 40, color
  0x61e13880ba501, skip 230, skip 138, color 0x182b983243d82, skip 230, skip 230, skip 383, skip 383, skip 383,
  skip 230, skip 383, skip 230, skip 230, skip 383, skip 230, skip 383, skip 383, skip 383, skip 230, skip 230,
  skip 230], skip 130, branch [skip 7, skip 7, skip 7, skip 107, color 0x12932080a3d01, color 0x42831090a4d01,
  skip 40, color 0x651322810bd01, color 0x551362810a501, color 0x22916080ba501, skip 138, color 0x2d031090ba501,
  color 0x5143108092501, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383], skip 7, skip 7, skip 7, skip 107, branch
  [skip 40, skip 107, skip 107, skip 107, skip 107, skip 383, skip 383, skip 383, skip 383, skip 107, skip 107,
  skip 107, skip 383, skip 383, skip 383, skip 383, skip 107, skip 107, skip 107, skip 107], branch [skip 40,
  skip 40, color 0x5128e2013cd01, skip 138, color 0x2a28920593d01, skip 205, skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip
  383], skip 40, branch [skip 40, skip 40, skip 40, skip 383, skip 383, skip 383, skip 383, skip 40, skip 40,
  skip 40, skip 383, skip 383, skip 383, skip 383, skip 40, skip 40, skip 40, skip 40], branch [skip 138, color
  0x5650928492501, skip 138, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383], branch [skip 138, skip 238, skip 138, skip
  205, skip 383, skip 383, skip 383, skip 238, skip 383, skip 238, skip 238, skip 383, skip 383, skip 383, skip
  383, skip 238, skip 238, skip 238, skip 238], skip 138, branch [skip 383, skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383],
  branch [skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383], skip 205, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383], skip 99, skip 99, branch [skip 32, skip 32, branch [skip 32, color 0x53c322810cd01, skip
  7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 40, skip 40, skip 205, skip 40, color 0x1cab983a34d82, skip 40,
  skip 205, skip 383, skip 383, skip 383, skip 230, skip 383, skip 230, skip 230, skip 383, skip 230, skip 383,
  skip 383, skip 383, skip 230, skip 230, skip 230], skip 32, skip 99, skip 99, skip 7, skip 7, skip 7, skip 7,
  skip 7, skip 7, skip 40, skip 40, branch [skip 40, skip 40, skip 40, skip 383, skip 383, skip 383, skip 238,
  skip 383, skip 238, skip 238, skip 383, skip 383, skip 383, skip 383, skip 238, skip 238, skip 238, skip 238],
  skip 205, skip 40, skip 99, skip 40, skip 99, skip 383, skip 99, skip 383, skip 383, skip 383, skip 99, skip
  99, skip 99, skip 383, skip 99, skip 383, skip 99, skip 383, skip 383, skip 99, skip 99, skip 383, skip 99],
  skip 32, skip 32, skip 197, skip 130, skip 32, skip 32, skip 32, skip 32, skip 7, skip 7, skip 7, skip 7, skip
  7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 383, skip 99, skip 383,
  skip 32, skip 197, skip 130, skip 32, skip 32, skip 32, skip 383, skip 32, skip 99, skip 99, skip 32, skip 32,
  skip 7, skip 7, skip 7, skip 7, skip 7, skip 7]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
private def cert146_322 := need_of_pair_third (146,322) tree146_322 (by
  rw [thirdPool_eq]
  decide +kernel)

private def tree148_200 (α : Type) (skip color : Nat → α) (branch : List α → α) : α :=
  branch [skip 3, skip 3, skip 99, branch [skip 99, skip 800, skip 15, skip 15, skip 111, skip 111, branch [skip
  256, color 0x2e5b9c3085482, skip 373, color 0x5b03aa849c203, skip 7, skip 7, skip 7, skip 7, color
  0x2b0cd28983c82, skip 264, color 0x4453665180a01, color 0x408a21d86501, skip 808, color 0x3b5c9a9884482, color
  0x5c13222180d01, skip 383, skip 479, skip 387, skip 1845, skip 399, skip 1600, skip 495, skip 1696, skip 1877,
  skip 407, skip 1608, skip 503, skip 1745, skip 1704, color 0x535a9c00cbd82], branch [skip 256, color
  0x39830a018cd01, skip 800, skip 800, color 0x51830a0189501, skip 7, skip 7, skip 7, skip 7, skip 7, skip 264,
  color 0x41830a018cd01, skip 808, skip 808, color 0x59830a018bd01, color 0x11830a018cd01, skip 479, skip 387,
  color 0x34c5033083a00, skip 399, skip 495, skip 1696, color 0x49830a018cd01, skip 407, skip 1608, skip 503,
  color 0x21830a018ca81, skip 1704, color 0x10cbc64298203], skip 256, branch [skip 800, skip 800, skip 800, color
  0xd2a461498203, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 800, skip 800, skip 800, color
  0x58c3d2b986582, skip 383, skip 387, skip 1349, skip 399, skip 800, color 0xc5ad4b083d82, skip 800, skip 407,
  skip 800, skip 503, color 0x2adbd4818c582, skip 800, skip 800], skip 800, skip 800, skip 800, branch [skip 7,
  skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 383, skip 479, skip 387,
  skip 399, skip 800, skip 495, skip 800, skip 407, skip 800, skip 503, color 0x58dad4b1c3802, skip 800, skip
  800], skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 383,
  skip 479, skip 387, branch [skip 399, skip 483, skip 483, skip 483, skip 7, skip 7, skip 7, skip 7], skip 399,
  skip 800, skip 495, branch [skip 7, skip 7, skip 7, skip 808, skip 1493], skip 800, skip 800, skip 7, skip 7,
  skip 7, skip 7, skip 7, skip 7], skip 99, skip 898, branch [skip 15, skip 15, skip 111, branch [skip 111, color
  0x42030e018ca01, skip 256, color 0x24e48330d2480, skip 928, color 0x514b0a818a501, skip 7, skip 7, skip 7, skip
  119, color 0x4c33ae5498203, skip 264, color 0x65130a018cd01, color 0x130a1d8cd01, skip 936, color
  0xc4bae2418583, color 0x45130a018cd01, skip 479, skip 387, skip 483, skip 399, color 0x4e48330d3a00, skip 1696,
  color 0x235219bb09404, skip 407, skip 1608, skip 503, color 0x2cdc5281e3d82, skip 1704, color 0x52bad481c6582],
  skip 111, branch [skip 256, color 0x530a461298203, skip 373, color 0x541d8e1304a01, color 0xe1452b183c82, skip
  7, skip 7, skip 7, skip 7, skip 7, skip 264, color 0x644b555180a01, color 0x41b089d04a01, skip 936, color
  0x183a98304d582, color 0x444b555180a01, skip 383, skip 479, skip 387, skip 483, skip 399, skip 1600, skip 495,
  skip 1696, skip 1877, skip 407, skip 1608, skip 503, skip 1745, skip 1704, color 0x533c5281ce582], skip 256,
  branch [color 0x629454d183d82, skip 928, color 0x539c8a930a501, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7,
  skip 7, color 0x39b0e1c8a501, skip 936, color 0x1abc54bc86582, color 0x20bc52b986582, skip 383, skip 387, skip
  483, skip 399, skip 1600, color 0x250bc21218283, color 0x254bc21298583, skip 407, skip 1608, skip 503, color
  0x2adc5481e3d82, skip 1704, color 0x52bc54b986582], branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7,
  skip 7, skip 7, skip 259, color 0x1812d4d403d82, color 0x34b0e598a501, skip 383, skip 479, skip 387, skip 483,
  skip 399, skip 660, skip 495, skip 757, skip 643, skip 407, skip 1608, skip 503, color 0x435643a498283, skip
  643, skip 643], skip 928, branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip
  7, color 0x51d8a130cd01, skip 383, skip 479, skip 483, skip 1600, skip 495, color 0x1d4b0a118e281, skip 1696,
  skip 407, skip 1608, skip 503, color 0x254b0a118e281, skip 1704, color 0x124bc64298203], branch [skip 7, skip
  7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 383, skip 479, skip 387, skip
  399, skip 1600, color 0x289452b183d82, skip 1696, skip 407, skip 1608, skip 503, color 0x28945281e3d82, skip
  1704, color 0x50945281e3d82], skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7,
  skip 7, skip 7, skip 383, skip 479, skip 387, skip 483, skip 399, skip 1600, skip 495, branch [skip 7, skip 7,
  skip 7, skip 1489, skip 1493], skip 1696, branch [skip 7, skip 7, skip 7, skip 7, skip 7], skip 7, skip 7, skip
  7, skip 7, skip 7, skip 7], skip 15, skip 15, skip 111, branch [skip 111, branch [skip 256, skip 373, color
  0x54258a8309201, skip 7, skip 7, skip 7, skip 111, skip 111, skip 111, skip 111, color 0x423089d85201, skip
  936, color 0x5c230a850ba01, color 0x423562980a01, skip 111, skip 111, skip 383, skip 479, skip 387, skip 1568,
  skip 483, skip 1845, skip 111, skip 1696, skip 1877, skip 111, skip 111, skip 111, skip 111, skip 111, color
  0x534cd281e3c82], skip 256, branch [skip 7, skip 7, skip 7, skip 119, color 0x1a4c833142480, color
  0x324c830952480, skip 259, color 0x524c83315a480, skip 259, color 0x382ad4d184582, color 0x32b0e598a501, color
  0x2a4c833102480, color 0x1a4c8528b2480, skip 383, skip 479, skip 387, skip 644, skip 483, skip 741, skip 399,
  skip 757, skip 643, skip 407, skip 1608, skip 503, color 0x5caad451e3802, skip 643, skip 643], skip 928, branch
  [skip 7, skip 7, skip 7, skip 119, color 0x45158a830a501, color 0x22958a030cd01, skip 264, color
  0x55158a830a501, color 0x5a4c83295bc80, skip 936, color 0x52b0e118a501, color 0x45158a830a501, color
  0x15158a830a501, skip 383, skip 479, skip 1568, skip 483, color 0x324c83310ba00, color 0x24c83315ba00, skip
  1696, skip 407, skip 1608, skip 503, color 0x22958a030d281, skip 1704, color 0x54aad001e3d82], branch [skip 7,
  skip 7, skip 7, skip 119, color 0x5ce452b183c82, color 0x294c528983d82, skip 264, color 0x63558a048e501, color
  0x3e2ad41183d82, skip 936, color 0x382ad031c4d82, color 0x11ab0e058a501, color 0x14558e030a501, skip 383, skip
  479, skip 387, skip 1568, skip 483, skip 399, skip 1696, skip 407, skip 1608, skip 503, color 0x50d3c64298203,
  skip 1704, color 0x10d3c64298203], skip 7, skip 7, skip 7, skip 119, branch [skip 264, color 0x24530e048a501,
  skip 381, color 0xbc42e5498203, color 0x3dccc28985482, color 0x45d30e058a501, skip 383, skip 479, skip 387,
  skip 1568, skip 483, skip 1853, skip 399, skip 1753, skip 1696, color 0x50058a4b0d601, skip 407, skip 1608,
  skip 503, skip 1704, skip 1885], branch [skip 264, color 0x522b0a048e501, color 0x1b0c832952480, skip 936,
  color 0x2a2b0a058bd01, color 0x422b0a058cd01, skip 479, skip 387, skip 1568, skip 483, color 0x30cc8330d3a00,
  skip 399, skip 495, skip 1696, color 0x4a2d8a030cd01, skip 407, skip 503, skip 1704, color 0x53aad409dc802],
  skip 264, branch [color 0x5030e1c8a501, skip 936, color 0x56530a048bd01, color 0x562b0a018e501, color
  0x16530a048e501, skip 383, skip 387, skip 1568, skip 483, color 0x354a03310ba00, skip 399, skip 495, skip 1696,
  color 0x4e558a030e501, skip 407, skip 1608, color 0x26530a048e281, color 0x502ad461a3802], branch [skip 383,
  skip 479, skip 387, skip 652, skip 483, skip 749, skip 399, color 0x28030e1d8a501, skip 651, skip 651, skip
  407, skip 668, skip 503, skip 765, skip 651], skip 936, branch [skip 383, skip 479, skip 1568, skip 483, color
  0x20d3c62498283, skip 399, color 0x1de30a050ba81, skip 1696, color 0xc18a331a9404, skip 1608, skip 503, color
  0x1cc83295ba00, skip 1704], branch [skip 383, skip 479, skip 387, skip 483, color 0x30cc83290ba00, skip 399,
  color 0xbaad43184d82, skip 1696, color 0x4baad40984d82, skip 407, skip 503, color 0x5baad489e4002, skip 1704],
  branch [skip 383, skip 479, skip 387, skip 1568, skip 1357, skip 399, skip 495, skip 1696, color
  0x4c558e030a501, skip 407, skip 1608, color 0x24530e050a281, skip 1704], branch [skip 383, skip 479, skip 387,
  skip 1568, skip 483, skip 399, skip 495, skip 1696, color 0x5a43ae5498203, skip 407, skip 1608, skip 503, skip
  1704], skip 383, skip 479, skip 387, skip 1568, skip 483, branch [skip 399, skip 1477, skip 407, skip 1608,
  skip 503, skip 1485], skip 399, branch [skip 407, skip 495, skip 495, skip 495, skip 495], skip 1696, branch
  [skip 407, skip 1340, skip 503, skip 1501, skip 1411], skip 407, skip 1608, skip 503, branch [], skip 1704,
  branch []], skip 111, branch [skip 256, branch [skip 373, color 0x32458a9485201, color 0x1a458e030d201, skip 7,
  skip 7, skip 7, skip 7, skip 7, color 0x2243562c80a01, skip 264, color 0x243089c85201, skip 936, color
  0x5a430abc85201, color 0x3b63d28986482, color 0x4243555480a01, color 0x13c3222480d01, skip 383, skip 383, skip
  387, skip 1568, skip 483, skip 1845, skip 399, skip 1600, skip 1877, skip 407, skip 1608, skip 503, skip 1745,
  skip 1704, color 0x50639abcb5002], skip 373, branch [skip 7, skip 7, skip 7, skip 7, skip 7, color
  0x25458e1302a01, skip 264, color 0x6345d51480a01, color 0x5a14db2943c80, skip 936, color 0x2d43561180a01, color
  0x43458d1506201, color 0x5d42561300a01, skip 383, skip 383, skip 479, skip 1568, skip 483, skip 1845, skip
  1600, skip 495, skip 1696, skip 407, skip 1608, skip 503, skip 1745, skip 1704, color 0x15b386029c203], branch
  [skip 7, skip 7, skip 7, skip 7, skip 7, color 0x25430e018ca01, skip 264, color 0x6043555180a01, color
  0x545889b06201, skip 936, color 0x5d430e018ba01, color 0x41c58e030d201, color 0x11c20e030d201, skip 383, skip
  383, skip 479, skip 387, skip 483, skip 1666, skip 399, skip 495, skip 1696, skip 407, skip 1608, skip 503,
  skip 1745, skip 1704, color 0x51cad4b483d82], branch [skip 7, skip 7, skip 7, skip 7, skip 7, color
  0x24658e2b04a01, skip 264, color 0x6465d55300a01, color 0x465889b05201, skip 936, color 0x38e4d2b186482, color
  0x38e4d2b186482, color 0x1465a22300d01, skip 383, skip 383, skip 479, skip 387, skip 1568, skip 1349, skip 399,
  skip 1600, skip 1696, skip 407, skip 1608, skip 503, skip 1745, skip 1704, color 0x50b4d281e3c82], skip 7, skip
  7, skip 7, skip 7, skip 7, branch [skip 264, color 0x6243555480a01, color 0x1b14db2942480, skip 936, color
  0x3ab4d28986482, color 0x2430d558ca01, skip 383, skip 479, skip 387, skip 1568, skip 483, skip 1845, skip 399,
  skip 1600, skip 495, skip 1696, skip 1877, skip 407, skip 503, skip 1704, color 0x52b4d28983c82], skip 264,
  branch [color 0x543089c85201, skip 936, color 0x5e430d5483a01, color 0x3b04e289a5482, color 0x1243555480a01,
  skip 383, skip 383, skip 387, skip 1568, skip 483, skip 1845, skip 399, skip 1600, skip 495, skip 1696, skip
  1877, skip 407, skip 1608, skip 1745, color 0x60c3555480a01], branch [skip 383, skip 383, skip 479, skip 387,
  skip 652, skip 483, skip 749, skip 399, skip 1600, skip 495, skip 651, skip 651, skip 407, skip 668, skip 503,
  skip 765, skip 651], skip 936, branch [skip 383, skip 383, skip 479, skip 1568, skip 483, skip 1845, skip 399,
  skip 1600, skip 495, skip 1696, skip 1877, skip 1608, skip 503, skip 1745, skip 1704], branch [skip 383, skip
  383, skip 479, skip 387, skip 483, skip 1674, skip 399, skip 1600, skip 495, skip 1696, skip 1877, skip 407,
  skip 503, skip 1745, skip 1704], branch [skip 383, skip 383, skip 479, skip 387, skip 1568, skip 1357, skip
  399, skip 1600, skip 495, skip 1696, skip 1877, skip 407, skip 1608, skip 1745, skip 1704], branch [skip 383,
  skip 383, skip 479, skip 387, skip 1568, skip 483, skip 399, skip 1600, skip 495, skip 1696, skip 1877, skip
  407, skip 1608, skip 503, skip 1704], skip 383, skip 383, skip 479, skip 387, skip 1568, skip 483, skip 1845,
  skip 399, skip 1600, skip 495, skip 1696, skip 1877, skip 407, skip 1608, skip 503, skip 1745, skip 1704,
  branch []], branch [skip 256, branch [color 0x18d483315a480, skip 928, color 0x53e48a830a501, skip 7, skip 7,
  skip 7, skip 7, skip 7, skip 7, skip 264, color 0x3e30e1c8a501, skip 936, color 0x5be30a848a501, color
  0x39b0a298cd01, color 0x43e30e048a501, color 0x13e30e048a501, skip 383, skip 387, skip 1568, skip 483, color
  0x13e30e048a281, skip 399, color 0x4be58a030cd01, skip 407, skip 1608, skip 503, color 0x23e30e048a281, skip
  1704, color 0x502bd2b9b4802], branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 259, color
  0x525483315a480, skip 259, color 0x3812d53184d82, color 0x31b0a598cd01, color 0x2a54833102480, color
  0x19348328d2480, skip 383, skip 479, skip 387, skip 644, skip 483, skip 741, skip 399, skip 495, skip 643, skip
  407, skip 1608, skip 503, color 0x25658a030ca81, skip 643, skip 643], skip 928, branch [skip 7, skip 7, skip 7,
  skip 7, skip 7, skip 7, skip 264, color 0x55648e030a501, color 0x5a34832953c80, skip 936, color
  0x2d1b0a018cd01, color 0x45658e030a501, color 0x15658e030a501, skip 383, skip 479, skip 1568, skip 483, skip
  1666, skip 495, skip 1696, skip 407, skip 1608, skip 503, color 0x25658e030a281, skip 1704, color
  0x5012d4b183d82], branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 264, color 0x54648e030a501,
  color 0x4658e1b0a501, skip 936, color 0x3892d4b186582, color 0x41b0a298cd01, color 0x14658e030a501, skip 383,
  skip 479, skip 387, skip 1568, skip 1349, skip 399, skip 1696, skip 407, skip 1608, skip 503, color
  0x24658a030ca81, skip 1704, color 0x5092d4b1e3802], skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 264,
  branch [color 0x5630e1c8a501, skip 936, color 0x5d630e048a501, color 0x561b0a018cd01, color 0x12630e048a501,
  skip 383, skip 387, skip 1568, skip 483, color 0x15630e048a281, skip 399, skip 495, skip 1696, color
  0x4d658a030cd01, skip 407, skip 1608, color 0x26630d048a281, color 0x65630e048a501], branch [skip 383, skip
  479, skip 387, skip 652, skip 483, skip 749, skip 399, skip 495, skip 651, skip 651, skip 407, skip 668, skip
  503, skip 765, skip 651], skip 936, branch [skip 383, skip 479, skip 1568, skip 483, skip 1674, skip 399, skip
  495, skip 1696, color 0x4de30a050be01, skip 1608, skip 503, color 0x1b4832953a00, skip 1704], branch [skip 383,
  skip 479, skip 387, skip 483, skip 1674, skip 399, skip 495, skip 1696, color 0x4b92d48986582, skip 407, skip
  503, color 0x4031a13b2c184, skip 1704], branch [skip 383, skip 479, skip 387, skip 1568, skip 1357, skip 399,
  skip 495, skip 1696, color 0x4c658a030cd01, skip 407, skip 1608, color 0x24630d050a281, skip 1704], branch
  [skip 383, skip 479, skip 387, skip 1568, skip 483, skip 399, skip 495, skip 1696, color 0x49658a030cd01, skip
  407, skip 1608, skip 503, skip 1704], skip 383, skip 479, skip 387, skip 1568, skip 483, branch [skip 399, skip
  495, skip 1349, skip 407, skip 1608, skip 503, skip 1357], skip 399, skip 495, skip 1696, branch [skip 407,
  skip 1340, skip 503, skip 1501, skip 1411], skip 407, skip 1608, skip 503, branch [], skip 1704, branch []],
  skip 256, branch [branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 259, color
  0x182bd4bc86582, skip 260, color 0x33b0e5c8a501, color 0x133b0e5c8a501, skip 383, skip 383, skip 387, skip 644,
  skip 483, skip 741, skip 399, skip 660, skip 757, skip 407, skip 1608, skip 503, color 0x5e02d4d1e3802, skip
  643, skip 643], skip 928, branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, color
  0x53b0a948a501, skip 936, color 0x2d3b0a918a501, color 0x53b0a948a501, color 0x5d3b0a948a501, skip 383, skip
  383, skip 1568, skip 483, skip 1349, skip 1600, color 0x1abd8a130d281, skip 407, skip 1608, skip 503, color
  0x22bd8a130d281, skip 1704, color 0x502bd4b986582], branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7,
  skip 7, skip 7, skip 268, skip 936, color 0x5d3b0a818a501, color 0x41bb0e048a501, color 0x11bb0e048a501, skip
  383, skip 383, skip 387, skip 483, skip 1349, skip 399, color 0x20c83315ba00, skip 407, skip 1608, skip 503,
  color 0x21bd8a030d281, skip 1704, skip 2188], branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7,
  skip 7, color 0x33d8e1c8a501, skip 936, color 0x1bac54b483d82, color 0x43a199b29404, color 0x238c52b183d82,
  skip 383, skip 383, skip 387, skip 1568, skip 483, skip 399, skip 1600, skip 407, skip 1608, skip 503, color
  0x20d3c21218283, skip 1704, color 0x538452b1e3802], skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7,
  skip 7, branch [skip 383, skip 383, skip 387, skip 652, skip 483, skip 749, skip 399, skip 1600, color
  0x283b0e1c8a501, skip 651, skip 407, skip 668, skip 503, skip 765, skip 651], skip 936, branch [skip 383, skip
  383, skip 1568, skip 483, skip 1349, skip 399, skip 1600, color 0x1dcb0e3d0a281, color 0x58a3c61298203, skip
  1608, skip 503, color 0x2803d2bcd9802, skip 1704], branch [skip 383, skip 383, skip 387, skip 483, skip 1349,
  skip 399, skip 1600, color 0x2bb3d28986582, skip 2180, skip 407, skip 503, color 0x2b83d289de002, skip 1704],
  branch [skip 383, skip 383, skip 387, skip 1568, skip 1349, skip 399, skip 1600, color 0x183b0d548a281, color
  0x483d8d530a601, skip 407, skip 1608, color 0x203b0d548a281, skip 1704], branch [skip 383, skip 383, skip 387,
  skip 1568, skip 483, skip 399, skip 1600, color 0xbac54b183d82, color 0x1263c25298583, skip 407, skip 1608,
  skip 503, skip 1704], skip 383, skip 383, skip 387, skip 1568, skip 483, skip 1349, skip 399, skip 1600, branch
  [skip 407, skip 1306, skip 503, skip 1489, skip 1493], branch [skip 407, skip 1340, skip 503, skip 1501, skip
  1411], skip 407, skip 1608, skip 503, branch [], skip 1704, branch []], branch [skip 7, skip 7, skip 7, skip 7,
  skip 7, skip 7, skip 7, skip 7, skip 7, skip 259, branch [skip 383, skip 383, skip 479, skip 644, skip 483,
  skip 741, skip 399, skip 660, skip 495, skip 757, skip 643, skip 1340, skip 503, color 0x20d58a5b0ba81, skip
  643], branch [skip 383, skip 383, skip 479, skip 387, skip 483, skip 741, skip 260, skip 260, skip 495, skip
  757, skip 260, skip 260, skip 260, color 0x20b356598a281, skip 260], branch [skip 383, skip 383, skip 479, skip
  387, skip 644, skip 741, skip 399, skip 660, skip 495, skip 757, skip 643, skip 407, skip 1608, skip 1501, skip
  643], branch [skip 383, skip 383, skip 479, skip 387, skip 644, skip 483, skip 399, skip 660, skip 495, skip
  757, skip 643, skip 407, skip 1608, skip 503, skip 643], skip 383, skip 383, skip 479, skip 387, skip 644, skip
  483, skip 741, skip 399, skip 660, skip 495, skip 757, skip 643, skip 407, skip 1608, skip 503, branch [], skip
  643, skip 643], skip 928, branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip
  7, skip 7, branch [skip 383, skip 383, skip 479, skip 483, skip 1349, skip 1600, skip 495, color
  0x1acb0a118d281, skip 1696, skip 407, skip 503, color 0x22b58a118d281, skip 1704], branch [skip 383, skip 383,
  skip 479, skip 1568, skip 1349, skip 1600, skip 495, color 0x184b0d150a281, skip 1696, skip 407, skip 1608,
  color 0x20530e158a281, skip 1704], branch [skip 383, skip 383, skip 479, skip 1568, skip 483, skip 1600, skip
  495, color 0x1dca0e130d281, skip 1696, skip 407, skip 1608, skip 503, skip 1704], skip 383, skip 383, skip 479,
  skip 1568, skip 483, skip 1349, skip 1600, skip 495, branch [skip 407, skip 1306, skip 503, skip 1489, skip
  1493], skip 1696, skip 407, skip 1608, skip 503, branch [], skip 1704, branch []], branch [skip 7, skip 7, skip
  7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, branch [skip 383, skip 383, skip
  479, skip 387, skip 1357, skip 399, skip 495, color 0x2a483315ba00, skip 1696, skip 407, skip 1608, color
  0x241b0d050a281, skip 1704], branch [skip 383, skip 383, skip 479, skip 387, skip 483, skip 399, skip 495,
  color 0x1a48328dba00, skip 1696, skip 407, skip 1608, skip 503, skip 1704], skip 383, skip 383, skip 479, skip
  387, skip 483, skip 1666, skip 399, skip 495, branch [skip 407, skip 1306, skip 503, skip 1489, skip 1493],
  skip 1696, skip 407, skip 1608, skip 503, branch [], skip 1704, branch []], branch [skip 7, skip 7, skip 7,
  skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, branch [skip 383, skip 383,
  skip 479, skip 387, skip 1568, skip 399, skip 1600, color 0x2b8c52b183d82, skip 1696, skip 407, skip 1608, skip
  503, skip 1704], skip 383, skip 383, skip 479, skip 387, skip 1568, skip 1349, skip 399, skip 1600, branch
  [skip 407, skip 1306, skip 503, skip 1489, skip 1493], skip 1696, skip 407, skip 1608, skip 503, branch [],
  skip 1704, branch []], branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7,
  skip 7, skip 7, skip 7, skip 7, skip 383, skip 383, skip 479, skip 387, skip 1568, skip 483, skip 399, skip
  1600, skip 495, skip 1696, skip 407, skip 1608, skip 503, branch [], skip 1704, branch []], skip 7, skip 7,
  skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip
  383, skip 383, skip 479, skip 387, skip 1568, skip 483, branch [skip 399, skip 1349, skip 495, skip 1349, skip
  7, skip 7, skip 7, skip 7], skip 399, skip 1600, skip 495, branch [skip 7, skip 7, skip 7, skip 1489, skip
  1493], skip 1696, branch [skip 7, skip 7, skip 7, skip 7, skip 7], skip 7, skip 7, skip 7, skip 7, skip 7, skip
  7]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
private def cert148_200 := need_of_pair_third (148,200) tree148_200 (by
  rw [thirdPool_eq]
  decide +kernel)

private def tree148_580 (α : Type) (skip color : Nat → α) (branch : List α → α) : α :=
  branch [skip 256, skip 800, skip 111, skip 262, branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 111, skip
  111, skip 111, skip 808, branch [skip 268, skip 808, color 0x2d54661480a01, skip 111, skip 383, skip 111, skip
  383, skip 383, skip 1353, skip 1188, skip 483, skip 1845, skip 111, skip 111, skip 1696, skip 111, skip 111,
  skip 111, skip 1704], branch [skip 268, skip 808, color 0x2a54561180a01, color 0x4254561580a01, skip 383, skip
  383, skip 383, skip 383, skip 479, skip 1188, skip 483, skip 1845, skip 1204, skip 495, skip 1696, skip 407,
  skip 1608, skip 503, skip 1704], skip 268, skip 808, branch [skip 383, skip 383, skip 383, skip 383, skip 479,
  skip 1666, skip 483, skip 1674, skip 1204, skip 495, skip 1696, skip 407, skip 503, skip 1745, skip 1704],
  branch [skip 383, skip 383, skip 383, skip 383, skip 479, skip 1666, skip 1188, skip 1357, skip 1204, skip 495,
  skip 1696, skip 407, skip 1608, skip 1373, skip 1704], branch [skip 383, skip 383, skip 383, skip 383, skip
  479, skip 1666, skip 1188, skip 483, skip 1204, skip 495, skip 1696, skip 407, skip 1608, skip 503, skip 1704],
  skip 383, skip 383, skip 383, skip 383, skip 479, skip 1666, skip 1188, skip 483, skip 1845, skip 1204, skip
  495, skip 1696, skip 407, skip 1608, skip 503, skip 1745, skip 1704, skip 1704], branch [skip 7, skip 7, skip
  7, skip 7, skip 7, skip 111, skip 111, skip 111, skip 808, skip 111, branch [skip 268, skip 808, color
  0x3e4818185d482, skip 111, skip 383, skip 111, skip 383, skip 383, skip 479, skip 387, skip 483, skip 1666,
  skip 111, skip 111, skip 1696, skip 111, skip 111, skip 111, skip 1704], skip 268, skip 808, branch [skip 383,
  skip 383, skip 383, skip 383, skip 479, skip 1666, skip 483, skip 1666, skip 399, skip 495, skip 1696, skip
  1212, skip 503, skip 1745, skip 1704], branch [skip 383, skip 383, skip 383, skip 383, skip 479, skip 1666,
  skip 387, skip 1357, skip 399, skip 495, skip 1696, skip 407, skip 1608, skip 1373, skip 1704], branch [skip
  383, skip 383, skip 383, skip 383, skip 479, skip 1666, skip 387, skip 483, skip 399, skip 495, skip 1696, skip
  407, skip 1608, skip 503, skip 1704], skip 383, skip 383, skip 383, skip 383, skip 479, skip 1666, skip 387,
  skip 483, skip 1666, skip 399, skip 495, skip 1696, skip 407, skip 1608, skip 503, skip 1745, skip 1704, skip
  1704], skip 981, skip 7, skip 7, skip 7, skip 7, skip 7, skip 111, skip 111, skip 111, skip 111, skip 111, skip
  111, branch [skip 383, skip 111, skip 383, skip 383, skip 479, skip 1666, skip 387, skip 270, skip 483, skip
  382, skip 111, skip 111, skip 111, skip 270, skip 270, skip 111, skip 111, skip 111, skip 111, skip 111], skip
  808, branch [skip 383, skip 383, skip 383, skip 383, skip 479, skip 1666, skip 1196, skip 483, skip 1845, skip
  399, skip 1600, skip 495, skip 1696, skip 1696, skip 1212, skip 503, skip 1745, skip 1704], branch [skip 383,
  skip 383, skip 383, skip 383, skip 479, skip 1666, skip 387, skip 483, skip 1674, skip 399, skip 1600, skip
  495, skip 1696, skip 1696, skip 407, skip 503, skip 1745, skip 1704], skip 111, skip 111, skip 383, skip 111,
  skip 383, skip 383, skip 479, skip 1666, skip 387, skip 1568, skip 483, skip 1845, skip 111, skip 111, skip
  111, skip 1696, skip 1877, skip 111, skip 111, skip 111, skip 111, skip 111, branch []]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
private def cert148_580 := need_of_pair_third (148,580) tree148_580 (by
  rw [thirdPool_eq]
  decide +kernel)

private def tree148_592 (α : Type) (skip color : Nat → α) (branch : List α → α) : α :=
  branch [skip 256, skip 800, branch [skip 260, skip 800, branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7,
  skip 7, skip 264, skip 800, color 0x253e0a848a501, skip 268, skip 800, skip 800, skip 800, color
  0x153e0a848a501, skip 383, skip 383, skip 383, skip 479, skip 387, skip 483, color 0x293e0a848a501, skip 407,
  skip 407, skip 503, skip 503, skip 800, skip 800], skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip
  264, skip 808, branch [skip 270, skip 808, color 0x1e4ad03834d82, skip 808, color 0x423e0e048a501, skip 383,
  skip 383, skip 383, skip 387, skip 1568, skip 483, skip 1357, skip 399, skip 2180, skip 407, skip 407, skip
  503, skip 2190], skip 808, skip 808, branch [skip 383, skip 383, skip 383, skip 479, skip 1196, skip 483, color
  0x219c2138ab184, skip 399, skip 1696, skip 407, skip 503, skip 503, skip 1704], skip 808, branch [skip 383,
  skip 383, skip 383, skip 479, skip 387, skip 1568, skip 1357, skip 399, skip 2180, skip 407, skip 407, skip
  503, skip 1704], branch [skip 383, skip 383, skip 383, skip 479, skip 387, skip 1568, skip 483, skip 399, skip
  2180, skip 407, skip 407, skip 503, skip 1704], skip 383, skip 383, skip 383, skip 479, skip 387, skip 1568,
  skip 483, branch [skip 399, skip 407, skip 407, skip 491, skip 1357], skip 399, skip 2180, skip 407, skip 407,
  skip 503, skip 503, skip 1704, branch []], skip 800, skip 800, branch [skip 7, skip 7, skip 7, skip 7, skip 7,
  skip 7, skip 7, skip 264, skip 800, branch [skip 268, skip 800, skip 800, color 0x12560e048a501, skip 383, skip
  383, skip 383, skip 1353, skip 387, skip 483, skip 483, skip 495, skip 800, skip 407, skip 407, skip 503, skip
  800], branch [skip 268, skip 800, skip 800, color 0x42560e058a501, skip 383, skip 383, skip 383, skip 479, skip
  387, skip 483, skip 483, skip 495, skip 1696, skip 407, skip 407, skip 503, skip 1704], skip 268, skip 800,
  skip 800, skip 800, branch [skip 383, skip 383, skip 383, skip 479, skip 1353, skip 387, skip 483, skip 495,
  skip 800, skip 407, skip 407, skip 503, skip 800], skip 383, skip 383, skip 383, skip 479, skip 1666, skip 387,
  skip 483, skip 483, skip 495, skip 800, skip 407, skip 407, skip 503, skip 503, skip 800, skip 800], branch
  [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 264, skip 808, branch [skip 268, skip 808, skip
  808, skip 808, color 0x12460e048a501, skip 383, skip 383, skip 383, skip 479, skip 387, skip 387, skip 483,
  skip 399, skip 1696, skip 407, skip 407, skip 503, skip 2188], branch [skip 268, skip 808, color
  0x3e0954b186582, skip 808, skip 383, skip 383, skip 383, skip 479, skip 387, skip 387, skip 483, skip 399, skip
  1696, skip 407, skip 407, skip 503, skip 2188], skip 268, skip 808, branch [skip 383, skip 383, skip 383, skip
  479, skip 479, skip 387, skip 483, skip 399, skip 1696, skip 407, skip 503, skip 503, skip 1704], skip 808,
  branch [skip 383, skip 383, skip 383, skip 479, skip 479, skip 387, skip 387, skip 399, skip 1696, skip 407,
  skip 407, skip 503, skip 1704], skip 383, skip 383, skip 383, skip 479, skip 479, skip 387, skip 387, skip 483,
  skip 399, skip 1696, skip 407, skip 407, skip 503, skip 503, skip 1704, skip 2188], skip 7, skip 7, skip 7,
  skip 7, skip 7, skip 7, skip 7, skip 264, skip 808, branch [skip 268, skip 808, skip 808, skip 808, branch
  [skip 383, skip 383, skip 383, skip 479, skip 387, skip 1568, skip 483, skip 399, skip 495, skip 1696, skip
  2180, skip 407, skip 407], skip 383, skip 383, skip 383, skip 479, skip 387, skip 1568, skip 483, branch [skip
  399, skip 483, skip 483, skip 407, skip 407], skip 399, skip 495, skip 1696, branch [skip 407, skip 407, skip
  503], skip 407, skip 407, skip 503, skip 2188], branch [skip 270, skip 808, skip 808, skip 808, branch [skip
  383, skip 383, skip 383, skip 479, skip 387, skip 387, skip 483, skip 399, skip 495, skip 1696, skip 2180, skip
  407, skip 407], skip 383, skip 383, skip 383, skip 479, skip 387, skip 1568, skip 483, skip 1357, skip 399,
  skip 495, skip 1696, skip 2182, skip 407, skip 407, skip 503, skip 2190], skip 808, skip 808, branch [skip 383,
  skip 383, skip 383, skip 479, skip 1666, skip 387, skip 483, skip 483, skip 399, skip 495, skip 1696, skip
  1696, skip 407, skip 503, skip 503, skip 808], skip 808, branch [skip 383, skip 383, skip 383, skip 479, skip
  479, skip 387, skip 387, skip 483, skip 399, skip 495, skip 1696, skip 2180, skip 407, skip 407, skip 503, skip
  1704], branch [skip 383, skip 383, skip 383, skip 479, skip 479, skip 387, skip 387, skip 483, skip 399, skip
  495, skip 1696, skip 2182, skip 407, skip 407, skip 503, skip 1704], skip 383, skip 383, skip 383, skip 479,
  skip 1666, skip 387, skip 1568, skip 483, branch [skip 399, skip 483, skip 483, skip 407, skip 407, skip 483,
  skip 483], skip 399, skip 495, skip 1696, branch [skip 407, skip 407, skip 503, skip 503, skip 1411], skip 407,
  skip 407, skip 503, skip 503, skip 1704, branch []]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
private def cert148_592 := need_of_pair_third (148,592) tree148_592 (by
  rw [thirdPool_eq]
  decide +kernel)

private def tree148_672 (α : Type) (skip color : Nat → α) (branch : List α → α) : α :=
  branch [skip 260, skip 800, skip 800, skip 800, branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7,
  skip 7, skip 7, skip 7, branch [skip 268, skip 800, skip 800, skip 800, color 0x433e664a0d01, skip 383, skip
  383, skip 383, skip 383, skip 387, skip 1568, skip 483, skip 399, skip 1600, skip 407, skip 1608, skip 503,
  skip 1706], skip 268, skip 800, skip 800, skip 800, skip 800, skip 383, skip 383, skip 383, skip 383, skip 479,
  skip 387, skip 800, skip 483, skip 399, skip 800, skip 407, skip 800, skip 503, skip 1369, skip 800, skip 800],
  skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, branch [skip 268, skip 800,
  skip 800, skip 800, branch [skip 383, skip 383, skip 383, skip 383, skip 387, skip 395, skip 491, skip 399,
  skip 399, skip 495, skip 800, skip 407, skip 800], skip 383, skip 383, skip 383, skip 383, skip 387, skip 1568,
  skip 483, skip 1349, skip 399, skip 399, skip 495, skip 1696, skip 407, skip 1608, skip 503, skip 1706], skip
  268, skip 800, skip 800, skip 800, skip 800, branch [skip 383, skip 383, skip 383, skip 383, skip 479, skip
  387, skip 800, skip 483, skip 399, skip 800, skip 495, skip 800, skip 407, skip 800, skip 503, skip 800], skip
  383, skip 383, skip 383, skip 383, skip 479, skip 387, skip 800, skip 483, skip 1349, skip 399, skip 800, skip
  495, skip 800, skip 407, skip 800, skip 503, skip 1369, skip 800, skip 800]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
private def cert148_672 := need_of_pair_third (148,672) tree148_672 (by
  rw [thirdPool_eq]
  decide +kernel)

private def tree176_200 (α : Type) (skip color : Nat → α) (branch : List α → α) : α :=
  branch [skip 3, skip 3, skip 3, skip 3, skip 95, skip 95, branch [skip 15, skip 15, skip 15, skip 15, skip 95,
  skip 95, branch [skip 255, color 0x5314b9118a501, skip 95, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip
  255, skip 255, skip 255, color 0x5d9b3a390cd01, skip 95, skip 383, skip 95, skip 383, skip 383, skip 95, skip
  95, skip 383, skip 383, skip 383, skip 95, skip 95, skip 383, skip 383], branch [skip 259, color
  0x541326118ca01, skip 95, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 267, skip 1023, color
  0x5c1326398ca01, skip 95, skip 383, skip 95, skip 383, skip 383, skip 95, skip 95, skip 1791, skip 391, skip
  391, skip 95, skip 95, skip 1791, skip 1791], branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7,
  skip 7, skip 259, color 0x38142cd481d82, skip 95, skip 383, skip 95, skip 383, skip 383, skip 95, skip 95, skip
  383, skip 383, skip 383, skip 95, skip 95, skip 383, skip 383], branch [skip 7, skip 7, skip 7, skip 7, skip 7,
  skip 7, skip 7, skip 7, skip 7, color 0x28142c9c83d82, skip 95, skip 383, skip 95, skip 383, skip 383, skip 95,
  skip 95, skip 383, skip 391, skip 391, skip 95, skip 95, skip 391, skip 1795], branch [skip 7, skip 7, skip 7,
  skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, color 0x51352118cd01, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383], skip 95, skip 7, skip 7, skip
  7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 383, skip 95, skip 383, skip
  383, skip 95, skip 95, skip 383, skip 383, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7], skip 15, skip 15,
  skip 15, skip 15, skip 95, skip 95, branch [branch [skip 255, color 0x5164ba0309501, skip 95, skip 7, skip 7,
  skip 7, skip 7, skip 7, skip 7, skip 255, skip 255, skip 255, color 0x5de316048a501, color 0x382a428984d82,
  skip 95, skip 95, skip 383, skip 383, skip 95, skip 95, skip 383, skip 95, skip 383, skip 383, skip 383, skip
  95, skip 95, skip 383, skip 383], branch [skip 259, color 0x3465a60489201, skip 95, skip 7, skip 7, skip 7,
  skip 7, skip 7, skip 7, skip 263, skip 267, skip 1023, color 0x5c6326048ba01, color 0x382bca8984582, skip 95,
  skip 95, skip 383, skip 383, skip 95, skip 95, skip 383, skip 95, skip 1791, skip 391, skip 391, skip 95, skip
  95, skip 1791, skip 1791], branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 259, skip 259, skip
  259, color 0x5b6326048bd01, color 0x31b26598cd01, skip 95, skip 95, skip 383, skip 383, skip 95, skip 95, skip
  383, skip 95, skip 383, skip 383, skip 383, skip 95, skip 95, skip 383, skip 383], branch [skip 7, skip 7, skip
  7, skip 7, skip 7, skip 7, skip 263, skip 1027, skip 267, color 0x3d65a6030ca01, color 0x3a92cc0985582, skip
  95, skip 95, skip 383, skip 383, skip 95, skip 95, skip 383, skip 95, skip 383, skip 391, skip 391, skip 95,
  skip 95, skip 1795, skip 1795], branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, color 0x1564a60309501,
  color 0x4565ca0309501, color 0x565ce130a501, color 0x4d65ca0309501, color 0x2d1b4a0189501, color
  0x4565ca0309501, color 0x1565ca0309501, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383], skip 95, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, branch [skip
  263, color 0x59e316048a501, color 0x11b62618cd01, skip 95, skip 95, skip 383, skip 383, skip 95, skip 95, skip
  383, skip 95, skip 383, skip 383, skip 383, skip 383, skip 95, skip 95, skip 383], branch [skip 267, color
  0x5c6326048bd01, color 0x41b4e618a501, skip 95, skip 95, skip 383, skip 383, skip 95, skip 95, skip 383, skip
  95, skip 383, skip 383, skip 383, skip 383, skip 95, skip 95, skip 1799], branch [skip 383, skip 383, skip 95,
  skip 95, skip 383, skip 95, skip 383, skip 383, skip 383, skip 383, skip 95, skip 95, skip 383], branch [skip
  383, skip 383, skip 95, skip 95, skip 383, skip 95, skip 383, skip 383, skip 383, skip 383, skip 95, skip 95,
  skip 383], branch [skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383], branch [skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383], skip 95, skip 95, skip 383, skip 383, skip 95, skip 95, skip 383, skip 95, skip
  383, skip 383, skip 383, skip 383, skip 95, skip 95, skip 383, skip 383], branch [skip 255, branch [skip 7,
  skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 255, skip 255, skip 255, color 0x2d5b39118a501, color
  0x55b39148a501, color 0x5d593e130a501, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383], branch [skip 7, skip 7, skip 7, skip 7, skip 7,
  skip 7, skip 7, skip 255, skip 255, skip 255, color 0x5d5b12018bd01, color 0x455b16018a501, color
  0x155b16018a501, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383], skip 95, skip 95, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7,
  skip 255, skip 255, skip 255, branch [skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383], skip 95, skip 95,
  skip 383, skip 383, skip 383, skip 95, skip 95, skip 383, skip 383, skip 95, skip 95, skip 383, skip 383, skip
  383, skip 95, skip 95, skip 383, skip 383], branch [skip 259, branch [skip 7, skip 7, skip 7, skip 7, skip 7,
  skip 7, skip 7, skip 7, skip 267, skip 1023, color 0x2b45a6118d201, color 0x345a6148d201, color
  0x5b423e148d201, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 391, skip 391, skip
  391, skip 391, skip 1791, skip 1791], branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7,
  skip 267, skip 1023, color 0x59c326048ba01, color 0x41c326048d201, color 0x11c326048d201, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 391, skip 391, skip 391, skip 391, skip 1791, skip
  1791], skip 95, skip 95, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 267, skip 1023,
  branch [skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 1791, skip 391,
  skip 391, skip 391, skip 391], branch [skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 1791, skip 391, skip 391, skip 391, skip 391], skip 95, skip 95, skip 383, skip 383, skip 383,
  skip 95, skip 95, skip 383, skip 383, skip 95, skip 95, skip 1791, skip 391, skip 391, skip 95, skip 95, skip
  1791, skip 1791], branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 259,
  branch [skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383], skip 95, skip 95, skip 383, skip 383, skip 383,
  skip 95, skip 95, skip 383, skip 383, skip 95, skip 95, skip 383, skip 383, skip 383, skip 95, skip 95, skip
  383, skip 383], branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, branch
  [skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 391, skip 391,
  skip 391, skip 391], branch [skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 391, skip 391, skip 391, skip 391], skip 95, skip 95, skip 383, skip 383, skip 383, skip 95,
  skip 95, skip 383, skip 383, skip 95, skip 95, skip 383, skip 391, skip 391, skip 95, skip 95, skip 391, skip
  1795], branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, branch
  [skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383],
  branch [skip 383, skip 383, skip 103, skip 383, skip 383, skip 383, skip 383, skip 103, skip 103, skip 103,
  skip 103], branch [skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383], skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383], branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip
  7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 103, branch [skip 383, skip 383, skip 103, skip 383, skip 383,
  skip 383, skip 383, skip 103, skip 103, skip 103, skip 103], skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383], skip 95, skip 95,
  skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7,
  skip 7, skip 383, skip 383, skip 383, skip 95, skip 95, skip 383, skip 383, skip 95, skip 95, skip 383, skip
  383, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
private def cert176_200 := need_of_pair_third (176,200) tree176_200 (by
  rw [thirdPool_eq]
  decide +kernel)

private def tree176_336 (α : Type) (skip color : Nat → α) (branch : List α → α) : α :=
  branch [skip 15, skip 15, skip 15, skip 15, skip 111, skip 111, branch [branch [skip 255, color
  0x45e139148a501, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 255, color 0x3e5921148e501, color
  0x265939118a501, skip 255, skip 255, color 0x5de139148a501, color 0x5e139148a501, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383], branch
  [skip 259, color 0x59e154b0c3d82, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 263, color
  0x532c2c1cb3d82, color 0x452126118ca01, skip 267, skip 1023, color 0x3820ca8a98203, color 0x46125150ca01, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 1791, skip 391, skip 391, skip 391, skip 391, skip
  1791, skip 1791], branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 259, skip 259, color
  0x63592090cbd01, color 0x23594e118a501, skip 259, color 0x5b612090cbd01, color 0x3595090ca501, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip
  383], branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 263, skip 1027, color 0x19a92cb4c3d82, color
  0x652126118ca01, skip 267, color 0x3da0ca8a98203, color 0x56125158ca01, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 391, skip 391, skip 391, skip 391, skip 1795, skip 1795], branch [skip 7,
  skip 7, skip 7, skip 7, skip 7, skip 7, color 0x14309bda9404, color 0x40e154b1c3d82, color 0x64314a130bd01,
  color 0x246162118cd01, color 0x38e14491b3d82, color 0x4ad8ca201ad83, color 0x5c6122948bd01, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383], skip 7, skip 7, skip
  7, skip 7, skip 7, skip 7, branch [skip 263, color 0x5e6121148bd01, color 0x66151148a501, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383],
  branch [skip 267, color 0x5c6162148bd01, color 0x46152158cd01, skip 383, skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 1799], branch [color
  0x5e162148bd01, color 0x3de162148bd01, color 0x5e152148bd01, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383], branch [color 0x211e098ca501, color
  0x4a6162118cd01, color 0x5a614a118bd01, color 0x26152118cd01, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383], branch [skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383], branch [skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383], branch [skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383], skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383], branch [skip 255, branch [skip 7, skip 7, skip 7,
  skip 7, skip 7, skip 7, skip 7, skip 255, skip 255, color 0x255939118a501, skip 255, skip 255, color
  0x55939148a501, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383], branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 255,
  color 0x64593a3b0cd01, skip 351, skip 255, skip 255, color 0x383944d0e1d82, skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383], skip 7, skip 7,
  skip 7, skip 7, skip 7, skip 7, skip 7, skip 255, branch [skip 255, skip 255, color 0x55cbe390a501, skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383], branch [skip 255, skip 255, color 0x1e03c4ba05582, color 0x2385c4d083d82, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383], skip
  255, skip 255, branch [skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383], skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip
  383, skip 383], branch [skip 259, branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip
  1023, color 0x25413e118ca01, skip 267, skip 1023, color 0x54126158ca01, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 391, skip 391, skip 391, skip 391, skip 1791, skip 1791], branch [skip 7,
  skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, color 0x64213a3b0cd01, skip 1119, skip 267, skip 1023,
  color 0x181954b8e4582, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 391, skip
  391, skip 391, skip 391, skip 1791, skip 1791], skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7,
  branch [skip 267, skip 1023, color 0x641253d0ca01, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 1791, skip 391, skip 391, skip 391, skip 1791], branch [skip 267, skip 1023, color
  0x3e05d49c84582, color 0x2413d518ca01, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 1791, skip 391, skip 391, skip 391, skip 1791], skip 267, skip 1023, branch [skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 1791, skip 391, skip 391, skip 391, skip 391],
  branch [skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 1791, skip 391,
  skip 391, skip 391, skip 391], skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 1791, skip 391, skip 391, skip 391, skip 391, skip 1791, skip 1791], branch [branch [skip 7,
  skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, color 0x23513a118cd01, skip 259, skip 259,
  color 0x5d13a130cd01, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383], branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip
  7, skip 7, color 0x23b13e118ca01, skip 267, skip 1027, color 0x3b125150ca01, skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 391, skip 391, skip 391, skip 391, skip 391, skip 1795], branch [skip
  7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, color 0x24313a118cd01, color 0x4513a130cd01,
  color 0x4c513a130cd01, color 0x1454babb0a501, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383], skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7,
  skip 7, branch [color 0x1d13e148a501, color 0x4a513a118cd01, color 0x1251ba3d8cd01, color 0x2513a118cd01, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383],
  branch [skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383], skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383],
  branch [branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 259, color
  0x183144bc85582, skip 357, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383], branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7,
  skip 7, skip 7, skip 7, skip 267, color 0x3831449c85582, skip 1125, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 391, skip 391, skip 391, skip 391, skip 391, skip 1795], branch [skip 7,
  skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, color 0x5193890ca501, color
  0x4d193a158cd01, color 0x5193e148a501, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383], branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip
  7, skip 7, skip 7, skip 379, skip 1147, color 0x38b944b185582, skip 383, skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383], skip 7, skip 7, skip 7, skip 7, skip 7, skip
  7, skip 7, skip 7, skip 7, skip 7, branch [skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383], branch [skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383],
  branch [skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383], skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383], branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip
  7, skip 7, skip 7, skip 7, skip 259, branch [skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383], skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383], branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7,
  skip 7, skip 7, skip 7, skip 7, branch [skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 391, skip 391, skip 391, skip 391], branch [skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 391, skip 391, skip 391, skip 391], skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 391, skip 391, skip 391,
  skip 391, skip 391, skip 1795], branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7,
  skip 7, skip 7, skip 7, skip 7, branch [skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383], skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383], branch [skip 7, skip 7, skip 7, skip 7,
  skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383],
  skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7,
  skip 7, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
private def cert176_336 := need_of_pair_third (176,336) tree176_336 (by
  rw [thirdPool_eq]
  decide +kernel)

end E19InsideZeroBalanced

open E19InsideZeroBalanced

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2.H2 := by
  intro x hx
  rw [bucket2_eq] at hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cert52_76
  · exact cert52_648
  · exact cert52_2184
  · exact cert84_140
  · exact cert140_176
  · exact cert140_548
  · exact cert140_560
  · exact cert140_580
  · exact cert140_672
  · exact cert146_322
  · exact cert148_200
  · exact cert148_580
  · exact cert148_592
  · exact cert148_672
  · exact cert176_200
  · exact cert176_336
