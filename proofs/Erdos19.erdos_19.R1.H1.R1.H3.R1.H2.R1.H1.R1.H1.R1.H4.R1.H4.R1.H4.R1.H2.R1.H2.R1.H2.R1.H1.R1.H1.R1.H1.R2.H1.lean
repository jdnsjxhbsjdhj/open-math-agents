import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2

/-! Check the finite inside-star colorings. -/

open OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2

namespace E19InsideZeroBalanced

private def part52_140_0 (α : Type) (skip color : Nat → α) (branch : List α → α) : α :=
  branch [branch [color 0x5943b2b0ba480, color 0x4943b2b0ba480, color 0x61430a00b4d01, color 0x8b9ab313a480,
  color 0x10c3b2b1ba480, skip 32, skip 32, skip 32, skip 32, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip
  7, skip 7, skip 7, color 0x48c3cb313aa00, color 0x20cbb4343a900, color 0x58bacb313a180, color 0xbacb313c200,
  skip 32, skip 32, skip 32, color 0x60c3b2b13a480, skip 32, color 0x48c3ab313a180, color 0x38c3cb315aa00, skip
  32, skip 32, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7], skip 768, branch [color 0x2a40d031c3d82, color
  0x320829029c203, color 0x64c30e0132501, color 0x220ba91298203, color 0x2a3852b184582, skip 799, skip 799, skip
  799, skip 799, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, color 0x25c4b2b0cb900,
  color 0x5dacbb30ca180, color 0x5acb430cba00, skip 799, skip 799, color 0x620ba92298583, color 0x5c4bab8b2100,
  color 0x4dc4bab8b2180, color 0xa28d031c3d82, skip 799, skip 799, skip 7, skip 7, skip 7, skip 7, skip 7, skip
  7], skip 32, branch [color 0x2b98d45233d82, color 0x58852b8099203, color 0x5340e1130a501, color
  0x5310e20309d01, color 0xa98d43263d82, color 0x3298d4525bc82, color 0x383a90a9d203, color 0x3298d40a13d82,
  color 0x54136264b0d01, color 0x6298d43203d82, color 0x2943ab313a480, color 0x38852ba099583, color
  0x3b8d290a98203, color 0x6652c91930085, color 0x852bb099203, color 0x3a98d4b243d82, color 0x4943cb313aa00,
  color 0x5b53b2d43a100, color 0x493ab4313a180, color 0x143cb313aa00, color 0x5943cad13a300, color
  0x6143cad13a300, color 0x143b2b13a180, color 0x3143cb30baa00, color 0x60852ba099583, color 0x18ad392098583,
  color 0x3943cad132180, color 0x4939b4313a280, color 0x5e0d2ba298103, color 0x2383ac8a99583, color
  0x430bb2d43a100, color 0x4143b2b13a180, color 0x2b28d451db802, color 0x413a4b313c280, color 0x4143caa93a300],
  skip 768, branch [color 0x3e236114b0d01, skip 32, skip 32, color 0x5320e10309d01, color 0x4340e1130a501, skip
  7, skip 7, color 0x32a8d40993d82, color 0x56236114b0d01, color 0x62a8d43183d82, skip 40, skip 40, color
  0x388d292298583, color 0x4382512b09b84, color 0x6234115b0d01, color 0x3dc0d2b1c3d82, color 0x1643b2b154a00,
  color 0x5e2cbb314a180, color 0x62cb4314ba00, color 0x42c1d04309384, color 0x1e40e1150a301, color
  0x643b2b14a180, color 0x3644bb30caa00, color 0x5640e20509301, color 0x3e43b2b14a180, color 0x3e41bb314a280,
  color 0x4b40e1130a501, color 0x208b92c298583, color 0x460bab344a100, color 0x4643b2b14a180, color
  0xe23611520a81, color 0x4624b4314ba80, color 0x4344baa94a300], skip 768, branch [skip 32, skip 32, skip 32,
  skip 32, color 0xa0ba91298203, skip 7, skip 7, skip 7, skip 7, color 0x522bc11098203, skip 32, skip 32, skip
  32, skip 32, skip 32, color 0x220ba91298203, color 0x4cc1b0b15aa00, skip 768, color 0xa9cb315ba00, skip 32,
  skip 32, skip 32, color 0x34c1bb310aa00, color 0x1bc0e1148a501, skip 32, color 0xab8b431e5582, skip 32, color
  0x2ab8d40261b02, skip 32, color 0x40c3b2b15a180, color 0x2ab0d401e3d82, skip 32, skip 32], branch [skip 32,
  skip 32, skip 32, skip 32, color 0xab8d2b184582, skip 7, skip 7, skip 7, skip 7, skip 7, skip 40, skip 40, skip
  40, skip 40, color 0x22b8d2b184582, color 0x3ab8d2b184582, color 0x4943cb31daa00, skip 768, color
  0x612bcb345a180, color 0x4ab852b184582, skip 768, color 0x3143cab05a180, color 0x3141bb30daa00, color
  0x42c0d2b183d82, skip 768, color 0x2ba8d43183d82, color 0x5c0ba91298203, color 0x1ab8d2b184582, skip 768, color
  0x2828d4b1bc002, color 0x2828d431db802, color 0x4123cb31dc280, color 0x4143caa9da300], skip 32, skip 32, skip
  32, skip 32, skip 32, branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7,
  skip 7, color 0x944bb30caa00, skip 768, color 0x4942bb30da180, color 0x142cb30dba00, skip 32, skip 32, skip 32,
  color 0x608ba92298583, skip 32, color 0x3943b2b0da180, skip 32, color 0x220ba90a98583, skip 32, color
  0x4143b2b0da180, color 0x508bc12498283, skip 32, skip 32], skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip
  7, skip 7, skip 7, skip 7, skip 7, skip 7, branch [color 0x5a2cb4314b980, color 0x6344b2b14ba00, color
  0x343b2b14a180, color 0x493cc3c32a00, color 0x3a43b0b14a980, color 0x3ca9cb315ba00, color 0x34c3cb395aa00, skip
  7, skip 7, skip 7, skip 7], skip 768, branch [skip 32, skip 32, color 0x34c2bb30da180, color 0x2cc3ae3932180,
  skip 32, color 0x928b431bd582, skip 32, skip 7, skip 7, skip 7, skip 7], branch [skip 32, skip 32, color
  0x35c2c9b103a00, color 0x6042cb315ba00, skip 768, color 0x282bcc3932180, color 0x2043cb315a280, skip 7, skip 7,
  skip 7, skip 7], skip 32, skip 32, skip 32, branch [color 0x6343cb30daa00, skip 32, color 0x3b43b2b10a180, skip
  32, skip 7, skip 7, skip 7, skip 7], branch [color 0x460bcabc32100, color 0x4643cab932180, color
  0x9c3091532281, skip 799, skip 799], skip 32, branch [skip 7, skip 7, color 0x1bc3b1b15aa00, color
  0x42abcc3932180, color 0x33c3caa932180], branch [skip 7, skip 7, skip 7, skip 40, color 0x4343cb395aa00], skip
  32, skip 32, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7]

private def part52_140_1 (α : Type) (skip color : Nat → α) (branch : List α → α) : α :=
  branch [branch [color 0x460bab313a480, color 0x4c0bab313a480, color 0x1643b2b13a480, color 0x4e13ab343a480,
  color 0x613ab343a480, color 0x439b2b15a480, color 0xc61b2b13a480, color 0x243d32b15a480, color 0x50c0e11309d01,
  color 0x5303a92098503, color 0x160bab343a480, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7,
  skip 7, color 0x1b0394a0c0283, color 0x3b03a92098503, color 0x5cbabb345a100, color 0x4ce2b4313a180, color
  0x5083aca298103, color 0xb03a92298503, color 0x340bcb313aa00, color 0x6282c12098503, color 0x5040e20509b01,
  color 0x5083a92298583, color 0x3e13cb345aa00, color 0x4cb9bc3932280, color 0x5883a92298503, skip 7, skip 7,
  skip 7, skip 7, skip 7, skip 7], branch [color 0x4031e20138d01, color 0x2ca0ac3403d82, color 0x63b082010cd01,
  color 0x3bb086010a501, skip 225, skip 225, skip 225, color 0x50133a01b0d01, skip 225, skip 7, skip 7, skip 7,
  skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, color 0x4c0d4b315ba00, color 0x243d4b30d3900, color
  0x5c0acb353a100, skip 225, skip 225, color 0x630bc3343a100, skip 225, color 0x640d4b315a380, color
  0x43d3c38b2100, color 0x4c0bb4313a180, skip 225, skip 225, skip 225, skip 7, skip 7, skip 7, skip 7, skip 7,
  skip 7], branch [color 0x4a28545403d82, color 0x228d03043982, color 0x2c2012b483d82, color 0x42012e1098203,
  color 0x22012e1098203, color 0x248bb4313a480, color 0x4203ae009c203, color 0x53158a01be501, color
  0x4203ae2098583, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, color 0x25bcbb30cc100,
  color 0x5d8acb343a100, color 0x658acb313a180, color 0x35bcbb30ca100, color 0x58bcb313a180, color
  0x658cb4314a380, color 0x5bcbc38b2100, color 0x4d8bb4313a180, color 0x4d93cb30bc200, color 0x2d89b4314a380,
  color 0xde2513b09c04, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7], branch [color 0x44b0e20109d01, color
  0x428d43213982, color 0x19358911bcd01, color 0x51b98a0134d01, color 0x24812e1098203, color 0x260bb4313a480,
  color 0x35b2010489c04, color 0x54930a11b6501, color 0x636219380dc04, skip 7, skip 7, skip 7, skip 7, skip 7,
  skip 7, skip 7, skip 7, skip 7, color 0x4e0bcb313c200, color 0x4e3abb30d2100, color 0x4e0ab3b152180, color
  0x1403aca098583, color 0x30bcb313a180, color 0x19340911bcd01, color 0x60bcb343a100, color 0x3e0bcb3152180,
  color 0x3e13cb30d4200, color 0x2e09cb3152380, color 0x529c891930285, skip 7, skip 7, skip 7, skip 7, skip 7,
  skip 7], branch [color 0x6541830538a01, color 0x2ca0d43483d82, color 0x4ba8b45204d82, color 0x3541be0530a01,
  color 0x5141e20338d01, color 0xca8d45203d82, color 0x216254c309b84, color 0xa4a514b29b84, color
  0x1ca8d45203d82, color 0x2c80d28a13d82, color 0x6298d40a03d82, color 0x1431e204b8d01, color 0x5d430a00b6181,
  color 0x4c31e205b8d01, color 0x1ca8545203d82, color 0x3ca8d40a06582, color 0x4431e205b8d01, color
  0x1431e205b8d01, color 0x1d43620530a81, color 0x2d3cb343a100, color 0x2babc5432100, color 0x4ae2b4313a180,
  color 0x4ca8545203b02, color 0x54353201b8e01, color 0x6541c20530d81, color 0x328bcb313c200, color
  0x2c28d4d203b02, color 0x4480d2d23c582, color 0x393b4343aa00, color 0x339bc3932280, color 0x4c28d4d203d82,
  color 0x1ca8d45203b02, color 0x1541e20538b01, color 0xd41e20530d81, color 0xd41e20530a81, color
  0x433a4c5133a80, color 0x321c89055b285], branch [color 0x2439830560a01, color 0x638d2b24b982, color
  0x2143c3313a480, color 0x3431e11500a01, color 0x51b50601b8a01, color 0x828d4324b982, skip 7, color
  0x2b00d41a5bc82, color 0x2b00928a4b982, color 0x1461e36500a01, color 0x1461d35480a01, color 0x4318e1885201,
  color 0x29a8d43203c82, color 0x3b28541a06482, color 0x3b48d28a04182, color 0x4431e55580a01, color
  0x431e22138d01, color 0x493c4b3143a00, color 0x15c3cb313c200, color 0x19a8d43203c82, color 0x4942c3313a180,
  color 0x51a8543203c82, color 0x21a8d43503c82, color 0x143c3313a180, color 0x35944b30c3a00, color
  0x4c31e11500a01, color 0x5431860538a01, color 0x4943c3313a180, color 0x4d92cb31c2380, color 0x1828d4324bd82,
  color 0x2b28d41a03c82, color 0x29a8d40a03c82, color 0x4143cb313a180, color 0x413c4b315ba00, color
  0xc61e36038a01, color 0x51a8d43203c82], branch [color 0x3aa0d43184d82, color 0x2e38d43203d82, color
  0x2493b4343a480, color 0x3631e11538a01, color 0x51b58a01b9501, color 0xe28d43203d82, skip 7, skip 7, color
  0x2da0928c83d82, color 0x2a98d40a03d82, color 0x51e36114b0d01, color 0x1b58910bd181, color 0x4e31e115b8d01,
  color 0x1aa0543483d82, color 0x3aa0d48c84582, color 0x631e115b8d01, color 0x3aa0d43403d82, color
  0x4e3cbb3452100, color 0x4e3abb344a100, color 0x663abb314a180, color 0x52a0543483d82, color 0x363cbb344a100,
  color 0x3493cc303a180, color 0x3493cb30bc200, color 0x63cbb344a100, color 0x3e3cb4314a180, color
  0x4b92b431ca380, color 0x5e03c2a098603, color 0x1aa0d43483d82, color 0x463cbb344a100, color 0x463cbb314a180,
  color 0xe31e11520a81, color 0x9e3611030d01, color 0x433cbc294a300], branch [color 0x4ba8943204d82, color
  0x2053b4313a480, color 0x3630be050ca01, color 0x4928543203d82, color 0xa80d2b213d82, skip 7, skip 7, skip 7,
  color 0x5298928a03d82, color 0x2a80d43213d82, color 0x61b0a18b4d01, color 0x4e30ba058cd01, color
  0x1a80d2b213d82, color 0x3a80d28a14582, color 0x46318a05bcd01, color 0x16318e05a4d01, color 0x4813cb343d200,
  color 0x483abb3452100, color 0x483abb3152180, color 0x4a80d2b213d82, color 0x61b0b2018cd01, color
  0x3013cc303a180, color 0x3013cb30bc200, color 0x4280d2b213d82, color 0x3813cb3452180, color 0x4812cb31d2380,
  color 0x4e318a053ce01, color 0x1a80d28213d82, color 0x4083ae2098583, color 0x4013cb143a180, color
  0xe318e0524a81, color 0x2a80d28213d82, color 0x5280d28213d82], branch [color 0x1839bc5132480, color
  0x5238bb030d201, color 0x5138e1030a501, color 0x4538e3030a501, color 0x3538e3010a501, skip 7, skip 7, skip 7,
  skip 7, color 0x15398e04b2501, color 0x539e098b2501, color 0x4d30be038a501, color 0x1a9852ba04582, color
  0x3a98d28a04582, color 0x45398e05b2501, color 0x13a18e05b2501, color 0x4839cb315ba00, color 0x5839bb3452100,
  color 0x5862cb313a180, color 0x1403ac9098203, color 0x3039bb345a100, color 0xc61281041a03, color
  0x3009cb315ba00, color 0x1c012c9098203, color 0x54012e1098203, color 0x4b9b4315ba00, color 0x4d38e3030a501,
  color 0x24012c9098583, color 0x4039bb345a100, color 0x2a80d401bcd82, color 0xba18e0532281, color
  0x5c012e1098203, color 0x4039bc295a300], branch [color 0x18e1b4313a480, color 0x5a012e1098203, color
  0x4201429098203, color 0x53b0e20489d01, color 0xa012e1298203, skip 7, skip 7, skip 7, skip 7, skip 7, color
  0x389e21cb0d01, color 0x2ab8e43a05582, color 0x1ab8643a05582, color 0x3ab8e40a05582, color 0x22bd64b884582,
  color 0x22012e1098203, color 0x4cb9b0b15ba00, color 0x20e3cb31bc100, color 0x58e2cb31ba100, color
  0x1203ac9098203, color 0x30e3cb31ba100, color 0xe3cb313a180, color 0x34b9b4310ba00, color 0x63e1b0b15a380,
  color 0xe3cb31ba100, color 0x38e1cb315ba00, color 0x5a012e1098203, color 0x1a80d40263d82, color
  0x44e3b409ba100, color 0x40e3cb313a180, color 0x2a80d40263d82, color 0x2b8d46203d82, color 0x40e1cc293a300],
  branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, color 0x2a3d3c5132480, color 0x2a383c5132480, color
  0x2b62513809c04, color 0x5862ba098503, color 0x1a0bb4293a480, color 0x5d83c4a098283, color 0x2253cc543b100,
  color 0x4a3abc5432100, color 0x4a62b4313a180, color 0x4828545203d82, color 0x5b062ba098503, color
  0xd862ba298503, color 0x348bcb313c200, color 0x6283aca098503, color 0x2ca8d45203d82, color 0x4600d2d23c582,
  color 0x3c93cc545b200, color 0x29b9bc3932480, color 0x42383d5132480, color 0x45862ba098503, color
  0x45862bb098203, color 0x458643a098283, color 0x423abc5132480, color 0xd098a5b3d601], branch [skip 7, skip 7,
  skip 7, skip 7, skip 7, skip 7, skip 7, color 0x2828ac1a03d82, color 0x2928d40a03982, color 0x331e555b8a01,
  color 0x1331e225b8d01, color 0x1da82c80c5a03, color 0x223d4b3453900, color 0x4a3abb345a100, color
  0x2a63cb313a180, color 0x1403ac809c203, color 0x323d3b345a100, color 0x323d3c3102180, color 0x2583c62098283,
  color 0x4331e11538a01, color 0x23d3c3c32100, color 0x4a3d3c3932180, color 0x39154b345ba00, color
  0x35812e1098203, color 0x2928ac1a03d82, color 0x423d3b345a100, color 0x423d3b315a180, color 0xb31e22538a81,
  color 0x5d83ae4098203, color 0x423d3c295a300], branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7,
  skip 7, color 0x2b30e11589d01, color 0x331e115b8d01, color 0x3c03c2a098583, color 0x5a3cb4314ba00, color
  0x3a83c62098283, color 0x5a3acb345b900, color 0x4a3ab4315b980, color 0x53353111b8e01, color 0xa83ae2418583,
  color 0x320bcb313c200, color 0x1c063aa098583, color 0x5403c2a098583, color 0x6213cc3c5b200, color
  0x1cbb611030d01, color 0x4283aca098583, color 0x2828d40c83a02, color 0x4283ae3098203, color 0xb31e11520a81,
  color 0xb31e11038d01, color 0x1283ae4098203], branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7,
  skip 7, skip 7, color 0x4530e20589d01, color 0x1530e20589d01, color 0x1d346201b8a81, color 0x1d30b2018ca81,
  color 0x23acb345b900, color 0x623acb315b980, color 0x65346201b8d01, color 0xb03ae2298583, color
  0x320bcb313c200, color 0x1d30e20189501, color 0x5303ae2098583, color 0x213cc3c5b200, color 0x1d38e20309d01,
  color 0x4530e2018bd01, color 0xd30e2018b501, color 0x2c80d4823c582, color 0xd356201b8a81, color
  0x5b03ae4098203, color 0x1303ae4098203], branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip
  7, skip 7, skip 7, color 0x1c948b1502285, color 0x3962503b09184, color 0x661a313b09c04, color 0x3c9c891d30285,
  color 0x2961d5bb09404, color 0x1403aca098583, color 0x6361d1380dc04, color 0x308bcb303c200, color
  0x5282c4a098583, color 0xe62193b0dc04, color 0x2900d2b20bd82, color 0xe62513b09c04, color 0x1880d28263d82,
  color 0x2928d40c83a02, color 0x2880e4023d582, color 0x2900d2820bd82, color 0xa8d46103d82, color
  0x5080d28263d82], branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip
  7, color 0xa13cb30bc200, color 0x210bcb343d100, color 0x590acb343a100, color 0x2963cb30ba180, color
  0x4828d03243d82, color 0x310bcb343a100, color 0x310bcc303a180, color 0x2c28d43203d82, color 0x10bcb343a100,
  color 0x390bcb345a180, color 0x490acb31da380, color 0x2203ac8a98583, color 0x410bcb343a100, color
  0x410bcb343a180, color 0x4083c62498283, color 0xb61e26010d01, color 0x4313cc28ba300], skip 7, skip 7, skip 7,
  skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, branch [color 0x4a3ab4344b900, skip
  479, color 0x633cb4344a100, color 0x23cbb314c180, color 0x23cbc3c4b100, color 0x3a3cb0b14b980, color
  0x2cb9cb315ba00, color 0x5e03c4a098283, skip 7, skip 7, skip 7, skip 7], branch [skip 1632, color
  0x14843ca098283, color 0x1383c62098283, color 0x1cb0e1150b281, color 0x5383c62098283, color 0x4a3acb31d3900,
  color 0x5b83c62098283, skip 7, skip 7, skip 7, skip 7], branch [skip 1567, color 0x1cbab43402100, color
  0x358acb343a100, color 0x64babc3c32100, color 0x2cbab9bc32100, color 0x15bacb315ba00, color 0x34babc3c32100,
  skip 7, skip 7, skip 7, skip 7], branch [color 0x5ae3cb313a180, color 0x64e2b1b43a100, skip 577, color
  0x62e3cb313a180, color 0x2e3cb313a180, color 0x3ce2b3b15a180, color 0x34babc3932180, skip 7, skip 7, skip 7,
  skip 7], branch [color 0x54b1b20538e01, color 0x5103aca098583, color 0x3593cc3c5b200, color 0x2db9bc395a300,
  skip 7, skip 7, skip 7, skip 7], branch [color 0x1e343111b8d01, color 0x5083ae2298583, color 0x3113cc3c5b200,
  color 0x4b3abc39b2100, skip 7, skip 7, skip 7, skip 7], branch [color 0x6103c2a098583, color 0x1883ae2298583,
  color 0x3b13cc305a180, color 0x4b3abc3102180, skip 7, skip 7, skip 7, skip 7], branch [color 0x630bcc395b200,
  color 0x30bcb343a100, color 0x4b0bb4313a180, color 0x2b09cb313c200, skip 7, skip 7, skip 7, skip 7], branch
  [color 0x2c28d48c83a02, color 0x2c00d4823e582, color 0xc31e11520a81, color 0xc31e11038d01, color
  0x1603c2a098583], branch [skip 7, color 0x2c80d484bc202, color 0x2530e2050b281, color 0x5983ae4098203, color
  0x1183ae4098203], branch [skip 7, skip 7, color 0x2c00d2823c582, color 0x42babc3932180, color 0x3c00d2823c582],
  branch [skip 7, skip 7, skip 7, color 0x9e1e26030a81, color 0x3393cc2c5b200], branch [skip 7, skip 7, skip 7,
  skip 7, color 0x44b9bc295a300], branch [skip 7, skip 7, skip 7, skip 7, skip 7], skip 7, skip 7, skip 7, skip
  7, skip 7, skip 7]

private def part52_140_2 (α : Type) (skip color : Nat → α) (branch : List α → α) : α :=
  branch [branch [skip 772, color 0x5e4bb2b0d2480, color 0x1653ab313a480, color 0x1653b2b142480, color
  0x664bb2b152480, color 0x5459b2b152480, color 0xe59b2b152480, color 0x265bb2b152480, color 0x625bb2b154480,
  color 0x4e5bb2b052480, color 0x165bb2b0d2480, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7,
  skip 7, color 0x4e5bcb3152a00, color 0x4cdabb3152180, color 0x365bb2b152480, color 0x4e53b2b102180, color
  0x365bcb30d2a00, color 0x665bb2b152480, color 0x3e03b2b4d2100, color 0x3cdbb2b152180, color 0xe2892b183d82,
  color 0x3cd9bb3152280, color 0x4e5bcab952300, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7], branch [color
  0x5083ab313a480, color 0x5953c330ba480, color 0x2e18943403d82, color 0x50b9b3b152480, color 0x8d9bb3152480,
  color 0x20dbd3313a480, color 0x424bc2a298503, color 0x531b0a0094d01, color 0x5043ae2298503, skip 7, skip 7,
  skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, color 0x48d3cb313c200, color 0x48dabb3152180, color
  0x1243aca298503, color 0x3653cb30ba100, color 0xd3cb313a180, color 0x624bc2a298503, color 0xd3cb34ba100, color
  0x38dbcb3152180, color 0x38dbcb3154200, color 0x28b9cb3152380, color 0x5a43ae2298503, skip 7, skip 7, skip 7,
  skip 7, skip 7, skip 7], branch [color 0x2ac0945183c82, color 0x2c0d2b193c82, color 0x2a40943183c82, color
  0x2b892d184482, color 0x21c92e12c0203, color 0x245d3b30d2480, color 0x424bc2a298583, color 0x500b3a0194d01,
  color 0x120cb1bb29404, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, color
  0xc54bb30cc200, color 0x4c52bb30da180, color 0x1243aca298583, color 0x6353cb30c2100, skip 2116, color
  0x624bc2a298583, color 0x3c03cb30d2100, color 0x3c53cb310a180, color 0xac092b183c82, color 0x62412e1298303,
  color 0x533e291cd8085, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7], branch [color 0x4a2812d183d82, color
  0x2a18143403d82, color 0x228d03013c82, color 0x22892d183d82, color 0x22412e1298203, color 0x24d3b530da480,
  color 0x42402e029d203, color 0x548de30192501, color 0x4243ae2298583, skip 7, skip 7, skip 7, skip 7, skip 7,
  skip 7, skip 7, skip 7, skip 7, color 0x5dd2bb30ca180, color 0x35d4bb30ca100, color 0x5d4bb30ca180, color
  0x624bc2a298583, color 0x4d84bb30ca100, color 0x4dd4bb310a180, color 0xa2812b183d82, color 0x32412e1298203,
  color 0xa0e313b29c04, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7], branch [skip 784, color 0x1ac513a2c8583,
  color 0x3a8b2d194582, color 0x3540bb050ca01, color 0x5040e3130a501, color 0xca892d183d82, color
  0x14a892b183d82, color 0x45230a0534981, color 0x5ac8945183c82, color 0x320a314b29b84, color 0x1540e3050a181,
  color 0x34a892d183d82, color 0x2d03ab3152480, color 0x4c09ba05b4d01, color 0x3ca812d184582, color
  0x40b6259b4d01, color 0x4409e205b4d01, color 0x14218a05b4d01, color 0x4d03cb3152a00, color 0x4d03b2b152180,
  color 0x5a83cd515a300, color 0x6283cd515a300, color 0x355b82b052180, color 0x3503cb30d2a00, color
  0x2c2894d183b02, color 0x3d03b2b152180, color 0x353cd3932a00, color 0x3d01bb3152280, color 0x4d418a0534e01,
  color 0x1ca892d183b02, color 0xc30e2050cb01, color 0x4503b2b152180, color 0xd418b0524a81, color
  0x2ae0d45193802, color 0x4503caa952300], branch [color 0x5028e2b193d82, color 0x1298ac3483982, color
  0x5609e3133a501, color 0x560b6201b4d01, color 0x828d2b193d82, skip 7, color 0x5828c2b193c82, color
  0x1828d2b193d82, color 0x5298943203d82, color 0x2ae0943183d82, color 0x60b60dd32181, color 0x2a98943483d82,
  color 0x1a98143483d82, color 0x3a98948c84582, color 0x229d143083d82, color 0x3a98943403d82, color
  0x4953cb313c200, color 0x5952cb313a180, color 0x5953cd513a300, color 0x6153cd513a300, color 0x3153cd303a180,
  color 0x3153cb30bc200, color 0x429894b483d82, color 0x5630e2050cb01, color 0x395bcb3152180, color
  0x2939cb3152380, color 0x5298943483d82, color 0x1a98d43493802, color 0x2a98d40c93802, color 0x4153cb313a180,
  color 0x5a98d43493802, color 0x2ae0d43193802, color 0x4153cd293a300], branch [color 0x32892d183c82, color
  0x628d2b193c82, color 0x215bc33152480, color 0x5309e31304a01, color 0x531883030ca01, color 0x928d2b183c82, skip
  7, skip 7, color 0xb402e029d203, color 0x21543b3142580, color 0x6409d35486201, color 0x409e09d04a01, color
  0x2828c2b193c82, color 0x3828d01814482, color 0x3b28928984482, color 0x4409d35584a01, color 0x409a32594d01,
  color 0x495bcb3154200, color 0x4952bb3142180, color 0x5028d03013c82, color 0x2028d2b193c82, color
  0x153cb3142180, color 0x315bcb30d4200, color 0x5409e31504a01, color 0x51b083050ca01, color 0x3953cb3142180,
  color 0x4028d2b193c82, color 0x1928d2b503c82, color 0x1b28d28193c82, color 0x43382e029d203, color
  0x415bcb3152180, color 0x415bcb3154200, color 0x9e30e6034a01, color 0x5328d28193c82], branch [color
  0x3a892b184582, color 0x3a8d2b194582, color 0x264bb5315a480, color 0x318dbe1534a01, color 0x518b6201b1501,
  color 0xe2892b183d82, skip 7, skip 7, skip 7, color 0x618b611532181, color 0x51e30e14b2501, color
  0x18b609532181, color 0x4e09ba15b4d01, color 0x1828d2b013d82, color 0x64231398ac04, color 0x609e215b4d01, color
  0x3da892b183d82, color 0x4cdabb3152180, color 0x4828d2b013d82, color 0x618db211e4d01, color 0x654bb314a180,
  color 0x3654bb30cc200, color 0x49b0e20509301, color 0x4e5cbb3152180, color 0x1e0b621034d01, color
  0x5e4bc2a298603, color 0x1b28d28193d82, color 0x9b0e2150cb01, color 0x4654bb314a180, color 0x9a30a1534a81,
  color 0x9e30e1032501, color 0x2d8489052a305], branch [color 0x182892d203d82, color 0x3a892d183d82, color
  0x5598e3030a501, color 0x82892d183d82, color 0x102892b183d82, skip 7, skip 7, skip 7, skip 7, color
  0x202892d183d82, color 0x382892d183d82, color 0x282892b984582, color 0x182892ba04582, color 0x3828928984582,
  color 0x202892b984582, color 0x382892d183d82, color 0x4d59cb3153a00, color 0x4d5abb3152180, color
  0x59d3cc515a300, color 0x355bcb31d2100, color 0x355bcc3102180, color 0x3559cb30d3a00, color 0x2828945183d82,
  color 0x3d03cb31d2100, color 0x38dbb43152180, color 0x82892b183d82, color 0x5e412b9098203, color
  0x1ba8d2d193802, color 0x455bcb31d2100, color 0x455bcb3152180, color 0x5ba8d2d193802, color 0x2be0d2d193802,
  color 0x4559bc2952300], branch [color 0x18d9bb3152480, color 0x5a412e1298203, color 0x53c8e2930a501, color
  0x53cb0e01b2501, color 0x102892b1c3d82, skip 7, skip 7, skip 7, skip 7, skip 7, color 0x3c98e18b2501, color
  0x2828d2b994582, color 0x1ab8d03814582, color 0x3828d28994582, color 0x2028d2b994582, color 0x22412e1298203,
  color 0x4cd9b0b153a00, color 0x1243ac9298203, color 0x30dbcb31d2100, color 0xdbcb3152180, color
  0x34d9bb30d4200, color 0x52412c9298203, color 0x3883cb31d2100, color 0x828d2b193d82, color 0x5a412e1298203,
  color 0x1ab8e40195582, color 0x40dbcb31d2100, color 0x40dbcb3152180, color 0x2ab8e40195582, color
  0x2860d2e193802, color 0x5028d2b994002], branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, color
  0x2a5d3b3152480, color 0x2a583b3152480, color 0x10a34b9a9404, color 0x2a53b53102480, color 0x1a53b528da480,
  color 0x4cdbcb3154200, color 0x4a5abb3152180, color 0x5a53cd515a300, color 0x6253cd515a300, color
  0x25bcb3152180, color 0x34dbcb30d4200, color 0x6253b5315a480, color 0x3a03cb34d2100, color 0x3a5bcb3152180,
  color 0x65ad43a498283, color 0x29d9bb3152480, color 0x42583b3152480, color 0x425bcb34d2100, color
  0x425bcb3152180, color 0x45ad43a498283, color 0x5dc52bc298203, color 0x4253cd295a300], branch [skip 7, skip 7,
  skip 7, skip 7, skip 7, skip 7, skip 7, color 0x2828941c83d82, color 0x3aa8928984582, color 0x309bd55b4a01,
  color 0x1320ba258cd01, color 0x5dc02c829d203, color 0x4a5abb3152180, color 0x14482c829c203, color
  0x500a313b29c04, color 0x25d3b3152180, color 0x25abc62498283, color 0x4309be1534a01, color 0x3a03cb355a100,
  color 0x4a5d3b3152180, color 0xaa892b183d82, color 0x35c12e1298203, color 0x2928d41c93802, color
  0x45b82e029d203, color 0x425d3b3152180, color 0xb20ba2534a81, color 0x2960ac0193d82, color 0x2928d28193d82],
  branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, color 0x2998e3130a501, color
  0x309e215b4d01, color 0x3c4bc2a298583, color 0x5a54bb314c200, color 0x625acb3153980, color 0x6198b6130a501,
  color 0x5a53cb3104180, color 0x325bcb30d4200, color 0x3a03cb35d4100, color 0x3a5bcb3154180, color
  0x625bcb3154200, color 0x1d0b621034d01, color 0x42cbaca418583, color 0xb30e2150ab01, color 0x425bcb3154180,
  color 0xb218a1534a81, color 0x5ac3ae4498203, color 0x12c3ae4498203], branch [skip 7, skip 7, skip 7, skip 7,
  skip 7, skip 7, skip 7, skip 7, skip 7, color 0x4518e3030a501, color 0x151b0e05a4d01, color 0x4a03cb3154200,
  color 0x5a02cb3153980, color 0x1d18e3030a501, color 0x203cb3154180, color 0x3203cb30d4200, color
  0x1c98e20309501, color 0x3a03cb3154180, color 0x25bcb3154200, color 0x63412e1298203, color 0x4518e2030bd01,
  color 0xd30e2018cb01, color 0x4203cb3154180, color 0xd1d0b0324a81, color 0x2960d28193d82, color
  0x5128d28193d82], branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, color
  0x2984a91532085, color 0x3e0a313b2c184, color 0x390a31bb29404, color 0x1443aca298583, color 0x510a31bb29404,
  color 0x30dbcb3054200, color 0x52cbc4a01ad83, color 0x5330e2050cb01, color 0x928d2b183d82, color
  0x9521e3b09404, color 0x18a8d28193d82, color 0xb30aa2d0cb01, color 0x28a8d40193d82, color 0x4e0a31132c184,
  color 0x28e0d2e193802, color 0x50a8d28193d82], branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7,
  skip 7, skip 7, skip 7, skip 7, color 0x954bb30cc200, color 0x495abb30d2180, color 0x492812b183d82, color
  0x315bcb30d2100, color 0x15bcb30d2180, color 0x2928943183d82, color 0x3903cb30d2100, color 0x395bcb30d2180,
  color 0x293892b184582, color 0x192892b1c3802, color 0x415bcb30d2100, color 0x415bcb30d2180, color
  0x592892b1c3802, color 0xb618b6012501, color 0x512892b1c3802], skip 7, skip 7, skip 7, skip 7, skip 7, skip 7,
  skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, branch [color 0x5a52bb314c180, color 0x34dbcb3154200, color
  0x254bb314c180, color 0x3c83cb3154200, color 0x3a53b0b14c180, color 0x2cd9cb3153a00, color 0x34dbcb3954200,
  skip 7, skip 7, skip 7, skip 7], branch [skip 1663, color 0x34dabb3152180, color 0x34dabb30d2180, color
  0x3cdabb3152180, color 0x4d82bb3152180, color 0xc2892b183d82, color 0x34dabb3952180, skip 7, skip 7, skip 7,
  skip 7], branch [color 0x5630e2050cb01, color 0x3b5bb0b152180, color 0x35dbcb3954200, color 0x3143ac9298203,
  skip 7, skip 7, skip 7, skip 7], branch [color 0x1d30e2118cb01, color 0x3b5bcb3152180, color 0x135bcb3154200,
  color 0x3b5abb31d2100, skip 7, skip 7, skip 7, skip 7], branch [color 0x605bcb3152180, color 0x3b5b81b052100,
  color 0x305bcb3952180, color 0x385abb3152180, skip 7, skip 7, skip 7, skip 7], branch [color 0x635bcb30d4200,
  color 0x3b03cb30d2100, color 0x3b5bcb30d2180, color 0x2b59cb30d3a00, skip 7, skip 7, skip 7, skip 7], branch
  [color 0x9b0e2150cb01, color 0x3e5bcb3152180, color 0xc218a1534a81, color 0x418b621034d01, color
  0x52a8d40193d82], branch [skip 7, color 0x4383933152180, color 0xcb1e30520a81, color 0xd31e2050cb01, color
  0x5428d28193d82], branch [skip 7, skip 7, color 0x1bdbb1b154200, color 0x3adabb3152180, color 0x33dbcb2952180],
  branch [skip 7, skip 7, skip 7, color 0x9e18a6034a81, color 0x435bcb2954200], branch [skip 7, skip 7, skip 7,
  skip 7, color 0x5428d2b994002], branch [skip 7, skip 7, skip 7, skip 7, skip 7], skip 7, skip 7, skip 7, skip
  7, skip 7, skip 7]

private def part52_140_3 (α : Type) (skip color : Nat → α) (branch : List α → α) : α :=
  branch [skip 772, skip 772, branch [color 0x4961ab313a480, color 0x961ab313a480, color 0x2163ab313a480, color
  0x6123ab313c480, color 0x4963ab313a480, color 0x1963b2b13a480, color 0x1963ab313a480, color 0x3963ab3152480,
  color 0x2143ab313a480, color 0x963ab313a480, color 0x5163b2b13a480, color 0x39622d5133c80, color
  0x5163ab293a480, color 0x2963ab313a480, color 0x2963b5313a480, color 0x1963ab28ba480, color 0x4963cb313aa00,
  color 0x614bab313c200, color 0x5963cb313a280, color 0x6162cb313a180, color 0x162cb313c200, color
  0x5963cad13a300, color 0x14bb2b13a180, color 0x3163cb30baa00, color 0x6163ab313a480, color 0x363b2d4ba100,
  color 0x494bab313a180, color 0x3949b5313a280, color 0x4963cad13a300, color 0x163ab313a480, color
  0x4363b2d4ba100, color 0x414bab313a180, color 0x2b58d2d4db802, color 0xc0b626009d01, color 0x4163caa93a300],
  skip 772, branch [color 0x14e1ac5432480, color 0x4e61b2b15a480, color 0xce1b2b15a480, color 0x24e3b2b15a480,
  color 0x4e63b2b15a480, skip 7, skip 7, color 0x54e3b2b15a480, color 0x24c3ab315a480, color 0xce232b15bc80,
  color 0x3ce232b15bc80, color 0x4188e26189501, color 0x5363b2a95a480, color 0x2ce3ab315a480, color
  0x6436215b0d01, color 0x1b63b2a8da480, color 0x14cbb2b154200, color 0x5e4cbb314a280, color 0x664bb2b14a180,
  color 0x64cb2b14ba00, color 0x34e3b2b15a480, color 0x64bb2b14a180, color 0x364cb2b0cba00, color 0x4e3cabcb2100,
  color 0x3e4bb2b14a180, color 0x3e49bb314a280, color 0x634cbab94a300, color 0x4e3b2b15a480, color
  0x44e3b2b4da100, color 0x464bb2b14a180, color 0xe536090a1a81, color 0xe0b621009d01, color 0x434cbaa94a300],
  skip 772, branch [color 0x21e3ac5132480, color 0x61c3ad5132480, color 0x48e1ac5132480, color 0x11e3ac50b2480,
  skip 7, skip 7, skip 7, skip 7, color 0x9e3ac5132480, color 0x39e22c5133c80, color 0x1d423b315ac80, color
  0x5561ac2932480, color 0x29e3ac5132480, color 0x1563ac29b2480, color 0x1d61ac28b2480, color 0x4cc1bd5132a00,
  color 0x24e1bb3452900, color 0x5ce2bc51b2100, color 0x64e2bc5132180, color 0x2c9bc5132a00, color
  0x5cc1bad15a300, color 0x4b3ac5132180, color 0x64b1bc50b2a00, color 0x6561ac3932480, color 0x549babc32100,
  color 0x48cbac3932180, color 0x60b3a91298203, color 0x4d41bab95a300, color 0x1e3ac5132480, color
  0x44e1bad432100, color 0x44c3cad132180, color 0x2ad8d4525b802, color 0x44e1bc5132280, color 0x44a9bc295a300],
  branch [skip 772, color 0x64a1b2b15bc80, color 0x4a1b2b15bc80, color 0x14a1b2b0dbc80, skip 7, skip 7, skip 7,
  skip 7, skip 7, color 0x3ce1b2b15a480, color 0x186232b15bc80, skip 780, color 0x2ce1ab015a480, color
  0x14e382a9b2480, color 0x1ce1baa8b2480, color 0x4ce1b2b15ba00, color 0x5ce1b2b153a00, color 0x4acbb2b15a180,
  color 0x2c9b2b15ba00, color 0x34e1b2b15a480, color 0x4cb382b15a180, color 0x34e1b2b0dba00, color
  0x64e1bab932480, color 0x3ce3b2b15a180, color 0x6133a92298503, color 0x34e1bab932480, color 0x44e1ba8132480,
  color 0x44e3b2b1da100, color 0x44e3b2b15a180, color 0xb850b00a1a81, color 0x5b53a91298203, color
  0x44e1baa95a300], branch [skip 772, skip 772, color 0x14e3b2b18a480, skip 7, skip 7, skip 7, skip 7, skip 7,
  skip 7, color 0x18e232b15bc80, skip 780, skip 780, color 0x28e1bb315a480, color 0x1ce1baa8b2480, color
  0x48c9b2b15ba00, color 0x60c9b2b153a00, color 0x28cbb2b1da100, color 0xc9b2b15ba00, color 0x5cb1a8b15a480,
  color 0xcbb2b15a180, color 0x34c9b2b10ba00, color 0x64e1a8b932480, color 0xe3cab9b2100, color 0xae0b434e3d82,
  color 0x48e1bab95a300, color 0xe1b2b15a480, color 0x44cbb289da100, color 0x40cbb2b15a180, color
  0x2ae0b404e3d82, color 0x5a2b951318203, color 0x40c9baa95a300], branch [skip 772, skip 772, skip 772, skip 7,
  skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 780, skip 780, skip 780, color 0x1961baa8b2480, color
  0x4963cb31daa00, color 0x614bb2b1d2100, color 0x294bb2b1da100, color 0x494bb1b1da280, color 0x3163b2b1da480,
  color 0x3163cab482180, color 0x3149b2b0dba00, color 0x6163b2b1da480, color 0x163cab9b2100, color
  0x3963b2b4da180, color 0x4963cab9da300, color 0x416032b1da480, color 0x414bb2b1da100, color 0x4163b2b4da180,
  color 0x2858d2b4db802, color 0x98b626009d01, color 0x4163caa9da300], skip 772, skip 772, skip 772, skip 772,
  skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, branch [color
  0x5a4cbb314c280, color 0x624cb2b14b980, skip 483, color 0x4e3cab934200, color 0x3a4bb0b14a980, color
  0x3a49bb314c280, color 0x4b64b2b14ba00, skip 7, skip 7, skip 7, skip 7], skip 772, branch [skip 420, skip 516,
  color 0x32cbb2b0da100, color 0x62e3cabcb2100, color 0x2de2b9b932480, color 0x12e3cab934200, color
  0x32e3cabcb2100, skip 7, skip 7, skip 7, skip 7], branch [skip 772, color 0x34cab1b0dba00, color
  0x2ccbae3932180, color 0x663c9b932280, color 0x960b2b4bc582, color 0x4e33c9b932280, skip 7, skip 7, skip 7,
  skip 7], branch [skip 772, skip 772, color 0x6063cab934200, color 0x2863cabcb2100, color 0x284ab9b934200, color
  0x4833cab934200, skip 7, skip 7, skip 7, skip 7], skip 772, skip 772, skip 772, branch [color 0xe63cabcb2100,
  color 0x4663cab932180, color 0xcd40b10a1a81, color 0x3e624b315ba80, color 0x4663caa95a300], skip 772, branch
  [skip 7, skip 7, color 0x1ccba9b934200, color 0x3cca32b15b980, skip 772], branch [skip 7, skip 7, skip 7, color
  0x5e33c12498283, skip 772], branch [skip 7, skip 7, skip 7, skip 7, color 0x43b1baa932480], skip 772, skip 7,
  skip 7, skip 7, skip 7, skip 7, skip 7]

private def part52_140_4 (α : Type) (skip color : Nat → α) (branch : List α → α) : α :=
  branch [branch [skip 784, skip 784, color 0xa89b5313a480, color 0x291b530ba480, color 0x520bab313c480, color
  0x228bb5313c480, color 0x4a0b83313ac80, color 0x629bc330ba480, color 0x331bad00ba480, color 0xd1bab30ba480,
  color 0x228bb4313a480, color 0xa8bb5313a480, color 0x528a33b15c480, color 0x3b1a2d50b3c80, color
  0x530bad2932480, color 0x2b0bad0132480, color 0xb63ad2932480, color 0x2a8b83313a480, color 0x4c8bb5313aa00,
  color 0x250bcb34ba900, color 0x5c8bb5313a280, color 0x628acb313a180, color 0x28acb313c200, color
  0x5c8bad513a300, color 0x64b3b2b0ba100, color 0x4a8b83313a180, color 0x638bab313a480, color 0x3b0bcad132180,
  color 0x3b0bcd5132a00, color 0x3c89b5313a280, color 0x4b8bcad13a300, color 0x430bad0132480, color
  0x428bcb34ba100, color 0x428bcb313a180, color 0x140b620530a81, color 0x2c98d2d4c3802, color 0x448bad293a300],
  branch [color 0x190bb4313a480, color 0x4d91c330ba480, color 0x4d91bb30c2480, color 0x590bc3313a480, color
  0x4d93c330ba480, color 0x4d93c330ba480, skip 7, color 0x1d93c330ba480, color 0xd93c330ba480, color
  0x210bc3313a480, color 0x90a5b3143c80, color 0x53123b10dc480, color 0x391a4330dbc80, color 0x5313c328ba480,
  color 0x2d93c330ba480, color 0x963c3293a480, color 0x2b13c310ba480, color 0x490bcb313c200, color
  0x158bc3313a480, color 0x5d8ac334ba100, color 0x490abb3142180, color 0x10acb3143a00, color 0x5d93c330ba480,
  color 0x35e3c330ba100, color 0x10bc3313a180, color 0x6593c330ba480, color 0x58bc334ba100, color
  0x490bc3313a180, color 0x2909cb3142380, color 0x310bc3395a480, color 0x593c330ba480, color 0x458bcb34ba100,
  color 0x4313cb10ba180, color 0x410bcb313c200, color 0xc0d636010a01, color 0x3313c328ba480], branch [color
  0x5489b4313a480, color 0x4e11bb30da480, color 0x6491b3b0da480, color 0x24953b30da480, color 0x51330a00b9d01,
  color 0x430de21338d01, skip 7, skip 7, color 0x2d98d28c13d82, color 0x248bb4313a480, color 0x3c9233b0dc480,
  color 0x5313b610ba480, color 0x3c923b30dc480, color 0x2c953b30da480, color 0x1ab8d034c3d82, color
  0x3a98d48cc6582, color 0x60b6215b0d01, color 0x264bcb30bc100, color 0x5e4acb30ba100, color 0x648acb313a180,
  color 0x48acb315ba00, color 0x14630a10b6501, color 0x364bcb30ba100, color 0x48bcb313a180, color 0x64bcb30ba100,
  color 0x3e4bcb310a180, color 0x2b91cb30da380, color 0x4b0de21338d01, color 0x1a98d4b4c3802, color
  0x464bcb30ba100, color 0x4493cb10ba180, color 0x260b621530a81, color 0xe0b621030d01, color 0x5298d4b4c3802],
  branch [color 0x1509b4343a480, color 0x2b98d43414d82, color 0x363d0b0094a01, color 0x51330a00bcd01, color
  0x46330a0094d01, skip 7, skip 7, skip 7, color 0x660b0a0134981, color 0x62c0d28993d82, color 0x53123b10dc480,
  color 0x38123b30d4480, color 0x4e0b3a0590d01, color 0x1ab8d03413d82, color 0x160b0a0591d01, color
  0x2b138310ba480, color 0xc94b3b0d4200, color 0x590abb34d2100, color 0x2a98d43413d82, color 0x1e0b0a0514a81,
  color 0x4a98d03413d82, color 0x3163cb30ba100, color 0x160b0a0534e01, color 0x4298d2b413d82, color
  0x4298d2b413d82, color 0x2b89cb3152380, color 0x4e330a0094d01, color 0x1a98d2b413802, color 0x410bcb34ba100,
  color 0x4313cb10ba180, color 0x160b0a0534a81, color 0x2a98d2b413802, color 0x160b0a0594d01], branch [color
  0x218bb4313a480, color 0x1d0bb4313a480, color 0x4d09b4313a480, color 0x4d09b4313a480, skip 7, skip 7, skip 7,
  skip 7, color 0xd09b4313a480, color 0x1509b4343a480, color 0x1d0bb4313a480, color 0x298bb4313a480, color
  0x2d09b4313a480, color 0xd61b4293a480, color 0x2d09b4313a480, color 0x4c89b4315ba00, color 0x2489cb3453900,
  color 0x4d0ab431ba100, color 0x648ab4313a180, color 0x489b4315ba00, color 0x5c89cc513a300, color
  0x4cb1b430ba100, color 0x48bb4313a180, color 0x6489cc5132380, color 0x489bc3c32100, color 0x1c89cc5132380,
  color 0x3909cc5433a00, color 0x3489cc5132380, color 0x509b4313a480, color 0x4489b4343a100, color
  0x448bcb313a180, color 0x2b98d2d243802, color 0x418ab4313a480, color 0x4489cc293a300], branch [color
  0x1c8bdb313a480, color 0x2489bb315c480, color 0x489bb315a480, skip 7, skip 7, skip 7, skip 7, skip 7, color
  0x5489bb315a480, color 0x3819bb18da480, color 0x5489bb295a480, color 0x2c89bb015a480, color 0xce1bb295a480,
  color 0x2c8983313a480, color 0xcc9b3b0dc200, color 0x5c89bb3154200, color 0x648abb315a180, color
  0x5809cb313c200, color 0x5c89bb315a480, color 0x34e1bb30da100, color 0x4c8b83313a180, color 0x6389cb315a380,
  color 0x1b89cb315a380, color 0x3c91bb30dc200, color 0x4b89cb315a380, color 0x4489bb015a480, color
  0x4489bb315a480, color 0x448bb1b13a480, color 0x138b0e0532281, color 0x2b98d284c6582, color 0x3489bb295a480],
  branch [color 0x2089bb315a480, color 0x188bb6313a480, color 0x4889bb315a480, skip 7, skip 7, skip 7, skip 7,
  skip 7, skip 7, color 0x3c99bb18da480, color 0x5089bb295a480, color 0x2889bb315a480, color 0xce1bb290a480,
  color 0x2889bb315a480, color 0x4889cb315ba00, color 0x208bcb31bc100, color 0x588acb31ba100, color
  0x89cb315ba00, color 0x5cb1b0b0ba480, color 0x34e1bb30da100, color 0x8bcb313a180, color 0xb89cb315a380, color
  0x8bcb31ba100, color 0x3889cb315ba00, color 0x4889cb315a380, color 0x89bb315a480, color 0x408bcb31ba100, color
  0x408bcb313a180, color 0x2a98d484c3d82, color 0x2e18d284c3d82, color 0x4089cba95a300], branch [color
  0x210d3b31da480, color 0x5409e21338d01, color 0x4811bb30da480, color 0x4909bb305a480, skip 7, skip 7, skip 7,
  skip 7, skip 7, skip 7, skip 7, color 0x290d3b31da480, color 0x29083b31da480, color 0x3a98d28c84582, color
  0x1109bb285a480, color 0x4909cb34dba00, color 0x210bcb31bc100, color 0x590acb31ba100, color 0x610acb34ba180,
  color 0x5931b3b0da480, color 0x3161cb30ba100, color 0x10bcb34ba180, color 0x6389cb315a380, color
  0x380bcb31ba100, color 0x1b91cb348a380, color 0x4b91cb30da380, color 0x41083b31da480, color 0x410bcb31ba100,
  color 0x410bcb34ba180, color 0x2818d2b4c3802, color 0xb89e26010d01, color 0x4109cbacda300], branch [skip 7,
  skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, color 0x2a0d3b315a480, color 0xa653b295a480, color
  0x520d3b295a480, color 0x4c8d3b315c200, color 0x220bcb34bc100, color 0x5a0acb34ba100, color 0x2a0bcb313a180,
  color 0x48abb315c200, color 0x5a0d3b315a480, color 0x320bcb34ba100, color 0x20bcb313a180, color
  0x620d4b315a380, color 0x20bcb34ba100, color 0x5a0bcb313a180, color 0x590bcb34bc200, color 0x498acb315a380,
  color 0x20d3b315a480, color 0x420bcb34ba100, color 0x420bcb313a180, color 0xb3d0a2096281, color
  0x2ae0d28143982, color 0x420d4ba95a300], branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip
  7, skip 7, color 0x2d0b0a15b1d01, color 0x50b6215b0d01, color 0x4a0bcb313c200, color 0x220bcb34bc100, color
  0x5a0acb34bc100, color 0x620acb315b980, color 0x20acb315ba00, color 0x360bcb34ba100, color 0x20bcb313c180,
  color 0x20bcb34bc100, color 0x3a0bcb315c180, color 0x620bcb313c200, color 0x498acb315a380, color
  0xd330a10be501, color 0xb08e2153ab01, color 0x420bcb313c180, color 0xd330a10be281, color 0xd0b621030d01, color
  0xd336215b8d01], branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, color
  0x14e38328ba480, color 0xa4bcb30bc200, color 0x620bcb34bc100, color 0x5a62cb30bc100, color 0x620acb313c180,
  color 0x20acb315ba00, color 0x6533608091d01, color 0x4a638330bc180, color 0x41330a0091d01, color
  0x3a63cb310c180, color 0x3a13cb30dc200, color 0x2a09cb315c380, color 0x41b3620513881, color 0xb08e20511b01,
  color 0x420bcb313c180, color 0x9b30a0095281, color 0xd0e0a0311d01, color 0x15330a0091d01], branch [skip 7, skip
  7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, color 0x8cbcb313c200, color
  0x3d03ae2298503, color 0x5c8abb315a480, color 0x648abb315a180, color 0x48abb315c200, color 0x5cb3b0b0ba480,
  color 0x30e3cb34ba100, color 0x1c0c621338d01, color 0x380bcb34ba100, color 0x3893cb34dc200, color
  0x2c89bb315a480, color 0x191d6280c3d82, color 0xb08aa2d16301, color 0x448bb1b13a480, color 0x2918d2840bd82,
  color 0x2898d2e143802, color 0x511d6280c3d82], skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7,
  skip 7, skip 7, skip 7, skip 7, branch [skip 1569, skip 479, skip 1253, skip 483, color 0xcbcb30ba100, color
  0xc8bb1b13c200, color 0x2b89bb314c200, color 0x48b3b4b0bc200, skip 7, skip 7, skip 7, skip 7], branch [skip
  1632, color 0x5a0bcb34bc100, skip 582, color 0x620bcb34bc100, color 0x4b8bb1b154200, color 0x3a0abb31d4100,
  color 0x4b23cb30ba100, skip 7, skip 7, skip 7, skip 7], branch [skip 1567, skip 1952, color 0x658acb315a380,
  color 0x2b8acb313a180, color 0x138acb313c200, color 0x4bb2b3b0da100, skip 7, skip 7, skip 7, skip 7], branch
  [skip 1663, color 0x64b2b1b0ba100, color 0x3e0acb313a180, color 0x60acb313a180, color 0x3c8abb315a180, color
  0x4e0acb313a180, skip 7, skip 7, skip 7, skip 7], branch [skip 613, color 0x3062cb30ba100, skip 581, color
  0x380acb313c200, color 0x380acb313c200, color 0x280acb313a180, color 0x480acb313c200, skip 7, skip 7, skip 7,
  skip 7], branch [color 0x58bcb34ba100, color 0x4db3b0b0ba180, color 0x3d8bcb315c200, color 0x2d89cb315a380,
  skip 7, skip 7, skip 7, skip 7], branch [color 0x6363cb30ba100, color 0x4e33b1b0ba100, color 0x3b63cb30da100,
  color 0x3b0acb31ba100, skip 7, skip 7, skip 7, skip 7], branch [color 0x600bcb313a180, color 0x3833b1b0ba100,
  color 0x380bcb315a180, color 0x380acb313a180, skip 7, skip 7, skip 7, skip 7], branch [color 0x3e0bcb34b8900,
  color 0x460bcb313a180, color 0x3e0bcb315c200, color 0x3e0abb315a480, color 0x5418d284c3d82], branch [skip 7,
  color 0x400b93313a180, color 0x381bcb30da100, color 0x380acb34ba100, color 0x300bcb2cba100], branch [skip 7,
  skip 7, color 0x1b8bb1b15a480, color 0x3a8acb313a180, color 0x438bc9a95a300], branch [skip 7, skip 7, skip 7,
  color 0x2392bb30da480, color 0x430bcb293c200], branch [skip 7, skip 7, skip 7, skip 7, color 0x3489cb295a380],
  branch [skip 7, skip 7, skip 7, skip 7, skip 7], skip 7, skip 7, skip 7, skip 7, skip 7, skip 7]

private def part52_140_5 (α : Type) (skip color : Nat → α) (branch : List α → α) : α :=
  branch [branch [skip 784, color 0x3c03620490d01, color 0x4601ba0390d01, color 0x5400ba0309501, color
  0xaa8d45463c82, color 0x45033a0510981, color 0x2aa0d4545bc82, color 0x2cc8d28c13d82, color 0x6400ba010d181,
  color 0x2d28ca89c3d82, color 0x54033a0490d01, color 0x62a8d45403c82, color 0x53453aa8b2480, color
  0x3c033a0590d01, color 0x1400ba0589d01, color 0x44033a0590d01, color 0xac4b530cba00, color 0x2543cb30d2900,
  color 0x2b453ad0b2100, color 0x4b453ad0b2180, color 0x3454ad0b3a00, color 0x5ac3cd50da300, color
  0x62b53b30c2100, color 0x2b53b30c2180, color 0x42a8cd54c3b02, color 0x3ac3cb310a180, color 0xc28cab4c3d82,
  color 0x4b41bd38b2280, color 0x4c00ba030e501, color 0x1d28ca84c3b02, color 0x43453ad0b2100, color
  0x43453ad0b2180, color 0x431d42d0b3a00, color 0x2aa8cd54c3802, color 0x14033a0590d01], branch [color
  0x5380bb038a501, color 0x2ba8d45433c82, color 0x5300ba130e501, color 0x5300ba0309d01, color 0x12cad4b0c3d82,
  skip 7, color 0x1aa0ac345bc82, color 0x63262ba298583, color 0x52c8acb243d82, color 0x52c8ac89c3d82, color
  0x2ac8d45433d82, color 0x6028d2b45bc82, color 0x51453b28da480, color 0x233e2b8a98203, color 0x45a513b09c84,
  color 0x22cd2cb0c3d82, color 0x944b530cba00, color 0x2543cb30bc100, color 0x4b42b550ba100, color
  0x2943cb30ba180, color 0x142cb30dba00, color 0x5943cd50ba300, color 0x6343b550ba100, color 0x133c330ba180,
  color 0x61454b30da380, color 0x3c3cb30da100, color 0x4893c330ba180, color 0x2941cb30da380, color
  0x31454b50da380, color 0x2323ac8a98583, color 0x4343b550ba100, color 0x4143cb30ba180, color 0x411d4330dba00,
  color 0x5b1e2bc2e0203, color 0x2ac8acb543802], branch [color 0x5e033913b0d01, color 0x51033a03b0d01, color
  0x3e036214b0d01, color 0x24953b30c2480, color 0x1b00ba0309501, color 0x4305ba1360d01, skip 7, skip 7, color
  0x2da0d28c13c82, color 0x6603391530981, color 0x52a0ad89c3c82, color 0x56033a14b0d01, color 0x62a0ac3403c82,
  color 0x60b3a1500981, color 0x3e033a15b0d01, color 0x3aa0ac8cc5582, color 0x56433a1580d01, color
  0x24c54b30d3900, color 0x4e42bb30ca100, color 0x4c92bb30c2180, color 0x492cb30c3a00, color 0x14033a1530e01,
  color 0x64b53b30c2100, color 0x4953b30c2180, color 0x644bb30ca100, color 0x3c93cb30c2180, color
  0x2ba0d2b4c6582, color 0x4b65ba1300d01, color 0x1aa0acb4c3802, color 0x4644bb30ca100, color 0x4614bb10ca180,
  color 0x4614c330cba00, color 0x2aa0acb4c3802, color 0x2aa0acb4c3802], branch [color 0x5e033a0390d01, color
  0x4e28d2b413c82, color 0x25153b30c2480, color 0x5100ba030cd01, color 0x4600ba030cd01, skip 7, skip 7, skip 7,
  color 0x6600ba010c981, color 0x2ca8d28993c82, color 0x56033a0490d01, color 0x64a892b403c82, color 0xb3a1d90d01,
  color 0x3e033a0590d01, color 0x16030a0591d01, color 0x5643020590d01, color 0xc94c330d3a00, color
  0x4942bb30d2100, color 0x6033a0490d01, color 0x1e033a0510a81, color 0x54a8d03413c82, color 0x3143cb30d2100,
  color 0x1643020530e01, color 0x2c28d43413c82, color 0x4b13c338d2180, color 0x2c28d2b413c82, color
  0x4e00ba030cd01, color 0x1ca8d28413c82, color 0x4143cb30d2100, color 0x43153b10d2180, color 0xe033a0510a81,
  color 0x2ca8d28413c82, color 0x16033a0590d01], branch [color 0x55833913b0d01, color 0x5300ba0109d01, color
  0x13ad62d0c3c82, skip 7, skip 7, skip 7, skip 7, color 0x2ba8d289c3c82, color 0x33a8d2d243c82, color
  0x6028d2d203c82, color 0x51c53c28b2480, color 0x1aa8d05243c82, color 0x3ba8da8a45482, color 0x22cd2cb8c6582,
  color 0x9c4b430cba00, color 0x2541cb30d3900, color 0x49c2bc50b2100, color 0x4d42bb30da180, color
  0x1c2cc50b3a00, color 0x59c53c50da300, color 0x61b43b30c2100, color 0x5343b30c2180, color 0x1d833913b0d01,
  color 0x541bc38b2100, color 0x38c3b4310a180, color 0xba8d2b243c82, color 0x43a8d2d243c82, color
  0x45833a3930d01, color 0x41c53c50b2100, color 0x4543cb30da180, color 0x419d4c50b3a00, color 0x2ba8d28243c82,
  color 0x15033a5b90e01], branch [color 0x1cc1bd50b2480, color 0x1500bb030a501, color 0x4500bb030a501, skip 7,
  skip 7, skip 7, skip 7, skip 7, color 0x65033a0390d01, color 0x2501ba0390d01, color 0x50b3a1b80d01, color
  0x3d00bb058a501, color 0x1500ba0389d01, color 0x1500bb038a501, color 0xcc1bb30cc200, color 0x5cc1bb30d2100,
  color 0x64c2bb30da180, color 0x4c1bb30dc200, skip 2053, color 0x64b1bb30c2100, color 0x4b53b30c2180, color
  0x1d00ba0389501, color 0xa24d13b29c04, color 0xaa8d2b1c3c82, color 0x4d00bb030a501, color 0xd043b038a501, color
  0x44c1bb30da100, color 0x44c53b30da180, color 0x449d4318dba00, color 0xd033a0390d01, color 0x1500bb038a501],
  branch [color 0xcc1bb310a480, color 0x2b836214b0d01, color 0x5300ba0389d01, skip 7, skip 7, skip 7, skip 7,
  skip 7, skip 7, color 0x211bae52c0203, color 0x38b621c80d01, color 0x1aa8e03c4d582, color 0x1380aa2c89d01,
  color 0x22a8d4bce4582, color 0x4cc1b0b0dba00, color 0x20c54b31d3900, color 0x5cc2bb318a100, skip 2145, color
  0x121bac92e0203, color 0x60b53b31c2100, skip 2116, color 0x1c833a13b0d01, color 0x4c53b318a100, color
  0xaa8d43463c82, color 0x5e212a1298603, color 0x1aa8d40463c82, color 0x44c53b318a100, color 0x41c53b310a180,
  color 0x449d43190ba00, color 0x2e28d284c3d82, color 0x52a8d40463c82], branch [color 0x1941bd50b2480, color
  0x5401ba1360d01, color 0x1c01ba0310d01, color 0x13ad62b083c82, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7,
  skip 7, color 0x409ba1b80d01, color 0x1ba852b403c82, color 0x3ba8da8c05482, color 0x23a8d2b403c82, color
  0xc91cb30c3a00, color 0x2141cb30d3900, color 0x4941bb30da100, color 0x4942bb30da180, skip 2053, color
  0x6131bb30c2100, skip 2116, color 0x41833a13b0d01, color 0x4841bb30da100, color 0x3893c3355a180, color
  0x43a8d2b503c82, color 0x1ba8d2b403c82, color 0x4141bb30da100, color 0x41453b30da180, color 0x411d4318dba00,
  color 0x1833a6390d01, color 0x2848acb3c5002], branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7,
  skip 7, color 0x2a453b30da480, color 0xa453b295a480, color 0x12453b28da480, color 0xcc4b530cba00, color
  0x2243cb30d4100, color 0x4a42bd50b2100, color 0x4a42bd50b2180, color 0x4c2cd50b3a00, color 0xa43cd515a300,
  color 0x4a353b30c2100, color 0x2353b30c2180, color 0x3a453b30da480, color 0x243cd38b2100, color
  0x48c53b310a180, color 0x25153b30c2480, color 0x29c1bd38b2480, color 0x2453b30da480, color 0x4243cd50b2100,
  color 0x4243cd50b2180, color 0x449bcd50b4200, color 0x2ae0ad0143c82, color 0x42353b28c2480], branch [skip 7,
  skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, color 0x2d00ba1309d01, color 0x45033a15b0d01,
  color 0xa44bb30cc200, skip 2022, skip 1952, color 0x6242cb30db980, skip 2145, color 0x62354b30c3900, color
  0x2354b30c3980, color 0x2454b30db900, color 0x3a454b310b980, color 0x62154b30c3a00, color 0x54b0ba138d001,
  color 0x4500e2130bd01, color 0x42454b30db900, color 0x42454b30db980, color 0x421d4330dba00, color
  0x500ba130e501, color 0x123e42c298203], branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7,
  skip 7, skip 7, color 0x1500ba0309d01, color 0xa44bb30cc200, skip 2022, skip 1952, color 0x6242cb30db980, color
  0x242cb30dba00, skip 2053, skip 2116, color 0x4180ba0309501, color 0x3a454b310b980, color 0xc28cab4c3d82, color
  0x61a12e1298303, color 0x4500ba0309d01, color 0x42454b30db900, color 0x42454b30db980, color 0x421d4330dba00,
  color 0x9863a0310d01, color 0x1500ba0309d01], branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7,
  skip 7, skip 7, skip 7, skip 7, color 0x8c4bb314c200, skip 2022, skip 1952, color 0x48c2bb315a180, skip 2145,
  skip 2053, color 0x60b3cb3542100, color 0x1c00ba130e501, color 0x3843cb350a100, color 0x92d62b0c3c82, color
  0xe12513b09c04, color 0x192d6280c3c82, color 0x40c3cb355a100, color 0x40c53b315a180, color 0x409d43315ba00,
  color 0x292e5280c3c82, color 0x512d6280c3c82], skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7,
  skip 7, skip 7, skip 7, skip 7, branch [skip 1569, color 0x28c4bb30ca180, color 0x60b4bb30c2100, skip 1733,
  color 0xc4bb30ca100, color 0x3a44b0b0cb980, color 0x28c1bb30cc200, color 0x30c4bb38cc200, skip 7, skip 7, skip
  7, skip 7], branch [skip 1632, skip 2022, skip 1636, skip 2022, skip 2022, skip 2022, skip 2022, skip 7, skip
  7, skip 7, skip 7], branch [skip 1567, skip 1952, skip 1952, skip 1952, skip 1952, skip 1952, skip 7, skip 7,
  skip 7, skip 7], branch [skip 1663, color 0x64b2b9b0c2100, color 0x2cc53e38b2180, color 0x4c2b9b8b2100, color
  0x928d2b43e482, color 0x34c2bb38da180, skip 7, skip 7, skip 7, skip 7], branch [skip 1665, skip 1766, skip
  1733, skip 2145, skip 2145, skip 2145, skip 2145, skip 7, skip 7, skip 7, skip 7], branch [skip 2053, skip
  2053, skip 2053, skip 2053, skip 7, skip 7, skip 7, skip 7], branch [color 0x3e353b30c2100, color
  0x4e3539b0c2100, color 0x36453b38da100, color 0x2e31bb30c2100, skip 7, skip 7, skip 7, skip 7], skip 2116,
  branch [color 0xbc53b30da100, color 0x43c53b30da180, color 0x461d4330dba00, color 0x2c28d284c3d82, color
  0x5428d284c3d82], branch [skip 7, color 0x404539b8b2100, color 0x401bc330da100, color 0x3842bb30da100, color
  0x40353b28c2100], branch [skip 7, skip 7, color 0x439d31b0dba00, color 0x3ac2bb310a180, color 0x43b3c3290a180],
  branch [skip 7, skip 7, skip 7, color 0x28a8d2b4c3802, color 0x43154b28c3a00], branch [skip 7, skip 7, skip 7,
  skip 7, color 0x52a8d283c6482], branch [skip 7, skip 7, skip 7, skip 7, skip 7], skip 7, skip 7, skip 7, skip
  7, skip 7, skip 7]

private def part52_140_6 (α : Type) (skip color : Nat → α) (branch : List α → α) : α :=
  branch [branch [skip 784, color 0x2ca0b054c3d82, color 0x2ba052b404d82, color 0x4a0a854c3d82, color
  0x12a56050c3d82, skip 784, skip 784, color 0x2ca0d00c13d82, color 0x2ca0d054c3d82, color 0x62a0d009c3d82, color
  0x2ac0b054a3d82, color 0x2aa0545403d82, color 0x5b4bad28b2480, color 0x44a0a854c3d82, color 0x3aa0d00cc6582,
  color 0x22b8d054c6582, color 0x255bab30cc100, color 0x2b5cbad0b2100, color 0x635cbad0b2180, color
  0x35cbad0b4200, color 0x32dcbb30ca100, color 0x2dcbb30ca180, color 0x42a0d054c3b02, color 0x4b5cbab8b2180,
  color 0x4b5cbab8b4200, color 0x4b59bd38b2280, color 0x42a0d054c3d82, color 0x1aa0d004c3b02, color
  0x435cbad0b2100, color 0x435cbad0b2180, color 0xc2b620510a81, color 0x2ca0d2d4c3802, color 0x42b4bd50ca300],
  branch [color 0x3aa0d031c4d82, color 0x2ba0d05433d82, color 0x2a0a834c3982, color 0xba3ae2298583, color
  0x12a56030c3d82, skip 7, color 0x42a0d0345bc82, color 0x63a3ae2298583, color 0x52a0d034c3d82, color
  0x2aa0d009c3d82, color 0x2aa0d05433d82, color 0x62a0543403d82, color 0x594bb528ba480, color 0x42a0a834c3d82,
  color 0x3aa0d00cc6582, color 0x22b8d034c6582, color 0x255bcb30bc100, color 0x4b5ab550ba100, color
  0x615acb30ba180, color 0x15acb30bc200, color 0x635bb550ba100, color 0x15bcb30ba180, color 0x615cb530ca380,
  color 0x35bb550ba100, color 0x48dbb530ba180, color 0x2959cd50b2380, color 0x315cb550ca380, color
  0x2a98d4b4c3802, color 0x435bb550ba100, color 0x415bcb30ba180, color 0x5aa0d4b4c3802, color 0x2aa0d4b4c3802,
  color 0x4134bd28ca300], branch [color 0x2b48d05243c82, color 0x2ca0d031c3d82, color 0x2e20d034c3d82, color
  0x214bb530c2480, color 0x1c35860510a01, color 0x1624d030c3d82, skip 7, skip 7, color 0x2b20d00c13c82, color
  0x215c3b30c2580, color 0x2b20d009c3c82, color 0x23202e029c203, color 0x2820d03043c82, color 0x5943c328da480,
  color 0x42a0d034c3d82, color 0x3b20d00cc6582, color 0x3b2386029c203, color 0x24c3c330d4900, color
  0x4dc2bb30ca100, color 0x6142bb30ca180, color 0x142c330cba00, color 0x35c3c330ca100, color 0x143c330ca180,
  color 0x1c15e31500a01, color 0x5c3c330ca100, color 0x3943c330ca180, color 0x63202e029c203, color
  0x5b202e029c203, color 0x3320d29cc3802, color 0x45c4bb30ca100, color 0x4344bb10ca180, color 0x411cc330cba00,
  color 0x2b20d004c3d82, color 0x5320d004c3d82], branch [color 0x3aa0d03413d82, color 0x2ba0d03414d82, color
  0x154bb530da480, color 0x564dbb0310a01, color 0x2a0d2b413d82, skip 7, skip 7, skip 7, color 0x664b0a0135181,
  color 0x62a0d00993d82, color 0x2aa0d03413d82, color 0x62a012b403d82, color 0x65b0a1894d01, color
  0x2aa0c03413d82, color 0x164b0a0591d01, color 0x22b8d03414d82, color 0x495abb30ca100, color 0x4cdabb30d2180,
  color 0x485abb30d4200, color 0x315cbb30ca100, color 0x4dcbb30d2180, color 0x42a0d03413d82, color
  0x4b5cbb38d2180, color 0x2ba0d03414d82, color 0x4e358a0514e01, color 0x1aa0d2b413802, color 0x415cbb30ca100,
  color 0x435cbb10ca180, color 0xe2b0a0514a81, color 0x2aa0d2b413802, color 0x165b0a0514e01], branch [color
  0x2a8a85243d82, color 0x5330e20109d01, color 0x12a56050c3d82, skip 7, skip 7, skip 7, skip 7, color
  0x2ba0d009c3d82, color 0x32c0d054a3d82, color 0x2820d2d403d82, color 0x5d49bc28b2480, color 0x42a8a83a45582,
  color 0x3aa0d00cc6582, color 0x22ba5038c6582, color 0x2559b430cb900, color 0x49dabc50b2100, color
  0x655abb30ca180, color 0x1dacc50b3a00, color 0x61b3b430ca100, color 0x55cbb30ca180, color 0x2ba0d054c3d82,
  color 0x559bc38b2100, color 0x38dbb4310a180, color 0x4959bd38b4200, color 0x42a0d054c3d82, color
  0x1ba0d2d4c3802, color 0x41dcbc50b2100, color 0x455cbb30ca180, color 0x2ba0d2d4c3802, color 0x2ba0d2d4c3802,
  color 0x4531bc28ca300], branch [color 0x1cc9bd50b2480, color 0x5235be0390a01, color 0x45212e1298203, skip 7,
  skip 7, skip 7, skip 7, skip 7, color 0x50d4b11c58085, color 0x54212e1298203, color 0x5cc9bb28da480, color
  0x4d58bb038a501, color 0x3aa0d009c4d82, color 0x22b8d039c4d82, color 0x24d9bb30cc100, color 0x5cdabb30ca180,
  color 0x4d9bb30cc200, color 0x34d9bb30ca100, color 0x5a21d13b28c04, color 0x1aa1429498203, color
  0xa21d138adc04, color 0xaa0d031c3d82, color 0x50a1d13b0dc04, color 0x1aa0d001c3d82, color 0x44d9bb30ca100,
  color 0x2aa0d001bc582, color 0xbad8b0512281, color 0x2ba0d001c4d82, color 0x52a0d2b9c4802], branch [color
  0xcc9bb310a480, color 0x41202e029c203, color 0x5330e20489d01, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7,
  color 0x2800d2e4c3d82, color 0x5cc9bb290a480, color 0x2aa0e03cc5582, color 0x13d8aa2c89d01, color
  0x22b8e03cc5582, color 0x24d9bb30d4100, color 0x5cdabb318a100, color 0x2d9bb310c200, color 0x30dcbb31ca100,
  color 0x1dcbb310a180, color 0x1b936214b0d01, color 0xdcbb31ca100, color 0x4bd9cb310ba00, color 0x26592a1298583,
  color 0x1aa0d004c3d82, color 0x40dcbb31ca100, color 0x41dcbb310a180, color 0x2aa0d004c3d82, color
  0x2e20d004c3d82, color 0x52a0e4bcc5002], branch [color 0x1949bd50b2480, color 0x12a02c3403d82, color
  0x5435e20190d01, color 0xaa052b403d82, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, color
  0x5949bb28da480, color 0x2aa042b403d82, color 0x3aa052b400d82, color 0x22b852b084582, color 0x2159bb30cc100,
  color 0x4959bb30ca100, color 0x615abb30ca180, color 0x3159bb30ca100, color 0x15cbb30ca180, color
  0x42a052b403d82, color 0x4859bb30ca100, color 0x3cdbcb310a180, color 0x42a052b483d82, color 0x1a80d2b4c3802,
  color 0x4159bb30ca100, color 0x44dbcb3092180, color 0x5a80d2b4c3802, color 0x2b80d2b4c3802, color
  0x5280d2b4c3802], branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, color
  0x2a4d3b30da480, color 0xa4bb5295a480, color 0x124bb528da480, color 0x4a5bb4b0d2100, color 0x4a5abb30ca100,
  color 0x625abb30ca180, color 0x4a2b530cba00, color 0x325cbb30ca100, color 0x25cbb30ca180, color
  0x624bb530da480, color 0x25bb530ca100, color 0x38dbb4b10a180, color 0x4924bd38b4200, color 0x29c9bd38b2480,
  color 0x24bb530da480, color 0x425cbb30ca100, color 0x425cbb30ca180, color 0x2820d2d4c3d82, color
  0x2820d2d143d82, color 0x4234bd28ca300], branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip
  7, skip 7, color 0x3820a80cc5582, color 0x45d3b5310a01, color 0x2254d330cb900, color 0x4a5abb30ca100, color
  0x2a5cbb30ca180, color 0x5a2bb30cc200, color 0x325cbb30ca100, color 0x25cbb30ca180, color 0x1d10bb130d201,
  color 0x25cbb30ca100, color 0x4a5cbb310a180, color 0x5924bb30cc200, color 0x34202e029c203, color
  0x3120d29cc3802, color 0x425cbb30ca100, color 0x425cbb30ca180, color 0x1528ba230d281, color 0x29a0a80143d82,
  color 0x2920a804c3d82], branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7,
  color 0x1558e20309d01, color 0x625cbb30cc100, color 0x4a5abb30cc100, color 0x625abb30cc180, color
  0x25abb30cc200, color 0x25cbb30cc180, color 0x4510e20309d01, color 0x4a5cbb310c180, color 0xc20d034c3d82, color
  0x34212e1298203, color 0x4323aca298583, color 0x9b0e2050ab01, color 0x425cbb30cc180, color 0xd2d0a0311a81,
  color 0x2ca0d00143d82, color 0x1558e20309d01], branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7,
  skip 7, skip 7, skip 7, skip 7, color 0x48a4bb3154200, color 0x5423ae2298583, color 0x60dabb314a180, color
  0x48a2bb305c200, color 0x6321d138adc04, color 0x5423aca298583, color 0x485cbb30ca100, color 0x48a4bb315c200,
  color 0x34212e1298203, color 0x19256000c3d82, color 0x1435aa2d10b01, color 0x40dcbb314a180, color
  0x2920d0040bd82, color 0x2820d2e143802, color 0x51256000c3d82], skip 7, skip 7, skip 7, skip 7, skip 7, skip 7,
  skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, branch [skip 1632, skip 1636, color 0x3a5cbb30cc100, color
  0x3a5bb1b0cc100, color 0x2a59bb30cc100, color 0x235cbb30ca100, skip 7, skip 7, skip 7, skip 7], branch [skip
  1952, color 0x3cdabb30ca100, color 0x2cdab9b8b2100, color 0x14dabb30cc200, color 0x34dabb38ca100, skip 7, skip
  7, skip 7, skip 7], branch [color 0x62b3b1b0ca100, color 0x4bdace38b2180, color 0x4dab9b8b2100, color
  0x4e5ab9b8b4200, color 0x365abb38ca180, skip 7, skip 7, skip 7, skip 7], branch [color 0x305abb30ca100, color
  0x5832b1b0cba00, color 0x385abb30cc200, color 0x485abb30ca100, color 0x285abb310a180, color 0x3022bb38cc200,
  skip 7, skip 7, skip 7, skip 7], branch [color 0x3b5cbb30ca100, color 0x3e33b1b0ca100, color 0x365cbb38ca100,
  color 0x2b59bb30ca100, skip 7, skip 7, skip 7, skip 7], branch [color 0x385cbb30ca180, color 0x3db381b0ca100,
  color 0x4833b1b0dc200, color 0x385abb30ca180, skip 7, skip 7, skip 7, skip 7], branch [color 0xbdcbb30ca100,
  color 0x43dcbb30ca180, color 0x994631520a81, color 0x993621030d01, color 0x52a0d004c3d82], branch [skip 7,
  color 0x405cb9b8b2100, color 0xd2db20510a81, color 0x385abb30ca100, color 0x305cbb28ca100], branch [skip 7,
  skip 7, color 0x1cdcb9b8b4200, color 0x3adabb310a180, color 0x34dcbb290a180], branch [skip 7, skip 7, skip 7,
  color 0x28a0d2b4c3802, color 0x435cbb28cc200], branch [skip 7, skip 7, skip 7, skip 7, color 0x52a0d2bcc6002],
  branch [skip 7, skip 7, skip 7, skip 7, skip 7], skip 7, skip 7, skip 7, skip 7, skip 7, skip 7]

private def part52_140_7 (α : Type) (skip color : Nat → α) (branch : List α → α) : α :=
  branch [branch [skip 784, skip 784, color 0x3c10e20489d01, color 0x46130a01b4d01, color 0x1c10bb0309a01, color
  0x5410e20309d01, color 0xa90d45463d82, skip 784, skip 784, color 0x2ad8d45413d82, color 0x6448e2010d181, color
  0x62c0d40993d82, color 0x5410e20489d01, color 0x44160b01a4d01, color 0x2d63ab30d2480, color 0x4c10ba0589d01,
  color 0x1ab8d05414d82, color 0x444b0a0591d01, color 0xae3cb30d4200, skip 1952, color 0x4d63b2b0d2180, color
  0x563b2b0d4200, color 0x5ab3cd50da300, color 0x533cab0d2180, color 0x4ac0d45493b02, color 0x3d63b2b0d2180,
  color 0x4c130a0531a81, color 0x3d61bb30d2280, color 0x1c10e20309d01, color 0x1ac0d40493b02, color
  0x4563b2b0d2100, color 0x4563b2b0d2180, color 0xc4b0a0511a81, color 0x2ac0d45493802, color 0x4533caa8d2300],
  branch [color 0x3a98d43414d82, color 0x2bc0d43493d82, color 0x12c0ac3493982, color 0x5310e21309d01, color
  0xa90d43463d82, skip 7, color 0x42d8d43413c82, color 0x1ad8d43413d82, color 0x52c0d43213d82, color
  0x2a98d40c13d82, color 0x2ac0d43493d82, color 0x62d8943403d82, color 0x6130a58b4981, color 0x2ab8c4b415582,
  color 0x1ab8d03416582, color 0x22b8d43416582, color 0x963cb30bc200, skip 1952, color 0x4962b3b0d2180, color
  0x162cb30d3a00, color 0x5933cd50ba300, color 0x133cb30ba180, color 0x42c0d4b493d82, color 0x393cb30d2100, color
  0x38e3cb30d2180, color 0x2961cb30d2380, color 0x4290dcb4c3d02, color 0x1ac0d43493802, color 0x4513cb30ba100,
  color 0x4163cb30ba180, color 0x5ac0d43493802, color 0x2ac0d43493802, color 0x4133cd28ba300], branch [color
  0x3b40d2d213c82, color 0x2410830509a01, color 0x2e40d43493d82, color 0x2163c330d2480, color 0x1b150b1304a01,
  color 0xe10d2b4c3d82, skip 7, skip 7, color 0x2b58d41c13c82, color 0x21643b30c2580, color 0x2b40d28993c82,
  color 0x64150b5481a01, color 0x41950b6184a01, color 0x4150b1884a01, color 0x42b8d2b494582, color
  0x3b40d01c96582, color 0x410d35589a01, color 0x963c330d4a00, skip 1952, color 0x4942bb30d2180, color
  0x142cb30d3a00, color 0x13082c829c203, color 0x133c330d2180, color 0x4e140b1501a01, color 0x593cb30c2100, color
  0x3963c330d2180, color 0x36092e1298203, color 0x1940d2b54bd82, color 0x2b40d41c93802, color 0x4593cb30c2100,
  color 0x4343cb10d2180, color 0x4163cb30d4200, color 0xc15636009a01, color 0x5338da8415482], branch [color
  0x3ac0d43213d82, color 0x3ac0d43194d82, color 0x3e136214b0d01, color 0x164bb530da480, color 0x1e10bb1309a01,
  color 0x4310e21309d01, skip 7, skip 7, skip 7, color 0x6613611530981, color 0x2ac0d40993d82, color
  0x56136214b0d01, color 0x41958b11a4d01, color 0x610e2150c981, color 0x4e10ba1589d01, color 0x1ab8d03416582,
  color 0x610e21589d01, skip 1952, color 0x4ce2bb30d2180, color 0x4e2cb30d3a00, color 0x144b0a1531e01, color
  0x634bb30ca180, color 0x614bb30ca100, color 0x3ce3cb30d2180, color 0x42c0d43493d82, color 0x1b10e21309d01,
  color 0x1ac0d43493802, color 0x4614bb30ca100, color 0x44e3cb10d2180, color 0x2610e21509a81, color
  0xe13621009d01, color 0x52b8d43415802], branch [color 0x12c0ac5213d82, color 0x5590e11309d01, color
  0xb90d2d243d82, skip 7, skip 7, skip 7, skip 7, color 0x2bc0d28993d82, color 0x32c0d45213d82, color
  0x284092d203d82, color 0x54b0a5895181, color 0x2ab8c4ba15582, color 0x1ab8d03a14582, color 0x2538d2bc94582,
  color 0x9e3b430d4a00, skip 1952, color 0x4d62bb30d2180, color 0x561cb30d3a00, color 0x9b3cc515a300, color
  0x533cb30d2180, color 0x2bc0d45213d82, color 0x561bb30d2100, color 0x38e3b4310a180, color 0xbc0d2b213d82, color
  0x4390d2d243d82, color 0xdcb623909d01, color 0x4561bb30d2100, color 0x4563cb30d2180, color 0x2ac0d45213802,
  color 0x2bc0d2d213802, color 0x4531bc28d2300], branch [color 0x1ce1bb30d2480, color 0x1a10bb0309a01, color
  0x5390e20309d01, color 0x4390e20309d01, skip 7, skip 7, skip 7, skip 7, skip 7, color 0x5390e20489d01, color
  0x23930a01b4d01, color 0x1bcb0a0091d01, color 0x4d10ba0389d01, color 0x1ab8d03c14d82, color 0x43cb0a0591d01,
  color 0xce1bb30cc200, color 0x5ce2bb30d2180, color 0x5861cb30d3a00, color 0x1bcc0b0512601, color
  0x13cb0a0531e01, color 0x20a1b13b08404, color 0xd22313b29c04, color 0x4b930a0531a81, color 0x1b90e20309d01,
  color 0x1ac0d28193d82, color 0x44e1bb30d2100, color 0x2ac0d40193d82, color 0xbcb0a0511a81, color
  0x2bc0d28194d82, color 0x13cb0a0591d01], branch [color 0x1ce1bb30d2480, color 0x5a492e1298203, color
  0x2b90e21309d01, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, color 0x2858d2e413d82, color 0x3930a18b4d01,
  color 0x2ab8e43c15582, color 0x1ab8e03c15582, color 0x22b8e43c15582, color 0x4ce1b0b0d3a00, skip 1952, color
  0x2e1bb30d4200, color 0x124bac9298203, color 0x1b3cb30d2180, color 0x4390e21489d01, color 0x4e1bb30d2100, color
  0xac0d43493d82, color 0x5e492a1218603, color 0x1ac0d40493d82, color 0x44e1bb30d2100, color 0x41e3cb30d2180,
  color 0x2ad8d40413d82, color 0x2e40d28493d82, color 0x52b8dc3c15002], branch [color 0x1961bb30d2480, color
  0x1a90ac3403d82, color 0x54130a11b4d01, color 0xa90d2b403d82, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7,
  skip 7, color 0x4118a18b4d01, color 0x2ab892b405582, color 0x1ab812b405582, color 0x22b892b405582, color
  0x961bb30cc200, skip 1952, color 0x4962bb30d2180, color 0x52c012b483d82, color 0x133cb30d2180, color
  0x1c130a11b4d01, color 0x4811bb30d2100, color 0x3963cb30d2180, color 0x4290d2b483d82, color 0xc130a39b4d01,
  color 0x4161bb30d2100, color 0x4163cb30d2180, color 0x2858d2b413802, color 0x9cb0a6011d01, color
  0x5038d2b494002], branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, color
  0x2a653b30d2480, color 0x2a63b530da480, color 0x1263b528da480, color 0xca4bb30cc200, skip 1952, color
  0x4a62bb30d2180, color 0x4a2cb30d3a00, color 0xa33cd515a300, color 0x233cb30d2180, color 0x6263b530da480, color
  0x263cb30d2100, color 0x38e3cb310a180, color 0x2163b530da480, color 0x29e1bb30d2480, color 0x263b530da480,
  color 0x4263cb30d2100, color 0x4263cb30d2180, color 0x534e2ba298583, color 0x5b4e2bc298203, color
  0x4233cd28da300], branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, color
  0x2838a81c15582, color 0x190bb5309a01, color 0x1dc82c82e5a03, skip 1952, color 0x4a62bb30d2180, color
  0x2832513c8d984, color 0x14482c829c203, color 0x2353b30d2180, color 0x4190bb1309a01, color 0x2653b30d2100,
  color 0x3a53cb310a180, color 0x59254b30d3a00, color 0x35c92e1298203, color 0x2928d41c13802, color
  0x42653b30d2100, color 0x42653b30d2180, color 0x11c8ba2309a81, color 0x2928d28413d82, color 0x2938ac0415582],
  branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, color 0x510e21309d01,
  color 0xe24bb30cc200, skip 1952, color 0x6262cb30d3980, color 0x622cb30d3a00, color 0x633cb30d2180, color
  0x263cb30d4100, color 0x3a63cb30d4180, color 0x4990e2130ca81, color 0x3249429298203, color 0x4190e2130bd01,
  color 0x4263cb30dd100, color 0x4263cb30d4180, color 0x2190e2130ca81, color 0xd13621009d01, color
  0x55b8d00416582], branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip
  7, color 0x8a4bb314c200, skip 1952, color 0x48e2bb3152180, color 0xa2cb3153a00, color 0x144baca298583, color
  0x4c10e21309d01, color 0x3863cb30d2100, color 0x2890d2b463d82, color 0x54c4a91930085, color 0x1890d28463d82,
  color 0xb10aa2d09b01, color 0x40e3cb3152180, color 0x2890d28463d82, color 0x28c0d2e493802, color
  0x50b8e28415582], skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip
  7, branch [skip 1569, color 0x48e2bb30d2180, skip 483, color 0xe4bb30ca100, color 0x3a63b0b0cc180, color
  0x28e1bb30cc200, color 0x30a4bb38cc200, skip 7, skip 7, skip 7, skip 7], skip 1952, branch [skip 1663, color
  0x3ce2bb30d2180, color 0x3e2b1b0d2100, color 0xac0d43493d82, color 0x34e2bb38d2180, skip 7, skip 7, skip 7,
  skip 7], branch [skip 1665, color 0x3062c9b0d3a00, color 0x6062cb30d3a00, color 0x4862bb30d2100, color
  0x2862bb30d2180, color 0x3022bb38d4200, skip 7, skip 7, skip 7, skip 7], branch [color 0x5b3cb30d2100, color
  0x3b63b0b0d2180, color 0x35e3cb38d4200, color 0x314bac9298203, skip 7, skip 7, skip 7, skip 7], branch [color
  0x6033cb30d2180, color 0x3833c9b0d2100, color 0x3063cb38d2180, color 0x3832bb30d2180, skip 7, skip 7, skip 7,
  skip 7], branch [color 0xe63cb30d2100, color 0x3e63cb30d2180, color 0xc940b1521a81, color 0xc13621009d01, color
  0x52b8d40416582], branch [skip 7, color 0x3863b1b0d2100, color 0x2490b20509a81, color 0x3862bb30d2100, color
  0x4033cb28d2100], branch [skip 7, skip 7, color 0x1be3b1b0d4200, color 0x3ae2bb30d2180, color 0x43b3cb28d2180],
  branch [skip 7, skip 7, skip 7, color 0xc93626009a81, color 0x4363cb28d4200], branch [skip 7, skip 7, skip 7,
  skip 7, color 0x52b8dabc15002], branch [skip 7, skip 7, skip 7, skip 7, skip 7], skip 7, skip 7, skip 7, skip
  7, skip 7, skip 7]

private def part52_140_8 (α : Type) (skip color : Nat → α) (branch : List α → α) : α :=
  branch [skip 784, skip 784, branch [color 0x53c0e3030d201, color 0x2bc0e20309501, color 0x33c3620490d01, skip
  784, skip 784, skip 784, skip 784, skip 784, skip 784, skip 784, color 0x28b1ad5132480, skip 784, color
  0x1ab8b053e4582, skip 784, color 0x43c36204b0d01, color 0x13c36204b0d01, color 0x48a9cd5133a00, skip 784, color
  0x28b3cad1b2100, color 0xb1cad133a00, color 0x5ca9b8d15a300, color 0x60b3cad1b2100, color 0xb3cad132180, color
  0x3529cb310ba00, skip 784, skip 784, color 0x53c30a04b5601, skip 784, skip 784, skip 784, skip 784, skip 784,
  color 0x40a9bd515a300], branch [color 0x51c0bb030d201, color 0x51c0e20309501, color 0x12cd62b083d82, skip 784,
  skip 784, skip 784, skip 784, skip 784, skip 784, skip 784, color 0x2831ad5132480, skip 784, color
  0x1ab852b384582, skip 784, color 0x5461c205b0d01, color 0x11c36205b0d01, color 0x4831cad133a00, skip 784, color
  0x2833cad1b2100, color 0x6033cad132180, color 0x5829bd515a300, color 0x6033cad1b2100, color 0x312b85305a180,
  color 0x3029cb30dba00, skip 784, skip 784, color 0x52c0d2b483d82, skip 784, skip 784, skip 784, skip 784, skip
  784, color 0x4029bd515a300], branch [skip 784, skip 784, skip 784, skip 784, color 0x55324aa133d80, color
  0x6540bb030d201, color 0x5540bb030d201, color 0x4540bb030d201, skip 1044, color 0x3d40bb030d201, color
  0x1c0bb5b09a01, color 0x4540bb030d201, color 0x1540bb030d201, color 0x4d2bcb315c200, color 0x2253cb355a900,
  color 0x4a2abb355a100, color 0x4a353ad132180, color 0x52acb315ba00, color 0x5a2bcd515a300, color
  0x322bcb355a100, color 0x2353ad132180, color 0x352bcb30dc200, color 0x1d40bb0309201, color 0x4a353ab932180,
  color 0x5d33cd3932a00, color 0x4a31bd3932280, color 0x4540bb030d201, color 0x422bcb355a100, color
  0x42353ad132180, color 0x2540ba030d281, color 0xd463b030d201, color 0x4523caa95c300], branch [skip 784, skip
  784, skip 784, skip 784, skip 784, color 0x4500e3130a501, color 0x5540e20309501, color 0x4540e20309501, color
  0x5ab3ad5132480, color 0x4d40ba0309501, color 0x2980e25b09501, color 0x4540e20309501, color 0x1540e20309501,
  color 0x5a2cb5314ba00, color 0x3540e20309281, color 0x2a33cad5b4100, color 0x622acd5133980, color
  0x233cad134200, color 0x6323cad15c300, color 0x5b2382d134180, color 0x5a33cd50b2a00, color 0x3a33cd5132980,
  color 0x6233cd3932a00, color 0x49b3cd3932280, color 0x4540e20309501, color 0xb40e20509301, color
  0x4233cd5132980, color 0x2540e20309281, color 0xd03621030d01, color 0x4323caa95c300], branch [skip 784, skip
  784, skip 784, skip 784, skip 784, skip 784, color 0x45436204b0d01, color 0x292e545083d82, color
  0x2ca3855132c80, color 0x4c00ba5b0e501, color 0x18a8d054e3d82, color 0x4028e25b09d01, color 0x4343620590d01,
  color 0x4833c8d132a00, color 0x3450e2030ca81, color 0x5833cd5132280, color 0x6033cad132180, color
  0x33cad134200, color 0x5b2380d15ab00, color 0x632382d15c300, color 0x302bcb310c200, color 0x48a8d454e3b02,
  color 0x2940d2b48bd82, color 0x4831bd3932280, color 0x18a8d404e3b02, color 0xb40aa050e301, color
  0x4033cad132180, color 0xc55630320a81, color 0x28a8d45163802, color 0x432382a95c300], branch [skip 784, skip
  784, skip 784, skip 784, skip 784, skip 784, skip 784, color 0x4a1254c309b84, color 0x2933ad50b2480, color
  0x4b433a0590d01, color 0x23dba90a98203, color 0x13430a0591d01, color 0x5363420590d01, color 0x92cb530cba00,
  color 0x2153cb30d2900, color 0x2933cad0b2100, color 0x6133cad0b2180, color 0x133cad0b4200, color
  0x5923cad0dc300, color 0x6133cad0b2100, color 0x133cad0b2180, color 0x1940e20309501, color 0x4933ad38b2180,
  color 0x4931bd38b2280, color 0x422511309b84, color 0x4133cad0b2100, color 0x4133cad0b2180, color
  0xb43620510a81, color 0xb03626010d01, color 0x4123caa8dc300], skip 784, skip 784, skip 784, skip 784, skip 784,
  skip 784, skip 784, skip 784, branch [color 0x4ab3cd5132a00, color 0x22d3cb34d2900, color 0x5ab2bd54b2100,
  color 0x4ab2bd5132180, color 0x2b2cd5133a00, color 0x5acbad515a300, color 0x634bad2cb2100, color
  0x4b4b82a932180, color 0x32cbb530daa00, color 0x62b3ad3932480, color 0x4ab3ad3932180, color 0x639ba92298503,
  color 0x2ab1ad3932480, color 0x4aa3cd395ab00, color 0x42b3ad0132480, color 0x42b3ad54b2100, color
  0x42b3ad5132180, color 0x59b3cd5132a00, color 0xdc30a0536181], skip 784, branch [color 0x5aacbb3148200, color
  0x29c8d05493d82, color 0x4ab3ad05b2100, color 0x4ab3ad0132180, color 0x2b3ad5130200, color 0x62abcd015a300,
  color 0x583382a932180, color 0x5b33caa8b0200, color 0x18ab94a298583, color 0x3ab3ad0132180, color
  0x41a2533b09184, color 0x3ab1bd0132280, color 0xc22533189384, color 0xac0e2050bb01, color 0x42b3ad0132180,
  color 0x2828d454db802, color 0x62a4b11d58085], skip 784, branch [color 0x4ab3855132a00, skip 784, color
  0x493382d2b2100, color 0x4aaa855132180, color 0x2aa855133a00, color 0x5aab85515a300, color 0x2ab95515a300,
  color 0x312b8550db200, skip 784, skip 784, skip 784, color 0x4ab1853932280, color 0x32382a95c300, skip 784,
  skip 784, skip 784, skip 784], branch [color 0x9abb530cc200, skip 784, color 0x29b3caa8b2100, color
  0x61b3caa8b2180, color 0x1b2cd28b3a00, color 0x59abcd50da300, color 0x61b3caa8b2100, color 0x1b3caa8b2180, skip
  784, skip 784, skip 784, color 0x49b1bd38b2280, color 0x49436205b0d01, skip 784, skip 784, skip 784, skip 784],
  branch [skip 1569, color 0x622ab5314b980, color 0x632cb5314ba00, color 0x22cbb314c180, skip 495, color
  0x2cb1bd3932a00, color 0x34abcd395b200, color 0x44b3cad130a00, skip 503, color 0x24b3cd5132280, color
  0x432bb5314c200], skip 784, branch [skip 1567, skip 1952, skip 1952, color 0x65b3cd3932280, color
  0x4daabd3932180, color 0x15b3cd3932a00, color 0x35a3cd395b280, color 0x45b3cd0132280, color 0x42b392d132180,
  color 0x2040b6050a281, color 0x35b3cad2b2100], branch [skip 1663, color 0x34aabd5132180, color 0x34aabb30da180,
  skip 784, color 0x930d2d4b3d82, color 0x3623cab934180, color 0x4633ca8132180, color 0x4633cad132180, color
  0x1e2ac9d133a00, color 0x3633caa932180], branch [skip 1665, color 0x6033cad134200, color 0x183382d134200, skip
  784, skip 784, color 0x302acd5133a00, color 0x4033cd0132a00, color 0x4033cd5132a00, color 0x402abd5132180,
  color 0x3032cd2933a00], branch [skip 784, skip 784, color 0x4b31bd3932280, color 0xc2bcd515a300, color
  0x4333cad132180, color 0x342bcd515b200, color 0x3c3521e242806], branch [skip 784, skip 784, skip 784, color
  0x2e33cab9b2100, color 0x462bcd015a300, color 0x463392d132180, color 0x342bcd515b200, color 0x6040e20509b01],
  branch [skip 784, skip 784, color 0x2833cab932180, skip 784, skip 784, color 0x1b2b81b15c200, color
  0x84362060d581], branch [skip 784, skip 784, color 0x3b29cb30dba00, skip 784, skip 784, skip 784, color
  0x2333cd50da280], skip 784, skip 784, skip 784, branch [skip 784, skip 784, skip 784, skip 784, color
  0x34b1bd3932280], branch [skip 784, skip 784, skip 784, skip 784, color 0x3b224d5133a80], skip 784, skip 784,
  skip 784, skip 784, skip 784, branch []]

private def part52_140_9 (α : Type) (skip color : Nat → α) (branch : List α → α) : α :=
  branch [branch [color 0x5238bb030d201, color 0x53b0e20309501, color 0x4538e3030a501, skip 7, color
  0x32b8c2d1dbc82, color 0x444a513b09c04, color 0x2cb8d28993d82, color 0x13e60b053a181, color 0x53e60b04ba501,
  color 0x63a8d43184d82, color 0x5be30a00b5181, color 0x4d38bb038a501, color 0x28b4b11d58085, color
  0x60e6491930085, color 0x453b0e05b2501, color 0x153b0e05b2501, color 0x4c91b5315ba00, color 0x2153cb31bc100,
  color 0x5c92b5313a180, color 0x491b5315ba00, color 0x5c91bd515a300, color 0x6133b551ba100, color
  0x349385313a180, color 0x3491b530bc200, color 0x6391cd5132380, color 0x3c93b5315a180, color 0x3391cd5132380,
  color 0xb4b11d5a085, color 0x4133b551ba100, color 0x4493b5313a180, color 0xbe3620530a81, color 0xd3b626030d01,
  color 0x4491bd295a300], branch [color 0x12b8d454b3982, color 0x2be36214b0d01, color 0x53b0e20309d01, skip 7,
  color 0x3328c4d4e3d82, color 0x1ab8d454b3d82, color 0x2ab8d40c93d82, color 0x13e3621cb0d01, color
  0x63e32a2cb0d01, color 0x6328d45483d82, color 0x3e0e25c8d181, color 0x2ab8d4d3b4582, color 0x1ab8d053b4582,
  color 0x3ab8d48cb4582, color 0x43b625cb0d01, color 0x13e3625cb0d01, color 0x4c91b0b15ba00, color
  0x20d3cb31bc100, color 0x48b2b551ba100, color 0x91cb315ba00, color 0x5891cd513a300, color 0x60b3b551ba100,
  color 0x93cb313a180, color 0x3511cb310ba00, color 0xb91cd5132380, color 0xbbcb31da100, color 0x3091cd5132380,
  color 0x1ab8d454b3802, color 0x44b3b509ba100, color 0x4093cb313a180, color 0x2ab8d434db802, color
  0x2e28d454b3802, color 0x4091cd293a300], branch [skip 7, color 0x3128ac54db982, color 0x1928ac34db982, color
  0x2918d28c93d82, color 0x3d124c2133d80, color 0x5db82e029d203, color 0x6360bb548e201, color 0x4530be630d201,
  color 0x52153b295a480, color 0x3d60bb5b0d201, color 0x34251398dc84, color 0x465635338a01, color
  0x1560bb5b0d201, color 0x4d13cb313c200, color 0x2253cb353c100, color 0x3db82e029d203, color 0x2a13cb313a180,
  color 0x512cb315ba00, color 0x5a13cd513a300, color 0x6213cd513a300, color 0x213cb313a180, color
  0x3513cb30bc200, color 0x62154b315a380, color 0x23bcb355a100, color 0x5a13cb313a180, color 0x2a11cd5132380,
  color 0xa66091cb0405, color 0x14c2510309e04, color 0x4213cb313a180, color 0xd30e2233d281, color 0xd333e600d201,
  color 0x4213cd293a300], branch [skip 7, color 0x54362ba298583, color 0x255d8b1363d01, color 0x643bc2a298583,
  color 0x1530e26309181, color 0x43bc2da9d203, color 0x5530e26309501, color 0x4561e31320d01, color
  0x5a93b5313a480, color 0x4d30ba5b09501, color 0x29b0e25b09501, color 0x530e25b09501, color 0x1530e25b09501,
  color 0x4a13cb313c200, color 0x1253cb313c200, color 0x4a62bd55b4100, color 0x4a12b5315b980, color
  0x212cb315ba00, color 0x6313cd513a300, color 0x213cb313c180, color 0x3213cd50bb200, color 0x5360e20509301,
  color 0x3a13cd515b180, color 0x4992cd5132380, color 0xd340a1363d01, color 0xb60e2150ab01, color
  0x4213cd513b180, color 0x542e2ba298583, color 0xd63621030d01, color 0x4313cd293a300], branch [skip 7, color
  0x4530820309d01, color 0x21dd8b0363d01, color 0x5928d40c93d82, color 0x11b60a033d181, color 0x60bbae5a98203,
  color 0x55360a0339d01, color 0x45636201b0d01, color 0x59b30a00bd181, color 0x4d30ba0309d01, color
  0xb3bae2298583, color 0x4530e20309d01, color 0x1530e20309d01, color 0x4a13cd513b200, color 0x6213cb313c200,
  color 0x360e20509b01, color 0x6212cb315b980, color 0x212cb315ba00, color 0x5b13cd513a300, color
  0x3013cd313a180, color 0x3213cd50bb200, color 0x49b40a0339501, color 0x3a13cd515b180, color 0x2a11cd515b380,
  color 0xd340a0339d01, color 0xb60e20509b01, color 0x4213cd513b180, color 0xd350a0339a81, color 0x9b3626038d01,
  color 0x4313cd293a300], branch [skip 7, color 0x312d6450dbc82, color 0x18a8d434e3d82, color 0x2931b4bb09404,
  color 0x1435626338981, color 0x6460ab2b0a501, color 0x54336264b8d01, color 0x4431e26338d01, color
  0x4330a58bd181, color 0x4c30ba5b0e501, color 0x18a8d034e3d82, color 0x392d0cb0e4582, color 0x392d64b0c3d82,
  color 0x3128d4348bd82, color 0x1931b4bb09404, color 0x18a8d43163d82, color 0x28a8d4b13c582, color
  0x2900d2b48bd82, color 0x5b13c8d13a300, color 0x6313cd513a300, color 0x3093cd513b200, color 0x1c34621338d01,
  color 0x40a8d434e3d82, color 0x40a8d43163d82, color 0x18a8d434e3802, color 0xb60aa2d0e301, color
  0xc35625338d81, color 0x5928d4348b802, color 0xc33626038d01, color 0x4313cd293a300], skip 7, branch [color
  0x5628d4325bc82, color 0x2b28d409dbc82, color 0x2e28c4d4b3d82, color 0x1b13c3293a480, color 0xbb62ba298583,
  color 0xca513b29c04, color 0x232cd450cbd82, color 0x4993c5513b200, color 0x11d3cb313c200, color
  0x2b28d451dbc82, color 0x4b92b3b142180, color 0x192cb3143a00, color 0x5993c5513a300, color 0x6193c5513a300,
  color 0x613c3313a180, color 0x3193c550bb200, color 0x3328d4d4dbc02, color 0x546082050e301, color
  0x4e13c3313a180, color 0x2b11cb1942380, color 0x51e60914d8305, color 0x1b28c4d4db802, color 0x2b28c48cdb802,
  color 0x4613cb313a180, color 0x2e28c4b4db802, color 0x4193c5293a300], branch [color 0x13db626530981, color
  0x5d3bae0a98203, color 0x53db6264b0d01, color 0x1b13b5293a480, color 0x4d3bae0a98203, color 0xd3bae2298583,
  color 0x53bae0a98203, color 0x11d3cb313c200, color 0x553bae0a98203, color 0x6192cb313a180, color
  0x192b5314ba00, color 0x5994bd514a300, color 0x6194bd514a300, color 0x193cb313a180, color 0x3193cb30bc200,
  color 0x6194b5314a380, color 0x194b5314a380, skip 1359, color 0x2b91cb195a380, color 0x3194b5514a380, color
  0x29a8d40cda002, color 0x4193cb313a180, color 0xbdb626030d01, color 0x4194bd294a300], branch [color
  0x5628d40a13d82, color 0x2e2e543490d82, color 0x1d13b5293a480, color 0x2ba8c48c95582, color 0x1ba8d00c94582,
  color 0x23ad0cb094582, skip 1265, color 0x563bae2298583, color 0x6392cb3152180, color 0x392cb3154200, color
  0x5b13cd5138b00, color 0x6313cd513a300, color 0x393cb3152180, color 0x3093cb30bc200, color 0x663bc2a298583,
  color 0x38662ba2c9d83, skip 1359, color 0x2b11cb1952380, color 0x529e4914b0085, color 0x563bac8a98203, color
  0x4393cb3152180, color 0x2e2e543490802, color 0x4313cd293a300], branch [color 0x49633a5d30981, color
  0x383e298ae0203, color 0x1963625d30981, color 0x163525d30981, color 0x3d28d4b243d82, color 0x4d13cb313c200,
  color 0x23d24b345b900, color 0x4a32b4543a100, color 0x4a12b4313a180, color 0x392b4315ba00, color
  0x5a13cc513a300, color 0x6233b4543a100, color 0x213b4313a180, color 0x3513cb30bc200, color 0x65124b315c380,
  color 0x3b24c543b100, color 0x3b9234315b980, color 0x2a11cc5132380, color 0x35124c215b380, color
  0x183bac8a98203, color 0x40b3b4543a100, color 0x5a13b4313a180, color 0x5c13cd513b200, color 0x4213cc293a300],
  branch [color 0x6650b58ba181, color 0x4dbbae2298583, color 0x3dbd2e0a98203, color 0x3dbba8301d203, color
  0x3aa8d489c3d82, color 0x4a13cb3138a00, color 0x5893cb313c200, color 0x5892cb313a180, color 0x92cb315ba00,
  color 0x5b924d5138b00, color 0x6093cd513a300, color 0x93cb313a180, color 0x3213cd50bb200, color
  0x63924d5130b80, color 0x924d515b380, color 0x38924d5133980, color 0x2891cd5132380, color 0x30924d215b380,
  color 0x25bbac8a98583, color 0x4093cb313a180, color 0xaa8d431db802, color 0x4093cd293a300], branch [color
  0x6635254b0981, color 0x22a8c4d4b3d82, color 0x56630a5cb3d01, color 0x56630a5cb1d01, color 0x1563625cb0d01,
  color 0x4d13cb313c200, color 0x1553cb313c200, color 0x5060e5548a301, color 0x392cb315ba00, color
  0x5b924d515bb00, color 0x639215515bb00, color 0x513cb313a180, color 0x3113cd50bb200, color 0x63924d515b380,
  color 0x39215515b380, color 0x4b9235315b980, color 0x2b91cd5132380, color 0x33924d215b380, color
  0x1aa8d454b3802, color 0x10e65254b8b01, color 0x20e35254b0a81, color 0x45124ba95c300], branch [color
  0x1b923d2934480, color 0x2e28c4b483d82, color 0x1e28543483d82, color 0x5e28d40c83d82, color 0x2628d43483d82,
  color 0x4a13cd513b200, color 0x1253cb313c200, color 0x2e28d43183d82, color 0x6392cbd132180, color
  0x5b924d515bb00, color 0x63924d515bb00, color 0x33924d305b980, color 0x3213cd50bb200, color 0x63924d515b380,
  color 0x3924d515b380, color 0x3b924d5133980, color 0x2b91cd1932380, color 0x33924d215b380, color
  0x1828d434db802, color 0x2828d40cdb802, color 0x43924d5133980, color 0x43924d295bb00], branch [color
  0x405b0a18b5281, color 0x3060e25d0c981, color 0x25e0e2180d301, color 0x63621cb0d01, color 0x18630a18b5281,
  color 0x5b13b5293a480, color 0x6313b5293a480, color 0x313b5293a180, color 0x10630a18b5281, color
  0x40630a10b5181, color 0x55e56080bb181, color 0x5863621db0d01, color 0x503b0a58b5181, color 0x4863621db0d01,
  color 0x4063621d33881, color 0x860e21d8d301, color 0x4133b52c92180, color 0x5993cd293b200, color
  0xde3621830d01], branch [color 0x4d13cd293b200, color 0x22d3cb353c100, color 0x24e0ba580d301, color
  0x2a93cb313a180, color 0x2954b315ba00, color 0x5d13cd293a300, color 0x6333cd2d3a100, color 0x313cb293a180,
  color 0x3513cd28bb200, color 0x62954b315a380, color 0x2bbcb355a100, color 0x3a93cb315a180, color
  0x4d11cd2932380, color 0x32954b515a380, color 0x24bbac8a98583, color 0xce0ba5d0e301, color 0x4293cb313a180,
  color 0x6193cd293b200, color 0xce33a5830d01], branch [color 0x4a93cb313c200, color 0x12d3cb313c200, color
  0x4ab3b555ba100, color 0x2a93cb313a180, color 0x293cd513b200, color 0x6313cd293a300, color 0x5813cb293a180,
  color 0x3293cd50bb200, color 0x23be428a98583, color 0x18e62ba298583, color 0x3a93cb315a180, color
  0x2a91cd5132380, color 0x59662b8a98203, color 0xae0e25d0bb01, color 0x4293cb313a180, color 0x1828d434db802,
  color 0x5c3bae0a98203], branch [color 0x39c2513b08184, color 0xba8d48c94582, color 0x33bbae2298583, color
  0x13a8d38cb4582, color 0x284254bb09184, color 0x5b13cd2938b00, color 0x313cb293a180, color 0x3093cd293b200,
  color 0x4dab20bad8108, color 0x5060e25d09b01, color 0x43a8d48cbc582, color 0x5666491930085, color
  0x561c894958305, color 0x20bbacc298583, color 0x2ba8d48cbc002, color 0xda8d434db802, color 0x15ada13ad8308],
  branch [color 0x4a93cd513b200, color 0x12d3cb313c200, color 0x4933b552ba100, color 0x6292cb313a180, color
  0x292cb315ba00, color 0x5b13cd293a300, color 0x631395293a300, color 0x3113cd28bb200, color 0x18636215b0d01,
  color 0x54656205b8b01, color 0x3a93cb315a180, color 0x2a91cb315a380, color 0x4833525d38e01, color
  0x203bac8a98583, color 0x860d25d0e301, color 0x863525d30a81, color 0xc63625830d01], branch [color
  0x993cb28bc200, color 0x21d3cb28bc100, color 0x49b2b528ba100, color 0x4992b528ba180, color 0x192cd28bb200,
  color 0x5993cd28ba300, color 0x61b3b528ba100, color 0x193cb28ba180, color 0x43a8d4b4c3d82, color
  0x1bbcb28da100, color 0x398bcb28da180, color 0x4991cd28b2380, color 0x43a8d4b4c3d82, color 0x29a8d4b4c3802,
  color 0x41b3b528ba100, color 0x4193cb28ba180, color 0x963625830d01], branch [skip 1569, skip 479, color
  0x3493cb313c200, skip 483, skip 1265, skip 495, color 0x2b91bb314c200, color 0x3493cd513b200, skip 1265, skip
  503, color 0xc5b626030a81, color 0x3493cb293c200], branch [skip 1632, color 0x5b13cb313c200, skip 1636, color
  0x613bcb3154200, skip 594, color 0x2939cb3153a00, color 0x3393cb3954200, color 0x153cb313c200, skip 1656, color
  0x5abbc64298203, color 0x4313cb293c200], branch [skip 1567, skip 1952, skip 1952, skip 1599, color
  0x2b92cbb932180, color 0x3592cd5132380, skip 1607, color 0x449293313a180, color 0x53bd2e4298203, color
  0x34b3b552ba100], branch [skip 1663, color 0x3612cb313a180, color 0x3612cb30ba180, color 0x3c92b5313a180, color
  0x612cbb932180, color 0x3612cbb932180, color 0x612cb313a180, color 0x4612cb313a180, color 0x1c92b1b15ba00,
  color 0x3492b5293a180], branch [skip 1665, color 0x3012cb315ba00, color 0x3012cd313a180, color 0x3812cd513b200,
  color 0x3812cd513b200, skip 689, color 0x2012cd513a300, color 0x4012cd513b200, color 0x4012cd513b200, color
  0x4012cb313a180, color 0x3012cd293b200], branch [color 0x593cd513a300, color 0x4b13b0b13a180, color
  0x2d91cd513a300, color 0xc13cd513a300, color 0x4593cb313a180, color 0x3413cd513b200, color 0x593bacc298203],
  branch [color 0x4e640a1539b01, color 0x3b13cb315a180, color 0x2e11cd513a300, color 0x413cd513a300, color
  0x431393313a180, color 0x3413cd513b200, color 0x5b3bae4298203], branch [color 0x6013cb313a180, color
  0x3813cb313a180, color 0x3812cb313a180, color 0x4013cb313a180, color 0x4013cb313a180, color 0x1813b1b13c200,
  color 0x2ca8d4353e002], branch [color 0x6313cd50bb200, color 0x33bcb30da100, skip 693, color 0x2b11cd50bb200,
  color 0x313cd50bb200, color 0x4313cd50bb200, color 0x4313cb30ba180, color 0x29a8d4b4c3802], branch [color
  0x623bacc298583, color 0x4613cb313a180, skip 625, color 0x9e3621030d01, color 0x4613cd293a300], branch [color
  0x4560e2050bb01, color 0x401393313a180, skip 626, color 0x59e62bc298203, color 0x4013cd293a300], branch [skip
  1359, skip 1359, skip 593, skip 1359, skip 1363], branch [color 0x291cd5132380, color 0x43b2b551ba100, color
  0x4392cb313a180, color 0x3a91cd1933a00, color 0x4391cd293a300], branch [color 0x15bbac8a98203, color
  0x65e62bc298203, color 0x4313cd3932180, color 0x3b13cd515b200, color 0xcb3626038d01], branch [], branch [],
  branch [], branch [], branch [], branch []]

private def part52_140_10 (α : Type) (skip color : Nat → α) (branch : List α → α) : α :=
  branch [branch [color 0x3b0d2d24bd82, color 0x1d3083030d201, color 0xbb0d2d263c82, skip 7, skip 7, color
  0x2ab0d41a5bc82, color 0x2bb0d28a13c82, color 0x2bb0d289cbd82, color 0x15c6535480a01, color 0x2830d2d203c82,
  color 0x5430e1885201, color 0x540bb5b85201, color 0x1ab0d03a4c582, color 0x3bb0d28a4c582, color
  0x2534d2b8cc582, color 0x540e3590d201, color 0x4d11cb3143a00, color 0x255c4b31c3900, color 0x4d5abb31c2100,
  color 0x4d12bb3142180, color 0x192cb3143a00, color 0x59943d5142300, color 0x355c3b31c2100, color
  0x5143b3142180, color 0x3159bd50c3200, color 0x1dc3611500a01, color 0x55c3b31c2100, color 0x5893cc3932180,
  color 0x1bb0d2d24bd82, color 0x193cd5132400, color 0x455c3b31c2100, color 0x45143b315a180, color
  0x4511cc1933a00, color 0xdc3626530801, color 0x41943d2942300], branch [color 0x1c91bb3142480, color
  0x5230830309201, color 0x423083030d201, skip 7, skip 7, color 0x224083050ba01, color 0x23c083050ca01, color
  0x2491bb3142580, color 0x524083048d201, color 0x23c1860530a01, color 0x243061d30a01, color 0x4a4083038d201,
  color 0x38312e0a9c203, color 0x3ab0d289cc582, color 0x4243050530a01, color 0x1243060530a01, color
  0x4d91cb3143a00, color 0x215bcb31d4100, color 0x5c92bb3142180, color 0x5811cb3143a00, color 0x1033ac929c203,
  color 0x315bcb31c2100, color 0x593cb3142180, color 0x3591cb30c3a00, color 0x1a40830509201, color
  0x3d93cb3142180, color 0x4a3083030d201, color 0x424083050ba01, color 0x415bcb31c2100, color 0x4593cb315a180,
  color 0x4491c3195ba00, color 0xa43066030a01, color 0x52b0d2b9cc002], branch [color 0x1891bb3142480, color
  0x2bc30e1485201, color 0x1bb083030d201, skip 7, skip 7, color 0x2ae0d41cb3d82, color 0x2ab0d40c93d82, color
  0x2091bb3142580, color 0x62452b2c80a01, color 0x439d636480a01, color 0x3c30e1885201, color 0x2ae0d433ce582,
  color 0x1ae0d033cc582, color 0x3ae0d48cb4582, color 0x43c3565480a01, color 0x3c3622490d01, color
  0x4c91b0b143a00, skip 2034, color 0x48dabb31c2100, color 0x91cb3143a00, color 0x4ae0d0354bd82, color
  0x30dbcb31c2100, color 0x93cb3142180, color 0x3491c330dba00, color 0x1be40b1485201, color 0xdbcb31c2100, color
  0x1c60d2b54bd82, color 0x2ae0d41cb3802, color 0x40dbcb31c2100, color 0x4093cb315a180, color 0x4091c3195ba00,
  color 0x3c5636480a01, color 0x52e0d403b6482], branch [skip 7, skip 7, color 0x1a13b53142480, color
  0x5213b53142480, color 0x215bc55432480, color 0xa13db3142480, color 0x3a12353143c80, color 0x4531e36300a01,
  color 0x2a153b3142480, color 0x2a13b53142480, color 0x2b12048189404, color 0x2a13b53142480, color
  0x1a13c328da480, color 0x4c93cd5143200, color 0x14dbcb3154200, color 0x5a5abb34c2100, color 0x4a12bb3142180,
  color 0x492cb3143a00, color 0x5a13cd5142300, color 0x6213cd5142300, color 0x213cb3142180, color
  0x3493cb30dc200, color 0x6213c3315a480, color 0x233cb3cc2100, color 0x3a13cb3142180, color 0x2991bb3142480,
  color 0x213b53142480, color 0x425bcb34c2100, color 0x4213cd5132180, color 0x4493c5515b200, color
  0x535636300a01, color 0x4213cd2942300], branch [skip 7, skip 7, color 0x25358b1303a01, color 0x2830d28c93d82,
  color 0x25943b3142580, color 0x65320b1302d01, color 0x6530d31306201, color 0x4531e31300a01, color
  0x5a93c3315a480, color 0x530bb1306201, color 0x29b50b1306201, color 0x4543561580a01, color 0x1530e22301501,
  color 0x4a13cb315c200, color 0x125bcb3154200, color 0x2340e2100d301, color 0x4d92bb3142180, color
  0x212cb3143a00, color 0x6540b21301d01, color 0x593cb3142180, color 0x3213cb30dc200, color 0x34c0830309201,
  color 0x3d93cb3142180, color 0x54b0e2130d001, color 0xd340b1303a01, color 0xd30e31302a01, color
  0x4593cb315a180, color 0x4213cb315c200, color 0xd430a1036501, color 0x143046049aa03], branch [skip 7, skip 7,
  color 0x21b083030ba01, color 0x530e22309d01, color 0x22144b3143d80, color 0x6530830309a01, color
  0x51b083030d201, color 0x41b083030d201, color 0x1d430605b0a01, color 0x49b083030d201, color 0x3c302e0298a03,
  color 0x41c3050530a01, color 0x11b083030d201, color 0x4a13cb315c200, color 0x6213cb3154200, color
  0x51b083030e201, color 0x6212cb3143980, color 0x212cb3143a00, color 0x6530830309a01, color 0x213cb315c180,
  color 0x3213cb30dc200, color 0x41b0830309201, color 0x3a13cb315c180, color 0x51b083030d201, color
  0x9b403030ba01, color 0x9b083030d201, color 0x4213cb315c180, color 0x4213cb315c200, color 0xd35030309a01, color
  0x10b3ae4298203], branch [skip 7, skip 7, color 0x29356418dbc82, color 0x29650ab0dbc82, color 0x14360b1b05201,
  color 0x64352b2b00a01, color 0x4343565480a01, color 0x4431e36300a01, color 0x3430e1885201, color
  0x2964c2b0cbd82, color 0x3934d018cc582, color 0x39648ab0cc582, color 0x1343622580d01, color 0x310cd2b0cbd82,
  color 0x290cd2b0cbd82, color 0x18e0d2b14bd82, color 0x28e0d4313e482, color 0x290d62b083c82, color
  0x5064d2b0cbd82, color 0x2164d2b0cbd82, color 0x3093cb315c200, color 0x1c340b1305201, color 0x346083030d201,
  color 0x2964d2b0cbd82, color 0x3134d298cb802, color 0xc30ab2b05201, color 0xc35635300a01, color 0xc350a2306281,
  color 0x435636300a01, color 0x5164d2b0cb802], skip 7, skip 7, branch [color 0x21943b3142580, color
  0x2e30d289dbc82, color 0x62450b5483a01, color 0x1b13b4a942580, color 0x5c0e22583d01, color 0xbb02e029da03,
  color 0x2436555b0a01, skip 2034, color 0x38b02e029d203, color 0x4992bb3142180, color 0x4812cb3143a00, color
  0x1ab0d01d5bc82, color 0x22b0d41d5bc82, color 0x193c3314a180, color 0x3193cb30dc200, color 0x1a640b1503a01,
  color 0x524083050ba01, skip 2128, color 0x5240e3380d201, color 0x5d302e0298a03, color 0x10c58a2503b01, color
  0x4194bb314a180, color 0xa4563600ba01, color 0x1bb0d2854c582], branch [color 0xd143b3142580, color
  0x32b0d28c93d82, color 0x1b13c32952480, color 0x4c33a2580d01, color 0x1ab0d00c93d82, color 0x22b50a8c93d82,
  color 0x4d13cb3140a00, color 0x12b0d28993c82, color 0x4d12bb3142180, color 0x512cb3143a00, color
  0x52b0d00c93d82, color 0x22b0d28d13c82, color 0x513cb3142180, color 0x3093cb30d4200, color 0x2ab0d40c93d82,
  color 0x5040e2250cb01, skip 2128, color 0x2ab0d28c93d82, color 0x1ab0d28d13c82, color 0x1ab0d28c93802, color
  0x4513cb315a180, color 0xe430a2034d01, color 0x52b0d28c93802], branch [color 0x5213cc2932580, color
  0x5a13cc2932580, color 0x1943626500981, color 0x2a143b3142580, color 0x1a13cc28b2580, color 0x4a143b3142580,
  color 0x2233cc5c53100, color 0x4a12bb3142580, color 0x4a12bb3142180, color 0x212bb3142580, color
  0x6143626500981, color 0x32143b3142580, color 0x2143b3142180, color 0x32143b30c2580, color 0x6213cc3932580,
  color 0x25bcc3c32100, color 0x4a143b3142180, color 0x2a11bc3932580, color 0x3213cc3932580, color
  0x213cb315a400, color 0x40943b3142580, color 0x5a143b3142180, color 0x2413cb3142580, color 0x3213cb295a400],
  branch [color 0x6430e1885201, color 0x2d30c289cbd82, color 0x3ab0d009cc582, color 0x4643565580a01, color
  0x1245636580a01, color 0x4a13cb3140a00, skip 2034, color 0x4892bb3142180, color 0x92cb3143a00, color
  0x4ab0d009cbd82, color 0x22b0d289cbd82, color 0x93cb3142180, color 0x3213cb30dc200, color 0x42b0d289cbd82,
  color 0x5643060530a01, color 0x3893cb3142180, color 0x42b0d289cbd82, color 0x1ab0d28d4bd82, color
  0x1ab0d289cb802, color 0x40923b315c180, color 0x4093cb315c200, color 0x52b0d289cb802], branch [color
  0x13b2432c93d80, color 0x6453b5480a01, color 0x3a302e0298a03, color 0x3633aa2298583, color 0x16450b5486201,
  color 0x4d13cb315c200, skip 2034, color 0x3640d3500e201, color 0x392cb3143a00, color 0x5664535480a01, color
  0x56450b5481a01, color 0x513cb3142180, color 0x355bcb3094200, color 0x1d460b1485201, color 0x55460304e0a01,
  color 0x3d13cb3142180, color 0x4e40d3500e201, color 0x4e350b5306201, color 0x40c6535480a01, color
  0x10c6535480a01, color 0x4513cb315c200, color 0x60c6535480a01], branch [color 0x1c30a2085181, color
  0x41e3b6500a01, color 0x3a80d0185c482, color 0x3ab0d28c84582, color 0x41b656530a01, color 0x4a13cb315c200, skip
  2034, color 0x2418e2200d301, color 0x58418a24b5001, color 0x5280d0305bc82, color 0x541d0a2601b01, color
  0x4a84d2b0bc582, color 0x3213cb30dc200, color 0x4e41e31500a01, color 0x541e030560a01, color 0x4280d2b4bc582,
  color 0x5418e3600d201, color 0x4c31e22300d01, color 0x40c1e36500a01, color 0x10c1e36500a01, color
  0x10c1d36500a01, color 0x60c1e22580d01], branch [color 0x40658b1885201, color 0x30430a1884a81, color
  0x30450b1886201, color 0x58430e1885201, color 0x418b18e5201, color 0x60640b1885201, color 0x1843609885201,
  color 0x313b1a942480, color 0x10430a1885281, color 0x48430a1085181, color 0x5043061d30a01, color
  0x2be0d4b4bc582, color 0x5043609885201, color 0x48430e1885201, color 0x8640b1883a01, color 0x840b61d85201,
  color 0x5933c32c92180, color 0x4193c3295a480, color 0x8460b1d85201], branch [color 0x4a954b3143a00, color
  0x1533cb2954200, color 0x5d5bcb32c2100, color 0x4d12bb2942180, color 0x512cb2943a00, color 0x1933ae2298483,
  color 0x3633cb2d42100, color 0x3153b2942180, color 0x32954b30c3a00, color 0x18643b1500a01, color
  0x2dbcb3542100, skip 2132, color 0x55c0ba4b8d001, color 0x5030bb4b05201, color 0x24b3ac8a98583, color
  0x42dbcb3542100, color 0x4133cb2d12180, color 0x61954b2943a00, color 0x4c63b6500a01], branch [color
  0x4a93cb315c200, color 0x12dbcb3154200, color 0x38b02e029c203, color 0x2a93cb3142180, color 0x293cb315c200,
  color 0x23b0d01d4c582, color 0x5813cb2942180, color 0x3293cb30dc200, color 0x60b3aca298583, color
  0x1bb02e0298a03, color 0x3a93cb3142180, color 0x60b12e1298203, color 0x59302e0298a03, color 0x43b02e0298a03,
  color 0x4293cb315a180, color 0x4193cb295c200, color 0x5bb02e0298a03], branch [color 0x39c2513b08184, color
  0xbb0d28c94582, color 0x2bb0d289cc582, color 0x13b0d28cbc582, color 0x2bb0d28c84582, color 0x4bb0d00d4c582,
  color 0x313cb2942180, color 0x6313cb28dc200, color 0x4664959930085, color 0x1bb3ae6298203, color
  0x43b0d28cbc582, color 0x9d181030dc04, color 0x1bb0d28d4c582, color 0x20b3acc298583, color 0x2bb0dc0cbd002,
  color 0x2bb0d28cdc002, color 0x3829201242e06], branch [color 0x4a93cb315c200, skip 2034, color 0x595bcb32c2100,
  color 0x4a92bb3142180, color 0x292cb3143a00, color 0x5464535580a01, color 0x5040b55589a01, color
  0x32dbcb3094200, color 0x1c64531500a01, color 0x544085050b201, color 0x3a93cb3142180, color 0x2a34d2b8cc582,
  color 0x4c35635300a01, color 0x8430d55b3a01, color 0x840e5558b201, color 0x4293cb315c200, color
  0x8435255b0801], branch [color 0x993cb28dc200, skip 2034, color 0x49b2bb28c2100, color 0x4992bb28c2180, color
  0x192cb28c3a00, color 0x6043622590d01, color 0x31b3cb28c2100, color 0x193cb28c2180, color 0x1840e3158d201,
  color 0x1b3cb28c2100, color 0x3993cb28c2180, color 0x50430a2595001, color 0x4843622590d01, color
  0x8430a2593d01, color 0x41b3cb28c2100, color 0x41b3cb2892180, color 0x843622510801], branch [skip 1569, color
  0x6212c3314b980, color 0x3493cb315c200, color 0x493c3315a180, color 0x493cb315c200, skip 1745, color
  0x2c91cb3143a00, color 0x3493cb395c200, color 0xc13c3315ca00, color 0x4214bb314c180, color 0x40c30e6035201,
  color 0x3493cb295c200], branch [skip 1632, skip 2034, skip 1636, skip 2034, skip 1648, skip 2034, skip 2034,
  skip 2034, skip 1656, skip 2034, skip 2034], branch [skip 1567, skip 1952, skip 1952, skip 1599, color
  0x2c92bb3142180, skip 1952, skip 1607, color 0x1492bb3142180, color 0x4492c3315ba00, skip 1960], branch [skip
  1663, color 0x3492bb3142180, color 0x3492bb30c2180, color 0x3c92bb3142180, color 0x492bb3142180, color
  0x3492bb3942180, color 0x492bb3142180, color 0x4492bb3142180, color 0x4492bb315a180, color 0x3492bb2942180],
  branch [skip 1665, color 0x3012cb3143a00, color 0x3012c9b143a00, color 0x6012cb3143a00, color 0x105acb3143a00,
  skip 1842, color 0x3012bb395c200, color 0x4012cb3143a00, color 0x4012cb3143a00, color 0x4012bb315a180, color
  0x3012cb2943a00], branch [color 0x54c086050b201, color 0x3b13b0b142180, skip 1695, color 0x2cb0d28d4b802, color
  0x4593cb315a180, color 0x4593cb315c200, skip 1703], branch [color 0x4e40b61501a01, color 0x3b13cb3142180, color
  0x3b5abb31c2100, color 0x3230d29d4b802, color 0x1313cb3142180, color 0x4313cb315c200, color 0xd45366009a01],
  branch [color 0x6013cb3142180, color 0x3813cb3142180, color 0x3812bb3142180, color 0x4013cb3142180, color
  0x4013cb3142180, color 0x4013c3315a180, color 0x2cb4d280bc582], branch [color 0x6313cb30dc200, color
  0x35bcb30c2100, skip 1846, color 0x2b11cb30c3a00, color 0x313cb30dc200, color 0x435bcb30c2100, color
  0x3433c190db200, color 0xe43626010a81], branch [color 0x6233acc298583, color 0x3e13cb3142180, skip 1777, color
  0x41c0e3100d201, color 0x1633c2a298583], branch [color 0x454083050ba01, color 0x385b933142180, skip 1778, color
  0xd4506600b201, color 0x11b3ae4298203], branch [skip 2128, skip 2128, skip 1745, skip 2128, skip 2132], branch
  [color 0x4540e3380d201, color 0x43dabb31c2100, color 0x3c92cb3142180, skip 1874, color 0x52b0d283cc582], branch
  [color 0x31b0d2854bd82, color 0x29b0d28d4b802, color 0x4313cb395a180, skip 1878, color 0x4b5636300a01], branch
  [], branch [], branch [], branch [], branch [], branch []]

private def part52_140_11 (α : Type) (skip color : Nat → α) (branch : List α → α) : α :=
  branch [branch [color 0x35e53913b0a01, color 0x1930e20309501, color 0xba8d43263d82, skip 7, skip 7, skip 7,
  color 0x2d38d28a14582, color 0xb942929d203, color 0x565b6114b0d01, color 0x2838d2b204582, color 0x55b0910b5181,
  color 0x4de33913b0d01, color 0x3a892e1098203, color 0x4ba512b09c04, color 0xb9429298203, color 0x3bd8d2b243d82,
  color 0x2564bb31cc100, color 0x4d62bb31ca100, color 0x6562bb314a180, color 0x1e2b4314ba00, color
  0x5931bc544a300, color 0x3564bb31ca100, color 0x564bb314a180, color 0x3161b430cba00, color 0x564bb31ca100,
  color 0x38e3b4314a180, color 0x58e12b9298203, color 0x22892b9098583, color 0x4564bb31ca100, color
  0x4564bb314a180, color 0xde3611520a81, color 0xe5b611030d01, color 0x4531bc294a300], branch [color
  0x1ce1bd5132480, color 0x3260bb0389201, color 0x43b0e20309501, skip 7, skip 7, skip 7, color 0x2cb8d28994582,
  color 0x13e0e20509181, color 0x53e0e20489501, color 0x2cb8d2b184582, color 0x3e0e3150a181, color
  0x4d60ba0389501, color 0x3a89429498203, color 0x3e0e21589d01, color 0x43e0e20589501, color 0x13e36205b0d01,
  color 0x4964bb31d2100, color 0x5ce2bb314a180, color 0x5861bb314c200, color 0x129bc294e0203, color
  0x3164bb31ca100, color 0x4ba8d431bcd82, color 0x34e1bb30cc200, color 0x4ba8d431bcd82, color 0x4bb0e20309501,
  color 0x2289429498583, color 0x4164bb31ca100, color 0x2ba8d3b1a4002, color 0xbe3620530a81, color
  0xbe3621030d01, color 0x129942c4e0203], branch [color 0x18c9bd5132480, color 0x53e0e3130d201, color
  0x1bb0e20309501, skip 7, skip 7, skip 7, color 0x2ad8d40c93d82, color 0x63e36114b0981, color 0x63e0aa2c89501,
  color 0x43e1e314a0d01, color 0x3e36214b0981, color 0x5be36214b0d01, color 0x5be36214b0d01, color
  0x3ab8e40cb5582, color 0x3e36214b0d01, color 0x5be5e314a0d01, color 0x20e4bb31cc100, color 0x48e2bb31ca100,
  color 0xe1bb314c200, color 0x63c36214b0d01, color 0x30e4bb31ca100, color 0xe4bb314a180, color 0x3649bb30dc200,
  color 0xe4bb31ca100, color 0x53e30a14b5601, color 0xbc30a14b3d01, color 0x464bcb09da100, color 0x40e4bb314a180,
  color 0xbe56314a0a81, color 0xbe3621030d01, color 0x40b1be294a300], branch [skip 7, skip 7, skip 7, color
  0x524bb5315a480, color 0x524bb4315a480, color 0xa4a3d5134480, color 0x3a4a35315bc80, color 0x431b60e0a1501,
  color 0x2a4d3b315a480, color 0x2a4bb5315a480, color 0x13a52a989404, color 0x2a4bb5315a480, color
  0x1933b528da480, color 0x14a4bb314c200, color 0x5a62bcd4b2100, color 0x6262bb314a180, color 0x4a2b5314ba00,
  color 0x5a34bd514a300, color 0x4a34bd514a300, color 0x264bb314a180, color 0x3124b530cba00, color
  0x24bcd3cb2100, color 0x3a63b5314a180, color 0x29c9bd3932480, color 0x24bb5315a480, color 0x424bcd54b2100,
  color 0x4264bb314a180, color 0xb5b0a10b5281, color 0x35b626531081, color 0x4234bd294a300], branch [skip 7, skip
  7, skip 7, color 0x2958d28c93d82, color 0x2164bb344a580, color 0x6560bb130d201, color 0x5530be130d201, color
  0x4518bb130d201, color 0x530ba130d181, color 0x5d60e3130ba01, color 0x1b3981048ac04, color 0x430be130d201,
  color 0x5d20bb130d201, color 0x2264d3354b900, skip 1952, color 0x2a64bb314a180, color 0x122bb354c200, skip
  2083, color 0x3264bb354a100, color 0x264bb314a180, color 0x3124bb30cc200, color 0x264bb354a100, color
  0x5a64bb314a180, color 0x5360bb100d201, color 0xd45bb130d201, color 0x4264bb354a100, color 0x4264bb314a180,
  color 0xd25bb1360a01, color 0xb65bb100d201, color 0x12dbc2c498203], branch [skip 7, skip 7, skip 7, color
  0x5928d40c93d82, color 0x11b0e20309181, color 0x61b58a0361501, color 0x51b0e20309501, color 0x451d8b01a1501,
  color 0x1e30a10b5181, color 0x49b0ba0309501, color 0x59b0e20309501, color 0x41b0e20309501, color
  0x11e58b0321501, color 0x1624bb314c200, color 0x2530e21009b01, color 0x6262bb314c180, color 0x622bb314c200,
  color 0x61b0e20309501, color 0x264bb314c180, color 0x3624bb30cc200, color 0x4a64bb315c180, color
  0x530e21309d01, color 0x9b4620309501, color 0x9b0e20509301, color 0x4264bb314c180, color 0x9e50b0321281, color
  0xd630a1031d01, color 0x10dbc2c298203], branch [skip 7, skip 7, skip 7, color 0x28d8d2b493d82, color
  0x1430e26309181, color 0x6430aa2b09501, color 0x5430e26309501, color 0x4461e31320d01, color 0x4630a10b5181,
  color 0x4c633a15b0d01, color 0x5ab0e2130bd01, color 0x392d0cb0e4582, color 0x5c65e31320d01, color
  0x3460e2130ca81, color 0x2430e2100d301, color 0x5c63621030d01, color 0x1c630a1035281, color 0x50a8d034e3d82,
  color 0x6430b21309d01, color 0x30a4bb314c200, color 0x5430e20509301, color 0x40a8d43163d82, color
  0xc3462130bd01, color 0xc30aa2d09301, color 0xc35e21358d01, color 0xc658b1325281, color 0xc63621030d01, color
  0x50a8d434e3802], skip 7, skip 7, skip 7, branch [color 0x2e28d40a13d82, color 0x2e28940ca3d82, color
  0x3ad8d28c93d82, color 0x2bd8c28c95582, color 0x1ba8d00c94582, color 0x23ad0cb094582, color 0x5260e2100cb01,
  color 0x6562bb314a180, color 0x562bb314c200, color 0x52b0d00c93d82, color 0x25a8d40c93d82, color
  0x564bb314a180, color 0x30e4bb30cc200, color 0x42d8d28c92582, color 0x4b64bb0952180, color 0x2ab8d28c94582,
  color 0x52e50914d8305, color 0x1ab0d28c93802, color 0x4564bb314a180, color 0x2e28d40c93802, color
  0x53a8d48c94002], branch [color 0x4e63391530981, color 0x5e63611530981, color 0x1e63611530981, color
  0x160d25589181, color 0x5e63611520981, color 0x4a64bb3452100, color 0x4a62bb344a100, color 0x6262bb314a180,
  color 0x1960e21809281, color 0x6643611530981, color 0x3264bb344a100, color 0x264bb314a180, color
  0x66130a1935281, color 0x264bb344a100, color 0x3a63b4314a180, color 0x5663611030981, color 0x49630a1e31501,
  color 0xe43091533981, color 0x40e4bb344a100, color 0x4264bb314a180, color 0x5c64bb314c200, color
  0x4234bc294a300], branch [color 0x6630a10b5181, color 0x4e633a15b0d01, color 0x2e630a15b3d01, color
  0x5636215b0d01, color 0x3ad8d289c3d82, color 0x10e4bb314c200, color 0x58e2bb314a180, color 0xe2bb314c200, color
  0x2a64891d58305, color 0x45ba512b09e04, color 0xe4bb314a180, color 0x3264bb30cc200, color 0x1de3c2a298583,
  color 0x48e23b315c180, color 0x35e1429298203, color 0x5de3c2a298603, color 0x580bc2c29d203, color
  0x40e4bb314a180, color 0xa65e31520a81, color 0x2a64891d58305], branch [color 0x660d25489181, color
  0x5d633a14b0d01, color 0x5d636214b0d01, color 0x56630a14b1d01, color 0x5d65e314a0d01, color 0x4d6393315c200,
  color 0x5060e5148a301, color 0x562bb314c200, color 0x65436214b0d01, color 0x6560b21489d01, color
  0x564bb314a180, color 0x3564bb10cc200, color 0x5560e20489301, color 0x654a3b315c180, color 0x4d63621030d01,
  color 0x4d63621630d01, color 0xd430a14b3d01, color 0xe60d25489301, color 0xe65d314a0a81, color
  0x4534be294a300], branch [color 0x41d8b10a5181, color 0x4c1b3a15b0d01, color 0x1e28543483d82, color
  0x5e28d40c83d82, color 0x461e315a0d01, color 0x1264bb314c200, color 0x2418e2100d301, color 0x5c61e31020d01,
  color 0x5628543483d82, color 0x1c18e2160d301, color 0x4ade52b083d82, color 0x3264bb30cc200, color
  0x5418e20509301, color 0x2ad8d43483d82, color 0x1c65e31020d01, color 0x4c61e31320d01, color 0x1828d434db802,
  color 0xc18e26509301, color 0x2828d434a3802, color 0x60e1e315a0d01], branch [color 0x3060e2150c981, color
  0x3060e3150a181, color 0x636214b0981, color 0x1860e21d09281, color 0x60430a10b5181, color 0x6333b4acda100,
  color 0x333b4a95a180, color 0x4b33b4a8dc200, color 0x5060e2150b181, color 0x1063621db0d01, color
  0x50636215b0981, color 0x48630a10b5181, color 0x8430a10b3981, color 0x860e2150b181, color 0x414bcb2c92180,
  color 0x59e4bb294c200, color 0xe0e2158d181], branch [color 0x22e4d3354b900, skip 1960, color 0x6562bb294a180,
  color 0x562bb294c200, skip 2091, color 0x6364bb2d4a100, color 0x364bb294a180, color 0x3564bb28cc200, color
  0x2e4bb354a100, color 0x4ae4bb315a180, color 0x33e1429298203, color 0x65b0ba4b09501, color 0xbc30a15b3d01,
  color 0x42e4bb354a100, color 0x4564bb294a180, color 0x61cd4b295ba00, color 0xce33a1030d01], branch [color
  0x12e4bb314c200, color 0x25e0e2100bb01, color 0x2ae4bb314a180, color 0x2e4bb314c200, color 0x1de0e2150bb01,
  color 0x5864bb294a180, color 0x32e4bb30cc200, color 0x55e0e20509301, color 0x4ae4bb315a180, color
  0x3389429298203, color 0x4db0e2130bd01, color 0xde0e2150ab01, color 0x42e4bb314a180, color 0xde3621530a81,
  color 0xde3621030d01], branch [color 0xba8d40c92582, color 0x283a51298dc04, color 0x13a8d38cb4582, color
  0x2842513b0a984, color 0x62c30a15b1d01, color 0x364bb294a180, color 0x30e4bb294c200, color 0x5060e21509b01,
  color 0x43e0d28cbc582, color 0x84251398ac04, color 0x64d4891958305, color 0x208bc2c298583, color
  0xd636215b0d01, color 0xda8d434db802, color 0x282a513b09c04], branch [color 0x4ae3933154200, color
  0x5964bb32ca100, color 0x62e2bb314a180, color 0x4ae2bb3014200, color 0x60436215b0d01, color 0x6060d21509b01,
  color 0x3164bb28cc200, color 0x5460e20509301, color 0x4ae4bb315a180, color 0x3061429298203, color
  0x48636215b0d01, color 0x8430a15b3d01, color 0x860d25589301, color 0x865d31520a81, color 0xc63621030d01],
  branch [color 0x21e4bb28cc100, color 0x49e2bb28ca100, color 0x61e2bb28ca180, color 0x1e2bb28cc200, color
  0x53a8d034c3d82, color 0x31e4bb28ca100, color 0x1e4bb28ca180, color 0x1e4bb28ca100, color 0x49e4bb28da180,
  color 0x2bd8d2b4c3d82, color 0x4de5e31320d01, color 0x1ba8d4b4c3802, color 0x41e4bb28ca100, color
  0x4164bb28ca180, color 0xde5e31020d01], branch [skip 1632, color 0x5964bb314c200, skip 1636, skip 1648, color
  0x3a4abb31d4100, color 0x3124bb394c200, color 0x164bb314c200, skip 1656, color 0xb6362100ca81, color
  0x3164bb294c200], branch [skip 1567, skip 1952, skip 1952, color 0x2ce2bb314a180, skip 1952, skip 1607, color
  0x44e293314a180, color 0x20e562100b281, skip 1960], branch [skip 1663, color 0x3662bb314a180, color
  0x3662bb30ca180, color 0x662bb314a180, color 0x3662bb394a180, color 0x662bb314a180, color 0x4662bb314a180,
  color 0x1e62b1b14ba00, color 0x3662bb294a180], branch [skip 1665, color 0x3062bb314c200, color 0x4e2bb315a180,
  color 0x1062bb314c200, color 0x2862bb314a180, color 0x3022bb394c200, color 0x4e2bb315c200, color
  0x404acb315ba00, color 0x4062bb314a180, color 0x3062bb294c200], branch [color 0x54c0e20509301, color
  0x3b63b0b14a180, skip 1695, color 0xe40e2150ab01, color 0x45e4bb314a180, color 0xe45e31520a81, skip 1703],
  branch [color 0x4b64bb315a180, color 0x3b62bb31ca100, color 0x9c5e2150bb01, color 0x436393314a180, color
  0x2660b21509a81, color 0xe65b21009d01], branch [color 0x1064bb314a180, color 0x3862bb314a180, color
  0x4064bb314a180, color 0x4064bb314a180, color 0x1864b1b14ba00, color 0x863621630d01], branch [color
  0x364bb30ca100, color 0x4b64bb30da180, color 0x2b61bb30cc200, color 0x364bb30cc200, color 0x4364bb30ca100,
  color 0x4364bb10ca180, color 0x963621030a81], branch [color 0xd45e20509301, color 0x386393314a180, color
  0x2560b20509281, color 0xd65e20509301, color 0x11e3c2a298583], branch [color 0x3e3b0b14a180, color
  0x44e4bb095a180, color 0x1be4b1b14ba00, color 0x3ae2bb314a180, color 0x34e4bb295a180], branch [color
  0xc63623809501, color 0x43e2bb31ca100, color 0x43e2bb314a180, color 0xd65e31020a81, color 0x5630a15b5601],
  branch [color 0xcb462130bd01, color 0xcb0b2130e501, color 0x4364bb394a180, color 0xce58b1325281, color
  0xce3621030d01], branch [], branch [], branch [], branch [], branch [], branch []]

private def part52_140_12 (α : Type) (skip color : Nat → α) (branch : List α → α) : α :=
  branch [branch [color 0x3560bb038ca01, color 0x3a8d2b213d82, color 0xba8d2b213d82, skip 7, skip 7, skip 7, skip
  7, color 0x63a8d28993d82, color 0x2ba8d43213d82, color 0x602892b203d82, color 0x5d630a00b4981, color
  0x4de33a03b0d01, color 0x1ba8d03213d82, color 0x3ba8d28a14582, color 0x24a8d2b394582, color 0x3ba8d2b213d82,
  color 0x4951b4345ba00, color 0x4d12bb31d2100, color 0x4952b4345a180, color 0x151b4345ba00, color
  0x5931bc545a300, color 0x3513cb31d2100, color 0x153b4345a180, color 0x3151b430dba00, color 0x43a8d2b213d82,
  color 0x38d3b4315a180, color 0x4de30a0534e01, color 0x1ba8d2b213802, color 0x4513cb31d2100, color
  0x4533cb1452180, color 0xde30e0524a81, color 0x2ba8d2b213802, color 0x4531bc2952300], branch [color
  0x18d1bb315a480, color 0x53e30e04b5201, color 0x2be30a04b1501, skip 7, skip 7, skip 7, skip 7, color
  0x13e30a0534981, color 0x2b38d28994582, color 0x2838d2b494582, color 0x3e30a18b4d01, color 0x5be34a04b0d01,
  color 0x1ab8d03394582, color 0x3e32a2cb0d01, color 0x43e30a05b4d01, color 0x13e30e05a4d01, color
  0x43e30a0534a81, color 0x4892bb31d2100, color 0x6081cb3153a00, color 0x52b8d03494582, color 0x3093cb31d2100,
  color 0x52e094b4bc582, color 0x13e30a0534a81, color 0x1bcb0a04b1501, color 0x63cb6204b0d01, color
  0xbe30a04b3d01, color 0x4093cb31d2100, color 0x2ba8d43493802, color 0xbe30e0524a81, color 0x2e28d2b493802,
  color 0x52b8d43394802], branch [skip 7, skip 7, skip 7, skip 7, color 0x515234245bc80, color 0xa523b315c480,
  color 0x52523b315c480, color 0x52023b315c480, color 0x2a553b315a480, color 0x2a53b5015a480, color
  0x3630a58b1d01, color 0x2a5383315a480, color 0x1953b528da480, color 0x4ca3cb3154200, color 0x5a12bb34d2100,
  color 0x4a52bb315a180, color 0x4a2cb3153a00, color 0x5a33cd515a300, color 0x6213cd515a300, color
  0x4a5383315a180, color 0x3123cb30d4200, color 0x6253b5315a480, color 0x3a53cb315a180, color 0x29b1bb3952480,
  color 0x4253b5015a480, color 0x4213cb34d2100, color 0x4253cb315a180, color 0xd650b00a4a81, color
  0x2ca8d2b613802, color 0x4233cd295a300], branch [skip 7, skip 7, skip 7, skip 7, color 0x1560ba030c981, color
  0x6128d28993d82, color 0x5360bb048d201, color 0x4560bb030ca01, color 0x360bb1d0ca01, color 0x3b60bb050ca01,
  color 0x3928d28c94582, color 0x4360bb050ca01, color 0x1360bb050ca01, color 0x4923cb355c200, skip 1952, color
  0x560bb030ca01, color 0x122cb355ba00, skip 2083, color 0x3213cb355a100, color 0x6460bb030ca01, color
  0x31254b30d3a00, color 0x1d48bb0309201, color 0x4a353b3952180, color 0x53c8e3030d201, color 0x4560bb030ca01,
  color 0x4213cb355a100, color 0x4233cb155a180, color 0x2560ba030ca81, color 0xd663b030ca01, color
  0x2928d2b493802], branch [skip 7, skip 7, skip 7, skip 7, color 0x13660a0531181, color 0x6028d28993d82, color
  0x55630a04b1501, color 0x45618b0321501, color 0x5630a10b4981, color 0x4d60ba0309501, color 0x29e30a05b1501,
  color 0x45630a05b1501, color 0x15630e05a1501, color 0x5a4cbb3154200, color 0x4a12bb35d4100, color
  0x5630a04b1501, color 0x1d630a1034a81, color 0x1d60b20309501, color 0x4828d2b513d82, color 0x29650a0314e01,
  color 0x12c8e20309501, color 0x1028d2b493d82, color 0x1828d2b493802, color 0xd60b20309501, color
  0x2828d43493802, color 0x5828d2b493802, color 0xd630a1034d01, color 0x5028d2b493802], branch [skip 7, skip 7,
  skip 7, skip 7, color 0x14630a0534981, color 0x60a8d2b193d82, color 0x2cae543093d82, color 0x44618b0324d01,
  color 0x4630a18b4d01, color 0x4c633a05b0d01, color 0x182d62b093d82, color 0x460aa2b09d01, color
  0x43630a0594d01, color 0x4823b0b154200, color 0x430e2050cb01, color 0x28a894313cd82, color 0x22cb3153a00, color
  0x42e30a0534e01, color 0x1c60b2030cd01, color 0x3023cb30d4200, color 0x1c48e20309501, color 0x14ad62b093d82,
  color 0x1cad62b093802, color 0xc30aa050cb01, color 0x2cad1430bc802, color 0xc650b0324a81, color
  0x2cae52b093802, color 0x54ad62b093802], skip 7, skip 7, skip 7, skip 7, branch [color 0x4960ba050c981, color
  0x1aa8d03213d82, color 0x19630a0534981, color 0x4160d2050c981, color 0x16650b05a4981, color 0x41630a0534981,
  color 0x4a12bb3452100, color 0x1630a0534981, color 0x19630a1834a81, color 0x61630a0534981, color
  0x3213cb3452100, color 0x61630a0534981, color 0x11630a0534981, color 0x414b0a0531181, color 0x42a8d3b214582,
  color 0x514b626030981, color 0x49630a0534981, color 0x9630a0533981, color 0x4093cb3452100, color
  0x4233cb1452180, color 0x9660b0524981, color 0x4233cc2952300], branch [color 0x3e28d28993d82, color
  0x2d28c28993d82, color 0x3e28d00994582, color 0x45630e05b2501, color 0x12660b05a4d01, color 0x3628d28993d82,
  color 0x2d289389b4582, color 0x5882cb3153a00, color 0x4e28d00993d82, color 0x2628d28993d82, color
  0x4e2d0a8993d82, color 0x258bc62498283, color 0x3628d28993d82, color 0x4d323b0954180, color 0x4628d28993d82,
  color 0x4e28d28993d82, color 0x1e28d28993802, color 0x2e28d40993802, color 0xa660b0524a81, color
  0x5628d28993802], branch [color 0x56630a00b4981, color 0x5d633a04b0d01, color 0x56630a04b3d01, color
  0x56630a04b1d01, color 0x15660b05a4d01, color 0x46635204b0a81, color 0x2660d2500cb01, color 0x6382cb3153a00,
  color 0x56635204b0e01, color 0x5560b20489e01, color 0x54630a04b5601, color 0x16630a0534a81, color
  0x1d4b0a04b1501, color 0x4d323b395c180, color 0x54b6264b0d01, color 0x4d630a0634d01, color 0xd630a04b3d01,
  color 0xe60d2050cb01, color 0x20e35204b0a81, color 0x65630a05b4d01], branch [color 0x1d023b295c480, color
  0x4c61bb05a0d01, color 0x1e2812b483d82, color 0x419e365a0d01, color 0x54618b05a4d01, color 0x4a03cb3154200,
  color 0x4618e0524b01, color 0x2d023b315c180, color 0x562812b483d82, color 0x5418e2018cb01, color
  0x5023b315c180, color 0x3203cb30d4200, color 0x462892b483d82, color 0x4d023b315c180, color 0x1c4b626030d01,
  color 0x4c618b0324d01, color 0x1828d2b493802, color 0x10e18e0524b01, color 0x45023b315c180, color
  0x60e18b05a4d01], branch [color 0x40630a18b4a81, color 0x60b61d8a501, color 0x630a18b4d01, color
  0x18630a18b4a81, color 0x60630a18b4d01, color 0x1860b21d0ce01, color 0x58630a18b4d01, color 0x10630a18b4a81,
  color 0x404b0a10b5181, color 0x43a8d2b493d82, color 0x630a18b4d01, color 0x48630a18b4d01, color
  0x40e30a0533981, color 0x10e0b2050c981, color 0x4133cb2c92180, color 0x59b3cb2954200, color 0x8630a1db4d01],
  branch [color 0x4d33cb2954200, skip 1960, color 0x4d32bb2952180, color 0x532cb2953a00, skip 2091, color
  0x6313cb2d5a100, color 0x3353b2952180, color 0x14e0ba050ca81, color 0x14cb3a05b0d01, color 0x3d33cb2952180,
  color 0x5e33a4bb0d01, color 0x4de0ba030cd01, color 0xce33a058cd01, color 0x4293cb355a100, color
  0x4533cb2952180, color 0x61b54b2953a00, color 0xce33a05b0d01], branch [color 0x5ab4bb014c200, color
  0x13a8d03194582, color 0x2ab3cb0152180, color 0x2b3cb0154200, color 0x21a8d03493d82, color 0x5ab3830152180,
  color 0x5ab3cb00d4200, color 0x41a8d03493d82, color 0x3ab3cb0152180, color 0x41a8d03394582, color
  0x49a8d03513d82, color 0xae0b2058bd01, color 0x42b3cb0152180, color 0x5828d2b493802, color 0x2828d2b493802],
  branch [color 0x33a8d28c94582, skip 1960, color 0x2ba8938cb4582, color 0x13a8928c84582, color 0x62e30a05b1d01,
  color 0x53ad0a8c94582, color 0x60b3cb2954200, color 0x404b0a15b1d01, color 0x43a8d28c94582, color
  0x43a8d28c94582, color 0x4ba8d28d14582, color 0x1ba8d28c94002, color 0x15630a05b1d01, color 0x5ba8d28c94002,
  color 0x2ba8d28c94002], branch [color 0x4460d2050ca81, color 0x49138332d2100, color 0x4630a05b4d01, color
  0x1c60d2050ca81, color 0x64630a05b4d01, color 0x1c60d2050cb01, color 0x1460d2050ca81, color 0x1c4b0a05b1501,
  color 0x4ab3833952180, color 0x4228d2b394582, color 0x4c630a05b4d01, color 0xc630a05b3d01, color
  0xc60d2050cb01, color 0xc63560520a81, color 0xc630a05b4d01], branch [color 0x9b4bb28cc200, color
  0x4992bb28d2100, color 0x49b2bb28d2180, color 0x1b2cb28d3a00, color 0x61640b05a4d01, color 0x3193cb28d2100,
  color 0x1b3cb28d2180, color 0x194b0a05b1501, color 0x39b3cb28d2180, color 0x4ba8d2b413d82, color
  0x49630e05a4d01, color 0x9640b05a3d01, color 0x4193cb28d2100, color 0x41b3cb10d2180, color 0x9660b05a4d01],
  branch [skip 1569, color 0x4a4abb3154180, color 0x3493cb3154200, color 0x24cbb3154180, skip 495, color
  0x2cb1bb3954200, color 0x34a3cb3954200, color 0x4493cb3150a00, skip 503, color 0x40e30a0534a81, color
  0x34b3cb2954200], branch [skip 1567, skip 1952, skip 1952, skip 1599, color 0x2c92bb3152180, skip 1952, skip
  1607, color 0x1492bb3152180, color 0x8630e0532281, skip 1960], branch [skip 1663, color 0x3492bb3152180, color
  0x10630a0534a81, color 0x64b2bb3952180, color 0x604b6204b0d01, color 0x44b2bb0152180, color 0x4492bb3152180,
  color 0x8630e0524a81, color 0x34b2bb2952180], branch [skip 1665, color 0x3012cb3153a00, color 0x1e30a0534a81,
  color 0x6032bb3954200, color 0x2832bb3952180, color 0x3022bb3954200, color 0x4032cb0153a00, color
  0x4012cb3153a00, color 0x1e0d2500ca81, color 0x3032cb2953a00], branch [color 0xdb3cb3952180, skip 1695, color
  0x410baca298583, color 0x2d28d43493802, color 0xe640b0524a81, skip 1703], branch [color 0x41c8e20509301, color
  0x3b13cb3152180, color 0x3b12bb31d2100, color 0x41e0b2050be01, color 0x1313cb3152180, color 0x9e30e0524a81,
  color 0x8630a0631d01], branch [color 0x6033cb3952180, color 0x4832bb3952180, color 0x4033cb0152180, color
  0x4013cb3152180, color 0xe630a0534a81, color 0x8630a0634d01], branch [color 0x60b3cb3954200, color
  0x614b0a0536281, color 0x2c38d2b494582, color 0x40b3cb015d200, color 0x4313cb30d2100, color 0x963520530a81,
  color 0x9630a0534a81], branch [color 0x9c8e20509301, color 0x4633cb3952180, color 0x9cb0a0531281, color
  0x9e30a1034d01, color 0x5428d2b493802], branch [color 0x43b3c88152180, color 0x4393cb0952180, color
  0x5c28d2b493802, color 0x84b626030d01, color 0x33b3cb2952180], branch [color 0xc630a3834d01, color
  0x4392bb31d2100, color 0x44b2bb3952180, color 0x5c28d2b493802, color 0x5428d2b394002], branch [color
  0x4648e2030bd01, color 0xce0b2030cd01, color 0x14e0d2030ce01, color 0xce50b0324a81, color 0xce30a0634d01],
  branch [], branch [], branch [], branch [], branch [], branch []]

private def part52_140_13 (α : Type) (skip color : Nat → α) (branch : List α → α) : α :=
  branch [branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 255, skip 255, skip 255, skip 255, skip 255, skip
  255, skip 255, skip 255, color 0x4d1bcb315c200, color 0x2251cb3453900, skip 1952, color 0x4a52bb315a180, color
  0x51ab4315ba00, skip 255, color 0x321d3c5432100, color 0x253cb315a180, color 0x351bcb30dc200, skip 255, skip
  255, color 0x4a0d3c3932180, color 0x59954c5433a00, skip 255, skip 255, skip 255, color 0xb50ba23b5281, skip
  255, skip 255], branch [skip 7, skip 7, skip 7, skip 7, skip 7, color 0x2d92b909c203, color 0x555b6114b0d01,
  color 0x4559e11320d01, color 0x5ad1b4315a480, color 0x4d10ba5b09501, color 0x2990e25b09501, color
  0x510e25b09501, color 0x1510e25b09501, color 0x5a51b4314ba00, color 0x2253cb31d4100, skip 1952, color
  0x49e2bc5132180, color 0x21acc5133a00, color 0x631bcc5432100, color 0x1d3cb315a180, color 0x5a1bcd50b4200,
  color 0x1d3cc3c32100, color 0x398bcc5132180, color 0x6211cc5433a00, color 0x4510e23b09501, color
  0x41d3cb345a100, color 0x41d3cb315a180, color 0x2828d4525b802, color 0xd5b611030d01, color 0x4351bc295a300],
  branch [skip 7, skip 7, skip 7, skip 7, skip 7, color 0x1558e20309d01, color 0x1558e20309d01, color
  0x455b6201b0d01, color 0x59d0e2030d181, color 0x4d30ba0389d01, color 0xb392e1298203, color 0x4558e20309d01,
  color 0x1558e20309d01, color 0x4a1bcd5134200, color 0x6253cb31d4100, skip 1952, color 0x6252cb315b980, color
  0x21acc5133a00, color 0x5b1bcc515a300, color 0x3053cc315a180, color 0x621bcd50b4200, color 0x4190e20309501,
  color 0x3a0bcc515b180, color 0x63092b9298203, color 0x4558e20309d01, color 0x421bcc545b100, color
  0x4253cb315c180, color 0x2558e20309a81, color 0x1558e20309d01, color 0x4351bc295a300], branch [skip 7, skip 7,
  skip 7, skip 7, skip 7, color 0x1458ab2b0a501, color 0x30a8d45263d82, color 0x2880d2d203d82, color
  0x450e25b0d181, color 0x4c30ba5b8e501, color 0x18a8d05263d82, color 0x393d0a8a64582, color 0x38b8d2d243d82,
  color 0x2928d4520bd82, color 0x28a8d45493a02, color 0x18a8d45163a02, color 0x498abc5132180, color
  0x2880d2d103d82, color 0x5b09bc515a300, color 0x630bcc51da100, color 0x30d1cb315ba00, color 0x28b8d45263d82,
  color 0x380bcc51b2100, color 0x2938d2b20bd82, color 0x18a8d45263802, color 0xb58aa2d0e301, color
  0x418bcd5132180, color 0x28a8d4525b802, color 0x28b8d2d163802, color 0x4309bc295a300], branch [skip 7, skip 7,
  skip 7, skip 7, skip 7, color 0x5a092b9298203, color 0x535b626490d01, color 0x4359e36120d01, color
  0x3530a5895181, color 0x42b8acb243d82, color 0x1ba8d03243d82, color 0x44a513b09c04, color 0x23d0d2b4c3d82,
  color 0xa11b430cba00, color 0x2151cb30d3900, color 0x491abc50b2100, color 0x4952bb30da180, color
  0x211cc50b3a00, color 0x5b11bc50da300, color 0x311bcc50b2100, color 0x153cb30da180, color 0x20b92c9298583,
  color 0x151bc38b2100, color 0x390bb4340a180, color 0x22092b9298583, color 0x411bcc50b2100, color
  0x4153cb30da180, color 0x52092b9298203, color 0xb5b626010d01, color 0x4311bc28da300], skip 7, skip 7, skip 7,
  skip 7, skip 7, branch [color 0x1530a58b5181, color 0x3db92e1098203, color 0xdb92e1298203, color
  0x5b92e1098203, color 0x3ab8d289c3d82, color 0x4a1bcc5130a00, color 0x20d23b31d4100, color 0x48d2bb315a180,
  color 0x9acc5133a00, color 0x5b9a4c5158b00, color 0x309bcc5432100, color 0xd23b315c180, color 0x30d1cb315ba00,
  color 0x25a92b9098583, color 0xd3cc39b2100, color 0x3b8a4d5134180, color 0x65892b9298203, color
  0x10592be09d203, color 0x25b92c9098583, color 0x40d23b315c180, color 0x2e38d289db802, color 0x40d1bc295a300],
  branch [color 0x13d23429dbc80, color 0x3a392e1098203, color 0x515b623cb0d01, color 0x32392e1098203, color
  0x3b38d2d243d82, color 0x4bd1cb315ba00, color 0x21524b31d3900, color 0x491abc5432100, color 0x39acc5133a00,
  color 0x5b9a4c515bb00, color 0x311bcc5432100, color 0x3d24b315b980, color 0x3151cb30dba00, color
  0x1d5b6114b0d01, color 0x153cc39b2100, color 0x390bcc5432180, color 0xab8d45233d82, color 0x115e2bb098203,
  color 0x40db623cb0d01, color 0x411bcc5432100, color 0x95e5354a0a81, color 0x43d1cc295a300], branch [color
  0x1d60b58a5181, color 0x2e00c2ba05582, color 0x1a80d2ba04582, color 0x3a80d28a04582, color 0x228652b884582,
  color 0x4a51cc1933a00, color 0x251a34345b900, color 0x49d2bb345a100, color 0x49d2bb315a180, color
  0x4a80d2d203d82, color 0x31d3cb345a100, color 0x31d3cc3102180, color 0x3251cb18dba00, color 0x2a80d45203d82,
  color 0x1d3cc3c32100, color 0x498a3d3934180, color 0x1c59e36520a81, color 0x54e2513b09c04, color
  0x1828d4525b802, color 0x41d3cb345a100, color 0x41d23b315c180, color 0x41d3cc295a300], branch [color
  0x4050e21d8d281, color 0x3058e21d0ca81, color 0x15d0e2180d301, color 0x50e25c8d181, color 0x1dd0e2180d281,
  color 0x5b51bc2932480, color 0x4b49bc2c32100, color 0x34bcc2932180, color 0x1050e21d8d281, color
  0x4010e25d09181, color 0x1be12990e0203, color 0x43a8d4d23c582, color 0x63892e1298203, skip 639, color
  0x451bb295a480, color 0x850e21d8d301, color 0x594bcc2c32180, color 0x59c9cc2933a00, skip 651], branch [color
  0x4d51cc2933a00, color 0x251bcc2c53100, skip 1960, color 0x4d52bc2932180, color 0x551cc2933a00, skip 2091,
  color 0x3551bc2c32100, color 0x353cc2932180, color 0x351bcc28db200, color 0x1d90ba4b89501, color
  0x551bc2c32100, color 0x4a8d3c3932180, color 0x63892b9298203, color 0x55db3a4bb0e01, color 0x23b92c9098583,
  color 0x4553cc29b2100, color 0x4553cb295a180, color 0x62d1cc1933a00, color 0x5bb12b9098203], branch [color
  0x5ad1b4314ba00, color 0x22d3cb31d4100, skip 1960, color 0x2ad3cb315a180, color 0x29bcd5134200, color
  0x6353cc29b2100, color 0x5853cc2932180, color 0x5b51cc28b3a00, color 0x20b92c9298583, color 0x3ad3cc01b2100,
  color 0x3a8bcc5132180, color 0x60892b9298203, color 0x58e12b9298203, color 0x429bcc5432100, color
  0x42d3cb315a180, color 0x2850d2ba5c002, color 0x58b12b9298203], branch [color 0x39b2503809184, color
  0xbb8d28c94202, skip 1960, color 0x13b8d28a3c582, color 0x2b80d28a04582, color 0x5b51bc2958b00, color
  0x353cc2932180, color 0x60d1cc2933a00, color 0x49b1d02809404, color 0x1be12b9098203, color 0x43b8d28a3c582,
  color 0x41b254b809184, color 0x504a513b09c04, color 0x20b92c9298583, color 0x2ba8d48a3c002, color
  0x2bb8d28a5c002, color 0x2db2513809c04], branch [color 0x4951cc2c33a00, color 0x2153cb29d4100, color
  0x4952bc29b2100, color 0x4952bc2c32180, color 0x152cc29b3a00, color 0x5b51bc295a300, color 0x3153cc29b2100,
  color 0x3151cb28dba00, color 0x20292b9098583, color 0x39538429b2100, color 0x3a8bcc5132180, color
  0x2a40d2b38c582, color 0x58612b9098203, color 0x20392c9098583, color 0x4153cc29b2100, color 0x2a28d4d38c002,
  color 0x58312b9098203], branch [color 0x99bb528cc200, color 0x21d1cb28d3900, color 0x49d1bc28b2100, color
  0x49d2bc28b2180, color 0x1d1cc28b3a00, color 0xb51bc195a300, color 0x31d1bc28b2100, color 0x1d3cc28b2180, color
  0x43b8d2d243d82, color 0x1d1bc28b2100, color 0x398bb4290a180, color 0xbb8d2b243d82, color 0x43b8d2d243d82,
  color 0x1bb8d2d243802, color 0x41d1bc28b2100, color 0x41d3cb28da180, color 0x2bb8d2d243802], branch [skip 1569,
  color 0x6252b4314b980, color 0x3254bb31cc100, color 0x254bb314c180, color 0x254b431cb900, color
  0x3a53b0b14c180, color 0x349bcd3934200, color 0x4254bb31c8900, color 0x4254bb314c180, color 0x449acc5133a00,
  color 0x431bb5294c200], branch [skip 1632, color 0x5b53cb31d2100, skip 1636, color 0x6253cb31d4100, skip 1648,
  color 0x2351bb3452100, color 0x253cb31d4100, skip 1656, color 0x42524b31d3900, color 0x4351cb2953a00], branch
  [skip 1567, skip 1952, skip 1952, skip 1599, color 0x1c8abc39b2100, color 0x159acc5133a00, skip 1952, skip
  1607, color 0x449abd5432100, color 0x29a8d4525b802, skip 1960], branch [skip 1663, color 0x349abc5432100, color
  0x34d2bb30da180, color 0x64d2bc3932180, color 0x4d2b9b9b2100, color 0x938d2d233d82, color 0x34d2bc3932180,
  color 0x452bb315a180, color 0x449abc5432100, color 0x1e1acc5133a00, color 0x34d2bc2932180], branch [skip 1665,
  color 0x301abc5432100, color 0x181acc5133a00, color 0x601acc5133a00, color 0x4852bc39b2100, color
  0x280abc3932180, color 0x301acc5133a00, color 0x401abd515b200, color 0x401abc5432100, color 0x4052bb315a180,
  color 0x3051cc2933a00], branch [color 0x353cc39b2100, color 0xb53cc3932180, color 0x35d1bc395b200, color
  0x431bcc5430900, color 0x45d3cb315a180, color 0x3451cb195ba00, skip 1703], branch [color 0x6353cc39b2100, color
  0x1b0bcc39b2100, color 0x131bcd3934200, color 0x31bcc5432100, color 0x431bcd5432100, color 0x3651bb1c5a100,
  color 0x4352bb31da100], branch [color 0x3053cc3932180, color 0x3053c9b9b2100, color 0x3053cb395a180, color
  0x4053cb315a180, color 0x301bcc5432100, color 0x3051cb195ba00, color 0x4052bb315a180], branch [color
  0x309bcd3934200, color 0x351bb30da100, color 0x3b0bb4310a180, color 0x9bcd5134200, color 0x4351bb30da100, color
  0x4353cb30da180, color 0x4351b430dba00], branch [color 0x4653cc39b0900, color 0x3e53cb315a180, color
  0x9db611520a81, skip 655, color 0x43d1bc295a300], branch [color 0x3cd1bc0432100, color 0x4053c9b9b2100, color
  0x2558e2050b281, color 0x4052bc39b2100, color 0x3053cc29b2100], branch [color 0xd3cc3932180, color
  0x418bcc39b2100, color 0x1b89cc5133a00, color 0x428abc3932180, color 0x338bcc2932180], branch [color
  0xc5b0a3d36281, color 0x391bcd5134200, color 0x28a8d4b23c002, color 0x5e092b9298203, color 0x4351cb295ba00],
  branch [color 0x21392cc098583, color 0x4353cc39b2100, color 0x4353cb395a180, color 0x55e12b9098203, skip 639],
  branch [], branch [], branch [], branch [], branch [], branch []]

private def part52_140_14 (α : Type) (skip color : Nat → α) (branch : List α → α) : α :=
  branch [branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, color 0x124a3d51b4480, color 0x19823d2134480,
  color 0x51c9bd2932480, color 0x29c9bd0132480, color 0x33b0a58b1d01, color 0x29c9855132480, color
  0x1a49bd28b2480, color 0x49c9bd5134200, color 0x59d1bb34d2100, color 0x5a4abd5132180, color 0x5981cd5133a00,
  color 0x59c9bd515a300, color 0x31c9bd5132480, color 0x4a4b855132180, color 0x21c9bd50b2480, color
  0x61c9bd3932480, color 0x3a4bb5315a180, color 0x21c9bd3932480, color 0x41c9bd0132480, color 0x424bb531da100,
  color 0x424bb5315a180, color 0xb3b0e00a5281, color 0x3cb0a06242d86, color 0x41c9bd295a300], branch [skip 7,
  skip 7, skip 7, skip 7, skip 7, skip 7, color 0x5320bb038d201, color 0x4520bb030d201, color 0x320bb1b8d201,
  color 0x3d20bb030d201, color 0x4024d13b09c04, color 0x4320bb038d201, color 0x1320bb038d201, color
  0x49dd4b315ba00, color 0x225bcb31d4100, color 0x624abb315a180, color 0x1dacb315ba00, skip 2083, color
  0x324d3b31da100, color 0x24d3b315a180, color 0x31dd4b30dba00, color 0x1b20bb0389201, color 0x4a5d3b315a180,
  color 0x61814614a9a03, color 0x4520bb030d201, color 0x424d3b31da100, color 0x424d3b315a180, color
  0xb523b03a0a81, color 0xd263b030d201, color 0x11812e429d203], branch [skip 7, skip 7, skip 7, skip 7, skip 7,
  skip 7, color 0x5538e20309501, color 0x2538e20309501, color 0x5ac9bb315a480, color 0x4b50ba0389501, color
  0x29b8e20309501, color 0x4538e20309501, color 0x1538e20309501, color 0x5a49bb314c200, color 0x2249bb35d4100,
  color 0x61cabb315a180, color 0x249bb315c200, color 0x61b8b20309501, color 0xc29429498203, color
  0x3249bb30dc200, color 0x12b8e20309501, color 0x6249bb315c200, color 0x4538e20309501, color 0xb38e20509301,
  color 0x1538e20309501, color 0x2538e20309281, color 0x538e3130a501, color 0x412bc2a498583], branch [skip 7,
  skip 7, skip 7, skip 7, skip 7, skip 7, color 0x5438e3030a501, color 0x2438e3030a501, color 0x438e31b0a501,
  color 0x4c50bb030a501, color 0x18a8d03ce4582, color 0x438aa2b09d01, color 0x1438e3030a501, color
  0x4849b0b15ba00, color 0x5849bb3154200, color 0x61ca83315a180, color 0x49bb315c200, color 0x6438e2830a501,
  color 0x6438b20309d01, color 0x30c983315ba00, color 0x1c38e20309501, color 0x2c38e3030a501, color
  0x4438e3030a501, color 0x400bcb31da100, color 0x41cb83315a180, color 0x2438e3030a281, color 0x28c8d28163d82,
  color 0x50a8d2b9e4002], branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, color 0x533e0b0492501, color
  0x50c12e1298203, color 0x33b609892501, color 0x4b50bb038a501, color 0x1ba8d034c3d82, color 0x133b0a0591d01,
  color 0x1438e3030a501, color 0x949bb30cc200, color 0x5a11bb30d2100, color 0x614abb30da180, color
  0x149bb30dc200, color 0x563c0b0312601, color 0x3149bb30da100, color 0x1438e3030a501, color 0x1938e20309501,
  color 0x2c38d431bcd82, color 0x242511309c04, color 0x4149bb30da100, color 0x2242511309c04, color
  0xb3b0e0512281, color 0xb3b626010d01, color 0x1638e3030a501], skip 7, skip 7, skip 7, skip 7, skip 7, skip 7,
  branch [color 0x154a3b29dc480, color 0x5cd0bb038a501, color 0x53d0e3048a501, color 0x563b0a04b1d01, color
  0x123b0e04b2501, color 0x4d49bb315c200, color 0x214a3b31d4100, color 0x6381cb315ba00, color 0x653b6204b0d01,
  color 0x314a3b31dc100, color 0x54a3b315c180, color 0x3149bb30dc200, color 0x1d38e20489501, color
  0x4d38e3048a501, color 0x420dd13b0c184, color 0x4d38e3030a501, color 0x4538e3048a501, color 0xe38d2048e301,
  color 0xd3e0b04a5281, color 0x6538e3048a501], branch [color 0x239e098b2501, color 0x4a50bb038a501, color
  0x1e2852bc84582, color 0x3e28d28984582, color 0x42398e05b2501, color 0x4a01cb195ba00, color 0x5a03cb31d2100,
  color 0x4982bb315a180, color 0x1543ac9298203, color 0x6238b6018a501, color 0x1823b315c180, color
  0x3201cb18dba00, color 0x1d412c9298203, color 0x49823b315c180, color 0x249bb195c200, color 0x4a38e3030a501,
  color 0x25412c9298583, color 0x2838d289dc002, color 0x41823b315c180, color 0x60b98e05b2501], branch [color
  0x4038e31d0a281, color 0x3038e31d0a281, color 0x2000e31c8a501, color 0x1800e31d0a281, color 0x603b621db0d01,
  color 0x61b8b20589d01, color 0x34bb1a95a480, color 0x1038e31d0a281, color 0x4038e3150a181, color
  0x9d2593b29c04, color 0x440a513b0c184, color 0x4838e31b0a501, color 0x40b8e3050a181, color 0x10b8b6050a181,
  color 0x414bb1a9da480, color 0x20b8e3050a181, color 0xb8e31d8a501], branch [color 0x4d49bb295c200, color
  0x5acd3b31d2100, color 0x654abb295a180, color 0x549bb295c200, skip 2091, color 0x634d3b29da100, color
  0x34d3b295a180, color 0x3549bb28dc200, color 0x1cd0ba0389501, color 0x4aa8d2b9e4c02, color 0x4452090b2c184,
  color 0x4dd0bb030a501, color 0x44d0bb038a501, color 0x42cd3b31da100, color 0x42cd3b315a180, color
  0x62c9bb195c200, skip 2183], branch [color 0x5ac9bb3148200, color 0x5ac9bb05d2100, color 0x3c235130a9c04, color
  0x2c9bb3158200, color 0x41a4533509604, color 0x5c23563189404, color 0x32c9bb30d8200, color 0x18a9429498203,
  color 0x41a8d03ce4582, color 0x418a513b0c184, color 0x540a533189404, color 0xad0e2058bb01, color
  0x1538e3058a501, color 0x2828d2b9dc002, color 0x628cb11d58085], branch [color 0x39a4513b08184, color
  0xba8d28994582, color 0x13a8d289bc582, color 0x2bc8d28984582, color 0x62b8e20589d01, color 0x4bad0a89bc582,
  color 0x6349bb28dc200, color 0x4038e21589d01, color 0x43a8d289bc582, color 0x400a513b0c184, color
  0x500a513b09c04, color 0x853623d89d01, color 0x1538e20589d01, color 0x2ba8d289dc002, color 0x2825d13b09c04],
  branch [color 0x4ac983315ba00, color 0x594b8329d2100, color 0x62ca83315a180, color 0x5902cb2983a00, color
  0x6438e3058a501, color 0x314b8329da100, color 0x31498328dba00, color 0x1c38e20589501, color 0x3acb83315a180,
  color 0x2a38d2b18c582, color 0x4c38e3030a501, color 0x4538e3058a501, color 0x414b8329da100, color
  0x2438d3050a281, color 0xc3b6205b0d01], branch [color 0x9c9bb28cc200, color 0x59c9bb28d2100, color
  0x61cabb28da180, color 0x1c9bb28dc200, color 0x613c6305a0d01, color 0x31c9bb28da100, color 0x143b0e05b2501,
  color 0x193c0b05a1501, color 0x1a512e12d0203, color 0xba8d2b1c3d82, color 0x4938e3030a501, color
  0x9540b05a3d01, color 0x41c9bb28da100, color 0x213b0e05b2501, color 0x93b0e05b2501], branch [color
  0x64cabb315a180, color 0x34c9bb315c200, color 0x1cc983315ba00, color 0x3a4bb0b14c180, color 0x34c9bb395c200,
  color 0x44c9bb3158a00, color 0x44cbb1b15c200, color 0xc3de3050a281, color 0x34c9bb295c200], branch [skip 1632,
  color 0x5b49bb3154200, skip 1636, color 0x3dc9bb3154200, skip 1648, color 0x35c9bb3954200, color
  0x45c9bb3150200, skip 1656, color 0x25cabb31d2100, color 0x4349bb2954200], branch [skip 1663, color
  0x62cbb1b1da100, color 0x364abb30da180, color 0x3e4abb315a180, color 0x928d2b1bc582, color 0x364abb395a180,
  color 0x464abb015a180, color 0x464ab1b1da100, color 0x1e4ab1b15ba00, color 0x364abb295a180], branch [skip 1665,
  color 0x304abb31da100, color 0x3582c9b103a00, color 0x2849bb315c200, color 0x284abb315a180, color
  0x3049bb395c200, color 0x4049bb3158200, color 0x404abb31da100, color 0x404abb315a180, color 0x3049bb295c200],
  branch [color 0x3b4bb0b15a180, color 0x35c9bb395c200, color 0xe38e2050ab01, color 0x2ca8d001bc582, color
  0x35c9bb195c200, skip 1703], branch [color 0x41b8e20509301, color 0x3e4bb1b1da100, color 0x3613cb39da100, color
  0x1021d33b0dc04, color 0x464bb1b1da100, color 0x3649bb195c200, color 0x6038e20509b01], branch [color
  0x1c3b0a0531601, color 0x304bb1b95c200, color 0x44b83315a180, color 0x434b81b1da100, color 0x344b81995b200,
  color 0x83b620630d01], branch [color 0x3b49bb30dc200, color 0x3b4bb1b10c200, color 0x4349bb30d8200, color
  0x4349bb30da100, color 0x434bb1b0dc200, color 0x6138e3050a281], branch [color 0x9b8e20509301, color
  0x2ba8d401bcd82, color 0x9bc0b0521281, color 0x41b8e3100a501, color 0x11a942a498583], branch [color
  0x43cbb0815a180, color 0x438bb1b1da100, color 0x1bcbb1b15c200, color 0x3acabb315a180, color 0x5428d2b9e4002],
  branch [color 0xc3c63050a281, color 0x41e13e14a8203, color 0x28a8d431bc802, color 0x40a5d13b2c184, color
  0x4349bb295c200], branch [color 0x44b8e3030a501, color 0xcb8e3030a501, color 0x14b8e3030a501, color
  0x24b8e3030a281, color 0x64b8e3030a501], branch [], branch [], branch [], branch [], branch [], branch []]

private def part52_140_15 (α : Type) (skip color : Nat → α) (branch : List α → α) : α :=
  branch [branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, color 0x198a3d2134480, color
  0x5189bd2932480, color 0x2989bd5132480, color 0x3e28d48ce4582, color 0x2989bd5132480, color 0x1a49bd28b2480,
  color 0x4989cd5133a00, color 0x220bcb31d4100, color 0x4a0abd51b2100, color 0x189cd5133a00, color
  0x59c9b8d15a300, color 0x320bcd51b2100, color 0x20bcd5132180, color 0x30d1cb310ba00, color 0x9c9bd3932480,
  color 0x20bcd39b2100, color 0x2189bd3932480, color 0x1c9b8d132480, color 0x420bcd51b2100, color
  0x420bcd5132180, color 0x2e28d454db802, color 0x2e10d2d4e3802, color 0x4189bd295a300], branch [skip 7, skip 7,
  skip 7, skip 7, skip 7, skip 7, skip 7, color 0x4339e224b0d01, color 0x338e31c8d201, color 0x2828d01ce3d82,
  color 0x2928d40ce3d82, color 0x43b6554b0a01, color 0x2928e4bcc5582, color 0x49cd30b15ba00, color
  0x220d4b31d3900, skip 1952, color 0x18acb315ba00, skip 2083, color 0x320d3b31da100, color 0x20d3b315a180, color
  0x318d4b315ba00, color 0x1d48bb130d201, color 0x20d3b31da100, color 0x940acb4e3d82, color 0x4530be3c8d201,
  color 0x424d3b09da100, color 0x420d3b315a180, color 0xd3b0a24b5281, color 0x2990ac04e3d82, color
  0x2928d4bce4002], branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, color 0x4539e29320d01, color
  0x5a09be2934480, color 0x5abb6214b0d01, color 0x2d30e21489d01, color 0x2bb6214b0d01, color 0x2421429298203,
  color 0x5a61b0b14ba00, color 0x220bcb31d4100, skip 1952, color 0x209cb315ba00, color 0x360bcb31da100, color
  0x18bcb315a180, color 0x3261cb310ba00, color 0x20bce39db100, color 0x6209be3934200, color 0x42b0e23c89501,
  color 0xab0aa148d301, color 0x418bcb315a180, color 0xabb0e14a5281, color 0xabb621030d01, color
  0x4309be295a300], branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, color 0x453e0b0321d01, color
  0x1d30e20489d01, color 0x4d30ba0389d01, color 0xb212e1298203, color 0x4530e20489d01, color 0x153b0e04a1d01,
  color 0x4a49b0b15ba00, color 0x620bcb31d4100, skip 1952, color 0x209cb315ba00, color 0x6538e20309d01, color
  0x600bcb315a180, color 0x3209cb315ba00, color 0x41b8e20309501, color 0x2d38e20309d01, color 0x4538e20309d01,
  color 0x9b0aa048d301, color 0x420bcb315c180, color 0xd3d0b0321a81, color 0xd3b620489d01, color
  0x54a8d483e4582], branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, color 0x4339e26490d01, color
  0x33b621c90d01, color 0x2ba8d4b4c3d82, color 0x1ba8d034c3d82, color 0x1338aa2c89d01, color 0x23ad64b0c3d82,
  color 0x4949b0b0dba00, color 0x2149bb30d4100, color 0x594abb318a100, color 0x229cb310ba00, color
  0x10a3ac9298203, color 0x3149bb30da100, color 0x11bcb30da180, color 0x50a12c9298203, color 0x149bb30da100,
  color 0x2213ac8a98583, color 0x4149bb30da100, color 0x411bcb30da180, color 0x2093c24218283, color
  0xb3b626010d01, color 0x53a8d4b4c3802], skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, branch [color
  0x439e31ca0d01, color 0x2e28e43c85582, color 0x1ae052bc84582, color 0x5ae0d28b84582, color 0x262d64b884582,
  color 0x4a49b89934200, color 0x250a3b31dc100, color 0x3d212e1298203, color 0x2904891d58305, color
  0x54d2193b0dc04, color 0x18a3b315c180, color 0x3209cb195ba00, color 0x4439e314a0d01, color 0x2ac0d2e483d82,
  color 0x1c39e364a0a81, color 0x549a513b09c04, color 0x1a80d2e4db802, color 0xc38aa2c8d301, color
  0x418a3b315c180, color 0x5280d2e3dc002], branch [color 0x4038e21c8d281, color 0x3038e21d0ca81, color
  0x2038e21c8d301, color 0x1838e21c8d281, color 0x5b49b8a932480, color 0x1838b21c8e501, color 0x30bb1a95a480,
  color 0x103b0a18b5281, color 0x4038e2148d181, color 0x218a193b2dc04, color 0x283b621cb0d01, color
  0x483b621db0d01, color 0x403b621cb3881, color 0x838aa1c8d301, color 0x410bcb2cda180, color 0x83b0e18a5281,
  color 0x83b621cb0d01], branch [color 0x4d49b8a934200, color 0x228d4b31d3900, skip 1952, color 0x509cb295ba00,
  skip 2091, color 0x350bcb29da100, color 0x30d3b295a180, color 0x3509cb295ba00, color 0x1cc8ba138e501, color
  0x28d3b31da100, color 0xac0e2bcb5402, color 0x55b0ba4b8d601, color 0x1aa8d4bce4002, color 0x42cd3b09da100,
  color 0x450bcb295a180, color 0x6289cb195ba00, skip 2183], branch [color 0x5a89bb314c200, color 0x228bcb31d4100,
  skip 1952, color 0x62884b315ba00, color 0x328bcb31da100, color 0x28bcb315a180, color 0x3289cb315ba00, color
  0x29c0d03ce4582, color 0x28bcb31da100, color 0x9a8d03cb4582, color 0x58a12e1298203, color 0x428bcb31da100,
  color 0x428bcb315a180, color 0x2828e43cdd002, color 0x58a12e1298203], branch [color 0x2ba8d48ce4582, color
  0xba8e40c95582, skip 1952, color 0xbad648c84582, color 0x5b49b8895a300, color 0x31bcb095a180, color
  0x3089cb295ba00, color 0x2bc0d48ce4582, color 0x1838aa2c8d301, color 0x2bc0d28cb4582, color 0x503251b989404,
  color 0x1ba8d48ce4002, color 0x1538aa2c89d01, color 0x2da8e40bdd002, color 0x283a519b09404], branch [color
  0x4ac9b0b15ba00, color 0x210bcb29d4100, skip 1952, color 0x610acb2983a00, color 0x5b49b8a95a300, color
  0x310bcb29da100, color 0x3289cb315ba00, color 0x183b6214b0d01, color 0x390b8329da100, color 0x2a40d2b38c582,
  color 0x483b5255b0e01, color 0x4043623cb0d01, color 0x410bcb29da100, color 0x83b5654a0a81, color
  0x2a0e52bce4002], branch [color 0x49c9b8a8b4200, color 0x21c9bb28d4100, color 0x59c9bb328a100, color
  0x1a9cb310ba00, color 0x5b49b898da300, color 0x31c9bb28da100, color 0x19bcb290a180, color 0x52212c9298203,
  color 0x1c9bb28da100, color 0xba8d4b4c3d82, color 0x2393aa5298583, color 0x1ba8d484c3d82, color
  0x41c9bb28da100, color 0x419bcb290a180, color 0x2be0d284c3d82], branch [skip 1569, color 0x320cbb31cc100, color
  0x31bb0b14a180, color 0x23cb0b1cb900, color 0x34c9b8b95b200, color 0x44cbb089da100, color 0x421cb0b14b980,
  color 0x32a8d404e3d82, color 0x34c9b8a934200], branch [color 0x5b0bcb31d2100, skip 1636, color 0x624bb0b1d4100,
  color 0x230bcb31d2100, color 0x24bb0b1d4100, skip 1656, color 0x5aa13e1298203, color 0x430bcb29d2100], branch
  [skip 1567, skip 1952, skip 1952, skip 1599, skip 1952, skip 1952, skip 1607, skip 1952, skip 1952, skip 1952],
  branch [skip 1665, color 0x300abb31da100, color 0x60abb315a180, color 0x2849b8b934200, color 0x480abb31da100,
  color 0x3009bb395c200, color 0x462830b15ba00, color 0x404abb09da100, color 0x400abb315a180, color
  0x3009cb295ba00], branch [color 0x34bb0b1da100, color 0x35c9b8b95b200, color 0x434bb089da100, color
  0x431bb0b15a180, color 0x3449b0995ba00, skip 1703], branch [color 0x3663c8b9b2100, color 0x360bcb39da100, color
  0x44bb0b1da100, color 0x460bb1b1da100, color 0x3409cb195ba00, color 0x5228d404e3d82], branch [color
  0x301bc8b932180, color 0x300bc9b9b2100, color 0x300bcb395a180, color 0x401bb0b15a180, color 0x301bcb095a180,
  color 0x300bc9995b200, color 0x2d0d62e4bc002], branch [color 0xb39cb310ba00, color 0x349bb30da100, color
  0x349b0b0dba00, color 0x4349bb30da100, color 0x431bcb310a180, color 0x5a13c22498283], branch [color
  0x3e4bb089da100, color 0x461bc8b932180, color 0x9bc0b14a5281, color 0x9bb621030d01, color 0x43c9b8a95a300],
  branch [color 0x404bb0b1da100, color 0x400bc9b9b2100, color 0xd3d6304a0a81, color 0x380abb31da100, color
  0x300bcb29da100], branch [color 0xc4b0a3d36281, color 0x4139cb095ba00, color 0x28c0d4b4bc002, color
  0xabb626030d01, color 0x4309cb295ba00], branch [color 0x21212cc298583, color 0x430bcb39da100, color
  0x430bcb395a180, color 0x51612a2298583, color 0x5128d404e3d82], branch [], branch [], branch [], branch [],
  branch [], branch []]

private def part52_140_16 (α : Type) (skip color : Nat → α) (branch : List α → α) : α :=
  branch [branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, color 0x2a153b31da480, color
  0x2a103d51b2480, color 0x15254b989404, color 0x1191bd2832480, color 0x1a11bd28b2480, color 0x4991cd54b3a00,
  color 0x2191cb34d3900, color 0x4a12bd51b2100, color 0x6212bd54b2180, color 0x5a13cd51da300, color
  0x3213cd51b2100, color 0x3213cd3482180, color 0x2191bd50b2480, color 0x6213b531da480, color 0x213cd39b2100,
  color 0x3a13cd54b2180, color 0x42103d51b2480, color 0x4213cd51b2100, color 0x4213cd54b2180, color
  0x45b92b9298203, color 0xb41e26030d01, color 0x4213cd29da300], branch [skip 7, skip 7, skip 7, skip 7, skip 7,
  skip 7, skip 7, skip 7, color 0x530bb1b8d201, color 0x29282c1b85582, color 0x2928d28b84582, color
  0x341bd53b0a01, color 0x1341ba23b0d01, color 0x4993cb355c200, color 0x22154b31d3900, skip 1952, color
  0x4a12bb355a180, skip 2083, color 0x32153b31da100, color 0x213cb355a180, color 0x31954b30dba00, color
  0x4518bb130d201, color 0x4a053b31da100, color 0x3a13cb355a180, color 0x4518bb3b0d201, color 0x42153b31da100,
  color 0x4213cb355a180, color 0xb18ba23b5281, color 0xd1b3e6030a01, color 0x2928ac3483d82], branch [skip 7, skip
  7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, color 0x51b0a10b6181, color 0x4b41ba13b0d01, color
  0x2d1b0a15b1d01, color 0x341e215b0d01, color 0x3828d2b403d82, color 0x5a14bb31cc200, color 0x2213cb31d4100,
  skip 1952, color 0x49e2bb315a180, color 0x3613cb31da100, color 0x48a852b503d82, color 0x3211cb30dba00, color
  0x3a03cb31dc100, color 0x3828d2b483d82, color 0x4518e23b09501, color 0xb18e2150ab01, color 0x2828d4b4bc002,
  color 0xd41e31320a81, color 0xb41e21030d01, color 0x3a852b484582], branch [skip 7, skip 7, skip 7, skip 7, skip
  7, skip 7, skip 7, skip 7, color 0x1d1b0a00b1d01, color 0x49c1ba03b0d01, color 0x1ca852b384582, color
  0x451b0a05b1d01, color 0x151b0a05b1d01, color 0x4a01cb315ba00, color 0x6103cb31d2100, skip 1952, color
  0x6202cb315b980, color 0x65436201b0d01, color 0x203cb315c180, color 0x3201cb30dba00, color 0x1d430a01b1501,
  color 0x3a03cb315c180, color 0xd430a01b3d01, color 0x4103cb31da100, color 0x4203cb315c180, color
  0x9c18b0325281, color 0xd436201b0d01, color 0x54a8d2b384582], branch [skip 7, skip 7, skip 7, skip 7, skip 7,
  skip 7, skip 7, skip 7, color 0x10a8d2b384582, color 0x28a8d2b384582, color 0x18a852b384582, color
  0x928d2b384582, color 0x38a8d2b403d82, color 0x92d62b083d82, color 0x293d62b083d82, color 0x18a8d2b103d82,
  color 0x4992bb305a180, color 0x50a852b483d82, color 0x20a8d2b483d82, color 0x3091cb305ba00, color
  0x412d62b083d82, color 0x3813cb31da100, color 0x1880d2b4e3802, color 0x1431aa2d60b01, color 0x4193cb305a180,
  color 0x290562b0db802, color 0xc1b626030d01, color 0x5080d2b4e3802], skip 7, skip 7, skip 7, skip 7, skip 7,
  skip 7, skip 7, skip 7, branch [color 0x18430a18b5281, color 0x3040e21d0ca81, color 0x2040e21d8d301, color
  0x41e21cb0d01, color 0x6041e21db0d01, color 0x1840e21d8d301, color 0x313b1a9da480, color 0x10418a18b5281, color
  0x401b0a10b5181, color 0x43a8d2b483d82, color 0x3ba8d2b483d82, color 0x4841e21db0d01, color 0x4041e21d33881,
  color 0x840e21d8d301, color 0x4113cb2cda180, color 0x8418b18a5281, color 0x841e21db0d01], branch [color
  0x4a954b31dba00, color 0x22954b31d3900, skip 1960, color 0x6513cb32da180, skip 2091, color 0x63153b29da100,
  color 0x313cb2d5a180, color 0x3511cb28dba00, color 0x449b3a13b0d01, color 0x4a853b31da100, color
  0x3a93cb355a180, color 0x65c1ba4bb0d01, color 0x44c1ba3db0d01, color 0x4513cb29da100, color 0x4113cb2d5a180,
  color 0x6291cb1d5ba00, skip 2185], branch [color 0x5a903b31cc200, color 0x22904b31d3900, skip 1960, color
  0x11a852b384582, color 0x32903b31da100, color 0x5b1039a982300, color 0x32904b30dba00, color 0x41a852b386582,
  color 0x2903b31da100, color 0x39a852b384582, color 0x13c12e0a98203, color 0x42903b31da100, color
  0xd41e23db0d01, color 0x1984b295ba00, color 0x1a8d2b384582], branch [color 0x33a8d28c84582, color
  0xba8928c84582, skip 1960, color 0x13a8d28c84582, color 0x53a8528c84582, color 0x313c9a9da300, color
  0x6311cb28dba00, color 0x33a8d28c84582, color 0x4ba8d28c84582, color 0x3ba8d28c84582, color 0x5062513b09c04,
  color 0x1ba8d28c84582, color 0x2b80dc0cbd002, color 0x2d80d28bdc002, color 0x3a8d28c84582], branch [color
  0x4911cb285ba00, color 0x2111cb2853900, color 0x4912bb2982100, color 0x6113cb3282180, color 0x401b5255b0e01,
  color 0x3113cb2982100, color 0x3111cb2883a00, color 0x401b6215b0d01, color 0x113cb2982100, color
  0x3913cb285a180, color 0x4841d255b0e01, color 0x4041e23db0d01, color 0x4113cb2982100, color 0x841d355a0a81,
  color 0xc41e26030d01], branch [color 0x991bb28cc200, color 0x2191cb28d3900, color 0x4991bb28da100, color
  0x4992bb28da180, color 0x4ba852b403d82, color 0x3191bb28da100, color 0x193cb28da180, color 0x43a8d2b403d82,
  color 0x4981bb28da100, color 0x3993cb28da180, color 0x43a8d2b483d82, color 0x2141e33da0d01, color
  0x4191bb28da100, color 0x4193cb28da180, color 0x941e36020d01], branch [skip 1569, skip 479, color
  0x3214bb31cc100, color 0x24bcb315c180, color 0x4a04bb31cc100, skip 495, color 0x3493cb39dc200, color
  0x4214bb31c8900, color 0x424bcb315c180, color 0xc1b626030a81, color 0x3493cb29dc200], branch [skip 1632, color
  0x5b13cb31d2100, skip 1636, color 0x6213cb31d4100, skip 1648, color 0x2313cb31d2100, color 0x42104b31d3900,
  skip 1656, color 0xb1b62600ca81, color 0x4313cb29d2100], branch [skip 1567, skip 1952, skip 1952, skip 1599,
  skip 1952, skip 1952, skip 1607, skip 1960, color 0x2980d2b4db802, skip 1960], branch [skip 1663, color
  0x6492b1b1da100, color 0x3492bb30da180, color 0x3ce2bb315a180, color 0x4e02b9b9b2100, color 0x13a8d2b483d82,
  color 0x40c1e23830d01, color 0x4492b1b1da100, color 0x1c92b1b1dba00, color 0x4613cb32da180], branch [color
  0x3d83cb31da100, color 0x1d93c8b9da300, color 0xc13cb31da100, color 0x2d00d4b4bc002, color 0x2d00d2b4db802,
  skip 1703], branch [color 0x6313cb31da100, color 0x3e13b1b1da100, color 0x43103b31da100, color 0x4613b1b1da100,
  color 0x2a00d2b4db802, color 0xd1d626009b01], branch [color 0x6013c9b9da300, color 0x313c9b182100, color
  0x413cb305a180, color 0x4313c9b182100, color 0x3413c9985b200, color 0x2c8652b0bc002], branch [color
  0x6311cb30dba00, color 0x4b01bb30da100, color 0x3b13cb30da180, color 0x43104b30dba00, color 0x4311bb30da100,
  color 0x4313cb30da180, color 0xe1b626010a81], branch [color 0x3e13cb31d8900, color 0x2b80d4b4bc002, color
  0xcc1e31520a81, color 0xcc1e21030d01, color 0x5428d2b386582], branch [color 0x38103b31da100, color
  0x4013c9b9b2100, color 0x2518e2050b281, color 0x3c82bb31da100, color 0x4303cb29da100], branch [color
  0x1c00d2b4bc002, color 0x4393c989b2100, color 0x1b93b1b1dc200, color 0x2c00d2b4bc002, color 0x4393c9a9da300],
  branch [color 0x21412c8a98583, color 0x4313cb39da100, color 0x40c12e1288203, color 0x55c12e1298203, color
  0xcc1e26030d01], branch [], branch [], branch [], branch [], branch [], branch []]

private def tree52_140 (α : Type) (skip color : Nat → α) (branch : List α → α) : α :=
  branch [(part52_140_0 α skip color branch), (part52_140_1 α skip color branch), (part52_140_2 α skip color
  branch), (part52_140_3 α skip color branch), (part52_140_4 α skip color branch), (part52_140_5 α skip color
  branch), (part52_140_6 α skip color branch), (part52_140_7 α skip color branch), (part52_140_8 α skip color
  branch), (part52_140_9 α skip color branch), (part52_140_10 α skip color branch), (part52_140_11 α skip color
  branch), (part52_140_12 α skip color branch), (part52_140_13 α skip color branch), (part52_140_14 α skip color
  branch), (part52_140_15 α skip color branch), (part52_140_16 α skip color branch), branch [skip 7, skip 7, skip
  7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, branch [color 0x4d4bcd2934200, color 0x22a54b34d3900, skip
  1960, color 0x4d22bd2932180, color 0x54acd2933a00, skip 2091, color 0x3523cd2cb2100, color 0x323cd2932180,
  color 0x32cd4b30dba00, color 0x3aa53b315a480, color 0x2a3cd3cb2100, color 0x3d23cd2932180, color
  0x22d53b315a480, color 0x2a99bd3932480, color 0x2a53b315a480, color 0x4523cd2cb2100, color 0x4123cd2cb2180,
  color 0x61cbcd2934200, color 0x2a553b315a480], branch [color 0x5accb5314ba00, color 0x22a3cb34d4100, skip 1960,
  color 0x2aa3cd5132180, color 0x2cbcd515b200, color 0x6323cd2cb2100, color 0x5823cd2932180, color
  0x5b4bcd28b4200, color 0x62a3b5315a480, color 0x2a3cd3cb2100, color 0x3aa3cd5132180, color 0x60de2ba298503,
  color 0x2a99bd3932480, color 0x42a3cd54b2100, color 0x42a3cd5132180, color 0x20d5625b0ba81, color
  0x2c23b5315a480], branch [color 0x399254bb08184, color 0x2bb643a298503, skip 1960, color 0x3832513a89c04, color
  0x281254bb09184, color 0x5b23cd2958b00, color 0x323cd2932180, color 0x60b3cd2934200, color 0x481252a989404,
  color 0x18330a58b6501, color 0x43e0d28cbc582, color 0x401254bb09184, color 0x832513a89c04, color
  0x423b52958c80, color 0x10b35255b1881, color 0x28d5635b21881, color 0x2c23b5315a480], branch [color
  0x4acbcd515b200, color 0x2123cb2cd4100, skip 1960, color 0x6122bd2cb2180, color 0x2cacd5133a00, color
  0x5b23cd295a300, color 0x3123cd2cb2100, color 0x314bcb28dc200, color 0x62a3b5315a480, color 0x3923852cb2100,
  color 0x3aa3cd5132180, color 0x605e2ba298503, color 0x2a99bd3932480, color 0x2a3b5315a480, color
  0x4123cd2cb2100, color 0x20335255b6081, color 0x2c223d5134480], branch [color 0x9ccbb28cc200, color
  0x21a3cb28d4100, color 0x49a2bd28b2100, color 0x49a2bd28b2180, color 0x1cacd28b3a00, color 0x9a3cd295a300,
  color 0x31a3cd28b2100, color 0x1a3b528da180, color 0x61a3b528da480, color 0x1a3cd28b2100, color
  0x398bcb290a180, color 0x2193b528da480, color 0x29a1bd38b2480, color 0x1a3b528da480, color 0x41a3cd28b2100,
  color 0x41a3cd28b2180, color 0x29a23d50b4480], branch [skip 1569, color 0x6222b5314b980, color 0x634cb5314ba00,
  skip 483, color 0x4cbcd395b200, skip 499, color 0x2c99cd5133a00, color 0x44cbcd5130a00, color 0x4224b5314b980,
  color 0x59dbc4c4a8203, color 0x4333b5294c200], branch [skip 1632, color 0x5b4bcb3154200, skip 1636, color
  0x6223cb34d4100, skip 1648, color 0x3a22cb31d3900, color 0x223cb34d4100, skip 1656, color 0x5bde2bc298203,
  color 0x434bcb2954200], branch [skip 1567, skip 1952, skip 1952, skip 1599, skip 1952, color 0x15cacd5133a00,
  skip 1607, skip 1960, color 0x53dd2bc298203, skip 1960], branch [skip 1663, color 0x34a2bd5132180, color
  0x24b2bd50b2180, color 0x64a2bd3932180, color 0x4a2bd3932180, color 0x24cabd3932180, color 0x4a2bd5132180,
  color 0x44a2bd5132180, color 0x1e4ac9d133a00, color 0x34a2bd2932180], branch [skip 1665, color 0x6032cd5133a00,
  color 0x4832b9d134200, color 0x604acd5133a00, color 0x384acd5134200, color 0x2822bd3932180, color
  0x404abd515b200, color 0x4022bd54b2100, color 0x404ac9d133a00, color 0x4032cd2933a00], branch [color
  0x323cd3cb2100, color 0xb23cd3932180, color 0x35cbcb395c200, skip 643, color 0x3423cd54b0900, color
  0x4323cd5132180, color 0x3433cd515b200, skip 1703], branch [color 0x6323cd3cb2100, color 0x3b23c9d4b2100, color
  0x2633cd3cb2100, color 0x4b22bd39b2100, color 0x323cd54b2100, color 0x4323955132180, color 0x3433cd515b200,
  color 0x5b5e2bc298203], branch [color 0x3023cd3932180, color 0x34a3853932180, color 0x2033cd3932180, skip 739,
  color 0x3023cd5132180, color 0x3023c9d4b2100, color 0x184bb1b15c200, color 0x2950d284bc582], branch [color
  0x60b3cd3934200, color 0x233cd38b2100, color 0x3a0bb5310a180, color 0x2a19bd38b2480, color 0xb3cd5134200, color
  0x3233cd50b2100, color 0x4233cd50b2180, color 0x2322bb30da480], branch [color 0xe23cd3cb2100, color
  0x4623cd3932180, color 0x9d40b10a5281, color 0x3e22bd5132480, skip 659], branch [color 0x4023cd3cb2100, color
  0x4023953932180, color 0xd356080a3281, color 0x384acd5233900, skip 660], branch [color 0xa3cd3932180, color
  0x43a3c98cb2100, color 0x1bcbc9d15b200, color 0x3aca4d2133980, skip 755], branch [color 0x265bc48c98283, color
  0x394bcd5134200, color 0x424bcd3932180, color 0x3a12bd5234480, color 0x434bcb295c200], branch [color
  0x299bd3932480, color 0x44a2bd39b2100, color 0x44a2bd3932180, color 0x53592b9298203, skip 643], branch [],
  branch [], branch [], branch [], branch [], branch []], branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7,
  skip 7, skip 7, skip 7, skip 7, branch [color 0x5d5cbb294c200, color 0x22a3cb355c100, skip 1952, color
  0x4d22bb295a180, color 0x55acb295ba00, color 0x32a3cb355a100, color 0x523cb295a180, color 0x32dd4b30dba00,
  color 0x1bd0bb130d201, color 0x2a3cb355a100, color 0x4aa53b315a180, color 0x63c02e0298a03, skip 2175, color
  0x42a3cb355a100, color 0x4523cb295a180, color 0xbb0ba2536281, color 0x5bc02e0298a03], branch [color
  0x3982513b08184, color 0x652d4b3153a00, skip 1952, color 0x4b98ac093d582, color 0x2b98ac0905582, skip 2083,
  color 0x3253b295a180, color 0x60b54b295ba00, color 0x3251398ac04, color 0x5b9bae6298203, color 0x4290d28cbc582,
  color 0x9c201032d984, skip 2175, color 0x102513b09c04, color 0x2b90dc0cbd002, color 0x2b90ac0cdd002, color
  0x2932010489c04], branch [color 0x4d2d4b315ba00, color 0x2123cb2d5c100, skip 1952, color 0x4d22bb295a180, color
  0x52d4b315ba00, skip 2083, color 0x3123cb2d5a100, color 0x312d4b30dba00, color 0x1840bb130d201, color
  0x3923832d5a100, color 0x4aa53b315a180, color 0x5a93cb3514200, skip 2175, color 0x4040d3530ba01, color
  0x4123cb2d5a100, color 0x8433a2530a81, color 0xc363d5030a01], branch [color 0x9acbb30cc200, color
  0x21a54b28d3900, skip 1952, color 0x49a2bb28da180, color 0x1ad4b30dba00, skip 2083, color 0x31a53b28da100,
  color 0x1a53b28da180, color 0x1930ba2589501, color 0x1a53b28da100, color 0x49a53b290a180, color 0xa90d2b4c3d82,
  skip 2175, color 0x4130e2258bd01, color 0x41a53b28da100, color 0x41a53b28da180, color 0x9363a2030d01], branch
  [skip 1569, color 0x2a24bb314c180, color 0x3224bb354c100, color 0x224bb314c180, color 0x224bb354c100, color
  0x3a24b0b14b980, skip 2175, color 0x4224bb3548900, color 0x4224bb314c180, color 0x59dbc4c4a8203, color
  0x44b54b295ba00], branch [skip 1632, skip 2083, skip 1636, color 0x6223cb355c100, skip 1648, skip 2175, color
  0x223cb355c100, skip 1656, color 0x5bdbae4298203, color 0x4323cb2d5a100], skip 1952, branch [skip 1663, color
  0x64a2b1b55a100, color 0x34a2bb30da180, color 0x2ca53e3932180, color 0x4a2b9bd32100, color 0x2492bb355a180,
  color 0x4a2bb315a180, color 0x44a2b1b55a100, color 0xdb0ba2035281, color 0x34a2bb295a180], branch [skip 1665,
  color 0x3022bb355a100, color 0xa83ae2498583, color 0x41b0bb100d201, color 0x4822bb355a100, color
  0x2822bb315a180, color 0x32a8d29903d82, color 0x4022bb355a100, color 0x4022bb315a180, color 0x4032cb295ba00],
  skip 2083, branch [color 0x6323cb355a100, color 0x5b23c9bd32100, color 0x3623cb3d5a100, skip 1796, color
  0x323cb355a100, color 0x4623b1b55a100, color 0xb18ba2531a81, color 0x5b5bae4298203], branch [color
  0x38253b315a180, color 0x3023c9bd32100, color 0x583539b934200, skip 1891, color 0x40253b315a180, color
  0x4023b1b55a100, color 0xe433a2530a81, color 0x2c98ac013d582], branch [color 0x60b53b395c200, color
  0x3253b30da100, color 0x4b253b310a180, skip 1893, color 0x3290d29cc3802, color 0x43253b30da100, color
  0x43253b30da180, color 0x5298d28143d82], branch [color 0x3e23cb3558900, color 0x43a53b315a180, color
  0x41d0bb130d201, color 0x9b43b100d201, skip 1811], branch [color 0x4023cb355a100, color 0x4023c9bd32100, color
  0x2350ba030d281, color 0x3822bb355a100, skip 1812], branch [color 0x4a538b932180, color 0x43a3c98d32100, color
  0x2c10d284bc582, color 0x3aa2bb315a180, skip 1907], branch [color 0x265bc48c98283, color 0x143251048d984, color
  0x3a13cb3512180, color 0x5e5bae4298203, skip 1909], branch [skip 2175, skip 2175, skip 2175, skip 2175, skip
  1795], branch [], branch [], branch [], branch [], branch [], branch []], branch [skip 7, skip 7, skip 7, skip
  7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, branch [color 0x42b0e21509a81, color
  0x32b0e21509a81, skip 1952, color 0x2b0e21489d01, color 0x1ab0e21009a81, color 0x363cb295a180, color
  0x6323cb28dc200, color 0x1ab0e20509301, color 0x4380d28cbc582, color 0x400a513b0a984, color 0x280a51398ac04,
  color 0x42d0e21309d01, color 0x5ad0e21309d01, color 0xa9d0b1326281, color 0x2d0e21309d01], branch [color
  0x5aa4bb314c200, color 0x3030d2150ca81, skip 1952, color 0x62a2cb315b980, color 0x2a2cb315ba00, color
  0x6030d21509b01, color 0x3123cb28dc200, color 0x5430e20509301, color 0x3aa3cb315c180, color 0x62a3cb315c200,
  color 0x3041429298203, color 0x4050e2130bd01, color 0x830d2150ab01, color 0x2030d2150e281, color
  0xc53621030d01], branch [color 0x9a4bb28cc200, color 0x21a3cb28d4100, skip 1952, color 0x49a2be28b4180, color
  0x1a2cb28dba00, color 0x31e3cb28da100, color 0x1abcb30da180, color 0x1abcb30da100, color 0x39abcb310a180, color
  0x61a3cb28dc200, color 0x33a1429298203, color 0x1b80d2dcc3802, color 0x41abcb30da100, color 0x41abcb30da180,
  color 0x2b80d2d943802], branch [skip 1569, color 0x2da4b6314b980, color 0x35a4bb314c200, skip 483, color
  0x5a4bb314c200, skip 499, color 0x3d9abb314c200, color 0x45a4bb3148a00, color 0x45a4bb314c180, color
  0xc35e2100d281, color 0x35a4bb294c200], branch [skip 1632, skip 1636, skip 1648, color 0x3a22cb31d3900, color
  0x4350e2130ba81, skip 1656, color 0xb3562100ca81, color 0x4323cb2954200], skip 1952, branch [color
  0x34e2bb315a180, color 0x3622cb30db980, color 0x4a2be3934180, color 0x64a2be3934180, color 0x622cb315b980,
  color 0x4622cb315b980, color 0x1ca2b1b15ba00, color 0x44b2be2932180], branch [color 0x3022cb315ba00, color
  0x3022c9b15ba00, color 0x4822bb315c200, color 0x2822cb315b980, color 0x4022cb315ba00, color 0x4022cb315ba00,
  color 0x4022cb315b980, color 0x3022cb295ba00], branch [color 0x3b63cb315a180, color 0x1323cb315c200, color
  0x3b62bb31da100, color 0x4618b2130bd01, color 0x436393315a180, color 0x2618b2130d281, color 0xe36321009d01],
  branch [color 0x3823cb315c180, color 0x6023c9b934200, color 0x381abb315a180, color 0x423cb315c180, color
  0xe50b2130ad01, color 0x1823b1b15c200, color 0x853621630d01], branch [color 0x323cb30dc100, color
  0x3b23cb30dc180, color 0x2b21cb30dba00, color 0x323cb30dc200, color 0x950b2130ad01, color 0x4323cb30dc180,
  color 0x6130e2100d281], branch [color 0x4530e20509301, color 0x382393315c180, color 0x2148b2030d281, color
  0x84b621030d01, color 0x11c63aa298583], branch [color 0x3a3b0b15c180, color 0x930aa2d09301, color
  0x1ba3b1b15c200, color 0x3aa2cb315b980, color 0x43abcb315a180], branch [color 0x623cb315c200, color
  0x3923cb315c200, color 0x3e23cb315c180, color 0x3e22cb315ba00, color 0x4323cb295c200], branch [color
  0xc4b623809501, color 0x43a2cb31db900, color 0x439abb315a180, color 0xd4b0e1025281, color 0x54b0a15b5601],
  branch [], branch [], branch [], branch [], branch [], branch []], branch [skip 7, skip 7, skip 7, skip 7, skip
  7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, branch [color 0x4aa383315c200, color
  0x6283933154200, skip 1952, color 0x4a82bb315a180, color 0x2a283315ba00, color 0x6450e20309d01, color
  0x31238328dc200, color 0x4418e20309501, color 0x3a83cb315a180, color 0x600bae3298203, color 0x60312e1298203,
  color 0xc54620309d01, color 0xc30d20509b01, color 0xc1b560520a81, color 0xc53620589d01], branch [color
  0x9a4bb28cc200, color 0x61a3cb28d4100, skip 1952, color 0x61a2cb28db980, color 0x1a2cb28dba00, color
  0x6150e20309d01, color 0x1b3cb28da180, color 0x4118e20309501, color 0x39a3cb290c180, color 0xbc0d2b4c3d82,
  color 0x2dc0d2b944d82, color 0x4150e20309d01, color 0x930e20509b01, color 0x41a3cb28dc180, color
  0x9560b0321d01], branch [skip 1569, color 0x6222bb314c180, skip 483, skip 499, color 0x2ca1cb315ba00, color
  0x44a3cb3158a00, color 0x4224bb314c180, color 0xc55620309a81, color 0x34a3cb295c200], branch [skip 1632, color
  0x5b23cb3154200, skip 1636, color 0x3498b20309281, skip 1648, color 0x3e22cb31d3900, color 0x4623cb3150200,
  skip 1656, color 0xb55620309a81, color 0x4323cb2954200], skip 1952, branch [skip 1663, color 0x3622cb30db980,
  color 0x3ce2bb315a180, color 0xc48d2b13c582, color 0x4622cb015b980, color 0x4622cb315b980, color
  0x1ca2b1b15ba00, color 0x44b2bb295a180], branch [skip 1665, color 0x302281b15ba00, color 0x6022cb315ba00, color
  0x2822cb315b980, color 0x4022bb3158200, color 0x4022cb315ba00, color 0x4022cb315b980, color 0x3022cb295ba00],
  branch [color 0x3b23b0b15c180, color 0x35a3cb395c200, skip 1695, color 0xe18b2030ad01, color 0x45a3cb315c180,
  color 0x2650e20309a81, skip 1703], branch [color 0x6033cb395a180, color 0x3023c9b95b200, color 0x3822cb315b980,
  color 0x4033cb015a180, color 0xe50b20309d01, color 0x1c03b1b15c200, color 0x6050e20309d01], branch [color
  0x6323cb30dc200, color 0x3b23cb30dc180, color 0x2b21cb30dba00, color 0x4323cb30d8200, color 0x918b2030d281,
  color 0x4323cb30dc180, color 0x6150e20309a81], branch [color 0xc18e20509301, color 0x3e23cb315c180, color
  0x2418e20309281, color 0x4498e20309501, color 0x11b3aca298583], branch [color 0x43a3b0b158180, color
  0xb50aa0309d01, color 0x1ba3b1b15c200, color 0x3aa24b315b980, color 0x43b3cb295a180], branch [color
  0xc1c62030ba81, color 0x3923cb315c200, color 0x418bae3288203, color 0x5e0bae4298203, color 0x4323cb295c200],
  branch [color 0xc53623809d01, color 0x43a2cb31db900, color 0x43a2cb315b980, color 0x2518e2030d281, color
  0x16312e4298203], branch [], branch [], branch [], branch [], branch [], branch []], branch [skip 7, skip 7,
  skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, branch [color
  0x9acbb30cc200, color 0x21abcb30d4100, skip 1952, color 0x49aabb310a180, color 0x1aacb310ba00, color
  0x59b3c8a8da300, color 0x31abcb30da100, color 0x53aac4a498583, color 0x39ab8330da100, color 0x2b90d2b40bd82,
  color 0x409d4c3a5b10d, color 0x1b956280c3d82, color 0x41abcb30da100, color 0x41abcb310a180, color
  0x2b88d2e143802], branch [skip 1569, skip 479, color 0x3e1d13b0dc04, color 0x3c83b0b15c200, color
  0xb92563b09184, color 0xc30aa2d0e301, skip 507, color 0x288e528163d82, color 0x4334b8a94c200], branch [skip
  1632, color 0x14c63ca498283, color 0x1cc0b2130d281, color 0x9e1b13b0dc04, color 0x1a88d28493d82, skip 1656,
  color 0x2910d2e48b802, color 0x432bcb3154200], skip 1952, branch [skip 1663, color 0x5ae1d13b0e404, color
  0x248abb315a180, color 0x1cc3621030d01, color 0x4e02bb315a180, color 0x2c08d2b13c582, color 0x1b08d2813c582,
  color 0xdb0aa280d301, color 0x2c88d2813c582, color 0x44aabb315a180], branch [skip 1665, color 0x619251bb09404,
  color 0x41b0e2100d281, color 0x4802bb315c200, color 0x1810d2848bd82, color 0x9b0aa280d301, color 0xc1d25030a81,
  color 0x402acb315ba00], branch [color 0x4db380b95a300, color 0x25b3c8b95a300, skip 1695, color 0x45b3c8895a300,
  color 0x2d08d004bc582, color 0x2810d2848bd82, skip 1703], branch [color 0x3640b21309d01, color 0x2a10d2b48bd82,
  color 0x63112e2298583, color 0x1a08d284e3d82, color 0x1540b25309e01, color 0x2a10d2848bd82, color
  0x2a08d28163d82], branch [color 0x60b3c8b95b200, color 0x3a03cb30da100, color 0x2b09cb315ba00, color
  0x30bcb315c200, color 0x940aa2b0e501, color 0x420bcb315a180, color 0x2890d2e4c3802], branch [color
  0x9b0aa2d09301, color 0x2c08e484bd582, color 0x21c0e2130d281, color 0x9c3621030d01, color 0x4633c8a95a300],
  branch [color 0x4530e2050bb01, color 0x438393315a180, color 0x2340e2030d281, color 0x3c82bb325c100, color
  0x5288d284e3d82], branch [color 0x1a90d2b48b802, color 0xb40aa2b0e501, color 0x289564b0bc002, color
  0xac3626030d01, color 0x432bcb395c200], branch [color 0x1a88d28163d82, color 0xd30aa280d301, color
  0x439abb315a180, color 0x2c10d2848bd82, color 0x5288d2b964002], branch [], branch [], branch [], branch [],
  branch [], branch []], branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7,
  skip 7, skip 7, skip 7, skip 7, branch [skip 1569, skip 479, color 0x3094bb30ca100, skip 483, color
  0x94bb30ca100, skip 499, color 0x2891bb30cc200, color 0x4094bb30ca100, skip 507, color 0xc33626010a81, color
  0x3094bb28cc200], branch [skip 1632, color 0x5b13cb30d2100, skip 1636, color 0x6213cb30d4100, skip 1648, color
  0x2a11cb30d3900, color 0x213cb30d4100, skip 1656, color 0x93532600ca81, color 0x4313cb28d2100], branch [skip
  1567, skip 1952, skip 1599, skip 1952, skip 1607, skip 1952, skip 1952, skip 1952], branch [skip 1663, color
  0x6492b1b0da100, color 0x3c92bb30da180, color 0x492b9b8b2100, color 0x492bb30da180, color 0x4492b1b0da100,
  color 0x1c92b1b0dba00, color 0x3492bb28da180], branch [skip 1665, color 0x3012bb30da100, color 0x3012c9b0dba00,
  color 0x6012cb30dba00, color 0x4812bb30da100, color 0x2822bb310a180, color 0x4012cb30dba00, color
  0x4012bb30da100, color 0x4022bb3092180, color 0x3012cb28dba00], branch [color 0x593cb30da100, color
  0x3b13b0b0da180, skip 1695, color 0xc13cb30da100, color 0x45b3cb10da180, color 0x510bacc298203, skip 1703],
  branch [color 0x6313cb30da100, color 0x3e13b1b0da100, color 0x2b11bb30da100, color 0x313cb30da100, color
  0x46339310da180, color 0x558bae4298203, color 0x935626009b01], branch [color 0x6013cb30da180, color
  0x3013c9b8b2100, color 0x3812bb30da180, color 0x4013cb30da180, color 0x4013b1b0da100, color 0x1813b1b0dc200,
  color 0x943626030d01], branch [color 0xe13cb30da100, color 0x3e13cb30da180, color 0x9b4631520a81, color
  0x933626010d01, color 0x160bc2a298583], branch [color 0x4013cb30da100, color 0x4013c9b8b2100, color
  0x1530e2050b281, color 0x38124b20db900, color 0x3013cb28da100], branch [color 0x393b0b0da180, color
  0x4393b1b0da100, color 0x1b93b1b0dc200, color 0x3a92cb320b980, color 0x43b3cb290a180], branch [color
  0xc330a3816501, color 0x4291bb30da100, color 0x4392bb30da180, color 0x2940d2b4db802, color 0x52b8d2b143802],
  branch [], branch [], branch [], branch [], branch [], branch []], skip 7, skip 7, skip 7, skip 7, skip 7, skip
  7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, branch [skip 1569, branch [skip 479,
  skip 479, skip 479, skip 7, skip 7], branch [skip 495, color 0x3b22bb31cc100, skip 7, skip 7], branch [skip
  483, skip 483, skip 7, skip 7], branch [skip 503, color 0x384acb315ba00, color 0x304bcb295c200], branch [skip
  7, skip 495, skip 495], branch [skip 7, skip 7, color 0x33c9cb295ba00], branch [skip 7, skip 7, skip 7], skip
  7, skip 7, skip 7, skip 7], branch [skip 1632, branch [skip 1648, skip 1695, skip 7, skip 7], skip 1636, branch
  [skip 1656, color 0x9cc32100d281, color 0x4633cb2954200], skip 1648, branch [skip 7, skip 7, color
  0x43b2bb29d2100], branch [skip 7, skip 7, skip 7], skip 7, skip 7, skip 7, skip 7], branch [skip 1567, skip
  1952, skip 1952, skip 1599, skip 1952, skip 1952, skip 1952, skip 7, skip 7, skip 7, skip 7], branch [skip
  1663, branch [color 0x364abe3932180, color 0x134ab9b934200, skip 7, skip 7], branch [color 0x30cabe3932180,
  color 0x33ab1b0da100, skip 7, skip 7], branch [color 0xbcabb315a180, color 0x1e4ab9b934200, color
  0x434abe2932180], branch [skip 7, color 0x184ab9b934200, color 0x3063c9bab2100], branch [skip 7, skip 7, color
  0x434abb295a180], branch [skip 7, skip 7, skip 7], skip 7, skip 7, skip 7, skip 7], branch [skip 1665, branch
  [color 0x6302cb315ba00, color 0x2b02b9b934200, skip 7, skip 7], branch [color 0x6302c9b15ba00, color
  0x4b0281b15ba00, skip 7, skip 7], branch [color 0x4382bb3158a00, color 0x4382bb315a180, color 0x3602cb295ba00],
  branch [skip 7, color 0x438293315a180, color 0x4383cb32da100], branch [skip 7, skip 7, color 0x3382c9a933a00],
  branch [skip 7, skip 7, skip 7], skip 7, skip 7, skip 7, skip 7], branch [branch [color 0x384393315a180, color
  0x305bcb395c200, skip 1703], branch [skip 7, color 0x1bb3b0b15c200, skip 1703], branch [skip 7, skip 7, skip
  1703], skip 1695, skip 7, skip 7, skip 7, skip 7], branch [branch [color 0x3e3393315a180, color 0xc9c631520a81,
  color 0xc66321009d01], branch [skip 7, color 0x1be3b1b15c200, color 0x3ab2bb315a180], branch [skip 7, skip 7,
  color 0x3932cb315ba00], branch [skip 7, skip 7, skip 7], skip 7, skip 7, skip 7, skip 7], branch [branch [color
  0x3e03cb3158980, color 0x1e03b1b15c200, color 0x3e02bb315a180], branch [skip 7, color 0x1bb381b15c200, color
  0x3cc203315b980], branch [skip 7, skip 7, color 0x2302bb395a180], branch [skip 7, skip 7, skip 7], skip 7, skip
  7, skip 7, skip 7], branch [branch [color 0xe33cb30da100, color 0x430bc9b934200, color 0x3e32cb30dba00], branch
  [skip 7, color 0x3833b1b0da100, color 0x2032bb30da100], branch [skip 7, skip 7, color 0x22b2bb310a180], branch
  [skip 7, skip 7, skip 7], skip 7, skip 7, skip 7, skip 7], branch [branch [], branch [], branch [], branch [],
  branch []], branch [skip 7, branch [], branch [], branch [], branch []], branch [skip 7, skip 7, branch [],
  branch [], branch []], branch [skip 7, skip 7, skip 7, branch [], branch []], branch [skip 7, skip 7, skip 7,
  skip 7, branch []], branch [skip 7, skip 7, skip 7, skip 7, skip 7], skip 7, skip 7, skip 7, skip 7, skip 7,
  skip 7]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
private def cert52_140 := need_of_pair_third (52,140) tree52_140 (by
  rw [thirdPool_eq]
  decide +kernel)

private def part52_642_0 (α : Type) (skip color : Nat → α) (branch : List α → α) : α :=
  branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 15, branch [color 0x3d1621b09501, color
  0x4e513a3b09501, color 0x2e51623b09501, color 0x651623b09501, color 0x1651623b09501, color 0x5d21b4314ba00,
  color 0x251a343453900, color 0x5b9a3c5432100, color 0x2b9a3c5132180, color 0x3a1bd5134200, color
  0x63b23c51b2100, color 0x39a3c5132180, color 0x5ba1bd50b4200, skip 15, skip 15, skip 15, skip 15, skip 15, skip
  15, color 0x439a3c295a300], branch [color 0x6510a18b1501, color 0x2e55b9138a501, color 0x5c2ab9098203, color
  0x253dc29098203, color 0x58a1bb314c200, color 0x20a1bb35d4100, color 0x16530e1032501, color 0x289e3c2135980,
  color 0xa1bc5135a00, color 0x58b1bc5432100, color 0x9a3c5132180, color 0x58a1bc5135a00, color 0x9a3c3c32100,
  color 0x489a3c3932180, color 0x60a13c39b5a00, color 0x40adab9498203, color 0x409a3b315a180, color
  0x55c2ab9098203, color 0x40b1bc295a300], branch [color 0x551621c89501, color 0x4d513a5b89501, color
  0x2d51625c89501, color 0x1551625c89501, color 0x5ba1b4314ba00, color 0x211e342453900, color 0x1553621030d01,
  color 0x591a3c5432100, color 0x3a1b4315ba00, color 0x61323c51b2100, color 0x11a3c5432180, color
  0x5921be50b4200, color 0x11a3c3c32100, color 0x4918bc3c32180, color 0x63a1343193a00, color 0xd51623c89501,
  color 0x411a3c5432100, color 0xe55d114a0a81, color 0x41323c29da300], branch [color 0x1d160d8a1501, color
  0x2e03c4d203d82, color 0x4912129ab0085, color 0x29488921b0285, color 0x5a21b4314ba00, color 0x219a3c545b100,
  color 0x2c96503b09c04, color 0x599a3c5432100, color 0x299a3c5132180, color 0x319a3c5432100, color
  0x599a3b3102180, color 0x3221b430dba00, color 0x19a3c3c32100, color 0x4998bc3932180, color 0x6221bb315c200,
  color 0x2442ab9098583, color 0x419a3c5432100, color 0x419a3b315a180, color 0x419a3c295a300], branch [color
  0x5da1b4294ba00, color 0x25a1bc2c53100, color 0x15d3621030d01, color 0x5da1b432db900, color 0x2d9e3c2932180,
  color 0x5a1bb295c200, color 0x4db1bc2c32100, color 0x5b1bc295a300, color 0x5b21bda8b4200, skip 27, skip 27,
  skip 27, skip 27, skip 27, skip 27, skip 27, skip 651], branch [color 0x5d21bb294c200, color 0x2521bc2c53100,
  color 0x14d33a1030d01, color 0x5d21b432db900, color 0x2d1e3c2932180, color 0x521bb295c200, color
  0x6531bc2c32100, color 0x531bc295a300, color 0x3521bb28dc200, color 0x521bc2c5b100, color 0x4d18bc2932180,
  color 0x6521bb295c200, color 0xcd13a5b89501, color 0x4521bc2c5b100, color 0x14d13a5b89501, color
  0x61a1bb295c200, skip 655], branch [color 0x399350380a984, color 0xb83dc8c94202, color 0x12d3621030d01, color
  0x22d1625809301, color 0x5ad1625809501, color 0x1ad1625809281, color 0x361bc295a300, color 0x6321bb28dc200,
  color 0x1ac9620509301, color 0x2b83e48a3c582, color 0x418b51380a984, color 0xad1623d89501, color
  0x2b83dc8a3c002, color 0x4e48890132285, skip 655], branch [color 0x5aa1b4314ba00, color 0x2121bc2c53100, color
  0x1543621030d01, color 0x5921b432db900, color 0x291e3c2c32180, color 0x2a1bb315c200, color 0x6131bc2c32100,
  color 0x3121bb28dc200, color 0x3921842c5b100, color 0x4a98bc3932180, color 0x62a13b3194200, color
  0x841623d89501, color 0x4121bc2c5b100, color 0x5042ab9098203, skip 655], branch [color 0x9a1bb28cc200, color
  0x21a1bb28d4100, color 0x1153625830d01, color 0x59a1bb28dc100, color 0x29a63b28dc180, color 0x1a1bb28dc200,
  color 0x61b1bc28b2100, color 0x1b1bc28da300, color 0x1a1bb28dc100, color 0x49a0bb290c180, color
  0x61a13b28dc200, color 0x951623d89501, color 0x41a1bc28db100, color 0x43a2ab9098203, skip 655], branch [skip
  479, skip 479, skip 479, skip 479, skip 479, skip 479, skip 487, skip 487, skip 495, color 0x35a1bb294c200],
  branch [skip 1632, skip 1632, skip 1632, skip 1632, skip 1640, skip 1640, skip 655, color 0x4321bb2954200],
  branch [color 0x60b1bc5432100, color 0x9d3b315a180, color 0x58a1bd5134200, color 0x9d3c3c32100, color
  0x2b98bc3932180, color 0x60a1bd3934200, color 0x40a53431db900, color 0x409d3b315a180, color 0x40b5091025281,
  color 0x40b1bc295a300], branch [color 0x5b1bc5432100, color 0x25b1bc50b2100, color 0x2d98bc3c32100, color
  0x65a1bc3c5b100, color 0x5a1bc545b100, color 0xd5d1100a301, color 0x955b11020a81, color 0x2c31bc55b2100],
  branch [color 0x62b639d1b2100, color 0x229e3c50b2180, color 0x19e3c3c32100, color 0x229e3c3932180, color
  0x29e3c5132180, color 0x419e3c5432100, color 0x1aa639d134200, color 0x329e3c2932180], branch [color
  0x6031bc5432100, color 0x1821b4315ba00, color 0x4821bc3c5b100, color 0x2818bc3932180, color 0x9d1623809281,
  color 0x4021bc545b100, color 0x4021bb315c200, color 0x3021bb295c200], branch [color 0x4e30b9b9b2100, color
  0x2631bc3c32100, color 0x631bc5432100, color 0x4361bb345a100, color 0x3631b4545a100, skip 655], branch [color
  0x49b1843c32100, color 0x20193c3c32180, color 0x1b1bc515a300, color 0x3031bc5432100, color 0x1821b4315ba00,
  skip 655], branch [color 0x231bc38b2100, color 0x3a18b4310a180, color 0xa1b4315ba00, color 0x3231bc50b2100,
  color 0x4321bb30dc200, skip 655], branch [color 0x3ca1bc5430100, color 0x3821b4345b900, color 0x2549320509281,
  skip 655, color 0x3021bc2c5b100], branch [color 0x498bc3932180, color 0x4498bc3c32100, color 0x1ca0b9b934200,
  skip 655, color 0x3498bc2932180], branch [color 0x621bb315c200, color 0x4621bc3c5b100, color 0x42193b3412180,
  skip 655, color 0x4321bb295c200], branch [], branch [], branch [], branch [], skip 655, branch []]

private def tree52_642 (α : Type) (skip color : Nat → α) (branch : List α → α) : α :=
  branch [branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 255, skip 255, skip 255, skip 255, skip
  255, skip 255, skip 255, skip 255, skip 255, skip 255, branch [skip 479, skip 479, skip 479, skip 479, skip
  479, skip 479, skip 487, skip 487, color 0x44d1b4315ba00, color 0x44b1bb295c200], skip 772, branch [color
  0x30a1bc5432100, color 0xa53b315a180, color 0x30d1b4315ba00, skip 255, color 0x2ba0bc3932180, color
  0x58d13d39b4200, skip 255, skip 255, color 0x40b53a200d281, skip 255], branch [color 0x35a1bc5432100, color
  0x5a1bc5432100, color 0x25b1bc50b2100, skip 1028, color 0x2da0b9b9b2100, color 0x25d1bc3c32100, skip 1028, skip
  1028, color 0x9353a2030a81, skip 255], branch [skip 255, skip 772, color 0x32d1b430dba00, color
  0x3aa63c5132180, color 0x2a1bc3c32100, color 0x5aa13c3c32180, color 0x9353e380d201, color 0x42a1bc5432100,
  color 0x1ad1b4315ba00, skip 255], branch [skip 255, skip 772, skip 772, skip 255, skip 1028, color
  0x2820bc3932180, color 0x9b53e380d201, color 0x4021bc5432100, color 0x4051bb315c200, skip 255], skip 255, skip
  772, skip 772, skip 772, skip 255, skip 255, branch [skip 255, skip 255, color 0x1c98b9b934200, skip 255, skip
  255], branch [skip 255, skip 255, color 0x45a13b3412180, skip 255, skip 255], skip 255, skip 255, skip 255,
  branch [], skip 255, skip 255], (part52_642_0 α skip color branch), branch [skip 7, skip 7, skip 7, skip 7,
  skip 7, skip 7, skip 15, skip 15, branch [color 0x1955e080b2501, skip 780, color 0x835ab92e1a03, color
  0x413513d89c04, color 0x2535ab9098203, color 0x48a1bb315c200, color 0x60a1bc545b100, color 0x4e5b2b9098203,
  color 0x11de204b0d01, color 0xa1b4315ba00, color 0x5a31bc5158b00, color 0xb23c5132180, color 0x30a1b4315ba00,
  skip 15, skip 15, skip 15, skip 15, skip 15, skip 15, color 0x40b1bc295a300], branch [color 0x1955e204b0d01,
  skip 796, color 0x511de2048bd01, color 0x151de204b0d01, skip 495, color 0x6121bc545b100, color 0x4a5b2b9098203,
  color 0x5921bc545b100, color 0x3a1b4315ba00, color 0x59323c51da300, color 0x63b2045132180, color
  0x3121b430dba00, color 0x4519620489501, color 0x4ba0b4315b980, color 0x6130aa2298583, color 0x91de2048bd01,
  color 0x4121bc545b100, color 0x211d62048d281, color 0x41323c29da300], branch [color 0x1d13513809c04, skip 796,
  color 0x2910891d30285, color 0x29108921b0285, color 0x4a21b4315ba00, color 0x221bc545b100, color
  0x496513b09c04, color 0x23562018d301, color 0x2110891d30285, color 0x59b23c515a300, color 0x31823c3102180,
  color 0x3221b430dba00, color 0xd15d144ba809, color 0x49a0bb315c180, color 0x221bb315c200, color
  0x20d58e01a3d01, color 0x10b50e01a5301, color 0x10d5e201b0d01, color 0x41b23c295a300], branch [color
  0x45850a18b5281, color 0x199331380dc04, color 0x4bdb2e1098203, color 0x15b562180d301, color 0x15d0621cb0d01,
  color 0x1d850a18b5281, color 0x195513b09c04, color 0x59850a58b5601, color 0x6321bc28db200, skip 27, skip 27,
  skip 27, skip 27, skip 27, skip 27, skip 27, skip 651], skip 796, branch [color 0x459de2050ba81, color
  0x2994d85394202, color 0x4bc32e1098203, color 0x50bb2b9298203, color 0x8c32b9298203, color 0x28db2b9418203,
  color 0x183184295a300, color 0x5b21bc28b0200, color 0x1bb2ac9098203, color 0x29bc60523c582, color
  0x60b0ab9298203, color 0xa9de2050bb01, color 0x284bdcd23c002, color 0x4993513828984, skip 655], branch [color
  0x4aa1845133a00, color 0x6101bb2c52100, color 0x485b2b9098203, color 0x5901bc52b2100, color 0x41de204b0d01,
  color 0x121842c33a00, color 0x5b01bc295a300, color 0x61218428b3a00, color 0x4419620589501, color
  0x4a80bc3932180, color 0x6030ab9298203, color 0x1313503809c04, color 0x4101bc2c32100, color 0xc1de50520a81,
  skip 655], branch [color 0x9a1bb28cc200, color 0x61a1bb28d4100, color 0x4a5b2b9098203, color 0x59a1bb28dc100,
  color 0x11de204b0d01, color 0x1a1bb28dc200, color 0x9b1bc295a300, color 0x1b01bc28da300, color 0x4119620589501,
  color 0x49a0bb290c180, color 0x6230ab9298203, color 0x1bcbdcd243802, color 0x41a1bc28db100, color
  0x2dcbdcd23c002, skip 655], branch [skip 479, skip 479, skip 479, skip 479, skip 487, skip 487, skip 495, color
  0x34a1bb295c200], branch [skip 1632, skip 1632, skip 1632, skip 1632, skip 1632, skip 1632, skip 1640, skip
  1640, skip 655, color 0x4321bb2954200], branch [color 0xa53b315c180, color 0x60a1bd5134200, color
  0x2ba538b934180, color 0x64b0ab9298203, color 0x40a53431db900, color 0x40a53b315c180, color 0x209d62030d281,
  color 0x40b1bc295a300], branch [color 0x35a1b4345b900, color 0x1db1845432100, color 0x25b1bc50b2100, color
  0x3de1bc5432100, color 0x2da0b9b9b4100, color 0x2591bc3c32100, color 0x45a1bb3458100, color 0x9de5500a301,
  color 0x81de20530a81, color 0x45b1bc52b2100], branch [color 0x1ab1bc515a300, color 0x32a1b430dba00, color
  0x3aa63c515b180, color 0x608b2a1298583, color 0x81de2048bd01, color 0x42a1bc545b100, color 0x1aa1b4315ba00,
  color 0x42b1bc295a300], branch [color 0x3021b4315ba00, color 0x1821845133a00, color 0x3821bb315c200, color
  0x2820bb315c180, color 0x4021bb3158200, color 0x4021bc545b100, color 0x4021bb315c200, color 0x3021bb295c200],
  branch [color 0x4db0bc3932180, color 0x35a13c39db200, color 0x4321bc5430900, color 0x2d4bdcd23c002, color
  0x35a1bb515c200, skip 655], branch [color 0x61b184395a300, color 0x20313c3c32180, color 0x1b184515a300, color
  0x41b1845432100, color 0x1c2183315ba00, skip 655], branch [color 0x3b21bb30dc200, color 0x3b20b4310b980, color
  0x30a1bc5130200, color 0x4231bc50b2100, color 0x4321bb30dc200, skip 655], branch [color 0x4621bc3c30900, color
  0x1419520509581, color 0xc190e0521281, skip 655, color 0x43b1bc295a300], branch [color 0x3ca0bc5130180, color
  0x43a0b1b1db900, color 0x1ca0b9b934200, skip 655, color 0x44b0bc2932180], branch [color 0xc1d8a0533a81, color
  0x4211bc3c32100, color 0x28cbdcb23c002, skip 655, color 0x4321bb295c200], branch [], branch [], branch [],
  branch [], skip 655, branch []], branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 15, skip 15, skip
  15, branch [color 0x145e21cb0d01, color 0x2313ac50e3d82, color 0x512de23cb0d01, color 0x5145aa2cb0d01, color
  0x3b0be4d243d82, skip 479, color 0x3135d2548e281, color 0x4861d13b09c04, color 0x5135e5500a301, color
  0x1945d25030a81, color 0x593238d1da300, color 0x6130bc51da100, color 0x3389b4315ba00, skip 15, skip 15, skip
  15, skip 15, skip 15, skip 15, color 0x4130bc29da300], branch [color 0x1388645203d82, color 0x2b8844d203d82,
  color 0x1b88645203d82, color 0x5b88645203d82, skip 479, color 0x2e10645083a02, color 0x4a8862d103d82, color
  0x1e08645103a02, color 0x2998bb3102180, color 0x59b238d102300, color 0x61b0bc5402100, color 0x3209bb3104200,
  color 0x460864d203d82, color 0x4980bc3c32100, color 0x2e08643203d82, color 0x180be4525b802, color
  0x10b5ae2d20b01, color 0x4198bb3102180, color 0x41b0bc2902300], branch [skip 479, color 0x3035e21d0ca81, color
  0x4bd32e1098203, color 0x15b562180d301, color 0x45e21cb0d01, color 0x1db562180d281, color 0x402d8a18b6501,
  color 0x6348bc29b2100, color 0x10450a18b5281, skip 27, skip 27, skip 27, skip 27, skip 27, skip 27, skip 27,
  skip 651], branch [skip 479, skip 796, color 0x4a8ac55163d82, color 0x5d28bb31da100, color 0x2d18bc2932180,
  color 0x528b4315ba00, color 0x5d31b8a95a300, color 0x6350bc29b2100, color 0x3528b4310ba00, skip 796, skip 796,
  skip 796, skip 796, skip 796, skip 796, skip 796, skip 655], branch [skip 479, color 0x2028b431d3900, color
  0x48432b9298a03, color 0x5828bc51b2100, color 0x2818bc2932180, color 0x28b4315ba00, color 0x3028bc51b2100,
  color 0x3028bb310c200, color 0x4c29623d89501, color 0x48288439b2100, color 0x2983e4320bd82, color
  0x4028bc51b2100, color 0x4018bb295a180, color 0x2983e4520b802, skip 655], branch [skip 479, color
  0xb93dcd0e4202, color 0x14d19b09404, color 0x1b93dc8ce4202, color 0x4b93e50a3c582, color 0xb8864d104582, color
  0x5b29b8895a300, color 0x30a8bb310c200, color 0x203ac4909ad83, color 0x18352a2d8d301, color 0x2893e4320bd82,
  color 0x1b93dc8a64002, color 0x2b93dc8a3c002, color 0x2b93e48a5c002, skip 655], branch [skip 479, color
  0x21a9b430d3900, color 0x4b8ae55143d82, color 0x59a8bb340a100, color 0x61a8bb310a180, color 0x1a8bb310c200,
  color 0xb28bc190a300, color 0x6328bb518a100, color 0x438be4d243d82, color 0x49a98438b2100, color
  0x2b93e4320bd82, color 0x1b8be4d243802, color 0x41a8bb340a100, color 0x41a8bb310a180, skip 655], skip 479,
  branch [skip 1632, skip 1632, skip 1632, skip 1632, skip 1640, skip 1640, skip 655, skip 2046], branch [color
  0x60b1bc545a100, color 0x3089b4315ba00, color 0x4b80bc39b2100, color 0x2c13e2b20bd82, color 0x10b52a280d301,
  color 0x409d3b315a180, color 0x2c92e4520b802, color 0x40b1bc295a300], branch [color 0x5930bc51da300, color
  0x2589bb345a100, color 0x413561100a301, color 0x2c13e4318ba02, color 0x93562380d301, color 0x4598bb345a100,
  color 0x2993e4048ba02, color 0x3428bc51b2100], branch [color 0x3298bc5132180, color 0x3298bc5432100, color
  0x2298bb310a180, color 0x6298bc3932180, color 0x4a80b9b9b2100, color 0x2298bc3932180, color 0x298bc5132180,
  color 0x4298bc5432100, color 0x1a98b4315ba00, color 0x3298bc2932180], branch [color 0x5831b8d15b200, color
  0x6030bc51da100, color 0x41b561100d281, color 0x4800bc39b2100, color 0x9b562380d281, color 0x9b52a280d301,
  color 0x4018bb315a180, color 0x4028bb315c200], branch [color 0x4b00bc39b2100, color 0x25b138b9da300, color
  0x35b0bc51d8900, color 0x4598bb315a180, color 0x35b0bc195b200, skip 655], branch [color 0x3e30bc51da100, color
  0x2630bc39da100, color 0x430bc51da100, color 0x1318bc5132180, color 0x3430bc51da100, skip 655], branch [color
  0x6309b4315ba00, color 0x3200bb398a100, color 0x309b4315ba00, color 0x4209bb345a100, color 0x4218bb310a180,
  skip 655], branch [color 0xc312a2d09301, color 0x4398bb315a180, color 0xc35e11520a81, skip 655, color
  0x4629b8b95a300], branch [color 0x3c80bc51b0100, color 0x4480b9b9b2100, color 0xd45b60520a81, skip 655, color
  0x43288439b2100], branch [color 0x1a93e4320b802, color 0xa93e4320b802, color 0x4218bb315a180, skip 655, color
  0x4328bc395b200], branch [], branch [], branch [], branch [], skip 655, branch []], branch [skip 7, skip 7,
  skip 7, skip 7, skip 7, skip 7, skip 15, skip 15, skip 15, skip 15, branch [color 0x6358a1896501, color
  0x49363a5be0d01, color 0x20bdab9298203, color 0x4962129ab0085, color 0x29608921b0285, skip 479, color
  0x21923430d3900, color 0x4c6513b09c04, color 0x59923c50b2100, color 0x29923c50b2180, color 0x59b13c50da300,
  color 0x31923c50b2100, color 0x1923b30da180, skip 15, skip 15, skip 15, skip 15, skip 15, skip 15, color
  0x41b13c28da300], branch [skip 479, color 0x103532190ca81, color 0x4ba32e1098203, color 0x11350a1815301, color
  0x35e21c90d01, color 0x19350a1815281, color 0xdb13c29da300, color 0x4b11bc28b2100, color 0x10450a18b5581, skip
  27, skip 27, skip 27, skip 27, skip 27, skip 27, skip 27, skip 651], branch [skip 479, skip 796, color
  0x2c2bacb143d82, color 0x5d11bc28b2100, color 0x142bacb23c582, color 0x5213b28dc200, color 0xd313c29da300,
  color 0x3511bc28b2100, color 0x5313b28da180, skip 796, skip 796, skip 796, skip 796, skip 796, skip 796, skip
  796, skip 657], branch [skip 479, color 0x29939034c3a02, color 0x4a3b2b9098203, color 0x523b2b8a98203, color
  0xa3b2b8a98203, color 0x2a3b2b8c18203, color 0x6311bc28b2100, color 0x18313c28da300, color 0x4131623d90d01,
  color 0x18a0ab9298203, color 0x29c3e0323c582, color 0x12b50a3d95301, color 0xd35523960d81, color
  0x50a0ab9298203, skip 655], branch [skip 479, color 0x6091bb2c52100, color 0x49c3503809404, color
  0x5891bc52b2100, color 0x29c351380dc04, color 0xa13b29dc200, color 0x5b11bc2c58b00, color 0xb13b2c5a180, color
  0x4b99208a90308, color 0x91bc2c32100, color 0x4890bb2c0a180, color 0x20a0ab9298583, color 0x4320ab9288203,
  color 0x49c351100d984, skip 655], branch [skip 479, color 0x2291b430d3900, color 0x48232b9098203, color
  0x5a91bc50b2100, color 0x3020ab9288203, color 0x2a13b3094200, color 0xab13c5192300, color 0x3291bc50b2100,
  color 0x2038ab9298583, color 0x4a918438b2100, color 0x4a90bb340a180, color 0x4045e23930d01, color
  0x4291bc50b2100, color 0x845d25130a81, skip 655], skip 479, branch [skip 1632, skip 1632, skip 1632, skip 1632,
  skip 1632, skip 1632, skip 1640, skip 1640, skip 657, skip 2046], branch [color 0x3091bc5432100, color
  0x953b345a180, color 0x391bc38b2100, color 0x2b90b4340a180, color 0xc11bd50b2100, color 0x40953b345a180, color
  0x54a32b9098203, color 0x40b1bc295a300], branch [color 0x3591bc50b2100, color 0x591bc50b2100, color
  0x6591bc38b2100, color 0x2b90b1b18a100, color 0x411bc50b2100, color 0x4591bb30da100, color 0x250b2b9298583,
  color 0x3411bc28b2100], branch [color 0x5ab13b50da180, color 0x3291bc50b2100, color 0x3a963c50b2180, color
  0x291bc38b2100, color 0x40b5e23810d01, color 0x4291bc50b2100, color 0x1aa139d0b4200, color 0x42b13b28da180],
  branch [color 0x30213430dba00, color 0x3011bc50b2100, color 0x30213c30da180, color 0x38213b30dc200, color
  0x4811bc38b2100, color 0x2820bb310a180, color 0xa13431dba00, color 0x4011bc50b2100, color 0x40213b3092180,
  color 0x30213b28dc200], branch [color 0x311bc38b2100, color 0x48b0b4390a180, color 0x4311bc5430900, color
  0x45b13b5092180, color 0x35a13b18dc200, skip 655], branch [color 0x6311bc38b2100, color 0x3e10b1b18a100, color
  0x311bc50b2100, color 0x41313b5092180, color 0x3411bb50da100, skip 655], branch [color 0x60313b38da180, color
  0x31918438b2100, color 0x40313b50da180, color 0x3011bc50b2100, color 0x30193450da180, skip 655], branch [color
  0x4611bc3c30900, color 0x420aab9498583, color 0xc35e11520a81, skip 655, color 0x43b13c28da300], branch [color
  0x3c91bc50b0100, color 0x4011bb30da100, color 0xd35b60120a81, skip 655, color 0x3011bc28b2100], branch [color
  0x390b4340a180, color 0x4390b1b18a100, color 0x1b90b1b18ba00, skip 655, color 0x44b0bb290a180], branch [],
  branch [], branch [], branch [], skip 657, branch []], skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 15,
  skip 15, skip 15, skip 15, skip 15, branch [branch [skip 479, skip 479, skip 11, skip 11, skip 15, skip 15,
  skip 479, skip 11, skip 11, skip 11], branch [skip 1632, skip 1632, skip 11, skip 11, skip 15, skip 15, skip
  639, skip 11, skip 11, skip 11], branch [color 0x48b53c29b2100, color 0xb53c2932180, color 0x15058a18b6281,
  color 0x3058a18b6501, color 0x43bae4d23c102, color 0x45058a18b6281, skip 639, color 0xc41bd52b2100, color
  0x58953c2c32180, color 0x58c1bd2934200], branch [skip 11, color 0x5b1bc52b2100, color 0x125d32180d281, skip 15,
  color 0x595d62180d301, color 0x3ab8c194a8203, skip 639, skip 27, color 0x2c41bb32da100, color 0x9053098a5281],
  branch [skip 11, skip 11, color 0x1005621c8d281, skip 15, skip 15, color 0x6238a99288583, skip 639, skip 27,
  skip 27, color 0x5ac1bb291c200], branch [skip 11, skip 11, skip 11, skip 15, skip 15, skip 15, skip 639, skip
  27, skip 27, skip 27], skip 11, skip 11, skip 11, skip 11, skip 15, skip 15, skip 15, skip 15, skip 639, skip
  11, skip 11, skip 11, skip 11, skip 11], branch [branch [skip 479, skip 479, skip 479, skip 479, skip 15, skip
  15, skip 479, skip 15, skip 15, skip 15], skip 780, branch [color 0x30d1bc2c32100, color 0xb53c2932180, color
  0x30d1b4295ba00, color 0xd53c29b2100, color 0x4bd0bc2932180, color 0x455dba4830a81, skip 639, color
  0x40d53c29b2100, color 0x40d53b295a180, color 0x6099bd2934200], branch [color 0x35d1bc2c32100, color
  0x5b1bc52b2100, color 0x35d1bb28da100, skip 15, color 0x4dd0b9a9b2100, color 0x15d1bb295c200, skip 639, color
  0x5d1bc2c32100, color 0x2c51bb32da100, color 0x6419bc52b2100], branch [skip 780, skip 780, color
  0x32d1bb28dc200, skip 15, skip 15, color 0x92bc4c233d82, skip 639, skip 796, skip 796, color 0x6299bb291c200],
  branch [skip 780, skip 780, skip 780, skip 15, skip 15, skip 15, skip 639, skip 796, skip 796, skip 796], skip
  780, skip 780, skip 780, skip 780, skip 15, skip 15, skip 15, skip 15, branch [skip 15, skip 15, skip 15, skip
  15, skip 639], skip 15, skip 15, skip 15, skip 15, skip 15], branch [branch [skip 479, skip 479, skip 479, skip
  479, skip 15, skip 15, skip 479, skip 15, skip 15, skip 15], branch [skip 1632, skip 1632, skip 1632, skip 15,
  skip 15, skip 639, skip 15, skip 15], branch [color 0x60b53c29b2100, color 0x28853c2932180, color
  0x58b1bd2934200, color 0x1c8b2b9298203, color 0x2c9be0523c582, color 0x64bb2e1098203, skip 639, color
  0x10ad62580bb01, color 0x28c53b315a180, color 0x54c32b9098203], branch [color 0x1d81bc52b2100, color
  0x5931bc28b5a00, skip 15, color 0x2c3be054b9a02, color 0x3d08ab9298203, skip 639, color 0x2c41bb32da100, color
  0x3d0b2b9298203], branch [color 0x62b1bc2c32100, color 0x2923289098203, skip 15, skip 15, color
  0x608b2a1298583, skip 639, color 0x92d62380d301, color 0x508b2b9298203], branch [color 0x6031bc52b2100, color
  0x1801bb295c200, skip 15, skip 15, skip 15, skip 639, color 0x9ad32380d281, color 0x1d552580ba81], branch [skip
  15, skip 15, skip 15, color 0x1431bc295a300, color 0x3619bb2c5a100, skip 655], branch [skip 15, skip 15, skip
  15, skip 15, color 0x3401bb291c200, skip 655], branch [skip 15, skip 15, skip 15, skip 15, skip 15, skip 655],
  skip 15, skip 15, skip 15, skip 15, skip 639, skip 15, skip 15, skip 15, skip 15], branch [branch [skip 479,
  skip 479, skip 479, skip 15, skip 15, skip 479, skip 15, skip 15], branch [skip 1632, skip 1632, skip 1632,
  skip 1632, skip 15, skip 15, skip 639, skip 15, skip 15, skip 15], branch [color 0xb53c2932180, color
  0x6089bd2934200, color 0x1cbb2b9098203, color 0x2bbc648a3c582, color 0x449b503809184, skip 639, color
  0x2c453b3158980, color 0x2c9b503809184], branch [color 0x58b1bc52b2100, color 0x5b1bc52b2100, color
  0x65b1bc28b2100, skip 15, color 0x2c3bdc09bd202, color 0x3b38ab9298203, skip 639, color 0x5c1bc52b0900, color
  0x2c11bc52b2100, color 0x52bb439098203], branch [color 0x1ab1bc2958b00, color 0x3289bb295c200, skip 15, skip
  15, color 0x429b51380d984, skip 639, color 0x193bdc8a3c002, color 0x1ac1bc295b200], branch [color
  0x5831bc2930a00, color 0x1831bb295c200, skip 15, skip 15, skip 15, skip 639, color 0x841bc295b200, color
  0x2841bc515b200], branch [skip 15, skip 15, skip 15, color 0x2cbbdc0a3d002, color 0x35c1bb2958a00, skip 655],
  branch [skip 15, skip 15, skip 15, skip 15, color 0x1831bb295c200, skip 655], branch [skip 15, skip 15, skip
  15, skip 15, skip 15, skip 655], skip 15, skip 15, skip 15, skip 15, skip 639, skip 15, skip 15, skip 15, skip
  15], branch [skip 479, branch [skip 1632, skip 1632, skip 1632, skip 15, skip 15, skip 639, skip 15, skip 15],
  branch [color 0x30953c29b2100, color 0x3091b432dba00, color 0x4891843ab2100, color 0x2b90bc3ab2180, color
  0x4545d25030a81, skip 639, color 0x40953c29b2100, color 0xd45d35020a81], branch [color 0x3591bc52b2100, color
  0x3591bb28da100, skip 15, color 0x2d90b9b9b2100, color 0x15a9945133a00, skip 639, color 0x411bc52b2100, color
  0x945b55020a81], branch [color 0x1ab1bc295a300, color 0x3611bc52b2100, color 0x3291bb28dc200, skip 15, skip 15,
  color 0x6300aa1288583, skip 639, color 0x40d5e23830d01, color 0x4611bc52b2100, color 0x1c29bb315c200], branch
  [color 0x5829bb315c200, color 0x3011bc52b2100, skip 15, skip 15, skip 15, skip 639, color 0x9c5d2500ba81, color
  0x4011bc52b2100], branch [skip 15, skip 15, skip 15, color 0x4311bc2c30900, color 0x35c1bb295c200, skip 655],
  branch [skip 15, skip 15, skip 15, skip 15, color 0x3611bb2c5a100, skip 655], branch [skip 15, skip 15, skip
  15, skip 15, skip 15, skip 655], skip 15, skip 15, skip 15, skip 15, skip 639, skip 15, skip 15, skip 15, skip
  15], branch [skip 479, branch [skip 1632, skip 1632, skip 1632, skip 1632, skip 15, skip 15, skip 639, skip 15,
  skip 15, skip 15], branch [color 0x3099bc52b2100, color 0x9d3c2932180, color 0x99bc3ab2100, color
  0x2b98b4310a180, color 0x64a32b9098203, skip 639, color 0x4089bc52b2100, color 0x409d3b295a180], branch [color
  0x3599bc28b2100, color 0x5b1bb289a100, skip 15, color 0x2b98b1b28a100, color 0x1599bb28dc200, skip 639, color
  0x419bc28b2100, color 0x2c19bc50b2100], branch [color 0x1ab1bc289a300, color 0x62b1bb289a100, skip 15, skip 15,
  color 0x60a32a1298583, skip 639, color 0x4095e23830d01, color 0x4609bb329a100], branch [color 0x819bb295c200,
  color 0x3019bc28b2100, color 0x2831bb289c200, skip 15, skip 15, skip 15, skip 639, color 0x99bb295c200, color
  0x4019bc28b2100, color 0x2819bb30dc200], branch [skip 15, skip 15, skip 15, color 0x4309bc2c30900, color
  0x18b1bc295a300, skip 655], branch [skip 15, skip 15, skip 15, skip 15, color 0x4631bb289a100, skip 655],
  branch [skip 15, skip 15, skip 15, skip 15, skip 15, skip 655], skip 15, skip 15, skip 15, skip 15, skip 639,
  skip 15, skip 15, skip 15, skip 15], branch [skip 479, skip 479, skip 479, skip 479, skip 15, skip 15, skip
  479, skip 15, skip 15, skip 15, skip 479], branch [skip 1632, skip 1632, skip 1632, skip 1632, skip 15, skip
  15, skip 639, skip 15, skip 15, skip 15, branch []], branch [branch [color 0x2b38b9b9b2100, color
  0x1309bd3934200, color 0x4309bd5432100, color 0x360d3b1c5a100], branch [color 0x300d39b9b2100, color
  0x300d3b395a180, color 0x3009bc5432100, color 0x3009b4511ba00], branch [color 0xbd3c39b2100, color
  0x2b38b4310a180, color 0x30c1bd5130a00, color 0x430d3b315a180], branch [color 0x400d39b9b2100, color
  0x250de2050b281, color 0x3009bc3ab2100], branch [color 0xab8b9b9b2100, color 0x1a8d39b934200, color
  0x32b8bc3932180], branch [color 0x4139bc3930a00, color 0x455d25030a81, color 0x4309b4295ba00], skip 639, branch
  [], branch [], branch [], branch []], branch [branch [color 0x2b58b9b9b2100, color 0x35b9b43c5a100, color
  0x41d9bb345a100, color 0x35c1bc515b200], branch [skip 15, color 0x305931d1dba00, color 0x3059bc5432100, color
  0x1841b4315ba00], branch [skip 15, color 0x2b38b1b18a100, color 0xd9bc5432100, color 0x4359bb30da100], skip 15,
  branch [color 0x2c0b9b9b2100, color 0x1ac0b9b9b2100, color 0x32c0b9b9b2100], branch [color 0x159bb315c200,
  color 0x3941945133a00, color 0x4359bb3ada100], skip 639, branch [], branch [], branch [], branch []], branch
  [branch [skip 15, color 0x35a93b3c5a180, color 0x31a9bc5430900, color 0x1b29b4315ba00], branch [skip 15, color
  0x312931d1dba00, color 0x329bc5432100, color 0x1c29b4315ba00], branch [skip 15, skip 15, color 0xa9b4315ba00,
  color 0x4329bb30da100], skip 15, skip 15, branch [color 0xc150a3835281, color 0x4129bc395b200, color
  0x43613b3ada180], skip 639, branch [], branch [], branch [], branch []], branch [branch [skip 15, skip 15,
  color 0x4301bc5430900, color 0x4181bb315c200], branch [skip 15, skip 15, color 0x3601bc5432100, color
  0x430193315ba00], branch [skip 15, skip 15, color 0x3181b4515ba00, color 0x3181bc5432100], skip 15, skip 15,
  skip 15, skip 639, branch [], branch [], branch [], branch []], branch [skip 15, skip 15, skip 15, branch [],
  branch [], branch [], skip 655], branch [skip 15, skip 15, skip 15, skip 15, branch [], branch [], skip 655],
  branch [skip 15, skip 15, skip 15, skip 15, skip 15, branch [], skip 655], branch [skip 15, skip 15, skip 15,
  skip 15, skip 15, skip 15, skip 655], skip 15, skip 15, skip 15, skip 15, branch [skip 15, skip 15, skip 15,
  skip 15, skip 639], skip 15, skip 15, skip 15, skip 15, skip 15, branch []]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
private def cert52_642 := need_of_pair_third (52,642) tree52_642 (by
  rw [thirdPool_eq]
  decide +kernel)

private def tree52_704 (α : Type) (skip color : Nat → α) (branch : List α → α) : α :=
  branch [skip 3, skip 3, skip 3, skip 3, skip 3, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7,
  skip 7, skip 7, skip 7, skip 11, skip 11, skip 11, skip 11, skip 11, branch [skip 479, skip 768, branch [color
  0x60b13b29da100, color 0x28b1bb2902180, color 0x4b983b28da100, color 0x4b9938a8b2180, color 0x59242c9298203,
  color 0x40893b29da100, color 0x28993b32da180], skip 768, branch [skip 11, skip 11, skip 15, skip 15, color
  0x32993b28da180, skip 27, skip 27], skip 11, skip 11, skip 11, skip 15, skip 15, skip 15, branch [skip 11, skip
  11, skip 11, color 0xc91e26030d01], skip 11, skip 11, skip 11, skip 11], skip 479, skip 768, branch [branch
  [color 0x1b3938b9b2100, color 0x460931b1da100, color 0x53142c9298203], branch [color 0x30939b182100, color
  0x430939b182100, color 0x340931985ba00], branch [color 0x4b383b30da100, color 0x2b3930b0da180, color
  0x43093b31da100, color 0x430931b1dba00], branch [skip 784, skip 784, color 0x43083b29da100], branch [color
  0x41b93889b2100, color 0x1ab938b9b4200, color 0x32b938bab2180], branch [color 0x43093b39da100, color
  0x4d1d25030e01, color 0x55942c9298203], branch [], branch [], branch [], branch []], skip 768, branch [branch
  [skip 15, color 0xb2931b1da100, color 0x1b2931b1dba00], skip 768, branch [skip 15, skip 15, color
  0x3293b30da180, skip 768], skip 15, skip 15, branch [color 0x4489e23830d01, skip 768, color 0x3229bb395a180],
  branch [], skip 768, branch [], branch []], branch [skip 15, skip 15, branch [], branch [], branch [], branch
  []], skip 768, branch [skip 15, skip 15, skip 15, skip 15, branch [], branch []], branch [skip 15, skip 15,
  skip 15, skip 15, skip 15, skip 15, branch []], skip 15, skip 15, skip 15, branch [skip 15, skip 15, skip 15,
  skip 15, branch []], skip 15, skip 15, skip 15, skip 15, skip 15, branch []]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
private def cert52_704 := need_of_pair_third (52,704) tree52_704 (by
  rw [thirdPool_eq]
  decide +kernel)

private def tree84_642 (α : Type) (skip color : Nat → α) (branch : List α → α) : α :=
  branch [skip 255, branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 15, branch [skip 255, skip 255,
  color 0x2e510a3b04d01, color 0x46510a3b04d01, color 0x16510a3b04d01, skip 383, skip 383, color 0x5b9d333254100,
  color 0x2b9a333142180, color 0x3a1b33154200, color 0x63a53331c5100, color 0x39a333142180, color
  0x5d21b330c3a00, skip 15, skip 15, skip 15, skip 15, skip 15, skip 15, skip 639], branch [skip 255, skip 255,
  color 0x2083e551cbd82, color 0x3883e551dbc82, skip 383, skip 383, color 0x16558a1302d01, color 0x289a333142180,
  color 0xa1b33143a00, color 0x58a1b33453900, color 0x9a333142180, color 0x5a21b330c3a00, color 0xa1b33453900,
  color 0x2883e5e1bd482, color 0x6099333453a00, color 0x221b33150c00, color 0x409a333152180, color
  0x40a1b33153a00, skip 639], branch [skip 255, skip 255, color 0x2d558a1486501, skip 111, skip 383, skip 111,
  color 0x10558a134e001, color 0x591e333243900, color 0x1263331c3a00, color 0x61323651c2100, color
  0x11e333243980, color 0x5921b330c3a00, skip 111, skip 111, skip 111, skip 111, skip 111, skip 111, skip 639],
  branch [skip 255, skip 255, color 0x3e585d0a06482, color 0x23b865d885482, skip 383, skip 383, color
  0x10558e1324801, color 0x599a333452100, color 0x299a333142180, color 0x619a333452100, color 0x19a333142180,
  color 0x5a21b330c3a00, color 0x19a333452100, color 0x394a2a9ab2085, color 0x62213331c3a00, color
  0x19a333152400, color 0x419a333452100, color 0x419a333152180, skip 639], skip 255, skip 255, branch [skip 383,
  skip 383, color 0x12d58a1304d01, color 0x1bdbe0094d202, color 0x5ad10a5c86501, color 0xb83e58905482, color
  0x361c42952300, color 0x58a1b32943a00, color 0x1ad102058cd01, color 0x2bdbe00a3d482, color 0x2bdbe00a4d582,
  color 0x421b32950c00, color 0x2bdbe0023d482, color 0xb83dd524e002, skip 639], branch [skip 383, skip 383, color
  0x15458a1304d01, color 0x5921b332c3900, color 0x291e332c52180, color 0x121b332c3a00, color 0x3161c32c52100,
  color 0x5921b328c3a00, color 0x121c42c53100, color 0x2a03e550cbd82, color 0x61213329c3a00, color
  0x421b32953c00, color 0x4121b32c53900, color 0x42a1b33153a00, skip 639], branch [skip 383, skip 383, color
  0x10358e1524801, color 0x59a1b328c3900, color 0x29a63328c3980, color 0x1a1b328c3a00, color 0x61a1b328c3900,
  color 0x1b1c428d2300, color 0x1a1b328c3900, color 0x2bc3e0525bc82, color 0x61a13328c3a00, color 0x1a1b328d3c00,
  color 0x41a1b328c3900, color 0x1c21b328d3c00, skip 639], skip 383, skip 383, branch [skip 1183, color
  0x9d333142180, color 0x58a1b33143a00, color 0xa53331c3900, color 0x2b98b33142180, color 0x609d333143a00, color
  0x40a53331c3900, color 0x409d333152180, color 0x40a5331953a00, skip 639], branch [color 0x5a1b33453900, color
  0x35a1a330c3900, color 0x2b98b33452100, color 0x65a1a33453900, color 0x5a1c4545b100, color 0x45a1b33453900,
  color 0x45a1a4545b100, skip 639], branch [color 0x62a631b1c3900, skip 1343, color 0x2a631b1c3900, color
  0x229e333142180, color 0x29e333142180, color 0x419e333452100, color 0x1aa1b33143a00, skip 639], branch [color
  0x6021b33143a00, skip 1345, color 0x3821a4545b100, color 0x2818b33142180, color 0x4021b33143a00, color
  0x4021a4545b100, color 0x4021b33153a00, skip 639], branch [color 0x1e20b331c3900, color 0x2361c33452100, color
  0x631c4515a300, color 0x1631c4515a300, color 0x4621b33153a00, skip 639], branch [color 0x1a1b33453900, color
  0x602131b1c3a00, color 0x1b1c4515a300, color 0x4021b33453900, color 0x1821b33143a00, skip 639], branch [color
  0x321a330c3900, color 0x1da0b3310ba00, color 0x5a1b330c3a00, color 0x4321a330c3900, color 0x45a1b330d3a00, skip
  639], branch [skip 1200, color 0x4021b33453900, color 0x4021a43c53100, skip 639, skip 639], branch [color
  0x1a0b33153c00, color 0x41a0b331c3900, skip 1359, skip 639, skip 639], branch [color 0x6213331c3a00, color
  0x46211331c3a00, skip 1361, skip 639, skip 639], branch [], branch [], branch [], branch [], skip 639, skip
  639], branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 15, skip 15, branch [skip 255, skip 255,
  color 0x3993e00a4d582, color 0x2093e551cbd82, color 0x3893e551dbc82, skip 383, skip 383, color 0x261d86030cd01,
  color 0x61d86048a501, color 0xa1b33143a00, color 0x5bb1c42150b00, color 0x3082343152180, color 0x60a1b33143a00,
  skip 15, skip 15, skip 15, skip 15, skip 15, skip 15, skip 639], skip 111, branch [skip 255, skip 255, color
  0x1b905d5203c82, skip 111, skip 383, skip 111, color 0x2e485d5103c82, color 0x1e104cd483a02, color
  0x3e485d5103c82, color 0x59b204515a300, color 0x3182343102180, color 0x32218330c3a00, skip 111, skip 111, skip
  111, skip 111, skip 111, skip 111, skip 639], skip 255, skip 255, branch [skip 383, skip 383, color
  0x49cae0514bd82, color 0x19cbe0514ba02, color 0x4993e0523cd82, color 0x9c8655103c82, color 0x321c40153b00,
  color 0x5b21b428d0200, color 0x4193e0524bd82, color 0x2994603a4d582, color 0x993e0324bd82, color
  0x421b32953c00, color 0x2993e0023d482, color 0x41a1b32950200, skip 639], branch [skip 383, skip 383, color
  0x4a13e2d0cbd82, color 0x5901b332c2100, color 0x41d82048e501, color 0x101b332c3a00, color 0x5b01c42952300,
  color 0x6101b328c3a00, color 0x441902058cd01, color 0x2a0b33143980, color 0x4c1d82050ca81, color
  0x401b32952400, color 0x4101b32c52100, color 0x4281b33153a00, skip 639], branch [skip 383, skip 383, color
  0x501b0e5924801, color 0x59a1b328c3900, color 0x11d8604a0d01, color 0x1a1b328c3a00, color 0x9b1c42952300, color
  0x1b01c428d2300, color 0x411902058cd01, color 0x2b93e5525bc82, color 0x491d82050ca81, color 0x1a1b328d3c00,
  color 0x41a1b328c3900, color 0x1c21b328d3c00, skip 639], skip 383, skip 383, branch [color 0xa5333143980, color
  0x60a1b33143a00, color 0x2ba0b33154180, color 0x451d82030ca81, color 0x40a53331c3900, color 0x40a5333153980,
  color 0x40a5331953a00, skip 639], branch [skip 1184, color 0x1d81b33452100, color 0x65a1b330c3900, color
  0x3de1b33452100, color 0x1da0b331c3900, color 0x2391b33452100, color 0x45a1b33450100, color 0x45a1b33453900,
  color 0x45a1b33453900, skip 639], branch [color 0x1ab1c4515a300, skip 1343, color 0x3aa644515b180, color
  0x481d02048d281, color 0x2a1b33153c00, color 0x42a1b33453900, color 0x1aa1b33143a00, skip 639], branch [color
  0x5821b33143a00, skip 1345, color 0x6021b33143a00, color 0x2820b33143980, color 0x4021b33140200, color
  0x4021b33453900, color 0x4021b33153a00, skip 639], branch [color 0x35a0c43953180, color 0x35a14439d3200, color
  0xdb1c4515a300, color 0x2c93c8023d582, color 0x45a1b33153a00, skip 639], branch [color 0x6181c43952300, color
  0x302141b9d3200, color 0x181c4515a300, color 0x4181b33452100, color 0x4181b33153a00, skip 639], branch [color
  0x60a1b33143a00, color 0x3620b4510b980, color 0x621b330c3a00, color 0x4621b330c3900, color 0x4621b330d3a00,
  skip 639], branch [skip 1199, color 0x541902050cd81, color 0x4621b33153a00, skip 639, skip 639], branch [color
  0x39a0b33150400, color 0x41a0b331c3900, skip 1359, skip 639, skip 639], branch [color 0xc1d82050ba81, color
  0x4121b33143a00, skip 1361, skip 639, skip 639], branch [], branch [], branch [], branch [], skip 639, skip
  639], skip 95, skip 95, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 15, skip 15, skip 15, skip 15,
  skip 15, skip 255, branch [skip 383, skip 95, branch [skip 1183, color 0xb5432952180, color 0x30d1c42953200,
  skip 255, color 0x2bd0b33142180, color 0x455dca4be0801, skip 255, skip 255, skip 255, color 0x4099b32953a00],
  branch [skip 1184, color 0x5d1b332c2100, skip 878, skip 15, skip 111, color 0x15d1b32943a00, skip 255, skip
  271, color 0x2c41b332c2100, skip 894], skip 95, skip 95, skip 255, skip 782, skip 95, skip 95, skip 15, skip
  15, skip 15, skip 15, skip 255, skip 15, skip 15, skip 15, skip 15, skip 15], branch [skip 383, skip 383,
  branch [skip 1183, color 0x2885332942180, color 0x58b1c42933a00, color 0x2c1be0524bd82, color 0x2c1be0524bd82,
  color 0xc1ae0324bd82, skip 639, color 0x2c83e28a4b802, color 0x28c5333142180, color 0x4099b32953a00], branch
  [color 0x1d81b332c2100, color 0x5931c428b3a00, skip 15, color 0x293be05239c82, color 0x93be031cd202, skip 639,
  color 0x2c41b332c2100, color 0x4599a332d3900], branch [color 0x62b1b42c52100, skip 1343, skip 15, skip 15,
  color 0xb9c605233c82, skip 639, color 0x2c9be0023d582, color 0x4299b3291ba00], branch [color 0x6031c452b2100,
  skip 1345, skip 15, skip 15, skip 15, skip 639, color 0x9adaa3d0c801, color 0x2841b33143a00], branch [skip 15,
  skip 15, skip 15, color 0x1631c42952300, color 0x4619b32953a00, skip 639], branch [skip 15, skip 15, skip 15,
  skip 15, color 0x1c01b32953a00, skip 639], branch [skip 15, skip 15, skip 15, skip 15, skip 15, skip 639], skip
  15, skip 15, skip 15, skip 15, skip 639, skip 15, skip 15, skip 15, skip 15], branch [skip 383, skip 383,
  branch [color 0xb5432952180, color 0x6089b32943a00, color 0x2c3be28a4d582, color 0x2c3be48a3d582, color
  0x2c3be28a4d582, skip 639, color 0x28c5333142180, color 0x2cbbda8a4d002], branch [skip 1184, color
  0x5b1c452b2100, color 0x3589a332c3900, skip 15, color 0x293be489bd202, color 0x3d38b39298203, skip 639, color
  0xc1b332c2100, color 0x2c11b332c2100, color 0x95be501cba02], branch [color 0x1ab1c42950b00, skip 1343, skip 15,
  skip 15, color 0x2cbc638a35582, skip 639, color 0x2c1b32950c00, color 0x1ac1b32943a00], branch [color
  0x5831c32950a00, skip 1345, skip 15, skip 15, skip 15, skip 639, color 0x441b32950a00, color 0x2841b33143a00],
  branch [skip 15, skip 15, skip 15, color 0x2cd3e50a4b802, color 0x35c1a32950c00, skip 639], branch [skip 15,
  skip 15, skip 15, skip 15, color 0x1841b32943a00, skip 639], branch [skip 15, skip 15, skip 15, skip 15, skip
  15, skip 639], skip 15, skip 15, skip 15, skip 15, skip 639, skip 15, skip 15, skip 15, skip 15], skip 95, skip
  95, skip 383, skip 95, branch [skip 1183, branch [color 0x380d31b1c2100, color 0x300d233954180, color
  0x4009b33452100, color 0x1809b33143a00], branch [color 0x309c33452100, color 0x2898b33143a00, color
  0x4309a33453900, color 0x430d233153980], branch [color 0x4009b33452100, color 0x400d2331d3900, skip 639],
  branch [skip 111, skip 111, skip 639], branch [color 0x4139b33140a00, skip 1361, skip 639], skip 639, branch
  [], branch [], branch [], skip 639], branch [skip 1184, branch [skip 15, color 0x3039133c52180, color
  0x1d9c4515a300, color 0x1841b33143a00], branch [skip 15, skip 111, color 0x341a330c3900, color
  0x4359a330d3900], skip 15, skip 111, branch [skip 111, skip 111, skip 639], skip 639, branch [], branch [],
  branch [], skip 639], skip 95, skip 95, branch [skip 15, skip 15, skip 15, branch [], branch [], branch [],
  skip 639], branch [skip 15, skip 15, skip 15, skip 15, skip 111, branch [], skip 639], skip 95, skip 95, skip
  15, skip 15, skip 15, skip 15, skip 639, skip 15, skip 15, skip 15, skip 15, skip 15, branch []]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
private def cert84_642 := need_of_pair_third (84,642) tree84_642 (by
  rw [thirdPool_eq]
  decide +kernel)

private def tree84_648 (α : Type) (skip color : Nat → α) (branch : List α → α) : α :=
  branch [skip 3, skip 3, branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, branch [skip
  11, skip 11, color 0x2e038a1304d01, color 0x46050e1302501, color 0x121d02030cd01, skip 383, skip 383, color
  0x28e1b32143980, color 0xa1b33143a00, color 0x66050a1302d01, color 0xe1b32143980, color 0x63a1b330d4200, skip
  15, skip 15, skip 15, skip 15, skip 15, color 0x609d02030cd01], branch [skip 11, skip 11, skip 774, color
  0x161d02030cd01, skip 383, skip 383, color 0x59623331c3900, color 0x6521833143a00, color 0x5d31c6215bb00, color
  0x6501b32143980, color 0x6121b330c3a00, color 0x6521b33143980, color 0x6521b33143a00, color 0xd1b82030cd01,
  color 0x41623331c3900, color 0x41623331d3a00, color 0x41324629d3b00], branch [skip 11, skip 11, skip 774, color
  0x2294dab885482, skip 383, skip 383, color 0x5d620331c3900, color 0x2d61832143980, color 0x29102d9d32085, color
  0x531832143980, color 0x65320318c3a00, color 0x3a944ae483d82, color 0x221b33143a00, color 0x10d30601a0d01,
  color 0x45620331c3900, color 0x41e2033153980, color 0x60d30601a0d01], skip 11, skip 11, skip 774, skip 774,
  skip 774, skip 383, skip 383, branch [skip 1184, color 0x5a1b33143980, color 0x65a1b330c3900, color
  0x2da3b1b1d4100, color 0x2593b331c2100, color 0x81b8a1304d01, color 0x15a1b33143980, color 0x45a1b33153a00,
  color 0x45a1b332c3900], branch [skip 774, skip 1343, color 0x62a1b33143980, color 0x42a1b30143980, color
  0x42a631b1c3900, color 0x42e1a33153980, color 0x32a1b32943980], branch [skip 774, skip 1345, color
  0x2821b33143980, color 0x4021b30143a00, color 0x4021b33143a00, color 0x4021b33153980, color 0x3021b32943a00],
  skip 774, skip 774, skip 774, branch [color 0x38a1b33140180, color 0x39a3b309d4100, skip 1359, color
  0x3ae1b32143980, color 0x53946283cd582], skip 774, branch [], skip 774, branch [], skip 774, branch [], skip
  774], branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 15, branch [skip 11, skip
  11, color 0x53ab0a1483d01, color 0x56450a1304d01, skip 99, skip 383, skip 383, color 0x20450a134e001, color
  0x6430a154e281, color 0x593640a1d3b00, color 0x31624331d3900, color 0x310a4331d3a00, skip 15, skip 15, skip 15,
  skip 15, skip 15, color 0x41324629d3b00], branch [skip 11, skip 11, skip 99, color 0x3adbdae085482, skip 383,
  skip 383, color 0x20450e1324801, color 0x299e332043980, color 0x5d32409903b00, color 0x22dbdae085482, color
  0x350a43185ba00, color 0x3d020331dc100, color 0x1e450a1304a81, color 0x180ae4e4db802, color 0x280ae4e4db802,
  color 0x419a333053980, color 0x500ae4e4db802], skip 11, skip 11, skip 99, skip 99, skip 99, skip 383, skip 99,
  branch [skip 1184, color 0x3589c33153a00, color 0x4a430a1064a81, color 0xa438a1304d01, color 0xa450a1304d01,
  color 0x2430a102cd01, color 0x2450a1304d01], branch [color 0x5a98b33142180, color 0x629e333142180, skip 99,
  color 0x3a8631b1c2100, color 0x229bb33142180, color 0x298b33142180, color 0x429e330942180, color
  0x429e233153980, color 0x329e332942180], branch [skip 99, color 0x31c30a1504a81, color 0x2003b331d4100, color
  0x9c38a1304a81, color 0x29c50a132c801, color 0x9c50a1304a81, color 0x4029b33143a00], skip 99, skip 99, skip 99,
  branch [skip 1200, color 0x1381b33142180, color 0x4203b331d4100, color 0x8450a1304d01, color 0x4303c329d2100],
  skip 99, branch [], branch [], skip 99, skip 99, branch [], skip 99], branch [skip 7, skip 7, skip 7, skip 7,
  skip 7, skip 7, skip 7, skip 7, skip 15, skip 15, branch [skip 11, skip 11, color 0x16350a3d84d01, skip 782,
  skip 107, skip 383, skip 383, color 0x5d11b320c3900, color 0x2d11b320c3980, color 0x529062b403c82, color
  0x6511b320c3900, color 0x511b320c3980, skip 15, skip 15, skip 15, skip 15, skip 15, color 0x60b5621580d01],
  skip 11, skip 11, skip 870, skip 798, skip 123, skip 383, skip 383, branch [skip 1184, color 0x591b330c2100,
  color 0x2d93b1b0c2100, color 0x591b330c2100, color 0x4591b330d2100, color 0x4591a330d3900, color
  0x3591b328c2100], branch [color 0x5a91b330c2180, color 0x6291b330c2100, color 0x293b1b0c2100, color
  0x291b330c2180, color 0x4291b330c2100, color 0x4291a330d3980, color 0x3291b328c2180], branch [color
  0x5811b330c3a00, skip 870, skip 870, color 0x2011b330c3900, color 0x2811a330c3980, color 0x4011b330c3a00, color
  0x4011a330c3900, color 0x4021b310d2180, color 0x3011b328c3a00], skip 870, skip 870, skip 870, branch [skip
  1200, color 0x4013b1b0d2100, color 0x4011a330d3900, color 0x3811b320c3900, color 0x3011b328c2100], skip 870,
  branch [], branch [], skip 870, skip 870, branch [], skip 870], skip 7, skip 7, skip 7, skip 7, skip 7, skip 7,
  skip 7, skip 7, skip 15, skip 15, skip 15, skip 11, skip 11, branch [skip 383, skip 383, branch [color
  0x1d81b332c2100, color 0x2a150a3d83501, color 0x39a8bd9d2a085, color 0x93ae031cd582, color 0xd42b331a9404,
  color 0x2dc1b332c2100, color 0x2902e5d9cb802], branch [skip 11, skip 1343, skip 15, color 0xa9c6033cd582, color
  0x1ab3c1a952300, skip 27, color 0x429e232953980], branch [skip 11, skip 11, skip 15, skip 15, color
  0x109862bc85582, skip 27, skip 27], skip 11, skip 11, skip 11, skip 15, skip 15, skip 15, branch [skip 11, skip
  11, skip 11, skip 1411], skip 11, skip 11, skip 11, skip 11], branch [skip 383, skip 383, branch [skip 1184,
  color 0x5b1c32952180, color 0x65b1a328c3900, color 0x593be289bd482, color 0x28bbe289cd582, color
  0x65b3c329d2100, color 0xc1b332c2100, color 0x2d91b332c2100, color 0x28bbda89cd002], branch [skip 782, skip
  1343, skip 15, color 0x3abc638cb5582, color 0x62b1c32952180, skip 798, color 0x1ac1b32943a00], branch [skip
  782, skip 1345, skip 15, skip 15, color 0x6031c32953a00, skip 798, color 0x2841a33143980], skip 782, skip 782,
  skip 782, skip 15, skip 15, skip 15, branch [skip 15, skip 15, skip 15, skip 1411], skip 15, skip 15, skip 15,
  skip 15], branch [skip 383, skip 107, branch [skip 1184, color 0x3591a328c3900, color 0x1d93b329c2100, color
  0x6593b329c2100, color 0x3593b329c2100, color 0x591b332c2100, color 0x4591a332d3900], branch [color
  0x5ab1b62942180, color 0x62b1b62942180, skip 107, skip 15, color 0x6293b1a9d4200, color 0x3629b33942180, color
  0x4281b32942180, color 0x429631a9c2100, skip 123], branch [skip 107, color 0x3011a332c3900, skip 15, skip 15,
  color 0x3029b33954200, skip 123, color 0x4011a332c3900], skip 107, skip 107, skip 107, skip 15, skip 15, skip
  15, branch [skip 15, skip 15, skip 15, skip 1411], skip 15, skip 15, skip 15, skip 15], branch [skip 383, skip
  383, branch [skip 1184, color 0x599b328c2100, color 0x2d9bb1b0c2100, color 0x6399b328c2100, color
  0x2b99b330c2100, color 0x599b328c2100, color 0x4599b328d2100], branch [color 0x5a99b328c2180, color
  0x6299b328c2100, skip 15, color 0x6299a328c3980, color 0x3299b328c2180, color 0x299b328c2180, color
  0x4299b328c2100], branch [color 0x5819b328c3a00, skip 878, skip 878, skip 15, skip 15, color 0x2819b330c3a00,
  color 0x4019b328c3a00, skip 894, skip 894], skip 878, skip 878, skip 878, skip 15, skip 15, skip 15, branch
  [skip 15, skip 15, skip 15, skip 1411], skip 15, skip 15, skip 15, skip 15], skip 383, skip 383, branch [skip
  1184, branch [color 0x1039b33142180, color 0x4059b33142180, color 0x4059a33153980], branch [color
  0x2b5ba1b0d4100, color 0x359a330c3900, color 0x4311a330d3980], branch [color 0x2b8b1b1c2100, skip 1359, color
  0x435bb1a9c2100], branch [color 0x65bb331c2100, skip 1361, color 0x435ba329d4100], branch [color
  0xca38a1304d01, color 0x1339b33942180, color 0x425bb331d2100], branch [], branch [], branch [], branch []],
  branch [branch [skip 15, color 0x65a9a33143980, color 0xb2e31b1c2100, color 0x432e319953a00], branch [color
  0x1329a33143980, color 0x42e31b1c2100, color 0x462e319953a00], skip 1343, skip 15, branch [color
  0x629a33143980, color 0x3929b33142180, color 0x4329a32943980], branch [color 0x329b33942180, color
  0x4329b33942180, color 0x4229a33153980], branch [], branch [], branch [], branch []], branch [branch [skip 15,
  skip 15, color 0xc01b33143a00, color 0x4581b33152180], branch [skip 15, color 0x4601b33143a00, color
  0x1301a33143980], skip 1345, skip 15, skip 15, branch [color 0x4301b33945200, color 0x3a03b331c2100, color
  0x4201b33152180], branch [], branch [], branch [], branch []], branch [skip 15, skip 15, skip 15, branch [],
  branch [], branch [], branch []], branch [skip 15, skip 15, skip 15, branch [], branch [], branch []], branch
  [skip 15, skip 15, skip 15, skip 15, branch [], branch []], branch [skip 15, skip 15, skip 15, skip 15, skip
  15, branch []], skip 15, skip 15, skip 15, branch [skip 15, skip 15, skip 15, skip 15, skip 1411], skip 15,
  skip 15, skip 15, skip 15, skip 15, branch []]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
private def cert84_648 := need_of_pair_third (84,648) tree84_648 (by
  rw [thirdPool_eq]
  decide +kernel)

private def tree140_592 (α : Type) (skip color : Nat → α) (branch : List α → α) : α :=
  branch [skip 799, branch [skip 799, skip 799, skip 799, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7,
  skip 263, skip 807, branch [skip 807, skip 807, skip 807, color 0x4399a2d8cd01, color 0x543e1a058cd01, skip
  383, skip 383, skip 1567, skip 1567, skip 1567, skip 1347, color 0x32081b1953a00, skip 399, color
  0x4c3e1a030cd01, skip 407, color 0x45082331db900, skip 503, color 0x643e1a058cd01], skip 807, skip 807, skip
  807, branch [skip 383, skip 383, skip 1567, skip 2145, skip 1195, skip 1347, color 0x103e522c89e01, skip 399,
  color 0x183cd22b09e01, skip 407, skip 503, color 0x2db38a8bdc802, skip 1703], branch [skip 383, skip 383, skip
  1567, skip 2145, skip 1567, skip 1567, color 0x143e52058ca81, skip 399, color 0x4c3e52030ce01, skip 407, color
  0x2a4b8a8bb4802, color 0x243e52058ca81, skip 2183], branch [skip 383, skip 383, skip 1567, skip 2145, skip
  1567, skip 1567, skip 1347, skip 399, color 0x493e52030ce01, skip 407, color 0x3a20be1298203, skip 503, skip
  2183], skip 383, skip 383, skip 1567, skip 2145, skip 1567, skip 1567, skip 1347, branch [skip 399, skip 407,
  color 0x43091b3153a00, skip 503, skip 1705], skip 399, branch [skip 407, color 0x2ca90c8d33802, skip 503, color
  0x24be52030ca81, skip 1411], skip 407, branch [], skip 503, branch [], skip 2183, branch []], skip 799, skip
  799, skip 799, branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 263, skip 807, branch [skip
  807, skip 807, skip 807, skip 807, color 0x154662030cd01, skip 383, skip 383, skip 1567, skip 2145, skip 387,
  skip 1567, color 0x164652030ca81, skip 399, skip 2175, skip 407, color 0x25090ae4b3802, color 0x264652030ca81,
  color 0x654662030cd01], branch [skip 807, skip 807, skip 807, color 0x4419a2b0cd01, skip 383, skip 383, skip
  1567, skip 479, skip 387, skip 1567, color 0x14461a030ca81, skip 399, skip 2175, skip 407, color
  0x284952b0db802, skip 503, color 0x64461a030cd01], skip 807, skip 807, skip 807, branch [skip 383, skip 383,
  skip 1567, skip 479, color 0x2bc90a8904d82, skip 387, color 0x1046522b09e01, skip 399, skip 1695, skip 407,
  skip 503, color 0xdc952b0db802, skip 1703], branch [skip 383, skip 383, skip 1567, skip 479, skip 2145, skip
  387, skip 1567, skip 399, skip 2175, skip 407, color 0x2bc90a8c5b802, skip 503, skip 2185], skip 383, skip 383,
  skip 1567, skip 479, branch [skip 387, skip 1567, skip 399, skip 407, skip 1673, skip 503, skip 1673], skip
  387, skip 1567, branch [skip 399, skip 1697, skip 407, color 0x294352030ce01, skip 503, skip 1705], skip 399,
  skip 2175, skip 407, branch [], skip 503, branch [], branch [], branch []], skip 7, skip 7, skip 7, skip 7,
  skip 7, skip 7, skip 7, skip 807, skip 807, branch [skip 807, skip 807, skip 807, skip 807, branch [skip 383,
  skip 383, skip 1567, skip 2153, skip 1567, skip 1567, skip 483, skip 399, skip 495, skip 2175, color
  0x495662030cd01, skip 407, color 0x41912328d3900], skip 383, skip 383, skip 1567, skip 2153, skip 1567, skip
  1567, skip 1355, branch [skip 399, skip 495, skip 1697, skip 407, color 0x23112330d3900], skip 399, skip 495,
  skip 2175, branch [skip 407, color 0x6354e2048b501, color 0x24e652030ca81], skip 407, branch [], branch [],
  branch []], branch [skip 807, skip 807, skip 807, skip 807, branch [skip 383, skip 383, skip 1567, skip 479,
  skip 387, skip 1567, color 0x15461a058ca81, skip 399, skip 495, skip 2175, color 0x4d461a030cd01, skip 407,
  color 0x4290233053900], skip 383, skip 383, skip 1567, skip 479, skip 1567, skip 1567, branch [skip 399, skip
  483, skip 407, skip 483], branch [skip 399, skip 495, skip 1697, skip 407, color 0x23502330db900, skip 503],
  skip 399, skip 495, skip 2177, branch [skip 407, color 0x63449a060b501, skip 503], skip 407, branch [], skip
  503, branch []], skip 807, skip 807, skip 807, branch [skip 383, skip 383, skip 807, branch [skip 387, skip
  479, skip 399, skip 479, skip 407, skip 479], skip 1673, skip 387, skip 483, branch [skip 399, skip 495, skip
  1695, skip 407, skip 503, skip 807], skip 399, skip 495, skip 1695, branch [skip 407, skip 503, color
  0x2cd90a8d5b802, skip 807], skip 407, skip 503, skip 807, skip 807], branch [skip 383, skip 383, skip 1567,
  skip 479, branch [skip 387, skip 1567, skip 399, skip 495, skip 1665, skip 407, skip 1673], skip 387, skip
  1567, branch [skip 399, skip 495, skip 1697, skip 407, color 0x514652058b281, skip 1705], skip 399, skip 495,
  branch [skip 407, skip 1695, skip 2175], branch [skip 407, color 0x5344d2058b601, color 0x24c652030ca81, skip
  1411], skip 407, branch [], branch [], skip 2183], branch [skip 383, skip 383, skip 1567, skip 479, skip 2153,
  skip 387, skip 1567, skip 483, skip 399, skip 495, skip 2177, branch [skip 407, color 0x2c390a8cdb802, skip
  503, skip 1411], skip 407, branch [], skip 503, skip 2185], skip 383, skip 383, skip 1567, branch [skip 387,
  skip 479, skip 479, skip 399, skip 479, skip 407, skip 479, skip 479, skip 479], branch [skip 387, skip 1567,
  skip 483, skip 399, skip 495, skip 1665, skip 407, skip 1673, skip 503, skip 1673], skip 1567, skip 1567,
  branch [skip 399, skip 483, skip 407, skip 483, skip 483, skip 483], branch [skip 399, skip 495, skip 1697,
  skip 407, branch [], skip 503, skip 1705], skip 399, skip 495, branch [skip 407, skip 1695, skip 503, skip
  2177, skip 1407], branch [skip 407, branch [], skip 503, branch [], skip 1411], skip 407, branch [], skip 503,
  branch [], branch [], branch []]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
private def cert140_592 := need_of_pair_third (140,592) tree140_592 (by
  rw [thirdPool_eq]
  decide +kernel)

private def tree140_704 (α : Type) (skip color : Nat → α) (branch : List α → α) : α :=
  branch [skip 799, skip 799, skip 799, skip 799, branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7,
  skip 7, skip 7, skip 7, skip 7, skip 799, skip 799, skip 799, skip 799, branch [skip 383, skip 383, skip 383,
  skip 799, skip 479, skip 387, skip 799, skip 403, color 0x1a91b300a100, color 0x941c23b0e501, color
  0x41a91b300a100, skip 507, skip 799], skip 383, skip 383, skip 383, skip 799, skip 479, skip 387, skip 799,
  branch [skip 403, color 0x2091b305a100, skip 411, color 0x42091b305a100, skip 507, skip 799], skip 403, branch
  [skip 407, skip 503, color 0x2341d2030e281, skip 799, skip 799], branch [], branch [], skip 1367, branch [],
  skip 799, skip 799], skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7,
  skip 807, skip 807, skip 807, skip 807, branch [skip 383, skip 383, skip 383, skip 807, skip 479, skip 395,
  skip 807, branch [skip 399, color 0x3111b2882100, skip 495, skip 411, skip 807, skip 807], skip 1601, branch
  [skip 407, color 0x13a81b195c200, skip 1703], skip 495, branch [skip 411, skip 807, color 0x24841a530e281, skip
  807], skip 411, skip 807, skip 807, skip 807], branch [skip 383, skip 383, skip 383, skip 1567, skip 479, skip
  1567, skip 1567, skip 491, skip 1601, branch [skip 407, skip 503, skip 1703], skip 495, branch [skip 411, color
  0x3b191b28da100, skip 507, skip 1411], skip 1609, branch [], skip 507, skip 1705], skip 383, skip 383, skip
  383, skip 1567, skip 479, skip 1567, skip 1567, skip 1347, branch [skip 399, branch [skip 407, skip 503, skip
  1703], skip 495, skip 411, branch [], skip 507, skip 1705], skip 1601, branch [skip 407, skip 503, branch [],
  skip 1703, branch []], skip 495, branch [skip 1211, branch [], skip 1367, branch [], skip 1411], branch [],
  branch [], skip 1367, branch [], skip 2185, branch []]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
private def cert140_704 := need_of_pair_third (140,704) tree140_704 (by
  rw [thirdPool_eq]
  decide +kernel)

private def tree146_200 (α : Type) (skip color : Nat → α) (branch : List α → α) : α :=
  branch [skip 3, skip 32, skip 32, branch [branch [skip 15, skip 32, skip 99, skip 99, color 0x1c03108092501,
  skip 32, skip 197, skip 32, skip 32, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7,
  skip 383, skip 197, skip 32, skip 383, skip 32, skip 99, skip 99, skip 32, skip 32, skip 7, skip 7, skip 7,
  skip 7, skip 7, skip 7], branch [skip 15, skip 32, skip 111, skip 309, color 0x183b26010cd01, skip 32, color
  0x432a161098203, skip 32, skip 32, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip
  383, skip 383, skip 32, skip 399, skip 32, skip 495, skip 1829, skip 32, skip 32, skip 7, skip 7, skip 7, skip
  7, skip 7, skip 7], skip 15, skip 32, skip 111, branch [skip 32, color 0xada343183d82, skip 341, color
  0x544316118a501, skip 7, skip 7, skip 7, skip 209, color 0x5b0a2c0983d82, skip 40, color 0x544316618a501, color
  0x4431098ba501, color 0x4c3b16598a501, color 0x1ada1c3083d82, color 0x144316598a501, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip
  383, skip 383], branch [color 0x85a32b1e3c82, skip 32, color 0x3640961185201, skip 7, skip 7, skip 7, skip 7,
  color 0x2b0a428983c82, skip 40, color 0x6640955186201, skip 40, color 0x285a42b0cbd82, color 0x3b5a429885482,
  color 0x1640922186501, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 416, skip
  1877, skip 391, skip 391, skip 391, skip 1745, skip 424, color 0x535a4280cbd82], branch [skip 32, color
  0x398312018cd01, skip 32, skip 32, color 0x518312018cd01, skip 7, skip 7, skip 7, skip 7, skip 7, skip 40,
  color 0x518312018cd01, skip 40, skip 40, color 0x598312018bd01, color 0x118312018cd01, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383], skip
  32, branch [skip 32, skip 32, skip 32, color 0x5c2a161098203, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7,
  skip 7, skip 32, skip 32, skip 32, color 0x58c232b985582, skip 383, skip 32, skip 383, skip 383, skip 32, skip
  383, skip 32, skip 383, skip 32, skip 383, skip 383, skip 32, skip 32], skip 32, skip 32, skip 32, branch [skip
  7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 383, skip 383, skip 32,
  skip 383, skip 32, skip 383, skip 32, skip 383, skip 32, skip 383, skip 383, skip 32, skip 32], skip 7, skip 7,
  skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 383, skip 383, skip 32,
  skip 383, skip 383, skip 32, skip 383, skip 383, skip 32, skip 32, skip 7, skip 7, skip 7, skip 7, skip 7, skip
  7], branch [skip 15, skip 64, skip 111, branch [skip 197, skip 130, skip 130, color 0x5135a2810e501, skip 7,
  skip 7, skip 7, skip 205, color 0x42932080a4d01, skip 138, color 0x15136080ba501, skip 138, color
  0x3d202e2418d83, color 0x3ac29c8a04582, skip 205, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383], skip 197, branch
  [skip 130, color 0x3c132080e4d01, skip 130, skip 130, skip 197, skip 7, skip 7, skip 7, skip 7, skip 7, skip
  138, color 0x54132080bcd01, skip 138, skip 138, skip 138, skip 205, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383],
  skip 130, skip 197, skip 130, skip 130, skip 130, skip 130, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7,
  skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 383, skip 383, skip 197, skip 130, skip 130, skip 130,
  skip 383, skip 383, skip 197, skip 197, skip 130, skip 130, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7],
  branch [skip 15, skip 64, skip 111, branch [skip 309, skip 160, skip 357, color 0x510322810e501, skip 7, skip
  7, skip 7, skip 317, color 0x128326010cd01, skip 168, color 0x650312048e501, skip 365, color 0xd240e2298583,
  color 0x2ca4c28983c82, color 0x140316058a501, skip 383, skip 383, skip 383, skip 383, skip 383, skip 399, skip
  1829, skip 544, skip 1861, skip 407, skip 456, skip 503, skip 1837, skip 552, skip 1869], skip 309, branch
  [skip 160, color 0x3c0326010cd01, skip 357, color 0x540326010cd01, color 0x460326010cd01, skip 7, skip 7, skip
  7, skip 7, skip 7, skip 168, color 0x540362010cd01, skip 365, color 0x5c0326010bd01, color 0x2b4a4a8983d82,
  color 0x440326010cd01, skip 383, skip 383, skip 383, skip 383, skip 383, skip 399, skip 495, skip 544, skip
  1861, skip 407, skip 456, skip 503, skip 1837, skip 552, skip 1869], skip 160, branch [skip 357, color
  0x538122930e501, color 0x1c320e1298203, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 365, color
  0x2a83b03a61c82, color 0x28243289e3c82, color 0x28a3aa3985482, skip 383, skip 383, skip 383, skip 383, skip
  383, skip 399, skip 448, skip 1829, skip 1861, skip 407, skip 456, skip 503, skip 1837, skip 552, skip 1869],
  skip 357, branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, color
  0x38242d8985482, color 0x25c0e3298203, skip 383, skip 383, skip 383, skip 383, skip 383, skip 448, skip 495,
  skip 1829, skip 544, skip 407, skip 456, skip 503, skip 1837, skip 552, skip 1869], branch [skip 7, skip 7,
  skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, color 0x295065318a285, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 399, skip 495, skip 1829, skip 544, skip 407, skip 456, skip 503, skip 1837, skip
  552, skip 1869], branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip
  7, skip 383, skip 383, skip 383, skip 383, skip 383, skip 399, skip 448, skip 1829, skip 544, skip 407, skip
  456, skip 503, skip 1837, skip 552, skip 1869], skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7,
  skip 7, skip 7, skip 7, skip 7, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 399, skip 448,
  skip 495, skip 1829, skip 544, skip 1861, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7], branch [skip 15,
  skip 64, skip 111, branch [color 0x29ac4b243d82, color 0x620316018ca01, skip 160, color 0x4a92455183d82, color
  0x521d96030ca01, color 0x511b22810cd01, skip 7, skip 7, skip 7, color 0x104b1a190e501, color 0xb2481bb29404,
  skip 168, color 0x151362018cd01, color 0x4b1a190e501, color 0x5840129a8a605, color 0x3d4c2e2098583, color
  0x154312018cd01, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383], branch [skip 160, color 0x2b9a34b403d82, skip 341, color 0x531926130cd01,
  color 0xa921cb403d82, skip 7, skip 7, skip 7, skip 7, skip 209, skip 168, color 0x541b62610cd01, color
  0x44b1898ba501, color 0x4c1b26590cd01, color 0x1aba1cb405582, color 0x41b26590cd01, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip
  383, skip 383], branch [color 0x434a0e0299203, skip 373, color 0x5618d61304a01, color 0x8122cb1e3d82, skip 7,
  skip 7, skip 7, skip 7, skip 7, skip 168, color 0x234d8e0299203, color 0x29654330c2580, color 0x42ba2cb185582,
  color 0x183a28304d582, color 0x4618d65104a01, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip
  383, skip 544, skip 1877, skip 391, skip 391, skip 391, skip 1745, skip 552, color 0x4354010329b84], skip 160,
  branch [color 0x629234d183d82, color 0x5c4a161098203, color 0x539922930cd01, skip 7, skip 7, skip 7, skip 7,
  skip 7, skip 7, skip 7, color 0x3cb1a190e501, color 0x42aa34b985582, color 0x1aba34bc05582, color
  0x20ba32b985582, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383], branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7,
  skip 259, color 0x38122cd401d82, color 0x31b26590cd01, skip 383, skip 383, skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383], branch [skip 7,
  skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, color 0x28122c9c03d82, color 0x2c5065190a285,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 391, skip 391,
  skip 391, skip 391, skip 391, skip 1795], branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip
  7, skip 7, skip 7, color 0x51926130cd01, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383], branch [skip 7, skip 7, skip 7, skip 7, skip 7,
  skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383], skip 7, skip 7, skip 7, skip 7, skip 7,
  skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 383, skip 383, skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7], skip 15, skip 64,
  skip 111, branch [branch [skip 160, skip 341, color 0x536592830a501, skip 7, skip 7, skip 7, skip 111, skip
  111, skip 111, skip 111, color 0x4031098ba501, color 0x2ad244b183d82, color 0x1aca1c3483d82, color
  0x42b16598a501, skip 111, skip 111, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 111, skip
  383, skip 383, skip 111, skip 111, skip 111, skip 111, skip 111, skip 383], branch [skip 373, color
  0x2e2596030d201, skip 7, skip 7, skip 7, skip 217, color 0x4620962d04a01, skip 168, color 0x562316048d201,
  color 0x623109885201, color 0x4e2316058d201, color 0x5e2312850ba01, color 0x620962985201, color
  0x462316058d201, color 0x162216058d201, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 544, skip 1877, skip 391, skip 391, skip 391, skip 1745, skip 552, color 0x534a4281e3c82], skip 160,
  branch [skip 7, skip 7, skip 7, color 0x23031098ba501, color 0x5e4a2c5183c82, color 0x432b1080a4d01, skip 168,
  color 0x635312048e501, skip 259, color 0x384a2d5184582, color 0x32b16598a501, color 0x55c596030a501, color
  0x130310d8a6501, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383], branch [skip 7, skip 7, skip 7, color 0x1a2bc3314a580,
  color 0x648928125cb06, color 0x452216030ca01, skip 168, color 0x552596030d201, skip 267, color 0x5aa312850ba01,
  color 0x52316298d201, color 0x452596030d201, color 0x152216030d201, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 391, skip 391, skip 391, color 0xd2216032d201, skip 552,
  skip 1795], branch [skip 7, skip 7, skip 7, color 0x1d0592930a501, color 0x50592930a501, color 0x450212930cd01,
  skip 168, color 0x5515e2830a501, color 0x50592930a501, color 0x4d15a2830e501, color 0x2d0312918a501, color
  0x52c596030a501, color 0x1515a2830e501, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383], branch [skip 7, skip 7, skip 7, color
  0xd6099ac0203, color 0x44aa4c3183d82, color 0x132da6010cd01, skip 168, color 0x530596648a501, color
  0x305909892501, color 0x42ca42b183d82, color 0x382a4031c4d82, color 0x4214019b0bc04, color 0x145596030a501,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383], skip 7, skip 7, skip 7, branch [skip 168, color 0x21d316048a501, skip 349, color
  0x856099ac0203, color 0x1a03162d8a501, color 0x51c316058a501, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383], branch
  [color 0x422ab26183c82, skip 381, color 0x409cc33190b84, color 0x3dca428985482, color 0x55c316058a501, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip
  383, skip 383, skip 552, skip 1885], branch [skip 168, color 0x242b16048a501, color 0x203121d8cd01, color
  0x4a2b12058cd01, color 0x2a2b12058bd01, color 0x422b12058cd01, skip 383, skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383], skip 168, branch [color
  0x503161c8a501, color 0x5e5312048e501, color 0x515322848bd01, color 0x562b12018e501, color 0x125316048a501,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383], branch [skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383], branch [skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383], branch
  [skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383], skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383], branch [skip 160, branch [skip 341,
  color 0x53b5a2930e501, color 0x4aba34b183d82, skip 7, skip 7, skip 7, skip 7, skip 209, color 0x333a2c8983d82,
  skip 168, color 0x3ae234b183d82, color 0x2aba34b183d82, color 0x1aba1cb483d82, color 0x3b039a8a65582, color
  0x5433e5c8a501, color 0x3a821cb463d82, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383], skip 341, branch [skip 7, skip
  7, skip 7, skip 7, skip 209, color 0x4530a61322d01, skip 168, color 0x282e1a3203d82, color 0x51b2090be501,
  color 0x282a1cb483d82, color 0x38321a8c85582, color 0x202a1cb083d82, color 0x382a1cb403d82, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383], branch [skip 7, skip 7, skip 7, skip 7, skip 209, color 0x4530a601a4d01, skip 168, color
  0x2caa34b183d82, color 0x58431898ba501, color 0x2cb22cd183d82, color 0x5d4326018bd01, color 0x24aa1cb083d82,
  color 0x3cac1cb203d82, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383], branch [skip 7, skip 7, skip 7, skip 7, skip
  209, color 0x4430a62b24d01, skip 168, color 0x60822cd1b3d82, color 0x45b2098be501, color 0x28aa1cb483d82, color
  0x18aa1cb483d82, color 0x38aa1cb485582, color 0x38aa1cb403d82, skip 383, skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383], skip
  7, skip 7, skip 7, skip 7, skip 209, branch [skip 168, color 0x32b61a0a03d82, color 0x45b2098a4d01, color
  0x2b2a1c8c83d82, color 0x1b2a1c8c83d82, color 0x232a1cd083d82, skip 383, skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383], skip
  168, branch [color 0x5436098ba501, color 0x22aa1cb483d82, color 0x564323dc8e501, color 0x3aae1a0a05582, color
  0x3a2e1cb403d82, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip
  383, skip 383], branch [skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383], branch [skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383], branch [skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip
  383, skip 383], branch [skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383], skip 383, skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383], branch [branch [skip 373, color 0x5260d29306201, color 0x1c83b2b265482, skip 7, skip
  7, skip 7, skip 7, skip 7, color 0x28323289dbc82, skip 168, color 0x263509886201, color 0x283232b9e5482, color
  0x5a60d2bc86201, color 0x38323289e5482, color 0x208232b1e3c82, color 0x3a8234b1e3d82, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 1877, skip 391, skip 391, skip 391, skip 1745, skip
  552, color 0x52b23481e3d82], skip 373, branch [skip 7, skip 7, skip 7, skip 7, skip 7, color 0x2560d61302a01,
  skip 168, color 0x22b40e0499203, color 0x2c95c33142580, color 0x4db40e0299203, color 0x38322d8985482, color
  0x3db40e0299203, color 0x385a2db183c82, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 544, skip 391, skip 391, skip 391, skip 1745, skip 552, color 0x15b40e4298203], branch [skip 7,
  skip 7, skip 7, skip 7, skip 7, color 0x41e256030ca01, skip 168, color 0x2c8634b1a3d82, color 0x563189886201,
  color 0x29ca2cb483d82, color 0x5d6326018bd01, color 0x21ca4ab083d82, color 0x39cc4ab203d82, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 544, skip 391, skip 391, skip 391, skip 1745,
  skip 552, color 0x51ca2cb483d82], branch [skip 7, skip 7, skip 7, skip 7, skip 7, color 0x2460d62b04a01, skip
  168, color 0x6084b2b1a3c82, color 0x463509886201, color 0x28822cb1e3d82, color 0x3882281865482, color
  0x38822cb1e5582, color 0x38822cb1e3d82, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 544, skip 391, skip 391, skip 391, skip 1745, skip 552, color 0x50b22c81e3d82], skip 7, skip 7,
  skip 7, skip 7, skip 7, branch [skip 168, color 0x2284b289b3c82, color 0x1d950b2942580, color 0x460a62584d01,
  color 0x2c60a62583d01, color 0x4260d65584a01, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 544, skip 1877, skip 391, skip 391, skip 552, color 0x35140b295a400], skip 168,
  branch [color 0x563609885201, color 0x22acb23183c82, color 0x2304a81823c82, color 0x3b34aa0985482, color
  0x22843231dbc82, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip
  544, skip 1877, skip 391, skip 391, skip 391, color 0x351423295bc00], branch [skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 544, skip 651, skip 391, skip 391,
  skip 391, skip 391, skip 552], branch [skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 544, skip 1803, skip 391, skip 391, skip 391, skip 1745, skip 552], branch
  [skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 544, skip 1877,
  skip 391, skip 391, skip 391, skip 552], branch [skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 544, skip 1877, skip 391, skip 391, skip 391, skip 552], branch [skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 544, skip 1877, skip 391,
  skip 391, skip 391, skip 552], branch [skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 544, skip 1877, skip 391, skip 391, skip 391, skip 552], skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 544, skip 1877, skip 391, skip 391,
  skip 391, skip 1745, skip 552, branch []], branch [skip 160, branch [color 0x33c32080e4d01, color
  0x3a45d6030ca01, color 0x53c5a2830cd01, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 168, color
  0x3c3261d8cd01, color 0x4bc326058cd01, color 0x5bc322848bd01, color 0x39b26298cd01, color 0x43c326058cd01,
  color 0x5bc326010cd01, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383], branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 168,
  color 0x53436080ca501, skip 259, color 0x5b432080e3d01, color 0x31b26598cd01, color 0x45c5a6030cd01, color
  0x13432080a4d01, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383], branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7,
  skip 168, color 0x2996323203d82, skip 267, color 0x3d45d6030ca01, color 0x3a924a8985582, color 0x4545d6030ca01,
  color 0x154256030ca01, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip
  383, skip 391, skip 391, skip 391, skip 391, skip 552, skip 1795], branch [skip 7, skip 7, skip 7, skip 7, skip
  7, skip 7, skip 168, color 0x5545e2030cd01, color 0x545a6130cd01, color 0x4d45a6030cd01, color 0x51b26118ad01,
  color 0x4545a6030cd01, color 0x1545a6030cd01, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383], branch [skip 7, skip 7, skip 7, skip 7, skip
  7, skip 7, skip 168, color 0x5465a6030cd01, color 0x4045a61b0cd01, color 0x4c65a6030cd01, color
  0x1c924ab083d82, color 0x401b26298cd01, color 0x5c6326010cd01, skip 383, skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383], skip 7, skip 7, skip 7,
  skip 7, skip 7, skip 7, skip 168, branch [color 0x543261d8cd01, color 0x4d4362058cd01, color 0x5d4362048bd01,
  color 0x51b62618cd01, color 0x5d4362010cd01, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip
  383], branch [skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383], branch [skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip
  383], branch [skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383], skip 383, skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip
  383], skip 160, branch [branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 259, color
  0x182bb4ba05582, skip 260, color 0x238a2cd183d82, color 0x133b20d8a6501, skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip
  383], branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 267, color 0x5aa352bc8e201,
  color 0x29aa348c83d82, color 0x21aa34b885582, color 0x29abb4ba05582, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 391, skip 391, skip 391, skip 391, skip 391, skip 1795],
  branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, color 0x53b22948e501, color
  0x5d3b22948e501, color 0x2d3b22918e501, color 0x53b22948e501, color 0x5d3922930e501, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383],
  branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 268, color 0x2caa34b985582, color
  0x5d3b22818bd01, color 0x24aa34b885582, color 0x5caa34b985582, skip 383, skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383], branch [skip 7, skip 7,
  skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, color 0x3e322c9183d82, color 0x2baa34b183d82, color
  0x1baa34b403d82, color 0x4e08429ab1605, color 0x238a32b183d82, skip 383, skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383], skip 7, skip 7, skip 7,
  skip 7, skip 7, skip 7, skip 7, skip 7, branch [skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383], branch [skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383], branch [skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383], branch [skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383], skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383], branch [skip 7, skip
  7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 259, branch [skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip
  383], branch [skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 260, skip 260, skip 383, skip
  383, skip 260, skip 260, skip 260, skip 383, skip 260], branch [skip 383, skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383],
  branch [skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383], skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383], branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, branch [skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip
  391, skip 391, skip 391, skip 391], branch [skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 391, skip 391, skip 391, skip 391], branch [skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 391, skip
  391, skip 391, skip 391], branch [skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 391, skip 391, skip 391, skip 391], skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 391, skip 391, skip
  391, skip 391, skip 391, skip 1795], branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7,
  skip 7, skip 7, skip 7, branch [skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383], branch [skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383],
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383], branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip
  7, skip 7, skip 7, skip 7, skip 7, skip 7, branch [skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383], skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383], branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip
  7, skip 7, skip 7, skip 7, skip 7, skip 7, branch [skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383], skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383], branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip
  7, skip 7, skip 7, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383], skip 7, skip 7, skip 7, skip 7, skip 7,
  skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 7,
  skip 7, skip 7, skip 7, skip 7, skip 7]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
private def cert146_200 := need_of_pair_third (146,200) tree146_200 (by
  rw [thirdPool_eq]
  decide +kernel)

private def tree146_324 (α : Type) (skip color : Nat → α) (branch : List α → α) : α :=
  branch [skip 15, skip 32, skip 111, branch [skip 111, branch [skip 32, skip 357, skip 7, skip 7, skip 7, skip
  119, color 0x162821010cd01, skip 40, color 0x62ca2db1c3c82, color 0x510016648a501, color 0x64aa45b183c82, skip
  365, color 0x5e1022810bd01, color 0x2e4a4589c3c82, color 0x114016058a501, skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 544, skip 1861, skip 407, skip 456, skip 503, skip 1837, skip 552, skip
  1869], skip 32, branch [skip 32, skip 7, skip 7, skip 7, skip 317, color 0x151026010bd01, color
  0x152821010cd01, skip 32, color 0x1538620389501, color 0x253861010a501, skip 32, skip 32, skip 32, skip 32,
  skip 383, skip 383, skip 383, skip 383, skip 32, skip 32, skip 32, skip 1829, skip 32, skip 407, skip 32, skip
  503, skip 1837, skip 32, skip 32], branch [skip 357, color 0x29b821010e501, skip 7, skip 7, skip 7, skip 317,
  color 0x3d1c434309384, color 0x11a826010cd01, skip 40, color 0x604abab241c82, color 0x51b816038a501, skip 365,
  color 0x39b812858a501, color 0x284cbc09e5582, color 0x11b816038a501, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 399, skip 1861, skip 407, skip 456, skip 503, skip 1837, skip 552, skip
  1869], skip 357, branch [skip 7, skip 7, skip 7, skip 317, color 0x151022810bd01, color 0x451022810cd01, skip
  40, color 0x631022810bd01, color 0x551062810a501, color 0x251062810a501, skip 365, color 0x2d1022810e501, color
  0x52c021010e501, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 1829, skip 544,
  skip 407, skip 456, skip 503, skip 1837, skip 552, skip 1869], skip 7, skip 7, skip 7, skip 317, branch [skip
  40, color 0x125026048bd01, skip 365, color 0x3da812058e501, color 0x3a4026010bd01, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 399, skip 1829, skip 544, skip 1861, skip 456, skip 503, skip
  552, skip 1869], branch [skip 40, skip 40, color 0x512862010cd01, skip 365, color 0x292826010bd01, color
  0x412826010cd01, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 399, skip 1829,
  skip 544, skip 1861, skip 407, skip 503, skip 552, skip 1869], skip 40, branch [skip 40, skip 40, skip 40, skip
  383, skip 383, skip 383, skip 383, skip 40, skip 40, skip 40, skip 399, skip 1829, skip 544, skip 1861, skip
  40, skip 40, skip 40, skip 40], branch [skip 365, color 0x515022848bd01, color 0x562812048e501, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 399, skip 1829, skip 544, skip 1861, skip 407, skip
  456, skip 1837, skip 1869], branch [skip 365, color 0x293bd09a30285, color 0x5e2acc0983d82, color
  0x124016058a501, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 399, skip 1829,
  skip 544, skip 1861, skip 407, skip 456, skip 503, skip 1869], skip 365, branch [skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 399, skip 1829, skip 544, skip 1861, skip 456, skip 503, skip
  1837, skip 552], branch [skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 399, skip
  1829, skip 544, skip 1861, skip 407, skip 503, skip 1837, skip 552], branch [skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 399, skip 1829, skip 544, skip 1861, skip 407, skip 456, skip 1837,
  skip 552], skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 399, skip 1829,
  skip 544, skip 1861, skip 407, skip 456, skip 503, skip 1837, skip 552, skip 1869], skip 309, branch [skip 32,
  branch [skip 32, color 0x2cba35b1e5482, skip 7, skip 7, skip 7, skip 7, skip 7, color 0x439026290cd01, skip 40,
  skip 40, color 0x603a35d9b5482, skip 40, color 0x5be022948bd01, color 0x2b3a3d89e5482, color 0x28ba3231e5482,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 448, skip 1861, skip 407, skip 456,
  skip 503, skip 1837, skip 552, skip 1869], skip 32, branch [skip 7, skip 7, skip 7, skip 7, skip 7, color
  0x419026010cd01, skip 32, skip 32, color 0x2391a4329384, color 0x4421013b29c04, skip 32, skip 32, skip 32, skip
  383, skip 383, skip 32, skip 383, skip 383, skip 32, skip 32, skip 495, skip 32, skip 407, skip 32, skip 503,
  skip 1837, skip 32, skip 32], branch [skip 7, skip 7, skip 7, skip 7, skip 7, color 0x441026290cd01, skip 40,
  skip 40, color 0x60e2b5b1a3c82, color 0x1485529a8a605, skip 40, color 0x1e2c1b3094384, color 0x63c419b12b84,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 448, skip 544, skip 407, skip 456,
  skip 503, skip 1837, skip 552, skip 1869], skip 7, skip 7, skip 7, skip 7, skip 7, branch [skip 40, skip 40,
  color 0x521062610cd01, skip 40, color 0x343cb128b1b84, color 0x243cb12c31b84, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 448, skip 495, skip 544, skip 1861, skip 407, skip 503, skip 552,
  skip 1869], skip 40, skip 40, branch [skip 40, color 0x5d6062148bd01, skip 40, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 448, skip 495, skip 544, skip 1861, skip 407, skip 456, skip 1837,
  skip 1869], branch [skip 40, color 0x5a1062610bd01, skip 40, color 0x290555e18a285, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 448, skip 495, skip 544, skip 1861, skip 407, skip 456, skip
  503, skip 1869], skip 40, branch [skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip
  448, skip 495, skip 544, skip 1861, skip 456, skip 503, skip 1837, skip 552], branch [skip 383, skip 383, skip
  40, skip 383, skip 383, skip 40, skip 40, skip 448, skip 495, skip 544, skip 1861, skip 40, skip 40, skip 40,
  skip 40], branch [skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 448, skip 495,
  skip 544, skip 1861, skip 407, skip 456, skip 1837, skip 552], skip 383, skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 448, skip 495, skip 544, skip 1861, skip 407, skip 456, skip 503, skip
  1837, skip 552, skip 1869], branch [skip 32, skip 32, branch [skip 32, color 0x53c022810cd01, skip 7, skip 7,
  skip 7, skip 7, skip 7, skip 7, skip 40, skip 40, color 0x23c062010cd01, skip 40, color 0x3bc022810cd01, skip
  40, color 0x43c026010cd01, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 399, skip
  1861, skip 407, skip 456, skip 503, skip 1837, skip 552, skip 1869], skip 32, branch [skip 7, skip 7, skip 7,
  skip 7, skip 7, skip 7, skip 32, skip 32, color 0x554062010cd01, color 0x254062010cd01, skip 32, skip 32, skip
  32, skip 383, skip 383, skip 32, skip 383, skip 383, skip 32, skip 32, skip 495, skip 32, skip 407, skip 32,
  skip 503, skip 1837, skip 32, skip 32], branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 40, skip
  40, color 0x546026010cd01, color 0x432131bda9404, skip 40, color 0x3c6022810cd01, skip 40, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 399, skip 544, skip 407, skip 456, skip 503, skip 1837,
  skip 552, skip 1869], skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 40, skip 40, branch [skip 40, skip
  40, skip 40, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 399, skip 495, skip
  544, skip 1861, skip 407, skip 456, skip 1837, skip 1869], branch [skip 40, skip 40, skip 40, color
  0x424062010cd01, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 399, skip 495, skip
  544, skip 1861, skip 407, skip 456, skip 503, skip 1869], skip 40, branch [skip 383, skip 383, skip 40, skip
  383, skip 383, skip 40, skip 40, skip 399, skip 495, skip 544, skip 1861, skip 40, skip 40, skip 40, skip 40],
  skip 40, branch [skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 399, skip 495, skip
  544, skip 1861, skip 407, skip 456, skip 1837, skip 552], skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 399, skip 495, skip 544, skip 1861, skip 407, skip 456, skip 503, skip 1837,
  skip 552, skip 1869], skip 32, skip 32, branch [skip 32, skip 32, skip 32, skip 7, skip 7, skip 7, skip 7, skip
  7, skip 7, skip 7, skip 7, skip 7, branch [skip 32, skip 32, skip 32, color 0x238ab4e183d82, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 399, skip 448, skip 1829, skip 1861, skip 407, skip
  456, skip 503, skip 1869], skip 32, skip 32, skip 32, skip 32, skip 383, skip 383, skip 383, skip 32, skip 383,
  skip 32, skip 32, skip 32, skip 399, skip 32, skip 1829, skip 32, skip 407, skip 32, skip 503, skip 1837, skip
  32, skip 32], branch [skip 32, skip 32, skip 32, branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip
  7, skip 7, skip 7, skip 7, skip 32, skip 32, skip 32, skip 383, skip 383, skip 383, skip 32, skip 383, skip 32,
  skip 32, skip 399, skip 32, skip 407, skip 32, skip 503, skip 1837, skip 32, skip 32], skip 7, skip 7, skip 7,
  skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 40, skip 40, skip 40, branch [skip 383, skip 383,
  skip 383, skip 40, skip 383, skip 40, skip 40, skip 399, skip 448, skip 495, skip 1861, skip 40, skip 40, skip
  40, skip 40], skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 399, skip
  448, skip 495, skip 1861, skip 407, skip 456, skip 503, skip 1837, skip 552, skip 1869], skip 32, skip 32, skip
  32, skip 32, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7,
  skip 7, skip 7, skip 7, skip 383, skip 383, skip 383, skip 32, skip 383, skip 383, skip 32, skip 32, skip 32,
  skip 399, skip 32, skip 495, skip 1829, skip 32, skip 32, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
private def cert146_324 := need_of_pair_third (146,324) tree146_324 (by
  rw [thirdPool_eq]
  decide +kernel)

private def tree146_578 (α : Type) (skip color : Nat → α) (branch : List α → α) : α :=
  branch [skip 32, skip 32, skip 111, skip 213, branch [skip 7, skip 7, skip 7, skip 7, skip 111, skip 111, skip
  111, skip 40, skip 40, branch [skip 40, color 0x2a02b4d1b3d82, color 0x3a5ab009b5582, skip 111, skip 383, skip
  111, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 111, skip 111, skip 383, skip 111, skip
  111, skip 111, skip 383], branch [skip 168, color 0x2e029cb203d82, color 0x5e029c8a03d82, color
  0x26029cb083d82, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383], skip 168, branch [skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383], branch [skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip
  383, skip 383], branch [skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383], skip 383, skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383], branch [skip 7, skip 7, skip 7, skip 7, skip 111, skip 111, skip 111, skip 40, skip
  40, skip 111, branch [skip 168, color 0x2e4a9cb203d82, color 0x1e4a9cb203d82, skip 111, skip 383, skip 111,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 111, skip 111, skip 383, skip 111, skip 111,
  skip 111, skip 383], skip 168, branch [skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383], branch
  [skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383], branch [skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383], skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383], skip 213,
  skip 7, skip 7, skip 7, skip 7, skip 111, skip 111, skip 111, skip 40, skip 40, skip 111, skip 111, branch
  [skip 383, skip 111, skip 383, skip 40, skip 383, skip 383, skip 40, skip 40, skip 40, skip 341, skip 111, skip
  111, skip 111, skip 168, skip 168, skip 40, skip 40, skip 40, skip 40, skip 40], branch [skip 383, skip 111,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 111, skip 111, skip 111,
  skip 383, skip 383, skip 111, skip 111, skip 111, skip 111, skip 111], branch [skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383], branch [skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383], skip 111, skip 111, skip 383, skip 111, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383,
  skip 383, skip 383, skip 111, skip 111, skip 111, skip 383, skip 383, skip 111, skip 111, skip 111, skip 111,
  skip 111, skip 383]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
private def cert146_578 := need_of_pair_third (146,578) tree146_578 (by
  rw [thirdPool_eq]
  decide +kernel)

private def tree146_672 (α : Type) (skip color : Nat → α) (branch : List α → α) : α :=
  branch [skip 32, skip 32, skip 32, skip 32, branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7,
  skip 7, skip 7, skip 7, branch [skip 32, skip 32, skip 32, skip 32, color 0x2638b4b183d82, skip 383, skip 383,
  skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383],
  skip 32, skip 32, skip 32, skip 32, skip 32, skip 383, skip 383, skip 383, skip 32, skip 383, skip 32, skip 32,
  skip 32, skip 383, skip 32, skip 383, skip 32, skip 383, skip 383, skip 32, skip 32], skip 7, skip 7, skip 7,
  skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, branch [skip 32, skip 32, skip 32, skip 32, branch
  [skip 383, skip 383, skip 383, skip 32, skip 32, skip 32, skip 383, skip 383, skip 32, skip 383, skip 32, skip
  383, skip 32], skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383, skip
  383, skip 383, skip 383, skip 383, skip 383, skip 383, skip 383], skip 32, skip 32, skip 32, skip 32, skip 32,
  branch [skip 383, skip 383, skip 383, skip 32, skip 383, skip 32, skip 32, skip 32, skip 383, skip 32, skip
  383, skip 32, skip 383, skip 32, skip 383, skip 32], skip 383, skip 383, skip 383, skip 32, skip 383, skip 32,
  skip 32, skip 32, skip 383, skip 383, skip 32, skip 383, skip 32, skip 383, skip 32, skip 383, skip 383, skip
  32, skip 32]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
private def cert146_672 := need_of_pair_third (146,672) tree146_672 (by
  rw [thirdPool_eq]
  decide +kernel)

private def tree148_560 (α : Type) (skip color : Nat → α) (branch : List α → α) : α :=
  branch [skip 111, skip 111, branch [skip 256, branch [skip 7, skip 7, skip 7, skip 119, skip 119, color
  0x2e5cd409e3d82, skip 259, skip 260, color 0x635d0a0489501, color 0x435860e0a1501, skip 259, skip 260, skip
  260, color 0x435d0a0589501, color 0x13590e058a501, skip 383, skip 383, skip 479, skip 1666, skip 387, skip 387,
  skip 483, skip 483, skip 643, skip 407, skip 407, skip 503, skip 503, skip 643, skip 643], skip 928, skip 7,
  skip 7, skip 7, skip 119, skip 119, branch [skip 264, color 0x62dcd289e3d82, color 0x52628a0489501, color
  0x2600a1d89501, skip 936, color 0x2a610a058bd01, color 0x42628a0589501, skip 383, skip 479, skip 1666, skip
  387, skip 1568, skip 483, color 0x3560cb30cba00, skip 1696, color 0x4a628a0509601, skip 407, skip 503, skip
  1704, color 0x52e4d409db802], skip 264, branch [skip 268, skip 808, color 0x3e2dd409e4d82, color
  0x45650a0589501, color 0x3e5cd2b1c3d82, skip 383, skip 479, skip 1666, skip 387, skip 1568, skip 483, color
  0x66160a050ba81, skip 1696, skip 1696, skip 407, skip 503, skip 503, skip 1704], branch [color 0x5600a1c89501,
  skip 936, color 0x56650a0489501, color 0x56628a0489501, color 0x16650a0489501, skip 383, skip 383, skip 479,
  skip 387, skip 1568, skip 483, color 0x65160a048d281, skip 1696, color 0x56610d048a601, skip 407, skip 407,
  skip 503, color 0x56650a0489601], branch [color 0x2600a1d89501, skip 936, color 0x3e5ad43184d82, color
  0x3e5ad40984d82, color 0x42650a0589501, skip 383, skip 383, skip 479, skip 387, skip 1568, skip 483, color
  0x326483310ba00, skip 1696, color 0x4e5ad43183d82, skip 407, skip 407, skip 503, color 0x5062d431db802], branch
  [skip 383, skip 383, skip 479, skip 1666, skip 387, skip 387, skip 483, skip 483, skip 651, skip 651, skip 407,
  skip 407, skip 503, skip 503, skip 651], skip 936, branch [skip 383, skip 383, skip 479, skip 1666, skip 387,
  skip 483, skip 483, skip 1696, skip 1696, skip 407, skip 503, skip 503, skip 1704], branch [skip 383, skip 383,
  skip 479, skip 1666, skip 387, skip 483, skip 483, skip 1696, skip 1696, skip 407, skip 503, skip 503, skip
  1704], branch [skip 383, skip 383, skip 479, skip 479, skip 387, skip 387, skip 483, skip 1696, color
  0x4c650a0589501, skip 407, skip 407, skip 503, skip 1704], branch [skip 383, skip 383, skip 479, skip 479, skip
  387, skip 387, skip 483, skip 1696, color 0x49610a058d601, skip 407, skip 407, skip 503, skip 1704], skip 383,
  skip 383, skip 479, skip 1666, skip 387, skip 1568, skip 483, branch [skip 483, skip 407, skip 407, skip 483,
  skip 483], skip 1696, branch [skip 407, skip 407, skip 503, skip 503, skip 1411], skip 407, skip 407, skip 503,
  skip 503, skip 1704, branch []], skip 256, branch [skip 260, skip 800, branch [skip 7, skip 7, skip 7, skip
  119, skip 119, color 0x21538e0309501, color 0x21528a0309501, skip 264, color 0x61538a0309501, color
  0x21538a0309501, skip 268, skip 800, skip 800, skip 800, skip 800, skip 383, skip 383, skip 479, skip 1666,
  skip 387, skip 800, skip 483, skip 407, skip 407, skip 503, skip 503, skip 800, skip 800], skip 7, skip 7, skip
  7, skip 119, skip 119, branch [skip 264, color 0x3a510e048bd01, skip 268, skip 800, color 0x5ba8a158e501, color
  0x45bd0a0589501, skip 383, skip 479, skip 1666, skip 387, skip 1568, skip 483, color 0x2a142ad498203, skip 495,
  skip 1696, skip 407, skip 503, skip 1704, skip 1704], branch [skip 264, color 0x62528a0489501, skip 268, skip
  800, color 0x2a390a058cd01, color 0x42528a0589501, skip 383, skip 479, skip 1666, skip 387, skip 1568, skip
  483, color 0x3518cb30dba00, skip 495, skip 1696, skip 407, skip 503, skip 1704, skip 1704], skip 264, branch
  [skip 268, skip 800, skip 800, skip 800, color 0x16538a0489501, skip 383, skip 383, skip 1666, skip 387, skip
  800, skip 483, color 0x16538a0489281, skip 495, skip 800, skip 407, skip 407, skip 503, skip 800], branch [skip
  268, skip 800, skip 800, skip 800, color 0x42538a0589501, skip 383, skip 383, skip 479, skip 387, skip 1568,
  skip 483, color 0x321c83310ba00, skip 495, skip 1696, skip 407, skip 407, skip 503, skip 1704], skip 268, skip
  800, skip 800, skip 800, skip 800, branch [skip 383, skip 383, skip 479, skip 1666, skip 387, skip 800, skip
  483, skip 495, skip 800, skip 407, skip 407, skip 503, skip 800], skip 383, skip 383, skip 479, skip 1666, skip
  387, skip 800, skip 483, branch [skip 407, skip 407, skip 491, skip 800], skip 495, skip 800, skip 407, skip
  407, skip 503, skip 503, skip 800, skip 800], branch [branch [skip 7, skip 7, skip 7, skip 119, skip 119, color
  0x21c83315a480, color 0x321c830952480, skip 259, skip 260, color 0x1104a321dbc80, skip 259, skip 260, skip 260,
  color 0x1214832982480, skip 262, skip 383, skip 383, skip 383, skip 479, skip 387, skip 387, skip 483, skip
  741, skip 399, skip 407, skip 407, skip 503, skip 503, skip 643, skip 643], skip 928, branch [skip 7, skip 7,
  skip 7, skip 119, skip 119, color 0x583ad43183d82, color 0x283cd40983d82, skip 264, color 0x3a9b8a0309501,
  color 0x529b8a0489501, skip 268, skip 936, color 0x2c38e118a501, color 0x429b8a0589501, color 0x129b8a0589501,
  skip 383, skip 383, skip 383, skip 479, skip 387, skip 483, color 0x321483318ba00, skip 407, skip 407, skip
  503, skip 503, skip 1704, skip 1704], skip 7, skip 7, skip 7, skip 119, skip 119, branch [skip 264, color
  0x3e1d0a048bd01, color 0x181c83295a480, skip 936, color 0x5c60a298bd01, color 0x459d0a058bd01, skip 383, skip
  383, skip 479, skip 387, skip 1568, skip 483, color 0x301c83310ba00, skip 399, color 0x546099bb29404, skip 407,
  skip 503, skip 1704, color 0x1b82d433d9802], branch [skip 264, color 0x62bcd28983d82, color 0x521ae204e0d01,
  color 0x1b18832952480, skip 936, color 0x2a1a8a058bd01, color 0x421a8a058cd01, skip 383, skip 383, skip 479,
  skip 387, skip 1568, skip 483, color 0x35108318dba00, skip 399, color 0x4a1a8a050ce01, skip 407, skip 503, skip
  1704, color 0x5284d409db802], skip 264, branch [skip 268, skip 808, skip 808, color 0x451d0a058bd01, color
  0x161e0a058bd01, skip 383, skip 383, skip 479, skip 387, skip 1568, skip 483, color 0x321483018ba00, skip 399,
  skip 1696, skip 407, skip 503, skip 503, skip 1704], branch [skip 268, skip 936, color 0x539d0a848a501, color
  0x5438e298a501, color 0x151be204e0d01, skip 383, skip 383, skip 383, skip 387, skip 1568, skip 483, skip 2150,
  skip 399, color 0x651b8e048a501, skip 407, skip 407, skip 503, skip 2188], branch [skip 383, skip 383, skip
  383, skip 479, skip 387, skip 652, skip 483, skip 749, skip 399, skip 651, skip 407, skip 407, skip 503, skip
  503, skip 651], skip 936, branch [skip 383, skip 383, skip 383, skip 479, skip 1568, skip 483, color
  0x21c1a13b0c184, skip 399, skip 1696, skip 407, skip 503, skip 503, skip 1704], branch [skip 383, skip 383,
  skip 383, skip 479, skip 387, skip 483, skip 2150, skip 399, skip 1696, skip 407, skip 503, skip 503, skip
  1704], branch [skip 383, skip 383, skip 383, skip 479, skip 387, skip 1568, skip 2150, skip 399, color
  0x4c1b8e058a501, skip 407, skip 407, skip 503, skip 1704], branch [skip 383, skip 383, skip 383, skip 479, skip
  387, skip 1568, skip 483, skip 399, skip 2182, skip 407, skip 407, skip 503, skip 1704], skip 383, skip 383,
  skip 383, skip 479, skip 387, skip 1568, skip 483, branch [skip 399, skip 407, skip 407, skip 491, skip 1485],
  skip 399, branch [skip 407, skip 407, skip 503, skip 503, skip 1411], skip 407, skip 407, skip 503, skip 503,
  skip 1704, branch []], branch [skip 7, skip 7, skip 7, skip 119, skip 119, branch [skip 259, color
  0x364ad451a3d82, skip 259, skip 260, color 0x45b50a058bd01, skip 383, skip 383, skip 479, skip 1666, skip 387,
  skip 387, skip 483, skip 741, skip 399, skip 495, skip 643, skip 407, skip 503, skip 643, skip 643], branch
  [skip 259, skip 260, color 0xd24a3315bc80, skip 259, skip 260, color 0x42328a058cd01, skip 383, skip 383, skip
  479, skip 1666, skip 387, skip 387, skip 483, skip 741, skip 399, skip 495, skip 643, skip 407, skip 503, skip
  643, skip 643], skip 259, skip 260, branch [skip 259, skip 260, skip 260, color 0x1924a328dbc80, skip 383, skip
  383, skip 383, skip 741, skip 387, skip 387, skip 483, skip 741, skip 399, skip 495, skip 643, skip 407, skip
  407, skip 503, skip 643], branch [skip 259, skip 260, skip 260, color 0x42350e058a501, skip 383, skip 383, skip
  383, skip 479, skip 387, skip 387, skip 483, skip 741, skip 399, skip 495, skip 643, skip 407, skip 407, skip
  503, skip 643], skip 259, skip 260, skip 260, branch [skip 383, skip 383, skip 383, skip 479, skip 741, skip
  387, skip 387, skip 741, skip 399, skip 495, skip 643, skip 407, skip 407, skip 503, skip 643], branch [skip
  383, skip 383, skip 383, skip 479, skip 741, skip 387, skip 387, skip 483, skip 399, skip 495, skip 643, skip
  407, skip 407, skip 503, skip 643], skip 383, skip 383, skip 383, skip 479, skip 1666, skip 387, skip 387, skip
  483, skip 741, skip 399, skip 495, skip 643, skip 407, skip 407, skip 503, skip 503, skip 643, skip 643], skip
  928, branch [skip 7, skip 7, skip 7, skip 119, skip 119, branch [skip 264, color 0x52510a848bd01, skip 268,
  skip 936, color 0x2a500a958bd01, color 0x45a90a058bd01, skip 383, skip 383, skip 479, skip 1666, skip 387, skip
  483, color 0x12290e050ba81, skip 495, skip 1696, skip 407, skip 503, skip 1704, skip 1704], branch [skip 264,
  color 0x62290a030bd01, color 0x622d0a0489501, skip 268, skip 936, color 0x42290a058cd01, skip 383, skip 383,
  skip 479, skip 1666, skip 387, skip 483, color 0x3520cb30dba00, skip 495, skip 1696, skip 407, skip 503, skip
  1704, skip 1704], skip 264, branch [skip 268, skip 808, skip 808, skip 808, color 0x16290a030bd01, skip 383,
  skip 383, skip 479, skip 1666, skip 387, skip 483, color 0x16290a030ba81, skip 495, skip 1696, skip 407, skip
  503, skip 503, skip 1704], branch [skip 268, skip 936, color 0x56290a048e501, color 0x12510a848a501, skip 383,
  skip 383, skip 383, skip 1666, skip 387, skip 483, color 0x2134a6258bb00, skip 495, skip 1696, skip 407, skip
  407, skip 503, skip 1704], branch [skip 268, skip 936, color 0x2528e118a501, color 0x42510a858a501, skip 383,
  skip 383, skip 383, skip 479, skip 387, skip 483, color 0x322483310ba00, skip 495, skip 1696, skip 407, skip
  407, skip 503, skip 1704], skip 268, skip 936, branch [skip 383, skip 383, skip 383, skip 479, skip 1666, skip
  483, color 0x6320cb28dba00, skip 495, skip 1696, skip 407, skip 503, skip 503, skip 1704], branch [skip 383,
  skip 383, skip 383, skip 479, skip 1666, skip 387, color 0x32a04b310ba00, skip 495, skip 1696, skip 407, skip
  407, skip 503, skip 1704], branch [skip 383, skip 383, skip 383, skip 479, skip 1666, skip 387, skip 483, skip
  495, skip 1696, skip 407, skip 407, skip 503, skip 1704], skip 383, skip 383, skip 383, skip 479, skip 1666,
  skip 387, skip 483, branch [skip 1477, skip 407, skip 407, skip 491, skip 1485], skip 495, skip 1696, skip 407,
  skip 407, skip 503, skip 503, skip 1704, skip 1704], branch [skip 7, skip 7, skip 7, skip 119, skip 119, branch
  [skip 264, color 0x56360a048bd01, color 0x230089d93d01, skip 936, color 0x15b28a058bd01, color 0x15b50a058bd01,
  skip 383, skip 383, skip 479, skip 1666, skip 387, skip 387, skip 483, skip 399, skip 1696, skip 407, skip 503,
  skip 1704, color 0x15b60a058bd01], branch [skip 264, skip 808, color 0x5230622c90d01, color 0x1300e1d8a501,
  skip 936, color 0x29328a058bd01, color 0x41328a058cd01, skip 383, skip 383, skip 479, skip 1666, skip 387, skip
  387, skip 483, skip 399, skip 1696, skip 407, skip 503, skip 1704, color 0x12328a058cd01], skip 264, branch
  [skip 268, skip 808, skip 808, skip 808, skip 383, skip 383, skip 479, skip 1666, skip 387, skip 387, skip 483,
  skip 399, skip 1696, skip 407, skip 503, skip 503, skip 1704], branch [skip 268, skip 936, color
  0x56350a048bd01, color 0x1530622c90d01, skip 383, skip 383, skip 383, skip 1666, skip 387, skip 387, skip 483,
  skip 399, skip 1696, skip 407, skip 407, skip 503, skip 2188], branch [skip 270, skip 936, color
  0x3e02d031c4d82, color 0x1230622990d01, color 0x4235620590d01, skip 383, skip 383, skip 383, skip 479, skip
  387, skip 387, skip 483, skip 399, skip 1696, skip 407, skip 407, skip 503, skip 2190], branch [skip 383, skip
  383, skip 383, skip 479, skip 749, skip 387, skip 387, skip 483, skip 399, skip 651, skip 407, skip 407, skip
  503, skip 503, skip 651], skip 936, branch [skip 383, skip 383, skip 383, skip 479, skip 1666, skip 387, skip
  483, skip 399, skip 1696, skip 407, skip 503, skip 503, skip 1704], branch [skip 383, skip 383, skip 383, skip
  479, skip 1666, skip 387, skip 483, skip 399, skip 1696, skip 407, skip 503, skip 503, skip 1704], branch [skip
  383, skip 383, skip 383, skip 479, skip 1666, skip 387, skip 387, skip 399, skip 1696, skip 407, skip 407, skip
  503, skip 1704], skip 383, skip 383, skip 383, skip 479, skip 1666, skip 387, skip 387, skip 483, skip 399,
  skip 1696, skip 407, skip 407, skip 503, skip 503, skip 1704, branch []], skip 7, skip 7, skip 7, skip 119,
  skip 119, branch [skip 264, branch [skip 268, skip 936, color 0x565a8a048bd01, skip 383, skip 383, skip 487,
  skip 387, skip 1568, skip 483, skip 491, skip 399, skip 495, skip 1696, color 0x5d5c5a2298603, skip 407, skip
  2188], branch [skip 383, skip 383, skip 479, skip 487, skip 387, skip 387, skip 483, skip 491, skip 399, skip
  495, skip 651, skip 651, skip 407, skip 503, skip 651], skip 936, branch [skip 383, skip 383, skip 479, skip
  487, skip 387, skip 483, skip 491, skip 399, skip 495, skip 1696, skip 1696, skip 503, skip 1704], branch [skip
  383, skip 383, skip 479, skip 487, skip 387, skip 387, skip 491, skip 399, skip 495, skip 1696, color
  0x4c5d0a058bd01, skip 407, skip 1704], skip 383, skip 383, skip 479, skip 1666, skip 387, skip 1568, skip 483,
  branch [skip 399, skip 491, skip 407, skip 491, skip 491], skip 399, skip 495, skip 1696, branch [skip 407,
  skip 503, skip 1411], skip 407, skip 503, skip 1704, branch []], branch [skip 264, skip 808, branch [skip 268,
  skip 936, color 0x2d228a048bd01, skip 383, skip 383, skip 1353, skip 387, skip 1568, skip 483, color
  0x3120cb30d3a00, skip 399, skip 495, skip 1696, color 0x4d228a060cd01, skip 407, skip 2188], branch [skip 383,
  skip 383, skip 479, skip 1666, skip 387, skip 387, skip 483, skip 749, skip 399, skip 495, skip 651, skip 651,
  skip 407, skip 503, skip 651], skip 936, branch [skip 383, skip 383, skip 479, skip 1666, skip 387, skip 483,
  color 0x59b0cb00d3a00, skip 399, skip 495, skip 1696, skip 1696, skip 503, skip 1704], branch [skip 383, skip
  383, skip 479, skip 1666, skip 387, skip 387, skip 1357, skip 399, skip 495, skip 1696, color 0x4c228a058cd01,
  skip 407, skip 1704], skip 383, skip 383, skip 479, skip 1666, skip 387, skip 1568, skip 483, branch [skip 399,
  skip 1477, skip 407, skip 491, skip 1485], skip 399, skip 495, skip 1696, branch [skip 407, skip 503, skip
  1411], skip 407, skip 503, skip 1704, branch []], skip 264, branch [skip 268, skip 808, skip 808, skip 808,
  skip 808, skip 383, skip 383, skip 479, skip 1666, skip 387, skip 808, skip 483, branch [skip 399, skip 1477,
  skip 407, skip 491], skip 399, skip 495, skip 1696, skip 1696, skip 407, skip 503, skip 503, skip 808], branch
  [skip 268, skip 936, branch [skip 383, skip 383, skip 383, skip 1353, skip 387, skip 483, color
  0x15650a048ba81, skip 399, skip 495, skip 1696, skip 1696, skip 407, skip 503], branch [skip 383, skip 383,
  skip 383, skip 1353, skip 387, skip 483, skip 1674, skip 399, skip 495, skip 1696, skip 1696, skip 407, skip
  503], branch [skip 383, skip 383, skip 383, skip 1353, skip 387, skip 1568, skip 483, skip 399, skip 495, skip
  1696, color 0x49250e058a501, skip 407, skip 407], skip 383, skip 383, skip 383, skip 1666, skip 387, skip 1568,
  skip 483, branch [skip 399, skip 1477, skip 407, skip 407], skip 399, skip 495, skip 1696, branch [skip 407,
  skip 407, skip 503], skip 407, skip 407, skip 503, skip 2188], branch [branch [skip 383, skip 383, skip 383,
  skip 479, skip 387, skip 270, skip 483, skip 749, skip 270, skip 495, skip 270, skip 270, skip 270, skip 270,
  skip 503], skip 936, branch [skip 383, skip 383, skip 383, skip 479, skip 387, skip 483, skip 2158, skip 399,
  skip 495, skip 1696, skip 1696, skip 407, skip 503], branch [skip 383, skip 383, skip 383, skip 479, skip 387,
  skip 483, skip 1674, skip 399, skip 495, skip 1696, skip 1696, skip 407, skip 503], branch [skip 383, skip 383,
  skip 383, skip 479, skip 387, skip 387, skip 1357, skip 399, skip 495, skip 1696, color 0x4c250e058a501, skip
  407, skip 407], skip 383, skip 383, skip 383, skip 479, skip 387, skip 1568, skip 483, branch [skip 399, skip
  1477, skip 407, skip 407, skip 491], skip 399, skip 495, skip 1696, branch [skip 407, skip 407, skip 503], skip
  407, skip 407, skip 503, branch []], branch [skip 383, skip 383, skip 383, skip 479, skip 1666, skip 387, skip
  387, skip 483, skip 749, skip 399, skip 495, skip 651, skip 651, skip 407, skip 407, skip 503, skip 503, skip
  651], skip 936, branch [skip 383, skip 383, skip 383, skip 479, skip 1666, skip 387, skip 483, branch [skip
  399, skip 1477, skip 407, skip 491, skip 1485], skip 399, skip 495, skip 1696, skip 1696, skip 407, skip 503,
  skip 503, skip 1704], branch [skip 383, skip 383, skip 383, skip 479, skip 1666, skip 387, skip 483, branch
  [skip 399, skip 1477, skip 407, skip 491, skip 1485], skip 399, skip 495, skip 1696, skip 1696, skip 407, skip
  503, skip 503, skip 1704], branch [skip 383, skip 383, skip 383, skip 479, skip 1666, skip 387, skip 387, skip
  1357, skip 399, skip 495, skip 1696, branch [skip 407, skip 407, skip 503, skip 1411], skip 407, skip 407, skip
  503, skip 1704], branch [skip 383, skip 383, skip 383, skip 479, skip 1666, skip 387, skip 387, skip 483, skip
  399, skip 495, skip 1696, branch [skip 407, skip 407, skip 503, skip 1411], skip 407, skip 407, skip 503, skip
  1704], skip 383, skip 383, skip 383, skip 479, skip 1666, skip 387, skip 1568, skip 483, branch [skip 399, skip
  1477, skip 407, skip 407, skip 491, skip 1485], skip 399, skip 495, skip 1696, branch [skip 407, skip 407, skip
  503, skip 503, skip 1411], skip 407, skip 407, skip 503, skip 503, skip 1704, branch []]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
private def cert148_560 := need_of_pair_third (148,560) tree148_560 (by
  rw [thirdPool_eq]
  decide +kernel)

private def tree148_584 (α : Type) (skip color : Nat → α) (branch : List α → α) : α :=
  branch [skip 256, branch [skip 260, skip 800, branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, color
  0x2935d489e3d82, skip 264, skip 800, color 0x58d1c212c0583, skip 268, skip 800, skip 800, skip 800, color
  0x59b90e048a501, skip 383, skip 383, skip 383, skip 479, skip 387, skip 483, skip 483, skip 407, skip 407, skip
  503, skip 503, skip 800, skip 800], skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, branch [skip 264, skip 808,
  skip 808, skip 808, color 0x5a3e0a148ad01, color 0x23e0a158cd01, skip 383, skip 383, skip 479, skip 387, skip
  1568, skip 483, skip 483, skip 399, skip 2180, skip 407, skip 503, skip 1704, color 0x52b65489db802], skip 264,
  skip 808, branch [skip 270, skip 808, color 0x5a3e0a948a501, color 0x5bb5d48983d82, color 0x238dd4b183d82, skip
  383, skip 383, skip 383, skip 387, skip 1568, skip 483, skip 483, skip 399, skip 2180, skip 407, skip 407, skip
  503, skip 2190], skip 808, skip 808, branch [skip 383, skip 383, skip 383, skip 479, skip 1196, skip 483, skip
  483, skip 399, skip 1696, skip 407, skip 503, skip 503, skip 1704], branch [skip 383, skip 383, skip 383, skip
  479, skip 387, skip 483, skip 483, skip 399, skip 1696, skip 407, skip 503, skip 503, skip 1704], branch [skip
  383, skip 383, skip 383, skip 479, skip 387, skip 1568, skip 483, skip 399, skip 2180, skip 407, skip 407, skip
  503, skip 1704], branch [skip 383, skip 383, skip 383, skip 479, skip 387, skip 1568, skip 483, skip 399, skip
  2180, skip 407, skip 407, skip 503, skip 1704], skip 383, skip 383, skip 383, skip 479, skip 387, skip 1568,
  skip 483, skip 483, skip 399, skip 2180, skip 407, skip 407, skip 503, skip 503, skip 1704, branch []], skip
  800, skip 800, branch [skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, branch [skip 264, skip 800, color
  0x3295d489a3d82, skip 268, skip 800, color 0x2a1e0a058bd01, color 0x421e0a058cd01, skip 383, skip 383, skip
  479, skip 479, skip 387, skip 483, skip 483, skip 495, skip 1696, skip 407, skip 503, skip 1704, skip 1704],
  skip 264, skip 800, branch [skip 268, skip 800, skip 800, color 0x5d196204e0d01, skip 383, skip 383, skip 383,
  skip 479, skip 387, skip 483, skip 483, skip 495, skip 800, skip 407, skip 407, skip 503, skip 800], branch
  [skip 268, skip 800, skip 800, color 0x264dd4b083d82, skip 383, skip 383, skip 383, skip 479, skip 387, skip
  483, skip 483, skip 495, skip 1696, skip 407, skip 407, skip 503, skip 1704], skip 268, skip 800, skip 800,
  skip 800, branch [skip 383, skip 383, skip 383, skip 479, skip 479, skip 387, skip 483, skip 495, skip 800,
  skip 407, skip 407, skip 503, skip 800], skip 383, skip 383, skip 383, skip 479, skip 479, skip 387, skip 483,
  skip 483, skip 495, skip 800, skip 407, skip 407, skip 503, skip 503, skip 800, skip 800], branch [skip 7, skip
  7, skip 7, skip 7, skip 7, skip 7, branch [skip 264, skip 808, color 0x628dd4b1a3d82, skip 268, skip 808, color
  0x2a460a158bd01, skip 383, skip 383, skip 479, skip 479, skip 387, skip 387, skip 483, skip 399, skip 1696,
  skip 407, skip 503, skip 1704, color 0x528e54b1db802], skip 264, skip 808, branch [skip 268, skip 808, color
  0x5d460a948a501, skip 808, color 0x5d416664a0d01, skip 383, skip 383, skip 383, skip 479, skip 387, skip 387,
  skip 483, skip 399, skip 1696, skip 407, skip 407, skip 503, skip 2188], branch [skip 268, skip 808, color
  0x3e0dd4b186582, color 0x5e0dd4b183d82, skip 383, skip 383, skip 383, skip 479, skip 387, skip 387, skip 483,
  skip 399, skip 1696, skip 407, skip 407, skip 503, skip 2190], skip 268, skip 808, branch [skip 383, skip 383,
  skip 383, skip 479, skip 479, skip 387, skip 483, skip 399, skip 1696, skip 407, skip 503, skip 503, skip
  1704], branch [skip 383, skip 383, skip 383, skip 479, skip 479, skip 387, skip 483, skip 399, skip 1696, skip
  407, skip 503, skip 503, skip 1704], branch [skip 383, skip 383, skip 383, skip 479, skip 479, skip 387, skip
  387, skip 399, skip 1696, skip 407, skip 407, skip 503, skip 1704], skip 383, skip 383, skip 383, skip 479,
  skip 479, skip 387, skip 387, skip 483, skip 399, skip 1696, skip 407, skip 407, skip 503, skip 503, skip 1704,
  branch []], skip 7, skip 7, skip 7, skip 7, skip 7, skip 7, branch [skip 264, skip 808, branch [skip 268, skip
  808, color 0x5d260a148ad01, skip 383, skip 383, skip 479, skip 387, skip 1568, skip 483, skip 483, skip 399,
  skip 495, skip 1696, color 0x6524e214e0d01, skip 407, skip 2188], skip 808, skip 808, branch [skip 383, skip
  383, skip 479, skip 479, skip 387, skip 483, skip 483, skip 399, skip 495, skip 1696, skip 1696, skip 503, skip
  1704], branch [skip 383, skip 383, skip 479, skip 479, skip 387, skip 387, skip 483, skip 399, skip 495, skip
  1696, color 0x48260a158cd01, skip 407, skip 1704], skip 383, skip 383, skip 479, skip 479, skip 387, skip 1568,
  skip 483, skip 483, skip 399, skip 495, skip 1696, branch [skip 407, skip 503, skip 1411], skip 407, skip 503,
  skip 1704, branch []], skip 264, skip 808, branch [skip 268, skip 808, branch [skip 383, skip 383, skip 383,
  skip 479, skip 387, skip 483, skip 483, skip 399, skip 495, skip 1696, skip 1696, skip 407, skip 503], skip
  808, branch [skip 383, skip 383, skip 383, skip 479, skip 387, skip 1568, skip 483, skip 399, skip 495, skip
  1696, skip 2182, skip 407, skip 407], skip 383, skip 383, skip 383, skip 479, skip 387, skip 1568, skip 483,
  skip 483, skip 399, skip 495, skip 1696, branch [skip 407, skip 407, skip 503], skip 407, skip 407, skip 503,
  skip 2188], branch [skip 270, skip 808, branch [skip 383, skip 383, skip 383, skip 479, skip 387, skip 483,
  skip 483, skip 399, skip 495, skip 1696, skip 1696, skip 407, skip 503], skip 808, branch [skip 383, skip 383,
  skip 383, skip 479, skip 387, skip 387, skip 483, skip 399, skip 495, skip 1696, skip 2180, skip 407, skip
  407], skip 383, skip 383, skip 383, skip 479, skip 387, skip 1568, skip 483, skip 483, skip 399, skip 495, skip
  1696, branch [skip 407, skip 407, skip 503], skip 407, skip 407, skip 503, skip 2190], skip 808, skip 808,
  branch [skip 383, skip 383, skip 383, skip 479, skip 479, skip 387, skip 483, skip 483, skip 399, skip 495,
  skip 1696, skip 1696, skip 407, skip 503, skip 503, skip 1704], branch [skip 383, skip 383, skip 383, skip 479,
  skip 479, skip 387, skip 483, skip 483, skip 399, skip 495, skip 1696, skip 1696, skip 407, skip 503, skip 503,
  skip 808], branch [skip 383, skip 383, skip 383, skip 479, skip 479, skip 387, skip 387, skip 483, skip 399,
  skip 495, skip 1696, branch [skip 407, skip 407, skip 503, skip 1411], skip 407, skip 407, skip 503, skip
  1704], branch [skip 383, skip 383, skip 383, skip 479, skip 479, skip 387, skip 387, skip 483, skip 399, skip
  495, skip 1696, skip 2182, skip 407, skip 407, skip 503, skip 1704], skip 383, skip 383, skip 383, skip 479,
  skip 479, skip 387, skip 1568, skip 483, skip 483, skip 399, skip 495, skip 1696, branch [skip 407, skip 407,
  skip 503, skip 503, skip 1411], skip 407, skip 407, skip 503, skip 503, skip 1704, branch []]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
private def cert148_584 := need_of_pair_third (148,584) tree148_584 (by
  rw [thirdPool_eq]
  decide +kernel)

end E19InsideZeroBalanced

open E19InsideZeroBalanced

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2.H1 := by
  intro x hx
  rw [bucket1_eq] at hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cert52_140
  · exact cert52_642
  · exact cert52_704
  · exact cert84_642
  · exact cert84_648
  · exact cert140_592
  · exact cert140_704
  · exact cert146_200
  · exact cert146_324
  · exact cert146_578
  · exact cert146_672
  · exact cert148_560
  · exact cert148_584
