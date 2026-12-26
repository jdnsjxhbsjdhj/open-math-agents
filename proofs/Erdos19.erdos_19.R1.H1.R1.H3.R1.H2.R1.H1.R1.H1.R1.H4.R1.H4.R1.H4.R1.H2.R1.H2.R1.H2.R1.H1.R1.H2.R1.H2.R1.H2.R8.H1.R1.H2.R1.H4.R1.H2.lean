import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8_H1_R1_H2_R1_H4_R1

/-! Verify the palettes for the final three blocks. -/

/- Decode compact actions for the three final blocks. -/

namespace E19InsideLowCompact

private def words (width : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | n+1, data => data % 2^width :: words width n (data >>> width)

private def action (x : Nat) : Nat :=
  if x.testBit 0 then 4096 + x/2 else x/2

private def middle : Nat → List Nat → List (Sum Nat (List Nat)) × List Nat
  | 0, data => ([],data)
  | _+1, [] => ([],[])
  | n+1, tag::data =>
    if tag.testBit 0 then
      let (rest,remain) := middle n data
      (.inl (tag/2)::rest,remain)
    else
      let k := tag/2
      let (rest,remain) := middle n (data.drop k)
      (.inr ((data.take k).map action)::rest,remain)

private def first : Nat → List Nat → List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep
  | 0, _ => []
  | _+1, [] => []
  | n+1, tag::data =>
    if tag.testBit 0 then
      .inl (tag/2)::first n data
    else
      let (steps,remain) := middle (tag/2) data
      .inr steps::first n remain

def decode (n : Nat) (chunks : List (Nat × Nat × Nat)) : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  first n (chunks.flatMap fun (n,width,packed) => words width n packed)

end E19InsideLowCompact

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_82_176_642_776

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  (94266232186113, [(22,0x40680002190004061000118200205100003408020500a001240004488002112000844088010c001042200090848004090009014800403020252001014410005040081302000488)]),
  (73427717827075, [(24,0xf00001388020060400038080105080021410010501040124020048800212108004501001120800441080110200243000090484004090005014200403012054000094804005042001300022488)]),
  (80001712555525, [(12,0x2005081001210000c8118011102004410011048004403080052080014410005040021300020488)]),
  (26566877252617, [(3,0x412040101501000488)]),
  (45277999860618, [(10,0x250400414020084500081110000c21080054004014802005102001300020488)]),
  (40838132082956, [(6,0x40411004054001014800045100101410002488)]),
  (47524908898830, [(5,0x1001044008148008051004014102004c0)]),
  (61794288209312, [(4,0x450100085104001300400488)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 28 [(16,9,0x804060b008040636ff88bfe0f0783c1e0f),(16,3,0x25b2d925d669),(16,6,0x24114104114b0411760c1043),(16,10,0xc00010070000401c03000040503c010040101405),(16,6,0x410c50c50c10410cb0410f6),(16,10,0xc0300c36c0001004030040100c030040900c01),(16,4,0x333933373933393b),(16,10,0xbfeffbfeffbfeffbfeff00f00c0003c030000c03),(16,10,0x14010040100c0d00401004367fc20bfeffbfeff),(16,3,0x2c96db249759),(16,6,0x14524114104114d0410760c1),(16,10,0x436c00010070000401c03000140103c0100401),(16,4,0x3111353531113d11),(16,10,0xbfeffbfeffbfeffc0001004030040100c0300c01),(16,10,0xbfeff7feffbfeffbfeffbfc1cbfeffbfeffbfeff),(16,10,0xbfeffbfeffbfeffbfeffbfeff071ffbfdff7fdff),(16,10,0xbfeffbfeffbfeffbfeffbfeffbfc18bfeffbfeff),(16,10,0xbfc18bfeffbfeffbfeffbfeffbfeffbfeff062ff),(16,10,0xbfeffbfeffbfeffbfeffbfeffbfeffbfeffbfeff),(10,10,0xbfeffbfeffbfeffbfeffbfeff)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 82, 176, 642, 776] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 82, 176, 642, 776] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_82_176_642_776
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_82_176_642_784

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  (32520960255233, [(22,0x4068000219000406200011820020510000940402050088012400014820801140008448000310800844088010c00104210801048c00405000854008014810005040081300100488)]),
  (55167664358787, [(11,0x3c00000e10002181000850404012208004410011088200403000252010014108024c0)]),
  (18430403577349, [(10,0x262000098082005080003204000c09001100c20014810005040021300020488)]),
  (29554891238407, [(12,0x1005010021240080488002114020044800211020084220003084008409000301408014200104c0)]),
  (70547313527817, [(3,0x80140800414102004c0)]),
  (88219540168972, [(8,0x2005008101204040441010104400815000045080081300004488)]),
  (30447460797453, [(4,0x8050400092200011500002488)]),
  (47559134419470, [(7,0x54200015041001044008148000250804014120004c0)]),
  (85367744502929, [(4,0x10482004100c00114204004c0)]),
  (2788542298132, [(10,0x4050110012200084120005044008403200054080014820005080201300002488)]),
  (107446598644630, [(3,0x340800214804004c0)]),
  (101816800018585, [(8,0x107000101810010504080122040041100025208001411000488)]),
  (97019210032538, [(3,0x8010240021500010488)]),
  (103576651342108, [(3,0x10018400801411000488)]),
  (82300332311715, [(3,0x4014202001500080488)]),
  (5030791584036, [(3,0x2011041001480100488)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 28 [(64,10,0x5c0100405c000105c05004170040100413004050040107c010040100413014010143605c010040506c0105c050040505c010041700405004010040100401004170140101436804207fc0f03c0f03c0f),(64,10,0xc0501403024010040300405004010040100c010040f0140100c3681420bfeffbfeffbfeffbfeffbfeffbfeffc000100700c0001c03000740d04c010040d0040b0040102c01004010040b0640104c36),(64,10,0xbfeffc00010040100c0100c0500c150040100403004050040100c0100c010040f0140100c36c0300c0300c0300c030003c0f01c0b01c070440b01c0702c0701c0704c0b01c070443600c010040100c01),(64,10,0xbfeffbfeffbfeffbfeffbfeff062ffbfeffbfeffbfeffbfeffbfeffbfc18bfeffbfeffbfeffbfeffbfeffbfeffbfeff072ffbfeffbfeffbfeffbfeffbfeffbfeffbfc1cbfeffbfeffbfeffbfeffbfeff),(30,10,0xbfeffbfeffbfeffbfeffbfeffbfeffbfeffbfeffbfeffbfeffbfeffbfeffbfeffbfc18bfeff)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 82, 176, 642, 784] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 82, 176, 642, 784] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_82_176_642_784
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_82_176_642_1160

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 20 [(64,10,0xbfeffbfeffbfeffbfeffbfeffbfeffbfeffbfeffbfeffbfeffbfc18bfeffbfeffbfeffbfeffbfeffbfeff062ffbfeffbfeffbfeffbfeffbfeffbfc18bfeffbfeffbfeffbfeffbfeffbfeffbfeff07217),(6,10,0xbfeffbfeffbfeff)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 82, 176, 642, 1160] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 82, 176, 642, 1160] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_82_176_642_1160
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_82_176_642_1282

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 17 [(17,10,0x2ff314c5bfeffbfcc5316ffbfcc5316ffbfcc5bfeff)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 82, 176, 642, 1282] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 82, 176, 642, 1282] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_82_176_642_1282
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_82_176_642_1284

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 17 [(17,10,0x2ff314c5bfeffbfcc5316ffbfcc5316ffbfcc5bfeff)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 82, 176, 642, 1284] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 82, 176, 642, 1284] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_82_176_642_1284
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_82_176_642_1288

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 15 [(15,10,0x2ffbfeffbfeffbfeffbfeffbfeffbfeffbfeff)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 82, 176, 642, 1288] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 82, 176, 642, 1288] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_82_176_642_1288
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_82_176_642_1296

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 15 [(15,10,0x2ffbfeffbfeffbfeffbfeffbfeffbfeffbfeff)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 82, 176, 642, 1296] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 82, 176, 642, 1296] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_82_176_642_1296
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_82_176_644_776

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  (72877544674691, [(21,0x3880008604000380801050800214100105020041404010500800924020048804012028004501001120001441080110200442200050142004030008d0004014808004c0)]),
  (36921076909320, [(23,0x81c0000264002018800406080201808200510008140200149008012204004840101120200444000910200143000110480404090401014100403100054000414810005102001300600488)]),
  (49107768511370, [(21,0x41c000046800081810002602000941008050200112200024840009202008450080112002044400091040024208801024200150010052008014400045020081300020488)]),
  (20496023701777, [(16,0x200680100190020061004018200405080101408004501100108840042080810480204110401024100340001051000094080084c0)]),
  (97687288197654, [(13,0x118400206080101404004490002121002045000090440024050800d00002148080051008014080204c0)]),
  (4403584778910, [(25,0x1001a004006201001820004604001180800250800814040104901001220400484100120240045000211100084410021102010430080108201041210010240014050200d0008015002005201001301080488)]),
  (75938017065375, [(16,0x80064001018808006080801420200500801124040044800110c00044121001044400405000900c000b4000205100009408400488)]),
  (50670736269601, [(3,0x414100043400200488)]),
  (92996953081123, [(4,0x40041100085400009480080488)]),
  (101787814828324, [(6,0x4620000344000834000205022001300100488)]),
  (70420913986343, [(6,0x406100002d0000115000405200009408080488)]),
  (27186115600681, [(3,0x100100c80014088004c0)]),
  (61691879513268, [(4,0x4050108005100009408020488)]),
  (55203660892233, [(3,0x58400081440002488)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 28 [(24,6,0x64d14514514514d14d34534dda23cf3cf3cf),(24,11,0xa00c028030060140180d00600c01836ffe0140280d01a0540680500a04c06805),(24,6,0xc50d10c30f60c50c36c31430cd6430c3145),(24,6,0xc30f60c50c35431430c52c30c30c5143143),(24,5,0x19463a8ca35956318c6518ca319471),(24,10,0x2c0d02c0b02c0b02c0b0340b02c0d0db0fc3f0fbfeffbfeffbfeffbfeff),(24,6,0x1c51c71495f680b2d52cb2d32cf2cd2cb2cb),(24,11,0x600c1b7ff00a0140381300e01c0280500e014028070120140280501201402805),(24,4,0x533735377933355935375373),(24,6,0xc10410410410430410c1041143243041d83),(24,10,0x40701c0701c0100436c3f0fc3effbfeffbfeffbfeffbfc030140300409),(24,10,0xbfeffbfc1c01c0101c090040100401004010040100409004010040b00401),(24,10,0xc3f0fc3effbfeffbfeffbfeffbfeff0730fc3f0fc3f0fbfeffbfeffbfeff),(24,12,0x2ff2ff2ff2ff2ff2ff2ff2ff018dff30f30f30f2ff2ff2ff2ff2ff2ff2ff2ff0187ff30f),(24,12,0x2ff2ff2ff2ff2ff2ff2ffdff30f30f30f2ff2ff2ff2ff2ff2ff2ff2ff018dff30f30f30f),(8,12,0xdff30f30f30f30f2ff2ff)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 82, 176, 644, 776] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 82, 176, 644, 776] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_82_176_644_776
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_82_176_644_784

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  (30940412824065, [(19,0x101a008006400801840004608008144000250100814022004900005208000c4204011020104208801048200411000902400240500085400801480100488)]),
  (55285358630275, [(21,0x38800086040003808010508002141001050100414020024900801220080480a00114040044820051042004408011088001405080100c002340010052000114208004c0)]),
  (20044883991428, [(22,0x2068000118400206080401810080508200140240049000112202004821001202000c500201120200422000508220041200030440104090200d0008014200105024001301200488)]),
  (94645436318984, [(15,0x81c0000264002018802005100081410040448000910200143004010140044030020d0040015002005082001300400488)]),
  (56803443346441, [(9,0x101c00000e4001018080025040005240080442100101401014082004c0)]),
  (2903836084497, [(6,0x4050200114048004420400d0010014080084c0)]),
  (102371269806610, [(18,0x406200081820010604000341001050100212080804808011108005441010108200841210010440014090004d0004094801025020009300200488)]),
  (39072493124116, [(9,0x2001900000e1020018080085020004d0000094800045020281300002488)]),
  (106209648062998, [(4,0x407000801a0000214800204c0)]),
  (109012271666327, [(4,0x4405100100c0101408010488)]),
  (98727880700057, [(10,0x107000101810002602004142020048808010c010034000105400011481000488)]),
  (65976235934366, [(7,0x81404400480900114000844102005400801481080488)]),
  (111122389162399, [(6,0x40070000110c000240300105200009408400488)]),
  (5030791584036, [(3,0x34400081408100488)]),
  (54430671448870, [(3,0x40100c00414080204c0)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 28 [(16,6,0x3591451454d3da03cf3cf3cf),(16,5,0x694a57ecad694a5294ad),(16,12,0x1700100d00101500100100100100101903680101900500f),(16,5,0xa842d085b50b4210d42d),(16,6,0x550571c15c11c10410411f6),(16,10,0xbfeffbfeff01c010040700401054150540705c01),(16,10,0x1c07014050140501c070db0fc3f0fbfeffbfeff),(16,5,0x295e7a9da5294a529dad),(16,6,0x14524d1451451497768051c5),(16,4,0x959d555959bb9555),(16,12,0x3005003003003003003003005005005005003003036805),(16,6,0xc3d871470c51430c30c30c3),(16,4,0xf3333d33d333dddd),(16,10,0xbfeffbfeffbfeffbfc110440f00c0f0340300c03),(16,10,0xc0b00c0300c05014050140300c36c3f0fc3eff),(16,4,0x53553333b3333533),(16,10,0x730fc3f0fc3f0fbfeffbfeffbfeffbfeffbfc1c),(16,12,0x2ff018dff30f30f30f30f2ff2ff2ff2ff2ff2ff2ff2ff2ff),(16,10,0xbfeffbfeff0630fc3f0fc3effbfeffbfeffbfeff),(16,12,0x2ff2ff2ff2ff2ff2ff2ff018dff30f30f30f2ff2ff2ff2ff),(16,10,0xc3f0fbfeffbfeffbfeffbfeffbffd5c3f0fc3eff),(4,12,0xdff30f30f)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 82, 176, 644, 784] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 82, 176, 644, 784] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_82_176_644_784
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_82_176_644_1160

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 20 [(64,12,0x2ff2ff2ff2ff2ff2ff2ff2ff2ff30f30fdff2ff2ff2ff2ff2ff2ff2ff2ff2ff01830f30fdff2ff2ff2ff2ff2ff2ff2ff2ff2ff01830f30fdff2ff2ff2ff2ff2ff2ff2ff2ff2ff01881730f30f30f5172ff2ff2ff2ff2ff2ff2ff2ff2ff2ff01c),(6,12,0x30f30f30fdff2ff)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 82, 176, 644, 1160] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 82, 176, 644, 1160] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_82_176_644_1160
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_82_176_644_1282

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 17 [(17,11,0x30f18a31587b0fa2e31462aff5fe31462aff5fe3157faff)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 82, 176, 644, 1282] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 82, 176, 644, 1282] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_82_176_644_1282
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_82_176_644_1284

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 17 [(17,12,0xdff0c50c530f30fdff0c50c52ff2ff0c50c52ff2ff0c52ff2ff)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 82, 176, 644, 1284] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 82, 176, 644, 1284] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_82_176_644_1284
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_82_176_644_1288

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 15 [(15,12,0x30f30f30f30fdff2ff2ff2ff2ff2ff2ff2ff2ff2ff2ff)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 82, 176, 644, 1288] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 82, 176, 644, 1288] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_82_176_644_1288
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_82_176_644_1296

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 15 [(15,12,0x30f30f30f30fdff2ff2ff2ff2ff2ff2ff2ff2ff2ff2ff)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 82, 176, 644, 1296] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 82, 176, 644, 1296] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_82_176_644_1296
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_82_176_644_3328

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 82, 176, 644, 3328] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 82, 176, 644, 3328] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_82_176_644_3328
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_82_176_648_770

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  (46371575529987, [(17,0x21410010502004140410048820011404004480801110800442200510420042080090484004090005014200403000252000114208024c0)]),
  (22794124432388, [(15,0x20142080050080112200104810201120010441001108400142088010480104110011014004403000251000414210004c0)]),
  (93029094632838, [(4,0x10490100121040014200084c0)]),
  (26806112166919, [(5,0x21240400484002108200094800104c0)]),
  (5077375454090, [(9,0x940200449000092100084420003084200409010052008014400204c0)]),
  (100718613858699, [(5,0x11408400411000252000094400044c0)]),
  (47837514743828, [(4,0x40501000314000114400804c0)]),
  (63983517285792, [(3,0x920400214810004c0)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 28 [(64,10,0xc0300c0300c0300c000302c0d00c0900c0900c0d00c0900c0300c0300c0900c030db00c0300c0300c0300c00030040100c050040500c0100401004030040100c01004010da070800f03c0f03c0f03c0f),(64,10,0xbfeffbfeffbfeffbfeff062ffbfeffbfeffbfeffbfeffbfeffbfc1881effbfeffbfeffbfeffbfeffbfeffbff00c0300c0300c0300c000100401024070040703c01004010040901c0102c01004010db00),(45,10,0x2ffbfeffbfeffbfeffbfeffbfeffbfeffbfeffbfeffbfeffbfeffbfeffbfeffbfeff062ffbfeffbfeffbfeffbfeffbfeffbfc18bfeffbfeff)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 82, 176, 648, 770] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 82, 176, 648, 770] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_82_176_648_770
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_82_176_648_772

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  (99265957958147, [(19,0x38804006080801810000e02002141001050100092402004880201202800450200112080044208011020044210005014200403010052000114208004c0)]),
  (6206531191953, [(20,0x20068010019000026040101420040502020124010048800092100804808401120800442002110200442110010440044090009014004403001051000114204004c0)]),
  (99666432801943, [(6,0x26020009140002420802104801014410004c0)]),
  (31453659408537, [(5,0x41c00010500802111040014201004c0)]),
  (80885819398559, [(7,0x1001c000406202001820200501080140200814404004c0)]),
  (88593679489316, [(4,0x8420840104800814208004c0)]),
  (89651549645606, [(11,0x3c000086400201840000d0081011100024208201048080411040052002014200204c0)]),
  (50286909625768, [(5,0x21a00008484000902400114800204c0)]),
  (49176596136233, [(3,0x4140880014808004c0)]),
  (88753794372780, [(3,0x80184000094404004c0)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 28 [(24,8,0x1030101010701010b0b0303010136d5200f0f0f0f0f0f0f),(24,6,0xc30c31450c30c3d870c304d0410430411c1),(24,6,0x34d34f041d890c32532431430c92430c30c5),(24,10,0xbfeffbfc0d03c0d0040d004010040104401034010040f004010340100401),(24,12,0x1830f30f30f30f2ff2ff2ff2ff2ff2ff2ff2ff018217e0730f30f30f2ff2ff2ff2ff2ff),(24,10,0xc3f0fc3effbfeffbfeffbfeffbfc18c3f0fc3f0fbfeffbfeffbfeffbfeff),(24,10,0xc3effbfeffbfeffbfeffbfeffc3f0fc3f0fbfeffbfeffbfeffbfeff0630f),(5,12,0xe0730f30f30f30f)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 82, 176, 648, 772] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 82, 176, 648, 772] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_82_176_648_772
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_82_176_648_784

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  (32210647291137, [(10,0x8004900009204000c4204011020104210041082400405200100c08014800204c0)]),
  (55285509921283, [(15,0x2141001050104012402004880201202400448200510420044080090484004090005014200403000252000114208004c0)]),
  (49175951117194, [(6,0x25008003204000c21000908204014200204c0)]),
  (80423700807953, [(4,0x40508100104400114204004c0)]),
  (106185823590692, [(3,0x314000814208004c0)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 26 [(64,10,0xc0300358d6c030000cd600cd600403004033580100c010040100cd600c0100436c0300c0300c0300c030001c0300c0500c03014030240300c030140500c0700c0300c36354d50700f03c0f03c0f03c0f),(64,10,0xbfeffbfc14bfeffbfeffbfeffbfeffbfeff052ffbfeffbfeffbfeffbfeffbfc14bfeffbfeffbfeffbfeffbfeffbfeff062ffbfeffbfeffbfeffbfeffbfeffbfc18bfeffbfeffbfeffbfeffbfeff35b00),(20,10,0xbfeffbfeffbfeffbfeffbfeffbfeffbfeffbfeffbfeffbfeff)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 82, 176, 648, 784] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 82, 176, 648, 784] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_82_176_648_784
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_82_176_648_800

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  (46544045310467, [(13,0x214100105010041402080480a00114080044108011020024121001024001405080100c00114200024c0)]),
  (57900875484042, [(13,0x11240004484000320440048080211080024410021102000c211001082040412020051004014200204c0)]),
  (94167461414033, [(7,0x1014204004110009014004403001051000114204004c0)]),
  (75434124519577, [(3,0x2111040014201004c0)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 26 [(64,10,0xc0300358d6c0300014d6358d600c0300c033580300c0300c0300c053580501436c0300c0300c0300c0300014010040100c0300c01004070040100c03004050040100436354d50700f03c0f03c0f03c0f),(64,10,0xbfeffbfc14bfeffbfeffbfeffbfeffbfeff052ffbfeffbfeffbfeffbfeffbfc14bfeffbfeffbfeffbfeffbfeffbfeff062ffbfeffbfeffbfeffbfeffbfeffbfc18bfeffbfeffbfeffbfeffbfeff35b00),(20,10,0xbfeffbfeffbfeffbfeffbfeffbfeffbfeffbfeffbfeffbfeff)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 82, 176, 648, 800] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 82, 176, 648, 800] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_82_176_648_800
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_82_176_648_832

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  (11187874529795, [(10,0x100488020120200844420011042004408009048001405080100c04014200024c0)]),
  (72066540048799, [(3,0x100108480014200084c0)]),
  (72916106165664, [(4,0x1484000920400214210004c0)]),
  (18224935311652, [(3,0x2108200814208004c0)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 26 [(64,10,0x62ffbfeffbfeffbfeffbfeffbfeffbfc18bfeffbfeffbfeffbfeffbfeff354d535b00c0300358d6c0300358d6358d60040501401358010040100c07004d63580100436354d50780f03c0f03c0f03c0f),(58,10,0xbfeffbfeffbfeffbfeffbfeffbfeffbfeffbfeffbfeffbfeffbfeffbfc14bfeffbfeffbfeffbfeffbfeff052ffbfeffbfeffbfeffbfeffbfc14bfeffbfeffbfeffbfeffbfeffbfeff)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 82, 176, 648, 832] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 82, 176, 648, 832] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_82_176_648_832
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_82_176_648_1216

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 18 [(18,10,0x354d5354d5bfeffbfeff354d5bfeffbfcd5354d5354d5)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 82, 176, 648, 1216] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 82, 176, 648, 1216] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_82_176_648_1216
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_82_176_648_1282

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 15 [(15,10,0x2ffbfeffbfeffbfeffbfeffbfeffbfeffbfeff)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 82, 176, 648, 1282] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 82, 176, 648, 1282] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_82_176_648_1282
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_82_176_648_1284

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 15 [(15,10,0x2ffbfeffbfeffbfeffbfeffbfeffbfeffbfeff)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 82, 176, 648, 1284] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 82, 176, 648, 1284] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_82_176_648_1284
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_82_176_648_1288

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 13 [(13,10,0x2ffbfeffbfeffbfeffbfeffbfeffbfeff)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 82, 176, 648, 1288] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 82, 176, 648, 1288] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_82_176_648_1288
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_82_176_648_1296

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 13 [(13,10,0x2ffbfeffbfeffbfeffbfeffbfeffbfeff)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 82, 176, 648, 1296] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 82, 176, 648, 1296] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_82_176_648_1296
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_82_176_648_1312

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 13 [(13,10,0x2ffbfeffbfeffbfeffbfeffbfeffbfeff)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 82, 176, 648, 1312] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 82, 176, 648, 1312] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_82_176_648_1312
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_82_176_648_1344

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 13 [(13,10,0x2ffbfeffbfeffbfeffbfeffbfeffbfeff)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 82, 176, 648, 1344] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 82, 176, 648, 1344] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_82_176_648_1344
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_82_176_770_1288

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 15 [(15,10,0x2ffbfeffbfeffbfeffbfeffbfeffbfeffbfeff)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 82, 176, 770, 1288] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 82, 176, 770, 1288] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_82_176_770_1288
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_82_176_770_1296

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 15 [(15,10,0x2ffbfeffbfeffbfeffbfeffbfeffbfeffbfeff)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 82, 176, 770, 1296] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 82, 176, 770, 1296] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_82_176_770_1296
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_82_176_772_1288

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 15 [(15,10,0x30fc3f0fc3effbfeffbfeffbfeffbfeffbfeff)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 82, 176, 772, 1288] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 82, 176, 772, 1288] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_82_176_772_1288
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_82_176_772_1296

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 15 [(15,10,0x30fc3f0fc3effbfeffbfeffbfeffbfeffbfeff)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 82, 176, 772, 1296] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 82, 176, 772, 1296] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_82_176_772_1296
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_82_176_776_1296

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 13 [(13,10,0x2ffbfeffbfeffbfeffbfeffbfeffbfeff)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 82, 176, 776, 1296] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 82, 176, 776, 1296] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_82_176_776_1296
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_82_176_776_1312

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 13 [(13,10,0x2ffbfeffbfeffbfeffbfeffbfeffbfeff)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 82, 176, 776, 1312] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 82, 176, 776, 1312] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_82_176_776_1312
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_82_176_776_1344

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 13 [(13,10,0xd5354d5356ffbfeffbfcd5bfcd5bfeff)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 82, 176, 776, 1344] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 82, 176, 776, 1344] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_82_176_776_1344
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_82_176_784_1312

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 13 [(13,10,0xd5354d5356ffbfeffbfcd5bfcd5bfeff)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 82, 176, 784, 1312] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 82, 176, 784, 1312] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_82_176_784_1312
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_82_642_776_1160

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 20 [(64,10,0x7effbfeffbfeffbfeffbfc1f07c1f07c1fbfeffbfeffbfeffbfc1807c1f07c1f07effbfeffbfeffbfeff0601f07c1f07c1fbfeffbfeffbfeffbfc1807c1f07c1f07c1fbfeffbfeffbfeffbfeff071ff),(6,10,0xbfc1f07c1f07c1f)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 82, 642, 776, 1160] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 82, 642, 776, 1160] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_82_642_776_1160
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_82_642_776_1168

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 19 [(45,10,0x2ff094250942509425bfeffbfeffbfeff096ff096ffbfeffbfeffbfeffbfeffbfeffbfc18094250942509425bfeffbfeffbfeff096ff071ff)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 82, 642, 776, 1168] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 82, 642, 776, 1168] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_82_642_776_1168
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_82_642_776_1184

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 19 [(45,10,0x2ff37cdf37cdf37cdfbfeffbfeffbfeff37eff37effbfeffbfeffbfeffbfeffbfeffbfc1837cdf37cdf37cdfbfeffbfeffbfeff37eff071ff)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 82, 642, 776, 1184] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 82, 642, 776, 1184] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_82_642_776_1184
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_82_642_776_1216

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 19 [(45,10,0x2ff394e5394e5394e5bfeffbfeffbfeffbfeff396ffbfeffbfeffbfeffbfeffbfeffbfc18394e5394e5394e5bfeffbfeffbfeffbfeff071ff)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 82, 642, 776, 1216] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 82, 642, 776, 1216] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_82_642_776_1216
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_82_642_776_1284

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 17 [(17,10,0x2ffbfeffbfeffbfeffbfeffbfeffbfeffbfeffbfeff)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 82, 642, 776, 1284] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 82, 642, 776, 1284] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_82_642_776_1284
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_82_642_776_1296

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 15 [(15,10,0x2ffbfeffbfeffbfeffbfeffbfeffbfeffbfeff)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 82, 642, 776, 1296] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 82, 642, 776, 1296] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_82_642_776_1296
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_82_642_776_1312

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 15 [(15,10,0x2ffbfeffbfeffbfeffbfeffbfeffbfeffbfeff)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 82, 642, 776, 1312] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 82, 642, 776, 1312] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_82_642_776_1312
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_82_642_776_1344

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 15 [(15,10,0x2ffbfeffbfeffbfeffbfeffbfeffbfeffbfeff)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 82, 642, 776, 1344] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 82, 642, 776, 1344] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_82_642_776_1344
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_82_644_776_1160

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 20 [(56,11,0x7c0f81f03e07c0faff5febfd7faff5febfd7f81f03e07c0f81f5febfd7faff5febfd7f81803e07c0f81f03ebfd7faff5febfd7faff03007c0f81f03e07d7faff5febfd7faff5fe063ff817)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 82, 644, 776, 1160] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 82, 644, 776, 1160] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_82_644_776_1160
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_82_644_776_1168

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 19 [(31,11,0x1282504a094128255febfd7faff5febfc12aff04ac3d87aff5febfd7faff5febfd7faff5fe063ff817)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 82, 644, 776, 1168] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 82, 644, 776, 1168] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_82_644_776_1168
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_82_644_776_1184

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 19 [(31,11,0x6f8df1be37c6f8df5febfd7faff5febfc6faff1bec3d87aff5febfd7faff5febfd7faff5fe063ff817)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 82, 644, 776, 1184] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 82, 644, 776, 1184] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_82_644_776_1184
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_82_644_776_1216

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 19 [(31,11,0x728e51ca394728e55febfd7faff5febfd7faff1cac3d87aff5febfd7faff5febfd7faff5fe063ff817)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 82, 644, 776, 1216] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 82, 644, 776, 1216] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_82_644_776_1216
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_82_644_776_1296

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 15 [(15,12,0xdff30f30f30f2ff2ff2ff2ff2ff2ff2ff2ff2ff2ff2ff)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 82, 644, 776, 1296] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 82, 644, 776, 1296] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_82_644_776_1296
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_82_644_776_1312

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 15 [(15,12,0xdff30f30f30f2ff2ff2ff2ff2ff2ff2ff2ff2ff2ff2ff)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 82, 644, 776, 1312] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 82, 644, 776, 1312] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_82_644_776_1312
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_82_644_776_1344

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 15 [(15,12,0xdff30f30f30f2ff2ff2ff2ff2ff2ff2ff2ff2ff2ff2ff)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 82, 644, 776, 1344] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 82, 644, 776, 1344] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_82_644_776_1344
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_82_644_776_3328

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 82, 644, 776, 3328] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 82, 644, 776, 3328] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_82_644_776_3328
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_82_648_784_1168

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 18 [(48,10,0xbfc1f07c1f07c1fbfeffbfeffbfeffbfc1f07c1f07effbfeffbfeffbfc1407c1f07c1fbfeffbfeffbfeff0500d0540d07c0d03415bfc0dbfc140340d)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 82, 648, 784, 1168] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 82, 648, 784, 1168] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_82_648_784_1168
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_82_648_784_1184

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 17 [(27,10,0x2ffbfeffbfeffbfeffbfeffbfeffbfeff034cf036ff0340d33eff036ff0500d0340d)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 82, 648, 784, 1184] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 82, 648, 784, 1184] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_82_648_784_1184
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_82_648_784_1216

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 17 [(27,10,0x2ffbfeffbfeffbfeffbfeffbfeffbfeff034d5036ff0340d356ff036ff0500d0340d)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 82, 648, 784, 1216] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 82, 648, 784, 1216] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_82_648_784_1216
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_82_648_800_1184

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 18 [(38,10,0xbfc1f07c1f07c1fbfeffbfeffbfeffbfcc707c1f07c1fbfeffbfeffbfeff0501705c1f07c1705ccfbfcc7bfc1405c17)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 82, 648, 800, 1184] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 82, 648, 800, 1184] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_82_648_800_1184
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_82_648_800_1216

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 17 [(27,10,0x2ffbfeffbfeffbfeffbfeffbfeffbfeff0741d31eff0741d356ff076ff050c705c17)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 82, 648, 800, 1216] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 82, 648, 800, 1216] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_82_648_800_1216
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_82_648_832_1216

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 18 [(28,10,0xbfc1f07c1f07c1fbfeffbfeffbfeffbfccd0741705c1f07c1705cd5bfeffbfc1405c17)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 82, 648, 832, 1216] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 82, 648, 832, 1216] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_82_648_832_1216
end

set_option maxRecDepth 28000 in
set_option maxHeartbeats 65000000 in
theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8_H1_R1_H2_R1_H4_R1.H2 := by
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_82_176_642_776.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_82_176_642_784.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_82_176_642_1160.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_82_176_642_1282.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_82_176_642_1284.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_82_176_642_1288.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_82_176_642_1296.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_82_176_644_776.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_82_176_644_784.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_82_176_644_1160.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_82_176_644_1282.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_82_176_644_1284.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_82_176_644_1288.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_82_176_644_1296.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_82_176_644_3328.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_82_176_648_770.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_82_176_648_772.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_82_176_648_784.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_82_176_648_800.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_82_176_648_832.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_82_176_648_1216.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_82_176_648_1282.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_82_176_648_1284.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_82_176_648_1288.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_82_176_648_1296.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_82_176_648_1312.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_82_176_648_1344.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_82_176_770_1288.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_82_176_770_1296.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_82_176_772_1288.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_82_176_772_1296.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_82_176_776_1296.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_82_176_776_1312.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_82_176_776_1344.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_82_176_784_1312.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_82_642_776_1160.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_82_642_776_1168.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_82_642_776_1184.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_82_642_776_1216.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_82_642_776_1284.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_82_642_776_1296.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_82_642_776_1312.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_82_642_776_1344.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_82_644_776_1160.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_82_644_776_1168.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_82_644_776_1184.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_82_644_776_1216.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_82_644_776_1296.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_82_644_776_1312.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_82_644_776_1344.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_82_644_776_3328.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_82_648_784_1168.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_82_648_784_1184.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_82_648_784_1216.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_82_648_800_1184.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_82_648_800_1216.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_82_648_832_1216.tail ?_
  exact OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_nil
