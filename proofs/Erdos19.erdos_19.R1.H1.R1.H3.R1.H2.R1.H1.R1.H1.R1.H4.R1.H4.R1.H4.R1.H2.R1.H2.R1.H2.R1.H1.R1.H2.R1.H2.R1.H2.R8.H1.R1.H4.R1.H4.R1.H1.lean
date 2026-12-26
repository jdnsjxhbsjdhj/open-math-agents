import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8_H1_R1_H4_R1_H4_R1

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

namespace E19InsideTwoLowPart_42_140_530_1072_1216

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  (108614367329666, [(21,0x401c000806802001808080501002130020049000212200084810201140020444008110402044090010a0000c240801050200412010104420041080030142002480010508)]),
  (82058767537156, [(25,0x81a0004064000118400206080401810800502200140480050090013004004a000112204004820201120040444010110404044080090a00014208801048010411002094040024800208a04801420010502)]),
  (22697590425093, [(19,0x980820050102014020104880041208000c81100111000144080810904004140021048000c1100030242004050080b0002025000409200082282040508)]),
  (36709758339978, [(5,0x41c0004049000090420012500100508)]),
  (109614561537422, [(10,0x406100011810001502080112004044100410821004108040b000202281000508)]),
  (8846202480144, [(12,0x20060208012800084900021204010450040109004041408010240804050002b000082280020502)]),
  (53877170125332, [(3,0x801880000a481000508)]),
  (36407843242518, [(5,0x101c000104108004b000042280200502)]),
  (63360031920281, [(7,0x9c0000854000111081002c010008a04001422000502)]),
  (91134109486490, [(3,0x411400012280008508)]),
  (76698226491684, [(3,0x32402002280020508)]),
  (49669581353015, [(3,0x818801002500002508)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 18 [(16,10,0xc1100c0b00c0b00c0303c0b02c36e86ffbfc1c),(16,4,0xf3333b3333b33bb3),(16,12,0xc3fd0f3a12ff2ff01c32f4694614253df31f5db5d73a9307),(16,12,0x50050363a12ff2ff01832fe17d3f4253df31fedbed73a9),(16,5,0x1d4632cc6318ca328c69),(16,10,0x4010040500436ea41100c0300c030140300c03),(16,2,0x775d555d),(16,6,0xc50c50c31c51760413430c1),(16,5,0xb8c6518c6338c6518c63),(16,11,0x84ac7ddfba960e041d0aff5ff1a630c257bec7c03803),(16,6,0x14b245449145245145245176),(16,13,0x1d4b0fe19e32f0078024012005008802400a005005802c00a005),(16,13,0x2308cbc0084251ef8c7c65f1031ef8c7c01032f87f909463e008),(4,10,0x32fcbc02)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 530, 1072, 1216] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 530, 1072, 1216] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_530_1072_1216
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_530_1072_1282

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 17 [(43,11,0x145efeb2f8d318612bdf63f45d97c617bec7c05517baecbe30c2563e031d4b0765f1a5efb1f78eea58380ebf6cbe34c2563eefdd4b07020e857faff)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 530, 1072, 1282] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 530, 1072, 1282] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_530_1072_1282
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_530_1072_1284

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 17 [(28,12,0xd4f00032fe17d3f4253df31fd4f32fd3f3df31f00ad4fa9732fd3f42531f00c3a9c3fd13d0f3a12ff2ff)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 530, 1072, 1284] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 530, 1072, 1284] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_530_1072_1284
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_530_1072_1288

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 15 [(35,12,0xd4f0004694614253df31fd4f4613df31f008d4fa9746142531f00a3a94693df31f3c73a900aa8f46942531f3bf3a900c3a12ff2ff)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 530, 1072, 1288] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 530, 1072, 1288] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_530_1072_1288
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_530_1072_1344

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  (64668396436866, [(11,0x20140400848800212040204440081102080424020108220041200030140802c000408c0)]),
  (67096836934547, [(17,0x21c00010610004181008050200214020014a000212204004420081104004440800909000442080030480084052000b0000123010008a0)]),
  (23893620167831, [(11,0x1001808100520200140400248104010c000841400210420024090020b0040023000028a0)]),
  (20779324214682, [(4,0x10048220011202002c000048a0)]),
  (49599223633312, [(5,0x412080044110100b0000823000088a0)]),
  (99903154041535, [(4,0x10049000111100012c001008a0)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 15 [(48,11,0x120140280106cf7d8fbc7752c1c0732f00600c0180500a00c0280300602c0180700a01c0580300600c028030060140180900a0140183684ac7dd4b07018e857faff),(42,13,0x32f2348cbc00832f00110947be31f8878cbe1fe42518f8028752307197800e1880038620014006001001c3121880010048006188001001800c0030c4000800400a001)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 530, 1072, 1344] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 530, 1072, 1344] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_530_1072_1344
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_530_1072_2208

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 9 [(11,13,0x433d51e32f5478cbc00842518f8efc752307)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 530, 1072, 2208] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 530, 1072, 2208] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_530_1072_2208
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_530_1072_2240

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 8 [(9,13,0x10d31978cbc0043df18f8f1c752307)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 530, 1072, 2240] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 530, 1072, 2240] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_530_1072_2240
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_530_1072_2336

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 6 [(6,13,0x221ea97197c3fc84a31f)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 530, 1072, 2336] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 530, 1072, 2336] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_530_1072_2336
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_530_1072_2368

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 5 [(6,10,0x32fcbc02f7f1f)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 530, 1072, 2368] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 530, 1072, 2368] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_530_1072_2368
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_530_1072_2688

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 3 [(3,11,0x11840032f)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 530, 1072, 2688] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 530, 1072, 2688] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_530_1072_2688
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_530_1072_2816

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 3 [(3,11,0x11a40032f)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 530, 1072, 2816] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 530, 1072, 2816] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_530_1072_2816
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_530_1072_3136

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 530, 1072, 3136] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 530, 1072, 3136] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_530_1072_3136
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_530_1072_3200

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 530, 1072, 3200] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 530, 1072, 3200] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_530_1072_3200
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_530_1072_3328

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 530, 1072, 3328] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 530, 1072, 3328] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_530_1072_3328
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_530_1090_1168

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 20 [(62,12,0x5bd3ef32f4694614253df31f3ef32f4613df31f00a3d73a9c3f5733ef32f4693df31f3c73a93070123cf2ff2ff2ff32f4694614253df31f57b3a9c3f5733cf2ff2ff2ff01c3ef4694614253df31f57b3d73a95733cf2ff2ff2ff01c2bd)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 530, 1090, 1168] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 530, 1090, 1168] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_530_1090_1168
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_530_1090_1184

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 20 [(50,12,0x5bb36132f36132f0044654253df31f57b3d73a9c3f5733a12ff2ff2ff32f4694614253df31f57b3d73075733a12ff2ff2ff01c3614694614253df31f57b3d73a95733a12ff2ff2ff01c2bb)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 530, 1090, 1184] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 530, 1090, 1184] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_530_1090_1184
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_530_1090_1284

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 19 [(36,12,0x2bd2bd2bd32f2bd2bd2bd2bd31f2bd2bdc3fc3f2bd36132f2bd2bd31f3c7c3f30701236132f2bd2bd31f3bf3a9307010c3f2ff2ff2ff)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 530, 1090, 1284] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 530, 1090, 1284] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_530_1090_1284
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_530_1090_1288

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 17 [(17,12,0xd4f3ef3614694614253df31f57b3d73a95733cf3a12ff2ff2ff)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 530, 1090, 1288] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 530, 1090, 1288] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_530_1090_1288
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_530_1090_1296

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 17 [(24,11,0xb6afbd97c698c3095efb1faf6f5d83bef65f1a5efb1f78ec1c073cf742bfd7faff)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 530, 1090, 1296] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 530, 1090, 1296] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_530_1090_1296
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_530_1090_1312

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 17 [(17,11,0x5b36c2cbe36c6584af7d8fd7b752c1eb9bcf742bfd7faff)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 530, 1090, 1312] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 530, 1090, 1312] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_530_1090_1312
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_530_1090_2208

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 9 [(9,10,0x3cfd872ff3fcfc7fbfea707)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 530, 1090, 2208] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 530, 1090, 2208] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_530_1090_2208
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_530_1090_2240

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 10 [(10,11,0x2b9bef6c2cbe36bdf63ef1dd4b07)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 530, 1090, 2240] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 530, 1090, 2240] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_530_1090_2240
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_530_1090_2336

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 6 [(6,10,0xf5f61cbfd7f5f1f)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 530, 1090, 2336] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 530, 1090, 2336] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_530_1090_2336
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_530_1090_2368

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 7 [(7,11,0x15edf7b6165f195efb1f)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 530, 1090, 2368] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 530, 1090, 2368] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_530_1090_2368
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_530_1090_3200

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 530, 1090, 3200] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 530, 1090, 3200] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_530_1090_3200
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_530_1090_3328

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 530, 1090, 3328] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 530, 1090, 3328] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_530_1090_3328
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_530_1092_1168

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  (71063668167556, [(21,0x81a00004610008182010060420014020404c01001280004488020112004044400090c000242800050821004140801048080409004101400825004008c04002281000508)]),
  (58001472203526, [(21,0x3a000106400401810100602200140800850080412400204882001208200450000511080044202010c00024208801050200412000904204040910010142402280008520)]),
  (11013207593612, [(9,0x99000086200021808080490000910402041400049408002300040508)]),
  (26616349966477, [(21,0x1201c000026801001880004610008142008050084013000804a000092400024880009204200444040110410044080050c0040428200108208041082009200202300004508)]),
  (20485924599951, [(13,0x3810000e0210014200404a000052400404810081104002410880103000224801008c01002280020508)]),
  (82473470175509, [(9,0x21c000204821001140002414200101402024800028c00102280008508)]),
  (80952217964697, [(12,0x270000814200014a010012040084410081030020409040094010024810008a08001481000508)]),
  (88089017664416, [(9,0x10019002006101001300080440800904201025000408a00401480008508)]),
  (49212541442340, [(3,0x3048000a481000508)]),
  (57250866674471, [(3,0x4012084002500002508)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 20 [(16,10,0x240f004010040102409004010daffbfeff072fd),(16,4,0x1f119911991b9b11),(16,6,0x1cb0411470411411c9041d8b),(16,10,0x2c36ea40700405004090140700401004050040b),(16,5,0x39d6759ce739ceb89d2d),(16,6,0x4f3410761c71c72491c71c7),(16,5,0x684212866d084af08421),(16,11,0x5febfd7f81c7df1a630c257bec7c0680100a00400805),(16,6,0xcd0c30cd3c30c30c33430f6),(16,12,0xe7b3a9c3fe7300d00300300f00300300300300f00d003003),(16,11,0x8d30958fbbf752c1c082ff5febfd97c698c3095efb1f),(16,12,0x31f0083a9c3fe733ef32f4693df31f3c73a9307012ebb32f),(16,11,0x7decbe34c6184af7d8fbef65f185efb1f014cbe30c25),(1,0,0x0)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 530, 1092, 1168] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 530, 1092, 1168] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_530_1092_1168
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_530_1092_1184

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  (35879296078724, [(19,0x81a00004610040181080050220014020404c01001280004488100120804044400090c01004240005082100414080104808040910009200009440200508)]),
  (66816909355782, [(10,0x10062004018080104900005108001441000904202040c10010140102480800510)]),
  (81366844424844, [(11,0x2188000860210014100804900201204002441100103002040508009200011440040508)]),
  (106309472323853, [(6,0x400700040110208041082009204001440008508)]),
  (28990166286742, [(4,0x4070000811400082480800510)]),
  (38735793661079, [(3,0x91400042480400508)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 20 [(64,12,0x9003003007001001001001001003003001003036c3fe733a12ff2ff2ff01c3614694614253df31fe7b00700100500100100500500100100100500100100500b0010050070010010010010010070050010050363a9e733a12ff2ff2ff01c2fb),(48,13,0x75d8d8465e36119780108c2361197801884a3df18fb9ec6c232f87f909463e00a1d4b0fdce63a117f8bfc5fe32f234918484a3df18fb9ec012001001800400200300080040020010018004002005)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 530, 1092, 1184] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 530, 1092, 1184] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_530_1092_1184
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_530_1092_1282

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 19 [(42,11,0x17eafd5facbd7eafd5fabf58fafd5fabf597afd5fac7c063a9a2ebf57eb2f5fabf58fbc7752c1c0936165ebf57eb1f77eea583810742bfd7faff)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 530, 1092, 1282] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 530, 1092, 1282] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_530_1092_1282
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_530_1092_1288

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 17 [(41,12,0xd4f3ef3614694614253df31fd4f3ef3614613df31f00cd4f36146142531f00a3a93ef3614693df31f3c73a900e36146942531f3bf3a900c3a12ff2ff2ff)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 530, 1092, 1288] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 530, 1092, 1288] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_530_1092_1288
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_530_1092_1296

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 17 [(41,12,0xd4f3ef32f4694614253df31fd4f3ef32f4613df31f00cd4f32f46142531f00ac3f3ef32f4693df31f3c730700e32f46942531f3bf30700c3a12ff2ff2ff)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 530, 1092, 1296] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 530, 1092, 1296] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_530_1092_1296
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_530_1092_1312

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 17 [(30,13,0x1d6636119791a46c232f0030d8465e0042128f7c63ee7b1d4b0fdce6361197c2fc84a31f1df8ea460e0101d08bfc5fe2ff)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 530, 1092, 1312] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 530, 1092, 1312] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_530_1092_1312
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_530_1092_2208

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 9 [(11,12,0xebb36132f36132f00442531f3bf3a9307)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 530, 1092, 2208] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 530, 1092, 2208] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_530_1092_2208
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_530_1092_2240

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 10 [(10,12,0xe733ef36132fe733df31f3c7c3f307)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 530, 1092, 2240] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 530, 1092, 2240] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_530_1092_2240
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_530_1092_2336

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 6 [(8,12,0xeb336132f36132f00442531f)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 530, 1092, 2336] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 530, 1092, 2336] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_530_1092_2336
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_530_1092_2368

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 7 [(7,12,0xe7b3ef36132fe7b3df31f)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 530, 1092, 2368] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 530, 1092, 2368] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_530_1092_2368
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_530_1092_2688

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 4 [(4,11,0x8c2fbdb0b2f)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 530, 1092, 2688] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 530, 1092, 2688] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_530_1092_2688
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_530_1092_2816

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 4 [(4,11,0x8d2fbdb0b2f)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 530, 1092, 2816] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 530, 1092, 2816] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_530_1092_2816
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_530_1092_3200

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 530, 1092, 3200] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 530, 1092, 3200] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_530_1092_3200
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_530_1092_3328

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 530, 1092, 3328] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 530, 1092, 3328] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_530_1092_3328
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_530_1096_1168

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  (74361800397700, [(24,0x207000081a00004610020182010060400414040404c01001280004488100120808044801011100024280005082100414000504210040c0201024010405002094040024804008c05002280010502)]),
  (106330808752269, [(28,0x4007000009a004006200201840080604020180802050804013000804a0000924004048800092042004440401108100441040110200443001010a0080414020104400441082010148002500a0092002023000108a00801480002502)]),
  (89653864707600, [(8,0x805010841140100420880102400124800408c00009480020502)]),
  (39674855693074, [(4,0x10050080412080022300100520)]),
  (101811538113046, [(10,0x40064000818200405010041402200482008114020023000108a00081480200502)]),
  (29446787052568, [(3,0x2010c00102280002502)]),
  (48931272172190, [(8,0x25011001402040482080108280040c0800940000a280200520)]),
  (45472161767839, [(4,0x44300021024000a282000520)]),
  (89731398061472, [(6,0x2006080009030000c0900409400082300400520)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 18 [(16,10,0x40100c0302c010040300401004010daffbfc1c),(16,6,0xd810490410c30410430410c9),(16,3,0x25d25b25b249),(16,10,0x4010dba9c1c01004090040300c030040100403),(16,3,0x2c974b6c92c9),(16,6,0x43041041d810430410c3041),(16,2,0xf575d7f5),(16,12,0xd13d0f2ff2ff01c3ef4694614253df31f001001003001001),(16,12,0xf0030362ff2ff0183ef4694614253df31fedbed73a9c3f),(16,4,0x3339393333fd333d),(16,6,0xc30d1143d830c90c30c9243),(16,3,0x77b6df75b6dd),(16,12,0x300d00300300300d0110030363a9c3f003003009009003),(16,5,0x88c6d68c631b46318c63),(16,11,0x84ac7ddfba960e0397faff8d318612bdf63e00c01803),(16,13,0x2128c7c00c3a961fc34c7de4691ef8c7c78e3a9183804219e469),(13,11,0x7df1a630c257bec7df7c617bec7c04461)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 530, 1096, 1168] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 530, 1096, 1168] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_530_1096_1168
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_530_1096_1184

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  (90460069084417, [(19,0x101c00008640010182080050400094040014a0080124000448800052082004500021120000c422001090010420880105000440920010140042301000502)]),
  (55700580089218, [(21,0x401c000806802001880800610200180808050100213000084820021204080450008110402044088010c008042088010500404110801042000c0c00030142002481000510)]),
  (39177428308868, [(23,0x81c000206800201820100604200140480050081013004004a000112204004820101120040444040109000142084010500014108401030080409002094040024804008c00009440010502)]),
  (3976212979975, [(11,0x40140408048808011020014240021082008410820103000840900030140102c008008c0)]),
  (84895861408008, [(12,0x2006201001240200481080111000244200211020104140002b0002025000029204002301000510)]),
  (81381952297612, [(9,0x99000804900009104020424008104402040500108c00011440004502)]),
  (777692504205, [(11,0x201808080504200140200248104011040804110010b0080025000808c04001440800502)]),
  (38161874983438, [(3,0x32080102c020008c0)]),
  (1692934495760, [(3,0x8011400102300008510)]),
  (23745948815894, [(4,0x40060408008c02001440200502)]),
  (36955242577312, [(4,0x4043000210140102500200510)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 18 [(16,10,0x140102c010040102c050140100436e86ffbfc1c),(16,5,0x94219b421284210b421),(16,12,0xc3fd133a12ff2ff01c3614694614253df31f5db5d73a9307),(16,12,0x500b0363a12ff2ff018361e17d3f4253df31fedbed73a9),(16,5,0x2aca54c4a95a5654aca5),(16,10,0xc0300c0500c36c1c050140b014130340501405),(16,4,0x3535953339333533),(16,6,0x5451453451455760c30c3143),(16,4,0x955d5555955959d9),(16,11,0x7bec7de3ba960e041d0aff5ff1a630c257bec7c02805),(16,13,0x4c312188009004803400e007003802401a007003801c00e036),(16,13,0x1d4b0fe1a6361862431218800d862003400e00d862431000e00f),(16,13,0x2308d840084251ef8c7c6c31031ef8c7c01036187f909463e008),(4,10,0x361d8402)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 530, 1096, 1184] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 530, 1096, 1184] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_530_1096_1184
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_530_1096_1282

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 17 [(43,11,0x145df7b618d318612bdf63f45df7b618c2f7d8f80ca2ed8630c2563e029d4b077ded8634bdf63ef1dd4b07020d8634c2563eefdd4b0701ce857faff)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 530, 1096, 1282] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 530, 1096, 1282] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_530_1096_1282
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_530_1096_1284

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 17 [(17,12,0xd4f3ef361e17d3f4253df31fedbed7c3fc3fd13d0fc3f2ff2ff)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 530, 1096, 1284] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 530, 1096, 1284] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_530_1096_1284
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_530_1096_1296

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 15 [(35,12,0xd4f3ef4694614253df31fd4f3ef4613df31f00ad4f46142531f0083073ef4693df31f3c730700c46942531f3bf30700a3a12ff2ff)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 530, 1096, 1296] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 530, 1096, 1296] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_530_1096_1296
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_530_1096_1312

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  (111284140474632, [(14,0x2070001018200205200801204200444000910800844080030a0010414000504204040c0101024000ac010008c0)]),
  (18370015269005, [(10,0x8060202014100105010201280002490010122008044100050900042c000888c0)]),
  (47530678953111, [(7,0x9810000c50000908280041100090140082c010008c0)]),
  (68059398225306, [(4,0x8050080052082002c001008c0)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 15 [(16,13,0x1ef8c7c7523070060d8617e42518f8efc7523070070e845fe2ff),(16,6,0x450410c1043141141041176),(16,10,0x2ba9c1f6100401014030040300c0700c0300c07),(15,13,0x6c24691b080106c20022128f7c63f1131b0c40c7be31f)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 530, 1096, 1312] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 530, 1096, 1312] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_530_1096_1312
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_530_1096_2208

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 8 [(9,13,0x10cf1b08d8400442518f8efc752307)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 530, 1096, 2208] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 530, 1096, 2208] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_530_1096_2208
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_530_1096_2240

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 9 [(11,13,0x434c7de3611f78d840083df18f8f1d87e307)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 530, 1096, 2240] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 530, 1096, 2240] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_530_1096_2240
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_530_1096_2336

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 5 [(6,11,0x3616c200a12b1f)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 530, 1096, 2336] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 530, 1096, 2336] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_530_1096_2336
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_530_1096_2368

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 6 [(6,13,0x22263ef1b0c40c7be31f)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 530, 1096, 2368] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 530, 1096, 2368] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_530_1096_2368
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_530_1096_2688

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 3 [(3,11,0x1185f7b61)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 530, 1096, 2688] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 530, 1096, 2688] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_530_1096_2688
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_530_1096_2816

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 3 [(3,11,0x11a5f7b61)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 530, 1096, 2816] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 530, 1096, 2816] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_530_1096_2816
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_530_1096_3200

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 530, 1096, 3200] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 530, 1096, 3200] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_530_1096_3200
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_530_1096_3328

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 530, 1096, 3328] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 530, 1096, 3328] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_530_1096_3328
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_530_1104_1184

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  (64534649443204, [(22,0x206400081880080608040181080050220014048005008101300004488100120808044801011101004240005082200412000504210040c004102400825004008c00a01420010502)]),
  (85101154745098, [(11,0x41c0000468000098080024a00101240002441002110204043001010440012500080508)]),
  (81923042677388, [(19,0x21c00020680002184020050100412800804902001220080482020120400244100030c0020424008104440040c008101420024820008c00011420004502)]),
  (777826517133, [(12,0x40062002014021004c008011101004420401102800420820104208024800808c00101420800502)]),
  (38146842954254, [(5,0x11810000c8102009400012301000508)]),
  (6647179224592, [(4,0x20060200411400082300020502)]),
  (13377231568023, [(10,0x260400098080024500009024002405000894000424801008c01001420080502)]),
  (11167455154329, [(3,0x110481002481000508)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 18 [(16,10,0x4070140500401014010040101436e86ffbfc1c),(16,4,0x5511db11155115b1),(16,12,0xc3fd133a12ff2ff01c32f4694614253df31f5db5d73a9307),(16,12,0x10050363a12ff2ff01832fe17d3f4253df31fedbed73a9),(16,4,0x55115d1157511511),(16,10,0x14070140d01436ea40501401004090340100401),(16,4,0x57755555d757557f),(16,6,0xc10410c10413761451c534d),(16,4,0x1113111331191133),(16,11,0x7bec7de3ba960e041d0aff5ff1a630c257bec7c01803),(16,13,0x18f8cbe2063df18f802065f0ff2128c7c0103a961fc34c65f0c3),(9,11,0x65ecbc0146165e01212bdf)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 530, 1104, 1184] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 530, 1104, 1184] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_530_1104_1184
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_530_1104_1282

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 17 [(43,11,0x145df7b2f8d318612bdf63f45df7b2f8c2f7d8f80ca2ecbe30c2563e029d4b077decbe34bdf63ef1dd4b07020cbe34c2563eefdd4b0701ce857faff)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 530, 1104, 1282] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 530, 1104, 1282] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_530_1104_1282
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_530_1104_1284

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 17 [(28,12,0xd4f3ef32fe17d3f4253df31fd4f3ef32fd3f3df31f00cd4f32fd3f42531f00a3a9c3fd13d0f3a12ff2ff)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 530, 1104, 1284] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 530, 1104, 1284] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_530_1104_1284
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_530_1104_1288

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 15 [(35,12,0xd4f3ef4694614253df31fd4f3ef4613df31f00ad4f46142531f0083a93ef4693df31f3c73a900c46942531f3bf3a900a3a12ff2ff)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 530, 1104, 1288] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 530, 1104, 1288] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_530_1104_1288
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_530_1104_1312

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  (47436590001669, [(15,0x114082005010201402004482000320420044400051022004240801082008412080103020040908010140202c010008c0)]),
  (71077876379789, [(4,0x248802010420042c000808c0)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 15 [(63,13,0x65e469197801065e0022128f7c63f113197c40c7be31f0050ea460e32f86243121890c486200040020018624310006001000c3100030c48620006188001000800618800300080040020361ef8c7c7523070060cbe17e42518f8efc7523070070e845fe2ff)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 530, 1104, 1312] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 530, 1104, 1312] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_530_1104_1312
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_530_1104_2208

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 8 [(9,13,0x10cf1978cbc00442518f8efc752307)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 530, 1104, 2208] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 530, 1104, 2208] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_530_1104_2208
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_530_1104_2240

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 9 [(11,13,0x434c7de32f1f78cbc0083df18f8f1c752307)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 530, 1104, 2240] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 530, 1104, 2240] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_530_1104_2240
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_530_1104_2336

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 5 [(6,11,0x32f65e00a12b1f)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 530, 1104, 2336] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 530, 1104, 2336] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_530_1104_2336
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_530_1104_2368

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 6 [(6,13,0x22263ef197c40c7be31f)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 530, 1104, 2368] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 530, 1104, 2368] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_530_1104_2368
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_530_1104_2688

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 3 [(3,11,0x1185f7b2f)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 530, 1104, 2688] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 530, 1104, 2688] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_530_1104_2688
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_530_1104_2816

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 3 [(3,11,0x11a5f7b2f)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 530, 1104, 2816] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 530, 1104, 2816] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_530_1104_2816
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_530_1104_3200

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 530, 1104, 3200] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 530, 1104, 3200] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_530_1104_3200
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_530_1104_3328

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 530, 1104, 3328] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 530, 1104, 3328] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_530_1104_3328
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_530_1168_1282

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 17 [(43,11,0x17f5f7b2f8d318612bdf63efbd97c617bec7c055d765f18612b1f014ea583bef65f1a5efb1f78eea583810bf6cbe34c2563eefdd4b07020bfd7faff)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 530, 1168, 1282] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 530, 1168, 1282] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_530_1168_1282
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_530_1168_1284

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 17 [(17,12,0x3ef32f4694614253df31fedbed73a9c3fd13d0f2ff2ff2ff)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 530, 1168, 1284] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 530, 1168, 1284] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_530_1168_1284
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_530_1168_1288

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 15 [(35,12,0x3ef4694614253df31f3ef4613df31f008a9746142531f0083a93ef4693df31f3c73a900ca8f46942531f3bf3a900c2ff2ff2ff)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 530, 1168, 1288] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 530, 1168, 1288] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_530_1168_1288
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_530_1168_1312

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 15 [(33,12,0x32f4694614253df31f32f4613df31f0083a9c3f32f4693df31f3a930700ca8f32f46942531f3bf3a93070102ff2ff2ff)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 530, 1168, 1312] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 530, 1168, 1312] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_530_1168_1312
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_530_1168_1344

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 15 [(33,12,0x3ef32f4694614253df31f32f46142531f0083a9c3f3ef32f4693df31f3c73a930701032f46942531f3a930700c2ff2ff2ff)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 530, 1168, 1344] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 530, 1168, 1344] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_530_1168_1344
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_530_1168_2208

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 9 [(9,13,0x10cf5478cbc8d242518f8efc752307)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 530, 1168, 2208] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 530, 1168, 2208] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_530_1168_2208
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_530_1168_2240

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 9 [(9,13,0x10d31f78cbc8d23df18f8f1c752307)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 530, 1168, 2240] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 530, 1168, 2240] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_530_1168_2240
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_530_1168_2336

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 5 [(5,12,0xa9732f46142531f)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 530, 1168, 2336] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 530, 1168, 2336] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_530_1168_2336
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_530_1168_2368

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 5 [(5,11,0x3ef65f185efb1f)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 530, 1168, 2368] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 530, 1168, 2368] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_530_1168_2368
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_530_1168_3136

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 530, 1168, 3136] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 530, 1168, 3136] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_530_1168_3136
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_530_1168_3328

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 530, 1168, 3328] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 530, 1168, 3328] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_530_1168_3328
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_530_1184_1282

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 17 [(25,11,0x5fb6c2cbe34c6184af7d8fddbbaeea583b6165f1a5efb1f78eea583810742bfd7faff)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 530, 1184, 1282] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 530, 1184, 1282] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_530_1184_1282
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_530_1184_1284

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 17 [(17,12,0xefb36132fe17d3f4253df31fedbed73a9c3fd133a12ff2ff2ff)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 530, 1184, 1284] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 530, 1184, 1284] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_530_1184_1284
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_530_1184_1288

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 15 [(30,12,0x3614694614253df31f3614613df31f008a9736146142531f00a3a93614693df31f3c73a900c3a12ff2ff2ff)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 530, 1184, 1288] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 530, 1184, 1288] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_530_1184_1288
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_530_1184_1296

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 15 [(30,12,0x32f4694614253df31f32f4613df31f008a9732f46142531f00a30732f4693df31f3c730700c3a12ff2ff2ff)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 530, 1184, 1296] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 530, 1184, 1296] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_530_1184_1296
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_530_1184_1344

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 15 [(32,13,0x1b08cbc6c232f0020d8465e0042128f7c63e361197c3fc84a31f0050ea587e361197c30c7be31f1e38ea460e0101d08bfc5fe2ff)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 530, 1184, 1344] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 530, 1184, 1344] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_530_1184_1344
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_530_1184_2240

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 9 [(9,13,0x10d31b08cbe1863df18f8f1c752307)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 530, 1184, 2240] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 530, 1184, 2240] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_530_1184_2240
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_530_1184_2336

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 6 [(6,13,0x152e361197c3fc84a31f)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 530, 1184, 2336] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 530, 1184, 2336] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_530_1184_2336
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_530_1184_2368

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 5 [(5,13,0x361197c40c7be31f)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 530, 1184, 2368] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 530, 1184, 2368] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_530_1184_2368
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_530_1184_2688

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 4 [(4,12,0x461b2536132f)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 530, 1184, 2688] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 530, 1184, 2688] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_530_1184_2688
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_530_1184_2816

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 3 [(3,12,0xb2d36132f)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 530, 1184, 2816] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 530, 1184, 2816] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_530_1184_2816
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_530_1184_3136

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 530, 1184, 3136] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 530, 1184, 3136] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_530_1184_3136
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_530_1184_3328

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 530, 1184, 3328] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 530, 1184, 3328] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_530_1184_3328
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_530_1216_1282

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 17 [(25,11,0x3ef6c2cbe34c6184af7d8fddbbaeea583b6165f1a612b1f77eea583810742bfd7faff)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 530, 1216, 1282] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 530, 1216, 1282] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_530_1216_1282
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_530_1216_1284

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 17 [(17,12,0x3ef36132fe17d3f4253df31fedbed7c3fc3fd0fc3f2ff2ff2ff)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 530, 1216, 1284] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 530, 1216, 1284] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_530_1216_1284
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_530_1216_1288

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 15 [(30,11,0x1f7b618d318612bdf63efbdb0c617bec7c053618c30958f808752d8634c2563eefdd480c742bfd7faff)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 530, 1216, 1288] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 530, 1216, 1288] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_530_1216_1288
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_530_1216_1296

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 15 [(30,11,0x1f7b2f8d318612bdf63efbd97c617bec7c0532f8c30958f80860ecbe34c2563eefd8380c742bfd7faff)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 530, 1216, 1296] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 530, 1216, 1296] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_530_1216_1296
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_530_1216_1312

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 15 [(32,13,0x1b08cbc6c232f0020d8465e0042128f7c63e361197c40c7be31f0050ea460e361197c2fc84a31f1df8ea460e0101d08bfc5fe2ff)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 530, 1216, 1312] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 530, 1216, 1312] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_530_1216_1312
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_530_1216_2208

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 9 [(9,13,0x10cf1b08cbe17e42518f8efc752307)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 530, 1216, 2208] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 530, 1216, 2208] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_530_1216_2208
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_530_1216_2336

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 5 [(5,13,0x361197c3fc84a31f)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 530, 1216, 2336] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 530, 1216, 2336] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_530_1216_2336
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_530_1216_2368

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 6 [(6,13,0x7de361197c40c7be31f)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 530, 1216, 2368] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 530, 1216, 2368] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_530_1216_2368
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_530_1216_2688

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 4 [(4,11,0x8c2fbdb0b2f)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 530, 1216, 2688] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 530, 1216, 2688] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_530_1216_2688
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_530_1216_2816

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 3 [(3,10,0x3efd872f)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 530, 1216, 2816] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 530, 1216, 2816] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_530_1216_2816
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_530_1216_3328

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 530, 1216, 3328] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 530, 1216, 3328] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_530_1216_3328
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_530_1282_2208

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 9 [(9,11,0x5fb6c2cbe34c2563eefdd4b07)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 530, 1282, 2208] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 530, 1282, 2208] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_530_1282_2208
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_530_1282_2240

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 9 [(9,11,0x3ef6c2cbe34bdf63ef1dd4b07)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 530, 1282, 2240] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 530, 1282, 2240] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_530_1282_2240
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_530_1282_2336

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 7 [(7,11,0x145eebb6165f18612b1f)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 530, 1282, 2336] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 530, 1282, 2336] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_530_1282_2336
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_530_1282_2368

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 7 [(7,11,0x145df7b6165f185efb1f)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 530, 1282, 2368] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 530, 1282, 2368] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_530_1282_2368
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_530_1282_3136

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 530, 1282, 3136] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 530, 1282, 3136] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_530_1282_3136
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_530_1284_2208

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 9 [(9,12,0xa8f36132fd0f42531f3bf3a9307)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 530, 1284, 2208] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 530, 1284, 2208] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_530_1284_2208
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_530_1284_2240

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 9 [(9,12,0x3ef36132fd133df31f3c7c3f307)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 530, 1284, 2240] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 530, 1284, 2240] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_530_1284_2240
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_530_1284_2336

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 7 [(7,12,0xd4fa9736132fd3f42531f)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 530, 1284, 2336] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 530, 1284, 2336] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_530_1284_2336
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_530_1284_2368

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 7 [(7,12,0xd4f3ef36132fd3f3df31f)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 530, 1284, 2368] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 530, 1284, 2368] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_530_1284_2368
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_530_1284_3136

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 530, 1284, 3136] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 530, 1284, 3136] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_530_1284_3136
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_530_1288_2208

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 7 [(7,12,0xa8f36146942531f3bf3a9)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 530, 1288, 2208] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 530, 1288, 2208] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_530_1288_2208
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_530_1288_2240

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 7 [(7,11,0xfbdb0c697bec7de3ba9)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 530, 1288, 2240] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 530, 1288, 2240] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_530_1288_2240
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_530_1288_2336

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 6 [(6,12,0xd4fa9736146142531f)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 530, 1288, 2336] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 530, 1288, 2336] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_530_1288_2336
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_530_1288_2368

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 6 [(6,12,0xd4f3ef3614613df31f)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 530, 1288, 2368] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 530, 1288, 2368] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_530_1288_2368
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_530_1288_3136

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 530, 1288, 3136] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 530, 1288, 3136] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_530_1288_3136
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_530_1296_2208

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 7 [(7,12,0xa8f32f46942531f3bf307)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 530, 1296, 2208] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 530, 1296, 2208] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_530_1296_2208
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_530_1296_2240

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 7 [(7,11,0xfbd97c697bec7de3b07)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 530, 1296, 2240] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 530, 1296, 2240] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_530_1296_2240
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_530_1296_2336

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 6 [(6,12,0xd4fa9732f46142531f)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 530, 1296, 2336] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 530, 1296, 2336] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_530_1296_2336
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_530_1296_2368

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 6 [(6,12,0xd4f3ef32f4613df31f)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 530, 1296, 2368] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 530, 1296, 2368] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_530_1296_2368
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_530_1296_3136

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 530, 1296, 3136] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 530, 1296, 3136] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_530_1296_3136
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_530_1312_2208

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 9 [(9,13,0xa8f1b08cbe17e42518f8efc752307)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 530, 1312, 2208] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 530, 1312, 2208] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_530_1312_2208
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_530_1312_2240

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 7 [(7,13,0xd8465f0c31ef8c7c752307)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 530, 1312, 2240] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 530, 1312, 2240] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_530_1312_2240
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_530_1312_2368

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 6 [(6,13,0x2226361197c40c7be31f)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 530, 1312, 2368] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 530, 1312, 2368] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_530_1312_2368
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_530_1312_2688

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 3 [(3,12,0xb2536132f)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 530, 1312, 2688] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 530, 1312, 2688] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_530_1312_2688
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_530_1312_2816

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 4 [(4,12,0x469b2d36132f)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 530, 1312, 2816] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 530, 1312, 2816] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_530_1312_2816
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_530_1312_3136

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 530, 1312, 3136] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 530, 1312, 3136] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_530_1312_3136
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_530_1312_3200

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 530, 1312, 3200] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 530, 1312, 3200] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_530_1312_3200
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_530_1344_2208

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 7 [(7,13,0xd8465f0bf2128c7c752307)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 530, 1344, 2208] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 530, 1344, 2208] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_530_1344_2208
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_530_1344_2240

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 9 [(9,13,0x3ef1b08cbe1863df18f8f1c752307)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 530, 1344, 2240] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 530, 1344, 2240] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_530_1344_2240
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_530_1344_2336

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 6 [(6,13,0x221e361197c3fc84a31f)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 530, 1344, 2336] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 530, 1344, 2336] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_530_1344_2336
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_530_1344_2688

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 3 [(3,10,0x3efd872f)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 530, 1344, 2688] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 530, 1344, 2688] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_530_1344_2688
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_530_1344_2816

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 4 [(4,11,0x8d2fbdb0b2f)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 530, 1344, 2816] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 530, 1344, 2816] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_530_1344_2816
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_530_1344_3200

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 530, 1344, 3200] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 530, 1344, 3200] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_530_1344_3200
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_530_2208_2816

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 3 [(3,12,0xa8f36132f)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 530, 2208, 2816] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 530, 2208, 2816] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_530_2208_2816
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_530_2208_3328

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 530, 2208, 3328] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 530, 2208, 3328] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_530_2208_3328
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_530_2240_2816

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 3 [(3,10,0x3efd872f)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 530, 2240, 2816] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 530, 2240, 2816] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_530_2240_2816
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_530_2240_3328

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 530, 2240, 3328] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 530, 2240, 3328] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_530_2240_3328
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_530_2336_2688

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 3 [(3,12,0xa9736132f)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 530, 2336, 2688] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 530, 2336, 2688] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_530_2336_2688
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_530_2336_3200

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 530, 2336, 3200] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 530, 2336, 3200] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_530_2336_3200
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_530_2368_3200

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 530, 2368, 3200] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 530, 2368, 3200] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_530_2368_3200
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_548_642_2208

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 11 [(17,10,0x1ffb7c00b7dff37dffb7f2f019ff37cdf01bbfefdff)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 548, 642, 2208] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 548, 642, 2208] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_548_642_2208
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_548_642_2240

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 10 [(13,11,0x1ff5be003cf9ff3fe37c6f8061bef1ee29ff)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 548, 642, 2240] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 548, 642, 2240] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_548_642_2240
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_548_642_2368

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 6 [(6,9,0x3fedf0037dbedf)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 548, 642, 2368] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 548, 642, 2368] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_548_642_2368
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_548_656_770

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  (32615261480064, [(21,0x80188040061010018200405400081480400500820120804844801011100404420101104020420804104840041100030120803040020940000a4800028c08002280040508)]),
  (19456607818756, [(22,0x4064000118401006040201420800502200140480050088012080804480101104002428000508220041200030440014108201030100404802094020024805008a00101440200508)]),
  (4162658543109, [(24,0x26800005900002608008148020050802014100805010201402008490004120820044100810c08004281001050200412002104240040c0801012020250004092040023010008a08001440040508)]),
  (82502045928838, [(15,0x40181010060220014082004502001108200430004108240041408010440104050080940000a3008008a02001441000508)]),
  (47559038829832, [(10,0xa070002018802005100101120020250000292080023000408a04001440200508)]),
  (48233338444682, [(15,0x11a000026020041420010502002114000844208010300204052000c10001250001092002023000508a00801440100508)]),
  (80974646714763, [(7,0x20019000045100003240000c30000304240030404008a0)]),
  (35742958203532, [(10,0x2005010201240000c3000410a0000c14000304200230410009408002300040508)]),
  (3350918961421, [(7,0x201a0000249000110c00404280011042000b040010920)]),
  (11218935406865, [(6,0x4006400011404020304100092010023020008a0)]),
  (90426511801754, [(4,0x1004142004c1010024800048a0)]),
  (53035499475614, [(3,0x1010480203040002508)]),
  (63445703832992, [(4,0x205100004c100042500200920)]),
  (71853235044644, [(3,0x344010030401008c0)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 32 [(16,10,0xdaffbfeff07207b9ee781cdf37cdf37cdf03c0f),(16,3,0x34f24d3596f9),(16,6,0x1451c1d891430431c1245143),(16,4,0x9555151711151751),(16,12,0xb00b0010368a75278a78a7509009005005001007007001),(16,5,0x5bc2f0ac210bde17dc2f),(16,12,0x362ff2ff2ff01c5078a78a700b8a800100100100b0018a8),(16,4,0x353b373535333373),(16,6,0x1451c5d891430c31c52430c3),(16,4,0x9575555b97557757),(16,11,0xa00c0180300602c01836a0e0240280500a01c03805),(16,4,0x3b59333353bb3533),(16,6,0xc70c31430c30c70f6245243),(16,4,0x9595375933335337),(16,12,0x5273bf3bf3070122ff2ff2ff2e72e7507d9fd9fc8fd9f527),(16,12,0x100100100100d00101500100100d00b00b001036c8f3bf),(16,11,0xa0ef3c0580d00202c0080101a02c058130020340080b),(16,12,0xf00100f00100100f00b00b001036c8f5273c7509307010),(16,5,0xac21dad6f0bc2b08421),(16,12,0x101100b00b001036c8f3c732700c5095075073ef00b013),(16,5,0xcad730c42b08431886a1),(16,12,0xf00b00b001036c8f52700a5073d701100100100b001001),(16,4,0xbbf1f11111ff1f11),(16,12,0x507d9fd9f000c8fd9f5275073f700b00100100b001001019),(1,11,0x507)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 548, 656, 770] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 548, 656, 770] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_548_656_770
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_548_656_776

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  (92024643577089, [(24,0x8640011182080052000814400205020009404020500a001240008448002111000844088010c02004141001014002250200092000423000028a00021500200520010144040050408013028004a0)]),
  (70718266659331, [(19,0x3c000046201001820000e02002141001050200414040105008401202800450000510420044090010300014050100540040948010050420013000204a0)]),
  (100919681787397, [(26,0x26800005900002608008148020050802014100805010201402200441000510202043020010a04004140801048c0040c0801012010340008094001024810008c04002280040520800144004050404014088004a0)]),
  (26638667112711, [(22,0x87001001a0080064020018800806080401440001504040140401049010012020804480801102002428004104808040c00210120083401000940200228000452080014080104c0)]),
  (38762945807624, [(22,0xa07000201880080604020180800254008014400014901001202040448004111000143000410500014108101030020250000292080023000408a0480144004050440014084004a0)]),
  (13048967932810, [(29,0x41c00004680008181000260200415000025200041420080502004140200845008011200204440009104008440900108204041208010300204050009012800304004092002023000408a02001500100520080144000850400813000024a0)]),
  (10875299016973, [(18,0x162000118400205080009240080480801114000142802010422004050202c1008024800808c00082280040520400144001050400094080024a0)]),
  (49591227554446, [(23,0x2001900004620010184000860400054080015011001240c004502001120008444010110440043000410a004042090090440024050a00d0040030400808a000a148100051000213002004a0)]),
  (108929644387856, [(16,0x26100801808800508001120201045020010a0104420810105004040500049200102300002520020141002050200413000024a0)]),
  (20564742818065, [(25,0x1001900100608080180804050810014100405020011404400480840112080044410010a0008420808105040041100210421003400080c1040024804008c08002280200540004144040050400094080084c0)]),
  (48164603265939, [(6,0x862000418400086080800c100012300100540)]),
  (17955148900757, [(11,0x21820020490100110400241400090420203040400920040150005052080014080104c0)]),
  (32724833583638, [(3,0x8140220034000204c0)]),
  (92978124923033, [(6,0x40604000980810034000208c080014800044a0)]),
  (90175313372570, [(24,0x16800003808010540020148008050102014020044900009110010441004110200443020010a01004208401050002405010101200130401009401002480008540008148000451000814080404c0)]),
  (89458829613340, [(5,0x1001840200504100104200215000024a0)]),
  (17849919427230, [(13,0x1001a00004604100140808048088010820104120005030000b400080c10200250020052010013000044a0)]),
  (64756430676383, [(6,0x100414100104440030404008c000814100104a0)]),
  (89825126495648, [(12,0x26200801820020510100112010041100090420013400004c10010250010092000414098004a0)]),
  (107375578732833, [(7,0x2010448004108800940010230000254000414800044a0)]),
  (38544182837794, [(5,0x3420020411000894000414400204c0)]),
  (74567083338790, [(5,0x214408004140c00c100102300400520)]),
  (26614344593705, [(3,0x10014200043040080940)]),
  (89490393826218, [(5,0x81810001502000850204013008004a0)]),
  (52830616620459, [(4,0x15400041042000a5008004c0)]),
  (31485620561068, [(3,0x818108002300020540)]),
  (1733633885752, [(3,0x8014082002500008502)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 30 [(16,10,0x142502405044050d82083cdf37cdf37cdf03c0f),(16,6,0x14924916f149451249145445),(16,6,0x412c1163243045d89145251),(16,4,0x513d193151113311),(16,6,0x24b0450412c114f245045d83),(16,6,0x4bd8914124d049241041041),(16,6,0x430410c10430412c12e77c3),(16,10,0x140101436bfeffbfc0302c0100c1f0040b00c1f),(16,6,0x1410410492c10450400458c9),(16,12,0x25009005001005036e67c3f009005001001009009009001),(16,6,0x241141041049041141061045),(16,12,0x2300b00f00d00b00b00b036c8fd9f009005009001009009),(16,6,0x94b2e52cf2cd34b2cb2cb3cb),(16,12,0x500500f00500500f02500500f005036d9f00b00f00d00d),(16,6,0x3cf14f6e514f1453e13cf3c5),(16,6,0x4474d71d14474d31d11f6805),(16,6,0x2f61c74c7447bd14474c71c7),(16,5,0x8423184218ac2b9cc61),(16,6,0x3d32c12f60cb0434412c32c3),(16,5,0x5ad6108433785617ac2b),(16,6,0x1cb4473d70c31f62cb04f3c1),(16,4,0x73f3b33333733b33),(16,12,0x1007029031007001007036e67c3fe5f2ff2ff2ff003007),(16,6,0x85dc691c10410470417411dd),(16,12,0xf00b01700b00f01300b00b00b036c8fd9f00701d007001),(16,5,0x7be6b5ad6f5be6f5ad6b),(16,12,0xf00f00700700f01300700f01300700f007036d9f00b00f),(16,5,0xe1cef3be733bcf939de7),(16,10,0x1c090140504c050141302405034050daffbfeff),(16,6,0xd871453492451c51531471cd),(16,5,0x2a5ad4a4a58a4b3495a5),(16,11,0xa03402836a320240280500a0240480501201402813),(16,5,0x296654b5a9294b129669),(16,6,0x14594915d17624524d249149),(16,6,0x249147145d451c71c914915d),(16,12,0xd13d0f2ff2ff2ff01c517d9fd9f539537d9f007005007005),(16,12,0x10050362ff2ff2ff018d4fd9fd9fe39c8fd9fedbe67c3f),(16,4,0x11119b1511b15f99),(16,6,0x153245045d89141349241045),(16,4,0x911511119b1515b1),(16,6,0x452c1153245045d89141049),(16,4,0x59d9911511119b51),(16,6,0x241141045741169245045d89),(16,12,0xd9fc8fd9f009005009001009009001001005001001001001),(16,12,0xb00100502700d005001005036e5f2ff2ff2ff018d4fd9f),(16,5,0xed6109421085ab09425),(16,12,0x100100501d001005027027005001005036c3f00b005001),(16,6,0x1c51c185d041141041047045),(16,12,0xb00b00b00f00d00b01700b00f00d00b00b00b036c8fd9f),(16,12,0xd4fd9f00b00f00d00d01700b00b02b00b00f00b00d00d00b),(16,12,0x101300b00100b01301300b00100b036e5f2ff2ff2ff018),(16,6,0x2c10732c12d30530414c104b),(16,12,0x1d01300b01700b01301300b00b00b036c8fd9fe67c3f00b),(16,5,0x9d6b35ad6b9aef39ad6b),(16,13,0x61f8031a1e3cf85fb23c77e3bf1df80385fe2ff17fb53db3e00b),(16,12,0xb00b00b00b00d00b02b00b01300d00b00b00b036c8f3c7),(16,12,0xd133ef00b01301500b00b00b02b00b00b01300b00d00d00b),(16,12,0xb01d00d00b01700b01300d00b00b00b036c8f3c700ac3f),(16,6,0x2cd34b74b94d2d32cd34b2cb),(16,12,0x1d01d01d01d01d02102502502101d01d036c8f008d4f3d7),(16,6,0x86595d75d96d85d75d86575d),(9,12,0xd4fd9fd9f000c8fd9fd4f3f7)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 548, 656, 776] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 548, 656, 776] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_548_656_776
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_548_656_832

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  (9145615503875, [(22,0xf00001188040060800038082005100021410010501004140202048202012024004480021110800441080110200841410010300014050102520048142010050420013000204a0)]),
  (37048793863172, [(22,0x40640001184010060402014208005022001404800500880120808044801011040024280005082200412000304400141086010300023400200510080142001050418013001004a0)]),
  (74531402720773, [(25,0x9a000016400009820020520080142008050402014040805008041208400444080110400144080810c0800428100105020041210010302004048040d004002300040520800144204050801014108004a0)]),
  (29967482815752, [(23,0x81c0000264002018800806040081500200510008140802050100814022004820101120200444000910200143000030a001041400050420083400100c10400230110051008014200104a0)]),
  (89666469868557, [(22,0x4007000009a000016200011840020520008142008050402012080024808201120008442040110408043001010a00884122001012000b0400208c04001440010504000940a0024a0)]),
  (40723462326798, [(24,0x46802011900010620010184000460400054400025010081208200448010110480044090010c0040420900904440041081010300024050200d0040030400048c0002148001050280213000204a0)]),
  (14409668532754, [(11,0x81820000d040201202000c4400210488004048100d000042300100520800141000a4c0)]),
  (66100387447699, [(17,0x218800086080101420008448020110800844080210a0008420802104800840500090120203400800c10001230008051001013000084a0)]),
  (45439512758804, [(18,0x16082001808000d100021408004480820111000844200050a0000c1200030440104048004d00400230000c520001144000450202013000204a0)]),
  (59113112584726, [(11,0x101c002006800101408000c4200028c02001480800510200141020050200813004004a0)]),
  (22884258652313, [(5,0x980880042081010140082301000508)]),
  (97015964586654, [(21,0x11a00004610001180800254000094080025010201202008444002110800844108010a0200420810104800140c00050144004048080c10080148000250810013000044a0)]),
  (90938551312799, [(12,0x8006080003808200508080140200148084010504004111000c10100230020051080014200084c0)]),
  (72241800000928, [(3,0x814800013040008508)]),
  (63395114146081, [(6,0x20052000214028004142000c100102300010520)]),
  (48592212614055, [(3,0x801050000b4000044c0)]),
  (3456417601833, [(7,0x38200404140200c10004230200052000414088004a0)]),
  (71898207781802, [(4,0x1504008105000214081004c0)]),
  (110663231408201, [(3,0x10142000814080024c0)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 30 [(16,10,0x240b02c0b02c090d82083cdf37cdf37cdf03c0f),(16,6,0x44b44b2532c92494492492e1),(16,6,0x450c10c30c1045d8924b249),(16,4,0x5313131153111119),(16,6,0x410410450c10c30c1045d81),(16,6,0x3c5d81143043043041141041),(16,4,0x3333979355353333),(16,10,0x140b01436bfeffbfc070140301c030140304407),(16,4,0x57555975955075b7),(16,12,0xb009036c8fc7fe67c3fc3f007005005005007011007007),(16,4,0x7779779977b79b7b),(16,12,0x300300300b005036d9f00900700700900f017007007007),(16,5,0x3946318e232bc6528ca3),(16,6,0x2e344b2cb2d1da21470c50d1),(16,6,0x2cb44b4658d12cb44b4512d1),(16,6,0x530430c10c30c104dd932cb),(16,6,0xd814c3043043043043041041),(16,5,0x8421084231846318437),(16,6,0xc33cfd815c3043043059041),(16,5,0x8bc6318e2f78de31e463),(16,6,0x2c134b2c104dd934c33c33c3),(16,5,0xac2b086210842188431),(16,12,0xb00b00f036c8fc7fe67c3fc3fe5f2ff2ff2ff00100b00b),(16,5,0xbaf2bbaeef5adebcbd6b),(16,12,0x300300300300b00d036d9f00b00b00b00b00f01701700f),(16,5,0x88da318c6d1b5e358c7f),(16,12,0xb00b00b00b009036e5f2ff2ff2ff01c00b00b00300d003),(16,6,0x25124944b24925124924b849),(16,12,0x1c5175fb5f7539537c7f5d751951700900900b01100b011),(16,12,0x2ff018d4fd9fd9fe39c8fc7fe67c3fc3fd13d0f2ff2ff2ff),(16,12,0x5005005005015007005019007005015005036e5f2ff2ff),(16,12,0xc3f007005005005007015005007005005005005005019007),(16,12,0x7017007007007017007017019007017017017036c7fe67),(16,12,0xd9fd9f01700700701701901701b007019007007007017007),(16,12,0x500f00700501100700500f005036e5f2ff2ff2ff018d4f),(16,5,0x294f129ca7294a93a4a5),(16,12,0x5036e5f2ff2ff2ff018d4fd9fd9fc8fc7fe67c3f007005),(16,5,0x294ad2c4a52afa55acab),(16,12,0x17036c8fc7fc3fc3f01300500500500b011005011005011),(16,6,0x74b5d75cb2cb5cb8572cb2cb),(16,12,0xe5f2ff2ff2ffd4fd9f00b00b00b00b02101701d00b017017),(16,12,0x700b00700900b00700b00b009036c8fc7f3c7c3f307010),(16,5,0x7e4e93a4e739d273a527),(14,12,0xd4fd9fd9f000c8fc7fe67c3fc3fd133ef009007)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 548, 656, 832] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 548, 656, 832] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_548_656_832
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_548_656_1184

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  (90358332051969, [(18,0x4068020019000406080101810800504008140480050088012400014820021120000c420801044200410a00103040040520010120042300008540)]),
  (40767345754627, [(18,0xe800003880200608080180800251000414040105008401300080480a001140801441080110200243000090480014051000c100401500004508)]),
  (63437072929796, [(20,0x406400011840100604001150080050220014048005008101300200482020112004044100050822004120003044001410860103000830408209400801441200508)]),
  (82743948575496, [(23,0x201c002006800009900040608020181000254008014400245020005240400482100120204044808011100024408041050001410810103000430430008c040015010005104801421000502)]),
  (4252992350986, [(13,0x41c00004680040188010060800098080204440021108008440800901280030400049400801440080508)]),
  (6649051197709, [(13,0x118400805040041404800500840930010044204011042004050200c1002023000045404001440008508)]),
  (3376528121360, [(11,0x80180820050408014040104c00011202200450010101404040480408c02001500020502)]),
  (38672373179537, [(7,0x801808020411000901201023000105100011420002502)]),
  (21776325772179, [(8,0x442080210480024048800c1000123001005400201440010508)]),
  (36707768648212, [(7,0x2011400084420009104000c1212008c00011440004502)]),
  (70731703888277, [(3,0x810440203040100540)]),
  (9192474909342, [(7,0x20120200844400410c00014050080c102002500002508)]),
  (29494824149407, [(4,0xe02100104440030404008c0)]),
  (10618018617633, [(5,0x20010500404122000c102002500010508)]),
  (89445421056292, [(3,0x314010030401008c0)]),
  (97107613821990, [(11,0x21440800504004120202044802010c0800414002101410030400409400021440080508)]),
  (57588088708007, [(3,0x1012400103040200940)]),
  (22699659994284, [(3,0x412404002500002510)]),
  (80550276253240, [(3,0x112402002500020508)]),
  (108647707357628, [(3,0x10011400022300800508)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 20 [(16,10,0x1c1304c0001c1303c0701c0d03436bfeffbfc1c),(16,4,0x77777d7d7dd77dd7),(16,12,0xc3fd132ff2ff2ff01c5fb539537517d9fc7f5db5d7519517),(16,12,0xb00f0362ff2ff2ff018d9fe39c8fe17d9fc7fedbe67c3f),(16,6,0x2cb1c71e71c72c700744f1c7),(16,12,0x5005017009036e67c3f00700700700700700f00700b00b),(16,6,0x7c51459455c55c525715b145),(16,12,0x5005005003009036ea7d9fc7f00900900900900500901f),(16,3,0x6dbf5bbdb77b),(16,12,0x700700b00f0362ff2ff2ff018d9f003005003005003003),(16,5,0x3ad6b39cf33ad6701e2f),(16,12,0x500500500501f009036e67c3f00700700700700700f007),(16,6,0x25f1451458c57df24525f15f),(16,12,0x10362ff2ff2ff018d9fc8fea7d9fc7f009009009009005),(16,5,0x5842709c2b380f108421),(16,12,0xea7d9fc7fe67c3fc3f00700100100100100d001007001001),(16,12,0x700700b003003003011007003015007007003011036c8f),(16,10,0xbfeffbfc0301c0302c0300c0700c0300c0701c03),(16,12,0x701101900700700b011036c8fd03c7f3c7c3f307010),(16,5,0xc9ce75ad6739fa73ad67),(16,12,0x5005005017009036c8fc7f006e67c3fc3fd13007007007),(16,6,0x1451458455c52491495c57db),(13,12,0xd9f000c8fea7d9fc7f00900900900900501f)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 548, 656, 1184] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 548, 656, 1184] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_548_656_1184
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_548_656_1216

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  (88310452853251, [(16,0x4620000380801050100414021004c00081208080480a001140801441080110200442802010820014051000c100009480004508)]),
  (81029258974212, [(18,0x100604020142080050220014048005008101300200482020112004044100090a00014208801048000c11000504218040c00209400801441200508)]),
  (21666261411333, [(20,0x26800801420080504020140408050080053000104821001110001440a0010a00204209001050200412000304440040c080101202025000405208001440040508)]),
  (57029550484234, [(20,0x107000011a0004061000098080105080201408010500801120802044400211080024410021102400420810104402040c000901280030400049400801440800508)]),
  (103511275680781, [(12,0x4006080009300080490000920208044800050a000441402010482004050002c100012500008508)]),
  (23131276478990, [(10,0x468020019000406100011820400490100104440041081010300103040020520)]),
  (27022504011280, [(10,0x2062000818200206040801808001502001120220040500209400009480080510)]),
  (82137391883409, [(8,0x400640010140800241400210420024048080c102001480004508)]),
  (23205800974866, [(5,0x4110800144100410420802500100520)]),
  (26751243948437, [(3,0x111080203040040520)]),
  (90411497969050, [(3,0x91100013040020520)]),
  (19435888945436, [(3,0x10010484003042000520)]),
  (79449549937310, [(5,0x118800025010080c102002500002508)]),
  (1846084788513, [(3,0x41c002002500010520)]),
  (22050937996322, [(3,0x2011200082500010510)]),
  (80424020452524, [(5,0x412402004108040c104002500002510)]),
  (62718201236025, [(3,0x112400012500200520)]),
  (19987195726141, [(3,0x20015004003040800940)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 20 [(24,12,0xedbe67c3fc3fd0f2ff2ff2ff01c5f7539537517d9fc7f5db5d7519517e5f2ff2ff2ff01c),(24,12,0x5003003005003003003003009005036e67c3fe5f2ff2ff2ff018d9fe39c8fe17d9fc7f),(24,12,0x7001007036ea7d9fc7f007005019009003007003005003003003009003009003005003),(24,4,0x7f179171119111971111997f),(24,12,0x300d01d00700300500300300500300300300300d005036e67c3fe5f2ff2ff2ff018d9f),(24,12,0xc3fc3fe5f2ff2ff2ff018d9fc8fea7d9fc7f00700500d00d00300700500300300300301f),(24,6,0x34d14d14516114d15144514514515114d176),(24,12,0x100101501300100100100100f01700b00b00b00100f036c8fea7d9fc7f01b00500d00d),(24,12,0x7036c8fc7f008e67c3fc3fe5f2ff2ff2ff00b00b00100b00b00100f00100100100b001),(24,6,0x2478c71d91c92472491c71c72472491df1c9),(10,12,0xd9f000c8fea7d9fc7f3f7007019)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 548, 656, 1216] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 548, 656, 1216] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_548_656_1216
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_548_656_1282

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 17 [(45,12,0x517d9fd9f539537517d9fc7f5173f7539537c7f00a5173d75393373c7c7f00c5195173ef539537517c7f3c75193070103cf5395375173bfc7f3bf3bf3070122ff2ff2ff)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 548, 656, 1282] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 548, 656, 1282] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_548_656_1282
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_548_656_1284

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 17 [(17,12,0xd4fd9fd9fe39c8fe17d9fc7fedbe67c3fc3fd13d0f2ff2ff2ff)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 548, 656, 1284] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 548, 656, 1284] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_548_656_1284
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_548_656_1288

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  (48039357425157, [(21,0x9a000016400009820020520080142008050102014020044820005140800448100111002043020010a0020420880104880040c0801012004304008094004024804048c0)]),
  (65825526066058, [(20,0x468000098080025200041420010500802130000448200211402004480081110002441002110240042088010300204050009012800304000494002023002408a0)]),
  (5610759821966, [(12,0x80064000118800406100005404400490010110480044080090440024051000c1002024800808a0)]),
  (11768649795857, [(11,0x8018088004c0020124040048080810484004110021042020304020092010023020008a0)]),
  (101774217851033, [(5,0x8010c00404142000c1010024810008a0)]),
  (258974884510, [(3,0x410c00203040800940)]),
  (28263187592608, [(9,0x988002051004010500024108004c10010250010092000823000408a0)]),
  (28210741526817, [(3,0x2010448003040800940)]),
  (58521759319078, [(3,0x212021003041000940)]),
  (28051014615337, [(3,0x1012400803042000940)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 15 [(16,12,0x7005007003003003036cff3bfc7f3bf3bf00e2ff2ff2ff),(16,4,0xd353353733333939),(16,12,0x7001003001036d03c7f3c7c3f00c3cf003005005003003),(16,4,0x1137171113311d17),(16,12,0x10050010363c7c7f00ac3f3ef00100100100300100d001),(16,4,0x1751711551119157),(16,12,0x1003001036c7f008d4f3d700100500500700100d001001),(16,5,0x8e61884231ac21685ed),(16,12,0xd9fd9fea9008d9fc7fd4f3f700100d00100300100d001001),(5,12,0xd4fd9fd9f000b07)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 548, 656, 1288] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 548, 656, 1288] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_548_656_1288
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_548_656_1296

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 15 [(41,12,0xd4fd9fd9fc8fb07d9fd9fc8f008d9fc7fd4f3f7c8fc7f008d4f3d7c8f3c7c7f00ac3f3efc8fd03c7f3c730700c3cfc8fcff3bfc7f3bf30700e2ff2ff2ff)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 548, 656, 1296] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 548, 656, 1296] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_548_656_1296
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_548_656_1312

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  (47951482758661, [(20,0x26800005900002620080148008050102014020014c00041208400444080110400144080810a0020420900105020041210010302004048010c1002025010008c0)]),
  (100335597749512, [(10,0x406080801440001490100120200143000410500014108010c1002025010008c0)]),
  (57029516929802, [(6,0x2602020140800844201010448003040004940)]),
  (23131133971086, [(6,0x405020081108002411000901440030400048c0)]),
  (37468552324506, [(3,0x8010140013040100940)]),
  (4512032294051, [(3,0x10180801030400028c0)]),
  (36669131391268, [(3,0x314010030401008c0)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 15 [(16,12,0x7003001007001036c8fd03c7fc3f30700ce5f2ff2ff2ff),(16,4,0x7111313d17111131),(16,12,0x3001009001036c8fc7f008c3fc3f00100100300b001003),(16,3,0x24b2cd25924d),(15,12,0xd4fd9f000c8fea7d9fc7fd4f001001003005001003005)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 548, 656, 1312] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 548, 656, 1312] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_548_656_1312
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_548_656_1344

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  (35533894570499, [(13,0x1001820000e02004140401050084013000204820201202001441080110240040c000501404030408008c0)]),
  (65756807136147, [(12,0x86800041900008508020140840044810011082004280011082008412000901220030400048c0)]),
  (31680353083545, [(4,0x10520010105080030400208c0)]),
  (1822462466337, [(5,0x21110080411200104280030400408c0)]),
  (92472962417827, [(3,0x100124001030400028c0)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 15 [(16,12,0x7001001003036c8fd03c7f3c7c3f307010e5f2ff2ff2ff),(16,4,0x1119113731133537),(16,12,0xc8fea7d9fc7fe67c3fc3f3ef003003001001005003003),(2,12,0xd4fd9f)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 548, 656, 1344] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 548, 656, 1344] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_548_656_1344
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_548_656_2208

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 10 [(10,12,0xd0f3cf000c8fcff3bfc7f3bf3bf307)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 548, 656, 2208] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 548, 656, 2208] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_548_656_2208
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_548_656_2240

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 9 [(9,12,0xd133ef000c8fd03c7f3c7c3f307)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 548, 656, 2240] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 548, 656, 2240] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_548_656_2240
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_548_656_2336

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 6 [(6,12,0xd4f3d7000c8f3c7c7f)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 548, 656, 2336] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 548, 656, 2336] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_548_656_2336
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_548_656_2368

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 5 [(5,12,0xd4f3f7000c8fc7f)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 548, 656, 2368] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 548, 656, 2368] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_548_656_2368
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_548_656_2816

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 5 [(5,12,0xb07d9fd9fea9c8f)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 548, 656, 2816] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 548, 656, 2816] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_548_656_2816
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_548_656_3088

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 548, 656, 3088] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 548, 656, 3088] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_548_656_3088
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_548_656_3328

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 548, 656, 3328] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 548, 656, 3328] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_548_656_3328
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_548_770_1168

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 21 [(49,12,0x507d9fd9fc8f507d9f5295273f7c8f50752952700a3d7c8f5073c752932700c5095075073efc8f5295273c75093070105073cf32f3bf5295273bf3bf3070122ff2ff2ff2e72e77a7207)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 548, 770, 1168] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 548, 770, 1168] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_548_770_1168
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_548_770_2208

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 10 [(13,12,0x5073cf0000003bf5073cf32f006c7f3bf3bf307)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 548, 770, 2208] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 548, 770, 2208] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_548_770_2208
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_548_770_2240

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 9 [(12,13,0x2838fbc0000002838fbc65e00680f8f1ca1a307)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 548, 770, 2240] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 548, 770, 2240] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_548_770_2240
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_548_770_2568

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 5 [(5,11,0x507a0ec7d8fb1f)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 548, 770, 2568] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 548, 770, 2568] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_548_770_2568
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_548_770_2576

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 5 [(5,11,0x507a0f4b5f7b2f)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 548, 770, 2576] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 548, 770, 2576] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_548_770_2576
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_548_770_3088

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 548, 770, 3088] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 548, 770, 3088] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_548_770_3088
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_548_776_1168

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  (111231888305409, [(21,0x20219000446080101810020510000340802050100052808004900021120008444002110220043000410822004141001014028284000894080024800108c00809480042502)]),
  (44052013530498, [(26,0x9007000201a008006200011820800602040142010050202014041005009001280080450008110420043010010a008042088010502004120901044000c0c0003014000c048410a1030024801005400081480008502)]),
  (110311498154499, [(6,0x10048090011202004408010a100081500002520)]),
  (71683407686660, [(15,0x818800046100011500800500801121004044100090a0000c11000504210040c2020a1000825010009200042300040502)]),
  (83327496267269, [(10,0x2680020140240048420010a0200412100103020040480809404002300040520)]),
  (72847806268680, [(9,0x81c0008060210012020044120010a1002025000029208002300400502)]),
  (106537160356877, [(22,0x26800011840400608100180802050802014080024a0001124000248400092020804480801110110441040110200142800110500804120002a1002023000205400101480002502)]),
  (20454169418382, [(4,0x40045000090448002300020520)]),
  (94636026781200, [(4,0x20045001010120102300020502)]),
  (36507711752465, [(10,0x400640001140440050090010440084108009030400404a000a100102300200540)]),
  (99918950959636, [(11,0x2001c0000168000058808006020005202001411004101210028410009400011480004502)]),
  (84746880286873, [(8,0x127000009810080450200108202028400028c00021500002520)]),
  (99919516033313, [(9,0x414208004108201014004284080094001023000025400041480100502)]),
  (18887658932541, [(3,0x20011042002500200520)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 19 [(16,13,0x3801c002001005801c00e007000804406d0bf17f8bfc5fe01c),(16,5,0x68421585a1084275c421),(16,11,0x6004018010060040080300601c018010060da8c80b),(16,6,0x5760c30c70430430410411cb),(16,4,0x117b1171711b7771),(16,6,0xc70c10f65551c104b059041),(16,4,0x131111b311313113),(16,12,0xd0f2ff2ff2ff01cd9fab7537517d9f003001003007001003),(16,12,0x36e5f2ff2ff2ff018d9fd9fc8fd3fd9fde9edbe67c3fd13),(16,5,0xa5af0b4290852fca429),(16,12,0x9001009036c3f01700900100100100d001001001009001),(16,5,0xa4214d43b085210a6b9),(16,6,0x430d90c10f6549541055041),(16,3,0x2c92c9acb259),(16,12,0x19013036e5f2ff2ff2ff018d9fc8fd3fd9f00300100300d),(16,5,0x9b5ad6b5ad6b6ed6ce73),(16,12,0x13003003003036e67c3f01700d01300d01700d00d00d013),(16,4,0x3333d55d35333333),(16,13,0x642fc5fe2ff17fb67d91ed3f6cf800c026003006800c006003),(16,12,0x100100700100700100100b0070070070010130363c7c3f),(16,12,0x3efc8f00b00100100b00700100d00100100700100100b017),(16,12,0xb0070070070010150360083d7c8fd3f3c7de900ac3fd13),(16,5,0xe4213842b084e109c21),(16,12,0xc8fd3fd9fde9d9f3ef32f0083f7c8fd3f01500700100b007),(3,12,0xd9fd9f)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 548, 776, 1168] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 548, 776, 1168] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_548_776_1168
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_548_776_1184

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  (93643730380033, [(20,0x864001118200406040081500020510000340880050100814020014a02001240008441100109001042088010504004050080a1000225000108c00101440002502)]),
  (39938419163651, [(18,0xf000003a00000e200801808008484040120280045010011200014410801102200424000904800241100050144003040010a100102501000510)]),
  (92089229026821, [(11,0x9a00400484040120200144080210c0200412100103020040480809404002302000510)]),
  (81653026881800, [(24,0x207000801a00080640010182008060200095002005100011408020500800328040049010012104004808101120200444004105000141081010300043040010a1002025030008c04001441010502)]),
  (874732147466, [(4,0x406100009012000a840200510)]),
  (986195244045, [(5,0x11140100440a001012000a8400808c0)]),
  (37975086205454, [(11,0x94044004500101104800440804109001042090010480024111000c100012301000510)]),
  (6675096559120, [(5,0x80141020045001010120102300020502)]),
  (27677611313425, [(6,0x1050200810440084048080c101002300002502)]),
  (38345628631572, [(3,0x31400802301000510)]),
  (84285047989400, [(3,0x201012000b040080940)]),
  (10280041173662, [(4,0x1043008010820203040800940)]),
  (93613553552800, [(3,0x1010c00042840200510)]),
  (81974321710114, [(5,0x90480084051000c100082300010502)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 19 [(16,12,0x100100100101b01100700700100f036c3f2ff0df2ff01c),(16,4,0x711171f711177f77),(16,12,0xd13c3f2ff0df2ff01c0df0df0df5170df0df5db5d7519007),(16,12,0x5036c3f2ff2ff2ff0180df0df0dfd3f0df0dfedbe67c3f),(16,5,0x84a599c250842569ca1),(16,12,0x7005001005036e67007005001001001007001001001001),(16,3,0x2492df2e925b),(16,6,0x410c31c7049d830c30410c1),(16,5,0x484610842108c6708f21),(16,12,0x363c7c3f00cc3f2ff0df2ff0dfd9fc8fd3fd9f003001003),(16,8,0x1070b0707010b010101e0e00707010b),(16,12,0x701b011036c8f0070010010070010010e0001001001001),(16,4,0x77777d77dddd7dd7),(16,12,0x360dfd3f0df008e67c3fd1300700700700700700701100d),(16,5,0x18c6718ee3b9c6339c75),(16,12,0xdf0dfd3f0df0df0030030070030070070e00e0007007007),(2,8,0xdf)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 548, 776, 1184] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 548, 776, 1184] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_548_776_1184
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_548_776_1216

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  (73331754717697, [(17,0x1182004060420014100205022001404020500800528020049004011020104281001090010420880104420041090010140022500002520)]),
  (44052108557698, [(27,0x401c0080062020018400046082001808100508040140808050104014024004a00005202080450001112002044110010a0000c24020108220041408010480404110201030000c05000301201028400205204001440008502)]),
  (21529359328773, [(18,0x106800009808200508020140408050090012101004809001110001440a0010a04004140801048000c11100103020040480809400101480400510)]),
  (28193568620807, [(23,0x21c0080064020018208006020401500080508000541010050204014041005008009280010490100120208044800090a00014240101082008412002101208028410009400031482000502)]),
  (53720009757450, [(19,0x11a00040610000980808050200092800044840021140020444000910400844090010820404108081030002404a000c10000a8401005200801440100502)]),
  (97704572137741, [(11,0x588000249001010a008041202010440804108801014000b040002a100101480002502)]),
  (108344232806926, [(6,0x800640001182000250100210900103040028520)]),
  (15477631985168, [(20,0x20680040188002060808018082005081001408200501002128004048408012022004280801090100420810105020040c08010140404048010c100082500002520)]),
  (18915476943121, [(5,0x10019000804900400a100041440002502)]),
  (55937814776340, [(8,0x20062000214084004a0000509000442080410144002502000510)]),
  (57942971557271, [(9,0x418208004411001048800411002104208030400089400101480004510)]),
  (67139603341465, [(5,0x2110404040c01010140202840010940)]),
  (49493341201818, [(10,0xf00010140200244400411020024140004c1002028401009400081480004510)]),
  (80513492275870, [(3,0x412400203040800940)]),
  (6746643028257, [(7,0x21880000c4802010448004108010a102002500100510)]),
  (20401670554658, [(3,0x812400082500010510)]),
  (80963643810988, [(5,0x818101004480040c104002500002510)]),
  (83053301353010, [(3,0x215008003040200940)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 19 [(24,12,0x300300900300300300300300300300b0030030030365db5d7519e5fc3f2ff2ff2ff01c),(24,12,0xd0fc3f2ff2ff2ff01c5f7539537517d9f003011003003003003003007003003003007003),(24,12,0x5005005015005013005036e67e5fc3f2ff2ff2ff018d9fe39c8fd3fd9fde9edbe67c3f),(24,6,0xc30f66454d58451531454df1457551454d3),(24,5,0x1c46318c6318c7118c6348c6318c69),(24,12,0x15001001001001005005001001005001005036c3fe5fc3f2ff2ff2ff018d9fc8fd3fd9f),(24,6,0xc30c32430c3d8714f041141041041045145),(24,12,0x9036c8fd3fd9f003007003003003003007003003003003007003003009003009003003),(24,5,0x5a5a94b7295a5e94a52b6a5eb5a52b),(24,12,0x1901701900700700701900701d01d01701700703600ae67c3fe5fc3f2ff2ff2ff00900d),(24,12,0xf01501501500f00f00f036c8fd3f00701d007007007007007007007007007007007007),(24,10,0xfbf2f01bf703c0f03c0f08c0f03c0f0640f06c0f03c21064150640f03c0f),(7,12,0xd9f000c8fd3fd9fde9)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 548, 776, 1216] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 548, 776, 1216] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_548_776_1216
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_548_776_1282

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  (99143734641792, [(18,0x2007000801880200608080180810052000414400104500101120004444100109001041200210300044050011012040a840080940000a4800028c0)]),
  (2900736135553, [(12,0x450810014100014a0080124000148088010c0010428004108220041108010420202840008940)]),
  (68172561399170, [(13,0x40142010050202014044004a0000520202044110010a008042088010500404110440a1020024800408c0)]),
  (29248996416516, [(9,0x8190020050220014040404410005042808284002094020024800108c0)]),
  (109989836631430, [(6,0x8504004124040041400a0a1002025000028c0)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 17 [(16,13,0x2800400a00700080040020361e394640190bf61f8bfc5fe2ff),(16,4,0x1159555951115515),(16,11,0x2014038010020041b00ea32fbe9cd3700201c00801),(16,12,0x1005dea005005005b98005001001005b98005001005005),(16,12,0x100100103600c5173d75393375173c7001001b98001001),(16,4,0x7733311733139133),(16,11,0x7decbc045177ef4e69bd170020040080100200401803),(9,12,0x517d9fab7539537517d9f5175fd)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 548, 776, 1282] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 548, 776, 1282] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_548_776_1282
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_548_776_1284

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 17 [(17,12,0xd4fd9fd9fe39c8fd3fd9fde9edbe67c3fd13d0fc3f2ff2ff2ff)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 548, 776, 1284] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 548, 776, 1284] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_548_776_1284
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_548_776_1296

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  (49664340040193, [(20,0x8006400111820800520008144002050800034080205008005280800490001112010044088010c0010420880105020041108010424004050080a1000225000108c0)]),
  (67622797202818, [(10,0x80060202014040804500081104400428100109008040c000301210028400408c0)]),
  (1658185395204, [(9,0x818800045010101104004428000909000440c00110128002840020940)]),
  (99236085335304, [(7,0x281c0008060210012020044120010a1002025020008c0)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 15 [(16,13,0x800400e001000800c00200301b0f1c0110bf61f8bfc5fe2ff),(16,3,0x6492c93d965b),(16,12,0x100503600ad4f3d7337d3f3c7de900c3efc8f007001001),(16,3,0x24f349b49e4d),(16,12,0x3ef32f008d4f3f7c8fd3f007005001007001001001001005),(8,12,0xd4fd9fd9fc8fd3fd9fd4fd9f)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 548, 776, 1296] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 548, 776, 1296] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_548_776_1296
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_548_776_1312

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  (3038175089153, [(19,0x2001900044608200148002051010014100205008005280200490080114010044088010c0010428004108220041108010424004050080a1000225000108c0)]),
  (33198487278596, [(9,0x818808005010011202040441040109010040c00110120082840800940)]),
  (10694758106503, [(9,0x21c008006020401408000d010005090010412002101208028400028c0)]),
  (99236086121736, [(22,0x807000009900040608020180802052008014400045020081404000ca0100124040048410012022004440009102000c28004105000141081010300043040010a1002025030008c0)]),
  (44964511494413, [(7,0x2140800445002011048004048002c10000a8400808c0)]),
  (37975480142350, [(6,0x46800021090010420900104440030400048c0)]),
  (55860647265171, [(4,0x8412002101420030400808c0)]),
  (49146878502295, [(11,0x41a0010062000094088004410011090002420a00104400440500110120203040008940)]),
  (5188928365720, [(4,0x10043002010480403042000940)]),
  (61657782969754, [(3,0x2014020013040800940)]),
  (29516412115233, [(3,0x1010480042840800940)]),
  (19970524863399, [(3,0x1140201030402008c0)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 15 [(16,12,0x1007005001001007001005036c3f008e5fc3f2ff2ff2ff),(16,4,0x5111551117179115),(16,12,0x700700b00b00700d00b00700700d009036c8f005001001),(16,5,0x59ce739d27b9ce73a4e9),(16,12,0x300100100100300100701500100100300100303600ac3f),(16,12,0xc8fd3f007003001007001001001007003001001001003007),(16,6,0x1c73c74473cf1d13c71cf3f6),(16,12,0xd9f32f006d4f00f00f00700700700700f007013007007007),(7,12,0xd4fd9f000c8fd3fd9fd4f)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 548, 776, 1312] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 548, 776, 1312] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_548_776_1312
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_548_776_1344

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  (23275004028161, [(16,0x8640010182080052000814204005040003408020500800528080049000211041004408041082200414100101402028400108c0)]),
  (99245346193672, [(14,0x20700020180820050108012020404480041110000c2800410900044120801044001410810103000428420008c0)]),
  (88915136041866, [(17,0x11a001006400009808080502000928000448400811100024410021102400420810104802040c0081014002404a000c10000a8400808c0)]),
  (36168418242829, [(9,0x1001820001520008142000249002011200804110201042000b0400808c0)]),
  (45674209053326, [(5,0x9404010428004109040030400048c0)]),
  (71692033509649, [(3,0x905002030404008c0)]),
  (64657277682579, [(3,0x1120202030400048c0)]),
  (107215848161577, [(3,0x540200430404008c0)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 15 [(16,12,0x10030030030030010050363c7c3f00ce5fc3f2ff2ff2ff),(16,2,0x55d5fd7d),(16,12,0x900900500b005007007005005005036c8f003001001003),(16,4,0x5757759f575d7555),(14,12,0xd4fd9f000c8fd3fd9fd4f3ef32f006e67c3f3ef005)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 548, 776, 1344] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 548, 776, 1344] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_548_776_1344
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_548_776_2240

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 7 [(10,12,0xd133ef000c8fd133ef32f0063c7c3f)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 548, 776, 2240] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 548, 776, 2240] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_548_776_2240
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_548_776_2336

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 7 [(7,12,0xd4f3d7000c8fd3f3c7de9)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 548, 776, 2336] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 548, 776, 2336] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_548_776_2336
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_548_776_2368

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 6 [(9,12,0xd4f3f7000c8fd3fd4f3ef32f006)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 548, 776, 2368] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 548, 776, 2368] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_548_776_2368
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_548_776_2576

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 5 [(5,12,0xde9d4fd9f3ef32f)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 548, 776, 2576] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 548, 776, 2576] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_548_776_2576
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_548_776_3088

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 548, 776, 3088] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 548, 776, 3088] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_548_776_3088
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_548_776_3328

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 548, 776, 3328] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 548, 776, 3328] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_548_776_3328
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_548_784_1168

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  (111244756425217, [(23,0x2001900200610011182004060400814400225010005280800490000520800c448000310810044080410822004109001014002250200092000423000028a000215002005200101420010502)]),
  (48931096378754, [(18,0x1007000201a0080062020018081005080401408080450008110420043010010a020041408010480404110011030000c0488009200022280008502)]),
  (109211986526723, [(14,0xf000003a00000e20080180801050082012028004502001104400428000904800241110010300022480004508)]),
  (70583957230596, [(12,0x800502200140204044100090a0200412000304410040c002094000423001008a04001420040502)]),
  (40357954893317, [(16,0x26800801420080500880110402043020010a0400414002104840040c0801012020250004092040023001008a00101482040508)]),
  (76146341152008, [(9,0x81c004004808005050020250000292080023000408a04001420400502)]),
  (107258660336653, [(13,0x1001c000026800081420080502000920210044101010a0080414020104802023000045400801480002502)]),
  (20382497507854, [(3,0x90440012300020520)]),
  (89275874041360, [(7,0x801808200450010101201023000025208001420020502)]),
  (40356000880913, [(6,0x200602100140240041100090300102300008540)]),
  (41347703511570, [(6,0x40620020120240043010010440802500100520)]),
  (85281544999065, [(3,0x30120402300008540)]),
  (97982175412508, [(3,0x114081002300002520)]),
  (103553054152993, [(10,0x107001001a000086201001808040502008101220025000105200801420020502)]),
  (44159587918116, [(3,0x94208002500020502)]),
  (49636155040428, [(3,0x8010c04002500002502)]),
  (36061934295095, [(3,0x810c08002500002508)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 20 [(16,10,0x40300c0100c0300c0100c0100c36bfeffbfc1c),(16,4,0x3311131331111b31),(16,6,0x4b4410471c12c71c11c1476),(16,11,0x200c1b517016034008010020440080d00e00400801),(16,4,0x1111b31333133313),(16,6,0x1c704705bd830c30410c10c3),(16,5,0xd87a70842158427f9c2b),(16,12,0xd0f2ff2ff2ff01cd9fd9f537517d9fc7f01b01b01b001001),(16,12,0x90362ff2ff2ff018d9fd9fc8fd3fd9fc7fedbe67c3fd13),(16,13,0x800400200b860000400e0010048004012007003800400e001),(16,13,0x3800400e00100480d801600900080040030c00008024002007),(16,5,0xa4270842b884e138567),(16,6,0x1412451411412762c9041051),(16,4,0x5115191511155519),(16,6,0x470611c12471c11c1276145),(16,12,0xd9fc7f01b00901b00100101b00100900100700100100100b),(16,12,0xd00900f001009001009036e5f2ff2ff2ff018d9fd9fd3f),(16,5,0xc4390a4210b62148521),(16,12,0x15009001009009015001009001009036c3f00d009001001),(16,5,0x4d421d876148421a8521),(16,12,0x1013001017036e5f2ff2ff2ff018d9fc8fd3fd9fc7f01b),(16,5,0x68661085a10b42d0b5b3),(16,12,0x2ff2ffd9fc8fd3fd9fc7fe67c3f00d00d00100100101300d),(16,12,0xd133efc8fc7f3c730700cd0f3cf32f3bfc7f3bf30700e2ff),(16,12,0xc8fd3fd9fc7f3f7c8fd3fc7f0083d7c8fd3f3c732700ac3f),(3,12,0xd9fd9f)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 548, 784, 1168] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 548, 784, 1168] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_548_784_1168
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_548_784_1216

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  (79380050252804, [(18,0x100604020142080050120014020024a01001208080448010110400242800110900014208801048000c11000504210040c00110140082501200508)]),
  (18917482341893, [(8,0x106800201410100480800510240041408010120202500040508)]),
  (28287950274823, [(21,0x21c00400680020182010054002014201005010009280010490100120220045002011202004420801102002428000509001041200030140084048100c104002500008508)]),
  (111092189923854, [(5,0x10110404042081010304003040040940)]),
  (9945714107920, [(10,0x10062000098402006020401082040414000904420040c0010c100082502000508)]),
  (22763764506897, [(5,0x100190001048200210420043040004508)]),
  (49332868973459, [(3,0x214022003040010508)]),
  (94259788666266, [(3,0x8011040013040002508)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 19 [(16,12,0x1c0df0df0df5170df0df5db5d7517e5fc3f2ff0df2ff01c),(16,12,0x2ff0180df0df0dfd3f0df0dfedbe67c3fd0fc3f2ff0df2ff),(16,12,0x1001001003001001001001001003036e67e5fc3f2ff2ff),(16,4,0x3951913111513113),(16,12,0x500500500900900500900b009005005036d3fd9fc7f005),(16,4,0x5b995955d55b555f),(16,12,0x50050360dfd3f0df00ae67c3fe5fc3f2ff0df2ff0dfd9f),(16,8,0x505e00505050705050507090509e007),(16,12,0xdf0df0dfd3f0df0df0df0e00090050090050050e00050e0),(1,0,0x0)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 548, 784, 1216] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 548, 784, 1216] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_548_784_1216
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_548_784_1282

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 17 [(43,12,0x517d9fd9f539537517d9fc7f5173f7539537517c7f00c5173d75393375173c732700e5173ef539537c7f3c730700c3cf5393cf3bfc7f3bf30700ec3f2ff2ff2ff)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 548, 784, 1282] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 548, 784, 1282] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_548_784_1282
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_548_784_1284

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 17 [(17,12,0xd4fd9fd9fe39c8fd3fd9fc7fedbe67c3fd13d0fc3f2ff2ff2ff)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 548, 784, 1284] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 548, 784, 1284] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_548_784_1284
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_548_784_1288

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  (56855394603914, [(16,0x4680000980804051000052800044820021140200448000910400844081010c00404120009012800304000494040024800808c0)]),
  (2861980228238, [(9,0x118800406100005404010428010108200241101010302003040080920)]),
  (13967671472401, [(11,0x100190004050802012400024240021082400411002104200240c0010c1008024804008c0)]),
  (30022661407635, [(8,0x8608008140400448080210a00084050800c1000824800048c0)]),
  (6313907606938, [(11,0x38800805200201404040500840108210041420010300024050004c102002500020920)]),
  (108189287463327, [(4,0x200500801105040030404008c0)]),
  (2592592435492, [(6,0x2508000324080042400030441003042000940)]),
  (107414985519401, [(7,0x1182002052000052020024280200c1002025004008c0)]),
  (18290969454128, [(3,0x1010420043040200940)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 15 [(16,13,0x5800400a005002801c00203663f8f1c0110bf61f8bfc5fe2ff),(16,4,0xf157b15171111755),(16,12,0x1003005003007001036d3f3c732700c3ef001005007001),(16,4,0x1539151711113539),(16,12,0xd011009009001036d3fc7f00ad4f3d7001003003001009),(16,4,0xd991d1f1111fd991),(15,12,0xd4fd9fd9f000d3fd9fc7fd4f3f700100900f001009001)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 548, 784, 1288] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 548, 784, 1288] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_548_784_1288
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_548_784_1312

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  (72204042691073, [(18,0x8006400111820800520008144000250100814020014a008012400014820003108100440900109001042088010444004050800c1000225000108c0)]),
  (26601478853636, [(9,0x20014080044808101104002428000504210040c00110120083040800940)]),
  (102534621005064, [(8,0x40048080030a0010414000504204040c0010c1002025010008c0)]),
  (20382354901646, [(6,0x46800101408040441040101220030400048c0)]),
  (82867938493331, [(3,0x2104820030400808c0)]),
  (50796062057879, [(7,0x41a0010062000098080024500080c1000225020008c0)]),
  (14912800923801, [(4,0x260208010c08003040002940)]),
  (97628907064747, [(3,0x20010488003040002940)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 15 [(16,12,0x9001005005001007036c8fc7f307008e5fc3f2ff2ff2ff),(16,4,0x17111115b1715115),(16,12,0x1003003001003036c8fd3fc7f00ac3f00700100100b001),(16,4,0x3111113131d3115f),(14,12,0xd4fd9f000c8fd3fd9fc7fd4f00b00b00100d001001)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 548, 784, 1312] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 548, 784, 1312] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_548_784_1312
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_548_784_1344

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  (99390253052173, [(17,0x1001820080602008142000850200092800024900201120100442040110410044080050a00804120201044080410a001012000b0400808c0)]),
  (45671256263182, [(8,0x80064000094040404820021090040420810103020030400048c0)]),
  (22763764506897, [(5,0x801a00020414001101402430404008c0)]),
  (66925038240659, [(4,0x8500801120220030400048c0)]),
  (32779864711321, [(3,0x4148080030400208c0)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 15 [(16,12,0x1001003005001036c8fc7f3c730700ce5fc3f2ff2ff2ff),(16,3,0x2f92f92496e9),(16,12,0xd4fd9f000c8fd3fd9fc7fe67c3f3ef005003001001009001)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 548, 784, 1344] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 548, 784, 1344] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_548_784_1344
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_548_784_2208

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 8 [(8,13,0x6878f3e17ec8f1dfb1fc77e307)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 548, 784, 2208] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 548, 784, 2208] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_548_784_2208
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_548_784_2240

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 7 [(7,12,0xd133ef000c8fc7f3c7307)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 548, 784, 2240] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 548, 784, 2240] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_548_784_2240
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_548_784_2336

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 7 [(7,12,0xd4f3d7000c8fd3f3c7327)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 548, 784, 2336] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 548, 784, 2336] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_548_784_2336
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_548_784_2368

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 6 [(6,12,0xd4f3f7000c8fd3fc7f)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 548, 784, 2368] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 548, 784, 2368] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_548_784_2368
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_548_784_3088

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 548, 784, 3088] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 548, 784, 3088] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_548_784_3088
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_548_784_3328

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 548, 784, 3328] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 548, 784, 3328] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_548_784_3328
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_548_832_1168

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  (106463207457283, [(21,0x3c00000e201001820200602000944001050100414021004a00081208080480900112080044108011024004280021050002412000904440040c00050140042840020508)]),
  (74981945021444, [(22,0x406400011840100604001150080050220414048005008009280004484100120804044100090a00014208801048000c11000504210040c001101400828400108c04001420040502)]),
  (83877252081157, [(12,0x268000098200085100801420010482100111000144080210c02004048100a104002302040508)]),
  (72307312361736, [(13,0x81c0020068001018202006020005440200480810112020044400091080014140080a104002300400502)]),
  (19832741399054, [(4,0x20044810010500012301000508)]),
  (99918951039508, [(3,0x410120802300004502)]),
  (80608620581017, [(4,0x270000118080402301000508)]),
  (12212908557475, [(3,0x3202000a300040508)]),
  (90506986039901, [(3,0x94201002300002502)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 19 [(16,12,0x300300300700300300300300300b036e5f2ff0df2ff01c),(16,5,0x38ce339e2318c6339ce7),(16,12,0xd13d0f2ff0df2ff01c0df0df0df5170df0df5d7519517007),(16,12,0x5036e5f2ff2ff2ff0180df0df0dfd3f0df0dfe67c3fc3f),(16,4,0x335f953533933333),(16,12,0x1005036c7fe67c3f00d00500300500300d005005003003),(16,3,0x249349a59259),(16,12,0x2ff0df2ff0dfd9fd9fd3f001003001003001001001005001),(16,12,0x30030070030030030030030050360df3c7c3f307010e5f),(16,3,0xbddadb6ffbdd),(15,12,0xdf0df0dfd3f0df0dfe67c3fc3fd133efc8f0e0003)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 548, 832, 1168] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 548, 832, 1168] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_548_832_1168
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_548_832_1282

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  (3484860076545, [(7,0x21120010420a001050002411080104200130200108c0)]),
  (30898266479620, [(18,0x206800101900020608020142020050220014040024a0100120801044104090900014208801048000c11000504210040c0008c1000828400108c0)]),
  (111639104073094, [(10,0x10060200214100204480005108020428080104840040c0010c0802828400028c0)]),
  (98695322992904, [(8,0x8070000034802005100801202200444004105002028410008c0)]),
  (5553855280141, [(4,0x2004048008c08000a8400808c0)]),
  (58610560369555, [(8,0x4480810112008044200210140024048800c1000428400048c0)]),
  (109174447515031, [(5,0x9808040520000921002030421008c0)]),
  (71812527661209, [(4,0x4044420010a080030400208c0)]),
  (14455846997147, [(3,0x11440000b0401008c0)]),
  (26539719334185, [(3,0x10105008030400108c0)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 17 [(64,12,0x978978978978978005c94c94978978978001c94005c94005c94001001005001001005c9400903600700300300500700700300500300300300300700500700500300500300300700300300300300b009036c833c751d307010e5fc3f2ff2ff2ff),(50,12,0x5175fb5f70000005175175fb3ef32f00851731f31f31f0085d7c3fc3f3ef00300300300d00d01100300300300300d00300b00b00f00b00300f00300301300300300300300b00b036978978)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 548, 832, 1282] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 548, 832, 1282] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_548_832_1282
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_548_832_1284

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 17 [(17,12,0xd4fd9fd9fe39c8fd3fde9c7fe67c3fc3fd13d0fc3f2ff2ff2ff)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 548, 832, 1284] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 548, 832, 1284] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_548_832_1284
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_548_832_1288

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  (57183623091204, [(19,0x101900020608000344008050820014048005008009280400482001111000444100090a01004240009082200412000504210040c001101400828400108c0)]),
  (72307312361736, [(7,0x8018082004808101120008440804105002028410008c0)]),
  (2240552208910, [(17,0x11a000046400009404000ca00101208800448010110480044080210900404209001048002411100104204040c1000c1001028400048c0)]),
  (63538438931347, [(10,0x86082001480800508001140200842800210140024048090c1002028400048c0)]),
  (98200806727833, [(5,0x41c000026022000c1002028400208c0)]),
  (107352708290857, [(5,0x401210001480810105008030400208c0)]),
  (24338283210288, [(4,0x20510004111000430400048c0)]),
  (15160056568522, [(3,0x40141000128400028c0)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 15 [(16,12,0x1005001001001007036c7f3c7c3f00ce5fc3f2ff2ff2ff),(16,4,0x11f1111331131113),(16,6,0x1c514b1451451c7d890410c7),(16,4,0x5797d7575b5b5d55),(14,12,0xd4fd9fd9f000d3fd4fd9f3ef006c7fe67c3f3ef005)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 548, 832, 1288] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 548, 832, 1288] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_548_832_1288
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_548_832_1296

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  (98695591428360, [(21,0x201c00200640010182020060200054400205008003280200482080120204044800091082004410021102000c2800050500014108101030200405080101202028410008c0)]),
  (102310878524429, [(5,0x814200085020201048000a8400808c0)]),
  (66890678502291, [(5,0x801480002424001108200428400048c0)]),
  (67243402221857, [(3,0x20104400428400408c0)]),
  (64989466690723, [(3,0x4140400128400028c0)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 15 [(16,12,0x3007001001001001036c7f3c730700ce5fc3f2ff2ff2ff),(16,4,0x1339111111111551),(16,12,0xd3fd4fd9f3ef32f008c7fe67c3f3efc8f001001001001005),(4,12,0xd4fd9fd9fc8f)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 548, 832, 1296] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 548, 832, 1296] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_548_832_1296
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_548_832_1312

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  (4592212435457, [(21,0x200190004060820014800205101001410002501000528000148220012024004440021108002441040110240042400410822004140009044200410900101402028400108c0)]),
  (40738227598349, [(16,0x4007000009a0002052000414040804a000092100024808201108100441040110204042802010488004048002c10000a8400208c0)]),
  (19832598792846, [(11,0x1190004050201012080084240101082002411100104204040c002101440030400048c0)]),
  (11648858669588, [(5,0x2001808008502040103030028402008c0)]),
  (32059032754465, [(3,0x2140200428400408c0)]),
  (84723097109538, [(5,0x2001820008444004105040030400208c0)]),
  (40517421867300, [(3,0x344010030401008c0)]),
  (107525055715625, [(3,0x8140208030400208c0)]),
  (82204231958830, [(3,0x80180804030402008c0)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 15 [(16,12,0x3001001007001003036c83c3f30700ce5fc3f2ff2ff2ff),(16,4,0x1171911111113111),(16,12,0x500500b003005005005005003036c93003001001007001),(16,5,0x5c46d28de31946b18c63),(16,12,0xd9f000000e9fd4fd9f32f006c7f31f31f006c3fc3f003005),(1,0,0x0)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 548, 832, 1312] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 548, 832, 1312] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_548_832_1312
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_548_832_2240

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 9 [(12,12,0xd133ef000c93d133ef32f006c833c7c3f307)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 548, 832, 2240] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 548, 832, 2240] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_548_832_2240
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_548_832_2568

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 5 [(5,12,0xc7fc7f31f31f31f)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 548, 832, 2568] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 548, 832, 2568] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_548_832_2568
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_548_832_2576

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 5 [(5,12,0xde9d4fd9f3ef32f)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 548, 832, 2576] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 548, 832, 2576] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_548_832_2576
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_548_832_3080

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 548, 832, 3080] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 548, 832, 3080] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_548_832_3080
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_548_832_3088

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 548, 832, 3088] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 548, 832, 3088] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_548_832_3088
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_548_832_3200

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 548, 832, 3200] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 548, 832, 3200] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_548_832_3200
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_548_832_3328

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 548, 832, 3328] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 548, 832, 3328] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_548_832_3328
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_548_1282_2208

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 10 [(10,12,0x3cf00032f5170dfde1c7f3bf3bf307)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 548, 1282, 2208] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 548, 1282, 2208] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_548_1282_2208
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_548_1282_2240

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 9 [(11,11,0xfbc00000a2e37c6f8041bef1e8eb07)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 548, 1282, 2240] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 548, 1282, 2240] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_548_1282_2240
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_548_1282_2336

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 8 [(8,11,0xa2e37e9cb37a2e37c6f8df)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 548, 1282, 2336] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 548, 1282, 2336] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_548_1282_2336
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_548_1282_2368

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 7 [(7,11,0x145c6f8001bf45c6f8df)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 548, 1282, 2368] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 548, 1282, 2368] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_548_1282_2368
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_548_1288_2240

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 7 [(8,12,0x3ef000d033ef002c7f3c7c3f)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 548, 1288, 2240] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 548, 1288, 2240] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_548_1288_2240
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_548_1288_2336

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 7 [(7,12,0xd4f3d7000d3f3c7de9327)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 548, 1288, 2336] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 548, 1288, 2336] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_548_1288_2336
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_548_1288_2368

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 6 [(8,12,0xd4f3f7000d3fd4f3ef004c7f)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 548, 1288, 2368] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 548, 1288, 2368] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_548_1288_2368
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_548_1288_2576

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 3 [(3,12,0xd4fd9f3ef)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 548, 1288, 2576] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 548, 1288, 2576] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_548_1288_2576
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_548_1288_2816

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 4 [(4,12,0xb07d9fd9fea9)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 548, 1288, 2816] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 548, 1288, 2816] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_548_1288_2816
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_548_1288_3088

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 548, 1288, 3088] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 548, 1288, 3088] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_548_1288_3088
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_548_1296_2208

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 8 [(8,12,0x3cf32fcff3bfde1c7f3bf307)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 548, 1296, 2208] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 548, 1296, 2208] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_548_1296_2208
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_548_1296_2240

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 7 [(9,12,0x3efc8fd033ef32f004c7f3c7307)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 548, 1296, 2240] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 548, 1296, 2240] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_548_1296_2240
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_548_1296_2336

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 7 [(7,12,0xd4f3d7337d3f3c7de9327)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 548, 1296, 2336] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 548, 1296, 2336] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_548_1296_2336
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_548_1296_2368

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 6 [(9,12,0xd4f3f7c8fd3fd4f3ef32f006c7f)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 548, 1296, 2368] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 548, 1296, 2368] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_548_1296_2368
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_548_1296_2576

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 4 [(4,12,0xd4fd9f3ef32f)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 548, 1296, 2576] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 548, 1296, 2576] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_548_1296_2576
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_548_1296_2816

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 4 [(4,12,0xb07d9fd9fc8f)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 548, 1296, 2816] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 548, 1296, 2816] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_548_1296_2816
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_548_2240_2576

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 3 [(3,12,0xd130df0df)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 548, 2240, 2576] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 548, 2240, 2576] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_548_2240_2576
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_548_2240_3088

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 548, 2240, 3088] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 548, 2240, 3088] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_548_2240_3088
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_548_2336_3080

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 548, 2336, 3080] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 548, 2336, 3080] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_548_2336_3080
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_548_2336_3088

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 548, 2336, 3088] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 548, 2336, 3088] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_548_2336_3088
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_548_2368_3088

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 548, 2368, 3088] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 548, 2368, 3088] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_548_2368_3088
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_560_578_772

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  (45941844229506, [(21,0x401c0008068000118208006020201404100500800920802045008010c00804280201090080420880105020041201010440044090003014000c048040c100041420040450)]),
  (36853827806725, [(15,0x59000026200801420010482100111000144080810c08004280081090400414080101200430420405080101140008448)]),
  (29211610580232, [(16,0x207000201a0000264001018200025400081402000ca00005140040448080111000244080030a000141101010240801240800448)]),
  (57561508755593, [(13,0x10188004061001018200806020201108200430000505010040920010142004048020c100801240080448)]),
  (11251138235146, [(5,0x1018400024a02000c100201420800450)]),
  (32040693084812, [(6,0x20050104012080204208004c100011240020448)]),
  (12872456718605, [(4,0x804480002c100021420200450)]),
  (108411470012946, [(4,0x1060404014200081240200448)]),
  (50165895278745, [(4,0x4060400414808001420010450)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 32 [(48,12,0x2ab31f2ab2abc3fc3f5633bfc3f2ff2ab2ab2172ab00500500500700700500f00700500f00b00500500b00500500500700500700500b00700500500700703620f0281a300f00f00f),(48,10,0x340300c01004010040100401004010da17aae0f09aabaaeabab00300c0701c07ab2ac00c0bab2ac00eacab00301c0300c0300c0b00eac01c0700c36),(48,12,0x3ef32fd3f31f56b3c7c3fc3f5633bf2ff2ff2ab2ab8eb21702420fe07d4f3ef32fd3f31f56b3c7c3fc3f5633bfc3f2ff2ab001001003003009001011001011003001001009001001),(48,12,0x1c8eb4a33ef0010030030090010018ec8ec00300100100900100100d0030030010010010010010010010010010010368eb31f56b3c7c3f5633bfc3f2ff2ff01c2172ab2abe074a3),(33,12,0xe07d4f4a33ef00032fd3f31f56b3c7c3fc3f5633bfc3f2ff2ff2ab2abd4f4a33ef32fd3f31f56b3c7c3f5633bfc3f2ff2ff)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 560, 578, 772] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 560, 578, 772] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_560_578_772
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_560_578_776

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  (3061293399426, [(30,0x1007000201a000046082001808200510040140808050104014024004a00021204020450001112002044108010c0400428020109020041408010482404110003014000c048800d000103040100540008148004050400214088404a02101240010448)]),
  (74405512840579, [(30,0xf000801a00004e2000038402006080021810200602080944001050200414040105008011280001481200114040044800051042004408011090002412000504420040900050140084048008d00040948040050400093010004908001140004448)]),
  (67640128218629, [(24,0x268000059000026200009808020520080142008050402014020204a00041204400444000510202043020010a0020424001104820040480c0d00010148040051041014100084c00301140008448)]),
  (30976657096967, [(27,0x21c00400680200190080061022018208006020401500080508040140810050104014020024a0000320408044800090a0001424002104800840900050120803400200c10002148020051080014080104c00009280080450)]),
  (46435510323978, [(18,0x1070001018400105080081410020444000910440042088010240403402000c102001500080520002141000450202013000024a02001140800448)]),
  (49632879129228, [(22,0x264020018200205400041480200501100111000244100030c00204208003050020411008102400130400805400201480004510020141008050210012800044900101140020448)]),
  (12977685508365, [(17,0x58800046100081480020508001114008044804011022004050202c100101481000510004141000250280092820004900801140008448)]),
  (41892456737294, [(8,0x1062010011402803400800c1001015001005040081280200450)]),
  (74267142446608, [(12,0x100620080148080050800411401004208201044001340000252002014080044c00801240200450)]),
  (18366793369873, [(9,0x100190040050420011401004480021082020411001051000094080084c0)]),
  (45103768289300, [(8,0x8007000801880010414000901400134010005100201300080448)]),
  (31739272741398, [(8,0x2045004011040024110009014800304080051008014080204c0)]),
  (102564368487576, [(5,0x401440000b04200051080014108004a0)]),
  (94146360389785, [(11,0x1018100084408400d00004150008050408014081004c000112804004900041140020448)]),
  (92625537149082, [(12,0xe20000384000244400411021004140020d00800304000854000814800205020101300800490)]),
  (76681541620127, [(5,0x40181000814400084c00041280040448)]),
  (74329552915872, [(3,0x8144000134008004a0)]),
  (40001329585063, [(6,0x400508000305000095002005040201300100490)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 30 [(16,10,0xc010040b0040100c010043683c2668c0f03c0f),(16,4,0xb33130bd111111b1),(16,6,0x41241341049041241076041),(16,6,0x760412cd2416c02c9041041),(16,4,0x9111119111191191),(16,6,0x410c10760412cd2416c02c9),(16,4,0x3055511111531119),(16,6,0x14514b2cb2cd1760411430c1),(16,5,0x295abf80a5594a56b565),(16,6,0x450430410490410c1076545),(16,12,0xc3f2ff001001005003003001003000005005001001001001),(16,12,0x1001001009001001009001001036d3f56b3c7c3f5633bf),(16,4,0xd910bb911111191d),(16,12,0x1003001001001009001001003001001036d4f3ef00100b),(16,3,0x2d962da4924d),(16,10,0x3407024090340b01c0901c0b01c0d01c3683c22),(16,6,0x1f61c71cd1c76c71c71c71c7),(16,4,0x7777d799b7797b7d),(16,6,0xc30c30f61c72cd1c76c7347),(16,4,0x33553333f3535539),(16,6,0x2c50c90c30c30f60c31430c3),(16,4,0x533333d33333d533),(16,12,0x3003036d4f3ef32fd3f56b3c7c3f5633bfc3f2ff003003),(16,4,0x3333f35335539333),(16,10,0x40b004010d82083c0300c0300c0300c1101403),(16,5,0x85a1084210ac210c421),(16,6,0x4b2c1043041d8104b34d05b),(16,4,0x331313d111111b3b),(16,6,0x2c10c104b041043041d8104b),(16,6,0xd8104b0c3043041041041041),(16,5,0x8421587610ac210ac21),(16,12,0xc3f5633bf2ff2ff00100100b01d01d00101b001023001001),(16,12,0x10010110010010010030010010364a33ef32fd3f56b3c7),(16,5,0x184611c421084210f423),(16,6,0x49041049041047041da0043),(16,6,0xd8104b34705b041241041041),(16,4,0x111119db19111911),(16,6,0x2c7347d8104b34905b059241),(16,5,0x3e4e739ced6adab3ad67),(16,6,0x49041049041d871c73471df),(16,5,0x7a43b0a4210842148761),(16,12,0x700100103632f5a356b3c7c3f563c3f2ff2ff00100100b),(16,4,0x111111191db19111),(16,11,0x2004008070020041b4a300201c0680700200403819),(16,6,0x612410410410412416c1049),(16,6,0x1c725d1d11d71f68013c705b),(16,5,0x9c4e7d9cf339ce789d29),(16,6,0xc31431432630c30c30f61c7),(16,6,0x1762431432430c31450c30c3),(16,5,0x394a59cee5296752ccf5),(16,6,0xc30c30f61c51551c77c5147),(16,5,0x18ca318c631946328e3d),(16,12,0x3632f5a356b3c7c3f3bfc3f2ff2ff007003005003007003),(16,5,0x39ee74a7a73a7a7b9ee7),(16,10,0xc0300c36fbc0701c1d01c0701c070240701c07),(16,5,0x18c6318c6518ca34d463),(16,12,0x3c75195633bfc3f2ff2ff01c003003007003003003005005),(16,12,0x56b3c7c3f5633bfc3f2ff2ff01c5174a33ef53932f51756b),(16,12,0x32fd3f56b3c75633bfc3f2ff2ff018d4f4a33efe3932fd3f),(16,12,0x100103632f5a356bc3f5633bfc3f2ff2ff018d4f4a33ef),(16,4,0x11111b1d11191117),(16,12,0x3bfc3f2ff2ff018d4f4a300100700d00700100100b001001),(16,12,0x100100100900100100100900100103632f5a33c7c3f563),(16,5,0x5bd210ad21084210a43d),(16,12,0x4a33ef00032fd3f56b3c7c3f5633bfc3f2ff2ffd4f3ef001),(2,12,0xd4f)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 560, 578, 776] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 560, 578, 776] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_560_578_776
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_560_578_1096

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  (29449572466050, [(30,0x1007000201a000046082001808400520020140410050080213000084820021204020450001112002044118010c040042802010902004140101044000c0500030122003400040c800103040800b00008148100051001014101005022101280040490)]),
  (3968024271363, [(16,0xe20000381001050800614101004c0040128020044090010240023401000c804002c0010052010014108005020081282800490)]),
  (75426935378948, [(10,0x40640001184010060401011080014208041024000944040050400414080204a0)]),
  (20436992393480, [(11,0x801840000ca008011100084408020d00000ac0200052020014410005040041280200490)]),
  (59760506833929, [(8,0xe400005840000d4000031082003400800b000101408200490)]),
  (21668522478605, [(10,0x162000118400804a008011101004408002c1040014400025028009282000490)]),
  (49587561740814, [(11,0x2001900010620010184080044080410822004090200d002003200002c1000814800204a0)]),
  (30561523672592, [(5,0x401082000ac000025200081408800490)]),
  (71577880810258, [(3,0x31100013040100520)]),
  (33217849230227, [(4,0x4004420080d0020030400084a0)]),
  (106653518416404, [(3,0x211080011481000490)]),
  (102086550241814, [(5,0x2012801004420002c808003040020520)]),
  (41369801961625, [(3,0x20010820043400400490)]),
  (81165045240478, [(3,0x119000801480002490)]),
  (30357635808672, [(5,0x95004004c00004c1010014800204a0)]),
  (14560518228271, [(3,0x8011100803200008520)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 22 [(16,11,0x2004058090020040080f002004018010020d80f64f),(16,11,0x6d93c0080101200c048010060040180100200c00801),(16,5,0x184213d423085e108c21),(16,12,0xc3fc3f5633bf2ff00100101b003007001003001001001003),(16,12,0x900100300100100f001001003001001036d3f31f56b3c7),(16,4,0x1371319311311117),(16,10,0x40101c0900403004010640100403004010dbef),(16,6,0x767810c7043043041043041),(16,4,0x131111b511151131),(16,6,0x410c10760411431410c10c1),(16,3,0x6592c927d64d),(16,6,0x1c1045041141076041143141),(16,4,0x5b51511117111151),(16,12,0xd0010010365ab5a331f56b3c7c3fc3f563c3f2ff001001),(16,5,0x85610842b985610b421),(16,6,0x4d0410c107604d2cb041741),(16,5,0x18461084610842798461),(16,12,0x51751731f56b3c7c3f3075633bfc3f2ff01c001003007001),(16,12,0xe39e17d3f31f56b3c7c3fc3f5633bfc3f2ff01c5173ef53d),(16,12,0x18d4f3ef5abd3f31f56b3c73075633bfc3f2ff018d4f3ef),(16,12,0x100100d0010010365ab5a331f56bc3f3075633bfc3f2ff),(16,5,0x843db84218dc2d0842d),(16,6,0x4104d0410c107604d34d041),(16,5,0x684611842318421fdc23),(16,12,0x65a33ef5a300631f56b3c7c3fc3f5633bfc3f2ff00100d),(7,11,0x3ef0016adf7dab)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 560, 578, 1096] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 560, 578, 1096] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_560_578_1096
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_560_578_1104

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  (109521215980035, [(27,0x3c00000e2000038402006080801808010508004140401050084013001004a00081208001481200510420044080110c0200424000904800141108010240014050008d004003201000b00000948000450810014100204a0)]),
  (49143480357892, [(10,0x40640040181080050210013000804480005082001404820050800414104004a0)]),
  (45100139849221, [(6,0x20520100111080042804010120202c02000508)]),
  (90415975435018, [(24,0x107000011a00040610040181000260200414080024a00003204020444002110800244100050a0400420820104820040900090120403402000c800102c00080520020142000850400114080024a0)]),
  (74548184658957, [(11,0x5880400608020112020044400410440104050004d000042c0000450820014080024a0)]),
  (74541988685328, [(9,0x10014040104c000411401004300040c80000948001050400814080024a0)]),
  (94962567512979, [(3,0x100114002034000084a0)]),
  (36559568390676, [(7,0x5208000c5000050900202c0100050800114090004a0)]),
  (32574243246233, [(3,0x2114040014200044a0)]),
  (13460699916442, [(6,0x1006400009110002320002052000814088004a0)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 21 [(24,11,0xe01c0380b01601c078070160240380700e02c0780700e0240380900e0d80f64f),(24,6,0xc10412c31c70410430410410f61c74c91c9),(24,6,0x4492410410430410410f60470c10410c10c1),(24,12,0x5ab5a331f56b3c7c3fc3f563c3f2ff001007003001001001003001001001001001001001),(24,10,0x4070040100401004010340901c07004010040101c0100401004070db2f),(24,12,0x3bfc3f2ff01c5173ef32f51751731f56b3c7c3f3075633bfc3f2ff01c007001001001007),(24,12,0x1005036d3f31f56b3c7c3f5633bfc3f2ff018d4f3ef32fe17d3f31f56b3c7c3fc3f563),(24,4,0x111715111111f95111517111),(24,12,0x700100700100100100100703632f5ab5a331f56bc3f3075633bfc3f2ff018d4f3ef001),(24,12,0xc3f5633bfc3f2ff00701300100100700100700100100100100100100b013007001001001),(16,12,0x3ef32f5ab3ef32f0065a33ef32f00631f56b3c7c3f)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 560, 578, 1104] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 560, 578, 1104] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_560_578_1104
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_560_578_1168

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  (14375495869068, [(17,0x2188000860808014040104a0020120808048100091404004440009104000c3000410a0000c1401010440404090011012000ac00040508)]),
  (85350264737945, [(8,0x27000101810004602002110280042090010141002c01000508)]),
  (92522457933978, [(5,0x384004050080411202002c00004508)]),
  (50282525135263, [(3,0x30480202c00020508)]),
  (44674975498532, [(4,0xd1000094200102c00020508)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 20 [(64,12,0x3003009009001005001001001001005001001003001001003001007001001003001036d3f31f56b3c7c3f5633bf2ff2ff0184a33ef32fe17d3f31f56b3c764f64f5633bf2ff2ff01c4a33ef32f51751731f56b3c75193075633bf2ff2ff01c),(50,12,0x4a33ef32f4a33ef32f006d3f31f56b3c7c3fc3f5633bf2ff2ff3ef32f5ab5a331f3c7c3fc3f5633bf2ff2ff0184a332f5ab5a331f56bc3fc3f5633bf2ff2ff0184a33ef003001005001)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 560, 578, 1168] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 560, 578, 1168] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_560_578_1168
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_560_578_1184

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  (47041791868290, [(23,0x201a00800620200184000460820018081005020201404100500802130000848102011400044480081104200430020109020041408010482404110003014000c048020c100401500010508)]),
  (4654034914058, [(6,0x24a0002110240042088010248003040080508)]),
  (84714771260044, [(5,0x4128000244201010240023040080540)]),
  (36394543090190, [(7,0x2001900001510008120880044800211102003040002508)]),
  (92601914535322, [(6,0x100640002120801044084010820013040008540)]),
  (20707011199278, [(3,0x1011108003040010540)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 20 [(24,12,0x56b3c7c3fc3f563c3f2ff2ff01c4a353d32f51751731f56b3c7c3f307563c3f2ff2ff01c),(24,12,0x10010010030010010365ab5a331f56b3c7c3f563c3f2ff2ff0184a3e3932f5ab5a331f),(24,11,0x5fe0625180100e0040080100201c0080100200c0380100201c0380100600400803),(24,12,0x3632f5ab5a331f3c7c3fc3f563c3f2ff2ff0184a332f5ab5a331f56b3c7307563c3f2ff),(24,4,0x11111115911b519119111511),(18,12,0x4a300032f5ab5a331f56b3c7c3fc3f563c3f2ff2ff001009001)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 560, 578, 1184] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 560, 578, 1184] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_560_578_1184
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_560_578_1216

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  (108614409272706, [(20,0x806800011820800602040140808050104014020084c000212040204500081104400428000309020041408010480404110003014000c048040c100081480010508)]),
  (3968099680771, [(12,0x4620080184001050804013001004a0008120820044082010822004091000c100401480004508)]),
  (67319682829321, [(3,0x39000083040080508)]),
  (57430593047306, [(3,0x811108003040800508)]),
  (100934320435469, [(3,0x201120000b040004508)]),
  (1535545744146, [(3,0x31100013040100520)]),
  (67758081028249, [(3,0x111080043042000520)]),
  (92610504609946, [(3,0x4019008003040020520)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 20 [(24,12,0x56b3c7c3fc3f3bfc3f2ff2ff01c3ef53d32f51751731f56b3c7c3f3073bfc3f2ff2ff01c),(24,12,0x10010010030010010365ab5a331f56b3c7c3f3bfc3f2ff2ff0183efe3932f5ab5a331f),(24,10,0xbfc18fbc010140300c0100403004010040300c010040901c0100c0100403),(24,12,0x3632f5ab5a331f56bc3f3073bfc3f2ff2ff0183ef32f5ab5a331f56b3c73073bfc3f2ff),(24,4,0x31111133311bd13113111311),(18,12,0x3ef00032f5ab5a331f56b3c7c3fc3f3bfc3f2ff2ff00100f003)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 560, 578, 1216] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 560, 578, 1216] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_560_578_1216
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_560_578_1282

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 17 [(17,12,0x5174a33ef53d32f51751731f56b3c7c3f3075633bfc3f2ff2ff)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 560, 578, 1282] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 560, 578, 1282] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_560_578_1282
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_560_578_1284

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 17 [(17,12,0xd4f4a33efe3932fe17d3f31f56b3c7c3fc3f5633bfc3f2ff2ff)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 560, 578, 1284] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 560, 578, 1284] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_560_578_1284
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_560_578_1288

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 15 [(19,12,0xd4f4a33ef0005ab4a33ef5ad008d3f31f56b3c7c3f5633bfc3f2ff2ff)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 560, 578, 1288] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 560, 578, 1288] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_560_578_1288
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_560_578_1296

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 15 [(19,12,0xd4f4a33ef32f5ab4a33ef32f008d3f31f56b3c73075633bfc3f2ff2ff)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 560, 578, 1296] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 560, 578, 1296] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_560_578_1296
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_560_578_1312

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 15 [(15,12,0x4a300032f5ab5a331f56bc3f3075633bfc3f2ff2ff)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 560, 578, 1312] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 560, 578, 1312] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_560_578_1312
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_560_578_1344

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 15 [(15,12,0x3ef00032f5ab5a331f3c7c3f3075633bfc3f2ff2ff)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 560, 578, 1344] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 560, 578, 1344] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_560_578_1344
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_560_578_2688

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 5 [(5,11,0x5a3946fbed2b2f)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 560, 578, 2688] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 560, 578, 2688] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_560_578_2688
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_560_578_2816

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 5 [(5,11,0x5ab946fbed6b2f)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 560, 578, 2816] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 560, 578, 2816] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_560_578_2816
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_560_578_3088

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 560, 578, 3088] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 560, 578, 3088] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_560_578_3088
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_560_578_3200

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 560, 578, 3200] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 560, 578, 3200] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_560_578_3200
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_560_578_3328

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 560, 578, 3328] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 560, 578, 3328] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_560_578_3328
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_560_580_770

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  (110675993968002, [(19,0x401c000806800011820800602040142008050104014020024820081140004448000910802044110010a02004108011024000c0500030122001240040448)]),
  (100185383240963, [(26,0xf000003a00000e2010018200086040009440010508004141001050100414021004a00801208200448080110800144100110c020042400090484004090005014008404802094000822800045084001240004448)]),
  (45635295851784, [(25,0x81c000806800009900040608000950002052008014400205009801208040448080911010044100030c0200428004109001041400050420404090008c10020a5010408a040014402005080801240800448)]),
  (55792363441034, [(22,0x107000011a00020604000980801054000052800044820021140008442000910404043000050a040042083010482004090081014002404a000c1000125000108a00401420800450)]),
  (101727928689035, [(13,0x20019000406100009810004508001140880045000810822004049000c1010022804005080101240004448)]),
  (26823313699853, [(11,0x5880004610008148002050800814020804480401110000b0400025080801140004448)]),
  (44639893989902, [(10,0x80064001018400405080101408200448002111000842410010420202280200450)]),
  (100640391210512, [(15,0x81a001006200081820200602080148000150210014048004480101090100420802094000822808004908001140010448)]),
  (72456938881939, [(12,0x8620004181004050800052804004420821082008412000901400240488009400082280080510)]),
  (90710549610644, [(7,0x3840800602010140804050100031400082282000510)]),
  (75719335199254, [(3,0x10140480030400028a0)]),
  (54817443059095, [(9,0x41880002508010140804050080210420203040008940000a280200450)]),
  (38058867173660, [(4,0xe0200091080083040108448)]),
  (109117134639519, [(6,0x800608080140410042410010420081420200450)]),
  (67156538799520, [(9,0x80190001060200414080205010004c1000425002005100021420200450)]),
  (1719380220193, [(3,0x211101002500100450)]),
  (75885169059878, [(6,0x1604002101408030400409404001240004448)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 32 [(16,10,0x4030040901401004010043681c286cc0f03c0f),(16,4,0x5391315111311151),(16,12,0x3009005005003003003036c3f2ff2eb8ab2072eb001001),(16,4,0x9f55333333935333),(16,13,0x2801404200901b141c63e8ab455b0fd28f0c3001800c00a009),(16,12,0x50098ac0058ac005009005005019005005005005009005),(16,12,0x70362072eb2070265075073ef00500900b0090050198ac),(16,5,0xdace73ad6739f673ece7),(16,12,0x7007036c3f2ff2eb00700701d00b00b01b00700700b00b),(16,5,0x6bee739dad39ced39da7),(16,13,0x3801c06ca8761fa51e186007007803401a007003801c01e00d),(16,5,0x7bee73bfe739cef39ee7),(16,11,0x40f41e83bef65f41d8f80700e03c0780700e01c07817),(16,10,0xc09014030140300c030daffbfeebbaeeb81c24),(16,4,0x99f5339333393533),(16,13,0x2803c00a003002800c00600301b2a1ca12507861800c006005),(16,6,0xe13c50c33c30c30c31430c3),(16,12,0xc3f2ff2ff01c2072eb2eb507da33ef32f50731f003003003),(16,6,0xc31c31450c31c50c50c30f6),(16,13,0x175aa1ca130c3001800c00a009003801c00a003001800c006003),(16,10,0x1405014050140501c0501c050140701c36baf1f),(16,10,0xbaeeb01409bb00901407014050241d0140701407),(16,12,0x5005005011005011005005011011036c3f2ff2ff01c2eb),(16,5,0x29671994b19ccb12ccb1),(16,13,0x2801400a00500880140220050028044022036543941e186005),(16,5,0x296258f4a58f7a5894b1),(16,12,0x31f3bf3bf307010c3f2ff2ff2eb2eb507da33ef32f50731f),(16,10,0x1c05014070140501407014070140501c070db2f),(16,13,0x861941c79e005004802400e007002801401200900a801400e005),(16,12,0x500700500700500500700703632f50731f00ca87c3f947),(16,5,0x39ca5bdfa5394a5394a5),(13,12,0x507507da33ef00032f50731f5073ef005017005)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 560, 580, 770] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 560, 580, 770] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_560_580_770
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_560_580_776

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  (5122877701506, [(30,0x460820018081005080401410100502020140410050090012800014808081140004448008110420043010010a008042408010502004120011024000c05000301220034008009200401500020520010141000850201013008004a02001241040448),(2,0x1007000201a00)]),
  (73855757026691, [(30,0xe8000038802006080021810200602080944001050200414040105008011280100480a0011404004482005104200440801109000241208010240014050021012002340002094000124800208a0040150010252010014110004908001140004448),(1,0x3c00)]),
  (71578049219588, [(27,0x81a0004064000118400206080401810004540020142080050220014048005008101104001440840909000142088010480014108008d00002304002094040024805008a0001141001050210013000204a00801240100448)]),
  (64891349149189, [(28,0x26800005900002620000980802052008014200805040201404080500840120240044400051028004280081090400414080104820040480c0d0010025000409204002282000540010148240051041014100084c00101140008448)]),
  (33175739072775, [(27,0x21c004006802001900080608200180810054000054101005020401404100500800928004048082011200024280005090001414002104800840900050140084049000940400228000452080014080044c00009280080450)]),
  (36908190676232, [(27,0x281c00080680000990004060802018082005100081402000ca00009140040448084111000244088010a0000c240041050001410810102402025000409200102281000540080148100051001014104004a00801240800448)]),
  (55781627595530, [(29,0x41c000046800101840002602004150002050400052804004808021140200448000910400844080050a0400420820104804041088010240024048100d0080030400049404002480800540002141000450202813000024a02001140800448)]),
  (9129394811149, [(27,0x1001a0000162000118400806020081480020508000928080048080111401104410401102001428080105008041202010422004052001012080b0402009200101481000510004141000250280092820004900801140008448)]),
  (35845185079822, [(24,0x800640004188004061000054200025010041280400450080112004044108010a0008424004108200841408010240803400800c100212280040540002148100051000812800084900101140040448)]),
  (74252110061072, [(13,0x4018800026100801480010450040108200134002008a0000948008050402014080044c00801242000450)]),
  (13069638474258, [(20,0x40620008182001060404014801005080041404100500800311001041080030140403400004c100802500008540040148200050400093000204900081140008448)]),
  (46068659291027, [(13,0x41810200430001108200240500090120203400800c1000824800208a004015000805100101240800450)]),
  (30639761179158, [(17,0x101c00004610008182008052001014080804a00041202020450040110402042400050240024052000c10000a28100054020014400204c0)]),
  (81205722125719, [(10,0x1062000210500084108080c100022500010920000a2800805024001300200450)]),
  (92625537149466, [(13,0x3900000e2000038080104480009110100420a004c1010024800048a000814800045100101300800490)]),
  (71065399200795, [(13,0x2001810004510001111010044110010c00014208801014000b040100940400148000251000094080804c0)]),
  (20464533645596, [(10,0x200604000944000450201010c0008304080092001022820005204001242000448)]),
  (65308333937055, [(13,0x40181020050200110c00804109000c1002024800028a0008144002050400213000904a00801140040448)]),
  (92436732513696, [(12,0x2620008140804043000110140013400040940040248020051020013008004a00801240010450)]),
  (39093804270114, [(6,0x8044400408a000414080204a00021240004448)]),
  (101849554977060, [(9,0x11810000d1000210c00083400400c1040022800205400081408c004a0)]),
  (5755938691110, [(3,0x34804002500010502)]),
  (38214631578535, [(5,0x1010c008025000405200011140008448)]),
  (12733857968808, [(5,0x100190002043000805020041241000450)]),
  (54167331817901, [(3,0x2010c000095020004a0)]),
  (30046149116206, [(6,0x404440400d0080030404005020021280200450)]),
  (48123250254257, [(3,0x58100011409000450)]),
  (61786342808756, [(3,0x814402001408040490)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 30 [(16,10,0xc210040502c05004010043683c266cc0f03c0f),(16,4,0x53513051111111b1),(16,6,0x412c1163045045041076041),(16,6,0x7604114f141140141041041),(16,6,0x410410419c1041045045041),(16,6,0x4504107604114f1411403c1),(16,3,0x63924927b24d),(16,6,0x8c71d11cb2cf1f6041143141),(16,6,0x1c73cb8c01c71c72c72cb3c7),(16,6,0x4704304105104b0410762c7),(16,12,0xc3f2ff00100100700300f001003000007001001001001001),(16,6,0xc30c31c30e10c51c50c30f6),(16,13,0x80d987f0c3001800c00a005002800000a007002801c006003),(16,3,0x2493cb24d349),(16,6,0x1c50c30f60410c50c0147041),(16,6,0x1471470c30c30c70c3b470c5),(16,12,0xd00500500f00500d00f00d036d3f003003003003005000),(16,6,0x1450053c514534d34d545161),(16,12,0x3001001001005001005001001001036d4f3ef00500500f),(16,3,0x74b1c9249279),(16,10,0x24330340d08c090340903409024090da0f08801),(16,6,0xd892493cd26324924924924d),(16,6,0x24924d27336f249349349249),(16,6,0x3430c3d8926f3cd27524f3c9),(16,6,0xc71c30c30cd0d50e31c3343),(16,6,0x2434435430c3d830c70cd0c3),(16,6,0xcf0c30cf0c30c30cf5430ed),(16,12,0x300302300301100301b003003003036c3f2ff003003009),(16,5,0x19e371a4e718c631c467),(16,13,0x3800c006023003800c01a003006800c00600301b30fe186003),(16,6,0xd830c33430cd1c70c30c30cd),(16,6,0xc30c31c30e51c33433430c3),(16,12,0x36d4f3ef32fd3f003003003003015003009007007003003),(16,6,0xc33431c30e51c33433430c3),(16,10,0x4010d82083c0300c1100c0300c1301c0300c03),(16,6,0x4104104106706f0453c1141),(16,11,0x203c008010020db278010020140780500201400837),(16,6,0xc10c10410410550438414cf),(16,6,0x5c144b04b0410760417433c1),(16,5,0x58e2118421084210ac23),(16,10,0x2c0300c170140b00c0500c0300c36bfeff00401),(16,5,0x18ca528ca388c6318c63),(16,13,0x802c00200300b800400a00b000801400200100080d987f0c3),(16,6,0xf60410c50c1143041041041),(16,6,0xc30c30cb0c394b14b0c50c3),(16,12,0x3036da33ef32fd3f003003003003005003005003015003),(16,5,0x18c631d463bc4b119463),(16,6,0x141041da00c31430c30d10c3),(16,6,0x69041041041067069045041),(16,6,0x45041141041d810453c5045),(16,6,0x3c504504b04104104104b2e3),(16,6,0x2cf2e32d12cf2cb3cfd81045),(16,6,0xd8b2cb3cf2e32cb8d12cb3cb),(16,6,0x410412c12f104d0412c1041),(16,12,0xc3fe63c3f2ff2ff00100100b01100d001029001001001001),(16,6,0x2cd2cb14594514b14500f376),(16,12,0x3632fd3fe6b00b00500f00500500b00500b00d005005005),(16,6,0x34d34dcc51631453c514d3cd),(16,12,0xd02500d036da300500500f00500500d005029005005005),(16,6,0x14514d34d373145945151145),(16,6,0x41141041da015114514da4d),(16,5,0x9421084210843f08425),(16,6,0x1c71451c514d547d810454c5),(16,5,0x29665294e5394ad3b5a7),(16,6,0x1d97591c71dd1c78d9647d8d),(16,6,0x41d991c775965f1c76471d9),(16,5,0x8421084e138433086a1),(16,12,0x9009007036c3f2ff2ff001001007013013001015001001),(16,5,0x394a549e69394a529ca5),(16,12,0x1001005001001001036c3f009005007005005007005005),(16,3,0x349249279a4d),(16,12,0x501b00500500d01500d03632fd3fe6b00100101b005005),(16,5,0x2b4a5294ad6b5b5295b9),(16,10,0x1401004050040101401004010dbef0140505405),(16,6,0x9450450410410410410411c1),(16,12,0x5029005005009005005009009009036c3f2ff2ff01c001),(16,6,0x145145253a45245149253267),(16,13,0x2807c012005002802400a005004802401203654b9466186009),(16,6,0x2456c5149adf14914524925f),(16,12,0xd3fe6bed7c3fd13d0fc3f2ff2ff01c517da33ef53932f517),(16,12,0x700700b00b017007036c3f2ff2ff018d4fda33efe3932f),(16,5,0x39d67c9ceb3ad713dcf1),(16,13,0x3801c02e007003802c01600f00380da18600b003801c022017),(16,6,0x1cf5c71cb1e31c72c72cf1d7),(16,6,0x2df1df1c77c71cb2df1f62c7),(16,12,0x32fd3f00b00700700b01f00700700b00702500700700b007),(16,12,0x301100700300b000003003036c3f2ff2ff018d4fda33ef),(16,6,0x4610c70c70c30c30c31c30e1),(16,12,0x1100f00f00f01100f00f03632fd3fe6bc3fe63003003007),(16,6,0x54f3df85554f3cf54f3df3d1),(16,12,0x300b003003003036c3f2ff2ff018d4fda300f01100f00f),(16,5,0x39ce318c6319c63b8e27),(16,12,0xd00100100b001001001036c3fe63003003007011017003),(16,3,0x679249279649),(16,12,0xd01100d01100d00d00d01500d03632fd3f00100100300d),(16,5,0x8b6adac731ab5b1ab5b7),(16,12,0x501101701703632f3bf3bf00cc3f2ff2ffd4f3ef00d011),(16,5,0x294a58e631e94b729625),(16,13,0x680d865ed3f00530fe186d0f1e7801400a00500e8014032021),(16,5,0x2b5ade94b7694af295af),(16,12,0x3632fd3f00ad4f3d700500f00500d00500f021005005005),(16,5,0x6b5b5297ed297652b6ad),(16,12,0x32fd3fd4f3ef00501500500d00501501f005005005005),(4,12,0xd4fda33ef)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 560, 580, 776] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 560, 580, 776] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_560_580_776
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_560_580_1096

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  (47454050205058, [(28,0x1007000201a0000460820018080205400401420100504020140410050080213000084820005202080450001112060043010010a008042408010500044090003014000c048800d00200248002052040014401005020201280800490)]),
  (12199320705539, [(30,0x2007000801a000046201001820000e040801808010508006141001050100414021004c004012802004820201202800450200510420044080110c020042410010240014050008d004003201000b00001248010052004014108005020081282800490)]),
  (74327365030916, [(25,0x81c000206800101900004610040181000454004014108005011001300400482020112004044200090c00024280401090001420840105001040900050120082501000920050228040050400414080204a0)]),
  (21459968927237, [(23,0x9a0000164000098800205200801420080504020140408050080413000204a000412080014501001110800428008109002042090010502004048080b0001024810008a00101482000510)]),
  (21536512160008, [(29,0x881c0020068008018400c0608080180802052001014202005010081402000ca0080120820048081011202004440021102200428000309001041400050421004090020d000403040002b0002025008008a0800148090051040014100104a0)]),
  (6928060494861, [(26,0x4007000009a00401620001184002052000814200804a000212080804480801110100442040110410044080050c00414280801050004410a0010120023040010b00001250000492040014408005028001282000490)]),
  (30271621768720, [(25,0x81a000026100081808010540080148080050810014040184c00401280200480804114010043004010a010042088010240404048004d000103200002b00008250002092000822800025200281408800490)]),
  (9019860346001, [(10,0x40064000098100104820009050020410800901440025000028a00009408020490)]),
  (72677392616210, [(10,0x10050080031100014410041042000c0520010120013400020c108002280008490)]),
  (32118337602451, [(23,0x2190000861000418104004c0001120200845010011204004421001104008430000909000241400090140203400800c108002c0002094080024810008a010014400805020021280040490)]),
  (89885915891860, [(16,0x80070008018808006020101404000c50002110808044080030500024050041012000b04002092000822800065200009441000490)]),
  (100987038614038, [(11,0x801a00400640008182010044204011040084140002c8080030400108a00081480200502)]),
  (109240777217431, [(12,0x10608000330010043000090828004090280c100022500200920000a28004052001014080804a0)]),
  (22257866517914, [(8,0x86020401404010448000911000130400048a00041408800490)]),
  (20466681129244, [(7,0x801810200444100104200832000408a08001481000490)]),
  (53127842665118, [(6,0x4640080108208034002005204001280002490)]),
  (82179099533727, [(9,0x200182001054000110c04003040080b0002025020005100041280008490)]),
  (30911686743456, [(4,0x80420804094008014400204a0)]),
  (12686197850658, [(3,0x2111000414080204a0)]),
  (79732480378918, [(3,0x1011100082500004502)]),
  (91313524745643, [(3,0x21402000a500200490)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 22 [(16,11,0x2a00c018010020340a81d00200400836c9f93c0f64f),(16,5,0x87e368461084630843d),(16,10,0x340d06c1104c110540d0340f03c0d03c0d0daff),(16,13,0x61fb0fe186015006803c01a00f006803401a00d008803401a00f),(16,6,0x4104b2c30c104d2cb041076),(16,6,0x34f3760410cb0c1041041043),(16,6,0x36934b2cd2cb2cb2cd2cd2cb),(16,12,0xb00b00300300d036d3f31f00b00b00b02100f00d00d00b),(16,4,0xd3333333bbb333bd),(16,10,0xc0d034130440300c0d0dbef00c030342100c03),(16,5,0x18c6318c6318c738cc63),(16,6,0x9450c104504b0410767830cd),(16,3,0x26ba5924b249),(16,6,0xc30c52450c30c51490c3176),(16,6,0x410760c31431430c30c30c3),(16,6,0x410490410412cb241063049),(16,12,0x1001036c3fc3fe63c3f2ff00100101300b009001013001),(16,4,0x113111b5331151b0),(16,12,0x1300b036eabea331fe6b001001003005003001005001001),(16,5,0x9a5299a52b5a569ca529),(16,6,0x7c1241041d894cb249261249),(16,5,0x842108c210853318c21),(16,12,0x500500500f00500f005036c3f2ff01c001003009001003),(16,5,0x2b5ad294ad2b5a5d9665),(16,13,0x2801400a00b002803c00a03654bb0fd2af0c3002801400a005),(16,6,0x14d2cb14514b14d16714b145),(16,11,0x1604c0c80b0160640980b06d45e8bb1f00a01405819),(16,5,0x5df6b5ee6b5ce6bdad6b),(16,12,0xd3f31fe6bed7c3fc3fd13d0fc3f2ff01c5173ef01701300b),(16,12,0x13007007007009009013007036c3f2ff018d4f3efe39e17),(16,5,0x9cea739ce739d274ce69),(16,13,0x580040020010038004016001000800406cc3f861802400e007),(16,5,0x9d7309c21084e10856b),(16,6,0x2492cb2612498c92494cbd81),(16,12,0x36d3f31f00900900b009013009009009009009013009009),(16,5,0x3a4e95ad2b39ce74a667),(16,12,0xc3f2ff018d4f3ef00900700900901300900700700700700b),(16,6,0x1c91c755724d1c71c90151f6),(16,12,0xe6bc3fc3fe6300900700700d01d00d00700700700700d007),(16,12,0x15017009019009009019009009009015015036eabea331f),(16,6,0xd895d5249249249649249549),(16,5,0x18c7db8c6368db7e8c6d),(16,12,0x3bf30700ec3f2ff00301700d017003003003003003003003),(16,12,0x9013011009013009019009009009011011036cff31f3bf),(16,12,0xd0f0170130130153d00093d0009009013009009009013009),(16,13,0x5802c026019005802c03201300580d9a7e31f00430fd87f0c3),(16,10,0x2c15f600b02c15f601302c0b04c1302c0b02c0b),(16,13,0x2c1c7deead003440c63ed531f7b9b5a8631f005353c7b000b),(3,10,0x3ef)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 560, 580, 1096] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 560, 580, 1096] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_560_580_1096
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_560_580_1104

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  (47591069728130, [(24,0x1007000201a000046082001808400520040140808050104014020084c0020114000444808010c0080428020109008042080090480044090003014000c048800d00200248001050804014080804a0)]),
  (108971460166147, [(27,0x3c00000e8000038802006100801820200602004142001050100414021004c00401280080480a00510420044080110c0200424000904820040900050140023401000c804002c00004920000948000450810014100204a0)]),
  (47299154716165, [(20,0x106800005900002620000984000260200814802005080201404080500804130000448210011100014408081090200412040101201024810008a00041482000508)]),
  (94264652008074, [(27,0x401c000046800101840020604000980801050800414080084c000052800044820021140020444002110800244100050a04004208201048040410880102402040500090120403400004940400248000850404114080024a0)]),
  (70699893961741, [(15,0x588002052000052800024808201120200444040110404042820010120042c00800920001142000450420014080024a0)]),
  (109711328388624, [(23,0x81a001006200009840020608080180820052010014080805010041300200480804114010043020010a0040424040108220040902010140404048040c8000825000208a000094800a0502)]),
  (102272190272657, [(17,0x100190000260401014204004a00041208008480a00111080044200050c00084208081042400409000901440024820008a00011420002502)]),
  (55085206571794, [(22,0x406200041810008602040148010050800414041005008041208080480800311000144100810a0400412004104200140900030148004048002b0008025020008a00081480008508)]),
  (72409603937687, [(5,0x210480084108008940000a280080502)]),
  (31406012145817, [(15,0x9c0004060400215000014a0002114000844800111080084410020c8000424810208a0800148100050880014080044a0)]),
  (73932628107679, [(4,0x800640002050400214080104a0)]),
  (26474624824736, [(10,0x20070008018204004c010011200804408021090002410804094000214200204a0)]),
  (18520068144291, [(5,0x590000144400410424013200002520)]),
  (45849887775017, [(9,0x3a00010482002114000243000050820012c0008094080014200044a0)]),
  (65200090058155, [(5,0x4019004004a0000294000814220004a0)]),
  (79740983848111, [(3,0x2012080803200008520)]),
  (107054772751933, [(3,0x20011202002501000502)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 21 [(16,11,0x20040380700e0040080100201c008010020d80f64f),(16,6,0x1f60415491c11c10410471c9),(16,4,0x7373797733373733),(16,6,0x570410760c35430c31c31c3),(16,5,0x9842108f630a52318421),(16,12,0x7000001001036c3fc3fe63c3f2ff00100101d003003001),(16,3,0x2497d9fdb249),(16,12,0x100100103632feabea331fe6b001001003003007001013),(16,3,0x25f64fed924f),(16,12,0xd00b00b00b036c3f2ff01c001003003001007001001001),(16,5,0x6ad6b6b56b9b5b35ad71),(16,13,0x8801c00e00701b2a5d87e957861804c01600d005803401600b),(16,6,0x1c72c71c72e11c71cb1cb1c7),(16,12,0xc3f2ff01c5173ef32f51751731f00700700b00b00700700b),(16,12,0x36c3f2ff018d4f3ef32fe17d3f31fe6bed7c3fc3fd13d0f),(16,5,0x695b3995e5695a56b5a5),(16,13,0x800406cc3f861804c00a005002803400a005002801400a005),(16,4,0x11959159511111d1),(16,6,0x6cf3cf3cfd8104514d041141),(16,5,0x7bdef7dfaf7ddefbedf7),(16,12,0x900301b00300f003003009036d3f31f01701b00f01700f),(16,5,0x1bc6918c6378f6948c63),(16,12,0x500b00500f00000b005036c3f2ff018d4f3ef003003003),(16,5,0x794ab294b32ad659bcab),(16,12,0x300300b03632feabea331fe6bc3fc3fe63013005005005),(16,5,0x18c7f1af3318c6b1ac79),(16,12,0xcff31f3bf3bf30700ec3f2ff00301900300301300300b003),(16,13,0x6a98fbc65ed4318f8029a9e32f69f8c7c010c3f61fc30da1e32f),(10,13,0x1f78cbd60e3ef197801a20631f)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 560, 580, 1104] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 560, 580, 1104] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_560_580_1104
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_560_580_1168

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  (47591066582146, [(17,0x2001c0008068010018808006020401408080501002130020043002010a008042088010502004120011024000c0500030122002480100540)]),
  (100415834785155, [(25,0x3c00000e8000038800086040801808002510004142001050100414021004c00011280080480a001140800444200510420044080090480014050021012008250000492000822801005400409480004508)]),
  (38743588242949, [(20,0x26800005900002620000980820050802014040805008041208400444000510280042810010500084120003024100404804092040022820005400101482040508)]),
  (105884266378253, [(4,0x461004011082002480004540)]),
  (92016063325712, [(15,0x984020060210014080104c0042128020048080411408004280401082200409010101200825000208a000094800a0502)]),
  (45999940338579, [(10,0x1482100112040044208010c0008420800905000841202208a00401500800502)]),
  (100901038600726, [(3,0x801a000042280200502)]),
  (84182036000921, [(9,0x9c00040604000528000844108010c080042090010140042482000508)]),
  (92522457926170, [(3,0x38400012280008540)]),
  (99597083093276, [(9,0x8018100045020009108040430100104200424800408a00021500800520)]),
  (47716147892639, [(9,0x4018100104c0000520240044800110c00804108080920000a280020508)]),
  (74857431414176, [(12,0x200610080182002051010011201004300401050002410800302401025000809200102280008508)]),
  (19575706229025, [(12,0x400680100181000848220010c0004420a001050040412200104210025000108a00801420100502)]),
  (65291045460903, [(3,0x8010a00802500002508)]),
  (10465797091625, [(3,0x211400202480800508)]),
  (75364165682603, [(3,0x50821002280004508)]),
  (47352781610552, [(3,0x38200042500002502)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 20 [(24,11,0xca00272800901202c0480901794005e500160240580b0320272800906cbfd7f81c),(24,13,0x3281940ca0019004802403201900c8024ca000901b193ca32517861994001a6500048064012650),(24,11,0x5fe06327e4f7decbe8bd1763f9400ce5004206404e50ca00272800901206404e50),(24,10,0xc0300c0300c0300c0500c030540300c030541f014030540500c030daff),(24,13,0x7801402a01d002803c00a00f002803c00a00500a801401e00501b30fe186003001801402e015),(24,6,0xc30d76d95c35d70c3d8f1455cf157145155),(24,13,0x1b0bfc5fe0186d18fbe3d6d3f18f800c00600300b8064006003001800c0060030018064006017),(24,5,0x4cc6348c63194631cc639a4a398063),(24,12,0xb00b0050030130050030030362ff2ff018da332feabd3f31fe6bc3fc3fe63003003005),(24,12,0x1036c3fc3fe6300300300501101300300301300300300300300500300b00300b003003),(24,5,0x9c611842308ca319c63084210cc21),(24,13,0x69f8c7c010c3f61fc30da1e3cf197b3fc63e3bf1df8c1c0202ff17f8fbc65eeab69f8c7c002001),(17,12,0xda33ef32fda33ef32f006d3f31f3ef32fd3f31f0083d732f)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 560, 580, 1168] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 560, 580, 1168] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_560_580_1168
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_560_580_1184

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  (93083858058626, [(22,0x8068020018808006100011820800602040140808050104014020084c000052020804500011120020441020109020041408010480044090003014000c048020c100401500010508)]),
  (79256569348360, [(20,0x207000201a000025400801440020504009140802050088012020024500101120200444000910800844080410500014108010c10000a4810005404001440200508)]),
  (111360353874189, [(14,0x401620001184008060200414040024c0000528010044102010488004048002c1008124800045404001440048508)]),
  (35844782426638, [(5,0x200190002048200410822003040080540)]),
  (4250554115600, [(5,0x80180804042404010820012480800540)]),
  (19680380748691, [(9,0x4181000148200030c00084208009014200304002092004015000c0510)]),
  (41850993033364, [(3,0x5090000a482000510)]),
  (54815075909015, [(3,0x110900803040010920)]),
  (71228364164248, [(4,0x4048204010c0000b040400508)]),
  (9147377619614, [(4,0x464008010820203040002508)]),
  (30124003266975, [(5,0x401810000c8201010900202480020508)]),
  (39673059325344, [(4,0x8042080110140202480008508)]),
  (10706323648809, [(3,0x1010c00202480800508)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 20 [(24,12,0xe6bed7c3fc3fd13c3f2ff2ff01c5fba7932f51751731f5db5d7c3f957e63c3f2ff2ff01c),(24,12,0x5003019015017003005003000017005036c3fe63c3f2ff2ff018da3e3932fe17d3f31f),(24,12,0x1001001036eabd3f31fe6b003003005005015005003003005003005005015003003003),(24,5,0xcc2108461084b10846308e2198423),(24,12,0x500b00300300300500300b00d00b00300500300000b005036c3fe63c3f2ff2ff018da3),(24,12,0xc3fc3fe63c3f2ff2ff018da332feabd3f31fe6b00300300500500b005003003005003005),(24,6,0x2c90c31431452c30c31432c924314300b176),(24,12,0x100100300300100300b00100700100100300100100103632feabea331f003003005005),(24,12,0x503632fd3f31f00ac3fc3fe63c3f2ff2ff001007001001001001001001001001005007),(24,4,0x553335355b333353bfb3530b),(11,12,0xda300032feabea331fe6b3d7003005)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 560, 580, 1184] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 560, 580, 1184] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_560_580_1184
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_560_580_1216

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  (49103342419330, [(24,0x1007000201a0080062020018408006020401420100504040140808050104014020084c000052020204500081104400428000309020041408010480044090003014000c0488009204001440010508)]),
  (20910884038149, [(20,0x26800005900002602080142008050402014040805008041300010482100111000144080810904004140801048200404804092000822800405208001442040508)]),
  (38739331582602, [(25,0x11a000406100081810002602004142001050200213000014a000112084004808081110008442000910400844080050a002042410010820804120101042200409000901280030410009202001420004502)]),
  (97086029738253, [(11,0x5880400608200140210045002011202004140801014080b0402009200011420002502)]),
  (12679460791824, [(23,0xa1a0010062000098400206080801808800508080141040050210014040084c004212802004808041140100428010109010042088010240404048010c1000824800208a000094800a0502)]),
  (2308640049938, [(14,0x1060400414041005008041208080480800311000144110010480104108005024000c050020c104002280008508)]),
  (46068659979155, [(15,0x4190001060402014080014a0100112040044210011040084408021082002414000901420030400209204082280080510)]),
  (59649337379348, [(7,0x520808044202011020104140009014000b040020520)]),
  (39431630754326, [(16,0x40700100184010054000814020204820041202020450040112000244100410420014092400c1000422800085202001440800502)]),
  (98797883004311, [(9,0x10011080084140021048008410a00101400424800028a00011440080502)]),
  (89311969727002, [(7,0x40190001054000091100084120004c101002480020520)]),
  (29262774151452, [(7,0x3840200604000910800840500408a08021480008508)]),
  (79518267806366, [(10,0x4604002114000844400811042004208080c1000222802005200009420004502)]),
  (86016518594975, [(7,0x1001c00800640100112040030400028a08001420008502)]),
  (88047275949472, [(3,0x52800102280008508)]),
  (29943069933870, [(3,0x1019008003040400508)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 20 [(16,12,0x19013011009009013013011009013009036c3f2ff2ff01c),(16,5,0x8a769ca5294a5298a531),(16,12,0x500700500500500700503632f51751731f5db5d7c3f957),(16,4,0x7555955557755555),(16,12,0xd3f31fe6bed7c3fc3fd0fc3f2ff2ff01c3ef00501b007005),(16,12,0x1900300300b00b00b003036c3f2ff2ff0183efe3932fe17),(16,5,0x58c6318c7d1af3b1ac63),(16,12,0x3001001005001001005001001001036c3f01b003003017),(16,3,0x24d24926b259),(16,12,0x5005005005007005005005007005036eabd3f31fe6b001),(16,5,0xf9ca729567294a539ca5),(16,12,0x300300d00300301101100d003036c3f2ff2ff0183ef005),(16,5,0x1c5a31b4631b4718b5ad),(16,12,0xd00100300100100d001001013001001001036c3f011003),(16,12,0xe6b00100100100100d00100100100100100100d003001001),(16,12,0x3003011000017003036c3f2ff2ff0183ef32feabd3f31f),(16,5,0x18d231a5234a477c8c69),(16,12,0x900f00903632feabea331fe6bc3fc3f011003003009017),(16,5,0x8a52f4a6afcbd294beb1),(16,12,0x31f3bf3bf307010c3f2ff2ff009015009009009009009009),(16,12,0xd00b00d00b00d00900900d00b00b00900b00903632fcff),(16,12,0xc3fa8f00900d00900901100900900900b00900900b009009),(16,12,0x500500500500700500500500700503632fd3f31f008c3f),(16,5,0x394b529527294a5394a5),(9,12,0x3ef00032feabea331fe6b005)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 560, 580, 1216] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 560, 580, 1216] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_560_580_1216
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_560_580_1282

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 17 [(31,13,0x145db463ef0000cbca2e51718f945c7de53d197945c63e00c54bb0fd2af0c31e7a9e465e51718f8efc77e30700830fc5fe2ff)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 560, 580, 1282] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 560, 580, 1282] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_560_580_1282
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_560_580_1284

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 17 [(17,12,0xd4fda33efe3932fe17d3f31fe6bed7c3fc3fd13d0fc3f2ff2ff)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 560, 580, 1284] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 560, 580, 1284] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_560_580_1284
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_560_580_1288

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  (17923338776845, [(17,0x1001880004610020180802052000814200014a02001202200444004110410044080050a02004140201048080410a001012000b040204920)]),
  (28476473246611, [(8,0x20501100130000148208010c000442080090142203040020920)]),
  (47665039054231, [(4,0x268000091400203040010920)]),
  (66237287968154, [(4,0x451002014020013040020920)]),
  (38920054870431, [(4,0x4042400090244003040080920)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 15 [(16,13,0x1b34fc63e00a61fc30c79ed0f67f8c7c77e3bf00630fc5fe2ff),(16,4,0x3151113193111931),(16,12,0xd3f31f00ad4f3d7005001001001001007001003007003001),(14,12,0xd4fda33ef000b07da33efead008d3f31fd4f3efe6d)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 560, 580, 1288] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 560, 580, 1288] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_560_580_1288
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_560_580_1296

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 15 [(35,13,0x353db463ef197ac1db463ef1978021a7e31f6a78fbc65ed3f18f8029a9e3d7197b4fc63e00a61fc30c79e32f67f8c7c77e30700630fc5fe2ff)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 560, 580, 1296] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 560, 580, 1296] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_560_580_1296
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_560_580_1312

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  (47848940414469, [(17,0x9a00001640000980820052002014040805008011208400444080110400144080810c00204241001050200412080101200430410008a0)]),
  (19901318213006, [(7,0x1018400015022001140020442004108220030400808a0)]),
  (37272582423443, [(6,0x4004c00021280008480800901420030410008a0)]),
  (46020058195351, [(3,0x2104202030400028a0)]),
  (22115635664288, [(3,0x8144000130400408a0)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 15 [(16,12,0x100700000500103632fcff31f3bf3bf307010c3f2ff2ff),(16,3,0x64da6b2c9259),(16,12,0x32feabea331fe6bc3fc3fe633cf001001003001001009),(2,12,0xda3)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 560, 580, 1312] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 560, 580, 1312] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_560_580_1312
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_560_580_1344

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  (108871805871621, [(21,0x841a0000164000098800026100009808020520080142008050102014020104c000112084004440005102800428008109040041408010482004048010c1001024810008a0)]),
  (35515499655437, [(9,0x93000024a0200120210044204011040014300201042000b040004920)]),
  (63881299659538, [(7,0x2012020014410041042001409000301400830420008a0)]),
  (63660845859731, [(10,0x805020005280400448100110820043000210820024050080c1000824810208a0)]),
  (100458820538902, [(3,0x50242003040080920)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 15 [(16,12,0x100100500500500103632fcff31f3bf30700cc3f2ff2ff),(16,3,0x3c93cde7d3cf),(16,12,0x900700103632fd3f31f00ac3fc3fe63001001001001001),(16,3,0x2d965b2c9e4b),(16,12,0x3ef00032feabea331fa97001001001001001001007001)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 560, 580, 1344] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 560, 580, 1344] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_560_580_1344
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_560_580_2208

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 9 [(9,12,0xd0f3cf00032fcff31f3bf3bf307)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 560, 580, 2208] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 560, 580, 2208] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_560_580_2208
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_560_580_2336

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 6 [(6,12,0xd4f3d700032fd3f31f)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 560, 580, 2336] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 560, 580, 2336] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_560_580_2336
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_560_580_2368

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 6 [(6,12,0xd533efe6d32fd4331f)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 560, 580, 2368] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 560, 580, 2368] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_560_580_2368
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_560_580_2816

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 5 [(5,12,0xb07da33efead32f)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 560, 580, 2816] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 560, 580, 2816] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_560_580_2816
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_560_580_3088

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 560, 580, 3088] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 560, 580, 3088] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_560_580_3088
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_560_580_3200

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 560, 580, 3200] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 560, 580, 3200] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_560_580_3200
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_560_580_3328

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 560, 580, 3328] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 560, 580, 3328] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_560_580_3328
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_560_584_770

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  (108614409665922, [(29,0x401c0008068000118208006020801440100502020140410050090012800084810081140004448000910802044108010c0400428020109020041409010442004108003014000c048040c10010228010054000814800105082101280840490)]),
  (100789499036931, [(27,0x3c00000e201001820008604004150000251000414020044a00005204800450080112020044220051040044240005044400409000501400840480609400082280800540040948000450840013010004908001140002442)]),
  (22100487214084, [(30,0x40640001184002060804018100045400003440080508200140880050120014020104810101140080448010110801044100090a010042400050820104110005012100310002094001023005008a001094404004c000812802004900101140400442),(1,0x81a00)]),
  (103376403080709, [(28,0x268000059000026200009808020520080142008050402014020204a00041204200450000310402043020010a00204241001050008410880101202025010008c04002280840520800144004050800213000c04504201110008442)]),
  (2389220491527, [(26,0x87003001a00800610220182010054004014401005010009280400481020112020044200090a000142400210240014048200c1040025000028c02002280008520084144000850800413000024a00201140200442)]),
  (2455313648394, [(25,0x41c0000468001018400026020041500020504000928002044400091040014281001082000c11010104220040900090128003102000c1000125002008c0020148008050802013000024a02001140800444)]),
  (98007095909004, [(29,0x81a000026402001820008602008150001052008014082005010041280080481000912000244100030c00104280003050040411000304204040900810120803100004c10004230008451001014204004a000112400404500091110020442)]),
  (5727780718861, [(30,0x4007001001a000016200011840080602008148008050400814080205008005280004450020112010044100050a0080411020104220040520010120013100202c1080025000808c0001150100051000214220004c080092820004900801140002444)]),
  (11106265377294, [(21,0x2001900010620010142000150400054080015010003204800450002111000842401410822004090140c4020030400808a0010150002052080013000204a00801140040442)]),
  (100105667782160, [(18,0x10062000098400206080801480800508000540810042404010820404140100c4000825000208c0008228000252080014200044c02001240020442)]),
  (49710523646867, [(20,0x86400021840010604210142008044200210c000242408010820084050800c1000825000048c04002280100540100144008050800212800404900801110200442)]),
  (45904746138132, [(19,0x2001c00200620010140808044208010c000142400030500024050040c4020025002008c0008148200051020014200204a040012400204500801110080442)]),
  (75719737852438, [(7,0x8182008052001014040204810005024000a300800540)]),
  (101190046081176, [(13,0x1001820080508001112000143004010508004090040c40000b04008094001022800045082001300040444)]),
  (91526025522586, [(11,0x40190008052002014020024440100c4000130400048a000814800105080101300800490)]),
  (103545783474460, [(9,0x8018102004440020c400102300008540a0014808005082001280040442)]),
  (109117134639519, [(7,0x4018104004141000c4008023000085400081440040490)]),
  (39695070991776, [(12,0x20070008018200025400081408040430000302401025000088a000214802005100801240102444)]),
  (2269136034081, [(11,0x1001810008444040094001023000108a0200150001052008014210004900401140400444)]),
  (15396059536422, [(4,0x4044400105080801240020442)]),
  (23969513278891, [(3,0x8018100801240800444)]),
  (21551114294452, [(3,0x100111020014200084a0)]),
  (97641278185789, [(3,0x4010c02002501000450)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 30 [(16,6,0x9c30cd1453430c30f6a0f3cf),(16,5,0xb94a328c6d1cca518c63),(16,6,0x24514544514d145345255176),(16,10,0xc030da070240501411014050140d0141101405),(16,6,0x1c72430c30e70c71c34c70c3),(16,6,0x147149545d891c70c90c3007),(16,3,0xb7fb6fb6dbed),(16,6,0xc71c34470c30c3d891451c5),(16,5,0x39c6918ce73c52318fe3),(16,12,0x285075073ef4f532f50757b3c7c3f3075733bfc3f2ff009),(16,10,0x340f034250540d0340d0540d0340d03c0d0da07),(16,6,0x3cbd8f34d3cf36934d54d3cd),(16,5,0x5b5eb6bdabaadb75b56d),(16,6,0x2c71cd3c7d8b2cd3cb3552cb),(16,6,0x3550071c71c71c73651c71c7),(16,6,0x1c71c75471cd3c7d8b1c71cb),(16,5,0x39cef6d4e73b4e739db5),(16,6,0x1c79571c71c72c71e35c7da3),(16,12,0x36c3f2ff00b00700700700b023025007007007017007007),(16,6,0x1c71c76e55471c75471db547),(16,13,0x1b0f1d87e307869808c00e00700a805400e023003801c00e023),(16,5,0x39cef5d4fb39d773ede7),(16,12,0x5073efdf532f50700b00700701b01500700b00700700700f),(16,11,0xa02c0280501a0140280b0160240780506c81c11507),(16,10,0x81c090140503c050140502c05014050140901405),(16,6,0xc31c39435c70cb0c70c30f6),(16,6,0xc30f60c71c32430c03c7243),(16,6,0x1d12430c31e50c31c70cb0c7),(16,12,0x5003007003003003036c3f003007007003009003003007),(16,5,0x38ce5294631947118ce3),(16,6,0x2471c72cb1c93c7d83145145),(16,6,0x1c72651c91c73491c71c724b),(16,12,0x300302d0050030050030070030030030363c7c3f307009),(16,4,0x353337375553333b),(16,11,0x26004008010060040083640e08103d07a0efbd97d07),(16,5,0x784600d42108423e8421),(16,6,0x410414c10410c1076041343),(16,5,0x87a398461084210843d),(16,6,0x410650410415410410c1076),(16,10,0x4010daff004010540303c0100c010540100401),(16,5,0x84210843d086a598423),(16,6,0x34d34d3c5d810451450430d3),(16,6,0x34515314514d145165145145),(16,11,0xa04c0180f00600c0183678f4258380f00a01402805),(16,6,0xcf0c34c51430c30e50c38c5),(16,11,0xa0140680501a0340780506cfbd97d0700601401803),(16,6,0x1613454c514534514574514d),(16,11,0x200405801002004048010020d903820a0e01402813),(16,6,0x34f24154004f041041049ac1),(16,6,0x14514534514d14d24f176041),(16,6,0x7624514f14514d145145245),(16,5,0x84210c4210862108621),(16,12,0xb00f005036c3f2ff00100101100f00f00101500100f001),(16,4,0xb555b555b5555dbb),(16,12,0x103632f5075cb3c7c3f30700b00500500500500b005005),(16,4,0x11111b11d1b11191),(16,6,0x14b2cf17604d3c9041249041),(16,4,0x5b555b555b55d55d),(16,11,0xe00c0380300600c1b20704141c028050220140f80b),(16,5,0x18c073a46318c7d19c73),(16,6,0x1451c51c51c93c5d831c70c9),(16,4,0x55f5557555575555),(16,6,0xc37430c70d11c31c30c3d89),(16,12,0x3bfc3f2ff003007007003009003003007007011009003003),(16,12,0x900900b01b00b00b00900f00903632f5075cb3c7c3f307),(16,5,0x7a52b4c5e97a52f4ad2b),(16,12,0x13001001001003001001036c3f2ff0182075073ef009011),(16,5,0xa80e139c2108423e8421),(16,6,0x9471c72cd2c724f1f60411c9),(16,5,0x49ce9a80e939d2739ce9),(16,11,0x60940181b00e00c0580700601c018030060d9e3d09),(16,11,0x6d41c0180700600c0180000e00c0380701200c01803),(16,5,0x8429e84210ac210a421),(16,10,0x2c0f02c36fbc010340f024010000f0041500401),(16,5,0x7b5eb6bdbd5b5735b56b),(16,12,0x9015005036c3f2ff01850700b00d01300d01f00000f01b),(16,3,0xb6df6db7dbef),(16,6,0x14d34724f1762451451471c5),(16,3,0xbfdb6df6db6d),(16,10,0x140501407014070240f01436f1f070240501405),(16,6,0x1c51471c51451451c5145163),(16,11,0x1a0140280501a0140680d01e0141b3ef65f41c04805),(16,6,0x15716134d145145345145145),(16,12,0x700700b01300b0070090170070363bfc3f2ff018507005),(16,5,0x3a7e73a4f349ce73fd27),(16,12,0x100b00100100100900100103632f5075cbc3f307009007),(16,5,0x4843d084210843d08421),(16,6,0x5cb5cb44b5cb2cb5cbd81451),(16,11,0xa0e02c0881102607c058130220440881d0160440881d),(16,12,0x1500f00f01501502100f00f01900f00f0363bfc3f2ff018),(16,5,0x7beb9abf357bf2f7e5ff),(16,12,0x100100101100100100101100100103632f5073c7c3f307),(16,5,0x8bde10be21084210c421),(16,12,0x50d30700e3bf3bf3bf32f3bf3bf30700ec3f2ff5073ef001),(16,10,0x240b0240b0240902c0d02c0b0240f02436cbfc7),(16,11,0xa0efbc0480d01202c0480d0120540680901e0240480f),(16,12,0x900900b01b00b00b00900f00903632f50700a3c7c3f307),(16,5,0x4ad2f4d5e97a5295a57b),(11,11,0x141e838007de00197d07a0efbc0480f)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 560, 584, 770] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 560, 584, 770] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_560_584_770
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_560_584_772

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  (91353420714497, [(26,0x8406400801840004608010181080052000094040205008005280008448000310810044088010c00104280041082400414200104420041080110248004051008540080148010050888013008004a08001240200444)]),
  (29449572466050, [(25,0x401c000806800011820800602080144010050202014041005009001280001480808114000244208010c040042802010902004140901044000c050003012010304010054000814800405102101280040490)]),
  (32624070985091, [(28,0xf000003a00000e2008018200086040801808002510004140801050100414021004a0020120280045010011202004408011090001411080102400140500210122003100100540040948000450840012420004502001110002442)]),
  (28777558278407, [(25,0x21c0040068020018400806080401500100510000541010050100092800404808201120220442080110200242800050900084090021012003148008051000214200104c000092800804500011112800442)]),
  (30242410935560, [(17,0x9900002540008148020051001014200205008005140040448080911000244080050420404090108c1040015001045100041280040444)]),
  (58111247792265, [(27,0x101a00000e400101880040610010182008060200094802005040801408200500802120200145002011082004302001090001414040102480040508010128003100020c10010150000452001014409004c00401280100444)]),
  (9052383415050, [(24,0x46800101840002602000950002050400094040024a01001202008450008111000844080050a0400420810104220040900090128003102000c10020148008050800813000024a02001140800444)]),
  (14730030074125, [(23,0x5880020508008141002050200814040024a00011140080448080111010044080050a0200424020104408041088010140013100202c10400144000850880013000024a00801140002444)]),
  (90271144520206, [(21,0x2001900010620010184000150220011400484440101108200428014108200241110010420404050840c40200304004054000a14820004c000812800084900801140040442)]),
  (35408005194897, [(12,0x400640000981020060201014200014300021082002310020054010014400045080081240008444)]),
  (106212447113746, [(10,0x20608040148010050080031100023100004c1004014801005080081240020450)]),
  (49710523646867, [(16,0x864000218800106040041808040508000314000843000030440084050800c10100144008050800212800404900801110200442)]),
  (48231947223574, [(4,0x8052008005102001421000442)]),
  (88352547771799, [(3,0x1014080011280400444)]),
  (92668763858072, [(10,0x400640100182000143008010500103100002c1010014208004a00201140040442)]),
  (23893175512474, [(10,0x1054002014801004208401050040310002052000114400404c02001240080442)]),
  (94750229289244, [(6,0x251001010c000830420005200401420040442)]),
  (108563083858335, [(6,0x1006041000c4000814400084c00041280200450)]),
  (110028918601120, [(11,0x801c000025400081402080420820051000214208004a008012400104500009112000442)]),
  (2240837386786, [(4,0x8844400205200021240004444)]),
  (5642287546660, [(5,0x940820044402005100081420010442)]),
  (29348004496170, [(3,0x8114008014804004c0)]),
  (37134577404337, [(3,0x10010c00201482000450)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 30 [(16,6,0x4511574517c514517698f3cf),(16,6,0x9454454451457d7145145145),(16,6,0x1c74474471d71d17511d11f6),(16,6,0x1451761c74511c75d71c7447),(16,6,0x6571c5145145a455c7165745),(16,6,0x1df7d71d71f61c55c51c5140),(16,6,0x1c75d7657a471c75c71c75c7),(16,6,0x1c58471517c51451761c75d7),(16,5,0x39625394a5f9ca5294b1),(16,12,0x20f02a5bb5b33ef4f532fd3f57b3d7c3fc3f5733cfc3f2ff),(16,6,0x451419c1041041041045176),(16,6,0x411f6145045041045953141),(16,5,0x3b76109d214843738421),(16,10,0x40100401004050da1701c0700417004010040d),(16,4,0x1101ff11551f1115),(16,6,0x1cb1c74cb2472c7d85141141),(16,5,0x3a5673cd694ad273a4e7),(16,6,0x1459c714b34534b347145d87),(16,12,0xcffc3f2ff00500500b00500700500500500b00b005005005),(16,12,0xf00703620f022e07d4f3efdf532fd3fe7bec7c3fc3fd03),(16,6,0x3c79471cd1cd1c7747351347),(16,10,0x140d014050143685c0701c1103c0701c2303407),(16,5,0x282af294a5695e5e9cad),(16,6,0xb4714d14d1451761457451c5),(16,5,0x894e5296a5294a56c4e5),(16,12,0x2020fe07d4f3ef32fd3fecbec7c3fc3fd03cffc3f005005),(16,10,0x14050041500401004010040100401014050da17),(16,6,0xc3d851411410410054c1041),(16,5,0x1842118e210842108421),(16,6,0x410410c3d830c11410410c3),(16,5,0x8473184211862108421),(16,12,0x363ef32fd3fecbec7c3fc3fd03cff2ff003003001005001),(16,5,0x294a58c4b38c7e5894a5),(16,12,0x7036217020e0700501100501500501301f013005005005),(16,5,0x8427685e1b9c2108421),(16,6,0xc91c30f61c704f0410401c7),(16,6,0x5c31c30c30c30c70c72c3943),(16,6,0xc30410410410f60c324f1c3),(16,5,0xc42108d63084230a421),(16,12,0x900900300303632fd3fecbec7c3fc3fd03c3f2ff003003),(16,4,0x93333339939b3d33),(16,6,0x2cd2cf34b2cbd8324f2c30c9),(16,6,0x7632cd2cb34b34b2cf34b34b),(16,12,0x1007001001001001001001007036217020e0700b00b011),(16,4,0x1f1110f71117f1f1),(16,6,0x2c71c71c77cb3cf1cb1f61c7),(16,6,0x1f61c72cb1c78cb3cb1cb1c7),(16,6,0x41047ad1041047041441041),(16,12,0xec7c3fc3fcffc3f2ff00700700100b00100100100b00700b),(16,12,0xd00b00d00d00b00d00b00f00d00b00b00b03632fd3fecb),(16,10,0xfbc0b02c0b02c0b02c0d03c0b0340b0340b02c0f),(16,12,0xd00d00f00d036d3fecbec7c3fd03cffc3f2ff018217e07),(16,6,0x84f35534d34f3cd5cd3cd74f),(16,10,0x341d0140d0140501436fbc0d05c0f0341500015),(16,5,0x282af794a5294af2cda5),(16,12,0x3ef32fd3fecbec7c3fd03cffc3f2ff018d4f005013005015),(16,6,0x2cb3cb3cb3cb4cb3cf2cb2f6),(16,12,0xc3f2ff018d4f00b00b00b00b02300b00b00f00b00f00b00f),(16,12,0x300d00300300d00b00300303632fd3fecbc3fc3fd03cff),(16,5,0x58c6b18c6318c711b463),(16,6,0x2c52cd14d2c5345145d832cb),(16,12,0xd4f00500b00500b00500b00b00b005005005005005005011),(16,12,0x300900900300303632fd3fec7c3fc3fd03cffc3f2ff018),(16,5,0x4a46318c6948d2318e23),(16,12,0xecbec7c3fc3fd03cffc3f2ffd4f3ef00300900b00b003003),(7,12,0xe07d4f0003ef00032fd3f)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 560, 584, 772] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 560, 584, 772] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_560_584_772
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_560_584_1090

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  (50202854440322, [(27,0x401c0008068000118208006021001480100504000940808050100213000084810005202020450001112002044108010c040042802010902004140101044000c0500030120802a0002052040014400105082001280800490)]),
  (5684820050435, [(25,0x801c00000e200801820200508002141001050200414041004c004012800014810201202800442200510420044080110c0004424000504420040900050144002c00080a8004014800045080081281800490)]),
  (23659663107589, [(19,0x590000262000098080205200801420010481100111000144080810c0800428008109020041108010120202c00004a8001014820005100101420100490)]),
  (83400031996937, [(9,0x3900001610010181002043004010240032a0004051002014201004a0)]),
  (70635486776202, [(11,0x81810002602002114002044400050820024048040b000802a0000452004014200024a0)]),
  (88843987824909, [(16,0x162002118400805040009280080448040110810044104011022004050010b000802a0000452040014400085080009282000490)]),
  (46441909234190, [(8,0x800640001181080045001010820102c00004a8000a1480008490)]),
  (48703599663632, [(13,0x2001820400501080120220045004010820404140801024800ac0000252000814400205080009280020490)]),
  (73350023807891, [(7,0x418104005402000b004002a004005100021280040490)]),
  (79859305644324, [(3,0x94080102c00200510)]),
  (101761032727723, [(3,0x81c000102c00800510)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 21 [(16,11,0xa00c008030060040680f00200c0080106d93d5d81e),(16,10,0xbfc010040500c0b0040d004010040300c0100401),(16,12,0x300500d00f003003003005036d3f57b3c7c3fc3f5733bf),(16,5,0x1b4b118c6318dab28c63),(16,11,0x2024008010060040083657607addbef65e00c0180b),(16,4,0x71701113111b9133),(16,6,0x2c12c704f0411c10760411c3),(16,4,0x117b7171111b1111),(16,12,0x300300900100100300100103657b3c7c3fc3f573c3f2ff),(16,5,0x9c31084210842148c23),(16,6,0x2430c30c324f0c30c9d811c7),(16,10,0xcbc0300c0b00c090241102c0300c0300c030240b),(16,12,0x3003005036d3f57b3c7c3f5733bfc3f2ff0182bb5bb4f5),(16,4,0x333339b5333539f3),(16,12,0x5733bfc3f2ff0185b33ef4f500300300b003009000005003),(16,12,0xb00500500500500f00f00500f00b005036d3f57b3c7307),(16,5,0xa956f894a59bd657bd6b),(16,12,0x100300100103657bc3f3075733bfc3f2ff0185b33ef32f),(16,4,0x1113111531311391),(16,6,0x14324f0c30c5d8134b049041),(16,4,0x3955333333953333),(16,12,0x32f00857b3c7c3fc3f5733bfc3f2ff5b34f532f00300300b),(13,11,0x5bbb66fbe7ab2fb66fbe7ab2f0116edf7cf5)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 560, 584, 1090] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 560, 584, 1090] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_560_584_1090
end

set_option maxRecDepth 28000 in
set_option maxHeartbeats 65000000 in
theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8_H1_R1_H4_R1_H4_R1.H1 := by
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_530_1072_1216.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_530_1072_1282.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_530_1072_1284.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_530_1072_1288.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_530_1072_1344.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_530_1072_2208.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_530_1072_2240.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_530_1072_2336.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_530_1072_2368.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_530_1072_2688.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_530_1072_2816.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_530_1072_3136.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_530_1072_3200.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_530_1072_3328.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_530_1090_1168.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_530_1090_1184.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_530_1090_1284.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_530_1090_1288.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_530_1090_1296.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_530_1090_1312.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_530_1090_2208.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_530_1090_2240.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_530_1090_2336.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_530_1090_2368.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_530_1090_3200.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_530_1090_3328.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_530_1092_1168.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_530_1092_1184.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_530_1092_1282.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_530_1092_1288.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_530_1092_1296.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_530_1092_1312.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_530_1092_2208.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_530_1092_2240.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_530_1092_2336.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_530_1092_2368.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_530_1092_2688.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_530_1092_2816.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_530_1092_3200.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_530_1092_3328.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_530_1096_1168.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_530_1096_1184.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_530_1096_1282.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_530_1096_1284.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_530_1096_1296.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_530_1096_1312.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_530_1096_2208.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_530_1096_2240.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_530_1096_2336.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_530_1096_2368.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_530_1096_2688.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_530_1096_2816.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_530_1096_3200.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_530_1096_3328.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_530_1104_1184.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_530_1104_1282.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_530_1104_1284.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_530_1104_1288.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_530_1104_1312.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_530_1104_2208.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_530_1104_2240.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_530_1104_2336.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_530_1104_2368.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_530_1104_2688.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_530_1104_2816.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_530_1104_3200.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_530_1104_3328.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_530_1168_1282.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_530_1168_1284.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_530_1168_1288.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_530_1168_1312.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_530_1168_1344.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_530_1168_2208.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_530_1168_2240.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_530_1168_2336.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_530_1168_2368.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_530_1168_3136.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_530_1168_3328.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_530_1184_1282.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_530_1184_1284.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_530_1184_1288.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_530_1184_1296.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_530_1184_1344.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_530_1184_2240.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_530_1184_2336.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_530_1184_2368.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_530_1184_2688.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_530_1184_2816.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_530_1184_3136.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_530_1184_3328.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_530_1216_1282.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_530_1216_1284.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_530_1216_1288.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_530_1216_1296.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_530_1216_1312.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_530_1216_2208.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_530_1216_2336.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_530_1216_2368.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_530_1216_2688.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_530_1216_2816.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_530_1216_3328.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_530_1282_2208.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_530_1282_2240.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_530_1282_2336.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_530_1282_2368.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_530_1282_3136.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_530_1284_2208.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_530_1284_2240.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_530_1284_2336.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_530_1284_2368.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_530_1284_3136.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_530_1288_2208.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_530_1288_2240.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_530_1288_2336.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_530_1288_2368.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_530_1288_3136.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_530_1296_2208.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_530_1296_2240.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_530_1296_2336.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_530_1296_2368.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_530_1296_3136.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_530_1312_2208.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_530_1312_2240.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_530_1312_2368.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_530_1312_2688.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_530_1312_2816.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_530_1312_3136.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_530_1312_3200.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_530_1344_2208.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_530_1344_2240.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_530_1344_2336.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_530_1344_2688.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_530_1344_2816.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_530_1344_3200.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_530_2208_2816.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_530_2208_3328.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_530_2240_2816.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_530_2240_3328.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_530_2336_2688.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_530_2336_3200.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_530_2368_3200.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_548_642_2208.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_548_642_2240.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_548_642_2368.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_548_656_770.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_548_656_776.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_548_656_832.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_548_656_1184.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_548_656_1216.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_548_656_1282.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_548_656_1284.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_548_656_1288.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_548_656_1296.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_548_656_1312.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_548_656_1344.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_548_656_2208.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_548_656_2240.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_548_656_2336.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_548_656_2368.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_548_656_2816.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_548_656_3088.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_548_656_3328.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_548_770_1168.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_548_770_2208.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_548_770_2240.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_548_770_2568.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_548_770_2576.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_548_770_3088.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_548_776_1168.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_548_776_1184.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_548_776_1216.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_548_776_1282.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_548_776_1284.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_548_776_1296.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_548_776_1312.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_548_776_1344.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_548_776_2240.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_548_776_2336.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_548_776_2368.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_548_776_2576.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_548_776_3088.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_548_776_3328.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_548_784_1168.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_548_784_1216.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_548_784_1282.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_548_784_1284.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_548_784_1288.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_548_784_1312.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_548_784_1344.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_548_784_2208.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_548_784_2240.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_548_784_2336.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_548_784_2368.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_548_784_3088.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_548_784_3328.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_548_832_1168.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_548_832_1282.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_548_832_1284.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_548_832_1288.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_548_832_1296.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_548_832_1312.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_548_832_2240.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_548_832_2568.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_548_832_2576.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_548_832_3080.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_548_832_3088.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_548_832_3200.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_548_832_3328.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_548_1282_2208.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_548_1282_2240.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_548_1282_2336.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_548_1282_2368.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_548_1288_2240.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_548_1288_2336.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_548_1288_2368.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_548_1288_2576.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_548_1288_2816.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_548_1288_3088.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_548_1296_2208.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_548_1296_2240.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_548_1296_2336.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_548_1296_2368.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_548_1296_2576.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_548_1296_2816.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_548_2240_2576.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_548_2240_3088.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_548_2336_3080.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_548_2336_3088.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_548_2368_3088.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_560_578_772.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_560_578_776.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_560_578_1096.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_560_578_1104.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_560_578_1168.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_560_578_1184.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_560_578_1216.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_560_578_1282.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_560_578_1284.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_560_578_1288.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_560_578_1296.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_560_578_1312.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_560_578_1344.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_560_578_2688.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_560_578_2816.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_560_578_3088.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_560_578_3200.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_560_578_3328.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_560_580_770.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_560_580_776.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_560_580_1096.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_560_580_1104.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_560_580_1168.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_560_580_1184.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_560_580_1216.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_560_580_1282.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_560_580_1284.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_560_580_1288.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_560_580_1296.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_560_580_1312.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_560_580_1344.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_560_580_2208.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_560_580_2336.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_560_580_2368.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_560_580_2816.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_560_580_3088.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_560_580_3200.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_560_580_3328.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_560_584_770.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_560_584_772.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_560_584_1090.tail ?_
  exact OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_nil
