import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8_H1_R1_H1_R1_H4_R1_H4_R1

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

namespace E19InsideTwoLowPart_42_52_642_2184_2336

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  (10113459520003, [(20,0x2005100021410010500840130010048800212101004820009140800442200110420044088010900014210009044080404880100c2003100200c108002900010a10)]),
  (97088066067460, [(10,0x454002014204004810801048000c1080050121003100008c102002900004a10)]),
  (108964764461062, [(4,0x852010010500023040040a40)]),
  (6090996417288, [(6,0x20502000911004042800050480013040008a40)]),
  (20058190421390, [(7,0x5480040502100124000844410010c00103100004a10)]),
  (98569504766607, [(6,0x150100050a00083100020c100012900008a10)]),
  (38780905211924, [(3,0x30500103100008a10)]),
  (82057767825561, [(3,0x8010c00083040080a40)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 4 [(32,6,0x760832430492c10490410c124104124b041343043041d82),(28,4,0x35137b11111317111f71157133)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 52, 642, 2184, 2336] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 52, 642, 2184, 2336] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_52_642_2184_2336
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_52_642_2184_2368

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  (53443403561472, [(16,0x40540040142040050082013000104901001204040448001111040044200051040104301001090001411000900c0803040140a20)]),
  (45297829511683, [(22,0x10520080144000850400414021004c0040122000848404012088004480021110800442200110420044088010900084140009044080404880100c0203080200c102002880010a10)]),
  (40359871680900, [(7,0x1150040048100030c001042100110480023080004a10)]),
  (77002620207749, [(9,0x20140800849000210480084108801012000b080400c100082880080a10)]),
  (38880267150872, [(5,0x214040014280201084000b040010a20)]),
  (64337597171995, [(4,0xd0100110a02003080400a10)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 4 [(32,6,0x760850c30c72c30c70c31430c30c314b0c50c50c70c3d82),(28,4,0x13317911133111113191937177)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 52, 642, 2184, 2368] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 52, 642, 2184, 2368] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_52_642_2184_2368
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_52_642_2184_2576

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 3 [(3,0,0x0)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 52, 642, 2184, 2576] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 52, 642, 2184, 2576] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_52_642_2184_2576
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_52_642_2184_2592

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 3 [(3,0,0x0)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 52, 642, 2184, 2592] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 52, 642, 2184, 2592] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_52_642_2184_2592
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_52_642_2184_2624

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 3 [(3,0,0x0)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 52, 642, 2184, 2624] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 52, 642, 2184, 2624] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_52_642_2184_2624
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_52_642_2184_3088

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 52, 642, 2184, 3088] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 52, 642, 2184, 3088] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_52_642_2184_3088
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_52_642_2184_3104

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 52, 642, 2184, 3104] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 52, 642, 2184, 3104] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_52_642_2184_3104
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_52_642_2184_3136

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 52, 642, 2184, 3136] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 52, 642, 2184, 3136] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_52_642_2184_3136
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_52_642_2184_3328

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 52, 642, 2184, 3328] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 52, 642, 2184, 3328] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_52_642_2184_3328
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_52_642_2192_2312

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  (23307596956163, [(20,0x1054000414802005100021410010500840130010048800212101004822001140800448200110408044080090c00044220009044080404880100c0203080100a40)]),
  (63258724860549, [(8,0x80502000320440044400210500084120021042000b082000a40)]),
  (73487576355975, [(20,0x1005400401480080508040141010050200213000104901001210010450080112020044102010a0008422000308402041200050122003100010c200202900008a20)]),
  (71308156115470, [(7,0x812080084442001102002411000900c0103100480a20)]),
  (41370204125839, [(7,0x5404400500810120408041400090422003100010a20)]),
  (53624178098196, [(3,0x1014040023080800a40)]),
  (20348376810261, [(3,0x810c01003100800a20)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 4 [(32,6,0x760851451452491451472451471473451452451c9147d82),(28,4,0x11113b11111311311151533131)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 52, 642, 2192, 2312] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 52, 642, 2192, 2312] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_52_642_2192_2312
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_52_642_2192_2336

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  (98443096949381, [(17,0x81480200508020141008050080413000104880041208000c81000514000444200210500084120021042200404801100c0013022000a40)]),
  (24302370170886, [(8,0xc840005110010441004110202042800410840043020040a40)]),
  (49676007124103, [(5,0x40150010051000210880803020080a40)]),
  (72971499682447, [(4,0x150100210441003020004a40)]),
  (81921030062869, [(3,0x810c04003020800a40)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 4 [(16,6,0x430c90c50c104704107609f),(16,3,0x29a4f24b24b)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 52, 642, 2192, 2336] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 52, 642, 2192, 2336] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_52_642_2192_2336
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_52_642_2192_2368

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  (58942840217856, [(17,0x1015001005080401410400500820130001049002012100804821001204004444000910801043000090880204210005044000b020440a20)]),
  (39810384320900, [(8,0x8044801011040044140011048000c108005012000b020400a20)]),
  (54462631936645, [(6,0x205200201440020428001100c0013020020a20)]),
  (20414827039908, [(3,0x411020403020020a20)]),
  (40874417201189, [(3,0x814040013020010a20)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 4 [(32,6,0x451410490410410410c10431c11410430c10c317609f)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 52, 642, 2192, 2368] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 52, 642, 2192, 2368] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_52_642_2192_2368
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_52_642_2192_2592

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 3 [(3,0,0x0)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 52, 642, 2192, 2592] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 52, 642, 2192, 2592] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_52_642_2192_2592
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_52_642_2192_2624

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 3 [(3,0,0x0)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 52, 642, 2192, 2624] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 52, 642, 2192, 2624] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_52_642_2192_2624
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_52_642_2192_3080

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 52, 642, 2192, 3080] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 52, 642, 2192, 3080] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_52_642_2192_3080
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_52_642_2192_3104

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 52, 642, 2192, 3104] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 52, 642, 2192, 3104] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_52_642_2192_3104
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_52_642_2192_3136

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 52, 642, 2192, 3136] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 52, 642, 2192, 3136] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_52_642_2192_3136
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_52_642_2192_3328

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 52, 642, 2192, 3328] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 52, 642, 2192, 3328] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_52_642_2192_3328
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_52_642_2208_2312

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  (18359796728323, [(16,0x20051000414021004c004012200084840401208800448000510408044080090c00084240011088002411080100c0803042000a40)]),
  (100833006621700, [(9,0x115000805081001204004421080104800141080050120103040804a40)]),
  (94121224316934, [(3,0x10010500023040040a40)]),
  (54482017355785, [(6,0x25200201408000c5000031100083041000a40)]),
  (1665438583067, [(3,0x34040083040004a40)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 4 [(32,6,0xc70431c90410410431c11c10410410c50c10c307609f)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 52, 642, 2208, 2312] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 52, 642, 2208, 2312] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_52_642_2208_2312
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_52_642_2208_2320

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  (89325879149058, [(13,0x815000805010021300000c84020114000444800811042004120801042000c04800900c0043020004a40)]),
  (99733762776068, [(14,0x8050820014108005008011220400482100120420044200090902004220011084000c140041044000b020800a40)]),
  (67732945250310, [(3,0x411020043020040a40)]),
  (29502545734791, [(4,0x10052004014400803020080a40)]),
  (82194963217173, [(3,0x810c02003020002a40)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 4 [(16,6,0xc11490c30c304304107609f),(16,3,0xfed96596c9)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 52, 642, 2208, 2320] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 52, 642, 2208, 2320] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_52_642_2208_2320
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_52_642_2208_2368

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 4 [(4,5,0x3ff)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 52, 642, 2208, 2368] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 52, 642, 2208, 2368] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_52_642_2208_2368
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_52_642_2208_2624

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 3 [(3,0,0x0)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 52, 642, 2208, 2624] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 52, 642, 2208, 2624] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_52_642_2208_2624
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_52_642_2208_3080

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 52, 642, 2208, 3080] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 52, 642, 2208, 3080] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_52_642_2208_3080
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_52_642_2208_3088

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 52, 642, 2208, 3088] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 52, 642, 2208, 3088] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_52_642_2208_3088
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_52_642_2208_3136

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 52, 642, 2208, 3136] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 52, 642, 2208, 3136] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_52_642_2208_3136
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_52_642_2208_3328

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 52, 642, 2208, 3328] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 52, 642, 2208, 3328] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_52_642_2208_3328
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_52_642_2240_2312

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 4 [(4,5,0x3ff)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 52, 642, 2240, 2312] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 52, 642, 2240, 2312] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_52_642_2240_2312
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_52_642_2240_2320

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 4 [(4,5,0x3ff)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 52, 642, 2240, 2320] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 52, 642, 2240, 2320] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_52_642_2240_2320
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_52_642_2240_2336

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 4 [(4,5,0x3ff)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 52, 642, 2240, 2336] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 52, 642, 2240, 2336] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_52_642_2240_2336
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_52_642_2240_3080

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 52, 642, 2240, 3080] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 52, 642, 2240, 3080] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_52_642_2240_3080
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_52_642_2240_3088

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 52, 642, 2240, 3088] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 52, 642, 2240, 3088] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_52_642_2240_3088
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_52_642_2240_3104

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 52, 642, 2240, 3104] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 52, 642, 2240, 3104] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_52_642_2240_3104
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_52_642_2240_3328

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 52, 642, 2240, 3328] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 52, 642, 2240, 3328] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_52_642_2240_3328
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_52_642_2312_3088

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 52, 642, 2312, 3088] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 52, 642, 2312, 3088] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_52_642_2312_3088
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_52_642_2312_3104

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 52, 642, 2312, 3104] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 52, 642, 2312, 3104] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_52_642_2312_3104
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_52_642_2312_3136

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 52, 642, 2312, 3136] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 52, 642, 2312, 3136] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_52_642_2312_3136
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_52_642_2320_3104

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 52, 642, 2320, 3104] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 52, 642, 2320, 3104] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_52_642_2320_3104
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_52_642_2320_3136

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 52, 642, 2320, 3136] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 52, 642, 2320, 3136] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_52_642_2320_3136
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_52_642_2336_3136

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 52, 642, 2336, 3136] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 52, 642, 2336, 3136] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_52_642_2336_3136
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_52_648_784_1168

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  (100239726445059, [(28,0xf000003880400608080181001054008014400105008401220080480a001140400448200510420044080090c00024120009044080404880100c2003100200c200102500004920002242010085040021200205400409480004508)]),
  (40206695858309, [(27,0x841a00002640200182020050802014020104880003204001450000512080042800810824004140021048200404801100c0103400400c40000b080040c080102480140908400230004085010021200085400101480040508)]),
  (38191572257674, [(21,0x41c00004680040181000260202014080044880003204008442000910400844080050a0000c2110010820404142000c40002302000494002024800808c01001500100520)]),
  (111884336214285, [(28,0x4807000011840080604100180808051000814200805010201402002490000922008044804011081004410401102004414020104408041082010120013100400c201003020a0092002023008008a008021400045400801480008508)]),
  (20779783724430, [(25,0x2001900040610002181080054010014404004900003220800450080112004044104011024004300041084040420900105000241100210120803400040c400083080020a4008024200808a00022120002508)]),
  (40216414443793, [(25,0x1001900100508010140800450110014020804900201204008480a00110800142110010820204141001044028410804100c4003400400c08004290100092001023000028a001021400208480021500004508)]),
  (40384281543187, [(23,0x4184001060201014208005020021220020481100110840044100111020044208021048002404820100c0203400800c201003020800a40040250200090800123010008a00401500010508)]),
  (36849894920597, [(26,0x207000081a0000864000098400205100011408020501000340200249000812040024501001108080421008108202041200090420204030080c400803081080c0800124200088a0000a1400808480401500040520)]),
  (97185917056278, [(9,0x1001a000086040101500010500a000d000083100040c0804029000108a0)]),
  (83742334521497, [(10,0x270000215002004300100c08020290100092004023011008a00021500004520)]),
  (94229707427226, [(5,0x2014040404808100c4010024200048a0)]),
  (48508569391519, [(14,0x4007002001a00200502080140400148080090840044141001048100310008090810023000028a00041482000508)]),
  (26528365875872, [(13,0x801c002006800009500020500800520240044801010c0100414040104400241080109400022280008520)]),
  (21553807118625, [(11,0x100181080849002010848004110010d00040308080094001024200208c00402280010520)]),
  (50662092904740, [(4,0x85400004c0808024201008c0)]),
  (101260978889766, [(8,0x851004014042003401000940000a4200808c0000a280008520)]),
  (89476005830953, [(4,0x8540000520201030804008c0)]),
  (67985743773998, [(3,0x504202024200028c0)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 18 [(48,11,0x1602c0480700e01c0480901201c0680700e01c05836c120040180300200c0080100602c0080900200c00801002004008010060240180300202c0080006c0500b817),(48,6,0xd945d77df5d71c30c31c71c31c31c30cb0c31c70cb0c70c71c30f61d72471c71c71c71c7),(48,6,0x3cf0470430411c10410cf0c104f001d810c30430413cf04f0430413c10410cf0c304f041),(48,6,0x1451431431431c70c3d873cf1c71cf3cf3c700f5cf1c71d33cf1cf1c71cfd810c30411c1),(48,6,0x59041d810c13c10413cf04f0430410410433c30c304f041d850c30c515f1570c71435c3),(48,6,0x2c12c10c104b0410432c30c12c107651f7df7c114104114115f05b045045041045145141),(48,6,0x1c74cb2c73471c72f60432c10470cb1c11c10c10470410432c30412c00760432c10c10cb),(48,6,0x3c10761432c31450c51c31c30cb0c51450c50c50c71c30f61cf2c71c71cb1c71c72cb1c7),(48,6,0x450c51c11c10c11410410c50c30411c107604304d0410cf3c13c10c10410410cf0c30c1),(48,12,0x900900900d00f00f00f00900900d01500900900900900900900900900d00900f00900d03600ccd901f01f01fcc1cc1cc100e3d701f01f3bf3bf00a01f01f01f01f001003001007),(48,6,0x2cb2492c924924924d24b24bd9965b3597cd35f65b34d65934d3596cd64d65934dd8f3c9),(48,6,0x2491d71c71cfd8f2c71d11c71c71c72cb3c72c71d32cb1cd1c71cbd9325134924b2cb2c9),(48,6,0x3112493492cb2d12492cb2492c924924924d24b24bd912471c91cf1c71c73d52471c71c9),(48,6,0x1c31c70cb0c71c70cb0c70c71c30f65c30db75f0d75c36c30d70c334d0d70d70db8c30f6),(48,6,0x1c36c31c31c70c3d830c315d1c31c31c30cb0c31451431431431c70c3d9f1c31c74c70cb),(48,6,0x7df2030db35f0cb2c32c30cb0c32cd3432c32c32cb0c3d830c71e11cd1c31c30e10c31c7),(48,6,0x490430410410410c90c30c13c10760c12410413cf0490430410410410c90c30c13c1076),(48,6,0x7df7df7df7df1830451410c51c11c10c10450410431430c1047041d9f7c60c10490433d5),(1,0,0x0)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 52, 648, 784, 1168] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 52, 648, 784, 1168] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_52_648_784_1168
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_52_648_784_1184

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  (89842667525377, [(30,0x808640010188004460801018100205400081440800502008940402050088012400014810801140000c421001090010421004108220041408010488003400020c400013040004c08102288000894080024200108c0000a2400808500802120008540),(1,0x101a00)]),
  (38019776741891, [(25,0x3c00000e20100182020251000414041004880201202800450100112002044220051042004408011090002411080100c0023400800c404003042000a40a00288000492001023000808904002120100540)]),
  (31552098805766, [(28,0x1064004018800206082001408010501002940201049000032202004502001108040441100109004042100490824004140801048002410810100c0103400008c104003021000a40400288008094001024801009084002300008890)]),
  (20022393668360, [(29,0x80990020062001018202006040801440020504001140810050100052402004811001202040448001110800244080050c0200424040108401041400050420044030800c400043040020c088022900400a20000a4810008c00042240800540)]),
  (111609461977357, [(19,0x21184048060200092200044500401104080420820104808041120010120013100002c101003020200a40011288020092002023000108900802120004540)]),
  (76289954323854, [(19,0x1018408005400025410000c88200112004044104011024004300009044100404a000c408003040008c080082900080a2009024200048900402140040540)]),
  (40216372502801, [(21,0x801c0020068010014100405020201204008480a001120020414100104400841080210120104030010c101003020010a40800288100092040024204008c0000a240008540)]),
  (22792093402003, [(20,0x106100021810010602002141000850080812044004410011102000c3000210480024048080d001003020800a40008288020092080024200048c00042240100540)]),
  (18932375405076, [(3,0x34402002900080908)]),
  (72101778530709, [(5,0x401202002410808100c0802140100540)]),
  (79595878497558, [(11,0x1001a004006040101500000d020081402000c030020c408003040100a400482480010908)]),
  (84295242949784, [(3,0x812020103100080908)]),
  (13373649059993, [(8,0x854001010501003400002c40000a9010009200402300020890)]),
  (94229762692506, [(14,0xf0000218080105400201410010448004110200443000110440013042000c0800428801009401002480020890)]),
  (44326647960224, [(9,0x52020024108010c400043041000c0840028801009400402422000890)]),
  (88045530159396, [(7,0x218082084048004c100013020020a208002500420890)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 17 [(64,12,0x7009003036fde001001001001fde00b00100100100100b00101300b00100b00b00b00100100100100b01300b0130360030010010010010013d00010010010010030010030030010030033d00010010010010033d0009003036014609017017),(64,6,0x2cb04104104b34b3760c10410491c10410430430c10c30410410431c90f60c10490491c10410430430c10c31c1041043),(64,6,0x410410c00430c70410410431c90f60cd0c91c91c70cf1c01c30c30c70c72472431c90f634104b0412cd04104b04d2cb),(64,6,0x410490411c10412411c70491c70410410491c91f60c70c31c91c70cf0c70c30c30c70c72473c31c90f60c10490491c1),(64,12,0x100b00500100100100500100d00100b00b00b00b00100100100100b00500b00d036010cd1cd1cc1cc1cc100a3cf3cf3bf3bf3bf00a001001001009001009001001001001003001003003001003003007001001001001001003007009003036),(64,6,0x243d9b0417c105b04104114175b0456db0410416c57c5d8334f2590c71431450070c30c30c71451450c5243d8d04b041),(64,6,0x1c7041041245245d8314324b0c71431431c31430c30c71451c50c5243d830492410470410410430400430c70410410c5),(64,6,0x430430430430cf0410410c53c3d810412411c10410430430430430c70410410c7243d81049041047041045047047045),(64,6,0x1c96431c50c51401c30c30c30c51471431490f634104104134504104504d04d3cf04104104d14d3763013c13c13c5041),(64,6,0x431490f60410410411c10412411c11c12470410410491c91f60c10490411c10410410c10010c30410410431c90f60cd),(64,6,0x2cb2c10410412c52cdd8804104f04f1410410c10c10c10c304104104314f0f60410490410410410c10c10c10c3041041),(64,6,0x4104504d04b2cb2c10410412c52cdd8d1453cb44b14514534d14b2cb2c51453452c52cdd8d04b04104b14104104d040),(64,6,0xc31cf5431c50c50070c50c30c70c514714314d0f62010410412d504104b05704b2cb2c10410412dd2d5d8104b041045),(64,6,0x2472431c90f63432495431431450070c30c30c70c51451431490f63452476c71c51450071c51451c7145145149149176),(64,6,0x6c115b6c10410416c57c5d9b0416c105b04104105d00115b6c10410416c57c5d865435496471c35470070c30c30c70c7),(64,6,0x1c10410470400491c70410410491c91f62010416c104104104505d6c115b6c10410416c57c5d8104104105b04104505d),(64,6,0xf60410490470410410430400430c70410410431c90f60412490410410410430400430c70410410431490f6041241041),(64,6,0x1451c50c5243d871c71cb1c71cf2471c91c72471c71c91cf2c7247d8604f04f04f1410410430400430cf04104104314f),(51,6,0x30cf3c33c50c50cf0c50c30c33c31456450c53c3d850c52550c50c50c70c50c30c31c3)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 52, 648, 784, 1184] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 52, 648, 784, 1184] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_52_648_784_1184
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_52_648_784_1216

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  (18694144009733, [(28,0x210680000590020050802014100805008041220010481040120200145000051020204280081090020420900105020041208010120044030040d000083080002c100113020404a40040288008094003024800409080082280010890)]),
  (84196829225233, [(15,0x801c0020062004018200405020011404080490000508440041100210420243040010a404002481000908000a280002890)]),
  (46955461542419, [(19,0x8018800406080021500880502100112048044210011040044108080d000803080800c101003020800a40080288010094008024804009084002280100890)]),
  (54116747594260, [(13,0x801880800e102001820800604200180804050100090840014110044d00000b020400a400202420004890)]),
  (79595844943126, [(14,0x4006201011840408604010150004050100112401004482000d008003082000c10040290002092000424200108a0)]),
  (66150175211673, [(16,0x1070000098200406040009808008540080110840044108010840804110400d00000a901100a2000425010009204002280020890)]),
  (94229707281818, [(16,0xe200003840008602020140400449008011040044110020d008013042000c080402900830a2010024804049080012280020890)]),
  (19612029424031, [(14,0x4007000401810000e021001120000c4210010840103081000c104003020020a40002288008092002024200028a0)]),
  (28177541042848, [(14,0x20060808018080105020005240000c4804010440024109000c204003021000a2004025000029080022282000890)]),
  (88045530126628, [(12,0x8620002181000860201012400804210021044000b080004c100013022000a408002500020890)]),
  (11262575123367, [(11,0x98200085010401240000b400010c201003040080c080012880200940000a280200890)]),
  (88910413017640, [(3,0x818400803080400890)]),
  (75098082087983, [(3,0x114040082500080890)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 17 [(64,12,0x1001005005001001003001001001003003001001036003001007003005001001003003001003001001001001005005001001003001001001003003001001036010cd9cd1cd1cc1cc1cc1cc100e3d73cf3cf3bf3bf3bf3bf00e609609017017),(64,6,0x4114d04d0410451450412c10412c5041d8b04b2cb0414590510410512cb0412c10412d1041d8304d2c50410c3043041),(64,6,0x41d810471c50411c13410410451450411c10411c5041d830431c50410c30410410451450410c10410c3041d8b04d2c5),(64,6,0x430410430c10763011c71c10451c15410410451450411c10411c5041d810574450455414410410451450414c1041445),(64,6,0x410412451410430410430c10762c12cb14104554144104144514104b04104b1410760c134f1410430c10c104104f141),(64,6,0x24d1410c30430410412451410430410430c107604134f14104d04d0410413c514104f04104d1410760c124b1410430c1),(64,6,0xc3041d8f14d3c504114d04d0410451410413c1041345041d8804924b04114904904104124514104b04104b141076041),(64,6,0x1410413c1041445041d810c90c50430c10c10410451410410c10410c3041d830c31c50410c30410410451410410c1041),(64,6,0x4d04104114504104f04104d1410760c324b1410430c10410411450410430410430c1076181149245045241241041045),(64,6,0x14b2c50411550510411451410412c10412c5041d8804324d1410c30430410411450410430410430c107604534f14104d),(64,6,0x41445041d814d54c50455414c10411451410414c10414c5041d811514c50415414410411451410414c1041445041d8b),(64,6,0x14504104f04104d14107604534f14104d04d04104514504104f04104d1410761811534450455414410411451410414c1),(64,6,0x1c10410411451410411c10411c5041d8814d2cb04114d04d04104514504104b04104b14107604d34d14114d04d041045),(64,6,0xd812493c50452410410411451410413c10414c5041d810c33490430c104104124f3410410c10410c3041d811c51c5041),(31,3,0x1efe4de4926da49e49f49)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 52, 648, 784, 1216] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 52, 648, 784, 1216] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_52_648_784_1216
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_52_648_784_2120

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 8 [(8,10,0xf5fcff3fcfeffbfeffbf)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 52, 648, 784, 2120] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 52, 648, 784, 2120] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_52_648_784_2120
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_52_648_784_2192

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  (1881737827073, [(26,0x40680202190020061000118200205402001480020510008142002050400094042004900005204000c4204011020104210041082200414080104820041108010420083100808c200013020008a200022502000908)]),
  (94192410919427, [(22,0xf001001820020602004150020051000214100105008401220080480a00510420044080090c00024120009044080404880100c0403400280c2080029000409400012480408908)]),
  (27868194342405, [(25,0x801a00001640008148020050802014100805008041220000c810401202001450000510280042800810820084140021048200404801100c0103400002c200113020404a4004028804009404102480040908)]),
  (72182500295943, [(16,0x8700040144010050100412400804480801108008441000308400a3400010c200013020002a4000228810009400102480040908)]),
  (3007200168842, [(20,0x468000098080025200201408004488000320400845000211080024410021102001428100108204041400090120803402000c400802900020a200012500080920)]),
  (19536158994957, [(11,0x11840020508020141000248080110c008041102010420013100002c080012880200920)]),
  (5031992025361, [(8,0x100608010140840041100210420013020010a404002481000908)]),
  (29535076712979, [(10,0x1061000215008005020080d001003020800a400a028801009408002480400908)]),
  (88389824327702, [(10,0xd0200814020014880801202001428000900c0083102000c200402900010908)]),
  (82121058378264, [(4,0xc808011120000b100008a20)]),
  (39761869418649, [(9,0x2150001050088010c040042102010441003400010c400402881000920)]),
  (41453205083546, [(11,0x20140400449000110c00044110008c408003020800a4000428801009401002480004908)]),
  (50035324789020, [(5,0x10010422003400020c201002900080a20)]),
  (89912054124959, [(5,0x11048000c030400c400022880080920)]),
  (105693191017120, [(3,0x90424002880100940)]),
  (10329946003753, [(3,0x414080803080010940)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 9 [(64,6,0x410410c3d830c31431433470c31431470c30c51c51430cd0c3d870410410413c11410451471c15c5041041041145d88),(64,11,0xe00c0180300a01c0280500600c068030060d803001002004008010020440081100204400811c1582b0500102e0440080100200400801c140441b001002004008010020440080300200c0080300a01c0180100601400801),(64,6,0x2575572492c924924b2552496cb2c96f614b3c51c51471471451451c714b14714514b2c51760c30c50c50c91c30c50c5),(64,6,0xd810410410410450450451c11c15c5041041041145d8724f1471452471471451c71c55c51c51455dd145d862495492cb),(64,6,0x410410496f604104104104114104514704704b1410410410451761810c104105f0430430431c10c10c50410410410c3),(64,6,0x1c71c55c51c514534d145d863c91471453c71471451471c9155147145155645176049041041241541053253049055241),(64,6,0xcf1c30c50c51c70c30c51c51430d90c3d850c31430d11c30c50c51c70c30c51c51430d90c3d8534f1471451c5145145),(9,3,0x375d)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 52, 648, 784, 2192] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 52, 648, 784, 2192] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_52_648_784_2192
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_52_648_784_2208

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  (50696503533952, [(21,0x80180804054004014201005041001402010490022122040048100032020084480101108020430008109000142100030120024030200d000803040002c0800829000a0940)]),
  (2019174683905, [(12,0x4068001018108005200081440020502000940410044080410822004140004c100013020008940)]),
  (41415852787075, [(10,0x2005102001140001441080110200241200090440803040004c088012900040940)]),
  (100821373298694, [(4,0x24108008c100043020080940)]),
  (20022392685320, [(9,0x801900010604080144000244080110480014109000d000083022000a40)]),
  (41251455217933, [(7,0x8148000445002010820804108002c101003020a00a40)]),
  (5031992025361, [(10,0x4006400101408004501002108202041410010440803400090c101003020050a40)]),
  (26819320657942, [(3,0x811402003400100a40)]),
  (101334520574105, [(3,0x10011041003400080a40)]),
  (32657111537050, [(3,0x2014800083400800a40)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 7 [(32,11,0x20d80180300200c0180100200c0080100200400801002014018010020040180300a014038010020d802609),(32,6,0x149041d860c10430c10c30410410410450c10410c31451c1),(32,6,0x4b34514b041d892412c504134104104b04114504104b345),(32,6,0x44904104d349349041d8d0412c504d341041045041145041),(19,5,0x24334842d684210bc21)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 52, 648, 784, 2208] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 52, 648, 784, 2208] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_52_648_784_2208
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_52_648_784_2240

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  (2317991920128, [(14,0x200602040142010050410014020104901001204000c8081011080204240005084000c04800900c0903400440a20)]),
  (28407453749889, [(21,0x21900040604000380880052000814400205080081408002501008140280049000052042004500003108100440900109020041408010442004108004c100013020008a20)]),
  (46815851414915, [(12,0x8604080144001050120011404004480005104200440820108200241102010420023400800a20)]),
  (10276008297989, [(14,0x205200201410100480a0010a0000c2100810820084140021048200404801100c0103400400c100103020100a20)]),
  (59107781685517, [(5,0x2011201004410002c101003020004a20)]),
  (11943022330387, [(6,0x854020014080203400800c101003020200a20)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 7 [(16,11,0x1200c0380300e01c0180700600c0380706c01b04e09),(16,6,0xd830cb0c30c70c30c31c3243),(16,4,0x7393937377373377),(16,6,0x145041d830cb0c30c30c30c3),(16,3,0xa49369b7937f),(11,4,0x517511b)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 52, 648, 784, 2240] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 52, 648, 784, 2240] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_52_648_784_2240
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_52_648_784_2592

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 5 [(5,11,0x60900000304800)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 52, 648, 784, 2592] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 52, 648, 784, 2592] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_52_648_784_2592
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_52_648_784_2624

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 5 [(5,11,0x60900000304800)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 52, 648, 784, 2624] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 52, 648, 784, 2624] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_52_648_784_2624
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_52_648_784_3080

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 52, 648, 784, 3080] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 52, 648, 784, 3080] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_52_648_784_3080
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_52_648_784_3104

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 52, 648, 784, 3104] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 52, 648, 784, 3104] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_52_648_784_3104
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_52_648_784_3136

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 52, 648, 784, 3136] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 52, 648, 784, 3136] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_52_648_784_3136
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_52_648_784_3200

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 52, 648, 784, 3200] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 52, 648, 784, 3200] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_52_648_784_3200
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_52_648_800_1184

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  (92591463533825, [(27,0x101a0080864001018800406040081500000d02008140402050088052400014810801140000c421001090010421004108220041408010480024032000d000013100200c08010290000894002424420009080042300020890)]),
  (2836344177155, [(28,0x2006800003900004620080944001850400414080105010041402008484020120280045020051042004408021090002411080100c0023400800c404003042000a4040024400408c0600224004085001021200205404001440004508)]),
  (106122699878669, [(29,0x201a0000162010118400806020201410008502004140400249000092100804810201202004450020110808044106011020804210201082800404802100c0013100002c10100302200091008024200808c000422400205400401440008508)]),
  (73227642645902, [(22,0x406100021810800540200111004044110010c001042100410820024110800d000103102000c100023020020a40000a440208908800230000489004021400088480021500002508)]),
  (36677323114769, [(16,0x2007002001108001421008105002841080210121003400080c100042900004910100230000289000821202005400041440004508)]),
  (20043312759315, [(21,0x41808008504100110400444080030c0008424001108200841200090120203400100c1020029001009400042442000908020230001089000121201005400201440010508)]),
  (2418227184148, [(4,0x800602004101200134002008c0)]),
  (72170492610965, [(11,0x21c00020680001140880044400090424003100080c1040030200049080102240100540)]),
  (20205008622870, [(13,0x101c00400680002181010054000814020084048020c40900304010091000424200028c00802120800510)]),
  (93089188504728, [(4,0x1005100401050000b040080908)]),
  (8975602548889, [(4,0x260208010120102141000508)]),
  (89462025658652, [(6,0x2510100104220024200408900802140400508)]),
  (57279026860447, [(8,0x45101001048100302008090808023008008900082142000508)]),
  (49858565837472, [(10,0x20070000052020044110009042004310010094002024401009080082302000890)]),
  (82606277493282, [(8,0x1004840021110010414008104400225000409080012240020540)]),
  (101260978791462, [(4,0x40444200105010030400808c0)]),
  (89653972292780, [(7,0x54022004109000d0000430210009080202300020540)]),
  (80961074302154, [(3,0x10014400402500040890)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 18 [(32,6,0xd890c30c01c30c30e00e00c31c30c70c71c90c9240d945d7),(32,6,0xc9143d980c30c05430c30e00e00c31c30c70c71d90d7543),(32,6,0x14524b0c9143d890c31401430c30c50c50c31c30c714524b),(32,6,0x2432490f65175df7d75c90c30071430c30c50c50c31c30c3),(32,11,0xa0140480b0060240280306d8640480300600c000110060800180304000c100030060240180301600c0480b),(32,6,0x1430c314524b0c9143d891431401430c30c50c50c31430cb),(32,12,0x500900b003009005003036cd13c701401f01f01f01f619619009003003000011005003003003003005003005003003),(32,6,0xc30c51492c32450f62430c50050c30c31431431c50c31c5),(32,6,0x1451c71472c515d2dd3c51762430c01c50c30c31431431c5),(32,6,0xc31431431430c70c51492c32490f63cf14500714f161145),(32,12,0x100100100100700f00500103600ccd101fcc10063c701f01f3bf3bf00a01f01f01f01f009003003005000005003003),(32,6,0x4b2cb0410416db2c1d8f0450015c50410411411411c7147),(32,6,0x430470430c70410410c9241d9b0402c18cb0410417416dd),(32,6,0x410450450470451470410411cf141d890402c10c3041043),(32,6,0x1410c10410430430470430c70410410cf141d81045001645),(32,6,0x3011c02c30c10410430430470430c70410410c9241d81040),(32,6,0x2490764410010591410410450450471c50410410476c5076),(32,6,0x411e1141d9f2410051c30c10410430430410c3041041043),(32,6,0xc31457cb0c9143d81040041645041045045047045141041),(32,6,0x470430c10410410e1341d830c01510c30c31431430df143),(32,6,0x1453c71472c51532c73c51767df2010013430c1041043043),(32,6,0x411411411c71470410410473c5076445140453145445145),(32,6,0x410430430410c31c10410410db441d9f7c6041001045041),(17,5,0xffffffffff3042028461)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 52, 648, 800, 1184] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 52, 648, 800, 1184] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_52_648_800_1184
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_52_648_800_1216

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  (45347037005186, [(30,0x4608200180812054004014201005020201404100500800321000848100052020804500081104080428000309008042088010502004120101044000c04800900c2003400090c080012900040a100082440c0090810022800108900401440010508),(4,0x1007000201a008006202001840)]),
  (85871758990340, [(29,0x81a0004064000118400206080401810004540020142080050080412040404410009090001420880104801041100050120104030008d004083080008c10000b020024a102082500800910010228200089080021401008480009440200508)]),
  (22542434706949, [(30,0x26800801420080504020140240048400412040014501001110004442000510202042800810824004140801048200404801100c0103400020c20000b040044c0800129000809400042440040908008228001089001021404008488001440040508)]),
  (108413091621390, [(23,0x2001900010620010184000150400094044004900021110042441002109001042100090445004108200d004003040008c081002902000a10000a44000890802022800048900402140002508)]),
  (19085128681745, [(25,0x801c0040064004018204005040101408004501008124080044204010a0001421008105040041100210421003400080c200203040010a40800284040094000524400028a0000a2400208480041440004508)]),
  (46431616991763, [(19,0x8018800406080041808080442001110200242400810842403040400c080202900080a10040250001091080024210008a000422400808500201440010508)]),
  (55229145154068, [(23,0x2001c00200620200184080060200055000085020101404400480800314001044400111020014240801084000c110002d00000b080800c081002900400a100042440080908000a280004890)]),
  (28190032742805, [(16,0x206020401240100480800914002044100090420803080080c104003020002a40002284040094000124200088a00102240020510)]),
  (81777659647254, [(13,0x10218100405020101404010480a000d008003082000c100083020100a4000424200108a00082120800510)]),
  (61752128700569, [(6,0x406040021110020284001094008024210008a0)]),
  (93682098951578, [(3,0x415008003040004908)]),
  (74065139270690, [(4,0x105010400c080082500010510)]),
  (80857879729324, [(3,0x412024002502000508)]),
  (75080944182319, [(4,0x26200400c201003040020940)]),
  (30515248258228, [(3,0x10015000803042000a40)]),
  (31757072347580, [(3,0x10012400803020040940)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 17 [(64,10,0x1c01004360040100c0100c01004050040101c0100401004050040500407004010040101c01004360e00300c0700c0b0140501c0301c0500c380140500c050140301c0300c0301c0300c36f1c1405c17),(64,6,0x1450c90c50c32430f60410410410450412410410411410490410412410762410c10c10050411c1041045045047041041),(64,11,0x20140080500202400801002004048010020db1c809006025e400300600c04811006024028030220140280300a0140180900601401bc800600c1b01406e0dc1b83701200c0580300602c0280501200c0480500606402803),(64,6,0x410413c104104114104b0410413c10762410c10c10010412410410450450490410412410760410c10c1041041241041),(64,12,0x500100700100100100100700100103600ccd9cd1cd1cc1cc100a3c73c73c73bf3bf3bf3bf00e63963963963900900300b00300300b00300901700300900500300f005003005005003009003005003003009003003036001001001001001011),(64,6,0x4104d0451411411c1041047041d890c32c30c52490c91433c51431452431430c90c3d810412c1045041047041041141),(64,6,0xc33431492432450cd1451431402431430c90c3d810c10c10450411c10410451411411c1041047041d811c9041045041),(64,6,0x411c10763410530401410411c10410450450470411411c10764010430411410411c10410451411411c1041047041d83),(64,6,0x1c904b0470410411c10762430cb0c01492432450cf1450c50c90c50c32430f62410410401410411c1041049045047041),(64,6,0x1410470410411450450470410411c10762474410401410410413411450450470410411c10762430410401c10411c1041),(64,6,0xd880410c10050410470410411450450470410411c10760c30cb0c02470c71433c51450c51c70c50c31c30f6043043040),(64,6,0x1c51451c7145d8104144104504104104d0450450411c1041047041d8104104104704104704104704b0411c1041047041),(64,6,0x3412411410470410411c107618534d44d14d3453c514d1453c500d34514534f145d851c72d51511c51c514f1451c5147),(64,6,0xc52490c91433452431400c90c50c32430f60410410411410470410412c11410470410411c1076041041041141041041),(64,6,0xc3d832c30c30c55c37c50cf1450c51432c31430cf0c3d892c32c30c92490c90cf4c90cb2432432430c90c3d880cd0cd),(64,6,0x470410411c10761836c33c31492432450cf1450c50032431430c90c3d836c32c30c92432450cf1450c514b2431430c9),(64,6,0x410472413410470410411c10760cd0cd0c92490c90cd34d2433400c90c90c32430f60c10410411c10470410472c12c1),(64,6,0x2dd1491c51453cf1451c51471c51451c7145d870414410450410413411450450411c1041047041d88041041047041047),(63,6,0x10510411410410413411450450411c1041047041d8935134d14924514534d1453c500d245145249145d871c9)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 52, 648, 800, 1216] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 52, 648, 800, 1216] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_52_648_800_1216
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_52_648_800_1288

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  (66154861267459, [(27,0x3c002006800011880000e080003810000e02080144000850400054040105008021210100480a001140001441080110200243008010900024120009044080404880100c4003200004c2080029000409404002440800890)]),
  (77178743720964, [(22,0x2070000819000046100401810000d1020114024004840041204004480810110400144080090900014208801048001410804100c0043100014a40008284002094020024401008a0)]),
  (47901109323269, [(26,0x10680000590000260800814802005080201410080500800320410048080051404004440801104001440a0010a020042100810820084140021048200404801100c000b080400a4000428404009404012300100890)]),
  (18436645990669, [(23,0x20190000461010018204006020081480020508020141000249000092100044500801110010441020110220042420010120084030020c800013100002a1080024400808c00082280010890)]),
  (2859832748558, [(13,0x5410002501100114000844410010c001042100410820024110040c400402902000a100202280004890)]),
  (12178820215057, [(20,0x2006800401420004501020124008048110012024004280005084008420900104400841080210120043200200c200142902000a1010424404008c0000a280002890)]),
  (28839414170131, [(10,0x10680004180800852000214100024440009012200290010094002024410008a0)]),
  (1855569807892, [(15,0x38400405011001202000c3008010a020042100410500014110040c402003080800a4040025000809100402280004890)]),
  (102434032201881, [(17,0x414200105008201240080450002111020043000810a040042120010820404140020c800043100080a40000a5020009104002280020890)]),
  (2422658848154, [(8,0xe80000520400441400110480403100040a100012280020890)]),
  (89085217775900, [(8,0x25100081404400412100104200832004009408002440040890)]),
  (84802428147104, [(6,0x248100090420023200010c400102502000890)]),
  (91657321645090, [(4,0x10414008104800224400208c0)]),
  (57279839970342, [(5,0x3c000085101002a1010024400408c0)]),
  (88932048077738, [(3,0x2140210024400808c0)]),
  (83689619032366, [(3,0x100148001024402008c0)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 13 [(48,12,0x500100100100500500500500100100b001001036001005001001005001005001001001011001005001005001001001005005005005001001015001001036008cd1037cc10063c7),(48,6,0x4c95c71f61453c114104b04b0450411410410051450412c1076045041141141041045045),(48,6,0x1c70c01cb0c70c30c70c33c32c33c32c32c3d8c4c71c71c71c94471d33c71c71c93c9251),(48,6,0xc31c70c32432434c32431c3d8334334d0c034f0d10c30cd0c33c33c33c33c3343d832c3),(48,6,0xd10c90c70f6dc30c334d0c02490c30c32490c32432433c32432c3d830c31c70c01c90c7),(48,6,0x2c71df6c71cb7471cb2c71c72c72cb6592cb2c7d884c30c71c01c90c70c30c71c30c90c9),(48,6,0x5104104b04b0cf0410c1076237ddb1451c56c514b1471451451451471451452cb145d9b),(48,6,0x76df7dc82c71c75471d54471cb2c71c744b1cb2d154b2cb1f6df70410413412c1041043),(32,6,0x37df7df7041041051041051057051041051051451041541)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 52, 648, 800, 1288] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 52, 648, 800, 1288] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_52_648_800_1288
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_52_648_800_1296

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  (2836327411075, [(23,0x801a00000e08000380801052000094400105010041402080480a0011400204420005104200440880109000241100210122004030800c408002900010a1000825000408c00082280080890)]),
  (6706921778180, [(24,0x2068001019000046100081820100604020142001050100114024004840041204040441001110200242400050822004120041044001404880100c0103200010c40001284003094001023000408a0)]),
  (110575440035973, [(23,0x841a00002640200182002052008014200805009001210000c81000514000444220010a0020420802105000841204010120044030400c40000b080040c0880029000409084002300010890)]),
  (71213204123917, [(10,0x400610002140800249004011020013100100c08000a8400808c00082280010890)]),
  (84746585037073, [(19,0x10019004005200101408004501008124008048110012024004280005084008420808105040041100210420203080010a4080028404008c0000a280002890)]),
  (81615972303379, [(23,0x41a00010610010182001060200214800405082001408080442008110400444088010a0002424001108200841200090120804030800c20200290010094080024200808c04002280010890)]),
  (107408685025812, [(15,0x344000850201014040104841001202002441000908401041400050444103100002c0820029000089080402280004890)]),
  (36984020384149, [(24,0x22610002182004052000114080105008401210100480800914040044200411020404280101084020420800904800241080410124103201000c08000a900008a1002025000049080022280040890)]),
  (94936495340822, [(16,0x4407000021810040508010140400449000812040104808081090080421000900c8003200100a400022840010908000a3000108a0)]),
  (14517295142298, [(15,0x3c00000e800003880004490000520400443000110500044110800c800403102000c0801028402009080012280020890)]),
  (106677336711452, [(14,0xe040009440020501020124004043010010420083200400c400083080400a4010025018009082002280040890)]),
  (23229777001888, [(5,0x801c0000248100409400022282000890)]),
  (29844759970338, [(5,0x2011040204110200a1001024202008c0)]),
  (72652367403300, [(3,0x218082003202000940)]),
  (10329979558185, [(5,0x10105000832000109400012280020890)]),
  (45664920839340, [(4,0xd02080104220024200808c0)]),
  (29262695508397, [(3,0x51042003200080908)]),
  (22643772504366, [(3,0x401880000a900080908)]),
  (90924493181779, [(3,0x3c000012902000890)]),
  (73139595972824, [(3,0x80144004024202008c0)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 13 [(24,11,0x1a0340281300a0140680501602c0980501a0140280501a03c0280506c0331cbc7),(24,6,0x3d704104154b3cf74b04f041d9314b145345),(24,6,0x41545245145049041d9704104104b2c1055),(24,6,0x34514534f145da5141041045241045141141),(24,11,0x120240280506c0140280700a0171d00501a0140380500a0340280501a01c09805),(24,6,0xd8514b2c55492452451491452cb540245145),(24,5,0x84a7084e52842108665694a50d421),(24,6,0x34f4cd4cd3cb2d32cd2cd2cd3cb2f6305141),(24,6,0xcf2c30d50cf0dd0c33c30f64cb2d52cd00d),(24,6,0x530490c90c12410765c30cb2d500b0c3543),(24,6,0x2492c12410764430c10410070411c3041041),(24,11,0x20041b63902202408801002004000090020040680900203c0080100205400809),(24,5,0x18c2101c2138c6108421985a368c35),(24,6,0x15f44544515114b2c52d11451597c5176203),(24,6,0x1c30410410490490c90c1241076445151167),(24,11,0x1e0440780f02603c0980f01e0441b00ac738e4088030020040480100601c00801),(24,11,0xa0140680f00a0141b01102603c0780fc740440781101e0440880f01e06407813),(24,11,0x6d8e71c81104602c0880501a0140680d00a0140280d00a02c0581500a02c06805),(24,6,0x45544f44f44f44f3e13d33d13cf4cf4cf3d1),(24,11,0x603c078030060540780301e00c0e80300603c0180306d8e71ce3901004c0780f),(17,11,0xc738e71ce39c7200c018030360540180f02a00c0a803)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 52, 648, 800, 1296] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 52, 648, 800, 1296] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_52_648_800_1296
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_52_648_800_1344

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  (38020749820419, [(24,0xf000003900000e200801840000e080041480010504004140801050100414020084840201202001441080110220042400090442004031000c800403042000a4000428401009100102300800890)]),
  (37129333518605, [(28,0x4007001001a0008064000058804046100081480020508020141000249000092102004440401108080441020110200143000050a02004240011048004410a0010120084030002c100403020002a1080024400808c00082280010890)]),
  (20452159302158, [(25,0x11900010620001184001052000054100205021001240008444010110401043008010a000842400410840104209001044400410a800c800203081000c108002902000a10000a4402009084002280004890)]),
  (23173936498961, [(28,0x4006400401820100508100141004050200114040204900201204400480a001108400428000508400842080810504004110021042008404804100c0043200080c200203040050a40800284000491040024204008c0000a280002890)]),
  (64023786258963, [(25,0x41a00010640010182001060200214808005080021410080442008110400444088010a0002424001108200841200090120804030200c202003040400c08200290009091080024200808c04002280010890)]),
  (41644541140246, [(14,0x4407000021810080520008140200848400030488003082000c100402900008a100402440010908000a3000108a0)]),
  (23313388164506, [(17,0x3c00000e8000218081005010101402001481004110210042080110500044110800c808003042000c0801028402049080012280020890)]),
  (24214031737116, [(8,0x200604000520200842110010480083200800c080012420040890)]),
  (49618014114464, [(3,0x8018080023200080910)]),
  (82861228622882, [(14,0x106800021810800602002111040044080810480013200100c20000a900010a10002244004090800123000048a0)]),
  (81448460425508, [(18,0x862000118200086040021808008500880121080042100210440083200002c200013040004c088002900400a1008024201008c04002280020890)]),
  (26803293067561, [(7,0x200140408048081010500803040200c0820028404008c0)]),
  (36877417764012, [(11,0x54020104808081110400430010108400241108010420043020100a4008024400028a0)]),
  (1843624298925, [(3,0x110500803040100a40)]),
  (26515690717486, [(4,0xd0100050500403020040910)]),
  (48692598006831, [(3,0x2120440030201008c0)]),
  (27221013040308, [(3,0x1014042003022000a40)]),
  (36993496566329, [(4,0x248101010500023020040a40)]),
  (75325893619772, [(3,0x112041003020010910)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 13 [(64,12,0xd00300300303600100100100900100700100100100100100700100500700100100500500500500700900100500700103600d00900500700500700700500700d005015007007005005009005005005005007009005005007007036008ce93c7),(64,6,0x2451451472451471f63091452451c71d51551c71471491401451c91451c7d830c32430c334d0c334f0c30c30c33cd343),(64,6,0x1cb0c71c30c30c30c51470c50c30f60c30c90c00c51cb0c31c70c30c30c51470c50c70f63491531401451cd1551c7145),(64,6,0xc30d50c00cd3430cd6430c30c30d524d0cd0c30f62c52c91401451cb2c71c51c52451451472451471f60c30cd0c00c5),(64,6,0x1c30431c1d8b2492c91c71c72c72c71d32491c91c71c91c71c7d8c0c30c90c01c72c30c71c30c30c30c71cd0c70c30f6),(64,6,0xc30c30c35495c35430c3d810414cb0c10410431c10c30410c11c71c30430c1d810c12490c10410430470430410c11c7),(64,6,0x1c71cb1cb1c74c72490091c71c91c71c7d830412490c10410c11c10c30410c11c75c30430c1d830c95490c35d50c37d7),(64,6,0x1f62c51cb1471451cb2c71c51491451451472451471f62c51471471451cb1471c514d1451451472c51471f62891cb249),(64,6,0x1451473c51471f624514b1451c72c52c71c51491401451472451471f62451471471472c52c71c514914514514d245147),(64,6,0x9590c30c30c3649743643243d810412411c10410411c11c10451411451c90451c1d883451cf1c514d3455471c514d145),(64,6,0x4470410411411c11c10451411451d30451c1d891452451471cb14b1c71c52450051451c91451c7d830c32430c37590c3),(64,6,0x1470761451531451c72c51c71471531401451472c51471f60c30d50c30cd3433570c30c30c30d534d0cd0c30f6193041),(64,6,0x1411456cb0451c1d895495492498555636592492592495498c9559249d8804104d1c10410451c11470411470451474c1),(64,6,0x470451c10451c11451d30451c1d8514b2451471cb2c71c51c52450051451c91451c7d810415411c10410470451c1045),(13,5,0x10ce6708421)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 52, 648, 800, 1344] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 52, 648, 800, 1344] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_52_648_800_1344
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_52_648_800_2120

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 8 [(8,10,0xf1fc7f1fc7effbfeffbf)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 52, 648, 800, 2120] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 52, 648, 800, 2120] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_52_648_800_2120
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_52_648_800_2128

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 6 [(6,12,0xcd9cd1cd1cd1cc1cc1)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 52, 648, 800, 2128] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 52, 648, 800, 2128] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_52_648_800_2128
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_52_648_800_2192

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  (39814900536065, [(28,0x4068020019002006100011820000e02008150080052000814400205080081410000d0208012400014840005204200450040110220043000410a0010421004108220041108010420024030802c200013020040a400022502000908)]),
  (90797257622915, [(18,0xe08008180801052008014400105040041408010501004140208048080051042004408009044008404880100c0023400080c208002900020940)]),
  (66905152094341, [(17,0x8014200805008003204001450000511000444220010a0020420802105000841208010120103400002c200103022000a404002500040908)]),
  (18437721102861, [(3,0x9202000b020200940)]),
  (11656064182798, [(18,0xe8000094044004900003210800450002111004044110010c0200428004108401042080090444004108200d000103100002c088002900200908)]),
  (28976861512211, [(3,0x10011041003020100940)]),
  (45651784317333, [(15,0x101480000d0800034100045020003402020481040120202044100090480204031000c400803081000c082002900004908)]),
  (88397499904022, [(5,0x818200405010020c408003080010908)]),
  (28373230956697, [(3,0x41c000202900200908)]),
  (111190707213728, [(5,0x950008044084010500043100100908)]),
  (15612781855778, [(6,0x1050110010120403100400c080082500040908)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 7 [(64,6,0x4cd24954dd810410410413c504104d045341040041145041141d9104104104104914104d045241041041145041141d86),(64,6,0x1430410010451410430760410410410551410411c514b0410410451410450761093d334d34d24d24934d249253249249),(64,6,0xc30410c11450c10400411450410c1d81041041041245041341145241041041145041141d860410410410430c10410c5),(39,6,0x30c30c50c30c32450c51450c32452451450c90c3d81041041041)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 52, 648, 800, 2192] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 52, 648, 800, 2192] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_52_648_800_2192
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_52_648_800_2208

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  (46057938854272, [(22,0x100700080180804054004014104005008041240080484000520404044200031020204300011090001421000900c0803400200c10080b020020a40000a8400209400202441000908)]),
  (101387551837441, [(26,0x40680002190004060400038080205402001480000d0200814040205008801240001481080114010044088010c0010421004108220041408010480024030004c400803020040a40000a8400089400042442000908)]),
  (38020699489667, [(18,0x20602004148020251000414100105020041404080480a001140801441080109000241100210120023400800c400013022004a400042840084910)]),
  (68363324791812, [(21,0x81a000046100401810000d1010012100044808101104002424000508220041200410440014048008d001003100008c10000b020010a4000928408209404002441000908)]),
  (88530512589325, [(13,0x814800085020009210002480801114020044404011080804108004c40000b040408c080802902008910)]),
  (11655528394126, [(8,0x150420011108004420080d000103100020a408002840008908)]),
  (108528960539410, [(6,0x1005200041404000c4400410420083040008908)]),
  (29001188152598, [(7,0x100190008052000034080405012000c10000a900080940)]),
  (101334520574105, [(5,0x1010501003400020c100202900002940)]),
  (83667380965791, [(11,0x3408001480900111010041402010424003400200c104003020020a400402840004908)]),
  (23229776991648, [(9,0x4011400024108010c400803040200a4080428400409400202440100908)]),
  (30379125920673, [(7,0x21110800410a000d000203102000c080802840800940)]),
  (49910761259429, [(3,0x2014400013020002940)]),
  (4503955547174, [(3,0x1011101003041000940)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 9 [(64,6,0x4c71cd1c1d810c10c70010c30410530cb1c10410430c31d31c1d811c10c70010c30410470d31c10410430c31d31c1d88),(64,6,0x450410410c30c55450761830c30c02c30c30c70c70cb1c30c70c30c31d51c3d871c134701334104704754d1c1041047),(64,6,0xc30c32431432450c31430c30c52450f60c70431400430410411430450410410c30c52450760410431400430c1041143),(64,6,0xd830c10d90010c10410475c11c10410430c31d71c1d810410c70010c30410475c11c10410430c31d51c1d860c30c3005),(64,6,0xc30c55450f60c70431400430410450d30450410410c30c54c50761870413c700f3c10470476c11c10410474471d51c1),(64,6,0x2411410410430c3153141d861c11450011450410451570450410411d31c54c50760c50c30050c30c30c50d72c50c3143),(64,6,0x451410411452c1141041047447153141d8f0412470093c11c12492411c10410474471d31c1d830c10c50010c1041143),(9,3,0x7368)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 52, 648, 800, 2208] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 52, 648, 800, 2208] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_52_648_800_2208
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_52_648_800_2240

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  (31018807513729, [(28,0x4068000219000406080101810000e0200815008005200081440020508000340802050100814022004900005210001481080114010044080410a04004240801044200410800900c200b080004c100013020002a100202442000908)]),
  (46816792511875, [(20,0xe08008180820051000414100105020041404010500820120280045000051042004408801090080420800904408041080210122004030008d000203080010a10)]),
  (50702419286404, [(14,0x80052002014200104810101104001420801105020041200050120023400020c200023040002c080092840200908)]),
  (14124298995205, [(12,0x805041001110000c21008108200841400210482004048002c201003040040c080042440040908)]),
  (53605983072781, [(10,0x4006020201410002480840111010044202011041003080008c08000a842000910)]),
  (11656068409870, [(8,0x1504100124000844400410840803400008c088002840008908)]),
  (2612822447382, [(11,0x101c002004840041202000c4200050a00024212000d008803082000c100802840010908)]),
  (38880767181858, [(4,0x805400100c201003020008910)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 7 [(64,6,0x145041141d8104104104104104d04d0471410411c5145041141d8d04104104b04104104d04b1410412c5145041141d86),(64,6,0x2490400471c71c10470760413c10411c10410412412490410471c71c10470761010410411c104104104d0471410011c5),(64,6,0x410410c12490c10013431450410c1d810410410490410412412491410412c5145041141d860413c1047041041041241),(39,6,0x30c50c50c30c32c50c32cd0c33432c31450c30c3d812410410c1)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 52, 648, 800, 2240] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 52, 648, 800, 2240] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_52_648_800_2240
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_52_648_800_2312

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  (22173998219779, [(20,0xe2000038200105400801440008504004140200848420011400014410801102002430080109000241102010122004031000c802003100200c108002900010a10)]),
  (47901129770501, [(19,0x8188002052002014100805020201402400484000320410048080051404004440005102020420802105000841208010120044030002c201012900080a10)]),
  (89769451719305, [(15,0x10584000252000052404004810801202800c4400031040014302001090001410a000c800013080020c104002900002a10)]),
  (71178845958413, [(11,0x81480020508002140800249002012040804808201084080420a020c800013100002a10)]),
  (20452027181582, [(9,0x9404400450002111001042100410820103101000c108002902000a10)]),
  (99084900835983, [(11,0x1001420001501010120408045000050a00804120028c802003100200c100012900008a10)]),
  (39157934213264, [(5,0x540810042081010502003200400a40)]),
  (82547607904529, [(12,0x4050200114040014210081050400411008104200c3200020c400083081080c100042902000a10)]),
  (108551842923411, [(7,0x2188001060400090121003080800c103002900080a10)]),
  (76045753135257, [(3,0x1018100083200080a40)]),
  (47676860204066, [(4,0x805400100c20000a900010a10)]),
  (54619377121709, [(3,0x114400803081000a40)]),
  (27082213754979, [(3,0x54404003080100a10)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 6 [(64,6,0x3cb045041d810411c70472411c71c12410412c11c73cb04f041d911550d90c33c31430c30c50c50053c30c33c50c3d86),(64,6,0x14314014f0c30cf1430f604104504b3c90412c524504104b04924f2c11510761850410470472c11451411410412c11c7),(46,6,0x530412c134b0412c52c504104b04f34d2c11410760d15435c30cf0c30c30c3)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 52, 648, 800, 2312] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 52, 648, 800, 2312] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_52_648_800_2312
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_52_648_800_2320

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  (31143364715777, [(21,0x1018800406082001480020510008140802050080052100014810801140000c42200110410044080410a0400424004108401042088010500024030002c800013020040a40)]),
  (31410602836101, [(16,0x20620008148020050802014100805009001210000c810005140020420802105000841208010120044030002c200103022000a40)]),
  (80951880420617, [(14,0x4060208015002005080009410200502004120208044200050c080042400050428003200004c20000b021002a40)]),
  (36395050449163, [(6,0x4510100110402044090010840803082000a40)]),
  (2859975354894, [(4,0x250100090440823022000a40)]),
  (14378918779153, [(6,0x450110010440084048010c800203080050a40)]),
  (81997981358372, [(3,0x4010482003202000a40)]),
  (66368301959720, [(3,0x94040803200008a40)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 5 [(64,6,0x4d2c52c1d831450c70c52c30c31431471c50051c30c32c50c3d810450410c32410411410410450410410432450c1d86),(25,4,0x1551551f1115111151111)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 52, 648, 800, 2320] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 52, 648, 800, 2320] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_52_648_800_2320
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_52_648_800_2368

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  (53445282611712, [(20,0x200620080182020060201015001005080401410400500804124040048100111100404420003102020424000508400141100110120024030200c20000b020402a10)]),
  (22360156704001, [(21,0x1182080060220014800205100081420020d0200814040205008005240001481000310810044090010900104210041082200414000900c000b200004c200803020080a10)]),
  (38020699488899, [(8,0x10504020120200144100090440084049000c800023080010a10)]),
  (41906326264196, [(4,0x404410801048000b020004a10)]),
  (36971418979593, [(10,0x2005400801410010480880111000143000050428003200004c20000b021000a10)]),
  (71213205565709, [(4,0x404280020c801003020002a10)]),
  (38880766657570, [(4,0x204120008c800403080010a10)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 5 [(64,6,0xcd149143d810410c30430c10411410450490010430cd049041d810410c30490c10412410470492c10430c7049041d86),(25,4,0x33933533333593539b333)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 52, 648, 800, 2368] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 52, 648, 800, 2368] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_52_648_800_2368
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_52_648_800_2576

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 5 [(5,0,0x0)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 52, 648, 800, 2576] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 52, 648, 800, 2576] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_52_648_800_2576
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_52_648_800_2624

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 5 [(5,0,0x0)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 52, 648, 800, 2624] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 52, 648, 800, 2624] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_52_648_800_2624
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_52_648_800_3080

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 52, 648, 800, 3080] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 52, 648, 800, 3080] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_52_648_800_3080
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_52_648_800_3088

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 52, 648, 800, 3088] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 52, 648, 800, 3088] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_52_648_800_3088
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_52_648_800_3104

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 52, 648, 800, 3104] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 52, 648, 800, 3104] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_52_648_800_3104
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_52_648_800_3136

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 52, 648, 800, 3136] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 52, 648, 800, 3136] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_52_648_800_3136
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_52_648_800_3200

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 52, 648, 800, 3200] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 52, 648, 800, 3200] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_52_648_800_3200
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_52_648_800_3328

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 52, 648, 800, 3328] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 52, 648, 800, 3328] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_52_648_800_3328
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_52_648_832_1216

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  (24054263383557, [(29,0x9a00001640020150020050802014100805008041220000c810401202001440800308402042080210500084120003044200404801100c0103400002c200113020100a200102480140908008228001089001021400405201001440040508)]),
  (108465839184398, [(27,0x1190000462000118400015040009404000c88002111080044201011048004408041090010421010108200841400090441004108200d004103040008c08020288000291008024200808a0001224010085000a1480002508)]),
  (55766015099412, [(26,0x8007000005a00000e102001820800602000550000850201014044004881001202080448002110800244104010a000142400030480104048004d00000b020100920020244008890808022800148900021482000510)]),
  (79578670011670, [(30,0x407001001a0040461000818200086040003408040501008140200148808012100204810401120020442000910400142800810900024210041082008414008104801041080210128003402000c20800304010091000424200108a00021480800510)]),
  (63401373544601, [(15,0x41c000406040009808004502010121002844800810a01003400100a2008024200208a000822420005200021442000508)]),
  (26962827583772, [(15,0x1001840002540008142000250200814042104440009108400410801100c0083082000c1000424808009082002280040890)]),
  (29277052670624, [(18,0x2620080180800254000814100014809001120004441020110204042804010440024109000c20400302018091004024200088a08002240200510)]),
  (76264162001954, [(7,0x21810000d08000900c10030200089100012281000520)]),
  (92993332451620, [(8,0x86020801210000b080004c1000130200029204002280020890)]),
  (100161467261990, [(4,0x84808400c10000a4200028a0)]),
  (83994981043114, [(3,0x818200082240020508)]),
  (64448842498350, [(5,0x812100404480010c200012880020890)]),
  (45989903504179, [(3,0x300c0083082000910)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 18 [(24,12,0x3001001020001001018003003001fd60030010010010010030010010369cb014017017),(24,12,0x1001009003003001009001001001001001003001001036018001001003fcefce001001),(24,6,0xc10c10410410c10762410435490410c1049),(24,12,0x9cb01401701701f01f017017009001001003009009001001003001001009001001009003),(24,11,0xa004028050020040480100201402805002014008010020040080d0020041b619),(24,6,0x41241047145045041041047041d89041145),(24,12,0x1001003001001036cd93d701401f01f01f01f619619007001001005007005001005005),(24,6,0x761410431450450c10c90410c30c1141041),(24,3,0x2fd3591c96d9649259),(24,6,0x450c10c70410c30450c10410410c1076141),(24,6,0xc71c50c30c50c30c31430c53f61410c3147),(24,12,0xccd901f01f01fcc1cc1cc100e9cb01f01f01f01f005005003003005005003005003007),(24,6,0x410450c10490411430c11410410410c1076),(24,6,0x1411510412c51411410410412c10761410c5),(24,6,0x490c30c12410410410c1076141145041045),(24,6,0xc11410410410c10762410c90410490c15c1),(24,6,0x410412c10760410c50410450414410450c3),(24,6,0xc10760412cd0412cb0414410572cb341341),(24,4,0x135511531191153331511111),(24,6,0x411430412410490c3043041041043041d8c),(24,6,0x1c31c71470c30c30c30c50c314fd85043241),(24,6,0xc30c10c10410410c10767c51431453c3143),(24,6,0xc30c31c30c72f60410cf04104504144104d),(24,6,0x410c10761c30d12cb1c31c31c74c70c30c3),(24,5,0xfa0233942128c213842718c6118421),(24,6,0x2c70c70c71d31c30c31c30c30c70c31cbd9f),(24,6,0x470411cb1c11c7041041047041d870c31cb),(24,6,0x3471c71c71cd1c76767df1813471c10471c1),(24,5,0xffffffffe63b4ed6b4e739ce769ce7),(2,5,0x1f)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 52, 648, 832, 1216] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 52, 648, 832, 1216] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_52_648_832_1216
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_52_648_832_1288

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  (21260689542401, [(26,0x808640011182004060401018080205200081420400504008140402050080152200014812001202100440804108401042088010508004122001042000b200004c400013080008a1000424400108c0000a280020890)]),
  (63858255954435, [(18,0xf00000388000251000214100105010401220080480b001120801441020110220042400050440014031000c80a0028800049204002440800890)]),
  (31014286711812, [(21,0x81c00020640001184010060400034400805082001402004488004120404044100090902004120005042005404804100c1003100004a20001284100092000423001008a0)]),
  (50442525672965, [(22,0x26800005900020520020144020050802014100805008003204100480a00112000144080810820084140021048200404801100c000b080100a2000428400048c04002280010890)]),
  (23384448184589, [(25,0x1211840400608100180802052000814200805040009220002484020112001044104011022004240201044080410a0010120084030020c800013100004a20000a84020092080024400808c02002280010890)]),
  (2603473222158, [(12,0x460408010a00084240041084040420a800c800103100400a2002024800409100202280004890)]),
  (29389170508307, [(14,0x8520002111020043008010a000442080210480024048100c40080288020092002024400048c04002280010890)]),
  (11786950951444, [(14,0x8007000005a00000d10010140400148088010c020042800090840012880010a10040248008091008023002008a0)]),
  (88535461962012, [(12,0x400610002120401044401010c040041200210440083200020c2080028400109202002282040890)]),
  (20481039874720, [(9,0x40144002050080092040404301000c8008028801009200202440008890)]),
  (40216774383908, [(9,0x11a0020048402011040403200100c40000b0800029204002280020890)]),
  (58929107510310, [(6,0x4044420010504003200002a1000424800408c0)]),
  (1898602765223, [(8,0x450090010a02004140010c2008028800409100082300200890)]),
  (107796501118124, [(4,0x106800081012000b200200910)]),
  (11672283742510, [(3,0x50500042480020890)]),
  (88002315639988, [(3,0x20120402024401008c0)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 13 [(48,12,0x700300300d00300300d00b00b00700700700300900700303600301500900900900300900300301300300901100300d00300300d00b00b00b01d00d003009009003036008fcd9cb),(48,6,0x41041241249d870510411c10410550411d15414590410414411c7d831c92470c70c31c9),(48,6,0x3cf24104f04104104904124904d2c104104904d27621504104104104104904124d24134b),(48,6,0x4904124d141345041041241145db714114104504104104104744504f141041049045176),(48,6,0x14f3571491451763cf24934f2493d92497cf24924d24f35934924d276315041041041041),(48,6,0x1761410410450410410410475c504f14104104904517614f1493451493c514914f34524d),(48,6,0x4c94c30c30cd2c32cb64d0c9343d88df71451491c51473c52451c73451cd14f1c7149145),(48,6,0xc9243db7df721b2410530410410490412490532c90410412416c9db7dc30c92490c90c3),(29,6,0xdf7df7dd524b2432430d30c94434430d12c32cb5d1)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 52, 648, 832, 1288] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 52, 648, 832, 1288] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_52_648_832_1288
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_52_648_832_1296

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  (85286672597125, [(27,0x841a000026402001820020520020144020050802014028104880003204100480800512080042800810820084140021048200404801100c8003202000c40000b080040c080402882000a1001024800409088002300010890)]),
  (102534216823821, [(30,0x2680000588040461010018204006020081480080510008142000850200092020c044800211081004410401102040428080109008041420010120084030020c800013100400c200023020004a20000a84200092004024200808c02002280010890)]),
  (80899370686737, [(16,0x400640100148000450104012204004840201204400424000508400842090010440084108210c2080028404008c0000a280002890)]),
  (40392877310483, [(15,0x41900200620004181000848808010c000242400210480044108100c400802880800a10080248200090800123010008a0)]),
  (108542556455444, [(12,0x40501100121000242100050444003100002c08004284010092000224202008c00802280004890)]),
  (92223015533846, [(9,0x101c0001050080812040083100008a100082480010908000a3000108a0)]),
  (24368706564249, [(16,0x1070001018100105008005210200430100108480042082010440083200010c40040288100092008024200208c00082280020890)]),
  (39704020685215, [(6,0x2005010200c8000228800809200202420800890)]),
  (20481023097504, [(10,0x1050200092040024109000c800043101000a2004024800029080022282000890)]),
  (32043782701602, [(3,0x1010c01003020004890)]),
  (40216774383908, [(3,0x20140400828801008c0)]),
  (10879726983465, [(3,0x10010c00103080020890)]),
  (20468376764718, [(3,0x50420403020020890)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 13 [(24,12,0x300900100100900100100100300300d00100900100100100901100100103600c6399cb),(24,6,0x2410430c3341241041251041d8d043041041),(24,6,0xc3341341041351041d8d0430c10410c9041),(24,6,0x241041259041d8d0430c10410cf04d041043),(24,6,0x145041d810430410412410490410430c34c1),(24,6,0xd810430c10431410450410430c35c1141041),(24,5,0x18423484290842318da1484214c421),(24,6,0x24d1c94430c30c71c93431c91c30f6201043),(24,6,0xc30c30c71451431c51430f63430c70c30c3),(24,11,0xe01c0480d00601c0480700600c1b6390160140180300600c0180300a02c02805),(24,6,0x491c10763031c70c30c324b1c92c30c30c3),(24,6,0x762c10c70410432410490410430c30c9041),(24,4,0x731113911911333339111971),(24,6,0xc314b1450c30c30c30c51431c51430f62c1),(24,6,0x3410410c30c30cd04104d1c10762c50c3143),(24,11,0x200c04801002004048070020041b00ac738e40680100e00c0080100200c0a801),(24,6,0x41347041d8b0c30c10410c90410410430c7),(24,11,0x6d8e71c80d00e00c038010020040180f0020340080100200c0180700200c06801),(24,5,0x684317842d084231b463684216c421),(24,11,0x2004018030060340180301a0040080101a0440080106d8e71ce3901000401803),(17,11,0xc738e71ce39c720040180d0060040081101e0040080d)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 52, 648, 832, 1296] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 52, 648, 832, 1296] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_52_648_832_1296
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_52_648_832_1312

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  (4630534360321, [(30,0x40680202190004062001118200406042001480200510100141002050100814020014880005204800480800910410044088010c00104210041082200414080104800241120010420024030004c800013100200c0802624420089080042300020890)]),
  (636379300355, [(25,0x388040060800094400085040041404100488002121008048080211108004422001104200440880109000841400090442004031000c802003100100c10a002880010a1004024404009080202280800890)]),
  (50442542450181, [(24,0x26800005900002620008148008051002014102005010201402000c8104012020044420005102020420802105000841208010120044030004c08240288001091004024200048c04002280010890)]),
  (40976634360077, [(26,0x80640000588040461010018204006020081480080504004140400248800092101004420201104080440880109000841220010120084030004c40000b040100c080112880002a1080024400a08c02002280010890)]),
  (20581626233364, [(17,0x2001c00000e10010344000850210012020014240009084000c1200050440104048002c08004284001091002024202008c00802280004890)]),
  (94421099207958, [(19,0x1101c0000860402014800405020081402008484008120400844400050a008042100030480883102000c100022880008a100402440010908000a3000108a0)]),
  (88535461962012, [(20,0xf001001840000e080801810004502002120401044401010c000842110010484004109020c800083102000c100202882000a1080024410009088002282040890)]),
  (20687147963040, [(13,0x80190002050081010a000441100090424003200010c400802880010a1002024401009080082302000890)]),
  (40839864189474, [(16,0x1068001010c0010428080108404042080210500204110100c401003020080a20004284000891001024202008c00012280004890)]),
  (85318060287014, [(11,0x340200848101011104004049000c800203020008a20000a84000290880023000028a0)]),
  (22371692450344, [(16,0x2006800081840020510040120201042080810500014108200c801203040040c080202880400a10040244001090800223020008a0)]),
  (107617934514473, [(3,0x200104408030404008c0)]),
  (28712939932077, [(8,0x260202010c02003200002c108002880080a10000a4400048a0)]),
  (82041027920174, [(6,0x20061001011100403020004a200202420020890)]),
  (61784481596213, [(3,0x210122003040010908)]),
  (1111637399607, [(3,0x20010120403102000908)]),
  (22223380831038, [(3,0x58100103020100a20)]),
  (88118410805825, [(4,0x2004048400c800803102000910)]),
  (103740642237129, [(3,0x381000830200808a0)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 13 [(64,12,0x100100500103600d00500700700500300300d00300500300500300300300300300d00000d00500300500300d00500303600900100900100100100100900100100100300100100300100100100f001001001001001001005001036008cf93f7),(64,6,0xcd0c91431433450f63010411c104d04104704134704104f0410410411c1d810470410410410470416c5041051041041),(64,6,0xcb00b0c30c30d10c94431c35470f62451c71430c90c50031430c30d10c91431435450f624524d1430c90c50031430c3),(64,6,0x5471c71c32c32c00cb0c30c30d90cb5431c35470f61471e51451451401c51531471512491451495451762471c71c30c9),(64,6,0x41041141d890410410412410412c104b0412c9041041041141d8c4472c71c32c32c00cb0c30c30cd0cb4431c33470f6),(64,6,0x2c51c50072c51453cf145d891c71c72472472c72c92c71c72c725144724f1c7d890411c10412410411c10470412c7041),(64,6,0x54b1cb1c72d52c71c72c72d55475d51c7d810410410410410470414c70414470410410411c1d8b1cb1c51452c5147145),(64,6,0xf62c36cb1430cb0c50c50c30c33400cb1431433450f62432432c30c90cb0cb0c30c334b0c94432433490f62951c71c7),(64,6,0xc10410410530760410410412c10410c104304104b0c104104105f0765435432c32c32c30cb0c30c334b0cb5432c335d),(64,6,0x411c1041447041041041141d8b0c71c50c32c31431430c30cd0032c50c50cd143d880550410413410410c104304104f),(64,6,0x64104d0410430410c10413c30410410418c1d810411c104b0410430410c10412c30410410418c1d81047041041041047),(64,6,0x3530f61c30c71c32c32c32c30c30c334b0cb4431c33470f61c71c71c91c74c74c94c71c74511c94511c95471f6181341),(64,6,0x32d50c70cd1c3d871478451451451c5153147151007445145455145d883cd3590c33433c33430c30c334f0cd543343),(64,6,0xcd0c30c30cd0033550cd0cd4c3d870cb1c70cb0cb0cb0c30c30cd0032d10c70cd1c3d870c71c70cb0cb0cb0c30c30cd),(13,5,0xf6b7231b46f)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 52, 648, 832, 1312] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 52, 648, 832, 1312] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_52_648_832_1312
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_52_648_832_2128

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 8 [(8,12,0xcd9cd1cd1cd1cc1cc1cc1cc1)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 52, 648, 832, 2128] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 52, 648, 832, 2128] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_52_648_832_2128
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_52_648_832_2192

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  (97975503003904, [(20,0x10610080180804054004014201005041001402008488020121040048100211200044440101108010430008108400141100110120803400202c081102880002920)]),
  (38839942964481, [(20,0x406800081480020502008140200448800052100014812001202002441040110201042100410822004140009044800410800900c000b080004c088022480008908)]),
  (88694854353411, [(11,0x415002005100021410400448002111080044100090c0080404880100c0203080008908)]),
  (32850356405765, [(21,0x5900080540008148008051008014200805040201402000c81040120200144080810820084140021048200404801100c0103400002c200113020100a200102480040908)]),
  (23384446022157, [(20,0x4006020081480020508020141000850201012200024810009202008442040110204042800110500084120201044080410a0010120013100002c080012880200920)]),
  (29526620996115, [(10,0x8005021001120008444100110420043001010a00203400400c080802880100908)]),
  (108441970086560, [(26,0x2006400009820200602000950002052000814100105020011404020500800322000248100052024004481001108400441020110204043000090a010041404110440024108008d000043100200a200402480100908)]),
  (14519712154658, [(15,0x2041a0002061000034200105010021110004428080108404042090010120024030100c404003080400c080202480040908)]),
  (40212479318308, [(11,0x1184000250801012108004210041082200404840100c4003100800a20000a480200908)]),
  (72160912808487, [(3,0x9c000012881000908)]),
  (13523058274856, [(3,0x94040103020080a20)]),
  (90272974522797, [(5,0x81404000c120100c408002880080908)]),
  (83773949600815, [(3,0x8011100403100002a20)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 7 [(64,6,0x35734d3cfd833c50c51433c30c30c314514314f0c30c70c3145d934471c71c72cd1d11c72cb2c72cb4471c734d1c7d86),(64,6,0x24d24d24f3c92492493f60c10431c104f0410410c10430c12410c31c10c10f610f34d34f34d3cd35134d34f34d34d3cf),(64,6,0x5cd44d34d64d34d34d45135734d451d870411c70415410411c10412c70490471c7049047d863c934924924f34944924f),(39,6,0x10471c104b3410411c10412c704b0471c704d047d8d34d35134d)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 52, 648, 832, 2192] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 52, 648, 832, 2192] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_52_648_832_2192
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_52_648_832_2208

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  (45198944870784, [(23,0x401c002006020101500100508040141040050080212200804841001204008448001111004044200810c04204240081084001411000900c0803400200c10080b020002a100202441000908)]),
  (35820734612867, [(22,0x206020809440010504004140410048802012024004480021110800442200110420044088010900084140009044008404880100c0023400800c400013020010a100202440400908)]),
  (66164301536260, [(20,0x206800011840004540000344008050820014024004841001204040441001108400142088010480014048008d001003100008c10000b020004a104002440020908)]),
  (93478312817677, [(9,0x21808020520002140800248402010c00013100408c080082842008910)]),
  (74871078719903, [(13,0x419001006040801480200502080140400148080411021004141400c404003041000c082002840080908)]),
  (20481039864480, [(7,0x1010c00024108010c400803040010a100202440100908)]),
  (30379125920673, [(7,0x801480800410a800d000203102000c080802840020910)]),
  (101789425539364, [(3,0x4014080083400002a10)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 7 [(64,6,0xc50cb0c3d8514124504924104504904114904104524504b141d811412430412430410430410c30410450c504b0c1d86),(64,6,0xc30c70c51431432c30f61450470c10430410410c10430c10411431413430761052452450c90c50c51430c30c32c3145),(64,6,0xc50c50c30c30c31c31450c50cd0c3d891411c30410c10410c10410c30410450c504d0c1d861471471431c31431c50c3),(39,6,0x504d0c104f0c10410c10410c30410450c504d0c1d890c51c50c7)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 52, 648, 832, 2208] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 52, 648, 832, 2208] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_52_648_832_2208
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_52_648_832_2240

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  (1218479768064, [(24,0x300700080182020060201015001005080401410400500802122040048100211200044440101108420424008108400141100110120024030240d000803080040a2010028400109200202441000908)]),
  (44616829732227, [(18,0x8604080944001050400414040804808021110800441080110208042080210500804108008d000203080800a2000428400089200202440020908)]),
  (30979929447428, [(25,0x81a00040640008182010060400115008005202003440080508200140200448810012104004810101104102424000508220041200410440014048008d000083080008c10000b020024a104002480020908)]),
  (14124298995205, [(26,0x26801001810080540008148008051008014200805040201402000c811001110001440a0010a0000c2100810820084140021048000c1108010120044030040d00000b080400c100103020100a204102480040908)]),
  (98553857377032, [(24,0x264001018202006020009500020520008144002050800814084004840801204040448080911000244088030a001041400050420044030020d000023042000c081002880008a10000a480900910)]),
  (58553785430541, [(15,0x9a000805040101220002480802110810044108010900084120201044000b040408c080012880002a100802482000910)]),
  (11934432559635, [(13,0x10019008005021001120040428008108400441080090122003040400c080802880080a100402440100908)]),
  (41079789913122, [(7,0x414040404208400c08000a880010a100202480008910)]),
  (66605053384996, [(11,0x11a00002510040140820048402011040084208801050000b080020a208002440200908)]),
  (18025190989861, [(5,0x814040084808010c100082480080908)]),
  (108957560284198, [(3,0x34020203021000910)]),
  (72268288039847, [(7,0x2140810048090010a00104120010c200012840040910)]),
  (59417821958188, [(4,0x244088010420043081000910)]),
  (90285590890925, [(3,0x814040803042000a20)]),
  (66181771938863, [(3,0x114041003080800910)]),
  (72378196300595, [(3,0x20014800083082000910)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 9 [(64,6,0x1c514d147d811c11c30413430510430410c31c10430c7043041d810411430433430410430410c33410430c5043041d88),(64,6,0x430c90410c32c10c10761871c11c30510c10510430410c31c10430c7043041d8514514514d4c51451533471471c51c5),(64,6,0x45d0414415c10516570414515c16410762c92492492cf54b2492c92cb2492cd3c92cb24d2760410490c10490c12410c1),(64,6,0xd851451451473c514514b24b1471c51c51c5149147d810411430432430410430c10c32410430c5043041d8644105f441),(64,6,0xc31410c10761451451452cf14514b2492c524914d1491452452761852451451494c514514b1cb1471c51c51c5149147),(64,6,0x1cb2c71cb1c71c71c91c7d860411430432430410430410430c90410c31410c10761410450c35c30410430410430d7041),(64,6,0x490c12410c10410c31c10430c7043041d8d2471c71c96c72472c91cb2c71cb1c71c71c91c7d891c71c71c73c72472c9),(9,3,0x33d9)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 52, 648, 832, 2240] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 52, 648, 832, 2240] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_52_648_832_2240
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_52_648_832_2312

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  (18325707522563, [(25,0x388040060800415002005100021410010500880122000848402012024004480021110800441020110200243008010900084140009044080404880100c4003200800c400803080200c10a002880010a10)]),
  (50442542450181, [(7,0x8148008050200032040204208021048000b080080a10)]),
  (92964904786569, [(9,0x105840040608100120410042800050428003200004c200082880002a10)]),
  (32131951768589, [(12,0x400610008148002050800214080804120011042800404a020c800013100002c100012880002a10)]),
  (72972229450254, [(9,0x94040104210101082400410a000c800123101000c100202880040a10)]),
  (40257445841040, [(8,0x2005202001420001502002120410042808010480403100200a20)]),
  (32849387033878, [(6,0x40060400812040804280020c408003040040a20)]),
  (64461504975520, [(5,0x1140400248101010a0000b100010a10)]),
  (72267346942887, [(6,0xe0420010840203200010c202002880004a10)]),
  (55652748853550, [(3,0x34048003080004a10)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 6 [(64,6,0x47045041d810411c70473c104f0410410413c1249047047041d811410c10434c1043041041041141443043045041d86),(64,6,0x4104b0492412c12410760470470471c904134104104104d0492411c11c7076185141047047241045041041041141249),(46,6,0x1510411c11c90411410410410450492411c114107604d04b2c12c90412c1041)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 52, 648, 832, 2312] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 52, 648, 832, 2312] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_52_648_832_2312
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_52_648_832_2320

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  (53995037892864, [(15,0x80188004054004014104005008201210400481002112004044200810c040042400810840014110011012000b020400a20)]),
  (111330343400461, [(16,0x46101001808020520008142008050400092020804480021108100441040110204042808010900084030020c80000b020004a20)]),
  (3424297685407, [(20,0x406200041500200520080144010050408014082005008401210001480900112001044081010900024210011050400412000300c0203201400c404003020008a20)]),
  (55665411953312, [(12,0x2006020011404002481100110840044101010c004042804110440024109000c800043100200a20)]),
  (22624588078244, [(6,0x250100210820084048800c800013020020a20)]),
  (66301763815976, [(8,0x1508004108202041200050421004048008c400103020080a20)]),
  (76644974957103, [(3,0x114040403100002a20)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 5 [(64,6,0x1451c7243d851c514b1453451471451c71471c514b1451c72c5d810c10c50c12410410c10430c10c104914b04b043d86),(25,4,0x335533575573333373359)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 52, 648, 832, 2320] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 52, 648, 832, 2320] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_52_648_832_2320
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_52_648_832_2336

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  (1218479759744, [(15,0x8188004054004014204005008021220400481001111004044200810c00204240081084001411000900c0803020400a10)]),
  (19975377551875, [(21,0x3880010540080144000850400414021004880005204080480800510420044080090c000442808010900024120009044080404880100c4003200800c400013020014a10)]),
  (50442542450181, [(9,0x21840020520080142000444200810820084140020c800013020080a10)]),
  (32166311506957, [(12,0x40061010018080205200081420008502040111000844200110428083200004c400023020002a10)]),
  (39157934366864, [(4,0x4005012000c800023020400a10)]),
  (59236727117974, [(4,0x4050102010840083100008a10)]),
  (98579804594583, [(3,0x90821003100008a10)]),
  (84875268609434, [(3,0x4010500403100040a10)]),
  (58671975957538, [(3,0x8010840023200010a10)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 5 [(64,6,0x1430c70c3d831c31c70c72c30c30c71c30c30c32cd3c30c70c3d811411430432410410c10430c10c10451430470c1d86),(25,5,0x738c6519d2318c6728c6318e25)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 52, 648, 832, 2336] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 52, 648, 832, 2336] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_52_648_832_2336
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_52_648_832_2576

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 5 [(5,0,0x0)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 52, 648, 832, 2576] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 52, 648, 832, 2576] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_52_648_832_2576
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_52_648_832_2592

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 5 [(5,0,0x0)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 52, 648, 832, 2592] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 52, 648, 832, 2592] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_52_648_832_2592
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_52_648_832_3080

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 52, 648, 832, 3080] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 52, 648, 832, 3080] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_52_648_832_3080
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_52_648_832_3088

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 52, 648, 832, 3088] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 52, 648, 832, 3088] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_52_648_832_3088
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_52_648_832_3104

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 52, 648, 832, 3104] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 52, 648, 832, 3104] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_52_648_832_3104
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_52_648_832_3136

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 52, 648, 832, 3136] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 52, 648, 832, 3136] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_52_648_832_3136
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_52_648_832_3200

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 52, 648, 832, 3200] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 52, 648, 832, 3200] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_52_648_832_3200
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_52_648_832_3328

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 52, 648, 832, 3328] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 52, 648, 832, 3328] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_52_648_832_3328
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_52_648_1288_2120

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 10 [(10,10,0x5c1705fc707c1f05c17effbf)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 52, 648, 1288, 2120] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 52, 648, 1288, 2120] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_52_648_1288_2120
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_52_648_1288_2128

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 6 [(6,12,0x17017cc901f017cc1)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 52, 648, 1288, 2128] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 52, 648, 1288, 2128] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_52_648_1288_2128
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_52_648_1288_2192

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  (88694854353411, [(22,0xf000081808200510002141001050084012200084840201202800450200110408044080090c00024120009044080404880100c0403100180c204002c02000a400102500008920)]),
  (29517445006853, [(17,0x9a0002052008014200805040201402000c812001120001440a0010a0020420802105000841208010120044030002c200402881000940)]),
  (110612051765515, [(12,0x40610002148000148100091204004210081082000c1400030420013100200c200202c00040940)]),
  (18987475343885, [(9,0x81480020508040130000248108011100044108004c400042c00200920)]),
  (9200543505806, [(22,0xe80200190004050801014100025012001300000c841001140200448010110480044088010a0002421010108200241100210120503100020c200102c00120a401002880080920)]),
  (633948123409, [(8,0x80490020120400244400210420803080400b000042901000920)]),
  (28289658880531, [(8,0x10602002148000844400811042002901000a200402502000920)]),
  (9036755126804, [(8,0x40501020130008044400410502003080800a404002500010920)]),
  (35410342010904, [(10,0x4006080005480000c9008010500103100204c200802c00004a408002500008920)]),
  (41411136860313, [(8,0x2602200148001050088010c0040414080100c0043100100a20)]),
  (49502799175964, [(11,0x94400205010041300080490020121000148081010c000842110010420202880400940)]),
  (18831730490784, [(9,0x801c00002481000520210041200110440024108010c408002880040940)]),
  (89791938181549, [(4,0x44900401110000b102000a20)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 7 [(64,6,0xd75430f61090471c12411d10411c1047041049249441047041d8104d0490490490412c124b0410492493c104b041d84),(64,6,0x2494c92494d7257253d820c10c104f04f4410430433c10410c50c30411410765cd0d50c354355554354334d0d50d50c3),(64,6,0x4504114b041049145141045041d842414410490490412c12492c10412492510412c10760894d32492532592575c9259),(39,6,0x110451c1241441045041147041049145141045041d850450412412c1)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 52, 648, 1288, 2192] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 52, 648, 1288, 2192] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_52_648_1288_2192
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_52_648_1288_2208

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  (66164290657284, [(18,0x100604008180800452000114048005008011220400484100120400444100111020024240011084004420880104800141080050121043100800b00)]),
  (74535585516426, [(7,0x211402004480081110040430020100c8003100040b00)]),
  (89080267878925, [(7,0x81420080504020124000248082010440013100010b00)]),
  (44206434837016, [(3,0x8010508003100200b00)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 7 [(39,6,0xdc10411450411410411430c30410c10411c1141043db713709fddf117)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 52, 648, 1288, 2208] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 52, 648, 1288, 2208] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_52_648_1288_2208
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_52_648_1288_2240

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 7 [(9,6,0x37df7dc47df5d7)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 52, 648, 1288, 2240] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 52, 648, 1288, 2240] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_52_648_1288_2240
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_52_648_1288_2816

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 4 [(4,5,0x5ef7)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 52, 648, 1288, 2816] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 52, 648, 1288, 2816] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_52_648_1288_2816
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_52_648_1296_2120

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 8 [(8,10,0x7c1ff1c1f07fbfeffbf)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 52, 648, 1296, 2120] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 52, 648, 1296, 2120] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_52_648_1296_2120
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_52_648_1296_2192

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  (91993387663875, [(23,0x3c00400608008180820051000414021004c004012200084840201202800450200510420044080090c00024120009044080404880100c0a03081000b0080029000409400012480408908)]),
  (33059870277765, [(27,0x841a000026402001820020520080142008050080053000104881001210000c81000514000144820010a0020420802105000841204010120044030400c40000b080040c084002c01000a4004028810009400102480040908)]),
  (23935245687309, [(26,0x807001001a0008461000814800805100081420008502020140408050080093000024810009202100442040110200443001010a0080414020104400441082010120813100002c080042c00004a200802480100908)]),
  (1733459757329, [(14,0x40502020124040048420011080014210021082008410804100c0803080004c081002c00010a404002481000908)]),
  (64169816261139, [(5,0x2122002044100210480043022000920)]),
  (15633823844884, [(9,0x2001808040501100122000244100090840103100800a400042480008908)]),
  (45652203905429, [(6,0x245001010842003022000a200202480008908)]),
  (5926477116694, [(8,0x4610001124000848402010840883102000c200012c00020920)]),
  (5269981323800, [(13,0x10018080085020003240004440820108410041104010428103100004c200102c00010a200202500040908)]),
  (41960892666009, [(4,0x4004410010c400202c00100a20)]),
  (70494540534175, [(7,0x801c0000148080411020024211000c080022880020940)]),
  (110091195071904, [(10,0x4501100110800444101010c010041100090420023080008c080202c00050940)]),
  (3995982385441, [(5,0x2011048004300100a200082500040908)]),
  (10671421981730, [(3,0x414044003080002a40)]),
  (63851979315492, [(6,0xd1002014041003100004c080082882000940)]),
  (48414247279788, [(3,0x4011080402881000940)]),
  (55125371226429, [(3,0x92400043020800940)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 9 [(16,6,0xc36451433430c31450c3d88),(16,6,0x41d851431431450c34430c5),(16,3,0x2596c92fb64f),(16,11,0xe0040083600d8670c80100200c0080300e02c00801),(16,3,0x24b2f925f6c9),(16,6,0x1c52451451f60410c10c72c1),(16,4,0x555579755d595557),(16,6,0x1450cb0c30c51430f6145145),(16,4,0x3b335533fb33535b),(16,6,0xdf6516434430c34510c3d86),(16,6,0xc3d9544374345d0c34430d5),(16,5,0x18c751def5b8ea318ef7),(16,6,0xc1051041d830c37435c30e1),(16,5,0xb8431084611dc2108e23),(16,11,0x2200c018030220140180306d8e40200300200c00811),(16,5,0x197a31c46328c65994a3),(16,11,0x200c03803006004008070020041b63900800c08803),(16,5,0x8c27d842108c2319c21),(16,6,0x1571450c70c30c51430f6183),(16,6,0x761430c50c50c70c70c50c3),(16,3,0x64be497db279),(16,6,0xc51430f63c10c11d7047041),(16,5,0x1bc6f194632cca51bc63),(9,5,0x7118ca5)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 52, 648, 1296, 2192] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 52, 648, 1296, 2192] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_52_648_1296_2192
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_52_648_1296_2208

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  (61766255025156, [(19,0x401810004520020142001050120014020044881001210400481020112000444100111020024240011084001420880104801041100050120143100800b00)]),
  (15467684234757, [(5,0x5140008414001100c1003101000b00)]),
  (75085341330314, [(5,0x980800844201010c08003100040b00)]),
  (94028045038093, [(5,0x2140800248082010420013100010b00)]),
  (32299724094742, [(3,0x112400083100002b00)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 7 [(16,11,0x60040080700200c1b6390098e40101fc7207c02619),(16,4,0x1191117315115111),(7,11,0x31c80100a00400807)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 52, 648, 1296, 2208] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 52, 648, 1296, 2208] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_52_648_1296_2208
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_52_648_1296_2240

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 7 [(9,11,0x639c738e71c80403e07f0ce19)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 52, 648, 1296, 2240] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 52, 648, 1296, 2240] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_52_648_1296_2240
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_52_648_1296_2816

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 4 [(4,5,0x7fff)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 52, 648, 1296, 2816] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 52, 648, 1296, 2816] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_52_648_1296_2816
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_52_648_1312_2120

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 8 [(8,10,0x7c1ff1c1f07fbfeffbf)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 52, 648, 1312, 2120] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 52, 648, 1312, 2120] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_52_648_1312_2120
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_52_648_1312_2128

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 6 [(6,12,0x1f01fcc901fcc1cc1)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 52, 648, 1312, 2128] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 52, 648, 1312, 2128] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_52_648_1312_2128
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_52_648_1312_2192

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  (97975505101056, [(22,0x1007000041840200608080180801051004014104005008201300010490020122008048410012040044440101108000c4080810c00014210011012000b022000a401102880080940)]),
  (39948044526337, [(19,0x101a0020061000118200205200081440020504200124000448800052100014810801140400444004108401042088010420024030004c081002c00008940)]),
  (88047553708547, [(22,0x4006080081808002510002141001050104013001004880021210080480a001140800442000510420044080090442004030100c400403021000b000102902000a200402500500908)]),
  (64706128838789, [(14,0x205200801404080500800320400144420010a0020420802105000841208010128003020800a204002502000908)]),
  (88847039999111, [(10,0x25201001202200441000908202041200210120083020040b000202901000940)]),
  (9043197559316, [(16,0x800700020190080060800214080804c00201110000c3008010a020042100410500104048040c400023020010b002002900080908)]),
  (93895058042902, [(16,0x4070004019004006100201480000d02008140200449000812040084440201084000c120020c400012c00100a400022880010908)]),
  (42097794756761, [(8,0x200430200108204041400030120043100080b000402880002940)]),
  (39256270923162, [(7,0x5a0000443001010820044140008c400042880204908)]),
  (49502799175964, [(4,0x450210010420202880400940)]),
  (106792660702624, [(5,0x90420043100080b001002880100908)]),
  (11146607788578, [(5,0x1010820204120400c08000a900040908)]),
  (77379207827877, [(4,0x20043020010440013020002940)]),
  (71718532193191, [(5,0x819000045008002c080102c00004a20)]),
  (84493097513512, [(4,0x14108004c080022900080a20)]),
  (12410980738614, [(3,0x210420042900002908)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 7 [(64,6,0x44d1552c5d8b14d1452c534514534514b1452cb2d72cd15f2c5d8d3471453451c53451c51471454403471c71551c5d86),(64,6,0x490591c10c71d90c10f60411c105314104104114104504f0011c71c54c117611114d14b14d2cd14534514b1452cb2d1),(64,6,0x14d14d1453451453c034f3cd1553c5d9b0470411410410411450411410400471c715d045d840c10c1047041041041241),(64,6,0xc30c315b0c30c31430c51452cb0c32c9143243d842c12410450410410451410450412c124b5c574117608d14d14d14d),(31,6,0xb14d14b14d34514d1452c51452cb2cf3cd1552c5d83)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 52, 648, 1312, 2192] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 52, 648, 1312, 2192] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_52_648_1312_2192
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_52_648_1312_2208

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  (108420863992192, [(21,0x41840200602040141000250210014020804c0004124008048410012040044440101108000c4080410c042042400050840024030208c10000b0200809400202441000908)]),
  (4767972265217, [(20,0x4068001018100205201001410000d020081404020500a00124000148108011404004440003108400424004108401042088010500024030004c400042442000908)]),
  (52931867542019, [(22,0x200510002141002050200414041004c0020120280045020011088014410801102002430080109000241200090442004030800c400403040004c084002c00044a400412440408908)]),
  (73985779370890, [(17,0x11a00020604000980800252001014400044840009104000c21100108204041200090128003102000c108023020040b000082900004940)]),
  (105747927272210, [(10,0x2006800021808100520020121001041080030120023100020c100102440108908)]),
  (71708916761108, [(13,0x101c000016402001808040501001120200242100050440104048002c0820029001009400042440080908)]),
  (27922217078806, [(13,0x10019004006100101404020500801124002048108012020084440020c408003040004b000402900080940)]),
  (103533543829657, [(7,0x1010500804110010c400083040080b000202900002940)]),
  (12857254438298, [(8,0xe100201402004490000520401044404010500043020400b00)]),
  (111075450331420, [(4,0x4004108100c084002c00400940)]),
  (45220009547168, [(11,0x8148002050080092040024108010c400803040080b0008029001009400202440100908)]),
  (37045720601505, [(5,0x1001a0020052000110820013020400910)]),
  (11153050239522, [(6,0x1042080210501003020002a400022440040908)]),
  (96841623181604, [(11,0x801810008500880121000844400210822004140004c100013022800a400082440220908)]),
  (50990928761253, [(3,0x4010420013020020910)]),
  (1755176576038, [(3,0x20010500203021000940)]),
  (107034163286568, [(4,0x14108080c100013020008a40)]),
  (39244551947061, [(3,0x20012040023020002a40)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 9 [(64,6,0x1452490f62412450450410400411450450410416db1452490762db5451451551406d51456c514514b65914554b1767c8),(64,6,0x14104105764515d2c1d8b2d514514554501b5451451451452d96451552c5d860c30c30c30c50c02431430c51450c30c3),(64,6,0x104b0411c10410477c72d31c1d9f1832430c30c31430090c50c31451430c30c5149243d97057141141041001045141),(64,6,0x14515b1401e31456c51451451c76451611c5d847c70471c134104100104d0411c10410473c73d51c1d871c71c12c1041),(64,6,0x5471764471c51454510074451511451451471d11454c717618d1c714514d1401cd1453451451451c73c51611c5d8b1c7),(55,6,0x1c71c514534d00734514d1451451471cf1455471763471c514534d00734514d1451451471cf145)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 52, 648, 1312, 2208] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 52, 648, 1312, 2208] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_52_648_1312_2208
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_52_648_1312_2240

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  (2867747734016, [(14,0x20060810014020804c00041240080488100120400444400031020204240005084004404800900c0023041000908)]),
  (44067090694659, [(17,0x8180800251000414041004880021210080480a001140800442000510420044088010900804208009044080410880100c0403041000b00)]),
  (11925275739653, [(11,0x9a00020520080140480042800810820084140021048000c1104010421003040100908)]),
  (71708916957716, [(20,0x4006802001820000d1000214080405010201300004480802110808044084010a00014240009084010414000304800141100410124003040802c080042440080908)]),
  (65644549821850, [(19,0x38200026040201480008502040140408050080112401004880005204010444002110801044090010a010042080110500044110004c108003020c00b00)]),
  (49502799110428, [(4,0x842110010488003041000b00)]),
  (72725701394978, [(12,0xd1000812400104808081140080441080108404042080810480024030400c080202c00008910)]),
  (18024924323877, [(8,0x10504002122008048100030901004108004c080402c00200910)]),
  (57830269592614, [(5,0x4121004045010010128003020020b00)]),
  (71718532193191, [(7,0x1140204045000811040103040002c084002440002908)]),
  (19073233064488, [(3,0x20014800013020100910)]),
  (66544782031150, [(3,0x812100803040080908)]),
  (48040644969269, [(3,0x210122003040010b00)]),
  (65494663947106, [(3,0x52100013020800910)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 7 [(48,6,0x3473471c71cd1c71cf1cdd9f1050451c71410410570474c14c1141045145145041d9f7c6),(48,6,0xd90f624924d3c924925124d44924d2493cd2493493d137611f7c71d51cf1d31cd3db3c7),(26,4,0x9393939933933933393b39b3)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 52, 648, 1312, 2240] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 52, 648, 1312, 2240] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_52_648_1312_2240
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_52_648_1312_2312

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 6 [(6,5,0x7fff)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 52, 648, 1312, 2312] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 52, 648, 1312, 2312] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_52_648_1312_2312
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_52_648_1312_2320

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 5 [(5,5,0x7fff)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 52, 648, 1312, 2320] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 52, 648, 1312, 2320] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_52_648_1312_2320
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_52_648_1312_2368

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 5 [(5,5,0xfffff)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 52, 648, 1312, 2368] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 52, 648, 1312, 2368] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_52_648_1312_2368
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_52_648_1312_2816

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 4 [(4,5,0x7fff)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 52, 648, 1312, 2816] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 52, 648, 1312, 2816] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_52_648_1312_2816
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_52_648_1344_2128

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 8 [(8,12,0x1f01f01fcc901fcc1cc1cc1)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 52, 648, 1344, 2128] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 52, 648, 1344, 2128] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_52_648_1344_2128
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_52_648_1344_2192

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  (98525250429184, [(23,0x401c00010610080182020060200814801005080401410400500820130008048802012104004810009108010430008108400141100110120803080202c080202c02000a401002880002920)]),
  (90344121795075, [(19,0x3c0040060800414021004880021210080480a00510420044080090c00024120009044080404880100c0203080100c084002c02000a400012480108908)]),
  (27217670550029, [(24,0x4007000009a0008061000814800205080201410008502040130000249000092020c044804011101004410401102040428002104808041102010428004048400c20000b020004a200802480100908)]),
  (1183703943441, [(18,0x40064004014204005040101408004501020124008048110010a0001421002108202041400210420803080004c080402c00010a404002481000908)]),
  (30488683185043, [(13,0x4190000850100214024004c01001120200428020100c0803080400c082002900020a208002482000908)]),
  (94411471228950, [(5,0x2014801004440100a400082480010908)]),
  (225567269400, [(13,0x801210000c81001112000444404010c008042108010500813080040c080802c00004a400042880400908)]),
  (37013094477977, [(4,0x800420a000c080402882000908)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 7 [(64,6,0x1c30c50c3d830cb1c71c70c90c31c324b0c30c71c71c30c70c3d8514514514924514d34514514534534f345145149d86),(64,6,0x430c11411c70c11410f60410410471c10410410cb0430c12411c70c11c10f61051451451c31450c31c31450c30c51c7),(64,6,0x4104324d0430c11c11c70c11c10f610904114124104504114514114504504f345045049d821410410470411410410c5),(64,6,0x410411c11c10410cd3410c30470471c3047043d841c10411c70410c104324d0430c11c11c70c11c10f61c1041047041),(31,6,0x10410471c11c30410cd3410c30470471c3047043d81)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 52, 648, 1344, 2192] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 52, 648, 1344, 2192] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_52_648_1344_2192
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_52_648_1344_2208

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  (45749497438592, [(23,0x401c004006100801808020520040142010050410014020804c00201220080484100120404244200810900204210081082001411000900c0803040002c080202c02000a400022440080908)]),
  (39119269496195, [(12,0x1050102012028004480021110801441080110200841400210120013020044a400212440400908)]),
  (88515443798541, [(18,0x82680002140800249000092020c0448040111010044104011020804300021048080410a001012000b040008c080042c00200a408002440100908)]),
  (1183703943441, [(10,0x400640001140402041400210420203040200c080402c00010a400012441000908)]),
  (100857427362707, [(8,0x860400030c00083040400c080802c00800a400042442000908)]),
  (32870900109334, [(5,0x210508003040004b000402900080908)]),
  (44206032380440, [(5,0x8012100413040200b000012900008908)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 7 [(64,6,0x470c1d8414104114704114134114514514504104b1411450760490410450c10410410c30c30c90410431411c30767c6),(64,6,0x2410410c50470c1d847c50410410c10450410430c10c31410410c50450c1d810410411430410410430c10c32410410c5),(64,6,0x451450451450410471411450761070410451c10413411451411452410412c5047141d872410410c10410410c30c10c3),(40,6,0x4104114704504d04514504514504104b141145076049041047045041)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 52, 648, 1344, 2208] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 52, 648, 1344, 2208] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_52_648_1344_2208
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_52_648_1344_2240

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  (1768227193344, [(16,0x200602008148010050410014020804c0100120404244200810900204210005044004404800900c0803080080b000022441000908)]),
  (47915364615555, [(11,0x4140410048802012028004480005104200440820108200841402010420203080020908)]),
  (81007708526980, [(22,0x206800081820800520020142010050420014024004c0001122040048102011200404410019090001420880104801041100050120083080008c10000b020800b004002480220908)]),
  (53605949551117, [(25,0x1001a0040060810018080205080201410008502040130000249000092020404480401110008442040110410044081010a020042400210480804110201042000b040008c080042c002009208002440100908)]),
  (80348541143313, [(19,0x801a000405020011404080490100122040048090010a000142100210820204140041048008410804100c0103080080c100402c00002920000a441000908)]),
  (12896497140627, [(16,0x8604002140400850080212204004480081104004440808108400442080090120804030200c2010030220009200242442000908)]),
  (37013094477977, [(5,0x1012100404142000c100202c00002920)]),
  (45104752599324, [(10,0x20060400814040104440005102008421001100c0083080800c084002c00004908)]),
  (29277048486560, [(8,0x8604008148000248100210500023020080b000402480080910)]),
  (81229152196905, [(5,0x2012100803080200c080012c02000920)]),
  (55019809001516, [(6,0x204840010c200043040008c080802441000908)]),
  (44106102491565, [(3,0x110500403040080908)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 9 [(64,6,0x2cbd9f1852c10490c10490d50430cf0c32410430c5043041d851451472451471551471471471c52455c5147149d9f7c8),(64,6,0x2c544514714bd9f1890410492410492550492c12cb241049249049041d871d11c72cb1c72d54471c71c71c72cb4471c7),(64,6,0x1c51c714f1511451c53f619f7c51c51472451c714d1471c71471c5245345147149d852c51452c51c71531471c71471c5),(64,6,0x4915304914f0453c90411491412410761471451c914714d1471471c51c714914d1451c527615114514f147153147147),(9,4,0xf11199)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 52, 648, 1344, 2240] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 52, 648, 1344, 2240] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_52_648_1344_2240
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_52_648_1344_2312

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 6 [(6,5,0x7fff)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 52, 648, 1344, 2312] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 52, 648, 1344, 2312] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_52_648_1344_2312
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_52_648_1344_2320

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 5 [(5,5,0x7fff)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 52, 648, 1344, 2320] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 52, 648, 1344, 2320] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_52_648_1344_2320
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_52_648_1344_2336

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 5 [(5,5,0xfffff)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 52, 648, 1344, 2336] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 52, 648, 1344, 2336] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_52_648_1344_2336
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_52_648_1344_2816

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 4 [(4,5,0x7fff)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 52, 648, 1344, 2816] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 52, 648, 1344, 2816] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_52_648_1344_2816
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_52_648_2192_2312

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  (109221840463105, [(15,0x200148002051000814040044880005210001481080114000844800211020104210041082200414000900c000b080200a40)]),
  (23273509847555, [(10,0x105400021410010500820120200144100090c000241102010120203082000a40)]),
  (46010136200709, [(6,0x8050210011108004280021048000b080004a40)]),
  (1143328326024, [(16,0x2540008148002050110012102004810021202002448080111000244080030a00104140011048001410840100c2003100400a20)]),
  (92483887827593, [(4,0xcc000050420013080400a40)]),
  (71322958861710, [(9,0x33004004500101104002421010108200241100210120123100080a20)]),
  (76579272276623, [(6,0x400508100140840050080052402003100010a20)]),
  (38058422585488, [(3,0x10014100043100200a20)]),
  (81590769901592, [(3,0x4010c00103100010a20)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 4 [(32,6,0x760871cd3cd1cd2cd1c71cb1c72c74472cb1c72c72c7d82),(28,4,0x31135139111311531351115393)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 52, 648, 2192, 2312] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 52, 648, 2192, 2312] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_52_648_2192_2312
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_52_648_2192_2336

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  (6166282609024, [(15,0x101500100508040141040050082013000804880201210400481001111004044200410c0001421000900c0803020008a40)]),
  (71764035049997, [(9,0x8148000248084011020404280201044004410a001012000b020800a40)]),
  (73401706453136, [(6,0x400501004114001044100110820023020400a40)]),
  (107598251131411, [(3,0x210481003020800a40)]),
  (55651100004767, [(3,0x4010504003020020a40)]),
  (2279328160036, [(3,0x34400013020800a40)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 3 [(31,6,0x10cb0411410410410c50411430430452470c30c1d82)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 52, 648, 2192, 2336] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 52, 648, 2192, 2336] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_52_648_2192_2336
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_52_648_2192_2368

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  (58942840217856, [(16,0x40540040142010050410014020804c000412400804841001204004444000910801043000810840014110011012000b020440a20)]),
  (54806229321221, [(10,0x20520020144000144080810a00204208021050008412001100c0013020100a20)]),
  (21171199482381, [(6,0x248082011201004410011042000b020004a20)]),
  (38045537884304, [(3,0x10014040023020200a20)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 3 [(16,6,0x411430430430c3045043d82),(15,3,0x16c9e4926d)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 52, 648, 2192, 2368] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 52, 648, 2192, 2368] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_52_648_2192_2368
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_52_648_2192_2592

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 3 [(3,0,0x0)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 52, 648, 2192, 2592] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 52, 648, 2192, 2592] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_52_648_2192_2592
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_52_648_2192_2624

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 3 [(3,0,0x0)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 52, 648, 2192, 2624] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 52, 648, 2192, 2624] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_52_648_2192_2624
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_52_648_2192_2816

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 3 [(3,0,0x0)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 52, 648, 2192, 2816] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 52, 648, 2192, 2816] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_52_648_2192_2816
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_52_648_2192_3080

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 52, 648, 2192, 3080] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 52, 648, 2192, 3080] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_52_648_2192_3080
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_52_648_2192_3104

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 52, 648, 2192, 3104] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 52, 648, 2192, 3104] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_52_648_2192_3104
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_52_648_2192_3136

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 52, 648, 2192, 3136] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 52, 648, 2192, 3136] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_52_648_2192_3136
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_52_648_2192_3328

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 52, 648, 2192, 3328] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 52, 648, 2192, 3328] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_52_648_2192_3328
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_52_648_2208_2312

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  (99624770969984, [(14,0x4054004014204005008201300080488020121040048100111100204300081090001421000500c0013042000a40)]),
  (80414155309571, [(10,0x20051000414080804808009140001441020110200241200090440803040004a40)]),
  (100798917938180, [(6,0x80448000508200141080110120023040804a40)]),
  (94121224316934, [(3,0x10010500023040040a40)]),
  (54482017213065, [(3,0x94800083041000a40)]),
  (53430676885919, [(3,0x8014040803040020a40)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 4 [(32,6,0x490c10cb0410410430c50430c10411470c314507609f)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 52, 648, 2208, 2312] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 52, 648, 2208, 2312] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_52_648_2208_2312
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_52_648_2208_2320

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  (30056734831873, [(17,0x2001480020510008140402050080112200014840005204200450200110810044090010900104210041082200414000900c0013022000a40)]),
  (100798917811204, [(9,0x11500080508200141008044801011040104110005012000b020800a40)]),
  (72336566455178, [(5,0x1130004043001010480023020020a40)]),
  (17886891553293, [(4,0x248082010421003020800a40)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 3 [(16,6,0xc10c11410410450c70c1d82),(15,3,0x325b269279)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 52, 648, 2208, 2320] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 52, 648, 2208, 2320] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_52_648_2208_2320
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_52_648_2208_2368

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 3 [(3,5,0x1f)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 52, 648, 2208, 2368] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 52, 648, 2208, 2368] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_52_648_2208_2368
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_52_648_2208_2624

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 3 [(3,0,0x0)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 52, 648, 2208, 2624] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 52, 648, 2208, 2624] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_52_648_2208_2624
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_52_648_2208_2816

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 3 [(3,0,0x0)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 52, 648, 2208, 2816] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 52, 648, 2208, 2816] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_52_648_2208_2816
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_52_648_2208_3080

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 52, 648, 2208, 3080] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 52, 648, 2208, 3080] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_52_648_2208_3080
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_52_648_2208_3088

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 52, 648, 2208, 3088] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 52, 648, 2208, 3088] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_52_648_2208_3088
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_52_648_2208_3136

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 52, 648, 2208, 3136] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 52, 648, 2208, 3136] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_52_648_2208_3136
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_52_648_2208_3328

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 52, 648, 2208, 3328] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 52, 648, 2208, 3328] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_52_648_2208_3328
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_52_648_2240_2312

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 4 [(4,5,0x3ff)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 52, 648, 2240, 2312] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 52, 648, 2240, 2312] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_52_648_2240_2312
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_52_648_2240_2320

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 3 [(3,5,0x1f)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 52, 648, 2240, 2320] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 52, 648, 2240, 2320] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_52_648_2240_2320
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_52_648_2240_2336

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 3 [(3,5,0x1f)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 52, 648, 2240, 2336] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 52, 648, 2240, 2336] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_52_648_2240_2336
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_52_648_2240_2816

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 3 [(3,0,0x0)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 52, 648, 2240, 2816] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 52, 648, 2240, 2816] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_52_648_2240_2816
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_52_648_2240_3080

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 52, 648, 2240, 3080] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 52, 648, 2240, 3080] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_52_648_2240_3080
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_52_648_2240_3088

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 52, 648, 2240, 3088] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 52, 648, 2240, 3088] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_52_648_2240_3088
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_52_648_2240_3104

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 52, 648, 2240, 3104] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 52, 648, 2240, 3104] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_52_648_2240_3104
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_52_648_2240_3328

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 52, 648, 2240, 3328] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 52, 648, 2240, 3328] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_52_648_2240_3328
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_52_648_2312_3088

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 52, 648, 2312, 3088] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 52, 648, 2312, 3088] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_52_648_2312_3088
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_52_648_2312_3104

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 52, 648, 2312, 3104] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 52, 648, 2312, 3104] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_52_648_2312_3104
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_52_648_2312_3136

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 52, 648, 2312, 3136] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 52, 648, 2312, 3136] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_52_648_2312_3136
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_52_648_2312_3200

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 52, 648, 2312, 3200] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 52, 648, 2312, 3200] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_52_648_2312_3200
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_52_648_2320_3104

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 52, 648, 2320, 3104] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 52, 648, 2320, 3104] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_52_648_2320_3104
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_52_648_2320_3136

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 52, 648, 2320, 3136] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 52, 648, 2320, 3136] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_52_648_2320_3136
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_52_648_2320_3200

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 52, 648, 2320, 3200] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 52, 648, 2320, 3200] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_52_648_2320_3200
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_52_648_2336_3136

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 52, 648, 2336, 3136] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 52, 648, 2336, 3136] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_52_648_2336_3136
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_52_648_2336_3200

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 52, 648, 2336, 3200] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 52, 648, 2336, 3200] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_52_648_2336_3200
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_52_648_2368_3200

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 52, 648, 2368, 3200] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 52, 648, 2368, 3200] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_52_648_2368_3200
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_52_648_2816_3200

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 52, 648, 2816, 3200] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 52, 648, 2816, 3200] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_52_648_2816_3200
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_52_672_832_1216

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  (36020299597187, [(29,0x803c0020068000038802006100801820008604080142001050080212100204820401202400448002111080044108011022004240011088002412000904408041082010122004030800c200803040010a1000224804089081002220002520)]),
  (89654550397704, [(23,0x201c000806800009900080608008950002050804014044004840801204400480810112000244080410901004210041050001410801100c0023040008a10000a4809009104002221000520)]),
  (108137673173518, [(8,0x46800011840001504000940401042100410820103081000908)]),
  (48527553921555, [(26,0x1064001018200085402001420008504020140802048101011200084441001108400441000909002042100210480204110011042002404820100c0203400002c202003040080a1080024801009100402421100888)]),
  (55663608021524, [(15,0x20018400085020101404001482100120200844202011020044208004d000103080400a100402480080910000a220004520)]),
  (63573170663577, [(5,0x10181001050082010501003400040888)]),
  (22197733986719, [(6,0x10048410010500203400040c200202420200888)]),
  (89385559922980, [(9,0x11a0000250420010820083400002c2000130402009080882220020520)]),
  (100195826902054, [(3,0x34024002442000888)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 18 [(16,11,0x6024018010020040080106d805df81402e05c0b817),(16,4,0x101f931113119111),(16,11,0xe00c1b00cc02efc0b81703e07c0b817c0200400803),(16,5,0x88d2318d2718c6919ce3),(16,6,0xc1041041d830c90c30c71c3),(16,4,0x773111311711139),(16,6,0x410c90c1041041d81041043),(16,3,0xe4b3fb259279),(16,6,0x411c10410cf0c10411c1d81),(16,6,0x41d811c10430470c10410c1),(16,4,0x117101711179d111),(16,6,0x2c71c71c7d8f1c90471c7241),(16,4,0x779bd97977779779),(16,11,0x1f8880080100201c0083603e01b0080f01201c05807),(16,11,0xe00403e22002004008070020040080100200400807),(16,6,0x4104514d041041076041041),(16,3,0xa69f7d24f209),(12,11,0x7c0f81f03e07c0f81f03e07c04601)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 52, 672, 832, 1216] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 52, 672, 832, 1216] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_52_672_832_1216
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_52_672_832_1312

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  (39094055615874, [(26,0x1007000201a0080061008014400405010003210002482002120408044400091080204410005102080424020108804042102010822004140801048000c04800900c0103100040c10190284080091020024200c0888)]),
  (629785855363, [(25,0x801a00000e20002181000251000814080105008081208080480802111080044108011022084240011088008414000904800241102010122004030080c802003100010a1004024404089080082300400888)]),
  (39810514850820, [(6,0x2064000114100043100004a108002440400888)]),
  (98450643944200, [(20,0x807000009900020510001140840048408012044004808009110002440801108801041400050420044030800c400063040008a1010028201009104002301000888)]),
  (40701723521293, [(18,0x400700008148008050400414040024840201204100442002104808041102010428004048004c40000b040200a0880024401009080282300100888)]),
  (19920791312910, [(10,0x4610000541002050210010c001042101010824004108800c800102840200908)]),
  (29495722723733, [(6,0x4052002014048004840040c800022840004908)]),
  (65988180403610, [(14,0x400520020140220044100110c010042080110508003100004c100102840800a0820024408009080402300200888)]),
  (22164667044512, [(6,0x248101010904003200002a0804024200208c0)]),
  (81541121933858, [(4,0x2004210080a0801024202008c0)]),
  (3474797593763, [(4,0x106040800a0800424220008c0)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 13 [(16,11,0x2004078010020040180100601c0080106c02300bbf),(16,6,0xd810410090450c10c10410c1),(16,4,0x131111f111113711),(16,6,0x247041d8114100f0450c10c1),(16,4,0x1f11171111f11111),(16,6,0x410410c7041d811c1009047),(16,4,0x39931311131111f1),(16,11,0x600c0980f01e00c0180900600c1b00cc0200402800),(16,5,0x182a91a4691a46918c63),(16,11,0x1203c0381100e04c078070120240380900e0db00809),(16,11,0x6f804038070000540480701201c0480f00e01c03807),(16,6,0x412c10410410c32c1076237),(16,6,0xdf70430403412c30430410c1),(16,6,0xc30c32c30cb2c30c32c30f6),(16,11,0x6e0dc1be0100602c0000300602c0580d00603401811),(3,6,0xdf7)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 52, 672, 832, 1312] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 52, 672, 832, 1312] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_52_672_832_1312
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_52_672_832_2184

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  (79864399495683, [(25,0x3c002006801001820200510002141001050080812080804809001120008444200110420044080090c020042400210500024120009044080404880100c2003100280c200803040010a100022480080910)]),
  (83687768103940, [(24,0x4064000138400206080011500000d1002014208005009001210200482100120404044801011040024240041084001420800304801041100050120023400022c200023040024a104002480002910)]),
  (98450643944200, [(19,0x201a0000254000814800205080081408400484080120440048088011100024408041050001410801100c0083400800c400013040008a10000a480100910)]),
  (37512979455374, [(11,0x11900001504000940440043000410840404208200d000123100044a100022480002910)]),
  (75110523113887, [(10,0x100604080140820050100031084003100040c204003040100a100202480800910)]),
  (109027913860259, [(4,0x10052000410420803080004a10)]),
  (105796344690985, [(6,0x2052010011080803400040c202002840010910)]),
  (57366190097322, [(3,0x810422003080020910)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 7 [(64,6,0x411410761850451450451c11411410490410411c7041045041d810c33410492410c10c10090410410c304104f041d84),(64,6,0x2410410471c10411410760430c50401490430430412410410430c10411430760430c50400451c10430412410410430c1),(64,6,0x1c10450410490410411c7041045041d830c32c10492410430400490410410c304104b041d86149145001147045045041),(39,6,0x30c50c31c51c30c314314d0c51c30c31430c50c5d87045145045)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 52, 672, 832, 2184] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 52, 672, 832, 2184] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_52_672_832_2184
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_52_672_832_2240

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  (2386711069184, [(23,0x401c002006080101500100508040141040050080112100024821005204004444010110800144100110900014210009048004404800900c0103400200c201022840004a080042481004908)]),
  (35820602491523, [(13,0x801a0001052000094400804809001120200440801108808042080090440804108080c200042840008908)]),
  (48503396030852, [(23,0x81a0002060804018100045402001480800d100201420800500880120840048101011200404410009090200422000508200441400110480014048008c10000b020004a104002480020908)]),
  (13746340824581, [(26,0x40060400814800805100201420080504020140201048110011102004410005102400424001108820042100810820084140021048000c1108010120044030040d000103080400c100103021000a084102480140908)]),
  (98450643419912, [(11,0x1018200205401001210400480810112000244400050420023042000c081002820002920)]),
  (11124700649998, [(10,0x4640010181000250110010420803401000c100102840400a080802480200908)]),
  (57012236485523, [(10,0x8640004181080050202011080044108002c202003040400c081002820004920)]),
  (45988665379221, [(8,0xd0220012100104808200c200203040008a10000a820004908)]),
  (39756853088928, [(5,0x4140800148090011200023400002a08)]),
  (17819032756261, [(6,0x205010040c200013022000a080082480080908)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 9 [(16,6,0xc10430430431410c3041d86),(16,6,0x147d810410c30413cb041043),(16,4,0xf55f57577575557b),(16,6,0x1c10c3041d8514514514f2c5),(16,5,0xbe61084230042308c23),(16,11,0x201c0380100e0240080106c0230080300e00401803),(16,4,0x7701db1119711717),(16,11,0xe0140280700a0140280701201403836c0200405801),(16,5,0x294a5280f32a4a54a5a5),(16,11,0x1a01c0380700e01c0380700e01c0480700e0d803601),(16,6,0x762c92471c734b1c91c9247),(16,4,0x1f011171717717d1),(16,6,0x472c107634d0471c1353041),(16,5,0x8ac210c621084e1384e7),(11,11,0x6010018040080b00e01c00801)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 52, 672, 832, 2240] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 52, 672, 832, 2240] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_52_672_832_2240
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_52_672_832_2312

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  (18291345687043, [(22,0xe201801820200510002141001050080812080804809001120008444200110408044080090c020042400110880084140009044080404880100c4003200800c400803080010a10)]),
  (39932788902916, [(10,0x46100011500080508100120400142080030480014108400c40000b082000a10)]),
  (99359778710159, [(9,0x3840001501010120400142082010480024108020c802003100008a10)]),
  (32540283624726, [(6,0x8052001014080804212000c800083100008a10)]),
  (66145132155552, [(3,0x95004003200010a10)]),
  (49655363372066, [(3,0x34200023200010a10)]),
  (29863076660387, [(5,0x40148010050208010840803080004a10)]),
  (99080878438829, [(3,0x814040803080080a10)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 5 [(64,6,0x45045041d810431c30471410430410410410411c3043043041d810c334104d3c1043040041041041343043043041d86),(25,4,0x5191b1751151111111175)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 52, 672, 832, 2312] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 52, 672, 832, 2312] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_52_672_832_2312
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_52_672_832_2336

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  (1218479759744, [(14,0x2062001015004005009001204004444010110802043000810900024220081084001411000900c0803040004a08)]),
  (90822689236998, [(14,0x100620040181000250080032108004420009102400424020108401042090010502004120200c400023040100a08)]),
  (1693620699912, [(16,0x1060400895000205101001210200481100120200244400091020044220041050001410801100c0023200800c400023040400a08)]),
  (72250674944526, [(13,0x101840001504000940400244110010c0010424004108404042080090448003200040c404003040400a08)]),
  (17927232338575, [(4,0x4005200800c400803040004a08)]),
  (39157934366864, [(5,0x540800144201010128003200200a08)]),
  (35924688014098, [(6,0x1005008021048000c049000c800023100100a08)]),
  (41336376614166, [(5,0x1014080084048200c408003040040a08)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 6 [(16,6,0x470c10410430c30453c1d86),(16,6,0x345d811c124500f1c10c1141),(16,3,0x76d7df75b6fd),(16,6,0x14d1c52c5d830c52401cf1c3),(16,4,0x7b7d5555b7577577),(10,11,0xc020030080700a01402800)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 52, 672, 832, 2336] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 52, 672, 832, 2336] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_52_672_832_2336
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_52_672_832_2568

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 5 [(5,0,0x0)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 52, 672, 832, 2568] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 52, 672, 832, 2568] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_52_672_832_2568
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_52_672_832_3080

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 52, 672, 832, 3080] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 52, 672, 832, 3080] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_52_672_832_3080
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_52_672_832_3104

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 52, 672, 832, 3104] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 52, 672, 832, 3104] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_52_672_832_3104
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_52_672_832_3136

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 52, 672, 832, 3136] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 52, 672, 832, 3136] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_52_672_832_3136
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_52_672_832_3200

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 52, 672, 832, 3200] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 52, 672, 832, 3200] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_52_672_832_3200
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_52_672_832_3328

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 52, 672, 832, 3328] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 52, 672, 832, 3328] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_52_672_832_3328
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_52_672_1312_2184

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  (79314643681795, [(21,0x801440008504008140801050084013000204820201202800450000510420044080090c0200424000904800241102010122004030800c400403041000b008002900080910)]),
  (53163609827334, [(13,0x2148001050100032102004502001108080421004108240041400090420023040020b000012900100910)]),
  (102848690488072, [(22,0x807000201a00001610008148020051000114084004901001210200481100120200244400091020104140005048001410801100c200310000cc10000ac00008a408002500100910)]),
  (35312067826320, [(4,0x1044204010820403102000b00)]),
  (105747684002578, [(8,0x105012001402004442000510440041100030120083040400940)]),
  (19600119630229, [(4,0x8050102010844003100004b00)]),
  (77145264763033, [(9,0x10181000448208010c040042120010820043100020c100202c00002940)]),
  (93516474786076, [(18,0x2510001140802050100093000804900009208080480804111000244201010c0002424002108440041210010420044032000c108102840004940)]),
  (19106608397728, [(9,0x801c000205200021410020500800920408044080110440042840040940)]),
  (15035105084450, [(5,0x80110404042080410500042840020940)]),
  (59477785186725, [(3,0x4010120012840002940)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 7 [(16,6,0xc30410410c30c1043041d84),(16,11,0x6c0130c80500000c0080100200c0080100600402801),(16,5,0x8bdef9c5ef7ce6f8beaf),(16,6,0x245245d910113d13cf44f3cf),(16,4,0xf55d555995dfdd55),(16,11,0x6004008360098e4016210040140000500a01404809),(16,3,0x66935924b6c9),(16,6,0x1c50411410761400c1043045),(16,4,0x1b1551511571111b),(6,4,0xd51)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 52, 672, 1312, 2184] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 52, 672, 1312, 2184] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_52_672_1312_2184
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_52_672_1312_2240

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 7 [(9,6,0x37df7dc47df5d7)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 52, 672, 1312, 2240] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 52, 672, 1312, 2240] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_52_672_1312_2240
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_52_672_1312_2816

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 4 [(4,5,0x5ef7)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 52, 672, 1312, 2816] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 52, 672, 1312, 2816] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_52_672_1312_2816
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_52_672_1344_2184

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  (81513666937347, [(25,0x3c002006800801840600608080142001050084013002004900081208080480a00510420044080090c0200424000904800241102010122004030280c200403041000b002002900010a100012480080910)]),
  (94052731912968, [(15,0x990002052000814084004840801204002448000911001041400050420023080004c10000ac02008a40000a480100910)]),
  (72587509576205, [(10,0x20520020141000248108011101004420201042000b040010b000402840004920)]),
  (36677313677585, [(14,0x4006401001410040502001140480044200050840204140080c200203040100b000042902000a10000a480002910)]),
  (21799142984085, [(7,0x810820103080040c100012c00002a400202480400910)]),
  (72197466566809, [(4,0x406040020c200202c00080a40)]),
  (13935593456674, [(5,0x218100404208002a400042840080920)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 7 [(48,6,0xc10c10070410411c90c1043041d810430470c70410c10c10c70410411c90c1043041d84),(48,6,0x472430410c10760411401471c10410450451410410473470411410761810431c31c1041),(48,11,0xc4200800801006000018070020040080300200c0080300a0040080100201c04803002004018010020d80080d0060000380300e0040080300200c0080300e00400801),(48,6,0x430400c70410411c90c1043041d830430431c10430430430c70410411c90c1043041d84),(48,6,0x472430410c10760410c10c70410c10c10c31410410472430410c10761072c31c31c1043),(20,4,0x1b3737113131037111)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 52, 672, 1344, 2184] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 52, 672, 1344, 2184] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_52_672_1344_2184
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_52_672_1344_2240

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  (1836955255296, [(12,0x10050410014020804c0001121000148100051040044240005084004404800900c0803081004908)]),
  (39119137374851, [(17,0x801a000206020041480200490008120808048080211102004408011088080420800904800241102010422004030880c204002c00008908)]),
  (45754616961412, [(24,0x206800081820100604200148008050804014108005009001300200482100120404044801011040024240801088001420840105020041200050121083080008c10000b020800b004002480220908)]),
  (52889538045958, [(8,0x14c00041240000c84200110808042100090420043020800920)]),
  (94067629884168, [(9,0x1001208400480800911000244080050420044032000c08000ac00002920)]),
  (54980288754189, [(14,0x249000092021004440401108100440820108408041102010420804030002c100023020010b000012480100908)]),
  (57012253721491, [(5,0x2014080024240002c202003042000908)]),
  (38107501761184, [(5,0x114044004420008c200202c00100908)]),
  (24313024610725, [(6,0x2050100212100803040004c08000ac00020908)]),
  (107445632375081, [(3,0x20014040803020080920)]),
  (58688859853739, [(3,0x814084003080002b00)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 9 [(16,6,0x2c52cd14b14514b2c52f67c6),(16,6,0x761451453511452d11452c5),(16,3,0x65865965dad9),(16,11,0x120d80f81f011804018050060040680f00200401801),(16,4,0x5599759557555b75),(16,11,0x120d80301f03f8040280500a0000281300a01c03807),(16,4,0x5959b5955b555b95),(16,11,0x600c0280306d8040280500a0140281100a02c08809),(16,11,0x7808018050060000180f00a00c02803c0400c02803),(10,11,0x6010000140180300a05407805)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 52, 672, 1344, 2240] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 52, 672, 1344, 2240] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_52_672_1344_2240
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_52_672_1344_2312

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 5 [(5,5,0x3ff)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 52, 672, 1344, 2312] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 52, 672, 1344, 2312] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_52_672_1344_2312
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_52_672_1344_2336

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 6 [(6,5,0x1ffffff)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 52, 672, 1344, 2336] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 52, 672, 1344, 2336] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_52_672_1344_2336
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_52_672_1344_2816

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 4 [(4,5,0x7fff)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 52, 672, 1344, 2816] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 52, 672, 1344, 2816] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_52_672_1344_2816
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_52_672_2184_2320

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  (54025473589763, [(16,0x200510002141001050084013000204820201202002450200110800144108011022004240009044080404880100c0803082000a40)]),
  (93259102716932, [(8,0x4540100121040048100410840014208801048000b080010a40)]),
  (63059215525894, [(4,0x40041400090420103080004a40)]),
  (67114025976200, [(4,0x2052000814040023082000a40)]),
  (88649556005513, [(3,0x8010c00803080002a40)]),
  (27883653368714, [(3,0x201408000b080200a40)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 3 [(31,6,0x31c104b1c10430430410010412410c3143045041d82)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 52, 672, 2184, 2320] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 52, 672, 2184, 2320] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_52_672_2184_2320
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_52_672_2184_2336

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  (10045008478723, [(18,0x200510002141001050084013000204820201202002450200110880044108011022004240009044080404880100c2003100200c108002900010a10)]),
  (101829709962244, [(9,0x1150040048410012040104210005082000c1200050120023040800a40)]),
  (91646516799494, [(5,0x2148040041400090420023040004a40)]),
  (6091667505928, [(4,0x2050200091100013040008a40)]),
  (54263339879306, [(9,0x201408000c8101010c0000c2101010488003102000c100082900802a10)]),
  (22119813520782, [(6,0x1520000940440049001010820103100004a10)]),
  (97435633400463, [(6,0x150100051100083100200c100082900008a10)]),
  (79927463732250, [(4,0x1054004010500023100040a10)]),
  (63087073508768, [(3,0x9042000b100010a10)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 4 [(32,6,0x7608f2c00492c104b04904134104124124b3c9051041d82),(28,4,0x35107d11313117111913353153)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 52, 672, 2184, 2336] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 52, 672, 2184, 2336] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_52_672_2184_2336
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_52_672_2184_2368

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 3 [(4,11,0x310802)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 52, 672, 2184, 2368] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 52, 672, 2184, 2368] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_52_672_2184_2368
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_52_672_2184_2576

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 3 [(3,11,0x310e21)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 52, 672, 2184, 2576] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 52, 672, 2184, 2576] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_52_672_2184_2576
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_52_672_2184_2624

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 3 [(3,0,0x0)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 52, 672, 2184, 2624] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 52, 672, 2184, 2624] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_52_672_2184_2624
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_52_672_2184_2816

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 3 [(3,0,0x0)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 52, 672, 2184, 2816] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 52, 672, 2184, 2816] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_52_672_2184_2816
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_52_672_2184_3088

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 52, 672, 2184, 3088] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 52, 672, 2184, 3088] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_52_672_2184_3088
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_52_672_2184_3104

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 52, 672, 2184, 3104] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 52, 672, 2184, 3104] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_52_672_2184_3104
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_52_672_2184_3136

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 52, 672, 2184, 3136] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 52, 672, 2184, 3136] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_52_672_2184_3136
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_52_672_2184_3328

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 52, 672, 2184, 3328] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 52, 672, 2184, 3328] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_52_672_2184_3328
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_52_672_2240_2312

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 3 [(3,5,0x1f)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 52, 672, 2240, 2312] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 52, 672, 2240, 2312] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_52_672_2240_2312
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_52_672_2240_2336

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 4 [(4,11,0xc020000f81f)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 52, 672, 2240, 2336] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 52, 672, 2240, 2336] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_52_672_2240_2336
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_52_672_2240_2816

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 3 [(3,11,0x300800)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 52, 672, 2240, 2816] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 52, 672, 2240, 2816] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_52_672_2240_2816
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_52_672_2240_3080

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 52, 672, 2240, 3080] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 52, 672, 2240, 3080] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_52_672_2240_3080
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_52_672_2240_3104

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 52, 672, 2240, 3104] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 52, 672, 2240, 3104] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_52_672_2240_3104
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_52_672_2240_3328

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 52, 672, 2240, 3328] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 52, 672, 2240, 3328] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_52_672_2240_3328
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_52_672_2312_3088

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 52, 672, 2312, 3088] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 52, 672, 2312, 3088] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_52_672_2312_3088
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_52_672_2312_3104

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 52, 672, 2312, 3104] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 52, 672, 2312, 3104] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_52_672_2312_3104
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_52_672_2312_3136

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 52, 672, 2312, 3136] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 52, 672, 2312, 3136] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_52_672_2312_3136
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_52_672_2312_3200

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 52, 672, 2312, 3200] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 52, 672, 2312, 3200] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_52_672_2312_3200
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_52_672_2336_3136

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 52, 672, 2336, 3136] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 52, 672, 2336, 3136] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_52_672_2336_3136
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_52_672_2336_3200

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 52, 672, 2336, 3200] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 52, 672, 2336, 3200] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_52_672_2336_3200
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_52_672_2368_3200

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 52, 672, 2368, 3200] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 52, 672, 2368, 3200] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_52_672_2368_3200
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_52_672_2816_3200

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 52, 672, 2816, 3200] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 52, 672, 2816, 3200] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_52_672_2816_3200
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_52_704_1344_2184

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  (81651105890819, [(23,0x3c0020061000414021004c00401220008484008120800148104012028014410801102200424000904800141102010122004030080c200403041000b002012880010a100012480080910)]),
  (83928286272516, [(10,0x206800011480100504001140400442100050821004140008c100012841000920)]),
  (53163610875910, [(9,0x41420020448200110808042100090820024108008c100102c00800920)]),
  (102896874685192, [(16,0x40608008148002050800814080424480009110200c28002108201041408010420023080004c10000ac00400a20000a480100910)]),
  (62402042573325, [(9,0x81420080504002140810044400211080012880002a100802482000910)]),
  (80417252221201, [(9,0x100141080044210010a000142100810420083080100b008002840002920)]),
  (50688270348441, [(3,0x1018100083080080b00)]),
  (29346841606816, [(3,0x114040802880002910)]),
  (24313024610725, [(6,0x2050100030840103080100b000202880020910)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 7 [(16,6,0x1c90411c14471c1047041d84),(16,11,0x6c0130c80100201c0380900e03c0080100200400801),(16,4,0x119911b133311b11),(16,6,0x45041d81043243243041041),(16,3,0x24927d2796d9),(16,11,0xa004008360098e40162100400c0080300a01c01801),(16,3,0x249be93cdbc9),(16,11,0xe01c0080100e0040083600201c0380500f8e800801),(16,5,0x3c4210842139d6109c2b),(6,4,0x1d7b)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 52, 704, 1344, 2184] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 52, 704, 1344, 2184] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_52_704_1344_2184
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_52_704_1344_2208

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 7 [(9,6,0x37df7dc47df5d7)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 52, 704, 1344, 2208] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 52, 704, 1344, 2208] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_52_704_1344_2208
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_52_704_1344_2816

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 4 [(4,5,0x5ef7)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 52, 704, 1344, 2816] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 52, 704, 1344, 2816] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_52_704_1344_2816
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_52_704_2184_2320

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  (54162912543235, [(17,0x21410010500840130000848400812080014810009140800448200110800144108011022004240005044080404880100c2003102004a20)]),
  (64963723526536, [(10,0x254000814200205011001202200428002108201041400110482003100002a20)]),
  (27780575726474, [(4,0x8050200030848003100020a20)]),
  (4728894001567, [(3,0x8014804003100008a20)]),
  (54084822074784, [(3,0x9042000b100200a20)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 3 [(16,6,0x410410c11430c3049041d82),(15,3,0x3ecd649259)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 52, 704, 2184, 2320] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 52, 704, 2184, 2320] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_52_704_2184_2320
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_52_704_2184_2336

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  (10182447432195, [(16,0x850400414021004c008012200204820005204002450200110880044108011022004240005044080404880100c2003100010a10)]),
  (28918373419657, [(8,0x25200201408020428080108220041200050420203100002a10)]),
  (54091557964682, [(3,0x30848003100002a10)]),
  (98569504766607, [(5,0x540400148080051102003100008a10)]),
  (4550951477521, [(3,0x810501003102000a10)]),
  (80478295745562, [(4,0x1054002014200403100040a10)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 3 [(31,6,0xb0cb0431c10410411c11c10410c1143243043041d82)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 52, 704, 2184, 2336] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 52, 704, 2184, 2336] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_52_704_2184_2336
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_52_704_2184_2368

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  (36570726499715, [(16,0x1051000414021004c000212100204820005204800448200110800144108011022004240005044008404880100c0803040804a20)]),
  (47666052737030, [(7,0x41420080421000908220041200090420023040004a20)]),
  (62340168745491, [(7,0x21500008520200140800844401010a02003040400a20)]),
  (101364058110502, [(3,0x20010501003040010a20)]),
  (29002885634345, [(3,0x10012020803040800a20)]),
  (70579820677551, [(3,0x1014040083040400a20)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 4 [(16,11,0x20040280100600c0380300200c0080106c00b10802),(16,4,0x55135b111119151),(1,0,0x0)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 52, 704, 2184, 2368] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 52, 704, 2184, 2368] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_52_704_2184_2368
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_52_704_2184_2576

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 3 [(3,11,0x310e21)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 52, 704, 2184, 2576] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 52, 704, 2184, 2576] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_52_704_2184_2576
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_52_704_2184_2592

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 3 [(3,0,0x0)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 52, 704, 2184, 2592] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 52, 704, 2184, 2592] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_52_704_2184_2592
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_52_704_2184_2816

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 3 [(3,0,0x0)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 52, 704, 2184, 2816] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 52, 704, 2184, 2816] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_52_704_2184_2816
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_52_704_2184_3088

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 52, 704, 2184, 3088] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 52, 704, 2184, 3088] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_52_704_2184_3088
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_52_704_2184_3104

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 52, 704, 2184, 3104] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 52, 704, 2184, 3104] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_52_704_2184_3104
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_52_704_2184_3136

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 52, 704, 2184, 3136] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 52, 704, 2184, 3136] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_52_704_2184_3136
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_52_704_2184_3328

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 52, 704, 2184, 3328] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 52, 704, 2184, 3328] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_52_704_2184_3328
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_52_704_2208_2312

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 3 [(3,5,0x1f)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 52, 704, 2208, 2312] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 52, 704, 2208, 2312] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_52_704_2208_2312
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_52_704_2208_2368

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 4 [(4,11,0xc020000f81f)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 52, 704, 2208, 2368] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 52, 704, 2208, 2368] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_52_704_2208_2368
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_52_704_2208_2816

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 3 [(3,11,0x300800)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 52, 704, 2208, 2816] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 52, 704, 2208, 2816] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_52_704_2208_2816
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_52_704_2208_3080

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 52, 704, 2208, 3080] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 52, 704, 2208, 3080] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_52_704_2208_3080
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_52_704_2208_3136

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 52, 704, 2208, 3136] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 52, 704, 2208, 3136] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_52_704_2208_3136
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_52_704_2208_3328

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 52, 704, 2208, 3328] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 52, 704, 2208, 3328] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_52_704_2208_3328
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_52_704_2312_3088

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 52, 704, 2312, 3088] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 52, 704, 2312, 3088] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_52_704_2312_3088
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_52_704_2312_3104

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 52, 704, 2312, 3104] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 52, 704, 2312, 3104] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_52_704_2312_3104
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_52_704_2312_3136

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 52, 704, 2312, 3136] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 52, 704, 2312, 3136] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_52_704_2312_3136
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_52_704_2312_3200

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 52, 704, 2312, 3200] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 52, 704, 2312, 3200] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_52_704_2312_3200
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_52_704_2336_3136

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 52, 704, 2336, 3136] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 52, 704, 2336, 3136] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_52_704_2336_3136
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_52_704_2336_3200

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 52, 704, 2336, 3200] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 52, 704, 2336, 3200] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_52_704_2336_3200
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_52_704_2368_3200

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 52, 704, 2368, 3200] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 52, 704, 2368, 3200] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_52_704_2368_3200
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_52_704_2816_3200

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 52, 704, 2816, 3200] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 52, 704, 2816, 3200] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_52_704_2816_3200
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_52_2184_2320_2592

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 1 [(1,0,0x0)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 52, 2184, 2320, 2592] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 52, 2184, 2320, 2592] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_52_2184_2320_2592
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_52_2184_2320_2624

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 1 [(1,4,0xf)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 52, 2184, 2320, 2624] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 52, 2184, 2320, 2624] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_52_2184_2320_2624
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_52_2184_2336_2576

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 1 [(1,0,0x0)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 52, 2184, 2336, 2576] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 52, 2184, 2336, 2576] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_52_2184_2336_2576
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_52_2184_2336_2624

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 1 [(1,4,0xf)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 52, 2184, 2336, 2624] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 52, 2184, 2336, 2624] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_52_2184_2336_2624
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_52_2184_2368_2576

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 1 [(1,11,0x621)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 52, 2184, 2368, 2576] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 52, 2184, 2368, 2576] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_52_2184_2368_2576
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_52_2184_2368_2592

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 1 [(1,4,0xf)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 52, 2184, 2368, 2592] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 52, 2184, 2368, 2592] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_52_2184_2368_2592
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_52_2184_2576_3328

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 52, 2184, 2576, 3328] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 52, 2184, 2576, 3328] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_52_2184_2576_3328
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_52_2184_2592_3136

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 52, 2184, 2592, 3136] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 52, 2184, 2592, 3136] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_52_2184_2592_3136
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_52_2184_2592_3328

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 52, 2184, 2592, 3328] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 52, 2184, 2592, 3328] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_52_2184_2592_3328
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_52_2184_2624_3328

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 52, 2184, 2624, 3328] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 52, 2184, 2624, 3328] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_52_2184_2624_3328
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_52_2208_2624_3328

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 52, 2208, 2624, 3328] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 52, 2208, 2624, 3328] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_52_2208_2624_3328
end

set_option maxRecDepth 28000 in
set_option maxHeartbeats 65000000 in
theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8_H1_R1_H1_R1_H4_R1_H4_R1.H2 := by
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_52_642_2184_2336.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_52_642_2184_2368.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_52_642_2184_2576.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_52_642_2184_2592.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_52_642_2184_2624.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_52_642_2184_3088.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_52_642_2184_3104.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_52_642_2184_3136.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_52_642_2184_3328.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_52_642_2192_2312.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_52_642_2192_2336.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_52_642_2192_2368.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_52_642_2192_2592.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_52_642_2192_2624.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_52_642_2192_3080.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_52_642_2192_3104.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_52_642_2192_3136.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_52_642_2192_3328.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_52_642_2208_2312.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_52_642_2208_2320.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_52_642_2208_2368.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_52_642_2208_2624.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_52_642_2208_3080.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_52_642_2208_3088.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_52_642_2208_3136.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_52_642_2208_3328.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_52_642_2240_2312.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_52_642_2240_2320.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_52_642_2240_2336.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_52_642_2240_3080.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_52_642_2240_3088.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_52_642_2240_3104.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_52_642_2240_3328.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_52_642_2312_3088.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_52_642_2312_3104.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_52_642_2312_3136.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_52_642_2320_3104.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_52_642_2320_3136.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_52_642_2336_3136.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_52_648_784_1168.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_52_648_784_1184.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_52_648_784_1216.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_52_648_784_2120.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_52_648_784_2192.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_52_648_784_2208.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_52_648_784_2240.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_52_648_784_2592.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_52_648_784_2624.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_52_648_784_3080.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_52_648_784_3104.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_52_648_784_3136.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_52_648_784_3200.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_52_648_800_1184.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_52_648_800_1216.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_52_648_800_1288.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_52_648_800_1296.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_52_648_800_1344.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_52_648_800_2120.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_52_648_800_2128.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_52_648_800_2192.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_52_648_800_2208.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_52_648_800_2240.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_52_648_800_2312.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_52_648_800_2320.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_52_648_800_2368.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_52_648_800_2576.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_52_648_800_2624.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_52_648_800_3080.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_52_648_800_3088.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_52_648_800_3104.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_52_648_800_3136.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_52_648_800_3200.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_52_648_800_3328.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_52_648_832_1216.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_52_648_832_1288.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_52_648_832_1296.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_52_648_832_1312.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_52_648_832_2128.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_52_648_832_2192.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_52_648_832_2208.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_52_648_832_2240.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_52_648_832_2312.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_52_648_832_2320.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_52_648_832_2336.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_52_648_832_2576.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_52_648_832_2592.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_52_648_832_3080.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_52_648_832_3088.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_52_648_832_3104.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_52_648_832_3136.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_52_648_832_3200.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_52_648_832_3328.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_52_648_1288_2120.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_52_648_1288_2128.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_52_648_1288_2192.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_52_648_1288_2208.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_52_648_1288_2240.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_52_648_1288_2816.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_52_648_1296_2120.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_52_648_1296_2192.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_52_648_1296_2208.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_52_648_1296_2240.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_52_648_1296_2816.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_52_648_1312_2120.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_52_648_1312_2128.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_52_648_1312_2192.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_52_648_1312_2208.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_52_648_1312_2240.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_52_648_1312_2312.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_52_648_1312_2320.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_52_648_1312_2368.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_52_648_1312_2816.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_52_648_1344_2128.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_52_648_1344_2192.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_52_648_1344_2208.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_52_648_1344_2240.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_52_648_1344_2312.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_52_648_1344_2320.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_52_648_1344_2336.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_52_648_1344_2816.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_52_648_2192_2312.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_52_648_2192_2336.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_52_648_2192_2368.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_52_648_2192_2592.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_52_648_2192_2624.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_52_648_2192_2816.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_52_648_2192_3080.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_52_648_2192_3104.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_52_648_2192_3136.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_52_648_2192_3328.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_52_648_2208_2312.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_52_648_2208_2320.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_52_648_2208_2368.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_52_648_2208_2624.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_52_648_2208_2816.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_52_648_2208_3080.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_52_648_2208_3088.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_52_648_2208_3136.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_52_648_2208_3328.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_52_648_2240_2312.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_52_648_2240_2320.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_52_648_2240_2336.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_52_648_2240_2816.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_52_648_2240_3080.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_52_648_2240_3088.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_52_648_2240_3104.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_52_648_2240_3328.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_52_648_2312_3088.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_52_648_2312_3104.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_52_648_2312_3136.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_52_648_2312_3200.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_52_648_2320_3104.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_52_648_2320_3136.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_52_648_2320_3200.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_52_648_2336_3136.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_52_648_2336_3200.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_52_648_2368_3200.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_52_648_2816_3200.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_52_672_832_1216.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_52_672_832_1312.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_52_672_832_2184.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_52_672_832_2240.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_52_672_832_2312.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_52_672_832_2336.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_52_672_832_2568.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_52_672_832_3080.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_52_672_832_3104.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_52_672_832_3136.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_52_672_832_3200.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_52_672_832_3328.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_52_672_1312_2184.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_52_672_1312_2240.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_52_672_1312_2816.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_52_672_1344_2184.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_52_672_1344_2240.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_52_672_1344_2312.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_52_672_1344_2336.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_52_672_1344_2816.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_52_672_2184_2320.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_52_672_2184_2336.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_52_672_2184_2368.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_52_672_2184_2576.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_52_672_2184_2624.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_52_672_2184_2816.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_52_672_2184_3088.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_52_672_2184_3104.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_52_672_2184_3136.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_52_672_2184_3328.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_52_672_2240_2312.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_52_672_2240_2336.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_52_672_2240_2816.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_52_672_2240_3080.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_52_672_2240_3104.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_52_672_2240_3328.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_52_672_2312_3088.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_52_672_2312_3104.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_52_672_2312_3136.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_52_672_2312_3200.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_52_672_2336_3136.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_52_672_2336_3200.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_52_672_2368_3200.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_52_672_2816_3200.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_52_704_1344_2184.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_52_704_1344_2208.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_52_704_1344_2816.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_52_704_2184_2320.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_52_704_2184_2336.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_52_704_2184_2368.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_52_704_2184_2576.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_52_704_2184_2592.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_52_704_2184_2816.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_52_704_2184_3088.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_52_704_2184_3104.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_52_704_2184_3136.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_52_704_2184_3328.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_52_704_2208_2312.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_52_704_2208_2368.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_52_704_2208_2816.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_52_704_2208_3080.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_52_704_2208_3136.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_52_704_2208_3328.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_52_704_2312_3088.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_52_704_2312_3104.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_52_704_2312_3136.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_52_704_2312_3200.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_52_704_2336_3136.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_52_704_2336_3200.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_52_704_2368_3200.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_52_704_2816_3200.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_52_2184_2320_2592.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_52_2184_2320_2624.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_52_2184_2336_2576.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_52_2184_2336_2624.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_52_2184_2368_2576.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_52_2184_2368_2592.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_52_2184_2576_3328.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_52_2184_2592_3136.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_52_2184_2592_3328.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_52_2184_2624_3328.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_52_2208_2624_3328.tail ?_
  exact OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_nil
