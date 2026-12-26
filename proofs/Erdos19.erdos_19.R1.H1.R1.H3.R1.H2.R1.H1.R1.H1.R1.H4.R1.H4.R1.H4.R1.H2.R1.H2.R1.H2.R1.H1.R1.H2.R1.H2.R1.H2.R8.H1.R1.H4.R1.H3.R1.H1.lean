import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8_H1_R1_H4_R1_H3_R1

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

namespace E19InsideTwoLowPart_42_140_208_784_2368

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  (38808823891331, [(15,0x944001050100414020044a0020120240044800051042004408009048080410900103000140500210120803200800a20)]),
  (11970801113994, [(8,0x206040009808040490000320400844208010240803200020a20)]),
  (94431570875802, [(17,0x388000860200415000805200201404040500800520800148101012028004480041102100420810104220040901010120013040120a20)]),
  (94594025036065, [(6,0x2540002120800442082010448003200010a20)]),
  (108515377807652, [(5,0x942000250400094080103200002a20)]),
  (29700815264041, [(10,0x45080201280040490002110800242800410484004110200c800803040800a20)]),
  (11182797851696, [(5,0x40140810044100030140043040400a20)]),
  (79904960976951, [(3,0x10014400803040080a20)]),
  (90802616502589, [(3,0x110308003041000a20)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 7 [(16,12,0xb00d00500b00500b00b00501100500d00503696f006c83),(16,6,0xd8514514f2cd1452cb145145),(16,4,0x7311311b71711311),(16,12,0xd43003003007001009009009001001001003)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 208, 784, 2368] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 208, 784, 2368] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_208_784_2368
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_208_784_2592

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 5 [(5,12,0xa9f00096f)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 208, 784, 2592] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 208, 784, 2592] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_208_784_2592
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_208_784_2624

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 5 [(5,12,0xaa3000000)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 208, 784, 2624] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 208, 784, 2624] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_208_784_2624
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_208_784_3080

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 208, 784, 3080] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 208, 784, 3080] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_208_784_3080
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_208_784_3088

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 208, 784, 3088] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 208, 784, 3088] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_208_784_3088
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_208_784_3104

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 208, 784, 3104] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 208, 784, 3104] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_208_784_3104
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_208_784_3136

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 208, 784, 3136] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 208, 784, 3136] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_208_784_3136
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_208_784_3200

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 208, 784, 3200] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 208, 784, 3200] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_208_784_3200
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_208_784_3328

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 208, 784, 3328] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 208, 784, 3328] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_208_784_3328
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_208_800_1344

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  (27873617155463, [(24,0x262022018208006040009480080508000541010050204014041005008021280008490002120800844202010a0002420802104800140c0021024000c0500210120483200024c080202900200a10)]),
  (36922824104205, [(19,0x2019000016200011840400608000548002050800814080014a0020110410044081010a009041100110420104052001012000b040004c080802a00040a40)]),
  (109554594536976, [(13,0x80180840050100212080084810801202200444040108280040c08010240043040008c08000aa00400a40)]),
  (23246951141649, [(18,0x40064008018404005040101408004501100128002049000412080804812001108020411008104200240c0090c800203080080c100042900400a10)]),
  (64004458906515, [(20,0x10640004184000852000214020014821001110080442008110400444088010a0004420802104804040c00210140024048020c800803080800c100022a00800a40)]),
  (20214536000922, [(8,0x8602010140220044100411022083200004c100102900080a10)]),
  (49529967326624, [(4,0x148090011100023200010a10)]),
  (6083067959585, [(18,0x86200041480004500a0012400014810021110080441010104808041120010420084090201014020404a010c208003040200a800802900010a10)]),
  (81577309380900, [(3,0x21082000b080400a10)]),
  (26402250496297, [(7,0x1001810010502200140408048410012028103080010a80)]),
  (88530385931691, [(6,0x200602010120200844082010a0000b080400a10)]),
  (38744118037164, [(3,0x201202000b202000a40)]),
  (32685406552366, [(8,0x20060200812108003200100c201003040100c080802a00400a40)]),
  (37120198087225, [(3,0x1012102003040040a40)]),
  (59009643371456, [(3,0x94102003080200a80)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 13 [(16,12,0x700f00f00f036961006f9f95f95f006c3fc3f3bf2ff2ff),(16,5,0x3bce739eaf3beb58bce7),(16,6,0x411c7041041d873c754f1c7),(16,4,0xb111111117dd1bb1),(16,6,0xc30410430c10410762071c1),(16,5,0x184210842108721294a1),(16,6,0x1451470c30c53c30c51430f6),(16,12,0x1001036aa300300300300500300300300500b00301b005),(16,5,0xe427ba4294842139c21),(16,12,0x5005003003036faf00600700100100b001001001001001),(16,5,0x2a5f9294a548c632a463),(16,6,0x2493cf24f249d890c31430c3),(16,5,0xca7b39a5f34be694a529),(7,5,0x2533)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 208, 800, 1344] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 208, 800, 1344] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_208_800_1344
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_208_800_2368

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  (36397225513348, [(19,0x818202006020011500800520000344080050100112082004420101104080428000d082200412000504218040c02010240803200200c100012a02000a10)]),
  (15234973113226, [(16,0x260200414100805020009280000c8100811100084420009104008440810104802040c0801024002404a200c808003080042a10)]),
  (24206843722383, [(20,0xe0210015000805101001420400504000540440050080052401004840021204001444008110400142820010480084050020c800403080200c100042a00010a10)]),
  (39460729300496, [(3,0x8012020013201000a10)]),
  (38145802494994, [(3,0x10010448003200010a10)]),
  (5120275325081, [(10,0x406040011108800420880104402040c00030122003080400c100042a00080a10)]),
  (85085722498458, [(3,0x411020013040020a80)]),
  (49531086027552, [(5,0x988000148080090420083080010a10)]),
  (94044000803105, [(4,0x1052000212088003080010a10)]),
  (40760333422629, [(5,0x2120210041080090240103080010a80)]),
  (74568174820263, [(4,0x1048200111021003080004a80)]),
  (26402250496297, [(4,0x1050210012020803042000a80)]),
  (6297127485742, [(3,0x10014800203080200a80)]),
  (11169912857648, [(3,0x4014084003080400a80)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 7 [(16,12,0x500b00300b00f003003005003036961006f9f95f95f006),(16,5,0x2c4a3194a32c46f18c63),(16,6,0xc10431410490410450f63c3),(16,12,0xfaf006001001001001005003003001005003005001003007),(16,6,0x15714104d04104b0410452f6),(16,6,0x4c52f60410410455c1145141),(16,5,0x294b52ccab2d4ab2ae6b),(12,5,0x594b929765)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 208, 800, 2368] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 208, 800, 2368] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_208_800_2368
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_208_800_2568

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 5 [(5,12,0xf9f00095f95f)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 208, 800, 2568] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 208, 800, 2568] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_208_800_2568
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_208_800_2576

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 5 [(5,12,0x961)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 208, 800, 2576] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 208, 800, 2576] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_208_800_2576
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_208_800_2624

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 5 [(5,12,0xaa3000000)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 208, 800, 2624] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 208, 800, 2624] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_208_800_2624
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_208_800_2688

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 5 [(5,12,0xaff000000000faf)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 208, 800, 2688] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 208, 800, 2688] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_208_800_2688
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_208_800_3080

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 208, 800, 3080] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 208, 800, 3080] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_208_800_3080
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_208_800_3088

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 208, 800, 3088] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 208, 800, 3088] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_208_800_3088
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_208_800_3104

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 208, 800, 3104] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 208, 800, 3104] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_208_800_3104
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_208_800_3136

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 208, 800, 3136] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 208, 800, 3136] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_208_800_3136
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_208_800_3200

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 208, 800, 3200] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 208, 800, 3200] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_208_800_3200
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_208_800_3328

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 208, 800, 3328] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 208, 800, 3328] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_208_800_3328
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_208_832_2336

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  (80439018012034, [(23,0x20018408006020401480100502020140410050080032100084810005202080442008110400144090010a00804208201048040411020104200440c0101024000c0500030122003040100a80)]),
  (103637086016516, [(20,0x206040801808004540200148008050820014040024a00011220400482080110804044100090a0003420880104800141084010300044048400c400012a00020a10)]),
  (30080410131210, [(19,0x101840002602004142001050400414080105008009280000c8100091044004408201048040410808103020040900090120083202000c40010a840040a08)]),
  (41934630672528, [(5,0x200142000848201011100803040002a80)]),
  (102409632993553, [(12,0x4054001014080804880041208008480800911080044200110440203200400c409002840120a08)]),
  (35941815706642, [(17,0x101880010604040148010051000034100105010401402080484000311004042810010440204091000c800023102000a800102840100a08)]),
  (85085722006938, [(11,0x3880010540000520401044084010822003200100c400013040010a800202840200a08)]),
  (57233801290143, [(6,0x20050200052200014808400c400103040008a80)]),
  (66023760444192, [(3,0x210144003200010a10)]),
  (66556478544161, [(3,0x2010142003100010a10)]),
  (54439796971817, [(3,0x814400103040020a80)]),
  (29296677323054, [(3,0x10010148003100080a08)]),
  (57491400471732, [(3,0x30140043100020a80)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 7 [(16,12,0x900900500500b00d00500900500500501700503695f006),(16,12,0x6f9f00d00b00900b00500500900b00500500900b005009),(16,12,0x9009003003005003003003009003003005013003036961),(16,6,0x445d8b0c30c31450c50c30c5),(16,4,0x599599955bd59555),(16,12,0x1001001001036faf00600500500900b00500500500b005),(16,4,0x11f1711711111111),(16,6,0xc32c30cb643d8104d0551c1),(16,4,0x33bf3b3b3dfb33d3),(7,2,0x3f)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 208, 832, 2336] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 208, 832, 2336] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_208_832_2336
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_208_832_2568

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 5 [(5,12,0xf9f00095f95f)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 208, 832, 2568] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 208, 832, 2568] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_208_832_2568
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_208_832_2576

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 5 [(5,12,0x961)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 208, 832, 2576] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 208, 832, 2576] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_208_832_2576
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_208_832_2592

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 5 [(5,12,0xa9f00096f)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 208, 832, 2592] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 208, 832, 2592] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_208_832_2592
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_208_832_2688

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 5 [(5,12,0xaff000000000faf)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 208, 832, 2688] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 208, 832, 2688] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_208_832_2688
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_208_832_3080

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 208, 832, 3080] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 208, 832, 3080] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_208_832_3080
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_208_832_3088

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 208, 832, 3088] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 208, 832, 3088] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_208_832_3088
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_208_832_3104

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 208, 832, 3104] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 208, 832, 3104] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_208_832_3104
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_208_832_3136

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 208, 832, 3136] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 208, 832, 3136] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_208_832_3136
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_208_832_3200

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 208, 832, 3200] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 208, 832, 3200] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_208_832_3200
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_208_832_3328

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 208, 832, 3328] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 208, 832, 3328] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_208_832_3328
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_208_2336_2568

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 3 [(3,12,0xf9f00095f)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 208, 2336, 2568] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 208, 2336, 2568] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_208_2336_2568
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_208_2336_2576

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 3 [(3,4,0xf)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 208, 2336, 2576] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 208, 2336, 2576] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_208_2336_2576
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_208_2336_2624

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 3 [(3,4,0xff)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 208, 2336, 2624] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 208, 2336, 2624] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_208_2336_2624
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_208_2336_2688

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 3 [(3,4,0xfff)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 208, 2336, 2688] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 208, 2336, 2688] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_208_2336_2688
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_208_2368_2568

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 3 [(3,12,0xf9f95f95f)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 208, 2368, 2568] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 208, 2368, 2568] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_208_2368_2568
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_208_2368_2576

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 3 [(3,4,0xf)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 208, 2368, 2576] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 208, 2368, 2576] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_208_2368_2576
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_208_2368_2592

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 3 [(3,4,0xff)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 208, 2368, 2592] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 208, 2368, 2592] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_208_2368_2592
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_208_2368_2688

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 3 [(3,4,0xfff)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 208, 2368, 2688] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 208, 2368, 2688] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_208_2368_2688
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_208_2568_3136

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 208, 2568, 3136] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 208, 2568, 3136] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_208_2568_3136
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_208_2568_3328

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 208, 2568, 3328] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 208, 2568, 3328] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_208_2568_3328
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_208_2576_3104

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 208, 2576, 3104] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 208, 2576, 3104] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_208_2576_3104
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_208_2576_3136

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 208, 2576, 3136] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 208, 2576, 3136] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_208_2576_3136
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_208_2576_3200

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 208, 2576, 3200] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 208, 2576, 3200] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_208_2576_3200
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_208_2576_3328

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 208, 2576, 3328] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 208, 2576, 3328] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_208_2576_3328
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_208_2592_3200

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 208, 2592, 3200] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 208, 2592, 3200] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_208_2592_3200
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_208_2592_3328

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 208, 2592, 3328] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 208, 2592, 3328] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_208_2592_3328
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_208_2624_3200

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 208, 2624, 3200] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 208, 2624, 3200] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_208_2624_3200
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_208_2624_3328

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 208, 2624, 3328] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 208, 2624, 3328] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_208_2624_3328
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_322_530_580

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  (109972772610561, [(23,0x2001900200610001182004060400814800205100081408002501008140200448800211200084420009104400424004108220041400110244004050008d001002c002004c08001280088308)]),
  (58139584280962, [(23,0x401c000806801001880800602048150010050202014040084c00011220004448008111020043010010a040042088010500804120003030000c05001050801013000804a00101240002308)]),
  (52914972890371, [(20,0x462000038404006080021810202510004140401050084013000044a004012208004480801108801441100103040040900050140023400004508c001240200308)]),
  (72953378280324, [(25,0x81a0000461000818201006040201420800502200140480050081013000044881001208080448010111001044100090c000242804010900014208801048080340001051008014204004c00081280040308)]),
  (57572724876805, [(14,0x164000098800026020081480080510080142002042410010302004050040d0080014400405080021300002308)]),
  (48588984135046, [(18,0x10640040180800850800214108005022001208400444000510408043000810a001042090010502004120002d0020014410005082001240400308)]),
  (107495792353543, [(11,0x21c001005401001280008430004104808040c00210240102c0000850800413001004a0)]),
  (6808750884104, [(15,0x81c0000264008014400205040801208040448080111001041401010300404090100b0044014402005080041280020308)]),
  (82719251893257, [(3,0x80102401014408004c0)]),
  (109520374274698, [(6,0x2504000d28000844202005100081300004308)]),
  (82280319388043, [(7,0x5a00004504000912000834004005080011301000490)]),
  (3457886293005, [(6,0x162002012801004420010b0040014400024a0)]),
  (12101226998286, [(3,0x32800081280020308)]),
  (106894220900884, [(8,0x200620200180801041400410142002c0200051002013000204a0)]),
  (54828706316822, [(3,0x101c0020014400204c0)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 35 [(16,10,0xc0300c0300c0500c3683d25495253bc610e24b),(16,4,0x555335b335533353),(16,6,0x430430410430c10760c32c3),(16,5,0x18c2308423185e108721),(16,6,0x414c10430430410430c1076),(16,10,0x3c090da4b00c0300403004010040300c0704c01),(16,5,0x49ce73cce759ce73ace9),(16,11,0x916efdd0aff5febfd2580f00e0240480700e01c04809),(16,12,0x1001007005001001036d4fda3da336132fd3f3df3c73a9),(16,4,0x9119b75151175771),(16,10,0x49525495250b125495253bc6192c070140100401),(16,12,0x12512512521312512512524bc3f21324b24b3a12ff2ff2ff),(16,10,0x14030140300c0300c0300c0500c3692c2649525),(16,4,0x33b355535b35353b),(16,12,0xda3da332f4694613df31f3c7c3f30748b3bf2ff2ff2ff24b),(16,6,0x1452c52c514b2cb2cb145176),(16,10,0xc3692c2605405014050140b0140b02c0501405),(16,4,0x373d37f37373333d),(16,6,0x3c73cf6f60c33c31c71c33cf),(16,5,0x3ede739cf739cf739ce7),(16,12,0x3df31f3c7c3f30748bc3f2ff2ff2ff00f00700f017007007),(16,12,0x100f00100f00100100d00100100100d00d001001036ea3),(16,11,0xab6d859780d02e004008010360340080f0020040080d),(16,11,0xe054018070060240180300600c0680306c92c1459b),(16,6,0xd830c90c71c70c95431c3343),(16,5,0x39e6739e673a4fb3a629),(16,12,0xc3f2ff2ff2ff24b01d00700901b007007007009007007007),(16,12,0x2ff2ff02024b59bda336132f58bea33df31f3c7c3f3073bf),(16,12,0x2ff020d4fda3da3361469d3f3df31f3c73a948b3bfc3f2ff),(16,12,0x24bd4fda3da332f4694613df31f3c730748b3bfc3f2ff2ff),(16,12,0xda3da336132f00a3df31f3c7c3f30748b3bfc3f2ff2ff2ff),(13,12,0xda3da336132f46955bda336132f00a461)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 322, 530, 580] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 322, 530, 580] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_322_530_580
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_322_530_584

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  (64054273151876, [(28,0x206800011840020608040181000454000034408005022001404800500900130000448800412040404440041104002428040109000342082010241003100004a80008148001251050013000204a040092080044448020c80400304)]),
  (109147363255813, [(30,0x16400009880002602008148020050802014100104c00041220000c811001110000c4100810c00204281801050200411200103020040500c2d004012a00040520800144004050841014100084c000812080404504201110c004301000c80020304),(1,0x9a00)]),
  (48593366037894, [(30,0x404811001110001442000510408043000810a04004240049082400414010104440040c01010240104050002d000403200200c400082c00080a80002148100050800414101084c00401280100482104114040044401010c10003201000c100102a0),(10,0xe80004190002060804018101006020021500010508002141000a5008081220)]),
  (84918275148809, [(27,0x3900001610010182004060400094802805020003300010481040112020043004010a0020420a00105010040920010142003402000c80800310000ca800101440050504200130020049010012080204500040c80080304)]),
  (3967140567818, [(28,0x107000011a00140610000980800250080213000024a00081110008442000910440042088810302004090100d008003202000c400102c00080520100144008050800214100204c0008120840045020011120803200010c104002a0)]),
  (91420964020365, [(26,0x4007000211840080602008148002050800814081004c002012800024810201120200444040110800142402010442004050010b000802a0100051000094220004c0800928080048200111400024440010c800022a0)]),
  (38848131770894, [(25,0x41880004610000550000151001014080015012003300000ca020011200084440200d008003200140c400102c00004a80008148000250804014120004c0008128210048208011411004300410c110002a0)]),
  (62475311668752, [(30,0x100620000984002060210015002005202001420001502100140440050080213001004a0020120410043020010a0100420820104420040901010140013400100c80000ac0000252002014200805040009280800490080114040044400090c00102a0),(1,0x21a00)]),
  (12994529121042, [(20,0x406200041810008602040144002050800414041005008041280004448001311001044200051044004110104d000023100002b0004014801005080009410020490)]),
  (27728444406292, [(30,0xe102001820800602000550000850201014042004a010012200804440221108200430004105000141104010300104050004d000103100800b000802a00020520800144080050802013000204a0400124002045040010c00203200100c100202a0),(3,0x2001c000016800801880)]),
  (63624799339030, [(11,0x101c0040060401014200405010002c800803100800510200142020050400210c0020320)]),
  (111841622696089, [(21,0x41c0000264001018100105200801220008448001110800844108010c002040c0400d000083200010c401002c02000520002144100050880014100044a01001240010444)]),
  (109559546128668, [(13,0x801810002510008142001044800411044004140020c80200310000451008014110004900020c800042a0)]),
  (58848837411231, [(3,0x1018800041282000320)]),
  (74397855757728, [(12,0x20060800814400205009001120008444000903000214200404a0200124000244420010c0800320)]),
  (23881679903009, [(3,0x41c001001110008430)]),
  (40997817287202, [(7,0x2019000104140100c4000414400204a080012400402a0)]),
  (67827500485795, [(3,0x4014082003400008444)]),
  (79202026871590, [(6,0xf000021440200340010048208010c0200320)]),
  (33070192941863, [(3,0x30500201240200444)]),
  (98701923377960, [(6,0x800520008144000a31000084300200c800802a0)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 33 [(16,10,0x34050140501405014050140503c363bc61a2c36),(16,5,0x994ad694a52bdaf695a5),(16,6,0x2c52452c5145145145145176),(16,6,0x14517624514f24514514b145),(16,4,0x5b5bd595b5555555),(16,6,0x14514514517624514d245145),(16,4,0x95555d55bd95b555),(16,6,0x6534d93cf4cf4cf3f624514d),(16,6,0x4cf84f3d364f3d93cf3cf3cf),(16,6,0x3452452c5145145145145176),(16,6,0x14517624514d24514514514b),(16,4,0xfd55f595d5555555),(16,6,0x14514514517624514d245145),(16,4,0x9550bd55d595bb55),(16,6,0x2c92532c94cb2492f624514d),(16,6,0x2498532536492d92cb4c924b),(16,6,0x345245145145145145145176),(16,12,0x48bc3f2ff2ff00900500500d00900500500500f00d00500d),(16,12,0x130050050050050050050050363ef36132f58b3c7c3f307),(16,6,0x145145a4514d345245345145),(16,6,0x345145145145145145d8514d),(16,6,0xd8514914514534514d345245),(16,4,0xd595d55555555555),(16,8,0x336ef6138090d090505050f0d05050d),(16,4,0xddd5d3d353355335),(16,10,0xc03014030da5b04c0300c03034050140301403),(16,4,0x35337d5937353355),(16,9,0x8140a05008146d69b482406030181c0a05),(16,4,0x115115111d1d1551),(16,10,0x40100c0300c0100c365a569a2c130040503401),(16,4,0x1113313111911531),(16,12,0x36132fd3f3df3c7c3f30748b3bfc3f2ff2ff009001003003),(16,10,0x240101c0101407004010040501405004050dbef),(16,12,0x34e07d4f00100500d001005005001007005005001001001),(16,8,0x1303030503030305050303051336ef61),(16,10,0xda5b04c0300c0304c0501403014030a41304c05),(16,5,0x3cca918ca318ca518ca3),(16,6,0xc3043d890c30c71450c50c3),(16,4,0x3113311911513113),(16,6,0x1c71c74d31c7d890430c1041),(16,5,0x99ce79cf393cfb33ce79),(16,6,0x4114114104515d045d934c7),(16,6,0xd8b0456c104114104504104b),(16,4,0x1119115111133313),(16,6,0xc3143d890434c10410c10c3),(16,5,0x18f2319ca918ca3194a3),(16,6,0xcb2430c3243d890c30c7145),(16,5,0x1a67500fa31cd2918c63),(16,6,0x490430410430c9043d890c3),(16,10,0xbfc090040300c010040100c03004030040100409),(16,12,0x3001001001003003003001003036c3f30748b3bfc3f2ff),(16,3,0x24b2cb649069),(16,11,0xa0140280500a0140480500a0daadbef6c2cbc05803),(16,5,0x394a52e4a53d4a92a4a5),(16,6,0xc31430c31450c30c50f6145),(16,8,0xef610303070505030325030307130509),(16,6,0x3c30dd0c50c30c5143143da6),(16,6,0x143d9f0c30cf1450c50cf143),(16,4,0xddd3d33d35333533),(16,6,0x1450c3143da50c30cd1450c5),(16,4,0x5535dd53d33d3533),(16,6,0xc50c31450c3143d930c334d),(16,4,0x333d5533df53d33d),(16,6,0x3430cd0c30c31450c3143d95),(16,12,0x3bfc3f2ff01300300300300d00500500000300d00d00500d),(16,12,0x50030030030050050030030050030363df3c7c3f30748b),(16,5,0x1b6651946d6b4a318da3),(16,6,0x14534514514514514514fd93),(16,10,0x4c36cbc1303c0d014050140d03c0d0340d0140d),(16,5,0x2b5a52b4a52cca5294a5),(16,6,0x1451453f614534514516934d),(16,4,0x5ddd5dd55d555555),(16,6,0xc30c51430c50f6145345145),(16,4,0xd5533ddd53d33d35),(16,10,0x5c1d05c1705c0f03c2705c0f03c3684c2c00c03),(16,5,0xbbeef7f6ef7bdef7beef),(16,10,0x240300c1700c0300c030140500c03014030da5b),(16,6,0x43d890c30c91450030c3149),(16,4,0x3111911b91311139),(16,12,0x30748b3bfc3f2ff2ff25b009001003003001001001003003),(16,12,0xb0010050010030010010010030030010030363df3c7c3f),(16,6,0xd8b0c10410c10c30c1041041),(16,4,0x5955b55555555555),(16,10,0x1436fbf61cbc0b03c09014050140f02c050140b),(16,5,0x2a5252dca5294a5294a5),(16,6,0x1430c50f614524514514514f),(16,6,0xc30e31432430d70c50c30c5),(16,6,0xc30c50c3143da60c3245143),(16,4,0x37553537d3933735),(16,6,0x14b1451451451453c5d890c3),(16,6,0xd8b14534b1451452cd14b2c5),(16,4,0x5393375533553353),(16,6,0x145145d890c30c71470c30c7),(16,4,0xb5d59955bb55555),(16,6,0x145145145145d89145349145),(16,4,0xd9555fdd59955555),(16,12,0x30030050030363df3c7c3f30748b3bfc3f2ff009005005),(16,4,0x337d533373533355),(16,6,0x145145145145d8b0c71c50c5),(16,4,0x555db5bd5955b555),(16,10,0x1405014050140501405014050dbefcbc0b03c09),(16,4,0x57555557d5795575),(16,6,0xc31c31430c31450c3143d85),(16,10,0x83e0f0a00300c070140500c0300c0703c0500c09),(16,10,0x2401004010140100c010040300c03004030da0f),(16,10,0xe86ffbfc090040300c010040100c0100c0100401),(16,12,0x703602250f55b3ef36132f4694613df3c7c3f30748b3bf),(16,5,0x3bcefb9cf189ce73bee7),(16,6,0x4cf4cf3f65cf1cf1c71cf44f),(16,5,0x8822f7bdef9be318bdef),(16,6,0x44f3cf4cf4cf3f64cf5cf3d3),(16,5,0xbbdf38be2f7bdef9be31),(16,12,0x70363ef32f4694613df3c7c3f30748b3bf2ff2ff01300f),(16,6,0x4474531c74514471c78514c7),(16,6,0x1cf4c71f64c74471d14d11d1),(16,5,0x8be6f79df339e3189ce7),(16,10,0x1405014050140f01436a6c2203c0f01c0701c0f),(16,4,0xb550d5d5bb55bb55),(16,6,0x2cb0530414cb4c12f62c514d),(16,6,0x5c185304104b04104104b041),(16,12,0x10010050050050010050363df3c7c3f30748bc3f2ff2ff),(16,4,0x15115111111b1515),(16,6,0x14514514514514f1762c5041),(16,4,0xbfb555dd5bd5b55b),(16,11,0x600c0280500600c018050060d94d824b3756db0b2f),(16,4,0x3d955033d59933b3),(16,6,0x411c90410410c32410f6243),(16,6,0xf62410d30410430c1041049),(16,4,0x1119111511113331),(16,12,0xc3f3073bfc3f2ff2ff00900100300d001001001003003001),(16,10,0x40700405004010040100c0300c0100c36f7fc7),(16,11,0x65f62c058030020040080300200c0180100200400801),(16,12,0x32fe17d3f3df3c7c3f30748b3bfc3f2ff2ff02059b3ef361),(16,10,0x14070140501c0501405014050140501436fbf61),(16,12,0x1cd4f005005011005005005007005005007005007009005),(16,12,0x50050050363ef361469d3f3df3c73a948b3bfc3f2ff2ff),(16,5,0x2b4a9494ad69665294a5),(16,12,0x30748b3bfc3f2ff2ff01cd4f00500500d005005000017005),(16,11,0xe0040080103204c0480100e0d9f7b2f8d3185efbc7),(16,5,0x984e93d4210852109d21),(16,12,0x30010030363dfc3f30748b3bfc3f2ff2ff01cd4f001007),(16,3,0x649249a5925b),(16,6,0x1451451451764c30410430c1),(16,5,0x296ed2b5a5494a5294a5),(16,11,0xa0140280500a0140280506d56db0b2f02604404805),(16,4,0x555d5dd599555555),(16,12,0x3ef36132f00a3df3c7c3f30748b3bfc3f2ff2ff005005009),(16,6,0x411c11411c1041145141176),(16,11,0x6c2cbc0546100a0040280500201c0280500200400801),(9,11,0x1f7b6165f1a6adbef)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 322, 530, 584] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 322, 530, 584] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_322_530_584
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_322_530_672

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  (11587101598848, [(28,0x2006201001840400608040150012052010014020804c0020120840048100111104404421001090020420804104801041100210240203400200c20010148004050801014101004c0040124002048204011401004488001110008424)]),
  (82020273634690, [(30,0x8006020481500100504040140808050104014020084c00121204020448008111002044108010c020041402010480404110203030000c050040c800103100002c2000814800405040101300080490820120804044808011100804300081090002308),(4,0x1007000201a008006400011820)]),
  (62819838559491, [(30,0xe101001820008604080944001050100414021004c00081208200448080110880144100090c0004424000904800840c10010240014050008d004003200200c20000948000450804014100024c0400124100248280011408004480021090200308),(2,0xf000013880)]),
  (81750872200196, [(30,0x206800101900004610008182010060400034400805082001408800501200140220048200112040404480101110050441001109000142088010480044050400c4000230800205200049440200508004141020049000092084004480011110040308)]),
  (31011914362246, [(30,0x8504002140400a5008005300010490000512040044400051080014410a010c0400424004908240041408010482004110081030000b400100c800803100008520200144100050800414100084c0200124010048210411410084480101090800308),(5,0x3a0001064000818201006040021420)]),
  (81107513188615, [(26,0x87001001a0008060804015001005100401404100500802130001049010012040084300005090008420804104800840900030140483200020c400043080008520002142001050400413000804904001120002430)]),
  (62382606922761, [(25,0x101c00001610010181004060200094800805020003300010490004120410044800050c0800424008108220040920010148003200004c200101480040510014141100048200811400204300041090010308)]),
  (100724113709834, [(25,0x41c000046800401880040610000980802050402014080084c000032040084420009104002430000905000240c08010240403402000c401801440080508008130040049020011408004440041090080308)]),
  (61925079429772, [(29,0x81a00002640200182002054000414802005020801404080490020120808048120011200024420009104000c30008108202041100810240013400004c8008031000045100101420080504100120804045000111100084304001090040308)]),
  (3453595519245, [(11,0x100588002052000814200805040009240001310100051000294220004900021120002444)]),
  (100097450936846, [(17,0x11a000106200101840004604010120820044800211100084240200d002003200040c4000814820004c0800120800244804010c0040308)]),
  (32177238222352, [(11,0x40188020060208014800104420040c800403100080504200130001044800090c2000308)]),
  (100107535246481, [(9,0x201240010482004110802041100090300024050080c2000414404004c0)]),
  (6795479090067, [(11,0x2188004050810013000084480009090008412002101402034001005080801110800430)]),
  (54132326416404, [(13,0x21808000d1000032400104140004d008001440800508800120808044808011110024300801090002308)]),
  (49685391286425, [(10,0x10700010181004041408010241003400800c2000214410005084001120010444)]),
  (53204236460186, [(10,0xe20000384008052002014020024440020d0040030800045100009420004430)]),
  (97559277372707, [(4,0x1060400805080021110800430)]),
  (79284336435493, [(4,0x20061000051100081110010430)]),
  (35535587093286, [(3,0x1011100101410004430)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 32 [(24,10,0xc030340500c0300c0900c0300c0300c050240300c0300c030d8610d28b),(24,6,0xc30cd0cd5430cd3430c3343d830c31450c5),(24,6,0xc30c30c71c31c3443d830c354d0cd0c335d),(24,6,0xc51c30c3143d830c33c70c70c34470c30d1),(24,6,0x245145d830c31450c50035c70c30c90c30c3),(24,10,0x83c050240901405014050341103409034050140903405024050140502405),(24,6,0x1431430c52430c32430c70c31c30c30c50f6),(24,6,0xc90c30c32430c30c52430c30c50f60c30c5),(24,6,0xc32430c30c51c30c30c50f60c30c53c3143),(24,6,0x1c73471cf1d13cd1f60c30c51431433451c3),(24,6,0x1c30c30c50f63471cf1c71cd3471c71c7347),(24,10,0xe86ffbfeff00c0300c0501403014030340500c0300c030240300c0300c05),(24,11,0x600c0180d00600c018030060140380300600c018050060d9b0b2fa96f1dd4c8b),(24,6,0xc30c30c71c30c30cf0f60c31451430cd143),(24,12,0x5009009005009005005005036d4f00300300f003009003003011007003003003003009),(24,10,0xbbcef3bc2e1840f014050140503c11014090240f014050240f0140901405),(24,6,0x411430450c10490410c10430c10c10430f6),(24,6,0x430c10490410c10430410c10430f60c30c1),(24,6,0x490411411450412450451760c30c1041143),(24,6,0x24924924924924937614924104114f045241),(24,12,0x3c7c3f30748bc3f2ff2ff2ff00d00900900f00d00900900d00d01d00d00900900901100d),(24,12,0x1101100301102501100300301b01100301b011003036028eb7eafdaf36132f58b54b31f),(24,6,0x5570c32cb0c32c3d830c36e50e30c34430c3),(24,6,0x3430c3343d830c35550d50c35c30c32d50d5),(24,6,0x2c3d830c354d0cd0c37430c33510cd5510c3),(24,5,0x18eb51d46318c635d475adc6b58c63),(24,6,0xcd0cd2c30c32d10cd9d10cb2c30c32c3d83),(24,6,0x2cb2cb2d12d18512cb2dd2d12dbd830c35cd),(24,12,0x300b00303632f58b42531f3c7c3f30748bc3f2ff2ff00b00b01101b02100b02301d021),(24,5,0x18ee3a8c7118c635c471ac4635ac63),(24,6,0x3430cb0c30c32d10cd5510c32cb0c30cb0f6),(24,6,0x45185b45145155145155175b4516f60c3343),(24,10,0x40100c010040300c0100c0100c0100c3684c2a04415054110541d0441d),(24,6,0x1cf0413c73c11f60c30c10411c30530c1053),(24,6,0x3c73df1f63c71c10411cf0534c10510411c1),(24,10,0xbfe5b03c0701c0f01c0701c0f04c0701c0703c1301c0701c0f01c0f01c07),(24,12,0xf00f00100100f00100f00101b036eb3db336132f58b54b31f3c7c3f30748bc3f2ff2ff),(24,6,0x43043da63c10417cf05b3cf04174105b041),(24,6,0xd830c30410450c11c30c12410430410c3043),(24,4,0x553533933395337933733353),(24,6,0x5c11c9041241045041141049245045d830c3),(24,6,0x1c92471c72472471c92497c7d851c7041045),(24,6,0x410430c1043043043d9f1c74c71c77531c7),(24,12,0x42531f3c7c3f30748bc3f2ff2ff003003003001001001005003001003003001001009001),(24,11,0x120240280500a0240280b00a0240480500a014048090120140280506cfbdb0d8b),(24,6,0x49041141045141049045045d892452455cb),(24,6,0x141045141041141176915041045741249141),(24,6,0x4104914117614924104114d049345049041),(24,6,0x14117614924104114d049341049041141045),(24,4,0x5991115f1951191151551151),(24,6,0x4114d04d141049041041145041041141176),(24,12,0x50090050090050050050363ef32f58b42531f3c7c3f30748bc3f2ff2ff00d009009001),(24,6,0x14117624914914d449345145245345245145),(24,4,0xf1115f19f511911511551111),(24,10,0x140300c0300409004010040100c03004030040100c0100c3683e0f83c28),(24,12,0x50f55b5ef36132f46954b31f3c7c3f30748b3a12ff2ff2ff003003003001001001005003),(24,6,0x450c52430412410430410c10c10c3043da2),(24,6,0x245041241045045141245045045d830c3041),(24,6,0x2410410430c10c1043043d852490410453c5),(24,12,0x32f46954b31f3c7c3f30748b2ff2ff2ff003003003001001001005003005003003001001),(24,6,0x1430450c30412c10430410c30430410c10f6),(24,6,0xc30c32470c31c90c31c30c30cb0f60c3041),(24,6,0x2410450411450490411411760c34c32430c9),(24,10,0x140100409014010140101436a6c2403c01004010140f0140903c0500401),(24,6,0x24924f6762c924104114f249141049041141),(24,6,0xf63c924f3c924f24f24924964f249249249),(24,5,0x18421a8c631842b084211842308461),(24,12,0x300100100300100100300100303636132f58b54b31f3c7c3f307c3f2ff2ff2ff003003),(24,12,0xc3f2ff2ff2ff02059b003003001001005003001003003003001001019001001003001001),(24,12,0xb00700700900900700700900700900900b00b036ef736132f58b54b31f3c7c3f30748b),(24,12,0x31f3c73a948bc3f2ff2ff2ff01cd4f007007017007009017011007009007007009009007),(24,11,0xafe00280100202c0080100a004028050020040f8050020140080506cd8634d4b),(24,10,0x240901c0701c0701c0901c07024070240902c070d80701c0100405fe001),(24,12,0x32f46954b31f3c730748bc3f2ff2ff2ff01cd4f00700700f00700900f013009009007007),(24,6,0x1cd3471c71cd3471c76473471df1d964d1f6),(24,6,0x1c71c92471c72472471c91c924f1f61c7847),(24,12,0x3655b36132f58b54b31fc3f30748bc3f2ff2ff2ff01cd4f00700700f00700900f011007),(24,4,0x353533335953353359333353),(20,12,0x36132f58b54b31f3c7c3f30748bc3f2ff2ff2ff003003005)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 322, 530, 672] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 322, 530, 672] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_322_530_672
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_322_530_704

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  (2825367790720, [(26,0x2006201001840400608050150002052010014020804c0020122000248210012040044441101108400424008108201041200450440084090200c200101480040508002128010049000111401004488001110008424)]),
  (49034219765122, [(30,0x800640200184000460820018081005400401480200510040142010050202014040084c00121204020444008110440042800030902004140a010480404110201030000c050002c8000814808004a0200124020044420010c00204240010c80002308),(2,0x1007000201a00)]),
  (62836347340035, [(30,0x8604080944001050100414021004c004012200204820005204800448080110800144100110900804208009048001411100103040040900050144803200200c4008030800025200011421000490800114080444880010c00084242000c80200308),(4,0xf000003880000e101001820)]),
  (90442552218500, [(29,0x81a000046100081820100604001150080052020034408005022001404800500810130000448810012080404440041104002428040109000142082010241003100028c200081480002510008128010044800111100204248020c80040308)]),
  (101382806023558, [(25,0x3a0001064004018101006020021420008504002140401048110011100014420005104020428004104402040c0100c8008031000085202001441000508004128041045010211204004440101090400308)]),
  (83673622094087, [(19,0x21c004006800401500080448080110808042800210820104120021024000c050020c8000831000085080401280080450080112020044400090c2000308)]),
  (79970472834057, [(20,0xe40010181000252008014102805020041204100448080105000141220010148003200004c2001014400044a0080124002045020011200104240800c80010308)]),
  (53994919631626, [(21,0x41c00004680040190000260200094800204440021108002441010105008041200810308003202000c400201480500510020142040045020011100104248000c80400308)]),
  (29486581385611, [(16,0x168020019000026040011500004508001141000450200091200013100200c20100142100049000811400204480081110400320)]),
  (65026246674701, [(19,0x201a0040162000814200805040201120100442040110420041408010141003200004c40400144000a508000928200049000211200024440010c80002308)]),
  (38489505966606, [(9,0x11900040502002111004040c0040c4000814810004900801141100430)]),
  (62475311570448, [(11,0x40188020060208014804005008021220800428000252020012400104481001110002430)]),
  (49788037896978, [(9,0x10188000860200031100204280004c4004014400204900801120800424)]),
  (109040153330963, [(15,0x21c000086400021480001482100110840044108010a010014400805080021280800450004112020044420010c0020320)]),
  (63016835365396, [(15,0x2001c008006020201110010414000504410040c0040c400011482000510400124008044808011110004300040c80040308)]),
  (99162877669529, [(6,0x260201011100204280010c404001420400490)]),
  (57597929273498, [(13,0x2180808052020010a010041420010302003200100c40400308000451020012400404300400c80800308)]),
  (85234432156063, [(3,0x4010308001420040490)]),
  (73852392783264, [(3,0x418080021420800430)]),
  (67896504654113, [(3,0x211102001420008430)]),
  (59075296593059, [(6,0x10604100104408030808005100021110800430)]),
  (27767769471908, [(3,0x30500081420200430)]),
  (77119377693479, [(5,0x811100204420010c200009420100320)]),
  (98420561494313, [(3,0x211080803082000510)]),
  (31191338979379, [(3,0x944000414202004a0)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 33 [(16,10,0xc0500c0300c030140300c0300c030d8610d28b),(16,6,0xd830c31430c50c30c3243145),(16,5,0x18ca51ac6318cbd18ca3),(16,6,0xc31c3d830c31430c50c30c5),(16,4,0x333393773b333373),(16,6,0x1c5153145145d830c34c30c7),(16,4,0x5555077995555575),(16,6,0x145245245145145145d851c9),(16,10,0x83c0502409014050140503c0b034090340501405),(16,6,0xc51431430c314d0c30c50f6),(16,6,0xc70f60c30c50c31430c50c3),(16,4,0x37933773b3337333),(16,10,0x340d0240901c0d0da9b00c0300c1300c0301c03),(16,4,0x77f77977779d9777),(16,6,0xc30c50c30c3143d8f1c94c7),(16,4,0x3353353339335533),(16,10,0x1405014050db61cbfdff1fa9effa1bfeffbfc03),(16,4,0x75d75555575755d5),(16,6,0x1453c5145145d87345145847),(16,4,0x55f7799755555757),(16,12,0x300300500300300300300303606103459bd4f007009005),(16,4,0x53353333d35533f3),(16,6,0xc36c30c315d0c3143d830c3),(16,10,0x96c0300c030140300c0500c0300c0500c0301405),(16,6,0x1451451d31471454c5145176),(16,6,0x14517614734514515d1c7451),(16,5,0x8b62d294a57bcbb294a5),(16,10,0x340300c03014030da130140f03405014050140f),(16,5,0x1946328c632946398c65),(16,6,0x4c30c70c30c31c3d830c3143),(16,5,0x18e6319c633b46339c63),(16,10,0x14050b40f06c050140f014050140501436a6c03),(16,6,0x37614f3c514514f3c54d3145),(16,5,0x99ce73b5e739ced6f5e7),(16,12,0x3073bfc3f2ff2ff2ff00f00700d01300700700700f007007),(16,12,0x2d00500700500500d00500500500500503636132f31fc3f),(16,6,0x1cd1451611c714d1c5145147),(16,11,0xa00c0180f00600c0280500600c0180300a00c1b55b),(16,11,0x58186cd80300600c0180500600c0180301a00c01805),(16,10,0x4050040100c030040d0040100c030da133bcef),(16,8,0xf7030303010101050301050301010101),(16,8,0x707070d0d09070707070d0df8090d36),(16,12,0xc3f2ff2ff2ff00f007009019007007007009007007007007),(16,12,0xb00303602659beafdaf36132f58b3df31f3c7c3f3073bf),(16,5,0x18ee3bec6b1ac631afa3),(16,6,0x145745145d830c35c30e90c3),(16,5,0x296ebb94a5294abe94ab),(16,10,0x2c050142b01405014050da9b84c0502c1b01405),(16,6,0x14514595b14514514514b9db),(16,12,0x503632f58b3df31f3c7c3f3073bfc3f2ff2ff00500b01b),(16,6,0x14514514b54514b145845145),(16,6,0x8430c50f62d514515d2e1545),(16,4,0x353353553b353355),(16,11,0x204c0080300200c1b21305966c0180300600c02803),(16,5,0xc46118c210843108463),(16,10,0x24090040103c0b0240102c3696c0300c0300401),(16,4,0x91119919911111b1),(16,6,0x1c94c91c71c73cf2474f62c9),(16,10,0xbfe5b03c070241301c0701c0901c0901c0701c07),(16,12,0x2859beb3db336132f58b3df31f3c7c3f3073bfc3f2ff2ff),(16,10,0x1405014050640501417014130141d014050da13),(16,6,0x4bd8544d1451455d1445145),(16,5,0x49c210842b084e10cc29),(16,10,0x4c090240703436a6c0b01c09004010040702401),(16,4,0x7979777779d97777),(16,6,0x1470417411411766c72531c7),(16,5,0x484212dc292842108421),(16,12,0x50363ef36158b3df31f3c7c3f3073bfc3f2ff2ff01d007),(16,5,0x294a5295252a4a5994a5),(16,11,0x202c1b21304d66c0480900a0140280901602404805),(16,4,0xd911111b11911119),(16,10,0x14010140101436a6c0b02409004010040d02401),(16,4,0x5919511111519911),(16,6,0x149041041141176149241041),(16,5,0x484212a4352842108421),(16,12,0x50363ef32f58b3df31f3c7c3f3073bfc3f2ff2ff00f009),(16,4,0x5555559559555555),(16,11,0xa0d94d82242766c0480900a0140280901602406805),(16,6,0x1410410411414df0531418c1),(16,6,0x410c10f615144104115f151),(16,5,0x28ca3184210842118c3d),(16,12,0x4693df31f3c7c3f3073bf2ff2ff2ff003003003001001001),(16,10,0x4010140100405084010340100421004050db2f),(16,6,0x145d9134104584114d141045),(16,5,0x294a5294b529725994b5),(16,11,0x120040583653608acd8130220140280503204408811),(16,6,0xc492410410412c12410532c1),(16,6,0x1cd3492473762c9241041249),(16,4,0x777977777779d977),(16,12,0x36132f58b3df31f3c7c3f307c3f2ff2ff2ff01b007009013),(16,12,0x3f73614693df31f3c73a93bfc3f2ff2ff2ff01c29b59b55b),(16,6,0x1451457c924514f145145176),(16,12,0x2ff2ff01cd4f00900900500500500900f009009005005005),(16,12,0xd00d02902100700d03632f4693df31f3c73073bfc3f2ff),(16,6,0x8471c71c71c71cd36f1c71c7),(16,10,0x1c0701c0703c0f0240901c130d807037f801c07),(16,5,0x4cce949d2739ce73a669),(16,12,0x55b36132f58b3df31fc3f3073bfc3f2ff2ff2ff01cd4f007),(16,6,0x1450c31430c51430c30c50f6),(16,12,0xc3f2ff2ff2ff003003003003005003003009003003005005),(13,12,0x59b00000000036132f58b3df31f3c7c3f3073bf)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 322, 530, 704] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 322, 530, 704] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_322_530_704
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_322_530_772

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  (37989842789504, [(18,0x2007000801a0020064008018201005201001402080488020120800444401011080204301001090010412004104400440500405200401140010448)]),
  (32599777576195, [(20,0xf000003a00000e200003840400608002181001050100414021004a0040122002048210011200044240009050400409000501400094820004502001122000430)]),
  (81749471302532, [(23,0x81a0000461000818201006040011500800502200140480050080092800044881001208080448010111000242804010900014208801048000c11020102400129000205200081280100448)]),
  (39980538832389, [(11,0x5900002602020150002052000810c0800428100103001014800804500021120400430)]),
  (83773356223878, [(26,0xe80004190002060804018101006020021410800502002140400850080412400204882001208400444000510820043000810a0400424004108240041408010482004110200c4000414804004505001122000430)]),
  (30942295269639, [(22,0x87001001a0008060804015001005020401404100500802128001049010012200804480081108001424004104800840900030140803100080a4004012800804504001120002430)]),
  (33197071893768, [(8,0x26400801440020504004105004040c0008a400041280800448)]),
  (58529996091529, [(4,0x252020010140803100004430)]),
  (12101226998286, [(14,0x4640004188000461000118100404820021110010420800904404040c0100c4004029000204a00801141000430)]),
  (97659683757584, [(6,0x100620080180810029000024a00801140010448)]),
  (23846332211353, [(3,0x8010c00011281000448)]),
  (111620563706271, [(4,0x4004300020a400041280200450)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 32 [(16,12,0x30748b3bfc3f2ff0f72ff0f70f70f71691690ef0ef032061),(16,12,0x300303625b02a0f78290f70f70f78290f70f70f73c7829),(16,4,0x7333933399773939),(16,12,0x3bfc3f2ff2ff16928b169003003007003003003003009007),(16,12,0x900900900900b00f03632fd3f4253df31f3c7c3f30748b),(16,4,0x9bfb99b999b99999),(16,12,0x500d00500b03616916902a25be07d4f009009011009009),(16,5,0x995a529565294aba94ad),(16,9,0x81406010380c0236b482c0a0d098140a05),(16,4,0x3139193139111115),(16,12,0xd3f4253df31f3c7c3f30748b3bfc3f2ff2ff001001001003),(16,12,0xb01700b01100b01101100b00b036169028e07d4f3ef361),(16,5,0x8c62b8cd6b5ad6b5c571),(16,9,0x80402010380412010081c06011b5a4160b),(16,10,0xbfc010040100c030040301c01024030040302401),(16,12,0x169e07d4f3ef32fd3f4253df31f3c7c3f30748b3bfc3f2ff),(16,12,0xb0363df31f3c7c3f30748bc3f2ff2ff2ff169169024169),(16,5,0x294a5294abb94ad295a5),(16,12,0x28b59b55b36132fd3f00b01101100500501300500d00d005),(16,12,0x32fd3f54b3df31fc3f30748b3bfc3f2ff2ff2ff020169169),(16,12,0x32f00a3df31f3c7c3f30748b3bfc3f2ff2ff2ffd4f55b361),(11,12,0xe07d4f00000036132fd3f54bd4f3ef361)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 322, 530, 772] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 322, 530, 772] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_322_530_772
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_322_530_776

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  (76580242687235, [(28,0xf000013880000e10100182000860408094400105020041404010500801128030048810011200014410011090002414000904840040900050140023400200c20010290000252004014100024c0800114080044880010c0408424)]),
  (46565155312644, [(30,0x20620001184002060804018100045400003440080508200140880050120014020024a00011220080448010111004044100090a010042400090822004120008d001003100028c20001290002052000494404004c000812802004900011110020424),(2,0x206800081900)]),
  (3594246989317, [(29,0x9a000016400009880002602008148020050802014100084900041220010481100111002043000810a0400414001104880040c08010140303400040c20100290004052010014410405040021300040450002112108044410010c08c0424)]),
  (83790619979142, [(27,0x3a0001064000818201006040021420008504002140400a50080412400204880101204400444000510408043000810a040042400090824004140081030000b400200c40002148080051000414100084c01041141008448)]),
  (28880713056519, [(24,0x87001001a0080064002018208006020401500100502040140410050090012800104900201220400c810003104001424002104808040c0021024000a90000252000413000024a00201141000448)]),
  (32141717015561, [(27,0x3900001610010182004060400094802005020041240410481040112040044108010c0100428008108208041204010248004050800d000013081000a40080148004051001014108004c008012400204500201120010424)]),
  (85891477478282, [(16,0x107000009808080502000928020044801010c004041208010240204052000c40040144000850400813008004482001110010424)]),
  (3460037970189, [(24,0x4007001001a000016200011840080602008148002050802014100024a00009240002488020112000142082010442004050004c40010148100051000414100024a080012402004500021120002444)]),
  (47321300601358, [(26,0x464000118400046040005404000ca00801220000c8120011200084440101104008424004108200241101010302004090200d000103100100a40008148100051004014120004c0008128004045004010c0400424)]),
  (106455776779792, [(27,0x21a00100620080180840054008014808005080005408400501100140208048120010a0100420810105008041108010240404050004d000403100400a40000948008050400113000024a0200124001044800090c0004424)]),
  (24241235020049, [(12,0x100608010150004050200052801004480009090008420840102410034000105108001111000430)]),
  (1295101736980, [(5,0x2001c0020029010005100201300002430)]),
  (76440889825814, [(5,0x8182000449000810480803100008430)]),
  (101293796364440, [(16,0x100610000910410043004010501004110040c400803082000a40800144200050420013008004a002011400404480101110004430)]),
  (64150305853593, [(17,0x41c000406041001204200430010105002040c0800d000043100080a40800148000851080014100044a010012400204480041110020424)]),
  (94573366149274, [(4,0x860204010504003080800490)]),
  (76440486584735, [(6,0x200510040141000829000205040041280040490)]),
  (63403158769056, [(3,0x30242001240100444)]),
  (85454046268579, [(4,0x40041100110300803080100490)]),
  (42072577547047, [(3,0x811100201280004448)]),
  (3180797824427, [(5,0x401110000b0800045040801240800448)]),
  (99654448854332, [(5,0x3c0080060400034020041110100430)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 30 [(16,10,0xc0302c0300c1300c130740b0da0f3bcef0b061),(16,5,0x18c6318e6318c6358d63),(16,6,0x1411410c10c10c1051141d9d),(16,10,0xbfeff3dc0d00c030040300401014030140100401),(16,12,0x5001036d4fdaf36132fd3fdaf3df3c73a948b3bf3a12ff),(16,5,0x8425094230946118431),(16,6,0x545155176983041041145045),(16,6,0xac554556b5451455456c5155),(16,6,0x451414c14c1076ac51456d5),(16,5,0x28421082650842509425),(16,10,0x140101401014010440100411004010da0f00405),(16,6,0xd97145051041153041041141),(16,5,0x84a1284a5286610cc21),(16,11,0x916efdd0aff5fe004028050020040080100a01400801),(16,12,0x1b01301101101b01901101101303632fd3f4253df3c73a9),(16,5,0x9e6339ce719c7318c631),(16,12,0x1005001005005001011001001011001001036d4f013011),(16,6,0xa85041041145041041045045),(16,10,0x3c030740300c030740300c1d00c1d08c0f0da0f),(16,10,0x143696c0f00c0300c0300c0303c0303c0300c03),(16,5,0x18c651946328c6328cb5),(16,10,0xeffa1bfeffbfe5b0340300c0300c0300c0501403),(16,12,0x5003005015005036d4fdb336132fd3fdb33df3c73a948b),(16,3,0xaeb6ebadbadb),(16,10,0x2c0b04c0f0740b02c3683c2800c0300c0300c05),(16,6,0x2cb2c04cf4d33cb3cb2e92cb),(16,6,0x3e725b24f4cf2493f63cf2cf),(16,5,0x4a52f7a7a04bd294a529),(16,6,0x4504504514504704f141076),(16,6,0x14b176045141041040145141),(16,4,0x5577d555b755775f),(16,6,0x4704f1410763451452c71c0),(16,3,0x248b4934da6d),(16,12,0x3ef361d3f4253df3c73a948b3bf3a12ff2ff009005005001),(16,12,0x1005001005001005005001007001013005001001036d4f),(16,10,0xda0f09005004010040100005014050040100405),(16,5,0x4a5294be29da5e98a52f),(16,6,0x445041d892493cf251249249),(16,3,0xb69269a7da79),(16,6,0x1c11c1447041d81145041041),(16,4,0x11119b1111717717),(16,12,0xd4f3ef32fd3f4253df3c73a948b3bf3a12ff2ff009007007),(16,6,0x141141141145047051141076),(16,10,0x2c360820f01401004010040502c050040100401),(16,6,0x2d33cb3cb2e92cb2d32cf74b),(16,6,0xcf7533f63cf2cf2cb2cf84f),(16,5,0x1bc6318c6f1cc63e8c73),(16,11,0x160d9efbc775322ddfaff5febfc0780300600c01803),(16,5,0x18c6358c6358c731cfab),(16,11,0x4a02c0583665f1840e80300600c0181300600c09803),(16,6,0xc30c32c32c30c32c30df0e5),(16,6,0xdd0cf7533f60c30c30df0c3),(16,5,0xebc6f18c6378e6318fa3),(16,6,0xc32c30d30d374b2f60c30c3),(16,5,0x18c631cc7318c6358d63),(16,10,0xc1100c0306c0300c1b00c0f0441103c36a6c20),(16,10,0xbfeff0740300c0300c0300c0f00c0300c0300c0f),(16,11,0x3600c01813006044048090260d9efbc775322dd0aff),(16,6,0xc30c90c38430c30c32430c3),(16,12,0x500301100500b00503629b02259b55b36132fd3f009003),(16,3,0x6eb6dbaeb6fb),(16,6,0xc3243143445245d8d0c30c3),(16,3,0x6db6ed6dbaeb),(16,10,0x40104405004010dbdff1fa9effa1bfeffbfc09),(16,3,0xadd24934b2cb),(16,12,0x300100101b00500100103636132fd3f009003001001001),(16,3,0x35d249a69659),(16,11,0x6cf7de3ba9916efdd0aff5febfc1059b00600c00803),(16,5,0x8425094a50ac2189421),(16,12,0x103636132fd3f001005001001001005005001005005001),(16,6,0x41141141a451412c105b141),(16,6,0x34f1cd376145041045141141),(16,4,0xf77d7d777d7d7777),(16,12,0x3df3c748b3bf3a12ff2ff2ff01cd4f00700701300700700d),(16,6,0xc31430c50c30c50d114b176),(16,11,0x6cfdd97c6102e00c018030060140280300600c01803),(16,4,0x373733d33373f7dd),(16,12,0x2ff2ff2ff01cd4f00300300300300700d00f003003003003),(16,12,0x3bf3a12ff2ff2ffd4f55b36132fd3f54b3df3a948b3bf3a1),(16,12,0xd4f00000036132fd3f54bd4f3ef36132f00a3df3c73a948b),(1,0,0x0)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 322, 530, 776] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 322, 530, 776] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_322_530_776
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_322_530_800

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  (11651395239298, [(25,0x401c0008068020019000046082001808120540040148010050402014040024820021204020444000910802044108010c040042808010500804120101044000c0c00030141022a000404c00301280040448)]),
  (94160749171971, [(26,0xf000011880000e101001820008e040041500010520080944001050100414020044a00081208800442200510400442410010240014050008d004003202080a80001142040050480012420024502001122000430)]),
  (19386604884996, [(25,0x81a000406400011840020608040181000454000034408805082001408800501200140240049010012080404440041104100424000d0822004120004a80010944020050850013000204a04009208020430)]),
  (101382805859718, [(30,0x106400081820100604040180800850800214100085010009402010490000510800144102010c00204281001090002420900105004041100810300404090002d000403200080a80200144000850800414101004c004012801004821041141400448),(1,0x403a00)]),
  (10601388876039, [(22,0x87001001a00080608040150010050200092800104901001204002428004104800840900030140083200800a80002142001050400413001004a000112080804504001120002430)]),
  (76122182126601, [(24,0xe4000058400025200a01408010490004120480044408010c0100428008108208041220010308004052800d008003200004a800101440010504200130020049010012080204500201120020430)]),
  (50707239607178, [(7,0x41c000024a0008111004014401005080081300400450)]),
  (9115099443852, [(19,0x21a000026400201240080481100111000244200030c001042800810820204110004c800042a0004050842014104004a000112400044820101140008430)]),
  (12253979315213, [(17,0x1001c00002680000588000461000814200804a0000920408041202005100009420010504800928200049040012082004500021120200430)]),
  (29762127276558, [(7,0x1012084004110200d0000812802004500009120100430)]),
  (62475311668752, [(15,0x21a00100620080180880050801010500804110004d000403200002a80800142008050400113008004900041120002430)]),
  (91311442224273, [(7,0x801808010442008104400414404004c02001209000430)]),
  (27660396018196, [(8,0x2006200401030010405200051020014200804c00081281000490)]),
  (57050826282135, [(6,0x8414200102408014400044a00009209000430)]),
  (3409424630057, [(3,0x412088001440002448)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 30 [(16,10,0x2c0300c0b0240302c1504c0300c3696c283dc61),(16,5,0x1a56318c7518c631a469),(16,6,0x24514914f14b2456c53c92f6),(16,6,0x5492f6245151145157145145),(16,5,0x294a5494a92dca9296a5),(16,6,0xcb5493c30f6245155145155),(16,5,0x18c7518d231a46958d69),(16,6,0x1433c90c55453c30f60c92c3),(16,5,0x194a318c7518c6319469),(16,12,0x501500500f00300303642531fc3f30748b3bfc3f2ff2ff),(16,5,0xa8c6328c651a4a31ad23),(16,11,0x1200c0581501203c0180306d56d9780300a00c01803),(16,5,0x48ea31a4631a46958c6b),(16,6,0x2c30cb2c32d52d30c3d892c3),(16,10,0x96c1500c0300c030540300c0b00c0300c0b00c0b),(16,10,0xc0b02c0300c0b02c0b0541502c0300c3684c26),(16,6,0x760d12c30c30d50d10c30cb),(16,4,0x1797111111771119),(16,6,0x1c71c30f60410514411c1041),(16,4,0x3737733739b37737),(16,6,0x1c71c71c71c72f60c71c30c3),(16,5,0x3c56739d6739e27eace7),(16,12,0x100100300103642531fc3f30748b3bfc3f2ff2ff011007),(16,3,0x3c97c92492f9),(16,10,0x1c0701c0700c030dbefd8401004030040300401),(16,4,0x7377333739b33773),(16,6,0xc71c31c71c70c3d871c31c3),(16,4,0x3333737733373bb3),(16,10,0x8500902c0701c0701c070240701c070243609007),(16,6,0x2762471d12c71c7247247247),(16,5,0x39d279a5e739ce749ce9),(16,6,0x2471c30f62471d14471c7249),(16,4,0x3737933739b37737),(16,6,0x1c70c72471c30f60c71c30c3),(16,4,0x73333737333739d3),(16,12,0x700700300303642531fc3f30748b3bfc3f2ff2ff003007),(16,4,0x37933739b3379379),(16,10,0x1c0901c0700c030dbefcbc0301c0300c0301c03),(16,4,0x7379333739b33773),(16,6,0xc71c31cb1c70c3d871c31c3),(16,4,0x3333737b33373bb3),(16,11,0x8c352d8fba960f22ddfba15febfd7fa0f41e83c13007),(16,11,0x1602c0581501603c058030060d81050fab6fddb0b2f),(16,5,0x58c631d47158c6b1ad63),(16,6,0xcf3c33cf3d544f6430f60cf),(16,10,0xbfeff00c0f03c0300c0300c1500c1100c0300c0f),(16,12,0x1500b00300303655b3f732f46154b31fc3f30748b3bf2ff),(16,5,0xaac631ac6b58c6b5aeab),(16,10,0x1c0501c07024090da9b0881500c0300c0305403),(16,4,0x5575755955955755),(16,6,0x1471451c51c76d9d89145445),(16,5,0x29625294e5294b129627),(16,12,0x100100100900103654b31fc3f30748bc3f2ff2ff2ff011),(16,3,0x34d369249369),(16,11,0xe01c0483653608acdd5b6c2cbc0080100a00402801),(16,5,0x29ca5494a9294e529cb5),(16,6,0x1471571c72f6245155145147),(16,4,0x55575555d55b7575),(16,12,0x700103654b31fc3f3073bfc3f2ff2ff2ff00d005005019),(16,3,0xa6d24926d249),(16,11,0x5febfc1059b7eed85978010020140080500200402801),(16,12,0x2ff01cd4f55b3f736132fd3f54b31fc3f30748b3bfc3f2ff),(16,12,0x2ff2ff01cd4f55b3f7361d3f54b31f3a948b3bfc3f2ff2ff),(16,12,0xc3f2ff2ff2ffd4f55b3f732f46154b31f30748b3bfc3f2ff),(16,12,0x55b3f736132f46155b3f736132f00a54b31fc3f30748b3bf),(2,0,0x0)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 322, 530, 800] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 322, 530, 800] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_322_530_800
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_322_530_1060

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  (20391214163072, [(17,0x801a0020062010018402006080801808400500820122008048210012040044441001108020430004104801041100110140803400004490)]),
  (48778046581510, [(9,0x401810010490008112000144102010a00024209001030000b400080490)]),
  (33205661827336, [(5,0x801440000ca000410500083400200490)]),
  (32141717015561, [(3,0x33002003400200490)]),
  (64122858770575, [(3,0x54080043400002490)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 26 [(64,12,0x3001005009001007005003001001001003001001003001003003005001001003001036daf32f469461daf3df31f3c7c3f30748b3bf2ff2ff2ff0f70220f70f70f70f72132130f70f70f72f1c3f21348b3bf3a12ff0f72ff0f70f70280ef0ef),(34,12,0xf70000f70f70f74690f70f70f70084610f70f70f70080f70f70f73c7c3f30748b3bfc3f2ff0f72ff0f70f70f7001001001001)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 322, 530, 1060] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 322, 530, 1060] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_322_530_1060
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_322_530_1072

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  (49584471293314, [(27,0x401c0008068020019008006100011820800602008150008050100213000084880021204020444020110802044108010c04004280201090080420880104804041100030142003400200b000102a002005048001300020448)]),
  (46358999372804, [(27,0x81a0004064000118400206080401810004540200140880050120014024004c010012400044881001208080448010111004044100090a0100424000d0822004120420c400012a0022050800814104204c00081120020444)]),
  (82757607794181, [(25,0x9a00002620000980802052008014020104c000212400104880041208000c811001110000c4100810c002042810010500044120801024000c050042d000012a0004050801014100084c00021121080444)]),
  (48606231115142, [(27,0x3a0001064000818201006040401808800502002140400a50080412400204882001208400444000510800144102010c002042810010900024208801050000b400100c800803100080a8040014200105040021120400444)]),
  (1942676087047, [(16,0x8700040150010050080213004004a0100120401041400210240083200020c400102c00800a8000214200105040041301000448)]),
  (14549530981385, [(16,0x16100009480000cc0004120410044808010c000141204010244004050800d008003200020c400012a000105040081120020444)]),
  (24524984781706, [(24,0x110700008181000260202014080024a001012400044820003204020444002110800244101010c000142810010820404140101048000c0900810140803202000c400102c001005080009120800444)]),
  (64877785131534, [(4,0x24110040c400012a00020508)]),
  (902660513296, [(8,0x10062008014800804110100c800403100002b000201410010448)]),
  (41833427360913, [(7,0x10150040050080052804003400010c800402c00008444)]),
  (98098128239124, [(11,0x2001c0020062010012800014110004d000103100200a8020014200804c00201120200444)]),
  (100825049212055, [(9,0x41880002610000982000148800091200044240020b000801120200444)]),
  (41438521405593, [(5,0x414800043100400b000021420010444)]),
  (89800159466912, [(3,0x95000402c00002444)]),
  (30044443696064, [(3,0x811200401421000444)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 23 [(16,10,0xc050740300c0500c0300c0500c050143684c24),(16,10,0xbfeff0340300c0500c0300c050140300c0d00c03),(16,12,0x30030050030050050364253df31f3c7c3f30748b3bfc3f),(16,3,0xaeb6db75beeb),(16,6,0x34d34d5cd34d34dd950c30c3),(16,5,0xbdeed6ef2d9b5b76b6ed),(16,10,0x2c0b01c0701c0701c0701c0702c0b02c36cbc0d),(16,6,0x1761c72c71c74c71cb3471c7),(16,5,0x994a52aca7294a7394a5),(16,10,0x4050043684c200140502c0701c050140701405),(16,4,0x55195151b1711115),(16,12,0x31f3c7c3f30748b3bfc3f2ff001001001005001001007001),(16,11,0x200c0080100200400801002014008050020da12bdf),(16,6,0x760410410c1045043043043),(16,5,0x4b42d0dc2d084210a429),(16,6,0x1c74492f6051041341051049),(16,4,0x977997779b777777),(16,6,0x410410450450761c72c71c7),(16,5,0x84e1284a1a94250ac21),(16,11,0x84af7d8fbc7752c1e45bbf742bfd7fa0f41e09000805),(16,11,0x600c018050060540280506ca6c1050fab6cbe34c61),(16,5,0xa8c6328c6348c6328c63),(16,12,0x50010364253df31f3c7c3f3073bfc3f2ff2ff009003003),(16,3,0x659659249349),(16,12,0xc3f2ff2ff02059b32f58b001001003001003001001003001),(16,12,0x301100900b03632fe17d3f4253df31f3c7c3f30748b3bf),(16,4,0x33393339337b3337),(16,12,0x3c73a948b3bfc3f2ff2ff01cd4f00300301100300700700b),(16,12,0x300d00300300300700300f00900d036469d3f4253df31f),(16,5,0x1d4633e4631a4631a463),(16,12,0x3632f0064253df31f3c7c3f30748b3bfc3f2ff2ffd4f003),(16,4,0x3393373b33373f9b),(16,11,0x8d356d978068c200c0180300e00c0580300600c01803),(4,10,0x32f)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 322, 530, 1072] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 322, 530, 1072] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_322_530_1072
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_322_530_1092

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  (83962418670342, [(16,0x100604040180800850800094020104900081220020448000510800144102010c0002420a00104840040c1001014000b400080490)]),
  (71709849172116, [(17,0x2001c00200620000384000860200214080804c0100122000148210012040804440801082010414040103001040500a0d002001421000490)]),
  (41335439564953, [(11,0x990004060400814200014a0002112040044108010c08004280081024c001420400490)]),
  (23880724188323, [(6,0x4068020014020104a00800d000201420100490)]),
  (33276485589799, [(7,0x10124080042800410484004090002d000009420080490)]),
  (72107144884279, [(4,0x2006080040d000009420020490)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 25 [(24,10,0x14030140700c050240300c0301403014050140300c0900c0500c3609213),(24,12,0x1036db332f469461db33df31f3c7c3f30748b3bf2ff2ff2ff25b00300700500300300b),(24,4,0x3b1113137113313111913119),(24,12,0x2ff2ff2ff020d4f3f7361469d3fdb33df31f3c73a948b3bfc3f2ff2ff2ff02025b007003),(24,12,0x31f3c7c3f30748b3bfc3f2ff2ff2ff25bd4f3f732f469461db33df31f3c730748b3bfc3f),(17,12,0xdb336132f4693f736132f008461db336132f008db33df)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 322, 530, 1092] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 322, 530, 1092] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_322_530_1092
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_322_530_1096

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  (64156958102404, [(25,0x81c0002068000118400806080401810004540200140480050081013000044881001208080448010111001044100090a0100424000d08210041404010300804090004a8000814800025100081280200490)]),
  (21185091020293, [(8,0x205200201410008490000320420041108010140012a00040520)]),
  (22205086969222, [(27,0x401c00000e8000419001006100081820100604040180800850400214020104900081220400444000510800144102010c00204281001090002420900105004041100810300404090100c800082c00080a8040014805004a0)]),
  (89903472025863, [(25,0x21c004006800201820100540020142010050100213004004a0004124008048810012084004810801120008430002108208040c0021024000c050020c800102c00800a8040014800105044001281000490)]),
  (94791197884680, [(21,0x2018400406080081480000ca010012082004810101120200444000910810044100030a001041401010300404090020d00100ac0200052040014410005040041280200490)]),
  (58529996082185, [(10,0xe400101810000cc0004124020043000810828004050800d000041410200490)]),
  (12253845119117, [(7,0x100188008060200092400804110010b0040014400024a0)]),
  (44895309961742, [(6,0x464000118800102c0002052002014400204a0)]),
  (27290939579920, [(14,0x86800401880020602200142040050110014020804110101014001340000252000214400805040009280800490)]),
  (54117663128084, [(3,0x10012200013401000490)]),
  (102908090720409, [(9,0x990000149001011102004300020c8080014800085100011280400490)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 23 [(24,10,0x2c1101c1101c0901c0701c0701c0902407024070241101c0701c3608213),(24,6,0x495410490490550410510414761c72d1247),(24,12,0x363ef4694614253df31f3c7c3f30748b3bf2ff2ff001001015011001001001011001001),(24,5,0x4ae318c5695cd294a5295a5698a52b),(24,10,0x4010240d004010240102401054010040103401004110da9b0801104409),(24,12,0x50010010070364253df31f3c7c3f30748bc3f2ff2ff00100100f00d00100100100d001),(24,6,0xd81141041141141041141047041141141041),(24,4,0x555757595577755555555557),(24,12,0x2ff01cd4f3ef361e17d3f4253df31f3c7c3f30748b3bfc3f2ff2ff02059b36100500d005),(24,12,0x4253df31fc3f30748b3bfc3f2ff2ff01cd4f3ef4694614253df31f3c730748b3bfc3f2ff),(24,6,0x450c30410430410c11411410410430410f6),(24,6,0x1c51c51471c91451451451451451f6045041),(24,10,0x1c070540501405014050140501405014070db610140f014050140502405),(24,12,0x4253df31f3c7c3f30748b3bfc3f2ff2ff005005005005005005005007005007007005005),(12,11,0x1f7b618d2fbdb08068c2fbdb0806)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 322, 530, 1096] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 322, 530, 1096] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_322_530_1096
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_322_530_1104

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  (55270614019589, [(19,0x9880002610000980800450204014020104c000412400104880011208000c811001110000c4120010a000441210010302004050080b000012a00050520)]),
  (31014045068678, [(26,0x1007000003a00010640040184002060804018101006022001408008501002940201049000812208004821001110001442000510408043000810a0400424000908202040c0100c808202a0000852040014204004a0)]),
  (54719100035335, [(21,0x21c00080608040150010050100213004004a01001240080488100120420044200090c00014240021082010412020103000840900030140102c00800a8000214201004a0)]),
  (85891477478282, [(13,0x818100084c00009280000c810021108040430100108204041208010240204050200c800102c00100520)]),
  (12253979328653, [(15,0x1001c0040062002018400205200081408080500820112020044404011040104110010b000802a0020052000094220024a0)]),
  (73673878153742, [(11,0x11810001501010120800842400090442004092000c800102c00004a8000814800204a0)]),
  (76775371679248, [(3,0x801808000ac000024a0)]),
  (20445255606425, [(3,0x98201002c02000520)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 22 [(48,12,0x30050090030050050364253df31f3c7c3f30748bc3f2ff2ff00500300300900300300300300300300500500300300300500900900300300300300500900300500503629b020213),(48,6,0x24914b3452452451452c5249149145145245145d850c30c30c50c30c50c30c52430c30c3),(48,12,0x10364253df31fc3f30748b3bfc3f2ff2ff01cd4f3ef469d3f4253df31f3c73a948b3bfc3f2ff2ff01cd4f3ef32fe17d3f4253df31f3c7c3f30748b3bfc3f2ff2ff02059b32f005),(48,6,0x2412c11c10410411c11c12c70490470760c30430c12410c10410410410c10c10c304904b),(48,12,0x32f0064253df31f3c7c3f30748b3bfc3f2ff2ff00300300300300300300300300300700700300300300700300300300300300300300700b00300700703632f00900100100f007001),(10,11,0x7decbe34bef65e01a30bef)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 322, 530, 1104] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 322, 530, 1104] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_322_530_1104
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_322_530_1154

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 23 [(27,12,0x2132130002132132132132133ef2132130083df2133c7c3f21348b3bf3a12ff2ff2ff21320f20f20f)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 322, 530, 1154] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 322, 530, 1154] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_322_530_1154
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_322_530_1168

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  (11589249088640, [(26,0x2006201001840400608100181000850810014020804c000812800804880201208400481001111040044210010c04004280081082400414004104801041100210300044050020c400803080100a400101420040504)]),
  (92567385648518, [(11,0x3a000106400401808008508002140401049008010482004110200c404001420010504)]),
  (76122182126601, [(11,0x3900200502004124010044802010481004090020c400013081000a404001420010504)]),
  (9149191262860, [(9,0x81a0020050100091040204110200c400023080008a400101421080504)]),
  (88863590735376, [(4,0x2006020200c201002900080504)]),
  (98098128239124, [(4,0x80070020018082002900800508)]),
  (98804717072918, [(3,0x101c000022900040504)]),
  (50052207518111, [(4,0x2005100020a408001420020504)]),
  (91998645892512, [(4,0x2051000032200803080100504)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 20 [(16,12,0x70010050010363df31f3c7c3f30748b3bf2ff2ff2ff020),(16,3,0x349249a49249),(16,11,0x201c008050020d997c698c2034028010020040480f),(16,5,0x89421096210942108421),(16,6,0x410410430450761c5041049),(16,3,0x24b7492c9349),(16,11,0x2014008367bec7de3ba9916efd7faff5fe07001803),(16,3,0xe4924d3c9269),(16,11,0x20040280106cfde34c610160140080100202c07801),(16,3,0x649649a7924b),(16,12,0x31fc3f30748b3bf2ff2ff2ff01c003003001001001003003),(16,12,0x3df31f3c7c3f30748b3bf2ff2ff2ff55b32f46946154b3df),(10,11,0xcbe34c61a96fbd97806)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 322, 530, 1168] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 322, 530, 1168] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_322_530_1168
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_322_530_1184

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  (90753516027008, [(14,0x20060210014020804c00201220080482100120400444400810c0400424004104400840c00110140402900040508)]),
  (37769064911876, [(18,0x4064000818201006040003440800502200140480050090012800044881001208040448004110410042400050822004120004a400049440200508)]),
  (79483501265548, [(10,0x804810009108000c30008105002041110010300204050008a400011440004508)]),
  (38524804925966, [(4,0x1062008010240402900002508)]),
  (41837722322065, [(3,0x801c000042900010510)]),
  (36536239437844, [(7,0x2001c0000860202013000024090800a408001440002508)]),
  (68206503214490, [(5,0x38800805040100a404001440010508)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 20 [(16,12,0x10010070010363df31f3c73a948bc3f2ff2ff2ff01c29b),(16,4,0xd311311131311353),(16,12,0xc3f2ff2ff2ff01c55b361469d3f00b003007003003001003),(16,11,0x60140180300a00c028050160141b3df63ef1d83c8b),(16,4,0x3d33b3333b333535),(16,12,0x63df31f3c7c3f30748bc3f2ff2ff2ff55b32f469461009),(16,11,0xb3756db0b2fab6d85978068c356db0b2f01152db0b2f)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 322, 530, 1184] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 322, 530, 1184] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_322_530_1184
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_322_530_1216

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  (64434526174336, [(22,0x2006201001840400608002142000450410014020804c00081280080488020120840048110011084004240083082010412000504400840c0011014000aa00002a400021480040508)]),
  (46835766934914, [(22,0x9007002001900800620001182080060202014040084c000212040204440081104400428000309020041402010480404110201030000c050400a8000129000205204001442000508)]),
  (81749530022916, [(15,0x101900100604020142080050220014024004a0001122040048202011200014208004a8000129000205200009440200508)]),
  (74877529039111, [(6,0x8044808011080084090080a400401440008508)]),
  (65646782057481, [(3,0x1018084002901000508)]),
  (108858250144270, [(3,0x8010240012a00020520)]),
  (9705195939344, [(3,0x21240000aa00002520)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 21 [(16,12,0x10010070010363df31f3c73a93bfc3f2ff2ff2ff01c29b),(16,3,0x2c9249edb25b),(16,12,0xc3f2ff2ff2ff01c3f7361469d3f003005001001005009001),(16,10,0xc0300c0500c0300c0301c030dbdfc7fc7c1fbf),(16,3,0x6dd76baedaef),(16,12,0x54b3df31fc3f3073bfc3f2ff2ff2ff01c3f732f469461003),(16,6,0x410430430c104304104b076),(16,11,0x5fed8597d8b00600c0080100a00c008050060040080d),(16,12,0x32f00854b3ef36132f0083df31f3c7c3f3073bfc3f2ff2ff),(8,11,0xb36fddb0b2fb17185fbb61)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 322, 530, 1216] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 322, 530, 1216] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_322_530_1216
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_322_530_1284

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 19 [(23,12,0xd4f00000036132fe17d3fd4f3ef36132f0083df31f3c7c3f30748b3bfc3f2ff2ff2ff)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 322, 530, 1284] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 322, 530, 1284] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_322_530_1284
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_322_530_1288

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 17 [(20,12,0xd4f0003f7361469d3fd4f3ef3610063df31f3c73a948b3bfc3f2ff2ff2ff)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 322, 530, 1288] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 322, 530, 1288] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_322_530_1288
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_322_530_1296

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 17 [(20,12,0xd4f0003f732f469461d4f3ef32f0063df31f3c730748b3bfc3f2ff2ff2ff)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 322, 530, 1296] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 322, 530, 1296] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_322_530_1296
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_322_530_1312

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 17 [(24,12,0x55b36132f46955b36132f00855b36132f00654b3df31fc3f30748b3bfc3f2ff2ff2ff)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 322, 530, 1312] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 322, 530, 1312] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_322_530_1312
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_322_530_2624

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 5 [(5,11,0x54b000fbdb0b2f)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 322, 530, 2624] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 322, 530, 2624] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_322_530_2624
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_322_530_2688

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 5 [(5,11,0x461000fddb0b2f)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 322, 530, 2688] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 322, 530, 2688] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_322_530_2688
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_322_530_2816

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 5 [(5,11,0x469ab6fddb0b2f)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 322, 530, 2816] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 322, 530, 2816] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_322_530_2816
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_322_530_3104

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 322, 530, 3104] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 322, 530, 3104] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_322_530_3104
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_322_530_3136

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 322, 530, 3136] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 322, 530, 3136] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_322_530_3136
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_322_530_3200

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 322, 530, 3200] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 322, 530, 3200] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_322_530_3200
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_322_530_3328

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 322, 530, 3328] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 322, 530, 3328] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_322_530_3328
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_322_532_584

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  (23149342329345, [(30,0x800640080184000460801018100205200081440020502000940402050080213000014a000052200084480003108002441004108240041420010440044090008d000013200400b0008014804005048801302000490002120820044400210c0200320)]),
  (4552164760835, [(28,0xf0000138804006080023810002510004140801050100414021004c000112801004880401202200442200510400442400050444004090008d004003201000b00040948000450810014110004c080092410024828001140800320)]),
  (63915827584004, [(29,0x81a0004064000118400206080401810004540020142080050220014048005009001300004488100120208044800411040024240005082000c1104010300044048400c40014144020050810013000204a008012410004820011112000320)]),
  (109147363418245, [(30,0x8006080009808020520080142008050402014040104c000412200014480005110000c4120010a0020420900105020041120010308004090801012010b400040520800144004050841014100084c0010120804045040011104004301000c802042a0),(2,0x26800009880)]),
  (64532439740422, [(30,0x10508002141080050200214040804a0000322040044400051080014410a010c00204281001090010420880104404040910010120403200200c404002c00002520000944000250800414101004a02001240100482104114040044480010c00102a0),(5,0x4190002060804018101006020021440)]),
  (63515391721735, [(17,0x21c00400680200184010054004014020084c0100120220044402010300084090020c800102c0000252000214200024a00201140004444)]),
  (63983355528456, [(26,0x20700020184020051001014200205040081408000ca010012020404480801110000c28004105004040c01010240083400002b00440144120050804014100104a0080124010048209011100044308000c808042a0)]),
  (79420717009929, [(24,0xe40000584000252008014102005008081280010480840112020043004010a080042408010122003402000c808003100800b000101440050504200130020049010012080204500201110010320)]),
  (2317873126154, [(20,0x107000011a001006400101840002602002110804041408810300403402000c808003100080520140144008050800214100204c000812084004500200c804002a0)]),
  (91970724016397, [(19,0x1001a000016200201808020520000930080048082011201004420004c400042c0100051000294220004c0000928200049008011400024440010c800022a0)]),
  (88656909446542, [(21,0x4188000460400118080015402003300000c80880112080044201010300803400800c800103100240b0000214800025088001302008490800120820045040010c02002a0)]),
  (10801948316178, [(6,0x40620004130000231001005080009410020490)]),
  (57577351172630, [(14,0x407000801a00040508000340804050100814020284240800d00000b200200c4000813000084300080c800102a0)]),
  (12783111905432, [(6,0x806200401050010310200051000110c00402a0)]),
  (90867578886428, [(7,0x8011100404300800d0000832008004a00020c800042a0)]),
  (20530373834144, [(8,0x25400081402080144000850408011400024442000c800802a0)]),
  (23881679903009, [(10,0x8620100180800850088010c00204048010d0008014200084302000c800102a0)]),
  (36050014962210, [(5,0x41a000104140100c400081480400490)]),
  (73874143513763, [(3,0x8014800009480100450)]),
  (44777987711268, [(8,0x468000095000083400800c80010124040044408010c0010320)]),
  (81401050127398, [(4,0xd00840052008012400022a0)]),
  (98523682212520, [(6,0x8680200148000831004005044001240008430)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 33 [(16,9,0x381c1207048240e070381c0e367783c69ff),(16,5,0x69d2769d27a9d2d3e4ed),(16,6,0x25f1cd1c72472491cd1c71f6),(16,6,0x1c71f63472473472477c71c7),(16,5,0xa9ce93fcf339d274a4e7),(16,6,0x2491c71c71f6447247447247),(16,5,0x69d27aa4e749ced39d27),(16,6,0x349249249349349276347247),(16,6,0x3532533492495492492694cd),(16,6,0x1d91d31c74476471c71c71f6),(16,6,0x1c71f64474534475475471d9),(16,5,0x3a4e74fced39d2949ce7),(16,6,0x2471c71c71f6347247347247),(16,6,0x3472401c91c71e14cd1c71c9),(16,6,0x1c91c92471c73471f6347247),(16,5,0x69d2769d273a4e93fced),(16,6,0x1e95551c91c92471c71c71f6),(16,12,0x48bc3f2ff2ff011007009007011007009007007009007009),(16,12,0x90090090110090110090090363efc61c6158b3c7c3f307),(16,5,0x4a5359a5294e6739a529),(16,6,0x549249249251251249d9125b),(16,6,0xd91251249255249249259555),(16,5,0x3e4ed39e27ee4e739ce7),(16,8,0x2136ef0f3407070d071507070d07070d),(16,6,0x4164104d341061359041041),(16,10,0xc0700c070da5b0341900421004010042109c01),(16,5,0x3fce718c6319e2379c67),(16,6,0x3c70c1045045d831cf0cf0c3),(16,3,0x649f4de597c9),(16,6,0xcd0413cd041045045d83141),(16,6,0xd831410c10414c504d041041),(16,5,0x294ad2b665e94ad295a5),(16,6,0x45045d8d1454c51454c534d),(16,3,0xf6f2497c9ec9),(16,6,0x1c3041047047d831410c1041),(16,4,0x311171177111371f),(16,6,0xc70e11c31470c50c5d831c1),(16,6,0xd831450c50c30070c71c30c3),(16,5,0x294ad2c4af394a7294e5),(16,12,0x48b3bfc3f2ff2ff00d00500500700500500500700700d005),(16,12,0xf00300100100101100100f03655b3efc61c61d3fc3f307),(16,6,0x414670593c10410c374104f),(16,6,0x1c10cf1c3041047047d91041),(16,4,0xf731117117713113),(16,8,0x10d01070101090709010101073626ef),(16,6,0x1f63470470410479c1041041),(16,4,0xd7797d7797979777),(16,6,0x410411f6347247347247549),(16,5,0x9ea1384210d427084f9),(16,6,0x491c90410411f6647055041),(16,4,0x1711171111111d17),(16,6,0x1cd1c71c91c91c71c71f6347),(16,12,0xc3f2ff00d00700900700d007009000007009007021015009),(16,12,0x9009009001001001001009036d3f3df3c7c3f30748b3bf),(16,5,0x8535084290842d0b421),(16,10,0x240902409024090241b0240902436cbc0d05401),(16,6,0x6496c924956b649655249555),(16,6,0x241541241049249041041276),(16,6,0x1c71f6641041049541049041),(16,6,0x3476473473471d51e11d91c7),(16,10,0x401014010143696c2c01c07034070540701c0d),(16,4,0x1959111115191199),(16,10,0x2407014050340501c050da5b034050041300401),(16,4,0x7555077755955775),(16,6,0x1452452471453451c5d8b145),(16,10,0x96c0d0140501c050140501c07014050140502405),(16,12,0x90363efc61c61d6dd3f3df3c7c3f30748b3bfc3f2ff2ff),(16,4,0x1191b191199911b1),(16,6,0x411c11f62c10410492c9241),(16,4,0x17711111d1717f7f),(16,6,0xc92430d10c9da61c7041047),(16,5,0x1bc634d52318c631bd23),(16,6,0x2d324924924924b2c9d83449),(16,6,0xd8b2c94cb24924b2492cb249),(16,4,0x3733377397373737),(16,6,0xcb0c9d831c90cf0c31c71c3),(16,5,0x4d2318c631cd234a469),(16,6,0x2490c90cb0c9d832c90cb0c3),(16,6,0xcb0c32650c30c30c30c90c3),(16,12,0xb003009036d3f3df3c7c3f30748b3bfc3f2ff00300b009),(16,4,0x9333333fb3399393),(16,10,0x240302c0302436fbf2f00c0302c0900c0902c0f),(16,4,0xb93333333f933993),(16,6,0xcf1c31c31c31f62c92c90c9),(16,4,0xf337773333333773),(16,10,0x4090240300401044010243683e0f83c2801c03),(16,4,0x1311191913111391),(16,12,0x3efc61c6150f50f3df3c74dd30748b3bfc3f2ff2ff003011),(16,11,0x600404801012024008010020340080906c08a87d5b),(16,6,0xd83ac10c1041241241041041),(16,4,0x33333d93999d3d39),(16,6,0x55049d834c90cd0c3003243),(16,4,0x9111111139119911),(16,12,0xd3f3df3c7c3f30748b3bf2ff2ff003023001003001001001),(16,12,0x500900900500f0090050230050050090050363efc61d69),(16,6,0xd85157149245245145149145),(16,4,0x11131d13fd111d1f),(16,10,0x2c050da9b0882700c0100401054010340100c01),(16,4,0x9555955d95955d55),(16,6,0x14d145345d8b1454c5145009),(16,4,0x5599555595559595),(16,12,0x9036d3f3df3c7c3f30748bc3f2ff2ff00d005005013005),(16,4,0x9b99bdb99999d9bb),(16,12,0x29b02459b55bc61c6100b01300b00900900900b009009009),(16,6,0xc30c31c70c70c51c3143176),(16,6,0x1471760c51431430c01c70c3),(16,5,0x294a52bca52c4a7294e5),(16,6,0xc10431c11f6445153145147),(16,3,0x24fe4924be4f),(16,12,0xc61c6158bd3f3df3c7c3f3073bfc3f2ff2ff003007001003),(16,12,0xc61c61d69d3f3df3c7c3f30748b3bfc3f2ff2ff02059b3ef),(16,10,0x240f03c0902409024090241102411024090dbef),(16,12,0x2ff01cd4f01100901700900900900f00900900900f017009),(16,12,0x50050090050363efc61d69d3f3df3c7c3f48b3bfc3f2ff),(16,5,0x4a4a52a4a59a4a9494b1),(16,12,0x3c730748b3bfc3f2ff2ff01cd4f005005017005009000013),(16,12,0x50090090050050110050050090050363efc61d69d3f3df),(16,5,0x2eca94bca5294a9294a9),(16,12,0xb001009036d3f3dfc3f30748b3bfc3f2ff2ff01cd4f005),(16,4,0x9111113b11993111),(16,12,0x100b00100903655bc61c61003003001001001009001001),(16,4,0x9111131391199311),(16,12,0x3df3c7c3f30748b3bfc3f2ff2ff00b001001001001009001),(13,12,0x3efc61c6158b55b3efc61c6100ad3f)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 322, 532, 584] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 322, 532, 584] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_322_532_584
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_322_532_672

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  (8837752267904, [(30,0x2006200801820200602050150010052010014020804c00041240080482001111044044200810c0020424004104801041100210240044048200d00080308004052001014208405040401300100490008120810045004011220004440021091000308),(2,0x2007001001a00)]),
  (39736520049923, [(30,0x4006080021810200510002141001050100414021004c0008120810048088011202004422005104002430001109000241210010304004091000c80080308010252000114204005040009303000490000920a00045020011200024441001090800308),(4,0xf000003a00000e200003840)]),
  (63915827584004, [(30,0x2060804018100045400201420800502200140480050090013004004900801208004480820112005044100090900014208801048000c1104110300044048400c4000830800105200141440200508100130020049020012081004480011110040308),(3,0x81a000406400011840)]),
  (12492748365957, [(30,0x2620200182000260202015000205200801420080504020140408050080413000104820005110000c4100810c000441210010308004090801012030b400040c20800144204050881014100084c0010120804045000111204004300101090102308),(1,0x9a00)]),
  (81106498180487, [(30,0x806080401500100510000541010050204014041005008021300010490010120220044808011040084300005090018412020103000840900210120023400120c80008310000452000414200085040041300080490400112080444400090c0020308),(2,0x87000009880)]),
  (12873295036680, [(25,0x81c002006800201840020520080144004050800814084004820801202040448080111000244200410500483400800c4000830810005104001421000504040120810044801011100084300041090020308)]),
  (61832851098633, [(23,0x390000161001018100406020201408001490040112000143020010902004090801012800320004052001014400505040801241000482008114008044802011100204300041090010308)]),
  (100941009363722, [(26,0x107000011a00100620010184010060800098080805020011208004480808111000243008010240403400200c808003100100520080144008050800414100204c0100124080045020011104004300801090004308)]),
  (4003351343373, [(10,0x2050804011080013100002508800124100048208011400044480009110004308)]),
  (26955413330446, [(17,0x11900004610000550000844400410820024110200d008003200040c400021480008490800120804045001011210004301001090040308)]),
  (32720551554576, [(15,0x200142010042089010500024110040c80040310000252002014108004c0080124200045000411200404440101092000308)]),
  (31520870636050, [(12,0x200640004181002050810010440013400008c4000094100024c0008124002045020010c0040424)]),
  (107939836822803, [(10,0x40044200110820203400002c800201440010508008112020044420010c0400424)]),
  (38563270017556, [(12,0x850202011200084420801082000c110004d0020014200804c0400124002045000090c0200424)]),
  (47967483994264, [(15,0x2142002042084010501004110100c80080308200051000114220005042001300080490020114004044400110c0200424)]),
  (54462603148698, [(6,0x1004140020d0000814808004902001208008444)]),
  (88329400361375, [(6,0x9006040002d0010031020005080021120100308)]),
  (47400762948256, [(4,0x40064000085080101140020424)]),
  (32127211804961, [(3,0x10018100801420008430)]),
  (36069342151202, [(7,0x201900010442001051000814200084c01001240400430)]),
  (18389482111268, [(5,0x118100083400004c400081441000444)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 31 [(24,6,0xc10410c32c10432c10c10532c10430763f4),(24,6,0x2491c72492471c72532c74c71f60433410c1),(24,6,0x431410c10455410c10762473472c73471c7),(24,6,0x1410452c11410760431411410c1041143141),(24,6,0x410c1076045141141140041147141045141),(24,10,0xda0f004030340100c0100c010040101c0d00c01004030340100c0100413),(24,5,0x8c230847128c2119423096a108c21),(24,6,0x411431430410c5043045541043041d810c5),(24,6,0xc90410c90410552c1043041d810c5045043),(24,6,0x1451471452c51451c7d810cd0430430410c7),(24,6,0x45541043041d8b1451c51451c72c5145145),(24,12,0x48bc3f2ff2ff2ff001003005001003001003001001003003005003001001003001003001),(24,12,0x300500300100100300500100300100100500b001001003001001036c61c6154b3c7c3f),(24,6,0x14514b14f1452c5145245d831410c3041043),(24,12,0x100101300b001001007001001036d4f00500500900502100f00500b005009005005005),(24,10,0xdaef3bcef0b80f01c0102c01084010040901c0702407004010240900407),(24,5,0x8c230847b0842118c211867508461),(24,6,0x410db0410410c30410c15550410c1d8104d),(24,6,0x410410c304304164b0c10c1d8105704f043),(24,6,0x2cb2c71cd64b1dd1c7d810630430430410c3),(24,12,0xc613c7c3f30748bc3f2ff2ff2ff00b00700d00700b00700d00700700b00b00700700d007),(24,12,0x900900b00900900b00b00900900901901d009009009036028eb7eafdafc61c6158b54b),(24,6,0x2472c71c94cb4c71f624b3492c934d24b249),(24,6,0x1cd2c74c71f62473472c73471c71c71c91c9),(24,6,0x5c71f62c73472c73471cb2c71cd1cb2c72c7),(24,5,0x49ee979ee73a4e73a4e949f674efa7),(24,6,0x2c73471c92471c91c92472c725d2c75c71f6),(24,6,0x1c91c71c91c92471c72592c76c71f6247347),(24,12,0x901300900903632f58b54b31f3c7c3f30748bc3f2ff2ff00900702700700b007025007),(24,6,0xd8f4c92573c92c92492492c924b2c93c94cb),(24,5,0x4b5a94a5294a5e94bf294a67d4cd29),(24,6,0x2491c71c91c92472c71c94cb1d31c7d8f34d),(24,10,0x40100c030040100c010141500403004010da5b0a80701c0b01c1701c07),(24,6,0x4304115d0c3041d81045045043041445041),(24,6,0x15d145345d810450450430412c30410410c3),(24,10,0xbfeff96c0b0140503c05014050340b0140501405014050140502c0503405),(24,12,0x100900100101901f001009001001036eb3db3c61c6158b54bc613c7c3f30748bc3f2ff),(24,11,0xa00c0180506dd4c1300100202c00829002004058090120040480100202404801),(24,6,0xd830c50c30c33454430c31430c34d10c3155),(24,5,0x8c23084e30842118c21086ab08c21),(24,6,0x1c71451451451452c51c514b1451c5d8104d),(24,6,0x410410c1043041155043041d8b1451c5145),(24,12,0x363efc6158b54bc613c7c3f30748bc3f2ff2ff001001005001003001003001001003003),(24,5,0x48da9a8c631a4631cf2318e7598c69),(24,6,0x1c71c11c10492410470414cb047041d83343),(24,6,0x410430c10430410410c107690104b061041),(24,6,0xc10410550410c10760413410c10c1051343),(24,6,0x5b0c10c10760413410c10c1047341041043),(24,6,0xc10760418c10c10c10470c10410430c10c1),(24,5,0x85a1184610b46108423084610cc21),(24,12,0xf00300300300301300301300300300d0363ef32f58b54bc613c7c3f30748bc3f2ff2ff),(24,6,0x530411c10760cd0cf0cd4dd3430c33430c3),(24,10,0x83e0f83c280040104c0105c010040703c07004070040103c1b0040101c01),(24,6,0xc10c10c31430410430410c105f0410c1076),(24,12,0x100103602250f55b5efc61c6150f54bc613c74dd30748bc3f2ff2ff2ff001001005001),(24,5,0xb42308c23aa4210846308435a8423),(24,6,0x430434430410410c304305b743043041d81),(24,6,0x1430410410c1043045541043041d81067043),(24,12,0x3001001036c6158b54bc613c7c3f30748b2ff2ff2ff001001005001003001003001003),(24,5,0x94231842328c2108463084612f421),(24,6,0x5cf1511451451451453d114f155145149176),(24,6,0x2490490412490412414df041241076145245),(24,10,0x40300c0100c010141d00c0100c0100436a6c240040104c0105c0102417),(24,6,0x14515d1451471760411411410c11c30c1041),(24,6,0x410c10763c514f145147145145145145167),(24,10,0xbfeff00401014010140100c0100c0500c0100401004030040100c0101415),(24,12,0x300300100100300100501d001001003001001036c61c6158b54bc613c7c3f307c3f2ff),(24,12,0x3c7c3f30748bc3f2ff2ff2ff02059b001005001005003001001003005003001001001001),(24,12,0x900900900b00900900b00b00f00901500b009015009009009036ef7c61c6158b54bc61),(24,12,0x36c6158b54bc613c7c3f48bc3f2ff2ff2ff01cd4f00f01700900901700f00b00b009009),(24,4,0x331133311113313115b31311),(24,6,0x2c914514514524b14f1452c5145245d81141),(24,12,0x5007005036c6158b54bc613c730748bc3f2ff2ff2ff01cd4f00500500900502100f00b),(24,4,0x5575577b55555555b5755b55),(24,6,0xa4f2c51451451451452c53c514b14514f176),(24,12,0x1300300300903655bc61c6158b54bc61c3f30748bc3f2ff2ff2ff01cd4f00500500f005),(24,10,0xbfc0303403024030340300c0900c0300c0900c0303c0300c0300c1305403),(16,12,0xc61c6158b54bc613c7c3f30748bc3f2ff2ff)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 322, 532, 672] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 322, 532, 672] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_322_532_672
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_322_532_704

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  (75908720593409, [(30,0x406802001900040620080184000460801018100205200081440020502000940402050080213000054880021120000c420009104400424004108280041408010488024110004c800023100004c200801482000490002120802044800210c0088308)]),
  (4552147961091, [(30,0x8604080144000850400414040105008401300300488008120810048088011088014410011090080420800904800141110010304004091200c800803100200c20001288010252000114200204a0c00124100048280011408044481001090800320),(3,0x3c000046201001820)]),
  (90323433987076, [(30,0x2068001019000046100081820100604001150080051002014208005008101300004488100120840048082011200504410009090001420800304410040c0400c40008308004051008014200204a0480124100048204011200044448000c80240308)]),
  (12389664006277, [(30,0x20520080142008050402014040104c02041220010482000512000144408011048004280011048000c1120010308004090801012000b100040c20040288084052080014420405082001280040482010114000844810010c00404241000c81000308),(4,0x268000098808006080009808)]),
  (99716274828678, [(30,0x1006040401808018508002141080050200214040085008081220800482100111000144200051040204280041082010412080104440040c0100c800803100020a20000944100050800412808004900041208410450100112040044480010c0200308),(3,0x3a000106400081820)]),
  (80935639175431, [(19,0x21c0080061004015000084c00101202080448000509000840900210120083200020c40040288000452000214201004a0020114000444400090c0020308)]),
  (79420717009929, [(27,0x3900001610010181000252008014402805020801402010480840112020042408010822004140401024200404a000c800013080020a2001014400044a00801240800482008114008044802011100104240800c80010308)]),
  (55094431259402, [(18,0x1070004019000026020009480020444002110804041400810308003202000c400402880180520140144008050810011408004440041090004308)]),
  (83168188543245, [(17,0x1001c00001620020112010044201010a02004140004c40400144000a5080009282000490400120820045000111200024440010c80002308)]),
  (35740768840206, [(22,0x8006400041880004610001181000154000054400025010081208808444010110401042080090442004092000c8002028800205200801280008490800120820045040010c0010320)]),
  (40991942253074, [(3,0x1010a00203200800520)]),
  (59561324904979, [(3,0x215001001090800308)]),
  (21579204927640, [(17,0x201880400602000320210041402010120403200040c40080308200051000114202004a00201240800482011112004044400110c0200424)]),
  (54471193083290, [(16,0x168000218080105400201480040500810120200244420010a01004140800c80040148080049000211100404300401090300320)]),
  (37199873681692, [(10,0xe02008142000450200091084003200080a2080014800044500021122008320)]),
  (86196949426207, [(6,0x400700080150040032000025100041280008448)]),
  (55714745922976, [(3,0x801c000801440800320)]),
  (67896504654113, [(11,0x41c00008444010110820042400810122001421000482200112040044400210c0800320)]),
  (36069342315042, [(5,0x20111001041400205081001240400430)]),
  (47491769795747, [(4,0x144408010a00803080104490)]),
  (29707261385001, [(5,0x11820020502080048200110c0400320)]),
  (53893738562474, [(9,0x10110880041200810120203080200520010144040049002010c0040320)]),
  (13478890973487, [(3,0x114400011420100430)]),
  (66086931315277, [(5,0x8015002005020400c400801120080430)]),
  (64345887346907, [(3,0x20014080021110004430)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 32 [(16,6,0x1cd1c71c734d3471c71f63f4),(16,6,0x1f63c73473473475c734734d),(16,4,0x11711b1717111117),(16,6,0x34914b2f62c10410410472c1),(16,4,0x595d599555595955),(16,6,0x470410411471f62c5151145),(16,3,0x249229bc934f),(16,6,0x1cb1c71c72c91c71c71f6441),(16,10,0xda0f02c070240702c070240702c0701c0901c09),(16,4,0x1111519191d115dd),(16,6,0x1451c7d91041041041245045),(16,4,0x75579755557555d7),(16,10,0x140d01c050140701c36a6c0b0140501c0501405),(16,4,0x5557755975557575),(16,6,0x1c11c10410411c71f63c5147),(16,4,0xb11111171171111b),(16,12,0xb00900d0070070070070070363c7c3f3bfc3f2ff2ff2ff),(16,4,0xb97b7d7797907777),(16,12,0x1007001001001001001005007007036c61c6100b009007),(16,3,0x249f49e4934f),(16,6,0x450470470410410451c7d81),(16,12,0x3459bd4f001001001001001007005001005007001007001),(16,11,0x2606c0982302606c118130360ac098130460dbdb80f),(16,10,0xda5b08c1b04c1304c2904c1b04c1b04c2904c1b),(16,5,0x18c6319e2338c6d18c67),(16,6,0xc30c7d831450c50c37451c5),(16,5,0x3cce768c6319e2338c63),(16,6,0x1c33430c30c7d831cd0cd0c3),(16,5,0x19463394651b46319e23),(16,6,0xd34434433430c30cdd83145),(16,6,0xd831450c50c36c50c53430c3),(16,5,0x68c6319e2318da318c67),(16,10,0xc0301c36a6c030140500c0500c0301c0500c07),(16,5,0x38ce318c6338ce31c463),(16,6,0x14d1c51471f60c51431430c7),(16,5,0x294a7394ad394a5894e5),(16,12,0x7036c61c61c61c3f3073bfc3f2ff2ff2ff021005005007),(16,6,0x3430c30c7ac31c30cd0c30c3),(16,11,0x600c0180d06d56c028050060140180700a01c01803),(16,5,0x1f46d18c639f47b18da3),(16,11,0x60341b2ef1de3bc1600fb3606c0680d00600c0d813),(16,5,0x1b46318c6dd8c7b1b463),(16,11,0x1a01c0380f00e0dbdb8030360340180d00600c0c81b),(16,4,0xd77ddd777d7f77dd),(16,12,0xd21c613c7c3f3073bfc3f2ff2ff2ff00f00700d00700d007),(16,12,0x900900b00901900900b00b03602659beafdafc61c6158b),(16,6,0x64b24924b6f124b2492cb249),(16,6,0x6411c10470410411c7d8b249),(16,6,0xda304104104166f047041047),(16,6,0x1c71c76471c91c78d91c71c7),(16,10,0x1c0701c36a6c2301c0901c1301c0901c1304c29),(16,6,0x1ed1c91c71cb1c71c72c9947),(16,12,0x31f3c7c3f3073bfc3f2ff2ff00b00700900700b007009007),(16,12,0x700700900700700b00901900700900700703632f58bd21),(16,6,0xd872471c91cb1ef1c91c71cb),(16,4,0x119b1911911111bb),(16,11,0x1a0d92d82cb36004008010020040480b00200404801),(16,4,0x955555599595d95d),(16,10,0x240502c0b0da5b0440501411014050140901405),(16,6,0x24f24914514514b8c524514f),(16,6,0x24514d24534dd8b145445145),(16,5,0x894a54b4a9294a529525),(16,12,0xc6158bd21c613c7c3f3073bfc3f2ff2ff2ff25b00f005005),(16,12,0x100100900100d00100300300d03675302859beb3db3c61),(16,5,0x84210e4a50842118c29),(16,6,0xc31470c30c33430c31f60c1),(16,10,0xda9b00c05014030140300c190140700c0300c03),(16,4,0x55555595755d5577),(16,6,0x430c7d9f1451c5145647147),(16,5,0xe84610842319c2138421),(16,12,0x3dfc613c7c3f3073bfc3f2ff2ff003001001001001001001),(16,12,0x100900100100900100100100100300300d0363efc6158b),(16,11,0xb36004008010020040c81f01200c0080100200401803),(16,11,0x600c0380700600c0180300600c0180300e0dba9826),(16,10,0xda9b00c070240302c0300c0702c0900c0300c03),(16,3,0x6db7fbedb6df),(16,6,0xc30c7d831c90cb0c31c71c3),(16,5,0x39fa318c6319c6338c63),(16,12,0xd21c613c7c3f3073bfc3f2ff2ff00300700f00300b003003),(16,11,0x160240180301200c0180300600c0180b06cfbd97d8b),(16,11,0xb360240480b00600c0480b0120240180300600c01803),(16,10,0x1c0100407004010040100c0301c3683e0f83c28),(16,3,0x64924f2cb25b),(16,12,0xd003003003003007036c613c74dd3073bfc3f2ff2ff2ff),(16,5,0x3cc671a46318ce718ce3),(16,12,0x301903629b02250f55b5efc61c6150f00300900300d003),(16,6,0x2430c30c30d19432434430c3),(16,6,0x6c10430ebd831450c50c3243),(16,5,0x87610842108c7308761),(16,12,0x300d036c613c7c3f3073bf2ff2ff2ff003001001001001),(16,4,0x933333d93393d333),(16,12,0x100300300d036c6158b00300900300d003009013003009),(16,6,0x410410410c30670419c1341),(16,6,0x2414410430d9d81041041645),(16,4,0x1195513111331911),(16,11,0x600c0181100600c0180300e0d94d822b3600400801),(16,3,0xaeb7df6db6ff),(16,6,0x14514914514d1c51471f60c5),(16,10,0xbfeff07c050140701405014070140901c0501405),(16,12,0x300300300d003003003003007036c613c7c3f307c3f2ff),(16,5,0x1b46798ce918c6319ce3),(16,12,0x3c7c3f3bfc3f2ff2ff2ff01c29b59b55bc61c6158b003009),(16,12,0x300300700700300700300300f003003003003007036c61),(16,12,0x36c6158b00300900300b003007007003007003003003003),(16,5,0x18c6339c6718f2318c67),(16,6,0xc30c7d851431431c70c30c3),(16,4,0x73333333773733f3),(16,12,0x3c73073bfc3f2ff2ff2ff01cd4f005005003003003007007),(16,12,0x700d00700900700700d00900d007007009007007036c61),(16,12,0x36c6158b00f00900700d00900700700d007009007009007),(16,6,0x14514516b1471453471451c7),(16,6,0x1451c7d851471451c714d1c5),(16,4,0x59755555595755f7),(16,12,0xc3f3073bfc3f2ff2ff2ff01cd4f005005007005009007007),(16,12,0x300300700300300700300300f003003003003007036c61),(16,12,0xc61c6158b00300f00300b00300700700300301d003003003),(16,11,0x600c07801002054008010020040080300602c1b55b),(16,10,0xbfeffbfc01004010040103c0100c010040100401),(16,12,0x300300300300b0363dfc6132f00ac613c7c3f3073bfc3f),(16,4,0x93933333b933933d),(14,12,0x59b000000000c61c6158b59b00900b00300900b003)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 322, 532, 704] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 322, 532, 704] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_322_532_704
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_322_532_776

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  (76570176357635, [(28,0xf000003a00004e2000038404006080021810202510004140801050100414020044a004012201004809001120001441001109000241202010120023400200c20010290010252010014100024c080012420004502001120002444)]),
  (46323638918148, [(30,0x2062000118400206080401810004540020142080050220014048005008009280400490001122040048082011200404410009090200412000304410040c00110120023400400c400083080004a4000414404004c000812802004900401120004444),(2,0x206800081900)]),
  (3600689078405, [(30,0x262020018200026020081480200508020141008050100412201004808005120001444080110402042090010500044122001030200404a0c0d000103080400a400402880840520800144104050400213008004a001011400044484001110400430),(1,0x9a00)]),
  (75527958669318, [(30,0x1006020061420008504200140800850100214020104900003220400444000510428043000810a04004240041082200412090104402040c10010120803100100a4000828800025200009440010504040130080049000411404004488001112000430),(3,0x419000206081001810)]),
  (32179306660103, [(16,0x870020019001005400401408100500900128000849000050900084090002a40040288000252000413000024a00201141000448)]),
  (55256022877448, [(21,0x81c0000264002018080025400081440020500800328001044400030a001042400410500404090020d000083080008a40400144004050408012408004480101110004430)]),
  (26644158876681, [(24,0xe40000584004060402014080204a00041240010480840112020043004010a080042404010242003400004c204002900020a20080148004051001014108004c008012400204500201120080444)]),
  (11124686789514, [(11,0x41c00004680000928020044801010502004092000c400c014400085040081300800444)]),
  (4009793794317, [(12,0x400700001184002052020012020804110004c40001288100051000414100024a08001240200450)]),
  (14301765086606, [(17,0x418800046100011810001500800328020044800410820024110a00d000103100020c2002028820004c008012800084900801141000430)]),
  (21579203354776, [(20,0x8068010018801006100003202100430040105010041120010240103100200c208002900010a20800144100050420013008004a002011400404480101110004430)]),
  (22231425032345, [(5,0x215002004300010c404002880400490)]),
  (76990779269535, [(11,0x40181020051010010500084091000c400082900040a2000814100104a00101240200450)]),
  (50269958969633, [(9,0x41c0000849008010c00043400010a2020014410004c02001110008430)]),
  (36172421431842, [(5,0x210500044090100c404001480400490)]),
  (97554587779364, [(12,0x46040009500000d1000094080083400004c40000a88002051000094104004a01001110200430)]),
  (42063996016679, [(3,0x30500021241000444)]),
  (19296570149544, [(11,0x200148002051000054200204140200d000083100080a2010014810004900009110008430)]),
  (29707526160681, [(3,0x814080041300004430)]),
  (93019502198060, [(3,0x95001001301000430)]),
  (64450491945011, [(3,0x2001c0000094402004a0)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 30 [(16,11,0xa0140280502a02c0580502a0140580506c09bdb80f),(16,6,0xd8b14b15515f14b15f2cb6c5),(16,4,0x7b755555777557b5),(16,10,0x1c150143683c0b0140701415014070000b01405),(16,6,0x9e51474c71451451471c5145),(16,6,0x1c51451cb1766c51d34c51c5),(16,5,0xa94e52afe759ca5294e7),(16,12,0x3632fd3fd25d213c7c3f48b3bfc3f2ff2ff00b005007005),(16,5,0x99cf599ce739cf539ea7),(16,12,0x1300b005036d4f01500701500700700701f02301f007007),(16,5,0xf956bd94a52976b594a5),(16,10,0x840100c0b0043683c2a0140504c0504c050140b),(16,3,0x3df24b24f3ff),(16,10,0x1c030140f00c0302c050da5b02c0100c0100c01),(16,3,0x6dbb5b6db6df),(16,12,0xc61d3fd25d213c7c3f48b3bfc3f2ff2ff2ff25b00b003003),(16,12,0x100500100d00b00100502300100300b001036d4fdb3c61),(16,6,0xa010430411450c5041043041),(16,10,0xc010040101c0101c0701c0b00c0302c010da0f),(16,6,0x243d810430410410031c1041),(16,5,0x28c6318c6328ea329463),(16,6,0x1451c52c1d890c30c30c3003),(16,3,0x245b49e49bf9),(16,6,0xc71c31450c32c5d81047041),(16,3,0x6db6c56db6db),(16,6,0x1c10450471c11451c5241d8b),(16,12,0xc3f2ff2ff001001007001001001001000005005001001001),(16,12,0x500300300b001036d4f3efc61d3fd253df3c7c3f48b3bf),(16,4,0x535111311151db15),(16,10,0x240501415014090143683c24004010040100400),(16,5,0x897254a4a94a4a5294b5),(16,6,0x4534d04505514d076245245),(16,4,0x11d1111555111d11),(16,6,0x470411411c7045047149076),(16,12,0x3bfc3f2ff2ff001001007001001001001005005001001001),(16,12,0x500101300500d001036d4f3ef32fd3fd25d213c7c3f48b),(16,4,0x5551111d11151dd1),(16,10,0x1c0702c0101c0702c010d82083c010040100401),(16,3,0x249e7927927f),(16,6,0x470471c77411c7741d81047),(16,10,0xbfc0100407004010040101c01004010040101c01),(16,12,0x700700701900700700700d0070363c7c3f48b3bf2ff2ff),(16,5,0x9b4e7be4e739da76b4e7),(16,6,0x411c11c71cb0430cb076447),(16,12,0xc61d3f001003001001001007003001007001001001001001),(16,6,0xc10412c134b4cb0430cb076),(16,6,0xd90f604304104b0c1041041),(16,5,0x18c6318c6338ee73f463),(16,6,0x4cb0430cb0760c30c31c70c7),(16,6,0x4b0630410410c10412c134b),(16,10,0x54030140500c0300c1501436a6c200040100401),(16,5,0x18c63197e318c6318c63),(16,12,0x50050110050090050363c7c3f48bc3f2ff2ff2ff029003),(16,5,0x2a72549529494a52d525),(16,6,0xd50c51430c3243d89245453),(16,5,0x18c6328f2518c6318c65),(16,12,0x500500300300300d00503629b02259b55bc61c61d3f009),(16,3,0x6dd6db6db6fb),(16,6,0x1411c11450471490763c30c3),(16,4,0x9171d11551111711),(16,12,0x70050050050070050090050363c7c3f3bfc3f2ff2ff2ff),(16,4,0xd759557579755557),(16,6,0x4504d0451410c3241d891d3),(16,12,0xd3f009003001001001005003003005001001001001001001),(16,12,0x100100500100d00100500500100300300d001036c61c61),(16,11,0x4166c0080300200c008050060140080100200401801),(16,12,0x500500500700500d0050363c7c3f48b3bfc3f2ff2ff2ff),(16,5,0x394b9294e769ca529ce7),(16,6,0x1471c114504714b07644714d),(16,3,0x3c9369b49249),(16,12,0x100500d00b00100500500101500500b001036c61c61d3f),(16,6,0xd812c104114504504104d041),(16,5,0x79cf179ce739de739de7),(16,12,0x2ff2ff2ff01cd4f00f007015007007007011007007007007),(16,12,0x500700700700500500500700700d0050363c748b3bfc3f),(16,5,0xd9cad394bf29ca769ca5),(16,6,0xc30c30c71c31450c30cb176),(16,12,0x5036c61d3f00b00300300300300500500b003003003003),(16,4,0x3333333db355333b),(16,6,0xc30cf1f60c30c30c514b0c3),(16,5,0x88c6318c6318c6738cef),(16,12,0x36c3f48b3bfc3f2ff2ff2ff01cd4f003003003003007007),(16,4,0x7975557775557595),(16,12,0x55bc61c61d3f54b00900700500d007005005023005007005),(16,12,0x5036d4f3dfaa732f00a3c7c3f48b3bfc3f2ff2ff2ffd4f),(16,5,0x9b5a5294ad6b4a52ccad),(16,12,0x54bb6b3efc61c6100a00500d00d00500501f00500500d005),(7,12,0xd4f000000c61c61d3f)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 322, 532, 776] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 322, 532, 776] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_322_532_776
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_322_532_800

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  (92375656006915, [(28,0xf000003a00004e201003820008604080944001050100414020044a0008120810048080211108014410011090008414000904840040c10010240084048008d004003200200c20001142040050400092830004908001140800448)]),
  (19936704631812, [(25,0x81a000406400011840020608040181000454002014208005011001240400482001120201044104010900014208801048000c1104110300044048020c20014144020050850013000204a04801240100448)]),
  (83857949958277, [(18,0x262000098082005080011408001444001110802043020010a04004142001024000b400040c20800144204050841414100084c00101140004448)]),
  (101915381804422, [(22,0x10640040180800850800214100025008201280010490000510808043000810a001042090010500404110002d00040320000251000094101004c004012808004900041141400448)]),
  (109510059197704, [(27,0x81c000026400201840040608000950002052000814400205040081408020500800328000448210012022004440401104000c2800410500084048020d000083081000510400142100050400412801004820401120004430)]),
  (35433812069385, [(17,0x10188000161001018080025200a014080204a002011082004302800d008003200004c20010144001050420013002004900081140080448)]),
  (46309193096074, [(12,0x10700040190010061000414020014a00101240400420a000c2004014401005080081300c00450)]),
  (12803735139341, [(19,0x1001c0000268000058800046100081480020508000924008044201010a008041202005100009420010504000928200049040012082004500011120200430)]),
  (26946823069070, [(23,0x2001900004620001184000860400055000015100009404000ca000812080084440009104010424004108220040900210120803402000c8080013002004a000412080404500101121000430)]),
  (40454350314002, [(16,0x20064000818200106042001402010490004120204042800210484004110004d00800320000250400093000104820801120800430)]),
  (29859519941140, [(15,0x8018808006020021408040501002110800142408010820014110004d0020014200804c000812810004900081140002430)]),
  (53202535585175, [(10,0x405040011090002420a001024002308020051000814110004c00011281000430)]),
  (39292584140952, [(9,0x201a0040060200214021004140100c8040014108004820101120004430)]),
  (22197067985049, [(6,0x20043000810a020030820005080011280400490)]),
  (20707138525468, [(7,0x411080404301000c8008014110004820021122000430)]),
  (105577989349791, [(3,0x8014080009280200450)]),
  (102496492853537, [(8,0x107001001810200430002102400434002005084001300008430)]),
  (36172420842018, [(6,0x10680002141000841408005080021300400430)]),
  (45684276333224, [(3,0x21a000803400008430)]),
  (58389298324652, [(3,0x5408000b201000430)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 30 [(16,11,0x1203c0481d01204408809026044048364b60a3db80f),(16,5,0x4bd2f4a6394a6294bd29),(16,6,0x24f24924f25d25124f4d1276),(16,6,0x4d147624f24f249459249251),(16,6,0x4554534534534554534518d3),(16,6,0x5d724f4d7276863451453455),(16,5,0x4a6794a5294bd294bfa9),(16,6,0x24984955524f56127624f24f),(16,6,0x24f24f24985524954924f249),(16,12,0x1301101103655b32fd3f54b31fc3f30748b3bfc3f2ff2ff),(16,6,0x9d16514d14d1751753451653),(16,6,0x4512534d1276653453459451),(16,6,0x4552492512494c9249549849),(16,11,0xe01c018010060040080106dd4c1325b04a04404809),(16,3,0x2c9ed9259279),(16,6,0x411c11c10c10c1041d81043),(16,6,0xd890430430411c31c10410c1),(16,3,0x27926da79e49),(16,6,0xc3143d81047049041149147),(16,4,0x5933773335355335),(16,12,0x54bc61c3f30748b3bfc3f2ff2ff009003003005003003003),(16,12,0x10070010070070010070010070010010010363efc61d3f),(16,6,0xd811cb0411d11c7041047041),(16,3,0x3c934da79e49),(16,11,0x20041b753048004008090020040280900a01c00801),(16,5,0xf842138421384e1384e1),(16,6,0x1c11c1041d8f04704f0411d1),(16,4,0x115b551171115551),(16,6,0x45141341541041d8104704b),(16,4,0x1d1d115f5111d111),(16,12,0x10010363ef32fd3f54bc61c3f30748b3bfc3f2ff2ff001),(16,3,0x24f24f3f9e79),(16,6,0x1c11c1041d811cb0411d11cb),(16,4,0x5b55111711151551),(16,12,0x30748b3bfc3f2ff2ff2ff20f20f20f02600100100b001001),(16,12,0x100700100100103602050f55b5efc61c6150f54bc614dd),(16,4,0x1717b11711177771),(16,6,0x6cf0c10430410760411c12c1),(16,5,0x184610d42f0842308421),(16,12,0x1001036c61d3f54bc61c3f30748b3bf2ff2ff2ff001001),(16,5,0x84230842b0af6308461),(16,11,0x201c008010020daad8010060040180101600c0080b),(16,4,0x17b1117111717771),(16,10,0xc01004030040100436a6c220040102c0100407),(16,5,0x184350a42108c2108761),(16,6,0x1c31c30c70c30d70f62410c1),(16,4,0x933f333799377333),(16,12,0x29b02259b55bc61c61d3f54bc61c3f30748bc3f2ff2ff2ff),(16,6,0x3430c31431430c50c30c50f6),(16,6,0xc50f63430d50c30c51630cd),(16,3,0x75fedbaeb75b),(16,12,0xc61c3f3073bfc3f2ff2ff2ff00d00300300b003003003005),(16,12,0x5003005003003005003003003005003036c61c61d3f54b),(16,5,0x18d631947728dab18c65),(16,12,0xef7c61c61d3f54bc61c3f30748b3bfc3f2ff2ff2ff02059b),(16,12,0x1036c61d3f54bc61c3f48b3bfc3f2ff2ff2ff01cd4f55b),(16,3,0x25924da592c9),(16,12,0x2ff2ff2ff01cd4f55b001003001003001005009001009001),(16,12,0x3005003003003005003036c61d3f54bc6130748b3bfc3f),(16,4,0x3599539933353553),(16,12,0x54bc61c3f30748b3bfc3f2ff2ff2ffd4f55b003003005003),(7,12,0x55b000c61c61d3f)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 322, 532, 800] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 322, 532, 800] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_322_532_800
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_322_532_1060

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  (17642435093632, [(17,0x1001a0020062010018402006080801808400500804124008048802012080044441001108020430004104801041100110120803400004490)]),
  (2584021734404, [(9,0x401810800502020112001044100090a000142084010300083400200490)]),
  (47489472507270, [(4,0x804a01001050000b400800490)]),
  (29898537010440, [(4,0x20051010012020083400200490)]),
  (74552763818378, [(3,0x113000403400010490)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 26 [(64,12,0x3001007003001009005001001001007003001001003001003003005001001003001036dafc61d69d3fd25d21c613c7c3f30748b3bf2ff2ff2ff7b70222f12f12f17532f12f12f12f17532f14dd30748b3bf7532ff2ff2ff20f20f0280ef0ef),(44,12,0xdafc61c61d69d3fd25d21c613c7c3f30748b3bfc3f2ff2ff2ff7b77b759bc61c6158bd3fd25d21c613c7c3f3073bfc3f2ff2ff2ff7b77b7024001001001001)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 322, 532, 1060] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 322, 532, 1060] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_322_532_1060
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_322_532_1072

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  (23127599079937, [(24,0x800640080184000460801018100305200081408020500802130080049000052200084480003108002441004109001042080090440044090040c401002c0004050810014102004c00081120200444)]),
  (46358269563908, [(27,0x81a00040640001184002060804018100045402001404800500810130040049000112204004821001202080448010110400242804010900014208801048000c1100050120083400020c8000831002005080081300100448)]),
  (82757607956613, [(23,0x9a00002620200182000260200814800104c0004122001048200051200014440003104800428008108240041400110482004090801012010b40204050801014100084c00011121000444)]),
  (1942734809351, [(27,0x21c004006800201820100540008140810050104014020084c010012800104901001220040480880111020044100210c000142400a104800840900210120483200020c400102c0000850802014100104c04001120004444)]),
  (9051972850697, [(19,0x3900001610010181008050200214020204a00041240010480840112020043004010a08004240800d008003200020c402002c0001050400811200a0444)]),
  (53143258636683, [(11,0x214800814820009120000c3000210824003200004c400202c004005080011120020444)]),
  (96976758515095, [(11,0x41880002602100120800244200090508003200200c400082c000205040801120200444)]),
  (12783111905432, [(3,0x4010500203400040444)]),
  (36490719080601, [(8,0x260200111080404140400d0000431020085080011120010444)]),
  (47889157787034, [(3,0x38800403100010508)]),
  (23881679903009, [(3,0x2188008014210004c0)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 23 [(16,10,0x140700405004070140100411014010143696c24),(16,10,0xbfeff01c05004050040100405004010040700401),(16,12,0x700700703632fd6dd3fd25d2131f3c7c3f30748b3bfc3f),(16,4,0x77777b797d7797bd),(16,6,0x14914f1451761c924724d1c7),(16,5,0x494a949529295252c4a9),(16,11,0x201c028010020140080100a0dba982000a01404805),(16,3,0x3493493c9bcd),(16,12,0x1007036d3fd253df31f3c7c3f30748b3bfc3f2ff007005),(16,4,0x1711b717117911d1),(16,6,0xc33431c3d87341041347047),(16,4,0xd33337333337d373),(16,6,0x4432430c3143143d830c30c3),(16,4,0x5333553339333335),(16,11,0x2014008030020040280300200401836536083a9803),(16,5,0x38c35084251842708463),(16,12,0x2ff02059b32f58bd3fd25d2131f3c7c3f3073bfc3f2ff2ff),(16,12,0x100703632fd69d3fd25d2131f3c7c3f30748b3bfc3f2ff),(16,4,0x1711d71719911d71),(16,12,0x48b3bfc3f2ff2ff01cd4f00700100d00100100d001001001),(16,12,0x3003003011003003007003036d69d3fd25d2131f3c7c3f),(16,5,0x18e2b18c6718c6359c6b),(16,12,0xd3fd25d2131f3c7c3f30748b3bfc3f2ff2ffd4f003003013),(8,11,0x32fb1756d97806)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 322, 532, 1072] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 322, 532, 1072] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_322_532_1072
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_322_532_1092

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  (4552164738307, [(19,0x3a00000e201001820008604080140801050084013000044a004012200204820401202200442200510400241210010304004090008d000011421800490)]),
  (82673844596102, [(12,0x106400401808008508004124040044402010c002042800410824004140002d004001420800490)]),
  (44192187823368, [(8,0x20700020184004044808011100084048020d004001420200490)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 25 [(24,10,0x40300c010040100c0100401014050040300c0300c0100401014360925b),(24,12,0x5036db3c61d69d3fd25d21c613c7c3f30748b3bf2ff2ff2ff25b005001003001005001),(24,3,0xa4b6492c93592db649),(24,12,0x2ff2ff2ff020d4fdb3c61d69d3fd25d21c613c7c3f48b3bfc3f2ff2ff2ff02025b001001),(24,12,0xc613c7c3f30748b3bfc3f2ff2ff2ff25bd4fdb3c61d69d3fd25d21c613c730748b3bfc3f),(9,12,0xdb3c61c61d6dd3fd25d21)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 322, 532, 1092] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 322, 532, 1092] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_322_532_1092
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_322_532_1096

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  (40741528373761, [(26,0x40700200190020061000118200406040101808020520000940402050080213000014a020012400014880021120000c420009104010420900105000241100110240023400004c801002c002005201401412000490)]),
  (92498029022467, [(21,0x11880000e100003810008504000540401050080112801004880081208100480800510400442410010304004090008d004003201000b0004014801005040081283000490)]),
  (63916364436484, [(26,0x207000081a000406400011840100604020142080050120014020404c010012400044881001208400480820112001044100090a01004240005082100414000304410040c001101201414404005040081281200490)]),
  (98699623780615, [(6,0x40068000210c00084048120c800102c00004520)]),
  (65654164914440, [(20,0x20700010182020060200095000205040003280040448080111000244200030a001041408010440084048020d00000ac0200052040014410005040041280200490)]),
  (53032437943305, [(4,0x2004300800d000041410200490)]),
  (12803600921613, [(5,0x58800024900010b0040014400024a0)]),
  (44882467003790, [(7,0x211102004280041082a003200040b0000214802004a0)]),
  (72374599471634, [(3,0x814200013400008490)]),
  (47966678687896, [(5,0x4010c08004090200b0080014402004a0)]),
  (20707138517276, [(3,0x1010c08001481000490)]),
  (35776613351970, [(3,0x41a004001480400490)]),
  (21580769624366, [(3,0x801a001003401000490)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 23 [(24,11,0x2004028010020040080100600c0080900202c028010020040180100a0d810753),(24,6,0x410410c32410552410410c1276045043041),(24,12,0x363efd69d3fd253dfc613c7c3f30748b3bf2ff2ff001017001003001001001001001001),(24,5,0x843118421084630a4235a42108c29),(24,10,0x14050240501405014050240504c05014050140504c050da9b0801900c01),(24,12,0x3003009036d3fd253dfc613c7c3f30748bc3f2ff2ff00500500500d005009005009005),(24,5,0x48c691a52918c6d18c694a4731bd29),(24,12,0x3bfc3f2ff2ff01cd4f3efc61d69d3fd253dfc613c7c3f30748b3bfc3f2ff2ff02059bc61),(24,12,0x7036d3f54b3dfc61c3f30748b3bfc3f2ff2ff01cd4f3efd69d3fd253dfc613c730748b),(24,4,0x111113111113391179311131),(24,12,0x100100100300100100300300f00100100700f003001001001003001007036c61001003),(24,12,0xc6158b3efc61006d3fd253dfc613c7c3f30748b3bfc3f2ff2ff007001001001001001003),(3,10,0x3ef)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 322, 532, 1096] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 322, 532, 1096] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_322_532_1096
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_322_532_1104

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  (110105281004803, [(23,0x3c00000e800003880000e100021810200502004140401050084013000044a0040124010048800812081004808801108001441001109000241210010304004091000c804002c00102520)]),
  (47425300765700, [(19,0x1019000046100081820100604200140480050081013004004900011220400482100120201044100090900014208801048000c11004102408014201004a0)]),
  (57469637402757, [(7,0x2001820002602000511080042804010120202c00010520)]),
  (54719158800647, [(20,0x87001001a0008060804015001005011001280040480880112020044100090c0001424002104808040c00210240084048020c800102c0000452000214201004a0)]),
  (35302804556809, [(6,0xe4000094801004282000c802002c00100520)]),
  (81493430967178, [(6,0x260200811104004208200c800102c00100520)]),
  (74376386294797, [(10,0x16200011840002490000922020044404011080104112010b0000114200024a0)]),
  (70925141027342, [(8,0x4604008120801042080090448003200040b0000214800204a0)]),
  (108592487325200, [(4,0x2006020011402000ac000024a0)]),
  (56781690970264, [(3,0x100180800114200404a0)]),
  (36388174112921, [(3,0x114081002c000044a0)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 22 [(24,11,0x2600c0180300e00c0180300601c0680300e00c0180300601c0180706ca6c10753),(24,12,0x700d007007007036d3fd25d21c613c7c3f30748bc3f2ff2ff00700700300d003003003),(24,11,0xb36cbc0380d01a01c0781100e0540381100e0340680f00e01c0680d00e01c0380f),(24,12,0xc3f48b3bfc3f2ff2ff01cd4f3ef32fd69d3fd25d21c613c7c3f30748b3bfc3f2ff2ff020),(24,12,0x1001005036d3f54bd21c61c3f30748b3bfc3f2ff2ff01cd4f3efd69d3fd25d21c613c7),(24,4,0x111515911111111511751b1f),(24,10,0x2c010040100401004010040102c01004070240102c0103c01004070db2f),(24,12,0x3ef32f58b3ef32f006d3fd25d21c613c7c3f30748b3bfc3f2ff2ff001009001007001),(1,0,0x0)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 322, 532, 1104] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 322, 532, 1104] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_322_532_1104
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_322_532_1168

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  (8839899757696, [(25,0x801c0040068008018802006081001810200602002142040050082013004004a0004124008048802012080044441001108020430004104801041100210300044048020c400803080100a400101420840504)]),
  (101309187982595, [(12,0xe1000094400105010401220100480a00110400241210010240803082000a400011420400504)]),
  (72729100459012, [(9,0x101900800502100120208044800050821003100020c200012900010504)]),
  (38777948332165, [(23,0x9880002602080142008050104014020104c000412080014480005110000c4100810c080042800110488004090401012010b400400c400103082000a4004028800405200101421040504)]),
  (70624623987721, [(17,0x390000161001018102005020081280010490080120801048084011201004280800d000083100004c204002900020a204001420010504)]),
  (14612365022732, [(10,0x200510000305002041120010300803100008c200022900004a200101421080504)]),
  (109560758383629, [(11,0x1001c0000461004013000804a0000924000248084011080044140004a200801480002508)]),
  (18148582894094, [(12,0x464000118100015100041082400414000904404040c0200d000103100080a200081481000508)]),
  (73401675963920, [(3,0x4010820022880080504)]),
  (80505541304473, [(7,0x9c0000444220010820202901000a200021422000504)]),
  (91869622898074, [(3,0x411088003400020a20)]),
  (44777987711268, [(3,0x94080082880200520)]),
  (35305196671269, [(3,0x30820103080008508)]),
  (91370085884201, [(3,0x414080803400040a20)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 20 [(16,12,0x700b00b007007036c613c7c3f30748b3bf2ff2ff2ff020),(16,5,0x59d273a52749cf339e2b),(16,6,0x4714b0410430764c91c9247),(16,3,0x249669249749),(16,12,0x100100700500b001001001003001036c61d69d3f001005),(16,3,0xa592e924b2e9),(16,6,0x451410411c52c10411c1d81),(16,10,0xbfeff07001014010040100407014010040100401),(16,12,0x700700f00b00700b00b007007036c613c7c3f48b3bf2ff),(16,4,0x7997b777d9999777),(16,6,0xc70430474cb0c1043076349),(16,12,0xd69d3f001009001001001001003001003001001001001001),(16,6,0xc10c904304964b0c1043076),(16,6,0x470760490430410c3041041),(16,4,0x111111971717fb71),(16,12,0xc3f30748b3bf2ff2ff2ff01c001009001001001001007007),(16,12,0x700d00700d00700700700f00d00700f00f007007036c61),(16,12,0xd69d3f54b00d00f00700d00f00700f01700700700d00d00d),(16,12,0x70363df32f006c613c7c3f30748b3bf2ff2ff2ff55bc61),(16,5,0x4a4e939ea739def3bde7),(16,12,0xd69d3f54b3efc6100600700900900700f00701b007007007),(4,12,0xc61)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 322, 532, 1168] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 322, 532, 1168] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_322_532_1168
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_322_532_1184

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  (88004736957568, [(13,0x8018084005008201300080488020120800444400810c0020424004104400840c00110120402900040508)]),
  (39736553604355, [(13,0x3c00000e20100182000860400094400105010011280100480a00110400241210010248002900004508)]),
  (37544728370180, [(22,0x4064000118400206080401810800502200140480050091013004004900011220400480830112005044100090900014208801048000c1104010300012900100a200101440200508)]),
  (91657584289285, [(12,0x164000098800026020021440080504004120800144400210c02004048100a208001442040508)]),
  (61832851098633, [(11,0x101808001510004128010044808010c020040908010124002900020a200101441000508)]),
  (3960669281034, [(5,0x41c000205040004a400801440100508)]),
  (109560355730445, [(5,0x1001c001004420004a204001440040508)]),
  (23728693449238, [(6,0x4070000812080204420100a400042880800510)]),
  (74355233530008, [(4,0x1004140008a208001440004508)]),
  (26746011787679, [(3,0x4010500082902000508)]),
  (59066018438433, [(3,0x218800202900800510)]),
  (36069342315042, [(3,0x21050000a900010510)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 20 [(16,12,0x5005005009007036c613c7c3f48bc3f2ff2ff2ff01c29b),(16,5,0x39ca52a4a72a4e5394b1),(16,6,0x411530c10430763471c5147),(16,4,0x33313b3113113513),(16,12,0x36c613c730748bc3f2ff2ff2ff01c55bc61d69d3f003005),(16,5,0x494e52b4a72962529527),(16,6,0x145249d8f1c71451c7145145),(16,5,0x294a5495e52bca9296e5),(16,12,0x48bc3f2ff2ff2ff55bc61d69d3f00b005015005005009009),(16,12,0xc61006d3f54bc61c6100659b3dfaa732f008c613c7c3f307),(6,12,0x59b55bc61c6155bc61)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 322, 532, 1184] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 322, 532, 1184] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_322_532_1184
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_322_532_1216

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  (61685176843392, [(15,0x1001a00200620080180800450410014020804c000412400804880201208020424000308200141100210300843080040508)]),
  (4552164738307, [(21,0x118804006080021810400508004140401050084013000044a00401220020482040120280044110010a0004424020108200241210010304004090200c208002900004508)]),
  (81525193481220, [(24,0x20680010190000461000818201006040201420800502200140480050081013004004900011220400480820112004044100090900014208801048000c1104010300083080004a400101440200508)]),
  (29981841662085, [(23,0x9880002610000980820050802014100805010041300004482000512000144408011048004280801048000c11200103080040908010120083082000a4004028808405208001442040508)]),
  (75977091006727, [(11,0x21c004004a00041240400480880110800142401010820202900010a200011480008508)]),
  (88216801643529, [(11,0x101c00000e4001018100805020041240010480a0010904002900020a200101441000508)]),
  (56737222695690, [(3,0x92800012900200510)]),
  (100762521777165, [(3,0x20014020012880002508)]),
  (106111660498318, [(4,0x464000218100202880008520)]),
  (9636477511184, [(5,0x100140800450081010500022880002520)]),
  (41320879493654, [(7,0x814022004a000811080104208100a400202880800510)]),
  (91947949105304, [(7,0x40105020040c0200c200102900008a200101440004508)]),
  (88758494691620, [(3,0x101280000b080020510)]),
  (102021471666997, [(3,0x811080083082000510)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 21 [(16,12,0x7007007007007036c613c7c3f3bfc3f2ff2ff2ff01c29b),(16,5,0x39cef3a52749ce73a537),(16,6,0xc30d70c50c31f624b1c72c7),(16,3,0x6df7db6db7fb),(16,12,0x3003001001017003001001003007036c6158bd3f009005),(16,3,0xa6b2592c92ff),(16,12,0x7007017007007036c613c73073bfc3f2ff2ff2ff01c001),(16,5,0x3acf53d56759ea73aeb7),(16,6,0x1c51571451471f62cb1c72c7),(16,5,0x394a7294a52b4a7296a5),(16,12,0x5007005005017005005005007007036c6158bd3f00b005),(16,5,0x29ca5394a52e4a5394bb),(16,12,0x7007007007007036c61c3f3073bfc3f2ff2ff2ff01c005),(16,5,0x3ccf33a52749d273a533),(16,12,0x3bfc3f2ff2ff2ffc61c6158bd3f54b009011007007011007),(16,12,0xc6158bd3f54b3efc61c6100859baa732f006c613c7c3f307),(3,12,0x59b000c61)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 322, 532, 1216] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 322, 532, 1216] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_322_532_1216
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_322_532_1284

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 19 [(27,12,0xd4f000000c61c61d69d3fd4f3efc61c61008d4f3dfc6132f008c613c7c3f30748b3bfc3f2ff2ff2ff)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 322, 532, 1284] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 322, 532, 1284] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_322_532_1284
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_322_532_1288

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 17 [(23,12,0xd4f000000c61d69d3fb6b3efc61006d4f3dfaa7006c613c7c3f48b3bfc3f2ff2ff2ff)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 322, 532, 1288] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 322, 532, 1288] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_322_532_1288
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_322_532_1296

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 17 [(23,12,0xd4f000000c61d69d3fb6b3efc61006d4f3df32f006c613c730748b3bfc3f2ff2ff2ff)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 322, 532, 1296] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 322, 532, 1296] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_322_532_1296
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_322_532_1312

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  (48673577869445, [(16,0x2602001140820050100112080014440011108000c4100810c00204241001050200412100103020040908010128003200100a20)]),
  (10738693689607, [(7,0x4014400084c0100128001049010012020083200100a20)]),
  (61759836654601, [(6,0xe40000584004060404010a08003200020a20)]),
  (56960260580106, [(4,0x1050090010820403200020a20)]),
  (3032930213392, [(3,0x90440103200008a20)]),
  (44198992291223, [(3,0x1014108003200400a20)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 17 [(16,12,0x10010363dfaa732f008c61c3f30748b3bfc3f2ff2ff2ff),(16,4,0x3331311115171191),(16,12,0x58b55bc61c61008d3f54b00500500500100300b001001007),(4,12,0x55bc61c61)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 322, 532, 1312] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 322, 532, 1312] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_322_532_1312
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_322_532_2592

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 5 [(5,12,0x3dfaa732f)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 322, 532, 2592] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 322, 532, 2592] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_322_532_2592
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_322_532_2624

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 5 [(5,12,0x54b0003efc61c61)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 322, 532, 2624] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 322, 532, 2624] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_322_532_2624
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_322_532_2816

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 5 [(5,12,0x58b55bd69c61c61)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 322, 532, 2816] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 322, 532, 2816] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_322_532_2816
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_322_532_3104

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 322, 532, 3104] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 322, 532, 3104] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_322_532_3104
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_322_532_3136

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 322, 532, 3136] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 322, 532, 3136] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_322_532_3136
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_322_532_3200

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 322, 532, 3200] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 322, 532, 3200] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_322_532_3200
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_322_532_3328

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 322, 532, 3328] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 322, 532, 3328] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_322_532_3328
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_322_548_642

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  (90751368406144, [(18,0x4006100801820040540040148040050082013004004900011210004444010110804044100810c0400424004104840041100110120012820800450)]),
  (44258784852354, [(9,0x401c008006401001880080501001112040042802010300802820040450)]),
  (3991652631811, [(3,0x50140082822000450)]),
  (10190645666437, [(3,0x8014200802820040450)]),
  (27148507393414, [(4,0x10060420014080402820010450)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 34 [(64,12,0x90010010070090030010010010010030010010010010030010010010030050010363c74cd30748b3bfc3f2ff2ff2df1ff1ff2df0280df0df4ff4ff55b32f4ff54bde131f3c74cd30748b3bfc3f2ff2ff1ff1ff2df0df0df02a00f00f1ff1ff),(48,12,0x2df2df2df2df0002df2df2df2df2df2df2df32f00a2df2df2df2df31f00a2df4cd30748b3bfc3f2ff2ff2ff2df2df1ff1ff2df2df2df4ff4ff3ef32f4ff54bde1003003003001001)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 322, 548, 642] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 322, 548, 642] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_322_548_642
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_322_548_656

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  (99547461428352, [(25,0x801c0020062010018406006080801808040540040148040050082013000804820003202004444010110804044100810c00104121001044000c048200d00080304004050820012800204822001140004430)]),
  (89214560077059, [(28,0xf000003a00004e2000038404006080021810202510004140401050084013000204820601202200448080110880144100090c000241210010300014050008d004003201000b00040948000450800093010024828001140200308)]),
  (29833248805892, [(27,0x10190000461004018100045400201420800502200140480050081013004004901801208400480820112005044100090a00014208801048000c1106010302002c0024051008014204004c0040128080048200810c0040308)]),
  (65165690185221, [(23,0x9a000016400009880020520080142008050402014040014c0100111002043020010a002042090010502004048042d00010148200051081014200084c001012080c045010010c0002308)]),
  (53536786451846, [(30,0x1064000818201006040401808008508002141080050200214040085008041240800482100111080044202010c00804280041082400414080104820041110010300104050002d00040320080051040014200104a0001120841045081010c0200308),(1,0x3a00)]),
  (73879002023176, [(19,0x81c00040608008148020051000814100205020005240040448080111000143000410500083400002b00400148100051008014200104a000110c0020308)]),
  (11250996106249, [(26,0xe4000058400406080101810002520080142008050208014042005008003300010490004120210044808010c010042800050488004052000c800083040800b000101440a004c0080128002045008010c0010308)]),
  (67955928967946, [(30,0x107000011a000406100009808010520004142008050200414020044c000112080044808081110008442000910400243000090a0400420810104422040c00090120803202000c100102c00080520080144008050800813000204822001140004308)]),
  (28954002825611, [(16,0x1680200190000454000114400045020003240002448200111000842080410304003040080b0002014804005080201281000308)]),
  (89618982514062, [(19,0x20019000106200011808001540000544000150410012400084440101104008404a000c800902c0002852000213002004a0800120800845040010c1000308)]),
  (54166661979664, [(4,0x2060801010500103200002520)]),
  (63420327920531, [(12,0x8620100110800841200210140024048800c108002c0008051004014202004c00021280800430)]),
  (24273846816020, [(6,0x800700004105000114800804c08001208002430)]),
  (5757443871125, [(7,0x2188000860800114088004051000c800203040050520)]),
  (84869226504345, [(3,0x99000083202000520)]),
  (36334678336922, [(10,0xe20004150008050104010500013040800b0000814800025082101300002308)]),
  (50600218468767, [(3,0x40105040030400104a0)]),
  (29378969491745, [(3,0x20010488003040010520)]),
  (2220043050427, [(3,0x9c000101280200450)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 31 [(16,6,0x1451c51c5147145247d8f3f4),(16,8,0xdf0b0705070509050905070b05050505),(16,8,0x30903030703030707030903030736df),(16,10,0x4c3683c0300c0700c0300c030241301c0702403),(16,4,0x9555555959595559),(16,6,0xc50c31f62c915314914914b),(16,4,0x3f55753353373557),(16,12,0x50050070050050050090070368db00f003005003005003),(16,4,0x759597b755555b57),(16,6,0xc70c31c71c33c30c7d8b1c5),(16,10,0xbfc0300c0700c0300c0303c0700c0702c0300c0b),(16,12,0xf01f00d00f00f00d00f036c8fd9f3c7c3f48b3bf2ff2ff),(16,5,0x6be2d8b5ad6b5ad7bdad),(16,12,0x7007007003009003003007036d4fd9fd9f00f00d01f00d),(16,4,0x3397377933933733),(16,8,0x105070101090136dfdf280f0f030303),(16,5,0x84a10cca50942128421),(16,6,0x1475c51451c514d1f6047141),(16,5,0xc9cb32b4b3294a5294a5),(16,12,0x500100100b0010010010050050070050010090010368db),(16,10,0xefeffbfc0101c0500401004050040102c0500401),(16,12,0x500b00500500b00500500d013036d9f31f3c7c3f30748b),(16,5,0x2acb32ad65294a529577),(16,12,0x9009013009009009009009009009013036d9f32f00b013),(16,5,0x4a5a94a6734a52d4a5ad),(16,6,0x24104b0410411c71c1049076),(16,8,0x3626dfdf070101010901010b09070107),(16,4,0x3191131111711331),(16,6,0x249253d830c70410430411c9),(16,5,0x4cd294b5296b5299a529),(16,12,0x70070030010030030010368db02500900901300d00900d),(16,4,0x1131173119113111),(16,6,0x1c30c31c70cf0c31f60c31c1),(16,5,0x18ce318c6f7bc631cc63),(16,12,0xf00300f00300300f036d9fc7f3c7c3f30748b3bf2ff2ff),(16,5,0x7cdad68c6d18c6f18c6d),(16,10,0xc09024030240300c0f0dbefcbc0300c0303403),(16,5,0x48d334a4631a4631a463),(16,6,0xc10410471c10430c1d83243),(16,6,0xa030410430411c90c10c9041),(16,10,0xc1300c0300c0f0640303c0300c0f0da0f83e0f),(16,10,0xbfc0300c1300c0300c0303c0304c0f00c0304c03),(16,12,0x2250f55bd9f53152f50f54bc7f3c74dd30748b3bf2ff2ff),(16,10,0x14010040b00401004050240500405024010da9b),(16,6,0x257d8b2455c104504b245041),(16,4,0x5555555595959555),(16,12,0x3c7c3f30748b2ff2ff2ff00b00900501700500900500900b),(16,12,0x100100100101102100100101100d001036c8fea7d9fc7f),(16,5,0x8b6e1084318b4216842d),(16,11,0x601c0180500a01c0180500600c03836536092cdd5b),(16,4,0xf353533f77333533),(16,6,0x14514514f14514714514d1f6),(16,6,0xc31f63c715714d14f145145),(16,5,0x3bc631cc6338c6739c6f),(16,12,0xc7f3c7c3f3073bf2ff2ff2ff00f00300700300f00300300f),(16,12,0xd00f00f00f00d00f01f00d00f00f00d00f036c8f58bd9f),(16,12,0xd9f00f00d01700d00d00f01f00d00d00d00d00d00d00f00d),(16,12,0x300300f036d9fc7f3c7c3f48b3bf2ff2ff2ff01c8db59b),(16,4,0xfb335333b3355b35),(16,6,0x3df5c13d70760c30cb0cf2c3),(16,5,0x84317fc21884310842f),(16,12,0xc7f3c730748b3bf2ff2ff2ff01cd4fd9fd9f00f011001001),(16,12,0x500500500f00500b00500500b00500500500d00f036d9f),(16,12,0xd9fd9fc8f00b01700500b00500f00b00b005005005005005),(16,12,0x1b00f036c8fea754bc7fc3f30748b3bf2ff2ff2ff01cd4f),(16,6,0x7cf3d13cf44f3cf3cf7e33cf),(16,11,0x603c0180301e0daad80f02206c0781b01e03c0880f),(16,5,0x1cf6318e631cc631bdf5),(16,12,0xd9fc7f3c7c3f30748b3bf2ff2ff2ff00301d00301500300f),(16,12,0xd00f00f00f00d00d00f01f00d00f00f00d00f036c8f00a),(16,12,0x55bd9f01700d00d00f01100d01100d00d00d00d00d00f00d),(7,12,0xd9fd9f000c8f58b)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 322, 548, 656] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 322, 548, 656] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_322_548_656
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_322_548_704

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  (20391214687360, [(30,0x2006201001840600608080180804054004014804005008201300004484020120804044410091084004240003082010412100104400440500110120803040002c08000a840004a0800214800405082001280004490008120880045000110c1000308),(2,0x2007001001a00)]),
  (44258217048450, [(30,0x80064010018808006020801440100508040140808050104014020084c0000520200444800811044004281001082000c1408010480404110201030000c048002c800103040400a10080282002052000414208004a0200124200048220010c2000308),(2,0x1007000201a00)]),
  (1253629854979, [(28,0xf000011880400608002181000251000414040105008401300220482060120220044808011088014410801090080420800904800141110010300094051200c8000428401025200011423000490400120a0004500210c40200308)]),
  (91405899961348, [(27,0x10190000461004018108005202001440080508200140880050120014020404c00011210400482100120208044801411040024280401090001420800304410040c0011014008284005051008014201004a00801240240308)]),
  (106947663668741, [(27,0x41a00001640000988000260200814802005080201410080501000530001048210011102004411001050004412000304440040c0801012000b020200a08210148200051081014208004a0010120804045010010c0100308)]),
  (97517251571078, [(30,0x106400081820100604040180800850800214108005020021404008500a00120840044400051080204280041082200412004104440040c0100c8000430200a0a10004282080051040014200104a0200124011048210411420004301000c40200308),(1,0x3a00)]),
  (22210545320200, [(23,0x281c00080610080180800254008014404004841801202040448080111010044100030a00104140020c800202840004a08400148100051008014200104a000112400044302000c40020308)]),
  (81619765431305, [(16,0x407000003900001610004121001048084011202004240801014200404a000c800083040002c0800112810004820081140010308)]),
  (58942721956618, [(9,0x41c0002050400090128003200002a1000228201005201001440400450)]),
  (28936822956427, [(22,0x1680200190004061000098100045400021480004508001141000450200052080024480801090008420800304401040c08010144003040002a0802014804005080201280400310)]),
  (32581815147150, [(21,0x101840004608002181000154000054400015010003202200448010110401042800410902003201000c100023020400a0800214802004a080012082404500110c40040308)]),
  (54624234832787, [(17,0x218808005009001108002424002104800840500090122003040400c08100282008051004014200084a004012404004820401140500310)]),
  (67414713977364, [(9,0x344004050200112021004280040c0800114804004820081141000430)]),
  (29396943874453, [(16,0x86200021808040520001140810048420010144003200080c104003020008a100202820010510200142008045004410c0008310)]),
  (89267273179289, [(4,0xc048020c808001481000310)]),
  (38299385309468, [(6,0x200604100105000830220005200041208002310)]),
  (23887308661028, [(3,0x8010501003040002310)]),
  (26402283985193, [(4,0x400604040109000110c0100310)]),
  (14578402582831, [(3,0x90900803200020430)]),
  (27789993316403, [(3,0x40101200110c2000310)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 32 [(16,6,0xc30430c1043041041d8f3f4),(16,8,0xdf0103090101010b0101010d03030101),(16,8,0x101050501050b0101010105010136df),(16,10,0x43683c05024090040100405004010040902c05),(16,2,0xfd7df75d),(16,6,0x410c10760431c1041141045),(16,4,0x7117933113313113),(16,10,0x1c070240901c0701c090da9b00c0301c0300401),(16,4,0x97b7977777777777),(16,6,0xc10c30410c1043041d8d247),(16,10,0xbfc0100c0900401004050040100c0900c0300401),(16,12,0x30010010030010010030010010363c7c3f3bfc3f2ff2ff),(16,4,0x11111133b3310313),(16,6,0x3cf0492c1049001241076047),(16,6,0x7624904104b041549249041),(16,2,0xf5f7d75d),(16,12,0xf03459bd4fd9fd9f00300f001001001001001001003003),(16,6,0x2cb34d2cd2e32cd2cb6e7d8f),(16,8,0x36dfdf0d0b0b1b0d0b230b0d1b0d1b0b),(16,5,0x594a5294a5594a5294b7),(16,6,0x145157d852cb1551452d56cb),(16,5,0x5d4ab5aca5294a5597e5),(16,6,0x2c5345145157d852cb155145),(16,4,0x5d55bd5bb5555555),(16,6,0x34d2cd4cb34b2cb4d7d852cb),(16,10,0xa6c0d02c0b05c0d02c1302c0d0340b02c0b02c0b),(16,6,0x1451451452c514d1451455f6),(16,6,0x14577614b2c534514b6c52cb),(16,5,0x99673294a5295a52b4a5),(16,12,0xc7f3c73073bfc3f2ff2ff2ff00501301300500d00500500d),(16,6,0x2cb5552d52d52df2cb2d75f6),(16,6,0x4d35f62cb5d52d555b54b2cb),(16,6,0x5534d55d35535d55534e15d3),(16,12,0x500500500501d036d9fd9f01301301701301501b013013),(16,4,0xd5bbb5555555b55d),(16,11,0x2004008361be37c1300f01f66c0580b01a0140280b),(16,5,0xe463084231842318461),(16,10,0x40300c01004010da9b0040100c010040102c01),(16,4,0x1b11d311113d1331),(16,12,0x32f58bde131f3c7c3f3073bfc3f2ff2ff001001003001001),(16,12,0xb00300300b00b00300302500300300300301b003036d9f),(16,11,0x1be37ecd8030060340580b0060340680300600c0180d),(16,6,0x4114504114b041045041da6),(16,6,0x3c9d8504b0410450412cb141),(16,4,0xb9b9f9ff9b9fb999),(16,10,0x14010140100436a6c0f024090240f02c1502415),(16,4,0x5119511115515b11),(16,6,0x155041041141076141241041),(16,5,0x48421284392842109421),(16,12,0x10010010090010010363c7c3f3073bfc3f2ff2ff005001),(16,5,0x584295a4210d6a10a561),(16,12,0x500500500500500f0363ef32f58bde1011009001001001),(16,5,0x5d56b294af294ab29565),(16,11,0x2004018010020d907a0f41e0a2cd80b01603c02805),(16,4,0x5139331113113313),(16,12,0x10363c74dd3073bfc3f2ff2ff2ff001001003001001001),(16,2,0xf5f5f75d),(16,6,0x410c107604304104b0430c9),(16,4,0x133b331133113313),(16,11,0x16004048010020240080106d43c0080300200400801),(16,5,0x8561aa5290842f78429),(16,6,0xc10430c10c1043041d81241),(16,11,0xbde004018010020040080100600c0180300200400803),(16,11,0xa0040180300200c018010060040083653608a87d5b),(16,3,0x259269ad924b),(16,6,0x410430410c30430410c1076),(16,10,0xefeffbfeff0040100c0100401014010140300c01),(16,12,0x1001003003001003001001003001001036c7f3c7c3f307),(16,3,0x2c924d6d925b),(16,12,0x100100300300100300100103629b02259bd9fd9fc8f58b),(16,4,0x3117179311113d13),(16,6,0x1c72c71c72491c71c9d83043),(16,10,0xbfc0d024070240702c070240701c0701c0701c07),(16,12,0x30010010030010010030010010363c7c3f307c3f2ff2ff),(16,4,0x311b1d9331113311),(16,6,0xc30410c10430410c10760c3),(16,11,0x6d62c068030060040080100201c0580300600400801),(16,4,0x111ff11911911911),(16,6,0x43041d81249041541549241),(16,5,0xa8c61084231842308461),(16,12,0x3bfc3f2ff2ff2ff01c29b59b55b001003003001001001001),(16,12,0x300d0010030030010010030000010030010010363c7c3f),(16,6,0x7604304104b0430c90c1041),(16,3,0x64974b64b659),(16,11,0x200c0080106d62c008030020040080100200c0180b),(16,5,0x18c61084239846308463),(16,12,0x3bfc3f2ff2ff2ff01cd4fd9fd9f001003001001001001001),(16,10,0x340d02c0902c1702c09024090241702436f1f07),(16,6,0x47634924d2cb24d24b24b25b),(16,4,0x777777b7777db777),(16,12,0x1cd4fd9fd9fc8f58b00d00701b00700b00b007007007007),(16,12,0x1001003001001003001001036c3f3073bfc3f2ff2ff2ff),(16,5,0x86611a4630842308463),(16,6,0x410c30410c1043041d810c1),(16,11,0xb1600401801002004008010060440180300200400803),(16,6,0x41641049641049041241076),(16,6,0xc107604904105f059249041),(16,2,0xf55d7d75),(16,11,0x600c0180300a00c1b55b00200c0080100200400803),(16,5,0x18e2318cad28da518ca3),(16,12,0x31f31f00a3c7c3f3073bfc3f2ff2ff2ff00300300d005005),(16,12,0x5003003003003003005003036d9fab732f00a59bc7fd9f),(16,4,0x3d33b3333533b533),(11,12,0x59b000d9fd9f00000058b59b00300d005)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 322, 548, 704] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 322, 548, 704] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_322_548_704
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_322_548_776

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  (99556051362944, [(25,0x801c00200620100184060060808018080405400401480400500820121000844800111100204301001090010412100104400440500110120803400200c10000b020002a1020012800044902001140004430)]),
  (90928904397313, [(23,0x2001900200610001182004060420014800205080003408001490002112000244108010c0400424004108220041400090444004050200c08020284020252001014402004c0a001280800430)]),
  (76020420543875, [(25,0x3c00000e800801900004e2000038400086040801808202510004140801050100414021004a004012020014410801090002412000904440040c00050140023400010a1004094800024c0c001242000450)]),
  (47425432228868, [(18,0x206200011500080508200140480050080092804004901001202002428000908220041204010300023400020a1000414404004c00401280200490)]),
  (5227810432517, [(21,0x9a00001640000982002052008014200805040201404400484100111020044100810c0800428001104840040c08010120203400004c0821014820005102001280040450)]),
  (71128972504454, [(16,0x10068004018101006020021420008504002140401049000810a00104209001050000b4000a0a1020014408004900041142000430)]),
  (39871449858312, [(12,0x20700010182020051010012404004840041110000c28004105000428410005204001440200490)]),
  (28843207298057, [(20,0xe40000584004060800094800204a00041240010484004120240044108010c01004282001090080412080103020040508010120083040002c080801480020450)]),
  (14972977486730, [(24,0x107000011a001006400401840020604000980801054002014080024a008011200204440009104400420810104802040c0081014002404a000c100023020002a1004014802005100081300400450)]),
  (99322747003275, [(14,0x168020019000045100011408000c900801210000c300021082000c11004103040030400805200201280040490)]),
  (711317337101, [(14,0x162000118400085020009280004490000920208044800411042004050002c1000230200405208009280200450)]),
  (44572558330382, [(15,0x418800046040009404000c900003202010428002109001042080090444003040008c0800a14820004c00881280040450)]),
  (106943253667344, [(15,0x818202006021001500800508100140440050080212100404140101012002302000252000113000024a00801242000450)]),
  (49195395417363, [(15,0x21880008608200144080050820014020014a0001120240044100210a000841200090120203400100c100101300800430)]),
  (50670044728596, [(16,0x8007000005a000086020005500040d10010140804050102011100104140004d00000b020010a1040014400804c00021280002430)]),
  (32445262763286, [(3,0x101c000021281000450)]),
  (20705452501276, [(3,0x94400083022000520)]),
  (65995662991775, [(4,0x1004841000c1008014400084c0)]),
  (11668706144808, [(4,0xc141000c1002014800804a0)]),
  (26401743520041, [(7,0x5402100484010105000430410005202041300004430)]),
  (45656360256426, [(6,0x15040010c08800284020052010013008004a0)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 30 [(16,10,0xc1b00c030741b00c0306c3683cdf37c2603c0f),(16,6,0xdb0c30dd74375b6c39db0dd),(16,12,0xd4fd9f32fd3fd9fde13c7c3f48b3bfc3f2ff2ff8db01d01d),(16,6,0x2c16c105b04b04b2c1041076),(16,10,0x83c2437cdf02c010040102c010041b0740b0041b),(16,6,0x5552555492495d7257255276),(16,12,0x50090368db01f009009015015009017019019015009019),(16,5,0x294a57a4a92a525894a5),(16,12,0x3c7c3f48b3bfc3f2ff2ff005005005005005009005005009),(16,12,0x100900100b001001005001001036d4f3ef32fd3fd9fde1),(16,4,0x1151195515b15115),(16,12,0x501300d01300d0050050050050190368db02020f005001),(16,4,0x5555d5555555dd5d),(16,12,0x700b0010010050010010363c7c3f48b3bf2ff2ff2ff005),(16,4,0x1115b55157511517),(16,12,0xb001001005001001036d9fd9fc8fd3fd9f001005001001),(16,4,0x15b5515715115177),(16,10,0xc0300c0700c0700c090da9b080050040100405),(16,5,0x38c63ef46739c6938c63),(16,12,0x10010070010010363c7c3f48bc3f2ff2ff2ff01d009003),(16,6,0x5da431c11c31c10430410c3),(16,12,0x3003000001009001001036d3fd9f01d003007001001001),(16,5,0x8c3d4a435186a108c21),(16,6,0x550414e50414c1076243541),(16,5,0x9cea1084339dc359cea1),(16,11,0x600c0380300600c0380300e00c0883653608acdd5b),(16,6,0x4510c70c30d10c31c71c38c7),(16,6,0x1436454435c30c3143143476),(16,12,0xc3f2ff2ff2ff011005003005003003003005029005005005),(16,12,0x30110030070030030030050030050030110363c7c3f3bf),(16,12,0xd9f011003007003003005007003029003005005005003005),(16,12,0x19017011011011017017011019000017011011011036d3f),(16,6,0x451d91457459451669659457),(16,6,0x5db4578d74514575d19d15d1),(16,12,0x2ff2ff2ff01c8db59bd9f01101101701101b01101101b011),(16,12,0x30030070030030030070030070030110363c748b3bfc3f),(16,4,0xd3733b3d33777373),(16,12,0x11036c3f48b3bfc3f2ff2ff2ff01cd4fd9fd9fc8fd3fd9f),(16,4,0x55535d33d3335353),(16,12,0x9003009036d3f54b005003005003003005003005029003),(16,5,0x4a72f1a5e918d2318c03),(16,6,0x4653d33cf3f62435430c30e1),(16,6,0x3d13d34579cf3cf3d13cf3cf),(16,12,0x32f00a3c7c3f48b3bfc3f2ff2ff2ffd4f55b01100f01500f),(16,12,0x100500100700100700b001001005001001036d4fd9fab7),(16,12,0xd9f00100100100100100500700b005005001005007005001),(7,12,0xd4fd9fd9f000000d3f)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 322, 548, 776] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 322, 548, 776] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_322_548_776
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_322_548_784

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  (38361356813440, [(26,0x2007001001a002006201001840200608080180804054004014804005009001240000c8090091080204301001090010412100504400440500030120803400002c08002148004050800212800204820011140004430)]),
  (29356236460545, [(25,0x2001900200610001182004060400814200025010005240008448000310800244108010c04004240041082002411200103040040520010120023400200c0828014802004c020012820004908021208008430)]),
  (58428234499459, [(26,0xf000003a002006400013880000e100021810200602080944001050100414020044a002012024004482005104004424000904800241110010300014050008d0004094800045080009303000490000920a000450)]),
  (38869859996676, [(18,0x4064000118401006042001408800501000928040048200411040024280005082000c14080104810040c0008d0008014204004c00401280200490)]),
  (74064858228229, [(19,0x590000260402014402005080201404010482080310480042800810820044121001030000b400002c08210148204050820012800404820121140400430)]),
  (79925065526662, [(30,0x1064000818201006020021420008504200140800850100214020804a00041240800482000510804044102010c002042810010900104209001050200412080104402040c0101014000b400100c80004302100050804012401004820041142000430),(1,0x3a00)]),
  (57283248489224, [(10,0x2050200032800404480801012008340120050800412802004902001140004430)]),
  (81730560958859, [(19,0x5a00040640010184000454000214800045100011408000c9000052080024481001104000c300021082000c11004103040030400805200201280040490)]),
  (11551512832526, [(25,0x11a00004640004188004061000118100015100005404000ca00081208800448010110400842400410820024110101030100404a000c802003040008c0800a14820004c008812800084900801141000430)]),
  (21181313146384, [(14,0x20060210015004005008021240200480a0010a004041408010140103200008c0800094800024a00801242000450)]),
  (98728466586130, [(15,0x818201005080003410800500804124001048081010a000841200030148003200004c0824014800024c00041208800430)]),
  (81012513964947, [(21,0x21900008620002182080050420014020014a00005208008448020110840044100210a00024240021082008412010103000840500090122003040400c0804014200084a0)]),
  (19963916340500, [(11,0x582000860200055000485020201108010302000452020014200804c00081140002430)]),
  (102461411500441, [(13,0x41c00008540020124000444208010c00404140003012048320200052080014201004c00401208004430)]),
  (109976128102815, [(13,0x2001820000e020041500100504000520204042810110504003040400c0800414800084c00041280010430)]),
  (62561639432738, [(5,0x34200085040100c0820814200084c0)]),
  (6295122682148, [(8,0x25020401108000c120800c8010030400205200009208200430)]),
  (61586115598633, [(11,0x1011420001500800520240044210010c08004110401014080304200052080014200104c0)]),
  (90283050771756, [(5,0x2184000260200412400103042000508)]),
  (55127257065901, [(4,0x200490000304808030401004c0)]),
  (92512153469230, [(5,0x1001480000d0100050500403040400508)]),
  (13835209578551, [(3,0x801a000803040002508)]),
  (66599193349061, [(3,0x54400023040002508)]),
  (58871386323533, [(3,0x80140800230400204c0)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 30 [(16,8,0x1030109010b0101010136dfdf280f0f),(16,6,0x4304104304126124b049043),(16,6,0xd15430c35430dd5430c3d81),(16,12,0x10368db01b011003011003003003019019019011015011),(16,4,0x91b191d91919b911),(16,12,0x30748b3bfc3f2ff2ff001001009001001001009001001009),(16,12,0xb00b00b00b00b00b00b00b011036d9f32fd3fd9f31f3c7),(16,6,0x44b44b6d184b2cb2cb5512cb),(16,6,0x4d0490490492c10410762cb),(16,8,0xdfdf01010101090101090d09010b0109),(16,6,0x49045045049041045041da6),(16,6,0x41d8104504104504124b145),(16,4,0xd91d191d19119119),(16,12,0x50010050010010368db001001009001001001009001001),(16,4,0x5119515191551919),(16,6,0x49049041141076041141041),(16,5,0x2842128439284a148425),(16,12,0x110363ef32fd3fd9fc7f3c730748b3bfc3f2ff2ff001001),(16,5,0x5ad6b9c56b5ad6b5ad6b),(16,6,0x411410762cb44b44b4cb2cb),(16,4,0x19b5151915151919),(16,10,0x6c0100403004010da0f83c26004010040101401),(16,6,0x430455610c50490410c1241),(16,12,0x50f54bc7f3c730748b3bf5112ff2ff2ff001001003001001),(16,6,0x4904304304904b0410c1076),(16,12,0x50f55bd9f53100100300100100100300100900300b00300b),(16,12,0xb00500500500b00b00b00b00500500500500d0368db022),(16,6,0x47614514514b14514b14514b),(16,5,0x194a3794631cc7328ca3),(16,11,0x60f22ddfaff5febfc02805006014018030060140280f),(16,12,0x700300700500300500300d036d9fd9fc8fd3fd9fc7f3c7),(16,3,0x6ed7edafd6eb),(16,10,0x1c010040701c0700407004010da9b0800501403),(16,5,0x9c2109c29b9c2709c2d),(16,12,0x1003001001036d3fd9fc7f3c730748bc3f2ff2ff2ff001),(16,5,0x4dc61885211846108e61),(16,6,0x44f7573cf5d1d810c10410c1),(16,5,0x7dfaf7be378bdfd7ddef),(16,11,0xa01c0380500a0140281b06ca6c1159bab603c07811),(16,5,0x29f252ffe529767294a7),(16,6,0x1430d50c37450c30c3d9b145),(16,10,0xbfc1b014030140300c030141d064030140500c11),(16,12,0x1d015011011015011036d3fd9fc7f3c73073bfc3f2ff2ff),(16,5,0x8e6bf8d6358d6398d631),(16,6,0x45d4517674518d1d91451455),(16,6,0x45145d75d8ef46346745d463),(16,12,0x36d3fd9fc7f3c748b3bfc3f2ff2ff2ff01c8db59bd9f011),(16,6,0x5e55e35d78d75d7a578d75d7),(16,12,0x2ff01cd4fd9fd9f02b01701702501702502902d023029017),(16,12,0x13001001003001001036d3f54bc7f30748b3bfc3f2ff2ff),(16,5,0x1853518621484230a423),(16,6,0x3dd44f7613cf8d1d810c1041),(16,6,0x3d13dd74f3cf46344f3dd84f),(16,11,0x2606c0881b0260440881302a044088130220daad80f),(16,10,0xbfeff044110441504413044150841104c1104c11),(15,12,0xd9fd9f000000d3fd9fc7f3c730748b3bfc3f2ff)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 322, 548, 784] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 322, 548, 784] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_322_548_784
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_322_548_1072

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  (88376079038850, [(20,0x1007000201a00400620200182080060202014041005008021300080444008110420043010010a008042402010822004120101044000c048200b0000414200404c0)]),
  (47425434719236, [(11,0x10190000461004018100044a010012400044841001208400480801101408014204004c0)]),
  (80559389836805, [(3,0x2105001014200084c0)]),
  (13414452265224, [(12,0x806100801440000ca01001240400484080120820048080091200024440041050100ac00200508)]),
  (2268651080980, [(3,0x410140202c00800508)]),
  (32798557841813, [(6,0x2060401014800204480100b000c014200044c0)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 23 [(24,12,0x3629b02050f55b32f50f50f54bde131f3c74dd30748b3bfc3f2ff2ff20f20f0240df0df),(24,4,0x1313111133333b1111151131),(24,12,0x48b3bfc3f2ff2ff01c8db59b32f58be9fd9fde131f3c7c3f3073bfc3f2ff2ff001001003),(24,12,0x7007007007007007007001001001001001007001001009001036d3fd9fde131f3c7c3f),(24,12,0x6d9fde131f3c7c3f30748b3bfc3f2ff2ffd4fd9f00100100700100b00100b007001001),(11,12,0xd9f32f58b55b32f00659bb7b32f)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 322, 548, 1072] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 322, 548, 1072] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_322_548_1072
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_322_548_1104

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  (11663840093312, [(27,0x801c00400680080188020061008018202006040801808040540040148040050082013004004900201210080482010111040244200810c0400424004104840041100110140803400004a0800214800405080021280020482)]),
  (44395613206914, [(15,0x4014201005020201404004448008110440042810010820804120201030000c048800d00080282002052000414200804a0)]),
  (111204792632707, [(9,0x80190020050200414041004a0020120200144110010300401480002482)]),
  (47425434981380, [(5,0x1019000044a0100120208014201004a0)]),
  (45375017756165, [(10,0x16400801420080501000310480042810010301004048200a088001420008482)]),
  (27148507393414, [(7,0x41900800502020128004028208005081001280100482)]),
  (54263908799495, [(25,0x21c004006800009880800608020142010050100213004004a000412404004840101202080448080110800243002010a0001424000908201041200030140084048100c800102c0000452000414201004a0)]),
  (37501827812361, [(11,0x3900001610020140820050088012081004280801030200404a000c800401481400482)]),
  (85341721664394, [(9,0x81810002602008111000244100810300803200040b000401480100508)]),
  (99303287726475, [(9,0x10184000852000032400804820009120000c111000b00000a820400508)]),
  (77125140198413, [(6,0x2480820112004028200025080009281000482)]),
  (45638521068174, [(6,0x464000032800024112000c801002820008520)]),
  (106943253437968, [(4,0x2004808004d00000a820002520)]),
  (18795988164761, [(3,0x414021002c01000508)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 22 [(16,10,0x1401004050040f00401004050040f0da0f83c26),(16,10,0xbfc0100405004010040100405014010140100401),(16,12,0x10090010010010090010090363c74dd30748b3bfc3f2ff),(16,5,0x84214ad2158435a8429),(16,12,0x300100303629b02050f3ef32f50f50f54bde1001009001),(16,4,0x31171117d1311331),(16,12,0x363c7c3f30748bc3f2ff2ff001001007001001001001001),(16,5,0x58435184230846108c23),(16,12,0x32fea7e9fd9fde100100b001001001001001003003001001),(16,12,0x10030010030363c7c3f48b3bfc3f2ff2ff01c8db59b),(16,5,0x8c610ac21acc2308c23),(16,12,0xd00d01301100d00d036d3fd9fde1001009001001001001),(16,5,0x8cdaddb66d9b5b18b5ad),(16,12,0x36c3f30748b3bfc3f2ff2ff01cd4f3ef00d00d01300d011),(16,5,0xb8439084611846108c23),(16,12,0x32fea7e9f54bde1001017001001001001001003003001001),(16,6,0x34f35135134d34d3573cd376),(16,12,0x3bfc3f2ff2ff00d00f00f00d01101100f00d00f00d00d00d),(16,12,0x3001003001001003001003036c7f31f0063c7c3f30748b),(16,12,0x1001003003003001fa0fa0001001019003001001003001),(16,12,0x3ef32f58b3ef32f00659b3ef32f006d9fde1001001001),(1,0,0x0)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 322, 548, 1104] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 322, 548, 1104] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_322_548_1104
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_322_548_1154

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  (108383659840001, [(17,0x20019000406100011820040604000340800250100213000014900021108200430100109020041120010304004050200c080022820202520)]),
  (5651674269059, [(21,0x3a002006400003840200602000944001050104013001004a00081208080480880110880044110010a0200424000904800241110010300014050010c080042840100520)]),
  (41350477191946, [(20,0x107000011a001006400101840002602008141008050200213000024a00081210020444002110800244108010a020040c00090128003040008c08000a840180520)]),
  (62163907513742, [(8,0x106200003280000c80810110420042800210121002820008520)]),
  (109004840050960, [(8,0x100620080141004048408011100404140800c08000a820002520)]),
  (37478715507988, [(7,0x2001c00000d100041050000c120400a100012820004520)]),
  (10705246202645, [(10,0x86200021820020482040120202043000090488004050010c100022840040520)]),
  (103030813907478, [(7,0x10140400449000210900024110400c100022840200520)]),
  (55412655130907, [(3,0x11440000b040800520)]),
  (26401747179817, [(3,0x1010500803040400520)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 23 [(16,12,0x10010070364dd30748b3bfc3f2ff2ff2ff02020f20f20f),(16,4,0x11171979171719b1),(16,6,0xcb0c30c31762c11c10412c9),(16,4,0xd3355333f33533d3),(16,11,0x6004048030020040080506d43e87d4b00a00c06803),(16,3,0x24ba4b35ba59),(16,6,0x14514d14f4cd3c5345d83049),(16,11,0xab60140280d00a0340281100a03c0280501e0140680d),(16,12,0x32f00850f55b31f31f0083c74dd30748b3bfc3f2ff2ff2ff),(11,12,0x50f55bd9f00000050f50f54b50f55b5f1)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 322, 548, 1154] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 322, 548, 1154] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_322_548_1154
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_322_548_1168

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  (64365194888320, [(27,0x801c0020062010018402006081001810200602002142040050082013004204a010012404004840011110040442010110402043010010a04004140041048400411002103000140500110120203400080b00000a840040508)]),
  (44258175105410, [(22,0x8007002001900400620200180820051004014080805010401402004448008110420043000110a04004208801050200412010104400440c00030122003400400a100081482010508)]),
  (102408699610499, [(13,0x384020051004013001004a00081208080480880111020044200050140023400010a100009480004508)]),
  (74987103682824, [(8,0x1510040140420048208012020404480011048000ac01000508)]),
  (46546188870027, [(3,0x210820202c00400508)]),
  (106250550084642, [(3,0x4012400042841000520)]),
  (39735620600110, [(3,0x218200012840400520)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 20 [(16,12,0x3001001001001036c7f3c7c3f48b3bf2ff2ff2ff01c8db),(16,3,0x65924dac9259),(16,12,0x9001007001001001001036d3fd9f001003001001001001),(16,3,0x279e493ff249),(16,12,0x36c7fc3f30748b3bf2ff2ff2ff01cd9fd9f001001001001),(16,4,0x5b55553333333353),(16,12,0x55bc8fea7e9f54b00300300300500d003003003003003005),(16,12,0x1001036d9fab732f008c7f3c7c3f30748b3bf2ff2ff2ff),(16,3,0x24dac924b249),(16,12,0x659bb7bd9fc8f008d9f001001001001005001003003001),(7,12,0xd9fd9fc8f55bd9fc8f)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 322, 548, 1168] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 322, 548, 1168] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_322_548_1168
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_322_548_1184

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  (90759958340736, [(19,0x1001a00400610100182020060210014020804c01001240080484020120800444400810c0400424100104400440500110120023040002a100012820040508)]),
  (40836065232259, [(13,0x3c00200640000388000251000414041004a00201202800441000904840040c0010a100082820004508)]),
  (65017620894724, [(21,0x101900004610200140880050120014020404c000112804004901001208400480820112001044104010900014208801048000c1104010300044050020a100141441200508)]),
  (62332879515014, [(24,0x1064004018800206080401810100602002141080050200214040085008201280010490100121000144208010c04004240041082400414080104804041110010300282840100a082001441000508)]),
  (83783330660616, [(15,0x281c00200620020184020051000032804004808101120100441004105004040c0010c100202840400a084001440200508)]),
  (64031874354185, [(4,0xe4002010480083041000508)]),
  (6166134987530, [(6,0x40042080090128003040002a100801440080508)]),
  (709174342669, [(4,0x1004c020010120402821000510)]),
  (19439862809491, [(3,0x210141002820080510)]),
  (87974397810985, [(3,0x10014040803042000508)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 20 [(16,12,0x70000010030010010363c7c3f48bc3f2ff2ff2ff01c29b),(16,4,0x7373113113913117),(16,6,0xc10451c3043041d830c3041),(16,3,0x6c92fb2592e9),(16,12,0x100900100100d00900b001009001001036ea7d3fd9f003),(16,5,0xad21085330852108529),(16,12,0x700700700701100f0363c730748bc3f2ff2ff2ff01c55b),(16,4,0x79777f7779979777),(16,6,0x1471451c514514dd891c7247),(16,4,0x5757795555555557),(16,12,0x31f0063c7c3f30748bc3f2ff2ff2ff55bc8fea7e9fd9f009),(13,12,0x59b55b000000ea7e9fd9f59b55b32f00659b55b)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 322, 548, 1184] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 322, 548, 1184] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_322_548_1184
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_322_548_1216

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  (64433956109440, [(27,0x801c0040068008018804006100801820200602002142000450410014020804c01001240080484020120804044810011080414411001090000c20804104840041100210300044050200c10000a840004a080011440040508)]),
  (44395705776514, [(23,0x401c00080680100188080060820018081005020201404100500800520202044100030904004208003050280412010104408040c00030120203020040a1008028200205204001440010508)]),
  (5651676366211, [(13,0x80190020061000218101004c00401280020482080110840042800050142003020010a100401480004508)]),
  (82609806939140, [(5,0x1019000044a000090a00082840010510)]),
  (18986733446661, [(10,0x164002014100104c010011108004280002c0808028208405208001440040508)]),
  (18369678126470, [(5,0x401810000ca00100a080401441000508)]),
  (90415824899081, [(8,0xe40004121001048084010a008041208010120083041000508)]),
  (58942688402186, [(18,0x4680040190004061000098080805020005280020484008111000844200091044004208081030002404a000c100023020002a100401480800508)]),
  (107211172125326, [(12,0x462000118400086040005404000ca0008120801042800410900024111000c101002820008520)]),
  (10186233325072, [(12,0x2060810014020084c00021240040484080120204041408010140043040008c08000a820002520)]),
  (15103292647829, [(7,0x8141040044200090480203040008a100202820010520)]),
  (45386392986, [(4,0x8050100090500013040010508)]),
  (18202646774818, [(3,0x4012400042841000520)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 21 [(16,12,0x30000010010010030363c7c3f3bfc3f2ff2ff2ff01c29b),(16,4,0xb11311b113191911),(16,6,0x450410c3041043d81241041),(16,4,0x511111131151131f),(16,12,0xf00100d00100101700d00100100100d03658bd3fd9f001),(16,5,0xb42108437085e1685a1),(16,12,0x30010010010010030363c73073bfc3f2ff2ff2ff01cd9f),(16,4,0xb13311b113111911),(16,6,0x470410c1041043d81241041),(16,3,0xe4925b2792c9),(16,12,0x3036c3f3073bfc3f2ff2ff2ff01cd9fc8f58be9fd9f001),(16,5,0x4c6731a6a348c6318c73),(16,6,0xc30c50f60c90d10d12430c3),(16,5,0xa8c63297251bca328c63),(16,12,0x300300300300500303658be9f54b003005003005003003),(16,5,0x2a4632966f28d2f19463),(16,6,0x3d144f4d544f4cfd832433c3),(16,5,0x7c5f37be339be6f8cdef),(16,12,0xab732f00659b31f31f0063c7c3f3073bfc3f2ff2ff2ff00f),(8,12,0x59bd9f00000058be9fd9f59b)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 322, 548, 1216] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 322, 548, 1216] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_322_548_1216
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_322_548_1288

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  (46779493229696, [(15,0x8018802006080801808100520000340208048200111100204301001090400412100104400440500110120803041000b00)]),
  (67749535619978, [(8,0x1006100005280200448000910440042080810308003040040b00)]),
  (81711233081739, [(6,0xd100011420000c9008012104003040080b00)]),
  (812077167629, [(4,0x80048081010a00023040010b00)]),
  (591284668942, [(3,0x94044003040040b00)]),
  (27523529860506, [(3,0x4010500013040800b00)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 17 [(24,12,0x3001001036008d3fd9fd4fd9fab7006c7fd9f31f31f0083c7c3f48b3bfc3f2ff2ff2ff),(24,4,0x131115591355173131713b11),(7,12,0xd4fd9fd9f00058b55bd9f)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 322, 548, 1288] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 322, 548, 1288] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_322_548_1288
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_322_548_1296

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 17 [(31,12,0xd4fd9fd9fc8f58b55bd9fc8f008b7bd9fc8f006d9fd4fd9fab732f008c7fd9f31f0063c730748b3bfc3f2ff2ff2ff)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 322, 548, 1296] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 322, 548, 1296] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_322_548_1296
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_322_548_1312

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  (61589330429187, [(21,0x1001820002510008140801050100414021004c004012800204820201202008444080110800144108010900084140009048002411100103000140500210124203200010a10)]),
  (18352498257286, [(9,0x41900100602002141001049002010c002042800410820403200008a10)]),
  (58953395936010, [(3,0x4018400803200100a10)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 17 [(16,12,0x3655b32f006c7f55b31f006c3f30748b3bfc3f2ff2ff2ff),(16,2,0xd55f7555),(16,12,0xea7e9f54b003005001003001003001001001001001),(2,11,0x55b)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 322, 548, 1312] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 322, 548, 1312] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_322_548_1312
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_322_548_2568

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 5 [(5,12,0xc7fd9f31f31f)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 322, 548, 2568] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 322, 548, 2568] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_322_548_2568
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_322_548_2576

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 5 [(5,12,0xd9fab732f)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 322, 548, 2576] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 322, 548, 2576] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_322_548_2576
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_322_548_2688

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 5 [(5,12,0x59bb7bd9f000c8f)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 322, 548, 2688] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 322, 548, 2688] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_322_548_2688
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_322_548_2816

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 5 [(5,12,0x58b55bd9f000000)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 322, 548, 2816] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 322, 548, 2816] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_322_548_2816
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_322_548_3080

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 322, 548, 3080] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 322, 548, 3080] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_322_548_3080
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_322_548_3088

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 322, 548, 3088] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 322, 548, 3088] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_322_548_3088
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_322_548_3200

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 322, 548, 3200] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 322, 548, 3200] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_322_548_3200
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_322_548_3328

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 322, 548, 3328] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 322, 548, 3328] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_322_548_3328
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_322_560_580

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  (29552651058562, [(30,0x1007000201a0000460820018081005400401480200510040141010050202014041005008021300001480801112002044108010c040042802010502004120003014000c048800d001002c00400a8000414200404c0a0012808004900101120002308)]),
  (1803117528451, [(26,0xf000801a0020064000038800086040809440010508004140401050084013001004a00081208080480a00110800144100110c020042400090480014050008d002002c02080a8000114210004900011120200308)]),
  (65165421749765, [(27,0x9a000016400009880002602008148020050802014040104c00041208400444000310402043020010a0020420900105000441200030142004048082d00000b040004a80800144204050800213000404500221121000308)]),
  (50788007390598, [(30,0x10640008182010060404018080085080021410800502002140400850080053000804a00005120400444000510800144102010c0020428100109001042090010502004120002d000403200080a80200144100050820012400104505001120600308),(1,0x3a00)]),
  (70580466955528, [(27,0x281c000026400101820002540008148020051000093006004821001202040448080911010044100030c0200428004105000441201010240083400008c101002c00080a80400144120050800412802004902001120020308)]),
  (41487565851657, [(24,0x16100101820040604020140800250108014020204a008012080104808401120800424040102480040508010122003402000c800083040800b000022a0004051020013002004900201120010308)]),
  (35516712853899, [(15,0x5a0080064001018400026040011500004508001140800842088010124003040080b0002012800404900011121000308)]),
  (5107153744909, [(23,0x1001c000026801005880004610008148002050802052800024808201120200444040110810044100050a08004048002c100012c0100051000094220024a080012402004500011120004308)]),
  (10452001499662, [(16,0x464000118400015400009404020482002109001042080810482004092000c802003040040b004002a002204a00801140020308)]),
  (62398000324112, [(18,0x100620000984002060808018084005400005408400500880120220044408010240404048004d000403200002b0000113020004500041120400308)]),
  (37149423143698, [(7,0x10188001060400030140083040002b000009300080450)]),
  (33355556619155, [(14,0x8608004181080050090013000014a0000909000842080090142003040008a8002014401005080021280100450)]),
  (74277436860954, [(10,0xe200003840040500900128001044804010820013040800b0000414200404c0)]),
  (10811055810844, [(6,0xe0200091080083041000b0000114400104c0)]),
  (59398458937759, [(21,0x1001c000406200401810000e0200415002005020801404200500800520200443001010900024091000c100022c00008a80008144002050800213000904a00801140040448)]),
  (15050271427747, [(3,0x110140013200008450)]),
  (79727852473771, [(3,0x50820202c01000510)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 32 [(16,10,0x1c010040100c0500409004010d80f03c0f0d24b),(16,4,0x133b130113111311),(16,6,0x1c73c71c51451c5151145d81),(16,10,0x43683c0f014050140f01c07014110140501c05),(16,4,0x3111311713171191),(16,6,0x412410760410c32c10c1043),(16,5,0x6842108421784290862d),(16,6,0x412c50412c107604124f341),(16,5,0x2cd61584250842158433),(16,10,0x240701405014070140501409014050da4b00401),(16,10,0x92c09014050140b01c07014050240501c0501c07),(16,12,0x500500500900b00503632fd3f3c7c3f48b3bfc3f2ff2ff),(16,4,0x5d595b5bb999555b),(16,12,0x300500100100b001001036d4fda3da300500500500b009),(16,3,0x64b6492c9e49),(16,10,0x40700409004010da4b0a00f03c0f0040302c01),(16,3,0x2c96496c9ecb),(16,6,0x24f04174d049041d810430cb),(16,4,0x19fd1d111111f911),(16,10,0x140901c07014050140701405024050143692c01),(16,10,0xbfe4b024050140502c0701c05014050140701407),(16,12,0x100100300500100900100103631f3c7c3f30748b3bfc3f),(16,3,0x2c9ac9259359),(16,6,0x490c10410cd049041d830cb),(16,6,0xd830cb0430490430410430c1),(16,4,0x5b5995f555b559b5),(16,10,0x2c0b02c36fbc050140502c090140d014050140b),(16,4,0x77777bb777777777),(16,6,0x431412410761c72c71c74c7),(16,3,0x64b2496c9ac9),(16,10,0x3c0f0741d044110441703c3692c260040302c01),(16,5,0x8bdf7bf63d8deef8bdef),(16,10,0x3c07014050140501c050141d014050da4b03c0f),(16,10,0x92c0f014050140f01c07014050140501c0501c05),(16,12,0x500700500501100500503631f3c7c3f30748b3bfc3f2ff),(16,5,0x3962529ca7297a729ca5),(16,6,0x3cf3dd3d14514553f6747457),(16,5,0x7bdf3ace2f7ce337c5ef),(16,10,0x4c0701c0701c0701c0701c070441f04c36fbf2f),(16,6,0x1761c74471c74471c71c71d1),(16,5,0x394e599ca7294a729665),(16,10,0x4010da4b08a4b0140504c0701c050140501c05),(16,4,0x3111331791317119),(16,12,0xc3f30748b3bf2ff2ff24b00100100300300f001003001003),(16,10,0x40101c030040300407004010240100436c7fc7),(16,6,0x760c32c10c10430c1041043),(16,4,0x11331193131d1191),(16,12,0x300b036da3da332f00300300b001003001009003003001),(16,4,0x3333337733377739),(16,10,0x409004010da4b0880300c0b01c0301c0300c07),(16,5,0x8421085e90a5210f6e1),(16,6,0x25d5c92495cfd810493cf057),(16,5,0x7bd37ea7bdba5e94a5e9),(16,12,0x9001001036ea331f3c7c3f30748bc3f2ff2ff00900f009),(16,5,0x84217a4214bc218b421),(16,10,0x34090240905c0d0db2f0240f034010340102401),(16,5,0xeb52d8dd2f4a5297a531),(16,11,0xa0040081d0020041b24b04966ead80d01a03c06809),(16,5,0xf42508421c94392843d),(16,6,0x6c514b14514b145d81045659),(16,5,0x297ab5aca5597a55956b),(16,12,0xb00503632f58bea331f3c7c3f3073bfc3f2ff2ff24b01d),(16,5,0x2e4ab2ad65d94ab294ab),(16,12,0xc3f2ff2ff01c24b59bda300500501500b00b00501d00500b),(16,12,0x1001003019001001009001001036d3f31f3c7c3f48b3bf),(16,4,0xf131113111331991),(16,6,0x2491451455c51452571760c3),(16,12,0xda3da3005005005019009005005009005005017005017005),(16,12,0x500500900500503631f3c730748b3bfc3f2ff2ff01cd4f),(16,4,0x5957575597755575),(16,6,0x2492e124924b2f62472c91c5),(16,5,0x5a57b4a5eb5ad694a5ef),(16,12,0x31f3c7c3f30748b3bfc3f2ff2ff24bd4fda3da332f00900f),(16,13,0x58034012009004802c0160361978028b36b7b6d1c40c65e00a),(16,4,0xd99dbbbb9999ff99),(13,12,0xda3da300032f58b55bda300f00b00901b)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 322, 560, 580] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 322, 560, 580] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_322_560_580
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_322_560_584

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  (108408385322370, [(30,0x4608080144010050402014040084c010012800084810005202080444020110802044108010c0400428020109008042088010500404110003014000c048040c800103100200b000802a0002052009014100404c0a0012808004900101208100282),(3,0x401c000806802001900)]),
  (29290908222851, [(30,0x4e2000038400086040809440010502004140401050084013001004a00005204080480a001108a0144100110a000442400050440014050008d002003100800b000202a001025200011420400504400930100049000092088004442000c10004282),(3,0x3c002006800801900)]),
  (72162626016260, [(30,0x40640001184002060804018100045400003440080508200140880050120014024004c0004120440048082011200404420041104002428040109000342080410440014048400c400012a0004251050013000204a008012400024820101140400282),(1,0x81a00)]),
  (97052064261637, [(29,0x9a000016400009880002602008148020050802014100104c000812800104811001110000c4100810c080042800810902004110801012020b400080b000012a00040520800144204050841014100084c001012080c04500201110004282)]),
  (41487565851657, [(30,0x16100101820040604000948020050402014082005008003300010481004120210044808010c01004282001090800414040102480040508010122003402000c400083040800b000032a0004051000414108004c008012414004820200c10006282),(1,0x3900)]),
  (4173030558474, [(30,0x406100009808010508008141001050200414020044c0000928040048080811100084420009104001428100108220040900090120403402000c808003102000c104102c000805200201420008504008130002048220011400104440010c12000282),(2,0x107000011a00)]),
  (93070235644173, [(29,0x1001c0040068000058800046100201808020520008142008050400093000034a00201120100442040110408041108010148004048004c40080b040014b000802a0100051000294220004c0800928200049008011400024440010c10080282)]),
  (37198906272270, [(29,0x200190001062000118080015400005440001504000d404000c810003202800448002111000842400410820024110200d008003200040c402003040040b000012a0002852000094220004c0088128000849080012082004500010c11000282)]),
  (53616939687440, [(20,0x2610008182020060208014808005080005408400501100140224041408010240013400100c40000ac00002a80000948008050400092802004908001141000304)]),
  (45979875969810, [(16,0x406200041810100520000504400140900030148004048004d000083040002b00040148010050800094100204904001208020450)]),
  (50741584397203, [(18,0x86080041810800510200140204044808010820024048080d002003040800b000022a0008051004014200084a001012401004500801110200304)]),
  (68022686470678, [(5,0x34080014092000c101001280004282)]),
  (35735417479320, [(19,0x1001820008540000920400444800050c010041420010240024050100c800103100002c100802c0000450880014102004a020012080804500101110200304)]),
  (56685250817434, [(9,0x415004004300401050001304002052000414200404c02001240008304)]),
  (107910278687004, [(10,0x200604008140404043010010500083200800c404002c020005200011440004450)]),
  (56649814151583, [(22,0x40070020019000406202001820200510080140400443010010500024090400c804003101000c100022c00008a80008144002050800814100084c002412802004501000c10020282)]),
  (72198712440224, [(12,0x200700080182000254000052020084440009050000c090004c1000814802085100801240802444)]),
  (36525795186977, [(8,0x2540080148020043000210240043400010a804001240400444)]),
  (76622922583203, [(7,0x10190001060404014084004300004c800401440008444)]),
  (30044413495593, [(6,0x10042401010500803400200c800082a00004444)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 30 [(16,10,0x140501c0501c0702c0d0143696c0f03c0f7fc36),(16,3,0xbedbefb6db6f),(16,6,0x411410412412412410762c5),(16,6,0x760410430c10cd143343043),(16,5,0x9425084a108421086e1),(16,6,0x4124107604104d14114d141),(16,3,0x7ed2cb269249),(16,9,0x281c1205048240a36ffffc02010080c0601),(16,3,0xb6ff6db6db6f),(16,6,0x410410410412c10767c5147),(16,3,0x24b65fe4b2d9),(16,12,0x900900d00900900903632f4ff3c74cd30748b3bfc3f2ff),(16,4,0xbf9fb9f9999bbb99),(16,11,0x160d92d80f01e03c1a4ff9ff56df780b01203404809),(16,5,0x5adeb5adab5e56f5bd6d),(16,10,0xc0900c090da0f02c0b03c0d02c110540b0640d),(16,5,0x6ec6d18c631a5e348de9),(16,6,0x64f3d135134dd833490c3243),(16,5,0x6b6356e5ed8be2d7b5ed),(16,10,0x340f0640300c0b0640302c0302c36a2c0d0340f),(16,5,0x1ade31d46068d6d18c63),(16,6,0x7c934924d24925524d249276),(16,6,0x2c32f67cd24d24924d255349),(16,5,0x88de318c6378f631ae23),(16,12,0xd3f3c7c3f30748b3bfc3f2ff00300b00f00300301100300b),(16,10,0x2c090240b02c090240902c0903409024090db2f),(16,10,0x2436fbc0b0240d0240902c190240f02c0903c09),(16,5,0x18c631a56348c6b88d23),(16,12,0x2800f00f00fe07d4f00b00900300900300b01900900b009),(16,10,0xc0300c0d0840300c2300c150842100c150da5b),(16,10,0x1c3696c0300c0300c0305403034210340300c03),(16,5,0x38c6318da71e4635e563),(16,6,0x56184d1f60c30c30d50c0347),(16,6,0x5473479551c71e134d1e51c7),(16,12,0x70363c7c3f30748b3bfc3f2ff25b02100700700700d015),(16,6,0xc30c30cd1c30e30c35678c3),(16,6,0x2d92c31f60c30d50c78cd1c7),(16,5,0xcb4e718c631b4e31e463),(16,12,0x2700b01900b01900b0363efdf532f003003003015003007),(16,5,0x5e56b5ad6bcaf2b5af2b),(16,6,0xc38c30cb9cb0c7d8b94b665),(16,6,0xc35431e31c70c30c30c3547),(16,6,0x1451471456451472d3176883),(16,6,0x1762c5147145147145145147),(16,5,0x294ad294af297252be2d),(16,6,0x2c72d91f634514d14514d145),(16,5,0x99ce75ace73af2759ce7),(16,6,0x1c71c72c72cd1f62c71c72d1),(16,5,0x39d79980e77ace73ada7),(16,6,0x1cb1cb1dd1cf2c72d31f62c7),(16,12,0x3bfc3f00b00700700700b01101300701100b00f00b00b007),(16,12,0x700500500700500500500701100d0050363c7c3f30748b),(16,4,0xd555575755555555),(16,6,0x2c72cd1cb1c71c72c72cd1f6),(16,10,0x2c36fbf2f02c0702c1104c0703c0701c0b03c0b),(16,5,0x5ad6f5bd6b5e56f5bd79),(16,6,0x2c72d31f62df2d974b3cb2cf),(16,5,0x39d7159ce75d4eb39ce7),(16,10,0x40102c010043683e0f83c2401c070441104c07),(16,4,0x3b11313111111111),(16,12,0x32f50f50f3c74dd30748b3bfc3f2ff001001001003003001),(16,6,0x2c92492cb2c924924f249276),(16,11,0x3d43eadbef0160240780901202c0780f01602407809),(16,6,0x41041241049041241241076),(16,6,0x4c34f60410430c10d10d10c3),(16,5,0x1b46318c636bc7b1bf63),(16,6,0x414414410760c30c30d50c0),(16,5,0x1846f18c23184210843b),(16,12,0x90010090010010363c7c3f30748b3bf2ff001001001003),(16,4,0x53d3131115111915),(16,6,0x490412412410760410c10cf),(16,4,0x313df3d3131119f3),(16,10,0x4010040900401044010240100436fbf2f00403),(16,4,0x11313d5d31311115),(16,6,0xc30c93c30c90cf243243276),(16,10,0x3436a6c1e00c0300c0900c0f00c1100c0300c03),(16,5,0x7d5ad7bdaf6e5efcb72d),(16,6,0x7c57cd17634d3cd3555403cd),(16,5,0x2b4a5294ad294a52fca5),(16,12,0x1f0010010363c7c3f30748bc3f2ff01f00500500d005005),(16,3,0x34d24d249b49),(16,6,0x4104144107604114114f141),(16,5,0xab5e10c4310842d7b421),(16,10,0x340d0640f03c19034170340d0db2f0040d03401),(16,5,0x7b5b56bdf77d5ad7bdaf),(16,11,0xe00c0180301606c0180b00601c1b29b04166ead80d),(16,5,0x18c63f8c0738c6318c6d),(16,6,0x1c5145145145149149245d83),(16,6,0x41d9f1453451451c5145145),(16,4,0x313311111111111b),(16,12,0x363c7c3f3073bfc3f2ff001001001003003001003007001),(16,4,0x3111511113511911),(16,11,0x120241b32fb160040080300200c0380500a00401801),(16,4,0xfb9b999bbb99b9d9),(16,12,0x48b3bfc3f2ff01c59b3ef00b00900d00900900b00f00b009),(16,12,0x900900900b00901300900900903632fe17d3f3c7c3f307),(16,5,0x9a52b4fd694a5694a56b),(16,10,0x240b00c01004010040100409004010dbef02c09),(16,12,0xd4f00100100300100300b00900b001003003001001001001),(16,12,0x300b01900300b003007036d3f3c7c3f48b3bfc3f2ff018),(16,4,0x30737733333d7373),(16,6,0x3cb64b3cb64d2cd2f60c30d5),(16,5,0x5bdaba81af5bd6b5bd6d),(16,10,0xc030340f00c1900c0302c1900c0b00c0b0dbef),(16,12,0x2ff018d4f00b00f00301900300000d00b00d003003003003),(16,12,0x50070050050050090050090090050363c730748b3bfc3f),(16,3,0xb6dfedb6db6d),(16,6,0x1c924d1c71c75491c9247d9f),(16,10,0xdbefcbc1f01c090240901c07054070241d0240d),(16,5,0x2b4a5294a9294bd2a525),(16,12,0x3bfc3f2ff018d4f00500501f00500900d009005005005005),(16,12,0x100100100100100300f001001011001001036c3f30748b),(16,6,0xd810430431c70410c10c3041),(16,4,0x3111731111111b11),(16,10,0x2c1302c36cbc0100c030040301c070040100c01),(16,5,0x5bd6b5bd6f5af6b7af6f),(16,11,0x20040080b0020041b55b01603c0780b04202c0980f),(16,4,0xb11b1bb111111111),(16,12,0x903632f00a3c7c3f30748b3bfc3f2ff00100100b00101d),(16,4,0x99999fdd999f9d99),(16,12,0x3632f00a59bb7b3ef00900900900f00f00900f00d00900f),(16,4,0xb999bbb999b9d999),(16,11,0xcbec5d5b7de0340480901603c0480f01602407809),(4,10,0x3ef)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 322, 560, 584] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 322, 560, 584] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_322_560_584
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_322_560_642

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  (92950391792768, [(25,0x801c002006080801808140540040148040050082013000104900201208001481001111044044200810c040042400410480104110005024000c048200c20080304004052004013000044900401140100448)]),
  (64427951144322, [(24,0x1007000201a008006402001840004608200180810054004014100805010021204080444020110802044108010c040042802010902004140101044000c050003012000b0800404c00201280040448)]),
  (63386487227779, [(14,0x2006800801900004e20000384000860408014400085040041404200441000501408030801025200009301000490)]),
  (37013150536708, [(25,0x81a0004064000118400206080401810080508200140880050120014024004c01001240200482020112004044100030c0002428040109020041200410240014048028c2000814800025105001300200490)]),
  (12388863615621, [(27,0x9a0000164000098808006080009808020520080142008050400413000084900041208000c811001110000c4100810c080042810010500044122001024000c050801012000b04004052080014400084c00101280088448)]),
  (73516158599431, [(18,0x87001001a0008060804015001005008021300400481020112000843000050900084120021024000c05000501200214800105100401280080450)]),
  (9007824483208, [(17,0x81c00002640020184020060200814802005100801204002448040110420042800410500023080008c1044014400104a00401240900448)]),
  (6303193762825, [(18,0xe40000584004060402014082005008005240200482040112080042420010140013080020c1001014408004c000112802004900081140080448)]),
  (109726364961546, [(11,0x41c00040610020140800844200091040014282000c1002014802005100081300800450)]),
  (57879421104397, [(11,0x201a0000162000814201004420401104080304100051000092820004900801140004448)]),
  (89651956550158, [(12,0x4640004188000461000054040084440009044200304002052000812801004900101140002448)]),
  (62475311668752, [(6,0x200602010105000094800024a02001240200450)]),
  (100107535246481, [(3,0x8104400414404004c0)]),
  (45945518721810, [(9,0x1018800106040041404000c050020c1004014800024c00081140200448)]),
  (82662318277523, [(3,0x2188010014401004c0)]),
  (15795775095318, [(4,0x40501000904420014404004a0)]),
  (45837100589209, [(5,0x988020044210010442003080008510)]),
  (39054406885791, [(3,0x4150040030400104a0)]),
  (63017019250977, [(3,0x20010440401440008448)]),
  (1434725876258, [(3,0x414040041440020448)]),
  (36325533393188, [(3,0x34401003040020520)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 32 [(24,10,0x401004010040d00401034010340d0040103c010d82696c0f03c0f7fdff),(24,6,0xcd0c30c30c30c90c3d814cd4cd04f0414d5),(24,9,0x483c1225048241236ff80c06030480c060f0180c0603078241209),(24,6,0x490763492493493c92499cf249249353249),(24,5,0xa529a87610a6a1084210852148521),(24,12,0x100d00100100900100900100900100100f0010364ff54b31f3c74cd30748b3bfc3f2ff),(24,11,0x160540580b0160d8124ff9fefbc04809012034008010020040481500200400801),(24,9,0xffffc160b0784c1e0b0785c160f0a82c160f0782c16150984c160b),(24,6,0x4416c105154104104104144144104104b076),(24,12,0x50010361ff1ff0224ff4ff3ef32f4ff54b31f3c74cd30748b3bfc3f2ff00100b015015),(24,5,0x294a509425394210842109427b8421),(24,11,0x20040280100e034008010020140083665f3fea5b1f78f33583c8b77ebfd7f801),(24,11,0x120241b1ff3fe08a7fd5b00a0140280500a0040080500e0140080100200400807),(24,5,0x4a52d4bd2d7fd694a52b9a52b4a7e9),(24,12,0x901300900900f00900901500900f00903632f4ff54b31f3c74cd30748bc3f2ff2ff00b),(24,11,0x1201c1b1ff3fe0927fd5b0120240480d0120241180d01e054078090120240480d),(24,5,0x39fa739d2739ce739d2789ce749f27),(24,6,0x450451c50410410410451c1241041141d91),(24,12,0x100900100100100f00103632f4ff54b31f3c74cd3073bfc3f2ff2ff001005005005007),(24,6,0x430762496cf0410493db04104104f041249),(24,3,0x6eba4bec924f25b2c9),(24,11,0xe01c0680704201c0780706ccbe7fd4b63ef1d83c8b77f4057faff0387fcffcff),(24,11,0x5febfc0e4ffab601c0382100e01c0680d01a01c0380700e01c0380d00e08403807),(24,12,0x100100100100900100900100900100100101b00103632f4ff54b31f4cd30748b3bfc3f),(24,12,0x31f3c74cd30748b3bfc3f2ff2ff4ff55b009009009011001001001029011015001001001),(8,11,0x9ff3fead800000cbe7fd4b)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 322, 560, 642] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 322, 560, 642] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_322_560_642
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_322_560_704

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  (5023820784768, [(27,0x801c002006200801820200602050150010052010014020804c0000920800148100111104404421001090010412004504400140900030120803080200c100101480040508002128010049000812080044500401122000444)]),
  (64427785207170, [(30,0x4608200180810054004014802005100401420100504040140808050104014020084c000212040014808081104400428000309028041408010482004110003014000c048042c800103100020520a00128080049081012080404480801110002308),(4,0x1007000201a008006402001840)]),
  (72171844928899, [(29,0x801a002006400003880000e1000218102005100041420018504004140401050084013000204820005204100480a001108a01441080109000241200050440014050800c40080308010252000114200204a040012400024820011120800444)]),
  (109145881617925, [(30,0x268000059000026200009808020520080142008050400053000104820003204400444080110402042090010500044120003044000c050801012000b100040c20000b0408405208001442040508200128004048201011400884484201110100308)]),
  (85468030962697, [(29,0x3900001610010182004060408014402805020801402000cc00801208010481002120210044808010902004208801050080412040102480040508010128003200004c200083040040510001128020049060012080204500201120010308)]),
  (56949588691722, [(23,0x41c000046800101840002602004142001050200113004004808081110008442000910400142810010822004092000c808003102000c10020148008050800812088004500041110040308)]),
  (26737799700875, [(17,0x101840002604001150000244800210a000842080410240013100200c20400304008052010014200804a001012400044480081111000308)]),
  (66675514126605, [(19,0x58800046100201202080448040110800142808010502004050400c800013100200c104001440002508000928200049008011400044480009110002308)]),
  (36840280467982, [(15,0x5500001510000540402048200211100024112000c800103100800c1000214822004a000212420004820801141000308)]),
  (45939747195666, [(10,0x106040041404000c440004c20008304010052000812400204500801120080308)]),
  (59743835685779, [(9,0x218200106042001440800500800909020030400805100401420200444)]),
  (89817028829337, [(16,0x107000101810040444080110802042810010442004090020c800043100800c20800148000851000112810004480041110100308)]),
  (56670216181146, [(3,0x2014040013040100508)]),
  (83034872029599, [(5,0x20018201006041000c408001420008450)]),
  (73852392805792, [(10,0x200608004140802050081010900044050004c4000130400085200801440002444)]),
  (62948433893665, [(3,0x10018408003080100510)]),
  (49637642436910, [(8,0xd012000c40800308000851010014210004a00801140010308)]),
  (58128708413743, [(3,0x1014040021440004448)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 30 [(16,10,0x1c0300c0301c0300c0b00c030d80f03c0f0c28b),(16,4,0x33733d333333333d),(16,6,0xc30c91c30c31c30c90c3d83),(16,6,0x1c7d830c31c30c90030c30c3),(16,5,0x39d3149d2939d6939ce9),(16,10,0xc030240300c3683c0b01c0701c090240901c11),(16,5,0x48c6918c6318d3118d23),(16,6,0xc31c30c32430f60c30cf0c3),(16,4,0x3733933333333397),(16,10,0x240901c0f0240701c0701c0901c070da9b00c03),(16,6,0xd971c71c92491c7247261247),(16,4,0x3333373337333b33),(16,12,0xc3f3bfc3f2ff2ff00300300300700300300d003003003003),(16,10,0x240901c0702c0901c0701c070240901c36cbfc7),(16,6,0x1f61c71c9247347247251247),(16,5,0x4cd274a4e76a4e739d27),(16,6,0xc32c30f61c71cd247347247),(16,4,0x333333333d733373),(16,12,0x300103625b02800f00f00f59bd4f00300300700300d003),(16,4,0x3311113d1133df11),(16,10,0x1c05004050043696c0100c03004030040500401),(16,4,0x5115511115d15b17),(16,6,0x1cf5471c75c71f6045141141),(16,5,0x39df5a9ce7ed4e73bdef),(16,12,0xeb3db3df532f58b31f3c7c3f3073bfc3f2ff2ff25b017007),(16,11,0x200c0480100200c01801006004008030020d81259b),(16,6,0xf60430c10c11410430c3041),(16,5,0x18c6518d3328c6918d23),(16,6,0xc10430760c30c50c31430c3),(16,4,0x5113311113911317),(16,10,0x3c0901c0701c0901c070da9b0040300c0100c01),(16,6,0x1c92491c71e32471c72493c7),(16,6,0xc10430c11c30410c1d971c7),(16,10,0xbfc0100c0300403004050040100c030040100401),(16,12,0xd00100700700100100900103658b31f3c7c3f3073bfc3f),(16,5,0x4842109e610842948427),(16,10,0x5c0f00c030240900c030240300c36fbc0701c01),(16,4,0x3333933333339339),(16,11,0x20240480100202c05801002004008090020d81159b),(16,6,0x7604b24124124104b251041),(16,5,0x884210a52109c2708427),(16,10,0x40101c010da9b0040701c01024010240100409),(16,6,0x411e10410412cf0472c11c7),(16,6,0x2c11c10411c1d811c704b05b),(16,5,0xac3308571084215842b),(16,12,0x90090363ef32f58b31f3c7c3f3073bfc3f2ff001007007),(16,5,0x8a5294a52b5ad694a629),(16,11,0x20d907a0f41e092cd80b0120240480901604405809),(16,2,0xf575f757),(16,12,0x4cd3073bfc3f2ff2ff001003003001003001005001003003),(16,11,0x20040380b00201c008010020240083665f43d8fbc7),(16,5,0x39c29084293a62108529),(16,11,0x20140680d01e0140080100a0041b29b03d43eaddef),(16,4,0x551515155511115d),(16,6,0x410c10430cd0c10410c1d81),(16,10,0xefeffbfc0100c0300403004050040500c0300401),(16,12,0x500d00900900100100100500103632f58b31f3c7c3f307),(16,4,0x1551159511115911),(16,6,0xcd4450c33430c33430f6145),(16,11,0x3d66c0180300a00c0280300600c0180300600c02803),(16,10,0x4010140d004050040701c0500401014010da9b),(16,6,0x1c7d81145045045045145041),(16,6,0x2612471c72493c72471c71c9),(16,12,0x31f3c74cd307c3f2ff2ff017007007007009009009007009),(16,11,0x120240080100e00403807002004008090020d997d8b),(16,11,0xb3756c03807002024008010020240481100200400801),(16,12,0x700100100f00103658b31f3c7c3f3bfc3f2ff2ff01829b),(16,5,0xd4f9084215b427584e7),(16,6,0x3411c71410450761c704b041),(16,4,0x1551155511115d15),(16,6,0x14d1c52c51c71452c51f6145),(16,12,0x18d4f00700700501b005007007005005005005005005005),(16,12,0x700700700900700703632f58b31f3c73073bfc3f2ff2ff),(16,6,0x1c72498491c71c92571d7247),(16,6,0x1cf7471c75d71c7d871c77c9),(16,6,0x1c77571c71dd85d1c71cf3cf),(16,12,0x101d00103632f58b31f4cd3073bfc3f2ff2ff018d4f007),(16,5,0x5c4210856109d6139c21),(16,11,0x600c0180b00600c1b55b00e01c0080b00200400811),(16,5,0x18c6318d7118e2b18c6b),(16,12,0x32f58b31f3c7c3f3073bfc3f2ff2ff003003003003017),(4,11,0xb3600000000)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 322, 560, 704] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 322, 560, 704] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_322_560_704
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_322_560_772

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  (40188866045056, [(27,0x801c004006800801900200608010150010052010014020104900201208000c80801111004044200810c04004240041048010411000502400440500030120803080200c10040290004052001014200044902401140010448)]),
  (89764047750531, [(23,0x3a00000e2000038400086040009440010508004141001050100414021004a00081208080480900112080044200110c020042400090480014050800c4008030800025200011421000490)]),
  (74064593987077, [(26,0x26800005900002620000980802052002014402005080201410080500804120810048080810c080042800810820044120021044000c0508010120103080002c10100290004052010014420405080101140088448)]),
  (85972379479430, [(29,0x3a0001064000818201006040401808008508200140800850100214020804a00041240001448100111000144208010c00204281001090010420900105020041208010440803100004a40004148080051040014208004901041141400448)]),
  (26600002041096, [(25,0x81c0008068000099000406080009500200510100124060048210012020424480809110200428004105000441200050440404090008c200023042008a40400148000451008014200104a00801240800448)]),
  (59084055263369, [(25,0x101a00000e400101880080602080141020050208014020104900801208008480840112008044208010c0800424000504820040920010142004048020c10008290000452001014401004a00081140080448)]),
  (12773954227082, [(14,0x10061000094040024a0001120840048080811102004090081014002404a000c4080030402005100401420800450)]),
  (70735444681099, [(20,0x406100009810004540002148000450400114080084a000030c000842080410240013100200c204003042000a40020148100051010014200804a00101240004448)]),
  (15552516311309, [(15,0x1001c00401620001184008060200814040024a008011100013100400c20080b04100051000214200024a00801140004448)]),
  (10452001499662, [(8,0x46100009404010420800904420030400285200081280200450)]),
  (107518117153298, [(8,0x4062000418108004048008c4004014800204900081140200448)]),
  (73866225255315, [(12,0x86200021820010604200140200242400210140024048800a4002014200484a00101240100450)]),
  (50053013357078, [(3,0x1014048003040008a40)]),
  (109421003579807, [(9,0x1001c0001054008014044004240040c2000829002005100041280008450)]),
  (106894539364641, [(3,0x10018088003081000490)]),
  (57744061304235, [(3,0x2001108000b081000510)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 30 [(16,10,0x40101c0701c01004010043683c2696c0f03c0f),(16,5,0xd5e139c27384e1084e1),(16,6,0x2492492cb2cf24924b2f6041),(16,6,0x1762492513c93cb24b44b3c9),(16,4,0x7577557755757595),(16,6,0x1c10410762451453c71c5145),(16,3,0xf4de7924934d),(16,12,0x103631f3c7c3f30748b3bfc3f2ff00100100100500f001),(16,3,0xe793c934de49),(16,12,0x1001001001036d3f001001005001007005001001005005),(16,5,0x96217842148421284a9),(16,12,0xb00b00b03620f024e07d4f3ef00100100500f001005001),(16,5,0xdae2b8ad6b5c56b5cd73),(16,6,0x4514104107644b2d14575cb),(16,4,0xd175157171117115),(16,6,0x41047047041041076041045),(16,5,0x842b986a709ce138421),(16,12,0x100500100100100100103631f3c7c3f30748b3bfc3f2ff),(16,3,0xf49bf9e4f24d),(16,12,0x100100100103602020fe07d4f3ef32fd3f01b001005001),(16,3,0xedb2c92c9ffb),(16,6,0x1c71c1041041d810410c3043),(16,3,0x6cbefb2c9249),(16,12,0x100100100103631f3c7c3f30748b3bf2ff2ff001001001),(16,4,0x9777171171117771),(16,12,0x900100100100100103632fd3f001001017001007007001),(16,5,0xe846f18461084610852f),(16,6,0xc31c71c31cf0d5d810430c3),(16,4,0x73737f3733373337),(16,12,0x900900900f01700f009009009009017017036020e07003),(16,6,0xd8924944f24f4493d15cf249),(16,4,0xbf9999bbbf9999bb),(16,12,0x30748bc3f2ff2ff00900900901100f00900f00b00900b011),(16,12,0x900900b00b00b00f00900900900900b00b03631f3c7c3f),(16,12,0xd3f00900901700900f00b00900900b00b01b00b00f009009),(16,10,0x24090240902c0b02c0f024090240902c0b0db2f),(16,11,0x51766ead8090160440780901603c0480b02202c07809),(16,12,0x700500100100100103631f3c7c3f48b3bfc3f2ff2ff01c),(16,3,0xa6dbcf27934d),(16,12,0x5001005009005001001001001036d3f001001005001007),(16,4,0x5d15155d1d111911),(16,6,0x430411411490c1041076041),(16,6,0x3760410c30c50430c3043041),(16,4,0x337333d3737737d3),(16,12,0x3bfc3f2ff2ff01cd4f00300700300700300700f003003003),(16,11,0xe0140280700a01c028050120140283663ef1d83c8b),(16,4,0x9557755557757597),(16,12,0x500901f00500501b00500900500500900500503632fd3f),(16,6,0x37614514f3c51453d114f245),(16,4,0x777dd777777777dd),(16,12,0x3bfc3f2ff2ff01cd4f00700701100700700700f007007007),(16,12,0x100500900100100100100103632fd3f54b31fc3f30748b),(16,5,0x784a12ae617842108425),(16,12,0x32f00a31f3c7c3f30748b3bfc3f2ff2ffd4f55b001001005),(16,6,0x41241041141149041041076),(16,12,0xd3f54bb6b3ef00100500100500100100500500f01900100f),(6,12,0xe07d4f00000000032f)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 322, 560, 772] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 322, 560, 772] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_322_560_772
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_322_560_776

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  (73271641474307, [(26,0xf000013880000e1010018200086040809440010502004140401050080112801004808801120001441001109000241210010240014050008d000803082000a40040948040050400093010004908001140800448)]),
  (37218772096004, [(30,0x40640001184002060804018100045400003440080508200140880050120014020024a0004120408044800411040024280401090001420880104801041100050120023400400c4000a308004251000114104004c000812802004900101140400448),(1,0x81a00)]),
  (61867692172805, [(28,0x268000059000026200009808020520080142008050400812800104810401202400444000310402043020010a002042410010500044120801012010b400040c201002900040520100144104050400213000c04500021121080444)]),
  (29430527590663, [(24,0x8700200190008060820018081005400005410100502040140410050080092800084901001204400480800310400142400210480084090021012000a90000252000413000024a00201141000448)]),
  (32691472829449, [(30,0xe40000584004060801018100025200a0140820050080412400104810061202100448100110420043004010a0800424020104810040920010142004048800d000013080020c100082900200520010144004050420013002004900081140080448)]),
  (83142698404746, [(21,0x41c00004680040184002060400098080105400009280400480880112002044401010c040042088010240204052000c40800304020051000214100204c02001120800444)]),
  (5109305422093, [(27,0x1001c004006800005880004610020180802052000814200805040005280002490020112001044100050a0080412020104420040520010120013100202c10010148100051000414120024a080012402004500011120002444)]),
  (45672075102734, [(24,0x464000418800015080005404000ca00003204000c80a0011200084440101104018424004108200241108010240803400040c402003042000a4000a148100051080013000204a00021240040450)]),
  (50844662859027, [(19,0x21900010610002182001060420014408005008081204008448001108204040900210140024048080d00040304008051001013000404a00101240200444)]),
  (32460827312662, [(18,0x40700008182008052001014080405010081402001428020108202041200090440024052000c10042290020052020014402005040081300020448)]),
  (91869622906266, [(10,0xe20000380800244404010500083400100c4000130400205200101300800490)]),
  (20704454269212, [(14,0x2006040003808020540000944002050201010c00084050020c10100290200052000114408004a00011142000448)]),
  (74240926458271, [(14,0x406200401810000e02080150000443010010501004049000c404003040020a4000814100104a00101240040448)]),
  (89790898441632, [(18,0x20070000098800025400081408001480802111004043000090500084048004d000043100020520082144010050460012802004900041120002444)]),
  (106894539364641, [(4,0x40060200211108003081000490)]),
  (39863899020199, [(7,0x38100404900003050000b400400c200021241000444)]),
  (26952304640297, [(7,0x1010508004110010c1020029001005040041140004448)]),
  (32045456392494, [(6,0x4044400050508003080100c1001014100084a0)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 28 [(16,10,0x6c0d06c0d0441b03411034110da0f0980f03c0f),(16,5,0x6c5ad8fdbb6ee2d6c76d),(16,10,0x140502c05014050140b014050440b0143696c0d),(16,10,0xbfe5b02c050140502c1102c050140506c110140d),(16,12,0x11011005036d4fdb3df532fd3fdb33c7c3f48b3bfc3f2ff),(16,5,0x2ee25f94b1294a52c4a5),(16,10,0x6c030040100c3683c2401405044110440501405),(16,5,0x806d084291843b0a463),(16,6,0xd70c36431cd0f60430c1041),(16,5,0x1b4631806718c6719c7b),(16,6,0xc10451430431430410f61c3),(16,6,0xf60430c1041040143141049),(16,4,0x3339353353335399),(16,6,0x14d0411762c30c50c30c0143),(16,5,0x80a508427284a129433),(16,12,0x10010050363c7c3f48b3bfc3f2ff001005005001001001),(16,5,0x2942109421284a50ccb3),(16,12,0xb02100d009009009036d3f001005001001001000007005),(16,5,0x2d2d9a5694a52b4a529),(16,12,0x3001003005003001001003036d4f3ef00b00900d009009),(16,4,0x1105351119311515),(16,10,0x3c0305c0300c0303c07034030da0f0800300401),(16,4,0x33d3337333337373),(16,6,0x2430411450c10c1841043d87),(16,6,0x45d810c30410411450c1041),(16,4,0x111175151951f1f1),(16,12,0x363c7c3f48b3bfc3f2ff001005005001001001001005009),(16,5,0x394a7794a5295e579ee5),(16,12,0x36d4f3ef32fd3f007005005007017005007005005007007),(16,4,0x193115153131f113),(16,10,0x4030d81c83c0300401004010140500c0100401),(16,5,0x6842148c21da463c8461),(16,6,0x54134105bd810c3041041341),(16,5,0x85a1084216bc350edaf),(16,12,0xf0010010090363c7c3f48b3bf2ff2ff00100d00f001001),(16,5,0xbc21085210bc294bf21),(16,12,0x1f00100300100100303632fd3f001009001001001019019),(16,5,0xe8c21084291843d0a463),(16,6,0xd90c35430cf343d830c1041),(16,5,0x1d47968da318c6d1bc6f),(16,6,0xc104f0490c35410c1043d83),(16,10,0xda9b0700300401004010540103c010040100409),(16,5,0x18da378c7718f631bda3),(16,12,0xc3f48bc3f2ff2ff01b00300300d00300300300d003003003),(16,10,0x1c0703c0f01c1701c0f0640703c0705c070dbc7),(16,12,0x3632fd3f00700700f007017007007017007007007007007),(16,6,0x34d3cf34f3573cf8cd34f34d),(16,11,0x6ca6c0f59bab60340780d01a0440681702205c07811),(16,4,0x3393533353533993),(16,6,0x3c1045d8b0c33c30c31430c3),(16,4,0x5511117515151f51),(16,12,0x10050363c7c3f3bfc3f2ff2ff007005005001009001001),(16,5,0x8421284250943328661),(16,12,0xf00900900903632fd3f007005001001001005007005005),(16,5,0x7a5f15a5294ad294aea9),(16,6,0x431410c1043d8b24f2492cb),(16,4,0x3153511119311513),(16,12,0x10010050363c7c3f48b3bfc3f2ff2ff01c59b003003001),(16,5,0x2942109421294a199433),(16,12,0x3001001003036e3932fd3f001005001001001005005001),(16,6,0x450410490c1063143043141),(16,6,0xc36c30cb2c3d830c1041145),(16,4,0x3bbd3d333d3b3bb3),(16,12,0xf0090090050363c748b3bfc3f2ff2ff018d4f003003019),(16,5,0xb952f494a9494a52bca5),(16,12,0x500300300900900303632fd3f013005005009009005005),(16,4,0x5533333935335333),(16,6,0x2c30c36c30cb2c3d830c50c3),(16,5,0x1ec6b5b46318c6d1ac63),(16,12,0x900900903632fd3f54bc3f48b3bfc3f2ff2ff018d4f003),(16,5,0x4bd2d4a52f4a5297d52d),(16,12,0xc3f48b3bfc3f2ff2ffd4f55b00d00900d00900900d009017),(16,10,0x3c0f05c1303c0f0841303c0f04c190db2f02bc7),(16,10,0xfbc0f03c1305c1704c1703c1303c1303c0f03c0f),(9,12,0xd4f00000000032fd3f54bb6b)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 322, 560, 776] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 322, 560, 776] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_322_560_776
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_322_560_1092

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  (89764047750531, [(25,0x3c002006800801900000e200003840008604004142001050400414021004c004012800204820401204080480a00110880144100110c020042400090480014050008d002002c02080a800011421000490)]),
  (29981041272325, [(17,0x9840002602008148020050800413000044820003204000c4100810c080042800810824004140801048000c0508010120012a02000510)]),
  (85981002968454, [(11,0x818201006022001408010490000512040044400090824004140002d004001420800490)]),
  (91919598291594, [(19,0x101840020604000980801050800414080024a00003204020444002110800244101010c0001428100108204041200810140024049000b000801440100508)]),
  (101726737708045, [(11,0x10018200205200009240080448080111004042820010120013400014b000011420010490)]),
  (46194927964303, [(10,0x4005008005240002480808112001042404010508002c00010a800011440020508)]),
  (45945516165906, [(6,0x860200050240013400002b000021420028490)]),
  (73842602935187, [(16,0x86400021880008608004181080052020014080084481001108008428002108200241400090128002c00008a800401440040490)]),
  (1347864877345, [(6,0x1070000212080084090200b000802a00010510)]),
  (111669858340003, [(5,0x1018080105400200b008002a00008490)]),
  (81439828447780, [(3,0x2010240022a00040490)]),
  (30044416121129, [(3,0x1012400042a00004490)]),
  (97986938452019, [(3,0x10011100802a00080490)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 23 [(32,10,0xbfe5b00401004010040500405004010040101401004010140900401024050140103401024360825b),(32,12,0x101301300100f00100101700100100100f01900100100100f00f00f00101500100f036db331f3c7c3f30748b3bf2ff),(32,6,0x4104904d4c13c104904104924104124f3c134127604104f),(32,12,0x1c25b00100100100500100500100500100100100500100100100500500100100100900500500100d001009036db332f),(32,12,0x900100100100100900100100100900700100100700100700b00100d001007036d3fdb331f3c7c3f48b3bfc3f2ff2ff),(32,12,0xb00f00300300300b003003003011003003036db331f3c730748b3bfc3f2ff2ff01cd4fdb3df5001001001009001007),(32,6,0x2d11cb2c71c71cb1cb1d11c7d913c33cf0c30cf2c32c30cb),(32,12,0x32f00859bdb3df532f008db331f3c7c3f30748b3bfc3f2ff2ff25bd4fdb332f01100f00700f00700700f00700700b007),(8,12,0xdb3df532f58bdb3df5)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 322, 560, 1092] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 322, 560, 1092] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_322_560_1092
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_322_560_1096

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  (1803385900419, [(29,0x801c002006800801900000e2000038102006020801500010508004141001150100414023004c004012802204820801204080480880110800144100110c020042400210140023400800b000202a02000a4004014804005046001240004482)]),
  (80958853256196, [(26,0x207000081a0004064000118401006040011500080508200140480050090013004004901001208400480820112004044200411040024280401090003420804104401040900050120012a000025100081280200490)]),
  (17886556136965, [(22,0x1640000988002052008014200104c00081280010482004120440044400031048004280081090020420900105020041108010120202c00004a8020029000405208001440040504)]),
  (91003042388231, [(26,0x87001001a00080608040150000150404014040084c000092804004901001204400480880112000843000090a00014240021024000c0500210120483200800a80020290000c52000414400105044001281000482)]),
  (88194128032008, [(23,0x81c000406080009500400490100120820048110012020424480809110002442040110420042800410500404090020d001002c00080a80800290100052040014410005040061280208490)]),
  (59079751896073, [(30,0xe4000058400406080101810000d400009480200500800330001049008012080104810021202100448000310820043004010a0800424200105010040920010142004048800d000083040800b000032a00020a4001014400105040801240402482)]),
  (22699314623501, [(21,0x9a00001620001184002050802014100804a000212080024810009202080448080111010044204011040014302001012000b040010b000082a010005108009281000482)]),
  (45670593858062, [(23,0x119000106200011840001501000324002048200032040084440101104200428006109001042080090442004090200d002003200002c100102c00004a8000a14800204a00021242000482)]),
  (27228660522512, [(16,0x1006200081808400501100140210042081010500404048002b00000aa01400a40000948000851002014100024a00801240008482)]),
  (72368157002514, [(19,0x101880208602008142010050080413000104a00041202000c4400411080104209001044000c0520010120083040002b0004014800425040021241000482)]),
  (33149398188947, [(11,0x41900008608004181000860220014024004c000210142003041008a8020029000084a0)]),
  (102876292059670, [(21,0x801a000206080201480040508010140402050082012802004820081204010480840112002044204011040084240021050000b202000c10040290002052008014100084a0)]),
  (47853721129375, [(17,0x20019000406202401810000e020801500004430000904400240904010121003201000c100022c00028a40002148002051000814100084a0)]),
  (18933609142561, [(7,0x21110004420a0010440804050002c102002900200490)]),
  (23230037066030, [(3,0x10010140012c010004a0)]),
  (14651280907200, [(3,0x110a00203040002a40)]),
  (37665661070662, [(3,0x113000023042000a40)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 21 [(16,10,0x40f00401004070041103c07004070da0f83c22),(16,10,0xbfc01004010040f01c0100401004010040700401),(16,12,0xb00f00b00b00b03650f50f54b31f3c74dd30748b3bfc3f),(16,4,0xbdfbdbbbbbdbdbbb),(16,11,0x220240980900202c1b01ca1efbc0680b01a02c05813),(16,4,0x9111111911199119),(16,6,0x410493c93c9051d8104104b),(16,4,0x111f911111191119),(16,12,0x901100901b00900100b03631f3c7c3f30748b3bf2ff001),(16,4,0x1111111111199111),(16,6,0x2410410c32430c10f6041049),(16,4,0x1139111111131113),(16,6,0x4904924904124f24f2412f6),(16,10,0x40b0dbef0240102c0900411024010040100409),(16,4,0x119111991119f9f9),(16,10,0xc0301c030da9b070010040b024010040100401),(16,5,0x88c6338c6718c6338c69),(16,12,0x703631f3c7c3f30748bc3f2ff00300300300d003007003),(16,5,0x39d2739d2949cf14e4e7),(16,6,0x2430c70f61d54475511c71d1),(16,4,0x3733333733933733),(16,6,0x34d3cf24f25d3760c30c70d5),(16,5,0x7a7314b5f16a5294a529),(16,6,0x34d34d34d3cf5cf3d537624d),(16,11,0x3966c0680f01a0340a81503203c0a81501a03c0680d),(16,12,0x100500501900700100503631f3c7c3f30748b3bfc3f2ff),(16,3,0x26924924fa4d),(16,12,0xb00b00b01300b01300b00b00b036e17d3f001001001007),(16,5,0x9ad735cd6b9ad6b5ae6b),(16,12,0x700700503631f3c730748b3bfc3f2ff018d4f3ef01700b),(16,5,0x3aca5294e7494e5294b9),(16,6,0xc31430c70f61c51472d1145),(16,5,0x1c4a318c631946318ce3),(16,6,0x2452c514514524b1760c30c7),(16,5,0x495695c4a58ada929529),(16,12,0x500700100503654b31fc3f30748b3bfc3f2ff018d4f3ef),(16,3,0x249e49a49a6d),(16,6,0x141145149045d8104f1c1045),(16,5,0x4866508421484a12a421),(16,6,0x3d33d93cf3d73cf4d3d8904f),(16,6,0xd973cf3d74d73d34d33cf3d3),(16,5,0x3bce77dde739df779ce7),(16,12,0x30748b3bfc3f2ff00700f00f007019019007007017007007),(16,12,0x1701701901f01701b01701901901b01903600831f3c7c3f),(16,6,0x6595d96575d75e15d75d75db),(16,12,0xb00d00b00b00b00f00b00f00b00b00b03600654bb6b3ef),(16,5,0x5ad755adaf5ad6b5ad6d),(16,11,0x1a02c0680b01602c0780b01e02c0580b06c01acdbef),(16,10,0xfbc0d02c0b04c0b02c0d03c0b0340b0340b02c0b),(5,11,0xfbc0058b)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 322, 560, 1096] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 322, 560, 1096] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_322_560_1096
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_322_560_1104

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  (49034178608514, [(29,0x401c00080680200190080061000118208006020081500400520040140808050104014020084c00021204080444020110802044108010c0400428020109008042080090480404110003014000c048200b000102a000205202201282000482)]),
  (107356502131971, [(27,0x3c00004e2000038400086040041420200502004140401050084013001004a008012402204820201202200448080110880144100110c0200424000904840040900050144003201000b000202a001025200011420002482)]),
  (47425493439492, [(28,0x4064000118401006040011500080508200140880050120014024004c000112804004901001208004481100120208044800411040024280011090001420880104801040900110140014048004a80004290020050810414104004a0)]),
  (54169402943751, [(16,0x87001001a0008060810012804004901001204400480880110800243000210240084048020c800102c0000452000214201004a0)]),
  (41350126898185, [(4,0x252004010a02002c00080508)]),
  (83142698404746, [(13,0x41c0000260208014200024a00003204020444002110804043010010820102c00800a400401420008504)]),
  (75475897594893, [(15,0x1001c0040162010018200215200005280002481020112020044404011080104110004b00010290000650800114100024a0)]),
  (72024652655118, [(9,0x11900020482002111001042080090448003200040b0000214800204a0)]),
  (106393497624080, [(3,0x80180810029000024a0)]),
  (38174880534681, [(12,0x40604001180820043020010a04004110100c801002c00080a40002148100050800414100044a0)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 20 [(16,10,0xc0100401004010040100403004010da0f83c22),(16,10,0xbfc010040100c0100403004010040300c0300c01),(16,12,0x3629b01c50f3ef32f50f50f54b31f3c74dd30748b3bfc3f),(16,4,0x55555dd57555d555),(16,12,0xc3f30748bc3f2ff00700700500d005007005013005005005),(16,10,0x14050340d0141301405014130140501436c7fc7),(16,6,0x7634534d15114514514d14d),(16,3,0x369b49249269),(16,6,0x411c1076041041141041041),(16,4,0x111177f17dd71111),(16,12,0x3c7c3f30748b3bfc3f2ff01c59b32f00100d001001013001),(16,10,0x2c050140b02c0b014050140504c05014050db1f),(16,12,0x32fe17d3f00b00500d00d00500b00d00500500500500b005),(16,12,0x501300500500503631f3c7c3f48b3bfc3f2ff018d4f3ef),(16,4,0xdb555b5b5db5b555),(16,12,0x900300b00300d003003007036d3f00b00500d00d00500b),(16,4,0x73b9333333733b33),(16,12,0x103654b31fc3f30748b3bfc3f2ff018d4f3ef003003003),(16,2,0xfdd5555d),(16,6,0x410c10760410410c1041041),(16,4,0x111133313f311111),(16,10,0x4c0303c0303c0300c070db2f004030040100c01),(16,5,0x38e6318c6318ce378c63),(16,12,0x54bb6b3ef32f00831f3c7c3f30748b3bfc3f2ff00700f003),(12,11,0x1f7b2fb16fbd97806b36fbd97806)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 322, 560, 1104] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 322, 560, 1104] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_322_560_1104
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_322_560_1154

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  (66564260215936, [(20,0x200620080182020060202013000804a000412400804820005204000c80801111040044200810c04004240041048010411000502400440500030120803040040520)]),
  (39162233293706, [(8,0x46800401900100610020140800244108010a08003040004520)]),
  (65530623306254, [(4,0x151000054042003040008520)]),
  (56685250817434, [(3,0x4010500013040020520)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 21 [(62,12,0x50f55b00000032f50f50f54b31f3c74dd30748b3bfc3f2ff2ff55b00300300100300100100500300500100100100100100100100100300100300100700100100100100103632f50f50f54b31f4dd30748b3bfc3f2ff2ff01c20f20f20f)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 322, 560, 1154] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 322, 560, 1154] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_322_560_1154
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_322_560_1168

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  (13787702082688, [(28,0x20070008018802006081001810200602010150000850810014020804c000412400804820005204000c80801111040044200810c001041200410440014090011014000c048020c400803080140a8004029000405200101420840504)]),
  (90816157334914, [(24,0x1007000201a00800640200188080061000118208006020081500080501002120402044100110a008042088010480404110003014000c048040c40000b080200b000802a000205208001420240504)]),
  (102408699610371, [(20,0x86040009440010508004140401050080112800204820201202800444080110880044100090484004090200c204002c00080a8080029000025200011420400504)]),
  (39327703795205, [(13,0x590000260208014200204a000810c04004140400c40000b080080b000012a000405200101420040504)]),
  (88719094951302, [(3,0x90820202a00008520)]),
  (72823647243273, [(12,0xe40080140801049004011201004280020c400013080800b000022a01000a404001420010504)]),
  (110660270011405, [(3,0x92400012c00200520)]),
  (19248094521870, [(3,0x410824003080004a80)]),
  (73951431777808, [(4,0x10042081010501002900080504)]),
  (47477946188691, [(3,0x210822002900080508)]),
  (90220355456410, [(3,0x4010500402900010508)]),
  (19506986770721, [(4,0x405020200b000802a00004520)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 18 [(16,12,0x1100100100100100103631f3c7c3f30748b3bf2ff2ff01c),(16,5,0x942b084a10856108571),(16,12,0x300700100100100100103632fe17d3f00100b001001001),(16,4,0x115b1151111b1113),(16,6,0x410430c70410410760c3043),(16,4,0x3311117b1171111b),(16,12,0x1301500500100100100103631f3c7c3f48b3bf2ff2ff018),(16,4,0x11515115111b151b),(16,12,0x3007003003007003003005003003036d3f00100b001001),(16,4,0x3335755355b535b5),(16,6,0x412c10c10c31c3041041d83),(16,6,0x41d831c10c10450c1045041),(16,4,0x171111b131337311),(16,12,0xc3f30748b3bf2ff2ff018003007001001001001007003001),(16,11,0x20040080300200c04807002004008010020daa5b1f),(16,6,0xf60430c10411570c1041041),(16,4,0x5d53555373373353),(16,11,0x916efd7faffab6cbc0180300600c0280300a05c01805),(16,12,0x100100100100103632f00854b3ef32f00631f3c7c3f307),(16,4,0xb3111111b11313f7),(16,12,0x300300500300303632f00659bb7b003003001001001005),(16,4,0xb355b535b5537337),(11,11,0x65f56c0180300a00c01805)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 322, 560, 1168] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 322, 560, 1168] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_322_560_1168
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_322_560_1184

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  (92952539282560, [(22,0x200602010150000250210014020804c000412400804820005204000c80801111040044200810c04004240041048010411000502400440500030120823040140a800402900040508)]),
  (55631877520770, [(22,0x80064020018808006100011820800602080144008050100212040014808081104200430020109008042088010502004120101044000c0500030120083040200b000802a00004a40)]),
  (36987506394499, [(17,0x3c00000e200003840008604000944001050400414040105008401280080480a001104004430080109000241200050142002c00004508)]),
  (91656778982917, [(20,0x26800005900002620000980800851002014020104c00041208000c810003104008430008108200441200030142004048002c102002c00004a808001442040508)]),
  (67880030845961, [(24,0xe40000584000151000094084005010009402000cc00041280010490004120401848084011202004302001090001414020104820040920010142004048024c100032a00020a400101441000508)]),
  (4172998576906, [(14,0x10700010184010060800414080024a00011240400480808111000844208010248003041040b000801440080508)]),
  (110659867358221, [(7,0x414040804480801110000b040004b004001440040508)]),
  (36875579427342, [(6,0x80054000054040024110800c100102c00002508)]),
  (21089667122067, [(14,0x107000021880008608004181080050400052084004421001104008420a000b004002a00800a400401440080508)]),
  (36364171264532, [(10,0x80060200094040014240003050000c110080b000802a00800a408001440800508)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 18 [(16,12,0x900900100100100103631f3c7c3f48bc3f2ff2ff01829b),(16,5,0xa633085210852188431),(16,12,0x500500701300500f00b005007036d3f011009011011011),(16,4,0x5b5755555b775dd5),(16,6,0x490470411c91c1041076145),(16,11,0x3156c0380700e0240580100e03c0080101200400801),(16,12,0x901100900901300900900903631f3c730748bc3f2ff2ff),(16,5,0x8c6694a5294c5294c629),(16,6,0x2511c72472474c91c7d91251),(16,6,0xd912494511c72491c72471c9),(16,5,0x59ceb6ace799e679ace7),(16,12,0xc3f2ff2ff55b32f00b00700b00b01100700700b00d00700b),(16,12,0x100300300100100100100103632f00631f3c7c3f30748b),(16,4,0x1131311911191131),(16,11,0x200403803002004008010020d997808a9600c01803),(16,4,0x3113131111119113),(16,11,0x600c0180300600c058030060d997806b3756c01803),(16,4,0x33f3b37bb733dbb3),(7,11,0x166ead80065f56c01803)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 322, 560, 1184] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 322, 560, 1184] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_322_560_1184
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_322_560_1216

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  (66632979364992, [(29,0x801c0020062010018402006080801808100540002142000450410014020804c000412400804820005204000c8090011080014411001090000c2080410480104110011014000c048210c200803040042a80000a9000405200011440040508)]),
  (46835649494402, [(11,0x20019001005020201404001480808110440042802010501002a00204a400081481000510)]),
  (1803385832707, [(14,0x860408014080105010401280080480880112040042800090484004091000c100202a02000a400401480004508)]),
  (29981036029445, [(13,0x41a00001640100111020044120010a040041408010480083080002c102012a000405208001440040508)]),
  (73228471288071, [(9,0x401408100501000928008044800210240043080080a400401440008508)]),
  (94264123984905, [(11,0x3900040604020140840050104011201004090084c200012a00020a400101440080508)]),
  (56949555137290, [(4,0x204442000c102002900800508)]),
  (9636477511184, [(3,0x1010500043040400a40)]),
  (21454570459551, [(5,0x20019001004141000c100082900020508)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 19 [(16,12,0x1100500100500100103631f3c74dd3bfc3f2ff2ff01829b),(16,4,0x11151151155d1511),(16,12,0x100100700500100500100103658bd3f00100b001001005),(16,3,0x249a4d249bcd),(16,6,0x2470470411c7049041d871c1),(16,5,0xc1ce10ac214842908421),(16,12,0x100100300100100900100103631f3c73073bfc3f2ff2ff),(16,4,0x1b11331191139133),(16,6,0x2c10c30410c104b041d810c1),(16,11,0xb160040180100202c0080100600c0080100200400801),(16,10,0x4010240101c070040101c0100409004010db2f),(16,10,0xbfeff0600701c010040b00409024010040900401),(16,12,0x300100100300100100500100103654b31f4dd3073bfc3f),(16,3,0x2692d92493c9),(16,11,0x20040280100201c0080100a0040083665f62c00803),(16,3,0xfc926d26924f),(16,12,0x100100500100103632f00831f3c7c3f3073bfc3f2ff2ff),(16,4,0x551151155d11511f),(16,11,0x2004028010020d997808a96fbc0880100200400801),(16,3,0xb49249bc9a4f),(16,6,0x1c10470412c10761c1041041),(16,4,0xb111bb111111b711),(8,11,0xb360000032fb1766c03801)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 322, 560, 1216] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 322, 560, 1216] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_322_560_1216
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_322_560_1284

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 17 [(21,12,0xd4f00000000032fe17d3fb6b3efe3d32f00831f3c7c3f30748b3bfc3f2ff2ff)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 322, 560, 1284] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 322, 560, 1284] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_322_560_1284
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_322_560_1288

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  (10599210550659, [(19,0x3880000e100021810002510004142001050400414040105008401280020482020120280044100110c020042400090480014050200c200403040800b00)]),
  (72164361014276, [(19,0x819000206200081820020602000344000450100114020404c010012404004821001202010441040109000142088010480083080008c100012c00004a40)]),
  (70601941987592, [(9,0x81480200481000912000244408010a001041401010240083080400b00)]),
  (65612422319113, [(9,0x94800104810401120200430080102440040508010120083041000a40)]),
  (56949613857546, [(7,0x320420044800050a020040900090128003040040b00)]),
  (5107156365581, [(5,0x8148020044402010440803040004b00)]),
  (1691607894542, [(3,0x90440203080040b00)]),
  (33183757337491, [(5,0x1014200014a000210a00203040800a40)]),
  (30296971750810, [(3,0x4010500013040020b00)]),
  (39057628107167, [(3,0x4010120103080008b00)]),
  (63813326176548, [(3,0x30441003040800a40)]),
  (3415618885929, [(3,0x1010500013040800a40)]),
  (22223474196913, [(3,0x411101003040002a40)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 15 [(16,12,0x1700301500700700703600631f3c7c3f48b3bfc3f2ff2ff),(16,5,0x1bc631bc6719f233bc63),(16,12,0x1100100b009001009036008d3fb6b3ef003003003003007),(16,4,0x1111131919b11913),(16,6,0x45043141345053d810430cb),(16,3,0x25d2492cd369),(7,12,0xd4f00000000058b55b001)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 322, 560, 1288] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 322, 560, 1288] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_322_560_1288
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_322_560_1296

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  (64427878274434, [(19,0x2001900800610200180820051002014040084c00021204080442008110420043010010a048042402010820404110003014000c048002c200802c00200a80)]),
  (109145882666501, [(10,0x26040081480100500804120802042090010500044120040c202002c00004a80)]),
  (41412402875401, [(7,0x101880080502002120210044804010240013080800b00)]),
  (68368147252115, [(4,0x848090011200083080008a80)]),
  (91112430647830, [(5,0x80128000449000811088003080004b00)]),
  (39057628107167, [(3,0x90240103080008a80)]),
  (67791932974243, [(3,0x414080803082000a80)]),
  (72609419198756, [(3,0x3240000b080080a80)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 15 [(16,12,0x103632f006b6b3ef32f00631f3c730748b3bfc3f2ff2ff),(16,4,0xf3177111113331b1),(16,12,0x100103632f008b7b00100100300100300100d001003001),(16,4,0x9931559111113315),(15,12,0xd4f00000032f58b55b005001003001003001005001003)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 322, 560, 1296] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 322, 560, 1296] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_322_560_1296
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_322_560_1312

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  (44275527624197, [(19,0x5900002620000980820052008014040044820041204400444000310402043008010a0020424100105000441208010242004048010c102002c00804a80)]),
  (67807150607369, [(8,0x4061000054400805020003300008480a0010140083040004a80)]),
  (56949523155722, [(11,0x10184004051000414080105008009280004490100120200844210010828003040040b00)]),
  (36840278141454, [(5,0x410824004110800c100102c00004a80)]),
  (63537702112018, [(4,0x20060800030140083040002b00)]),
  (59572572750739, [(5,0x2182080050090011082003040008a80)]),
  (24042225537558, [(3,0x112402003040008a80)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 15 [(16,12,0x700100300103632f00654b31fc3f30748b3bfc3f2ff2ff),(16,4,0x1b3d1131b1111711),(16,11,0x201c008090020d997808ab60040180b00200401803),(16,3,0xa6da4d349269),(12,11,0x156c0032fb1756c0080501200400805)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 322, 560, 1312] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 322, 560, 1312] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_322_560_1312
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_322_560_2624

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 5 [(5,12,0x54bb6b3ef00032f)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 322, 560, 2624] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 322, 560, 2624] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_322_560_2624
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_322_560_2688

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 5 [(5,12,0x59bb7b00000032f)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 322, 560, 2688] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 322, 560, 2688] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_322_560_2688
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_322_560_2816

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 5 [(5,11,0x58bab60000032f)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 322, 560, 2816] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 322, 560, 2816] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_322_560_2816
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_322_560_3088

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 322, 560, 3088] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 322, 560, 3088] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_322_560_3088
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_322_560_3104

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 322, 560, 3104] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 322, 560, 3104] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_322_560_3104
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_322_560_3136

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 322, 560, 3136] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 322, 560, 3136] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_322_560_3136
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_322_560_3200

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 322, 560, 3200] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 322, 560, 3200] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_322_560_3200
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_322_560_3328

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 322, 560, 3328] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 322, 560, 3328] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_322_560_3328
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_322_580_656

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  (97898194019456, [(24,0x20070008018804006101801820200602050150010052010014020804c00201208000c80801111044044200810c00104120021024000c048200d00080304004050804013008004a00401140100448)]),
  (39604028432897, [(26,0x4068020019000406200801840004608010181002052000814400205020009404020500801122080048080211200084420009104010420880105000440910010140023400400b0080013020004a00081120088308)]),
  (45907481247106, [(17,0x401c0080060204015001005040401408080501008110420043010010a02004120003030000c048800d001002c020004c02001280002308)]),
  (3452636353923, [(24,0xf0008019000046200003840008604000380820051000214100105010041402100488040120220144100090c0200420800904840040c000501400114208004c000812820004500019120200308)]),
  (109146692167173, [(18,0x26800081480200508020141008050100053000104881001110000c41100105040040c0801012030b40204050800213000404500021120002308)]),
  (55735809707398, [(27,0x3a000106400081820100604040180800850800214108005020021404008500a001208400444200110800144102010c001042090010502004121001030000b400100c80200144100050800412804104505001120200308)]),
  (52988239250696, [(30,0x2640020188008061001018200806040801440040508008140804048808012084004808101120200444040110400143000030a0010414001104804040c01010240083400100c101402c0110051048014202004c000412802004502401120020308),(1,0x81c00)]),
  (13999775175689, [(22,0x1610010182004060400094800025010801402000cc0004120210044804010a020040920010142003402000c800083040800b0001014402004c008012800204500201120010308)]),
  (31702781895051, [(13,0x5a000045400021480004508080141000842080410304003040080b0010014200804a00011121000308)]),
  (88656908262798, [(8,0x15400003220010420a000c800102c000084500009120040308)]),
  (107390080779539, [(11,0x2188040044200210820024048020c8002014402004c000212802004500081120800308)]),
  (21510307596436, [(10,0x800680002180800844208010820104048800b0000114408005080201300080448)]),
  (56720484733462, [(4,0x40060200811080012c01000450)]),
  (101911656734873, [(3,0x30120083201000448)]),
  (47303965319583, [(11,0x2001a00000e02080140401044104010124003040008b0080014200084c00801140200308)]),
  (54065478450592, [(5,0x90300044050004c1000214208004c0)]),
  (30513109260577, [(9,0x41420008500810110820042082010148003040400b0000414210004c0)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 32 [(16,6,0x2431cd0c31c30c9d8f3cf3f4),(16,5,0x18c6318c111a4e318c63),(16,6,0x1c71cd2471cd1c71cd1c9d87),(16,10,0x143683c070240701c0702c0701c130240902c07),(16,4,0x5333333b37335533),(16,6,0x1450c31761430c30c30c5143),(16,4,0x3559533333393533),(16,10,0x340b02c0b02c0d03c150da4b0140300c0300c03),(16,4,0xddbbbfdbbbbdddbb),(16,12,0xf01d036c8fda33c7c3f48b3bf2ff2ff2ff24b00d00b00b),(16,5,0x8b5ef6b5ad6b5b16b62d),(16,12,0x3003005036d4fda3da301100d00d00d00f01d01100f00d),(16,4,0x9555333395553355),(16,10,0xda4b0980f03c0f03e4b00c0300c0300c0500c03),(16,3,0x2592c965be59),(16,10,0x340f0543692c0700c0300c01004030040102c03),(16,4,0xfbbbfdbddbbbdbbb),(16,12,0x3c7c3f30748b3bf2ff2ff24b00d00b00b00d00d00b00b00b),(16,12,0x300300d01700300d00d00300300d0030030170363dfc7f),(16,6,0x763430c30d74433510c30cd),(16,5,0x85a10b421685b16c42f),(16,10,0x2c0f03c1b0dbef0440d0040100401004010440f),(16,5,0x5ad6b7cd6f7ad6b5bd6b),(16,6,0x4d0c32410c1d8b2cf2cb2d3),(16,4,0x1311999193113119),(16,10,0x40101c0101c0101c0101c010da4b0980300401),(16,4,0xb7711711b711711d),(16,10,0x4010340101c010340701c07004070043692c07),(16,10,0xbfe4b0040901c010040101c010040901c0100407),(16,12,0xd01300d00d00d00f01d036da3c7f3c7c3f30748b3bf2ff),(16,5,0x7e66f6b5ef6b5ad6e5ad),(16,10,0x2c0b03c0b02c0b03c0f05436fbf2f0340d03c0d),(16,5,0x7ad6b9ad6b5be6b7bd6b),(16,6,0x4d04124134b04904f0762cb),(16,10,0x8a4b024010040102c010040902c090040902401),(16,10,0x1c010040d004070040702c0701c0101c010da4b),(16,6,0x3d5d872c71c10470472c7041),(16,4,0xbbbfdbddbbbbbbbd),(16,12,0x3c7c3f30748b2ff2ff2ff00d00b00b00d00d00b00b00b00d),(16,12,0x300300d00300300d003003005005003003005036da3c7f),(16,12,0x36c8f00d00300300300300501100300500300300300300d),(16,5,0xb4216842d0c5a1885e1),(16,11,0x6c92c1259bab60440680d0020040080101a03407801),(16,5,0x84e10b4276dd27384e1),(16,6,0x34d3d5d812470410470491c7),(16,5,0xbb5af7bdad6b6ad6d5ad),(16,12,0xc7f3c74dd3073bf2ff2ff2ff24b00d01700d01500f00d00d),(16,12,0xd00100100d00d02100d00101f00100f001036c8f58bda3),(16,12,0xda301d00d00100100100100102100d00f00100100d001001),(16,12,0xd02101d036da3c7f3c7c3f48b3bf2ff2ff2ff01c24b59b),(16,6,0x35176134d34d34d34d44d34d),(16,6,0x44d35105f07634d34d35d44d),(16,5,0x842d8f4216842d0b42d),(16,12,0xc7f3c730748b3bf2ff2ff2ff01cd4fda3da301100d001001),(16,12,0xd00d00d01700d00d00d01700d00d00d00d00f017036da3),(16,12,0xda3da3c8f00d00d00d00d00d01700f00d00d00d00f00f00d),(16,12,0x1d036c8f00ada3c7f3c7c3f30748b3bf2ff2ff2ff24bd4f),(16,6,0x3cd34d34d85d34d44d35134f),(16,12,0xda3000c8f58b55bbcd00d00d00f01d01100f00d01100d00f),(3,12,0xda3)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 322, 580, 656] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 322, 580, 656] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_322_580_656
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_322_580_776

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  (57196231254529, [(23,0x2001900200610001182004060400814800205100003408020500801122080048080211200024411001090010420880105000440910010140803020800a1001014420004c08001280020448)]),
  (2064457710978, [(30,0x1007000201a0000460820018081005400401480200510040140808050104014024004a00005202004448008110420043010010a02004140201048000c0c0003014000c048800d000103040010c0811028400404c020012808404900101141000448)]),
  (70522862404867, [(11,0x3880008604080144010048808010904004090008d0000428410004908001140004448)]),
  (45226274757636, [(25,0x81a000206400081880004610008182000454002014208005022001404800500801122040048082011200404410401090004420880104810040c0008d000023040020a1050013001004a00801240300448)]),
  (4796166743557, [(17,0x9a000026200009808200508020141040048400810c0800428001104840040c08010120303400004c0810014400084c00101140008448)]),
  (73327995760006, [(18,0x10060200214200085040021404400484100111008043000810a001042090010502004121001030000b4000a0a1020014408004900041140400448)]),
  (35396052157704, [(9,0x81c00080610100121001044401010240403040010a104401440300448)]),
  (31591986367497, [(3,0x812800101440080448)]),
  (13862862658186, [(11,0x98080024a000811102004090081014002404a000c100023020002a1008014400204c0)]),
  (100937654706571, [(9,0x11440004504080121020044400030c00104091000c100201280004448)]),
  (5659119662093, [(8,0x1620001184008050401012200024840008c080009280200450)]),
  (38525249522190, [(18,0x4640004188000461000118100015010003280008424004108200841401010302004090200d004003040008c0840014420004c00881280040450)]),
  (50922643540116, [(5,0x2001c002006200010a1040014400804c0)]),
  (12801225646232, [(6,0x20048400050c0000b0408004c00801280080450)]),
  (22781180846233, [(4,0x2004300800c0802028400044a0)]),
  (71286585822235, [(3,0x110a0000b0400804c0)]),
  (71649090801056, [(6,0x20504002111000428408004c02001280200450)]),
  (98724966112164, [(6,0x27000801210000c12080101200814404004a0)]),
  (29839990685998, [(3,0x80180808014400084a0)]),
  (63522779009075, [(5,0x81a004004440020c0800094402004a0)]),
  (91898387666999, [(3,0x810c010014400104a0)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 30 [(16,10,0xc0300c0700c030140300c3683c2803c0f03c0f),(16,4,0x7573503b3335b33b),(16,6,0x4c10530530410430410f60c3),(16,10,0xda4b00c0300407004010040000c1300c0100c01),(16,4,0x1f19111991119119),(16,12,0x3bfc3f2ff2ff24b00d00900100900100100100000100900b),(16,12,0x300300700700300300d003003036d3f3dfde53c7c3f48b),(16,4,0x77303373337d33d3),(16,12,0xb003003003005007003003005003003036d4f3ef003007),(16,4,0x3573503793335933),(16,10,0x540300c2100c1b05c1700c0305c0300c3683c24),(16,10,0x92e4b00c0305c150540305c0300c0300c0300c15),(16,12,0x3003036d4f3ef32fd3fda3de53c7c3f48b3bfc3f2ff2ff),(16,4,0x3335933b3335b335),(16,10,0xbfeffbfe4b92c2083c030141700c0500c0302403),(16,12,0xb0030030030070030030030050030030363c7c3f48b3bf),(16,4,0x37573333b3333533),(16,12,0x3003003007003003003005003003036da3da3c8fd3fda3),(16,4,0x573535b33335b33b),(16,10,0x40100429004010042305c01004230da4b08003),(16,10,0xbfc2309c0105c010040109401004170041700423),(16,12,0x1d0010010030030030010010030363c7c3f48bc3f2ff2ff),(16,6,0x1c70430c18410c10c1041841),(16,12,0x2700101d001001001000003001001003036d3fda3003001),(16,5,0x186a108461a8c230d421),(16,6,0x1d30c34c34c71c30c34c30f6),(16,11,0x49608acdd5b00601c0380700600c0181300600c01803),(16,6,0x441241041241041249041276),(16,10,0xbfeffbfe4b064090041700401004090240105c01),(16,12,0x110010030010010030030030010010030363c74dd3bfc3f),(16,6,0xc11c70430c78410c10c1041),(16,12,0x1001011001003001001001000003001001003036d3fda3),(16,6,0x4760c15c10410c9243043049),(16,5,0x3c4fb39e27f9cf739e31),(16,12,0x2ff2ff01c24b59bda3007007007007007011007007007007),(16,12,0xb00b00100100b00b00b0010010110363c748b3bfc3f2ff),(16,5,0xe5a15842b0ac3108421),(16,12,0x3c7c3f48b3bfc3f2ff2ff2ff24bd4fda3da3c8fd3fda300d),(16,12,0x3003005007003003003005003003036d4fda3ab732f00a),(16,4,0x733357b3333533b3),(9,12,0xd4fda3da3000000d3fda3005)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 322, 580, 776] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 322, 580, 776] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_322_580_776
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_322_580_784

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  (92380586547713, [(30,0x800640080184000460801018100205400081480020510008140800250100814020044882001208800480801112000844200091044004240041082800414200104880040c001102440040520010120023400200c0880013020004a08001240020448)]),
  (81229294910850, [(30,0x8068000118208006020401480200510040140808050104014020024820005202004448000910802044108010c040042810010902004140201048000c0c0003014000c048800d000103200040c10004302001050801013008004a00101241040450),(1,0x401c00)]),
  (8950211249411, [(21,0x3c00000e20002181001050100414020044a0040122002048202012024004480081108800441001109040040c10010240084050008d0040032030004908001140004448)]),
  (36670702525444, [(26,0x2068001019000046100081820100604001150008050820014088005012001402004488100120808044800411041004240005082000c14080104810040c0008d00002304020050810013001004a00801240300448)]),
  (74065399289349, [(10,0x164000098802005080041220000b400002c0881014200084c00081240040450)]),
  (82124088782214, [(17,0x3a0001064000818201006020021420008504020128008043000810a00104209001050000b400100c8040014201004900041141400448)]),
  (63433598317832, [(6,0x80610010102400834012005080801240800450)]),
  (66594493434889, [(19,0x10188000161000094100204a0004120208044208010c010042820010902004092001014200404a000c800083040002c0804013002004900081140080448)]),
  (73247093758858, [(10,0x20604000980801054000052802004090200c8080030401005080081300400450)]),
  (12101268941326, [(13,0x1190001062000118400046040005440000ca0000322001042088010242003040008c080081280200450)]),
  (108646601476244, [(3,0x80188001030200804c0)]),
  (19665417446807, [(3,0x40188008030400804c0)]),
  (101946018046105, [(13,0x41c000406040009808008540200128000844800111082004300100c8080014200044a01001241000448)]),
  (108876616475039, [(10,0x40620000380801054004014100404301000c1010030200104a00801140008448)]),
  (1288936600992, [(10,0x262000814400205081001120000c090004c1000214208004c00081280010450)]),
  (1967942867876, [(5,0x9410001302010050820013004004a0)]),
  (91412641841454, [(3,0x10014800403040008448)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 30 [(24,10,0x4010140100401004050040b02c0101c050040103c3692c2603c0f03c0f),(24,6,0x4105905904104704107614704504104b04b),(24,12,0xc7f3c730748b3bfc3f2ff2ff24b24b01900700101b00100100101900101b001001019001),(24,12,0x702100700700700f00700700f00700f00700f00f00700700700700f00f00f036d3f3df),(24,10,0x140501405014050140b02c0502c0b014050140f0dbef01c0703c0701c1b),(24,6,0x4514b2c1041041041d8b2cf2c52d92cb145),(24,10,0x4c0300c1300c030da4b09807014010040102c0101c0b014010140100401),(24,10,0xc3692c0300c1304c1300c1300c1b00c0300c1304c0300c0300c0306c03),(24,5,0x4a5a388c6918d6918fa318c6b18da3),(24,12,0x300500b0030030050030030363ef32fd3fda3c7f3c730748b3bfc3f2ff2ff24b003003),(24,6,0xc50c3d832cf0c50d12c30c31450c30c30c3),(24,10,0x92c030140d00c0500c030240300c030140500c0300c0300c0300c0302c03),(24,10,0x640300c0900c0302c0900c030640300c0302c0300c030340300c3692c22),(24,12,0x1001003036da3da3c8fd3fda3c7f3c730748b3bf2ff2ff2ff24b00300300900900d003),(24,4,0x351113191315111113331313),(24,10,0x1c030741f00c030640700c03064030640301c0300c030740300c3692c20),(24,12,0x1001001003001001001036d3fda3c7f3c730748bc3f2ff2ff2ff00300300701d007003),(24,6,0x4c30f60c14c10410417c10530410410416c1),(24,5,0x19e6718cf318c7338c6318f6338c63),(24,11,0x1207c0180302201c0180303a00c0180300e00c0180302200c0183649608acdd5b),(24,12,0x1001001001036d3fda3c7f3c73073bfc3f2ff2ff2ff24b00300300701d007003007003),(24,6,0xd8305504104124f0413c10410410430410c3),(24,5,0x39e2739ce779cef3bcef79ce73bdef),(24,12,0x3003003011003003036d3fda3c7f3c748b3bfc3f2ff2ff2ff01c24b59bda3007007017),(24,12,0xd4fda3da300300701d00700300300300301d00300301100700300301d003003003003007),(18,12,0xda3da3000000d3fda3c7f3c730748b3bfc3f2ff2ff2ff24b)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 322, 580, 784] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 322, 580, 784] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_322_580_784
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_322_580_1096

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  (91398517394691, [(21,0x11880000e101001820000e04000540401050084013001004a004012200084840201202001441080109040040c10010240084050008d004002c02000a800081283000490)]),
  (74361724900356, [(24,0x207000081a0004064000118401006042001404800500900130000448810012084004808201120040442004110400243000090a0100424000d08210041404010300044048004a8001414400204a0)]),
  (54720187442693, [(4,0x260208014200012a02000510)]),
  (82330248162694, [(27,0x4190002060804018100085400021480010508002141000850100214020804a01001210800482100111000144200051040804301001090010420900105040040c0101024000b400020b008082a008005104401280800490)]),
  (21673699457288, [(12,0x207000201840200602100122040048081011202004280020d00000ac010005100041280200490)]),
  (57980265434121, [(8,0x40700040112010042820010142004048004a800101440200490)]),
  (47319861299726, [(18,0x4640004188000461000054200015010021210200448002111004044108010a0018424004108200841401010302004090002c100902c000204a0)]),
  (72917912834834, [(12,0x1005008041280010482004120201044201010c0000c0520010120013400020c10000ac00008490)]),
  (40861004333971, [(12,0x20062020014024004c00005280008488000520840044200090140024048800c1002014400084a0)]),
  (54770531715220, [(5,0x2001a000086020002d000802a01000490)]),
  (52887383220894, [(3,0x215000012c00002490)]),
  (20365930439071, [(10,0x8006080003808010540000522000148081010c01004049000c100022c000104a0)]),
  (53601897876643, [(4,0x4062000110140042c00100510)]),
  (10459365447977, [(3,0x94800803040004b00)]),
  (83658046940332, [(3,0x21a0001030408004a0)]),
  (35953348988338, [(3,0x410121002c01000510)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 23 [(24,12,0x100700b00700700700100100b0363dfde5c7f3c7c3f30748b3bf2ff2ff24b24b02024b),(24,6,0x1c10413f62c70410531c704104104704b1c7),(24,10,0xdbef024010040700409054070040100401004070040901c070040702407),(24,4,0x11971111117197717977111f),(24,10,0xc0301c0301c0300c0300c0300c0300c0300c07044030da4b0801300401),(24,12,0x1001017036ea33dfde5de33c7c3f30748bc3f2ff2ff003003003011003007003009003),(24,5,0x484270a6e70842109c2939c2709ce1),(24,6,0x5d75cd4514513515cd35135734d34d351476),(24,12,0x300300300700b0030363dfde5de33c730748b3bfc3f2ff2ff01c24b59b01d00d00d00d),(24,6,0x65fd830c31c31471430c30c70c30c30c30c3),(24,5,0xca4e749ce739d273a52739d2739ce7),(24,13,0x6803c01e036003166c7df1030030f7dbcade31e3b0fc60e48b1dfb0fc5fe2ff125b53c7de009),(24,5,0x6b6f7bedad7beed7bdad7b5ed6b5ad),(6,11,0x7de002c5bef)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 322, 580, 1096] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 322, 580, 1096] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_322_580_1096
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_322_580_1104

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  (47694148319618, [(17,0x401c00080680100188080060202014041005008021300004488000321020043010010820024120003030000c05000301200414200804a0)]),
  (105707234493699, [(18,0xf00000388000860400414040105008401280100488040121002048202012028004410801090002412100103040040900050144002c00004508)]),
  (47425300765700, [(11,0x101900004610008182002060410012084004808041104002424004102408014201004a0)]),
  (29347530648966, [(4,0x804a0100111020014204004a0)]),
  (59667112039815, [(22,0x870000098800806080401500080508040140810050104014024004a0100122040048401012020024300005090002420802104800840900030140084048040b0000414201004a0)]),
  (70925141027342, [(10,0x461000118100105200081208008444010110404040c0040b0040014200204a0)]),
  (22644278861977, [(3,0x2112040014200044a0)]),
  (11911104243996, [(5,0x380801044804010a04002c00008508)]),
  (73692244386207, [(4,0xe0210011200022c000104a0)]),
  (54791449631550, [(3,0x811080802c004004a0)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 22 [(16,10,0x140d01c05004050040100405004010da4b0824b),(16,10,0xbfc01004050040501405004010040101c0100405),(16,12,0x900b009009009036ea3da3de5de33c7c3f30748bc3f2ff),(16,5,0x4a5294a52b4c5735a529),(16,12,0xc3f48b3bfc3f2ff2ff01c24b59b32f00900900b00900b011),(16,12,0x300900f003009003003003003009036d3fda3de5de33c7),(16,4,0x3b93fb93333333fb),(16,12,0x6da3de5de33c7c3f30748b3bfc3f2ff2ff24bd4f3ef003),(11,11,0x3ef65f62df7b2f00d66df7b2f)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 322, 580, 1104] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 322, 580, 1104] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_322_580_1104
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_322_580_1168

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  (9939411287168, [(24,0x20070008018804006100801820200602002142040050082013004004a01001220080482001111040044200810c04004281001050010412002103040040900110140044048200d00000a840040508)]),
  (47694148319618, [(10,0x2005100401408080501002130000444810010820804120800d001002840010508)]),
  (96911141471491, [(19,0x3c00000e2000218102025100041404010500840128010048800812080804808801110801441000904840040900050140023401000b000042840004508)]),
  (90918034320774, [(3,0x419000082841000508)]),
  (70580425295112, [(11,0x20184004060801014204004840101120000c28000505004040c0500b000202841000508)]),
  (18148582894094, [(3,0x410820102c01000508)]),
  (83151864475800, [(5,0x100180800143002010120802c00004508)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 20 [(16,12,0x3001001001001036c7f3c7c3f48b3bf2ff2ff2ff01c24b),(16,4,0x3131111159151131),(16,12,0xb00900500900500500d036d3fda3001007001001001001),(16,4,0x5d595555955955d9),(16,12,0xc7f3c7c3f30748b3bf2ff2ff2ff24bda3da3005005009009),(16,12,0x1005001001003001001001001001001036da3ab732f008),(16,3,0x249a5b2c9359),(14,12,0xda3da3c8f55bda3c8f00659bb7bda3c8f008da3)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 322, 580, 1168] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 322, 580, 1168] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_322_580_1168
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_322_580_1184

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  (94086376471680, [(22,0x400608080180804054010014020804c00081280080484020120800444410011080204301001090010412002103000440500110120803040002c080202c00002a108002820040508)]),
  (92384982192641, [(8,0x44880021120002441004108280041400110240803020400b00)]),
  (90025387933058, [(15,0x401c0008068020018800805010021220000c840005202020448008110420041402010480083040040a100802820010508)]),
  (35338507093251, [(16,0xf00000388000860400094400105010401280100488020120280044100090484004091000c104002c00010a100082820004508)]),
  (92757095917061, [(15,0x9880002602002144008050402014020104880041208000c4100210c000441210010302004048800b008001440040508)]),
  (68380193377670, [(24,0x106400401880020608006141001050200214040085008201280410484004120800144200051040804301001090010420900105020041210010300104050040b000082840100a082001441000508)]),
  (79394008301832, [(17,0x281c00080610080144002050200093002004881001210200480810112001041401010240043040400b000202840400a084001440200508)]),
  (66769918626825, [(3,0x39000083041000508)]),
  (102255090021389, [(10,0x162000414040024a000092021004412001082000b040008c080042c00008508)]),
  (42125736822932, [(3,0x218082002842000510)]),
  (13985087824025, [(6,0x4060400030120202840080a080021441000508)]),
  (9552713288867, [(3,0x418100042c00100510)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 20 [(16,12,0x50000010070010010363c7c3f48bc3f2ff2ff2ff01c24b),(16,5,0xa9d6508425094a12842b),(16,6,0x14104b145047041d852c5341),(16,4,0xb5d117b511151551),(16,12,0xd00100700100100b00b007001007001001036d3fda3005),(16,6,0xd871cd0470472470471c1047),(16,5,0x29425284a10c4a509c21),(16,11,0x5febfd7f81cab60140780501a0040080700a00400801),(16,12,0xb00b00b00b00b00b00b00b00d00b0150363c730748bc3f),(16,5,0x6ad6d5d5ab5adab6adad),(16,6,0x34b34d2cb2cb2cb2cb34b576),(16,12,0x9036ea3da300d00b00b00d00b01300d00b00b00b00d00b),(16,4,0xb9b9ddb99bbb99db),(16,12,0xc3f2ff2ff2ff55bc8f00d00900d00b01700900900b00b009),(16,12,0x36006ea3da359b55b32f00659b55b31f0063c7c3f30748b),(16,5,0x86230846108c6108c21),(16,12,0x100d001001036011fb4001fb4001fb4fb4011001011003),(16,5,0x8862d685ad086210c5a1),(12,11,0xb3756c00000ab6044068010020040680d)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 322, 580, 1184] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 322, 580, 1184] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_322_580_1184
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_322_580_1216

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  (67698130959488, [(22,0x200700080188020060808018080085080011410400500820130008048400092080044441001090000c208011050010412002103000440500110120803040002a108002820050508)]),
  (44395655379330, [(22,0x1007001001880800602040140808050104014020084c00011220001480801112002044110010a0000c2410010822004140a01048000c0c00030120102840200a084001440010508)]),
  (3452653110531, [(11,0x3a000105010401280100488020120280044110010a04004091000c100042840004508)]),
  (85908207606788, [(11,0x1019000046100081820080508100128040048202011200023040020a100101441200508)]),
  (20568701382022, [(12,0x1064004018400206080401810008508000328040048400051080022840100a080401441000508)]),
  (93164603968521, [(3,0x412100083041000508)]),
  (38601891060362, [(3,0x801024000a840400510)]),
  (14608814678411, [(4,0x24480041024000a820040508)]),
  (59718325291540, [(4,0x104050800a100012822000510)]),
  (89653998853028, [(3,0x2010242002820020510)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 21 [(16,12,0x100000100f0010010363c74dd3bfc3f2ff2ff2ff01c24b),(16,4,0x9113119313f13311),(16,6,0xc3041041045041d81241241),(16,3,0xe7924b26b2f9),(16,12,0x100500500100100100100100500100103658bd3fda3001),(16,4,0x571711151155b157),(16,12,0x30030030130110030363c73073bfc3f2ff2ff2ff01cda3),(16,4,0x9933339393393333),(16,6,0xc30c30c30cd443d83243249),(16,4,0x7377373333737339),(16,12,0x63c74dd3073bfc3f2ff2ff2ff24bda3c8f58bea3da3003),(14,12,0x59bda300000058bea3da359baaf32f00659b31f31f)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 322, 580, 1216] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 322, 580, 1216] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_322_580_1216
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_322_580_1288

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  (8950211249411, [(16,0xe20000944001050100414021004a0040122002048202012028004410801090002412100103040040900050140403041000b00)]),
  (142200615949, [(11,0x10018404006080081480020508080121004044801010a020041420010120023040010b00)]),
  (3340875336206, [(4,0x844400410824003040040b00)]),
  (108876616475039, [(4,0xe0200110c04003040008b00)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 17 [(24,12,0x1001003036008d3fda3d4fda3ab7006c7fda331f31f0083c7c3f48b3bfc3f2ff2ff2ff),(24,3,0x2df65924b25d3d9ac9),(7,12,0xd4fda3da300058b55bda3)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 322, 580, 1288] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 322, 580, 1288] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_322_580_1288
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_322_580_1296

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 17 [(31,12,0xd4fda3da3c8f58b55bda3c8f008b7bda3c8f006da3d4fda3ab732f008c7fda331f0063c730748b3bfc3f2ff2ff2ff)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 322, 580, 1296] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 322, 580, 1296] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_322_580_1296
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_322_580_2568

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 5 [(5,12,0xfa3c7fda331f31f)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 322, 580, 2568] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 322, 580, 2568] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_322_580_2568
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_322_580_2576

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 5 [(5,12,0xda3ab732f)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 322, 580, 2576] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 322, 580, 2576] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_322_580_2576
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_322_580_2688

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 5 [(5,13,0x59b5bdb68e206c8f)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 322, 580, 2688] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 322, 580, 2688] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_322_580_2688
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_322_580_2816

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 5 [(5,12,0x58b55bda3000000)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 322, 580, 2816] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 322, 580, 2816] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_322_580_2816
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_322_580_3080

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 322, 580, 3080] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 322, 580, 3080] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_322_580_3080
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_322_580_3088

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 322, 580, 3088] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 322, 580, 3088] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_322_580_3088
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_322_580_3200

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 322, 580, 3200] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 322, 580, 3200] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_322_580_3200
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_322_580_3328

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 322, 580, 3328] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 322, 580, 3328] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_322_580_3328
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_322_584_642

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  (22581952586880, [(22,0x20062010018402006080801808100540008148040050080112104004810011110042442100109001041100210240044048200c10000b020002a1000214801004c00011240100450)]),
  (46240579027459, [(29,0x3c002006400013880000e101001820200602004150020051000214100105020041404100488000520480044800211102004420801104002430080109040040c10010240014050010a1000094810024c000812810004908001140800320)]),
  (83709243071492, [(28,0x20680010190000461000818201006040011500000d100201420800502200140480050090013000044880041204080448010110805044100030c000242404010300023040002c08008284004251040013000024a00801242000320)]),
  (15138447991429, [(27,0x9a0000164000098808006080009808020520080142008050400413008004880003204400444000310402043020010a020041110010308004090801012000b022000a10010148200051000213000404a00101140400320)]),
  (30451424177542, [(22,0xe80040181010060200215000025009001210400444000510808043000810a0400424100105001041101010240023040010c08008284000852000213000404a00041141000320)]),
  (5241215615239, [(8,0x870004014040084c00020c0808028400025200041300080450)]),
  (10118065127688, [(13,0x81c0008061008014400104840101120000c2800410500104048020c0840014400104a00801240020320)]),
  (5203707300873, [(10,0x2520004121080040508010120083040002c0801014400044a00081140010320)]),
  (105671966137098, [(13,0x41c0000468004019000084c0001122002048400091042004280801030800304008052010014400204c0)]),
  (58429235671309, [(8,0x162000814200024c00202c1000092820004900801140004320)]),
  (64136898025998, [(13,0x544004050200054048004c00021110400430000904404040c1000c1000814800204a04001240010320)]),
  (66323602365968, [(10,0x8680100140480042801010500404050008c0800094800044c00009280800490)]),
  (44846002393874, [(6,0x10604000301400830401005200009300020490)]),
  (73927156411157, [(10,0x870000218801004842001050800405004052000814400044c00201240800320)]),
  (106241600282776, [(3,0x401050000b0408004c0)]),
  (63446516802206, [(3,0x94404003020200520)]),
  (28590569888041, [(3,0x1010500803042000520)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 33 [(16,9,0x380c0e030180c0e360783c1e0f078d3ffff),(16,4,0x3393377339f33973),(16,6,0xc514334d5450c33760c71c3),(16,5,0x194a318ca318e63195a3),(16,6,0xc53430c51430c91c30c31f6),(16,6,0xc31f60c51430c31430c31c3),(16,5,0x1946319763194a71a4e3),(16,9,0x38140e0f038dbffff018140a030180c0a03),(16,4,0x57755555d555575d),(16,12,0x30070364cd30748b3bfc3f2ff2ff00d005005007005005),(16,4,0x5333503553739733),(16,6,0x2471473c7d831430c30c31c3),(16,4,0x557d5755d5705575),(16,6,0x1452492491493cfd85147145),(16,5,0x2cca5495e5294a5796a5),(16,11,0x600c0180f06c0900780f01e03c07cff9ff56df7805),(16,5,0x18c634cc6918c6318c69),(16,9,0x8040601018046dffff80c12030180c0609),(16,4,0x1911331b31111339),(16,12,0x10030010363c74cd30748b3bfc3f2ff00b009003001001),(16,3,0xed9ecb25be4b),(16,11,0x3fe08a7fcff7decbe7fbdf00600c0080100200400801),(16,9,0x180402010080c06170b8042a01018046dff),(16,10,0xefeffbfc1b05c0300401004190040300c0300415),(16,12,0x70361ff1ff0224ff55b3efc8f4ff3df5213c74cd30748b),(16,4,0x5555d555575d757f),(16,12,0x4cd30748bc3f2ff2ff00d00500500700500500500700d005),(16,10,0xc0300c0300c0300c030240700c0300c070dbc7),(16,11,0x6d3fdef80300600c0180300600c0180700600c02805),(16,4,0x7797d707799777f7),(16,6,0x1493cfd871c73472493475c9),(16,5,0xa94a5295252a4a54a529),(16,11,0xe06c038363fe7fc124ffab60140281300a01404805),(16,5,0x294a529625294a72ece5),(16,6,0x5704304307644515b145147),(16,5,0x872118c6158c2108467),(16,12,0x30010030010363c74cd3073bfc3f2ff2ff00b007003001),(16,4,0x5333153131137191),(16,11,0x120040280102e0041b4ff7be00c0180100200400801),(16,3,0xa6fa6d269179),(16,6,0x45441741141641d85141041),(16,3,0xa4926da6d269),(16,11,0x9fef7e90bc760f22ddfd015febfc0e1ff3ff3fdf7805),(16,12,0x10030010364cd30748b3bfc3f2ff2ff01c4ff55b3efc8f),(16,4,0x3331b31113371913),(16,11,0x201c008170020da7fbdf01600c0080100200400803),(16,5,0xfceb0ace10840739c29),(16,6,0x5510610510590761c7041049),(16,5,0x84210d6b50c62108431),(16,12,0x55b3ef32f00a3c74cd30748b3bfc3f2ff2ff4ff55b011011),(10,11,0x27fcffab6fbc000009fef7e7fcff)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 322, 584, 642] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 322, 584, 642] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_322_584_642
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_322_584_656

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  (92505336093700, [(28,0x20680010190000461000818201006040011500000d10020142080050220014048005009001300004488004120440048082011200404420041104080428000508208040c0400c40002304004251000414104004c0400920a000320)]),
  (111895471236613, [(25,0x9a000016400009880002602008148020050802014100014c00041220000c811001110000c4100810c0200411100103020040480c2d000202c00040520810142104050400213001404820301140400320)]),
  (56833260793222, [(30,0x854000214800105080021410008502002140400a500804120400144420011080804300049082400414004104440040c0101024000b400100c800803100008c100182c00008520400142001050400213001104a004412084104504000c80010304),(5,0x3a0001064000818201006040401808)]),
  (110794390601991, [(27,0x21c004006802001840080608040142010050104014020084c01001220000c811001202000c4100210c008040c00210240084048020c800083100040b000019480010510002142001050400413000024a00201140010304)]),
  (13999775175689, [(28,0xe400005840040608010181000252002014082005008003300010480840112020043004010a080041404010248004050800d008003202000c400083040800b00010144005050408013002004a050012080204500040c80080304)]),
  (61702238444298, [(28,0x107000011a00100640010184000260200094800084c0001122002044400211080024411001082040411088103020040900090128003102000c100102c00180520100144018050800214100204c000812084004500200c80004304)]),
  (90511662688782, [(21,0x4188000460400054080015010005402000c880003204000c80810110440043001010300024052000c804003040040b0000a14800084c000812802084500040c80004304)]),
  (111238371706131, [(17,0x2180800851020014200085022001404040448100110820042800110820084050020c40020144001050808013000084a00801140210304)]),
  (82514920432792, [(17,0x58804006080021440008500801112000240502010120403200040c40000b040200b00100148040050840014108004820080c80800304)]),
  (83219959062681, [(11,0x8010c002042810010440083200010c40800148000851040014200044a00401208008304)]),
  (73727678954906, [(15,0x388008051001012021004140020d000403100004c101002c0010052000814400404c004012800804820400c80008304)]),
  (57355425496480, [(12,0x2007000009880020501000520204042804010500084048004c1000814800085080101280800320)]),
  (27729970616609, [(3,0x2188000414210004c0)]),
  (55291468448290, [(4,0x1042800205200021300004450)]),
  (101372134589603, [(3,0x8010a02002c00002520)]),
  (18389708644644, [(3,0x94401001280010320)]),
  (4984991996966, [(3,0x210a00082c00010508)]),
  (73949833747367, [(3,0x38100009420100320)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 30 [(16,6,0x1452451451491f63cf3cf3f4),(16,4,0x5d75555555557795),(16,10,0x1c0901405014050140501405024070da0f01c05),(16,10,0xa2c070140503407014050140503c050140501407),(16,6,0x1451c73c514f14514514f1f6),(16,6,0x2492f61c51511c514014f145),(16,4,0x9ff9f9b99b99b9bb),(16,6,0x14514514d1f62cb25524924b),(16,5,0x394a52c4a5294e7294b3),(16,12,0x900b036c8f3df3c7c3f30748b3bf2ff2ff00700500500d),(16,4,0x5555b99555955555),(16,10,0x14050140901c36fbc050140d024050140501411),(16,4,0x5555555779559955),(16,12,0x303600f00f00f00f00f030e07d4f005005011005005005),(16,4,0x3555393533953359),(16,6,0xc11490f62c30c3245143143),(16,3,0x2c92c92592cd),(16,6,0x34514514d1495f62c1043041),(16,5,0x2b525294bf294a52a4a5),(16,6,0x410c10410450c11490f65c5),(16,6,0xf62c104d0410430410c1041),(16,4,0x1311113131153159),(16,6,0xc32d10f62c10430410430c1),(16,6,0x8c00d10c35d10d70c30d72d7),(16,6,0x2410492c12492f62c30c32d1),(16,5,0xd4210ad210842108421),(16,12,0x500500100500900b036c8fc3f30748b3bf2ff2ff00b001),(16,3,0xa69249269349),(16,11,0x120140280501a0140481106d56df780100203400801),(16,5,0x294a5894a5294a9295a5),(16,6,0xc50c32451430c5243d85149),(16,5,0x78c6929463a8c6529469),(16,6,0xc50c32430c5243da23cf3cf),(16,4,0x3339553535533399),(16,6,0x1c51c91451c5145145247d8b),(16,6,0x243d87145347145145145147),(16,4,0x3553337935395335),(16,6,0x1430c53c3d870c30c71490c3),(16,4,0x55033553337f333f),(16,6,0x14315b1430c5343d870c30c7),(16,3,0x6dfb5db6befb),(16,12,0x90050030030050090030363df3c7c3f30748b3bf2ff007),(16,4,0x5353355533793533),(16,10,0x1c0502405014050140901c36fbf2f01c0301c05),(16,4,0x7555555557757955),(16,6,0x2490c50c32450c31490f6145),(16,10,0x83c2400c03024050140300c03014050140300c03),(16,10,0xc1500c0500c0304c0500c030141100c3683e0f),(16,10,0xbfeff02c0300c0302c0501403044030140500c0b),(16,11,0xe0d94d81ea1f56df7d31a5f43defbc79bac1e45bbf),(16,4,0x557757f57555555f),(16,6,0x4c71c91f61c51571c51403c5),(16,4,0x9fff7777779f77f9),(16,12,0x90070363df3c7c3f30748b2ff2ff007007009015007007),(16,4,0x5557579557555555),(16,12,0x5005005009017036c8f007015007005005005005015005),(16,5,0x2d4a52a5a54a4a5694a5),(16,11,0x600c0280f0060d94d820b3756c0280501a02402805),(16,4,0x5033553337f33f55),(16,6,0x410492c12492f61c30d91c5),(16,5,0xd4210ac210842108421),(16,6,0xc70cb0db2d50c31cd0f62c1),(16,10,0xbfeff01c0300c0d01c070340300c0d01c0700c07),(16,12,0x100100900b00100900900b036c8f58b3df3c74dd3073bf),(16,4,0x11b1111111111b11),(16,12,0xc8fe173df3c7c3f30748b3bf2ff2ff01c59b3ef00100100d),(16,12,0x10010050010090010010050050010050090070363efe39),(16,12,0x18d4f001001011001005005005001005001001001001001),(16,12,0x210050050030030050110030363df3c7c3f48b3bf2ff2ff),(16,5,0x2940388c6528c6788c63),(16,6,0x4452c55c514514544bd870c7),(16,10,0xfbc050141102c0500005044050140502c0b01417),(16,6,0x1c51cf1474cf14514514f1f6),(16,12,0x2ff2ff018d4f005005011005005000005005005005005007),(16,11,0xe01c0480b01202c0380701201c1b3df78ec1e45bbf),(16,5,0xa9ce95a6a749ce739d2b),(16,12,0x100100100900100101500b0010070090070363efc8f007),(16,12,0xd4f00100101500100900b009001001001001001001001001),(16,12,0x500500300300500d0030363dfc3f30748b3bf2ff2ff018),(16,5,0x28c71194a538ce328c7d),(16,12,0xb00d01700b01500b00b00b00d00b036c8f007003007005),(16,5,0x5b5715ae2d6b56b6b56b),(16,11,0xe0140280700a04c0280500a0140280d00e0daad80b),(16,10,0xbfeff0140501c050140504405014050140701c05),(16,12,0x500500500500500900b036c8f00a3df3c7c3f30748b3bf),(16,5,0x29625294ab2a5252aca9),(13,12,0x3ef000c8f58b55b3ef011009005005)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 322, 584, 656] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 322, 584, 656] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_322_584_656
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_322_584_672

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  (110576937051264, [(28,0x200700080188020060808018081405400401480400500820130000448400052040044440101108020430100109001141100050240044048200d000803040002c08000a840040520010142084050404013001004900081208004450)]),
  (47935245407618, [(30,0x8068020019000046082001808100540040148020051002014040084c00003210008481000520202044800811042004300801044000c0c0003014000c048800d000103100040c100143020400a10008148010051001014120004820101141400310),(1,0x401c00)]),
  (30932684938244, [(30,0x20680010190000461000818201006040011500000d1002014208005022001404800500900130001048110012020404480101108010441040909000142084010301003100008c10000b020020a10000944001050450013002004902009208008310)]),
  (15791283250693, [(25,0x49a000016400009880002602008148020050802014100805009001210000c810003104020430080104440040c0801012000b400002c080101482000510010142004050400213000404820101140008310)]),
  (30451424177542, [(30,0x10508002141000a50080053004004840041204001448100111000144200051040804301001090012420900105001041110010300404090002d000403200200c400023040010c080282840008520400142001050410213001004821041140400310),(7,0x3a00010640040188002060804018101006020021500)]),
  (40388082011145, [(21,0x39000016100009480080502004121001048080050c0800414040102480040508010128003202000c400083040002c08010148002051000414102004904001208020450)]),
  (79283687070474, [(17,0x41c001406100009480400480900108220040900090120403402000c808003102000c10240284008052010014400805080081300c00450)]),
  (33345472536971, [(20,0x1680200190000260400114400045020009120000c300021082000c1100410300104090020d000013101000c10020148040050800094110404904001140100310)]),
  (5652677538061, [(12,0x4006200011840400602008142008048084011042004050004c4008030400025088001240200450)]),
  (98997981252110, [(18,0x10620010184000460400054200015012001300000c8080211100404410200d002003200040c40400304002852080013000084900101140050310)]),
  (80030376678162, [(19,0x80184000860200814200105010041202000c4400030148004048004d000023100020c100102840100520040142000250400093000204900081141000310)]),
  (38086488491283, [(8,0x850220014040084050009012000b200080a102001140400310)]),
  (30639316292118, [(8,0x4070000034080024050800d008003020008a100081300200310)]),
  (44684915597464, [(3,0x4010500103100080490)]),
  (48036123844761, [(10,0x1070001018100105020010c40020284200052000214420005081001241000310)]),
  (58860649670042, [(8,0x8051004010500083400800c8000814801005082001240100310)]),
  (91627968799135, [(3,0x4010500402840040490)]),
  (57355439682976, [(6,0x262000814400043100010a100801440008508)]),
  (18389750554916, [(5,0x21880002502002052008014408004c0)]),
  (62473060101158, [(3,0x214404003200002a10)]),
  (57298438644520, [(6,0x2051000030500803400008c401002840080510)]),
  (50047477812651, [(4,0x10414001101440014400104c0)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 30 [(16,10,0xc090240300c0900c030d80f03c0f03c0f0c28b),(16,5,0x3cc6f18c6778ce318d23),(16,6,0xc31430c52430c90c3d830c3),(16,6,0xd830c31c50c50c30c51c50c3),(16,5,0x294a5294a5797ef2beb5),(16,6,0x149547d9d1454c5145545153),(16,4,0x7557555555555597),(16,6,0x1452430c90c3d99145245145),(16,3,0xf5d6ddf6b6eb),(16,6,0x5491c72492471c9547d830c3),(16,6,0xd9d1c71d524f0073c71d51c7),(16,4,0xf373393399933933),(16,12,0x30748bc3f2ff2ff00300300300701300300f003003003007),(16,10,0xc0300c0000c03014050240300c0900c030dbc7),(16,6,0xc3d830c71431430c31470c5),(16,4,0x9f39333933999339),(16,10,0xc030240300c36fbc0300c0904c0300c0300c03),(16,4,0x3359535333533559),(16,6,0x2492492492575f60c32433c3),(16,5,0x9a6694fd29bcd299a529),(16,6,0xc32430c92490c32430f6249),(16,5,0x7bc6798de31bce778ce3),(16,6,0xc104304104304307680f3cf),(16,4,0x1331b19119b31113),(16,6,0x4104b24104104904904b076),(16,6,0x510760492412c13c10492c1),(16,5,0xa6a10842d485210a429),(16,6,0x49043043076049241341240),(16,4,0xb1911b3111131131),(16,12,0x10030010030010363c7c3f30748bc3f2ff001003003001),(16,5,0x85371842118c2118429),(16,11,0x120240480901602c1b3ef65f62c0080300203400801),(16,5,0x4a52b9a5294ad294a529),(16,6,0x430412410c10c1d8924b249),(16,4,0x1d19117f31311331),(16,10,0x403004010240100c0100c010da0f83e0f09003),(16,4,0x331b19139b311131),(16,12,0x10090010030010030010363c74dd30748bc3f2ff2ff001),(16,4,0x1113595311331131),(16,11,0xc00801012004018010060041b50f00200c00805),(16,3,0x669a5dec92d9),(16,6,0x430c10430412410c10c1d83),(16,11,0xa1f56df7803006004028010020040180500a00c00801),(16,6,0x411450410452c11412c1d9e),(16,6,0x441d81145045045045545041),(16,5,0x8d4210862f0c42ff85e1),(16,6,0x2c13c12c1d813cf05104f00f),(16,5,0xbc2f7cc21085610cc2f),(16,12,0x50010150010363c7c3f30748b2ff2ff00100f00b00100b),(16,6,0x155145041045141045045841),(16,12,0xf00500b00b00b0363efc8f58b001005001005001001001),(16,5,0x2c4a529565296652acbb),(16,6,0x4c13df04f0550761454453d1),(16,5,0x985e17cdf30cc219bc21),(16,10,0x240101c0102409004070041500436a6c2003c01),(16,5,0x9ce16852039ea10842d),(16,6,0x14714514514516b1c536b1f6),(16,6,0x55076345165145147145145),(16,6,0x1e54c104104d0411c1249047),(16,12,0x10363c74dd307c3f2ff2ff00100700700100d001009001),(16,5,0x2842129421284a909435),(16,11,0xa0040c80106d62c008050020140080100201404805),(16,4,0x5751111551051591),(16,6,0x45241141541d85141141141),(16,3,0xa49b6924da4d),(16,12,0x30010363c7c3f30748bc3f2ff2ff01c59b3ef005005001),(16,4,0x9511133111159131),(16,12,0x500100b001036c8f58b001003001005001001001003005),(16,4,0x5551111551111591),(16,10,0x1409024050240b02c36fbc05014010140100401),(16,4,0x99b59555955595b5),(16,12,0x10150010363c7c3f48bc3f2ff2ff018d4f005005009005),(16,5,0x4a6a1085a90a4214a429),(16,11,0x12004048010220041b58b0020240080d00200000823),(16,5,0x5e9a84210b52148429),(16,10,0x3c0902409024090241103436fbc090240103401),(16,5,0x4a5206a5354a5296a6a9),(16,12,0x300300d0030030363c730748bc3f2ff2ff018d4f009009),(16,6,0xc31450c50c30c31430c5169),(16,12,0x2900300300b0030030363efc8f58b00d003023005003003),(16,3,0x6ed75b6dd6ed),(16,12,0x3001036c3f30748bc3f2ff2ff018d4f00300302300301d),(16,5,0xe8c2108c211842948461),(16,11,0x200c008030020dac58010060040680100200401809),(16,4,0x1373111131031199),(16,6,0x4134b0430430760c304b049),(16,4,0x1b1113b311113113),(16,11,0x1202404809012024048090120240580b06d56c01803),(16,10,0xbfc090240b024090241f0240b04c09024090240b),(16,12,0x90030030090030030363ef32f00a3c7c3f30748bc3f2ff),(16,4,0x3595353333953355),(16,6,0x2492492492495cdd832430c3),(16,6,0x3492499c92575c9249349249),(16,6,0xc30410c10492410c10c1d89),(16,11,0x2c580101a004008010520240481900600401801),(4,10,0x3ef)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 322, 584, 672] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 322, 584, 672] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_322_584_672
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_322_584_772

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.Palette := [
  (40223225259136, [(24,0x2007001001a00200640080182004054004014804005008201220080484001111004044200810c0400424004504400440500110120803040002c08000a84004052001014200084a00401240004450)]),
  (94787932508673, [(24,0x8406400801840004608010181002052000834080044880021120000c4208010c00104209001050002411200103000440920010148004048004c400803020080a1000094801005082001282000490)]),
  (50181899388163, [(14,0xe2000038400086040009440010502020120240044810010304004090010a100009480004508c001242000450)]),
  (56771151043588, [(26,0x40640008188000461000818201006040011500080508200140880050120014020024a0001122040048082011200024240005082000c1104010301004050400c400023040020a1001014402005080401280200490)]),
  (77366081136133, [(9,0x9880002602020144008050404012028004280002c082101480040450)]),
  (83223603457414, [(19,0x3a001006040401808010508002141000850200214040804a01001210020428004108240040c0200c4000430200a0a1000414810005080401280410450)]),
  (30448250881288, [(17,0x81c002005100101420000ca010012100084808101120000c2800410500404090100c100083020080a1000114412005080041280200490)]),
  (57980248674441, [(13,0x2018080025200041210010480820110820043004010a000141404010248003100020c100011480040510)]),
  (8914942892810, [(13,0x11a0004061000094040024a000812104004208801030002404a000c408003042008c080201480400510)]),
  (74583735378315, [(14,0x1680000981000451000114200045020801210000c300004c40400304008052040014404005080201280040490)]),
  (11360381835790, [(12,0x462000118400104a000032020084440040c404003040008c0800a14800204a00021240040450)]),
  (106452967150098, [(8,0x105010003110020428200101200231001005200401420020490)]),
  (45973566147092, [(5,0x5a008006020040c400081481000490)]),
  (53131802682775, [(5,0x98082004090080c100011280200450)]),
  (88649412665496, [(3,0x111202001280080450)]),
  (81938581594527, [(4,0xe02040101208014400104a0)]),
  (36473308689824, [(3,0x100110808014400204a0)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.StartStep :=
  E19InsideLowCompact.decode 30 [(16,10,0x40102c0102c1b004010da0f0900f03c0f03c0f),(16,5,0xad42b5856b0ac21af421),(16,6,0x1450412c12c1145041d81041),(16,6,0xd810411450450012cb04b041),(16,4,0x1b11511191b15511),(16,12,0x30748b3bfc3f2ff00100100100500500100500900100500b),(16,12,0x500500100100100b00100b0010050050010010363c7c3f),(16,12,0xd3f3df00100100500500100b00100100b00500b00100b001),(16,12,0x100d00300300100500300100103602020fe07d4f3ef32f),(16,5,0x9461180adb85a109461),(16,6,0x450410570c30450c1076041),(16,10,0xbfeff004010040500c0100c190140305c0105401),(16,12,0x30070030070170363efc8fd3f3dfe293c7c3f30748b3bf),(16,5,0x3cc6739c7338ea31dc63),(16,12,0x3003001003003001001036020e07019003007003003019),(16,4,0x3130db7171173111),(16,6,0x1e14c71cd1c73477f6041047),(16,5,0x6cce739cff69ce739da7),(16,12,0x10030030010030030010010363c7c3f30748bc3f2ff2ff),(16,4,0x31b1db3717173111),(16,12,0x1001003003001003003001001036d3f3df001001007),(16,5,0xd461185ab585610b461),(16,6,0x3471c10410473411cd041d81),(16,11,0x51766ead80100201c038010360040680700e00403801),(16,12,0x700d001001036d3f3dfe293c7c3f48b3bfc3f2ff2ff01c),(16,5,0x6cce1385a76842d09da1),(16,10,0xc0300c0300c0300c36fbc010040701c0100001),(16,5,0x1806b59ce71ace3b8d67),(16,12,0xd3f3dfe293c730748b3bfc3f2ff2ff01cd4f00b003007003),(16,12,0x700700f00f00f00700700f00700700f0070110363efc8f),(16,12,0x1cd4f01100700700701300f00f007007007007007007011),(16,12,0x1003003001001036d3f3dfe29c3f30748b3bfc3f2ff2ff),(16,5,0xa5310c4214840148463),(16,6,0x3c144f0513c1076041243043),(16,5,0xac42f0ce710c42f78421),(16,12,0xe2d3ef32f00a3c7c3f30748b3bfc3f2ff2ffd4f55b001001),(10,12,0xe07d4f0003ef000000d3f3dfe07d4f)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.one_path_spec 1 [42, 140, 322, 584, 772] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.verified true [42, 140, 322, 584, 772] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_322_584_772
end

set_option maxRecDepth 28000 in
set_option maxHeartbeats 65000000 in
theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8_H1_R1_H4_R1_H3_R1.H1 := by
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_208_784_2368.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_208_784_2592.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_208_784_2624.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_208_784_3080.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_208_784_3088.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_208_784_3104.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_208_784_3136.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_208_784_3200.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_208_784_3328.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_208_800_1344.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_208_800_2368.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_208_800_2568.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_208_800_2576.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_208_800_2624.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_208_800_2688.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_208_800_3080.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_208_800_3088.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_208_800_3104.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_208_800_3136.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_208_800_3200.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_208_800_3328.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_208_832_2336.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_208_832_2568.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_208_832_2576.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_208_832_2592.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_208_832_2688.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_208_832_3080.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_208_832_3088.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_208_832_3104.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_208_832_3136.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_208_832_3200.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_208_832_3328.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_208_2336_2568.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_208_2336_2576.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_208_2336_2624.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_208_2336_2688.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_208_2368_2568.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_208_2368_2576.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_208_2368_2592.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_208_2368_2688.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_208_2568_3136.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_208_2568_3328.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_208_2576_3104.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_208_2576_3136.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_208_2576_3200.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_208_2576_3328.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_208_2592_3200.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_208_2592_3328.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_208_2624_3200.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_208_2624_3328.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_322_530_580.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_322_530_584.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_322_530_672.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_322_530_704.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_322_530_772.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_322_530_776.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_322_530_800.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_322_530_1060.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_322_530_1072.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_322_530_1092.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_322_530_1096.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_322_530_1104.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_322_530_1154.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_322_530_1168.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_322_530_1184.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_322_530_1216.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_322_530_1284.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_322_530_1288.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_322_530_1296.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_322_530_1312.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_322_530_2624.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_322_530_2688.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_322_530_2816.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_322_530_3104.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_322_530_3136.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_322_530_3200.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_322_530_3328.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_322_532_584.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_322_532_672.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_322_532_704.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_322_532_776.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_322_532_800.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_322_532_1060.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_322_532_1072.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_322_532_1092.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_322_532_1096.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_322_532_1104.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_322_532_1168.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_322_532_1184.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_322_532_1216.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_322_532_1284.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_322_532_1288.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_322_532_1296.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_322_532_1312.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_322_532_2592.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_322_532_2624.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_322_532_2816.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_322_532_3104.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_322_532_3136.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_322_532_3200.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_322_532_3328.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_322_548_642.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_322_548_656.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_322_548_704.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_322_548_776.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_322_548_784.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_322_548_1072.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_322_548_1104.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_322_548_1154.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_322_548_1168.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_322_548_1184.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_322_548_1216.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_322_548_1288.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_322_548_1296.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_322_548_1312.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_322_548_2568.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_322_548_2576.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_322_548_2688.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_322_548_2816.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_322_548_3080.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_322_548_3088.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_322_548_3200.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_322_548_3328.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_322_560_580.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_322_560_584.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_322_560_642.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_322_560_704.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_322_560_772.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_322_560_776.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_322_560_1092.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_322_560_1096.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_322_560_1104.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_322_560_1154.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_322_560_1168.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_322_560_1184.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_322_560_1216.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_322_560_1284.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_322_560_1288.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_322_560_1296.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_322_560_1312.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_322_560_2624.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_322_560_2688.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_322_560_2816.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_322_560_3088.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_322_560_3104.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_322_560_3136.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_322_560_3200.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_322_560_3328.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_322_580_656.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_322_580_776.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_322_580_784.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_322_580_1096.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_322_580_1104.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_322_580_1168.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_322_580_1184.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_322_580_1216.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_322_580_1288.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_322_580_1296.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_322_580_2568.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_322_580_2576.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_322_580_2688.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_322_580_2816.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_322_580_3080.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_322_580_3088.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_322_580_3200.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_322_580_3328.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_322_584_642.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_322_584_656.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_322_584_672.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_push E19InsideTwoLowPart_42_140_322_584_772.tail ?_
  exact OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R8.range_nil
