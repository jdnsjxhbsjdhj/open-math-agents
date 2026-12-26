import OMAReductions.R_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R5_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1
import Mathlib

/-!
# Two opposite pairs at slot 0: one group of cell pairs

Proof of Erdos504.erdos_504.variants.sendov.R1.H1.R1.H2.R5.H3.R1.H2.R1.H1.R1.H2.R1.H2.R1.H3.R1.H2.  The group: i + 1 < j ∧ i' + 1 < j' ∧ j - i + (j' - i') = 6 ∧ ¬(j + i' ≤ i + j' + 0 ∧ i + j' ≤ j + i' + 0) ∧ i + j ≤ i' + j' + 3 ∧ i' + j' ≤ i + j + 3 ∧ ¬(i + j ≤ i' + j' + 1 ∧ i' + j' ≤ i + j + 1) ∧ ¬(9 < i + j + i' + j' ∧ i + j + i' + j' < 15).

* `mask` gives the directions that a word allows.  Each point has at most eight words.
* A certificate selects some points and gives a propagation program.  The kernel runs it on two packed
  numbers: 34 bits for each pair of points, eight masks for each point (`cert_ok`).
* A certificate excludes each empty class that it does not use (`cf_cert`).
* The exchange of the signs and the reflection `t ↦ 1 - t` are symmetries of slot 0 (`Cf.comp`, `Cf.refl`).
* `covB` checks that for each pair of cell pairs the 17 certificates exclude every empty class.
-/

-- Credit: @bigdegenenergy

namespace OMA.P_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R5_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2

def CT : ℕ := 0xd70d50d30d10cf0cd0cb0c90c70c50c30c10b30b10af0ad0ab0a90a70a50a30a108f08d08b08908708508308106b0690670650630610470450430410230217d67d27b26b27ce7ae6ae78e68e58e7ca7aa6aa78a68a58a76a66a56a46a7c67a66a67866865867666665664667466465464463467c27a26a27826825827626625624627426425424423427226225224223222227d47d07b06b07cc7ac6ac78c68c58c7c87a86a87886885887686685684687c47a46a47846845847646645644647446445444443447c07a06a0780680580760660560460740640540440340720620520420320220

def MT : ℕ := 0xc7ff080000000000087ff180023ffc4000c7ff080000000000087ff180023ffc4000100063ff800000000300043ff880011ffe100063ff800000000300043ff880011ffec1ff0e0030ffc300081ff1e0020ffc7000c1ff0e0030ffc300081ff1e0020ffc70001c0060ff8600187fe3c0040ff8e00107fe1c0060ff8600187fe3c0040ff8e00107fec07f0f80303fc3c00807f1f80203fc7c00c07f0f80303fc3c00807f1f80203fc7c001f00603f8780181fe3f00403f8f80101fe1f00603f8780181fe3f00403f8f80101fec01f0fe0300fc3f00801f1fe0200fc7f00c01f0fe0300fc3f00801f1fe0200fc7f001fc0600f87e01807e3fc0400f8fe01007e1fc0600f87e01807e3fc0400f8fe01007ec0070ff83003c3fc080071ff82003c7fc0c0070ff83003c3fc080071ff82003c7fc01ff0600387f81801e3ff040038ff81001e1ff0600387f81801e3ff040038ff81001ec0010ffe3000c3ff080011ffe2000c7ff0c0010ffe3000c3ff080011ffe2000c7ff01ffc600087fe180063ffc40008ffe100061ffc600087fe180063ffc40008ffe10006f1ff0200000000000e1ff060038ffc1000f1ff0200000000000e1ff060038ffc1000040078ff8000000000c0070ff82001c7fe040078ff8000000000c0070ff82001c7fef07f03803c3fc0c00e07f0780383fc1c00f07f03803c3fc0c00e07f0780383fc1c000700783f81801e1fe0f00703f83801c1fe0700783f81801e1fe0f00703f83801c1fef01f03e03c0fc0f00e01f07e0380fc1f00f01f03e03c0fc0f00e01f07e0380fc1f0007c0780f81e01e07e0fc0700f83e01c07e07c0780f81e01e07e0fc0700f83e01c07ef00703f83c03c0fc0e00707f83803c1fc0f00703f83c03c0fc0e00707f83803c1fc007f0780381f81e01e0ff0700383f81c01e07f0780381f81e01e0ff0700383f81c01ef00103fe3c00c0ff0e00107fe3800c1ff0f00103fe3c00c0ff0e00107fe3800c1ff007fc780081fe1e0060ffc700083fe1c00607fc780081fe1e0060ffc700083fe1c006fc7f0080000000000f87f01803e3fc0400fc7f0080000000000f87f01803e3fc040001007e3f80000000003007c3f80801f1fe01007e3f80000000003007c3f80801f1fefc1f00e03f0fc0300f81f01e03e0fc0700fc1f00e03f0fc0300f81f01e03e0fc070001c07e0f80601f87e03c07c0f80e01f07e01c07e0f80601f87e03c07c0f80e01f07efc0700f83f03c03c0f80701f83e03c07c0fc0700f83f03c03c0f80701f83e03c07c001f07e0380781f81e03f07c0380f81f01e01f07e0380781f81e03f07c0380f81f01efc0100fe3f00c03f0f80101fe3e00c07f0fc0100fe3f00c03f0f80101fe3e00c07f001fc7e00807e1f80603fc7c0080fe1f00601fc7e00807e1f80603fc7c0080fe1f006ff1f0020000000000fe1f00603f8fc0100ff1f0020000000000fe1f00603f8fc010000407f8f80000000000c07f0f80201fc7e00407f8f80000000000c07f0f80201fc7eff0700383fc3c00c0fe0700783f83c01c0ff0700383fc3c00c0fe0700783f83c01c000707f8380181fe1e00f07f0380381fc1e00707f8380181fe1e00f07f0380381fc1eff01003e3fc0c00f0fe01007e3f80c01f0ff01003e3fc0c00f0fe01007e3f80c01f0007c7f80801e1fe0600fc7f00803e1fc06007c7f80801e1fe0600fc7f00803e1fc06ffc70008000000000ff8700183fe3c0040ffc70008000000000ff8700183fe3c004000107fe380000000000307fc380081ff1e00107fe380000000000307fc380081ff1effc1000e3ff0c0030ff81001e3fe0c0070ffc1000e3ff0c0030ff81001e3fe0c0070001c7fe080061ff86003c7fc0800e1ff06001c7fe080061ff86003c7fc0800e1ff06fff10002000000000ffe100063ff8c0010fff10002000000000ffe100063ff8c001000047ff8800000000000c7ff080021ffc600047ff8800000000000c7ff080021ffc6880011ffc0000000000000000000000000080031ffc00000000180021ffc40008fff8e00107fe300043ff000000000000000000e00307fc3000c3ff1e00207fc700083ff82001c7fc000000008600187fe100063ff02003c7fc000000000600387fc1000e3ffe200047fc0000000000000000000000000c2000c7fc00000000c600087ff100023ff8f80101fe3c0040ff000000000000000000f80301fc3c00c0ff1f80201fc7c0080ff83801c1fe0c0070ff8780181fe1c0060ff03803c1fc0c00f0ff0780381fc1c00e0ffe380041ff8c0010ff00000000000000000c3800c1ff0c0030ffc780081ff1c0020ff80801f1fc0000000081801e1fe040078ff00803f1fc0000000001803e1fc0400f8ffe080071fc00000000e180061ff840018ffc0800f1fc00000000c1800e1ff040038fff880011fc0000000000000000000000000f080031fc00000000f180021ffc40008ff8fe01007e3f00403f000000000000000000fe03007c3f00c03f1fe02007c7f00803f83e01c07e0f00703f87e01807e1f00603f03e03c07c0f00f03f07e03807c1f00e03fe3e00407f8f00103f00000000000000000c3e00c07f0f00303fc7e00807f1f00203f80e01f07e03007c3f81e01e07e0700783f00e03f07c0300fc3f01e03e07c0700f83fe0e00707f83001c3fe1e00607f8700183fc0e00f07f03003c3fc1e00e07f0700383ff8e00107fe300043f00000000000000000f0e00307fc3000c3ff1e00207fc700083f80201fc7c0000000080601f87e01007e3f00203fc7c0000000000603f87c0100fe3fe02007c7c00000000e0600787f81001e3fc0200fc7c00000000c0600f87f01003e3ff82001c7c00000000f8600187fe100063ff02003c7c00000000f0600387fc1000e3ffe200047c0000000000000000000000000fc2000c7c00000000fc600087ff100023f8ff81001e3fc0400f000000000000000000ff83001c3fc0c00f1ff82001c7fc0800f83f81c01e0fc0700f87f81801e1fc0600f03f83c01c0fc0f00f07f83801c1fc0e00fe3f80401f8fc0100f00000000000000000c3f80c01f0fc0300fc7f80801f1fc0200f80f81f01e03c07c0f81f81e01e07c0780f00f83f01c03c0fc0f01f83e01c07c0f80fe0f80701f83c01c0fe1f80601f87c0180fc0f80f01f03c03c0fc1f80e01f07c0380ff8f80101fe3c0040f00000000000000000f0f80301fc3c00c0ff1f80201fc7c0080f80381fc1e00c07f0f80781f81e01c07e0f00383fc1c00c0ff0f00783f81c01c0fe0fe03807c1f80c01f0fe0780781f81c01e0fc0380fc1f00c03f0fc0780f81f01c03e0ff83801c1fe0c0070ff8780181fe1c0060ff03803c1fc0c00f0ff0780381fc1c00e0ffe380041ff8c0010f00000000000000000fc3800c1ff0c0030ffc780081ff1c0020f80081ff1c0000000080181fe1e00407f8f00083ff1c0000000000183fe1c0040ff8fe00807f1c00000000e01807e1f80401f8fc0080ff1c00000000c0180fe1f00403f8ff80801f1c00000000f81801e1fe040078ff00803f1c00000000f01803e1fc0400f8ffe080071c00000000fe180061ff840018ffc0800f1c00000000fc1800e1ff040038fff880011c0000000000000000000000000ff080031c00000000ff180021ffc40008f8ffe100063ff04003000000000000000000ffe300043ff0c0031ffe200047ff0800383fe1c0060ff0700387fe180061ff0600303fe3c0040ff0f00307fe380041ff0e003e3fe040078ff0100300000000000000000c3fe0c0070ff03003c7fe080071ff0200380fe1f00603f07c0381fe1e00607f0780300fe3f00403f0fc0301fe3e00407f0f803e0fe0700783f01c03e1fe0600787f01803c0fe0f00703f03c03c1fe0e00707f03803f8fe01007e3f0040300000000000000000f0fe03007c3f00c03f1fe02007c7f00803803e1fc0600f07f03807e1f80601f07e03003e3fc0400f0ff03007e3f80401f0fe03e03e07c0780f01f03e07e0780781f01e03c03e0fc0700f03f03c07e0f80701f03e03f83e01c07e0f00703f87e01807e1f00603f03e03c07c0f00f03f07e03807c1f00e03fe3e00407f8f0010300000000000000000fc3e00c07f0f00303fc7e00807f1f00203800e1ff0600307fc3801e1fe0600707f83000e3ff040030ffc3001e3fe040070ff83e00e07f0780301fc3e01e07e0780701f83c00e0ff0700303fc3c01e0fe0700703f83f80e01f07e03007c3f81e01e07e0700783f00e03f07c0300fc3f01e03e07c0700f83fe0e00707f83001c3fe1e00607f8700183fc0e00f07f03003c3fc1e00e07f0700383ff8e00107fe30004300000000000000000ff0e00307fc3000c3ff1e00207fc70008380021ffc40000000080061ff8600107fe300023ffc40000000000063ff840010ffe3e00207fc400000000e00607f8780101fe3c0020ffc400000000c0060ff8700103fe3f80201fc400000000f80601f87e01007e3f00203fc400000000f00603f87c0100fe3fe02007c400000000fe0600787f81001e3fc0200fc400000000fc0600f87f01003e3ff82001c400000000ff8600187fe100063ff02003c400000000ff0600387fc1000e3ffe2000440000000000000000000000000ffc2000c400000000ffc600087ff10002323ffc4000000000000000000000000000063ff840000000000043ff8c0011ffe200020ffc700087ff18000000000000000000060ff8700187fe180040ff8f00107fe380038ffc10000000000030ffc3000c7ff080078ff810000000000070ff83001c7fe080008fff1000000000000000000000000000018ffe10000000000010ffe300047ff8800203fc7c0081ff1e0000000000000000000603f87c0181fe1e00403f8fc0101fe3e00383fc1c00e1ff0600303fc3c00c1ff0e00783f81c01e1fe0600703f83c01c1fe0e00083ff1c0021ffc60000000000000000000183fe1c0061ff8600103fe3c0041ff8e003e3fc0400000000003c3fc0c00f1ff02007e3f80400000000007c3f80c01f1fe02000e3ff0400000000000c3ff0c0031ffc2001e3fe0400000000001c3fe0c0071ff8200023ffc4000000000000000000000000000063ff840000000000043ff8c0011ffe200200fc7f00807f1f8000000000000000000600f87f01807e1f80400f8ff01007e3f80380fc1f00e07f0780300fc3f00c07f0f80780f81f01e07e0780700f83f01c07e0f80080ff1f00207fc78000000000000000000180fe1f00607f8780100fe3f00407f8f803e0fc0700f87f01803c0fc0f00f07f03807e0f80701f87e01807c0f80f01f07e03800e0ff0700387fc1800c0ff0f00307fc3801e0fe0700787f81801c0fe0f00707f8380020ffc700087ff18000000000000000000060ff8700187fe180040ff8f00107fe3803f8fc0100000000003f0fc0300fc7f00807f8f80100000000007f0f80301fc7e00800f8ff0100000000000f0ff03003c7fc0801f8fe0100000000001f0fe03007c7f8080038ffc10000000000030ffc3000c7ff080078ff810000000000070ff83001c7fe080008fff1000000000000000000000000000018ffe10000000000010ffe300047ff8802003c7fc0801f1fe000000000000000000600387fc1801e1fe040038ffc1001e3fe03803c1fc0e01f07e03003c3fc0c01f0fe0780381fc1e01e07e0700383fc1c01e0fe00803f1fc0201fc7e0000000000000000001803e1fc0601f87e01003e3fc0401f8fe03e03c07c0f81f01e03c03c0fc0f01f03e07e03807c1f81e01e07c0380fc1f01e03e00e03f07c0381fc1e00c03f0fc0301fc3e01e03e07c0781f81e01c03e0fc0701f83e00203fc7c0081ff1e0000000000000000000603f87c0181fe1e00403f8fc0101fe3e03f83c01c0fe1f00603f03c03c0fc1f00e07f83801c1fe1e00607f03803c1fc1e00e00f83f01c03e1fc0600f03f03c03c1fc0e01f83e01c07e1f80601f03e03c07c1f80e00383fc1c00e1ff0600303fc3c00c1ff0e00783f81c01e1fe0600703f83c01c1fe0e00083ff1c0021ffc60000000000000000000183fe1c0061ff8600103fe3c0041ff8e03fe3c0040000000003fc3c00c0ff1f00207fe380040000000007fc3800c1ff1e00200fe3f0040000000000fc3f00c03f1fc0201fe3e0040000000001fc3e00c07f1f802003e3fc0400000000003c3fc0c00f1ff02007e3f80400000000007c3f80c01f1fe02000e3ff0400000000000c3ff0c0031ffc2001e3fe0400000000001c3fe0c0071ff8200023ffc4000000000000000000000000000063ff840000000000043ff8c0011ffe202000c7ff080071ff800000000000000000600087ff180061ff840008fff100063ff83800c1ff0e00707f83000c3ff0c0070ff8780081ff1e00607f8700083ff1c0060ff80800f1ff02007c7f8000000000000000001800e1ff0600787f81000e3ff040078ff83e00c07f0f80701f83c00c0ff0f00703f87e00807f1f80601f87c0080ff1f00603f80e00f07f03807c1f80c00f0ff03007c3f81e00e07f0780781f81c00e0ff0700783f80200fc7f00807f1f8000000000000000000600f87f01807e1f80400f8ff01007e3f83f80c01f0fe0700783f00c03f0fc0700f87f80801f1fe0600787f00803f1fc0600f80f80f01f03e07c0780f00f03f03c07c0f81f80e01f07e0780781f00e03f07c0780f80380fc1f00e07f0780300fc3f00c07f0f80780f81f01e07e0780700f83f01c07e0f80080ff1f00207fc78000000000000000000180fe1f00607f8780100fe3f00407f8f83fe0c0070ff8700183fc0c00f0ff0700387fe080071ff8600187fc0800f1ff0600380fe0f00703f87c0180fc0f00f03f07c0381fe0e00707f8780181fc0e00f07f07803803e0fc0700f87f01803c0fc0f00f07f03807e0f80701f87e01807c0f80f01f07e03800e0ff0700387fc1800c0ff0f00307fc3801e0fe0700787f81801c0fe0f00707f8380020ffc700087ff18000000000000000000060ff8700187fe180040ff8f00107fe383ff8c0010000000003ff0c0030ffc700087ff880010000000007ff080031ffc600080ff8f0010000000000ff0f00303fc7c0081ff8e0010000000001ff0e00307fc7800803f8fc0100000000003f0fc0300fc7f00807f8f80100000000007f0f80301fc7e00800f8ff0100000000000f0ff03003c7fc0801f8fe0100000000001f0fe03007c7f8080038ffc10000000000030ffc3000c7ff080078ff810000000000070ff83001c7fe080008fff1000000000000000000000000000018ffe10000000000010ffe300047ff88

def INV : ℕ := 0x3d70000000000000517400000000000042720000000000005f7a000000000006000000000000001555780000000000014676000000000000688200000000000b000000000000001a0000000000000000000000000000002462800000000000070000000000000016587e000000000002497c0000000000006d8c00000000000f000000000000001e00000000000000000000000000000028000000000000000000000000000000000000000000000000000000000000002e6a8a00000000000c000000000000001b00000000000000000000000000000025648800000000000800000000000000175a860000000000034b840000000000006f9800000000001200000000000000210000000000000000000000000000002b0000000000000000000000000000000000000000000000000000000000000031000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000346e96000000000010000000000000001f00000000000000000000000000000029000000000000000000000000000000000000000000000000000000000000002f6b9400000000000d000000000000001c00000000000000000000000000000026659200000000000900000000000000185b900000000000044c8e0000000000000000000000008f143c000000000091235000000000000000410000000000932d5e00000000000000000000000000000054000000000000004500000000009533670000000000000000000000000000000000000000000000000000000000000061000000000000000000000000000000570000000000000048000000000097366c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000069000000000000000000000000000000000000000000000000000000000000006300000000000000000000000000000059000000000000004a0000000000993700000000000085133b000000000087224f00000000000000400000000000892c5d00000000000000000000000000000053000000000000004400000000008b3266000000000000000000000000000000000000000000000000000000000000006000000000000000000000000000000056000000000000004700000000008d350000000000007d113a00000000007f204e000000000000003f0000000000812a5c00000000000000000000000000000052000000000000004300000000008330000000000000770e390000000000791d4d000000000000003e00000000007b27000000000000730a380000000000751900000000000071050000000000000000

/-- Word of a point without a change at slot 0: sign `s`, one change in each of the cells `i j k`. -/
def st (s : Bool) (i j k m t : ℕ) : Bool :=
  let σ := s ^^ (Nat.blt i (t / 2) ^^ (Nat.blt j (t / 2) ^^ Nat.blt k (t / 2)))
  let ρ := s ^^ (Nat.blt i (t / 2 - 1) ^^ (Nat.blt j (t / 2 - 1) ^^ Nat.blt k (t / 2 - 1)))
  bif Nat.beq t 0 then s else bif Nat.beq (t % 2) 1 then σ else
    bif Nat.beq (t / 2 - 1) i then ρ ^^ Nat.beq (m % 2) 1 else
    bif Nat.beq (t / 2 - 1) j then ρ ^^ Nat.beq (m / 2 % 2) 1 else
    bif Nat.beq (t / 2 - 1) k then ρ ^^ Nat.beq (m / 4 % 2) 1 else ρ

/-- Word of a point that changes at slot 0 from `s` to `!s`, and in the shifted cells `i j`. -/
def ch (s : Bool) (i j m t : ℕ) : Bool :=
  let τ := !s ^^ (Nat.blt i (t / 2 - 1) ^^ Nat.blt j (t / 2 - 1))
  bif Nat.beq t 0 then s else bif Nat.beq t 1 then !s else bif Nat.beq (t % 2) 0 then τ else
    bif Nat.beq (t / 2 - 1) i then τ ^^ Nat.beq (m % 2) 1 else
    bif Nat.beq (t / 2 - 1) j then τ ^^ Nat.beq (m / 2 % 2) 1 else τ

def ws (c m t : ℕ) : Bool :=
  bif Nat.beq (c % 2) 0 then
    st (Nat.beq (c / 2 % 2) 1) (c / 4 % 8) (c / 32 % 8) (c / 256 % 8) m t
  else ch (Nat.beq (c / 2 % 2) 1) (c / 4 % 8) (c / 32 % 8) m t

/-- The first `n` ticks of the word as a bit set. -/
def wn (c m : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => wn c m n + bif ws c m n then 2 ^ n else 0

/-- The word on the ticks up to 50. -/
def w3 (w : ℕ) : ℕ := w ||| ((131071 ^^^ w) <<< 17) ||| (w <<< 34)

def adj (w : ℕ) : ℕ := w ^^^ (w >>> 1)

def dirs (w : ℕ) : ℕ :=
  bif Nat.beq ((adj w &&& (adj w >>> 1)) % 2 ^ 17) 0 then (w &&& (w >>> 1)) % 2 ^ 34 else 0

/-- Directions that the word `m` of class `c` allows; 0 if two changes are adjacent. -/
def mask (c m : ℕ) : ℕ := dirs (w3 (wn c m 17))

lemma wn_lt (c m : ℕ) : ∀ n, wn c m n < 2 ^ n := by
  intro n
  induction n with
  | zero => simp [wn]
  | succ n ih => rw [wn, pow_succ]; cases ws c m n <;> simp <;> omega

lemma wn_spec (c m t : ℕ) : ∀ n, t < n → (wn c m n).testBit t = ws c m t := by
  intro n
  induction n with
  | zero => intro h; omega
  | succ n ih =>
    intro hd
    have hl := wn_lt c m n
    rcases Nat.lt_succ_iff_lt_or_eq.mp hd with h1 | h1
    · rw [wn]
      cases ws c m n with
      | false => simpa using ih h1
      | true =>
        rw [cond_true, Nat.add_comm, Nat.testBit_two_pow_add_gt h1]
        exact ih h1
    · subst h1
      rw [wn]
      cases ws c m t with
      | false => simpa using Nat.testBit_lt_two_pow hl
      | true =>
        rw [cond_true, Nat.add_comm, Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hl]
        rfl

/-- `x` has word number `m` of the class `c`. -/
def Sem (f : ℕ → Bool) (c m : ℕ) : Prop := m < 8 ∧ ∀ t < 17, f t = ws c m t

lemma full : ∀ t < 17, (131071 : ℕ).testBit t = true := by decide

lemma sem_w3 {f : ℕ → Bool} {c m : ℕ} (anti : ∀ t, f (t + 17) = !(f t)) (h : Sem f c m) :
    ∀ t < 51, (w3 (wn c m 17)).testBit t = f t := by
  intro t ht
  have hl := wn_lt c m 17
  have hi : ∀ u, 17 ≤ u → (wn c m 17).testBit u = false := fun u hu =>
    Nat.testBit_lt_two_pow (hl.trans_le (Nat.pow_le_pow_right (by omega) hu))
  have hi' : ∀ u, 17 ≤ u → (131071 : ℕ).testBit u = false := fun u hu =>
    Nat.testBit_lt_two_pow ((show 131071 < 2 ^ 17 by norm_num).trans_le
      (Nat.pow_le_pow_right (by omega) hu))
  rw [w3, Nat.testBit_or, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_shiftLeft,
    Nat.testBit_xor]
  by_cases h1 : t < 17
  · rw [decide_eq_false (show ¬ t ≥ 17 by omega), decide_eq_false (show ¬ t ≥ 34 by omega),
      wn_spec c m t 17 h1, h.2 t h1]
    simp
  · rw [hi t (by omega), decide_eq_true (show t ≥ 17 by omega)]
    by_cases h2 : t < 34
    · rw [decide_eq_false (show ¬ t ≥ 34 by omega), full _ (by omega),
        wn_spec c m _ 17 (by omega), ← h.2 _ (by omega)]
      have := anti (t - 17)
      rw [show t - 17 + 17 = t by omega] at this
      rw [this]; simp
    · rw [decide_eq_true (show t ≥ 34 by omega), hi _ (by omega), hi' _ (by omega),
        wn_spec c m _ 17 (by omega), ← h.2 _ (by omega)]
      have h3 := anti (t - 34)
      have h4 := anti (t - 34 + 17)
      rw [h3, show t - 34 + 17 + 17 = t by omega] at h4
      rw [h4]; simp

lemma sem_mask {f : ℕ → Bool} {c m : ℕ} (anti : ∀ t, f (t + 17) = !(f t))
    (isl : ∀ t, f t ≠ f (t + 1) → f (t + 1) = f (t + 2)) (h : Sem f c m) {d : ℕ} (hd : d < 34)
    (h0 : f d = true) (h1 : f (d + 1) = true) : (mask c m).testBit d = true := by
  have w := sem_w3 anti h
  rw [mask]
  generalize w3 (wn c m 17) = u at w ⊢
  have i : (adj u &&& (adj u >>> 1)) % 2 ^ 17 = 0 := by
    apply Nat.eq_of_testBit_eq
    intro t
    rw [Nat.testBit_mod_two_pow, Nat.zero_testBit]
    by_cases ht : t < 17
    · rw [adj, Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_xor, Nat.testBit_xor,
        Nat.testBit_shiftRight, Nat.testBit_shiftRight, w t (by omega), w (1 + t) (by omega),
        w (1 + (1 + t)) (by omega), show 1 + (1 + t) = t + 2 by ring, Nat.add_comm 1 t]
      have := isl t
      revert this
      cases f t <;> cases f (t + 1) <;> cases f (t + 2) <;> simp
    · rw [decide_eq_false ht]; rfl
  rw [dirs, i, Nat.beq_refl, cond_true, Nat.testBit_mod_two_pow, decide_eq_true hd,
    Nat.testBit_and, Nat.testBit_shiftRight, w d (by omega), w (1 + d) (by omega),
    Nat.add_comm 1 d, h0, h1]
  rfl


/-! Bit-parallel operations.  All of them are monotone in the bit sets, so their specifications follow
from checks on single bits. -/

def o1 (x k : ℕ) : ℕ := Nat.lor x (Nat.shiftLeft x k)

def r1 (x k : ℕ) : ℕ := Nat.lor x (Nat.shiftRight x k)

def sm (x : ℕ) : ℕ := o1 (o1 (o1 (o1 x (nat_lit 1)) (nat_lit 2)) (nat_lit 4)) (nat_lit 8)

/-- 34 copies at distance 102. -/
def br (x : ℕ) : ℕ := o1 (o1 (o1 (o1 (o1 (o1 x (nat_lit 102)) (nat_lit 204)) (nat_lit 408))
  (nat_lit 816)) (nat_lit 1632)) (nat_lit 204)

/-- Union of the 34 lanes of length 102. -/
def fo (x : ℕ) : ℕ := Nat.mod (r1 (r1 (r1 (r1 (r1 (r1 x (nat_lit 3264)) (nat_lit 1632))
  (nat_lit 816)) (nat_lit 408)) (nat_lit 204)) (nat_lit 102)) (nat_lit 5070602400912917605986812821504)

def wr3 (z : ℕ) : ℕ := Nat.mod (Nat.lor z (Nat.lor (Nat.shiftRight z (nat_lit 34))
  (Nat.shiftRight z (nat_lit 68)))) (nat_lit 17179869184)

def th3 (B x y : ℕ) : ℕ := Nat.land (sm (Nat.lor (Nat.shiftLeft (Nat.land B x) (nat_lit 2))
  (Nat.shiftLeft (Nat.land B y) (nat_lit 17)))) (Nat.lor y (Nat.shiftLeft x (nat_lit 34)))

def th2 (V x : ℕ) : ℕ := th3 (Nat.shiftRight V (nat_lit 34)) x (Nat.shiftLeft x (nat_lit 15))

def th1 (V : ℕ) : ℕ := th2 V (sm (Nat.shiftLeft (Nat.land V (nat_lit 1588383115509584023889967694100205536884512802685595094517916953947911027575410134015253434013432403426890583968661094795177829237253035852467386539919482731900480117841718752588133218533031219215932362793864725663201089251215303490453425681744011434334461498474946141670360831886138690295036983756041543681747752305958581585147512780559067095026595081239738831338943834780250464219523942091465804703590912639070722032839335262330823475237351585011626718925159082592465912470431187165824655027129559692976234594733372713151961434831806086196415966263901446657758105536600848248567696717624411840529725388796115079605417065481048744321743651241088621511681734372468896511882467908052515010924811010822893961120740259380394138839049139410485956628827911731487372352078241325565957957231585422946003604165013065309529293138708386654085464504267445548595978970440593725516687486451298077775140113053599419673765898036197179471344950420338979246538404016813501584253999813985229012173058985404251149724613442886196726202711932929)) (nat_lit 2)))

/-- Directions of the third side: lane `a` treats the direction `a` of `A`. -/
def third (A B : ℕ) : ℕ := wr3 (fo (th1 (br (Nat.lor A (Nat.lor (Nat.shiftLeft B (nat_lit 34))
  (Nat.shiftLeft B (nat_lit 68)))))))

def opp (m : ℕ) : ℕ := Nat.mod (Nat.lor (Nat.shiftLeft m (nat_lit 17)) (Nat.shiftRight m (nat_lit 17)))
  (nat_lit 17179869184)

/-- Union of the eight fields of a row. -/
def f8 (x : ℕ) : ℕ := Nat.mod (r1 (r1 (r1 x (nat_lit 136)) (nat_lit 68)) (nat_lit 34)) (nat_lit 17179869184)

def rep8 (A : ℕ) : ℕ := o1 (o1 (o1 A (nat_lit 34)) (nat_lit 68)) (nat_lit 136)

/-- Fill each field that is not empty. -/
def fill (x : ℕ) : ℕ := o1 (o1 (o1 (o1 (o1 (o1 (Nat.land (r1 (r1 (r1 (r1 (r1 (r1 x (nat_lit 1))
  (nat_lit 2)) (nat_lit 4)) (nat_lit 8)) (nat_lit 16)) (nat_lit 2)) (nat_lit 441711766220307091105464797271114979308506979977009293208067626619633665)) (nat_lit 1))
  (nat_lit 2)) (nat_lit 4)) (nat_lit 8)) (nat_lit 16)) (nat_lit 2)

/-! The state: `S` holds the direction set of the pair `i < j` at bit `34 * i + 34 * N * j` (0 means
not yet written), and `Q` holds the rows of eight masks. -/

def fld (S p : ℕ) : ℕ := Nat.mod (Nat.shiftRight S p) (nat_lit 17179869184)

def rowQ (Q i : ℕ) : ℕ := Nat.mod (Nat.shiftRight Q (Nat.mul (nat_lit 272) i))
  (nat_lit 7588550360256754183279148073529370729071901715047420004889892225542594864082845696)

def ps (N i j : ℕ) : ℕ := Nat.mul (nat_lit 34) (Nat.add i (Nat.mul N j))

def dfl (U i j : ℕ) : ℕ := Nat.land (fld U (Nat.mul (nat_lit 34) i)) (opp (fld U (Nat.mul (nat_lit 34) j)))

def dom (N U S i j : ℕ) : ℕ :=
  bif Nat.beq (fld S (ps N i j)) (nat_lit 0) then dfl U i j else fld S (ps N i j)

def put (S p v : ℕ) : ℕ := Nat.xor S (Nat.shiftLeft (Nat.xor (fld S p) v) p)

def wrt (N S i j v : ℕ) (K : ℕ → Bool) : Bool :=
  bif Nat.beq v (nat_lit 0) then true else K (put S (ps N i j) v)

def wrQ (Q i r v : ℕ) (K : ℕ → Bool) : Bool :=
  bif Nat.beq v (nat_lit 0) then true else
    K (Nat.xor Q (Nat.shiftLeft (Nat.xor r v) (Nat.mul (nat_lit 272) i)))

def fil (r A : ℕ) : ℕ := Nat.land r (fill (Nat.land r (rep8 A)))

def stW (Q i A : ℕ) (K : ℕ → Bool) : Bool := wrQ Q i (rowQ Q i) (fil (rowQ Q i) A) K

def stT (N U S Q t i j k : ℕ) (K : ℕ → ℕ → Bool) : Bool :=
  bif Nat.beq t (nat_lit 1) then wrt N S i j (Nat.land (third (dom N U S j k) (opp (dom N U S i k)))
    (dom N U S i j)) (fun S => K S Q)
  else bif Nat.beq t (nat_lit 2) then wrt N S j k (Nat.land (third (opp (dom N U S i k)) (dom N U S i j))
    (dom N U S j k)) (fun S => K S Q)
  else wrt N S i k (Nat.land (opp (third (dom N U S i j) (dom N U S j k))) (dom N U S i k)) (fun S => K S Q)

def stD (N U S Q t i j : ℕ) (K : ℕ → ℕ → Bool) : Bool :=
  bif Nat.beq t (nat_lit 4) then wrt N S i j (Nat.land (f8 (rowQ Q i)) (dom N U S i j)) (fun S => K S Q)
  else bif Nat.beq t (nat_lit 5) then
    wrt N S i j (Nat.land (opp (f8 (rowQ Q j))) (dom N U S i j)) (fun S => K S Q)
  else bif Nat.beq t (nat_lit 6) then stW Q i (dom N U S i j) (fun Q => K S Q)
  else stW Q j (opp (dom N U S i j)) (fun Q => K S Q)

def st1 (N U S Q t i j k : ℕ) (K : ℕ → ℕ → Bool) : Bool :=
  bif Nat.beq t (nat_lit 0) then K S Q else bif Nat.ble (Nat.succ i) j then
    bif Nat.ble (Nat.succ j) N then
      bif Nat.ble t (nat_lit 3) then
        bif Nat.ble (Nat.succ j) k then bif Nat.ble (Nat.succ k) N then stT N U S Q t i j k K
        else false else false
      else stD N U S Q t i j K
    else false
  else false

lemma cdt {x a b : Bool} (h : (bif x then a else b) = true) : a = true ∨ b = true := by
  cases x
  · exact Or.inr h
  · exact Or.inl h

/-- One operation at the pair `a < b` and a third point `x`. -/
def opT (N U S Q a b x t1 t2 t3 : ℕ) (K : ℕ → ℕ → Bool) : Bool :=
  bif Nat.ble (Nat.succ x) a then st1 N U S Q t1 x a b K else
  bif Nat.ble (Nat.succ x) b then st1 N U S Q t2 a x b K else st1 N U S Q t3 a b x K

/-- A program of at most `n` instructions, one byte each.  Byte 127: the next two bytes give a new pair
`a < b`.  If `c = 127`, a byte names a third point `x`, and the names of `a` and `b` stand for the word
filters or for a change to `c = x`.  If `c` is a point, a byte names the second point of a pair. -/
noncomputable def exec (N U n : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → (ℕ → ℕ → Bool) → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → (ℕ → ℕ → Bool) → Bool)
    (fun _ _ _ _ S Q K => K S Q)
    (fun _ ih X a b c S Q K =>
      bif Nat.beq X (nat_lit 0) then K S Q else
      bif Nat.beq (Nat.land X (nat_lit 255)) (nat_lit 127) then
        ih (Nat.shiftRight X (nat_lit 24))
          (Nat.sub (Nat.land (Nat.shiftRight X (nat_lit 8)) (nat_lit 255)) (nat_lit 1))
          (Nat.sub (Nat.land (Nat.shiftRight X (nat_lit 16)) (nat_lit 255)) (nat_lit 1)) (nat_lit 127) S Q K
      else (fun x k : ℕ =>
        bif Nat.beq c (nat_lit 127) then
          bif Nat.beq x a then
            bif Nat.beq k (nat_lit 0) then
              st1 N U S Q (nat_lit 6) a b (nat_lit 0) (fun S Q => ih (Nat.shiftRight X (nat_lit 8)) a b c S Q K)
            else ih (Nat.shiftRight X (nat_lit 8)) a b x S Q K
          else bif Nat.beq x b then
            bif Nat.beq k (nat_lit 0) then
              st1 N U S Q (nat_lit 7) a b (nat_lit 0) (fun S Q => ih (Nat.shiftRight X (nat_lit 8)) a b c S Q K)
            else ih (Nat.shiftRight X (nat_lit 8)) a b x S Q K
          else bif Nat.beq k (nat_lit 0) then
            opT N U S Q a b x (nat_lit 1) (nat_lit 1) (nat_lit 3)
              (fun S Q => ih (Nat.shiftRight X (nat_lit 8)) a b c S Q K)
          else opT N U S Q a b x (nat_lit 3) (nat_lit 2) (nat_lit 2)
              (fun S Q => ih (Nat.shiftRight X (nat_lit 8)) a b c S Q K)
        else bif Nat.beq x c then ih (Nat.shiftRight X (nat_lit 8)) a b (nat_lit 127) S Q K
        else bif Nat.ble c x then
          st1 N U S Q (nat_lit 4) c x (nat_lit 0) (fun S Q => ih (Nat.shiftRight X (nat_lit 8)) a b c S Q K)
        else st1 N U S Q (nat_lit 5) x c (nat_lit 0)
          (fun S Q => ih (Nat.shiftRight X (nat_lit 8)) a b c S Q K))
        (Nat.sub (Nat.land X (nat_lit 127)) (nat_lit 1)) (Nat.land X (nat_lit 128))) n

noncomputable def seg (N U : ℕ) (l : List ℕ) : ℕ → ℕ → (ℕ → ℕ → Bool) → Bool :=
  List.rec (motive := fun _ => ℕ → ℕ → (ℕ → ℕ → Bool) → Bool) (fun S Q K => K S Q)
    (fun c _ ih S Q K => exec N U (nat_lit 64) c (nat_lit 0) (nat_lit 0) (nat_lit 127) S Q
      (fun S Q => ih S Q K)) l

inductive Pg
  | S (l : List ℕ)
  | X (l : List ℕ) (i j m : ℕ) (a b : Pg)

noncomputable def run (N U : ℕ) (p : Pg) : ℕ → ℕ → Bool :=
  Pg.rec (motive := fun _ => ℕ → ℕ → Bool) (fun l S Q => seg N U l S Q (fun _ _ => false))
    (fun l i j m _ _ ra rb S Q => seg N U l S Q (fun S Q =>
      bif Nat.ble (Nat.succ i) j then bif Nat.ble (Nat.succ j) N then
        bif wrt N S i j (Nat.land (dom N U S i j) m) (fun S => ra S Q) then
          wrt N S i j (Nat.land (dom N U S i j) (Nat.xor (nat_lit 17179869183) m)) (fun S => rb S Q)
        else false else false else false)) p
def codeOf (q : ℕ) : ℕ := (CT >>> (12 * q)) % 4096

/-- Table of the masks of the 154 classes. -/
def mt (q m : ℕ) : ℕ := (MT >>> (34 * (8 * q + m))) % 17179869184

lemma mt_spec : ∀ q < 154, ∀ m < 8, mt q m = mask (codeOf q) m := by
  decide +kernel

def idx (P i : ℕ) : ℕ := (P >>> (8 * i)) % 256

def cod (P i : ℕ) : ℕ := codeOf (idx P i)


/-- The row of the eight masks of the class number `q`. -/
def rowM (q : ℕ) : ℕ := rowQ MT q

noncomputable def bQ (P n : ℕ) : ℕ :=
  Nat.rec 0 (fun n ih => Nat.lor ih (Nat.shiftLeft (rowM (idx P n)) (Nat.mul (nat_lit 272) n))) n

noncomputable def bU (P n : ℕ) : ℕ :=
  Nat.rec 0 (fun n ih => Nat.lor ih (Nat.shiftLeft (f8 (rowM (idx P n))) (Nat.mul (nat_lit 34) n))) n

noncomputable def cert (N P : ℕ) (p : Pg) : Bool := run N (bU P N) p 0 (bQ P N)
lemma beq_false {a b : ℕ} (h : a ≠ b) : Nat.beq a b = false := by
  cases e : Nat.beq a b with
  | false => rfl
  | true => exact absurd (Nat.eq_of_beq_eq_true e) h

/-! Monotone operations -/

def Sub (x y : ℕ) : Prop := ∀ t, x.testBit t = true → y.testBit t = true

lemma s_or {x y x' y' : ℕ} (h : Sub x x') (h' : Sub y y') : Sub (Nat.lor x y) (Nat.lor x' y') := by
  intro t
  change (x ||| y).testBit t = true → (x' ||| y').testBit t = true
  rw [Nat.testBit_or, Nat.testBit_or, Bool.or_eq_true, Bool.or_eq_true]
  exact Or.imp (h t) (h' t)

lemma s_and {x y x' y' : ℕ} (h : Sub x x') (h' : Sub y y') : Sub (Nat.land x y) (Nat.land x' y') := by
  intro t
  change (x &&& y).testBit t = true → (x' &&& y').testBit t = true
  rw [Nat.testBit_and, Nat.testBit_and, Bool.and_eq_true, Bool.and_eq_true]
  exact And.imp (h t) (h' t)

lemma s_shl {x x' : ℕ} (h : Sub x x') (k : ℕ) : Sub (Nat.shiftLeft x k) (Nat.shiftLeft x' k) := by
  intro t
  change (x <<< k).testBit t = true → (x' <<< k).testBit t = true
  rw [Nat.testBit_shiftLeft, Nat.testBit_shiftLeft, Bool.and_eq_true, Bool.and_eq_true]
  exact And.imp id (h _)

lemma s_shr {x x' : ℕ} (h : Sub x x') (k : ℕ) : Sub (Nat.shiftRight x k) (Nat.shiftRight x' k) := by
  intro t
  change (x >>> k).testBit t = true → (x' >>> k).testBit t = true
  rw [Nat.testBit_shiftRight, Nat.testBit_shiftRight]
  exact h _

lemma s_mod {x x' M : ℕ} (h : Sub x x') (k : ℕ) (hM : M = 2 ^ k) : Sub (Nat.mod x M) (Nat.mod x' M) := by
  subst hM
  intro t
  change (x % 2 ^ k).testBit t = true → (x' % 2 ^ k).testBit t = true
  rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow, Bool.and_eq_true, Bool.and_eq_true]
  exact And.imp id (h _)

lemma s_refl (x : ℕ) : Sub x x := fun _ h => h

lemma s_o1 {x x' : ℕ} (h : Sub x x') (k : ℕ) : Sub (o1 x k) (o1 x' k) := s_or h (s_shl h k)

lemma s_r1 {x x' : ℕ} (h : Sub x x') (k : ℕ) : Sub (r1 x k) (r1 x' k) := s_or h (s_shr h k)

lemma s_sm {x x' : ℕ} (h : Sub x x') : Sub (sm x) (sm x') :=
  s_o1 (s_o1 (s_o1 (s_o1 h _) _) _) _

lemma s_single {A a : ℕ} (h : A.testBit a = true) : Sub (2 ^ a) A := by
  intro t ht
  rw [Nat.testBit_two_pow, decide_eq_true_eq] at ht
  rwa [← ht]

lemma s_third {A A' B B' : ℕ} (h : Sub A A') (h' : Sub B B') : Sub (third A B) (third A' B') := by
  have b := s_o1 (s_o1 (s_o1 (s_o1 (s_o1 (s_o1 (s_or h (s_or (s_shl h' 34) (s_shl h' 68))) 102) 204) 408)
    816) 1632) 204
  have x := s_sm (s_shl (s_and b (s_refl (nat_lit 1588383115509584023889967694100205536884512802685595094517916953947911027575410134015253434013432403426890583968661094795177829237253035852467386539919482731900480117841718752588133218533031219215932362793864725663201089251215303490453425681744011434334461498474946141670360831886138690295036983756041543681747752305958581585147512780559067095026595081239738831338943834780250464219523942091465804703590912639070722032839335262330823475237351585011626718925159082592465912470431187165824655027129559692976234594733372713151961434831806086196415966263901446657758105536600848248567696717624411840529725388796115079605417065481048744321743651241088621511681734372468896511882467908052515010924811010822893961120740259380394138839049139410485956628827911731487372352078241325565957957231585422946003604165013065309529293138708386654085464504267445548595978970440593725516687486451298077775140113053599419673765898036197179471344950420338979246538404016813501584253999813985229012173058985404251149724613442886196726202711932929))) 2)
  have y := s_shl x 15
  have B := s_shr b 34
  have z := s_and (s_sm (s_or (s_shl (s_and B x) 2) (s_shl (s_and B y) 17))) (s_or y (s_shl x 34))
  have f := s_mod (M := nat_lit 5070602400912917605986812821504)
    (s_r1 (s_r1 (s_r1 (s_r1 (s_r1 (s_r1 z 3264) 1632) 816) 408) 204) 102) 102 (by norm_num)
  exact s_mod (s_or f (s_or (s_shr f 34) (s_shr f 68))) 34 (by norm_num)

lemma s_f8 {x x' : ℕ} (h : Sub x x') : Sub (f8 x) (f8 x') :=
  s_mod (s_r1 (s_r1 (s_r1 h 136) 68) 34) 34 (by norm_num)

lemma s_rep8 {x x' : ℕ} (h : Sub x x') : Sub (rep8 x) (rep8 x') :=
  s_o1 (s_o1 (s_o1 h _) _) _

lemma s_fill {x x' : ℕ} (h : Sub x x') : Sub (fill x) (fill x') :=
  s_o1 (s_o1 (s_o1 (s_o1 (s_o1 (s_o1 (s_and (s_r1 (s_r1 (s_r1 (s_r1 (s_r1 (s_r1 h _) _) _) _) _) _)
    (s_refl _)) _) _) _) _) _) _

lemma f8_one : ∀ m < 8, ∀ t < 34, (f8 (2 ^ (34 * m + t))).testBit t = true := by
  decide +kernel

lemma rep8_one : ∀ m < 8, ∀ t < 34, (rep8 (2 ^ t)).testBit (34 * m + t) = true := by
  decide +kernel

lemma fill_one : ∀ m < 8, ∀ t < 34, (fill (2 ^ (34 * m + t)) >>> (34 * m)) % 2 ^ 34 = 2 ^ 34 - 1 := by
  decide +kernel

lemma f8_spec {x m t : ℕ} (hm : m < 8) (ht : t < 34) (h : x.testBit (34 * m + t) = true) :
    (f8 x).testBit t = true := s_f8 (s_single h) _ (f8_one m hm t ht)

lemma fil_spec {r A m t u : ℕ} (hm : m < 8) (ht : t < 34) (hu : u < 34)
    (h : r.testBit (34 * m + t) = true) (hA : A.testBit t = true)
    (h' : r.testBit (34 * m + u) = true) : (fil r A).testBit (34 * m + u) = true := by
  have e : (Nat.land r (rep8 A)).testBit (34 * m + t) = true := by
    change (r &&& rep8 A).testBit _ = true
    rw [Nat.testBit_and, h, s_rep8 (s_single hA) _ (rep8_one m hm t ht)]; rfl
  have f : (fill (2 ^ (34 * m + t))).testBit (34 * m + u) = true := by
    have g := congrArg (fun z => z.testBit u) (fill_one m hm t ht)
    rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one,
      decide_eq_true hu, Bool.true_and] at g
    exact g
  change (r &&& fill (Nat.land r (rep8 A))).testBit _ = true
  rw [Nat.testBit_and, h', s_fill (s_single e) _ f]; rfl

/-! Directions -/

def T (a b c : ℕ) : Prop :=
  let turn (p q : ℕ) := if p ≤ q then q - p else q + 2 * 17 - p
  let u := turn a b
  let v := turn b c
  let w := turn c a
  (2 ≤ u ∧ u ≤ 17 ∧ 2 ≤ v ∧ v ≤ 17 ∧ 2 ≤ w ∧ w ≤ 17) ∨
  (17 ≤ u ∧ u + 2 ≤ 2 * 17 ∧ 17 ≤ v ∧ v + 2 ≤ 2 * 17 ∧ 17 ≤ w ∧ w + 2 ≤ 2 * 17)

def R (a b : ℕ) : ℕ := third (2 ^ a) (2 ^ b)

def tu (p q : ℕ) : ℕ := bif Nat.ble p q then q - p else q + 34 - p

def Tb (u v w : ℕ) : Bool :=
  (Nat.ble 2 u && Nat.ble u 17 && Nat.ble 2 v && Nat.ble v 17 && Nat.ble 2 w && Nat.ble w 17) ||
  (Nat.ble 17 u && Nat.ble u 32 && Nat.ble 17 v && Nat.ble v 32 && Nat.ble 17 w && Nat.ble w 32)

def chk1 (r a b : ℕ) : ℕ → Bool
  | 0 => true
  | c + 1 => (!Tb (tu a b) (tu b c) (tu c a) || Nat.beq ((r >>> c) % 2) 1) && chk1 r a b c

def chk2 (a : ℕ) : ℕ → Bool
  | 0 => true
  | b + 1 => chk1 (R a b) a b 34 && chk2 a b

def chkR : ℕ → Bool
  | 0 => true
  | a + 1 => chk2 a 34 && chkR a

lemma chkR_ok : chkR 34 = true := by
  decide +kernel

lemma chk1_spec (r a b : ℕ) : ∀ n, chk1 r a b n = true → ∀ c < n,
    Tb (tu a b) (tu b c) (tu c a) = true → r.testBit c = true := by
  intro n
  induction n with
  | zero => intro _ c h; omega
  | succ n ih =>
    intro h c hc ht
    rw [chk1, Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hc with h1 | rfl
    · exact ih h.2 c h1 ht
    · have := h.1
      rw [ht, Bool.not_true, Bool.false_or] at this
      have := Nat.eq_of_beq_eq_true this
      have h2 : (r >>> c).testBit 0 = true := by
        rw [Nat.testBit_zero]; exact decide_eq_true this
      rwa [Nat.testBit_shiftRight, Nat.add_zero] at h2

lemma chk2_spec (a : ℕ) : ∀ n, chk2 a n = true → ∀ b < n, chk1 (R a b) a b 34 = true := by
  intro n
  induction n with
  | zero => intro _ c h; omega
  | succ n ih =>
    intro h c hc
    rw [chk2, Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hc with h1 | rfl
    · exact ih h.2 c h1
    · exact h.1

lemma chkR_spec : ∀ n, chkR n = true → ∀ a < n, chk2 a 34 = true := by
  intro n
  induction n with
  | zero => intro _ c h; omega
  | succ n ih =>
    intro h c hc
    rw [chkR, Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hc with h1 | rfl
    · exact ih h.2 c h1
    · exact h.1

lemma tu_eq (p q : ℕ) : tu p q = if p ≤ q then q - p else q + 2 * 17 - p := by
  rw [tu]
  by_cases h : p ≤ q
  · rw [if_pos h, Nat.ble_eq_true_of_le h, cond_true]
  · rw [if_neg h]
    cases e : Nat.ble p q with
    | true => exact absurd (Nat.le_of_ble_eq_true e) h
    | false => rfl

lemma R_spec : ∀ a < 34, ∀ b < 34, ∀ c < 34, T a b c → (R a b).testBit c = true := by
  intro a ha b hb c hc h
  refine chk1_spec _ a b 34 (chk2_spec a 34 (chkR_spec 34 chkR_ok a ha) b hb) c hc ?_
  rw [T] at h
  dsimp only at h
  rw [← tu_eq, ← tu_eq, ← tu_eq] at h
  rw [Tb]
  rcases h with ⟨h1, h2, h3, h4, h5, h6⟩ | ⟨h1, h2, h3, h4, h5, h6⟩
  · rw [Nat.ble_eq_true_of_le h1, Nat.ble_eq_true_of_le h2, Nat.ble_eq_true_of_le h3,
      Nat.ble_eq_true_of_le h4, Nat.ble_eq_true_of_le h5, Nat.ble_eq_true_of_le h6]
    rfl
  · rw [Nat.ble_eq_true_of_le h1, Nat.ble_eq_true_of_le h3, Nat.ble_eq_true_of_le h5,
      Nat.ble_eq_true_of_le (show tu a b ≤ 32 by omega),
      Nat.ble_eq_true_of_le (show tu b c ≤ 32 by omega),
      Nat.ble_eq_true_of_le (show tu c a ≤ 32 by omega)]
    simp

lemma third_spec {A S a b c : ℕ} (ha : a < 34) (hb : b < 34) (hc : c < 34)
    (hA : A.testBit a = true) (hS : S.testBit b = true) (h : T a b c) :
    (third A S).testBit c = true :=
  s_third (s_single hA) (s_single hS) _ (R_spec a ha b hb c hc h)

lemma opp_spec {m d : ℕ} (hd : d < 34) (h : m.testBit ((d + 17) % 34) = true) :
    (opp m).testBit d = true := by
  change (((m <<< 17) ||| (m >>> 17)) % 2 ^ 34).testBit d = true
  rw [Nat.testBit_mod_two_pow, decide_eq_true hd, Bool.true_and, Nat.testBit_or,
    Nat.testBit_shiftLeft, Nat.testBit_shiftRight, Bool.or_eq_true]
  by_cases h15 : d < 17
  · right
    rwa [Nat.mod_eq_of_lt (by omega), add_comm] at h
  · left
    rw [show (d + 17) % 34 = d - 17 by omega] at h
    simp [h]; omega

/-- `N` points, their classes `cd`, and the directions between them. -/
structure Conf (N : ℕ) (cd : ℕ → ℕ) where
  d : ℕ → ℕ → ℕ
  ix : ℕ → ℕ
  ixlt : ∀ i < N, ix i < 8
  dlt : ∀ i < N, ∀ j < N, i ≠ j → d i j < 34
  rev : ∀ i < N, ∀ j < N, i ≠ j → d j i = (d i j + 17) % 34
  mem : ∀ i < N, ∀ j < N, i ≠ j → (mask (cd i) (ix i)).testBit (d i j) = true
  tri : ∀ i < N, ∀ j < N, ∀ k < N, i ≠ j → j ≠ k → i ≠ k → T (d i j) (d j k) (d k i)

/-! Fields of the packed state -/

lemma field_bit (S p w t : ℕ) (ht : t < w) : ((S >>> p) % 2 ^ w).testBit t = S.testBit (p + t) := by
  rw [Nat.testBit_mod_two_pow, decide_eq_true ht, Bool.true_and, Nat.testBit_shiftRight]

lemma put_bit (S p w v q : ℕ) (hv : v < 2 ^ w) :
    (S ^^^ (((S >>> p) % 2 ^ w ^^^ v) <<< p)).testBit q =
      if p ≤ q ∧ q < p + w then v.testBit (q - p) else S.testBit q := by
  rw [Nat.testBit_xor, Nat.testBit_shiftLeft, Nat.testBit_xor]
  by_cases h1 : p ≤ q
  · by_cases h2 : q < p + w
    · rw [if_pos ⟨h1, h2⟩, field_bit _ _ _ _ (by omega), decide_eq_true h1,
        show p + (q - p) = q by omega]
      cases S.testBit q <;> simp
    · have h3 : v.testBit (q - p) = false :=
        Nat.testBit_lt_two_pow (hv.trans_le (Nat.pow_le_pow_right (by omega) (by omega)))
      rw [if_neg (fun h => h2 h.2), Nat.testBit_mod_two_pow,
        decide_eq_false (show ¬ q - p < w by omega), h3]
      simp
  · rw [if_neg (fun h => h1 h.1), decide_eq_false (show ¬ q ≥ p from h1)]
    simp

lemma fld_bit (S p t : ℕ) (ht : t < 34) : (fld S p).testBit t = S.testBit (p + t) :=
  field_bit S p 34 t ht

lemma fld_lt (S p : ℕ) : fld S p < 2 ^ 34 := Nat.mod_lt _ (by norm_num)

lemma fld_put (S p v : ℕ) (hv : v < 2 ^ 34) : fld (put S p v) p = v := by
  apply Nat.eq_of_testBit_eq
  intro t
  by_cases ht : t < 34
  · rw [fld_bit _ _ _ ht]
    refine (put_bit S p 34 v (p + t) hv).trans ?_
    rw [if_pos ⟨by omega, by omega⟩, show p + t - p = t by omega]
  · have e : 2 ^ 34 ≤ 2 ^ t := Nat.pow_le_pow_right (by omega) (by omega)
    rw [Nat.testBit_lt_two_pow ((fld_lt _ _).trans_le e), Nat.testBit_lt_two_pow (hv.trans_le e)]

lemma fld_put_ne (S p v p' : ℕ) (hv : v < 2 ^ 34) (h : p' + 34 ≤ p ∨ p + 34 ≤ p') :
    fld (put S p v) p' = fld S p' := by
  apply Nat.eq_of_testBit_eq
  intro t
  by_cases ht : t < 34
  · rw [fld_bit _ _ _ ht, fld_bit _ _ _ ht]
    refine (put_bit S p 34 v (p' + t) hv).trans ?_
    rw [if_neg (by omega)]
  · have e : 2 ^ 34 ≤ 2 ^ t := Nat.pow_le_pow_right (by omega) (by omega)
    rw [Nat.testBit_lt_two_pow ((fld_lt _ _).trans_le e),
      Nat.testBit_lt_two_pow ((fld_lt _ _).trans_le e)]

lemma ps_eq (N i j : ℕ) : ps N i j = 34 * (i + N * j) := rfl

lemma ps_ne {N i j i' j' : ℕ} (hi : i < N) (hi' : i' < N) (h : ¬ (i = i' ∧ j = j')) :
    ps N i' j' + 34 ≤ ps N i j ∨ ps N i j + 34 ≤ ps N i' j' := by
  have hne : i + N * j ≠ i' + N * j' := by
    intro e
    have h1 := congrArg (· % N) e
    have h2 := congrArg (· / N) e
    simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hi'] at h1
    simp only [Nat.add_mul_div_left _ _ (show 0 < N by omega), Nat.div_eq_of_lt hi,
      Nat.div_eq_of_lt hi', Nat.zero_add] at h2
    exact h ⟨h1, h2⟩
  rw [ps_eq, ps_eq]
  omega

lemma opp_lt (m : ℕ) : opp m < 2 ^ 34 := Nat.mod_lt _ (by norm_num)

lemma f8_lt (m : ℕ) : f8 m < 2 ^ 34 := Nat.mod_lt _ (by norm_num)

lemma third_lt (A B : ℕ) : third A B < 2 ^ 34 := Nat.mod_lt _ (by norm_num)

lemma land_lt {a b : ℕ} (h : a < 2 ^ 34) : Nat.land a b < 2 ^ 34 :=
  lt_of_le_of_lt (Nat.and_le_left (n := a) (m := b)) h

lemma dom_lt (N U S i j : ℕ) : dom N U S i j < 2 ^ 34 := by
  rw [dom]
  cases Nat.beq (fld S (ps N i j)) 0 with
  | true => exact land_lt (fld_lt _ _)
  | false => exact fld_lt _ _

lemma land_bit {a b t : ℕ} (h : a.testBit t = true) (h' : b.testBit t = true) :
    (Nat.land a b).testBit t = true := by
  change (a &&& b).testBit t = true
  rw [Nat.testBit_and, h, h']; rfl

lemma ne_zero_of_bit {S j : ℕ} (h : S.testBit j = true) : S ≠ 0 := by
  rintro rfl; simp at h

structure Val {N : ℕ} {cd : ℕ → ℕ} (c : Conf N cd) (U S Q : ℕ) : Prop where
  v1 : ∀ i j, i < j → j < N → (dom N U S i j).testBit (c.d i j) = true
  v2 : ∀ i < N, ∀ j < N, i ≠ j → Q.testBit (272 * i + (34 * c.ix i + c.d i j)) = true

section
variable {N : ℕ} {cd : ℕ → ℕ} (c : Conf N cd) {U : ℕ}
include c

lemma wrt_ok {S Q : ℕ} (v : Val c U S Q) {i j x : ℕ} (hij : i < j) (hj : j < N) (hx : x < 2 ^ 34)
    (h : x.testBit (c.d i j) = true) (K : ℕ → Bool) (hK : wrt N S i j x K = true) :
    ∃ S', Val c U S' Q ∧ K S' = true := by
  have h0 := ne_zero_of_bit h
  rw [wrt, beq_false h0, cond_false] at hK
  refine ⟨_, ⟨?_, v.v2⟩, hK⟩
  intro a b hab hb
  by_cases e : i = a ∧ j = b
  · obtain ⟨rfl, rfl⟩ := e
    rw [dom, fld_put _ _ _ hx, beq_false h0, cond_false]; exact h
  · rw [dom, fld_put_ne _ _ _ _ hx (ps_ne (by omega) (by omega) e)]
    exact v.v1 a b hab hb

lemma opp_dom {S Q : ℕ} (v : Val c U S Q) {i j : ℕ} (hij : i < j) (hj : j < N) :
    (opp (dom N U S i j)).testBit (c.d j i) = true := by
  apply opp_spec (c.dlt j hj i (by omega) (by omega))
  rw [← c.rev j hj i (by omega) (by omega)]
  exact v.v1 i j hij hj

lemma row_bit {S Q : ℕ} (v : Val c U S Q) {i j : ℕ} (hi : i < N) (hj : j < N) (hij : i ≠ j) :
    (rowQ Q i).testBit (34 * c.ix i + c.d i j) = true := by
  have h1 := c.ixlt i hi
  have h2 := c.dlt i hi j hj hij
  exact (field_bit Q (272 * i) 272 _ (by omega)).trans (v.v2 i hi j hj hij)

lemma stW_ok {S Q : ℕ} (v : Val c U S Q) {i j A : ℕ} (hi : i < N) (hj : j < N) (hij : i ≠ j)
    (hA : A.testBit (c.d i j) = true) (K : ℕ → Bool) (hK : stW Q i A K = true) :
    ∃ Q', Val c U S Q' ∧ K Q' = true := by
  have h1 := c.ixlt i hi
  have key : ∀ k < N, i ≠ k → (fil (rowQ Q i) A).testBit (34 * c.ix i + c.d i k) = true :=
    fun k hk hik => fil_spec h1 (c.dlt i hi j hj hij) (c.dlt i hi k hk hik)
      (row_bit c v hi hj hij) hA (row_bit c v hi hk hik)
  have hl : fil (rowQ Q i) A < 2 ^ 272 :=
    lt_of_le_of_lt (Nat.and_le_left (n := rowQ Q i)) (Nat.mod_lt _ (by norm_num))
  rw [stW, wrQ, beq_false (ne_zero_of_bit (key j hj hij)), cond_false] at hK
  refine ⟨_, ⟨v.v1, ?_⟩, hK⟩
  intro a ha b hb hab
  have h2 := c.ixlt a ha
  have h3 := c.dlt a ha b hb hab
  refine (put_bit Q (272 * i) 272 _ _ hl).trans ?_
  by_cases e : a = i
  · subst e
    rw [if_pos ⟨by omega, by omega⟩, Nat.add_sub_cancel_left]
    exact key b hb hab
  · rw [if_neg (by omega)]
    exact v.v2 a ha b hb hab

lemma stT_ok {S Q : ℕ} (v : Val c U S Q) {t i j k : ℕ} (hij : i < j) (hjk : j < k) (hk : k < N)
    (K : ℕ → ℕ → Bool) (h : stT N U S Q t i j k K = true) :
    ∃ S' Q', Val c U S' Q' ∧ K S' Q' = true := by
  have a1 := v.v1 i j hij (by omega)
  have a2 := v.v1 j k hjk hk
  have a3 := v.v1 i k (by omega) hk
  have b3 := opp_dom c v (show i < k by omega) hk
  have l1 := c.dlt i (by omega) j (by omega) (by omega)
  have l2 := c.dlt j (by omega) k hk (by omega)
  have l3 := c.dlt k hk i (by omega) (by omega)
  have tr := c.tri
  rw [stT] at h
  cases o1 : Nat.beq t 1 with
  | true =>
    rw [o1, cond_true] at h
    obtain ⟨S', v', h'⟩ := wrt_ok c v hij (by omega) (land_lt (third_lt _ _))
      (land_bit (third_spec l2 l3 l1 a2 b3 (tr j (by omega) k hk i (by omega) (by omega) (by omega)
        (by omega))) a1) _ h
    exact ⟨S', Q, v', h'⟩
  | false =>
    rw [o1, cond_false] at h
    cases o2 : Nat.beq t 2 with
    | true =>
      rw [o2, cond_true] at h
      obtain ⟨S', v', h'⟩ := wrt_ok c v hjk hk (land_lt (third_lt _ _))
        (land_bit (third_spec l3 l1 l2 b3 a1 (tr k hk i (by omega) j (by omega) (by omega) (by omega)
          (by omega))) a2) _ h
      exact ⟨S', Q, v', h'⟩
    | false =>
      rw [o2, cond_false] at h
      have e := third_spec l1 l2 l3 a1 a2 (tr i (by omega) j (by omega) k hk (by omega) (by omega)
        (by omega))
      rw [c.rev i (by omega) k hk (by omega)] at e
      obtain ⟨S', v', h'⟩ := wrt_ok c v (show i < k by omega) hk (land_lt (opp_lt _))
        (land_bit (opp_spec (c.dlt i (by omega) k hk (by omega)) e) a3) _ h
      exact ⟨S', Q, v', h'⟩

lemma stD_ok {S Q : ℕ} (v : Val c U S Q) {t i j : ℕ} (hij : i < j) (hj : j < N)
    (K : ℕ → ℕ → Bool) (h : stD N U S Q t i j K = true) :
    ∃ S' Q', Val c U S' Q' ∧ K S' Q' = true := by
  have hi : i < N := by omega
  have a1 := v.v1 i j hij hj
  have b1 := opp_dom c v hij hj
  have l1 := c.dlt i hi j hj (by omega)
  have l2 := c.dlt j hj i hi (by omega)
  rw [stD] at h
  cases o1 : Nat.beq t 4 with
  | true =>
    rw [o1, cond_true] at h
    obtain ⟨S', v', h'⟩ := wrt_ok c v hij hj (land_lt (f8_lt _))
      (land_bit (f8_spec (c.ixlt i hi) l1 (row_bit c v hi hj (by omega))) a1) _ h
    exact ⟨S', Q, v', h'⟩
  | false =>
  rw [o1, cond_false] at h
  cases o2 : Nat.beq t 5 with
  | true =>
    rw [o2, cond_true] at h
    have e := f8_spec (c.ixlt j hj) l2 (row_bit c v hj hi (by omega))
    rw [c.rev i hi j hj (by omega)] at e
    obtain ⟨S', v', h'⟩ := wrt_ok c v hij hj (land_lt (opp_lt _))
      (land_bit (opp_spec l1 e) a1) _ h
    exact ⟨S', Q, v', h'⟩
  | false =>
  rw [o2, cond_false] at h
  cases o3 : Nat.beq t 6 with
  | true =>
    rw [o3, cond_true] at h
    obtain ⟨Q', v', h'⟩ := stW_ok c v hi hj (by omega) a1 _ h
    exact ⟨S, Q', v', h'⟩
  | false =>
    rw [o3, cond_false] at h
    obtain ⟨Q', v', h'⟩ := stW_ok c v hj hi (by omega) b1 _ h
    exact ⟨S, Q', v', h'⟩

lemma st1_ok {S Q : ℕ} (v : Val c U S Q) (t i j k : ℕ) (K : ℕ → ℕ → Bool)
    (h : st1 N U S Q t i j k K = true) : ∃ S' Q', Val c U S' Q' ∧ K S' Q' = true := by
  rw [st1] at h
  cases o0 : Nat.beq t 0 with
  | true => rw [o0, cond_true] at h; exact ⟨S, Q, v, h⟩
  | false =>
  rw [o0, cond_false] at h
  cases o1 : Nat.ble (Nat.succ i) j with
  | false => rw [o1, cond_false] at h; cases h
  | true =>
  cases o2 : Nat.ble (Nat.succ j) N with
  | false => rw [o1, o2, cond_true, cond_false] at h; cases h
  | true =>
  rw [o1, o2, cond_true, cond_true] at h
  have hij : i < j := Nat.le_of_ble_eq_true o1
  have hj : j < N := Nat.le_of_ble_eq_true o2
  cases o3 : Nat.ble t 3 with
  | false => rw [o3, cond_false] at h; exact stD_ok c v hij hj K h
  | true =>
  rw [o3, cond_true] at h
  cases o4 : Nat.ble (Nat.succ j) k with
  | false => rw [o4, cond_false] at h; cases h
  | true =>
  cases o5 : Nat.ble (Nat.succ k) N with
  | false => rw [o4, o5, cond_true, cond_false] at h; cases h
  | true =>
  rw [o4, o5, cond_true, cond_true] at h
  exact stT_ok c v hij (Nat.le_of_ble_eq_true o4) (Nat.le_of_ble_eq_true o5) K h

lemma opT_ok {S Q : ℕ} (v : Val c U S Q) (a b x t1 t2 t3 : ℕ) (K : ℕ → ℕ → Bool)
    (h : opT N U S Q a b x t1 t2 t3 K = true) : ∃ S' Q', Val c U S' Q' ∧ K S' Q' = true := by
  rw [opT] at h
  rcases cdt h with h | h
  · exact st1_ok c v _ _ _ _ K h
  rcases cdt h with h | h
  · exact st1_ok c v _ _ _ _ K h
  · exact st1_ok c v _ _ _ _ K h

lemma exec_ok : ∀ n X a b e S Q K, Val c U S Q → exec N U n X a b e S Q K = true →
    ∃ S' Q', Val c U S' Q' ∧ K S' Q' = true := by
  intro n
  induction n with
  | zero => intro X a b e S Q K v h; exact ⟨S, Q, v, h⟩
  | succ n ih =>
    intro X a b e S Q K v h
    have go : ∀ {a b e : ℕ}, (∃ S' Q', Val c U S' Q' ∧ exec N U n (Nat.shiftRight X 8) a b e S' Q' K = true) →
        ∃ S' Q', Val c U S' Q' ∧ K S' Q' = true := by
      rintro a b e ⟨S', Q', v', h'⟩
      exact ih _ _ _ _ _ _ _ v' h'
    rcases cdt h with h | h
    · exact ⟨S, Q, v, h⟩
    rcases cdt h with h | h
    · exact ih _ _ _ _ _ _ _ v h
    rcases cdt h with h | h
    · rcases cdt h with h | h
      · rcases cdt h with h | h
        · exact go (st1_ok c v _ _ _ _ _ h)
        · exact ih _ _ _ _ _ _ _ v h
      rcases cdt h with h | h
      · rcases cdt h with h | h
        · exact go (st1_ok c v _ _ _ _ _ h)
        · exact ih _ _ _ _ _ _ _ v h
      rcases cdt h with h | h
      · exact go (opT_ok c v _ _ _ _ _ _ _ h)
      · exact go (opT_ok c v _ _ _ _ _ _ _ h)
    · rcases cdt h with h | h
      · exact ih _ _ _ _ _ _ _ v h
      rcases cdt h with h | h
      · exact go (st1_ok c v _ _ _ _ _ h)
      · exact go (st1_ok c v _ _ _ _ _ h)

lemma seg_ok : ∀ l S Q K, Val c U S Q → seg N U l S Q K = true →
    ∃ S' Q', Val c U S' Q' ∧ K S' Q' = true := by
  intro l
  induction l with
  | nil => intro S Q K v h; exact ⟨S, Q, v, h⟩
  | cons q l ih =>
    intro S Q K v h
    have h : exec N U 64 q 0 0 127 S Q (fun S Q => seg N U l S Q K) = true := h
    obtain ⟨S', Q', v', h'⟩ := exec_ok c _ _ _ _ _ _ _ _ v h
    exact ih _ _ _ v' h'

lemma run_ok : ∀ p S Q, Val c U S Q → run N U p S Q = true → False := by
  intro p
  induction p with
  | S l =>
    intro S Q v h
    obtain ⟨S', Q', v', h'⟩ := seg_ok c _ _ _ _ v h
    cases h'
  | X l i j m a b iha ihb =>
    intro S Q v h
    obtain ⟨S', Q', v', h⟩ := seg_ok c _ _ _ _ v h
    cases o1 : Nat.ble (Nat.succ i) j with
    | false => rw [o1, cond_false] at h; cases h
    | true =>
    cases o2 : Nat.ble (Nat.succ j) N with
    | false => rw [o1, o2, cond_true, cond_false] at h; cases h
    | true =>
    rw [o1, o2, cond_true, cond_true] at h
    have hij : i < j := Nat.le_of_ble_eq_true o1
    have hj : j < N := Nat.le_of_ble_eq_true o2
    have hd := v'.v1 i j hij hj
    have hl := c.dlt i (by omega) j hj (by omega)
    cases o3 : wrt N S' i j (Nat.land (dom N U S' i j) m) (fun S => run N U a S Q') with
    | false =>
      have h : (bif wrt N S' i j (Nat.land (dom N U S' i j) m) (fun S => run N U a S Q') then
        _ else false) = true := h
      rw [o3, cond_false] at h; cases h
    | true =>
    have h : (bif wrt N S' i j (Nat.land (dom N U S' i j) m) (fun S => run N U a S Q') then
        wrt N S' i j (Nat.land (dom N U S' i j) (Nat.xor 17179869183 m)) (fun S => run N U b S Q')
        else false) = true := h
    rw [o3, cond_true] at h
    cases hm : m.testBit (c.d i j) with
    | true =>
      obtain ⟨S2, v2, h2⟩ := wrt_ok c v' hij hj (land_lt (dom_lt _ _ _ _ _)) (land_bit hd hm) _ o3
      exact iha _ _ v2 h2
    | false =>
      have hx : (Nat.xor 17179869183 m).testBit (c.d i j) = true := by
        change (17179869183 ^^^ m).testBit (c.d i j) = true
        rw [Nat.testBit_xor, hm, Bool.xor_false]
        revert hl; generalize c.d i j = z; revert z; decide
      obtain ⟨S2, v2, h2⟩ := wrt_ok c v' hij hj (land_lt (dom_lt _ _ _ _ _)) (land_bit hd hx) _ h
      exact ihb _ _ v2 h2

end

lemma bQ_spec (P : ℕ) {i s : ℕ} (h : (rowM (idx P i)).testBit s = true) :
    ∀ n, i < n → (bQ P n).testBit (272 * i + s) = true := by
  intro n
  induction n with
  | zero => intro h; omega
  | succ n ih =>
    intro hn
    change (bQ P n ||| (rowM (idx P n) <<< (272 * n))).testBit _ = true
    rw [Nat.testBit_or, Bool.or_eq_true]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hn with h1 | rfl
    · exact Or.inl (ih h1)
    · right
      rw [Nat.testBit_shiftLeft, Nat.add_sub_cancel_left, h, decide_eq_true (by omega)]; rfl

lemma bU_spec (P : ℕ) {i s : ℕ} (h : (f8 (rowM (idx P i))).testBit s = true) :
    ∀ n, i < n → (bU P n).testBit (34 * i + s) = true := by
  intro n
  induction n with
  | zero => intro h; omega
  | succ n ih =>
    intro hn
    change (bU P n ||| (f8 (rowM (idx P n)) <<< (34 * n))).testBit _ = true
    rw [Nat.testBit_or, Bool.or_eq_true]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hn with h1 | rfl
    · exact Or.inl (ih h1)
    · right
      rw [Nat.testBit_shiftLeft, Nat.add_sub_cancel_left, h, decide_eq_true (by omega)]; rfl

lemma cert_ok {N P : ℕ} {p : Pg} (h : cert N P p = true) (lt : ∀ i < N, idx P i < 154)
    (c : Conf N (cod P)) : False := by
  have r : ∀ i < N, ∀ j < N, i ≠ j →
      (rowM (idx P i)).testBit (34 * c.ix i + c.d i j) = true := by
    intro i hi j hj hij
    have h1 := c.ixlt i hi
    have h2 := c.dlt i hi j hj hij
    have h3 := c.mem i hi j hj hij
    rw [cod, ← mt_spec _ (lt i hi) _ h1, mt, show (17179869184 : ℕ) = 2 ^ 34 by norm_num,
      field_bit _ _ _ _ h2] at h3
    refine (field_bit MT (272 * idx P i) 272 _ (by omega)).trans ?_
    rw [← h3]; congr 1; ring
  refine run_ok c p _ _ ⟨?_, ?_⟩ h
  · intro i j hij hj
    have u : ∀ i < N, ∀ j < N, i ≠ j → (fld (bU P N) (34 * i)).testBit (c.d i j) = true := by
      intro i hi j hj hij
      have h2 := c.dlt i hi j hj hij
      rw [fld_bit _ _ _ h2]
      exact bU_spec P (f8_spec (c.ixlt i hi) h2 (r i hi j hj hij)) N hi
    have e : fld 0 (ps N i j) = 0 := by
      change (0 >>> ps N i j) % 17179869184 = 0
      simp
    rw [dom, e, Nat.beq_refl, cond_true]
    refine land_bit (u i (by omega) j hj (by omega)) ?_
    apply opp_spec (c.dlt i (by omega) j hj (by omega))
    rw [← c.rev i (by omega) j hj (by omega)]
    exact u j hj i (by omega) (by omega)
  · intro i hi j hj hij
    exact bQ_spec P (r i hi j hj hij) N hi


/-! ## From the points to the checker -/

lemma still_sem {f : ℕ → Bool} (isl : ∀ t, f t ≠ f (t + 1) → f (t + 1) = f (t + 2))
    {s : Bool} {i j k : ℕ} (hij : i < j) (hjk : j < k) (h0 : f 0 = s)
    (h : ∀ m ≤ 8, f (2 * m + 1) = (s ^^ (decide (i < m) ^^ (decide (j < m) ^^ decide (k < m))))) :
    ∃ m < 8, ∀ t < 17, f t = st s i j k m t := by
  have bl : ∀ a b, Nat.blt a b = decide (a < b) := by
    intro a b
    by_cases h : a < b
    · rw [decide_eq_true h]; exact Nat.ble_eq_true_of_le h
    · rw [decide_eq_false h]
      cases e : Nat.blt a b with
      | false => rfl
      | true => exact absurd (Nat.le_of_ble_eq_true e) h
  let g : ℕ → ℕ := fun q => (f (2 * q + 2) ^^ f (2 * q + 1)).toNat
  have hg : ∀ q, g q < 2 := by
    intro q; dsimp only [g]; cases (f (2 * q + 2) ^^ f (2 * q + 1)) <;> decide
  have gb : ∀ q, f (2 * q + 2) = (f (2 * q + 1) ^^ Nat.beq (g q) 1) := by
    intro q; dsimp only [g]; cases f (2 * q + 2) <;> cases f (2 * q + 1) <;> rfl
  have a1 := hg i
  have a2 := hg j
  have a3 := hg k
  refine ⟨g i + 2 * g j + 4 * g k, by omega, ?_⟩
  intro t ht
  rw [st]
  simp only [bl]
  rw [show (g i + 2 * g j + 4 * g k) % 2 = g i by omega,
    show (g i + 2 * g j + 4 * g k) / 2 % 2 = g j by omega,
    show (g i + 2 * g j + 4 * g k) / 4 % 2 = g k by omega]
  rcases Nat.eq_zero_or_pos t with rfl | hp
  · exact h0
  rw [beq_false (show t ≠ 0 by omega), cond_false]
  rcases Nat.mod_two_eq_zero_or_one t with e | e
  · obtain ⟨q, rfl⟩ : ∃ q, t = 2 * q + 2 := ⟨t / 2 - 1, by omega⟩
    rw [beq_false (show (2 * q + 2) % 2 ≠ 1 by omega), cond_false,
      show (2 * q + 2) / 2 - 1 = q by omega, ← h q (by omega)]
    by_cases c1 : q = i
    · subst c1; rw [Nat.beq_refl, cond_true]; exact gb q
    rw [beq_false c1, cond_false]
    by_cases c2 : q = j
    · subst c2; rw [Nat.beq_refl, cond_true]; exact gb q
    rw [beq_false c2, cond_false]
    by_cases c3 : q = k
    · subst c3; rw [Nat.beq_refl, cond_true]; exact gb q
    rw [beq_false c3, cond_false]
    have e1 : f (2 * q + 3) = f (2 * q + 1) := by
      rw [show 2 * q + 3 = 2 * (q + 1) + 1 by ring, h (q + 1) (by omega), h q (by omega),
        show decide (i < q + 1) = decide (i < q) from decide_eq_decide.mpr (by omega),
        show decide (j < q + 1) = decide (j < q) from decide_eq_decide.mpr (by omega),
        show decide (k < q + 1) = decide (k < q) from decide_eq_decide.mpr (by omega)]
    by_contra hne
    have := isl (2 * q + 1) (Ne.symm hne)
    exact hne (this.trans e1)
  · obtain ⟨q, rfl⟩ : ∃ q, t = 2 * q + 1 := ⟨t / 2, by omega⟩
    rw [show (2 * q + 1) % 2 = 1 by omega, Nat.beq_refl, cond_true,
      show (2 * q + 1) / 2 = q by omega]
    exact h q (by omega)

lemma ch_sem {f : ℕ → Bool} (isl : ∀ t, f t ≠ f (t + 1) → f (t + 1) = f (t + 2))
    {s : Bool} {i j : ℕ} (h0 : f 0 = s) (h1 : f 1 = !s)
    (h : ∀ q ≤ 7, f (2 + 2 * q) = (!s ^^ (decide (i < q) ^^ decide (j < q)))) (hij : i < j) :
    ∃ m < 8, ∀ t < 17, f t = ch s i j m t := by
  have bl : ∀ a b, Nat.blt a b = decide (a < b) := by
    intro a b
    by_cases h : a < b
    · rw [decide_eq_true h]; exact Nat.ble_eq_true_of_le h
    · rw [decide_eq_false h]
      cases e : Nat.blt a b with
      | false => rfl
      | true => exact absurd (Nat.le_of_ble_eq_true e) h
  let g : ℕ → ℕ := fun q => (f (2 * q + 3) ^^ f (2 + 2 * q)).toNat
  have hg : ∀ q, g q < 2 := by
    intro q; dsimp only [g]; cases (f (2 * q + 3) ^^ f (2 + 2 * q)) <;> decide
  have gb : ∀ q, f (2 * q + 3) = (f (2 + 2 * q) ^^ Nat.beq (g q) 1) := by
    intro q; dsimp only [g]; cases f (2 * q + 3) <;> cases f (2 + 2 * q) <;> rfl
  have a1 := hg i
  have a2 := hg j
  refine ⟨g i + 2 * g j, by omega, ?_⟩
  intro t ht
  rw [ch]
  simp only [bl]
  rw [show (g i + 2 * g j) % 2 = g i by omega, show (g i + 2 * g j) / 2 % 2 = g j by omega]
  by_cases t0 : t = 0
  · subst t0; exact h0
  rw [beq_false t0, cond_false]
  by_cases t1 : t = 1
  · subst t1; exact h1
  rw [beq_false t1, cond_false]
  rcases Nat.mod_two_eq_zero_or_one t with e | e
  · obtain ⟨q, rfl⟩ : ∃ q, t = 2 + 2 * q := ⟨t / 2 - 1, by omega⟩
    rw [e, Nat.beq_refl, cond_true, show (2 + 2 * q) / 2 - 1 = q by omega]
    exact h q (by omega)
  · obtain ⟨q, rfl⟩ : ∃ q, t = 2 * q + 3 := ⟨t / 2 - 1, by omega⟩
    rw [beq_false (show (2 * q + 3) % 2 ≠ 0 by omega), cond_false,
      show (2 * q + 3) / 2 - 1 = q by omega, ← h q (by omega)]
    by_cases c1 : q = i
    · subst c1; rw [Nat.beq_refl, cond_true]; exact gb q
    rw [beq_false c1, cond_false]
    by_cases c2 : q = j
    · subst c2; rw [Nat.beq_refl, cond_true]; exact gb q
    rw [beq_false c2, cond_false]
    have e1 : f (2 * q + 4) = f (2 + 2 * q) := by
      rw [show 2 * q + 4 = 2 + 2 * (q + 1) by ring, h (q + 1) (by omega), h q (by omega),
        show decide (i < q + 1) = decide (i < q) from decide_eq_decide.mpr (by omega),
        show decide (j < q + 1) = decide (j < q) from decide_eq_decide.mpr (by omega)]
    rw [show 2 + 2 * q = 2 * q + 2 by ring] at e1 ⊢
    by_contra hne
    have := isl (2 * q + 2) (Ne.symm hne)
    exact hne (this.trans e1)

lemma idx_still : ∀ q < 112, ∃ s : Bool, ∃ i < 8, ∃ j < 8, ∃ k < 8, i < j ∧ j < k ∧
    codeOf q = 2 * s.toNat + 4 * i + 32 * j + 256 * k := by
  decide +kernel

lemma ws_still (s : Bool) {i j k : ℕ} (hi : i < 8) (hj : j < 8) (hk : k < 8) (m t : ℕ) :
    ws (2 * s.toNat + 4 * i + 32 * j + 256 * k) m t = st s i j k m t := by
  have hs : s.toNat < 2 := by cases s <;> decide
  rw [ws, show (2 * s.toNat + 4 * i + 32 * j + 256 * k) % 2 = 0 by omega,
    show (2 * s.toNat + 4 * i + 32 * j + 256 * k) / 2 % 2 = s.toNat by omega,
    show (2 * s.toNat + 4 * i + 32 * j + 256 * k) / 4 % 8 = i by omega,
    show (2 * s.toNat + 4 * i + 32 * j + 256 * k) / 32 % 8 = j by omega,
    show (2 * s.toNat + 4 * i + 32 * j + 256 * k) / 256 % 8 = k by omega]
  cases s <;> rfl

lemma ws_ch (s : Bool) {i j : ℕ} (hi : i < 8) (hj : j < 8) (m t : ℕ) :
    ws (1 + 2 * s.toNat + 4 * i + 32 * j) m t = ch s i j m t := by
  have hs : s.toNat < 2 := by cases s <;> decide
  rw [ws, show (1 + 2 * s.toNat + 4 * i + 32 * j) % 2 = 1 by omega,
    show (1 + 2 * s.toNat + 4 * i + 32 * j) / 2 % 2 = s.toNat by omega,
    show (1 + 2 * s.toNat + 4 * i + 32 * j) / 4 % 8 = i by omega,
    show (1 + 2 * s.toNat + 4 * i + 32 * j) / 32 % 8 = j by omega]
  cases s <;> rfl

/-- Signature of a word: the ticks 0, 1 and the ticks that the class fixes. -/
def sg (f : ℕ → Bool) : ℕ → ℕ
  | 0 => (f 0).toNat + 2 * (f 1).toNat
  | n + 1 => sg f n + 2 ^ (n + 2) *
      (f (bif Nat.beq (f 0).toNat (f 1).toNat then 2 * n + 1 else 2 * n + 2)).toNat

lemma sg_congr {f f' : ℕ → Bool} (h : ∀ t < 17, f t = f' t) : ∀ n ≤ 8, sg f n = sg f' n := by
  intro n
  induction n with
  | zero => intro _; rw [sg, sg, h 0 (by omega), h 1 (by omega)]
  | succ n ih =>
    intro hn
    rw [sg, sg, ih (by omega), h 0 (by omega), h 1 (by omega)]
    cases Nat.beq (f' 0).toNat (f' 1).toNat
    · rw [cond_false, h _ (by omega)]
    · rw [cond_true, h _ (by omega)]

lemma sg_inv : ∀ q < 154, ∀ m < 8, (INV >>> (8 * sg (ws (codeOf q) m) 8)) % 256 = q := by
  decide +kernel

lemma sem_inj {f : ℕ → Bool} {q q' m m' : ℕ} (hq : q < 154) (hq' : q' < 154)
    (h : Sem f (codeOf q) m) (h' : Sem f (codeOf q') m') : q = q' := by
  rw [← sg_inv q hq m h.1, ← sg_inv q' hq' m' h'.1, ← sg_congr h.2 8 le_rfl,
    ← sg_congr h'.2 8 le_rfl]

/-- The points of the checker exist, so the checker gives a contradiction. -/
lemma link {M N P : ℕ} {p : Pg} {d : Fin M → Fin M → ℕ} {b : Fin M → ℕ → Bool}
    (bd : ∀ x y, x ≠ y → d x y < 2 * 17)
    (rev : ∀ x y, x ≠ y → d y x + 17 = d x y ∨ d x y + 17 = d y x)
    (tri : ∀ x y z, x ≠ y → y ≠ z → x ≠ z → T (d x y) (d y z) (d z x))
    (anti : ∀ x t, b x (t + 17) = !(b x t))
    (isl : ∀ x t, b x t ≠ b x (t + 1) → b x (t + 1) = b x (t + 2))
    (fit : ∀ x y, x ≠ y → b x (d x y) = true ∧ b x (d x y + 1) = true)
    (inc : ∀ i < N, ∀ j < N, i ≠ j → idx P i ≠ idx P j) (lt : ∀ i < N, idx P i < 154)
    (ex : ∀ i < N, ∃ x, ∃ m, Sem (b x) (codeOf (idx P i)) m)
    (h : cert N P p = true) : False := by
  classical
  by_cases hN : N = 0
  · subst hN
    exact cert_ok h lt ⟨fun _ _ => 0, fun _ => 0, fun i hi => by omega, fun i hi => by omega,
      fun i hi => by omega, fun i hi => by omega, fun i hi => by omega⟩
  obtain ⟨x0, _⟩ := ex 0 (by omega)
  have : Nonempty (Fin M) := ⟨x0⟩
  choose! x m hs using ex
  have ne : ∀ i < N, ∀ j < N, i ≠ j → x i ≠ x j := by
    intro i hi j hj hij e
    have h1 := hs i hi
    have h2 := hs j hj
    rw [e] at h1
    exact inc i hi j hj hij (sem_inj (lt i hi) (lt j hj) h1 h2)
  refine cert_ok h lt ⟨fun i j => d (x i) (x j), m, fun i hi => (hs i hi).1, ?_, ?_, ?_, ?_⟩
  · intro i hi j hj hij; exact bd _ _ (ne i hi j hj hij)
  · intro i hi j hj hij
    have h1 := bd _ _ (ne i hi j hj hij)
    have h2 := bd _ _ (ne j hj i hi hij.symm)
    have h3 := rev _ _ (ne i hi j hj hij)
    omega
  · intro i hi j hj hij
    obtain ⟨f1, f2⟩ := fit _ _ (ne i hi j hj hij)
    exact sem_mask (anti _) (isl _) (hs i hi) (bd _ _ (ne i hi j hj hij)) f1 f2
  · intro i hi j hj k hk h1 h2 h3
    exact tri _ _ _ (ne i hi j hj h1) (ne j hj k hk h2) (ne i hi k hk h3)

lemma idx_ch : ∀ j < 7, ∀ i < j, i + j * (j - 1) / 2 < 21 ∧ ∀ s : Bool,
    codeOf (2 * (56 + (i + j * (j - 1) / 2)) + s.toNat) = 1 + 2 * s.toNat + 4 * i + 32 * j := by
  decide +kernel

/-! ## Symmetries of slot 0 -/

/-- Class number after the exchange of the two signs. -/
def cq (q : ℕ) : ℕ := bif Nat.ble 112 q then q + 1 - 2 * (q % 2) else (q + 56) % 112

/-- Class number after the reflection `t ↦ 1 - t`. -/
def rq (q : ℕ) : ℕ := (0x7071727376777c7d84858e8f747578797e7f868790917a7b80818889929382838a8b94958c8d9697989938393e4d3a3f4e43525c3b404f44535d475660663c415045545e485761674a5963696c3d425146555f495862684b5a646a6d4c5b656b6e6f000106150207160b1a240308170c1b250f1e282e0409180d1c26101f292f12212b3134050a190e1d2711202a3013222c323514232d333637 >>> (8 * q)) % 256

/-- The cell pair after the reflection. -/
def ra (a : ℕ) : ℕ := rq (112 + 2 * a) / 2 - 56

/-- Word number after the reflection. -/
def rm (q m : ℕ) : ℕ := (bif Nat.ble 112 q then 569483 else 1139551) >>> (3 * m) % 8

lemma cq_ok : ∀ q < 154, cq q < 154 ∧ cq (cq q) = q ∧ (q < 112 → cq q < 112) ∧
    (112 ≤ q → cq q / 2 = q / 2) := by
  decide +kernel

lemma rq_ok : ∀ q < 154, rq q < 154 ∧ rq (rq q) = q ∧ (q < 112 → rq q < 112) ∧
    (112 ≤ q → 112 ≤ rq q ∧ ra (q / 2 - 56) = rq q / 2 - 56) := by
  decide +kernel

lemma ra_ok : ∀ a < 21, ra a < 21 ∧ ra (ra a) = a := by decide +kernel

lemma ws_cq : ∀ q < 154, ∀ m < 8, ∀ t < 17, ws (codeOf (cq q)) m t = !ws (codeOf q) m t := by
  decide +kernel

lemma ws_rq : ∀ q < 154, ∀ m < 8, rm q m < 8 ∧ ∀ t < 17, ws (codeOf (rq q)) (rm q m) t =
    bif Nat.beq t 0 then ws (codeOf q) m 1 else bif Nat.beq t 1 then ws (codeOf q) m 0 else
      !ws (codeOf q) m (18 - t) := by
  decide +kernel

/-- A configuration at slot 0: all classes but `μ` have a point, and the opposite pairs `a`, `a'` exist. -/
def Cf (μ a a' : ℕ) : Prop := ∃ (M : ℕ) (d : Fin M → Fin M → ℕ) (b : Fin M → ℕ → Bool),
  (∀ x y, x ≠ y → d x y < 2 * 17) ∧
  (∀ x y, x ≠ y → d y x + 17 = d x y ∨ d x y + 17 = d y x) ∧
  (∀ x y z, x ≠ y → y ≠ z → x ≠ z → T (d x y) (d y z) (d z x)) ∧
  (∀ x t, b x (t + 17) = !(b x t)) ∧
  (∀ x t, b x t ≠ b x (t + 1) → b x (t + 1) = b x (t + 2)) ∧
  (∀ x y, x ≠ y → b x (d x y) = true ∧ b x (d x y + 1) = true) ∧
  ∀ q < 154, (q < 112 ∧ q ≠ μ ∨ 112 ≤ q ∧ (q / 2 = 56 + a ∨ q / 2 = 56 + a')) →
    ∃ x m, Sem (b x) (codeOf q) m

def tn (p q : ℕ) : ℕ := if p ≤ q then q - p else q + 2 * 17 - p

lemma tn_rev {p q : ℕ} (hp : p < 34) (hq : q < 34) (h : 2 ≤ tn p q) : tn q p = 34 - tn p q := by
  unfold tn at *; split_ifs at * <;> omega

lemma tn_neg : ∀ p < 34, ∀ q < 34, 2 ≤ tn p q → tn (33 * p % 34) (33 * q % 34) = 34 - tn p q := by
  decide +kernel

lemma T_iff (a b c : ℕ) : T a b c ↔
    (2 ≤ tn a b ∧ tn a b ≤ 17 ∧ 2 ≤ tn b c ∧ tn b c ≤ 17 ∧ 2 ≤ tn c a ∧ tn c a ≤ 17) ∨
    (17 ≤ tn a b ∧ tn a b + 2 ≤ 34 ∧ 17 ≤ tn b c ∧ tn b c + 2 ≤ 34 ∧ 17 ≤ tn c a ∧ tn c a + 2 ≤ 34) :=
  Iff.rfl

lemma T_rev {a b c : ℕ} (ha : a < 34) (hb : b < 34) (hc : c < 34) (h : T a b c) : T b a c := by
  rw [T_iff] at *
  have h1 := tn_rev ha hb (by omega)
  have h2 := tn_rev hb hc (by omega)
  have h3 := tn_rev hc ha (by omega)
  omega

lemma T_neg {a b c : ℕ} (ha : a < 34) (hb : b < 34) (hc : c < 34) (h : T a b c) :
    T (33 * a % 34) (33 * b % 34) (33 * c % 34) := by
  rw [T_iff] at *
  have h1 := tn_neg a ha b hb (by omega)
  have h2 := tn_neg b hb c hc (by omega)
  have h3 := tn_neg c hc a ha (by omega)
  omega

lemma per {f : ℕ → Bool} (anti : ∀ t, f (t + 17) = !(f t)) (t : ℕ) : f t = f (t % 34) := by
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    rcases Nat.lt_or_ge t 34 with h | h
    · rw [Nat.mod_eq_of_lt h]
    · have h1 := anti (t - 34)
      have h2 := anti (t - 34 + 17)
      rw [h1, show t - 34 + 17 + 17 = t by omega, Bool.not_not] at h2
      rw [h2, ih (t - 34) (by omega), show (t - 34) % 34 = t % 34 by omega]

lemma Cf.comp {μ a a' : ℕ} (hμ : μ < 112) (h : Cf μ a a') : Cf (cq μ) a a' := by
  obtain ⟨M, d, b, bd, rev, tri, anti, isl, fit, pr⟩ := h
  refine ⟨M, fun x y => d y x, fun x t => !b x t, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y h; exact bd y x h.symm
  · intro x y h; exact (rev x y h).symm
  · intro x y z h1 h2 h3
    exact T_rev (bd z y h2.symm) (bd y x h1.symm) (bd x z h3) (tri z y x h2.symm h1.symm h3.symm)
  · intro x t; simp only [anti]
  · intro x t h
    have := isl x t (fun e => h (by simp only [e]))
    simp only [this]
  · intro x y h
    have h1 := (fit x y h).1
    have h2 := (fit x y h).2
    have key : ∀ e, b x (d x y + e) = true → b x (d y x + e) = false := by
      intro e he
      rcases rev x y h with r | r
      · have := anti x (d y x + e)
        rw [show d y x + e + 17 = d x y + e by omega, he] at this
        revert this; cases b x (d y x + e) <;> simp
      · rw [← r, show d x y + 17 + e = d x y + e + 17 by omega, anti, he]; rfl
    have k0 := key 0 h1
    rw [Nat.add_zero] at k0
    simp only [k0, key 1 h2, Bool.not_false, and_self]
  · intro q hq h
    obtain ⟨c1, c2, c3, c4⟩ := cq_ok q hq
    obtain ⟨x, m, hm, hs⟩ := pr (cq q) c1 (by
      rcases h with ⟨h, h'⟩ | ⟨h, h'⟩
      · exact Or.inl ⟨c3 h, fun e => h' (by rw [← e, c2])⟩
      · have := c4 h
        right; omega)
    refine ⟨x, m, hm, fun t ht => ?_⟩
    have := ws_cq (cq q) c1 m hm t ht
    rw [c2] at this
    simp only [this, hs t ht]

lemma Cf.refl {μ a a' : ℕ} (hμ : μ < 112) (ha : a < 21) (ha' : a' < 21) (h : Cf μ a a') :
    Cf (rq μ) (ra a) (ra a') := by
  obtain ⟨M, d, b, bd, rev, tri, anti, isl, fit, pr⟩ := h
  have eqm : ∀ x s t, s % 34 = t % 34 → b x s = b x t := by
    intro x s t e
    rw [per (anti x) s, per (anti x) t, e]
  refine ⟨M, fun x y => 33 * d x y % 34, fun x t => b x (33 * t + 1), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y h; exact Nat.mod_lt _ (by norm_num)
  · intro x y h
    have := rev x y h
    have := bd x y h
    have := bd y x h.symm
    dsimp only
    omega
  · intro x y z h1 h2 h3
    exact T_neg (bd x y h1) (bd y z h2) (bd z x h3.symm) (tri x y z h1 h2 h3)
  · intro x t
    dsimp only
    rw [← anti]
    exact eqm _ _ _ (by omega)
  · intro x t h
    dsimp only at h ⊢
    by_contra hh
    have e1 : b x (33 * (t + 1) + 1) = b x (33 * t + 33 + 1) := by congr 1
    have e2 : b x (33 * (t + 2) + 1) = b x (33 * t + 33) := eqm _ _ _ (by omega)
    have e3 : b x (33 * t + 1) = b x (33 * t + 33 + 2) := eqm _ _ _ (by omega)
    rw [e1, e2] at hh
    rw [e1, e3] at h
    exact h (isl x (33 * t + 33) (Ne.symm hh)).symm
  · intro x y h
    have h1 := (fit x y h).1
    have h2 := (fit x y h).2
    dsimp only
    constructor
    · rw [← h2]; exact eqm _ _ _ (by omega)
    · rw [← h1]; exact eqm _ _ _ (by omega)
  · intro q hq h
    obtain ⟨c1, c2, c3, c4⟩ := rq_ok q hq
    obtain ⟨x, m, hm, hs⟩ := pr (rq q) c1 (by
      rcases h with ⟨h, h'⟩ | ⟨h, h'⟩
      · exact Or.inl ⟨c3 h, fun e => h' (by rw [← e, c2])⟩
      · obtain ⟨c5, c6⟩ := c4 h
        have r1 := (ra_ok a ha).2
        have r2 := (ra_ok a' ha').2
        right
        refine ⟨c5, ?_⟩
        rcases h' with h' | h'
        · left; rw [show q / 2 - 56 = ra a by omega, r1] at c6; omega
        · right; rw [show q / 2 - 56 = ra a' by omega, r2] at c6; omega)
    obtain ⟨w1, w2⟩ := ws_rq (rq q) c1 m hm
    rw [c2] at w2
    refine ⟨x, rm (rq q) m, w1, fun t ht => ?_⟩
    rw [w2 t ht]
    dsimp only
    by_cases t0 : t = 0
    · subst t0; exact hs 1 (by norm_num)
    rw [beq_false t0, cond_false]
    by_cases t1 : t = 1
    · subst t1
      rw [Nat.beq_refl, cond_true, ← hs 0 (by norm_num)]
      exact eqm _ _ _ (by norm_num)
    rw [beq_false t1, cond_false, ← hs (18 - t) (by omega), ← anti]
    exact eqm _ _ _ (by omega)

/-! ## Certificates and coverage -/

/-- Allowed cell pairs, number of points, the points, the set of their classes, its reflection, program. -/
structure Ct where
  a : ℕ
  a' : ℕ
  N : ℕ
  P : ℕ
  B : ℕ
  B' : ℕ
  p : Pg

/-- Shape of the list of points: strictly increasing, in the class set `B` or in an allowed pair. -/
def okI (P a a' B : ℕ) : ℕ → Bool
  | 0 => true
  | n + 1 => ((Nat.blt (idx P n) 112 && B.testBit (idx P n)) ||
        (Nat.beq (idx P n / 2) (56 + a) || Nat.beq (idx P n / 2) (56 + a'))) &&
      (Nat.beq n 0 || Nat.blt (idx P (n - 1)) (idx P n)) && okI P a a' B n

lemma okI_spec {P a a' B : ℕ} : ∀ N, okI P a a' B N = true → (∀ i < N, idx P i < 112 ∧
    B.testBit (idx P i) = true ∨ (idx P i / 2 = 56 + a ∨ idx P i / 2 = 56 + a')) ∧
      ∀ i j, i < j → j < N → idx P i < idx P j := by
  intro N
  induction N with
  | zero => intro _; exact ⟨fun i h => by omega, fun i j _ h => by omega⟩
  | succ n ih =>
    intro h
    rw [okI, Bool.and_eq_true, Bool.and_eq_true, Bool.or_eq_true, Bool.or_eq_true, Bool.and_eq_true,
      Bool.or_eq_true] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    obtain ⟨g1, g2⟩ := ih h3
    constructor
    · intro i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | rfl
      · exact g1 i h
      · rcases h1 with h | h | h
        · exact Or.inl ⟨Nat.le_of_ble_eq_true h.1, h.2⟩
        · exact Or.inr (Or.inl (Nat.eq_of_beq_eq_true h))
        · exact Or.inr (Or.inr (Nat.eq_of_beq_eq_true h))
    · intro i j hij hj
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h | rfl
      · exact g2 i j hij h
      · rcases h2 with h | h
        · have := Nat.eq_of_beq_eq_true h; omega
        · have h : idx P (j - 1) < idx P j := Nat.le_of_ble_eq_true h
          rcases Nat.lt_or_ge i (j - 1) with h' | h'
          · exact (g2 i (j - 1) h' (by omega)).trans h
          · rwa [show i = j - 1 by omega]

def okR (B B' : ℕ) : ℕ → Bool
  | 0 => true
  | n + 1 => (B'.testBit n || !B.testBit (rq n)) && okR B B' n

lemma okR_spec {B B' : ℕ} : ∀ n, okR B B' n = true → ∀ q < n, B'.testBit q = false →
    B.testBit (rq q) = false := by
  intro n
  induction n with
  | zero => intro _ q h; omega
  | succ n ih =>
    intro h q hq hB
    rw [okR, Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hq with h1 | rfl
    · exact ih h.2 q h1 hB
    · have := h.1
      rw [hB, Bool.false_or] at this
      simpa using this

noncomputable def okC (c : Ct) : Bool :=
  Nat.blt c.a 21 && Nat.blt c.a' 21 && okI c.P c.a c.a' c.B c.N && okR c.B c.B' 112 && cert c.N c.P c.p

def rel (c : Ct) (a a' : ℕ) : Bool :=
  (Nat.beq c.a a || Nat.beq c.a a') && (Nat.beq c.a' a || Nat.beq c.a' a')

lemma rel_spec {c : Ct} {a a' : ℕ} (h : rel c a a' = true) :
    (c.a = a ∨ c.a = a') ∧ (c.a' = a ∨ c.a' = a') := by
  rw [rel, Bool.and_eq_true, Bool.or_eq_true, Bool.or_eq_true] at h
  exact ⟨h.1.imp Nat.eq_of_beq_eq_true Nat.eq_of_beq_eq_true,
    h.2.imp Nat.eq_of_beq_eq_true Nat.eq_of_beq_eq_true⟩

/-- A certificate excludes each missing class that it does not use. -/
lemma cf_cert {c : Ct} (h : okC c = true) {μ a a' : ℕ} (hr : rel c a a' = true)
    (hμ : c.B.testBit μ = false) (hc : Cf μ a a') : False := by
  rw [okC, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨l1, l2⟩, h1⟩, _⟩, h2⟩ := h
  have l1 : c.a < 21 := Nat.le_of_ble_eq_true l1
  have l2 : c.a' < 21 := Nat.le_of_ble_eq_true l2
  obtain ⟨o1, o2⟩ := okI_spec _ h1
  obtain ⟨r1, r2⟩ := rel_spec hr
  obtain ⟨M, d, b, bd, rev, tri, anti, isl, fit, pr⟩ := hc
  have lt : ∀ i < c.N, idx c.P i < 154 := by
    intro i hi
    rcases o1 i hi with h | h <;> omega
  refine link bd rev tri anti isl fit ?_ lt ?_ h2
  · intro a ha c hc hac
    rcases Nat.lt_or_gt_of_ne hac with h1 | h1
    · exact (o2 a c h1 hc).ne
    · exact (o2 c a h1 ha).ne'
  · intro i hi
    refine pr _ (lt i hi) ?_
    rcases o1 i hi with h | h
    · refine Or.inl ⟨h.1, fun e => ?_⟩
      rw [e, hμ] at h
      exact absurd h.2 (by simp)
    · right; omega

def sw (B : ℕ) : ℕ := Nat.lor (Nat.shiftRight B 56) (Nat.shiftLeft B 56)

lemma sw_spec {B μ : ℕ} (hμ : μ < 112) (h : (sw B).testBit μ = false) : B.testBit (cq μ) = false := by
  have h : ((B >>> 56) ||| (B <<< 56)).testBit μ = false := h
  rw [Nat.testBit_or, Bool.or_eq_false_iff, Nat.testBit_shiftRight, Nat.testBit_shiftLeft] at h
  have e : Nat.ble 112 μ = false := by
    cases e : Nat.ble 112 μ with
    | false => rfl
    | true => exact absurd (Nat.le_of_ble_eq_true e) (by omega)
  rw [cq, e, cond_false]
  by_cases h1 : μ < 56
  · rw [show (μ + 56) % 112 = 56 + μ by omega]; exact h.1
  · have := h.2
    rw [decide_eq_true (by omega), Bool.true_and] at this
    rwa [show (μ + 56) % 112 = μ - 56 by omega]

/-- The missing classes that no certificate excludes for the pairs `a`, `a'`. -/
def unc (a a' : ℕ) : List Ct → ℕ
  | [] => 5192296858534827628530496329220095
  | c :: l => Nat.land (Nat.land
      (bif rel c a a' then Nat.land c.B (sw c.B) else 5192296858534827628530496329220095)
      (bif rel c (ra a) (ra a') then Nat.land c.B' (sw c.B') else 5192296858534827628530496329220095))
      (unc a a' l)

lemma full112 : ∀ q < 112, (5192296858534827628530496329220095 : ℕ).testBit q = true := by
  decide +kernel

lemma unc_spec {a a' μ : ℕ} (hμ : μ < 112) : ∀ l : List Ct, (unc a a' l).testBit μ = false →
    ∃ c ∈ l, (rel c a a' = true ∧ (c.B.testBit μ = false ∨ (sw c.B).testBit μ = false)) ∨
      (rel c (ra a) (ra a') = true ∧ (c.B'.testBit μ = false ∨ (sw c.B').testBit μ = false)) := by
  intro l
  induction l with
  | nil => intro h; rw [unc, full112 μ hμ] at h; cases h
  | cons c l ih =>
    intro h
    have h : (((bif rel c a a' then c.B &&& (sw c.B) else 5192296858534827628530496329220095) &&&
      (bif rel c (ra a) (ra a') then c.B' &&& (sw c.B') else 5192296858534827628530496329220095)) &&&
      (unc a a' l)).testBit μ = false := h
    rw [Nat.testBit_and, Nat.testBit_and, Bool.and_eq_false_iff, Bool.and_eq_false_iff] at h
    rcases h with (h | h) | h
    · refine ⟨c, List.mem_cons_self, Or.inl ?_⟩
      cases r : rel c a a' with
      | false => rw [r, cond_false, full112 μ hμ] at h; cases h
      | true => rw [r, cond_true, Nat.testBit_and, Bool.and_eq_false_iff] at h; exact ⟨rfl, h⟩
    · refine ⟨c, List.mem_cons_self, Or.inr ?_⟩
      cases r : rel c (ra a) (ra a') with
      | false => rw [r, cond_false, full112 μ hμ] at h; cases h
      | true => rw [r, cond_true, Nat.testBit_and, Bool.and_eq_false_iff] at h; exact ⟨rfl, h⟩
    · obtain ⟨c', hc, h⟩ := ih h
      exact ⟨c', List.mem_cons_of_mem _ hc, h⟩

lemma okC_refl {c : Ct} (h : okC c = true) {μ : ℕ} (hμ : μ < 112) (hB : c.B'.testBit μ = false) :
    c.B.testBit (rq μ) = false := by
  rw [okC, Bool.and_eq_true, Bool.and_eq_true] at h
  exact okR_spec _ h.1.2 μ hμ hB

lemma cover {l : List Ct} (hl : ∀ c ∈ l, okC c = true) {μ a a' : ℕ} (hμ : μ < 112) (ha : a < 21)
    (ha' : a' < 21) (hu : unc a a' l = 0) (hc : Cf μ a a') : False := by
  obtain ⟨c, hcl, h⟩ := unc_spec hμ l (by rw [hu, Nat.zero_testBit])
  have k := hl c hcl
  have q1 := cq_ok μ (by omega)
  rcases h with ⟨r, h | h⟩ | ⟨r, h | h⟩
  · exact cf_cert k r h hc
  · exact cf_cert k r (sw_spec hμ h) (hc.comp hμ)
  · exact cf_cert k r (okC_refl k hμ h) (hc.refl hμ ha ha')
  · exact cf_cert k r (okC_refl k (q1.2.2.1 hμ) (sw_spec hμ h)) ((hc.comp hμ).refl (q1.2.2.1 hμ) ha ha')

/-! ## The leaf -/

lemma mk_cf {M : ℕ} {d : Fin M → Fin M → ℕ} {b : Fin M → ℕ → Bool} {s₀ : Bool} {i₀ j₀ k₀ : ℕ}
    (bd : ∀ x y, x ≠ y → d x y < 2 * 17)
    (rev : ∀ x y, x ≠ y → d y x + 17 = d x y ∨ d x y + 17 = d y x)
    (tri : ∀ x y z, x ≠ y → y ≠ z → x ≠ z → T (d x y) (d y z) (d z x))
    (anti : ∀ x t, b x (t + 17) = !(b x t))
    (isl : ∀ x t, b x t ≠ b x (t + 1) → b x (t + 1) = b x (t + 2))
    (fit : ∀ x y, x ≠ y → b x (d x y) = true ∧ b x (d x y + 1) = true)
    (pres : ∀ (s : Bool) (i j k : ℕ), i < j → j < k → k < 8 → (s, i, j, k) ≠ (s₀, i₀, j₀, k₀) →
      ∃ x, b x 0 = s ∧ ∀ m ≤ 8,
      b x (2 * m + 1) = (s ^^ (decide (i < m) ^^ (decide (j < m) ^^ decide (k < m)))))
    {i j i' j' : ℕ} (hij : i < j) (hj : j < 7) (hij' : i' < j') (hj' : j' < 7)
    (sp : ∀ s : Bool, ∃ x, b x 0 = s ∧ b x 1 = !s ∧
      ∀ q ≤ 7, b x (2 + 2 * q) = (!s ^^ (decide (i < q) ^^ decide (j < q))))
    (sp' : ∀ s : Bool, ∃ x, b x 0 = s ∧ b x 1 = !s ∧
      ∀ q ≤ 7, b x (2 + 2 * q) = (!s ^^ (decide (i' < q) ^^ decide (j' < q)))) :
    ∃ μ < 112, Cf μ (i + j * (j - 1) / 2) (i' + j' * (j' - 1) / 2) := by
  have chp : ∀ i j, i < j → j < 7 → (∀ s : Bool, ∃ x, b x 0 = s ∧ b x 1 = !s ∧
      ∀ q ≤ 7, b x (2 + 2 * q) = (!s ^^ (decide (i < q) ^^ decide (j < q)))) →
      ∀ q, q / 2 = 56 + (i + j * (j - 1) / 2) → ∃ x m, Sem (b x) (codeOf q) m := by
    intro i j hij hj sp q hq
    obtain ⟨_, r2⟩ := idx_ch j hj i hij
    obtain ⟨s, e⟩ : ∃ s : Bool, q = 2 * (56 + (i + j * (j - 1) / 2)) + s.toNat := by
      rcases Nat.mod_two_eq_zero_or_one q with e | e
      · exact ⟨false, by simp only [Bool.toNat_false]; omega⟩
      · exact ⟨true, by simp only [Bool.toNat_true]; omega⟩
    obtain ⟨x, x0, x1, x2⟩ := sp s
    obtain ⟨m, hm, hs⟩ := ch_sem (isl x) x0 x1 x2 hij
    refine ⟨x, m, hm, ?_⟩
    intro t ht
    rw [e, r2 s, ws_ch s (by omega) (by omega)]
    exact hs t ht
  have stp : ∀ q < 112, codeOf q ≠ 2 * s₀.toNat + 4 * i₀ + 32 * j₀ + 256 * k₀ →
      ∃ x m, Sem (b x) (codeOf q) m := by
    intro q hq hne
    obtain ⟨s, u, hu, v, hv, w, hw, huv, hvw, e⟩ := idx_still _ hq
    obtain ⟨x, x0, x1⟩ := pres s u v w huv hvw hw (by
      intro h
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h
      exact hne e)
    obtain ⟨m, hm, hs⟩ := still_sem (isl x) huv hvw x0 x1
    refine ⟨x, m, hm, ?_⟩
    intro t ht
    rw [e, ws_still s hu hv hw]
    exact hs t ht
  have inj : ∀ q < 112, ∀ q' < 112, codeOf q = codeOf q' → q = q' := by
    intro q hq q' hq' e
    rw [← sg_inv q (by omega) 0 (by norm_num), ← sg_inv q' (by omega) 0 (by norm_num), e]
  have fin : ∀ μ, (∀ q < 112, q ≠ μ → ∃ x m, Sem (b x) (codeOf q) m) →
      Cf μ (i + j * (j - 1) / 2) (i' + j' * (j' - 1) / 2) := by
    intro μ hμ
    refine ⟨M, d, b, bd, rev, tri, anti, isl, fit, ?_⟩
    rintro q _ (⟨h, h'⟩ | ⟨_, h | h⟩)
    · exact hμ q h h'
    · exact chp i j hij hj sp q h
    · exact chp i' j' hij' hj' sp' q h
  by_cases c : ∃ μ < 112, codeOf μ = 2 * s₀.toNat + 4 * i₀ + 32 * j₀ + 256 * k₀
  · obtain ⟨μ, h1, h2⟩ := c
    exact ⟨μ, h1, fin μ fun q hq hne => stp q hq fun e => hne (inj q hq μ h1 (e.trans h2.symm))⟩
  · exact ⟨0, by norm_num, fin 0 fun q hq _ => stp q hq fun e => c ⟨q, hq, e⟩⟩

lemma idx_inj {i j i' j' : ℕ} (hj : j < 7) (hi : i < j) (hj' : j' < 7) (hi' : i' < j')
    (e : i + j * (j - 1) / 2 = i' + j' * (j' - 1) / 2) : i = i' ∧ j = j' := by
  have h1 := (idx_ch j hj i hi).2 false
  have h2 := (idx_ch j' hj' i' hi').2 false
  rw [e, h2] at h1
  omega

def all7 (p : ℕ → Bool) : Bool := p 0 && (p 1 && (p 2 && (p 3 && (p 4 && (p 5 && p 6)))))

lemma all7_spec {p : ℕ → Bool} (h : all7 p = true) (i : ℕ) (hi : i < 7) : p i = true := by
  simp only [all7, Bool.and_eq_true] at h
  obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ := h
  interval_cases i <;> assumption

/-- For all pairs of the group, the certificates exclude every missing class. -/
def covB (g : ℕ → ℕ → ℕ → ℕ → Bool) (l : List Ct) : Bool :=
  all7 fun j => all7 fun i => all7 fun j' => all7 fun i' =>
    !(Nat.blt i j && (Nat.blt i' j' && (!(Nat.beq i i' && Nat.beq j j') && g i j i' j'))) ||
      Nat.beq (unc (i + j * (j - 1) / 2) (i' + j' * (j' - 1) / 2) l) 0

lemma covB_spec {g : ℕ → ℕ → ℕ → ℕ → Bool} {l : List Ct} (h : covB g l = true) {i j i' j' : ℕ}
    (hij : i < j) (hj : j < 7) (hij' : i' < j') (hj' : j' < 7) (ne : (i, j) ≠ (i', j'))
    (hg : g i j i' j' = true) : unc (i + j * (j - 1) / 2) (i' + j' * (j' - 1) / 2) l = 0 := by
  have h := all7_spec (all7_spec (all7_spec (all7_spec h j hj) i (by omega)) j' hj') i' (by omega)
  have e : (Nat.beq i i' && Nat.beq j j') = false := by
    cases e : (Nat.beq i i' && Nat.beq j j') with
    | false => rfl
    | true =>
      rw [Bool.and_eq_true] at e
      exact absurd (Prod.ext (Nat.eq_of_beq_eq_true e.1) (Nat.eq_of_beq_eq_true e.2)) ne
  have b1 : Nat.blt i j = true := Nat.ble_eq_true_of_le hij
  have b2 : Nat.blt i' j' = true := Nat.ble_eq_true_of_le hij'
  rw [b1, b2, e, hg] at h
  exact Nat.eq_of_beq_eq_true h

noncomputable def E0 : Ct := ⟨17, 17, 57, 0x93926b6a69686765646362615f5e5b595857555451504b494846454241333231302f2d2c2b2a292726232221201f1d1c1914131211100e0d0a, 0xfbecbb30b66000fbecfb21f6400, 0x7fdcffd9c000001ffcfffbc, (.X [0x3238327f3738377f1739177f2039207f1c391c7f] 17 19 33554432 (.X [0x2b0516353733171538253613110203120b7fafb4b1b3b7b2b8828a8b8389120f010534030935372d323331380b36020a2f92012b05092d32313819912f1214127f,0x38b8252f09017f012b2d323138252f890912097f87858838037fb6b7b8820f0b7fb3b7b5b8820d0b7fb7b2b8828a8317127fb1b7b2b5b8828a8316127f0d0f2b34371e32333138360a2f0b037f,0x8f2b097f3238327f3738377f272b340c182037221e3231152539361311021a040a2fb83838037fb705037f3838017f8319127f87882b017f2b1e2d14323109017f] 1 55 128 (.S [0x2d2f2d7f2d2539312f7f2d25392f32317f9f39267f391f2c267f1d2426391fac1d24392c2e2c7f1d24392c302e7f2e1d24392cb03032307f302d3125392fb230393238327fb839017f8101b030b232b93938027f,0x2ca4ac24241d7f1d39247f9da4391f7f1d241fb939391e7f39b9251e7f1e39a5252d257f3939207fa039277f20392d277f27202539ad25392f2d7f]) (.X [0x11110a7fa7ab98a096a29497b999a993919a849b830a027f8d0d87078f0f0583038c0c18209616221e94143397179515b9398b0b19931391111a848a0a88081b38027f,0xabb4a09690b7a2adb29795b8a5b98ba9af13117f20141311270f0c182016101e2d141715253919131a041b91a7aeab8c98b0a0a2adb2b1b999a99a84af9b110a7f,0xb4b7b2b1b8198284af8c14117faeaba0b5b7adb2b1a5b991af16157f16150f2e16103514170b1b95aeabb48ca090b5b7ad94b297b1b8a5b98bb684af1515137f8fae13117f,0x840d0a7f0d8c140a7f97969937117f2b342035371e2d323331253929362f978e911717157f8d8f948b9239167f8f2b9694329731b98b99922f38037fabb4b79eb2b3b1b9b6af03027fab14117f,0x2b110c7fb316157f33153395b315137fb313117fb3110a7f8a33037f1716110a7f969738117f171613047fb4b612037f8d948b999237057fb7a505027f0f161417191b190d047f05840d027f0f8c1716137f1617191b140c7fb7b8820d0a7f,0x3939177f81899939391c7f33399c1c1c1a7f201b180c7f201b18047fb5b31b1a7f1b1a1c3533171b9aa79ca0b5adb397b91a1a187f271c202d3317391a1b981818117fb60b037f1b15117f82140b7fb8190d7fb80d037f,0x331c197f1e03017f2505017f9433177f8439137f252d39127f2517127f2f3414127f3917130c7f2039150e7f8d813489b88b2f39147f94928ab839272b340c2037221e2d32311538250e293613111a040a2fb939117f] 46 48 1024 (.S [0xb9201e7f39b9251e7f1e39a5252d257fa039277f272d207f272025ad252d2f2d7f2d25312f7f]) (.X [0xabb403b0b537b79eb3b1a5b9b638327f27012b0c09201e1415382539121311b2ae8183b08996b594b397923232317f81ab838996b73794b232b892a936939184312f7f,0x3825390b1211020aaf2f37367f3137037f272e343020351e2d3317312539362fb70d0f2e03301635143317390b19123738377f070f030b08382b7fa7aba0adb1af37327fa7ae38327f,0x3317253929361311342f7f2d32017f3132037fae121311362f7f3811020a36337f3134337f272e20222d31292fb4270f201e2d1731153825391213113436347f270f2e34201e2d33171537367f,0xb39795a58eb6139311848a39207faba039277f9e2b277f201e39111a2d277f2720161e172539111aad2d342d7fa7a0332f7f39131129227f9ea5b931297f221e17313913112f297fa0362f7f2720221e342f7f,0xa17167f0d0f2b0c372d14323115380b19120e2913111a040a39177f2d173139167f0916170b39257f27a7012bab3409372d3233173138250b29a92f391e7f8fb48c96229e3339207f,0x81b489b7adb2b3b1b88baf25251e7fb5b31a177f939122207fb5b315107f150e16107f12160f7f0f8e1b160c7f0fabb7b2b1b8918a16137f330b16147f0d2b0c103537143231b1380b191213110417167f,0x2bb01614381213110437317f3334277f291e177f9697312d7f010996b297b19291af2d257f2b3891271e7fab9e9129277fab9eb3b838a927257f371211342d7fa734257fb42527012b092d3231292fa52d257f,0xabb7b2b817157f92912f2d7f0c1614171512322b7f1611332e7f2e31191a1bb30d0c16171519131a041b3335337f3317151a1bb53537357f331a27207fb104037f1137307f1617312b7f03161433171238317f,0x8f2b047f9e38377f3114127f312f32117f943231167f8b2b027f2d37117f2538017fa538377f11372e7f2532097f9a33207f9711322d7f822b037f2bab08067f0610087f86100e7f972b297f3736342e7f2f37117f842b077f86100f7f07861b0f047fabb7b8840f0c7f0e17107f8e17167f,0x3216147f9632177f9937147f3716147f9637177f9322117f1129227f9122207f202927117f112d277f3231147f942b127f2b943231127f312f127f922b147f942b167f962b177fb938377f899225017f91331a7f922b147f942b167f1332317f9332117f30329331117f31292f117f309331117f,0x3214127f] 14 54 2147483648 (.S [0xb639387fb839137fb89339157f9539377f37b638157f959338347f34b71539387f95b938257fb825127fa512097f9334227f9322117f1129227f292f117f11362f7f3615117f343637157fb6150b7f1536370b7f2538097f9593340f7f89b992380f7f349538398b370f7f]) (.S [0xb251e7f8431137f1332317f2e9332167f9632127f9232317f312f127f922f2d7f9e97b937257f379e97b938257f2db88b25127f1e252b0b7f258b2b127f8b922b147f942b0c7f2b0f0c7f8f2b067f862b087f882b177f8c972b167f2b31167f32319337167f2b9697370f7f,0x1902140c7f3304130d7f8cb333958414137f0d14330a37137f8d94339311840a37167f96b337177f1739377f97371e7f3938377f8437167f161b14047f1938047f9911020438147f3399380d7f8d940a38167f3817167f3797b9381e7fb81e0b7f,0x91302e7f11362e7f36332e7fb633317fb133137f8c94b199939b33047f84330d7f841919167f19110c7f2e0c991b16117f2e9133167f0437197f3399370d7fb30c027f0c3304027f33020a047f16331b15047f16331b150c7f0a16047f1514047f8a33137f3315140c7f,0x9b14117f1411331b7f94b31b0c7f8c94b31b197f1b19331b998cb31b1919117f1130197f])))) (.X [0x9aaf1717167f8da7aea1859c83a39db0a0a4a29ead97b1a5a6b98ba9b69facaf16147fa7aea19c1c83189da09616a4a29eadb39717a5a6b98b19a99facaf9b1b14127f,0x361e1d1f39170d27070f2e01210503231d300920102435221e2d323331382526390b29361f2c082f978da7878f8583a398a0a29eadb2b1a5b98ba9b617167f,0x242d33262c2f1f17147f272e01302024352d32313826362c2f100817107f8da7878fae81a1859c83a3989db089a090a2ad94b2b1b8a68b9992a99fac9a88af9b39177f,0x121a1b9c1c391c7f8319127f8820107f8b19147f8820177f272d999b201c7f1c2039207f9d8f1c177f878f201f167f85838b1b147f878f24251d167f25201e1f17127f8d8785838b1c167f2e1d24261f2c0810087f272e2017147f,0x1035222d32333138260b8b1292361f2c2f191b197f27010318300910352d323138260b1912361f2c94141c1b7f391c0f7f391c0d070f0105031809161432380b199c1c167f,0x143231382639361f2c2f120b7f272e011c0318300920b5352d32b333313826390bb6361f2c2f19127f9492190d0503103514330b12361399272e0121038330091b197f,0x51c3016243532333138361c140d7f0d051c183035323331383619147f2e1c30202432313826391f2c0b037f272e213020222d31261f2c2f1c167f272e011c033020242d120b7f,0x20390d057f272e202d392f140d7f2e2d2f19147f2f26272117167fb1b6b2b80f0b7fb1b0b2b807037f928b8f94261c7f8981838b8f941f1c7f85272e85202d39932f1b147f0f30162435323331360d057f,0x302c167f968d2c147f2c19147fa09f07057fb5b318127f858d1f1c7f1f3916077f878f201c7f262c1b187f160f05017f1c261f0d057f261f140d7f853838037f8189140b7f261f2c1b147f852c1c147f2d262717127fb6b5931b197fb6b88916127f852e0d7f,0x9631307f32312f2d167f962d147fa60f0d7f30350f7f2d2c167f9622217f922c177f922c1c7f24160f7f261c0d7fa7b50f0d7f271c0f7f852c0d7f302e2c17167f2e2c167f] 46 48 1024 (.X [0x2f1b2d277f271c181d2024221e25263919291f1bad0d0f341d16102435221e1433250b1229362d2f2d7f0d270fae1c231d201610241ead2d142526391fac2c1b312f7f,0xf01051c03180910380b19081ba00f2e01341c18300916103532333126b9390b191229362c1b202f27207f2e341c181d3009201635323331391912361f2c2d277f,0xf16077f070f102208201f7f2620187f070f222d32312f39167f07870f8fae81a185b49c83a31db0899610b5a2b2b3b1b826a68b9992a9b61f9fac08af9b39207fada939277f07a020077f,0xb2b3b1b88bb6ac88af261f7f27072e0105340330352d323331382629362c082f391f7f0109163212251e7f1d09161e1712a532252d257f9c9da4a5a6b99f312d7f2e1d24262c0f077f,0xa6b9999f9b2f2c7f2e0121283403300935323331380b362fac8d878fa1a885b483989d9690a4b594b397b88b92b6882c2c267f8d878fae81a185b483b090b5ad261f7f,0xb88b99ac31307f23183231361a2fb08d878f81a1a88583988994b2b88b99929aaf9b30302e7fae9c9d969097a6b9302c7f8f9d2d31292f271f7f8d8fa1a8349c9d9690942f2c7f,0x9b3535337f0d010518300935323819123613b39cb933332c7fa43229362f2d267f878fa1a89c9d9690a43297a6b9369fac312e7fae9c32a6b99f312c7f8d878fae81859c899031307f,0x312d247fa19d2f1f7f9f2f2d7f859d899690a4b297b8a6b99992882e2c7f3633217f8d8f81859c988990b3b89992939a9b36357f183236131ab58d8f81859c9889b2b8b99992939a35337f,0x3611181a187f18303236119a1a1c1a7f812318981d891035323138b88b999229361a9a2f9b391c7f322e287f2d2c2f160f7f999b2d207faeac36307f9d2b277f23201d7f2723222d201c7f1c1d39227f271c390f7f,0x221e2d1731252639292c2fb2aeb009ac3238327f32313638017f272e011c3009222d32312639192f1bb83838027f380a027f3802110a7f38020a911118117f9336187f353613119830321a187f,0x941797a6b90b8b199992af9b38327f9835327f8daa878f81a8859c8318989d8996909497b8a6b98b9992ac9b32307f012b9c9d092225b92932272a28231d301035b232317f,0xb8b1912362f1b38017f262c38037f2e1d24262c880808077fa4b1a6ac8807057f8707a4a6ac880805037f2e03303138057f0d8da707870f8f0181851c83098916961090a29ead1438327f,0xae1e9eadb839ac12097fa7adb2b1a6acaf0b017f0d0f1610351e14170b123689a79c96a29ead9497b1b99992b69faf9b0909017f270f8f1c09161090221e2d14173938017f,0xb99f29267fa8292f267fb9342c7f8785832c087f2e1d2d262c2f90adb2b1a6b6af10100f7fa790adb2b1a6b6acaf0f0d7f0f10390b017fa78f90adb2b1a6acaf0d0b7f8d8f8190ad0b097f2d312f380b7f,0x3132287f0da81419322f7f9c362c7f313629217fb8b6392c7f2e08057fb92f2d7f99292f9b221c7fa636317f9cb9322c7f9c29277f2d262c2f100d7f362e217fb816097f87858326087f1d091639227f9c9d8996b9999b221f7fa122291f7fa19c29267f,0xa607057fa605037f2f2d1c7f260d057f83260b7fa6382c7f1e22097f8f8b2c107f992f227f871d087f9b22207f9b2f227f12382d7f872d2f260f7f8f8b26107fb51c187f0f161938317fb0b116097f969732097f2c35187f8724087f942f097f2b2a1d7f2b322a7f2b32312a7fb12a287f,0x2d2f107f2f31107f2d2f0f7f0f90312f7f90312f0f7f2f160f7f8f2d2f0d7f8d962d2f147f32312c077f872e302c057f2e2c107f87902c0f7f8f852c0d7fac05037f8d832c0b7f2e302c177f8f2e972c167f8d962c147f948b2c127f9b2f2d7f9922207f3132107f3126077f,0xad100f7fad0f0d7f8d2d0b7f2d160f7f8d962d147f948b2d127f9b33197f1732317f2d1e097f1c39387f992f2d7f999b2d1c7f2d9b2f1c7f2f311c7f31321c7f2d2f167f972f31167f] 14 53 7516192768 (.S [0x302c197fb0ae19057f2e302c057f2c0d057f8d98992c147f2e983094992c1b7f1b352c7fb839277f81b827097f272d017fb51b097fb035b21c097f811cb0b2b839097f27392d097f1b36357f359b361c7f0901362d7f8189270f7f27819c899b360f7f,0x99391b7f99382c7fae2e2c39197f9b38267faea6b9ac38307fb826301b7f26991b9b39307fb026992c39387fa638317f2639317f3932317fb0b2b839017f8139277fa6311f7f1f39317f3932317fb2391c7f32301c7f9c301b7f9b302e7fb01c187f302c187f9b2e197f2e2c197f,0x39382e7fb839197fb838391b7f]) (.X [0xb21e1d7f303231167f96972e1d7f2e2396972f311d7f32312a1d7f1d2b2a7fb21e1d7f2a2e2b32311d7f2e3031177fb21d077f2e303231167f9d2e247f9d969731257f2e9da531247f9da43231077f87969097310f7f9c969031b99b360f7f,0xb839277f81b827097f992f227fa219097f22b2b81c097f1c39307f811cb022b839097f27392d097f27392d017f9d2d2f167f8189270f7f272d0f7f8f81892d107f962f2e7f2d2f107f2f31107f96902e177f2e9031177f9731307f9730167f3032167f321e167f3031177f,0x2f311c7f2331321c7f32381c7fa636307f23211c7f2331217f3136232f217f2e2139197f2d2939367faf231d7f21b41d10ad19b6362c392f7fa319a9af39317f1cb11b39307f2638307f262c38197f1cb026992c39387fb0b839017f8139277f1c39387f,0x361c1b7f9b36207fa0361c7f202d1c1b7f2d362f1c7f2f221c1b7f202d36291c7f2229311c7f] 17 26 134217728 (.S [0x2621197f26a6199936217f36b630217f1936302f217fa1b0992f2e7f992e227f22262e197fa222a699af2f2e1b7fb619057f9936137f2e85a693af361b7faeb61b127f]) (.S [0x30231c7f1c3039237f3931237fb9312c7f2eb1382c197f1b33307fb0332c7f2c36337f992e107f19b62c107f2c2f107f2f1d107f2f221d7fa21d167f222d167f2f34227f901d1c7f16362d7f102c36197f222f39347fb439367f10361c7f9cad33b999ac2c361b7fb3b61b127f,0x39382e7faeb839197fb83899391b7f9b39307f301c1b7f]))) (.S [0x189a1a1c1a7f1a9a391c7f39201c7f1ca01c392027207f1c20392d277f271c2039ad2d342d7f2db42d3436347f3637347f3436b73738377f183711020ab8b791828a3838327f3811020ab2b83232317fb232b8312f7f,0x1a981818117f18919811110a7f98910a027f18110a38027f])))⟩
noncomputable def E1 : Ct := ⟨6, 6, 58, 0x7d7c585756555453524f4e4b4a494847464544434241403f3d3c3b3a2221201f1e1d1c1b1a19181716131211100f0e0d0c0b0a09080705040302, 0x1fccfffbc000007ffcfffbc, 0xfbecdb21b64000fbecfb31f6600, (.X [0x139017f203a207f0239027f2d392d7f1c3a1c7f1f3a1f7f] 5 9 8388608 (.X [0x10252437220c1982142113160839120b2d262b2829072a202f2c2524220c17191a0206027f313833390b0181852d262b2829362e2a032f2c25243702820c0a067f,0x8591ada6b5aba88e8da9b68487aa838fa0baac90a5a4b7a28c8a899939027fafb90231381421083433390b112d26352b280e293604072a030f203a2f2c8206027f,0xf203a101b18220c170a09191a812b2c012d39017f080b070c06017fb1b8b3b6a0bab70404037fb1a1b4b3aba8b684a0baa4b7a20303027fb1b894a1939688b4b3928b8139027f,0xb6b28fa0baac909ba4b782a29a0909057fb1b8a3968b91b0ada6ab8e8db68fa0baac909ba4b782a2970a8a89999a05017f86011406131608120b05110e0d078139017f,0xa386a18591b0b2a0baa48c9981850b0a7fb1a38b8191b0b28fa0ba90a48c990a097f0a09230b300e0d320f1b18020c170a191a89b1b8a3b391b0ada6aba88e8d09057f,0x302b280e36320f203a10248d9692810d0d097fa8a6b7aab806027fb8b4ada6b5aaacb707017fb8b4b3b9adaba8b6acb717190a057fb1b81413b3ada6aba8b6aaa4b706017fb10b0a7f,0xa8b6b70a027fb8b60fb70c0a017fb1b3b9ada0ba0c0b7fb4b3b9adaba8ac0b0a7fb3aba8b60a097fb1b8b3adb6a0bab70f0e7fb1a1b4b38191aba8b68fa0baaca40e0d7f8e0d3133118d370d7f,0x8b38017f20ad3a0d067f882d38067f181709017f191709057f888739067f11100b067f0403392d7f2124200e077fb6b7b816057f20313a0f087fb8b6b70c0b7fabb7af0d027f908e8d8b37017fb8b6b70b0a7f8f91908e38017fb3ab0a027f,0x282b067f862b0a7f882d0c7f240d067f0631247fb1b306027f31332b36067f8636027f98380b7f943437077fb714067fae0d067f2e2f067fad08017f3a3a0f7fad04037f2c370b077f8899380c7f868d360a7f989737017f978d36017f8c38017f] 25 26 4096 (.S [0x8239137fb9398213057f059305021317137f858217097f1302091a177f9339127f939239017f818539127f01059239011216127f39120196161a167f13160217099a16091a1b1a7f]) (.X [0x383433392d26352b282936042e032f2c252437a01020113a207f313821163339120105112d26352b2836202c102524372209ba3a3a1c7fba1c1b7fa39c1cb0b2ba3a1b1a7f,0xaa83af9098a5a28a992b2b287f9486a1b99e8b91ada6abb6ae8783af9098a5b7a28a9928247fb89486a1b4b3b99e8191adaba8a9b6ae8783afac90b7a22031a024207f,0x8c0c8909392d7fa1ada9a5392c7fb1b8b3b98185adb5b6aaa090a4a2892c2b7f9ea6a236287f38213901052d2635292e2a2f2c25372209ab9486a1a78b91a68e8da9ae872b287f,0x2437220c1939387fb1b838a38606a18808b4b3a78b0b810185059111b030a6b5aba88e0e8d0da9b636b232048707aa038f0fa0ba3aafac9010a5a4b737a2392d7f,0xb3a6abb6aaa207067f262a222d067f888783ba06017f941406131608128b8591268e8d072a0320ba3a9024228939017f3121160834331130262b293632042a0f203a2c2539387f,0xa9a098a5a4a299372b7fa0a437382b7fb3b6b708077f8322067fa135aba907a0a5a499382c7f0739217faf3a397f88848783382d7f2b28ba2439067f8513017f3123161e11300d203a10921212017f2c39077f8708067f,0x9e31207f8514137fb1b894a3b3b0b6b2a0b719187fb1a3b3b0b6b2a0b79918177fb1a3b3b0b6b2a0989917167f23303218171996b1a3b39e91b08db2a0ba901616127f94a1a7a6a8372b7f,0x3a102422b606160834270b3026350e0d320407030f220c0a193637367f311608330b113026350e36320407030f3a10220c1938377f918da0902f2e7f0d2f10aea02e2e2b7f,0x140b321b1930237f1423161e1b2419b014161e0b0d1b37193032307f23161e0b300d1b19b2373236327f0634a7390b36287fa836313433271e11302635280e0d320f20b637367f,0x252419b138160834391e9e0b010511350e0d040f20a03a2c100c0a09193133317fb1a437337f3138061627391e0b01110e0d040f203a2c1024a4370c091936337f3332237f,0x88b38b018591a6b5aba88e8db6848fafac90a5a4b7a28c8a893a207f389616083433390b010511350e0d36040fba3a10370c0a0999193123161e26202cb131207f,0x616b92b363aaf0a09100d7f060b0e0d07032f0a903806163901052b0d2f2c24220a091011107f062116390b8b010526352b280e8e0d2f2c1024220a093a117fb8a13a207f,0x24370e0b7f3936277fb9acb70e097f333637840408047fb8333604370c087f3108333604370f0c7f3108333604370c3a0f7f312134b98b2b28362c2437110e7fabb60d097f390b112b07032c3709100e7f,0x2c2a017fa1a535297f2a39077f390107382a7f35aa38297f38393537297f34a937287f0336347f888f8c36047f862b3a0d7f38a30634390133247f383901a63736247fa034337f330b010e3631247f3121342b283607032c0e0b7f,0xb708047f8b8e8736037f91ba38367f38390137a236207f262d057fb0160d7f1e31307f28243a0b7f26222d017f818505092d2c7f2134352b36378321342b370307037fb821342b3603ac2c370b077fa1a0a5a434287f2b2a017f,0x8737037fb9b73a367fa333317fac0e077f94231b7f3630167f8c33047fa339247fa8a0392b7f3734217fa134207f301e167f06b93a247f26390e7f3901050735267f2638377fb8b526257f3839353734257fa534247f2b3a0e7f2410067f39018e2b247f352a077fabb70b037f,0xab0a067f2b28067f9633317f2824067f2b280b7fb719087f379936087f3888360c7f8c360f7fb319087f3188330c7f0c0836337f8836077f878c360b7f8b8f360e7f9933317fb607067f868b360a7f8e8a360d7f9135337fb8813a397f10392f7f8833047f948837077f202b017fb70e037f,0x8b2b0e7f8b2b0a7f8e8a2b0d7f2420017f102f2b7f35110e7f] 24 54 404226048 (.X [0x85200c8931017f898531267f858926017f110e073a39267f39010511070938267fa638257f383937257fa636247fa636a537247f2438377f2439387f31b924017f318520248933017f313316017f313336167f9633197f963336197f333637197f,0xb38377f8933057f333631057f07031039227f858922017f3901050703100938227fa238217f380e0337217f38390105070335227fb522217f38350334217fa236207fa13637207fa236207fa13634207f343738207f2039387fa039017f8b380c7f8c38017f,0x35360e7fb60e0d7f8d36097f89360a7f0a37367f370b0a7f] 37 53 61440 (.S [0x91ba2239107f9091392b7f9139367f90912c2b7f91902c0b7f912c902b0b7f2b370b7fb70b037f8337217f83210e7f2c0e0b7f0b392c7f2122037f2207037f0726227fb981853a097f89853a367f212c350e7f8b2c390e7f213935260e7fb9850e07a28936267f,0x3a39057fba39317fba31017f0139317fb981853a337f31b3813a397fb1b33339097fb1ba8939117f392c117f2c31117fac31107fb9ac11097f0936117f362c22097fa22c057f31b13a10017f858922107fb10139107f]) (.S [0x8539317f0939337fb933117f31b33a11057f1139057f9139317f113a337f853a377fb3b9b73a317f9131017f31b1b3113a017f01058537317f373a317f3181b7093a397f3a38377fb8b93a267f3a39017fb93a257fa53a317fa531267f3926117fb73a267f31113a3736267f,0x3933097f333a397fba3a8939057f])) (.S [0x3933277fa7b933237f33b329237f2939237fa3a739147f9414a739287f9439057f230519147f1908057fa8a939247fa385a4390b7f2324300b7f3924370b7f0ba437307f14088bb037197f]))) (.X [0x1c0b301f2b280e32070f203a101b240c1d8da19e8b81aba8a987a0baac90a5a48c9d0d0d0a7fa188a79eb09fa88e0d8da9b2878fa0ba909ba5a49d171a9a0a067f,0x1e1c3a1d1b0d027f1c301f203a1b240d067fa3868b81b09fb2a0ba9ba5a4828a9a0f0e7fa3869c81b09fb2ae8fa0baa5a4829a0e0d7f32272430201f3a1b0e0d23271e8d0d0a7f,0xba3a11107f170a077f888c24117f88848c20117f8b879124107f8b87839120107f11203a249010100d7f301f0f0c7f88871a0a7f23301f0f087f3a1f1c0e037f88848c3a3a0f7f303a1f1c0e077f32303a1f1c0e0b7f201f0d027f,0x8a28277f1f3a1f7f1c3a1c7f203a207f1423131627391e121c2d261f2b28292e2a202f2c1b182524151d17191aba3a3a117f9708067f] 25 26 4096 (.X [0x391c2d1f2b322e07872a202f2c02221a177facaeadaf971a140613160839122d2b2e072f2c1802170a9a14a1211639122d262b288d292a202c182524221a1b1a7f,0x322e202c241a13067f82211c1f203a1b18241917067fb286871306080b303207020c93232127391c0b302d1f2b322e202f2c1b24020c191317137f068621130888271a177f,0x1f2b322c1216127f13273912012d2b322a2c02961f161a167fa1a09f0d0a7fa1a09f0a067f1f1b821a067fadaf86961c1a7f8b87828c8a1b0d7f21271f2829203a24181a0a7f2139302d1f2b13067f,0x211a187f8d8a24207f23271f0d7facad18167facad14127f1c1f1b1a027f888b8487838c8a39027f232739302d1f2b2829322e202f2c25248214021613027fb21208013032922327391c01302d16127f,0xaf0d0a7f278b288e8d298f2f8cba390a7f9c9b8a391a7f14231327121c2d1f2b28292e2a203a2f2c1b182524171ab93939027f9b07067f1b0d067f8e8d8f3939017f39810112017f02920216127f9708077f,0x8d25217f8d280a7f28200d7f8a32027f0d392e7f8d2e027f1817027fb914137f8214067f1c1f203a241918077f148718067f868782180a7f1c1f203a241b0b7f8b188c1b0a7f1b1a0a7f2d392d7f2b2c390d7fafb918177fa9a70d0a7f] 14 27 4 (.X [0x1f300f0e7fb2b01a0f7fb0b2848c1b0f7f88b0301fb23284201b25248c1a1c0f7f] 31 35 16 (.X [0x9a3a207f26241f7f9fba25207f9b98a2979a2121207f14211308391c0b2d260e29042e072a033a2f2c1b182515220c17191aa006080b30269f0e320407030f25020c0a2024207f,0x839120b302d262b280e0d2932072a030f2c2524020c0a1f3a1f7f94a3869388a7b99c8bb0ada69faba88ea9b284ae87aa838fafac9b98a482958c978a993a207f,0xb99ca68d8faf9b9882979a25247f86b99ca68dae8fbaaf9b98a5828c978a9a241f7f86b98b8e8d2524828a3a0f7f232739302d262b2829322e2a032f2c2524029f063a1f7f,0xa9b2aeaabaafac9b829a231f7f148613939639b9922d2f1b188217971a3a1c7f0c3a397f979a26257f8b1f0c7f25240f7f301f3aa4241c0c7f868e8783828c191c0b7f1c3a0b7f060d320f020c0a3a247f,0x82979a2c2b7f06131639122d2e2f2c02171aaba3b0b22b2b277f122d2b28292a2c24a79388b9929cadab8daebaafac9ba482979a2727237f9388a7b9929cadaba88d231f7f,0x2226227f22171a2a267f231639302622171a2d2a7f232730261f322a22ad94a386939688b99cb0b28487839b9882979a2d2d2c7f94a3869396b992b0ad8db28783af9b982c2b7f,0x2c0215b09cba9b9a30301f7f281f1a7f13392d292e2fac2c2515171c1b7f96979a2a227fa432277fa3b0b29a2a297fa3b9b08db2aa9b829a29287fa3b9b0a9b2aeaaaf829a28277f16171aa2221a7f,0x9b1b9818820297171a392d7f2d26221a7f979a22217fa632247f16122624b294869688b9929c8bada6ae87baafac9b988297999a32301406130839122d322e072a032fb032307f,0x1cb01fb2833a1b181a14027f8bab8eaea48c06027f1406121c0b1f2b0e0d292e3a2f2c1b1825240c1a1339027f9414a3860693138808a79c1cb28404ae87078303af392d7f,0x2bab28a80e3220a03a24a42e2f2e7fa51c0f7f1c3a1b15047fb08415037f868315077f231f3a19087f881519077f8687190b7f881c077f2308271f2b280e32042e203a2c2524392f7f1c1f1b181514037fb013027f,0x1b25021a2c297f0dba1b18a502171a2f2c7f23211f0d29323a2f252e2c7fa3129c9f8d2c9b9a2b277f2306271c1f280d20ba1b24171a2e2b7f212b2829202c2524ae23271c1f2f2e7f,0x29211b7f9c9b2c277f9726227f29231b7fb0b212027f9f2c277fad1c1a7f2a39177f9c2c257f29281f7fa39c9f2d2b7f292c25211a7f0d1a2b287f9f8d9a28237fa39fa028247f069c282b247f1b181aa12125217f210d021a29257f23211f0d2c297f,0x261a177f9a26257f2a25291a7f2d292c1a7f9a2c2b7f251b187f1b29257f1b2c297f9825217f9c2d1f7f9cba2f1f7f250d027f25240d7f0d28247f9c9b2c1f7f8d240a7fa40a067f252c211b7f98251a7f9a25247f291f1b7f2924281a7f9b9a2b1f7f9692322c7f9b2b207f2b28201a7f,0xb017137f3032167fb016127f96309a32127f1227237fb9393a1f7f9f0a067f861f027f97261a7f26972a1a7f2a972d1a7f] 5 25 33554432 (.S [0x739037f3914037f301f3a0e067f0b301f320c1b177f931c0b301f0e32b23a0c971b067f8b39077f39301f3214077fb91814067f831f147f0630320703941f1418147f141c1f323a1a187f941c1f0eb23a1b981a067f,0x320c0a1f177f0b3032150c1f197f8bb298958c978a991f067f888b301f32b2988a3a067f301f32b23a0c1c067f1f323a1c187f301b137f9c9fba18067f8c130b7f93190b067f88b09fb20b077f8b9f07037f0b1f39037f,0x9a32177f30b2170b7f32b2180b7f181f0b7f9930137f183a327f8b32087f0b0a087f3219087f88b019077f3015077f8715300795301519157fb099130c7f1330170c7f93b00c067f30321b0b7f8b1b0a7f081b3a0a7fb2180a7fb030b23218170a7f0b301f177f,0xb02a167f16963a307fb03a0b7f968b30197f302a32167f96321a7fb22a237f3226237f96a632177f]) (.X [0x2f1c047f841c037f1c1b037f8483251a1b027f1c1b18037f83251a18027f1b181c027f023a1c7f823a1f7f92979a27137f2327821f137f939727087f93929723087f239327971f087f122f3a087f23271f3a2f1c087f881c077f1c1b077f9b07067f1b1a067f,0x9a2c2b7f9a2b1b7f2b982c1b7f2c1c1b7f2c2d1c7f9c2d1f7f9f2d177f2d982c177f972c2b7f9c9f2d237fad2b23177f172a277f972a1a7f9a2a297f2729281a7f272b2897231a7f9a23127f1227237f392f3a047f843a1c7f] 46 57 28672 (.S [0x182c1b7f9b982c027f982c1a7f9a2c257f9a25027f2c252e027f822e0e7f9b9a18147f1b181a941414067f2e2c18252f027f1439067f86390d7f392f0d7f8d0d2c9882022f1b7f94390e7f392e9b98022f0e7f2f1c0e7faf1c087f081c0e3a2f7f]) (.S [0x3a39177fb9973a277fa7b93a237fa727391a7fa3391b7fba9b979a39137f9b23137f391f137f23a3a71f1b3a137f93a71f1b1a3a397f9b39047f392f047f93b9043a2f7f]))) (.S [0x2bae2bab2e2f2e7f2b2e392f7faeaf392d7fb92d2c7fb9ad2c2b7f392d2e2f2cabb939aeaf2b2b287fb9abaeaf28247fb9aba8aeaf24207f])) (.S [0x2bae2bab2e2f2e7f2b2e392f7faeaf392d7fb92d2c7fb9ad2c2b7f392d2e2f2cabb939aeaf2b2b287fb9abaeaf28247fb9aba8aeaf24207f392b282e2f24a0203a207fba201c7fba1c0f7f])) (.S [0x392b282e24a03139203a207fba39117f0293021317137f13021a177f1302171d1a7f1302171a9d1302171a1d1e1d7f1d3a1e7fb1b99e91a09d3a1c7f399cb1a0ba1c1c1b7fb11e9c1ca020ba3a1d1b1a7f,0x3939027f39820213027fb92d2c7fb9ad2c2b7f39392f7faf392e7f392fae2e2e2b7f392d2e2cabb9ae2b2b287fb9abae28247fb9aba8ae24207fb938377fb8b937367f383937b6b93636337fb9b633317f333936b1312031a031207f,0xad39382db939387f])))⟩
noncomputable def E2 : Ct := ⟨1, 1, 85, 0x7372686766656462605f5e5d5c5554535251504f4e4d464544434241403f3e3d3c3b393831302f2e2d2c2b2a292827262524232221201f1e1d1c1b1a1918171615141311100f0e0d0c0b0a09080706050403020100, 0x1f5f03fe07ffb03fffffffbffff, 0xf7ff3fc41f9908fffffffddfff38, (.X [0x4854487f3b543b7f3355337f3255327f1955197f0254027f0154017f] 6 7 256 (.S [0x54810107017f8154027f5482540207027f5402018754010708077f]) (.X [0xb7b3b2aaa7a69d9c99988f8e8b8a8685838209087fd54ec9c1c0bcb8b7b3b2aaa7a6a59d9c9b999897959291908f0f8e0e8d0d0c8b0b8a0a89098685848208077f,0xc2c1c0bfbebdbcbbbab9b8b7b3b298858483820b0a7fd5cdcbcac9c7c3c2c1c0bebdbcbab9b8b7b3b2a79d998f8b868483820a097fd5cdcac9c2c1c0bdbcb9b809087f,0xe0a047f8655550b7f83848533327f8384851d197f3255190a057f0f0e0d09037f3255191809047fce8f8e8d15087f0f0e0d0c08027fcfcad0cdc9190b7f325519181708037fd5d0cfcecdcccbcac9c8c4c30b0a7f,0x994e4d7f8633327f831b177f86320b7f980f0a7f950c077f850f0b7f4c4b49197f83841c187f840f0a7f] 10 24 4 (.X [0xf4c3f7f0f4b3e7f0f4a3d7f0f493c7f861d197f8a8887320b7fc8cccecbcfcad0c90f0b7f54504f4e4c4b4a494844434241403f3e3d3c3b3a39383733321d86190b7f] 6 20 4 (.X [0x8a8854077f544e4c4a49c848c747c646c54544434241403f3e3d3c3b3a39383736353433820715077f] 1 6 2097152 (.X [0x33272625241c1b1a19181716060504038254493e3d3c3b3a393837363534332d2c2b2a292827262524232221201f1e1c1b1a191817160b0a0908810207027f,0xb6b5b4b3adacaaa6a5a4a3a2a1a09f9e9c9b9a99989796958f8e8d8c8b8a86858154027fd4025554494847464544434241403e3d3c3b3a3938373635348207027f,0x3a3938370154017fc8c6c5c4c3c2c1c0bb0606057fc6c5c3c2c1c0bbba8605047fc6c5c2c1c0bbba868504037fc5c1c0bbba8685840303027fd5c9c8c4c3c2c1c0bbbab9b8b754027f,0xa144017fd5c4c3c2c1c0bbbab9b8b7b3a6a5a49c9b9a99199818971796161507017f8701554933232221201f1e1c1b1a19181716150f0e0d0c0b0a09080702813b54017f,0x9641087f99440b7f9540077f9843077f8a3a017fc217077f9944077fc116077fc015017f3b543b7f8b8a3b017f8c8841017fc4d40b077fd48149077fc3c4d40a077f9e8d898c8842017f9f8ea19e8d8943017f490b0a090802017fa08fa29f8ea344017f,0x98430a7f9742097f] 0 83 8 (.S [0x15b35554380b3337337f55330bb7550b3738377f5537330b39387f553837330b3a397f55393837330b3b3a7f553a393837330b543b7fd5bb3bba3ab939b838b737b333999897969554017f,0x5402019554011516157f54150117167f5416150118177f541716150119187f54181716150155197fd481550b7f541918171615d5d499989796958b0b5555337f543355543819181716b338337f,0x8254157f8215017f]) (.S [0x19181716951515017f3b3a39383736353433262524232221201f1e1c1b1a54077fd555c9a323a222a121a0209f1f9e1e9c1c9b1b9a1a9919158f8e8d8c8b8a8754017f,0x434241403b3a3837363534332b292826252421120f0e0d0c01d55555197fd5c3c2c1c0b319187fd5c2c1c0b39918177fd5c1c0b3999817167fd5c0b3999816157f961555339517157f,0x2d2c2b2a2928201f1e01b7ccc8bfbcb4a09f9e8f8e8d8c87823737337f5448464544434241403f3c3b3a3938370605040302b3120e0d0c3355337f33555444d5550f7f,0x8785823b3b3a7fd4c4c2c1c0bbb4b3aba9a887823a397fd4c4c3c1c0bbbab3a8878239387fd4c4c3c2c0bbbab9b38c8738377f3837544c48444342413f3c3b3a393834b737027f,0xa98a8685443b7fd548c444c343c242c141c040bfb9b8b7b6b5b4b30a07060502543b7f552d2c2b2a29280f0a0605bbd454c3c2c1c0b5b4b3adacabaaa9a88f8a3b3a7f,0x605044243427f554942414039383734332c2b2a292221201f190f0e0b0a060544437f5549434241403a3938373534332d2c2a232220190f0b0654447fb6adacabaa443b7f,0xd0c0b0a0908c049484645190b0a090806050403024041407f55403733190d0c0b0a0908060504034142417f554941403837332a2928201f1e190f0e0d0b0a0943427f,0x8303820255337fd55554484645444241a0209f1f9e1e1d19120f0e0d0c0a090806050403024055514937332d2c2b2a292827262524201f1e1d19120f0ec040337f,0x4846458633060b067fd0cfceccc9c848414006550b7fd4d0cfceccc9c8c1bfbbbab8b7b6b5b492128f0f8e0e8d0d8c0c8b0b8a0a89098808870786068505840455337f,0x7830302010e0d7f544f4e4c483f3837342d270d0c090807040302010f0e7f54504f4e4c483f3b3a38373635342b2928262524210e0d0c0a0908070504030201550f7f,0xccc848bf3f372625241c1b1a0f0e0c077f870c4e4c483f08070403028c544c48423f383726251c1b12111087070402010c0d0c7f544e4c483f3837261c0c88080e0d7f,0x331c0e097f1c820e087f368f3b077f251b0d077f023b367f2d2c2b2a292827262524201f1e0140377fce41331c1b1211100d087f484183331c1b1a0e0d0308037f1211100e0d04030c087f55d4ce0c077f,0xa3443a7fb4acaba2a143397fb7aaa9a8a09f9e42387f4945a09f9e41337fb3a09f9e41377fc8b4823e3d7fc8c7be823d3c7f4847463e3d02bc3c3c377f423c38337f1d33067f85330f7f3f8f540c7fd0331d0f0a7fcf0e097f,0x881b077f261c0e077f851d0f7f84330e7f84831c0e7f8f44427f8f8e42407fb5483e7fb4473d7fad423a7f540755377fb346427fb342377f343a2d7fa8423b7f8d4e0c7f8224077f881a077fc8331c1b0d037f331a0e0c027fd455407fb6483b7fab433b7fb5543a7fb7b5b3ad443a7f,0xb30c07020154377fb348447fb344377f3454077f8226077f8a1c097f891c087f881c077f851c047f841c037f023d347fa344437fa3a143227fa243427fa2a19f9e42207fa042417f8d480c7f0c3f377fb454397f3554077fb548447fb447437f8e500f7f8f43407f8225077f89841b087f,0x821a037f031b1a7f831b047f041c1b7f841c057f051d1c7f480246417fc146337f4846023c337fc249407fc049457f4c4846c03c45337f8b33197f851d067fc8c6c51d9933067f8633057f8533047f418433037f424138888382330c7f8f0c0254337f8c41377f,0x1e1a077f871a087f081b1a7f881b097f091c1b7f891c0a7f0a1d1c7f8a1d0b7f120f55497fd5d1c28f49407fc9400b7fccc941401d330b7f8b330a7f8a33097f418933087f343e027f3e0247347fb447357f3548477fb548367fc836027f3634232221201f1e1a027f,0x82411f7f82411e7f2a2928201f1e42027fcc201f1e8242077fca4234077f8742227f8742217f8242227f8242217f342c2b222143027f3422218243077f8743357f878243237f2d2344027f35238244077f8744367f363534232221201f1a077f,0x352d440f7f8f433b7f8f44367f81370f7f3b3a363501540f7f8237337f9041087f8841037f8341027fc14112087fc14111087f4a510f7fca51497fb74c427fd149427fc249337fcc410b7fccca8812077f0720127fcc8811077f12111f077fcc10077f1211101e077f8241207f,0x8c0248337fb348417f33c148414c417fc14c127fc14c117fc14c107f4137334c487fc8c1b7b391904c0c7f4c484e0c7fc88c4e0d7f4e484f0d7f8d4f0e7f0e504f7f8e500f7f8f50497f8f49127f4c494a127f924a0f7f8f4a347f342c2b430f7f8f43357f0f443a7f,0x2221c2b44242027f82420c7f340c33027fadacaa0e027fadacaa8e27027fadaba926027fada825027f26250fa42424027f34332d2c2b2a2928272625240e37027f8237077f820c017f42388e8701370c7f0c48377fb748337f,0x8e42337fb342387f423a34ada2a18f8e2d2d2c7fad8f8e2c2a7f42342d0fabad8f2b2b297fad8f29287fadac8f8e2a277fadab8f29267f290fa8ad8f2828257fad8f26257fa68f25247fb3380c7f3834332d2bc2422b7f,0x22340e7fb48e22217f34220e2d217fa12d2b7f222d0e7fb4aba2a18e2d0f7f0f3a2d7f3aad2d2b22218e340f7f2d2b22210f0e42347fb48f42337f])) (.X [0xe0d06048c0c0c077f0b0a07017fc8c7c6c515027f33321d55191c181b171a160755403733321d1c1b1a19181716040387d5c5c0b7b39d9c9b9a158f8e8c8483810707027f,0x1d1c1b1a1918171615d5928c55550f7fd555c0bfbebdbcb7b30f0e7fd5c0bebdbcb7b3b09d8f0e0d7fd5c0bdbcb7b3b0af9d8f0d0c7f8d0c55403c383733302f2e1d0f8c0e0c7f,0xcc0e077f3355337f3255327f1955543f3e3d3c3b373332d555197f] 1 20 4194304 (.S [0x159a151a1b1a7f1a151c1b7f1b1a151d1c7f1c1b1a15551d7f9d9c9b9a55197fd519187fd59918177fd5999817167fd599989716157f551d1c1b1a1918171695d5559d1d9c1c9b1b9a1a1515027f]) (.X [0x3f3c48017f164802017f19181715017f8685848354027f555448474645403f3e3d3c3b3a39383736353433321d1c1b1a191817168115027f] 1 83 16777216 (.S [0x1550f7f9d9c9b9a8f0f8155197f0f0199d51919187fd59918177fd5999817167fd599989716157f8155077f551d1c1b1a1918171695071515017f551d1c1b1a19150f078119150154017f99958154027f,0x71a017f8115019587151a157f15079a1507011a1b1a7f1a1507011c1b7f1b1a1507011d1c7f1c1b1a150701551d7f811d0f7f1d8781550f7f]) (.X [0xc6c5bf3fbe3ebd3dbc3cbb3bba3ab939b838b73736b535b434b333b232b1afae9d99989796959414931392128f0f8c0c8b0b8a0a880887868584838154027f,0x754377f4854487f3b543b7f01543f7fc8c70a027f0701543c7fb3b2bf07027fd5c8c754027f] 50 84 2 (.S [0x373c3d3c7f3c373e3d7f3d3c373f3e7f3e3d3c37543f7fbfbebdbc543b7fd43b3a7fd4bb3a397fd4bbba39387fd4bbbab938377f543f3e3d3c3b3a3938b7d454bfbebdbc3737337f543f3e3d3c37b33355337f,0x37bc3c377f]) (.S [0x7050403020155197fd48a88878584838281550b7fd454c545c0bf3fbe3ebd3dbc3cbb3bb7b232999897969515128b0b8a0a880807860685058404830382023355337f,0x1951d1a011516157f543f3c3b3a3938150702011617167f543f3d3b3a391a161508070302011718177f543f3b3a1a1716150807040302011819187f543f3b1a181716150855197f,0x858218047f551d1c1b1a1817047fc52e1b87848217037f55321d1c1b1a1716037f1a8316027f40811d0115017f5445403f3e3d3c370603b25445400a08070603023255327fb237337f543f953f157f,0x8238377f54453f3e3d3c3b3a3938341202b7d5963737327fd598979654157f871a167f8332067f5437331d55067f55453f3e3d3c3733321d19067fc5301d8619057f551d1c1918057f312f1c888718047f,0x363534181716140cbbd4c0b5b4b1afae989796948c823b3b3a7fd4c0bfbbb4b1afae9897968c823a397fd4c0bfbebbbaae97968c8239387fd4c0bfbebdbbbab9b49638377f,0x604033f3e7f55403e3d3c3a393837353433321d1413120f0c0a0806050403543f7fc0bfbebdbcb5b4b131af2fae2e981897179616543b7f1c1b1a140cb6140c02363b367f,0x383734331d1a120f0c01bc5540373433321d1a170f0c080604033c3d3c7f55403c383733321d120f0c080604033e3d7f55403d3c3938373433321d13120f0c083f3e7f,0x963c327f403c331d7f863f377f92023d387f3d34123c387fbf0655377f1d1c1b1a16120f0cb34540120f0c07023337337f408737327fd55545c03f33329d1d9a1a128f0f8c0c0786023c40bc3c377f,0x9d3f3c7f943f367f3e933d127f3e3d3c127f8e300f7f30928c873c0f7f8c3f367f353f027f343e027f98963f157f8e30057f8d2f047f8c2e037f923e3c7f9a40337f9a928c3c337f9745327f3c550f7f943f3a7fb4933e397fb53f3b7f0201c0874040327fd545973c327f,0x1a36027f8236357f8235347f0238347f4038339a97968c888783813c027f3c333255027f060c017f0c55067fbf8c878255547fd454bf55327f0c3f3c7f8c3f147f943f137f933f3e7f933f3d7f933e127f0c543f7f543f2e0c7f8c2e0d7f0d2f2e7f8d2f0e7f0e302f7f,0x821c167f1d961c037f1d831c177f331c1b027f331d1c821b167f1d55077fc533067fbfbc33811d067fd598861d057f851d1c7f1d97851c047f1d1c1b047f1d1c96841b037f1d1c1b1a037f871a157fc0bc1c1b98979584831a027f1c1b36027f,0x740017f8355077fd5b2971788033c077fc59633027fc540968233077f18049a40bc1a1a077f40330f077fcc8a0e077fbc840c077f403f3c331a0f0e0c011d077fbc33871d167f961d037f831d177f971d047f841d187f82331c7f331d1c167f,0xa8554047f54453c17047fd4c517027f45040297171a177f17023c1a7fd53f328a0a858454037f543f16037fd4bf16027f0302961633167f8a4c0e7f8332087fb23218178308027f083c027f8a3f017f3f813f013c017f3f3c0a07017f,0x853f317f853f2f7fb1af05047fb23f037f3f480a7f48543f7f484c0a7f4cc8d48a4848477fd4c847467fd4c8c746457fbf04553c7f484746c54545337fb34545327f843c067fc58a0a830332067f453f86063c327fd555c53c312f8a54047f,0x85553f7f853f0a7f553f0a54057f543f18057fd4bf18027f050298181a187f9a18027f8218077f981a047f1a9807047f040c077f0c3c047f8a3f327f]))))) (.S [0x9817167fd59b99989716157f553b3a3938373635342d2c2a28272524231b1a191817160f0e0d0c030195d4bf3f3e3d3cbbbab9b8b7adacaaa8a7a5a4168382811515077f,0x2928271d0f0e0d0c01d55555197fd5d1c0bfb7b6b31d1c7fd5d1c0b7b39d1c1b7fd5d1c0b7b3a7a69d9c1b1a7f55403c3733282726251d1c1b9a871a1a157fd519187fd59918177fd59917167f,0xbf3fbe3ebd3dbc3c878202550b7fd454d151c0403f372a2928a7278f0f8e0e8d0d8c0c8b8a8988870504830382028101555451403b3a3938373635332ad5551d7f,0x2010e0d7f543f3e3d3c3b3a3938373635332d27231d150d0c890908070302010f0e7f543f3e3d3c3b3a39383635150e0d0c0a090807030201550f7f3733271d0f7fd454550b7f,0x543f3e3d3c3b3a3938373635332d2c2a28272625231d1b951509870705048202010c0d0c7f543f3e3d3c3b3a3938373635332d2c2726231d150c080705030e0d7f,0x2d2c2a28272524231d1b1a16150d0207027f543f3e3d3c3b3a393837332d2c2a282725241d1b1a96950f0d040302010c3f3e3d3c1615090807050403028c0c077f,0x8d8c878154027fd4bfbebdbcb6a7a59d9b9a9585840303027f5444434241403f3e3d3c3b3a3938373635342725241605040382543f3e3d3c3b3a39383736353407027f,0x898785848327271d7f251b950d087f3f3e3d3c36832725160d090308037f27250d04030c087fa705047fa78504037fc4c3c2c1c0bbbab9b8b7b6b5b4adacaaa8a7a5a4a39b9a969554027f,0x231b1a160d0c07040302813e3d3c3b3a3938370154017f3aadd4a4958c812d2d2c7fd4ada4958c812c2a7fd5d4adaca49d958f8c812a277f543f362d2c2a01a7bfb69b8a271d7f,0x403c38372928b33355337fa43a2d7fa9a8331d7f29282a1d7f8a270f7f2a27260e097fbfbebdbc959654077f251b0d077f811a0c7fd4bbbab9b8b7a7a51a961615848307017f3e3d3c013e3d3c36358102017f,0x813b3a7fd4c4c2c1c0bbb4958d8c87813a397fd4c4c3c1c0bbba958d8c878139387fd4d1c4c3c2c0bbbab9b4b3958c878138377f544443423c3b3a39383401b7bcb4873737337f,0x2524a3239b1b9a1a16158d8c54017fc444c343c242c141c040bf3fbe3ebd3dbc3cb9b8b6b5b424158d0d8c0c87078101543b7fd454c3c2c1c0b5b4a4958d8c873b3a7f,0x2724239a1a8d83540c7f27251b1a54077fd4958c24017fd4bebdbc3635a8a524239616831a017fd4bbada72725241a16030c017fbbada8a5a49a0d0c15017f3e3d3c36352d2a282754017f,0x38353454447fb5b444367fa7833f367f443f27030154367fbf0a27267fa726257fa7a625247fb6b5b4541a7fbf8336157f153b367f28272625a4bbada82424157fb6b5b42825a31b1a157f53b6351a0c7f3b36352da7540c7f,0xaa29287f55382a29a82828247f251b15077f0354277f3e3d3c1a037f0136357f3a363b017f8c23017f012d237fb8a9a855337f55292840337f55332928c04041407f4142407f41403843427f42414039383444437f434241403a3954447f,0xb452437fb443357f534344357fb5443a7fb443397fb851427f873f027f8783823f3e7fbf8783823e3d7fbfbe8783823d3c7f3f3e3d0702bc3c3c377faa542d7f8c35017f013a357f3a353b017f35813b0c7f8c3b247fd42d0c7f8c2d247fd5b82a297fd5b829287f,0x268a858427097f092a277f27892a0d7f8d892a0f7f0f0d552a7faa55387fb855517fb851347f3452517fb452357f3553527fd3350c7f8c35237f8c231a7f8707270f7f0d542a7f89270f7f898325087f89841b087f073f277fa59b08077fa73f037fa71b0d037f83270c7faa0d017f,0x831b167f8316077f0725037f9b8316077f071a167f251a1b077f9687831b0c7f871b047f841b0d7f841b087f08070c047f1b0d0c0727047f831b097f840327097f878325097f9b070c097f27251b0c26097f89260a7f8c26057f260c27057f2685270a7f])) (.S [0x37330f0e0d0c01d5d4c4c3c2c1c0988f8e8d8c8b8a8988878682815555197f5544434241400f0e0d0c0199d5d4c4c3c2c1c08f8e8d8c8a89888786828119190b7f,0xc09080702010f0e7f54443b3a39383798180e0d0c0a0908070201550f7f5444434241408654060b067f5444434241403b9887068202555444434241403b3a3938d5550b7f,0x207027f5441403b3a3938371902010c077f190807028c54444342413b3a393837190702010c0d0c7f544443423b3a393837190c080702010e0d7f5444433b3a393837190d0f0e7f,0x8504037fc4c3c2c1c0bbbab9b8b7999796958b8a8988878154027fc1c086858403027f5444434241403b3a39383717160605040382543b3a393837191716150a090807027f,0x40390e097f998b8a898854077fd4c1c01917161507017f17161507813b3a3938370154017f4140380d087f44434241403b3a39380d0c087fc4c3c2c1c006057fc3c2c1c08605047fc2c1c08604037f,0x1543b7fd454c3c2c1c08a8988813b3a7fd4c2c1c0bb8988813a397fd4c1c0bbba888139387fd4c0bbbab98138377f543b3a393801b73737337f4037b33355337f1855407f434241403a0f0a7f42410e097f,0x424140191716150b0a09080644437f43424140191716150b0a09080654447f8b8a8988443b7f991997179616951554017fc444c343c242c141c0408b0b8a0a8909880881543b7f,0x9716157f4019181716951515017f98189717961640337f3319181716150a09c0191716150b0a090807064041407f40191716150b0a09080642417f4140191716150b0a09080643427f,0x840077f88870740097f89888707400a7f8a89888707400b7f8b8a89888740197f8b40067fc019187fc0409918177fc0999817167fc0999816157f])))⟩
noncomputable def E3 : Ct := ⟨1, 1, 90, 0x73726b6a6968676665646362605f5e5d5c5b5a59565554535251504f4e4d4c4b49464544434241403f3e3d3c3a393831302f2e2d2c2a2827262524232221201d1c1b1a19181716151413110e0d0c0b0a09080706050403020100, 0xffdfe7ffa7ff703f5ff3ffa7fff, 0xffdf7fc5dfdfbcffff3fc55fff38, (.X [0x4559457f3559357f2d5a2d7f2c5a2c7f175a177f0259027f0159017f] 6 7 256 (.S [0x59810107017f8159027f5982590207027f5902018759010708077f]) (.X [0xb1adaca6a3a29b9a97968f8e8b8a8685838209087fdad1514fcabebdbbb6b2b1adaca4a3a2a19b9a99979695938f0f8e0e8d0d0c8b0b8a0a89098685848208077f,0xc5c4c3c1c0bfbebdb5b4b3b2b1adac96858483820b0a7fdad0cecccbcac7c4c3c0bfbebdb4b3b2b1adaca39b978f8b868483820a097fdacecbcac3bfbebdb3b209087f,0x84852d2c7f8384851b177f2c5a170a057f2c5a171609047f510f0e0d09037f2c5a17161508037fd1cf8f8e8d13087fd1cbd2d0ceca170b7f514f0f0e0d0c08027fdad2d1d0cfcecdcccbcac9c8c70b0a7f,0x842e2c7f841c177f974f4e7f862d2c7f8319157f862c0b7f960f0a7f930c077f850f0b7f4d4c4a177f83841a167f0f0e0a047f865a5a0b7f832d2c7f] 10 22 4 (.X [0xf4c387f0f513b7f0f4b377f0f523c7f0f4a367f861b177f918a88872c0b7fc5cdc4cfccc8c3d1cbc9c7d2ca0f0b7f595251504f4d4c4b4a49484745444341403f3e3d35343332312d2c1b86170b7f,0xf4d397f0f4f3a7f] 6 18 4 (.X [0x8a898859077f59514f4d4c4b46c545c444c343c24241403f3e3d3b3a393837363534333231302f2e2d820713077f] 1 6 2097152 (.X [0x2e2d23211b1a191817161514060504038259514f4d4c4b3b3a37363534333231302f2e2d2726252423211f1e1d1c1b1a1918171615140b0a0908810207027f,0x8b8a89888786858159027fc8c2bebdbbb6b5b4b3b1a7a6a4a3a186858403025a59514f4d4c4b4847464544434241403f3e3d3b3a37363534333231302f8203027f,0xc2bfbebdb5b4b3b1a7a6a386850404037fdad1cfcdcbc5c4c3c1c0bfbebdb5b4b3b2b1b0afaeada7a6a5a4a3a19f9e9d9c9b9a999897969594938f8e8d8c59027f,0x191817161514130f0e0d0c0b0a0908070402813b3a35343332310159017fc7c6c4c3c2c1c0bfbebdb5b3b10606057fc7c6c4c3c2c0bfbebdb5b4b3b18605047fc6c304037f,0x4d4bc6c1c0bfbebdbbbab5b4b3b2b1ada7a6a19a999897179616951594141307017f514f4d4b463b3a0b0a0908015a514f4d4b463b3a2d1f1e1d1c1b1a8102017f,0xc00e017f968a40077f8a34017fbf15077f9f9d41017f9d9840017fc0bf0d017fc0bfb4b3a7a609017f978b8a8941077f8b8a8935017fbe14077fbd13017fbfbe0c017fc0bfbea408017f3559357fd1cfcdcb8b8a898859077fdad9514f07017f,0x96400a7f953f097f943e087f97410b7f933d077f9b9c8f9e8e41017f] 0 88 8 (.S [0x13ad5a59320b2d312d7f5a2d0bb15a0b3132317f5a312d0b33327f5a32312d0b34337f5a3332312d0b35347f5a343332312d0b59357fdab535b434b333b232b131ad2d979695949359017f,0x5902019359011314137f59130115147f5914130116157f591514130117167f5916151413015a177fd9815a0b7f591716151413dad997969594938b0b5a5a2d7f592d5a593217161514ad322d7f,0x8259137f8213017f]) (.S [0x1514931313017f3534333231302f2d2726211f1e1d1a191859077fda5ad1cfcdcb2d24219f1f9e1e9d1d9c1c9b1b9a1a991998189717138f8e8d8c8b8a89888759017f,0x595857553d3534333231302f2e2d262423210f0e0d0c01da5a5a177fdac0bfbebdad17167fdabfbebdad9716157fdabebdad979615147fdabdad979614137f94135a2d17169315137f,0xc4c3c2b9b8b7b6ae9c9b8f8e8d8c8b898786848231312d7f59494847464544434241403f3e3d3c3b3a393837363534333231230605040302ad0e0d0c2d0f5a2d7f,0xbdb5b4aeada7a487828133327fd9cfcdc6c1c0bfbdb7b5b4b3ada78c87828132317f594d44434241403f3e39383736353433322e272625241c01b1d1cfcdc7c6312d7f,0x706050259357f5a27262524230f0a09060501b5d959c0bfbebdafaeada7a6a5a4a38f8a89878582813535347fd9c1bfbebdb5aeada48987828134337fd9c7c1c0be33327f,0x3736343332312f2e2d272625231f1e1c1b170f0b0659417fb0a7a6a5a38a89868541357fda514f4d45c141c040bf3fbe3ebd3db9b8b7b6b3b2b1b0afaead0a0959357f,0x4948473e3d32312e2d231c1b170f0e0d0b0a090605043f403f7f4b49433f3e3d37363332312e2d2625231e1d1c1b170f0e0b0a060541407f4b4443403f3e3d3859417f,0xb0a0908bd51504f4d4c4b4a4948474645444342383736170b0a090806050403023d3e3d7f51504f494847463d312d231b170c0b0a0908060504033f3e7f5150403f7f,0x4544434241403f3eae239c1c9b1b170f0e0d0c0a09080605040302013d5a565451504f4d4c4b4a38373632312e2d2726252423211c1b170f0e0d0cbd3d2d7f,0xd2d1d0cfcdc9c8c5bcbbbab9b8b7b6b5b4b3b2b1b0afae8f0f8e0e8d0d8c0c8b0b8a0a89098808870786068505840483038202015a2d7fda5a59494847463d2d7f,0x363534333231302f2e24210e0d0c0a09080705040302015a0f7f474644434233318633312d26060b067fd2d1d0cfcdc949c848c5453d33312623065a0b7fd9d8d7d55a2d7f,0xc880807830302010e0d7f59554f4d4845443b3a393837363332312e272423211b0d0c8909080784040302010f0e7f5958575552514f4d4948453c3b3a3938375a0f7f,0x4544433b3a3938373608070403028c594d4544433f39383736323123211b1a19118707048202010c0d0c7f5955534f4d4544433a393837363231231b1a110e0d7f,0x3b3a2d23211a19180e0d0308037f3b3a23210f0e0d04030c087f5ad9cfcdc646c545c444c343bb3bba3ab939b838b737b636312d211a19180f0e0d0c4f4d468c0c077f,0x3dbb312d26231a0e097f1a820e087f308f35077f21190d077f0235307f0135327f81180c7fb8b7b627a626a5252423211c1b0904013d317fcfba2423211a190f820d087f514f48453b3a3683514f08037f,0xb9b88c878237367f5554534f454441403a3938370c0702b63636317fae3e317f3f3736322d7f514f4d464443423e3837360b31237f443e062d1b7f852d0f7f398f590c7fd2c9bc2d1b0f0a7f5ac80e097f,0xa5a39e9d40337f5343af9e9d9c3f2e7f46b1ae9c3f327f444342403f043e2e7f4a42ae9c3e2d7fad9c9b3e317f38390c7fd5d1cbcac5c3c2c141bab98c38377fd5d4d1cac7c5c4c2c1c040ba37367f,0xad433f7fad3f317fa3422d7f841b0e7f8d4f0c7f89230f7f0859247f8818077f332631067f33312d067fc8c5bbbab62d1a190d037f2d180f0e0c027fc018017fd95a3d7fb045357fa440357faf0959347fb1afada79f0941347f47b2b1aeada640337f,0xb6532e7fa751417f493c520e7f8e520f7fa44f0d7f8b26237f88230f7f848324217f848321087f8821077f898419087f8819077f871a0e7f851b0f7f2e2d1c0e047f84831a0e7f8f413f7f8f8e3f3d7faf45387f8c3a387f37390c7f36380c7fa73f347fae44407fae40327f5909075a317f,0x8f3c0e7f8e3c3b7f8e3b0d7f8a1a097f891a087f881a077f851a047f841a037fb855397fad44407fad40317f9f41407f9f9d98401e7f9e403f7f3b363a0d7fc5ba0d0c7fd53a31390c7fc50f0c7f0959267fd1cf24087f8927077f841b0f7fd1cf24037fb855417fb754407f2f59077faf45417f,0x972d067f862d057f3f3e3d2e852d047f842d037f3f3e36328783822d0c7f358f0c070201592d7f3e3d310c7fad0c07020159317fad41317fd123097f84312d7f378d8c02360f7f0f0d53367fb653377f530f54377fb754387f3855547f37363c0f7f,0x37a3433d7fd6d44b4644bd378f8c0702432d7f44ada38c433e7f4c44c0bea3432e7f444323422e7f4d4c4b4a4443383736a3423d7f4b4443bd37ae422d7f8b2d177fc485841b067fc7c6c4c3c21b2d067f,0x1f1e1d18027f8218037f0319187f8319047f1c191a047f841a057f051b1a7f3f44027fd7d544417fbd47447fc1bfbebdae442d7f47448c0702372d7fd6d42343407fc04b3d7f373d0f7fb246317f8c462d7fb2b1a38c463d7f4f4d4c4b464438433d7f,0xb7b6ae4a3d7fd1d0cfcdcccbca263d0b7fd1cbca3d1b2d0b7f8b2d0a7f3d8a2d097f892d077f82312d7fc758577f0f0d57457f0f0d55457fc7c557447f571b56447fc555447f57551b54447fd6d444437fbf4c3d7f2f45447faf45307fc530027f8230187f,0x8240077fcc402f077f8782401f7f34271f41027f342f271f8241077f8741307f302f1f1e1d18077f408718087f0819187f8819097f091a197f891a0a7f0a1b1a7f8a1b0b7f3743237f38374b437f3642237f3837364a427fd6d4c3c0b8b74b3d7fc2b84a3d7f,0xa651077fc78934027fc78433027fd1898427027fd1898426027f4c560f7f4c540f7fd6d44c4b7fb2a5a4a34d407fd6d44b407fbf4c2f7fae4c4a7fc04b2d7fae4a2d7fccc511077f071e117f071d117f823f1e7f823f1d7f33261e1d40027fcfcd261e1d8840077f,0x820e0d7f4802450d7f464443450c7f8d8c45117f91450f7f4541300f7f81310f7f3534302f01590f7f8423037f8423097fcf898323087f043f2e7f843f337f8d360c7fc6c3c2513d7fc6c34f3d7fcfcd423d7f8c02370f7fb2a54f407f843f027f0840237fd127077f,0x1b0c3e047f843e2e7f843e1c7f2e1c3f047f843f337f8427267f8426067f0633267f060447337fb347347fb4470f7fc4513d7fb4b347317fd15a507fda503d7f5150b1473d7f51bdb1472d7f2d0f58477fc758487f8c46437f8c430f7f4743490f7f8f490e7fd849480e7f8e480d7f,0xa5a451317fb5512d7f8934317f272623097f89340f7f8923047f272624232131047f0f0d5a517fb8b7b6b2b1a5a38f513d7fd15a097f5a31230f3d097f514684b1a30409047fd1513189093d047fd13d2d047f843d1b7f312d233e047f,0x8c441b7fa39b8c443e7f9b442f7fbeafa3442e7f2e4c447fae4c3f7fbf4c117fa34d0c7f0c4f4d7fb6b2a5a38c4f0d7f0d514f7f8d510f7f5191074c0f7f4c9b2f0f7f342f27410f7fa3350f7fa751357fd1260b7fd127097fd18b26097f272634097fb2a7a651317f,0x3632272625240451237fc6c3c2b6b2a5a4a3514f7fd1c2b2a5a4a34f4d7fd1cfb2a5a4a34d357f33322735027fcfcd8235077f8735347f87340f7f07024c0f7f230c44387f444c387fb88f4c3d7fcc4c38a3443d7fbd441b7f,0x328f8e870401310c7f3231460c7fb28c46237f23380c7f380c44237f23370c7f38370c43237f23360c7f38373642237fa7a68f25237f260ea4a7a68e812424217fc631047fa7a6a48121047f31242123047f46444342383751237f,0xa40e017f810e0d7f0d8d32017f270f0e3f337f8f8e3f2d7f3f8101322d7f3f3433a7a48f2727267fa78f26257fad8d320c7f8f8e33027f8d32027f8e27027f3332270f0e31027f8231077f33322d27bf3f3f047f843f0c7f2d0e0d0c017f8c3f317f,0xf270e7f27340f7f0f0e33277f8e27247f])) (.X [0xe0d06048c0c0c077f0b0a07017fc5c4c3c213027f2d2c1b5a171a1619151814075a3d312d2c1b1a191817161514040387dac2bdb1ad9b9a9998138f8e8c8483810707027f,0x1b1a19181716151413da918c5a5a0f7fda5abdb9b8b7b6b1ad0f0e7fdabdb8b7b6b1adaa9b8f0e0d7fdabdb7b6b1adaaa99b8f0d0c7f8d0c5a3d3632312d2a29281b0f8c0e0c7f,0xcd0e077f2d5a2d7f2c5a2c7f175a593938373635312d2cda5a177f] 1 18 4194304 (.S [0x1398131819187f18131a197f1918131b1a7f1a1918135a1b7f9b9a99985a177fda17167fda9716157fda979615147fda97969514137f5a1b1a19181716151493da5a9b1b9a1a991998181313027f]) (.X [0x393645017f144502017f17161513017f8685848359027f5a59454443423d393837363534333231302f2e2d2c1b1a1918171615148113027f] 1 88 16777216 (.S [0x15a0f7f9b9a99988f0f815a177f0f0197da1717167fda9716157fda979615147fda97969514137f815a077f5a1b1a19181716151493071313017f5a1b1a191817130f078117130159017f97938159027f,0x718017f81130193871318137f1307981307011819187f181307011a197f19181307011b1a7f1a19181307015a1b7f811b0f7f1b87815a0f7f]) (.X [0xc3c2b939b838b737b636b535b434b333b232b13130af2fae2ead2dac2caba9a89b97969594939212911190108f0f8c0c8b0b8a0a880887868584838159027f,0x759317f4559457f3559357f0159397fc5c40a027f070159367fadacb907027fdac5c459027f] 44 48 16 (.S [0x825a2d7fd9b9b8b7912e2e2d7f5a594239383736353433322f2e1b1a19181716151413110f0c0a0806050403ad423d35343332ac110f0c0b0a080706050403022d312d7f,0x130807040302011617167f5939351816151413080705040302015a177fd98a888785848382815a0b7fd9c2bdb9b8b7b6b5b1ac2c97969594938b0b8a8886068584835a2d7f,0xa08070603022c5a2c7f35343332312f2d2c7f593901931b18011314137f59393635343332130702011415147f59393735343318141308070302011516157f5939353418151417167f,0x948c8233327f315a067fd9bdb9b8b7b5b4b3af969594918232317fdad93db9b8b7b6b5b4b3b2af969594918682312c7f59423d393837363534333231110603ac59423d115a2c7f,0x15941459357f1a1918120cb0120c023035307f302f161514120cb5d9bdafaba9a8969594928c823535347fd9bdb9b5aba9a89695948c8234337fd9bdb9b8b5b4afa8969533327f,0x37363332312e2d2c1b1711100f0c0806040339387f5a3d383736343332312f2e2d2c1b1211100f0c0a080605040359397fbdb9b8b7b6afab2ba929a82896169559357f,0x399b1b98188f0f8c0c36317f3d32312e2d1b1811100f0c01b65a3d312d2c1b1817150f0c080604033637367f5a3d3632312e2d2c1b17100f0c0806040338377f5a3d39387f,0x1b1a1716057f2b291a8887858216047f5a1b1a19181615047fc2281987848215037f5a2c1b1a19181514037f188314027f3d811b0113017f900237327f1110ae3711102e322e7f372e111036327fdabd36317f,0x2362d7f95422c7f37362e107fb90f5a367f9239347f910238337faf39357f0201bd873d3d2c7fda429594362c7f3d362d1b7fda96959459137f8718147f8639317f832c067f36312d1b5a067f5a4239362d2c1b17067fc22a1b8617057f855a167f,0x9239117f9139387f9139377f9138107f0c59397f5939280c7f8c280d7f0d29287f8d290e7f0e2a297f9b39367f9239307f389137107f383736107f8e2a0f7f2a908c87360f7f8c39307f2f39027f969439137f8e2a057f8d29047f8c28037f9038367f91372e7f983d2d7f42988c362d7f,0x8419037f1b1a1918037f8718137fbdb61a19969593848318027f1a191830027f82302f7f02332f7f8233327f3d322d9895948c8887838136027f362d2c5a027f060c017f0c5a067fb98c87825a597fd959b95a2c7f0c39367f8c39127f,0xc011b077fb62d871b147f941b037f831b157f951b047f841b167f822d1a7f2d1b821a147f1b941a037f1b831a157f2d1a19027f2d1b1a8219147f1b5a077fc22d067fb9b62d811b067fda96861b057f851b1a7f1b95851a047f1b1a19047f1b1a9419037f,0x2c16158308027f0836027f8a39017f3981390136017f39360a07017f073d017f835a077fdaac9515880336077fc2942d027fc23d94822d077f1604983db61818077f3d2d0f077fcd8a0e077fb6840c077f3d39362d180f0e1b077f,0x8a0a83032c067f42398606362c7fda5ac2362b298a0a8559047f59423615047fd9c215027f420402951518157f150236187fda392c8a0a858459037f593914037fd9b914027f030294142d147f8a4d0e7f832c087fac08027f,0x1618167f9816027f8216077f9618047f189607047f040c077f0c36047f8a392c7f85392b7f8539297faba905047fac39037f39450a7f4559397f454d0a7f4dc5d98a4545447fd9c544437fd9c5c443427fb9045a367f454443c242422d7fad42422c7f8436067fc22c067f,0x855a397f85390a7f5a390a59057f593916057fd9b91605029616027f]) (.S [0x31b6313637367f363138377f37363139387f3837363159397fb9b8b7b659357fd935347fd9b534337fd9b5b433327fd9b5b4b332317f593938373635343332b1d959b9b8b7b631312d7f]))))) (.S [0xb1ad9b1a197fdab1ada29b9a19187f5a312d22211b1a1998871818137fda17167fda9716157fda979615147fda9997969514137f5a21201918171615140f0e0d0c0193d9a1a01482811313077f,0x2015a0f7f312d231b0f7fd9598782025a0b7fd95931238f0f8e0e8d0d8c0c8b8a898887058303820281015a1b7f5935343332312d231b0f0e0d0c01da5a5a177fdab1ad1b1a7fda1a197f,0x87070502010c0d0c7f5935343332312d23221b130c0807050302010e0d7f5935343332312d231b130d0c890908070302010f0e7f5935343332130e0d0c0a090807035a0f7f,0x5935343332312321201b19181413080207027f5935343332312d2321201b191894930d0302010c077f14130908070503028c5935343332312d2322211b1913090d0c7f,0x140d0908037f3534333223210f0d03010c087fa305047fa38504037fb5b4b3b2b1a3a1a0999894938c88878159027fd9a3a19b998503027f8302593534333231232120140504038204027f,0x8a230f7f23220e097f93889459077f21190d077f81180c7fd9b5b4b3b2b1a1189414138307017f1918140c0807038135343332310159017f5901a38a8988858323231b7f3223211b190f0d087f232108037f,0x9919981814138c59017f8c0c88088707810159357fd9598c88878135347fd9b58c88878134337fd9b5b48c88878133327fd9b5b4b38c878132317f593534333201b18731312d7f31ad2d5a2d7f,0x83230c7f211913077f080359237fa308017f22230a7fa322217fa3a221207f232221a02020137f211918137fa3238883590c7f21191859077f9320017fd9a120941418017fd9a32321201814080c017fa1a0980c13017f23212059017f,0x8314077f0721037f998314077f0718147f211819077f948783190c7f8319097f0923037f878321097f99070c097f2321190c22097f89220a7f8c22057f220c23057f2285230a7f228a8523097f898323087f8889230f7f898321087f8919087fa19908077f83190d7f,0x8319147f])) (.S [0x312d0f0e0d0c01dad9c1c0bfbebd968f8e8d8c8b8a8988878682815a5a177f5a41403f3e3d0f0e0d0c0197dad9c1c0bfbebd8f8e8d8c8a89888786828117170b7f,0xc09080702010f0e7f5941353433323196160e0d0c0a09080702015a0f7f5941403f3e3d8659060b067f5941403f3e3d3596870682025a5941403f3e3d35343332da5a0b7f,0x207027f593e3d35343332311702010c077f170807028c5941403f3e3534333231170702010c0d0c7f5941403f3534333231170c080702010e0d7f5941403534333231170d0f0e7f,0x8504037fc1c0bfbebdb5b4b3b2b1979594938b8a8988878159027fbebd86858403027f5941403f3e3d353433323115140605040382593534333231171514130a090807027f,0x3d330e097f978b8a898859077fd9bebd1715141307017f151413078135343332310159017f3e3d320d087f41403f3e3d353433320d0c087fc1c0bfbebd06057fc0bfbebd8605047fbfbebd8604037f,0x159357fd959c0bfbebd8a89888135347fd9bfbebdb589888134337fd9bebdb5b4888133327fd9bdb5b4b38132317f593534333201b131312d7f3d31ad2d5a2d7f165a3d7f403f3e3d340f0a7f3f3e0e097f,0x3f3e3d171514130b0a09080641407f403f3e3d171514130b0a09080659417f8b8a898841357f971795159414931359017fc141c040bf3fbe3ebd3d8b0b8a0a890988088159357f,0x9514137f3d17161514931313017f9616951594143d2d7f2d17161514130a09bd171514130b0a090807063d3e3d7f3d171514130b0a0908063f3e7f3e3d171514130b0a090806403f7f,0x83d077f8887073d097f898887073d0a7f8a898887073d0b7f8b8a8988873d177f8b3d067fbd17167fbd3d9716157fbd979615147fbd979614137f])))⟩
noncomputable def E4 : Ct := ⟨1, 1, 48, 0x73725554535251504f4e4d464544434241403f3e3d3b3a39381d1c1b1a19181716150e0d0c0b0a090807060503020100, 0x3fe07fef0000003fe07fef, 0xffbe07801f0000ffbe07801f0000, (.X [0x212f217f1930197f1830187f012f017f022f027f] 5 6 256 (.S [0x681012f017f2f02017f2f822f0206027f02012f86012f0607067f]) (.X [0xb0a78aa009087f8f969f8d92a68ea383ac8299939d9eab9789a298b0a78a08077f8f968d0d928808a68e0e8c0c9a8299930b959d9eab97918909a298b0a78a0a07067f,0x1511037f0c07027f820d087f820b067f8530300a7f83820e097f0d0c0a08037f181330121107037f181917133016120d08047fa6ac8284999dabad98b0a70a097fa68ea383ac828499939d9eab97ada29809087f,0x8316127f838519187f85180a7f] 33 34 134217728 (.S [0xa2afa0301a7f309a1f212530201a1e1a7f0f101225231a110924180630221e7f160d0e0c1a190b151d1e172f14a2160d10120e030c04190b151d071711091830142223227f,0x2e171109052206302f140a990d25080e030c02040b072e090506300a191d197f0f160d1012080e0c190b1507171109180630140a9d2523241d221d7f9fa1a59e301a7f,0x62f0a30137f0f1f21101225131d1e1122182f20b08f969092a588838284939d87ae97918985a29886af8a30190f160d101225080e030c0204130b15079930197f,0x2f20981f210802041d1e0905062f201830187f1683828187ae8612087f0f2110250803020401072e11062f201213127f172f130a7f0f211012250803020401072e11090530137f,0x9e911f1d7fa1080204090506301d7f0f968d8e238c028b959724062f94221d7f8f9fa1909288a382849e918985a4a286b0afa01d187f85170a7f1f21252302041d1e0524229822187f,0x62f201112117f8f9092888382848791898586af9421207f8fa1909225a58883828487912486af94201f7f9f928985201e7f8f9092a382918985a486afa01e1d7f22190e7f9288841f1d7f,0x1f2125231e2e2422182f20060f067f1f212508230201072e2422062f208f161f2101151e2f14200f100f7f0f1f2102011e2e062f201011107f0f1f2110030201072e12117f,0x8c8b952f9422197f9092210f7fa1af110f7f9722197f22300e7f888e8384878986af300a7f8286af1f1e7f2f81010f017f158611077f218883848789852f2f027f1f2125231e2e2422182f20821018020f027f,0x5242218063020a02f257f9092a588a3838284871c9c918985a4980686b0142f217f0f161f211012252319151e1c17112422301420af8d8e8b2f2f017f212f067f968d2522197f,0xb02f0f7f0206231e7fae10027f149c1c211c7f1e9ea224237f240625237f1615ae140f027f0f161f0d8d10880e8e0b8b151e078709891806142f027f02062f207f2324222025027f1f08230302190717092f257f,0x1410027f220e0d7f821410067f8e9997a2940d0c7f8d8e9997a2940c0b7f902e067f0d0e0c1917228b0b0b067f1006037f161003151118301486969fa18d8e838b959eaea4a29894a00606027faf120f7f,0x201f067f861f1e7f220e067f892e027f9725227f9293250f7fae160f7faf30067f94211c7f9092b022187f9407067fb02e047f8416127f161215173011047f841511037f2025067f03072e24227f0206241f7f1f03072e25247f16191511301410037f8310027f,0x8f83a214027f0221147f2120027f82201f7f1f1e027f90831e879422027f2218027f8218067f221830067f252f12087faf12097f962e097f922e2f25097f8925137f939725057fae090530257fa586302f7faf2f30187f93b025187f8221067f2120067f201f06027f,0x888786160f7f0f0922302e167faea28616107f901916037f838716117f9625959422177f25082230177f1917127f92b017047f84170d7f16a28615107f0dae1791b016047f161715047f1690841915037f16191514037f168786140f7f,0x322167f838722107f0307901015107f96109422157fa215077f8789220d7f8789a2220d067f19170d087f0d2216067f0d191716087f0d152214067f152294861414077f0d15221416077f88878616097f8815878916067f8d959422167f,0xa217127f042f097f22a219127f19179299971212087f19173025087f12250419998930b02f087f9989b02f037f8883842f117faf11067f912f037f0803040691061115117f9511037f1514037f1422037f9289b09422077f193016037f,0xb022047f3009047f3022097f8430087f22a209047f2217047f1712047f]) (.X [0x2251c7f2f2f257f0602231f7f07060225217f06022e24207f022e2d231b7f8d8e8c828b8786af2f25247f8da58cac828b9eab87ae9b86afa724237fa5258c828b9eab87aeada42486afa723227f] 37 38 33554432 (.S [0xe030c02010b0717090506300a9901292a281926197f99b0260d080e0c190b1d1e071709241806302f0aa60803832c029d2b072e2d090585241806300a2627267f,0xa909892aaa8522068628a82faf27a70a8a20a00e30197f1f210d0e0c1a01190b1d1e1c292a282f2720b0a5a4a23030187f30981826187f071d261d7f9da9aaa830267f0d089919087f,0x210d2508030c1a010b1d1e071c2e09892a242f201d300e7f1f9f21a10d8d25088826a68e03830c8c9a2cac028201810b8b1d1e9e2bab07879c2eae2dad2930197f,0x21251a2c011d1e2e172d2924282f27200b0c0b7f1f2125031a2c010b1d1e072e172d2924282f200d0c7f1f21250888030c1a010b1d1e072e172d29242f200e0d7f1f300e7f,0x8ba9aaa8b0a01e1d7f271e1d1f21251a1e2e292a222827209da59a87aea21d1d197f2c82022b2d058626300a7f032c022b2e972d2f2726197f870b25032c072e2d248b1f0c0b7f,0x2060d0c7f02060e0d7f0206300e7f0e831d0c077f0e031d0b077f2619170e097f261a19170c077f8d8e8c9a8b9ba9a8b021207fa18d8c9a8b9baaa8b0201f7fa18c9a998ba9aab0a7a01f1e7f9fa1a61e1d7f,0x20821f210d250e0c1a191d1e071c171b24302f200206027f1f210da525260e2c0201191d1eae2e17ad2d29a42428302f200b067f860b02068b820286060c0b7f2b9727197f,0x30811f191d1e2001212f017f9fa18da68e838c9a81998b9d9e879cae979bada9aaa8b0a7a02f027faead06027f86021f212526031a1d1e1c2e1b2d292a24282f27822f027f,0x9f9d9ea12f207fa0212f217f81af201f7f21201e197f81af1f1e7f81af1e1d7f019d8197861d197f2f9d011706261d7fa9a8a70b017fa5aeada40b027fa699a70303027fa1a69da9a8af010d0e0c0b17068106017f,0x6a1812121207f9a999d281e7f9a9e2e2a207f9a999d9e9b291f7f1a191d1e302829287f1f260e1a191d1e1b2830292a297f1f261a191d1e1b292830b0202f2a7f9a999c9ba92aaaa8b02f217f,0x2c2b2d85050a057f292a260e7faea40d0b7f29281d197f2e2d0b077f979a271d7f2619170d087f868788170e7f2d2f2019177f1a191d17872f067f8d8e8c8b97b02f017f8d8e8c8b862f217f2f210d0e0c010ba121017f,0xaf301d7f190c037fa6adae03262e2d282783270307037f87270c7f252f0b7f0c072728277f2829277f272a297f272f2a7f2a211c7f2ca222221d7f87a72f217f07a1a7211f7fa4261e7fa1a8a707017f07810702017fadaca6ab0526850a057f,0x271d0b7f2e2a1a7f2f1f1b7f0b251d7f0c2f297f062e2c7f2d291b7f2c2e2d292f281b7fa81b1a7f999a2d297f2c29271a7f999a2c287f9a2c227f06072f1a7f2f2a291e1a7f2b2e2d2a282f271a7fa71a197f1c972a202f0e7f0e19302f7f060b2f1d7f2f301d7f,0xa26197f8a26097f99a609087f8826077f8727197fa707037f2719037f88261a19077f831a1e87862827190b7f0b2f197f2f1d197f062f197f2d20177fb01f0e7fa906027f1f999db0290e7f8d9729200e7f202a0e7f2a1c0e7f8a17097f9709087f9708077f8717067f8c27267f,0xa6062d197f0399072d277f072e06a72d1a7f039a062d287f2e24a8af2d1b7f2e2d2c1b7f2d242c267fa62d062c197f992e2d2c277f2e9b2d06a72c1a7f2c2e2d2b1a7f2c2d242b267fa69a2c2d2b197facab17ad190a7f8a19097f,0x62e1d7f1aa7038b9d07272e277f0706a72e1a7f039a062e287fa82e1b7f9b062e297fa92e207fae200d7fae0d027f02240d7f0d2f247f2f2d247fad2f177f24260d7f242d267f2e972d277f8da72e0b7f0d030b1d07202f2e7fa9a8af2e1b7f2e241b7fad170a7f,0x8c9a290b7f8c8b29067f06a99e29291f7f29301f7f30281f7f0c2919067f068628197f99b0281d7f86b0281a7f1f1a191da82828037f280b037f0b2827037f2707037f9e0c0b7f0c0b87271a7f07061d1a7f9a1e87298628a81d0b7f0b072e1d7f,0xa91e0c7f8c9e291a7f]) (.X [0x2f2f2a7faa2f297faaaf29287fa9aaaf28277f2cac2b2eae2dada9aaa82faf27267f] 31 32 2147483648 (.S [0x3098181d187f18301d7f1d18b09d983030197f309930191d197f1918309d18301d1e1d7f1d18301f1e7f1d1e1830201f7f1f1d1e183021207f]) (.S [0x262b267f2619ab2619302b2c2b7f26192b302d2c7f262c192b302e2d7f0d0e0c19308b0b0b067f860b027f0f0b06820f022f027f992e247f262c192b2d24302f2e7f0f262c022b2e2d2430af2f2f217faf21207f,0x269926a61930197fb0190e7f99b00e0d7f0d260e19b03030137f9330127f93b012117f9293b011107f929391b0100f7f8e99b00d0c7f8d8e99b00c0b7f10121311308f0f0f027f19a61999302b267f])))))⟩
noncomputable def E5 : Ct := ⟨1, 6, 79, 0x7d7c737268676564625f5c5b5a5857565554535251504f4e4d4c4b4a494847464544434241403e3d3c3b3a3938232221201f1e1d1c1b1a19181716131211100f0e0d0c0b0a09080706050403020100, 0x1b49dffffff7f00000fffcfffff, 0xfbfecfb61fff38efbecfb31f6610, (.X [0x244d247f1f4f1f7f214f217f234d237f354e357f024c027f254f257f1c4d1c7f264f267f034e037f044e047f014c017f0f4d0f7f] 7 8 1024 (.S [0x781014c017f814c027f4c824c0207027f014c0287014c0708077f014c078709087f]) (.X [0x8fa4a9b783aaab868bcd84a5920a097faea61191a09f48cf98c50d9ca3c98aa1970f8fa49bad93a9b6c0bdb70e8e95bc83aa9eb1b91086858bcdb8a5129209087f,0x26242523067f4f234d0b067fc5c992160a7f110e101209037f11130e120a047f97838584960f0a7f24234d1e181b1709047faecfc5a397a4a9b7aacd84a50b0a7faeaf9fcf98c5a79ca3a1960a097f,0x8420177f9215097f85120f7f851c187f92170b7f830d087f4d4d0b7f262523047f84854f4d7f4d180a057f1f1c2118047f] 16 17 16384 (.S [0x883034e037f834e047f4e844e0409047f4e040d097f4e0409100d7f080c037f08038c0c100c7f0d4e0c0409904e0c1011107f4e0c109012117f]) (.X [0x2f2d0f7f2b2a0f7f8f46457f944d117f4f4f127f3d3f3c0f7f93904d127f2627250f7f2e2d3c2a4538254f120f7fb3aeafa6b5cf14acc5a7a3b4b2a49bada9a8c0bdb78ebcb0aa9eb1b9ab4dcdb8a512117f] 25 28 33554432 (.X [0x3e4e3a32241b2d36403d3c032a31392b3f380425161a167f332e422f41111f3518453e4e230a9616322d46084736403d153c031e31103f0b994d040925121d1a7f,0x46284736403d153c2a31394a2b3f382516097fbdc5c1c6c2c7888489164241484f453e3a49460847403d3c03394a3f4d38040996332e422f411f352c4c1c1a167f,0x32242d284736403d4b3c2a31394a2b3f443825841823170416047fc2c188c783841d167fbdb1c6c7cec9c80d097f332e422f412648352c4c273e4e231d3a4932242d16097f,0x3448087f8c8848097f8a868b4c047f1f1e121d197fce88841b1a7f86854e4e047f1f2425121a157fb1c7cec810097f8a241b8b1a097faeafbebcb2bf0443332e422f412648352c4c273e4e233a34840d047f,0x1a453c7f33470d7f23490d7f8323167f0c48237fb3b210047f83ce1c1a7fceb318167f8384241a7f1c831a087f353443037f1b4304037f8f924e097f352348087f] 17 78 134217728 (.S [0xa333327fb3cea332317f334e3432b1cea3b431312e7fcea323b4b1312e2a7faa2e267f2e403d2a39a61326144f267f2308034d0f120f7fa6269f949c1c230f249308c040bd3d03b9394d4f127f,0x370e4d1a8ca30c0c087f9ca3968f0f9b8ccd9a08037f1c23160f1b0c084d1a831c23161b4d1a034e037fa3cd4e337f334241403c034dce4e4e357fce4e35347f354eb43434317f4e4e337fce33327f,0xa493a54f267f4fcf141339267f26b9264f1413393d397f264f141339403d7f264f14133d3c39c03c4041407f403c42417f41403c4e427fa38fa4b7cd0e0d7fa38fa4b78e0d0c7f8d0c0d230f248c4d0c7f,0x25b823244d2512383c387fa38fbccd9c1b1a7f9ca38f9bbccd1a087f1c231b4d1a16087f1a0c087f234d110e7f230e4d13117f11230e4d934d1314137f14234d4f137f1c241b37382512bc3c403c7f94a34f267f,0x2512a34f0f373c3812234d237fa3bc4d1c7f3c38247fa34f4d7fcd4f1c7fbc4d1c127f9c4f1f7f1f4f3c129ca3bccd1c1c1b7f9b1c4d1c7f9ca3a49bb7a54d0f7f232437258fa3a4b7cd4d0f0f0e7f2324b838247f,0xbc4d377fb7cd3c247f373c4dcd38247fbc3cb824127f1225247fa4cd38257f4d124f257f38a5cf2525247fcfbca59224237f3c38b7cd3737237fa43ccd1238237f92230f24373c38a3230f7f]) (.X [0x26919fb53581ac2ccc4ca7278d9ccea3239d8aa121b434b232a4249bad2d8ca929a82888378e953cb03083aa2a9eb1313990ab2b991938849a89a5254f127f,0xcd27267f903c127f254f257f4d264f267f919025127f214f217f8f21127fb333ae2eaf2fa64f127f] 36 37 134217728 (.S [0xc142407f4241c040403d7fc03d397fce33327fb3ce32317f403db93939267fce4e35347f354eb43434317f334e3432b1ceb431312e7fceb4b12e2a7faeceb4b12a267f2e4e342a3139a64e39b9264f267fcfb43426257f,0x4e35337f3335ce4e4e427fce4e42417f]) (.X [0xa0f46473d370e3c0339104a3f060b4d38040912254f257fb3332ec2af2fc1b54fac2cccbba7278dbece9db496b232c6a828c7cb15302a3190ab2bbf9a2626257f,0x849a892727267f84b3b2b0b4bbb5afb1aca9adaeabb8b7aa25332e422f352c4c3b4e3a34322d293d373c30032a31392b3f063804a54211484c453b0d4e3a4f257f,0xa6a3a43838257f312d2e392a251d7f322f312d2e2b382a251e7f9fcc8d9da1969e90849a8928277f33322f312c292d2e2b38372a251f7f91a0ccbb8dce9d969bc6a8c79e90bf27267f,0x3e324647403d2a313fbcb3c1a69fc8cf988dcea396b2a4c7b6c0aa9eb18685c4849a893c383341484c18454e2316322d4736403d3c310605440409b83c387f,0xad26257f9fcf3d2e7f4c3b3a38247f3c453925247f3332313d387fcc8db990893f3e7fcc8db990bf84893e3d7f09050448410644403c2d7fb3cc8dbeb2c6c790bf849a3d3c7f3d3c3341264f4cbc3c387f,0x4e4e427f3a474b4a42047f339fccbece4e9dba889583039eca9984049a8942417fc7959989c241407f3342414e32084715031904c040403c7fb94f2a7f2a2a257f284c047f9fcf40317f3d3f3c247fa629257f,0x9413a7f8f2d067fb9463d7f4c35237f080342347fb442357fba4f2b7fb947407f393e047f4c4c3f7f9fcf42337f4c084703354e357f354e332e2f261f354f2c1827231d341632242d29152a1e312b194d1acec7cb4e427f,0xb81a167fcf4e257fbf4f307fc14f327fad4a417fcf3e2f7f] 3 8 2097152 (.S [0xa3b232c747c0cb4baa2ab131c49a4e047fb3ceb2adc0aab1c406057fb3ceb2adc0aab18605047f2e2d363c2a310605443884332e261f35184ece23322d362a1e310409047f,0x64438041a253132317fa6261f4f18232d4736c0404b3c1e310644382533327f4241c1261f4f1823322d47404b3c2a31063809254e337fb3332ec242c1a6269fcf984e047f,0x474baa26474b0409252a2e2a7f328941047f41264033047fa69fcf9dc7cbaa9e049a8942337f264b2a0425312e7f2e261f4f1d2d3c2a1e3825b11f4f18231d162d47364b3c1e32317f,0x9a31047fa6b144407f269f98a33186c48940047f4032047f4031237f261f4f1d1e38ad4e402d312d7fc1a69fcf9dcb9e9a47427f1f4f1d161e061aa64247404b3c06440409262a267f892a42aa2a257f,0xbc84362d7fad4f267f9f18239d369eb81a312d7f264e3106442d7f44402d7fa6c044317fa69fcfad2d40047f0640267fa6ad443c7f261f98a3962db6c0c49a893c047f9f4f98a39d96b6403c9e86c43831047f,0x61a9a094f1f7f9f9d96c7c0cb9e869a894f267f261f2d067f2d4e1a7f4023187fb818047f181aa32323047f9818ce23862d047f96c0864f317f1fb11a4f2d7f261f1e3c097f894f357fcf8935047f969a3c367f3523969a36047f,0x23403c7fb1471d7f474b9d474b311d1e1d7f1d474b311f1e7f1a4b1f1d1e1acb9f9d9e9a4b4b477f989a382d7f9f40067f8640317f98a340097f0942407f8942047f429f9d9e9a47097f4741097f1d169647404b3c1e314f1f7f,0x1a4b1d7f9a4b477f47231a7f4731237fb123187f3138187f47a3c723231a7f381a187f1823383c1a7f3c1f1a7f9f9a3c167f96383c187f1f18403c7f]) (.X [0xbfa5910d097f2691201f4f2c271d8a218f22c62888c72a1e2b8b25921a097fa691a09fcf81aca70d8d9dbaa1168fa49ba28c93a88eaa9eb990caab85cd9aa59209047f,0x1e3139251290b3aeafa6a0c881cca7bebaa1b2a2c68c93a8c78eaab1b9caabbf10100d7faeafa6a09fc8cf81accca7be9dba8aa1a4a2c693a8aa9eb990ab0d097f,0x8d211f7fa40c097f201e0d7f1d100e7f2a21130e7f212a931313107f2c8928047f8f8e48097f1f254f110e7f264f2317284d16047fafa69fcf819d8caba511107f2e2a251f4f111e102e11201f4f21130e2a90100d7f,0x2c280d7f8d28097f954d097f] 42 46 64 (.X [0xc7bfca4f277f9e9a9da190a0cf2711201f4f1d0a210f1b221e104d1aa7113b3a0a0f4647104a3f09272b277f2611201f4f271d0a210f4647301e104a1a0925122f2b7f,0x14f1f7f2b27117fa93b257fa8ab1f127f284f127fcd3a257faa302b7fba4d277fa24a277f3f46270f7f244d4f3b7fa4a93a257f1181bbba124f2b7f912c3b3a30922b257fbbceba0fc6a84f277f] 36 41 268435456 (.X [0x392a1d7fa4a9909239257f1d4d1a4f397f4c4c2c7fcc2c2b7fa0accc9dc6c7b09e90bf9a2b2a7fb94f2a7f9fcfaccca78d9ccea39dba8ab48fa49bc6c78eb09e3990caabbf8bcd9a89922a257f,0x391d1a7f] 41 78 2 (.S [0xb44e357f354eb43434317fb5b44e337fce33327fb3ce32317f334e3432b1ceb431312e7fceb4b12e2a7faeceb4b12a267f2e4e342a31a6264f267fa64f2a7f]) (.X [0x11010d4e1d0a0f1b460c280847370e1e100b1999381a9a09124f1f7faea69f8d0d9ccea39d8a0a8f0fa49badbdb7378e0e9eb9108b0bcd4db8389a8909124f2a7f,0x8cca281b1d0d7f110d0f10124f267f891d0d4e1b0c08474a099d2e2001274e211b22460c2808472a4a2b191d1e1d7f01270d1c4e1d22460c280847104a2b191a09121f1e7f,0x1b1f017f858417097f201f1c21242a1b0a7f8a171b097f818a891b0d7f201c212a4f1e0e7f2e2620211b228e1e0d7f1eca1f0d7f8dc71f1d7f9c9f2a127f2a0c201d1a7f818dc71f117f91bac6c7ca20107f20818e1e107f4e1d0d7f,0x8517047f271b0a7f394f4d7f252d4f4a7f242d29250f7f2627212aca4d4f0f7f264f2721242d29473d372a4a38251f0f7f1c218f2a1f0e7f0e4f1f7f89201e7f9b271d7f261f117f89251d7fa61f127f8a1e1a7f2e2a26107fa6a8100d7f011f1e7f,0x244d247f0b4f2e7f23244d2518067f8618057f85180a7fcd450b7f24230b0a7f2e1f4f4523244d251c0b7f18c5212a8b1c0a7f8a1c0e7f234d237f0b4d1c7f181c232429cd4d4d0f7f464715087f460847951519157f1599191d197f8518177f,0x902e0d7fca201d7f2e4e0d7f9a39017f1a1d017f1d1e017f9a21207fad4a257f1a1b017f9a4a0c7f] 17 36 8 (.S [0x374d383a397f4f242937394d383b3a7f3a4c3b7f3b3acc4c4c307fb04c2f7fccb02f2e7fafccb02e2d7f2e2f4c30ad2d2d297f453b3a2d3938a9c5ad2929247fc5240b7fada9b78bb824240f7f242d29250f7f8f25127f,0xcd45297f454d38297fc5a9cd38247f4538a44dcd382437247f244db74d3738377f2429374d39387f384f4d7f4db84f397f4f24293a397f]) (.S [0x26272b25117fa12b277f8aa1270f7f9039127f9127261f7fb81a0f7fc6c7bdbf868b389a89250f7f27251f7f9f260f7f26272146473d3f2a0f7f9f8a8fb78e9e3990b82a127f919f8f372a3990868b389a8925127f,0x89211e7f2a9e210e7f274aa28d9d9e902222217f3a224628474aa1aea78d9dba8ac6c78eaa9eb990caab9a892121207f2e3a212a394aa0a78d9d8a8e90ab9a892020117f20272b26117f,0xcc2386250b7fa546107f2a0e0a7f2b9a2a1d7f4647281d7f2b211a7f904a227f9e27227fa21e0d7f8a8927217f8dca221d7f2e272246472a4aca2b211d7f4c9d463f28107f2e279d3a2246282a394a2b9a21107f27222a90211e7f,0xa7aa891e0a7f272a1e1f0a7f9a2e0b7f8a1f0b7f2e1f4f0b7f4c2d293d3fa447244f247fcc988aadbdbf8689a52424237f4c242d3d373f25a3a4c7473d373f234f237fcf988a8689230b7f2eae4f250b7f,0x2d2d297f2da9ad2929247f294d297fcd29247fcc4ccd24067f2418067fcc98240a7f9da49aa547097f46474a27097f271d1e097fab1a107fcc3b3a7fcc4cbb3b3a397fb93a107fca89271d7f2e274aca2b2a1d7f279d3a394a2b9a2a107f902a1e7f,0x2b3f4c307f2e46302b3fcc4c4c3b7fc79a2b1d7f902e257fc6c71a087f081d1a7fc6881d097f9a4a097f382a1a7f38372a7f2a38b73737237fccc7bdbf25247f2e463d392a1a7fa54c067fccc6cabf2e2d7f2e2d2e4c464a3fad2d1a7f,0x10461a7fc62e1d7f46c61d1a7f9046257f463d47257fa5472a7fc72a1d7f2e1a4a107f4a27107faea74a1d7fae9d4a1a7faa472b7f3daa394aab471a7f1d9dab1a9a47467f4647302b7f471ac6aebdb0b990aba546463f7f2e4610254c3f7f,0x1a3d387f9a3d257fa53d2e7fa52e107f2e1a107f9a3d397f2e3d39461a7f]))) (.S [0x31b4313435347f34314e357fb5b44e337fce33327fb3ce32317f33354e3432b1b5ceb431312e7fb5ceb4b12e2a7fae2eb5ce4eb4b1312a257f])) (.S [0x815031904b4b3aecfaca3a4ada9aab1cd3434327fc39fac8d4ecea39db48fa4ada9b09ecd8489322f7fc3b32e41c8accea323b434b2328fa42da9b131cd84892f2b7f,0x1947417fc19947427f4c0342337f3326483247153119094e427fb3aec2a6cfac88c79583aab1ab994e357f4fb5aece4e889583aab1ab99843535347f23242d34337f33344333352c4eb434297f,0x230f242d29302a1e31104d0409251233327f34332c7f2e2f261f4f0d2334320f242d292a31104d040925124e337f111f4f0d1d240c08151e194d1a09833231034e037f1547417f,0xab192512312e7f2e2f261f4f2c4c1d2d302a1e102b2512b12f1f4f2c4c0d231d340f242d291e102b04a525123132317f24293132307fa6b142327f2e42a6261f4f2c4c0d33327f,0x922a257f33422f412c4c3e4e1d321530032b3f1904aa332f261f4f0d4e231d34320f2415301e10190925122a2e2a7f33261f4f2c4c0d4e1d34320f24292a1e102b312e7f,0x3031297f0435337f2c31237f154e2c7fa4a92f2a7f4c4c2c7fb243347fa634317f232429312f7faea69fcfcccea39dad95839eb199922c2b7fa69fcfaccccea39d95839e99922b2a7f2c8d4ea3328fa43090892a257f,0x9940087f4c242925ad332c4e322d312d7f33343224cdc84d4d0f7fc8a4cd4d0f0e7f8fa4cd0e0d7f8fa48ecd0d0c7f1f0d1d0f240e1e4d1a8c919fcf9d9e0c0c087f919fcf9d8cc09e9908037f,0x1e1999124f1f7f0d10124f2a7fb3aec2c19fac8dbe9db4b28fa4a9c0aa9eb1abcd8489124f267f1f4f1d0f1e4da63342410d3e340f40040912262a267f334241a6340409322a7f,0x42414e324015033199191d197f9e0f0e7f0c1d1a7f9e0f0d7f8e1e1d7f4f2c8e2a1d0d7f8d1d0d0c0e9d2c0c2a191d1e1d7f2c0d1d0c191f1e7fac1f127f922c2a7f0f1f1e7f8d8c1f117f922c267f112c0d1d0f0c954f1f7f,0x24250f7f24251f0f7f1f1e0f7fcfa542037f332c32242931254e037f3342414f2c4c4e32242940314d1a2515037f4ec015087f4241084003953342c241c12c4c4e3229400383311519339919157f,0x4f2c23322d314d34047fcfacb0b1a542327f3243427fc332047f4f322429314d33037f2e2fcf4f2334322d8331cd4d33047f332e2f482334322d314e047f844e167fce16087f161a087f9a08037f241a0c037f240f0c7f,0x834f417fcf412b7fcfab412e7fc1c82c2e047fb048427fc82c2d047f2c242931037f2ec82d2f047fcfacb0a542317fc22f8331047f4f2c2429314d32037f2e2f2c2d3123047f2ecf4f232d833132047fc8b2894d047f2e2f34047f,0xada9b048257fa548097fc8bf8925107f3f252a107f90bf2a0d7fc84d097f4d254f097f0d2c2a7f8d2c047f2c2a4f0d7f8d842c037f2c8d2429894f037f3f2c257f4d40037f404f4d7f033f422c7f103f3e2a7f3e4f2a7f2cbec089254f427fc2bec04f417f,0x30ccb0304c4c3f7fcc3f257f25423f7fb04c2f7fccb02f2e7fafccb02e2d7faeafccb0302d297f2e4c2da9aeafccadb02929247fcc29037f4c2924037f034d247f2e2f4c2d29304d48247fcca448257f]))))) (.S [0x837031006050b380412cf989c97964f4f1f7f9a251e7f9c26217f4f4f217fa6cf21207f264f21a020201d7fa6cf9796b81f1f1e7fa69fcf96b89aa51e1d7f26201f4f1e38259da6a0cf4f1d1d1a7f,0xa9b7b184892e2a7faecea3b184892a267f2e4e2a3104a6264f267f26184e231716080306050b4d040f120f7f26181c4e2317160f2408370306050b4d044f26144e0f13cf4f127f,0x310064d1314137f4e23130803104d4f147f8dcea3a4a9b78390848933327fb38dcea3a4a9b78390848932317f330d4e32031004b18dcea3a4a9b790848931312e7f8dcea3a42e2a7f,0x181c4e2324060b067f4e2937060f0b7fce17057f060a067f4e3785181c4e17050a057f4e06050e0a7f4e230a080306054d110e7f4e230a080e0306054d13117f11230a0e1006054d934e230814137f,0x33969583894e047fb78605047f334e3706058433181c4e1716150409047f334e03040d097f334e2308034d0409100d7f330d4e2308034d0409901013107f9ccd4e057f98064e232437864e067f,0xc0c087f8d0d8f0fa48ca9b78e0ecd08037f8823167f8816037f98a397964e097fce1609037f0d160f240c080e154d098316242937154d034e037fa3a4a9b783cd894e337fcd33047f094e337fb706057fb34e047f,0x1c4d1c7f8b1c0f7f981c9ca39796a49ba9b78599849a4d0f7f262324293738258fa3a49ba9b799cd4d0f9a0f0e7f8e190c7fa38fa4a9b7cd9a0e0d7fa38fa424a929b7378ecd0d087f0e8c0e0c7f,0x251c0f7f241c187f389fa6cf4f1f1f1c7f261f4f25129ca397a4cd4da51c1c1b7f961c1a7f9ca3a4cda51b1a7f9ca3a49bcd1a197f1c23241b4d1a99a31919157f19951515037fcf92370f7fcf92240f7f4f234d237f,0x8618057f8518177f294d0b7f8517047f8417167f164e047f964e177f4e160418177f2937180b7f4e171637050b044d187f260f24293706382512a34fce0f37060b3812234d237fcf98cea3979686858b84924d1c7f,0x124f387fb84f377fcf3837127fa5120f7f26cf2524127f38290f7f8f290b7f2992370b7fcf8b37067f8637247fcf8692240f7f26cf24293825230f7fb84f377f4f3812b73737237f2937230b7f9224237fcf8f248b9223067f4f244d067f23244d18067f,0xf26127f8f9226247f244f267fcf8f26257f26a6cf25247fa524237f2538237fa325380f7f92261f7f1f8fa538127f1f230f4f387f]))))⟩
noncomputable def E6 : Ct := ⟨1, 6, 66, 0x7d7c73725c5a595857565554535251504f4e4d4b4a494847464544434241403f3e3d3c3b3a39382e201f1e1d1c1b1a19161511100f0e0d0c0b0a0907060503020100, 0x17ffefffff004001fe63feef, 0xfffecfb31f6600ffa6d5b01f6000, (.X [0x1340137f1d401d7f013f017f2a3f2a7f1042107f343f347f1f421f7f1c401c7f0441047f1a421a7f1e421e7f023f027f0341037f] 6 9 8388608 (.S [0x2625242321201f1e1b1106020183c1413f2f2e2d2c2b2a2928272625242321201f1e1b12110307037f413f3b2f2e2d2c2b2a292827262524231b040302010a077f,0x2a2928271b121181412f2e2d2c2b121107060102017f21201f1e1211070682413f2f2e2d2c2b2625242321201f1e010203413f3b2f2e2d2c2b2a2928278303027f,0x2b1207040386c1abaaa9a8a7a39e84830606027fc12f2ead2d2c2baa2aa929a828a7279b9291878684833f017f9287843f037f2b2a29282787863f027f3f2f2e2d2c2b812b017f,0x842d037f06042a3f2a7f2b2827231f1e840407047fbfa7a39e918407067f2b8141027f41aaa9a8a7a31207027f2b8741067f2f41047f8641077faf2fae2ea7a39e9b91878441037faaa9a8a7a31106418606037f,0x2e2c2b27231e01412f7faf2fae2ead2dac2cab2baa2aa929a828a727a626a323a121a0209f1f9e1e9b929141047f41121107047f21201f1e121107842e0441047f073b2b7f873b037f,0x1f28247f422d24231f1e012b287f42282724231f1e1b060201ab2b2e2b7f1102a0022025207f2529207fab2f2c7f2520012c297f2f29272523201e1b012e2c7f2c2b29252001ae2b27231e012e2f2e7f,0xac2cab2b92872727237fa32d287fc1afaeadacaba828a79287231e7f412f2e2d2c2b2827239e1e421e7fc1bf918221207fc1bfa19182201f7f9e421f7f42413f212011029f42021f241f7fa442287f,0xc1bfaa9b92918786828129287f411b2f2c7fac2f2b7fc1bfaaa99b92918786828128277f2f1b2e2b7fafaead2dac9b92120706022b277f3f2d2c2b2a29281211060201a7c1afaead27237f,0x812a027f91412a7f921b027fa6413f7fbf11037f41262112030191811111027f923f067f26211b129111863f027fc1923f077fada687078682013f2a7f1b12110702aac1bf3f9b92918786068281012a2a297f,0x92411b7f123f1b7f923f117fbf11027f0221117f0226217f8226117f9b3f2d7f21112a267f411b2d127f26219b1b922d2a7f3f2a26211b12412d7fc19b922d2c7fad9b922c2b7f263f117fc1aa9b12117f912a017f26922a027f]) (.X [0x908d8c8988868382810b0a7f231e0a403e35313023221e1d1c1a191813100f0e0d0c0b09088ac2beb8b7b6b5b2b1a39e9a999814908f8e8988868281010a0a077f,0xc2c040beb5b4b3b2b1b0a3a2a19e9d9c8886848382810d0c7fc2c0beb5b3b2b1b0a3a29e9d9c93908d8986848382810c0b7fc2c0beb5b2b1b0a3a29e9d9c94930b0a7f,0x4210057f1e423110097fc2b1a3a19e9d9c999810100f7fc2b1a39e9d9c9a98900f0e7f424031231e1d1c1a13100f0c09088e0e0e0a7f1e1d0a037f09080a017f908e140b7f231d300d097f908e8b40400d7f,0x851d0d7f83100c7f851e107f] 8 18 4 (.X [0xd3e357f8d3e097f8517097fc19c10097f413e3130231e1d1c1a178513097f] 47 48 33554432 (.S [0x311d301d7fadabaaa71040401c7f42401a179c32311c301c7f40170d30227f41403f3e27221d1c170d09b041403ebd3dbc3cbb3bba3ab93937363527a21c09850583033031307f,0x1d1a17109c3f3736353231302a27232210091c401c7f3f3e3d3c3b3a3937363534333231302d2b2a271c100d090503c0a39e40401d7f42401a17131005039d32301d7f,0x39ec2c0bfbbbab9b2b1adab1e1e1d7f41403f3d3c3b3a39353231a7090503301d7f37363531a79789301c7fc2bfbeb5b2b1b0aaa7a39e9a1d1c7f1d1c42323123221e9c1c107f,0x10400d7f2730277f0d09401e7f3e35a29c97311d7fbf3e2d2b2a2723a2229a10090503401d7fc1c0bebbbab9b5adaba7938983231e7f8d30097f413f3d3c3b3a3935322d2b272322059e1e057f,0xa7a29d9c8d050331311e7f41403f3e3d3c3b3a393532b131a30d0503421e7f3e3531227f1a421a7fc1bfa39e1e9d9a97938342107f3f231e90c2bf10100d7f423f3e353433323122400d7f,0xa73f317f8d321e7f22403e7f18141a197f1918149a1d1a401a7f403e35343331227fbe3d3c3b3a399a090503401e7f3d3c39350503311d7f3f3e3d3c3935270503b1c0bfbe3d3c3b3a393532311e7f,0x17932305133e137fa3232293053e177f973e1e7f973e317f2342137fb09c97938d853e097f3e312342177fbe421d7fa39d979342097f89421a7f423e1a9793851e097f42231e1c1a1793831d097f9e3e357f9e97351d7f3e35311c7f,0x35b18d3e307f373630beb08d3e3e357fb7b63e1c7f3e3736351c7f9c35227fbeb0a3a29e9c8d35177fb517057f85351e7fbdbcb91e17831d057f0d3e357f851d137f351e31057f850531177f3531231e177fa317137f97131e931e137f,0x3b3a390335237fc1bf38377fc141bfb83837367fb637357f3f3f347fb7b635307f3d3cbb3bba3ab939a38303351e7fbf3434337fbfb433327fbfb4b332317fb434b333b232310d7f3433220d7f223e0d7fa20d3e317f37363e307f,0x1498141819187fc1bf3f2a297fc1bfaa29287fc1bfaaa928277fc1bf3fbab9832d2c7fc1bfbdb9ad832c2b7f413f3d3c2d2c03ab2b2b277f3f3b3a392d2b2a292803a7c1bbbab9adab832727237f,0x3ca7279e1e9d41037fbd3dbc3cbbbab9b8acaba79e9d8303412d7fc1bdbc9d2d2a7f413d3c2d3f2a7f342d2a26bf3f3f387f3f3f2a7f413d3c2d271e830312037f0392031214127f1203941418147f,0x1e413b7fbab941387f3b3c1e7fc141bc3c3a393b387fb83b347f3b38b43434267f413a3c1e7f399e3c1d7f263f347f9e1e9d3c2b7fab3c2c7f3b3a39382bbc3b39382c2b1e1d3c3d3c7f3c392c2b1e1d413d7fbd3dbc41037f,0x1d39277f9d391e7f271eb9271e393a397f39271e3b3a7f3a3927413b7f]) (.X [0x3f3f347fbf9186823434337fbfb8b4aa91868233327fbfb8b4b3aa91868232317fbf3fb838b737b63635b434b333b232aa2aa42423918682023131307f] 1 5 2097152 (.S [0x1d1ca2401c2223227f40221c24237f4023221c25247f402423221c26257f40252423221c3f267f4026252423221cbfc0a6a5a4a3a23f3f027f403f2625242322823f26252423220206027f,0x1d401c7f409d401d221d7f409c1c2240a2221c7f]) (.X [0x14061486b494110606027f] 5 16 4 (.X [0x3f342a2928278211067f] 1 16 4194304 (.S [0xb5aaa7231e7f3f383736352a27239ebfb8b7b6aa2a1e1e1d7f9d1e1c7f362423a222221c7f221e1d9c1c401c7f1cc04040177fc017167fc09716157fc0979615147f40171615941414117f149194141111027f,0xb5aaa9868228277f2a2928273f027f2a2928273f067f383736352a2928270602bf3f3f267fbf2a8226257fa526247fbfb8b7aa2aa626a52524237fa324227f3f2a29280602a72727237fbfb8b7b6231e7f,0xa538337f373635333125243f387f023f267f38370234267f2625b40602343f347fb838b737b636b535b434b333b131a5a48682023f2a7fbf3fb7b6b58606822a297fbfb6b5aa868229287fbf28277f,0x234067f8234267f2638027fa638377fa637257fa6a537247fa437367fa436237fa4a336317f31b137367fa336357fa3312423b137363135317f3123b53536357f3537367fb623227f363531242538377fa538347f]) (.X [0x2a29282726252423221f1e1d1cbf3f3f027f823f117f] 28 33 16 (.S [0x24271c7fbfaaa4a229287fbfaaa9a228277f3f2a292824a7a4a29c2727237fbf3fa79c231e7f9e3f1f7f9e1f1d7f9c231d7f3f27239e1e421e7f9e421d7f42403f2a262524231f1e9d4240262524239c1d221d7f,0x2224237fa4a3221c7f9c241d7f2423221d9c1c401c7f9c401d7f23221d1c25247f2423221d1c26257f252423221d1c3f267fa6a5a4a29d3f2a7fbf3fa5a4a22a297f]) (.S [0x2324227f232225247f24232226257f252423223f267fa6a5a4a33f2a7fbf3fa5a42a297fbfaaa429287fa32a287fbfaaa9a328277f3f2a2928a72727227f3f2726252423a2bf3fa722221d7f]))) (.S [0x3f383736352940177f9e1d401d7f9d40137f979340097f3f383736352a291c1309c04040177f931d177fc0b8b7b6b5a99d9c17167fc0b7b6b5a99d1d9c971716157f9516147f1615941414117f14911111067f,0xbfa625247fbfa6a524237fbfa6a5a423227f3f38373635312a2926252423a222221c7f353127239e1e1e1d7fbfb8b7b6b5aaa99e1d1d1c7f3f38373635302a292723221e1d179c1c401c7f,0x40b838b737b636b535b030a9a29d9c3f2a7faa3f297fbfb829287fb6b5a92a287f2a29271c7fbfb8b5aaa928277f3f382a2928a79c2727237fb5a7231e7f40383736352a2928271cbf3f3f267fbf26257f,0x9e31221eb1409e1e3135317f313023221e1d17b54030221d1c173536357f403530221d1c1737367f40363530221d1c1738377fa29d9c9738297f403736353029221d1c173f387fc03f2a7f,0x9c30237f3023351c7f9c35177f3540177fc097351c7fc0409c35227f9c35307f171d1c7fc0351e7f179d1d301d7f35b523227fa235317f231d1cb0231d1c3035307f9e40317f])))) (.S [0x84838281400d7f908e8d8c8b898840137fc242bfb8b7a1a09486811a177fc2bfb8b7a1a09a868117137f424021201a17100e0d0c0b0193c2bfb8b7908e8d8c8b8886811313097f,0x211918140f0a0601421a7fbfa19e9d9c9a1a9998948f8a868142107f3f211e1d1c90c2bfa19c868110100d7f0e0b0c097f410e0c0b080403020140097f42c13f219c1c108988400d7f,0x928781201f7fc1bfa1a098949287811f1e7f413f312b2723019ec2bfaba1a09f9492811e1e1d7fc2bfa1a09f9e811d1c7f423f2221201f1e1d019c1c401c7fb88a86811a0f7f3f38421a7f,0x1e42317f410e0b0403020109087fbfa6a59492878124237fbf3faba6a5a494928123227f3f2625242301a29222221c7fbfaba79287231e7fc1bf9a9998949287812121207fc1bfa1999894201f7f,0x8125247fbfb8b798948a8136357f41413b7fc1bf94928382813b3a7fc1bfbb94928382813a397f413f3b3a1412030201b93939357f3f393837361401b5b99894813535317f3935b19831311e7f,0x382d2c2b2a2912070603940e1418147fb88681180a7f140a983f3821140a06011819187f3f382118140a06011a197fbf9a9998948a8138377fbfb89998948a8137367fbfa694928725247f,0x8382812c2b7f413f2d2c12030201ab2b2b277f2b2a2928a7ab2727237f2625218614077f413f2a2926252112077f87123b07030192413f3b2d2c2b2a29262503011214413b9414127f,0x3ba626a12198189414813f387f413898013f017f3b3801bf073f3f267fbf878126257f3f3f2a7fbf3f8782812a2a297fa92a287faaa928277f0804c1aaa641412d7fc1bf3f928382812d2c7fc1bfad922c2b7f,0x218281413b7fc182813b037fc107037fc18804037f413b2d12037f12080783c188840303027fc1bbad88848302017fa63b387f2d2a211814120e0b08070604030281413b2d2a2621181412013f017f,0x812a027f8721017f1801a107012126217f21072a267f01aa2621022a2d2a7f86810e0b7f8e0b087f8e0e8b0b08047f088841047f012d2a7f2d140712017f2a41077f14860606017f82812d037f2a2621030201412d7fadaaa6a1413b7f,0x86180a7f180a14067f86140e7f940e017f14180e7f940e18017f8114077f180721017f012a217f])))⟩
noncomputable def E7 : Ct := ⟨6, 6, 100, 0x7d7c6f6e6d6c6b676664636261605f5e5d5a5857565554535251504f4e4d4c4b4a4948474645444341403f3e3d3c3b3a3937363534333231302f2e2a29282726252221201f1e1d1c1b1a191817161514131211100f0e0d0c0b0a09080706050403020100, 0xf8dfe5fffffbfeffc7e7ffffffff, 0x7fbffffeb7f767ffbfffff7ffee7, (.X [0x3564357f4563457f0463047f4363437f0363037f3664367f] 2 7 2097152 (.X [0x342e2c2a292821201f15141312111007020183e363464544434241403f3e3d3a37363534333231302e2c2a29282421201f1c1b1a1918170a0982810308037f,0x103027fe4c646c545c444bdbab5b4b3acaaa9a4a1a09f9c989594939291908f8e8d89848263037fe3d20364635e524c48464544434241403f3e3d3a3736358308037f,0xb004037fb5baa99ca89f013c3b3a37363529281f1c81643736351f1c1211100f0e0d0c09070102017f645e4845413a37363534292821201f1c1211100f0e0d0c0903027f,0xa1a09f9e9d9c9b95939291908f8e8d8c858109047f643736353421201f1e1d1c1b1a191815131211100f0e0d0c0b0a09844645440463047fbec1bfb1c2b2c0c304037f,0xc1bfbebcbbb7b6ae9b9795938f8e8c888783828110100d7fe4c6c5c4bfbebcbbbab7b6b5aea1a09f95939291908a8782810d097fe4c6c5c4bcbbbab7b6b5b4a709047f,0xbfbebdbcbbbab7b6b5aca19f928f8c8988878483828111107f3e3b353a642120111064615e4846413e3d3b3a36352e2c21201312110f0e90e4dec6c5c4c2100d7f,0x3a3564110a7f3d353a64120f7f2a070102100f7f3e3a356421110e7f643635212010047f643b3a3635212010097fe4c8c1bebdbbbab6b58e8d8c8a8988878483828112117fe4c8c4c2c111107f,0x3736331514931313107f825e107fbdba08037f443d3a35348245037f838245047f4563027fc107037f8d8e36357f8b6464127f97889b61107f070201100e7f424191464493924563107f92919063087fb6bbbcb704017f8a36117f,0x3e3d3b3a36353332312e2c2a29232221201f1d1c1b18e46464147fe415137f8e8a3b137f3b36140b7f3e3b36140f7fe464e3c5c4c2bfbebcbbb714137f9413644442413f3e3c3b9336137f,0x229217f0228207f8b35127fe364107f0245347fe11f117f0852417f3564357f36646346454441e464367f] 3 98 8 (.S [0x151413110f0e0d0963457fe4c646c545c444c343c242c141c040bf3fbe3ebd3dbc3cbb3bba3ab737b636b53534b3b2b1b0acaaa9a4a1a09f9c988f8e8d8963047f,0x151413111044427fc24442413f3e3c3b373615141303c46446413e3d3b3a36352c2921201413110f0e0d094445447f644442413f3e3d3c3b3a373635332c292163457f,0x373c377f403736353221201f1c1815141311100d093f3c7f433c3b3a3736353229272421201f1c1b15141311100d45423f7f3f3e3d3c3b3a3736352c2a292721201f44427f,0xd413e7f64613e3d3b3a36352e2c2a292721201f15131211100702c1334144417fbbbab6b5433f7fc1bebcb7b645427f21201f1c1815141311100d09b715141311100d093c377f,0xa09363b367f64615e5c543635343332312e201f1c1815131211100f0e0d0b0a093e3b7f64615e5c433b3a36353433323129272421201f1c1b15131211100f0e413e7f,0xb8a898464367fe43664454443423c373332312e2c2a2921201f1d1c1b181715131211100f0e0d0b0a09b6615e5c544c483332312e15131211100f0e0d0b3b367f,0x615e5c544c481211100f0e0d0c0b0a0908070402013564357fe3e1dedcd4ccc8c6c5c4c1bebdbab535b3b2b1aeacaaa9a1a09f9d9c989212918f0f8e8d8b64367f,0x2bde4e3c5c4b4a7a4a19f9c9b98908f8a898883033d3d3a7fe3e1c5c4bdaaa1a09f9892908a888783823a357fc6c5c4ba35634c484645443d3a2a27030201b56364357f,0x1e1c1b18100d0c090807030221207f635e2a201f1c1b18100e0d0c0908070403021164217fe3482191908e8d8c8a8988878483828164127f3a3d403f3e1b080703bd3d037f,0x4544413d363532312a2118890908041f1c7fe38d9c1f6345443231241e1d1c1b180d0c0908049f413c3b3632312e291e1d1b0c080703021f201f7f633c32291f21207f,0x2a271f1b18097f4342413e3c3b3231b54342413e3c3b32311b171536357f8984180f0a09080704029864634544413d3a363534312a2721200f840402181c187f64631f1c7f,0x643a3635218c1e1d1f0d7fe3c5c0bfaa9b82c43e3d7f64363534211f1a198218047fc5a09f9c98908d898437367f643c3b3a3635342721201e1d1b881c097f413d3c3b3a353418097f,0xc242c1b232313d3a7fba433231413d7fe4bcb48d89813b357fe3bcaeaa9b82403f7f848c3b8c899b3e351f7fe4a9a7a4a1a09f908d073e3a7fc3c2c1be3eb2b13a357fe3c5c0bbaa9b823f3e7f,0x615e353403171b177f4342402a170807039b612a271b1f1b7fc3a9a7a49f908d3f3e7fc3b2a7a49f3e3d7f63452a93100944417fe4c3c2b2ac080702c4413d7f43424132bd3ec3433d3a7f,0x615e3517087fe38489211f7fdedc331e8d8483210e7f643a35211e200e7f1d8e8e8a200d7fa9a7a4403f7f4132313e3a7fe363be1564357f888782643d037fe3848c8c89641f7f871b177f1b17615e08079717087f,0x445427fe36345acaaa7a49b848343427fc2ac43417faa90413d7f1a1917037f8388341b7f483512107f6345403c7f9f3f3e207fa1a03e357f4d4c3d0302c8b44848357f3d3a4163097f0d0981643b7f9f8d893c3b7f93908d3e367f,0x858319047f85848319097f643a351e1d0a7f198a1d097f8a891d0d7f93903f377f1f1c18087f3b3e3c3b1f0d7f930d443e7f4d4c4d0302cc83034c4c487f3b3e361f7faa9042417fbfbc63427f2c244363437f632a27951045427f,0x3d3a348e8d8c350f7f645e5c45443d3a35342a210f7f8f89210e7f8f21127f15bd953d3a7f953a357fb1b264417f949545377f35341e0b7f898584831a0a7f1a8b1e0a7f456330137fe3c530047f83851a197f8d8a891e0e7f8430197f,0x9b1288350c7f8c888735017f3a34908c350d7f8d8835097fb4b509047f8884341c7f8834177f8437187f9135127fbb433f7fa7413a7f8998371c7f3c8d9c371f7f893f37201f7f3f3721207fa13f3e7f953e3d7fb48f2a187f3a340f0d7fdedc4544640f7f,0x903c3b7f903b357f953e367f8c8c271f7f3f3b3e0d7f454463137f930d453f7f3c3f1f0d7f3e3f630d7fbe63457f368d3b097faaa443047f3c3b63097f0963413b7fbb2a63437f272443407f402a27c34343427f3e4241277fa7413d7fbe45417f4144277f8887351b7f,0x3448027f87340b7f88641f7f3d48107f2443407f343d2a7f09453c7f0442377f903c377f9333057f85331a7f03432c7f8e3a357f912c217f8e8c340f7f345c0c7f545c35347f5c64357f03023d357f354c037f2463407f8320107f0444367f8a20097fae643e7f95443e7f484d027f824d4c7f3b64107f,0x903e3b7fb7b609047f093c377f893c3b7f8c340d7f903d357f903c0d7f8d3c097f0807023d3a7f3588873a027f823a037f8734097f1363337f94450f7fbbbf100d7f903b1f7f3454077f8364447f2940027f88873d097f893d2a7fa9a7402a7fb49c89402a1b7f401b432a7faa43427f,0xa7403f7fa73f3e7f9137107f103c377f103f3c7f10423f7f3c363b107f3f3b3e107f10413e7f83351b7f02640f7f210f8264037f8364357fb7b6100d7fb7b60d097f0d3c377f3c363b0d7f0d3f3c7f888734097f87340c7f838234087f34120c087f0c35347f6364217f023d347f27423f7f,0x3b2e3e107f3e2e41107f45184564357f638f0444357fe3c6c535b3980f0e8464447fe4464144107fe446424145107f444513107f139345447f939044157f449345157f9545147f9445337f9433137f03201f7f0321207f24402e7f2ea41b40277f,0x1f9864637fe335988464457fe4450e7f0e46457f46640e7fe446117f882e107f0d36317f8d36107f903d0f7f0f443d7f91460e7f6364357f0d33317fe44645630e7f63458d330e7f0e44337f9144107f9144377f0d3c327fc6b711107f378d3c107f103f3c7f10423f7f368d3b107f,0x1864357f3d03631f7f212064637f101164037f3b3231908c88878303820281640d7f208d64097f0302645e7fa1a0630e7f615e212091908d8c88878303820281640e7fde208e640a7f218a8964047fbd35b364637f,0x870783038202340f7fde3492918e8d88088707830382028101350f7f8f350b7f10641f7f0d3b347f83331a7f3231631f7fb1b263047f32311a047f84831a097f091e1a7f891e0d7f0d211e7f8d21097f8921047f8b8a8935047f180463357f,0xb5340d097f0803025e357f8883825e347fde8d898808870783038202340e7fe13a34918d88080783038202013a350e7fde3d3a8e350a7f8d8a8988873a127f3a080735127fbdaa8e8d898808340f7f,0x3332c7f0344337f0c64097f08643a7f3d1f0d10077f8710037f3a61087f3482350d7fb2b10d037f0e0d64017f3d311f1864087f3d2e2c291f180d64027f33b131ae2e2c1f100d8c8887828164037f64442c11037f1135037fba8861357f,0xa42e1f7f2e98311f7fb2b11f037f340a3d077f271c1f1b7fbdae1f027f3d3a02873d3a0708077fbdb2b1ae9b87821f087fb11f070218087f2e181f087f9f2e297fae29027f022c297f82893a357f82b2b13a0d7f8d3a0e7f8e0d017f89270c7f822c037f,0x89201f7fba980a097f9f8a0a09077f073a097f893a2a7f893a277f0935277fba1c0d7f1c240d7f1c0da42427247f9c3a277f2a0734097f8987340d7f07640d7f272e247f351c2a277f3a3527aa2a2e2a7f983a317f9c3a327f9c321f7fa71c1b7fbaba07027faaa72e1f7f,0x63643d7fbd3d63217fbd631f7fe4a1219f631c7f9c1c633a7f3a211f9c64637fe4633a7fe43a187fe33d3a217fa13a1c7f631c18453a7f45643a7fba63207fba180a7fe49c45187fe4a121a0209f9c63187f634535187f3a9818350a7f8a35207f8a20097f]) (.S [0x2164237fa164207fe46423227f6423a222221f7fe4a1201f7f642221209fe464a21f1f1c7fe4a29f1c187f64221f1c981818047f0463187f])) (.X [0xa2a1a09f9594939291908b8a898785840c0c087fe4e0d2d1d0c9bcbbbab9b8b6b5b4a9a8a7a6a3a2a1a09f9d9c9b1b17169594939291908e8d8c0c07858408037f,0x4745443a3935342c2b2a2928272621201f1e1d1c181211100f0e0d0b0a0905048ce4e0dbd9d7d4d2d1d0cdc9c0bebcbbbab8b6b5adacabaaa9a8a7a30c087f,0x948f898483880e0d7fe4dedcd7d4d0cdc9c7c1bebbbab9b6b5b4acaba9a8a3a2a1a09e9d949392918f8e8a85830d0c7f393426281d2120271c0d0c63605e5b8c0c087f,0x3521201f101c0c037fd9d8d71211100d087fe4ded2d1d0cdc9c7c6c5c2c1bfbebcbbb9b8b7b684830f0e7fe4dcd4d1d0cdc9c7c2c1bfbebcbbb9b7b6b4aca9a19e9c0e0d7f,0xa19f949289848311107f64625c5754504d4946413e3d3b3a3635312c2b292823222120141312110e0a0590dddc10100c7fd9d8d71f1c087f3513201d0d097f351e13201d0d047f,0x6421110a7f3b493a36642322212810097fe4dfd2d1d0cdc9c6c5c4c2c1bfbebcbbb6b5aba08a89848312117fe4dfdcd4d1d0cdc9c4c2c1bfbebcbbb6b5b1acaaa9a711107f,0x417167f8417037f89140e7fd710087f9420127f39470f0b7fdddc1f0c7f146411057f969b52037f866464127fd9d8d71f087f96879b50037f39341e0e0a7fdedc931c0e7fd989841b0c7f366435120b7f36642322211410047f3b36293514110a7f,0x883a397f8835347f8a3c397f8a37347f8829267f8b3b397f8b49477f8636127fab5f127fa45e0d7fe21f137f9f13107f] 33 95 2034688 (.X [0xb060227f] 30 83 2093248 (.X [0x5750541f7f] 3 8 2097152 (.X [0x8f8b8a88868363047fe3046357545251504f4e4d4b4a49464544434241403f3e3c3b3837360b0a06058463464544434241403f3e3c3b383736170b0a830409047f,0xe0d098303424363037fc1d0d1c4c6c510047fd2d1d0cdc9c60606057fd1d0cdc9860505047fe4d7d4d2d1d0cfcecdcbcac9c3c2c1c0bfbebcbbb8b7b69795949392919063047f,0x4363437fd2d10a037f0a830a04037fcdd0d10d047f908d50037f8b8a63097fc9cdd0d109047f91908e8d51037f0b83d1d0cdc90b09037f92948f91938e8952037f890364543836351514131211100f8363037f,0x8c41037f8b52097f0343417f] 2 98 8 (.S [0x3564357f4135e4c1b56464367f64b664363b367f64363e3b7f643b36413e7f643e3d3b3a3635c1643d3a354142417f64413d3a3543427f6442413d3a3563437fe4c343c242c141bd3dba3ab53563037f,0x41bdc1413d3d3a7fc1bd3a357f413d3ab54164357f]) (.S [0x209f1f1f1b7fd7d4d2d1d0cdc60b0a7f1f9b9f1b1b177f1f1b971717037fd7d4d1d0cd8b0a097f5754504d360b0a63097fe464403e3c3b3836179594939291908f8c8b0b8a0a89098863037f,0xbc833e3b7fbbb79594933e367f635251504e4d4a494342413e3b06b61514133664367f6362504d4943413e3c3b3837361514130c0803e46464217fe421207fe4201f7fa01f64219f211f7f,0xbcbbb7b68343d0be43427fe3d2d0cdc9c3bebbb68342417f635251454443423f3c37150c03c1c6c5c4bfbcb7959493919041413e7fe3d2d1d0504dc6c5c4c3c2c1413e3b7f,0xa060552517f51504e4d4a494241403f3e3b38373614120f0b0663527fe4d252d151d050cfcecdcbcac9c5c1c0bfbebcbbb8b7b663437f6403c3e363d1cecdcac9bf43427f,0x3b361514131211100f0d0c090603504d7f64544e4d493e3b36151413121110d04e1211100f0e0d0b0a0906055051507fbcb763427f504f4d49413e3b3612110f0e0b52517f,0x4d4a1514131211100f0d0c0b0908060349367f3b36c964635754524eb6361514131211100f0d0c0b09080603494d497fbfbebcbbb7b651417fc9bb514d7f6463525149bb504d7f,0xf8d0d8c0c8b0b8909880886060364367fe44e4d367f4e503e7fc6c5c4c1bebc141310643b7f63525103503b7f64504d14131003493b7f4241403843037f63524e034d3b7fe464635251504e49367f,0xd0a09059363524544413b383715100d0c0908031314137f63624645443837139111100d0c09080364147f413b36147fe3e2d0b8b79515941493139212911190108f64367f,0x504d49468646060b067f504d4946060f0b7f504d49460b06120f7f504d49460f0b0664127fe3110c7f0c13117f50c64114117fe36350c646c545c444413b0d0c09081346454411100e9313107f,0x510c03503e7f03423c7fbbb652417f9345447f4513c44444417fb7833b367f9446067fc1bfbbb7b652427f1164417fd00d087fd00e057f5085050a057f50050e0a7f500a05110e7fe314117f41140e0a0513117fd0c1100c7f500908100d7f1564417f,0x6352034b387f62b84b377fb74b3c7f624b4f3c7fb84f377f6352514f4e4b4a377fb74a367fb7b64a3b7f63514f034e3c7f4abc4e3b7fbcbbb7b64e3e7f03403e7f4052037fbcb74f3f7f4fc0523f7f524f513f7f4ebf513e7f4563137f928f8b50067f,0xc9570b7f57544d49500b7f8b500a7f8a50097f0b504d7f8b500f7f8f8a500e7f8e89500d7f8f50127f928e50117f918d50107f8b49067f8364637f8c3e037fe463507f03413e7f3e640c7f3641037f9003413b7f8b4d067f8354507f6352510350367f918a50057fe4bbb663417f,0x4e52367f3663527fe336037f0349367f88490c7fcdc90c0b7f490b540c7f498c54087f8c8854037f8c3c037f630c03513c7fbc513b7f3b52517f3b63527fe3493b037f54493b368c4d037f4957087f8c834d3e7f4d543e7f4d3e03d4490c085457547fd4570b7f,0xe237137fe4c9383795940363137f639541137f9341117f6395939141147f1446417f9141107f9446137f464145137f8c3c387f8c38037f3863137f63130c0352387fb852377f635251377fb751367f6352034f387fb84f377f6352514f4e377fb74e367f3652517f,0xe44d037fcd630c7f0c03634d7fcd63147fe46494148c63087f8c880863497f490c8364637fe463377fe36337147f9437157f1563377f9563427f9542417f8364637f8364137f151464377f641462377f95423c7fe315643c7fbc64627fe23c387fbc3c380c7fe28c38137f,0x63644d7f])) (.X [0x9493100d7fe4dbd4d3bfbebcbbbab8b7b6b5a8a3a2a1a09f95949392908a0d097fd318047fe4d3bcbbbab8b7b6b5a8a7a3a2a1a09f1f9d9c1c189594939290108d0d09047f,0x3c3b3a38363528232221201f1e1d1c1b18e46464147fe464c5c4c1bebbb614137f6444413e3b36232114931313107fd31c097fd38e1f0d7fe4dbd7c2c1bfbebcbbb7b6a3a295100d7f,0x3664367f3564634544434241403f3e3de464357f] 27 30 33554432 (.X [0x63535251504544434241403f3e3d3c3b3a352a272421201e840403181c187f63595857535251504544434241403f3e3d352aa421209b98181089090804031f1c7f,0x35271f18097f646353d252d151d0504544434241403f3e3d3c3b3a3837363521201f1e198318047fd7d8d989881c187f1c185b59585754535251500c0b090804039818047f,0x908c45047f0c100d5b447f908c5b097f83881f187f3521201f1b7f9291908f8e8d8a63047fb6b7bcd7d4b5b8d8db0d097f643c3b383736352827211d201c097f635b585754443e3c3b38373618097f,0x8d3b367f0d543e7f8d3f047f100d57417f9057097f8d3a357f9042047f1c58517f0d58427fb5241f7f0d5b457f0353457f831c087f841e1c7f8353047fd0d21c187f] 3 98 268435456 (.S [0x1c220c7f8c22107f1c10a21c100c2223227f908c23137f221c13100c64237fa3a2938c64217fa164207fe4a1201f7f8c64107fe4a1a01f0c7f64211f10201c0c7fe464a3a2a1a08c1c087f21201c18087f8818037f0363187f988363047f]) (.X [0x95404443630c7fe4c545c444c343c242c141c040bf3fbe3ebd3dbc3cbb3bba3a38b737b636b535aaa7a4a19f9c98951592129111908f0f8e0e8d8c8a0a8963047f,0x8d3b097f8d3a357f8d3c377f4363437f4563457f41424463107f443e3b63097fb6b5b7b80d097fb6b5b7b809047f908d8c8345047f42413f3e44630d7f42413e630c7f] 67 68 2147483648 (.S [0x10c1454144417f6445403f3e3d3c3a383736352a292721201f15121044427f634241403f3e3c3b38373615140cc4645e41403e3d3b3a3836352921201412110b4445447f,0x1f1e1c1b141211100f0e0d0b0a09083e3b7f645e45433b3a3836352921201f1e1b141211100f0e0d0c4164403e3d3c3b3a3836352a292721201f141211c1413e7f,0x3373c377f644340383736211c1b1512100f0d0a083f3c7f64433c3a38373629211b1512100f0d423f7fbfbcb7b645427fbd63447f43403f3c3b357f645e574543403f38363521203e3b7f,0x2221201f1e1d1c1b18141211100f0e0b0a03b65e574840141211100f0e0d0b0a090403363b367fbdbab6433f7f2a21201f1d1c1815100f0a03b715100f0d0a043c377f,0xc0b0a0908040364217fe3ded7c8c5c4c3c0bdbcbbbab8b535a8a1a09f9e9d9c989212918f0f8e8d8b0b8a898464367f4436646345444342403f3c38372a28b636147f,0x8a8988848364127f454342403837291f1e1c1b0f0d0c0908040321207f434241403f3e3c3b381b36357f3c3b3521127f635e4543403828201f1d9c1c1b981812110f0e0d64217f,0xe4e3d7c4c3c2c13fbe3ebdaaa1a09f98903a357f63484544434241403f3e3d3c3b3a2a272403b5635e5748100d0b0a090804033564357f9c28207fe33c3b3591908d64127f,0xbd643a7fde888421117f3ca99e3b127f5e12100d0b09643b7fe4e3c5c3c0b8a7a4a19c9b9892908a88833c3b7fe4e3dec5c4c3c0bcb8a7a4a1a09f9e9c9b9892908d8b8a8988833b357f,0x431d0e0d0c090804039f434241403e3b38373628221d1b0c08031f201f7f504cc84848357faaa1a09f9d9c988f8d8a848338377fe3c5b8aaa09f9d9c98908f8d848337367f,0x59525150434241403e3d3c3b3a28181c087fd9d7d2d1d01888831c0c7f2a21201f087f403e1c18831f0c7f3c3b3a2a29282721201f1b087f380d1f1d7f2a089b2a271b1f6345449f1f1b7f,0x4241403f3e3c08bde363d7c443c242c141bca9a1a09f9c9890883d3d3a7f595251504342413c3b38362a27241f1c18037fd1d02a278318087f288a20097f89201f7f9852087fd9d7180c7f,0xb5aaa9a7a4a19f9c988c0c88834343427fe3d9c5c343c0aaa7a4a09f9c98908c8a888342417fc1bebab5a9a1a008423d7f63452a27241f1c18100c44417fc1443d7fc43d57bd3e3d7f,0x57bcb5aaa09f90413d7f1c1863407fbf2a201f1895108c0a45427f6442413fbc3c3735150f0e0a63457fc5bf2a2724211f1863437f6338291c180c0843407f40382a27c3e3bfbeba43427f,0x9c221f7f288f8e200d7f3e430c7faa9859037f8359527f8352517fd7d2988351507f52511803d050504c7f50ccd04c4c487faaa9403f7fc0aaa9a19c90843f3e7fa9a19f9c908d3e3a7fc0bfbaaa9f883e3d7f1c0d0c04443e7f,0xa423c7f454437157faa59087f88200d7f8a380d7f8a88290e7f0f64457f645e45b838210f7f8f21207f8a841e0e7f291e8f200e7f8e201f7f8a88280d7f3e3b38373628208e1f0d7f9f903e367f9f3e357f8e29217fa19c90043f377f1c04453f7fa13f357f,0x9f41357f3f3c37107f90370d7f95450c7fe4631f7f4463117faa9c98381f7fa13c127fa143387f9c36227fa09f41367f643b3529211e0b7f8b1e0a7f382928211e1d0a7f282519047f8419097f198a1d097f8a891d0d7f4298371f7f383c0a7f3c640a7f9857517f3c42187f,0x2827097f3c3b8927087f0828277f0829287fd93e3c3b2940087f88402a7f842a037f5940380803432a7f5943422a7faa42417fa042377f883e0c7f3b44097f88400c7fa7a4903b1f7fe4a144357f643521201f047fa1423f7fa1a042357f9f3b367fba573d7fa041357f,0x8464357f413d3aaa8435187f1c18573d7f94440b7f1c18573a7fbdba57357f3a3564577f98350b7fd744640b7f644435210b7f8b210a7fb83821200a7f8a20097f89201f7f891f087f08201f7f0821207f8b573b7f8b3b297f8b290a7f8a29287f8a28097f083c217f893b277f,0x9c40387faa59387fd938037f453c3b383643037f83431f7f9f43387faa9f9c9838047f8438377f38361f037f38361c037f1c1f04037f38371f1c20047f3c3b27037f8327047f0428277f282021047f3c3b2724037f8324047f28272425047f84251e7f211e64047f,0x9f43427f9f42417f9f41207f2042417fa042217f2143427fa143357fa1433a7fbab5a7a49f98432a7faa43407f40592a7fd940187f98401c7f9c403f7f033b367f833b087f08903e3b7f903b097f59d938187f593843187f43403742187f9c3d3a7f423c41187f9f9c3a187faa3a357f,0x103f3c7f9163447f9144107f443f42107f45640f7f903c3b7f3f3b3e107f423e41107fe444424145107f9045157f951545447f0d3b367f0d3e3b7f959044147fc5e364357f983c377f6364357f18433c7f8d5e1c7f5e0d241c7f5e1c0da42427247f2443277fa7a498431f7f,0x9f9ce463187f9c1c98643d7f9863357fbdba3a3564187fbd351f9864637fe4630f7f8f63457f8f450e7f0f0e5e457f8e450d7fc55e447fde440d7fc45e3b7fde3b0d7f443b360d7f8d36037f8e8d45037f45363c037f833c187f350f64637fe463117f3c63187fe33c107f,0x3a64637fba631f7fe4631c7f]) (.S [0xb53d3a7f3d3ab53564357fb53564367f64b6363b367f3b3e367f3b36413e7f3a35bd3d413d7f3e3d3b36c13d4142417f413d43427f42413d63437fc3c2c163457f41c5e363c24545447f]))) (.S [0x2164207fa1a064237fe46423227f6423a222221f7fe4a3a1201f7f64232221209fe464a3a21f1f1c7f]))) (.S [0x5251504342413e3631140c080354207f62e05d5cda595756555251504342413e3c3b383736b3323130ab23a09d9c999816151391908e8d0c8a8908078403541f7f,0x905d157f151f107fabaaa79d999836217f524062117f9190621f7fe4b6abaaa79d9c9998888321207fe4acaaa7a19c98201f7faaa79c98231f7f2a271c101f077f642c2b2821201d199f649b1f1f0c7fa05c547f,0x5c413e361454107f0e0a0520147f131f1c7f403f3e3c3b362f1454097f9c8413107f9856107f5c56413e36141362107f905d1f7fbe10077f3e3c3b361f1d7f5c41403e311454117f5660107fddd6d1be60557fe0551f7f9c381f7f,0x504d49434241403f3b363231302f2d1b14130c0803e4ab9d9c999888836464217f9c983c1f7fe08436107fc0bfbeaf1c077f96271f7fab998e36207f9c98281f7fdf5c107fcdbebbb65a547f8d8414107f,0xd2d1d0cecdc3c2c1beadabaaa398938984833b367f635251504e4d49434241403f3e3c3b2d2b2a270403b6aba09f9d991413366463625d5c5957545251e464367f,0x322f2a271c180c09080403c1e3e05cdbda5750c4c0bfb3afadacabaaa8a7a09f9d9c999891908e8a89858441413e7fe0938e3e367fe0bebc413b7fb39c98641f7fe3e0da3b367f,0x8445447f634504c44444417fe3ddbfbebcbbb6b2b0a09f9c988c8988848343427fe3d2d0c3bebbb6b0ada09f9c988c89888442417f4241635d5b5a5251444342403f3c33c141037f,0x968c880363037f64605251504e4d49141311100e0d0c0a0908050403e3c06363437fbc50417fe3dad2d1c3c2bc9d9c9889843e3b7fa349367fbf57417fb350427fc0bfafad503e7f6363457fe36345447f,0x98561f7f85642b7f9c2b1f7f0445407f9c983b1f7fbfbc63427f3f2f371c7f9c371f7f9c983b237f9c40387fad423e7fa32a277f2736237fa798361f7fb252437fd060547fab64547fbebb1c137f0343407f91908e8d8a89858464147f5d5243307f0463047f9b9763037f,0x504131302c2b2a19110c0a09080504201d7f635c525150c343c242c14131301d190c0a0908050464207fb3a09f9d9c9991908e8d8a898464547fbe51417f643f3e2f54187f1856407f,0x4241333231301c1b19180c09080403641f7f9b881d0c7fe3d2d12b200c7f5241315c117f915c207f635041850519057f63412b28190a7f8a195a0a0805996341312c2b2805191d197f635251201d7f,0x605f5d5c59575251504342413e333231302c2b2a1918100804031f1c7f2a271f1b7fe360d9d7d2d1d0c3c2c1b2b1b02a279b181088831f0c7f635d5c595752515043641f7f,0xd1d0c1b1b01d1c7f605b5a0d09049863605957525150434241403f3e3c3b333231302f2c2b2a28270d0403181c187fd2d1d0c3c2c1b2b1b02a279d9919831c087f9c631f7f,0x115f5c7fdc5f5d7f31308e8a411d7f8932187fc15b507fdbda403f3cb32facaba78d8950187fd2d1d089832a187fd2d1d0c1b0605d7fe0df415d107fe0df905d1c7f524359097f5003590d7f41311c197f1b8d0c8959187fd21d1c7f,0x160318097fda57187f91311d7f412c2b280a057f63412c050e0a7f632c0a05110e7f630e0a0564117f6360332c2b090504100d7fe333918e0e0d8a0a89098505840464107fe4e3100c7f524131ab5c117f5c5f2b7f,0x1d1b17160409047f6360332c2b2805040d097faba8a752187f8942187fe09f8c8930187f423231302c2b41187f415b5a7fab5c1f7fe3110a7fa0301d7f63605a524342403f3e3c3b3631302f271f1b1718097f,0xa8a7a09f9d9b9897969493888303aa63047fe4e09063097f635251504e4d494342403f3e3c3b31302c2b28844342403f3e3c3b36333231302f2c2b2a2827201f09047f,0x130d0983403c3b302c2b2a271b1709050363037f428c8843037fe4c2c1bfbebcbbb60c080363437fe4d2d1d0cecdc9c343c2c040bf3fbebc3cbbb6b3b2b1b0afacab63047f,0xb163187f2a279bc9a31b1b177f49231b971717037f515a187fd1cdc1bfbe5a507fd230097f309863097f8451507facaba841057f0550417fdab3acabaaa798858450097fe3d2d0b030acab09037f8903641f18148305037f,0x3341337fb3aaa741187f4263527fbfbe5a417fb32b2841317fda5aacaba841197fdac1ac19187fe332317fe4d0c131307f64504131b0aa3030187fb3b2abaaa8a71931187f6341403f323130abaaa8a752187f1863527f,0xd00d037f4063507f8327187fabaaa751047f8c30037f1863037fab60417fe051504e4d41403f3e3c3b2fabaaa8a7a09f9d1b16149163527f6350332c7facabaaa751337fe3d1d033187f632b2a2718b3512c2b41337f,0x18573f7f544d3f3e185a577fd7d4cdbfbe5a507f64544e4d49403f3e3b362d2c2b2a2716141307d0605a4e2c2b2a27201d1c185051507f511b1652507fc1bfbebcbbafad52427f9c500d7f,0x1d9190412a7fa78c4d2a7f63e04d413b3130acaba7a01d1c9b1b168c0c080703502a7f504d3b2d2a7f603b2723201f1b11100caa634131302d032a502a7fabaaa750187faaa740187f98403f7f,0x3cac2c502c7f63271f20117f63602728207f203128117f63603120112b287fa73b2b7f605c282720110cab5c2b502b7f633e3c412c7fbb8c2b2b2a7f633e3b312f27412b7fe0a09f302a7f3130ac2cab2ba7a0412a7f,0x9140277fc027167f509d88271b7f601003271f7f63524ea7034d3b7f64635249bb3b36141303504d7fe0499f9d3b277fc99b9627237fe09f900363277f6360403b31231f1d1c1b16100c0807032a277fdc3e2b7f,0x9190631f7fe3bbb01f037f8c882a077f9d3e1c7f57503edc5c5c1c7f633e3c3b411d7f9d411c7f5c413e9d501c7f872a277f9131277f8c884d277f03271f7f9b8c49277fe04d494131a09d1d9c1c9b8c0c08070350277fa750407f,0xe4646350141349367fb64d3b7f64504d0c493b7f3c3b361bc964b63614138c494d497f8c2b2a7f8c2a087f631b0c0350497fe050207f605030207fe0a0301f7f403141117f9141107f8c2b277f2041307fa09141277f1063417fbbe3601f7f,0x1163407f8c8840037f632f2d14130c080352407f62c0afad523f7f6352513f7f4d54407f4d40d45457547f8c60107f90601f7fbcbb4e3e7f4ebf513e7f6352514e503e7f50573e7f503e5c577f4d57087fe2d0cdc0bf9414931364367f,0xbebb63417faf63327fb663417f884d407f0843407f6352034e3c7fbc4e3b7fe4949363317f8c2d137f3b640c7f6352503b7fbebb52417f03423c7fe314107f9014137fe3c0b113117f1110936340310c031314137f6340312d130c0364147faf63407f,0x2f64147fe3af643f7fe314037fbf64627f2f64147faf642d7fe42d147f643faf942f2f2d7f642f14adaf2d2d2b7fab2b2d0c7f0c402d7fbf62407fe28c40137f6449c01413037fe4c940b69463137f139363037f0c43407f83491b7fe463507f0c302d7fb663507f,0xcd64497fe449037f83493c7f3c63497f3c52037fd2c93c3b7fbc3c3b1d7fbc1d633b7f9d3c3b7f63521d503b7f3b60507fbb600c7f60cd4dc93b630c7f0c8364637fbc523e7fbc3e2c7f522c9d1d633e7f52be633b7fbcbb63367f4963037fe4c9b663147f94632f7f,0x4d64087fcd880864637fe3644d7fe36364497f])) (.S [0x2364147f2314e46464217fe423227fe46414137fe49413107fe464a323141322107fe421207fe46423a12120107f2060107fa01060227f])))⟩
noncomputable def E8 : Ct := ⟨1, 6, 88, 0x7d7c73726b6a686564625f5e5d5b5a595857565554535251504f4e4d4c4b4a4948474645444241403f3e3d3c3b3a39382f2e272625242322201f1e1d1c1b1a1918171615131211100f0e0d0c0b0a09080706050403020100, 0xd34effffff7ff00c0fdffefffff, 0xfebfcff31fffbcffffdff61fe610, (.X [0x457047f0155017f1d561d7f0255027f2956297f0f560f7f2c582c7f2a562a7f2058207f0357037f4857487f2b582b7f] 7 11 8388608 (.S [0x170d0c0807825855201f1e0d010203027fbb3bba3a8887848257037f5857553b3a201f1e07020183d757553b3a201f1e1b170d0308037f57553b3a370d87040382020c087f,0x13100d0908843b3a0457047f0857377fd8d59309087f810c027fd5170c08027fd757d5970d89848208077fd507037f57170d0c0908040387d8d7d5a09f9e8d8c0c8483070258201f1e8207027f,0xd812117fd89211107f5814931313107f5813121190d89310100d7fd89e93900d097fd89e9b93908d09047f37ba373a3b3a7f3a37573b7fbbba3ab7373b57047f585755371307030204581e1b178408047f,0x9e582c7f5855201f1eac2c312c7f31342c7f312c37347f34312cb7373a377f2c582c7f9b978455037f978355017f55201f1e178158201f1e170102017fa09f9e8d0c077f552c201f1ed85858127f5858147fd85814137f,0x821e017f8782811e0c7f8c871e0d7fd51e097f551e17097fd51e17047f0904975504171b177f178909041e1b7f1b170d0c09049e550c0702011e1f1e7f551e0c070201201f7f551f1e0c07020158207fd5a09f582c7f,0x1e55027fd5821e047f841e077fd51e017f]) (.X [0x9c9493928f8e8783820d0c7f302f201d251c1b100d0c563d302f2b2a2925201d1c1b12100f0e0d098cd8cecdccc5c4c3b0ab23a01a94939290898782010c0c087f,0x14130e097f2a201d100c037fd8d656d4d3d2cbbdbcb0afabaaa98a87858483820f0f0e7fd8d6bdb0afabaaa99d94928f8988878483820e0d7fd8d6bdb7b0afabaaa9a09d0d0c7f,0x5858127f8414117f582010097f302b120b7f2b58201310047fd8b0abaaa912117fd8b0abaaa994928411107f5837302b2a2920141312119010100c7f56560f7fd6120e7f851d0e7f2f2a0e0a7f1d1c0d097f2a580f0b7f2a580f067f,0x8a322f7f841d0d7f] 6 7 256 (.S [0x5582550207027f8255017f55810107017f5502018755010708077f]) (.X [0x29282723201d1c1b1a1918171615d68656560b7fd6d1d0cfcbbca9850b0a7fd6a98b8483820a097fd6b7a999988b8a838209087fd7d64fa9a79998978b0b8a0a8909848208077f,0x86290b7f85560a7f2056067f8b201d7f2a562a7f582956297f561809047f561708037f061d0b56553c36332f2e2ad6561d7f] 7 21 4 (.X [0xc4c437f0c4d447f8a55087f831a087f074f297f874f087fcccdc5ce0c087f3332313057087f57554f4e4d4c4533323130291a8316087f] 40 41 8388608 (.S [0x8f3c297fd5d4d3d2bdbcb6b3af9d1d9c1c9b1b9a1a8f0f8e0e56297f8b295654535251504f4b3d1d1c1b1a0f0e0b0aa9d6554b3dbc3c36332fa828a7279695292a297f,0x1a18150c08071c1b7f554e45443d3633321b1a150c0908071d1c7f553d3c36331c1b1a15561d7fcecbc58c898887851d0e7f0e561d7fd5555453524b3d2f2a1d8a8785848382560f7f,0xce333231301b17871a087f4e45444342361716150807039a554e4544434236333231301715071a1b1a7f2f292a0f7f9a3d1c7fcec5c4c38988871b0c7f554e454443363332311c1b7f,0x215027f55333231302f070295151a157f8a1c097f8418097f1c181b097f891b087f56333231302f2a1a077f278317087f1a0716077f4e454443423d0796554e454443423d36333231302f0703161a167f,0x2afd6d5a9a8a79c968a8783822f2f2a7f554b3d3c2f2827060302aa5551504f4b0b0a070603022a562a7fa93d2a7f3d562a7f55333231302f2a0715077f55333231302f2a822a027f,0xd5c5c49643427f5545444316c242423d7f554b454241403f3e291606050403bdd63d3d2a7fd5b3b2a7968887838231307fd5b3b2b1968783302f7f302f5533323130282707af2f027f,0x820255337f36332716d55555417f8a2f1c7fd5a7968a8887838233327fd5b3a7968887838232317f5555457fd59645447fd541407fd5c1403f7fd5c1c03f3e7fd5c1c0bf3e3d7fa8a71c0a562f7fd68f2f297fd5c59644437f,0xaaa98b504f7fcf504e7f8a0a8808078355027f364e167f4b3c540f7f8f54537fd48f53527f54530fd252524e7f52504f16ced2b6964e4e457f524e361655457fce4ec5b6a72796168a0a88088707830355337f,0x9d4b2a7f2a514b7f4b063d2a7f8f4b3d7fcb8685848303563d7fd6aa8f3d297f8a27097f8a8927087f8417087fa78408037f270a0855037f56553d1716037f8316077f160387830707027f553d45167f9645367f4b3c510b7faaa98b51507fd151504f7f,0x8427037f278417037f4b562a7fd69d3c2a7f3c562a7fd63c297fd63c4b297f29514b7f0b4b3c7fa98b4b0f7fcbbca8a7858483560a7fcbbc850f0a7f560f290a7f4b3c0f0a7f0a2f0f7f2f292a0a7f4b562a7f4b05560f7f8a2a297f2a29560a7f8a561c7fd63c4b2a7f,0x86561d7f1d4b067f9d4b3c7f9d3c0b7f9d864b2a7f4b8b3c2a7f9d3c0f7f2a1d0f0b563c7fbc0f057fbc9d0b057fbc3c1d0f0b56057f8556287fd68528047f8428187f8418177f562827047fd627037f]) (.X [0xcac9c8c7c4c3b7b6b5b4978482302b7f57554a494847444337363534300402abd5c8c7c4c3b7b6b5b4adac822b2b2a7f56d5c4c3b6b5b4312fad2dac2cab2b822a297f,0x55c8c7c4c3b7b6b5b4b2b18281302f7f5544433635343231300201af2f2f297f3635322d2c7fd5c4822cad2c2b7f5546433d363534312fa95546433d880887072956297fd7d5302b7f,0x3434307fd541407fd5c1403f7fd5c1c03f3e7fd5c1c0bf3e3d7f5541403f3ebd3d3d297f5555337f314629177fd5828133327fd5c8c53b3a38b63635b333828132317fd7d5cac9c8c7c497848281b231307fd5302f7f,0x821d197f8130027f821a167fc31b17027f1956181716075619181716870707027f562c1d1b1a191817161508078237353430023655027f574746443736353429150402d55555417f] 1 84 8 (.X [0x3435347f574a494847443b3a3817040235317f5746453734b131302c290436357f5747464437353431302c29043255367fb737b636b535b43433b232b131b030ac2c848155027f,0xc8bbb938377f4857493a3837574a4948473b3a393835b7d7cac9bbba3737347f48474336b2b1023734307fb734574a494847463b3a383729b4574a49453b3a32302935347f,0xa943347fd7ac44357f310457047f4a4948474644430403d757573b7f3b3a34317fd757b5b4b13b3a7f574a483b1704ba3a3a377f0155307fb5b148387fb65757397f48474937307fb5b1b957387f48450236327fd7ca38377f,0x3147467fb149307fb049477fb1b047327f3248477fb248317fb148307f9743297f304a487fc44a357f4857487fb646357f0357037fb146437fb143307fb546377f31434a047fb5b14a3a7fc3b14a347fb4b04a377fb5b4b0b14a367f4a57367f17043a317fc357347f] 0 1 64 (.S [0x978447467f574a4948474436351704c6d757cac9c497844646437fd7cac9c6978443317f3144437fb1ac44327f3245447fb245337fc533027f8233327f8232317f8231307fc533027fb0b1b2b30133323130810102017f,0xb548347fb448457f344a497fb445327f3248457fb44a3a7f1784170457047fb8b535b131573b7f49c747c44438b53534b1313a574a7fcac9bb3bba9717840457487f4536353432c8d797844848477fd7cac8b647467f,0xc7b657447fd757c74744317fb1442c7f4431ac2c582c7f2cd85858207fd8201f7fd8a01f1e7f58201f9ed8581e1e1b7fd89e1b177f581e1b971717047fb449467fc4b157357fc457467f57c4b446357fb546367f3647467f474648367fb648357f,0xb84a497fc938347f493448387f49384a487f38574a7fc8b84a477fca47367f36574a7fb83657477f]) (.S [0x218177f171615080219187f18171615080256197f9998979582561d7f8217037fd656981d1c7f9c9795821d1b7f9d9c95821b1a7f1d1c1b9a95821a1a167fd6569a1716037f1603561a1716830303027f830302017f,0x16951515027f0217157f15820217167f8217087f16150818177f])) (.S [0x159a151a1b1a7f1a151c1b7f1b1a151d1c7f1c1b1a15561d7f9d9c9b9a56197fd619187fd656991918177f9718167f989716157f561d1c1b1a181716951515027f0255157f]))) (.S [0x1e1d1c1b1918179ad8b1b0aeadaba9a2a1a09e999897951a1a167f5856333231302f2e2d2c2b232221201e1d1c1b1a0196d6d5b3b2b1b0afa3191817811616087f,0x2b2221201f1e141312029dd8d656b0abaaa9989796951d1d1c7fd8d6b0abaaa99d9796951c1b7fd8d6b1b0abaaa9a59d9c999896951b1a7f231a56302b2a2925209a1a177f,0xa2a194938f8b8988848320201d7f5534302f2e2d2c2b2a120f0602a95855120f0b06022956297fd5a9299b9a999897958b0b8909880886040382021d5855309d561d7f,0x2c231a161508011718177f5533322e2d231b1a1716150908011819187f55332e231b1a181716150b09080156197f9a2d227f2da29a2222217fa29a21207f99952a1d7fd69f9e99581d7fd858201d7f,0xd8d5b4aeadac95822b2b2a7fd8d5b4b0aeadacab92822a297f9997968f2b1d7f58201f9e1e1e1a7f3332312e2d2c2b251d1b0197d5b3b2b1a5a31b811717087f553332312e2d18177f,0xa59524237f31981b177f881b167f3d333231302f2625241715a3952323167f928f290b7f2e2d1a177f97251b7fd5ae979695822d2c7fd5aead979695822c2b7fd5b499958f8b302b7f302b55343002ab2b027f,0xb3b2a396958231307fd8d555b4b3b2b1969582302f7f585534333231301502afd62f2f297f8818097fd5979695822e2e2d7f302a190b7fd8a01f1e7f952f267fbdaf9526257fbdafa69525247fbdafa624237f,0x358147f8f56127f56191d127f56302a291d190b0658127f302ba912580f7f5739383714130803d8d79414931392908f8d8b89888684835858207f57060403a0d820201f7f3434307fbd562f7fd531307f,0x2b2a8f29190b060f120f7f0b562a7f5555017f55810115017f5536353332312e820215027f55333231020195553332312e011516157f553332312e150117167f5739383713100d09080458147f,0x3837040d097f5739383709080403100d7f573938370d0908040313107f100d09049357393837100d090804031314137fbd190f7fbd1d19560f7f8656297f3d298629060b067f30060f3d308f0f0b7f,0x1555337fb636b535b3ae2e951555027f363502d5025555337fd5a396958233327fd5b3a396958232317f2e55027fbd06057fbd8605047fb9b8b78357047f573d393837060584573938370409047f57390d097f,0x1818087f081b187f881b0d7f8d0d08037f0d08830357037f830357397f9826257f9825177f9725237f9723167f1633237f9633157f952e15ae2e332e7f2e55337f8339387fb90357387fd7b98338377f57393803b73737347f37b43435347f3536347f3555367f,0x1d30127f92300f7f9d8f30297fa992302a7f9d302b7f9d2b0f7fb0302a0b7f928b2a0f7fb0302b2a9d290f7f8f29067f0656297f86563d7fd63d197f993d267fa618269819187f]))))⟩
noncomputable def E9 : Ct := ⟨1, 6, 99, 0x7d7c73726d6a68656462605f5e5d5a595857565554535251504f4e4d4b4a4948474645434241403f3e3d3c3b3a39383736333231302f2e2d2b2a292827262524232221201f1e1d1c1b1a1918171615131211100f0e0d0c0b0a09080706050403020100, 0x2535e7ffefefffcfefffffefffff, 0xffbbeff31fffc8ffffffffdffe9f, (.X [0x3f603f7f5060507f1961197f0260027f3763377f3661367f0160017f3561357f1d611d7f2063207f3863387f0362037f0462047f] 6 7 256 (.S [0x7820260027f8260017f60810107017f020187010708077f]) (.X [0x8b8a8685838209087fe2e1de5e5ddc5cdb5b5ad5bcbbb7b6b5afaeaaa8a7a6a5a09f9e9d9c9b999897959291908f0f8e0e8d0d0c8b0b8a0a89098685848208077f,0xdad9bab9b6b598858483820b0a7fe3e1d9c4b9b6b5b3a09d99979695928f8b868483820a097fe3e1dcd9c3b7b6b5b0aeaba6a2a1a09f9d9c9998969593928f8e09087f,0xdd15087f120f0b057f8496975c0a7f5e5c5b0e09037f98978483820f0a7f35201d61190a057f36635935610b067f5d5c5b0e0c0d08027f3563610e18191c09047f3561191e1b18170d08037fe3e1dcdb0b0a7f,0x831d197f831c187f8420197f0659577f8563617f84130a7f84120b7f825a077f61610b7f838437357f848536357f858639357f211f1c047fdedb16097fde15087f] 12 13 4096 (.S [0x3820207027f070c027f02830308037f080c037f080703028c07020c0d0c7f0c07020e0d7f]) (.X [0x3938373635333231302f2e2d2c2b2a2928272625242221201f1e1d1c1b1a1918171615e18c61610f7fe3e161dedddcd8ba9c0f0e7f9b0f0d7fe3e1a2a09d99138f0f0e0d7f,0xb061d611d7f3661367f1c610b7f633561357f1961626047454241403f3e3c3b3ae161197f] 7 21 4 (.X [0x4362077f0a0962607f83891a167f8a8315087f5c55454443355a077f5a5b08077fdad845444342939291908f8e8d8b8a898762087f6260dc5cdb5b5a58d555504e4c4a454443421a15898316087f,0x8b60087f4443450c7f8c8745087f4544435a0c7f8c5a087f0762447f] 6 20 4 (.X [0x605e5d585756d050ce4e4c4a423f3e3d3c3b3a393836820715077f] 56 98 2 (.S [0x5454527fe262d4524f7fe2d4d2d14f4b7f6262477fe26247467f6247c64646447fe2c646c044417fc1443e7fc4c13e397f625452514fcb4b4b397f4a403c3bb84a3863387f3763377f4b44413eb94bca4ab8b73963397f,0x3735403c7f3c3837c04043407f40c3404344437f434045447f44434062457fc545c444c343c062537fd362527fe2d352517f625352d151514e7fd14e4a7f514eca4a4a387f534543e26262557fe2514f7fd5546255d462547f,0x3bb63661367fb63661357f61b5353b357f3635bb353b3c3b7fbb3bb53c387fbcbbb538377f3763387f633b35b7373c377f3c40387f]) (.X [0x993f3a7f993a0b7f8b3a397fe05ccc0b0a060561397f3e3f63617f610f0b633a7f61c5c2c1bfbeba0b0663397f] 27 96 128 (.S [0xc2a1969587821f1c7fe2e08987610b7f6260181716150908070261197f63e2e060c5c242ba3ab53521a0209f1f9e1e9d9b991998979695158b0b8909880887078202611c7f,0x1e8782201d7f20611d7fe3c5c29e22217f161521207fe3e2e0c2bab9b8b736357f626048423b383736b5636260483a393561357f99631c7f632220a1c5c2a09e969521211f7fe363e0c5c4c31f1c7f,0x2956360201f1e1b1516157f6360201f1e15070217167f63626016150807021718177f6362601716150908070219187f9e39237f39a39e2323227f4542a322207fe363e0c5c2a323a222201d7f,0x8744437f626045441e100d0c07c34343407f43c0c340403c7fe0c3c2c03c377f6260454342403c04b7e3e2e0c5c3c2bab9b83737367f1e1b1c097f9d63617f604282160215027f891c187f63609560157f,0x3cbb3b3b357f9e631d7fbe62447f6363227f1e1b17087f090862427fe09e3a3a397fe0ba39387fe0bab938377f6060027fc21211100d6262457fe2e060be9f9e9291908d8c0c870745447fe2e0c59f9e91908d8c44437f,0x37201f1e1b161509080702e060604c7fe0604c4b7fcb4c4a7fcccb4a497fcccbca49487f4c4b4a49c84848357f60603f7fe03f3e7fe0c2bf3e3d7fe0c2bfbe3d3c7fe060c2bfbe3c3b7fbc3b60423f3e3dbb3d3b7f,0x16076261451b160387e3c2a09f9e9b9291908d8c830707027f63201f1e1b15027f6342201f1e1b16151211100d0c890988080760027f8d8c076063626145423f3e3ae060457f,0xe3c5b79e928711107f6337201f13121190e3c51e938710100d7f8d10097fe3b79e1e9b1b92908d09047f631e1b1712100d0984044762047f6147371e1b04e26262037f8362167f8316027f8316077f,0x209f1f9e1e90898763127f1209e36363147fe36314137f6314931313107f45423a1e7f9c0d0c7f1c0d8c0c0c077fbe62427f6245603e7f6261be3e3720090860427fe160157f1eba3a3f3a7f3f603a7fe3c5b79f9e8712117f,0x8049762473704171b177f62e16147371789090807041e1b7f626147451c1b170d0908049e6145421c071e1f1e7f3763097f871f107f45421e1007201f7f451f1e100763207fc5b737a063127f,0x42371e097fc242891e087f881e1c7f1e1c1b087f37881b097f881c0d7fe1898842077f8987611b7fe161423e7f613e371e0745427f61423e371e0762457fc562477fe247047fe19e62177fe2624717047f1e1b17087f0d1e1c7f3717099717097f,0x3761427fc242b761097f89611e7f]) (.X [0xaba9a6a4a19f9e9b9a611c7f] 22 23 4096 (.X [0x302e2b26211f1c908d88878483828118097f6260dedbda5ad858504e4c4a45444342ba3ab939383332302c2b219e9b96169515908d89880887070302011718177f,0x60504e42413b32302c2b29262403029563603b3a393837362c2b29262421201f1e1c1b1a1516157f6360423a3938372c2b2921201f1e151617167fdedbdad8d518097f,0x211f1c18047facb2c28281e018157fcc154c0195ced0824c0116157fb0aeaba99f9c5b187fc2b2b0acab82e017157f504e4c4a07020117167fd0ceccca1e1b87828117087fc2e015639516157f,0x201f1c1b18171615e0868584836060027f605d5c5b5a5855504f4e4d4c4a423f3e3d3c3b3a393837363582350215027f9291908f8e8d8c6060017f605e4a3881170115017f,0x3e3d3c3b8f8e8d8c8b8a898860077f8760157f3f603f7fe3603a7fe2831e177fe2831b177fb9abbf62607f62606361474544434241403f3e3d3c3b3a39383736353332302d2c2b2926e0602c7f,0x164e4a7fe3623f7fdb26097f8d30187fe1dedddcdbdad8d7d63f60077f] 1 6 2097152 (.S [0x160157f8115027f95158160027f8260077f]) (.X [0x6160d0cecc3a3938373635201f1e1c1b1a181716838115027f61553b36351c1817160387e3e1d5d0cecccabfbebdbcbbbab9b8b69c1592918f8e8c83810707027f,0x181716037fd5ccca241a8316027fd5d0ceccca8316077fb63635b561b8b9ba18171607027f5d5c5b5a58d5d0cfce423f3e3d3c3b3a39383736350c0a09088685848360027f8263157f,0x1c1918057fd5302e2b29268518047f6139363521201f1e1c1b191817047fd52d8417037f8f9c91928e58077f63381b181715017f62615e5c5b55504e4c4a45444342371e1c1b1a1916037f,0x6061367fe1580f7fe061077f821c187fb055187fd52e047f821b177f6262037f5060507fe3aba2a09f9c8a0d0c7f5e201f1e1c0d0a8c0c0c077fceca18037f090807017f61393635201f1d18057f] 3 23 4 (.X [0x39363598139212108f0f8e0e0d8a0a09088562047f908d898462177f423635201d191817e26262047f625c5b5a584e4a423936351c18057fe262e05c5b553936351c178518047f,0x120f0e0a62057f8e8a8562187f42396363127fe3e0dcdbdad8c2b912117fe3e0b99211107f6313121190e3e0b99310100d7fe3b993900d097fe3e1b9b6b59c9392908d09047fe363dc5cdb5b62047f,0xd8d7d0cfcc1263397f626042413b3a39383736201f1c18e36363147fe36314137f6314931313107f8608047f9c8f928e5c0a7fe1b9b6b5a09d9c928f8e86b50a057f5c5b5a584239363562057f,0x8563187fdb12097fdbda615c7fe15c0f7f88610a7fd80e0a7fe30a057f8563627f2063207f3763377f5a5839127fda63397f] 1 79 65536 (.S [0x48b63637367f36b73749377f37c937494d497f36c8484d487f494837cd484d4e4d7f4d484f4e7f4e504f7fcf4fce4e50027f]) (.X [0xb6b59c928e855a587f61355a58615d5c5b5a5536351c05d8e3ddd5ccbfbab9b7b65858507f504260587f0315504c7fe08558027f575642414060507fe3e1e0584cbab9b7b6b5958350027f,0x36dd5d5d587f3736634c7fe3e14c157f1c0e5c5a7fe3b9b65c0a7f5c5b5a60507f055c601c0e0a090503dce3e1d5d0cfc2b9b6b5925c5c5b7fe3e1dcd6d0ccc2b6b592855b5a7fe1dcdbd5ccc25a587f,0xb650357f365e557fcf5c507f864c037f355b557fc261587fce5a507f5e5d5edd5d367f] 1 21 4 (.X [0x373661607fdc42057f9c5a0e7f85422e7f852e047f302e2d047f842d037fda0e087f9c8e08037fe1dc5cdb5bd52d0e0a89090886858460037f888360167fe016027f] 2 22 4 (.X [0x125c427f5c60427fda1c087f821f187fdc42057f6361125b427f5b60427f02301f7f8230047f87881c187f888718027f38373661607fe3e1dcdbceca42b9928660057f850260187fd53098868560047fe3e1dcdb9260097f898460177fe017037f,0x4263387f6361395c427f] 58 59 33554432 (.S [0x61b5353b357f3b61357fbbb53561367f61b6363b367f613635bb61353b3c3b7f]) (.X [0x1260427fc2c1c0603f7fc2c14a3e7f1cba5807023a3f3a7f583a07bfe087823f3f3e7fe0cac2bfb7b687823e3d7fe0c2c1bfbeb7b687823d3c7fe060c242c14140bf3fbe3ebd3db687823c3b7f,0x5763397fb958507fd8d7cf3963507fd0cf388263607fe360127fd0c061427fb950427fe14e417fb6403c7f873a027fe3c050417fb6413d7f6361504eca4a403d3642417fb7b6423e7fe363614e4a41403e3d39b83837369260427f,0xb6583a7f0861197f63d83938363a077f633a3938361c077fb939368a871c097f391c61097f1f8988878661027fc2c1c0368261607fcc61587fca61567f9c5c5a7fccca1c615a7fd6cc615b7fe0dbdad8d6ce61507f5863397f3958577f,0x4e50367f4cb6b558377f4ab6b557377f58574e50377f504e0242377fb742367f365c5a7f55504e4241400260367fb65c0a7f8635197f8619087f5c361c0a7f383639077f8163077f4c1961067f633961077fb7b68657397f57b7b6b558397fb9b7583a7f,0x8138077f8738367f86350a7f0a0936357f378a898736027f40504a7fbb4f357f554f4e4ac050357f555058357f4cb558367fced53b367f55504e5a357f55504f5c357fb55c367f4f4e4a0657357f4ab557367f4c4ab55a367f5c5a58575550367f] 52 84 524288 (.S [0x9b63637367f36b73757377fb757357f8936357f5709b53555357f]) (.S [0x163387f4c374c3bb737cc37367fcf8163027fceccca36027f6337361f027f6337361f61027f60ce4ecc4a8261067f8661357fb7ce36357f633715bbe1ca953bcfce3b357f614f4e4a3b373606b53b3555357f,0x9561417fe0c242c141c04061367fb6614c7fe14c377f604241404a367f60424140ca4a4a3b7f614a36154e3b7f61bb4e377f4e4a37367f4e4ab7ce37027f4e4a4f3b7f4f633b7f4241404a604a7fe0c2b74a387fca38017fca60067fb74e357f,0x1561607f951561427fe0609515613b7fbb61407fbb40367f]))) (.S [0x1962177f999762037f8362197fe28303190a7fe219057f0a0503996217190a1d197f62170a9d6219170a1d201d7f621d19170aa09720201f7fa0971f1e7f201f9e1e1e1b7f9e1b177f201f1e1d1b97e2191717037f])) (.S [0x1a9e1a1e1f1e7f1e1a201f7f1f1e1aa020201d7f209d1d1d1c7f9c1d1b7f9d9c1b1a7f201f1e1d1c1b9aa09f9e1a1a167f201f1e24167f9624157f201f1e15a4952424167f24201f1e1a96a41616027f]))) (.S [0xdb97958a85842626187fdcdb8a89841b1b187f63613a2c2b2928262221201f1e1d1c1b019863e05ec2b2b0acaba9a8a61913100f0e0d0b0a890988088382811818047f,0xd593908f8e8d09047f8361097f612c2b2221201f1e1c030118097fd50a047fe363e1e0dcdbc5c4c2b3b2b1b0acab9c958a858429267f6360423231302e2d2c2b291f1e15a6dc26187f,0xdcdb8a1d187fe3dfb712117f815e107fe3b79211107f6337201f13121190e3de938110100d7f8a1e0d7fe3d5b0acaba2a09f9e93908a810d097f852b267fdcdb8a1c097fe1a09f9c30297fdb0e097fe361de09047f,0x2220a1e1deaca09e9b9a958e8a8421211f7fe363e1e0dcdbc5c4c3c2bab3b2acaba2a19d9a958e8a8584821f1c7fe3e0c2bab2acaba8a2a1a09f9e9585841c187f8861187f,0xa461267fe126047fa932317fa9312b7f63615eacae2c2c2b7f61443432312cabe2e1e0dedcdbc5c4c2b4b2ac9e9b97958a2b2b297fe361de9f9c22217f28251e1c047f9561217f1a152163612ca121207f,0xc03c377f626055494745444342403cb7123763377f62615f5e5c5b554947372d2825201e1b17120f0e0d0a090504e36363147fe36314137f6314931313107f6363227f8e221c7faeadab61267f,0x8363617f2063127fe2e060b7b3aba09f9e9b978a89880885848345447fe2e0c7c5b79f9e9b97898885848344437f62604745441e1b17080403c3b74343407f4342c0c340403c7f60c33c377f,0x8a62097f4dc94949377fe262e060d55549c7c5c2ba3a830363377fe337127fb742407fe14762047f63615f5e5c5b554737342e2d292825201f1c0f0b0a090504e2c20a096262457f89888463617f,0x322d2c28251e1d1b1a1715100d0c0802201f7f62605f5e5d45423a302d292825a29f1f9e1e1c1b1a1715100e0d0c0805040263207fe3df5f8f20127fe3e1dc428f8b62097f,0x5e5c5b4745343326251c1b1a18170d0c0a090804039e615c5b45423a3332302e2b2926211c1a150c021e1f1e7f8f8e201c7f5e2c0e0d63227f62605f5e45423a3433201f7f,0x811b097f6045423332302b241a1502019b6362dc5cdb5b4745423a343332302d1f18178a0a890908840403021b1e1b7fde821e0c7f8c1e1c7fde2b8c831c0d7f9b211e7f0d1e62619e1e1c7f,0x89088460037f888360167fe016027f82160296161a167f1e1c1a037f169a3a03021a1b1a7f95611e7f8261247f82241b7fdfde881f107fb0aba9a683821b187f82811b087fdc29a5978a88841f1b7fe3dc2b211f8a881b097f,0x1d1c0a7f2e2d29261f1c151e0a7fe363dc4232302e2b211f8a1e097f011b177f171b02017fdcdb1b178a891e027f3a1e1a027fe3c5c28f08037fe18a842d037fe15edc5c45422d0f8d0d8b0b8a0a60037f,0x8b1d0a7fdcdbda8a1d0e7f63de5edd5d200f7f8a210e7f0e22217fdedd228f84200e7f2221201d1f0e7fe14232302e2d047f302c2b221f0d7fe1dedc45423332302b218e8d881f097f0460457f61dc302b211c0a7f,0xe18a15037f15841e037f831e1c7fe35a3a7fe1583a7fe1dddad83a027f613a42027fe1dedcd588848242037fe161dc428a8545037f88631f7fb0aeaba195611f7f8534197fb419047f8584190a7f615c5b5a1d0b7fdcdbda33191d0a7f,0x824e4d7f504f4e02cd4d4d497fe31b047f302b210a7f8a21047fdedb2b1e7fe047447fe35d3a7fdfdc291e7fe262e060dcdbda8a89858404610b7fde17017fe2dedd9b978a88088404630f7f6329282521201f1c1e047f,0x291f1c170a0905dce3e1d5c7ab5c5c5b7fe3e1dc8a5b5a7fe1dcdb8a5a587fe3a05e5d7f5e20dd5d5d587f615d5c5b5a0ad8dd5858507fd861607fe058027f8258507f5d58d08250504f7fd0824f4e7fd0cf4e4d7f,0xa09f9e9c9b8562047fe262605e554745421e1b17047fe3e0c5c217087f88175e5c550a090804976362474534332d292826251c171b177fb0ab5c097f5bb0ae5c6260302e2bdc5c0a7f,0xd542047fe14233308d8a60047fdbd5c72063627fe0c5c25c097fe342177f605c55454217097fc28a891b087fe0c51b047fc20460457fe3e147047f1762427f60422b1b1762457fe3c747c5c2b4b3b2b0aeada9a8a562047f,0x8961607fe0c561477f615c63477fb0ae61557fb0ae615b7f5b63617f615c0a0555457f5e63227f61de5cdb0a63557fe3636155477fe363e161b0ae0a5b557f6361df5fde5e5c5b4762557fe3e2e1c5b0ae55427fe3e1de42047f,0xa59b1c177fe2b4b3a59b95291e7f9e29267f302b299e26177fe2b4b3b2adacab29a826a51c1f177f6245332da9a69f9c170a7fa91b0a7fb0ab9f9c1b171504600a7f302b295c427f429f9c605c7f5c0a61607f,0x9c62057f5f0d090555307fb0550a7f5533450a7f8555457f0a055c457fae9f9c8a85625c7fe2c55c477f5c62477fdc620a7fe2b3b0ad0a047fa02d1f7fa52e297fe2c2b4b3b2ada59529177f451f602b7f5c0a0561457f9b2b1c7fe2acab1c177f,0x2cab25a20d5e1c7f4225201c625e7f343325a8b3aeac28281f7f892e047fa029047f2e29201f047f302e295f1f7f5fde5e343332ae2d2ca928259c0904621f7fb0aeaba99f34057f34b0aea9a09f62057f,0xb3b2adab2e2e297f892b1f7f3433622e7facaba2225e0d7f5eb01b0d7fb4b3ac2e287f5e0d251b7f1ba5ae2e2528257fb0ad20047f33323060097f2e2529257fb4b3b2b0aeada5291f7f2962427f3089600d7f602b251c0d7fac5e1c7f,0xdec5c2b4b29795892b1b7f34b32b219795301b7fc2b333a09b979530297fe1b3a9a097302d7fe12d0a7f300a622d7fe189322e7fb232b0ac2cab342e7f623317ad33302d2e2d7f3332302c2baeb42e297f,0xa22c217f2c61217fe1dea12c2b7f2b342c7f0430207f3042047fb42b177f5eb017422b7fc22b157f15322b7f2b1561327fb2aba161097fb2ac8961337fe18933307fe1b089330a7f61b38a3333307f2b45427fe1150a7f610a30157f2b34327f89211b7fc23430177f,0x205e047fa05e227fa25e2c7f]))) (.S [0x8a89888785848382610f7fe0c848bf3fbb3bba3ab6369d8f0f8e8c61197f60483f3b270f0e0c0a0605040399e1c8bfbbbab61919187fe161c8bbb636a79d1d1c991918177f,0x3f9b9a3c367fe0bfbebdb69a87823c3b7fc8613b7f603f3e3d3c0702bbe1e09b9a9987823b3b367f60483f3c3b0602b660480a0706023661367f36860619067f8a1d197fba1d0f7fe0603a1d610f7f,0x3a1c1b1a1716150e0c0a0807050302611d7fbf603e7f18611d7fe04c4b7fe0cc4b4a7fe0cccb4a497fe0cccbca49487f604d4c4b4a491905c84848367fe0bf9c9b9a87823e3d7fe0bfbe9b9a87823d3c7f,0x1817161509080703029a603f3e3a171507021a1b1a7f1a1c187f603f3e3a1a1916150c0807021c1b7f603f3e3a1b1a191716150c0a080703021d1c7f8c888783821d0e7f603f611d7f,0x82024f4e7fce4f4d7f4f4ecd4d4d487f9a87823f3e7f98271d7f6058504f4e3f3e3a820215027f600295151a157f821a077f851d0a7f871a167f993a1c7f951b167f871b087f1c1b1a087f608318170316037f0796601c1b03161a167f,0x5860507fd8583a1b1a158c0c8a0a890988080760027f6158503f3b3a1b1a1916150a09080705040302e060604c7f3a858460027fba070260603f7f831c1a7f6060507f8258507fe082504f7fe0d0504f4e7f,0x891a087f073f3a7fe03f3a1689881a077f1b1a160387bfba9b9a8c830707027f9c5c0a7f1c0a0908dce15c5c5b7fe1dc5b5a7fe1dcdb5a587f615c5b5ad8e15858507f3a1b1a15027f3ab6361a07603f7fd061607f,0xb6858483190a7f89615c7fe1895c0a7f615c36191c0a7fdc188a1c087f881c037f831c177f9b3a077f871b0c7f9b0c087f178c08037fe1990c8a0a890908858460037f61601c19181716037fe08316077f891b1a7f601c1b18171a087f,0x9b603a7fe1ba3a9b60197fe01b097f601b61097fe08961047f616019047fe08419037f0327197f8327067f86271d7f861d057fe01d898461057f8561487fe1483b7f8327187f8318087f6160481d19057f1d858419067fe1c89b3b197f60483b0636197fe0190a7f,0x60613b7fbb3b601b7f])))) (.S [0x159a151a1b1a7f1a151c1b7f1b1a151d1c7f1c1b1a15611d7f9d9c9b9a61197fe119187fe19918177fe1999817167fe199989716157f611d1c1b1a19181716951515077f])) (.S [0x19189ab59e9998951a1a167f613f3e3d3c3b3a392a282725242322201f1e1c1b1a0196e1e0c545c444c343c2bfbebdbcbbafaaa8a7a5a41917878382811616087f,0xe161c2c1b59897951d1d1c7f97261b7fc2c1979620201f7fc1a097961f1e7f201f9e961e1e1a7fe1c1b5a59d999796951c1b7fe1b5a6a49d9c9998961b1a7f1b1a613526251e1d1c1b9a1a157f,0x1716090719187f302625241c1b1817160a0988080761197fe0c2b535b2b1b0af999897958b0b8a0a8909880887078202611d7f9b611c7f6042413231302f23222007029d1d027f,0xa69997962f2f2a7f39a39796952323227fe0c2c1b2b1af99979587822a207fa397969522207f60424132312f2a02a0e0c2c1b2b1a3a295878220201d7fe060888782610b7f25241b19187f,0x702bb953b3b357f3b3a39383736b53561357f99302f7fb1af42327fb1b0af41327f614241b2e1e0c2b0aaa7823232317fe1e0c2c1b2aaa782312f7f604241323130161502afe1a9a8a72f2a7f,0x2a28a4239515888707020117167fa4178718167fe0c5c2bfa9a8979695823e3d7fe0c5c2bfbeb7a8979695823d3c7fe0c5c3c2bfbebd9695873c3b7f3c3b60423f3e3d3c15bb3b027f,0x115017f87190a7f8761187fba60603f7fe0aaa8a79695823f3e7f9539237f603c2a0715077f603f3e3c302f2a272507020195603f3e3c3a392f2a2725231c1b011516157f60423f3e3c3a392f17167f,0x41bf3fbe3ebc3cba3ab737b2b1afaa2aa71c1b17969515080760027f6261424132312f1716080702e06060017f6042413f3e3c3a37826117160215027f43423d377f608160017f,0x8316027f241916077f16076127241c1b191817160387bca7a49c9b97830707027f4516423e7f31302f2a292642417f6261413eb73732312f2a2760427f611708027f1c1b1715027fe161c242c160027f,0x162828257f41302815a599982525177f981b177f26251b97a6a525a4241717087f831b177f1b1716037f8718097fa419177fe13e283f167f603f3a167fb0afaaa9a641317f1615ba163a3f3a7f613a2a1615603f7fe142027f,0x4343407f43c0c340403c7fba39387fbab938377fe060c3c03c377f6043403cb7bab9b83737367fbab9b8b736357fa7873c2a7fa62f297fe1c242c141bebca62a297fe1c1bcafaa29287f613c302f2a29a8c1b028257f,0xa6422a7fe13e167f3e45167fe19926187f9826177fe199982424177fe12624999825177f9725167f96251a7f272f157faa412f7f07603c7f8760167f9660157f953f3a7f953a397f9724187f272662427fc262457fe29645447fe2c544437f444362454416c343167f,0x871c197fc2bf3fbe95152a277f423f3e2a61277fe10727197f2761077fe1c227267fe1c1a726257fb0af2726197f9926257fb025187f8724177fe1a7a699981825247f61272625191817a42424167fa530287f3e073c277fe1aaa742327f,0x161b037f831b077f07241b7f8724177fa41796031b077f871b187f071c187f1c1b15077f1c1b25157f2530157fa530267f2641307fa6412f7faf412a7faa413e7f2a423e7faa423f7fbf2a157f152f2a7f3ea6412a7f413f422a7f]))))⟩
noncomputable def E10 : Ct := ⟨6, 6, 84, 0x7d7c6f6562605f5d5a5857565554535251504f4e4d4c4b4a4948474644434241403f3e3d3c3b3a39383734302f2e2a2928232221201f1e1d1c1b1a1918171614131211100f0e0d0c0b0a09080706050403020100, 0x8025a5ffffdfff91c70fffdfffff, 0xffbfeeb21ff629efbeffbf3f7e31, (.X [0x2e542e7f2054207f0453047f0353037f2f542f7f] 2 7 2097152 (.X [0x302f2e2d2c2927262321201f1e1514131211100702018353513f3e3d3c3b3a393837333231302f2e2d2c2b2a2927262321201f1e1b19170b0a09820308037f,0x103027fd4bf3fbe3ebd3db7b3b2aeadacaba9a7a09f9e9b99979594939291908f8e8d89878685848153037fcb035453514b45413f3e3d3c3b3a3938373332318308037f,0xb9aabc04037fb3a69f9e013635343331302f2623211f1e8131302f23211f1e11100d0102017f5451413e3a3331302f2e2d262321201f1e1211100f0d0c0b0a0903027f,0x9f9e9c9b9a9594939291908f8e8d8509047f5431302f2e2d2c2321201f1e1c1b1a1918171514131211100f0e0d0908843d043f3e53047fb4b6a1b5b104017fb8babb04037f,0x141312110f90d4bebdbbbab8b4afa19594938f8c8887838210100d7fd4bebdb8b7b4b3afaea1a09f9e9594939291908a87820d097fd4bebdb4b3b2afaeada1a009047f,0x2f2e2054110e7fd4bab8b7b4b3afae8e8c8a8883828d12117fd4bdbab8b7b4b3afaea0928c88838211107f373834332f2e54201f1110543a383734332f2e21201f90100d7f,0x81100d7f810d097f8109047f8109037fb3b708037f3337120f7f3d37332e2c823e037f83823e047fafb0a304017f8f8b862e127f8f8b865454127f33342f2e54110a7f542f2e21201f10047f5434332f201210097f373334110e7f,0x2f2e2221201f1e1c1b1a1917d45454147f0f10027f3e3b3a933d949253107fd310077f8f8b34147f8f8b862f147fd454bebdbab8b4b1afa114137f543d3b3a383534302f1514931313107f8111107f,0x8e38137f02332e7f8f38147f0226207f8b33127f852f117f023e2d7f91d453107f9153017f084b3a7f2e542e7f2f54533f3e3d3c3b3a3837363433d4542f7f] 3 82 8 (.S [0x5533e7fd4bf3fbe3ebd3dbc3cbb3bba3ab939b838b737b636b535b434b333b232b131b030af2fae2ead2d2cabaaa9a7a3a1a09f9e9b99978f8e8d89868553047f,0x1312110f0e0d3a387f54383734332f2e27201f1e15141312111002ba3e3a3d3a7f3b3a382f15141303bd543f3a3837332f2eab201413110f0e3d3e3d7f3e13110e0d533d7f,0x45413e3c3b363515141312110f0e0d0b0a0906052f342f7f54513e3c3b2f2e201f1e1715141312110f0e0d0b0a0938347f373d3b7f543e3c3b34332f2e201f1e15143a387f,0xb7b6b4b3ae2ea09f9e9c9b99979212918f0f8e8d8b0b8a89860684542f7f543e3d3c3b36353130201f1e1c1b19181715141312110f0e0d0b0a090605af51342f7f,0x3d1c1b1a170d0908049e3a38342f1c1a0803021e1f1e7f531e1d1b1a170d080302201f7f533e1f1e1c1b1a17120f0e0d0908030254207fd3d1c5c1bfbebdbcbbbab8542f7f,0x3171b177f54533e3d3a372f2e27201f17890904031e1b7fae352f7f2d891a087f2e2d2c16087f881608962e2d161a167f3c3b3a37271609089a2e271a1e1a7f5437332e1f1c1e533e9e1e0d7f,0xa3a121933131307fb0312f7f881e177f3d312f147f5433322d201c1b097f513e3733322d271e1b17097f542e2d2c1b188317047f510a0908049754533e3d3a3733322f2e2d27201f84041b177f,0xb838b7a09f9e97908d8b8a888483332e7f5345413f3e3d3c3b3a38373635343332060302ae535145413c3b3a38363412100f0e0d0b0a080604022e542e7fd35331307f,0xd3d1bebdbcbb3bba3ab2ada09f9e9b9a97908f8e8d8b8a89888483033737337f9e382e7fd3b69335347f120e54347fd4d3beb6b5a09f9e97928e342e7fd4d3d1c5bebdbcbbba332e7f,0x10043d3a7f543b3a3734322f2e2d291514130f0e0d09533e7fd3a3959336357f54201e097fd4d3bebdbc3cbbaea79e9b9a1a979088088483023a377f3c3b3a381a080302b7d437337f,0x3127231513533c7fd3a7a39a9593843c3b7fd3bebca79a9390843b3a7f0302372e7f9c29207fd391908e8d8c8a8988838254127fb8533d7fbe201e7fa034127f9e38337fd3b39e38377f533eb8271e1b17933d3a7f,0x3d37322e2d29200f7f8a1d0e7f8c540e7f342b1d8f89200e7f5437342f2e201d1f0e7f1c8e1f0d7fbb3e3d7f9953177fb4af3e3a7f23211413b1133136317f3123151339367f36312315133c397f2795103e3b7f3936533c7f,0x85190a7f858418097f29198b1d0a7f542f2e291d1c0a7f188a1c097f8a891c0d7fd388541e7f8354457f83543d7fa153317fa73c047f832c177f83d445337f95933d2f7f842d1b7f3237297fa336317f373253097f8929207f37322d8e2e0f7f3e3d540f7f543e200f7f,0x9e382f7f8e372e7f53173a347fd49e3a2e7f882d0b7f862e197f8619057f2f1918057f0248417fc18248477fc8c18247467fc8c7c18246457f48474602c54545417f4847464502c1ad41412e7fa1532a7fd3be2a047f2a8518047f2e2d1d0b7fd1190a7f,0x1e342f7f1e38347f1e3a387f02412e7f97341e7f9e342f7f882d2c7f882c037f88832c047f2d41027fd43f2e7f29322d7f933e2a7f9f531e7fd43d2e7f943e317f372927097f9b37277f9b89271a7f273c1a7fa73c3b7fd1540a7f933e317f953e367f37530d7f9536237f9e3a2f7fa93e377faf53387f,0x903d3b7f8e342f7f8e2f0a7f8a2f057f2f53057faf53147f94533e7fd43d3b3e107f53053e2f7faf943e137f93903e157f953e3d7f953e147f933e3d7f3e9593903d147f83542e7f943e0f7f97342f7f02372d7f8237037f822d087f882d097f892d047f9453217fd43e2e7f3d54147f972f1e7f,0x8d3e0e7f0e3f3e7f3f540e7fd43f117fd4532e7f3453177f343e177f53542e7fb43e0e7f913f0e7fd43f3eb4530e7f533e2b0e7f0e3d2b7f53542e7f8e8d02370f7f0f3d377f8e2b0f7f0f3e2b7f3e540f7f53178f3d2e7fd3bfbe2e970f0e0d543d7f913f3d7fd4913d107f,0x8254037f8b2e067f8c888382540d7f378d54097f8251377f5154377f2e53067f8929207f8920177f332e201f8954177fd18a54197f1e533a7fb72e1f1e999754537fd31e970f543e7f0302370d7f0d3d377f8d3d0e7f3d8d370e7f3d373e0d7fd43d373e0e7f,0x8854027f82540f7f510a0937027fd18202370b7f8b8a37297f8b8a29097f093e297f893e327f9b372d7fd12e0a7f29022d0b7f3237097f3334177fb433327f3433b2beb78932322d7fbeb7b2a98b8982022d0f7f322d8a022e0f7f378f2e0b7f0a54377f,0xd49f9b53177f53332e177f2e51177f1b3a377f9b3a1e7f9e9b3a177f1e1b3e3a7f3e1e1b17543a7fba54037f5154177fba8354087fae97510a7f512e17540a7fd18a880854097f89541e7f8ad117097f88540c7fd1519e8a09027f511e8c0a0954027f,0x37541b7f9b371f7f371b531f7f1f9b54537fd353b754337fd433177f]) (.S [0x22a121211e7f1e22217f211e54227fa2a154207fd4201f7fd4a01f1e7f542221201f9ed454a2a11e1e1b7fd4a2a19e1b177f5422211e1b971717047f0453177f])) (.X [0xaea6a5a4a2a1a09f9e9594939291908b8a850c0c087fd4cbcac9c2b6b5b4b1b0afaea6a5a4a2a1a09f9e9d9c9b9a1a169594939291908f8e8d8c0c07858408037f,0x9d9c949392918f8e8b8a85830d0c7f261d25241c1b0d0c53403e322e2d262524201f1e1d1c1b1211100f0e0d0b0a058cd4d0cfcecbcac9c6c2b9b8b6b4af0c087f,0xd0cbcac9c6c2bab8b6b5b4b2b1b0afae8a0f0e7fd4cac9c6c2c0bdbab8b5b4b2b0afaea09d94928984838f880e0d7fd4c9c6c2c0bab8b4b2afaeada5a2a1a09f0d0c7f,0x21201f141312110a9010100c7f830f0d7fd0cf1e087fcf1e1b087f2d1c0d097f14130e097f8f9b8e50087f32401d0e0a7fcbca8416037f89858483120e7f131d1c0f0d047f1211100f0d087f201f1e1c101b0c037fd40f0e7f,0x2f2e542220211f10047fd4d0cbcac9c6c2bebdbab8b4b3afae12117fd4cac9c6c2bdbab8b4b3afaea6a09e9492898411107f1110544946423a3834332f2e2625229010037f,0xd020087f892f2d7f88201d7f8a8b34327f8b320f7f8a42407f929f50087f881f1c7f9e13107f8a1a0c7f841a087f8a140f7f2f5411057f865454127f2f2054110a7f9e858414117f42332e2f54120b7f3442255422211f10097f] 57 58 536870912 (.S [0xaf38347f3834af2f542f7faf542e7f54ae542e332e7f542e37337f54332eb7373a377f342f3a387f3837342fba373a3b3a7f]) (.X [0x534b3b307f0408534b3b357f0c080353163c397f0904080353163c367fd3b8b5b4b0afa8a6a0968c8b8988868584833c3b7fd3cbbe3e3dbc3cb8b4afa896908d8c89888584833b3a7f,0x8935087f8439037f53533c7f0403533c317fb8b4af3d3a7fb8b4af3e3b7f043b307f] 3 8 2097152 (.S [0x96949392918f8b8a89888685835353047f534c4b4a4947464443423e3d3c3b3a3836353431302f0b0a060584533e3d3c3b3a3836353431302f160b0a830409047f,0x983543c3a3836342f168c0b0a09880353037f544b4a49474645444342141312110f0c0b0a090803d3d4cbcac9c7c6c4c3c2bc3cbbbab8b636b5b4b131b0af53047f,0x120f0b06534b7fb6b186854b3c7fd3cfcdcbcac9c6c2bcb8b48b8a09037f1e1a961616037fd4544bbebbbab8b5b4b0af0b090605533c7f544f4d2f14131211100f0e0d0b0a830a037f,0x60504494a497f5449464544423a38342f141312110f0e0b0a06054b4a7f1e9a9e1a1a167fcbca4ac949c646c2420606057f8506047f544a4947464543423b3a383534302f14534b7f,0x2f14131211100f0e0d0c0b0a084246427f534b4a4609060349427f2ec12e4145417f412ec54549457f544d4746454238342f1413121110c95447451211100f0e0d0b0a094a497f,0x549e1e1e1a7fcfcdcbc9c6b88b0a097f3c38342f53097fbebd0505047fbbbab8b4b1b00b54542f7f541413100e0d0c0b0a090803af4946432f422f7f908d894c047f36342fc2544f4d4746427f,0x100f0e0d0c0b0a090806050403d4bfbebd54542e7f54ae2e412e7f8b3c097f4946141211100e0d0c0b0a09080342347fb447467f54534b4a342f141312110f0e0c06050349467fb44d427f,0x3b3a383431302f1e139111108e0e0d0c8a0a090805040354147f504b494642340f0c0b080603545352504c4b4a49474643423b3a383431302f14131211d454127f,0x8514117f8e8a2f147fd3534b4a3f3e3d3a140e0c0a08050313117f4c3f3e3d1e11100e0d0a09050493534c4b3e3d3a38312f1e90100d0c090804031314137f53524c3f3e3d54147f,0x898883342f7f534b4a494746433f3e3dbb3b3a3834100e0d0c0a090803542f7f3a3854117f8b34127f340e110a7fc32f0b54427f504b4946420b080603120f7fd34a4946bf3a3834908e14117f,0x4d4b4a490b0a0346347fb84b3b7f4b4a470e0d0c0a09080349387fcbcac9bfbebdbbbab5b0908e8d8c8a89888338347fd3cdcbcac9c7c6bfbebdbbbab8b0908e8d8c8b8a342f7f,0x100d09bd3d3d3a7f534b4a35300c03bacbbfbebdb5b091908c3a3a387f94933f057f4a49463f3e3d85cb3f050a057f49463f3834888505830e0a7f3e3d1e137f534b4a0349347faf47467fb453467f,0x4c3e380d097fcac9b8830d087f8811107fc9ba8883100c7f4c4a493e3809080403100d7f4c4a493e3a380d0c0908040313107fd0cfcdcbc9c6b40b0a7f949391908e8d893e3d7f3e3d3e13bd3d057f,0xaf47387f4b033a347f033c3a7f384a477f928f8b49067faf4b497fb54a347fb8b5b4b0af4a3a7fcbcac9c6be0e057fd4b4af533a7f49464286cb060b067f4946060f0b7f534b4a49474603422f7f933e097f094c3e7f4b4a49463e110e7f,0xca110c7f8b46067f0a49387fd453497fbe140e7f918a49057fb64b357fb54b477f8311087fcbca0e037fcac90d047faf4b3a7f534a03492f7fcac90f0d037fcb0f067fb4af4b3b7fcbca830e087f534b4a474443307fb0432f7fb0af43347f43b547347fb5b4b047387f,0xb504b7f8b503c7fcb0f037fd314037f8b500f7f8354537f8949047f8b4d347f8b340a7f0a38347f8a38097f8c8838037f8338347f8f50127f033a387f13533e7fd3cb13037f094a387fca54497f894a047f8b504b7f914a057fc910047fca11037f8b42067fd0120c7fcb0f087fc910037f2f3a037fb14b307f,0x8c888346387f464f087f4f384d467f4638cd4d4f4d7fcdc6c24f0b7f4f4d4642490b7f8b490a7f8a49097f0b49467f428b490f7f468f8a490e7f8e89490d7f8f49127f928e49117f918d49107f8e4a117f3f3a943e137f8838037f8338347f83342f7f8f4b0b7f,0x88420f7f0f49427f468f490e7f8e490d7f0d4a497f8d4a0e7f0e4b4a7f8e4b0f7fcb0f037f0f42037f8c8842367fb153447f52b144307fb044357f8c8836037f0c08034b367f44b64b357f4b444a357fb54a347f344b4a7f34534b7fd34234037f42342f8c8846037f424f087f,0x31af2f940353137f93533a7f933a117f913a107f1453037f533b9391903a147f143f3a7fbf3f14137f943f3e7f3153137f53134b317fb14b307f534b4a307fb04a2f7fb14b307f534b4a47307fb0472f7f4a474b2f7f2f534b7fd32f037f03422f7f8c88460e7f8c420f7f,0x544a087fd3ca4ac654427fc6c24254037fca420c8354537f9446427f54c6c24214037fd44a2f7f2f534a7fd4c2af2f0353147f94533b7f54d453037f9346427f54c6c2421413037f943b307fd33b1454307f541452307fb052317fd231137fd4c253137f,0x4654537fd446087f8846147f8846137fc64653137fd45414931353087fc646530c7f94938c880853427f424a087f]) (.X [0x38342f14931313107f8b8a1e0d7fd4bba2a1959493100d7f8b1b097f9b900a097fd4a5a2a19f9e9594939291908b8a850d097fd4a5a2a19f9e1e9c9b1b17959493929190108d0d8509047f,0x2e542e7f2054207f2f542f7f533e3d3c3b3a3938373635343331302f2e2221201f1e1d1c1b1a181716d4955454147fd454bebdbab8b414137f9413543d3a932f137f] 7 21 4 (.X [0x95943e0c7f8c3e3c7f3e3c399594530c7f95949291908d8c53087f0c4e397f8a1a087f8c4e087f841a037f4f3e3c500c7f8c50087f831a167f53504f4ecb4bca4a3c3938363431302f1a848316087f] 2 21 4194304 (.S [0xa2a0971f1e7f542221201f1c0a9e961e1e1a7f971c1b7fd4a2a19c968a1b1a7f201f1e1c1b0a049ad4a2a1a09f9e841a1a167fd454a222a121a0209f1f9e1e1c9b1b9a1a178416037f,0x840321107f831f1a7f96831e1a7f1f1e84211a7f1f1e1c1b17100d0a04a11e1b1a17100d04032122217f97221f7f211f1e1b1a17100d040354227fa2a19a978354207f1a1703a0d49720201f7fd41f1e7f,0x1e1c0a7f8a1c037f211e03170a7f8a831c0d7f1c031f0d7f0d17037f0d211f7f21031b0a7f831c177f8317047f0d0a04971c0d0a0403171b177f831b167f17168a0a04031e1b7f1c1b97178d0d0a04211e7f8d8a83031f107f1f8a21107f,0x1c211f7f9c211e7fa1219f1f9e1c0a7f]) (.X [0x103e3d7f903e047f3b3d3e53107f54312f2e22201f1d1c18120e843e3d0453047fd4949291530d7f543e3d37332e2b2826201e1b171211100d0504d35353037fcacb17037f534b4a36311716037f] 3 82 8 (.S [0x543d3bba3a3837b43433af2f2e2622201514121105533e7fd4be3ebd3dbc3cbb3bba3ab939b838b737b636b434b333b131af2fae2eaba8a6a2a09e9b978553047f,0x2e2622201594141211043d3a7fba533e7fb83c3b7fbaaf2895103e3b7f543e3837332f2e2815103d3b7f3b3a38342f221514bd54ba3a38373433af2f2e28262220141211053d3e3d7f,0x151412110f0e0b0a080705042f342f7f54504f392f2e2220151412110f0e0b0a080738347fb73c3a7f533c043a347f5434332f2e262220151412110f0e3a387f54383734332f3d3a7f,0xb8a8584542f7fd4a09f9e9b8f88873131307fd4b19f9e9b8f8887302f7f5450393635313022201f1e1d1c1b1817151412110f0e0b0a080705af53504f413c393635342f7f,0x38373635343324ae53504f413c3b3a3836353415120f0b07042e542e7fd3d0cfc1bebdbcbbbab9b8b7b6b5b4b3ae2ea09f9e9d9c9b98979212918f0f8e8b542f7f,0x28251c0c081e1f1e7f1f0b201e7fd39190858454127f49c5c94545417f4945c141412e7f8f352f7f2e2f157f120f54347f53503c3936311f1e1c1b17110f0e0b0a080454207f53413e3d3c3b3aae3a2e7f,0x332e2724201f1d1c088404171b177fd0cf881b0c7fd0391e0c7f5453504f3e3d37312e2827201f170c0b890908041e1b7f53504f3e3d1c1b170d0c0b0908049e504f39311f1e7f,0xb838b7a0978b332e7fd0201f1e087f1f1c1b097fd0cf3631262524201f1e8b1b087fcbca27241e1b17087f1e1b17097f542e201f1e1d1c1b1817047f4f4b4a0b0908049754534f3e3d371b177f,0x3534b1312e26200f7f8a841d0e7fd01d8f8884200e7f8e201f7f8e898885841f0d7f4a4b177fca4b497f4b4ac94949457f943d2f7f8a1f1c7f8a8985841c0d7f251f1c1e0d7f8f312f7f3ca638337fb754337fd4d3cfbdbcbbba332e7f,0x2620533c7fb74f3a7fb33c387fb938377f38374f3c3b3a3938b7d3cfbc3cbb3bba3aa69b973737337fa2342f7f8f362e7fb6a4a08f8735347f120f54347fd4b6b5a4a095928f87342e7f363534540f7f5436200f7f,0xa1d197f9da00b0a7f858418097f201f1d1c0a7f188a1c097f974f4a7f9126207f9b281f7f1f201b7fa6a4a08f8736357fa83b377fcf4a497f1e1b07b150a00807033136317f503120080739367f363126200c3c397f39363128533c7f,0xa83c3b7fd3541e7fb6260f7fd43d2e7f953d347f88281f7f88250d7f88281b7fa0501e7f8826117f542e201f1e047fa639387fa638347fa63c377f8736317f88390c7f1d1c1b047fd0201b7f891f1e7f9534227f852b197f541f1c1918057f8518047fa634127f85190a7f54332e1d0b7f,0xd031087f31891e087f081f1e7f08201f7fae50367fd02036087f8836247f0825247f0826257fae50207fa050367fa036267f2639367f263c397f3c3936267f3d54147fa63c337fa636207fb650317fd031087f8831037f0336317f8336077f0739367f36268739087f8839277f0828277f283c087f,0x9b372e7f9b33177f85541f7f851f047f04201f7f85541c7f851f047f1f851c047f041d1c7f201d54047f84542e7f3733842e177f1b174f377fb74f2e7f4f542e7f9b97330b7fcf540b7f33972e0b7f544f332e200b7fcf8b200a7f8a201f7f8a1f097f891f1e7f1b502e7f9b50317f,0xb7b3332e54177fb72e9754537fd397543e7fd43e117f53542e7f9b3d177f539b97173d2e7fd453057f85532b7f053d2b7fd3be2e9705543d7f913e3d7fd4913d107f903d3b7fd43d3b913e107f903e157fd4532e7f953e3d7f95903d147f53be542e7f9b37337f,0x9b54537f9b1b543d7f9b1b54377f9b53177f97532e7fd353bd3db754337fbd54177f]) (.S [0x20541f7fa09f54227fd45422217f5422a121211e7fd4a2a01f1e7f542221201f9ed454a2a11e1e1b7fd4a2a19e1b177f5422211e1b971717047f0453177f]))) (.S [0x1710211f7f1f1e1b17100da11e1b1a17100d082122217f2154227fa2a154207fd4201f7fd4a0971f1e7f542221201f9e961e1e1a7fa2a11b1a7f1b1a1e1b9aa2a19e1a1a167f22211e1b1a96171616087f,0x8821107f081e107f881e0d7f88211b7f1e1b100d17087f100d08970d171b177f881b167f1716081e1b7f1b170d211e7f96881e1a7f101f177f1a211e7f97211f7f])))))⟩
noncomputable def E11 : Ct := ⟨6, 6, 97, 0x7d7c6f6664636261605d5c5a595857565554535251504f4e4d4c4b4a4948474544434241403f3e3d3c3b3a393837363534333231302f2e2d2c2b2a2928272625232221201f1e1d1c1b1a1918171614131211100f0e0d0c0b0a0908070605040302, 0x805f37ffffbfffffffefffdffffc, 0xffffffbb9d77212fbfffffffffff, (.X [0x4560457f3861387f3761377f2061207f1e611e7f0260027f0160017f] 6 10 8388608 (.X [0x1211100f0d0c09080403826048474645444342413f3e3d3b3a3938140d0c09080207027f605453524f4b4948474645444342413f3e3d3b0d0c86820281010b077f,0xcbc5c4c3c2c1bfbebdbab9b8949291908f8e8d8c8b8a89888684818360027fbbc9e0026160545352504f4d4c4b4948474645444342413f3e3d3b3a39388207027f,0x8701613837141211100f0e0d0c0b0a09080706814544430160017fe1d4d3d2cfcbc5c1bdb80404037fe1d3d2cfcbc5c4c3c1bdb892840303027fe1d4d3d2d0cfcdcc60027f,0x91908f8d8c810b0a7f0b0a493b3736100f0e0d0c0b8ae1dbd9d8d2cfcbc3c1bdb8b79291908f8e0a0a067fe1d4d3d2cbc5c4c3bfbdb8b79291908f8e8d8b0b8a06017f,0xb688810d0c7fe1e0dedbd9d8d4d3d2cfcbc9c5c4c3c1bdbbb8b6928d87810c0b7fe0dbd9d8d4d3d2cfc5c4c3c1100e0d0b067fe1ded9d8d2cfcbc9c3c1bdbbb8b6920b0a7f,0x49360d097f433b5249360b077fc3d2d3d407027fd3d2cfc3c10b027f928f918d8c8854017fd3d2100f0e0b017fd4d3d2cfcbc3c1bd090807017fe1e0dedbd8d4d3d2cfcbc9c5c1bdbbb80d0c7f,0xc3c1bdb892900f0e7f615e5958524f4b4843413d381211100f8ede0e0e0a7f898860077f12110c077f59584f52077f8788893d3b7f8788894b497f87888938367f443b49360c087fd3c5c408017f5b3b0d097f,0x87610e7fd2d30e027fd20e017f88610f7f45540d097f8954077fd90e067f8945017f88120d7f81370a7f4560457fcbcf07027f896161107f8f8e8c53017fc3c6c8c70e027fe1dedbd8d4d3d2cfcbc1bdb8100f7fe1ded9d8d3d2cfcb0f0e7f,0x743417f074b3d7fd410017f88530c7f074f417fdb10067f] 0 95 8 (.S [0x3761377f4337e1c3b76161387f61b861383d387f6138413d7f613d3843417f6141403d3c3837c361403c374344437f6143403c3745447f614443403c3760457fe1c545c444c343c040bc3cb73760017f,0x43c0c34340403c7fc3c03c377f43403cb74361377f]) (.S [0x611e1d9c1c1c187f1c989c1818147f1c18941414017fd9d8d3d2cfc109087f43413d3860077fd9d8d2cfc3c18908077f898807017fe161413f3d38149291908f8e8d8a8909880887078660017f,0x878483813d387f60545352504f4c4b48474645444342413e3d0403b811381261387f605f5e5b58524f4b45444342413e3d3a393812110a0601e161611e7fe11e1d7fe19e1d1c7f,0xc2beb992918f8e8c8b8887834343417fe0d9d4d3d2c8c7c6c5c4c3beb992918d8c8b89888786848381413d7fe0d9d8d4d3d2d0cfc8c7c6c5c4c3c1b9929189883d387f,0x40360457f61090806040301c5e060d3d2d0cfcccbc2c1bebdb9b8888683814545447fe0d4d2cfcbc5c1bdb8868144437f60545347464544423e390a0601c3c8c7c643417f,0x38100f0d0c0908040354537f5352504f4c4b444342413e3d393812100d090460547fbfba8988848354457fe1d454d353d252d0cfcdcccbc7c3c2c1bebdbab9b8090860457f,0x14b4f4b7f61605e54534bbd3d381211100f0e0d0c0a07040301524f7f6158504f4b413d381211100f0ed250100f0e0d0c0b09080704035253527f52514f4b43413d54537f,0x483030161387fe16160545352504f4c1211100f0e0d0c0b0a090807060403014b387f3f3d38cb61605e5958545350b8381211100f0e0d0c0b0a0908070604034f4b7f,0x4100d7f5e5b58524f4b413d0d0a090461107fe0dfdedbd8d2cfc8c7c6c4c3c2c1bebdbab99212911190108f0f8e0e8d0d8c0c8b0b8a0a89098808870786068461387f,0x3a8e0e0b0a07011112117f605f484746444342413e3d3a39118f0f0e0c0b0a0807030161127f524f4b413d84413d380409047fd4524f4b413d040d097f58524f4b413d09100d7f,0x411208030f0c7f605e594843120c0803110f7f5952430e0b7fd9d2c30e0a7f61e0605e59524bc848c747c646433d120b0a07110e7f4847460f0e0c0b0807039160544746433d12117f,0x8952047f433f45017f605854535009070403014f3d7f58524f0e014b3d7fe05e524bc843120f7f53524f4b4843413d834843413d38120308037fd4524843413d12030c087f59585248430f0c7f,0x4d4c397fb94c387fb9b84c3d7f4cbe503d7fbebdb9b850417f50c253417fc1bebdb9b853437f9147467f4711c64646437fc253437f5953500c0a09080706030152417f60545301523d7fb8504f7f8c8338127f0f61437f41908d52047f,0x8a41387f5841120c7f884b0f7f613d0e077fcf0d047f9248037fd3d2c3c10c037f4760117fb960447f540601513f7f60544d3a7f5fba4d397fb94d3e7f4dbf513e7fbe51427f4254517fc3c2bebdb9b854447f545153427f545351503e7f605453504c397f,0x8641017f81413d7f08524b7f8852077f8c87520b7f908d5b097f895b547f895b457f894b047f0143417fe160527f3843017fdb100a7f0852417f8843037fb860437f4347117f60530152387f0e61437f06453f7f8f8852037fb854527fb854437f4345067fe007613d7f605401433d7f8c41387f,0x4f4b580d7f8d58097f89583d7f094b3d7f894b087f884b037f8c8843037f438841037f83413d7f833d387f0643417f8643017f438641017f81413d7f813d387f8161607f0d5b547f5b5e100d7f905e0f7f8f5e0e7f89580d7f8d580c7f0c59587f8c590b7f8941047f84413d7f843d387f8a41017f,0xd40d017f0d4f017f4b59067f8a86814f417f410d584f7f4f41d85859587fd8cb59097f8959527f89520d7f8d52107f59584b52097f8952087f538d88520c7f908c520f7f8f520e7f8959417f8941087f88410c7f0c0843417f8843077f8c430b7f43c30b077f8743417f87413d7f,0xd039387f535054387f3860547fe038017f014b387f864b3f7f863f017f0601543f7fbf543e7fbe54537fbe533d7f3d54537f3d60547fe04b3d017f4b3d384f017f8a864f0d7f8a864b0d7f4b5e0a7fcb5e0d7f5e4f4b520d7f8d520c7f8c520b7f0b53527f8b530c7f0c54537f8c540d7f,0x9244427fc492423e7fc4c2923e397fe044423e1261397f61125f397fb95f3a7fdf3a117fe1cb3a920160117f9160437f91430f7f8f430e7f6044918f8e43127f1248437f9248117f9148477f3a60117f6011543a7fba54397f605453397f605450397fb953387f,0x4f61607fcf4f61067fcf614b7fe16160067fe14b017f860601604b7fcf4fcb600a7f4b0a61607f614b60017fe1cb60127f9260447f8161607f614b11017f])) (.X [0xe1dddcdbdad9c5c4c3c1bebdb9b8a1a09f9392918685810e0e0b7fe1dddcd8d7c1c0bebdbcb9b8b7ada62522a1a09f9e9d9c1c19939291908f8e0e0a88850b077f,0x81100f7fe1dcdad9d7c6c4c3c1c0bdbcb9b8b7a79e93929087868582810f0e7f403c2d573761261e1d0f0e6159574341403d3c38372d2726201f1e1d1211100f8e0e0b7f,0x6161107f37611e0f037f403c3761100d7f3c3727611e0f087f403c5737611e0f0c7f383720611e1f1d110e027f613d3c3837201f1e1d0e077fe1c0bcbab9b8b79d9a8c8b888786858382100f7f,0x2826201f1e1d1c1a1918161514e16161127f413d38120d7f38201311037fe161c1bdb812117f413d583820110c7f3d2a382920131211087f6158413d382a292013129111110e7f8b120f7f8461107f,0x8b41407f8b3d3c7f8b58577f8b38377f8b201e7f8437107f8b1f1d7f10201f7f8c13107f88220b7f8819077fdd0a077f3861387f3761377f1e611e7f100d04206160474645444341403d3c3b3a393837332f29e161207f] 6 20 4 (.X [0xb5d467f8a865d077f1c181415027f88848219077fd9dadbdd0e077f908f8e8d8c8860077fd8d9d7dae0dbdd0b077f605d5b5a595857474645444341403e3d3c3b39383736351c19848215077f,0xb58417f0b57407f841c077f0e0b59437f0e0b5a447f0e0b5b457f0e0a060b5d477f0e0a065d467f] 6 24 16777216 (.S [0x1c9f1c1f201f7f1f1c61207fa09f611e7fe11e1d7fe19e1d1c7f61201f1e1d9ce161a09f1c1c197fe161a0209f1f9c1c19077f]) (.X [0x8b3d387f8b3e397f8b3c377f8b3b367f8636077f8636197f8822197fb8b9b7b60b077f613e3d3c3b393837362522201f1e1d1c1a888619077f] 15 96 134217728 (.S [0x88160896161a167f2016081d1a7f201a160e0b081f1d7f1d1a160e0b089f0e0b1f201f7f1f1d1a0e0b0861207f8e20127f208e8b8861127f8e8b8812107fa0209f1f9d9a1a92128e8b0b880861107f,0x8820107f201061087f61201a087fe1881a0b7f611a1d0b7fe18b1d0e7f]) (.X [0x8e8f40377f8f37107f3c37100e7fe0403c3a393837208f8e8c8b8887868583828161107f] 7 21 4 (.X [0xf5c467f0c58417f0c5b457f0c57407f0c5d477f0f0c5a447f0f0c59437f1f1d1a16037fc5dac7dcd90f087fdad8dbd9d7dd0c087f5d5c5b5a5958574745413d3837361f1d1a8316087f] 5 19 4 (.X [0x939160067fd218067f8118147f60d252188114067f] 54 56 134217728 (.S [0x609c99958252524f7fe0d29995824f4b7f60524f1502cb4b4b387fe045447fe0c544437f60464544c3e0c64343417fe0c6c3413d7fe0c6c3c13d387f604b4643413db8604b3861387fe1c638377f463839377f,0x1c19158261201f1c19150260027fe1619c1c99199515820260547f5402e06060477f6060457fe06047467f6047c64646437fe09c99958254537fe0d49c99958253527f6054531c191502d2e0524f7f,0x1c9f1c1f201f7f1f1c61207fa09f611e7fe11e1d7fe19e1d1c7f61201f1e1d9ce161a09f1c1c197fe1a09f9c19157fe1a0209f1f9c15027f950261201f8219027f]) (.X [0x453e39377f] 10 37 67108864 (.S [0x1e61207fa061077f8761107f6120101e077f871e0b7f0b079ee1871e1e1d7fe19e1d1c7fe1871d0b7f611e1d9ce11c1c0b7f611e0f0b7f611e1d1c0f260b7f]) (.X [0x403c260b7f] 56 96 2 (.S [0xc241407fe0c6c4423e7fe0c3413d7f4241c0e040403c7fe0c6c4c23e397fe0c3c13d387f604b43413db8604b3861387fe0c03c377f604a403cb7604a3761377f604c4644423eb9604ccb4bb8b73961397f,0xe054537fe0d453527f605453d2e06052524f7fe060d24f4b7f60524fcb4b4b387fe04f4e7f4fcee04e4e4a7f604eca4a4a377fe06047467f6047c64646447fe045447fe0c544437fe0c644427f604544c3e04343417fe042417fe041407f,0x5460567f5654e06060477f6060457fe056557f6056d55555537fd553507fd5d3504c7f555350cc4c4c397f]) (.X [0x9e453a7f443e391e7f9e3a107f3a9e39107fe0c5c41061397f] 28 30 134217728 (.X [0x8b1e1d7f87165207060201966052473837361e1b030201161a167f60524738371e161514080302011d1a7f6052474338209c1b1a9919181615140c0b0807060302011f1d7f,0x82361a7f8460037f8235167f8283371d7f38201f1c7f38201d197f38371a157f82871e1d7f1d1a07027f8388361a7f83881b1a7f60473d38373683170316037f9894951e1a7f88998c8b87371d7fd28681871d167fe0c78388998c1e1d7f,0x811e037f861e077f] 24 27 33554432 (.X [0x545352474644434241403e3d3c3b3938373635820215027fd281861c157f520b060195605247464341403d3c220b02011519157f60524746434140989515941402011c197f,0x8725227f8722157f6002608260027f] 59 63 64 (.S [0x9061387f9038207f2061107f9038377fb838a0201061377f6120b710373c377f3710403c7f]) (.X [0xe0c7c5b88244437f60474645441c19150b070201c3b74343407fe0c7bd8242417fe0c7c6c2b79c9995878241407f43414061434241c0e0c7c6c3b6b53599958d8c878240403c7f,0x6060457f3e3944027f4746423d7f150260433d7fbeb9b847447f01604643387fbeb9c560447f] 1 95 268435456 (.S [0xcfcbb89e1e9d1d9c1c1818147fe1d2cfcbb8389e1e9d9c1c9814017f61381e1d1c18148161381e1d1c18140160017f54535201e0e1d4d3d252b8389e9d9c9894816060027f,0x38524f7f4f4b38d25253527f5354527f535260547f524f4bb8524f4b3861387fd252cf4fcb4bb838611e7f529ee1d2cfcbb81e1e1d7fe1d2cfcbb89e1d1c7fe1d2cfcbb89e9d1c187f1e1d1c98e1d218147f,0x38cb384b4f4b7f4f524b7f]) (.S [0x47c646c444c343c242c141c040be3ebd3dbc3c3bb939b838b737b63635b49e1e9d1d1c99199616951591118f0f8e0e8d0d8c0c8b0b8808870784836060027f,0xe0d0b044647467f614644434241403e3d3c393837341e130f0e0d0c0b08040360477f6138371e1c1915027fc7c6c3c1bdbcbbb58307027f4746403c3736341ee0e161c760027f,0xd0c0b070243417fe1bcb79e9d9c8f8e8d8c43407f61604741403d3c38371e1c19150f0e0b070246437f444342413e3d393813c661c343c14140bd3d3cb838371e0f47467f,0x61391e1d1c1a1916150f0e0d0cb860470f0e0d0c0b08070302383d387f61604738371e1d1c19150f0e0d0c0b080702413d7f6160473d3c38371e1d1c19150f0e43417f,0x61c1d1c7f601c1b19150b061e1d7fe0601d1c9919961695150f0d8c0c8b0b880887070683038202611e7fe0c7c6bdbcb7379e9d9c9996958d0d8c8b8887838261387f3939387f,0x3613d7f9c8e413c7fe19e9c99958f8e8d8c8b8887833d377fe1e0c1419c958e8b823c377f6041403d3c3b03b7600f0e0d0c0b080703023761377fb73d387f361a0706029c413d1a0b1d1c7f,0xd0c0860037f6160473837361e1b1716037fe0c78316077f071a167f88871a0b7f1a8c1d0b7f3d381a1c0b7f9347447f13b94713393e397f473913423e7f473e391344427f47423e391346447f0f0e0d0c0b0807613d7f,0x46610d7f61474640bd3d37361e0d7f1b8d8b1e0c7f381b1d0c7f93110f7fc7bdb893910f0c7f38371a087fc7bdb8b7b69e93918f0c087fc7bdb8b7b69e9b93918f8c08037fe1473d3837363413110f60037f,0x86251c7f8d46047f8d47347f36370c0b7f8c37087f9c8e41387f9e8b40377fb88b3b377f1d61407f8c8b360d7fc00b027fc0613c7f9c41377f474639137f474639931313117f8f3d1e7f40368c370d7f8446347f8d8434037f8334177f8317087f081b177f881b0c7f0d61477f,0xbd470f7fe1470e7f8f8e47137f9347467f0b3d387f8b3d0e7f0e8e413d7f8e3d0b7f8b3d077f8737027f998f3d387f8f380c7f8c38087fc71e61607fe06061377f99381c7f38993d1c7f1c413d7f99958e3d1c7f9c3d387f93470d7f8b400d7f4093460d7f3c3b370b7f878636087f,0x3b3b367fc0bcbb8786360b7f3c3b36370b7f3c8b37077f3c8737027f3760027f1e1d190b61407f3d3c371e1d61157fc0371e1d9561607f1561377f953d0b7f3b36380b7fe01e0b7f3d381e610b7f8b61077f8761027fe0958261477f3d47157fe1470f7f,0x9e9d9960157fe13c157fc0bc19027f403c1937027f603c8237157f999537077f87371c7f073c1c7f873c257f8725067f82023c1c7f9940367f073b257f86251c7f06361c7f363c1c7f8240357f8235077f0736357f1c19153d3c7fbdb6873c3b7f3d3c25bb873b367f,0x9961407f99401e7f99401d7f1e1d60197f60403c197f613c60197f1e1d61407fe060c0613c7fe160157f]))) (.S [0x9f61207fa09f611e7fe11e1d7fe1a09e1f1c7fe19e1d1c7f61201f1e1d9ce161a0209f1f1c1c197f])) (.S [0x7820261207f474639a1e0c79d9c99958e2121207f60474621a0e161c7c6c3c1c0bdbcbbb8b79d9c999520201f7f61464341403d3c3b3837209fc7c6b79c9918951f1f1d7f,0x3e3d393821201f18061c1d1c7f604645443e39211c1918150e0b061e1d7f6047451d1c1918150e0d0c0b06611e7fe0c7c6c0bcbbb7379e9d9c99950e8d8c0c8b0b8761207f,0x4645444341403d3c3938372221201e1d0e021519157f61604746454443414039383721201e1d150e021c197f604746454443361918150b0706029c60454443411d1c7f,0xc5c3b6b59e9d9c99958e8d8c878240403c7fe1e0c7c6c5c3c1c0b59e9d9c958e823c377f604746454341403e3d3c3b02b7600e0d0c0b07023761377f0e069561604719157f,0x61413e3d3938371e1d1c0b7f61371c077f6060027f60474645444341403e3d3c3b3938373582350215027fe0c742417fe0c7c6c5c2bcb79c9995878241407f45434241c0e1e0c7c6403c7f,0x353421201e1d1c1915e06060017f60810114017f1418017f140198181c187f403c368c370d7f454443413d610d7f61474645444341403d3c37361e0d7f348d8b1e0c7f6141403d3c371e1d0c7f8c1d0b7f,0xc7c5bdb89d99958e8c8b878244437f60474645441c19150b0702c3b74343407fbb613c7f4543413c7f999539217f9d999538207f9c39217f9c381f7f6147464544434241403e3d3c3b3938e060387f,0xc7c6c040be3ebd3dbc3cbbb939b838b737b5b4349e1e9d1d991995158f0f8e0e8d8c0c8b0b8707820260457fe0bebdb9b8b49e9d99958f8e8c8b878245447fe044437f,0x403e3d3c3938373421200f0e0d0c0b60477f613938371c1915027fc7c6c4c3c1bebdbcbbb507027fe1614746444341403e3d3c3b393837351c19158f0f0b0760027fe16160457f,0x8c43407f61604741403d3cb83837201f1e1d1c19150e0b070246437f444342413e3d393821201fc661c343c141403d3c3837201f1e0e0d0b4647467f61464443c2424160477f,0x383d387f6160473837201f1e1d1c19150e0d0c0b0702413d7fe1b79e9d9c998e8d8c8b413c7f6160473d3c3837201f1e1d1c19150e0d0c0b070243417fe1bcb79e9d9c8e8d43407f,0x8d46447f0e0d0c613d7fc79c998e8b873e3d7fe1be9e9d9c99958e8d8c8b873d377f3e3d38377fc7c6bd3b3761387fc78e8b87823939387fa046387fa038613e39201d1c190eb8473e0e0b07023d387f,0x371c027f3e44077f8e41387f403b370b7f8c3d1e7fe01e1c7f8725227f8722157f953d1c7f8b360d7f861c157fc00b027f9f9e3d207f9e3d0d7f0247397f4447077f474639217f211c190eb960470e0b07393e397f604739423e7f473e3944427f47423e3946447f,0xe146438f470e7f608e47217f604746217fa18e46207f993d387f4661207fe146377f9d601c7f99381c7f1c9c3d387f193e3d7f993e397f8b380e7f073e397f873e0e7f3e383d0e7f8e3d1d7f9d3d387fe0611c7f86251c7f43600e7f9d3d1f7f998e3e1c7f9c3e397f8b3c0d7f82611c7f,0xe413d7f0e43417f3c3b36370b7f8b37077f8737027f60611e7fe060c761377f8f470c7fe147bd600c7f6047340c7f8c340d7f8b400d7f4034460d7f6047158d0246377fe0c737950d8261467fe143460e7f8e46397f8e390b7f8b39077f8739027f3960027fb960217f,0x3c3b36370b7f3c8b37077f3c8737027f3760027f1e1d190b61407f3c371e1d61157fc0371e1d9561607f1561377f3b36380b7f9e9d600b7f381e1d610b7f8b61077f8761027fe0958261477fe1470f7f3d60157f3d47157f8b380e7fe0c738953d0e7f,0xbc19027f403c1937027f603c8237157f999537077f87371c7f073c1c7f873c257f8725067f82023c1c7f9940367f073b257f86251c7f06361c7f363c1c7f8240357f8235077f0736357f1c19153d3c7fbdb6873c3b7f3d3c25bb873b3b367fc0bcbb8786360b7f,0x9961407f99401e7f99401d7f1e1d60197f60403c197f613c60197f1e1d61407fe060c0613c7fe19e9d9960157fe13c157fc019027f]))))) (.S [0xb8951e1e1d7fe1b8a09e951d1c7f6138201f1e1d9c1c1c187f1e1c19147f4746140a7fe1a09f9e19187f19181e1c1998e1a09f9e9c861818147f61201f1e1c19180a94c747c646158a1414067f,0xb06021f1c7f47461d1c19150e0b029f47469c1c191815140e0b06021f201f7f471f1d1c191815140e0b06050261207fe0b838a09f9895948685611e7f60181514069ee11e1d7f,0xc64343417fe0c7c6c3413d7fe0c7c6c3c13d387f60474643413db8603861387f8e201d7f200e1f1d7f0e0b069547460e0b021519157f8a8619147f474615140e021c197f94861c187f474620191815141f1c7f,0x6047460106017f604746010a067f60474606018a47460a190a7f8a19067f061c197f1c20067fa01c057f85200e7f20850e067f0e851c067f861c0b7f0b8a19067f47461c190e0b15067f6060027f60820215027f604746c3e0c743417f,0x43c6434647467f464360477f474643e0c747c64660016047468160017f])) (.S [0x9e9d9c978884831a167f613d3c3b37362a29282726242322201f1e1d1c1a1996e1e0c7c6c5c4c3c2c1bdbcbbafaeadacaaa9a8a7a6a4a3a217878483821616087f,0x46444341403c38372d24201e9fc7c6c4b79e9c99951f1f1d7fe161c5c4c3c1bdb3b2b1aeaaa9a89f9b9897948884831d1a7fe1c1bdbcb7aeadacaaa9a8a7a69f1a167f,0x1a19181615140b07040302611e7fe0c7c6c0bcb7379e9c9996958b0b88088707848303820261207f60474644a0e161c7c6c4c3c1c0bcb8b79c999695201f619f201f7f,0x1615140b0704029c604544433332312e2d2c282624231f1b1a181614041c1d1c7f60464544332d2aa827241c1b19181715140b0704021e1d7f604745281f1d1c611e7f,0x1a1c0b7f0b956047464544433c3b37362423221d1b1a0b04021519157f61604746454443372c2b1f1e1d9616151404021c60474645444333323124231b1a19189c1c197f,0xe1e0c7c6c5c3b3a7a6a29e9d40403c7fe1e0c7c6c5c3c1c0b3ac9e9d9c9588823c377f60474645444341403d3c3b332c26040302b7603316080403023761377fada41f1e7f,0x4544431a1d0b7f2d26241e1d1b1c0b7f611e1d1c077f836060027f6047464544433c3b373682160215027fe0c7bda8a6a39642417fe0c7c6c5c2bcb7b3b041407f4140454342413330c040227f,0x1e1d1c027f613c372d2c28261f1e1d1c831a027f613c3b3736282624231f1e1d1a19027f8415027f613b37362c282624231f1e1d1c1a19158316027f8216077f611e1d16881a077f87821a0b7f,0x24178b8784821e037f614544433d372d2927241e171d037f613d372d2927241e1a037f613d372927241e1716037f8826027fa6a303027f454443281f88831d027f613c372d2c2826241f1c027f,0x8337047f8b822d037f8b8224037f44434138201e7fc4c3c1b8a9a00b1e1b7fc1b8ada9a6a09e1b177f38292624201e1b97e0c7c5c4c1ad2da929a6a4241717087f8817037f8861047f61371e047f2d29271e037f,0xa79c2828267fc5c4c3c2c1bdb2b1afaeaaa9a8a426237f42413d3c2f2e2c2a2928261d1ca3952323167fa4a31c167fc3aca6a4a32219167f413d3c1d087f413d3c1a087f4544431d077f958837047f,0xc4c3c2c1bdb0afaaa927247f42413d3c302f2d2a29271f1ca4952424177fe1c7c6c5c4c3c2c1bdb8b1a6a329287f61464443413d38322f2a29271ea8c7c6c5c4c2aa28267f,0x3b383633322f2d2927241b171615e06060017f60810114017f01944333322d2b011418147f4333322d2b1401982b181c187f46aaa69d2a2a297fe0c7c645444342413daa29277fc527247f,0xe0c7c5bdb8b796958b87838244437f60474645444233221915140b0702c3b7ad4343407f4543a7a6413c7fb1afa4a3a63d297faf38207f2c261d197f6147464544434241403d3ce0603c7f,0x3c3b37360b0760027fe161c7c6c040bd3dbc3cbbb838b737b6ad2da727a4249b1b9717961695158b0b87078303820260457fe0bdb8b7ada49b9796958b87838245447f,0x614341403d3c3b38373632312f2e2d2c2928272624231e1b1a160b034647467f61464443c24241403d3c3b38373633322f2d2927241b170b0360477fe147464360027f,0x2827262423221e1d43417fe1bcb7a7a69e9d43407f61424140bd3d3cb83837b2b1af2fae2e2d29282726221e1d190246444342413d38333231302f2e2a2928c646437f,0x1e1d0361297fa90803613d7fe19d9688833d377fb73d387fc6c1bd37afa961387f612f291eb82f29383d387f61423837312f1d1608413d7fe1b7a4a3a29e9d88413c7f613d3c38373332312943417f,0x9523197f99231c7fc632312e2d2c242399261c7f1c28267f9660157f963d087fa7a6a4a39d96883d037f03463d7f8346297fb39e47447f4244277f4742271e46447fa746287f46413d322a29281d7fc6a79d9c281e7f4628291e7f2961467f,0xc6c3bbada4958b36027f3c3b3637027f6147433c3b37362d241e8b46027f8246287f2d241f027fbbb60b027faf61417fadac46407f96423d7fa7a6433c7fe19e9d41377f42ada441277f43413d277f9e41387fc6c3432c2423197f,0x461e1c7f942d177f412f61167f464260167f96411e7f96411d7f9524237f9641227f9622157fa3463b7f953c3b7f3cbbc7c6c39b953b3b367f2d241b15360b7f961e077f1e9661077fc7c6871e027fc61d027f1e1d8761027f8b47027f953c027f958b3b027fc736027f,0x433332412d7fa6412f7f42b0c6ae30302f7fc6c2b0a62f277f302fad41277f424143277fa743247fa32f247f432f41247fc124167f9747157f4246167fa6a4a3433d7fa4a3433b7fa62f287fa6462a7fa443297f43412f28237fc6a62a1d7fc7241c7f9c471e7f,0x2e2e267f9d3d297f9d29267f3d2e292f267f46412f43267fa643237f9c31237f31ac9d32237f433241237fa341167fc7a39c32247f2443327fa443237f9c2e237f434129237f43412e292f237fa32f167f2f42167fae46307faf42307fac9d9c322d7f333214432d7f,0xad241b7fc6ada6a41b0b7f0b471b7f9b8b47367fb68b471b7fc71b157f15241b7f95240b7f0b47247fb6a49b8b473b7fad47177fbb9b978bb647247fc724197fb247317fc7311c7f9d312c7f2c32317fad2e1d7f9d2e1c7f1d3d317f9d3d267f26413d7f2daec69d9c2e267f,0x9a46267f9a461b7f9b46267f992c2b7f1c312e7f2e1c46317fc69c311d7f1d32317fab19147f2b191c147f1c33147f339d321c7f3233471c7fb347467f47b11c46327f47b3c69c943333327fc7c6b39c94322d7f461c2e2d7f33322e14ad9c2d2d247f,0xb73746157fc6461d157f1d3c157fb79d1d463c7fbcb746267fc626197fc646951d197f261d2c197fbcb7a69d19462c7fc62c1c7f2c2e1c7f2eac9c992c2c237fac231a7faca31a027f1a46027fc61a157f15231a7fac9a150246237fbcb7a39d46267f,0x1d46377f])))) (.S [0x1c9f1c1f201f7f1f1c61207fa09f611e7fe11e1d7fe19e1d1c7f61201f1e1d9ce161a09f1c1c197fe1a09f9c19157f61201f1c1995e11515077f])))⟩
noncomputable def E12 : Ct := ⟨6, 6, 73, 0x7d7c6f666261605d5a595857565554535251504f4c4b4a494847464544434241403f3e3d3c3b3a3728252221201f1e1d1c1b1a1918171614131211100f0e0d0c0b0a09080705040302, 0x804727ff9ffffc800127ffdfffbc, 0x2dbfffbb1f76210fbfefb31f6621, (.X [0x148017f3448347f0248027f2349237f2449247f] 12 13 4096 (.S [0xd898d0909057f898d05017f05090d810148017f8148027f4882480206027f48020a067f0648020d0a7f050a06014809028d050148090d0e0d7f]) (.X [0xb4b987bfadb095b6acbaa6a3bea79cc6b3c9b2ae8b99a5abc2afbd8a0f0e7fa81191a4a9b98a9d98adb0b6acba0f8f94a386bea7c6b3c982ae109ba5c2bd0e0d7f,0x8c3a397f24490e037f8449490f7f8682100d7f2836241d490e077f989486829b0f0d7f2429233628490f087f2d28362442391d490e0b7f2c293923364228490f0c7f8387948286989b8a110e7fa883a4a90f0e7f,0x8c2d2c7f84240f7f8c24237f8b110f7f100e0a7f878b29287f8b3a397f] 18 22 8388608 (.X [0x9192904848017f26482e2b2f810113017f1514322b7f2e2b2f13057faeafb1b215137fb0aeafb1b214137f050193313001322e2b2f1317137f] 45 46 2147483648 (.S [0x2d30363a33483da424101149247f91a4b6ba90bd49237f1149103da311363a49103d2328237f112349102c287fa9a4332c7f28112429234910ac2429332c2d2c7f2c332e2d7f2dad2cac2f2e7f,0x6100d82100248027fc18290c0bd48347f34410240c84848327fb248317fc8488290c0bd34337fc8b231307f34480210b3bd3333307f31334832b0b3c830302d7fb0b3c82d297fadb0b3c82429a429247f,0x9049117f11499010100d7f8d100a7f908d0a067f919049247f1149c91036247f24b61124a44910363a367f11243649103d3a7f1124363a4910bd3d403d7f8a908d06027f3dc03d4041407f403d48417f0a820a027f]) (.X [0xab06057f952b137fa5342e7fa6ab02017f01482f267f05140113482f2b7f85349d9895a194869c81c8829b932f2e7f] 14 72 134217728 (.S [0x8d06027f0a1406100d8214100248027f140210c84848327fb248317fc8b231307f4848347fc84834337f3448b33333307f31334832b0b3c830302d7fb02d297fadb029247f292d30a42449247f9f91a49894909e9b490f7f,0x1b9e1b1e1f1e7f1e1b491f7f9f9e9b49117f1f1e9b9f91c99e1b1b187f9f91c99e9b18147f1f1118491e1b941414027fc9499e11107f11499010100d7f8d100a7f908d0a067f8a9006027f]) (.X [0xb4b3110f7f8d2c237f23280f0d7f2449247f2349237f9f28a89183a4a934b4878a9d98adb095aca69423a386a79c33b3c8b282ae8b9e999ba5ab8daf8e490f7f] 44 47 256 (.S [0x2e0b191b252b2a2fa403070a0806020c0b2b2a2429247f322e2f2d247fa8ac312d7f24070a180823061c490c0b1b2d297f28a824a43129a90a18ac2123a31c49320c0b1b302d7f,0xad88b095ac9423a386a79cb3c8b2828cae8b999babaf49247f9d98949cc99b2626257f98a6949cc9c8829b25240334070a1d1808152614061c33494832020ca425247f,0x2b0d2349237f2a24237f2349297f86828d1d0e7f31340a181a2614064832022e1b252b0d2a2f1d1c7f34070a18082614061c4832020c0b191b2b0d2f0e491d7fa883a9b4878a9d9849247f,0x334832029b2431292d302648322e252b2a2f1b1c1b7f98a1a09c9bab2a297f98a1a09c9babaa29237f2829342d302c2127203348022e2b2aa30a2d08300648020c2e49237f,0x32252b2f8218151b0214027f0806029428341d2c21262327201c33494802191418147f31341d302c261423061c33494832022e251b187f981b31340a18301406209b2f1b7f,0x8d302c7f312d30322eacb1b48a988830b0a19486a7b3c8b2822c2c287fa89d9cc99b8d2c237f8619187f231c1b0a7f283118302c232048321b2b2f14067f283134302c262333488248027f,0x2c211423061c3349020b190d220ec806024848327f9895a194869cc8829b32317fb48a9895a194869cc8b2829b8d31307fa8b1b48a98a194a3869cb3c9c8b232829b302c7f,0x31b43487078a0a9d1d981812b0309515ac2ca1a626941423069c1cb333c949b290108b0b199b1ba525ab2b8d0da2af2f8e0e48280334070a1d1815c848027f,0x281d23201c491b2b18067fa891838a9d9892a3a09cc990999bab8d06027f1d18231c49191b14027f1815212614061c1b2b322f7f18152126141c1b2b2f48327fa828911183b148027f,0xd2a33317f0a1892211c1b0d34317f91340a21c902901b0d33307f113112302e10252ab311030ab0302349100d3334337f110331b1071230233349100b25a5220e48347f8a8d34027f,0x9c9b2b2a7f3431257f86c8821d1b7f3028217fa19c9b2d287f9c2e9b2d237f9dad2d88b0949cc9c89b8d28237f83b0ac0a027f18141c1ba6262b267f18152614061c1b2f2b7f0a0d48317fc934307f3412212e2533317f,0x252a257f18121b252e2a7f1812211c1b252a312e7f4928277fb33311107f11339010100d7f282c191c0a7f2803071d231c490b8d9183b18792b0a3908b0d0d0a7fa8918792a39c908d0a067f98a1a02b2a7f,0x1d49277f231c491b067f8a280c7f8c28237f871a0b7f28231d0c7f1a8c1d0b7f1d1a491c0b7f8b191c0a7f83878a86828b1c0d7f322b2f261b7f86c882490d7fa19c9b2e2d7fa1ae9b2d2c7f989c9b2e257f343325127f18121c1ba5122a257f,0xc9481b7f989c2a257f30241b7f9b30237f231c491b027f9c2b267f312a251b7f2e231c7f86821d0d7f2216037f1607037f1c491615037f8315027f838215067f281d23271a087f88161a077f1d1a1c19077f871519067f8786190a7f288a8682230d7f2b2f26187f,0x2f32217f322e31217fa12e2d7f312d30217fab20187f2b2f187fab20067f2b14067f2b18147f2b2a187f2a2f2e187f2a1b187f9b2a297f982e1b7f292e2d1b7f312d301b7f8a280d7f2b15067fab15147f1149337fb3b449237f942b267f2c230a7f292d241b7f2b1c157f2b2a1c7f2a2e1c7f,0x61d1c7f1d49067f944923067f282c9486278223187f9428217f2720147fa8aca3180a7f2821187f0a20187f98200a18a0142021207f1814202b217fab211b7f2b2f1b7f98a194a02b1b7f2b2a1b7f2a2f2e1b7f1b322f7f322e311b7f2b2f217f2f2e217f,0x313033c98e340d7f8d34127f3433127f928d33117f1234337f48491d7f48c849237f982c287f491c037f831c027f021d1c7f02491d7f8249237f282c27187fa718147f282c278223147faca7a814087f282c2723087f282c23271d087f9d08077f1d1c077f9c07067f,0x94492c7f1dac9449487f481449237fc81d0b7f0b491d7f8b49027f94c88249347fc9340e7f149433237f4849237f8e340b7fb48e0b077fb48b8e07037f340787c90b8b0e8e48037f344822037f2233037f03b49423c88249337fc9330d7f8d33317f8d31307f,0x4828187f281849487fc8281d7f9d98c948147f4823147fa81d2349147f492c187f]) (.S [0x1b1b187f9fc99e9b18147f1f18491e1b941414027f0248147f8248347f02b4c848823434337f344802b33333307f3448347f148234330248027f34143302c84848327fb248317fc8b231307f31334832b0b3c830302d7f,0x1b9e1b1e1f1e7f1e1b491f7f9f9e491d7fc91d1c7f9dc91c1b7f1f1d1c491e9b9fc99e1b187f])))) (.X [0x10241149247f1f11052431293f2d1230363a263e46014832092e101e25422a2f473dc949491d7fc91d1c7f9dc91c1b7f1d1c491e9b1b1b177f24252617097f181b97a4a69e9ba51717137f,0x81c8b2898290a5aabd2d297f9185b1b487bfb5ad88b0ba86beb381c8b28290bba5c2bd29247f033129343f352d30363a043e3733014832022e3b3c2a2f3da41249247f,0xa98abf8681c8b289828d31307f0a050906013f483e31300531340a3f063e3301483209022e0db0b48ab586b3c882ae8d8e30302d7f9185b1b48abfb5b086beb32d297f,0xdb33333307f3231107f9031307f87882f057f0501322f7fa6af4848327f01483f312e7f01483f31257f3f0102483e3330247f25b00602013f489190a530297f9185a4a98aad8681c88982aea58d32317f85a431307f,0x2632017f9e18177f0248027f0148017f11050338070a3f0812363a0f063e37490109020c103b3c0d453dc84848347f2e2533027f0602342f7f91a48a86c848829034337f3433340a06480210b3330d7f,0xae0a097f09312e7f2e25097f2e33067f822d017f8a8b2f097f09322f7f0234267f892f267f941e1b7f] 60 61 536870912 (.S [0x80f064346c649090c100b3b423c0d0e363a367f033f3a043e01023d367fa4adaea53e307f1124292d363a0f4910420d0ebd8303070a08b084040f06020c0b0d0e3d3e3d7f,0x3c3a247f1103240a3f040f49c90109020c100b0d0e3d3a7fc93d3a247fa43f3a01423d297fa43d3a297f11070a083a0f060102100b420d3d0e36297fa4a949367f2429b6110524a4070a3a367f,0x3a04863e46014802820c428d3d490f7f11918583b1b4870a8abfb5ad088892b0b6848fa60686bec60181c8b28902828cae10908ba5c20d8daaafc78e49247f3b3a247f,0x363a3e46423d110e7f050383313407870a3f3526060148320902100b8b250d2f470e8e49117f292d3024117f29360f087f053f08363a043e014802423d0f0c7f05298a3f0836490f7f,0x3e46490148320902423d100d7f0334070a3506020b0d0e90053129348a0a3f352d12302686063e0148320982028d0d2f1011107f3f3e370148023b3c36247f29b530110e7f,0x2f0e0206027f11243129343f2d363a49014832022e0b2f3d0e0a067f1105243129343f2d363a063e49014832022e422f3d0e0d0a7f1105243129b4340a3f2d363a06100d7f,0x81c807027f9034027fb6babebd0404037f88b6ba84bec8bd0303027f03383134073f2d08363a04263e3748320c2e0b3b253c452f3d821124312934072d082649322e0b2506027f,0x2fbd48027fbfbebd0b037f919035037f81c808037f3f353e3d831135080307037f1103293f35363a2f3d0b077f11050329073f35363a3e01422f3d0e0b7f110503073f35303e46010b09100e7f,0xad3f317fa4b1a9adb0c9aea548327f2431a92d08b6ba0f263e370c2e3b252f3d483f7f9185b8a4b1a9bfad92b6ba8fa62686beb7c98101b232898cae90bba5bcc5af48027f,0x8a0abfb6bec9c8898c0c900b8dbd8e05017f1105070a081226064349090c100b25420d0e8124292d26492e252f0148017fa4ad3f3d7f2f48067f070a08060c0b0d0e02017f3f31247f,0xc3c8c2c5afbd08077f0d0e09017fa9bf88b6bac3c8c2afbd07067fa987bf88b6bac3c8c2afbd06017fbfbec2bd0a057fbfbebd0a017f0a0c0b0d0e89bfb6babec9c8908dc5bd8e0909057f,0xaa3b297fa4a9a5aa3b2d7fae3b3e2d7f053e01093f2d7f08013b3a297f888f8c3d047f363a3e3d84360408047f080c047fc6bd0d097fbfbec2bd0b0a7fbfbec646bd0c0b7f85bf8b0c0a7f858c8bbd0a097fa9bfb6ba08077f,0x44a537247fa4a537297f878e3d037fae09017f852d2e2f017f88452f7f8e3e097fbfbe0b017fa5382a7f2a3c387faa3c3b7f0f0c0b0e3f3e7f0e49307f3d0c087fa4a5aa3c2e7f0810482f7f0508014810453f2f7f3caf3f2e7f3f0148093e2e7f373b297f,0x8842297f342f107f8c3f087f3f45087f4537247f868d3d027f8d3d017f242936087f8836047f09492d7fb7453f7fc8493d7f892d017fbe0e037f2d2f057f8c3a047fbebd0a027f8f8c3e047f3e01483d247f3f01483c38267fa6454738257f383f3e01483b3c37257f,0x3d0f0c7f3643423d087fbd08077f878c3d0b7f8f8b3d0e7f4849117fc849017f8c3f3e7f3e0f0c7f8c3e0b7f8f8b3e0e7fbd07067f868b3d0a7f8a8e3d0d7fc812017f903f017f904948017f460f0c7f8f460e7f8e460d7f8c3f017f88363a420c7fc20c0b7f8e3e017f453f247fc20c087f,0x363a017f8136097f363a057f0946367f8589360c7f85893a0c7fb6460c7f363a463d0c7fbd0c0b7fbd0b0a7f3d3e0a7f8a3e0b7f0b3f3e7f8b3f0c7f8c3f017f0c3a017f444543247f0543367f8581893a2d7f2d0c423a7f2d3ac24243427fa4b6c243087f433d087f3d0c087f,0x2526017f1048267f014809103f267fa63f257f3f01483e257fbe25247f3e3f247f3f01483c267fbc26257f3f3e01483c3b257f3ea53b247f3b3c247f0945267fc526257fa545447fa544247f4445247f3f3c4548247fc824017f0136247f8136297f8129247f24293a017f,0xb64910017f92312e7fb1922e2a7fb192ae2a257f113112c8ae2e2a49257f114947257f4726257f2e2526017fae2e26097f8189c726107f92b626c90148107f314830107f90300e7f0148117f48908e30117f3035117f9135107f353034107f8926017f,0x4849057fc9483a7fbac849367fc936017f850148367fb6ba3a48097f36810949487fc9482e7fae48017f2e25017f2511017f2512117f2548127f9248317f9231107f8149487f113610017f]) (.S [0xc91f117fc94911107f11499010100d7fc91f1e7f8d100a7f908d0a067f8a908d06027f1f499e1e1e1b7f9b1e187f9e9b18147f181e1b941414027f0a1406100d82140248027f9482483f7f94c8823f3e7fbf3f94c84882023e3d7f]))))⟩
noncomputable def E13 : Ct := ⟨1, 1, 78, 0x73726867665f5e5d5c555351504f4e4d464544434241403f3e3d3c3b3a393831302f2e2d2c2b2a292827262524232221201f1e1d1c1b1a19181716151413110e0d0c0b0a09080706050403020100, 0x1c0f02be07fff03fffffffa7fff, 0xff7f1f441f8800ffff7fdddfff38, (.X [0x3a4d3a7f314e317f304e307f1b4e1b7f174e177f024d027f014d017f] 6 7 256 (.S [0x4d810107017f814d027f4d824d0207027f4d0201874d010708077f]) (.X [0xcec7c6c1c0bfbcbbb8b7b6b1b09e9b9a97968f8e8b8a86838209087fcec6c0bfbbb7b6b1b0a59e9b9a99979695938f0f8e0e8d0d0c8b0b8a0a890986848208077f,0xc08027f304e17161508037fcec9c8c7c6c3c2c1c0bfbebdbcbbbab9b8b7b6b1b096858483820b0a7fcec8c7c6c2c1c0bfbdbcbbb9b8b7b6b1b09b978f8b868483820a097f,0x8631307f8319157f86300b7f960f0a7f930c077f850f0b7f494846177f83841a167fc7c6170b7f0f0e0a047f864e4e0b7f83848531307f8384851b177f304e170a057f8f8e8d13087f0f0e0d09037f304e171609047f0f0e0d08027f] 10 22 4 (.X [0xf493e7f0f483d7f0f473c7f0f463b7f861b177fc9c8c7c60f0b7f918a8887300b7f4d494847463e3d3c3b3a3938373631301b86170b7f] 6 18 4 (.X [0x8a884d077f4dc545443f3e3b3a393837363534333231820713077f] 1 6 2097152 (.X [0x363534333231252423221b19181716151406050403824d3a3938373635343332312b2a292827262524232221201f1e1d1c1b1918171615140b08810207027f,0xcec3c2c1c0bfbab9b8b7b6b5b4b3b2b1abaaa8a5a4a3a2a1a09e9c9b999897969594938f8e8d8c8b888685814d027fcd024e4d44434241403f3a3938378207027f,0x201f1e1d1c1b1a191817161514130f0e0d0c0b080702813a39383736014d017fc3c2c1c0bfba06057fc2c1c0bfbab98605047fc1c0bfbab9868504037fc0bfbab986858403027f,0x884d077f0b0802017f98938c40017f999c988d938c41017f9a9d998e9f9c8d42017fcebfb1a4a3a299171615141307017f9b9e9a8fa09d998ea19f9c988d8c43017f87014e35323121814d017f,0x933f077f8b3a017fbf13017f3a4d3a7fc1c008017f8b4d077f] 0 76 8 (.S [0x13b14e4d370b3136317f4e310bb64e0b3637367f4e36310b38377f4e3736310b39387f4e383736310b3a397f4e39383736310b4d3a7fceba3ab939b838b737b636b13197969594934d017f,0x4d0201934d011314137f4d130115147f4d14130116157f4d1514130117167f4d16151413014e177fcd814e0b7f4d1716151413cecd97969594938b0b4e4e317f4d314e4d3717161514b137317f,0x824d137f8213017f]) (.S [0x9716157fce979615147fce97969514137f4e3631251716151493b6a51313017f31242322194d077fce4e3532312b2a2825a121a0209e1e1c9b1b9919981893138f8e8d8c88874d017f,0x44434241403f3e3a393837360605040302b10e0d0c314e317f1b4e1b7f0f4e317f4d434241403f3a383736353332312b1e1d1c1b1a19180f0e0d0c01ce4e4e177fce17167fce16157f,0xc3c2c1bfbab9b8b5b1ab988c828137367f4d44434241403e3a39383735322b2a292827261e1d1c01b6c4beb5b29e9d9c9b9a9998938f8e8d8c8236314db136317f,0x1bacd4dc2c1c0bfb4b3b2b1abaaa9a8a7a6a5a48582813a3a397fcdc3c1c0bfbab3b2b1a9a7a6a4828139387fcdc3c2c0bfbab9b5b2b1aba6a3998d828138377fcd37367f,0x32312b2a282521201e1b0f064d437fb5abaaa9a8a7a5a48685433a7fcec343c242c141c040bf3fbeb8b7b6b5b4b3b2b10605023a4e2b2a2928272625240605ba4d3a7f,0x32312827262524231e1d1c1b1a190f0e0d0605044142417f4e41403f3837363332312a2928272524201f1e1d1b1a0f0e060543427f4e4241403f3938373634334d437f,0x36312b2a29282726252423221e1d1c1b1a1918130f0e0d0c08bf130806050403023f403f7f4e3f36312524231b1a19180f0c08060504034041407f4e403f373642417f,0xf8e0e8d0d8c0c8b0b8808870786068505840483038202014e317fce4e4d4341409e1e9d1d9c1c9b1b9a1a991998180f0e0d0c080605040302013f4e37bf3f317f,0x2010e0d7f4d433e3837363533322b251b130d0c0807040302010f0e7f4d3e383736353332130e0d0c080705040302014e0f7f86310b7f0b4e067fcdc1c0beb8b7b6b5b3b28f4e317f,0x242322190e0c077f870c443e1308070403028c4d4443413e3736353224231b1a19138707048202010c0d0c7f4d44433e383736353332241b1a130c88080783030e0d7f,0x988f4d0c7f820e087f23190d077f023a357f3837353a017f81180c7f2b2a29a828a727a626252423221e1d1c1b1a191813013f367fcd19820d087f311a19180e0d08037f0e0d04030c087fcdc444be3e0c077f,0x9841327fb6b2a8a7a6a59e9d9c9b9a9941377f4d4441020140327fb29e9d9c9a999840317fb1a4a39e9d9c9b9a9998b240367f419a999837317fa540367f4d43414039383706311b7f85310f7f0c4d3e7f,0x344d027fb44d397f0135327f980c024d357f4d1e1c1b19180c020143357fb5a19e9c999843347fb4aba19e9b43397f4d430242347fb4a1a09f42337fb3aaa9a09f42387f4d420241337f44b3a09f9e9d9c9a9941327f,0x999a38317f8f403f7f8223077f8419087f8819077f87240e7f851b0f7f84310e7f84831a0e7f8281190d7f8e8d413f7fab41397fab40387fcd4dab4e367fb141367f33392b7f32382b7fa6413a7f8222077f311a190d037f3119180e0c027fc118017fcdc1c04e3f7fa9423a7f,0x319187f838219047f041a197f841a057f051b1a7f851b067f06311b7f8631057f8531047f8431037f414037328382310c7f358f0c02014d317f403f360c7f35b118130c02014d367f324d027fb24d377f8224077f851a047f841a037f0c3e367f334d027fb34d387f,0x2319180c40027fc44032027f82401e7f82401d7f82401c7f37322827261e1d1c9341027f8241337f8241207f82411f7f38332a29201f42027f8242347f8242217f342b2143027f8243357f363534333221201f1e1d1c18027f8218037f,0x938e8125027fb8a9a724027fb8a623027f252423a22222027f4e4036311b1a1998c1b7b5b3811818027fc438372b2a2928272625242322189336027f0e0d31027fc440b6130c027f3631252440027f,0x8c18017f383736b1311e1c1b191835017fb535b232311b190f0e0d0c017f4d444137351301360c7f322b1e1d1c1b1a1918c04040027f8e8d38027f8e8d8c37027fabaaa80e027fc1b8abaaa825027f,0xb7b6b3b11b1b1a7fcec1c0b8b7b6b3b19b1a197fcec1c0b7b6b3b19b9a19187fc125137f1336257fce4eb2b19b8f8d4d0c7fb2440c7fbfb19b9a998e8d370c7f3231350c7fb71b1a19180c7f4193c113130c7f,0xb728277fc1bfb8b7a827267fb8abaa8e8128257fb8a927247fb825247f3f372827a6b82626237fb8a524237fa5a423227fcd402b811b0f7f4dc00f0e0d4e1b7f9b37317f41382b2a28251b7f2b2a28259bcec1c0b81b1a7f,0x8e8d41317f3833312b2a281bc14141027f8241327f3244027f4e2b1e1d1c0f40327fcd4d419e810137317f4e4140383332ab9e8e812b2b2a7fc1b82a297fab9e8e812a287f41382aa92929277fc1bfb828277f,0x1b4d0d7f9c19027f821c1c017f8219017f1e1c1b190f0e0d017f8d4d377f0d8d37017f2a380e7f2b2a2841387f28370e7f373f287fcd9b8e8d38337f4d38ab2b0e0d4e337f4e2b1b0e0d41337fcdb838b3ab2b9e9d9c0f4e327fce41317f,0xf0e017f2b012a0e7f8e2b287f2b2a281b0e7f9b0e017f2b011e0f7f2b0f4e1e7f1e37017f1e320f7f2b012a1e7fceb21e1d7fceb29e1d1c7f9e81371b7f1b36017f9e8e812a1b7f8e281b7f37362b2a2801381b7f4e321e1d9c1c1c197f9b380d7f0d4d387f,0xe2b0f7f8f2b017f812b1b7fab0f017f811b0e7f])) (.X [0x2e2d2c1b0f0e0d06048c0c0c077fc513027f0b0a07017f31301b4e171a1619151814074e3f3631301b1a191817161514040387cebfb6b19b9a9998138f8c8483810707027f,0x3c3b3a3631301b1a19181716151413ce918c4e4e0f7fce4ebfbebdbcbbb6b10f0e7fcebfbdbcbbb6b1ae8f0e0d7fcebfbcbbb6b1aead8f0d0c7f8d0c4e3f3b373632318c0e0c7f,0x314e317f304e307f174e4d3e3dce4e177f] 1 18 4194304 (.S [0x1398131819187f18131a197f1918131b1a7f1a1918134e1b7f9b9a99984e177fce17167fce9716157fce979615147fce97969514137f4e1b1a19181716151493ce4e9b1b9a1a991998181313027f]) (.X [0x3e3b45017f144502017f17161513017f868584834d027f4e4d453f3e3d3c3b3a393837363534333231301b1a1918171615148113027f] 1 76 16777216 (.S [0x14e0f7f9b9a99988f0f814e177f0f0197ce1717167fce9716157fce979615147fce97969514137f814e077f4e1b1a19181716151493071313017f4e1b1a191817130f07811713014d017f9793814d027f,0x718017f81130193871318137f1307981307011819187f181307011a197f19181307011b1a7f1a19181307014e1b7f811b0f7f1b87814e0f7f]) (.X [0xbe3ebd3dbc3cbb3bba3ab939b838b737b63635b434b333b232b131b030afadac9b97969594939212911190108f0f8c0c8b0b8a0a88088786858483814d027f,0x74d367f3a4d3a7f014d3e7f07014d3b7fb1b0be07027fce4d027f] 48 53 16 (.S [0xb4b398918c823232317f4e4d3e3d3c3b3a393837353433321b1a19181716151413110f0c0a0806050403b13f3a393837b0110f0c0b0a080706050403023136317f,0x11617167f4d3e3a1816151413080705040302014e177fcd8a888785848382814e0b7fcdbfbebdbcbbbab6b03097969594938b0b8a888606858483824e317fcdbebdbcb532317f,0x2304e307f3a3938373631307f4d3e01931b18011314137f4d3e3b3a393837130702011415147f4d3e3c3a393818141308070302011516157f4d3e3a3918151413080704030217167f,0xcdbeb59a99988c8234337fcdbebdb5b499988c8233327fcecd3fbebdbcbbbab9b8b796959491868236307f4d3f3e3d3c3b3a39383736110603b04d3f110a080706034e307f,0xac96959492918c823a3a397fcdbfbebaafadac9695948c8239387fcdbfbebdbab9ac9695948c8238377f364e067fcdbfbebdbcbab9b8969594918237367f9a999892918c823535347f,0x333231301b1211100f0c0a08060504034d3e7fbfbebdbcbbaf2fad2dac2c9616951594144d3a7f1a191812110cb512110c02353a357f3516151412110cbacdbfafad3a397f,0x17150f0c080604033b3c3b7f4e3f3b37363231301b17100f0c080604033d3c7f4e3f3c3b383736333231301b1711100f0c080604033e3d7f4e3f3d3c3b39383736344d3e7f,0x19181514037f188314027f3f811b0113017f903c377f1110b23c1110023237327f3c3211103b377fcebf3e9b1b98188f0f8c0c3b367f3f373632311b1811100f0c01bb4e3f3631301b183c3b7f,0x943b307f3f3b311b7fce9695944d137f8718147f863e367f8330067f3b361b4e067f4e3e3b301b17067f2e1b8617057f4e1b1a1716057f2f2d1a8887858216047f4e1b1a19181615047f2c1987848215037f4e301b1a14037f,0x9b3e3b7f3d913c107f3d3c3b107f8e2e0f7f2e908c873b0f7f343e027f333d027f96943e137f928c3e357f8e2e057f8d2d047f8c2c037f903d3b7f91023c327f983f317f988c023b317f3c3b32107fbe0f4e3b7f923e397f913d387f0201bf873f3f307fce953b307f,0x8233327f3f32319895948c888783813b027f3b31304e027f060c017f0c4e067fbe8c87824e4d7fcd4dbe4e307f8234337f8233327f0c3e3b7f8c3e127f923e117f913e3d7f913e3c7f913e357f913d107f0c4d3e7f4d3e2c0c7f8c2c0d7f0d2d2c7f8d2d0e7f0e2e2d7f,0x941a037f1b831a157f311a19027f311b1a8219147f1b4e077fbebb811b067fce96861b057f851b1a7f1b95851a047f1b1a19047f1b1a948419037f1b1a1918037f8718137fbfbb1a19969593848318027f1a191835027f8235347f8234337f,0xa07017f073f017f834e077fceb0951588033b077f9431027f3f948231077f1604983fbb1818077f3f310f077fbb840c077f3f3e3b31180f0c011b077fbb31871b147f941b037f831b157f951b047f841b167f82311a7f311b821a147f831b1a7f,0xce4e3b2f2d8a0a854d047f4d3b15047fcd15027f0402951518157f15023b187fce3e308a0a85844d037f4d3e14037fcdbe14027f0302941431147f8330087fb03016158308027f083b027f8a3e017f3e813e013b017f3e3b07017f,0x854e3e7f853e0a7f4e3e0a4d057f4d3e16057fcdbe16027f0502961618167f9816027f8216077f9618047f189607047f040c077f0c3b047f8a3e307f853e2f7f853e2d7fafad05047fb03e037fbe044e3b7f843b067f8a0a830330067f3e86063b307f]) (.S [0x36bb363b3c3b7f3b363d3c7f3c3b363e3d7f3d3c3b364d3e7fbebdbcbb4d3a7fcd3a397fcdba39387fcdbab938377fcdbab9b837367f4d3e3d3c3b3a393837b6cd4dbebdbcbb3636317f]))))) (.S [0x9615147fce97969514137f4e3a39383736353433322b2a28262522211d1c1918171615140f0e0d0c030193cdbe3e3d3c3bbab9b8b7b6abaaa8a6a5a28382811313077f,0x1b180f0e0d0c01ce4e4e177fcecabfbeb6b5b11b1a7fcecabfb6b19b1a197fcecabfb6b19d9b9a19187f4e3f3b363231261d1c1b1a190f0e0d98871818137fce17167fce9716157fce9715147f,0xbc3cbb3b8782024e0b7fcd4dca4abf3f3e36282726a5258f0f8e0e8d0d8c0c8b8a89888703820281014e4d4a3f3a3938373635343231282726251e1d1cce4e1b7f,0x3a39383736353432312b25211b18130d0c8909080702010f0e7f4d3e3d3c3b3a3938373534321d1c18130e0d0c0a09080702014e0f7f3631251b0f7fcd4dbe3ebd3d4e0b7f,0x3c3b3a39383736353432312b2a282625211b19931387078202010c0d0c7f4d3e3d3c3b3a39383736353432312b2a25211b18130c080702010e0d7f4d3e3d3c3b0f0e7f,0x35343332312b2a28262522211d1b1918130d0207027f4d3e3d3c3b3a39383736312b2a282625221b1918930f0e0d02010c077f3e3d3c3b13080703028c4d3e3d0d0c7f,0xa8a6a5a2a19d9998938d8c87814d027fcdbebdbcbbb5a59b98930303027f4d434241403f3e3d3c3b3a393837363534333231252203824d3e3d3c3b3a3938373607027f,0x812a287fcecdabaaa29b938c8128257f4d3e352b2a2801a5beb5878325251b7f19930d087f3e3d3c3b3583250308037f250d03010c087fc3c2c1c0bfbab9b8b7b6b5b4b3b2b1abaa4d027f,0x934d077f87190d7f81180c7fcdbab9b8b7b6a5181307017f3d3c3b02017f3d3c3b3534211d19180d0c08070302813d3c3b3a39383736014d017f39abcda2938c812b2b2a7fcdaba2938c2a287f,0x8c878137367f4d434241403b3a3938373201b6bbb2873636317f4d434241403f3b3a393837362726b1314e317fa2392b7fa7a6311b7f2726281b7fce8f180d7f8a1b0f7f1e1b1a0e097fbebdbcbb4d077f,0x81014d3a7fcd4dc2c1c0bfb4b3b2b1a2938d8c87813a397fcdc3c1c0bfbab3b2b1938d8c878139387fcdc3c2c0bfbab9b2b1938d8c878138377fcdc3c2c1bfbab9b8b19337367f,0x980d0c13017f3d3c3b35342b28262522a1219d1d99199818138d8c4d017fc343c242c141c040bf3fbe3ebd3dbc3cbb3bb8b7b6b5b4b3b2b122138d0d8c0c87074d3a7f,0x34b2328f8d88180c7f3ab636353432b12ba525222198188d834d0c7f251d19184d077fcd938c22017fcdbdbcbb3534a62221888318017fcdbab6aba525221808030c017fbaaba6a213017f,0x32314d437fb4b3b2b143357fa5833e357f433e2503014d357fbe25247fa524237fa5a423227fb5b4b3b24d187fbe8335137f133a357f26252423a2baaba62222137fb5b4b3b23226a19d1d9c1c1918137fce4cb5180c7f,0x3d3c3b18037f0135347f39353a017f8c21017f012b217fb2a7a64e317f4e4027263f317f4e312726bf3f403f7f3f363141407f403f3736323142417f41403f38373633323143427f4241403f3938373634334d437f,0x3c0702bb3b3b367fb240367fa84d2b7f8c34017f0139347f39343a017f34813a0c7f8c3a227fcd2b0c7f8c2b227fce28277fcea827267f4e2827a62626227fa8321e7fceb21e1d7fceb29e8f1d1c7f4e321e1d0f9cce8f1c1c187f8719137f034d257f,0xe4e1e7f0d4d287f891b0f7f8919087f073e257f8819077fa53e037f83250c7fa80d017fb44c437fb443397fb34b427fb342387fb342417f4ab341327fb241377fb241407fb240317fb140367f873e027f8783823e3d7fbe8783823d3c7fbebd87833c3b7f3c3b3e3dbb3b027f,0x8718087f0819187f871d197f888719097f091a197f891a0a7f0a1b1a7f8a1b097f091e1b7f891e0d7f871d0f7f8d871d0e7f0e1e1d7f1e280d7f1d8e8d891e0f7f280f0e0d4e1e7fa8289e4e327fb24e4a7fb24a337f334b4a7fb34b347f344c4b7fcc340c7f8c34217f8c21187f0f25077f,0x871d197f871d0d7f1d190d18077f])) (.S [0x36310f0e0d0c01cecdc3c2c1c0bf968f8e8d8c8b8a8988878682814e4e177f4e434241403f0f0e0d0c0197cecdc3c2c1c0bf8f8e8d8c8a89888786828117170b7f,0xc09080702010f0e7f4d433a3938373696160e0d0c0a09080702014e0f7f4d434241403f864d060b067f4d434241403f3a96870682024e4d434241403f3a393837ce4e0b7f,0x207027f4d403f3a393837361702010c077f170807028c4d434241403a39383736170702010c0d0c7f4d4342413a39383736170c080702010e0d7f4d43423a39383736170d0f0e7f,0x8504037fc3c2c1c0bfbab9b8b7b6979594938b8a898887814d027fc0bf86858403027f4d434241403f3a39383736151406050403824d3a39383736171514130a090807027f,0x3f380e097f978b8a89884d077fcdc0bf1715141307017f15141307813a39383736014d017f403f370d087f434241403f3a3938370d0c087fc3c2c1c0bf06057fc2c1c0bf8605047fc1c0bf8604037f,0x14d3a7fcd4dc2c1c0bf8a8988813a397fcdc1c0bfba89888139387fcdc0bfbab9888138377fcdbfbab9b88137367f4d3a39383701b63636317f3f36b1314e317f164e3f7f4241403f390f0a7f41400e097f,0x41403f171514130b0a09080643427f4241403f171514130b0a0908064d437f8b8a8988433a7f97179515941493134d017fc343c242c141c040bf3f8b0b8a0a89098808814d3a7f,0x9514137f3f17161514931313017f9616951594143f317f3117161514130a09bf171514130b0a090807063f403f7f3f171514130b0a09080641407f403f171514130b0a09080642417f,0x83f077f8887073f097f898887073f0a7f8a898887073f0b7f8b8a8988873f177f8b3f067fbf17167fbf3f9716157fbf979615147fbf979614137f])))⟩
noncomputable def E14 : Ct := ⟨1, 1, 78, 0x73726867665f5e5d5c555251504f4e4d464544434241403f3e3d3c3b3a393831302f2e2d2c2b2a292827262524232221201f1e1d1c1b1a19181716151413110e0d0c0b0a09080706050403020100, 0x1c0f027e07fff03fffffffa7fff, 0xfffd1f441f8800ffff7fdddfff38, (.X [0x3a4d3a7f314e317f304e307f1b4e1b7f174e177f024d027f014d017f] 6 7 256 (.S [0x4d810107017f814d027f4d824d0207027f4d0201874d010708077f]) (.X [0xcec7c6c1c0bfbcbbb8b7b6b1b09e9b9a97968f8e8b8a86838209087fcec6c0bfbbb7b6b1b0a59e9b9a99979695938f0f8e0e8d0d0c8b0b8a0a890986848208077f,0xc08027f304e17161508037fcec9c8c7c6c3c2c1c0bfbebdbcbbbab9b8b7b6b1b096858483820b0a7fcec8c7c6c2c1c0bfbdbcbbb9b8b7b6b1b09b978f8b868483820a097f,0x8631307f8319157f86300b7f960f0a7f930c077f850f0b7f494846177f83841a167fc7c6170b7f0f0e0a047f864e4e0b7f83848531307f8384851b177f304e170a057f8f8e8d13087f0f0e0d09037f304e171609047f0f0e0d08027f] 10 22 4 (.X [0xf493e7f0f483d7f0f473c7f0f463b7f861b177fc9c8c7c60f0b7f918a8887300b7f4d494847463e3d3c3b3a3938373631301b86170b7f] 6 18 4 (.X [0x8a884d077f4dc545443f3e3b3a393837363534333231820713077f] 1 6 2097152 (.X [0x3534333231252423221b19181716151406050403824d3b3a3938373635343332312b2a292827262524232221201f1e1d1c1b1918171615140b08810207027f,0xc2c1c0bfbab9b8b7b6b5b4b3b2b1abaaa8a5a4a3a2a1a09e9c9b999897969594938f8e8d8c8b888685814d027fcd024e4d44434241403f3b3a393837368207027f,0x17161514130f0e0d0c0b080702813a39383736014d017fc4c3c2c1c0bfba0606057fc4c2c1c0bfbab98605047fc4c1c0bfbab9868504037fc4c0bfbab986858403027fcec4c34d027f,0x9c988d938c41017f9a9d998e9f9c8d42017fcebfb1a4a3a29998171615141307017f9b9e9a8fa09d998ea19f9c988d8c43017f87014e35323121201f1e1d1c1b1a1918814d017f,0x933f077f8b3a017fbf13017f3a4d3a7fc1c008017f8b884d077f0b0802017f98938c40017fc119017f] 0 76 8 (.S [0x13b14e4d370b3136317f4e310bb64e0b3637367f4e36310b38377f4e3736310b39387f4e383736310b3a397f4e39383736310b4d3a7fceba3ab939b838b737b636b13197969594934d017f,0x4d0201934d011314137f4d130115147f4d14130116157f4d1514130117167f4d16151413014e177fcd814e0b7f4d1716151413cecd97969594938b0b4e4e317f4d314e4d3717161514b137317f,0x824d137f8213017f]) (.S [0x9716157fce979615147fce97969514137f4e3631251716151493b6a51313017f3124232219184d077fce4e3532312b2a2825a121a0209e1e1c9b1b9919981893138f8e8d8c88874d017f,0x4241403f3e3b3a39383736250605040302b10e0d0c314e317f1b4e1b7f0f4e317f4d434241403f3a383736353332312b1e1d1c1b1a19180f0e0d0c01ce4e4e177fce17167fce16157f,0xbab9b8b5b1ab988c828137367f4d44434241403e3b3a39383735322b2a292827261e1d1c01b6c4bebbb5b29e9d9c9b9a9998938f8e8d8c8236314d4443b136317f,0xc2c1c0bfb4b3b2b1abaaa9a8a7a6a5a48582813a3a397fcdc3c1c0bfbab3b2b1a9a7a6a4828139387fcdc3c2c0bfbab9b5b2b1aba6a3998d828138377fcdc3c2c1bf37367f,0x2a282521201e1b0f064d437fb5abaaa9a8a7a5a48685433a7fcec343c242c141c040bf3fbeb8b7b6b5b4b3b2b10605024d3a7f4e2b2a292827262524060501bacd4d3a397f,0x2524231e1d1c1b1a190f0e0d0605044142417f4e4441403f3837363332312a2928272524201f1e1d1b1a0f0e060543427f4e444241403f39383736343332312b4d437f,0x26252423221e1d1c1b1a1918130f0e0d0c08bf44130806050403023f403f7f4e3f36312524231b1a19180f0c08060504034041407f4e44403f3736323128272642417f,0x8808870786068505840483038202014e317fce4e4d44434140259e1e9d1d9c1c9b1b9a1a991998180f0e0d0c080605040302013f4e3736312b2a292827bf3f317f,0x2b251b130d0c0807040302010f0e7f4d3e383736353332130e0d0c080705040302014e0f7f448631060b067f0b4e067fcdc1c0beb8b7b6b5b3b28f0f8e0e8d0d8c0c8b0b4e317f,0x8070403028c4d4443413e3736353224231b1a19138707048202010c0d0c7f4d433e383736353332241b1a130c880807830302010e0d7f4d433e3837363533320f0e7f,0x353a017f81180c7f2b2a29a828a727a626252423221e1d1c1b1a191813013f367fcd19820d087f311a19180e0d08037f0e0d04030c087fcdc444be3e24232219180e0d0c443e138c0c077f,0x44b29e9d9c9a999840317f44b1a4a39e9d9c9b9a999840367f02bb3b3b367fb240367f413b9a999837317f444036257f4d43414039383706311b7f85310f7f3e988f4d0c7f820e087f23190d077f023a357f38373a017f,0xb5a19e9c999843347fb4aba19e9b43397f4d430242347fb4a1a09f42337fb3aaa9a09f42387f4d420241337fb3a09f9e9d9c9a999841327fb6b2a8a7a6a59e9d9c9b9a9941377f4d4441020140327f,0xab41397fab40387fcd4dab4e367fb79844367fb141367f33392b7f32382b7fa6413a7fa544317f8222077fc418077f311a190d037f3119180e0c027fc118017fcdc1c04e3f7fa9423a7f344d027fb44d397f0135327f980c024d357f4d1e1c1b19180c020143357f,0x8f0c02014d317f44403f360c7f35b118130c02014d367f324d027fb24d377f8224077f851a047f841a037f0c3e367f334d027fb34d387f999a38317f8f403f7f8223077f8419087f8819077f87240e7f851b0f7f84310e7f84831a0e7f8281190d7f98443f7f8e8d413f7f,0x1f1e1d1c18027f8218037f0319187f838219047f041a197f841a057f051b1a7f313b027f4144257f413744187f9844367f3244027fb7b6a5443f7fc1bf3bb2988c44317f851b067fc41b31067f8631057f8531047f8431037f44414037328382310c7f314d357f,0x130c027f3631252423190c40027f8240327f82401e7f82401d7f82401c7f8225187f37322827261e1d1c189341027f8241337f8241207f82411f7f38332a29201f42027f8242347f8242217f342b2143027f8243357f36353433212018027f,0x8c37027fabaaa80e027fb8abaaa8938e8125027fb8a9a724027fb8a623027f252423a22222027f4e4036311b1a1998b5b3811818027fc438372b2a2928272625242322189336027f0e0d31027f40b60c027f,0x31350c7fb71b1a19180c7f4193c113130c7f8c18017f383736b1311e1c1b191835017fb535b232311b190f0e0d0c017f4d444137351301360c7f322b1e1d1c1b1a1918c04040027f8e8d38027f8e8d37027f,0x28251b7f2b2a28259bcec1c0b8b7b6b3b11b1b1a7fcec1c0b8b7b6b3b19b1a197fcec1c0b7b6b3b19b9a19187fc125137f1336257fce4eb2b19b8f8d4d0c7fb2440c7fbfb19b9a998e8d370c7f0c35327f,0x812a287f41382aa92929277fc1bfb8b728277fc1bfb8b7a827267fb8abaa8e8128257fb8a927247fb825247f3f372827a6b82626237fb8a524237fa5a423227fcd402b811b0f7f4dc00f0e0d4e1b7f9b37317f41382b2a251b7f,0xb838b3ab2b9e9d9c0f4e327fce8e8d41317f3833312b2a281bc14141027f8241327f3244027f4e2b1e1d1c0f40327fcd4d419e810137317f4e4140383332ab9e8e812b2b2a7fc1b82a297fab9e8e2a287f,0x4e321e1d9c1c1c197f9b380d7f381b4d0d7f9c19027f821c1c017f8219017f1e1c1b190f0e0d017f8d4d377f0d8d37017f2a380e7f2b2a2841387f28370e7f373f287fcd9b8e8d38337f4d38ab2b0e0d4e337f4e2b1b0e0d41337fcd4e327f,0xe2b0f7f8f2b017f812b1b7fab0f017f1b0f0e017f2b012a0e7f8e2b287f2b2a281b0e7f9b0e017f2b011e0f7f2b0f4e1e7f1e37017f1e320f7f2b012a1e7fceb21e1d7fceb29e1d1c7f9e81371b7f1b36017f9e8e812a1b7f8e281b7f37362b2a2801381b7f])) (.X [0x2e2d2c1b0f0e0d06048c0c0c077fc513027f0b0a07017f31301b4e171a1619151814074e3f3631301b1a191817161514040387cebfb6b19b9a9998138f8c8483810707027f,0x3c3b3a3631301b1a19181716151413ce918c4e4e0f7fce4ebfbebdbcbbb6b10f0e7fcebfbdbcbbb6b1ae8f0e0d7fcebfbcbbb6b1aead8f0d0c7f8d0c4e3f3b373632318c0e0c7f,0x314e317f304e307f174e4d3e3dce4e177f] 1 18 4194304 (.S [0x1398131819187f18131a197f1918131b1a7f1a1918134e1b7f9b9a99984e177fce17167fce9716157fce979615147fce97969514137f4e1b1a19181716151493ce4e9b1b9a1a991998181313027f]) (.X [0x3e3b45017f144502017f17161513017f868584834d027f4e4d453f3e3d3c3b3a393837363534333231301b1a1918171615148113027f] 1 76 16777216 (.S [0x14e0f7f9b9a99988f0f814e177f0f0197ce1717167fce9716157fce979615147fce97969514137f814e077f4e1b1a19181716151493071313017f4e1b1a191817130f07811713014d017f9793814d027f,0x718017f81130193871318137f1307981307011819187f181307011a197f19181307011b1a7f1a19181307014e1b7f811b0f7f1b87814e0f7f]) (.X [0xbe3ebd3dbc3cbb3bba3ab939b838b737b63635b434b333b232b131b030afadac9b97969594939212911190108f0f8c0c8b0b8a0a88088786858483814d027f,0x74d367f3a4d3a7f014d3e7f07014d3b7fb1b0be07027fce4d027f] 48 53 16 (.S [0xb4b398918c823232317f4e4d3e3d3c3b3a393837353433321b1a19181716151413110f0c0a0806050403b13f3a393837b0110f0c0b0a080706050403023136317f,0x11617167f4d3e3a1816151413080705040302014e177fcd8a888785848382814e0b7fcdbfbebdbcbbbab6b03097969594938b0b8a888606858483824e317fcdbebdbcb532317f,0x2304e307f3a3938373631307f4d3e01931b18011314137f4d3e3b3a393837130702011415147f4d3e3c3a393818141308070302011516157f4d3e3a3918151413080704030217167f,0xcdbeb59a99988c8234337fcdbebdb5b499988c8233327fcecd3fbebdbcbbbab9b8b796959491868236307f4d3f3e3d3c3b3a39383736110603b04d3f110a080706034e307f,0xac96959492918c823a3a397fcdbfbebaafadac9695948c8239387fcdbfbebdbab9ac9695948c8238377f364e067fcdbfbebdbcbab9b8969594918237367f9a999892918c823535347f,0x333231301b1211100f0c0a08060504034d3e7fbfbebdbcbbaf2fad2dac2c9616951594144d3a7f1a191812110cb512110c02353a357f3516151412110cbacdbfafad3a397f,0x17150f0c080604033b3c3b7f4e3f3b37363231301b17100f0c080604033d3c7f4e3f3c3b383736333231301b1711100f0c080604033e3d7f4e3f3d3c3b39383736344d3e7f,0x19181514037f188314027f3f811b0113017f903c377f1110b23c1110023237327f3c3211103b377fcebf3e9b1b98188f0f8c0c3b367f3f373632311b1811100f0c01bb4e3f3631301b183c3b7f,0x943b307f3f3b311b7fce9695944d137f8718147f863e367f8330067f3b361b4e067f4e3e3b301b17067f2e1b8617057f4e1b1a1716057f2f2d1a8887858216047f4e1b1a19181615047f2c1987848215037f4e301b1a14037f,0x9b3e3b7f3d913c107f3d3c3b107f8e2e0f7f2e908c873b0f7f343e027f333d027f96943e137f928c3e357f8e2e057f8d2d047f8c2c037f903d3b7f91023c327f983f317f988c023b317f3c3b32107fbe0f4e3b7f923e397f913d387f0201bf873f3f307fce953b307f,0x8233327f3f32319895948c888783813b027f3b31304e027f060c017f0c4e067fbe8c87824e4d7fcd4dbe4e307f8234337f8233327f0c3e3b7f8c3e127f923e117f913e3d7f913e3c7f913e357f913d107f0c4d3e7f4d3e2c0c7f8c2c0d7f0d2d2c7f8d2d0e7f0e2e2d7f,0x941a037f1b831a157f311a19027f311b1a8219147f1b4e077fbebb811b067fce96861b057f851b1a7f1b95851a047f1b1a19047f1b1a948419037f1b1a1918037f8718137fbfbb1a19969593848318027f1a191835027f8235347f8234337f,0xa07017f073f017f834e077fceb0951588033b077f9431027f3f948231077f1604983fbb1818077f3f310f077fbb840c077f3f3e3b31180f0c011b077fbb31871b147f941b037f831b157f951b047f841b167f82311a7f311b821a147f831b1a7f,0xce4e3b2f2d8a0a854d047f4d3b15047fcd15027f0402951518157f15023b187fce3e308a0a85844d037f4d3e14037fcdbe14027f0302941431147f8330087fb03016158308027f083b027f8a3e017f3e813e013b017f3e3b07017f,0x854e3e7f853e0a7f4e3e0a4d057f4d3e16057fcdbe16027f0502961618167f9816027f8216077f9618047f189607047f040c077f0c3b047f8a3e307f853e2f7f853e2d7fafad05047fb03e037fbe044e3b7f843b067f8a0a830330067f3e86063b307f]) (.S [0x36bb363b3c3b7f3b363d3c7f3c3b363e3d7f3d3c3b364d3e7fbebdbcbb4d3a7fcd3a397fcdba39387fcdbab938377fcdbab9b837367f4d3e3d3c3b3a393837b6cd4dbebdbcbb3636317f]))))) (.S [0x9615147fce97969514137f4e3a39383736353433322b2a28262522211d1c1918171615140f0e0d0c030193cdbe3e3d3c3bbab9b8b7b6abaaa8a6a5a28382811313077f,0x1b180f0e0d0c01ce4e4e177fcecabfbeb6b5b11b1a7fcecabfb6b19b1a197fcecabfb6b19d9b9a19187f4e3f3b363231261d1c1b1a190f0e0d98871818137fce17167fce9716157fce9715147f,0xbc3cbb3b8782024e0b7fcd4dca4abf3f3e36282726a5258f0f8e0e8d0d8c0c8b8a89888703820281014e4d4a3f3a3938373635343231282726251e1d1cce4e1b7f,0x3a39383736353432312b25211b18130d0c8909080702010f0e7f4d3e3d3c3b3a3938373534321d1c18130e0d0c0a09080702014e0f7f3631251b0f7fcd4dbe3ebd3d4e0b7f,0x3c3b3a39383736353432312b2a282625211b19931387078202010c0d0c7f4d3e3d3c3b3a39383736353432312b2a25211b18130c080702010e0d7f4d3e3d3c3b0f0e7f,0x35343332312b2a28262522211d1b1918130d0207027f4d3e3d3c3b3a39383736312b2a282625221b1918930f0e0d02010c077f3e3d3c3b13080703028c4d3e3d0d0c7f,0xa8a6a5a2a19d9998938d8c87814d027fcdbebdbcbbb5a59b98930303027f4d434241403f3e3d3c3b3a393837363534333231252203824d3e3d3c3b3a3938373607027f,0x812a287fcecdabaaa29b938c8128257f4d3e352b2a2801a5beb5878325251b7f19930d087f3e3d3c3b3583250308037f250d03010c087fc3c2c1c0bfbab9b8b7b6b5b4b3b2b1abaa4d027f,0x934d077f87190d7f81180c7fcdbab9b8b7b6a5181307017f3d3c3b02017f3d3c3b3534211d19180d0c08070302813d3c3b3a39383736014d017f39abcda2938c812b2b2a7fcdaba2938c2a287f,0x8c878137367f4d434241403b3a3938373201b6bbb2873636317f4d434241403f3b3a393837362726b1314e317fa2392b7fa7a6311b7f2726281b7fce8f180d7f8a1b0f7f1e1b1a0e097fbebdbcbb4d077f,0x81014d3a7fcd4dc2c1c0bfb4b3b2b1a2938d8c87813a397fcdc3c1c0bfbab3b2b1938d8c878139387fcdc3c2c0bfbab9b2b1938d8c878138377fcdc3c2c1bfbab9b8b19337367f,0x980d0c13017f3d3c3b35342b28262522a1219d1d99199818138d8c4d017fc343c242c141c040bf3fbe3ebd3dbc3cbb3bb8b7b6b5b4b3b2b122138d0d8c0c87074d3a7f,0x34b2328f8d88180c7f3ab636353432b12ba525222198188d834d0c7f251d19184d077fcd938c22017fcdbdbcbb3534a62221888318017fcdbab6aba525221808030c017fbaaba6a213017f,0x32314d437fb4b3b2b143357fa5833e357f433e2503014d357fbe25247fa524237fa5a423227fb5b4b3b24d187fbe8335137f133a357f26252423a2baaba62222137fb5b4b3b23226a19d1d9c1c1918137fce4cb5180c7f,0x3d3c3b18037f0135347f39353a017f8c21017f012b217fb2a7a64e317f4e4027263f317f4e312726bf3f403f7f3f363141407f403f3736323142417f41403f38373633323143427f4241403f3938373634334d437f,0x3c0702bb3b3b367fb240367fa84d2b7f8c34017f0139347f39343a017f34813a0c7f8c3a227fcd2b0c7f8c2b227fce28277fcea827267f4e2827a62626227fa8321e7fceb21e1d7fceb29e8f1d1c7f4e321e1d0f9cce8f1c1c187f8719137f034d257f,0xe4e1e7f0d4d287f891b0f7f8919087f073e257f8819077fa53e037f83250c7fa80d017fb44c437fb443397fb34b427fb342387fb342417f4ab341327fb241377fb241407fb240317fb140367f873e027f8783823e3d7fbe8783823d3c7fbebd87833c3b7f3c3b3e3dbb3b027f,0x8718087f0819187f871d197f888719097f091a197f891a0a7f0a1b1a7f8a1b097f091e1b7f891e0d7f871d0f7f8d871d0e7f0e1e1d7f1e280d7f1d8e8d891e0f7f280f0e0d4e1e7fa8289e4e327fb24e4a7fb24a337f334b4a7fb34b347f344c4b7fcc340c7f8c34217f8c21187f0f25077f,0x871d197f871d0d7f1d190d18077f])) (.S [0x36310f0e0d0c01cecdc3c2c1c0bf968f8e8d8c8b8a8988878682814e4e177f4e434241403f0f0e0d0c0197cecdc3c2c1c0bf8f8e8d8c8a89888786828117170b7f,0xc09080702010f0e7f4d433a3938373696160e0d0c0a09080702014e0f7f4d434241403f864d060b067f4d434241403f3a96870682024e4d434241403f3a393837ce4e0b7f,0x207027f4d403f3a393837361702010c077f170807028c4d434241403a39383736170702010c0d0c7f4d4342413a39383736170c080702010e0d7f4d43423a39383736170d0f0e7f,0x8504037fc3c2c1c0bfbab9b8b7b6979594938b8a898887814d027fc0bf86858403027f4d434241403f3a39383736151406050403824d3a39383736171514130a090807027f,0x3f380e097f978b8a89884d077fcdc0bf1715141307017f15141307813a39383736014d017f403f370d087f434241403f3a3938370d0c087fc3c2c1c0bf06057fc2c1c0bf8605047fc1c0bf8604037f,0x14d3a7fcd4dc2c1c0bf8a8988813a397fcdc1c0bfba89888139387fcdc0bfbab9888138377fcdbfbab9b88137367f4d3a39383701b63636317f3f36b1314e317f164e3f7f4241403f390f0a7f41400e097f,0x41403f171514130b0a09080643427f4241403f171514130b0a0908064d437f8b8a8988433a7f97179515941493134d017fc343c242c141c040bf3f8b0b8a0a89098808814d3a7f,0x9514137f3f17161514931313017f9616951594143f317f3117161514130a09bf171514130b0a090807063f403f7f3f171514130b0a09080641407f403f171514130b0a09080642417f,0x83f077f8887073f097f898887073f0a7f8a898887073f0b7f8b8a8988873f177f8b3f067fbf17167fbf3f9716157fbf979615147fbf979614137f])))⟩
noncomputable def E15 : Ct := ⟨6, 6, 76, 0x7d7c6f66646261605f5e5d5c585756555351504f4d4c4b4a494847464544434241403f3e3d3c3b3a393728252221201f1e1d1c1b1a191817161514131211100f0e0d0c0b0a09080705040302, 0x8057f1ebbffffe800127ffffffbc, 0x7d7fff7a1ff5211fbfefb31f6621, (.X [0x344b347f264c267f254c257f1e4c1e7f024b027f014b017f] 5 9 8388608 (.X [0xf0e0c0b08070403824b37363534333231302f2d2c2b29282726140c0b08070206027f4b403f3e3c393837363534333231302f2d2c2b290c0b85820281010a067f,0xb2b1b0afadacaba8a7a69491908f8e8d8c8b8a898887858481834b027fa9b8cb024c4b403f3e3c3b3a393837363534333231302f2d2c2b2928272611108206027f,0x4c26251411100f0e0d0c0b0a090807060581343332014b017fccc0bfbebcb9b4afaba60404037fccbfbebcb9b4b3b2afaba691840303027fccc0bfbebcbbbab9b4b34b027f,0x8e8c8b810a097f0a09382925240f0e0d0c0b0a89ccc7c5c2bebcb9b2afaba6a591908f8e8d0909057fccc0bfbeb9b4b3b2adaba6a591908f8e8d8c8a0a8905017fcb06017f,0xcccbc9c7c5c2c0bfbebcb9b8b4b3b2b1afaba9a6a4918c86810b0a7fcbc7c5c2c0bfbebcb4b3b2b1af0f0d0c0a057fccc9c5c2bebcb9b8b2afaba9a6a491908f0a097f,0x293e38240a067fb2bebfc006027fbfbebcb2af0a027f918e908c8b8740017fbfbe0f0e0d0a017fc0bfbebcb9b2afab080706017fcccbc9c7c2c0bfbebcb9b8b4b1afaba9a6a487810c0b7f,0x918f0e0d7f4c4945423e3c3937322f2b2611100f0e8dc90d0d097f88874b067f11100b067f45423c3e067f8687882b297f86878839387f86878826247f332938240b077fbfb4b307017f472938240c087f86320a7f,0xbe0d017f874c0e7f34400c087f8840067fc50d057f87110c7f8125097f344b347fb9bc06027fb1b408017f884c4c0f7f8e8d8b3f017fb2b5b7b60d027fccc9c7c2c0bfbebcb9b1afaba60f0e7fccc9c5c2bfbebcb9b2afaba60e0d7f,0x834317f06322f7f06392b7fc00f017f873f0b7f063c2f7fc70f057f864c0d7fbebf0d027f] 0 74 8 (.S [0x254c257f3225ccb2a54c4c267f4ca64c262b267f4c262f2b7f4c2b26322f7f4c2f2e2b2a2625b24c2e2a253233327f4c322e2a2534337f4c33322e2a254b347fccb434b333b232ae2eaa2aa5254b017f,0x32aeb2322e2e2a7fb2ae2a257f322e2aa5324c257f]) (.S [0x1e1d9c1c1c187f1c989c1818147f1c18941414017fc5c2bfbebcaf08077f322f2b264b067fc5c2bebcb2af8807067f888706017fcc4c312f2d2b261491908f8e8d8c89880887078606854b017f,0x4b403f3e3c3a3937363534333231302f2c2b0403a61026114c267f4b4a4947423e3c3934333231302f2c2b2827261110090501cc4c4c1e7fcc1e1d7fcc1d1c7f9d1c4c9c1e1c7f,0x908e8d8b8a87868332322f7fcbc5c0bfbeb7b6b5b4b3b2aca791908c8b8a888786858483812f2b7fcbc5c3c2c0bfbebcb7b6b5b4b3b2afa791908887868483812b267f,0x4c080705040301b4cb4bbfbebcbab9b0afacaba7a6878583813434337fcbc0bebcb9b4afaba6858133327f4b403f36353433302c27090501b2b7b6b5b0aca791322f7f,0xe0c0b08070403403f7f3f3e3c3a393332302f2c2b2726110f0c08044b407fb1ada88887848340347fccc040bf3fbe3ebcbbbab9b6b2b1b0afacaba8a7a6080704034b347f,0x4c4b49403f39ab2b2611100f0e0d0c0b09060403013e3c7f4c43423c392f2b2611100f0e0dbe430f0e0d0c0b0a08070604033e3f3e7f3e3d3c3b39322f2b260f403f7f,0x48303014c267fcc4c4b403f3e3c3a11100f0e0d0c0b0a090807060504030139267f2d2b26b94c4b494542403fa62611100f0e0d0c0b0a0908070605040301393c397f,0x4947423e3c39312f2b0c0908044c0f7fcbcac9c7c2bebcb7b6b5b3b2b1b0afacaba8a7911190108f0f8e0e8d0d8c0c8b0b8a0a89098808870786068505844c267f,0xa0906011011107f4b4a3736353332302f2c2b2827108e0e0d0b0a09070603014c117f3e3c392f2b842f2b260408047fc03e3c39312f2b040c087f423e3c39312f2b08040f0c7f,0x30e0b7f4b49453732110b0703100e7f453e320d0a7fc5beb20d097f4ccb4b49453e39b737b636b535322b110a0906100d7f3736350e0d0b0a070603904b403635322b288d0d11107f,0x2d34017f4b4342403f08060403013c2b7f423e3c0d01392b7fcb493e39b732110e7f3f3e3c3937322f2b8337322f2b26110307037fc03e37322f2b11030b077f45423e37322f11070e0b7f,0x3db140307fb2b0acaba7a640337f403d3f307f43b03f2f7fafacaba7a63f327f9036357f3610b53535327fb03f327f45433f0b090807060503013e2f7f4b403f013e2b7f8b8326117f0e4c327f2f8f8c883e047f323134017f,0x5312f7f312d34057f8e873e037fa6403e7fa640327f3234057fac432f7fcb064c2b7fac3f2b7f4b4001322b7f8b892f267f422f110b7f87390e7f4c2b0d067fbc0c047f9137037fbfbeb2af0b037f364b107fa74b337fac3d307f2f8531017f314b087f4b4708050140317f,0x8b450a7f882f047f842f2b7f842b267f073e397f873e067f8b863e0a7f8f8c47087f8847407f8839047f892f017f01322f7fcc4b3e7fa73f267f2632017fc70f097f073e2f7f8732037fa64b327f3236107f8847317f2d44057fad442c7fac44437fac432b7fab432f7fac443d7f4b3f013e267f0d4c327f,0x8732067f8b320a7f32b20a067f86322f7f862f2b7f3c39420c7f8c42087f88422b7f08392b7f8839077f8739037f8b8732037f32872f037f832f2b7f832b267f05322f7f8532017f32852f017f812f2b7f812b267f814c4b7f0c47407f47490f0c7f8f490e7f8e490d7f88420c7f8c420b7f0b45427f,0x8b3e0a7f0a3f3e7f8a3f0b7f0b403f7f8b400c7fc00c017f0c3c017f3945057f8985813c2f7f2f0c423c7f3c2fc24245427fc2b945087f88453e7f883e0c7f8c3e0f7f4542393e087f883e077f3f8c873e0b7f8f8b3e0e7f8e3e0d7f88452f7f882f077f872f0b7f0b07322f7f,0x85392d7f852d017f0501402d7fad402c7f4b403b287f4aa83b277fa73b2c7f2c3d3b7f403d3b3f2c7f4b403b3a277fa73a267fa7a63a2b7f3aac3f2b7f2b403f7f2b4b407fcb392b017f392b263c017f89853c0c7f8985390c7f3949097fb9490c7f493c393e0c7f8c3e0b7f,0xb3b0912c277fcb33302c114c277f4c114a277fa74a287fca28107fccb92891014b107f904b327f90320e7f8e320d7f4b33908e8d32117f1137327f9137107f9037367f284b107f4b1040287fa840277f4b403f277fa73f267f26403f7f264b407fcb26017f0139267f,0x3c4c4b7fbc3c4c057fbc4c397fcc4c4b057fcc39017f8505014b397fbc3cb94b097f39094c4b7f4c394b017fccb94b117f914b337f814c4b7f4c3910017f9133307fb391302c7f])) (.X [0x2e2b2a2625201f1e1d11100f0e8dccc8c7c6c5b4b3b2afaba7a6a09f9291900d0d0a7fccc8c2c1afaeabaaa7a6a521a09f9e9d9c1c199291908f8e8d0d870a067f,0x251e1d0d067f2625204c1e1f1d100d027fccb2afaeabaaa8a7a6a58b8a878683820f0e7fccb3b2afaeabaaa7a6a59e8f86820e0d7f2e2a41254c1e1d0e0d4c4541322f8d0d0a7f,0x882b117f8b878326107f8c888426117fcc4cb6b5b2b0afaba7a68211107f4c3532302f2b2726119010100d7f2a250f087f4c1e0e077f4c1e0e037f2e2a250f0c7f2e2a4c1e0e0b7f8c88844c4c0f7f4c2b2a260d067f,0x8a2f2e7f8a2b2a7f8b2f107f8a42417f8a26257f8c2f117f264c267f254c257f1e4c1e7f4b3635343332312f2e2d2b2a28272625201f1e1d1c1a19181716151413cc4c4c117f8b872b107f8c2b117f] 5 20 4 (.X [0xd0a45327f0d0a46337f0d0a47347f3635480d7fc5c6c7c80d067fc2c5c1c6c70a067f8f8e8d8c8b8a874b067f4b484746454241403f3e363534333231302f2e2d2c2b2a26251c19888215067f,0xa422f7f0a412e7f821c157f8219067f] 46 49 256 (.S [0x2d2c110f0e0c0b0a080706040302262b267f4c3433313026251e1d1c1915110f0e0c0b0a0807062f2b7f4c3433aeab2baa2aa626a5251e1d1c19110f0e0c0b0a322f7f,0xc8b8a88088786840483824c267fcccbb6a89d9c9995918f2727267f4c4b3635343331302d2c28271e1d1c1a19171615110f0e0c0b0a0807040302a6343331302b267f,0x1d1c1a19181615130b0a070603024c1e7fa8a78c88841e0f7fcb28271e8e8d8b8a878683824c0f7fcbb6b5b4b3b2b1aeadabaaa8a5259e9d9c9a999796958f0f8e8c4c267f,0x21c197f4b3635343332211a1918150a06029c4b34333231302f2d2c2b2827261a18131c1d1c7f4b343331302d2c28271c1b191815130a06021e1d7f4b3634312d284c1e7f,0x302f2d2c2b26257f4c4b363534333231302f2e2d2c2a28272522211e1d1a0219157f4c2d2c2b2a25211e1d1a19067f4c4b363534333231302e2827251e1d151386061c197f,0xaca2a19e9c9586822b257fcccbb6b5b4b3b2af2fae9e9d9c958e8d88822a257f4b363534333231302f2e2d2c2b2a222102a54b0e0d0c0a080602254c257f3433323126257f,0x9e9c9586822d2c7f06024c2b7fcbb6ada2a19e9c9586822c2b7f34333231302f13aecccbb6b5b4b3b2329e9d9c99958e8d8c8b8886822e2e2a7fcb9e9c952828277fcccbb6ad2b257f,0x8231307fcbb6b1a59e9d9c9593918682302f7fcccbb6b5b4b3a59e9d9c99958e8d8c8b8a8682322e7f3433329e9d9c2f2a7fcbb6b434b333b1b0aa9c959386822f2e7fcba2a12d2c7f,0x2c2b2582160215027fcccbaaa5a39e9d9c9a9996958e8d8c8b8a878684838234337fcccbb6b4aaa59e9d9c9a9996958e8d8c8b8a8786838233327fcba59e9c95938631307f,0x334c0c7f4c363433251e0c7f1b8c86821e0b7f1e1b1d0b7f1e1d1b1a077f8216067f16871a067f8786821a0a7f1a8b871d0a7f2e251d1a1c0a7f4c251e1d1c067f34312d84834b024b363534333231302e2d824b027f,0x824b347f4c363534333231302e2d2c2b2a2827231e1d1c1a191615cb92914b4b017f4b810114017f0194011418147f140198181c187f9132267f8a250c7f2a251e1b087f8317077f17881b077f871b0b7f0c4c347f,0x302e2c2b251e1d1c1a19161591118e0e0a064b027fccb6b531ae2daa28a5a3239e1e9d1d1c9a1a9919961695158e0e8d0d8c8b0b8a0a87078606840483034b347f,0xb33332302c27252312110e0d0c0b0704034b367f1c15a81e282d287f281e1c1506312d7f2d281e1c1534317f4c251e1d1c1a1915027fb6b5b3b2b1b0adacab06027fcc4c363533324b027f,0x636337f1d1c151211a73612272c277f36271c1206302c7f362c271c1233307f36302c27120d35337fcc4b361c91110d0635327f3332302c271211b54cb232251e110d043536357f4c354b367f,0x1d1c027f9136307f1506332c7f2b32067f9e31287f9e9d9c9130277f9d9c2f267f8a2e257f821e1c7f8621157f363527127fae0a027f334b0d7f9d9c2f257f34312d281c7f4c1e17047f238417037f4c1e1d1a1716037f821a197f8316027fcc1c15920d8c36337f,0x312c9d301c7f3430331c7f952d2c7f952c1c7f9c2c2b7f302b2f1c7f332f321c7f952c277f91360c7fa12d067f862d2c7f862c2b7f8a25067f8625027f354c117fcc35257f3531251e7f9c2b267f952d287f9c32267fcb4c1c7f324b0d7f9c32257f9e9d30257f332c271c7f4c251c027f,0x2e2a8225157faeaa15087f2e2a25087f2e2a251e087f881e077f871e1d7f871d067f061e1d7f064c1e7f4c9525067f2e95868225197f952a227faea5190a7f19210a7f190aa12122217f21152d227fa2a12d1c7f2d95311c7f1c34317fa2a1952d1c7f9c2d2c7f,0x9236357f9236117f36928d35117fcb4bb64c257fae19137f2e191c137f1c31137f9c31307f302e2f1c7f9c2f1d7f1d302f7f9d301e7f932e1e7f3013311e7f9e31257f044c357f4c351e047f841e037f4c1e1d037f4c1e1a037f9d9a03027f1d1a1e027f024c1e7f824c257fb125157f,0x2a254c157fae25954c4b7f154c257fcb954c367fcc360e7f4b4c257f4b1535257fb60e0b7fb68e0b077fb68e8b07037fcc360e0b074b037f4b3623037f8323047f0435237fcbb62595044c357fcc350d7f8d35337f8d33327fcc3533328e360d7f8d36127f,0x994c4b7f99194c2e7fcb4bae4c2a7fcc994b157f954b257faeaa4c157f]) (.X [0x24b027f014b017f403f3e060201cb4b4b367f4b4b347fcb4b36357f4b36b53535327fcb34337fcbb433327f4b353433b2cbb532322f7f] 0 1 1024 (.S [0x1c9f1c1f201f7f1f1c4c207fa09f4c1e7fcc1e1d7fcc9e1d1c7f4c201f1e1d9ccc4ca09f1c1c197fcca09f9c19157fcca0209f1f9c9915027f4c201f1c1915824c201f1c1915024b027fcb02017f]) (.S [0x1c19147fcca09f9e19187f19181e1c1998cca09f9e9c1818147f4c201f1e1c1918941414017fcbc0bfbe06017f4c201f1e1c191815141106814c201f1e1c19181514014b017f4b0602017f,0x181514014c207f814c117fbe3ebc3cb939a626a09f989594911181014c1e7f3e181514019eccbebcb9a6951e1e1d7fccbebcb9a69e951d1c7f4c3e3c3926201f1e1d9c1c1c187f941e197f,0x3f403e7f3f3e4b407fc0bfbe4b067fcbc0bfbe06017f0115067f3e3c39a63e3c39264c267f0195011519157f8119147f1514011c197f94811c187f19181514011f1c7f1c19159f1c19181514011f201f7f1f1c194c207f,0x26b926393c397f39263e3c7f3c3926be3e3f3e7f]))) (.S [0x1c9f1c1f201f7f1f1c4c207fa09f4c1e7fcc1e1d7fcc9e1d1c7f4c201f1e1d9ccc4ca09f1c1c197fcca09f9c19157f4c201f1c1995cc1515067f])))⟩
noncomputable def E16 : Ct := ⟨1, 1, 88, 0x73726b69666564636261605f5e5d5c5a5857565251504f4e4d4b49464544434241403f3e3d3c3b3a3938302f2e2d2c2b2a292827262524232221201f1e1d1c1b1a19181716151413110e0d0c0b0a09080706050403020100, 0xa7ff5c7ea7fff01fffffffa7fff, 0xfffd7f58def70cffff7fdd9fff38, (.X [0x3058307f3957397f0157017f2f582f7f0257027f] 6 7 256 (.S [0x7810157017f8157027f5782570207027f5702018757010708077f]) (.X [0x979694938f8e8b8a85838209087fd8d656d555d353d252d151504fc1c0bfbab6b5b1b0afa5a4a39e9c9b9a979695938f0f8e0e8d0d0c8b0b8a0a8909858208077f,0xd0cf8f8c8e8dd28a13087fd8d3d2d151cf4fce4ecdca4ab5b0af960f850b0a7fd8b5b0afa59b9795848b830a097fd8d6d3cec6c2c1c0bbbab7b5b1b0afa9a5a49b9a09087f,0xd68e14097f838685312f7f560f0e0a047f2f58170a057f302f580b067f3058171a1609047fcfd2d3ced1ca170b7f55530f0e0d0b09037f302f581b17161a1508037f5653500f0e0c0d0a08027fd6d3d113087f,0x831e1b7f85302f7f851e177fd3150a7f850f0b7f8319157f58580b7f504d4e177f84851b177fcfd1160b7f93820b097f] 6 18 4 (.X [0x8b8a898857077f5756d3535251d0504fcd4dcc4ccb4bca4a454241403f3e3d3c3b3a393837363534333231302f8b8a820713077f] 1 6 2097152 (.X [0xbfb8b7b6b5b4b1abaa9e85840303027f585744434241403f3e393837363534333231302405040382573f3e393837363534333231302b2a241e1c0908810207027f,0x383736350157017f8108027fc3c2c1c005047fc2c1c0b8b7b4ab8504037f04013957397fd8c4c3c2c1c0b9b8b7b6b5b4b3b2b1b0abaaa49e9c938f8e8d8c898887848157027fc1c003027f,0xc20d017fc41c017fc3c2b8b7a909017fc2c10c017f8957077fd8d7beb9b8b7b6b5b0a4138407017fd7c4c3c2c1b9b8b7b6aa08017f3e0902017f583e34301e1c130f0e0d0c0908070402813e57017f,0x8f9e8e44017f8e8d43017f] 0 86 8 (.S [0x58af2f352f7f35582f7f352fd8b5af5858307f58b0583035307f58302fb5582f3536357f58352f37367f3638377f373639387f38373657397fb939b838b737b63657017f]) (.S [0x3837363534333231300f0e0d0c01d85858177fd817167fd89716157fd8589717961615147f9415137f1514931313017f393837363534302457077fd858349e1e9c1c138f8e8d8c89888757017f,0x312b2a291e01b5c7bfbebdbab19e8f8d8c8887833535307f9e9a40307f574744434241403f3e3d3a3938373635050403b00f0e0d0c30585756444342414039d858307f,0xc0bfb9b2b1b0a99a8e898887848138377fd7c9c4c3c1c0bfb9b8b1b0ab88878137367fd7c7c4c3c2c0b9b8b7b0abaaa98736357f363557444342413d3a39383736b535017f,0x57c3c1c0b3b2b1b0aba99a8f8e888784813939387fd7578f8e8d8c873d3c7fd7bd8e8d8c873c3b7fd7bdbc8d8c873b3a7f573d3c3b0c07ba3a3a357fb942387fb243377fd7d6c9c4c2c138377f,0x1e0f0e0544437f58434241403837363534333231302b2a1e0f57447fa943397fd8c444c343c242c141c040b7b6b5b4b3b2b1b008070457397f582b291a0f0e080401b9d739387f,0x4035300d0c09080504034142417f888434077f585655494140363531301e0e0d09050443427f0139387f010739347f5649b3b0ab44387fb3090857387f58564241403736353231302a2944437f,0xe0d0c090805040340307fd7bfbebdb9b8b7b60f0d0c0858357fb1b09e41357f581e0f0d0c080340357f5856555435301e1a0f0e0d0c0908c009080504034041407f5854474642417f,0x9e42317f47464342050341317fab888444397fd7c4c2c158407fb19e41307fd7d6c4c2c1b4b3b2b18f0f8e0e8d0d8c0c89098808870785058404830358307fd85857444342411e1a0f40307f,0x240e097f573e3d363129241a0c880807030e0d7f57443f3e3d39383736310d0c890908078404030f0e7f5756443f3e3d39383736343332310e0d0c09080705040301580f7f,0x36318355413f3e3635311e0f0d090308037fd75548473f3e35240f0e0d030c087f48473f3e3d0807038c573d070c0d0c7f8c240e7f5541be363531241e1c0f0d087f42bf31290e097f,0xc255407fb042357f57474342327f0f0857337f3f34392b7f4e46b242317fb5b1b09e42367f8f39087fab56447fb143367fb6b5b1b0aaa943377fbfbe0d037fb9240e087f3d8f570c7fbe3ebd3d240e0c077f55484742413f3e833e037f,0xb257377f8e42407f3137297f8947087fc3c256407fd7350f7f322a57087f9a37307f891c087f1c57087f01340f7f9c0f080457347f572b1c0f040144347f56b49c8f0844337f448f43337fc154407f5547b343327f84560e7f311e0f057f0848477f8848037fb147437f,0x3732b02a430f7fd643330f7fc3b9b8ab56447fd638332b8e440f7f8f44397f0844387fb043357f3938570f7f8c41357f35570c7f8f38017fd68f3f0e7f8f8e3f0d7f8d3f3e7f8d3e0c7f3e353d0c7f8e43407f8929247f8924087f8824077f8924087f87240e7f3257087f,0x942317f898542047f8442377f0443377f09050449427fc20449377fb749437fc3c2b749387fc9438938047f0444387f8444347f4437342b047f2b3f047f09043f387f382b563f7fd6bf842b0f7fd62b8e8984380f7fb70e0456437fc356337fc255437fd543307f,0x855327fd588320f7f8d291a7f1a37297f41540c7fc154427fb658427fd442307fd836b0420e7f88832a0f7f322a370f7fc258567fc256377fd642299a8f370e7f3729430e7f8e43387f0e44387f1a39377f4442379a390e7f1a0e56397fb90e56387f0938297f311e42057f,0x2a43087f8843337f383344087f8844347f88341c7fb8b647357fb50347417fc10347317fb6b147427fc247327f324e477fb24e317fc147467f47c146317f831e057f05311e7f881c097fcec7c61c858331097f8931297f3689290d7f8d290e7f3355087f080355427fc2b355327f,0xd36037f8d360e7f0e0d58367fb658417fd841307f3630c14141037f83410c7f8336357f350c41037f8341317f83411e7f36311e42037f8342087f8842327f3647037fb647387fc738087f42362a037f4238832a087f0843327f])) (.X [0x1658171915181407584035302f252423221b1a1918171615140387d8d6c5c2c1c0b8b7b6b5b3b2b1b0a9a6a5a4a3a29f9d9b9a999813908f8e8c830707027f,0x9992908f0e0d7fd8c0bbbab5b1b0aead9f9d9b9a989796908f8e8a0d0c7f58403a363531302e2d2c1d1b1a171615100f0e0d0a8c0c0c077fa39a908e99984d077f2f301a07027f,0x3c3b3a3938353431302f2a2928272625242322201e1b1a19181716151413d858580f7f8d8c580e7fd858d6cdc0bdbcbbbab5b09a0f0e7fd8c0bcbbbab5b1b0aea39b0e0d7f,0x821b177fa84d107fd8a54d0f7fcd0f077fca22077f86201b7fd6190e7f9b560f7f2f582f7f3058307f1e58067f0658573dd8581b7f] 53 54 134217728 (.S [0x58af2f352f7faf35307faf2f58307f58b03035307f302fb52f3536357f352f37367f]) (.X [0x959493928c83828139387fd7cdc4c2c1bdb9b2a9a7a6a4a3a2969594938c8783828138377fd7cdc4c1bd3dbc3c3bb939b838b3b1a6a3a2229594938c8783828137367f,0xa834267fa241397fb23d387fb33d397f5757397fb13b367f838234017f025738337f3d3c37317f01265739347fbdbca242387f0203573c37327fd7c1b3aaa9a8a7a6a5a4a3a2979639387f] 1 18 4194304 (.S [0x191a187f19181b1a7f1a1918581b7f9b9a999858177fd817167fd89716157fd8979615147fd897969514137f581b1a1917981818137f58181716151493d85898181313027f]) (.X [0xc215027fb9b403027f393486835757027fc2c114027f585753504d4c4b4a4443c242c141c0403d3c3b3a393837363534333231302f21201f1e1d1b1a19181716151413027f] 1 86 16777216 (.S [0x40582f7fc0af2f58307f58b03040307f58302fc0582f4041407f58402f42417f5841402f43427f584241402f44437fd8af44387f5843424140382f57447f4443424140d7d8c4c3c2c1c040b838af5757027f,0x40af2f582f7f]) (.S [0xba3ab9b838b737b636b535b4b333b232b131b030af2faeaca5a19b9a999897969594939212911190108f0f8e0e0d8c0c8b0b8a0a890988088786835757027f,0x3231302f2e25211b171211100f0e0c0a09080603573d7f3d3c3b3a3837363557077f3d3c3b3a2f2e2c17161514d7d8d353d0504dcc4ccb4bca4abd3dbc3cbb3b57027f,0x2e25231b1715100f0e090806033c3b7f5856534d42403b3ab73736353231302f2e251b1711100f0e090806033d3c7f584c4b4ac242403c3b3ab838373635b333573d7f,0x262523221b100f0eba5856534d4c4b424037353332302f2523221b1715140f0e090806033a3b3a7f4d1514139107033c377f5856534d4c403ab636353331302f3c3b7f,0x403023035307f45363a2f7f5856535251504f4d4c4b4a31302f1b1a17161514130f0e0d0c0b0a090807b54a453d3b353a5642414037363533323130292827ba3a357f,0x191817161514130f0e0d0c0b0a090806050403b056535251504f4d4c4b4a47454241403d3b3937362a29282726252423220f0e0d0c0b0a090807060535307f,0x2faaa9a8a7a6a5a4a3a297969594938b0b8a8988860685848358307f583058574d4c4b4a4542413d3b3a393736343332312a2928272625242322201b1ab030027f,0x352f170b7f575352504d393419161514130d0c0b0a090807060504030258177f37363532312a29282726302f7fd7d6d3d2d0cfcccbcac5c2c1c0bdbbbab9b5b4b1af58307f,0xd0cd1b8d8c898887848382170a7f8a89872f0b7fc50f583a7f0a582f7fd1d0cfcdcccbc2c0b4b3b29894938e8c878683823131307fd7352f258a8887858382580b7f403a35301b7f4d4a170b7f,0x838232317fb39d41317f1d1b191817151413100e0c03b14d4c4b4241100703023136317f4d4c4b3db11413900703023b367f4d4c4b4a3d3c3b3115141310073a367f0917167fd3d2170a7f,0x3d3b3a3736352a292827260603af575352504f4d4c4b4a454241400603022f582f7f3457397fcdc0b49f9d9a9998969594938c8733327fcdc0b4b399989594938c8732317f,0xa20b0a0758357fb54b3b7fd64d4c4bc03d3ba5a3a2138f8e073a357fd8cfcdcccbcac242c14140bdbbbab7b6b1aaa9a8a7a697969594938b8a352f7f352f5745424140af2f077f,0xc080703021516157f575251504f4d473d3938343321191514130d0c08070403021617167f969537357fb6b0a24a357f4058147f25580b7f4f4d4c4b4ac2c1c0aaa9a8a7a6a5a4a358357f,0x1d1a19180e1314137fd0cfcdc7878215087f574d4241393837363433322a2928272621201f1e1d1307021415147f57504f4d47423d3938373433322a2921201f141316157f,0x1b1a19181513120cb4120c03023439347f57564241403d3b3938372a29282726252423220e935642414039383736353433322a2928272625242322201f1e14137f,0x9340367fcdcccbc0938736357f97350b7f9a351b7f3957137f9a999840307f4da11392073d387f3b3a31107f9339347fa1a09f9e9d9b9a99989593928c34337f42412a58067fcd188314027fb64c3c7f2821201f1e1db4341d7f,0x8617057fc2c118137fc717047fb14b367fd897452f7f8e3b317f923d347f58301b1a1716057f1a8516047f301b1a19171615047fc7198415037f5832302f201f1e1a1918161514037f8c2c157fd2d1cd8887838216097fb74d3d7f,0xc2573c7fcdb39893874242417fcdc2b3989387824141407f4d4542413302c0cd8740402f7fb14c367fa13d347f57c53d3a31302a201e1b58067f832f067f5847453d3a31302f201e1b17067fc52e1b17057f,0x2e908e873a0f7f8a35177f8d2d167fd8953b2f7f963d137f303a027fbdbb15137f8c3d347f903c3a7f9a9957187f323c037f8e3a317f023d337fd897969457137fa53d3a7fb64d3d7fb14f4c7fd895943a2f7f9857347f023c327fcdc2c18818077f221814077f8e2e057f,0x123d3c7f923c217f213d3c7f3d8e570c7f573d2c0c7f0c2d2c7f8c2d0d7f8d8c2d0e7f573d2d2e0e7f3d3b3a0e7f913c107f9b3d3a7f8e3b2e7fb33307027f0738337f38338337077f373136077fb34d387fb8b34d377fb7b1a84d367f3c8e873b107f8e2e0f7f3c3b3a107f,0x224a417f9b3d347f0735307f8731027f9941137f872f027fb0a54d357fb1504d7fd63b0e7fb54d3d7f9433137fa89534137f342a292827262524232239137f393338137f42383237137f413736137fd83d2f7f8e3d0c7f8e8c3d127f923d3c7f923c117fbb563a7f9535307f,0x9421027f1534287f21201f1e1d1a1918958334027f349433027f338332027f8232317f4140313095948887833a027f3a309358027f06573d7fd8130b7fd38a57177fa5971302570b7fbd170b87068258577fd88b572f7f2f0b58577f,0x30aaa0209e1e1b067fd830960f861b057f301b1a057f353028241e1b831a157f301b950f851a047f301b1a19047fcd301e1a96948419037f4d301a1918037fc0231a19930d8318027f201e34037f94831f027f,0x1d1a930d19027fc1262319077fcd301d1a878219147f951e1b7f332133a1142121207fb3a12194149313838202201e7f9e201b7f0a0807581b7f30950f1b047f302a25841b167fc79730067fc2c1bdbab1311b067f,0xc222077f968a8724157f4d282423157f301f1d1a0d027f8e57197f19230e7fd8988722137fd8cd958e878223137f8818077f2623221819077f56cd27a626a52524a323a2221d1a0e8719137fd7414030262319027f,0x1d821a147f941d137f931d1a7fd7931a027f8a29077f962a1f7fd88a87822929137f87291f7faa2aa92920871f137f2a2920931f027f201d87821f147f941f037fcd30201f941a037f2927240a7fd82626137f42411822187f8226077f8726237f,0x564d1a0e7f0e241a7f3d3b130e7f8e571a7fd8d6bd8e8a8724137f56cda4240e1a137fd74030931a027fcd8725167f9625247f962a137f95281e7f4d2519167f8a271d7f8a1d077fd88a27137fa7278a871d137f41931d027f87821d147fcd301a147f,0x322a9320027f338220147f9420037fb150307fb14f357f4047467fcf35157fc047307f3732209430037fd0c735888330157f9530047fb151307fd2d18430167f9630057f8a35177fd3358530177f84300f7f9630057f85300f7f583b570e7f9530047f8a24077fbb560e7f,0xd8d6d3cd3d3b373531af251b95158988033a077fb2b19b873a307f41c040328b30027fcdba878230147fb342387fc233137f3857337fd738077fcd3833077fd7ba94938733027f822a137f423733322a20137f8233207f,0x87400f7fd14f4c7f4d3b0e097f563d3b0e087fcdbb89880e077fd1d0cfbb4c317fd1d0cfcccb424131077f8a3d1b7f424140bd3130180f0e8a881b077fd757c5bdbb292827262523221514830302583a7f,0x4c4b3dcad0b6b58b4a4a307f0233327f080302941433147fb214023a337fc23a4d337f8856307fd8d3d0c2b6b3afa8a58bd24d307fd3d2d0cdca408830077fd04b317f88561b7f8830187f3098424140881818077f,0xbd25077f0741257f958952517f521509d151514f7fbdbb504c7f25c14141027fa557427f5725c242423a7f46c5c64545407fd64558407fa84d427fd7cdbaa542077fd8c5424140077f9332027fd0bd4c4b7fd0cc4b4a7f4b4a504dca4a3d7f,0xa68223077fa9a7240a7f292724350a7f3b3a58567fd6580e7fd68e58247fa4583d7fcdba28257fa84d367fb237137f938337077fb64d4a7fb64a357f37292623228a35077fca8a87350b7fcd35250b7fa43d257f3d2858257f583d3a0b57257fd7cd25077f,0x484703c64646457fbdbb15087f52504d15097f5352504d090803954d1528157f283a157f03322f7f323a037f0337327fa927247f50563b7fd056087f88563a7f2aa9ba822929267fbaa227267f2927a6baa9a2822626237fbaa923077f,0x8357147f833b2f7f3b893a2f7fd714027f822a297f293a027fa93a227fbaa922077fa23a277f53503d3b15037fa229277fba532f7f5716150a03d3d8bdaf5353527fd8d3bdaf150952507fd8d3d2af89504d7f822a297f8350487f8348477fc88347467f,0x53583d7f583d57537fd7bd530a7f57533d160a7fd7bd16087f530a0896162a167faa8816027f160809027f093b027f09503b7fbd533a7f8a3d077f3b023a097f50573b7f89d03b037fbd08037fd8d353d0503d3b8a0a090857037f8857147f]))))) (.S [0xd817167fd8a59716157f58581b7fd8961b1a7fd89b1a197fd89b9a19187f58231b1a1998871818137fd8a5979615147fd8a597969514137f5825232218171615140f0e0d0c0193d7a5a3a282811313077f,0x702a5d7968e8d8c8a89888785848382258f251b7f57a5250f0e0d0c05040302581b7f878202580b7f57393837363530251b0f0e0d0c0b0a0908070504030201d85858177f,0xc0d0c7f5739383736352524130c08070502010e0d7f57393825130d0c8909080702010f0e7f38373635580e7fb8b7b658257f573938130e0d0c0a0908070201580f7f57383736a536257f,0x38257393837363525232218130207027f5725230f0d02010c087f57393837363525232218930d02010c077f1309080705028c573938373635252423130987070502010d0c7f,0x383736350157017f89888a250f7f22888118077f25230f0d087f87230d7f013957397fb9b8b7b6b5a3a2988c88878157027f81180c7fa505047fa58504037fa5858403027f9302573938373635232205048257027f,0x93138c888757017f8157397f01b9d757813939387fd7b98138377fd7b9b88137367fd7b9b8b78136357f573938373601b53535307f35b03058307f24250e097f9357077fd7a3221307017f8801180c08078157017f,0x249685250a7f968a8525097f8823077f0a0925247f8925087f0857257fa524237f88180c7f231857077f8723137fa5a49823227f2322252423a2232222137f989322017f22180c017fa525a398188801570c7f23228c57137f22981857017f,0x718087f080723187f988887230c7f8c888723097f230c24097f89240a7f8924167f8c24057f240c25057f1625247f])))⟩

noncomputable def tab : List Ct := [E0, E1, E2, E3, E4, E5, E6, E7, E8, E9, E10, E11, E12, E13, E14, E15, E16]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0 : okC E7 = true ∧ okC E10 = true ∧ okC E0 = true ∧ okC E8 = true := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c1 : okC E11 = true ∧ okC E13 = true ∧ okC E1 = true ∧ okC E6 = true := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c2 : okC E9 = true ∧ okC E2 = true ∧ okC E16 = true ∧ okC E12 = true := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c3 : okC E3 = true ∧ okC E14 = true ∧ okC E5 = true ∧ okC E15 = true ∧ okC E4 = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

theorem tab_ok : ∀ c ∈ tab, okC c = true := by
  intro c hc
  obtain ⟨h7, h10, h0, h8⟩ := c0
  obtain ⟨h11, h13, h1, h6⟩ := c1
  obtain ⟨h9, h2, h16, h12⟩ := c2
  obtain ⟨h3, h14, h5, h15, h4⟩ := c3
  simp only [tab, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6
  · exact h7
  · exact h8
  · exact h9
  · exact h10
  · exact h11
  · exact h12
  · exact h13
  · exact h14
  · exact h15
  · exact h16

/-- The cell pairs of this leaf. -/
def grp (i j i' j' : ℕ) : Bool := decide (i + 1 < j ∧ i' + 1 < j' ∧ j - i + (j' - i') = 6 ∧ ¬(j + i' ≤ i + j' + 0 ∧ i + j' ≤ j + i' + 0) ∧ i + j ≤ i' + j' + 3 ∧ i' + j' ≤ i + j + 3 ∧ ¬(i + j ≤ i' + j' + 1 ∧ i' + j' ≤ i + j + 1) ∧ ¬(9 < i + j + i' + j' ∧ i + j + i' + j' < 15))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cov_ok : covB grp tab = true := by
  decide +kernel

end OMA.P_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R5_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2

theorem OMA.solution : OMA.R_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R5_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1.H2 := by
  intro N d b s₀ i₀ j₀ k₀ bd rev tri anti isl fit pres i j i' j' hij hj hij' hj' ne hc sp sp'
  obtain ⟨μ, hμ, h⟩ := OMA.P_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R5_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2.mk_cf bd rev tri anti isl fit pres hij hj hij' hj' sp sp'
  exact OMA.P_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R5_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2.cover OMA.P_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R5_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2.tab_ok hμ (OMA.P_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R5_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2.idx_ch j hj i hij).1 (OMA.P_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R5_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2.idx_ch j' hj' i' hij').1
    (OMA.P_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R5_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2.covB_spec OMA.P_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R5_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2.cov_ok hij hj hij' hj' ne (decide_eq_true hc)) h
