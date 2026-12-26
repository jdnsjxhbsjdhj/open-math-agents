import OMAReductions.R_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R5_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1
import Mathlib

/-!
# Two opposite pairs at slot 0: one group of cell pairs

Proof of Erdos504.erdos_504.variants.sendov.R1.H1.R1.H2.R5.H3.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R1.H2.  The group: i + 1 < j ∧ i' + 1 < j' ∧ j - i + (j' - i') ≤ 5 ∧ i + j ≤ i' + j' + 3 ∧ i' + j' ≤ i + j + 3 ∧ ¬(i + j ≤ i' + j' + 2 ∧ i' + j' ≤ i + j + 2) ∧ ¬(9 < i + j + i' + j' ∧ i + j + i' + j' < 15).

* `mask` gives the directions that a word allows.  Each point has at most eight words.
* A certificate selects some points and gives a propagation program.  The kernel runs it on two packed
  numbers: 34 bits for each pair of points, eight masks for each point (`cert_ok`).
* A certificate excludes each empty class that it does not use (`cf_cert`).
* The exchange of the signs and the reflection `t ↦ 1 - t` are symmetries of slot 0 (`Cf.comp`, `Cf.refl`).
* `covB` checks that for each pair of cell pairs the 20 certificates exclude every empty class.
-/

-- Credit: @bigdegenenergy

namespace OMA.P_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R5_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2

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

noncomputable def E0 : Ct := ⟨12, 12, 61, 0x89886a69676564636261605f5e5d5a595857555453504b4a48454441403d3332312f2e2d2c2b2a292827262522211f1d1c1b1817141312100d0c090805, 0x6bfe7b90d33200effe6b99d3320, 0x1727ffd1b788001f37ffd197ac, (.X [0x383c387f1a3d1a7f1f3d1f7f] 23 24 16384 (.S [0xb130b7f3c3c057f3c0d057f3c3c027f3c0a027f3c0c047f043c120c7f023c8a0a120a7f043c0c0a923cbc0a1215127f053c130d7f050b0d3c930b3c1316137f0b133c18167f123c0a951518157f0b13163c15983c151819187f,0x4bc3c3c037f3c0b033c8b0b037f]) (.X [0x9734337f9428217f961a187f282219137f1a1118137f33312a2419177f312a222119147f9491978e883d3d197fa8a9b9a1b1aca2b3b8a4b6ba11931abdb4aab7a596b0a6bb19187f] 51 53 1024 (.S [0x28292c22241d1e13173d1c2a18192316b1282c220509110713173d0d370f18191610063134317f2829b13122b3091107173d321c370f18192316b030100636347f,0x3431297f2c3305361d0b11071e13173d1c1808190316102a247fa32c2a7f0b11133d0d0f031028227f220b11133d0d0f10a82831287f3324361d0b111e13173d1c1819231610312a7f,0x50734370803b0303c063d237fb8859d8b87933db29cabb798832596bc9024237f233d247f292c333824361d0b1e341c2b370323303c1bbdb23d3d227fac3d2a7f9e25247fa232317f3736337f,0x36118707933798089630bc3c90103d197facb3b885b69d8b91879e9397b29cb79888998396bc90ab3d247f2c3731297fb18591878db4b78f88b0bc8629237fa929312c333d237f,0x37032523303c1c1d1c7f3805360b131c3703163c1b069d2c24363237253c1b1d1e1d7f293338363708303c19117f051d0b111317321c37180803163c1b3d1e7f333885053d197f,0x5360b11320d34373503303c93131c137f129b1b1d1b7f29313338363437303c06160f7f333805361d0b34370f03303c061c167f05130f16069c33380524360b1e133d321d1c7f,0x37033cb0859187938db788bc863030297f8310067f29313338363437303c100f067f8618167f3c0c047f043c120c7f043c0c92121b127f851e861d167f293133380532343503303c13333893130d7f,0xbd36307f2c34297fa936878634307f858b8793b28db583b0bc8634337f2c363234373525b3b885b6369d8b91879e93bdb28d9cb7378883a3bc863330333805360b130d34b033307f,0x893c3c047f3234327f3138343c0d057f38373c11087f9d9c25237f232c257f1d233d2c7fbd2c297fb2ab063c3c377f0337327f8b918793bd8883bc8637367f918793bdb788bc8636337f8b938d8335347fb10b0338367fb836337f,0xbc08077f31208983bc0909077f31093d0887b1b889b6b4b70707067fb1891d9d0787b41c06057f380536873498903c067f033c3338050b071e13173d0d1c18080316301006bc3c097f,0xa03c377f0b3d3c322b7f22243d1c2bb20b130d03203235327f0b32032037357f0b8707328835032038377f3638077f3632373520b8b1b336b6b2b708383c387f87bc38057f05383c387fb88bb78308077f,0x96130b7f221113170d0f18081620108ba29d9e931397bdb29cab98a396160b0b037f323c0d7f221d0b1e13173d0d8d1c2b18162010903c037f9d8b9e9c833c057f0337327f0b13bd033c377f,0x3d170b7f973d1e7f971e167f321c137fa2a011107f22113d90a2a010100f7f96971e187f1e173d98971818167fb220100d037fa2a0900f0d7fa2b28f83a0900d0b7f9e9816137f22a211919e1797b29cb7189883130b7f,0x8b08037fbc1e1d7f1d1e3d3c7f9ebd3c087f0b033c38087f8320097fbc3d077f3c3d1e7f9c33257f033c097f3c31097fbc31077f3134077f0736347f8b1e1d7f368838077f9c25247fbc3d307fbc3d327f251d1c7f833d107f83233d0b7f1337327f8b83bc3d1d7f8b3d187f332c1d7f3224227f,0x1c3c1e7fb31e9c3d3c7fb3bc3d037f833d2b7f3c3d1e7fbc3d2b7f83bc2b0b7f8b331d7f9e330b7f3c3d1e7fb31d1e8323bc3d0b7f3d2b320b7f8b320d7f32130d7f8b933d8d2b32037f3220037f200b037f3220220b7f22833d0b7f221e3d20110b7f910b087f,0x9c330b7f0b8b231c7f0b1c33237f233d337f33233d1c7f33231e1c7f333c1e7f]) (.X [0xb033c362e7f15120c0537357fada7afb53c3c377f13120c052f383c36317f858b929abc8c9537367f1513120c053b3c3638050b12132f37033c0c153bb6b8853a8b9383bc3636347f,0x9634157f2839042214053a12131a3d0d0e0f1819160c153bbc3c3c387f0b0338317f0b033cb83838367f033c36267f] 4 59 262144 (.S [0x3d3d1e7f9e3d1d7f3d9f1f1f1d7f1e3d1f9dbd3d9f1d1d1c7f1d3d1f9c1c1c137f3d1f989abd9f1818167f9abd9f9816137f1a3d1f1c181693bd9f9c13130d7f93bd9f9c0d057f13933d0d8d1f1c9c3c057f,0x189a18981a3d1a7f9a1a98183d1a1fbd3d1f7f]) (.S [0xbdafaa98a5969ba60c047f242712131a3d0d0f1825160c1b263c047f0605047fada839b9b10484a21494a43abaa792939abd8d8eb4afb78f98b59983a5968c9b95bb3c057f,0x31221a3d341819ba05133d0d181916063a3b3a7f121a3d01030c2f277f22270b121a3d0c372f7f2227121a3d2f3b377f2d222e3a271a3d342f373519263c3b7faca4a792939a0c047f,0x1213171a3d1819160c15312a7f282214241213171a3d2f2a18191615b13a3139317f2d312c2e34352526b931042e0512131a3d0d1819163c261506393a2839ba3a397f,0xaeb5a63b347f2e12131a3d011819160c152c257fb43b3a7f12133d181925160c15342c7f2d2c2e3a12133d18192516261539347fa29a2c247f292c12131a3d0118160c152a247f221424312a7f,0x1818157f18160695a8b9a2a49abd98b5a5bca61515127f2822241a3d18161b1592a4a7bdb5a59ba612120c7fb1aebda63c357fa229247f223d3c352d7f2d222e123d3c0c26153b357f3b342d7f,0x171a0e2f2a181925163c0c2615bd813d3d1e7f9e3d1d7f1e3d9d1d1d1b7fa22e257f18120c7fa8b1a2bd3c3a7fae3d2a7fa63d3d247f1d9b1b1b127f16120c7fb9a492bda5a616157f1227267f39243d2526989218157f,0x29a9312cac142eae0b0e012f2aaa033c3d227fa91301182516263d247f0b131819169a24270b12139318982516960c26151a3d2d2839312c22142e24271213bd3d1a7f,0x3c94012a031417147f14012a0319177f1417012a0325263d197f0b2f033caea2812e2e2c7fa2ae812c2a7faca294ae812a287f2d29312c2e0b012f2a03a8b131948b8e83bc2828227f2d283d227f,0x5130d7f3904050b0d0f3c0c9339240b0f25261316137f2418137fa618157fb9a5a616127f39240b1213250c2618167f39240b121325160c26151a187f0b8b2faf03833cbc31287f050e039414037f,0xa23c2d287f283d3c140e7fa29abd818327267f27033ca693819899962626257f93819896a625247fa281832f2e7f0f16130c7f2a22147f2229017f2928227f28222e2f260b037f282e038b0b130b7f39b90d057f3904130d7f,0x3c2f287faf28227f012f0327227fbd3c277fa2bd271a7f032e227fbc3d267fbd3c137f3d26137f2616137f2618167f2798261a7fa61a197f9539067f8639057f2616137f999626187fbc3d127f8314057f9539357f3c2e227f3c2d227f063a397fb9ba06047f060f047f840f0c7f0c160f7f0f0d047f,0x3c39157f39153d3c7fbd953c227fbc220e7fa2953c287fbc3d0e7f223d280e7f8ebc28147f282a147f288e2abc22147f9422017f018128227f8122037f22948128037f28223c037f3c2f227fa201032f287f]))))⟩
noncomputable def E1 : Ct := ⟨1, 7, 66, 0x7f7e7372625a59585756545352504f4e4d494644434241403f3e3b39382e2c2b2a292827242221201f1e1d1c1b1a191817161312100f0e0d0c0a0908070603020100, 0x407dde25fcb005f97ffcdf7cf, 0xf7be46910a7200eefef7bb8fb700, (.X [0x13f017f3b413b7f2b422b7f2242227f2a422a7f0341037f023f027f2740277f0940097f2640267f1840187f0441047f0641067f] 4 5 256 (.S [0x581013f017f813f027f3f823f0205027f3f0201853f010506057f]) (.X [0xa6a29f9b9a9897949391908f8e8c8b8988838207067fc1c03ebdbcb6b3b2aeaaa6a5a2a1a09f9b9a9897969493928e8c0c8b0b8a0a89098808870784820606057f,0xb07037f93830c087f4014131206037f184017141307047f100f0e0b0c08047fc2c0bdbcbbbab9a684830909087fc2c0bcbab9b6b3aaa69b9894908c89848308077fc2c0b9b7b6b3afabaa07067f,0x841b147f831a137f841a177f4040097f1b1814037f191612037f830e077f] 5 16 4 (.X [0x87858483828141067fc00642403433322d2c2b2a2221201f1e1b1a15100f0e0c0b0186c1413f3e3d3c3b3a39373634333231302f2e2d2c2b2a158784830611067f,0x8715117f053b413b7fc0b98415067fc2bfbd3dbc3cbb3bba3ab939b737b636b434b333b232b131b030af2fae2ead2dac2cab2baa2aa5a2a1a09f95908f8e8c8b898841067f,0x871e157f0441047f0341037f8715067f3c3a393d41057f3c3a393e057f403e06057f8315117f] 3 64 262144 (.X [0x8e8d8c8b8a07047f401b1a181716141312100f0e0d0c0b0a090807068442403a393431302b2aa52522a0201f1b1a1817169515141392129111100f87060441047f,0x1b1a191816019282811212047f1b1a1620131204037fc2c03d3c3b3a393736332f2b2aa69b9a94908f8e8c8b898841077fc242c0bdbcb3abaaa2a09f9b9a9897908f07047f,0xb6b4ab95921b1a7fc2b9b7b6b4aba29b95921a197f42393736342b22211c1b1a99c2b9b7b4ab9c951919167fc2b7b4aba6a09c16127f9612424035342d2c2b2221201c9219127f,0xb4100f7f3c3a393734108f0f0f0d7fa20e0d7fc2421d1c7f0b0b077f421d9c1c1c197fa506047f401412037f88893d047f220f0e8d8f0d0d0a7f42221a137f8f8d0a077f2a222120037f98948c421b7f42342b222119127fc2b9b71b1a7f,0x98361b7f8340117f9140127f8b220e7f8318167f2a422a7f2b422b7f2242227f413f3d3c3b3a3937363534333231302f2d2c2b2a29252221201f1e04030201c242421b7f42421d7fbc08047fbcbab9b7100f7f] 2 64 1024 (.S [0x35332b02013c3a7f3f3a3938352b0201bc423936332b02013c3d3c7f423c3a3936332b0201413d7f8104037f423fbd3dbc3cb63634b3332aa22221201b1a05048202810141037f,0xaaa2a1a09e9b9a9583810505027f1b1a15120582423f342a2221201e1b1a15010203027fc2422221201201352c7f422c2b22212012b5123538357fbf3f353a387f423f3d38363c3a7f,0x363331302f2d2c2b2a2221201e128131302f120102017f31302f3f027f423f373634332b2a1b1a0201b9393c397fc2ab3a357fb93d3a7f8106057f9e05037f413b1e15110385c2bbb7b405027f,0x1abc24239373633252221201b1a12042b342b7fb33b377f42302f2b2a252221201b1a12b4302f1b1a12053437347f42bf3f3b34332b2a1b1a39377f9e01423f3b3a398102017f,0x2521201e1b1a15120706050403020142227fc1bfbcbbbab9b7b6b333b1b0afadaa2aa5a2a1a09b1b9a1a92128707422b7f422b413f3c3b3a31302d2c252004ab2b047f,0x2342a7f3f373433302f1e050201422a7f31302d2c25201e15120503020122217fc1878685848202421b7f410706050402221b7f9592878685221a7fc1bfada1a092812c2b7f4131302d42227f,0x9520167f8220017f41311e1615120704a031302d2c1e150502012021207fbfb0858281422f7fc2bfb08582812f2a7f3f302f0502372a7f3733413d3c3b3a393736b39e33332a7f37302f05342a7f,0xbb413a7f41073d3a7fc2c1bfbdbb9e8782813a397fc2c1bf3fbdbcbb3bbab39e1e828139367f3f3b3a391e0201b6c2c1bdbcbbba3ab9399e813636337fc12d017fc1bfa1a092812d2c7fb942347f,0x2515110706059e42251e201e7f021e157f0220157fbb423f7f8630057fc1bcbb42337fc2313092bb3f017fc2bf9e82813b3a7f303b067f222120127f8442207fb33b397fc23c397f053b307f423fb1302d25120706050201413b7f,0xc241207f422220077f8720057fc204017f0525207f878525067fc206017f87201e7fc241017f828321017f4292873b067f0630257f4230871e067f8542307f8530027fc23b1e7fc2bbb01e027f25201e057f821e157f8215057f821e157f8515117f0591111e3b309e1e117f,0x308131047fa08431127fa02d127f312da5023b127fa5923b077f873b3a7f073c3a7f07423c7f123b317f3b3141127fc18412037f2d2520030221127f1222217f9222077f87221b7f871b047f04421b7f8742417fc18442067f8642057f123f2d7f04421b7f85423b7fbb42417f,0x520027f2025057f20a52530257f850520017fa5050130207f200131307fa0302d7f30053b257f8220127fb031047f]) (.X [0x1716951515117f1b189115037f4240bbbab91b1814131207037fbbbab906037f401b181514131211100f0e0c0b090807060583423d3c3633321511100f0e0c0b0908070341037f,0xbb09037f4040187fbab905037fba08037f931f177fc0bab9a69318177fc0bab9a69f981817167f9617157fbab916047f401b18161412047f8412037f14131211037f] 2 7 8192 (.S [0xb07a2c24222221f7f422221209fc2c097938b871f1f187fc2429f1f8b8887180c7f421893130b880807400c7f421f180c0b08c04040147f40221f181713077fc014137fc0948713037f141308037f,0x722207f8722137f1342227f9342407f9340087f8840187f42221f137f2220931f077f871f177fc207401f7f88180b7f40221f981817880b077f228b070b0c0b7fc20740187f1f07a01f2021207f201f22212013a222217f]) (.X [0x86100f7f860f0e7fc03d3c3a3936332aa6948941087f42401b18140908047fc013037f8f0e0b7f8f8e0b087fc242c1c040bdbcbab9b3aa9b1b981813108f0f8e0e8c0c8b0b098408037f] 2 8 32768 (.S [0xc40087f08180c7f0c0840187f180cc04040147f401814087fc08814047f8414097f0941047fc109037f]) (.S [0x3c3b3a39a641097fc1bab9b6b3b240037fc2bab9b6a69b18147fc2c1c0bab9b69b9814047f42401b181409047f3d3c3b3a392689c242c1c040bdbcbbbab99b1b98189010840909037f,0x11080540147f941440097fa69b42187fc2a69890853a097fa6989039097f423a3736332f2a3b077f063b3a7fc287863b097fc287868539087f423a3936332a3d087fc290888786853c097fc2888786853d097f09413d7f,0x5421b7f363332a9080740267f2639377f3a40267f888726097f423a39373633322f2e2a29a62641267fa641407f0511037f3940267f2926c0bab9b6a64040187f1112057f110513127f12110514137f8514087fc198131240147f,0xba2b2a7f413d3c3b3a39373634330807aac2bbbab9b7b4afab2a2a297f4237342f2b2aa92929267fc1bdbcba3434337fc2bbbab9b7b43333327f42373433b23232267f2940297f0505037f85421b7f,0x823a397fc1bdbcba858237367f413d3c3b3a060502b9ae3939367f423b3a39372f0502b6c2c1bdbcbbbab9aaa688873636337f413d3c3b3a3937362eb3ae888733332a7fc1bdbc2b2a7f,0x5023c3a7f3a3937342f2b10060502bc39373634332f2e2b2a080706053c3d3c7f3c39373634332f2e2b2a413d7fbdbcb6b3aeaa413b7f36332e2abbc13b3b3a7fc1bb8786853a397f,0x3437347f4234332b2a1039377fc2b3aa39367f42373634332e2b2a10023c397f372f0236077f3937362f3c077fa636087f903c067f3c3937362f3a077f863c3a7f368786853a087f42373634332f2e2b10083c3a7f,0x3382423a7fba3ab7422b7f423a37342b7fa6422f7f2f36267f3687422f7fc22f2a7fbab642397fc23a267fc23a3639267f3aa626392e7f3a39372e7f2faea6372a7fc2aeaa37337fc23a39337faa37347fba34107f2f342a7f422f2b2ab42f1037347f,0x85423a7f3a85c20505027f05820239027f8239077f0737027f8737267f0737027f2607858242377fa6372e7f37ae2e332e7fc22e3a337fb737423a7f])))) (.S [0x1918171695b7b4991515117fb9b715037f1a191716413a7fb7b499199511037f191511831915110341037f423a39361b1a1817413b7fc242bbbab9399b9a9998979695159111830341047f,0x1b181716393a397f4239361b18173b3a7f9842421b7fc2c0bbbab9b7b6b4b3aaa9a71b1a7fc2c0bab9b7b6b4b3aaa9a79b1a197f424039373634332a29271b1a99191540279519157f,0x3639367f42422b7fab42347fc0b4a71818177fc0b4a79817167fc0b4a7989716157f422b2928221f1b18171615b442281b181716153437347f4234281b1817161539377f42373634281bb942363a397f,0x2242347fc242b4221f7f4234229fb41f1f187f42342a281ba9a89b2929277f29a72740277fa740187f1f9840181b187f349f1b42187f34281b18c2a942422a7f421b332a7f422a1bb3421b333642331bb636337f,0xa842347fa834297fb4291b7f34281b42297f421b2a297f34b4221b7f3429421b7f])) (.X [0x9d9c9b98978c8b16157f1f161540221f1b191817160c0b95c2a4a29d9c9b991515117f24401c11424024221f1e1d1c1b191817161591c2c0a4a29f9e1413121111067f,0x921b1a7fc2c09d9b921a197f4240242322211f1d1c1b1a17991919157fa316157f95231e7f23209e1e1e117f1b1811067fc00c18177f1f1816127f1b1816117f1f171611067fc2c0a29f92989117167fc2c0a4a29f16157f,0x8622117f91221f7f86231c7f92241f7f921c177f921d1a7f928642117f24231d1c1106c29f4242227fc2c022217fc2c0a4a29d21207f42402422211da020201e7f1212067f4040187f42232219127f988c42421b7fc2c0971b1a7f] 5 17 8 (.S [0x99241c7f1c42247f1f1242227fa424a323a222a1219f1f999212421d7fc242a31d1c7f42241d9c1c1c197fc2a4a39d9c9719167fc2a4a39d9c9916127f422423221f1d1c19171692a4a3a29f1212067f,0x121f167f92121f177f97961f197f191716129f19121f221f7f221f24197f9924217f2223197f241923217f2221a322192324237f23211942247f]) (.S [0x968c8b8a42227fc2428c221f7f42229f1f1f187f42221f1b17160b0a06400c7fc2429f1f0c0b0a40187f42221f1b1817160c0b0ac04040147fc014137fc09413127f42c01b1817169414931312067f,0x6180c7f061b187f861b0c7f8c1b177f9b1b180c17067f1b18170b067f1b18170c0b16067f1b1817160c0a067f178606180b0a7f1896160a060c0b7f0b0a401b7f401817160c0b0a06421b7f9b9742227f]))))⟩
noncomputable def E2 : Ct := ⟨1, 7, 95, 0x7f7e73726f696867666564636261605f5e5d5c57565554535251504f4e4d494847464544434241403f3e3d3c3a3938363534333231302f2e2d2c2b2a292827262524232221201f1d1c1a191817161511100f0e0d0c0b0a0908070603020100, 0x83fff0ffe3fff77fffffb7e3ffcf, 0xffdffffcdfd909fffdb7fdeffbde, (.X [0x25c027f535e537f465c467f045e047f245f247f015c017f375f377f325d327f335f337f3a5c3a7f035e037f155d157f315d317f065e067f1a5f1a7f] 4 5 256 (.S [0x581015c017f815c027f5c825c0205027f5c0201855c010506057f]) (.X [0x838207067fdeddda5ad656d555535251cdc7c3c2bbb7b6b3b2b1aaa9a8a4a3a2a1a09f9a99989795949391908f8e8d0d8c0c8b0b0a89098808870784820606057f,0xcdcccbc7c5c4c3c2c0bfbdbcbbb9b7b6b3b2b1a1959392918d8984838208077fdfddd6d1cecdcbc7c4c3c2bfbcbbb7b6b3b2b1a1a095949291908d8c898807067f,0x5251550b06027f9392918483820c077f9392918483820d087fdfddd6d4d3d2d1d0cfcecdcbc7c3c2c0bfbebdbcbbbab9b7b6b3b2b1949392848209087fdfddd4d2d1cfce08077f,0x820a057f908f120b7f920b067f838432317f83841a157f838418157f585254157f595356157fd1cd13087f8b8a11067f504f4e4d157fd1d4d615097f315d151407047f959284944d097f5a56554d1007037f31155d14130b06037f565306027f,0x8417147f5d5d097f] 8 20 4 (.X [0xd0de0d097f868531097fbfd3d2ded110097f5e5c535251504f4e4d4b474342403f3e3d3c3b37363332311a1817141315097f] 5 9 8388608 (.X [0x1186de5e5c5a5958574c4a4948474645444342413f3e3d3c3b3a39383736302f2e2d2c2a292827262524232221201f1e92910d0c0b85048303820201060a067f,0x15140d0c0b0813125e06037f9392065f5d413f3e3d3c3b3a39383736353432302f2e2d2c2a292827262524232221201f1e1d1c1b1a1918171615141312860a067f,0xacaaa8a7a6a5a4a3a2a1a09f9e8d8c8b85828112de12067f5d5c5a5958575655535251413f3e3d3c3b3a39383736353432302f2e2d28242322211f1d1a1806037f,0x4443423a3938373635343227262524232221201f1e1d1c1b1a19181716100f0d0c0b0a0192dfdddccac9c7c6c5c4c3c2bfbebcbbbab9b8b7b6b0afae12067f,0xdfdcdbd3d1d0cdcac9c7c6c5c4c3bebcbbbab7b5b4afaeacaaa8a6a5a4a3a29c9a999391908f858281168316127f245f341c351b1d1f16125f5d5b46459212067f,0x965e127fdfddafae9c9998979693908f8e8d8c8b898785825e067f3721201f221917165d5a4d4743423b3736322a2824232221201f1a19181713100f0d0c0b9616127f,0x312117f1e161306057fddc28d8c110a7fde165e96999786931e167f5a0d0c0b0a057fdfddaaa4a15e097f371920221712067f5dc2151411120a7f5d56530d0c0b06027fdfa6a5a4a3a2a1a09c99975e127f,0x2c2b2a2827262524232221201f1a19181513110f0d0c0502019e951e1e127fd2d11f127fdd8b11067fd1831e067fd386de18127f5d151412057f321a1817127f343519160a7f32181716057f1e1f12117f,0x9895918520201f7fdfddd1cdc7c2bfbcb6afaeacabaaa6a5a4a3a1a0999897958f8d8c851f1e5f5e5d5c4d4a494746454443423e3d3c3b3a39383736349e1f1e7f,0x3e3d3c3b3a39383736353432830306037f9117167f035e037f1313067f0406047f322312067f918536217fd3d22320127f3738393a28271e0a7fddcdc2b691852121207fddd2d1cdc7c2b6b0afaaa4a1201f7f,0x928d8c8b8a885c037fd9d6d5d3d2d1d0bfb5afae5e037fc3b7c4c2c8c7c5bdc6c9ccbecadcc1035e5c5a5958575655535251504c4a4948474645444342413f8306037f,0x9023227f5f5d514d473f3c3b3837362f2e2c2926252423201a19100fa222221e7f06413f7f8b110a7f555e027f535e537fc6cc08067f56555e017f3b3d3e1e0a7fccc9c7bebdbcbbca0a037fddd39594935c037f,0x815d0a7f8621187f06463a7f86251b7f86271d7f8153037f9142217f985e097fa49a53127f35aa5f5f247fdfddd3d2d1cdcac7bfbcbbb8b7b6b5a92424237fdfddd2d1cdc7bfbcbbb8b7b6b0afaca8a6a49a23227f,0x8a38067f8638127f9242167f8a3c167f0644387f8a39067f0645397f06483c7f8a36067f8636127f084c457f06473b7f0642367f855d067f9224217f8639347f86261c7fb7ba0a067f863a127f] 46 47 536870912 (.S [0x1312100e0b2c267f5f3826252423221f1c1916100f0e0b2f2c7f5f3c382c2a292826252423221c1a19100f0eaf5f2a2928242322201f1a19171413100f0e0b2f302f7f,0x969290865f247f5e5d3f36211f1615120b06a45f5d1a19161512100f0e0b242a247f5f241a1916100f0e0baa2a2f2a7fa43f2f7fdd251c7f5e5d25100e0b06261c7fa55f267f5f5d1c162c267f,0x13128e8b0b0625227f5d362322201f191714130f0e0c0ba55e2f2ca2229f1f1613120e0b062526257f5e2523221f1613120e0b065f267fdebf3fbc3cb838b7b6a6a55f247f,0x3f2f2c26237f5d0694231420147f5d171413120c0ba05e5d2f2e28141312062023207f5e5d3f2e26201f171413120b0625237f9f5f257f2f2c9f26227f5e3f3c2f2e2c26201f169325227f,0x2e2c281312061f221f7f5d0b951521157f5e5d0c0b0621187f5d18150c0ba15e5d15062124217f1a24237f3c3837361a107f1f23197f23221a24107f922f207fdd190c7f5e2519170c7f5e5d2523120c0b0620177f,0x999794908e8b062f237fa8a39f8e2c227f2ca9a8a3a09f8e2f227f1222197fdeafae289222167f9325167f2f2825221f167fbfbcafaeac282219961f127f96251f7f961f5f191613120b9f3f3c2f221f7f,0x22190f7f5e220f0e0623197f190f0e29237f3f25122f197f3f3c998e2f247fa8a22e297f3c998f8e8b2c247fa82e207f2322190f0ea92e292f297f2e28938b2f207fbfa4998f8e8b2c237f5e3f2e2ca9a4a09a2f237f,0x9628127f9a3f2f7fa59f3f237fde861c167fa59998975e0c7fde5d177f903f2f7f1c932f167fde0c067f5f5d3f180c19067fde8619127f8625177f973f2f7f8b251f7fde8617127f12062e287f3fa82e1f7f9f2e227f9f3c247f862f147f5e3f3c38373625190f7f,0x130b0618177f5e17130b065d187fa55e137f36b2325d327fb23298978b5d157fddb215147fddb29514137fde5e13077f5e5d322f181715140e0b07069322131f137fdf3f247f2c281f0b7f9f2c267fa25e2e7fa22e237f2828167f,0x8e5e0b7f5fde3f3c2c1c2f0b7f22280e7f5e3f3c170b7fdfdebfbcafaca59c97170b067f5f3f3c250b1f067f5f3f3c062f1f7f8e8b862c287f220ea82c0b06282f287fdea828a29f8e8b862f137f932f177f975e187f,0x903f1c7f901c0e7f5f3f3c2c1c2f0e7fbf1c1a7f8f2c197f3f1c2f1a7f2c9a2f197f3f3836250f7f5f3f3c1c8f250e7f8f25197fafaca5190e7f5f3f3c2f2c251c19100f5e0e7f99908f8e5e227fa25e2f7fdfbfbcaca59c5e0b7f,0x32b63637367f3738367f37365f387fb85f3c7f5f383f3c7fbcb83f107f3f3c38b7b65f107f3c38363f107fbf3fbcb8b7b6100f7fdfbfbc8f100e7f90380f7f3f3c382c0f7f8f2c0e7f]) (.X [0x6302d7f2d1d30037f061230277f53b0d392868330302f7f] 0 1 64 (.S [0x8c0b0a7fdd8d8c8b0a057f1285dd5d8d0d8c0c8b0b8a0a0505027f1514131206027f5d1514130d0c0b0a060582025c027fcac9c8c7be3ebd3d5c017fdc015c4a4948473e3d1281120102017f,0x3bb6bb3636327f423b36b242325d327fc242b2325d157fddc2b215147fddc2b29514137fddc2b2959413127f95159414931312027f921202017f8212057f3215141312dd5d5d0d7fdd5d0d0c7fdd8d0c0b7fdd8d0b0a7f,0x4a5c3e7fdc4a497fdcca49487fdccac948477f5c4a4948c74747427fdc5c3e3d7fbd3e3c7f47c24242327fbebd3c3b7f3e3d3cbb3b3b367f]) (.X [0xa4a30404037fc7c3bbb7b6a8a4a3a2a19f8403027f5e565553504d4a49c2b6b2a19f9897959493920605840483030202017f] 5 16 67108864 (.X [0x83341d7f35341d1a11037f35348311067f] 4 9 512 (.X [0x820d0c7fdddcb298958d820c0b7fdddcb298958d8c820b0a7fdedd5ddcda5ad0cfcac9c7c3bebdbcbbb7b636b232a821209f1f1e98189717169594938d0d8c0c8b0b820a057f,0x375d067fde86835d127fdddad9d8d75c0a7f825d0a7f155d157fd0cd16057f215d057f06050302325d327f5c3b373633322a29282421201f1e1a1918171615141312dd855d5d0d7f8a5d0c7fdd5ddcb2970d0c7f,0x8236117f8232057f0221187f368221117f9121057f36215d027fdc3624219e83823b5d067fca5d057f] 5 18 8 (.X [0xa58582221f7f5c2c2b2825242322059f1f8a1f137fddd2d128067fddd2d18a28137f3224201f1a18170d0c0a93deddd3d2d1aca9a828a4a09f1f9e918d8c8a858483821313067f,0xd51a137f98281f7f1a5f1a7f335f337f331adf5f5f267fdf26257f5f26a52525227f845d137fdd1f067f8413037f1f280a057fdc221f7f] 1 5 512 (.X [0x93928324067f82180d7f82170c7fca16027f925c067f81160a7f0428227f228428037f01120a7f5e56555306017f82160a7f0d0c0a8112027fddd2d18328067f5edc53cabb36acaaa8a4211f1e181716151413128106027f] 1 17 8 (.X [0xdedddcbebb86831e167fdedddc5cd3cdcabebbba3a35a424a323a2229f9e908f868116057f5c3a35242322a11e160112057f5c3a3532242322a11f1e18168505838112027f,0x2322188316027f82361f7fdd821f067f825c1e7fdcbb821e067f5c814d351e100f0116017fdc5cca3b35a4241f828116067fdd841f037fb55e127fca16027fde1f8413037fde5d3a35242322211f1a18161312037f,0x108422037f5d2423221f047f841f037fde3e3a2423a2221f181e037fde98831e027f813a027f84221f7fa499985e167f23855c167fdd1e037f3a2322965c037f3e3d3c3bba3a36b53532a3a283815c027f3a352416027f,0xbba45e187f181f047fde9f18037f0321187f035d217fd31a037fd3ca24167f055c357fa49a1a181713047f1e221a7fde8635037f351a16037f015c357f9e19167f241a1923167f9e9623037fbb5e1e7f24231a22047f24231a22037f] 1 61 8 (.S [0x52514d3b30241a10d3de5ed6d5cdcabba49a908f825353357fded6d5d335067fd6d5d3cd35057fded6d5d3cd908f868535017f013a357f813a1e7fb54a167fded3964a037f4a9e3a037f033e3a7f35833e027f,0xa45e3b7fa453307fbb5e517fa49a9053517f53561a7f3b47247f3b244d477f473b24cd4d514d7f1ad69a5656557fa453027fd69a55537fbba45e4a7f4d3b241a10d14d3b241a105152517f514d3b241a1053527f995e357fd1ca8f5e537f,0x1718047f17045d187f98845d1a7f5d189add5d1a1a197f0423177f84231f7f9f23037f83231e7f5da31a1e197f195e1e7f995e0f7f8f5e537f8f53247fa4531a7fa49a53107fd310037f9e101a037f0324107f9e831a137f5d1a1824047f1a8424137f13035e247f]) (.S [0x3bb6bb3b3636327f3b36b2325d327fb25d337f5d32b33337337f373b337f37363332bb36323b3c3b7f3b36323d3c7f3c3b36323e3d7fbd3dbc3cbb3bb6b23e027f])) (.S [0xd2d12a297fddd2d1acaa989329287f5d512c2b2a2918a8acab9828281f7facaba81f027f8517167f8516027facaba81f057f201f1713057faca9a88513027f281f17160a027f1f17169515941493130a12027f,0x2017057f8582170a7faca9208a17137f139318177f5e5329a02017135d187fde86065d0d7fa4a098978d0d5d157f24200d95dd1515147fdd9514137fdda09897959413127fd3d12c2b7f512cab2b2b287f932c297fddd32a297f,0x5251065d2a7fdeddd3d2d1aca02a187f5e065d207fa02a297faa5d247f2aa4dd2c2a2424187f2c2a2429187fac2ca09829177faaa920057fdd9824207f2a292405a0ded3d2d1862020137faca92917027faca92917057f,0xd153527f5352d151512c7f2c5e517f5251ac2c5e537fd353d252d151ac5e2a7fded3d12c067fded3d2d12c2a067fded3d2d1862a207f5e535d2a7f])) (.S [0x8432157fb23298978d0d8c5d157f0d0c0495ddb21515147fddb29514137fddb29897959413127f95949312117f32845d0406047f5d321817150d0c0613047f8413027f1514131291131111027f0213117f131106027f,0x45d327f5d320d047f04b20d04325d327f3204180d7f320d17047f845d0c7f0c13047f0c8417137f130d840418177f84180c7f17130d0c045d187f])) (.S [0x59584a420a060302325d327fdc5c8606830382025d0d7fdcd959d858c242b2328d0d8a5d157f5958420d95dddcc2b28a1515147fdddcc2b2958a14137fdddcc2b2951594148a13067f,0x833b3b367fdccac6bab9b59e8a86838238377fdccac6bab9b8b586838237367f5c4a4645433b3a39383735b6dcd9d8cabbb5968a8683823636327f5c4a423b360302b25c5d327f,0xc4b5b48682814343427f5c4a494846454443353401c2dcb5b486824242327fb93a387fdccfcccac9c7c6c3bebdb98a8683823c3b7f5c4f4c4a494846443e3d3c3902bb863b367f,0x823e3d7fdccac6be8a8683823d3c7fdcad9e968a868382814646457fdcd9cac6b59e968a8683828145447fdcd9cac9c6c5b5b49e968a8683828144437fdcd9d8d7cac9c8c6c543427f,0x5a595857504f4a494847464544430a060201dcb50a06035c5c3a7fdcb49e8a8683823a397fb44a3d7fb446397fdccac6b59e8a86838239387fbcbb0a5c5c3e7fdc5ccfc9ad8a86833e3d7f,0x5a57494847c54544433e3d3c3b3a3935342d5c4a7f3a3935341e16c65b595857d050cf4fcac9c8c7be3ebdbcbb35b434ad2d160a860683038202465c5bdc5c467f,0x4f47c3433b49487fad2d4a3e7f3c3b353e027fdccac9c6bebcbab9ad06027f35340a068244433e3c3b3a3935342d81025c027f453e359e965c037fad4a3d7f5750484746c444433e3c3b4a497f,0x8350357f4644433a393435027f968345357f504a454443bab9b4960603025c357fdcc635017f1e3a347fcac9c61e017f35814a4946351e015c017f4f4c43493c7f160201b545444306013546357f3b48447fc85a497f,0x9e4a467f834a3a7f4a035c3a7f9e4a3a7f39349e833a067f9e863a0a7fc5c4c359467fd9d8d7504a3a39349e460a7fdccac9c7c4c3bebcbbbab90a027fb48a0a46027f504a4535167f4a3e3a9635067f4a494746445c167f,0x1e1646347f5b49464406034a347f345c4a7f4f49342d067f862d037f033e2d7f5a585751c93659457fd0c9c8c5c4594a7f4f493c2d833e067f4f9e390a7f393e0a067fdedad9443e39344a0a7fdedad9342d4a037f964a1e7f,0x96461e7f1e49467fd79e9649067fd0c9c8c7584f7f9e49397fc74c3c7fcc3c067fcc433c0a7fd8493c4f0a7f3c5c0a7fd83c8a4f067f4f9e39067f4fbc065c397f5c4f4946397f5b494434167f9634037f5b968a44347fb99e8649347f4944b946347f,0x5a5a587fdac7c3b658457f5857c4c359497fc959457fdad9d8d7d149b645167f164a457fd8d74443490a7f5bd744167fd05e597fd8d7454449167fde5eda594a7fdad94a0a7f0a504a7fded9d8d78a8350167f504a46167fd8d7461e7f,0xc646c3968a8358577fd0c7c6c358497f58c7c35a487fc85a597fd8d75b167f4557517fc859447fd0c8c6c5c357497f595850494645160a03d7c8c35757447f0a443b7f5bd9d78a44167f1649447f590adac8c7c35a587f,0x83470a7f8a473b7f8a3b367f3b0a43367f435a0a7fc35a477f5052517f5258507fc5514c7fc54c477f5ad252504c45160a0358477f3b36c3da3b4347437fc747360a58437fc7c358487f0a59437f48c38a59587f585b487fdb58467fdbd9d050c858577f,0x52d15151457fd145037f5253517f52515e537fd3d2d15e507fded3d2d150037f504516037f50451647037f96470a7f])) (.S [0x85815c027f5c46454443423a39383736825c3a39383736271e110206027f110612027fd0c6c5c43a393837271e16828112057f5cd04645443a393837271e1612910302010a057f,0x361514131291c6c5c4c3c242bab9b8b7b6a79e12811111027fdcc6c5c4bab9b8b7a79e12118305017f110a05813a39383736015c017fc6c5c4c3c2bab9b8b7b69e915c027f,0x3a3938370a0512037fc6c5c4c2ba3ab939b838b7378312027f821e117fdd959413127fc6c5c4bab9b8b7a795949312117fc60a017fdcc6c5c4c3c242bab9b8b7b6a79e120a11429111017f,0x9239277f9227057fdd15147fdd9514137f8546127fd0835c057f5c3a393837271e057f8537167f8516067f16851e067f43423736861e117f911e027fc286821e127fc29e12017fd0c25c117f50c6c5c4bab9b8b705037fc60a037f5046454412037f,0x33a397fdcc6c4c3c2ba91858339387fdcd0c6c5c3c2bab991858338377fdcd0c6c5c4c2bab9b837367f5c50464544433a393837b6d08a3636327f36b20a325d327f320add5d5d157f833a057f,0xc54f397fcf459239057fd03946057fd050b6460a7fd08a8546037f83463a7f91443a7f45444342393837365c467f50c646c545c444c3431105035c3a7fb8b7b65c397f8346057f4645443a057fdc5cc5c4c39185833a397f,0x9142367f1143367f9143377f3744117f36c24243427f423644437f4342373645447f9144057f4450117fc450387fd04438057f50b7b60545387f44434238373646457fc4b8503a7fd03a057fc2b8b7b646397fc4b850467fd045057fc5504f7fc239127f])) (.S [0x95949312117f3a39383736352321201f19171611057f46454443423a39383736352321201f191716151413120191dddcc6c5c4c3bab9b8b7a38d8c8b8a85811111067f,0x5c4d473b3a3938370501b6dccdc7bb8d8a89883636327f5c47423b36b20c0b0a320d5d327f5c423a363532211f160d0c0b0a01dd5d5d157fdd15147fd016117fdd9514137fdd959413127f,0xdc5c3e3d7fdcbe3d3c7fdcbebd3c3b7f5c3e3d3cbb3b3b367f215d0a7fb5065c5c3a7fdc918c8b8a8685813a397fdcba918c8b8a86858139387fdcbab9918b8a86858138377fdcbab9b8918a858137367f,0xc211017f11ba06017f868b968a85015d5035160f0d0c0b0a0605813a35a323a121a0209f1f1611015c017f815c027f015c017f5d535046454443420d0c0b0a0806050201dc5c5c3e7f,0x8b8a503a7f45444342085c467fdd5d500c0b0a055c3a7f5d500d0c0b0a0511017fddd0c6c5c4c3c2ba3ab5359997968d8c8b8a85015c117fd391885c067fdd8c8b8a3a067fdcc6c5c4c311017f,0x8b0b890988085d327f5d0d0c0b0842327f5d3632210d0c0b08c2084243427f420844437f2321201f1917165c057fa1a09f0521201f171285a30505017f43420845447f4443420846457fdd8c503a7f,0x5021201f19170f088505010b0a7f5c502120171692120a080605010c0b7f5c50211f16120b0a0605010d0c7f5c5036211f16120c0b0a88080605015d0d7fd0b68d0d8c0c5d327f,0x968d8c8b350a7f350a3a0a7f50065c357fddd38d8c8b8a35057f05063a357f858635017f013a357f36210d087f36215d097f990b0a5c167fd023212019170f0b16057fdcd0a3a1a09f8f8516017f21201f160a017f8a5c0b7f,0x8a50167f8b19167fa39912057f23198c0c1f127fd0a3232120991917920f1f057f851f167f121f0b057f920b067f50088a350a0b0a7f8b350c7fd335067f4d090836217f3642217f085d367f8c350d7f0d5d357fd0d035057fa047367fdc8535167fdd350a7f,0x85170b7f0b19177f195c0b7fdc178b190a7f8b8a19127f1223197f4d9223057f85230f7f0f50057f8f500c7f8c501f7fa0204d477f4736232120cd4d514d7f4dd14d5152517f514d53527f52514dd3cd5353507f505c537fdc8f8c500a7f8a50357fd35c357f,0x894d367f4d3621097fcd4d8921077f87210b7fa1870b087f880b0a7f8821057f4d2120077f0b0a17087fcd218720057f21208817057f])))) (.X [0x9080a017f325d327f315d317f155d157f5f5c3f3e3d3c3b3a39383736333231262421201a171514131211dd5d5d0d7fdd5d0d0c7f8c0d0b7f8d8c0b0a7f0d0c0b09088a898881010a0a067f] 4 16 4 (.X [0x865c057f5c4e4d4b473e3d3c3b36820511057f] 8 92 8388608 (.S [0xdc46457fdcc645447fdcc6c544437f5c3b42327fb242157fdcc6c5c443427f5c4a494847464544433e3b15c2954242327f5c423b36b2423b325d327fdc9532097f42954232155d157f5cc242bb3bb232955d097f,0xc848c747c2425c3e7fbe5c3d7fdcbe3d3c7fdcbebd3c3b7f5c3e3d3cbb3b3b367f4a4948473e3d3c3bdc5c5c3a7f5c5c467fdc3a397fdcba39387fdcbab938377fdcbab9b837367f5c3b3a393837b6dcbb3636327f,0x42c7424748477f474249487f4847424a497f494847425c4a7fca4ac9495c3e7f]) (.X [0xdccfcecd373633322624211a178886858482815d097f] 22 92 128 (.S [0x15d157f5f5c4b433f3e3d3c3b37363332242102b15f5c4f4e4b432421090502315d317fdc5ccb4bc848c747bfbe3ebd3dbc3cbb3bb1319515949392911182025d177f,0xcfcecbc8bebdbcbab9b83737367f5c4f4e4847433e3d3c3b3a393837240502b6dd3636317fcb5d3f7fdd3f317f8115087fdf3333327fdfdcc3bebdbcbbb7b3a43232317f5c14131211085d157f,0x2dc5c5c017fdd37317f5c810111017f5c5c027f5c4b473e3d3c3b3631825d310211027f5c0201915c011112117f5c110113127f5c12110114137f5c1312110115147f5c5c3a7fdc3a397fdcba39387fdcbab938377fdc37367f,0x5023d3c7f825d117f115c027f5d4e4d473c3b3736323124210905023e3d7f5d4f4e4d473d3c3b3736323124210905025c5d4f4e4d473e3d3c3b373632312421110905dc5c3e7f,0x3236327fcfce372421898536317f5d5c4f4e48473e3d3c3231a10905023b367f43373633322421bb5d4f4e4b48b6363231210905023b3c3b7f5d4f473bb7373632312421093d3c7f,0x4f4e4b48a43c377f4f4e4d4b484309b74f4e4d3c33373b377fb74f3d7fb7a4a13d3b7f8937317f3b372432097f4f4e4b4847c3a10905025d367fc3bbb7b6a1095d327f5d2421b2433724210936327f,0x5c7ddcba4a1894747437f4f4e4d4b48473b09c3ddcfcecdcbbbb64343377fcb432437097f5d4b312185cbc7b6b1a4a10505027f3631055c027f372436097f245f247fa45f337f5f24b3243337337f,0x4e484d437f4fce4e4b484743367f4e485d377f43b7375d4d7fcfcecd4d4bc847b73109055d3b7fdd5d4bb609433b7fbe4f4e7fcfbebd854e4d7f5d4f4e483e3d05cdb74d4d437f4f4e4b3e3d3cc7473c7f,0xb648377fb748437fb64e377fb74e437f05a43e052424217f5d4f3e3d3c240531217fb7854b4b317f4f4b3e3d3c3721053b317f3e3da185053c247f3e3d3c31a105243b247fa485053b097f4bbebdbc24210985473b7f,0xb64f3e7fcf4fb63e217fbe21057f4f3e053d217f85053d247f4f3ea4a185053d367f4f3e3d054e367f215d4f7f4f3e3d053c217f4f4e3e3da1053c367f4f4e3e3d3c0547367f47054b367f05cbb64b4b487fcb48377f]) (.X [0x205d4d7fa0095d177f] 50 52 134217728 (.S [0x895d327f8932317f315d097f5d09b1dd3132317f3133327f323135337f]) (.X [0xb33e357f] 49 53 16 (.S [0xb7b6b3b131a6a4a095949392910984a15d327f5d5c4947433e3d3c3b3a39383733262421201817151413121104b2494743423a393837b12624212009043236327f,0x3e3d3c3b3a393837362624b15c4e4d494743423a39383726241a170906315d317fb138337fdcbdbcb8b133327f373326242132097f31095d367fdcc9c7c3c2bebdbcbbbab9b85d327f,0xdccec9bfbebdbcbab9b8a689863737367f4e4d4947c3b7a6a4a1a009065d367fdddccecdc9c7c34342bebdbcbbbab9b8b7a6a49a978936317f36315c494743423fb131067f,0x1112117f5c261113127f5c3d3c261211061314137f5c3d131211060415147f5c1413121106045d157f5c5c3a7fdc3a397fdcbaa08639387f3132177f26242136097f9836327fbebdbc43387f8943317fdcc3bebdbab98638377f,0x5c5c467fdc46457fdcc645447fdcc6c544437fdccec9c6c5c44343427f5c4e4946454443c2ce4242317fdd949347317f9a9736187fdd9794933b317fbdbca613117f845c5c027f5c820211027f5c3d3c2602915c2612117f,0x4e4d47433f3c3b37363331242120170906043e3d7f5d4e4d47433f3d3c3b3736333124210906045c3e7fdd5c5d4e4d473f3e3d3c3b37363331242111090604dc5c117f,0x3d3c3389373b377f4339373633262421201a17bb5d4e49403f39b6363121201714130906043b3c3b7f5d4d4947c3433b39b73736333124212017140906043d3c7fbd5d3e7f,0xa043367f4e49a43c377fb64e3c7fdd893c337fdd493f893d377f3c0937337f4e4d47433ca1a09a1a973b367f4e4d49473d3c3b09c3ddcecdbdbcbbb6894343377f4e4d49474309b7dd4e4d3f3b377f,0x4e4d47373b317fb64e477f4e493d3c26c749b6b1a6a4a121a0204747377f3d3c37312624212014135d477f4dc747b731201714130906045d3b7fcdc7bdbcbb5d437fddce4ecd4d4743367f,0xa4a03f377f262421201306044d3c7f403f3d3c86843b097fbca626a424a121a0201413098606044d3b7fc9bd4e4d7f4e26090604cdc9bdbca6a4a1a094934d4d477fcebf37317fcd4d3747317f,0x1a97063b217fddc0bfbdbcbba6a49a979493868421097f2624211a1736097f364e097fa4a13d377fa0863c397f3c20063b397f3c3b2049397fbcbbb9a049377f493db64e377fb7a049437f49bd3d894e437fc3b74e367f,0x9313840424177fbf938426247f4013043d247f261306241a7f40a6a0063c247f201714130604a45d403f3d3c201a17141306243b247fddc0bfbdbca697949386842424217f3d3ca4a09a3b217f,0x1a86061a13067f13241a7f0693241a1326137f931326047f13043c267f3c3f267f3c26bf3f403f7fbf40207f403f93843c207f205d3c7f5d403f1324207f843c3b7f843b177f2620179324047f8424147f3b9424177f]) (.X [0x3b3b367f5c5c3a7fb23e377fdc3a397fdcba39387fdcbab938377fdfdcbebab9b837367f024a5c4544434737365f5c4a4948474544433e3b3a3938373302b6dccac9c8c742bebbb3823636327f,0xb249457fb248447f025c027f015c017f4a49484746454443420201dc5c5c3e7fdc5c813e3d7fdcbe813d3c7fdcbebd3c3b7f3c3b5c3e3d3c01bb3b017f] 0 1 64 (.S [0x363249487f484736324a497f49484736325c4a7fb6b2325c3e7fca4ac949c848c747be3e5c017fb25c117fdc11017f3291dcb232811111027f321182329111025c027f5c4a4948473e1181dc110102017f,0x375f337fb35f437fdf33327f5f33b25f3243327fb3b243367fb75f437f5f37363332c35f3633324347437f5f43363332c736324748477f4849477f]) (.S [0x4747427f5c4746454443c24242327f325d427fc242b2325d157f4295ddc2b21515147fddc2b29514137fddc2b2959413127fddc2b295949312117f5d42321514131291c21111017f118111015c017f815c027f,0x4344427f434245447f44434246457f454443425c467fc6c5c4c35c4a7fdc5cc5c4c34a497fdccac4c349487fdccac948477f48475c4a4948c747437f])))))) (.S [0x5c4746454443c24242327f5c423b36b25c42325d327fdcc242b2325d157f5c4295ddc2b21515147fddc2b29514137fddc2b2959413127fddc2b295949312117f5d42321514131291c21111057f,0xdc5cc9c83e3d7fdcc8be3d3c7fdcbebd3c3b7f5c3e3d3cbb3b3b367fdcbab938377fdcbab9b837367f5c3b3a393837b6dcbb3636327f5c5c467fdc46457fdcc645447fdcc6c544437f4948c74747427fdcc6c5c443427f,0x494a487f49485c4a7fca4ac949c8485c3e7f4a49483edc5c5c3a7fdc3a397fdcba39387fc849477f]))) (.S [0x2624211f1e1a18160d0c0b0a01dddcd0928d8c8b8a868582815d5d157f5f5d3a3924211d1c1b1a180d0c0b0a0195dfdddcbab9a4a18d8c8b8a868582811515097f,0x2424217f5f5c5027262423221d1c1b1a050201a1922121157f5f5c503a391f1e16120c0b0a060502015d0d7fdfdcd0bab9a49d9c9b9a858218157f5f5c3a393837363227dd5d277f,0x32275d0c7f5f5d5039a7dddcd09f9e9c9a928d8c8b8a868582812727267fdddcd0a79f9e9a928d8b8a8685828126247fdf5fdddcd0a7a69e9d9c9b96928d8a85828124217f,0x821d1d1c7f5c503a3927211f1e1d16120b0a060502010d0c7f8d1d1a7fdcd0baa29f9d96928b8a85821c1a7fdfdddcd0bab99e9d9c9b96928d8a85821a187f9f39277f5f393837365d0c7f,0x37363227242322211f1d1c1b1a19850502010a0b0a7f5f5c503a393837363227211e1d1c1b16120a060502010c0b7fa450277f5f503a39389ddcd0ba96928c8b8a851d1c7f,0x3825f5c535251503a393837363227231f1e1d1c1a19120c060205027fde5e5cd03a393837363227231f1e0c0b02010a057f5e5012060503028a5f5c503a39380b0a7f,0x3837362724231f1e0b0301060a067fdfd3d2d1d0bab9b8b7b6a7a39f9e9d9c9a99928c8a8685815c027f851f0b7fdeb203025e5c535251503a39383736321f1e128203027f,0xb0a0192dfdcbab9b8b7b6a7a4a39f9e8b8a85811212067fd3d2d1d0cdb25e037f5e535251504d32835352510306037f855e067f5f3a393837362724231f1e12865e3a390a067f,0x5c3627232221201f1a190c0b019e86851e1e127fa3a2a09f5f217f1d1b160a7f23190b96dfa4a39d9b9a991616127f8581125f3a393837362724231f1e1d1c1b1a191692120a7f,0x1f1c1a1912057fded3d2d1d0925c057fdfdcbab9b8b7b6a7a39f9e1205017f8150027f500a0502813a39383736015c017f361f1e057f851e067fdf21207fdfa1201f7fdfa3a1a09a991f1e7f1f1e5f9e1e0c7f,0x9d1d9c1c9b1b9a1a991998968d8c8b8a5f247f50a4dfb78a2424237fdfb7a49c9a8a23227f5f3724231aa28a22221e7f5f24231a19160b7f8a271e7f3a5c3a7f995f1a7f5f3a39383736272312057f,0xd0cd3636327f36b2325d327f39381c1d0a7f8a37247f8a24197f1a1b0a7f8a5f0d7f8a19167f9c231a7f8a5f1d7f8d5f187f5c249f1f160b0a051a197f5c503a3927231f1b1998168d8c0c0b0a055f1a7f1c5f217f1a24217fd05f247f,0x815c3a7f5f5d1f1d1a0c0a0501badedc5c9f9a8c8a85813a3a397fdedcba8c8a858139387fdedcbab98a858138377fdcbab9b88a858137367f5c504d3a39383701b6ded3d2d136327f,0xded3d2d1d03a057f3a27231c1a190c1f057f231f1a190c0b057f0b1e057f5fbab6a7a1210a017f01120a7f8b1e127f1e8a015c127f27231f1e1c1a19925c057f013a367f5e535251d0509a0c8a0a85055c3a7f,0xd0278a1a057f1c1a23057fdfddb6369a500c7fddb6368c81500a7fd00c057f504dd1504d365152517f51504d3653527f52514d365e537fde5ecdb653507fdfdedddcd3d2d1b69d9a8c8a81503a7f231c19057f,0x51cdd14d4d367f514d50367f505d367fdd501a7f9a501d7f1d1a5f507fd05f017f815f217f5f2127017fdf81270a7f0a015c277f50a75c1d7fdcd01d0a7f8a1d1c7fa79d0a5c1c7f5f81210a7fdd211a0a7fdc211d1c0a7f9ca70a057f])))⟩
noncomputable def E3 : Ct := ⟨1, 7, 87, 0x7f7e73726b6a6966646261605f5e5d5c5a595857565554535251504f4e4d49464544434241403f3e3d3c3b3a39382d2c2b2a2928272625232221201f1e1d1c1b1a191817161511100f0e0d0c0b0a090806050403020100, 0xe57f7ffe27fff003fefffe3ff7f, 0xffff7fd95ff384fbbfeff99ff318, (.X [0x356037f0a550a7f0154017f2b552b7f2a552a7f0254027f1655167f4254427f3157317f2c572c7f3854387f4556457f0856087f3454347f1d571d7f0456047f] 7 19 4 (.X [0x414127f8a898418087fcac9c8c5cbcecf0c087f918f8e8d8c8a895656087f56544f4e4b4a494847464544433f3e3d3c3b3a34333231302e2d2c2b1b181713128a89840814087f,0xc49367f0c4a377f0c48357f0c4b387f0a56547f0c4e397fc612087f0918177f1b17140a7f070c4f2a7f8a8913087f1b1314047f0f070c4f467f8f874f087f0a0914127f] 16 84 900 (.X [] 1 6 2097152 (.X [0x4241403f3e3d3c3b3a3834333231302f2e2d2c2b1915140e0d0c0b0a09080504038257543834333231302f2e2d2c2b281e1c1b191514120a0908810207027f,0x948e8d8c8a898885840303027fd7d5c6c5c4c3c2c1c0bfbebdbcbbbab4b3b2b1b0afaeadacaba89e928e8d8c8b8a8154027fb8c5c2d40256555447464544438207027f,0xb4b3b2b1b0ab2a128e8d8c8b8a0a8909880807017f87015655464443392f2b2a1e120e0d0c0b0a090807813933323130013454017fd7d6d5bbbaab9e9c9b999503027f,0x8934017fd68a54077f0a0905047f454181414502017fbebdbc0c017f348a893e077fc444c343b93907017fbab0bbbcbdbe07027fd79e9c99958504037f44433f3937363542077fd6d5c646bebdbcbbba07017f,0x73b317fbe0e017f073c327f8e8d8c8a8912087f9208077fc507017f3454347fbebd0d017f33893d077fbcbb0b017f8a34017f] 0 83 8 (.S [0x30ab2b552b7fab552a7f55aa2a302a7f2b2ab02a3031307f302a32317f31302a33327f3231302a34337f333231302a54347fb434b333b232b131b030aa2a54017f]) (.X [0x914097fd79e9c9996958a8914137fd7d6d59c9b999695948e8d8c8a89888413127f565519161514130492d71212017fd634333231302b54077f57d5552f9e1e128e8d8c8b8a8754017f,0x8a8934077fd7bc9e56547fd715147f5555167fd55516157f9516147f] 8 9 16384 (.X [0x47c646c545c444c343bf3fbb3b9c9b9997948783829356087f573b1c1b19178856454443171307830302010809087f45444389564544171413080704030201090a097f,0x191509047fd7579e1e9c1c99198409037f571e9c1c9919098414037f9e9b19978413037f1e1c1b19171413090883571e1c1b191714130356037fc5c4c31c1b1917141308037fd7c756087f,0x57571f7fd7571f1e7f571f9e1e1e1c7f1d1c9b1b1b177fd79e1c197f9e19157f9e15047f841e097f841e137fd79c19157f1b979b1717137f464756027f44434508077fc5c4c308037fd7579c9915047f1c191514047f571c19151e1c09047f,0x4556457f464445017f8145087f0756467f3c3b3231d757571d7fd71d1c7f9c1d1b7f] 1 85 512 (.S [0x3b57317f5731bb3b3f3b7fbb3bb13157327f573b3c327f3bbf3f433f7f5732bc3c403c7f40433c7f403f3cc33f4344437f433f45447f44433f56457fc545c444c34356027f]) (.S [0x3157327f573b3c327f5732bc3c403c7fd4543c43407f54403f3c3b07c34346437f8744017fd454810144417f54413f3b070146447f544443410701c6433f3b4647467f46433f3b56477fc747c646bfbb56027f,0x4554427fd445077f544207c5d45487074545447fd4c5870744437fd454c545c48707433f7f5445444307bfc5c444c3433f3f3b7f4544433fbb3b3b317f31573b7fbb3bb157327f])) (.S [0x8730302b7f54453e3d3c3b3a39383736353433323130252403ab0d0c0b2b0e552b7f5453523e3d3a343332312f2e2d2b0e0d0c0b01d555550a7fd5bebdbcbbbab4ab0a097f,0x8c878133327fd4d2d1c5bebdbbbab4b3acaba48c878132317fd4c5bebdbcbab4b3b2ab878131307f543e3d3c3b3835343332312c252401b0c5b9b8b5ac9a8e8d8c8b302b7f,0x3bba3ab8b2b1b0afaeadacab0a0754347f552825240e0d0c0a01b4d454bdbcbbbaaeadacaba8a5a48e8d8c87813434337fd4d3d2c5bebcbbbab4adacaba5a48d33327f,0x8c8b8738377fd6b8ab8d8c8b8737367fd6b8b7ab8c8b8736357f3837360b07b5ab3535307f553d3c3b3a333231302e2d2c2b280e0a543e7fafa8a58a3e347fd545be3ebd3dbc3cbb54347f,0xa3d3c7f51b1b0adacaba8a53d327f55533c3b3a3231302d2c2b28250e0d0a3e3d7f535245b2b0aeadacaba83e337fab3b307fae54337fb13e337fac3c317f2524312b7f332f34017fa5a43a317fd6ab8e8d38377f,0x25241a0e0d0c0b0a07033a2b7f5553525150302d2b25241a0e0d0c0b0aba56450a07033a3b3a7f5650453a302b0e0c0b0a033b3c3b7f513b3a31302c2b25240e0d0c3d3c7f,0xc5bebdb9b8b4b3b2b1afaead8e0e8d0d8c0c8b0b8a0a87078303552b7fb0adaba5a43c2c7fac3c3b7fac3b2b7f8e8d8c8b301a7f9a302b7fbb503a7fd4bebd553a7f56d55554453e3d3c3bad3a2b7f,0x3e3938343231302e2d130c0b07030e0d7f51ae3d2d7f3e3d3c2d7fbd533a7f25243a307f565452453e3938343332312f2e2d130d0c0b07030153550e7fd656550a7f54302b0e7fd6d454d3d2552b7f,0x8e540b7fb40c077fd4c545b939b8380d0b077f870b4539381307038b543830252487070b0c0b7fab3c307f453938560c7f5654453e3d39383431302e2d28130b07030d0c7f56545251450e0d7f,0x8d3e0e7f8e3e2f7f3d3b3a0e7f0c39307f8c390b7f8d3d3a7f8e33017f3930380b7f0b45397fc5450c0b7fab3d307fc50c037fd18d8c3c3a7fad3e327f012f0e7fb40d077f830c0b7f2f540e7f540e013e2f7f53af8e3e2e7f2e540e7f543e3d2e7fa43c347f8c39137f8c130b7f0b54387f,0xd18c3d3a7fbd3a2d7fab3c0d7fd2d13cba8c2d0d7f322d3d0d7f8d3d2e7f0d3e2e7f3e3c322d340d7f34530d7fb453337fd3330e7f0e54337f32283d0e7fbc513d7fd2d13d2b7f3d552b7fb4b30d533d7fbd0d532e7fbd552e7fd5d33d8d2e0e7f3d332e3e0e7f,0xb2453d7fbd45337fbdbcbbb3b2b145347f3d520c7fc53e3d3b312e340c7f34520c7fbdb452337fb352517fb351327f8c280e7f0e32287fd18e320d7f3c510c7fb4b30c523e7fbe522d7f2e510c7f3b500b7fbb503c7fb3b2513d7f52bcae0c512d7fd03c2b7fd23d3a7f,0xd302b7f8d8b2b0e7f0e3b2b7f03bb3b3b307f25a4ab8b24240c7fa525248d8b300c7fb030ab2b8e833b0c7f3b2524310c7f3125243c0c7f8c3c2d7f8c3c287f2d283d0c7f8c3d2e7f0c3e2e7f31450c7fb145307fb003453b7fbb45317fb1453c7fbc45327f,0x2b3b0b7f8b2b257fab8b25247f25300b7f8b3b037f8b2b0d7f]))) (.X [0x88b0b0b077fc6c3c1c012027f2a2b1a1917180b075655432b2a23211a19181714130e0b0a090887d7d5c3c2c1c0aba6a5a4a3a19e9c9a99989712918e8b810707027f,0xb1b0ab998985840e0d7fd7d5c9c8bdb7b6b5b3b2b1b0aeadacabaaa8a69d9a91118e0e8a88840d0c7fd7a3a29c9a998a898d0b23221d1c1a19180f0d0c0a098b0c0b7f,0x8929267f8825227f851d0d7f8a570e7f89201a7f9242077f55550e7f88110d7f830e0d7f820d0b7f282623087f84881d1a7f1e1c19087f88891f1a7f1a1c190c047f2857261a0d097f57231a22190c087f1d1c18190d0b037fd7d555c9c8b6b50e0d7f] 48 50 134217728 (.S [0x55aa2a302a7faa552b7f55ab552b302b7f552b2ab0552a3031307f55302a33317f]) (.X [0x3834332c7f383734ac33317f] 9 21 4 (.X [0xe49367f0e48357f8d2a0a7fc9c80e0a7f49482a15160a7f] 6 17 4 (.X [0xd656d554c343c242c141c0408212077f] 1 17 4194304 (.S [0x1314127f1315147f141316157f15141355167f96959493550a7f161514130ad555551a7fd51a197fd59a19187fd59a9918177f551a1918971717127f1714139297171212027f]) (.X [0x812a027f812a127f3837363542017f8142027f57565446434241403d3c3837363534333231302e2d2c2b2a1a1918178112027f] 1 83 16777216 (.S [0x55550a7f8a5555167f1a19181754077f8754127fd55516157f9516147f969514137f96959413127f55d407017f551a1918171615141392071212017f551a191817120781120154017f9a1a991998189717928154027f,0x717017f811201921217127f1207971207011718177f1712070119187f18171207011a197f191817120701551a19181701d5551a7f]) (.X [0x812a027fd7c2c1c0bcb656027f37363554017f013854387fb1ac54347f4254427fd756c6c3c2b838b737b636b535b434b333b232b131b030ae2ead2dac2cab2baa2a928d0d8154027f] 52 53 134217728 (.S [0xe2b302b7f55482b2a0eb05748363035307fd73b357f91311d7f9d2c1dac2c312c7fd75755483837362c2b2a1d110e3135317f57543b3231302c2b1d110eb555434032302b2a0e3536357f,0x474643403d3c3b110eb1d7d6c8c3c0bdbcb6b231d531307fd7d6d5c8c0bd3dbc3cb6b232b1302a7f57403d3c36323130aa2a552a7fb1b0aa552b7f57553b35310eab553b302b7f,0x3837c3bbb543433f7f43424140bfd6c33f3f3b7f8e572b7f578e312b7f2b3b317fab3b357f5648474643403f35bbd6b53b3b317f3c3c317fabc83b317fd6d4c7c6c3bcbbb8b7b6b257317f57315648b131117f,0xd656c7c64e4b7f564e4d4c4746cbc7c64b4b427f4bc24242417fd6c2bc41407fd6c2c1bb403f7fcbbf56427fb1403b7fc0bc46437fc0bc47447fc25656457fd645447fd6c7c5c044437f444356544e47464544c3433c7f,0x46c356564e7fd64e4d7fd6ce4d4c7f564e4dcc4c4c487f4cc848483b7fb246377fb23238377fd657117fd7110e7f0e55117f8e55317f5746433736353254387fb8b7b654347fd434337fd4b433327fd4c6b8b7b4b332317fbc56417fcdcc564b7f,0x3143407f57403c3b383736323146437fb1463d7f31bd3d413d7f3d44417f413d46447f444341403d3c38373632c65743403c3b36314647467f574643403c3b363156477f5747463b31d6c747c6564e7f,0xb638377f383757367fb8b7b657437fd7433b7fd7bb43357fb543407fb540317fb8b7b657357fc3b8b7b6b557327f57433c327fb13c573231bc3c403c7fb5403b7f3c3b43407f]) (.S [0x3034027f333231302e2d2c2b2a020154347fb4b3b2b1b0aeadacab8d0d8154387f302b2a0db8d454b3b2aead8d820281013838377fd4b8b2ad828137367fd4b838b737b3828136357f,0x32310d012b302b7f552e2c2b2a0db0553d2e2c2a02013031307f553d302e2b2a020132317f57553db631302e2c2b2a0d33327f33020134327f0237337f3634333231302a38027f33323134027f,0x2e2c2b120d0154017f5401342e7faa552b7fd4b4928d812e2d7fd4b4ae928d812d2c7fd7bdaead928d812c2b7facaa322b7f543d343201312b7f5755543d3432312e2d2c120d01ab55543d34302b7f,0xd757b0ab3d2c7fd7b0acab3d327f302c2b2a32017fd7acab8d3d2e7fbd8d8132027f0236327f363233027f8233017fbd3332302c2b2a8d2e017f332e2c2b2a34017f343332302a02017f2e2c2b12017f2a02813354017f,0x30aab0302a2a0d7f0d552a7f8d2a017f01302a7f55302a2b0d7f302a8d2b017f302b2a2c017f303d0d7fb08d3d327f3d57327fb03d2b7fb2572c7f])))) (.S [0x1ad555550a7f8a5555167fd516157fd51a197fd59a1a19187f9819177fd59615147fd5969514137f1918971717127fd596959413127f55171615141392d51212077f])) (.X [0x97938a878326237f5729282625241e1da394932323167fd78a1d9f1d1a7fd7a6a59f9e9d9c9b1a167f231a1657552625231f1e1d1c1b1a190e96d7a6a5a38e8985848316160a7f,0x8355097f8a8955167fd787110e7f9b9897550a7f57261d1c1b118a89858483550e7f8e55167f9c9b571d7f55a98a2929287fa98a28267f95949357267f95949326167fa02017131f1d7fa5a4a2a157237fd757a9a89e26237f,0x848356087f978c0857282625242322211f1e1d1c1b191817110f0c0b885756281f1e17130b07030809087f5629181716138c0c0b8808870704030a097f57290a858455097f,0x5711108f0f0f0b7f8f0b087f89200a7f0955207f878314087f55a08a20201f7f1e1c1f1a0a7f83841985160a7fd79b8f8a0c087f1e1c1b1918050403550a7fd7a6a5a4a3a2a19e9d9c9b99989794939156087f,0x828267f8828097f0929287f081f1d7f881f097f09201f7f8a18097f89180c7f8a1b0c7f0356037fd6888757117fd75711107f0a55177f0456047f8a17087fd791100f7fd70f0c7f] 2 3 1024 (.S [0x941c1b7f251d1b5726251d1c9b1b1b187fd7a6a5a49d9b9518147fd757a6a5a4a3a2a19d1d9c1c9b99199814047f1d1c1b19181484572625242322211d1c1b1918140456047fd604037f,0x982422211814a4222425247f241826257f21991915941457267fa1999594571d7f9995571c7fa1941d1b7f2524221c98181657267fa626a424a3a29896a5571d7fd757a5a29995a41d1c7fd7a6a49d1c1b7f,0x9423197f142357197f9957187fa3999857147f572326147f9426227fa62622157fa69522147f959422187f1825227f9426217f959426167f57232221147f572624147f9594261c7f572224187f14a1572694142124217f]) (.S [0x571e1d1c19181714138408037f1e1d1c191817141308835726252423211e1d1c19181714130356037f1d1516057f851d0a7f8416097fd7a6968a05047fd756a6968a0a890908850504037f,0x9e9d9c9713037fa4a1941d1b7f95261c7f981d1c7fd7a69d9a9897938e8a1c1b7f5726251e1d1c1a0e0a9b9e97931b1b187fd7a6a5a424219e9d9c9b1b179518147f1e1d1c19949318037f8414087f,0x9e95571c7f0e0a059dd757a5951d1d1c7f5726251e1b147fd7d5a6a5a39a99958a8918177f55252423211a191815140a090897d7a6a5a49e9d9c951717137fd757a6a5a4a3a113037f,0x1817141308a4231713072425247f24232118171413080726257f2524211e1c1817969515141308078557267f9a251d7f9a968e8a85261d7fa626a525a424a198979695949385571d7f,0x2325197f8723137f8a1c0e7f8825217f0e1d1c7f1e26237f9e261c7f1724237f9a9997958725187f252324187f230721137f2493870721177f240721187f252423870721147f181714130807a12517941413080721242321a424217f,0x9525147f9425247fa5941e177f97871e1c7f9e871c197fa5948717087f8817097f0918177f89180a7f9e1e9c1887190a7f1e1c19181a0a7f8a190e7f0e1a197f0e0a261a7f9a26257f1a550a7fd5a51a197fd59a948a19187f99979423187f8a1e1c7f9823197f,0x1723077f87231e7f1e1725237f231e17077f1e1725077fa3871e147f9725217fa323a11e8725147f9425157f1557257fd715057f571516057f8516047f8725177f879723147f9423197f8416147f9e998414037f]))))) (.S [0x333231302f2e2d2c2b240f0d0c0b09080704030201550e7fd6563332a6a525a42490108f0f8e8d0d8c0c8b0b8a890988088707868505840483038202810155117f,0x78b070b0c0b7fd656543e3d3c34333231302f2c2b28270b070602010d0c7f565451463e3d34333231302f2e2d2c2b240f0c0b080706040302010e0d7f5654533e34550e7f,0x34333231302f2e2d2c2b0e0d0c0a080605040382545334333231302f2e2d2c2b2827260e0d0c0a080207027f56543433323130282726020187530e0d0c070b077f,0x8c8a88878154027fd5c6bcbbbab1b0ab0606057fd5c6bcbbbab1b0ab8605047fd5bcbbbab1b0acab8d86850404037fd5bbbab1b0acab8d868503027f830254533e3d3c3b3a8204027f,0xc11107f3454347f0a550a7fd6860f0d7fd68a8854077fd6d48a0a880807017f8d26117f56552f0e0d0c0a08078134333231300154017fd5d3bebdbcbbbab4b3b2b1b0afaeadacaba8a7a68e8d54027f,0x8a09087f553c3a3231302d2c2b2827260e0d0a09068856463e3d3c3a34333231302827260e0d0604080c087f564611100806040f0c7f56460c0806048f0f100f7f3d33320f11107f,0xb1b0ab0ad50a097f553d3a3331302b0e097fd4bebdbcb4b3b2aeada8a7a6868456087fd2d146ac8e560c7fd655c63c3231302d2c2b282726840d087fd5bebdbab4b3b1b0ab8e09087f,0x34333231302625240604ab062b552b7fd4d353be3ebd3dba3ab434b333b131b030ab2b550a7f463c3b3a31302b8631302b26060a067f3a313026068ad3bebdbab4b30a097f,0xb3aeaca48c8132317f343332262524312b7fd4bebdbcbab4b3b2aeaba88131307f3b30543e3d3c3b343332312e2826252401b0c6ae888684302b54463e3d3c3b3aab302b7f,0xc54347f54312f34017f552827240e0d0c01b4d6d454bdbcbbbaaeadaca8a7a48e8d8c813434337fd6d4d3bebcb4ada7a4908d8c8133327fbbbaac33317fad3d327fd6d4d1bebdb432317f,0x3a333231302e2d2c2b28543e7fafa83e347f2c32287fa73e347fa43c347fbebdbcbbaeadaca8a7a656547fa73d347fd656d5d3be3ebd3dbc3cbb3bba3ab2b1b0afaeadacab8e0e8d0d8c54347f,0x5351302b2625240e0d0cba06043a3b3a7f5646ba3a302ba6a5a40c06043c3b7f3b3d3c7f3cac3d317f51b1b0acaba8a73d327f55533c3b3a3231302d2c2b28270e3e3d7f553d3c3b543e7f,0xaca6a5a43c317fd353512c108e0e8d0d3d3c7fd4bd553a7fd3d18e8d3c3a7fd40855307fac3b2b7fd3bdb3b10d0c0804552b7fd5553d3b2625240d0c06043a2b7f55a626a525a424043a55ba3a307f,0xad54327f3d540d7f2f540c7f540c013e2f7f5352af3e2e7fae56547f56543e3d2e7fae3d2d7f56543d3c2d7fad3c2c7f8e3e3c7f53ae3e337fbe0c017f8c25107f463b312c8431302c2b0408047fd5558e8d8c2f54017fae54337f563ca8043b2c7f,0x8d3e347f3e34322e540d7f543d530d7fd4bdb4ae53337fbc513d7f322d283d0e7fd13d2b7f532b553d7fbd1055337fd5d33d330e7f0e3e337fbe0d017f3e3d340e7fab3d307f3e3433540e7f54550e7f8d460c7f8c26117fad56547f312630067f86312b7f8684302b7f,0xaf522e7f5652512e7fbcae51327fc631047fa5a455317fd5260d7f842c0d7fd5c684310d7f312c2625243c0d7fd62d0e7fd68c280e7f2d28320e7fd6270d7fd13c278e320d7f32273d0d7f8d3d2e7f0d3e2e7f8d3e347f34530d7f0d3e2e7f2e530d7f8d3c107f903c337f,0x24310c7f8c31047f31460c7fb146307fc63130047fb0463b7fc6303b047f843b2c7f2c56047fc68431067f8631267f3b56047fbb0656267faca6563c7fbc562d7fbc56287fa656277fada8a7563d7fbdac562e7fae563e7fd63e0c7fbc56517fb10c017f3e012f0c7f2f520c7fae56527f,0x2555267fa5550d7fd555260d7f0d31267fd5a68d25247f5526250da4d58d24240c7f312625242b0d7fa626a525a4248d2b0c7f0c3b2b7f3bab2625248d310c7f3b31280c7f282625310c7f])) (.S [0x571f9e1e1e1b7f5757267fd726257fd728277f5728a72727247fd7a625247f57272625a4d757a72424217f572724a12121147fd79d1c1b7f571e1d1c9bd79e1b1b187fd79e9b18147f57211e1b1894d7a11414087f,0x1f57287f9f571e7f281f1ed757571d7fd71d1c7f]))⟩
noncomputable def E4 : Ct := ⟨1, 7, 74, 0x7f7e73726564636261605f5e5d5c5b5a5958575655545352514f4e49464544433f3e39382c2b2a2928272625242221201f1e1d1c1b1a19181716150f0e0d0c0b0a090807060403020100, 0x3ffffec278c3001ff7ffe0ffdf, 0xe7cf61d987f318ffffefd98fb300, (.X [0x147017f2848287f2748277f1848187f2a4a2a7f3949397f0449047f0247027f3647367f0349037f1b4a1b7f3247327f0749077f] 5 6 256 (.S [0x6810147017f8147027f4782470206027f4702018647010607067f]) (.X [0xb7b4b1a9a8a79c9a98979493918e8d8a89838208077fc9c8c545bdbcbbbab3aaa9a8a79f9a99989796949392908f8e0e8d0d8c0c0b8a0a8909880884820707067f,0xbd12097f2748141308047f3d0f0c0a08037f271448131207037fc8c6c4c1bfbebdbcbbbab9a9a8a79385840a097fc8c4c1bfbebdbab8b7a9a8a79894928a84838209087fcac8c1bebd08077f,0x14413f7f1446407f913d0a7f841c137f48480a7f820b067f838428277f848518147f191612037fbfbe130a7fc6c1140a7f481409057f91820a087f0e0d0c07027fc1be12097f] 7 17 4 (.X [0x8c34087f8f8c37087f0a49477f1916151012047f3c3b3a45077f8411087f8745087f8f8e8d8c8a894949087f494544434241403f3e3b3a39373431282719161511898412087f] 5 15 4 (.X [0x8747067fc949473e8783820610067f] 6 10 8388608 (.X [0xca9d9c999086821515117f1e15114a481e1d1c1916150b0191cac9c89e8682811111077f91074a481e1d1c1916151211108749c7471e910e0d0c8603820201070b077f,0x1611077f1d1c1910077f4a42413d49437f4a434241c9cac3c2c1bd884949037f494342413d834a49434241080307037fcac89e9d9c9897908e8d16157f16191548191817160e0d9515117f,0x901e1e117fcac8b0aaa91b1a7fcac8b0aaa99b1a197f4a48302a291d1c1b1a999e1919157f0e0d0c0b067fcac89817167f48141311067f4a3e3dc14a3d4142417f4a413d43427f16151207067f1d1c1911077f,0x4848187fbe4a417f242a297fa94a4a2a7f4a48241b302a7f4a2a241bb0303d307f30bd3d413d7f8b48117fca49087f481e07067fcac818177fcac82121207fcac8a1201f7fcac8a11f1e7f9f1e4a482221201f19100602019e201e7f,0x904a067f864a077f874a497f864a3e7fca49417f9b29247fcaa92924237fcaa9a423227f4a292423a222221e7f87c94a117f493e1e1d1c15111007060201ca4a4a1b7f] 5 10 512 (.S [0x27a927292a297f29274a2a7faa2aa9294a1b7fca1b187f4a1b48187f4a2a29a74a2a2748277f4a2a271b18c848480e7fc8480e0d7fc88e0d0c7fc88e8d0c0b7fc8488e0e8d0d8c0c0b067f]) (.S [0x1911067fca4a9e941493139212911110017fca4a9e141312111006017f8110027f141312100602810147017f8147027f161007027f15100711027f47824a471e1615110206027f471e16151102010b067f,0x18160e0d0cc84848147fca16107fca19067f4a191e067f4a1615077fca8715107fca1615861e107fca901e027f821e117f9e11017fc814137fc89413127fc8949312117f94939211107fca15107fca4a9e1e961695151110027f4a1e11067f,0x8c0e0d7f8e8d0c077f0e0d0c16077f1619077f16071c197f19169c1916071c1d1c7f1c1916074a1d7f9d1d9c1c4a247fca4a9d9c24217f4a241d1ca19d9c2121187fa1180e7f2118160d0c074821c8480e7f])) (.X [0x318f0f0f0b7f0a1848187f4a472f2928271b1a19181716151413121110c848480e7f0a090b017fc848c30e0d7fc88e0e0d0c7fb7b4b18d0c0b7f0f0d0c0a098bb4b11e158f8a8981010b0b077f,0x2748277f2848287f37348f340f7f] 6 16 4 (.X [0x8e43077f0349037fcac7bc3cbb3bba3ab939b838b737b434b333b131af2faa2aa9299f958483828149077f4a48312a291f0e87c949433938373433312f2a2915830711077f,0xc048437fc8430e7f8648077f0449047f8315077f3949397f] 2 72 1024 (.X [0x3431a828a79c1c991996169493920f0c8a8949087fb1828104037f3a37493b7fca4ac847bb3bba3ab333312aa9a8a79f9919969493928f0f8c8a898884048202810149037f,0x1211100f09844a484729281f1c191615141392129111100449047f31301d1c0f0c37347f3431301d1c0fb7373a377f37ba373a3b3a7fb7b4b10f0c7fb7b4b18f0c087fca4ac8483749087f,0x271f812e2d2c2b27120102017f12860606027f2e2d2c2b9047027f2712100682472a291f010203027fcac848c7a8289c1c9996951413838212047f120448281c19161514138404017f,0x1c1413b13e271d1c14130f0c3134317f4a4a1b7fca1b1a7fca9b1a197f4a1c1b1a99ca9c1919167fcac79c999416127fc811047fc9b3ae2ead2dac2cab2ba747017fc70147332e2d2c2b2a8112017f,0x821f017fa847167f8227127f84310f7f82291f7f4749287f93311c7f470249277f1149117fc8a8a7949149127fc912037f8212067f821f047f9048047f2a4a2a7f2aca4a4a1d7f9415127f94311d7fca4ab11d1c7f4a311d9c1c1c197fc9312a29271db1310c7f,0x822a017f82291f7f] 1 15 4194304 (.S [0x1848177fc89817167fc8989716157f48181716951515117f9897969548147fc814137fc89413127fc8949312117f1591c89493921111107f4814131211901010027f]) (.S [0x272a2b2a7f2a2928ab3e2928272b2c2b7f332b2a2928272d2c7f332c2b2a2928272e2d7f332d2c2b2a292827472e7fae2ead2dac2cab2baa2aa929a72747027f472e2d2c2b2a292710027f,0x8429097f3129140913047f0414137f1348147fc98414097f0948147fc989480a7fa72a287fa9a72794938a0a8948287f482a14130a09a80a092829287f483e282714130a09a933292b297fa7332b7f3ea92c2a7f3e2c282b2a7f,0x2ab03034307f303e347fb03e2a7f343e31307fbe3eb0312a7f3e3130aabeb12a2a297fbeb1aa29277fa93e2c7f3e2c33297fa933277f3e33312a29a73331292749277fa9a749487fc8b131a929a749147fc9b131a92914047f])) (.S [0x48302a291b1a991919157f48191817169599901515117fc848c727991995141312828111037f4827191514131211100a09080683483c3b3a2f27191514131211100349037f,0x3bba3ab939b737afa7271b949392908a0a8909880885058404820248187f9848177fc89817167f9018157fc8989716157fb9b708037fcac848b0aaa91b1b1a7fcac8b0aaa91a197f9a194a991b197f,0x868483828114097f49474013121110090806050403020148147fc9c7443c3b3a3927148988868584838281480a7fb0aaa94a1b7f309bca4a1b1b187f4ac949c747c444bc3cbb48187f,0x858413037fc948bbbab9b727141308037f482714090812037f47403f3e3d1006020112117f47403f3e1110068303020113127f47403f12111008060403020114137f8988270a7fc9c08814097f,0x822727037fc7bcb9b7af278248037f482714037fbc0a057f0549140a7fc98514047f8414097fc43c3b3a393837948a49097fc43b3a3937948a49087f848514137fc948bcbbbab9b8b7278409037f4827140913037f,0x4827110210027f47030201904703011011107fa73c097fa7390a7f0839377fa78839097f3a3b44407f883a0a7f3c3a3938373b097f3b3a49447fc489883b0a7fc43c3b3a39490a7f39480a7f473c392f2902a7c7bcb927037f,0x3333307f3d3733b0bd30302a7f3d304a2a7fca2a297f4a2aa92929277fc8c0bfbebda747117fc711067f8647107f2f10c74747017f47810110017fa73c0a7f0310067f2f860211027fc8a791470247363534332f278247027f,0x3b3a3938362fb73737337fc048477f2f48027fc7af8248277f0606037fc7823636357fc7b68235347fc7898840403f7fc7c0883f3e7fc7c0bf3e3d7f47403f3ebd3d3d307fc7b6b58234337f473736353402b3b733307f,0x8837097f0938377f383a097f40383736ba40373609083a3b3a7f3a37493b7fbbba49397faf47327f472fb22f3236327fb22f8247367f40b6c747322f3639367f473632b9c9c73939387fc9c738377fb837494740b739377f,0x2860611067f8611027f110682022f027f2f47027faf47397fc739277f273c397f3c48277f4702482f7fbcaf48377fb748407f4837c0b74040367fc037087f4036083a377fc037097f])) (.S [0x989217167fcaa31b1a7f9a1b197fcac8989716157f1b1a991919157f481918171695ca991515117f4a2524231ba222221e7fcaa59b1f1f1e7f1212077f4a25221f1b9e1e1e117f4a1e191591ca9e121111077f,0xa4a34a267fa64a257f4a26a52525227fca4aa5221f7f4a25229f1f1f127f1f921213127f1214137fa626a525a4a3a29f4a1b7f131248147f94939248187fcaa6a51b187f4a26251b98cac84893921818177fcac817167f,0x2224237f23224a247f]))) (.S [0x9312117fcac89a999493921111107f229e861e1e107f4848187fcac818177fcac89817167fcac89d9c9a98979116157f481a191817160895861515107f4a481e1a19151413121190ca9e111010067f,0xca4aa69d9c24217f8e4a187f4a26241d1ca1ca9d9c2121187fca4a210e0d0c48187fc949c747868202480a7f4a494721180e0d0c0b0a0807060201c84848147fc814137fc8941313127fc89412117f,0x49470602010b0c0b7f1c1a170d087f9695874a187f4a1a1817160c077f4a494718170b87070602010d0c7f4a4947180c0b08070602010e0d7f4a49470d0c0b0807060201480e7f8d4a187fa226247f,0x87170d7fc3c2c149087f8849077f494342413d834342410307037f4a1d1c1a171615131187490d03070b077f8147027fc90303027f49470382470206027fc949471e1502010b49070603028b0b067f,0x229e1e1e117f16114a1e1d1c1a191615911111077f911e067f4a4a2a7faa4a307f4a2ab0303d307f30bd3d413d7f3dc13d4142417f413d43427f42413d49437fc3c2c1bd49037f8615077f9e1e911106017f1106810147017f,0x11071c1d1c7f1c19161511074a1d7f9d1d9c1c994a247fca4a24237fcaa423227f2423a222221e7fa24a267f261d1c1511ca4a4a1b7fca1b1a7fca9b1a197f4a241d1c1b1a991919157fca9d9c9a9915117f888715067f,0x881a157f1517087f1a1716087f9a1a978815077f1a17158816077f8716117f1119167f9119157f1a1713077f1615111c197f881a137f88130807931317137f1308071a177f1716151308071c1a7f1a19171613089c1916151d1c7f,0x81a077f])) (.S [0x4a4a1d7fca4a1d1c7f4a1d9c1c1c197fca24237fcaa423227f4a26252423a2ca4aa6a522221f7f4a2625229f1f1f127fca1b1a7fca9b1a197f4a1c1b1a99ca9c1919167fca9c9916127f4a1f1c191692ca9f1212087f,0x22a5222526257f22254a267f262522ca4a4a1b7f4a4a247f])))⟩
noncomputable def E5 : Ct := ⟨1, 7, 83, 0x7f7e7372686564636261605f5e5d5c5a5958575655545352504f4e4d49484746454341403f3e3b3a3938342e2c2b2a2928272625242221201f1e1d1c1b1a19181716151311100f0e0d0c0b0a08070603020100, 0x13ff7fde3ebcf105ff7ffebfdcf, 0xfffbe7f983fb08fffff3f9aff700, (.X [0x2a512a7f3f503f7f3053307f0452047f4252427f0250027f2c532c7f2f532f7f1551157f0652067f2d532d7f0150017f0352037f2b512b7f] 4 5 256 (.S [0x50810105017f8150027f5082500205027f5002018550010506057f]) (.X [0xcec9c6c5c0bcb9afaaa99c959492888307067fd2d1ce4ecd4d4b49c5c4c3bcb9afaaa5a4a3a1a09c9b9a97959493918d8c0c8b0b8a0a098808870784820606057f,0x831b147f934e077f8449087f8209057f841d147f8345077f83841c157f1a1713037f829149067fc9c613087f938308077f15141306037f5108151407047fd3d107067f] 6 18 4 (.X [0x8943067f8d2a077f0a4c437f0417167f8a4c077f898644077f0d05064d437f8d86854d077f1a121707047f8d8a885252077f524e4d4c49484746c444c3434241403c392f2a1a1712888413077f] 5 8 8388608 (.S [0x170c0b96d3b09d9a1616127f53301d1a171692d3b01212067f4b4a49d2cbcac9c55252037f524b4a494583524b4a490306037f5351301e1d1a1713128652300c0b0a030609067f,0x8853531c7f53532f7faf53397f532fb93945397f39c54549457f97931e1b7f46453ac945494a497f49454b4a7f4a4945524b7fd3d1b01c1b7fd3d1b09e9c97931b1a7f5351301e1d1c1b9a1a16511a1918961a167f,0x9a1a99199717951593138808860653307fb0533a7f5330ba3a463a7f5151197f931d187fd1b019187fd1b0999318177f8617127fd3d1b09d9998928c8b17167f3ac63a4649467f3a301e1d1606d39995531c7f,0xc51197f5151087f511915087f8c51157f510c0895510c1519157f5115081c197f51191508531c7f5113061a177f511713061d1a7f511a17139d1a1713061d1e1d7f1d1a171306531e7fd1519e1e9d1d9c1c53307f,0x8b510c7fd18c0b0a7fd18c8b0a067f510c0b0a17067f8617137f0ad18b8a5151087f8b51197f06931317137f8851197f518b190c7f]) (.X [0x51510c7fd151b9b8acabaa0c0b7f8b810c0a7fd3a98c8b810a097f5244433c2f252423201c1b1918170d0c0b0a89d3d0cbc9bebdbcbbb4b3afa7a5a4a31f9c9b168d81010909067f,0x9c9b4f097f88530f7fd3b9b8aa0f0e7fd3b9b8aa8f0e0d7f5339382f2a291c0f0e8d0d0d097f908f510c7f] 45 47 33554432 (.S [0x2eab2b512b7f2bd1ab51512a7f51aa2a2e2a7f2b2aae2a2e302e7f]) (.X [0xae33307f] 0 56 1024 (.S [0xf510c7fb9908f0f8c0c512a7fd15139ab100f0c382a7f39382c2b100f0caa100f0c2a512a7f2ad1ac51512b7f510cab392b382b7f512b2a100f0cb8512a103839387fd1b838abaa908c39017f,0x39ac2c512c7fac51397fd1392a7fd1ac2caa390c7f392a380c7f8c380f7fd1388c390f7f3938100f7facaa392b7f8c2c2b7fac0c512b7f5139382b7f8f100c7f2c2c2b7fb9ac2b2a7f392c10510c7f]) (.X [0x9f8339017f] 40 81 1024 (.S [0xc0bf3fbe3ebd3dbc3cba3ab939b7b6b5b434b333b131b030af2fa525a323a0209d1d9c1c9a1a971793138d0d8a0a890987078606840483820281015252297f,0x3d3a302f23201d1c9a1a1713060452047f53432f1c1a04020152037f064252427fd353439c1c9a1a9717930d0a52077f44433c392f25232004d2d353d050c444c343c2c152297f,0xd3c0bdbab09d96831a1a177fd3c0bdbab0afa39d9c9a8317137fd3c0bdbab0afa39d9c1c9a978313047fd3cf4fc4c3b9afa3a09c8d06047f4f1d1c1a17130d0684534f4052047f,0x8650017f504241403f3e3d3c3736353433818909060102017f8944067f4443414036358542067f430203017fd3531e1d7f531e9d521d1d1a7fd3c0bdbab01b1a7f9b1a53403d3a301d1c1b9a1c1a7f,0xbdbcaf9c0505027fbfbebdbc06027f1c0906058253432f1c0203027fd3c30d0a7fd3c38d0a077fd29796831c1a7f53531e7f5052437f3f503f7fd2c3c2c1c0bfbebdbcb737b636b535b434b3338950017f,0x60502c3534842403f3d3c3a3935302f2524094344437f534341403e3d3c3a393635302f2552447fcfcbc83f3e3d3c3934332f52067f4342414085d3c3c2c1c0bfbe05027f,0x2423bb533b3e3b7f534f44423b3a31302f2524231f1609413e7f5350443e3d3c3b3a393331302f25242305024350484241403f3e3d3b3a3736353433313009c343417f,0xb342417f534f423a393635302f2524231f1c1b171609403d7f53503d3c3a39302f2524231c1b0502c04043407fb13f3e7f53433e3b317fd3b0afa5a4a3413b7fc0bd44417f5331302f25bb3b257f,0x3f3e3d3c39373635343331302f2524231f02d33053531c7fd3cfb01c1b7fb03f3d7f53403d3c392524231c1b173a307f53503433302f2524231c1b17ba5334331c1b173a3d3a7f,0x860685058202531c7fd2d050cf4fcb4bc848c343c242c141c0bf3fbe3ebdbcbab939b737b636b5b434b33331af2fa5a4a3239c1c971753525043424140d353307f,0x41403d3c3635b9cfcb968639392f7f52504f4b48434241403f3e3d3c39373634331f0d090605532f7fc0bd2f533a7fb6b539307fd2d0c8bfb7b431307fd2cf4f97968d0d8909531c7f,0xcbc4c242bfbeb93635b4a39f96898685823d3c7f504f4b4241403f3e3d363534331f160502bcd3cfcbc4c3c2c141c040b6b5afa39f96863c394b444342b93c397f,0x925247f50423f3424231f160953257fbe52447fd344b5230643407fc0433c7fd3afa4a340397f503433af3e3a7fd2d0cfcbc4c2bfbab4afa5a4a39f968986853e3d7fd340afa5a4a33d397fd0cf3d3c7f,0x161209069f532f061f231f7f532f17097f1720097f171609a0160986062023207f532f9623177f42201f17160906a3504241403f3e34331f16092324237f5042413f3e3433231f1625247f,0x524f4b43373606c8d2cfc3b1af48483f7f4f4b48bfd2d0afa386853f3f3e7f4f3e373534332f16097f82533d7f532f1f067f3e34332f23167f9623207f8648127f480692121f127f4f3e091f4f9f1f167f,0x863f057f53cfcbb7b452427f4f3723423f7f3faf2f42057f503f340502c2d3d2d0afa386068505824242417fd3d2d0c4c2afa386858241407fd3d0c2c1b6afa38582403c7f053f2f7fbe4b3f7f4f4b483f7f,0x3331af2f43367f524344367fb644417f3e4f097f8253427fb4b18943377fb648377f48b6b53f377f37503f7f43b644377f5343312f0937347f535048444334312f0952377fd350427fbe4f4b7f4b524f7fbe4f3f7f433e363534332f42067f,0x53483c3a352f090634337fb148347f533e3c3a363533312f090650347f8950237f482f063f347fb6b5b434b333b1afa386503f7f3e52097f53503f3433090643357fb352367fd35350483fb534b343367f,0xc3862f097fc3b52f8653097fd309027f2f36067f2f40367f2f43407fafd343397f36482f7f8636337fb6af0648337fc833317f3336317f898653337fd34809332f7f33063e2f7faf3e337f332f3e097f8935337f090652337fb30906523e7fd23e347fc836347f333a2f7f,0x86430d7f430d53067f8653357f8635337fb58d0d53437f333c357f3533433c7fd3bc8d0d432f7f53c32f067f]) (.X [] 5 17 4 (.X [0xa7a5a4a3a1a09689858483828152067f53513b3a3931302f27252423212086d252504bc94948c242c141c0403f3e3d3c3b3a393736353331302f1611830612067f,0x9149067f4342413e52097fd1c1c083c216067f434140374252057fd3d0c9c444c343c242c141c040bf3fbe3ebd3dbc3cbb3bba3ab939b737b636b535b333b131b030af2fa952067f,0x452047f4252427f0352037f05094b497f89854b067fa3a049067f] 3 81 262144 (.X [0xa4a3a1a09d1d9a979614838213047f51491d1c1a171614130807068453514942403f3e3d3b3a302f2524a32321a0201d1c9a1a179616149313921287060452047f,0x3025241a403d3a39302f25241d1c1b189ac0bdbab09d989692918583821a1a177fc0bdbab0a8a5a4a39d9a949185838217137fc4c3c2c0bfbebdbbbab9b0afa513047f,0x8214047f39302f1a137fc986838220047fd34443392f9c52077fc0bdbab0969491831c1b7fd353d1c4c3b9af9c9707047fcecdc94241403c948852077fc0bdbab9b0afa59c9691831b1a7f3d3a1a177f,0x943a1d7f3d3a301e197fd353bdbab01e1d7f533d3a301e9d1d1d1a7f9953531c7f98949c531b7f939b531a7f531a539ad31a177fd317137fd313047f2f2523037f231617147fa08314137f838623047f30251b187f392f301b147fc4c314047f,0x983d1d7f8324047fc408047f4952237f4e524e7f3053307f2f532f7f525044434241403f3e3d3c3b3a39373635343331302f2e2927252423201f030201d353531e7fd117077f983a1d7f] 2 81 1024 (.S [0x171614131211090605825350433b3a31302f27252423201f1c1a171609010203027f5350c444c343bc3c3b3ab9393130af2f272524231c1a94930582020152037f,0x414037201f1413120385d3d0c2c1c0bfbebdbcbbbab1b0afa5a4a3a09f9a830505027f53503f3e3d3c37353433282524231f1211811211050102491c1a8202017f,0x33a8929150017f343331302f8650057fd005017f53494341403e3d3c3b39363533302f292752447fbfbebdbc06027f4443423f3e3d3b3937363533302f299252137f9f055243428505037f,0x3d3c3a3932302f24231c0502c0444043407f494241403e3d3b3531302709060502c3534942403d3c3935302f2927144344437f1252127fbfbebdbcb737b535b434b350017f,0x27252423201f1c19181716141211ba49453f3e3736353433291c19181716141211053a3d3a7f534442413a39373635302f292423201f1c191817164053c0403d7f,0x1353307f5250444342413f3e3b373634333123201f1612110502b0d3534945403d3c3927252423201f1c1918171614121102303a533736353433302f29ba3a307f,0x3433291f060502532f7f4224231f1a1918171612110905020153257fd0c9c5c4c3c2c1c0bfbebdbcbbb939b7b6b5b4b3af2fa5a4a3a09c1c991998189717941453307f,0xa3a09493113d397f423b231f1a1716121105020125247f52494544434241403d3c32141211b9c9c5b296949392918639392f7f5049454443413f3e3d3b3a39373635532f7f,0x1109053b3e3b7f44423b312f27201f1609413e7f443e3c3b312f27050243417f9896929185241a7fbfbe82533d7f9a96949189098202531c7f3f3e3d307f494330277fc0bd533a7fd34241b2afa43d397f,0x43423521201f171614131206a3423d3b353027211f1612110502012324237fb13f3e7fb03e3b7f3e1f3b317f5350343331302f272423201f161211bb44423f34331613123e3b7f,0x37363534332905023a2f7f31302f2320821f057f3f3e3d3c390905029220121f127f8223017f893b167f3f3e3d3c39280902161f167f3f3c281612110906059f392f281f235249a3231f7f,0x4949457f49c54545397fbcaf43397f923f067fd08212057fbb34317fc9c3c0bc1653397f353350027f968953197f530925197f998925187f9825247f9321177f219824177f28249623177f02231a7f022123177fd0bfb7b48531307f493f3e3d3a2f7f,0x9692918685823d3c7f50494241403f3e3d34331612110502bcd2c4c2c141c040a3a0969291863c3c397f821a177f9250067f86501f7fd0161f027f821f017f433f23201211090502c9bc49457f,0xbbb3b0443e7f3b2f969493913f027fd2d0bbafa8a09694939212918685823f3f3e7fd2d0c4c2bfb4afa8a096949392918685823e3d7fd2d0c4c3c242bfbeb4b3a8a323a03d3c7f,0x49bf3720961614053f423f7f3f33302927232014130906050252427fc252417fbb3742057f423b41057f3d3f117fd3b5a943407fd2c4c29692858241407fd3d249c4c3c2c1b2969212850582403c7f,0x534337f533e3dbb3b3533b13130af2f50347f2f1612053f347fd3bbb737b535b434b333b1b0afa828921291503f7fb544437f3d8943067f433d9342067f913e057fc93e373433312f949392863f057f,0x282716141306052023207f31af37057f373f057f422f3f127fa79616928242417f1342377fb644417f11502f7fa3493c7f12502f7f3150377f333d2f7f923e347fa73e307f5044423e3736961312110233307f3d35b0302f161234337f,0x9329217f9333057f8533317fafa035327f3240357f4035203d327fb2113d2f7faf16027fbfbd8220067f3b2f23167f9628177f9728207f929623207f493b302f21920520137f4917161413120605a05349433d3b3532302f23207f,0x2f44137f3f3e3b30272316090242127f44433b969242137f111f117f3b34302f1f50117fbe11027f0212117f43352f29147f3b28910250127f503633302f37127f363533302f9237137faf29127f42373635949229137f,0x2f34117f3f3328137f9328127f9228167f533b342f3e117f302736127f352f9236137f82531a7f3b913e127f0220137f02231a7f0216097fbfaf288220167f92918223167f2f282320141396bfbbb3af91821616127f3b3635333044137f,0x123e277f3e96893b127f3b302723127f53c92f30117fb0a312117f1291d3b0a3961111027f3b30231f117f911f027fd353c3bfb535302f27231f20027f53b330272092913b027f49bf3bb330af1113027f533034117f,0x162f137f1613332f7fa02094931343357fc333a0941493352f7f4335492f7fc353097fc3bf2f8953497f35492f7fd3c3bfb5af49027f8249307f332f3b167fbb962f117f11532f7f89433b7fc98953277fd3498927027fc9898227127fc92730127f,0x94533f7f533f20147f532043147fc3bfa014137f1316147f]) (.S [0xbab32f2f2e7f535048463d3a2fae2e2e2a7f2eaa2a512a7f2ad15151197fd119187fd19918177fd1999817167f414042067f8642077fc2c1c007037f51191817961616127f9612037f161208078344161208070352037f,0xcdc4c3c2c1c0873c3c397f52504d48464544434241403f3d3c33b9d0cdc8c6c5b38739392f7f3a3a2f7fb9532f7f52504d484645444342403d3a3907afd3d0c8c6c2c0bd2f2e7f,0x7064242417fd2d0c4c2bab9878641407fd0bfba3e3d7fb9463c7f4746c54545397f525048444342413f0603c0b940403c7fd2d0c8c4c3bfbeb9b33d3c7f5048464241403f3e3d33bcd23c397f,0x888641077f4144077f4152447f52ba44417f53d0503b3a39313f423f7fd33faf3d397f0641407fd2bc4d427fd353cd4443403c42077fc4c3bcbab9af52427f5350483f3c3b3a39312fc2d2d0bbbab98742417f,0x3f3f3e7f3c4d487faf463d7fbe503f7fc650487fd048427fd088874848477fd0c848338747467fc647457f434d487fc34d447f534d43403d3c3a392f080352447fd3c44e437f8844417fc840067f0641407fbc4d437fd3cecdc843077f5343403c41077f,0xc3534e7fd340087fc008037f53400344087fd353c3084e447fc44e437f4443524e7f5208ce884e4e4d7fce884d4b7fcecd884b487f4e4d4b43400807c8d3c0bdbcbab948483f7fd3bbbab333b1503f7f48bfd0bbba3f3e7f,0x533a307f53503b3331302fba50333a3f3a7f463f483a7f53ba483d7fd34648397fd3bdbab948407fb9483c7fc83c077fc83c40077f533a392f403d7f53483d3c3a392f0743407f48403d3ac3403d3c3a392f4344437f,0xaf50467faf463d7fc63d337f463d39337fc63350397f392f53507f333a397fd0b9533a7f53333d3a7fd350317f463db93a2f7fb1533b7f5331bb3b503b7fbbb3b1503a7fd33a307f])) (.S [0x39bc3c403c7f3d3c3ac03c4041407f403c42417f41403c52427f53531c7fd31c1b7fd39c1b1a7f531c1b9a1a1a167f1a969a1616127f9a1a9612037f1a1612831a16120352037fc2c1c0409a96169212830352047f,0x3aad3a2d532d7fad53307fb0533a7f53302dba532d3a3d3a7f3a403d7f2d532d7f3d3a302dd353532f7faf53397f532fb953393c53bc3c397f])) (.X [0x209f1f1f127f532217137fd3d119187fd3d19e999318177fd3d1a7a29e9d999817167f20165122201a19181796d3a79e9d9a1616127f27125327201f1e1d1a1692d3a7a09f1514131212067f,0x262524a323231f7f861551157f1514130806d15151197f931d1a7f9553531c7fd31c1b7fd39c1b1a7f53271e1d1c1b9a1a1a167f1313067fd3d12222217fd3d1a221207fd3d1a6a2a1201f5351262322219f201f7f,0x9353127f9327227f8620127f931e187f9351087f27261e1d12d35353257fd3d125247fd3d124237fa4235351a325237f] 5 18 8 (.S [0x1a9d1a1d1e1d7f1d1a531e7f9e1e9d1d9a1a53277fd327267f5327a62626237fa623207f2623a02020137fd3a79e9d1a177fd3a79e9d9a17137f5327201e1d1a1793a7a0201313067f]) (.S [0x15a2152225227f221553257fa525a222531e7fd31e1c7fd39e1c197fd39e9c19157f5325221e1c19955325221551157f9551147fd19514137fd19515941413067f]))))))) (.S [0x53531e7fd3a524237f53531c7fd31c1b7fd39c1b1a7f5327262524a3d353a7a62323207fd3531e1d7f531e9d1d1d1a7f531d1c1b9ad39d1a1a177fd39d9a17137f53272623a02020137f53201d1a1793d3a01313077f,0x23a6232627267f262353277fa7a653257fa5532726252423d353247f])))⟩
noncomputable def E6 : Ct := ⟨19, 19, 50, 0x97966f6e6d6c6b6a69686765646362615b5a5958574c4b4a494837363534333231302f2d2c2b2a29232221201f1413121110, 0xffbe0f801f0000ffbe0f801f0000, 0x3fe07fff0000003fe07fff, (.X [0x1832187f2f312f7f3031307f1a321a7f1732177f] 42 45 33554432 (.X [0x160d181b1a1c2715083226217f221f21122f1719160d1820141b1a1c15322b267f22231f9f21a112252f171916182026a61e24a4141b1a9a1c9c27152d3211a92e2b7f,0x27201e7f2c25237f1d1c187f9a221c7fa42d2b7f2c2718177f2f2d2e297f9d32321c7f2f2c211c7f979bb222217f98b29ba027267f9f9aa1a42f2b7f98b2999b9ea0a5a1a42c2b7f221217160d1827150832211c7f12171926217f,0x99221b7f971d187f] 11 16 64 (.X [0x852f027f3131027faeaf09077faeaf04027faf810a077faf860f0c7faeaf810e0c7f2f242d312e2907027f2f0224012d312e290c077f07872f028224012d06312e29110c7f] 41 44 33554432 (.X [0x2f020b161d0d040e0913011508103111971f241a291732177f1f1217160d0f2404140e091a3015083129b232321b7f9b32207f1b3225207f201b322a257f25a520a01b9b32b22d2a7f,0x140930083129130e7f030d040e093008312916137fafb183888d9290931603122f020d04140e0913300810312e11961f212f02141a10312e112916172203129717167f,0xb1880f0e7fb1830a097f17140d0b7f01311f032b122f0b0d241a013015081006322e29b1853131047fb1888d14137f170f241430310a2909047f03170f2404143031290e097f03172404130e7f,0x942f117f1703017f1a321a7f2f911116117f0531017f3031307f2f312f7f] 35 40 8388608 (.S [0x959006017f0b15100631017f8b81908631037f3108037f03310d087f030831120d7f030d083115127f03120b0d0108100631951517157f159532177f321a177f179a17321a1f1a7f171a32241f7f1f9f171a9a3229247f,0xb901015107f95100b7f95900b067f860b017f]) (.S [0xb28a2f2f2e7f9f92af97828b0b96848e899a8101b095b2b12e297f292d027f9f92af8da49a95b12b297f2b212f020b26012d2ea992af828b8da684948e8981b0adb1ae2929247f,0xb8d0d0195158808101d221d7f22271d7f2e292f017f221d2c277f221d272f2c7f2203121702050b161d0d0f04140e09270115082c06310aaf9fa1978285968fa684948e899a2f2e7f,0xe09037f97968f948e8901b22e8a31047f050d0e091a080a31037f32302f7f1f1a322e29b01604322e3031307f9f83ab9705858d8f84948e899a30b09588b2ae8a312f7f31022f297f9212221d7f,0x8b9da69c8190ae1515127f149016127fa29faba197969da69a9c95b212120d7fa2229fa1921297969d1da6949a9c9515b20d0d087f8d08037f121604153231302e7f17160f140e087f8e08037f,0x26a624a4948e891a9a1c9c81b12e29a932177fa29faba192af8b9d8da6a49a9c8190b232b1aea917157f9fa19ab2aea916157f1f21171626241a1c322995a2aba1af15127f,0x1604312e7f929794261f7faba194241f7fabaf968fa626a4948e81b088b1a91f1a7f22a21f2b21a12f160f2624140e0901303129321a7f1d321c7f22a21f9f2baba1922f1d9d8d8f32177f,0xb10f0d7f0f140d7faf8b8d9014127f1417127f9296211a7f92881a157fae0b017f969401291f7f171416107f2924217f140d0b7f9a0808037f1632217f221a177f928db132157f2931027f123130297f0d14312b7f97942b247f0b01109d971d1d1c7fab17312e7f,0x9426177f26942b177f9296942f177f2b922f96942e29177f2f042e2931177f171a32317fb29a3231307f0831301f7fa916027f881f157f2e32167f2f0131057faf81b105037f05810a037f83af8186b10a087f860a0f087faf8b88860f0d7f,0x12f0d7f8d2f0f7f8f8e2f087f882f0a7f898a2f037f832f057faf05017f1f0e2931017faf0508310a017faf810a067faf0a0f067faf860f0b7faf81ae170b7faf1781ae120b7f12af0f140b7f8b14107f8b148117107f0b01101d177f17221d7f229226177f,0x1f1a012f0e7f8e892f167f96892f0e7f9f9a2e2f177faf0e017f810e047f04ae17017f1f1712017f1fa132ae16127f2126127f1f121729017f16012f297f171614921f21979626012ea9122f127f2b92262f147f810e0d7f2b942f0d7f,0x881a097f09311a7f881a0f7f0f09880808017f011f087f81881f0e7f1f9f9a310e7f1f1a310f0e7f1f0e1a31b1320f7f8f8e320d7f32140d7f0f140e8d0d2b0d7f8d2b147f942b267f1429267fa926217fa921167f212e167fae16047fb2a914127f2e17047f092f1a7f])) (.S [0x84322f7f969804848e8993b2312f7fb12f2d7fad31307f98b22f2d7f1618982d32302f7f2f182d32b0163031307f16040e09133032b131312f7f1618040e091331af982f2f2d7f2f303231adb0b12d2d2a7f,0x1698181632187f1618b296983232177f3297b21717167f1718329698b21616137f9698b2130e7f969893b20e097f96988e93b209047f16180e09133231047f])) (.S [0x8c8e8917137f23252f192a1e281a2d322e9487af828c8e9a90b2ae1414137f8797829998948c9ab2ae8a13117f171916141a1315310a91aba5979996aa989a95b211110c7f,0x2e0a112997a29faba1af9da6a49a9ca795ac90b2aea91717167f231f2b212517191820261e28241a1c322e0a29968782901616117f9319147f16130c7f191a3214117f87828417137f,0x252f02052a282d32310a140f7f072f02052a0f280c0e2d312e0a1722231f2b0721252f0205191d2a0f20261e282404140c0e1b091a131c272c102d32319717147f,0xaf8299961d9daa98a0a6a8848c9b899ca795ac90adb1ae913232177f23252f192a201e281b2d3231050a057f23252f02052a201e282d32310f0a7f9332177f1832140e7f2307140f7f,0xacadb1ae8a20201b7f222b21252f02051d2a20262827302c2d312e321b7fa2aba1afa69aa7b0acb1ae321c7f072502162a1820040c0e1b09132d3111b2a2ab87a1a532177f,0x301510312e11ada39785998f9ea894b095b18a2d2d2a7faf82858f948cb0adb1ae8a2a2a257fabaf8285aa8fa88cb0acadb1ae8a2525207faba5af8285aaa6a8a7b0201b7f,0x2f0220040c0e0913951032310a1118167f072f0216040c0e091315103111982b2f16040e09131510312e0a1832187fa32f2e2b257f11321a7f989590b1912e2d2f020cad2e2d7f,0x903218117f04310e097f3108037f072f020409310a130e7f03310d087f030831120d7f030d083115127f03122f0d08312e11952b2a2e1518157f072f02040c0e09310a16137f2b2f951032167f2b072518167f,0xa931307f31b030302d7f9523177f070205160f040c0e131510310a11afa5aaa09bb22f2f2d7f3131037faf1ab116117f2f992e211b7f9028167fa5aaa09bb2312d7f96959119177f19321d7f251b18107f9032117f252a18117f,0x20a026a61e9e28a824a48414940c8c0e8e1b9b1a9a1393a72dad32b22e0a8a119129a9312f7f222b07252f021d2a1820260c1b27322eb12f3131047f3109047fa49a31307f,0xb20c077fab998f0f98948c8e0e93a7b29107027f222b07191d0f1826140c0e1327320a8a1131027f0531047fa223a32bab078725a5179702820585199916969d2aaa0f8f312f7f,0x161f1a7f17161a241f7f1f1719161e281a29247f1f1719161e241aa9a8292e297f292f2e7fa39785998f9ea8948a2f2d7f23191e282d85af0505047f8a2f027faf140c7f2e31117faf19130c7fab99989493a70c077f,0x999e2c2a7f020c2d257f2b2f2e26207f2c2b237f1e17167f9922217f1a17167f27201e7f912b077f2f2e257f2532180c7f282f107f2a2f2c7f2f102e287f2fa82c2e2a7f252a20281b2c32ae17141a152c102e2f2e7f8f8e2f077faf17117f1a1f177f,0x3218027f2f2e1b7f8a2f0f7f8f2f147f9e2f207f2f2e207f2a1b2d027f8c19117f022d207f9623197f241a167f912e1a7f2f25237f17021990321d7f97829990b21d1b7f1d10221b7f97999e9bb222207f2227207fa397a09eb227257f27102c257fa3a5972c2a7f,0x852f0a7f8a2f0e7f8e2f137f2b259693952f117f112e2a7f282e107f112d2a7f17151011322e7faf262720027f0222207f221b027f2232027f11322d7f1b1d027f02311d7f16ad11322f7faf821dae32317fb132187f992f1b7f1d1832317f2017167fafb1322e7f1b18027f,0x222597271e7f2723177f97992a1e7f979994251e7f252a272f1e7f97999e2c247f99969e2c2f247f99969ea4952f237f2f97999e952a237f97992a9ea4272c237f2c2f237f1028257fa325999ea4102f287fa3999ea82f057f,0x2eaa2f978c952a2a197f2a2c197f992c257f952b167f962b257f9996942c25177f2527177fafaa8c19117f962720177f1722207f221b177f1b1d177f97992c1e7f979996942c251e7f1d19177f979620197f0c1132197f971d203222197f9799221e7f,0x1117147f25828c32117fa520a02732b22f2b7f25af828c322b117f912b157f962f157f2b2f112e157fa514107f10112e147f9495912e177f15952e112a177f172c2a7f828c912b2a7f9695152f197f020c152a2b2f152caa2f2a7f,0xa02f167f16a02f202b207fa02b277fa72b0c7f2b27320c7fb22b027fa08cb227027f828c27257f32b226027f2625027f020c2f257f2f2627a52525147fa514117f])) (.S [0x2eaf2f312f7f31302f7f31b030302e7f2f30aeb02e2e2b7f]))⟩
noncomputable def E7 : Ct := ⟨1, 7, 84, 0x7f7e73726564636261605f5e5d5c5a59575655545352514d464544434241403f3e3d3c3b3a3938332d2c2b2a292827262524232221201f1e1d1c1b1a191817161514131211100f0e0d0c0b0a0908070603020100, 0x3ff6fe207fff083fffffffffcf, 0xfdf76dd99f9308ffffe7fb8ff73c, (.X [0x251027f1c521c7f2f522f7f0353037f3054307f0151017f0653067f2e522e7f0453047f1f541f7f3154317f2954297f3e513e7f3554357f] 4 5 256 (.S [0x5810151017f8151027f5182510205027f5102018551010506057f]) (.X [0x979591908f8c8988838207067fd3d2d050cf4fc6c5bdb9b5b4b0afaea9a8a7a6a5a49f9d9c9b9a98979694908f8e8d0d8c0c8b0b0a89098808870784820606057f,0xb9b5b4b3b2b1b0afae979684838209087fd2cecbc9c8c1bdbbbab9b5b4b2b1b0afae98968984838208077fd4d2d0cbc8bdbab9b5b4b1b0afaeaba1a09f9c9b9807067f,0x820a057f820c077f820b067f5252097f1f1c18037f1d1a16037f93cb17097f211f1c18047fd0cbc816087f110f0c08047f50100f0e0c07037f2f2e5217181b07047f302f2e521817160b06037fd2d0cecbc9bebdbcbbba09087f,0x84312e7f84201b7f831e177f184e4a7f984e097f] 6 21 4 (.X [0x8951077f05502e7f8550067f0853517f5046452e4f067f864f077fc8ca0b077f1d151a07047f908f8e8b898853077f5351504f4d4c4b4a4831302f2e1d1a1589888416077f] 4 19 4 (.X [0x93929153057f8651057fd353514ac949c8484742c0403e3d3c3b3a3938363534333231302f8683820514057f] 5 9 8388608 (.X [0x2a27242321201c1b1a190a95d4d2d1abaaa7a4a3858215d315067f95065452312b2a272423211f1d1a1918171615148653d1512b2a2724239585038202060a067f,0x9f9d15067f31211f1d14067fd4d2af9c98951b1a7fd4d2afa1a09c9b98978d8c1a197f241a19522f241c1b1a18170d0c0b99d4d1a1a0989785821919157f2a191554522f2b9515067f,0xa5a12424237f54522b2a2726252421a32323157f2f1c19057f521a1906057f858a52157f534d834d0306037fd4d2951c1b7f0d0c0b0a057fd4cdcccb9f53077fd49f878353067f1f1d151f1d95211a2415067f,0x1dcb54471f1e1d4b4c4b7f544b471f1e4d4c7f544ccb4b471f534d7fd34d037f5454297fd429287f52521c7f9527247f1d999d19157fd4a928277f542b2a292821a72727237fd4d22626257fd4d2a625247fd4d2abaaa624237f,0xd49f534b7f543148057f5351482b2a2120151406050201d454541f7fd4d2cb1f1e7fd4d2cb9f1e1d7f54524b21201f1e9d1d1d197fcb1d157fc8544b7f2fc7474b477f314b067f314b544847311f1ecb4b487f,0x9454057f051f1c7f05312f7f951f067f862b217f54311f06057f541f53067f8654157f2f47057f86271d7f952f1b7fd49f53157f] 4 9 512 (.S [0xa727a424958654217fd49586211f7fd4a11f1c7f54211f521c7f181b1a7f1b1a17160652187f8652097f54211f1c1b1a1817160906d252520d7fd2520d0c7fd28d0c0b7fd28d8c0b0a7fd2528d0d8c0c8b0b0a057f,0x9618177f989716067f1817161a067f861a157f1506241a7f1a15a415062427247f2415062a277f2724aa272415062a2b2a7f2a27241506542b7fab2baa2a54217f]) (.S [0x1594d4d1811414027f8214067f140615027fd451057fd454d11405017f140502810151017fd49d9a99948151027f518254511d1a190205027f542f1d1c1a198215057f512f1c1a19150d0c0b02010a057f,0x85522f7f542921a6a126261c7f2685521c7f2f261c0d0c0bd25252187fd25218177f9718167f989716157f98979615147f9a9d54057f2f1d1c1a0d0c0b19057f541d1a1951057fd48551147fd454d1141817169414017f,0x8c520d7fd28d0c0b7fd28d8c0b057f0d0c0b1a057f1a1d057f1d201a7f1d1aa01d1a2021207f201d1a54217fa154297fd454a129267f])) (.X [0x1f1e1d1c1b1a191817161514d293929052520d7fd252cdbd0d0c7fd2bd98938d0c0b7fd2c8bd9897918d8c880b0a7f523d18170e0d0c0b09088ac82319918e898881010a0a067f,0xa5130f7f9328107f09080a017f2e522e7fc2bda8100f7fbd9893900f0e7f3d1811100f8e0e0e0a7f1c521c7f2f5254513c3b3a39383534333231302f2e292827262524d2522f7f] 5 20 4 (.X [0xa6a5a499939291858483828153067f54523e3d38373635342c2b2a2928272625241312110d86d3534d4b4a49434241403e3d3c3b3a39383736353419830615067f,0xca524d7fd24d0d7f8552067f8319067f8d4d067f0453047f0353037fd4d1cbcac9c646c545c343c242c141c040be3ebd3dbc3cbb3bba3ab939b838b737b636b535b434acabaaa9a8a753067f] 2 82 1024 (.X [0x49c646c5453ebdb9393836b535333231b030afae2b2aa929a82827a6a5a421209f1f1e9d1d9c9a989796141312100f8e0e8b8988870584048202810153037f,0x201e1c18171615141312100f0e0c0b09080582513e3d38363534333231302f2b2a29282726252421201e1c1312100f0e0c0b04010203027fd454d251d04a53037f,0x8853077f1505523d342f2e262524181716150385c2c0bebdb8b6b5b4b3b2b1b0afaba9a8a7a6a5a49392908f8e8c8b058105027f8502524948333231302f2e218203027f,0x2c2b29282625242221201f1d1c9a1a1817961695151311060453047fd454d252d0cbb131b030af2faea121a0209f1f9d1d9c1c9a1a9897961391110e0b8953077f,0x3231af2f2eaba222a121a0209f1f9d9c1c9a1817838216047f523332312f2e2221201f1d1c1a1817161513110f0c090807068454524241403e3332312f2e53047f,0x8451017fb5a9b1b29eaba8b3a7aaa4b8015141403c3b3a3938353332312e2c2b2a29282725241e18161481523332312e1e181614130908040102017fd252c033b216047f,0x3935302f2b2921201f1e18179dc0bbbab2afaba2a1a09897941d1d1a7fc0bbbab2aba2a1a09d9897941a167fd3d2c1c0bc3cbb3bba3ab939ae9896949389888551017f,0x212013c543363531302b21204546457f4543363531302b212053467fd252c2bfbebdb9b5b2b0a8971f1f1e7fd2c0bfbdbbbab9b5b2b0aba99f1e1d7f1e1d52403f3d3a9d1d147f,0x9451027fcac893918e880b077f3836353489883c51057f3d373635343231302f2c2b262221201c1344417f413736353231302c2b2221201345444341373632312c2b22c545447f,0x2f2b2825242221201c1343407f403e363532312b282221201e1d13c3044345437f3c3b2d413d7f9185820e0b7f5296941f1d7f4a491405037f393f35301f1c7f2f2624251704027f3c3b3a3951027f,0xd253167fd416047f8454077fd1c31a167fd1c316047f0453517fc8ca240b7fa29042137fcac80b057f93ac42417f889342027f2f1c171c16027f3b3a393c057f16bc05027fa53c02017f8582100e7fabac04017f522e04037f3e3d363534323143407f,0x9721207f5441403b3a39363534302b22211fa020201d7fbd12117fc014027f3d1813129111110e7fd215047f40431e7f1717047fa2281f7f94301f7f9c9854541f7fd41f1e7f54291e177fd4c31e1d7f54439dd4c31d1a7fd41a167f0253527f,0x3c3b3a39afae9f9c9a98979553167fd316037f013c3b7f2954297f1f1c18542b7f513d3c3b3a3635342c2b29282524d45454217fa522207f2b2220177f41403b3a36211c7fd454c2c1c0bbbab6b321207f,0x8226247f9833217fc221027f022b217f9c32307fd32b017f942f1d7faf9c511a7fd11c167fd251057fd214037f8c8f4a057f850f0e7f022a207f97321f7f2c54187f3554357f989042027f222115047f041553157f522e1816027f2e521853027f2f2e1a521853517fd25153167f,0x983e1f7f0235307f9f42107fa84a0f7f9c423f7fc21c027fa54a0c7f9f9c42227fa242417fc924057fa142407f9c3c397f3d403a7fc108027f] 1 19 4194304 (.S [0x1416157f151417167f16151418177f1716151452187f9897521c7fd252971c1b7fd29c1b1a7fd29c9b1a197f521c1b1a991919157f19951515027f521817161594151414027f]) (.S [0x3635b434b3b232b131b0302f2e2c2b2926221c1813090802513c7fd19897963c027fbb14017fd252514948c0403e3c3b3a3938333231302f2ea6201e98181716158114027f,0x5453524a493d393534322f2e2928251e1c17160908023b3a7f5453524a403d3a393635342f2e2b2928251e1c17160908023c3b7f54535241403d3b3ab939b837513c7f,0x908053035307f523c3b3a3231302f2e2d22201f1e1c130908053539357f3d35343231302f2522201f1e1c13b953524a49403d3432312f2e251c1716090802393a397f,0x3439347f39090816027fd2333231302fae2e51027f2f35287fd2a2a09339307faf3f397fa2a093351f7fb6413b7fb4af3c3a7fc8543a7f40b4af3a357f3851027f9e35307f9f3d307f9f305222201f1e130908b0413d3c1335307f,0xc1bcb3b2b1a28582302f7fd2352f7f524941403f3c393533323130282218170908af504b4941403f3d0908052f342f7f52504b4932312f2e222013090805b43f3b2d39347f,0x8988843e337f898833057f3e0538337f330551387fd18538027fbe3898978988858433027fd2d197898885848233327fd2d1bcb389888584823232317fd2d1c1bdbcb3b2a2898885823131307fd1302f7f,0x403fbd3c3b3a2da50539347fd2b497392e7f513e342e097f3e3d39353403ae504b4a493e3d3534310906052e522e7fd0cbc9c0bfbdb9b4ae2ea89897890988522f7fd2ae98973e337f,0xb636b2b1adac2cab2b28a222a0209313853535347fd2b4352e7fbf52397fd3cac2c1be918f8c8b85848218087fbe18097f0852187fd351504b493d1817888685843452097f40bd3a347f514939347f,0xcbcac9989789868584833d3d2e7f49403fbda8090552347fd2c93db185342e7fb63b357fbcbbadacaba9a83d357f3c3b2da9a89e053a357fd2bd54357f403f3d1305b5d454c0bdbcbbba35347f,0x321341377fb7b2b1acaba6a29c41367f41ab053b367f48413b3231221c0540367fb6b4b2b1aba8a5a4a2a09e9c938540357fb5403f7fb53f347f4a4941403e31221f131211100fbdd3d03d2e7f,0x110f0c0b9754d3534a3e3c2d221d130b058404021718177f54281d171452187f9c9341327f413c3b2d403d7fa23c327f221c13b213323c37327f413d31227fbda5a440347f22b148053136317f37413c7f,0xa19f1c187f52c2c1bd3dac2cab2ba9a8a6a222a1219f1f9c1c9313918f8c0918047f52c0bebd3d22211f1c13110f0c0917543e3d2b292826252221201f1c139717047f,0xbd3d53527fd2d0cb3d53097fd3bd09047fd2d0cb40bd3d3c3b3a392b8953177f903d1f7f97221d7f4241403d3c39a2c29d2222217fd32b1f7fc2a2211f7f42109fd3c2aba2a11f1f1c7fd3c24241aba21c187f,0x97949385822929267fc1bcadacaba9a8a2979493858226187f413c2c2b29282613110f0c3d187f06034b3d7f3d50177f131210520d7f98973d097f504b4a499392908d09060504523d7f504b533d7f,0xadaba8a2a093858225177f833d067f93170b7f54403c3b3a392d282522130b3d177f97863d047f93110f7f93910f0c7f13110f180c7fbcaca29e97949385822b297f28271e17140502a9bcacaba229267f,0x1e023a297fd4a99e3a287fca4abe3a2daba4a222a0209e1e931385050240287fd454cac0bebaadaba2a093858228257f4a403c3b3a2d222013050239257fd4cac0bebcbbbab925177f,0x8513127f938512107f9392100d7f423c22137f423c132c227f933c327f423c32931313117fc9bb543a7fcac9853d037f14022b1e7f423c2213412c7faca293412b7fd43c1405023b2b7f1e29027f413c3b22201e14130502402b7f,0x243e057f362724be3e403e7f4024054a3e7fca3e36342440057f85402b7f852b147f942b1e7f941e027f942b207f9420027f852727027f27201e28027f282d027fa82d267f26412d7f54342524bda63d413d7f41bea44a3d7f2b3c057f05423e7f423c13057f,0xa427057f272436057f240548367f362454487fc8a42454497fd4a449347fc94934097f3451097fb648317fc831057fc949c84824157fc9543b7fd43b257fc9c89524027f0225247f3b023c257fa53c347fd1c9bc312434057f54492524053d347f36273e057f,0x2729287f2928a72727247f])) (.S [0x181715027f961c1b7fd214037f82811616037fd2ae9c961b1a7fd2ae9c9b1a197f522e1c1b1a99ae1919157fd252d1b8b7b6b5b49916828115037f521916151483523837363534191615140353037f,0x36351405020116157f3837363501965138373615140502011617167f51383716151405020118177f51381716151405020152187fd1ae2e989796521c7f519cd252ae971c1c1b7f8252157f,0x5151027f513882150214027fd1958238377fd1b8958237367fd1b8b7958236357fd1b8b7b6958235347f513837363502b49534342e7f34ae2e522e7f955151017f5181150114017f020194011415147f51383716157f,0x2850515057f0582850215027f1551027f95158251387f38d1389551027f])) (.S [0xd497961f1c7f1b171652187f989796521c7f541f9cd4d25297961c1c1b7fd4d2a69c98961b1a7fd4d2a9a69c9b981a197f5229261c1b1a1899d4a9981919157f5429231995d4a9a3161515067f,0x9e1f1d7f1f1e9d1d1d1a7f98541c7f5429269d1a167f5429261f1d1b1a961617167f1718167f9e541f7f1616067fd22626257fd2a62625247fa425237fa654297fd4d229287fd4d2a928277f54522928a72727237f272524a32323157f,0x1626177f979616261b7f9b97961626187f181752267f521b181716a6521817162629267f522618171654297fa9a69796541f7fd4541f1e7f]))) (.S [0xd218177fd29817167fd4d2a1a09c98971616157fd42626257fd4d29f9d9c9a98971515147fd454a62625247fa425237f272524a32323147f9516147f5452231f1d1c1a191817161594d4a316151414057f,0x85521c7fd29a99968d8c8b86541c7f54292120a6a1a026261c7f54269cd41cd21c1b7fd4d29c1b1a7fd4d2a1a09c9b1a197f521f1d1c1b1a991919147f1c521c7f541c1b1a190d0c0b0ad25252187f,0x1d1a0b067f96950a057f542321201d1a19161586230b060a067f161506058a1a16050a0b0a7f540a06050c0b7f540b0a06050d0c7f540c0b0a0605520d7f8552097f8d0d8c0c8b0b8a0a8986521c7f,0xa1a167f1d8a1a067f1f541f7fa121a0209f9e9d54297fd454a1a029267fd429287fd4a928277f542928a72727237f27a32323157f861a157fd4a1a09f9d19157f1915542321201f1d1a1995a31515067f15150a7f86540b7f,0x1a961616067f061d167f1686061d1a7f861d197f1a191606201d7f1d1a16a01d1a1916062021207f201d1a19160654217fa1a099541f7f199fd41f1f1e7fd49f1e1d7f5421201f1e9d1d1d197f16160a7f])) (.S [0xd42b2a7f542baa2a2a277fd4a928277f542a2928a7d454aa2727247f542a27a42424167fd49f1e1d7f542b21201f1e9dd4aba1a01d1d1a7fd4aba1a09d1a167f542b2421201d1a96d4aba41616077f,0x21a020201d7f1d21207f201d54217fa121a0209d1d542b7f2b2120d454541f7fd41f1e7f5454297fd429287f])))⟩
noncomputable def E8 : Ct := ⟨1, 1, 78, 0x73726867665f5e5d5c555351504f4e4d464544434241403f3e3d3c3b3a393831302f2e2d2c2b2a292827262524232221201f1e1d1c1b1a19181716151413110e0d0c0b0a09080706050403020100, 0x1c0f02be07fff03fffffffa7fff, 0xff7f1f441f8800ffff7fdddfff38, (.X [0x3a4d3a7f314e317f304e307f1b4e1b7f174e177f024d027f014d017f] 6 7 256 (.S [0x4d810107017f814d027f4d824d0207027f4d0201874d010708077f]) (.X [0xcec7c6c1c0bfbcbbb8b7b6b1b09e9b9a97968f8e8b8a86838209087fcec6c0bfbbb7b6b1b0a59e9b9a99979695938f0f8e0e8d0d0c8b0b8a0a890986848208077f,0xc08027f304e17161508037fcec9c8c7c6c3c2c1c0bfbebdbcbbbab9b8b7b6b1b096858483820b0a7fcec8c7c6c2c1c0bfbdbcbbb9b8b7b6b1b09b978f8b868483820a097f,0x8631307f8319157f86300b7f960f0a7f930c077f850f0b7f494846177f83841a167fc7c6170b7f0f0e0a047f864e4e0b7f83848531307f8384851b177f304e170a057f8f8e8d13087f0f0e0d09037f304e171609047f0f0e0d08027f] 10 22 4 (.X [0xf493e7f0f483d7f0f473c7f0f463b7f861b177fc9c8c7c60f0b7f918a8887300b7f4d494847463e3d3c3b3a3938373631301b86170b7f] 6 18 4 (.X [0x8a884d077f4dc545443f3e3b3a393837363534333231820713077f] 1 6 2097152 (.X [0x363534333231252423221b19181716151406050403824d3a3938373635343332312b2a292827262524232221201f1e1d1c1b1918171615140b08810207027f,0xcec3c2c1c0bfbab9b8b7b6b5b4b3b2b1abaaa8a5a4a3a2a1a09e9c9b999897969594938f8e8d8c8b888685814d027fcd024e4d44434241403f3a3938378207027f,0x201f1e1d1c1b1a191817161514130f0e0d0c0b080702813a39383736014d017fc3c2c1c0bfba06057fc2c1c0bfbab98605047fc1c0bfbab9868504037fc0bfbab986858403027f,0x884d077f0b0802017f98938c40017f999c988d938c41017f9a9d998e9f9c8d42017fcebfb1a4a3a299171615141307017f9b9e9a8fa09d998ea19f9c988d8c43017f87014e35323121814d017f,0x933f077f8b3a017fbf13017f3a4d3a7fc1c008017f8b4d077f] 0 76 8 (.S [0x13b14e4d370b3136317f4e310bb64e0b3637367f4e36310b38377f4e3736310b39387f4e383736310b3a397f4e39383736310b4d3a7fceba3ab939b838b737b636b13197969594934d017f,0x4d0201934d011314137f4d130115147f4d14130116157f4d1514130117167f4d16151413014e177fcd814e0b7f4d1716151413cecd97969594938b0b4e4e317f4d314e4d3717161514b137317f,0x824d137f8213017f]) (.S [0x9716157fce979615147fce97969514137f4e3631251716151493b6a51313017f31242322194d077fce4e3532312b2a2825a121a0209e1e1c9b1b9919981893138f8e8d8c88874d017f,0x44434241403f3e3a393837360605040302b10e0d0c314e317f1b4e1b7f0f4e317f4d434241403f3a383736353332312b1e1d1c1b1a19180f0e0d0c01ce4e4e177fce17167fce16157f,0xc3c2c1bfbab9b8b5b1ab988c828137367f4d44434241403e3a39383735322b2a292827261e1d1c01b6c4beb5b29e9d9c9b9a9998938f8e8d8c8236314db136317f,0x1bacd4dc2c1c0bfb4b3b2b1abaaa9a8a7a6a5a48582813a3a397fcdc3c1c0bfbab3b2b1a9a7a6a4828139387fcdc3c2c0bfbab9b5b2b1aba6a3998d828138377fcd37367f,0x32312b2a282521201e1b0f064d437fb5abaaa9a8a7a5a48685433a7fcec343c242c141c040bf3fbeb8b7b6b5b4b3b2b10605023a4e2b2a2928272625240605ba4d3a7f,0x32312827262524231e1d1c1b1a190f0e0d0605044142417f4e41403f3837363332312a2928272524201f1e1d1b1a0f0e060543427f4e4241403f3938373634334d437f,0x36312b2a29282726252423221e1d1c1b1a1918130f0e0d0c08bf130806050403023f403f7f4e3f36312524231b1a19180f0c08060504034041407f4e403f373642417f,0xf8e0e8d0d8c0c8b0b8808870786068505840483038202014e317fce4e4d4341409e1e9d1d9c1c9b1b9a1a991998180f0e0d0c080605040302013f4e37bf3f317f,0x2010e0d7f4d433e3837363533322b251b130d0c0807040302010f0e7f4d3e383736353332130e0d0c080705040302014e0f7f86310b7f0b4e067fcdc1c0beb8b7b6b5b3b28f4e317f,0x242322190e0c077f870c443e1308070403028c4d4443413e3736353224231b1a19138707048202010c0d0c7f4d44433e383736353332241b1a130c88080783030e0d7f,0x988f4d0c7f820e087f23190d077f023a357f3837353a017f81180c7f2b2a29a828a727a626252423221e1d1c1b1a191813013f367fcd19820d087f311a19180e0d08037f0e0d04030c087fcdc444be3e0c077f,0x9841327fb6b2a8a7a6a59e9d9c9b9a9941377f4d4441020140327fb29e9d9c9a999840317fb1a4a39e9d9c9b9a9998b240367f419a999837317fa540367f4d43414039383706311b7f85310f7f0c4d3e7f,0x344d027fb44d397f0135327f980c024d357f4d1e1c1b19180c020143357fb5a19e9c999843347fb4aba19e9b43397f4d430242347fb4a1a09f42337fb3aaa9a09f42387f4d420241337f44b3a09f9e9d9c9a9941327f,0x999a38317f8f403f7f8223077f8419087f8819077f87240e7f851b0f7f84310e7f84831a0e7f8281190d7f8e8d413f7fab41397fab40387fcd4dab4e367fb141367f33392b7f32382b7fa6413a7f8222077f311a190d037f3119180e0c027fc118017fcdc1c04e3f7fa9423a7f,0x319187f838219047f041a197f841a057f051b1a7f851b067f06311b7f8631057f8531047f8431037f414037328382310c7f358f0c02014d317f403f360c7f35b118130c02014d367f324d027fb24d377f8224077f851a047f841a037f0c3e367f334d027fb34d387f,0x2319180c40027fc44032027f82401e7f82401d7f82401c7f37322827261e1d1c9341027f8241337f8241207f82411f7f38332a29201f42027f8242347f8242217f342b2143027f8243357f363534333221201f1e1d1c18027f8218037f,0x938e8125027fb8a9a724027fb8a623027f252423a22222027f4e4036311b1a1998c1b7b5b3811818027fc438372b2a2928272625242322189336027f0e0d31027fc440b6130c027f3631252440027f,0x8c18017f383736b1311e1c1b191835017fb535b232311b190f0e0d0c017f4d444137351301360c7f322b1e1d1c1b1a1918c04040027f8e8d38027f8e8d8c37027fabaaa80e027fc1b8abaaa825027f,0xb7b6b3b11b1b1a7fcec1c0b8b7b6b3b19b1a197fcec1c0b7b6b3b19b9a19187fc125137f1336257fce4eb2b19b8f8d4d0c7fb2440c7fbfb19b9a998e8d370c7f3231350c7fb71b1a19180c7f4193c113130c7f,0xb728277fc1bfb8b7a827267fb8abaa8e8128257fb8a927247fb825247f3f372827a6b82626237fb8a524237fa5a423227fcd402b811b0f7f4dc00f0e0d4e1b7f9b37317f41382b2a28251b7f2b2a28259bcec1c0b81b1a7f,0x8e8d41317f3833312b2a281bc14141027f8241327f3244027f4e2b1e1d1c0f40327fcd4d419e810137317f4e4140383332ab9e8e812b2b2a7fc1b82a297fab9e8e812a287f41382aa92929277fc1bfb828277f,0x1b4d0d7f9c19027f821c1c017f8219017f1e1c1b190f0e0d017f8d4d377f0d8d37017f2a380e7f2b2a2841387f28370e7f373f287fcd9b8e8d38337f4d38ab2b0e0d4e337f4e2b1b0e0d41337fcdb838b3ab2b9e9d9c0f4e327fce41317f,0xf0e017f2b012a0e7f8e2b287f2b2a281b0e7f9b0e017f2b011e0f7f2b0f4e1e7f1e37017f1e320f7f2b012a1e7fceb21e1d7fceb29e1d1c7f9e81371b7f1b36017f9e8e812a1b7f8e281b7f37362b2a2801381b7f4e321e1d9c1c1c197f9b380d7f0d4d387f,0xe2b0f7f8f2b017f812b1b7fab0f017f811b0e7f])) (.X [0x2e2d2c1b0f0e0d06048c0c0c077fc513027f0b0a07017f31301b4e171a1619151814074e3f3631301b1a191817161514040387cebfb6b19b9a9998138f8c8483810707027f,0x3c3b3a3631301b1a19181716151413ce918c4e4e0f7fce4ebfbebdbcbbb6b10f0e7fcebfbdbcbbb6b1ae8f0e0d7fcebfbcbbb6b1aead8f0d0c7f8d0c4e3f3b373632318c0e0c7f,0x314e317f304e307f174e4d3e3dce4e177f] 1 18 4194304 (.S [0x1398131819187f18131a197f1918131b1a7f1a1918134e1b7f9b9a99984e177fce17167fce9716157fce979615147fce97969514137f4e1b1a19181716151493ce4e9b1b9a1a991998181313027f]) (.X [0x3e3b45017f144502017f17161513017f868584834d027f4e4d453f3e3d3c3b3a393837363534333231301b1a1918171615148113027f] 1 76 16777216 (.S [0x14e0f7f9b9a99988f0f814e177f0f0197ce1717167fce9716157fce979615147fce97969514137f814e077f4e1b1a19181716151493071313017f4e1b1a191817130f07811713014d017f9793814d027f,0x718017f81130193871318137f1307981307011819187f181307011a197f19181307011b1a7f1a19181307014e1b7f811b0f7f1b87814e0f7f]) (.X [0xbe3ebd3dbc3cbb3bba3ab939b838b737b63635b434b333b232b131b030afadac9b97969594939212911190108f0f8c0c8b0b8a0a88088786858483814d027f,0x74d367f3a4d3a7f014d3e7f07014d3b7fb1b0be07027fce4d027f] 48 53 16 (.S [0xb4b398918c823232317f4e4d3e3d3c3b3a393837353433321b1a19181716151413110f0c0a0806050403b13f3a393837b0110f0c0b0a080706050403023136317f,0x11617167f4d3e3a1816151413080705040302014e177fcd8a888785848382814e0b7fcdbfbebdbcbbbab6b03097969594938b0b8a888606858483824e317fcdbebdbcb532317f,0x2304e307f3a3938373631307f4d3e01931b18011314137f4d3e3b3a393837130702011415147f4d3e3c3a393818141308070302011516157f4d3e3a3918151413080704030217167f,0xcdbeb59a99988c8234337fcdbebdb5b499988c8233327fcecd3fbebdbcbbbab9b8b796959491868236307f4d3f3e3d3c3b3a39383736110603b04d3f110a080706034e307f,0xac96959492918c823a3a397fcdbfbebaafadac9695948c8239387fcdbfbebdbab9ac9695948c8238377f364e067fcdbfbebdbcbab9b8969594918237367f9a999892918c823535347f,0x333231301b1211100f0c0a08060504034d3e7fbfbebdbcbbaf2fad2dac2c9616951594144d3a7f1a191812110cb512110c02353a357f3516151412110cbacdbfafad3a397f,0x17150f0c080604033b3c3b7f4e3f3b37363231301b17100f0c080604033d3c7f4e3f3c3b383736333231301b1711100f0c080604033e3d7f4e3f3d3c3b39383736344d3e7f,0x19181514037f188314027f3f811b0113017f903c377f1110b23c1110023237327f3c3211103b377fcebf3e9b1b98188f0f8c0c3b367f3f373632311b1811100f0c01bb4e3f3631301b183c3b7f,0x943b307f3f3b311b7fce9695944d137f8718147f863e367f8330067f3b361b4e067f4e3e3b301b17067f2e1b8617057f4e1b1a1716057f2f2d1a8887858216047f4e1b1a19181615047f2c1987848215037f4e301b1a14037f,0x9b3e3b7f3d913c107f3d3c3b107f8e2e0f7f2e908c873b0f7f343e027f333d027f96943e137f928c3e357f8e2e057f8d2d047f8c2c037f903d3b7f91023c327f983f317f988c023b317f3c3b32107fbe0f4e3b7f923e397f913d387f0201bf873f3f307fce953b307f,0x8233327f3f32319895948c888783813b027f3b31304e027f060c017f0c4e067fbe8c87824e4d7fcd4dbe4e307f8234337f8233327f0c3e3b7f8c3e127f923e117f913e3d7f913e3c7f913e357f913d107f0c4d3e7f4d3e2c0c7f8c2c0d7f0d2d2c7f8d2d0e7f0e2e2d7f,0x941a037f1b831a157f311a19027f311b1a8219147f1b4e077fbebb811b067fce96861b057f851b1a7f1b95851a047f1b1a19047f1b1a948419037f1b1a1918037f8718137fbfbb1a19969593848318027f1a191835027f8235347f8234337f,0xa07017f073f017f834e077fceb0951588033b077f9431027f3f948231077f1604983fbb1818077f3f310f077fbb840c077f3f3e3b31180f0c011b077fbb31871b147f941b037f831b157f951b047f841b167f82311a7f311b821a147f831b1a7f,0xce4e3b2f2d8a0a854d047f4d3b15047fcd15027f0402951518157f15023b187fce3e308a0a85844d037f4d3e14037fcdbe14027f0302941431147f8330087fb03016158308027f083b027f8a3e017f3e813e013b017f3e3b07017f,0x854e3e7f853e0a7f4e3e0a4d057f4d3e16057fcdbe16027f0502961618167f9816027f8216077f9618047f189607047f040c077f0c3b047f8a3e307f853e2f7f853e2d7fafad05047fb03e037fbe044e3b7f843b067f8a0a830330067f3e86063b307f]) (.S [0x36bb363b3c3b7f3b363d3c7f3c3b363e3d7f3d3c3b364d3e7fbebdbcbb4d3a7fcd3a397fcdba39387fcdbab938377fcdbab9b837367f4d3e3d3c3b3a393837b6cd4dbebdbcbb3636317f]))))) (.S [0x9615147fce97969514137f4e3a39383736353433322b2a28262522211d1c1918171615140f0e0d0c030193cdbe3e3d3c3bbab9b8b7b6abaaa8a6a5a28382811313077f,0x1b180f0e0d0c01ce4e4e177fcecabfbeb6b5b11b1a7fcecabfb6b19b1a197fcecabfb6b19d9b9a19187f4e3f3b363231261d1c1b1a190f0e0d98871818137fce17167fce9716157fce9715147f,0xbc3cbb3b8782024e0b7fcd4dca4abf3f3e36282726a5258f0f8e0e8d0d8c0c8b8a89888703820281014e4d4a3f3a3938373635343231282726251e1d1cce4e1b7f,0x3a39383736353432312b25211b18130d0c8909080702010f0e7f4d3e3d3c3b3a3938373534321d1c18130e0d0c0a09080702014e0f7f3631251b0f7fcd4dbe3ebd3d4e0b7f,0x3c3b3a39383736353432312b2a282625211b19931387078202010c0d0c7f4d3e3d3c3b3a39383736353432312b2a25211b18130c080702010e0d7f4d3e3d3c3b0f0e7f,0x35343332312b2a28262522211d1b1918130d0207027f4d3e3d3c3b3a39383736312b2a282625221b1918930f0e0d02010c077f3e3d3c3b13080703028c4d3e3d0d0c7f,0xa8a6a5a2a19d9998938d8c87814d027fcdbebdbcbbb5a59b98930303027f4d434241403f3e3d3c3b3a393837363534333231252203824d3e3d3c3b3a3938373607027f,0x812a287fcecdabaaa29b938c8128257f4d3e352b2a2801a5beb5878325251b7f19930d087f3e3d3c3b3583250308037f250d03010c087fc3c2c1c0bfbab9b8b7b6b5b4b3b2b1abaa4d027f,0x934d077f87190d7f81180c7fcdbab9b8b7b6a5181307017f3d3c3b02017f3d3c3b3534211d19180d0c08070302813d3c3b3a39383736014d017f39abcda2938c812b2b2a7fcdaba2938c2a287f,0x8c878137367f4d434241403b3a3938373201b6bbb2873636317f4d434241403f3b3a393837362726b1314e317fa2392b7fa7a6311b7f2726281b7fce8f180d7f8a1b0f7f1e1b1a0e097fbebdbcbb4d077f,0x81014d3a7fcd4dc2c1c0bfb4b3b2b1a2938d8c87813a397fcdc3c1c0bfbab3b2b1938d8c878139387fcdc3c2c0bfbab9b2b1938d8c878138377fcdc3c2c1bfbab9b8b19337367f,0x980d0c13017f3d3c3b35342b28262522a1219d1d99199818138d8c4d017fc343c242c141c040bf3fbe3ebd3dbc3cbb3bb8b7b6b5b4b3b2b122138d0d8c0c87074d3a7f,0x34b2328f8d88180c7f3ab636353432b12ba525222198188d834d0c7f251d19184d077fcd938c22017fcdbdbcbb3534a62221888318017fcdbab6aba525221808030c017fbaaba6a213017f,0x32314d437fb4b3b2b143357fa5833e357f433e2503014d357fbe25247fa524237fa5a423227fb5b4b3b24d187fbe8335137f133a357f26252423a2baaba62222137fb5b4b3b23226a19d1d9c1c1918137fce4cb5180c7f,0x3d3c3b18037f0135347f39353a017f8c21017f012b217fb2a7a64e317f4e4027263f317f4e312726bf3f403f7f3f363141407f403f3736323142417f41403f38373633323143427f4241403f3938373634334d437f,0x3c0702bb3b3b367fb240367fa84d2b7f8c34017f0139347f39343a017f34813a0c7f8c3a227fcd2b0c7f8c2b227fce28277fcea827267f4e2827a62626227fa8321e7fceb21e1d7fceb29e8f1d1c7f4e321e1d0f9cce8f1c1c187f8719137f034d257f,0xe4e1e7f0d4d287f891b0f7f8919087f073e257f8819077fa53e037f83250c7fa80d017fb44c437fb443397fb34b427fb342387fb342417f4ab341327fb241377fb241407fb240317fb140367f873e027f8783823e3d7fbe8783823d3c7fbebd87833c3b7f3c3b3e3dbb3b027f,0x8718087f0819187f871d197f888719097f091a197f891a0a7f0a1b1a7f8a1b097f091e1b7f891e0d7f871d0f7f8d871d0e7f0e1e1d7f1e280d7f1d8e8d891e0f7f280f0e0d4e1e7fa8289e4e327fb24e4a7fb24a337f334b4a7fb34b347f344c4b7fcc340c7f8c34217f8c21187f0f25077f,0x871d197f871d0d7f1d190d18077f])) (.S [0x36310f0e0d0c01cecdc3c2c1c0bf968f8e8d8c8b8a8988878682814e4e177f4e434241403f0f0e0d0c0197cecdc3c2c1c0bf8f8e8d8c8a89888786828117170b7f,0xc09080702010f0e7f4d433a3938373696160e0d0c0a09080702014e0f7f4d434241403f864d060b067f4d434241403f3a96870682024e4d434241403f3a393837ce4e0b7f,0x207027f4d403f3a393837361702010c077f170807028c4d434241403a39383736170702010c0d0c7f4d4342413a39383736170c080702010e0d7f4d43423a39383736170d0f0e7f,0x8504037fc3c2c1c0bfbab9b8b7b6979594938b8a898887814d027fc0bf86858403027f4d434241403f3a39383736151406050403824d3a39383736171514130a090807027f,0x3f380e097f978b8a89884d077fcdc0bf1715141307017f15141307813a39383736014d017f403f370d087f434241403f3a3938370d0c087fc3c2c1c0bf06057fc2c1c0bf8605047fc1c0bf8604037f,0x14d3a7fcd4dc2c1c0bf8a8988813a397fcdc1c0bfba89888139387fcdc0bfbab9888138377fcdbfbab9b88137367f4d3a39383701b63636317f3f36b1314e317f164e3f7f4241403f390f0a7f41400e097f,0x41403f171514130b0a09080643427f4241403f171514130b0a0908064d437f8b8a8988433a7f97179515941493134d017fc343c242c141c040bf3f8b0b8a0a89098808814d3a7f,0x9514137f3f17161514931313017f9616951594143f317f3117161514130a09bf171514130b0a090807063f403f7f3f171514130b0a09080641407f403f171514130b0a09080642417f,0x83f077f8887073f097f898887073f0a7f8a898887073f0b7f8b8a8988873f177f8b3f067fbf17167fbf3f9716157fbf979615147fbf979614137f])))⟩
noncomputable def E9 : Ct := ⟨1, 1, 97, 0x73726b6a6867666564636261605f5e5d5c5b5a5958575655535251504f4e4d4c4b4a4948464544434241403f3e3d3c3b3a393837333231302e2c2b2a29282726252421201f1e1d1c1b1a19181716151211100e0d0c0b0a09080706050403020100, 0xdffffefff7fff8f5ff3ffe77fff, 0xffff7f7f9fffbcffff7ffbdff985, (.X [0x160017f2f612f7f1b611b7f4760477f0260027f0f610f7f3061307f] 6 7 256 (.S [0x6082600207027f8260017f60810107017f6002018760010708077f]) (.X [0x91908f8e8b8a85838209087fe1da5ad959d858575655d1c4c3c1bab6b5b1b0afaea3a2a19e9d9b9a9796959391908f0f8e0e8d0d0c8b0b8a0a890985848208077f,0x840b0a7fe1d8d6d5d3d2d1c6c5c4c3c0bcbbbab7b6b5b2b0afa39b9795938f8b84830a097fe1dad5d2d1c5c4c3bbbab7b6b5b2b0afaba3a29f9e9b9a9796949309087f,0x61170f0a057f31306117161508037fd9d7d6d58e8d8c13087f595756550f0e0d0c0a08027fe1dad9d8d7d6d5d4d3d2d1c6c5c4c3c2c1c0bdbcbbbab7b6b5b2b0af9695850b0a7f,0x8432307f85322f7f831d167f86302f7f841f167f9759587f831c157f61610b7f930f0a7fd8d5160b7f0e0f0a047fd5d8da170b7f552f610b067f0f0e0d09037f302f61171609047f302f0a057f] 6 18 4 (.X [0x8b8a898860077f605957565554d35352514e4d4cca4ac9494443413f3d3c3b3a393837363534333231302f820713077f] 46 96 9437184 (.X [0x30201b012100e0d0c300f61307f605f5b4746454443393837363534333231302625231e1d1c1b1a191812100f0e0d0c01e1c2c1c0bfbdbbba0f0e0d0c61612f7f,0xbbbab4b2b1afaea99e9392908f8e8d8c8a898887858483823530604f4e4d4c4b4a49484746454443413f3d3c3b3a39383736352e29232221060504b035307f,0x443a363560545352514a4948474645443d3c3b3a39383736343231292625241e131210070201b5e0d9d7d6d5d4d3d2d1cfcecdcccbcac9c8c1bfbdbc35307f,0xd3cecdccc7c6c4c3b9b8b4b1b0afa4a1a08d8c888783828137367fe0d7d6d5d4d3d2cdcccbcac9c7c6c5c3b9b8b7b4afa0928c8783828136357f01474660494535307f,0x260014746494536317fe0c6c3b3b2b1b0afaea4a3a2a1a08f8e8d8c888783828139387fe0d4cdc7c5c3b9b2b1b0afa4a2a1a09a8e8d8c888783828138377fe0d7d437367f,0x494835217fb9b8b761357fb9b8b761367fbdbbbab6a6a5100f0e0d0c0a09080761357fb5b6612f7fa9a443367f60014637327faea1a045387f01604738337fb49e9c9843307fb408076060397f49414e3c4835237f,0x878382813c3b7fdccfcecdcccac8c6b1b08d8c88878382bc3b3a7f605c5b4d4c4a463d3c3b340c070302ba3a3a357f0f610f7f1b611b7fb1b24c467faea3a247247fa0a447397f012439347fa2a146397f,0x45444312100f0e0d0c0807030201e0ba60603d7fc8b03d3c7fc8b03c3a7f02034d3c337fe060c9a9a3a098938f8e8d8c8782813d3c7fe0ddcdc9bf3fbd3da929a098938e8d8c3c3b7f,0xa33d357fa359417f9a38307fb14b457f8334017f8e8d8c2f0f7f0f302f7fa234247fe061357f0260027f4760477f0160017fb048447f023d347fb243357fa044377fe03f3c7f544a3d297f4e4c4b4a347f4d60347f34606159575655544e4d4c4b4a4746e0604a7f,0x8230017fa3533c7fb04a477fa3603d7f023b327f] 1 6 2097152 (.S [0x393837363534333231302f2e2221201a1806050403825957565554535251413f3d3b3a393837363534333231302f2e2926242221201e1c1a1808810207027f,0xb7b6b434b3b2b1b0aea6a4a2a1a09e9c9a989392908f8e8d8c878381018860027f0802616059575655545352514e4d4c4a49484746454443413f3d3b3a8202017f,0x242221201c18130160017f544e4d4c3f3d080702017fd4d3d2d1ae88878339027f614e4c464544433938343331302e231e0f4760477fe1d9d7d6d5d4c7c6c5c4c3b939b860027f,0xe1e054cecdccc4c3bfb9b6b5b4a2a1a01307017f544db1b0aea39e9a47387f61543f3d343332311c181312100f0e0d0c080781613f3d3938373635343332313060017f,0xc948c444c343bbb7b6363531302f2e232221100f0e0d0b0a090605044546457f463447457fb446397f464323200f0e0d0c8347397fcec8c4c3c1bbbab5b4b3ae8685840303027f,0x8839017fe054017fcbc9c8c5c4c3bab5868504037fe0c712017fa03d397faf60137f6143302f221893e0c4c3b5a21313017f534e4cb6b2b146377f55524b49b5b0afaea3a2a145367f61594f4ecb46457f,0x61595756554f4e4d4c4b433534302f2e232221200c0b0a0908060504034445447fd9d7d6d5d48834077fd3d2d1348839077fe154b8b7b6b5b3b2b1b0af0760397f38373639017f,0x36353432302f2e2924232221201e1c181312100f0e0d0c0b0a0908c359575655545352514f4e4d4c4b4a4948342f2e29130b0a09080706050403024344437f,0xe161604e4d4c4b4a4948474544af2322211c181312100f0e0d0c0b0a090806050403020143307f2e2924232221201e1305044361595756555453525137c343357f,0xdbd9d7d5d4d3d2d1cdcac7c4b4b3b2b11290108f0f8e0e8d0d8c0c8b0b8a0a89098808860685058404830382020161307fa344357fe145307fe0c7c5c461437f13af022f432f7f,0x3f3d3b3a393837363433321c1a191813100e0d0c0a0908070504030201610f7f4e4d4c4b4a4948434241403a864241403a30060b067f44434241403a06610b7fe0df61307f,0x8808070302010e0d7f60595756544d4c4a474641403f3d3b393837363433231c18130d0c89090807040302010f0e7f0d0c61317f43c2350f0a7f605f5957544d4a424140610f7f,0x70403028c605452514a494746453d3b393837363433312922211312108707048202010c0d0c7f605654524d4a4947463f3d3b393837363433221813120c0e0d7f,0x21200e0d0c077f4e4d4c46413f3b3383c7413f2e0d0308037fe04d4c474645413f3bb9352e220e0d04030c5756555452514e4d4c4a49413f3d3b2f2e2913088c0c087f,0xc5b3b208017f3d8f600c7fe0c7c5c4180c017f8f8e8d540c7fe0220e087f8d3f037fd643bf3530220d087f8d884d037fe021820d077fd7d6d5d4d2d1ce4ecd4dcc4cca4a4943bf3fbd3d35a929220c077f,0x4f4c4b49484746450144317f48b144307f5148b1a2a1a044357fc1c00e047fd7d6cc0e0c7f8f8e8d45437fcac98220077f84300e7f85300f7f104647467f363522212060077f884c037fd9d7d6d5333260087fe0c7c608017f,0xc080360347f604d4a221c1a1812100f0e0d0c030147347f5d57544db49e9d9c9a980847337f4e4c4b46347f604e4d4c47030146337f534cb4b346327f604c494645327f5b4b49b245317fb160447f,0xa148307f87220e7f8f40067fcec10d037f8f3a067f300f0c027fbb5c467fbc5d337f8b44437f8b43067fcecdcccbcac9c8c3c2c1c0ba06057fcecccbc9c8c3c0bab58605047f6159575655544e4d4c4b4a9a0f0e0d60347f,0xbe5e3f7fde41353f0d7f9a600e7f8435307fc456437f8d560c7fde8d3f0c7fdd3f353d0c7fa2590e7fe0c60e017f8d4d0c7f8f41067fba5b317fe0c610017f89230f7f8535307fc50d017fd9433523220e097f8221077f983d347f8e46437f8f390c7f333134017f8f42067fa348307f,0x8943087f8843077f883b037fc457437f8935087f0f3a027f610f5b3a7fba5b3b7fd923097f0f402e7f405f0f7fc05f5e7fc05e3e7f3b5c5b7fbb5c3c7fbe5e5d7f5cbe5d3c7fd9cf22097f8922087fd48822077fc459437fbc5d3d7fdf400e7f403a420f7f8f42417f408f410e7f8f8e410d7f,0xa3390f7f39383401600f7f343a2f7f3a60347fc73ab4302f0f61607fe061017f040535307f85350a7f8a858435097f30898435087f888235077f8161607f8a35097fc857437fd9d7d6440b7fd9d7d6d5d4d3d2d14430430b7f8b430a7f8a43097f,0x49b5a348437f4f4c4b49232148317f54524a49c5c33d3bb148307fcecdcccbcac9c830067f8630057f8530047f328430087f454443bd3635312f938882300c7f340c020160307fd4c74361347f54c3ae390f7f,0x3d3b130249307fc5b6b5b052447f5756524d4cb5b0a3a149447fc6c43bb2a3a149317f57564cc6c4b44b317f5753522348457fc452517fe1ceccc4b9b55151437fc4b551487f54d353d252d1514a48437f,0x4c2349327fb655527fb7b6a049357fe1b6b49055437fccb64b554b7f55b652357fe1ceccb9b6b5b2b052437fd6d5d4b64b437fd7575655d454d353524d4c4b4ab7b6b5a3a149437f544d4c4b4ac349307f,0x8034d337fb44e4c7f4e4d034c337fc5b4b3084c327fc44f4e7fc54d437fcdce44437f4f4e4d4c437fc34c307fc74e4c7fc7c5c44c317f4f4c3b317f4e4d4c4ab108023b307f575352457fb753467f575349467fb64b497f4d4c4b447fc44b307fc6564b7f,0xb156337f3357567f373660577fe0b3b157347fd9d7d634087f453432087fb757467f575646367fd7d63246087f8846037fd7d64633087f468833037f33ae47037f8347347f9290034d347fc44f4e7fc44e307f383736604d7f57b708034d467fe0c6b44d337f,0x8e56437f8d8c4e307fd6d4d3b7b6b5a38c4e437f59d757d656d44f4e4db7b6b54c437f594e4dc3908e8c084c307fb6b5b0908c4c447f594f4d4cb556447fc4b656317f564fc457317fb6b157457fd7cd45087f,0xd4d3d161527fe1b28c52307fd9d4d2300b7f8b30087fc392908d8c084d307fb8b7b6b08c4d357f4db7b657357f4db557447fb6b5b0a359447f59b6a24f357f59b54f447fc4b64f317fb7b64c357fb74e357fced636357fb6b58f56437f,0x8d540c7fd9cecda28c4a347fd9d7d6d5cecdcccb4aafa28f8e8d8c54347fe0b454337fb354537fb7b5a30253457fc5b3a353327fb253527fb6a2594f7f51610c7fb64f437fcf4fcab6b5a359437fc359307f100c61557fd561527f,0x564c373635570e7fb58e57437fc335574d7fd7c5c43837363592908d4d0c7f38373660547fd259577fd98e57547f3d3635302922544a7fce4d4a7f575552514e4d4ccabdb8b7b6b5b02fa9a28f8e540c7f,0x180f0e0d0c017fe0604537929082810136307fe1d4ca453837b4b092908f8e8d878201360c7f2625242322212012100c44367f3626252423222120c41210444d447fd48f8d87360c7f,0xa323212049367fd361547f534e4c490f0d54377fb5b0a2a04a367fe1595655524e4c4b4a49b9b8b78f8d070254367fb654017f3331340c7f543d373633b131301c1834017fb8b7b434b3b1310c017f,0x4a2013a92422202935297fa48121027fd3cecdcccac5bdafaea92120938f8d35027f45bd3521931330027f453530242120100f0d36027f8236077f38540f7fd9d6d5ceccb58c52367f3749237fcb49367f,0x39231e352e7fb5a322217fb5a3a221207fca22137fe0312f7fe0532f0f7f530fafb18f2f2f0c7f530f0c352f7fd3af2235137f983d017f3d9813017f4a3d221c180130137f4a1329227f3524232221a0cabd812020027f2429207f,0xcecc8c5151357f2625a42424207fe1cdcc908f8e8d45357f373531c5904545027fcea353377f0e564c7f53560f7f4e8f560d7fd38f8e8d56357fd3a3a259357f595655535152357f230f61537fa24a357f3954537f47391e2e237f,0x1b1a190f0d98183d187f983d207fa03d357f204a3d7fa04a227f22594a7fa259237f594e53237fa353397fb9530f7f90550c7f8d4e4d7f8d4d457fc54d4c7fc5904c0c7f554e4c520c7f981c137f9820017fd9b953527fd3cecc52517f525153524c39d151397f,0x9055357f01241c7f8124217fa3611b7f239be11b1b1a7f325b0f7fb25b317fe05ba626a5259e9d61317fb161457f90350c7fd54c4b7f4ccb4b4b497f0c514e7f8c4e0d7fe19b8f1a197fe19b9a8f19187f1e1d1a0e9c8d1c18611c981c187f,0x8d01370e7f3790600e7f9060267fb6b2a69a600f7fe0609081370f7f100f0e0d45377f603701360e7f908f8e8d370c7fc7231e7f4723611e7fe161c71e1d7f9d1e1c7f0c380f7f60100f61267f100f36267fe161b63626257fa526247f10554c7f,0xc74e337fce330c7f8c33017f8133107f330160107fb360327fb23260127f92129010601a7fe092901a0e7f0e1c1a7f8e1c017f811c0d7f0d37017f3346107f33c610464c467fc64c0e7f9260367f9236107f604c46360137107f810137307f604c46b090370e7f,0x23c723474e477f]) (.S [0x8c8987610f7f308fe161b0af2f9a99980f0f0e7fe1b0af99988f0e0d7fe1b0af9b9a988f8e0d0c7f61302f1b1a190f0e0d8c0c0c077f611b1a19181487e19b9a99988f8d8c0707027f,0x71418147f1409080798071819187f87190c7f180c071a197f8c871a0d7f8b302f7f19180d0c0b09071b1a7f1a19180d0c0907611b7f30610b7f0baf301b2f612f7f8b1b0f7fb0af2f9b1b9a1a991998188d610f7f,0x8b302f7f302f1b0b7f8b1b1a7f8b1a0a7f8b8a1a097f891a197f8919187f8918087f898818077f878918147f18140908079414087f])) (.X [0x3b3a373635333231302826241106050402afe060da5ad959d858d656d555d3535043bdbcbbbab7b6b5b2b1b02826241e110b0a09088707060504022f612f7f,0xd3bcb395949387838232317fe0d6d5d3bcbbb3b2949387823131307fe0d3bdbcbbbab7b6b3b2b1a8a6a49e9391878230302f7fbdb7bcbbb6bad0b52f6050433d3caf612f7f,0xb7b3b2ab949387838236357f60533d3c3b3a3938373633322b28262413110702b5949335352f7f373c3b363a2f167fe0da9f93898233327f3d373c3b363a502f177fe0d9d8d632317f,0xc544437f6047464544c343432f7f6060397fb13d387fe039387fb138367f363a2f147fb3b23d387f373b363a2f157fe0bdb9b238377fe0d6d3bdbcb9b8b3b1a49c959388838237367fe0d6d5d3bdbcbbb9b836357f,0x181716151413110f0c0a0908078293023d60027f8b8a89883d60077f613d3c3b3a2f2d171615130b0a0908070605040302e06060477fe047467fe0c746457fe0c7c645447fe0c7c644437f,0x8f8e0d0c7f613a35302a170f0e0d8c0c0c077fe1b0602f7f3b3a3d077f3c3b3a3d027fe136918c60077f611716151407611716151487b6b2a69f9e918f8c07bd02613332311f1e8207027f,0x2624231b1a19181716151413e161610f7f8218147fe161e0bdbcbbbab5b00f0e7fe1e0bcbbbab5b0aa978f0e0d7fe1e0bbbab5b0aa970d0c7f] 1 18 4194304 (.S [0x191a187f19181b1a7f1a1918611b7f9b9a999861177fe117167fe19716157fe1979615147fe197969514137f611b1a1917981818137f61181716151493e16198181313027f]) (.S [0x110f0e0b0a090806050403603d7fe1bd3dbc3cbb3bba3ab737b636b535b333b232b131ad9e9796958685848360027f61603d3c3b3a3736353332311e1716151413027f,0x3331302f1e171615110f0e0b0a09083c3b7f615a3b3ab7373635b23231302f2b1e1716110f0e0b0a0908060504033d3c7f613c3b3a373635333231302f2d1e17603d7f,0x2b1e1d1c17161514110b0908073a367fb63a3635333231301e1d1c110f0eba615a58565553353332302f171615140f0e0b0a09083a3b3a7f615a58533ab636353c3b7f,0xe13061282624231e1716151413110f0eb060503d372826242313110f0e3035307f61605a533d3c33302f13118f0f8e0e0b0a09083a357f61585655533d3c3231303a367f,0x888606858461307f0b0a0908060504b00b0a090806050435307fdad38b8a8988868584352f7f5655533db12b9e149108073b367fe0d0bdbab7b6b2b1a6a4a3979695949361307f,0x605958503d2d15141309080704030217167fdad9d08e89888785848382170a7f60161514130a61177f58565550090806050461367fe05a581716158a858435610b7f8b0b8a8961307f,0x8f3a307f96919e31261e1d16151411b1372614113136317f3736322823300b7f5a53a6a4a361357fd9d82b1f8887838216097f3b3632292827261d1c1315147f603c322b28271f141316157f,0x86170b7f3623610b7f53b03c357f53b03c367f9cd69d37367f379d9c361e7fbcbdad16137fbcaba8a7e015137fa913603d3c2d2b2928279328271314137f31070215147f565308033c377f0807030216157f918e9e3a307f,0x1615047f241c8415037f321d1c161514037f8314027fe160137f9537167fb155367f9537177f3161557f372417167f372461177fb7170b7f8b28237f2c2b873b117f3b2c2b3a117f918e873a0f7f3a610f7fbc61307f595861327f919e3b317fda8b37357fb6b2170b7f,0xb258567fb3b256377fb256367fb755367fb35a357f9e3b3a7fd537317f8e2a177f973d137f373c157f8215087f0403023c327f040561327f603d3c362661067f61553d3c17067fd036322d268617057f61321f1716057fd01f8516047f61321f15047f,0x952b167f86963c2d7fb3095a3c7f60333d097faba816027f3c96862d057f3c322d3d057fbcb7b35a3d7f2d8984023d167fda97963d0a7f0a05613d7fda8a853d177fe1973d067f06603d7f902c117f0e3a2a7f8732027fb253377fb7b253367fb653357fb358567f,0xb2a815047f8428167f84281f7f8827157f2827881f157f951f097f3259157f1632287f969584280b7f0b37287f375a0b7fda37177f841f057fd98432167f1f9632057f378532177f97320b7f591716150b0458327fb258337fd81f33097f335a097f173d3c7f28272b157f,0x43d367f843d097f891e107f1429267f9429157f560858367fb6583c7fa9a615027f1560027f9560097f8595362b7f3b36951110852b097f60d83d3b362b3c097fd8893c167f963c057f853c177f973c067f102c2b7f902c2a7f902a0e7f888337157f378332157f9537287f,0x3650167f1527267f858426067fd08536177f269736067f5017160655367fb655377fb755537f9527087f88271f7f881f077fb753327fd31f32077f8732147f9432037f261d1c147f261d941c037f271f1e1d37087f3226241d1c37037f55080356377fb756367f,0x9536047f9436317f89883b1e7f89881e077f07261e7f898436167f8936117f8911087f3611891e087f881e157f891e167f36318726147f36311d147f361e111d087f94881d037f1d9426037f361e8326157f369526047f1e8426167fb6a616057f9626247f9624037f,0x3b553a7fba55077fd5553b077f87073b147fd5943b087f883b367fba55367f94883b097f893b367fd53b3a898836077f8736147f9436087f8836157f]))) (.S [0xa223217fe117167fe19716157fe11b1a7fe19b1b1a197f991a187f1a1998871818137fe1979615147fa3a221207f232221a0872020137fe197969514137f61212018171615140f0e0d0c0193e0a1a082811313077f,0x891b0e7f60393837231b130d0c8909080702010f0e7f6039383736231b130e0d0c0a0908070201610f7f603938373630231b0f0e0d0c0a0908070201e16161177f61611b7fe12323227f,0x930d02010c077f130a0807028c60393837362221130a870702010c0d0c7f6039383722130c0a88080702010e0d7f60a3e08c8a898823231b7f6023611b7f3736230f0d7f23220e097f8c1b0e7f,0x392322210f0e0d0c087f8108027f180c08070281390160017fb9b8b7b6a1a098938c88878160027f6039383736212082603938373621201813080207027f60393837362120180c077f,0x1893138c60017f8c0c88088707810160397fb960387fe0b938377fe0b939b83837367fb637357f3736b53535307f35b03061307f8a230f7fb908017f938860077f88220e7f81180c7f87210d7fe0b9a120181307017f2322210f0d087f,0x8220c7f8822217f8821097f0922217f8c8988220a7f220c230a7f228a23097f228923087f8988230f7f8921087f8821077f8721137f0760217f9321207f0860237f9320187fa02018017f81180c7fa323a11888600c7f8c60137fa1a0980c13017f21209860017f])))⟩
noncomputable def E10 : Ct := ⟨3, 8, 42, 0x818077765d555453524f4e46454443403f3e3a39201f1e1d1c1b1a17161511100f0e0d0c0b0807060201, 0x203cc079c6000001fce3f9c6, 0x6f9f01800300007f9ec1b0036000, (.X [0x1c2a1c7f1728177f0227027f1a2a1a7f0429047f1828187f0629067f0127017f] 27 28 134217728 (.S [0x1c999c1919177f191c971728177f9728187f289828181a187f28181c1a7f1a281719189c2817191c1d1c7f]) (.X [0x841b037f27271f7f9f271e7fa79f1e1d7f03022527241d1b7fa5a7a4839e1e829f1f1d1c7f] 15 16 1024 (.S [0xf010d017f8786852727027f272982020e027f29100f7f29030d037f0329018d0d100d7f1004027f272910040e047f04290205018e270211010e100e7f8410270d0f0429020e0190270d0f86011011107f,0x18306110304037f0629067f830f047f838605047f83870f868e0585918129047f03018487a9299086910404027f070429060527027f1110027f1011810e027f0e27027f07042902060e05a7270127298127017f,0x1105047f9105027f9102017f050129027f8281290e7f110f017f118f810f0f057f0f028e0e110129057f8f8529077f8482858111067fa907067f07290511860606047f810f0e7f11810f2905110103017f1110047f810e047f0603017f]) (.X [0x8e14107f2828137f9328127fa89312117f28a81595921696149311107f] 0 2 2097152 (.S [0xb0c8a0a0a067f89a808077f89a88807067f09281516140a0807291186a89596948a0606047fa89596948aa92990869104027f281516140a0429100611820227027f8227017f2781270103017f,0xf11047f2929057fa9290f057f1106047f0429058f0f110f7f0f040614117f840414107f0f04100611940410061415147f1404100616157f151404100628167f15161410a82828097f8414067fa809087f28280c7f8c280b7f8c0b0a7f,0x6a9862929047f84290f7f]) (.X [0xc22a82828097fa809087f0b0c08057f0b0c07047f89a8858c08077f89a888848b8c07067f1a092816200a0807180b0c22860606037f9aa09885a2048a04037f040605839aa8a08a9886a20303017f,0x2302019ca79b9799821c1c1a7fa5a7a48aaa2aa384828b9c8c81a21a1a187f251a271b1924202a2321021c0122980a0b1828187f18281a27151620140a032a180ba8280c7f,0x821a017f8228067f221c1b7f0a0b0c05027f0504027f8428037f2702231c187f9799a02a187f01252723241c25271b242a9c1c1a7f] 33 34 134217728 (.S [0x190402069a280a2a04020b060c221a201a7f1a271b172a18a0252817240a2623040218980b060c2022207f1a281b17200a2a21180b060ca21726042102069c2223227f,0x1a270a2a04020b06280c7fa78a0aaa840482028b0b86068c0c28187f2322187f2827970a2a230421020b060c2220187f2a23971a1b2a23211c1719177f17992a231c191a179a1a197f,0xa6aaa3a22727027f25271b2420262322821a271b2a0204027f1a271b2a0206047f1a1b2a861a272a0402060a067f0402068a1a272a0484028206860a0b0a7f1a270a2a0402060c0b7f,0xaa98211a7f9b97aa21231a7f9b2423221a7faa22207faa26227f2120177f26231b7f9a9b97aa98231c7f1a2a22217f97201a7f1a1b20262a232225247f1a1b2420a0262a232227257f2524262322a7a59a9ba4a027027f,0x23a19a972121187f98211b7f182a177f1b2a22187f2226187f98a226207fa098a226237f9a97a0a6231b7f1720a02623211822a22a1b7f2a1c1b7f9b1c1a7f1b9b9c2a1a7faa26247fa42a1a7f9a26aa241b7f9b20aa24237f9826217f211a177f,0x97231a7f1a2321177f]) (.S [0x8a0a8b0b868c0c28167f9628157fa89615147f281516941414107f94100e7f14108e0e0e047f280e84a88a8b868c0404027f280a040b060c820227027f02a72727257fa725247fa5a724237fa525a727a42423227f,0x60a047f04068a048406860a0b0a7f0a04060c0b7f0a040b06280c7f])))))⟩
noncomputable def E11 : Ct := ⟨8, 8, 70, 0x81806d6a6968676664636261605f5e5d5c5857545352514f4e49484745444342403f3a39353231302f2e2c2b2a2928272625241f1e1d1b1a17161511100f0e0d0c0b08070602, 0x27dff19ec3bd8627dff0ece3f9c4, 0x4fdfb1fcccf9c03fdff17cc3d9c0, (.X [0x645067f0345037f4145417f] 23 24 4096 (.S [0x38d0d140d7f940d037f140d45037f03140dc54545067f4545047f4545057f450f057f0545140f7f0545030f0d941418147f84450e7f45048e0e150e7f8645107f450615107f1045060e95450e1518157f450e14159845141819187f]) (.X [0x96c2bfb1baa6b6a5b8a4a8bcb2c695b7afae1a197f1a9abb9daac0b4a9b3ab0b8b0ac2bfb1ba26a6b69f1325a5b81c9c24a4a8a1b297c695b71b2faf2eae19187f,0x9732317f442f25177fa5a41f1a7f242e261a157f918b8846461a7f251b2f1c19157f2f252e261a167f8b8a939c9b1d197f363128461c1f19167f3631292524462e26281a177fbb9dc4aac0b4a9c1b3ab1a197f,0x9738367f2928167f972a287f211f167f44251f7f969737367f969733317f3231167f] 49 54 2097152 (.X [0x313a1e0836140d1f13021c0121191746151b32297f22101a181d29a9b3110c2b0fb016120e20a03a1e26a636140d1f13251c9c242821a1191746151b9baf37327f,0x922b1d7f8a932b1e7fb0a636327f2a2b291a7f332f37367fb09ba63a327f9ca0a13a297f1aacaa110b08174646297f9d989e999c9fc6a0a12b297f2210051a181d07110c0309060b0f16120e0a042032297f,0x17462a7f9b2b207f3129267f0b462b7faf3a377f2129287f2b1d097f] 40 69 2048 (.X [0xaab433b30787910c8c098906860b8b169627a712920e8e0a8a0484b1ba9e88a6b63ebe3dbd9f139325a538b8028224a4a8a13cbc99b217971595b74646297f,0x95461a7fb1b629287f3b452c3429072b06313a363e3d3821323746287f9d9e2a297f3b452c1d342b0e04313a1e363e0d3d1f28c610909a3bbb39b945c518981d9d44c42a46297f,0x890612920e8a04140d933802823c151f1e7f1e19461f7f241a187f181d1a0b7f0b1746217f3b343aa538a43732287f0b462b7f918b88a4971f1a7f90c5981d871189860b96928a081f932499461a7f,0x171537b690c59844c487910989868bb09612920a8abf88a6a5a4979537ae3636317fb136287f450706160e043e15461f7f171f1d7f3b39b94518981d9dc42a34330c8c031f1e7f,0xb19fa8c6b73d367f103b3945181d443403090630120e043e3d38023c15ba9db19e9fa8c63a36103b39453307110c0630160e043f3a08263e3d38023c32b63a367f,0x906120e0a043a143e0d3d133c17159d223b39452a3429330c032b203a140d3802213c371d1e1d7f90c58786babebd31287fc145407f373a347f9836247fc5c1403f7f454041bf3f3f367f,0x243c32372f2e0912097f3b394544090604313a363e3d38023c372f2e1218127f103b3945440c0906120e0a043a3e3d1338023c37181d22103b45184434032b9d1d187f,0x829c953939387f90b9c5989dc48c8986b0928e84a0be82bc959b3838377f90bbb9c5989dc4b38c8986b0928e84beb882bc953737367f3b394544313a26363e3d253812097f,0xa83b367f8d461d7f98c48789868a9321951f197f0945453c7f90c5989d838986928e849c953c3b7f90b9c5989dc4838986b0928e84a0be82bc959b3b3a7f90c5989d8c8986928e84a039387f,0x2b8b8a3a3d3b45097f968a9321197f3128461d107f0645067f3e45097f101844071109060b16120e0a04311e08363e3d1f132524281746152ec54545057f450f057f0545140f7f05450f94141d147f,0x363e3d38283c32372f0610067f3b394534330604313a363e3d38023c372f15107f103b39450c060e043a363e3d3802243c3795311e361f46151d157fb0a745417f1e1f461d0e7f,0x1325243217462f2e89a2bbb9a987abba88a682bcb2b7af0909067f39181d29330c090b120a20311e261f13380228213246372f863b39452c34332b313a2610067f,0x2e453e7fa2bb3bb939ac2c9db434a929b333878cab2b8e84a0b131ba3a9e8836be3ebd3d9fb83882a828a1bc3cb232c6b73745067f22072b0b0a310826361f891f097f,0x120a2031ba3a0826361f13251c282132174615371b2f2e3d3e3d7f2210bb3b2c182907112b090b30120a313a0826363d1325b8381c282132174615371b2f453e7f,0x4453b7f10ac181d4409120e04153e3b7f1039181d4429093027120e0426381c15453c7f223b392c292b30203a2638021c2132371b2fbd22103918442907112b090b303e3d7f,0x9060b160e0a0408262517152f2e373a377fa2103945181d4429a9ab09060bb0120e0a04a03126a63e1f25389c2821a132b24615379b2faf2e3d3a7f0e043c387f0e453b7f,0x1d2933302720261c46b910184409063027120e04261c15393c397f98c4348992a597ae3a317f343aae37317fb63b377f1d3416311e1f252817462eb7103b451d443407113a377f,0x151b2f2e8e98189da9b3b096a7a09ea69fa5b8829ca1b297c695159bafae0e0e047f9010181d29330c30162792120e201e261f25381c2421321746151b2f45047f,0xaf1818157fbbb9c598a98c30b01627a784a0ba9e26a6b6bebd9f25a5b8821c9c24a4a1bc17c6b79b2faf2eae150e7f908d1d0e7f9d0e10183016271226251c24178e150e7f,0xb6bda5a4b2c6b7afae0a097f961e157f969220951e187f39290c38022197371d157f222b16201e361f21174698a290bbb9c5b4a98cab96a0baa6b6bebdb8829ca1bc979b18157f,0x8e3a21323746177f454429071109060b043a08363e3d2428213246371f177f2287918688971f167f90878646167f2920361f2146371e167f2018107f3d45127f0b0a067fa2c5a9ab868bb1a60a097f,0x2fb81844301c151b2f383e3b387f39184429093012203e38021c281b2f3d3b7fc5a6b6bea5a4b2b7afae0b0a7f8412107fb9a98c9284a682b7af100e7fbbb9bab68224bcb710047f2946177f,0x3a37287fa1c63e387fa2a9abbdc613127f222b202636132524462f2e92a2bbb9a98caba0baa682bcaf1212107f1d290e1c461b38337f332a1d7f2a381d2a293330201c2821461bb838337f,0x33261c2f9b1b1b187f443e3a7f0e0430277f270eb03039307f831f461d047f8e46187f8692939920187f8a9322167fa834317f8d461d7f262524462f2e12047f3038307f26363e3d253711087f08363e3d3717117f1504027fa53a287f,0x8c2e187f1018150c7f0639027f3736087f360b087f0c32372e7f170e047f95211f7f1f18157fa6c645397f18070c0b0e0a041c2e2f267f180c0e261caf2f372f7f28342c7f3e3d2c7f2f380c7f1309067fc63d377fa9b3a6b81c1b7f9c1b299b2f1b7f,0x443b387fbbb7443a7f9d3c397f4612107fa63c39297f0639027f869239107f909839157fba46377f8417460e7fc40239097f393c097f893c3b7f3b373a097f2920211d067fbe0b087fa83b387fc6451d7f3e2c2b7f291f077f4618157f3b38297fc5be46367fbe8dbd462c7fc62c287f,0x2625087f250b087f2946077f460a077f3612107f1746457f3609067f211f067f1f09067f89861f047f2e0a077f463e397f9636177f0c29267fa645397f460d0c7f250a077f341d187f3736077f360a077f34331d7fc58646097f89861f821746047f84be46457f3136077f8212107f101815027f,0x393c187f383c3b187f3b3a187f3237097fb709067f3710067f3715107f8929067f260e047f393c127f923c3b7f3b3a127fb609067f3610067f9036157f9d3c3b7f3b3a1d7fa13e3d7f3b38207f3231077f310a077f2524047f3b381d7fb83618157f24270e047f3e3d227f260a077f] 22 32 268435456 (.S [0x3c291d7f222b20211d7f9dbe21157f869220187f868abe9321187f222b8a20932129187f9d0c022129157f989295291e7f9e29167f968a93291f7f9320197f2921167f1921207f180a131946217f969f9529177f9d298696bec69521177f,0xbbb42b287fc598a98b928aa0be93a8a1c62b1d7fa2ab8d1d037f1883031d027f1d4615027f181d06461510027f4582100c7f8d1d0c7f101d150c7f8a22187f2221137f033c1d7f988b928a93a8c62b1d7f988a93221d7f2b291d7f,0x3e210a7f868abe210b7f988a3e212b0b7fa298928aa093c63d2b7fb40bba3e3d452b7f982b860b46457f3d2b227f98c645027f0639207f8639027f39450c027f39028c0c0d0c7f0d1d0c7f453e3d462b7f8a932b297fa98aa0be93221d7f,0x1320067f063d207f0686be463d7fa093c63d187f1806463d7f0621207f21a086bd2020127f1229207f9229137f3d22207f29203e22137fbebd93220a7f2918137fc63e3a7f3e46453a7f29203b127f92a03b187f3b34187f0a2b227f3b3429202b187f3445187f,0x933e3d7f3e46137fbdc613067f]) (.S [0x2e322e7f39330c38291c7f9732287fc4893197ae32257f2532240b7f0ba40b322425247f4407090b04313a3624323729257fa018167f203721167f98c487898b968e84a59ca42829177f29963a28323721177f,0x484a636329737257f3a3731257f390c3820187f07160e04172e257f98973a2e7fa6a53a377f16a6a59717362e7fc4898b968e0e04a636a597372e7f18160e2517ae44078c0c090b043a3637322e7f,0x373b097fb745447fb744387fc5b844397f3bc4363739097fbb09027f023912097fb982120c7f121c180c7f8736177f363d37087f3717087f983a267f3945070c0b0e043a0837267f973a257f8e8432257f878ba6971736257f878b960e8e37257f,0x8e29277f298446277f0e044639277f98a78e0e84049c39267f398c46267fb9a617b746457f9745077f261707047f45043d077fa6c6450b7f3d08077fbd08067f3d36067fa60b087f08360b7f263d36077f87868836097f4536370b7f8b3637097f093b367f,0x33b346327fc6320c7f8c8e32047f0c8c3246047f3246c637047f8e8432177f84328e37177f0e0445177f4504373a177f3a18177f1737160e7f3a38187f8e331c7f1c38337f16290e7f2918167f048c0c1c0c7f330c0e38391c7f2946187f3a389c4639187f,0x8e37337f8e33327f])) (.X [0x45c543c31898c4aac034b4c1b39103832bab0989868fb016960e8a04c2bf3abaa6b694b50d8da5b8821c9c0181a8a1bc1999b217971595b71b9baf4646297f,0xd1f2538240128213c32372f2e171a177f3b45989d40344133032b1604423f3a260d38013c32171595372f461a7f0540410f303f26141c1b2fc61090859abbb946297f,0x3f3a363d3801283c32b2372f46267f2b3a3237291c7f98969995261a7f10053b454340410711030604423f3a08360d38243c2337973b452a342933032b04313a26361a177f,0x393429332b3a36350d3d38013c3237af9085bbb9c5c398c0a9c191ab96c2bf3abab68dbda5b8bc999537b72f2f267f10053b39454344403441331109304246267f,0x9e9fa5a19997959bae2b2b297faf3d367fa59cc69b37267fb7ae3f2f7f909a983433963aa59c01999795379b32267f9085bbc5c0b4c1ab96c2bfbaa6b581bc9795322f7f322f3baf2f1b7f,0x3c999795ae372f7f85c5aab4838f948d812d2c7f85adc5838f948d81bc2c2b7f10053b2d45432c181d40344103090f0e0414350d013c15ab909ac5c3989d89968e842b297f,0x181d444034410f4214350d3d38013c15ba9ac5c3989dc49196a0c29eb6bd9fa5b89c9997c6959bae3a3a377f9abb3b39c5c398c0c19196c2ba0dbda538bc372f7f,0x181d4034410309060f0e0442140d3d01213c1795151b1c1b7f10053b4543181d2a3441330309060f16960e0a04140d3d02013c1999151b461c7fae382f7f3b4543ba433a7f,0x1518157f1090053b45c34034292b8906860f160e8e0484c23f3a26140d3dbd1c01213c324615372f1b187f1043181d0906160e0a04423d1917159b10053b4543981c1b7f,0x404106423f143d023c1b2e15107f10053b394543404111060f0e04423f3a0d3d023c23953b39451d2a3429332b0e043a260d3d25021c01213c3246372f2e18157f,0x403441032b060f16043f3a0d1c013c171b197f87898a884545067f3b45431d404112253c1b10067f86bd252e18107f3b403429332b8a3f3a262132371c197f053b394543181d15107f,0x250132372e1619167f07060345037f053b2d392c2a4041030f203f261435381c013c3246371b2fc54545047f3b452b0d25383c0e047f3b450438023c8e0e150e7f961c197f053b451b197f,0x9b3c3b7fbbbfb7ae3c3a7faa452d7fb63c3a7fc21d157f201b147f4145417f18150f7f4534350d013c3a2f7f91a314107fc5c3c21b157f1c16107f10054543404111030604423f3a0d239645342933032b043a260d19167f,0x92128a0abf3fba8808a626b69414b535a525b89c1ca424019919b23217c646a323b79b1bafae453c7f908545c598c0879189868f928a848894b89c8199973c3b7f,0x4145417f102d2c181d2a07112b09060f16120a201e0814251c1917461545057fb9b5413c7f9010859a1a2db943ac2c9818c444c040c14187079111ab2b890986068f453c7f,0x2419171523ae2e3f403f7f1a2b160a3f3a1e361f241932174623372e41407f8843077f889707067f8791969e88a59997c606057f1a3b402b3f3a26361f382432174623372f2e45417f,0x1e141f3f3a7f342d0f7f0534030f8f14940d8d01352d7f2d433c357f45413f2f7f9d1d404116429e1eb69f1f17153f377f1d2b3a1e26361f243246371b2fbf101a181d16421e361f403f7f,0xaab4aba08199950f057f0745037f8625187fa534327f43abb8b2b7413b7fc5c3c1b73b3a7f2b463c357fc512107f90989d910396929e97c6959b45067f413b3a7f04013c387f1005454041423f327f8f2014057f1d2b3f3a7f,0xabba1d1d147f9d9e45127f85c5120f7f128d19180f7fc51dab8f96bfba8d2518147f181d2a111620251c174615231b94adac9daaaba0ba8d8114140f7f05030f140d012d2b7fadac989d0f057f,0xc2bfba8da317167fc0b491abc2bfba97a316157f9196bf97a315147fabbfbab2b71f1e7fabbfba9fa1b2b71e1d7f85c51c147fa6342f7fc5c0c11b147fc5c120147f142d2c7f16180d7f3f1e1f2132379dc11d147f,0x2634017fa9a6342b7fa6c6413f7fbbc5b58dbc462b7f2831177f281736317f3128b617363f367fa041377fb7413a7f453b387fae45407fc34311087f45433a083c462f17117fa533267fb2403a7f181d44bd3d3d3a7f1c16117fc3c0b4ab17167f,0xbcb2c6ae09057f40c00a097fc5c0890a057f090a2e12057f12822e10057f9c45167fb242377f0943427f8943067f99340f7f150f0d7f104409a02f45397f10054520353241397fb94441387f45411740387f42b840377f42b8b7403a7f2e3c017f,0x142c2a7fa53a267f90c5c346177f1c1b107f1906047f841916067f9c450a7f1c1b0a7fb910057f393c057f012d2c7f8125147f0d2d2c7fc6453f7fbb423a7f9b0a097fa6453f7f8941067f95211c7f10150d7fa5ae2b1a7fa6332f7fc439097f392b3c321bae45097fc5c1aba609057f,0x9a3f177f962b297f2932167f3237167f032c2a7fab41267f41ab45267f0597451c7f85c189261c46457f0940327f2519047f0d2b297f8940067fa597ae2b1a7f9a962b197f99952b187f012c2a7f2a832c0d7f0132257fc6403f7f9845157fa6452f7fc645147f2a2129177f952a147f,0x423f1d7f341a177f9a34197f812e257f902b157f952b297f1532297f3237157f03042b297f3a1a177f9a3a197fba19187f9b403f7f2506047f9f973f1a7f9a3f197f9d993f187f983f157f262f017f9a42177f2a2129177f1732297f3a3237177f9e45207fbf19167f012b297f1706047f] 49 69 16777216 (.S [0xbab245267fa645117f451c117f2f45357fc63c117f3c3a117fba251a7fc5c346117f18191b463a7f4598999b3a267f9a91a6a5c63a177f3aa437177f261c462f117fc591c2372f177fc545913726177f262f32177f101a09b519171b46327f,0x3f9f212fae321a7f9a9732197f909d4041894299321b7f10091b45327f100939327fbab2412f7f41b2392f7f43413c2b7f3941352f7fc3c1b02f46357f10091e3cb21b452b7f2bb5bc46457f181d20c61b453a7fab0945267f,0xc6413c7fc426247f2637247fa4372e7f3a371f7f243f377fb71f177f173f1f7fa4973f1a7fa43f237fa33f177f973f327f9737217f4346257fa546297fae37327fabbaa9251a7f2b3a9f3f1a7f3f2f1a7f2646307f209e21197f89af42327f9997211a7f2b3f3a37321f7f29c2321a7f,0x944397fb944387fc32b257f253a2b7f180944267fa6b8443a7f181d443d3a7f90bbc0899b43427f1043091bc2bb1d443d9b42423a7fc2423a177fc4a53a1a7f9a973a197f993a207fc43a1f7f9f3a2b7f9f2b1e7f2b211e7f9b422f7fa644307f2b46417f,0x3ac1ba41411d7fc11d1b7fba1d187f3a26187fa618097f092b267f419d411b1d321d7fb21d107f322b107f9b412b7f10091b432b7fab9b43407fc3403b7f9d41097f8941397f]) (.S [0xae2b177f15452f7f1706037f1707037f070604382f2e45177f1606037f4609057f06042e45167f8916171546457fc589463c7f46413c7f1546337f1746387fc6413b7fbbb846407f3332167f33382832177f34321c7fbbc0c1b316b81c28bc1746327f,0x1214629157f2a28267fa628177f343304012f29257fa5ae2b167f33032b01469529167f2ab434330396848d0da59c0128219529177f292b26252832177f34a98d32952f177f042f38177f9083821c057f1c46057f,0x972a267fa69c972a157f9733217f33b346217fb3c621157f2a34332625382f2e812a2b161c170103017f2a2b01832a1c030d037f3303012f8d102a338e84821c01462f0d150d7f2a330d021c29157f,0x12f0d7f2e38017fae38337f1734017f348425177f332b3801aeab812e2e257fab8481ae25167f3416011715ae33257f0da501332f7f160d1546337fb4968197c69515af33267f340d012a177fb4348d812a1c7f3433012a267f,0x972b017f170d017f17100d7f171c107f9c10027f1c15027f82150e7f100e1c15027f1504027f1525047f012e2b7f]))) (.S [0xbd3d45437fc543427f43423e3dc54545417fc145407f4543c242423f7fc5c1403f7f45404142bf3f3f377f45453c7fbc453b7fc5bc3b3a7f3b45433e3d3cbac5c3bebd3a3a377f45433f3a3e3db7c5c3bf3737327f,0x3abd3a3d3e3d7f3a3d453e7fba3abe3e45437f])))⟩
noncomputable def E12 : Ct := ⟨18, 18, 51, 0x95946e6d6b6a69686765646362615f5b5a595857554c4b4a494846363534333231302f2d2c2a29272622201f1d1c1311100e0d, 0x6fbe8fa01f40007fb6c5b00b6000, 0x3fc3fffe000001fc63ffce, (.X [0x3132317f2f322f7f1533157f1833187f] 3 8 4 (.X [0x5312f7f820a097f3232047f292e30057fadb0b1b205047f32292f272d20312c30822e2b2609047f] 13 17 64 (.X [0x87100e7faeafadb2830a097fa8aeadb1b283880f0e7f32010f2f252d20312c1f2e2b0526030e097f09893201292f2708250787142d15312c8c0282062a2e2804842b052603120e7f,0x292e0f7f2f310f7f860f087f8c14127f84100f7f0f0a03017f8c8915127f878284140e7f878284150e7f8782840f097fafb28682100e7f] 45 46 4096 (.X [0x251714123320151e1a1b191d2623ac09010f2925140e0a1233151e19101d0405232c2e2c7f010f1827212517140a33ad2015ac2c1e1b1906102aab2b05262f2e7f,0x2f17142433152e23211b7f0f18292f0717140e332d150c1e1a1b101d2e2b27217f0f182f211714332d20150c1e1a1b101d2b2c277f979498b3a0a6a72c18292721ac2e2c7f,0xb3150c101f197f0f07141233150c1910251f7f0f141233150c19101fa5252c257f292318107f06012e2b7f97981d1b7fb39a24217fb398a029277f98b39a23217f9e9d33331b7f98b3a0959aa62f2c7f1829211b7f,0x2e18157f1d19147f241f157f901e197fa02a277f2d2f067f2d2e017f1833187f1533157f320f180717140e0a122d20150c021a10221c042b0526b33333197f1e1b187f949529257f1e1d19157f8f9495231f7f071412331f197f] 31 37 2097152 (.S [0xb110b7f320803110d7f32080b0d0391320b1113117f32110b931315137f8232077f020c077f07028c0c120c7f12140c7f120c15147f1314120c95131533157f93139515331a7f133315201a7f1333b315951a9a26207f,0x2b23232037f8332087f32030d087f3232017f3206017f32010b3201068b0b067f]) (.X [0x829a86069084852d2d2b7f0e0c32042d2b0932012f070e122d0c02062e2804ab89b28f948e8a929590a884852b2b267f89b28faf8e8aadac8c90a2ae842bab8526207f,0x948e8a92958c829084852e2d7f89b2818f98879492b3a0958c829a8690a88485a62f2d7f2e2f2d012f21061d2ead89b281018f98af2fa18797948e8a92a0958c2d2b7f,0x322b1a7f04052c277f272c2e057f29272f047f0405322e7f0c0e072d287f98a09aa62f2b7f090402012f2c7f1510180e170a2e2c7fa7a1ac9bae040532322f7f8f9897948ab3959085a6a82e2b7f8f9887972e2d7f,0xa80f0e7f052f297fb3a0959a9c24227f242a227fa0a22a287fa22a297f282f2a7f2f2a2e287f8f94b3959a9023207f2fa22a2329207f8f9894b3a09590a28529267f29a82e267f262c297f262f2a7f102b287f94922c157f878c2c017f1a2b027f,0x8f2c107f] 2 7 4 (.X [0x272107140e8a0a1233152c0c1a102e32027f18279414923395152c102b052632047f090f182f27210717140e0a12332d152c0c021a1b102e042b0526b23232037f8332087f,0xa8aba6120c7f0f140e121519108c98a7a197149492b315959e9a99869da80c0c077f81afa787acae0c027f98a9a7b395ac90aeaba605047facab09027f2d32057f2c32097f89090f182f32027f,0x1c282b262390a9afa7a1878aac9e8286aea310100f7f98a9a7a187b395ac8290aeaba6a30f0e7f8f98a7a18794b395ac82900e0c7fb28198af9794b3ad95ac8219ae120c7f,0x99869daea31515147fb281af948215127fb281a9afad86aea80f077f0fac10ab0e077fb20f8714100e027f14820e077fb28f878a8c1e828533107f878a82150f7f14150c067f292721331e1a229022107f,0x9794a492ada08c9e1e829a9b1b869d1d9caea333157f0a2c2e282b052615107f0f292721240a332d201e1a1b19101d1c282b052623958118a9afa7a1a4ac9e9b15147f,0x598292f140a122c1e1d2e051833187f872f027fb281a9adac82aea8aba614127f19150c7f1e1d1b1a7f18150f7f18100a7f23331a7f181a33217fb2a9afa7a1a4ac1aaea3331b7fb2819818a9afa7a18733157f,0x260a057f332d2c2e2b05260f0a7f290a332d2c2e282b0526140f7f0f290a332d2c2e282b052618147f922b187f120597329212332d2c1a1d2b1718320f0717140a120c1e029818177f,0x24231c7f21972d1d187f1d330c7f9897b38c1d1a7f1d9c231a7f29330f7f810f027f9a2f217f81adae0a027fb232af2f24ad2d20331a7f0f18a72721b310322f7f98a7a194b3ac9a8507027f2c2b17127f012c062e33147f852b0a7f,0xab05047f8a842b097f898f2b0e7f948e2b127f94922b157f8114027f1a2f067f2d0a057f2b100f7f060f0a7f2c32127f052e297f2c852e0a7f06140f7f331a180c7f2b100e7f0f14322e7f1007067f191d0c7f0e322c7f1407067f902f077f0a322e7f2d1d177f98b39a901e1c7f1c241e7f,0x292f2b262e057f2e0a057f2f8a2e0f7f8f2c2e147f292e107fae100f7f1a07067f050a017f0a0f017f0f14017f8f2c107f2c2e107f102f2e7f331a18077f8233187f2c190c7f29260f7f26100f7f28262b107f972d057f2d262b057f2b0a057f8a9028262b0f7f2b140f7f052b267f,0xb23233187f052f017f0c10331e7f98b38c86901e1a7f1a241e7f9a24207f242a207fa02a267f8f2a852f267fa62f207fa0062f1a7f1a332f7faf33187f2f2d187f052c277f2c0a057fac0a097f102c277f8a902c0f7f898f2c0e7f2c140f7f948e2c127f2c0e097f272c2b057f,0x28100f7f] 4 43 4294967296 (.S [0x2d33177f97ad33327fb32d077fb23287332c7fac33147f94b32c0f7f8f8794b32c0a7f8f87948a2c057f]) (.S [0x878c27107f878c8221107f2721878c2c107f2c022e107fae100f7f2e280f7f28290f7f8f2729107f2922107f2223107f21231a107f101e1a7f901e067f86100a7f8a06017f282f0f7f9027057f0a05017fa9afae0f057f29212e232c107f01292f27902e2c057f,0xb32d177f97ad33327fb2ad33027f8233217f022d217fad21077f872d187f2d33187f0727217f8782210c7f21180c7f21a11e187fb218ad8233077f87b233277fb287270c7f87ad2d9e180c7fb21887ad1e82330c7f2721332c0c7f2721332c077f])) (.S [0x119713111718177f1311179813111833187f9398189133157f33951515137f1514117f1413181714159398b3951313117f131817143315919897b311110d7f989197b30d087f98911197b38d0d08037f,0x9117139717137f]))) (.X [0x99aa9d9fae840485058332322f7f0932010f132708112507140e240a1233150c0b1e020d192a1d1f04050323af89b28f87948e8a9295318c829d8485a32f2f2e7f,0x3031307f2533152c30191f2eb109141233152c1e2a2e04053132317f13271608112533312c300d191d1f2e03b289818f93a78891a5948e8a92b395b1ac9eb08d322f7f,0x1e0d2a247f13291125141233151e192a1d1f23302e7f131107140e241233150c0b1e020d191f232a2f2a7f292c1e2a1d2e23b032131125141233152c1e192a1f050331307f,0xb3959eaa9da30d087f8f939691a1948e92b3959e8d9da308037f090f13160811140e0a1233151e0d1d040532037f130811141233150b0d031e241e7f130811141233150b2a247f,0x21141233150d1b191f2c277f132716112125141233151b192a1fac2c302c7f89019492b333958232047f0405322e7f1311141233150b1e0d191d232e297f93a9a79691a194920d087f,0x1b961616117f9e13117f13271621251433152c191f91a9afa796a1b3ac8b9eaa9daea311110d7f150e087f8105037f9d33331b7f131614123315211b7f131611141233150d1b1927217f1316112c277f,0x8bb08d999d9faea31313117f3211312c7f2a1e137f832e047f1412150405322e7f1311141215231d7f1311141233150b1e191d29237f331511087f3213111412040503312e7f1b16137f33981816189618167f,0x1fb3878c823333187fb28d15117fb28d14117fa9a791a1a5b3ac9e9b99aa9d9faea314137f29272125332c1e301b192a1d1f2e2395911515137f14150593b2a9afa7a1a5b395ac13117f,0x29af2fa727880811a121a5258707148e0e9212ac2c8c0c0b9e1eb03082020d9b1b9919aa2a9d1d9f1fae2ea323330932130825140e121531300d19b333157f,0xa7a587948e92b1ac8cb082aaae1f197f14121e1d331b7f141233217fb2af918b9e8daa15137f949221197f09322f27a1212507140e12312c0c30022a1f2e2333197f8909b232931333157f,0xaf9299aa9f27257f9391949295271f7f32b29107879492950c8cb00282aaae2c257f292f27072c0c022a2ea589b2af2f87948e92b1ac2c8cb082ae2e25251f7f89b2af271f197f,0xf0b0d05920f292f27212c0c0b1e021b2a1d2e05231214127f32292f2711122c0c0b1e020d2a1d2e2315147f992f257f1112302c7f322f27197f9391949295aa29277f2f2a271f7fb2a927257f,0x2a0c077f2507028c0c120c7f2319147f1e14127f120b9e94921e1e1d7f94929e1d1b7f0d140f7f9192aa2e2c7f1311070e120c0b02aa9492a32a2a297f2e25147fa9af9eaa9daea314117f0b120f7f0f148b123292120d7f,0x3332317f292a127f9932317f2314127f94b332127f292a117fa512027f9330057f893031057f012f2e32057fb281afb1b0ae05037f030a057faf830a087f0a860f087f81af888b860f0d7fb332087f8109037f2532027f3231257f252a027f252a07027f25020c077f,0x9223217f2a120e7f2a2329127f292127127f272c127fb233317f1227217f3029137f292a137f922f147f9329117f292e117f2a14127f922a29147f292f2e127f292f922e147f] 4 46 4294967296 (.S [0x3032137f133033327fb332147f322e147fae14127f2e2a127f2a2e23127f2a231e127f9eaaa3120b7f8b120f7f8b0f067f8f06017f810f097f0f05017f0904017f042f017f94922e057f012e842f057f]) (.S [0xb332197f9932097f191f097f1f0e097f0e251f7f191f25097f0931257f93b3319932257f89b28e25127f898e1f127f89b219127f251f2a0e7f2a120e7f25191f2f097f892599192a9f1f2f127f922f0d7f2f0f0d7f8f2f087f882f0a7f898a2f037f8f8a832f057f,0x3032137f133033327f9332197f]))) (.S [0x3395b31515147f949533187f3398b3331818177f1833971717127f98b39514127f1817143315929897b312120e7f])) (.S [0x1297121718177f1712981833187f9833157f3395b31515147fb39514127f1817143315929897b312120e7f989792b30e097f98978e0e9212b309047f]))⟩
noncomputable def E13 : Ct := ⟨3, 8, 80, 0x818077766a6968676664636261605d5c5958575655545352504f4e4d494847464544434241403f3e3d3b3a393332302f2e2a292827262524201f1e1d1c1b1a19171611100f0e0d0c0b0a080603020100, 0x7df33fde3ffee0dc7f1fec3fd4f, 0x7ffff7bddb7980ebfff1fc0ff884, (.X [0x94f097f4a4f4a7f064f067f2a502a7f084f087f184e187f2e502e7f1f501f7f344d347f154e157f254e257f024d027f264e267f034d037f2250227f] 1 4 2097152 (.X [0x444342413f3e3d3c39373634333231302f2e2a2928251d1b1a1915120b09080182504d454443424134333231302f2e2a292825231d1b1a1915120f0205027f,0x2e2d29282519120f814e39322e2825120f080102017fcfcac8c5c4c3bfbebdb434b333b232a9a59b9a9995928f898884834d027f4d02504f4e4d4b4a4948458202017f,0x134327f3332292534027f8234037f8431027f34013481a8ad03017f01344d347fbebdb3b2b408037f282515120f090883333203344d037faaaed0afa3b0b103027f50383736328132017f] 2 76 8 (.X [0x25231b15090834337f504f48413937363332302f2e2a2925231509084d347fd0b434b333b232b131b030af2fae2ead2daa2aa929a828a525a39b9a99958988844d037f,0xaf325042413a39373631302f2e2b2a27230201b2504f4b4a4945413f3e393631302e2a29251b1a1509083233327f504f4a4845413f39373632312f2e2a2934337f,0x120b09082e2a7f504e4c4b4a494837362a2926251b1a1915120b090801ae48433d342e322e7f49c13eb9b7aeaa332f7f504a493736342b2a2927251b1a1915120908322f7f,0x393634333231302f2e2a290201a50908250b4e257fcaaea9a58b89884e267f4e4a271d15120b0908a64e4a41391d0b0908262a267f4e4c4a494841343130262523152e2a7f,0x2e2e297f2a2e2950423b3a3938373631302f2e2d2c2b2a0201a9d050cdc5c2bfbebbbab9b4b3b2b1b0af2fae2e95928b89888382022925504d3f3e3d3b3aa529257f,0x4746454241403f3e3b3a3937360b090806030201aed0cfcecdcccbcac9c8c5c242bfbebb3bba3a39b7b4b3b2b131b030af9b9a9995928b89888382812e297f,0xd0cfcdcccbcac9c8b8b7b6b3b2a69d9a998b8988824141397fd0cfcdcccbcac9c8c7c6c5c2c1b3b2a69b9a9995918b89888682af392e7f392e4f4c4b4a4948ae2e297f,0x9289888382302f7fcdcac9bfbebbb6b4b3b1b0aa9b9a999592898883822f2e7f110647450b4946414f4d4c4b4a49484746454342383733321a19110b090806c141397f,0xab999288822a297f4d4ab734a31a19120803aa332f7f4d4a3faa1b1a191209080334307f4f4d4a49453f3eb63433190803ba322e7fcdcac9bfbab9b7b6b4b1aa9b9a9995302f7f,0x252e027fbfbebd3c9b9a9931037f4a2d281b1a19150804034d317fbbbaa4a382cd31307fcfcbc9c59a824242417fcccac9c895928b882a257f4f4c4b4a48450b08b3412e7fcac9c8adac2a297f,0x27122f2b7f42303b2f1a7f493eb9332e7fb89a992d2c7f3f3433322a7fb7b6084d307f3192012e257f36c3bd29257fb7ad9a992c2b7fadac9a992b2a7f3837360139297f503231232f2a7f9b9a433d32297fcf2a48362e027f,0xb348447fa5d0362a7f9ab7b69b31307f37364d317f4a453f342e7fbfbc4f4f457f3433324d457fa99ab9432e7fcfcdc99b8245447fcfcdc8c7c59b8244437f4f4d474645441a1902c3ae4343417f433daec3bd2e297f,0x2e32127f3636297f9531287f9227267f15a8282d287f2d31287fb943417fb2423a7f12a7272b277fb1502f7f333225157f2e2f4d087f888b2e267f9a9943297f9a99382d7faa9a482e7f92952a267f9a99372c7f2f362e197f81d04e2e7f84a43c317fb8b72a297fc748447f,0x993c037fbd36362e7fb9b6ae3d2f7f4645443f3e3a7f3dbab73e2f7f4f451a193f3b7fbab9b7afae3e307f403e3dbb3f307fbbbab7b6b0aeaa3f317fbfbebd3c31037f99839531307f9999caca83302f7fca832f2e7faf4a347f,0x491a0802c84848417f8b2a157f02311b7fb94b467f439d41197f9d41267f4a492e2a7f4999412e7f194d417f922c2b7f2b2f27127f922b2a7f502331197f3c383b1a7f084a41397f453f3d367f42ba4843397f4a49454319083d397fbdbe392e7f9a3c037f,0xae403e7f893c037f2f2a2e087f882e027f893c047fa333327f9b33297f9a372f7f9292c9302f7f92c92f2e7f922e267fc2b94f417f4c4b47464139362509cf4f4f4a7fcf9a8b88824a4a497fcfca9a8849487f49484f4c4b4ac848027f,0x1a43427f9a43197f814e257f193c027f993c3b7f993b2f7f99372b7f99382c7f992c127f922c2b7f12302c7f992c2b127f2b992a127f122f2b7f122e2a7f882a267f8939067f1a3c027fca31087f318930087f88302f7f9539117f9531257f8b502e7faa3f347fb7453e7fb642397fb9483d7fb73f3a7f] 8 35 503316480 (.S [0xc14c467f4b4846414f4c7fcc4ccb4bc848c14f477fcf4fcbc147467f4f4c47c6c14646437fc143397fc6b939433a7f3a44437fba443b7f3b45447fbb453a7fc847397f47ba45397fc8454f397fba463b7f3b4f467fb94f027fbb824f3c7fcf3c097f893c247f,0x4148437f4341c841484b487f48cb48414b4c4b7f]) (.S [0x82452e7fa5482a7f48a5492a7faa9a8249297f4c494b297fbdb3b2a9824b2e7f4c4b49aa4a297f4f4e4c4b45c0a99a0b824a2e7fbdaeaaa94a2f7f49c0bdb1afaeaaa94a307fca3e3d2f2e2930087f8830097f8930247f,0x2f2e2a2931087f9a084a317fb7453f7f9a49307f49484a027fb94a3d7f81504e7fb6453f7f9b45327f824f2e7fb7b6333f2a7f8b502e7f824f457fa54a2a7f294e017fd0a90b4e2e7f2a4c3f7faa4c297fbfaa4c2e7fb94a407fb9493d7f49b94b3d7f9b45337fb3b29b452e7f,0x1d1b9a1a99190b2a027f258b822a087f1b190239097f3837362a020129087fcbcac9291a958b890239087f083d397f3d322a292f087f3d3932292e087f392e3e087f3e3d322f2e2a2930087f3e3d323031087f,0xc5c2c1b2a59b9a998b89883636027fc1388b8937197f413938362e0b0150197f232a197f95392a7f82411d7fcfcbcac9c5c2c1b3ae9a998b898837027fb8b6998b502a7f2a31157fd0b93736b1a32a027f,0x37cacf4fcb4a4a387fcb4bca41b99a0b090138087fcfcbcac19a8b89888138377fcfcbcac9c5b88b89888137367fc58b89361b7fcfcbcac9c8c58b898836257f383701b6cfcbcac9c836027f,0x1a0b49427fc249417fc2b9b3b24b417f4b493348417fc148367fc14136197f9a9939387f2e37197f414c4b7fc14c097f8b42367f418b36097fc1b68b09087f894c4b7f4c09cbc2c14b4b497fcfcbc2c18b49377f8132087f4f4b49392e1a4a377f,0xcb332e7fb9ae33197f1937337fb23219017f333223197f39372e231a0199b333b21919157f33321939157f1a36327f33322a157f392a1a157f3937362a9a951a1a0b7f0b391a7f4f45321ac2b79a0b4242397f4f453949427f,0x454f4a7fcf45427fcf4fc54542377fb7421a7f9a42327f9a32197f324b427fb24b337fb34b397f])) (.X [0x4e392e2a2625221f1d1c17161514130b0a0992d0ce4eb9aeaaa6a29f9d9796828112120f7f4e2a261f1d1917161312018f810f0f037f120f03027f3992120f8802014d037f,0xa59915147fceb3b2aeaaa6a5a29f9c9a99958b14137fd0ceb3b2a69418177fd0ceb3b2a6988b17167f504e322618170b0a96881616127fceb2aeaaa6a5a29f9c9995948f8b8a13127f,0x8820167f3a3937360b0a0908ce4e4e187f8b50187f8b19137f9c994e4e157fce190f7f3433322e4d087f2e884d127fcd12027fa29f9c26187f881d127fcea68b1a147f8f4e137fcdb912037f8312017f1a19130a7f9c25157fceb3b2aeaaa615147f,0x39502a2e2212087f8821177f261712087f] 49 50 536870912 (.S [0x262e227f4e262522150b0a09082e2a7f4e2a2926251f150b0a0908ae2e322e7f4ea74e272b277f4e272f2b7f4e2b27322f7f2f2e2b2a2726221f18b24e2e2a292625221f1c18153233327f,0x322e2a291ca5254e257fce1f157f2a221f26157fb2aaa5a29f9c1c9a98969515938b0b8a0a890988084e267f4e32221f1c1a181615130b0a0908a64e1f0b0a0908262a267fb24e277f,0x1f1918082232227fb299948822221c7f32222a1c7f2a229cb2aaa294881c1c157fa29f322e7fb22e297f941f157f32221f1c082aaa4e157f9c2a257f0b18167f32960b0a4e187fb22a297f2a292e2aa9b2ae2e2929257f,0x913097f0a18167f8a18147f181f147fce8b8a19137f4e190b0a091a137f4e130b0a099a1a201a7f1814221f7f0a09081d167f160a0908201d7f1d1a19160a0908a019082021207f201908222120191408a222217f,0x816127f928816097f1689161208090a097f161209080b0a7f16120a09084e0b7f4e0b0a0819127f1208991920197f0913127f]) (.X [0x36260b0a0908b9393d397f50502b7f504e372b7f502bb74e373a377f373d3a7f3a3937bd393d3e3d7f3d393f3e7f3e3d394d3f7fbf3fbe3ebd3db9394d347f50b4cd4dbebd88083434337fcdbdb4348833327f,0x8850347f2e502e7fafae4e267f504e1817160b0a0908a62636267f342f2ed050502a7f504e0b0a0908362a7f502a26b64e260b0a090836394eb939367f] 41 42 134217728 (.S [0x2aae2e2f2e7f2f502e7faf2fae502a7fd050afae2a267f502f2e2a4e267fafaea64e257f4ea54e2f2e2529257fce4e502b7f4e25a94e2f2e292a297fd0ce4e292b2a7f]) (.S [0x816127f8816097f961612097f1612080a097f0a17167f17161209080b0a7f1716120a09084e0b7f97964e187f9897968b0b8a0a890988084e267f08a64e0b0a0908262a267f4e260b0a0908502a7faa502b7f])))) (.X [0x1716151413100e0d0c0b0a09060488c10808057f15141312100f4f0608054f4d45444315141312100f090806040385cf4f9796959493928c89888483810505027f,0x1308037f1c4e151b1409067fcebdaeaaa9a6a50b0a7fcebdaeaaa9a6a598958b0a097fcebdaeaaa9a6a59c9b989795948e8d8b8a8309087f09084f4e412e2a2926251c1b188808027f,0x8418067f8618157f8726257fc112057f4e4e0b7f8106057f4e151409047f2a254e0b077f26151408037f] 19 20 16384 (.X [0x4d41100f05030292504d411a17161005021213127f8f1a137f92891b137fc1161085828113087f4f4d1b120f080503020114137f8a18157f4f4d1a1312100f8a090806050403020115147f,0x141312100f027f141312037f8988864d4d037f4f4d1a141312100f037fcf4fcd4d454443c1411283820f057f4f4544434108060503028f4d411b1a171413080503020f124f92120f7f,0x821b147f821b0f7f8408037f8f1b147f1a8413037f0513107f9a904f127fcf178883828114097f861b097f4f0908064d037f88834d0f7f0fcd4d4d027f901b147fd0cd4f057f50cf1716131012057f141312027f4f4d170f027f] 4 7 512 (.S [0xaf503a7f502f423a7f503a372fc250374243427f50424137c350414344437f50434145447f504443414f457fc545c444c3434f057fc545c444c343c141854f087f41884f45444341080f087fc18f08057f,0x41b6c14136362a7f4136502a7faa2a502b7f362b2ad050502e7fae50397f502e41397f5039362e2ac14143417fab50377f502bb73742377f50502f7f]) (.X [0x8e0d0c7f4e0e0d8c0c0c087f8217087f064f067f2a26180b7f8b180a7f8a18177f8a88828117097f034f107f8209057f8613087f8917167f8916087fc545c444c343908684834f087fcfc5c4c397179616138c0c0986828108057f,0x8214087f9a4f147fcf14067f1b1413067f841b147f1b1410047f8410027f848210057fcf1086828113057f254e257f2a292625180b7f8b0b4e187f2a262518ce4e4e0e7f8210037fce4e0e0d7fce0d0c7f] 2 78 1024 (.S [0x11b017f811b147f9b1b8114067f144f067f9b06027f811b147f811b177f8117027f1b178114027f1b1713017f178113027f1b1304027f828114047f828114087f9408067f841b1a7f9a9493828104037f88828106037f1a94141386060402014f037f,0x30103028102017f]) (.S [0xae50397f502e41397faf503a7f502f423a7f503a2fc2504243427f50502a7f504e362a7f502ab63641367f5039362ec14143417f504241c350414344437f4345447f44434f457fc5c4c34f067f4386064f0f067f8f0606037f8f064f037f,0x264e0b7f8b26257fa6260b4e257f4ea50b2529257f250ba9292a297f2a2b297f2b502a7fabaa502f7f2f2bd050502e7f0b2a297f2a4e0b7f]))) (.X [0xbab9b2afae918783822a2a267f504d3f3d3c3b3a393632312f2e2b2a290302a6264e267f9c25157f184e187f4d3c3b3a2e261817160e0d0cce9c4e4e157fce4ebdaeaaa5251515147f,0x3b3c3d3a2a1f7f4d3d3c3b3a2e267fcdbcbbb1b0a6832f2e7f024d3c3b3d3a2f2e4d3d3c3b3a3231302f2b0302aecdbdb2aba9a595918b87832e2e2a7fd050cdbfbdbcbb2a267f,0x3e3d3c3b3a393736350403cd4d4d347fab392e7f4d4d317fa6312f7fcd4d34337fcdb433327f4d343303b232322e7f98973b267fa9b650267fcd9831307fcdb1302f7f9897963d267f9897963a267f3c4d3b2f2b7f3b3d3a2a1e7f,0x832a027f983c317f9831267faa3f3c7f03322b7f034d4e3fcd4d037f] 2 76 262144 (.S [0xba8e0e8d0d8c0c8b89888786844e187f504d221f0498d0cebdbcbbba1818177fd0cebdbbba9817167f504e3d3a1817961616127f1692bd9612120f7f16128fbd0f0f037f0f830f034d037f,0x1919127fce9c4d047f9912087f191288080c087f4d844e1c0406047f4e1c0409067f06040c097f090806048c080c0d0c7f9e1f501f7f9f50187f894e0d7f0c09080e0d7f0d0c09084e0e7f3d2e0b077f3d2e074e0b7fcdbdbcbb4e187f,0x1c1f1c7f2b50227fcd3dbc3cbb3bba3ab737ab2ba2501f7f3d1c9fd050bdbcbbbab737ab2b1f1f1e7f9e1f1d7f1f1e9d1d1d197fbda91c1c1b7fbda99c1b1a7fbda99c9b1a197f291d1c1b1a99bd19127f,0xa9a537372b7f4d3c3b3a37502b7fb7ab50227f50372ba222221f7fa21f187f372250227fbdae4e077fcd291c7fce251c7f8b25157f3d2e11077f3d07913d2e1115117f3d2e1195ce4e3d0b151c157f4e25150b9c4d3d1f1c7f,0x2a29254d3c7fbcbbaa2a4d3f7fcd4dbb3f3e7fcdbf3e3d7f4d3c3b3a2e4e257fce250b7f4e353d3b7f4d3f3e3bbdce4ebbb53d3d3a7fcd39377f4daaa93a2b7fcd4dbdb5aba9a53a377f4d3d3c3b3a39b7cd372b7f,0x292a297f2925aa392a362a7f2a29b63639367fa9a53a2e7f2925b53a3539357f36352a29b93529393a397f39352e2a29253b3a7faaa93b2b7fab3b377f3a3937352e2b2a29253c3b7f3b3a3937352e2b4d3c7f,0x2a3a397fba2a257fa53a357fba35297fa93a397fa939367fa52925a93a39362a297f]) (.S [0x2b2a2625b93d3725393a397f5039362a2926253b3a7f503d3a39362f2b2a2926253c3b7f503d3b3a39362f2b2a2926254d3c7fd050bcbbbab939b636af2fab2baa2aa6264d037f,0x2b502a7f3d3ba53a267fd03d37aba53a2a7fa63a297f2625a9503a3726292a297fd03d3b3a37ab392a7f3d2925aa50392a362a7f503d3b393a36267f502b2a26b63d3b3aa6263639503736b939367f,0xb93d2a7fbd3d2b2a7fb9abaaa6a53d3a7fbd3a377f3a3937257f3d3a39b7a537372a7f3d3a393b267fa63b367fa537297f37a53a297f2a3a377fb9b6a63b2b7f3d3baaa9a53a2b7f3d3b3a39362926502b7fbbab502f7fbdbbafab502a7f,0x263d257f3d252b267f2b39267f2ba6a5253d397f]))))⟩
noncomputable def E14 : Ct := ⟨3, 3, 92, 0x77766e6d6c62615f5e5d5c585655545352504f4e4948474645444342413f3e3d3c3b3a3938363534333231302f2e2d2c2b2a292827262524232221201f1e1d1c1b1a191817161514131211100f0e0d0c0b0a09080706050403020100, 0x7006f17dc3feff7fffffffffffff, 0xefefcfe83bf042fffffffffffffe, (.X [0x455b457f3a5c3a7f395c397f215c217f035b037f025b027f] 2 7 2097152 (.X [0x2921201f1e1d1c1211100f0d0b0a09060504835b484746454443423f3d3c3b3a34333231302f2e2d2b2a2924232221201f1e1d1c1b17160b0a09820308037f,0xadabaaa9a4a3a1a09f9e9d9c9b97969291908f8d8c8b8a8987868582845b037fdb035c5b514f4e4d4c4b4a49484746454443423f3d3c3b3a31302f2b2a8308037f,0xc5c2bfba0606057fdccecdccc9c5c4c2bfbab1928605047fdccdccc9c5c4c2bfbab1b09286850404037fdccfcecdcccbcac9c5c4c3c2bfbdbcbbbab4b3b2b1b0afae5b037f,0xba9e9d9c9b9291908f8e8d8c858483810707027f5c3d3a24232221201f1e1d1c1b1a191817161211100f0e0d0c0b0a08078245444342025b027fdccfcecdccc906057f,0x170f0e0d0c0b0a08027fdcd2ccc9c2bfbab1b0af9a99989291908f8e8d8b8a89858408077f08071e1d1c1b1a1918170f0e0d0c0b0a090805040387dcccc9c2bf07027f,0xc5c2bfba0b0a7fdcdbd2cfcecdccc9c5c4c2bfbab1928b0a097fdcdbd2cfcecdccc9c5c4c2bfbab1b092918b8a8509087fdbcfcecdccc9c5c4c2bfb2b1b0af1a191808027f,0x2f21201f1211100f0e0d05048c0c0c077f8316077fc9cccd08037f9f8c964d027fc7c8d10c037f1a19181707027fa0a29f8d964e027fa1a3a0928ea4a29f9190964f027fdcdbd2cfcecdccc90b0a7f,0xc2cccd0c037f8c964c027fdccfcecdccc9c5c4c3c2bfba0f0e7fdccecdccc9c4c3c2bfbab1928f0e0d7fdccdccc9c3c2bfbab1b092918f8e0d0c7f0d0c5c4c49423f3a31308c0c057f,0x8493f7fcf0f027f084c427f821e1a7fce0e027f821d197f0c51467fcd0d027f821c187f821b177f455b457f5c5c0f7f] 1 90 8 (.S [0x5b1e1d1c1b0fba5c5b0f3a3f3a7f5c5b3a0f423f7f5c3f3a0fc25c0f4243427f5c420f44437f5c43420f45447f5c4443420f5b457fdcc545c444c343c242bf3fba3a9e9d9c9b97875b027f,0x835b177fdb5b8317077f07975b0703171b177f5b1707039b5b071b1c1b7f5b1b071d1c7f5b1c1b071e1d7f5b1d1c1b075c1e7fdb5b875c0f7f5b1e1d1c1bdcdb9e9d9c9b8f0f5c3a5cba5c3a7f]) (.X [0x3c3b3a2a24232221201f1b03961616027f423f3a3231302f5b087fdc5c3f3d3a34333231302f2a29a424a323a121a0209f1f169291908f8d8c8b8a88870504035b027f,0x3a5c3a7f215c217f125c3a7f5b5a59584f4e4c4945423f3d3c3b3a333231302d24232221201f121110070201dc5c5c1e7fdc1e1d7fdc9e1d1c7fdc9e9d1c1b7f5c1e1d1c9b1b16493d961b167f,0x8f8c8b88868342423f7fdbd2cfcecdccc6c5c4c3c2bbb3b2a3a2a1a09f9291908b888683823f3a7f5b4f4e4d4c4a49484746454443423f333206050301ba11105c3a7f,0x824545447fdbcfcdcccac9c5bfbbbab096838244437fdbcfceccc9c5c4bfba96838243427f5b4f4e4d464544433b332d2322160702c2c6bbada9a3a2a1a09f929190423f7f,0x854f457fdccf4fce4ecd4dcc4ccbcac9c8c7c6c3c2bfbdbcbbba0b0a0605035b457f5c333130160b0a060502c5db5bcecdcccbcac9bfbcbbbab3b1b0968a858345447f,0x4a494643423f3b3a3331302d23222120160f0e0b0a06054f4e7f5c4e4d4c4b4a4947464443423f3c3b3a33312e2d242321120f0b065b4f7fbdb3b1b0968b8a864f457f,0x4a493f3a232221201f1211100f0e0d0c01cc4a160f0e0d0c0b0a0908060504034c4d4c7f4c4b49423f3a31302921201f160f0e0d0b0a090605044e4d7f5c4d4c4f4e7f,0x8070605030201493a7f3f3a33322d2b2a29232221201f16c95c5b524f4e4dba3a3332232221201f161211100f0e0d0c0b0a0908070605040302494c5ccc4c497f,0x1190108f0f8e0e8d0d8c0c8b0b8a0a8909880887078606850583030281015c3a7fdc5c5b4f4e4d4c4aa323a222a121a0209f1f161211100f0e0d0c0b0a09493a7f,0x1f11100e0d0c0a09080785050302015c127f4c49423f86423f3a31060b067f4c49423f31060f0b7f4c49423f310b065c0f7fdbdad9d8ceccc8c7c6c5c2bfbdbcbb9212915c3a7f,0x5b4f484746423f3d3331302d232221208c0c080705830302011011107f5b4f484746423f3d31211f108d0d0c09080703020112117f5b5a59484746423f3d3c225c127f,0x9050403100d7f5c4c423f31302f05040c087fdbccc2b1b0af0c077f5cdb5b4cc848c747c646423f3a31302f21201f12110807050403104847460d0c090805040390100c7f,0x8b4c067f03453d7f423d45027f5b524f4d4aa1a00b0806024c3f7f524c33322d2b2a292322212002493f7fdb4c313083110d7f4c498431302f0409047f4c31302f1105040d097f5b31302f1211100d7f,0xb1b0ada9a3a2a1a09f4d427f9048477fd9cf4fc8908347467f59584f4e48471003c6dc4646427f3332433f7f5b4f4e4da0024c3a7fab5b3f7f5b4d4c423a217f4c31120e7f3183120d7f925b0c7f3020110c7f8f4c067f,0x32f297f832f087fcc0d047f5c3a21201f120c037f811f107fa09f4d497f485b107fbc5b447fc2bfbcbaaeada4a34f447fc2bbbab3ada3a24e437f5b4e4d4b034a3b7fbba3a24a3a7fbbbaa3a24a3f7f4aada94d3f7fbfbbba4d427f,0x86423f7f863f3a7fcf1f027fc7594f7fc6584e7fbb5b437fbca44e3b7fa34b3b7faa4f3f7fa04f3a7f9f5b107f8c31127f8a49127f8b49067f03473c7f821f107fdc5b4e7fad4f4d7fdc4e4c7f4b4d2d7fa3a24e4a7fb34c437fb3b2085c3f7fb3523f7fa3a24d3a7f5b4f4e02423a7f8949117f,0xc759487fa04d4c7fd948107f858430097f89300d7f8d300c7f094c497f8987834c087f898331087fcf20027fa35b3b7fa05b117f894c047f03463b7f838220117fdb5c427fa94f2e7fae4f4e7fa44f4b7fa44b237fa34b2d7f4bae4e2d7fad4e4d7fa34f4a7fa14d4c7f898330087f0642317f,0x31302f4c427f423331302f524c7f4c423331302fd2c952520b7f52494c0b7f8b4c0a7f8b4c0f7f8f8a4c0e7f8a4c097f8e894c0d7f8d4c0c7f8342087f88423f7f8b523f7f0b493f7f8b490a7f8a8749097f8949047f8321127f82493f7f823f3a7fc5825c5b7f,0x4f034e3c7f5b4f034b3c7fbc4b3b7f584bbca4a3a24e3b7f5b4e4b034d3b7fa1a04c3a7f4cbba3a2a1a09f034d3a7f3a4e4d7f4ea04f3a7f4fa15b3a7fdb3a027f02493a7f835c467fc65c587fc658477f4759587fa15b127f8e310d7f4952077f424c337f,0x858431097f8e89310d7f8d310c7f814c077f83423a7fb1ab5b217fb05b207faf5b1f7f811f107f013d107f033d167f813d027fada4a3a09f1110035b3d7f5b2d2a292423201f1611100302014f3d7f5a59bda4a39f964f3c7fbc5b4e7f,0x85310a7f8a310e7f8a31097f] 2 21 67108864 (.S [0x291f2f027fdb822f037f3331302f42037f034c017f834c3a7f834c217f4c1120037f423a31302921201f4d037f834d3b7f834d237f834d227f3b332d23224e037f834e3c7f834e247f3c244f037f834f3d7f3d3c3b3a24232221201f16037f,0x8234337fdbb491908233317f3433b15b31312b7f922b217f215c127fb12b217f312ba1dc2121207fdca4a1201f7f5c2d2322212012119fbdad29a4a3a2811f1f037f1f5b037f9f5b2f7f919033037fdb91908231037fdb30037f,0xaf291f7faf2fa9291f027f29241f3d027f9f02017f0281a91f013d017fdad92d9182813d107f903d1f7f925b2b7fb3ad3b237fdcbb9023227f5c3b242312a2dc929022221f7fdc3d2d23921f117fbd8129037f0234247fdb34337f,0x925b2d7fdc22127fdb5b9190332d7fdbb391902d237fdb5b2d2422919023127f332d1211105c237fdbb333ad2da4a3a25c3b7fbb5c587fbb583c7f5c5a5812593c7fbc593d7fdc33327f5c33b232322f7f2424027f32af2f2f297f,0x75b497f49075c5b7fdc5b3c7fdb3c127f925b247f245c127fdba4125c3c7f5c125a3c7fbc5a3d7f245c127f5c3ca4dc922424227fa422207fa4a22220037f205b037fda3d117fdcc93da0925b117fc9a05b107f91905b337fa05b307fa45b347f]) (.S [0x8231037f88838231047f888684838231057fdc3130057fdc8832037fdc8832027faa20027fdc322aa02030027fdb328230037fdb85838230047f31302f047f2a203d027f02453d7f5c8245037f842f037f2a2016027f453231302f8216037f,0x75b497f49075c5b7fdc5b307fb05c327f32b030302a7fb02a207fdc32087f885c317fdc31067fdc31027f]))) (.X [0x2721201f1e1d1c12100f0e0d098cdcd7d5d4d3d2d0c5c4c3c2baa1a09f94939290890c0c087fdcd0bab9a1a09f9e9d9c9b1b17949392908f8e8d8c0c868408037f,0xdcbebdbcbab9b88a89888584830f0e7fdcc4bebcbab9b89e8f898884830e0d7fdcd3c3bebab9b8a8a79e9d938f8e830d0c7f395c1e1d1c0d0c5c52423e3a3938288c0c087f,0x3f3a3836352b2a21201312119010100c7f89250c7f8b86390f7f5c1e0e0a7fd08617037f395c1e0e057f8b865c5c0f7fd7d6100d087f395c1e1d0d047f3e285c271e1d0d097f5c3a3921201f1e1d1c100c037f,0x2c2b2a292521201f1e1d1c1b1a19181716dc94935c5c127f3f3a2b2a10097f3a21201310047fdc5cc8c7c6c2bfbab88312117fdcc7c6c2bfbab8b6a19211107f11105c46429010037f,0x883a397f892d287f88211e7f892c277f8a3a117f8b3e0f7fd710087f89130e7f861b087f3a5c3a7f395c397f1f205c067f8b863a127f3a2111057f0f06215c5b484746454342413f3e3d3c3b3a39383736332e2ddc5c217f] 8 23 4 (.X [0xd53437f0d54447f0d55457f0d56477f100d57487f9057097f8b17097f1f1c18047f8f8e8a5b097fd3d4dbd6d5d70d097f5b57565554534847454443423a1c178b8418097f] 7 22 4 (.X [0xc52427f0c53437f0c54447f0c55457f831b177f5048570c7fd2d3d4dbd5d70c087f5b5755545352d0503a1b8317087f] 2 22 4194304 (.S [0x1b9f1b1f201f7f1f1b21207f201f1b5c217fa1a09f5c1e7fdc1e1d7fdc9e1d1c7fdc9e9d1c1b7f5c21201f1e1d1c9bdc5ca1a09f1b1b177fdc5ca121a0209f1f9b1b17037f]) (.X [0x9f9c9850037f8685845b5b037f5c5b5045444342413a1f1e1d1c1b1817037f] 57 91 2 (.S [0x4847c64646427fdb4f4e7fdbcf4e4d7fdbcfce4d4c7f5b4f4e4dccdb5b4c4c497f5b4cc949493a7fdb45447fdbc544437fdbc5c443427f5b46454443c2dbc642423f7fdbc6c23f3a7f5b4946423fba5b493a5c3a7f,0x4fdb5b5b487f5b5b457fdb5b48477fdb47467fc7465bc648467f]) (.X [0xd050c848c747c646c54543c2c141bfbebd3dbc3c3bb939b836a5259e9d9c9b1b9a999897178f0f8e0e8d0d8b0b8a0a8909880886068505840483033a5c3a7f,0x3c251f1c1b1a18160c090804031e1d7f5b4845413d25201f1d1c1b1918160c0a09080504035c1e7fbdbcba8b861e0f7fdb3d3c39381e8e8d8c8a89888584835c0f7fdb5b5c3a7f,0x1c181b087f5b4847464544434218171608039b5b4544434241403f3d3c3b3a292618161b1c1b7f5b5045444341403d3c3b251b1a19160c08031d1c7f5b454441403d1e1d7f,0x13bedcdbd0c8c7c6c5c3c2b69e9b989794938b3e3e397f5b504847464543423f3e360604b95b5014130b0604395c397f4543423f3a397f5c5b484746454443423e391b177f,0x8418037fd0848318087f1d191c097fd01889841c087f5c1c1b037fdbd0c8c7c6c3b69b94933f3e7fdba69c9b989594933d3d3c7fdbbda69c9b98933c3b7fdbbdbca69c9b983b3a7f4543423f14be3e147f,0x5c3a3938201f1e1a067f373621861a057f851a0a7f3e39381e0b7f1a8b841e0a7f1e1a1d0a7f5c21201e1d1a19057f35208519047f8419097f198a1d097f5c5048474544434239201f1e1d1c1918047f261f18037f,0xdc9b3f397f983d1b7f5c48474645444342413f3e3d3a383736352b2625211d1c1b1a1817db95949392905b5b027f5b820216027f454443420296161b167f0f39387f8c1f1c7f3e389897390b7f,0xdbc8c5b5a6a59d9c9b989796938d8c8a8985848344437fdbc8c7c5c4c0a6a59c9b9897968c89848343427f5b504847464544434036251b1716141303c2a6a542423e7f,0x26a5259d1d1c1b9a1a981897171514138e0e8d0d8c0c8a0a890986068505840483035b457fdbb7b6b5a6a59d9c9b9a9897969594938e8d8c8a898685848345447f,0xe0d0c0a090605045b487f261c1b18151413bd1514133d413d7f3d1c1b15141345417fdc41921290108e0e8d0d5b037fdc5cc8c7c6c141be3e3db939b8b737b636b535a65b457f,0x2b2a2921201f1e1a181206054647467f5c4643423f3e3a3938362b2a21201e1a1413120d0906050448477f5c47464443423f3e3a393837362b211a15141312105b487f,0x1312423f7fdcb99b423e7fdc5c5048473f3e3a3936ab2baa2aa92921a0209f1f1b171413921246427f4342403f3a2b2a2921201f141312c65cc24240bf3f3e3a393847467f,0x9b9742397fa13f3a7f4541a63d1b7f985b177f46383a127f1b1817949347437f4740141346437f50c8c7abaaa95c3f7f3621201f1b12ba50361b123a3f3a7fb9433f7f5c504847433a393621201f1b14423f7f,0x9e50397f9844167f465c127fdc509e46397f464339187fa0503a7f9c413d7f9593483d7f98973e0b7f9136057f9035047f9448467fa09f9493463f7f9b423a7fa09f94933f217fdb5c1d7fdb1d1b7f201f1d1a7f9845167fd01f0c7f9492380b7f1b18179548447fb943427f,0x1f1e067fd0861e057f5c21201e1d057f4126251f1c037fd0831c047f201f1c851d047f041e1d7f045c1e7f845c397f3e8439187f9843167f939048157f9548147f9337147f48379347147f48473746147f9136127f36949346127fdc9e47397f94483d7f9f503f7f,0x18453d7f9845447f9844437f1846437f3ec618177f9347467f474648137f135b467f5b4837137f9337367fc8db13107f5b4835107f9035117f359336117f1b3f3e7f9b3f3a7fd01f037f9a46387fc638067f0639387f47463a201f5c067f5c5047463a3938201e067f,0xa65b257fa55b417fa63d1b7f3d29a5411b7f9b41407f1b43407f9b43427f9b423e7fa541037f0345417f8345177f9745447f9744437f9743427fdb5bc85c397f4197451b7f4540441b7f9b44437f9b43427f] 2 23 4 (.S [0x8c14127f94120f7f94920f0b7f94928f0b067f14120f0b38067f0646387f47463736067f8636057f48373635057f8a8535047f93100d7fc793900d097fc793908d09047fdc473513108e0e0d8a0a09855b047f8d89845b187fdb18037f,0x175c3e7fbe975c5b7fdb975c487fdc480e7fc80e0a7fc88e0a057fdc480e0a5b057f5b4837057f8537067f0647377fdbc897065c477fdc470d7fdc8e480c7f8d47137f8c48147f8a48357fc814137f4714931313107f]) (.S [0x2b2aa91b2929267f3d29a6bd2626187f215c057fdc5c21207fdcd0c6baaba19c9a1a86201f7f5c50463a2b21201a069fd09a841f1f1c7fa09f9a1c187f3da61b187f3d26201f1c1b98dba61818037f,0x2046057fa085461a7fa09f1f858450067f509a46067f201f3a067f463a36067f50468636057f463635057f508535047f045b357f845b187f985b267fa0462b7f0521207f8520047fa65b3d7f84201c7f2b5c467fdc5cc62b2a7fdcc6ab2a297fbd261b7f5c46a946297f,0x84501f7f501f20047fd08420057f8550467f])))) (.S [0x1b9f1b1f201f7f1f1b21207f201f1b5c217fa1a09f5c1e7fdc1e1d7fdc9e1d1c7fdc9e9d1c1b7f5c21201f1e1d1c9bdc5ca1a09f1b1b177f5c21201f1b97dc1717087f])) (.S [0xa1a09f999686841c187f5c3f3e3d3c3b3a2d2c2b2a29272625242321201f1e1d1c1b98dcdbc5c4c3c2bfbeb5b3b2b1b0adacabaaa9a7a6a519888684831818097f,0xc3c2bfbebab9aba9a19e9c9b9897201f7f5c4643423f3e3a392b21201e9fc7c6c4c3b99e9b971f1f1c7fdc5cc5c4c3c2bfbdbcbbbab3b2b1b0adacabaaa9a4a31c187f,0xc7c6beb939b7b69e9d9b99978f0f8808868505840483035c217fa49d9c23217f5b4847463736332e2d2423a1dc5cc8c7c6bebab99d9c9b9998972121207fdcc7c6c4201f7f,0x24231b1917160806031d1c7f5b4745443d3c3729241c1b181716080604031e1d7f5b48453d2a29201d1c1b19181716080504035c1e7f861e0f7fdb5b1e888584835c0f7fdbc85c217f,0x3171b177f5b48474645444342373533321817160806039b5b454443423f3b3a33322d2c2b2a2927261816061b1c1b7f5b47464544433d3c3b3733322d2ca9271d1c7f,0xa9a7a6251b187f1c181b087f881b177f5c5b484746454443423f3e3b3a391e1d1c1b1817037f080603975c5b484746454443423f3e3b3a3937352c2a2926251e1d1c06831b177f,0xc5b9b3aeadac9b833f3e7f45423f332e2d2cbedcdbc8c7c6c5c2b39e9d833e3e397f5b48474645423f3e33260605b95b33060503395c397f3ca49c2424237fbfbe3babaa1b187f,0x1d191c047f271d1918047f454443423f3b3a2d2c2b2a841c037f3f3b3a2d2c2b2a271b037f5c3f3b3a2d2c2b2a271e1d1c1b8418037f8318087f081c187f855b5b037f5c1e1d1c1b037fdbc8c7c63f3e7f,0x392b1e19057f858327047f2a29201e7f4443423f3a2b9e201d7fc5c4c3c2bfbaabaaa01d197f5c3f3a392b2a27201e1d99c5c4c3c2bfabaa2aa7271919097f898519047f271985831d047f84271c7f,0x97261c7f5c48474645444342413f3e3d3b3a37352e2d2c2b2a2927261c1b1817db5b5b027f5b820216027f0296161b167f978539067f86391e7f2b86831e057f5c4544433f392b1e1d057f5c3f19057f,0xbfbab7b6b3b1aeaba69e972a297f5c46423f3a3635333231302c2b2a271e1da9dbc7c6b7b6b5b3b2aeaca79b972929267f333231302e2d2c2b2a29a6972626187f98271d7f,0x2e2d2bacdbc8c7bab7aeaba69c97832c2c2a7fdbc8c7c6423fb7b6b53331ae2eac832a277f423f333231302e2c2b2aa72727197fdcc8c7c6c2bfbaa7a62b2a7fdcc7c6c22a297f,0x9c98978343427f5b484746454443373332251703c2a7a542423e7fdc45423f397f5c483f3aae2e2e2c7f9c3c247fb3aead9e983a217fdcc8c7c6bfba2d2c7f2d2c5c47463f3b3a3736ac2c267f,0x3a5b037fdc5cc8c7c641be3ebd3dbb3bba3ab939b737b5359c1c98189717850583035b457fdbbbbab7b59c9897858345447fdbc5bbbab59c9897858344437fdbc8c7c5c4ba43427f,0x302b2a2927261f1e1d054647467f5c46c343423f3e3b3a3932302d2b2a271e0548477f5c474643423f3e3b3a39372e2d2b055b487f1cbd3d413d7f41453d7fdc484746423f3b5b037f,0x33a3f3a7f853f397f5c48473a393303423f7fdcb99e9d423e7f5c48473f3eba3a3937b0ab2b27251f1e1d0346427f43423f3b3a3332302d2c2b2a291fc65cc242bf3f3e3a3947467f,0xae9c832d2b7f48474637362e2d1e1d1c05035c2b7faeadab055c3f7f9c3d3c7fbd3c3b7fc8c7c6c2bfb3aeadab5c3a7fc8c7bdbc833b3a7f5c3d3c3b332e2d2b1e1d18ba4847332e2d2b3f3a7f,0xa7a6463e7fdc9e9d42397fc7c6b7b3b297261b7f269727291b7f46333231302c2b291c7fc6b5a79c9b291d7f46292a1d7fb69d2a1e7f422a2b1e7f9d462b7f985b177f85462b7fbbb247437f48473b46437fc82e2d7fc8c7c6b72d2b7f,0x1835337fac48467f9d98423a7fac372d7f03473b7f4837a69c8303472d7f484737462d7faa362b7f36aca7a69c8303462b7fa630297fa7462c7fa62d2c7f9e423a7f9c5b3d7fa62c1c7fb7271b7f98421f7f9835177f9842257f9825177fa73f057f05463f7fbb48437fb35c427f,0x9d18037fc7c61c037f1e1d1c985c037f5c1e1d46037f47463b037f5c47463b48037fbb83482c7fac482e7fae482d7f832c177f2c5b487f5b481703372c7fac37367fdb972c297f5b1735297fa9352a7f35ac362a7fa7423f7fa632307f185b037fa9985b1c7f9c5b1b7f,0xa69c37327f37261c47327f47372646327fb7a69c33317fb3a69c46307f473733b2c6b7a69c3232307fb7b3a69c31277fc6b7b3b2a69c30277f46373332313042277fc2b327187f42335c187f98421e7f42271d187f981e037f,0x1c46397fb93946177fc6461c177f17261c7fb99c1746267fa6269c46337f261c37337fb337327f])))⟩
noncomputable def E15 : Ct := ⟨3, 8, 111, 0x818077766e6d6b6a6867666564636261605f5e5d5c5b5a595857565554535251504f4e4d4b4a494847464544434241403f3e3d3c3b3a393837363534333231302f2e2d2c2b2a292827262524232221201f1e1d1c1b1a191817161514131211100f0e0d0c0a09080706050403020100, 0x6dffffffeffffffffffffffff7ff, 0xffffffff9fffdefeffffffffffff, (.X [0xe6d0e7f0c6e0c7f396d397f3a6d3a7f026c027f306f307f436f437f546c547f3f6f3f7f2c6f2c7f466c467f086e087f1d6d1d7f576c577f676e677f2a6f2a7f036c037f] 1 6 2097152 (.X [0x49484746454443403e3a392a27241d1c1b1a0f0e0d0c01826f6c63615e5d5c5b49484746454443403e3a393332302f2e2a27241d1c1b1a171609080207027f,0xafb3c603027feeede9e8e3e1d7d6d5c949c848c747beb9a7a49d9c9b9a97968f8e8d8c898883816c027fd0d4026f6e6d6c696863615e5d5c5b5756555451508207027f,0x9a8e8d8c0808037f6e6d6b6766605f5e5d5c5b3b3a391e1d1c1b1a17160e0d0c09080783484703496c037f42413f3a1a16813a1a160102017faac3c0efc4b0c5b2ae03027f,0xa7610e7fe10e087f8924087fdf1b087f3e3948027f8248037fe1e00d087f9b8c55037f96876e087fe1e0df0c087fbabfc1c203017fe3e2e1e0dfd51a087fee6eebe7e6d5d0cdc8bfbebbbaadacaaa7a49e9d9b08037f] 25 26 1024 (.S [0x5d5c5b5451500803966c545150494847464544433f3e39830302161a167f6c5e5d5c5b5451494847464544431608039a5e5d5c5b545150464544433f021a1b1a7f,0x396c497f484544433e6c087feec949c848c747c646c545c444c343bf3fbe3eb939886c037f6e6c5e5d5c5bd45451d050494847464544433f3e391a82166e61605f5e9616037f,0x3a39433f7f6d65503f3e3a39c3655f49484347437fbe5f477f4645443f7f49483f3e3947447f4544433fc76e616045433f3e394748477f6e614744433f3e3949487f6e48474544433f3e6c497f,0x5150464544433f02beece1e0dfded4d1c9c8c7c6c5c444c3439a8382023e3e397f6c545150494847464544433f3e02b9396d397fb96d3a7f6dba6d3a3f3a7f83391a7fc561497fbf6d437f,0xeeece1e0dec9c8c6c5b98844437f6e6561605f5e5b545150080302c3eeece5e1e0dfde5ed45451d0c9c8c7c6c5c4b99a88838243433e7fd046453f3e7f3f3e5e54be3e397f,0x5f5e5d5c1a16080703dbeee59a83825b5b517feee5dedbbe9a838251437fc461497f546c547fded46c467fc360487f6e616049481a0347437fb9503f7f6e6160490848447fec46457feeece1dec6b98845447f,0x605f5e5b54501a0816087fd06e677fee67667feee766657f6e6766e565655b7fee9a96888783825e5e5d7feede9a96888783825d5c7f5e5450513e7feededd9a968887835c5b7f5c5b6e656160db5b027f,0xe188605f7f6e616008df5f5f5b7f6e61605f5b437fee50077fc361497fee54077f835e077f5450038750030708077fe1e0dfdedbd4c5c4876e087fde16027fbe1608027fde3e1a087f5e5b545045440702886e6116087f,0x6061437f39d0433e5054507fb95e1a7fc3be61547f9a5e167f9a965e037f5e6c037f50d4ec6c61c343be3e545e547f6c545045433e03de5043395e615e7f48476c617fecbe61087f5e54504544436e617fee8861607fee605f7f,0x505e397fd05e3e7f3e615e7fb95e437f5ebe3961437fbe61477fc7c3beb961447fc461437f61be5e437fbeb95e457f5ec761437fc3be61487f5ec8c7c4c3beb961457fc561607fc560447f4561607f61605f447fb950437fc5615e7fc45f437f43605f7f]) (.X [0xc3c1c0bfbab9b0aaa7a4a09d97968e1c1b7fefed6deb6be96968dfd5d1cdc7c4c3c0bfba3ab939b0afaaa7a6a4a0209f1f1e9d1d9c1c9690108e0e8d0d0c1b1a7f,0xe9ba8e241c7fa7a6a4966d6d1d7f6b3a201e100c1f0d1b167fefede9e8e7dfddd5d3d1cdc9c8c7c6c5c4c3c2c1c0bfbab9a6a497961d1c7fefeddfddd5d3d1cdc8c7c5c41c1b7f,0x8e6f1d7f97271b7f276d6b7f8c241a7f6968673a39277fa7391d7f0e1c167fbaa0261d7fe88d241b7f] 2 107 8 (.S [0xc6c487f6f6d484744433f3a3332302a271d0d6c497fefeeedc949c848c747c646c545c444c343c242c141c040bf3fba3ab3b2b0afaaa7a49d9c9b978e8d8c896c037f,0x1b1a0e0d0cc35f5549484347437f6f433f3a32302f2a0fc76f6e6d676160433f3a302f2a271d0f4748477f6f6d67614744433f3a32302f2a271d1c0d49487f6e0f0d6c487f,0x6d696867615d555349484645444241403332302f2a0e0d0c3a3f3a7f6e6d696867615d49484645443a3332302f1d0e0d0c436f6d6968673f3a27201d1cc3433f7f,0xc4c3c2c1c0bfb3b2b0afaaa727a6a4a09d1d9c9b9a8e8d8c6d6d3a7f6d6c67615d55534948474645444241403332302f2a272624201d1c1b1a0e0d0cba6e3f3a7f,0x8e8d8c8327271d7f6f6c6968675553494847464544434241403f3332302a2726240e0d0c6d1d7f6e6968676155530f0e0d0cedeeece9e8e7e1d5d3c9c8c7c6c56d3a7f,0x249c1c1b1a0f0d0c6d0e7f5d53464544434241403f3332302a3a1d7f6f5d53464544433f333230a7efece9e8e7dfddd5d3c9c8c7c6c5c4c3bfb3b2b09c9b9a97271d7f,0x9d8e3f277fc456487f6f454443302a201c7f1c6d207f9b6e0c7f6e6c61605f554845444327a4241a0c0d0c7f6e6c6867616045444327249b1b1a0f0c0e0d7f6f6e6c6867614544433f2f6d0e7f,0xa49d9c9b9a978e8c833030277f6f6c5d53494847464544433332303f277fef6fec6cddd3c949c848c747c646c545c44443c242c141c040b333b232302aa7a48e3f1d7f,0x68676361462f2e26241b1a170f0c0903b0ef6f6e6c67615f554948c3b2af2a241a0f033047307fef6feeece9e8e7e1dfdd5dd5d353c9c8c7c6c5c4b3b2a630277f,0x9b9a6f1d7feee8c39d9c9b9a8e6f277feca442417fecc2a441407feec8af9d9c9b8e6f307fc8b36f327f6f4544432f3f0e7fecc2c1a4403f7fa69c2a1d7f2f2e1c302a7f6f6c674948241a47327f6e6c69b069307f,0xe1c9c8c6b3aea49a32307f60550347437f302f2e2a267f2fa62a1c7fe06f487fe06f477fc448327feee8e3e2e1e0dfdb9a8c51437f6e68636261e0605f5d5b555351c848c71c1b1a036f437f339c6f1d7f,0xc6c5af6c337f6c241a49337f68561c1b0d0c0348447f600e6f2f7f67615d5345af33307f5f55472f7fa4ec45337f67615d534645b3ece7e1c9c6afaea49a3333327f6c676149c4241a48327fece732307f,0x9d9c9b8e8d8c8345447fe8dbd1c6c5ae9d9c9b8e8d8c8344437fe8dd5dd353c6c5c49d9c9b8e8d8c43277fa446427f4245247f5dd6a49c9b45037f42246c467f6e686342241c1b0d0c036c457f,0x24032e2f2e7f6e6c6867615d53452e26241c1b170f0c0903302f7f24462f7fafa446457f5d5324332e7fdbd155437fdbd1c3b0af55447f4456557fc456457f5d5bd6302f2e45037fa40e0c7fe8dbd1c6afae45447f,0x61605f5b55510c1a0c7fe9e8451a6c240c7f9b45247f6e6c69681c1b1a170e0d0c09a46e2f09242e247fee2f2e1b7f2f242e177f9b2e267f5b43302e037f6e26241b170903ae6edd5dd353262f2e7f,0x5c5503dbd55b5b517f835b557f9d331a7f9a33247f636e457fecc5b0af680c7f8d2f0f7fe363e262e161e060df5fdb5bd555d151c5af97896e0c7f2f0d8f8d0f0f0c7f5b5145302f0f8c6e6863621a0c7f,0x6c2f24176e097fe7e3e2db5bd15130af2f971789096e617feeaf978961607feee3e1af978983605f7f6e686763626160170903dfd1b0af5f5f5b7f5d5d5c7fdc5b6e6362615f5ddb5d5b7f,0x6862605f517fe868676160d15f557fdf68637fd5555f5b7f68635bd551b030625f7f6761605f5d5545e2686761df5f5b555145306263627f6762605f5b55516e637f241b97ecafa4241717097f,0xaf8d0d68677f69680de7b0af6767617fe7b0af61557f676163557fd563607f5b035d437f45c343332f5d537f534543332f03dd432f035d605d7f635d62607fc5b068627fc3af60517f6763616062557fe860d5c562517f,0x6968451b0d7f6968459c8e0e0d2f1b7f9b2f177fe9e89c9b978e8d2f247f6968241b170d6c2f7fe9af6c307fec30037f035b307fb0835b437f6c302f241b0de9ecb0afa46969687f9d45337f332f53457fe9b03068677f,0x8e2f1c7f2f1c450e7f9c8e451d7f9d1d9c451b7f9b8e450d7f0d68457f0d69687f]) (.X [0x269aef6debd1cdbbbaafaeadacaaa9a8a1a09f9e90811a1a167f6d6b4d3b3a2d2c2a2928272421201f1e1d1a100e0d0c019681168216037f514d1d9a1a1602016c037f,0xefedebe6d1cdbfbbbab9afa9201f7fefede6d1cdbfbbbab9aaa08e1f1e7f6f6d6b514d3f3b3a392f2a2921201f100e0d9ee61e1e1a7f4d271a514d2f2e2a2928279a1a167f,0x962a277fba6c1a7fec1a027f66514d0e0d0ced6d6d207faa3a207fecd11d1a037f9a03017fed24167f821a167f821a037f] 57 62 16 (.S [0x9c8e0e8d0d8c0c6d207f6f6d514d3f393a207fede7e69a968d8c883b3a7f6f6d6766653b2a27201f1e1d1c1b1a160e0d0c08ba6d6b6a676665514db92a0e0d0c083a3f3a7f,0x882a277fafaea66f307f6fb0a63030277f6f6b514d433f3a302e2d2c2aa7efd1c3bab0ae9a8e8d8c27271d7f6f514d433f3a302e2a2726240e0d0c6d1d7f663bb92da7a6219f9d6d207f,0x883a0e7fa79b3f1d7f4d3f8e3a1d7f8d1e0e7f6b211e8d8c1f0e7f1f6d0e7f9f3f207fbf261d7fa73f397fa76b3a7f4d3fa69a96882a1d7f2a3a1d7f9a96882d2c7f3f27b9396d397f6b3a211f1e200e7fad9a96882c2a7fefadaca49d2a277f,0x901a0c7f3f3a208c1f1b7fbaa09f1b0d7f6f66653b27211e1a16080d0c7f6627211e1b1a160c080e0d7f6f3b0e6d0d7fa49a96834d1d7f9d4d277f6fc3a64343277f6f514d433f277fa76b0e7f6be7e6e58d8c3a0e7f,0x6f6b514d3a2f2e2a29282010881e1a7f9a3b217f9a211f7f6b51bb3b3aa1212096108d1f0c7f3ba19a21211e7fef6f6b51bb3aa1212010881e0c7f6feb513bba3a21a0209f1f9e1e1a0c7f,0x28281a7fef291a7f2d2928a6a496882a1a7f6f6be6514d3b3a2f2d2a29201a7f6b513b3a9a200c7f3f3a8c201b7f3a9b200d7f8d201c7fbaa01c0e7f0e6d1c7f6b4d3b3a2a1e087f3a201f0d7f4d3b2a1f167feb1a107f9a100c7f,0x8663a7f6be6513b9a3a0c7fa6433f7f8c66207fa63f1b7f3f8c3a1b7f9b3a0d7f8d3a1c7f6f432a267f96882d1a7fa63f2a7fef6fd1cdc3bfafae2a297fefd1cdc3bfaeaa29287f4d2f2e28247f6f514d433f2f2a29a8efa4281a7f,0xba6b6b6a7f6b514d3aea6a6a677f6ae76767667f96884d037fa496834d1a7f883b167f886b677fe667657f3b67087febeabb67673a7f6708663b7f6be7514d883a1a7f9a963b0c7f670c653b7f67660ce5bb8c65653a7f6765bb663a7f,0x961608242a247f2a2e247f51aa272e1a7f27241aae242e2f2e7f2f302e7f1a2f2e7fa49a2f267f26432f7f27302e7fa6a49a2f2a7f512e6f277f2f2ea7276f307fd151266f437fd1c3b030af2fae2e6f2a7f886b3a7f08ebd1cd6b6a7f,0x1a510c7f9a1a8c51277f276b517fa76b0c7fd1a76b1a7f9a6b4d7feba7270c087f082d277fcd2d270c1a087f083b1a7f6b4d3b2d884d2d271a0816087f4d270824167f962d2a7f1608a44d2a247f]) (.S [0x4357567f565547436c577fd757d656d555c7c36c497fec6cd649487fd5c849477f6c57564948c74747437f52436f6c575655524947c3ecd7d6d5c9c743433f7fef6fecd7d6d5d2c9c7c3433f3a7f,0x43efc36f6f3f7fbf6f4e7f3f524e7fbf52437f6f6f407fef6f4e407f6f403fce4e524e7f3f4e55527f3fd552bf55437f524e43d5554356557fc356477f554757567f])))) (.X [0xb0a09080605040387ee6eede9e8dad9d8d7d4d3d2d1cdccbfbebab9acabaaa9a8a7a6a5a4a3a2a09f9e9d9c9b9a159491908f8e8d8c86858483810707027f,0x908f8e8d8c8b8a898685840808077f3938191c18171a0c166108076e6c6968646362615a5958574c4b493e393837272625241d1c1b1a191817160e0d0c8707027f,0x9c999896939291908e8d8b8a868583829509087feeede9e8e4e3e2dbdad9d8d1cdcccbc3bfbebab9b8b7b0afaeaaa9a8a7a6a5a09f9e9d9c9b999897959108077f,0xccc7c5c1bfbebab8b3aaa7a3a09d999794918e8b8483820a097fefede9e5e4dfdcdbdad5d2d1cecdccc7c4c3c0bfbebab9b8b4b2b1b0afaaa9a7a6a09f9d09087f,0x176e08037feee9e8e4e3e2db918d8c16097fa79da6a09ca29b8da39a8c81945e077fefede5e4e3e2dad0cfcdc7c5c1bdbab89885840b0a7fefede5e2dfdcdbd3d2d1cfcd0a097f,0x9a8c5c077f69100e0a047fb6b5b46e087f64626d380b067f6764636e08027fdad8d4d38415027f6d381d0e190a057f386d1d191c0d09047f64635b110d0c09037fdfdcdb918e8d170a7f38206d19181c08037f,0xaa5e207fac5e227fa55e0c7f831f187f863d387fad5e237f831e177f85140b7f84650b7f91180b7f820d097f8315077f82831d197f848539387f636164067f82831b177f848520197fa49a5b077f8d8a15087f8385863a387f9c9b9a5d077fdc1b077f] 7 21 4 (.X [0xee6e6c69686766656463e26261605f5e5d5c5bda5a59d85857565554535251504f4e4d4c4b494847464544434241403f3e3d3c3b3a39381a1589830816087f,0x85846e087f6e086f6c5a595857565554535251504f4e4d4c4b494847464544434241403f3e37363534333231302f2e2d2c2a29282726252406050403028808037f,0x150a090308037fefede969e868e7e6e5e1e0d7d6d5d0cfcecdccc9c7bfbebbbab9b7b6b5b4adacaaa9a8a7a6a5a4a09f9d9c9b9a9791908f8e8d8c8a89866e087f,0x302f2e2a2928272625060504836f6c64635f494847464544434241403f3e3d3c3b3a333231302f2e2d2c2a2928272625242322201f1e1d1c1b1a181708037f,0xa2a09f9e9d9c9b9a9897969593918d8c8a89868284036c676664635f5e5d5c5b5a595755545352514e4d4c494847464544434241403f3e3d3c3b3a836c037f,0xc0bfbebdb3b1b0afadaaa9a7868504037fefede4e3dedddcdbdad9d7d5d4d3d2d1cdc6c5c4c3c2c1c0bfbdbcbbbab3b2b1b0afaeadacaaa9a8a7a6a5a4a36c037f,0x4302466c027fefdad9d8d5d4d3d2d1d0cfcdcbc9c7c5c1bd0606057fefd8d5d3d2d1cfcdc9c7c6c5c1bfbdb3b0a78605047fefdad5d2d1cecdccc9c8c7c6c5c3c2c104037f,0xc6c5c4c3c1bf38b3b1b0afaeadaaa9a8181716636108027f88026e6d67645e5d5c5b3a39382322201f1e1d1c1b1a18171614131211100f0d0c08824b45446c027f,0xd2cec6c5c1c0b3b2b1ad09027f0a098249590a570903027fc7d5b4c8d6d709087f9da09c919f9b90938d8fa38c94929654027f636102636182ef645ad4d3d2d1d0cfcd4b08027f,0x404037f0c6e0c7f0408047fcdd116087fc5c607027fe4e36c617fd1cd16027fe1496c027fecd70a087fa48757037fec8761087f9b979a8c52027fd4c5c1b30a027fe0d5e1841a087fdad88a8415087f9c9f9b8d9a8a53027fecd4d309027f,0x9752097fd11a027f8b50087f8749027f466c467fdf24037f0761497f0916157f676e677f9a06057f9a05047f] 1 107 8 (.S [0x39be3e433e7fbe43397f433eb9396d397fb96d3a7f6dba6d3a3f3a7f3a433f7f3f3e3a39c33e394344437f433e3945447f44433e3946457f4544433e396c467fc646c545c444c343be3eb9396c027f]) (.X [0x6fed6de4e3e15a5957413f3ab838333231302f2e2c2a292827262524a323a222a0209f1f9e1e9d1d9c1c9b1b9a1a181716951593918d8c8a898887036c027f,0x1515027f323033077fc6b109087f4541236c0a7fafaeb3b107027f45414033322d236c097fefc6bfb1b0afaeaaa9a8871616027f6f46454443413f3d3a3331302f2e2d2a292823201f1e6c087f,0x178717167feddad8cbbfbab0afaeaaa9a8a7a6a5a09f9e9d9c9b99989716156d5a584b413f3d3a2a29282726252423201f1e1d1c1b1a191817160d04039516157f,0x39302f2e2a2928272625201f1d1c1b110e0d0c069a1a1a157fef19187fefedcdbfbab0aaa7a3a2a09d9918177fefeddad1cdbfbab5b4b0aaa9a7a6a2a09f9d9c999817167f,0xa4a2a09d918e861c1b7fefede5dcdbd5d2d1cecdccc7c4c3c0bfbebab9b5b2b1b0afacaaa9a7a6a4a2a09f9d9c918e8d1b1a7f1b1a6e6d5b514d4c433f3e3a9a1a067f,0xcbcac9c8c7c6c5c4c3c1c0bfbebab9a6a5a41d1c7fefede6e5e2dddcdbd8d6d5d3d2d1cfcecdcccac8c7c5c4c3c1c0bfbebab9b7b6b5b3b2b0adacaaa7a51c1b7f,0xc618027f8a33097f8e6f1d7f91260e7f8e261c7fa46e1a7f696867666539277fa7391d7f8e8c8d241b7fede5a0251c7fa7a6a46d6d1d7fefede9e6e5e4e3e2e1dedddbdad9d8d7d6d5d4d3d2d1d0cfcecdcc1d1c7f,0x8b3d087f] 8 109 8388608 (.X [0x6f696865634b4a433f3e3937302f2e2a29282725201e1d1c1b170a0409047f6f6968655a5958514d4c4b4a433f3e37302fae2e2a292827262597060584046e097f,0x9759047fd5d2d4d1d6d7c9cbd90c047fcec1cdd3d5d2d4bec3d1ccd6d7cbdad90469686563615a5958575655545352514e4d4c4b4a49484645434241403f3e398409047f,0x94e407f094d3f7f8c45097f0953457f0955477f0956487f0954467f0c59587f8f49047fa863047f176e677fda17047fe8e32e047f9bcb06047f584a8a59097faea8a559047f] 8 11 8388608 (.X [0xa59c5e077fded4d3c6c5b30d077f8d6c0c7fdedddc1b077f820d0c7fecdedcd4d2c5b3b2b127251d1c1b820c077f870e087f9788840e0c7fec97969588878483820d097fecae970e0d88878483820c097f,0xa75e1d7fa7a69d5e1b7f] 8 12 8192 (.S [0x5352464544403cc3d6ccc0bebcb9b843433f7fef6fecd6d4d3d2d1c6c4c3bcb83f3f3a7f6f6c56545352514f4d4c464443403f3eba3a6d3a7f3aed6d6d0e7fed0e0d7fed8e0e0d097f,0xc3c0bfbebab9b86c467f6fc6ec6cd34646457fd2d1cdccc5c0beb9b846447fc053447fbf46447fecd4d3d1cdccc6c5bfbeb9b844437fbf52437f6c56545346433a7fcdcc6f3a7f38436f6c5654c343407f,0x58564f4c3e39385152517f58514f4c433f3e393853527f6f52514d4c4443403f3e3a393854537f6f5352514d4c4443403f3e3a39386c547fefd454d353d252d151cdccc46c467f,0x406f3f7f3e3938bf6f3f4d3f7f6f5653514fb94d3a7fbe4d6f3f3e3a39cd56533eba3a4d514d7fc052437f3e4c3e7f53524fbe513f7f4f4d4c397f6f403e3a39cc534c514f4d4c3f3e3a39d1514c7f,0x4d3f397fbfbebcbab9b853437f585653514fb8403f383e387f3c3a3938be433c3a383e3f3e7fbfbebab9b84f407fef4fc3bfbebab9b853407f534f52407fd2be403f7f436f407fd3c06f447fd3c4c3c06f3f7f,0xd8d1ccbab9b856537f56b9b8513a7f56514f3a7f51bcbab938533e7fd8d6cc4cbe3ebab9b8534f7f5856535138cfbebab9b84f4f3f7f4fbeb838533f7fccbfbeb9b83853407f536f407f514f4d397fb9533f7f,0xc06f4c7fc04c397f4c4053397fb9533c7fbcb953387fefc04c3a7f3a564c7fba56387f3958537fb958387f58565351387fb8513e7fb958517fd1b9b858567f]) (.X [0xdad8cac9c810047f6d3920100d047f401d1c690e09047f6d69e3e2dad9d8d7d6d5d4d3d2d14d4ccbcac8c7c6c5c3403f3e3ab72a292726201f1d1c97131211100e840d097f,0x853a397f8a3f3e7f8a4d4c7f85201d7f8a2a277fe210097fe4e326097fa6630d7f91170d7f0469657fb769097f970e097fb99d05047f85861f1c7fbecca70a097fd9d886851c047fe2d9d81c097f] 7 11 2048 (.S [0x3fba3a6d3a7f3aed6d6d0e7fc6c56f6f447fec51447f6f5152447f6f6c4443403f3a5c527f6f6c524443403fdc5c655c7fed0e0d7fed8e0d0c7f5ce56566657f6667657f66656e677fe7e6e56e0c7feeede58e0e8d0d0c087f,0xd454d353c4c3bf6c467fec6cd346457fc5bf46447fecd4c6c544437f44436c54535246454440c3c043433f7fcd6f3f7fef6fecd4d3d2d1c6c5c43f3a7fbf3a6f6c5453525146454443ba433a7f,0x3fef6f6f407fc06f527fefc0523f7fbf52517fbf6f4d7fbf4d6f3fcd4d514d7fc0bf52437f4d3fd15152517f6f51433f53527f6f5251433f54537fefc3bf54457f6f53525145433f6c547fecd4bf45447fef6c467f]) (.X [0x2909047fb6b5b468087f6d1d1b0d0c037fbfcdbaaa9f0a097fbfcdbaaaa99fa809087f6d6968e3e2e1e0dedcdbd7d6d54dc93f3ab6b5b42a2928272625201f1e1d1c1b0f0d830c087f,0x853f097f98974d097f974d087f832a087fd929097fd71b037f09281e7fc90f087fe328087f960d087f0a092a207fe1df25087fa59b610c7f9ba857087f3f2a09047f] 12 50 2113929276 (.X [0x333237f04332d7fe1d72d087f8b8a8623097fe7e1e0d7d62d238333087fe8e12d88330c7feee8e2d92d238c868433097fe92d8e8a89330d7f] 28 108 1048576 (.X [0x48474645444341403f3e373635b434333231302f2e2c2a28a727a626a525a4249c9b9a9897149313911190108f0f8e8d8c8b8a8988878606850504036d1d7f,0xafaea3a2a09f9e9c9b9a989796949391908b8a89888685848227271d7f6feeece9deda5ad959585756d555d4d353d252d151d050cf4f4ecd4dcc4c4b4a496d1d7f,0x41403f333231302f2e2d2c2a29282322201f1e141311100201a7efece4e3e2e1dddbdad9d8d7d6d5d4d3d2d1cac9c8c7c6c5c4c3b7b6b5b4b3b2b1b0271d7f,0xece7e6e1deddd7d4d3d0cfc9c6c5c2c1b9b6b3b2b1adaca4a3958e8b878682812a2a277f4e524d403f6f2a276f5e5d5b54535251504f4e4d4645444342a7271d7f,0x414fcdbfa0912d2a7f5e4145424f2d6f6d6766615e5d5754534f494645434241adeeece7ded4c9c6c2332d2d2c7fecdecdc6c5c2c1bfa38e8c8b8682ad9d2c2a7fef2a277f,0x465341454f2d277f2322201b1f1c27067f40326f2c303f3e1d1b7fa9a8a09f9e91908f6f2a7f333632356f372c303f1d1c7f33323130289c9b9a2a1d7f4d3fad675d6654574961532d2a7f,0xc3c2b6b3aea49a958c87838232307f6f6c67666561605e5d5c57565453524f4e494746454236353332312d24150702b0a6a5a48e3030277f504f4d413d3a6d0b7fa7542d7f,0x5e5d5c595756545352514b49484645444342413bb3ecdedcd4d2d1cbc9c6c4c3c2bbb1afaea49b9a9587823333327feeece8e7e6e2deddd4d3d1cbc9c6c532307f,0x4d3f3a39b3cdbfbab98e33327fcdbfbab98e322a7fafaea6a5a46f307f5e5d5453a29345327f6766605e5d565453496157464533307f6668676245336f6d69686766626160b333327f,0xa3946f2d7f3d3a6d067f6f301d1a7fa293412c7f6c0232227fb3b04f2d7fa6a535277f970e6d0e7f9b9ca643307f54494633237fb7afae53337f453f6f270e7f5754524530207f54534541271d7f6c4f01412a207fa5a49b9ca651307f,0xa45f257f86500b7f9d514d7f9c4e2c7fa55f357f9d44407f9145307f50462a207faa462c7fa24f2c7fac46457f9d433f7faa50417fa632277fcf2c2a7f9c3e277f5648361c7f45411d1c7f5547351c7f584a371c7fa5a443277f9b9c4d2a7fa5a65b307f] 1 21 8 (.S [0xa5a496956f2a7f1615aaef6faf2a2a297faea92a287fa52f287fef6fb0aa2aa72726257fa59526247f6f302f2a2926a82828247f6f302f2e2a28272625a4952424167f2a28262496a6a4241616027f,0xa62624157f2f26242e157f2f2824952e167fa52e2826252416ae262416152e2f2e7f2e1530267f2e282625241615302f7f2f2e2826252416156f307fa6a5a430277fa7302a7fb030af2fae2ea8a66f2a7f,0x252f287fa52f267fa62f287fa628167fa828262f167f962f247f2f9626247faf24157f]) (.X [0xbe6c1b7f826d1b7fecd4821d157f9846167fecd4d3c6c5b3821c157f251d1c1b157f6decd4d3c6c5b3b2b19582811b077f25241c1b1a1716077f8749027fef4b49c6b1aea8272625241d1c1b1a178716027f,0xec6d077f] 7 20 67108864 (.X [0xc99728167f96281e7f8584200a7f838923157f3a23201f0a7f3f2a29201f177fe1978a86851f097f3a201f1e097f9689841e087f8b8a868441087f8a89858414087f4fc94198148b8623087f3d23201e8a89848315087f,0x414f0b067f8b4f087f8b3d237f863d1f7f853a207f8941147f983f297fa9aa18177f3f2a2928177f] 5 10 2097152 (.X [0xb413d7f0b4d417fc86d557fc96d5a7f9159067fc5cbd10e067fc7d9dad56d067fcdda066362615a59585554535251504f4d4b494745413d3a866f47453a3231302c2a272220060b067f] 8 83 196608 (.S [0x5e5d5745444354087f6f6d5dd35352d15145444341403f3e3a272013116c547f6fee6dec615e5b535146413f3ab3ada3a09f9c9b9594939291908f8d8c88848354097f,0x8b863d237fef885d237fef5d4645433dac5e237f50423dadaca3945e0c7feeecada39b948c87825e087f8d57087f464354037f6f6e6d5251503f3e3a332d231f1c1b14130d0a050454537f886f547f,0x3e3a27221f1311d16d594c3e270a06055152517f6e52504f1f1c1b0d53517fad6e5e7f145e507f8d57047f6f574645434241409c54047f876f5e7f6e515d337f6feeb3825d087fef5d5cadac6c5e7fef3d237f,0x2ba51500d3a4d3a7f504f51067f6d1d0d0a4c3e7f6d3e1dcc0d4c514c7f6f433f3e3a33302d2c27221f1c18cd6d433a333027221f1c13110d054d516f6d504f4d4c3fd1514d7f,0x8a590c7f433d85541f7f5950ada7a09f949291908f540c7fec3f2c7f6f6d33302d2c221f1c1813110d0a054d3f7fa0433a7f6c54530d09513f7fbe514d7f6f6d3323222018110e0d0a0905ba3a057f,0x6f454185570d7f615a5745418a590d7f09025b3a7f6f51433adb1c1b025b5c5b7f5c5d5b7f5d1c1b025e5c7fee908d46047f8d61097f6f6f3f7f9c5e097f4f860650147f9c9490500f7f1254507f9c9b908d3d1f7f0f54507f8d590c7f,0x1554457feeecd46f2d7f6e6c5e5d54534645444033322d2c232214080702ef3d2d23201f086f6f437f6f6e6d331c1b51437f6f431c1b5b517fad433f7f434d0d7f615a53514541590a7f534657057f,0x6d45413d85540d7f9c0650107f534541610a7f846f537fb06d3f7fa2934f147fbf6d4d7fed4d277f8b5a0a7f9c50127f23534f7f896f537fefa3938a89858453147f539154147fed53a7a0542d7f50494254107f826f5d7f8a610d7f5309513e7fdd6f5e7f,0x90460d7f5046454342413f063d1c7f6fb398823a0d7f95413d7f4946434140063d1b7f464543413f3e3a9c9b95908c3d0d7f0d5a3d7fbd5a0b7f050a513a7f5145413f3e3a530a7f8a53057f5351463f3a54057f8d6f547f,0xd36d517f9f433f7f061c1b7f1c50067f8c423d7f986d0a7fee332d276d0d7fc36c2d7f0d3f3e7f95451c7f49423d107fb38a8985826d3a7f234f067f13534f7f9f3f1c7f436d0d7fefecc6c5c1b3adac13110d0a096d3f7f02503a7fee6f337fb36f327f82500c7f,0x9b9489846f087f6feea39b43087fee43037f08036c437f6c6d437fed6d6c027f6e6f437fec401b7fa76e337f9b6f077f9b431c7f43876f1c7f9c9b876f0d7fee432d7f983a0a7fec9b95411c7f8343047f046f437fee6f097fef6f6c097f224f067fa24f137f89876f027f,0x459b41157f8d413e7f8d3e097f986f3f7f3e983f0a7f6f43983f1c7f9c8d8a853f097f3f3e9541097f0a096c417fec428641047f8441407f406c047f6c6f407fc06c447f43066f1b7fec44087fa746337f456f277fc6c5432c276f337feeec44b3a36f087f,0xbe8a89530d7f458d532d7fd4d32d047f5453c545c2429c8633047f056f1d7f856f047f6f332d43047f9f6e437f98856f1c7f6f33431c7f6f33ad2d239f9c9b84430d7f433f3ead450d7fa38d45087f8a888445157f416c0d7fec411b7f,0x6d41450a7fee46097f6d493f46187f6d6c42461c7fefed6db0a7a0462d7fedecbfada3a09c9b9890898583460d7fed4641aca3a293918e8a450d7f8d8645337f9c540d7f3f3e530a7f6d3e53097fed6c54bf530d7f,0x453f0641227f053f3a7fa23f2c7f3fa26d2c7f6d45a2938606412c7f2c42417f426c417fec420c7f856d467f8c42107f6d494246107f9b49467f3a853f187feea36d2d7fac42337fa293410d7f6d4945237fecb3421c7feec13eb33327a31d856d0a7f,0x3a2c916d0e7f89301d7f90270a7f6eed544645231c18140d096f277f068eedba0e0e057f8a271d7fefee9894908d8a8927057f27980e8a891d057f271d6d057f093e1d7f453f41137f1c6d3f7f86491b7fee6d337f893e0a7fa26d417f,0xa0066f117f6f9c3f117fbf3f110a7f6f3f863a117f913a0a7f54452d117f5446221345277fa786450e7f9c30277f8e452c7f1027067f6e3027230611107f98301d7fa3a28a3a187f3a226d187f6f6e3a2d231c9818100a6d117f45ba6d0e7f,0x43308d201c7f1c6f207f9c6f227f2345067fee49037f8349467fa08346237f4946453aa3ba9010862323227fa38622207f3a1c3f227fa23f137f6e23220d0627207fa054147f54941414137f45bf9413117f54a014130627117f27a26f117f,0xb049467fb0461c7fc6301c097f891c1b7f1b6e097f9b906e1f7fee6e1f0d7fc930187f4918096d307f6d0645307fb0860645117f1154457f9154207f6ed4200d7fc96e467fed9c988930277f2746307feeb0a746207f6e1b0d201f7f6e1f1b43207fd4c6c3201c7f,0x6493a7f8649307fba8649237fb0a38649107fb010097f49096e107f]) (.X [0xe9e83d5e0c7fd363617fc66e5e7fefd3d2d1d0cec6c5b0afaeaa61547feee9e8a7a6a59c9b9a968d8c5e087fe15e463d968354087fe85088540c7feee8e35e46a7a59d9c9b8d8c86858454097f,0x1b54507fbb633d7fa0573d7fbc63617fbcbb613d7f503d5e0d7fddd3695e7fe146087fe3e1dad9d73d087fd2ce63547fbd57467fd7a59b8446037f0354467fddd3b2685e7f] 12 89 240 (.X [0x90580d7f4b690e7fcb69597f8e4b0c7fef68d6d3d2c9c7c46e577fd86e597f8f49077f0757497feee8b9a09d87570c7f58575652514b4945590c7feeede9b9a09d918c590d7f595856555352514b4a484743905a0d7f,0x20594b7fa059577f4a485a107f] 45 109 768 (.S [0x2f2a292e1b7f88462e7f6f5b51432f2a2928247f5957241b6e287f042e297fecb31a027f6f5b2f2a2928202e0c7fecb31a077f241a6e077f5957241a6e027fae67497fef67db5749aaa9a81b900c088704826e2e7f,0xdfdbd1c3a7a625247f272625a42424077f8724027f6f5b51432f257fefaa592f7fd9d7a5a42f0c7fa443337fa4331a7fefafaa59577fd9af57027fd9290c7fefafaa57467fd746087fd929047f5b516c247fa46c1a7fa52a297fa5291b7f6f5b2e1b7f,0x6f445c527f6f5244dc5c655c7f6f5f5c5b4320e56f5b432725200c6566657f6f655b43272067667f6f66655b432720e7676c677fec672e7fef572e7f9c6f277fefdbd1c327267fefdbd1c3a726257fef25247f,0x5bd92827a525241b2a297f276f657f6e5b592928a725241c1b0c6f2a7f652a29282010ef206f6f437f6f27204351437f6f4327205b517f6f51432a29282725db255b655b7fa5655f7f6f6f447fc46f527f,0xa55b297fee29247f242f297fef24572f7fd72f1b7f6f5b59572a272010280c7fefdbaaa9906e287fdb5b2f291b7f5b5729281b7f6ea457292428247fdb592a28257fa5286e59572725241b0ca85b272829287fa96e2a7f,0x65c34343277f275b437f5b65277fdbc34365207fc3a065277f5b27206f657fe56f6e7fee6f577fe5dbd76f0c7fe5dba7200c7f6f5b202a0c7fdb5b2a257f2a59257f6faa2a590c7f6f5b20100c7f5b0c6e107fd92a1c7f1c0c6e2a7fefdbaa906e297f]) (.X [0xb5b069377fb769367f3027685e7fb068367faf672e7f686736327f676633327f2f306e667f30276e677fb2b0af682e7f69b7b5a768367f696867b5b2b0a7100e0d6e367f696766b66e337f6867b3b2b1b0af6e2e7f] 11 51 252 (.X [0xe9480d7f65b3b169307fb0692f7faf69687fe2d88431087fe9e28988310c7f483634107faf68347f90350d7f484736340d7f8de935347f686766656e2f7f316e697f6968b1af6e347feee9e8312f908d340c7f] 1 93 458752 (.X [0x302f2a6c577fecdad9cbafa7a6a557027fec5a59d34b0d027f453d3b333231226c0c7fec57d4d2d0cec5b3b2b1a20c027f6decd4cfc6c5c1b3b2b1ac811b027f2726251c1b0d0c815e027f,0xe8500c7f256c547f0d6c3c7fb31c027fa76c1b7f692f68537f958725027fb3b1690c7f27265a577fd3b2302f2768547fe8a79d540c7f2f265a2f2726da55a75a5a597fc6ec81251b7f5d4f4541331b7fefc7b0afa6da59577fd76f6c7f,0x6c6d277fec6d027fb0592f7f8e330c7f2754537fcf68507f] 36 41 61440 (.S [0x83826f257f886f307fded420157fa86f307fd72a077f1a2a207f8830157f30209a832a157f976f277fece1ded7d4a89589888430257f2025017f9b6f2a7f272095872a177f6feeece7e1d7d4c630209b9a97958784832a257f,0x8d30047f2054507fb99d33277f2754337f67615ed154307f6e6761b0a7a0542a7f306c577f6eb06c2a7f6e6761462a7f6c5446b9a79d572a7fc62a047f966f287feee7e1de6f547fd46f037fd7836f027feeded497968c8988846f257f,0x8e331d7fef57363331aa6e1d7fb188841d097f6d1d20097f961d177f17201d7fb99d1709866e207fa06e507fd020017f205e017f6d971d097f96891d087fde1d20087feede88201a7f8d8951047f51436f047f846f277f271d2a047f842a037fefa7672a7f,0xe6ddd3c56f337fef5d4f4541b9aa331b7fb3b11d1b7fd89b8631047f0446317f8446097feee76f5e7fde6f097f976f277fd9cb46319b33097f6f3327047f6f3e33978427097f6f8927087f2761087fa7612a7f396e577fd161547f8e361d7fb9331d7f,0xee9c96908d8c58097f8930197f51436f047f9c908d4a097fd9d751433f6f267f51433f3e6f1c7f58514a3ea69c19908d8c066f097f9c8d6f177fe1d7b69796898806846f6e7fe231097f5d53331d7f665d53332a7f,0xc5c1201b7f1b2a207f9b2a277f351d9b8c27087fb99d0c0857277f166f477f0d6f437f8d3e097fb0675e7fde30087f3057087f086f477f8d43047f9c51047fe94330510d7fb38d51097f51302a6f617fe130278c6f577f0d0c09067f565548473f1c7f9c3f267f,0x841d097f8d3e277fa62a277fef6fe262d858d656d555d151ca4ac848c747c343be30a6271c7f6d37301d9c908d27097f6f3532978906270c7fb959577f594bb9571d7f96351d7fd7968c1d087fe8ddcfcb201b7f,0xb33369397f69684b59377f48473e390d7f69330d59397fefed694bc7b9b7b3591d7f9735277fd94847396d0d7f8d6d097f8d8c37097fefb7b6b5b3a04b0e7fcbb30e047f8d8c37047f370e1d047f97351d7fd9cba697908d1d097f,0xaa41207f5d4f4145207f6f204b457f8d51437f8d43277f9d5d4b7fddc54b337fe89d53377f531d69377f6f276d697fe96d597f3635301d0d7fb6b5a04b377fede967669d8d6f277fcb6f597f565548473e0d7fe6e0ddd6d351c82f69337fc869397f,0x908d30097f9635177fee56cb479790351d7fe6dd56d353514743a09c9089301d7fef665dd656c848b636b53531b030a7a0691d7f60563667307fb067277f10271d7f665d53412a7fe6e0ddd6d3c86f457f,0x554847b6e9d5cbc7af908d8c883636357f47361d35167f6e58564b4836160c08b5af3535307f3506b030301c7f2069687fe9201c7f511c30207fe6e0dd6f537fefe9d156307f665d532a7fefe96056aa53307f,0x57cf68537f9d58567fcab0100d7f8c62377f8c370d7f908c580d7f625856554a48473736353006270d7fefb556367f55590d7fd559477fc7594b7fc74b357fefb548367f323130067fc76e357fee471d35087fc7366f6662605856b64b367f,0xa6431d7f514743b196581d7f9d58377f2769667fefa769367fa7362a7f36866e2a7fe66f5d7fefe960537f66605d517f6660d15d307f6e665d2a7f6f6e51302a615d7f60dd61537faf36337fe651337f90624a7fd6c869357fd15d207fa05d4f7f4f68207fd361577f,0x908d8c0c362f7faf9036307f3060367f5160567f56691d7fd6c88c69607f6951306f607fe0b66f667fef66307fef662a7f6056aa66517f5648360d7f48366f107f4836906f0d7fd1b066277fe00d6f567f666f277faa51267f9688471d7fe6a6511d7f26432a7f,0xeee9698c561d7feed61d0d7fef6f9d0d087f6e561608470d7f36550d7f1658317fef5686510d7f31d8e2b1318c8606586e587fee5551473596108c06580d7feed847367fef6ee262d85856d548c71608360d7f,0xe96e357fee6e350d7f32b1063162317fb162167f3231620c7f31e23106626e627fee968c620d7f8d62487f066f0c7f866f0d7f8c6f367f866f517fe26248107fc8100d7f624836107fef90360d7fe2160d7f8d48357f351069487f3110e9eec88c6969567f,0xc32067f3206310c7f0c69317f310c6e697f]) (.X [0x8b200a7f8a20187f9d53337f9d331b7feee832097f9da752327f9da744327f4ea7a69d89321c7f4e32311c7f9c311b7f5e5d54534f68307fe88c30257f08182a207f33322a1c7f229d2c1b7f6f32302a267f3332312c2a1b7f30a69c9b98882a257f,0x266e687f2768637f331c6e677f6867666e277f67669d9c6e327f6766b3b26e307f68b0a7a66e357feee835327fe8320c7f524e44277fa7441d7fe33a0b7fe33a4d0b7f8b4d097fe7e632037f83321b7f894d207f8920087f8c32227f8c221b7f9d4e2c7fe33a0b7f8b3a207f,0xa661277faf66337fa863277f2668617f9b67327f9c67337f336e667f636427267f6463615e54534f68277fa7a668357f] 11 98 192 (.X [0x51d1c7f851d0a7f0a271d7f6766655e0a09086e277f326e5d7fb2b0086e267fa763617f262764637fa72764617fdda727a6266e617f2f2726e46464637fe4b0af8663617f6463302f2e066c617feeeca7a682610c7fec61630c7f,0xb0632f7f2f64637f6766656e307f031d1a7fec82270c7f1c1b1d047f8928267f8926087fec82270d7f84831d087f261d8d8c27087f] 5 38 16777216 (.S [0xb224951a027f5d025e1a7fd3d2b0301a6e5e7fee5e277fa75e1b7f9b5e547fee52277fd41b047f041c1b7f9a53037f841c057fee53277fee5e54277f9a32037f53d252321a1d037fd4d353d2521c831d057f54531d27057fd454d353d28527067f,0x2753307fcf6e677f6e673027664f7fcfb0302766537fd4d2cfb030675d7fe75d1a7feee7e65d531a7fe79a53087fee4f8853277f534f9d6f277fef27267fa72726257fa526247f2625a42424157f9524027f95241a7f67665d53321a7fd31a027f,0xe567667f6766e565654e7fe54e1d7f1d524e7f524e6f1d7f9d6f307f6f4e30541d7f655452301d7f65526e307f301d6e547fd4d2b0306e537fe5d4d3d2526e677f666552e7ee6ed4d367674f7feee74f277f67e5654f9d30277f]) (.X [0x9b2e257faf63307fe328097fe330087fe3e12e087fa52e027faea824027f2f2e2825241a27027fe32f267f26302f7fe3a630277f302fae2e9a6c277fec302e8227087f8928277fe3898827067f] 1 45 8 (.S [0x1a28027f8228097f1a09a82829287f292a287f29286f2a7faa2aa929a8286f307fef302f7fefb02f2e7f1a6c027f6c281b1a7f6c282e1b7f9a28247f242e287f6f302fae2e2e177fec28a49b1b97172e027f]) (.S [0x2a6f307fef6f2a297fefaa29287f6f2a29a82863287fef302f7fa8632f7fefe3b02f2e7fae63617fef6fe1b030af2f2e027f]))) (.S [0x8d8461097f0454527f6633675e7fefecdedcdbd3d2d1cecdc5bfb333b0afae2e67547f6fe73f84540c7f6f6766655cd95452514e453d3bb0af9c9b9a8d8984610c7f61603d3b3a8d630c7f,0x1a66527feee7e6e5e15c4e3ba79a8d888483520c7fbcb366457fe7e6450c7f5c524e453b220c7fbbba9f673d7fe7221f3d0c7fb3665e7fb0afae67597f676653524e4d3c3a630d7f67302f61597fe56c677f8465617f9c61097f,0x9f653b7feee5e1a79c8d4e0c7feee552514e3f3c530d7f6e0d61537f6edcd3cebc1a613b7f611a605c7f6edc1a603b7f6edcd3ce302f1a67527feee7e5e1e03b0c7fef6edcdbd1cecdbf33b0302f66527f,0x3a201c7f514d3f3a9c200d7f0d52207f5ca7a09f52307f5cb052337f523b6e337f9b6e2e7fecc4b3332fae2e6e537fb0664e7f9f663c7fe6203c0d7f3c610d7f2f2e67537feee52f047f04522f7f6e30674e7f301a675c7f3330665c7fe59a5c0c7f9a52037f,0x67615c522f1a0c653b7f6f6c615c5b52514e4d3f3b1f08e56f5b514d3f1f6566657f6f655b514d3f1f67667f6f66655b514d3f3ae7e5676c677fec67457faf65537f27524e7f4e611c7f4d3f201c7f,0x6ce1443f3b33301a5c527f9b3a1f7f513a9b1f0c7f08521a7f6f6c52443f3330dcefbf9a5c5c0c7f5c511f520c7f6f676661dbd14e4dbf3f1f1a0c0865527f9c9b8d67617fe1ba2f673b7f0c3b3a7fbb6c657f,0x3f3ad1615165517f1c4e4d7f951a087fcdbfb066527fc46e4e7f332fbb3b4e3b7fcd674e7fa7664e7f4d3f274e0d7f1c0d614e7f443f3b271cce6e676661443b4e524e7f513f3adb67665b655b7f6c3b521a7fdb615c7fd26f5c7f,0xbf665b7f650c61517fd1615b7f6661675b7f4d67667f3f2f3a1c7f6edbcd2f1c1b1a0c673a7feee79c3a0d7f0d513f3a7fcd270d7f6f6f3f7f6f51302f271c0d4d3f7f6f433f3a302f271ccd433a302f0d4d514dd1514d7f,0x27664d7f664330277f306f277f4327efcdc3b0306f6f3f7fef6f66433f277fa73f1c7f9c3f2f7f9c2f1a7f1a332f7f336c1a7f336e6c7fb36e447f6f6f447f6f6e3352447fb3af1a157f6c332f3b1a7f9a3b3a7f3a6e1a7fee3a1b7f9b3a0c7f0c513a7fbf66657fbf65517f,0x4d6f437fefc34d277f]))) (.S [0x822e2e167f6e6d1a165e2e7f496c027fc96c547fef6e677f87241a7fef6e2e675e7f6fed302e075e1a7fef67b12e1a6e5e7fc954167f549a5e167f6f6e2ee767675e7fed5e087f6e671a1608deeeede7d4b1b0ae965e5e027f,0x25241a07022a297faa6e317f6e4931292825241a100f0c07026f2a7faa2aa929a828908f8c6f307f251a0cb0efed30302f7fefedb02f2e7f1a022e287f6f2ab1ee31312e7f6f6d31302faeb12e167f,0xaa91908f6d0e7f308eeeed0e0e0d7feeed918e0d0c7f6d2a11100e0d8cee6e6d280c1b0c7f6e6d280c251b7f6e6d1b1a0ca530292528257f4925241b1a0c08a8302407022829287f30282a297f,0xc9888728027f0c6e2a7f1a6e6d7f6e6d241a7f8228247f8224077f8c2a107fedaa6e0f7fee490f0c7f8c0f6e490c8f6e0f100f7f6e6d1a0702a42428247f8c6d107f6e0f0c11107f87281b7fee110d7f6e100f0d0c6d117fed6e1b7feeb06d0e7f,0x25301a7fa530297fb0a5291a7f1a6d307f6d30292a1a7f2a491a7fed6dc92a0c7f49302a29281a7f8c2a287fc99a8c28077f8728087f])) (.S [0x91d0e7fd9591d177f096d1d7f896d177f1d26097fed9d9159267f6d1d27177f97271c7f6d09976dd959271d91111726177fed6d9d9717261c7f6da61d970e1c097f1734277fd99789260c7f6da727261d1c34097f269789340c7f,0x116d597fed591d7f916d0e7fed0e097f]))) (.S [0x50571b7fd0bd9b8984570c7f675e5452503d9f9b610c7f615b575655545251503d590c7feedebd9b8c8957087f0859577f67615e5754d050bd3d8c88590d7f0a5a577f61595754503d978a895a0d7f,0x842f0d7f0d542f7f0c5e2f7f895f5a7fee56097f1c544d7fecd21c67547f0d5e2f7f846f577f8a5f577f1b504d7f9c670d7fe11f0d7f0d3d1f7f67615e543d8a570d7f896f547f6f5f56548d57097fdbd2675e7fecded497670c7f1f1e3d0c7fcecd67507fe7500c7f,0x4e4de55b4d6566657f655b4e4d67667f66655b524e4de7676c677fe76c0c7f975f097f975f0a7f9b66617fd56e577f1c312c7f9c311b7f6f4d3f312a111f1b7fe15b52519b111f0c7f0c2f1f7fb11b027f821b0c7f6c2f02540c7f8c2f047f,0x4d661b7f9e5b0c7f1c674d7f975b527f975b5a7f1f615b7fdb61527f9f9e97510c7f5b5197520c7f61170c67527f6f6f447fc46f527f6f5b44175c527f6f5244dc5c655c7fcd664e7f525f177fd2cd67657fce66657f555f557f5552655f5c5b5552e5655f7f,0x2528257f27251704a8282729287f28272a297f9e271f7f1f2a277f2928a71f9c1c9b1b97178e6f2a7f6d4d3f2c2a2928201f1e1c1b0eef6f6f437fc36f517f6f43201f1e17515b517f6f5143db5b655b7f,0x1f1e1c1b17cd6d201f1e170e4d514d7f6d4d200ed15155517fed918e0d0c7f51d5515556557f555157567f5655516e577fd7d6d5d16e0c7f6d550e0d8c6e0c1b0c7f0c251b7f2728177f8427257f1b0ca50428257f,0x916d0e7f978e6d0d7f9f9e9b3f1c7fbf3f8984201c7f3f206f1c7fa09f9e9c9b9789843f277f9c1c6f2c7f6dac2c27201f1e1c1b170e09046f3f7f6f6d2c27201f1e1c1b170e4d6f3f2c2720cd4d3f7f,0x176d0e7f6d0e3f177fbf17047fbf17097f6d0e09976d3f04171b177f17041e1b7f1b17049e1e1f1e7f1f201e7f1f1e89843f207f976d0d7f9b1b8d0d6d117f0e6d3f7f]))) (.S [0x2a2928a5af25251b7fafa51b0c7f6f302f2e2a272625a4afae24241a7fafae1a077fafaea4871a0c7f2f2e25241b1a8c241a070c0d0c7f241a0c070e0d7f241a0d0c076d0e7f8e6d0b7fed6d8e0e0b067f,0x6fa6a5a430277fa7302a7fa66f2a7fef27267faa26257fa630297f2f2e6f307fb030af2fae2ea5a46f2a7fef6fafaea52a297fefb0aeaa29287f29286f302a29a82828257fefa726257fefb0afa7a6256f302fa525247f,0x24ae242e2f2e7f2f30247fa42f267fa62f257f266f2f7f2e25302f7f2524a66f307fa6a56f277f])) (.S [0xaa9d6c337f9d331a7fa817027fb3ae1a027f6f2a281c1b097fefaaa81a171b027f2e2a89821b087f2a281d1b1a15027f6f2a9d1d9a33027fafaaa89f9d6c157fec302a1d8233087fec33302f2e2a1d1c1b8215087f,0x9d6c287fec2a28097fec9d1d8928027f8228177f1d1709a82829287f292a287f29281f096f2a7faa2aa929a8289f6f307fef302f7f9f6c2f7fec2f087f882f1c7f881c097fefb02f2e7f6f302fae2e2e1a7fec9d9728027f289a2e027f822e087f,0x8301d7f301d2a087f882a097f1d09086c2a7faa6c1f7faa9f6c287f]))) (.S [0xbab9b844437f6f6c5c54535246454440c3c0beb9b843433f7fef6fecdfdcd5d4d3d2d1c6c5c4c3b83f3f3a7f6f6c55545352514d46454443403fba3a6d3a7f396d397fba3ab96d1d7f,0x4d4c454443403f3e3a39386c547fef6fdcd454d353d252d151cdcc4cc5c4c3c0bfbebab9b86c467fc66c457fecd4c6c0bfbebab9b845447fcdccbeb96f3f7fecd4d3c6c5bfbe44437f,0x5152517f6f514d4c3f3e3a393853527f52bfba53437fefc3bfbebab9b853447f6f5c5552514d4c4443403f3e3a393854537fc053447fefc4c3c0bfbebab9b854457f4043387f6f5c555352516c547f,0x3a4d514d7fba5f387f5f5c555352513f7fb852437f6f5f524e4db86f4e4d43403839387f6f3e4c3e7f6f55524338b94e4d394c397f6f3e39cc4c514c7f6f3f514e7f6f4e4d4c3f3ad15f5c554e4c52517f,0xcd4d433a39386f407fcec06f447fdfdcd5d3c4c3c0406f3f7f6f55524e403e397f39be55524e3e3f3e7f5f553ebf6f3f4d3f7f5352513a7f6f55535251b9b84d3a7f6f403f3a39cd555352ba514d7f,0x5f5c555352403a7f5c55523a7fd5d23a397f5f55396f3a7fefc0ba5f387f3a384d407fb85f527fc35c517fbab9b86f4d7fdfd5b9b838524e7fdc514e7fc052437f5f5c55525138cedfdcb9b84e4e407f5f5c5553524e6f407f,0x3a52437f3a5c437f5c52533a7fba533f7f536f3f7fef533a7f53553a7f53d5d35555527f5c5f3a7f5fdc5c5c4e7f])) (.S [0x30ef6f6f2c7f6f6f327f6f6f2a7faaac6f1c7fef30057f6f3033057f9c6f2d7fef321c7fef6f322d2c2a331c7f9c85330d7f])))) (.S [0x32b131312e7f6f6f307fef302f7fefb02f2e7f6f31302fae2e2e257fef2a297fefaa29287fef6f2c2b7f6f2cab2b2b287f6f2b2a29a8efab2828257f6f2e2b28a5efae25251b7fefaea51b0c7f6f2e251b6e0c7fefeeae0c097f,0x2aef6f6f327f6f6f2c7fb2316fb16f317f])) (.S [0xed0e0d7fed8e0d0c7f6d0e0d6e0c7f6f43403f3a5f557f6f5552514e43403f655f7f6f5f5552514e43403fe56f51433f6566657f6f6551433f67667f6f666551433f6e677fefede7e6e58e8d8c6e097f,0xd4d2c645447fecd4d3c6c5bab844437f44436f6c5554535246454440c3d5c0b843433f7fef6fdfdcd5d3d2d1c4c3b83f3f3a7f6f555352514e4d4443403fba3a6d3a7f3aed6d6d0e7f,0x3a384d55514d7fcd516f4e4d3f3ad15f5c554e385152517f6f514d433f3a3853527fefc3bfbab853447f524454537fc454457f3843407f535245446c547fd454d353d252c46c467fec6cd3d246457fec45447f,0xce6f517f6f5fb86f40383e387f38be383e3f3e7fdfdcd5c4c040be6f3f7f5f553e38bfef6f3f4d3f7f4e55513f7f554eb8524d3a7fefc0bfba55437f55c0bfba52437fbabf4d6f403f3a38cd5cba514d7f,0x5fdc5c5c4e7fdf3a387f3a55527fbf5c517fba5f527f5f5c55524e38403a7f3a384d407f553a6f407f6f5c4d3a7fcd5c527fdfdc514e7fdfd5524e7f52d5403f7f5f5c555251cedf5fdcbf4e4e407f5f5c524e4d386f407fcec06f447f,0x3f5c527f5c524e3f7fbf4e3a7fd2524e5c3a7fba5c517f513a5f5c7f]))) (.X [0xe1bfb2b1acabaaa09f9e911a1a167f2c422b1a241b166d423f2c2b2a28262524201f1e1b1a110c96efedec49c2bfb2b1aeacabaaa8a6a5a419178783821616087f,0x1e1e1a7fefed1d1d1c7fefed9d1c1b7f3f2a26251e16087facaba59e9b61167fefedb2b1acabaaa7a69d9c1b1a7f3f2a26251e1b1a6d3f2a272625201f1e1d1c1b110e0d0c9aefed6d1a167f,0x2a2928272625201fa42424167f1717087f201f16087fa09f671a7fefede7d7d6d5d2c6c5c4c3b996201f7fefedd6d5d2c5c4c3b9aaa0961f1e7f6f6d55524443392c2b2a201f9ee71e1a7f,0x3231302f2c2b2a29201f0ea89a2828247fefed2727267fb0aca9aba867247fefedaaa72626257fefedc3bfb2b1b0acabaaa9a7a6a09f25246f6d433f3231302f2e2c2ba425247f,0xac2e297f918e6f6f2a7fefede7e1d7d6d5d2cec6c5c4c3c2c0bfbeb9af2a2a297fefedd6d5d2cec5c4c3c0bfbeb9b0aeacaaa029287f29286f6d55524e4443403f3e39a8280e7f,0x289a281a7fe12a167f972c1e7fe72a247f972b267fe18828167f9628257f0e6d0e7f4e403f307fb03f2a7f116d277f116d6e6c67615756555211100f0e0d0c08070403ed6d6d1d7f6d6d207f97261b7f] 8 11 8388608 (.X [0xc4b3b2b1251b0e820c077fed9b978ca56c047f870d097f0e0d0c087f6c57554946454443846c4946454443251b170409047f6c4946454443ae2e2597960d88878404830382020c097f,0xd7d5c9c6c5c4c30c047fecc6c50c077f] 7 11 2048 (.S [0x6f4332302a2928272511100f6d207fefc343ba3ab2b0aaa9a8a091908f6d0e7f4332308eed6dc3ba0e0e0d7f8d0e0c7feeede1c3bfb0abaaa62625a09f1b91908e0e8d0d0c087f,0x2bb0efe7acaba9a8a5908f8c30302a7f199d2a1d271d7f201d1ba76f20272a277f6e6761272625241d1a19160c08aaef6fc3b2b09f99908f2a2a207f6e67612a100f0c086d117f,0x43080f100f7f6e67610f0c0811107fe78f8c30207feee7e18f8c882a117f43302a20107fe7908f8c20117f9f432a7f882a197fc33f3a7f433fba3a6d3a7fa86f327fefa8322a7f2027257f0899192a1d197f43306f672cb030297f,0x1a16086f2c7feee767e16143acaba5a49a96886f2a7f43302b2a201f100c7f6f2c271b7f4330100f0c7faba46f2c7fac6f307f6f2bc3aba8a58c43433f7fe12a281e0f087f6e67610c088f6e6761100f7f,0x301f1e162528257f6e67614330251b1a160c08242b287f671f0ca61f2629267f6726252b297f4330292826251b0cab6e6761302825241b1a16082b2c2b7f6e67612b2825241b6f2c7f,0x9b8c28087f88281a7fe7e188081e1a7f281e251a7f9a25167f8828247f281e1b087f881b167f616e0f7f881e1b7fe18f6e0c7f6e6761281e1b0c7f6e676128160c08251b7f9a256e6761201f1e1b1a160c08a56e614328257f,0x9e8f670c7fe730297fe78f30287f2843307fa843297fe7c3b029257fe7b0a925207fe7a5200c7fe7a0251f7f9f67267f671f2a267fa9a8a5432a7fe767c343a6a52a0c7fe7432aa5201f0c7fe7c3b02a201f1e280c7fe18c1e087fe7281b7f,0x30e7b067670f7f8f67617fe78f611e7f9e8f610c7f0c67617f]) (.X [0x4645444342302e2a28836f6d6c4645444342333231302e2c2b2a28201e160308037f6f6d6c5755494645444342333231302e2c2b2a2825201e1b979603020c087f,0x201e1b19170c0882026c027f554957087f8256037f45444346027f17170c7f466c027f888257037f576c577fefedd7d6d5d2c6c5c4c3c2b3b2b1b0aeacabaaa8a09e966c037f6c036c575655528303027f,0xb2b1acab17027f9728087f9b6c167fbeb96c497fc997966c087fefec55aeacabaaa819171608027f] 1 107 8 (.S [0x3e4344437f6f6d433e39302a2045447f6f6d55524443423e39302a2046457f6f6d5655524544433e393332302a206c467fef575655c646c545c444c343c242b3b2b0aaa06c027f,0x44433332302a6d207fefd2c6c5c4b3b2b0aaa06d397f6f6d523332302a20b96d524645443332302a393e397f6d39be4645443332303e433e7fef52437f6f6d3e2a20c36d555244437f,0x1927197f19a719272a277faa45437f4e306f307fb0402a7f57565552ce4e464544c242c040b0acab6f2a7f5756552719aaef6fd7d6d5d2c6c5c4c3b3b2b099822a2a207f6f5756555246456d207f,0x565552ce4e4e407f406f4e7fcec06f307faa422b7f2aab422a2b2c2b7f422b6f2c7faa46337f5552442a7faa44307fac6f307f46b3c646aa3333327fc6b332307f32306f4e46444033322cb0ac30302a7f822a197f02992a27197f,0xaa52437f52aa55437fc3c2aa55457f4556557fc2aa57467f5755c5c2aa56467f46426c567f2ad76cd282025757567fecd7d2c6c28256557f6c575646454202d5c6c5c3c2825555527fd7d6d5524e7f524e57ce4e427f,0x2a57027faa57427f2a56427faa56457f454202552a7f575655522a7fc255467f]) (.X [0x8731027f961e087f251b0c027f872e027f9b6c077fb2b11717167f25241b1a16077f32312c2b6c177f250c16027f6f32312e2c178c076c167f6f2e2c2b2a281e6c087f32312e259e1e9b1b971796168c88876c027f,0x2c2b6c1b7f9b6c0c7fa59b8732027f97281e7f6f2c971e167f9728087fa59b31027f] 6 25 512 (.X [0xa56f327f2c6f2c7f32312c2b07ef6f6f307fef302f7fefb02f2e7f6f3231302fae2e2e247fae24077f87241a7f] 7 22 8 (.S [0x17a5172528257f25172b287f282517ab2825172b2c2b7f2b6f2c7fac2cab2b6f327fef32317f6f32b131312e7f31ae2e2e247fa42e167f962e087f2c2b25972ea51717087f]) (.S [0x73132317f312e2b2816076f327fb232b131ae2ea896876f2c7f07acef6fb12c2c2b7f6f322cab2b2b287fefb2b1acab8728257f6f32312c2b28a52525167f3231251b167fb2b11b177f961b087f9b1b17087f,0x8731287f31072e287f872e167f3132287fa8322b7f28ae2e16312e7f2eb12e1632317f])) (.S [0x8720117f6f2a20076d117fefaaa0916d0e7fed0e0d7f6f6d2a1b077fed8e0d0c7f6d0e0d1a0c7fefacab1e1b7fef6fed6dac2cab2baa2aa89e1b087f6d1e1b1a087f6d2aa525201b118e0e8d0d8c0c881a077f,0x28251e1bab28251e1b1a072b2c2b7f2b28251e1b1a076f2c7fabac6f307f6f2c2bb0acab30302a7fb0acaba8a59e9b9a876f2a7f251b1aaaef6fb09e872a2a207f9e2c207fefb030acaa20117f,0x9a2b1e7f1a281e7f9a28257f9a25077f072b257f9a872b1b7f259b1b1a2b287f])))) (.S [0x6f2e2824302f7f6f2f2e2824b0a43030277f306f307fb0af6f2a7faa6f277f6f302f2aa7ef6fb0af27271d7fefb0afa71d0e7f6f2f271d6d0e7fa79d8e6d117fed6d11107fed91100f7f6d11108f0f0f0c7f8f0f0c097f,0x252e247fa52e267f262f2e7fa62f277f27302f7f276f2f7fa7276f307f262524ae242e2f2e7fa42f287f]))))⟩
noncomputable def E16 : Ct := ⟨3, 8, 76, 0x818077766a6968676664636261605f5e5d55545352504f4e4d46454443403f3e3c3b3a3934333231302f2e2c2b2a2928272625242221201f1e1d1c1b1a1716151311100f0e0b080706030201, 0x7dfe03de079de1fdff7fcebc9ce, 0x7fbf3bccc399807ffbf0fde3ff84, (.X [0x1f4c1f7f2a4a2a7f054b057f0149017f294a297f244c247f0249027f304c307f074b077f] 48 56 524288 (.X [0x334c4a7f848130267f262531307fb34c4c317f4c4ab3b2afacaba626a525242322a121a0201f1e1d1c1a19981897171311100f0e060504020139317f] 5 14 4 (.X [0x114b06037fcb4b491411100f067f] 47 48 134217728 (.S [0x294a2a7f4aa94a292d297f4a29ad2d302d7f4aaa4a2a2e2a7f4a2a302e7f4a2e2d2ab04a2d3031307f]) (.X [0xa6a5a2a1a09d91908e85828133327fcbc9c1bebcbbb9b3afaba5a2a09d91908e85828132317fcbc9c1c0bebdbbbab333b232aeaa2625a29d9991908e8584828131307f,0x852f047f822f017fa53d337f4949337faeaa33327faeaa32307f010449312f7f020149312b7f020149322c7fcbc9bdbcb9afacaba733327f] 4 5 1024 (.S [0x1a1911100e07020405047f9a9149037f4983491d1a0306037f074b077fcc4c49a222a121a0209f1f9d1d9a1a99199491908f870302014b067f4ccb492221201f1d140f87040106057f,0xa09f9d9a999491908705027f4b1411100f0e07060504820249027fcb9a9991908e8786838249017f810e057f4b491a19111081491a1911100e0705010449221a1902018404017f,0xa28e84821919107fcccbc9a8a2a1a09f9d9a991010077f4c4b282221201f1d1c1a19141311100f0e0687cca2a1a09f9d948f86840707057fc90f06027f8e4b057f9d49037fcb4ba105027f,0x1d1a141007cc4c4c247fcc24237fcca423227f4c2824232120a2cb2222197fcc9f1e1d7f4c2821201f1e9dcb901d1d197fc9a207067fcca8a1a0841a1a197f4c2221201f1d1a0499cccbc9a819107f,0x8410100e7f21201f1d1a1411108eccc9a8a2a1a09f9d9a99840e0e057f8410057f4c282221201f1d1a191411100f0e4b057fccc9a8a1a09f948e854b077f1f4c4b21201f1ecc4c1f7f,0x201d1a1914100f0e0705024c217fa1a099908e8785824c1f7f871f137f1f071c137f13079c1c1f1c7f1c1913100e07029fcc1f1f1e7f1a1d100e7fa811107f11101f1d1a141190cca1a09f94100e7f,0x705021a117f4b1411100f0e07059a492822140f0e05021a1d1a7f8722197fc9a8228e85821d197f281a19940f0e02201d7f221d1a140fa0221d1a1914100f0e0705022021207f214c227f,0x4221a7f91491a7fc9a222208f85841a077f118785841a027f1a110f027f221a87820f057fa84b0f7f4b05028f070f1a0f7f8520147fa2918f281a7fc9a82220821a0e7f208514077fa0878514107f2014841a107f4b280e871a117f,0x519047f0520197f2028057f280522207fa020220e7f8520077f0e28207f8e8528117f28054b117f914b497fc9a811027f8211077f85110f7f0f1a117f198207047fa00422077fa88e8584221a7f]) (.X [0x8209067f8e054b057f4b098206057f] 1 4 2097152 (.X [0xc9024a4941403e3b3a3938363332302f2e2c2b2a221f1d1a141311824c494140333231302f2e2c2b2a2726252221201f1d1a991918141311100e0d810205027f,0x149337f4b4a413e3b3a393836340c0907050401c9cccac1bebbbab9b8b6b333b2b1b0afaeacabaaa7a6a5a2a1a09f9d9a9998949391908e8d8c898784814949027f,0x2b2a11100e0d0c090705048132312f2e2c2b2a2726252221201d1a1911100e0d07050149017fcc4bca413bb2b1b0afaeacabaa2726252221201d11100e0549337f,0x53839387f4c4a3e3d383734302e2a1f1d141312113a397f4c4a3e3938363431302e2a1f1813123b3a7f4c4a3a393836343231302e2a1f1813493b7f898c878584012c8149017f,0xae354c2e2a1f1e1d131211b54a2a131211013538357fb3b2b1a7a6a5a2a1a09d0e017fbbb8b3b2a6a59a910e05017f4c4a3635342e2a1f13121107b84a36341312110739387f,0x4c3038367f3b393a382a7fc13e3b33057f333226258e49057f413eaeaa983b327f0e8e04190e070584b8b599870404017f403db0aeaa983a317f493a39aa9f01382e7f4c4a1f1e1d13121101352e7f,0x29931312117fafa5a0999211107f4b221a1412119010100d7f29b43438347fa29d91940e0d7f1d1411100e8d0d0d017fa6a53d397f4b221d1a1187be0707047fb04a4a2a7f4a1413121101aa362a352a7f,0x4c4c2e7fc019027fb03c397faa493a7f38ca9c4a4a297f9c29137f4a1c13a92934297fa6a53d307fb03d3a7f358738047f8438057f0133327f0e0e0d7f0e0e047f9e9d94301f7f9f302e7fae3b387f3538047f811a100e7fcaaeaaa913127fca4aaeaa2aa912117f,0x3694392a7f2a3a367f9f362e7f369f9d392e7f2a2e3a397f2a2e3b3a7f2a2e493b7faaae49017f2e2a35017f8135047f8739027f9739187f183a397f183b3a7f18493b7f98490c7f0738367f1449397f9449097f2a38017f879f39387f3887b907017f873e057fb04a387f053b327f] 4 74 262144 (.S [0x5413d7f4541070240397f4b41bcb91911100e0240317fbcb9b140327f4b40bd100e050241327fcbbdbcb9b2b141337fc13e3d91908e33057fbebab2b14b497fc9b3333226251a1911108e0e4b057f,0x1a991919047f19100e017f91330e7f84190e7f330401490e7fb3b2b1acaba7a5a2a1a097948582100e7f2c2b21201d1a1917141110078ec99a9987820e0e057f2c2b2726252221201d330e7fb1413d7f,0xb941317f3999919031027f82310e7f4641403c7f0e4b317fb14b3a7fbab14b327f3120260e7f8e26057f919025057f26253d057f0232277fcb3d908232057fb24b3e7fcb32873e057f8717107fcc1c1c1b7fcc9c1b1a7fcca09c9b1a191d1c1b991a197f,0x201d170139077f8739027f4439302f94c41414107fccb01f1e7f39362e1f7f9f2e1e7f9131197fccb0ae9f1e1d7f4c39302e2b21201f1e9dc5871d1d197f312f21201d019919190e7fa710027f3941077fbc46417fbc41317f,0x9120197f902b217f9021197f2f21209131197f902c277f4c2423a22222107fc520077f8720177fc63e077f07491d7f9133107fb1af19017f2b21209125107fb3b2b1acaba7a5a2a1a010017f191007017f49c5c43e37362f2c2b39077f,0x39201d4c217f3621201f1d1ccc4c4c247f9d45377fb7ab45077fc5872b107fb0af44397fc491872f197f10312b7fcc24237fcca423227fc52c077f11312f7f912f257fb0443c7f3c46447fbc463e7f312f33117f9120107fc436077fc5872c107f10322c7f9a20197f,0x872c207f2f201d11077f1d071a117f87110e7f11871a0e7f110e079a0e1a1d1a7f45392b1a0e07201d7fb02e2a7f302e4a2a7fae2eaa2a4a137f934a1c7f4a139c1c1f1c7f2f1d20117f1d1a11a0392c1d2021207f39361c4c1f7f,0x2eb03036307f3044367fb044147f9444397fb0361f7f1f39367f9f94391d7f1d45397f9d392b7f2b451d7fab9d452c7fb094442f7fc42f077fc59d2c077f]) (.S [0x2a302e7f302eaa2a362a7faa362e7f2e2ab03039307f36b0392e7f39362f2e7f39362e4c2f7f362f2ecc4c4c247fcc24237fcca423227f4c2423a22222197f2299a21919107fa29910077f2219104b077f9990874b057f])) (.S [0x4a0b0a890909077f9c4a4a137fccca8d13127fccca938d12117fccca93928d11107f4a1413121190ccca4a948d10100e7f4a1914108ecc990e0e057f0987890707057f4c190e85998987070505027f,0x9a994c247f4c190da49b9a9924241c7fcc998d1f1f1c7f4c2423221f0d9ccca4a3a28d1c1c137f4c2423221c4a137f1c13ca4a4a167fca16157fca9615147f4a1615941414107f4a4a0b7fca4a0b0a7fca8b0a097f,0x1ccca424a323a222998d4c4c1f7f0d9fcc4ca3a21f1f1e7fcca29f1e1d7f4c1f1e9d1d1d197fcc1c1b7fcc9c1b1a7fcc9c9b8d1a1a197f4c2423221f1d1c1b1a0d998d19190e7f9e9d4c1f7fa3a29b4c247f,0x9b23227f9b221a7fa21a0d7f23221c1b7f8d1a197f0d22197f0d9a1a221a7f1c1b1a19a21c190d2223227f221c190d24237f23221c190d4c247f])))) (.S [0xcccaa9a29f9615147f4c4a291f1e161594cca91414117fccca4ab1a6a5a4a3a2a19f9e9d94110f7f4a211f1e1d1b1a141312118fccb1a6a5a4a3a2a19f9e9d9b9a0f0f067f,0x3121a09a20201d7f4c4a312e242321201f1e1b139dccb1a1a09b931d1d1a7f9392221a7f4c31262524232221201f1e1d9aca1a1a0f7f921f157f911e147f4c1f140f7fcccaa9a3a29b9216157f,0x9a169313921291118f0f88084c1f7f4a2e2d292423221f1e1c1b1a161312110f08cc4c4c217fcccab1aea3a29b9a1f1e7fcccab1aea4a29f9a1e1d7fcc4cb121207f21204ca0201a7f,0x1d1a13110f2324237f2e2d2923221e1d1c1b1a1312110f084c247fa9a3a29b9392884a167f4a2322081f167f2e2d29221c1a13114c317f4ab131a626a424a323a2229e9d9c9b4c1f7f,0x1d1a117f8f1b1a7fca259b9391231a7f4c231d220f7f4c4a31262524231312110f221a7f4a1d1a1312110fa23126252223227f9b9a9291241e7f9b4c1e7f9b9a9391231d7f211d1f137f2224137fae241f7f9c261f7f2324227f,0xa926934c1c7f4c31292613121108241c7fa9269c939288241b7f4c31242e297f2e2d312ead4cb1312493912d2d297f4c312e2d241c1ba9294a297f4c262524231b7f92251a7f4c4a312625241a117f,0x91211a7f9291251a7f1a26217f1331217f9a9126237f9a9291251b7f25a3261b7f9b9a91261c7f269391311c7f9c9391312d7f8f1b127fad93311c7f21911c127f1c1a110f13127f231b1a12110f4a137fca13087f081c137f939131297f291c4c317f,0xf4c117f8f4c137f4c131b0f7f130f231b7f8f231d7f1d1ba32326237fa326117f4c261c117f4c1c31117f312625117f9125127f914c1d7f311d21117f9121127f929121137f9392211a7f])) (.S [0x41cb4b4b437fcb4b43427f4b43c242423f7fcb41407fcbc1403f7f4b4b487fcb48477f4b48c74747447fcb46457fcbc645447f4b474645c444443c7f4b424140bfcbc23f3f3c7f4b44423fbccbc43c3c397fcbc4bc3c39317f,0x414b46cb4b467f]))⟩
noncomputable def E17 : Ct := ⟨3, 8, 55, 0x81807776625d5c58575655545352504f4d494847464544434241403f3e3a3938201f1e1d1c1b1a17161511100f0e0d0c0b080706030201, 0x431fda3ffc7000001fce3f9ce, 0xfddfc7b00b70007fbec1b0036000, (.X [0x1935197f0234027f1a351a7f2037207f1c371c7f0134017f0736077f0536057f] 1 4 2097152 (.X [0xf0e07050481232221200134017fb5b2b0adacabaaa3a2a1a09f8f8e8134027f35343332302d2c2b2a262524232221201f823433262524232221201f0f0e810205027f,0x8119187f852d027f35350a7fb50a097fb58a0a09087f8809077f0908870707047f180f04180f0784870404017fad180f013519188105017f] 0 51 8 (.S [0x201935197f2019b5a09935351a7f359a351a1c1a7f351a201c7f351c1b1a19a0351b192021207f35201b1922217f3521201b1923227f352221201b1934237fb5a323a222a121a0209b1b991934017f,0x209ba0201b19201b991b197f]) (.X [0xaeadacabaaa4a2a1a0981c1c1a7f37302f2e2d2c2b2a242221201c9a1a351a7f1ab53535147fb514137fb59413127fb5949312117f351413129111110e7f118e0e0e017f98340f7f271b198f0f0e34017f,0x9e30257fa79b99371c7f9c9a2b207fa19d2f247f231f26027f8226257fb0a68225247f302f262502a42424207f37342f2e2d2c2b29242322211e1da0afaea7a49e9d9b999820201c7fb737b2b1b0af1c1a7f,0x982d227f22342d7f2c302d231f7fb230ad2dac2cab2baa2aa79f99980234237fb434b2acabaaa7999823227fb4b2adabaaa7a39d9c9b9a999822217fb4adacaaa9a7a3a29c9b9a999821207f,0x1b1a19aa3332302f2e2928271f1b19182a2b2a7f372a2927201f1c1b1a19182c2b7f37322b2a2721201d1c1b1a19182d2c7f322c2b2a2718342d7fb7a1a09e9d9c9b9a992d227f,0x31302f2d2c2b29289f9b2a1c7f322e2b1d7f3701991927197f3721201d1c1b1918a72c2b212001272a277f9c2e2a7f2e299d9b99982b207fb72f29a09d9c99982c217f372928271f1caa2a1c7f,0x299e2c1d7f9d302d7f302f2e2d2c292b1d7f1d20187fb79d9b321c7f992c2a7f2f292c1c7f9c2c207f9a2b2a7f02231f7fb7311c7fa029217f9d2d217fa12e207f9d2f217f3781011b271b7f322f012a1b7fb237287fb7281c7fb7322e289d9b2b1c7f9c322a7f,0x992f2a7f322a2b197f322b2c197f192d2c7f19342d7fb419017f0127197f9c302d7f01342a197f182b2a7f182c2b7faf372b7f9c2d207f992d2a7f992b1a7f3002341f7f3430022d1f7f309f2d1e7f302f2d2c1e7fa9372c7fb72c1d7f] 1 30 67108864 (.S [0x1d37297fa9299d1d37207f2ca929a09d1d371c7f2f9c371c2a1c7f371c312a7f372a1cb13133317fb1332a7faa332d7fb32d057fb3852d027faa33307f2faa301c7f9c2f2b7f2f9c302b7fab301d7f9d302c7fac301e7faa9e9d9c301f7fb02d1f027f,0x2c2f1c7faf2c297f2f2ca929291d7f]) (.S [0x1819187f189937322f2b201d1c191b197f3219189b322b20181b1c1b7f1b19189cb737a11c271c7f1c20212e277fa1a09c2e1d7fb72e27a09c9b99982f1d7fb7a09d9c9b2f1e7f1e302f7f9e301f7fb01f027f,0x19271d7f9927187f182a277f2a2720187f202f187faf201d7f982f207f2f272c207fa7a02c1d7fac27217f2c272b217fb2a7a12b1d7f322f2c2b272019371d7f9d37217faf2fac2ca1a09d1d371c7f98271b7f99322b7f992b1c7f2f2a982f2019187f,0x19321d7f19b232322b7f]))) (.X [0x35350d7fb5350d0c7f35350a7fb50a097f8304027fb58d0c0b7f350d0c8b0b0b077fb58a09087f8f848136057fb58a8908077f3512080735120b0a090887b58b840707057fb636b59291110f8b88870704830505027f,0x8635087f8212077f17161514131211100fb5350f7f] 4 14 4 (.S [0x9116157f35171695911515127fb535958684838112107f35151290b58483811010067f3512108f0f36067f8406057fb53590868336087fb592901088860684830336057f0485b636118682050f057f,0x8212077f921202017f8212067f06030136027f3612060f027f1202110f7f0f050291871112117f1113127f36128136120104017f0301841207040305047f121114137f13121135147f94939135177fb535939117167fb59716157f,0x512117f8512047f8412037f9203027f858412077f]) (.S [0x1195111516157f151117167f16151135177f97969535147fb514137fb59413127fb5949312117f3517161514131291b53597969511110f7f35171615118fb50f0f057f])))⟩
noncomputable def E18 : Ct := ⟨3, 8, 86, 0x818077766b6a6968676664636261605f5e5d5c585756555453524f4e4d49484746454443403f3e3a3938373634333231302f2e2d2c2b2a292827262524201f1e1d1c1b181716151311100f0e0d0c0b09080706020100, 0xfdff1fce3f9c7dffff1f9ebfbc7, 0xffdff1fcc3f984ff5ff7fce3fd8f, (.X [0x855087f3156317f0353037f4053407f2656267f4f554f7f0253027f1954197f3356337f2056207f2f542f7f2e542e7f] 50 51 134217728 (.S [0x33b0b33330302e7f3330ae2e542e7fae542f7f54af542f312f7f542f33317f5431302f2eb354302e3334337f]) (.X [0x3938342f7f5353367f44312f33287fb1af37337fd3c6c5b1afa8a6a5a49b9085838236357fd3c5b6b1afa5a49b9085838235347fd3b939b83837b636b535b1af2928a49b9085838234337f,0xa8a6a547367fa6a540247fa546367f4746454036247f393834317f] 2 4 2097152 (.S [0x31302f2d53407fd656d454b3b1b0afad53367f54403f3e3d3b3a0802d3d6d4c0bfbebdbbb636b3b1af88825353037f5453403f3e3d3b3633312f8356533633312f0305037f,0x3b3a312fbd543c3a2d3d3e3d7f540b0a09880808047f56543d3b3a3331302f2d3f3e7f56543e3d3b3a3331302f2d403f7f0884880404027f080482080253027f56543f3e3d3b3a3353407f,0x2e3a2e7f5654303a307f5654302eba3a3d3a7f54540b7fd40b0a7fd48b0a097fd48b8a09087fb13e3d7f563d313b317fb4b3b2b154542f7f5654af3d2f3b2f7fbc563d7f5632312f2dbb543e2f2d3b3d56543cbd3d3b7f,0x2d3031307fbcb256347f3e32b3b03333317fb3b0ad32317fbbb4b232b056317f313d3c7f302db1d656bebdb4b3ad31312f7f563e3d3b3433323130542f7f563e3d3b343332312fd4542e54ae542e7f,0x2f3e337fb33e317fb1b0af3e327fbe2f2d7fb030ad3e3c7f3e2dbcb0ad3c3c327f322d562f7fafad563b7f3e3cbb3b2d56327fad3b317fb0b23e337faf3e3d7f3e3dad3b2f7f2f56327f563e3cad5632312d302d7f2f2db03e3c2f31307f,0x303e2f7fb03e317fb1af3e337f]) (.X [0xbfbebdb3b1afa8a6a5a4a3a2a09f9e9998978f8e8d8c8684810808057fd555d4c3b1b0afa3a2a09f9e9d9c9b9a999897969594118f8e8d8c8b8a8988088105037f,0x201c1d1916541e151b14170c09085554514b443d3331302f2e262524201f1e1d1c1b191817161514120e0d0c0b0a090688d6d4cbcac9c8c7c6c5c4c008057f,0x810b0a7fd6d4d0cecdcbc9c6bfb8b7b3b1b0afaeaca09d9b9a9996948b86858483810a097fd6d4cdc8b7b3b1b0afaeaaa09d9c9a999896958d8b8a84838109087f8530087f,0x9a948948057f1d541c161509067f9e9a95948a8949057fa38f8d97818c4f087f999c8b95948c8a894a057fd6d4d2d0cecdcccac7c6b9b8b7b3b1afae9c9b9a959487868584830b0a7f,0xc9c4bdb3aea09e99968f8e850d0c7f5654443d332e201f19160f0e0d8c0c0c087fc9ca1b097f9f9e4e087f4f4e50167f918455057f161d540a077fd2d0cd160b7f4a494808017f542e191608037f9e9b48057f,0x565339383733312f2e2928242322201f1e1d1c1b1a1918171615141211d454540b7f54540e7fc9ca1f0d7fcac90d057f20190d077fcf8f1f0d7fd6d454cfcac4bdb3ae9e850e0d7fd6d40d0c7f,0xa04a0e7fca0e057fd44f0e7f9c490a7f9d4a0b7fa24f0f7f9e4a0c7f9a4a087fcf0e087f18543a7fc311037f86190c7f2e542e7f954d0b7f2f542f7f3a190b54197f] 4 84 1024 (.S [0x4b4a4948464555087fd454cdcc4ccb4b494846a42499199695928b8a8655097f56d4cc4ccb4bcac9c8c646c5452625a424209b991996959492128b8a8988860655057f,0x4a1b161514121109084649467f4a1249457f4645124b497f4d4a4948464508cb4d4a48450a4b4c4b7f161514057f8514067f54241b19161514121155067f4d4b4845160b0a554c7fc6c506057fcd55087f,0xa4201e7f989119177f9524177f1918159795911717147fd454c6c5a49714127fd6a01f1e7f56201f9ed61e1e1b7f56544645241e9b91861b1b127f541b17161492d4a49b1212067f2625241bc6544d49467f,0x14110908060516157f3aae3a2e542e7f8b4c167f55241b151412110b0a0908060554167fd555baae2e9695918b0b8a0a8606850554197f8556197f5699d6d454baae951919187fd6caa5201f7f,0x564d3c3a1b161514084548457f56453cc8484b487f8616127f3c3c3b7fbc3b3a7fd5cc86160a7fd586540b7f851b147fc8c6c51b14087f48464511080515147f48453c3bba3a3a2e7fc8c6888515097f5546241b16157f,0x4624110526257f4a2524110556267fca4aa626a525a4249111850556207f26252420d65656347f0616157f9b4a087f9b453a7f5656327fb2563c7f5632bc3c453c7fb4563e7f563445563e3c3a3425241bc5453e7f,0xc646c5459216067f54451615067fd4cdc545960655157fd4969555147fd51514057f55c646c54591051b147f554a4645151412110605241b7f554a1b1514121106a44a464511052425247fa54a267f,0x46861b117f1b114a467f9b1b4a457fc6c54a087f4a46454b087f884b0a7f0654467f0a4c4b7f468654127f461255547f8a4c0b7f8b8a4c167f4b4d457f4bcd4bc646454d554d7fd4cd4cc646c54555167f544616127f911b157f9115057f54cc16067f,0x1b46127fc61b067fc61b117f]) (.X [0x1d1c1b1916151404019a1a1a117f541d1c1b1a1918171615140891d4d3c0bfbebdb9abaa9d9c9b9a88821111057f8812057f5439302b2a1d1c1b1a1715141312911155057f,0xb1b0afaea9a8a6a09d99961c1c1b7fd6d4c8bebab7b3b1b0afaea8a6a1a09f9d9c9996951b1a56555447403f3e3d3a3331302f2e292826252421201f1e9a1b1a7f,0xb3b1afa8a6a4a3a2a099961f1e7f565448443d33312f2826252221201f191816159e1e1e1a7fd6d4cac9c7c3c0bab9b8b7b3b1b0afae1d1c7fd6d4c9c6bfbab8b7b31c1b7f,0x8354057f8415147f1a1b1405047f99965656207fa631207fd6d4d2d1cecac7c6c4c0bdb9b3b1afa5a420201f7f1d542f7f2b2a11087fd6d4cec9c6c4bd1f1e7f] 8 20 12 (.X [0x9f51157fcf1c087fc7c61c097fd5cac91c057f8688851c157fd5d1cfcac9c8c7c0bf2a1c188886858415097f] 45 83 33554432 (.S [0xc342417fd3c0bf3e3d7f534342c141413d7f5341403f3ebdd353c13d3d3b7f53413dbb3b3b2f7f533b393837363331af533b3938372f542f7fd353540e7fd353bbb939b838b737af2f8e0e542e7f,0x2f33317f312f37337f3331b733312f3738377f3733312f39387f383733312f53397fb3b131af2f53367fb939b838b737b6b3b153437fc353427f4342393837d35353407fd3403f7fd3c03f3e7fd342417f]) (.X [0xcac7c4c3c0bdb9b8b7b3a8958a898330302e7fb9b8b7b12e565343403d3a393837333130281d03ae5653d252d151ce4e4a474443403d3a281d0b0a09032e542e7f,0x403a1d7f4746403d3c3bba3a3a2e7f95943d2e7fc0b3542e7fd38331307f56534746320403b39c9a3333307f39383733312e167f4339383733301d7f403d313330564744403d333128b0d656d3302e7f,0x949291908a8885838240403f7fd5d3c09b9a9594929190888583823f3e7fd5d3c0bf9a94929190888583823e3d7f5653403f3e1110050302bd3d3d3a7f9a3d307f3c3c3b7fbc3b3a7f9d473a7f,0xd4af532e7faf53337fc307037f9d49387f9053117f544719160b0a07833837033953037f54514a494843393837302e1d1c1b1a16110b0a0503d35353407f8347027fd38247407fd5d39c9b9a9695403f7f,0x9b461c7f96402e7f9d53307f9c463a7f] 2 82 8 (.S [0xb3337337f5633312fb7565433312f2e1d160b3738377f56543733312f2e1d160b39387f5654383733312f2e1d160b53397fd6d4b939b838b737b333b131ae2e9d1d968b53037f,0xa09f9e1d0b54317fb1a8a09f9e9d9c9b9695948b0b542f7f9d8b312e7f5428201f1e1d1c1b1615140baf28201f1e0b2f312f7f542f2e2826160b33317f0bb35654312f2e1d1637337f,0x1e1b1a16157f1f1516147fb11c167f1f1e1c1b1a151454167f9c9a261d7f2656267f9a561d7f1f1e20167f961f197fa828a6a5a49f9e9a56207f5626331d7f332696311d7f19201f7fb1160b7f19a056289f9e16152054207f0b54167f,0x562625a424241a7f2824251a7fa89a251c7f2825261c7f26311c7f9c251a7fa5a4561a7f56282625201f1a7fa81f147f9f1f1a147f5628262524201f1e1a7fa09f9e1e1a157f289a1a15147f94281f7f941f1b7f28201e9b1f157f951f167f,0x1a28207f201a56287f1a26207f20a6a81a2656267fa656257fd6a625247f]) (.X [0x253027f8211037f564740361d1c1b1a9919118b8a858253037f] 71 72 536870912 (.S [0x32d6b2325656337fb3563d7f5633443d7f5656347fb4563e7fb2563c7f5632bc3c453c7f563d33c44448447f5634453e7f563e3c34c5563c4548457f5645443cc856444849487f]) (.X [0x9b471a7fd4464a057f1b4f5549467f151a14081155054a477fd5d3c6a6a5a49f9e9c9b9a99959493918a888584814a497fd5d353cfca4aa5a49e9b9a9594939111888505848149487f,0x9247117f8a47087f55554a7f464a137f9c471a7f] 29 80 768 (.S [0xb8a54197fd3a3a299541f7f20191f0a7f56443d20191f147f5554534f4aa01b9915140a08511f7f0b0a09017f89190d7f56443d201f1918147f19940d18097f1918011e097f554aa09f9915148c0908511e7f,0x88160a7f5628201f1b7f554e4a47461c14540b7f56532928232220190b7f1d9b1b1a14110b16157f559c1c1b1a1514110b0a0854167f56d55553ca4a292823229c9b96959491118b54197f,0x474644190f0e0c04a0d6d5d3cec7c6a9a8a323a2228f848120200b7fd1443d8919157f95190a7f569519147fd5d3ce9b958b88200a7f2322200b7fd5ce9c958b8820167fd5a0201d1b19160a7f,0xc48e883d337f443d20147f56443d2019147f9419097f554f510c7f301d1c1b0b56287f443d331e190e7f55534746443d0e080456337fd5d3c7c6c4bdb329a8289c9b9a8e888456207fd1443d1e0e20197f,0x88201a7f56a0209f1f1e8b8a891a147f49c49a1a110415147f4f46a3cf882323227f941d167fa223207f8b1b157f20514e7f9e440e7f8446457fc68445447f554a474645151404c4d5a09e95948e8844443d7fd53d337f,0xcd0f087fd5cac7a8841e087fc64f237fa38f814f1f7fd5cfca8f1f087fd59f8f4f4f0c7fcf9f23087fd5cf8f0c087f554f4a1f08017f4428231f1e0f0c0120087f1f1e20157fd54e207f56d553ce33299d9c9b95201a7f,0x1d1c1b150b0a09d5cac9c755c6554f7f9d9c331a7f911b147f554a4f017f1a53337f4746cfd54f4f4e7fd5cf4e4d7f8b291a7f46332928201c7f554f4ecdd54d4d0f7f5646281f1e201b7f554d4f0f7f9d28207fd5cf0f087f,0xa1a057f55479b958a05044a1a7f9b9a954a1f7f9a8a4a017f054a467f563330281e1d1c1b1ac7301e1d1c1b1a0b0805474a477f4746441f1e1d1c1b1a15110b0a08050401554430d5554a7f,0x8b47057f131d1c7f931d117f1449047f94491d7f49b0551d7fd5c9c73093910b1d057f301d1c0b0a057f0a4a057f911d1b7f474611044a1b7f449b8a4a157f44b09d55157f474455087fb09d55097fb09d958988551a7f47301d1c0b1a057f,0x2804471e7f9e8b47087f8847447f472804441e7f47462928331c7f141a047f4728331d7f474628140b04561b7f9b94148b0b561a7f5604331a7fc79d9c9a33307f4733a82844307fb09e8844157f3055447fc61c057fc61c137fb09c47057f,0xb471d7f9d8b471c7f1d280b7f9d8b281c7f1c290b7f2928461c7fa89c461b7f9d9c8b471b7fc7c6a81b047f841b147f281b141e047f]) (.X [0xa0521f7f9f52517f9f511e7f] 17 19 8388608 (.S [0x1517087f15089715081718177f170819187f18170854197f9998978854167fd416157fd454961615147f8816127f8816147f8814117f97948815057f1715148812057f0805921615911214127f]) (.X [0x4f401c1a171514121154167f9c979695918b0b8a0a89098707860654197f5699d45495911919187fd4999118177f541c1918161597cf9695911717147fd454c7c0a41b97178614127f,0x971c157fd5cac787861d0a7f56d2cfc02c201d8986160a7f0a09070654167f8a898786540b7fd58a898856197fcfc7c0241b1214087f554f4a47401d1c9a1a11080515147f1d1a1714121116157f1654527f,0x82b267f882b097f092c2b7f892c0a7f082a257f882a097fc71b087f8a2c1b7fcf1c177f974f147f562b2a201a097f891a157fcf1c167f8a1b167f409b1b16157f16541b7f4a4752207f87d220167f9b944a057fd5ca1b117f91851b147f91891d167fd4861b127f92911c157f,0x9440157f9a471b7f9b471c7f9c471d7f1c4f4a7f] 7 19 4 (.S [0x8a55067f1d160a15067f1c1509067f161514067fd6a09d8a55097f56262524201d1c120a06d5d6ca4ac747c040a6a5a4928a89865555087fd58609057f1c0a098614057f554a4740918a89868514087f,0x4036262524201d1c1b1a03c75643201d1c1b1a110a05474a477f564740262524201d1c1b1a1105554a7fd6564a4740a02005550a7f1c16929c9b961212067f9d1d1c1b1255067f,0x4740870a057f1d1c14117f56474036249b1b1b127f56241b10030240367f4740209c871c1c127f921c167f56201d1c1b1ac056d3534a36262524201d1c1b1a11100a4047565343c747407f,0x1140027f4082110210027f02901053107f0253027f56201d0a077fd6a49b908253367fd656d39b36037f539d401a7f56369d9c1c9b1b9a1a9140037f403647037f9053477fd3c3401c9b1b1a8347057fd6a09d4a0a7fca0a057f,0x394a207fd6cab9201d7fc3b91d117f564a431a2453247fd6a4531b7f911d1c7fd6c3a6a0911d077f201d1c077f91871c057fc31a057f564324471b7fd3c7c31b057f1c1b1a40057fd6a6a5a4a09d9b9a054a407fca8540117f9140027f,0x1a43267fa69a431d7f1d56437f1da6439d1d1a2656267fc3a6564a7fcac39d561a7f9a56247fd6cac39a2626257fd6cac3a69a25247f562625a4d656cac39a24241b7f9a56397fd69a39207fd64a207f]) (.S [0xa756287fa8a756267fd626257fd6a625247f562826a72727247f56272625a424241b7f2827262524d65656227fd65622217f5622a121211e7fa11e1b7f24211e9ba41b1b147fa49b1b14087f]))))))) (.S [0x818097f8818147f180817147f140897081718177f1714090819187f1854197f8988190d7f191815147f0d54197f88190e7f1908540e7f99988e0e8d8854167fd48816157fd4549919189616948815097f])))))⟩
noncomputable def E19 : Ct := ⟨3, 8, 87, 0x818077766b6a6968676664636261605f5e5d5c55545251504f4e4948474645444342403f3e3a3938333231302f2e2d2c2b2a292827262524201f1e1d1c1b1a1918171615131211100f0e0d0c0b0a090807060403020100, 0xfdff037c3fdc70ffff1ffefffdf, 0xefddb3eccfd984fffffffecffd8c, (.X [0x1f551f7f3155317f1c551c7f0b560b7f3255327f2c572c7f0756077f0254027f2657267f3757377f3457347f5056507f0354037f] 2 6 2097152 (.X [0x3b3a393837363534322c2b2a262524231d1c0805048357544b4a493d3c3b3a393837363534322f2e2d2c2b2a29282726252423a0201d1c151408820307037f,0xc9c8c7c6c4c3c2c0bfbebab9b8b7b6b5b4b2afaeadacabaaa9a8a7a6a5a4a39d9c9594888254037fd403565554504b4a4948474644434241403f3e3d3c8307037f,0xc3beb7b4b2a9a8a7a6a5a4a3a2a1a09d9c9b9a9993928e8c8b0606027f87025655321d1c1b1a191817151413120e0c0b080706823a3938370254027fd7d5cbca54037f,0xa4a3a2a19d9c9b9a8807067fd7c4c3c1bebab9b8b7b6b5b4aea9a8a7a6a5a41817150807027f1a07065630232221201c1b1a191817150e0c0b080786d656d5c406027f,0x8504037fd3d2d1cdcc15087fa4a1a09a998b8c46067fbeb5b7b8c1c3b9c407037fa2a5a4a19ba7a09a8c47067f56d35352514d4cbab0950e0c8a0a8909d408077fd5beb7b4b2b0a6a507067f,0x100f0e0d0c8b0b0b067fc3c219027f8219157fb00a097f9456067f0707067fb8b90b037f9a9443027f950756077fb08a09087fd7b8b505047fcbcac920037fbdbcbb56037fcbcac954077fa9938c9248067f1817150806027fd7b8b504037f,0xd7d5c9c8c7c6bfb5b2b1b00e0d7fd7d5c9c7c6bfb5b2b1b08e0d0c7fd7d5d3c9c6bfb5b2b1b09991908e0c0b7f8c0b56555337343231302c2a262422211f1d1a118b0d0b7f,0xc41c027fa3480e7f073e347f8b37037f821c187fa848137fc80e067fc4c31b027f821b177f0741367fc520067fa748127f07443a7fc414027f55550e7f9190190c7fd39190210c7f] 1 83 8 (.S [0xb237347f3734b23255327fb255317f55b1553133317f5531b33337337f343332b7333738377f373339387f3837333a397f39383733543a7fba3ab939b838b737b33354027f]) (.X [0xa1159615147f2827262421191615941414027fd7a8a7a6a41515027f57cbcac93a39383736353432b02e2928272625241d54077f57552f282726249d1d9c1c159414888754027f,0xb7b5b4b2b1b0aea8a7a6a5a3a2a09c9b951a197f56554237343231302c2a2625242322211e1d1c1b1a991919147fd7b01818177fd7b09817167fd7b0309818971716157fa6a415147f,0x11100f02d5a355551c7fd7d5c9c7c6c4c3c2bfb9b8b7b5b4b2b1b0a2a01c1c1b7fd7d5c9c7c6c3c2bfb9b8b7b5b4b2b1b0aea8a6a3a1a09c1b1a7fd7d5c9c6c2bfb81a197f,0xa3a2a1a09c998b87833737347fd757cbcac9c7c6c5c2bdbbb8b7b09f87833434327f57423f3e3d3b383735342303b23255327f32555747463e322c2625241f1e1dd555117f,0xb0aaa4a1a099948b878338377f4638375754504f4e4b4a4948474644433f3d3b3a3938352e2928272014b7d6d2d1d0cfcecbcac9bdbbb5b0a9a8a7a6a5a437347f,0xa5a445347f3f35321f7fa6a5a438347fa9a8a7a6a5a442347fc6c2bfbeb5b03a387fd6d4d3c8c6c4bdbab5b0adabaaa7a4a1a099948b8739387fd6d4d0cbcac8c7c4c3c2bebdbab938377f,0xc6c444c343c242c0bfbeb9b8b7b6b5b02f2d2c2b2a140807543a7fba54397fbe57347fd7b9b8b7563d7fd656ac3d3c7fd6bd3c3b7f563d3c03bb3b3b377f08543a7f862f027f951d1a7fa6a5a449347f49a546347f,0x3e383735302e2c2827262523221c1b44437fd75348b8b7b5b0afaeaca9a8a6a39c44397f574947464342403f3e39383735302f2e2c292826231c1454447fd757c8c7543a7f,0x363a077fab94433a7fa8a3b548397f47544438357fb0beb7b5b7c247437fd7a8a7a6a5a3a247387fc3afadacabaa94143a397fd74a47b7b5aeaca8a7a6a5a4a3a29c9bb04843387f574948464244437f,0xb54b487f033b357f8c48087f88483a7fa3321c7fac3d377fa645377fa646387fa948397fb548387fa948407fab43387f1f551f7faa463a7f36544b7f43442b7f232247467f4a46a947287f232848477fa8b54a437fb4ae47387fb4ae47377f06442f2e7fadaf443a7fc0b848447f87483a7f,0xa749467f8755027fac563d7f3554077fac3d3a7f4a4628277fa74a387f] 6 20 4 (.X [0x242221a0201d1a19560b7fd7d5d353d252d151d0cfcecbcac9a9a8a7a6a5a4a3a2a1a09d9c9a998e8b56077f2322218756535251504f4e4d4c4b4a494746190715077f,0x423f3e393835342e2c2a292827262524232221a0d7cac9c3c2b9b8b7aeacaa872020197fd7b9b8b7aeacaaa8a7a6a4a2a1a0190b7f57553938372e2c2a282726560b7f,0xc7c6c5c3c2bfbeb7b5b42323227fd7c9c7c6c5c3c2bfbeb7b5b4aca8a6a32222217fd7c9c6c5c2bfbeb7b5b4aeaca8a7a6a3a22121207f28262724205747464543a020197f,0xd7d5c9c7c6c5c3c2bfbeb7b5aca8a6a3a125247f5755494645423f3e37352e2c2827262523221e1b1110a42424207fcb20197f994b077f573938200b7faea5a6a9a7a456207fd7c923227f,0x70603d75757267f3f3557572c7fd7c6c5c3c2bfb7b52c2c2b7fd7c6c5c2b7ac2b2a7f574542372c2baa2a2a207f5056507f9f9157267fbfb52b267f99d52c267fd7d5c9c7c6c5c3c2bfbeb7b5ab26257f,0xac3f357fca57387f35572c7fa199d65756504b4a49474644433f3938352f2e2d2928272019140bd757207f] 69 70 536870912 (.S [0x3fb535a828a727a6a5a4a3239f9e9d9c1c99918e0e572c7fac57377f572c262342377f57372c262345427f57423e37342c2623c549234546457f55453e37343026231f1c0e4647467f,0x4930231c0ec6be46463f7f4946bfc9c6b4a39f9c8e3f3f357f49463f1f1c0e57357f462337357f4946b5a337267f494637351857267f463f37352657237f9e28257f272524211e1d1957287fd5bf572c7f,0x1021197f1a210b7f1d1a1911100ba11d11102124217f469c8e35237f9c27227f1e22197f1e1c19a21e2225227f2527227f219d1927247f252422211e1d1ca724211d192728277fd5c5b4b0a6a39f9c8e49467f,0x3f8e351c7f493f3532301f1c7fd5c9493f35b030231c918e0e571f7f9f9c571e7f9e57287f57281c271e7f9e9c1c271d7f5511100f1d0b7f8b1d1a7fd5a79e9c91908b1d197f551e1d111024197f27241d1121197f,0x30550e7f8e55327f57493f3532311c0e7fb449457f493f0e231c7fb1b0551c7f8e300a7f8a30187f0a981823187f9c55237f9c8e32237f554946321c180ea349463e182326237f23231f7f453e321f34237f463437237f8e321f7fa3321c7f,0x3449467f3457497f49b45746343e347fc6463e237f463423453e7f4645bea33e3e327f3257553e7fd757b23255117f9155107fd591100f7fd591900f0b7fb4493f7fd7bf490e7f573f350e7fd749307f5749b03031307f3155307f49b1b0550e7f]) (.X [0x21201a4b477fd7c7c3b8b5a8a7a44b447fcb4744077fd34439298c48077fae8747447f4854077fd4a9a8a78c8748477fd6d454d2cd4d4ccb4b4ac848c44443a7a4a1a09a148c8707064747467f,0xd1d0cfcccaa1a09a46077fd646a3a2a1a09c9b8343077f57d6d2d14338352e2827a1a09a47077fb8a749437fd3a18b39077f564a49c62221201b07034b437fd756524dc3b8b5a8a74b477f,0xd0380b7f2e2756537fd3390b7fd7b5a74b387f57352738057fd32e077fd7aea9a756477fd7b5a74a387fcbca28077fc4b946437fa749387fcbcac938077fd08b8538037f573835282743037fd7b8b5a8a74a437fd3d246077f] 54 65 524288 (.S [0x252257377f5728231b7fd6561c0e7f439c575643372e200e1c231c7f561c1b0ea343372e2c2326237fd6564337a5a4a323a2229c1c9b1b9a1a57267fa657377f572c292827262523221c42377f,0x49211a07c6b646463f7f46bfc63f3f357f4b4a4443392c27a52524a22221201b1a1407060357287fcb4bca4a463f87078505830357357f56bf3fb9b535aca929a828a72757377f,0xae2f2c7f8527037f0328277fb64b467fd643077f46432f2e292827ac5629272322212c572c7f4b4d247fcda44b477fa44d4c7fd38c48077fd2cdcb47077f48474339362e46077f4d24cc4c4c4a7fca4653524c4b4ac64c467f,0x22211b1a05a74b4844392e29a4242321201b1a1407062728277f4b54247fd454a8a7a0874b4a7fd4cba7a0874a497f544b4a2007c94949467fa72c287f2f57287f574339afd7a894862f2f2e7f,0xa12c277fcbc7c6c32c8724207f57564b462e2c21201b1a0727247f2725221a7f53432421221b7f474643a428257f56531b1aa243372c052225227f5628232221201a0527532c252423a727257f,0xa5471a7fd3480c7fa02e2c7f52474624211a7fc80c077fd6462ea9a02c247fc7c6c3b9ae0c21077f535247461a0ca1474643392eac2c072124217fa12c257fa12e277fa52c227fd6372c57227fd722057f8729277fc7c6c325207f,0x62f287f48442fa9a0140643287fa843257f2546437fa8a546247f244b467f4b57247fa44b367fd7b64b077fd39c2e1b7f2e9c431b7f432e211b7fae53467fd339217fa5a4461a7fa02e277fa79b2e247f2547437f43392ea547217f8736297fc653527fc652477fd2471a7f,0xd7a956277fa756537fd627067fa753487fd627147f1428277fd629067fa748287f292728067f48140646287fa7532e7fa753397f4839140644277f9c572e7fa72e2d7f2d57277faead57447fd7a744287fa739297fd7a70644297f443943297f4439062f297fa9142f287f,0xa556377fa537227fa5a237237fa3372c7f5657257fd757561c7fb756437f56b7431c7fd69c43207f202e1c7f432ea32c207fa02c297f2c2056297f]) (.S [0x8b4f4f4e7f5652504f0bce4e4e457fd6d24a497fc9c5564b7fd6564b4a7fca4b497f56524f4b4ac94949457f565251504f4e4b4a4946c5d6d2d1d0cfce4545427fd6d2d1d0cfce47c545444342377f,0x35c7474f477fc9c545524a7fcac9c5524f7f4a49474645cf524746454f514f7f4f4746d1455152517f514f4a494556527fd2d1c556507fd7500b7fd7504b7f574b4645443f3835d0d68b50504f7fd6d2d04f4e7f,0xc54f467f46504f7fc6503f7f5046443f7f503f57447fc457437fc4c357377f4644bfd0c6c43f3f357f504644c3433f57357fd0c6c4bfb7b557387fd757b543387f3847467f383747437f574638b73735475744433837c747447f,0xc552497f52454f497fc94f467f]))) (.S [0x21a02020157f1d0b0f11107f1d100f0b55117f911190108f0f8b551f7f2c269fd51f1f1e7fd59f1e1d7f551f1e11109d8b1d1d197f9d19157f2827262421201d1a190b95d7a8a7a6a4a1a08b1515077f,0x24211557287fa8a7572c7f572827aca8a72c2c267faca8a7a4a19557267fd7571f579f262115a6ac2657261f7fd72626257fa526247f5728272625a42424207fd7a8a7a621205728272624a021207f,0x8b100f7f100f1d0b7f8b1d197f19211d7f9921157f8b1d1a7f8b1a157f150b211a7f1d1a19150ba11d152124217f211527247f2421a72421152728277f2857277f]))) (.X [0xf0f0b7fd58e0d0c7f551c1b0c087fd59f9c9b8e8d810c0b7f1c551b1a0c0b56551f1c1b1a160f0e0d0c088bd59f8f88810b0b077fd656d59f9d9c9b9a9919158f8c8b0b810707037f,0x871d1a7f8656077f080b017f1f1e1d1c1b1a1916d555550e7fd50e0d7fd615037f5555117fd55511107fd5100f7f900f5511108f110f7f] 6 20 4 (.S [0x1a0196d5811616087f551d1c1b1a16150156087f561c1b1a16815608070106017f018608010607067f96168808560b7fd59d9c9b9a96168b88088656077f1d060187d6561988830715077f,0x11b1a7f87811b0c7f1a190c07011c1b7f1b1a190c0701551c7f9c9b998c0c551f7f551d1c1b08077f55871a087fd5559b991f1e7fd59f991e1d7f551f1e9d9995881d1d1a7fd5559d88811a167f8319157f551d961d167f,0x815037f081d157f95881d077f8308017f1d011a087f1d8881011a077f1d1a19077f1519037f150703991d191a197f951d077f871d1a7f19071b1a7f]) (.S [0x1e1f1d7f1e1d551f7f9f9e9d551c7fd51c1b7fd5559c1c1b1a7f9a1b197f551f1e1c9d1d1d197f1d1b1a999d1919157f1d19951515077f])))⟩

noncomputable def tab : List Ct := [E0, E1, E2, E3, E4, E5, E6, E7, E8, E9, E10, E11, E12, E13, E14, E15, E16, E17, E18, E19]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0 : okC E15 = true ∧ okC E18 = true ∧ okC E16 = true ∧ okC E10 = true := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c1 : okC E2 = true ∧ okC E11 = true ∧ okC E13 = true ∧ okC E12 = true ∧ okC E0 = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c2 : okC E14 = true ∧ okC E3 = true ∧ okC E5 = true ∧ okC E1 = true ∧ okC E6 = true ∧ okC E17 = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c3 : okC E8 = true ∧ okC E9 = true ∧ okC E7 = true ∧ okC E19 = true ∧ okC E4 = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

theorem tab_ok : ∀ c ∈ tab, okC c = true := by
  intro c hc
  obtain ⟨h15, h18, h16, h10⟩ := c0
  obtain ⟨h2, h11, h13, h12, h0⟩ := c1
  obtain ⟨h14, h3, h5, h1, h6, h17⟩ := c2
  obtain ⟨h8, h9, h7, h19, h4⟩ := c3
  simp only [tab, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · exact h17
  · exact h18
  · exact h19

/-- The cell pairs of this leaf. -/
def grp (i j i' j' : ℕ) : Bool := decide (i + 1 < j ∧ i' + 1 < j' ∧ j - i + (j' - i') ≤ 5 ∧ i + j ≤ i' + j' + 3 ∧ i' + j' ≤ i + j + 3 ∧ ¬(i + j ≤ i' + j' + 2 ∧ i' + j' ≤ i + j + 2) ∧ ¬(9 < i + j + i' + j' ∧ i + j + i' + j' < 15))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cov_ok : covB grp tab = true := by
  decide +kernel

end OMA.P_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R5_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2

theorem OMA.solution : OMA.R_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R5_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro N d b s₀ i₀ j₀ k₀ bd rev tri anti isl fit pres i j i' j' hij hj hij' hj' ne hc sp sp'
  obtain ⟨μ, hμ, h⟩ := OMA.P_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R5_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2.mk_cf bd rev tri anti isl fit pres hij hj hij' hj' sp sp'
  exact OMA.P_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R5_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2.cover OMA.P_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R5_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2.tab_ok hμ (OMA.P_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R5_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2.idx_ch j hj i hij).1 (OMA.P_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R5_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2.idx_ch j' hj' i' hij').1
    (OMA.P_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R5_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2.covB_spec OMA.P_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R5_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2.cov_ok hij hj hij' hj' ne (decide_eq_true hc)) h
