import OMAReductions.R_Erdos504_erdos_504_variants_sendov_R1_H1_R2_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1
import Mathlib

/-!
# Two opposite pairs at slot 0: one group of cell pairs

Proof of Erdos504.erdos_504.variants.sendov.R1.H1.R2.H2.R1.H4.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R1.H3.  The group: i + 1 < j ∧ i' + 1 < j' ∧ j - i + (j' - i') ≤ 5 ∧ i + j ≤ i' + j' + 3 ∧ i' + j' ≤ i + j + 3 ∧ ¬(i + j ≤ i' + j' + 2 ∧ i' + j' ≤ i + j + 2) ∧ 9 < i + j + i' + j' ∧ i + j + i' + j' < 15.

* `mask` gives the directions that a word allows.  Each point has at most eight words.
* A certificate selects some points and gives a propagation program.  The kernel runs it on two packed
  numbers: 34 bits for each pair of points, eight masks for each point (`cert_ok`).
* A certificate excludes each empty class that it does not use (`cf_cert`).
* The exchange of the signs and the reflection `t ↦ 1 - t` are symmetries of slot 0 (`Cf.comp`, `Cf.refl`).
* `covB` checks that for each pair of cell pairs the 11 certificates exclude every empty class.
-/

-- Credit: @bigdegenenergy

namespace OMA.P_Erdos504_erdos_504_variants_sendov_R1_H1_R2_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3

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

noncomputable def E0 : Ct := ⟨4, 12, 73, 0x898879786a6967666564636261605e5d58575655545352504f4e46454441403e3a34333231302f2e2d2c2b2a2928272625242221201f1e1d1c1b1a181716150e0d0c0b090807060201, 0x6ff61fdc073441ffff7fde07bc6, 0x2a9f77dcc331887fdf77dde3bb8c, (.X [0x3e463e7f2149217f0246027f2049207f2749277f4148417f1e471e7f1b471b7f3646367f2947297f] 16 25 16 (.X [0x1d11067fbdbebcc0c487c8888614117f14163f343b3d3a0f40432d48414411097f1f068609893f343b3d3a07031d8e453640430a8a483e0892353c04184641c144311a117f,0xbf16147f3f44147f1f1a0e7fc0c816117f9f9841097f8a4848097f8ec11d117f1f181a097f9496878f41097f161f0f1811067f] 58 60 256 (.X [0x202e3b357fa39e9fa5a0a6adc9b4b1b5ae3b2f1f32344925261d362d24382b2c2335331e20312e1abb14161f320949ba1d110f383e2b2c121e1720311a3b3d3b7f,0x323b327fa5a6adc938357f9fa5a0a6adc9b4ae3f3b7f1416af1f060134492526031d0e110f0b243823120427331e1720352e7f14161f3f493a25261d0e2d242b23121e173b357f,0x492c037fab3d2d7f2c3b037f2b4914161f0609343a25261d0e112d244842472b23123c331b1e172a41201ac9af49492e7f49492c7f2e3b3a7f4903322c7f9da09fab38327f1f491d2b2c20b2033b327f,0x9d3d237f] 31 72 64 (.X [0x3dba3aa5258707a626b9399d8e0e91118f0fb636c0408b0bada4c848b838be3e880847a39212b535bc3c840427b39bc64690109e17a222c141ae2e9a49207f,0xf36400b483e0847230446101e22411a49267f093f343b3d3a0739364048383e0842353c334622412e492d7f94149616af2f85059f86068909bf3f8101b43bbd49207f,0x1f06bf0134bbbd3a25031d0e110fb636c0400bc848b8be3e2b2312b504c6461e41492e7f1f3f343b3a4048353c3341312e20177f14162f051f06090125031d0e49267f,0x353c102e1a2325237f0506093f1d0e114024480847231022411aa52f053f013b3d030f36400b2448383e08473504274610222e2526257fbba5a6a3b52f2e7f14162f492e7f,0x3d073936403e08ab46352d7f1f343b3a0333311d147f14163f3a2503400b483e3c22231d7f14161d110f0847101e1aa3162f063f3b493a26030e110f400b483e084725237f,0x18191b102a411aba94969f89879d918fc888c2c7ab9298b3999b909e97a2aaa0b19a3a3a347f949689bfbbbdba87918fc0c8be88c292bc9097a2c1342d7f3f3b352d7f,0xc649387f9fc9a59dadabb3a0b138347f383e18b13d347f94969fb4c9a507a69d0fadab189ea0b13d3a7f3d40383eb3b13b347f44c2423a06093f3d070e110f40480842123cba423a7f,0x194610bc94969f86bfb4c9a587a6839d8e918fc0adc88898999097c1a09a3c3c3a7f3c34337f393eab46382d7fa5a3352f7f19a23a2225227fc845447f4548c44444427f163c173a337f87be49387f,0x86bdbaa587a6839d8e8fc88898999bc6909e97a09a403f7f1416051f06092507031d0e110f40480818194610411abfba3f3c3f3d0739030f403e080418bc3f3c7f,0x3b362f257f413f3b7f949686bba587a6839d8e9188ab849899c6909ea0b19a3e3e3d7f94969f86baa52587b9839d8e918fc8be88849899c690c19a3d3c7fbe4848407f949685403f7f,0x4925261d0e11918f40243e472b233598202e1a9a48067f14161f06093f343b3d493a2526031d0e11402d243e472b23353c1b1e1741202e1ac84848457f4048413a2d7f,0xf362d3e353c184617202e41407f3f3b3d07030f36403e3518462ec114161f09bf3f34bb3b3d493a071d110f2d353c1817202e1a4148417f1494961f9f3f3b3d48067f,0x493a25260348097fbdc9a5a6b9b6ad38b888b599909eae463e7f1416071d11082b1819101e2a20311abe141625031d0e3635c6462e3e403e7f16343d493a0726030e41407f,0xbec7aba3b5a0b1ae1a9a0e0e067f14161f06251d112e3f3d7fb4c9403f3a7f969fb4c9baa508b319103f3c7f14161f0609343b3d49c93a251d0e113c2eae1a413f7f14163f3b48097f,0x493a252603910f0b2488084710231a7f969f86bfbbc9baa5a6839dc08ba4c8be47c72baba3a031b11a0e7f14161f1d11472b1720311a8e9fbbc9a5a6839dc0a40e067f,0x1f1f1d7f9dc8c7aa1f1a7f141625261b1e17201a48407fb33f347f8691140e7f2d46407fb4c9a6adb397a0403c7f1a06037f043e387f013b3d493a2603360b24383e35272e251d7f89493a269d91251a7f163b231a7f,0xbbbdba87838f8b0bbe92b5b1ae14117f471a107f94491d7f171f0e7f949e261f7f9d8e9a491f7f343b493a262d38472b3527331e172a20319f9481bbbdba83b68bb8b5a798189eae1f1d7f,0x8fc098471a7f49352e23117fbbc983c7abb597a0b1ae110e7f8ec7989b9e2b207fb4ba9d8eadb8c7abb598b3aab1201f7fbfbbba83b511067f96bbba838bc8be9ba01d1a7f94261d7f9616b414117f,0x8bbeb5b3ae1616147f141f1d0b7f013b0336403e35462e491e7f141601343b493a0336402d483e084735462e261e7f249e261d7f9d279a261f7fbfbdc0be14067fb147207f9689342488352e26147f,0x9b241a7f9b9a241d7f09111a3f3b7fa23a1d7f3d403e077f3e48147f923a177fb4c9403a7f49261a097f9224147fb4bb3aba918fadabb5b331b117167f343b493a2d2b35331e17203196bfb4bbbd87838fc016147f,0xbc0f087f0f353b317fb3403f7f2016117f083e3c7f8589919049257f989b9e31207f8f9840077f878f9840087f3a0f403e3c184610087f053a403e083c184619107f053a403e083c10993a1922197f34493a241b7f92241a7f,0xa5403f7f3116147f3a3c087f2625097f9e3b347f3a16147f922b177f9b9e34207f9b9e3a207f183e347f3117127f4916147f313e187f342d352e24127f493a2b353116117f3635462d1e7f9e2d207fc792aa491b7f1d1e483e7f8f3d077f493f057f313a0f7f043d2e7f850f087f,0x922d177fbe16147f3e1d147fbd1f167f3d3e167f3b3e3d167f0f3d3b7f94893a117f913a1a7f9d9a3a1f7f0f08403a7fba97a040347f9e40337fb4b3402d7f852d49407fa33a1e7f4925057f2506057f3b3e3d147f8316147f3d3e147f141f1d037f9234177f880825237fc90840257f,0x353b167fbb16147f94893b117f913b1a7f20403e7f2526097f2649097f0f3a2b7f083a1e7f49883a097f898f3a117f913a1a7f9a3a237fbb16147f878f9049057fba16147f3a3b1d147fbb3b1f1d7f3b3d1f7f8316147f140911037f3e40167f403f167f111a037f92352d7f3a3c0f7f] 31 45 1073741824 (.S [0x8428257f044638257fbb4809037f098188088425037f251e1d037f1f09251d1e16037f83160b7f0b1f167f032e1d7f3804462e257f013ba503360b48c82e1f7f9f9d2e267fab35207f013b033635462e1e7f9fa69dc8359e2e207f,0xc6382d7f3938463d2d7f2d493d7fb9b846367fc636357fb6c6351e7f36353b1e7fc93d3b7fc9b69e3b1f7f9fc99e3b147fbb14097f09483b7fc61e087f4625087f9e08037f943b317fb13b357fb5312b7f9e08017fbb481f7fc81f037f011f1e7f01251f7f1f28257f1f25a82828047f,0xc639387fb8392d7f]) (.S [0x1e2a20b1163b3a1112173135317f96919297b135207f2038337f38352d207fb13d387f3433a0b1382b7f16343b3d3a110f8f383e1233172e2b7f03271f7f9f27207f96918f402d383eab352733972e207f,0x3b3d3ec792189baa342b7fc73a2b7f031f167f34333b177fb447317f8f3d317fc7929baa3a317f9e342b7f34332b177f202b2a7f163d3a110f47c712181b1e1720312b7f963a8fab3b317f3b310f472b12181bb131177f,0x873e167f493a8f3ebe3b167f91493a7f9691923a177f963a8f3b177f3b9234177f1735347fbe16037f9e3e207f17400f7f3e189b9e9740207f9740337f409733207fc7403a7f34403a2a7faa3e2b7f968f973b2b7f9691c7929b97aa3a2b7f3a8f3d2b7f,0x9b1baa47127fb4c9c0929baa473a7fc7929baa3a117f3a16117fc9c7aa12117fc9c7929baa11107fc991c7929baa100f7f49400f7f114047121b102a8f49400f3d0f7f8f3d3b7fc049077f40874940073e077fbe49167f,0x9b9a19187f191b1a98183e187f983e207f18191a9b1b341b7f9b342a7f341e1b7f341b401e7f9b9e402a7f983e2b7f3440ab2b981ea0203e2a7f2a493e7f3449402a7f1840187f181e2a47407f401b491b7f409baa49477f9b34127f34c947127f,0x9a1b197f])) (.S [0xc80e067f868e48057f480d057f05488d0d190d7f05060d0ec84848087f0506488e0e1a0e7f4810087f480819107f0d480810990d48c8191c197f0d48199c1c1f1c7f1a1d0e7f0e1a1f1d7f1d0e1c1a9f1c1f201f7f1f1c49207f])) (.S [0x461022442ec84848417f48c141413f7f140509131d451140480819461041bf94899d918ac8c29b9e95c1a03f3f3d7f94893fbf9dc591c0438ac8b59b9e95c144c4ae3d3b7f,0x152048087f9489c9939dc5918a88c2c7999b46909e95c4a0aebd48407f43443d357f45483f3d7f948589bd939d918a48c888c2999bc6909e95c4a0403f7f3d491345400819c848197f,0x4548447f834723841e152011087f471b19137f1f13031d0b2447231e221c20998593838f8ba4a3c6a21919107f9da4c7a3999b9ea2a010087f1409131d11244723191b101e2248087f,0xc40a097f8f1d107f201d197fa9c7b098991e1e1d7fa9c7b098999ea01d1c7f889023197f231c1f1d294723301e209c9f98a01c1c197f471b190f7f3b3f117fc309087f901d197f453d2e7f4640057f09480a7f3d49422e48457f4448097f,0x2dba3a423a7f3c42377f3a373cc24244427f49492e7fae49357f49110b2e3b357f4911352e433b7f433d2e7f3b3d352ec33bbb491135b52e4344437f3b494342352ec44911422e4445447fc3c4110a7f91c30a097f,0xf0847c718191b101e201e7f110847191b101ea0c720201f7f47209f1f1f1c7f2424237fa39824227f242318a2982222197f332d0b7f373c377f2049207f20c949492d7f490b33342d7f490b3a347f343a3449ba3a2d7f,0xba995471b7f1413030f0b294710159b14030b291b1e1b7f030f0b1846a49493918f98999bc69024241e7f241b1e157f94141383918b88a929b09b9515471e7f030b24469e11201e7f,0x4468c0218460c0f0c7f0c0b240223468f140f130f7f24190f7f838f8b19137f110f08191093031d110f0b24231314137f13030f0b24081015147f141303110f0b081047157f9493838b471b7f,0x360b3546b3b73333307f8823147f8814137f3733b03030297f30a9302947297fc619057f3646367f34031d360b233533c685914646047f460c047f1d2314107f140b242313107f8439027f4646027f394682020c028c0c027f,0x9946037f1104037f03119846047f83918b8446367f0bb683918bc6463636357f0439367f2415117f840439387fb98438377f393804b73737337f8f90241b7f180c047f83918bc6b635347f83b68bb534337fb433340337b346337f,0x91231d7f9924187f1998a418180b7f911d107f949d91a4a3100f7f141da42423130f7f9993240b7f94939d9111a424a31819900f0b7f14131d110f18108b9d91a4a398990b0b037f1d0b2423181946037f,0x9123137f132324117f2414117fa313087f132314087fa4248814107fa4a311107f9024197f])) (.S [0x2649277f49a72727257fa649257f492627a5c949a72525237f25262327c94949207f4949217f49a121211f7f492527a323231a7fa0491f7f4921209fc9a11f1f1d7f9fc9a11d1a7f1f491d21239ac9a31a1a117f]))⟩
noncomputable def E1 : Ct := ⟨7, 7, 57, 0x7f7e6261605d5a595857565554535251504f4e4c47444241403f3b2c2b2a292825242221201f1e1d1c1b1a1918171614100f0c0a0908070302, 0x727ffd09788001f37ffd1978c, 0x6bfe6990d32200effe6b98d3320, (.X [0x238027f0138017f1f391f7f] 3 11 4 (.X [0x7352f7f130c027f8210047fafb0b2b308047f86b2b38513047fabb4b5b6b007047f89888687853838047f3813102a272034352e308232b22f2d2b3633b32c0c047f] 43 46 256 (.X [0x1f281f7f999a9b9eb924217f9596b9a29f2f287f15271a022f1b1e193928217fa0281517162220211a1f1b1e1939a81517161f39282c287f15311716a72720a8281f300aab29392f2c7f,0x241f157f2a28177f24201e0a7f1e21207f2f1f177f31302c277f272b28227f31302f2b7f15381310122720091c081a0214321b192b0c3311b9aaa939391f7fa2a33939217f1517399f2a29281f7f] 20 56 16 (.S [0x2421207fb8978a82a923227fb8a782a3b322217f38b8aa222720b00223afa93339217f1c15127fb893979092a227a798a0891c9ca108889ab082a394b2af9ba4992bab8cb39139157f,0x9c889a8430b08294b22faf99a98c87b9b32b2b277fb89a8ab29b99b9b324207f0a242c207f2c273138043002322f2b0c332ca795b89390928808840a948c872727207f2039277f,0x3330297fb8848a2e2d7fb88a3331307fb0312f7fb9302b7faf39277fb1b8a28884b0b287b9b32f2b7f302f2c277fb8ae84b32d2c7fb8a7ae84b0ada9b32c2b7f31222e302f242d292cab95b1b8939092a22b277f,0x10120c99382732242b0c3933191a197f271b1a107f0b98181a187f3810180232190c339a3818241a1b1a7f381310181a020c1c1b7f381310181a02141b0c11391c7fb8888487302f7f292c297f,0x2a082e300a0738047f311310122a222709082e1a04300223322f1b242d192b290c073933b88a3838037f380b037f03388b0b180b7faa3838317f38272b8c0c190c7f1a100c7f38271a2b19107f,0xa38317f13161012040c82131610122a1a231b0c390238027f171622300a2f242d29b217162709082faf24393233327f171622270908300a322f242d293938337f93131738047f,0xa233297f222339a933292d297f2933302d7f080a2d293332307f97179616a222b9322f7fb8b2b909087f151709398897b08a0808077f9788b08a07047f9396901292a79a9bab0c027f2a0a312e7f2a2e38317f,0x2339aa040a2a2e2a7f911c147fa727ab2b15147f95a79cab14137faab2b317167f1732961616137f90911b137f1516271c141b2b39119396a7ab911313107f2b1a107f9396a79a9bab100c7f088a33307f3329237f,0xb938237fb8b323027f23392a027f822a047f8817157f3332227fb9382a7f24b339327fb239277fb932227f82391a7f2b27127fb938087fb039277f3912027f272b391c127f921c117f911c1b7f3339177f9b11107fb933297f2715127f3913027fb930297f38170a022a17aa2a237f,0xb938097f383332097fb88299b339327f89b932087f3230087f893032b933087f330a087f8a0a33327f33170a7f888a3332177f992b247f3938337fb83839277fb9381a7fab19127f2b15127f8a1932247f172439327fb932307f17b039337fb339227f97a28a33237f,0xb92b197f99ab39387fb92b027fb8829939337fb339097f3938027f]) (.S [0x2b83838037f380b037f3838017f3881010b017f0338018b38010b0f0b7f38010b8f0f130f7f3882020c027f0c10027f020c13107f0f10020c930f1314137f130f15147f13930f8f149439157f])) (.S [0x143311050db232322f7fae3838317f83b88badac31307fb183b8938f96908bb78c302f7f302f310338130f100b3032372d0c36af95b89390928e863594b2a4ad8c91852f2f2c7f,0x68cb939058d0d38047f153103130f17161012180e213406352e0b04302524372d0c073639050d2cb83838337f95b8939796928e869a9491858d323813161ab233327f,0xf1716101828211f398bb198a8a1aeb0a5afa4adb9ac0b0b037f130f1716101821060b25240c07390538037fa10bb025a5afa437adb9ac38317f9515939092128e0e38047f,0x8ea8a1b4b5ae9fb0a5afa4b7b98dac0f0f0b7fadac362f7f15120e0635142f3911052c37367fafadac37307f1517120e340635302f2d36392c38377f37312e7f8506047f1a98180b138b180b7f,0xb59fa5afa4b6b9ac15147f95978ea8a1b4b59a9fa5afa48cb6b9ac14137f1517160e28213406351f25142439050d2c938b13130f7f1310120e07110d8f83b89397960f0b7f,0x83b8b5b7b6100b7f8d17127fa8a1a6b4b59fa5afa4b68dac12117f928ea8a1b4b59fa5afa4b6ac11107f9796928ea8a1b4b58b9fa5a4b9918dac100f7f928e863939157fa8a1a6b415147f,0x10120e350b1f14240c39342c7f282e242d2cb4150338130f171610120e280b1f14370c07393435347f1513171628341f14392cb5151310120e06140c0739053536357f,0xe0c3928217f15131610120e210b1f0c39a82834287f9a8c16137fa69fa5afa406057f97969f2f247f1513171610120e060b142f0c39052c247f3810120e060b0c3605352c7f15131716342c7f,0x25142f24370c070d2cb939391c7fb91c1b7f9cb91b1a7f1c1b399a1a1a187f1310382e7f0338130f17100b39372e7fae372d7f0b37362d7fad362c7f03312e7f2439127f9a8c17147f15120ea53939217f151316101228217f,0x2c9f151310120e28a83406af0c332cac1f391f7f0338130f1610262e0b1a302514942f240c8c07330d8d39150338130f171610120e28213406352e0b1f30b939177f,0x30252f248c0c07331617167f95939690928e8b2c287f0e0b34287f959390928eb48bac281f7f1516120e39287f252439147f131610a60c39217f968ea6a5a48c211f7fa11f2821262524339f331f7f,0x30252f240c390d2c13107f171021861f252f240c8739b3850d2c16137f83b88bb0a5af130f7f13160f7f331a167f13100e26061a140c073311050d96033893130f90100e0b1a17167f,0x383033a5959390928ea686948cb32525247f959390928ea6a58cb324217f070c037f0338302f078c2130252f24070c100c7f17130c7f0d100d7faeb0a5afa4ac100b7f033817212e0b1f13107f,0x261f2f39330e067f062f338e282126252f24332c0e120e7f0e26252f24332c15127f120e26252f332c39157f0e110e7f0e26330d14117fa6258d17147f170e262533110d16147f83b8160b7f31a531257f,0x21280e7fac382f7f242c0e7f8f2e0b7fb938357f97330d7f8b342d7fb739357fb938257f90380c7fa533317f97b993380b7f0738167fb8b4b507037fae0710037f100c037f97380d7f9638137fb8130c7f9638057f0b312e7fb930257f26330d057f3833058d26330d110d7f86170e7f,0x332e177fae17107f2e252f8c2c38107f8734167f9038137f9397073338167f83b8a6b316057f8516067f16a6b317067f390b037f8f342e7f8f3435077f838bb739387fb9302f7f83b8af39067f1716391f067f1f0e067f1f25067f250e067f25240e7f1f24210e7f,0x96300c7f8c302f7f2f100c7f2f2c107f2c1f107f2c39107f0c25177f1f8c3925107f2513107f343916037fb43439160b7f0397b40b300cb938167f38933025167f9625147f389396309425177f2526177fa617167f2633177f972633167fa514137f8f34077f1633257f,0xb938347fb934037f83b8390f7f39370f7f8fb937347f0f3439377fb9340b7f39350f7f830f34b58bb739387f030b38347fb4b938177f3830177f838b39387fb938307f97b930167f97300c7f])) (.S [0x1d399a9db9391a1a197f1a1d399919190c7f1c1a1b1e191db93939177f3939157fb93917167f1739961616137fb915147f95b914137f151614399396b91313107f9396b9100c7f13161019398c99b90c0c047f,0x1b1c1a7f1a1b391c7f9c9b391e7f9bb9391e1d7f1e399d1d1a1c1b9a1d1a7f]))⟩
noncomputable def E2 : Ct := ⟨13, 13, 59, 0x8b8a6d6c6b6a6968676664636261605e5d5a5958575654534b4a4948474544363534333231302f2e2c2b2a2928262221201f1e1c131211100f0d01, 0x3fdf67d80fb0007fdf47d00fa002, 0x7f1ffe07fc44000f1ffe07fc6, (.X [0x193b197f373a377f1c3b1c7f] 15 20 64 (.X [0x2d31333a361d0a047f0435320226172705371203012b3438392d3133063a36100a7f048435320282088817058537b70a8a09912c032b3438392d3133063a8e3615107f,0xb717047f1415117f17150e7f090a057f120638307f120c39367f120639317f87853a3a047fb9ba830c0a7fb8b983ba8912107fb5b8b6b7b9ba06047f35321e26172737090c122b341f38390a047f] 45 50 8388608 (.X [0x1b1527207f193532201a1e170f090c181f0d302114133b1b1d152e277f199935322920a01a1e9e242617af27a70f11ac122a1801811f21a11425a5133b1b1d15332e7f,0x301a177f35332c7f35271e7f9893221b7fafa5352e7fbb9d9f29277f81a59e30277fa3a13b3b207f9a98bb9fa6302e7f979a9b99bb22207f193532021a07170f09031814133b27207f] 20 22 134217728 (.X [0x383039143133253b36ba3a3a027f9418177f3aba08027f023a0e087f02083a8e0e150e7fb9b883ba898f150f0912033438393a3695201a222e2f12232a18343094313a0e361517157f,0x3538177f3639177f963a157f841a157f1935201e222e2f0f092c232a0334ba3a347f] 53 57 33554432 (.S [0xb5a02087079e1ea2229717ae2e2f85058b0b8f8a0a898c0c9111ac2c9212a323aa2a839818b4b8388d0db030b9399414b131b3a5258606bb3b9010153a367f,0x8b8a96098c91920398388d313bbb90953a047f071e2e2c303325063bb80407050b1611063b3839387f35071e2e050b16112c183833253b3a397fafb4b139367f840499193a367f,0xa5bb909509037f071e22170b0f1112232a181425063b1536317f19201a1e22170b0f0a16090c111223180d143b10153a037f070604037f9e8983b8b9b1bb05047f9a071e97053a047f,0x2e27112c1833253b1594b5a09aa2aea7a3aab0b1b3bbb614140f7f99a09aa297aeafa7aca3aa98b094b1a5bb950f0f097f99a09a9ea297a78f969192a3aa989409037f,0x9b3b1a7f3b1b9a1a1a147fb5a09ea2aeafa78f89aca3aab4b0b9b1b3a5bbbab69518177f99b5a01a9ea2aea78f89aca3aa98b0b9b1b3a5bbba17147f971419201a1e179436147f,0x20a0879e22a2aeafa78b8f169689912cac23a3aa81b48db039b994b1b3a5bab610953b187f19071e17050b0f0a1609112c121801380d3925063a1015bb3b3b1b7f,0x9283b4b8b0b9b1b386bab69095251e7f35b5072e2f27a7050b0a112c122a0134380d30393133b325063a3610153b1e7f050b0a09110338393a1096391618167f99b53b187f,0x30302e7fae81a5302c7faeafb439357f39352f34393ab5aeafb43535337fb534b8b9bab6332c7f352e2f3430313336acb53583b4b8b9b333bab690952c2c257f2a271e7fb587aeaf8b91ac251e7f,0x83383931253b3a110b7f3a362e7f36302e7f36332e7f2f2a812e257f12150f7f19050b090338393b3a16117f2a312e7fae8b8f8991ac9283a59531307f0f0912030131063a3615b08b9192388695302e7f,0x152a237f2a31237f0f3a382c7f3b9519177f8381b12e2c7f2e2f2c257f9ebb2a227f999e9798bb9523227f232a313a15a2999798952222207f192217153b207facb33a357fb807057f191e38b839b93b0b057f190503110b7f,0x8aba903b167f3a332e7f393a38337fb1ba3b227f1514117f9ebb23197f233a22197f8f89ba19147f2386ba901019177fa2a319187f071705180d06101599170f092314063a101595193b197f312c1e7f3b312a7f19172a237f,0xbb2a1e7f99313a077fb1ba07037f070d037f033a0d7f2a31231e7fba0d0c7f83ba0c097f0c0d12097f89b1120f7f0f17127f03342e7f2f342c7f2c3a347f0fa53b15342f7f2e2f0f03253b3a1539347faeafb439337f2c2519157f3a2c257f9eac3a317f830d0c7f,0x3938257f9139057f3a302e7f9ea5bb3a387f813a30257fba0d0b7fbb3a2a7f0607382e7fae92b8a507067f191e2e30313a067f879eae85b8b0b9b1a5ba06037f030c067f2f8a2c25903b157f953b237f2317157f05bb3a311e7f810a037faa251e7f,0x861e197f8619057f191e3b057f1e853b3a7f8f2f257f0f95312f7fb1952f2c7f25342f7f2fa5342c7f343a2c7f86302e7f07ac063a2e7fba2e257f2539347f07ac923906bb3a31257fa5312a7f03381e7fbb3a147f83891e147f193a057f343a257f9018167f312c257f2538037f,0xa50b037fb112077f3125077fb10b037f3130037f312e077f8330067f2539117f8783b925067f872e067faeb0a506017f010a067f9019097f913b1e7f19911e097f31253b0b7fbb0b0a7f89013b1e0a7f89190d7f83251e7f1989831e0d7f8a8d1e037f891e057f831e067f0a0d3a1e7f,0xf2f2c7f2f8f2c0f180f7f2c18190f7f8fac18107f8f19107f192c183b107f3b11107f3b25117f911125157f1531257f2f95310f7f31120f7fb112097f310b097fa5110b7f]) (.S [0x9d2b247f242b3b1d7fa4ab9d3b1e7f243bbb251e7f252c1e7f1e25ac2c332c7f1e242b251dbb3b3b1f7f9f3b267f262d1f7f33352c7f1e243b1dab2b322b7f261f322d7f262b1f2db23235327f322c33b5323536357f35323a367f])) (.S [0x2b132418157f8720187f20223b137f3b991919177f1d18157f2087918d933b3b187fb5b2a0a4b7abadb3bbb69d18177f1817193532202427182b2d33133b1b1d9799b5a01aa7b3bbb61717157f,0x33133a1a1b1a7f021a073711180d21133a36153b1b7f0435320229201a070826222e2f2737112a18341f0d28302d2133133a0e1b361d15bb3b3b197f1b17157f931a177f86953b177f,0xa1bab69d201f7f0435320229200726222e2f27372a343828302d2133063a363b1f7f911b157f35322d33133b3a1b1a157f0c121a177f35020822170c123a0e159a35202227211b1a7f,0x370d33133a361b187f0d3b277f9d22207fb507a7b4b313bab61d3b207f84b5b28788aeb78a8cb4b88db0adb386ba26261f7f352e2a34383033271f7f9a27217f9aa721207fb2829aafaab4a8201f7f,0xe3610b284878a8c98abb88d8693ba909532322d7f84b5b287b78a8cb4b88db38693ba902d267f35a43438332e267f3b1b117f32b226342dad330686120c7f2712170c7f353202071b187f,0x36130d7f35320207370d333a3618137f353336953b187f2286ba3b137f3226273433060c067f848c86ba8e3434337f848288b78a8cb486ba8eb69095333204350208370a3438333ab233327f,0x8288ba8e3b1a7f1217127f0407aa063a3a367f8482878886ba8e36357f040208370a34063a0e361015b5a6adbb3535327f9d291f7fb93a387f393ab83838327f3532273733360d077f3532073733130d7f,0x7083433060e1d3a367f35343336b70435b53207260a2b2d33b3063b1015373a377f04353202201a0708262227370a2a2b342d3306133b0e361d1015ba3a3a397f043a347f,0x1537357f02080e36337f353337047f282f207f2028342f7f2026222f271f282d3b1db404060e1d3436347f35a6adbb37327f320726273b86b5a7b4b3b60606047f3532272b3433061d3a047f32023a367f,0x9d15950e0e087fa486bb0e8e9d909508027f023a087f3632077f35ab332d7f3533267fab8635327f2d33307f262b302d3bb3040207080a2b30060e10153335337f020708260a2b342d33063b0e1037357f,0x931f127f0e3b267fa6bb3a327f878637367f82a7b7b3bab607067f1f13921212107f8e3b117f24a42babb313933b1d9d150e7f953a087fb3ba1510087f8892b3100e7f2411122b06131d10158ea4a6ab86bb0e087f,0xbb0e10153a337f3a34277fa0a7bb3a077f023a37077f2733077f8487ba33067f0635337f358737067fba3b067f2e332b7fa49f9d29267f292a30267fa6302d7fab30352d7f82130e7f2a28207f3436067f333635067f8a33027f201a22270a8a2a133a027f,0x2a20027f33323b0e7fbb32207f323a207f20272a1f027f20271a027f1a1f22027f202213027f2b350e7f1307027f0e3b357fb5b20e3b347f023a227f9d34227f34133a1d3b227f829ab493bb9d221f7f222a291f7f153b337fb52022b43b3a7fa00a3b3a337f,0x2d0e241d7f292d9d2e247f2e2d0e1d2b247f240e1dab2e0e2b332b7f06320e7fb206047f32260e34067f869d34047f32ab3433047f8486330a7f8a33107f9033157f8432067f26350e7f353433063a267f3a27267fa73a027f3a2a267faa3a027f2720027f,0x33a6b32626067f260e067f0e3b267f26063b340e7f8e0e341d7f9d342d7f1d2e2d7f9d2e267f1d29267f2926241d7f])) (.S [0x33b83839387f383a397f3839ba3a3a377f3ab73737357f3a3a367fb63a357f373a36b5b7ba3535337f3537383ab3b8ba33332e7f])) (.S [0xbb19187f1918bb3b3b1c7f3b9c1c1c1a7f3b991919177f3b3b1b7f9b3b1a7f1c3b1b9a1a1a157f983b177f19183b9799bb1717157f191a173b959abb1515107f]))⟩
noncomputable def E3 : Ct := ⟨4, 12, 72, 0x89887978686766625f5d5c58575655545352514f4e4d494645444342403f3e3a393736333231302f2e2d2c2b2a292827262524201f1e1d1c1b1a191716150d0c0b09080706030201, 0x1c4b1fee27dc6cffff1fee03bce, 0x7fdf51940ff8007fff75dcc5b98f, (.X [0x1946197f2946297f4045407f0245027f1e481e7f2448247f0145017f0647067f0445047f2f482f7f2548257f1f481f7f] 4 11 4 (.X [0x3b3241047f8441057f4545057f3c3b41087fbdbcbb83820f057fb9bebfbdbac0c1c508057f47454441403f3ebd3dbc3cbb3b3a393837363534333231302f2e2d2c2b2a29280f86820c057f,0x83e2e7f0839307f083f2f7f860f0c7f3d3c41047f] 3 4 256 (.S [0x37363534333231302f2e2d2c2b2a2524232221201f1e1c1a19181716020184464544c0363534332d2c2b2a1f1e1c1a19181716131211100f0c08020405047f,0x4545047f848231017f45403a393631302f2e2d2c2b2a81464031302f2e2d2c2b2a2524232221201f1e1c1a19181716131211100f0c080104453d3c3b3a39388404017f,0x48463d3c3b3a3938373635333231302f2e2d2c2b2a252422201f1e1c1a191817160201c5c6c4bd3dbc3cbb3bb3b232aa999897969291908f8c88858245047f,0xc08053b3c3b7f4846443b383736332f2e2c2b2a2422211e1c181211100f0c0805043d3c7f48463c3b383733302f2e2c2b2a2524221e1c191211100f0c080504453d7f,0x484643423534332b2a281f1c1a1211100fb7423c02373b377f4838373635302f2e2c2b25242221201f1e1c1abb46433736332e2b2a2221201c1a1211100f3c3b7f,0x11100f0cb446403a3831302f2e25241211100f0c023437347fc64636b1b0afaead2dac2cab2b2aa5a4a2a09f1f9e1e9c1c9a1a1918171693131211100f0245017f,0x32312d2c2b2a1e1c1a19181716131211108f0f8c0c0245027f372e2b1c7f4846373325241f1e1c1a1211100f0c040234484631302f2e2b2a25241f1e1c1a12b4342b7f,0x8f880c027fc6b6b29c9a8f8805027fc0bab9b8b7b6b5b1b0afaeacaba5a4a3a2a09e9a19181712810c047f999897928f8c04027f131211100f0c08050482463a3938363545027f,0x11100d8fc6c0bdbcbbbab9b8b7b6b5b1b0afaeacaba5a4a3a2a09e9a938d8b84810f0f0c7fc6bdbcbbbab9b8b7b6b5acab9e9a99989796931392121190100c027f,0xc6c0bab9b6b0afaea3a2a19c9a0808057f3a393837363231302f2e45057f8108047fc5128b08850f047fc69514137f4623151493130f4637332e2b2a2822201a19181713128f130f7f,0xaeacabaaa8a3a299989692918c8b8281100f7fb8433c7f333b387fb1b0afaeadac46462b7f389f9a372b7fc0bdbcbbbab9b8b737b2b1b0afae0f057f462e2a22211c1a191817128812087f,0xb8b7b6b5b3b2b1b0afaeadacabaaa89897968d8b828112117fc8c6c5c3bcbbb8b7b5b3b0afaeacabaaa8a2999796928d8b828111107f8c12107fc6c5bbb8b7b5b3af100f7f,0x8146127f454443423d3c3b332a281918171612110d0c02c64646157fc8484643423c2c2a1e123b387fc6ad2a1918171602017faa37347f8d18107fc64615147f353b387fc8c6c5c3c0bdbcbbba12117f,0x40bd3dbc3cbb3b3ab838b737b636b535b333b131b030af2fae2ead2dac2cab2baaa525a424229f1f9e1e1c9919981897179616918f8d8c8b8808848246127f,0xa52c2b7f48c5453cbb3b38b735b43331302f2d2c2a25241f1e462b7f3d363130251f17160f0d0c0b0804020119187f3631181716110f0d0c0b080402810146197fc848c54346127f,0xb339357f4233352f7fab3b357fab35482f2d2c2b2524221eb54342392f25243538357fb32f2b7fb52d2c7fa8372a7f4831302f2e25241f1e2b2a7f403a383731302f2e2524342a7fb72a46347fc8bcb0ad2c2b7f,0x39383736353431302f2524b3c3c2c0bab1b0a8a5a49233332a7f454443423d330801462a7f9122197fad48357fc8b1b0a5a4332b7fa82e2a7f483c3b382f2e2c1e7fc8483b382524221e352c7f,0xaa923a387fc8c3c2bcbab9aa9238377f422a372f7fc8c6c3c2c040bab9b8b5b1b0afaaa8a5a49237337fb6b534337fb7433c7fc643423caea2a1a09f9c9a3b377fc63b337fbb3348403b3ab337337f,0xb12d027f312d8c3a027fc8afacaba49e3c387f823a057fa5a4a240017f4045407f44c036b1ad2d13120f0c0802453a7f853a047fc5a5a4a236017f40362a843a017fc545938f8c888584820281013a397fc3b93a387f,0x9796928f88812f2f2e7fc8c6c5c4c3c0bdbab2b1b0afa8a5a49f9e989796928f88812e2a7f484031302e2524372a7fc8b0afaea5a4a23d317fc5bd988f31027fc8b61392312d7fc52d027f,0x120f0c08363a367f3b2812462e7fa59f3b307fa532307f45443c3b32a51817160f083d307fc5c4c0bdb2b1a3a1a09a989796928f8881302f7fc8c6c5c4c3c0bdbab2b1b0a5a09a982f2e7f,0x9e9c9a3c307faf433c7f3d3c2f3b2f7fc8afa4a2a1a03b2e7f8c403a7f4831302f2524222e127f0131187fa5a4a2a098928131307f1f1e1a13362d7f312d2524221f1e1a181716130fb6444340133a367f,0x43422846377fb7463b7f44923d2f7fc3352f7fbdb2ae482f7fc343c2382f7fc8c6aeaba4a2a1a09e9c9a923b2f7f444342403a3835af4844433d3b322c2b1e1c1a922f3c2f7fc8afacaba4a23c307f,0x201e1a0b011617167f3c36302524231f1e160f0c0b08040118177fb743387fa5a4a2a045317fb635347f93450f7f9a3b2b7f2448247fa5a4a2482c7f9f9e9a93452d7f9c302e7f9f2e2b7f322b1f1e9c1c3b2e7f25242f2c7f,0x881a0f7fbc17047f1c18170d7f8d84170c7f201a8d8c84170f7f84170b7f3644437fbab644087f88360c7f44360f087f4408160f7f048b170b160b7f36178b08160c7f45443d3c3b30242322200f0c0b0896363024232217167f,0xc0bdbcbbb6b2b1b0a5a4989796918f888122127fbbb0a5a49f9e98978d881c127f48403231302524221f1e1c012e127f922e287f28372e7f3742287fb742387f3643127f3843427fb643357fb8b543377f901a0f7f,0xf3c247f18221c7f9822117f45403632312321201a17160f01a4c848c5c0bdbcb6b2b1b0a5a09c9a97968f812424227fc8453d3c3632a5a4a1a01c9a1a160f88083b227fc8c522127f,0x23a0201e9a1a9701250f7f450f32257fa330257fbdb2483c7fbdbcb2483b7fbdbbb21e48257f4830a5c5c0bdb6b2b1a3a09e9a978f812525247f25241f1e881c177f971c0d7f8d1c187fc8453d3217163c247f,0x1ca0c5a4a39e96139020200f7f442f08403a7f0116087f23201a0130167fc4a09a9688300f7f1a160845307f3a2fc040400c7fbab0af44407fc4368c88400f7fb0a01f9e9a1a45257f4036310f7f40363130250f7f,0x171f1e7f8f23137faf443a7fc43a087f93231a7f1a20137fa31a167f23219aa31a1a107f231a20107f1f25177f231e1a20167f1c1a083b217f3b3024217fbaa3a108017f08361a7f9a360f7f36010f087f1e1a1345207fbba421207f21203b23211ea0201c7f,0x24a32323217fa321087f88211c7f88211a7f23211c1a30087f3044087fb0442f7faf44327f32482f7fb2483d7fc83d247f2323167fbd24167f88230f7f24231e167f23961e0f7f8f1e177f]) (.X [0x8d07067f8283120e7f280e06037f110e1005027fc7c6aba9a8a4a3a29e9d9c9b9998959492918e8a87810606057fc747c6aba9a8a29c9b999895949291908e8a0a870786068105047f,0x8329287f83150e7fa747067fc70d077f] 5 12 4 (.X [0x2b292524221f1d1c1b1a18171512100306037fc8c6a9a79f9d9b9a99989796959491908a8947067f482b272524221f1e1d1c1b1a191817160386472b291083060d067f,0x2b2983484606037f] 9 70 262144 (.S [0x23c848481e7f4848247fc824237f482524a3c848a52323217fc81e1d7f482523a12121187f48481f7f489f1f1f1d7f481f1e9dc89f1d1d1b7fc89f9d1b187f48211f1d1b98c8a11818117fc8a198110a7f48211811470a7f,0x23a523254825c848257f]) (.X [0x9897968310097f4827262524232221201f1d1b1a19181716111047097fc848c646a626a525a424a3a222a1a0209f1f9d9b9a9919989717969515949190108909470a7f,0x9998968f8d86831a1a177f1f22251a17482b2524232221201f1e1d1b1a141397c8a7a6a5a4a3a2a1a0938f8d86831717107fc8a7a6a5a4a3a2a1a09f9d9b9a9910097f,0x15141a167f1a18100f7fc6aba9981c1b7f2b1e1d14901b177fc8c6aba9a7a6a5a09f9e9c96951b1a7f2423211b1a462b292423211e1d1c1b191815149ac8a7a6a5a4a39f9e9d1a177f,0x2625241f1e1c159d1d1d1a7fc8c62424237f484625241f1ca32323207f242520137fc82222217fc8a5a29f2121207f4825242322211f1ea02020177f292b1c187f1d1f1a137f241d17107f1903170f7fa0981e1b7f,0x8f2b1a7f99291c7f93481a7f46461c7f9627177f1f481f7f2548257f989048177f272625201f1a1713100d0603c84848247f251f481d187f9c999548481e7fc8c61e1d48462b279d1e1d7f] 20 27 16 (.S [0x1d1c1b1a191817142548257fa525a424a323a121a09d9b9a98189794481f7fc8a09a97941f1e7f149ec8a59f1e1e1c7f482524231f1e1d461c7f19c69f9e9d4646157fc6461f1e1d1c157f,0x9c48247f1c22147f9d251e7f9723207f1946197f2514211b7f9c221c1914a2192224227f1d1b1a1814a11d182123217f221c1925247f21209c1c1817941425237f242322211d1c1b191814a523a121201e48257f,0x1d481a7fc81d1c7f481d251c7fa51c147f251c1a147f94141a107f48251d211a7f90a11a187fa118177f1a171019187f1a181710991922197f10981821187f9a25217f1a1017147f25171b147f1b21177f17a11723217f]) (.S [0x979391908d86832525247f26110d0603a4c848a6a59f9c9993908d832424227f482625241fa2a69f99938d8322221c7fc89446157fc84846a7a6a5a4a2221994938d86831c157f,0xf9946291514191c197f462726191811061e1c7f46271c19181106481e7fa79f1f9e9d9b9a999391908d868348257fc8a79e9c9b98979126257f48272618110d0603a59e9c9a9925247f,0x16100d06031d1b7f9d26247f2b2726241c1b1a18171311100d06031f1d7f2b241d1c1b18119f2726241d1b1a18171311100d06031f481f7f4616100f194629151412109919157f,0x8d18107f471d1716090618117f47291411100f0d09982b2927140d0603181b187f181716110d06a79d9c9b98912727267fa7978f8d86831d1a7f2ba7a696938d86831b177f272618171d1b7f,0x16110f14107f471a16100f15147f161b157f8f8d1d137f931d1b7fc796158f14107f1514931b107f1446157f86832b297f2b1c1803a9471c1106032946297f830346127f4729121106c6a92994924646197f1b1418107f,0x979686031d0f7f2b1d171a0f7f168f1a107f861d187f831d0d7f86170d7fa72717868303180d7f1d1817110d7f2b29a71d1c180f8d11067f8611097f8f8911107f290647117fa99147147f1718117f17168f1a187f9a8f18107f1a1814107f,0x108f0f0f037f032b0f7f832b067f862b297f86291c7fa91c117f91861c187f1c27117f9c1c9127187f989127167f279698911616107f8629117f96271d7f2b0f17037f2b170f18037fab2b291c118318067f2ba71c181d067fa786061d177f8f2b1d7f]))) (.X [0x46242322211e1d1c1b19189ac8a4a39e9d9998968b841a1a177f4846242321201e1d1a0b0401978c8b17170d7f461e18171613108dc8c6a4a3a09e989796810d0d067f,0x1d1d1a7f9220177f1946197fa01e1b7f4519181612110f0c0502c646461c7f98201a7f4646157fc64615147f18200d0c7fc8c61c1b7fc69514137f461e1514939e1313107fc693100d7f8c8ba019177fc8c6a2a09e9c1b1a7f97211a7f,0x8c46177f98221b7f8b180d7f8d1e137f8c21207f999248481e7fc8c6a31e1d48461e9d1e1d7f] 3 10 4 (.X [0x145017f0245027f4620191817160201c54545047fc545810b047f] 0 1 256 (.S [0x9996928c11107fc69998969291100f7f100f461918171211108f0f0f0c7fc6469998979212911190108f960c027f8246057f1211100f0c058246191817161211100f0c0245027fc502017f,0x1819187f1846197f908c19117f1146197f8c170f7f2423222120c848481f7fc81f1e7fc89f1e1c7f481f1e461c7fc848a424a323a222a121a09f1f9e1e9c1c9919981896168c46127fc64698968c12117fc611107f,0x1818107f9018177f90170d7f232221187f9821177fc8c69822217fc8c6a2989721207fc69818200c7f9720167f484622211816a0962020177fa121a0208d170c7f4618160c7f8c16200c96201617167f1618177f201716100c19187f,0x2448237f4824a32323217fa321187fa348227fc84824227f48242346227fc622197fa2182322219819187f]) (.S [0x989712117fc6979211107fc69291100f7f461211108f0f0f0b7f810d0c7fa098978d0c0b7f0c0b18160f0d0c8b9897968f0f0d0c0b0b017f0f0c0b81201817160f0d0c0b0145017f45a0989702017f,0x978220167f1601a0962020177f828120a0170c7fa0178d160c7fa0970d820c017f170c16017f8c81160b7f200d0c0b020196200b011617167f160c0b020118177f1719187f181746197f991997179846127fc64612117f,0x120027f81200d7f01160d7f0117167f8117027f820220177f8d200c7f])) (.S [0xba22222197fc89e8b1c197f482423221e1c991919187f991918177f9718167f201918179616160b7fa4a3980d0c7f988d0c0b7f1e1c1a191817160d0c8bc8a424a323a222a0209e9c9a960b0b047f,0x8d18177f98960d0b20177f1a1817160da02023207f201a19180da3201a190d0b2324237f23201a0d0b48247f99241e7fa424a3a09a8d8b481e7f0d0b9ec88b1e1e1c7fc848a024227f24224824a2220b7f,0x8d23187f18200d7fa323a0180b7f0b19187f1918170b7f1918160b7f1918161a0b7f1a17168d200b7f8b201a7f1a19230b7f])))) (.S [0x1514c64646127f4646197fc69c1b1a7f461c1b9a1a1a167fc612117fc6921211107f90110f7fc619187fc69918177fc6999817167f461a1918179616160c7f15141311108f9594930f0f0c7f161514130f8c960c0c057f,0xf930f1314137f130f15147f1446157f95159414461c7f9c461c1bc6461b7f]))⟩
noncomputable def E4 : Ct := ⟨4, 12, 66, 0x898879786964625f5e5d5c5857565554535251504f4e4d49434241403f3e3a393231302f2e2a292827262524201f1e1d1c1b1a19181716150e0d0c0b090807060201, 0x214f1ffe20fc607c7f1ffe07bc6, 0x7fdb46d04df1007fdf77dc47b880, (.X [0x2340237f1340137f2440247f1d401d7f2742277f0841087f2242227f0541057f023f027f] 49 50 536870912 (.S [0x2ca32c2340237fa340257f2c2523c04040247f40a4242d247f4040267fa5402c7f402523ac2c312c7fa6402d7f402624ad40242d312d7f402d2c24b1402c3132317f40312c33327f]) (.X [0x2f34027f8230017fa93f3f347f373602332e7f0c043f37332f7f0c043f0134307fbfaf9b93908c878483828134337fbfbbb73736b434ae9f9b92908c8784838202810133327f] 3 11 4 (.X [0xbdb7b6b5858210047fb8b1b2b9bab4bc07047f34302989888786853f3f047f413f3d3c3b3a3938b737b636b53534333231302f2e2d2c2b2a29282726252423100b820c047f,0x7382a7f073a337f3736352b3c077f] 3 62 67108864 (.S [0xc040bbbab9b838b434b333b131ad2daa2aa626a42423a0209e1e9d1d9c1c9b1b98189796169515941493139111908f0f8e0e8d0d8c8b06058381013f3f047f,0x1311100f0e0d0c0b0908073f037f403a393833312d2c262423133f3b7fc040b3b1adacaa2aa6261b13073f347f41403b3a393824231615141311100b09080703bf84413f7f,0xc0b8b1ada49e98969594918f8e8d880c0c0b7f402d241b18171615141311100f0e0d0c088bc0b1ada09e9b989788810b0b037f41402a2623201e1b18171615143f037f,0x8310100b7fb1adaca63b337fc1c0b9b8b1ada6a09d9c96951818177f414038312d26201d1c18161597b9b817170b7fc1b9b80d067f013f077fb9b88d06057fc1c0b9b8b1ada6a4a3860505047f,0x8d13127fc0bab9b8b1adaaa6a4a3938d12117fc1c0b9b8b1adaaa6a4a3a0969593928911107f41403d38312d2a262423201e1d1c1b1816151413121109080590bfb9b8100b7f,0x403e3d2c23181311100d0c0908073839387f403e3d38312d2c2624231813110d09083a397f403938312d2c26242313093b3a7f8f8d23137fc0bbbab9b8b1adaaa6a4a38e13127f,0x110d0cad39032d382d7f401e161514131108032a312a7f402a2624231e1c1b1816151413110d0c3138403e312d2c2a2624231e1c1b18161514131110090807b838317f,0x4040257fa5402c7f4025ac2c382c7fc00f0f0e7fc08f0e0d7fc0b1ada48f8e0d0d0c7f134040267f40201e1d1c1b1816151413110908070503012d40262423201e1d1c1b1816151413ad2d267f,0x140167f41bf3fb939b434b131ad2daa2aa6a424a0209e1e9d9c9b9695940f0e8b0b8303810140413f3d393824231615141311100f0e0c090807050403c040137f,0x504943f312d2a26201d1c90100c0b070403011415147f3f312d2a26201d9818149111100c0b080704030116157f3f312d2a261c1b18151411100c0b0807040340167f,0xd110d7f413fbd3d38201e1d1c1b160c0b8785058404030114107f4038312d2a262420908815117fc1413f3d312a24201e16150d0c050314413d1811100d0c08079414117f,0x9080705030140267f1d401d7f09088107037f881e0c7f94903f0c7f070c037f3f0807038c1e1808070c100c7f98888716147fa09e1881100b7f038f230f130f7f413f3e3d380705038d3e312d242318110d7f,0x38b1312d052440247f91881e107f871b147fbd2311057f0841087fada6a398888741057f312d2685413d312d24231811050d057f110807402a7f9120167f98913f107f9c9b31267f3f3d393834312a201e1140267f,0xbf14047f830e0c7f901c157fbf1b0b7fbf1b140b7f0703aabebda39188872a2a267fa6392d7fada639317f9c9b98382d7f390703b1c1a39895949188878531312d7fb9b8b1a3959491852d247f312d26a43940247f,0xaaa6a3a09693890808077fc1bfb8b4b1aaa6a3a0989693918d89888107037f410908078110037f1811100c037f8815147f883d057f81180b7f83230f7f2318131110037f2338037fa338247f913f0d7f3f0339267f83130e7f,0xbf3d312a1615870514087f8814077f34261b9814013f077f90201e7f98901e117fbeb8a69309087f180d11077fbfb1aaa6a0209e9b9811087f11082a2623201e1b18161514131188c1bfb8b108077f,0x1c1b9891011e1e107f201e1d1c1b013f107f3f38201e1d1c1b0118107fbf3f908718147f3826201e1d1c1b16140198bfb1a09490851818117fb108057f3826160d14077f8716087f312a261615087f,0x8716107f38201d98161c107fb8b1a6a09d96901c1b7f881b077f881b117f383126201d1c169b9188871b1b187f261b34077f382a26201b1e117f31201e187fb4a69b07017f1b0710017f38312a26209eb81d1e107f,0x8726087fc1382a2496898826117fc13891888726187f989126207f312a40237fa340267f88261b7f31261c187fc1a3898826137fa6201d7f209da61d1d1c7f1d1d107f9326207f98939120107fb818167f382616077fb838201d989116107f,0xd38117f8d38077f383d0d7f383e0d7fbebd382a7fbebd2a087f9138187f9838317f2a9831087f9831057f180541317fc1888531237fbe38097f8738267f8726167fa3312a7fbebda3882a117f9138247fb141267f8938267fc1312a8926087f]) (.S [0x35b4b333b232b131b030af2fae2ead2dac2cab2baa2aa929a828a727a626a525a1a09f9c1c9b1b9a1a99199818971793139212911190108c8707823f3f047f,0x1f1c1514131211100c0737367f403635b333b23231af2fae2e2d2c2a2827262524201514131211100c073f377f3736352c2b251a19181702bfc040b737b636b53f047f,0x2c2a262524201f1c1514131211100c3536357f40312d2c2a25201f13120a090887c0b5b4b3b2b1b0afaeadabaaa09f0707047f403532312e2d2c2a272625242037367f,0x100c070482403231302f2e2d2b2928272625241c1b1a1918171514131190108c0c023f027f30100c07023f347f3332312e2d2a272624201f1c1514b54033312d36357f,0xc0b7b6b5b4b2b1b0afaeada8a7a6a5a4249c9b9a9998979515941493139111900c027faea711100c070236327f362e271514131211100735327f84022415141311822b027f,0xa6a5a4a2a1a09f9c9a999795939211107f111040312d2c2a262524201f1c1a191815141312110d90c0b5b4b2b1b0afaeadaaa7a6a4a2a1a09f9c95948d10100c7f,0x100f0e0d0c072d312d7f402d2c2625241c15141312111007b13135317fa8120737337f401310027fc0aca5920a097fc0aca58a09087fc0aca58a8908077f151413110c7fc0b5b1aeadacaaa711107f,0xd0c2d267fa5312d7fb0ae4040247f402220161514121110a431302e242d247f4240282625242221201d1c1b1a1918171514131211100f0e0dad40242221201514131211312d7f,0x100c072e322e7f339c959431267fa82c267f1340137f3f36352c251a1918171312110f0e0d0c0a02c0aaa9a8a74040267f4240312c22201d1c1b1a1918171514131211100f0e2d267f,0xb1acaaa8a7a6a5a4a2a09a9897938d12117f303f0c7fac332e7f423635221c181715141312110c272e277f424028272625221c1b1817151413121110ae33221514131211322e7f,0xa0209d1d9a1a99199818971791908f8e8d8c878240137f2c25130a7f0a133f363533312c0a0793c2c040b6b5b3b1acaaa9a8a7a6a59998978e8d1313127fc2c0b6b512117f,0x3331302f2e2d2221aca8a2a1928a2c2c257f423f36353331302e2c2a2928272622210a0740257fc242bfb6b5b333b131acaa2aa929a828a727a626a5a222a12140137f,0xb0aba9a8a49897948c2727267f1918171211100f0e0d0c401a7fb0afa89b989790872e2d7fc2bfb5b333b0aeaba9a8a7a2978c26257fb5b0afaea822212d2c7f2d2c3f3635ac2c177f,0x1f1c1b901718177f1719187f211f1c908d8c19117fbfb5b3b0aead11100e0d0c40267f9c9b9897908730302f7fb09c9b989790872f2e7f8f26137f922c0a7f181711100d0c1a197f2415140ca7c227267f,0xa829277fc0a5352c7f332a222131257faaa6a4a09f9c959435317fb5b3a5a2a1312c7f4030282726251c1b1918170c7f0c1819187f2b2227247f8e40127f8f1d1a7f3f211f11100c070297302827262118177f,0x8430077f0734307f36a09f352a7f3635b3a01211100c07402a7fc0bfb6b3aba2a19a989291908c872a257f8240177fb6402e7fb08c28277fb640357fc0352d7f2242227fa242277f9030177f302510077f0717107f8c19107fa8362e7f8229287f,0x8e1d157fa024167fa416157fb5aa2aa7a6a49d9b9615147f352a26241d1615941414107f922a1a7f8d40117f952a247fa837307f872b047f9a2a267f22208e1a127f0e40267fc03f077f8c1c197f3f370230297f4029281c1bb0100c3034307f,0xa837297f92332c7fc03f297fbfb729027f903f307f90300c7f40298c30027f8230047f9084300c7fc03f177f261d400f7f40261d1a0f7f1d8f1a0e7f261d1c1a190e7f1c8e190d7f40261c1b19180d7f1b8d180c7f9c2a267fbf402c7f8d1b187f8d8c18107fa5362c7f,0x9f1c1514100c07352a7faa35257f2b0c35267fc0a6a5a49c95940c35277f2a362b7faa36257f35a50c36277fa736287f2837367f0d40267f8740027f352a2682400c7fa4332a7f0c37287fa433317f352a268c40107f40352b2a3f107fa736357f,0x908c1c187f1f1c1b177f8f261d7f26998f1d0e7f261d1c0e7f26988e1c0d7f261c1b0d7f1c9715148d1b0c7f1c1b300c7f8c30287f8c28277f3340127fb30740357f332b22201026247f24222098151491108c2a267f2b2624a0352a7f,0x2b249291872a107f902a187f10982a1826187f98260d7f8d26197f211f1c117f982a0c7f988d260c7f9121177f2a26150c7f91871f177f211f911c177f2a2697151c0c7f99260e7f2a26140c7f99261d7f92201a7f208e261a7f9a260f7f911c107f2a261c187f,0xa13f1f7f9f3f2b7f3f2b351f7f9f3f337fbf9f33077f339f35077f35331f20077f2040077f9f072b207f2b9f870735207f21a22222207fc0b5b3aba28720127f3322202a127fa09f872b2a7f35332b222024127fb5ab9224107f35ab2a107f,0x22a121211f7fa11f117f211f2a117f213f217f])) (.S [0xc01d1c7fc09d1c1b7f401d1c9b1b1b177fc01a197fc09a19187fc09a9918177f401b1a19189717170c7fc013127fc09312117fc0939211107f4016151413121190c096959410100c7f4017161514108cc0970c0c047f,0x1094101415147f141016157f15141040167f96959440137f1615141310c040401d7f40401a7f])))⟩
noncomputable def E5 : Ct := ⟨4, 12, 82, 0x8988797868676664636261605f5e5d5c5857565554535251504f4e4d484744434241403f3e3b3a393835333231302f2e2d2c2b2a292827262524201f1e1d1c1b1a19181716150e0d0c0b0a09080706020100, 0x1dff1ffe19fcf2ffff1ffe07fc7, 0xfffff6fc8db900ffdf77dccfb9cc, (.X [0x4b514b7f2852287f2152217f1c501c7f2c502c7f3f4f3f7f2f502f7f034f037f2252227f024f027f3452347f0a510a7f044f047f2752277f1f501f7f] 4 13 4 (.X [0x8c8b8a864f4f057fb4c3bdc4bec5bfc2cfc909057f514f4e4d4c4b4a49484746454443c242c141c0403f3e3d3c3b3a3938373634333231302f2e2c2b2a120d830e057f,0x830d057f3c3343097f41403649097f4a4140362a48047f4b424805047fc1c083c212057f] 3 4 256 (.S [0x302f2e2827262524232221201f1e1d1c1b1a190302018452504f4cc6c5c4c33938373231302f2e2221201f1e1d1c1b1a191816151413120e0903010405047f,0x2e82525046444334333231302f2e2827262524232221201f1e1d1c1b1a191816151413120e0d09050204524f4241403f3e3d3c39383736343332318404027f,0x1c1b1a19030201cfd0ccc242c141c040b7b636ae9c9b9a99959493928e8d8985834f4f047f843f027fbebd0d027f8d024f4644433f3e3d3c3a393834333231302f823c027f,0x444341403e3d3c38373634332f2e27251f1817161514120e09054f52504241403f3e3d3c3b3a3938373634333231302f2e272524232221201f1e1dcf4f427f,0x120e0905030102017fd252d0503a3938b232b131b030af2f2ea7a5a4a3a222a121a0209f1f9e1e9d1d1c1b1a1998189616151413128d0381014f027f52504c454f427f,0x2221201f1e1d1c1b1a19181615141392128e0e0d034f037f41403642057fd2d0c4c3bfbebdbcbab9b8b2b1b0afa7a5a2a1a09f9e9d989603027fbb013b2320120e8103017f,0x999896951594149313928482810e037fd0bbbab9b8b6b2b1b0a099989695949392898105037f4e4c44431816151413120e0d090504835250363231302f2e27254f037f,0x1c1b1a15130b0a89d2d0c5c4c3c1c0bfbebdbcb6b4b3a7a5a4a08482810909057fd0ceccc2c1c0bfbebdbcbbbab9b8b7b2b1b0afaea2a1a09f9e9d9c9b9a0e037f,0xbfbebdbcbbbab9b8b4b3b2b1b0afa7a6a5a4a3a2a1a09f9e9d98968d84828112120e7f8219037fc1c012057fb70d037fb7ae9c9b9a959493920d04037f50433c37332e25248924097f,0x84838214137fd0ccc0bdbcb8b7b4b3b0afae9f9c9b9995948e8d84838213127f50433c3837332f2e2524231f1e1d1c1b1a181615141392d2d0c6c5c4c3c2c1c0120e7f,0x8512047fd2d0cecdccc5c2c1c0bfbebdbcb8b7b4b3b2b1b0afae9b9a998f8e8d84838215147fd2d0cdccc5c1c0bebdbcb8b7b4b3b1b0afae9f9c9a99958f8e8d14137f,0x3734332f2e272625241f1e1b1817161542417f3f3e3d3c3b3a3938323130989695944f057f8a0b097fcc1b157fcf13057fc6c5c4c3c2c1c0bfbebdbc38b3181615141312057fcf8d12047f,0x9403d7f5245433d3c393834332f2d272625242221201f1e1d181716c0504e4d45433c3837332f2e25241f1e1d1b1a181716154041407f52504e4443403d3c3842417f,0xbcb89c950b0a7f8f1b137f3e342827263d387fd2c6c5c3bdbcb9b8b4b3b0af2ea7a5a3a2a1a09d1c1b1a0e047f4dc4bc413d7fd252504e4d4c42413938372f2e2d1b1a191512403d7f,0x13120b05383c387f504e4d4c3938372f2e2d2c221f1e1d1b1a19181716151413120b09bc524c473c403c7f1513120d7fc3bcb4b3afa7a542407f12093f4f3f7f8350127f12094f3e7fd00b0a7f,0x50433c372827262221201f1e1d1a1915130e382f7f525034332f2e2c282726232221201f1e1d1c1b1a1918171615141312b8504e4543332c2318171615143c387f,0x8b0b890984838250157f4e4d4c47424140372e1c1b1a191514130f0e0b03d0bbbab9ad50502c7fb4b3b2b1b01550502f7f3c332c187f5018ac3c3b3a392c382c7f433c332f1f7faf52387f,0xc242c141c040bf3fbe3ebd3dbc3c38b737b434b333b232b131b030af2faea828a727a62625a222a121a0209f1f9c1c9b1b9a1a9919989493928f8e8d50157f,0x45c3c242c040bf3fbe3ebd3dbcbb3bba3ab939b8373431302e2d28272622212019130e502f7f463f3b321b1a1913120f0e0d0b09040214501c7fd2524e4d4c4550157f,0x841b137f46453f3e3b3a3231221a1913120f0e0d0904021c1b7f4e4d4c4745434241403f3e3d3c3b3a39370902502e7fa2372f7fbc2e0350387f523433302827262221202f2e7f52c5502f7f,0x45413f3e3d3b3a393230272622212019120e0d0904021b1a7fcfa39b9a99928532317fcf36b23228a3239b9a1a991992850331307fb0312f7fb8b0522f7fad3c2f7fc6c5928e8d891b137f,0x4e4d4c4645434241403f3e272625120e0d09050399524645433f3e3d3c3b3a393832302f2726252221201d0d8202191a197f8e1d1a7fc6c5231d8e8d841a127f52461b1a7f,0x4e4d372e12097f4e4d4c3b3a39370919127f84371a7f46453e3d3c3734332e1a0d047f464537048d372e1a0d190d7f524e4cc646c54543393837302f2e2221201d1a8d194f99190e7f,0xd04f4e4d4c474241b3afada5a49f9e9d19989796120e090503403c7fd047bc40377f4037474543403d3c393804b7ceccc7c5c395928e8937372e7f8e302f7f8e231a7fb8342f7f8532197f,0x85848382023d3c7fd045bcae953d377fcfc3aea4a39992853b3b3a7fcfc3bbaea4a39992853a397fd2cf4fc33e3dbb3bba3aaea8282726a39919928e85833939387f393c397fbcb839377f,0xcfcecdc4bfaea6a4a3999592898584823e3d7fd24ec3be423d7fd24f4ec442b4a7a619120e090503413d7fd252cfcecdc5c3c2c1bf3fbe3e34a8282726a399928e893d3c7f,0xc5191209423e7fd28344417f463f231912053b327fa346027f462e3f027f32242319bb4e464544ae12053b3f3b7f4e3b321209bfd2cfc5c4aea7a6a5a4a3999592898584823f3f3e7fd23e3d7f,0x446457fc546447fcec6c5bb92894444437f4e4c4645443b0ec3cecc92894343377fccc543a295843c377fcec58e38377fae453c7f2e1b503c7fc7bc50377f1f501f7fb483433d7fcfcdc7c5c4c3523d7f19154f3f7fbe4e427f,0x2726382e7fd2c3c040b8b333ad2da49e18177f4033a39718167f43403833272625241817961616127fbfa44e097f4340332f1e7f33382e7f4c474140337fb246057fcebb92894545447f2319920e850546457f,0xa2958e8984823434337f4e4d4c4740b41513120f0950337fd2d0cecdccc5c2c1bfbeb6b4b0a8a7a6a2a1a09593928e898482332e7f5234332827263c2e7f453e3d3c3428382e7f,0x23200e0339307f18ad2d392d7f525034302d28272625242320b9342d2827260e03393d397fb44d417fccc752347f5228272533157fd241a7a6a2a1a03440347fd2cdccc7c5c2c0bfbeb634337f,0xad40347fd0ccc7c5c4c3958e3d347fb341347fd039347f8e34307f4d302d09b44d4c474544434241403f3e3d390904023452347fb6b4b3a828a7a6a5a4a3a08352307fd252282726252439307f,0x4c47150f503c7fbc1850407fa2a1a09d402f7f9d93332f7f4e4d42412fa7a6a5a4a222a121a0209f1f9e1e9d1d189616951240337fb3af402e7fae403d7f3d502e7fc0bd50397fc0bc95453d7f98402d7fbc473d7f,0xe034c437fd2cfc5c2c0bfa9a8a7a29a99928e8984838225157fcecd93928f33157fce9c9b94928e8b38157f5245423f3833282725228f04023c157fc31b154c3c7fc34c3d7f4ccc3d3c7f3c470f7f,0xa0209f1f9e1e9d1d9616921289090340277f4f3f262423201e1d1a191816120e0904030252277fd252cfc5c2c0bfa8a3a29f9d9a9998928e8984838227257f4e42124c437f,0x2828277fa5a49f9e9d989229277f4f1a0e2027207fb442417f420936347f3652347fc2b68e8352417fd24f42b4a6a49e9d1a1992120e090341277fb436357fb435277f4f23120e27217f4f42413529a6a4222140277f,0x8532237f52cf382221201d85230e7fcf928e8523137f1333237f93330f7f0f3c337f8f3c1b7f921f147fcf921e147f9b3c387f1f1e9b38147f9b380b7f948b381c7fa2a19f4f277fa41a191241267fa641407fb8b352287f0228227f523833a88228277f,0xc1a9a0991d1d127f0112097fc5bfbeb4a7a08209047f098112047f46453f3e3b38322625242221201f1e1d1816040123127f3f3b9232197f999232057f3b32a5a42221201f1e1d1816014f237f,0x263f197fc5bea44e3f7fa61a027fb4a71a1909027f3e3427023f097fce99893f127fc5a44e3b7fc53f3b197fce993b127f12463b7f463b32127fa009017fc343c1c040b8b3a9a59f1e1d7f1e1d434038332925201f1e9d1d127f,0x89201a7f1a26207fa02026197f409a9926127f4340383326252416127fb44d3e7f4dc54e3e7f453ea2928e2222217f89453e7fa2211f7f22219fc3a4921f1f1e7fbe22197fa219027f8e21207f2721a0c09a998e20201d7f3e273f197f,0x291812241e7f4e41291f1e181240247fa54f247fcfc024127f4245127f4ec21245407fc045097f4240c545450e7fcec28e8945127f92453e7f8e45227f453e22127fc545928e22197f452227197f52443d9927037f428327097f402720097f,0xb34e4d7fb34d347fcd34097f3442097fd2c3b442337fcecd43c23833127f4e4d421241337fceb341247f244f417fa44f257fcf25127f43383318127f43121f187f1812251f7f1f181229257fa59f9829247f4341383329251f181e127f9e41247f,0x3dc44444037f8344437f03c343430e7f83443d7f833d0e7f443d52037f83520e7f4343427f523d380e7f8e38127fc2388e8343127f0e034e437f384e0e7f8e52427fc3b84e337f]) (.X [0xcac8c7c38807067f2b2a15100a0f05037fd1d0c7c4c3bc9c9b958c8b88878306057fd151d0cb4bca4ac3bcacabaa9c9b959491908f8c0c8b0b8a0a0988088707860605047f,0x832c2a7f8314107f83160f7f9144437f0c0b06037f8bd10f067fc8cac7c311087fcac8c7c308077f] 14 79 16 (.S [0x6d151510b7f8b51147f51510a7f86510f7f8a51137f510a50137f510b50147fd15194938b0b8a0a06500f7f]) (.X [0x8e500f7f] 29 30 16384 (.S [0x4f0904510a7f8a8951067f86510f7f51068f0f1a0f7f510912097f514f090419127f514f120d09049951191d197f9d8a51137f511d0a1a137f51130f0a9ad1510f1a1d1a7f511a19130f9d191d1e1d7f1d191f1e7f,0xd19127f19128d99920d0d047f19120d4f047f0d04cf4f4f037f4f191209047f834f057f4f0309057f4f050403894f04090a097f]) (.X [0x50501f7f9895521f7f333c1f1c7f382f1f1b7fd2d0bcb838b3af2f229b1f1e7f] 3 12 4 (.X [0x3f4f3f7f024f027f034f037f504241403f3e3d3c3837332f2e0302cf4f4f047fcf4f820d047f] 2 78 262144 (.S [0x909057fd050cecdccacab95948c8b8a8905037f161413929612120e7f502c2b96161514920e037fc206037f4e4d4c2c2b161514120e0c0b0a09060583502c2b161514120e85034f037f,0x4e4d4c4b4a4847424140372e2b1c1b151413110c0b0a06d05050187fd05018177fd09817167f501817961616127f4b4f4b7fd0cecdcccbcac8acab9594918c8b868a4f057f0b0a890a097f,0x918c0c8b0b8a0a860650157fd050ccc4c2c1c0bfbdbcb9b8b7b4b3b0afaeacab9b15147fd0cc4cc4c1c0bdbcb9b8b7b4b3b0afaeac2cab2b9c951514137f9314127f4fd0504f7f,0x6501c7f524f4e4d4c4a4847444241403f3d3c3938370c0b0a502e7fd252cf4f4c44c242c141c040bf3fbd3dbc3cb939b838b737b434b333b030af2fae9c1c9b1b50157f,0x4d4c4847444241403f3e3d34bcd0ae9c9b3c3c377f4f4a47444241403f3d3c3a393830b7cecdcccac7c4ab95948c8b8a37372e7f4b4a484241061c1b7f4b421b1411501c7f,0xa42417f2f502f7f504a4841403d3c3837332f2e2c2b1514110c0b0a4f427fc2c1c0b8b7ae4f3f7f38372ebfcfb83f3f3e7fcfc4bfb83e3d7fd2cfcecdc8c2c1bfbe3d3c7f3d3c524f4ebc3c387f,0xc0bab9b03838377f52443e3d3c39383433302f2cc0504e4d4a483ebc3c3837332f2e2c2b1c1b15140c0b0a4041407f504e403d3c3837332f2e2c2b1c15140c0b42417f,0x2e2c2b1c1b15140c0b0a403c7fc8c7c4bc523d7fd044ae9b943d377fb0ae44397f4c2e39347f5234302f2eb94c4434393d397fd252504e4d4c413938372f2e1b14403d7fb9523a7fb93a387fccc438377f,0x3130afd050403c1b142f382f7f5033302f2e2c2b1b14b84c44332c2b15140c0b0a383c387f4d48413c7fcecdccab95948c8b8a3c377f504f4e4d4c484742413837b3af2f403c7f,0x333c2e7f3d3c33ab382e7f4e4d48413d7fb34c387f95332c7f34332f2e7f4a48b32e2b14502f7fc4c0b450307f4c4240337f15ac2c382c7fc0bc50387fbcbd502f7fb952307fb052317fb0312f7f504038307f3d2f4844423d3934af392f7f,0xc4bcb8b7ab8c0c0b0a7faf42407f4c443c382b150c7fd09b4a377f8a0b097f448c37157f4a48c4401514110c50337fd2d0cecdccc89434337fd2d0cecdccc8c4c2bdb49c9b95948c332e7f5244343c2e7f,0x402e1b14110c06c4d0cecdccc0bcb8b3afae9b9444443d7fd0cecd4dccc848c7c4b3943d347f4e4d4c484744403d52347fb452307fb052397f8c44377fccc4bcb8b737ab2b0c0b7fcc4c0b0a7f,0x8c38337f5033af3d387f3daf44387f4f4e4d140cccd0bd4c4c447fd047377fb747447fd040347f4a4844337fd04e4d4c4b4a4847b79b14110c06443c7fd0bcb8b7b3af2e9b444e4d4c4b4a494847c444407f,0xc29c33117f42339c3c117fbd48477f4b48c7cb4b4abd110647473c7f4e4d4c4b4a484714110c06503c7fc750407fd0402e7fae40387fbc2e50387f8c3c387fcf4e4d7fcfce4d4c7fd048bd47473c7f47cc3d3c7fab8c38157f9538337f,0x332f064a427fbc4e427fbd4d3c7f4f4e4d42483c7fc24a407f4b1b064a3c7f4b421b06cac2c0bcb3af9b4a4a487f94331c7fca403e7f4a40483e7f4ecb4bca4a49c0bebcb3af9b48447fc4beaf483d7fb3483c7fcac833117f,0x3c4f4e7fbc4f067f864f427f86423c7f863c1b7f9b3c147f943c1c7f9b3c2f7f3c9b2f147f942f2b7f2b382f7fab380c7f0c3c387f4e140c4c3c7fbc4c3d7f3d4d4c7fc44e3c7f4b4b487fcb48477f1b14332f7f2f1b42337f4b4f4b7f4fc41b14064b3c7fcfbc4b427f4b3c4a427f,0x4acb4b4b497fcb49447f444e497fc44e3c7f]) (.S [0x2c382c7fae50377f502eb7373c377f2cb82c383c387f38372cbc373c3d3c7f3c373e3d7f14139212120d7f128d92120d0d027f120d82120d024f027f3d3c373f3e7f3e3d3c374f3f7fbfbebdbc3c928d0d82024f037f,0x2cd050502e7f5050157fd015147fd0951514137f9314127f50ac502c7f])) (.S [0xa928412120d7fd01111107fd091100f7fd091900f0f0e7fd0a3989791908f0e960e0d7f160d50221a19181716131211100f0e8dd2d0a828a727a525a424a323a29a99110e0d0d047f,0xd01c1c1b7fd09c1b1a7fd0a7a4a09e9c9b1a1a197f50241e1c1b1a9919190d7f5050157fd015147fd09514137fd0a7a5a4a09f9e9c98979513127f9312502524231f1e1c1a1817161514139214127f,0x841c117f04911c1115117f1550117f98521f7f52282722200d0904a5d2a2a09e9d9c98979693928a8925251f7fd2522725181716501f7f5227251f181716151312110d0a0904d050501c7f,0x510a068f230a0f130f7f2725242318170f0d16137f1a13120f0e0996272524120e0d09041617167f5225169313120e0d090418177f52171613120e0d0a090450187fa62752277fa752257f,0x9e9d271f7fa8a29f9d8d8a89842727257f8a230f7f840a097f23040e097f09048e23090e120e7f231816097fa5a4a31a84120d7f252423180e0d890416127f0a510a7f8a51067f86510f7f259218137f52272524201e17137f,0xa424a3a2a0209e1e9c9a130a7f522725242322201e1c1a138ad2a7a5a4a3a09e9c0a0a097fd2a7a5a4a39e9c8a09047f1c0a0912047f84120e7fd2a71a0d7f928a8925187f93220d7f0d28227f8d28277f,0x9224137f2425137fa524237f5227a62626237f262524a323231a7f241c1a127f5227252221a020201d7f921a167fd2a7a51e1d7f25201e9dd2a7a01d1d1a7f52272423201e1d169aa4a396921a1a137fd2a7a5130a7f,0x1325127f93251e7f2513201e7f251e1322207f2227257f2725201ea2201e132252227f9392251c7f13129c251c1f1c7f1f211c7fa252217f1f1ca1d22121207f9225247f93201e7f931e1a7f2152217fa222a1a09e9352277f13a7d22727267f]))))) (.S [0x1f1e1d1c1b1a9919190e7f1f1e1d1c1b1a19d05050157f5050187fd05018177fd09817167f501817961616127fd015147fd09514137fd0959413127f501615141392d09612120e7f501916128ed0990e0e057f,0x1e9d1d1d197f191e1d7f1d191f1e7f1e1d19501f7f9f9e9d501c7fd01c1b7fd09c1b1a7fd09c1a197f9a1950991b197f]))⟩
noncomputable def E6 : Ct := ⟨4, 12, 74, 0x898879786a696867625f5e5d5c58575655545251504f4e4d4645444341403f3e3a39333231302f2e2d2c2b2a292827262524201f1e1d1c1b1a19181716150e0d0c0b0908070603020100, 0x784f1f7e07bc60ffff1ffe07bcf, 0x7fdd47d447b880ffff77dcc7b98c, (.X [0x547057f0a490a7f0347037f274a277f4649467f2948297f2a482a7f0749077f304a307f0247027f224a227f1c481c7f284a287f4147417f1548157f] 5 13 4 (.X [0x93f307f0940397f382f3e097f3c3b3d097fbcbb12067f3c3b42057f423d06057f120d0e037f8a88874747067fbfbec0babdc709067f494742403f3e3d3c3b3a39383736353433302f2c2b120d87830e067f] 4 5 256 (.S [0x151413120e09060205027f473d3c3b3a3837363534333231302f2c2b2726231c1b1a19030285484737363534332c2b1c1b1a19181716151413120e09030506057f,0x201c7c9c8bd3dbc3cbb3bb3ab9c9b9a99959493928683478e8947057f8332027f38302f863a057f853a027f4747027f473a38333231302f2c2b82483231302f2c2b2318171605027f,0xe09060583483a38373635343231302f2c2b231c1b1a19181615141392128e0e020347483d3c3b3a393837363534333231302f2c2b231c1b1a1903c747037f,0x147027fc88c8b0a097f4838342f2b2318161514130c0b0a89c8bdbcbbbab9b8b4b0afa39896820909067fc949c8bdbcbbb7b6b5b498969206037f8603491816151413128309037f,0x9473c7fc8ac989603017fbab8b7b6b5b4b0afaca7a6a3820e057f928e05037fc93a37363547067f482c181681481816030102017fc84833b2b1b0afac2c2ba318971796161514131247027f,0x9b8383b387f38302f2c27252423181716bb494838332f2c2524231c1817161514131211093b3c3b7f483b3833302f2c2b25241c18171514113d3c7f493d1716141312473c7f,0x15141309037fb8b7ac48347fac39387f483231302f2c2b2a27181716151413120eb448393231302f2a27181716151413120934384834332c2b2a18171615141312b838347f,0x161514130f92c8bab8b4b0afaca7a6a398968f858212120e7fc9c8bab8b7b6b5b4ac9c9b9a999896951594149313920e037f483931302f2b151409473d7f4834181609037f,0x3c8b2b1b0af48482c7f4848187fc848bcbbb8b4b1b0afacaa18177fc8bcbbb8b4b1b0afacaa9817167f483b3834302f2c2a181796161249483834332f2c2b231c1b1a189216127f,0x948e8213127fc912067f98382c7f3827181514131203342c7f48b1b0af2ba315141303027f88480c7fc848880c0b7fc88c0b0a7f1548473d3c3b332b1c1b1a1915141311100f0e0c0b0a08c848157f,0x3b3938330995c848bdbcbbb9b8b3b2b1b0afacab9b9a908f8e821515147fc8bcbbb9b8b3b1b0afacab9c9a958f8e8214137f9519137fc8bbb8b3b0afacab9c9b999513127f,0x39b8b737b43231302baa2703482c7fc7bdbcbbb939b838b3b232b131b030af2fac2caba727a5259c1c9b1b9a1a9919939291908f8e898348157f4815473d3c9515027f,0x33332b7f473d3c39383433090302482b7f2a482a7f238f8e1a127f37363519120e1b1a7f37361a1913120f0e1c1b7f371b1a1914131211100f0e08481c7f393231302f27032c2b7fc747bb3bb9482c7f,0x8337367fc747b7379a1a99198e8685830336357fb536347fc8afa5a4a3983b387fc8b89c3b337fb939b6b5b232b131b030a72734337f473b39383635343231302702b3b2b1b0a782332b7f,0xc912067fc83b3a47127fc712057f92b706057fab39387fb9b2b1b0aba78238337f8f1b137f2b2312097f90881c147f832b197f8f1b1a7f238f1a0e7f49371a190e7f1219097f494723120e0903993723191a197fc79a998e868537367f,0xbdbcbbb9b2b1a39189838230302f7f3bb2b0a51109482f7fc8c7bdbcb9b2b1b0a78983822f2b7f3231302f2702382b7f39383231302f27342b7f901c1b7f24901b0f7f982f2a7f18aa2a342a7f893a067f,0x86370e7f8e37037f8337067fc748337fc847197fa3490e7f3747037fa33a327fa349477f37a3470e7f8825107f302548117f483b081c117f2591881c107f3c303b307f32473d7f833a327f112548257fc7b9a38332317fa7a5a4a33b2f7fc7bdb2a38331307fc7302f7f,0x83230e7f3b48187f479818093b2f7fc8afa7a5a498913b307f390902b0473b1809303c307fb0983c317f393d097f313d3c7fb9b13d327f3947097f23473b7fc8b9b0afa347327fc7bd32037f033a327f1209473a7fc79289833a067f863a377f,0x9125087f2727257f27a5bb882525247f3b0849247fc9bba524237f493b27262524a3c9bba7a62323127f2726233a127fa323923a097f893a397f8939307f89302f7f923b187fc9240f7f2f3047097f8930027f09482f7f8948477f928923197f9923037f,0x23a6232627267f2623a7273b277fa73b257fbb25117f]) (.X [0x83160f7f8209057f820a067f8a0e077f8f8349077fc8958408077fc98a890d067f141110130f0a06037fc9c8bbb0a49c9b958e88830707067fc949c8a49f9c9b95949391908f8d8a0a09880887078206057f,0x8315117f8317107f] 55 57 134217728 (.S [0x33a9332948297fb333a929482a7f48aa2a342a7f2a29c848482c7fac48347f482c2ab4482a3438347f48482b7fab48337f482b2a29b33338337f4834332ab84833383a387f]) (.X [0x343a037fb4033a387f] 6 14 4 (.X [0x8a30047f0a40317f0a41327f0a490a7fc89b959447087fc708047f4649467f9a9347077fc68949077f30844730080407047fc0bbbcc1c90a077fc707473c3b301a0487494641403c3b3013070f077f] 29 30 16384 (.S [0x120a0209057f470e0d06050289471a0d850502090a097f4719120d0905028a19120a130a7f190a1a137f13120d0a09059a470d051a1d1a7f1a199d47190d051d1e1d7f471d190d051f1e7f,0xe8d9a920d0d057f1a190e0d47057f47058e0e190e7f1247057f47051219127f47120e0599191d197f99928e47067f851a0a7f0d05c74747027f8247067f8619097f4782060205027f9a99928e8d8647097fc7471a1909057f,0x121a0d7f921a057f851a0a7f8a1a197f1a8a19057f85190e7f1905120a7f1a0a921912120e7f8e0d1a128d120d7f]) (.X [0x9c403e7f1c2c2a7f984a1f7f9b221f7f181e1b7fa4211e7f48481f7f3f3e384a2f342d2c1f1c7fcac8bfbeb8b434afad2dac2c22219b181f1e7f] 4 12 4 (.X [0x347037fb8b4473a7f0f0247027f4a483a39383534333231302f2e2d2c282726252421201f1e1b1a0302c74747057f49c74741c0403f3e3a393231302f2c82050d057f] 2 70 262144 (.S [0x9f1f860f037fc8a1a09f97179616951594149313920f8a0e037fc949c848a1a09f938f8a8906037f491716151413120e0a090683482421201f1716151413120f0e0347037f,0xa09f9a130a7f0a49067f4a482826242321201f1a1514130e8ac9c8a6a4a1a09f95940a0a097f4948241f15140a89c9c8a6a4a1a09f0909067f8e13067f48241f130f067fc848a4240f037f,0x26242321201e1d17169acac8a8a6a4a3961a1a137f4848157fc815147fc89514137f9a17137fcac848a8a6a424a1a09f1f97171695159414130e7f9594930e0a7f8e0a067fcac8a8a6a4a3a1130a7f,0x9612120e7f2424237f4a2827247fcac8a427267f4a482827a62626237f2624a323231a7f4a4a217fcac8a621207f4a482821a020201d7f9a211e7f1e1d2621201f1e9dcaa8a6a1a01d1d1a7f481a4a48289a1a167f,0x9f28217fa828a7a6a4a09d9a1a93134a217fcaa893211f7f4a28272113481f7f4a2827211f13c84848187f9a261d7f284a287f281d1a13ca4a4a277fc84818177fc89f9817167f481f1817961612169216127f,0x9d26217f2621281d7f9d281f7fa8281f137f931f177f171a137f171e1a7f1a17241e7f9d931328207f1e1a17a41a2426247f24211d1a28267f26241fa82624201f1d1a13284a287f9f1f4a277fa028217f]) (.X [0x21201e13053a397f4a393835343331302f2e2d2c282725211305473a7fcac848c1bab9b8b5b4b2b1b0af2faeadac2ca8a7a6a525a1a09e1e928e8d0d8505820247037f,0x120f0e8a0d0d027f1a130f8549483231302f2c1a130a090547057f120e0d0a0582483231302f282726201e1b1a120f0e0d0247027f4a38353433302f2d2c272625243a397f,0x48241f1e1c1b0a890909057f481f1e1c1b14139212120d7f48c7130f057f8f05027fc8820f0e7fc88f0e0d7facb3b4cab540397fb2b1b0afa8a7a605027f0e0d1b1a120f0e8dc8a09e9b9a920d027f,0xb2b1b0aeada8a7a6a4a3a2a1a09f9e9c9b9a130a7f4a483231302e2d28272624232221201f1e1c1b1a130d8ac9c8bbb0ada7a6a4a1a09f9e9c9b0a0949890a097f,0x179dcac0b9b2b1b0ada8a7a6a2a1a01d1d1a7f2e221a4a403a393231302e2d28272624232221201f1e1d9acac0bab9b2b1b0a8a7a6a4a38f1a1a137fcac8bcbb130a7f,0x24a323231a7f1f201e1a137fc81817951514137fcac8c0b9b11e1d7fc848bbb0ada7a6a1a09f1f9e1e9c1c9b1b9413127f3027241f1e201d4834302d2c27262421201f1e189d1d1a7f,0xa622207f4a4a217f932d211a7fcac8beb9b8b4b2b0afaeadaca69a21207f4a48403e3938353431302f2e2d2c28222118a020201d7f851a0f7fc8bab939b22525247fa425237f1b1b137fc815147f2625a325237f,0x2e28221d1a130d05ca4a4a277fcac8bab9b227267f4a48393128272518a62626237f4848157f9b9a0d0a7f3931303a2d2732281a137f48bab9b2b1b0a8a7a61a13057f1a138d0a057f0a49057f4147417f,0x9c40337f9e40347fca1b0d7f4a261a137f9a26247f9ea0400d7fa040357f9b4a207f8d1b1a7f8d1a057fcac713057f93470f7f224a227f284a473a3231ca4a287f] 4 64 65536 (.S [0x2bb3333e337fc8ac403e7f4a48211f1c2f382f7f4a482f2d2c2a211f1c18383e387f4a483834332f2d2c2a211f1c18be48331c3e3f3e7f483e331c403f7f483f3e41407fc8c040bf3fbe3e41057f,0x382d27262521201f1d171348187f4a3834302f2d2c2a27262521201f1d181705c848482b7fb0ad482c7f48211f1d1c342c7f482d2c2a211f1d1cb4343e347fab48337f482c40057f48b348337f,0x9c3838347fbb3bb8342a7f3b38342c1caa3bb838341c2a482a7fca4ab8a8a7a51c931f187f4a473a393231302105afa19f9c852f2f2c7f38302f9c05482c7f4a211f9d1d931318177f984a487f,0x934a287f4a3c3a39322ea8c7ba3ab2a19f9d9c98932828277fc7ba39b2a89f9c9827257f473a3932282726a59c25251f7f933c3b7f3cbb3b3b387f9d302c7f4a931f177f4a3b392d21b8bbada138347f,0xad3a307fad3a317fc747b9ada6a2a09d93850532317fc7ba3ab2ad9d938531307fcac7bab939b2b185302f7f982d217fa232287f3938322f2e1f1d1c1817134a217fc7bab2ae2ea222a19d9c4a287f,0xad38217fada1381f7f9f381c7f9c382a7fa1322f7f382a2c1c7fa12f1f7f9f2f1c7f382f2d2c481c7f181c137f482a18139c382f2c18131c1f1c7f2d1f211c7fb99826257f3c391328227f9321177f97211d7fc7224a327fae47317fa139307f304a217f9332057f,0x1d32287f9d26217f269d32217f2032287fa1a0322d7f32133a2d7f3a3213392d7f933a2e7f2e47137f474a2e7fc72e134a3a7fc7ba4a397f473a13392e7f9326227f393c137f26a09d1332227fbc3c322639227fca32aeada29339217fad3a387fada139387f,0x2628187fa69828207fa0281d7fa826a0201d187f201d2d187fada8a618137f28181f137f2d1f1c137f]) (.S [0x1e1ba2201e1b13224a227fa222a0209e1e4a317f4a22201e39317f4a3122201e40397f4a393122201ec04043407f40c3404345437f4340c54546457f45c64646447f46c44444417f44c1444147417fc741057f,0x18c848481c7fc81c1b7fc84818177f9718137f18171e137f1e18171b137f481c1817139b18171b481e1b7f481b13201e7f481e1b13224820a222207f]))) (.S [0x9514137fc89f9e9b9897959413127f4825231f1e1b1a1817161514130a928512120d7f0f0f0e7fc89b9897968f0e0e0d7f481b1918171613120f0e8dcac8a525a3239b990e0d0d057f,0x89851f187f4a201f171613120e0d0a090548187f4a21201f18171613120e0d0a0905c848481c7fc81c1b7fcac848201f1e9c1c1b1b1a7f9a1b197f1b1a9919190d7f16170d057f4848157fc815147fc814137f,0x120f0e0996201e1b92120e0d09051617167f4a1613120e0d090518177f4a4a287f4aa82828277fca4aa8a29827257f4a282722200da5caa2a0969225251f7fca4aa525979693928a1f187f,0xa0e057f8a1e137f921e177f4a1f1e17137f8a230f7f0a8f230a0f130f7f23170f16137fca130d7fca1a1a197f851b127fca190d7fa5a3191385120d7f0a09058e1b0a090e120e7f25231f1e170e0d8905161b1a139616127f,0x9323127f23201f1e1a127f921a167f4a23201f1e1d169aa396921a1a137fca961b137fcaa39f9e9b9a130a7f4a231f1e1b1a138acaa39f9b0a0a097fcaa39f9b8a09057f0a0912057f1b12090e057f8923167f,0x1e4a4a217fa14a187f4a272120187f931f1a7f1b1b167f989220167f201b921e167f961e137f931e1a7f921f1e7f9225237f231e13127fca1e1d7f2148187f4a4a217fcac821207f9d4a1f7f4a482725222118a09620201d7f201f1e9dcaa01d1d1a7f,0x1e9b1b1b137f131f1b7f931f127f921f1e7f1b12201e7f12251f7f9225207f2027257fa027217fa72721187f27251e1b22207f2725201e1ba227201e1b224a227f22caa7a2a09e4a217f]))) (.X [0x18171596958d1616137fc8968d130f7fcac8a59f1e1d7f241d482524201f1e9dcaa01d1d1a7f4a482423201d0d029a8e8d1a1a0f7f481c1b1a19161514138fc8a49c9b9a990f0f077f,0x8d481b7f8e240f7f8e481a7f471c1b191514120f0ec84848187f954a217fcac8a6a421207f4a4821a020201d7f9b251e7f48481f7f0d16157fc84818177f95231a7f8d8e1c1a7f8e8d1b0f7fc89817167fcac81f1e7f489648167f] 4 12 4 (.X [0x347037f0247027f481c1b1a190302c74747057fc747820d057f] 1 2 256 (.S [0x219f1f9c1c9b1b9a1a991993928f8d48157fc8489b9a998f15147fc89c9a99958f14137fc89c9b99959413127f481c1b1a151413928d12120e7f99920e037f120e8319120e0347037fc703027f,0x230e0d99230d191a197f19120d1b1a7f274a277fa74a217f25240d9b1b1b0f7f928f8d1b137fca211f7f4a21481f7f1a1913120f0d1b1c1b7f8f1c147f1b1a191413120f0d481c7fca4aa727a525a424a3a148157f,0x23a6232627267f2623a72727257f2548277fc8251c7f9c251b7f9b25247f9b241a7f9a24237f9a23197fc825247fc8a524237f482726252419a39923231a7fa4a3231a0d7f8d0d1a127f8d1a197f8d190e7f]) (.S [0x99959413127f481514139212120d7f1b1b0f7fc8a49c9b950f0e7fc8a49c9b958f0e0d7f1c1b19120f0e8dc8489c9b9a99951592120d0d027f15120d82481c1b1a1915120d0247027f8247037f,0x190d1b1a7fa828a7a6a44a217fcaa8211f7f4a2821481f7f249b1a190f0d1b1c1b7f1b1a190f0d481c7fca4aa828a1219f1f9c1c9a1a99198f8d9b48157fc8489b9a9915147fc89a999514137fc813127f,0x26a826284a287fa84a277fa74a267f4a2827a6ca4aa82626247f4a2826a424241b7fa4241b0f7f241b1a0f7f8f1a197f8f190e7f8e190d7f284a287f0f0e0d990d191a197f])) (.S [0x1c48157fc81c1b7fc89c1b1a7fc89c9b1a197f481c1b1a9919190d7fc84815147fc89514137fc8959413127f481514139212120d7f19128d990d0d057f]))))) (.S [0x481f1e9d1d1d197f4848187fc84818177f48481c7fc81c1b7fc89c1b1a7fc89c9b1a197f481d1c1b1a9919190e7fc815147fc8951514137f9314127fc89817167f481817961616127f161413929612120e7f1916128e990e0e067f,0x1fc84848157fc81f1e7fc89f1e1d7f]))⟩
noncomputable def E7 : Ct := ⟨4, 12, 113, 0x898879786f6c6b6a696867666564636261605f5e5d5c5b5a595857565554535251504f4e4d4c4b4a494847464544434241403f3e3d3c3b3a393837363534333231302f2e2d2c2b2a292827262524232221201f1e1d1b1a191817161514131211100f0e0d0c0b0a09080706050403020100, 0x9fffffffffffffffffffefffffff, 0xffffffffffffbdffffff7fffffff, (.X [0x2c712c7f3a6f3a7f276f277f556e557f206f207f4571457f626e627f3271327f026e027f036e037f2d712d7f3f6f3f7f2a6f2a7f076e077f396f397f3e6f3e7f6570657f086e087f3371337f6a706a7f6b706b7f0d700d7f0970097f5f6e5f7f] 7 22 4 (.X [0x6a686766e565e464e363e262e161e0605f5e5d5cdb5b5ad959d858d757d6565554535251504f4e4d4c47464544434241403f3e3d3b3a39381b16898317087f,0x6208077f635b5a5957564c620c7f8f8e8d8b8a896e6e087fe5e1e0d9d8d7d683e21b087fe4e3e1e0dbdad9d8d7d68983e216087fc3d2d3dddedfd5e0d8e4eee1e20c087f706e6d6b17087f,0xc5d447f0c5f467f54455e0c7f6563605b5a5957564c4a49483862077f58646108077f] 6 7 256 (.X [0x6eed6d6b6a6867dfdedddc51504f4e4d4241403e3d3b392d2c2b2a2928272625242221201f1e1d1c1b1795159414931392121190100f0e0d0c03010708077f,0x207027fb0f1afaeb182ee07716e595857565554535251504f4e4d4a4948464544434241403e3634333231302f2e2d2c2b2a29282726252403020187716f08077f,0x4342413e3d3b3982716f6d6564625f5e5c4645444342413e3d3b3936343231302f2e2d2c2b2a2928272625242221201f1e1c1b19181716141312100907027f,0xcdca4ac949c848beb9b6b4a7a6a5a49d9c9b9a999897969594939291908f8e8d8c89836e6e077fd5026d6564625f5e5c58575554535251504e4d4645448207027f,0x595857565554535251504f4e4d4a4948464544434241403e3634333231302f2d2c2b2a292827262524030201eef0efebeae8e7e2d959d858d757d6566e077f,0xd0c096e587ff0706f6d595554535251504e46454443424140392c2b2a2928272625242221201f1d1c9b1b979615141312100f0e0d0c016e087f08076e716fee6e587f,0x1c1b1716131211100f0e0d0c08070558577f716f5c5957565453524f4e4d4a48454443403e39363332302a2721201f1e1d1c1b1a18171614131211100f0e6e587f,0xcec6c5c4c2c0b3b2b1b0afacabaaa9a2a1a09f9594939290898782810c0c087f716f6d6b685c5b56555352514f4e4d44433e3932302f2a292726201f1e1d58577f,0x171211100f0e0d0c08055657567f1c0d0c706f6b6a646359524e3e39302f2a29272625201f1d1c12100f0e0d098cf1f0efede4e3e2e1e0dfddd9d5d4d2d10c087f,0x716d5d5c5352504f4e46444341403b3332302f2c2a292822201f1e1413121110d66f6a68675c5b52504e4d433e39302f2a2928272625201f1e1d1c1b57567f,0x11100f0e0d0c090803024f534f7ff1716f6a68676658504f4e4d41403e3b2c29282726252422201f1e1d1c1b14131211100f0e0d0c0356537f93edb2b0d2c4d357567f,0x6f4644434241403e3b3332312e2d2c2b2a29282726252422201f1e1d1c1b1817cf6f6a67665f5857555446443b33323122201f1e1d1c1b1817141312534f7f,0x2625241c1b18171009070302014f407fefeeedd2cec4c0b9b4b2b1acaba7a6a4a2a1a09f9d9b93928f8e878382810d0d0c7fa5a4a8a6a7a9bec1bb534f7f534f71cf4f407f,0x160d0c080783704a483e3634272625241d1c9b1b19189717961603496e037fefeee9e7d7d2cec4b9a7a49d9c9b928f898887830e0d7f716f564e312e2d2c2b274f407f,0xafacabaaa9a89493908217077f0f83ead9d8d7d6cfa7a6a5a41d9c1c9b19188c8717037fefeeeae9e7e2d8c4a6a49b998a8988870f0e7f0f03706a1d1c1b191817830e037f,0x9d9c9b99981607037f2726251b6b6a433e39302f2726251d1c19189bddd8d7d6cfc6c4c3b2b1b0af9998961b1b177feddddcd5d3d2d1d0cec6c4c3c2c0b2b1b017077f,0x251d1cf0e5e2e0d91b087fc3c0c4c5d3d4c6709b08077f545352464544439998898855077f1b3e3427241d1c191817077febcfbeb9b2b1a7a6a49d991c1b7ff0d9cdbeb4a7a407037f,0x262524a222a121a0209f1f9e1e1c1b036e027f6e4f498249400d0c07027ff165e2e1dfb370087fc3b0aa94d2c0dcc458567ff0e51b70659be2e0ddd8d7d6c6c4c33927261b087f,0xadacabaaa9a8a2a1a09f9e949390d503027ff171ef6f585751504e4d49c6c5c4c3c242c141c0403ebd3dbb3b39b2b1b0afad2dac2cab2baa2aa929a828276e027f,0x201f1e83716f46444241403d3b3231302f2d2c2b2a29282221201f1e6e037f6d5e1413108334241836f1efedded4d2d1d0ce49c6c4c2c1c0bdbbb2b1b0af03027f,0x109befedd9d5d3d2d1cec2c0bdbbacabaaa9a8a2a1a09f9e949390821b177fefedd5d3d2d1d0cec2c0bdbbacabaaa9a8a2a1a09f9e949317037f97033d3b22218310037f,0x201f1d08037f594a483657557fe2e1e0821c177fe4ea9089240c7fe56fd9d5d3d24e2a2928201f1b087ff0efedddcec4c0bbacaba294871c1b7f281e1b6f59524e2a2928201f1e9b1b177f,0xa1a09f9e9d906e1b7fee1d961b077f5554ac53407f5958576e167f664e4d4f447fa5a7a4a644407fc6c2c0ab18077f4299988951077fa98fa58e62087fe0d3d2821c1b7faac1a9a8d108077fcdc118d107027f836f087f,0x6261605d5c433a391d1c1b0e0c084e524e7f6f68674f4e4d423f3a392a271d1c1b0e0cd271605256527f3e27261c187febb99d241c7f99e298241b7f6862ce58537fefebeabdbbb96e1b7f,0x2926177faaa9a8564f7fa7b9cd55527f27262524027fcdcedb60567f94acbb55537fa294bb514f7fc6c4c3c26f3f7f716f2a243f4e3f7f9ca7b9efbf4e716f44433f3e3a392a27241d1c1bce6f67524e7f,0xab09077f89982b267f27260d097fcdce61577fa7a6a5604d7fe1e025087f9395680c7f998a690f7f998a670f7fe5e024177ff1b370077fa4aa433f7fc2aa523f7f67ce57537fee83120e7f408e4f0d7f408d4f0c7f52d3cf0c087fa94f6e087fe2e126177f,0x811b177f12839203027f88100d7f9655027f2a2928037f288117037f6d22211f1e1c100d0302017f026e017f17016e6d514f42402b2422211f1e1c1b1781090107017f090c017fcf0f0e7fcecd62587fa7a6614d7f8940077f,0xd2d1cfcec6c2bfbdbbbab9a99c201f7ff1efd9d7d6d3d2cfcebfbbbab9b0aaa5a09c981f1e7f6f6d5653524f4e3f3b3a39343231302a292221201f9e1e1e1b7f19811b027f,0xaa3a207f8310087f8c36037fa09f62177f6a201f1c177fee971c087fee1c0c7f714e52201d7fa09f523f7f201f4e3f7f201fce201f524e7f201fd2aa55527fa09f58567fa26f6f207f21291e1c7f53519d4f207ff1ef6fe2d8d6d5d3201f7f,0x3b4f3b7fcd544f7faa3b3a7f203a397f2a20ba3a4e3a7fc357447f626e627fb3664f7f7171407f9c13107f401f10097fe8d3d2cfce12117fd3d2cfce9211107f6d5653524f4e403432312c2b2221201f1312119010100c7f8239087f,0x43396f397fee44302a8e8d8c898887836f0f7f6e62616058564d3e39272625241d1c1a1918170f0e0d090803ef6f6f3f7fd159587fa51d1c7fdd71537f02493e7f533b2a22201c1b03bb3b227f,0xd268587fe8120c7fa255537f08312b7fc367577f8a270e7fb9251d7f82391b7f9d12524e7f12d2a055527f22201f21037f216e037f855d567f85605b7f27262524167f9624077f8219177f986f1c7f876f187f826f247f3e6f3e7f276f277f9f9057567fef9f564f7f7146446f397f,0x9c534f7f873e027f9c443b7fb068127f9354537f98403e7fdc6e527fee52087f8852077fa7620f7fb068527f974e087fe8321b7fe24e6f087fee97886f077f876f037fb268537fb368587fa7624d7fb368157f976f1b7f896f0d7f9d55527f0854507f] 1 84 65536 (.S [0xbe6f4d7fbe6f397f6fb9394d397f6f3e39cd4d524d7f52534d7f524d54537f53524d55547fd454d353d252cd55027f]) (.X [0x181713100e0d0c0908035155517f5f6e5f7f6d6b6a68df51c6c242bd3d393629272524211f1e1d1c1b19181713100e0d0c0908036e557fee8351027ff1ee5f51b6b2b08355027f,0x55542d2c2b2a29242221201c1b18171413100e0d0c0351427f714642403d3b2d2c2b2a29242221201f1e1c1b1918d16d6b6a68656462463d211f1e1c1b1955517f,0xe8b99c98978e8d461b7f46b99d9c999897551b7f595857561c1b0e0d6e467fab46427f58036e3d7fa446427feb468e8d550c7ff15f027f21201f14131003bd583d513d7f6b680851467f716d6b59585751427f,0xc2c036b0aeabaaa9a1a09f58467ff1efeed9d8d7d6c2c1c0bdbbb6adabaaa9a4a2a1a09f94939046037f51cac84642b6a7a5a455037fe251cac842b6a7a5a48355177feb461b7f,0x90583d7fefb98f58447fc055517f999851037f9842177f141310423d7ff1c5c4c3c1c0b0ada96e467f6f6e59574a483dada922a121a0201c1b18149313100e0d0c46427f5957564a48c5c4c358467f,0xa0552a7faa55517fa2552c7fac55517f9c5f187f586f207f9fa9bb55517f999851177f296e037f985f557f032d2a7f2d6e037fe246177fe5e4e28951087faaa958427fa1a09f9493583d7f] 35 69 100663296 (.X [0x51b9a7a59d9c9b8e8d8c55247feb9c8e8d421b7f811c1b7f1c1b24017f6f3e392726251c1b0d0c8124027f9c9b8e8d8c42247febe85f5e5c5554535145444342b9319c9b8e8c070246247f,0x460255397fb9551d7fd51d077f1d826f077f876f4d7f874d247fa571557fea9c8e8d511b7f9c9b8e8d8c51247feb5f55247f] 1 35 256 (.X [0xe0d0c55241b7f1c1b246f6b6a68676564625f5e5c1c1b1918171413100f0e0d0c0908a4eee5e4e2dfdedcd8d5d4d3d1d0cfce999897949390898883812424027f,0xe4e299988951247feed8302a278c831d087fd85243391d0f8c6f087f6b68674f4e46021b0c7f6f41402b2a2827265124087fef6f6a5c504f4e29250c24177f6b6a6867461413100f241b7f,0xef6e247fcf5f247f0d1b027feb8e461c7f9c46247fc6680c7f0124097fcecf0c087f4d396f587fa7a658247f524e6f0c7f9b836f177fa9a562177fd49842247fe2d89b0f087f6f272624037f302a27201d0c7f4e4f502517087feb9c8e8d8c55247fe551247f,0xc1b4f407f9b4f087f9b4f177f9a620f7f975c087f885c527f2758557f9b39087fa7584d7f1b6f437fee6f177f] 27 65 469762048 (.X [0xcf6a517fea511c7fc0ab09017fd1c0ab0d017f0d091c017fe5e4998951187f51402b42187f519801421c7f] 82 109 16642998272 (.X [0xd35f4f7f5f46c0bb9d926e4f7f302a200c7f5fbbaa554f7fee404f087fd5c6884f1b7f4f3b531b7f9b530c7f534f560c7f8c56527f6e0320127feee2d8d5c6302a8c8320087f208c52087f0c086e527f5fd2cfc0bba01b920c6e537f,0x9a580f7fa062467f100d090851407fa0463b7f1b3b2a7fc0513b7faaa0553b7f5551461b6e3b7f1a0f0e6f587fd86f037f8c8827037f6f271d037f2a2730037f685855461b170c0803026e307fb0036e127fb0036e1d7fce62537f403b4f467fd3625f7f,0xa99f58207fd820037f99550e7f0e58557f9f552a7f559f582a7f8c9b302a7f8c8327087f279b8c2a087fd89b8c882a037f2a2012037f9040087f10086e407f9f8e624e7fce62207fa0621a7faa55307f9a62587f685546aaa79f9a58307fb0aaa7a6580f7f,0xae40107f9b8c30087fe2d529207f1f58557f625558207f] 24 97 2031616 (.S [0x64e56565297fa965587fe5d858291b7f1b51297fe564627fe565e46462517fe29b511c7f291c62517f9c621f7f1f251c7f25551f7fa929259f1f62557fd555d151a9a59f9c62197f]) (.X [0x8c29267f8c8326087f269b8c2f087f0c0858267f9b2f167f9b968c882f037f2f2629037f2f9b29177fa61b170c0358297fa9a69f580e7f2f2619087f0e62587f8e0862197f] 28 38 16 (.S [0x821b087fd8c0a6988d8987022e087f882e257f2e2528087f88281c7f1c29287f9c29257fa9250c7f8c251c7f290c8808261c7f870d037f0c0826257f03260d7f582e251c180d0c09080327267f2e26251c180d0c0908036f277fef271d7f,0x102b402b7fab400d7f8d2b267fc0ab2b100d7f902b1f7fab2b901f097fc0aba6900d097f402b261f100d58097fc040ab9f1f90108d0d8958187f582b8926187f8d58557f584026100d092e187f98908d2e077f8d551b7fd51b027f,0x10ab2b107f]) (.S [0x9b978c83823232307f7168575546363332170302b03030277fc64671407f3271327f93712c7f574836333230f1c071712d7f7140adc02d2d2c7ff1ad2c2a7ff1adac2a277f71302d2c2aa7f1b027271d7f,0x1371337f46337168575646b3e8c6933333327faf312f2e291e1c100db12e1e1c100d023103363332317f5546312f2e1e1c1b1713100d0c0302b2f171e8d7d5c6b6b3ae32307f,0x1c0da5252e257f9c311b7f8734027f90341e7f3410281e7f341e102e287f3428251e10ae2e312e7f4f14320c7f978c322f7f3231972f1b7f9b9731297fa92f291b0caf2f312f7fb257337fd771567fb357467fae8234317f9b9731037fd671337f,0xc671367fd7c671487ff148367f7148b6f155c646b19b973636327fb636320c7fe8d7d5c632130c7f57d5c69b9713320c7f8c32147f144f0c7fcf14137f574f3214931313107fb4b19387100d7f3113108d310d1c0d7f0d251c7f,0x1e34107f901034077f9e341b7f1b311e7f9e1e31177f1007b4908734341b7f3410311b7f1b1736317fb136337fb133137f1368337f683346137f1355467f9355327f4657137f4671577f]))) (.S [0x86e547fc356447f5631401b7f5e5453504f41319b40247f5e5631241b44407f5640241b036e447f5e240845417f412408456e457fcf58537f5e5453037fded4c5c4716e7ff167de58d4d0c5c4c1c024170c036e537f,0x8f4f1b7fea9b4f177f17534f7fd6cf67537fe74f530c7fe74f8c53247fa49753037f8353447f8344247f3231f17171417f712a50417fc1aa5e247fa45e507f71412a24d05e245054507f9b31247fde50087f5ea454037f508354087f170f584f7f546e507f,0x32315e547f7154453231de5e5e087f885e417f5e418f8c2a087f2a43087f4e56177fe72f88431b7fcf71407fd64e407ff1ce403f7f2a6f0f7faa6f3f7f7140bf6f3f433f7f6f674f3f2a1bc3671b4356437f4f6a0f7f5e5e037feae74f1b7f,0x9b43247f436e247fc36e5c7f6e2458437f585c437f6e5843dceed85c5c177f975c4e7f434f247f4f67437fe74f4e7fe7cf974e0c7f8c4e127f4f4e122a0c7fcf8c2a0f7fc34f447f3271317f44714f7fc444b2b171457f31c57132314554457f71455e547f,0x32b131312f7faf311b7f312f431b7f])) (.S [0x45c444409f9b9493908e8d550c7ff16fd5d4c6c5c40c027fd4d2cf390d0c1c027f716f6eed6d6b595857555452514f4a464544402c2ba29414931390100e0d0c0201421c7f,0x450796166e167f6e5958574555167f6f595452cf9d906e1c7ff17155467febb9a18e461c7fefd8d7d5cfc5b9a7a60d027febb9a18e461b7f5958574f46a29f96551b7ff171eb59585754c6c5550c7f,0x6d514f4540392c2b1e010d1c0d7f59574a4555107f574f454027550d7f8d6f587fefed54524544b9a19d9493908e8d581c7fedeb54524fa29f9493908e551c7f94939058077f5958574516077f,0x906d1e7fedcf901e017f811e1b7f221f21017f100151217f4fa19e01511b7fedc5a2a1209387100d7f6d22211f10017f2c2b200151107f40a0510c7fa1a09b908e8c510d7fd1cf1e0d7f1e0d6d2221201f1e13108d0d017f,0x8d221c7f144f087f9b591c7f599b571c7f1b4f147f398d201c7fa26d147fedcf14137f5957544f452214931313107f908d221e7fa294554f7f1e4f227fee57d55222209e9b884f1c7f71524f446f1c7f106e597fa20d017f1e514f7f908d1f017f,0x5957557febd7550e7f57555146ab580e7fb98e581d7f1d6e587f9d6e4f7fd814087f9059577f8c44407f8c400d7f902c207f90200d7f2c90220d7f403922206f0d7f8c59577f908c570d7f8d574f7fee8d4f087f44550c7f5571447fd5711c7f2255107f54441c0c7f94581b7f,0xc07d91f935959557fd9551f7fd9d58d1f1c7fc358527fd81f521c7f8759577fd91f1c7f599f1f13571b7f59529f1f9b87571c7f8d6f1c7f9c6f397f1c0d58397f8d391c7f4257547fc257517f57396b1c7fb99c6b467febb9460e7fd7ab510e7feb57557f,0xa29442137f6d4443211c131058457f451354427fc5c4429358547f93581b7f1b59137fc513077f0759137f8759107f6d2113107fd8c4540c7fd4d9130c7f8d2b1f7f595413570c7f93138c57107f59572b211f107f100d551f7f571b13d959137f,0x1458557f086d2b7f22146d557f2b51087fab51217fa151467f2b14886d587fd86d577fed55487f4648217f6d5546214a487f48caedd5c6a14a4a1c7f4a21451c7fa19c45107fca456d107f2b08edd7cac8c5a29c94906d6d427fedc542137f,0xc345447f4544c343433e7f43bec33e3e397f433eb9396f397fb9396f277fefb927267fefb9a7260d7f0d2b267f0d2c277f8d2c107f902c2b7f908d2b087f902c2b7f2c27262b0d7f100d08582b7f908d2c227f100d55227fa255147f])) (.S [0x396f397ff1e2e1e0b9396f277f7171337f71b33333327ff13e277fb332307f3332b03030277f71616030a7f1efe2e1e0beb92727267ff1efe1e0beb9a726257fefe0bea7a625247fefbe3ea727a626a52524027f,0x3e3e397f44434e3e7fe2e1e04443be4e397fc30856527ff18853527fe2e1e0ddd6d3c44e4d7ff1dd5dd6d3524d7f716261605d5653524e44cdf14d4d397f71564e4d44433eb971626160564e4d6f397f,0x8e060605d7f605608ddd6d2ce885d5d537fdd8853447f5d530871447f5d44f188087171407fc071417fc0413f7fc471567ff171c456437fc3563e7fc1c03f3e7fbe564e7ff1c4433e7f4e444341403fbed6c444c3433e397f,0x88524e7f4e5d087fce5d567f525d087f08624e7f4ee2ce886262617fe2ce61607f61606261e060087f])) (.S [0xf1eedfddd3c4be3eb3b2b0a7270c077fdd3e271b0c24077f71dd333231302726251b9724167fa7a6a516076e247f1b240c7f2455537f716f6e5d56555344333231301b17160c072446247f,0x44333231302f2d2c2a19160a0705a7f1efeee4dfddd6d3c4be962727267ff1efeeddd6d3c4bea79626257fefeeddd6d3c4bea7a69625247f6f3e28272625a4a8282424177f,0x70443332312ef171712d7f71ad2d2d2c7fad2c2a7fd6adac2a277fa71b077f71665d565344b3f0ddd3c4b1968c3333327ff171b3ae968c32307f71333216b0963027716e645f5d5653a730277f,0x5f5d5653be9c0c44277fa71b167f5d282e287f5f5d565371277f1631277f28ae5d2e312e7f2f2e2705b12e27163132317f312e271671327f70665f5d5653270c71447ff0e6ddd6d3c4b1a727968c71337f,0x67e666665d7f70666360563e1c0a05ddf0e6d6bea9a79c8c5d5d537ff0e6dd9c8c53447f99271d7f1d6f197f9d1d1c996f277fa9562a7fddd6d3aa29287f5d56532a29a82828247f5d56530c443e7ff044277f,0x9c8c8861607f6362610c08e0f0e39c8c0560605d7fdd5d2f297f2927af27052f312f7f8c271b7f8c0c5d3e7ff0998a6a697fbe3eafa9a75d567ff0998a6868677f706ae96969667ff067667fe766706968e668667f,0x271c99190c8a0a70647ff09c998c8a64637fe4e399198a0a706a7f0c625f7ff05f087f08625f7ff070998a6a687f706a190ae86868627f68e2f09c8c886262617f706a641c190c0ae36363607ff070e261607f,0x855d2f7f5d2f27057fdd5d85270a7f8a27197f0a70197f0a64277fa7641c7f9c645f7fa7640c7f64279c5f0c7f271c0c6e5f7f6e27df1c0c5f625f7f5f1c64627f625f70647f]))) (.X [0x909087ff070efea6a686766e565e464e363626160dcdbd9d2cecdccc3bfbebab9b8b0afaaa9a7a6a5a09f9e9d9a99989691908d0d0c8b0b8a0a890986848208077f,0xf1efe3e1e0dedddcd9d6beb8b2ac9a988b868483820a097ff0efe0dddcd6d3d2cfcdc7c4c3beb9b8b5b2b1b0afacabaaa9a7a6a09d9a9997968b8a86838209087f,0xe3dc17097f6a680d08027fdce5e3e01a0b7f9796838270097ff0e0dddc180a7fe3e0dedddc190b7fe4e3e1e08d16087f381a19180d08037fefe5e4e3e2e1e0dedddcdad9beb89998858483820b0a7f,0x85380a7f8363097f86380b7f820c077f625f651a7f8ce216077f615e5d601a7fe417097f] 1 84 65536 (.S [0x3eef6f6f3a7f6f6f3f7fbf6f4e7f6fba3a4e3a7f6f3f3ace6f3a4e524e7f6f6f397f6fb9394d397fbe6f4d7f6f3e39cd4d524d7f6f4e4d3ad26f4d5253527f6f524d54537f6f53524d55547fefd454d353d252cd55027f]) (.X [0x355517fb2b1ae5f027f5f51b2b1b0848355027f] 25 55 65536 (.S [0x331817161a197ff0eee3e2dad8d7d588838219097f091a197ff0ee3e8886858382380b7ff0eee2dbd8898883821a0a7f706e625b58494699199818971796168b0a0988080302381a7f,0x876e167f6e585756484746332507030296dddc251617167f1618177feee2e0ddd8d7d6d5d3258218087f716e62605d585756555349484746363533171608030219187f494846361a197f,0x48474644433e38363533302725241a19180b0a09080605040302ee6e6e077f9833167f989746167f6e6e027f706e585756555352444382381a180216027f71535246433018177f976e167f,0x181617037f7063605d381a191817160b83715d555352494847443e383635302725241a19189717961602036e717065646362605a595857565553524d49ee6e037f,0xc9c8c7be38b6b5a7a51a190b86848218037ff070e5e4e3dc59585756555352474443b827259a998b8a896e087fd8d7d616037ff070d9d8d7d6d3d2cd38a7a5a41a1917037f,0xa78685840b037ff0ee63605ddbd9d8d7d6cd380b821a037f896e187f703819057f620818047ff0ee63605ddbdad8d7d6d238b5a71a0b868519037ff070ee63605ddad8d7d6d5d2cd18037f,0x56605d7f57562504036e637fe5e3dcd9d8d7d6b88982706e7ff08a8988590b7f5958566e0a7f5857563e25046e627f56036e607ff0e5e4e3e2e0dc5a59b88a6e0b7ff0860a057f380a0b057ff0eedad9be0b037f,0x48c747c6beb636b535b3b0a7a588820218097f714948474644433e363533302725241a181716897158575655524d4948474644433e272524095a097fb8895a0b7f646e587f,0x985a387feedbdad6868238057fe5560a7fe556580a7f7157565553524744438a58087f65080270587fd8d757d656c3978270097f650964587f3809080b067f47351a190218087ff1585756d5d2cdc949c818097f,0x36353330271a1916066e587f565c6e5c7f9647387fdc9a9956387f564838167f5958575653524d4946436e177f58575655524d494847c6463eb36e187f564847359a999897966e387f8670387f995a387f,0x995b387f9855047f8455087fd504027ff15756d5d3d2c4c3b01a0408027f3538027fa562047f0463627f8463037f8670037f70635db538037f713503027f040b087f166e577f03605d7f5665627fd665587f7165575653524d484744433e6e587f,0x700809067f160857477f715c4644433016a597962525187fd770087ff0978859097f563557027f5d5d037f9a59577f595697960657097f7170625b5653524d4744433e3530271a190908060258577f9a5b387f,0x5a5756524d48473e36353330270658187f564858167fd5716e7ff171d5b0a5256e467feea546177f7148473e49187f9849177f715653524d49464336353027989658177f714d4443979658097f9749187f,0x89560a7f70090a067f5606590a7ff08a591a7f71595653d2524744c34335b030270657087fd6be62577f563557027ff0e299898882571a7f715957564d44435b1a7f9a5b197f5b5756525a197f995a187f9648187f9871587f,0x8847167f1648477f700809067f4847a556167ff1c4c363567f71f0e3e24d4443979688068256097f715d5c5352444333301602d6706359524d433e3027251909065657567f1756357f979656097ff0560a7f,0x856537fd335027fbe62567fc370597ff059087f8859177fb347187fa770067f71524d473e36b333302757187f9857197f988835197f0619187f575235270656197f71595753524d433635302725999856177fd257027f573556027fa547167f,0xc3b0a59a97898871567f714d36352725240847447ff1c4c347337ff1715747c4c336b056337fd335087fc3b057337fc370567fe23e187ff15d567fa708067f0618087f9735187f71524d3e35b330270656187ff1713656537f,0x898871177f715d5c53524d432730177fcda71730257f8344307fd3c436307f4d2725176e307fee5cb6a5978330187f523055187fe355a79a8971187f9871337f6e360357307f4456037f4347087fc357337f573633307fe3dcd271567f,0x985c087f715c4443087f271918705c7f63dc0870437fa444037f035d447f71445d537f71534403dd5d5d177fa444367f3653447fa744357f3553447f5db6b553177f5257087fd257437fcda743257ff0e35d5cd7cda7a5a49a898843177fe371177f,0x1a0944437f634d4327251a0971447fc471537fc371527f71445c4d7f71445c277fcda75c257f71435c527f71524443dccda7a55c5c177f975c527fcda7a55c187f985c527fa75c197f995c527f9952087fe371087fe39a8944087fa7a5995c087f,0xa527267fa7a625247f272625a42424097f0943247f094d247f262524a7a42743277f27270b7f0b3e277f3e620b7fbe62257f2563627fa563437f894d1a7f9a4d437f634d27252444437f]) (.X [0x3a39381a7f] 83 93 2097152 (.X [0x33302d2c2b2a2928272625160754457f716f6361605d5cd5d1d0c5454443c242c141403f3e3936333231302f2e2d2c2b2a29282726251f1e1d1b1a1918165e547f,0xa8572e7fbf57437f46716f7fc160547fc156537f555e5c7fc2ad56457f434433167f434433077f575345417f525345167fc67171457f63605c5e507fd5d0c15d547faec3f1c057547f5d44435345337fd5d1d0c28161547f716f5d5756535254457f] 7 97 65536 (.S [0x504f4e413f3a5d605d7f715e5d5c5352504f4e4443413f3ae06f5e5c524e433f3e3a386061607f6f605c524e433f3e3a3862617fefe161e060dcd2cec3bfbebab83862087f,0x716f4f407f716f44403f3acf5e4f5d4f7f6f3a5c527f716f523f4e3f7f716f3f3e3ace4e5c4e7f6f524e3f3e3adc5c605c7ff160537f716f6053447f716f60445d537f7153524f4e443fddf1716f605d7f,0x5c524338bfef6f5e4f3e383f403f7f6f5e3fbe3e3841407f5ebe50407f605e5dd0efe060de5edd5dc0bfbe5050417f6f605e5d50403f71417fde71457f6f5e504541403ff17171447f7171407f,0xce60527fbe60437f3a6f3a7f3e6f3e7fd2605d7fcf6f407fbe5e417f5e60447fefe060cfc1bfbe5e507fd0605d7f605ebe5c3f7fe0dedddcd2d0cfcebebab86f3f7fefe0deba44437f605e44c3efe0be433f605e5dbf433f7f,0xcf5d4e7fefceba5d527f52605d7fd2604e7fbe5e5c7f60be5c4e7fe0dddcd24e3a7f60dcce3e3a7f524f4e443eba605d5cd2524f4e3a6f3a7fba6f3e7fefba60387f6f60b8383e387f6f603a38be605e4e3a383e3f3e7f,0x445e407f5e6f447fde5e446f407fdec4c06f4f7fde6f3e7fefc4444f3a7f6f5e3a5d4f7f]) (.X [0x8368087f999897895f087f685f9897898362087f] 31 112 939524208 (.X [0x9d71207f] 96 109 15099494400 (.X [0xefa79d9a6e0b7fe3e0b89a8b6e617f] 63 87 1572864 (.S [0x4471407f71f154447f4440f1d47171417f4458547f715457417ff171c157407f57c458407f]) (.X [0xbf58407f] 8 23 4 (.X [0xe31e097f0d700d7f6a706a7fee64097fea8d70097f6e55545351504f3e2c2a0189706a64e3636261605f5e5d5c55545351504f3e39381e0918097f] 7 11 8388608 (.X [0x3f3d3a2a2322201f16070201eee26e6e037f6283620308037f6a6867660c077feae89b836e087fee6e6a685b5554535251504f4e4c3e3634312b272497960d87038202010c087f,0x76e077f870d087f026e027f6a6808027fdedddc556e716f5f5e5d5c5554535251504f4e4443424140ee6e557f] 6 11 512 (.S [0x2e2e257f712e2d2c2b2928a5f1ae2625251c7f9c250d7f6f2c2b2a2928272625201f1e1d1c8defacabaaa9a7a6a09f9d0d0d0c7fefaaa9a727a626a09f9e9d1d9c1c8d0d0c077f,0x26f17171327f9c8d29257f2d2c202a267fefa62a2a297ff1efb0adaaa729287f29286f302c2b2a2927a8f1adacaba79c8d2828257ff132317f7132b131312e7ff130302f7ff12f2e7faf2e7131302fae302e7f,0x190907aa6f27261d190d0c092a2c2a7f6f2a2827261d190d09acf1ef2c2c2b7f716f302d2c2a27ab2b2b287f32302d712d7f6f260d077faba9a88c871c0d7fa62c712d2c2b2928f1712c7f,0x192b297f30292726192d2b7fa630297f322d2bb0aba930302a7f9c2b287f282d2b7f32302b29272619ad2b292826192d712d7fada8712c7f202a277fa0209f1f9e1e9d998d8c89876f2a7f6f30202a30aa2a267f,0x2727207fa027267f19291e7f192a297fa09f9e9d99876f267f6f201f992a267f26302a7fa6302b7fab302d7f2d32307f8d8c871f1c7f1f9e291c7f291f261c7fa6a91e1c7f2729277f6f201f1e1d1c1907a6301f192629267f27261c2b297f,0x96f0d7f896f197f6f191e097f891e077f871e0c7fef6f8c871e0d7f190c099e190d0c071e1f1e7f1e0d0c07201f7f1f1e0d0c076f207f6f201d0d7f0d271d0da7271d7f]) (.X [0x2827242322201f1e1d1b171687716fee6e6a686766df5b5a5857565554535251504f4e4d4c464544434241403f3e3934312b292827241d1b960201070c077f,0x18170c96efdbdad8d7d6d5d4d3d2d1d0cfcecdccc6c5c4c3c2c1c0bfbeb4b1aba9a7a4821616077f9607716f4c464544434241403f3e3d3c3934312b29870c077f,0xa7a09f9e9d9a99988c1717167f20271d1f223c3d1e2b231b166f5b5a58575651504f4e4d4c4241403f3e3d3c3938342b292724232221201f1e1d1b1a199616077f,0xe0d5d4d3d1d0cf24178882811b077fefd4d3d2cfcecdc3bfbeb9b8a7a09d9a19187fefd3d2cfcecdc3bfbeb9b8aba7a1a09d9a9918177fefdbd2cecdccc3bfbeb9b817167f,0x6e6a5f55545351504f4e413d39826a5f413d390207027fa7a2a09f9da39b6e167fefa3a2a09f9d6e077fefd4d3d2cfcecdc3bfbe1a197fefeae8cdbeb9a79d9b966e0c7fe2e11b077f,0x4d444341403f3e3a39382a2722201d1a0c6e5f7fe8026882eabdb9df686e027fdfdedddcd2ce1b077f6f5c524e4d3f3e3927201f1e1d1c9bdfdedddc1b1b167fcfd0d1d507027f,0x6f635c524e4d3e3a39382726201f1e1d1a19095e5d7f716f5d5c53524f4e4d4443403f3e3a39382a2927262221201f1d1a195f5e7f716f5e5d5c545352504f4e6e5f7f,0x201f1e1d1b1a19525c527f9fa0bace5c716f565352504f4e4d4443403f3e3a392a2927262221201f1e1d1bdc6f63626160564d3e393827261d1a1909085c5d5c7f,0x171607014e3f7f716f434241403f3e3938302c2a292827262524201f1e1d1b1a191716ce6e5f1b16074e5c4e7fefbfbeaaa9a7a6a09f9dce5e5c7f716f433f3e39385c527f,0x17cd6e074d5c4d7f9b968155027fa09dbebf5f5c7f9fa9a19e5e167fc4c01a6f6f3f7f5453524655077f6f1f1e1a4352437f9fa29eaba35f167f716f4d302c2a292827262524201f1e1d1b1a4e3f7f,0x1d1b1a191817090807efcc201f1e6f6f3e7fa09f9e813e2a7f2c2a3f3e7f393e3f5c077f716f2726251d1b1a191817073e4d716f423e3938272625201f1e1d1b1a1918cd4d3e7f,0x88241b7f9d1c1b7f17170c7fa09d5f167fb9bf6e5c7f87ee3f167f201f6f4d7f5d404e4d7f4f4e3a6f1a7f1e201f6f527feedfddd26f5c7f206f3e7f3e6f6e6b6a696766636261605f5e5d5c3a393822201f1eef6f1f7f,0xcf4fce4ecd4dc5c1bf3fbe3eac2ca727a0209d2626257fa526247f4e3f282625a42424167fb95d3a7fa51d1c7fde28077f87281e7fdd1e167f9e3e207f206f207f6e396f397fefbe6e167f3e4d167f5f6e237f16cd964d0c7fdf24077f,0xcec107027f87413c7f8154027f3e39276f077f6fc26e077f0751427fe3715e7f87423d7fbe6e5c7fd31b027f9e4d277f464571277f6e201f1e6f277ff1efded6d5d4d3d0cfcecdc6c5c1bfbe2727267ff1ef6fded6d4d3d026257f,0x175d4e7fee40077f8740167f0c4e4d7fcd0c6e4e7fee8c4e077f874e3f7f9e601b7f604f975d1b7f9b5d1e7f9e5d5c7f074f407fee41077f] 6 26 16777216 (.S [0x2424167f6fd5d4d3d2ce4e3fb4b12724201f1d971b167ff1ef6feee060dfdedddc5cd5d4d3d2ce4ec2c1c0bf3f3ebd3d39b1ab27a323a222a0209f1f9e1e1d96881b077f,0x41b03f2a7faa3f297f236e087fef605f5e5d5c555453524ebf3fbdb939a7a3a2a09f9d6e1b7f976f1b7ff1efde5ed6d4c5bfaa29287f6f563f2a29a82828247f51504f4e3f312b28a49724167f,0xc3bfbeb9b8b6aaa7a09d9a1f1e7f6f605d564f4e4d433f3e39382b2a27201f1d1a9ee01e1e1b7ff1ded6d5d4c6c52a297f6f5e5d5c3922201f1e1d1b087faa6f297f885f1b7f504f3f2a7f,0x605f5e5d58565551504f36353423222113a0ef6febe3e1e0df5fdedddbdad8d6d5d1d0cfcecdccbfbe3eb9b820201f7ff1efe3e1e0de5eddd6d4d0cfcecd1f1e7f,0x504f4e4645413f2d2c2b2a1f01a7f1716e5e565554464536351d1a190807276f277febe1e0dfdbdad8d6cdcc4cbeb939b8b6b5b4a7a69d9a6f207f6f207161a020197f,0x1708073e6f3e7ff1ded6d5d4d0cfc6c5c1b6b5adacab812a277f6e6b5b5554504f4e4c3f3e2a261f1b9919171608076f1d7f6e5554504f4e3f3e2a0727715e5554a7271d7f,0x56524e4d433f3eb96b605c5b5a5856524e4d433f396f397f39206f197f5f5edbccb6a79a1f1d7f5b4c261d7f715f5e545251504e4241403f01be715f5e5c54524c381a196f3e7f,0xdedc5856d555d454d151d050c242c141a49b96888781014f4e7fce4f4d7f384d3e7fd6d0cfce385c4d7f874e397f5c524e3e397f5c52504f4ecddc5b5a58d656d2b84d395b5a58b94d397f,0x52d04c46454443c0b030aa201f1d1716076f3f7fd2c3bf6f4e7f5dd6d05c4f7fefe0dbdad858d656d2c3433fa09d9997884e397f524e085c397fdc544f7fee9b873f397ff171e8e7e1df4f4e7f,0x6eeb4c46432a9b979687073f1f7feeebdf5554504f3e2a9f9b9796873f1d7f5e544645441607c39f8743433f7f71ee6e9d9b979687073f207ff1716b5f5ed858d555d4546f3f7f,0xc2c1c007813f3e7fbfa79f46077fbf968746457fc6bf968745447fde5ec6c5bf968744437febe8dfd5c2aba4a19b9693888781d1504f7fdf999788873e1d7f71de55544f46362b2a1f7f71ee3f1f7f,0x1607d252524d7f9b9642417f615e20085d4f7fee523f7f6019085c4e7fbf5e447fd45297883e077f6f71367fdfd1c29b968141407f5e504f4541ac712a7fefaa713f7fefdfd1c2c19b9681403f7ff1dfded4d1d03f3e7f,0xd127201f1d086e557f6f464227201f1dd5ee6e9f9d9b1b9688875555547fd2605d7feeebdf5fd59b96888754537feee1dfd5d49b968853527f53526e61605f5d5856555453d252077f,0xa1969388872323227feee3dfded1d0a396888722207fd360527f9658577fd89657567f7161585716d65656527fe060dbdad8d699524e7f565c567f0855277f1b551f7fd86f6e7fefd1c6c2a09d5f557fef6f5fd86e557f,0x963f277f16086e277f8827197f88271a7f5427083e1a7fef97884c197f4e4c2788083e197f9a993e387fb46f407faba49b968151507fd4271f167f3f271f46167f9717084e3e7f0755517feb3f397fa76e3f7f5f5e515041a3eedfd123227f,0x3333327fef54307f4655167f6f6b085f547fb054457fb332307f5445353332b0c5b530302a7f306f2a7f2a71567f32312b2a201ff18171712d7fb6412d7f7141ad812d2d2c7fad812c2a7f886f277fb0aa453f7f973f1b7fd4c5a49b973f167f,0xc1ab1b017f016e1b7f3d23816e517f1b1651427f6e4642413d2b24231b16075f517fd15f5e7fc25f507f716f615fd142413f362a2322211d1b1608075e507ff16761d1d0c2c1aa5e4f7fd43354b336337f,0x50411b7fcc4ccb4bc94946427f0755507fdbda58557fdbdad88755517f9b41167fc246167fdb5bda5ad858d5554642412b249b51167f9641237f5041968751237f96513d7f4196421b7f71b636aa2a231b1650417ff11b017f,0x973f247fb19724167f342bcc4c4c4b7fcc4b497fcccb49467f9d67507fa2a1938850237f4f68677f6b67cf68507f6f6b681d5f507f9d50077f8824077f0751247f34311f191708dbefd2ce5b5b5a7fefdbd2ce5a587fe8501b7f1b51507f9b71417f,0x5c54507f9f54437f6be15c433f1a6f547fe1d4d06f367f6f61b63636357f36b53535307f312b24087fd656d06f2a7f975b4c7fd4d06b3f7fef361f7fd41a087f974c087f6f5bd44cb6201a1f087fe15b4cb61d881f177f201f1d3f177f,0x99524e7f5361607f974e1d7fdbd66f4e7fef9d99974e207fa1504f7feb9f9a1a61547fd6d4d3d0ab614f7f93504f7fe12ba193884f1f7f549b711f7f9f71207f714ea19f93884f207fa09f4f1d7f4f671d7f9d4f2a7fe16b507feb501d7f9d503f7f3f54507f,0xa2635e7fa25e237f235f5e7fa1635c7fa15c507f886f507f8850137fa19350227f9b2b167f2b61187fab611f7f9f611a7f63a15c227fa25c507f34312b087f616b1f7fa15c507fef5b197f995b527f5260197fd260537f5061087f084f317fb46f567fd66f617fe19e882b1f7f885b177f975b4e7f,0x2c712b7fac2c71327ff132317f7132b1315b317fb15b347f712cab2b4c2b7fab4c347f5b4c6f347f6fb43434317fb431312b7ff1b4b12b2b1b7fdb9b31087fefdbcc9b34087fcc34312b087f9b882b1e7f9e2b187f982b217f2163187fa163227f]) (.X [0x524f4e4d403f3e3a392c201f1d1a9ee1e01e1e1b7fef621b7fe21b087fe8e7e6dfde1e077fe8df23077fef6f9e1b177f6f1e1b971717077fc2c1c0a06e1b7feee2e1c242c141c040231e17881b077f,0xeae9e8e7e6e3e1e0dfdedddcd2cfcecdc0bfbe3ebab920201f7ff1efe9e8e7e6e3e1e0dfdedddcd3d2cfcecdc0bfbebab9aca09d1f1e7f1f1e6f66605d5c539e1e1a7f,0x545352504f4e4d433f1f1a09396f397feeeae9e7e6e3e1e0cdbeb939a7a69d9a9998896f207fefe8e7dfdea322207f9d3a207f6e68676661605f5e5d4f402c2322a0ef6f201f7f,0xdcd4d353d2504fb84d4d397f7153504f4e434241403f2cbef171eee7d3c3b89d9a9998893e3e397f71545352504f4e4d433f3eb9716e6a696766636261605d5c6f397f,0x1a276f277ff1e4e3e2e1dfde5edcd5d4ceb9b853527f7162615f5e555453d2b9b852524d7f3f4d387f626160cec0bfb9385c4d7f5d5c54535251504f4e42403f01cde2e1e0dd4d397f,0x9a9998893e387f9d3f207f71534f4e3f2c271d7f4f4e403e4d387fc45c537f993e1d7f7153524f4e3f261f1918096f1d7f6e1d1a1918096f3e7ff1adac9a2a277f71534f4e3f2d2c2aa7f171531d6f277f,0xba4f3f7fdcce713f7ff1eee7d3d0cfc2c1c09a3f3e7f6361cfc4c05e537f6f5d5c4e443f3e391f1df1cfc071712d7f714f40adcfc02d2d2c7ff1bfad9a2c2c2a7f68675fa3e868df5f2323227f,0xd1c2b98c898881504f7feeeceae9e8e7e3e2e1d4d1d0c2b98c88814f4e7fc05c4e7feee8e7e6e2e1e0ddd4d1d0cfc2c08c814e4d7fb94e387fd06e557f0755517fee6ed08988878155547fd455537f,0xc241407feee9e7e3d0c2c1ba403f7f6462c15f547fe4e2df5f54537f625f09086e517f3f98893e1d7f534f4e2c9d9998893e1a7f9a1f1d7fd044437f535044c39a43433e7fc26e507fee8c89888151507feeeae8e2504f7f,0xf1d3cfc0ac6f3f7fa0403f7f71534f2ca09f3f1d7ff1efe9a09f9d3f397fbf534e7fba4f397ff171e6e3e0ddd353d2504fc3433fa09f9d9a4e397f524e5c397fd062547f6409086e557f98893e197fc16e427fee41407f,0x636261d1444140095e507fd05e5d7f415f5e7f416e5f7f6361605ed020095d4f7fc0674f7f6a6967664f7fd3cfcd664e7f63605e5d407f9d4e207fa09d524e7fe92c713f7f71534f402c3f1f7ff1666360d0cfc05d4e7f9f711d7f,0xa2a067237f2368677f6c696763615e4f7f68a25f237f6151504f810107017f0751017f87510c7f6a6968507f6a6862507fd068517f610908016e017f6a68620908816e517f6e620c0908075f517fd15f5e7f8161507ff17150417fd0715e7f,0xe3e04e387f534f4e403f387f4fb82c3f1a7f9a53437f433f4e1a7f1a5c4e7fe3e01f1a896f5c7fdc6f5d7fef665c5d207f9f4f207fef5d227f5d6722207f675d5e227f225f5e7fe3715d7f9d4f4e7ff1694f7f696367407fc0674f7fd3cfcec0604d7f4d66607f,0x606f1a7f711f6f4f7fe0d3cf6f667f534f661d7fef699f9d66207f2067667ff1634f7f630961537fc063607f8109087fe48955087fea55890151087f090862517fd162507f6362098161507f646361547fd4d3d081614f7f636109604f7fd3cfc0604e7f,0x891d187f183e1d7f983e397f3e9839097f096f397f9d53527f9d52207f536f1f7f6953661f7f534f601a7f] 0 8 2048 (.S [0x6ae96969507f506a697f69ea6a6a4f7fd0cf6a397fead050cf4f39097f093e397f893e1d7f09531d7f534f61097f61b950097f0962507f8962517fe1d1d0cf09017f]) (.S [0xc071447fc471537f716f44401f1a5c537f5c3863537ff1d0c0634e7f4e6c637fd363547f5464637fe9dc711f7f9f712c7f9f2c207fe9dc2c40207fa09f403a7f409f9d9a4f3a7fce3a6c4f7fcf6c507f6c696a507fd06a517fea51097fd464557fe455097fd5d109017f,0x29a626261d7f1d2c267f2b26ac1d2c6f2c7fac6f1a7f9a6f537f9a53387fb8534f7fb84f407f4063387f1d4f2c7f53b82c4f1a7fd39d9a4f1f7f9f4f4e7f534e401f7f63d353ac1f6f407fc06f697f696350407f53711f7f6963d353504f4e71407fd071447f,0x29ab2b2c2b7fa9262ba62b267f])))) (.S [0x6f2726251e7f716f2e2d2b2a29281e10a5f1ae9e989025251c7ff1aeaaa6a5901c0d7f712e2a26251e1c188daaa60d0d0c7f6f2a26201f1e11100d8cefaaa09f9e91900c0c087f,0x716f2d2cab2b2b287f201f1e1e0c7f8c1e0d7f101c187f9c2a257f916f127fefa7a09211107f6f2a272012119010100c7f2d2c2a267f6f6f2a7ff1efa6a52a2a297ff1efadaa29287f29286f2b2a29a8f1adab2828257f,0x19182629267f2619182b297f292619182d2b7f2b292619ad2b292619182d712d7f6f2a27a62619712c7f6f2d2c2b2a29272618f17171327ff132317f7132b131312e7f31ae2e2e257fa771712c7ff1ef2c2b7f,0x1e0c201f7f2a6f1f7f8c20117f2a1f1e19110c6f207f201f19110cefa09f9e916f6f277f6f201f1e11a76f20272a277f1918aa6f27192a2c2a7f9e98902a257fa59c2a267f1f1e1c19180da62a1f29267f,0x192a207f992a267faa2a9926187f98260d7faa2a18107f902a1e7f100d982a26100d181c187f26901e0d7faa18101e1c7f8d1e0c7f261c180d0c9e2a260c1e1f1e7f9f2a207f])) (.X [0xddd3c4b2b1acab8d8c1e1e1c7fe4e3ddd3c4b2b1aeacab9e1c187f251c18706f2c2b2a2928272625241e1c98f1efd3c4b2b1afaeacabaaa9a8a7a6a5a488871818097f,0x2a292816a52525187ff02e187f6f6f207fef6f201f7fe4e326187f2e281e0d7f70262518167f7029252e18177f2c2b2a291e187fefe0ddd3c4a01f1e7f706f605d534432312f2c2b2a29201f9ee4e3e01e1c7f,0xb3b0aeacaaa7a429287f302f3129286f605d5c533231302f2c2b2a292726a8f1e0ddd3c5b3b2b1acaba7a6a497968c2825715d5345333231302f2e2c2ba528257f,0xc4b12c2c2b7f716f605d53454433322cab2b2b287f2a71457f276f277f2718ef6f6f2a7fa52b297f969727257f5c712a277f2f3129250d7fafa6aea52c297ff1efe4e2dfdcc5a5a42a297ff1efe0dddcd3c529287f,0xa75f5c7f892c187f8d32257fa532307f972a287f8d2b257f972f2e7fa7452c7f9728187fa630297facaa64187f4571712c7f5d5371322b267ff1efe4e2e0dfddd3c52c2b7f] 38 41 33554432 (.S [0x282425247f2426257f3231302a2927f1b2b1b0aea9a8a5a49871712c7ff1a4982c2a7f7132312c186f2a7fb2b1acaa986f277f2825241827267f6f31292826252418a7323130a5a418272a277f,0xaa1831297f292625187f71302f182e257f2518ae712e312e7fa69831247fa6a52f287f2fa9a6a431287f302f2e2a29282618b1302e2824183132317f312e28241871327f3231712a7f323118a471323125247f,0x2571277fa571307ff17130277fa7a530267fa730297f30a729267ff17127187fa92726187f182f267f982f257f30982f267f2625af26182fa6312f7fa5712a7faa71327faa32317f9871297f713031297f]) (.X [0xa69897968c8a898887838271712c7f706462605f5d1817160c0a090807acf1eee4e2dfc597968c888783822c2c2a7ff171eee2dfc5453230ac2c97968c8783822a277f,0xcddf0b3a9a8a69f8c5d5d537ff0dd9f8c53447fb353457fe4d345447f70645d53450c71447f2b71327f70605d534432312f2927260af1f0eee4e2e0dfddd3c545c4b2b1afaeaba9712c7f,0x1c17160d0c090807e3ddb46363607ff0eeddb2b1af968c8762617ff0eee2ddb4b1af968c8761607f6e636261160c07e0f1f0e3b1afa99f605d7064636261602618dd605d7f,0x3023132317ff0eeddb2b1afaea69e9c97968d8c89888764637f706e64625f312f2e271817160a090807030271327f33a8a6a5a49e8d8c322b7f706e6434312f2e261ee3631e7f,0x70646362605d34322b282625241e1817160d0c08072f312f7f706463302f2e292826251e180d09b1706e646362615f33302e2825241e1817160d0c09080732317f,0x9626187f715da631297ff0312f2b268925187f70311c18160d092e257f7064251c18170d09ae2e312e7f605d312e1f1817160d0c08072f297f31a48c2f257f2b29282625241f1e0d0caf71312f7f,0x5d33a9168d8c31287f605d71297fa971267fe471457feeddaba9888726187f71e4e35d3231267f716e64635d32313018160c08072f267fa6a42f257ff02b29a52f187f8d0d281e7ff0e4e33128988d8c2f1e7f,0x700d251c7fe38d322f7feedd968c888729267fb2b1af635d7f605d291f7fdf70627fe41c097f09251c7f8d31257fdd162f287fb2b1615d7f8d311e7fa85d337fa8332b7fb32b297fa92b267fa732307fa730267f33a630297f6e333017160807030231297f,0x636160317fb161347fb1602f7fb270317f3463617fb264317f60b1632f7faf601f7f9f605d7f9f5d297f898d32317fb2645d7f9729167f292428167f9628257fb2625d7ff031187f0c625f7fe48c715d7fe3342f7fb2700a7f320af07070647fe48971317f8c70700d7f70641c0d7f,0x6208702f7fb1af0c70327f0c312f7f8c310d7f0d32317ff08d8c8832097f0971327f8971647ff164327fb264637fe30c32317f0c71327fb262617fb261317f] 2 7 2097152 (.S [0x242f167f962f287f28262496b2af1616077f322f166e077f6e322f0c077f6e32078c6e070c0d0c7fb232af2f6e087f6e0c07700d7f8d0d8c0c70647ff064627f7064b232af2f9688876e627fee62037f6e6283620308037f,0x32a7b22727267fa726257fa7a625247f272625a42424167fb226167f162f267f]) (.S [0x31290d087f6e5f312e1796160c64097f08700d7f6e625f3117160c0988080770647fe46489700d7ff070a90d0c7feee2df3197968770087f70640d098ce4e2dfa9890c0c087ff070a98d8c0c08037f,0xa929966e177fee17097fa9296e027f085f317f6e82290207027f028729076e077fa9979689876e087f02ee97968988876e6e5f7f6e312edf6e171608075f625f7fb1975f087f89885f0c7f0c625f7f6e5f160c0764627f,0x172e097f97172e297fae9729167f2e2931167f2e9631097f8931087f8931167f312e9629166e167f175f2e7f176e5f7f]))))) (.S [0xb2b1ab2ba929a828a52583036e547ff1ef6fe86867e2d858d757d656d5d4d2d151d050ce4ec242bf3fbe3eb2b1ab2ba929a828a5259b1b989788830381016e617f,0x4228251b17d168621b17085155517f71685128251b1708016e557f70681b18170883685251422b2928259b1b189717036e037ff171ef6fd858d7d650c242bf3fbe3e6e547f,0x4e3f3e28255657567f716f685655524e3f3e58577f716f685756524e423f3e6e587f522f292826251c9bf1d2d1c2b2b1afaba9a81b1b177ff070d6d2d1c2aba9a8a59b1817037f,0x5108037f1818037f706f6a2f28250de8f1efd1b2b1afaba8816868627f6f68512b28016e627ff1716f4f4e282556537f71555453524f4e4241403f32312d2801d6716f6855545257567f,0x2fe7b2b1af6767617f28251b51427f716f562d014f407f716f403f2dcf6f4f534f7f716f443f2a292825ce6f444e524e7f6f4e4d3e292826251c1bd25256527f0351427f8168517ff068087ff0e808037f,0xb1af98188909706a7f32312feaf070b2b1af2f286a6a687ff19770087fa5680d7fd2a9a61c1b7f0d6a687ff0b2b1afa8988d896a6a697f706a312f28180d09e9f070b2b1af69677069e769677f,0x812828257f716f55545352514e423f32312f2b292801a597892525187f5229269e1c187f292826251e1c98f1d2b2b1afa9a8a6a51818097f7132312f29282625181770097fb2706a7f,0xf1efcebfbe2a2a297f4e3f29257f716f322caba52b2b287ff1efd2cebfbeb2aa29287f29286f5653524e4d3f3e32312f2b2a2926a8f1eed6d5d4d3cdc2beb2b1aba6978928257f,0x2dd05054507fa8a59b6e427fa83e2a7f4258567feed8d642037f9728187fa84d3f7f2a3f3e7f716f4d2a28253f4e3f7f3e6f3e7f563eef6f6f207fef6f201f7ff1efb12c2b7f7171407fefa01f1e7f6f201f9e1e1e1c7fa56e517f6f6f2a7fbf564f7f,0x3132317fd6ad816f407fef312c7fe8a8a59b322b7f40716f7f6f31322c7f6f6e685655312c2b2a2928251b18170971327f6f6e564e44403f32312c2b2a29181709f17171417f712d507141d050417f,0x1b9818971789092f287f1809a652262f267fa932317f31182f297f6f68292826251baf6f6854532826251b1817092f312f7f6f2f292826251809b16e6856555428251b18170932317f,0x6f5654ce443f713f7fcebf712a7fad812c2a7f2d2c01aa712a322a7faa32297fa553317fd252a98926187f52262f187f6f68545352311b17092f257f321831297f6e56555453a9a59831287fe86831a6a59b2f287f,0x8156287f6f68282581560155017f8155287fa552287f5655535254287fbf56547fbfa854257f256e547f286e567f6f562d017fee97251b7f0926257fa652297fce443f7fad56417f5641adef812d2d2c7fc156427fc241407fc2403f7fc03f424140bf413f7f,0x52be3e4d3e7f3ecd4d524d7fcdbe52267fcdbe52287f2853527fa853257f3e56527fd226097f522625097f8925177f5352be1756257fbea556287f566f257fefa5563f7fa5534e7fd34e447f4e71447fa553287f6f2568567fefe8a556017f])) (.S [0x2529257f2825242a297f29712a7f0d18167f8970187f700d09980d181c187f1c1e187f1c189e1e211e7f1ea11e2122217f2171227f25242b297f2925ab25242b2c2b7f2b2524712c7facab2baaa929a525a424a2a12171207f,0xee6e241b020c077f6e030c087f6e16080703028c6e1607020c0d0c7f6e160c07028d0d1c0d7f0d700d7f8d70097f0c1b0c7f6e0c07241b7f6e1b160c07a42428247f1c250d7f1c0da52528257f2524a8242829287f,0x16241b7f241b96a49b1616077f241b166e077f1607ee6e6e037f6e6e027f836e087f6e820207027fa49b966e0c7f]))) (.S [0x6570657fe570647fe470637f706564e3f070e56363617ff0e5e3615e7f6570657f65646361f070706b7f70706a7ff06a697f70eb6b6b697f706b6ae9f070eb6969677f706b69e767675e7f7067656361def0e75e5e547f,0x63e56370657f]))))) (.X [0x2c2b2a29282726252421201f1e1d1c1b0197f1efd7d6d5d4d3d2c747bfbeb737b636b535b434b2b1b0afadacabaaa9a8a7a6a5a41a1918878382811717087f,0x272625201f1e1d1c19180a099bf1efe2d7d6d4d3d2c7bfb6b5b4b2b1b0afacabaaa9a8a1a09f9e9998968a89878382811b1b177f25241b17706f3f3e2d9717087f,0x1f1d1c187fa69f9ea462177f373634191817077f201f1e1d881c177ff0efd3bfb9b5b4b2b1afacabaaa7a6a4a1a09f9d99968a1c1b7f2625281c1b706f523f39302f2a29289b1b177f,0xb3b2b09626a726257ff0dddcd2c7beb2b1b0afacaba7a6962525247f71705d5c555453524d433e3231302f2e2c2b2a2928272625160702a4962424177f261f1e17087f98261c7f,0xf1ef6fe8e767e5e2e1dfdedddcdbd8d7d6d5d4d3d2d1d050cf4fce4e4dc8c7c6c5c4c2c141c040bf3f3eb939b82d2c2a1d2727267ff1dedddcd4d2c8c5b626257f,0xefe7e1dcd7d6d4d2d0cfcec8c7c5c4c3c1c0bfbeb9b8b5b2b0aeacaaa79d29287f6f5c56524f4e474443403f3e3938353231302f2c2b2a2927261da8e72828247f,0x4f4e4d47403f3935342c2b2a292721201f1d0a9ee71e1e1b7fb0af3f2a7facab2e297ff1efe8e7e4e2e1dcd8d7d6d5d4d2d1d0cfcec8c7c6c5c4c2c0bfbeb9af2a297ff129287f,0x3f2c2a1f197fa3a2a16f207ff1ef6fe7e2e1dfdedddcd3d2cfcecdc0bfb998201f7ff1efe7e1dedddcd4d3d2cfcecdc7c0bfb9b5acaaa7a01f1e7f1f1e706f5d5c53529e1e1d7f,0x96168e8a0a89098808870702276f277f276f6e68676562615b5857564d48473e39383736353427261d1c1a1918170e0a090805ef6f6f207f6f6f2a7f9627257f961d1c7fe8e71f1b7f,0xe565e262e161df5fde5edd5ddc5c5b585756555453524847464544b939b838363534333231302fa323a222a121a09f1f9d1d9c1c9b1b9a1a991998186f277f,0x26211f1c1b1998189717160a0908070502016f1d7f715554535251504f4e4645444241403f333231302f2d2c2b2a29281f16070201a7f171ee6ee868e7676f277f,0x41403f333231302f2d2c2b2a299f9c9b999897968a89870201271d7f716e6865625f5b58575554535251504f4e4d484746454241403f3e34312f2b2a29a66f1d7f,0x312a1f16080702013926206f397ff1eee8e7e2e1d8d7d6d5d4d1d0cfc8c7c6c5c4c2c0b5b4b3b2b1adacab979687812a277f71e8e25554535251504f4e464542271d7f,0xc4c3b8b6b5b4b2b1968887823e3e397f71575655545352514e4d484744433f3e36353432312a27260201b9716e6762615f5e5d5c575655545352514e4d326f397f,0xacab97968887823f3e7f015155544e433f3e715f5e5d5c55545351504f4e44434241403f32312c2b2a16070201bef1eee7e2e1dfdedddcd7d6d5d4d3c8c73e397f,0x4f4d402c23221608076f207feee7e4e2e1d8d5d4d1d0c2b3ada4989796898781aff12c2a7ff1eee7e2e1dfded7d6d5d4d3d1d0cfc8c7c4c2c1c0b8b6b5b4b2b13f3e7f,0x3027267f535d525c4e4f403f201d7f64586167542d716f6764626158545142ade4e2d8d1c299972d2d2c7ff1eee7e1dfded5d4d1cec2c1af98403f7f716e6762615f5e5d536f207f,0x4645441608070201c3a443433e7faba12c712c7fcf27ce71407f3f6f201d17087fe52b298a26197ff1dfa39822207faaa0ac9dad62177feed0aba9a69d9942417feed1c2ab9941407f163336321927267f,0xadaca69d9a9996888785828146457ff0eee2dfc6b19998968a89888785828145447ff1eee7e2e1dfd4c6c598968988878244437f4443716e6762615f5756555447c343017f,0x615f57565447464544363332312c170702b0a43030277f62c62d2c7f5b05261d7fc69b2c2c2a7f522a1d1b7f5f5e45231d7f5f5e45a3df2323227f9c9b3f397fb5211f1d7fb0c44e3f7feed4b3b2b1b046457f,0x982b267f62575433307f6167574533716f6762615f575445b3f0eee2dfc6998a8987823333327ff171eee7e2e1dfd7d4c6c5b3aea49b98978987823230716e6762b032307f,0xd6d1d0cf88814e4e4d7f6e62615f5e5d5c575655545251504f4e2008070201cd4d4d397f514241277fa741407f71712d7fa5473e7f98211d7f9c2a1d7f4471277fab4e407fce47437fb829277fdf8726167f332d6f1d7f8a2b267f,0x55545351171608070201d2a6a452524d7feeaca69d99988a89888151507feee5e4e2d199988a898881504f7feee7e4e2e1dfd1d0988988814f4f4e7feee7e2e1dfdeddd74e4d7f,0xcfceb1afaea49c9b999897968e8a898887828154537ff1eee8e7e2e1dfdedcd8d5d4d1ceaea49b9897968988878253527f5352716e686762615f5e5d585756d252017f,0x2f2a2927261df17171337fa746447fb9524e7f825f557f6e6e557fcf5e537fd05f547feedecfceb3b2b1b0afaeaca6a49f9d9c9a999897968a898887828155547f9deee8e5e2dfdddcd8d5d154537f,0x9670177fe731247fe82a247fa65e3e7fa648367fa65d327fa532277fa6544d7f8926187f1827267fb554327f97271b7f98291e7f9a3f207fd533327fd532307f55b0a65c307fb15f027fb254457f7198271c7f9c711d7f5554a6a5716f605d564e473f3e3431f171277f,0x8239017f9d504e7f] 8 23 4 (.X [0xa55517f8a55097f8a1b177f7070097f8865647f55516e097f9e8864097f9e9697ee9c0a097f706e6a69676462615551451e1c1b17168a18097f] 1 6 2097152 (.X [0xb9bebfc6d502706e625f5b5857565554524d4645433f3e3982716f625f4645433f3e393736343331302f2e29272625241d1c1b191817160a0908810207027f,0x8546027f9655027f575655017f58465502017f5756545355077f610a090807017f874d027f] 48 112 114688 (.X [0x813e027fdf1d167f0702713e7f396f1d16077fdfded5c6878226167f6f39261d27167f554616070231277f6fdfd5c63f2a271d878271317f] 35 45 67108864 (.S [0x28ab282b2c2b7f2b28712c7fac2cab2ba871327ff1b2acab28247ff132317f7132b131312e7f31ae7132b1312b282e2e247f]) (.X [0x8843247feee29730247f9b2f247f43302f2e247f] 37 110 65536 (.X [0x1d1a6f557fb9553e7f3e6e557fee3e027f5f6f1d7fdfd56f027f6fee39027f4d3e8239077f87823e017f3e8739017f8139027f8239167f813e397fa751427fefa6501d7f50a7421d7f51426f1d7fd5c6826f167f96878139267f296f387fd1c239a996876f267f,0x9a5f557f5f5e54267f9a5f547f5e6f267fde6f547fefa69a99541d7fa654277f2755547f5e54a79a551d7f556f267f] 1 46 4 (.S [0xa454267f550724177fa6a50a0908027f0217087fd5d4178724027f252426027f9f522f7f082e247fa6552f7fd519027fa49c552e7fa6a49f9b542f7fd429027f26242f077fd5882e027f0731267f8731027fd5d4d2312e292625241918872f027f,0xa652197f8a6f267f9c55197f896f267f8a8926087f262524087fdbd5d219027fa609027f6fa6a519180a0908027fd50817027fd58217077f178824077f0726247f526f277fefa6521d7f99521f7f1f54527f9f541b7f2754527f52a79b541d7f9d54297fa954247f2654527f,0x1818087f8818027f3736186f027f826f6e7f826f097f826f0a7fee8a896f517f881c097f1c55097fef51277f2755517fa79c551d7f9d55267f9c55177fa69c9755197f195b557fd16f5b7fef55515b277f55a7995b1d7f5b6f277feedb6f527fef5b52277f5ba7521d7f9d52267f,0x312b282725241c1771327fb232a8a5a49c97712c7f1c17acf1712c2c2b7f71322cab2b2b287ff1b2b1acaba69c28257f0837257f8837027f7132312f2c2b28a52525187f8837367f8836027f2598a51c18087f,0xa4312f7faf24177f2f241c177f971c087f2408251c7f252f1c7fa626a431287f31a5a49c1c97172f287fa631277f2825241caf28a727251c172f312f7f2f282726251cb1282725241c173132317fa8a5a49c322b7f,0x2431267f]) (.X [0x9d33277f5551339d9a46277fdfd1276f467fd5c66f6e7faa55307f45a79a461d7f261d1a6f467f39276f077feec6876f027f01271d7fee1d878127027fbf55437f436e557f55d2c36e307fee30027fee8843027f6f433f3027261d19872f027f,0x51422d197f992d267f5f55519942267fa6421d7f9946057f01260a7f876f337f998a33267fefa6331d7f161d1a7fa6992d1d7f8726027fee261d027f26871d017f6e5f555142332da61607850201461d7f998a331a7f5f5533461a7fefa633277f,0xdfd5d4c5b3810a027f995f467f02190a7f5f5554460233197fd065517fe551197fe59951267f5f6f397fcdbeb85f1d7f5f519955267f5fa6551d7f9a5f557f9d51277f519d9a55277fdfd1276f557f5f51cdbe55397fbeb955267f9946267f9951427f,0x995f557f8e5f0a7fded465557fe55f550a7f] 28 65 67108864 (.S [0x26b1302826241b173132317fa8a49b322b7f312b28241b1771327fa6322c7fb232a8a49b97712c7f1b17acf1712c2c2b7f71322caba42b9b2b297fb1ab2b9b291d7f3231302c2a267fa62a1d7f2b2a29421d7f,0x2430267fa430297fa4291b7f1b31297f309b1b31267fa631247f9b312f7f9b2f177fa4312f7fa49b1b97172f287f2fa49b1731287f30a831297fa92f2928241baf172f31302f2928b1312f7f]) (.X [0xb062467fe8e26f467fefb0461d7f6e68625551422a7f625846aa421d7f] 85 86 536870912 (.S [0xb23271407f715d4e322b4f407fbf564f7f71403f322bcf5d324f534f7f4744534e7f714f4e4756537fa9a856437fa4564d7f715d53524f4e433f32302a2928d6524e4d433fb5302a2928275657567f,0xaa6f397f564e449d3f277f2aa79d3f397f392b2a29271d4e3f7f47443f39302a2928271dce5d39301d4e524e7f5247564e7fd2ce5d567f56ddd6d2ce5d5d537fddc753447fab4e407f5d534e2771447fddc471407f,0x3256327f47b22aa828a42456307faaa956277fd6c7a6a430277f5647304e277f28a74e447fa532277fa7322c7f2c71327fa9a8a5a4322b7f32ac712b7f4744534e7f4e5d537f71322caba42b2b297fb2b1ab2ba7291d7f2b293f1d7f2a6f267f,0x5732247f47b135287fa835327fa832297f32a831297fa835247fa8a435327fa5a42f267f2f2e292825b1352e2928253132317f26302f7fafae47307fa82847447fc4b1afaea8a447327fa6302a7f312f2eb257473529282456327f,0x242e257f2524ae25242e2f2e7f2e2524472f7faea547287fafaea547317fb1a847357f3128b53557357fb557327fd732247f]) (.X [0x706f6765646261605f5e5d5c39201f1e1d1c1b191817160a090807ee6e6e587f676158347ff0ee6ee7e1b4888158577ff0eee8e5e2d858b49b99988a88878303828157567f,0xa66e277fa76e1d7f616e557f646e517f086e087f076e077f5f6e5f7f555146626e627f5545332c2ba69c99986e097f] 6 109 256 (.S [0xc471537f71445d537fd3c471407f71534f407f7140cf4f5d4f7f71534f44dd714f5d605d7f715d4fe06061607f6162607f61606e627fe262e161e0606e077f]) (.X [0x1918170a0908836e027f67e5656261d4d3d2cfcecd46c340bfbeb92c1f170a09086e557ff17170ef62d5d4d3cdc6463fbeb92c2aa7a6209d1d1b96160a0982076e077f,0xb0a79d9a1919187ff0c7b8b5b4b1b09a998a1818177ff0b8af9a99988a8917167f3f201b163f382c2a201f1e1b1a19181796f0bfafacaa8a891616077ff17062b4a61c996e027f,0xdf20167fe52c197f8a2c277fe271467f036e037fdf71557ff17155467fbf276e077f2c201d0a7f543f6f1a7f71196e557fefe21a197fcdbea76e1d7f2c2a8a27197f54086255467faaa09fac9e6e167f6fe53f2c2a8a1d197fefc7b8b5b219187f,0xac58557f872a207f] 83 97 6291456 (.X [0x9d1d9919178a0a098262557ff16fd3d0cfc5c03938b39d1d1a190e0a5f547ff1ef6f686765615fd7d5d3d0cec6c5c33938b3b0acaa9d1d1b1a9919170e0a088262547f,0xa62577fef58d2ce48aaa0178a08611d7f61585048bfaaa09f08671d7fc5c4b5b2b19d8a67547f57bfb8b0afaaa954197fefe5d5d3d2c5c4b5b3b2b19d8a61547ff1ef6f676561b93962557f,0xe765557f0955027f2c2a7162617f62686f2a7f700961457f65645f507fb9b062547fe8390e6f547fe8c86f617f4533620a7f309b2f177f4817542f7f271a1d177f888319027f1d0a5f457fd3d567617faabfb057547f70190a62027f6f68651d62577f,0xb11c1808027f1b08878317027f27026e177f976e557f883f1a7f881a177faaa06e527fd26e617f0846437fa6501d7feb670e7f6e0862437fcec362397f464362087fc362307fde715f7faa48457f9f68677faa451d7fbf611d7f1d67457f1a54087fbf61387fb861547f8ee567547f,0xb370617f08433f7fe771627f1730207f436e087fd41b027f883f1d7fe550267f9730277fd71b037f3f2a271b7fa71b077f989c03027f83871b177fd7bf08027f] 77 86 1879048192 (.X [0xa0076e2a7fa0614e7f03190a7f6e07622a7fe5581d7f9d58487f1957037f65190a6f577fd71d6f487f29541b7f6761361b573f7fef48267fa6482f7fbfafa6482a7f6e686761481b07572a7faa624e7fbf36307f3057367fa9544e7f626154bfb0aa574e7f,0x206e177f072a207f] 96 102 8388608 (.X [0x1b1f1d7f1f681b7f9f682a7faa68617f3f47361b7f473f48367f4857367f4861577f715754534f484744403f353432312a67617f] 62 96 268435456 (.X [0x1f35317f9d342a7fb0442a7fb0a7472a7fb0443f7fefafa99d9c99322a7fefafa99f9d9c9b99352a7f474440afa9712a7f714435343231612a7fefb0aaa9a79f9d9b99473f7f4744b535b434b131aa613f7f] 63 112 2 (.S [0x5f5e614f7fcf61547f5e545f4f7fcf5f557fd55f547f5e61546e5f7fdfded4546e627fee6ede62617feee2df61607f6e62615fe0df60605d7f60dd5d5d4f7f615f5e5d54cfe1dfdeddd54f4f407f615f5e5d554f71407f,0xcf5f5e7f]) (.S [0xb534312a7f6f3f2f2a291f1c1918b16f352a1c1b183132317f9f9947277fefa79d47307fb047447fb0442a7f4744402a7faf35327fef4740b8353132297f34312f291c1b1871327fb4b232af2a1d981871407f,0x9d9b9947297fa947407f9f35297fefc0403f35342a291d7f1f1d1b192f297f9c9b312f7f47349b35297f6f4038341d1932297f34299b1b35327f291f1d1c1bafb2321d1c192f352f7f6fafa99f9c991935317f,0x1b311c7fb11b187f311b34187f9b1b9834197f311918b49b999834341d7f1d47347f1c3f317f3f6f317fef9c3f1d7f9d9c3f1f7f1b47197f1b35317fbf6f1f7f6f3f9b1b471f7f479b351f7f9947387f9f351d7f4735342a1d7fefb89f47297f])) (.S [0x626e617fe2e16e5f7fee5f5e7feedf5e537fee6ee262df5f5e61537fd3613f7f])) (.S [0x2019180a0908070302f070706a7f1d67087f701c096a677f70706b7f70eb6b6b697ff0e79c896a697f706b6a1c09e9f070eb6969677f706b6a69651e1d1c0a09e7e5d050aca08a81016767617f,0x2c65647f6e64625f5150e5e7d8d76570657f342c2b201e1d1c17097f6e67c54534b333ac2c2b9e9c9b1b1998170a8808070382028101706e656258574534332c2bf070097f,0x1d99b4acab8919190a7f1e1c1b886e1e9d1918010809087fa00809077f1870577fe767e262d757c54534b333ac2c2ba0209e1e9c1c9b1b19981808830281700a7f6e625f515065647f,0x62701e7f64622c6e517fd1ac6e017f706e671c180a0908017f011b087f6e675150342c1e1c1b18810107017fac8170587f0357187ff01e1c9989811b087f7057833409036e037f836e077f03879b1b03010708077f,0x1701c7f9e9c701b7f9b70197f8167507fac70337fac9e67627f626e1e7fb370457f4554337fd067627fd062547f6245335f547f544533df5f625f7fd0ac62517f67e26e5f51502c1e6264627f81180a7f9e6e087f810a027f342c2b9b19097f2c191d097f,0xb41c177f08980301181c187f3418171e1c7f341c18172b1e7fab2b811e097f2b0901701e7fab702c7fac9e1e8170677ff067207fa0672c7fe72ba02c1c7fe7b41e097fe7b4ac2cab2ba01e83811c097f67ac2caba00903701c7f,0x83341c7fb4831c017f81341e7f1e1c0318017f838118087f])) (.S [0xa42f267f26302f7fa831297f3031267f302f292826b1302826243132317f31282471327fa6322c7fb232a8a4712c7ff1712c2b7f712cab2b2b297f3231302c3f267fb1ab2b291d7f2b29a63f1d7fb19d3f087f3f57087f1d4e3f7fbf1d574e7f,0x2431287fa431297f31292f247f])) (.S [0xbfaa0862547f6f62391d5f547f6f655d5c514f4e4d3e3926201d5f5e7f6f5e5d5c54514f4e4d3e39206e5f7f6564dfdedddcd1cfce3f2a26a01f1d6e627feededddcd0cfce0862547f,0x5c65087f6f4f4e4d3f3e392a26201f1ddc6f65624d3e39261d085c5d5c7f6f655c4e4d3e3926201d5e5d7f5458087f08e5dd5ddc5c6565647fe4de8865627fbfaa9f62557fde58d5d1d062547f,0xaa26201f1d086f3f7fd43e3f1d7fefd454d151a6a09f9d3f397f6f62392a26201f1d084e3f7f6f625dcf3f392a26201f1d085c4e7f5dcfce5c4d7fbfaaa69d085c3e7fef5c4ea09d4d397f395c4d7f,0xe2623f2a7f883f267fbf501d7f625e5008541d7f263e087fe22a267f883e1d7f625e205d4f7fcf5d5c7fe2883f1f7fe2d13e9f883f1d7fe22a1f7f883f207fe2625451504f9f2a1d7f261d086f3e7f545150261f1d6f2a7fd4d1d0be6f3f7f,0x4d5d1d7f4d6f1d7fcd6f5c7fcd5d207fef5d4d5c207fa05c4f7f5ddc4f1d7f1d624f7fe21d087f081f1d7fa04f1d7f1f1d3f087f3f51087f3f0862517fd1625e7f62d11d5e4f7fcd5d4e7f6208503f7f])))))) (.S [0x29ab2b2c2b7f2c712b7fac2cab2b71327ff132317f7132b131312f7fa92b267f31af2f2f267f2f2b29a62f266f267f]))) (.S [0x9c2a1f7f9f9c2a1d7f1f1c6f2a7faa6f297fef2a291d7fab1c177f2b1c25177fef9d29277f272b297f1c17a5172528257fa72725172b287f2a292827251cab2a2827251c172b2c2b7f2b28251c17712c7fac2cab2ba871317f,0x9c2b2a7f])) (.S [0x31312e7f31ae2e2e257ff1b2acab28257f71322e2c2b28a5ae25251c7faea51c0d7f2e251c700d7f8d700c7f700d8c0c0c077f251c0d0cf070700a7ff00a097ff08a09087ff08a8908077f700c0a090887f0708c0707027f,0x2cab2b2b287f282c2b7f2b28712c7fac2cab2ba871327fb2317132b171317f])) (.S [0x6f322cab2b2b287f9871227ff1b2b1acaba628257f7132312c2b28a52525187ff17122217f7122a121211e7fa11e1c7fa19e1c187f6f2c29282522211e1c98f1b2b1b0afaeaca9a8a7a6a51818097f,0x18ae2e312e7f6f302f2e2928272618b16f302e2827183132317f6f312e1871327fa8322b7f2b71327fefa7322c7fefa7312c7fb232b131b0afaea9a8a698712c7f6f18acf171efb12c2b71ab2c2b7f,0x2731297f7130a92631287fa631277f713130277ff17128276f307fb06f187f98302f7f6f2f27187f6f30a9292726187f716f3130a7182f267f31a6982f287f6f282726af716f28a72726182f312f7f6f182e6f28ae2e287f,0xa631307fa630287f286f307f6f71287fefa871267f2871307fa8a671297ff129277fa971317f])))⟩
noncomputable def E8 : Ct := ⟨4, 12, 105, 0x898879786e6d6b6a696867666564636261605f5e5d5c5a595857565554535251504f4e4d4b4a494847464544434241403f3e3d3b3a3937363534333231302f2e2d2c2b2a292827262524232221201f1e1c1b1a19181716151311100f0e0d0c0b090807060403020100, 0x6ffff7ffefffeeffffffdfebfbdf, 0x7ffff7ffdfffcefffffffde6ffdf, (.X [0x3867387f5d685d7f5766577f0666067f0266027f2367237f0366037f3567357f2f692f7f0868087f0968097f2869287f3e693e7f3467347f2969297f2e692e7f6368637f3967397f5a665a7f0766077f0b680b7f0c680c7f2667267f] 76 85 2097152 (.X [0x1312110b0a0908070603024d3f7f69675b595855cec9424140bf3f3e3dbb3b393834322f2e2d2c2b2a2827262524232221201e1d1c1b1a19181715141312564d7f,0x5b5958554c4b4d3b7fa7abaaacbdaee9bebb504d7fa5abaca7a8aaae82afe9423f7f696759554c4b322f2e2d2c2b2a2827262524232221201e1d1c1b1a19181715144d3f7f,0x8f422b7fa6502c7fa8502e7fb9503d7f91422e7f923e2f7f4069677fb74b3f7f404d4c7fa59b502b7fa49a502a7fa69c422c7f3e3d2f067fbab6503e7f4b4c3f127f022f3f3e7f022f3f3d7fa49a8e422a7f5b59585556497fc4c3c069693f7f] 29 104 536871024 (.X [0x1069407f42403f691c7f42403f69117f403f9c9190691e7f] 18 88 16384 (.S [0x5458547f69664c4b48473ed5e9695a594948473b5558557f695655544d4c4b4948473b3a35d86756544b4735585a59587fe9e7dad858d7d5d4504fcccbc8c742b59259137f,0x5958487f6967384b544b7fc758557f69674b3947397fb54b477f69673b39383512c7124754477fe95a59584c7fbe694c7f69583e554c7f6967584c4b47483a7f69673a39c85857564855487f69674b4738d46958547f,0x35e7e6cbc7b56767387f6735b867664b47353839387f664bb9674838393a397f674b473b3938693a7f67665a56514e4d4947423f3b3a393813e969693e7f69693a7f5a59584b7f6767397fc85a587f,0x5a59585756554f4e4d4c4a483b3a12cbe6dad9d8cfcac8bbbab8924b4b477fe6dad9d8cf4fcb9247357fcbc738357f4f4b4738b5665a59584f4b473567665a5958e767357f,0x693f51137f584c4b3a7fc8ba4b397fb94b387f9351507fd19313504f7f51504213cf4f4f4b7f665ad9595856554e4d4c49693b7fe6dad8cecac8924d4c7fe9e6dad9d8d7cecdcabb4c4b7f4c4b6966cb4b127f,0xd959d858d656d555cebf9249493b7fc8574c7f4e4a494d127f923f137f664e124d3b7fbb4e4c7fd8cc3b3a7f57c85a4c7f1312593f7fceccc9c8bb5a4d7f5a57c8594c7f5accbf12594d7fcd59587f5913693f7f693f42137f424f137f,0x56554e4866577fd7c8664a7f5ad7cac8664e7fce664d7f56584b7fd6cd664e7fe6ca4e497fe64d3b7fbb4d3f7f3f493b7fe6d74a127fe666ce4abf49127fe6665ad858c81256497fc958557f665a595856554e3f12c9e6da493b7f,0x485a597fc85a4e7f4e57487f485a4e7f5a5949487f5a59574955487fc8554b7f4b4956557f55c84857567f]) (.X [0x9456137f5f56b09459137f] 71 104 536870912 (.S [0x180c0b2969297f39383b3a7f4748467f3a3938483b7f493b2924211a180be9e868db5bd9d6c9494746bb3b3938a929a8a7a525a424a222a1219b1b9a1a98188c0c8b0b6969487f,0x5b595649693b7faeadacabaaa7a5a467267f68e767232221180c0b2628267f68672c26242322211c1b180c0b29287f672e2c2827262523221c1b0ca96827252422211b1a69297f,0xdd5b5b597fe8dddb59567f9c1c9b1b9a1a67387f671c1b1ab83839387f393a387f1c23227f1ca31c2326237fb867467f6738c64647467fe8dd5ddbd956497f5d5b5956c9e8dddb5bd959d65649493b7f685d693b7f,0x2c2a1b2225227f68222119180c0b27257f68672c26252422211c1b19180c0ba72729277f0c680c7f672927262524222119180c0be868685d7f68dd5d5d5b7f68685c7fe85c5b7f685d5cdbe85b597f,0x2c2a29262524222118680b7fe7aeadacaaa9a6a5a4a2a12198188b0b680c7f672e2c29268c682d2a24180c2125190c7f682d2a2524210c22197f681c1b19180c0ba22e2d25227f,0x282726251c1ba4e9aeada9a828a727982424217f69672e2d2a2928272625241aa1aeadaa9a2121187f2e2d2c26251c1b22187fe7aeadacaaa9a6a5a4a2a1180b7f672e2d680b7f,0xe7aca6a125247f6726211a7fe72c2c2b7fa52e277fa59b29277fe79a2e2e2d7f672ead2d2d2a7f9a2d247faeac69287fe9e728277fe7ac2b2a7f672d2c2baa2a2a217fe9e7ae2e2daca9a8a627247f2724672e2d2ca4241c7f,0x1a1b1a7f2e1b1c1a7fa5a42e267fa7a5a49b9a982e297f2e69297f18aee969e7a929a69c9a982e2e2c7f692e2927aca9a7a59a982c2c267f2e2c2827241b1a18671c7f9c1c9b1b67267f2e2ca6e72626257f,0x982e247f2e2425187f9825217f982e1b7f9b2e287f2e1b67287faea867277fe7271c7f9c27247f98251b7f2ea42418281c1b7fa52e2c7fa52c277fa72c297f2e1a189a1a187f]) (.X [0x4869407f] 6 18 4 (.X [0x4f5a067f171213037f8d8c8b8a886666077f97928a865a077f6866656261605ddc5cdb5bda5ad9595857565554d151d050cf4f4e4d4c4b484746423e3c3a37361712888313077f,0xa544b7f8a54077fd9d817077f0a5a517fd1d017037fdddb17087f8817137fdddcdbd9d18812077f5d5c5b595851505a067f] 6 89 65536 (.S [0x5b595649693b7f685b56493b2f29272422211b1a1817e969693e7f69693a7fba69487f693ac84855487fbe694c7f693e554c7f694c483ed569485558557f695548d85859587f69585a597fe9d959d8585a077f,0x252422211b15a72729277f672e2c28272623221ba9272422211b1a18172969297f68685c7fe85c5b7f685cdbe85b5b597fe8db59567fe8dbd956497f5b5956c9e8db5bd959d65649493b7f3b69687f,0x8968157f1c1b25217f6809951522157f680c22197f68191817150ca268152225227f6822211527257f671c1b1a17a31c2326237faca567267f6723222118172628267f67262322211829287f682c26a727267f,0xa5a126247f9b29277fa79a29247f2c272625a4a9a7272424217f6726232221177f6723211a7f672e2c292726241c1b1aa1aeac229a972121187f98210b7f2118680b7f8b0b680c7f21180c0be86868097f8c68197f,0x972e2c7f2f2e292717aca9a7a4a198972c2c267f989726227f2c211a171c1b7f1a1b672c7f211b1a17671c7f1c23177f2c21261c7f9c1c9b1b9a67237faca3a19c1c9b1b67267f2e2ca6e767a22626257fa726247f,0x1b2c217fa12c247f2e27a42c217fac21177f2e2c971b17211a177f982e1a7f2118179a2e171a1b1a7f98972e297f292f2e7f2f69297f69af2f2f2e7fa4a19b97172c277fa72c297fa7a19b9a98972e297fafa929a6a19a982e2c7f,0x262e187fa626982e177f972e277f97271b7f98972e217f2e9b9727217f212c277f]) (.X [0x8135a577fd7e014077f576007037f6057b0949388835a077f] 5 6 256 (.X [0x100e06037f696651504f4e4c4b484746403f3e3d3c3a2e2b2803020186696766e56560d54847463c3a37281e1c1b1a17131190100f8e0e0d0c0b0a03010607067f,0x9717931392120366037f696751504f4e4c4b4a484746403f3e3d3c3a2e2b28030201e6e8e7e0dad151d050cf4fc697939291908f8e8d8c8b8a876666067f661106037f,0xb0a0166077fe7d1d0cfcccbc8c7ba371e9c1c1b9a1a97868113037f371e1c1b1a171311100e0d0a07068369674e4c4b4a4847403f3e3c3a372e2b281e1c1b1a66037f,0xad908d8c87860b0b0a7f67654b47462b100e0d0c0b8ae9e7e5d1cbc7aeadaba8908e860a0a077fe8686765e060da51504f4e4c4b4847463e37281e1a17100e0d66077f,0x97030166027f664e4d4c4b46403c3a37826967403f3e3d3c3a372e2b281e1c1b1a17070206027fd5cccbc8c7bebaae17168113067fe8979251077f65100e0d0b077fe7e6e5ae0b0a7f,0x281e1c1b1a171211100f0e0d0c0b66517f864e027f484781070102017fe9e7c0bfbebcbaaeaba803027fe969e76746c0bebdbc3cba3ab737aeaba8289e1e9c1c9b1b9a1a66027f,0x8c5a517f696564554c4b48473e3d3a36281e1b1a11cf696765645a4b47463d1b1a4f504f7f6967655a4f4c4b4847463d1b1a51507f696867605a504f4c4b4847463d3a66517f,0x67656460474639371c1b1a17100f0e0acb514b4f4b7f656463624b471c1b0e0d0c0be0e5e4cbc79c9b8e60605a7fe8e5e4e0cccbcac8c7bcb7379c9b908f8e8d5a517f,0x860d0a7fc7504c7f654f4b48471e11e46464607f6967403e3a362e281e1b1ac86765645a5150403e362e1e1b1a1107484c487fe9696765645150484746361e1b1a114f4c7f69cb694b7f,0x101b037fb7665a7f931c1a7fe7e6cfcbc8c7b99e9c9190831b1a7f674f4b4847391e1c1b11109ae693831a1a177f674b471a97e9e7cbc7b7379e1e9a1a1717077f928717067f3e48477f4e4d4b467f,0xb967477f69673e39371c1b17c7676564605a51371c1b17100f0e0a07474b477f67671c7fe767e0dacbc7b9b71c1b7fe9554f7f4b472e2d2b100f8ee6830e0e0a7f0c63607f0ce36363627fe362607f,0x519e0366377fe637177f8667167f3867387f46383416130d0c0b0703e76767397f670d0a037fe5c7660a7f9c4b397f694b1c47397fa84f3a7f65471b0e0b60517fdacac7bcb7100f7fc7900f0e7f69693a7f69674f281303483a7f,0x9b91514f7f691e40037f9e66177f3467347fbdba514f7f904a477f9b4f487f8a878683670d7fe767e0da0d0c7fe78d0c0b7f674b4717137f662b1e1b110a07e5e9cfc8c79e916565647f4c4b874e067f9e4f367f1eb64f3648367f,0xe64b077f874b067f130767477f938767067f8747467f464b0a077f1c605a7f8667037fbeaba8cce907067f905a0d7f872e067f87670a7f0d605a7f6566517f1b66037f9e9b51377f47605a7f1c100d685a7fda68077fe5a89e514f7f] 1 77 65536 (.S [0x46b4463467347fb467387fb867467f673834c6464b467f4b4c467f4b464d4c7f4c4b464e4d7fcd4dcc4ccb4bc64e027f]) (.X [0xab66407fe9e6d1bab7a89e9b91908e40037fd1c03c037f403c4e037f834e077f1c1003b7374a377f5a514e281b100e034a3c7f3c37281bca5a371b0e034a4e4a7f4ac03c371b0e0703664e7fe6834e027f,0x9269407fa89b8e513c7f5a103c377f371b100e403c7fe9c8bdbaa89e9151407fe9c8bebaae66407f] 5 42 28 (.S [0x3793100147077fc8130766477fc7665a7f130750487fc850477f665a50130751477f5a5013074f477fc74f1b7f1b514f7fc866117f9166517f9b4f1e7f4f9b511e7f471e1165517fe5511b7f693e2e2b037f514fc8c791661b7f9b662b7fe6832b067f,0x3e693f7fe93f037f833f3e7f87693e7f3e66037fbe664b7fbe694f7fe9be4f3d7f694f513d7fe9bd514b7fe6d14b137f934b477f693f3e2e037f832e137f13482e7f9348077f934b1c7f1c5a137f4866137f9c5a107fda10077fc813017f8113077f9c905a377fda37077f694c483e47077f,0x7d55587554c7fd587074c3e7f554c07693e7fd555cc4cbe693f7f]) (.X [0x8a872b067f] 80 104 24576 (.X [0xab0a077f8e8b2e067f0e0b06662e7f8a2e287f2e8a28077f070a652b7f8a8765517fae661e7f0a0751287f66a8511e7fe5a89e51487f485a517f48665a7fe6da48077fe61e177f17691e7f48978e8b8a69077f9769127f6548281e97928e8b8a8769517f,0x8e8b8a2e077f] 45 104 65536 (.S [0x8a2d0e7f2d0e2b0a7f0e0aab0e2b2d2b7fad0e0b7f2d0e8b0b180b7f18210b7f180ba1212a217f21aa2a2d2a7f2b2a0e0bad2a0e0b0a2d2e2d7f2d2a0e0b0a692e7f]) (.S [0x67b8673839387f67383a397f673938693a7f673a3938e969692e7f])) (.S [0x93554c7fd593134c3e7f554c693e7fd555cc4cbe3e693f7fe93f037f69934c037f833f3e7f933e3a7f693a1303663e7fe9be13664c7f4c51137fe6d1834c077f874c487f3a66137fba0766487fc8665a7f6613513a7f665aba0751487fe6488369517f,0x4cd55555137f])))) (.X [0xa8a7a6a5a29b999392908c89830808077fe868e262e161dd5ddc5cdb5b5a5958cbabaaa6a5a4a2a19c9b9a999896959492908f8e8c0c8b0b0a890988088207067f,0x1814037f5c5b08037f0a0b07027f6261100f0b037fe2e1dcdb8b13087fdddcdbd9e812077f1615145d0b6807037fe8ddd8d5908f8c14097fe9d8d5aea694908409087fe8ddd8d5cccbbebaaeadab08077f,0x831c167f831b157f8468097f925a067f9368077f831a147f] 35 36 4096 (.S [0xa12194190c7f22211914680c7f22190ce8a2998c6868087f6868097f8968147f2288e80814087f68680b7f8b68187f680b21187f8868147f680c090894221421147f681918140c0ba168142124217f682114a42425247f,0x9422217f222119147fa2190c7f]) (.X [0xd1d0cdcccbbfbebdbab9b5a2a12626257fe9e7dbd9d8d6d5d4d0cdcccbc2bfbebdba3ab939b8b636b535aeacaaa9a82827a626a3a19e1e1d9c1c1b90100f25247f,0xa33f267f233a367f26693f7f6767267fa2a356547fb69d2a257f293926227f909c2b257f544b3a353d3926237f554d4c543d2e692c281c25227f3a3628271e1d1b100f1c25217fe9e7dddcdbdad9d7d6d5d426257f,0xa357547fa34c4b7fa23f3d7f] 45 104 65536 (.S [0x120b080706032d2e2d7f2d69367fe8686766645d5c5a57514e40ad2dab2b2aa8a727a6262524a222219e1e1c1b191814131290108f0f0e8c0c0b090807860603692e7f,0x5a59585756554d4c403f302e221d1814130c0b0807062b2d2b7f68645d5c5b2b2a2524222118140c0b08ad6866645c5b5a5957564e4d403f2a24211814132e2d7f,0x595755514c2e270f0c0b090822197f685d5c5b5a59585756551d1b191814130f0c0b09080706a22d222b227f692524221d1c1b1a18100f0e0c0bab69685d5c5b2d2b7f,0x2724100f0e080703251b7fdd891b0c7f685d3a361d1b190c7f2e27220c7f1d1b190b7f685d5c5b5a595857565554302d1d1c1b1a181413100f0e0c0b0807062b257f68665d5c5b5a22197f,0x69553e36301d2a2d2a7f69554c2e2d227fcb901a0f7fdd9c90241b7f554c2e2d257f68665d5c5b5a59575655544c4b3e3a362e27241d1a1b0f7f68665c5b5a5957565554514c4b2e251b7f,0x1c1b1817141312100f0b080706a14b212a217f68645c5b5a5957565536301d1a1814120e0b080706242a6968645c5b5a59363024211d1a18140e0b0807aa2a247f,0x7031a241a7f8e68680b7fe8e1e2170b7f686261605b5a595756382017180b7f686261605c5b5a595756554c4b20100b08070321686261605d5c5b5a59575655361e1da121187f,0x575655504e4d4c403f3e2e2d2b2a1413120908070603e868680c7fa79d5d0c7f9827227fe8b68f8c691e7f984b2a7f90680f7f9c27257f8e1d1b7f944b2a7fa43e2d7f2869287f5c5a1a0e7f5c5b5a5956554c0e241a7f,0xc0bfbebaaeadabaaa8a7a6a5a424a2a1219b998786831414087f69403f3e3a2e2d2b2a282726252422211b1918971714931392126869665d5c5b5a5958e868087f,0xd6cecdc0bfbeba3ab636adaaa828a727a626a525a41e9d1d9c1c9b93928f8887868321147f603a36282726252422211e1d1c1b1a1918100f94e9cecdcccb14087f,0x22a4e8e6dddcdbdad9d7d6cecdc0bfbebab8b6b0ada7a3a2a09d98928b8786832424217f24878621087f696657564e4d403f3e302d12062a217fe9e8e6dddcdbdad9d721147f,0x693ea22d217f931b127fe8dddcdbdad9be1b88878324127fe4dcdba12d247fe8dcdb302da294882b247f66e45a5957564e4d403f302ba2a11207060324685d3e38302d2b23a42d247f,0x3a362726251e1d1c1b109adbd9d6d5cccbbebab6a79e9d9787831a1a187fdcdbdad9d7d6d5cccb17878318087fdcdbd7d6d5cccbbebab6a7a59e9d9c9b9a908818147f,0x51504213070330257fa530247f98931e1b7f1d181b107fdcdbdad9d7d6d5d1cccbbebab6989387831c1b7f2798251a7fdbd9d6d5cccbbebab6a69e9c989790871b1a7f1b1a554c4b3e9a1a037f,0x88878622147f6968665c5b5756554d4c403f2e1408062b227fdcdbdad925878324087f2417075d685d7fa8a79893361e7fccb6a71e1d7f5b59564c3e361e11109d988e1d1d1a7f5a595830257f,0xd7d6d5cdccc0bfb8aea7a09d938c88878625227fe8dddcdbd7d5ccbeaea79d9b8f898819147f69e8e6dddcdbdad9d8d7d6d5a828a727a626a5259d1d1b19930f22147f,0xcdc2c0bfb8aea6a09c938f8e8c8b8786832727257f685c5b251d7fe8dddcdb8919087f938c26227fe8e6dddcdbdad9d7d555d1cc4cbe3eaea789881b197fe8e6dddcdbdad9d825227f,0x1e1107a8e969dddcdbdad9d8d7d6d5d1d0cdccc2c0bfbebab8a0932828277f695b59585655504d4c423f3e3a3828261ca7e8e6dddcdbdad9d8d7d6d5d1d027257f,0x58554c3ee9e8e666dddc5cdb5bda5ad959d8d757d656d5d151d050cd4dccc242c040bf3fbea2a1a09493870783036928685d5c5b5a595857565536a869287f,0x4c2711281e7f8f8e8c8b2e277f665c5b5a595756074d3e7f9c902e267f2e1327267fd7d1ccc0a4a1a09787863f3e7f68665e5d5c5b5a5958575655514d4c403f100f0706695e5de9693e7f,0x5c5b5a59575651504d3f138c07060369267f3a28a6696867665d5c5b5a5957565551504d4c3f3e1c1b13100f0e0c0b09070603262e267f66574da69c9b908f8e2e257f,0x36a6a39c1c90100f680c7f8f8c68197fdb17087f9b68097f891b197fb6271e7fe8dddcdb1d197f68665c5b5a59575655514c4b3e3a100f0e0c0b0603261c7fe8dddcdbdad9d1878325087f933a287f2669667f,0xd6d5b69d9c9b93908f874c3e7f4c3e261b7f1b685d7f8f5d0c7fdcdb13087f8e271a7f665c5b5a5956554c4b3e3a031c107fb8a33f287f5c5b190f7f2367237fa367267fa4a186403f7fcc1d117f4c1d1e117fe95dba3ab6680c7f,0x130b0703e161615e7fe6e0975f5e7f6661605f17de5e5e557fe9ccad59557f68665e5d5c5b5a595850130703d5decbbab6a7a6a59c9b908f55554c7fe8e6dedddcdbdad9d8d74c3e7f,0x1817130f0b070603dbd55b5b587f66605c5b5a591706d8e8dddcdbad5858557f5856554b7fe69760605f7fcb584c7fe8a1600b7f0b62607fe8e6a19897938b8762617f6261686662211817e161037f,0x6660dd5ad8585756d5554e4dcc4c3a362d2726252423221d1c1b149313100f890908870786068303685c7fdcd9d60f685b7fd9625b7f625b68625d5c5a2d242221db5b567f,0x69db5b59585655504c3a3626241406035d685d7fdbdad9d7d636251d1c1b171018077fa4980f5c077fdad921201d1c1b1893830b077f625d5ba4100f0e0b68077fa6260768097fdc69687f,0xf0b0703575a577f5bd95d587fe6a48f865d5c7f69e66664575655534e4d4c4b3a362d2726252423221d1c1b14100f0e0886065a5c5a7f665c5b5a5956502417070603dd5d037f,0x6035a247fcd5a577f5157567f13685b7f938362077f9b5a087fe2e0d9d8a4665a7f5a42402421574e7f6966514e4d4c42403f3a3827232003d76260513a3836272625242321201c1b1814135a577f,0x1d1c1b18100f0b0706035b597f988b865b5a7f695a595655d0504c3a362d272524221d1b170f06035d5b7fe957407fe45b59bab8b6a7a6a5a3a2a19d9c9b98908f8e8b075a247f,0x65a0e7f1307035b557f5c975b187f554c56507f696651504c4b3a382d272303d662503a383627242322211d1c181713100f0b07035659567f6956554c4b3a362d2726252422215b597f,0x201d1b179321037f514e4d400353217f535a217f271d1c0f0e067f554c57077f532421064e407f185c577f8726097f17065b587fdad9d1208321077f970366607fdad93a362726251d1c1b10830f077f100f0e077f0e5a077f,0x5a50cbbab6a6a59c9b13900f060359557fe6e0dad5cbad2d978659587f26251c1b1024037f423f51207f9469267f6659501407065d267fa65d5a7fbab8b6a6a5a3a09c9b51217f3a3627262521037f,0x975a187f5a642d7f64623a38362726252322211d1c1b1817100f0bdae9e6d6cccbbab6ada6a5219c9b189790865a5a597fd655547f5655d454540f7f665a5756549c070603550f7fd566597f,0xa59d9c9b9793908f8303665a7f24403f7f5c62607fa440217fe9e6d7d6cecdc08721067f665756ad27211d1c170f5a067f57561d1c105a0b7f60211762597fe6dcd9d7d6625a7fe2595756b8a3a25a187f,0x9b1b9790108f07037f62605756361d1c1b1713100f0b078362574d4c423a362726251d1c1b13100366037fd1d0c224218303664e7fd7d6d151d050cecdc2bab6a7a6665a7f,0xa09c9b98948f8b8757217fbab8b6a6a5a3a1a09c9b57517f180b97d9d6d0bf9d9b1717077fa44e217f57563a3626251c1b5a517fe2e0d0c2bab636a72726a525a4a1a09d1d1c07037f,0x232221a0e9bfa5a42020077f624d4c3a36261c1b0b57137f62930b57037fe960147fe99460577f94605c7f5c14e0e9946060077f6962603f3a362725201b938357077fe2e056bab8b6a7a5a357217f,0x50cccb3a38362d2322211c1817065a567fdab8a3a29d9c9790560b7f8b56137f1362567fe2d6cdccbab6a6a19c9b8b13037fd662077f56100f077f8356517fd65666517f244e4d7f563823570b7f1857567f38a038207f,0x27261d1c0f067fa6a54d247f4d3f56247fa6a5a4934d217f69594dbaa7a456217fd624067f502726241d1c0f66067fa59b59187f66503f17067fb69d9c9056187fd969607fe09b9859177f6659503f9d0656177fe9665a567f,0xbab8a8a39d9c93874c367fe94c5a367f6928231d1cb6501307363a367f5a504c3a3823130756367f1d564c7f504c1307553a7f501355267f50baa69c0755277f5550bab69d56277fd6d5d09d27067fd70f067f,0xa34c287f28504c7fa850277fa850267f06261c7f263f067f503f134d267fa64d257f904c1d7f25574d7fa5570f7fa069427fa042257fb8a3a03f247f2559427f69a559217fd9c225077fa5591b7f261c1b137fd993101b077f251b27077f4c13551c7fb8a8a3904c3a7fd04c367f,0x233f237fa33f387f3f234c237fa34c387f385a4c7f5a4c3f56387fb856227fa2562d7fb8a33f207f20693f7fb85a227f5a562d69227fa2a069217fdad64c4b7f5a564ccb4b4b107f104c4b7fcc10077f4c4b0756107f564c1c107fd61c067f1c5a067fdacc1c137f13261c7f,0x2122207f212023222120a323227f]) (.X [0x2e2c2969297f2869287f68493b29282725222119180c0be9ac69692e7f] 3 7 2097152 (.X [0xd2d368047f6929282766087fe6046866535284a424a1210408047f] 7 103 262144 (.S [0x1ce7679c67237f671ca3671c2326237f672328267f672623a8e72828277f6728a72727247fa724217f2724a12121147fe7671c1b7f9b1c1a7f1c1b9a1a1a187f9a18147f211a1894a11414087f211468087f]) (.X [0xc680c7f0b680b7fe9a9a8a7a525a222a1999897948c8b68087f] 32 35 33554432 (.S [0xa2a12188190c7fe62002660a067f222119181408680c7fa2229919978c0c680b7f660706028a6606020a0b0a7f66170a06028b68170b180b7f680c0b0821187f681918140c0ba114082124217f,0xa221207f2221a02020127f2188180c7fa2998c18177f2219180c971717127f0c68177f201792a01212067f201266067fa0660a7f1206e6926666027f6682120206027f0266027f8266077f0c18177f220c19147f14880821197f66020a077f,0x14210c7f1422217f9422187f9822087f9422187f988822197f948822217f]) (.S [0x3b69497fe8d353c949c242bf3fbb3ba9a1988b69287f6867533d39262523222119180d0c0ba8e9e7d3c9c2bfbdbbb92828277f696749423f3d3b392c292826a72727247fa724217f,0x22261c7fbdb9b535a5a39c1c9b1b99988d8c8b67267f3d2ca667232219180d0c0b2628267f6842bebd693f7fe9c2c1bfbe68537fe86853527f6853d25252507fd2504d7fd2d04d497f52504dc949493b7f,0xe842417f42c141413d7f69413f3e28bdc1a5a23da83d397fa769297f3da239237fc1bd39357f413d3923b5190d0c3567357f3d39b59c9b8d67237f67351c1b190da33d39352326237fb59b23231c7f1c26237f,0xc0b29277f292e2c7f2e2c272522190ca96825222119180c0b2969297fe869427fe8423f7fa92e2c7f2e2927aca7a52ca22c267f29a5a269277f8d35237f359939237f233d397fa6a5a3a23d287f3d69287fe83f3e7f69bf3e3d7f,0x223d397f990d0c7f3d391c1b26227f222c267f67351c0d8c683525211b180c190c7f6825210d0c22197f681c1b19180d0c0ba23d2c1b2225227f682c222119180c0b27257f682c252221191829277f,0x9c1b187f671c1b25187f9825217f1c1b22187f25a12121187fe7a5a2a19c9b180b7f25222118680b7f671c1b0c0b7fa5a12198188b0ba2680c7f8b1b0c7f8b1c0d7f0d351c7f8b670c7f671c1b350c7f8d8c35197f1939357f9939227f9825227f,0x9b671c7fe71b187f]))) (.S [0x2325237f2527237f252329277f272523a927252969297fa969287f672623a8e9e72828277f67261c1b9a1a1a187f9a18147f6967292823a72727247fa724217f2724a12121147f211a1894a11414087f211488a10808047f,0x1b1c1a7f1b1a671c7f9c67237f671ca31c2326237f23671c7fa39c1c9b1b9a1a67267f672328267f])))))) (.X [0x1918170e0c0b0a0193e9e7d1d0cecdcccbc8c7c343c242c141c0bfbebdbbbab9b232b131b030aeadacabaaa8a7a6a5a4a3a2a1a015148a868583811313077f,0xb9b1b0aeadacabaaa8a7a6a5a49e9d9c9b9a969594928e8988868583811717137f372120171368675f48473b3a39372827262524232221201e1d1c1b1a9313077f,0x928c898518177f22211a0b18176867624b473d39342c2b2a2625242322211c1b1a19181615140e0c0b09080597e9e7dad5d1d0cccbc8c7c3c2c1c0bfbebd17137f,0x9080502a0dcdad99695949289882020137fe9e7d5cdccc9c2c1bfbeb4b2aea6a39e96949319187fe8e7ded5ccc8c7c1beb9b4aeacaba6a5a3a2a09e9b99969518177f,0xa6a5a3a29b999695928c89852120696867645c55544c4b484746403f3e3d3b3938342e2d2c2b2a2928272625242322211d1b1a19161514120e0c0ba021207f,0xd9d5d4d0cdcccbcac3c2c1c0bfbebdb7b42323227fe9e7d9d5d4d0cdcccbc9c2c1bfbebdb4a32222217fe8e7ded5d4cccbc8c7c6c1bebdb9b4b1aeadacaba8a721207f,0x686755544c4b4847413e3d3a3934312e2d2c2b28272625231e1d1c1b1916150f0c09059ae08a1a1a177f221a191813077f600c0a0b17127f434241323114130a7fe9e7da23227f,0x8a1b177f2a25200a7fda1c1a137fdad98724137f24dad921137fdad90c18137f47391d1a147f9f9e9a67671c7fe767d5ccc1beb7aba51c1b7fe9e7d5d4cdcccbc4c1bfbebdaeaca8a6a4a39e9c94931b1a7f,0xb9abaa26257fe9e7d9d5d4d0cdcccbc7c2c1bfbebdb9aeacaaa8a6a325247f686755544c4b4847413e3d393431302e2d2c2b2827262523221916150c0905a42424207f,0x89098707860603233467237f68665a59504643424138343123211918161514130c0a09070503e76767267faa39257f8aa82b257fe9e7dad9d5d0cdcccac7c3c2c1c0bfbe26257f,0x25241b06a3e969e866da5ad959d555d454504d4c4b434241403f3e3db737b4312e2d2c2b2a9f1f9e1e9c1c9b1b9a1a99199818179616951594148c8a67237f,0x3f3e372e271f1e0a0706671c7fe9e6dad9d5d0cdcccac3c2c1c0bfbeb1aeada9a8a7938a878626237f26236955544d4c4b4a403f3e3d2e2d2c2b2a29282726a323037f,0x861e1c7fe9a9a09c97938e8a872828267f694d4c4942413f3e2695949367197f504d4746423d39382a242305b45a59504d47461a090605342a243467347f69554c424140671c7f,0xa070603aca02c2c237fa4a03b297f93979a691e7f693ba9a4a02929287f1e671c1b13077f4c47412667187f31162e2c23217f379fe9b7911f1f1e7fdad9d0cdbd8638347fe9c0bfb79f97938a871e1c7f,0x9523197f43422f2c7fadab692e7f423f2e117f423f2f43423fafc32f2f2e7f2c2e2628200a7fe969e6c3c2bfafaaa097938e8b8a2e2c7f2e2c6966554c4342413f3e312f2e2d282713ac2c077f,0x814a497fe8e6dacaa4a19a98948b8a88878149487fe6dacac9948b8a8887814848477fe6dad9cac9c88a87868147467f665a594c4b4a494847070601c64646347f91691f7f3867387f9969237f,0x8a8988878382c74d4c7fe9e6dad9d4d0cecdcac7a09794938b8a888783824c4b7f69665a59504e4d4c4a2e130a070302cba04b4b467fe8a4a2a19a9998948b8a88874a497f,0xba39387f47393d384d473d3a3906b83838347fca66664e7f03024e497f50034c477fe8e6c9b2aba4a19b9a99989594938b8a89888783824e4d7fe8e6dacecaaba4a19a989594938b4d4c7f,0x82c03f3e7fe9c0bfa097938a8786823e3e3d7f69504d41403f3e2e130a070602bda03d3d387fbc9a938a8782813b3a7fe969434241bc3cbb3b938a8782813a397fdad9d0cd8639387f,0xae544c7fa769287f9624237fc7413d7f3b6913077f01243c377f989739347fa4813c3b7f3f403b200a7fe8e6b2aead2dac2aa4a1a09d9b9a9998979594938b8a8988878382403f7fa4a1a09a97938a87863f3e7f,0x8725137f9325227fac47397f8537017f0340377f8a691e7f8a1e177f8643137fac39267f9b99691e7fe88f8a69117f4342403f69267fe8554c403ea19569237f6867585541392625231c1b19150fe96969297fa14c467f834a497fb2371f7f,0xae2c40ac402c7fda26137f87261c7f87281e7f9323177f] 9 95 65536 (.S [0x4b3d2c2523d4545e547fae544c7f6967543e2e2c2b282726252423201c1b1a1917554c7f694c3e2e2c2b28272625242320d52017555e557f5554de545e5f5e7f5e605f7fdf5fde5e600a7f,0xab69267fc1a828a727a626a525a424a0209c1c9b1b9a1a199717693e7f4119be69672e2c2b282726252423201c1b1a19173e4c3e7f672e2c25231b4b3d7f673d2e2c25231b544b7f,0x13a11a15132124217fe767412e2ca3232120151327247f672c2b26252423211c1b1a1915a7412e26242321201a1713272c28277f412c2b27a5252421201b1a171369287fac69267f,0x231915271b7fe7679c1c9b99199515271a7fa71a177f271a21177fc1bebdaeac2b25237f2e2b28237fc124207f413e2eaba328257f6967412823191527257f9721137fe799979527217f1c69417f671a191715a121157f,0x3e2e2b7f3eaba69c2e257fa5a49b2e237fbeae2b237f9567237fbe3eae2eab9b9523197f1926237f23693e7f67252319157f413ea369257f3e2e2b26151b197f41be3e3d671b7f41a5691b7f69413e2e281b7f6967412826271b7f,0x1bab412b3e2b7f9b413d7fc13d2c7fc141bd2c257faba7a4412e7fc12e257f413d3e257fa4412c7f41aba53e1b7fa5a42c277fac413e7fac3e1c7f3e272e1c7f3e3d9c2e1b7f413e2cab2ba5a49b2e277f3e671b7fbe67257fa567157fa72e267fab412e7f,0x1c41277f9c411b7fa79c9b412b7fa7413e7fc12b241cab2b247f]) (.X [0xa198978c8b600a7f] 44 104 114688 (.X [0x67e6daca26231e69407f67c0262386692d7f] 87 89 536870912 (.S [0x3e694c7fccbe693a7fba69487f693ac84855487f693e3a554c7f694c483e3ad569483a5558557f6955483ad8585a587f]) (.X [0x875e5a7fde07035a587f] 37 104 268435456 (.X [0xac43407f2c69407f3969067f665a59504d4c4a4140b92dacaba5a49b9a8f0669267f] 34 42 6509559808 (.X [0xb42a237faa672b7fe72a2b237f] 45 63 393216 (.S [0x302ea3232117132b2d2b7f672c2b2a26252423211b1aad3f2c2a262423211a17132d2e2d7fa4a140267f3f691e7fbf2d2b2a2524211b1a1713692e7f69673fada62623a19e1e402e7f,0x2124217f403f2e2c21132d247f6967412e2caaa423a1219b9a971793132d257fa59b2d267f41a19e3f2e7f302117aa302a2d2a7f9b2d257f672d2a1b1a17132b257f6925211b1a17ab69e767412d2b7f,0x1b67417f6967412c261e2e1b7fb0ab2a177f2c2b2a2d177f9b2e1a7f2e9b2d1a7faead1a177f403f2e2d2c2b2a1a21177fc125237f69412e2b7f69e741ab9b9a972e257f9721137f692e2d1b7f1a1713a1403f2e2c1a1324217f,0x97411e7f1e40177f9e411b7f9b412d7fad9b97412c7fac412b7fab41307f41173f1e7fc1412c257fb02b2a7f252b69417f41aba5691b7fc141ab2c1b7f9b41267f]) (.X [0x6866402e7f] 32 35 33554432 (.X [0x5b5a591b1a191817151413120e0c0b0a09080706a1e868665c5b5a5951504e4c47453933312e2c2b2a2625a01b1a9616151413120e0908070605032124217f,0xc3c2c1c0928a090887868318137f68666261605f5e5c5b5a5951504e4c4a49472a2013120e0c0b0a09080706050321187f94959924217f242168676261605f5e5ca121187f,0x2423221b1a97920c0b87832521137f686762472c2b2a262524221b1a1915140c0b8318077f6864d9d0c3c239b2b1b0261b1a97930e878324207fe6dfdad9d1d0cecc18137f,0x8e8a878683826886680b7f68666261605f5e5b5a5951504e4c4a494342414039241a1320180b7fe6dedad9d1d0ceccc3c2c1c0b2ae928683820b077f68d92c2b2a2621137f,0xc0b219077fe8dc99948c898820187f472c2b2a2625221b1a19180a7fe6e0dad1d0c3c2b19387831a177f68392c2a25241b1a920e21177fe6e0dad9d1d0ceccc3c2c0b2aea49a680b7f,0x9387832c177f2c2a24177f0b0813127f151407037fb3a568217fd0c3c20c077f9a8e87620b7fb4968924197fe687831b177fe6dac38326207fe8e28c89170b7fe28c8b992a217f1b258b8817137f241a0313180c7fe6cec219077f,0xe01a187f222313037f4e4a660b7f9a875c087f4e4a4066087f671b1914037f6866625c5b5a594e4d4c4a4947424039241a14087f6866625c5b5a594e4c4a49470b090894671421147f878325177fc32c177f,0xb130b7f0c0918127f12210c7fdac20f0a7f5a8f600e7fdedfd9e1e00e0b7fe6e0dfdedad9c2c1870e0a7f472c2b2a26251b0f0e868382811a0a7f8a1a177f8a14077f879326247fd98724217f8721187f9368187f423219157f9a5a187f,0x4066097f89660b7f8747247f07625b7f071a0f7f891a147f5d685d7f0b0a0768227fe7a6a268217f64620b0768157f5a590e0b0a07060968097f675d4c2e2c2625221d1b19150f0c0905e86868087f0b180b7f1521157fa245217f,0xb95a267f83472c7f832c237f0e5e417f1a60517f8a2c267fb9432c7f47392c26067f8626077f862c137fe6c322137f2245437f262367037f8367217fdb1a0b7f851a0c7f8319077f0e62447fb768607f09664e7f] 6 9 8388608 (.X [0xcac947c3c2c0bfbbb12b2aa8262524a0930f0e868382811a077f696651504e4a4947434241403f3b32312e2c2b2a28262522201b1a93920f0e83030201070a077f,0xd1ce0368665c5b5a595851504e4c4a47434241403783685c5b5a5958474342414037322b2a26252422201b19181514130c0b09080307037f67e6dad1d0ce1a077f,0xb2b1b08324137f2b2a2625241b1a137f4e4a49a29998959489660b7fe6dad9c2c1aea88682810e077f1d1706e6e8dcdbd9d8a6a29b9a999895948b898866da66037fcad0c3c007037f,0x898832077f9998959b4e077fe8958c8b8943077fe8988c8b8950077fe899958c8b89888f42077fe84241988951077fd1d02b2a2513037f4e4d4c4a494066087fcecccac0ae8268667fd9cdc3c2bf24137f,0x8f5a0e7fe0120a7f2a0f07027f820f067f820b037faa31307faa30247f0666067fab66037fa65a037f0a13127fd024137f9995401a7fc2c305037f095c664e7fe6c01b077f2a0f1a067f25241a017fc3c2972a137f4a405a665a7f680b080e017fe49b8e201a7fe89532077f,0x8b41077f9542197f98491a7f0543377f8647037f26664a7f994a077f18514a7f5a0643397fb943267fc20a037f47392c067f262c07067f2c67077fe72c2b7fe7c3ac2b2a7f6867342c2b1916150c0905aa2a2a177f8643037fc326137f0966407f] 41 65 245760 (.S [0x441c11420e7fe88f8e420a7f8f8e42027f82421a7f8e11067f061e117f2e28861e077f2e281e69077f87690a7f8a693f7f8a82423f7f1e113f067f312c28261a7f42268a86823f1a7f9a3f137fe8442a7f9a938a863f2a7fe8443f9a8e8a422a7f,0xf61427f8f610c7f8c61447fa52c217f2c68217fa52e217f9b69447fac21682e7fa12e0e7fe82e2a7fa12c1a7f1a312c7f212a312e7faaa131247fa431287fe88e2e077f872e287f31a487281a7f9a280e7f8f610e7f1b0c68447f2e28110e7f2e281c0e7fe89b8c440e7f8e61427f,0x2e69287fae69257f692e28257fa5281b7fa828691b7fa52e2c7f25692c7fa5690f7f9b28267fe9a61b0f7f6926420f7f42680f7f]) (.X [0xbdb9b4a650247fe89695898832247f59504d4a43b93732a642247fa43f2a7f9b9995401a7fe7e4e2dcdb43403bb496421a7fe8e7e4e2dc3fb9b4b3aca6a49a9996958e8c8b898885422a7f,0xcec3c2c0b7b2a009037fe62b037fe62b25220915037fb959507f4e378943157f4e4340370332157f958932167f1642327f68160c0967427fa24a437f8537247fa659507fa6593f7fa63f247fab4e437fe8aba2958c8b8943247fb9a64d247f,0xf605a7f8f600c7fd005037fe6ca22037f090568517fce15037fd1d0ceccca221505828168037fc3c0b7b268427fe86050420c7fe8200c7fd0c3c2a00c037f68e60c19037fe88c20197f4e4a4037200342197fb459247f8125037fd1d009037f,0xe84a227f515042057f184e4a7f9b4e2b7f2b664e7f5a59515042097fa24a197f4e4a66197f4c68087f094e377f8168257f4e68187f15664e7f504e51097f994a227f22664a7f] 4 8 2097152 (.X [0x59c74d397fb94d3d7fc75a0f7f1a514a7f5968187fe859097f8959507f5a681a7f505a68187fe85a097f895a517f0f605a7f8f600c7f8c60507f4dc7503d7f5051681a7fe88951057f59bdb950347fe8b48c8950057f515042057f8542347f68348534a2220509057f,0x1850497fc7b95a597fc7b959347fc759507fc750397fb95a4d7f] 5 13 1024 (.S [0xd0ca0683820281011a0b7f39241a87170b7f83180b7f181a087fa6660e7fe6e81a0e7f665a504a492017070302018be868e639080b0e0b7fe8c7b9a6988b881a067fe8b9a61a18178b0b88080e067f,0x490350187f98501a7f9a503b7f5a4a401a7f0124037f4a470e8381241a7f1a0e032a247f241a0eaa832a2a027f2417080b017fc9810b027fc0bb2a200e0b031a027f504a030201681a7f68070b017f82680b7f060b077fe8e6da1a0b7f,0x8664a7fe64a077f88874a017f8108067f070617017f4a1781060102017f0203017f424139200e7fb98e200b7f18664a7f868117077f1787664a0718077f8e201a7f9a66037f8e20027f9a8b8220037fe666daca4a200b8718037f5a594a50187f,0xc1b9a6265a4d7fcdccc7b9a68e59087f8859497f88490b7fd9598b8849187f185a497f594d494739265a087f594d4c4947413926dac7b9a65a5a1a7fcdccc9a6981888085a4a7fda5a4a1a7f5a261a18664a7f,0x8e59417f41420e7fc28e41397f3959417fc141b959477fc7594c7fc74c267f26594c7f4c474139265a597fcc594d7f59ccc75a4d7f]) (.X [0xe609077fa6680f7f895a0e7f885a0b7f0768097f605a5f0b7f2c5f0e0b7f8e5f597f8b8f260e7f5a59878f680e7fe868aca68f0f8909870e067f] 10 11 4096 (.S [0x4243137fe8c333930b42267fe8c3c293260b7f898813127f1392891212077f4351137f515a437f5143605a7f9208077f0717127f171287aca6170807120b077f5a5143e01260600b7f43422c26130b7f604342171312070c0b7f,0x832137f321309087f32130868097f890988680b7f938b68427fc2b268337fe8332c7f2c42337fe868332c7fe8c2b32c0b7f332c260b7f]) (.S [0x59db5b5d5b7fd5ccbe69287f55a8e969d5ccbe2828277f69554c3e28a72727257fa725227f2725a22222157f5bdd5b5d685d7f2295a21515097f665a09087f22150868097fdd5ddb5b958988680c7fe8db880c0b7f,0x4c693e7f693e554c7f694c3ed55558557f55d85859587f595a587f5958665a7fda66087f665b66db5b597f]))) (.S [0xc2c0b7a121881515097f5c5bc343c242c040b737a09a9897959493880868097f4342403721201d1b1a19181715141389e868b737a19d1d9b1b9a1a991998180909057f,0x708077f66dcdb4e4240201d171307060368087f8821157f419de6e2c0a097938b881d1d1b7fe6cec1c0b79d8a87831b197fe4cec0b79d9b9a19157f64625b37211d1b1a1995dcdb15097f,0x42411b1a130b7f421d9b1b1a8b13087f1314087f68201317147fe6c040a0948a8817077f201721077f1b1a17087fe617077f9766087f8314087fe68a14077f881d097f8366067f0386030607067f402017876640219b140608077f,0xc3200b7f8320147fe4dc9b948b88201a7f8b1d177f5b0368187fe89b371a7f4e37208b431a7f645c0b68207f5c4e43c040379d9b9903681a7fa09a9868177fe8e21d8b17087fc09d9b9a66177f1468037fdc8820147f8a20177f8b43137f,0xce9b995c097f895c427f5b68187fdb1968427fe8e464e262dc5cdb5b998942157fc215087fe6ce1d158b1b087f645c0b0a0803201b7f9d1b68207fa068437fc368377fe8371b7f664e37401b7f9d1b68407f03180b7f5c03201b7f9b20087f,0x14661d7f9d660b7f0b411d7f9d62197f99625c7f1964627f6219e49964641b7f64995c1b7f9b5c4e7fdc4e1a7f4e948b661a7fe6ce1a037f0b42417f4ec242c1411a0b037f941a0a7f148a1a0a0b0a7f664e411d0a031b0b7f9462187f646242197f98625b7f,0x94681d7f941d087f1d62147fe2881d177f1d66177f]))) (.S [0x8868217f8821177f1768087f9768187fe81718087f88180a7f8a08077f0709087f98189717880868097f68070b097fe889870b0a7f68090e0a7f68180e0b09088a89880a0a077f])) (.S [0x252d247f2524ad25242d2e2d7fa5a42e267f2d262524692e7fa62e287fae2ea5a469287fe96928277f6928a72727247fe9aeada8a724217f]))) (.S [0x2869277fa828a727692e7fe92e2d7f692ead2d2d2b7f692e28a72727257fa72725227f252b227f2daba5a22b2b237f])) (.S [0x222b227f242220ab24a3232220132b2d2b7f242e2d7fa42e277fae27257fa72725237f27252e237f2b2a242322ad2a242320132d2e2d7f2d2a2725242013692e7fa5a4a32e267fae2eaaa7a5a4a0931369267f,0x202d2a7fa0202a137f132d2a7fa0932d227fa22d237f932a247fa22d207f2d2a2b207fa093132d247f2d2aa0132b247f13a22d2b227f]))) (.S [0x68221527257f682524222115a76824212728277f6827242169287f68685c7fe85c5b7f685cdb5b5b587f5bd8db5858557f5b58d55555487f55c8d548483a7f272d157f5548693a7fc848ba3aa828a727a415692d7f,0x9e868680b7f8b68187f680b21187f8968157f6809951522157f68680c7f8c68197f680c22197f6819150ca268152225227f68180ba1682124217f682127247f])))))) (.S [0x1a9d1a1d1e1d7f68680c7f8c68197f680c22197f8968157f6809951522157f6819150ca268152225227f68221527257f682524222115a76824212728277f6827242169287fe868a8a727a424a1211d1a691e7f,0x27a4a7272424217f2724a12121187fa1180b7f2118680b7f21180be86868097f6868087fe8211a7f8868147f6808941418147fe868141a187f682118149a1a1d1a7f])) (.S [0x62e868685d7f68dd5d5d5b7f68685c7f6868637f68e36363617fe85c5b7f685d5cdbe8dd5b5b597fe268617f686362e1e868e361615f7f686361df5f5f567fe8dddb59567f685f5d5b59d6e8df56564d7f]))⟩
noncomputable def E9 : Ct := ⟨4, 12, 86, 0x898879786d6b6a696867666564636261605f5e5d5c585655545352514e4d46454443423f3e3d3a3934333231302f2e2d2c2b2a292827262524232221201f1e1d1c1b1a19181716150f0e0d0c0b0a0908070603020100, 0x2ffff17e607ce61fffffffe0ffcf, 0x7fc771ccdfb9ccfffff7ddefbb9c, (.X [0x3254327f0b550b7f0c550c7f0755077f2154217f5155517f2d562d7f3054307f2756277f4553457f3656367f0253027f2f542f7f4b554b7f0353037f0553057f2454247f] 5 15 4 (.X [0x8c8b875353067fc2c3c5bfcac8d30a067fcbc9c6c18783cac814067f5553514f4e4d4c4b4a49c848474645444342c1413f3e3d3c3b3a3938363534333231140f878310067f,0xa42357f0a43367f8a4b4a7f4946414048057f4a484706057fc68783ca0f067f8d53067f] 4 5 256 (.X [0x3b3a393836353433322e29282524232221201f1e03020185545351c5c3c23b3a39343332312524232221201f1e1817161514108e0e0d0c0b0a03010506057f,0x383736353433322e29282524232221201f1e030201d3d5d4d1c141c040b2aea1a09f9e9796959491908f8e8d8c8b8a87835353057fa9d3055341403f3c8506057f,0x14908f0e0a0153067f311918171615110c0a060583543f3e3d3c3b3a38343332312e29282524232221201f1e19181716151103535441403f3e3d3c3b3ad353037f,0x4543420e05037f54403e3d3c3a37332421181716110d0c53417f5445383635343331292825242322180f0a05027fd55554413f3c3b3a38363533242322211e17159453067f,0xcac9c88714067fd5d3cba9a1a0968d8c0b0a7f55514b42352921201f171615110d0c0b078ad5cbc8c5c3c2bbb6b5a9870a0a067f4543420e83b9b2a1a09f9796959105037f,0x918f1414107fc5c3c2bfbcbbbab8b4b332a9a8a4a3a221201f171615118e8210057fa1a09f9e97179616951594118a8510037f5514100f8355941490108f0f53037fd5cb14067f,0x8e14107fbfbcbbba8e10037f393216151105027fd451b5af2fa4a11997178d0d16157faea9a1a09e9615147f21201f15161455514b4a49422921201f171615110c0794c2b8a914107f,0x1894b199988514107fb1999810037f3119180f037fd5940f05037f10015453433f3b342e24232221201f1e16151411108143060105017fd4c1b5af17167f3a143c3a0e94bfbcbbba14107f,0x160b077f4bc58555067fd3a18d0c0b7f938d5454177f18170c14037f21201915117fd5d3cb8f15147f191817c815107fd5cbcac9c8c2bfbc3ab82117150e8714067fd31716158f0c0a868214199414057f,0x3e3d3c3b3a3938363534333231252423221801820205027fae06037f0253027f978d53167f542116127fd38f16147f8f820a057fcbc114067f3a0e8abfba8e0a067fd13f530a7f141053417fbab3bc48417f21200b077f,0x543324232294d4b4b3a4a3a2828114107fd4b4b3a4a3a28110037fd4b8b4b332a9a5a4a3a281a803027fd4b8b6b5b4b1a9a5a4a3a2980353027fb9bab8bf025453453f8205027f,0x1818147f878c540b7f2e1103017fa4a3a253067fa3a29f48107fd4aea38f0b0a7f5415140a02017fd4a4a38215147fbaa4a3a2bf06057f54332423228ad4b3aea4a3a20a067f543324232214067f335424232214107f,0x8111107fb153147fa1512f7fd4530a7f913f057fc10d0c7fa12f177f24230e077f24238e0e0e0a7f810a067f8354147fd11e157f161102017f8216147f8f3f027fd454911a197f3a33242318117fd4c2baa4a29a19187f54423a3324231a1998d318147f,0xa448337f8532027fc854417fc824067f1853037f242322037f8322107f9154157f9224197f2454177f3a54037f2154217f53413e3c3b3a393837353433322e24232221201f1e03d454541a7f] 1 62 65536 (.S [0x32b9393c397f3254397fb939b23254337f54393a337f5433ba3a3c3a7f3a39bc393c3d3c7f3c393e3d7f3d3c393f3e7fbe3ebd3dbc3cb93f027f]) (.X [0x34312524232221201f1e1614bb514538311614100a033b3f3b7f3f533b7fd33b027f41034553457fc5bb03027f41140c53387f51c5b8b434b13123161411100a060301533f7fd3453b833f027f,0xd3c1b4a5a4a3a2948c38037f453b383491903f037f833f067f9841317f3153417fa238347f18b1313b317fd18c38147fb8513b7fb141387fc5d354347fd454452524232221201f1e14033b347fa33f3b7f3f3b5438bb3b347f,0x9545117f963f147fd13f0a7f903b037f9190453f7f242325037f222553037fb7a9a4a3a241387fd4b6b5a9a5a4a3a253387fd4a5a4a31438347fd438037f] 2 14 33554432 (.X [0x454443420f057f454443422e2923220b058fa3a2980f0f037f] 4 68 65536 (.S [0x42b9c23939327f3954327fb939b23254337f54393a337f5433ba3a423a7f3a3932c239324243427f42393244437f4342393245447fc444c343c242b9b245057f]) (.X [0x211555457fd545057f] 32 83 65536 (.X [0x8a86858354177f410d0a21177f533b341f1e151411100b07050121207fd353513b342e209f1f9e1e9717169515149313121190108d0d0c0b0a07860685058303012154217f,0xa1e107f513b140a7f513a0a1e147f83541e7f535143421514100a06039e43423b3a34242322011e1f1e7f433b341e14100501201f7f2e292394908520157fd12495878521167fd33595949054177f,0x851f107fc118037f4116170d7f431615141110017f423c291828037f8328107fd13b0a7f96948a3b107f2ea4a39853227fd3c228918722107f969591908f8a8722147f229187851f147f5443423b3a242322201f011e107f,0x872e207f1853417f8b8729117f8b2e157f0d54537fc254137f544221137fc2249321127f24232120127f2e299220117f2423201f117fd4a1a0531e7f161514017f34963b147f918b8723157f54231e067f242321201f077f54211f057fc291871f107f,0x6543a7f163b017f3f3b51167fbfbb51387fd1380c7f0c41387f968c410d7f0d53417f3f3853517fbf8f16057fb8160c057f3805530c7fd1968c0553217f4235540a7f8a35177fa10a53177f423a54147f21170d8a54537fd3423a9454107f908654057f8554037f,0x943a067f94863a107f] 0 9 512 (.S [0x1554247fd4a09f24107f9024197f9224237f95231e7f4229249e1923107fc242249490231f7f9f9223117f9123227f2395221e7f422924239e199122107fa4a3a210017f9e23227f1e34227fa29e34147fb4a4a3a214017fc32214100a017f,0x3a24237fa324227f2423a22222157f1523227f9524147f9524197f423a249519147f423a24199523147f8a4343427f4336c24242397f83433e7fc3833e3d7fbe833d3c7f3e3dbc3c3c397f423cb9c23939327f423954327fb939b23254247f,0x35b6363d367f3d43367f3d36c34343037f8343427f03c24242107f3653367fb653357fd3b636350a7f83430a7f433635420a7f908a8342147f94423a7f423a24147fc24294241f7f9f24157f9524207fa024127f434229037f8329107fc2ba24237f]) (.S [0x553247faea9a4a3a1a00b53167f53a9a341167f96413f7f963f147f9653227f8a2e157f53c1413f29248f8a23167f9896908f8b8a8623157f532e29239622157f96958f22147fbfa214017faea3a29616951514910a017f,0xf06a9aea291908f87862929237f292341107f9041187f2e29210553157f2e2915530f7f9591908f53187f53410f23187faea998958f0f8a230b7f2e29230f530b7f8b53237f8b53207f2e292320160b7f22110753247f,0xa285110a7fae2e15067f8a22157f1511230a7f158a23067f0629237fa2062e297fa92e107f11100a0706532e7f53222106aea2902e2e297f1522077f8a221e7f22531e7fd3aea99187220f7f2ea222150f7f2e151107292e10a9290f7f,0x587050724077f87078524217f2405a187852121157f21072e157f2e24050711077f2e240722117fae110a7f])) (.S [0x9f949183033c3c3a7f4a484541403c1103bacac8c59f9491908a3a3a337f4a48453a1f1411100a54337f1716a1c545c44441be3ebc3cba3ab737b333a4a3a29a1a2154217f,0x1411100a07a248411614100a032223227f4a484541221f161514100a070324237f4a4523221f161514100a070354247f9624217f9741217f484541403e3d03bcd4cac8c1c0a23c3a7f,0x3a0b0a07031f117fcbcac9c8c1bcba3a2291900a87831f147f554b4a4948151411100b0a079f554b4a4948413c231411100a07031f22554b4a4948411f1615a2221f7f,0x4b11077fbd41407f41c040403c7fcac8c58a23157f4b554b7f8a3a107f3a0a1f107f9623227f3a23140a7fcac887231f7f239622157fcb4bc949918a87550b7f554b49150b7f554b4a49480b0a1f157f23969522147f55544b413c1f117f,0x9724167f412423167f3c2345417f3aa3450a7fbc8a45037f413c3a2303c5413c3a230a4548457f91541a7f4749447f4744c9494b497f453c3a234a487f48454b4a7f4a494845cb494b554b7fa3910a077fcb4b0a55077f8755117f,0x113c3a7f11543c7fbc9154417fd441377f54413e377f5437443e7f3e37c4544447447fc13e3d7fbe3d3c7fba110a7fc1bcba8a11037fc154177f544124177fc124167f]))) (.S [0x8f53387f383f0f7f3f45387f3f38c54545107f90453f7f453f53107fd3bf100f7fd3bfb8900f037f]))) (.X [0xaeaba9a3a1a09b99968d8c8988830707067fd555d4d151cf4fca4a49484746c2bcbab3a9a3a1a0999897969592918f8e8d0d8c0c8b0b0a8909880887078206057f,0x8316127fd1110c7f9142097f8315117fc209087f8cd511077f17121106037f550a0b06027fc6c38911087fc68a8bca0f067fc6c3c2918908077fd5d4d1ccc6c3c2bd07067f] 12 84 7516192896 (.X [] 6 16 4 (.X [0x8453077fbdc2c3c6c5c7ca0b077fd6d4d151d0cfcecda3a09b99989695948e8d0d8c8b8aca55077f5653413d232004875551504f4e4d4a49484746454342413d18150711077f,0xb423c7f5155517fc953047f0b550b7f0c550c7fc9554a7fd6d4550d7fbec10b047fc9ca15077f49413e84490407047fc6c7c80e077fd49695ca53077f] 50 57 524288 (.X [0xa7a5a3a232247f262433327f5426242322213a337f] 10 20 4 (.S [0x70605028a5655d3534543422b29231b1918158f0f078505020a0b0a7f5554191816150c0b067fd58c140b7f565345432b1b140f0a0605028bd55551d05018148c0b150b7f,0x8c530a7fd6d4c8c7c6c5c4c3c2aba99d9c9b9998948f8c858253067fd38f0b067f56532b290c0b020a067f5554d353c5c3c2ab2ba9291615140c0b020a534543422b290f8a0a057f,0x43428255454443422b0205027f85150b7f541d1c1b19181615140b0a8fd4aba98a0f0f057fd4542b299d1d9c1c9b1b9919981896169515140f8c8b53057fd5d49695948f530a7f,0x8a0c0b7f564e484551507f504e4845d1565155517fd6d4d151aba3a0209b9996168c0c550b7f43428c450a7f564947464443421d1c140a4553457fd5c5c4c3c253027fd30255534544822b027f,0xd6a7992525237fd6aba7a59b8c8a8723207f562b2725231ba0d6ab9b8a872020167fd6d4d3cac5aba08a8786160c7f4a490755157f5654534a452b23201b1916951594140706550c7f,0xc28514067fc8c7c6161415067fd3cac9c8c7c6868515077f95530b7fa356257f5423190c0a7f9d9b5656277f56a79b2727257f992b257f4850157f56c5454e457fd626257fc8564e7fc84e4845ce56454e504e7f562726a526257f,0x541918161514057fd5531b19180f8c05140b7f45434214067f555442191816150c0b94d454d3c6c5c3c29b99981615868514140f7f464543429d9b9998960f53147fd3c6c5c314067f,0x530655167fd38655157fd5d4c6968c15147f8f0b057f9b1b0a18157f1c1b19958a180f7f8f18057f54d319168f15057f99541a7f85180b7fd6d4d3c3c29d9c9a958f8a19187f5443421c1b1a1998d38f8a1818147f,0x961c1b7fd3c51d0f7f1d1c1b0f7f8a54197f56542319168c8b1b0a7fd64a4948474645439d0f0b0a531b7fd3c5951b0f7f5654494746431d1c9b8a1b1b187fa30a077f0a15077fcac6c5c3c216067f541b1955537f,0x9c9b9985160f7f8c1b0b7f8b1b187f2b2b237f9b54237fd656aba99b23197fd453197f0b19187f548f16057fc5c3c285160a7f8554197fd6d4a3168b190a7fd3c5c3c2aba98b8a85190f7f4543422b0f0553197f54c6c5c31c1b7f,0xd62929237fd354167fd4481b7fcac9c8c71b157f9b150c7fd454c616157f48474653157f9d1b197f154a497f954a167f4a4645434253167f43429d1d9c9b19167fd4d3cac9c8c7c615057f0516157fd454d3cac6c5c3c29d160f7f,0xd6d3c94a1b7f4a4948471d451b7f9d1d9b45197f99451c7fc5991c167f16431c7f45431c46167f9646427f16c2464243427f4344427f5643424445447f48459d1d1d1b7f56562c7fd62c2b7f9d54197f562cabd6562b29562ba92b297f,0x26d65656377fb7563e7f5637443e7f563e37c4564447447f564449477fc756487f564744c956494a497fcac856537fd356547fd6d4531d7fd49d53487fd6d4d3c79d481b7f]) (.X [0x543332302f2c2a252423a2d6b2afaca7a522221f7f2d271f56542d2c2a28272625242322189fd6adacaaa8981f1f157fd6d4adacaaa8a7a6a5a4a3a0209f1f16150b7f,0x27a828281f7f958b261f7fd6d4b2afa3a09f26257f5654322f2c2726a52525227f27241f0b7f54211f187f2c2a2425231f157fd4b3b2b0afa0249f24237fd6d4b3b2b0afacaaa7a423227f2a2c2325221f7f,0xa02d2a7f2756277fa027247fa02a237f2d562d7fa133247f562c25207fa095561f7f4d443e372d271f15d65656267faaa956562c7fd6d4a92c2b7f56542d2c27ab2b2b287fd42a2a297fd4adaaa72928542d2b2a29a829287f,0x982c227f982d287f2133307f] 37 38 536870912 (.S [0x1a1918170da133301a192124217fb3b2b030afacaaa19a1a991918978d8b54247f2c2aa454322f2117150d0b2426247f54322facaa2aa5a424a32321a02017150d0b27267f,0x18170d7f2f542f7f3321b00d3054307f8d30177f562d2c27aaa798952a2a247f2f170db23254327f308d54177f17210d7f2d2c2a1817150b1a197f2c2a1918150b541a7f33b2b09a99989754217f54215430a1210d7f,0x18300d7f272d157f2795562d7f8d30217f8d302f7f2f54307f54af0d2f322f7f2133307fa727a5a395562c7f56ad952d2d2c7fd656ada727952c2a7f2d2c2a18157f95185516150d0c0b982d2c2a161819187f322f1a19170d7f,0x1523207f9523197f95190b7f8b19187f8b190c7f18550b7f988b0b550c7f0c19187f19180d0c7f0d8c5519180c160c7f8b19167f550c0b20167f5516150c0ba02023207f201525237f23201527257f2523201556277f19181a0d7f1a19300d7f]) (.S [0xccfd555a0968c4f4f4d7f554f20160ccd4d4d447fa02d2a7f20aa202a2c2a7f4dc4cd44443e7f2a20562c7fcdc43e377f4d443e56377fc4beb7ad2dac2cab2baa2aa929a02056277f56443e37a72727267f,0x16a02029207f20a920292b297f29202d2b7f2b2920ad2b29202d562d7fa0160c7f2016550c7fa02096168c0c55507fd5a096504f7f504f55502016cf4f0c7f]))) (.S [0x4645444306c242423a7fd5d3d0cec8c1bf8b863e3d7fd3d0cec8c1bfbe8b863d3c7f534e48413f3e3dbcd3d0cec8c18b863c3c3a7f534842413c06bad3d0cec8c28b863a3a337f,0xd5d3cd8e878648477fd5d3d2d0cecac8c18e8b878647467f5352504e4a4847410e0b06c64646427fd345447fd5d3d0cec8c58e8644437fd3d0cec8c5c48e43427f434253504e48c242067f,0xbe55067f0753417fd555cf4f4e4dca4a413e0e8b0b0a8753067f0748417fd55552504fce4ecd4d418e0e0753487f55504f4e4d4a4847413e0b0a0706d35353457f53533f7fd33f3e7fc14d477f4e4d48067f,0x755507fd0c8c1be554e7f5552504f0e0bced2c7c4be4e4e487fc7be50487fbe48417f0e554e7f558ececd0e0e0a7f0e8a8e0a0a067f4a0753477f554f4ecd4dc747be3e0b53417fd58b41077fcecdc7c4c155067f,0xb4e4d7f500e4e447fd252cdc4be3e8b4e477f5552504e4a443e0b074f477fc7c44f487fd28e4f4e7f4e484744413ecf524e483e074f504f7f520b50477f4841554f7fcf4fcd4dc848c74744c1413e55507f,0x3e470b7f0e0b554d7fbe4f417f4fcd55417fc1550b7f554e413e530b7fd5be8b53477fd58b47077f4f8747417f53413e4d477f534744413ecd440b4d504d7fcdc450477fcd55477f550b4a477f4f4d8b4e0e7f4e520e7f550e0b504d7f503e4e4d7f,0x8b4f3e7fbe4f447fcf440e7f0b4e3e7f0e4d447f8e4d0b7f8b4d477f])) (.X [0x29f1f1f117fd454c21a197fd4c29a19187f5442231b1a19989b1818157f21201f110f7fd49b9815117f2120281f11107f54232221201f1e1b1817161591d4aeaba9a8a3a2a1a09f9e831111077f,0x26a52525227fd6d4c4beb7b5a024237fd6d4c4beb7b5ada7a49e23227f29232254352925242320a2d6c4beb7ada7a5a09e90221f5654443e372d2928272523220f9f221f7f,0x70603d454541a7f9123187f3e371c177f562d1b167fbeb71c1b7f563e372d1c9b1b1b187f9022117fa027247fa028227f5454247f443e26217f2d5625207fa1975656267fd6d4c4beb7ab26257fa6255654443e372d27a529257f,0x9744427f8754117f90541f7f97421a7f9023227fa137357fa135247fa1281f7f2154555321201e1716141110d454217f] 11 21 4 (.X [0x55550c7f8c55167f] 6 84 262144 (.X [0x8654077f0755547f] 4 14 4 (.X [0x253027f0353037f54282321201f1e0302d35353057fd353820f057f] 1 2 256 (.S [0x919016157fd4a1a09e979615147f1514542120171615941414107fd45410037f8354067fa1a09f9e971796169515941110037f171615141006835421201f1e1716151411100353037fd303027f,0xd6ad26247f562d2654247f1e1003201f7f1f1e151110032021207f201f1e1511100354217fd656ad2da626a424a121a0209f1f9e1e9591908354177fd454a09f9e919017167fd49f9e9716157f,0x2c562b7fac562d7f56ad2d2d2b7f562d2cabd656ad2b2b297f562d2ba92929207fa92920117f29201f117f911f037f831f107f90831e10039e1e1f1e7f29a02020117f9120157fad2dacaba956267f]) (.S [0xa1a011107f90110f7fd49716157f901f147fd4979615147f5421201f1716159414140f7f21201e1411108fa3a1a09f9e9414100f0f027f14100f82282321201f1e14100f0253027f53a1a09f03027f,0x100f03029e28230f021e1f1e7f8f1f147fab9123207f2e1e14100f0302201f7f2b2302a0281f1e1411100f03022021207f2054217fa121a02054177fd454a017167fa8a3a1a082100f7f2020117faeab11107f,0x9e2e117fae1e11037f111f037f8311107f9e2e117f912e2b7f912b237f9123107f2e2b28117f9023207fae281e7f209e9128107f2e2b201ea89e9128281f7faea8282391831f107fa88310027f23201f91021e107f90821e2e28119e1e0f7f,0x831f1e7f1f2e037f9f2e1e7f])) (.S [0xf9e0f1e1f1e7f1e201f7f1f1e21207f201f1e54217fa121a0209f1f9e1e54177fd454a09f9e17167fd49f9e9716157fd49e979615147f541716159414140f7f1f1e148f9e0f0f057f])) (.S [0xb6563d7f5636433d7f563d36c3434c437f43cc4c4f4c7f5654262421173e377f56543726242117443e7f563e37262421c4444d447f44cd444d4f4d7f4d4c44cf4c4f504f7f4f4c55507f504fd5d0cfcc5555077f,0x24a12121177f1754217fa1971754247f54211726247f5424211756267fd4a626a424a121971756377f37d65656367f])) (.S [0x252756277fa727a525562d7f2d27d656562c7fd62c2b7f56ad2d2d2b7f562d2cabd656ad2b2b297f562d2ba92929207fd6ada725237fd6ada7a523207f562d29272523a0d6ada92020167fd6ada9a020160c7f,0x25a727257f]))) (.S [0x2d2d2b7f56562c7fd62c2b7f562d2cabd656ad2b2b297f562d2ba92929207f562726a5d6a72525237fd6a7a523207f5629272523a0d6a92020167fd6a9a0160c7f56292016550c7fd656a929a02096168c550d7f,0x56a72727257fa756267fa656257f272625d6562d56ad562d7f]))) (.S [0xd4541a197fd49a19187f541a19981818147fd49716157fd4979615147f541817161594d4981414107fd424237fd4a423227f542423a222221e7fd4a1a01f1e7f542221201f9e1e1e107f541e181490d49e1010067f,0x17d45454247fd417167f5454217fd421207fd4a1201f7f54541a7f]))⟩
noncomputable def E10 : Ct := ⟨4, 12, 115, 0x898879786f6e6d6c6b6a696867666564636261605f5e5d5c5b5a595857565554535251504f4e4d4c4b4a494847464544434241403f3e3d3c3b3a393837363534333231302f2e2d2c2b2a2928272624232221201f1e1d1c1b1a191817161514131211100f0e0d0c0b0a09080706050403020100, 0xffffffffffffffffffdfffffffff, 0xfffffffffffffffffeffffffffff, (.X [0x6270627f6572657f0770077f2a712a7f6472647f3f713f7f5f705f7f3a713a7f6a726a7f0370037f3971397f0972097f4473447f0270027f3e713e7f3273327f6b726b7f5570557f2c732c7f3373337f5870587f1e711e7f4073407f2d732d7f2771277f] 7 22 4 (.X [0x6968676665e464e363e262e161e0605f5e5d5c5bd959d858d757d6565554535251504f4e4d494847464544434241403f3e3c3b3a39381b168b8a898317087f,0x605b595857563862077f616208077f1b1617097f656359640c7fe3e1d98a16087f6057564948620c7f8e8d8a897070087fe4e3e08b8ae1e21b087fdcddded4d8e4dfe1e2f00c087f72706f6e6b6a17087f,0xc5e457fd8d7d685841b037f831b177f52435c0c7f53445d0c7f55465f0c7f65646362077f] 6 7 256 (.S [0x3f3e0302f0f1e8e2e1d858d757d656cdbe9e9b978c887070077f0370037f8370077f703f82713f1f0207027f705857564d3f3e030287717068dd4d3f3e1f1e1b170c030708077f,0x433fd671686762524e4d433f085657567f7168625653524e4d433f0858577ff1bf9f03027ff171bf3f9f1f0370027f71575653524e4d433f08707158575653524e4d43f070587f,0x3f3e1f1e9b1b970c70087f7371604e4d4f407f56534f3f7ff35d567f664e4d4f447f737144403fcf716660444f534f7f67d257537ff3737168676658574f4e4d3f56735d53524f4e44d656537f,0xf1bf9e9d1c1b7ff1a1201f7f7121209f1f1f1b7f713f1f1e1d1c9bf1bf9f1b1b177ff1bf9f9b17037f711f0c037f1f1b170c83713f1f1b170370037fd258567ff1564f7f711f8cf19f0c0c087f71524d70087f,0x8713f7fd2bf714e7f7144433f3ece665d434e524e7f716867664e4d3f3ed27366605256527fd267577f735653524e4d4443403f3ef17171217fd368587fc471407ff17121207f71711e7ff1bf1e1d7ff1bf9e1d1c7f,0x4d71447fc44e407fe0cfcdc4c373407ff3cecd403f7f7368676662605d524e4d444308713e7f8808711e7f73e868e767e666e262e060dd5dd656d353d2cf4fcecd4dc340be3e9e1e88713f7f,0xd368577ff1564d7f68676258c30856527ff3f1e8e7e6d7ce53527ff3f1e8e7e6e2e0dd5dd8d7d6d3c4be88524d7f7362605d58575653524e44cde8e7e6e2e0dd884d4d3e7f5d5244434e3e7f,0x68676662605608dde8e7e6d6d25d5d537ff14f447ff1e868e767e666e0dd53447f686756447f686766605d56534f73447ff3e8e7d644437f686756c471437ff3f1e8e7c4433e7f734443523e7fe64e4d7f,0xd3cd66527f5267667f6768527fd268587fd3714f7fd8d268627f685870627fd262087ff070880862617fe1d262607f6867ce66527fd260537f6261e0d360605d7fd266537f68676662605d527fd25d567fe867667f7168674de6d366665d7f525d087f,0x4e71527fce71537f4e66537fce664d7fd271667f]) (.X [0xe96967e565e464e363626160dcdbd2cecdc3bfbebab9b8b0afaeaaa9a8a7a6a1a09f9e9d9c9a9998969291908f0f8e0e8d0d0c8b0b8a0a890985848208077f,0xdddcdbd6d3d2cfcecdc7c4c3c0bfbebbbab9b8b2b1b0afacabaaa9a7a6a3a2a1a09e9d9a9997949392918f8e8b8a858382099609087ff272f1eeeb6bea6a08077f,0x918f8e17097ff1e3e1e0dddc99989785830b0a7ff3f1e3e1e0dedddcd7d6d3d2cfcec5c4c3c0bfbab0aaa7a19e9a989794928f8b8483820a097ff2f1efeeebe6e5e009087f,0x6b5c12110a037ff2e5e0dddc180a7f6a6963720e09027fe3e1e0dddc190b7f6a696372650e09037f39381a720e1909047f381d1a191c64180d08037f6f6e6b141312110f0a047ff2e4e3dc9217097f,0x833a387f843b387f83211a7f8320197f831f187f980e097f820f0a7f85630b7f620c07027f23211e1a047f62615e631a7f22201d19047f68610d08027fe3e18a16087fe3dddce01a0b7f] 3 8 2097152 (.X [0xa69e9d9c9a999870097fbfd2c3d6d7c8d8c9f0da04727064635a595857565554535251504f4b494846433f847164634b494846433f2ea8281f1c0a83820409047f,0x835b5a7f820a047f463d4b057f554645700a7f020372095a597ff283825a047fe3e48a70047f65646309037ff29ccbaef005047fcfd1d3d0d4d509047fd2d3d4c6d7d5d8c90d047f73f155545351504f46a770097f,0x956477f0955467f9058047f052e1f7f9f59047f] 7 11 8388608 (.X [0x604946454443413f3e3c3a362e2521201f1c180d0308037ff0706b6a696867585756555453524e4d4946454443413f3e362e2825970f0e0d8783038202010c087f,0x292821201f1610070201f0e2e1b67070037f726b6a69686564636261605f5e5d5c58575655545352504e4d4946454443413f3e3c3a8371706b6a6968626108037f,0x770077f6a690f0e0d0c077feae9e8e7a59b978d70087f5570557f6a69680f0e0d08027f5f7073716d6c5f5e5d5c5554535251504f4e4645444341403f3d3a3331302e2b2af0705f7f,0xd6d7c9d809087f0258567f8258037f0270027f6270627fe8e7e6170c7f] 1 111 262144 (.X [0xae07027f726d6c6a693d3a21201f1e1c1b161211100f0e0d0c0782737146444341403f3e3d3a363331302e2b2a292827262521201f1e1c1b1817160908810270027f,0x17050387f272f1edecea6ae969d9d8d6d5d4d3d2cecdc6c4c3bfbebdbab6b1aaa9a8a7a6a5a1a09f9e9c9b98979291908f0f8e0e8d0d8c0c8583810707027f,0xeae9e4e3dfdedddcd9cecd4dc6c4c3bfbe3ebab1aeaaa9a727a62625a1a09f1e9c1c1b9291908f8e8d890c077f1817075958564d3e362726251e1c1b188707027f,0xbe9c9b8f0e0d7fa09f9889978c54027fa1a09f9089978c55027fd5d4d3d2cec3aea88108027ff2f1f0dfcfcecdc6bfbeb1aaa9a7a6a2a1a09b92918f8e0d0c7ff3f2f1f0edec0c077f,0x991818177ff1d9d2cecdc3bfbebab8b0aaa9a8a1a09f9c9a999817167f71594e4d3f3e3a382a29282521201f1c1b1a1918170196d9d2811616027fd3d1d0cfc609027fcd0e0d7f,0xd3d0cfb11c18027fd3d2cec1b3b0aaa9a817027ff3d3d2cfcec4c3c0bfbab81a1a197ff3f1d3d2cfcec4c3c0bfbab89a1919187ff1d3d2cfcec4c3c0bfbab8b1a2a1a09a18177f,0xcfcecdc4c3c0bfbebab9b1abaaa7a3a2a1a09e9d9a998a851c1b7f727164635c524e4d433f3e3a39302e2a282721201f1e1d1c1a19180a09059bdfdddc1b1b167f,0xd30c077f9c9f8c53027f92a190919b5f077ff3f1e2e1e0dddcd3d2cfcecdc4c3c0bfbebab91e1d7ff3f1e1e0dddcd3d2cfcecdc4c3c0bfbebab9a19e9a1d1c7ff2f1e0dddcd3d21c1b7f,0x1717077fd20c027fdedf250c7fdddf1c0c7fa09f5f167fcdbe0f0e7f92911b0d7f9c8e550d7f43522e08037fd5d4d30d027fe9e8e7700c7fa5a09f5e167fa59c9f5d167fd5d4d3d21b027fdddc821b077f9a8f71711e7fd5d4d30d0c7fd5d40c077f,0x3433f7fa55c0c7f03524e7f9c540d7fd50e027fdddc25077fdc25167fde10077f8a55087f8108077f811717167f0170177ff0720d7fd20d0c7fd20c077f] 6 111 32 (.S [0xba713f7f4e3f3af171713e7fbe714d7f713ecd4d524d7fbf714e7f713f3ace713a4e524e7f714e4d3ad2714d5253527f71524d54537f7153524d55547f715453524d70557ff1d555d454d353d252cd4d70077f,0x4eba4e3a713a7f]) (.X [0xd0c027f73f2e9e8e75554535251504f4ecd4443403fbe2e2a0201700c7f524e3f2a28a52525167fa516077ff1713daa2a28a525a121a0209f1f9e1e1c9b1b16908d8c8170077f,0x31700d7fd4d3d225027fd0cf0d017fa59c8e550c7fd0cfc0ab1c017f810d0c7ff3dfded5d4d1d0c672707f251c0d1b017fd5d4d3d2ceb0aeaaa8811b027f6870687ff3d1d0cfcec4c3c0bfaeaa251c1b0c027f,0xc6b10d027ff3d4d3c4b11c027f545346700d7f] 1 22 8 (.S [0xf071207ff171201f7ff17121207fa0211f7f7121209f1f1f1b7f28281b7f25700c7fa5811b077f0717017ff1a5a0701b7f2a28a525818725177ff1f0a8a09f81871b177f712825201f1b0197f171f0a52587811717027f,0x5352cdf0dc9e8f8c4d4d3e7f705c4d0f0c713e7fcd4dbe3e9e1e8f0f8c712a7ff171cdbe2a297ff1cdbeaa29287f714d3e2a29a82828257f1e0f712a7f4d3e2a2928f17171217f8c2a257f8c25017f81251b7f,0x524d54537f54554d7fcd550c7f555f0c7f535255547f5453524d70557fd555d454d353d2520c705f7f0cdff08c5f5f5e7ff0df8c5e5d7ff0dfde8c5d5c7f705f5e5ddc5c5c4d7f8c4d0f7f8f4d1e7f4d0f711e7f5c5554cd544d7f,0x4dd24d5253527f]) (.X [0x8736257f8725027f81251b7f36251b077fb118027f87711c7ff3c4c0b1ab87811c027fb0aeaaa887811b027f71c1b3b0aaa9a8251c1b188717027f] 2 111 2097152 (.S [0x3a2e2821201fdc71674d251b17085c5d5c7f715c524d255e5d7f715d5c53524e4d3f3a255f5e7f715e5d5c5453524e4d413f3a2521705f7fdf5fde5edd5ddc5cbaa50d0c70037f,0x282521201f1e1c1a18110d4e3f7f71413f3a282521201f1e1c1b1a1817ce5f5e4e5c4e7f712e4352437f71433f3a2e282521201f1b17525c716752504e4d43413fdc5c527f,0x8302017ff10c017f030281710c0170017ff108017f0825017f67c1bf088170257fd0cea50c037f9b97712a7f3a713a7f705f5e55545352504e433f3a2a21201f110201f171713e7fbe714d7f713ecd4d5c4d7fbf714e7f,0xdcbaa121a0209f1f9e1e9c1c9a1a981891118d0d713f7fc155457f70ded4d0c1ae8346457ff0d5c6ae8345447fa8523f7ff0d5c6c5ae8344437f7055464544c35c528343433f7f43713f7ff103027f,0xa09f9b970c88084e3a7f5655545352504e41ba705f5e5c5655545352504e1e1b170c083a713a7f72706854524e201f1c1b1817110d0c080371217ff2f0e8df5fde5e713f7f,0x8039f706867521b170c08031f201f7f72706867521f1e1c1b18170d0c080321207fd0c1a817085c4e7ff0711a7f709a1a1e1a7f1e711a7f705e5c3a7fdfdedcd65655d454d353d250a14e3a7f,0x5554530c975c524e25171b177f8d72097ff27218097f72700d09982e0d03181c187ff298201c7fe8e75c524e3a2e28181708031f1b7ff2722e2018031f726968671c1b18170d0c9f1f1c7f,0x9b978d8c8852524e7fc170457ff03a1e7f9e70207f5f5e54504146037ff020187f46412e037f832e187ff083180d7f5c524e28257f9f9b70177f8c211f7ff0200d7ff0208c1f0d7f832e1b7fa5281b7f982e1b7f201f18720d7f70675f5e5c975c177f,0x858557f8858577ff0e8df5fddd5cebaa59b978c8854537ff0e8dfde5ed5d4cebaa59b978c8853527fd88857567f585708d65656527f7068675f5e5d56555453d2e9e8e7d6a5a1a09f524e7f,0xdc67507fe783500c7fe9e8e750540c7fe9e8e75e9b978c8354087f54a59b835f087f975f557f5f5d9755087ff15f5dc1ba3a170870557fce5e527fd270547fa597885e557f714125d5f070deddbaa5975555547fce5e537f,0x11200d7ff1681f7f524e3a211f0c7f5220111f0d7fd2a191691f7f6968dc52a10d0c671f7f695c52211f0d70677ff1e969e868e767d2c1ba3aa11b1770547f71ce41211b5f547fd0c15e037ff0dfde5e4154037f,0xc125177f41255c177fa525975c1b7f9b5c527fa5974e0c7f5f5e4154177f97541b7f5c543a1b7f9b3a0c7f251b17675c7fdc67217fe7210c7f4e3a21520c7f9b8c52087f085d527ff170687f885d537f53a5975e087f2169527fd252a169117fe9d2110d7f8d52207f,0x70715c7ff1703a7fba70417f41503a7f413a5e507fd0ba5e4e7f4e5f5e7fde41257fce5f257fdfdece25177f]) (.X [0xf105047ff18504037fd8d68507037f71db5bda5ad959d8d7d6cd4d3e0705840470037f] 8 69 196608 (.S [0x5758567f484772497fc972467ff249037f5354507f575672587ff28349097f474445417f735355547fe3e1de73457f73474446457f73545370557fe4e3d8d7d6c8c772467f7372635756d5d454d3534847454470467ff2f04946097f,0x5e5473457fd4c573417f735450417f7341d0505e507f73545045de73505e615e7f735e5063617f73615e50e36364637fc173447f734147447f734441c74748477f4849477f6472637fd073537f735056537f735350d6505657567f,0xc55e547f]) (.X [0x8e8a55057ff28e3d0d7f8555467f050d463d7f3d8d8546097f] 2 87 65536 (.S [0x3e3a56537f6053564d7f735d53524f4e3f3a07d6716a68676261524e4d3f3e3a095657567f0758567f716862605653524e4d3f3e3a58577ff1e0d757d656d3d2cecdbfbeba8758037f,0x6a67664e4d3f3e3ad266605256527ff1bfba564f7f4e53457f4e4d4f447f7371605d404f407fc4664f7f737144403f3e3acf7166605d443a4f534f7f6761d257537f73716a686766574f4e3f56537f,0x726a68676664636261605653524d454443403f3e1ef171713a7f71ba3a4e3a7fc5c4c371713f7fba523f7f73714e3f7fbfbe4e73714544433f3e3ace715d433a4e524e7f455271d2524d7f,0xba44407f72646362613ac0f3e4e3e2e1c5ba40403f7ff3e2e1ddd6d3cfc5c03f3e7f5d534544434e3e7f73726a67666261605d5653524f4e4d454443403f713e7ff2727173f1711e7f,0x5dd7d6d3c5c4be524d7fddd6d34e4d7fe071567fba533f7fbf534f7ff2e4e3e2e1e0ddc5c473407f6261605d575653524e4544cdf2eae7e6e2e1e060ddc5c44d4d3e7fd2714e7fddd6d3d2ce713f7f,0xf2eae8e767e6e4e3e2e161e0ddc3ba53447f726a68676664636261605d5373447fc473457fc445437ff1d3c5c4433e7f5d53454443523e7f67626157ba0956527ff2f1eae7e6e2e1e0dd524d7f,0x57e0f2f1eae4e3d38960605d7ff171ba534e7f4e5d537f72f16a67666463626160095d527ff1d2ce3e5d567f726a6867666463626160563e09ddf2f1eae8e7e6d6d2cebe5d5d537ff153437f,0x6a67646361570960527f6a666361d260537ff1563e7fd63e3a7f563e713a7f726a646360ddd6ba71537ff2f1e7e6d3d264627f727164e2f2e7e66262617ff2eae6e461607fe1606a6764636261e062607f,0x6867e6f2ead26666537f5371667fd371607fe666e060d371567f6867e666d6715d7f726a61537f5264097feae8e7e6e1d3d272647ff272d3d28964637f726409e3f26363617fe1d363527f726a676463610957527f,0x8960567f890956077f8956527f5272097f72096a527f52726a7ff2726a687f726ae868685d7fdd68677f726add67527ff2eae8dd67667f67666ae666527f]) (.X [0x8555037f686255858458037f] 39 53 402653184 (.S [0x88872e1b7f881c177f71524e2e2012111f1b7ff1f0dfded5d4d2cecdbeb3a1a09b92911f177ff1cdbeaa29287ff17152ce4ecd4dbe3eaa2aa92921201f1c12118728177fae17080736287f,0xf1df9211107fde20107ff1a09291100c7f5f5e70107fedecce90701f7fd2ce9f90702e7f6a4d1c087f716d6c524e4d201211102e0c7ff0524e4d1c2e087f8c2e077faea808077ff171f0d2cecd4da092918c2e1b7f,0xdedddc9f4d4d3e7f5f5e5d5c4d713e7fcd4dbe3e712a7f4d3e2af17171217fde71207fdf71127fa05e247fa0241f7f0c6a4d7f8c6a087ff1cdbe2a297f5e5424331f7f9f332e7f2e36337ff17121207ff1dea4a1201f7f884e287ff171df12117f,0xc0870557f1fd5f070dedd9f8c885555547ff0eddfddd58c8854537ff0eddfded5d48c8853527f705f5e555453d252524d7ff0dfdeddd5d4d34e4d7f5f5e5d5c555453524e1fcddf4d3e7f,0x4d5f5e7f5e5d705f7fcecd5e0c7f8c5e547f5f6c5c7fdf6c547fcecd5e1f7f9f5e547f546d6c7f6d6cd3ce4ecd4d1f0c5f547fd46d557f54705f7fcecd5f087fedeccecd9f885f557fedec5f5e550c7f6d6cdf5fde5edd5d4e4d1f70557f,0x4ddc4d5c5d5c7fcd5d4e7fce5d537f535e4e7f5c4e4d5e5d7f5d5c534e5f5e7f]) (.X [0x9f57367f9f36287f] 13 84 196608 (.S [0xf1583d7f711f1c097f8a721b7ff2f158057ff2e4e38a1b057f9b9c09057f71e464e363d81f1c1b873d057f72f1716463581f1c1b0907553d7f71646358bd3d9f9c9b55057ff2bd3d9f9c9b8a898785550e7f,0x534fd6715657567f715658577f71575672587f71e4e363dfde5ed8d757d656545352d1d050cf4f72557ff1e4e3d1d0cf72097f7271633d097f89641b7f64e3893d1b7ff1719b3d077f89711f7fd5720a7f891f057f,0x71ba3a4e3a7f71d0505e507f50de505e615e7f5e5063617f615e50e36364637f6472637f71713f7fbf714e7f713f3ace713a4e524e7f5e5f5e7f71cf714f534f7f714f56537f5f725e7f714e3ad2715253527f715254537f71535255547f,0x3af171713e7fbe714d7f3ecd4d714e4d7f714d4f4e7f714e4d504f7f4f51507f504f72517f]) (.X [0xebe5cdbe550e7f] 27 33 8192 (.S [0x29712a7faa2aa92971217f2a2921f17171277ff127267ff1aa290d7ff1a7260d7f712a292726310d7f71312a292726220d7f8d22017ff171a921207ff1a1201c7fa271237f9c712b7ff1712baa2aa7a32321208d81221c7f]) (.X [0x989953317f984f227f992b1d7f735d534f44402b311d7fbeb99e9d9998311c7f735d534f4440312b98221c7f] 61 112 37748736 (.X [0xbaf1700c7f030c713a7f8c8371077f87711b7f3a713a7f3f713f7f9b9771307f3a7173706f6e6d5f5e5d5c555352514f4e4443403f3a3021201f07f1c9c8713e713e7f] 96 97 2147483648 (.S [0x3a3931302b211e1cdc5c605c7f735d5c53524f4e43403f3a211fe0715c524e433f3a3938211f1e1d1c1a190a6061607f71605c524e433f3a3938211e1d1a190a62617f,0x43403f30dd73714f4e403f3a38211f1e1a190a5d605d7f73713130211e1a4352437f73714443403f3e3a393831302b211e1c1a19525c7371524e4443403f3edc5c527f,0x1a53447f73716044433a3830211f1e1d1c1a195d537fadab53407f73715653302d2b211e1d1c1a0c0a4f407f737144403f3a38302d2b211e1d1c1acf4f5d7353524f4e44dd5d4f7f,0x1a99190c8a0a713f7f73605d565243381a190abf73712b21201f1e1d1c1a190c0a3f4e3f7f73713f3e3a2b21201f1e1d1c1a19ce4e5c4e7f7371302d2b211f1e1d1c53447f,0xd24e3a7ff33e3a7f735653524f4e44403e30ba73605d5653d2524f4e1c1a190a3a713a7f73433f217f736053524443403a301a711e7ff3e0ddbaa121a0209f1f9e1e9d1d9c1c9a713f7f,0xc3c038b0ad2dab2b211f1e9d1d1c1a0c73447fc473437f523843407f73605d53444031c3e0c0beb9b89e9a43433f7f9e523a7f735d534440211d7f73534440201f9d1d1c0c71217fdd564e3a7f,0xab52407f1f1e9c1c21207fbf564f7f19a6192629267f26192b297f523f29261c19ab2b2d2b7f2bad2b2d732d7f4043307f564f3e381e1c9a1a0c0a403f7f7152433f3e3a3830ad2d211e1d1c1a0a73407f,0xbfb9523e7fbeb99c523a7f605d53523a1d1c190a7f605d0a991926197f311eb95231393e397fbab960387fbe524e7f605d1ab83f383e387fb931433e7f713a39381ebe524e43383e3f3e7fb84f3a7fba4f407f1e201f7f,0xc3c0ba5d527f5dd3c3ba39381e1c8c0c0a60527f60ceba5d527f0cd6ba5656527f9e9d9c53407f530c52407f713a52447f605d56534f4440312bd2e0d656cfc0b8ab9e9c8c0c8a52523f7ff1523e7f,0x433e391e7fb8524f7f1f0c71447fa144407fc4211d8c0c0a71407ff1c4b0a18a403a7f40530c7f53560c7fd6c0b89a534f7fd656d3d244409a4f3a7f3a381a5d4f7fcf5d4e7f3a381e1d1c1a0c0a60537f43b13152397fce5d527f,0x5d53437f5d44c3b8b08a531a7f5d53441d1a7f1d711a7f715d539a8a401d7f40441d7f5d0a9a534440301f1a1e1a7f9f440c7f9c522b7f9d0a5d407f9f9d9c8c0c44217fab52317fd2311e7fa144437f53443130a19a431e7f9e403e7f,0xa521c7f0a60527f601c530a7f8a53307f53b00a3040307fc08a301a7f5352441c7f9c441f7f9f1f441a7fc452387f4430431a7f449a43387f524360387f604453387f435d1a7fc360537f]) (.X [0x3f70627ff2f1f0efeeebe5dedcdbd8ce64627f72716e6b6a6564635c5b524e433f21201f18100d09e2f2f070e764de5849a1a09f98189717908d8c89098808036262617f,0x59d721201f10090470587fd870617fd86a647fe372647f1c180d09725f7f9c8d5f0c7f7203e5dc6565647f6a726762497f9897895f087f72636162557f0c7208625f7fdbdad9555470647f715554535251504f4370627f,0x8d49047fc95c597f7272657fd872627f21205b587f2120dba15b5b5a7fdba15a587f7159090458497f72715b5a70587f] 11 84 196608 (.S [0x875f0c7f7262521c180d0954537f72625f5352201f1755547f7262615c575453d252d1d050cf4fce4e433f2170557f7271f062615f5c59585754514e433f3ca1a09f979083550c7f,0x4e51507f504f4e70517ff0510c7ff16151a1a09f90620c7f87715f7fe2e1d8c972087f83720d7f545f177fd2d1c3bf170c8362557fe2c9830d087f721c970d5f087f715c52433f215f705f7f72f1f0a1a09f9790885f0c7f,0xc3f4e3f7f713f21201f1c18ce7121201f1c180d4e524e7f714e3f21201f1c0dd272621c180d095253527fd8c9bc09037fc90972037f8372627f59d8720c7f1c180d4e4f4e7f4e1c180d504f7f50514f7f,0x201f1c18170d0c090771217f62201f0c71437fa1623f7ff2ea62c3a121a0209f1f9c1c98188d0d0c8909713f7f72625f5509523f7f625f555249431809bf715221201f1c180d4e3f7f,0x871f1c7f726a6261595857491c18170d0c099f62615f585554493c97170c071f201f7f726a62615f5958575549483c1f1c18170d0c090721207f726a62595857494871217f,0x1f98908d0c62097f6249201f1803720d7fea625849a08d72097f59433f89f2726a62df5f3c201f0918097f726a625f100d0908986a5f3c20100d181c187ff2725f3c201817101f1c7f,0x6a433f18625f7f5549433fdfeae2c9985f5f097f5fc9433f3c200d1f097fe2dfd8d5100c7ff2eae1dfdc5cd9d8d7d5d4c949c343bf3fbc3c108d891f0c7f8c1f077fea4998620d7f9f9058097f,0x72e7e1dcd7d5c8c3bfbca09f6a6a497fd917097fc3bfbca01749097ff2eaa089490d7fc90d037f5957581f7f5c433f55497f6a5c49433f175f557f97201c7f6a4958557fd558107f1062587f971c087f9062187f881c187f10085f187f,0x9757557f5c5548201f61577f574867617fe1d7c8673c7f6757486a3c7f5cd755c8bc3c1f6a617f61dc5c595748c343bf6a207f67615c595748433f3cea61dcd9d5c3bfbca06a6a1f7f1f72617fe19f72497f,0x6ad95959177f9759207f2048177f205c487f48206a5c7fdcd9596a437fc36a3f7f9759547fd4c3a0591f7f5c201757487fdc59a0571f7f]) (.X [0xd472687fd464627fd4d3cfc06a557fd4d362557fded4d36a5f7fcf62517f726a6268507fdedcd4d3d268557fea5f0c7ff1d0cfcec0bf68517fe8e2510c7ff2eae9e8e4e3e2e15f5183550c7f] 2 84 33554432 (.S [0x3a713f7f71ba3a4e3a7fbf714e7f713f3ace713a4e524e7f714e3ad25253527f5354527f535255547f54535270557ff055037f]) (.X [0x72726b7fcfe972687f72ebf1e3cebe6b6b6a7ff272f1efeeebe6e5e0dcd3d2cfcec0bfbe6a687ff2f1eeebeae9e5e3dcd9d2cebfbee468557ff2f1ebeae9e8e5e4e3e2e1d9ba55037f,0xc072557fd372687fd3726762615f5e555450f2725f7f] 99 105 8388608 (.X [0xded068677fe16762615e5452e75e5452503f6769677fc0d0e7e169686766615e545040e9686652403f696a697fe969676661605e5c59545352504f4e403f726a7ff26be26a647f,0x433f3a5660567f5654433f6066607f605d5654433fe66669667f696a3e7f6a723e7fbe726b7ff26b647fd3cf62547f545e6a647fd4de6a697fded469617f546167617fd2cfce70547f7062d968547f635969687f62e1e0dc685e7fd468677f,0xe16a687f6368637fdc705e7fe3685e7fc573547f735c454443405e547f7370555452504f4e454443403f3ede5e675e7f5068627f7373447fc473537f7371443a5d537f737056534f4e4443403f3edd5d665d7fd671607f,0xd36a547fe06a687fde72697fcf6a507f4073407f40f37373457fdd625e7fe06a617f] 83 105 2147483648 (.S [0x5ce05c6061607f5ce15c6163617f61e35c6368637f4e4f4e7f4f504e7f4f4e6a507f714e3ad25253527f5354527f6161557f606a617fe3dc68597fd5615e7f5e6a557f68d9685c596a597fe1e060dedc5cd95352d0cf4fce4e6a547f,0xba524e7f524eba524e3a713a7fba713f7fbf714e7f713f3ace4e5c4e7f713a5c527f71524e3adc5c605c7f]) (.X [0x5e693e7f5e723e7fde72647fe9e45e547f6964ded0c06a547f] 83 84 2147483648 (.S [0x4eba4e3a713a7fba713f7fbf714e7f713f3ace713a4e524e7f714e3ad25253527f5354527f535255547f]) (.S [0x3adc3e5c5d5c7f715c4e433f3e3a5e5d7f715d5c524f4e4443403f3a5f5e7fd062547f715e5d5c524f4e4443403f3a705f7ff1df5fcfcec0bfba70557fd2c4c370547f403fd5f070625555547f,0x4e3a713a7fbf5e447fde5ebfba44437f5e5d564440c3d6c043433f7fdddcba713f7f5e5d5c56524443bf713f4e3f7f71403f3e3ace5d4e5c4e7f4352437f71433f3e3a525c71524e433f3edc5c527f,0xd6534f7fd6d3d2444f3a7f3f3ec05e3a404f407f625e44403f3a5d4f7fcfc05d4e7f5653ce5d3a7fba5d5c7f5e5d5c3f7fba56437fbe524e7fc0bfba5d437fddd24f4e3a7f5653524f4e4443403eba5d5c5653524f713a7f,0x5e67527f5e526a677fea67627feae762507fd0625e7fea6ae2d05e4f7f6a5e524f7fd26a537f675e534fd2eae7decf52523f7fbf523e7fd23e3a7f3abe523e3f3e7f6a5e4f3e403f7fcf62567fc05e447fc4403a7f62d6e25656537feae262534f7f]))) (.S [0x6b6872637fe872627f6f6e6be363e2615c4e72647f72eef1e3e1dcce6e6e6d7f72716361ef6f6f6d7f6e6e6a7fdc72657fe5726a7f716f6e5c4eedefe7e3e16d6d6a7f72f1efeeed6d68e5e3dcce6a647f,0xee6edcce68617fea6a61557fe1e368557fdc62547fd462617f615c5e547f54de5e615e7f6e6a64617f6f6e645e5cd555544e63617f62635c7f6f686762615e5554e36f6e6d6b6a68625c554e6364637f6f6e72637f,0xce6a5c7f4edc716a4e5c615c7f716f5c4e6e617f72716fe1dc5c4e6e687f715c4e6e6a7ff2efeae8e16e637f6f6e6d637f6f6e6d6be16a637f61674e7f61e76dce6767637f6d636a677fe3dc6a627f71e7e26a617fe16f687f,0x6872717ff1726b7ff26b647fe46b637fe8716f7ff1e86f617ff16b4e7f716b6a4e7f6b6a684e7ff16a5c7f]))))) (.S [0x4dd24d5253527f524d54537f53524d55547f5453524d70557fd555d454d353d252705f7ff05f5e7ff0df5e5d7ff0dfde5d5c7f705f5e5ddc5c5c4d7f5c55545352cddc4d4d3e7f5c4d713e7f])))))))))) (.S [0x171670077f715d5c53524d1e1d5f5e7f968755027f715e5d5c5453524d211e705f7f55545382f171eae8df5fde5edd5ddc5cae2ea121a0209f1f9e1e9b1b96168d8c870270027f,0x4d1e1d1c1b175c5d5c7f715c524d1e1d1c5e5d7f1818177ff1d2cebaaea1a09f981717167f714e3a2821201f1e1b181796f1d5d4d3d2ceaea8821616077f712e2821201f1e1b70077f,0x170d0c07f171713f7f71713e7fbe714d7f713ecd4d5c4d7fbf714e7f713f3a201f1e1d1c1b1716ce164e5c4e7f713a2e201f1e1d1c1b1716525c527f71524e4d3a2e201f1e1d1c1bdc715d5c7f,0xa1a09e9d1c1b7f72716a524e3a2e2821201f1e1d1c0d9bdf871b1b167f54535255077ff1a8a1a09e9b70167ff0df871f167fd4d316027f3a713a7f1e71727068623a21201f1e1d1c1bf1711e7f,0x4eba625856524e1b173a713a7ff0d555d454d353d252ce4eba3aa1a09f9687711e7f705554535216079ef1d5d4d3d2ceba1e1e1d7ff1d4d3d2ceba9e1d1c7ff2f1d3d2ceba1c1b7f,0xd5d4ae9f9b97968d8c8753527f706866625f5e5d5856555453160c07d2eae9e8e6e2d8d6a09f9b97968d8c52524e7fe2d858d656d2a09f9b974e3a7f4e3a585652ba3a167f,0x68625f58575554531b17160c071f201f7f727068625f58575554531f1c1b17160d0c0721207f727068625857555453201f1c1b17160d0c0771217ff0e8e2dfde5ed853527f,0x8c72097f726a18097f726a0d09986a2e0d181c187ff2201c7f722e20181f1c7ff27270e8e2625fd858d7575554532e2817168c071f1b7f8d201c7fd2665d7f726a686258571c1b18170d0c9f70201f7f,0x1f1b17d5f070deae9f9b978d8c875555547f8c2e1f7fd5d4d3ae1b167f8d2e187ff028167f96281f7fd758567f6a726a7f68625f547ff0e8e2df5fd8d5ae9f9b97968d8c8754537f5857d65656527feaa88d72097f,0xf2f0ead5d2ae918d0c077f726ad10d0c1b077f871b177f9f9b70177f8c2e177f7068665e54530c0797585554532e171b177f9f9b978d58577f075f55517f6a685f5ed11b170d0c70557fd870547f2ed5552e7f,0x54512e2897701b7fead2110d7f589b701f7f5211200d7fe2621f0c7ff0eae8e262d858d5d25220118c1f0d7feae88d1f0c7f6870557fe89f1f700c7feae8550c7faea81c0d7f2e28201f1c720d7ff2f0d5d2ae910d0c7f,0x6652eae6d26a6a687f5458177f5862547f585468627fd2526a117fd2916a6a1f7f6ae262d8d252681f7fead4d3d29f68557f5e545355177feae897551b7f55542e1b7f1b5f547f9b5f517f9b51287f9b281c7f1c2e287f2eae1c1b7f171b70557f,0x6ae96969667f69e6e9696666527fd266537f5368667fe8e653177f175e537f975e547f97541b7f666a697f69e66a69ea6a527f])) (.X [0xa19c928f0e0d7ff2f1cebfa1a09e9d92918f8e0d0c7f72715c524e433f21201f1e1d1c19181211100f0e0d0a098cf1dddcd2cec6c3bfa1a09f1b9291908a890c0c087f,0xf171cebf12117ff1cebfa19211107f891b087f714e3f2112119010100c7ff39d0f0e7ff3f1cebf0e0d7f] 71 72 2147483648 (.X [0xf3737169664f4d403f3b1e1d1c1b443e47447fc44773705d55534f4443403f3b02c77169554d433f3e39381e1d1c18094748477f71554d4744433f3e39381e1d49487f,0x17bb3b403b7fcfce713f7f716966605d5c391e1d1c1b3f3a433f7f7169663f3e3a391e1d1c1bc3664347437fddd373477f57c348447f9e9d9c56397fc3f3be60477f5e45173b44407ff1b9bfc3b856477f,0x4770097f9856387fbf60477f9b9c9d9e433a7f9b9c9d9e3a1e1d1c1bba3a3f3a7fc357487fc54f447f9b9c9d9e443b7f403b1e1d1c1bbb3b177f] 7 97 65536 (.S [0xc0734f7fd4c560537f734540cf5e4f5d4f7fe0ded4c573447f3fc473604453447f7345445d537fcfd35d73534f4544dd4f5d605d7f735d5c54534f4544e05c6061607f605c4f62617fe161e060dccf62087f,0x4f60457f4f61607fcf615e7f61decf5e5e547fe1ded44f457f4f73457fcf45407f60de54457f605e5473457fde5ed454cfc54573407fc0733f7fbf73447f734440bf733f4e3f7f733fce4e5c4e7f4edc5c605c7f]) (.X [0x8962087f] 63 64 536870912 (.S [0x5e5d5c705f7f5f5e5d5cf07070587ff07058577ff0d857567f7070557ff055547ff0d554537ff0d5d453527f705857d65656527f7056555453d2f0d652524e7f705c5652cef0dc4e4e3f7f705c4ebf3f403f7f40413f7f,0x4edc5c5d5c7f5d5e5c7f5d5c5f5e7f]) (.X [0xf0978242417ff0c242978241407f] 77 81 64 (.X [0xe9e6e0dddcd6d3d2cfcdc7c4c3be9e9d9c9b713f7f66605d56534f47441bbff1714d3f4e3f7f55545302524d7f9c9b9da7bebf4e713f3e271d1c1bce5ccd1d1c1b4e524e7f,0x9e52277fd2714e7f1e711e7f] 6 21 4 (.X [0x9853097f4770097fd309027f5570557f0370037f090270027f5354025570187f58575655545352514d47423e0302f07070077ff070555453d2524d3e820716077f] 1 2 256 (.S [0xc7c4c3be9e9d1c1b7f71524d433e1e1d1c9bd6d3d2c4c31b1b177fd6c7478818037fd6d3d29b188917037fe969e2dc56471c988970087f1b170883471b181709880370037ff0d3d203027f,0x53d252cdc747c444c343be711e7f56534d9ef171d6d3d2cdc7c4c3be1e1e1d7ff1d6d3d2cdc7c4c3be9e1d1c7f564718177f0962587f0970627fd6c71c087ff056471c9718087ff1d6d3d2cd1c1b7f,0xd453527ff1f0e9e6e05cd8d7d6d5d4d3c4be524d7fcf4e4d7f70605c585756555453524f4e44cde9e6e0dcc44d4d3e7fd670187f564717097f5c524e3e7f6966e0605c524e4d4443713e7fd6d3711e7f,0xddcf71447ff1e9e6ddc753447fc356477f69665d5756534fc4e9d7474444437ff1e9c3443e7f4443523e7fd8d770557ff055547ff0d554537f4f4f4e7ff1f0e9d85d5d5c7f5d58dcf1e95c5c4d7ff1f0e9d8d7d553527f,0xd3d24371567ff15d4f7ff1604d7ff160564d7ff157c356447ff166600956527f71cf5d4f534f7f66dd58574f56537f5d53524f4443d669524d89095657567f5658577f695d5756530970587ff1433e7f5d8953477f4f4f447f,0xe90966665d7f606652097f8966567f5d565271667f8960567fe6dd56524771607fe0715d7f69e6e0c771567ff171695d567f69666058564709dde9e6895d5d537f5d5371697ff1d85d537f69580957537fd357447fc457567fc456437f,0x8960477f095d477f895d587fdd58537f5d5369587fd869567f58e9d6696669e669667f]) (.S [0x3e9870077f704d3e181787d5d4d3d2cdbe980707027fc7be8218177fd2be9817167f17163e1b181796d2be9b1b18171616027f1b171608078247423e1b1817160270027f7058574d03027f,0x82524d7f7058575554535202cd874d4d3e7f3e714d7fcdbe711e7f4d9ef171cdbe1e1e1d7ff1cdbe9e1d1c7ff1cdbe9e9d1c1b7f714d3e1e1d1c9b1b1b167f1870477fd5d4d3d217027f873e187f555453524d70077f,0x8855027fd8d79817880270557f4217d1701708025155517f98978855077f5142d5f09897888707825555547ff0d8d5989788878254537ff0d8d7d5d49788878253527ff0d8d7d5d4d38707524d7f,0x858577f57545370587f9753477f539747087f8847187f585754534755177f9755427fd542027f55170251427f5857534755087fd8d7d5d4d3d1c7c217027f8247187fd5d351c7181708027f5857535147180270087f514255027f,0x9758547f9754537f5358177fd853087f081757537fd3531758577f])) (.S [0x4d4d3e7f5c524e4d4443713e7fd252cdc444c343be711e7f4d9ef171d2cdc4c3be1e1e1d7ff1d2cdc4c3be9e1d1c7ff1d2cdc4c3be9e9d1c1b7f71524d433e1e1d1c9b1b1b167f1b961616077f,0x5d5d537fdd53447f5d53c44444437fc4433e7ff05f5e7ff0df5e5d7ff0e4e3dfde5d5d5c7f705f5e5ddc5c5c4d7f4443523e7f7070557ff055547fd455537fd5d453527f5cd5d4d3c4be524d7fbe524e7f5c5554535244cddcc44d3e7f,0x560870587fd8d608037f08830370037f6461605857560803f070705f7fd6705d7fd665607ff070886464637f706408e36363607ff0e4d861607f706463615857e0e5e4e360605d7f706564636056ddd65d537f,0x5664607f5665647fd665577fd665607fe565e46460577f65605658577fd765647f575670647fe0d8d7d665647f5756e4f0e565d66464087f645658087fd764617f6170647f64e161605770587f])) (.S [0x5e5d5c534d3e39705f7fdf5f70557f715f5e5d5c5553f07070587ff07058577ff0d857567f705857d65656527fbf5c4e7ff055547ff0d554537ff0dfded5d4cd53527f705f5e56555453d2f05cd6cd52524e7f,0x3971397fdccdbeb939713f7ff1714e3f7f713e4d3e7f713f3e39cd4d5c4d7ff171cd3fbe3e395c4e7f714e4d3f3e39dc714d3e395c5d5c7f715c4d3e395e5d7fcdbe5e537f715d5c534d3e395f5e7fdf71707f,0x3e5c397fbe5c4e7f5cbe4e397f4e4d4ecd4d4d397f4d3eb95c4e4d3971397f4ebedc5cb93e713e7f])))) (.X [0x8a46087f9c461b7f8e460c7f0c7218081b49467ff29b988c8849487f] 14 113 7516192896 (.X [0x92720f7f] 1 84 65536 (.S [0x39f171713e7fbe714d7f71b9394d397f713e39cd4d524d7f71713f7fbf714e7f713f3a39ce713a394e524e7f714e4d3a39d2714d395253527f71524d3954537f7153524d3955547ff1d454d353d252cdb955027f,0x4eba4e3a713a7fce4eba3a713af171397f]) (.X [0x5f8355027f] 8 99 65536 (.S [0x405d605d7f735d4f40e06063607f605d534f4440f37373457f7373417fc173507f7341d0505e507fc573547f73455e547f73545045de73505e615e7f735e5063617f7361605e50e373606364637ff3e363e064097f,0x5dcfdd5d4f4f407f5d4f73407fcfc073447fc473537f73445d537f73534f4440dd734f605d7f]) (.X [0x964627f] 1 9 15872 (.X [] 82 83 536870912 (.S [0x3a71397f3a39f171713e7f71713f7f71ba3a4e3a7fbf714e7f713f3ace713a4e524e7fbe714d7f71b9394d397f713e39cd4d524d7f714e4d3ad2714d5253527f71524d54537f]) (.X [0xd85d547f4f55037f087070557ff08855547fcf55537fdd57537ff0ddd85857d555880354537f] 7 111 67108864 (.S [0x5c5e5d7f5d5c5f5e7f713f21201f1c181670077f71433f5f557f715e5d5c55433f705f7f715f5e5d5c21201f1e1c1b160c07f0f1dfdedddcd555c343bf3fa1a09f9b968782027070087f,0x1b1b167f714e3f211e1b19181796f1cebf1616077ff1c3bf70557f71211e1d1c1b0c0252437f71433a211e1d1c1b0c5c527f71524e4d433a211e1d1c1b0cdc714d1e1d1c1b0c5c5d5c7f,0xf1d2cec3bfbaa19e1d1c7ff2f1d2cec3bfbaa1a09e9d1c1b7ff1cebfa19e1919187ff1cebfa19e991818177ff1cebfa19e999817167f7271524e433f3a21201f1e1d1c199bf01b167f,0x713f3a21201f1e1d1c1b1918ce074e5c4e7ff28e8d8c8a89888771127f210c71437f70524e433f3a21201f12110702f171713e7fbe714d7f713ecd4d5c4d7f4371711e7ff1d2cec3bfba1e1d7f,0x3a713a7ff272f070baa121a0209f1f9e1e9d1d9c1c9b1b99199818921291118e0e8d0d8c0c8a0a890988088707713f7f7121201f1e1d1c1b191812110e0d0c0a074e3f7f,0x9e524e7ff28d8c8921117f70524e4319180a0802711e7f9e523a7f701f1e1c1b0d0c08070221207f727043201f1d1c1b9919110e0d0c0908070271217fd29e4e3a7f524ebad252ce4e1e713a7f,0x908070298700d0702181c187ff01b087f71f01e1b18871c087f1d1f0c7ff08887821c0c7f719b8c201c7ff2727020180c0807021f1c7f721d1c180d0c089f701d9b1b0c0807021f201f7f8271127f,0x8c210d7f8d211d7f211e198d1d0c7f1e8c1d0d7f1d21720d7ff21d0f7ff21d210f7ff28d210e7f8f21207f218f200e7f1e1d198f8e200c7f8c200d7f21201f0d7f9b71207f9e701b7fa19d8f0f8e8d72097f8972187f8218077f821872700d0a9818087f,0x871027f888271707f71021e087f8270187ff1701b7ff19b70197f70997170191e197f82180a7ff070990a88821e187f9e180d7f0d1f187f1f720d7f7002431e7f1e52437f19190c7ff0d2c343198a88821e0c7f431e210c7ff21f0d7f1f1e210d7f]) (.S [0x1770577f53524f4e55037f5857565370097f9f70047fd34f4e0370557f5857560403f0f171e2e1e0d858d757d656d5d353cf4fce4ec040bf3f9f1f9d1d9c1c9b9897898404837070087f,0x971f187f9718087f8818037ff1d6d3d2cfcec0bf9f1f9b1817037f719808037f1f1b17088371403f1f1b18170370037fc41c1b17090357537f71605d5653524d44433f1e1d58577f581d1c1b70577f,0x1b1b177f4e4d4f447ff1bf564f7f737144403f1e1d1c1bcf71441e1d1c1b174f534f7f71574f4d1e1d1c1b0956537f5d53524f44433fd67164524d433f1e1d1c1b095657567f616070587f,0x1cd2575256527f9e3a217f7171217ff171ba21207ff1baa1201f7f713a21209f1f1f1b7ff1d6d2cfcecdc4c3c0bfbe9e9d1c1b7f71524e4d433f3e1f1e1d1c9bf1d6d2cfcec4c3c0bf9f1b177f,0xd2714e7f895d577fbe524e7f1e711e7f564d3e1e1d1cf1c4c3c071713f7f73715c521e1d1c4e3f7f1eba3a4e3a7f737144433f3e3a1e1d1cce715c433a1e1d1c4e52714e4d3f3e3a1e1dd2524e7f,0xdcd656d2ce44403e713f7ff373d6d252cdc444c343c040bf3fbe711e7f56524d9ef3f171d6d2cdc4c3c0bfbe1e1e1d7ff3f1d6d2cdc4c3c0bfbe9e1d1c7f731e1d1c4f407f9e433a7f,0x4473447fe45d5d5c7f5ddc5c5c4d7f4443523e7f44434e3e7f57c30956527fc44e4d7fdd5d5cd7d6d3c4524d7f524d5d5c575653524e44cddddcc44d4d3e7f5d5c524e4d713e7f44433f3e7fc473407ff3403f7f73dd5d713f7f,0x8961587ff062617ff0e2d88961607f6489095d527f706462615857e0e48960605d7fd25d567f6460575609ddd7d6d2895d5d537fdd57447fc457567fdd53447f5d575653c44444437f574456447fc456437f4371567ff1c4433e7f,0x5664607fd664527fe452097fe0d6d264577f095d527fe45d57097f0961577f8961587f5862097f580970627f]))) (.S [0x1f1607f0f1dfdedddcc6c5c4c3a1a09f9d9c968e8c8808877070027f8755027f725f5e5d5c5546454443827271705e5d5c4645444321201f1d1c18160e0c08020a027f,0x8c8746027f431f5c527f711f4e3f7f713f1fce4e5c4e7f524e4d431fdc4d5c5d5c7fc672027f714645444321201f1d1c18160770077f5c4d5e5d7f5d5c4d5f5e7f5e5d5c4d70715f5e5d5c2120f0705f7f,0x871f167f1f074352437fc6c5c471713f7ff1a1a01818177f981d1c7f71711e7ff11e1d7f9d1e1c7ff2f1a1a09e9d1c1b7f727121201f1e1d1c099b1b1b167ff1a1a09817167f7121201f1b181796f11616077f8e46027f,0x9f3f3a7f433fba3a713a7f724645441f1c1b180d0c080721207f72464544201f1c1b180d0c080771217f724645443a21201f1c1b180d0c0807f171713e7fbe714d7f713ecd4d5c4d7f454455077f,0xf272890988081f1b7f721d1c1b180d0c09089f461d1b0c08071f201f7f0e0c70467ff070a09f878246457ff0c6a09f878245447ff0c6c59f878244437f704645440702c39f43433f7fc33f3a7f,0x1c18097ff08718087f72700e0c09080798461d0e0c0802181c187ff298201c7f7246201809021f1c7ff289871d0d7f1d1f0d7f1c18200e7f1d8e8d87200c7f208988871c0c7f071f1c7f201d1c188d871f0c7f081f1c7f,0x8d200c7f8c20187ff2200e7f18700c7f72201c0e7f720e461c7ff29c8e46077f4687f00718077ff21c981820077ff046200c077f720e0c1d077f9c8746187f871d0c7fc618027f1d1c0e0c8218077f8e8d8c72097ff2871d097ff21d871c097f8972187f,0x8d72207ff272200c7f])))) (.S [0xb1af732c7ff373b1af2c2b7f732cabf32b2b297ff3ab29267f732f2b29a6f3af26261d7ff3afa6261d0e7ff3b32c2a7ff3b3ac2a277f73332c2aa7f3b327271e7f1d720e7ff3b3a71e0f7f7333271e9d1d8e720f7f,0x3273317fb273337f73b33333317f733332b1f373b331312f7f733331af2f2f267fb333b2732c7f])))) (.X [0x7170efeeedebe7dbdad1d0cfcecdc2c1c0bfbebcbbb9adacabaaa9a8a7a6a5a4a3a2a1a09f1f9e9d9c1c9b1b189493929190108f8e8d0d8c0c08070909047f,0xa8a7a6a58d8c888783821818097f73714845444241403f3e3c3b3936333231302f2e2d2c2b2a292827262524232221201f1e1d1c1b1a1918171689f272f109047f,0x41403f3e2d2c2b2a292827262524232221201f1e1d1c1b0d0c98f3f2f1dad8d7d6d5d4d3d2d1d0cfcecdc8c5c4c1c0bfbeb6b3b2b1afaeadacabaaa918097f,0xd3d2d1d0cfcec5c4c0bfacabaaa99987829f1c187ff3f1ede5e4e3deddd5d4d3d2d0c5c4c1bbb2b1afacaaa3a094939291908a0d097f716d6a6851504f4e4d984d187f,0x5d5c53524f4e4443403f3b3a302c2b2a2927232221201d0e9ff3f0e2e1e0deddd7d4d3d0cfc4c0bb2eacab28a3a29d9b9796168e871f1f1c7ff3f1ded5d41c187f,0xddd4d3d2cec6c4c2bfbbbaafa69d99989621207ff3f1e1dedddcd7d4d3d2d0cec4c3bfbbbab0aaa7a3a19b989796201f7f535244404e3f2a2c29201f7271609f1f1c7f,0x23201110716e5d5c53524e443f3b3a322f2a272321201413121190f3e8e3e1deddd7d4d3d0c5c4c1bbb2a394938c878210100d7ff3f171eeebe4e2e1dfde21207f,0xf3f171eee8e4e3e2e1deddd5d3d2d0cec4c1bfbb8e8d8c878212117ff3f1e3e1dedddcd7d4d3d2d0cec5c4c1bfbbbaaaa7a3a194928c878211107f5253322f2a100d7f,0x2216097f92918c8f9d8e9764097f71261c1a1d721909077f73523f5c4e3a212a110e7f4f4e3f2a2c29e4e31f187ff365e2e1dfded8d7d5d4c58c72087f3e277129281f262e1c1d721909087f,0x2f2e087f4e3f2a20197f524e3f211e7fa99ba663187f2e28161f1d7fa395947171217f712728262e18177ff09b83829772097f918c9d8e9763097f525c4e433f2a201d7faaac9ea1a9a664187fe33c3b242316097f,0x6361605e5d53443b2c23a2ed22221f7f8ae41b177f9ba519187fbbba2a217f3b23211d7f272618167f14ea110d7f657208077f8b8a17097f1b0c0d0a7facaaa26a1c7fa323a222a01c187f2322201c7f4e3f2a28177f43302e087f,0x8e14127fea12117fe321207fe3201f7f1919097f3f2a28087f9b8c711c7faba263187f391e1c087f989c2b297fdadb70097f522f2e177fe48b1b187f5e535d732c221d7ff3edeae4e3e2e1e0dfdeddd3c6c4c223227fa32273a23b227f,0xed231f7f8b1b177f99281c7fe320187f992c227f94a364097f94926a0d7f41445354505d2c23130e7ff3eae4e3e2e1e0deddd5d3c4bb14137f736361605e5d54535044413b2c2314931313107fe58b0c0a7f8c65087f,0x9d54527f9c4f4e7f98403f7f9d44437f8d312f7f974d267f8e5e5c7f8d2c2a7f8f55527f8f52127f8e3b3a7fe8716a7f9e514e7fe42b187fea71127fea231c7f88211f7fcd705a7fe31b097faa6e3a7f] 78 80 536870912 (.S [0xf0d8d5d453527f705856555453d2f0d8d652524e7f705c585652cedc4e4e3f7f5c4e713f7f5c4e3ff17171397f71713e7f71b9394d397fbe714d7f713e39cdf0704d4e4d7f7158564d4e4f4e7f714e4d514f7f,0x5355547f545370557fd5d4d370587f58555453f070705f7ff05f5e7ff0df5e5d7ff0dfde5d5c7f705f5e5ddc5c5c4e7ff070d458577ff0d857567f705857d65656527f]) (.X [0x250302514f7f] 42 63 16384 (.S [0x1c26187f1c18a618261c29267f9c98291f7f261f1c182b297f29261f1c18ab1f1c182b402b7f]) (.X [0xa6a950407fa64f2b7fa9a6412b7f504f41a9a6402b7f] 63 65 536870912 (.S [0xd453527f70585756555453d2f0d8d7d652524e7f705c58575652cef0dc4e4e3f7f705c4e713f7f704e3ff17171397f71b9393e397fdc713a7fceba713e7ff13e713a39be4e3a3e3f3e7f3e403f7f3f3e42407f,0x52d6525657567f565258577f57565270587fd8d7d670557ff07055547f585756555452f070705f7fd455537ff05f5e7ff0df5e5d7ff0dfde5d5c7f705f5e5ddc5c5c4e7fd553527f]) (.X [0x4042257f] 23 78 32 (.S [0x2cab2b2b297fab29267f2c2c167f162d2c7f962d177f972d187fad9817167f2725401c7fa7a51c1b7f2b29a62626187f271c9b1b1b177f9b17027f1817962d2c1640167f1716332d7fad979633187f1b1718027f9c9640187f40332d2625024f187f,0x2bac2c2c2a7fac2a277f2c2aa727271c7f9c27257f27a59c2525187f]) (.X [] 26 112 16 (.S [0x73f270eb6be767e4e3e1e05f5edd5dd6d252d151ce4ecd4dc444c343beb9ac2ca929a828a727a626a59e9d9c999818978f0f8e0e8c0c8b8a8988831b711b7f,0x8a891d187f726b676461514e4d180f0e0a09711e7f73726b6463605d5c56524e4d44432c29282718170f0e0a0908711d7f7264631d1c190f0b099bdfdedd261b1b187ff3711b7f,0xe3e0d68a881d177f4e3e39271e0e097f6b4e3e3927091d0e7fdf291b7f2c2928271d197f715f5e5d5c52514e4443332c2b292802a62626187ff2dfdedd9c999789261b7ff2e4e3dddc991d187f,0xc343b9a89e9c998f721d7f8c6b0e7f726b64613e1e0f7ff2dfdd271b7f89391d7f671c0c2771277ff2f0e4e3dfdd1b087ff2e4e3e0dddcd6d2c4c33e39271b0f1d087fe0dddcd6d21e1d0a7ff2e41d177f,0x8371177f0f72617f67514e3e391e097f8f641e7f64d1cecdb98f721e7f514e1e197ff2e499891e187f0c72637f1c72707f9c8c721b7f64631d1b7f991e0a7f9b721c7ff3e464e363e060dd5ddc5cd656d252cecdc444721d7f,0xf2f1f0dfddd1cec4b3aca9a88988822727197f71514e2c2928272526197ff2f0dfdedddcd6b499898326177f726b633e8c0c0c0b7f89671b7f891b0b7f1b0c83710b7ff2e326998b898871177f,0x5f5d56d1cecd44a8a68c72277fe10f087ff27167dfddd6c43e39b4250f27087ff2f0dfddd6888227097fa571197f71f0dfdedddcd6d2514e3e27838226097f7051342928262502a727027f,0xcd0972397fb972717f606b4d7fe06b617febbe610f7febbe610c7f0c63617f0f64617f8f641b7f9b64637f1b0c71637f0967517f8967087fd6d5d4d3d28225037f514e3e282571037f67e3398371087f5f5e5d5c5652444372267f0c72617ff172277f,0x227267f3e714d7f514d3e037fa556277f834e3e7f833e087ff0d6d5d4d3d2c38225087f4d57037fcd573e7f5703613e7ff1e1d7d1ce833e097f4e3e39097f3e8939087fce564d7f575603604d7f7371605c52514e28034d724d7f39724e7f,0x26a5d5d4d3d2c3b3a82525037f73514e2826254d037ff0dfa65e5d7ff0dfdec583825d5d5c7f705f5e5d4502dca65c5c4d7fcea6a5564d7f73705c565203cd4d4d3e7f2828267fa534267f7033282527267f,0x27a82828257fb326037f4473447f5f5d442c277f1b27267ff0261c7f1c27267f1c1b71277f3373037f443303f373732d7f73ad2d2d2b7f73732c7ff3dfddc42c2b7f735d442d2cabf3dfad2b2b297fa92b267ff04e4d7f524d4328a528257f,0x8253527f705f575655545344330302d2a6a552524d7ff0261b7f5570557f0370037f585756555453524e433303f070705f7ff0a65f5e7f5c52444329267fc429277fdcd2c4c3a727285c52444329a829287f,0x2d652435657567f5658577f575670587fd8d7d670557f433370257f5d5c835d5cce4e43b333a6a50370037f700255257f70a555037f8355517f5125d5f0a583825555547ff0d5a5838254537ff0d5d4a58353527f,0x4556347fc58256337fd633257f56330243257fa543037fd6c4b3a5838243267f53454402dd5d5d037fb45d277f5d435c037f835c267f275f5d7fa75f267f5f5c564443330252267f5270267ff0524e7f704ec32656524e454333d656527f,0x43c44453447f535d447f4444347f3445447f45445d347fdd34027f0256347f563425027f]) (.X [0xf0524e4d979688711b7f] 96 98 1024 (.X [0xc09085e615e7f73f0706f6ee764e05fde5edd5d5c55545352504f4e45444341403f3c3b3332312f2e2d2c2b2a2924232221201f1816151412110987070263617f,0x3f3e36333231302f2e2c2b2a2927262502de73716f6e6b6968676462504f4e4d48413f3e3c3b362c2b2a292726252321201d1c1b1817151412110e0d615e7f,0x254457f737167635d484544413f36333231302f2e2c2b2a292726211d1c1b18175e547fb2abaac3cef3c4d2d3d0615e7f615e737055545352504f4e4d4845444341de5e547f,0xcf5f5e7fafb0b2b1f3c457547ff3c4b2b1acabd3d0635e7f94a4f3bbc5c4d0d3d462617f733b4e5245445c505d535461087f7367636157535236332c2b2927261c18110907040354457f,0x262524201c18d0505e507fa3a162247fcecd5f4f7fdddc625e7fd58261547f614445337fc8c673457fafb1ae615e7f180964615d7f69b1afae61077f4e52535461177f7018090763607f3f4e3b505e077ff1a3f3c1955f5e7f,0x7373457f7373417fe064617fb2b062337fb3ad62617f5f62413f7f6208ad61417fa0abacbf57507f73716361572d2c2b2a292625241812110e0d0907040302507371413f3c332d2c2b2a29d050417f,0x2c732c7fcf45407f4473447f48364073407ff2ed46a09d9c98918e8d8c890273237f457372716f6e6b6665605d5c56534f44403b32312f2c2b2a29262321201d191412110ef373407f,0xa9612f7faa622d7fac62617f97873f087f3f61087f8773417fac61327f9262147fa15f237fbf61437f4061087fc271417f82695e7fce62507fc061447f8269617f8769677f4f61177f2173467f555e5c7fd262547fb64f457fd55d547f41675e077f8767637f8744337fcf61537f] 8 24 8 (.S [0xdd5dd454d3c4b232b131732c7fac732b7f732cab2b2b297fab8e29267f312f2b29a62626197ff2e5e4e3dfddd3cec4b1af1d197f4e261d99f2e4e3dfddd3cec4b131af2fa6261d1919097f,0x8926197f5753442f1d7f1d0e09192f267f8e0e2f297f29261d0eaf575344261d190e092f312f7f2f261d190e09b1573132317f635e0954447f3273317f7263605e5d54530e73447ff272e363e060732c7f,0x960605d7f726564636261605609ddf2d6d2ce9d8e5d5d537fd3635e7ff2e3e0dedd9d8e53447ff2e5e4e3dfddd3cec40e097ff2f0e5e4e3e2e1e0dfddd8d7d6d34e0e881d097f09261d7f,0x5f615f7fd3635d7ff2f0dd9d8e8988876262617ff2f0e5e4ddd6d39d1d8e0e89888763607ff272f0e2dfdd9d8e89888761607f70646362615f0807e0f2e5e464e363dfd39d8e89605d7f,0x87076264627f70625f581d0988080772647ff2f0d2ce9d8e0e89888764637fce625d7f65e464e363625f585756720e7f72656463625f5857564e1d0e7f0e261d7fd2625d7f705f61567fd6615d7fd2ce63537f,0xe64077f5756580e7f09644e7f5f57650e7f6556630e7f08720e7fd75f587f4e1d0e64587f58ce4e9d8e8970647f5f4e0e62587fe49d1d8e0e8970087fdfd858d757ce9d8e898870627f4e1d0ee2f0705f524e1d0964627f,0x57d65656527f56d2d652524e7f4e62527fce62587f4e5758567f57564e70587fce581d7f584e5f1d7fd8d7d64e1d705f7f1ddff070d858d757d656ce9d5f5f0e7fdfce4e0e077f5fce07620e7fe20e087f08640e7fce4e70097f07644e7f]) (.X [0xf1f087821a197ff098978887831d097f713f3e302f2a292726211e19087f73f171f0d7443fbe3e3231b0302f2c2b2a29a7272621209e1e1d9a1a989788878483821919097f,0x873f087f8321197f8726197f87711a7ff09782981e197f] 8 13 8192 (.X [0x271e187f2c2a2723201d0d7ff098978d8c88821e097ff2f1e2d5cd97820f0e7ff2e2cda79897968d8c9e1d097ff2f16be2e1dfded7d5cd4dbe3ea727261e1d9b978f0f8884820e097f,0xd571427f404e3f71187fe2e1ded48771417f7370585756555453524e4d444241403f3e2a292827260402f18d8c71711e7ff1cd1e1d7ff088876b097f4d27261d177ff0d884838227187f4d3e1e187f,0x8c200d7f8d261d7f9c4d267fdee1260e7f9b9c27267ff2f0e2e1ded8d7d4c59c9b968d8c888784838226187f98261d7f3f713f7f2771277f2a712a7f4d3e6b0c7f8c876b087fe296271d7f1b17714e7f88f2270e7f0d0c713e7ff0df71427f,0x9671077fa7620f7f5283824d177f4d71177f974d0f7f4d52711b7fcd1b0e7f883e0e7f8c2a1d7f8c26097f] 7 97 65536 (.S [0x40cf4f5d4f7f4f73407fcfc073447fc473537f73445d537f73534f44dd734f5d605d7f735d4fe0736061607f5d615d7f73605d62617ff3e161e060dd62087f]) (.X [0xf012087f8e5f097f09625f7f97872a087ff0878221087fc2180e72687f2a30211262087ff28e89835f087ff2988e8368087fd8d5302a27262120191812110f0e0a0972627ff2685fb6a69998978e8a898362087f] 9 24 4 (.X [0x91570a7f0e61577f8e610a7ff1a09291680e7f0f62557fcd5f0e7feb685fcdbe620e7faaa7a6a092918f8e620a7f726462615720190a7f] 85 86 536870912 (.S [0x71684f4e4d3f27261e1c1b0d0cd25857035256527ff35d567ff373716858574f4d3f261c1b0d0c0356537f73705d53524f4e44403fd6737161524e4d3f261c180d5657567f,0xd7d6d3d2cd4dc4c0be3ea7a69e1e1c9808713f7f70626158575653454440bff1715c524d27261e1c183f4e3f7f71453f27261e1c1b1817ce5c575554451e1c4e524e7f,0xd09c9b974f4f4e7ff0d7d65554d0cf459b974e4d7f70615e5c58575655545352504f4e45cde8e2e1dedcc5988d8c4d4d3e7f6862615e5c4d1888713e7fbe453f7fe262e1dcd8713f7f,0x5d55dce8a75c5c4d7ff1f0e8e2e1ded8d7d5d4c5a69c9b98978d8c888353527ff1f0e8e2e1de5cd8d7d5d4d3cfc545a7a69c9b98978d8c83524d7ff1d2a698564d7ff0d74f4e7f,0x88711e7f5570557f7371585756555453514f45403f3603f070705f7ff05f5e7fd19c504f7fbf1b1756527ff3615d7ff0e8e2dfd5a798885e5d7ff0e8e2e1dfded5a75d5c7f5d5c706862615f5edc5c087f,0xcd5f1f0b69c9b978d8c88835555547ff3f0e8e2d8d5a69c9b98978d8c888354537f1b17524f7f62615e5854451c1b18170d082627267f279c71267f555e557ff1a7a654527ff09c9b97711e7f,0x5445403f9c1c8d0d0c70087f68621c1b170d08834f361c1b170370037ff1e8e2d8d7cdb6369c1c9b1b97178d0d8c0c8808830370557f1cd1701c515568511c1b0dd555517f,0xc5b68d62587f737168625756d454534d45361c0d70587f0c70567f8836037f978d261b7f71e2e1261c177ff1cfa6261c1b7f1c1b71261c0d9bcf1b1b177fd6cf9c1c9b17037ff1e868e25e58575670087f,0x370627f735e54534f454440a6c49826261c7fe2e1260d7f40711c7fa65e087f9c51507fd8d7714d7fd69c8840403f7f88261c7fd6714e7ff326187fd60d0c7f0d8c0c0c087f180de8e1ded7d6d4d36868627fe8d7d6d4d362587f,0x36261c18cf1c4f534f7f73575344711c7fd8d773567fc562547f9c70517f73e1de5ed6544f45444026187f711c58577f574456447f615657447f3618574f7ff36861cfc41c57537ff35758537ff358cf57537f8368627f6270367f,0x26981856447fd8c845b69c1c981873577f71401cc4615ed7575654534836264473447fe1ded858d7d444261c180873457fc8c545c4b68873407f08c07336261c18404f7340cf4f407f,0x624836a6269c1c98180861547fe8d4c5c4a62661537f6861265e537fd35e447fd41c1848447f44401c1873487f261c180858457f5873457f615e54447f5671177f3673407f4836a6269c981844407ff148c036a656447f,0x4854187f9c57457fd7c5b6831c087fd618177fe8d6830d087f1726187f561c970d26087f1c1854367fb6269c1c54087f54701c7f7036261c180862547fa6269c98180862457f6257261c180861457fc5a6269c9861447fe86861547f,0x8d68567fe88d56187f9856407f1848407f484036187f98361c7fd69868617fe80d037f031c0d7f3603571c7f9861547f]) (.X [0x232120161412070201f07070587f0458507fd0d409087f180857507fdbda70577f17086257547ff070d4d0b0acab9b88848358577ff2f0e8e2dfdbda5ad858d5ab9b98978c888404830357567f,0x82711a7f2770027fd472627f0770077ff1a7701a7fe1dddc70557f4d211a120270027ff3f1d0cdc1bca3a19a949270735f5e5d5c5554535250464542413c333231302f2e2c2af0705e7f] 1 111 262144 (.X [0x9492918d8c83810707027f7269623c2321201e1c1b1716151412110f0d0c09080782737150464542413c333231302f2e2c2a27262523201c1b181716810270027f,0xe10d077f91955f077ff2eb9d0d0c7f726b2a26201d1c180d8cde0c0c077f8f929455027f89889754027f18170726251b1817040387e969d5d0c6c5c2c1afaeacaaa5a3a1a09c9b9507027f,0x8773147fe11c167ff1a61c1b7f71302f261c189b1b1b167f2626187fcda7701e7ff0271e027f1e0f71027ff1b1afa7a618177ff1af2aa7a69817167f7116712a27262521201c1b1817961616027f9c721d7f9c1d0d7fde1c0c7f,0xcd550f7fd50f027ff071167f8773027f8273417f72d7d3d2d070547ff054087fdf20167ff15f157f] 6 111 32 (.S [0x52ce4e4e3f7f3f714e7fce4ebf3f713e7fbe714d7f713ecd4d524d7f4e4dd24d5253527f524d54537f53524d55547f5453524d70557fd55570077f]) (.X [0xa116077f026270627ff373544542413332b0302f2eaa2aa69c9b9884830270087ff3f2ebe25042c141ac2caaa625a323a121a0209c9b1b9896169492128d8c89888170077f,0x885e547f712a8221167f2e28a52525167fd018027f0470077fa146167fc5c2c1b3b109027ff3d5d4c5c2c172027fd417027ff37262c5c2c1b3b2b030afaeaa2a26181708027f545045424133310270097fc6a516077f,0xb046217fc6c221027fb0aa55127f464270217f2770027f581b70307ff1b0a70c702a7ff0832a087fd58c2a027f712112027f832a017f0201702a7f550270127fac70147fd58212077f413c50027f8250077ff1aa70167f04312c7f732c31187f988431097f985e087f,0xb055467faa55427faa42217faa423a7f3a46427f42ba46217f] 2 111 2097152 (.S [0x5ccedc5c4e4e3f7f5c4e713f7fce4ebf3f713e7fbe714d7f713ecd4d5c4d7f714e4d3fdc714d5c5d5c7f715c4d5e5d7f715d5c4d5f5e7f715e5d5c4d705f7fdf5f70037f]) (.X [0xac5a2b7f2b5b2bdb5b5b5a7faaa7a604037fdbacab5a587f725b5a3070587fd82726070470037f] 6 64 56 (.S [0x4241027f898842077fbcb350027f0209453c7f898233087f02646145417f02640945427ff2e4e14233898245087ff2e4898845037f8345417ff2e98d41087ff2e4e242077f7264c50d61417ff2e9e4e3e2e1428d888341077f,0x6a726a7f6a690d087f4108720d7fc172457ff245097fea8d72647ff2728d64637f72640de36363417f417264637ff2c164427ff2e442097f454233097f3350097f89503c7ff2e48942087f7264090862427fc262417fe242027fe4e341087fc163617fe241027f,0x8ea886a6a697f6ae9886969417fe9410d7f]) (.X [0xb262467f6a625a422c7fac42237f6d6a64b246237fc6c2322c23027f1470557f4642b2ac0270237f231473707ff073087f2346427fede8d573467ff29189888445077ff2d514077fc68223077ff2d5c623148873077f734598898441077f,0x5a0d702c7fac70327ff032087f3262087fc170457ff045087f8832027f8d2c027f] 103 109 15360 (.X [0x20625f7faa62557faa55307f3058557fd830087fd888301b7fe22a0c7f9b30207ff0e2d79b97200c7f2a20110c7f625f570c68117f686e117f] 23 64 245760 (.X [0x9c842a0d7f6a646d237f6d73237f712a231c7fedeae49c230d7f6462683b7f2a232c0d7f8427187faa72217f1c0472717ff16a6455aa72147fed3b73687f71e8d52a211473727feae2da278d842c187ff2ede82c73187f73578941187f,0xae2f0d76262547fd470587f625872547fd75f457f5fd7d472457fa057187fa08e57177f9757547f9754097ff28445097f544541097fac625a7faa64237faa623b7f3b64627f2a272c047fbbaaa364147f146a647facaa946a237f6a6455147f5573147feae42a0d7f,0x20625f7faa72647f2a6a647faa6a2c7fac6a627faa64627f110472577f2c2a2070627ff2640a7f8a64627f11626a642a2011e262577f] 86 94 100663296 (.S [0x9c29267f1c2a267f2a29201c7f9c200d7f8d20117f11720d7f91722a7f292a1c7f722926201c11712a7faaa9a09171277f2011a7f12727267ff1aaa726047f8426197f26190e047f0e57047f8e57207f9172457f7211840457457f91725f7ff24520115f577f]) (.S [0x55705f7fd570577ff070555f577f])) (.S [0xa92a287f712b2a292726a82828257f252e287fa52e077f2f2f2e7faf2fa5872e087f2e61087f87882e1c7fae0807611c7f1c70617f706108075e1c7f9c5e187f985e507f9850097f8950047f8450417f8950247f8924187f1c70077f9c70187f705e50248441187f,0x3173327fb232b131732c7ff3732c2b7f732cab2b2b287f73322cb131312f7fab28267f31af2f2f267f2f2b28a6282627267f282671277fa8a7a6712a7ff171a62a297f])) (.S [0x2a2a1c7fa69c982a0c7ff06b217f8c2a207f9b2f207fa16b207f6b1b0c68207f9c2a207febe89c200d7faa6a117f9b200c7f8d20117f1268627faaa1a06b117f2a20100c7f10680c7f6b6a92900d68117f2a126e627f916b6a7f2a116e6a7feae2201211106e687f,0xb232b131732c7f8718027f312f0226187ff373b12c2b7f732cab2b2b297fab29267f312f2b2902a618022627267f26180271277fa7a698712a7faa716a7f2a6b6a7faa6b627f6b2a70627ff062127f92702c7ff02c2a7f2c2a702caa2a127f,0x31af2f2f1b7f9b1b2f077f9b1b872f087f9b8808872f187f18312f7f2f18b13132317f3273317f]))))) (.S [0x5ccedc5c4e4e3f7f5c4e713f7fce4ebf3f713e7fbe714d7f713ecd4d5c4d7f714e4d3fdc714d5c5d5c7f715c4d5e5d7f715d5c4d5f5e7f715e5d5c4d705f7fdf5fcd70027f]))) (.S [0x262f097f89092f297f2926af26092f312f7f2931097f2f292609b1093132317f310973327fb232b13189732c7f09acf373b12c2c2b7f732cab2b2b297fb1ab29267f312f2b29a6892626197f2699a619190a7f]))) (.S [0xdfdeddd4d3c4c1bbab110e7ff373f2ef6fee6ee5e4e3dfde5edddcd4d3d2ce4ec4c141bf3fbb3bb1af2cab2baa2aa929262322a121a0201d9414921291110e097f,0xe320097febe5e3200e7fa9a69f721d7f735e2c261d187fa02b227f61a0221d7f99261d7ff3f2efeee5e4e3e2e1e0dfdedddcd4d3d2cec4bfbbb1afacaba9a3a2a01c99981d097ff3f2f0e4e361110e7f,0xd3c5c1b1acaba5878329267feb2f267f736f6e5f5e5d5c54534e45413f312f2c2b2a292107a6e32626187fe526197ff0871c097feee5e32b207faba9a6640e7ff3dfdeddd3c4bba3201d7fe520097f,0xe0dddcd4d3c5c4c1b1afaea92c2c2b7f736361605e5d5c54534e45443f2c2aabf0e2e1dfded4cec5c1bfaeaaa58887832b2b297fee2c297ff3f0e3e2e1e0dfdeddd429267f,0x70eee5e464e363e262e161e0dddcd454d3c545c4b232b131afaea99897178988088303732c7f726e656462605d5c23181714120908acf373eee5e4e3e2e12c2b7f,0xdcbba3a1a09d9492918e8c89888753447f72706f6e6b68676665636261605e5d5c531412110e0c080773447ff272f070e868e7e464e3e262e1df5fded473457ff2f0732c7f,0x920c615d7f72706b686766656463626160180c0908ddf2eeebe8e7e6d2cebfbbacaaa9a6a3a1a09d9492918e8c5d5d537ff2f0efeeebe8e7e6e5e3e2e1e0dedd53447f,0x80703e0f3f2eeebe8e7e5e464e363dfdcd3d2b2b1afaca6a39d9818948e8c890960605d7f6362d2ce0908075e537ff3ee6867dcd3d2cebfbbb2acaaa9a3a194615d7f,0xdddcd3d2cebfbbb2b1afacaaa9a3a19f9d97948e8c898887836262617ff272f0eeebe8e2dfdddcb1afa99f978c89888761607f6160706867646362615f170ce060037f,0x6564ce625e7f727064636261603b23147f535262077fdc68617ff3d3b2b1635d7fdc675d7fdd67607f727064636261605d14122c237fa9732b7f5f615f7f7063615d7f735f5e5d5c53524e3f3b62087ff3f2f0de62617f,0xdf147272647ff3f2f0b2b1afaaa9a69f9d94918e8c89888764637ff3f2f0e4e2d2b2b1afa929a6269f1f9d1d98948e0e8c89888763607f63d20960537fe365607f8c73627fd2705d7fde72627f,0xc090807033132317f64625f312e18170d0c0908070373327f07615e7fdc6868677f6b655d5c5352312f2a2112f2e872726a7ff26a697fe867667f726ae96969667f696867e666665d7f0e645f7f5f9f641d7f,0x201d110e0d0caf73726f6b65646362615f5e5d5453a6269d1d18170e0d0c0908072f312f7f726b65642f2e29261d180e0d09b1646362615f5e542e18170d32317f,0xf2f0e5e3dfdedddcd3298326097ff2f0e5e3dfdedddc8988878326187f72706f6e6b65e464635f5e5d5c5331211d98180e0d0c0908072f6f6e6b4e3f292621af2f267f,0x5c4e2b250e0c07261d7f5373207faa412c7f700726217f735453522f1d7ff22f187f5d5331267f1d08ae731d2e312e7f26725f7ff2e4e2888329097fa09173297f73625e549d080331297f72646231201d110e082f297f,0x5c530d6572657fe565e464e363625f5e5ddc5c54d35352aaa192918d720e7f72706f6e6b656463625f5e5d5c5453524e3f3b2b25201f1c071d0e7f706f6e6b5f5e5d261d7f,0x2f2a29211f14076264627f5c12110e64087f2f2a29211f1d12118872647f706f68625f8e0c080765647ff07062260e8808870765637f70686463625f5e0d0c0807e568e3635e72657f,0xbfbbafaaa9a19f9407620e7fe2ddd24e413f3b2b292625211d1412830e087f705f4eaf62077f6f5c68647f645ce8efe46868627f6f6e6b684e3f3b2a29211f140ee2706f6e5f64627f,0xc0e077f616e2f7f115d5c7fa0915d0e7ff0e3a991520e7f5e5453efe4ded4d36f6f6e7fefe4e1dedddcd4d3af6e6b7ff2f0efeee5e4e1dedddcd4d3afaaa16b627f70efeeeb635f5e5d5452620e7f,0xf0d4cebfafaba1a091835f5f0e7f626f547f6462d46f5e7f2a216b537f6be2ded46f537f72706f26206b537f5cd3536b657fa05c117fde0d077fdfded4ce4e413f3b2b2a2625211f1d1c1412110d0e077f,0x803705f7f413f2b2503f0df5352cec1bfbbab2b2aa626a525a1211f9d1d1c979414920c8883037070077ff07054ce413f2f2a120311077f705e5407035f2b2011df5f117f,0x910c0c087f5fcec1bfbb3bab2ba929a6a5a19d9492918c08037f625f3b211d171412110c0883624e413f3b2b2625211d171412110370037fbb621f7fdece0c077fe21f077f871f1c7f5f70177f,0x5252117f614e085e127f735452cebbaba9a1a092085e117fcea6a5a19291885e0c7f0c645e7f655c8c641d7f73e5e4dc3b2e1d087f0d655e7f655e0e0d7fe5a68e0d0c7f65644e26211d0e0d8cce4ea1920c087f,0x85e3b7f3b625e7fbb62147fe214087f1461087fceaaa3a19461127fe14e413f3b1412087fd372637f5d6e217fdd6e5c7f5f5e5ddceea05c5c1d7f1d655c7fe363e1dedcd4888753527f73541211087f62615e545307d21152087f,0x545e2b7fbfabaaa954417f415e547fc1aba95e257fdec1aba925087ff2e3ded34e413f2b2526087f544e5e217f54aa53217f215d547f545361217fa161237fa3615d7fa35d207fdddfded321207f5f5e5d535c207fa65e0d7f88413b7fa1a05e3b7f,0x35f3f7fcebf3f5f217f2f170703623f7fdf4e3f21077f4e072a217fbf07622a7f6221542a7fbfaa54297fce612a7f615407532a7faa53267f2663537f63535e267f635372267fbfaa62297fa962527f6254525e297fbfaaa9542b7fcebf5f2b7fab5f5e7f,0x88732e7f732e54087f8854177f97542f7fd4af17077f542f073f177f973f037f2f074e3f7f3f2fce2f4e5f4e7f4e612f7fe14e087f4e973f087f17085f3f7f]))) (.X [0x86b726b7f6b261d0e087f0e72087f6b72736b6a69261d0ef2e27272647f7272657f8864637f72e56565637fe4e269637fe40872637f6a7263726b6a65646208e3f2eb69e5e26363617f] 7 113 2048 (.S [0x61e969616a697f6969627f69e16a627f6272697fe269647f6472697f696261726a7fea6ae969e464e2e172087f]) (.S [0x7373457ff3afa61d0e7f732f261d720e7ff37372647f73726b647fe46b637fc573547f73455e547f735445de5e675e7ff30e087f5ee75e6769677f675ee9696b697f696463eb7369636b726b7ff3eb6bafa6269d1d8e0e72087f,0x2bad2b2d732d7f2d2bf37373327ff332317f7332b1f37331312f7f7331af2f2f267f73732c7ff32c2b7f732d2cabf3ad2b2b297ff3adab29267f732f2d2b29a6f3af26261d7f])))))))))) (.X [0x197f3f1d8d6d5d4d3d2d1d0cfcecdc949c848c747c6c5c4c3c2c1c0bfbeb636b535b434b3b2b1afaeadacabaaa9a8a7a6a51a19188c8785848382811717087f,0x87858483821b1b177f3b404123423c2b3d24251b1772716e6d51504f4e4d4241403f3e3d3c3b2d2c2b2a2928272625242321201f1e1d1c1b1211100d0c9717087f,0x1f1e1d1c1a181211100f0e0d0a0905049bf3f1eeede0dfdeddd6d5d4d3d2cec7c4c3c0bfbcbbb5b4b2b1aeacabaaa9a8a4a1a09f9a98969291908a891b177f,0xebe6e0ddd6d3d2cecdc7c4c3c0bfbeb9b5b4b2b1abaaa9a7a6a5a1a09e9d9a96928f8a1c1b7f1c1b72716e6d6b6a524e4d433f3e392e2a2928272621209b1b177f,0xd3d2cecdccc7c5c4c3c0bfbeb9a6a59998971e1d7ff3f1e9e7e6e3e0deddd9d7d6d3d2cecdc7c5c4c3c0bfbeb9b7b6b5aaa7a5a19e9a9897928f1d1c7ff2f1ee1c1b7f,0x3f3e3c3b32312e2d2c2b2a29282726201f1a19160f0d090706040201a5e5e4e29a9996892525177ff3f1ebeae9e8e7e6e5e4e3e0dfdedddbdad9d8d7d6d51e1d7f,0x2828257f494735341a170c7fe9e7e6a18f261e7f43443f322928250c7fe2e1e0201f0d881c177f73716e6b6a65645f5e5d5c5b5a5554535251504f4e4d4c4b464443424140a540257f,0xd2d0cfcec8c7c5c4c3c1c0bfb6b5b2b0aeacaaa79e928f29287f72716e66605d5c53524f4e474443403f35343231302f2c2b2a292726211e120fa8e8e7e628257f,0x27262321209fe7e68c1f1f1b7ff3f1eeedeae8e6e4e3e2e1dfdedcd8d7d5d4d3d2d1d0cfcec9c8c7c6c5c4c3c2c1c0bfafaea62a297ff3f1e6e3e1dedcd7d4d329287f,0x9da462177ff3f171ede9e8e7e6e3d7d2c4c3c0bf21207ff3f1e9e7e6e3e1ded7d4d2cec4c3c1c0bfadaa201f7fa01f716e665d53524e4443403f3532312c2b2a299f211f7f,0x908050403f17171217f98291f7f0317167f71712a7f97211d7f1a1918077f8718087f18a598251b7fa09f61177f454443277f443029267f6b6a391a7f21201b0c7f9f9071217f3e391e1a7f201f1d17087f433f4e2a277f402d2c2a267fa09f62177f,0xaf2fae2e9d9c9b9a999897a7711e7f1e7172706b6a696867666564636261605b5a5857564d4c4b4948473e36353427261e1d1c1a1918170f0e0d0c0b0af171277f,0x66656463605f5e5d5b5a595857565553524e4d2c2b2a292826259a108f0f0e0d0c8b0b0a08070504030201271e7ff373ccc7c545c444c343beb5b232b030711e7f,0x72706a686564625f5a58554c4b4946342eadacab2baaa929a828a626a5251f1d1c1b191817160e0d0c0a09080703810171277f72706bea6ae969e868e767271e7f,0x706a6866646362615f5e58575554535150cf4fce4948474645444241c040bf36353332312d2cab2ba9a81e1d1c1b1a18170f0e0d0c0a080703028101712a7f,0x9e9b9897908f8d88878382812c2c2a7f72706a696867646362615f5e5a585755544b4948464536332e2d28251f1c1b1817160f0d0c0b090807032627267f7372712a7f,0x71706b6a6968676664605f5e5d58575653524e4d47454443403f3e2c2a25211d1c1b1e0f7ff3f2f0ede4e3e2dfded8d7d5d4d1d0c6c5c2c1bfb6b3ada5a12c2a7f,0x8a8988271d7feae9e8e7e4e3e2e1dfde34312b299b9897968d8c898887261c7ff2f0dbdad8d7d6d555d353d252cd2b288e8d8c8b8a8887858482020129711e7f73721e0f7f,0x412d736d6463625f585755544846454241403c3badf0ede4e2dfd8d5c6c2c0bba8a59f97949088812d2d2c7ff2eae8e5e4e2df3736352a9c9b9998978e8d8c271d7f,0xf0eb6bea6ae969e868e767e666e5e4e3e2e1e0dfdedddc4e9e9c8f8e0e8d0d8c0c8b88874d4d3e7f73706261605d5c585753170b084d0f713e7f6357544645422d2c7f,0xd3d1d0cfc4c2c1c08c888783814ed64e4d7f625d580b535752564d706564636261605f5e5d5c5b5a5857565554535251504f4e44434241400b08070301cd4d3e7f,0xa8a588878381504f7f73cdd5e1ddd8e4d3dbe5d7dae3dcd2d67317714d7ff0eae3e2e1dfded8d7d5d4d1d0c2a5888783814f4f4e7ff0e8e6e2e1e0dfdeddd8d7d5d44e4d7f,0xe9120f7f5c52408e732a277f53576352564d267f01402b732d2a217f54586465575c52564d277f8cf2e68de7e98a8e211e7f73454443403f3029710f7ff2f0aca8a5888783815151507ff2f0d1504f7f,0x8d291c7f298a2b2a1d7fc0bb73732d7f175652713e7fb6b52b29277facaaf1ada762177f7127261b177fb42d8f28267fe4e3e5f2231e7f1e2c2a2d17087f3e2971271c187f9c8e8d8c4d0f7f403c3b412d257fe8e7f2e6120f7f,0x83828153527f73706867666261605f5e5d58575655545346454440353433323117160c0807030201d2a552524d7ff3974f4e7ff3974e4d7f01422d247fb3a8412d7f3e712717087ff2ea291c7f,0xe5e4e2dfddd8d5c6b1aeaba8a6a59f9c9b999897968d898887858483828154537ff3f0eae9e7e4e3e2e1dfdedcd8d7d5d4c6c5aea59b9897968d8988878453527f,0xc6d85d547f5546012c237fc483c55c537fc6c27070557fc6b1ae8584835e557ff2f0deddb3b2b1aeacaba9a8a7a6a5a4a3a09f9b999897968d898887858483828155547ff2f0ebea54537f,0x97179616908e8d8c8a8909880887075e5e5d7ff3e9e7c2c1a58d5dde5d5c7f737068676261605e5d424140dca55c5c4d7fa3a402017feb8a291d7f36352c217f97ad3f2a7f173f713f7faaa968257f,0x3f0bd05040370705f7ff2f0b3b2b1aeacaba9a8a7a6a5a4a3a09f9c9b9796908f8d8c88878584835f5f5e7ff2f070ebeae5e464636261df5fc2aba8a6a59f9c9b5e5d7f,0xc672707ff1cebe704d7f6d5c035f7072716b6a6967666564636261605b5a5857564d4c4b4948473e3635342726251e1d1c1b1a1918170f0e0d0c0a0908060504f070037f,0xab2e297fab732c7f9751507f97504f7f0f71287f1a71257f8f291e7faba864267f124e70037f211267577f5f554d277f3f212917087f8883210c7f646527267f402a250c7f342f260d7fe4f22b1c7f333230267f8d8c3e0f7fe2e1e08828177f292826177f1272707f,0xa652297fe129177fab65277fa7542d7fea311c7f1266567fa6544d7f3fada4552d7f5f720f7ff0e8211e7fe8211b7fa746437ff1603e7fa74f3f7fa144407f33413c7fa446427f94412c7fbe61577fbe60567fe52b1d7f0e4d3e7f5870587f99711d7f8e35277f9626257f825f557fdd57537fbe5c527f,0xa65f277fac64637fac622d7f1268587f98403e7f7071277f8321017fa1572a7fa645447f2169637fc272517fa653527f] 2 111 262144 (.X [0x1c1a19181211100f0e0d0c0a0908078373555352514f494846454440363534333231302e2c2b2a29282726a52521201f1e1d1c1b1a1918171682810370037f,0xdfd8d6d2ce9291908a878582810c0c087ff272edebeae9e8e6dad8d7d6d1cfce9291908f8e8d8c858408037f0803726d6b6a696866656462615f21201f1e1d8303017f,0xb5b2aaa7a1a09e9d9a8f8a8785818e830d0c7f3e711e2726201c1d0d100e0c72716b6a4d433f3e2928272621201f1e1d1c1a1211100f0e0d0a058ce2e1e00c087f,0xeae9e6e4deddd8d7d6d3d2cecdc7c5c4c3c0bfbe8a850f0e7ff1e9e6ddd7d6d3d2cecdc7c5c4c3c0bfbea19e9a8f0e0d7ff2f1ebe6e0d6d2cecdc7c4c3c0bfbe0d0c7f,0x8d988756037f3e6b4d0f0b7f8782810e0c7f25181b1703027f6d6b6a69e2e00f0d087fa09d9f8e9c8a8d988757037f8fa09d9e9f8e9c8d89988758037f6a201f1e1d1c1211100f0e0c037feb0f0e7f,0x1e0d047f888a211e7f8a851e0e7f87820f0e7fe9e8dcd8d7d6d2cebf8d8812117fe9e1dcd7d6d2cebf928d8811107f72716e605c56524e3f312a292321201e14121190e810100c7f181703017f,0x883f3e7fd812037fe8120c7f8271257f8b403e7f8272087f8a710e7fe111087f881f1c7f89270d7f8219177fe010087ff207037fe00f0e7fe00e0d7f0270027f292826087f6b6a0f067f841d0d7f] 7 111 32 (.S [0x4d433f3e5657567f737162dd5d56d353524e4d44433f3e58577f73716967665d575653524e4d44433f3e70587ff3f1e9d858d757d656d353d252c444c343bf3fbe3e70087f,0x696766626160584e4dc3bf3f3e56527fddd258537ff369676361d2c457537ff3737169676658574f4e3f3e56537f735d5453524f4e44433fd67169676463626154d2524e57567f,0x61ddd6d3d2c4c3713f7f615d534440bff171523f4e3f7fc0604e7fbe60567f735d4443523e7ff1bf564e7f665756437f5d535244434e3e7fe9e7e65d524d7f714443403f3ece605d44434e524e7f737156527f,0x5d57565373447fe3e1e0ddc473407f7363615d4f407f7340cf63615d4f534f7f676157527f696371447fdd71527fe673447ff3f1e9e7e6e3e144437ff3f1e9e7e6e1d7c444433e7f43713e7fd2714e7fe3e1403f7f3f71637f,0x3eddf1e9e7e6d6d2be5d5d537fe9e7e6e3e1e0dd53447fbe534e7f4e713e7f6967636157447fc457437f57c456437f6967666463626160ddce3e71527fe0d3d2433e71567ff157c356447f69676663616073447f,0x6967e363d6d4d261537f636160537fd3be60527f4d5d567fd867667f6758e6d866665d7f4d3e715d7ff169e767e6666463626160cdbe5d527ff171d2cdbe5d567f615d69676664636261605856dd5d537f,0xd8d7d6d26969677fd8675d7fdd58537fe9dd58d267537f5371677ff1e767533e7f3e60537f5371697fd371447ff1443e7fe967605344563e7f3e5d567fe969e76756547f69675661547fd262617fe9d6d26464637f64e3d6d26363617fe961537f,0x56644d7f564de4cd6464627fe2d664527f646258527fd262577f64585769527fd8d7d26958e969567f]) (.X [0x3c3b3332312f2ead2dac2cab2baa2aa929a828a727a626a525a424a323a121a0209f1f9e1e1d9c1c9b1b9a9998979616921291908f8e8d8c8a89878170087f,0x8771257f975f087f0770077f26251c1b08077f5e5d55545170177f73716d5f5e5d5553514f4e4645444241403f3d70087f] 1 6 2097152 (.X [0x444241403f3d3c3b2c2b2a2928252423201f1b018273727162615f4645444241403f3d3c3b3332312e2c2b2a2928252423201f1b191817160908810207027f,0xaead2dac2cab2baa2aa929a828272625a42423201f1b191817960d090887050403810170557ff3f0968755027f5502737271706e62615f58575554535246458202017f,0x4241403f2c2b292826251c1b1711100e0d0c08030770077f181791908e8d8c08070370017ff3f1716e6b6ad4d3d2d151cf4fc6c5c4c242c141c040bf3fb3b2b170557f,0xaba9a8a59008077ff097882d017f72514241402d2c282524181781720107017f545346454455077f73555453514f4645444241403f3332312e2c2b29282625038773514f70077f,0xa4a3a09f191817960908027f53514f0255087f8124027fe5e4e2dfdedd41409a99989689888725177f72d1c2c1c0a8a5a4188717017ff3d3d1cfc6c5c4c2c1c0bfb3b2b1aeac08077f,0x970257ff0dbdad8d7d6d5d2402a292826201f1c1b868425037ff08328017ff297968954027ff08316087f2516111007037ff3726261c6c5c4c2c1c0bfbdbcbbb3b2b1aeacabaaa9a808027f,0xa09f9c91908f8e8d0908070504701b7ff3c6c5c4b2b1ae03027ff3f15857c6c5c4c1c0bfbcbbb2b1aeabaaa5a09f9b170370027ff024017ff2f09997848333027f090504701b7f9b70257f,0xc6c5c417027f871c087f271c26087f554616080770267f5b5a58575655524c4b4948474644c1c0bfbebcbbadabaaa8a7a6090870257f89551b7ff1eeedebea55bfbebcbba8a7a6a4701b7f,0xbbadacabaaa8a4a3a09f9789848346087feaa7a6978d898846257febea46a7a69998978d55257ff3f25f027f8440257f9751087f8718177fe2dfdedd41403c3b25087f585249700c7fe5e425097f5546700d7f,0x2a2928050403dff0edebeae8e6d8d1cfcec2c0bfadacabaaa9a8a7a6a5a4a3a09f9c9b97908d8c8584835f5f087ff3f2f0e5e4e25fdad851c242c1c0bd3d46087f,0x2c2a282517d1515f517f24201fbd623d423d7f72625e5d3d24201f1746427fe29751087ff3c5c4b3b2b1ae70467f735855545352514f4e4645444342403f3332312e2d2c2bdf5f2b7f,0xe4e25453523332312e2d2c2b2a28272623201f1655467f73726564625e5d464544433332312e2d2c2b2a28262423201f05045f557f65646227265f547f5f514241d151177f,0xa8a4a09f62427fe242177f726564625b5a1909050455457febea5345443332319c168d075f267f261c25167fa7a6165f257febeae8e69c8d5f1b7ff35f467f4544414046177fc162517ff25e557ff373f2e555467f,0xc4c3b2b162557ff2982c017f9c8d54077fa4a09f623d7fe23d087fd4d3c4b2b11c167f16261c7f734544333246047f2c2a282551427fad64467f1c0e0d26077f9831027ff3c4c0b2b1aeada8a09f58467fcfcec1acaa62427f,0xe454467f53443255187f9840257f88201f7f170803701f7f534432315f1c7ff3c5c4c3b2b1acaa62467febea8d55267fa862427f090570457fd3c4c0b218077ff3c5c4c05a467f53443255097fd216027fe4da8973557ff3d4d3d262557f,0x8320087f72645a584b4946407fc464557ff0eae4cb403b2a898373467fae70467f0824237f170870247ff3ded4d3cfc4c0b2b16a5f7fc66a557febea550d7f5e5553464544325f0d7f972a287f8829287f17080370287fe554467f,0x9933277fa732267f08312b7fc50e077f080370317fb170467f0946447f655b62457fac72427f032e297f0803702e7f8932087f17332d7f322a33037f322d33087fb217080370337f727046337fd372027f45335f277fc5c4bbb2b1acaba364467ff25d557fd364547f,0x998a31187fe4e39831267f45a633197f875f167f5f52464544310796031670167f70454446167fd3c571447ff144277f998a73717ff1544f45409a998f8b8a8673277f73f2f1449e9a99988b8a8932277fb24b467f,0x3332047f73444032067f73e35e5d5453cb45448b8a86858432097ff2eae4e354534544402d2c9c988d8932267f8b8a731a7f7344321a7fe3a69a8b8a8532197f733231197fe5e3534440322c31187f,0x656364317f53444032187f65646372237fe4e32d267fe5e3310a7f735e534431320a7f735453454440320b7f644cc0aba3722c7ff2321c7ff2e454cc45988d2c267f73545345444032057ff233047f735345444032047f,0xcb73647f8573197fd46b657fc05b4c7f5a4b63407fde6b6a7fdbe5402b7f655b642b7f6249462a7f655b722b7fc0bb65237fc0632d7fc063237f656364237fc04c2c7f2d64637ff34cc0bbadaba3642c7f5b0e65457f6bd4c5655e7f5e72657fded4c572337fab65317f,0x8b450f7f8f450e7f3264637f0573407f0f0b6b5e7f8b544d7f546b4d7fd46b5f7f0b0673407fc05a4b7f4b73407fda73647f] 68 113 8589934592 (.S [0x2c540d7f2c0d72547fd4ac2c72457f]) (.X [0xd363547f5e6a697f5464637f9c8554097fd4de6a647f5e548445097fde5ad464457fe4548d8945267fa68545197f9945277ff1450b7fc5d4270b7f54455e0b7f8b5e0f7f545e0d097f0f0d0b0a725e7f261c0d0b0572547fded426190d0b0572457f,0xdd695e7f8a5e097f] 37 67 458752 (.S [0xa19a8f8b8644277f53aaa7a19d8f440a7f5f5e544f7f6a57cf54407f6a57c054447fd48f44057fa7a54c267ff065645b5ad44bb2a5988340267ff06564df5b5a5857564c4b4940aaa59d8a8544267f,0xd65653d2524fce4eccc7c3bfbb71447ff1563e441a7f8656447ff0d3d2cfbb71447ff15753442a7ff1aa8f43277fd6d3c7c373447ff3f06564cf4c4b0640277ff370656458574f4b494340b544277f,0xf3b24f4f407f736a5b5a5857251e0f71477f6a615f5e4f7f6acf5e537ff3deb298530a7fc357527ff0733b7f7370e5e4713b7f57520f71437fd7d6524e7f575652ce4e4e3f7f3f714e7ff272e565e4db5bdad8d771447f,0xd8a6a598188d8357567f73706a6462615a585748251803d65656527f6a62585653327f0b443e7f737032251871567fc357447ff3c4b2aa9857537feae2d8d7534f7fd34f62615857565344cf564f7f,0xc040be3270587f71ebea5b5acc4c4b494847c444c0bea7a69e9d8f8d58257f714c4b4948473e3527261d18d8f2f070b5b2a7a6a5259d988d835858577ff2f0e4e2da57567f,0x645a4fc747c444c34340b532aa2aa1218f0f73577fead74f2c73627ff3b262037f73656240322658037f5770627fe5584c7f726a656240352726180358497fb25f587f73ebea65e2625fc9c870587f,0x71652664257fb5a564487fc3732a7fc46a5f7fc75a577f726549037fd66a617fead6614f7f98622c7fc4b25f4f7f5fb2ac624f7fc86a4b7f645857447ff2e5b598830349487ff2f0eae5e4d8cbc9b2a5988348407f482557407f6261574f7f,0xcc35277f6a3549277fea9849267f27264b497f1ddbf1c79e5b5b5a7fc94b257ff1dbc79e5a257f5b5a4b26257ff1dbcca60372657f7227261d1a0603e59e9a866565647fe5dbccb59e9d9a8664257f65641d71257f,0x1d655b7ff2ebe5e49e9d5b4c7f726b65645b714c7ff15b9e4c477fc74c357f6a4cc464357f706a645848357fead6b548327f3257487f9a8670187f9870627f579862327f6a625f327f706249187f9d64277f649e9d9a8665277feae435277f,0x1e58477f1d58447f9e9d580f7f735847446a0f7f8f6a067ff39a1a86066a567f9e9d8f580d7fd80d037f036a0d7f1a066b6a7f6b3e1a0f06706a7ff3f0d8d6c7c4836a357fea56487f6a0d26037f0372267f8372657f9a866b657ff2eb1e655b7f,0x21440f7f440f73217fa173437ff3a1430f7f7343470f7f8f433e7f8f3e0b7f8b3e1a7f1a6a3e7f9a6a447fa19a441d7f1d64447f9d645b7f9d5b1e7f9e5b477f]) (.X [0xf5d537f8444187f5d690f7fdd69637fea40267f40710f7f8f5d0b7f735309047fe3f25d537f726a631c0d64537f5ad364447f5d40530b7f72c071447f735d5344097f9e8f8b53057fdb534044057ff2f1e4db5340a79c988d8b898544267f,0x9e531c7f0453407f0473407f8f530d7f9c8d53097fc4b21c0d72537fd3725d7ff25d097f9e534d7f536a4d7f] 67 68 536870912 (.S [0x4523f7ff0703f8b858471527fd2c071447f852a267f26442a7f52402a44047fc3bf5b527f5b05045a527fd25a447f8b715c7f5c5240440b7fdcd271437f713f28c371625b4344437f715c5b5a52432a2928260d0b050445447f,0xd71287f445b297f62c45b437fdbf1433f7ff1db3f057fbf05047f0470057fa80d71297ff1dbc429057f3f292a057f3f852a047f0d0571707ff0703f2a8d8571047fdb8d44047f70442a40057f70448540047f4071047f85400b7f4085710b7f5b05523f7f,0x2862447f624443287f2871437ff1e2c4280d7f0d29287f0d44297f6244700d7f2871437f]) (.X [0xb272447fc162457fb29646457f72e262c6461796080345447f] 22 35 32768 (.S [0xd470587f5462587fd85870627ff0d462247fa462557fd470247ff0e2d5d45424177f]) (.X [0xbfaca8a1a09f572d7fceaaa9a8a09f61417f4162617fe13c41087f62170870417fbfaa482d7fa8a09f582d7f585748c1bc702d7f97412d7fd8d7413c2d087f413c2d24087fc1bcad70247ff0412d8824177f] 36 45 67108864 (.S [0x3273317fb273307f733271307ff130277fa730267fb2b1b0732c7ff3732c2b7f732cab2b2b287fa82b257f73322cb131312e7f3170317fb1702e7ff3f1a6302f7ff3f1b0a62f2e7f7131302f26aef373f1f0b1312b28a62e2e257f]) (.X [0x3f70087fbf5f2a7f5f1703702a7fdccebfaa160c70527fce685f7f9652467fc69652037f68ce0c5f527ff0df968c8352257f529b2e257f] 63 94 3670016 (.S [0xa59742417fddd3702b7ff0ddd32b087fdec2a544443f7f5e44425f3f7fdeddc2a59741407fc242c141402a7f4441dec2c1bfa55e5e087f5e5d53c4444241312b40087f5e5dc4c2bf3f2a251708035f407f,0x535d447f5344dd5d705d7ff05d257fdd70537fa55d447ff053037f5d53c4534444037fa58344407f255e447f5e5d4442257f534431037f8331087fc442177fdedd42417f]) (.X [0x1e2c2b7f9e2c0f7f0f402c7f406a0f7fc06a5f7f] 37 81 128 (.S [0xf0e2d8d7d4cbc6b39e883232277fd744277f625857544b4644333252277fea9c8d524d7feae262df5fd858d757d45453cdcb4bc646c4443534b333b232b131a79c96168d52267f,0xe2d8d7d4c7c43232317f6357474432b15857541c3152317f6258680d7f8d681c7f6862585f1c7f626a317fe9726a7ff2e2c7c6b16a537f3170317f0f53477fea9e8f53267ff031167f9c5f527f6a1c0d52327fb272337f44521c7f1652317f,0xb4341c087f5747441c7fea6258575447449e321c7f726a63e2d847c69c1c8d0d32087f706362584b1808b5f2f0e3cb988d883535327f9c34317f7270636258574b47351808b2eae332317f,0x9c57547f9c54267fc69e6a537fea9e530f7f6a53470f7f634735b4e3cb3434267f8d46267f5446353458267fb4a6580d7fea58348f8a470d7fc7b50d087f7058463534620d7fb48d621c7fead857348f8d8a471c7fd7c7471c087f,0xf2e4706a7ff0886a327fe335347f726309087f720870097fb4634b7fb44b357ff2e48970187f727035187ff2e3cb98350d7fe3340a7fb26a467fea460d7f0a47347ff2eae49889700d7fea320d7fea321e7ff2e3cb9835267f726a64e96969577fe9571c7f,0x64726a7fea72697ff269647ff27264637f7264e36363357f3572637fe3b572087f72636a087fe472707f]) (.X [0xb6b5b426180d1c037feae4e362616058574948363534250803701c7f522a292821201f260c7fea61585756494836359c1b980c89080370267f6249a68e8a70277ff1705c52277fa752267f,0x564935341d7fd8d6c9b6b50d037f6035a79d8d8a341c7feb250d7fe2e0d8d6c9b6b5b4a5970d087fc918037f0826057f712a292805261b7f5525706a7f584970187f0970587febea251c7f25081c0d7fd8d726037f64c9c81c037f,0xa648367fe4e3a68d361c7f676160dad957cbca4836ae84351c7f67666157564836a89c8d35267f0535347f60dad956478e8d8a8584351e7f564735277ff16656a7a69e8e8a8584351d7f6258341d7f,0x8d49267f686258a6491d7f686249277fa79d492a7fe8210c7fe8e2c99b2a0c7fe8120c7f2a2112520c7f624947277fc7d6271e7fa6491c7fe0c771357fe4e3d9360d7f851b087fa749347f0a70577fd56b6a7f8a340d7f0e70577fa56b6a7f3634350d7f0d0435177f,0xea580d7fe0d7d66a627fa890680d7fea68620d7fa89f8d62097fe4e362ae58097fea9c988d8958267fa6581d7fdcd2ce68127faaa9a6a192681d7fa768627f6858a0621d7fcea79d622a7f625849187f68e46258491c7f68589c9849267f,0x8a61577f8a570e7fa1682a7f5c68627fce58527f625868527fdcd2ceaaa968277fc764587f576a647fa8681c7f9c68627f9c62187f9862587fd7d66a587f] 62 86 1879048192 (.X [0xe2dfd88883200c7fe8dfa59b8883290c7f2920110c7f700c0361117feea6a0570a7fee57a9a6a091610a7f8a612a7f611703482a7feedcd2aaa9a091614e7f70626158574e7faa483f7fd261577feed2ce48a1a0573f7f,0x2157367fe0d669617fe9a89f611c7fe96761571c7f676184481c7f9c48267f281f64617fe164577feae967e448a89f9c57267feea6a157207fa56e297fa661207fa95f207f8329117fee58207f625f5857080370207feedca00370117ff0200c7f,0xe7e828267f686761267fa661297fd669577fee62207f8829207fa8671c7f552502706e7f6d286a677fe76a577f] 2 40 2048 (.S [0xed582e7f412d706d7fed2d107fd82e087f3123321f7f3231331f7f83b31f107f103c337f1732281f7f2835327fd8971f0c7f0c281f7fb5b29728037fe7b5978c281b7f1b29287fed3c0370107ff0bcb3b1ada310087f2e1029087f281f9b108829037f,0xd75770627fe270617ff0e261607ff0e2e1605c7f606e5c7fe06e567fe06e147ff0e2d857567ff0e2d8d7564e7f6e4e6d567f6ed66d147fd66d587fed581f7fd81f037fd66d677fed67287feeed14107f1023147f90231f7fd81f177f946d2d7f231431107f90311f7f946d417f,0xd770587fd85870627f]) (.X [0xc764497fe4490d7fc759487fd948047f8448357f9021207f908d20037f6656350e7f6660568e350d7f712a1e29107fdad984350a7f8a35347f473534057fe4e3d9360d7f84170d7f666056493635178a85340d7f8d34037f342a209f908d29037f,0xe0281c7f0d2a127ff23f0f7ff2e3211c7f6e2821842a1c7f9d4e2a7feae4529c8d2a267feae6e44e3f212a0f7feae6e4a6218f2a0e7f9d9c8e842a0d7f6e2a21201c7f9c200d7f0f29287febeae62a28209d128f290d7f564735057f,0xf69607f6d6a69667f6be6e069567f6a6959567fd6b55a597fe064477fd659477f64594b477fc74b357fb54b4a7f4a5936357f64594a63367fb663217fe6210e7f9069127f2172637f6460a172107fa1723f7fbf9072127ff2e9120d7f841b177f1b172a047feae9e4281c7f,0x10711e7fa1662a7fa96b6a7fe6210f7f6064107fa96a2a7f2864607fa890642a7faa64037f8364367fe4e0280d7f28106a607f6d6b296a667fe6e06a567f6b6a5a567fd65a357f6a281069607f] 1 36 512 (.S [0xa9a8685f7fa99f322e7ff105047fed68107f90685f7fe8905f1b7fdf10087f0828107fdfc4b128077fe8e0df8887280c7f8c281f7f3231352e7f71051b047fb28c1f1b7fb5b2b11f1005042e1b7fdfb2b1ae1b077f2e1b0c25077fae2e8725027f,0xe160527f605666527f666071527ff166297fd2664e7ff166217fcea1660f7fe671477ff147057f0556477f85560d7f0d60567f8f66607fa966407fa940287f2844407ff1448f8d60287fa940327fa9321f7f444031287fa8312e7f524e29216d667fe6d2cea9a16d687fed68287f,0xd658577fd8d756527f57565270587fd858d757d65670627ff062617ff0e261607ff0e260527f]) (.X [0x6de8ed6868087f88685f7fede8e6a89f8c5f1b7fdf1b077feea89f581c7f1c62587fe6d6260e7f1d0e6b567f291d0e6b667f291d0eeb6b6b6a7feb6a257f07251b7feea89f9c62257f6e6b6a6255257f6ee2d5289f1f9b1b8725027f,0xd2706e7fa96d117f8c605f7f116e70281f1102eed26e6e6d7f6e524e2911ede66d6d687f] 1 39 2048 (.S [0xf0d857567ff062617ff0e261607ff0d8d756527ff0e2e160527f605666527fd266267fa666297fd2664d7fd2cd664e7fcea9661d7fa666567f66a6561d7f9d56277fa7561e7f1e60567f9e60107fe0100c7f524e296d667f0c1f107f1f5f0c7fe66d5f7fed9f5f287fdf28027f,0x5870627ff07058577f]) (.S [0x5870627ff07058577ff07062617f626e617f70586e577ff0e2e1d8d76e1f7f706e62615857281f7ff0ee6ee2e1d8d79f1f28027f])))) (.S [0x60605d7f70636056ddd65d5d537fd35d447f5d5373447fc473457fddd3c5c4732c7f5dacf373ddd3c42c2c2b7f735d53442cab2b2b297fab2b291e7f29351e7f2947357f1e2a297f2a471e7faaa9472c7faaa9473f7f2c57477f47ac573f7f,0x5763567fd65663587fd8d663607fe36360577f63e0605658577f6360575670587fd858d75770627fe270617ff0e261607fe370647f706458e3d66363607fd6705d7f706362615857e0e3605d7f]))))))))) (.X [0xb1af1818177faf9817167f1817961616027fb79872097ff209087ff2afae9a99988908077f0270167f725fb0960f70077f70077270585756302f2e1a191816090887d5d2a59b16928f8c810707027f,0x1a191808037f9b8f8c5f077fb5b4b218177f] 2 13 14336 (.X [0x261d087fb68c88b61d037f291d198c27037f302a271a037f831a087f9727087f811e087f8c71267fb0aaa19e700f7ff00f037f811e0e7f9da70c087fa6a70c037f71f02a271a8c1e087f7127261e1d0e087f27261d1a190f88810e037f,0x972a087f2a70087f2a2130037f3070037fa89f9c9836267fa6361d7f8c26037f8c291d7f0c08712a7f718c26087fb6281f1c180d8826037f8326197f8c2a1e7f1b712a7f8c8c71277f9b71267fb6b5b4b19b26177f1727267f882f1d7f] 2 12 2048 (.X [0x722e281f0d37357fb537347fae36187ff231187ff2afa69e8f351d7fb73531341d7f35323134187f353134267fb73532aea69d98341c7fb6b5b4b2b118037f2e281c087f281f1c0c7fb6b5b4b28c881c037fb51c18880d037f,0xb172357ff232187f1835327f32ae351c7ff2a89f9c988d35267ff2311d7ff231267ff2321e7ff2328d351e7f] 41 52 268435456 (.X [0x1736287f73b33333327f3208352f7f3408362e7fa19fb1732a7ff3b3afaea9a89f9b32322a7f73b6b4aeaba9a8a19f9788833636357f73b636333231afaea9a8a19f1b97170c88088303352a7f,0x1028087f1f1088280c7f8c28267f8329277f269b290c7f2983270c7f0c2a277f21f37373337fae32287f2e34327fa9322f7f9f2b287f1f2835327f8c9b29287f310c34297f2f2e28087f322ba934287fb4211f8c8828037f292836037fb49b8c888328177f,0x2170037fa170107f2f2f2e7ff010087ff0100c7faf2e087f9b1f0c7f2f2e28087f] 40 48 134217728 (.S [0xd261c7f261c720d7f9c8d72097f8972187f7209981826187f721c180da672182629267f72182f297f29af72182f322f7faf32297f7232261831297f]) (.S [0xa1731f7f732aa1212b1f7f9f2b1b7fb69b832b297f2a29211fab362a1b032b2c2b7f362b1b03732c7fac2cab2b9f9b73327fa9362e7f9f361c7f9cae36357fae9c35327f351cb2f33232317fab36347fb634297f7332b1343131297f,0x1f362a7f9f1f36037f9f830336217f36032b217f212c2b7f21732c7f])) (.S [0x155077f070170557fd5705f7f8155257fdf701b7fdf1b077fd51b0125077f550770257fa59b8170287f2872707fa8722a7ff22a0f7ff28f2a0d7f8d2a287ff2f08d28087ff09b888101281e7f72701e0d0835287f1e2a287f72a81e0f0d352a7f])) (.S [0x31b3313373337fb373327fb333b2b131732c7ff3732c2b7f732cab2b2b287ff332317f7333322cb1f373b331312f7f733331af2f2f267fab28267f2f2b28a6af26260d7f8d2f1d7fa69d1d0d037f])) (.S [0xe0d0770587f5857560fdfd858d757d656d24e5f705f7ff05f0c7f58cd128f700d7fdf0f0c077fcd8f8e8d07700c7fd7d6d212077f585756ce8c0770127f9270217ff021037f032a217f0d70587f8d700e7ff0d82a210e037f,0xd28d58127f585f0f7fdf58527f580757527f8f524d7fd257127fdf5f524e7f5f58574e4d0f0756527f58575256127f5f524e12d65fd2524e4d120f075657567f5f56524e4d120f0758577f5756524e4d120f70587f,0x87520f7f5207580f7f8f580e7f8f8e580d7f])))) (.S [0x714e4dc3403e5c605c7f5344ddf3735d605d7f735d5c53524e444340e0715c524e4d433e6061607f71605c524e4d433e62617f7161605c524e4d433e70627fe262e161e060dc70037f,0x445d537fe0d3c471407fc0714e7ff1d3c4c3c04060527ff1714e3f7fd2604d7fcd605c7f71403fce4e5c4e7f73716052437f603e4452447f434d3e7ff143be524d7f7371604d4443403e5c527f73524e4d4443403edc73605c7f,0x4073447fc073537f734071537ff371437fd371607ff160437ff160447f604460c4f373f14444437ff3f1c444433e7f43713e7fbe73447ff373c04453447f])))⟩

noncomputable def tab : List Ct := [E0, E1, E2, E3, E4, E5, E6, E7, E8, E9, E10]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0 : okC E0 = true ∧ okC E1 = true ∧ okC E2 = true ∧ okC E3 = true ∧ okC E4 = true ∧ okC E5 = true ∧ okC E6 = true ∧ okC E7 = true ∧ okC E8 = true ∧ okC E9 = true ∧ okC E10 = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

theorem tab_ok : ∀ c ∈ tab, okC c = true := by
  intro c hc
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := c0
  simp only [tab, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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

/-- The cell pairs of this leaf. -/
def grp (i j i' j' : ℕ) : Bool := decide (i + 1 < j ∧ i' + 1 < j' ∧ j - i + (j' - i') ≤ 5 ∧ i + j ≤ i' + j' + 3 ∧ i' + j' ≤ i + j + 3 ∧ ¬(i + j ≤ i' + j' + 2 ∧ i' + j' ≤ i + j + 2) ∧ 9 < i + j + i' + j' ∧ i + j + i' + j' < 15)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cov_ok : covB grp tab = true := by
  decide +kernel

end OMA.P_Erdos504_erdos_504_variants_sendov_R1_H1_R2_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3

theorem OMA.solution : OMA.R_Erdos504_erdos_504_variants_sendov_R1_H1_R2_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H3 := by
  intro N d b s₀ i₀ j₀ k₀ bd rev tri anti isl fit pres i j i' j' hij hj hij' hj' ne hc sp sp'
  obtain ⟨μ, hμ, h⟩ := OMA.P_Erdos504_erdos_504_variants_sendov_R1_H1_R2_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3.mk_cf bd rev tri anti isl fit pres hij hj hij' hj' sp sp'
  exact OMA.P_Erdos504_erdos_504_variants_sendov_R1_H1_R2_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3.cover OMA.P_Erdos504_erdos_504_variants_sendov_R1_H1_R2_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3.tab_ok hμ (OMA.P_Erdos504_erdos_504_variants_sendov_R1_H1_R2_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3.idx_ch j hj i hij).1 (OMA.P_Erdos504_erdos_504_variants_sendov_R1_H1_R2_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3.idx_ch j' hj' i' hij').1
    (OMA.P_Erdos504_erdos_504_variants_sendov_R1_H1_R2_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3.covB_spec OMA.P_Erdos504_erdos_504_variants_sendov_R1_H1_R2_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3.cov_ok hij hj hij' hj' ne (decide_eq_true hc)) h
