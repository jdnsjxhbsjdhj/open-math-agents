import OMAReductions.R_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R5_H3_R1_H2_R1_H1_R1
import Mathlib

/-!
Grade three, n = 9: no empty class and an opposite pair at slot 0 are incompatible

Proof of Erdos504.erdos_504.variants.sendov.R1.H1.R1.H2.R5.H3.R1.H2.R1.H1.R1.H1.  The opposite pair changes at slot 0 and in two of the
seven shifted cells: 21 cases.  In each case a certificate selects 29 to 72 of the 114 points.  The
kernel then runs constraint propagation on the directions between them.

* `mask` gives the directions that a word allows.  Each point has at most eight words.
* The state is two packed numbers: 34 bits for each pair of points, 8 masks for each point.
* A step narrows the direction set of a pair from a triangle (`third`, bit-parallel), or the word set
  of a point from a pair, or a direction set from the words of a point.  A split divides one set.
* `run_ok` shows that a run that ends in empty sets excludes all configurations.
-/

-- Credit: @bigdegenenergy

namespace OMA.P_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R5_H3_R1_H2_R1_H1_R1_H1

open OMA.R_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R5_H3_R1_H2_R1 (still_window)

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

def step (N U c S Q : ℕ) (K : ℕ → ℕ → Bool) : Bool :=
  st1 N U S Q (Nat.land c (nat_lit 7)) (Nat.land (Nat.shiftRight c (nat_lit 3)) (nat_lit 127))
    (Nat.land (Nat.shiftRight c (nat_lit 10)) (nat_lit 127))
    (Nat.land (Nat.shiftRight c (nat_lit 17)) (nat_lit 127)) K

noncomputable def exec (N U n : ℕ) : ℕ → ℕ → ℕ → (ℕ → ℕ → Bool) → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → (ℕ → ℕ → Bool) → Bool) (fun _ S Q K => K S Q)
    (fun _ ih c S Q K => step N U c S Q (fun S Q => ih (Nat.shiftRight c (nat_lit 24)) S Q K)) n

noncomputable def seg (N U : ℕ) (l : List ℕ) : ℕ → ℕ → (ℕ → ℕ → Bool) → Bool :=
  List.rec (motive := fun _ => ℕ → ℕ → (ℕ → ℕ → Bool) → Bool) (fun S Q K => K S Q)
    (fun c _ ih S Q K => exec N U (nat_lit 32) c S Q (fun S Q => ih S Q K)) l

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

lemma exec_ok : ∀ n q S Q K, Val c U S Q → exec N U n q S Q K = true →
    ∃ S' Q', Val c U S' Q' ∧ K S' Q' = true := by
  intro n
  induction n with
  | zero => intro q S Q K v h; exact ⟨S, Q, v, h⟩
  | succ n ih =>
    intro q S Q K v h
    have h : step N U q S Q (fun S Q => exec N U n (Nat.shiftRight q 24) S Q K) = true := h
    obtain ⟨S', Q', v', h'⟩ := st1_ok c v _ _ _ _ _ h
    exact ih _ _ _ _ v' h'

lemma seg_ok : ∀ l S Q K, Val c U S Q → seg N U l S Q K = true →
    ∃ S' Q', Val c U S' Q' ∧ K S' Q' = true := by
  intro l
  induction l with
  | nil => intro S Q K v h; exact ⟨S, Q, v, h⟩
  | cons q l ih =>
    intro S Q K v h
    have h : exec N U 32 q S Q (fun S Q => seg N U l S Q K) = true := h
    obtain ⟨S', Q', v', h'⟩ := exec_ok c _ _ _ _ _ v h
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

/-- Shape of the list of points: strictly increasing, and all special points are allowed. -/
def okI (P r : ℕ) : ℕ → Bool
  | 0 => true
  | n + 1 => (Nat.blt (idx P n) 112 || Nat.beq (idx P n / 2) (56 + r)) &&
      (Nat.beq n 0 || Nat.blt (idx P (n - 1)) (idx P n)) && okI P r n

lemma okI_spec {P r : ℕ} : ∀ N, okI P r N = true → (∀ i < N, idx P i < 112 ∨
    idx P i / 2 = 56 + r) ∧ ∀ i j, i < j → j < N → idx P i < idx P j := by
  intro N
  induction N with
  | zero => intro _; exact ⟨fun i h => by omega, fun i j _ h => by omega⟩
  | succ n ih =>
    intro h
    rw [okI, Bool.and_eq_true, Bool.and_eq_true, Bool.or_eq_true, Bool.or_eq_true] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    obtain ⟨g1, g2⟩ := ih h3
    constructor
    · intro i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | rfl
      · exact g1 i h
      · rcases h1 with h | h
        · exact Or.inl (Nat.le_of_ble_eq_true h)
        · exact Or.inr (Nat.eq_of_beq_eq_true h)
    · intro i j hij hj
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h | rfl
      · exact g2 i j hij h
      · rcases h2 with h | h
        · have := Nat.eq_of_beq_eq_true h; omega
        · have h : idx P (j - 1) < idx P j := Nat.le_of_ble_eq_true h
          rcases Nat.lt_or_ge i (j - 1) with h' | h'
          · exact (g2 i (j - 1) h' (by omega)).trans h
          · rwa [show i = j - 1 by omega]

lemma idx_ch : ∀ j < 7, ∀ i < j, i + j * (j - 1) / 2 < 21 ∧ ∀ s : Bool,
    codeOf (2 * (56 + (i + j * (j - 1) / 2)) + s.toNat) = 1 + 2 * s.toNat + 4 * i + 32 * j := by
  decide +kernel

/-- The leaf for one pair of cells, from its certificate. -/
lemma pair_case {M : ℕ} {d : Fin M → Fin M → ℕ} {b : Fin M → ℕ → Bool}
    (bd : ∀ x y, x ≠ y → d x y < 2 * 17)
    (rev : ∀ x y, x ≠ y → d y x + 17 = d x y ∨ d x y + 17 = d y x)
    (tri : ∀ x y z, x ≠ y → y ≠ z → x ≠ z → T (d x y) (d y z) (d z x))
    (anti : ∀ x t, b x (t + 17) = !(b x t))
    (isl : ∀ x t, b x t ≠ b x (t + 1) → b x (t + 1) = b x (t + 2))
    (fit : ∀ x y, x ≠ y → b x (d x y) = true ∧ b x (d x y + 1) = true)
    (pres : ∀ (s : Bool) (i j k : ℕ), i < j → j < k → k < 8 → ∃ x, b x 0 = s ∧ ∀ m ≤ 8,
      b x (2 * m + 1) = (s ^^ (decide (i < m) ^^ (decide (j < m) ^^ decide (k < m)))))
    {i j : ℕ} (hij : i < j) (hj : j < 7)
    (sp : ∀ s : Bool, ∃ x, b x 0 = s ∧ b x 1 = !s ∧
      ∀ q ≤ 7, b x (2 + 2 * q) = (!s ^^ (decide (i < q) ^^ decide (j < q))))
    {N P r : ℕ} {p : Pg} (hr : r = i + j * (j - 1) / 2) (h0 : okI P r N = true)
    (h : cert N P p = true) : False := by
  obtain ⟨o1, o2⟩ := okI_spec N h0
  obtain ⟨r1, r2⟩ := idx_ch j hj i hij
  rw [← hr] at r1 r2
  refine link bd rev tri anti isl fit ?_ ?_ ?_ h
  · intro a ha c hc hac
    rcases Nat.lt_or_gt_of_ne hac with h1 | h1
    · exact (o2 a c h1 hc).ne
    · exact (o2 c a h1 ha).ne'
  · intro a ha
    rcases o1 a ha with h | h <;> omega
  · intro a ha
    rcases o1 a ha with h | h
    · obtain ⟨s, u, hu, v, hv, w, hw, huv, hvw, e⟩ := idx_still _ h
      obtain ⟨x, x0, x1⟩ := pres s u v w huv hvw hw
      obtain ⟨m, hm, hs⟩ := still_sem (isl x) huv hvw x0 x1
      refine ⟨x, m, hm, ?_⟩
      intro t ht
      rw [e, ws_still s hu hv hw]
      exact hs t ht
    · obtain ⟨s, e⟩ : ∃ s : Bool, idx P a = 2 * (56 + r) + s.toNat := by
        rcases Nat.mod_two_eq_zero_or_one (idx P a) with e | e
        · exact ⟨false, by simp only [Bool.toNat_false]; omega⟩
        · exact ⟨true, by simp only [Bool.toNat_true]; omega⟩
      obtain ⟨x, x0, x1, x2⟩ := sp s
      obtain ⟨m, hm, hs⟩ := ch_sem (isl x) x0 x1 x2 hij
      refine ⟨x, m, hm, ?_⟩
      intro t ht
      rw [e, r2 s, ws_ch s (by omega) (by omega)]
      exact hs t ht

/-- The cells of a point that changes at slot 0. -/
lemma cells {f : ℕ → Bool} {s : Bool} (h0 : f 0 = s) (h1 : f 1 = !s)
    (anti : ∀ t, f (t + 17) = !(f t))
    (isl : ∀ t, f t ≠ f (t + 1) → f (t + 1) = f (t + 2))
    (gr : ((Finset.range 17).filter (fun t => f t ≠ f (t + 1))).card = 3) :
    ∃ i j, i < j ∧ j < 7 ∧
      ∀ q ≤ 7, f (2 + 2 * q) = (!s ^^ (decide (i < q) ^^ decide (j < q))) := by
  have hne : f 0 ≠ f (0 + 1) := by rw [h0, Nat.zero_add, h1]; cases s <;> simp
  have hw := still_window (n := 9) (by omega) rfl anti isl 0 hne
  rw [gr] at hw
  obtain ⟨u, v, huv, hF⟩ := Finset.card_eq_two.mp (Nat.succ_injective hw)
  have main : ∀ i j, i < j → (Finset.range (9 - 2)).filter
      (fun i => f (0 + 2 + 2 * i) ≠ f (0 + 2 + 2 * (i + 1))) = {i, j} → ∃ i j, i < j ∧ j < 7 ∧
      ∀ q ≤ 7, f (2 + 2 * q) = (!s ^^ (decide (i < q) ^^ decide (j < q))) := by
    intro i j hij hF
    have hj : j < 7 := by
      have : j ∈ (Finset.range (9 - 2)).filter
        (fun i => f (0 + 2 + 2 * i) ≠ f (0 + 2 + 2 * (i + 1))) := by rw [hF]; simp
      exact Finset.mem_range.mp (Finset.mem_filter.mp this).1
    refine ⟨i, j, hij, hj, ?_⟩
    intro q
    induction q with
    | zero =>
      intro _
      have := isl 0 hne
      simp only [Nat.zero_add] at this
      simp [← this, h1]
    | succ q ih =>
      intro hq
      have h := ih (by omega)
      have h2 := Finset.ext_iff.mp hF q
      simp only [Finset.mem_filter, Finset.mem_range, show q < 9 - 2 by omega, true_and,
        Finset.mem_insert, Finset.mem_singleton, Nat.zero_add] at h2
      by_cases c : q = i ∨ q = j
      · have h3 := h2.mpr c
        have h4 : f (2 + 2 * (q + 1)) = !(f (2 + 2 * q)) := by
          revert h3; cases f (2 + 2 * q) <;> cases f (2 + 2 * (q + 1)) <;> simp
        rw [h4, h]
        rcases c with c | c
        · subst c
          simp [show ¬ j < q by omega, show ¬ j < q + 1 by omega]
        · subst c
          simp [show i < q by omega, show i < q + 1 by omega]
      · have h4 : f (2 + 2 * (q + 1)) = f (2 + 2 * q) := by
          by_contra hh
          exact c (h2.mp (Ne.symm hh))
        rw [h4, h, show decide (i < q + 1) = decide (i < q) from decide_eq_decide.mpr (by omega),
          show decide (j < q + 1) = decide (j < q) from decide_eq_decide.mpr (by omega)]
  rcases Nat.lt_or_gt_of_ne huv with h | h
  · exact main u v h hF
  · exact main v u h (by rw [hF, Finset.pair_comm])

def N01 : ℕ := 29
def P01 : ℕ := 0x717051504f4e4d4241403f3e3d3c3b3a39380a09080706050403020100
def G01 : Pg := (.S [0x1a305a00445c00345c00605c00385c00305c00585c005c5c003c5c382c4900705e382c5100705600704d00705500705d00702f38142238101a0a101a380c12080c120a0c1206080a38080a08080a0a080a040402001804000404000804006c06,
 0x2834002034001c34001807001804006c06006ccd006c05006cd5006c87006caf3654a23654a32a509a36509a284c9226488a28488a00488c00608c004c8c00508c005c8c00445f36407a363c72203c721e386a1c34621e34621c305a1e305a,
 0x5cb400585f2e5859385859385c59382c52002c5438284a16284a00284f14244214203a2e445b12203a3860bb305c89305c59305cb13260b93464c13464c33464b93464bb3668c9121c32141c32101c32002434])

def N02 : ℕ := 48
def P02 : ℕ := 0x73725554535251504f4e4d464544434241403f3e3d3b3a39381d1c1b1a19181716150e0d0c0b0a090807060503020100
def G02 : Pg := (.X [0xb90600bcc600bcbe00b80600b80e] 5 6 256 (.S [0x140400b8065c040300b80c5c140b00140e00140d00140500b82c0c14015c182b00182e]) (.X [0x14140b1c182a2a182a18182a18182b22182a0e182a0e182b4a182a1a182a1a182b16182a16182b32182a0c140b30182a24182a14182b28182a38182a3a182a54182a2c182a20182a10182a10182b42182a2e182a5e182a4c182a12182a12182b,
 0x2c203a58203a42203a2e203a5e203a4c203a12203a3e203a1c1c322a1c323c1c32181c32221c324a1c321a1c32441c320e1813561c320e180b301c32241c32381c323a1c32541c322c1c32101c32421c322e1c325e1c324c1c32121c32201813,
 0x5e242300bc4f4a244256244212200b12201b3024423824425424425824422e24425e24424c2442181c0b181c1b181c13161c13121c131a20131a200b4a203a1a203a44203a101c1356203a101c0b101c1b30203a24203a38203a3a203a54203a,
 0x305c132e18132e1c1b301c1b2418135e18132a44132218132c1c1b305c23241c1b2e24235e1c1b2a1c1b284013221c1b16180b] 33 34 134217728 (.S [0x846500846d00845d0084cd0084c50084550084a50084e50084ed0084b500b90c00849d4484a94484614484794484894484694484114484594484194484c14484514484a14484e14484314484b14484814484414484b95e890b44849900890e,
 0x704d4884e34484e34684e30084e65e78ca5e80ca5e90ca5e74ca5e84ca5eb8ca5e7cca00bccc3c74cb4074cb4874cb5e74cb3e74cb0074ce4274714274794274894884eb4484eb4274c94274814274414684eb4274b94274295e84eb0084ad,
 0x3860113860593860093860193860513860315a70c33860413860213860295e70c33860490070c60070750070ad00706500707d00708d00703d00706d00705d0070c50070550070a50070350070b50070850070450070bd00702d00bce400709d,
 0xbcc70060750060ad00606500607d00608d0090c400603d00606d00601500605d00600d00601d0060950060550060a500603500b4c40060b50060850060450060250084c400602d00bcc400b8c400609d00604d3860614870c3386039386069,
 0xbc8d00bd2500bc9500bce500bced00bc8500bd0d00bcbd00bd7500bcfd5e60735e60ab5e607b5e608b5e90c25e603b5e60135e600b5e601b5e60935e70c25e60335eb4c25e60b35e60835e60435e60235e84c25e60bb5e602b5eb8c25e604b,
 0x2444012444315a488b2444812444295c488b3e488b00488e2c484b5c484b5e48715e80915e48795e48895e90915e48395e48115e48095e48195e48015e48315eb4915e48815e48415e48215e48295eb8915e484900bc7500bcf500bd0500bc7d,
 0x8cbc0084bc00b8bc007cbc5e78b95e80b95e5c395e5c095e5c195e70b95e74b95e5c415e5c215e5c295eb8b95e7cb900bcbe2a443b221c13221c0b221c03221c335a443a221c2b24447140488b24447948488b244439244411244409244419,
 0x4270295c84e342709b385c733c70ba4070ba385c7b385c8b385c3b4470ba385c0b385c1b3a70ba385c83385c43385c234670ba4270ba385c2b5e70ba5c70ba3e70ba2c24230078bc0080bc0090bc0088bc005c0d005c1d0070bc0074bc005c25,
 0x3a700b3a70833a70433a70234674e23a702b5c74e23e74e242606b3c708b3c703b3c701b3c74e23c70835e80e25e70395e70095e70195e70415e70215e70294270714270ab42706342706b4484e342705b4270094270534270a34270b34684e3,
 0x407c1b407c33407c83407c43407c23407c2b5c80fa407c9b3e7873407cf23e787b3e788b487cf3487cf23e783b3e78133e780b3e781b3e78333e7883467cf33e782b5c7cf23e789b3e78ea3e748b3e74433e74233a70733a707b3a708b4474e2,
 0x3e3c73003c76203c713c407b40407b203c09203c013a407b5a407b203c295c407b3e407b00407e2240713c44834044832240792240112240092240012240315a44832240295c44833e4483004486407c73407c7b407c8b407c3b407c13407c0b,
 0x48382b44382b3a382b5a382b46382b42382b2e382b5c382b3e382b00382e00787400807400907400383d00887400380d00380500383500b474008c7400847400382d00b874007c742a3c733c3c73403c731e3801283c733a3c735c3c73263c73,
 0x5eb84a3c740b3c742b5c78ea00b80400380628403320182b5c80095c1c0a5c080a5c0c0a5c180a5c200a5c100a00b80f00780c00800c00900c00880c00740c00b40c008c0c00840c005c0c00b80c007c0c1e380b2e380b00380e3c382b40382b,
 0xb88500b91d00b90d00bd7400b89d00b8fd5c30025c34025c280200b8075c80294260ab4260634884c342605b4260534260a35c84c342609b403c724044724040725c40724260b35e84695e243b5e344a5e24135e241b5e24335e24435e242b,
 0x5c808b5c91025c803b5c89025c80135c800b5c801b5c80335c80d95c80db5c80835c80435c80235c8d025c80bb5c80295c802b5eb9025c809900b87500b8ad00b8f500b90500b87d00b88d00b92500b91500b8c500b8a500b8ed00b8dd00b8b5,
 0x5c74095c18095c180a5c20095c200a5c5c095c14095c4c095c7c095c7c29488809488c09488409487c095c90f15c90395c91115c90115c90095c90c15c90315c90b15c90415c90215c91195c91095c90b95c90295eb9235c90f95c90fb5c807b,
 0x2e140a26140a3e140a00140f5c44725eb8724474094474295a3c0a006c9d0080de4688e94688eb46890b488d114888292a380b28380b5a380a26380b5c38095c54095c78095c30095c300a5c3c095c1c0a5c34095c340a5c28095c280a5c5009,
 0x2c2c52422c52262c525a3c2a003054003454002c5400605400585400845400282f1e141300542c003c2c00141500502c00402c005c2c00bc2c004c2c2a140a3c140a40140a18140a1a140a0a080a14140a28140a3a140a5a140a46140a42140a,
 0x5e401b200c12284013487c294684114684315a8d0b467809467829488cf1488c11488c315a911b2a3c13303c13283c13203c135e3c13263c131e080a263c0b4234631e140b263c2b1a305a30305a2c305a42305a26305a182c521a2c52302c52,
 0x5e90415e90215eb9235eb82b5eb8ba5eb8b9485c935e90ba40140b407c2b3e140b3c140b3e782b3c742b42342b5a200a4884b34844724848725a54725eb82a406c9b425c7b425c8b5e84ba26182a5eb41a2a441b2a401b22401b28401b2c401b,
 0x304c13284c132a4c7326383326382b26380a26080a424c0a404c09407c0b3e780b3c740b423c0a42080a42740942180a424c0a425c0b2e140b5e84295e5c2948443b5c443b5c44425a54424844425a90435c90434848434848224858225eb522,
 0x42547a2a3c2b2a3c123054132a40132a40334258ab4884b34258a342589b5e90b15e58395e84b130588b2c441a5e581a2c301b2a507b42507a283c2b2a30195a541a2c541b2a401a5e541a2a501b2c501b2a5013283c12280c123050132a4c13,
 0x2a303930543b2c543b263029284c2b424c2b00509c00849c26182b004c372a30312a50314254332a4c312a203b2a20332a202b2a1c2a2a50292a182a2a202a4254634254a342549b2a383b2a38332a382b5a54715a54415a84a95eb4ab5a547a,
 0x402d284029005086284012284c13424c114244324220325e8432424c323054135e5413425411423c13423c33003c15003c3500507e4254a242507942509b42503242303342304318182a18202a42302a42302b30303b2c303b2a302942542b,
 0x2c441b42588a5c201942608b42608a00608c00588c30443a2c443a00443f4860394858395e903b5c44395c90395c1c195c60395c603a5c203a5eb83b5eb83a5c60125c20125eb8125c403b5c40135c401b5c402a5c401200403d00401500401d,
 0x5e841a5e201b5e84435e1c1b42201b42201a42581b]) (.X [0x5c911b5a8cfb5888d3468863488d1246885b568d1246880b4688534688eb548d124688335a8d124688d346882b5c8d124c8d1248890a48890b44845b44840b4484534484eb54890a4484335a890a58890a46890a46890b44842b5c890a4c890a,
 0x447829467c29447809446809488031467c09488029488009486c095a88d300b927488c63488c6b488c5b488c0b488c53488c33488c2b5c911a] 37 38 33554432 (.S [0x94c50094550094e50094ed0094350094b500944500951d0094bd00942d00bd2c00b92c00944d4c94394c94114c941356992b4c94094c94e354992b4c94315a992b58992b4c94414c94214c94234c95194c94b94c94295e992b4c944900992e,
 0xbcbc0094be00606500603d00606d00601500605d00600d0060050060550060350060b500604500602500602d00bcc400604d4a60015094c35294c34e94c34c94c30094c65e94e35ea12a5ea52a5e9d2a5e992a00946500943d00946d00945d,
 0x5eb8c15eb8c25e98c15e98c25e60495e604b5e7cc15e7cc25e60695e706900bcf500bd0500bc6500bc6d00bc5d00bccd00bc0500bcc500bc5500bce500bced00bcdd00bd4500bd4d00bd3d00bd7500bd3500bcfd5e90ba5e8cba5e84ba00bcbf,
 0x5eacc15eacc25e60095e600b5e60015e60035e60515e60535e70c15e74c15e74c25ea8c15ea8c25e60315e60335e6cc25eb4c15eb4c25eb0c15eb0c25ea0c15ea0c25e60415e60435ea4c15ea4c25e60235e84c15e60295e602b5e9cc15e9cc2,
 0x5eb8695e7c6900942400ac2400a82400b0240024265eac495e240b5e24095ea8495eb0495e24215e242b5e94495e78c15e78c25e80c15e80c25e60615e60635e90c15e60395e603b5e94c15e94c25e606b5e60115e60135e60595e605b5e64c2,
 0x3834633a34631a30315a34632c34635834635034634634631a30295c34633e34635e78695e80695e34615e90695e34395e34115e34595e64695e34095e34015e34515e70695e74695e34315e6c695eb4695e34415e34435ea4695e8c695e3429,
 0x3c305b40305b48305b182c1132305b56305b182c09182c01182c5138305b3a305b182c315a305b2c305b58305b50305b46305b182c294e305b5c305b3e305b3c34634034634834631a30391a303b1a30111a30593234631a30091a30011a3051,
 0x3c2c53402c53482c53322c53562c5316280b162809162801382c533a2c535a2c532c2c53582c53502c53462c5316282b1628294e2c535c2c534c2c533e2c53002c564c60b34a60115694c34a60095494c35a94c34a60b35894c35c94c34c94c3,
 0x48282a48282b4a282b1a282b16282b56282b14140914140130282b38282b3a282b5a282a5a282b2c282b58282a58282b50282b46282a46282b4e282b5e282b5c282b3e282b00905400281500ac5400280d00283500b45400b054008c5400282d,
 0xa00c00a40c008c0c009c0c00b80c00980c007c0c3c140b40140b18140b48140b1a140b16140b32140b30140b38140b3a140b0c140b36140b2c140b34140b46140b5e140b5c140b3e140b00140e4a34433034432c34433c282b40282b18282b,
 0x5c2c0a5c640a5c04035c600a5c280a5c700a5c740a5c180a5c6c0a5cb40a5c580a5c680a5cb00a5ca00a5ca40a5c140a5c9c0a5eb80a5c980a5c7c0a00780c00800c00900c00940c00080c00640c00700c00740c006c0c00b40c00680c00b00c,
 0x4e14025c14025028024e28024c2802003004003404002c0400280400180400580400140400bc045c78015c60015c70015c74015c7c0100b8065c800100b9060c04034a080a30080a4c080a00080f5c780a5c800a5c300a5c940a5c340a5c080a,
 0xa4e40084e4009ce400b8e40098e4007ce44870c23864c23860033860335a70c23860b34270c238602b0070c74a70014a70314a70b14a70290094e648280a5a280a58280a46280a4018024e18024c18025c182a4014024a1402381402501402,
 0x4078ea3c745b3c74cb3c74033c74c33c74535078ea5278ea5e78ea5c78ea4c78ea3e78ea3c74e24074e24a74e23a70033a70c33a70535074e25274e24e74e25e74e25c74e23e74e20078e40080e40090e40070cd0070050074e400b4e400a0e4,
 0x800500805500803500802d407c63407c6b407c5b407ccb407c03407c53407cd35080fa4e80fa5e80fa5c80fa5c80fb0080ff4c80f2407cf23e78633e785b3e78cb3e78033e78533e78d3527cf24e7cf25e7cf25c7cf24a8cea4074c33e74c3,
 0x5eb94b5eb94a5ca5315ca4f95280db5c80635c806b5c805b5c80cb5c80c35c80535c80335c80db5c80d35ca1025ca5015ca5025c802b5c9d025eb9025c99025c7cf35c7ce35c7ceb4c70b300ad0c0084e75c80034c70cb00806500806d00805d,
 0x5c58294e98594e9831009d36509cc9509cc1509ce1509ce95ea13b509d3100a13e52a0f152a12952a06952a0c952a0c152a0e152a0e952a0d152a1395ea54352a13100a5465ca4f15ca5295ca4c95ca4c15ca4e15ca4e95ca4d15ca5415ca539,
 0x5c34025c2c025c28025c58025eb802302c134a2c331a2c33161813322c33302c33382c332c2c334c2c331a28331418111628333828335a2833582833527ccb527ceb5aa4fb5078cb5078c35078e35078eb5078d35c90515c64295c60295c7029,
 0x5a140a569ccb4e74cb4e74c34e74e35c70514a303b30303b58140a4a24225074cb5684cb2c34332c303b54242200941400b41400b014009c140098144c18130018162c343b4c64c25498c34c70c35860b35c60b33e60b35eb8e15eb8e25c3002,
 0x5c74cb58a0c35070c35aa4cb569cc35c78d35818124870515a181258a0cb5ca0595274cb5a30524630525c64315aac294e70c358a0d3569cd35a9cd3589cd3509cd35c9cd34e68ca5698cb5498cb5a98cb5898cb5098cb5298cb4e98cb5c98cb,
 0x5c6029587cb35e786a50786950606a50706a5ea06a3e34633e586a507c6b50140a582422527c69526c6b5c6c695c586a5ca4695c7c692c24422c203a2c1c322c182a4a18124c945b5eb8695eb8c12c342b5624224c705350946b52946b5c6429,
 0x58a92b5495195494c25464c256a8c358a8c356604a54604a30584958604a30244230203a4a60494a24424a203a4a1c32301c324a60333260334c60334c18124c60133028133260533a605330283330282b4e60534c60535c60515c70c35c7029,
 0x5cb4515cb4e15cb4315cb4f95aa0d25a9cd25cb4d25a8cd35ab0d3588cd1589cd25cb0d25aacd358acd358ad2b5695195694c258acc35660295698c35aad3358ad335aaccb5668ca58accb5664295698ca58584a56a8cb5aa8cb58a8cb56a92b,
 0x5a9ccb5a9c295a9cd25aa0d35aa0295aa0fa5a7c625a300a4630095c8c615cb11b5cb0b24a8c615895195894c25860295898115898c35898315ab1335898b35864315ab0cb5864295898ca589c11589ccb589c295a30525a98525cb4615cb411,
 0x9ce5009c174e28134c28114e98134c18134c64594c64514c64333864313864293a2c523864523a705338283350705338282b4e70534e70525a70515a70315a70290098cd5a98115a98535a98e35a983100b5365a64315a64295a98ca5a9c11,
 0x50745a50645b5074ca502c52506452502c2a50282a00a02d5078eb00a0f75ea0f15e9cf3302c2950602b4e60294e602b4e70c35e9ce24e642b5e9cca009cf5009ccd009cc5]) (.X [0xb94f5ca54252a13a5ca13a509d32529d325c9d3256992b56992a54992b5a992b5a992a58992b58992a50992a52992a4e992a5c992b5c992a] 31 32 2147483648 (.S [0xbcbc0070be5e70b900bce500bcbd5e70c25e60bb00bcc700bcc45e70c30070c60070c50070bd00bce43a70b95e74e30074e63c74e13c74b95e78eb3e78e13e78e93e78b95e7cf3407cf1407ce1407ce9407cb95e80fb]) (.S [0x5eb563003054003454002c5400605400bc5400282f14140a00380c00280c00140c5c380900b80e5a8cc35cb5295cb5595cb4c15cb5515cb5615cb5195eb96b00b87500b92d00b95d00b80d00b95500b96d00b96500b91d00bd7400b9075c80fa,
 0x1a305a30305a5e305a182c521a2c52302c525e2c52003c7400447400487400407400bc7400380f0094c55494c15494c35ea92b00a92e00a92d00a8c556a92956a8c15ead5300ad5658ad2958acc158ad515eb15b5ab1295ab1595ab0c15ab151,
 0x94c45e94c15e94c200bcc65e606a3034625e346200bc6500bd2d00bc6d00bcc500bc975e488a2444825e448222407a24407a5e407a223c72243c72203c725e3c72])))))

def N12 : ℕ := 29
def P12 : ℕ := 0x75745554535251504f4e4d3e3938272625241d1c1b1a19181716150601
def G12 : Pg := (.X [0x708600707e006c06] 19 20 134217728 (.S [0x707c00487e38487924407b38407b38407938488238488100708400488600708600707e00707d00708500708f38488b00709400488d00487d004885384c93264879004c9638509b284c79284c91284c93]) (.X [0x6c06006c15006cc5006ccd006c05006cbd006c0d006cd5006cb73658aa3654a22c54a22a509a36509a2c509a] 26 27 2097152 (.S [0x704d00703500707738386a1c346238182a3814220c14220a101a1c305a1a305a00385c00345c00305c002c17080c120a0c12002014001014001c14002814002414000c14002c1400141416080a00080f360809362c0936681336681136680b,
 0x1c15101c1100203e122039122011142441142439142411382849382832382432007055]) (.S [0xc14110c141938182138181138181938182900702500701500703500701d00702d00708f00708700708400488638488b00709400488d004885005c96005c95305c910060be3260913260b93464c13464913464b93668c13668c93668913668b9,
 0x36040136080b006c04000806000805006c1400080d000c16080c110a10110a10190c1421])))

def N03 : ℕ := 60
def P03 : ℕ := 0x77765857565554535251504f4e4d494847464544434241403f3e3d3c3b3a39201f1e1d1c1b1a191817161511100f0e0d0c0b0a090807060504030201
def G03 : Pg := (.X [0xe80e00ecf600ecee00e806] 10 11 1024 (.S [0xe80474140300140674140a74040300e80c74180b00180e00140500e82c00140d00282e74283314180900283500282d00e85400280d162829742c53002c56]) (.X [0x182c0b162843462c521e2c521e2c53302c521c2c53162833182c52182c53762c52362c524e2c52382c52562c52242c52502c523c2c525e2c52322c525c2c5216281b1a2c521a2c53202c52202c533a2c52662c522c2c52682c52442c5216280b,
 0x1a301b4234623a34626634621a303b6834625834624434621a300b46305a182c33182c1376305a4e305a38305a56305a24305a3c305a40305a5e305a32305a5c305a1a305a20305a3a305a66305a182c3b6a305a2c305a68305a58305a44305a,
 0x32304332301b3c744b322c13322c3b3a344b3a34231e2c0b302c13302c3b76304376301b1e2c33202c331c28331c280b76344b76342300ec6f1a30434634621a30331a30137634626c34624e34625634623c34624034625e34625a34625c3462,
 0x462c3b4688433c2c133c2c3b46884b48884b4430435e2c3b38643b3a30433a301b5e30433c30433c301b3c342344344b38641b762c13762c3b3864435eb84b5c344b36603b20300b] 40 41 536870912 (.S [0x4e8cf3008cf4009cf400ecf67678ea00ecec7688eb7688ea0088ee00ed140088ed009d16009d1d009cf5009d15509d1100a13e52a13952a13b52a111]) (.X [0x5aa4fb5aa52b6ca5036ca52b52a05b52a07b52a0c352a07352a03352a01352a02b52a0bb54a54354a5426ca54252a0db52a09352a0035aa5435aa54274a54252a12372a54252a0fb52a01b52a13352a03b52a0d352a0b358a54352a00b52a053,
 0x74a50374a52b4c040254989154980154982974a90b74a93300e95754a45b54a47b54a4c354a47354a43354a41354a42b54a4bb54a4db54a49354a40374a94a54a4cb54a41b54a48354a43b54a4d354a4b354a40b54a45358a12358a0fb5aa523,
 0x4a182a529429528009529409529491549831548409] 39 40 134217728 (.S [0x9d144e88ea0088ef009cec0088ec769ce900ecee00ed3d00eced769cf27678eb00ecf700ecf4768cf3008cf6769d1b4e8cf1009d1d00ed3c009cf5009ced009d1576a13b509ce9509d1100a13e]) (.X [0x6aa0fb529cf35ea53a589d1b589cf366a542569d1b569cf3509d1b70a13a509c73509c33509c2b509cbb54a13b6ca13a56a13b509c93509cf3509c035ea13a5aa13b74a13a72a13a66a13a509cd36aa13a509cb358a13b52a13b509c0b509c53,
 0x509031507c0950909148040272a0fb50900172d92374a12374a0fb6ca1236ca0fb70d52354a0f35aa0f354a11b5aa11b6aa123] 51 52 134217728 (.X [0xcc6500ed9c00cce500ccf500cd7d00cd7500cc6d00cc8500cd8500cc5568cc4168cc5968cc3168cc1168cc1368cc6176d19b68cd3b68cc496ed19b72d19b68cd7168cc1968cc1b68cc2168cc2368cc6968cc3968cd8168cc0968cc5100d19e,
 0xbd3500bd4d66bc4166bc5966bc7966bc7166bc3166bc1166bc6166bc2976cd7b6ccd7b66bce166bc4966bd4166bcf166bc0166bc1966bc2166bc6966bc8166bc396acd7b68cd7b66bd4966bc0966bc5100cd7e00cd1d00cc5d00cc7d00cc75,
 0x783d00780d00785566bcf360bcf300bcf65e8c415e8c595e8c795e8c715e8c315e8c115e8c615e8c2976bd1b5e8ce15e8c495e8c015e8c195e8c215e8c6966bd1b5e8c395e8c095e8c5100b8ed00cd7600bd1d00bce500bd4500bcf500e97c,
 0xec0500ed7d00edd500ed0d00ed3500ec8500edad00eda500ed8500ed4d76acea76b4ea76b0ea00ecef00ecec00b8ee00784500785d00787d00787500783500781500786500782d00ecf40078e500784d00780500781d00782500786d007885,
 0x7678237678217698f176786b76786976788376788176ccf276ccf176783976d4f176d0f176b0f276b0f176c0f176a4f276a4f176780b7678097678537678514e78e36678e300ed1d00ec7d00ec7500ec2d00ed5500edb500ed3d00ed4500ecf5,
 0x76787376787176783376783176781176786376786176782b76782976a8f276a8f176d8f276d8f1769cf2769cf176784b76784976acf176a0f276a0f176780376780176bcf276bcf176b4f276b4f176e8f276e8f176e4f276e4f17678197684f2,
 0x5e78116cbcf35e78e35e780174bcf35e78195e782166bcf36abcf368bcf35e7809768c6976343376343176342976d869769c6976344976340176bc6976e86976342176cc6976340b763409763453767841768cf176785b76785976787b767879,
 0x46782346783b46780b467853668c41668c31668c11668c29668c49668c016ecd1b72cd1b668c19668c21668c3968cd1b66c119668c09668cf26cccf36678e36678016accf368ccf346344b4e344b1a24015e344b74344b1a242166344b1a2409,
 0x76403176406176402976a88176d881769c8176a08176400176b48176e88176e48176848176b08176a48176400976405146784346785b46787b46787346783346781346786346782b4e8cf24678e3568cf24678035a8cf2748cf2467cf246781b,
 0x4e8ce3569d1a4e8c036e9d1a5a9d1a749d1a4e911a729d1a4e8cfb4e8c1b4e8c234e991a4e8c3b4e8c0b4e8c53009d1f6c342274342266342200d824009c2400dc2400bc2400e82400cc244624234e2423742423002426764059764079764071,
 0x6e9d236ed11b68911a68c119689d1b689ce3689cf36ed13b689d23689cfb009c35009c2d00d93c009c0500dd3c00e93c009d2500e53c009cfd009d3500d53c00d13c009c0d009c554e8c434e8c5b4e8c7b4e8c734e8c334e8c134e8c634e8c2b,
 0x5ab07b5ab0735ab03374b56274b5635ab0835ab00b5ab05358ac7b58ac7358ac335ab15a74b15a58ac0b58ac5300ac7500ac3500b55c00e95c00b15c00ac0d00ac5500ad3f6cc0fb62c0fb72c0fb6ac0fb68c0fb607c09607cf2608cf3608cfb,
 0x203c09203c5168bce3203c5974e50974e53100e84500e85d00e87d00e87500e83500e81500e86500e82d00edd400e9b500e84d00e98d00e80500e9bd00e9cd00e99500e81d00e86d00e88500e99d00e83d00e9ad00e9a500e80d00e85500e96f,
 0x6c3c73383c73503c731e38015a3c73743c73723c731e3819423c736a3c73683c73523c731e380b1e38091e38531e3851003c76203c5b203c71203c31203c2954407b6c407b38407b50407b203c015a407b74407b72407b42407b6a407b52407b,
 0x4e2c3b161c01742c3b161c19662c3b161c091e385b1c2c111c2c2954385b4e385b1c2c0174385b72385b1c2c1920385b1c2c396a385b68385b1c2c0900385d00383500381500b47400e47400381d00383d00380d0038551e38311e3829543c73,
 0x7638535438534e38533838535038533c38531c28015a38525a38537438537238527238531c28192038536638536838535238531c280900a81400dc1400bc1400e81400e41400cc1400d41400d014541c134e1c13001c16161c11182c3b542c3b,
 0x683c5b742c12722c12662c126a2c12682c121018031e280b202c0b181c2b181c03181c0b7628335428334e28333828335028333c28331418015a28337428334828331418194c28332028336628334a28335228331418091e38531c28311c2829,
 0xc80c000c0c00840c00100c00980c00cc0c001c0c00d40c00940c00d00c00a40c10180b76180b54180b4e180b38180b50180b3c180b40180b5a180b48180b3e180b42180b4c180b20180b4a180b52180b00180e4e3c5b743c5a723c5a663c5b,
 0x72280a6e101a5e101a66101a540c124e0c126e0c125e0c12740c12080c12660c124e080a6e080a5e080a06080a08080a66080a00200c00080c00a80c00d80c00240c00c40c00a00c00800c00dc0c00bc0c00b40c00e80c00900c00e40c007c0c,
 0x74180a74300a74140a76e80a74a80a74a80974d80a74700a74240a74c40a74a00a74780a74040374040174800a74bc0a74900a747c0a74c80a74840a74840974980a74980974400a74cc0a74d40a74940a74d00a74a40a74280a741c0a72380a,
 0x6cd5416cd4f16ed9ab6cd5216cd4f96cd5916cd4816cd5996cd5a174d95174d93974d8e174d98974d94174d8f174d8f374d90174ddb174d97b74d92174d8f974d90974d93174d86974d99974d9a974d92974d9a174d94974200a743c0a74380a,
 0x6ad1896ad123002004002c04003c0400380400180400300400140400ec04002404003404001c04002804742001742c0174300174a801749c0174240174a001747801740c01749801743401741c0174a40174280100e8067418016cd4616cd539,
 0x5a380a6624226624424e203a12203a66203a101c324e1c32121c320e181b661c321018024e18021218027418020c0c026618020e18026ca81b54a00154a40176e95274a93b74a94374a8f374a81974a94b6ca53b6ca4e36ca4f372d94b6ad059,
 0x6828026a2c2a682c2a4e282a50282a74282a66282a68282a002c2c00302c00242c00342c00282c1614021614031814021814037614026c14024e14025014025e14027414024c14021a14021a14036614026a1402681402141402141403001407,
 0x6ac9296a94096280fa6290fb6ac5216a95226a2c02682c026c9cf34e7801749cf36a80fa4e40636640636a406370d12372d12370a1236acc636acc836c38027438026a9cf370d5436aa13b6aa0f35e24226ed52368c521749c31742802662802,
 0x6c30026a300276e99a76e93a74b4716a302a6c302a6c342a50280a66280a68280a6cc90b74c90b72c90b6484096485026495034c14025e980374e5317498096c98296c98e16c980174d93372d9336c98096cc9296c992a6cc50364c5036cd52b,
 0x682c536ad05938400b4c78e35e242b66bc4966244266203a661c326a305b6cd46166203a6c34636c34025e340166344b66bc6966304366346266305a662c3b662c526628336c301a723c7276e803661c126c3c02743c0268cce35a9c715e982b,
 0x4e30434e305a4e2c3b4e1c324e180b4e2c524e283374847974847174e5097484096c84796c847174d90b72d90b6c84096c85026cd5036a80fa72d0fb6ad0fb687c096878e3687cf26ad0f16cd4f174d8f17478025e78014e305a76e88176e802,
 0x4e201b4e203a4e1c134e1c1b] 1 38 67108864 (.S [0x74a051689c5168a05174d053689c0968700968280a687c0b729c79729c7b729c7172d13b72d00972d05172d0fa72d4fb72d40a6a7c096a940b6c94096ca40974e53972847b72847374e50a7284fb72840a6c980b4c70094c7c094c84094c9409,
 0x76e94276a5425ea542503c7276a0725ea0721e38035e38025e3803523802743c7276e87274380174bc72744072509c73749c73529c73509c7b749c7b529c7b523c0a52380a52400a529c0b383c09384009503c525038524e3c51509c53749c51,
 0x74bc2a76e82976e97976e88274bc8274a48376e94a76bd4b5ea4815ea47a5e3c025e3c0376e87a743c0174bc7a74407a74a07b52a07b523c72524072]) (.S [0x74bc2b76e82976e97976e93a749c0a749c124e080b4e0c13749c1a4e0c0b4e10134e101b4e8c236e8c216e911b70dd2172e12172a52372992372a5324e980b72980a])) (.X [0x680c00580c00280c74ac0974b40974b00900e80e00e85d00e8c500e83500e86500e8bd00edd400e95d00e89500e96d00e8cd00e81d00e86d00e8ed00e8b500e96500e91500e80d00e85500e9b774d9aa6cd5a274d5a26cd19a74d19a6ad19a,
 0x32180a3e180a0c0c0a42180a4c180a1a180a20180a3a180a34180a4a180a2c180a58180a14180a002c0c00600c00380c00180c00300c005c0c00ec0c006c0c00700c00480c00780c00800c00640c007c0c004c0c00840c00340c00400c00740c,
 0x4e28323828325628325028323c28324028325a28324828323e283214181b4228324c2832202832141c323428324a283258283252283200283746180a30180a1c180a0c080a2e180a76180a36180a38180a56180a3c180a40180a5a180a48180a,
 0x203c72583c72008c74003c7400ec74006c74009c7400ac74007874004074003857002845008c54006054005c5400ec54006c54009c5400705400785400645400281d00745400283d0068540088541420324628321c2832762832542832362832,
 0xec9500ed4500ecf500ed0500ed6d00edd500ed2500eccd00ecfd00ec9d00ed0d00ed3500eced00ecd500ed2d00eca500ecb500ed6500ed1500ec8746407a76407a4e407a56407a3c407a5a407a58407a463c72763c724e3c72563c723c3c72,
 0x4628333c74333a28333228337628333028332e283300ecf630280b2e280b76280b36280b38280b3c280b32280b3a280b34280b00ecee00ed1d00ecad00ecc500ecbd00ed5500ecdd00ed3d00ece500ed5d] 1 58 8 (.X [0x74480a74a00a74a00974780a74780974b40a74b40974900a74900974640a747c0a747c09740c0a74840a74840974980a74980974340a74400a74740a74740974680a74940a74940974580a74b00a74b00974880a74880974a40a74a40974280a,
 0x74a8c174a83174a8b976e95374a8d974a93b74a89174a8f174a8f374a8c974a90974a93174a8d174a8b174a851748c0a748c09742c0a74600a74380a74180a74300a745c0a76e80a74a80a74a809746c0a749c0a749c0974700a74ac0a74ac09,
 0x5ab0f95ab1315ab0695ab0815ab0e95ab1115ab05174b51974b45974b47174b43174b46176e96b74b53974b4e174b55974b54174b4f174b52174b4c974b4f974b46974b48174b4e974b52974b52b74b56174b51174b54974b54b74b45174a91b,
 0x58ace958acd158ad1158ac5100b15e74a4515aa4c15aa4b95aa4b15aa45158a03158a0b958a09174b14358a0b158a0515ab1195ab0595ab0c15ab0715ab0315ab06176b5635ab0d95ab1395ab0e15ab1595ab1435ab1415ab0f15ab1215ab0c9,
 0x58ad4356a11156a05100ad1d00ac7500acdd00ad3d00ace500ad4500acf500ad2500acfd00ac8500acd558ad1958ad1b58ac5958acc158ac7158ac3158ac6158acb976b15b58acd958ad3958ad3b58ace158acf158acf358acc958ac6958ac81,
 0x5090c15090315090b976a1235090d95090495090915090f174a1235090c95090f95090e95090d15090b158a1235090515aa11b5aa13b5aa0f356a11956a0c156a0b976ad4356a0d956a0f15aad4356a12156a0c956a0f956a0e956a0d156a0b1,
 0x76ad3b569cd9569cdb569ce1569ce3569c91569cf15aad3b74ad3b569cc9569c69569c81569c83569ce9569cd1569cd3569cb158ad3b569d11569c09569c51007cc5007cbd00ecfc007cdd007cd5007cb5007c554a90fb5890fb487c510090fe,
 0x4e8ca94e8cc14e8c714e8c314e8c614e8cb9769d1b4e8cd94e8ce14e8c494e8c914e8cf15a9d1b749d1b4e8cc94e8c694e8c814e8ce94e8c394e8cd14e8cb1589d1b4e8c094e8c51569d19569c59569cc1569c71569c73569c31569c61569cb9,
 0x78250098f400786d00788500783d0078d50094f40078a50078b50078554678414678594678714678314678114678614678495a8cf3748cf34678194678214c8cf34678694678814678394a8cf3588cf3467809467851008cf64e8c414e8c59,
 0x56788376991a7694fa4a7ceb3e78bb407cf2427cf23e78d34a7cf23e78b33e785300784500785d0078ad0078c50078750078350078150078650078bd00ecf40078dd0078e500784d0078950080f40090f40078cd007cf400781d00789d0084f4,
 0x7678c37678337678137678637678bb76a8f276784b76784976acf27678937680f276b4f276e8f27690f27678cb76781b76789b7684f27678237678217698f276786b7678697678eb7678e976783b7678a37678b376b0f27688f276780b467883,
 0x7664b176640976645132344b40646a42646a323423763443768c6976345b76343376341376346376806976e86a76646976341b76846976746976343b76340b7634534678eb4e78eb5078eb4878eb4c78eb4a78eb767843768cf276785b7678ab,
 0x5498c15498315498b95498d95498915498c95499095498d15498b1549851748c317490317498317494313a3453768c497664417664597664c17664317664117664617664b976a8c976649176e8c97664197664997684c97698c97664397664a1,
 0x5260bb305c09305c513260593260a93260313260113260b95464c33260914064c35a64c37464c33260994264c34c64c33260394a64c33260b15264c33260093260510084c50084bd0084dd0084950084d50084b50084554c84cb4c845100990e,
 0xe8b400589d00b0b400a4b400580d465cb3545cb34e5cb3505cb33c5cb3405cb3485cb33e5cb32e5899425cb34c5cb34a5cb3525cb3005cb6305c315460bb305c915060bb4060bb5a60bb4860bb3e60bb4260bb4c60bb4a60bb305ca1305cb1,
 0x2c48332e480b00485d00483500486500484d00480d2c48593058932c48612e58937658935658933c58934058935a58937458933258934258933a58934a58935858934458932c48092c480b00589636605b302c0b00583500acb400589500b4b4,
 0x464073304c132e4c13284c13305c3b365c3b385c3b345c3b2e503926080a30480b76480b3c480b32480b26480b3a480b26181326180b2e18132e4c312e1c324658332e58337658333c58334858332c4c314c58333a58334a58332c180b3a4833,
 0x4474530088ef008cec009cec00acec00a0ec00b4ec00e8ec0090ec00741d0074250098ec0094ec00b0ec0088ec76744176743176e8e976741976742176740900ecee4c84534280bb4280db4280934280d34280b34280534280fa769049767449,
 0x4674334674bb768cea46744b467493488cea4674cb46741b4674234c8cea46746b4a8cea4674b34674534e88b34e8853008d14009d1400a1140099144474c34474bb7688ea4e88eb4e88ea44744b4474935088eb5088ea7488ea4474cb4474b3,
 0x4a90334a90bb4a90db4a90934c95224a90d34a90b34a9053488c33488cbb488c4b488c93488ccb4c911a488cd34a911a488cb3488c5346546a46646a768c41768c31768c4976911a768c19768c21768c6976951a768c514674434674ab4674c3,
 0x3860433c604332604330203a305039362c3b4e78b34e78534c84d35074bb30580b2e580b76580b32580b3a580b4678e35088bb342c52345c5338646332300b323053507cbb507cb3507c534e74b34688b14c94bb4c94db4c94d34c94b34c9453,
 0x5678735678db5678d35484b34c84b376542346541b2a101a2a201b7464b238641b32101a3a484a44744b48644a3a644b44644b4664433254413864433224422a501b30501b76501b38501b32501b280c12281c13466043305441766043366043,
 0x54a4bb5294b95090b952a0bb4678b35aa4b956407356405376b0ea4c84db4828324678c35a5cb2749c5176e8b24c28324c94334a2832587cdb587cd37460b24670db4670d34c849344484a74a0515484bb4c84bb76ac8176acea5a94315a9491,
 0x4e8c51509c533c28323c180a46783146283252a0534c88914c58934c94b34a90b3488cb34a90b35498b154a4b35294b15090b152a0b34e8cb1509cb34c949376e96b76e8c976e8ea76e8e958acdb465853487cb34c5c534c94bb4a90bb5498b9,
 0x768c2146642376642332101a46601b76601b38601b32601b300c12305c132e080a305c0932600976640976740b3a480b4c94535294514a905350905152a053467851488c53] 10 38 67108864 (.S [0x466cd236685b3668bb766cd2386cd2566cd23c6cd2586cd236683b38683b4638533638535638533c3853008cd400ecd4006cd40070d400acd40078d4342c5234385176685236685356685234283b5868520068574c8c514c6c514c78514c6851,
 0x3c6c4346284346281b46701b38601a38203a381c1b566c5b586c5b466c53362c52566c52566c533c6c53586c52586c533c6cbb365c53386c633c6c63362c4336305a365c5a3c6c5b7670417670617670194670da386cc37670da3c70da386c3b,
 0x76b0e9582c5258305276b0525a2c525a305276b45256785b5a785b58785b5a78635878633c2c523c30525678535a78525a78535878525878533c5c533c5c5a3c605b3c60423c304246784146644346642246641a46101a3c70433c70c33c7063,
 0x76b49376e96a76b46276e8625a48637448635848615a305a58749376b09376b56276e96276b0e958305a76b05a74305a76e85a24305a5648595aac5b74ac5b58ac5b56749356749158aceb76ac9376b55a76e95a76ace976b15a562c5276ac52,
 0x76889176e89376e913]) (.S [0x5874935ab0eb74b0eb76b09376b0e974606232606174646332305274641a76e81976641976b45276e85276e85176645176281b76b052768c53466451488c517690534864514a8c517694534a90515894534c8c515a98534c90514c9451589853,
 0x76e9117488c24460924460937488b27488b174609174609276e89274589274749374749176e8c176e89376e8e976e8b176e9135a749174b4eb7464c37464b376b49376b4e9587491])) (.S [0x386cb17670d97670d17670b1766cca7670ca7668ca7664c27660ba3260ba305cb2765cb2325cb20060b4005cb400ecb4006cb40070b40064b40068b476589236589238589234589200589700ec94006c9400709400689400589400480f744809,
 0x68b53668b1006cd6386cd1]))))))

def N13 : ℕ := 66
def P13 : ℕ := 0x79786261605f5e5d5c5857565554535251504f4e4d464544434241403f3e3a39302f2e2a292827262524201f1e1d1c1b1a19181716150e0d0c0b0a09080706020100
def G13 : Pg := (.X [0x1051e01052e010526010016010516] 50 51 134217728 (.S [0x828d1201051501051d01052f82b92b01051400b51601051c00b91e01052782b52300b51501056c00b52500c96e00b92d00b91d01057464b91982c97300c97600c96d00c91d01059400c97566c96982cd9300cd96]) (.X [0x66c86366c8c366c8cb66c8e36acd936acd9266c80b66c8436ecd936ecd9266c82376cd926ccd9366c9637ecd9266c86b66c89366c81b66c95966c95b72cd9278cd9266c97368cd9368cd9266c88b66c95170cd9370cd9280cd9266c81166c813,
 0x80d5a26ad01368cc0368cc2b68cc6368ccc368cd7b68cccb68cce36ad19a68cc0b68cc4368cc2368cd637ed19a68cc6b68cc9b68cc1b72d19a68cd0378d19a68cd7368cc8b68ccd370d19a80d19a68cc1376cd7b64b95166c8ab66c80366c82b,
 0x68bd5970d17b68bc1180d18380d58b80d54380d5630101af6ad0036ad0bb6ad02b6ad0636ad0c36ad17b6ad0836ad0cb6ad0e36ad00b6ad0436ad0f36ad02376d5a26ad06b6ad09b6ad01b72d5a26ad1036ad1736ad08b6ad0a36ad0d36ad183,
 0x5e346266bc615e101a66bc19603c6260346280cd7b68c06162406262346268c0216ac46162141a62101a62181a7ef18378d1836ac41970cd737ced7b76d56370d58378cd7b6ac4096ac4116ab8116ac0116ecd736cc9736ed17b] 25 26 4096 (.S [0x4c64c34064c35c64c36664c36064c38064c30064c64e68cb4e68ca3464613464c13464c35e68cb6268cb6268ca6a68cb3464413464433464215068cb5068ca6c68cb3464694c68cb34649334648934648b34644b6668cb6068cb6068ca8068cb,
 0x3044216c608b5c608b66608b70608b60608b80608b30441100608e00c8c400606500d4c400604500602500d8c400606d0080c40104c400608d00ccc400e0c40100c40060156464c34e64c33260615e64c36264c33864c36a64c34a64c35064c3,
 0x1060401008d0100a50101250101c501001501001f80301b00301d0100640060663660136444435a44435e44436a44436c44435244435c444366444348444354444370444360444380444300444664608b5a608b5e608b62608b6a608b304441,
 0xe06c00c06c01006c0034155a606b32606b34606b48606b00606e80c84180d44180d841802c4280a44180284280cc4180a84180e04101016d0100850100cd0100450101bd0100250101b501007d01006d0100dd01009d01009501005d010055,
 0x6434234e34235a34235e34236234236a34236e34234a34235034236c34234c34235634235234235c342368342366342348342354342370342360342380342300c86c00b46c00bc6c00c46c00d46c00dc6c00342500d86c00b86c00d06c00cc6c,
 0x80d42280202180dc2280942280a02180a02280d82180d822807421807422805821808422806c2280982280ac2280a42180a42283002383002280b82180b82280d02280442180cc2180cc2280902280a82180a82280e02280c02180c022801013,
 0x80e09180e05980e15980e14980e0518301c380e17180e17380e1a180e1a380e08980e0a180e19980e12180e15180e18180e183805c2180c82180c822809c2280b42280602180602280bc2180bc2280642280c42180c42280702180702280d421,
 0x70dcd970dd3170dc9970dc9170dd4970dd0182e1bb70dd7170dca170dcd170dd9970dd9b70dd2170dd5180e0a980e0b980e19180e19380e13980e16980e17980e04180e1b980e12980e1b180e07980e06980e0b180e10980e0d980e13180e099,
 0x24440068440090442e20226420225e20223820226a20226c20223a20222c20225220228220225c20226620225420226020220020276c442270dca970dcb970dd9170dd6970dd7970dd7b70dda970dd2970ddb170dce970dc6970dcb170dd09,
 0x52284a82284a28284a48284a54284a142413362442162442522442142442822442282442342443342442482442542442122013005c4400c84400b444006444007044007444005844006c44004c44002c4400a44400284401044400b844005044,
 0x6ed8a96ed8b96ed9916ed9696ed8e16ed9a96ed9296ed8e96ed8696ed8b16ed9096ed8d96ed8996ed8916ed9496ed90182ddb36ed9716ed9a16ed8a16ed8d16ed9216ed98100ddb6522c52822c52342c52482c52542c52702c5236284a16284a,
 0x6cc90b6cc8d96cc8996cc8916cc94b6cc90382d9936cc9716cc8896cc8a16cc92170d9936cc9816cc81100d8ad00d8bd00d99500d97d00d8e500d9ad00d92d00d8ed00d8b500d90d00d93500d94d00d90500d97500d9a500d99d00d95500d985,
 0x1057400b8a500b92500b95564b8a964b8816ac97364b84164b86964b8b164b89964b89164b94982c97364b88964b8a164b95164b81100c9766cc8a96cc8ab6cc8bb6cc9696cc8e36cc8416cc9296cc92b6cc8e96cc8eb6cc8696cc8b16cc8b3,
 0x80d4116494ab6ac92b6494eb6494b368c92b5c94a964b92b5c94c15c94815c94e16cb92b5c94e95c94695c94b15c94995c949182b92b5c94895c94a15c941100b8ad00b8c500b88500b8e500b92d00b8ed00b8b500b8dd00b89d00b89500b94d,
 0xc4e500c52d00c54500c4ed00c4dd00c49d01058c00c4a500c4d56ac4816ac4216ac4696ac49982d58b6ac4896ac4a16ac41100d58e80d4c180d57980d48180d4c980d58980d4e180d44180d46980d4998301ab80d48980d4a180d52180d581,
 0x805c11809c1180601180401180941180a011803c11803412803411806c11809811804c1180481183001380441280441180501180c011010016829d2a82a12a82992a82ad2a82a52a82a92a01052f6abc116ac01100c53d00c4c500c48500c4cd,
 0x62a0d962a09962a0a170c54362c14180c54362a0115a606b5e606b32606b62606b38606b4a606b4c606b82606b34606b48606b60606b303412005414005c14004014002014001014003c14003414004c14004814002814004414005014805411,
 0xbca500bd2566bca966bcb966bc8166bc416ecd7b66bc7966bc6966bcb166bc9966bc9166bd5982cd7b66bc8966bca100cd7e6ccca96cccb96ccd796ccc416ed99b6cccb16ccc996ccc9182d99b6ccc896ccca162a0c162a08162a0e162a021,
 0x70d94b70d9536ecd535e98a95e98b95e98c15e98815e98e16ebd336cbd335e98e95e98695e98b15e98995e98915e98895e98a15e981100bcad00bcbd00bcc500bc8500bce500bd2d00bced00bc7d00bcb500bd3500bc9d00bc9500bd5d01057c,
 0x82446a54446a70446a60446a00446f2a34122a34132e34122e34136434125a34122034136234126a34126e34126c34121e341326341324341224341322341228341228341370341260341270c53b6ea94b6ed95350602370d92b70d90b70d933,
 0x34488b48488a54488a24441300548c005c8c00b48c00648c00447500708c00948c00848c006c8c004c8c00488c00a48c01048c00508c00688c00908c2a446a2e446a64446a5a446a62446a22386a38446a4a446a6c446a42446a4c446a52446a,
 0x6c58aa4c58aa5258aa8258aa005cac00c8ac00d8ac0074ac0058ac0098ac00a4ac0104ac00548f38447338444338446b32447338648b32446b64488a5a488a4a488a6c488a24446b42488a36488a4c488a26488a52488a82488a28488a34488a,
 0x544c92604c9226481301056d0104c50104850104750105bd0105b501047d01046d0104dd01049d01049501045d0104550104a50104d50105250105c50106050104150104bf28486b34486b3a54736c5cb24c5cb2825cb2825cb32e58aa6458aa,
 0x6e509a4a509a50509a6c509a284c7b4c509a56509a52509a82509b82509a68509a34509a48509a54509a70509a60509a284c13644c924e4c925a4c922648736e4c924a4c926c4c92424c92364c924c4c92564c92524c92824c92284c92484c92,
 0x82506b8284a1826ca2826ca18298a28298a182505982aca282aca182a4a282a4a182505382505182d0a282d0a182508b8268a28268a18290a282a8a282a8a182e0a282e0a182c0a282c0a18300a28300a182501364509a4e509a5a509a284c73,
 0x8300d9826c11826c1342505b52505b34505b48505b54505b70505b36508336505b82c8a282c8a1829ca2829ca182b4a282b4a182508382507382d4a282d4a182504382504182dca282dca18294a28294a182a0a282a0a182d8a282d8a182507b,
 0x8294c182bd2a82948182c52a82d52a82a12982d92a82946982992982ad2982b92a82d12a82952182a92982e12982e12a82c12a83012a829411364c7b426c9b366871686cd3706cd3006cd6826cc1826c7182a0d9826c79826c99826c51826cd1,
 0x82d97282b921824c7b62a0c362a0e360a0e3509cc3509c83509ce3509cdb60a13a509c134e98c34e98834e98e36e9d32509d32709d324e98135695235295235495234e992a4c94c34c94834c94e350992a4c946b70992a4c941382c92a829d29,
 0x6ac92382d1925eb96a62b96a60b96a64b44364b4db82c96a64b4a364b52364c16a00c96c00bd6c00c56c00dd6c00d96c00b96c00e16c00c16c01016c5a90435a90a300b52782c92182b52182bd2182d52182904182dd2182905982e12182c972,
 0x5ca5215ead213448733864733a647334647332386a82d0d182dd6a82e16a83016a62101350101348508360bc8360bc4360bc7b62c0cb62c0c962c0e962c08b62c0d162c17a62bd725eb84360bd725ca92182d8b982ddb26cb4cb82d96a6cb4d3,
 0x6ca4eb6ca4b36ca5036ca94a82d94982a4a16aad5256a86b56a90370ad526aa94a54a46b54a45b56a94a82a94a70a94a6aa5226ea52252906b52905b56a52282a5225290a354a52270a52264908364ad2164a52164a92164b9235c90836ab923,
 0x83018a6ed93360b88382c88182a08182b88182c081824011646c83506c83826c835c6c83606c83806c8336407a36687b82687b60687b3a6873343c7270d0d170c079806cc28300c282441382dd7a34446b6ac4c382a85942505b5284a16ca4e3,
 0x6ed94b6ca5036ca94a82d8b982d99382d94982e1b26c98bb6c98e36c98eb6c98b382d9326ed9316e98696e9d3370dd3970a13b80a08383014270a01280a01280d88983008a80e0897068c280c48b6ac46b62446a62a0116234126ac4e382dd49,
 0x606c8236401382d86980c08180401182d88982446b83008183004383006b83008b8301c36c5c436c5cb36c5c8b70ac6970ad0b70ad0370a85b70dd5b70c8a364c08154986b6ea8696ea9316ead5270dd536ea94a82c88182c84182c8a182c983,
 0x2620122628137028116c686a706841706869706889364c11362811363c1370807a70687a703c11706c7b706c9b706c53705041706ca270845a706c5a70685a82e07982e0d982e09982e05982e05182e0a168c0d360687a606c7b70b4db60407b,
 0x70d90170850270806a40646b3a64436c74ca4074cb3a64723860434070c238608b3a707338606a38386a40706b6a80c96a60436a80c16a606a6a646a6a70696a80696aac6b56a86b6c646a6c706a6ca8696c648a6c708a6ac4cb3a4c432c4c43,
 0x64c0416cc8416c684182d84182d8d182d98182d88a6c688a6c68896c708b6cc0e26c70423844426070426458436c58436c58426474433a70416c74433a58416074436074423a4c436450436484a342749942509a7084996c80e36c80eb6c80b3,
 0x688d00c0d668c0d16068426cd0d16cd1816cd5a36cd4426ac843]) (.X [0x104df826cd23668ca8268ca] 41 42 134217728 (.S [0xedcc00fdcc00f1cc00f5cc0101cc00e5776cc97200c97400d97400e57472b92a00b92f82e52982b92982a52b82b94a82a52a01052d0105cd01057501051701051400911600911500a52600a52d01054c00b94c00a52582a94b54a52100a94e,
 0xf5cd7cf5c900f9ee7ef9c97ef9e980fdf180fdc980fde980f9e280fde280f5e20101f50101fd0101cd0101e50101ed0101c780e1ba70ddb280ddb200ddb400e1b40101b400d99780f1da78edd280edd276e9ca78e9ca80e9ca00e9cc00f9cc]) (.X [0x54982154981954986980a93350101a58a01978a93368a93376a93358ac0358acbb58ac2b58ac0b58ac4358ac2358ac1b58a91b58a93358ad5258a92b54a52b54a42354a51b76a94a58a94b58a94a54a46b54a41b56a94a78a94a68a94a80a94a] 46 50 64 (.S [0x488e264861264889804c93284c61284c91284c8980509b8250618250998250918250898300a183011a01046501051d01049d01049501048d0104a501060501052f01051f01051c00b91e82b92b00b92d00b91d01057464b91982c97300c976,
 0x446400301f80301980302280101b1a302180342380342201006501002501001d01001701001400341600342501006c00341580446b22341100446e00446500446d01008c00441524446180488b]) (.X [0xc86d00c93500c81d00f19400c88d00f5940101947cc97264b82b64bd7264b88364b83b64b87364b84364b8f364b8236cc97264b87b7ec97264b86b64b93364b89b64b89372c97364b83364b88b64b8a37ac97270c97280c97264b81300c977,
 0x1008d01004d0101c770dcab70dcbb70dc8370dc3b70dcb370dc8b70dca380e1ba70dc136ed8ab6ed8b36ed88b70ddb280ddb26ed81300d8ad00ddb400d88d00e1b40101b400d81500d99700e99400f99400c97d00c84500c82500ed9400fd94,
 0x80c94b80c97364a43978c97374c9737ac97380fd8972b8f372b92b72b9330101d50100ad0100bd01002d01006501008501003d01007501004501002501011d0101dd01007d0101fd01006d0100b501009501001d0101cd0100350106040101e5,
 0x64b86964a44164a42964a42164b82164b81964a4117ec94b7cc9737ef17364a43176c973] 4 64 262144 (.S [0x70bd0078e40074e40104e40070c7824c92284c9226488a82488a28488a00548c004c8c00488c01048c00508c2a446a82446a00446f0070c400606f00546c00606c01046c00446c303422823422003427806021806022803421803422830023,
 0x8278eb8278ba8274ba825cb2825cb32e58aa005cac0058ac00548f0104bd0104f50104ed0104b50104a782509a3a70bb3c74e28274e2]) (.S [0x808c21808c2280ec2280a02280b02180b022803c2280342280582180582280982180982280482280101980101b80e42180e42280182180182280a42183002383002280f02280b82180b82280d02280442280242180242280c02180c022801013,
 0xc101b12101b80e822805421805422801001801003805c21805c2280c82180142180142280302280bc2180bc2280402180402280c42180c422801c21801c2280382180382280d42180d42280100980100b802022807821807822809421809422,
 0x82d5636ad16170d56378d4b978d4f178d51978eda978d56178e5a978d54982f1ab80f1d180f0b980f17980f18980f1a980f0f180f12980f11980f1d980f14180f16180f13180f1c980f1498301e380f17180f1a180f1810a101b0e101b10101b,
 0x181c1a4a301a18181a52301a82301a18241a00301f805419805c19803019807819809419808c1980a01980b019803c1980341980581980981980481980a41983001b80441980b0416a14226ab0016ab0b96ab0296ab0096ab04176d5636ab019,
 0x5c386a7a386a00386f2a34622e34622034621a303b1c34624a34624634621e34622c34622434627234621a30335234628234621a304b003467005464005c64004064003864009464008c64003c6400346400586400486401046400446400304d,
 0x78d13378d17300548c005c8c00948c008c8c00588c004c8c00488c00e48c00a48c01048c00b88c00508c00444d74446222301b72446280446200446774386a2e386a64386a20386a4a386a46386a1e386a2c386a72386a1c343352386a82386a,
 0x74182a2e182a64182a20182a62182a0e182a4a182a46182a72182a52182a82182a5c182a7414220a10032e14226414222014226214220e14220a100b4a14224614225814227214220c14225214228214225c142278d17b78d0f378d12b7ef1a3,
 0x52509a82509a5c509a744c92644c924a4c92464c92724c92524c92824c925c4c92284c9274488a2e488a64488a4a488a46488a2c488a26488a72488a52488a82488a5c488a28488a741c32641c324a1c32461c32721c32521c32821c325c1c32,
 0x7a3c720105d50104ad0104050104bd01059501046501057d01058d0105ad01040d0104f501052d01051d0105dd0105650104b501053501041d0105cd01054d0105e50105750105a50106058250830104a774509a64509a4a509a46509a72509a,
 0x58a41901052e7ed18380d57b80d57380d58301001680b12b80b13380b14b83016274407a7c407a64407a4a407a46407a72407a52407a5c407a7a407a00407f743c727c3c722e3c72643c72203c724a3c72463c72723c72523c72823c725c3c72,
 0x74e59374e42b74e42974e48174e43974e47374e47174e42174e4797ee9cb74e46974e49174e43174e54b74e48974e4a17ae9cb00e9ce76e9c978edd178ecb978ed7978ecf178ed2978ed1978ecb178ed3178edc982f1db78ed7100f1de01051e,
 0x78e57372b88972b8a17ae57380e57372c8a972c8b972c88172c8f172c91972c86972c8b172c93172c94982e59372c88972c8a100e4ad00e4bd00e59500e4f500e52d00e51d00e4b500e53500e49500e54d0105cc00e57500e48d00e4a57ce9cb,
 0x64a44164a42164a46964a4b182c94b64a48964a4a164a41100c94e74e57372b8a97ce57372b8b972b82972b88172b83972b87172b8f172b92972b82172b91976e57372b8797ee57372b86972b8b172b93172b89172b81972b83172b94982e573,
 0x947d00946d00a52c74b92b5c94a95c94b95c94295c94815c94395c94715c94415c942176b92b5c94797eb92b5c94695c94b15c94915c94195c943182b92b78b92b5c94895c94a15c944980b92b00b92e74c94b64a4a964a4b964a48164a439,
 0x82948382943982943b82947382944182944382942182942382951b82ed2a82b12a82947b82fd2a82946982946b8294b382992a82949382941982941b82e52a82943382f12a82948982948b8294a18294a382944b83012a00948500947500b12c,
 0x951c00b11c00991c00a51c00b91c82e91982c91a828c2982bd19828c8182c519828c39828c7182d519828c4182ed19828c79828c69828c9182e51982b91982b91a828c89828ca183011901051e82e92a8294a98294ab8294bb82942b829481,
 0x82fcb9825c69825cb18298b9825c91825c19825c3182a4b982d0b9825c89825c4982e0b98300b9825c115c8cab5c8cbb5eb91b5c8c8362b91b5c8c736ab91a5c8c7b5c8c6b5c8cb35c8c935ca51a5c8c8b5c8ca380b91b00bd1c00c51c00d51c,
 0x7c5cb32e58615e5cb32e58712e58413c5cb32e58217e5cb32e58694c5cb32e58912e5819525cb32e58892e5849705cb3805cb32e5811825ca9825c0182c8b9825c29825c6182bcb9825c7182d4b9825c09825c41825c2182b0b9825c79825c7b,
 0x8240338300822a403b2e403b64403b4a403b46403b20343972403b82403b5c403b70403b00f88400402d00403d00e48400403500f48400e0840100846450834a50835250835c508370508300508682c8a182508182a4a182b8a182e0a12e58a9,
 0x543d00547500544500542500547d00fcac00546d00549500548d00544d00e0ac0054157458ab7c58ab2c54615e58ab2c54413c58ab2c54212c54797e58ab2c54692c546b4c58ab2c54195258ab2c54892c548b7058ab8058ab2c54110058ae,
 0x38250038350100742c48735c48730048762a48712a48692c54932a48198054932e542b2e54432e544b705caa7c548a7c548b2a44434a548b7e548a7e548b2a44692a441952548b5c548b70548a70548b80548b2a44132a441100f8ac00542d,
 0xbc6c00344500342500ec6c00fc6c00341d00f06c00344d00f46c00c06c01006c0034155e446b2234414a446b4c446b52446b5c446b60446b22341100446e2c38332434492c484b74382b2a382b46382b5c382b2a38232c382300e87400382d,
 0x80984180484280a44180b84174201a2e201a10141a5e201a62201a3c201a4a201a46201a76201a58201a1e201a2c201a4c201a24201a52201a5c201a12201a80201a22201924441b2224191a20191e341b24341b22341b1a241900e86c00f86c,
 0x7434237c34235e34237634237e34234c34237834237a34236034234a8c815294838054418058aa80546a80446a00c81400d41400e0142a34130034167424422e24427624421e24425c244280544280200180bc4180c44180784180944180b041,
 0x7ae97b74bd7274b9337ae9732e403374b8f36ab8f378b8f300d54c00fd4c00a41d01014c00a41552943b52944352942352946b52941b00a52f7c54222c542374c97b74c8f374c93376e8b976e8f176e91976e8b176e84900edd67e54227e2022,
 0xa100362100162200180c44180c42180c51980c51b80fd8980c43162a01978c4f178c42178c5417ef18b78c41978c43182f18b80f18b78c58278c14380c1337ced8376c0217eed8378ed8380ed837ced7b76bd3376c17a7ce97b74bc2176e97b,
 0x465c39828c3b5c8c3b46141b2c301b8058628301ca50981946402b46403b5c8c83808c8252403b52948364b8835c94812c544b2c54432a244282d54a83014a7498217498195c5c7b74e51b728c1980e51b7454622a301b805462805872804872,
 0x82d4b982d4f182e5a982d54982c51983018b8301ab83011983016383014983017183006264403b64b8835c403b2e14036a5c2a2e140b585c2a82c4328300322e5831825c332e54392e1c2b2e1c33705c3a82c8b982d59282c83a64b83b465439,
 0x80e4a980a4a980548b8054118054928058418058932c101b8058222c182380b8a980b86980e57262780a6a780a3c5c0b808c19628c41588c196278023c04023c20023c10023c5c03585c01585c0976b0bb68b0bb70b0bb82b0b982b11980e5aa,
 0x5c584b2e544b2a24292a3c492c544b5c544b80a46980446b5210137c20225e20223c20237620224c20225220231220231010117c54432a202b2a20293c54432a20214654437e54427e54432c54435254432a24422a2011805441805421805419,
 0x80fd497eec417eec217ec5827ec0217eed8280fd827cc0217ef9837cb8697ce8217ce97372543972403b7ce97a7cbc417cbc217cc17a7cf57b7abc217cf5737abd727cb8825c403b72b8837ab8825c407a5c3c4a74242a5c242a74584b2e584b,
 0x5c343a645c3a2e543b5c543b52543964a43b5ca46b70d4bb70d41264a4136aa413525422521c225234225210136aa4216a10136a782374782174a42174242274bc235e202276bc2176202276c02378c02162782178c4237ec4217ea4a980fca9,
 0x58991b58991a4c8cb34c8c1b80991a5e98a95e98415e99195e98b170d0b970c8bb70d19270c81274bca974bcb974bd1974bcb174bd3174b8ab74b8bb74b91b74b8b300e97d00e93500e97574544a745c4a74584a00e84f74b84b5c5c495c344b,
 0x76bcbb76d0bb00ed7d00eda500ec477698434c58434c581a2c541b4c541b8098a952541980a4ab589841588c434658414c8cab4c8c41]))))))

def N23 : ℕ := 29
def P23 : ℕ := 0x7b7a6261605f5e5d5c524e4d433f3e302f2e2a2928272625241a160b07
def G23 : Pg := (.X [] 20 21 134217728 (.S [0x487d00509628487a38507938487938407b38488200707d00708500709500707738447300447500708c00508e384c83284c8138509b00507d00508d00508500509d0070a40050952a50893854a30054a6]) (.X [0x6ccd006cd5006c1d006c15006cc5006c25006c050070dc006c0d006cbf365cb23658aa2e58aa3054a33654a22c54a22e54a2] 1 27 128 (.S [0x38284a38284b1424423824420e14220c1422381422002844002444007044002027001424002024001c240018240070240010170010140808020008073668c93668c136080136100136640a36640936680a36680936080a36600a366009360403,
 0x3464c30064c40068c40060a70060a400509f284c82385081384c810070a500708500709d00703f381c320e182a38182a007057]) (.S [0x24440070440020270e182a38182a0e14220c1422381422001424002024001c24001824003024007024002c2400342418101a38101a16101a1a101a00101f080c0a180c0a380c0a160c0a1a0c0a360c09361009363009386c0b362c09363409,
 0x2c25182c2100305e1a30211a305938342138346138345900706500705d00706d00703f00705738284a38284b142442382442381c32002844])))

def N04 : ℕ := 58
def P04 : ℕ := 0x7d7c585756555453524f4e4b4a494847464544434241403f3d3c3b3a2221201f1e1d1c1b1a19181716131211100f0e0d0c0b0a09080705040302
def G04 : Pg := (.X [0xe00600e4fe00e00e00e16600e4de00e4f6] 5 9 8388608 (.X [0x30140b32140b00140e0e14031414030c140316140360242b6e242b64242b70242b14242b12140112140312142358242b4a242b54242b4e242b50242b6a242b5a242b52242b1214115c242b56242b48242b46242b6c242b12140912140b16242b,
 0xb80c00ac0c003c0c00900c008c0c00d80c00840c002c0c00600c26140b40140b24140b2a140b0e140b70140b22140b14140b58140b4a140b54140b4e140b50140b0c140b52140b3e140b5c140b56140b48140b46140b42140b16140b2c140b,
 0x708c0a70d80a70840a702c0a70240a70200a70600a00c00c00dc0c004c0c00800c001c0c00cc0c00c80c00e00c00280c00400c00b00c00940c00d00c00a80c009c0c00340c00a00c00d40c000c0c00180c00a40c00080c00380c007c0c00e40c,
 0x704c0a70140a70800a70480a70540a701c0a70cc0a70c80a70440a70280a70040370100a70400a70b00a70940a70d00a70a80a709c0a70340a70300a70a00a70d40a700c0a70180a70a40a70080a70380a707c0a72e00a70ac0a703c0a70900a,
 0x70ac0100e006600c126e0c12640c12580c126a0c123e0c12720c126c0c12000c175c140a5c300a60080a40080a66080a64080a54080a4e080a6a080a06080a3e080a72080a46080a6c080a42080a00080f70b00170b01970b01170c00a70dc0a,
 0x2c1002121003121002101002301002321002004c04001404004804005404001c04004404002804001004004004003404003004001804003804007c0400e404003c04006804005c04008404002c0400580400240400200400600400640470a801,
 0x1424235824225424224e24226a24225624226c24222c24233024236010026e10024410022a10021410022010025e10025810024a10025410021a10021810026a10021c10023e10027210025610021e10023410024610026c1002080402421002,
 0x60440064446020226e20224420226420222020225e20225820224a20225420224e20221a20221820226a20226220221c20223e20227220225620221e20223420224620226c202210100b4220223220220020276e2422662422642422702422,
 0x6c346200c06400c86400406400bc6400a864009c6400346400d46400c464003864007c6400e464003c64008c642a304222304218200300304700884400284400bc4400344400304400c444003844006844005c4400200d002c44005844002444,
 0x4424426424421424421220031220232024425e24425424424e24426a24426224421c24423e24427224421e24424624421624423024426034624034626634626434621a30032034625434624e34626a34621c34623e3462723462563462463462,
 0x20282b1e282b60284a6e284a44284a14242b40284a66284a64284a70284a14242320284a5e284a58284a54284a4e284a6a284a62284a3e284a72284a56284a46284a6c284a16284a30284a6e24021424036a24021c24036c2402162403602442,
 0x58386a6a386a3e386a72386a6c386a2c20032c2023602c526e2c52642c52702c52582c526a2c523e2c52722c526c2c52701c2a70182a6014026e14022614032414036414027014025814024a14025414024e14026a14025214024614026c1402,
 0x6e2c0258302a72302b6e28026c28026a54226c542264240a54240a4e240a6a240a6c240a60383b581c026e1c2a6eb0296e140a6e18026618025818024a18026818025218025618026c18026e54222e200372383b00e47760386a6e386a64386a,
 0x6c4c326ccc316c28336c5c023e34336e40026ac0296ac8296aa8296a140a4a140a6e2c3b6e605a6c140a6c300a6e3c026c3c023020236e5c526a242b6a304a6e34026c340252140a6a58026c58026c4c2a6a30026c30025a302a5cb4293e383b,
 0x562833549c2954242b582c3b40343346302b6e3802463433608c2960140a64140a54300a3e302b4e140a] 25 26 4096 (.S [0x24100b0048252c48212c48090058962c20232c200b32589132580932584170488a70480270440270440370442300440500442570548b2a440100548e00e0ac00548d0054050064ae0064950064ad00640d0064b50064453464a93464410068ce,
 0x70480b704822704823]) (.X [0xe5bd00e50500e4ad00e59500e5c500e48d00e40500e42500e48500e56500e52d00e5a500e55500e53d00e5ad00e4fd00e55d00e47d00e52500e51d00e5b500e50d00e44500e4df726cd24468ca3668ca3668cb5e68ca6268ca7268ca7268cb,
 0x5a8cfa467c33467c135c8cfa568cfa467c7b6c8cfa4684fa00c0fc00dcfc00ccfc00c8fc00e0fc00b0fc0094fc00d0fc00a8fc009cfc00a0fc00d4fc007c1d00b4fc007c1500b8fc00acfc0090fc008cfc00d8fc727c7900e4fe727c8100e585,
 0x4e8c534e8c83589d1a4e951a549d1a6a9d1a5a9d1a4e8c334e8c135c9d1a4e8c7b4e8cbb4e911a6c9d1a4e8d0b4e8c4b4e8cc36e8cfa467c9b467c2b4680fa668cfa648cfa708cfa467ceb467c03467c83588cfa548cfa4e8cfa508cfa6a8cfa,
 0xad5400a92500d95400a90d00a845549c9b549c2b549d03549d33549c53549c83549d2b549c6b549c6354a13a5aa93a549c3354a53a549c135ca93a549c7b549cbb549d23549d0b549c4b549cc300a93f4e8c9b4e8c2b4e8d03709d1a4e8ceb,
 0x70ad4370ad2360ad526ead5264ad5270ad5256a80356a82358ad5268ad526aad5256a94b56a8fb56a87b56a91b56a90b56a8436a9ceb6a9d2b6a9d0b00dd5400a90500e15400a80500a82500b15400a92d00d15400a94500b55400a94d00b954,
 0x70b06370b06170b14370d56270d56170c56270c56170b01970b03370b03170b14b70b01170b07370b07170b0fb72e16272e16370b96270b15b70b07b70b07970b12370b11b70d96270d96170b10b70b05b70b05970b04370b04170ad0370b15a,
 0x70ddb170dd0970dc5970dcc170c16270dd6270dd6170b11370b02b70b02970b10370b03b70b03970cd6270c96270b13370b05370b05170b00370b00170b02370b02170b08370b08170bd6270bd6170b12b70d16270b15370b13b70b06b70b069,
 0x70300270180170a401700801707c0172e00272e003703c02708c0170840170200270dd8170dd0170dca970dc3970dd9970dd9170dc8170dd7970dd2970dd5170dd4170dda970dd8970dc1970dd4970dc7170dcf972e1bb70dd5970dd2170dd19,
 0x4465007c8c00e48c00447d00440770ac310e182a64182a4a182a54182a6a182a52182a42182a58942958a4295884290e14020c14020a0802721402704c02704c01701401704801705401701c01704401702802701002704002709401703402,
 0x6ea91b6ed951641c326a1c326c1c324214136ead036ed1596ead536ead436eac316eacfb6ead236ead1b6eacc370803172e1736eb03b6eb01b6eb0336eb01370a829709c2972e02a708c2924100200c08c00888c00548c00748c00448500bc8c,
 0x3058aa0088ac00bcac00c4ac005cac0058ac0060ac60548a44548a64548a3a548a2a44835e548a2a446362548a3e548a72548a2a447b00548f6ca89b6ca9036ca9336ca92b6ca93b6ca9436ca8fb6ca8bb6ca9236ca91b6ca90b6ca8c36ea8fb,
 0xb47d5aa8fb00b557607ceb2648236060ba6e60ba305c9b4460ba6460ba5e60ba6a60ba6260ba3e60ba6c60ba605cb2445cb2645cb25e5cb26a5cb2625cb23e5cb26c5cb2305cb26058aa4458aa6458aa5e58aa6a58aa6258aa3e58aa2e58aa,
 0x6cd5096cd4596cd4496cd4c100d9ae6ed9816ed8a96ed8396ed9916ed8516ed8816ed9796ed9296ed9a16ed8696ed9a96ed9896ed8196ed8316ed8116ed87172ddb36ed8796ed9096ed8596ed8c15cb4835cb4635cb4fb5cb47b00b46500b96c,
 0xd53500d4ed00d48500d57d00d52d00d5a500d53d00d46d00d46500d58d00d47500d4fd00e5ac00d47d00d51d00d50d6cd4296cd4a96cd4396cd5996cd5316cd4516cd5796cd5296cd5a16cd4696cd4616cd5896cd4196cd4316cd4116cd471,
 0xbced00bcd500bd1d00bcc562bc9962bca962bce962bc5162bc6162bcd16cc57b62bcc100c57e00c51500c4ad00c4ed00c45500c57d00c46500c4d500c4c56cd58b00d58e6a9c296acd396a9d3370d53b6a9c516cd53b00d58500d59d00d595,
 0x6ed5936ac8296ac8a96ac93170d5936ac8e96ac8516ac8016ac8816ac8696ac8616ac8196ac8716ac8f972d5936ac9596ac8796ac9196ac91b6cd5936ac8596ac8416ac8c164c5135e88995e885162bd135e88d15e88c100bc9d00bd1500bcad,
 0xc12500c11d00c0c56ec98364c0a964c03966c98370c98364c0e964c0eb64c05164c00164c02164c08168c98364c06964c06164c01964c07164c0f964c0fb72c98364c15964c07964c05964c04964c04164c0c100c9866cc9836cc91b6ac981,
 0x6ec0fb607cab607ca9607c3966c0fb64c0fb70c0fb607c51607c01607c21607c8168c0fb607c69607c616ac0fb607c19607c7172c0fa72c0fb607c796cc0fb607c59607c49607c41607cc3607cc100c11500c0ad00c0ed00c12d00c0fd00c15d,
 0x724079728c8172848172404972404172dcfa7280fa727c3b72c8fa727c53727c01727c23727c837294fa72d0fa72a8fa729cfa727c6b727c6372d4fa727c1b727c7372b8fa72acfa727c7b7290fa728cfa72d8fa7284fa727c5b727c4b727c43,
 0x6e407b203c292a407b70407b203c01203c2154407b203c615c407b56407b46407b42407b203c49203c4100407e72402972808172548172e08172405172405372400172402172948172d08172a881729c8172406972406b72406172b88172ac81,
 0x6a406b56406b46406b6c406b5430426a3042703c6b1e3451203c6b543c6b1e34311e3411563c6b6c3c6b1e34411e30292a3c63703c62543c636a3c63723c635c3c621e30491e3041003c2d003c55003c6d003c65003c35003c1500b87c003c4d,
 0x7034425634426c344200c81c00d41c00d81c001c1e6e2c3a642c3b6a2c3b161c196c2c3b60385b1c2c3964385b6a385b1c2c196c385b72c07172383972c87172d47172381972d87172385960406b40406b66406b70406a20345354406b4e406b,
 0x6a2c1a72302b72a8616ec91b648d13648c2966c91b70c91b648c016ed51b70d51b6a8c016a951a6cd51b66c8fb64c11b608c51608c01608c696ac11b6034534034536634535434534e34536a34531a28311a28115634534634536c345370d533,
 0x18166e28324028336628335428336a28331418115628325628336c2833669d03669cfb669d23669d1b54a40356a40368a10368a12370a43170dd4b6ea4016ea4316ed1416ea5426ed94370d9436cd1416ccd396ca13a6acc116a1c1a6a381a,
 0x6c1c1a6a28126a34126a18126ed48372ddaa6ed4fb70d4fb6a7c016cd4fb6a84fa5894215e546260bce9729c51728c5158940158840158ac0358ac2358ac2158ac4100801400cc1400d01400a81400d41400d8144018136618135418136c1813,
 0x44689b6abcab642c1a708d1370a93b70a8fb6ccd036680fa5e74ab728c2972e11a70946970d12b6894016894216894316ed9296e95226895226ecd2370cd2368cd236ccd2366911a72a869463c2b70a91b548c01548c6b68a4335428126c2812,
 0x6a2c3b6a385b64603a64c059642c3b6ac8596ac8396a1c326a28336a2c526a34536a386a64c0c36a182a6a242b6a284a6a34626a304b68c88372e1bb72e00370b879641c1a6c4c326c1c32547c016c34126c181272e1aa72d9aa64c113563432,
 0x54345354284a54346254304b467c035ca87968406b54242a549c2b64c0ab4e8c2b549c536c603a6cd43b6a603a6ed45b] 24 54 404226048 (.X [0x72e12b70dd2b6e94016e94216e94816e94316e94416e95226ed92370d9236a951a6c951a6cd5196c911a6ed91970dd19608c03708c0264c001641002647c01648c016420026054036454036ac0a96ac8a96460ab6a60ab6ac8c16cc8c16cd4c1,
 0x70d10b6884016884216884316884116885026ecd0368cd036680116a84fa6c80fa6cd4f96a84fa6680fa6accfb6eccf96ed8f970dcf9707c026e2c536e2c02601002607c01602c016020026094436094234a10024a2002709481709469709431,
 0x6ad0696a34626a30426a24436cd4496c284b6ed85164202264c0236ac02370843170841170847942100242200270dd0b6e84016e84216e84316e84116e84796e84416e85026ed9036c80696c80116ed10b] 37 53 61440 (.S [0x72d44370a88356a88372d42370d483564052563c5254405256a853543c526ca8516c28126c801340341356345368806968ac6970ac5170345370ac694a806970946b68946b4280114218134a843170d52a6a94236a94696a94316a950b6a9443,
 0x72e00370c00170c04270c84270c84170c08272e08270404370ac8360ac8160ac7a7040425640426a4041603c03603c02723c036a8443568443568422423c23423c4370c07a703c0170407a72e07a70847970a87b56a87b72e042722003722023,
 0x72e02372e18272c00272e19272c80372c82372e18172e193]) (.S [0x70c08372c88172d82372c98272e18272d98260400272c00172c00272c8027240016cc0016cc0216cc02372d98172e18172e00372e1b372e04172ddb372dd2a72e12a72e00372e12272c12360952370948372d92a6ac1296a948172d52b6cd52b,
 0x70c84372e19172e02272e02370202270c02370c84170c882604023644022724023704021])) (.S [0x70c93364991270c91264a11364a11270a11170889a70989a709c9b709c99709d33709d1a70a11a704c22708852702823708c5270d8535e88515e8c5144609b304c216c8c516cbc516cbd1b301c236c60996c60396c60536cbcc2]))) (.X [0x72304a56304a1e304a48304a46304a182c4a38304a00304f40242a121c2a4c242a3a242a5e242a3c242a4e242a1a242a18242b18242a50242a62242a12182a1c242a3e242a72242a1e242a34242a48242a46242a38242a2c242b32242b32242a,
 0x1a300b1a304b323462008864009864007464006c6400305500bc6400786400a864009c6400346400c464003035003864007c6400e464003c64006864008c6400305d00706440304a3a304a18284a18240354304a4e304a50304a1824333e304a,
 0x8c7c003c6744386a1c342b1c34531c34035e386a3c386a62386a3e386a72386a34386a48386a46386a1c340b1c344b32386a32243b3224334434621a302b3634621a30035e34623c34626234625a34621c34623e3462723462483462463462,
 0xe4a500e4e500e4b500e4c500e4cd00e4872c1c2a38300b72383b72381b72385b00e47736345336343336341334300b34304b36302b5e302b3c302b3e302b72302b34302b46302b3e407a72407a72407b46407a2c243300407c007c7c00e47c,
 0x3c383b3c385b3e403b3e401b3e405b00e4f600e4de00e4fe00e49d00e51500e49500e4ad00e53500e5c500e4ed00e48d00e4dd00e56500e52d00e4f500e55500e53d00e54500e56d00e54d00e4fd00e57500e55d00e4d500e4bd00e52500e51d,
 0x4e984b62304b4c304b46304b5e304b3e300b3e304b6234533c300b3c304b3a300b463c53463c333e3c533e3c333e3c1346403b46405b44383b36300b5e34535e343372345372343372341372300b72304b5e383b5e385b3c34533c34333c3413] 25 26 4096 (.X [0xe0cc00648d00b0cc00a8cc00b4cc00643500b8cc00accc0064bd00640d0064b500644d3464994068ca4068cb3464a97068cb3464895868cb4a68cb5468cb4e68cb3464635068cb5268cb3e68cb5668cb3464b94868cb4668cb4268cb0068ce,
 0x2c48092c485930589300589632582932582b4064b332589132583932583b4c64b37064b33664b35864b33c64b35464b36264b35a64b33258313258335264b33e64b35c64b35664b33464b33258094264b300649d00642d0064950064ad00643d,
 0x3c582b3e582b72582b34582b2e582b46582b30582b00482d00483d00485500bc9400c49400483500480d00485d4458934058934c58937058933658932c48515e58935858933c58935458936258935a58933e58935c5893565893345893465893,
 0x70548b36548b2a44015e548b58548b3c548b54548b62548b56548b2a440900548e2a480b0054950098ac00e0ac00548d00540500b0ac00a8ac00c4ac00a4ac00acac00540d3664ab3c64ab0064ae2c1c322c48334064bb325c4940582b36582b,
 0x34304b2c140b36642b3c642b34642b32140b40482b70482b5e482b58482b3c482b54482b62482b5a482b3e482b56482b46482b2c482b32482b70340270300270380200e00700e00400440600443d00440500bc8c00c48c00440d44548b4c548b,
 0x701c0a70280a700c0a70180a70080a702c0a70240a00e00f00880c00980c00e00c00bc0c00b00c00780c00a80c009c0c00a00c00c40c00b40c007c0c00b80c00ac0c00900c008c0c26480b00480e34182a34302b34305334303334300b34305b,
 0x3c644b4e644b50644b3e644b72644b34644b46644b584c8a00e16600e09d00e11500e09500e13500e08d00e0dd00e16500e0f500e15500e13d00e14500e16d00e14d00e0fd00e5c400e17500e15d00e0d500e0bd00e12500e11d00e0b500e0cd,
 0x70304a70a04970384a70b849702c4a72e04a705cb22e580b704c9226140b365c333c5c333e5c33725c33465c33305c332e4c292e182a2e242b2e24332e240b3668533c68533e685372685346685334284a345c49342c4a40644b4c644b70644b,
 0x3e304a467c4b3e242a5a68ca62589262240a586cca5868ca4478634c78633c304a3c242a5c6cca5c68ca565caa564c8a585caa36640b3c640b34640b70b46170a8615c5cb2706cca7068ca70ac615a300a5c304a70984970284a709c4970344a,
 0x62548a48806340304a40242a4e304a50304a4c304a5668ca4e7c63467c63] 14 27 4 (.X [0x6264723c386b5e386b5e64725e687262687234381b34385b36383b5e6c725e6c733c6c73626c72626c7336381b3e6c73366871486c73466c7336385b366471] 31 35 16 (.X [0x7c3500a4fc007c1500e4fc00b8fc00acfc007cd5007cbd0090fc007ca50084fc007c5d007cb5007cc5007ccd467c29467c39467c515e8cfb4a8cfb467cf3467c69628cfb467c19467c31467c11467c71488cfb467c09467c59467c49008cfe,
 0x727cd3727cbb728cfa727c0b727ca3727c5b727cb3727c4b727cc3727ccb4a8cf3487cf37290fa407cd3407cbb4280fa407cb3407ccb0080ff007c9d0080fc007c95007c3d00e0fc007cdd007c5500b0fc0094fc007c6d00a0fc007c1d00b4fc,
 0x7290f1728cf172780972785972784900e4f6727c9b7288fa727c2b727c93727c3b7298fa72e0fa727cdb727c5372bcfa72b0fa7294fa727cf372a8fa729cfa727c6b72a0fa72c4fa727c1b72b4fa727c3372a4fa727c13727c7372b8fa72acfa,
 0x94f400a8f4009cf400a0f400c4f400b4f400a4f400781500b8f400acf40090f4008cf400780d72782972783972e0f172788972785172bcf172b0f17294f172a8f1729cf172786972786172a0f172c4f172783172a4f172781172787172acf1,
 0x488ccb46782b708cf24678db4a8cf24678635a8cf2467873728cf25c8cf24678d34678bb488cf246780b46785b4678b346784b4678cb72382b72e07272385372386b723863729071728c7172380b72384b0088f40098f400e0f400bcf400b0f4,
 0x3c2c53488c735e6c5b3c6c5b726c5b466c5a466c5b36282b36345236283336281336280b362c52366051726c51728c29728c6172c519728c71728c09728c59728c4970911a488cdb4a911a488c63488c735c911a488cd3488cbb488c0b488cb3,
 0x5488f24e88f24478635088f26288f25a88f25288f27288f25c88f25688f24478d344780b4478cb726c99726c2b726c91726c93726cab72e0d972e0da726c8b72b0d972b8d9726cd1726cb9726c0b726cb1726cb3726cc972e0594a90b34a90cb,
 0xb13400a934009d3400a13400a53400ad3400991d4c88934c883b7099124c888b4c88db5899125499124c88635a99127299125c99125699124c88d34c8d124c880b4c88b34c88cb00991744789344783b4c88f27088f244788b4478db5888f2,
 0x56a8ab70ad5256a88b5ead5258ad5256a86362ad5256a83356a8135cad5256a8d356a8bb56a80b56a8b356a8cb00a82d00a89500a8ad00e15400a88d00b15400b55400b95400ad5400a80d00a8b500a8cd5499135ea93262a93200a93700988d,
 0x58a4c900b11500b13500bd6400b12d00b0f500c56400b14d00b10d58ac9b58ad1358ac2b58ac9358acab58ac3b70b15a58acdb5eb15a62b15a58ac1b58ac3358ac1358acd358acbb58ac0b58acb358accb00b15f56a89b56a91356a82b56a893,
 0x70a13a5ea13a509c6362a13a52a13a509cd3509c0b509ccb4e9913709d325e9d32509d32629d325a9d32529d325c9d324e980b4e98cb0084ad0084b50084cd00950e5295095294b15294c958a51158a4a970b14b5eb14b58a52958a50958a4b1,
 0xbd4d00bc1500bd7500bd5d00bc0d00bca55e78db72bcf25e78d35e78cb00bcf74e78cb366891706cd3586cd3506cd35a6cd35c6cd3566cd2566cd3486cd33668a13668b15284ab5284b35284cb62991b52a1135ea54262a54252a0cb509d13,
 0x62bc9b62bc2b62bcab62bc3b70c57a62bc8b62bcdb62bc5362bd6362bd2b62bd6b62bc3372c57a62bd7362bd5b62bcd362bcbb62bc0b62bcb362bcc362bccb00c57f00bc9d00bc2d00bc9500bc3d00e17c00bc8d00bd6500c57c00bd6d00bc35,
 0x70b03b70b03970b13370b0db70b0d970c56270b01b70b01970b56270b03370b03170b01370b01170b96270b0d370b0d170b0bb70b0b970b00b70b00970b0b370b0b170b0c95884cb4a84cb4280b34280cb62951a00c4ad00c48d00c52d00c51d,
 0x1a140a5a140a46140a16140a704c09701409704409706c0970280970780970a80970340970300970a00970b40972e00b70b80970ac09706809705c09709009708c09702c0970640970480970b09b70b09970b11370b02b70b02970b09370b091,
 0x70b91170b83970b93170b8f170b95170b93970b86970c57170b81970b96970b8f972e17370b95970b92170b919364c133c4c13344c132e4c13284c135e480a364c0b5e4c0a3c4c0b624c0a26080a724c0b344c0b2e4c0b324c0b14140a54140a,
 0x5cb5115cb5315cb4d95cb4f15cb5515cb5535cb5395cb53b5cb46962b96b5cb4f95cb4fb72b96b5cb5195cb51b00b96e486c7236501b72501b34501b5e5012280c1228182b28181344603b3c603b72603b301c3230503130282b302833361c32,
 0x72b55b5cb55b5aad215499135498895498db5498f354986356a9335498d35498cb5aa9115aa8295aa9315aa8d95aa8f15aa9395aa8615aa8f972b5525aa8d15aa9195aa8b15aa8c900b50500b55500b53d00b54500b4fd00b55d00b52500b51d,
 0x548cdb549d190080d50080bd0080cd0091065091015090615090095090c956a11156a10156a0f156a06156a0d156a12156a00956a0c95cac6172b95a5cacd15cacb95cad235cac095cacb15cacc95aad115aad015aacf15aac615aad4162b55b,
 0x62acab62ac8b547cd3547ccb4e7ccb5080d35698db5698d34a84b35088d35e440a62440a5698f3586cca70a4b15690db509cf358a91358a8db58a8f35080cb5680cb4880cb549c61549cc94e88f34e88634e88cb4e8d134e8cf34e8cfb548c29,
 0x58a4c95864b34a64b34a90cb52a0cb5090c958accb56a0c956a8cb4868bb5090d156a0d14880bb5878db5c78db72b8f248300b488c634e8c615678db5678d346304a46242a4880d35680d34864bb488ccb5078d3509ccb4e8cc95478d35478cb,
 0x5e589262bca95e548a62548a62bc8962648a4c888972e0f272e0f13c242a3c140a4a64b35294c95264b3] 5 25 33554432 (.S [0x62682a72682b342c2934582a702832704c335e4c333c4c33624c33704c2a2e4c2b3c4c13004c2d00bc9c00c49c004c35004c153c5c9b005c9e325c993664bb3c64bb6264bb7264bb324c2a36642b3c642b32342962642a72642b34642b325c2a,
 0x5e6893365c2a3c5c2a725c2a242c5224282a30282b141c325e28323c28326228321418123c1812702811707811701811704c135e342b3c342b72342b3458515e68b33c68b36268b334585934482a36682b3428295e682b3c682b34342962682b,
 0x3c58593c58493c60515e78c36278c33c60a13c60593c282a62782a3c5c2a3c502a3c2c2a3c582a3c242a3c602a721c2a72282a72bc2972782972c42972c42a725c2a72242a5e6c2b3c6c2b626c2b626c2a726c2b362c293c6cbb626cbb726cbb,
 0x72c4b962283a14243b62603b301c325e60325e503330503300bca40050355e60a30060a65e485a30485a2c48595e585b242c2a5e2c2a5e685362685334284a722439726849625c4a5e584a5e584b62584a62584b2e584b3c58515e78b36278b3,
 0x5ea4aa72bca972bcab72bc525e60ab5e605362bca962a4a96264ab62a5126295136258ab6294b26264b25e5853625852625c53625c523c5c515e6092]) (.X [0x485c0b325c0b366809365c09726c0972780b4c488b4c58924c64924478934c78933c480b4c483a4c583a44483a44443a44583a44783b3c483a4c783b3c583a72443972b839446c3b4c6c3b3c6c3b726c3b5c6c3b361c3236683334182a34642b,
 0x5878b258acb3565cb256a8b35888db5888f35888b25488b35298b15264b352a0cb4e98c9509ccb4c88cb5488cb4e88cb4464b344648a4c888972e01972b819726c1b5c6c1b360c12366813340c0a34080a48680b346409365c13345c132e080a,
 0x56a8cb5468cb56a8d15668bb566cd358acd95878db] 46 57 28672 (.S [0x5a90095a340b345c9a325c9a00689c005c9c00649c004c2f5cb4095cac095c5c095c9009704c2970302b70b8635c68635c68615cacd15c68bb5c680b5c6809704c6a70b86b5cb4695c686a5c5c6a5c34095c6c6b5c6c3a72b83972b8d972b869,
 0x5668b956680a565c0a5664bb5690cb48640a5aac09]) (.S [0x72e0b372e1327298b372991272e1127098ca7098c97088d272e09270689270589270649244689270789372889172889272989272789172689172e09372e13372e0f172e0d172e0c970681a70b81b72b89372e17272b819]))) (.S [0xb5555cb5515cb55300b96e70b95170b96970b56270b96270b15a70ad5258ad5200e15400b15400b55400b95400ad5470a93a70a93b5aa93a5ca93a00a93f709d1a549d1a5a9d1a5c9d1a708cfa548cfa4e8cfa5a8cfa5c8cfa])) (.S [0x70b96270b15a70ad5258ad5200e15400b15400b55400b95400ad5470a93a70a93b5aa93a5ca93a00a93f709d1a549d1a5a9d1a5c9d1a708cfa548cfa4e8cfa5a8cfa5c8cfa00e0fc00a8fc009cfc00b4fc00b8fc008cfc00e4fe727cda726c72,
 0xb5555cb5515cb55300b96e70b95170b96970b562])) (.S [0x3864093864b100709500700d0070b50070cd3a70913a70093a70b13a70c90074e67274e172c0da72e0da7274da726c83727cda7270da00e0dc606cd23e6cd2726cd2006cd76068ca3a68cb3668ca3668cb3e68ca3e68cb7268ca7268cb3868cb,
 0x4e8cfa5a8cfa70ddb26ed9aa70d9aa00ddac00e1ac00d9ac70d59200d59770c9826ac98200c98400e18400d58400c0ff00c0fc00e0fc00a8fc009cfc00b4fc008cfc72c0f972e0f900e4fe72e08200480d2c4809005896325891325809386491,
 0x70dd6300e1bd00e16500e00f00e00c00480e70b15a70ad5258ad5200e17770b96a00e16c00b96c00b55700e15400b15400b55400ad5470a93a5aa93a00a93f709d1a549d1a5a9d1a708cfa548cfa])))

def N14 : ℕ := 58
def P14 : ℕ := 0x7f7e6261605d5a595857565554535251504f4e4c4847444241403f3b2c2b2a292825242221201f1e1d1c1b1a1918171614100f0c0a0908070302
def G14 : Pg := (.X [0xe00e00e00600e4f6] 3 11 4 (.X [0x24141a64481a66481a24101a70201a701c1a70141a70181a70101a00e01f242c0b1e0c0b702c1b242c1b1e2c1b542c1b4e2c1b3e2c1b682c1b6a2c1b5c2c1b602c1b160c0b642c1b642c1a5e2c1b5a2c1b562c1b6c2c1b662c1b662c1a582c1b,
 0x56181a5e1c1a68181a6abc316a181a6c181a601c1a60181a641c1a661c1a] 44 47 256 (.X [0xa0b500a0ad00a10d00a0fd00a10500a0cd00a0f500a0d500a0ed00a0c500e54458a0a158a0b158a0a958a0f172b14300b1465eb0a162bd635eb0b15eb0a95eb13b5eb1395eb0f95eb1435eb1415eb0f160bd635eb0495eb15b5eb14972bd63,
 0x72a4f200e4f758a0fb509d095ea10b56a10b407ce94680eb728502728902728d0200e5075080a1509d015080c95080095ea1035080d15080e95080c172a10362bd5b60bd5b5e78b30078a50078b500e4f454a0f35ea0f352a0f300a0f600a0a5,
 0x4680cb4680d346744b3e744b4678a354a0b35ea0a35ea0ab62b13b60b13b72bd4200e4a500e5c500e49500e47d00e48d00e53d00e4fd00e44500e4dd00e43d00e4cd00e40d00e49d00e59500e4d500e4c500e55d00e45d00e59d00e48572a8f2,
 0x4680c3] 20 57 16 (.S [0x36508b72e0a27250937258a272507b72508b7284a2729ca1729ca2725ca2727ca2725043726ca1726ca27280a272503972503b7264a272c0a272500b7288a272509b72c8a272bca27268a2728ca27260a272aca172aca272505b72cca2725083,
 0x4e7c3b4e7c394e7c1b4e7c494e7c9b4e7c5b4e7c33009cff729cf94680fb70890a4484b344844b44840b52890a7085024e850242800b44850266850272e10172e10272a902728501729d017280f972c10272800972890172bd0272a50272cd01,
 0x569c5b569c3372ad3a66ad3a00ad3f708cfa467ccb467c4b648cfa467cd3467cc3728cfa668cfa587c49588cf9589cfb00c53c00e13c009c1d00c13c009c0d00c93c00bd3c00ad3c009c5d00cd3c00b13c4e7ca3709cfa4e7c934e7c7b4e7c8b,
 0x5ab15a58ad4b66b15a00c55c00ad0d00b95c00c15c00bd5c00ad1d00b55c00ad4d00b15c569ca362ad3a70ad3a569c93569c7b569c8b569d0b569cdb569c3b569ccb569c1b60ad3b60ad3a569c0b569c9b64ad3a5ead3b5ead3a569cc356a53a,
 0xb14e66c14b70b96a5cb41b5cb44b70c58262c04b66c58362c17a72c15a72bd3a62bd5a70bd5a5ead0b5eac3b5eac1b60bd5a64bd5a5eac3372bd5a66bd5a60b13b5eb13b70b5625cb5625ab01b66b56270b15a58ad3b5cb15a58ac1b60b15a,
 0x647d0064bd00640d00c8cc0064c500645d00cccc7068cb3464b94668cb0068ce706cd33668913668793668b93668c936680936685972e0d9726c91726c79726cb9726cc9726c09726c99726cd1726c59726c8170c17a60bc3b60bc1b60bc33,
 0x70281300281500e054005c5670c55300e18f00e05c009c5c00ac5c00605e323c5b70607b4e607b32607b56607b00607d00608d00605d7064c34e64c36464c34664c35664c33260597264c36664c30064c64e647b34647b005c550064be00e0cc,
 0x70c01970241970181900e18d00e09500e07d00e08d00e15500e10d00e13d00e04500e03d00e17500e0cd00e01d00e18500e00d00e11500e19500e17d00e0d500e11d00e16d00e0c500e15d00e14d00e05d00e03500e5c400e19d70241200e017,
 0xc96d00c94d66c8b166c8a966c93966c84166c83966c97966c97b66c91972cd9300cd9670ccb170cca970cd0970cd3970cc4170cc3970cd8170cc4970cd9170cd7970cd1970cd6970cd4972e19b70481a70481970581970a819701c1970b819,
 0x322c0a342c0a562c0a62b95162b84970c55170c57170c44900480c00540c003c0c00440c000c0c002c0c704809705409703c0970440970a809706409708809706809702c0972e00b00e00e00c8b500c8ad00c90d00c98500c84d00c97d00c91d,
 0x64c04964c16964c14966c98364bcb364bcb164bcab64bca964bd0b64bd0972c97a70203a64203a72203a00503c00583c00203c00e43c2c1c32601c32121c32001c372c181a0e181a60181a12181a242c0a2a2c0a1e2c0a222c0b222c0a4e2c0a,
 0x5494009c94006c94004c9400689400ac9400e4940048852a487a4e487a56487a24407a00487f56647b243c5a2a3c5a4e3c5a323c5a343c5a563c5a66c03966c04b66a51366a50b00a50d00a51500e54c66b54b00b54e60b54966c16b64c039,
 0x72cd4a4e508b72480b72c14a70a9135488b154884954880900a8b500a91500e5545ca8195ca84900b956364c834e509a4e509b56509a56509b284c924e4c92364c92564c925458aa6458aa6658aa0058ac00c8ac00549734487b344883005094,
 0x72c98272ccb172cd8372cd0a6688b366890b66884b72e11270880a66880a54880972a80b540c0b2c503b66c90b72e15272c91972cd9272c93a72c90a72640b569c8b72e03a72c13a72440b4e6c8b566c8b726c8b36448236688372ccb134407a,
 0x72e04270c84366c84372e19272c80b72c8c372cd9264203a72c83a64c03b66203a66c03966c83972cc3a66243b66c84b66c84966584b64583b64584b66c8b3568cc372e19b72e13a72e13972e0ca56608a56508b648c4b648cc172c8b172c919,
 0x72acc272e0c372e15b72ac0a72e19a72cc0b72ccc372cc4272e00b]) (.S [0xe00700e00400280600281500e0540028057038531c280100385600e07400380500385500487600e00c002c0e1e2c09243c09243c5900487500487d00480d00485d264871004c96284c91284c7172509172509372507172507372509972509b,
 0xe00d00e017702813])) (.S [0x6ec17a60bc5b60bd6300c57c00bc1500e17c00bc9500bc7500bc7d00bc5500c17c00c97c00dd7c00bd6d00bc5d00d97c5eb0a370bd625eb0935eb07b5eb08b5eb06b5eb02b6abd635eb09b64bd625eb11b5eb5625eb05b5eb0835eb02300bd67,
 0x66c86b66c82b66c8cb66c89b66c88366c82366c86300e19400c89500c8ad00c8cd00c89d00cd9400c88500c82500c86500c97f70c57300e18f62c01370c58262c05362c16b62c16362c17a60bc1370c17a60bc9360bc7360bcab60bc7b60bc53,
 0xe0b500e0ad00e07d00e08d00e0bd00e06d00e10500e1a500e02d00e1ad00e17500e05500e01d00e18500e12500e11d00e1bd00e16d00e05d00e03500e1b500e5c400e02500e06500e16500e19f66c8a370cd9266c89366c8b366c8ab66c88b,
 0x70101170c50370c45170c58370c52170c52370c57b70c51b70dd8970c56b72e18a70c56370501a70501970481a703c1a70441a70441970341a703419701419702c1a72e01a72e01b70101970301a70301900e0a500e18d00e01500e09500e075,
 0x5c5400a05400805400785400e4546228122e28125028124028125c28126028124828125e28124628125a2812722812582812002817704811703811705811705411703c11705c11708011701411702811709011708c11702c1170181172e013,
 0x6ed9a96ed8996ed97972ddb36ed8816ed8216ed9616ec17b6ec16b6ec16370dca170dcb170dc8970dc6970dda170dc2970dda970dd8170dd7970dd6970ddb172e1bb70dd616ec5730a101a0064bc005c57004854003854005854005454003c54,
 0x447400386d0038350040740038651c28137038522438522c38522a38521c34525038524038526838526a38525c38523c38526038524838525e38524638526e38527238521c30525838520038576cbd6b6cbd636ed8a16ed8896ed8696ed829,
 0x684c926a4c92324c923c4c92484c925e4c92464c9226485b6c4c92724c92584c9200509400589400549400486d00a09400809400d09400482d00d494007894009094004c94008c9400e49400482500486500b094243853004877004874003c74,
 0x403c72683c726a3c721e38533c3c72483c72463c72723c72203c721e3863583c7272508b72506b72502b00e4a750509a40509a4c509a68509a6a509a3c509a48509a5e509a46509a6c509a72509a58509a284c922c4c9226486b504c92404c92,
 0x6e3c526c3c522c44635044824044824c44826844826a44823c44824844825e44824644826c448222406358448222407a203c6b50407a40407a68407a6a407a3c407a48407a5e407a46407a6c407a58407a2c3c722a3c72223c721e386b503c72,
 0x6ad0f16ad0996ed5a36ad0596ad03172d5a300d5a600d4a500d49500d4b500d4ad00d54500d5a500d4f500d49d00e5ac00d5656cd4a16cd4916cd4796cd4896cd4696cd4296cd4996cd4596cd43172d9ab6cd42100d9ae1e2813703c526a3c52,
 0x6ab02168b0a168b09168b0b168b0a968b07968b08968b0696ad16368b05168b0f168b09968b11968b05972d16300d14500d17500d11d00d16d00d1656ad0a16ad01170d5a36ad0916ad0716ad0b16ad0a96ad0796ad0896ad0696ad1416ad051,
 0x3254922a485b4c14223c14224814225e14224614225e8cb35e8cab5e8cf3588ca1588c91588cb1588ca9588c79588c89588c69588c29588c51588c995eb11b588c5972b11b588c2170d5636ab0796ab0896ab0696ab0296ab0516ab0596cd563,
 0x6cb4516ed96b6cb56262b811728c8932589a2c4c5b7280a172808972806972910200e5075080a15080915080a950807950808950806950805972a10300a0a500a09500a0ad00a07d00a08d00a06d00a10500a05500a0f500a05d00e54400d146,
 0xe57500e45500e4f500e58500e52500e49d00e57d00e51d00e5bd00e45d00e43500e46500e56500e4df726cd23668ca7268ca006ccc0068cc00e4cc0064bf70b89170b8796eb81170dd736eb8916eb8716eb8b16eb8796eb85172dd736eb96a,
 0x7258797298b172b8b17258517264b172c0b17290b172589972589b72bcb1728cb172585972585b72583172ccb172586172586300e4a500e41500e5c500e49500e47500e4b500e4ad00e47d00e48d00e46d00e54500e50500e5a500e42d00e5ad,
 0x4c80f24880f24680f240785b6680f200a0f40080f40098f40090f4008cf400ccf400b0f47278a172789172787972788972786972a0f172a0f272d0f172782972bcf272785972ccf172b0f172b0f200e4f672581172e0b17258917258717258a9,
 0x6658ab0058ae58a0a358a09358a0ab58a07b58a08b58a06b58a05368a06968a0515078a350789350787b50788b50786b68a0f250785358a0f272a0a172a0a972a08972a069729099728c997280917280a97280797299027280594078ab40786b,
 0x2a48716664ab00549500547d00546d0098ac00542d0064ac00549d00545d00543500ccac0054850054250054652c54117058ab2c54932c54912c54712c547b2c54792c54692c54513258ab6058ab4858ab5e58ab4658ab2c545b2c54592c5431,
 0x5c487b243c513c487b60487b48487b5e487b46487b243c5972487b243c6158487b2c54932a48794054932a482b3c54934854935e54934654932a48592a48337254936654922a48232a48615854932438137048722438536048724848725e4872,
 0x46807b46808b46806b4c8d02488d0246805b668d02161811002c1500e05c00c05c00bc5c002c35403c5b603c5b483c5b5e3c5b463c5b1e2c31003c5e2c485b003c665c3c52603c52483c525e3c52463c52583c52243c1170487b2c487b40487b,
 0x4c4c83664c832640614c589a48589b2c4c632c549b2a4c694c549b48549b66549b2a4c812a4c612a281370545200c52400e12400c12400cd24488ca3488c93488c7b488c8b488c6b4c911a488c2b488c9b488c5b66911a00911f4680a3468093,
 0x3c342b5e342b72342b66342b00342d00bc6c00cc6c50446b40446b4c446b48446b5e446b46446b66446b58446b00446e2844694c508b48508b5e508b46508b66508b58508b7250897250697298a17290a172bca172cca172b0a100406e264069,
 0x66586268b45372ddaa72e122703c5a66c52370585272e0527048527054317018126818126a18125c3c121e18111e2c1370586270549270485a70542262b85172c1224c302366302300e06400cc640030254c40636640630040662c342b4c342b,
 0x7054224c54226654222a14232c54294c582a66582a72281368b8736a38326ad03172e01372e05372e1bb72c17a72141372e02a72bc2a3c58293c542972782b3c342b48782948342b488c6b40786946806b50806970bd63588c695c385272e1aa,
 0x72e0aa7090ab4854936090ab48549a7090b34858934858ab6090b348589b4c90b14c58aa6698b16658aa6698a9484c926838326690a966b8b35c587a70b87970907970bc79703c5b70b07968543370487b7054937058aa70543170cca92a1013,
 0x70d05170d0b272e0b270c0b372e01372e05372e1826058aa72c0aa60585a60545a60bc5b5e3c5b5eb07b58787b72b079485859487879483c5b72907b48487b6854137254136854526854537254537054117058aa70d0aa70545170c0a9705459,
 0x72e1a272d01272381372e07272dc736ed07372dda272dc7172dda172d05272d47372e01372e07172e1a172e1ab72e05372e1bb70d011])) (.S [0xe4d500e4ed00e4c500e4e500e4b700e4a77258aa7258ab0058ac00e4ac00549772509a284c92724c92005094005494004c9400e4942a487a72487a00487f243c5a2a3c5a723c5a00485c00545c003c5c00605c00e45c302c1a722c1a002c1f,
 0x3668c9726cc9726cd17274db7274d33a70d37274e27274e30074e400e4e40070cf006ccc0068cc0070cc00e4cc3864c27264c27264c30064c70064c40070c400e4c400605f00e4dd00e4cd]))

def N24 : ℕ := 72
def P24 : ℕ := 0x81806d6a6968676664636261605f5e5d5c5857545352514f4e49484745444342403f3a39353231302f2e2c2b2a292827262524221f1e1d1b1a1817161511100f0e0d0c0b08070602
def G24 : Pg := (.X [0x1182e011816011a16] 25 26 4096 (.S [0x1181f0118278c3c232a3c218c547b0054250118ac00541500547d0054650064ae8c341b01186c00341d00586e8c402b8c58832c40290058850118b400582d00586d8c64b33258690064b60118cc00646d0064ad0064b58c68cb3464a90068ce,
 0x30150054662a30128c54118c30110118150118ad01186501182f]) (.X [0x5868ca3464513464533464498668ca8068ca6468ca7668ca4e68cb4e68ca6e68ca4068ca3464994c68cb4c68ca7268ca3a68cb3a68ca4a68cb4a68ca5268ca4468ca6668ca3464c38e68ca3464b37068ca3868cb6068cb6068ca5e68cb5e68ca,
 0x6a6cd2546cd2846cd2686cd2586cd23668bb866cd2806cd2646cd2766cd24e6cd26e6cd24c6cd2726cd24a6cd2526cd27a6cd2666cd28e6cd23668b3706cd2606cd25e6cd23668cb3668ca7868ca3c68ca5668ca8268ca6a68ca5468ca6868ca,
 0x4c6cc34c68b33868b36068b34a80da4a6cc34a6cb38e6c8b8e6c538e6c3b8e6cc3011cdf5e6cbb5e6cc35e6cb33a68bb3a68b34e6cbb4e6cc34e6cb3526cc34068bb3c68533c684b3c689b3c74d23c70d2786cd23c6cd28a6cd2566cd2826cd2,
 0x70dcbb6e68bb72dcc370dcc368c8bb66c8bb6468bb54a4bb68c8c366c8c36e6cc35268bb646cc356a4c38e68bb546cc34480bb606cbb8a99038a98c36098c34c6cbb4c80da] 51 56 2097152 (.X [0x70cc5970cd6170cc7970cd8b70ccb970cc9170cc6970cd0970cd0b76e19b70ccf970cd3970cd3b70dd9970cca970cc6170cd0170cc9970cd3170cce970cceb70cd2970cd4970cd1170cd1370ccd170ccc18ee19b70ccb170cce170cce370cd83,
 0x66a89166a86966a84966a81966a90966c95176cd5366a8f966a8396ecd5366a8a966a86166a90166a89966a80966a8e966a80166a91166a8d166a8c18ecd5366a8b166a8e170cd1970cc8170ccd970ccc970ccf170cd5170cd5370d19a70cc89,
 0x70dda18ea8d98eb5528ead528ea8898eb1528ea8518ea8398ea8c1011d5758a90b76a90b76e18370dd8158a91376a91354a51166a91966a88166a82166a8d966a8c966a8f166a83166a88966a85966a81166a84166a82966a85166a87966a8b9,
 0x58784358789358a8f358a8cb587c4b587c9b58a8fb58a8d38eacc15884e376cd8b76cce36ecd8b76cd3b6ecd3b64a93b58a8eb76a8eb8eb05156a8db58a8db58a903] 42 71 2048 (.X [0x8eed528ea8fb8ea83b8ea93b8edd528efd518efd528ef9518ef9528ea9038ea8998ea89b8ea9318ea9338ee5518ee5528ea8098ea80b8ea9298ea92b8ea94b8ea9138ef5518ef5528ea8d38ecd528ea8c18ea8c38ea8b18ea8b38ee152011d57,
 0x8ea8f38f15518f15528ead518ead528ed5528ed1518ed1528ea8318ea8338ea88b8ea8598ea85b8ea8418ea8438ea8298ea82b8ea8518ea8538ea8b98ea8bb8ea9418ea9438ea8918ea8938ea8698ea86b8ea8498ea84b8ea8198ea81b8ec952,
 0x8ee14956a8f356a8fb011de5011e35011d6d011cf5011dad011d65011c6d011c1d011d95011ddd011cfd011dbd011dfd011c65011df5011d05011d4d8ea8818ea8838ea8db8ef1518ef1528ee9518ee9528f19518f19528ea8c98ea8cb8ea8f1,
 0x8e6c338e6c898e6c438e6c2b8e6c518e6cbb8e6c938e6c4b8e6c398e80d98e6c9b8e94d98e6cd38e6cb364a94a6ea94a8ef1498f19498eb5498ed5498ea9498ea4318eb1498ea4298ec9498eed498edd498efd498ef9498ee5498ea5118ecd49,
 0x407ca9407c61407c9b7280fb407c09407c0b7a80fb407cb18e80f98e80d14a6ccb3664513c6c538e88518e88c178cd4b6acd4b76cd4b66a53372cd4b66a52b70cd4b8eb051406c8b406c53406c3b4a80da406cc38e6c838f18da8e6ccb8e78d9,
 0x6ec94a8f19018e80318e80298e80b98e80698e80198efd018e80b14078c17880fb7480fb7480fa8c80fb407cc9407ccb407cf1407cf38a80fa5680fb6a80fb6880fb407c59407c5b407c11407c43407c29407c91407c93407c69407c4b407c19,
 0xf5bc00dd9d00dcc500dcb500e1bc6ec8838cdd926ec8cb8add938add926ec8336ec88b6ec8416ec8436ec82b6ec8536ec98b6ec8bb6ec8916ec8936ec8496ec84b80dd926ec83b6ec93b6ec9336ec92b6ec8c36ec8b370dd936ec97b00dd97,
 0xedcd00ec0d00f5dc00ecb576dcf376dd9376dcfb76dd0376dd4b8eedba00edbf00dc8500f1bc00e9bc0119bc00dda500dc3500dc8d00dc5d00dc2d00dd8d00dcbd00dc6d00dc1d0101bc00edbc00dc3d00dd3d00fdbc00f9bc00e5bc00dc0d,
 0x7cc94a8d0a0a76e1a96e94cb8d0602850602011a04010604010a040101bf7cdd937cdd037cdd4b8ef9ba7ce1ba00ec8500f1dc00edd50119dc00eccd00ecf50115dc00edad00ec1500ec4500ec2d00ed8d00ec9500ec6d00ec1d00fddc00f9dc,
 0xf8f400789d00f4f40078c50078b5467cf3787cf3747cf38c7cf3567cf36a7cf3547cf3687cf33e78593e7811587cf3427cf3767cf33e78a93e7861727cf33e7809447cf37a7cf3707cf3007cf664a4838cc94a64a43364a42b76c94a7ec94a,
 0x3c64913c64693c64493c64197678cb7e78cb7c78cb3c64997278cb3c64097a78cb7078cb0078ce008cf400788500f0f40118f40078cd0114f400d4f400781500b0f400784500782d00789500786d00784d00781d00ecf40078ad00fcf4007865,
 0x6648437048436048435e48430048467864937464938c64938a64933248413248293248196464937664936e64937e64937c64937264933248097a64937064936064935e64930064963c64817878cb7478cb8c78cb8a78cb3c64593c64413c6429,
 0x8ce1ba70dccb70dcf38ae1ba70dda370dc5b70dc4370dc2b70dd8b70dc9370dc6b70dc1b7ee1ba72e1ba70dc0b7ae1ba70dcb300e1bf7848437448438c48438a48436448437648434e48436e48437e48437c48434c48437248434a48437a4843,
 0x74e42b74e49374e46b74e41b74e50b74e40b74e4eb74e4b300e9cf72e08374e5c28ce5c272e0cb72e0f38ae5c272e05b72e04372e02b72e18b72e09372e06b72e01b72e10b7ee5c272e00b7ae5c272e0b372e0e300e5c770dc8378e1ba74e1ba,
 0x7af0437af02b7af0937af06b7af01b7af0eb7af0b378ec8378edd38cf1da78eccb78ecf38af1da78ec1378ec4378ec2b78ed8b78ec9378ec6b78ec1b78ed0b7ef1da78ec0b7af1da78ecb378ece374e4838ce9ca74e4cb74e4f374e45b74e443,
 0x1192d01194d0118c5011e340118b501197d0118278c3c232a3c218c547b0054250118ac00547d0078ae78dd4b8e78634068cb8a80d240683340684340682b40684b40689b4480d34068b38cf4410119ef7af0838cf5e27af0cb7af0f37af013,
 0x8cf8418cf0414468bb44684b44689b6478835278838e788301182e8cfc410118850118cd011a2d01183501188d01184501182d0118550118bd01189501186d01184d01181d0119950118fd01183d0119bd0119fd0119f501190501189d011935,
 0x588500f0b400e8b40118b400585d00582d00586d00581d00ecb400dcb400fcb400f8b400e4b400580d0094b400f4b400e0b46478b33e78b36e78b34078b38e78b30078b68d098b8d09433e786b40786b8e786b8cb0418c28428c24428cec41,
 0x68402b58402b64402b76402b4e402b6e402b7e402b7c402b72402b52402b7a402b66402b70402b60402b00402e7858837458838c58836a58836858832c40292c40196458837658836e58837e58837c58837258832c40097a5883705883605883,
 0x70202a60202a00202f00e82c00642c00782c00a82c00d02c002c2c00202c00282c00482c00242c00842c00c82c007c2c009c2c00802c004c2c00e42c00140d00a42c00882c00cc2c011c2c00e02c00c02c78402b74402b8c402b5a402b6a402b,
 0x8ce02a8ce029008c4400203500b04400284400244400c84400203d009c4400dc44008044004c4400984400944400cc44006044011c4400c04400bc4446202a78202a74202a54202a10182a58202a76202a101c2a4e202a10140b7a202a66202a,
 0x8cd02a8cd0298c182a8c2c2a8cb02a8cb0298c342a8c141b8c842a8cc82a8cc8298cec2a8cec298c7c2a8c1c2a8cdc298cfc2a8cfc298cf82a8cf8298c802a8ce42a8ce4298c140b8ca42a8ca4298c882a8cf42a8cf4298ccc2a8ccc298f182a,
 0x8cfdd98cfc398cfd398cfdb98cfdf18cfc998cfd318cfdcb8cfdc98cfce98cfd498cfd118cfd998cfcc18f19fb8cfcb18cfdc18cfce18cfd818cfd798c8c2a8cf02a8cf0298ce82a8ce8298cb42a8cb4298c782a8cd42a8cd4298ca82a8ca829,
 0x7ef9b97ef9017ef8997ef9317ef8e97ef9497ef9117ef9997ef8c18efdf37ef8b17ef9c17ef8e17ef9817ef97900fdf68cfd198cfc818cfde38cfde18cfd698cfcc98cfd518cfc318cfc898cfd618cfc418cfc518cfd898cfc918cfc498cfd91,
 0xf98d00f90d00f9dd00f93d00f9cd00f80d00f8ed00f91500f99d00f9c500f8e500f9857ef9197ef8817ef9d17ef8c98afdf37ef9517ef8317ef8897ef9617ef8417ef8517ef9897ef8917ef8497ef9097ef9917ef9db7ef9d97ef8397ef939,
 0x7ef0817ef16b7ef0c97ef0f18afde37ef0417ef0917ef0697ef0197ef0b18cf4818cf5d18cf4c98cf4f18d15e98cf5518cf4418cf5898cf5418cf4918cf4698cf4198cf5398cf5c98cf4e98cf4b100f91d00f9e500f9d500f96d00f95500f965,
 0x7cec297cec517ced8b7cec917cec697cec497cec197ced0b7ced917ced397ced3b7ef9db7ced017ced317cedc97ceceb7ced497ced117ced137ced997ced9b8ef9db7cecb17cedc17cece37ced817ced837ced797ae4697ae4198cf0698cf019,
 0x8cedc376e0f18aedc376e1a976e03176e08976e04176e02976e05176e0b976e06976e04976e01976e03976e13976e13176e0c176e0b176e18176e17900edc67ced1b7cec817cedd18cf9db7cecc97cecf18af9db7ced517ced537ced637cec41,
 0x7ae8917ae8697ae8197ae9397ae8e97ae8b100f5d676c8cb8aed9276d59176c84376c89376c93376c8c376c97b70d59176e19370c97b78e1bb00e0f500e1ad00e0bd00e19500e0fd00e10500e13500e14d00e0c5011dc400e17d76e08178edc3,
 0x8c34198c84198c7c198c9c198c80198c98198ce4198c74198c94198c88198ccc198c60198f181b8c58198c70198cc01900e8f500e95500e9a500e98d00e94500e90d00e93d00e8ed011dd47ae8817ae8c98af5d37ae8417ae8297ae9897ae941,
 0x2e341a50341a42341a3e341a4e341a40341a4c341a72341a1a0c0b3a341a44341a66341a30341a8e341a2c341a2c341b38341a60341a5e341a00341f8c401a8c40198c64198c78198ca8198cd0198c2c198cc4198c5c198ca0198c481a8c4819,
 0x30586b8e586a70586a38586a60586b60586a5e586b5e586a3c406a3c34633c586a00406c00646c00c46c005c6c00a06c00486c009c6c00986c00746c00946c00606c00586c00706c00c06c00bc6c32341a32341b3c341a54341a68341a62341a,
 0x64b778586a74586a8c586a32586a54586a2c345b62586b62586a2e586b50586b50586a2c341b42586a76586a3e586a4e586b4e586a6e586a7e586a7c586a40586a4c586b4c586a72586a2c340b3a586b3a586a4a586b4a586a44586a7a586a,
 0x64bd0084cc007ccc00dccc0080cc0088cc0064c5011ccc4664b23258837864b27464b28c64b26a64b25464b232585b5864b2325cb24264b27664b24e64b26e64b27e64b27c64b27264b232580b3a64b24464b27a64b23260b23864b26064b2,
 0x4624428c244254244258244212202b1424426424424e24426e24427c24424c24424a24426624428e24427024426024425e24423e5cb23e64bb3e6493427ccb3e64b37478b35478b33c58597278b33c58094478b33c60b27078b3008ccc00b0cc,
 0x4060514060197680c34060396e80c37e80c37c80c34a80c35280c34480c36680c38e80c37080c34680bb405c33405c8b405c2b405c3b4060ba8e5c838e5c338e5c2b547cbb427cbb6e7cbb407cbb447cbb8e7cbb707cbb4264838cf89114242b,
 0x5e284a24401b74406a54406a20345b24406a20341b4e406a20340b70406a60406a78401a74401a76401a6e401a200c0b4a401b7a401a70401a8ea8c18e606b8eecc18e88c18eccc18ee0c18c80c38a80c35480c3406031406089406041406029,
 0x8af1cb78e58978e4e978e4b178e4e178e58100f1ce7ef1cb7cf1d17cf0c98af9e37cf1517cf0417cf1897cf0917cf1097ef9e37cf1c97cf0097cf0e97cf1497cf0e17cf1818c284a4e284a6e284a7e284a4c284a4a284a66284a70284a60284a,
 0x74488254488224405b5848824248827648824e488224400b7a488260488200488772d0f172d15172d06972d0e98ee5a372d0e168acf372d15900e4f500e55d00e55500e5a500e58d00e50d00e4ed00e54d00e515011dcc00e4e500e58578e4c9,
 0x7e443b7c443b4c443b70443b3044396e608b7e608b7c608b70608b2c0c0b76a53376e14b7ee5138efdca464c92544c92584c927c4c928e4c92008c9400b094008494009c9400dc94004c94009894009494011c9400c09400bc94464882784882,
 0xd0e4009ce40074e400c0e40070cf8afddb62a06962a01900c54500c46d00e98e3c0c1340781b8e781b8e646b42642b42649342649b4268ca465c4b465c9b6ac94b8e78634e481b4c481b4a481b8e481b60481b5e481b00e58e4e443b6e443b,
 0x70cd7930341b4480b34064b38ce93b8f19d2609cc9609c31609c59609c51609c69609c49609c19609ce960bd3900c0cd00c05d00c06d00c13d00c0ed00e1866ab5497ef96b72c05926202b8ef9c25474e26874e24e74e27274e26074e200a8e4,
 0x8eedc28e341b8e60698ae8427420097ae8417af04378ec4376e04154782b42782b44782b7e283a78e54b8f18f27eb5635480338e64b378e5538f19ba8efdba8efd6a8eb4638ef96a8eb54a5e645b2c405932585b74140970dc3b6e283b70bc59,
 0x8ce93b8e305b4c24336a78cb70dc336e24336ad0f38f18428e202b8e201a8e141a8e80198e0c0b8e60198f181b8f19fb6ec83124400b2c400932580b8af1cb8af1da8aedc37ae8f38e488374a93b7ae95374140974402b7448827458837464b2,
 0x6e202a6e402b6e58837af0f378ecf37ef91378e50b66c8336424334c941b78e4f37264b26e64b34a341b50341b7ef91b4e24334e983b4c283b8ea8318e24336e48838f18c16e202b44802b40202b40201a40141a5e24338efdd36e60bb549c59,
 0x7ae8c978e4c97af0cb78eccb70cc4170202a70402b70588354202a4e341b7ae8917af09378ec93] 24 34 268435456 (.S [0x54644b5484c954649b5488c95478b25458595458095488b1547ccb547c93547cb3547cba5480bb54804b54809b42689b5488bb4484d18e88c98e88498e88998e88d15460bb5480c25460b34478c25488c344602b4460bb7e88c28e88c24460b3,
 0x202c0b3c305a2c40593c585b46644b46889b7a78115878cb58785358789358784b58789b58a4f28eb0f24678cb46784b46789b58a8f37aa8f34688f35888f34484f14478b27e88b242642b42649344642b44644b7e88ca44649b548cc958a8cb,
 0x46784b4684f27e8cf246789b78b14a6ab14a8cb0f25878cb58a8f258785358789358784b5884f27eb0f258789b58a4f25888f28eb0f24678125878123c30123c64093c080a3c08093c580b8e580b32400b3c400b2014098e400b2c400b8c405b,
 0x7cb0cb7cb0937cb04b7cb10b7cb09b8ef9628cd5628cb0518ced628cfd618cf9618f18cb8f19618f182b8f18517cb11b8c640a8f180a74842974140a742c0b8c2c0b00e85c002c0d00305e3c30598f19618efd618ef96158a84b58a89b548cf2,
 0x544c937c8d0b548c9b4684997e8c9b7e8c4a7c8c4a464c4a54649b8efdda8cfdd98f19db78a8917884917864937884ca78d4cb588c4978b0cb6ab0cb58a8c95884c98cd4c97e884b44282b44284b7e885258645258284b7eb0535888517cb11b,
 0x7ef89b8efc997c4c2a8e4c2a424c297c84298ef8298ef82b8efdf27c84ca7c649b8ef8ca8ef8c98ef82944842900890c42482b7c8492008497548491]) (.S [0x8aa93354983154984154985154981964a93376a9336ea93354992966a93370a9334264ba4484b97088bb5464c28aa8c25460335460435460535460bb54606b54601b5498c25474c25494c254a4c15488c34460bb7688c35288c36688c37088c3,
 0xbccd00bcbd00bc6d00bd3500bcc58acd7b66bc3166bc5b66bc5966bc4166bc5166bc1976cd7b6ecd7b70cd7b00cd7e74a8eb68a8eb54745972a8eb66a4c38acd3266984366c9316698c366bd324c94536694530094554c945166992b00992e,
 0x70cd317098c376c93370c9337484cb4264597284cb5e98315e98b95e98695e98195e98c176bccb76bcc376e13b76e1336ebcb96ebd3b6ebd336ebcc36ebcc18ae17a70bc4370bc5370bcbb70bc6b70bc6970bc1970bd3b70dd7970bd3370bcc3,
 0x3a645b6e603370dc397ce03b70603b769ccb74e13b8ce13b709c31709c59709c51709c69709c1976e13b709c397698c366986b66981b6e98336e98536e9d326e98c36e98c17098337098537098bb70986970986b70981970981b709d3270dd31,
 0x8c9c528f18527c1c337c1c2a7cdc2b4e283a6e28396e9c317cdc336e20336e202b6e203b8ce05370dc5170284270dc4178dc4178e0418d15c38ae5c38d15d28ae9cb78e8438ae84274dc4174e04178200a24200974484374485a242c0b324859,
 0x74745974746974e4e98ea8c976e8cb74e4c97474ca8ee8cb54a06b8ea9418ea01b74a06974a0198ee943749ccb74a13a749c6b749c69749c1b749c19749ceb8ee9398e9c5b8f19d38f193b8f18c18f19c38c60324e181b30181b8cf8337c1819,
 0x8ed1998ed19a8ecc5a662c1a66341a8e2c198e2c1a8ecc1970cc198ee01b8ee01a66606b66601b70601b70ccc170606b8c60698c60198cecc376601976e0c17664c3305c6b705c6b76e4cb68746b72d0e9545c695464bb002c1d00745e74d0e9,
 0x70d06b68cc6b])) (.X [0x8f0d528f01528eed518eed528ea93b8edd528ea8ab8ed9528ea8618ea8638ea9338ee5528ea80b8ea8e98ea8eb8ea8018ea8038ea94b8ea9138ef5528ea8d18ea8d38ecd528ea8c18ea8c38ea8b18ea8b38ee1528ea8e18ea8e38ec152011d57,
 0x8ea8238ea8db8ef1528ee9528f19518f19528f11518f11528ea8c98ea8cb8f15528ead528f05528ed5518ed5528f09528ed1528ea88b8ea8118ea8138eb1518eb1528ea8418ea8438ea82b8ea87b8ec5528ea8b98ea8bb8ea8698ea84b8ea819,
 0x8ed0d98e6c118eb0d98e6cb98e6c198f0cd98f00d98eecd98e9cd98e6c618ee4d98e6c018ef4d98eccd98e6cc18e6cb18e6cb38ee0d98ec0d9011c25011e0d011e15011c7d011d8d011e05011d3d011cad011ced011ce5011d858ea8818ea883,
 0x566cc36a6cc3546cc3686cc3366011586cc3366019646cc3766cc34e6cc36e6cc3366061406cc34c6cc3726cc34a6cc3366001526cc3446cc37a6cc3666cc3706cc3606cc35e6cc3006cc68ef0d98f18d98e6ccb8e78da8f04d98ed4d98f08d9,
 0x76a8eb66a8eb70a8eb4e6ccb4e6cbb4e6cd34e6cb300608500602500f0c40118c40110c40104c40108c400603500608d00601500602d00601d010cc40100c400ecc400603d00dcc400606500e4c40094c400f4c40090c400e0c4786cc38c6cc3,
 0x609cb370c13b70c13a00c13f8e9c818e9c218ef1398ee9398f19398f11398f15398f05398ed5398f09398ed1398e9c898e9c418ec5398f0d398f01398eed398edd398ef9398ee5398e9c018ea5398ef5398ecd398ecd3a8ee1398ec13958a8eb,
 0xd98400c06500f98400e58400c00500f58400cd8400e184609c83609c2378c13a74c13a8cc13a88c13a609ccb82c13a60a93a84c13a609c8b60b13a609cbb86c13a80c13a76c13b76c13a6ec13a609c637cc13a609d3372c13a7ac13a609cd3,
 0x669cd3669cc3669cb370cd3b669ce366c08366c02378cd828ccd8282cd826acd8284cd8266c16366c0bb86cd8280cd8276cd8266c13b6ccd8266c0037acd8266c0c366c0b366c0e300f18400e98400d58400c15500d18400c16500ed8400dd84,
 0x58a8f358a84358a8bb58a86b58a81b58a8fb58a90358a93358a91358a8d358a8c358a8b358a8e35eb15200b1577cdd83709d33709ceb8ee13a709ce380e18280c17b669c83669cdb669ccb6acd3b68cd3b669cbb76cd3b669d33669ceb669c01,
 0x5ab0ab5ab0635ab0037ab56200b08500b02500f16400b96401196401116400b56400b0cd00b0f501056400d56401096400b01500b04500b07d00b06d00b01d00b0ad00d96400b06500b00500f56400b0b558a88358a8db8cb15288b15258a8cb,
 0x88e18270c0cb82e18284e18270c08b70c0bb86e18276e18270c0617ce18270c13372e1837ae1827ae18370c0d370c0c370c0b370c17b5cb4238cb96a5cb55b6ab96a5cb4135cb47b5cb4ab5cb4635cb4035ab0235cb5628cb5625ab0135ab07b,
 0xec0500f5dc00ecb576e0db8cedc288edc276e0cb76e0f38aedc276e08b76e0bb76e10b86edc276e0fb76e1bb7cedc276e10376e13376e5c276e0eb76e0d376e0c38eedc276e0b376e0e376e17b00edc770c0db78e18278e18374e1838ce182,
 0x8e74b98e74bb8e74698e74498e74198e74a98e74618ef8e98e74098e74018ef4e98e74d18e74d38e74b18e74e172c17b00f1dc0119dc0111dc00eccd00ecf50115dc0105dc00edad0109dc00ec7d010ddc00ecad00edb500ec6500f9dc00edcd,
 0x3a70113a70413a70293a70793a70693a70198674e33a70a93a70617c74e33a70014474e37a74e33a70c13a70b33a70b10074e68e74818e74218ef0e98f18e98f10e98e74c98e78e98eace98ed4e98f08e98ed0e98e74118e74418e74298e7479,
 0x7a70cb6670cb8e70cb3864b17070cb6070cb0070850110e40070cd0078e400704500702d0070bd00706d00704d00701d010ce400f8e40070d50070c50070b53a70813a70217874e38c74e38874e33a70cb3a70c93c74e38274e36a74e38474e3,
 0x5e64b30064b63864813864833864217870cb8c70cb8870ca8270cb6a70cb5470cb5870cb38644338642938642b3864793864b938646938646b38641938641b8670ca8070cb7670cb4e70cb3864a93864617c70cb7c70ca3a70cb3864014470cb,
 0x100b400ecb400586500f8b400580d00f4b40090b47864b37464b38c64b33c64b35664b36a64b35464b36864b35864b33258693258197664b34e64b33258617c64b34c64b33258093a64b33258014464b37a64b36664b38e64b37064b36064b3,
 0x2c40217858837458838c58838858833258833c58838258838458832c40298658838058832c54817c58832c40097a58833858835e588300588500582500f0b400e8b40118b40110b40104b40108b400588d00582d00587d00586d00581d010cb4,
 0x8c182a8c202a8c242a8c1c2a01182f78402b8c402b88402b3c402b82402b84402b24402b4c402b7a402b38402b32402b7c64824c64835e64837874d38274d36a74d35474d36874d35874d33a684b8074d37674d34e74d34474d36674d37074d3,
 0x58341b1a30194c341b72341b7a341b00f06c01186c00341d00e46c00340d00f46c00586e3a68bb3868217870d38c70d38270d36a70d38470d33868115870d33868293868793868b93868198070d37670d33868613a70d33868017a70d33868c1,
 0x5e68bb0068be8c18118c14110118160118250119e50119750119d501196d01195d011a0d011a1501181501187d01190d011a0501193d0118ad0119b50119cd0118ed0118050119ed01199d011e340119c50118e501198501181f78341b8c341b,
 0x8870b28670b23a5c83005c85005c250118bc0110bc0104bc0108bc005c8d005c15005c2d005c1d010cbc0100bc00ecbc005c650090bc8c68bb6a68bb5468bb6868bb345c115868bb345c197668bb4e68bb345c614c68bb345c016668bb7068bb,
 0x7af02b7af07b7af0937af04b7af01b7af03b7af0ab7af1cb7af0eb7af0037af0d37af0c37af0e37af1da80f5da7aedc37aed7b8cb95b7aedbb8678b24270ab011a1632587b8ced8376d58176d98176c06176c0017aed832a44824854828c70b2,
 0x8cf5b18cf5338cf5318cf5cb8cf4eb8cf4e98cf52b8cf5298cf4018cf4d38cf4d18cf59b8cf5998cf4c18f19ea8f19eb8cf5238cf5218cf5c38cf4e38cf4e18cf5838cf57b7af0837af0238cf5e38cf5e27af0cb82f5e27af0337af08b7af043,
 0x8d15ea8d15e98d05ea8d05e98d09ea8d09e98cf4338cf4318cf48b8cf4898cf5638cf5618cf4438cf4418cf42b8cf4298cf47b8cf4938cf4918cf44b8cf4498d01ea8d01e98cf5db8cf43b8cf4398cf53b8cf5398cf5bb8cf4ab8cf4a98cf5b3,
 0x8c44218cb0218c20218c14218c3c218c5c218c48218c24218c84218c7c218c1c218c54218c98218c74218c68218c60218f18238c582184f5d384f5b38cf4838cf4818cf4238cf4db8cf4d98cf5718cf5d38d11e98cf56b8cf5698cf4cb8cf4c9,
 0x3e14220e14224c14223414223014228e14228d08d98d09e18d0a098d09618d0a018d09d98d09398d09b98d09018d09c98d09298d09998d08c18f1a138d09218d09c18d09818d0979011a168c40218cb8218cb4218c64218c78218cac218c1821,
 0x8301018301298300d18300c18300b183012183017b8301790106068504d98505618504b98504498506018505d98504f98505b98505018505298504d18505998504c18f0a0b8505218505c1850579881c320e182a30182a0c14222214222e1422,
 0x8301c38501c380e0b98701c380e0fb80e0f980e1bb80e10380e10180e0c180e0b10100f50101650101dd0100fd01013d0101bd01010501012d01019d011e040101c50100e50101858300818300d98300c98300f18300b98706038300f98301b9,
 0x7ae4197ae40180cc8180cc218d019b83019b85019b87019b2a3c2242542380ecf180ed6180ecf980eca980ed016ab87b6cb8216cd5716cb8116cb8796cb87b6cb8a96cb8ab6cb8616cb8636cb8017ad97188f5b38d018385018380e0f380e0f1,
 0x423c221e1003343c222c3c228c18114c642b6acd338909e384f16384f1cb84f19b84f1c38cf1da88f1da84f1da78edc37ad9618ef5b38c48828c402a8c642a8c782a8c442a8c14118c5c2a8c482a8c7c2a8c602a8f182a8c582a8c702a84f1db,
 0x5cac0084ac0098ac0074ac0060ac011cac0058ac0090ac0070ac5c547a5a547a3c547a56547a58547a42547a76547a2a3c632a3c0300547f5cb0215cb0115cb0795cb0a95cb0615cb0015c3c225a3c22323c223c3c22563c226a3c22583c22,
 0x5cb4a9325c610100f4007cf40080f40088f400ccf400e0f48478aa5878aa7678aa0078af8c78928c7c92243c238c487a324879323c6334647b8c64aa3c64ab5864aa32547b325caa8064aa7664aa3254634c64ab0064ac0078ac00acac00548d,
 0x2e588b585cb2865cb2805cb2765cb2305cb2485cb22c548b2e58aa8058aa3058aa4858aa5880fa8080fa7680fa6680fa7080fa587cf2807cf2767cf2407cf2447cf2667cf2707cf23a54238c74aa6ac13b8c70aa8270aa8470aa8c84aa8484aa,
 0x101be84e10b84edc38cf1cb8d057b88443a88443b8c608b88608b76608b3044397a608b8e608b60608b689d3382ed9b00f8cd00f8f50115f400f9df3a5c8b8860ba8260ba6a60ba5860ba8660ba8060ba7660ba305c634860ba825cb26a5cb2,
 0x84e8218d09d384e90984e9b184e99984e9ca8b09cb8d05cb8505cb82e4c18705c382e5c28705db82edcb82edc37abc016a9c016ab1536ab13b85013b8f0a028ef1628f19628ed9628eb0638ef56264a4c16ec9496ec8c100dd9500dd4d80dcc1,
 0x8cbc428c20228420225820224e20227a20226620228e20225e20228224438224428c24228224221220222420212424215e482324402320100b5e40238c74ba86e19b890c4188202a6a687a2c3c638ce8818d15d18ce8418ce90b8ce98184e881,
 0x5aaca9769d338e60838f18c28f10c23a708334141b2e141b345c2b8c744a3a704b7440227ae8215cb4014c54035cb4618f1a0286f1da3824428d013b84202a4474b32c40615898da5eb0da68c13b8ae8428ce8418cb0418cf4418ccc418c7041,
 0x84b13a8d09398cb13a8c74218c74c38f18238f1a138f18438f19398f18e982cc414c681b58a86182202a5898da586cc35eb0da586cd25868bb5868ca5864b35aac015aac615a30136698018f06028c64b28cc13b8f18aa56a8c35488c15658aa,
 0x58a8b366a8b170ccb158a81158a819766cc3766cd27668ca8300e34c141b8080da806cc3806cd28078ca8068ca8064b2609c01866cc256a8c35488c166a8c176e0c370ccc18c84fb8068ba58a80130141b806cc258a8bb66a8b970ccb95aac11,
 0x8700f36a6cc36a6cd25e9803585883] 51 71 16777216 (.S [0x8f188a8f108a8ef48a609c896074898ec08b7aec8b7698da766cc276608b769cc27698c28eecc276e0c37094c28cc0c260608b86c0c270c0c38c9cc28c9cc34e608b709cc3669cc166c0c18ecc818eccd98ecc418ed99a8eccd18eccc18ecce1,
 0x8f11b28f09b28ed98b8ed9818cb0818cb0418cb0f98cf5618ccd628cb0e18f19618f19b38f19eb8cecc98cecf18ced098f19da8cece18cb13a8c9c418ced3a8ccd3a8c9c8a8c748b8cd9818eecc98eecd18eece18ced3b769ccb769cd3769ce3,
 0x70cd7b80c0db66a8d986ccda80ccdb6680da6688d966c0d966bcda666cd26668c36670836678e282cce384cce366704386cce36670d38ccc818ccc418ccce174cc8174cc418ec53984ed8284cd8284e98374cd8288f56384f56374d98384d983,
 0x86cc4386cd838ac53b8f09618f09ea8a9d2a709d2970bd2b5898da7698da76e10380e1297080c28080c180b0d980ecd98080da8094da806cc38095228090c280ccc366b10180cd0376cd0370cd037088c3446cd3446cc38f11318ea9335498da,
 0x8af9db890c83890de3890e0b890c43890ce3010c8501121c010c45010ce586f1da86ecf18b0ddb86f9d986ece3010ddf88b13276b1318aecda7698da86ecc286ecc3766cd27668c37684d38aed0276b1035880fa5888fb4484d1447cd286c0e3,
 0x109dd84ecf20108f78478e20108f484ccf36678e100ccf67678ca769ccb4e6442589c4166788266b08384b0e388b08188b04188b0e18905638904e38905e28a9cc98a9c4184784284e8438ae8418ae9ca8aed3b8aedcb7cecc97cecf1]) (.S [0x2e14138e20238c5c298c5c198cbcb98f18438f18b98f18c18f18b18f19ea8ef4438f09eb8ed0b18ee4c18f09e28f05e38f05cb68ccbb68ccc372ccc366a4c16acceb8ef19a8f059a8f099a8ed19a8eccb98ee59a8ecce98ecd498ef59a8eccc1,
 0x5498c25474c254600154a4c15488c15460b366a8c166b0c1669cc16698c166a4c16ac0c360a8c260606366c0c36060b372601972c0c13a40223a10133a100b8e74215eb0c28cc0b13014133018138c60318c60298c60198ce4c18cc0c18cbcc1,
 0x56a8b368a8b35458615458095474b15458015488b18ea8b356a53b529cc26aa93368a93354981954980160a9335898ba5eb0ba68a8bb545c1158a8bb545c018ea8bb545cb356a8c36aa8c26aa8c368a8c35460115460bb54601b546063546061,
 0x9c0400980400e40400c00400bc045608035808032e08033a080330080300080600ac1400b0140008055630133a301300301600d06400301500300500c0642c40615658636858632c34622c301b2c300b3a58632c30018e5863605863005866,
 0x8ed0618ed0b16ad13a689cbb689c03689cc38ed13a689cb3689cb168c13a6aacc35660615660016aacea6aaceb5674635674036aad3b68ad3b569c01569cc3569cb25674b25660b26888c38ed1118ed1126888b28e88b200ac0400d40400d004,
 0x2c34093a580b2c0c0b4c58195eb00160300172bc0172d17b6a60016a98c34c601b00d17c00bd6500e57c00bc055eb1325e980300bd375898ba4c5c1b4c5c035e98ba6ad1336898b96898016898c16898b168bd3268c06168c13368c0018ed0b9,
 0x5860023030033040633a60813a400a3a580b2c340b2c4009]))) (.S [0x8d0602850602011a04010604010a04010e040101c70119ef8cf5e28cf1da7af1da00f1dc0119dc0111dc00fddc00f9dc00f5dc8cedc288edc27eedc27cedc200edc70119c40111c40101c400edc400fdc400f9c48ce19a88e19a80e19a00e19f,
 0xf9dd7ef9d900fdf68cfdd98cfdf18d11db8d11d98d11fb8d11f98d11f38d11f18d121a011a25011a1d0119fd0119f5011a178d0a0a011a1c01121c010e07])))

def N34 : ℕ := 29
def P34 : ℕ := 0x83826d6c6a69686766605d5c5653524744433231302f2e28251e1b0f0c
def G34 : Pg := (.X [] 5 6 64 (.X [0x6cad006cbd0070dc006c05006cc5006c15006c25006ca5006cb5006c0f360c0b0a0c0936141b0c140936182b0c14190c1423] 22 27 8589934592 (.S [0x26406938509b284c69284c81007067383c6338487b243c6100709400487d0048650050960070a400509500509d00506d00507500508500508d3854a32a50712a50890054a63858ab2c54712c54a12c54893658a9386cb33658713658a1365889,
 0x508c28447200447722385a38385938445900707500705d00708d00706f38406b384c83]) (.S [0x384c8326406938509b284c69284c81007067383c6338487b243c6100709400487d0048650050960070a400509500509d00506d005085005ca6005ca5305ca10060be3660b93660a1365cb23658033658013660b2365813365811365823365821,
 0x360802080801361013001005006c24001015001826001825001c36101c31101c3338203900703d00704500706f38406b])) (.S [0x60bc005ca70054a4005ca4006ca40064a40058a436509a32509a00509f364c82324c82284c82284c8326406a384c6938406900709d00706d00708500704700705738284a38203a101c3200704c00284c002437002434001c3400203400182f,
 0x6cb5006cd7006cc73658aa3654a22c54a23668ca006ccc0068cc0064a73660ba006cbc]))

def N05 : ℕ := 51
def P05 : ℕ := 0x85845b5a59585756555453504f4c4b4a4948474645444241403d3c3b22211f1e1c1b181714131211100f0e0d0c0a0908050403
def G05 : Pg := (.X [0xc87600c8be00c40e00c40600c52e00c8b600c52600c8c600c586] 1 4 2097152 (.X [0x340c00840c009c0c00740c00600c00780c006c0c00ac0c00b00c00b80c00a80c00bc0c00b40c24100b48100b08040338100b62100b46100b32100b3e100b44100b28100b42100b26100b3a100b30100b22100b3c100b36100b1e100b00100e,
 0x62300a62880a620c0a62340a62500a62840a629c0a624c0a62100a62240a62600a62440a62180a62780a626c0a62280a62b00a62b80a62a80a62bc0a62b40a623c0a00a40c00900c00c80c00380c00700c00c40c008c0c00640c007c0c00880c,
 0x5e100200480400c804001c04003804006404003004000c04003404005004004c04001004002404006004004404001804002804003c04629001628c0100c40662a40a62480a62900a64c40a621c0a62040362380a62700a628c0a62640a627c0a,
 0x5c4c325e4c3222101a52181a64181a1c181a18181a28181a4e181a26181a0c101a12181b12181a30181a22181b3c181a14181a4618020c0c025c18025e18025210024810026210024610024210024e10023c10023610025810025c1002541002,
 0x304f52284a64284a1424031c284a46284a14241b42284a4e284a30284a1424333c284a58284a5c284a00304c00504c00284c00ac4c5224326424321c24324624321824324224324e24323024323c24325624325824325c2432002437261823,
 0x4234624e34622634624c34623034622234625634625834625c34625e34621e346200a46400a06400c864003864008c64003464008464009c64009864007464006064006c6400ac6400b06400b86418240318241b26304a22304a1824331e304a,
 0x5e1c0264303b64302300c86f5e90215e1c0a5e300a5e100a5e280a1c303b1c30235e441a5e3c1a240c02640c020e0c02460c02320c02180c024e0c02300c02140c025c0c025e0c0200c5262824032824335234625034626434621a3003463462,
 0x3a1c0a3c1c0a3c100a5c5052581c0a58100a58280a5e34024e303b4e302330283b302823421c0a42100a42280a5e50525c30025e3002541c0a54100a5c1c0a5c300a5c100a5c280a461c0a46300a46100a46280a5c28025e28025c44025c1c02,
 0x4e6c214e100a3c743b36303b363023521c0a52100a3a303b52303b] 15 17 8388608 (.S [0x6cc66478db3c6cc16484f34278c14278d9648d0b4684c14684f14684d900c91c008d0d008d05008cc5008cf5008cdd64911b488d0100911e629119629002628c02483c03623c03623c02463c03003c0548447b223c0162447b46447b00447e,
 0x6460b900c8bc6468bb6468ba0068be6474d33a68b96480eb4074b94074d100c9040080bd0080ed0080d5008d0600c8c4646cc3]) (.X [0x3e4c8a26446326446b424c8a4e4c8a4c4c8a304c8a3c4c8a564c8a584c8a2a4c8a544c8a5a4c8a344c8a004c8f52447a50447a64447a38447a32447a3e447a223c63223c6b4e447a26447a26447b4c447a30447a3c447a2a447a54447a34447a,
 0xc89d00c84d00c8c500c83500c96500c97500c97d00c8b76458aa50509a4c509a56509a5c509a00a0ac00c8ac0058ac0098ac00acac0068ac00549f00a09c00509c00989c004c2500ac9c00549c00689c524c8a504c8a644c8a384c8a324c8a,
 0x5a6cc236607b00a4c400a0c40090c40070c400c4c4008cc40088c40084c4009cc40098c40078c4006cc400acc400b0c400b8c400a8c400bcc400b4c40068c464607100c8c600c94d00c92500c80500c87500c98d00c91d00c8cd00c81d00c93d,
 0x5c84f25e84f24878da3c6c3b3c6c033c6c733c70da6278da4678da4478da4278da3c6c235678da5878da5c78da5e78da5a78da526cc2486cc2366003366073626cc2466cc2446cc2426cc23660233c6cc2566cc2586cc25c6cc2546cc25e6cc2,
 0x8c3d008c0500c51c008d15008c1d008c9d008c25008c4d008c8d008c3500bd1c008c7d4684bb46843b46847346846346890a46846b4c8d0a468423468453568d0a4684d3008d0f4884f242783b4278736284f24684f2427cf2427823427853,
 0x488801488c7962b9225684fb5884fb5c84fb5270da00c92400900500909d00908d00907d52911a488c0362911a62911b488d0b4e911a488c9b4c911a488c23488cc3488c8b488cf3488cdb56911a58911a5c911a488c7b488cd300911f00911c,
 0x64c40364c402621c02623802627001626401623002628801620c02623402625001625002624c01624c02621001621002622402626001624401624402621802627801626c0162280262ac01620401623c01623c02487001629003488c01486401,
 0x64c5226290e36290fb629d226299226290c36290f36290db62ad2262b12262a92262bd2162bd2262b5226290d35878e35c78e362910b48642164100232100262a421629021628c21626421624c2162602162442162b02162b821624801624802,
 0x5eb8695eb8a15eb8995eb9315eb8215eb8895eb8515eb9595eb8095eb9695eb8d100bd7662bd4964c57b62bd1962bc6962bd0962bd3962bd3162bcc162bcd962bd5962bd6162bd7162bcd15e90e35e90fb5e91135e909b5e908b5e907b62a522,
 0x5cb0695cb1395cb0995cb0215cb0495cb0c15cb0f15cb0f35cb0d95cb0515eb96300b94d00c97400b87500b8e500b8fd00b86500b86d00b90d00b93d00b93500b8c500b8f500b8dd00b95d00b96500b96d00b8d55eb8395eb8e15eb8f95eb861,
 0x5cb50958a49164b14b58a43958a40158a47158a4e158a4e362b14b58a46158a51158a46958a53958a49958a42158a44958a4c158a48958a43158a4d958a4db58a4515eb14b5ab14b5cb14964b9635cb0015cb0715cb0e162b9635cb0fb5cb061,
 0x5a84f35a84db5a84d35e88015e890a5eb5095e8d135e8d0b5e8cc35e8cdb5eb13b58780162b0f35ab0f300ad4500acbd00ac6500ac6d00aca500ac9d00ad3500ac4d00acc500acad00acd55cac0162b95b5cacf95cacf100b95e62b90b5eb90b,
 0x56989b5698c3648cba00c8bc0098be0098950098bd0098a500989d0098c50098ad0098d55098915098b95098695098a15098995098c15098a900a13654a0d356a09156a0b956a06956a0a156a09956a13156a0c156a0a956a0d15a84fb5a84c3,
 0x54a53b5aa53b529c7900a53e4c609b64c51a628d0b628cc3628cf3628cdb00487c009c7c00607c003c075470da546cd3526c0162a4db5ca4db54a4db5ea4db5aa4db4c68914c68994c68a95478e35478c35478db5478d35a7cf25aa8f15698a3,
 0x4e607b4e6079529cdb4e6c01589cdb5c9cdb4e6c79009ce5009d15009c9d009cc5009c8d009cdd009c7d009cd564a53b529c39529c01529c7162a53b529c61529d11529c19529c69529c99529c21529c49529cc3529cc1529c89529c31529c51,
 0x64604b64604964603364603164605364605164b0c264b8c264bcc2529cc3649cc2649cc34e60394e60014e6071629cc34e60614e60194e60694e609b4e60994e60214e60494e608b4e60894e60314e6051589cc35c9cc3549cc35e9cc35a9cc3,
 0x46386a00383d00386500386d00382500385564383964c471648c7164386164382164384964385100c87664c469648c69644c6964a4c264603b64603964600164607364607164c4c26464c264606364606164601b64601964606b646069646021,
 0x5828325c28321828391828016230534630531828191828211828315c305354a4c33038235238534e38535838535ab0db1c30394638631c30211c30515c38635270da18240362304a46304a18241b26304a18243356304b5c304a1c304962386a,
 0x466001467801466c015c780162b8f34c4c6a466021521c23461c23581c235c1c23521c1a241c1b621c1a461c1a581c1a5c1c1a541c1a52283b62283b46283b141c194e283b141c2158283b5c283b54283b14180362283246283214181b282833,
 0x46849964bd72529c8b3c6c0336600356989b5c60013c6c0364c4035c989b466c793454935eb8db5ab0c342609b564c62467889464c7a626c01589c9b589c8b62b4fb64c57262b8c362b8db54700162a8e35c9cd33c609b3c608b5c100b5a6cd3,
 0x3c6c03386003326003300c0236600364640164600162b9096284f26278da629c39629c01629c19629cdb629c7962b04962b8495e9c015e9d115e9c195e9cdb5e9c7964bd3964c40364c53964c44964c57b64c472629c72626072628c73562433,
 0x54a493524822521c23544822541c23529c3b549c3b32602330101a320c02447803] 3 25 520093696 (.S [0x6270023844025470035a9d124e70014e88024e6c014e3c023c4c8b58849b5a849b284c03627c9962849962789962ac9962b09962b89962b4994e607b36607b54607b4e6003304c015c609b62609b300c0362601a5c601a54601b303c1a326019,
 0x58a4335aa43354481a54487a543c1b54447a524402521802526c0362a40162a48962a4315c6cd35ea4015ea4895ea431546c7b4e6c79549c7b544802544402543c025ea8015ea4da5ea8da62a4da62b8d962bcd96270db5a9cc35a9c8b5a9cd3,
 0x58608b58acc35aacc3547c9b567c9956509a56609a5678995aac9b5cac995cb0995cb4995c689a5c509b5caca156500a5650025c50022804025c50095c50225c100b5c1c232828035cac315c283b5c28015c28335c504a5c284a5cb04b582432,
 0x5a78d33c689a34609b5468995468c15478d15aa8d354689254488a544c8a386899384c8a54a4c352708952608a54a48b52788b54788b5a78895a44325aac33565033587889584c8b5a4c8b5a84d35c84d15a608b]) (.S [0x4e6c0364a402520c02529c01521802526c015244034e440358a489589c8958a40164b002589c01582402581802586c01584c03584c8b5cb0995ca4895c9c895cb0895244225844225c4422264421584c225c4c22324c2122101a32101a324419,
 0x62b04964c56164b03258243264c43264c43362243262a43358a43364a43164b03164c43364c54a64b14a64a41a52181a64c54964a41964a53a64b13a64c41a64c41b62241a62181a529c1b629c1b649c024e0c02]))) (.X [0x36283a14203a2a283b2a283a34283a141c2214101316100a24100a24100b64100a2e100a0e100a0e100b1c100a18100a18100b2c100a28100a28100b08080a26100b4c100a30100a22100b36100a14100a14100b20100b2a100a2a100b1e100b,
 0x9864008064007464006064007864006c6400ac64006864182c524830526430521c30524630524230523030521828333c305236305200305764283a2e283a1c283a18283b18283a1a283a2c283a28283b42283a40283a3a283a30283a3c283a,
 0x64303b64302364305364300b1c34532434625034626434622e34622834624234624c34623a34623034621a30333c34623634621a30535634622034621a300b2a346234346200305d00a06400c864005c64003864008c64003464005864008464,
 0x2e1c222e1c231c1c222c1c222c1c230e10134c1c233a1c22301c22301c233c1c22361c22361c2300c87700c874005c74008474007474006074007874006c740068741c30230038672e303b1c303b2c303b4c303b3a303b30303b3c303b36303b,
 0xc8c600c89500c8bd00c98d00c92d00c8b500c8a500c89d00c90500c8ed00c8c500c88500c8ad00c8d564345b64341364344300c86f2a281330385b3038133038432e345b2e34132e34432c30532c300b241013281c1320080a161c22641c22,
 0x4230533a30534030533c30533430533c385b42385b3a345b3a344336305336385b2e305330305334345b3434432e1c0b301c0b00c8be00c8b6] 21 22 16384 (.X [0xb09c004c0d004c7d2c549b00549e0054950090ac00543d00c4ac0094ac008cac0054a500541500549d00542500543500545500548500540d00547d4858ab6258ab4658ab2c54634258ab2c54993058ab2c54313c58ab3658ab2c54790058ae,
 0x4054533a54533054533c54533654533454532a50914854a32e54a32a50392a503b6254a34a54a34654a32a50692c54a34254a32a50112a50214054a33054a32a50315654a32a50812a500900909c004c05008c9c00809c004c8d004c3500ac9c,
 0x4a50934650932848692c50934250932848112848212848233a50933050933c509328485156509328488128480964585b2e585b42585b3a585b30585b3c585b36585b34585b2c2c522c283b2c28232c28432c280b6454532e54532c5453425453,
 0x2a402300a08400406d00401500988400402500405500ac8400400d5048834848832e48836248834a48834648832440692c48834248832440114c48833048833c48833648832440515648832440093448830048865050934850932e5093625093,
 0x56447b58447b223c0900447e504c8b484c8b264401464c8b404c8b3a4c8b564c8b584c8b2644092644796448232e48232c48233048233648232a48232440235040234840232e40236240234a40234640234c40233040233c4023364023564023,
 0x62080a62280a00c40f50400a50400b48400b64400b2e400b62400b4a400b46400b2c400b42400b4c400a4c400b30400b3c400b36400b56400a56400b2a400b00a07c003c0500987c00ac7c00b07c003c0d50447b48447b223c0146447b4c447b,
 0xc4dd00c48500c4ad00c4d500c40700a40400a00400c40400ac0400b804003c062e543b2c543b5650822c203a564c7a584c7a64503b2e503b2c503b3a503b30503b281c333c503b36503b503c0a4c3c0a563c0a622c0a621c0a62300a62340a,
 0x405c533a5c53345c53405c3b3a5c3b2e283a2e1c222e540b2c540b2e54232c5423481c0a48300a4a1c0a4a300a4a280a00c52600c52e5c180200c49500c52500c98c00c4bd00c52d00c51d00c4b500c4a500c50d00c50500c4ed00c4c500c4f5,
 0x3030523c60533660533c603b36603b30283a301c2250447a501802629061628c614858aa504882421c0a56447a4a3052622c5264c4526294516234526284516280516254636258aa625453561802461c0a46300a5218023a5c63345c632e3052] 26 29 64 (.S [0x646861305c5b305c63305cb3305c433460ba64383b643863643853645c73645c71645c616460ba6460b96468ba005c5d00c8bc005c75005cb5005c45345c59345c71345c61345c410068be3a68596474d33a68b93a68713a68613a68c13a6841,
 0x2e5841305c413058432c203a645cb16458396460b164584164283b64303b64586264305330585a6468636468c23460630068c464605964604100c8c6646061]) (.X [0x4680d3008d0700910400c904008d0400850400809d00808d00b1044880ea40743b6280ea4a80ea4680ea4074a340749b40748b0080ef506cd23a68935074d34874d26274d24a74d24674d24274d24074d24074d33a688b5674d25674d35874d2,
 0x488ca3488c134c911a488c23488ceb488cc3488c8b488cf3488cdb56911a488c83488c0b488c7b488cd300911f008c9500911c008c3d00c51c00951c008ca5008c9d008c25008c8d008c85008c0d008c7d508d024680bb4c8d024680eb568d02,
 0x62903b6295226290b36290a36290136290236291036290eb6290c36290f36290db62908362900b6290d300a1240090bd0090650099240091050090ed0090c50090f50090dd00ad240090d5488c9350911a488cbb488c3b62911a488c63488cb3,
 0x952500951d00950d0094c50094f564c52b62950162940900c52e627821626c215880eb4280bb42803b4280eb4280d3628cc3628cf3628cdb4a8c3962951b4a8d0b4a8c214a8cc34a8cf34a8c09628c39629519628c21628c096290936290bb,
 0x366021366051566cc3366009006cc63c6c593c6c393c6c693c6c213c6cc13c6c513c6c095884eb4278594278b94278394278694278eb4278c14278d94278514278d14678394684f14678214678094a8d094a8cf1468099468089568d024a8d01,
 0x64c4c26494c264606b6460696460b36460a36460136460116498c26460236474c264605364acc264608364600b6460ab6468c200605d00609500c8c400606d0060b50060a50060150060850060ad366059506cc33660393660693660114c6cc3,
 0x3c60bb64589364589164a0b164583b64c4b264c4b16458696458a36458a164589b6458996498b164582364588364588164580b645c61645c59642c3b64c45a64305a642c23642c53642c0b64605b64605964609364a0c26460bb6460b964603b,
 0x4c5cab0098bf00a0bc00c4bc005c150098bc0080bc0074bc0078bc0068bc64a0b9645c3964c4b9645c116498b9645c21645c0900c8be3434634a90632e2c53345c6b50546a4c546a56546a64a069645c6964c46964986964ac69645469646869,
 0x56a02356a08b56a0335cad4256a00b56a0ab56a07b00ad4750989350992364a1325098b350981350982350988b50983356a1325098835ca13250980b5098ab50987b00a13400992500981500ad3400988500b93400980d00987d6498ba4c5cb3,
 0x568c9b3a5cb356907b56908b405c533a5c53625c096480d26474d258ac9b6468ba6268ba345cb3345c13345c53345c835278d33c68ba00b83500b95f00ad4d00ac9d00ac8d00ac3500b15c00b95c00ac7d56a54256a12364ad4256a0a356a09b,
 0x64c4b964c4b164c41364c50364c48362586a62406b645c8164406964c52a64948364940b64946240688950508256a089504c7a64c52b64c4b164c4ba345c632e30523a5c53345c532e283a2e1c222e100a5ca43156a079564c7a56447a56547a,
 0x40749956a0314c4882345c13343033345c63343463343433345c6b2e30522e34523a5c53345c532e283a2e1c222e080a2e100a625c11625c0964805164283a641c22645821645c816458816440136498816440236468816480a1648099648051,
 0x56a099] 1 21 260046848 (.S [0x56a09956749958ac9b56549b5654a256a0a334488b3448334c68914c48224c402350509264aca164ac9964aca964ac22505c934c5c93345c935058934c58933458932c48222e4822645c232e58214c5c234c5c832e40232e400a2e540b56540a,
 0x52683152a03352a0d350683150443350688a50688952a03350443250503350509a504c8b504c33524c3352749b50749b58749956a499]) (.S [0x64c4d264c4d16468116480d26474d234488250688264688234588234508234401364a09164a01164a0814050523a505234505262488264c482625882625082284053505c83625c832e4051345c832e4022645c2164a00a64080a64100a64540b,
 0x64c4a36480a364c4ea6480ea4074a36474926274916274a36274a164c4e96274b23a58a33a58933a589264c49364c4926258916258926250926274916268936268916268a36268b33a68b35074915068935074d2506812]))) (.S [0xa53c00c13c00c53c00b13c00b93c009cc700c4c40094c4008cc40084c4009cc40078c4006cc464c4c1649cc100c8c664c47264c47164587364587164c4b2649cb2649cb16460b26460b100c4b46458aa6458ab4e58aa3058aa3058ab0058af,
 0x60b96262b96200b96700c52f00c52c00951f62911a00911c00c51c00951c628d0a4a8d0a008d0f6284f24a84f24684f26278da4a78da4678da4278da626cc24a6cc2466cc2426cc23c6cc260b14a62b14a5cb14a60a53a62a53a58a53a5ca53a,
 0x62bd2100c52500c57d00c58700c58400c17762bd7200c17400c57400bd74])))

def N15 : ℕ := 62
def P15 : ℕ := 0x87866967656463615e5b5a595857565554535251504f4e4a4845444241403c3b2c2b2a29282625232221201f1e1d1c1b191817131211100e0d0c0a090804
def G15 : Pg := (.X [0xf50e00f4b600f4f600f1a600f1ce00f00600f4fe00f4ae] 50 51 2147483648 (.S [0x7abd6300bd4500bcf500f57c00bd6500c97e00f4ff7aa50b00f4fc00a4fe00a50d00f54c00a4fd7ab54b5aa4f900b54e60b5497ac16b60b4f964c16964c1497ac98364c0f900c96d00c97d00c94d00c98500f59400c8fd66c9797acd9300cd96,
 0xf50d00f4f700f5077aa10300f4f400a0f600a0f500a10500f54458a0f17ab1437ab14200b1465eb1415eb0f1]) (.X [0x66a80168c96b68c94b68c98378cd8b78cd5378cd7300f19f66c8d366c8c368cd9366c83b66c96b66c94b66c98366c88b66c82366c82b66c8e366c87366c8eb66c84b66c86b66c86366c80b66c8cb78cd9266c81366c80366c80166c85b66c87b,
 0x66b879624c8a624072623c726268ca66c43966c48966b82962142266c46966c47166c46166a86166b86166c4c166b8c166c45966b85966a81166b81166c4c966c42162080a66c40966b80966b40166c001] 12 15 8388608 (.S [0x781412780c1200f01700f0041a30030030064230136c30136a30136e30137830137030133e301300303500302d00d86400301d00300d00d46400dc6400f06400301500e064003005423c631e30311e3029203c63783c631e30011e305b003c66,
 0xf18500f08d00f03500f02500f13500f02d00f1b500f07500f0ad00f08500f18d00f01d00f09500f0bd00f00d00f1ad00f1bd00f01500f1c500f09d00f19500f5e400f0fd00f0b500f05d00f07d00f17578340200f00728301b781c12781812,
 0x70dca170dc9170dc1170dc997ae1bb70dc7900e1be70cd317ae19b70cc5978e19978e16978e14978e18178e03178e13178e0a978e08178e18978e06978e01978e1b978e09978e1917af1c378e0f978e0b100f03d00f19d00f16d00f10d00f14d,
 0x6ed8696ed8196ed8616ed8a16ed8916ed8096ed9a978ddb36ed8116ed8997addb36ed8f96ed8b16ed85900dd6d00dd4d00dd8500e9bc00ddb500dcad00dca500ddad00f5bc00dcfd00dcb570dc3970dc2970dca970dc8170dc6970dc1970dc61,
 0x6cd54b6ed54b00d54e00d56d00d54d00d52500d5756cd4396cd5496cd4896cd4716cd4a96cd4816cd4a16cd4916cd4997ad9ab6cd4f96cd4b16cd47900d9ae6ed4696ed4196ed40978ddab6ed4116ed4596ed8396ed9696ed9496ed8896ed8a9,
 0x6ab4b16ab4596ab5216ab4797a950a7a990a7a910a00f50f60a50b5284a95284815284695284195284a152840964a50b7aa50b5284b100a50d00a48d00a47500a4ad00a48500a46d00a4a500a49500a49d00f54c00a4fd00a4b500a45d00a47d,
 0x781809781409783809785409784009780c09783009784809785c097808097af00b787c09785809782c09783c0974dc0b74dd935a90a95a90a15a90b16ab4896cd56b6ab4716ab4a96ab4816ab4696ab4a16ab4916ed56b6ab4997ad56b6ab4f9,
 0x6e080a7a080a3e080a002c3d00a45c00445c002c2500385c00545c00505c00485c005c5c004c5c00f45c007c5c00585c003c5c161c0a662c0a5a2c0a522c0a602c0a16100a622c0a2e2c0a642c0a7a2c0a5c2c0a002c0f781c09788409784409,
 0x6c3c5a1e2c0b6e3c5a783c5a643c5a1c2c3b5a385a52385a22385a2a385a28385a24385a1c2c0b6a385a6e385a78385a70385a26385a64385a7a385a3e385a2c385a1818091814092a300b20300b24300b1e300b42080a6c080a06080a6a080a,
 0x7a140a2c140a0070cc3864ba0064bf0070bc0064bc005c5f22380b785432784032783432784c327af0320c140a78180a70180a243c231e18091e100a1e1409203c0b420c126c0c12180c126a0c126e0c127a0c123e0c125a3c5a603c5a1e2c23,
 0x763c32743c3276182a74182a70182a1e182a6e445a78445a70445a64445a78b42978a42978302a78482a783c2a78cd6b78cd4b78cd8378cd3378cd937af19a6c301a6e301a5a140a52140a76140a74140a6c140a20140a6e140a78140a70140a,
 0x2c447200447778dd6b70dd6b6eb4596e341a00f4ae00f48d00f42d00f5b500f47500f4ad00f48500f46d00f41d00f46500f4a500f49500f40d00f5ad00f5bd00f5e500f5c500f49d00f4fd00f4b500f47d00f4ef7a74e20074e400f4e40070cf,
 0x6c488a2444732444836a488a6e488a26488a64488a7a488a3e488a2c488a24445b00443d00442d00548c00448500508c00488c004c8c5a447252447260447276447274447222382b6c44722a44722240726244722844726a44727a44723e4472,
 0x7a54a23e54a22a505b4854a22a507b0054a700b4a40094a40084a400a4a400c0a400eca40098a400d8a40054a400508500501d00d4a400dca400c8a400f4a4007ca40058a40090a428447328445b00508f5a488a52488a60488a76488a74488a,
 0x78549b64549b7a549b3e549b2a4c5900548d0098ac00547500548500546d00546500540d00f0ac00e0ac00549d00c8ac00545d00547d5a54a24a54a24254a25254a26054a24c54a26c54a22a50736254a22a50636a54a26e54a27054a26454a2,
 0x7a84aa7aa4aa7ac0aa7a548b7a98a97a98aa7ad8aa7a54737a54837ac4aa7a546b7a54637a540b7ad4aa7adca97af0aa7ae0aa7ac8aa7a7caa7a58aa7a545b7a90aa7a547b5a549b52549b60549b6c549b2a4c712a4c8162549b2a4c696e549b,
 0x42406b52406b60406b20343162406b64406b3e406b00406e5a4c83524c83604c836c4c83624c832640696e4c83644c833e4c834a910a4c910a4884b37a95097ac10a7a99097a84817a84697a84197ac90a7a84b17a91097ab4aa7a94a97a94aa,
 0x7ac0b17a58897a58297a58717ac4b17a58617a58a37a58a17a58917af0b17ac8b17a58597a587900f4b670343200f1344c94ab4c94b300992f4c95224a90b300c06c00343500d86c00c46c00341d00d46c00dc6c00f06c00e06c00c86c5a406b,
 0x64508a28445b5a58a35258a36058a32c50897658a32c50292c50712c50812c501b2c50612c50632c50916e58a36458a33e58a32c50592c50792c507b00582d0058ad00588500586d00581d0058650058a500589500589d00587d7ab4b17aa4b1,
 0x6c341a6c341b6a341a6a341b7a341b3e341b5a58935258936058937458936c58936a58935aa4fb60a4fb527c8b527c73527c8362a4fb527c6b527ca3527c9364a4fb527cb3527c5b527c7b7aa4817aa4697aa4f94c58aa76508a2844736e508a,
 0x5aa4936eb54a78b54a70b54a64b54a5aa45b5aa47b5aa4fa60a4fa6ca4fa62a4fa527c6b6aa4fa6ea4fa78a4fa70a4fa64a4fa00b4fc0084fc00a4fc00c0fc00c4fc00c8fc7ad8f97a7c697a7c197ad4f97adcf97af0f97ae0f900f4fe42341b,
 0x64c58264c06b64c0a364c09364c07b00c9876cb4296cb4696ed96b78d96b427c69427c1960b47360b48360b46b60b4a360b4936ec16a78c16a70c16a64c16a60b45b60b47b60b54a5aa48b5aa42b6cb54a5aa4735aa48362b54a5aa46b5aa4a3,
 0x741c226c1c220e100b6e1c22781c22241c212438396048727648722438237448726c487224380b6e487278487264487224385b7650722848716aa469784c7226385b2648736e4c9226485b00c87500c98d00f19400e19400c85d00c87d64c083,
 0x6e546a6e406a6e505a783c62764032784c5a70c98378589a6c48626e486278486260487b76487b74487b6c487b6e487b64487b7650932848292848616e50936450932848796e4c6a784c6a70c98b28488178c96b78c983242c0b6e485a78485a,
 0x6c141262c05962445a62385a6e1c126e14127af1ba66c85976dc2b74dc2b6ed82978406a7af09a7af1327898b378c46970c48970c47170c46978e18b7ae18b70c4b170c45970c58278dd8370dd836ec0596ec0797af05a78585a78581a6ec069,
 0x7a0c0b7af01a7a7c1b7af01b7af1bb7af18a62588b7ac4b27ac46a62586a64406a64c06b60b46b62b46b5aa46b527c6b3e341b6ec0796e407a6ec8796e50626e3c6276e8796cb4296c3c2a7af18b7af00b64c059763c2a6c406a78c4b16c1c12,
 0x78c07978c16a78b96a7a2c0b76c88374c88374407a6c407a6e407a64407a78c07978407978c87978488378480978d49178487b5a442b78b48978442978d88978488a78440978d43978d56b78d49178d4597af0897af00b7af1a97af1bb7af05b,
 0xedd676e88276d88276dc836e4c836e549b6e54a26e4c9274487a74d87b74d8836c48836c487b6cd49374487a741c2a74402a74482a74d87b74d82b6c402a6c482a6c3c2a6c1c2b6cd43b76dc8374dc836ed8817adca97adca174c07b6cc07b,
 0x78d57178b85978b96a78dd6b6eb42a5a442b6cb4896c44296c440b78d88a7ad88b6c443a6c383a6ed839221c0a6c1c0a6e1c0a241c09242c0b6c48596cc48b6cc47376d8716cc05b74d83974d98176e9b374d98974d89100e98500e9b500e98d,
 0x7af0737af1aa7ad8737ad45a7af1b37af0717af05b7af1b27ad80a7a44737a440b7af08a7a445b6ab85b]) (.X [0x7a487a3e487a2c487a58487a48487a343c63343c62303c63503c621e303b363c625a3c62523c623c3c62383c63383c622a3c623a3c62563c62283c63283c62243c63243c62543c621e3013403c627a3c623e3c622c3c62583c62483c625c3c62,
 0xf4a4007ca40058a400b0a40090a428483b5a50925250926050926450927a50923e50922c5092485092005097343c13303c13383c1350487a5a487a5e487a52487a60487a3c487a243c2b38487a2a487a3a487a24407a28487a243c1340487a,
 0x7a549b00f4af2a483b3c54933e54933454a23054a26854a25054a25a54a25e54a26054a23c54a23854a22a50632a50934054a26454a27a54a23e54a25854a22a507b00a0a400b4a400bca400a4a400c0a40078a40054a40074a40080a400c8a4,
 0xf58d00f55500f51d00f4cd00f5e500f50500f59500f40500f56500f5257a584b00f4b734482b50507b5a507b40507b7a507b58507b48507b38482b3e547b3a50633a50933a507b38503b00f4b40090b42c504b0058a77a54837a54537a5443,
 0x52509340783b403c2b7a483b487c4b4050933e483b3a542b3e504b3c483b2a3c2b40548340549b5050634050633a483b7a50637a509300f50e00f4d500f4c500f5a500f54500f59d00f56d00f52d00f57d00f50d00f54d00f58500f4e500f4ed,
 0x6050935850935a5093487c2b5e5093487c3b5050933e3c2b7a3c2b48589b50548350549b] 29 61 65536 (.S [0x7ad0e97a74397a743b7acce97a74297a742b7a74e17a74e37a74a97a74ab7a74817a74837a74517a74537a74497ac4e97a74637a74917a74937aa8e97a74417a74437a74c97af0e97af0ea7a74117a74137a74997a749b7a74037a74797a747b,
 0xd0e400703d0070dd00cce400702d0070650070950070cd00f0e400701500c8e400700500707d3a70d96674e35a74e34a74e34274e35274e36074e33a70a96274e35474e33a70c97874e36474e34874e30074e67a74d17a74d37a74c17a74c3,
 0x5e70d36070d338682938682b3868a93a70d36270d33868615470d37870d33868114070d36470d37a70d338680138687938687b6874ab5074ab3a54395a74ab5e74ab6074ab3a54293a54513a54497874ab3a54116474ab5874ab0070d50070c5,
 0x3460633460615468c37868c33460133460114068c36468c37a68c33460015868c34868c35c68c30068c67a543b7ab4a97ac0a97a542b7a544b7a54637a54937af0aa7a54137ac8a97a547b3a68c33a687b386c913868c16870d35070d36670d3,
 0x303c395a607b5e607b60607b303c2938607b62607b56607b54607b78607b303c1164607b303c0158607b5c607b00603d00602d0060ad00608500606500601500607d6868c35068c33460396668c35a68c35e68c36068c33460a96268c35668c3,
 0x5460637860633030114060636460637a60633030015860635c606350707b3a707b383c63383c1340707b7a707b343c2b683c2b503c2b5a3c2b5e3c2b603c2b383c2b623c2b543c2b783c2b403c2b643c2b483c2b5c3c2b34607b68607b50607b,
 0x7a687b58687b5054535e54535854533430136830135030136630135a30135e30136030133830136230132430135430137830134030136430137a30135830134830135c30133460636860635060636660635a60635e6063606063386063626063,
 0x7ab0917a702b7a70637a70937af0e27a70137a7003661c126624123a407a40703b7a703b48703b684812240803781c1278cc1178241278c41178a81178201278b81100f0173a48833a48433a4c927a3c2b50687b36687b5a687b56687b40687b,
 0x645d0070ce56484240682b48682b7a90414e203b684c43564c43264841404c437a4c434e4c43484c4368749b50749b56749b3a4c4140749b7a749b4e749b48749b3a6c915a74935274936074933a48433a4c927aa0917abc917a74917a8091,
 0xf10d00f14d00f18500f02d00f0e500f0ad00f0ed00f04d00f18d00f06500f09500f15500f11d00f04500f01500f10500f19500f5e400f00500f16500f12500f07d00f17500f00f782c0b002c0d00f05c005c5e005c5d325c590064be0064bd,
 0x5a14125e14126014121214126214125414124014126414124814125c141278d01178a011781c1178b41178bc1178c01178141178241178481278a81178801178c81178b01178901100f0d500f0c500f1a500f14500f03d00f19d00f16d00f17d,
 0x284c00804c00c84c00f44c00b04c00904c68243a66243a5a243a60243a62243a54243a40243a64243a48243a5c243a00243f681c2a501c2a5a1c2a5e1c2a601c2a121c2a621c2a541c2a401c2a641c2a481c2a5c1c2a6814125014120e1412,
 0x78cd9378cd71002804002404003004004804003c0478600178b40178c00178300278300178480278480178a80178800178c8017af003789001783c02783c0100f00678544a50284b5e284b14240358284b00a04c00b44c00bc4c00c04c00544c,
 0x78d14178d16978d16b78d17978d10978d14978d14b78d18178d18378d0a978d09178d11978d04178d10178d19178d1937af1a378d16178d12178d07900f1a6684812683c1266c44966c55166c57178cd6b78cd4b78cd8378cc4978cd8978cd51,
 0x64c07968c8c168c94168c83968c96968c97968c90b68c90968c94968c98168c8e168c8a968c84968c89168c95168c91968c9017ad19368c80168c96168c92368c92168c87968cc4b00d19d00d16d00d10d00d14d00d18500d15500d19500d125,
 0x60b43960b52960b50960b54960b4e160b4a960b44960b49160b55160b5017ac16b60b40160b53960b47964c0c164c14164c03964c16964c10964c14964c0e164c0a964c04964c09164c15164c11964c1017ac98364c00164c13964c16164c121,
 0x7ab10a7a910a7aa0617aa10a7ab50a0084e500a90c00f10c68a50b52a1095aa50b5ea50b5284e164a50b7aa50b7aa50a58a50b00a50e60a50b60a4e37ac14a00a50d00a4e500a49500a50500f54c00a5255aa4915aa52100b54e60b4c160b541,
 0x508d0250801350809b50807b00a1075030027a30037ad14a7ab54a7ac94a5aa5035291017aa1017a80397ab5017aa5017a80297a80497a80617a80417a80117a80017a91017ad10a7a950a7abd0a7ac10a7aa90a7a8d0a7af10a7a85037ac90a,
 0x5eb07b00bd6758a0c35eb14260b14360b14258a0e358a0eb58a04b58a09378b14258a01364b1427ab14258a00300d14400b54400bd4400c14400ad4400a11d00f14400c94400a00500b14450803b50802b5080ab50808350804b508063508093,
 0x5aa1037ab5425aa13b5aa07b5aa11b60b0e360b04b60b11b7ac16260bd4360bce362c17a60bd6364bd4364bce364bc4b7ac97a00bd2d00c17c00c57c00c97c5eb0d35eb0e35eb04b5eb09378bd625eb01364bd6264bd637abd625eb0035eb13b,
 0x7ac1425a3c025e3c02563c02583c025a951960b51b00f5545ca84900b95662b84962b9517ad1217a90497a90414880c34880e348804b4880437a91024880035a8d025a910162c04b56a54256a0935aa0c35aa03b5aa0e35aa0ab5aa04b5aa093,
 0x60b44960904964c0495e480256203b5a90e34a84e34884e35a803b7ad1425a70c34870c3504c9340243b7a28037ad04a7a243b7af04a64a0e37ac942506c8336407a36488336487b4a8ce37a951a60951950243b50242b5024137af15260a0e3,
 0x5a483b5aa4915a70925a487a5a60aa7ab4397ab54b7ab4a97ab4917ab4797ac16b7ac9837aa0c17a60a97ad0c37ad0417af1a27ad1936890437ad1225a60025a3c025a90c34860026890025a90037a90017aa8035424035a243b5aa849482403,
 0x7abc797a487a7ac0c17ab0c17a607b7af0c35e243b64c0e15874c33a607b7874c17874e278c8e178a0c178a0e378a0eb78a06178a0117af1427abcd17abc397abce17abc497abc917abc797af1417af17b7af0e17af0e964b4e378744278d043,
 0xad3f5e9c3a569c3a509c39501c2a5014125ea03b56a03b509c3950483b503c2b50487a503013503c6260b4e156483b56487b58ac9158487a5eb07950483b5e483b5aac395a9c395a483b56a4937a48397ab4917abc917aa4917ab0917a3c3b,
 0x5e70d35e94e35e68125068115ea0135030137abd297a94e17ac12b7ac1425068c260a0c250606378a0c358a0c35060823a60815074833a407a3a707b5870c35eb0e378b0e258707958707b5e9cd35ab0c15ab0e15ab15a58ac7b00b55c00b15c,
 0x7af1637af0c27ab0c27a68c37af0d27abcd3]) (.S [0xf1ac00d54f00f19468c98278c98200c98768c16a78c16a64c16a68b54a60b54a78b54a64b54a00d14c00b54c00c14c00d54c00f14c00c94c6aa50a78a50a00a50f7aa5097ad5097af1097af0b27af0b17a84ea7aa4ea7ad4ea7af0ea7a74b3,
 0xd19578d19178d19300f1a600f1a500f19500f1c778e1ba00f1cf00f1cc00e5bf00e5bc00f1bc00e1bc72ddb278ddb200ddb772d9aa6ed9aa78d9aa00e5ac00d9ac00ddac]))))

def N25 : ℕ := 71
def P25 : ℕ := 0x89886f6a69676564636261605f5e5d5a59585756555453504f4b4a48454441403d3b383332312f2e2d2c2b2a2928272625232221201f1e1d1c1b1817141312100f0d0c09080500
def G25 : Pg := (.X [0x116060118f601191e] 28 29 16384 (.S [0x58250114b400586d00585d8a64b38a64b23258590064b62e38298a5c73005c2d005c65005c750114bc345c618a68bb0068be3868613868b98a70d30064b50114cc00645d0070ce0070650070bd0070d50114e40070cd8a74e33a70c90074e6,
 0x1142501141f8a301b00301d011464005c6601142f8a382b0114178a2c138a34232c34218a586b002c1501145c00585e]) (.X [0x4e74c3385ca18c74c38c74a38c74db8c747b8c744b0118ef5e74e26074e28274e24e74e27274e26874e25074e27674e28074e25474e27c74e28474e23a70a13a70bb3c74e38c74e27874e26274e27e74e25674e23a70d37074e25874e28674e2,
 0x78ecdb7674db7274c37274db6274c36274db5474db5e9cc35074c35e74bb5074bb3c70bb3c70d3] 60 62 1024 (.S [0x78e4717ef1cb78e48978e4e178e4e978e4d178e49978e43900f1ce7cf1797cf1817cf1cb7cf1c97cf1417cf1db7cf0517cf0a17cf0417cf0d98cf9e37cf1d17cf1017ef9e37cf0897cf0e17cf0e97cf1497cf0d17cf1c37cf1c17cf0997cf039,
 0x72c50172c4e172c4e972c54972c4d172c49900e57d00e58500e5a500e54500e55500e50d00e51500e4bd00e4dd0119cc00e50500e58d00e4e500e4ed00e54d00e4d578e57978e5a178e54178e42978e45178e4a178e44178e4b978e4d98cf1cb,
 0x62a8e962a81962a8d162a89968c54b5ea0615ea0a15ea0b98cbd435ea0715ea0895ea0195ea09900bd4500bc6500bca500bcbd01197c00bc7500bc8d00bc9d00e57e76e58b72c5517ce58b72c50972c46172c4a172c51172c4b972c4d98ce58b,
 0x119150119e50119050119950119fd01181d01194d0119c5011a2d0118fd8ce9420119478cd18a56a91374e5437ef9db78e58368c55376c55362a8297cc55362a90962a86162a8a162a84162a91162a8b962a8d98cc55362a90162a8e162a849,
 0x8ca4498ca4198ce14a8ce1498d15498ca43980a94a54a42b54a50b54a46354a44354a4bb8ca94b74a94a54a50364a94a7ea94a54a4e354a41b56a94b54a4d38aa94a54a49b8ca9490119850119a50119dd011a050119550119f501190d011865,
 0x8cfd528ca8e38ca84b8ca8eb8ca81b8ca8d38d15528ca89b8cc95272d1817ee58372c14a60a42b60a4a360a44360a47378c14a7ec14a60a48b60a44b70c14a8ac14a60a43b8cc14a8cc1498ce5498cd1498ced498ca4298ca4418cf1498cfd49,
 0x8cece98d00e98c742b8c74298cf8e98c74a18c74438c74418c74bb8cfce98c74e38c74498c74d38ce0e98d14ea8d14e98c749b8c74998cd1528ced528d01528ca82b8cf9528ca90b8ca8638ca8a38ca8438ca9138ca8bb8ca8db8ce9528ca903,
 0x68890b54890b7c890b74890b7e890b56890b8a890b4484f900890e6074a37674a38074a37c74a37e74a33a50497074a38a74a38c88298c89098c88618c88a18c88b98c88d98ce9118c89018cfd118c88e18c88498c88198c88d18d15118c88f9,
 0x808d0080d500803d7685038085034280295485037c85034280614485034280b98c85037485037e85034280195685035285037085038a850300850601010c00842d00f90c0084650084bd00850500fd0c00841d0084d501150c0084fd00843d,
 0xf4bc005c1d00e0bc0114bc0080be007cb50084fe60688b72688b76688b80688b7c688b78688b7e688b70688b8a688b3444397680d38080d34068297c80d34280d34068617880d37e80d34068894068197080d38a80d340683900802d0080bd,
 0x38683b8a34232c34218a586b0058250114b400586d007cb642682b4484d342683b605c73725c73765c73805c732e3829745c73785c737a5c732e3819705c738a5c7300ecbc0100bc005c2d00f8bc005c65005ca500e8bc005c7500f0bc00fcbc,
 0xedc40101c400e02d00f9c400e06500e0bd00e07500f1c400fdc400e01d0115c470c02b70c0a370c04370c0bb70c0737ee18270c04b8ae18270c03b00e187261c1b60443b72443b76443b80443b7c443b78443b7e443b70443b8a443b26443b,
 0x78edc38af1da78ec3b00eda500f9dc00edd500f1dc00fddc00f5dc00ed5d80edc276e02b7cedc27cedc376e10b76e06376e0a376e04376e11376e0bb8cedc276e9c276e07376e1037eedc27eedc376e04b76e01b76e14b8aedc276e03b00edc7,
 0x8afdf27ef83b7ceca37cec437cecbb8cf9da7ef9da7cec4b8af9da7cec3b7af0637af0bb7af0737af01b80f9cb80f86180f81980f9da8cf9c278d18178e1837cf1c378e04378e03b78ec2b78ec6378ec4378ecbb78edd378ec737af1da78ec1b,
 0x114d50115c501149d01143d8a282201142700f1d672382b80382b78382b8a382b80504b7e504b8a504b56a50b56a50368ad498cd1098cd1498cd1828afdd38afd938afc390115ff7ee8197ef8637ef8a37ef8437ef8bb8cfdf27ef84b7ef81b,
 0x7e203a00203f721c2a141c2a421c2b421c2a101c2b101c2a781c2a401c2b8b00398a1c298af8398a203a8af0398a703a8a4c3a8a28190115dd01160501142d0114650114450115150114bd0114dd011a2c0114750115050114e501144d01141d,
 0x101358b01cb8b01db8b01f18b01f38b01d38b01fb8b004901160680202a8b002a8b00290116068024421824427e244212201b8a244200e45400985414201b8a284200284700e44400284401184400244472203a80203a14203a7c203a78203a,
 0x8afd3374c8618ce9938ae99300e94500e9550119d400e90500e9957ae8617ae8b97ae8717ae8197ae93100f5d67ef4617ef5d17ef4197ef53180fc6180fc4380fc4180fdd180fc4b80fde980fc1980fd3180f8410101f50101d50101fd0101ed,
 0x38301a52301a34301a34301b00301f8ae8718aa0198a84198a30198a88198a5c198a6c198d141b8a38198a381a8a80198ac8198a70198a68198a98198a4c198a4c1a8a842a8a302a8a882a8a802a8a141b7ee8198afc618afcb98d15fa8afc19,
 0x2e5062445c62365c63365c62745c62405c627e5c62385c63385c622e301b345c6200a064005064005c64006c6400386400446400706400304d006864009864004c6450301a42301a44301a2e301a2e301b36301a8c301a74301a40301a64301a,
 0x50509a4c509a00a09c00509c01189c504c8a4c4c8a004c8f4470d34470db0088e40070dd0118e4386cd20070d774381a4c381b26381b5044724c44722644725038627438622238621c301b4c38622638624468ba3868ba505c63505c622e5061,
 0x8024198b004b4c281b8d14428d151176ad038a28198ae4538ae44278e4417cf04144846380f84180244256a9038d15c28d15d25685038c4c1b8c301b8ca4617ee8b98c84638c841b8d150a8c706376d10b74a9438c6c638c88db446cd27480bb,
 0x8c84618c88618c301b8ca4618d14628ce86374c861743863745c7374301a745c1a8ce81b74381a74c81974981b4c301b74a0635098618ca0618c301b5050634450638c50634c506328304a18241a8a890a8d15098d15118a884a8d144a803049,
 0x76806252806152806376a46176a5018ced498ced018ca5017689035289038aed118a89018d15db8d15118d15038cec1a8d141a8cc81b8d15118d159264301b8ac8627684637688628d15118cec62]) (.X [0x8afdab8afd6b8afdbb8afdeb0115ff7ef82b7ef8637ef8b37ef8f38afdf27ef86b7ef8cb0101f400f82d00f86500f8b500f8bd00f9bd00fdf400f81d0115f400f86d00f8cd010df480f9e27cf02b84f9e37cf0637cf0bb7cf01b8af9e200f9e7,
 0x86f9e301157d01160d0114250115450114c501142d0116150114b50114bd0114f5011a2c01147501147d01148d0114e50114ed0114d501146d0114cd01161d01160780e41901006501001d01160480f9cb0101f78af9cb8af9b38af9e38af963,
 0x7868ca7cf0c97ef4c97ce4b97cf0b97ce4b17cf0b17ce4697cf0697ef4b17ef4697cd8617ce4297cf0297ef42980e4617cd8197cb0197ce5b9] 5 69 262144 (.S [0x118e4008ce43c70d28c70d24670d20070d73c68ba8c68ba4668ba3868ba0078bc0118bc008cbc0080bc0070bc0068bc8c5c72465c72405c72005c772e382a8c382a46382a40382a8a5c298a5c2a8d142b8a38298a382a8a8c298a80298a802a,
 0x78e58c78e18c78e30118f68c8cf38c8cf18c8ce38c8ce10118f501191d0119178c890a01191c008d0f00890c01190c008d0c8c85028c8503468502008507008504011904008d040080bf]) (.S [0x8b04298b042a8ae42a8a14218a14238aa02a8a60298a602a8aa82a8b08298b082a8ab42a8a582a8a5c2a8a782a8d142a8a382a8a3c2a8af02a8adc2a8afc2a8a442a8a702a8af42a8a742a8a141b8aac2a8a682a8a342a8a7c2a8a642a8b0c2a,
 0x8b0d616834225434225a34222c34222e34223c34228c34226e34226234223834225634223434223e34225834228aa8218ab4218a58218a5c218a78218d14238a38218a44218a70218aac218a68218a34218a7c218ab0210e14238ad42a8abc2a,
 0x10e166eb4b16eb4f18cdd6b6eb4096eb4196eb4697edd417edd697edc617edcb17edcf18cfdbb7edc6986fd4186fd6986fcb186fcf18d0dfb86fdb98b0da98b0d418b0db18b0e118b0d698b0cf18d161b8b0de18b0db98b0df98b0de98b0ce9,
 0x8505b18504298504b18504b98504f18d0a0b8504718504e18504e98504d18b0a0b8505618504c9850439010a0e01097d010a0d0109cd0109450108f5011a140109e50108e50108ed8708298708b98d0e138708718708e18708e98708d1870839,
 0x72c4e172c4e972c4d172c46972c4c900e57d00e54500e4c500e55500e4b500e4bd00e4dd00e4f50119cc00e5bd00e58d00e4e500e4ed00e4d500e4cd8505cb0105ce0105ad0105cd0105a50105b50105e50105ed01055d0105658505c9850421,
 0x82f1b18505e382f0b182f0b98d05e382f0e182f0e982f15982f0d182f16182f0c968a94368a8f362c15168c55362a8b162a8b962a8f18cc55362a80962a8e162a8d162a86962a8c972c54172c4c172c55172c4b172c4b972c4d972c4f18ce58b,
 0x8d0deb8b0deb86f46986f56186f4c986f1ab86f1b386f5e286f1636cd15b68acb168acb968acf18cd15b68ac0968ace168ace968acd168ac6968acc98709e378d0b178d0b98cf1a378d0e178d0e978d15978d0d178d06978d0c982f1a982f1a1,
 0x8a64b25864b20064b700bcb400a0b400a8b40078b40118b40070b40068b4007cb40064b454586a5a586a8c586a7a586a56586a3e586a58586a00586f8af5cb8af5b38d15ea8af56360a9437ad5418cf5ab8af5ab86f5a986f54186f5b186f4b1,
 0x8cd98a8cb1520119570084fc007cb734586b8268ca5468ca3464b38c68ca5668ca5868ca5ab0b10104e400a8e40118e400ace400b0e43864b30070cf0070cc0068cc00643d5e64b28264b25064b25464b23c64b28c64b23864b27a64b25664b2,
 0x119450118c50119b501195501196d0118b50118bd0118dd0118f501187d0119bd01198d0118e50118ed01195d0118d5011a2d01186d0119650118cd8c880b0119178c890a00890c01190c0084ff6cad4338586b8b097b8b09cb8b09438d1612,
 0x8cc1528ca8b98ca8098ca8e18cad518ca8d18cb1510078650078bd0078e50078ed0078d58ca8f18cb4f18c78618c78b18c78b98c78bb8c78e18c78e38cacf18c78d18c78d38c78698cb0f18c78c90118f60119ad01197d011a0d0119cd0119a5,
 0xd97c00bc6500bc0d00dd7c00c57c00bc1d72bd4272bd435ea0c35ea0635ea07b5ea01b8abd4200bd478cd5418cbd418cc1418cc1428ce5418cd1418cd1428ca0c18cd9418cd9428ca0618ca0798ca0098cdd418cc5418cc5428ca0198d1541,
 0x366019006cc63a6cc13a6c096274db3a6c198c74c18c74d98c74098cc4e98c74198cace98cb0e900d86500ddb400d81d0115b46cd1436cd00b00d9a768c5436cd18a68c40b68c57a62bd4362bcc36cc57a62bc0b00d57c00c17c00e57c00d17c,
 0x8270d35470d33868613868b13868b95670d33868695870d38278e35478e33c70613c70b13c70b95678e33c70d13c70695878e33c70c972bc6172bc6372dd7972dd7a72bc1972bc1b8ae57b8ae57a00602d00607d00601d0114c4366009626cc3,
 0x6c301b6e301b58301b00bc6400d86400301d005c6682382b82382a825c732e38212e38290104bc005c25005c2d005c65005c75005c8d0114bc005c6d8268bb5468bb345c61345c895668bb5868bb0068be5470bb5870ca8268b25668b25868b2,
 0x5e607b8c607b8a607b5ab1435ab0f38cb5625ab00b5ab01b00b56400b01d01156458acbb58ac0b58ace358aceb58acd300b15f56a8bb56a80b56a8e356a8d358ad526ed9436ed80b6ed81b2e4469345c6b62a0c360a00960bd435e301b50301b,
 0x5aa0198d156a5aa0f28cb4f26ca0198d15628d14ba8cb0bb5868bb5870d35ab0f35878e35878ea82643a821c2a5868bb5874e25870d38d14b230141b82f4cb8ad9438ad543850439821c22841c22221c212234233444692238236abd438ad57b,
 0x8d15428aa0cb8aa07a8abd438abccb8d147a5ea0798cbc7b5e607b8abcc262bcc15ea0c350607b62a0c38aa0c250600a5ea0095ea00b500c0b5ea0195e601a5e0c0b8abc198aa0198add436ebd436ebc096ebc198add7b6ebd425aa0096eb543,
 0x8b04cb8d16098d14c9]))))

def N35 : ℕ := 59
def P35 : ℕ := 0x8b8a6d6c6b6a6968676664636261605e5d5a5958575654534b4a4948474544363534333231302f2e2c2b2a2928262221201f1e1c131211100f0d01
def G35 : Pg := (.X [0xe8c600e5b600e8de] 15 20 64 (.X [0x723c4b6a3c4b283c19283c1b68507b62507b283c09283c0b283c39283c3b2c507b283c21283c236c507b6c507a283c49283c4b283c4128407a56507b283c1154507b66507b6e507b70507b58507b60507b64507b283c2972507b283c6b6a507b,
 0x22241b54241b66241b3c241b6e241b70241b58241b60241b64241b72241b6a241b38241b1e2419683c4b623c4b1e24094a3c4b2c3c4b4c3c4b1e24216c3c4b223c4b1e24111e2401543c4b663c4b6e3c4b703c4b583c4b603c4b643c4b1e2429,
 0x6ebc2968141a70447a70d459702c4a70c029223c136e141a722c4a6a141a72447a6c581a6c141a284c8170141a72181a72101a72141a00e41f223c432c506b16241312202168241b62241b3a241b4a241b2c241b4c241b6c241b12201916241b,
 0x6ebc8970c08970d4896e447a] 45 50 8388608 (.X [0x64c56964b54164b4f964b4fb64b4c964b4e964b4eb64b51964b52964b4b164b96a64b53164b53364b47164b48164b55b64b48964b54964b4b964b40164b40364b4f164b50164b50364b49964b52164b52364b49174c96b64b4d164b4e164b4a1,
 0x4c7c414c7c114c7cb94c7c994c7c917498fb4c7cd14c7ca15a98c168b53362b5335a98f95a98c95a98e95a98b15a98715a98415a98595a98b95a98f15a98615eb5335a99015a98995a989174b5335a98d15a98e15a98a164b4c164b4c368c96b,
 0x5eb4bb427cb374bd6a74a1324268bb426893427ccb427cd35eb4f35098e368b96a427cc35eb52b68b5235098f35e98035e992368c95b6898eb5e98eb7484fa7488fa7480fa00e8ff4c7cc16898fb6298fb4c7c094c7cc94c7c314c7cb14c7c71,
 0x5e64b35eb4cb] 20 22 134217728 (.X [0x1a1c0972343b00340d00343d00e46c00506e00507500504500508d00501500cca400dca400e0a400e4a400d4a43e58a33258a34258a35a58a35c58a32c50894458a35258a32e58a36658a35e58a32c509b6058a37258a32c50696a58a30058a6,
 0x7258a27254a22c504332501b2c507300e4c500e5a500e4fd00e4ed00e50d00e56d00e57500e47500e44500e55d00e51500e54d00e41500e59d00e5bd00e57d00e5c500e49d00e58500e59500e52500e9cc00e5ad00e40f2e589b721c0b721c0a,
 0x6ed0b170d4b17058a26e58a22c5013] 53 57 33554432 (.S [0x72d48b72d48972d51372d51172d54b72d54972d41372d4bb72d4b972d59b72ddaa72dda972d46372d46172d57b72d57972e1aa72e1a972d49b72d49972d58372d58172d59372d52372d52172d42b72d42974e5aa74e5ab72d47b72d47972d4a1,
 0x72d41b72d41972d4c372d4c172d5a372d4fb72d4f972d43372d43172d4eb72d4e972d50b72d50972d4b372d4b172d56b72d56972d57172d42372d42172d45372d45172d47372d44b72d44972d44372d45b72d45972d48372d48172d55b72d559,
 0xdd5d00dd7d00dd9500dd2500dc2d00e9bc70dc1970dc3170dc2170dc5170dca970dc8170dc2974e1bb00e1be72e1a172e03172e0e972e16972e02172e05172e0a972e08172e15972e0b972e1b972e19172e12174e5c370d57370d59b70d583,
 0xa0c133a101a10101a080c136e101a70101a60101a74101a72641a72181972741972581a72101972281a72241a72541a722019722c1a72401a72441a720c11725c1a72dc1972301a72c01974e41b74e41a723c1a72501a00dc3500dced00dd6d,
 0x6ac0816ac0896ac1116ac1496ac0b96ac0996ac1216ac02974d5836ac0a1726011727c11726411727411728411725811722811723811722411725411722011722c11724011724411728811725c11723011724c1174e413723c117250110c0c13,
 0x5e38422638426038424838427438422838420038473020123e20123220123a20124220122c20124c20121c20122a20122020122220124420125220122e20122620124820127420121e20122820126ac0316ac0e96ac1096ac0b16ac0516ac071,
 0xac9c005c9c00c89c00909c00e89c00509c684c723e4c72324c72424c725a4c724c4c72444c72524c725e4c72604c72644c72744c726a4c72004c773038423e38423238424238422c38425a38425c38424c38425638424438425238422e3842,
 0x6a5cb22e58a330589a68589a3e589a32589b3a589a42589a5a589a4c589a2c4c732c4c4356589a44589a52589a2e589a5e589a70589a60589a64589a48589a74589a72589a6a589a00609c007c9c00649c00749c00589c00b49c00989c004c85,
 0xe86500e9c500e92500e82d00e9cd00e87d00e8a500e8d77468ca00e8cc0068cc00649f685cb23e5cb23a5cb2425cb25a5cb25c5cb24c5cb22e58732e5843565cb2445cb2525cb2665cb25e5cb2705cb2605cb2645cb2485cb2745cb2725cb2,
 0x7488ba74a4ba745c0374ccba745c6374bcba74e0b974e0ba745c9b74c0ba74c8ba7490ba74e4ba74d4ba745c79745ca300e8c500e83500e8ed00e8b500e82500e85500e87500e84d00e8ad00e84500e88500e95d00e88d00e8bd00e80500e9bd,
 0x542500545500544d00544500548500541500dcac00e0ac00e4ac00547d705cab005cae7460ba74d0ba747cb9747cba745c337474ba7484b97484ba74b4ba74b8ba7498ba745c53745c73745ca9745cab745c43745c8374acb974acba7488b9,
 0x6a90ea48747b4874a374d0e974d0ea74743174b4e974b8e97498e97498ea74742174745174744974748174ace974748974a4e974740174cce974dce974746174bce974e0e974c0e974c8e974c8ea7490e974742974e4e974d4e97474797474a1,
 0xd55c68ad2268ad2356901366ad226ead2270ad2264ad2264ad2372ad226aad2256907b5690a300ad275298eb6890ea4874335a90ea5c90ea4874534874835690ea48748b4874136690ea6e90ea5e90ea7090ea6090ea6490ea48742b7290ea,
 0x6ebd6b5eb42b5eb4a300bd6f5eb55a5eac035ead2370d16b70d17370d19b70d19300d17500d19d00e1a400e5a468c96b68c97368cd9200d19768c95a66c95b6ec95a70c95a72c95a6ac95a00d15c00b55c00b95c00cd5c00bd5c00c15c00c95c,
 0x2a40212a40512a40412a40116e548370548374548372548360b54960bd6b60bc5360bc7360bc4360bc8360bd5b60bc8b60bc1360bd2360bca300bc7500bc4500bc8d00bc1500bc0500c17c00bc2d00e57c00d57c00bca55eb4535eb4835eb48b,
 0x747cc17484f9747cb1747ca172d15b72d1936e18223028233a28236e28236e28227028237028227428233040532028212028112028136e405370405360405348405374405372405372d56b6abd6b6ac96b5cb5235aa5215a9003284471305483,
 0x74c14b5288c15288b15288a160a5116eac7172dd5b7460b33058a35aac135aac0360b55a5aad235cad235284eb74a50a4484c34484eb4484b34484bb74890a4484a300890c00a50c00c10c00e50c0084a5427cc3427cb3427cbb427ca30084ff,
 0x4484c37284c3304c73304c4372609a4460b330582b7260b230587b3058794260ba4460ba0060350060b50060250060bd00606500602d00607d0060a57460b17460717460417488c174609974602974e4c17460797460a17460a300e8c660aceb,
 0x66b87166b92374cd7366b8a170cd6970cd7170cc7170cc1170cd2174e19b72e19b70cca170c96b70c97370cd925660a34860a372ad2372c0eb72c15b182c1374544b74e4aa74547b72c96b70dd9372dd9374c10a74e50a284c834474c27488c2,
 0x74b8a174504b74aca17490a174507b7488a34458a360742174c0ea72c0eb1208035290ea74a4ea72603272c0316018127218121818117230115288eb6088eb72305a162013722c42222c412230412238436044722c447166b41166b95972cd59,
 0x70dd2370402272bd6b72dceb72dd2374e5ba5e900372bd2372305274e54a6eb4296eb4315a182a22182a6e182a48182a72602972742972b42972bc2972c0290c14123a14125a14120a10126e14125e1412701412601412481412721412161411,
 0x5c907360b87160b8a360b95a5caca366b92166b95966ad2372cd595eb42b72b43172b55b72b42972b52270cd2160903160ad2260908b70c12360902974c12272c12360a5236e741174e49a3a4c133a4c4372602172cd212e547b60ad236e9011,
 0x5a182a5a14025e1402481402121401303c427474833a60413a404274c05174905174284a3a24433a240174744b3030434874133a60613a30433a30133a24123a30123a20223a14137274497274613a602b30142274602174742174e4e974e423,
 0x565c73005c76566073305c712e3c73565c7a303c7374607974ac79745c7974407b7490834850834850816090a160b87160507260447360444260284348405248281260443260903360281260bc1360b4335e141370908148182a48141370902a,
 0x5cac7100b874]) (.S [0x5690e900aced00ad2500c95e00e8ed00e91d00e95500e92500e8e500e8f77494f35894f168c95900a8ed00a91d00e95400a8e500c55662b12962b0f100c52d00c55500c4f500c56500d18e00d18d00d15d00d1956ad18900d5a672d5a172d589,
 0x548ce3748ce174a8e1748cea74a8ea7474e3488ce97490eb7490ea])) (.S [0x465cb26c5cb2545cb2585cb2645cb2745cb26a5cb2385cb22e58a30060b400d0b400c4b4007cb4008cb40098b4005cb400a8b400b0b400c8b400589500e8b40068b40070b43058a26858a23e58a23258a34c58a26458a27458a26a58a20058a7,
 0xe90500e99500e89500e9cd00e86d00e8d500e9ad00e8e500e8a500e8c73458a332589374582b7458a3545ca32e5091465ca33e5c33747c9174849100e8c40060b7385ca3747cb9745c33745c83745c63745c9300e8bf685cb2625cb23e5cb2,
 0x7468817468b97468617480d174689174e4d174d4d17468a100e81d00e9a500e98d00e80d00e94500e8fd00e8cd00e83500e83d00e92d00e90d00e96d00e97500e93500e9b500e88500e94d00e8bd00e99d00e8f500e86500e93d00e97d00e965,
 0x6264a35864a36464a33250917464a37264a33464a332585932588900d0cc00640d00643d0084cc0064b500645d00648d00e4cc00646d0064a56868cb3e68cb4268cb4c68cb4068cb6468cb3464917268cb0068ce7468097468c974683174d8d1,
 0x667cf24e7cf2407cf2727cf26a7cf23e78e374781974d0f174c4f174780974a0f1747cf17478317494f17484f174b4f174b8f17498f174d8f174a4f174ccf174dcf1749cf174bcf174b0f17480f174c8f174782974e4f174d4f13450836864a3,
 0x6894f26294f24a78334a783b5a94f26c94f24a784b4a785b6694f26e94f24a78635e94f25894f26494f24a782b7294f20094f76898f35a98f35298f36698f36e98f35e98f36498f34c80cb407ccb4c80fa627cf23e780b3e78cb5c7cf2527cf2,
 0x62445a4a445b66445b58445b58445a64445b222c29222c2b4c585b2c44596868bb6268bb345c09345c316c68bb345c616468bb345c917268bb6a68bb749861427ce374d0fa747c317498fa74ccfa74c8fa747c9174e4fa74d4fa747ce14a781b,
 0x62b0bb62b1536ec56262b06362b02b62b09372c56262b07b62b0a300c56758941b68b12a62b12a5894336cb12a58944b58945b66b12a6eb12a58946364b12a58942b58949372b12a58947b68b52b5a951b66b52b6eb52b64b52b74688362445b,
 0xcd9764c41b64c40b64c43b6cc98a64c44b64c45b66c98a64c42b72c98a64c46b6ac98a64c47b64c4a300c98f00c41d00d18c00c40d00c43d00d98c00c44d00cd8c00dd8c00c98c00e58c00c46d00d58c00c47d62b01b62b03362b04b62b05b,
 0x6248632430316c48636448636a4863685c93625c932e48092e48316c5c932e4861645c93725c936a5c9374d0b974c8b974d4b9745ca374849174482b74e492622c2b4a2c2b4c2c2b662c2b642c2b002c2e66c81b66c85b66c82b72cd9266c86b,
 0x6ad03b6ad02b72d5a26ad06b00d01d00d00d00d03d00d9a400d04d00d19d00d02d00e5a400d06d00d5a400d07d00d0a568c52b68c56374d18a00d18f5078e372e1ba00e1bc00e5bc00dd8f6830336230334c30336c30336430336a3033684863,
 0xe50d00e53500e5b500e44d00e54d00e55500e59d00e56500e59500e42d00e49500e9cc00e46d00e5ad00e4e500e47d00e4a500e5c772cc1974640b74643b74e4ca74646b00588e72d41972d43172d54b72d42900e5af6ad01b6ad00b6ad033,
 0x72d42972d46972d4e100d9a500d99d00d99500d9ad72d81972d9a172d9a372d98972d83172d92972d84972d95172d96172d99172d99372d82974e5b372d87972d8a100e5b600e41d00e5a500e58d00e40d00e4fd00e4cd00e43500e43d00e52d,
 0x6acc696acce100d59e6cd1896cc52b6cc56374d98a00c42c00182c00942c00982c00e82c68141a4c141a66141a64141a6a141a00141f72d01972c41972981972a81972cc1972c81972141972701972d58972d40972d43172d43972d59972d591,
 0x6cd0396cd1296cd0496cd1516cd1996cd1616cd1916cd02974d9a36cd0696cd0796cd0a16ac8096ac8396ac8696cd0196cc8195c9cf966b8f966b93900ccfd00cd2d00cd0d00cd7500cd3500ccf500cd3d00cd6500e99c00cce56acc196acc29,
 0x1a1c0b1a1c0a381c0a1e1c0a281c0a721c096ac43368c96364b15368c92b68c55368c42b64bd6100c92d00c95500c97d00c96500e99468c81968c80968c83168c83968c84968c95168c97968c82968c86968c87968c8a100d1966cd0096cd031,
 0x28486a74506b38506b38506a72503a643c3a723c3a283c3b1e343b223c6a643c6a008c6c00406c00446c00a86c00342d00486c00706c003c6c00506c46343a4a343a54343a1a1c2b74343a38343a28343b28343a00343f461c0a0e140a741c0a,
 0x6ad02b64240a727c0972640972840972980972240972240a72a4097248093c488a74946972c52b74e58a6cd4336cd42b0c140b4c182a6c182a64182a72182a6a182a00788c00488c00447f74406b46506b46506a54506b54506a64506a284869,
 0x74e59374e59272c86972c87972c8a172cd33727c3272983274e4326c180972d83364983164141b64182a72c82a68c8296cd0296c182a74e42a64b55150951b5094f35094e35ea1295ea5295eb12b68b15368bd6124340b529cfb6acc2968c829,
 0x4c640b4264094278093e480b42480b68a86924180b74d06974d19a74cd8b74cc697284096684e374cd0974849174e5097484e142780b4278cb6684f24278937484f24278e35084f152a0f374c8a174e5a374e4f974e50974e59b72c8fb72c849,
 0x66c42966942966342966141a66701a64c41964a81a66c81b64241b64242b643c4b64507b62141b68946972d12972cd2972c92972942972992b72980a72a52b72a40a4c7c0b527c0b74c86974c46974c4fa72c4f93e780b4c780b52780b3e640b,
 0x64942a00942f4a342b74946966946966342974cc6b66706b66706966b0e35ab0e15a94e35094e1508ce34a8ce3588ce34670695aa1195ab1195a8ce35aa91b58a91b548c69548ce100a91d00a86d00a8e564b55164a86900c95662342962141a,
 0xc92c])) (.S [0xdd9500e1be72e1b900e5bd00e5c500e5b700e5b400d9a700e5af72d5a200d9a400e5a400d5a46cd19272d19200d19700d19400d99400dd9400e5946ec96a72c96a00c96f])) (.S [0x7460ba00e8c500e8bd00e8df00e8dc006ccf00e8c40060b700e8d77468ca006ccc00e8cc0068cc0064a7745cb20060b4005cb400e8b43058a27458a20058a70060a40064a40058a400e8a432507a74507a00507f]))

def N45 : ℕ := 29
def P45 : ℕ := 0x8d8c6e6d6c6967666361605957564a484737363534312f2b29211f1210
def G45 : Pg := (.X [0x705e006cd6007056] 7 8 256 (.X [0x6cd6006cc5006cd50070dc006c15006c35006c25006c05006ccd006c0f360c0b36141b0a0c09361c2b0e14190e140936203b101c19101c33101c09101c29] 25 27 8589934592 (.S [0x384c8326406938589b2c4c692c4c810070b400589d00586d0058850060b638508b284471385ca32e50712e5089305ca13860bb305c71305c890060bd0060b50060a50070c400607500608d0060ad3864c33260a90064c63664c1386ccb3664a9,
 0x383c6138487b243c613854932a48612a48790070ac00546500547d0054950060ae00706500707d0070950070ad00707738447300706f38406b38406a]) (.S [0x38406a384c832640692c4c8100589d0058850060b636080136180136100138508b284471385ca32e50712e5089305ca10060bd0060b50060a50068c60068c53668c1006cd63668ca366413366411366433366431366423366421366403366401,
 0xc10120c080208080200181500182500180500203600203500244638244100704500704d00707738447300706f38406b])) (.S [0x704d00705f00705c002c47382442007057007054002847002c4400704400284400244416203a38203a00203f]))

def N06 : ℕ := 42
def P06 : ℕ := 0x8f8e5b5a595857555451504c4b4a4948464542413d3c232221201f1d1c191814131211100e0d0a090504
def G06 : Pg := (.X [0xa00e00a13e00a00600a45600a4a600a0f600a49e00a4ae] 23 32 524288 (.X [0x407ca94480ab4c80ab4880ab4280ab4a80ab405c91405c89405c41405c09405c815280bb405c594e80bb407cb94480bb405c11405c214c80bb405c69405c39405c01405c19405c294880bb405c49405c79405c99405c31405cab405c51405c71,
 0x32382b325c73365c3b32403b323423325c6b365c33325c33325c833a5c53325c533c5c533a5c93365c933a5c4b365c4b365c7b325c7b365c433a5c8b365c8b3a5c9b365c9b325c9b3c5c9b5274ba526cba5264ba5278ba4680ab4e80ab] 10 41 2147483652 (.X [0x32282b2e281b2e282b526c39526439525c39527449526c49525c4952745152280b52645152283b52281b52282b525c5152785152284b00a457] 21 23 16 (.X [0x5254495284aa52546352549b5260aa5254535254515254735294aa00a4af00549500540d00548500a4ac00a0ac00543d00541d00542d00544d00546500549d0054550054752e5409525cab2e54a32e54392e54192e54292e54492e5451005cae,
 0xa4a500a4d500a46d00a4bd00a4f500a46500a47d00a49d00a4c500a4755254935270aa528caa5258aa52540b525409525483529caa52a0aa527caa5288aa5254a35298aa5268aa52543b52543952541b52541952542b525429525caa52544b,
 0x528c5152585152a052527c51522813525051522803528451524c5152945100a4562c54535054532a50513c54530054563a5ca3365ca3325ca33c5ca3525ca1525c9900a4ed00a49500a4e500a48d00a4b500a48500a45d00a4dd00a54500a4cd,
 0x789c004c4d004c65004c7d004c75527499524c89524c59529c99526c9952a099526499524c69527899524c7900a49e525049464c5226280b3e4c5226283b26281b26282b26284b424c524a4c522c505328280b28283b28281b28282b28284b,
 0x52485b52486352487b5248733a4c93384c93264809264881524c932648594e4c93504c93284c932648392648192648293c4c932648612648792648714a4c93004c95004c8d004c0d004c85004c5d009c9c00a09c004c6d004c3d004c1d004c2d,
 0x223c09223c594e447b36447b50447b223c1128447b34447b223c69223c013c447b223c614a447b00748c00708c00440d00445d009c8c00a08c00441500988c00446d00443d00440500788c00446500447d00948c284c8b004c8e52488b524883,
 0x2c0d009c5c007c5c00885c002c1500985c002c0500845c00945c3a345b38345b46345b2c345b1a2c094e345b50345b3e345b32345b44345b4c345b34345b1a2c013c345b42345b30345b4a345b00345e283c5b1e34593a447b38447b46447b,
 0x2440192440293c48832440612440714a4883383c6b463c6b1e34094e3c6b503c6b443c6b1e3411343c6b1e34013c3c6b423c6b1e3461303c6b4a3c6b007004005804009c04005004006804007804006004222c031a2c031e2c03002c06008c5c,
 0x4e38635038633e38632838633438631c30293c38634238633038634a38630038663840734640732038094e40735040732840733440732038193c40734240732038613040734a40733a48833848834648832440094e4883504883284883344883,
 0x8c0c00580c009c0c00a00c007c0c00500c00980c00680c00780c00840c00600c00940c24300b22300b20300b1a300b1e300b1c300b00300e008c6400300d009c64007c6400301500301d00302d0084640094643838634638632c38631c3009,
 0x525009525059529ca152a0a1527ca15288a15250115298a15250395250015250195250295284a15250795294a100a4a6501c0a500c0a50140a50240a00a00f4e3412382c132c2c134e2c13322c13282c13342c131a2c133c2c13302c1300700c,
 0x7c1d007cf50084fc007c650094fc527ca23e509b007ca7525ca22e50132e509b0074a40070a4008ca40058a400500d009ca4006ca400a0a4007ca40064a40088a40098a40068a4005005005ca40078a40084a40060a40094a4528ca1525089,
 0x3258a24458a22c50134c58a23458a22c50032c501b3c58a22c50632c509b3058a24684fa427cb3427c0b427c5b4e84fa4c84fa427cd3427c6b427c1b427c2b427cf3427c63427c9b427c734a84fa008cfc007c0d007c5d009cfc0098fc007cd5,
 0x3c68c234606334607b34609b3460733a60b23860b24660b230580b5260b230585b3660b25060b23058134c60b23460b230586b30580330581b30582b3c60b230586330589b3058733a58a23858a24658a22c500b5258a22c505b3658a25058a2,
 0x4a8c634a8c7b00951f46840b46848346845b4e8d0a4c8d0a46846b46843b46841b46842b4684f346846346847b46849b4a8d0a5294fa3a68c23868c234600b3460835268c234605b5068c23460134c68c234606b34603b34600334601b34602b,
 0x9c05009c65009c9d009c754e94e34e94fb4e950b009d2f4e991b4c951b4c948b4c940b4c945b0094ed00948d00945d009d2c00992c00946d0094f500947d4a8c934a8c8b4a8c0b4a8c5b4e951a4a8c6b4a8c3b4a8c1b4a8c2b4a8cf34a8c4b,
 0x78dd0078cd0078a50078d50078bd0078c50094f452a0f25078a350785300a0f600a0ed00a09500a0e500a08d00a0b500a08500a54400a05d00a0d500a06d00a0f500a06500a07d00a09d00a0c500a07500a13f009c0d009c5d00a13c009c6d,
 0x3c70d23c70d338684b38686338687b38689b3868730070d7325c113664b13664a13664b93664993a6cb13a6cc93a6ca13a6cb93a6c993a6cc13c74b15278eb3c74d93c74c93c74a13c74d13c74b93c74993c74c10078ed0078e50078b500a4f4,
 0x3c701b3c702b3c704b3c70633c70793c707b3c709b3c70c33c70730074e400708d00705d009ce40070150098e400706d0070050078e400707d38689338688b38680b3868835270d238685b5070d238681338686b38683b38680338681b38682b,
 0x50781b50781950782b50782950784b5078495078635078615078995078c35078735078713c70933c70893c708b3c70b33c700b3c70833c70593c705b4e78e35078e35078e23c70113c70133c70a33c70d33c70693c706b3c703b3c70013c7003,
 0x26300b1c300b4a300a50480950440950400952a00b502c09505009506809503409501c09500c09501409502409503009503c09504c095060095028095038095078eb5078935078915078b350780b5078095078835078815078d350783b507839,
 0x24381b20381b52381b28381b26381b240c0a460c0a200c0a520c0a3e0c0a280c0a340c0a0e0c0a0a0c0a120c0a420c0a260c0a300c0a140c0a1c0c0a4a0c0a24300b46300a22300b20300b52300b4e300a3e300a28300b1a300b42300a1e300b,
 0x30402b5074815074393a68b35274d23a68a34c74d33a689b3a68c33a70b33a70833a705b3a70d33a703b3a707b3a709b3a70c350703924141a46141a20141a52141a3e141a28141a34141a0e141a12141a42141a26141a30141a14141a4a141a,
 0x2c505328240328284a524c4b284c4b008c54007c5400845400945414241300284f52243a28243a26243a14243a4a243a461c2a281c2a121c2a141c2a4a1c2a524c3b284c3b24443952483b28483b26483b241c2a24402b52402b28402b26402b,
 0x3858593868593860693860013860794e70a336609b4a788b4a786b4a787b3660a3462c0a3e2c0a422c0a34502b30502b524c2b284c2b4a2c0a4e88593c6c7932509b4464b33258a332589b4c70d34a785b1c301b38503b3e281b3e282b2c2813,
 0x423c5a3664993a6c9946445a5274a23a509b385001385811385869385801520c13524c1b284c1b36509b4c445a4e886946283b4a8c594a445a4a50594a3c5a4a7c594a7c694e4c624e38624640624240624a48624a84594a84694a847942282b,
 0x3e386250709952a09a50509a525861527c6152506152a0a152a06352a09952a0a24e509a4e789b3c509b3868794a284b3a703b4e5c9b325c993664993a4c833a6c993c74993c4c934a8c794238625298ea280403524c0b284c0b463c5a42345a,
 0x4a8c8944345a3e345a3a403b38688952709152708952a0e3] 1 17 260046848 (.S [0x3e507342507330507352501b28381a2c50633e506328301b28300a4a8c393e0c0a3e300a3e380a52949152948952945b52992a529439529449527c0952940a34480a4a480a24440b46440a52440b28440b4c440a34440a3c440a22300a4a440a,
 0x525c11522c1352988952745b5298ea344c8b344c7b52749a3a68993a4c7b3a709b384c923868933448823c68894a74394a70914a483b4a484a2c386b3e58713e381a3e381b3460833040722c3013427c2b3e58613e301b3e302b520c132c5073,
 0x46406346443a46403a463c3b3a3c394668633a687b343c63466c7b36687946507b46607b36607b30507930407b46848342608142402a303c6a30386b42407242382b42607142386a44846944586b42586b30586b2c34122e58113a6c79525811,
 0x4c948a4c688b4668894a8c8b464462]) (.S [0x4684813e345b427c69427c59425059423c5b423c6b464c834e8c9b467c9938507b283c5b34507b283c0330507b46507946847946447b464c8a28445b28440328447b4a8c894a5089463c0a423c0a3e340a42340a46440a223409223c094a440a,
 0x304c2b304c73303c6a304c6a30586b383c5a343c5a3a589b38589b2c4c8350589a34589b2c4c6330589b2c4c732c345a2c4c5a4e7c714e84714e4c734e509b4e50733034022c34022c50034e500230500338505b2c505b34505b282c033e5059,
 0x52482b5248635248735270933850913868913c7093386091384c9350709a3a70993a689b344c9338689b344c8350689a344c2b344c29344c63344c73344c7a3e4c633e4c73384c7a38607b34607b3a609b304c9338609b304c8350609a34609b,
 0x5268733e68734268733460715068b352a0d25068a35068c334488350689234486334487350689152a0d35070b35070a35070d35070c330502b28482b30482b3c48293c682b28482b34482b30482b3c68923c482b52488352a09152a092524829,
 0x1c302b2c50635050632830293e50613e3863427c713e5873427c6142506142406342407352a0a152a0c352506152a08152a0825240635240732c40632c40733458815268834268833460813458615268625268633e6863345061426863345871,
 0x52a07152a0c250608252608152607352607152a0b25260b252586230382a50406252a062503862])) (.X [0x325c234c64ba325c6b325c03325c1b325c2b4864ba3c64ba3a5caa3a5cab2e540b2e545b4e5caa4e5cab365caa365cab505caa3e5cab325caa325cab445caa445cab2e54134c5caa4c5cab2e54032e541b485caa485cab3c5caa3c5cab405cab,
 0x36641336642336646b36643b36640336641b36642b36647b3664333a6c0b4e74da4e74db5074da3a6c133a6c234c74db3a6c3b3a6c033a6c1b3a6c2b3c74da3c74db3a6c4b3a6c334a74db3a6cca3a64ba325c0b4e64ba3664ba5064ba325c13,
 0x5080f25094f200784500780d00785d00a0f400781500782500786d00783d00780500781d00782d00784d00787d0078354678ea3c74b33c740b3e78ea3c74a33c74d33c743b3c741b3c742b3c744b3c74534a78ea0078ef5078ea36640b506cca,
 0x3c6c013c64013c5c013c540100a0063c5c595078eb508cf25078435078b350780b52a0f2509cf25078db507cf25078cb5088f25078135078a35078235098f25078d350783b50780350781b50782b5078bb5090f250784b5078335078ab507853,
 0x4e99114e98a14e98d14e98014e98b94e99214e98494e99094e98a94e9901009ced009d1d009cb500a53c009cdd009cfd009ccd009d15009ca5009d35009cd5009cbd009d25009d0d009cad009c55009d05009d2d00a13e509c0900a00e3c7401,
 0x4888314888a94889014c90e94c90894c90414c90b14c90095299234c90f94c90cb4c90c94c91114c90a14c90014c90b94c91094c90794c90314c90a94c91014e98914e99194e98894e98414e98b14e9809529d334e98db4e98d94e98f94e98c9,
 0x4c94d94880e94880094880d94880014e7409509ceb4e74114e74214e74394e74014e74194e74294e74494e74314e98cb4884e94884014888894888414888b14888095291134888d94888f94888a14888214888694888014888b94888bb488879,
 0x487ce952540952541900a4af40549340548940548b4054095280ab40545940545b4e80ab5080ab407ca94054a340546940546b40540140541940547940547b4480a94c6c095098db4c6c114c6c214c6cd34c6c394c6c014c6c194c6c294c6c31,
 0x4e80a34c80a34880a33e548b3e545b3e546b3e547b4458a34e80b34480b34c80b30080ed00809500808d0080b500805d0080dd0080a500806d00807d528903448011008906447cd9447c01445cb3445c095088bb445c01445c194e90bb488ce9,
 0x44807b48807b3c74213a0c124c80934e64013c5c093c64093c64213c64693c64194e5c0144808b4c808b3c74113a04024e6c013c6c093c6c113c6c213c6c693c6c193c6c293c6c793c6c314864095090cb4864214864014864194864294c8c01,
 0x3a6c0b360c0a36140a36640b320c0a325c0b2e540b3a6c3b44806b3a1c0a3a0c0a3a140a3a6c0b360c0a36140a36640b320c0a325c0b2a50013a1c323c74313a14224e54013a08023a10023a18023a6c033608023610023664032e5801325c03,
 0x3c58193c0c0a3a0c0a3a140a3c740b] 35 37 1024 (.X [0x427c11427ca1427c21427c39427c19427c29427c31427c510084fe4684414684b14684f94684a14684214684394684294684494684994684314684514a8c414a8cb14a8cf94a8cfb4a8ca14a8c394a8c494a8d094a8d0b4a8c994a8c314a8c51,
 0x3e58313e585146509b2c509b34509b42509b00509500508d00504500a4a400505d00501500502500506d00500500502d00507d00509d005035005055467ca3427ca3007ca6007ced007c8d007cb5007c5d007cdd007ca5007c6d007c7d427c41,
 0x52284952283152540100a48d00a44500a40d00a53d00a4dd00a54500a4cd00a51500a41500a42500a53500a43d00a40500a42d00a52500a44d00a43500a4ad00a45500a50500a4a73e58413e58113e58213e58393e58013e58193e5829427cb3,
 0x3a243a121c09121c0b4e243b36243b50243b121c11121c13121c21121c234c243b1a243b1a243a121c01121c03121c19121c1b121c29121c2b121c334a243b142439524451522841522809529c5152a051522811522821522839522801522829,
 0x240c0b220c0b160c0b360c0b320c0b1a0c0b2e0c0b1e0c0b260c0b2a0c0b000c0e3a141b2c141b0a0c094e141b36141b50141b32141b4c141b0a0c012e141b3a1c2b0e14094e1c2b361c2b501c2b321c2b0e14114c1c2b0e14010e14193a243b,
 0x506c0a50640a50880a50080a50100a50980a50340a501c0a500401500403500c0a50140a505c0a50900a50240a503c0a504c0a50180a50540a50280a50800a008c0c009c0c00a00c007c0c00880c00980c00900c00840c00800c00940c3a0c0b,
 0x509c59509cd9509cdb509cf9509cfb509ccb509d13509ca1509ca3509d33509cd1509cd3509c69509c39509c19509c29509cbb509d23509c49509cab509c51509d03509d29509d2b50740950740a50480a50440a50200a52a00a502c0a509c0a,
 0x504c0150540100a0063c08023a08023c74033a18025074014e1c0a4e0c0a4e140a4e240a4e280a46740a3e740a3a0c0a42740a4604033e04030e04030604030a0403120403420403140403509d19509d1b509c89509cb1509cb352a13b52a13a,
 0x2608020c080214080240080200480400440400200400a404002c04000804005004001004003404001c04000c04001404002404003c04004c0400180400280450480150440150580152a003502c01506c01506401505001503401505c01503c01,
 0x1a1c220e10032410122210121010122c10125210124e10125010123e10124410122810120e10121210124210122610120c10121410122408022208021008022c08025208024e08025008023e08022808020808020e08020a08020a0803120802,
 0x3e20324420322820324c2032342032101c324220322620321420321420334a20320020372418224618222218221018222c18225218224e18225018223e18224418222818223418224818221218231218224218222618221418224e1c22361c22,
 0x3428433428421420034228434228422628434a28434a28424624424e24421220234224421220334a2442004844008c44005844007c4400504400684400203d002444008444004c440028440094444620322c20325220324e2032362032502032,
 0x4e345a3e345a44345a28345a2e345a1e345a26345a40345a00445c007c5c00505c00345c003c5c004c5c00805c4e2c02502c02002c074e44325044321210034628434628422228422c28432c28424e28425028423e28433e2842282843282842,
 0x7c8c00508c00688c004c8c36447a3e447a44447a28447a4c447a34447a2e447a26447a40447a00447f2424334e24324c741b5074193a0c024e0c02500c024c0c02223c6a3e3c6a443c6a283c6a343c6a2e3c6a483c6a263c6a403c6a22345a,
 0x28282b264833242033284c6b284c7b008c9c00589c006c9c00509c00689c00849c26446b26447b004c8f009445009d2e4e14023e44525058294e14125014124c14124e284b4a284b4e98194a1c0a4a240a36488a28488a4c488a34488a00488c,
 0x4e0c0b4e98194e98294e141b4e1c2b4e243b2c283b4e24022820032820332c20134220135264214620232c2023282023422023461c0a3e20133e445b509441262023344c434c140a42140a42242b529c41526c4152a0414e1c02526c31345093,
 0x3c08023a08023a50013c74033a6c03360802366403325c032e540336642346203344805b50805950801152a101529c0252a0025280013a68313a6c334e28025028024a2033345033506c4150984146283b4c807b4e7c8b3e44034c480a4e9809,
 0x34203348806b4e50023c5811] 29 31 557056 (.S [0x4e906948506b48507b4c508b4c507b44508b44506b4e508b4e88a14e98a14e506b4e90a14e50024450024c50024850023e08023e50014e445a4e88594e345a4e80594e7c5b4250014650013e2c12467403427403467ceb3e74133e7403427ceb,
 0x481802488001488869483c6b483c034c90793620023608023610024c20025298024c6c014c10024c90014c18024c80014c44034c447b44445b44446b40445b4044034e88894e98894e8089529c134e6c114e88114e90114e80114e7c134e8869,
 0x44201252881244101250201252a01252a013501012501812508013446c43446c13446c234480db52a102528902529902529102528002406c02400802402c0344805944345b442c12402c12488811481012481812488011529002480802481002,
 0x50983152a13150203252a03252a0335090334c903352a12252a1215299225290315290225290214c20225298224c182250202252a02252a0235018225088234c882348882352a0235088215088435088424c884352a11252a111529912529112,
 0x4c2031509841]) (.S [0x4e98414e24424e94414e2843509c51507c5336488a506c89507c8a505c8b440802441002443402325c6b4e5cb34e5c02505c02445c032e3402405c014e98b34c58194c58294074033e6c414c7c434c7cb34c7cd93e74b1507cea4c7cea407ceb,
 0x425821448423425021424c214250294214234210124214124484114458132c14124258132c0c134e58194888234c48424a6c394a6c314c94334a1c324a24334a8c394a203b4a24423a58114e8c314e98314e68314e94314e8c494e24334e9449,
 0x262443364c32262432464c494c8cd3466c314c8c32466831462432464c31461c33461c22364c32364c3a261c33261c22284c212814232c50292c4c392c1c222c1422488c2136343b486c6948342348646b446c6944646948886b443422468423,
 0x4c68924c6c933648324c48323448323448333648424c4842242033264841364c43])) (.S [0x263862121c2a0e141a12141a00486400406400a464004c6400386400300f0e0c0a0a0c0a120c0a001c0c000c0c00140c00240c00300c50300900a00e509c0b509c634e940b509d2a509d2b4e9463009d2c4a8c0b4e951a50951a4a8c6300951f,
 0x14243b522839522849524c3b524c4b524c5300a49c524c9226483b26484b004c9752488224403b264882244072524072264072243862203862523862]))) (.S [0xa0c0950141b0e1409501c2b0e1419121c0950243b121c19121c2914240950284b14243914241914242900284500280d00a05400281500282500283d00280500281d00282d00284d00283552284152a05152281152282152280152283100a456,
 0x28441420321420330020371018221418221010120c10121410121008020808020c080214080200200400080400100400180400280400a00650040300a00c500c0b000c0e])) (.S [0x4e99235099224c90f34c88bb4c91124c88ab4480eb4480db4c89024480bb4889024480f34480ab0080ed009d040080dd0080cd0089040099040091040080f54074ba5280ba406cba4064ba405ca3405c3b4078ba405c4b405c9b405cab0080bf,
 0x80f400a0f64888eb4888f34880bb4880ab4e7809509ce3509cb352a13a509ca3509cd3509cf3509cc3509cab009c0d00a53c00a13c009ca54e98e34e98b34e980b509d32509d334e98a34e98d34e98bb4e98c34e98ab009d374c900b4e9922,
 0x4074db3c74b15278eb3c74d93c74c94478eb3c74a13c74d13c74b94878eb3c74493c74993c74c13c74a93c74514078eb0078ed0078e50078b500a4f40078dd0078cd0088f40078a50098f40078d50078bd0090f400789d0078c50078ad007855,
 0x405cab005cae4480d95264bb325ca1325c39325c49325c99325ca9325c513664b1526ccb3664a13664393664b93664493664993664a9366451406ccb3a6cb15274db3a6cc94474db3a6ca13a6c393a6cb93a6c493a6c993a6cc13a6ca93a6c51,
 0xa49e5274aa529caa526caa52a0aa5264aa5288aa5254a35298aa5268aa52543b525caa5290aa5278aa52544b52549b5254535280aa00a4ac00a0ac00543d00544d00549d005455525cab4e5cab445cab4c5cab2e5439485cab2e54492e5451,
 0x30582b3c60b23058533a58a23858a22c500b3658a25058a23258a33458a22c501b3c58a23058a22c50530074a40070a40058a400500d006ca400a0a40064a40088a40098a40068a4005ca40090a40078a40060a452505100a4a64c80f12e549b,
 0x5299025291025280f35280ba40509b525ca22e503b2e504b2e509b2e5053405ca35274d23a68a33a684b3a68533a68c23a68c33868c234600b5068c234603b34601b34602b3c68c23460533a60b23860b230580b3660b25060b23460b230581b,
 0x5078195078295078495078535078513c700b5078e23c70a33c701b3c702b3c704b3c70530074e40078e438680b5070d238683b38681b38682b3c70d23c70d338684b3868530070d73660a336603b36604b366053529d025280db5280cb528902,
 0x3c284a00284f3a243a52243a36243a32243a2e243a26243a14243a40243a121c2a3c242a0e141a3c141a12141a0e0c0a0a0c0a3c0c0a120c0a001c0c000c0c00140c00240c00a00e3a70a33a703b3a704b3a705350780b50780952a0f25078a3,
 0x404c4b004c4d525c99524c4952809900a49e527452527451526c52526c5152a052526452526451525c52525c5152785252284b524c52524c5152505200745400a454006c5400a054006454005054005c540078543a284a36284a32284a2e284a,
 0x52a139529cf25298f35298ea5290eb5290da5288db5288ca5280cb5274a2526ca2526ca152a0a252a0a15264a25264a15288a25288a15298a25298a15290a25290a15278a252804a405c4b525c49528049524c4b2e4c4b]))

def N16 : ℕ := 56
def P16 : ℕ := 0x919065646362615f5e5b5a595857555451504c4b4a4948464542413d3c2d2c2b2a292726232221201f1d1c191814131211100e0d0a090504
def G16 : Pg := (.X [0xd80e00d9ae00dcde00dcd600d97600dc9e00dce6] 3 12 4 (.X [0x6ab8296a141a6a241a66141a24380b26380b20380b1c0c0b6c281a6c1c1a6c141a6c241a00d81f5e301b1c301b52301b5c301b6c301b68301b4c301b64301b24301b4e301b26301b56301b5a301b6a301b20301b62301b3a301b180c0b66301b,
 0x64ac295e141a64141a689029621c1a62141a5a141a5a241a5c281a5c1c1a5c241a68141a68241a] 43 45 1024 (.X [0x56a4e156a49156a53956a4d956a49956a4d156a4a956a48156a4e95aad495aad4b5aad015aad315aad336eb55b5aacc95aad535aacf15aace15aac915aad395aad3b5aacd95aac995aacd15aad215aac815aacf962b55a5aace95aad415aad43,
 0x9ce5009c95009cbd009cb5009cdd009c9d009cd5009cad009c85009cfd009ced529c71529d0160a53b529c616ea53b529ce164a53b529c91529cd9529c996aa53b529c81529c1900a53e52991156a51156a47156a5316ead4b56a4c956a4f1,
 0x9ce6529ceb5c9ceb569ceb5a9ceb6e88f26e80f26e94f26e90f200dcf74e7871529cf35c9cf34e78616e9cf34e78c14e78914e78b14e7899569cf35a9cf34e78d16a9cf34e78814e7809009c75009d05009c6500dd3c009ccd009cc5009cf5,
 0xdd7d00dc7500dc6500ddb500dd3500dc5500dccd00dd5500dc3d00dc9500dc2d00dcbd00dd6500dcdd00dc9d00dcd500dcad00dc8500dcfd00dd8d00dced00dd4500dc1d00dc0d00dc4d00dd9d00dce700707500dce400709500708500704d,
 0x529cab4070735ca49b40704b529ccb40708352689b4478c3529cd35c9cd35a9cd35a9cc340709340689b4478b34078b34478d34078d34a78d34878d36ea53a6eb93a6eb53a5ea5136ead3a569cd356a11100dcd600dc9e00dcde] 29 55 4194304 (.S [0xdcde64acfb547cea647cea567cea1c30092038612038092440712440612440092648816ec0e26ec8e26e9ce2004c95004c8500dc9e6ea4e96ec0ea6ec0e96ea8e96e74e36e74e16ec8ea6ec8e96e74db6e749b6e74996eace96e7cea6e7ce9,
 0x68a94258a9425aa9425aa9436aa9425ca1326ca13268a13254a13258a1325aa1326aa13200b93400d93400d13400a93400b13400b53400d53400a1340098df6ec13a6ec93a527cea529ceb6e9cea4e7cea4e74da0098dc0074dc6e98d96e9cd9,
 0x6ec98264c13900c98668c9816ad1816ad1916ad16100d58500d5a500d59500d5656cd56100d9ae00d9ad00d80f00d80c00300e60a4fb64a4fb00d97700d97400b96700b96400d16400d5645cb1526cb1526ab15200b15768b5535ca9426ca942,
 0x6ec13b6ec0fa6ec0fb609cfa64c0f964a8fb68c95168b15300c0fd6ec983]) (.X [0x6eb8ea6eb8e96ed8ea6ed8e96e98ea6e98e96e74516e74c16ea8ea6ea8e96e78ea6e78e96e74396e74296eb0ea6eb0e96e74b16e9ce96eacea6eace96eb4ea6eb4e96e94ea6e94e96e90ea6e90e96ec4e96ea0ea6ea0e96e74196e74096e7449,
 0xa93400b13400ad3400b5340098fd00c53400a13400981d00980d4c88ea5e98ea4c74734c74636c98ea4c74534c743b4c74934c742b4c749b4c74834c7cea6298ea4c741b4c744b0098ef6e88ea6e88e96ebce96ea4ea6ea4e96e80ea6e80e9,
 0x62a1325098eb50980b5298fb6e78716ea4f26eb8f26e78616ed8f26e78916e9cf26e78996eacf26eb4f26ed4f26e78814e80e95a9ceb3c74733c74636c78ea3c74933c749b3c74d33c74833c740b00991500bd3400a53400b93400986500d934,
 0x58a93b58a8d358a8eb58a80b00b15754a1035ca9426ca9426ea94254a0bb58a94254a0b354a13b5aa9425aa94354a0d354a0ab54a0eb54a00b5099115099135ca1326ca1326ea13254a13258a132509d3256a13356a1325aa1325098d35098ab,
 0xb89500b82d00b8bd00b8b500b89d00b8d500b8ad00b88500b81d00b80d00b84d5eb9625cb1335cb11b5cb15362b9625cb14366b96200b96700b10500b96400b0c500b0b500b13d00b56458a9035cb1526cb1526eb15258a8cb58a8c358a8b3,
 0xd97c00bca500bc2d00d57c00bcad00c57c00cd7c5e99136ebd325e98d300bd374e78d36cb5625ab1335ab0c35ab1535ab0d362b5626eb5525aa90b5aa8d35aa8eb5aa13362b54200b87500b86500d97400b85500b8cd00b8c500b8a500b83d,
 0x66c47366c57366c4636ccd8a6ecd8a66c4cb66c4c366c4a366c42b66c4bb66c4b366c4d36acd8a66c4ab00cd8f62bc7362bd7362bc636cc57a6ec57a62bca362bc3b62bc2b62bcbb62bcb362bcd36ac57a62bcab66c57a00bc7500bd7500bc65,
 0xddb400d8cd00d91d00d8c500d95500d8a500d8f500d8bd00d96500d8b500d93d00d96d00d8d500d92d00d8ad00d8ed00d94500d80d6cd53b00d9af00d47500d46500d9ac00d4cd00d4bd00d4d500d4ad00d59f00ccc500cca500ccb500d59c,
 0x6cb9196cb91b6cb9516cb9536cb8f36cb83b6cb8936cb82b6cb8b96cb8bb6cb9616cb9636cb89b6cb9696cb8d16cb8d36cb92b6cb8a96cb8ab6cb8836cb8eb6cb9416cb9436cb81b6cb8096cb80b6cb84b6ccd716ccd7200d94d00d90500d975,
 0x6c301a6c98196ed81b6c28196c64196c60196c1c196c481a6c48196c14196c5c196c58196c9c196c4c1a6c4c196c68196c401a6c40196c74196c24196cb8736cb94b6cb9016cb9036cb8636cb9316cb9336ed9736ed9726cb8536cb8c96cb8cb,
 0x34300a2a300a20300a3a300a18240a00380c00300c001c0c00480c004c0c00400c000c0c00240c6c38096ca4096c30096ed80b6c64096c50096c78096c48096c5c096c58096c9c096c4c0a6c4c096c68096c54096c400900d80e6c381a6c3819,
 0x3240723c407224407220382b2640723440723a40724038624c38626e38623238623c38621c303b2438622e38622c38622638623438622038623a38621c304b1c300a4c300a6e300a32300a28300a3c300a181c0a24300a2e300a2c300a26300a,
 0x4c5600bc9c00809c00989c00dc9c004c55004c3d004c2d00c49c00749c004c4d404c92304c92284c923c4c9226483b26482b2c4c9226484b004c974048824c48826e48823c488224403b24402b2648823448823a48824040724c40726e4072,
 0x6e689a6e68996e549a6e4c836e4c0b6e4c4b5cb5015cb4c15cb5294c1c2a6e1c2a141c2a321c2a301c2a341c2a3a1c2a121c2a4c141a6e141a14141a32141a30141a0e141a2e141a2c141a34141a3a141a12141a5e4c534c4c53624c533a4c53,
 0x6e68616ed8d16e68c16e68a16e78d16e68396e68916e68296e68b16e9cd16eacd16eb4d16ed4d16e94d16e90d16e68816e68496eccd100dcd66e4c736e80996e4c636ed89a6e649a6e609a6e509a6e78996e4c3b6e4c936e4c2b6e5c9a6e589a,
 0x6668cb4c68833464813c4c934068934c68936e68933c68933a689334484900687500686500d8d40068cd0068c50068a500683d00689500682d0068bd0068b500d4d40094d40068ad00688500680d00684d6e88d16e68716ea4d16e80d16eb8d1,
 0x4c64835cb1336eb9625cb0c15cb1535cb0b15cb0d35cb1436e64c36e64a36e643b6e64bb6e64b36e64ab3464715c68cb3464616c68cb4c68cb6e68cb3464a134643934643b3464293464b95868cb3464b14e68cb6a68cb3464a93a68cb346409,
 0x4e5cab6a5cab625cab3a5cab505cab2e54092e5449665cab005cae40484b4c484b6e484b3a484b325871346473325c73325c715c64bb325c616c64bb4c64bb5464bb325c294e64bb6a64bb325ca96264bb3a64bb325c09325c496664bb4e0c0b,
 0x2e54732c54736a54736254732a38496654735e54635e54624c54632a50613454636a546262546362546266546366546200bcac00547500546500543d00542d00d4ac00c4ac00544d00ccac5e5cab5c5cab2e54616c5cab4c5cab545cab2e5439,
 0x6e80496ead325698d34c283b4c282b4c281b4c284b00bc5400985400c45400745400284f4c243a14243a3a48733c74916e7891404c4b5e50626250626650624c5c736e5c733a5c734c382b2e382b2c382b34382b3a382b4c54732a38392a3829,
 0xb8c40060a500b0c40060b500ccc40068c6447cd35688f95684fa6ead4256a0d356a0fb5288f956a4fb5280d36e80ea4074b34074d34074495280e9527cea6ea5325298cb5298d35298ab5298eb3a683b6e60396e74c166b8c366b8a366b8b3,
 0x62283b6e9c0b4c4c734c4c634c4c934c4c834a8cd35c95194884d35cb51b5a95195a8d0a5a91095aad0b5691096ca4a95e282b00bca400c4a400cca45c58a36658a20058a66660a24460b35c60b35460b33058a15860b36260b33a60b36660b3,
 0x5aacd15cb4d16ab8d36e680b5c98d33a1c2a6e682b3a682b5aacd14c40726660a26658a26668a266c4a15a98eb4c68736e68733a68733a643b6eb4d16eb9326ed9326eb5326a68aa5268cb5268ab6e5c2b3a5c2b3a283b3a282b66bca166bcb1,
 0x6eb96b529ca95c680a6c680a58680a52540a6ea4096eb80a6ed80a6eb00a6e68094c243a4c1c2a4c484b4c403b4c48824c382b4c40726260a26258a23a243a3a1c2a4c74294c141a4c38624c301b4c68634e64ab529cc95268cb529cd156a4d1,
 0x5cb4d15280d34e80d35680d35a80d36a80d34480d14888d14a90d16cb8d16c94d16eb0c96eb0c16eb0d16eb0e96ebca96e74a96ea0a96c98a96c98eb6ed9316ed9636ed8d16ed8ab6ed8e96ed8d26eb1016ca4eb6ea4e96ead4b6eb55b6eb4e9,
 0x5e58a266c4c158a8b166c4b1529cd16aa4d356a4d15aacd15c68cb] 38 46 4294967296 (.S [0x5464ab6ed9536ca8c96ed8ca6ed8c96e64bb6e64ab6eb0cb58a8c9549cab5ca0a95ca8b95ca0b96ed9626cb1536cb0eb6cb1435ca8c958a9396cb0d25868cb589cd25c68cb5c68bb5cb0d15c68ab5c98cb5ca9325c98bb5c98d35c98ab5ca132,
 0x6ed9416ea0aa6ca0ba505cab6ea0ea5074ab6ca0e96c74bb6c74ba3a5cab6e74a95474b954a0b96ea8b96ea8ab6ea8aa6e74a96ca0b96ed8b96ed9526ca8eb6ca8e96ca9436ca8ca5464bb]) (.S [0x5ab0c35488b154a0b94480b35480b15480d25468bb5468b36ea8b96ea8b16eb5536ea8ea5474bb5474b35aa8e96eb4d25aa8d15a74d25aa9015ab1035880d25868c35ab0d35cb0d16ab8d36ecca25cb0c15cb4c16eb8c16eb8a36eb9325c98d3,
 0x62583a62603b6260b366c4c16668c36accd162383b6eccc16eccd16ecc2a66682a6e742b3a68296a68726668723a382b6e68296e382b6ecc726e98734c68716298734c74715e542b3a384a2a38495e98ab4c54734c54495098a9505cab62b4c3,
 0x5e58295e88b36288b162bcb1]))) (.X [0x5cb42b5cb49b5cb5235cb48362b96a5cb4eb5cb41b5cb44b66b96a00b96f5cb51368b5136ab5135aad135aac735cb55b5cb55a5aac636cb55a68b55b5aac135aacc35aac935aac2b5aac5b5aacb36ab55b6ab55a5aac835aac1b5aac4b66b55b,
 0x5c945900b92e00b91500b87500b90500b86500d97400b87d00dd7400b81500b8c500b86d00b8a500b8f500b8e500b89500b88d00b82d00b85d00b8b500b89d00b92d00b92500b88500b8ed00b81d00b84d5eb96a5cb4735cb4636cb96a5cb493,
 0x6cb8636cb87b6cd1726ed9726cb8136cb86b6cb8f36cb8e36cc9726cb8936cb88b6cb8296cb82b6cb85b6cb93b6cb89b6cb95b6cb96b6cd5726cb9236cb8836cc5726cb8eb6cb81b6cb84b6ccd7200d9776cb92b6eb92b5c94115c94c15c94a1,
 0x6cc4116c74116c0c116ccc1100d91500d94d00d90500d98500d87d00d9a500ddb400d81500d8c500d86d00d8a500d8f500d8e500d99500d88d00d85d00d8b500d93d00d95d00d96d00d9ad00d9256cb9136cbd726cb8736cb94b6cb9036cc172,
 0x562c125a2c12342c124a2c12482c12622c123a2c12662c12002c176c88116cbc116c38116c80116c30116c3c116ed8136c64116c60116c34116c50116c78116c48116c44116c14116c2c116c5c116c58116c4c116c68116c94116c90116c4011,
 0x385c003c5c00985c00dc5c00605c00345c00505c00785c00705c00485c00445c005c5c00585c009c5c006c5c004c5c00685c00405c00745c442c125e2c12522c12402c125c2c124c2c126e2c12302c12282c123c2c122e2c122c2c124e2c12,
 0x6cd5696cd4d16cd5216cd4816cd5896cd4e96cd4196cd4496cd59900d9ae5c90296ab92300bca400a4a40080a400c0a40060a40078a400509500508d0058a4009ca4006ca400509d0068a46c505a00505f680c126e0c125a0c126a0c12660c12,
 0xd50500d58500d5a500ddac00d4f500d4e500d59500d53d00d49d00d55d00d56d00d4d500d52500d58d00d4ed00d59d6cd5116cd5796cd4716cd5496cd5016cd4616ed9ab6cd4c96cd4c16cd4f16cd4916cd4296cd4b16cd5396cd4996cd559,
 0x6cd5a36ed5a36ad0116ad0c16ad0f16ad0e16ad1916ad0896ad0596ad1396ad1596ad15b6ad0d16ad1896ad0e96ad0196ad0495a0c136cb4296cb4196cd56b6ed56b6ab4116ab4c16ab4296ab4596ab4b16ab5216ab41900d51500d57d00d54d,
 0x64c01164c0c164c06964c0a164c0f164c0e164c05964c0b164c13964c0d164c0e900c98668c94968c90168c9816cd19368c8796ed19368c81168c8c168c8f168c8e168c85968c8b168c93968c8d168c8e96ad1116ad1136ad1496ad1016ad181,
 0x64a4f364a53b6ea5035280a164a5035280596eb5235a90115a90c15a90295a90595a90b160a5016ec14b60a4c160a4a160a4f160a4e164c14b60a45960a4b100c14d00c10500c0c500c0a500c0f500c0b500c13d00c0d500c0ed6cc9836ec983,
 0x4e78894e78294e78594e78b14e7899569cf34e7881629cf34e7849669cf3009c75009c65009c7d00dd3c009cc5009c6d009ca5009cf5009ce5009c95009c8d009c5d009cb5009c9d009cd5009c85009ced60bd3968c13b62c13b66c13b00c13e,
 0xcd3500dd9c00ccc500ccf500cc9500cc8d00cd3d00ccdd00cc9d00ccd500cd8d00cced00cd456cd59b6acc116acc596acd5900d59e6c301a6ed81a6c481a6c4c1a4e78714e78614e7879689cf36e9cf34e78114e78c14e78694e78a14e7891,
 0x62bcc162bc6962bca162bc8962bc5962bcb962bcb162bd3962bcd962bc9962bcd162bce900c57e66c57966c58166c47966c5316ecd8b66c4c166c4f166c48966c45966c4b966c4b166c53966c4d966c49966c4d166c4e966c54100cd7d00cd85,
 0x4c74594c74994c74d100987500987d00dd3400986d00988d00985d00989d0098d50098ed00bd36569ce36a301a6cd15b1c2c136a385a62a0eb5ea0d162bd435ea0e900bd3500bcc500bca500bcbd00bcb500bcd500bced00bd4562bc7962bd31,
 0x363c6a263c6a343c6a6a3c6a623c6a3a3c6a5e345a60345a6c345a1e345a6e345a1a2c1330345a3c345a38345a24345a22345a2e345a2c345a36345a26345a34345a6a345a20345a3a345a68c0c300dcef4c74714c74796e98eb4c74694c7489,
 0xc48c00748c00444d00cc8c5e447a6c447a68447a6e447a223c133c447a223c3338447a223c2b36447a26447a34447a6a447a62447a3a447a66447a00447f5e3c6a6c3c6a6e3c6a1e3413303c6a3c3c6a383c6a643c6a243c6a223c6a1e342b,
 0x6e488a30488a24446b28488a3c488a24445b2c488a36488a6a488a66488a00bc9c00dc9c00789c00709c006c9c00d49c00c49c00749c26447b26446b284c8a26445b2c4c8a004c8f30341300bc8c00648c00488c00442d006c8c004c8c00688c,
 0x5260b26860b23c60b24e60b23660b23660b35660b23460b24860b26260b26660b20060b75e58a25258a23058a23c58a22c50932c508b4e58a23658a22c509b5658a23458a26258a26cd55b6aac596c607a6a607a62a0d33660923a4c7324447b,
 0xdd3d00dd5d00dd2d00dd256e4c736e4c636e78996e4c2b6e4c836e4c4b00dc9f68ac59243c33384c6368881100bcd400c0d4009cd400d4d400c4d40074d40068c75e446b62446b3a446b6a64c200bcc40064c40068c400c4c400ccc45e60b2,
 0x6e782b6e78296e78596e789b6eacf26eacf16ed4f26ed4f16e94f16e90f16e78836e78816ec4f16e784b6e78496eccf100dce600dd1500dd4d00dd0500dd7500dd8500ddb500dc7d00dda500dc1500dc6d00dcf500dce500dd9500dc8d00dc5d,
 0x4a89024889024480f26480f240785b4a80f24880f26e88f16e78736e78716ea4f16e80f16ec0f26ec0f16e78636e78616ed8f26ed8f16e787b6e78796ed0f26ed0f16e78116e786b6e78696e78e36ec8f26ec8f16e78936e78916e788b6e7889,
 0x2648792648112648692648312648292648592c4c93364c936a4c932648816e4c716e4c616e70996e4c916e4c296ed4996e4c816e4c495e4c8b6c4c8a26447b26441326446b26443326445b2c4c8a344c8b6a4c8a624c8b3a4c8b6e4c8944805b,
 0x1c30133230132430131814116ed8626c48626c4c6200d86400301500302d00d46400cc643238633c38631c302900386620345b2e406b6a406a20342320386120386320381120386b20385b6a4073203819244071384c632648712648616c4c93,
 0x6c78e300a4e400b8e40078e4009ce400ace46ea4e16eb8e16ec0e16ed8e16e9ce26e9ce16eace16ed4e100dce66a48832440496c487a243c13243c6b243c5b6a487a6a382a6ad0296c14126814126a14124814134814126614121c14111c1012,
 0x4a911264a4596ac94b56a4c356a4b35ca53a64a53a529c5b56a53a6aa53a529ce25c9ce24e705b569ce26cc0f368c0f36078116ac0f362c0f366c0f36a406260bd396cc13b68c13b609ca364c13b609c59609cd36ac13b609ceb609ce23c7061,
 0x66301a6a38626a38636a40736a48824a80594a90595e9cc35e9cb36aa45944781144785936609234447b34445b4a88596a4c826a405a6824326a24322424312440332024312018222038234a80a10094c50094a500945d00952748881148885b,
 0x4a90c15e68bb6a64925a90595688595aac5b44805b52805956a45b6ac0d36ac0eb6648625ca4595c9c595cb4596cd53b6a9c593248136abcc35e6cc3626cc3666cc3242c136a485a5cac595cacb13a445b66bcc366bcb36ed85a6c485a6c4c5a,
 0x6cd4896ed9816ed8896ed85b6ed9ab6c44296cd4896ed8e26c708b6cd4e16c70626a745a6260b36ed9aa6ed9ab62bcb36268bb6cd4f36a78115e60b362bcc366bcc36cd4e36a689a482c1348745948885b44805b40785b4e78596cd4995e605b,
 0x64c0a362447b62bcbb6660b36a74596a68596e9c5968141a68241a6ad0196a64726a68726a74726a381b6a40736a48836a4c936a4c4b6ed4996cc0696cc0a16cc0596a709b3244136c48116cd0896c44116c488a] 30 52 1792 (.S [0x60785b4e785b5660b368608b68acc16cd0c16cacc16cd4c16cccc16c78c36890c36c60123260134860126660123c60116a78c36c9cc36a9cc35678c35678b36cd13b689c596ad13b6cd0f368787b6878116878c3687859689cf268acf16ad0f3,
 0x6658926660936660b36accc16a64c36a64123248136a48116acc916a644a6a484a6ad04b66482a24442b68442968444b68447a68c87b64c46964506b6480a36080a1643c5a64345a64505a40505a64a45b60a45960805960505a609c5b52785b,
 0x625c6a2e586b62586962586b625cb262acb366acb166c4b1]) (.S [0x62bc6b5e345a5e445a623c5a62345a683c5a6ed05a68345a68445a68605b62687b343c5a5e746b62746b5e745b3a345a62745b6a74696a74596a68796a68596a74d26ad0c16a68c26accc362605b6ac4c36678c36278c36878c368c4f168ccf1,
 0x6e446b6cd1836ed9a26ed9a36cd1936cd08a6ed48b68444a6ad0496a44496a488b6a484b6ad0796ed47b6ac8796a487a6a447a6ac47b623c6a68c069683c6a68c86968446a6ac0696a3c6a6ad0696ed46b6ac8696a486a6a446a6abc8b6abc6b,
 0x64c06b6cc0696ed8696cc9836ed9926ed9936cc87a643c6b643c6a6ec8696ed9936ed87a6e3c6b6ed07b68c8796ed8796ed0796e447b]))) (.S [0x68cd00dcd66e689a00dc9c6e4c92004c976e48822648826e40722440722640723464ba325caa345caa0064ac005cac0068ac0054676e386224386226386220386200386400dc64004864004c640054640040646e301a2a301a00301f]))

def N26 : ℕ := 58
def P26 : ℕ := 0x93926b6a69686765646362615f5e5b595857555451504b494846454241333231302f2d2c2b2a292726232221201f1d1c1914131211100e0d0a09
def G26 : Pg := (.X [0xe19600e1be00e4be00e50600e4e6] 18 20 33554432 (.X [0x28484b00484e00487d00480d00482d00d09400481d00484d00d49400dc9400b49400c89400cc9400c49400e09400485d00d89400481500485500bc942848095650932848292848495a509364509362509370509332509328488b5e5093005096,
 0x64240b62240b70240b70240a4a240b5e240b1a2c1b1e2c1b562c1b682c1b6e2c1b3c2c1b642c1b662c1b622c1b702c1b6c2c1b1628195e2c1b2c481b28481b2e481b242c1932481b00240d00ac4c00b44c00c84c00c44c00e04c00944c00bc4c,
 0xe05500e17d701c1a70141a70201a00e01f6e141a1a2c131e2c132c48532848532e485356485b242c292c485b6a485b6e485b28485b66485b2e485b2a485b70485b4a485b6c485b26485b244459242c1100e00f56240b3c240b5a240b28240b,
 0x705092705c922c48132848132e4813561c0a56200a6a345a70345a703c5a00e19600e1be00e13d00e15d00e1a500e06500e0c500e10500e1bd00e11500e0f500e19500e18d00e0ad00e12d00e5c400e1b500e09d00e08d00e01500e0d500e025,
 0x5e509268509262589262509266345a665092563c4a6e58926e50926e5c92645892645092645c926a58926c3c5a6e345a6e3c5a705892] 2 56 128 (.S [0x5cb0e95cb12172b96300b96660b8e960b92172c17360b96100c17500c0ed00c12500e58400c16500c98600c98500c96d00c98d00c92d00e59400c97d70c98172e19300e19672e00a70080b70080970c01270c01170c81270c81172e01272e013,
 0xe4f77294f37294f20094f500e52c00b52e00e507729d035a9d0172b53b00b53d00b50500b52d00e56c5eb52972bd6b00bd6e62bd6962bd2972c57b64c56964c52972c98b64c5797298fb72b1335898f900b0ed00b12500b13500e56400b0fd,
 0xb1245890ea0090ef7290e9727ceb7290fa00e4ed00e52500e4fd]) (.X [0x700c1170301270301170601170801170581270581170881170781170501270501170cc11705c12705c1170541270541172e01272e013702c12702c11706411704c12704c11704412704411706811701012702812702811702012702011706c11,
 0x2c28124428122828122e281272281232281252281226281222281234281214101236281266281a560c12680c126e0c123c0c12640c12660c12620c12720c126c0c12140c125e0c12703412703411701c12701c11703c12703c11701411700c12,
 0x548c00948c00e48c00648c004c8c00688c004425006c8c4e44525c44525644522230523044526044524044524444525a44526444526644526244527244523244525244523444522228235e44523644520044574e2812562812302812402812,
 0x26447b5c4c8a564c8a684c8a404c8a2c4c8a2644836e4c8a444c8a5a4c8a644c8a664c8a2e4c8a2a4c8a704c8a4a4c8a724c8a26445b524c8a2644535e4c8a009c8c00447d00446500608c00808c00588c00448500788c00b48c00508c005c8c,
 0x547d00b8ac0058ac00548500d4ac0054a500ccac005cac00545d006cac5c549a56549a68549a2a4c6340549a2a4c836a549a6e549a5a549a2a509a64549a66549a2e549a62549a70549a4a549a72549a2a4c5b6c549a2a4c235e549a00549f,
 0x7034521a28131a282328345128305256508a68508a6e508a64508a62508a70508a32508b2844132844232844535e508a5644632844635c58aa5658aa4058aa6a58aa6e58aa5a58aa6458aa6658aa6258aa4a58aa7258aa2c549b2c548b5e58aa,
 0x3634236e14124a14121a14111a101236548b72586b72587b7258a372585b725893282c1370646a70341a703c1a70ac1970581a70501a70c819705c1a70c41972e01a702c1a70641a70481a70bc193234232c50632e50633250633650636e3452,
 0x70d400d4d400ccd40068bd006cd44e68c23868c24068c26a68c25a68c26668c23460bb7268c20068c7009cc40070c40080c400b4c400ccc40060bd00e4c40068c4006cc400608f6c2c1a6c481a6e648a1e34232c34232834232e3423323423,
 0x80bc00d4bc00dcbc0078bc00b4bc00c8bc00ccbc00c4bc0094bc00e4bc00a4bc00d8bc00bcbc2e54732e548b005caf2c4c792c4c632e589b2c4c233660633660233668c36a6cd2666cd272700b72704b7270cb00e4e700cce400e4e40070d7,
 0x6e642a6e482a70588a705c8a72e08a72547300e53d00e55d00e5a500e46500e50500e5bd00e51500e4f500e56d00e59500e58d00e4ad00e5c500e52d00e47500e54d00e5b500e49d00e48d00e4d500e42500e45500e57d00e4bf00acbc00d0bc,
 0x66549b685093404453665ca3724c63724c2340606340602372949172b4912e4c632e4c2372506b72500b72d0a172504b72e0a272505b72bca172508a72488a72445368481a6e5c8a2e44534054736e588a2c44534a5c936e342a6e502a6e2c2a,
 0x5e50936670cb3c0c0b4a140b] 47 49 1024 (.S [0x7280f27294f37294f20094f500e52c00b52e729d035a9d0100b53d00b50500b52d5eb52900bd6e62bd6962bd29]) (.X [0xc89500c89d00c88d64c57364c40b64c41b64c58364c44b64c4b36ac98a64c4a366c98a64c4bb64c49300c98f62bc0b62bd5b62bc1b62bc4b62bcb36ec57a6ec57b62bca364c57a64c57b70c57a62bc9362bd4b6cc57b62bc9b62bc8b62bc23,
 0x6ec95b6ec9036ec96b6ec98b6ec97b70c93b70c97370c95b70d19270c81970c98370d59270dd9170dd9270c8f370cd9270c98b70c92b72e19270d99200c93d00c80d00c95d00c86500c84d00c90500c8f500c8a500c8ad00e19400c92d00e594,
 0xdd0500ddad00dcf500dd6d00dd9d00dcbd00dd8d00dd2d00e5bc00ddb500dd7d70dc6970dc7970dd7170dc1970dd8170dcb170dda970dca170dd9970dcb972e1bb70dc5970dcc970dc9100e1be70ac3970ac7970ac1970ac5970ac416ec93b,
 0x70d9a36cd12972d9a36cd0916cd0996cd08900d9a66ed9396ed8796ed9716ed9a16ed9016ed8f16ed9696ed9996ed8b96ed8a970ddb36ed92972ddb36ed8596ed8916ed8896ed8116ed8516ed97b6ed9796ec41900dd3d00dd7500dda500dd85,
 0x72d17b68bd496cd17b68bc9968bc8964b40964c4196cbd736cbc916cbc996cbc8970d99b6ccc896ccc116ccc5168cd8900d13d00d17500d10500d11500d16d00d18d00d14d00d17d6cd1396cd0796cd1016cd0f16cd1696cd0b96cd1896cd0a9,
 0xb50500b4b500b4f500b4bd00b52d00e56c00b48d00b4d500d16e66bd3b66bd0372a51352889952888962a4f362a52b72c54a5ea5115ea4f15ea4b962bd4b72bd4b5ea4995ea4896cbd0368bd3968bd0168bd1168bcf168cd7968bcb968bd29,
 0x7294f172785972a4f172a4f272bcf172807b72d1027280637280b37289017280f372cd0172cd027280bb7280ab72950272807372d90272809972809b72808972802372805372ad3a729d03569cf35a9d015a9cf172b53b5a9c895a9cd100b53d,
 0x72e0b9725c597264b9725c91725c7172a4b9725c99725c897268b9725c21725c5172b4b1725cb172c4b17294497294b17294b9729459729cf1729cf272780972acf172acf272d0f172784972dcf172b4f172c8f172ccf17278b972c4f172e0f1,
 0x2c4c8b2c4c536658a32c50592e5869565cb32e58612e58816a5cb36e5cb32e58a1645cb3625cb3625cb2705cb32e5859325cb32e58912e58992e58892e58212e5851725c69725c7972acb9725c6172dcb972b4b9725ca172c8b972c4b9725ca9,
 0xa52c00bd2c4a780b6894f24a784b6e94f25a94f26494f26694f26294f27094f24a785b5e94f20094f76a68ba6668ba44809b44808b6a54826654822c54812c40712c48792c3c612c38623658632c4c7956589a6e589a64589a62589a70589a,
 0x5a94495a94b364b52a5a94bb62b52a5a94935a948b5eb52a569cf3709cf34e788b56a53a529cf3529c8b569d2a4e94f3669d2a709d2a709d2b529d2a6ed16b68b49168b489689d2a68b52a009d2c00940d00ad2c00944d00b52c00c92c00c52c,
 0xd59d00d4bd00d4ad00d4d500d4dd00ddae669d034e80d162101a6ec08962acb162acb970c41970c4b170c4a170cd8970c4b970c4916ec5596ec5836ec4b16ec4a170dd8b6ec4916ec4996ec4896ec42168cd395278bb62b4b362b4bb5a9409,
 0x2e40712e5873565caa6e5caa645caa705caa5eb4935eb48b64ac6164acb164aca164acb964aca964ac9166b8b166b88900cd7500cd8d00cccd00ccd500ccdd6acc696acc616accb16accb96acca96accc96acc996accd16acc216accd900d59e,
 0x62509364c48964bc896258a364c4b3562c126eb48970940970dd2b6eb8896494496680d364b4bb64b489560c1356203356203220203120383356a4bb6ed1736cd1736ebc89561c23203c331e1c211e1822363c23563c626e3c62703c621e3023,
 0x444c8a52888944808b4e8089529c8b5a9c8964c4a356509262ac9162509264c49362bc935650935658a3565cb372e1ba4a240a4a480a66688b5650935658a364c499644c8a62c08964c48b624c8a62bc8b5ea48962c089624c8a563c2270dcf3,
 0x6450936458a3645cb36e64a26e58a36e5cb3] 15 55 2147483648 (.S [0x70d8aa70d0ab70d09b72e1a172e1bb72e0a97094ab72e12a7094924a484a68889b444c8a5288895ea4896cbc896c548b6ed0a96ed8a96c545a6e54596ed85970944968547a684c7a703c4b72e07a70487a6ed0796e547a70dc7b72dc7b6e3c5b,
 0x72e1b372e09a72e0aa72549b72dcab70dca9]) (.S [0x62bc935eb4936e94f36e94bb72dd2a70dd297094f37094bb72e12a5a94937094924a485b56785956945956949156485b56505b565093565062563c63563c32562033565c43565863565cb262acb16ec8b16ec4b16e589b6eac796e587a6e5c7a,
 0x6e58236e58516e5cb36eccba72dcb96e78bb72e1bb6e58232c50233650237064217064a270508970501170502170cc6970646a70586b7058a3705851705cb370dcf17078bb72e0f270785a4a7859624c2364c49964b8b164589b64589264c493,
 0x6610136628231410112c54236654233654232c54636654633654632c28212a5023664c536650632a5063325063283011664c6b263421284c6366509a66509b2a509a284c236e4c696e50996ecc996e4c516e586b6e58a36eccb16e589b6e5889,
 0x6ccc32446366648a36648b00648f60648960b88b6cb8896ccd736ccd8a66c49a66302266502266c422666422664c22666c226634233258230064b73244635c588b2c446132588a36588b66b8b166588b6e64216ecc696e646a663012181013,
 0x36508a666ca1666c89365062666c623664633664a3666cca36648b00cccc])))) (.X [0x3e58a25858a25e58a24e50925c509242509238509238509328481b3050933a50924050922c50922c50934850924450923c50925a50926650922e50922e50934a50924c509272509228485b3250935250923e50925850925e5092365092365093,
 0x625cb24a5cb2725cb22e585b525cb26c5cb2345cb25e5cb2005cb72c506b4e58a25c58a24258a22c502b3858a22c501b4658a23a58a26058a24058a24858a24458a23c58a25a58a22e58a26258a24a58a24c58a27258a22c505b5258a26c58a2,
 0x90bc00d4bc0088bc0078bc00b4bc00c8bc00ccbc00c4bc00e0bc0094bc0098bc00e4bc005c5d00a4bc00d8bc007cbc00b0bc005c4500bcbc2e586b4e5cb22e583b2e587b2e582b2e581b465cb2305cb2405cb2445cb23c5cb25a5cb2645cb2,
 0x7288ba72b4ba725ca372c8ba72c4ba72e0ba7298ba725c5b7264ba725c9372a4ba727cba72b0ba7268ba725c4372bcba726cba005c6d009cbc005c3d005c7d00b8bc005c0d0084bc005c2d005c1d008cbc0074bc00c0bc005c4d0080bc005c85,
 0x485c836a5c835a5c83645c83625c83705c834c5c836c5c83585c835e5c83005c86385c7b405c432e4041725c6b729cba725c3b725c7b72b8ba725c0b7284ba725c2b7270ba725c1b728cba7260ba7274ba72c0ba725c4b7280ba725cb3725c83,
 0x5a80e34070cb4070db3a70ba3a5cb33e5cb33e5ca33e5c935c40433a40434040434840434c40433e404358404300404636502b36501b7280e100e50632505b36505b38586b38583b38582b38581b38585b4e5c835c5c832e4009605c83405c83,
 0x704d0070b50070a500c8e400e0e400705d0070cd0070950070d50070dd00e4e6405c933a583b3a587b4874b34a74b34e5ca35c5ca3405ca3485ca35a5ca3665ca34c5ca3585ca35e5ca33e583b3e587b407cb332481b3c5cb33c5c934e80e3,
 0x406ca35a6ca34c6ca3726ca336509b3e6ca3586ca35e6ca34c70a33e70a35870a3386ca14e70b35c70b34270b36070b34070b34470b35a70b36270b34c70b37270b33e70b35870b35e70b300706d00703d00707d00700d00702d00701d0070c5,
 0x3664913664936c6ccb3e6ccb586ccb5e6ccb006cce4e70db386c09386c19386cc16070db386c49386c816a70db5a70db6470db6270db7070db4c70db386c59386cc9386c916c70db3e70db5870db38506b38502b4e6ca35c6ca336502b386ca3,
 0x5e649336649300646d00642d00641d00648500d4cc0064a500cccc00645d00649500d8cc00649d4e6ccb5c6ccb366409426ccb36641936641b606ccb3664493664816a6ccb446ccb5a6ccb646ccb666ccb626ccb706ccb4c6ccb36645936645b,
 0x62485b70485b4c485b72485b6c485b3e485b58485b5e485b4e64935c64933248093864933248193260916064933248494064936a64926a64935a64936464936664926664936264937064934c64937264933248596c64926c64933e6493586493,
 0x6c64a35864a35e64a33664a3701c1a70141a00e01f5c2c1b382c1b602c1b402c1b482c1b642c1b622c1b702c1b4c2c1b722c1b3e2c1b582c1b282c0b282c4b4e485b5c485b242c0938485b242c1960485b40485b48485b5a485b28485b64485b,
 0x5c506b28342938506b60506b40506b2c506b48506b6a506b5a506b64506b66506b62506b70506b4c506b72506b6c506b3e506b58506b5e506b36502b3250695c64a33250293864a33260a16064a36a64a35a64a36464a36664a36264a37064a3,
 0x4c706b3e706b703c5a36649b2c484b72583b4e707b40707b4c707b72707b3e707b4c6cc3586cc32c140b1e140b1e342b5c342b38342b60342b40342b2c342b48342b6a342b64342b66342b62342b4c342b72342b6c342b3e342b58342b4e506b,
 0x5ab0b3585cb33e700b5cb0b360b0b35858a2621c1a4c5cb33e701b3e702b4484b3601c1a5a5c934c5c93585c936a3c6a4e5cb34e5c93643c5a40703b705892425cb34a5c934c70935870933e583b4c705b3e705b641c1a6a609266609248587b,
 0x401c2a4e3c6a6c58926c6cca6a6cca623c5a62c0b364b4b362b4b35eb4b35a58a2605cb35c5cb35e5cb36c3c5a6c5cb34c3c6a3e704b6ac0793e1c2a] 47 49 1024 (.X [0x5eb5115eb4f15eb4a166bd6b5eb5295eb4595eb4915eb5496cbd6b00bd6e62bc6962bd3962bc7962bd7362bce162bd1962bce962bd0162bcb162bc8162bd2162bcf162bd6b62bd6962bca162bd2962bd3172c57b62bcf962bd6362bd6162bcd9,
 0x62b53b72b53b5a9cc95a9c916cb53b5a9cf95ab1395eb53b5a9cd900b53d00b4e500b4c500b4ed00b50500b52500b51500b4f500b52d00b53500e56c00b4cd00b54d00b4fd00b4dd5eb4695eb47968bd6b5eb4e95eb4b15eb4815eb5216abd6b,
 0x609d034e80494e80b14e80816a9d03649d03669d03629d034e9901729d02729d034e80594e80c94e8091529d036c9d03589d034e80d9009d065e9d035cb53b68b53b5a9ce15a9cc15a9ce960b53b5a9c495a9d015a9cb16ab53b64b53b66b53b,
 0x7280cb72809372a50272d9027280f97280fb72b10272804172bd027280db72b53a72a53a00803d00807d00800d00802d0080e500801d0080c500804d00808500e10400805d0080cd0080450080dd4e80795c9d034e8009689d034e80e14e80c1,
 0x7258797288b172b4b172c8b172c4b172bcb172803972803b72807972807b72b90272800b72850272802b72d1027280e372801b728d027280e972c10272804b7280b372808172d50272890272c90272cd0272c50272e10272990172990272805b,
 0x4a78494a78b16494f34a78910094ed00944d0094b50094f50094bd00949564b52b00b52e62b4e362b4eb62b52362b52b62b53372c56a62b4fb5c3c3b3a3c3b483c3b4c3c3b583c3b2c3c39407c39407c79407c814480fb407c414c80c3725839,
 0x6a98fa5a98fa6498fa6698fa6298fa7098fa4c7c5b6c98fa5898fa4c7c435e98fa729cf9727c3972b8f9727c09727c2972d0f9727c1972c0f972d4f972b4f972c8f972ccf972c4f972e0f97298f972a4f972d8f972b0f9727c4172bcf94a7809,
 0x58987b58990b58a13258982b68b13258981b5898c35898eb5898b35898835899236ab1325898a366b1325898bb70b13258985b5898936cb13258984300b1374c7c6b4c7c3b4c7c7b5c98fa4c7c0b4c84fa4c7c2b6898fa4c7c1b6098fa4c7c83,
 0x5eb07b5eb10b5eb14368bd635eb0e35eb0eb5eb0b35eb0835eb0a35eb13372bd625eb0cb5eb0fb5eb0db00b96400b00d00b10d00b14500d16400b01d00c16400b04d00d56400c96400cd6400c56400e16400b05d00d96400bd6458986b58983b,
 0x60b80b60b90b60b94360b82b60b81b60b8c360b84b60b8a364c17270c17260b85b60b8cb60b89360b8d360bd7260b8db00c17760b96260b0e360b0eb60b0b360b08360b0bb60b13372c1624e7c7b4e7ceb5a9cfb629cfb529cfb5e9cfb5eb06b,
 0x6cc57362b8fb62b96362b96262b0e364c56362b13372c56262b0fb62c06b62c03b62c07b62c17362c00b62c02b62c0e362c04b62c08370c58262c05b62c0cb62c16300c11d00c0c500c98400c58400d98400c0d500c17d60b86b60b83b60b87b,
 0xcc2d00ccc500cd8500cc4d00d59c00cd9500e19c00cccd00cc9500d99c00cc9d66b0e372cd6200cd675a992364b5335aa5316cb5335eb53362b83b62b87b62b90b62b94362b8e362b8eb62b8b362b88362b92364c57362b8bb62b93372c572,
 0x6cd44b6cd4836cd59b70d9aa6cd4cb6cd4936cd49b6cd4d36cd4db00d4c500d59500d9ac00d49d00d4d56acc6b6acc7b6acc0b6acc2b6acce36accc36acc4b6acd9370d59a72d59a6acccb6acc936acc9b6accd36accdb00d59f00cc6d00cc0d,
 0x4680e34480e35a80e37288e17288e9729c7972707962b5235e84fa5e7ceb5eb4fb5cb02b5cb0eb5cb04b5cb0b35cb0835cb12364b9625cb0bb70b9625cb13372b9625cb0cb5cb0935cb0436ccd0b6cd46b6cd47b6cd40b6cd42b6cd4e36cd4c3,
 0x72700b728ce17270c17270c37274e172704b72708172d4e172c8e172c4e172e0e172e0e272705b7270cb72709372a4e172d8e17270d17270d372bce17270db64b9435a587b58587b5e587b5a80cb5a80db6cc1736cc163569ceb4680eb4e80e3,
 0xe16d00e19500e18d00e13500e5c400e0cd00e17d00e0dd00e01770281370445322281100e08c00441500445500608e6c609b00d4c400d8c400609d00608d6068c36468c36c68c33460890068c60068c500c0d400c8d400d8d400688d0070d6,
 0xc94500c91d00c8ed00c98500c88500d59400c91500c8f500c96d00c8bd00c98d00c92d00c93500e59400c94d00c96500c97d70c97370c98370c84970c96300e19670c80970c40970d80900e13d00e17500e00d00e0e500e18500e04d00e115,
 0x64c00b64c14364c02b64c0e364c01b64c0c164c0c364c0eb64c04b64c0b364c08364c0a364c0bb70c98264c13372c98264c05b64c0cb64c09364c16364c0db64c40964c55964c4e364c4eb64c44964c51164c52972c98a64c54900c93d00c955,
 0x70c80970c80b70c82b70c8e170c81b70c84970c84b70c8b170c8b370c88170c88370c91370c8f370c96b70c8a170c8a370c8b970c8bb70c93372e19270c85970c85b70c8c970c8cb70c89370c97b70c8db6ac8c364c06b64c15364c03b64c07b,
 0x706c0970981970b01900b84400744400904400984400b04400203f481c2a621c2a4c1c2a581c2a101c2a0e141a0e141b48141a4c141a58141a10141a10141b70b82970141970c02970c42970c86970c86b70c93b70c83970c83b70c87970c87b,
 0x5a240a28240a2e240a62240a72240a32240a24240a6c240a3e240a5e240a36240a00240f709c09703c09703c0a70700970240970580970400970400a70880970780970b409705009705c0972e00b702c09702c0a70640970480970d80970bc09,
 0x70c45970bc595c484a3c484b3c484a5a484a70484a72484b58484a4e2c0a5a2c0a642c0a622c0a4c2c0a582c0a5e2c0a00344c003c4c00584c00404c00d44c00784c00504c005c4c002c4c00484c00d84c4e240a38240a2c240a44240a3c240a,
 0x62407a4c407a6c407a5e407a00407f4e3c6a203c6a5a3c6a643c6a623c6a4c3c6a6c3c6a583c6a5e3c6a1e2c0b202c0b722c0b4e345a1e345a20345a5a345a64345a62345a4c345a58345a5e345a1a2c4a1e2c4a16240b202c4a5a2c4a70b459,
 0x4c202b4c201b7288e97288497288b1447ce3447ceb447c4b447cb37288fa447ccb447cdb5284fa5288f952990b5298e372a5325298fb5ea1325ea53172d16258203b58202b58201b00b88400748400b48400988400b08400bc845a407a64407a,
 0x56a8eb64ad5162ad5164c55362a94264c54164bc6964bd4364bca164bcc96cb0e362a50b6ca50b72e16272d9625c202b72bd6a4470cb5288e35e88e34470db6cc53364b0e372c962529ce35a406b4c406b58406b5e406b6cb90b70584a4c203b,
 0x64c48162983b4c1c2a4c141a5eb4e34c342b4c2c1b70b13344784958407b58405b5e88cb3a203b4480db5e88db70b4914c3c3b5a987b5e987b4c407b4c405b6a70c270c47970c4b170c4c960584a62584a64584a645c4a6ab0c148203b5e504a,
 0x5e407a62bc7b5e587b5e3c6a5eb4695e506b5e58a25eb4a164b03b62b03b581c2a5cb02b60b02b5cb083583c3b58407a583c6a58342b58141a58345a582c1b5cb0bb60b0bb58587b5cb0b3585cb258506b5858a258509258485b5eb4db4480cb,
 0x5a407a5a3c6a5a345a5a587b5a506b5a58a25a50925a485b666cca64c4b95a784b72e0e15eb4cb5a70cb5a70db5eb4e15e70db62bce164c4e15eb4b1625cb262bcb15eb48162bc815eb47962bc7962bc83] 15 54 7516192768 (.S [0x586cc360b0db586ca3586ccb6ab0d972e13a4e240b709c4a5a9c096a6c4a60704a6a704b64704a72240b72704972c04a72c84a72e04a5a9c4972b44b6cd4d96cd4e16c70db6cb4496cb4094e3c0b4e3c4b6c9c796c3c0b6c707a6c3c4b6c6c7a,
 0x72e18372e13172e0cb72e16170c53372c53172c98b72c00a72c80a72e00a729c0b6298fa72c4f972c98b72c8e264c0e36070da60b8db6070c260b0c35c6cca5cb0cb60b0cb60642a5c642a5cb02b60b02b58342b58506b5860a25864a25cb0db,
 0x72e17372e0ca72e0da72e0d9726ccb70b0cb72b8ca72b8c972b0c97098db70c17370c13372e18270c16370c0da6098d972c13172c0cb72c0d972c0db]) (.X [0x56a8e96478ea62a8e962b8e962ace964c4eb62b8b962c0b964743a62b8b162c0b164c4b35c90eb6294eb6294b36294bb62b9216290eb62952262743a62903a64c43b623c3b62587a62407a625c7a6c707a6c587a6c407a6cc47972d87a6c6c7a,
 0x5e74b25eb4b14e3c0b4e3c4b5a9c795a407b5a400b5a404b5eb8b35eb48162bc815c5cb35c5c8362b8b9625c8362c0bb605cb264c0b16478b362c0b96478ea62c0b164c4b35c74b35c74bb62b8e9628ce96274b36274bb62bce964a8eb62a8eb,
 0x72c58272c0d970c1317098c970b0c972e0e172e18372e13172e0cb72e16172c00a72e00a729c0b72e0e172e13a4e240b709c4a5e88cb44644a44704b64704a70704a72c0e172240b72704972c04a72884972e04a5a9c4972b44b5a9c0972b40b,
 0x6ca4e36288e162a4e162bce1648ce164c4e170c8e16cc1334684e3628d0962bd0b6cbd0b5e8d0972b8c97284c972d96972d9495e8cea72bd0972d17a72bce972bc8172bd6b72bcc972d97a72d97972bd6172c51b72c4c972c54b72c57b72c0e1,
 0x6c70db6c80db6c80e24070db5a70db5eb4e16cbce35e70db4470db5280e15aa4e3] 18 27 134217728 (.S [0x4c84cb6c99096c990a6c84c96c84cb6cc10b6cc10a5e84c96cbd0b60bd0b5eb90b60bd725eb8cb5c88cb5c88c95c98c95c88da5c88d95c98da5c6ccb5eb8da5eb8db6c642a6c649a6cb8d96c6c2b6c98da6c6c9b6cbcda5c6c926c6c92]) (.S [0x5cb0cb62b0ca70b0cb66c0d966c1626ccd615c64825864816cb0825eb0815e74835e88eb4474b25a88b168bd113a70836cb4b16c64816cb0c972d11172d17972d9a36c70816c70da6cb4da6cccd972d8da6c6ccb6cb0da6cb0d9666c926c6c92,
 0x72e17372b8ca72e0ca72e0da72e0d9726ccb72c0db6070db608ce3728ce172c11972c51b72c562]))) (.S [0x72b53b00b53d00b4e500b50500e56c00d16e00d16d6cd16900d9a66ed9a100dda500ddb500e1be00e0c500e1bd00e08d00e01500e05570dd9270c88b70c81370c85300e19700e19400c88d00c81500c85570c98a00c98f64c57a64c57b70c57a,
 0x68c400608f00608c3044520044573028122228127060117044117028110068c50070d67270d17270d37280e30080e54e80e1729d03009d065a9ce15a9d01])))

def N36 : ℕ := 51
def P36 : ℕ := 0x95946e6d6b6a69686765646362615f5b5a595857554c4b4a494846363534333231302f2d2c2a29272622201f1d1c1311100e0d
def G36 : Pg := (.X [0xc58600c57600c8a600c8be] 3 8 4 (.X [0x58101a5ea0215eb4215e101a60b82160101a12200b62101a00c41f62201b50201b5c201b4c201b58201b3e201b60201b56201b5e201b100c0b5a201b54201b4a201b] 13 17 64 (.X [0x4a34431a201128444322344122344362446b22340150446b5c446b4c446b22343948446b22343122343326446b58446b28446b60446b56446b22345b22340922340b22342952446b5a446b4e446b22341922341b54446b2234214a446b223411,
 0x1c1c2b1e340b6224421e343326343326340b26341b28343328340b28341b26445b28445b1e381b1208031c20331c200b1c201b1c343b1220136234431a20011c34435c34434834435834433e34436034435634433c34435a34435434431a2021,
 0x4e386a5aa0715a386a5a244258386a5c3c6a60b8715c244258244260386a1c080362386a623c6a1c34131e342b] 45 46 4096 (.X [0x5aacc15aac795aace15aac195aac215aad1100b55e5cb4015cb4715cb4b95cb5315cb5015cb5215cb4b15cb4995cb44964b96b5cb5635cb4f95cb4a15cb55b5cb5595cb4e95cb4d15cb4c15cb4295cb4795cb5495cb5535cb5515cb4215cb529,
 0x5aad3356a93100acbd00ad4500ad3500ad0500ad2500acb500ac9d00ac8d00c95c00acfd00aca500aced00accd00acd500acc500ace500ad2d00ad155aac415aac015aac715aad415aad215aac995aac695aac495aac8964b55b5aaca15aace9,
 0x5c99034c80314c80b14c80994c80696499035899034c80a14c80594c80e94c80c94c80d14c80794c80e15a99035499035698715698b95cad335699015698b156989964ad3358ad335698f95698a15698595698e95698c95698d15698795698e1,
 0x4878896490f34878a14878594878c148787900907500909d00908d00c9240090a500905d0090c500907d0090f500ad266474d26470d200c8d74068b95080d35c80d34068b14068994680d36480d34068a15a80d34480d34c80714c80b9509903,
 0xc80d00c8cd00c87d00c90d00c8dd00c81d00c95500c82500c92d00c8c75aad2b3a68bb3868bb3c60313c60993c60896478c36478c23c60a13c60593c60794680cb4480cb5cacbb64b95a5cacfb5caca35caccb5cad2b487871487831487899,
 0x44789b5aacfb38609b4678a34478a33a607b3868b3648d026489023a60a33860a35098fb5298fb5cb0295aa8295ab0015aa80100c8be00c8a600c98d00c87500c8bd00c83500c8b500c89d00c86d00c84d00c88d00c96500c8fd00c8a500c85d,
 0x5aacb35aac9b505c7b5a5ca35aacbb50909b5090a344787364b55a64a132445c7b4480bb5098bb] 31 37 2097152 (.S [0xc49400488500485500509662180b161809002c35002c0d00445e264459284c89284c5900509500509d00508d00505d64509100c8a66464936464916464a36464a13e6491647ccb3e64a14a7c916494fb6494fa4a7ca14a7ca34a7cc94a7ccb,
 0xc40d00c417621c1362303b181c1100c40762140362282b14140100c45400280500282d00405662406320303920301100c48400403d004055004065004015624883244051004886]) (.X [0xb55400a93d00a81d54944362a92a54947354949b54946b54944b54948b5494a354947b549d2a54941b54942300a92f4a7c436294fa4a7c735c94fa4a7c6b4a7c4b5894fa5694fa4a7c5b4a7c7b4a84fa5a94fa4a7c1b5494fb5494fa4a7c23,
 0x5cb1525cb15358a90358a83358a8b358a89b58a86b58a84b58a88b58a8fb58a8a358a85b58a80b58a8cb58a82b58a82958a87b58a81b58a82358a92b00b15700a84500c55400a80500b95400a83500a86d00a88d00b15400a85d00a80d00a82d,
 0x62b9625cb0035cb0735cb0bb5cb0335cb09b5cb08b64b9625cb0fb5cb0a35cb05b5cb00b5cb0cb5cb02b5cb07b5cb13b5cb01b5cb1535cb0235cb12b00b00500b96400b10500b02d00b0e500b56458a84362b15258a80358a80158a87358a8bb,
 0x5ab0735ab0bb5ab0335ab0b35ab09b5ab06b5ab04b5ab08b5ab0a35ab05b5ab00b5ab07b5ab01b5ab1535ab0235ca529549c795aa93b62b93362b90362b95b62b8d362b96b62b81962b82100c5775ca8bb5ca8fb5ca8cb5ca92b5cac015cb043,
 0x447ccb447c7b52a10b5ca0fb5084fa52a0fb5088f95ca5395cb53b5aa5395094735094bb50949b64a12a5094fb5094a350947b50950b5094235aa1295a9d2a56a1295aa8735aa8bb5aa8b35aa89b5aa84b64b5525aa8a35aa87b5aa8235aa92b,
 0x5aac49589c69546409569819561802562c02589c3162a8cb62a92b5698215a98215aac215494195ca0215ca0195c98195cac195cac09648d0a4684fb4684a34684cb4684db528d09529cfb529d0b62b41962b421447c73447c9b6488fa447ca3,
 0x56509b56508b5aaca1563c735aac795494695494595aacb95aac694e386a5aacb15cac41589c59] 2 7 4 (.X [0x623c1962a81962101962941900c44500c47500c4bd00c57500c53500c50500c43500c4b500c49d00c46d00c44d00c48d00c98c00c56500c4a500c55d00c45d00c40d00c4cd00c4d500c47d00c56d00c41d00c55500c42500c52d00c417621c13,
 0x54200a62b02162ac4162200a622009623809625c0962b809629809628009621809624c0962340962240a62240962440964c40b62500962ac09622c09626409623c0962b409625c19629819624c1a624c1962441a64c41b62501a62501962ac19,
 0x402c322c2c32262c33262c32222c32642c32282c33282c323a2c32322c32302c3216182b382c324e2c32002c371604035c2c0a4c2c0a16180a562c0a5a2c0a2e101a50101a4c101a64101a28101a56101a1e101a5a101a54101a4a101a56200a,
 0x1a2c3326345a64345a28345a56345a1a2c0b1e345a62445a222c032e445a5c445a2c445a26445a64445a58445a28445a56445a222c0b30445b5a445a4e445a54445a4a445a00385c004c5c00345c00445c00505c00605c003c5c2e2c324c2c32,
 0x887c503c725c3c724c3c72403c721e38331e384b563c723a3c721e380b1e382b5a3c72443c72003c772e386a50386a4c386a40386a1c343364386a28386a56386a1c340b1e386a5a386a54386a4a386a44386a1c345a2e345a4c345a40345a,
 0x54343262340a1c340b1a180a26340b1e340b2634331a180b64c47a643c73643c33643c4b643c5b647479643c0b643c2328383328384b28380b262c2b282c2b00a07c00987c00807c00c87c00747c00647c00847c006c7c009c7c00a87c00947c,
 0x284c032e509b50509a5c509a4c509a40509a46509a56509a3a509a34509a30509a284c2b38509a5a509a44509a00509f62508a2844035c508a284c8a28440b6238321c18035038325c38325838321c182b5a38324e38321c34335634321e3433,
 0x6470a1646ca264b4a26488a2283c4956507b5a507b4e507b54507b283c214a507b00507500a0a40098a40080a4008ca400504d00c8a400b0a4007ca40074a40064a40068a40060a400507d0070a4006ca4009ca400a8a40050250094a40088a4,
 0x64b8d26498d26480d2648cd264acd26468c964b4d26488d264c4a2645003645ca2645ca164a0a264b8a26498a26480a26450336458a264509b648ca264508b64b0a2647ca264505b6474a26474a164500b6464a26468a26468a164502b6470a2,
 0x64a0b964b8b9645c99645c49645c8964acb96474b96470b964b4b9645c2100c8be5c180a624c8a264403504c8a584c8a564c8a26440b5a4c8a4e4c8a544c8a4a4c8a30505b3a68cb3868cb2e50732e3c4b6488c96480b96480c964c4d264a0d2,
 0x645c9b585c9b565c9b5a5c9b4e5c9b545c9b2e4c214a5c9b545c8b00588d005825625cb32e588b2e5889645cb3585cb3565cb3325cb3385cb3545cb3005cb600c4bc005c75005c35005cb5005c9d005c4d005c8d005c5d0074bc005c0d005c25,
 0x64180a56180a32180a0c100a56588b54588b644c0164ac99644c2964b4995424234a242364384b58384b56384b5a384b54384b1c24214a384b504c73263849644c73584c73564c735a4c734e4c73544c732638214a4c732e4c71505c9b2e4c49,
 0x6470593864bb3864b36470ca38645b4470c9446cca64a0711c04035c80cb12040358240a5a240a64c4ca64c4c964b8ca64b8c9648cc964b0ca64b0c9647cc962b87162b8b962b93362b93162b90164c57262b8792e180a4c180a40180a26180a,
 0x54508b2604035c6429582423543c731c242962ac895aa0215aac495a2423263829645c5b325c5b543c6b62b47162b4991e182b38605962ac6926182b5c3c3262b4495870b33a6cbb6474da3a6ccb3a6c7b4674d94688db4070bb385cb35870bb,
 0x1210011c2401263801563c735aac795cb479645c33325c33645c0b56605b5094734a3c73549c7954947958582258a82354942154242354384b543c72549c71549471544c7354942154101a54244254201b54344354386a544c8a54446b54509b,
 0x5c94fa5c7cca5c642964b8c964b8ba5cb0bb56982156242356244256987956384b563c7256344356386a564c73564c8a56446b56344354982156a8235aa0215cb4235aa8215a94215a24235cb4735a384b5a4c735aac995aa0795a3c7232182b,
 0x4e3c7364c4ba64c4b95c10016474596474793a64bb6474ca3a645b3a642b3a647b4674c9467ccb528cf95294fb5c94735ca5295c9423] 4 43 4294967296 (.S [0x64b0b164c4b364c56364b03264c55a64c55964ac3364ac9a564c7264ac7256384a562433564c4a64ac4a563822561822564c22562422]) (.S [0x563c5b5aac795a3c095a3c725a9c73509c71503c7350987950847b44847940647b44647b3a64793a3c2a1e242b1214025c9c715038225c38225a382256a0795680795aac7b5688794c3c2212100356100156a0215cac23569821563c225aac23,
 0x2e2c33585c5a585c5b64c53262985a4c2c33402c33402c0b405c5b4074bb4074ba3a5c5a64c45a645c59642c3364b05a647459642c0b56985956805964ac5b56983156803164ac33403c33403c5b403c0b4c3c334c3c5b569879568079563c33,
 0x64b0b264c4b364c56364c40a64b00a64800b588009588032585c3364b0b964c432645c3164b03264180b4c8031649833])) (.S [0x5097284c83264883005c94005894004c940050942e4882644882284882004887004884005c84005884004c8400c8840050842e40622c40626440620040672e303a20303a2c303a64303a2e1c12201c12201c132c1c12641c12181c12181c13,
 0x2c48830058950058852e58912e5881005cb6005c95005c85005cb5645c91645c8100c8be645093645ca2645ca164508300c8a4]))) (.X [0xc97400b8a500b85d00b85500b8ed00b80d00b86500b8c500b94d00b8e500b8f500b81d00b82500b81500b9155cb44362b96a5cb4735cb4335cb49b5cb46b5cb44b5cb48b5cb4a360b96b5cb45b5cb40b5cb4e35cb41b5cb4235cb51300b96f,
 0x62b8a362c17262b95b62b8eb62bd7262b86362b8c362b94b62b8e362b8f362b96b62b81b62b81962b82362b82162b81300c57700b84500c57400b80500b87500b89500b93500b83d00b88500b92500b83500b89d00b86d00b91d00b84d00b88d,
 0x62c01962c02100c58600c49500c53500c4ad00c43d00c48500c52500c98c00c58500c55d00c57d00c46500c4c500c4e500c4f500c56d00c41562b84362b80362b87362b89362b93362b83b62b88362b92362b89b62b86b62b84b62b88b64c572,
 0x60bc9160bc8160bd2160bc9960bc8964c17b60bca160bd5960bce960bcc160bd4960bcf160bc2160bc1100c17e00c12500c98400c0a500c15d00c17d00c0c500c0f500c16d62c04162c09962c08964c58362c0a162c15962c0e962c14962c169,
 0x5eb4e95eb4c15eb5495eb4e15eb4f15eb5115ca4915ca4815ca4315ca4995ca4695ca5195ca48964b94b5ca4a15ca4595ca4515ca4e95ca4095ca4615ca4c15ca4f15ca51100b94e00bd4500bd5d00bced00bd4d00bce500bd6d00bd1562c17b,
 0x627011620c11621011467491467439467481467499467489648ceb4674a1467451467461467411008cee528c91528c39528c81528c99528c8964a51b528ca1528c51528ce9528c615eb4915eb5415eb4815eb5215eb4995eb48964bd6b5eb4a1,
 0x3a303a52303a38303a44303a1c1c12241c122a1c12201c12401c12261c121a1c12221c12641c12281c123a1c12181c12381c12441c12622011623811624811625411621c11624011624c1162341162241162441164c413625011627411623011,
 0x62201a620c01624c1a62441a64c41a64c41b62501a620c0b62b41962b4215aa0915aa0815aa0995aa08964b5435aa0a15aa0515aa0e95aa0615aa0c15aa0e15aa11124303a50303a4c303a2a303a20303a40303a26303a22303a64303a28303a,
 0x6499034c80a14c80614c80d14c80c15698915698a956988156990156989956988964ad335698a15698615698d15698c15698f100ac9500ad3500acad00ac8500ad0500ad2500ac9d00ac8d00c95c00aca500acd500acc500ad4d00acf500bd5e,
 0xac840060840078845040625c40624c40622a40624040626440625640622030533a40625240623840625a406244406200406728343b0808036470d200c8d74068914068a94068994068896480d34068a14c80914c80a94c80814c80994c8089,
 0x50888964a1135088a15088515088e95088c15088e164403b28403b62c16b60b49160b48160b49960b48960b41960b42160b41134549300c8bc005caf005cac0068ac0054873a4882004884009884005484008084009084004c8400c884005084,
 0x4c48824048824848826448822848825648822440535e48822440633048823848823c48825a488244488200488762c15b60ac815274935a0c1362b49962b48962b4a162b41962b4214470914470814470994470894470a1508891508881508899,
 0x564c923a4c92344c92304c92524c92384c923c4c925a4c92444c9200a0a40098a40080a40090a400c8a400aca40074a400bca40068a40060a400a4a40070a40078a400b4a40088a4284883005097004c940050940048256248825048825c4882,
 0x64b4a264b4a16488a26488a100c84500c98d00c89500c83d00c92500c89d00c86d00c88d00c8a500c98500c97d00c86500c8c500c8f5645c33645c5b645c0b00c8bf625082284063624c82264063504c924c4c92264883404c92484c92644c92,
 0x6480a16490a26490a164503364503164509964506b64506964508b64508964aca264aca164505b6450596450516474a26474a164bca264bca164500b6450096450616468a26468a16460a26460a164a4a264a4a16470a26470a16478a26478a1,
 0x6498c16480c26480c16490c164603164609964606964608964c0c164acc164605964bcc164600964a4c16478c164b4c16488c164504364504164c4a264c4a164509364509164a0a164b8a264b8a16498a26498a164503b6450396450816480a2,
 0x4c78c34c78c24878c23c60333c609b3c606b3c608b6078c25678c23c605b5e78c23c600b5278c25a78c26468996468896474d16470d16480996480896250925c50922848832848533a509228486352509240609b40608b64604164c4c164b8c1,
 0x56900b56a5225aad2200a12400b92400992400903500ad2400905d00900d00a52400b5244878436290f25c90f25c90f348783348789b48786b48788b6090f25690f25690f348785b5e90f248780b5a90f25a90f30090f73c60436278c25c78c2,
 0x50989350988350989b50988b5098a352a1325c98f35298f36299225099225c99224c908b4c90c35299224c90f34c78934c78834c789b4c788b4c78a362ad2362ad2256908356903156903356909b56908b5690a356905956905b5ead22569009,
 0x2644592644513a4c8b264409344c8b524c8b384c8b5a4c8b264421444c8b004c8e62509b50509b5c509b4c509b284c81284c8956509b284c59284c513a509b284c09284c6152509b38509b5a509b44509b5c90c35eac815eac896298c35c98c3,
 0xa46d00a48d00a45d00a45500a40d52a09b52a08b52a11300a5475a909b504c825c4c823a4c82524c82384c825a4c82444c8222385122386126446322305300c48c004475004455004465004425264471504c8b5c4c8b4c4c8b404c8b564c8b,
 0x1c302b64c43a10080362900962c12352900948180b52180b482c33161809522c3300905c002c35002c0d00445e44609b3a4c8b00748d0074553a709b3a708b0074e738689b38688b3a70d22638615aac835aac8b5aad4b00a49500a48500a435,
 0x5aa0995cb49b5a4c8b64c58352a08962c0c3444c8b624c8a64c48a52a08148440a5e482260202260bc2162100162b82162b4216210120808035c10126010125e10125a10121210115c243a121c131c24391c1c2b1c30035c38621c303b1c3053,
 0x44808b52446b52a08b50888950988b4c808956988964c5824c80895ea09352a0915c4c8b5048825aa081524c8b504c8b52a09b5aa0895cb48b] 4 46 4294967296 (.S [0x62bc9164c49164c57964c49a62b49b5a4c8a5aa48b52888b5a888b52748b44748b3a44525244524444522238531c282a1c14021c20031c1003100c035c0c015a4c225a44225c10015cb4215c101b]) (.S [0x64c52262c1216290c348444362908a48446b3c44433c446b30444362608a52906952786952446b5c90415c60415c78415c44435c90895c608a5c60895ca4895c788a5c78895c44625c38635c383a5c243b5c20125c24125c38225c24225c1013,
 0x62bc9164c49164c57962609364c4c26260423c60413c3443487869486041487841609041629093]))) (.S [0xc8a464509a00509f645c9b645ca300c8bc645cb2645cb3005cb7005cb400c8b400588f2e4c8a644c8a284c8a005c8c00588c004c8c00c88c00508c2e446a2c446a64446a00446f])) (.S [0x588d2e5889005cb6005cb5005c8d00c8be645ca200c8a464509a00509f644c8a284c8a005c8c00588c004c8c00c88c00508c2e446a2c446a64446a00446f2e34422c34422234426434422e201a2c201a1a201a1a201b22201a22201b64201a]))

def N46 : ℕ := 50
def P46 : ℕ := 0x97966f6e6d6c6b6a69686765646362615b5a5958574c4b4a494837363534333231302f2d2c2b2a29232221201f1413121110
def G46 : Pg := (.X [0xc4be00c17600c17e00c4ce00c4b6] 42 45 33554432 (.X [0x62a92b5aa9095aa9115aa8f15aa8f35aa9015aa9035aa8895aa9215cb5535aa8b15aa8c15aa8a95aa8b95aa8f95aa9295aa92b5aa8e95aa9195aa91b5aa8995aa8d15aa8c95aa8cb5aa8d95aa8db5aa9315aa8a15ab15162b5535aa8815aa943,
 0x4a80c14a80a94a80614a80b94a80d14a80c94a80d94c95034a80a14a80396295035ca90356a9035ca91b56a91b58a91b5495095494f15495015494895ca92b5494b15494c15494a95494615494b95494f95494995494d15494c95494d95494a1,
 0x4268c3385cb34c7ceb5691134280d356a8fb4c94d3386cbb5ca8f35ca8cb5cb5435ab1414c94fb628502426ccb56a9236270da00c4df4280db406c895c80db406cb1406ca9406c61406cb94c80db406ca1406c395680db6280db4a80894a80b1,
 0x565cb356a8bb62ad524c5cb356a8c34280b356a8d34c94bb56a8eb62992a] 11 16 64 (.X [0x5c100a5c0c0a00c00f1a2c035c180b46180b58180b60180b5a180b50180b1218031c2c2b5c2c33161809462c33161801582c33602c335a2c33502c33202c31202c335c405b202c09202c0b46405b202c0158405b202c2960405b5a405b50405b,
 0x5a345a5a20325c385a5c345a5c20325c24325a0c0a] 41 44 33554432 (.X [0xc4f500c48d00c4b500c4ad00c46500c47500c51d00c41d00c49d00c46d00c44500c4cd00c57d00c4a500c43d00c58500c54500c4d7627cd3487cd16290fb5290f95290d162a52358a52158a52358a4f958a4fb58a4d158a4d362b14b62b14a,
 0x2c54993258ab2c54796058ab5a58ab2c54815058ab0058ae0084b400581500588d00b8b400580d0058550058ad0070b400586500581d00586d0058450058950058050058a500583d00587d00c0b40058856278b1628cb16264b162a0b100c4b6,
 0x60486b50486b2a48112c54932a48612a48192a48692a48415e54932a483960549350549300541500548d00b8ac00540d00546500541d00549d00546d00544500549500bcac00543d00547d00c0ac00b4ac0054853c58ab4058ab5c58ab2c5409,
 0xc58400c16d00c14560101a00c01f2c547b2648632c201b1c201b46201b26201b5e201b60201b12201b50201b1a20112c34431c34434634431a20192634435e34436034435034432434112c486b46486b24341926486b2434415e486b243439,
 0x2c543b2c305360386a26483b6024421c343b2c54631220132c548b26305300c4ce00b884005486601001600c0100c17e00c17600c0f500c01500c15500c08d00c17500c05500c06500c11d00c0cd00c00500c17d00c0a500c03d00c07d00c02d,
 0x5c58aa5c4c826058aa2c0803604c922c5413] 35 40 8388608 (.S [0x22303960446328441128446128443960508b00501500508d00505500506500500500503d00507d00502d00c0a40058a66258a16258a36264b30064b53c64b16278cb0078ce4678b14678c9628cf3508cf1508cf3508cb1508cc9508ccb62a11b,
 0x3c5500507e283c5228282a1e282a1414022814021e1402602801605001603c01601401602812600803603c12601412601c13181c1160303b223011]) (.S [0x54a08b5ca94254a06354a11b54a0cb54a0a360a94200a94400a10500b94400a00d00a05500a12d00a00500b14400b544508c8b5ca11a508c0b508c53508c6350951a508c1b508c9b508c6b508c43508c035ea11a58a11a60a11a5aa11a00a11f,
 0x5cb4235cb4ab5cb4735cb52b5cb41b5cb49b5cb46b5cb4435cb4cb62b96a5cb44b00b96f5aa0f35aa08b5cb5425aa0b35aa00b5aa0535aa0515aa0ab5aa01b5aa06b5aa0435aa0cb5aa0035aa0015eb5425aa0a362b54260b54258a00954a0f3,
 0x5699095698e15cad095cace15cad3100b90d00b81500b88d00b8b500b80d00b82500b85500b8ad00b8e500b86500b87500b81d00b89d00b86d00b84500b93500b80500b8a500b83d00b95d00b82d00c17400b84d5cb4f35cb5035cb4b35cb40b,
 0x60b82360b86360b87360b81b60b89b60b86b60b84360b8cb60bd7160bd7260b8a360b83b62c17260b96b60b84b60b9435ca00942708b4270894270514270634270614270014270a34270a142703b4270394270790084e64c84e15cb4015ca001,
 0x60541a60381a604c1a60341a60201a600c0162c01a60b41960241a601011603011603411602011606411601c1160241162bd7300bcf500bccd00c57c00bd6d00bd4560bca960bc1962c17b60bd6900c17e60b8f360b81360b95360b8b360b821,
 0x42303a42303b3c303a40303a22303a22303b2c303a2a303a38303a38303b4a303a26303a32303a36303a28303a28303b62303a00303f181c125eb4895eb4a95eb4195eb4a162bd6b60bd6b2c343b2a343b1c343b26343b1a1c121a201360581a,
 0x8ca40064a4006ca400c4a400a0a442508a54508a40508a5c508a28445338508a4a508a36508a28440328447b5a508a00508f2a4c892a447b4244623c44625444624044622c44622a44623844624a4462324462364462284462624462004467,
 0x62a0b24258a23c58a25458a24058a22c508b5c58a22c50533858a22c50634a58a24658a23258a23658a22c50032c507b6258a26258a36058a25a58a25058a23c54a24054a23254a26254a25a54a25054a20078a40080a40058a40054a40094a4,
 0x62bcc962c0c962a0c96270d96284b16284b26278b16278b262a8b162a8b26280b262588b62b8b16270b16270b26258636258736294b16294b2628cb1628cb262589b62586b6258436264b16264b2626cb1626cb262580362c0b262b4b162a0b1,
 0x548cf24680f246789b5478ca5c78ca3c64ab3c64734a78ca4a78cb4678ca3c649b3c646b3c64035e78ca3c643b6078ca5078ca6284c96284ca6278c962a8c96280c96280ca62b8c96264a96264716294c9628cc9626499626469626441626401,
 0x50789b5078012c547b2a4c79508d03263053321c12001c176280a94264b362508b62506362c0a260a0095ea08960bd4360a86160a899548cb3548c9b00705500700500707d386cb30070df60b55360b4b160b4a960b4194a788b4a78b34a789b,
 0x62b4a960b8216010015c1012080803601012121011120803121c135c243a121c03121c2b60243a1c1c2b1c24395c38621c30531c303b1c302b6038622638615c4c8a26445326446326447b2c4c8940648b4064ab32508b32503b5a28025078ab,
 0x2c3c033858513858013858794270b14a84b14a588b4a589b5494b154589b5c588b5c58ab5c589b54a0b350588b5ca0b35058ab50589b5aa0b360b8b160581960b4b160a0b162c0b162c0c962c17a60bccb62c17b5e783960bcf350540a3c503b,
 0x5c343a5c243b5c20125c24125c10135c100260780160340160a0015c2402121001121c016024035c242a1214035c382a1c24295c38521c282b5c58522c28035a58525c44522c44532228035a44522644515c4c52263851263c532c3c532c4c79,
 0x2c44033c548b40548a62548b5a548a4a80895078015044015058015ca0a95ca00100588c00548c004c8c5c78895c80895c588a5c548a5c94895c44015cb4895ca08a00b88e5ca8995c4c8b5c94991a30035ca8615c4c625c30015c38635c383a,
 0x623462624c63003864004c6400346400a866544c6354949b5094995095025080aa5a80a95a541a624c8a504c8a5a581b5c64415c78695c64695c34015c546b5c54435c546a5c34435c78b25c64b25cb4b15c34021a0c032c0c015a58023c4403,
 0x32203b60644132383b00383c00203c001c073c1c013c34033c343b60786960786a60646a3c386b32386b60386b62787162386962647162c07162c072623862])) (.S [0x5eb96162bd7300bd7500bcbd00bd6500c57c60bca900c17e00c0ad00c01d00c06d00c04500c09500c17d00c58400c17700b8ad00b8bd00b81d00b86d00b84500b89500c1745cb0bb00b96700b96400bd6400c56400c1645eb14a60b14a00b14f,
 0x62486a2a34422e34422434426234422a201a2e201a1a201a24201a62201a605419605c1960341960201960481962c01b62b81b60b8ab60b8bb60b81960b81b60b86b60b84360b89362c17260b96260bd635cb0bb62b9625eb8a95eb8b95eb8bb,
 0x5cad00c4be625ca900c4ad00c4bd6258ab625cb200c4b700c4b46258aa0058af0058ac005cac00c4ac2e54926254920054972a486a2e486a])) (.S [0x4c972440332c488224400b3048822e488226488224405b3248826248825a488224404b005884006084005484004c8400648400488400508400c08400404d54405a48405a2c405a30405a2a405a52405a2e405a32405a28405a62405a00405f,
 0x5487304c932a485b304c83324c83624c832c48332c480b2c481b2c485b2c486b2c484300889c00909c00b89c00609c00a49c00749c009c9c00649c00b09c00c49c00b49c2648335c4c9226480b26485b26486b324c9226487b624c925a4c92,
 0x3258aa3658aa4c58aa2c54a35658aa2c547b6258aa5a58aa5058aa0058af0088ac0078ac00a8ac0080ac0090ac0058ac0060ac005cac007cac0094ac0074ac009cac008cac0064ac006cac00c4ac00b4ac00544d00a0ac2a40332a400b2a407b,
 0x7cb40094b40074b4009cb4008cb400581d00589d00585d00586d0068b40058450064b4005895006cb40098b400acb400587d00b0b400c4b400c0b400b4b400584d00588500a0b44258aa3c58aa5458aa4058aa5c58aa3858aa4a58aa4658aa,
 0x4e4c73584c73624c73604c732638492c4c315c589b2c4c092c4c2152589b2c4c714e589b2c4c592c4c6958589b60589b5a589b2c4c490084b40088b40078b400a8b40058350080b40090b400b8b400580d0058250060b40070b400a4b4005875,
 0x3024235224233e24233a24234e242334242358242362242360242300242644384b48384b5c384b1c24091c242152384b3e384b3a384b4e384b58384b62384b60384b6258932e4c6b624c6b444c73263831484c735c4c73263809263821524c73,
 0x62a8b26258336280b26290b262b8b262580b6260b26258ab6270b16270b262a4b2625cb2627cb26294b2629cb262581b62585b6268b2625843626cb26298b26258a362acb262587b62b0b262c0b262b4b262588300c4b74424234824235c2423,
 0x62acd162b0d162c0d162b4d16284da62a8da6280da62b8da6294da626ccb6298da62bcda62acda62c0da62b4da00c43500c52500c40d00c4ad00c54d00c4bd00c4fd00c41d00c45d00c46d00c4d500c44500c49500c56500c58500c4856284b2,
 0x487c4b0090ff547cd2487cd25c7cd23e680b3e6823527cd24a7cd24e7cd24c7cd25e7cd2567cd2587cd2607cd25a7cd23e684b007cd76284d162a8d16280d16290d162b8d16268096268216270d162a4d1627cd16294d1629cd16298d162bcd1,
 0x58a53b58a49b5eb14a58a4a360b14a58a44b00b14f5ca52252900b52902352907352909b52905b5ea52258a52260a5225aa52252904b00a5275490fa5c90fa487c0b487c235290fa487c734e90fa487c5b5e90fa5690fa5890fa6090fa5a90fa,
 0x625c91625ca1625c7962c0b962b4b9625c4900c4be5491135ca9235aa9236264815ab0bb5ab0a35ab07b60b5625ab08300b56700b96400b00d00b05d00bd6400b0a500b07d00c16400b56400b08558a51358a4b358a42358a4c358a47358a4eb,
 0x2e54093e5cab2e54192e54592e54692e54412e54912e54a32e5479625cab605cab2e54492e5481005c3500b8bc005c0d005cad005c1d005c5d005c6d005c45005c95005ca5005c7d00c0bc005c8562a8b962b8b9625ca9625c19625c69625c41,
 0x28446128443960508b00501500508d00b8a400506500503d00c0a400b4a4005085545ca3525ca35a5ca3005ca62a48315c54932a48092a48192a48592a48692a48416054932a484962a8a962b8a96254a3625479545cab2e5431485cab5c5cab,
 0x60b12360b14b60b0fb60b0d362c1623058ab3058a33058836270c1485c7b345c7b62407b485c83525c832e407b625c831a2019603443601c132434315c486b24340924341924344160486b243449181c1160303b223011223039604463284411,
 0x60bd4300c17c00bd674458a300b83500b80d00b82500b8ad00b87500b81d00b85d00b86d00b89500b8a500b87d00c17400b84d00b8855cb1235cb14b5cb0fb5cb0d362b96200b96700c0175c54823254836054825c80d34068c35a80d34e547b,
 0x60b96160b96362c17362c17260b96960b84960b84b60b88160b88360b94160b94300c10d00c15500c03500c12500c17500c00d00c0e500c14d00c0bd00c0fd00c12d00c05d00c0d500c13500c58400c16d60b81900c01f60201b60bd1b60bccb,
 0x60b8c360b8a960b8ab60b8e360b94960b94b60b87160b87360b8f960b8fb60b92960b92b60b8e960b8eb60b93960b93b60b91960b91b60b81b60b89960b89b60b85960b85b60b86960b86b60b8d160b8d360b8c960b8cb60b89160b89360b933,
 0x601809606009607009603809605c09609409604c09602c0960340960480960980962c00b60240960240a60400960101960b90b60b91160b91360b95160b95360b83160b83360b92160b92360b8b160b8b360b80960b80b60b82160b82360b8c1,
 0x7424009c2400b0245c101a00101f5c240a5c4c5a60b4815c485a30485b542c32302c322e2c32262c32242c324c2c32622c3254180a30180a1c180a1c180b2e180a26180a16180a1a180a1a180b24180a4c180a62180a20180a60840960a809,
 0x3c64a94678b14678a94678c9508cf1508cb1508cc1508ca9508ce9509d19508cc900a0f500a0b500a0c500a0ad00a0ed00a11d00a0cd5aa13b00b5465cb5415cb1135cb0b35cb0235cb0c35cb0735cb0eb5cb13b5cb09b5cb04b008824006024,
 0x4280c33258ab4c7ceb5440325cb523485c5b625c5b5c9c795cad495cb53b5a9c795cb54b5aa53b5aad4900b52500b54d00b4fd00b53d00b4d500b55d00c56c5cb4b15cb4995cb4c95cb4a15cb5595cb47900b96e5c38325c34325c58823c64b1,
 0x3868b338680b3868c338687b6270d24270d1426879427cb3427cc3427ceb427cd36284fa4c84f94c91134c90b34c90fb4c90eb62992256992156907956a51356a52356a4b356a4c356a4eb5890095890595494fb5c94fb5a94fb56a9133a58ab,
 0x62b96362b88162c17362c00b62c0e162c16b62c0ba5c68c362c0e162c0b93e58ab62b96a62c16a345c0b625c0b5cb4d35c384b5c4c735c7ceb5cb4fb58a40958680930405b587c094460ab4664ab5a64835c91136270b16270096270c162707b,
 0x5c9ceb5c9d1b5c9c795c88225c60225c74225c9c225c24235c344b5c486b5ca8815c90815c54825c48825c50825aa4815a9c7958a48162b4b162b4a162b47962b4815c7c0a4a7c0b4c7c0b427c0942680b62840962b08138680960700962b8a9,
 0x48749b5c90e95ca4e95c98e9568cb3568cc3568ceb5c8cc35c8cab5c8ceb5cad195c88c35c88ab5c88eb5c8d125c88a35ca5135288b35288c35288eb5288a35688b35688c356a5115688eb568d125699115cad114e90795c9d135c9d215c9cc3,
 0x30405b3e58ab4c7cb3427cb14268b33868b15674b35674c34874b34874c34874ab48749b5690eb3860b33e60b33e60ab6260596260814260b34270c1427cc16284c34274b34274c34c84e94c90e94c74b34c88b35274b35274c34874b34874c3,
 0x52588156a4b154a40b54a45b54a4835c60ab5c60a35c60a15ca4095ca4595ca4a100a94c00b94c00a4a500ad4c00b54c5ca4c35260b352605b5260a300a4c756a4c15690c35454a35490ab4860b24858ab48589b5690b34c90b15c6082526082,
 0x992400909f484c822c4c8162908162400b62405b5ca9235ca8f95ca8fb5ca93162b95362b9525490815ca88254400b54405b62a8835450835c54a25aa8a15cb4a35a5081484c7a5a4c795a4c815a589b5a58a35a58835258a15258a35aa4b3,
 0x5c7caa007cad5ca8fb00a8fe5498fb54985a62a85962985962a80a4c7c0a4c2c0a62980a4c900b4c905b62940b62940a4a900b5c90095c905900b924009524])) (.S [0xb96d00c17660bd7300c17c00bd6f00b96c00bd6c5eb55200b557]))

def N56 : ℕ := 29
def P56 : ℕ := 0x99986f6e6d6c6b6a696564635b5a594c4b4a37363533322d2c23221413
def G56 : Pg := (.S [0x68cd0068b5366801366811006cd6006c05006cd5006c15006c0f360c0b0a0c0936141b0e14190e1409361c2b121c19121c29121c0936243b14241914242914240914243936284b00281d00282d00280d00284d00284500283d006c54007056,
 0x201500284600284500705600707500705d00705500706f38406b264069384c832c4c692c4c8138589b3258693258813864b33258993464b1007067383c63243c6138487b2a487930549130547900609500607d0060ad0068c60068c50068bd,
 0x38385b2238592844712844592e50712e50592e5089005c75005c5d005c8d005ca50068be3668b93668bb3668023408033608033608020808010c10010c1011101801101821101811002005002025002035])

/-- A certificate for the pair of cells number `e.1`. -/
def Ok (e : ℕ × ℕ × ℕ × Pg) : Prop :=
  okI e.2.2.1 e.1 e.2.1 = true ∧ cert e.2.1 e.2.2.1 e.2.2.2 = true

def tab : List (ℕ × ℕ × ℕ × Pg) := [(0, N01, P01, G01), (1, N02, P02, G02), (2, N12, P12, G12), (3, N03, P03, G03), (4, N13, P13, G13), (5, N23, P23, G23), (6, N04, P04, G04), (7, N14, P14, G14), (8, N24, P24, G24), (9, N34, P34, G34), (10, N05, P05, G05), (11, N15, P15, G15), (12, N25, P25, G25), (13, N35, P35, G35), (14, N45, P45, G45), (15, N06, P06, G06), (16, N16, P16, G16), (17, N26, P26, G26), (18, N36, P36, G36), (19, N46, P46, G46), (20, N56, P56, G56)]

lemma all_cases : ∀ r < 21, ∃ e ∈ tab, e.1 = r := by
  intro r hr
  have h : ∀ r < 21, r ∈ tab.map (fun e => e.1) := by decide +kernel
  obtain ⟨e, he, h1⟩ := List.mem_map.mp (h r hr)
  exact ⟨e, he, h1⟩

set_option maxHeartbeats 0 in
lemma cAll : Ok (0, N01, P01, G01) ∧
    Ok (1, N02, P02, G02) ∧
    Ok (2, N12, P12, G12) ∧
    Ok (3, N03, P03, G03) ∧
    Ok (4, N13, P13, G13) ∧
    Ok (5, N23, P23, G23) ∧
    Ok (6, N04, P04, G04) ∧
    Ok (7, N14, P14, G14) ∧
    Ok (8, N24, P24, G24) ∧
    Ok (9, N34, P34, G34) ∧
    Ok (10, N05, P05, G05) ∧
    Ok (11, N15, P15, G15) ∧
    Ok (12, N25, P25, G25) ∧
    Ok (13, N35, P35, G35) ∧
    Ok (14, N45, P45, G45) ∧
    Ok (15, N06, P06, G06) ∧
    Ok (16, N16, P16, G16) ∧
    Ok (17, N26, P26, G26) ∧
    Ok (18, N36, P36, G36) ∧
    Ok (19, N46, P46, G46) ∧
    Ok (20, N56, P56, G56) := by
  unfold Ok
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> decide +kernel

theorem certs : ∀ e ∈ tab, Ok e := by
  intro e he
  obtain ⟨h01, h02, h12, h03, h13, h23, h04, h14, h24, h34, h05, h15, h25, h35, h45, h06, h16, h26, h36, h46, h56⟩ := cAll
  simp only [tab, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h01
  · exact h02
  · exact h12
  · exact h03
  · exact h13
  · exact h23
  · exact h04
  · exact h14
  · exact h24
  · exact h34
  · exact h05
  · exact h15
  · exact h25
  · exact h35
  · exact h45
  · exact h06
  · exact h16
  · exact h26
  · exact h36
  · exact h46
  · exact h56

theorem leaf {M : ℕ} (d : Fin M → Fin M → ℕ) (b : Fin M → ℕ → Bool)
    (bd : ∀ x y, x ≠ y → d x y < 2 * 17)
    (rev : ∀ x y, x ≠ y → d y x + 17 = d x y ∨ d x y + 17 = d y x)
    (tri : ∀ x y z, x ≠ y → y ≠ z → x ≠ z → T (d x y) (d y z) (d z x))
    (anti : ∀ x t, b x (t + 17) = !(b x t))
    (isl : ∀ x t, b x t ≠ b x (t + 1) → b x (t + 1) = b x (t + 2))
    (fit : ∀ x y, x ≠ y → b x (d x y) = true ∧ b x (d x y + 1) = true)
    (gr : ∀ x, ((Finset.range 17).filter (fun t => b x t ≠ b x (t + 1))).card = 3)
    (pres : ∀ (s : Bool) (i j k : ℕ), i < j → j < k → k < 8 → ∃ x, b x 0 = s ∧ ∀ m ≤ 8,
      b x (2 * m + 1) = (s ^^ (decide (i < m) ^^ (decide (j < m) ^^ decide (k < m)))))
    (x y : Fin M) (x0 : b x 0 = true) (x1 : b x 1 = false) (y0 : b y 0 = false)
    (y1 : b y 1 = true) (hop : ∀ i ≤ 7, b y (2 + 2 * i) = !(b x (2 + 2 * i))) : False := by
  obtain ⟨i, j, hij, hj, hc⟩ := cells x0 x1 (anti x) (isl x) (gr x)
  have sp : ∀ s : Bool, ∃ x, b x 0 = s ∧ b x 1 = !s ∧
      ∀ q ≤ 7, b x (2 + 2 * q) = (!s ^^ (decide (i < q) ^^ decide (j < q))) := by
    intro s
    cases s with
    | true => exact ⟨x, x0, x1, hc⟩
    | false =>
      refine ⟨y, y0, y1, ?_⟩
      intro q hq
      rw [hop q hq, hc q hq]
      cases (decide (i < q) ^^ decide (j < q)) <;> rfl
  have key : ∀ e : ℕ × ℕ × ℕ × Pg, Ok e → e.1 = i + j * (j - 1) / 2 → False := fun e h hr =>
    pair_case bd rev tri anti isl fit pres hij hj sp hr h.1 h.2
  have hc := certs
  have hr : i + j * (j - 1) / 2 < 21 := (idx_ch j hj i hij).1
  obtain ⟨e, he, h1⟩ := all_cases _ hr
  exact key e (hc e he) h1

end OMA.P_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R5_H3_R1_H2_R1_H1_R1_H1

theorem OMA.solution : OMA.R_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R5_H3_R1_H2_R1_H1_R1.H1 := by
  intro N d b bd rev tri anti isl fit gr pres x y x0 x1 y0 y1 hop
  exact OMA.P_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R5_H3_R1_H2_R1_H1_R1_H1.leaf d b bd rev tri anti isl fit gr pres x y x0 x1 y0 y1 hop
