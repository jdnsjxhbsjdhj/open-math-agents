import OMAReductions.R_oeis_a224480_R1_H2_R1

open Polynomial

namespace A224480Cert

def force {α : Type} (x : Nat) (k : Nat → α) : α :=
  match x with
  | 0 => k 0
  | n + 1 => k (n + 1)

theorem force_eq {α : Type} (x : Nat) (k : Nat → α) : force x k = k x := by
  cases x <;> rfl

def chain {P Q : Prop} (_ : PLift P) (hq : Q) : PLift Q := ⟨hq⟩

abbrev H : Nat := 549755813888
abbrev B : Nat := 18446744073709551616
abbrev Q25 : Nat := 33554432
abbrev mask64 : Nat := B - 1
def mask1536 : Nat := B ^ 24 - 1

def primes400 : List Nat := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879, 1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987, 1993, 1997, 1999, 2003, 2011, 2017, 2027, 2029, 2039, 2053, 2063, 2069, 2081, 2083, 2087, 2089, 2099, 2111, 2113, 2129, 2131, 2137, 2141, 2143, 2153, 2161, 2179, 2203, 2207, 2213, 2221, 2237, 2239, 2243, 2251, 2267, 2269, 2273, 2281, 2287, 2293, 2297, 2309, 2311, 2333, 2339, 2341, 2347, 2351, 2357, 2371, 2377, 2381, 2383, 2389, 2393, 2399, 2411, 2417, 2423, 2437, 2441, 2447, 2459, 2467, 2473, 2477, 2503, 2521, 2531, 2539, 2543, 2549, 2551, 2557, 2579, 2591, 2593, 2609, 2617, 2621, 2633, 2647, 2657, 2659, 2663, 2671, 2677, 2683, 2687, 2689, 2693, 2699, 2707, 2711, 2713, 2719, 2729, 2731, 2741]

def mkOnes (k : Nat) : Nat := ((1 <<< (64 * k)) - 1) / (B - 1)

def swarModLazy (q mu mask25 c : Nat) : Nat :=
  force (Nat.land ((c * mu) >>> 39) mask25) fun quo =>
  c - q * quo

def swarModExact (q mu mask25 ones hqOnes c : Nat) : Nat :=
  force (Nat.land ((c * mu) >>> 39) mask25) fun quo =>
  force (c - q * quo) fun r1 =>
  r1 - q * Nat.land ((r1 + hqOnes) >>> 39) ones

def buildFInner (q : Nat) : Nat → Nat → List Nat → Nat → (Nat × List Nat × Nat)
  | 0, rem, ps, acc => (rem, ps, acc)
  | k + 1, rem, ps, acc =>
    match rem, ps with
    | 0, _ => (0, ps, acc)
    | rem' + 1, p :: ps' =>
      force ((acc <<< 64) + p % q) fun acc' =>
      buildFInner q k rem' ps' acc'
    | _, [] => (rem, [], acc)

def buildFOuter (q : Nat) : Nat → Nat → List Nat → Nat → Nat
  | 0, _, _, acc => acc
  | k + 1, rem, ps, acc =>
    if rem == 0 then acc
    else
      match buildFInner q 20 rem ps acc with
      | (rem', ps', acc') =>
        force acc' fun acc'' =>
        buildFOuter q k rem' ps' acc''

def buildF (n q : Nat) : Nat := buildFOuter q 25 n primes400 1

def log2CeilGo : Nat → Nat → Nat → Nat → Nat
  | 0, _, k, _ => k
  | fuel + 1, n, k, pw =>
    if pw >= n then k else log2CeilGo fuel n (k + 1) (pw * 2)

def log2Ceil (n : Nat) : Nat := log2CeilGo 12 n 0 1

def revPolyTree : Nat → Nat → Nat → Nat
  | 0, _, x => x
  | fuel + 1, len, x =>
    if len <= 1 then x
    else
      let l1 := len / 2
      let l2 := len - l1
      force ((1 <<< (64 * l1)) - 1) fun m1 =>
      force (revPolyTree fuel l1 (Nat.land x m1)) fun lo =>
      force (revPolyTree fuel l2 (x >>> (64 * l1))) fun hi =>
      hi + (lo <<< (64 * l2))

def newtonGo (q mu : Nat) (fRev : Nat) : Nat → Nat → Nat → Nat
  | 0, _, h => h
  | fuel + 1, m, h =>
    let m2 := 2 * m
    force ((1 <<< (64 * m2)) - 1) fun maskM2 =>
    force (mkOnes m2) fun ones =>
    force ((Q25 - 1) * ones) fun mask25 =>
    force ((H - q) * ones) fun hqOnes =>
    force (Nat.land (Nat.land fRev maskM2 * h) maskM2) fun fhRaw =>
    force (swarModExact q mu mask25 ones hqOnes fhRaw) fun fh =>
    force (Nat.land (h * (2 + q * ones - fh)) maskM2) fun diff =>
    force (swarModExact q mu mask25 ones hqOnes diff) fun h' =>
    newtonGo q mu fRev fuel m2 h'

def buildG (n q mu F : Nat) : Nat :=
  let k := log2Ceil (n + 1)
  force (revPolyTree 10 (n + 1) F) fun fRev =>
  force (newtonGo q mu fRev k 1 1) fun h =>
  revPolyTree 10 (n + 1) (Nat.land h ((1 <<< (64 * (n + 1))) - 1))

def unpackPoly (bits : Nat) : Nat → Nat → Nat → Nat
  | 0, _, x => x
  | fuel + 1, len, x =>
    if len <= 1 then x
    else
      let l1 := len / 2
      let l2 := len - l1
      force ((1 <<< (bits * l1)) - 1) fun m1 =>
      force (unpackPoly bits fuel l1 (Nat.land x m1)) fun lo =>
      force (unpackPoly bits fuel l2 (x >>> (bits * l1))) fun hi =>
      lo + (hi <<< (64 * l1))

structure Ctx where
  n : Nat
  q : Nat
  mu : Nat
  shN : Nat
  maskN : Nat
  onesN : Nat
  mask25N : Nat
  hqOnesN : Nat
  ones2N1 : Nat
  mask25_2N1 : Nat
  hqOnes2N1 : Nat
  pad2N1 : Nat
  F : Nat
  G : Nat
  nBlocks : Nat

def mkCtx (n q : Nat) : Ctx :=
  let shN := 64 * n
  let maskN := (1 <<< shN) - 1
  let onesN := mkOnes n
  let mask25N := (Q25 - 1) * onesN
  let hqOnesN := (H - q) * onesN
  let ones2N1 := mkOnes (2 * n + 1)
  let mask25_2N1 := (Q25 - 1) * ones2N1
  let hqOnes2N1 := (H - q) * ones2N1
  let pad2N1 := (2 * n * q * q) * ones2N1
  let mu := H / q
  let F := buildF n q
  let onesN1 := mkOnes (n + 1)
  let mask25N1 := (Q25 - 1) * onesN1
  let hqOnesN1 := (H - q) * onesN1
  let G := swarModExact q mu mask25N1 onesN1 hqOnesN1 (Nat.land (buildG n q mu F) (16383 * onesN1))
  let nBlocks := (n + 23) / 24
  { n, q, mu, shN, maskN, onesN, mask25N, hqOnesN, ones2N1, mask25_2N1, hqOnes2N1, pad2N1, F, G, nBlocks }

def mulMod (ctx : Ctx) (a b : Nat) : Option Nat :=
  force (a * b) fun h =>
  force (swarModLazy ctx.q ctx.mu ctx.mask25N (h >>> ctx.shN)) fun hHi =>
  force (Nat.land ((hHi * ctx.G) >>> ctx.shN) ctx.maskN) fun qRaw =>
  force (swarModLazy ctx.q ctx.mu ctx.mask25N qRaw) fun quo =>
  force (h + ctx.pad2N1 - quo * ctx.F) fun diff =>
  force (swarModExact ctx.q ctx.mu ctx.mask25_2N1 ctx.ones2N1 ctx.hqOnes2N1 diff) fun r =>
  if r >>> ctx.shN == 0 then some r else none

def powModGo (ctx : Ctx) : Nat → Nat → Nat → Nat → Option Nat
  | 0, _, _, acc => some acc
  | fuel + 1, b, e, acc =>
    if e == 0 then some acc
    else
      let nextAcc := if e % 2 == 1 then mulMod ctx acc b else some acc
      match nextAcc with
      | none => none
      | some acc' =>
        let e' := e / 2
        if e' == 0 then some acc'
        else
          match mulMod ctx b b with
          | none => none
          | some b' => powModGo ctx fuel b' e' acc'

def powMod (ctx : Ctx) (base exp : Nat) : Option Nat :=
  powModGo ctx 18 base exp 1

def mkBabyGo (ctx : Ctx) (h : Nat) : Nat → Nat → List Nat → Option (List Nat × Nat)
  | 0, cur, rev => some (rev.reverse, cur)
  | k + 1, cur, rev =>
    match mulMod ctx cur h with
    | none => none
    | some nxt => mkBabyGo ctx h k nxt (cur :: rev)

structure FrobOp where
  poly : Nat
  baby : List Nat
  hm : Nat

def mkFrobOp (ctx : Ctx) (h : Nat) : Option FrobOp :=
  match mkBabyGo ctx h 23 h [] with
  | none => none
  | some (rest, hm) => some { poly := h, baby := 1 :: rest, hm }

def linCombList : List Nat → Nat → Nat → Nat
  | [], _, acc => acc
  | h :: rest, blk, acc =>
    if blk == 0 then acc
    else
      let c := Nat.land blk mask64
      linCombList rest (blk >>> 64) (acc + c * h)

def evalBlocksGo (ctx : Ctx) (baby : List Nat) (hm g : Nat) : Nat → Nat → Option Nat
  | 0, acc => some acc
  | idx + 1, acc =>
    let blk := Nat.land (g >>> (1536 * idx)) mask1536
    force (linCombList baby blk 0) fun lo =>
    if acc == 0 then
      if lo == 0 then evalBlocksGo ctx baby hm g idx 0
      else
        force (swarModExact ctx.q ctx.mu ctx.mask25N ctx.onesN ctx.hqOnesN lo) fun acc' =>
        evalBlocksGo ctx baby hm g idx acc'
    else
      match mulMod ctx acc hm with
      | none => none
      | some prod =>
        force (swarModExact ctx.q ctx.mu ctx.mask25N ctx.onesN ctx.hqOnesN (lo + prod)) fun acc' =>
        evalBlocksGo ctx baby hm g idx acc'

def evalFrob (ctx : Ctx) (op : FrobOp) (g : Nat) : Option Nat :=
  evalBlocksGo ctx op.baby op.hm g ctx.nBlocks 0

def frobTableGo (ctx : Ctx) : Nat → Nat → Option (List FrobOp)
  | 0, _ => some []
  | k + 1, cur =>
    match mkFrobOp ctx cur with
    | none => none
    | some op =>
      if k == 0 then some [op]
      else
        match evalFrob ctx op cur with
        | none => none
        | some nxt =>
          match frobTableGo ctx k nxt with
          | none => none
          | some rest => some (op :: rest)

def applyFrob (ctx : Ctx) : List FrobOp → Nat → Nat → Option Nat
  | [], _, acc => some acc
  | op :: rest, e, acc =>
    if e == 0 then some acc
    else
      let nextAcc := if e % 2 == 1 then (if acc == B then some op.poly else evalFrob ctx op acc) else some acc
      match nextAcc with
      | none => none
      | some acc' => applyFrob ctx rest (e / 2) acc'

def prodDiffs (ctx : Ctx) (ftab : List FrobOp) : List Nat → Nat → Option Nat
  | [], acc => some acc
  | r :: rest, acc =>
    match applyFrob ctx ftab (ctx.n / r) B with
    | none => none
    | some hr =>
      force (swarModExact ctx.q ctx.mu ctx.mask25N ctx.onesN ctx.hqOnesN (hr + (ctx.q - 1) * B)) fun diff =>
      let nextAcc := if acc == 1 then some diff else mulMod ctx acc diff
      match nextAcc with
      | none => none
      | some acc' => prodDiffs ctx ftab rest acc'

def checkIrred (n q bw uPack : Nat) (pfs : List Nat) : Bool :=
  let ctx := mkCtx n q
  match powMod ctx B q with
  | none => false
  | some xq =>
    match frobTableGo ctx (log2Ceil (n + 1)) xq with
    | none => false
    | some ftab =>
      match applyFrob ctx ftab n B with
      | none => false
      | some xqn =>
        if xqn != B then false
        else
          match prodDiffs ctx ftab pfs 1 with
          | none => false
          | some bigG =>
            force (swarModExact ctx.q ctx.mu ctx.mask25N ctx.onesN ctx.hqOnesN
              (Nat.land (unpackPoly bw 10 n uPack) (16383 * ctx.onesN))) fun u =>
            match mulMod ctx bigG u with
            | some 1 => true
            | _ => false

def isPrimeGo (q : Nat) : Nat → Nat → Bool
  | 0, d => d * d > q
  | fuel + 1, d =>
    if d * d > q then true
    else if q % d == 0 then false
    else isPrimeGo q fuel (d + 1)

def isPrimeBool (q : Nat) : Bool :=
  q ≥ 2 && isPrimeGo q 150 2

def stripFactor : Nat → Nat → Nat → Nat
  | 0, _, m => m
  | fuel + 1, r, m => if m % r == 0 then stripFactor fuel r (m / r) else m

def stripAll : List Nat → Nat → Nat
  | [], m => m
  | r :: rs, m => stripAll rs (stripFactor 10 r m)

def checkMeta (n q : Nat) (pfs : List Nat) : Bool :=
  (100 < n) && (n ≤ 400) && isPrimeBool q && (q < 16384) && (q ≤ (n + 4) * (n + 5) + 1) &&
  pfs.all (fun r => isPrimeBool r && n % r == 0) && (stripAll pfs n == 1)

def noPrimeGapGo : Nat → Nat → Nat → Bool
  | 0, cur, hi => cur >= hi
  | fuel + 1, cur, hi =>
    if cur >= hi then true
    else if isPrimeBool cur then false
    else noPrimeGapGo fuel (cur + 1) hi

def checkPrimesInner : Nat → Nat → List Nat → (Bool × Nat × List Nat)
  | 0, cur, ps => (true, cur, ps)
  | _ + 1, cur, [] => (false, cur, [])
  | k + 1, cur, p :: ps =>
    if p < cur || p >= 3000 || !isPrimeBool p || !noPrimeGapGo 40 cur p then (false, cur, ps)
    else checkPrimesInner k (p + 1) ps

def checkPrimesOuter : Nat → Nat → List Nat → Bool
  | 0, _, ps => ps.isEmpty
  | k + 1, cur, ps =>
    match checkPrimesInner 20 cur ps with
    | (false, _, _) => false
    | (true, cur', ps') => checkPrimesOuter k cur' ps'

private noncomputable def primes400_check : PLift (checkPrimesOuter 20 0 primes400 = true) := ⟨by decide +kernel⟩
private noncomputable def cert_101 : PLift (checkIrred 101 23 5 0xaa5d3b41c73b8e61390338e830d9f61306f5c23419ce6a8545a483348549615f24a64ea8287620832ca4929a0a0c0c563dcba85756a12d1ad231da6295190 [101] = true) := chain primes400_check (by decide +kernel)
private noncomputable def cert_102 : PLift (checkIrred 102 683 10 0x6ed9b28a046049d4a1c4804408d98c1a5ba9796e69d807e66b160c360a206e46d8c18e139131b60e4da4ba4d378414b9d8560907786c977f4ff6d5ba4e583230eb5361507c5e8b5a76ecc4932a5509330a196065f03292b8043c5221a14c6c0116a5f4363b4355b1d74b44b6ccf05899ea346f0ce5d53e483565b7ad7e6066e [2, 3, 17] = true) := chain cert_101 (by decide +kernel)
private noncomputable def cert_103 : PLift (checkIrred 103 107 7 0x73320080f3bcce0c41e1cf061ac880329cf6691684ece927ecdb146f3d3c0d17acb2093e99670cdb1d953e72b567d601bf246a05ca1b87c54efe080ed0b4aa915be8856a485c25ccc8ed58c5d2f158f3b55ad915788668044a3c [103] = true) := chain cert_102 (by decide +kernel)
private noncomputable def cert_104 : PLift (checkIrred 104 197 8 0xc6baa5cb4c242b73fad563ab75cbda7582981a293503fbe8658950f2a38981e7a6758589c6243b4a4bfa28399aa8daf05a45265012139193e6854973a53b7458330a19961b6997f54819b80519792635e806a9e338c1496898628786e2b803b585f3f1a64ac7661 [2, 13] = true) := chain cert_103 (by decide +kernel)
private noncomputable def cert_105 : PLift (checkIrred 105 139 8 0x82740d626f571925504431555c523482085d0632003b71613f810e4c0b150e42702a816c7e6f6054056324160d3b65355788354054266466226b7827193a206f3a52625d231d3b8712612e001a028a22633109233e5e6f5f5b7a4869461230331c5c5e05345e632822 [3, 5, 7] = true) := chain cert_104 (by decide +kernel)
private noncomputable def cert_106 : PLift (checkIrred 106 271 9 0x526c7302606aa1fa05facb661b1b237760d8f4fe09a5c7c667da113e1e62208ba5a6a31134e5568ec00652215d26a42d3ad861550b21c0ae3e0045e1478c3974cb359c606c94c00d225845a35a41e46b84b300441fc089c230015a6b478640e425d128c2661aa3082ef5bb08d0be2405924e9763c4028f [2, 53] = true) := chain cert_105 (by decide +kernel)
private noncomputable def cert_107 : PLift (checkIrred 107 1747 11 0x8aae6bfb990a4031936662f3f50c0956f3e32b3771e61b67dc989a027dac8ddd60059880b15b23ff3b6c2d0694cb91ed53cec2ec68ca3ab2e129aebe097cdf67abb4ed1099c718430d03456ba2f206603a2da03d155b553acd1f32da6e82147ed2ea0e4062f92e3bd801bfe7e06b5bb628d789323f0d0b371b945dce89c70bd18424053579a27e6bbbc26f465fc8fa6d465c6c [107] = true) := chain cert_106 (by decide +kernel)
private noncomputable def cert_108 : PLift (checkIrred 108 79 7 0x3e1c1ae508411558bc09386fa1918c45d35645ce9920b43af11211c65316510160d73f609e2475cf8d363a78289650651b9a84f04662612f60f223514cdb8d4eb1f294eec94963196874225abb28085c37efc40242100a30a39b43826044e [2, 3] = true) := chain cert_107 (by decide +kernel)
private noncomputable def cert_109 : PLift (checkIrred 109 97 7 0xdbc8ac89ac52e9304298308f4590aaf524838b512177d4e1082714a4188287ad9c2c69a4651694986263590555d1b494940804d6aa1f112398154f163d662454c5888d2c825456f66aafaa2ebb19a44bc37e0ecb451727a3595d7a5ba1e007 [109] = true) := chain cert_108 (by decide +kernel)
private noncomputable def cert_110 : PLift (checkIrred 110 331 9 0x1a4196406c02130b23509066b2e540ee1c93054181d021850f832cd98e162442328e113ac0908878fc5c324182d573f78285500c5e3053aa7771a9e52c8a87052ea7fae1fc8c01a2e94196f41e12af26a4c6416198c51529330c642f78d9b144c568981d60575284ee787d985564f1b9f1620a764e8b886611642019 [2, 5, 11] = true) := chain cert_109 (by decide +kernel)
private noncomputable def cert_111 : PLift (checkIrred 111 1901 11 0x871793c84713d9bc7d9658701daa01d64943b65639e805e038835a5bd39e67921695a3a94516c8f5a0cb6b1050138f309843733287b9efa16f5578ac6f625b19b8866eaf4c3408d9155d5b4fa6f767dab6a4b41bd27ac24322c5b3f77e6c7a1435ce8c2f79be51989db9456e792d6fa4896a14e8e4d9ffaef4ac1d3854c4689fdaa9444a81f73d8d2f63c984ef9f06e5ee68969cf8149051 [3, 37] = true) := chain cert_110 (by decide +kernel)
private noncomputable def cert_112 : PLift (checkIrred 112 677 10 0x27c76048767d90610252049e6019333f4f498906300e584e8b0c8425f6395fa282c438469d3a00a54ad610b5137018c2d5537986b176320c6950dc3a8ce75424a26b93d8561b98dbb6410a80881a597e8ce9d3a508435fc2898c134ef6c29d0edc587cab331317b1893908f5e1ca0989269ca84906571c7c102332d25c6d69404c6d59a04434a20e8195ccae [2, 7] = true) := chain cert_111 (by decide +kernel)
private noncomputable def cert_113 : PLift (checkIrred 113 23 5 0x1048a071a9ae6d54c4a280908617b49182d6270480910e553087034d38212b4b8556d64f20e2e840b10b6954a04bad5ac7a52059988752033c1622a5d68045084dcb91e1185152 [113] = true) := chain cert_112 (by decide +kernel)
private noncomputable def cert_114 : PLift (checkIrred 114 149 8 0x7d77794e28127b2e2f6e3367146f39165729532c8f0a838d0b8c0008108e534414452d20774f042b4925351677527559931484903a7a89243b053c7c2908752c8693200a07840a685e5e8b48527f2d65343508575a3a4e927210941f212f6e228a506a4f760847120c90107b5e246a35355d [2, 3, 19] = true) := chain cert_113 (by decide +kernel)
private noncomputable def cert_115 : PLift (checkIrred 115 7 3 0x15105918a4d53249aa4960665918846b164c68dc63d2c434405ceecf039b00c424ca528870d26dcd9449aa5 [5, 23] = true) := chain cert_114 (by decide +kernel)
private noncomputable def cert_116 : PLift (checkIrred 116 97 7 0x4f754baae2a22069769c1af5055938cd18ab289eae167971f6c5d300a270e004c5a3c030447af1d1e6cf8b554995e2a33a2b720a0745114555281168308e0b597e3d4b06124cacf24869d3df344c68a0b99009ce6d791605d2acb65ead1bf2638a357b584c3 [2, 29] = true) := chain cert_115 (by decide +kernel)
private noncomputable def cert_117 : PLift (checkIrred 117 6691 13 0x19ac71e4adf6c1ea47e103e61946e7df9a9d596d4a72ee820c1c248427e21a3902eb33465c01604f09b81dca9840b3b6aabc8304def6c96424bdcfa88b6d4eedd8abda00bbfe0b88866eb4374e263c6c4a483486400b0d9b071350564be6c53ab6b62cb9a51d00b44ad6905e9a3da2844a0cf9e48b04757d93b29946755299d973d6694649393dd8c05f71282d08b1a052ee0c91095566ccadfd2e8e9b358191f8eb0908193ad36f70d2ba87c63ef424b8ac00b209b77d602a3dd1767782 [3, 13] = true) := chain cert_116 (by decide +kernel)
private noncomputable def cert_118 : PLift (checkIrred 118 67 7 0xea53ad9ea430bdf8280f4ca81cdda9122541c27660a3758b0e400e693a23209c8882fcc381cbcfbf80ede8b7cf8ba146416c20050e066014a424ed4c80549d82924b5ea75a200142c995186245a9480b851e30a113f1cc13c05a9559d4ad46866ea61212c7603d [2, 59] = true) := chain cert_117 (by decide +kernel)
private noncomputable def cert_119 : PLift (checkIrred 119 29 5 0x6e023628d3b999502a7d9177403040ddcd8debb96d2a80319d489c5e99c22b6cc2a09a9a48c72eb4cc540948ab275788275b32774c897666d9d344554a930d04320ce66c02b43e89c4b38 [7, 17] = true) := chain cert_118 (by decide +kernel)
private noncomputable def cert_120 : PLift (checkIrred 120 619 10 0x6b6292c023404ca8602b0f95d07dd7005f3345af7ac6445cad0fce3180e41b8869886a1d0350661f290125ea2e49096429f5218dd1c5e959cb581c86660400c9053c2347ecbe1e09e65536140bd300f04564e0f13263da913db53a0645f5a428c366aa579898f3d8401dc3f70a66475de61648239d91e59646407889dc1106a4980b35048280f28c50e2a95a938fb7445743c2d7a878 [2, 3, 5] = true) := chain cert_119 (by decide +kernel)
private noncomputable def cert_121 : PLift (checkIrred 121 197 8 0x58bb4a1d04991e3a652a844450ad34926c4331152a5b4d338308a0872a8f7a2a677c921d6e18551f69b260699e9e8b0632807461587650029fb9746fb447b10c543c1a6fbd4e355c658261551156968dbc034c6e375539b6838030b3ac125d0b961f6f709a45a5711f527b0eb98d266b536e0e4f8d9b099187 [11] = true) := chain cert_120 (by decide +kernel)
private noncomputable def cert_122 : PLift (checkIrred 122 151 8 0x3251531b661d87275e8f942c961d03021f1c6d090658095a3b3482620a806f4989738456195c0f02606f61400f49161845210f240b506b0f0d904133633a825318741d87812575537d8a3c398285738d931b4e5b140b45844c2716037b268f8e39245284866a1a0602823f9081187c1b422107531d0106587d18 [2, 61] = true) := chain cert_121 (by decide +kernel)
private noncomputable def cert_123 : PLift (checkIrred 123 5641 13 0x236a7a62602c707c5f835f14f6c69c05148e3e91521de0f974784b181da7843aab7e4530027160479d4ce977972a99d1149144059345ae15a9345bccc7440488480481aeceb85bdd50489e4051dba0a451ceb35a93e511351882999f89a849bf1f41bf6a8882535718c5c8663a0339ff02826d27be9eb1122620070c4b40420a0662a36aba4dcfa97a9c1f10e5a9870ffc21ca949eca864ed1526a7e28a48563876b590448f03867bc85e491f1595cf9bac174fb9706422c1511d6397a25270534567155225eed77 [3, 41] = true) := chain cert_122 (by decide +kernel)
private noncomputable def cert_124 : PLift (checkIrred 124 1657 11 0x1070c70dd493871d2024f99b04496f58c6ce341f44a2674d40cdd2f66725acf8730a8e05b90012ad0741e52929b0a24c65450d89e9e17a5ea0620e85a7502dc71ca32cb75ad9a752ccc9ea7c94784bed184db6dcb96d4d363fe0d2362bb516516fd3fb58d664bbdee5a2e5216a8856430841bec84051ea194236388c3fc977ecf6925b2f5ae0b48851382cc64c9c74766fb5b1bef88e9661451ba941cc6ccf84f41f0de865abd1a513d3c [2, 31] = true) := chain cert_123 (by decide +kernel)
private noncomputable def cert_125 : PLift (checkIrred 125 2789 12 0x32508e8c758a8a36bf4534879170b867967682b80895a29d9806e60140e48f71d4605a5e76c7238097e073e5bc0bf5b42d792e6bca202c82eb9454f12ae4c098d35aa7c5bf2557b657018c7907a543c7d09948a53820806de8489d738c2712b0a083167460fc98b62e2694578d39ea0704c43436bd0d511e86b9321a601b8751a415fa3c5b89c92de0dc48e4dd943ab65a23135d138a3593003a47a639b7097946c561257d23225e92c4635287e921a6d02e268223b52e90990494b [5] = true) := chain cert_124 (by decide +kernel)
private noncomputable def cert_126 : PLift (checkIrred 126 211 8 0xa35cab4c74c8acaf532e9a34056d7023c47f311eaa6764106691bb0d0c5e10cd6d98c991ad475277096b8f83800b9051b65fa94701ae0d189b71081273cd4b164ea52da34f6c1555844d0140b48d738b9a50053bbb752a2a74112104b3c91a71ac4905878e5d3334354b5c6c5c8daf9a45446b66c67506a95f2603bb7c8e [2, 3, 7] = true) := chain cert_125 (by decide +kernel)
private noncomputable def cert_127 : PLift (checkIrred 127 2 1 0x35555555555555555555555555555555 [127] = true) := chain cert_126 (by decide +kernel)
private noncomputable def cert_128 : PLift (checkIrred 128 19 5 0x415527b8d10c04f6a5680a922644af33e401304431ca1698717908243c510251028208406093110c7bcac3bc2383049604058322c5bc09696281394664511345d15c0d15a586694a5608e66110430822 [2] = true) := chain cert_127 (by decide +kernel)
private noncomputable def cert_129 : PLift (checkIrred 129 2843 12 0x3d168da97ae586337743c66f3494fc2763a489c57d9c15e88d5ae98806070e69f294ba0c94d75d0af9c14e810f82f15266205d45c4c54794207ce94555aa2946a47c7dca278918ea05f35db182cc5d87105c3520607a0c3265b49edb111f3043626a4d06709252d1b260907b9a543a83213e15930939e9503029cd22a19084c7772ca9f72eca4663f4690033474471d40a54af9199bb1567252a019d37657c0803e03e1a3d9d11a5b056840d68df51f68d4f63e80fd54381c41d7ff1128454de29d [3, 43] = true) := chain cert_128 (by decide +kernel)
private noncomputable def cert_130 : PLift (checkIrred 130 967 10 0x24570c7ec807bad6ae41d196943b27c1ee24e4588eb6757dbdeeb830f327c3c353764213f75c49ef734df36389d3f652716dddd2b4e824e34f461a55cebc4be71bbd169e0f7e913820eb59e263a7089840de8bff7c7ff9935a7b057b5d1859bc79d7e30ead72c58e1c9e38e5d9249e3a46d09007bb9593b857b3e7e27c3e422b61d9a771c3cab9568d0db0984546627e733d6fb81f485522e5f80e02314242473e269 [2, 5, 13] = true) := chain cert_129 (by decide +kernel)
private noncomputable def cert_131 : PLift (checkIrred 131 1103 11 0x77d213822e4249c3c4e32c2e4fab6f5b270c2a1a93c025802bd0180b497e25f0964ec42aa65963004424404c5752a88505a42090a066a00544f04f1410981fb1726676889c1224b10c7107413083601c142080305b4163a4770d426e6865c0e017c11ef6dba9972c8ac21016a20e0d8771817a693c3b38b830a214ab51466c9cc4bbd644a74478eb39cbd0bc15459d05d35bab84a294e79b24923b5231cd77d010659e91a0c7d15a8f05433c88414166268c9418 [131] = true) := chain cert_130 (by decide +kernel)
private noncomputable def cert_132 : PLift (checkIrred 132 5861 13 0x1da052c63c9a5485807cfdc2fba028588c7e4577fd1386d9c8f502496159483646fd2a191ce41c63037ddfbeb9aaead802ba8e2238eb7b6a64174159337a74ce14b16a0c095a649647589138b4619d60b0d998a3f87aa65cd7ab5d6c24e90616ac0577801159686c78bab1e94c76fac49e65820d747efcf9dc3168f5074ec8cc2eea3c700f1a202841ef2002a18e9638bd18ec9068e6241699ff2587b66c1dd39922c85c8650abeba9aafc1a599c2024924d2d5a2a2f60d0af631e5e2844adee7c278e507466c63cd67ab2b66ebf92dd8ff2c9906b625 [2, 3, 11] = true) := chain cert_131 (by decide +kernel)
private noncomputable def cert_133 : PLift (checkIrred 133 691 10 0x23149e73785367a458c5f5810b3555940059f129eb8ea174aa48506595a91a02a1271540a705d92cde9a53ca21005d872a567a4f6116e6a970de2344b63308087e868f8c03d22fa04110da03701aa8a24597cb30fa7c36aa90c0984000057a52551619f68b1b940085c60369d30d0d45de41bde3a91dc4715eaaa8c579ca030230643177214606107c27384e2b45c077b59f24e25209406a168678f3139f8385b72119e56e53 [7, 19] = true) := chain cert_132 (by decide +kernel)
private noncomputable def cert_134 : PLift (checkIrred 134 211 8 0x6c5d3344637d990b9351c159450caf929a1a408862c87b5241c73b39bb306c8a98b6b1bb9b48a445cf851e513f163b6115b9957eabc01949981f194870a1668519281f87d225bcca614fc79e90264eb345c29f9f5bb6b69c6b2f90a23b5ea93ba6c1592b1212717d5a1e2bbd6e87235e3d031e91b9c51570ae1445ca71678cb536c19b243747 [2, 67] = true) := chain cert_133 (by decide +kernel)
private noncomputable def cert_135 : PLift (checkIrred 135 1381 11 0xca48048f064300540ae1b6f482eca50f84952c15e6f68954ed389ae03a0a9cf4229e00626c43f276792059b23a97b1de6cefbcce91112cf620335508ad19b54670613fd560f087d2ae8f45e492bf50248568c5b2020ee33270e2a81c16842460af19e81b232a9d08b12594c6432cf986624821c1b27f02285260551b1a8d4f783f1649891e083c823f256c871496381f16c00a70c871bebe87cc0edb73cd08f4705a30008c285df18186e91d6b8598beb355fa6b1fcb128c042 [3, 5] = true) := chain cert_134 (by decide +kernel)
private noncomputable def cert_136 : PLift (checkIrred 136 151 8 0x52653e6c3a124f2d5f730c92080a202f01281794181b728e796b2e37541a5f372b6a653978591a247114089471495187162431444b275b932e6e2b823c33421c617243075d7616547a5a14806861424f2743948e0287607a3e72850271327e5f96073f4c44748d4553625d2d81136621325a3c3632137e588f49452c4c5a5e4c70317c2c335a9646 [2, 17] = true) := chain cert_135 (by decide +kernel)
private noncomputable def cert_137 : PLift (checkIrred 137 7 3 0x34ab2a0426a381349d120d6e05021914642d6f12e8d987924f628559a308d8429289135d20316aa517ad733b9281d0f68c14ed [137] = true) := chain cert_136 (by decide +kernel)
private noncomputable def cert_138 : PLift (checkIrred 138 853 10 0xb0ea7011697bd2041e5155cb88a445931d247abd8bafa050cf2521d836088f169372f5be86b30ac13a93e950676d65b5fefe6fc55ac6dbc3716795dbc10a33c4e506570c8e65cc53e5ff26bf2d6bb9635cdacad3546d836ce0661c52226a67c71ef94aed7433992133341a087c62bb81c208684de92634b3122d414e65ad92a819f101c9f5a0851859ec70773556938e8201ca0c615f41451202fb5e5ce55608625e85aa4286024d044354236 [2, 3, 23] = true) := chain cert_137 (by decide +kernel)
private noncomputable def cert_139 : PLift (checkIrred 139 647 10 0x120b19b1300133e5470d9c87ce67ad93892809bc1343d252213419d1f3d5f36b12708d70436171d83a9c1957f28233e850e014a0d89144d1419bc2714a0b805274235f9fd95a853e23f4393c6202c891cc6b5ed1e19d6dcf30ddcc8f4227a0eb7380397c401ca7c2362f898599da2878dfd96e4b4f471681a467c287450c40a266e556789076085747c761b9c3200af48a1933043434a15dc5d84c86158237d62b251ee0e158549f558e46554cf [139] = true) := chain cert_138 (by decide +kernel)
private noncomputable def cert_140 : PLift (checkIrred 140 223 8 0x8e050823bec039505174cf40b08fa86f0b28dbca31d16d1f3f3d42c9324f2321044e9ec35b0a53141555032e1097c74887100136b9a2d309a8927159915f3312364c615e0921a0951a3b106ca49902a961737aaa5c02947ca94dd35d76c48fb0c1cc4dc2c7b76c3338383b3b1351c71b98cb654e3b331cbe70402a8b6c70ced75f6307b7be863f21a7b066ca [2, 5, 7] = true) := chain cert_139 (by decide +kernel)
private noncomputable def cert_141 : PLift (checkIrred 141 113 7 0x3968b171f3d483493c704d0377a95096a6ec5d62449f436440b366f735e1a23b40a798bd2efca82de760c1ad8a13f08e8115c17b1a9b60712c2eac85bc2928a167662574ed12b71e16527243f5ba6a68967902db5e65932af6334cef218ae199c2b48e83b519b452cfec702cd3b221e8d166612e5214df70b55036f [3, 47] = true) := chain cert_140 (by decide +kernel)
private noncomputable def cert_142 : PLift (checkIrred 142 2339 12 0x64d0a18b55b577373e3731c206428514529a90750f3b14022077547b82f085d63c4e214d40101623e0f33d30364e33f17bc0214298183dd5717017686ad91a55b72061a16813456356605b3d05c958a23a19234967406826a5098186529042545015e80dd3e879a56e0045b134e4f18c037005a3ca4d579744d8d06c67d38b65eb6cc8f77814c90cb4e339319e16955569025f4f43ce1f806039791809387800b1fe5261f772c06b74083432666741b5813c01a32901b41aa7c559d0b78477421857c120b0ca71122d01b3d360c03d40373177321a [2, 71] = true) := chain cert_141 (by decide +kernel)
private noncomputable def cert_143 : PLift (checkIrred 143 409 9 0x1050754b11b116d8af9ae575f3665b1379ad3681ef24159708b808e1ddc4546d068f10711f2c9212a36c94afc31246694831e010022ad62c9944560dc4417e5c07700b9e28def48dcb0308a30657005e6c32070cda4e08d18c36a96de07aed1662efb754036cb5eb945542bc4543b2d611bdb8f64565a9a2c0b442eaa6a1abc8d45ab0353783779f042106143a660f4d002938eb8b55f01d8019e9351a60412e5e [11, 13] = true) := chain cert_142 (by decide +kernel)
private noncomputable def cert_144 : PLift (checkIrred 144 1109 11 0x79e0b08639865e54c0829f026d79fea8878d0e858abd5fc1503d1157680449a8ee06e421693698a6ac470c3765c2b5ed8ca6c05f18b12f6fb1147dbec2188600e9647daec1e5ac82ff134e006633a758f428c0d69f579aa61def813a2450a26f46d41707ec4d8d37173c6a43e2584e25f49409d6431314d00d3040599e1110740c5d59530c44f0d84485747a1183b018e9e98fb234d8b7920083486a348aad08a28a5b095385cf3d420415624b91d16080ad69c0814418001210d26e4890ae95e0ae925e01a2 [2, 3] = true) := chain cert_143 (by decide +kernel)
private noncomputable def cert_145 : PLift (checkIrred 145 367 9 0x8f9d012ce6a50ab610fc373d98e5550d11b8b8699a67a3776250b0638211edaef72a0a28d86444266618aba10f684995028c628abc46e34d2e4a14710834006773b3200859e494c43d47564af5c60a1c1d406ca211f085d4d610fb952a2d6138b075eaa3664a9f521972cabb36a9b28ee7096119f21a3dc9c287c1814d80f08e38a56e221cec6caa8a09ec68e37a8dd2020daf668c70dbb64aa68ea9ebc931c8e24706 [5, 29] = true) := chain cert_144 (by decide +kernel)
private noncomputable def cert_146 : PLift (checkIrred 146 3 2 0x5561a191aa52118546022148109a54a5095021408204299929402586a951061959826a586 [2, 73] = true) := chain cert_145 (by decide +kernel)
private noncomputable def cert_147 : PLift (checkIrred 147 509 9 0x431a6809b9c1638ff477cc1c8e0498f8f90c94be182b739eb6bbd3db48b4ad87481a27981be1f8b6e1807557e002db5311ffd9cd508e74f4988d93b138528490388e37024caa547dd2db33d3711190b65b1980b957674213548f0cb4499874cdbf43364df5bfcc228f16112563dfbc71d8f5e52085c06313044ccaa07e303acdddd21b9d02e9f213c0936be5a6580b932fbcab8cc0ab2d85825dbcfb52f22dc2d8c49049fdd [3, 7] = true) := chain cert_146 (by decide +kernel)
private noncomputable def cert_148 : PLift (checkIrred 148 2903 12 0x5e32752266bd4ff4088cb77b3520ec3f0536256588760abb69533f05b9ec0113f5583b090d28de9064e822d03a05e5f410478a7da5325072ec9c712aaff51dae3a2c3832d78168d17a64d58b138712325c7e77418b59892ceaea5ee4cd2745a30290826102c26663ebb3d4ee01d3ec7277ca33816c85c56695dac50fc38a9a97303152a13759935225790103bf3347580a6881a6292910b25b86f94f7b9475a404e2667831a4a50f92c8c922663f603283a3c86557e3d07a294816b97959c37c8291d24d6771a2bb395b104c7fb9d76d276ba9b00c0a329c8be3338c3803 [2, 37] = true) := chain cert_147 (by decide +kernel)
private noncomputable def cert_149 : PLift (checkIrred 149 1303 11 0x25a9aef30c385e250148a03e984859d5228c272f0c782c070c2b60c43516490cd04bd43c601c041937b2dd6133a81688669cb378d1ee3547c5ec1b13645979abf03035f32b44cf6b0c175051170148932d22fbcb1f4891a2a8aa2820431ce2572d3ddead2950b1d3ba156011325504326ab24551103660ad0f1b0538a59dda4d19eec8b08de8ef14c860e3286a55290ff09c705e45109ef0bcea9770866410618d22cd0084bdb36082d70b9755d22411149230305bcbba4460316bade90edf23d1595aa44e473db7831285f38c [149] = true) := chain cert_148 (by decide +kernel)
private noncomputable def cert_150 : PLift (checkIrred 150 241 8 0xe51ac0ce8298913b7e40eea8d7478d24bea9de34e16cef4a8f262bdf0d7c6596bf8e1dd1535805c6bd5dbee49063656a9f4f0305b967eb008fbe57ea4e9b53a9da06985f78d8637c2e7cc9584f9aa48f986c2648a5268a586d40da41088514a5260e421813887fdf737b64cf9460a7ac4e9d0de5b3adb66b15a0c80c944148c7118f57902f1cb95d199b09385d101aede4385d8a0fa5 [2, 3, 5] = true) := chain cert_149 (by decide +kernel)
private noncomputable def cert_151 : PLift (checkIrred 151 1741 11 0x3de6ebf64a64fa31c2e56b508788491c3039ccde855038a77e25a0e1de023ba80992912375a980359450608ad98c5d7b2e691748d8d806238006cc9008ea361097ad5f657055d6c7fc3a6ac282beb3ea5017905b3e23065a5610f9230cc26f2f3d90b83c43f82f67544184b666aba60f84bfc01a652f6886263fdef4e2bfa10e7a27bc930e80acad2d18800db580f9209415c49a07d0282dd79d4c2ec2b93a49c86606509940018335728444c11d6d7d0d2caa44ba638ef656e336ba257861bec3c83f37aaa84af16ce48678627daa6 [151] = true) := chain cert_150 (by decide +kernel)
private noncomputable def cert_152 : PLift (checkIrred 152 227 8 0x1b0be1619087ab6e658e3a0c523cc436bfa798a63f543dc34e901044b482a35c1348384861b9c5a617629ac8a4b99babc95f15454d3f86503f147a838ecf9dcc7301995bcac799c933aa6e0f1d529e858cc099d1c925b1d7a000439b3891ae92a021798d4b28ab93292763d42a26206ac9158d6c799212c421581f83d2cd5ebfba7a467ad3c8c9618204e08d5ad9593a6126222a7ec1054c [2, 19] = true) := chain cert_151 (by decide +kernel)
private noncomputable def cert_153 : PLift (checkIrred 153 367 9 0x6c285b858196403a44e10f8526254ab458ee325a1e01b3a88b9e10df16d3070de9a3fc80fb5cbce2c89122e142d896d18a267520edb4df5dcdac555318252e5702c795b45391dc8ef76233536a9553e836ca43325775941d88711b6a9e2baf7982e0fd4070b55c64f2b4569c3a24d31be1e1732d0222804ee483525031b92e2f84611505caa186f153b70ac1925b8d3219a1152053265321370ca637dc05453ad2a0b53f334b367469954f0a [3, 17] = true) := chain cert_152 (by decide +kernel)
private noncomputable def cert_154 : PLift (checkIrred 154 857 10 0xd630c6e16733a3ec648d36dc10c9ff900bd230df0692b051534c6381489f8324c52c3742001b4c047697acf8c96c41e844b1458954896dbc2184e24870ef63015ab69fccf23a0c580cc4eb665f88031b8fe3744f09bcc537843256aa0ce1274faecb1122d2749b18ce8dda799c5e38965b04057fa3c580b8986289ef0246106a924b67b467d4dd73aeb764745a5807c28c4c8136a6578d14d5f50c761c24dc1c155ac8f5c857f4e040b4c659007c6b190583f840616d2360fdc7e0016143a0854 [2, 7, 11] = true) := chain cert_153 (by decide +kernel)
private noncomputable def cert_155 : PLift (checkIrred 155 523 10 0x1144c4b3024fa814d5720985d8760d8fc06933600c1778b52d1046a1841c9434a1693455e7a94619dff720c31cc210bd5b53549261b86719f61daf7d4855495f5a109184a0769df54cf63f50c3f9723a992320cc0a54d350de2cdd3365e1354e12dd86731476611e40ce80610f540d61949c5b80b2b15632ca7688c33ad5565803339333315e105ed204d80818a2f5fa1bdec045975c0d60d4cd4a89b80d022f1bd709320548108586229e96ec262a5eb0d975731472798d6b1c50587010cb33e897 [5, 31] = true) := chain cert_154 (by decide +kernel)
private noncomputable def cert_156 : PLift (checkIrred 156 1429 11 0x1641fa68cf22ecc1c9e1274ad52134aa658f539a622d1f490c1b12a2a4b0eba83fa3e516644df29cc24061bf2733e5778f58b2d51a62d7a37149978617ce81945a2d22a4cc30c4815c1f2681277e45b252865218bc23cd6c61898e4cbb989600887b3403c9ba793c080a70e12d7d35ebec6c5946f68442393ca7c5f15e2fa1c6d0947588730b55f0ad503b008b20955a34b2839249f283a00d566a45386c9a390938dc321e76247102ce6a6ab3d5c86836605c1dc8366c74a3b0ab812f7c202c3af2c89898d570e67a3f87a2acd5155820698439f83fc [2, 3, 13] = true) := chain cert_155 (by decide +kernel)
private noncomputable def cert_157 : PLift (checkIrred 157 857 10 0x22f1c5ad4fc566fe47b25ae94cf3411ed4fdee791ff2c91c6dede4a5fa4f5b546a427d9e42f47088604bce568442a50297178a62482d57aebc78d10382f89069a083c0b6c11969b15aa94b62aae1ec756897b69b75933856d1c45dc403457d62304686d62b0c081a878caa1e513804d179ed5b4be979e77507b89621844ee7f00a9722271de17101619c87599495e02ec5c8a6411916a898aaab1b829c56771baf74014d3061cb462d9305a68af9d54ce586f68211d394aac6d84aab4744a7a6fced02627 [157] = true) := chain cert_156 (by decide +kernel)
private noncomputable def cert_158 : PLift (checkIrred 158 1453 11 0x1934ee4587de6ec6e6596aec6506315689f5bcc69469c8a8ba5e46dc05936b16ff67db52499468e0a14b10f2e0f3009673dec70923952b59f0482e166c91b9d87487cb03d14f893a5640c9d2ac980ca449299ced0ba9bf1fda60fb2ec5c9f219a61b20e8148963ee141fa3733d1704f4521731fd9f3e940efc4e79fd4cea5510c4b6d56a221a8570675c120096147ece4ae7a5cddd89cad540894d0394977074f70dd7f06411ab5917c52aba219a46882168a12ae66e7856e5496aabe552552c10690f70a2919d587ea66045f14168906763888b692fe8a9034 [2, 79] = true) := chain cert_157 (by decide +kernel)
private noncomputable def cert_159 : PLift (checkIrred 159 647 10 0x14f2ea802ece0975fa130ee6ee1a34ca0219b95d5673b0838d85c9548e78c75750f266a5870852658148bcbc9057f41a629bde919dc05c4c6a18e275d228451aa10119da0b0ec7770c8673888258d2401a460c991c0dc0b4b3305c43a26298da154d0735a6c0cd655f93e949620d5cc784758e4e85e6641c021219bd23cd2548b63ad7754d84520ea9ba675a4f95a44823e2d9592e2cc334109a8ac887c20039d2d71d6e7b0f9030f90e2474445d3c1c97f66587cce01e2a22cd51e97a4f5b48f50942ce558969 [3, 53] = true) := chain cert_158 (by decide +kernel)
private noncomputable def cert_160 : PLift (checkIrred 160 727 10 0x81cdfab1806dd491fd2baed305f46f8683918225118c955909241d05c92e5b44e28c1e7f541689d263e7530076ae58548663a6d20acd1899dd511d3b415657e9401e5038f5d7b19e54f0e76dc0882e2b525166e94420ca87c91763a5d9388d0a9d91709a3b5473fab455573470b641284a72b7b583c670668728eb40fd2e6405f823b2904640d98c96ea420280082a05e60ac941f548052d36887749e9327c87361a4385542e0dc39520234c97e46b344a2361227ea8c65487112a23550a13ccd47a0c6250866563 [2, 5] = true) := chain cert_159 (by decide +kernel)
private noncomputable def cert_161 : PLift (checkIrred 161 127 7 0x652f4bc164f843129b09e20c14a3bf7b902f3036e26d6874668f85ad869c7fb544c21d50bdd37f529b90728af46a2cc2206443b327de6ec4c6736b0fbad4a1e0aa35a2657289211ee535de92c4400ee4401e79ae29f768ff7e9faa995596fbd58c8d7b6483394f598431b892a65b2343317e81cf813f66826bf26d57818435cf73c262e27db72e23f11bfe71d7 [7, 23] = true) := chain cert_160 (by decide +kernel)
private noncomputable def cert_162 : PLift (checkIrred 162 1867 11 0x740d70d76c55273297276d8840fb1b990edc5a60360afb9e39d016f41dd52ed2aa6414939672b7f0ad764d17228b743492afca4a926266c1ebc82a834caae222b93c83bcc5ee664f8951697c2902477d4e5c03893f18477f81aaec9e08c970f0131c62d049cde67c2a669dc2f98e411427154a16963f894c09321350c51f56c15946532b8f8443c4fdda83daa32708ecc29be070b082dfc3cbf72ae7cacbb364ceb3d8a4fae325aca6590c3e59c2bab38cb875ff0680066d130b3dee6ad10d0f9c0d8a86a324062ab4988c69bb2753fb50ae67cc5960caf8af05d03cc59b5 [2, 3] = true) := chain cert_161 (by decide +kernel)
private noncomputable def cert_163 : PLift (checkIrred 163 1867 11 0x1cce8d59d5886b6b517d3ee26741ea8262159b0c70ae4d421cce1250929da2130c7afb4f6ed3a94e4ea4f9d6569aa31ad0e39254201ab970d20d39dcac3a17e000a9d990f24a3c38ca5cd0b7c2c1c0c8a0e7e4c06b9baadfa494049c466f1dc916f2ce8f62e35460f1754cd1341e046aada3c9d370f80a23b686df42088a8a4939e324d5c46c9f3245d89650d0bf9d4e7e8061c817cdb43b467fb0009ae382d44734a57a22c3f7051b48ac8cee3dbf539c5c9ade6c0dad440488daebe9d40823607a676ca8a1b1b14447022d3834984c56e6c67fddad379ccd7201278d9c6466c [163] = true) := chain cert_162 (by decide +kernel)
private noncomputable def cert_164 : PLift (checkIrred 164 1493 11 0xa2039eda59c4b6751b0cab9c48cc90be86081aac01ac7656027f141a7a1b1900e76026500ace3448f04b9b97142cda1c9b9a0caa030d203fc0ddc61e56df0a6c8a085fd66a169e106a7564891695ced4a04373fc489c630d4d115c581b29d50d8dac519a20993a29200af7901ad60fedea00a5b322a811c94e63f3115eb85a542b9a79411832ec268083315b683321264e6cbe2f93dd2c69c34c1c81f18788ca008092824338d05c2ca6d9f0ee5435a366ece841bbd9924d1e50bc9ef131af59c266f20575672a910904aca8d165c84b7105b3b1a2c6b8046fa91a45a70fb403879 [2, 41] = true) := chain cert_163 (by decide +kernel)
private noncomputable def cert_165 : PLift (checkIrred 165 8233 14 0x1c8651a9a8f662dfe71fcd30d5f25e5525b50d35cb0db515b0bfb0be838c36ad9561528a7c5fdcb70071d8dd216815774f95303cccb107d2950175843bf08781e76d85dee521950a500c0a01c51d18455daa34f8495f4401cf84a312ce2d1586b05e48277b506fc208161c5b901393d64c4a667901a3be93a667cc4435de8d177f30b4813480ab60cd6632f0d73f49794f85c8077410000d91ce9565141d56a16d02b571c45a104fd06b072589b49f597302383df12d1bf5138c49428c58d36d35b584069fd72198e1f7f419081f791ff729482a503171a73b1325805140278c42a967dd6ef3c308850f19b830ee0be7065c80b465c8e201b4e1b5c3d43d33098a37ea973f44c83b508c46bf13dd6ed54115e517403bb41a9d7a6e29a0f4ae9cba [3, 5, 11] = true) := chain cert_164 (by decide +kernel)
private noncomputable def cert_166 : PLift (checkIrred 166 719 10 0x952b78f5249b5ce67cfe0dd693a025868dc52e6b4d58a53d1f1d93e93489a440481d2d4e953350a2b28b9b19cf070e69795868948952cc78ac9b2e079755a69d578756390a85a3103244946790bafdaaab6417187103c06a6c8388d41902547fda9704ad5b6035245f845b787c91054eb9b5aa051ad4522b7b269384e7710b14feac318999855133db74f686aa07111a1d676b378e1683d39274e34a14d3b239b21613214b0f01d30c435161e99ecc1ac516fcd9af1683d57422e395546a7fc5a70150a915da7d053948447a118c116 [2, 83] = true) := chain cert_165 (by decide +kernel)
private noncomputable def cert_167 : PLift (checkIrred 167 1201 11 0x87017be137685187ad985abd99223b0def25a2ba8896c84ad3214f4575029b7540b8137c18465255e1320522e346a9862a2f710ea0d57444249284704d2925b7c2182f18a82248084d9fb111f6f7877cad59223c0bad72ce9354eb932888d89394d746d5ce5a255c60ccb92d810b288e0caa1eaf745c9d86beced6e35b0accd18d4158990d1e21e64b0b5d98b080820c612045230789f6a3595047d9c2ba8cd2ae0b1bd89cc14f3a530f2e407cb150ce6f59c12977eed6540941c4ac07fbec4384ec210e174c6d10f9ca74b184153c254e3446410114618a042c2170ff64ca11610ad5c8c97 [167] = true) := chain cert_166 (by decide +kernel)
private noncomputable def cert_168 : PLift (checkIrred 168 1423 11 0x4a2daca9acc10cda65048c6f44e43e0431c31c53f18e2033b244976044c68b4b2225e270ca33a540bbc3f07f7b31fc69c7c8f33d2912149d743e620ae81f0b8cc37873d3e1a53cc214a3201c2f0073a976b4273691515ca740636e19d25489606c11031602e274b5d73f5ad7f29770f2d019b219ad379c3a93adb5a501c980961f17fb786a923479a526366f5fa1749d119e62c2a698bac301536b8149a3027560e9eb5b889435069a38d06e30c5a99a438bd0f11aa7909d9ce23f5115fcce431af520e749449bf120a116b97743c1135c86e55d9ad192903c860d53572658aba3d6dd0e0a814d [2, 3, 7] = true) := chain cert_167 (by decide +kernel)
private noncomputable def cert_169 : PLift (checkIrred 169 1423 11 0x3d01cd71a1839972036af0d898c4bab20fa18cb85ae4fa91e68032ccf0b6a3ab31ae79a8b1c592e896a06718785924ccf9d259430fd4a06c8d0112018f118b3b57f97cab3132ac0a4534a052811d2e8f9198cea68f499c8b3e1b35323ebed39a8dcbea5276222c3f0057a24ed5c14e504341920dd2e6c29919a99203ce80b04b1247e7a9bb47c238e89767f8c744017b582988cd2549814607f5035308e8611dd46e38a75c855735de47be22ac781291473c64a94a27e98ab7627b98994874129fb3352c88e2e69acbc27cb7e6fc0f4be2a9a1a4815cd6076d58abeaca5501212193c2ca1c87405b [13] = true) := chain cert_168 (by decide +kernel)
private noncomputable def cert_170 : PLift (checkIrred 170 127 7 0x34d41116d46ea88828b2b54248e3fe6ed8c6fcdfc537efb1794aebbc724191157e38ee49bfcd4e1bbb3923c54bc60beaaeab99826f0c19622bfca17bf24a530cba4938034916579779623364636b8b6fbbf71aad9995dd6cefdcaaf8c341daeedbe77f637a1b2c4fc5dfb0466ee30190137ed0355ef88d6b7eca749e9764a107c96f7ae7a0ccc214214d5d9428dec7db3c19ce7aaa [2, 5, 17] = true) := chain cert_169 (by decide +kernel)
private noncomputable def cert_171 : PLift (checkIrred 171 6101 13 0x154a7a42b0bd0d0a9caf1049903db886557316022742c6667773185ab2ec3280a842439f29e88f5dd0ca6d24a543b64b431fc2663a88880db55430c367088ff1d9c474e089e3513361dc367b64c2a9ba46658e571a42959ae5e5e617e55374d9bbf43dadf01fd5ad1379f52c09ba61050358c440f6aa56ce747630020bc38b6d34038be502b71368c23e80f97586fbb11ddd0b328de90f0394713aa80ba8a00c5941e95a26f64dba0508b5e983e6a8b9456f0c88b336a3be6db3fe503c8402800489a1c01ad1664140d261aef11409719bda49eeccac39586efa27f13fcedcdf4f664a98aad66697f4625a6098b5e037d4585fc64e639f4fe951f3fe6daacdc5c26be577466a7e36fd7f551fd9ff71d34bc70acfd39f [3, 19] = true) := chain cert_170 (by decide +kernel)
private noncomputable def cert_172 : PLift (checkIrred 172 691 10 0x3320f4b2572b0706b17b0ce276e08d97d542b24278ea267c0a6910a95176378c07d47b268ea1562a26a3d0ad82538f672c6a7b64b9a1ec771093f99150262810c8902ac4f91d11d5c5cd7b67db2581918d8c76ad5a2e5f328a2e30a2f2d9331495858e9258a0b45a8a1e802950599607748594045d374490700f5310c3705f970a982bcee59aaf610d0242a70bc7621494108ff8165b0a4056708a2d1c07b184400c601de971932515d15d095a69ec5108f59c2209125a34512564668cae72da604e5b480665b5ad9b01d220829e84b6d87d136a904d1d [2, 43] = true) := chain cert_171 (by decide +kernel)
private noncomputable def cert_173 : PLift (checkIrred 173 181 8 0xa790100c4506a02a7220211f6a065b9160368b839b05884caa77142d29519f5f3d207a74550f770f7a9d2f7d54328f7f5a5a0d2716ad25727d4a7042634b8f1b115e867b68246d198dab9932679c95b401730531873e318441683e9596419716a088513217a29136b485313843534d1324496f1d52315444055d61933322186caf39388c74b1528320790a39a74a840549af5291192e58af1674602501829c3f506e43060a762f2649a9528bb4 [173] = true) := chain cert_172 (by decide +kernel)
private noncomputable def cert_174 : PLift (checkIrred 174 1019 10 0xe627bdf1b573ad3e38d322f9a57edef5e2a2e81d201ed6949a34a1d7ce4923cef722d574b590fe4b5bc0d028c3f308285226802112244abbdf8bdfce1e3cf8adc5a6a0c0115d3c2a634065760027824b7a303b2dda438f1ac16baaf6e54421f7bdd238807531de3803f2136ac32f26ec84137a1dec2e13e0a008d9c600cc44495b9ec897ae0237b5bb4553c8d402262964c7d944c8c78b6f36a3006b2508ca4392e1d16fd31b8fec6dea982a5abba35fafa93211a3bd665f5a262eb8484b2774dae9f7ccc061c61be47c5970fdc780d77e86f0ac803020c3b36 [2, 3, 29] = true) := chain cert_173 (by decide +kernel)
private noncomputable def cert_175 : PLift (checkIrred 175 1091 11 0xf30e5b6028e178ce0ad0bc745cb41d3b6a31d31224e20086a1874ecab0a51ce7a29798c34e7570c163a562dacfcdb3fe27c420a5a1f74450a15baf116c6dda02017acdc690ac218019438a17aa99e1382e2120714fb555d2155169fb24e1c0e127f0a69b47d1353b4d2de889631eb69a50ba1fa899d1ba21d23661f2843365ed1224c068b2df4911698754e2a7536859c6c1502fc88ca48f17ea0e40fad4884030e01570fce183890d2780e94295a4640c11ca575961342b23f7bcd49e3129010410c6c174844151929921afd0030e03a8c48cb9f65f680e1c2a40c8d05b0267176921fb0b56802e8d805636cee085860 [5, 7] = true) := chain cert_174 (by decide +kernel)
private noncomputable def cert_176 : PLift (checkIrred 176 421 9 0x705302d5a834be773f46525d7075e0da3cf1a549888f2163c44182c8410c5279f29eb01eb2d766a9bc9ae1d15b1f2de093635d1402cdc0a5ddade5ccf7103a1b4ddc16e08abdc32e32c72b109644042d31a1a1cfe5007c0d2b7a3c140ce954ad84b2b4110a58951b749ab2d82f365920c4b89268f78c9211f745bdcf2cde03c7698f12596940aa810aae33d3708cea4b2b4ca46fe5d20a8f5b51c8966036a271913d83c7510679b590b7236147d672abe1d2776cc79bd65341e335c2818214d16b0299bee384 [2, 11] = true) := chain cert_175 (by decide +kernel)
private noncomputable def cert_177 : PLift (checkIrred 177 131 8 0xb216f80414f735a2b421330424f2e607e67674551013e026d55236d617b3f7056551f2946393c072b041f432a19382d3d492182474a491946330416666d27632d785812080b4709157473022c251b67272a69660f38552b6a4c7b181d263f3b3d2a3e3d24231e0a6c0e7538336d26283414320803544f524005447c6c59112e0f116e7c4a8206260d777c06411a184c73227917211b56700272508229246b685e4d6c4b1c306a3d70364c55353e227e38 [3, 59] = true) := chain cert_176 (by decide +kernel)
private noncomputable def cert_178 : PLift (checkIrred 178 1051 11 0x6596a5825587684a1fe34508aeb0d43f5461ca484a78ff01b3d48fd828147869f5950dc736d4607bb40700056995e292458bf06c3b0ce1a30df0d4ab8a13bd696688f48470aa95cc824e574528d3a9f63466091243150f4a00a817941618faf331c0e1be2ba428b59d830d14c98c9faed2c21452db0954451df79e8218048c50fd41c5a551a341ecf6176b083fee81b33a838a9304187f0fc5a2001c053af9cafa9c578b651699e11a448108a623a849d2c0704e9e12b2c23507a5029c61ba5687721a65a8c4a582b2c22815f03d268e4c1f801746d04728e871cc64e70775ea41d40290346b48c50eb7b08c43ea7d018d0c32228 [2, 89] = true) := chain cert_177 (by decide +kernel)
private noncomputable def cert_179 : PLift (checkIrred 179 5051 13 0x413c29c0396d88f8586f35d56d3ad0d030c752103c04e0b6103f183d5de2d38b51f5010465070b33811241717c5c8ea2340e98498029f0082782416809943e87f8aad0bdead4113072c09ea2a89f2c3c7950841af9319d545592652d3a4c8f90367491dcec3d33b916ca2592178a221010c894e65121be3ee7138a94100c863e67d317b0154f3e7b381388ee9e9499b33e612ff08a3a00a61a09a6c2cc10d7c74238409247e4a7a5788ffcedae3f32fc24e0484df96a08d9be90e33bcb9cd42b1349391cd0afa27431b89b461cf4e96b03c1a66f4c5284538f3b0678e30cc534a0d9640ca5cbf4b42834014a2f50be8e92d68268077117cd38a5a90d6ccc4e179c0a415ab501f0c2ba6e503ae49ed5152100d9bfa1748afc734c251a27eeb314ffe2e7 [179] = true) := chain cert_178 (by decide +kernel)
private noncomputable def cert_180 : PLift (checkIrred 180 359 9 0x718c4283c709dd3049ae24a8e2c81b947e4b4da964ea51c90265404f19e693da010239495c939c2e55d29d9c95b145e18d84339e8d4aaa4e91668379a0e6c9a6bf8f1495d976c0e385b8d9a1e7e3cddf225cac0d0ba591447aa736270c449881057f189a0b4c2128ec7de30425a4daeef1fb6968a549bd5475d9b54abc6a7f542c8130702070765c9b11d2a1558d066a020aa7cca3b96a289919ca8f3168f3da67138d2646e1b058c86e6d9b3ed985d46099132359c758b0f23d510355912864ac39dd716b5a69c5110de [2, 3, 5] = true) := chain cert_179 (by decide +kernel)
private noncomputable def cert_181 : PLift (checkIrred 181 1013 10 0xa2f542743ccdf6e104266bd0047cb8e5c648c8298e20553f144caa827e875871c938c36e338a59590a05f528d0af8ed9a4b62a341eb4957cc5db8e38f088d33a0854f451ca11ec004771e0a1147867c31554bf4e70c89a9ea08a48a5c744eb07e6c264f55c1c62de5691c60542fccf4be8c36d53912bf139e2bbb2014b8a3caa433e1e5e11e969fb4818609adb871e77af2fa8cc9202f328fc04e32a5e50461e7fa1ab74635923caa59aa89b0201918f569b6cb5c9507006d1c24b44cbfa8810fd3d6818a76599dd04e35c64399b26c3d3b21247acc3b682d7da80b7cd25b53b917e [181] = true) := chain cert_180 (by decide +kernel)
private noncomputable def cert_182 : PLift (checkIrred 182 277 9 0x12294039aa0062130b4040b7787dd44a6e2dc86ee89921bede643f5141718ac48f0f3534088f736350c2d67f9b9500a7bb820047339208ce6640595afe823848238863ddb229560c91e5d32c485b0276149d8d34030164357bb99de26750bc208c022fcf86f0f1c9e0a35e09d04025ca35a90573374b2db550e918718494068340e3d5fae38709e26d7581a57ea63cc44049c2fb90a43f06a05767e443c046ca4fbfc6406113fe28a416254701f29364f4e8233bc50f27840c742d44271b802830715ef82d915789516069b855 [2, 7, 13] = true) := chain cert_181 (by decide +kernel)
private noncomputable def cert_183 : PLift (checkIrred 183 2 1 0x6553d522b095c4cf7c3c8443f7efe339b36dcbc136bb9b [3, 61] = true) := chain cert_182 (by decide +kernel)
private noncomputable def cert_184 : PLift (checkIrred 184 1123 11 0x20ac7207b9572cab2282a67a666dad8e382ed9c803b82acf3580bde48cec0ba9047ea625a48076820153e3578b2075fd3f44f2f4a1c1ba0a2f291d3117b47108f9ea17c735e189e248205e59904c0871c68496bab589d94c1ec45570a676a307969064128b0576346234d053f9ff52821c9b91205250016b12602d2d3f42f772f4988af2284f81211c68223d4c58be1c09e1c64557eabbdda82452ebec6db196e20a0cab4f886c6d5835f668f34fa2d87867995a8e3286049caaf420250a28ac249c3e9ce99f3fa98cae13a008b29bb98353044018b27554354a7af71e4e5df937a20e12cd919460a5381b2e22f083401171124f3deb07e7dcbb1e8b8f [2, 23] = true) := chain cert_183 (by decide +kernel)
private noncomputable def cert_185 : PLift (checkIrred 185 127 7 0x1e17f68ce525c4bb2505bf65c7ce37cfa28974ba6b1a31071434208753cf543d5d24ef098044cc352fbb8da574927ebb2892e2a908680ace93bc509f4a87669e143a5659cab220d009ac44d399bb53d30926a2644da95eeda1d74e69acf7bc417326116c8489a5992419f9ce788ca68ed554c98a26171fbe30b20aff7ef87dfb70124f7b6c2ae108ad082b545cc46838b14a87b44d885c46d38a3ca4b5df98b9490c [5, 37] = true) := chain cert_184 (by decide +kernel)
private noncomputable def cert_186 : PLift (checkIrred 186 919 10 0x205167bb9505d280cef579c585bae7b386165f68c81f429edf2b8e746a111b07b8c3880e04fd9f156c372d3a15621227262fcdb0e056844761f11415645ee2bb6453e514ec4533e1ca2f315eaf8c305e24db189d9d6dc2f804439edcf2a32ee434d56f400416fa0a45626ca744cda48b88138091dcb9c5a24849e9e01a61c5863b508335a57db22af4381789b6d586fd79ae5a552d3a118f2df8f39104947e4fc801fd26c15e37c14222ab428bdf4040ed93dc171176a446b37a9f695a3f82602e38ee87f3c64c2065790623696d6d7cb05968dff7e589a0b33e02c87b88132f523f1f672ed197f25 [2, 3, 31] = true) := chain cert_185 (by decide +kernel)
private noncomputable def cert_187 : PLift (checkIrred 187 263 9 0x17894c35f341de22078701c606e88daad84a82026ac41be56a1f3fa70bcc9640d8b837660e5d4ee1f98d08433e8c142b506bb1844e138bd22353785154f51502d8ebd25209104c32939106a3bacdecd20416d564157135da1d11b0c70cc092c51c352688ce62b721310e55502ccc2c7493fd98ee4fac600751b95c74180f31c18e4329f9a61f3c048c01a1c368e22b7734c56e6408b0d4131a0b826d16d30d5683561a5da2122320cac64c844cc867ea1c4659402a5289718a98661e67921e85e2e34d3aa257bbd5ca72f99d92f47eb6d5c29 [11, 17] = true) := chain cert_186 (by decide +kernel)
private noncomputable def cert_188 : PLift (checkIrred 188 2063 12 0x6c508f4db5621814831aa0271742847fd04a3d54b37fe0097d47a041b5276db5142436a339701d3f54f046145c65a11d0e03530625077f74b727122f05c6114332514416ee7b86d96ca45e1c27ac6e36727543677731a73651c95a958b3215eb14c4252a16616c16a74a51f66e15e43f108c34a1704b770542a08f52a5f75b16354611fe03835054380332b5b13261b80dc2601f36767185fe49541703736a0444ad7037cc5a926f76805310f18804d40a3286db63360154c48955273d7861ae8015cf56a6622196d15fe29302270c0be6f72957cf67a7063cc0a32905f144360e6056e74414d25fa7c15080180bf26f60106c6d04dd68a19822c64c17f64968e1bf0687ee19e36d6dd5303e01c302e31813d24355723b67720b [2, 47] = true) := chain cert_187 (by decide +kernel)
private noncomputable def cert_189 : PLift (checkIrred 189 1063 11 0x2df3fe8197aaec5728e401bbc480f300133e73c9ec8035d3c8ee5ec862788e782d9a0486a198aa10552981e92da636a1d6d3c94a6c2c5496641e588cc28474acada4a7d7988cc60bed02441dfe1fb0f2f38830c8148f351e40d7a2145b48f325a826131c955e6d0c097900ae2e001040268ed2600325283cf6ad03770419c39408442003a1f44ea1db70854c08bcc82a82dc6a12b3bb7fecb595b14224ffd2706a67c248191db11e469daa1f078d0c7311670678cd6a066a302937953392e341fbad1fcab141b221224aca9851299095740ad200da8a9a3081641140146243011c72dc10e6c5ce06513ef64113da82cd6df3054274fadb93534e65b99fa783163a0aa005 [3, 7] = true) := chain cert_188 (by decide +kernel)
private noncomputable def cert_190 : PLift (checkIrred 190 2393 12 0x37f6ad05361d82750b42b49f7682c839807f4096d393335d0668860eb0b358371315d08c6941b95594026cf8ff7be3ee5a33e902d6bb3592be6de22a4631968a766293513a31d1683ec55611e0a208d86594c6e44e46ed0dd5cf6bf0386050d43593d226249b7e989020e4de10425b25549d1895591b84314ca1bf6ae42b5c14523a958045c5f68425b853711d4f57358863bd13670586060f3336305213163875a018046d6ff45c4f187371069f1907024fc11b0386285265510755c96268a883934828774086d15d3ce3481b43ce68f4771eb5306db69a5317b984a5bd6ed4fe2838ee26a56e1683dd54b5212e04f93be76147a90b49a92b7621c82bc20639c35887912e86e3d85ae5934cf9532213e35af7b943735b3378f27c054e [2, 5, 19] = true) := chain cert_189 (by decide +kernel)
private noncomputable def cert_191 : PLift (checkIrred 191 3499 12 0xb6624b2c603cc237dbc098ea9dc7d0ad5b10c5fb7798c1b821e61f7821eb27f7fac01922200425364cf1afd20cb86a392d2b8c2ab4480820f5a3ba358f1d38c5a51fa5b841d8f1ca4a3a5344939a3142883c6d8378d0c180b99fc5fa8179f736da5a68c372f9c06098b3800fb78b2e526d19d80bd7346cfd859bfda9c7790d42981d9d6407d6ef1d188c06b09f132c6b992ae74454623de4e925c43fc502ff38d4bb81f50ba8ab91422c732c8b6d152914cc369273006f5f495d2e4c62a3b0600bf461026c42006547551a0dbd458d6c80c8c39c86bb18ac909ba89fd37e283008a20a9c1a1c723fd642860b70ce135e8a18e83c8cfd7ad31c51424059515a58b54fd4537da8cb8d4cd9b70f5a1d5b2b63095016c079c65354c075c26020e [191] = true) := chain cert_190 (by decide +kernel)
private noncomputable def cert_192 : PLift (checkIrred 192 2797 12 0x13596b13dae413d6555df7ed2326f692189ea7f9b64360eb6093f3142571aec1b91a64738664e7a4747061d97ea0471b9192b67c782a78c667150a59596a5372f9d23bb96336f46d1e85964538d55346ed88e13c3df8fa55d550513a931af3c991258b7b20b148d3853e808aa039d561b9419b06772111e717b9260d8081367a875e04c416cade9038807734327876407cd7ac31e9a681fa1483801998d11018a30d2bc88927e47094904f17380a220aae44c6b06ff5cb20838d82f22d8d09f103778437196527365c1f23f83e17cd9940cf5f350831f0bd79fa077da0e89f40006145984d8a0b08e91e1031240aea21051061271181a6a079a8624b08258640f98f76a1f1a089388f928913130d4a91b28669cd46825b69ea025cc22e87585e [2, 3] = true) := chain cert_191 (by decide +kernel)
private noncomputable def cert_193 : PLift (checkIrred 193 577 10 0xfa3d03f67c5308a376fc577dc8a12c7c3911557cef139c63a9cb2ad067c4596a9c07b5bd56a153544119c0c6b4732dd5d4e4a9415f06a1ac448b5311dc1f1e511cb5571a78e47a459aa81206749c27c61b8e17c81da421da3331bc0198f5be0a83d62235cf68216669368f0b37083b3ec9c42932731e5204050dc2b775512919f2d992650a08a4ab37c0c59da4348e02a5086c0080ec575e1515253d17dbe648832d9827be264c8d8339030b09a6d18e46dcf49491648a1891d06f1640ec0925dac5cd723015340d4a5ccca3c978610ea5acba431ee1b5312c52e4a85a3a16b2107b2e4f97b6185798b01df74fc5b17216 [193] = true) := chain cert_192 (by decide +kernel)
private noncomputable def cert_194 : PLift (checkIrred 194 3 2 0x620602924542229a461149a00aa919626424420825a8526a566840926989a99562a6204500982805959202a4209625a84 [2, 97] = true) := chain cert_193 (by decide +kernel)
private noncomputable def cert_195 : PLift (checkIrred 195 83 7 0x592a470361bf92e1c256548f229280d2e271d59b4f4000d0921da13e587ab17057ab4e204bd465008e673cb202cece4f58ec43f8635ba06a0cda728e8292013c752210ccab584c9ca3884c002aa26d088c4b19929261506cc69a98045421138996924521f46d11ae8100d8d547c2a26ec800a12527bb78953b0a2d681f984510926952108b3cccf90800a15f06099603c6b5383c2232a765953e1d30d4cba7163e786234b200b99d292c6 [3, 5, 13] = true) := chain cert_194 (by decide +kernel)
private noncomputable def cert_196 : PLift (checkIrred 196 1667 11 0xa6d40e15e40251595a6c220b77258c527b76b80c18359e962e640305beb40825d98b2ae08f1557c4b86b8394a196dd590bb9957331c1be809816829be879936a68a18e2f8e559fc4d460475b6d68e9615a89d486830483e7205294d909e679036fd3489e67c4a49a766e150b6115c94adce6a2d9583ac6ac0f5b95e911bea6b7a05c6dbb3a832c46a9843600a52db70546433f52e86c1ca9ac1b18f22cdf35a9d4e6c83425272f78deb19be6bd28a43737298061aad0fe99307062516960f863d41669ecfb463936a0c0377a6e93a089f9c391d8911bec728da2ed846481418fc8c840a4ebfdc252ab2712076d045bd003a49b0361eb969be4c2059611c749415ab0e02c814835b43f79b9c28ce [2, 7] = true) := chain cert_195 (by decide +kernel)
private noncomputable def cert_197 : PLift (checkIrred 197 53 6 0x4c632a9598c9f6e419786eb26a0fac8ac3bc0cc2b1523034544d9426d43d4243505ce521b6239111b3bb141a1c24dbc8396a7d72c611faed591a627145e60b192fc9d1eb8a8c4e95d84234311d96d42eb8b0c079831078801c3c00c9a05cc879535b043a5eb6800f2f07c680b9717c755c2e682aaab164aaf4d8d2b1196023236144da3832801ee7861dacd416d43208f525356 [197] = true) := chain cert_196 (by decide +kernel)
private noncomputable def cert_198 : PLift (checkIrred 198 1123 11 0x7704076cc59283bf06a018ec2905f10b05aa9d6fa2114390a634e9e159533d27d4cb86f662898d905c464330fbc5952d0d03103c714421f00572688a169be100c2040a0193f0d5caf3894e4ca0973a5695140b7873660c280eac6794cd571add0d605e2d1fa678544f2a653b6cc148a498bab2c6832e2b2f69cd35206ca9c749ec50889dc80d3548a850d34a1470706c816598624b541e8aa18cbd45b4f69aa17c33110d74ce059398841c998042817e08091800a5a2b1bf5b27bdcfa663fa44d5535644c915900553620aa18bd786ea3deb43e4e63960abc461cf48df9101aabae15b4f54e70cf7a2e23a16a0604a53e5f93d2301be50a139ab77a7fdc49487ac9c9143127babcd0a1267429558a145 [2, 3, 11] = true) := chain cert_197 (by decide +kernel)
private noncomputable def cert_199 : PLift (checkIrred 199 101 7 0x15672b835ecaf08265107b0a8440784b3c28517ae7772a22b20d12315190dd4d1ad2cb67943f141a7bb6f124186cb0a8bb2fc04f3eea6534f3cd5e2c3efaaa12815d5f6695230a499616b58c31eaa4120d396dd22bd5950150058964621242c07a1868ce20c0300d19ec27e2a48cc3b09062e333705583d0ab3e84eae8e1a06ad092556ada18ed9a172092bb9297181201f9002f6c3cacbdba37468e9e2cf80de428de89066dfde1efdad30d48c86 [199] = true) := chain cert_198 (by decide +kernel)
private noncomputable def cert_200 : PLift (checkIrred 200 619 10 0x4649c0e945911c85b0b68cd171f99f3f99156a110885a9294654e467cc9c064a12c8ba22d755646272d3c8c1517bd1550d050f8dc1648f0b1a5105396d93c7509a718192661b938d14d967965c21f4f51c9ea129648e1d021a386ec42351483dce78d8433b4ee8f65d5b068105111e1625e5ae4403d041a5419ee6a5c93ecd3098ed8d0735d4dd38c272ba6a2fa3955e5e3fc2b0810e809b168856354c709c1c250909020b45545021b32744b938bb19d44161531190a8ae1974c6668d177165d8e1a8819c4730a85c16084a3a380aa41c03484f84982b46ddb57e08311da384b12bdaa2e02e198b34f9e3651d9024d3659e037816994d497261 [2, 5] = true) := chain cert_199 (by decide +kernel)
private noncomputable def cert_201 : PLift (checkIrred 201 367 9 0xc9792deda9c2939116b7a503d1356b33945f6b27115eccf2fb7aa26f87b0632c1224ee3721614b0aad9a448a8f1f691a5106714ce0f4b3580cc5e3d5d090b68337315bcc87ba7ce24150a416c546db0581362dd568a19ad3c6d0580b51808181415e929d8f9558c597347c1ed826dba925ab21b540c315bb0214252c768b3fb63de3d3ead4d5b692ad8be291e0a46ea63905c797af98343ceaf4651d0ecbc623fc282e470ba533a394a0af6bb01d9d6c08586d9f18924ac076799aa1a052100c841656c2a1ceff402c01ae601be1c10329c64468082c04f60c24858f83754086be57 [3, 67] = true) := chain cert_200 (by decide +kernel)
private noncomputable def cert_202 : PLift (checkIrred 202 3343 12 0x30f73b73265150c0087a73c974ebd8911043a408ea4c67f232268d33b9f644b4eb1ebbc251412200e96a4281370762cdac504004f2a8a4eba71c7558b53ac94290913202d8b0f5c444295e044c4a295ae727ea07bf524d3756273c22e2bf64ed51c2f948ea4cae4aa61b3a757db538b1b4139ad96513bc551d676f7a3847b21beecde35f63382a18eb290a9ce87dd7a2adb76c0e807c0c33ac8403435860ec9875b752f8bfba139635a6b419821417368837e1675f362b18904228d28185229902553d6d98be23fcdd57b8345cd9aca42487aafcdb994b34982677ab21522c73aa40c429a665db1335a6ab3354b515e4174b033e1ce4cdb679ccd5a02976981ff51b99f8cbbf170ab267e7050bc360e48e35e69d5de5a37b5a3d9efc7c0c92a8601a5a374ba497021c8aec291024ab [2, 101] = true) := chain cert_201 (by decide +kernel)
private noncomputable def cert_203 : PLift (checkIrred 203 2531 12 0x6c98f85c20968746467909627041eb1b043519843b88194652727f9bd11d45564b4c131b7457491335e93b13349783744cb51161a82575492c8d25af29e2602611921843f272c0bf03d9ad23519968259b9a28426e43429df30c29c29a0f667b8015516231698116a13ad95b08039b7995ea54d5f26539555d952f0019c858226539c65f56533888b1915e90329a250b1ef11415879c36c3d060d8111b841b90140a63589200a96b78b73e56f34454f08f4fe8755fb66028f19d1135318201062cd1d430f44291224473f8c03f051844963b1495e74a61cf09b9085e56ef39f8cb63a22297f8a415f4dc7ff3212372b91c97e03fe25b8cf93699d1267d79a314160c5424483720683aa2ba3ac12221e8840a31973422b844450533b9ab8cf0200df4df28f8c48734608ab2790b12947f5 [7, 29] = true) := chain cert_202 (by decide +kernel)
private noncomputable def cert_204 : PLift (checkIrred 204 487 9 0x41e1b467c988d7575687a3462eede89ab6aa9470cb5387eceb354530ae519c0be0578332a958552c3c140ba7b0aa151a72e72d4c91074d4ea9579c00066f45b06fc6a544f648d281e503ce09236f78c052e64402c81cf4c7c147ef0c47e701a649a36d7d3d3597088ee4ea1c13f7c07c6abe9706a3f25f086ddb5c5506f5a80e4fcaf7eeb62acc2690cb4f46fd86c9645a4dd8c30a8385cf94a2c2561e17e30670907e57a6e6d170131b3324df9976a09c0a19bd7dd63833a79ddc1266c4a4e78576ef6046bb5b6f1f38d64417b803de6a0acf40c543584c934d9a436a1e692297007272530 [2, 3, 17] = true) := chain cert_203 (by decide +kernel)
private noncomputable def cert_205 : PLift (checkIrred 205 47 6 0x9a5021e60caa88943cb4208e154251f50e15a85c39e4cf6de3a552214d14aa0186c28d1887d73ac69c946a11a8c7ec6c77404d822c0ae2036cd5c57ea29a1662c57e895e2d690850ca586d0a58b5c917ad856c51c75569339e2112247ed5a50296c688e2146ad4114cd36b45f48301c54672b509ba445205475c14a25508ca886d31690dc8ad665a92a2352414c65a8ab6a0615a48392550b02 [5, 41] = true) := chain cert_204 (by decide +kernel)
private noncomputable def cert_206 : PLift (checkIrred 206 19 5 0x295480d8b0244c2436486141caa24631598e51a56b329e053da24090742ce80056c3350d2b468630a63204f18108248414942c944f13104711e23020f142dce59d05841817aa2f021401c9cf0982d70dc41ad2a62d2753e0e530e89214c51125619253a544581e84c0872216c609c15aca66844603cc150d2d5c0f1698f163567 [2, 103] = true) := chain cert_205 (by decide +kernel)
private noncomputable def cert_207 : PLift (checkIrred 207 6869 13 0x5e5d6514512b4e7b9c1088c516899222a148b29471a51a9f676813ff4dafb601f441ed9443335813f8067155bd5252a48f8e4cd0c5256f0970aad670700d65d77ca79233d85f87d486d9cb5b329ca882580b0c20d8c71ef2dc890d6928c2b84bc5ac82972b8ee06de9c28917eb531a6583fc9e08495411b7555e7ffb3a1a6d0893368dcab186dbbfca26f08861a9cbb7f32f88e2a4f1c52685114c9de87264423c73de40da20924392a6f07a2e6ac1f3a310de1ee6602fae375112c881d129dec77813617504e0ce1a4a97436e6e500d55c80883a0850369f55529b287ea5a94d10973b1bbd89d28c4360cf6a9939254d16b27404a2064c7d44b0c5358661025864f85a8150b3d5a5d7001686b5d983b3dde459efa2e8898d1e63ec98394e99daf445b8662a024f520ed3e8c66c123853ff1f2a5d4ac51e8a965408852547c460be6a2b07549f08baf909dd57e8447540 [3, 23] = true) := chain cert_206 (by decide +kernel)
private noncomputable def cert_208 : PLift (checkIrred 208 4451 13 0x222b07088edaa4feabe9a4c1a9811a4882de48536e3ff04beb9032f9089c7a2e38b090ec9c513547109cd75622e487325dc38be90a9c331c4a0386c23a649eada663cbea09a462c3d797f47b2fef08fa3fd452a4e4600b783c0b3f0b592cce288e66711289b384e8144b8a60960535391278258ead69b2d9a1cc1d841e2468bc0dad6db323db0c89e4542f756dc9f46a2ba394183060f7a1ad5402df0bcc4156e0ec24fbbc2da4869f48fa5142a62291d8a0e01f021d5a92cde0b8103090805dc2c9bf865bb4cf7cbab5e5918137e0cd3991b7923647b1463e21f670452392b68b2c0c27ca3ba61d0a4a83c0c0c9b47312c6b6e11f087a76b17f177a3928450059a72ea335603152c22f829c0eac9902f1677be14c210463f606fd65b05e5d639686f6bb6485c40a06908285080193424ed3c4052e16a99c3ff8e40576bc868aa8c5598f130ad226c792fac4d786985160f6 [2, 13] = true) := chain cert_207 (by decide +kernel)
private noncomputable def cert_209 : PLift (checkIrred 209 41 6 0x2876894139a0d118550a35b06479756585e00c1654899e490c78665818e895460052a1c7c74e8a2261c0151021211c9367a1d31599e9d32d36dd2270d141e3a54c57196193584931578969e464369a60e60379755e4245c16d45224939562d78236a53dc1052131232a096658c3979a61e272154841515e7250d95dd36340929f81f38941161125225b0cb6019e18457db80b89698a70d62541b8de662 [11, 19] = true) := chain cert_208 (by decide +kernel)
private noncomputable def cert_210 : PLift (checkIrred 210 601 10 0x157861d52124fb34cd1125cf661e61919f4d85a6210d79c5245525509b43548140610801f51a237011cc81170570038fcdb7d9847d0d306a4428d4440dba41c2577c1c151093f8d0661254091f66c306742179e0201d35608730243135c073c64e6be4f776088adf447e4e6093f576457a6340fce02646a1148a65e2f3cd877be4b4dc12944287e112144242bdd9479735d208539db7d12939c500463d495e52ca0d3f5d961417804e060d8941c2779c336d54f0ed3911da4811a1295af60e4e508ec5299c39857928954a4ed194c0405776547449c5a3c834570435d4714a5ab105c57ec2f15a458dddf4614e88ddd22c2a42a215c21474e3e0c6364c90f6804e39c408305f [2, 3, 5, 7] = true) := chain cert_209 (by decide +kernel)
private noncomputable def cert_211 : PLift (checkIrred 211 4073 12 0xf82eec44ea69a1bb16329352bdd8ee9702041c02e3c975949bf2b7bed95a9d04e36f8f0662701aef293cf7fadb5d1575d6281d86bbd13394e55ef164dfda287b8d5be02cc76866134e58f775a337c71a702781eba8bc387f87cc9408b10d87946487c01a695e4a8af39126b637236ddf293a1554e122bd52834d90b7397888b3b1707e5f61ea4b0eedda5678dbd49ed6e30f590f6c6dba76c69f108365bf5efe0885117046a9da0485068b30119ea61a33555e7f317ab1cf2c766f153afe3e684e7bfbaa525438602596407e838e0575df8be6aacef2b6d19109623454e361e9dd20a3407ed6665780694dce458a287ca55489da47a7df553c7a615a9346545eae77b657622160e8154fd37f8dcc36d107966af4216c071a7f9f1d59ddedb5b2b46080675e0d4e846eccf3e528d119883b6a0c62f4db0ec8468894a16 [211] = true) := chain cert_210 (by decide +kernel)
private noncomputable def cert_212 : PLift (checkIrred 212 1427 11 0x74ad79bb14c7507f9ab8753e4d60fd9a3acd4101d493aed12e9e56e78ca4e40b133f0eba5eba14304a0ccbbb3f621966a61268810fa9fc90aa929fb8854e62ccd1d61a06d0bc0cea674d63cd4304810241c57314018a044e16ed16beb1387647a1c89f266c38c48261ea9e432ba154f48620a3f95c4f8dc31b7f11caa8b7b340b1cb74d50bc93d8700940665a81024a924567809e0cead1c9411322aed8996f59cbfa6d0218645ace84424743298a83d5f40f4d297b2435e170b107e0538d282b6acbea4241da2e7455ccaf9d55495eb3d9bc3e9e056c332411acaa2008ee8bcbf53ece84f211f76f0a2c737f5c48bd50a5295818e33c6a834a22af301316990a49f867f3e0fdd30841258224c7536d8e300e75cb5e87ac8c64e2346110907931d83204 [2, 53] = true) := chain cert_211 (by decide +kernel)
private noncomputable def cert_213 : PLift (checkIrred 213 197 8 0x45ae123e61525f8645aab05e0c1bbb244ebbaf50048ac155582f849733a025058f803e62a41c414aa2712700444c1e865baf13359d1f5c529e0964182336689e5e0150375e2a0a2d753b23a3ae265aa1204561c36e5a8f68098546af6b1f3f78bb3d679c651e661145b224b9068f0c732208630921ba0775464759280558077c168b623c28ab4765bf45843ea4b557a34023154076059755ba1f972f511a69b26580b673442b52802bc30c7a16631a70447271a95f76b32bab81012dba501d3b5a61b7397299241e002140146815ab9727bd5ea436 [3, 71] = true) := chain cert_212 (by decide +kernel)
private noncomputable def cert_214 : PLift (checkIrred 214 53 6 0x8a6650299b9a88b961699232d0b4420260a24888afc060b4133be46d8607400988c9976c9f14c2a4445b70a7986d42327a918438d628480ba0099ce5b9f0db71dc2078dae11ca762c95d0c34cb2a99a48d0cf4f1cf0adbad7183c263b426c75b8816b46a232694f3a20406f06c88574e21d90126dc85e7693df6524060d564f1a75ad8a10683437ddb8374699078fa61a6c5c538d123803af45503543b02cc600 [2, 107] = true) := chain cert_213 (by decide +kernel)
private noncomputable def cert_215 : PLift (checkIrred 215 31 5 0x69f051ea8a667151c1823a72548d955d2944579931965f423ad595dcd9cd8220a71f02b03c1e565d49bc585f2edbdb1112c63b689ea1054fa4f3609c4dc3b4a0b53c63856ce7be5b7d76ff0115d857606c2ee8e56ef64573e6df38d8235179e0e21341cd031b5f75099f974379b4986e95d06732ce979d6cc4ba9ab7bf0588328432da587196a [5, 43] = true) := chain cert_214 (by decide +kernel)
private noncomputable def cert_216 : PLift (checkIrred 216 251 8 0x136d8048eb064f00a043845e5d26224f02426643c0f7dac0249cb80af3c8dd37ce24d5112b1e739b22f67bc665816a53402ee695e0b6311c534a74dbdf8193d33bbb5095bfee5d7d99adf0e460d7a7e7e920dfb2e3123a22cfc28242b4bfd270e9bcb0dede83ea3ee966c757d08a8b85daebd360562766a79cd5b135c9fa4a737097c06e3aa2f1c094f0c65e439e12951f8158054a30cd17a0dc91e97701a2f52cf464e78bd25f771bacce67ec69ddc47210071e69324a975f92c94323d43576a0d4557be3e66a57b6c5f1ee270d51c78b3f9d696f261d94 [2, 3] = true) := chain cert_215 (by decide +kernel)
private noncomputable def cert_217 : PLift (checkIrred 217 31 5 0x1e9f743123753dd6393126d4ceb8cc144b9af9a61748df5c40f28ee3dbe5b972f04dbe53beb88de8059504e9e315df3a2779080758b182ad8124c74d186552ae48fb2cf2dd92ea56aba4d3c887293874a77abbc291a7848fc4bf5840f38eb60bb3bccb779525e7b74f355d321b68343b0aae3da2a673baaa1122108529cfbb9da530379257a3a92c [7, 31] = true) := chain cert_216 (by decide +kernel)
private noncomputable def cert_218 : PLift (checkIrred 218 811 10 0x370f3ad94d8387e7870927ab008dbd272442e055a04b7ac63b68a2207462006c69448b0055e0ca01991e32fce7c471797d6cabc6a9c5c4c59a285692496823edd74f8302c6bdc7c89911995462906d97c655b31728aaa41c393d811ff559faa29aa31e789e6df5ad4b928ee318691a4ad4714a2023e249683a9b47a289714706927c6b0cdb7ca82496e5486c1ed3571aea23d5774a2a6653b140bfbe1d702160665ab459096a6585427a4c627379338f9c651e9bc1e5201526851730e5b7022fd72d3e68ad3926f9ae1804d90754df6ab998a8292755a53e5e083d252d6984e613584f5985cfc8df7be990c88131c93d062a6372993ddbd3723739586122864a4513c4542ea85aa101c75dbbb62540076 [2, 109] = true) := chain cert_217 (by decide +kernel)
private noncomputable def cert_219 : PLift (checkIrred 219 2719 12 0x56e7522cca3b574a83a439e827064aa3232b6110fb4c196753e207949a598247332ef173a486b730f3a359a1534405b945c8240ee14d08f11f5562e861d34a1041f720609d3b874d97468a8490947ee52d7143731483c792b19a5e94eb39a55943066594f98c4e282b0d540381a2f867315d84a5a46639b32039c120a661a3a2195526189b77831f49bd6485877816d20ab5701f0965553a8c63d318a918e1a143443f255b90d5a083d0633c7a9887e8473a06f47a19767c61808e87d66c37536706d98704a58eb0ee2f25e20311b3a9c2c04064e273d46917e9197693ef4e347aa123c584f1a86c3335a103ad8631499921c491c9b976e66496182830243f68f79f42028418924e1ea9c767867f3bf76875908369f41e0ff54881d45c3755fd2e12055cc3e860a3439bf5f91b08c12021b97720e61502b64bd0a64cf5984613d398a5b68b9529a60 [3, 73] = true) := chain cert_218 (by decide +kernel)
private noncomputable def cert_220 : PLift (checkIrred 220 263 9 0x451a6042d2194ddc971784024d1792a908507b2b2086365818cae207b8c687256901408c4b221ca4a4cc058e01478d48cac5a1089ef65b93c000b3b8354a4c12034eade3b81d3ab80db0518a2333a03ef104101269171a94428f178908a8552b3410ff083dde28d7c1b16a864c01cfcbc1eb78d09968174768a641f110fc72a2c3e74541c996a519b0c9aca7d334a842212320ac76ba49eefc3d0706a9e5da6d3068822b562ab67881c8fb56b74fe4c5d071e80d41a8cfe6726114047f4811c06cb699387e4520b6d486d4f291dea97422828a114a48806c6f86d10433a3a1e25871b9e00fa7f35cb4b60d0b50e8c652c5bad9261709d01 [2, 5, 11] = true) := chain cert_219 (by decide +kernel)
private noncomputable def cert_221 : PLift (checkIrred 221 4231 13 0xbe12a128ed5968f101580ddcd2ffb52a1900b1ada10450ae601887c605a9c5e3895a196a41a0c885c36202b0c82bff75bad889b8d2b0fe40ade967b9442b7b8d8233278b0700eb23a94dcae41320a61329067d1746ab6fea5dc240e207409e150e4c0c20c38183226ac73314acb7edf252c2100c3462282522d844cc8c3c880d08c0fee3b8a06015c83b770a5d5596766599129484c56b788aee99d08535b2077a0d679d5a5045572c9a4674b31d758c855743a9dcf2d7c6ce21b94343bf42ea548b5ede23098a398ab02a28337a16fce4b73e1b18c2a3ad33b979d7541363d20aa875c5403db9ec928286e5c01238812037719b131f466551c2040d5846cb2b2267998a4254130af878a5ce22b824560ec4a3859550824d857bcbc7d3803f80f02dd51db0274a998e872e1c04fc1b1886304b47cbbcd7d6cc213015bc23e5f06b3a9a45584920eeb6595a2b4073c4065d281ef569371d66048363d08984f02a732f86ec5ea2ef [13, 17] = true) := chain cert_220 (by decide +kernel)
private noncomputable def cert_222 : PLift (checkIrred 222 1249 11 0x23a8986a43f5ac21a1fe3100347714efe8ff35a6d840a6e2258868e85034d3585a88e9d187e1f132ba8804c3a4e2533301da5d42353e9587c3512d603dd6afb038140e7c2183e270e7af66b2c2dabc91164cc4a881f0d86f97210b6eae7112951816004531a53f2fd9df018936121c40188ab008d64d500c21d43ba18788ed3a25613a7720fa8622d14d191d37b8d4cfc3100281bdc58f481437a0bc72990780338c544af0c109480eb0a41a29468acac7f9865d83b0768cd92f2f14e17982e089bb8a794494c66b474470be6c3d88744142f166040789781a23ba2e03f3eb214921a4c4560a7b00e0895250ece4cce527081444de5628066385b774ed9d43a439c80d85a051d71a0484454c278dd22803e481cc819b0aae65a19ad4eeaa1bfbcc8eeca0d64aa0048c8f4ac91b276e5f413 [2, 3, 37] = true) := chain cert_221 (by decide +kernel)
private noncomputable def cert_223 : PLift (checkIrred 223 367 9 0xdd4c1d1b1b4d3411453077199d37d362b00b6d1b2965b95a9028ca74e47e4ccfab9414056848240d9ac5232b62e5d2e290316863473940eb2043ac94d310733c14694f35dbb5e6a320c0b6850d596d65d98a455e7f4e9164323ceda33f8681dcc0b888c558e77240a0a76935ae7956a8d6c800896a410320125aecd38549a4ad6086d367c05433c8e1394b111a95833d850f484cb4526c23b1c566672188197536285cfd568ea60e4c80535e276d38370963c9ca1ec7129b84026910917d0b1ead20880f83914626cc31c9810ac2ec9e2663381316f1634caa42904e8fce66492a4cf054894a4bd378dc0ad6070b2542455b21e0fabe56020f020 [223] = true) := chain cert_222 (by decide +kernel)
private noncomputable def cert_224 : PLift (checkIrred 224 661 10 0x7da195f2621c8d0520cf15594778a04dd728524f5c89a42503650c05dc96611db5b8d92210b701418265e8ccc7a15709a637885fe7642415dc9599b22e536550fe00e5343e7b96493004d540a383b0a53c607230a6018943bc227fd336887e1448b9d8cd9dcc547da65989f60cc4398ab0a1f986887510548a4d454d97841c92a63307578035625518aa4d3792c3357c005d0851f5471ce5395a36a44bb4820c87486525cc8364731cc52981c02808665e06d6187a9a9a182408dca4787186a5f351f23688b1c42e135b65a105a441e8640b7adb79f23d72d3836a51249bc09d248e859001605114d9fc6188df709d1a36640921203b90e1152a910922fc9b3952613a12130754801b479315de908c442651616b571194d5 [2, 7] = true) := chain cert_223 (by decide +kernel)
private noncomputable def cert_225 : PLift (checkIrred 225 13 4 0xc61cc6b30551a7905311c87c20b9337544655c245220500382c5b92c50363a80b2aba3223cb900904a8a6abb39c5aa08bb68c42cbcbc6221a5aa71569bc05ab80c770c8b46542193a32737228818a486878204035b12a7315090970a284c83273aa15361c48690899a43a63566a551851 [3, 5] = true) := chain cert_224 (by decide +kernel)
private noncomputable def cert_226 : PLift (checkIrred 226 727 10 0xa92be000b2b1c04650e4662606eaab911841bd7baf0022900a2117e396072e9df1141516c519090c8814c9b4349950daf5de829f93bcb29cdee03e09a859f74606a753332dfc011dc9dd1a972d1b062378a0aa2516154729f18484c013f1a976ed23b11f15a680ce58b080033dd65a16127ea82e5483e9655a58766ab7064335c16c96cb8a99d06b975791e74c2872ea515e51f17a6f6653358452311924f26d8989441e2c9b96e0d09e3ca82a104cae81813c5818005a7aa596c6d67dc077e893c9d198ddab00de59c456ec8e8c2c85fa935e24b9499a8044a62df09565e504c753d79590aa1cc934d8373d06d37107ac4194f0343b54032ed1778b428cc90ddf7abea67106046c127984f610f799d921e5004fab72f0c10907e [2, 113] = true) := chain cert_225 (by decide +kernel)
private noncomputable def cert_227 : PLift (checkIrred 227 293 9 0x2a95e201f3892c3684845deec09296149878094e0b41e0085ead1a90a1e8a30c7412ac62a75b0a16cb68b10318bee0a212ea14401d53a19eab26cb70dcb751a39824355b880307501b4825e1e3243b0317159b80c473e482282548cbcf0570b856ab3d8e12501010143acc84851984a6401c6ea8278b564883bb445e2e242bc02f77b3e5b08d2d850a30c3c851bcfb73c25883368964b4982c42d7ef9889700ccf04038c471291e93e536f22e04a61b410f4d20498405058235e3a3d6f45c945f6f8fc369f872d15c0356948da353da7592525ea54fe3945a6de11c2a10da8fd48b31760412bd0700c11121143a5b2742ad81e261ce1546a04b80f649e57cd3 [227] = true) := chain cert_226 (by decide +kernel)
private noncomputable def cert_228 : PLift (checkIrred 228 1109 11 0x36509220b1b672518efa11638104252c8748ca4260b64d85c444aeb4351093ab6a074749789c3552c501080e2fcde93c201726d8ccaaee662dd97688c7d4a0d9095f2021acb52d45d695c5326555ca35fa2b429c4a49b3787b89b4fe89118f0d5d4a3441a01c931fd74c8c08daec12a8bd742992944a84106b59a5f075142028ef96fbb281652624a15802b7d7c3282a69604d0041365b5cc40a860cb4060b812c9f43e391534ec85945333c250e5b3328a189b691c612ff8d890b06abd91599e79e50504bdc64ea447ebcf3bc690589aa2ae5a11c06d15e0d1af2c381e1f8a342f19ec1c7b00c2961e9794307e0f415411f486c88e31de872160d2a0408641cc281f4bc9c1a212a650f00edb6b07109179b17104fe8ffbe6102515232b50f4d80c7b1b1a4f15ccaa528e460a8bfe20a4b4223847443319fa85 [2, 3, 19] = true) := chain cert_227 (by decide +kernel)
private noncomputable def cert_229 : PLift (checkIrred 229 67 7 0x352069b312809c320078f1432e59164e242858305d350abc6922ee549c5028db10a01f337c3c6975865dbe3ee598212408bc541169e7ad1c2330314c012999884c5c20a5a684b4587022f767dfbe1224708005d4115cdd31f8458c9d5408abd02701033e7603708fdf1b26e0bab20ad9075889722570518f4091bb968a100c0e0d6b06204c0c0645234529813076b5c1c1a9d40784044886a08c0b5250d050e951a53ee53146850b8e142ceb9146571f56bd0b97ec572122746ae14a45a46475c1468a841284d04bf [229] = true) := chain cert_228 (by decide +kernel)
private noncomputable def cert_230 : PLift (checkIrred 230 461 9 0x24227981251591a05cda77d43b6adb97cda5358a2a3f1cf88a13b1db0f3b6d2a8052ae434eb9a0e8161b39cd294f820b9921eb711aad5618216fa4f363ce6ed5911c4a60340c05738221b052f6c9a2edbc75238f3b3831e37e037a036002efaf9dd018d84cbbd9a5598a3324d283bd67036165724748b917e3107a93522ee549b26ae7e8224a95eb36dce5754c4056d8ba4b00270cccba1463828605a4f37c6b0829fc5ae4bae028f782e23e713cd1b45561f42d192979bdf90e46cf0a397473f25188879806bce6c6b769aa6932a9ac9d608c71261344b52a5c9a33739be408b32e6ddd27a5fa30b864aeeb5738d2b4056444be5666b392467bbe8c0208e30738a57 [2, 5, 23] = true) := chain cert_229 (by decide +kernel)
private noncomputable def cert_231 : PLift (checkIrred 231 631 10 0x5e2a5bd8901f08c2f5f2731a02e67da17fe61510a7480759787e25d682c59c481418a60d2f876981ef3e87676ca475d5f7b8da3ce0e7724355ca208495044127164e35d7621c9d018a41c8cb9d188781373612f97de9764cb9960a28c2b0d423531808f216645f85c04f239167613f9997b5712991d6352a48330b41ae2301c7f830805f45d1ad83339282b5ed384672a18e8f23b7345c1e26d4c2105ec284d9b7960f2158ae66dd43dc8e334f79495e7b0bc286664064b4bc3d5f9fe07811365095d89e116643a8f924e71529b2388ed990a3660b7534e07b07f1a4cf7f9e05f0c63b86e668e27c5c083cfe784828a07c5324d6489e17945668414495c201705fd1b2a1b2479928616f64825300058d08c8900a8b16807cfa958189c49825a69 [3, 7, 11] = true) := chain cert_230 (by decide +kernel)
private noncomputable def cert_232 : PLift (checkIrred 232 101 7 0x3a0eac96afa68ac956f8d74d07cc635148e405573e92f1c3419246be740ded33b48cb7bf6aa36185eb184b531d1436f12d456d4c152713880418dda88da1a172cdc96219041bac2aa321ca6515aaa8e07696a350b7913df50d08c4155eb5d860a6a6254c9163b8d9c79052416994dcdfc6b249ab50042caef1ba7171269130a23a0a209f36407e4143a16e53869c43b02b64c8be42c4e62442dc54a4c13baa0194c2d181d06e45092415bd3ab6a12316d4ed984668163b755dabb381339ee312b7ef40367aa12d89a4e1a8 [2, 29] = true) := chain cert_231 (by decide +kernel)
private noncomputable def cert_233 : PLift (checkIrred 233 3833 12 0x401a8dc49ef398325eb40e5014082a89887e9304d09bb7afbf7736badca73f8411a8a81eb25e9f96189bcf01b31345b89362116769f315a54e194abf941c54821c7acd724fca771ee95b01da2b3d3543e054735391b75abfa8278be99856151e24e8c4341a92dc0ba4b08459ab95ac797930ce2790a5d069b71cdfb04749469b42b1a61f74529049511f6a70e4018acbe3cc622b3d8ae19bfe62fdedd805be3ec24ac90a320d0c4b6aac21eda55d92e02e0e306db33ac38402b8b2f5a28a414389a1862b68cedb8c03d75d35db306587c6d66bdd6ec2b2b172bc906022222c94742671049e4a0b6bca085fbcf95a124f4ab6129de73199e7f2ae4d3c2ff6f3d7d8056eb9d18b970897f0ef6aad20b70d30ccf8556a5468c7a30ea34cf1503b160d72538e8296776dead0cacb01bec01369177edc4c2fe476d3e2736399292eec57d800dc1e15d50e155fe706b4cd9ebfaedb8ea357660d85d6eafc06880 [233] = true) := chain cert_232 (by decide +kernel)
private noncomputable def cert_234 : PLift (checkIrred 234 2087 12 0x2d30c601d28305963362828d7030bc2c90d976265966558938829b64964c6df18e57746626f1723d849b08a7174b94cb05954311b0ed7bd7a30543ab4a52f38154e268a7b44e906a75b3484df1036a84a441b3a46e263562d7280cb3294a124442c5f025963b4ab28a0b30cb8004e051f5a52261231b65563b10b361c4054b02ba0eb6b358718a4196cf1e928a47c01a7d564173d2402a24f02a762a6bc63d6c13997834235e331b3520f22fa3403220ff3197b61f55fa3dc4872c233c64576a24f7e908c00a7582091f74fd3330ff4b926122b11169536834781635124e4e463e7bf3e226648c2bf2f717359034370b3b42d06b257707128736f32c0da24164f4c35538041fb81875f57c03b5682856b96984f158232a0043fb34410e6952752070314871725185f225682155d10c2c57234af7812763df0385cf6b93e238e3ae2532f64a151d03c09d7ba5601146396216f85523d381c6fc78956153d290 [2, 3, 13] = true) := chain cert_233 (by decide +kernel)
private noncomputable def cert_235 : PLift (checkIrred 235 2711 12 0x24976e23aa3d4a68fd647279521a853d04f60a44240d28075192d38170ca0ff7375e54ae9573c710777749b1a15bf3577ed1839aa25346e36d61773f33a81808e10201291b40e8933ba1a90073f48a8a683198c439f32513e8bc842a8b2984785f82e594e4574ad79b7a774d5c872901d12c40742f6b91246514714561782c74151712c1a41430953a26a95576427a2e6784c59fb22d7230542da9f526590240454f32ca4d6734d83348194a29490526c24fb5d102f78374c82a5324f720ea758aa4328755099281f219490f7739fa879a0a49e1443a15b32e0307194a875093f07fa4dc2338015309f47f840f1119da88e9554629421bd0eda3817452867740208686d9e29a678d3bf7784f84489a33f57f61e80926d8a464fa9d88891e590e0b85588403dd0ec50b4795af9b12cd4bb7e327592592081768f8ada419b20d626800f27d31f78e0151a27f00f161f23390600ea7d7893b7522a094751bb87e607 [5, 47] = true) := chain cert_234 (by decide +kernel)
private noncomputable def cert_236 : PLift (checkIrred 236 53 6 0x630842b8450e90a70a2a4d0796a6e980c82fa23d10cf19022da5f2986d0dab30e9089a9f90789408710d3a4827ad77f4adad1c2604c140429fa615cd9b0b580e244b773bec1831f25aa1240690087b4510a4b6eac61382ad84cc3d38de113b1c52b382a4db5d8b4b415a7ce51c6a73b6712dc8c1e85c8320c22813700c113452a26d60992266e469576a1e64953e9c00508c2d84f6c645479e1a4d252524a580f356890caca8876cac1b44770232ab03db [2, 59] = true) := chain cert_235 (by decide +kernel)
private noncomputable def cert_237 : PLift (checkIrred 237 1223 11 0x9850a5f658a4329c604d10f0648d589d8bc08ad163aa958c488df800b1c049dda3227ca286018d41201a97f3dc6c227df83d81eabc9ca0fa1d8ee07632176e640c39f249aa10273673bea905d0471886f44897d0e0ec6228304da8f53eb05144a64f81ea3480294104a42e470a8aec2c2fb5812b01e89265da3b046a019c9750fe959e828c3dea2de0c0d7901415c0898cab19344938e8a910fbe33306e9be1650c6ae93c1f142ce41d2a516b25adadafd24c0023c3890981d9a4808052d39069e27d0ea561b7067ef9639ca22b2169bdb4d61c69e12c4d0d8ab11f9d389a82977c8d96b209868d46dca98b68510e667c57a9a44a0a6053c63f87e0310304cc11038255418c89d7bfc76cff87f1c041a5bdf2bb36fea29578a18582f6094555c8a3de2af52d8268a3ba266cd2c9e44c1f85e1540c898c835bbc554cea3d519ae1583216d9d4 [3, 79] = true) := chain cert_236 (by decide +kernel)
private noncomputable def cert_238 : PLift (checkIrred 238 23 5 0x216989f491c61990a29540aaa9431013383005ab0146b04d8bcb640d8f4d5e6534b0332839b560a556732a479088d1a4e08a966402a31d696939d554249348b48c1c31310163de939e6a03e868b5802b51348a8fa51e65848b53d47302286c4f1595ec755e25d4851526a34d8603666625049cde454e00755514d44894a691a0e57394e3bda9abcc58d6b31d66e61e455b406044a3 [2, 7, 17] = true) := chain cert_237 (by decide +kernel)
private noncomputable def cert_239 : PLift (checkIrred 239 3 2 0x2a825a98195012852696406965a82a609610548069080689698065628a606564180a90560960960969a10482a426065960656289a2a484a98245041a [239] = true) := chain cert_238 (by decide +kernel)
private noncomputable def cert_240 : PLift (checkIrred 240 1301 11 0x6c7346604d67913b55b8ec23e0b57f4092885ecd8b7c292a45862cf81e441ae50441e2d5844586167e00ca6c38c12a6f87b1631d85cbfb4073a0fb99d58e48cf9cc8790238cc51404633dda9bf7e33248e277285120c598d530b41143ec7489aa689ea9fe220339536e4fc08139d5ca13d172882e4f30bb3d3535180fcbf46961006d41e14829c90b8d21a1500d4e65c85c908a5b792120cb2cd1a11f58e30c2347b8c4af24b6af0af2b18ca4998a93b03464da58f4360aa444acf16727413bd0410fcd7c4349b2e61c18843e62852d4038ac27a6084318b14d6c0b04211025d93c9de825153d15f93ec5bbd17b67493516a49b1b061c565b4e258744c59cf5c208385dcef8efc7b6fe2e97f83c47b201bfb9d38e570c7c3f92c55096a761f0b3c62b4c8381d59a8f85e232a702dc8dc3dc8a3303e5059979dc5e28f48eaf34f608a00be310c481cd226 [2, 3, 5] = true) := chain cert_239 (by decide +kernel)
private noncomputable def cert_241 : PLift (checkIrred 241 1709 11 0x29b5406047767f64b42a2f4988923a486db10f0654a93c81c10091ce8a1a4381d9c864288645d8bb3a826c0560e2f0b882ae6f36e1f5c24f375b23ab507fa2ae354d142584961210174293c8aca2a5486b40b81d1ccceeb96484f1531c0bcd77985925e0c71ea9078b488261d8e732540a6e02fb840e2e21d236dbc064e6bc6f1f422199e0086c1b65bac70f75d5280287fd291f3dfab6b810c42621e756ede8b27cb9220044c9deeab2722e8186884ddc26d9a4d7c10512b8c52a055b46f79222a7c54bc8aa20b51e4e845186ca8d31d6562bf28b1384fc1ead51060393c8c6ed1e8d9646e0f19f17e616e88e2ea6c25e1a3c1837764e858c86e5040db0638cb5c8daa9cb7542982de2f81bf2d175d07727008a81522588de24cd59e8475a82d37534fa6c77d1c6bcc2d54ee360a2b06955e84668378e24de40984265867b642959606d196d626802a314e [241] = true) := chain cert_240 (by decide +kernel)
private noncomputable def cert_242 : PLift (checkIrred 242 7573 13 0x32a4f3f9f3139c3679f16fc72e86753301519cad481070271178ec40359d5b6ec32216cfd0a4c4659264b48df3ba23e9f02eb547b0c193f1ba8a789a255e2af4439e292b85fd36c70c0090de2dce4ddc17a689dfae5826ce0dfd44e7e459cdf82e5da93c9a86be000d5dd4e541166ae402f14f0db0177dc41353845566f26e9330d2b0e3796d5dea5fa7c6825906d8d8f450d0d451d74b29792def0ac0d602531959eaa406788baab9416e0db1291ac8aa125ee02432678d683d84652430bb9c14957eb08962025dc7ea74776d8f92b640d6d418521622f739fb450c885732f3f886a7b7452abc1153021e6f78587bb16cc2edfadc384f4fa06e4138c75ac48238d85bd633e479e7983335740f73939ac80d4c80355bb8fd34cec4c08ee1ddfb3bf9ff3e1ed65c7b052525c50041f4f62473032eea9bd75d34032feb1ef199a975d3a5f72388c05539b3175b3f7cc01ad8556f8d86b0c15e48a984e5e949145cb204c40bd5d8ddac6b9aabbce9534f43e5e190ff05ab735cb4764651430bd49500ad644c0040178117c [2, 11] = true) := chain cert_241 (by decide +kernel)
private noncomputable def cert_243 : PLift (checkIrred 243 127 7 0x16e7243a8b8df7ee7f074b12611219d3fc744ba580842d50639b222ace1206b98fb271a0bb3f6134aa8d161bd7e71823bc3067f590ddcb9ad8f3a5876cdb259dd7fe92ec495b03a1c554cee19ae5c4e95e3807e4a76e13fc84e66a14330fa32674e8cb43e65bcde784e6d152e4f79e18e66f785fc8e75c8153a90008b8ecc4af6b67a71fb9a6d4e7c2b75938c8aa6453fba62ec109ebe88ab3d5d31a13b3f5c1d709e6f7f8f8caba5ee6b697f747394aa3fe23f6e50a5039852765c3dfccfbd448b1e89b1391359cf34e80b3d27af3e8791ab8fa74 [3] = true) := chain cert_242 (by decide +kernel)
private noncomputable def cert_244 : PLift (checkIrred 244 179 8 0x986f0e72499c710e9b189867b139261e271f2572947a0679b246a97a3362a0711a99576b819930117644832960023e49423b4a0d02022aad4b1f862008044d1f7c8473364105a2a7ab0d10a4639d1a4aaf51260b345ba0088e417b613757797c6501391e646517854792720528248f242e8f7e921b9b6d8a61719c0f3cb1816d312a7234375d630e95830d380b3e77510eab5d2e8a5f71181a3b5f0f240facaa0d5886975c08494a58703c2b7c8b68778f1d6a49220d78505b20336a865026533285a66d9d93733d302d5753b03e613f9e7fb266977e1b6a7974afb01a958dae89498d6c5f34470b5b5e2a6c26735e6b609b38a1 [2, 61] = true) := chain cert_243 (by decide +kernel)
private noncomputable def cert_245 : PLift (checkIrred 245 1223 11 0x3cb506c1c14266438658ec0d45a64e454348684f28efa5b2943e6252677faca452a378d21607e24a8b8711aa1d05b645d8213497c8790a0b33b0db9e52f932c860db0d16f0e1402abb5c42854032946259083b2a3acc21564863b11b020ba402a120514be6d4e1999c9285688dfc93432a0b02fac98201c1108456961a879b8631a5996da0f3c8ee8e63dc7a7000e191f53e3e05802b81b28e2d499210fba019435fd0025e27b4d8c10ed90e2471da12bd5624cbdc9afe338ad53db6b2e8871f633e75257d6582279a5cd10c09446e69bf9520c68dd858e00e8fcc3d0198e0e0de023027a96e0a09f00e5a095968806655b01a4002b665f9361eed34f13054f0b1a50114474dae2d8b077af861f0697bcf5c3749f63b1f9788f45323923ac8f4623a2593ed4fe1d08286197ae6cec814876179231415ce34cf24a066cdf5b3b1d42287c58b2110a9a82ea473a40fdc2c6e [5, 7] = true) := chain cert_244 (by decide +kernel)
private noncomputable def cert_246 : PLift (checkIrred 246 6323 13 0xdd0d9250223cdda62d16d54d5d88b3173f9816ded84337bb049944f7dc13cb4d586d1b37e3c72704e8e04f1e23433351d4cec84230c470c0eb55a7a43535670112b4547c467601e40cb55a00d4da322c86ab9d92a5eabc03bdd5e61328bd9b51ee629e11010ea79aebc35264c3a48f02a6b2a70d4aebc36f7a051b61da113705d6048dd6e5461b970e50cac77acedc6e9821376e29c9cc43840fb1c05d37e19b441012233fa836b4dceb479493dbf981835460dc46d511987483407cef906b23c788fde8c413100d0c60dd6303213cca6f4f240460fe48576e603794b02320af7529ae42ec8052f3bb501061ac9f81300ea1567c143b3dfa001406b4865d724731812426f193ba55d48250bd4e605e0b343ab86b4c59aa49474129bb4b15fb2ae585ab122b586829b40b31676b828a2c234586e5323cb9ee4240691ff9a8d2962c255ea4fc070886602cae13e14419e00a0ae462985093c69e0618d4c34c1470522a38e5a12a514af9bcb63b016dbb139a9c86fa9dc7cfce6192e2d67ada2006653ee363c3fe6aecd23a1087df74828 [2, 3, 41] = true) := chain cert_245 (by decide +kernel)
private noncomputable def cert_247 : PLift (checkIrred 247 1103 11 0xd58d60015e4ae9768be41c3912bb0e38862c9d8ed07ce8e21b5537e04441b73110bfd2daf5598c00503002dc951af98c2843d4730151cc7451fc2f81ee2e0dafa7323ecc22815b49b9bf3a857e0a8bf3318108a9960556360185585870aa042c94f3e026d861fd084664f6a3f28e8587b15108630207a4c05ab453d241561072088d522af9cd2ae5578165e802a0f4290ac3bc0a8b5c2d14600a34a2541a7f21552d0f16c9026138b17ca1adb4ab46ae1359eb7e4deb2591c490fad49c40f23d64dc1cae10cd0994387b6fafcc369f60546ad7043262e780de28321a7a5c03111a475cdaa47399080bbbcb7f8e2074acb1aca118e0b17bcd6413bfd586144f93ea7a6c2c392ea8749312a97d2ac54d65a3b67e01555a2044eb9042bc93de4ddf6a488264988f8c01a6afcb082b4a61f52d17283c51c9f2a3156234749044225791d21a646d189fac43864694c29a79a76c2aa1f [13, 19] = true) := chain cert_246 (by decide +kernel)
private noncomputable def cert_248 : PLift (checkIrred 248 3659 12 0x7231ea39529e598022902aa3c05c49a0058b0cfc45ad7894bbeca7cf519d6f55ce72ee01b2d7ac03fa5317b00488605ce2197a3f97382c1937d0663473e051b1f86b9d09885aa598536885bc90882d1b6e0381260f7722d2e110a7356bd9c71c89421a5ca8349d964a106e218a97972af3fbd8cdf79097732ee33c85d9f97958fc239c682cb6363e2b0ebb583a38a1685098fb09954c839317df1cd399dd5e728e477a6444c68d6b383d6626bbfd4fa16b970442558b14d5460544e31c4c872699a2e2300897dd333e74aae162744da84b6b9a243f20e24fb99bf34fdc490b3e0ac535e82c90bcaf55ea708b4cde9d59d4e2453d7dca72d5991ceca8df9ad7b0a2761c486929b8aa0f4e2804e507610b6062ea1360b1b8c93ad49a97a9d2dc87e3ad35c35b8c0c03e03fcbd85bf0426986c4a51a1119d48d1ef7d512079e8ef0172f84dfb7980b144225496c81321e4061ad1247010ed7fa239692bfd9d66f4ac9e5695e10ad67c190ce07dcab5b9df9f678c449 [2, 31] = true) := chain cert_247 (by decide +kernel)
private noncomputable def cert_249 : PLift (checkIrred 249 1427 11 0x49222512d681bf202c9de5d6e15841e7c485afe6758f16bac0b74190a65af4d1a4ba90050999f2aa84a6e9a9b76030d76bc3a51d53ae219b18d754a82962257214dcb5870046806478a63578b7424a56bf9fd8a2416fba4c3606b50e984d4a440c9dd32f5ad81b62355735e2643323831e5f502c00456d91a413130356a644775a505c78417a163bd404813e26c83948d3469a58c8c627527a9f8d735e9201f28b9071c8e716b752d1e8eb19ad9532b082586a91a180851f2a850b1c524b21a172833834e4739d77beec9d89f2874a4457b5351f46277cf4794b9c28bcf70307558c1926c62c8034239cf785dc985b4be24c88837822cd8cca236d5cc7377154b1413d8b8b916699aa754930837c9c3ea18a6f18522ca0453c7c2dc766c80547568de38bbe322bbe04bc95c892015d464d5429ec45d16e146780585ca3e25e2be8c2ec9852fbaeeb254c8362ed4e0fcd6ca3ca618cc07 [3, 83] = true) := chain cert_248 (by decide +kernel)
private noncomputable def cert_250 : PLift (checkIrred 250 1453 11 0x371c611d0e4c13e76b947dbf58c3106600ec8f8ba7fdb9c362f4ea4b5ade960e0e099cb8f0f2822a4b8933854d45e4384387ba127fa77a981b08e53e83a2c32e672ccf8e253b1148835730a91d9ed8c53d085bc585944a8e2bb004942a66c467433375a12f46948e9af93fa84c18fd484552a22bc1aa28b462a5848b287e43f27f51cab8710fa459676d1ced3e713a0994e190e8e608779ac1b09dc843101f4409b6a88354424592c21964e566a9e839ed2f6b226bcae0473c81cd3fb38215172d0b84af46511198e9612542b1b4ac72c12cc2f5dd15ccc25842c100a3bdaae2dfd32c3a5908fdc454d8b14199a15c708d865b0d82b86691f28768e699f194c16f5e1c3ab59ce6b16ec347eca689d9ed9835002119942cea1ac2427a60d1fb9774412c29d52f616ff1591a3924199d409f1940a50f85588c251c64c16af694c396b80623d784a859aeb83fda364f511cb56f76abe93aaec [2, 5] = true) := chain cert_249 (by decide +kernel)
private noncomputable def cert_251 : PLift (checkIrred 251 443 9 0x4facc5b611deda6acd1775f6b53801f48b6e21db3371b8d69e72466bc859659804ba8a46066bf95291b856544257660d07019a59501fb5d9546d43d07b5a5295b73473e36e499a6f03881096c35ed54b7b1fcf3207892d2929ad8de5e76aa84e5b1e5f8bae49e25af964889db5d702f94986e8d2431421acf9ba676aab203159f7f3da360b85ce82e619e3b1359d8b9fbc2b2a78c90dbca0481d024033a622e68f9e27e6ca9b86444686c48eb3d189dd0ead7880b4840bd27601badf8f30f50f20598851185f52a00b00e6094b2c4820c2633d0d25decb9296982117292078663e3de3d35bb17662ad6c8d457052c6211cf593d3a05a8092115c6cd4caa2b1541eb36eed4bc67703e476c5fc233d39add3c973b43d99544a8e47f [251] = true) := chain cert_250 (by decide +kernel)
private noncomputable def cert_252 : PLift (checkIrred 252 1619 11 0x42c714bfd04b1a7265cccf5e12613accdc211a67a1175b4b755bbb67935d1a7c449e15f94e5c510a72cf5de987ae421d020a9f3e1d2470c2cf683b64e7c6afd4bcd494e6acc10789572c20937b7217863fd0046b5f8c15b10faddd7fd105fb10e1f031772292ab0aaa9713869e4c9eea70d9abaa94d62b6008c171902dd97038f7dbf2116ff41316be88634c1a9d2d284a6aa126bb313a21092a92d1cc1963d6acae6b7480b552114c0d195adeb1059f77b73008a7b448006f84cb91ce5925d049bc68d6f23b896e068e4ff882a4ad72c6a343569f4927fb80b1b0bc3b3364130920e6a42f7832052522f350a5e1600a74aeaf368ca82e7ba8fc401c2320c036b21b5b5a56ca6cb642d1c8c1ae1b56bed1524d6e52349aa949f4afec78854c17767b3b776a4c6c9de18a8491a8bcf5b669d8e9afc86225d2193b88ef9185be92771c2284766553a2718c4387989f1df3f6e95625bf5e064a9a0f8 [2, 3, 7] = true) := chain cert_251 (by decide +kernel)
private noncomputable def cert_253 : PLift (checkIrred 253 59 6 0x91b6de6ddb926b724f417565b5b7eb39988328f525900d0395dae2a853377d39d95e1dd9620d146f6666e0b905a89d924e89131baa8b00cc7815a8b0d6a6f8c7848c765667b4961cc4ad60337ba8953431604130af05ed213b0b111bb02c78c9dd2ceab6940d76c7279e161dd2919c632144a0d3c97c865be06d346b92d2637a9bae2ce25d01299320f5c80214113129d69ca2952d8867280fbad05992dc89b96dc672e4d99db29a89deaa1c101796c5ee0d8c1fca1026b5e0dbd39bb5 [11, 23] = true) := chain cert_252 (by decide +kernel)
private noncomputable def cert_254 : PLift (checkIrred 254 281 9 0xf46c1cbd9c64e2e3c99c441029e0e6776368e8fc79b4cd09c199194e22831d9000e8507104dd51075b0a213a113ccf4db84b66485a2d9c81591ac6a17408202e6912154b8d936aecb2d213b21f2df16ae1060e57414123d21240e6cf21bedd2236216de0ef2218c9c2b3342886f186bb1d437368204e025d0edd6195c3b52cbf1894888f04b0f4264b43b2da2f05a320d50070aacb88f622bcb28553305125c083a0aea67d1359cee5039c7cd700394de525d01d650668bcc74c958869f2d73e1dcd8d30b971c3161b97422e9498fdaa831c3651eee8c3b05c1c3e96c50290e268f094250c9b6df58a0508d21715228c9462b8c4470b418e60d20a9184d70526956d60bbc1529609ba48cab1d44cccbb3c450f4422498c211077380f102 [2, 127] = true) := chain cert_253 (by decide +kernel)
private noncomputable def cert_255 : PLift (checkIrred 255 3541 12 0x9f9d5e3552f761e98fdb57678e9bab57212f003dd26f338917c3b1bc487900a09f2ad852551776932128c3d665d712fcaff21411212b9a66f9b4527cafb6dc7c202818139d19c9a845578f536447d57d5cc7d4159a7aa263f199bbeb8dd358b89b3cf1bc5b8daf64bec9f55ebefd7769354bc2c342140a955be1a7c5ca6546a860af55fdb0aa288601517f6301136a8405b474ae2959ab9cad8a51eca0c8865ac583920af4217ba192a02ea3c7a0aced7ec290e2b2938446d4163335ba2d49997049195f196219a0f579d90b5766575cac3651b1270e51851b037e77f2282f6d022dc904a410a176d4445ccca3a100383501294013c817cafc3b193ed7a80618900b0de03b59779fd6024b23f5b99b0b68b8f864a8240ec42292b9bc191d500ed92d9c3468ae1007d87378f014083ab2fceab433c65bea9393d11f9bc61628ba7791510f9cdb42d5369b5b30749d79fc5276e5587cbf680555c56d14b322a8071d5646160c64f7419ec6ea98b021bc64a42d273c2c06db3bfd735303ecc8a [3, 5, 17] = true) := chain cert_254 (by decide +kernel)
private noncomputable def cert_256 : PLift (checkIrred 256 23 5 0x8d404908894acb06a00f3448c134f631dd25aa40944d013074202009bcae62cf238914ab5b191dc702d01aa9311c91585696491d4711ec538f08d96c444819142a3b0ae8213505ac51b40b7c4ca491cb5b536134401b8ed89aca2b42793e062ce460a62a1586b219b5accb4386908896371e6f254af19507954b17aa254cd0f798eeb49f6b3acda1e3605909805e601e143cab00244905872489b56d20523884 [2] = true) := chain cert_255 (by decide +kernel)
private noncomputable def cert_257 : PLift (checkIrred 257 1607 11 0x39274a88c20229b4eb760205a48a3c864d1f7c2f71c6b4324323c30d4cb82f0a59bbbc2461f07524c855a5503f726420452803bd83640d8a038a95d3a636440a2055abf82ef152ae2bc79345fb2f30ba894da4167848f5141324114f2eec4185059255202167126805a8268301eaabaac82e6738f75957e2370b78a504421c9da7765e5c067c2ea34e6cb9388f5ed1c8512697dc1a746e837c168463006e8ae3570c81fcbb1209da662eb4ed2d04384d9f6068fe26da346f49c1300a5444d88db304a8737cc251c666bb402a4795d39da34484230a54c000190246c03cb4bb6e845a5ab05791378d00d89c64ea311b2766b14860da9a313c0999b86ceb4fd7ccc70ba9ee97696c0db4fc3b5bdbb93e3852defac97bb82aa9ec52096cfad3135844fea14c97bb0afcbea6f05e059c456c48370032d7e4b2f2e1adcc9124e4b5cc60c4806f14d274f005f9632098b5c3489b56cc15fee15516e1a303e7b2a27920872 [257] = true) := chain cert_256 (by decide +kernel)
private noncomputable def cert_258 : PLift (checkIrred 258 953 10 0x5ddde3cd84946c2a432856421a104dcca80d0b423ee9b012e09534ddb477c242808b848b83695dc5545f5ef99c471b3f5facc155a08b8d4623cff00d3b08b1fb25146c4d9f69826407ec8daed86a2e2b28b9086ae46015362eb81db2b5ea390028914b2a9191de327b304629c78af9c332cb3151c4a9dfc746e76f459ac821acd07c1b0e300d59db2e4967a84b9e2c0249935d33aee899184911b8a74a656ac9fecbe80c4a57826d025230430c237d6d87ab3a801664868de0689cd9e1f65c38a9da57b2c839b671049832457c9faf3be7a07de74dae5bb9d0656b3b50aba20c4908f634474dd057c8af3018bab5ee03057b868bc7879e52b033312b115925e1f577d73270c977abe08e1cb69c41186996317946d1c82a41525edb27e0570da619741d87b640846601a1c3e87ab29c8d24e2ee1144340166abc293f463a82c328104 [2, 3, 43] = true) := chain cert_257 (by decide +kernel)
private noncomputable def cert_259 : PLift (checkIrred 259 5303 13 0x1bb580f313270c2180fabc769a2ad071c033918a735834f3930b852183022b7e5a1787ff1910bc90b11907dd7388e29cf070e9c7ad41eb12af11dbf461234056c844cc7ab12c6c8a2099d29e9622a978fd281b81797b5f6e91394a219e2632bf42806c8143227a18c36c74e7bc518c0cdb5cedc3d88ac181d15f97098a84af29e386ad5c71ce508da2f34ad05cf6688d01a0ac2b01683f9e7a48b725d1727b02c68a737880beb0b44f43821aa83d925939decef371d52331c4024401acd1ca4efd740ea011f269432c610f52500a926f8ea4790b0255e3f90f70ffa06f1f727b10af31f1f519341dc5bb3c968072227d69710cdcc9803cb89c15ca5c86231cc5d66d78d8a45186c7ea71437f90327450828968e7e80a032cca4b9ceec5a2389107af7e75b0a0c9c2b77284987085a4113c4986e48131575b480d9ac6eb47f304c66c85b323b3b1650f1d0a1b4b55404678e4d1dc4ec46269dbdad1b020984e312c1408ffa35872d99a364534870e60f1d135931294d12e184ea1fdc26043623cc954e478a88586c1730a932f490c1d532f40d38f727781b096cbaa539ed5422c455a2d644d [7, 37] = true) := chain cert_258 (by decide +kernel)
private noncomputable def cert_260 : PLift (checkIrred 260 3079 12 0x920a855708d389a0c397a53e0543d944329ba2f79e2a10a74d42570287bc55a10cb6bb2e1e000568e4129074e685964e71046412450f576a5d6db11215399dbb82f225886e35a32d6a850fb6f99d2364f7a6640455ba8130a5ab07308a5289bc7d45c71d98105bfa4d6a3a290d26e16511f0baf7d541d6ac9028c510e4a92377e32754edbb0083048b278e826811d88073d7e53ff4647b14f6ad483e26368e34d8a412c4fba496672e580a4b06777684c146c3a5b1937c4017430db1f777169986d6cd6e41db1c21ad378babab28a99539d896895b1d325236498134ab351f51852417d72a13cb6023875cb22c1aeb350ac2ef4a317680e29606a8973f777a25738253ba5ea421e4581aeb48a08d4e99e4bb83876623dc26d6ad3528ca6aa59304c69bb4b88636e0394e24e03c77373b9a5c54abe028f2f90b19021d903e0329fb1810fd5ed9d48b83e570e7ab9ca437023bd43d5b461727f15076af3849fd856344ae75611b0252a604fbb3e834a2b10b6c826c6fe7205faa8b16368645473b87c58650d6c2 [2, 5, 13] = true) := chain cert_259 (by decide +kernel)
private noncomputable def cert_261 : PLift (checkIrred 261 6911 13 0x15296988f270539b1d2657a511af10566983d28b67f117c5056ec2e7867874c0ee63ac5c13228402361608cc686e6111e83cbee5a0426b42a692aa9d3ccb5f4a70a4957c29c9634949c83261848f2b5755dc33d2cc0613cf3a19f082378c401b8c88ff22ce50289382801f62a4af52dac04cc6aa640598d2547d8a5871f169eb9c6ca5de8f8b2f8b38c84919a466e8addf63e94330b859caf6d5654982b636c2f3a9461277dfce870b50a6642c52c4fc9d7d3b84aa55f572bd73043200a8bc0b02deb5321e8c8a63d64cf1e3b2a088b0a654ccc886f4e14eb5e541ea856bdb817c9c1906d5f6fde8c0344fa58a90e659525ac4b6a60cc53584a1e3bf1eb807f53700d90be8fd46fc796f14f0a3ca00fcf6c666a34254b5e4edb98fc716af02f180006da2262355b0cf431026e0486d431e72b67aa3ad2c886e7a7808405a4b582844abc4c476f2273aba0a2056e7eb4dc1e714cb589d72c2ed10ed60d5f941a6316d9105e5eee0749159a32e543a6dbd6ee1b19f2b3836b4128fb3b7ec3b18d8c4868b3b5d74027210a268b5cb14d632249a0bcdfb50d21d0858292d6f29a2cb8ff5a3fd1f2030e5f [3, 29] = true) := chain cert_260 (by decide +kernel)
private noncomputable def cert_262 : PLift (checkIrred 262 349 9 0x1bb30694e0e21c6329600e27527464fba5486b0692d05dae6a853dce8e16803aa062354b0348c4518c415b1b28e00a12723dea332e4e06e834355dded67699e5cc901ced4aa2630dc284878b396d272a5107703031f81cac8123992583892522a768b10cb273327e7b09731c23861473ed96a303d210a56713adc32f82261c7231ba75372b3d1042f3b7116d24ae0c81523071c8a8792c20b661c298ba6452ae745340636a023c82cf1d96e3910368ed742213840da32a7c09d4369c0bc9d4c122899ebd6814548eb5a3003c9a8a9e84806762651b4470ae6ac30349ea0a0f5b88cc273785322b4c93cdc42ab930358f243b4bc44e62ac2d545ba0c487cc5391d13c2a9f1950e7b55968ee548135194f31e00e90cc978368efa0f21e392d6323666f91628dee33 [2, 131] = true) := chain cert_261 (by decide +kernel)
private noncomputable def cert_263 : PLift (checkIrred 263 2081 12 0x31e5974a43002212264c52215335e17690ad2b85cd5d842d5db1d63ed3b42dc77319162479e54c59905f4871e31973f044a34d1f303c2861de4263d335671553c78780547b5ff58213f0e24e67761317c713e0d543a32b7410bb76d81b5986f369105824878b7c303f1321d915142e4f11d831b0f10467883ce4e86b30dc49d29763545852600014875a3176cd73f05116c7a41c531e4567ba7e66f63d445e0764ce15c02310166a05577d74f1a37e839922310f00a74921765102535c28e0907b445d6c62236763585910fd7265be6456e85c53a54c548e4780836e23e95cc4b603a0524056455960ca42a33c10677819502111e5ec2910876201785e21890da10016a6bf3dc35c39c43328064039152d65570538e6a438c35235625d14020848c2ee3f50274cf37f1ec53a75c6a833521b3532043482e06852390a03f056546428d7b77e451a06c7d943c41f33371f0e51604574744035e20243217810bc6ea2be05d07e5a50311c80892146a04d849e3f57b809929637945759d24926c0ec0fe31536c3647204e12d9 [263] = true) := chain cert_262 (by decide +kernel)
private noncomputable def cert_264 : PLift (checkIrred 264 2179 12 0x64981e64c0a21200d821346026a0ac10b1d51c882811a0811d83ac1db5712774b365b6a27f98360a02f20c90077263a05f355c4f75f93db6a22650492b64123dc5e414363d7810230c535d73f4594197f53d92b773e7004804dd10776471304b1980ef7a72d22255fd50f86f4334a51e57327d60e081b4732bf8491927717fb5cf1444421594516894931182117846214277da74b0e53c46796660307830803c90092321826797e12710ae35439528c7e618919f0792d940b33343741d55e62217a4af4c11ca6d928e2ae68b1b323d4247442046458081ac86c5d847958d53400303a02574544b0a844a0b810a1172b086e32e7c67b377465a49c87a07e09a6194404ae1d663e1d23993a970a75904e7642007b82eb5a01d754b83f6ce3bb56368d09420819856a8525c80737577d34ca61a34313a1e21dc80a8716ef28076000c5d42121796795a21144e675128005674277156a4f617329a27f25b64e0f868e03a4063a21c35c10b57de8754636d05883074135cb6716096f325e4434126c38715756a96bf42a3731015c8 [2, 3, 11] = true) := chain cert_263 (by decide +kernel)
private noncomputable def cert_265 : PLift (checkIrred 265 1741 11 0x302c500e1b0057922cf449447ca9a3f083516ee6c84c546a1a8db1b2470acb570c6a28ceb39acd39828c69126bda9182911ba1709922ca525359a4a6c0ddcc97c1501b3c5c89a6048b598829769191824f224ca11aa244aacead9916a3acdf83a9ce3bb2018a9061ed129f571f519331cb421dc40fa837c516a29c0857db996c1521a5fe3c85c29d878900588f2cb5e47b712cd6a889d1e7a1bf2fcad59356c4bc30a368cd68a6455e0d710f2a0d2d66b121a648b4c91712e5ec61636b37426a3aee76b09df48cb67e4413f3f0861849cc49b008f2c0ddf3bd2e3e4bb309f61712de2bd8d794895ae646f1651ded1a4d003266bc1c96af7b5dd5afa101bbb5d9ab08043cade93ec8b7997339d5dda51d03d6e3a143a19a1c9458ba08feccad8a841ae2d9622c2b9cef20588f66c1ae4d939a7a06545a6f7680e9be22ee130bd88d7475484b1e038545a66472910df17c09467606f9db480af7431582666fa28bbfb1cd2d91800f5a953d092f1 [5, 53] = true) := chain cert_264 (by decide +kernel)
private noncomputable def cert_266 : PLift (checkIrred 266 223 8 0x88d8dd885db07489d7ddc492a9c5b39572a2770458c38d702e130474b91a587da7a469bd90459acc5e8ba9b83435346d6722071b1c6d0aa95a254d0b6e7bcf7d17ad211bcc0f2b61a9481c755fc6b5be93445b7a53012cbf204179298e8a3a6c56012283763f539c03da92bebda36c7748432c501350c7b820a99dc86b34cb19a53677969bb4670d4a9421a20287a31f0d2601c18a7e074fa1684a3f171ed42ea5047d30666cd325ca95cd1b638a83414aacbb49819e30c03a432d8444c85e234222b6410ca7616f09b21cd75abf199a45d7410cbdd6b42710b9bd2c7914bd0f1c9d326f92a4014aad13d536a4b7275b8fc941d685111d2ebd53dea96f336dd7a13e9b9c99c6cc945d98 [2, 7, 19] = true) := chain cert_265 (by decide +kernel)
private noncomputable def cert_267 : PLift (checkIrred 267 101 7 0x82ce071697ad94f18418ccd32b90491057e0a4b11cd9c202932e9f890ae890efef8db6eb19c2e4d4ce161c713a824f1a09917148eba803a6183afb08b25ca2b8129c969acf132c792bf8c503068862bc2a558cbb127296d90594927c5a8ae80d0caaf160d98a63441721c630e2aed7a00e15831854e3570ea1bad4573dc8ca7940a419d3745655f06b13221e79909305d55e6cb0a0b958c6df0486ac05646f3c5e810b19aa43d55255ee0873805dc55ceab1f2633fc684d3428125baa23861c907405054e68bfb146c5b87341e0956c2c380bc53e0eceb08ba5c2192f8a1220b3efc4b62ac9b9ad9b57 [3, 89] = true) := chain cert_266 (by decide +kernel)
private noncomputable def cert_268 : PLift (checkIrred 268 373 9 0x8ab25636a21ba2bc03171aa11685aa30eb13ab2a25cc17fd1ed126501f6d690a38ae165a815b1f521b42f9b100b146522e4b1af4ea3fb3a7160c350cc4ea8657add0d660726e2c0d19241650474a18b24d1c8f258677f2615afb242bd38167815c1e6c3f15ecb33629b2da42a253216414dcf07aee3e8c47a319eaadee4a3411edab9a9b42722f46952b4ad179f42a32588a6d2aa3d4e160a416a410628ad0e47b60b0b29aec54a51da01c1851e5e4d3657a4020532f5c82aa43a56cc411085cd6578311f70e2ac59ec70385b464af91539d5710a44d9c330fb6620ce91a648774ae818a62bb1bb9a0e0aa1d0c00db5802c070b3c16964a70ccce848b6d75a54cb3316961d04dbdcf134709426d89aa7c0d143dcb0f85e651526ed07f1e4386dabbb1c4677713220b106dca02aa [2, 67] = true) := chain cert_267 (by decide +kernel)
private noncomputable def cert_269 : PLift (checkIrred 269 463 9 0xbc26a943f23b55224728396a96af4050306f25c611eff233638956595aeb06b3ad44a6e90831aa6ad80c841357c6c239b7b435ab68b24729ee30d54bbef219791daf197adcbde450c9aa8d9310e4b8983b006f5896675b003987988b5b376e75728b4e470d60090c61dd675f4d0badce642cfe10e19cce340f946cf6cca782ae2121c1385ec52464d3714aa5500cede13b7b406e50314864922a0925b4a3322a6325bf490a5fd7d005662998c22c029822b66e6677588957db58bce2e75b5161b4202b5c610da19a228711897c23478296c9a270f6cd072c168f2b9e9433bc4867211f32c28a3cf989d8ae3fb583129490d2ce9eca282ca9971ac6e67e6d1ee28917e11cf747b15c8cda9b2526c03a653481e5027c2e02d2d6b0aad32a3bf65c350bb254caf0065db4bb815ae64e8 [269] = true) := chain cert_268 (by decide +kernel)
private noncomputable def cert_270 : PLift (checkIrred 270 193 8 0x639a7983889a68c085a38817178419211e1e1b979a9f5385b411993d44bf0d113d7e107a7032121f9612659e7b9f3909ba2c206f70620e41bb86a9073d18588d20882703914735064f5d4e646f4087163facba25349f286d91b89caa43423b0f080e1f113b2795544e025c18258f620b5940b1b52e6f528f5c212b581b04be5f1f4461988e2f03929d7ca4635d4c0d0428427b5100045549028844a574aa6a5358188925024416906b12508cbe18603e24ac1f2c089b404b7e5ba353b62fb01b7f9335859d6556742825076f0e85690f27bb3a03a71f9f7d0868aa101a460f167499485d2171797778a23ebd591d4246887793bdbd081f9f37578f58045cac6e84495b629dad9da0b2a5a37a6513 [2, 3, 5] = true) := chain cert_269 (by decide +kernel)
private noncomputable def cert_271 : PLift (checkIrred 271 2731 12 0x9c822c7a3a863929252be1d19cc4cd5811141cd23caa85251417bb11512e07e8d84fb9342a899b38812289f86957b1441e66e859258988b6ce5256dc2df83da4d5061d57d361e3510363c79bf1ba5c07854606f70ad04420b2668f01a00fe72b6194ce11363a7ca87d2667e08866c79b83fc7e88af2053ce8df88ba6d3631465ed7e065e5869833af1b90dd1238614032020c661c61b8939542062687e1a7e5543021c750b05298b64b0732c74ea5c20c822315e9912a2354a424581946f845b7cf8bc0b42f428454d07c4307ae94890898a3783aa1760684a86c901b9ab5345075a154d2a13bf4de4de91732b7649f67c522d6ed4340068855cb69010b861a27a0399e9919b464761c8d26d306d3ed9e37d074f768a7f8f48f2492958a898e745e4d301978912955f4df72f30241058327e7ca23a6002f518f86e4ec1a02041920400934e18e69352ce0eb2909082e05461c86cd30da3994c2d128079f6980255b541e385a910cb3f5a0b56574627699b5c36cb8289619a3a0463023f1c817a9982531615277744bc9fe22f78c26375e3d857da5101c [271] = true) := chain cert_270 (by decide +kernel)
private noncomputable def cert_272 : PLift (checkIrred 272 157 8 0x2924478a28588c874f852907426b4637714b6045262a5a3632900e74679391335a526783147d3d26242096464456548a771114147f88988e018349946d016c937730564b3c395d9a937372534e713a667d0b1241753b5a364f7960353b0b3a2288832f059978951f5a833f223d384d42612c5787951c463788749967376125271a9a623005339624999c249787756e555b36427c9a54888a6c54005724944254655014712a686b568f4d8e546f28471e7b09717d88625e0419742d73566c208c5c16563e37552b14843812511e57285a711a0a434f8262043e8c24566590788a3f625e620a0e426a2f2d381a4503626186841126412051350c1a316d28032d317283451c504727139a33224f56664976 [2, 17] = true) := chain cert_271 (by decide +kernel)
private noncomputable def cert_273 : PLift (checkIrred 273 3863 12 0x5a6d1f286b911aa2c705f34f9bab3bafcb714ef64ac1c79b2de00c753c3bc815b70e9799dbb074029e49c105e910877a317e0477454ee55b0d27bb6d21a3f48f7169c19f069e521ab0da82a00d888d0b1d617365c8680a655232848009e7dad4d88ac47c3ee9912d6fc22330b43cdf849472866440b8f78763b115199af9a06b4c399a5c5a9e8f1a727e439c1ed689de1da8b68d797ac372ef271bb5c4ebdbb6472087805ad7ea9404573274ed833bca60e2434fed58b33f0c1318506975d6006fe79e5da9a7c1364c1af9b3d3f9109c05aa4490a5afe8879aa4a7b47a5e6ee39a84f52b8d79c64d0ba898e49668a556b5903cc7aee239e359a983980dad2a0ccd6833c44d0a8c816d03bd1405f9115f1209619c0091bc3c86ae4978f3708c38a4e009734db767966970f4762a79dca80d0d17a77279d5e6a26d8e556579c518416fc4080e41cf13ac056a4cbfd5e20419787f39e378a7124a064772a119a4dc13bc55625422521b3003171a0b1512342b92b17a508dc072fc834346e047ae4826c5df7d779a65e72e8860fae1ddf6c46dc95b422fddcd38e12 [3, 7, 13] = true) := chain cert_272 (by decide +kernel)
private noncomputable def cert_274 : PLift (checkIrred 274 6199 13 0x27df5de33843a64327e97d43a8802492309a606db7d54071806c701c81992912e168c40e6b8d0c542e8fc420d75ef3b0a9061aa3d8f81e3a98812c20480ca884fd12e097d10b94f2e9f70916cadd1194a9b57f81e0ff63b6a4a8ee9e6369d54138d279ee7c4f326caf40243659b6768d0d960832d1e8e2da5110ce0ce951080dedbc26bc7edaf0a0e62b782418702290dc1dc0a547999fa0cd0aa859c13c70a8be22b8bbaf93339417001f60e13924e6dab2d95810d2cc7f1cd8f3d1561e454c6a45c76aed0bbac2ac66ce48071a0863e6be440920597960878b3d9cc31b6b4d0b55de306a628e862b2ad70ae570273311dcecc391015f96a875f1bf40c25c6824b318c3a11c2b7535ab60a5f3af144b83853aaaf4359a71332f222258cb045c61d9ebc8be05c08d515d735464c988bb590703a2dfaa43021aaa73a9ebc3f14d625ca18b3c0f9e1a2337af1410098355526f8a6408821ab8eebec7a37fd356c5c4305b18d740728d9c75cd378c3297f703c5fed7938421722fdb36ecb9531e52504e784178558bb25e4a32cf5ef976d22cd5f90c50d7d134c44d352186ac0ac4c2de82b910df6a9e14f01c44fa6d748ba632454670655739a26292973c4 [2, 137] = true) := chain cert_273 (by decide +kernel)
private noncomputable def cert_275 : PLift (checkIrred 275 773 10 0x4f266b43111d40cf05b94195d4db52dd54c3c5dcc2938272ca2f4b142ba8711c6100c5a70985f2b19ca18dc7e58ba4c7b1dd6c72de3af5db9f037aec5f57266489fe455fc371569aaac5b1a7816ea0b89a4c9920e95a2c9d62c0df584301020f4e8bc2f4c38f232179b6041cc0c8da1d1ba29ca478e199fe8a242b459e049a5d93a702a694307828ba2c15a80b5e27947ab05b69e5cdc3480603305e08d0485d6f8160207265990431a9004ba1549ec2bf8c95faaf45a34b44fb7d8de50c946fae366e599b81b6c88e81c520714c4a6e038491b75f826c248861249ab396dc892e454645d6d0476849c9e89118cb67ec41a304a721ba49ce56bcbf441bfb55fe9a6765fa008848a93a2496d1095e042ae354b6fb3fd0258efe3627c23a4ec091091d0125cb951895af41424529041dc65d0363cb54302c9c9b6958e737cf530a822c99c5e4cc51241af2a0082ed064c9754a33ceef2b912 [5, 11] = true) := chain cert_274 (by decide +kernel)
private noncomputable def cert_276 : PLift (checkIrred 276 607 10 0x6c069875aa735d37316c165707c57b8e4ea1e8bf3242d1d837519fe32dcb739a18f94d905374fa0d8351b1b9873aa257481a369fb43538360a91bc775d5f01cd37030f71f4d40d10b604ff65829628311ee21065ec1e5831e1f3151ec7320f804c81801a875bd5dc780b892024817a44c43639390fe0561a46ddc3e8ea2cd0f5264a429a713551279623d1e6056287a54637a069547770ca33cd2028e1e230f76b63969d9a575057f58b46ce653846919a2270e07c4cc51e3d12c213312418ce35ac6a5cd0e50dd46c509010d12a4470e94b35e234b5569125e30cb9809cf16a5666826578cc90065965243a62f8a9f90c17333da9690e06ad0d0b2563659f4fc585251a96a074ba2f5f996475291b8bc7dc1b27dbd6f55c76c021edc43e09d716027e9e32b20c88c756514b0388924cf54e0af6ca0d15c7a7320d0f86a0591d7a167135cc661aa148a57bd5e2125d5609a8a4b04745777214 [2, 3, 23] = true) := chain cert_275 (by decide +kernel)
private noncomputable def cert_277 : PLift (checkIrred 277 139 8 0x450d553d59734f7b69857c485382715c5e67720a350e051477585d5e4e1c34760d004f6c280b7b46633f613935817463003423146f8760892927584057781f4f7c081e395b6843412e55305e5a01620458283b5c091c181a126c8369852763267c891b0c877461596900697e3f000d034d08023c606e5d820d7f13750c3c8a5d1a0a810a0561328a7b417b0604084541701e410f3c056d7a4d6f820c748a581186860a38205a2d606c392b276509214e2010253c2d4d4f4c88804f0184733b202327353e473a361e077d0b0e6702490372003b333e266d7f207b6758371a684c635b6a604b306c02597116651d772a7d3f2a535576132d12871d3c2b584a7c381c1e79583b250e407f2a6752152f1e4b7d06771c53 [277] = true) := chain cert_276 (by decide +kernel)
private noncomputable def cert_278 : PLift (checkIrred 278 541 10 0x2a9a51d996761a32d6141409d8506533d0080c070d9523e4f93a96381d3f35cbd141322d5f6779ae3841030df508cd47644f6e48d1a8e852ca2684904d5d564da64e95f3b4ca6999843dd412cb58681c700e72c92a826074c9403784a2a54a7a9b7828a22c09d08153004700542b138eb27d530ae022595b81146344167d8352fa0f0bd49304fd79813501cd01c002d92f5bc7343cf824d32620365bce36d93d4dd8517ce7584a6604423f5b26d449724840a815310c7590e2755c93593f3a09379d556107d3f4ed56113641045c5910298a6597e2dd8e6f4666b5a764cfb0b81e6753423c820209c650010f5243e4098413135db71e1a121dd15816448d6d0a5514d46c5f9be81a104d4c0870d95f159428127a5b8785e440d2b0b8186f08d43dbb1cd9e75d1326c11165b2741470007b3a96a2e15f1b49d33c51240886d591805922d07f868020d93b314165d881180855d006061b283cf56e9be [2, 139] = true) := chain cert_277 (by decide +kernel)
private noncomputable def cert_279 : PLift (checkIrred 279 2441 12 0x8a379f0e867836509584c76b1fe45f8207b48614810d05182351223622f50930f18f978d35b42070594a4869424958090ce2d86968136cc4b03781f86386155535166256c02976b31233a931f2866427ac1294c96325af6f115f50b46294f2083b897e77c61409a80114e07d7f113579834e8097c90323b36551d50b44c10783413de82a73e87b9681610563104b64ba74232c8160420c52d72bc42b2a98fc9261419182c26b03444ac1ca5817e83e33d68566ec9718b68ee0413bb8df70b40b29078e5c76033ac0d57f70db8838016cf54d7a561c3104761c18ea81b4082998ec43f65f65f1150678606a82d601a24292c4a89158e53f57421c04cc1835ad6514b36ac40f8da5752b236352914d79e00230802215f58714d0ea3f38c925681264925b28570e51d81929c2d552754b4ce7aa08726d78a35e7601ff0d94b555a1d46643565894d02a120a1382a994831d34f1ea1e81b97f05fd1fe4a22bf2583922cb35480d2e14591257ac13816b42d67071d5b106338f9480441db0b58347975b645c9766c623840a36184f49d0334b815918b77a8df28d1483f00bf4951837b381c [3, 31] = true) := chain cert_278 (by decide +kernel)
private noncomputable def cert_280 : PLift (checkIrred 280 3079 12 0x5528882af941a3ebeb8d0b341ba79e29049ebba2e49b23688537574e8433ae3693aec39f5ca228a491006a94425d26dc53e2191f684b260b490729c630f93242b0044855c57d44cba382e36e926ebc198903ba2b1e373b87347c222b469098a454133691a7acab9baa4ba6d9275502ac96e48a333331812ea9492f3ca1076ec72d4e0370b9d04a49078259a67f7c34b7a831479480cd44a47f16abc353e1611b36272527e831d63638a11e22695d1bdbd91f71854928ca81213c410beb7377c371b38e6d12690be54564a80d1d4109285be875f87c3b117d9b560b12998509f1ac0a7851070aac5d04ef4dfa98bb69ed3668ac00cb9fbe56d74a100bc06707053b8c1d29878935177a16ce6c56791d00b73b783ca77b0b389bcc0bc4db44623183ba4a3764b6b3fa65b4a7b1283ba310f76608fbaa5d88bd9fdb2d59bb7b8ea4e25705708b10419718161995beb4cba7257200132b12b63aea43514585c01a62759a0631fa5548a99ab0143a7b28aea10b12c1786a41cb4031c72564f34c53b47dc921061b813e652eb8f72a3fcb1a10d257aa1a2c9e700f7cc9a11670b2b40a17a50261 [2, 5, 7] = true) := chain cert_279 (by decide +kernel)
private noncomputable def cert_281 : PLift (checkIrred 281 4229 13 0x5e6fb3035400a5f676af8d349070521925d04cd6a55d905852e8b7175b2c91a85324e813d0426ddc29b2399320ba6347276d1c2c4e54a1921ac08a650ba954d5e53a585bffdb6e79f55833f9ce2f3c80bafbc6429cd2f30c38c5c3a548cb2d58bc128240127d734380335ae9c0bc41a1452bf1d5cd1b6c219a01225742efba21a56aa14d2a4d9c4a00c46d339da98e4d6d13221078e657c434f07d213d476321589cd112080e3c0509bc6b93f7966c79a485014d664c0b10a2fb1d50a1b7433c1904ae813b7982c124c7142f231048aab624486b52326911e73de1a1469452514fdd4061b6604085c56f9e073224df8631269a9d78584f396ca2b987baf0d6e5a6792980c020ca6cda1e4792cd37a9330190696948e09ae372451a2c0c62957f21b6a08c5722e8377c50aed724896c8ff21523d13b605fca2760d07bc3902503f10ea113c1ba789b68517ec4b296ad816d08f75770d6c57ede62010a4c390b7980485d1110ffe4423194b8a6b01b38c08baca0a6fc3954c1cc6851297c48d4d9d15327d0314d9912899c598aadb7680be1a7ecc05d816246b678c09e2854970bc64dd1828ddc77a42ba26191d00d63ab8f5f04ace413105d720ca26e93f301564680ac253c34870a [281] = true) := chain cert_280 (by decide +kernel)
private noncomputable def cert_282 : PLift (checkIrred 282 1213 11 0xfb0f06e480d1935a3952b8821e31fa4d049af848e66892094420f02001cd82440c65a1b7b610dfc29b842210f21c090b2003ab4502e0c495c333e67ecc540a916680d0024482e240f3904cecc1c6841372c19cb3761fe279da9455fc6dcc82be0d23a9de94435d18c634214a8164cc323534d35802eb044f899ba3030c2588b29718ad549ea3861b0391c09c27a3ca5a9ae3ea2ed29c317ca0851d81b52adc9799384eebc59e19953e7ed8a0d0560b95440d06f32c97282f634766109e081a739d2c0930e7958a0cd958039cab9a77e44636446596260f7010734e10292ce2dedf4e6bb392c1fa2635b48ee606a881474f750bc067fac34ed48c476e7c980de80cf62552f95eaff4d1c8b20430c0242a128b29c0937476df1d7c8408b230584067e4e09f93f505ee096d0024e61641830024a4646b9277046e9e18a5350ea0af0274fe9dc7d3161ee010cabc5502afd4e37b2f6a440dc406400215b15f0020452d3321567f9db93c68ca2cd1a4e0be944b2c432630a07b82f242968a78c916e3c4442ed [2, 3, 47] = true) := chain cert_281 (by decide +kernel)
private noncomputable def cert_283 : PLift (checkIrred 283 1559 11 0x1026608e942057221cb639f021451927f4364d90147136991030459771dceca22c8a36e638f7f25a4c71484155c92d50800e6e0194af30ca24ca3fe446c21a5bcfb906dec1b063e618036a784de4b5deb4a5427e54303268248ce11e808160abb5b7b486d6d93380ad7a82ed3aa9ebc1e6bcab589830a0eb064f9d8988c39859085bf590923cefa808b92b6a3a7f258929c928c3fc834eead8029620abd255b5198dd071206eab0021588c0ae2cb1f004cdc9baf0098174ae5f033452898cce1f2acd4e6111de174e68c19a7206ff1177e2afabb5627b1242289c04925b8c38ab58a7d6c7ae16c680d27588290e09bb183c08ba90d05359abe0a1890a12b7a2c4530d2c2dd89946be015451495264e089bcaa53009cdda231146c3f9c2587081bcca5b302b6f2938914c992c0b6a4e01a9a428c1b1481597b4e52e543990a1e7d6631257923705ac5f62d3f9bd3cbac86356f1df5367bdb94af65e59e245b97d2bb0f48488bb1ea0c82ebd80eef394c8f310cd91f85d63b1c20d55c048944d173dc964c73d2 [283] = true) := chain cert_282 (by decide +kernel)
private noncomputable def cert_284 : PLift (checkIrred 284 1901 11 0x6b2e0f96387691ce8cd41786585d1c26faf86e269378d053c5c98736a942f81ea8d255711ca95848bc7a738b8e5ada2d6b7c7098e04f295970e6ad400631cd9e4f4fc669f6db703591d625abdeb16662be92c113862aa44de1dc8661a07dbf10201d3b72330dcd42c33aff133be08fabe9bea9fa9937a8fe77c727a4841ca1507f404225c2d6aced2699041807c3d44518da896ad550dc5280c0ec7a6957a131297afa30e4e44127201fb5677e542eb2b51b5e90afd9bee19f8000334b5b37ea568678f3c1cdbc8565eba693b95a6f45d3b2d5bf4f4e69234751b9e03630d6c10d90b1c1258eaf4bdc8acabce1b02c855010a3e00267e963cfbdca0d5bd822bc660d82ab25e4ded0475545ed3b8b4127b5b5e225f13b14c06c3aae707ed1601d5d62d270a44af61c3e5e55866c5f8d738d74f9335626cd9111fa9cdb59cbe1b6e8004193bafead5ef9c19cf94543e1a59dcefae336447608cfa2a04bd38720d8573b6a32b092928e16a507e7f1280f496c27788d7124292b86b32167417914e5a260f53debb90 [2, 71] = true) := chain cert_283 (by decide +kernel)
private noncomputable def cert_285 : PLift (checkIrred 285 1429 11 0x51337845e9b1952a550cf148a07468dde5608cecf2c42c25bc3d561b6e938edab44e59f890d82c047323793d1d6366f51df91044e0483ea6b626408fcbd26273498cc2b1fd19d855467b4ae8733b2774b5c1554196ab7c8809e500e7c3e9f43f66d06a1a65e8ef4fc2a12ead2cbec9e02a5ee6c2ea8d05a9328b539c1dca54966b47000e86c457635d63e2050fb5109ed51e2e1aeb641769a942bb3786845d34eaa74a7c86a40724a8ac62848f44d60620f56e1903dbd2a6a532ba0b23be281c8ac79c20c9fa0d026e03ac92a49e55723b80f11abd520ae00743b0e5b0c378dd5dbb9b8ae6b28b9e936c619f4ac423421df9c0c79ef2d261bf0a649253572389604098426e0b058f3857360c1508b0ad239a0c580856922424de5b7194b50ecab13cdb68a83371159a2fb95aaea1b4a4b0707c3a2446381247ac3485ae0051c8712725e21b6a5309e80434e1ec9564bc7722ee2d9f8de524018bb58b3fcfde19cda7d42208586b84e1d6191482490fe02cba6805d1ba15074b551d332e9a012525a8a2d6bee30530 [3, 5, 19] = true) := chain cert_284 (by decide +kernel)
private noncomputable def cert_286 : PLift (checkIrred 286 1289 11 0xce09657e245664676633f9423cf09caa06222a9aecd8a2c515908ee129949b30cc882c996ec69bb50218a69ca11e9364db26c04e3d24a8d31c02a4810b12a63386ed86023982f49f1264310bada940b19eb6d1e33588c589b92302a704933a9531b3604b1146d044207ab90e0b14a19ca9252242019f0e4b78a822f074b59ec3ad33ef9cba0b26aa22e22ab528e5103631988c00c9cba6426e2cdf074402a49d3ca823e5e885c6060a8a588c0d4aa44cd497342203514c4424b1a94dc96316ab00a9ec2e8fdc4aac03de6f97112163a6bd0549c55a541859b302ede4e74d41d2a2d8f2586ce469d3a8089c9851dbe66bb1259ac48598e9258bb11727022f99788913918cec902ec2522540203013dad42c827cf2c045f03a11e2f562c8763e22e5ba5c22a06d956a609811208d115fd4fd32c2c0f6a2847e3026fcb9018145af3541eb2793b415154b8247476446ca1d6aa29ecc455e8c938ca2a6a9aa4c70e5e7a047ab24c5945b07ac59cbbfb5ae8d484bc275ea254a0ec03ed19384e86fc3c4f04644fe6aa7737a [2, 11, 13] = true) := chain cert_285 (by decide +kernel)
private noncomputable def cert_287 : PLift (checkIrred 287 733 10 0x24f8484391d61ae43e0b6be3c1116a6636a0676587b620b25d06c2b923948924348ea0e02435ad6ea05615609deb8b2474a8d9603c6680c7248129a31ac1d43a2c6643b1349649cac6314d08817033939675609223d002acdc7463420a8f820ad0c4ae1b28a2ba0e6d60136247af94f53e952d8af6e1041d69c7747a2b5799aacf6b1d42721c0b249445939290daf2b26b21e6fac3778514a6c20c06a9be181bc9f6e538b407c07a5d91d3e285b97e2888d18a8dd41165bf93c5a55a9e3c63f2c48f56238348d53f9250960d1adbc046a14f6295bdcead47b0b6796689553e6d01a57b50a57fa05a3d3e9ba512d6567fa501f92d6e87e89c191568d9b0ed885b8b04881ded42341a909cdb56165225d7551a2451a61c0c6b00252ebab00ed5ec3b5d8c26e6551c62c8840b95d7b2780f8a2555e0a586a559c94a22d507ae4c6862d3ed7ba35a623c792d24d62944b48c52c9128b9ef0e2d66819f180ac755ba7f5dd0acaa0ce8f [7, 41] = true) := chain cert_286 (by decide +kernel)
private noncomputable def cert_288 : PLift (checkIrred 288 1009 10 0xd86690e68d3066f50cc8b1d981e210a7663c5af274a6b84c82022f4530993433e1113e3eb718a9a3a982c431fd26e95f98d8dee72881dd7eb034ce40d2e1ea1e036b34d741a9c30ee61d205b57c28037582c7d482c3bae4e09b8391f51866bdd96f5f0b14d641815769ae64b54f52a37eba4ff709aae61233f3e35dd23f65de6a326951f38bd5e76c95063caf416a6b43081e5aecd8e61ec1b763a11fdd4492747e34a7795799fcaae70839a632e04a7239b6819d60a4710562ffab401cad121e30dba71b84df2e22f7bfb9e45083c5a7c4db70352b97602b2fdfda8e9909a3d45d839bd1a17ae24fcb4dd7761c31478aa06922cb2504182cf53a966e0d3b46da86b7bbb6886eb2102b47ba770a59a494d4c26a8b78c60f3a4989b63173675619a0e79380b00507fa60acaff361fdea159acd1f600edd485c3cc0ece18edef448f9debce4b3a63f7b64e09aea7dfae2dd6b215da4d57263aca7e0126117af9232a95d0245217f33a [2, 3] = true) := chain cert_287 (by decide +kernel)
private noncomputable def cert_289 : PLift (checkIrred 289 163 8 0xc29627e1750a26c7f68542590263a9746644e2967891c0a4c1519902c423d95030802632d5c405e892825a11987929f7e1029510495326208585786339e959e6e473149045957045a88548724924f6732059c131564306a873b641a5f37455d0b0c049905688b9d5f3690714b9653956d4676776439816d8222980706249810986d5383255c2f198983877042822e813b271d38440e167d52377d4b3a3164746e8719045560211da0132c2e4e66120c34891e621a178d2c5900930e76a112672a250e924a2d1d1164057c3196241f3e40909e589d896b8e6d097b2c1c7842657a9872148218515a66728790952296280a160e914870111b9d6b98378c1c15173c0d5d3623237c343d0a7541812c79927a3730399e8b1338234d047650434d412d [17] = true) := chain cert_288 (by decide +kernel)
private noncomputable def cert_290 : PLift (checkIrred 290 487 9 0x2d48e938b8684aa286aefb13e3d73ad9003cba73501f48c8fc6759c7c3a0641fef9dbcf6066748c150f63b81acf6b73ac1b85d264e9a5e446a312560a43eef63335cf66da959f2d11ed942d68e79f47ab9e7b062882c3922336b68e72e002cc888215ade8c159ce7e8dca363b917d5da248ca9407822f417aa688ab5a3d8ec2d163c08165aaca51a3e0aeea8a6a0cf243adb4151d618d10abe081fa9bc254fa71da1d98d49c14521c53d694339bbc31110786e657e76c716aa0bcb9acd5797a4801488b13e821d64be6f1297b139ccb7bab5d3f626033f96ac941ee73a417cb27c0a3798e3a07dd7517e50207eed5614cdd3b2f50dda0d371d5124663c0baec552c770ead5035fb360fb858ad80edc76acaacce0034694b0781db126b3410b673d815519896fc90a4a252a02e21f9da84ccea554ebc88c27c7e980e49f76b9d8d577be0ada41 [2, 5, 29] = true) := chain cert_289 (by decide +kernel)
private noncomputable def cert_291 : PLift (checkIrred 291 463 9 0x1f0ed97797f29125a534f9c1d84ccb450cde81ab9768b0d622b45b2b7c8d2120ad79b020bdb0f543882fac886ef2432b45dc18124c9dc2e2f0c353a1939e72caf7186c6892e33aa3eda357c30995ac1122a09ad52c5220f47dd0ed63ad38c289cd5a38ddf6a4a4441e398a8542ee580161c3ef637e00262f736ef08672e4d5f4541136b4ccd891c510a05f5bd2cbb0fa0c4d49bc4a0e8d436336f2fdca8ecc7010062ee748b04997277413e67d2e7f3e6ef59402f4d54b0c5d4185ae4715faa632daabc6b2991ed12c6bf27654272a4d3e44cd405f79a8862ab59791df5a46ca3050ef7d124a1ef544f4bebfc7060862212b3360ff1b3901637b882510b8e014b6848b0b30e2e67c8bb9aa2395883060fe8738526e1e1eee3d5b97f056040d12f42a16d01b10a1ee3d953f42bb8f9c71ea488ed92a2bc30ddacc13c2195a7cc1a4e2ad99f5fc33 [3, 97] = true) := chain cert_290 (by decide +kernel)
private noncomputable def cert_292 : PLift (checkIrred 292 1759 11 0xc11c9dfc06db6618c29a105635c3c29117a94da5a4a8134010f14d25a0d0cd812bd33875fa569f26e335420c3ef7ef529d21f6926884283d1772036d50d16245206db6ae05398b1129ca498672ba3f03b1a3bd99441696fa279e29bc00cbb3ee4c2e8718bd90303c2bc82f5f24782af9f5f30cac8feeba49a9720d95fb1f6a173e2d8ff4977cd35aeabb7654b858d5ae219f0a0c29b538578b9bf4699c2c2321eb6c60ebb0f538ea2bd557cdb41a9ecacafcc84033d3b66f029f531387ad76d72be3835f2280694dd333acca0869f7204d5478839d83a176fd1ab50503b562469402b4aa193a498935730e3e0762a428c3e31a3248d2ef516f7630a78ae659ccc5ae6489ce57e83ba20c6dbbcc8c560d40b943c68481e16558c392b13c3ba312e095a5526a22f12dcab05d17b250502cfd645e28051216160569d0275a07305d6669e2992f976b14cd84320c92a624cc65cedf836839760dfc006fd986396148d46ce2fb6174a465a9894d675bc63ead8a0c85c5d05410e958fde4b1e60caa6be90cbbf3a06998d2335e4773e4a04c95bb [2, 73] = true) := chain cert_291 (by decide +kernel)
private noncomputable def cert_293 : PLift (checkIrred 293 1361 11 0x49d52c3c0ab1641de81dc153743a5516e25f23c8267e26d5c8a014785615a4589881a7608c9c992666d2946794423880dba0c8746d540333a8643ecc74ee0f61fe5649b089119f50ef9583f5692eb3c48cc42433820a04b7b6919e491ceced7fc1b5ee3c965810df403c956d1055af5634741832123ac7f063b0431f169ef3d28ced0d7f163260b5da286800a2a1c71320a124505bd47df2411bd0d8885e22084f750e8ded3d85ccf618a50d1ecf68b31f1636f6a124b1662dc4b60b39688bccc1b84eae38ba06c1706040da0411145865d2f66504c9e1c93965be17a66840b1435caa95e9ba80bf0526cb64780a0ac74c5ccde1a89bc4e411204b09284298081ba5e2fc4ca70dda1e393c291a10181050660336e25ca15631f28b2d915cc686122682f058a6945d6b3371f4c3886b4985d52ce122418681ea53c84587dc29b9d56ea61e596e87116a23b483a23004e3d2742b6c380f141a6086a87066ef4c5284b2fe8dcab94e1aa0801d0cc530bd266a2c4e47715dd1e382b98bf4f3758208cfadf0bcead0cbaf8ec6c9b52af3ff5228fc27 [293] = true) := chain cert_292 (by decide +kernel)
private noncomputable def cert_294 : PLift (checkIrred 294 2381 12 0x3f560c93253648012b18518702b4fd4857ae0d38895a25de7f12067e013b44629e5c90456f507c3e97e50d84715491da77032b6661572981d854846f24a4ff4f214054f51970e7573a34702366e94065335c15180a49077dc4f212e8592af7b717f07b09163a4ac66590b03542894a93887951856c8061860756c15f019962863774d80554e6f03ff4e16a88786558fd79c3c20f713061a2b33d60d389118c5585fc8cb8b001338b2922e823a43d1923c01d443e7ab2296ad7eb35f8931113c928e86304639b5d885c3846df06b93f8a602909c8d559986400941964b1566621795177f25a55c95b47d176976849f0e130830d4b624179c25c3828a06338386341d679d3bc85e8704d70470960c404c72e14137e0b10c05ed68c5a10656240d88a94595fa8500868a50c67a00b00847e940e53c3854437100892340ba1306c893f2f576d2280a32e87e57c224d6cd4a80ba5896067828e93d38330084121368ba06c6086bc75162971455f24f0a26825c830c7702d894a24908e4454bb64347475848435a18c5fa19578c4943460d93b00c74c73321bd5268378268720a55c620207b60b0385f33a669e7b140032d2455131073314800ef8d7 [2, 3, 7] = true) := chain cert_293 (by decide +kernel)
private noncomputable def cert_295 : PLift (checkIrred 295 251 8 0x78345910e3e462598673af032f92f3cdda71669b9a5a33538f39cd6df684cb8c9c6c08077cb888ac7a535100a1f53ef8004e41cafd7d576bd743855499aa2e64e990f8ce79640f62cde69a7a8250d545d31942cd8669da2dc24a8439cdc6c3a906f26927f785bdc9d583738b87d28574a3ea044bdf7c69e6dc86bab0069f6ba05f59a57f87864b3ad54c64d58736331cda180aae6a31c1fdc16589f15418b106c1d4712509fc0a7d4ee4a952889a3d5a1b91ed5dcaff4ef1d3e4e67b56aadd444e07cf2df8d5e7c1e4a332a782efa473f062d3106dd0fb04e8ea350b5ec6b34b270ca1ad61c8612dbd0bd85cd42992d6ec719d7b480af18645dae6cb6bd1977a7a572b340e49a3f4d2178c631571d3d5bc9e4537ad6ed227efa205f748b6fa1f176686627ec5e [5, 59] = true) := chain cert_294 (by decide +kernel)
private noncomputable def cert_296 : PLift (checkIrred 296 467 9 0x436b05a24c120da342060d8f05659e8461361e021a8e15ca28169219b8d9587555e59667268dc4c9905ac756a034aac861392c766a9059d3ece7c0c5c8455e908241ac4c7399ba4353719be97da23488f9e81b78e984de3b8729a3317a2826b35296ce3064d34970846dc92d12f1e294152668630c6cbdd2e42c2e664460c4cf76c397f00d49cfa96f5832e6590e221e65a7181087ea9618550ea2b7b191c112660b3a12c70bd451f58d37a5091c4be98e48850d065aef269622d742426453ead1170f407a268a304e2317e18a642b9788cfd9898c04bda689ac1e16d9a1cb07a1a445169ab7e574217a5694304b5e7216620321ac12217867067bc514baadc811d448817a536ca9eae92f309168083ee5cb337580a3d129e6d44228670303984c9200edb9c9f5b6bf92158a822c0be8f6eb7302cce5e020b282e6175940c353ce0cdcebc250970466a9c2d120 [2, 37] = true) := chain cert_295 (by decide +kernel)
private noncomputable def cert_297 : PLift (checkIrred 297 2687 12 0x81a5bc52c0f92c78ed607626a2a36d7da8987b739d0a865649c5520689a42383911504fb46d2099676604bb9638670c85dd15038f10b6ff9c6a1b4502560587b34451fc2b05ec16e7648939089fa53821da7615280578d2eea650f19e06e17431f37038784b38ee19f53562d6267aa1c450d6fd7554c94ea1b83247122839bf9a570e7404d67cc1ca10972f9f99e52cd1d80d03c04c822110403a4299747f84a765914b19b0e918e66e12c47531873d8e01cb64c32a77c338013a385652417d03fa00a40b9540364d102177d4601574cf7948f85147507168f8a715fe0545f14e250345570b8da42e15073d3cb43419443106ea566669410bc5a511692a9a725d9836c40e385e657895a023bb81486e47933d2db4db3ef3204f462b4b949501a68678896184ca150f31b61c88ae8a79851d485b2a646f96f846a7a0105b88ab3b30c487a5861507136734b299954c2686a12654324449fb7ff95202c3c6216685a498b48397329c50800883fc48190320e858203241a1e8294ad4cf5cd6a86f35d863e14129e38d7c517c77932972d7806e74175e44e30c806245d02843343f6fe94a5a551577288603a61742b23780f7d979355b8d87e390279e4428e1 [3, 11] = true) := chain cert_296 (by decide +kernel)
private noncomputable def cert_298 : PLift (checkIrred 298 593 10 0x2a00e815e3158325d833460eb0e62d4f0d43087c40e4665d7600ca78d0f42940e3a9f15992c24a0a32d6a2007a461d3389ea3e63d8384c484c17b9d47092564c894092d6651e6cce86149b075dd6685b8b80404a070b2345edf957484226215ac271ac7d0d21100489781ee1f1a751e1409a256ccb86398b7451b47569828026f83b8381d8948013213411ef504b53c44a3a8d979dd81b5254897e504878dcd8284f91ecef5a0bc3f53f214bb0a19c8ddc514c06924d753c356fd63015e8804605a5b8766203ac1f7458963459845b67b0cc1094a26088379ae1edf0794eb81cdd1c85b1e89d360b2424911b2477de2d49ca378d7d0a8dc67cb76319b38de752c3b1e5f35583a25a076c61b140dd851fe60532611ff8353a0f88752602158183d55916d27219be56c833020a478a77eccc40d788a1aa105223682831d294707d7be1e5f4786041524dc82281d6a58d4ecea7da037e4af3e4216e5fa64c8a0d59f0a4756e40a5d9375b8cb61d125c0ad8a0d216640 [2, 149] = true) := chain cert_297 (by decide +kernel)
private noncomputable def cert_299 : PLift (checkIrred 299 73 7 0x10140d0639a886858f3268b1a456e154c554ecf068e45f8e011ce900d146c308c804444e523b4ef42018ccdd120e085b31891e3d26f858342cd2866d01e3b5309ab13615f310ee403042648042cc914032f98188e3903044e1b82151d73730be04466d218734644973a3d7b80238199726d6110c04a33509903e388511b0664c0c8c3850d8278cac409dc251cf9ca870613a4441624856d9b3730be33902a4cbf324808e28e82ac904d6295e1ce912d053b000b859442016be8ef04816314992332009108f80444d05846089e3ab28dd6323e560855ab43a70498da8431052926cd8bf0cf111706e109532a8e4414d0bbc6651f48651631b423cfc02e1449c10ce20b586a341 [13, 23] = true) := chain cert_298 (by decide +kernel)
private noncomputable def cert_300 : PLift (checkIrred 300 73 7 0x2c498ac6ab1db24c503a58861e8f5ccc5891000bad4a096900311c9a24f859a7d18f020a48998068e22f4c5c51b28d623d6e91a1212fdf2d5efd58a68ee1a9588979b10ea03f3a7cb2c8c5c90a7a1a1a92868c1856b058c4ef4384765878e1cb42487885dc48b0099342f9d1506b210211212ad5e9c2924f18b365829d9b5a34099710c51a64b863f4eb8e04880d3a04a4dd3742ea2160801c2c8e81f47806d905900d6251818a005eb4c347a29dbf16f0dbc34a6026728400f74dcc968cb509080c5734501dd052065cc54ed902e8ecde1c2a4df0a8a10db07a09429081038306b861904811286005b1d2c421a95034e0d3ec5cc27684a31281cbb98309b2052c1c0d84f0e82 [2, 3, 5] = true) := chain cert_299 (by decide +kernel)
private noncomputable def cert_301 : PLift (checkIrred 301 1879 11 0x1a5e195604cd8f089884ba5fbe3e6da7ee3d28f21c701070f94d5cebeda7fc0d6470c06e551fb0c8abf1301ba3ccc795dee3eeb874943c4d09f9227080f70af039b6d1480ae3b6b1077d7590d70c4c4010e905942aa9baa0ee555b9ac5b59253a4ba457025dab1081be92ac152886525382c265d2c8034e9f46c3e4a261ff6e0139962113029fc19220501e7880d3e16c25627c4e6676ff855daac4732812e9cfea60dd3475dad78a7ac8cf2d3e8de0b1c1806f15909a6b7a312669ff8c2bb4af4ec84758a7b1f0c26670faa5a281bbdb2d22cc06424f39576a919af3f011bb8268e157867789667971607da2e4b5cc3561a4241a647b330f93900061b38fa0e54d0f5d24e44a18aec7ad3309356b703c9901b3623e7d5242b7caeaaab2cde81445565ea2350cdbc18f2cbbca7e9b23d4dd89113a9dcf6d1f6a33d20f142ab80acbef629f563e77c0b9acf88ff5b1c0adc4c4fab2fc9a6dbc1a7cd362f8a7372c3e355150ba3b47d02707273dc3b38d18cc6c00906e9da9d9996f5c349ca0c919cb68b8ab6f615cd4854faf1dd7594231b36b633d89cec15d243b92098ad [7, 43] = true) := chain cert_300 (by decide +kernel)
private noncomputable def cert_302 : PLift (checkIrred 302 61 6 0x462bd2aef2da1a3e965b3c940824d1496348ee7a73a89c73367a6ff019eeb5f38797b8b84c864276223064f50f862c29ec84e8b7799d3b5c1f24a2eca0b91eb77578528d3a5d6b760ba91d96b19e872c930cb5b7b7519a3d30b9800084c77a6d36a71329d5622939f072721119c1fbdd312d8f7dd1a15d47826968508860e161c68e3056e550b12b1c5a8b591db4f2cf8c33c9e257407043abce94a123345fe8720a6af6c266a04d878dce9b7b2525511370111486244a2b379305fb03cd99f70f0379d5cb6480498a9d48706df70f33a8ef18635a39186b98b374358c0acbad2ab2e [2, 151] = true) := chain cert_301 (by decide +kernel)
private noncomputable def cert_303 : PLift (checkIrred 303 1447 11 0x49369542944f05a28a38b5525ed109a073d060e40152012ecce4c63495acaa8c56446c0735af1f84b1ee91a9d9e02f083716039436406b405cd87a12ccacf9db20a638e69065cefbe734b61e35388e8266e0cc8e9c7c0286b646440230f90c45160240bdba3930929fc6e2ba5fc9c2b4ca65fa590fdc42b345a1c483c392fd008ae5a74288101d1734d42b8897036b746c40e0c1559bf573885200c910e6ba5de151cf740e66c24fd804a723603f9d045c91acd83e88e9d8c137b63e2a8aa48f4d0530ac9725154e36fb48f7481bca28a0fca9b300d0622003bdaa22c610d3d45b3628793838025daca60322409d150f64b03ec79a58c31dde51f498e17d358c8af0ca837520232e729882242f0081139bb0cfd19bcce918dae522e31581b4cab372073f5438720d86912fb1b196e88423bc10c045bb49801f14df60251c0796083101bd19823586232da12317229529c7010f63e4cd14064942045fcb166fc75cb12f0a98e2608b09976b65be13034f5bab9a016704cd739af94914439b69282c8e741d50a30c13c96b07c18ac7c0081004c4ab8b41f59d240344e631cc84d0 [3, 101] = true) := chain cert_302 (by decide +kernel)
private noncomputable def cert_304 : PLift (checkIrred 304 223 8 0x85bf014484776a15711526379da8896e9b9e588b674d1f45b3205d04432b4bdab0ad9567cc9538b61604c08e3a82a91f773e67b57aaf186d0e778c3816b19e3f240f84cacea59a0042af5dc941346f856d0979c10e9c2b8122377a01270eaa000aada52751a5d4d01f3297a924ad6e5ccfa7bc7b00a7b9d5c6d65066792da0c0a0d233accd5e8fc26ac94404b65810093bad6e5a5366b8d33082686b2e8f808356d4b9873c1cc119043b77159cb8221d2eac76c845959d470c6c44b425b2aca5db34556e3db64966b6192d14dcc53ad57e22a4407e89c20b4abebb2a79a99331b05e52c1754a1a0853ca564cc110cd32325545675b5375de72abb9c752c18eb81dcfda7f66b6c33856b7684684572d716d0ccc170ebfa2177fc1324a0fc8db5619d20339c33f1f1c78dd903946dd69cb [2, 19] = true) := chain cert_303 (by decide +kernel)
private noncomputable def cert_305 : PLift (checkIrred 305 1087 11 0x31150a6bc013216345d4d20b15ec1fc40137574cec1ca00386a00b63ee11847d6c3fa276f4d7d3b85963518f21d6822fa16b551506315b96e25c1518ea1d0266be0524f53e035cd2912b27b59704d5880d4052f44e61bcd11700541888f2a67d0fc08097055c82d82307544970149de5d8fdc560607965ecf583f0a9090ca9d8208a5d48c010145ac5e9e151458dec34a6728f9a5bcb386d08263516a0b18c4b0a2402317894e588ad47ebde1e2d960b0ef71e620944330a0e78d6bbc03e6f51e0820310a5200b72ce672153b107c6fdbf276716bbc50a4240c2713c3c20b2ed518bea0f259038a9e852589c19f110e649f711f706da05d0f4140bb8031063d6444c70d34b8eaa1f067590fb603b5d17a640b92736230acb72d3746dc45cb921689d155a0e330539268c358a444f48fd19ce94bd96934217546a9172a28d1204b8249acad18d2d680007c074f8e24573e387cee1cda641e27a8ff25c79ad58df86c262114c38291100215fb376120c986b35156c387f0c7582ddcdcabe48431dd7ac74163dd46335684925391167682e1a68dc44cd69de8f584ad209db4a47d02817854 [5, 61] = true) := chain cert_304 (by decide +kernel)
private noncomputable def cert_306 : PLift (checkIrred 306 1619 11 0x15d520b970f8733ea5d61d0413454a4ca1bc1c4c8f68c564d214f5198403bb8e0dea50885c25a15f58863ca7887ca946f3d80809b3e830551016be02248802665c384935d9b8f79c20c73b5236d551834255d88d4c5b0035d04b5b7c28ae1cb2b2403bcbc2ca41a1ae07154a94df49a1e868a834ae8956445ca29d9a19eb4d7b3fc719158d44dd67ca8c42a96378e09d404076b022c3a90284a14d3b59bff4d02f1389af5dcb4d4fbc8aca7c92a230f7cfdb28b72760a3602000f2921aa37cf530a9d14ca0f71e913e7b72e165b441945124ebf46b0178be5edc0e020c0b2a2cf19173a5c0d306df057f7144f8418a6494f25041a254ee3e4a26d688a5b2835b08b8cc658314d3254370219f77348b042c8e9bc80b693e2cf315a004e2aaed385179233a0a55ac309396de0b54b739c0add772a8c785c3022b0f222c7128f70ae4ed5619395e975b5e0d4eea5b63018df7c78beb46d725774c8af02d0266e3661b596ca2a9087aae85bea2511b268173cd949d3392fac92acd79e2ce7734c33ed25d0cf3c36e8d8289b997018a28d989f5d95518c74b49c1e2f46b047a940c986a564868c9 [2, 3, 17] = true) := chain cert_305 (by decide +kernel)
private noncomputable def cert_307 : PLift (checkIrred 307 73 7 0xf9a9870c5f000e91ca24c6541928861c73c2543954fdbc5081213a0a6a2a80c94f254cc91c65f21f0813101c5780c72672a05b5531cd2a6a00d0258b0d1952f4896563d50a10122b8750d4bc367c09d28441963af87c35078834583dabf4abda3c281c609846d61e227838c8ee240d6008e975658b9e522daaa68180bc30e192d5908b31482181f28f1b207d0e2298a3c6217c616997d016af70b61968e155401d221087e1e40854ce10a4e7dcae02d623d82960264d0c7b8780861216389a55ece428626dcbb4ce4f9f22b51ad02361b55f013ae66b613282745ba49108343212185888460a4a79b1a401de22545988b14c209782b01936ae230786b913d60fd0312a422ac3274e9842b4942 [307] = true) := chain cert_306 (by decide +kernel)
private noncomputable def cert_308 : PLift (checkIrred 308 379 9 0x510a4995a4930c7b028a98520ba8a83c4d6492bcadf1428cec80b4aa5650e2d4f2b98ec970d8a586211a684959500a8f4d46aa2e4a33202d8bc04a25a87cc18c9c91abb3e0190c8a3e1a27b640534d98f20c8daa37605accb0a5295503b45350c4bc578086a8815133cef3380fcdd6930b201c44f956d7d9762899b0b6e7a30241ef44d98ee2e43f5ba245d92de4a4c93c334f89d2c2f6cca027036613a94c58207947c5e8673b900d8371ab55024ad6083418ee80161a62281351c0ea73cbda94594b72ef24495482c346a806b748083b8b6269e46406967307a2cc80ec46e36d3332041476cc1c8a3a5554689087912182226129564174cb7e508c84b8800ab3d2ecd10eb7d5d521c42412a16d74dc6c459302994f742808c83153dac6a27030ada221e0807cf2c88192281585887a29097a822d6df80044621d28bf69b2f4ba0514aaa934e4b2d7405220b02fa5848433f002eee24452e369f [2, 7, 11] = true) := chain cert_307 (by decide +kernel)
private noncomputable def cert_309 : PLift (checkIrred 309 1621 11 0x1015fd812433d059c2a812bbf3e8c05830715595045f20bc24795e4b9066d2f0fae06ba6d6ea3d2db72f260a555ba969081e19a82cc1d05e6984a19893d92304616905ba292755c2c193d496c045e6f56b82a8c3277076575524a52c998a1015917dc3c2ba61276c3a5cc501ddd849115f539222883bf2f4f519a03caaa17260c2a79802002942c887455553b5bf0009839699418af478115242a5c9c67bb0e3e37ad65c200c146b05dcfba43aea91d1cef568cddd7ca861e8aa4961cba63b1edd36c531484c418b05661f9a44956329ba4941fcc090fa65c4321a0ba75c7b1f63caa666d788a81ca6bc33b0898435581df21ce0f22e1ef984c9167cb3ca017d1969035886ed05c235d1fb46660dbf45e541c51a06c0b8ae786d338f4c6cab115707582db7a8103e4a0480f6abf1ba5a433874fa27874c561639647224f20328bbc782dc18970f53614902d591211a8a948178ef099d44e2a95db5336f2172d71976c66f0bc04395302c824eb4a354ec8c26b301e2c1aac0e77e9ef1b144864cd6b966b09b50697e088b6cb5ca86f4e9ac15da1b029c1b5d424c954c98f55866509cd549ec31457929 [3, 103] = true) := chain cert_308 (by decide +kernel)
private noncomputable def cert_310 : PLift (checkIrred 310 1709 11 0x90e83c8e97f0c868b457372726122e69aacde22d5332ebda4c5f11148e9c202ee8924ad3926ba2435e6490c4d30203e91bea7116280d15a8a4778f381ba5254dc5ab2ad28a0eced214c8952019d883073834e54c254ce885e0168a36f522366ca29a9d4222602f7856bafe2ba5a141688a9c1990952410e40140d9816a3186dab365aff182b736fe029d0dcb102f533e3bf5e2b65dc5ddc8f02312a7219d3615a887568a0dc46a6d52d3f1f2cc6fc4c4a48b38c191a82493d427fe5259a52aad669ca79e57a4e54c82bc25aa42e3b06ac1a29c213c55974b47924ee85f2252ce7f68cafc3800192d4d9a934ca07e5d2cae0a5127c9ba17a942402b97d4c9d2a5c05c15444e6b0e0d40453006715d4bfb45b60eb8860bf37ef3758e31051a7e604cf57fa024d63595d896e952b66d052a145be58cb32fe1109426a2a18803172788a6665707b83f808ee9d8dbb0bf590ce9462c40bc6012b02d49736ca53d01c19a3ad5fa9f986495a0e0418e01c5eb5acb135285d391415aec631468d57c67477f5325882f09589ce7cd0f1c761871fb668e63b38bf952d569aa0f5c8505827d04acc624a53c57e6c25d [2, 5, 31] = true) := chain cert_309 (by decide +kernel)
private noncomputable def cert_311 : PLift (checkIrred 311 179 8 0x55a23d0f177e4a5007888fa84262a10c944c9d30982da3782bb0922149071f47189b105032aeac8e4d5e1f425402a0152418100a445323959c3b569b8865a85b3963064c979d8f001a74252b9f8c20aca37d0e9979373c532f660c64a547265d9e5f99822b77133fa80b6d86ad37816457562e417144239a960876aa448d156644696917961e3746ab863b337a0658adaf07af1833693aa540a70f644072092d0c594443182d5fa59f53b04fab455d3981169b32937e30316a183b0e2146a8787da8124d440108a466848b3d6b526e9f1294a1675576289e87994c14731004930f2284a74d7256609ba908752e8158a644a1930da358ab78855214247b7c493613803c061284348895241843418c9d7332ab985f3c558368846d3f36314eaf58a3439564458b5d2a6156b008634205482e2652829d2b4a [311] = true) := chain cert_310 (by decide +kernel)
private noncomputable def cert_312 : PLift (checkIrred 312 1889 11 0x19061e19d4aa1f9f538ac02fb64048dcb3e2769b1ae1c12d95a330b86ba8f2e6d32ced277bbaf04173b34e0e008dcc8c568676f9cc7a72e715aed2cbf9d407f6e304c3adfe0ff35e30e85214bad70bc896910bb12b980399bc26b9689fd6f0109320bc63ba005bd4ad733d568e79488dec12836812ec43ca8f2c1b4d0c45ceb303a6e5e1656ec281eed7c48a78d87e16946e3711783278e3f4b0e7153995b9a42187065f00a63a1341b0fea09cd16f0b59c949bad2657a1ec79b2d7b14682386e31b8df7223d44e812f71219db7f3138ac5054ec2ecb26b17a680c1b8a2555ad0fa7cb2816f67eb815879b130197b6a0508739d50b375a9a9400f519cce315962fd781a0d70f63b1da1cd028e5755e4a01aed029c4942e1dd6f2627aa9f9be9b5df03ef241acb588b9062ae45af351703a4546c43bfabd1faec40b81b5fa1a602b75d2a05d1569618966e128c139d7188490e7b315b67c5321983e5ac2f1baf0de80c9dd3b08d571ce6a2f8b94d15309d1133066446f6329aa6b899cef062e4b286c17ca95385b1309eed966ab45e1702ccd156e1b083e676088523d93e805633ecb994c3101a7ae7e4eea1b01 [2, 3, 13] = true) := chain cert_311 (by decide +kernel)
private noncomputable def cert_313 : PLift (checkIrred 313 4157 13 0x8c6349aecd7727e23122cbdf70ccd58a81f0b32f362731041154056663affce16d7e80e8258af4cc92328a24ede58c092bdbc4bc2154ee35dd23eb19449b01186e8b26c5ad15e6686a2b61838ae86d5616b009898e3d6329699c40dd16bfa2d821e6d24e9b361368ccc1d802446b0c736e5b33005ef544c61cad6fe41240e2a75d7c30a212b134cf4c5580825492ca4f0242aa043584c6220335ca1c86552196bcedc53e09d04f9f820fd3cf1228f6ab76227a1704d28fc41dbfd58d8e6c7893e1c08e9c76662fcdc36679402885540a0f50d6b01131a9ae1713125e2e3904ce2ba543a31335540c451c15c605a119712742279aab01fcc1f1231a5dd2428a803ba9dfb8efb6a384851d831b3849fed1d260a19506448725514d9169cfe02de2003ed9f980052be96055b0eaf06f226cf44442267a20cedcf846f3baf9e3455f26abe303f899e73334887f63fc184b0ac714d9365329cd4f4fd22e1bbf13f087957f8ca6060da86f6003d92cc5f16aaed5002ff02b683389baaa54660d104baedb22b1cb9e1643a42ab99036e2ab7d9005c978b5501e30d51c6f3d192099a028fe76b69595000cda72f81881dacbf7ecb0b912c8bb73a04cd34801243303f95247ef3b6188d1708e2283365009300129520697984ec2eb14a87923ff08988795901251ac002c558b46667bd38eb8ea1489346999046573d97fdd489d6 [313] = true) := chain cert_312 (by decide +kernel)
private noncomputable def cert_314 : PLift (checkIrred 314 653 10 0x865fd3d67f2c5d66d1931315c019c9275494054a3b2012555b7ad8a86503964a96b04043e88176360228c3ed914427b39a8a8324035d5922d1a9dddd9bc693826e41a1f58d5b8ba2b0dc5b1e0e77b45e9ea33640a663463010a28165d42c134dd3f76cb80d95745db47b4c33dcf40fd6f4a5fb782162d5fd55df11001087def92a4f042717cd2c8143798d425f1038707a07c1c6bd0b07122995869aa745d161074247d193728032709aa1de0299c109c4c079e623da514a3d142406dc231d8ae61ca84d9203b68931647599987b9fb25e1b3a0ee40e47989fe9700c99c1c43c140382d892651b81500535628a12ae6916cc6548a5725f400d282e22d631a72c5604254f9c4192261b7b9f30397c56c3e5c26501a8b7adde3bccc49403665a98a85446c05662124f5d05fa6a591b7766062381e7542530a1b9027f5d9287ac662613958ca1904e201d6297043199b6748a172cfb73a5f8bc7c7620c38cc0966330de664fe0f59c0c649b77fa453585c2382061c8c64c4a5e89343e225f95b234e67cd366b97f07273 [2, 157] = true) := chain cert_313 (by decide +kernel)
private noncomputable def cert_315 : PLift (checkIrred 315 3881 12 0xdbf18b29d610e5e8a762a1bfa17b6b3b1546717148e1f68c9625a0d3a2b604b99952920a6dc48243d1bfbf62dd0d0d89c1acc52eb7b468265db4f177614718e894f4190e5c31b65fc3755319c06aece1a366018c01fe87aac42e82fd2b84219261e12aae15c2a032efd838ce1b16e19dd9db58e3ddc7c2c2988a003220ca230f2746f0c44ee5e64ad8fe87ff18a8b70b6775f5678cc64a7e1c4c6bca4b9286c92dde7685f05c7007aa8e47b9e33a8a8c19111430d39762ad0369d9fba738331e47dbfc166691692e9266a02b2238ef0cca3659820d3d0512156bd91bf049ca6a89c5f34a3a897a83477f37273309d3bbb58a4fa63b9157c27961fdb202e0f4c398dc53b652d343743e58c85e4bcc9955ff53e439d2455e0ab1cd0a31905922b39556b0751a106359c47d7dc90101031e0b304e09588a80ccdec29cbcb53bbd4ef04e8df116126bbe3a438d7eb2b25f0142554124d10f78d72e757566b1c9165b0d5fd105e5a2ce12abf15ab67330cb28ad79b481c576fb1a30855d4b77406cd24e666b903ba83579b0b436384d71ebb4a1af07d7dc5bd601224111c86a07c1f9da10f774218ea0b8ca28a83a6d98c335abaa87081eb62936c0a011d555e6e6545cd393402536ab4048b0f4b457dadb57350de9136c877f0d3 [3, 5, 7] = true) := chain cert_314 (by decide +kernel)
private noncomputable def cert_316 : PLift (checkIrred 316 113 7 0x9d0c61d232eadb879b41a0c2718c8e51586a0ea0b0d2870c2356e9b9a56a006068ef4c21848c5bc737660a4990262d058b3f5e23a9d0b4e04b55bcb0a04b47196428ac211ac8909a82a3084769b65099d2ea5a9a6e347964379c38bd0b7de42fa281ada96021516accbb2870b4e2e00d12526c9ccbf41f35481bbd93c08b745052bd839a6c42050988f4b3d79399a336a05b669d302b6212909129232bd91b900d09b74b5c35a389a537470deb25b600c65908f3d43f5f39aaeb978b67368b287b9c228a9b4efddbf6ad067ab5ee7861f74d3064398cd20143956d9144e72168ca2ec8566fa7b48c104a38a58a9ad2397285d7d4b3678ce6256b0a46b41c8ee8550e8437c189e6fb35155766be9a6ad8328e048e8 [2, 79] = true) := chain cert_315 (by decide +kernel)
private noncomputable def cert_317 : PLift (checkIrred 317 661 10 0x2663fd690e8836c12f8b090444d1248a71ec272085c3fca39a07e90c967e8060b4d58d23346c625905124570275d90105177d4a201e9565bb5a4e47dc3b230505a87f41669490989de19608336805182e7d9601e7ddee6f5f355e32221319a516735ef8d0985c8e76c46a3603848a57014e39b1e748d12620913390c9741c58037004335d0c7374ec021248d66447c3b2b0155e1e6540c552d437d16b0d28c2d1574c5909489281426954bf778cda4cab3795506e826946f2ad398a5c8a0e1244a11410c0675c050d0e6f62c7ec633ddfb2c026851c409c665fcd459a7728823099776d9125b85d8cdcf5c51f5d27b99ce58126a94d788a48599dd00bcc827a7e6f4211ce53280a0244fb39e357d22f730232ec33292420b9c08dd1589a20522014047d5714732df361e5501c6e0e1c8844822d4ec21cef2e621942770aa4c47d918066b2d62782a4b588c53443b4bdb53e9fe8d9020584592a08395234205e270289ae7e7a673564b8a184e8f830951ed16ca82591da30cf8fd554ed823f9c58758e3b2514864f79a2682a91 [317] = true) := chain cert_316 (by decide +kernel)
private noncomputable def cert_318 : PLift (checkIrred 318 1459 11 0x545f6673c6babd90b50313e3ca8fb59930178b27368b7d1e8b3594dc8927d49e2584029708fd0d83e8a4976d63fc8366114ba8c78205a018870f561984b966aec30792b455f64d04abc1154e04e0af07c2d17080c6ee4f98e1a03ac8e459b9a4380483aaafada08ac0ac887638e37cd43f6d99b1c8f72e31cf6a427387ee3c0c1a0b3516fccb95e3e50288866e5c5518579b0aacd10a91c30a5511393c94041dca478f19e584404672de21c7a026b0c439910a5636475955606b0e7da247cffe5bb373d91583c39522cb1c1a0d1a5f4510341c740059aa1db1ea8d10f5a189a432bbb2e4eacbe1442206ee320b49db5469ca30ab4686fc695448733a9708ff3fac869b4a269120c0659d57b149fe99c1ee452151b229281d9426c121375fdb3d0e558e361926f0924b78ae0e60d2588a98ab22aa733f6205ea1945aa9218185092392432698a34ccec4e607151a0220b88e0a8c692fd8145ebb48442699c5916981571826cabd7f3633fe982333369a5bfa7b08883e403be9fb19c53cec6cacd8e30ca55c551ae8a9b0694d290098032a03149a4bb54e25d978d4f5d29cfc0192c667d1f1de86ce39871f8d8e339f2386c3a54320 [2, 3, 53] = true) := chain cert_317 (by decide +kernel)
private noncomputable def cert_319 : PLift (checkIrred 319 283 9 0x4042d1505434089a7503008950f054bca55aa74f9147aa70f62568c5596f965c18ac5b82af1021b1ac44a4d26933d6ea954ae992053624d7c2112218142f63999a07d2ab0c33026694d6c4855bc51eae6c355c2ca1a3f86ac33ba88408278c2d23074a324aadc62899fa1e2c8062b0f5dc3d981b23194940022a641cf90f371b9112db595a794a3902e6b3341000b60cb8c1a6886c35409c2aafda6140c26866478c86d2a6c178a5865c3c040d45a0dbd0ceeb4d1f88e55418ac609a750899ecf38368221c07a606e5e29b44b8d4182fc4ad414a65ccb30d81c589b4a39de0076c06d9d08081a5acdf45c14d68a5916cf08f81b19e60f050b550dd74b89267279b7932ff5ba714815051cc6c2f4ea042f10792c8907b3640c467302c51f71101ae878ce69b90427c0a0594c985c868f8074f04030d58394c48575e044b8773c24096c30da285ce8582ec407969a35e442309ce203e1a3720a937aaf52c9e460cdce641f94c68c9 [11, 29] = true) := chain cert_318 (by decide +kernel)
private noncomputable def cert_320 : PLift (checkIrred 320 619 10 0x7e40d6cd3c0c1ab9097776456204807017a628af0710a0ae4f3e8b917c2e568ab9842c4a9fb106150c813864c501c0c40c6f8718354d926689b5b97d660db5346c28498260e472cb0825e11704f7b147748d30d5a21ee468cc2a6e4d18dc56978a35952f236675402d2198f1a8383897b038ce7f9b03da107bcaa099731ad2e5a9a38608e1f08e7b5f45c6022b8f529c163621b45c81299ae279f530e40609ec0aa1e7b84f1642a111d400267630ef0418586a617d9ab724f07dc665101a7ba1501062252133118c921c0105db8202e70c9d744298b1425a60935c7c010a39203f36d6d8019442e299000d8dcb275d4577d3638464799249098928487362229923e96652720008496f5e0934986b6e8fc28c4745e4b5a660564d61e871344a34ee1913a0d0bc5c5264c902699a9064aa4563812260a99753f1a86055d55730031d0254a2236ddf71f060700632d46a808b62f1d269e234584a844d001e0e3687e83172689aa0a8f981229355408b07231c01504463ce1887d7f0b06d835ac948950ce4053d680e4a45a584414ce55cfe [2, 5] = true) := chain cert_319 (by decide +kernel)
private noncomputable def cert_321 : PLift (checkIrred 321 29 5 0x6dc38d9dc6cb60472980923eb9cd5bc4392ed14fc357228f3113991bcc4322a1d1d98eb8c8c38b85c24e70836a64d0049c571846b5390a78c56084c51daa5b8b2750b96d53cee922488db24d982b2b8f1ac8663f29b5609bba1ae16d1a00e816958108214338e9e060ed9a730e70b43031909207dc6e8dc3a3ea51be1f8a1b8e21908025d1369b596595addb66aa834acb682e506c386090cfbec02c89e40a2ee0d9dc236c0d42d2b2151395366a926dc4978e4700aa796bb79524a1430a47a12e8d6397c8ae13930 [3, 107] = true) := chain cert_320 (by decide +kernel)
private noncomputable def cert_322 : PLift (checkIrred 322 1201 11 0x20da35286ca24934c2367e8c943c83238c412ab883084e68057b6989f915a3baaf830acb1b8a31dc9de2d6dd921a5f1be608523891d2845310942910655c9848862e9009d1206dc9d0aa4170641478481f47122194421e590ebc9266b03156a0171c221461ac2483de2ab9e2b8f6c5437382a9160ec9687292e12494538e7255c292423a8bb89f682208749d175e7109bb3179c19585bc0796a687008404a101dd35a31d23ccd988716f384829b7ac579a7ae2204979ad31e1a80b604085444994352cb4245c1faa2d386b44f0abc6071988a02f2f0ab4e10554c5185b53e93567352e1d11fe7f12a34a3720fd1c01860c5e1b5aa57ad1cda8c3b3e70785837802a6b47ba6b3d666c16304680da89ac9981b210129ff8e0f38aaa185091280c3614ea5822bb1f65a5f8a793e44ca4d6f2571568e9abb3a7ce708cc1f465f18029b63202f6a52bc87ce3d19528578a5546a477598b35be400476b2c9682351a9d23b07b004bd5b549938025e128e232266a44cad348f74a182f7e25988b0f05e0c1c6122a46d1317c8c69001e19737d05eb6d69c115704f9779786c51dcf3a58130c99a00ad2c84d55d1e9640e550b1f071a91875c9d5f86a0a709e [2, 7, 23] = true) := chain cert_321 (by decide +kernel)
private noncomputable def cert_323 : PLift (checkIrred 323 307 9 0x2492a603445e602f03824922c3b90860e94f32442ef5d4ac58dd7334028be47b08b0a28c2c1666216ada40e68c900c6191c2802cc51fb4c4e176a161f8e664964343a5722541113299496ac3fba150a1768adad2d47b54668c6401c3b13092418c15002b51266732e425322e8723a5b22934c45615bf03a5196b04a8fb5213d6e442e4c09a40254b1490f7003586c4604a456729288428425d17d990114230be93711d03cff27aecfa0c4c0e0711918b45bc849900cb0b30da32507b331912ea2660b8762c25c6ca0ea960689e428ac41d03c7a8f8371f5fbf5faef42960863e1ba91691213b905b2b7283e48022735006b47d0ede0612ab24f9100d9703efb7b8a844491433238b272945b6879239882c8571886896749a132d38f3c04c8678c0644e41c9a0985d0799dca51201d14a5c2dc661aad56818f87d42b11ca5460318de35593f594050cb5cec80091bcba5710bcc624e0aaf118ba1e19560cf303da2d20991a656f11f2ed7d0b [17, 19] = true) := chain cert_322 (by decide +kernel)
private noncomputable def cert_324 : PLift (checkIrred 324 11491 14 0x1808d269fee2f163d19f25d350b1147033f8356c4b2884f631ce280340c6272823144e5cb882254692c29c3e0ba2ab26386ca64c030d8f30325109e6b69d3612600854e0d7046ed06af51e2caf3b59a6800404515c9898224a0a1034d46fab1f067957dab7428fc656247a7770cfe7097b0e23c7c2eaa6406a92a0fd81eba57e7a67da62824d08d8c1fbc696a46ac84256040e6256a1930587d52ccc63d1ac88bc052525b475640a94b41d461c890740ee1da415164220946c999962ada0ce665a179a2c79c228e3671c9a09d6c1a5ca03780b986385495c15356cef39184e1d65bd1c0b2562f73730fa75130f063f58bd83bbc7067e409ab5ce05860d4e052926576178bcb103e763849076704215e6e8536d51292b43a6a5752b3433d5a258ce31b5f590b227466680eb8c6078f07380b3409d62106a07fb893a3a302d98f1d29795ed90566926e43f99c5467520cb993272233d888a948d0b483fa4f1a03d9f52411c345ac8134a2dac315d7d93c96bd5d846c4a3b346cb4626c549e35084bb860e7ec8e992ad94e1f7554ad71eae75c8536b4e993e4a8d64e9a5cdafd52490c61f9d743cb90667e0c9aba98122940a754fada2303140476a257e380eac15382e3c777e5c8473491a08e6a52bafe17e29fd1489b1412b7a3712595756a3646ddc5816c24f9403e91792d24997d1c16b74c0884448ab95b2cc681b26d7742a76008781a77e2f0c6332c94157a08942f66c92720b052e75c58855abd82481a0a76272ee8cd801160e787636e1ff49450d9e1ed32c9885 [2, 3] = true) := chain cert_323 (by decide +kernel)
private noncomputable def cert_325 : PLift (checkIrred 325 101 7 0xa91694e078d8c500be9e340d87052b85211acf85c66081d501a41c4c7b0dbd21f6c4ce1f542a5835061c10e1097bad01b55e82f9504f87b86148bd47c75ca478cd9d9a56c2df41382859f1e21532b29145b583bf3e4a54d310ae2e14a5142a96ed87bc545d2092e537a534ec6ac51f4e1ece0446436642ba9e5489e570561219906b9353ad324c2a14b882337ab428f38a6b4d9611588945e68d011e6a048b13108c548aa8e29baf12d5e61381821f137a031228c7ca2d2c6016095f99c9518bc0b6ec2453857480f0d830b18121424a95bd8d20315b082b403888c8b162ac1a6b7ed647c05d36103e5e22c319853841219762520d7d84923177630aa98a038c65e14f433689688891d43aaa026565d10c5c888af545832b5c6162a [5, 13] = true) := chain cert_324 (by decide +kernel)
private noncomputable def cert_326 : PLift (checkIrred 326 7 3 0x22d6b658554c88c564756b42c42e86a8caec816752205010dc0115352234697006206a438618a60e069443513a4646d95b534365d346d0c220d3d6e79dc98ac8d2d95a9aa4996d0c1d88a73386d15c85b72c27655eb2d76bd942b521c982cd5d9a5642a255301cc04331b226504f3aec8e4060c8bce0aea8f58da [2, 163] = true) := chain cert_325 (by decide +kernel)
private noncomputable def cert_327 : PLift (checkIrred 327 269 9 0xc1e41b46b9d3466602d9c633291048aef451c88ca12512076c81b2b54c8953b202eee35ac8acd9220306d05338b530b882b05569f36bbd5c8e031f1d83a1abd0242234bbd6825222418cc31ba2c6c3e1a3dd56e6502643cd4640e52304604301ce3029c4b20300828c01a7d2709245521c1c2905cb118e55524249220291e4a2f3719f1340885bd1946f4d100ee07279da007f2d9d5fed152b90a6430c254fab57b03cda336a07540f41298492941b9a45028420c4229e4d974e07881939fc748434062bd5394066963a1b022bf4d3cdd4ec5727d84c42b2f4fa79242645ca0110b9ced473acdc503289cca4b126b053ea37829d46a113238b09950924a6257a3f1e04e79814f4504e1d4dcab6d1796acd15bde04f458bc9d06a273e8b8055a8ed18556f145669c848cc54ef4a2f4d8574682168ed7e975710a053783904362fc4efa38af95a16161e5ba4a6804c8a4b4d8cdb8da643156a75770f5aaa66aa9884de2a2dd84345eac60e053b02d90ef [3, 109] = true) := chain cert_326 (by decide +kernel)
private noncomputable def cert_328 : PLift (checkIrred 328 2647 12 0x7630f13691cc8a19f439e66f33a8171c42d364f1c890188b2e58f60345b48248895708e52735b2a5658d97c2d36949e618769606d2d19f269d0605445e29bf6898922ae08053845e99f83a13c1d20b001671d3ee80449b4175533907b84939a09932e14c465d7db58b32e9f98c18bea4780d9271178760cd8213d77738b74706727f198a63883644f63522230960b0cc40f0e89e91822ed76e84c9670546f05347c566f35473e2223f47df47d8965892ee7a44bda176a617576a41e9e40a90c10b828da3159035a94d05671b5342c68d425f1403768851430770140e405e54d9cb5a14a05812763622449155e05613992ee4815050a674a7404662a82e400b2780105c675378738248302213d7745dc8865b647b9162356454ff9287ed6f17fd4e49c0715a533bd0b23862aa86aa224b47fb79032d58482f8a637d6438c87b625d75675c4995c58c83008718ce4af9f05256e05329a69a61687a31ee30370e9f28e4a481aa31e9d004108554012d89a67000f1db6d80973683b216d00b3c01ce94c7710397b03e6a030504de6d753689960285f37d2761af53d02a19040556f9e176c4f42ae4a59f01df2d97d338b1225d20bc182a2fa1303172c6503805289a27ba0e98076b94d35c49a49eb2f78f07ca6fe5cc2c764c34598b85407e5f898a56f2c81f82df50969443818c [2, 41] = true) := chain cert_327 (by decide +kernel)
private noncomputable def cert_329 : PLift (checkIrred 329 2297 12 0x4922340f86624d478f58550e7ea6f11e20fa5ba5de18c7851040fb20a79b0123421021f78df8e43c416e20f69d1fe33d55b8eb3f51b11f76905ca3171f176b7157651b38ab2e57985212be2df2d766d4442de81887119d05d5ba7ed69d82044d59311a8cb53f14d6a74432028e53e45f50332bb06737851887373b03e5a389d13d36c76482323202020b89c1f23308f21526975cc8a158e5e426f68107c33579200d12d7b741a10f6450821cc71414082a1e43a517164b6ae3d40fc2137c333176e4203b17c82305df3f31b23453f91010da09d04223208980f7bc7057095735ef6318628a850d41b56d3975494f78487ec49920a40b1f16426747df67e1f20e506e10b2e14e03058ee8ae1f72d82315042627f319a8464056765f10f256229575a6338198374bb6618e65061551f268a7a600c0ce5624de60979380365b78a12115f3288c368109686e5623a33e884462e7123df43a5a639a8966e84a26b64698b47d060d8a167c36e8298684d82034440a376b2965f87af49f00a77e19526b85e6f46f97400370031181a884a7c68be4415431323aa0e355533f87471b19b4946450253eb6803720dc25852f72d5754b98de56f8422d06e27fd3bc5fc0fd43a31e65913c6021f41be10837a7857c253b75d17e7fb16003829884c30e4b60cb5d966d407871372525829312030 [7, 47] = true) := chain cert_328 (by decide +kernel)
private noncomputable def cert_330 : PLift (checkIrred 330 2699 12 0x99e3c85e597295e9fa2725bb7fc5eb5626485bd6728de86990946f8215943e2a3a61825d98259963e0a905378f0f31b643a6985f79e92da5c932378d42a4534112c529556b1a1813384a004b44746e671e6fc5ba97101a41313172fa706bd53a6c21224ba161a5c8390c58213a815004898000c0418fd1eda0487f01961c4f019138604e48375e68a0ed7e7a3e85821171c937744a8923028f3966321768809db6cf6415630bb08f5833518f71838e510492a6312022df6762e32282cc29a84e43c0050019fa36b0c68ff7b30a5840065069a151ef58e60247c15d58ba4b6cf6016366e33a41b072808e0a35cc80f44572e3e93f854e8ed0f224d148987474a584652a24220d040b27926934917a09c66e2aa21102311639287f74a032a452092ec1a05d32037240b805b9cf68f7b52a89ef96672d79a01b094a513de0086e30e07f95536648cc24b2789491a836e6823796f686c4392935e025580207a4766d6a5f92302686f6b775f12d9464899777c99d58991e64da03386781c7c942c29831445f50d2049087491bd2d209e16036c5514022502322ae5426732674bb85427f38f166315a0a3a4394676a546a40128230245176cc67b20189887f687a472ef7ee6b99ff83075b0ed7cb80d2d624b7398e656197085a5f432c5f275990187b3377a88ba0447415a639705739059b [2, 3, 5, 11] = true) := chain cert_329 (by decide +kernel)
private noncomputable def cert_331 : PLift (checkIrred 331 257 9 0xe406ef1b1f54c764c941368c6401d42e4680b56abf5b398802c000844a5206169b4ec023d9a4d83c9897e2423a000815643fd76b2378ad509e4a100c2f3480cdaacf6296d50e546295d80641bd55a1e3409c4078641c46e0715160b63c7badd164e799f9d4b54ca94329469979d8411532cc0d36628d86f9690c5a4a00db6d62e231adc5601499a856e641b008aed63af8905d582d84cf92d3312ae06e298a4af19b950a7a2d1c9708d3f154a047421a8aacd4a18d6644579b07ae02b298f4374e1ccae3b4d29060f52906c6cd01f3701ad13ca8cf8f33300c52b24a08510ab39160ae846c0c5a6e37f94ca0ff79bc9ae7c31118200e5e12d8abe80130f05e7f2793aac0092c14a53604450f067811a8a6049f40e4b0ca984e4c6334d6201350ec2ebe13b29522d4d32c5ae959bbc461c66ae8f41e0318dd8661331572c23f90db65934bacfae8691c44cca2fbf08cb764c006293231551e15079449e173114cf6a44fa7534881b141e86a1d358ac717033de017 [331] = true) := chain cert_330 (by decide +kernel)
private noncomputable def cert_332 : PLift (checkIrred 332 199 8 0x6b11519716a2848d32c684b45f7b68a98c04b7395fb072937d7392bf7954302a3271967b35c1c56d6f2a137052905650a2bf8191a0b29a4dada643846127491f4c4e5697b23a32662b345fbf9e0c9dc438192a316115948f31bf124a4c2fc4674385745a0f04b12e6ab6562d67bd604b0903b1bda06fa50e5d28935e020891913374762c3c92c3499a56b5438ca7772b450ea26f7436a465c347910315716d64a18c974c8b06217b9a703b4484501a10250e0e177e35066f100f7875bdb018766564323b8553ba72a73d3c2fb3743f262c57ac64a7b3006e86a2c0421f27133d3a71a6b67c9782b77b36a02d2d52207e4f631746ba066b529b6e796d02801b984342894a4410c57947337478c603b169783e8ea843525f920512b92fb428393a8c03175f88786427655bc4630121b35959411971775b20b0722720be058782a32317b967988a8d97576557c4 [2, 83] = true) := chain cert_331 (by decide +kernel)
private noncomputable def cert_333 : PLift (checkIrred 333 211 8 0x10072f00aa214ca6c361a98b4d9b9391002c415497497639ac3a4350421bc152d00d3a48d116a8036ea4984c6626bed0b12f98c3695d59bb431b697d191e7103a51442c4d287472787b3afb87b075d3e25ad450e6fb52d19992d2e3491cd5fce406fa267998f37b753214483511706cc4b9e224d74274fb690c1b43380134da54f201c508385bf5633477e0a10c61c3f2a845a6d1f64d2004899a910191eb3af7f38085d9a87c47e841319b8610397c4554ed2bb70504a8c02103c7a09267575716304c52b33820f94a166b8a41bb52f0b2f2f1d9eac03d21575d0731d78bf4dbdafbed280a01dd18b58b1b7276bc167393bc8b48b2e0aa6b1383b217a2b6c82cdae36269b51740a4593911d43bcc73e450c4a75aa9551b025b394be1f3eb12cc57b31680d4f488a9abda952018e0a9a9bce9cbf40ad5883893875cd1b0f7877d232b5bc5fce2b85ca67219e65 [3, 37] = true) := chain cert_332 (by decide +kernel)
private noncomputable def cert_334 : PLift (checkIrred 334 433 9 0x182ac7d5e2910d404966a9f7a4f94d904b1e8917b9645745649a5340384626ae866f09a8d84e01f0e8d6b40ce1e4496b3d90b4ce6ad7f53a2434de92aab8015d0c6a69c604ad1ab9e160937e75a036304664009078186689d6bc227319655cf70c908d67844270a0148a1cd0312e15337d8803cd1ea9f10d222c12e1bbb6e82145dd4dfe7b96e76fa7a90ba9fd7bade3e7226c69e05c4ec2d37074604e0f176100e7abafad6b45d2c88a9c89851825f10e5922be0648fbb9aa8b27aba3e4cb9015c14e9e80832f4fd525a43ca28c6ba689046b7219567a94cae12282e420ab2cc2cae3d33bde1e746fbb96437b749cbc210c86a620fd83199cb900d72311aad95aa07d7542d517ece9c6aa06849556d50c3890683ac0cfcab0eafce30e4e20bb5b920775af598f40c58a0c6863ec9291cf30c743251afd4ad27bae2ba8b118e73acc880f5f412c68175f3008882a92f3b5c0a2b7985c46147bf9445ca07e889bac34db26d6b43d5caf2d4c957a88bdae0de6f8c583ae384b [2, 167] = true) := chain cert_333 (by decide +kernel)
private noncomputable def cert_335 : PLift (checkIrred 335 1609 11 0x65561a16b42e2803b3d715478c137c9a110207832862c489ebe22d1186079ef9bc5bd31d7d0ae7f10db7d5f8f5d34c56858f38dd571b00e44b94ec15ebf14a2abc258d40cd295c0794218b9ad0f0ab5a5e80ea4e161a53af02ee528aa6b2a2478235bf325464906a70e2309681e34185c54419d16b202af1304a5d3874308c022404740e2fe3a0ba36436580e296e6bfa7310317f426f1aa5a313319f2529bedb18d2500feed97b5b57e2a1e91c7760802e90b5dc1c539f6b9169e36986d74c0f3dac0c28233055eb3ab932ed5c321a1e2f551e8b067c80a2c61c4776b1520e4a9b4a97d0d752017e673354b525614ab7c6c717042b9bc8ba8a80204ce720e24706a5139dba7d03e8298f32157270afc8894e452548e324051c6778e884f735710b741f395aaad181ed5ab0d3761614217ccc3cc0f912a1fc883c9d8d8743eb341f614c6244df240e55d27d7c5a198065d89a8bbee39a6cd01be20bc621e0c044e0942c96716708e634c5b73c8a58a0be62ca13b534c961b282469cc3f1336a9ff7f20d3cb748334f6e45a2774874db99f251c05800ae729c5e0d7414e39cfb6115ec9ab74fa34564ccb0ce6898284b25935919d71513052230dd1405f608959031c286b2855cf19c7730e4a7 [5, 67] = true) := chain cert_334 (by decide +kernel)
private noncomputable def cert_336 : PLift (checkIrred 336 467 9 0x11b0caa0f6bc8e1cf707a136c429cb41fb069c32f3cb1d243c087abc03a8cea4e1028e2ea3e27490f07690f27764e344212dfe415021a9120ce552f67b6362ad619804d39a90e262d89af3ad9ab8b807453c8e0e7751232778c49bc112464070d8f4d1aaab402708a81ac14073b437b5304ad308472ddcb918bb2ca4d79a6cd77a039314c1a18ea6dcd9f7ca48d1cb503d0a2fa7fb0bf122a1d4d71ef31bb82da42b6a8e1dc5f24aae6b43006cd8e5397cad52a48331e8453a4f47361b84f34b4061b71da022d9d9d700738aa1a7badbdf43ccb04ef92e0e68d2a289f87dbe32485212e6940b35905a1a5c3391e36de3444dc64db7768045f8717a8a834ecb2221dd38d4024994d4033d96c8a62c72712a9c18b86252530f220bccfa14214924506e4e0672cdc6c43223a56f234782fb4b207363deb1283f030e3bd6ba5c82195bc5325c91c5b5457201fc3ebf0d90d43515741356e62d36f267f2c9f80f35cb2ecea075cc452526866d6bf08449a6cfbdbdcc0b7b6e4d983079 [2, 3, 7] = true) := chain cert_335 (by decide +kernel)
private noncomputable def cert_337 : PLift (checkIrred 337 487 9 0xb7e0efea39fdc35a2b84a54684f0a45eafbc8bb496a1aa63c76151710ca8383625b73c0c470f6921d4b9b6e35c70dc2adb94369cc247c6bbb9689430d0e13116b5d14c151d775616f00217e042158d6a01de9c7780ac1d9c51d38d66d9ccc72073083b535e6db4268a0743b38d8ae2ecece83b44c2c8ca1a1dcf078e2af5927a49ac360bf0a46be0d88cacc4a41f21359dbf2ccdc7f83778ccec2c70b2f5c8d07456024f769d7b8a1725da96c35ca2fc39c75f9bc392425362e2b1cdb08c6e761879f5b681d9e4c60a5a2eab15907c9b142534d64c6c08b376680fa6787d9af290102cb97556d91e5f622d4b8fe61507db9a2a7a762c1e233dd74e824c4852a85336d985e4126ce4f45a2e988637853c782e161cbb3e57601fd6af8102ddb38fdf2d99a8075f338f549077776f61a7df9a1337a55bec44bac95cc25d40689ea37956d7ac857a11299cb32c6d7ec9293d7a1564e86b6388eaad35d86943af44dc31ba560abce75315d47226b9f15b1d265e5a3ce32b18f4e880ceed [337] = true) := chain cert_336 (by decide +kernel)
private noncomputable def cert_338 : PLift (checkIrred 338 53 6 0x617a18be809980b53420c390d0c40dae309e7a3bdda81ba990f289a03b03866a993665e4b9342424cd1e101846c7294052015a3df828a4a4855e5c23202cb2beb1e4968c6590735fcde2c76c90837327920998258d70c3269c83c8a18d28494869c19291f10a16d390bedb97cd50d99332922981cda623c5cd63741151a28944098430e20b134f4633eabf3661993c14b972635ca9ca25ab970ec06a9c43c4419296ca1806115b6d268bcd15e6cd12ed101e77230097cbbefc6f8d08e09ef0681dacd620ac49969cb41942837e52919e528cad3a2a440066c22740864133c53bc00ed6c689e3a818e26849e4a1a568f04de0568524c54af3b1580d2f0e4 [2, 13] = true) := chain cert_337 (by decide +kernel)
private noncomputable def cert_339 : PLift (checkIrred 339 3613 12 0x15856d346d8b41c8fa9177e9be17dd73679744e316167689394516453a7631a80d8ae1d0266af10dd52b9af983b30057bd445d22043fb23be2b725102d033a038b196340268553ac7c740baa689537b008d4e4d2e115bacd9741a013408cd294a3965c6050cac288085d36e60fdc4a0152666af13e747d36828531b2a3284f42ebaccc645099cdca94861823b41d2e166d744f10c911a9c5f62fa83d5b1a6da8c0d077cd563279a932e329ba2378b4b8557e90831ead509f43832c27a64fc271888821242d1b8b503124bd678673d15a42e7b608922b0d85090220930896abfde6240a0b0e4b518cfb931f718d457464122dc013dc536d348a765c81cf0694a4627d1610835c169841e03945d92d4fd4ccdefc3935e47eb6e699dbd2ba0b65cf3ae44bcfb28151603bc085b344467cc04af768951d4cd44ab5865fd99393b0292618cb9db473a2a4dde8549b30ae4d4c96b021d8433a1633a873f7f2dda0d8730e127c4b821e261f6988ce9da519542a6b054a5c8abbe978c01b55e45dccf69ea2ab148778ad9a4d40c453b69b451e7117ca1a8050be4983be28870053a84e36f782fb88d60b97157d901fab380f4bb59e607cdee08bc367b51853d666e3b3678be44eab07326a606900aa766a2b83526b10f73bafd4b4b7d10dddf2360a923d25b1f16b3b84a6bc174868c28906a3001dc632437080e82e09f65a2ee [3, 113] = true) := chain cert_338 (by decide +kernel)
private noncomputable def cert_340 : PLift (checkIrred 340 2017 11 0x438641073ec51b63f545e64281bfcce88f7a6be68a662f7eec11b992e42f5a19dbc3f91cf733071f79f7fc43784b1b4aa41b37c98fe5ae86c4281797690eb764f8af346f8a3fc0999ef7c8c477cef23525e4b9cbe66fcceed48c3fe7066817edbb747d5f532afad0898032332c88c902774f27d7b312112660007c29ead17cd10de9c96a93e6aee213a96a07ed6f7fa064d11feb525a8998a0065d31c3830a44952d29f446497b218d948774b78719582ad0f66a9a260ea47a5e93db0ce03136a89bb397f076ac0f8b744ac19da140ea4b3ed225260219fc727b26e7e5a0ea304d0052bc8c394f8a2270f70d810c2bc3f0e8f442b754729932c66f1bb3b8d57e696758179053ddee85469630da9cf8b3c6d1d66f874618be134503282176811680c96e3c0080d82d891e0ae6bd2745e6c64f001ef86527d09ede02bc14ac137797ae2fee29383d8a9badf1a001b7e54e4a18470da4a0d837ea58cc2efc674e22b68b7e75f58995d0ef8715ad863a4865a72abacb373911bf60c661b4c36de9cbedbfe461184ac37ff1e49248cdab03961b66750416df1a2cf91a4f0e8735e1ccaee5723e3a4d27e5930a2014b63d3a09c1569000c8e747d99a8c51b7828299e1dc5d02a578f0aaa42de6ed4d41d7bea249212bd [2, 5, 17] = true) := chain cert_339 (by decide +kernel)
private noncomputable def cert_341 : PLift (checkIrred 341 179 8 0x156118aa322d9b7944987271125e78229711a45e849cad405275665e880f7f540760a7523241628d858691823e988c25241e2288785e027a98086da40d8c727056aa299f444c239492349a9d6e7e78567f56098d87598843786664996893373d1c7bad3b251b424c8d583c2c8b5e7d9063af632c930f3b792778353c899097631fb157113cab48a44787250d55823f1e26716f22903c9fa14f7d0c78aca13338aa2a2f208d470a8f1ea283ab4da5a344401d4ba81a7e9296568a0912546a274c079f9ca86f4e7e55aa6f565e1615290a07501f1c029f4e686531a42c657348905c877b177214934737668c045179440f4d861e5a11663f778409b111733d265c689250802e0712055287959a162551792e4c3d6f33b0112386497d973b9e777f2f5ba4a547a8af3f3561124761ab082229068513af2c522e5467b13e1a657939aa195b0e5103a1821c491a140f0a3641349d213734 [11, 31] = true) := chain cert_340 (by decide +kernel)
private noncomputable def cert_342 : PLift (checkIrred 342 3617 12 0xc2674771abb803e59a64b07716196f26860c4daa367fc1e3124299c9c9cf3a8a871850a9ddfab1d815e81c51253cb25cd3e65f38d445b4c7e0d29dad522db4a3aba744ca209df34917d791223a1bc8a6c2770a8462136f69b02778c1bd840a7f15f083ae704b3dd190b17368a1523eada968a94d4ed1a2d236b3b30dd7976eb6d1bbb053d04be3a1faeeac0c1a91493b71791271cb8647a76c7921459a73229ab7aac672d15b631fa301714e81ee9f3152915df04fe9986db7c0ab815758e68a8115069a7d549b2c2cda257490a2530136f8ce0cef3b31605a410918e831c9c186892169d7e282039869445c602ffd7c4a7d3f6dc41145eceda51bd408b820d1a2ee89b4122eb2a9a16b8100050868dc7c3687ad3411ddb89d58d4b28f832a400dc6d158e64b685446bd526b5205967ba54b786bba2172d22d78f8d7d2683dd9e2a0056c8ffd7a58759340add242502be19c04cb078eadb8f7b494a2c403468f208270c4ac60f52c4c613eb2008220320e3d280c5ceb9f2bca664f7ccc5d5de2d9e3268195b24bf6323b627b324d2c12eb8addd06d2a0ca1dc1ade9fa178780d350db06eb74209a4a6c86e927966ed272dd496d887b73610d1dd0d03745505d4908a39808bb3cad36925930eb6be0af94fd4ac2908e15364bb29129ce80f06fa638a06ad7419468a082d17d70500b316c18796d5c6045080bad6245464114cfe18 [2, 3, 19] = true) := chain cert_341 (by decide +kernel)
private noncomputable def cert_343 : PLift (checkIrred 343 251 8 0xf3cd0f77e658325481986c0338708bc77f80cba0d6c81336bf63ce9fda2cc9cf9455568b6ba8b6a824906f3b6933284e0372c315faea52f533ef67d8944eb839b0a7e150f6337025ae4a37e5ad6cf10b253de09a8d0508b44167c2016e2300d6a22fc6c07367714519cbe3628b7b7ce7980e32d47e23b360373e39133fe17f904caf8e375a68691ceec91dbdef08a94f1b3bf8ca5b8dd13c4cae0abc890060f95fca1c248326541f595f1a6e893e8f67d586f98b8eca5ed8ab38ddf17f033304289a9665261eb29e83293772dc33c81199fa375739f71087ad71ba8ef2a4d4f8b272e946d6a295c57a1de1b1cbc4f49c48cc3d2e886b3c4fbccbba512b36e6b7d63c17473991f9cf2a4b4603bf4323e07dad9858078bd4907942e25cee902a0f7e2fcd31193d96be9a66d727471788e1e7c5cedfa3bfe3c8a667fa13e8d63e619f92fa9d4908ca993264a49df73a6b9e4bc09755705cb1 [7] = true) := chain cert_342 (by decide +kernel)
private noncomputable def cert_344 : PLift (checkIrred 344 15787 14 0x11578f60535aae7214883eccd68a6926e4981ed1dc22ee8c5988a3716f4f2de65186347509d6acaab76ebdef211574ad418e77581a06fd108e8c42ed0405aff4c4e4b96ae373366dc9ce878937c5d7aa0b542bef592f3a4b930f79bb0ca6fe45b6589d24e1355cdcdf7cd9e15e31a607e59a9a083eb9ac73e2e490cc068c6e6b8ee749b3e8c54a3fe1f5df43a04caf9887ae35928b20c7be98ed2241f2083959c9373706f2b2ba6fa9372286ac5fc445a1c2b6a7f2067e4323f6cae4da404c5be14ae52f0a884c1f2b91d29c6f60a4158385d2a99f965d3825af7ad9d25c1821652bd541384d618e8391d1beb1224b594571fa24ab202f7994881f033ef9e89129905e8eff25616e8e6d401c18799a1445aab8640d2969511257d308c1aad70ef12f1b5f5bd062494f94483a8e54847b455c1b1ed8a233f95f454f3070a22567f1e50051de5d1b9fcf6475065eeb67805b7a28252401f8ef100c406144054d28271489e205e8317e0c25e912493c084b1d73638e2594f2a306b7665e6b7da8b4528a286a093d170f597ad556889952d7b9edce6e5fc1c3e382aec342ee44b086732dcde0efe8e9f4690fe7b2d0419a001eac340825347b7b758e66e7c0dd3d08b99bd6505289736457c3e550f7476ad14536e30404c3cd13f7280e3a40cb96b6f5fbb3abd8e3826f70dae93e695a059af9cafd783451077a275f9a1443ce09f2c816e50b717a9c8952b54876f716fd20f328b4d13f627a0dd1df7b5618711eb8cc1fa27b117e9447cfa4354f9b6c3ba6802c57882a8eb3be76292f2cc3df78498ad178aeca816466b3a5490b1f242eb9572eebbd841d1b2df19e [2, 43] = true) := chain cert_343 (by decide +kernel)
private noncomputable def cert_345 : PLift (checkIrred 345 3613 12 0x3b3b955231c8b886ffa1b8a86bb7ac5634d51895f7b1d6d2c6c678dc10449483034e81d5d925902d892d3104aac7c3f12efcaaa1b38f6acd1c9d8d9cd6555841054697669a72a65ec37688187c98bc8da7dff1fb1125c2b422f9764517cccb26b7d5b9aff90b8de013c946b2a6cc75216bd6c337f236228a5045470ddaee5837f60cd91f81640e0ee80214a85a8867a5e03c569a93d59d1d791fdc84a6f7104d391f8fb0627bc79cbaa51a8c9993dc31686c41d35dbc5eaf42ae6134eb802a0f4606679d877866210da6a6671057e1616ca98571dc77b2b435d6934de74ede3c296e07d90472b7cc90bf991387ab89628bc8cd8c71f99a0cc76a0d5d11c1aa71810f6c791812f412d79c386390544a38d75f8c453fa7fc34bca3aec0366e5a7c18f5fcbf40a921f39d7f05863359e59c04ee0e8ca2ad863b17b46ec3119d15f58f58c4e3401a12ba9486a2f5269250029b03d72df164c6904c8faab137c85cc8dca7260d25d02c47bb88607d5367a75d4a0faca1a5093d69924e3f808f2d888ea4cc736be4ce955c698544af81daad1e91eeada2dd534b1a9529ee4a9490c2f6980925e05cbba9d6370160048d5d984bc1e251074aaeceed8bbdd5e14d59d38ed2ad5c76596eb3b7332147ddc499cf4ba9d07ca22062d4685dbd5002f17eb0b7d4b9fa87cdf756d85a70823586286c2ad4974163f114931278813027f79183390f84216d171 [3, 5, 23] = true) := chain cert_344 (by decide +kernel)
private noncomputable def cert_346 : PLift (checkIrred 346 4441 13 0x2a502b28a1661cbc9955aeab14c844ec4310f9211cc63407287159250e4c00c3da442fe1a41489656ecd5992c44bc46db28f2f540623312a638652461907b1a18110a68516a26a4ede92208393b0c7ab056f2a465c9e51144ec12968e2310f09a689f6bdc1c03e8d3aa91330b094d4b23803de16d04aa4464a60e3cc4ed6b02d0d183d60c9538a621e4e5072af942e1e845f59a0ae425e53842aac61af50447edc4ddcc10b870814e0d8e0621d316a80d47c85042848f4865473dbb31e5ec081efabcc55a7ab82d09a99c2dea83b0168b582450ce8441cd60e4642285cc950e902632e13ac5bb2583e3c73223c4713b8c96a1170adabd4ffe0a229a0498fe08a1329b0bd1dea7b0b080b1e38e2b72c90e57eccef42ea001ab0431849260567063b3329cec8b62ac2513801f5240b066084ddea6f00cc3a68468126805b188f001a21982bbc38065f61c31151e6e8d42281555e084b06aba9da7a736829ad8d032f316378c747bc6577a4978dfcef622ea1ca0a529fb0ce2f09a50fb55f7bff8c560255f483fd268beb5620aed814fc761fa1d51428ec82aaf2032636e0e51960dc2baf30839c9bdae9631c4485d2cb3b28d9360d48e7a772427c90e7a8248b3899fe02a87bb20ddaec3f12bc5521864a37d31891bbe5a72791d860eeee328218bd552d1829db45c0f801567d21a9768bf951a3ce88207a2320399c34ec213fea350ced0b366e1624cf0e194f72825c5a8365dd04eda142901322b2d9d487b2d8acf9a22096781a764f52131315a2f0c81137 [2, 173] = true) := chain cert_345 (by decide +kernel)
private noncomputable def cert_347 : PLift (checkIrred 347 4219 13 0x27c02a0207f327500ba8ef1159969868f8d79796f99426b851fbea1cc88003d70bf154cfcd6e935d514462c6bb9141c7c35a2d62afdd1462f6568078cdec050c82c71d3819a3b98f953b102c1fc18f12e6b0b5d9ba007808cd2a984a0140ea20a4a3f4fb20841d41c48b54044761c1584c6ec2828067d2986dc120bd1168803c5da040cdb8eba5f98de1de4d7906f024c5b05df4b020cc350d2614d86d812a0ab223b8fcbce26d58d923971f0753f435c854c6591143b04dd411e7b11d644f89f682fb810d0d05d29a24257c42d443e18ccbbe3de1aeb02d280d2d3e718d84f200d0ba1ec0a32cb20baa5acf54d7f20a0b614528c235eaae5bf88bd77286e91ac57d53382bc00abf8562a14c7001025791e407585e86f22c9074caa753a10e078003f61a143d5a803f2b9ba9db9654327728008a0cbc6acbf451da7c94eb3b1c98a4e44cc3db138e659136185d4b0ffe00b90f94c103e58b3b64d6eaba769ab3ca6aedb19b9948a82302642afa424ad8745f2c9d87096751c1cd400e04658d8bb024af281a09ea5de05fc1cc37201bab3838c996daba84f01a3d3a0568b66fc2b092c28867d1a11857e8b448138c8dfa4eb4913fbc72a97b63eb89023f02c6d20194f0ace03cb05ac2709d5112b5d0dd4199073309c7f24304d90fe0cd648c4a5b8018e0b6d1fcc17124494b6ef1fac4843f927e9afc0a21174122bfdaa80ac4ad15d53d210b135bd453b4fe646fa7e85caa49462272072c9d544c002939101523e9df4e0ce7872b10e50c42784e79831436ebe [347] = true) := chain cert_346 (by decide +kernel)
private noncomputable def cert_348 : PLift (checkIrred 348 347 9 0xa4004b8e45301244703ba11a2890fada683a39430474b0b516152a97541f82248b6648b595170ba8098141a21f67960326f94bb4f666221bdd463040ecaa7f09921f299959bca24161558c61c0c1667e2f7e2924ad973069627b03d405ce293be43282558a8684b7d364925f37bd96e391e8a952d45614198cf752d4c8deaa51865462eb848a6553bd9709f31505020d3a134df2118a986eae6e039288c25435cf3d360247a9895539ec6eac52922a71f27cdef470010661999be5f4e66bc2675175aaa1a2058209a64034d0ba54ea98c3424b39391634028504cf86a11868c623323a50a6aa7998da11738ae1e4b0a3767aa20e18e5d37ac048e4948e26c608284a21a14b3e136206d58381b70eac2b2421105aa87c0c9d894ccd63743e2278449d8ac496c0a5414970c3cb48221b0cc8b39f801e6263542a2141569148f4295cde294a8f9b57406728b490d7a982aa0294c115005b09b085f3f963f04f4b493d9d2dd511611117a0cb9a1382aa4cb4378c1ea7ad32ea686e4a973c95c91279f01f01894b9714a [2, 3, 29] = true) := chain cert_347 (by decide +kernel)
private noncomputable def cert_349 : PLift (checkIrred 349 379 9 0x177afdb06c4c72221c27211dd04c6896be834485ddd0e4e5721651c8c90c6256ba37544334389a21f90ba25b08d1767561b4ac18cd4567784832e8657d25058a028b8986e062bbc772c728547976899f24923764f1e2a4bc86625654ba88a44648a9455777c1e86746155a6a11e482c5e531862a4f2770ca2cf268b996ad8e72cb31752f6110d7f7069b1016a13a33a3b512d06dd8b06bdd4d2b71156180700ed22b21f5442430be30a50b819159f0ca874adb57b67a786d1c6c24c69ec5da8152104617362a0ee2b9d0c4fb2914cca38b5dd1b06c61939b76a9acf9c91216cb0350657089902d39ca9ac075baba787956476512eae40556fd309027b3b0ba01f91d749f200cb5ac3ce31bb7130e708221124cf75c5c858ddab3b134b6322c190566cc757441a55883e10199b1baee5e865d171588a4c0221f82ce2598c0cd953516302900490409f22669c7ab124171a252e45ecf0d0e11bd6a82600107036cba85d1f078a254c5d100517d2c57789a02d48a051d56935b28d58ff5abb8a44538a406b226a186ef34 [349] = true) := chain cert_348 (by decide +kernel)
private noncomputable def cert_350 : PLift (checkIrred 350 197 8 0x609477be6c1d3c64b6603fb87f052445a572af714c718c316153a7637d97a498a3ae24c3b54750029e202c306d6a343a708e04462b35293869452a0c887f1a3c8b3f8d6f1680aa02b181937e317f67692b9e5f3e359d7e136b691b86166c7a16504fc147b74f89a2ba43801c244f0f825f019c162f71254b6c3c8b7ac15f5c2e2669c048a0403f79673f94ad4912336d351b525996a21cbe927db6a8379c8e1b071712813f537b91c331627c5313387b192b8d4989734b0f4a2e4c39155aa455a6461835a254b2985089085144ac443bb12cba1b54b523817a4049ae967613b918446b008924444eabaf55b80504935c8832116519643d7ab3217ea00b2e71153780141d7a24862882777d5e4170632521a72343b1715a90a4a41925a27845bc0a352a3c82430e2b8575665d170a1692b0094f4d27aa59682254ae516b32586aae313d7e142d8da7be551a99b3b38d8e9916434aa7755d437ec45329a59f [2, 5, 7] = true) := chain cert_349 (by decide +kernel)
private noncomputable def cert_351 : PLift (checkIrred 351 409 9 0xd8953a60ae659224028064ac20c4d79243b3feb699871dc1528408e1df64361c140282a97e8522988c1f78a583ad391e3009b22891c15f1079ac3b406a8616129367740253c878ad0424a5bfa8d1e182fbba66829d463112a5e96f1c485628c261d50a95b01f2a5da2510941b9e6917b0bc513031ccad047388e2923c73cba5b0490648cd29383285cf483379fd4c0626575448d2b2772858db0c0ec72101ca781a5521398751911c952631ef1647e56ce96cb6ce5517c39bc5b00e32929017bc13d70608819cc1c0d7d1a2ab6534d2e989faebc60abbad062f4494565d56f8570d96a3a23831258892088c87a2ccd0f3141843d9e7127c27319102615be81578e6899528dacf0e9081b862b891072cc6d5f614ca58232c59970be992cc22373be06c187905331d0e3d55b56063f1a038b0a9b2b8910d484c495c826767e424b28ebb79daa706abac6096117da72492c2e8747798c749e348d141da9c560c5f2583ba1a4eff8abc64004dda2e272b90abadaca8e0d5a9a4fe82af8846d5b952e6bb38315d5248d3213e40 [3, 13] = true) := chain cert_350 (by decide +kernel)
private noncomputable def cert_352 : PLift (checkIrred 352 401 9 0x739a82e2b980261f87c108568a30fcf1b90c4197c107b14a0aaf5f571f5351a53a0cdc919ccc8bae0b1dcd3a4704531d7463a634ce56b15187ceb5419a0031b8b3916935cca12c30082faf7356fcf5d4e83cc6d409331372935b4493254dc899b16b8dabd11dd6a31298e36cc048e7a03a5255dc74c6832dcf377621eb2345490e64f36b3418c62f4b0cf563e3f2d350848c92f376a417182e542069e2dae1cd50231b8e62157800c0622d2e858572786aae2c999ac12b45ba04e684a3a69b21d544dab9b402c13b550eb1edace85a770e556eb696148ee99c30dbab2600b2d0993f049c6a42a005866dae0410e6d9b19dc615452b9bc3f54145b8f96c265081bb9247109d840999156318d16764c50b5ec6cad1a2b8c73ba786b76185556aef510dc434ec3d48f46c11a6d3b378f384ef1583d1a0a3ab3df83a5b968f8494436a8045800808146757f8c5b43a2843856e11d4f0f74d56a50ee1c29979f89041a2c12fe469c12130b9b7ab0263f81d337eaf5fa5358afb6ea546a7008fb762d37070ab8fa34e785b4059dd19 [2, 11] = true) := chain cert_351 (by decide +kernel)
private noncomputable def cert_353 : PLift (checkIrred 353 349 9 0xd23b13c7ce98c9fe6217692a4d46428c16665b753ed9b540f84961241a090fae0528ee94a399ca19d0681aa61a55122a64e1c1c1c281287e56214b49abd984d155b5e814344bb29ed73f56e73072bb6484383b8e842f4a23f0947620a95f450269526c7e4e915550d1a8c1134ca3a3a74b95c3f494d93ba7e4af031a35665a98a444c04a137e9f517899224e216364a8cca5290be8319b4a1e139a449d8e2424d9dae65b4d98f580cd2e1ca1671cdf6b80ca7dd4010d3fd6f5061d259d39900111d4f5c8083e265fc9d306f2036671590e07a00ca753c9ef133b040247063b4a1f0d46021374aa5cf516df46bfc1b191a23482db070b895443314e4d2e7a1a182940a31e86f6a42a4020f950e056c92bcf1f13c7cd280a1d31945d81b1f0c96e9f5883c88bc2a506780f950e407528085db6b9a68569d23839da9e0b770115b4d5c9645a6389a7a855c17c95b0e9a59ac26fb24146a4fb4211638b317d519d1f61329cf22870f2905380289aeb0102d01d22128944aca160c8854d91a6dec0a44d6dcb028d19cea382c4e07134 [353] = true) := chain cert_352 (by decide +kernel)
private noncomputable def cert_354 : PLift (checkIrred 354 883 10 0x89dda766018776db4812c84c101156c64e03fa622271203efa5227e4f14e9f0b2868fbcfaf58f434340d50fc107d9bb6cab4ae740bd8f3522afb52a17edf52060eb685b36499c7862058c84740d2875d6e9801751114dab49a9448acab40802cd2bae62825d62795920eedb6b25d1c4dc815fb6162ad740940ab04b485ca4c1c29e405c1b309aa1e15995a09c8d327c7319108011229a2582982d11341ba5e656146dc7b568862501cc213cfdb9a6c4c2403527b7580e5a4563d004b3845d4541564c54941298aa085ad9bcc684fce247ae55c472015e2d8e88abdc62957cd944ed61066fac51dc3e8f2f8b4db4c25072cad48d5d7264c31e5a60a0f2c80dfb155c4128d6f1534ca22868a237e7b9e551680bf408b4bfce725b4812cc6a475e5947f9caa6460b31cdb7c6cf198892416524586858926ad9e04e5e06f27a15a7b0d7659a4481debb71706d09102bd666385e7b69784300556e6a1242b598c07dd4a70463d91853e6080243accc5c01a03a21d5b1e7664e5741c73e97ac60beb30849132d4ec4d146ef3e677cb982acdcc41133d1ec95193d59b2b114c57f47b991d126c67cecdb2a0bd58eb6bcdeab436a29752dbaea6d6493613f [2, 3, 59] = true) := chain cert_353 (by decide +kernel)
private noncomputable def cert_355 : PLift (checkIrred 355 263 9 0x401e06e65070c6c24b0f944292094cae7d2215900ab1c2a40c9322ad5d4394eb911a6d368846caf6f230f262801a11e65311ec723773849ce6e1d9c4baf60aaa9623541c15c6fa6c17590e93eaccd86a1308cf8834c9d0e47a0fa30fa6e08a74ecc258160885a1ea810c981a341d2d52f08cb44e36144d6e30b9c150971e27470140c2e526887a025342772278a6965f088823e7c2e1f0fb260c87a3d33a50fcaa2a10cd68f61b409697022852ac0423a97a26728d870047a325c8e95ca5884df41b7c3c4f44a8416ed2f3e0ee4c6baf0348c118d03c68342c0384d4900dc499182ac9a023535c0c270ea0922d8773c6028100181bcc315409fa933aaedcece25ad4461849a2dbaa25f405fab8678f486db092c57e561b0a56a2f813c5a03e02b25c2071cb448c4d519f9beb85232d26ed4ca2c32790590cb2544294956a01eb7540ae7baed004733b7d902f7c8e8688446008e6471aa1de843643b5e860640e9ae262325d9ae11f1a802334d2e4ace22d021e2315d1bc306c1aa91c8b681bc84c59101d8401663a5512cc171c4b26e [5, 71] = true) := chain cert_354 (by decide +kernel)
private noncomputable def cert_356 : PLift (checkIrred 356 2027 11 0x4c2777c71dcfa925c877d775bdff531ac900d739b3d965571cf6cf0ea86e1f1ccb8a7bc1a76fb884a9d6a9ab2320029abfb900e725018fd5a49523b85071ae7abf3ad3a34d47f62d4d8632944af38cbee940e9a85ab5fb3d2afdaaee5a09cfd493076a24fcde1ba76d42300e7159f1fb3527bd0b770fec4a7f55c7c6b8b57cf2a4949aeea5da6af6afc1f60200723211a53cc95bd1261d237abd3637a3505bc034440ecf3d70b13342a8e02b50fe92c166f13e6f693cf554bbdd80aa2f3238c5f95847b44dc6a3637a20cacbded171370add212580c482a11bcab0fc11aba2e9041b3fe4a462e70ebf29f9b1713d6f160491e13a2cb55a658ba29e5dd04c448bb4cf6332861571dbdf08530f6221d660f27e494d345ab3d23b96783b9f5d04c5ca6cb2d80399ac361dea351c0015001d55edfaea2e041cf263e1cae2f003d8bd97eb0b855148bf816f55c4432f6df507e696fcc8a11c45595a354d80ef4820ef7845c102a9b7426176b77ca17608eb7dc18f37bb75aa421a25ca7cb546df0f6a8ec4448eb4428ed199b22bb6e40b745b6b6d21814dc947f1479fd025f8a827983c3002e239cbfa186d45f9a5a4126230289059dcecbbe193fb5dd4f30f17279ab9295de1e44cfae3bc6194ba6626640c945dc9f8f2cfa992bb75ca922bab433012b0eb81fa9232489aa [2, 89] = true) := chain cert_355 (by decide +kernel)
private noncomputable def cert_357 : PLift (checkIrred 357 241 8 0x5e6fc84a9b8e537c64d444a98a1b358ae09b23cd1f3fa301d42ab59b0fd9bb3f1a187775991f77d079d6517c8370e15f16b740025496718f02838162d2ba39b13dae8fdcbec41bde5f5d950010c40829b22adcd55eb2d4382539cad3af8dac5da7351cba8133dc6332836825869f920de1d80ab6e38e0b94c1a89d5e685ed449ca9e161520d2ab5340d702d0ba674c4d221a9c7c938688a36c44092b59670bc06e6dc336a897ca044229665be5cd2116081cc5cf0c2e34c324dd2474af764edf7e98d49813b5760c2b68afeebfa07343426996cf616c8d5f5fa162115582d335e0c4b31f728f138760048a81bdd643d2105068390c450da363e325105b338cd5a51c0e0a99184990a54bbb0c054b97e751d8e1ab9b409cc89b207abfac728c0e5ce6c31d0627ed100cc79a7a5eaa2e75d041d727b821461c32ea9c135c91655247522fbe078a034f1ed82708ef94907e8348274ddd9bb760ab3f81b94f12cc8c6461b879a0 [3, 7, 17] = true) := chain cert_356 (by decide +kernel)
private noncomputable def cert_358 : PLift (checkIrred 358 701 10 0x199de9914eabe7e73ea52347652c748657265e8b5fe365129e9bc8e12684146a76fdc05ce414456fa12b22299659664295d82f99578466964045c8560ba061f26a39aa44b44c6013635407780649a49016192252054559430eaf5fe303d9140c536204f39d12f3d4610ce0e7c54c8ac9953833a681917855855be19251104a59b4c38f98172c8c2f597682981fe7c80621464dc7815a2508a2980784cba57d6e2dcada0802a419f45e2713a022993f5d43830d331ce962d2b1a1dff3986703a233851b6714975e505f5b4085a97b49e214ae5cd2356047560974a0f325dda7f83b9883569a359c249006183750501c2b38824ae29670dd272abaa01c65a8129559564a7467d3f95c6e148d96c8f8140cc28a841b527721072127a27d583659f0f2863649b1927c9695f7816342de29180866c636d12f470787cd973c4bc97c4168e582991e415d306ca272df197a879eda63fe946a22aaadd48688b0de2568643058d46c8f90f1d8664901459fa4c2444a57a4aa8779a529530582065087a72276941883551b77c232d47d0d4527fa28245a479a175406e548ce9fe6f3d69c7852b466a42e65e4d8c2a7c5c2a1a28e5e1288601f49c5997f371561b82633813 [2, 179] = true) := chain cert_357 (by decide +kernel)
private noncomputable def cert_359 : PLift (checkIrred 359 223 8 0xa20e2f0fb71a8f09ce5201256b594bced7062a9fb9c206c5483c578739a63d0cbc84af971f26535e2f0ebf2ca65b108e9f194805bc8f7b617c070759c0a85e887e30375c10af035ec778292bac7396d996d65a5e7a7953391400772ca75d128b83da3b012cc19e252ebc907945d0658e0c5b8413d16cdcd72d8e856a84420ecf4c2536c630ab8f852f2a662d562b8b034883140d03545c057e94348e98ab16cbc650c7a62a324414887b007a5419a01fa473b4857b6907c9292c84957ac92ac26da8c4356e9dd04f0c8f641e7a74954510d327261121224db5d00536ceb01041453d8bacd94420983353905209dcb185d192ddbc0ab6548f3a0db87b3e0592578acc6379608cae45db6d292873da11b35976c4475f9144c24f3bb4d89b972c93d14d810d17c2767a0dde251f16b2176daeab9f5cb27dba67cf058d30b1af129b4a416f1b5421da022acf84631b2fa55fc82e5dd11eae844f8d8f18178b1418117436ac48a40d41 [359] = true) := chain cert_358 (by decide +kernel)
private noncomputable def cert_360 : PLift (checkIrred 360 751 10 0x2b46b68a7a12cda6169a896af0969b0ed1bb6ab82740e36ed76c52cb1e4b5eeb737c082b5b0000b52be194c6d48c6294a08f976d0761ef2a63d0d9d309994b86e254d914657dac2b36741b086398ccc5b042f43a880c4ea3e13cb7e14ad86f11cb98300d6a9603e17b33eb03e45c5adc21bdde7f14031c811bae82a205620ffb441781d2cb1dba6620836c09194e1170482c6135c52b664bf29ed8982c6838601d8cc4cd1c1fe3c07093439659b2ba1d22cb880c501a45a53f16891a84f73ea5f11de41ccfb494dd029de82e93881a80fd1e7d44b7390416429528069c0ea9fdf47e9a04d0a176a0989e5c26201ba0b16fd72614ad9006a966a14988b3da5baa990811ef478d0805856fe8f84e4152abe5de1381609615986c1640607e9d1de48e4972975872e7ab8705a8567ac1e9369048980a36d23dd7e8f15c5243fba6a8619ec36c350ecee3056fb88ef6b1c2945ffb7d6908e1d44e7681e7376221acc1a7106256dea0f002449f39623953e94a8aa065238611d13c1328545248c8a8e60836a880b05a8dccc3114e2f5303dc0072c7708a7023218b204402849569502618311aecaed6e86682465d546684ba15ab081c4f53d1bdfd4ee883a251b59dfb4551 [2, 3, 5] = true) := chain cert_359 (by decide +kernel)
private noncomputable def cert_361 : PLift (checkIrred 361 2389 12 0x9195f935943b0bb54e9014f374b1ab2098f829a07067d5d15966be01e54694c52b5df8433780ee3d28932700bc0106b32b309982d3b774e2103962b48a259b8db09c27d7176c771640c4de1c98988c52720f37e545789530655b0a917d4920b264d73500a03f8478e76f70c072c69151b62043c26136c1ca3812b904b2bc15c36885733c6f050378826d6aa7189107fb92836b63e10f29d3f146135f92b63691817c3675468342e47be7bd0952d56c782a2c25c86508658cf8a82891f88eb95476a85211739983e67b8b75952976371b32d32c64ba4a22fe2208f908c94b7461f13234879531ba21743d5e64083df0784525250f338347903e6711a80ce90043a80180880626c5d03134c42624c03842517f253d1cc56b5fc74f8ed0cc33b13842276e7e50df3470890d587363b4231208c62d636c21014220815724b49f8342281076656c86d659223e2b892f74c1307ed4cc4c90cc0a34813fc4455291002f65bd20205854a17740d3690944714633a41f992491d23c7528c99270975c137539262d7a01981526dd69589f6616e68594225bc69c92f38679d94414060233f6492304232792d97521f352b05f52e8fd1de3f960c68618714b4370af1a962100a4097a005244975020511e5977714ae11d3e47b56ec3c337442891e8e79241b83d63a830560b8a652a91b4f63600181eb57c09567349418b73c7c627237d22e43792604203184c1d94a235267910442a8e926e23400561a5f359563045a [19] = true) := chain cert_360 (by decide +kernel)
private noncomputable def cert_362 : PLift (checkIrred 362 13 4 0x5b29a2c91c36817aa17093b712796931c8383318438c52a3a7392255b31cb0673b91b303b5878a4a7a15b0676172150cb2c0b817081b715abb54a05491a25363b0b4a967a0606908254c8c15294a9b24bba27256a63b19312248961ca7693741a564c1033c087063525bc75a915c582377bc1661cb52c913abc36b009265c48b7864a29c63a9260cb5351359057688c742b17b1b31b9bc67430054327611c2385943845456a8139730340236b44a37589718b656c6 [2, 181] = true) := chain cert_361 (by decide +kernel)
private noncomputable def cert_363 : PLift (checkIrred 363 967 10 0x17263c45e19cf5a054ee4efd54f23e2ff41941318474c971c35d018ca5a129757878d537668a062a234b9b7494f1f165828677f626bdedd7ec4f6db68cf366d48e16ea97ab99d11275a795f569b0a47ed922fda6bf1bdeca05d429e7e2e85908a5b52200262c1dc1414e616279876139141eb344c1bc4b5e339e62e2b44d599a0aeaeb496d2ab124448f7f9cea55f82abd2f6408671ccfab6da4aaf7f519ac474da27c42abd73367471f5e21f45220aafc9b65ad4799556dd322c5e111eb2c3b7165aa037ac61bee588658f52564d89a016ce5372067bb4d39289b0643b3b90894d9d131df0a64019da7cd5c9ee4fa98f9dda46a7cc041e62e2cf2e21d4b5cd7d3d6258037a810c16da6f2e6c0749710d655a534703c0a2297d1d3a170aca5a0b69cb3a3a266abe6b4ca85cf97ade6222921d8e23992476528897befc5514aa8e84adba52deeb5636b0e4502aa5c2d714a8f5ad390ea0c07bf18f6552958ea74a0208d25aa31d7ef11dea365c5a7d6760d4c4d154729e98638ee443218b3584365aa6d3128b66ad99a3dc24fcc2b94378cf397573c8d00399b54a2aa188d8b0475ca6e4c15eb13b5646b215827078f0660f695c93b081da2f6198e50c6e6845c3a9485d8fab2 [3, 11] = true) := chain cert_362 (by decide +kernel)
private noncomputable def cert_364 : PLift (checkIrred 364 599 10 0x92cbb358a88d97a738e50e0f2712216bdba80d27340c97e21353c4b3f48b545445ed1a2d05b559794f5241796c884322141a345c4368713a5d5194ac33c6e424199302b0a0bd6f08f60dca625bd60da57ba3c13c525c8cd2ec858916d47128491551bde02e0cc3045c1307326dc46dc58051df8709b670328e8134e4454024a241d7524200503418cb9520d16ba17425fa3edc8768e766d6754d135fcd2749ae648af93d571094c58ccf8f0ed12da08c51f190ae1f4734f8a06d5321490a768ca7a0c032a51798c76a8685905c844f70a06419944855337565125da834dc569cc6815cb75db7575d22e8e77add1778403d9c792d81364994b4e44fc4d5bdbe182431d652329746443e8cdd929cc34962742cb5850c814ce536e4006e381051f1cd097540536a3e61cb5535825061d2f02954e0e670c5851cb039448881b585247d9be5064d509447e9983bc0a200d027e4d46c7335c0712d562155b402135cc803b0f35662f950bc56c463e60e21cd337cd35ed216d98174c5f61a5240cff4b214268ac3ea304a5bd0754c560cc9046067d9d008e535c0e85c5363d776bd70185bb2605a6f94869c04938ac6cc2c1c53673c3d0141a07a27808ad50c417f5868a0ce7a49c93c8b [2, 7, 13] = true) := chain cert_363 (by decide +kernel)
private noncomputable def cert_365 : PLift (checkIrred 365 2 1 0x7edbcdca7cd173a0480495c65fef248a6d75239ec24e52d9668b459b5c32ab150ad23e0921090f2f7fcb5db33c1 [5, 73] = true) := chain cert_364 (by decide +kernel)
private noncomputable def cert_366 : PLift (checkIrred 366 823 10 0x7d8116a97f341ca7b4708889684df1508845a68f04a2c4f65faf0e4202a3081fa7826a6c8ad99cae5a047702a18b2b506e0ca1aa8b152d1ea8a3604e8ac3187c31932da115609a990cb6e66e2d27722d0da9b8d6973b6c8b1a34764071e2be5e0e530e094703c2c4321f1766ea31c683ca65a2c71360b0a06fc8251af6729c5bbaf7668132ae51c49a65666caa665b1575588702fc72466953ccb547ed7108875cb127f4eb563119a078a4d57601ff3feb081d1e7deaba6990334db38f1e100de3aa307996b5a42d01cd7636c386de59ca2976eda9b6298584c1325e599a27c5e8ac29578c2bc6e21238d8c5f1e1e51e1432002e63cd831b74c13df089ae538b69fa7eb10643338e2ac35d62a4572e2449d0e13621c73409092887faeabe01a06eeb41f252094bad138b355e3f8ce1f1e727e763610881952bb9ec0631f77a491b8fb9b2e41606d4980a0b8975dcee0794c6bd4ba116d09c1d448e2285161ff368f131226f2684499e70430cd36b19d56c238fc3793a1a56b135f7364d274c631f1ee5c60cae54953271f4972b4a2d92b39f25cc9e64135bfd8a2765b0a327bfa89a404c8d4e5875cdb74bc424dfbe584714f81a516275dcbfaea9a260b01e79fe1787f1132a407e4fa [2, 3, 61] = true) := chain cert_365 (by decide +kernel)
private noncomputable def cert_367 : PLift (checkIrred 367 13829 14 0x190a17f0c1d8d4ada7b8f6b9684c5e0b96bcabcb4f6f90219e9a581e72ec1daee884390fbd264928273f756a9b9594664f290c3ec5854d06ef8a156cf249b072eb0885525b1ede9a80ec8573d00d7604629fb8a59fe41c3c9e538f88780a06c88c9641efb53576e48f183888841dd76486d94216d4f3081ebd88c5e6057bdc1704bea0d9fd3546aa56b4e66194845596d864dd331aaf145cf8bad0f8af192cd8f54a03184d047d5a64c826e5fff834006e7b92e2a8cacafb6d74cc83f2df10562afbdb4e98710be0ec13d4ddfc88a850e66aae0b068722980da6c19f5058d92d508586bc2fe5238fc5bcd834d59f8bb27765bed80d577f5ba73a214455e83174e791711c6c57ec183c38550426e4b5556f15192a8855acc4612b8912f03c7f2e2b2c9a1b58b781801df255d89b61b8c58e5a47f762baa6f962e5e29052409ec9c26c593529e4bd19320a15b17755b7d944de9f25c6448081f9c3015b13b732b5ce0f1cf55125cd51585a726d71e3077d5ba735b083c1a9e0c69c1172a734a2ca0b69c98ab154a4ebc7cd5b0926d476b4bcd00d26854b82a65ff8ce31f01b6ba7ecf9758ca1dba2b0c341e0ca2414da3a00cf02806dd47df9b06f98bcc33ab39565b86f64e2d19288047f7df27114d14f5a9a48b6c00e52344154c9c542090c1d5b556faf8e6422447abd1c73c1a9b844c4eed3189200db08f3c98442be086e87ea367a52487d44cfd220d48197c64e8c9461e4cc69cb3c70e1f48be1c5ce4ac6bd6048f71139d02282a06b6fe0f30c0e09432f563ccd21a25e67c5e3f021678fc3ce0c3599e74ba9775bd544b2699ff0fbc77b46cb1a2ec1ad6f354c1d421c718f9a9da7797b472d05d219224726292a8d1339316686e1fdb910c1fc30939608a9b52 [367] = true) := chain cert_366 (by decide +kernel)
private noncomputable def cert_368 : PLift (checkIrred 368 929 10 0x638296f46730790569df2a022ae45153aeedc16e2033b8d9e28cb1c9b4fca45b41bee402186b45222526cc29a0e09a671b41c0e54bf2ed228e5a22e4888819999f9a2c0070ee8127e4b4b3da4e6ae368694b0093471bedf71a6127a01be02031470e74fe7c63a2cf21cf863ab53dc41dfd080c8a484e24094beba1682ac46a9ab865d189b0a4978d9a333899b46e0b131f03d70dec27d693108d5e413a000cd67e14b30626a18c26bf51619f381255c5d56209e354a788593f1a854d3e0624cb7c5c42adb05172576b1b89de9a7927c411aa88f95cd98fe34c62530672a075d37665c84b9055b5186b0ef80042f27516d92d1a7c2b596605c766c317d858db85552e54eb0e8a00b03080054b6f6202d26b04571c4128f52fd6308e27363755a5fd5da411b2fa9da4516af6a997a00235357d1668357dd3b5b55d7e24e396b80bdcf8a4c171a164549844bb11bb745ec36c4048975cb52be688b5b1c79724e748f741fc64e3abdf666685e936e59390a551cdd4c41dbd6627045c8ebebb03dd12df82f0d332689613ea86138f32b32a7cc5a13c87901dc984a1b6681137989e769d3a14fe886328422e83b273344375b7d0e825baa3a7722f21a6a995cf6eb919b82169d2d8576dd892397a6c [2, 23] = true) := chain cert_367 (by decide +kernel)
private noncomputable def cert_369 : PLift (checkIrred 369 857 10 0xbac553ac8eeab01db0f07601dfabdc46a204baaf21b4cbfa30ab12852221cf1297e523488650fc82370e7406d4d6d16c0a04fa668ec124d8804776b5d752172492cf4e0adc0e89385e52bcd760c62bd5b1a095e93a8598b3f30c096089b1ceca6c5ca0dc1010a035780245b564b809ab0b0095d5b402c65a82ba5d2219f92f005c4ad45cb042ed33166138feed93c8a4b70f4ba4f305dd20cff8363900c063d0c85c1df2da1d6bc958d2203c02c23d90c1900d340f81e16ae2ff8f8263472db5e8da6809be10f656aeab33192d2fc75342071b758327b124c19a8b0af72b22f1262e7b684cc25c5040b87e797d29f92a74a8c503fcceab2728dac704abd2d8005f338785a10d495a9d0f52ea60823c8af483865d8670359b3dd4ee2911e86381d1d2c89c100358d496a8d8e8a520c7cc90a697191346be2bb4d87e30544e0d404d47015b6842bbf156917b8c1ce050a3cde6692c2a092108f6c2b28ada3c9a0d87642a5dcf30f21926b743face9e3e4514f182225cabcaeb30aa2cc73f8fefc328baa5c506161e560f771d9c5e085a2641116e3c568e2f3296623d6a9b2559fa7ad93be143b207c2f87a5b59bbed431cf56b84d0c06e4521533109c5e60f9ae5cc282f9e6d15a4b30bc3c6e2e0 [3, 41] = true) := chain cert_368 (by decide +kernel)
private noncomputable def cert_370 : PLift (checkIrred 370 7297 13 0x29dd36ea7d9e8178042ab924d047809769e71bf57e4ba06eb1c777d1a2969662a165921da0e59a8a5f1435f42b52bc4bb7618e434ec209f89330092227d33ef1c10769558e04387b2db390a15c3af38f6255e7de0daeec23b9d6e524074ca467ec2c850ee167f59d9e409d926843b0b8899e8b58513852dd03165fddfb6fba997b00479e541c7b1d99ea9b4a2c8c37ac6b2622055df76056aa019519651e1f888aa2da9ce42fab98beea245fe384a4919a88ad72dce1018716d08d946f1e56dd1d8f1ef2990f95acc4de47ec93db6603200956342a38513a6190e36bd55b772c1ad18c7c12102b44f98fac438040f39c6575b8235660caf1bdb8d6921575e20620d80ea4dbc1392cff546f398a075a8b0678557c67f7b46d36ad6f2d070d10d98df1cabd10351626db050321480c436b470c6c873937415b8cf0150ad8da016647071d8a4aa774726112bf6929dbc3a3907f71b72d3a182aed7fe3168e1e56915fbc040209048e62912e2d50d491a5a0e204e2be6c4c552b2d88c0c599b8cd596561490fdbe64795a40700ac12f60535359951c9a8a2bb78926992e14975a54fd6424815fdc8b7886114527e4ac886e1403308109890d86ed5bea21c00d5be692868706c2b0d6d909e49d3d54225a2da6d548453983e22e6d8e684a03aa03b7b7e40fc1ecb6295e23b2dcf8324af1ab1b10e23909469031a1364dca88c4bd79c82c2a2d6149e4dfcd9536a9d66298c9a9b9eca22dba554929338ebc9f5540d15f9088eadaa9857c269979b3f307bf3b10e7a48c98cd6922f254368346cb33f96c217a2cee5ab1cab8f0a4f0065c06880e06c0e9388530de27a1 [2, 5, 37] = true) := chain cert_369 (by decide +kernel)
private noncomputable def cert_371 : PLift (checkIrred 371 23 5 0x450a34e36a2d657c4c8092b57886b8d24534d685d5c2296c02da5230549b2ec711c047c2258196b81d6044951a056c4408d69d514b6d28080e4ba898ced679e609b26779e84b41f1b38144c8d231e32b52b45a25200a15392a4281f3532a06c853841a94c072aa8757b5ed5bcb54c9454ae4a9ad53259b251cd4a2c959d6863454a98c45aba305ca838aec0022b330a09141755020e85a2144931501a0590633b4a18362e750e1654b24506010146546085ac8881a810bca1215f56c62464c927a405609026a105a062a782a7335224920a994287c86c842c2359213093685a020d0c6852249594f [7, 53] = true) := chain cert_370 (by decide +kernel)
private noncomputable def cert_372 : PLift (checkIrred 372 701 10 0x2f48b74e6952a4f5b5092dc95081013c0449cc220d9a3320c2578c4526335ccc73ac365ae3e1fd6783c7e0fd0d15e8168c1d16a3339d2caec1678444669755ce05709cb8a5b1400850324e509e0296691c1c8861983505a9bc54049fd6d4cc66265120dc10cb38fcc99c153429fe2ecb23fd5d6c06e0960c984dc3de990a1261de27816245b50e4dcde0aaaa938633e5356358d9a5411b248865f518cd624e367f6704c5b37d48f5a81023c89181c42b9f69c9862e949055bb17532208b44ee8442690a55180798042a4176eac9b9682284a00e151bdc40fa102a98a1ea723d15677a4a618087d4f88557477e3c3fe749293c5a1ec75e402c9272050900a751aeb4abc3a88c123fa665124b958bb8c0b02ec7f285df96c604ac3467e682267f8a89e215bf99cde9f05b3d4ac6b54f75482a624665e31559df63c90065bd9d06a402a4050f2af274a982d3d283ab85c851e22808065d56981829e09d1a46c4c99175e5f1f5fd6444416cfb428f10a2957e8b180d6043d3148c470745e4351a4f94f16c336224ba764268934a8cc5188cf61ab96e00a75466aedb80113e426939261d4e8a16adac4b5763bc5b04402a0830ab03cad5995e9f35cca5874496ce3d4d0ab7c9676ea25396ad1e263370ab34274 [2, 3, 31] = true) := chain cert_371 (by decide +kernel)
private noncomputable def cert_373 : PLift (checkIrred 373 2213 12 0x1751e40535aa0067a12927cd1896fc0576267703162ee7930ce5613a775c36e40881b81864161042f8404ce4e85991e638d35d0a61715361af37077e50210c1740f011256c5dd4dc01f01156f3da19b0002f20036445a053a8855e34d858e5fe3562803e86854b96e47e55c14a081208e59d7530985dc21f2aa7a51850a05de76a22d7b03a60ee4854772820db28b6b83e547219130b01d2af4866e43af3dc5a146a4cc2407572330794ef4342cb81c56647e7cd7610914ab70931f1bd7b253602c2cf1e46c13845cd51014044f58018775b7f061808f1496900b27882554bb7705090271ad05c8182f52081383eb7090713c27362163612e377a3df2ba2f54133427781dd1e102e3476491d279b0423675ef1a94a121954c12e6680417ca1275f881021969300c00c71d6780510a567f0a87503bc70174825d5fa68a16410c2c24e452922643558e60049217b4ac3493070e434e0403e17752941f07b001d2693ae8072ee4ee5583bb5e22407023ae52a4bf4bd03358422837958236a34c4332382b350334e57926948551d16c0064965aa3f00784487d76df4e948239f8910646b32de3d81873888636ab1210000a087e0366d242723e4ee07021b3162f51fe36388f4281673a059e28061981b3381024840a03294666ac42f5ba4f979d6ed12122b1025c68207ab7f830287961a3ad8591961af3be3ed13128528928981972315b0442c01cd1882424e42e936c76989d25351129339877310c6971d559900678680978e35b3d91696bc8434f4306 [373] = true) := chain cert_372 (by decide +kernel)
private noncomputable def cert_374 : PLift (checkIrred 374 223 8 0x8885b96406d3d104b225445c2e043bd27ba84d477963805cdeb6107d243d5881dc6146219e0e96b25bbe6936b9a69243a092613f41996816a5c51994222f2d603a1cb40360494f59d68e23257aa277cd921c8a78c53895b2acc74e6524610404d3c9529e34d20f676f75c68560543f87c07c30b2351d816e9008d79b3b0aa464da7785b45a672c32891f775d941536d67e2f755355433bb77615377d92de50422fb04111866c820145d8112b0f1b2b3b466ec9c06a0a2975bd2fcbb5d8d18a3fd7b708b8329d11a18dad3a259c3f0c28115bbdb16fa346aaba77492829983010d4d2ce407c3fd378244d596027c82f2f8d65a3d0442bdc76481adb780e59b824db5dbc72d832bb1f95412901287dccc754028e5f385a1f6e77284108c662461b220ec0380ec1706cd7c11134d59bc7a5ba4c1800c4d4d21c27a6482c3a243f8f54d5a60330840a71b88f92774f5908464fd78e9dca111d3760cd6084b7a42a31cd4923b24dd23a74cf9d19a19251c43bcb4f05cf7c07 [2, 11, 17] = true) := chain cert_373 (by decide +kernel)
private noncomputable def cert_375 : PLift (checkIrred 375 1693 11 0x5ec0987f34b63d7c866cd21deda325b147d4e92df8def05985ca592faec32dba78de31d3c15d6a2ed46361baba1e330c98d2c5443bc9f170272e0d78247db1e04278ca16b8fd4813e40fa20550c30a9cc21f65dd3649e72b881050a219ea05f48f0ad8954800435c278e3bd945aa7cd0ed606ff7688d00f5aca81378872b255a77b358af2e4fee16214e5702c6a16564870ce79beb215ad05a4296e723411a01582845a5d4ba16fd5cc5588e1128b4450ba663002f2fd1aabc3a1b081a6478450e34f410abe2b4e8e54c48a890dd572cc646e460ba7491f9d9c783865f9c51e55b33ee3b85b4b603aa18dfa52b3a208e90c291edf59293884ca9ad362b5565662485806dc32141399951944a76f826b9c39b603dda05cba982a940dd8995426bca41460e968893d492b947bafba6e0985f22a02e259f138b1cb04e0d8775c7948a3045670cdeb2bd5940a46b912436c9040f1825387757ee38572a42a855877cd0cb0245afece5ab4e99679124ab190521407b1b300967262d32348f314adfd5229fa42b6bb2170083a7d6ad4655b452064892b187f64258e1fb1a4bb646a91a019d03c734733093313d60037acde8033a9d77c0bbd4747e8a702b2728ad7a8157fb4d39624c32c3d726d0050639115c75ce343936d04bba3883ef6c501cf64c92554692bdaf644c5d4a9655946a4ab3d392756923e927aaec5ae52720af7a4ea93f5ae [3, 5] = true) := chain cert_374 (by decide +kernel)
private noncomputable def cert_376 : PLift (checkIrred 376 443 9 0xb1389fd7d206668aa0986bc82864e50543a69e2adca750833d908773d6d8c78b207578a29fb88e0b00ea99cdad7fa2dad0fbba8c818fb9292a09fc0d094e2687bfeb694caaa4fa40ac28598df1c80a4a319d453570c15dcca68593e7e2880bc69c4578dcea014f10754678278335e230a930b513aa856ae69453eec9c8e2518194590966a6ba1eb16c90b8a55b8a4d5a24d5ee912b4398e4b457561801383d76d4efa6ed375738ea8e7d423557e78d4d63586eb4b1454282070ddec6c420c74caac70e56b7274b3b9e022db45d7977b733c582a97316724e55c52e5018d65ac0d847d02085d72934ea95dd303010304245bd0e84b2d04027fc9b68a448da53221249452f1117d3ac03fbf8a2890639196486b31cb8d83a4b3e30f0cb811ecef9b940a215f061e648d2959a00f6aba63b0c0b7ae9e23896d28f5ae6be259ff7b553180d4c58ed96b8e950d963a3240247e66c01fb2831795147cafcd0e4a0f72bbcf7391ca8704a8e942f04f7471dc00f724520426b0c3b068cb92c3883fa58193d144e93da65c250632d36ffa76183093669f85d3d842285af68aa44fa6fa36b52cbf4958b1b11 [2, 47] = true) := chain cert_375 (by decide +kernel)
private noncomputable def cert_377 : PLift (checkIrred 377 17 5 0xa00852006200290950a6a4cd5241060d8458c4513da46bd4181104388c0789a80150f401692412f1bd4a78e012a10572d492946369dc019c00608ea488205b52b8346e630c378c0c2a4c5520096c16f4b04d60a0d310a7484c40320b700e4820e50b8ef4b56e0b0061949071c48720cc01c703b50b28d671109071dc670a1072d4f6b0232a9874b90a0252f800e673449810c3421c45288b5ac8d2a80f79162428c5401831a063498d04246d8188e1356e5b4ec605426400f0c10f3a0e1115aa0ad040a124709e78396350d4c825cb00207599cd580402a16b2b922180a12b56f83ca7240007b4e180de3 [13, 29] = true) := chain cert_376 (by decide +kernel)
private noncomputable def cert_378 : PLift (checkIrred 378 1303 11 0x89d056d92117ec8003ace498c9545860516c8f0402345a3ed3547c85ca6a69af180c32c99a3016e32021a750c302b135130ec90b3aa058372227702adfc9b0474aad4f88574c5f61acf45f12e9f83f063ead46d1c178ee28182f58d83460ecd79551fdd93bc93cd60013e475462a0440f8a62ccf52da788fdd529c156b1507c4d2792df4cd2f373715064cde8e41720fbec732152638566ccf3063ad61046c933cef4dcbee78a223533b58c3497c4080514801922de7c9f471a375664056fb3c20c40927f13956b29452d2d7caa4900ee1af4b0852b9d4745a1ef091d3aca4db041ca44387700dcd8f05490a92631770c55daaa888aa39df981f02456214031442cfdd3bf0672fae359f785ca38ce4425fa7fc2f82e0d267a59c402988ace449e8549d1438217644ed644aa9cc485a7b2a001315989fe59ea3664abb5b22a52fc0184858225b046eae4d9a19ba0e5cd353660fd2d4bc3fb870e4656096056e881cb696f0aa155361238959bb2718f49f4e7ba54e03b97437f2dacd5952c99987b01533480aa160f8fa4fb21a56bc672a6ed1789942a275ab0a68193e991ad57e29da3a95d1bc72d70ccc7232992239c484c1dda17d4845c42c9273f27452987e5953fde82612f31255e8c466ca6cab4d51253cdaebd997c5ae73b0f6043865b36e45f2d40306e6a21211aa861f9415533932843f23c46b3fc2747709e0485608bba406c6d23aa50 [2, 3, 7] = true) := chain cert_377 (by decide +kernel)
private noncomputable def cert_379 : PLift (checkIrred 379 3847 12 0xe422ab3009f437e88742febf681ad4ec9e569906586d15a1a4f065adba54deca554b5c83142e9fdf8770671901c4a28e07f82d879625cafba7069be435adb722ce0d0f3d48caa917b7422d55a04f5d8cd8504609e22b5d9654242afc8c35026710a3410836b3e86db9d351a4144754a56a7d61b33c851040892d27e3744e4b9c1569d59f8d8bc37a2bdbe0e9f84da71c5611714d71f6d242082b096d9bb00ea699eed8b69c460af618f2c853a37a11ad361ec766dca7129376012b171a49cadc1c99c87459cc074cc0814bd40b1a9976c1c171a07f7172d9c443fc19eb9196500f3088b3a8cd766bec8e0d091df04df6b0035b3410c3c04e92e38de0bc2563e5353f7ec3382701db1e32d7c072af6a8ab9ed13d8257bf5ee56409d6e2779ed9822550f5a575f3303bf905b59616ddca8028e6d70132f387845d3658b043d5e5c8a0dfc5ec1e844db5d07b330fd617bbbd012ae8a6a08d8936c2dd17f0d913281b5258a5c57de69d4840d19321c0c0f6dbaac43868a52267b29b1941cb485b69a1e1eb89df910b7bdfeaa4d4f8b696ad56e2db9e31d9c0291d503ada60459748a2235395c8dab03a850c2e837b7e08a40cfac506d5832afd936a929e785180f3378c919694bd437589f6c16a115165c28b8b92ce46c9e257f5664864b5ceef108e2b228ac3d4cc6107a8f9643aa5c4854bbc9dca0958ff2b4b1655f1e20597112509e32bb812e336f940791501194e1de409d5e54a889bbe16e41d518ec522406e785c40e26a409cdea8c68c1ee16e40993df01419d2995084 [379] = true) := chain cert_378 (by decide +kernel)
private noncomputable def cert_380 : PLift (checkIrred 380 3 2 0x224a9894a85542182605951521a1a60860162168222a958a9a1002a06426aa84a42206222410180a268a4aa612821a019604a046545558822156161810a69289181641a29622264299aa5101699429210a5540266a105662a94a650a182055 [2, 5, 19] = true) := chain cert_379 (by decide +kernel)
private noncomputable def cert_381 : PLift (checkIrred 381 2647 12 0x8667952af3af16157e4804281da2a104a71e71043407683e6070cb5945eb7aa71205671a23996e2cc43e86a5d99bc4863ed1bd7088654648512c568a9a23147ef2e67343cd0256118601c60d13206fd7599638027321b319739a79133a31322427f083113a404d6835a2307788644d4063ae3d73fe7a95e07374029732cd8552303ed44161581727695e1a328f4d66cf03903f1bf3073171743064725b245046828d3d9a0685e0d86de94e62e83f85d0725699e45085e66379e16fb9ae77c3ef5082332807fe8a30ee9b10fc9381b2a3863433f34946472f0d591e52640426d22e6be5347e83790e207f80d74c50d8b25285250b95a689a73022d6477ac2c96d66126652ed27b92e8728678793d09e59126f1178a1d3ed7563a049d7b24c76815580b553933a7f94093766293a76cea2708690334818c1489e7a1541204d4ad31a83364462a72aa3108f94238c2334a46879c12605887495ac5fc03581d6118114c420b8123bd09c5df81d17e0995ac26b2121084d332c6675569399de91676a6d58f02203d26f65ee1b252679a1672704ac2cc41b1ff05c0bb10d20392053204b12b7451307e00643d21db00b5e183251c91d4fc6475a35bb4271b743d8503101822297540b7a2c3338549097eb9c952388f40996a6477c80f56656ca6ac4d16912315f35125d83717c42177d58c21889bd5d97a11f07217ac5742934d521d9bd0f029620f8761b688b6a541e89000513e7da27d0cc2c08f88c55c225e90d3f396f9de61951490552c1dd2207e760301c0a19942cc1cf0550d37e8 [3, 127] = true) := chain cert_380 (by decide +kernel)
private noncomputable def cert_382 : PLift (checkIrred 382 1069 11 0xf5b311ea8912b015804c699b85f64486d2c99f3708847415d100fb062ae22e24f134a9f122d81f0ba821215cce8e21ecea87e88f6aa22d740b569656d26b8047c1806e41814450c588c155ef294a91c8325803f385726f300a9763ec8d1f095669a5707e12c306f35688a0300cb1859466449dcf63bc5c4de8e0bf521ecd0a81fd657099a63714cea890c2784809416f166670c94cdaa13e88813fa4a4a6bcc3d3b36942e84836369cae818a2979c909aeaea3e0778e4baa4f6fcc0c8262ee608522ff1daac82129e40216cc9ade63301452028436cb944b62572a90eb94c088c20223cc31c5d1a8233104c8d18b482be484232ac6ce8c95ab283ec8113a3a285070cb6bb904680d2c2994cc4f932397210ffa0caed5a21e92f24a3e8b852b0e559a381d898a2aa5c01330d0cefc05a802542ed8b383e436ac5282075f6790731185f6f9caa0e255879c4496309878c561e97d0e7009212166a6cf1000854bc5c535673e424f7a9c432be94b08c3f2d89ffc1a1de67c2c0cc6f6f15ac395260dd5919710666948f31a428a8803b2928a6a4fe1650c2e8c81a8446a3e94d81722e664cc40771a7b16c8384e4e882c91c4f44807010b156cd17b8f83c8c51f6ace564db5eb26242ec702c28d83c74c8dac1786739c99f9387011ba4242b4a646b9233cc3f8cf07a414585142f00be01da2ad536a2959dbe967a3a96d15b75a9edbd83d84648ccab022da83503c08 [2, 191] = true) := chain cert_381 (by decide +kernel)
private noncomputable def cert_383 : PLift (checkIrred 383 2 1 0x355555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 [383] = true) := chain cert_382 (by decide +kernel)
private noncomputable def cert_384 : PLift (checkIrred 384 73 7 0x79116b077208c348fc287468863c32293394a057af24d4628800c39630f590d44dd68f4c5c8c166145b26600c81864c80f84ea1a908bc5bf4c2e10174f05a7847992b903419b6ed93bd02acc9088e24225494f3d381d72b28444377a0cf0600e57911ce46a38ee04835c9158a068c81b0e2213652bdc38722cc9d8cb20316ea86481c50fc45c999174d160a64c156a512e520670848a748d5715101e3345e1188f642d61602948b622043ba4ab0a360204b3f1e60e8d6ea05344c515415ac910888b4ec21875100188c21d40454a40c9602212fc087022439a10f8b1350353911c242327ca10048e2a3206b181078c5d1af783a391245c11f388202822308368cb21918265c06645dd2e1a4188722484ab00d07295cc4c235cecf9716f9a4503083a4080438600803b7664e0c5705e00376c0c167aa452132c10a34678d3a64b542e4278ea64520e224a41a011646116 [2, 3] = true) := chain cert_383 (by decide +kernel)
private noncomputable def cert_385 : PLift (checkIrred 385 1511 11 0x2702a4e62ed8a8b4a3e28bde49c9442c7ad12172954dd0e400f40a559c206cccb90754bb14db5573b5f336e43fd5fa6f8b48220f173ace339983155512b32cf421c0c3c370af26206609360e5820045e230145ca74f73c2f9a816eb847cc86b98b885608936f6308e3e0840202c2a095e2ea4cd416b7f57c341e7644c14ac0193e4f69d24e551e2858bcc49451d47ac8c1124f895249204ea1efd08066e218d3ec89694ec99fe20934a159b082261a8bc4a9e0635cd8f233d1085b8c89ea935108c9450c71c18489927c8389611de5aa501ed13d65df01e3014288479e079a4c5483c0a3a6e81309664016ae6aeeac2d8844211b396240401f060c998dd908864483e9f415e58050a5d5bd01eb4020bb44f40ca340e8d5ac1b6250451657d4fba5320465919f2df10ccee0ccdba17af50f71327287fa04cfa063455363445344b6491414d0af5deda8eeb7f5ba410b629e6eb128773d46547dd361ab0cf7449c57977c7140e254b2e79128ba95e25e0cabdea7cd429cde47d492183be933c4dcb1c0a63ec3536ce187a848e1321ac01062eb096451c04493a5ce8f988d77251105724d68b2ec2d30e99190d4d29448ecbbd6786f9a8260a40627da8962c3915f84b41998277113c7819796901cc72742741c8642c37ba6c163cad8a33dc9dcf9a00802773f88d6d8005b76240a382b2bc4e54f8d82285bb555c40ee4c8509d9d812f606e7b03b7a4795c784367c045bf1c9 [5, 7, 11] = true) := chain cert_384 (by decide +kernel)
private noncomputable def cert_386 : PLift (checkIrred 386 1747 11 0x12f0b3588522fe47c14ad5d5e4fc7f03ea5924d2ee0520855aa358207931f4b5b06af40a8965c604e36038894cfe2364f7f189cf74e139352ece4f1375f49d5ba90462638434e4ae39193c1582eb4e7945f7b8df11a5894f7401843eb1335b4d58978169814a9f77d6c691381e4e66c1120a20dca722468724aa80c247687a34db05b8f5d512aa4b20622eb2b1b8098ac059bd69240a503b3342acb2c6964e75bfc71b5d66da5ea0cb8c3278d8b9c0c41a316f21a9c604e4ba724de49d22a787a44dba4d73a6a171d7bbac0ee285d35642913db7cf43d20aa397df4f459055d2a859dce05b7d66c636c03903a41405f34a98e0eaceab11c31e20db11ae74f3e5a62fe0d1b62d4b4b12aa0389c1d6e2cfc87334cf63f26fc89e1420b4c4f1cd300b2c212f09c01a121d02508f39f5891c4292fb969c52fad145523f266a6179d21bbcb5b3f4d146b0c6f7416d9b4c2f68f7e5b038cbb31e4f8d640232b26a2d3ddf9b657cf3da6881385cabe20d9042aee251bd016cd7e892aa8a821e80cd89126460bc4d28c8acb842e1dece929cfd4458bc1eb9e642c9ef66824f460e11c835b87d13a349b2157ec844339f069b03b28bb948fe0ce7140f1db6064b118d32b36a058699cdf0b8050444a3fd158b0d3025a49b496fa696a050d092984246ee179f8ad33f4c1b8009880f45d40398eeac8691265afa50e3fca23c033e32340b46d89e33ca3cdc9a3767453908418b0b6342c8f0 [2, 193] = true) := chain cert_385 (by decide +kernel)
private noncomputable def cert_387 : PLift (checkIrred 387 3499 12 0xea8f1b25a021498f8c4e8b7b410fa7c723d79f210b8e0673df57dc8ab9c69a3e89e199c05129b30240f83f967c540693332db7210d886e0cf31a3fa81f4b26cb2ccaee3f11e139a73808545d32b2e8d4a0e03f654663b2961f9c748f72cbc7a1bdb034cc1a27548a49f2bf716c0df20a78a68d26013e5a302bc431c64b0879443496318b3e636a7d71cbafcf03e119632908629b03318fafd2f683b5ce65f9669b7d6a83a025cd3d510011bbb15cf2b7097c3a09f94c14e96683a033a64093b13b1d0c2fb444c0524582b74ba535533c8021c9a7401d2aa5926c3c1e6f10ac40d3295b1bc37df534a3011d948cf3c7bc17a9504664067bc396f39870c83365c27dc4b16b3af37ed25e6184cb1d362e826bdb672131a913c50f6bf3211b51d979910e6a982fd9cc3c2b6cd7d95e2514eca4b39b999acc20f9463a2816d93bb9802d285f8b9305a715859c15271cc7551254d1f8f695209fa0c541bc68a8074ab8706853adabfdb9872bda456489e86f0e39d3b74a9d9102cf34230810882aa568de90bae3631607c8cd8ebdb10e9cdc2e89ea331ef7a48a1cf8b88a412dfa9d9c74b367db7e06a42024ba4f4765c865880905f10fd9015a3c88fa30f4fd2ae3859159cf11891fc6836e6e9578baa8551442feae6828822d7e4f3d4140aa3ab37c7a5dc9e36069373483d9c660d3ab802da556d061dc718d58cf3c90fc09a5dcba73d5871ac072a4ba6ae3fe86d5c32b0d782d9d4cc99d3039239b7c9a15bb04e0d6a2deb2eb2566e53f7b07b1640c5132dcc00595a3684c5412a4957e905f4d437ace67a2 [3, 43] = true) := chain cert_386 (by decide +kernel)
private noncomputable def cert_388 : PLift (checkIrred 388 97 7 0x18a60361d314d406d81d55011dd398085088aeaaa162251977819e529355f0a02015b290fd2be2a863380ed999fbc0c05d32c9d04b222e136981bc04ede5e0552e55c521855f3910dca2416d9dc142fa312c22ac64e8c5c240c0227d196b6511dc21be2042110e259b9e6a2a55c6cdb958351a9a254d206e54514208212d9af68c8853822390cad0b7f7eb116cc70455c7e9dc32dea8f2818d96b688428b2d54df052d7053952eaa53363b2b518a830d2d22f0cad34264666a17021ca5522543f9ed6da82d1111d5892a0b3a950d872441276eb95bcb445f0c10de813040c749a15af9c1d565009ad611569511a9214aca5acceedc34a569c38d642d2f7eade7a4182d76821c48d0528a56f4e155a14bae052e42db761b9f4718ea81cfdfdcb0d62017128d5b08d4f95baa53cb7f3e0d7682c441356d94c18d57d32a59bd972e863d3a8dea12086817a34605d70fe598be4878e [2, 97] = true) := chain cert_387 (by decide +kernel)
private noncomputable def cert_389 : PLift (checkIrred 389 1901 11 0x3ead983bd7ff2145e27657765c7f2af4bd2e7d64b704baf7a506ecef2d29b7a119687846349c826d4b582470c363754f1330aabe6e2510e079263e26be0dd721eea29ed5fa43163bdeb8305a900dce15c8c1f64c4589e00fc0831b4f9ee2c805e28969d3e66316576c18d1921991ccdc0c18382a7b423654971eb6292a72435972afa76ee3d5d3b0b32afa75ac32a65fc5a02f8f06351f7c0336e3a6b1d8df5c38b5a20d0612903d991a222d9989730aeab4e4f6d8aa22800f1502dc134025f83b76625a48dee276a13f56365bdb2fd00ee2471ef25239630b2caf5d0a7a96e2e3d47c06a859e2cc4e8f66295ca3e66160d1f2784fad03f90c5644966667a33f17c1f3d4616136faaf1c50cfe03e399dd60754bca575d1978dc58272883bc6e4f89968c24ec2100d748b5e94979f657200a23b84d91d206b56ca9791e4ec8d136bab986a7db97f62637267462230e3d803e1dc3b6a3f1026411df4840ee55d6546aaeae073db3524c23709c4d1589c959eee29533ac1dcc3c7765f1cc408f3de8ebc9cb000499094476e77393e1927d943145101234de6a5036da007bb481ed5f35769054d7df4c010827751a18dddc1b3540a5d158547a5d005e25e078a619850695b3c920fd5900ee2c9b99c32b2e548efcb973a9188e728d0ba3b504a1b6937f79310aa14df5b78cc9754fa73739d092cf863611b86474c3af50642876ae70ae65654312b97de3b239cb7c80e9ded611118e2cdd5c2 [389] = true) := chain cert_388 (by decide +kernel)
private noncomputable def cert_390 : PLift (checkIrred 390 2671 12 0x10679b82b0988ac2ee4078042275873680998dea557763420a5a599501497091689f261d1f11b382401473f37270f06b5d868a4a88fe5eb88021906060f3882212df69e9bc7424e953735790d9f53329455dd9105c05c013e5fb4350f50bb9842a67607809e425e7d59fe27d1ca5b03ff6553935b13df92d18c5dd35172a7522cb9f398534c7b74e94b10784951a73e23bd55313990021389655333b4f27a08612fc94b50961e88b3f93f27ae225380993a1a2d68c99ca5863540d524ba2f8bf2622274937e48ff5763070b15af11737e5465433f66856a93e59cc6074d431f8545860083064a70674192f748ca0f10675422358661892201e65626f7b949089c8144547aa72c70309205f7281f704f8646204b260b1937f495d99c9fd8bb538a22217a4329502a8152924862e09c976a70d40518f68e74a5a078aa6d4d63d203458046921380d3f566c9176cb82a4ea3f63b55a36aa07812e8a2851a6e9fc33080604532786489735331b9820023208397ada404064650ba17655a29c8611ec67f26a62e7db1828251c789052a6dd7d683b9ce68d06c03959a6946d23e434e09e7c853d5447ec79f34c8f360b9a27bf80e0916b6a2aa0447c99d49c6e52848c119c09e9f48115ab44350306d62fa294cd3c696f71571aa277f745b9d29153722c539c58c99f9de3ef0389dd2ff4134fb7825ea7c548160461620d71c41a987343a617497474e97267b616f7e56cd913a583575da2706cd1870719929d79097df2470941a911471c0df7635f70228c94cc5189162909d420f4db3553cb2412079f57459f291b551025 [2, 3, 5, 13] = true) := chain cert_389 (by decide +kernel)
private noncomputable def cert_391 : PLift (checkIrred 391 1889 11 0xcb1a3941a988f4f2d7654dc85a15dd2a80b67b6e665b1f1b993d30993c4f759ca4a0d7d8da2e800e3df2d2927f518cac47d8ee2a0435269eb450bd842fc05df2e7cce8209aa0e6030b05612d5fd5727db652adaceb1ade7205a029cb9658fceeb3b5848474b18543d04d234802df3e7ab82ebe42bc2a9006b4906e8aed5e231ce0ef9c00768d9171b75c6472861dd9350b7c239db015ad1e44bf3d0f7ebf0b2b85765041b3005a52881e6ca49b628a7478e2540a4a772dcb06703ec00fe3df588ff271c89c70fd2c0679ace2eaef74a17db8946ccf24b644fca52d5e5b754edf76e2c97a991bae62127cbb8401462e2ba07931c5fd5a5e659f2b235606e0f8ba6be0940ad1f4471e5221004eac26c460c1b11db7ec1eb1ebda1e7a4b94604dc24ba4516c12b79c6b5cb301cc19ae83ad6cde912a4f13f8b8c0dbd5d019cea3d5683e1b62c79a714aaab1651c960677aa6ee46ced76bc2c983ec7c2429e343b74693ad619947094f3e25d17b8abb25b58a6ac6b2a6d6d732840454601f043f38e386648c3cdd21bce26cb5d039fdf4e79308ea065c8a79c9627f9cd83889e8592f7438b4c1667362de584f5510099fac9890523f3884260e3865139b74f0d5ed19e86795ce242cabe4f18d9e00c3ba854093981abcb631fd8321ff836d3640945f5ed5866d575974eb3eeaf06be7cf2146a45e63e2d286b495c67ba2a80d8e5842c565c883352b46e9d9e2991d7662cde0a91abe0456de174c82 [17, 23] = true) := chain cert_390 (by decide +kernel)
private noncomputable def cert_392 : PLift (checkIrred 392 4649 13 0xc5b0e148c5017b18524d76d9d52d24e49d49db010031cac895081619f587c65b758a1b9d703575e52c25040d863c3adc0fced5c18c2118ba823d20439fcc7e6136f9b6ad29675e85ebeda27e00a58403d4df6bde23d3a21fd29dd2589414f36c27248276de1c7d03b4b20c9f87d47852f401031785c1053d58c6238c394c48aa19f0472f28afcd9a079160977a3df0933900bc4b4383c8569e1aea3740c43db10dbe50c0f7053e8270c4b23e19c9783beae8e3084330da1be1bcc0938ee020502c13762c2911c5cfeb716a5e114d1385f011e5c94abd46600bc530a9f54109b91ab180914217a40c1d04c6b20c0acd4c237a4987dc9962bb0afc0e27c10783f510231757160da84924e718d0e3df4414923b894cebae311e18dedbe08344581e4533ee958a2ab941fa71e5dc3470c3d0d469d88dc1210967f5b12c57a326873c1549b663e56b8dace1b04183d86e5d1832d4973a2543069f8489ec5fe8edf145096d2909f8393c42618013668839f893c9187f33b38b9a8f081f2b38780607264aad1cdabe725200dd59a87520d9a9891673c8352801126ee756f940c6b28ac19a89f806e96e7e03b88f2e6e519a2840cd2cea41cb5b0d0c3cc800133069e46a3b3c13cdce3525edc5661b68b873283c095acc245439b0416e6b29a086a2229240961f71e8a0f803106f80a60d1893457dadc81b0893e95f5432d3e23e09126fdb2040df142c8987a92c200162794ac3ca5178d74754935123251830f3d49604cec371152581a130097c6ecdc11115dab54e4484387dab6109ac2ae5b0a021976c91635264431d1271ae23221406970d0baa0982cbd41b85156deda9006c2981f2fee3742681428a907bc1125d5688d8473edcd16e173f592c573c95b [2, 7] = true) := chain cert_391 (by decide +kernel)
private noncomputable def cert_393 : PLift (checkIrred 393 1291 11 0x2d81ae09c21c218a02561c4d96868d8168bb5c8d6a440db1e73c16ca7b69cecd7100f6aebc4242b74a65005e0393c482cacc5597a41157b5f4b48f97c2591291d504b1a100b0249cef0d460a0082a87ada06fc4654535907b429204ed0f18f1843b9d62d45d29824a28d8546a28223c07e21c7b9fa9ea9163029a95c625888cb266e0219bc2180f24b2a391383f66389f40318d40189805289350c784214d1c868006512549d035a0f53b0bf3363987ca603f206e2fb8d9812e95c267078bfa33c8b4e73f5e222d02ca5d25b096406a91690f252392331de7a23210688079e99da50527967d522286718920569d12ae049eb9c991cb2460c9a6f1044922c85b7321e52c278ce3977c2d809041ea31e6a7361b4a479443583d0a17b65680db0a9fc8382f3a36a70705fc61a143da619db58d11e483a924d24da8d00564c165b08c2085963c044308f3229a8843915803bbba10d799597b604599aa245066f9e2312b2929045ac673b250670c906388e0913b99f41141e07989ee42010c226c6ccc5407582c55b89927f89755a4806da291b14871400ecbb4815986761e25a0ad2146da7b95a770132d6840be160c4260ec49b68f732f3ed41a530f0b1e7d8cf5fe4d58525410a06e3f3375285c50e4e82ae3f1274937ec8ad71133456581c8bdd6a899595c968a0918e89df80817a1385d9f73f58cb42028158bd0ee56e7366e02b3629cc75cff3ea42db7a0174cba90a8d95b674a6db0a0c2e652e1a5 [3, 131] = true) := chain cert_392 (by decide +kernel)
private noncomputable def cert_394 : PLift (checkIrred 394 307 9 0x118b35f97c2ca6368c8767b7fbf4f4af2acc550ff672d418d5853bc2808594b42e6c069008f0f56b403268082f8708f08c51a440160217274561ad005d569312d2840aa9a720020196cf65c3094a8c0a80d270097180f256082fe3667293f9122c31985a9070f111682e01aaa6042922d998c88f2d5acaa6543c708a539d1d0f02a15d3c848bbb16927203e0d253933ec2e1c2bbcd027e898e03ab814bf1ea638a99e12715a2fdff1f8f1fd7a8e8c959588594876287e8d1fc74f712bed3af62447090c52dab44eef6f04a5c5f70b25fe8c9536434a9623c5970941c2028c37dbfc911d7a2209d163e3780079959d5a4fd57858ea8b128a1089549224a2f372ae470687ec20707a3b29de6912f09449205c394f878849702122133f64a7f7f164c2e83613565201e3b9e2e27e35da8b3882b114051d09206064f0a4ca967117c264945065866326b11bcde48091b4d254bfa080c94a4220fe674b582bb093fa167323a112ab26ccbe3ccf74019589f271ccb5283d1e51e2690838d506674383c322b41558c32dcc872ca20061cc5f5f4616e636bb20ead78b4256c3209c2da07691a0d3a1975c3416a62c0b90e871d8d660b3708e53a1f0595c7a25 [2, 197] = true) := chain cert_393 (by decide +kernel)
private noncomputable def cert_395 : PLift (checkIrred 395 839 10 0xa9827116802122ae06447233ae0aa16b3d6b1aa1571f48272e00b8f3e14c91581cda28c85c2c35da75368418db392bdfa8f5822427a11e5854f0b0c41fc6f0b489906b269219b6572a291d1f43308b6c5a91da85ca0ecaad868e4f92e7d296ccb4ef65b2e22d95c83f3ec81d5409ed18034051aa225b77646c4c98c9761fa562793c09369ec2d966b987cb059d4c2f9662d77ea0f82211a19e081a634e9ea6f99d794fc0fd01a64e50b9cd7983f3f7168f4ebb02943269cb49073de3e48dd93dae69f2e716519c2c6eb7c087bf2a086e7244ac3198c81b187fe722ecc8b9c2e1c8cb5943c62438b2c512d1bf419968ff1e252c57d4171ba5c7501d1c07d8be6e2792280d71c707851965029561b57f08020aa82d5487a14020745df54671c992b8b8ec1cb2a7dec546716bd32a8ee70aff4633def6c155095518caa96a0ce9ed0f24d14bab2e6573a6357d7a54802d9b32e670adb9c96c83094010da96e288b05fdaaade6006274583199ba6b191b5a325b62016b11741590e6fa59c1a27b328b8cca6da7d04f4b864752e77325065355a859f71acd07aa0c6d823b81fa7a31601493c5cf08db14671313e9f80d21c0814d7cdf289425076e1950bacf5569306b83da103a4b77165cc52606d10556e274168d0b18cae3fb01eb6a8c5c75f2a53044c249649b1731dd31a9254d00 [5, 79] = true) := chain cert_394 (by decide +kernel)
private noncomputable def cert_396 : PLift (checkIrred 396 887 10 0xa5f19362b094cab9f56b842aec09df4703f3508ca2a3293da68b67dd21ee524165f1cb31b45af4ccb56f2bd9dc8849925b0b7e68a2f9514e7353eee80cdab82ac24ace4c1e056f0ab50f669b875d07544f25528e53d89560b0e1a205508cfa991229aa7e164c1648f3c407186ea80f914254506c1ee7a530b744ca59e7222d07c8a61e0381b52d68e22d6ebe369c27ad10514c8962793563b662dc75ee0dc270d2a6672e364557b5313a6baa8ad25bc8e203a4f9395298ed0501f18cbd47169dc3a288caea7d8272a8ede6065b2988f2cc872c706b4339bd446103752e6857f044236c805aa741a14446dcbd42028c2f31af6d82659f9c434c0d70d41da2cddb6a82682fbb924d4a1b5c50caed11344347483f582d42ecb2d16063e0c0c99a8c9dd5a4073b55275b0c3cea260de6193a5ecddfd9815b7751ba7475715b4b1a4bd94f8d088259b23d99262b6873003d9747f9211e976dcd945571c999509acce6f87d0a581084edd19d57e9f21ea58324c834b127a89db12563ca2e3ea674f80cc07d6455ff06ac563d6f4f4d820132402cab5320111fa34920963466f653432388116ae44e9f4ac9021a52faf9526b98ad1464abf617b43e820012b9b70733482e9b171a5a21e1a754895b62ba2e535d831b55ec28348f6ea6ea453284812b46d7b224edca2b80a2b9eac041094066 [2, 3, 11] = true) := chain cert_395 (by decide +kernel)
private noncomputable def cert_397 : PLift (checkIrred 397 1847 11 0x1cce6c251f0b991a97923d95b9a1b2096aac16468eac29775aa945784416bae35ba30d02a43199b689474b3087f9e17cc26bda4df9000fc1ac457f77ace0bf55895c6be66c0015343062aca73ce6ea345a9c7a55920b68b0661c7e3f61b6df5d925cf5f043aa2837f62ce49b4613395447c81f06a5a586e17e93c5f349ee0daee57116b7a501be9f694d83440ea716c6a82cff5c5ca2d34e96d51596ce06b133baa2872b09c7b2231caabd3c872fa576ecb20177b83db43c9b59d3dce9c4faa14bd9ca8910c35540f865f59e3cb059e384de5b6e5f890283b526e30e3c594d9da0046f3865ae04f028e958b519eb41c004c442e8e23cdde6a16a69ac118fd588aa88f6e193cdc1ab843a16cb68861bc75515633aebaf9d8c3277acf71efde8cb1783f72a1b5e3571cb3ce1259209f82a3ae1b2f011281fbc863d24170c95598b544211e8a8786ac1356728e435902d806523571c2f95b7eabbf3f21d6cb1b56a10da8e00a631add57af5dae177484cb2fb8a70d5774fab8aa51d468730e3e36c7517894b89ea1443142b67615158af244d4a9fa4b48eae090d1c4788deeec3ab036fafde2a57b2ac4c6f34cdcf5c0c49112bac79bf336cf3b676316dab85575ceaeabd4c43a775c9c8773c52d5deb78b5e49274554832e206159167b12f8b4346bc625bc009ddac7efa70d453978226ceaac83e369f9a90b65d6dea77a43aa9678a3a6cb7a0739d0c2148905823a29c55fe0e1523226029161128a030e5c1c65400a [397] = true) := chain cert_396 (by decide +kernel)
private noncomputable def cert_398 : PLift (checkIrred 398 4049 12 0xc9ee2de5886aeadc40160c0119a91d6205018420c91e005e145cc2bf39ed8855f9b767f4e86a175aff37904d0a2116d09cbf4ce7c86a1a6242af7cb03f853f2769e0c7ab45c5350dd1a3c3b2e1e9015bc1dc8ec135788fc61d5c245bcf75bdfb12f219bf9c6f9c31f402cb4691ee884091b9ed750eb917fe27a85963937bda3d1106029c7b85d738c261a8adf9c89bf0e2145c13e7035139df7031e9d1850f78b013f7b2dd674de77e87d80627479273a5d3f57dda3844d2223e32c578f60c834261532b566bea318f4687c69a3e52f971b4c8cc1b3e17d0f21458494f7844356e7825f14d44ba0dbcb3354bd33e925db2b4980f0e48071edaacd65d01629a13b679af277198e84fdca976bf5edbd7165c67c7ce611c6466a472e2c5e11e8978df87e04581cc88b1e15703c78a96fd42cef5fb67d253679c85486064935530f0756903c4449cad0f808d522a6240805157c2ee4ff8413c80a5047dd77337b4f9d5a5a2a595cfb0cfd3bd064e8c6753517005745ebeec534eab42ccbade22d3c6b69017449155a994e977f9e618c9ae3a60f9330fb5af4d10bb38642c73d7e80198947c529083a46aed45eeb8e5b9305ef04821997ceaeab6dcd39309be7e0f932cd3128da27ace3c1943fe65b07d3282342ca3d5517cdb446266b6e2ac84a6bfe261c989f7a5d2057fd644087503e6d7fecea1d24e68f49b7670432ea6bb8e9471ab54524113282a47bbf17283a7a1af6e8c16c7d5b666f84495d1d0f97183bd69930b4c11d3abcf250c75a1b7756e86fe2c3e6bb60e464718df2e3cee60bf560f3da1c76badae47a191e029d1f0708a364d572ab0 [2, 199] = true) := chain cert_397 (by decide +kernel)
private noncomputable def cert_399 : PLift (checkIrred 399 2237 12 0x42f4961551bd80d41c7d22f31a40215de2a86c18570e21f97276534014012ed7ae36d75e3b351d6d80473850ed66a52b79e6a023d1ca6be18134681a2d777f87f3d257f6ff6554064a00b61701210434c502f3304a11441a33f819000033f6958628aa88065e46e1df06b5406490c875c3172974cc2b06f74e77ca80f01049a8ba66f4e938a5a063d6e108a3e254b2b407981f35581812c5aa79157a06e3eb55200b86d50037e7c11453502d68811a370137e69907860d0e808166c4485153945a631b77856b2fa2e73f35c768f66552d61949a81b64d5b81121326dc6f70cf4cf0a11c94dc40c12e64217e07a2148853c20a75db1f91ea36022f8635f461c1de2a97fe4d077d74d19961161625505f23736520721748202869930a2742c955d6d95c40d41064694c87a96e806c23209d4cf0ab1be4406fa7593a683d55727d4bb2368ad2713c57e038c7af6482172f021d56b01029a1bf13d1c96898b463608136c08a69a8b817a58a4930e00a838d2886cc1392645a97c91170c807338810e8745385e02883244ec88b2463d10a21643dd73b89288c4df4186d50412f37f22580a00212457bb4627136032cb49048b0673f002c4c60206ae3ed0353e681d2174e650e55f00d4570ad87f64e61c8707256b24e780e7b47616407994d641b45a75376e2f938840135129c4443ff02f1896871ba6ad1c556416807d8292f284414736402a8965847854d24b703953d6241ab49c2af1a274766435a67d04b4966016b65d23c25600ff89252c30204c67e2c71e149a09622881549227d2db0a22685d912620a65c7f04c533d75d0e43723d23ba8ad3c67d3 [3, 7, 19] = true) := chain cert_398 (by decide +kernel)
private noncomputable def cert_400 : PLift (checkIrred 400 4519 13 0x4fc1c094188566a708e807064d460c3197544f83cb1e4416e2dc0c7007814e7f1150950d5a66ea45326707171001962989bdac940471f8140641e4f08d0cea8bdf70191d5f5699b1082c4c8969b282e43f4c208473b1b488974a7714210a5708ea95ff2de9db0f91430c17e146bc130c2cca2b471203732942e25b7893123c114e9328e00dc21291e5c89c79ca514516c0be97c4f68104ad6605e24d42705f06d22b733fb3f05f8f762900315c72abc2b8b898a52c51089c0c9dfa9a48573cc59027db64b0f550de8b68250dc02e873332919c59aeb7c0edbe7869afd82399645bf90d904226281681967c508496d101f4e42e24c0acc51d114283a513c1580ab56caa315c4364ce0b0953723810f2678c5cc36adcb695a02805a982274f79734404e45a00dcb8fcc326a61922435730ac76a93d4dbd4ec00969450c3111f82d9c18316ece047c1ec8be34663e4081a60f7f4a3c4550e4386489bf95d463d1488abcd2588883821755870c9b3f5b91c80e51818193096ec8282c5a7b477a962084127133292164f3d150f60ff83ead1c2bcf6268e0f44c6f198643a0748841db2cba5b48caeb08229524554ba83a72fa123e37705d41ec8724e43adba0ca32d4d093b918feace8102c1ca046a423a9a2ecd3ee423f52db8038eff01f36d804084b26886993982b73f194f4d009b34e49a692e719a1c5b5e0b52b1b4a5b4795e014a77a1c0c958bc306fb72475e4e169a9ee05a05f3034045041e0247af1e4595c4566ffa5d60f508266c3dc4a3632c6d7a66c262c7c5b5159d8a8aaf2512290a46ed06713aa1290ec540280486722d66fc3c69202aff3fd9e6c15c0da1c7af7001c1132251c58f8c7484f0927cab474082823e96a88840a908c9f5015024817641f2ebd252c385900b18 [2, 5] = true) := chain cert_399 (by decide +kernel)

-- ============================================================
-- Soundness & Completeness of isPrimeBool and primes400
-- ============================================================

private lemma isPrimeGo_sound (q fuel d : Nat) (h : isPrimeGo q fuel d = true)
    (hprev : ∀ k, 2 ≤ k → k < d → ¬ k ∣ q) :
    ∀ k, 2 ≤ k → k * k ≤ q → ¬ k ∣ q := by
  induction fuel generalizing d with
  | zero =>
    simp only [isPrimeGo, decide_eq_true_eq] at h
    intro k hk hksq
    have hkd : k < d := by
      by_contra hge
      have : d * d ≤ k * k := Nat.mul_le_mul (Nat.le_of_not_lt hge) (Nat.le_of_not_lt hge)
      omega
    exact hprev k hk hkd
  | succ fuel ih =>
    simp only [isPrimeGo] at h
    split_ifs at h with h1 h2
    · intro k hk hksq
      have hkd : k < d := by
        by_contra hge
        have : d * d ≤ k * k := Nat.mul_le_mul (Nat.le_of_not_lt hge) (Nat.le_of_not_lt hge)
        omega
      exact hprev k hk hkd
    · exact ih (d + 1) h (fun k hk hkd => by
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hkd) with hlt | rfl
        · exact hprev k hk hlt
        · intro hdvd
          have : q % k = 0 := Nat.mod_eq_zero_of_dvd hdvd
          simp only [this, beq_self_eq_true, not_true_eq_false] at h2)

theorem isPrimeBool_sound {q : Nat} (h : isPrimeBool q = true) : q.Prime := by
  simp only [isPrimeBool, Bool.and_eq_true, decide_eq_true_eq] at h
  have hnodvd := isPrimeGo_sound q 150 2 h.2 (fun k hk1 hk2 => by omega)
  rw [Nat.prime_def_lt']
  refine ⟨h.1, fun m hm1 hm2 hdvd => ?_⟩
  rcases le_or_gt (m * m) q with hle | hgt
  · exact hnodvd m hm1 hle hdvd
  · have hq : q / m ∣ q := Nat.div_dvd_of_dvd hdvd
    have hmul : m * (q / m) = q := Nat.mul_div_cancel' hdvd
    have h2 : 2 ≤ q / m := by
      by_contra hlt
      have hle1 : q / m ≤ 1 := by omega
      have : q ≤ m := by rw [← hmul]; exact le_trans (Nat.mul_le_mul_left m hle1) (by omega)
      omega
    have hsq : (q / m) * (q / m) ≤ q := by
      have hlt' : q / m < m := by
        by_contra hge
        have : m * m ≤ m * (q / m) := Nat.mul_le_mul_left m (Nat.le_of_not_lt hge)
        omega
      calc (q / m) * (q / m) ≤ m * (q / m) := Nat.mul_le_mul_right _ (le_of_lt hlt')
        _ = q := hmul
    exact hnodvd (q / m) h2 hsq hq

private lemma isPrimeGo_complete (q fuel d : Nat) (hq : q.Prime) (hd : 2 ≤ d)
    (hfuel : q < (d + fuel) * (d + fuel)) : isPrimeGo q fuel d = true := by
  induction fuel generalizing d with
  | zero =>
    simp only [isPrimeGo, decide_eq_true_eq]
    simp only [add_zero] at hfuel
    exact hfuel
  | succ fuel ih =>
    simp only [isPrimeGo]
    split_ifs with h1 h2
    · rfl
    · exfalso
      have hdvd : d ∣ q := Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h2)
      rcases (Nat.dvd_prime hq).mp hdvd with h_one | h_eq
      · omega
      · subst h_eq
        have : 2 * d ≤ d * d := Nat.mul_le_mul_right d hd
        omega
    · exact ih (d + 1) (by omega) (by rwa [show d + 1 + fuel = d + (fuel + 1) by omega])

theorem isPrimeBool_complete {q : Nat} (hq : q.Prime) (hlt : q < 22500) : isPrimeBool q = true := by
  simp only [isPrimeBool, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨hq.two_le, isPrimeGo_complete q 150 2 hq (by omega) (by omega)⟩

private lemma noPrimeGapGo_sound (fuel cur hi : Nat) (hhi : hi < 3000)
    (h : noPrimeGapGo fuel cur hi = true) : ∀ m, cur ≤ m → m < hi → ¬ m.Prime := by
  induction fuel generalizing cur with
  | zero =>
    simp only [noPrimeGapGo, decide_eq_true_eq] at h
    intro m hm1 hm2; omega
  | succ fuel ih =>
    simp only [noPrimeGapGo] at h
    split_ifs at h with h1 h2
    · intro m hm1 hm2; omega
    · intro m hm1 hm2
      rcases Nat.eq_or_lt_of_le hm1 with rfl | hgt
      · intro hmp
        have := isPrimeBool_complete hmp (by omega)
        rw [this] at h2; contradiction
      · exact ih (cur + 1) h m (by omega) hm2

def PrimesFrom (cur : Nat) : List Nat → Prop
  | [] => True
  | p :: ps => cur ≤ p ∧ p < 3000 ∧ p.Prime ∧ (∀ m, cur ≤ m → m < p → ¬ m.Prime) ∧ PrimesFrom (p + 1) ps

private lemma checkPrimesInner_sound (k cur : Nat) (ps : List Nat) (cur' : Nat) (ps' : List Nat)
    (h : checkPrimesInner k cur ps = (true, cur', ps')) (hrest : PrimesFrom cur' ps') :
    PrimesFrom cur ps ∧ ps.length = k + ps'.length := by
  induction k generalizing cur ps with
  | zero =>
    simp only [checkPrimesInner, Prod.mk.injEq, true_and] at h
    rcases h with ⟨rfl, rfl⟩; exact ⟨hrest, by omega⟩
  | succ k ih =>
    cases ps with
    | nil => simp only [checkPrimesInner] at h; exact absurd (Prod.mk.inj h).1 Bool.false_ne_true
    | cons p ps =>
      simp only [checkPrimesInner] at h
      split_ifs at h with hbad
      · exact absurd (Prod.mk.inj h).1 Bool.false_ne_true
      · simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, not_or, not_lt, not_le] at hbad
        obtain ⟨⟨⟨hge, hlt⟩, hp_nb⟩, hgap_nb⟩ := hbad
        have hp_b : isPrimeBool p = true := by cases h1 : isPrimeBool p <;> simp_all
        have hgap_b : noPrimeGapGo 40 cur p = true := by cases h1 : noPrimeGapGo 40 cur p <;> simp_all
        obtain ⟨hpf, hlen⟩ := ih (p + 1) ps h
        exact ⟨⟨hge, hlt, isPrimeBool_sound hp_b, noPrimeGapGo_sound 40 cur p hlt hgap_b, hpf⟩,
               by simp only [List.length_cons]; omega⟩

private lemma checkPrimesOuter_sound (k cur : Nat) (ps : List Nat)
    (h : checkPrimesOuter k cur ps = true) : PrimesFrom cur ps ∧ ps.length = 20 * k := by
  induction k generalizing cur ps with
  | zero =>
    simp only [checkPrimesOuter] at h
    cases ps with
    | nil => exact ⟨trivial, rfl⟩
    | cons _ _ => simp only [List.isEmpty_cons, Bool.false_eq_true] at h
  | succ k ih =>
    simp only [checkPrimesOuter] at h
    cases hres : checkPrimesInner 20 cur ps with
    | mk ok rest =>
      cases rest with
      | mk cur' ps' =>
        rw [hres] at h
        cases ok
        · exact absurd h Bool.false_ne_true
        · obtain ⟨hpf', hlen'⟩ := ih cur' ps' h
          obtain ⟨hpf, hlen⟩ := checkPrimesInner_sound 20 cur ps cur' ps' hres hpf'
          exact ⟨hpf, by omega⟩

private lemma count_eq_of_no_prime (a b : Nat) (hab : a ≤ b) (hno : ∀ m, a ≤ m → m < b → ¬ m.Prime) :
    Nat.count Nat.Prime b = Nat.count Nat.Prime a := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction d with
  | zero => simp only [add_zero]
  | succ d ih =>
    rw [← Nat.add_assoc, Nat.count_succ, if_neg (hno (a + d) (by omega) (by omega)), add_zero]
    exact ih (by omega) (fun m hm1 hm2 => hno m hm1 (by omega))

private lemma primesFrom_count (cur : Nat) (ps : List Nat) (h : PrimesFrom cur ps) :
    ∀ j (hj : j < ps.length), Nat.count Nat.Prime (ps[j]'hj) = Nat.count Nat.Prime cur + j ∧ (ps[j]'hj).Prime := by
  induction ps generalizing cur with
  | nil => intro j hj; simp only [List.length_nil] at hj; omega
  | cons p ps ih =>
    obtain ⟨hge, _, hp, hno, htail⟩ := h
    have hcp : Nat.count Nat.Prime p = Nat.count Nat.Prime cur := count_eq_of_no_prime cur p hge hno
    have hcp1 : Nat.count Nat.Prime (p + 1) = Nat.count Nat.Prime cur + 1 := by
      rw [Nat.count_succ, if_pos hp, hcp]
    intro j hj
    cases j with
    | zero =>
      simp only [List.getElem_cons_zero, add_zero]
      exact ⟨hcp, hp⟩
    | succ j =>
      simp only [List.getElem_cons_succ]
      have hres := ih (p + 1) htail j (by simp only [List.length_cons] at hj; omega)
      rw [hcp1] at hres
      exact ⟨by omega, hres.2⟩

private lemma primes400_length : primes400.length = 400 :=
  (checkPrimesOuter_sound 20 0 primes400 primes400_check.down).2

private lemma primes400_spec (j : Nat) (hj : j < 400) :
    Nat.nth Nat.Prime j = primes400[j]'(by rw [primes400_length]; exact hj) := by
  have hpf : PrimesFrom 0 primes400 := (checkPrimesOuter_sound 20 0 primes400 primes400_check.down).1
  have hcnt := primesFrom_count 0 primes400 hpf j (by rw [primes400_length]; exact hj)
  rw [Nat.count_zero, zero_add] at hcnt
  have hnth := Nat.nth_count hcnt.2
  rw [hcnt.1] at hnth
  exact hnth

private lemma dvd_stripFactor {p r m fuel : Nat} (hp : p.Prime) (hm : p ∣ m) (hr : ¬ p ∣ r) :
    p ∣ stripFactor fuel r m := by
  induction fuel generalizing m with
  | zero => exact hm
  | succ fuel ih =>
    simp only [stripFactor]
    split_ifs with h
    · have hd : r ∣ m := Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h)
      have hmul : r * (m / r) = m := Nat.mul_div_cancel' hd
      have hdiv : p ∣ m / r := (hp.dvd_mul.mp (hmul.symm ▸ hm)).resolve_left hr
      exact ih hdiv
    · exact hm

private lemma dvd_stripAll {p m : Nat} {pfs : List Nat} (hp : p.Prime) (hm : p ∣ m)
    (hno : ∀ r ∈ pfs, ¬ p ∣ r) : p ∣ stripAll pfs m := by
  induction pfs generalizing m with
  | nil => exact hm
  | cons r rs ih =>
    simp only [stripAll]
    exact ih (dvd_stripFactor hp hm (hno r List.mem_cons_self))
      (fun x hx => hno x (List.mem_cons_of_mem r hx))

theorem mem_pfs_of_stripAll {n : Nat} {pfs : List Nat}
    (hpfs : ∀ r ∈ pfs, r.Prime) (hstrip : stripAll pfs n = 1)
    {p : Nat} (hp : p.Prime) (hdvd : p ∣ n) : p ∈ pfs := by
  by_contra hnot
  have hno : ∀ r ∈ pfs, ¬ p ∣ r := by
    intro r hr hpr
    have hrp := hpfs r hr
    rcases (Nat.dvd_prime hrp).mp hpr with h1 | rfl
    · exact hp.ne_one h1
    · exact hnot hr
  have h1 : p ∣ 1 := hstrip ▸ dvd_stripAll hp hdvd hno
  exact hp.not_dvd_one h1

-- ============================================================
-- SWAR base-B arithmetic soundness
-- ============================================================

def lane (a i : Nat) : Nat := (a / B ^ i) % B

def Valid (n M a : Nat) : Prop := a < B ^ n ∧ ∀ i, lane a i < M

noncomputable def decode (n q a : Nat) : (ZMod q)[X] :=
  ∑ i ∈ Finset.range n, C ((lane a i : Nat) : ZMod q) * X ^ i

private lemma B_eq_pow : B = 2 ^ 64 := by decide
private lemma H_eq_pow : H = 2 ^ 39 := by decide
private lemma Q25_eq_pow : Q25 = 2 ^ 25 := by decide
private lemma B_pos : 0 < B := by decide
private lemma H_pos : 0 < H := by decide
private lemma land_eq_and (a b : Nat) : Nat.land a b = a &&& b := rfl

private lemma and_B_pow_sub_one (x k : Nat) : x &&& (B ^ k - 1) = x % B ^ k := by
  rw [B_eq_pow, ← pow_mul, Nat.and_two_pow_sub_one_eq_mod]

private lemma barrett_rem_lt (q c : Nat) (hq : 2 ≤ q) (hc : c < H) :
    c - q * (c * (H / q) / H) < 2 * q := by
  set u := c * (H / q) / H
  have hdiv : c * (H / q) + 1 ≤ H * (u + 1) := by
    have h0 := Nat.lt_div_mul_add (a := c * (H / q)) H_pos
    change c * (H / q) < u * H + H at h0
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm H u]
    omega
  have hqmu : H + 1 ≤ q * (H / q) + q := by
    have h0 := Nat.lt_div_mul_add (a := H) (show 0 < q by omega)
    rw [Nat.mul_comm (H / q) q] at h0
    omega
  have h1 : q * (c * (H / q)) + q ≤ q * H * (u + 1) := by
    calc q * (c * (H / q)) + q = q * (c * (H / q) + 1) := by rw [Nat.mul_add, Nat.mul_one]
      _ ≤ q * (H * (u + 1)) := Nat.mul_le_mul_left q hdiv
      _ = q * H * (u + 1) := (Nat.mul_assoc _ _ _).symm
  have h2 : c * H + c ≤ c * (q * (H / q) + q) := by
    calc c * H + c = c * (H + 1) := by rw [Nat.mul_add, Nat.mul_one]
      _ ≤ c * (q * (H / q) + q) := Nat.mul_le_mul_left c hqmu
  have h3 : c * q ≤ H * q := Nat.mul_le_mul_right q (le_of_lt hc)
  have h4 : c * H + q ≤ q * H * (u + 2) := by
    have heq1 : c * (q * (H / q) + q) = q * (c * (H / q)) + c * q := by
      rw [Nat.mul_add, Nat.mul_left_comm]
    have heq2 : q * H * (u + 2) = q * H * (u + 1) + H * q := by
      rw [show u + 2 = (u + 1) + 1 by omega, Nat.mul_add, Nat.mul_one, Nat.mul_comm q H]
    omega
  have h5 : c * H < (q * (u + 2)) * H := by
    have : (q * (u + 2)) * H = q * H * (u + 2) := by ac_rfl
    omega
  have h6 : c < q * (u + 2) := Nat.lt_of_mul_lt_mul_right h5
  have h7 : c < q * u + 2 * q := by rw [Nat.mul_add, Nat.mul_comm q 2] at h6; exact h6
  omega

private lemma qq_le {q : Nat} (hq16 : q < 16384) : q * q ≤ 268435456 :=
  Nat.mul_le_mul (le_of_lt hq16) (le_of_lt hq16)

private lemma nqq_le {n q : Nat} (hn400 : n ≤ 400) (hq16 : q < 16384) :
    n * q * q ≤ 107374182400 :=
  Nat.mul_le_mul (Nat.mul_le_mul hn400 (le_of_lt hq16)) (le_of_lt hq16)

private lemma lane_zero (i : Nat) : lane 0 i = 0 := by
  simp only [lane, Nat.zero_div, Nat.zero_mod]

private lemma lane_one (i : Nat) : lane 1 i = if i = 0 then 1 else 0 := by
  cases i with
  | zero => simp only [lane, pow_zero, Nat.div_one, Nat.mod_eq_of_lt (show 1 < B by decide), ite_true]
  | succ i =>
    have hlt : 1 < B ^ (i + 1) :=
      lt_of_lt_of_le (show 1 < B by decide) (Nat.le_self_pow (Nat.succ_ne_zero i) B)
    simp only [lane, Nat.div_eq_of_lt hlt, Nat.zero_mod, Nat.succ_ne_zero, ite_false]

private lemma lane_B (i : Nat) : lane B i = if i = 1 then 1 else 0 := by
  cases i with
  | zero => simp only [lane, pow_zero, Nat.div_one, Nat.mod_self, Nat.zero_ne_one, ite_false]
  | succ i =>
    cases i with
    | zero => simp only [ite_true]; decide
    | succ i =>
      have hlt : B < B ^ (i + 2) := by
        calc B = B ^ 1 := (pow_one B).symm
          _ < B ^ (i + 2) := Nat.pow_lt_pow_right (by decide) (by omega)
      simp only [lane, Nat.div_eq_of_lt hlt, Nat.zero_mod, show i + 2 ≠ 1 by omega, ite_false]

private lemma valid_one {n q : Nat} (hn : 1 ≤ n) (hq : 2 ≤ q) : Valid n q 1 := by
  refine ⟨?_, fun i => by rw [lane_one]; split_ifs <;> omega⟩
  calc 1 < B := by decide
    _ = B ^ 1 := (pow_one B).symm
    _ ≤ B ^ n := Nat.pow_le_pow_right B_pos hn

private lemma valid_B {n q : Nat} (hn : 2 ≤ n) (hq : 2 ≤ q) : Valid n q B := by
  refine ⟨?_, fun i => by rw [lane_B]; split_ifs <;> omega⟩
  calc B = B ^ 1 := (pow_one B).symm
    _ < B ^ n := Nat.pow_lt_pow_right (by decide) (by omega)

private lemma lane_eq_zero_of_lt {n a i : Nat} (ha : a < B ^ n) (hi : n ≤ i) :
    lane a i = 0 := by
  have h1 : B ^ n ≤ B ^ i := Nat.pow_le_pow_right B_pos hi
  have h2 : a < B ^ i := lt_of_lt_of_le ha h1
  simp only [lane, Nat.div_eq_of_lt h2, Nat.zero_mod]

private lemma testBit_eq_testBit_lane (x i j : Nat) (hj : j < 64) :
    x.testBit (64 * i + j) = (lane x i).testBit j := by
  have hpow : B ^ i = 2 ^ (64 * i) := by rw [B_eq_pow, ← pow_mul]
  rw [lane, hpow, B_eq_pow, Nat.testBit_mod_two_pow, decide_eq_true hj, Bool.true_and,
      Nat.testBit_div_two_pow, add_comm]

private lemma eq_sum_lanes {n a : Nat} (ha : a < B ^ n) :
    a = ∑ i ∈ Finset.range n, lane a i * B ^ i := by
  induction n generalizing a with
  | zero =>
    simp only [pow_zero, Nat.lt_one_iff] at ha
    subst ha; simp only [Finset.range_zero, Finset.sum_empty]
  | succ n ih =>
    have hdiv : a / B < B ^ n := by
      rw [Nat.div_lt_iff_lt_mul B_pos, ← pow_succ]
      exact ha
    have h1 := ih hdiv
    rw [Finset.sum_range_succ']
    simp only [pow_zero, mul_one, lane, Nat.div_one]
    have h2 : ∑ i ∈ Finset.range n, (a / B ^ (i + 1) % B) * B ^ (i + 1)
            = B * ∑ i ∈ Finset.range n, lane (a / B) i * B ^ i := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      simp only [lane, pow_succ', Nat.div_div_eq_div_mul]
      ac_rfl
    rw [h2, ← h1]
    exact (Nat.div_add_mod a B).symm

private lemma sum_lt_pow {n : Nat} {c : Nat → Nat} (hc : ∀ i < n, c i < B) :
    ∑ i ∈ Finset.range n, c i * B ^ i < B ^ n := by
  induction n with
  | zero => simp only [Finset.range_zero, Finset.sum_empty, pow_zero, Nat.zero_lt_one]
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have hlt := ih (fun i hi => hc i (Nat.lt_succ_of_lt hi))
    have hcn : c n ≤ B - 1 := Nat.le_sub_one_of_lt (hc n (Nat.lt_succ_self n))
    have hmul : c n * B ^ n ≤ (B - 1) * B ^ n := Nat.mul_le_mul_right _ hcn
    have hB1 : (B - 1) * B ^ n + B ^ n = B ^ (n + 1) := by
      rw [pow_succ', ← add_one_mul]
      have : B - 1 + 1 = B := by decide
      rw [this]
    omega

private lemma lane_sum {n : Nat} {c : Nat → Nat} (hc : ∀ i < n, c i < B) (k : Nat) :
    lane (∑ i ∈ Finset.range n, c i * B ^ i) k = if k < n then c k else 0 := by
  induction n generalizing c k with
  | zero => simp only [Finset.range_zero, Finset.sum_empty, lane_zero, Nat.not_lt_zero, ite_false]
  | succ n ih =>
    rw [Finset.sum_range_succ']
    simp only [pow_zero, mul_one]
    have htail : ∑ i ∈ Finset.range n, c (i + 1) * B ^ (i + 1) =
        B * ∑ i ∈ Finset.range n, c (i + 1) * B ^ i := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _; rw [pow_succ']; ac_rfl
    rw [htail]
    cases k with
    | zero =>
      simp only [lane, pow_zero, Nat.div_one, Nat.zero_lt_succ, ite_true]
      rw [Nat.mul_add_mod_self_left]
      exact Nat.mod_eq_of_lt (hc 0 (Nat.zero_lt_succ n))
    | succ k =>
      have hc0 : c 0 < B := hc 0 (Nat.zero_lt_succ n)
      have hdiv : (B * ∑ i ∈ Finset.range n, c (i + 1) * B ^ i + c 0) / B =
          ∑ i ∈ Finset.range n, c (i + 1) * B ^ i := by
        rw [Nat.mul_add_div B_pos, Nat.div_eq_of_lt hc0, add_zero]
      have hlane : lane (B * ∑ i ∈ Finset.range n, c (i + 1) * B ^ i + c 0) (k + 1) =
          lane (∑ i ∈ Finset.range n, c (i + 1) * B ^ i) k := by
        simp only [lane, pow_succ', ← Nat.div_div_eq_div_mul, hdiv]
      rw [hlane, ih (c := fun i => c (i + 1)) (fun i hi => hc (i + 1) (Nat.succ_lt_succ hi))]
      simp only [Nat.add_lt_add_iff_right]

private lemma valid_of_sum {n M : Nat} {c : Nat → Nat}
    (hM : M ≤ B) (hc : ∀ i < n, c i < M) (hMpos : 0 < M) :
    Valid n M (∑ i ∈ Finset.range n, c i * B ^ i) := by
  have hcB : ∀ i < n, c i < B := fun i hi => lt_of_lt_of_le (hc i hi) hM
  refine ⟨sum_lt_pow hcB, fun i => ?_⟩
  rw [lane_sum hcB]
  split_ifs with h
  · exact hc i h
  · exact hMpos

private lemma valid_mono {n M₁ M₂ a : Nat} (h : Valid n M₁ a) (hle : M₁ ≤ M₂) :
    Valid n M₂ a :=
  ⟨h.1, fun i => lt_of_lt_of_le (h.2 i) hle⟩

private lemma valid_le_len {n n' M a : Nat} (h : Valid n M a) (hle : n ≤ n') :
    Valid n' M a :=
  ⟨lt_of_lt_of_le h.1 (Nat.pow_le_pow_right B_pos hle), h.2⟩

private lemma lane_add_of_valid {n M₁ M₂ a b : Nat}
    (ha : Valid n M₁ a) (hb : Valid n M₂ b) (hsum : M₁ + M₂ ≤ B) :
    Valid n (M₁ + M₂) (a + b) ∧ ∀ i, lane (a + b) i = lane a i + lane b i := by
  have heq : a + b = ∑ i ∈ Finset.range n, (lane a i + lane b i) * B ^ i := by
    conv_lhs => rw [eq_sum_lanes ha.1, eq_sum_lanes hb.1]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro i _; exact (Nat.add_mul _ _ _).symm
  have hc : ∀ i < n, lane a i + lane b i < B := fun i _ => by
    have := ha.2 i; have := hb.2 i; omega
  rw [heq]
  refine ⟨⟨sum_lt_pow hc, fun i => ?_⟩, fun i => ?_⟩
  · rw [lane_sum hc]
    split_ifs with hi
    · have := ha.2 i; have := hb.2 i; omega
    · have := ha.2 0; have := hb.2 0; omega
  · rw [lane_sum hc]
    split_ifs with hi
    · rfl
    · rw [lane_eq_zero_of_lt ha.1 (Nat.le_of_not_lt hi),
          lane_eq_zero_of_lt hb.1 (Nat.le_of_not_lt hi)]

private lemma lane_sub_of_valid {n a b : Nat}
    (ha : Valid n B a) (hb : Valid n B b) (hle : ∀ i, lane b i ≤ lane a i) :
    Valid n B (a - b) ∧ ∀ i, lane (a - b) i = lane a i - lane b i := by
  let d := ∑ i ∈ Finset.range n, (lane a i - lane b i) * B ^ i
  have hc : ∀ i < n, lane a i - lane b i < B := fun i _ =>
    lt_of_le_of_lt (Nat.sub_le _ _) (ha.2 i)
  have hd_add : d + b = a := by
    conv_rhs => rw [eq_sum_lanes ha.1]
    conv_lhs => rw [eq_sum_lanes hb.1]
    dsimp only [d]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [← add_mul, Nat.sub_add_cancel (hle i)]
  have hsub : a - b = d := by omega
  rw [hsub]
  refine ⟨⟨sum_lt_pow hc, fun i => ?_⟩, fun i => ?_⟩
  · rw [lane_sum hc]
    split_ifs with hi
    · exact hc i hi
    · exact B_pos
  · rw [lane_sum hc]
    split_ifs with hi
    · rfl
    · rw [lane_eq_zero_of_lt ha.1 (Nat.le_of_not_lt hi),
          lane_eq_zero_of_lt hb.1 (Nat.le_of_not_lt hi)]

private lemma lane_mul_scalar {n M c a : Nat}
    (ha : Valid n M a) (hbound : ∀ i, c * lane a i < B) :
    c * a < B ^ n ∧ ∀ i, lane (c * a) i = c * lane a i := by
  have heq : c * a = ∑ i ∈ Finset.range n, (c * lane a i) * B ^ i := by
    conv_lhs => rw [eq_sum_lanes ha.1]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro i _; exact (Nat.mul_assoc _ _ _).symm
  rw [heq]
  have hc : ∀ i < n, c * lane a i < B := fun i _ => hbound i
  refine ⟨sum_lt_pow hc, fun i => ?_⟩
  rw [lane_sum hc]
  split_ifs with hi
  · rfl
  · rw [lane_eq_zero_of_lt ha.1 (Nat.le_of_not_lt hi), mul_zero]

private lemma ones_mul_sub (n : Nat) :
    (∑ i ∈ Finset.range n, B ^ i) * (B - 1) = B ^ n - 1 := by
  induction n with
  | zero => simp only [Finset.range_zero, Finset.sum_empty, zero_mul, pow_zero, Nat.sub_self]
  | succ n ih =>
    rw [Finset.sum_range_succ, add_mul, ih]
    have h1 : 1 ≤ B ^ n := Nat.one_le_pow _ _ B_pos
    have h2 : B ^ n * (B - 1) + B ^ n = B ^ (n + 1) := by
      rw [pow_succ, ← mul_add_one]
      have : B - 1 + 1 = B := by decide
      rw [this]
    omega

private lemma mkOnes_eq_sum (n : Nat) :
    mkOnes n = ∑ i ∈ Finset.range n, B ^ i := by
  simp only [mkOnes]
  have hsh : 1 <<< (64 * n) = B ^ n := by
    rw [Nat.shiftLeft_eq, one_mul, B_eq_pow, ← pow_mul]
  rw [hsh, ← ones_mul_sub n, Nat.mul_div_cancel _ (by decide)]

private lemma lane_mkOnes (n i : Nat) :
    lane (mkOnes n) i = if i < n then 1 else 0 := by
  rw [mkOnes_eq_sum]
  have : ∑ j ∈ Finset.range n, B ^ j = ∑ j ∈ Finset.range n, 1 * B ^ j := by
    apply Finset.sum_congr rfl; intro j _; exact (Nat.one_mul _).symm
  rw [this, lane_sum (fun _ _ => by decide)]

private lemma mkOnes_lt (n : Nat) : mkOnes n < B ^ n := by
  rw [mkOnes_eq_sum]
  have : ∑ j ∈ Finset.range n, B ^ j = ∑ j ∈ Finset.range n, 1 * B ^ j := by
    apply Finset.sum_congr rfl; intro j _; exact (Nat.one_mul _).symm
  rw [this]
  exact sum_lt_pow (fun _ _ => by decide)

-- ============================================================
-- Soundness of swarModLazy & swarModExact (for arbitrary length m)
-- ============================================================

private noncomputable def swarModLazy_sound_cert : PLift (∀ {m q c : Nat},
    2 ≤ q → Valid m H c → (∀ i, lane c i * (H / q) < B) →
    let ones := mkOnes m
    let mask25 := (Q25 - 1) * ones
    let r1 := swarModLazy q (H / q) mask25 c
    Valid m (2 * q) r1 ∧ ∀ i, lane r1 i % q = lane c i % q) := chain cert_400 (by
  intro m q c hq hc hcmu ones mask25 r1
  have hones_valid : Valid m 2 ones := ⟨mkOnes_lt m, fun i => by rw [lane_mkOnes]; split_ifs <;> omega⟩
  have hmask25 : mask25 < B ^ m ∧ ∀ i, lane mask25 i = if i < m then Q25 - 1 else 0 := by
    have h := lane_mul_scalar (c := Q25 - 1) hones_valid (fun i => by
      rw [lane_mkOnes]; split_ifs <;> decide)
    refine ⟨h.1, fun i => ?_⟩
    rw [h.2, lane_mkOnes]; split_ifs <;> simp only [mul_one, mul_zero]
  have hcmu_mul : (H / q) * c < B ^ m ∧ ∀ i, lane (c * (H / q)) i = lane c i * (H / q) := by
    have h := lane_mul_scalar (c := H / q) hc (fun i => by rw [mul_comm]; exact hcmu i)
    refine ⟨h.1, fun i => ?_⟩
    rw [mul_comm c (H / q), h.2, mul_comm]
  set quo := Nat.land ((c * (H / q)) >>> 39) mask25
  have hquo_lane : ∀ i, lane quo i = (lane c i * (H / q)) / H := by
    intro i
    apply Nat.eq_of_testBit_eq
    intro j
    by_cases hj64 : j < 64
    · rw [← testBit_eq_testBit_lane _ i j hj64]
      dsimp only [quo]
      rw [land_eq_and, Nat.testBit_and, Nat.testBit_shiftRight, testBit_eq_testBit_lane _ i j hj64, hmask25.2]
      by_cases him : i < m
      · simp only [him, ite_true]
        by_cases hj25 : j < 25
        · have hm25 : (Q25 - 1).testBit j = true := by
            rw [Q25_eq_pow, Nat.testBit_two_pow_sub_one]; exact decide_eq_true hj25
          rw [hm25, Bool.and_true]
          have hadd : 39 + (64 * i + j) = 64 * i + (j + 39) := by omega
          rw [hadd, testBit_eq_testBit_lane _ i (j + 39) (by omega), hcmu_mul.2,
              H_eq_pow, Nat.testBit_div_two_pow, add_comm]
        · have hm25 : (Q25 - 1).testBit j = false := by
            rw [Q25_eq_pow, Nat.testBit_two_pow_sub_one]; exact decide_eq_false hj25
          rw [hm25, Bool.and_false]
          symm
          apply Nat.testBit_lt_two_pow
          have hlt : lane c i * (H / q) / H < 2 ^ 25 := by
            rw [Nat.div_lt_iff_lt_mul H_pos]
            have : 2 ^ 25 * H = B := by decide
            rw [this]; exact hcmu i
          exact lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hj25))
      · simp only [him, ite_false, Nat.zero_testBit, Bool.and_false]
        rw [lane_eq_zero_of_lt hc.1 (Nat.le_of_not_lt him), zero_mul, Nat.zero_div, Nat.zero_testBit]
    · have h1 : lane quo i < 2 ^ j :=
        lt_of_lt_of_le (Nat.mod_lt _ B_pos) (by rw [B_eq_pow]; exact Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hj64))
      have h2 : lane c i * (H / q) / H < 2 ^ j := by
        have hlt : lane c i * (H / q) / H < B := lt_of_le_of_lt (Nat.div_le_self _ _) (hcmu i)
        exact lt_of_lt_of_le hlt (by rw [B_eq_pow]; exact Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hj64))
      rw [Nat.testBit_lt_two_pow h1, Nat.testBit_lt_two_pow h2]
  have hquo_lt : quo < B ^ m := by
    have hle : quo ≤ mask25 := by dsimp only [quo]; rw [land_eq_and]; exact Nat.and_le_right
    exact lt_of_le_of_lt hle hmask25.1
  have hquo_valid : Valid m B quo := ⟨hquo_lt, fun i => Nat.mod_lt _ B_pos⟩
  have hq_quo_le : ∀ i, q * lane quo i ≤ lane c i := by
    intro i
    rw [hquo_lane]
    have hqmu : q * (H / q) ≤ H := Nat.mul_div_le H q
    have h1 : q * (lane c i * (H / q) / H) ≤ (q * (lane c i * (H / q))) / H := by
      rw [Nat.le_div_iff_mul_le H_pos]
      calc q * (lane c i * (H / q) / H) * H
          = q * (lane c i * (H / q) / H * H) := Nat.mul_assoc _ _ _
        _ ≤ q * (lane c i * (H / q)) := Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)
    have h2 : q * (lane c i * (H / q)) ≤ lane c i * H := by
      calc q * (lane c i * (H / q)) = lane c i * (q * (H / q)) := by ac_rfl
        _ ≤ lane c i * H := Nat.mul_le_mul_left _ hqmu
    have h3 : (q * (lane c i * (H / q))) / H ≤ lane c i := by
      rw [Nat.div_le_iff_le_mul_add_pred H_pos]
      have : lane c i * H ≤ H * lane c i + (H - 1) := by rw [Nat.mul_comm]; omega
      exact le_trans h2 this
    exact le_trans h1 h3
  have hq_quo_lt : ∀ i, lane c i - q * lane quo i < 2 * q := fun i => by
    rw [hquo_lane]; exact barrett_rem_lt q (lane c i) hq (hc.2 i)
  have hqquo : Valid m B (q * quo) ∧ ∀ i, lane (q * quo) i = q * lane quo i := by
    have h := lane_mul_scalar (c := q) hquo_valid (fun i =>
      lt_of_le_of_lt (hq_quo_le i) (lt_of_lt_of_le (hc.2 i) (by decide)))
    exact ⟨⟨h.1, fun i => by rw [h.2]; exact lt_of_le_of_lt (hq_quo_le i) (lt_of_lt_of_le (hc.2 i) (by decide))⟩, h.2⟩
  have hr1_eq : r1 = c - q * quo := by simp only [r1, swarModLazy, force_eq]; rfl
  rw [hr1_eq]
  have hr1 := lane_sub_of_valid (valid_mono hc (by decide)) hqquo.1 (fun i => by rw [hqquo.2]; exact hq_quo_le i)
  refine ⟨⟨hr1.1.1, fun i => by rw [hr1.2, hqquo.2]; exact hq_quo_lt i⟩, fun i => ?_⟩
  have hci : lane c i = q * lane quo i + lane (c - q * quo) i := by
    rw [hr1.2, hqquo.2, Nat.add_sub_of_le (hq_quo_le i)]
  rw [hci, Nat.mul_add_mod])

private lemma swarModLazy_sound {m q c : Nat}
    (hq : 2 ≤ q) (hc : Valid m H c) (hcmu : ∀ i, lane c i * (H / q) < B) :
    let ones := mkOnes m
    let mask25 := (Q25 - 1) * ones
    let r1 := swarModLazy q (H / q) mask25 c
    Valid m (2 * q) r1 ∧ ∀ i, lane r1 i % q = lane c i % q :=
  swarModLazy_sound_cert.down hq hc hcmu

private noncomputable def swarModExact_sound_cert : PLift (∀ {m q c : Nat},
    2 ≤ q → 2 * q ≤ H → Valid m H c → (∀ i, lane c i * (H / q) < B) →
    let ones := mkOnes m
    let mask25 := (Q25 - 1) * ones
    let hqOnes := (H - q) * ones
    Valid m q (swarModExact q (H / q) mask25 ones hqOnes c) ∧
    ∀ i, lane (swarModExact q (H / q) mask25 ones hqOnes c) i = lane c i % q) := chain swarModLazy_sound_cert (by
  intro m q c hq hqH hc hcmu ones mask25 hqOnes
  have hlazy := swarModLazy_sound hq hc hcmu
  dsimp only at hlazy
  set r1 := swarModLazy q (H / q) mask25 c
  have hr1_v : Valid m (2 * q) r1 := hlazy.1
  have hones_valid : Valid m 2 ones := ⟨mkOnes_lt m, fun i => by rw [lane_mkOnes]; split_ifs <;> omega⟩
  have hqOnes_spec : hqOnes < B ^ m ∧ ∀ i, lane hqOnes i = if i < m then H - q else 0 := by
    have h := lane_mul_scalar (c := H - q) hones_valid (fun i => by
      rw [lane_mkOnes]; split_ifs <;> (dsimp only [H, B]; omega))
    refine ⟨h.1, fun i => ?_⟩
    rw [h.2, lane_mkOnes]; split_ifs <;> simp only [mul_one, mul_zero]
  have hr1_add : Valid m (2 * q + (H - q)) (r1 + hqOnes) ∧
      ∀ i, lane (r1 + hqOnes) i = lane r1 i + lane hqOnes i := by
    have hq_v : Valid m (H - q + 1) hqOnes := ⟨hqOnes_spec.1, fun i => by rw [hqOnes_spec.2]; split_ifs <;> (dsimp only [H]; omega)⟩
    have h := lane_add_of_valid hr1_v hq_v (by dsimp only [H, B] at hqH ⊢; omega)
    exact ⟨⟨h.1.1, fun i => by rw [h.2, hqOnes_spec.2]; have := hr1_v.2 i; split_ifs <;> (dsimp only [H]; omega)⟩, h.2⟩
  set cy := Nat.land ((r1 + hqOnes) >>> 39) ones
  have hcy_lane : ∀ i, lane cy i = if lane r1 i ≥ q then 1 else 0 := by
    intro i
    apply Nat.eq_of_testBit_eq
    intro j
    by_cases hj64 : j < 64
    · rw [← testBit_eq_testBit_lane _ i j hj64]
      dsimp only [cy]
      rw [land_eq_and, Nat.testBit_and, Nat.testBit_shiftRight, testBit_eq_testBit_lane _ i j hj64, lane_mkOnes]
      by_cases him : i < m
      · simp only [him, ite_true]
        cases j with
        | zero =>
          simp only [add_zero, Nat.testBit_one_zero, Bool.and_true]
          have h39 : 39 + 64 * i = 64 * i + 39 := by omega
          rw [h39, testBit_eq_testBit_lane _ i 39 (by decide), hr1_add.2, hqOnes_spec.2, if_pos him]
          rw [Nat.testBit_eq_decide_div_mod_eq, ← H_eq_pow]
          have hri := hr1_v.2 i
          by_cases hge : lane r1 i ≥ q
          · rw [if_pos hge]
            have hdiv : (lane r1 i + (H - q)) / H = 1 := by
              have heq : lane r1 i + (H - q) = (lane r1 i - q) + 1 * H := by dsimp only [H] at hqH ⊢; omega
              rw [heq, Nat.add_mul_div_right _ _ H_pos, Nat.div_eq_of_lt (by dsimp only [H] at hqH ⊢; omega), zero_add]
            rw [hdiv]; decide
          · rw [if_neg hge]
            have hdiv : (lane r1 i + (H - q)) / H = 0 := Nat.div_eq_of_lt (by dsimp only [H] at hqH ⊢; omega)
            rw [hdiv]; decide
        | succ j =>
          have h1 : (1 : Nat).testBit (j + 1) = false := by
            apply Nat.testBit_lt_two_pow
            have : 2 ≤ 2 ^ (j + 1) := Nat.le_self_pow (Nat.succ_ne_zero j) 2
            omega
          rw [h1, Bool.and_false]
          symm
          split_ifs
          · exact h1
          · exact Nat.zero_testBit _
      · simp only [him, ite_false, Nat.zero_testBit, Bool.and_false]
        have hr0 : lane r1 i = 0 := lane_eq_zero_of_lt hr1_v.1 (Nat.le_of_not_lt him)
        rw [hr0, if_neg (by omega), Nat.zero_testBit]
    · have h1 : lane cy i < 2 ^ j :=
        lt_of_lt_of_le (Nat.mod_lt _ B_pos) (by rw [B_eq_pow]; exact Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hj64))
      have h2 : (if lane r1 i ≥ q then 1 else 0) < 2 ^ j := by
        have : 2 ≤ 2 ^ j := Nat.le_self_pow (by omega) 2
        split_ifs <;> omega
      rw [Nat.testBit_lt_two_pow h1, Nat.testBit_lt_two_pow h2]
  have hcy_lt : cy < B ^ m := by
    have hle : cy ≤ ones := by dsimp only [cy]; rw [land_eq_and]; exact Nat.and_le_right
    exact lt_of_le_of_lt hle hones_valid.1
  have hcy_valid : Valid m 2 cy := ⟨hcy_lt, fun i => by rw [hcy_lane]; split_ifs <;> omega⟩
  have hqcy : Valid m B (q * cy) ∧ ∀ i, lane (q * cy) i = q * lane cy i := by
    have h := lane_mul_scalar (c := q) hcy_valid (fun i => by
      rw [hcy_lane]; split_ifs <;> (dsimp only [H, B] at hqH ⊢; omega))
    exact ⟨⟨h.1, fun i => by rw [h.2, hcy_lane]; split_ifs <;> (dsimp only [H, B] at hqH ⊢; omega)⟩, h.2⟩
  have hres := lane_sub_of_valid (valid_mono hr1_v (by dsimp only [H, B] at hqH ⊢; omega)) hqcy.1 (fun i => by
    rw [hqcy.2, hcy_lane]; split_ifs with hge <;> omega)
  have hswar_eq : swarModExact q (H / q) mask25 ones hqOnes c = r1 - q * cy := by
    simp only [swarModExact, force_eq, r1, swarModLazy, cy]
  rw [hswar_eq]
  have hlane_mod : ∀ i, lane (r1 - q * cy) i = lane c i % q := by
    intro i
    rw [hres.2, hqcy.2, hcy_lane, ← hlazy.2 i]
    have hri := hr1_v.2 i
    split_ifs with hge
    · rw [mul_one]
      have hsub : lane r1 i - q < q := by omega
      have : lane r1 i = q + (lane r1 i - q) := by omega
      conv_rhs => rw [this, Nat.add_mod_left]
      exact (Nat.mod_eq_of_lt hsub).symm
    · rw [mul_zero, Nat.sub_zero]
      exact (Nat.mod_eq_of_lt (by omega)).symm
  refine ⟨⟨hres.1.1, fun i => ?_⟩, hlane_mod⟩
  rw [hlane_mod]
  exact Nat.mod_lt _ (by omega))

private lemma swarModExact_sound {m q c : Nat}
    (hq : 2 ≤ q) (hqH : 2 * q ≤ H)
    (hc : Valid m H c) (hcmu : ∀ i, lane c i * (H / q) < B) :
    let ones := mkOnes m
    let mask25 := (Q25 - 1) * ones
    let hqOnes := (H - q) * ones
    Valid m q (swarModExact q (H / q) mask25 ones hqOnes c) ∧
    ∀ i, lane (swarModExact q (H / q) mask25 ones hqOnes c) i = lane c i % q :=
  swarModExact_sound_cert.down hq hqH hc hcmu

private lemma lane_mul_mu_lt_B {M q x : Nat} (hq : 2 ≤ q) (hx : x < M)
    (hM : M ≤ 1300 * q * q + 1) (hq16 : q < 16384) :
    x * (H / q) < B := by
  have hqmu : q * (H / q) ≤ H := Nat.mul_div_le H q
  have h1 : x * (H / q) * q ≤ M * H := by
    calc x * (H / q) * q = x * (q * (H / q)) := by ac_rfl
      _ ≤ M * H := Nat.mul_le_mul (le_of_lt hx) hqmu
  have hM' : M ≤ (1300 * 16384 + 1) * q := by
    have h1' : 1300 * q * q ≤ 1300 * 16384 * q :=
      Nat.mul_le_mul_right q (Nat.mul_le_mul_left 1300 (le_of_lt hq16))
    have : (1300 * 16384 + 1) * q = 1300 * 16384 * q + q := by rw [Nat.add_mul, Nat.one_mul]
    omega
  have hH : (1300 * 16384 + 1) * H < B := by decide
  have h2 : M * H < B * q := by
    calc M * H ≤ ((1300 * 16384 + 1) * q) * H := Nat.mul_le_mul_right H hM'
      _ = ((1300 * 16384 + 1) * H) * q := by ac_rfl
      _ < B * q := Nat.mul_lt_mul_of_pos_right hH (by omega)
  exact Nat.lt_of_mul_lt_mul_right (lt_of_le_of_lt h1 h2)

private lemma land_mask14_valid {m x : Nat} :
    Valid m 16384 (Nat.land x (16383 * mkOnes m)) := by
  have hones_v : Valid m 2 (mkOnes m) := ⟨mkOnes_lt m, fun i => by rw [lane_mkOnes]; split_ifs <;> omega⟩
  have hmask : 16383 * mkOnes m < B ^ m ∧ ∀ i, lane (16383 * mkOnes m) i = if i < m then 16383 else 0 := by
    have h := lane_mul_scalar (c := 16383) hones_v (fun i => by rw [lane_mkOnes]; split_ifs <;> decide)
    refine ⟨h.1, fun i => ?_⟩
    rw [h.2, lane_mkOnes]; split_ifs <;> simp only [mul_one, mul_zero]
  have hlt : Nat.land x (16383 * mkOnes m) < B ^ m := by
    have hle : Nat.land x (16383 * mkOnes m) ≤ 16383 * mkOnes m := by rw [land_eq_and]; exact Nat.and_le_right
    exact lt_of_le_of_lt hle hmask.1
  refine ⟨hlt, fun i => ?_⟩
  have hlane_eq : lane (Nat.land x (16383 * mkOnes m)) i = Nat.land (lane x i) (lane (16383 * mkOnes m) i) := by
    apply Nat.eq_of_testBit_eq; intro j
    by_cases hj64 : j < 64
    · rw [← testBit_eq_testBit_lane _ i j hj64, land_eq_and, land_eq_and, Nat.testBit_and, Nat.testBit_and,
          testBit_eq_testBit_lane _ i j hj64, testBit_eq_testBit_lane _ i j hj64]
    · have h1 : lane (Nat.land x (16383 * mkOnes m)) i < 2 ^ j :=
        lt_of_lt_of_le (Nat.mod_lt _ B_pos) (by rw [B_eq_pow]; exact Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hj64))
      have h2 : Nat.land (lane x i) (lane (16383 * mkOnes m) i) < 2 ^ j := by
        have hle : Nat.land (lane x i) (lane (16383 * mkOnes m) i) ≤ lane (16383 * mkOnes m) i := by
          rw [land_eq_and]; exact Nat.and_le_right
        exact lt_of_le_of_lt hle (lt_of_lt_of_le (Nat.mod_lt _ B_pos) (by rw [B_eq_pow]; exact Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hj64)))
      rw [Nat.testBit_lt_two_pow h1, Nat.testBit_lt_two_pow h2]
  rw [hlane_eq, land_eq_and]
  have hle : lane x i &&& lane (16383 * mkOnes m) i ≤ lane (16383 * mkOnes m) i := Nat.and_le_right
  have hm : lane (16383 * mkOnes m) i < 16384 := by rw [hmask.2]; split_ifs <;> omega
  omega

-- ============================================================
-- Polynomial decoding lemmas
-- ============================================================

private lemma decode_eq_of_lt {n n' q a : Nat} (ha : a < B ^ n) (hle : n ≤ n') :
    decode n' q a = decode n q a := by
  simp only [decode]
  symm
  apply Finset.sum_subset (Finset.range_mono hle)
  intro i _ hi
  rw [Finset.mem_range, not_lt] at hi
  rw [lane_eq_zero_of_lt ha hi, Nat.cast_zero, map_zero, zero_mul]

private lemma decode_mod_eq {n q a b : Nat}
    (h : ∀ i < n, lane b i = lane a i % q) :
    decode n q b = decode n q a := by
  simp only [decode]
  apply Finset.sum_congr rfl
  intro i hi
  rw [h i (Finset.mem_range.mp hi), ZMod.natCast_mod]

private lemma decode_zero (n q : Nat) : decode n q 0 = 0 := by
  simp only [decode, lane_zero, Nat.cast_zero, map_zero, zero_mul, Finset.sum_const_zero]

private lemma decode_one {n q : Nat} (hn : 1 ≤ n) : decode n q 1 = 1 := by
  simp only [decode]
  rw [Finset.sum_eq_single 0]
  · simp only [lane_one, ite_true, Nat.cast_one, map_one, pow_zero, mul_one]
  · intro i _ hi0; simp only [lane_one, hi0, ite_false, Nat.cast_zero, map_zero, zero_mul]
  · intro h0; exfalso; exact h0 (Finset.mem_range.mpr hn)

private lemma decode_B {n q : Nat} (hn : 2 ≤ n) : decode n q B = X := by
  simp only [decode]
  rw [Finset.sum_eq_single 1]
  · simp only [lane_B, ite_true, Nat.cast_one, map_one, pow_one, one_mul]
  · intro i _ hi1; simp only [lane_B, hi1, ite_false, Nat.cast_zero, map_zero, zero_mul]
  · intro h1; exfalso; exact h1 (Finset.mem_range.mpr hn)

private lemma decode_add {n q a b : Nat}
    (h : ∀ i < n, lane (a + b) i = lane a i + lane b i) :
    decode n q (a + b) = decode n q a + decode n q b := by
  simp only [decode, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  rw [h i (Finset.mem_range.mp hi), Nat.cast_add, map_add, add_mul]

private lemma decode_sub {n q a b : Nat}
    (hle : ∀ i < n, lane b i ≤ lane a i)
    (h : ∀ i < n, lane (a - b) i = lane a i - lane b i) :
    decode n q (a - b) = decode n q a - decode n q b := by
  simp only [decode, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' := Finset.mem_range.mp hi
  rw [h i hi', Nat.cast_sub (hle i hi'), map_sub, sub_mul]

private lemma decode_mul_scalar {n q c a : Nat}
    (h : ∀ i < n, lane (c * a) i = c * lane a i) :
    decode n q (c * a) = C (c : ZMod q) * decode n q a := by
  simp only [decode, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [h i (Finset.mem_range.mp hi), Nat.cast_mul, map_mul, mul_assoc]

-- ============================================================
-- Soundness of buildF (connects F to P n mod q)
-- ============================================================

private lemma shiftAdd_step {m q acc c : Nat} (hqB : q ≤ B) (hacc : Valid m q acc) (hc : c < q) :
    Valid (m + 1) q ((acc <<< 64) + c) ∧
    decode (m + 1) q ((acc <<< 64) + c) = decode m q acc * X + C (c : ZMod q) := by
  have hcB : c < B := lt_of_lt_of_le hc hqB
  have hsh : acc <<< 64 = acc * B := by rw [Nat.shiftLeft_eq, ← B_eq_pow]
  have hlt : acc * B + c < B ^ (m + 1) := by
    have h1 : acc + 1 ≤ B ^ m := hacc.1
    have h2 : acc * B + B ≤ B ^ m * B := by
      have := Nat.mul_le_mul_right B h1
      rwa [add_mul, one_mul] at this
    rw [pow_succ]
    exact lt_of_lt_of_le (Nat.add_lt_add_left hcB (acc * B)) h2
  have hlane0 : lane (acc * B + c) 0 = c := by
    simp only [lane, pow_zero, Nat.div_one]
    rw [mul_comm acc B, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hcB]
  have hlaneS : ∀ i, lane (acc * B + c) (i + 1) = lane acc i := by
    intro i
    have hdiv : (acc * B + c) / B = acc := by
      rw [mul_comm acc B, Nat.mul_add_div B_pos, Nat.div_eq_of_lt hcB, add_zero]
    simp only [lane, pow_succ', ← Nat.div_div_eq_div_mul, hdiv]
  rw [hsh]
  refine ⟨⟨hlt, fun i => ?_⟩, ?_⟩
  · cases i with
    | zero => rw [hlane0]; exact hc
    | succ i => rw [hlaneS]; exact hacc.2 i
  · simp only [decode]
    rw [Finset.sum_range_succ', Finset.sum_mul, hlane0, pow_zero, mul_one]
    have hsum : (∑ x ∈ Finset.range m, C ((lane (acc * B + c) (x + 1) : Nat) : ZMod q) * X ^ (x + 1)) =
        ∑ x ∈ Finset.range m, C ((lane acc x : Nat) : ZMod q) * X ^ x * X := by
      apply Finset.sum_congr rfl; intro i _
      rw [hlaneS i, pow_succ, ← mul_assoc]
    rw [hsum]

private noncomputable def buildFInner_sound_cert : PLift (∀ (q k : Nat), 2 ≤ q → q ≤ B →
    ∀ (m rem : Nat) (ps : List Nat) (acc : Nat),
    rem ≤ ps.length → Valid m q acc →
    let res := buildFInner q k rem ps acc
    let step := min k rem
    res.1 = rem - step ∧
    res.2.1 = ps.drop step ∧
    Valid (m + step) q res.2.2 ∧
    decode (m + step) q res.2.2 =
      decode m q acc * X ^ step +
      ∑ j ∈ Finset.range step, C ((ps.getD j 0 : Nat) : ZMod q) * X ^ (step - 1 - j)) := chain swarModExact_sound_cert (by
  intro q k hq hqB
  induction k with
  | zero =>
    intro m rem ps acc _ hacc
    simp only [buildFInner, Nat.zero_min, Nat.sub_zero, List.drop_zero, add_zero, pow_zero,
      mul_one, Finset.range_zero, Finset.sum_empty, hacc, and_self]
  | succ k ih =>
    intro m rem ps acc hlen hacc
    cases rem with
    | zero =>
      simp only [buildFInner, Nat.min_zero, Nat.sub_zero, List.drop_zero, add_zero, pow_zero,
        mul_one, Finset.range_zero, Finset.sum_empty, hacc, and_self]
    | succ rem' =>
      cases ps with
      | nil => simp only [List.length_nil] at hlen; omega
      | cons p ps' =>
        simp only [buildFInner, force_eq]
        have hstep := shiftAdd_step hqB hacc (Nat.mod_lt p (by omega))
        have hih := ih (m + 1) rem' ps' ((acc <<< 64) + p % q)
          (by simp only [List.length_cons] at hlen; omega) hstep.1
        dsimp only at hih
        have hmin : min (k + 1) (rem' + 1) = min k rem' + 1 := Nat.succ_min_succ k rem'
        have hm_eq : m + (min k rem' + 1) = m + 1 + min k rem' := by omega
        refine ⟨by rw [hmin, hih.1]; omega, by rw [hmin, List.drop_succ_cons, hih.2.1],
                by rw [hmin, hm_eq]; exact hih.2.2.1, ?_⟩
        rw [hmin]
        have hdec := hih.2.2.2
        rw [← hm_eq] at hdec
        rw [hdec, hstep.2, add_mul, mul_assoc, ← pow_succ', ZMod.natCast_mod]
        rw [Finset.sum_range_succ']
        simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.sub_zero,
          show min k rem' + 1 - 1 = min k rem' by omega]
        rw [add_assoc]
        congr 1
        rw [add_comm]
        congr 1
        apply Finset.sum_congr rfl; intro j _
        congr 2; omega)

private lemma buildFInner_sound (q k : Nat) (hq : 2 ≤ q) (hqB : q ≤ B)
    (m rem : Nat) (ps : List Nat) (acc : Nat) (hlen : rem ≤ ps.length) (hacc : Valid m q acc) :
    let res := buildFInner q k rem ps acc
    let step := min k rem
    res.1 = rem - step ∧
    res.2.1 = ps.drop step ∧
    Valid (m + step) q res.2.2 ∧
    decode (m + step) q res.2.2 =
      decode m q acc * X ^ step +
      ∑ j ∈ Finset.range step, C ((ps.getD j 0 : Nat) : ZMod q) * X ^ (step - 1 - j) :=
  buildFInner_sound_cert.down q k hq hqB m rem ps acc hlen hacc

private noncomputable def buildFOuter_sound_cert : PLift (∀ (q k : Nat), 2 ≤ q → q ≤ B →
    ∀ (m rem : Nat) (ps : List Nat) (acc : Nat),
    rem ≤ 20 * k → rem ≤ ps.length → Valid m q acc →
    Valid (m + rem) q (buildFOuter q k rem ps acc) ∧
    decode (m + rem) q (buildFOuter q k rem ps acc) =
      decode m q acc * X ^ rem +
      ∑ j ∈ Finset.range rem, C ((ps.getD j 0 : Nat) : ZMod q) * X ^ (rem - 1 - j)) := chain buildFInner_sound_cert (by
  intro q k hq hqB
  induction k with
  | zero =>
    intro m rem ps acc hrem _ hacc
    have h0 : rem = 0 := by omega
    subst h0
    simp only [buildFOuter, add_zero, pow_zero, mul_one, Finset.range_zero, Finset.sum_empty, hacc, and_self]
  | succ k ih =>
    intro m rem ps acc hrem hlen hacc
    simp only [buildFOuter]
    by_cases h0 : rem = 0
    · subst h0
      simp only [beq_self_eq_true, ite_true, add_zero, pow_zero, mul_one, Finset.range_zero, Finset.sum_empty, hacc, and_self]
    · have hne : (rem == 0) = false := beq_false_of_ne h0
      simp only [hne, Bool.false_eq_true, ite_false]
      have hin := buildFInner_sound q 20 hq hqB m rem ps acc hlen hacc
      dsimp only at hin
      set step := min 20 rem
      cases hres : buildFInner q 20 rem ps acc with
      | mk rem' rest =>
        cases rest with
        | mk ps' acc' =>
          simp only [hres, force_eq] at hin ⊢
          obtain ⟨hrem', hps', hacc'_v, hacc'_d⟩ := hin
          have hrem'_le : rem' ≤ 20 * k := by omega
          have hps'_len : rem' ≤ ps'.length := by rw [hps', List.length_drop]; omega
          have hih := ih (m + step) rem' ps' acc' hrem'_le hps'_len hacc'_v
          have hm_eq : m + step + rem' = m + rem := by omega
          rw [hm_eq] at hih
          refine ⟨hih.1, ?_⟩
          rw [hih.2, hacc'_d, add_mul, mul_assoc, ← pow_add, show step + rem' = rem by omega, add_assoc]
          congr 1
          rw [show rem = step + rem' by omega, Finset.sum_range_add, Finset.sum_mul]
          congr 1
          · apply Finset.sum_congr rfl; intro j hj
            have hj' := Finset.mem_range.mp hj
            rw [mul_assoc, ← pow_add]
            congr 2; omega
          · apply Finset.sum_congr rfl; intro j hj
            have hj' := Finset.mem_range.mp hj
            have hgetD : ps'.getD j 0 = ps.getD (step + j) 0 := by
              rw [hps', List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_drop]
            rw [hgetD]
            congr 2; omega)

private lemma buildFOuter_sound (q k : Nat) (hq : 2 ≤ q) (hqB : q ≤ B)
    (m rem : Nat) (ps : List Nat) (acc : Nat) (hrem : rem ≤ 20 * k) (hlen : rem ≤ ps.length) (hacc : Valid m q acc) :
    Valid (m + rem) q (buildFOuter q k rem ps acc) ∧
    decode (m + rem) q (buildFOuter q k rem ps acc) =
      decode m q acc * X ^ rem +
      ∑ j ∈ Finset.range rem, C ((ps.getD j 0 : Nat) : ZMod q) * X ^ (rem - 1 - j) :=
  buildFOuter_sound_cert.down q k hq hqB m rem ps acc hrem hlen hacc

private lemma buildF_sound {n q : Nat} (hn1 : 1 ≤ n) (hn400 : n ≤ 400) (hq : 2 ≤ q) (hq16 : q < 16384) :
    Valid (n + 1) q (buildF n q) ∧
    decode (n + 1) q (buildF n q) = (OMA.S_oeis_a224480.P n).map (Int.castRingHom (ZMod q)) := by
  have h1 := valid_one (n := 1) (q := q) (le_refl 1) hq
  have hout := buildFOuter_sound q 25 hq (by dsimp only [B]; omega) 1 n primes400 1 (by omega)
    (by rw [primes400_length]; exact hn400) h1
  have h1n : 1 + n = n + 1 := by omega
  rw [h1n, decode_one (le_refl 1), one_mul] at hout
  refine ⟨hout.1, ?_⟩
  change decode (n + 1) q (buildFOuter q 25 n primes400 1) = _
  rw [hout.2]
  simp only [OMA.S_oeis_a224480.P, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_sum,
    Polynomial.map_mul, Polynomial.map_C, Int.coe_castRingHom, Int.cast_natCast]
  congr 1
  rw [show Finset.Icc 1 n = Finset.image (· + 1) (Finset.range n) by
    ext k; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
    constructor
    · intro ⟨h1k, hkn⟩; exact ⟨k - 1, by omega, by omega⟩
    · rintro ⟨j, hj, rfl⟩; omega]
  rw [Finset.sum_image (fun _ _ _ _ h => Nat.succ.inj h)]
  apply Finset.sum_congr rfl; intro j hj
  have hj' := Finset.mem_range.mp hj
  have hgd : primes400.getD j 0 = primes400[j]'(by rw [primes400_length]; omega) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [primes400_length]; omega)]
    rfl
  have hjs : j.succ - 1 = j := Nat.succ_sub_one j
  have hnj : n - 1 - j = n - j.succ := by omega
  rw [hjs, hnj, primes400_spec j (by omega), hgd]

private lemma OMA.S_oeis_a224480.P_map_natDegree {n q : Nat} [Fact q.Prime] (hn : 1 ≤ n) :
    ((OMA.S_oeis_a224480.P n).map (Int.castRingHom (ZMod q))).natDegree = n := by
  have h1 : (OMA.S_oeis_a224480.P n).map (Int.castRingHom (ZMod q)) =
      X ^ n + ∑ k ∈ Finset.Icc 1 n, C ((Nat.nth Nat.Prime (k - 1) : Nat) : ZMod q) * X ^ (n - k) := by
    simp only [OMA.S_oeis_a224480.P, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_sum,
      Polynomial.map_mul, Polynomial.map_C, Int.coe_castRingHom, Int.cast_natCast]
  rw [h1, natDegree_add_eq_left_of_natDegree_lt]
  · exact natDegree_X_pow n
  · rw [natDegree_X_pow]
    calc (∑ k ∈ Finset.Icc 1 n, C ((Nat.nth Nat.Prime (k - 1) : Nat) : ZMod q) * X ^ (n - k)).natDegree
        ≤ n - 1 := by
          apply natDegree_sum_le_of_forall_le
          intro k hk
          have hk' := Finset.mem_Icc.mp hk
          exact le_trans (natDegree_C_mul_X_pow_le _ _) (by omega)
      _ < n := by omega

-- ============================================================
-- General polynomial multiplication & Barrett mulMod soundness
-- ============================================================

private noncomputable def mul_lanes_decomp_cert : PLift (∀ {n1 n2 M1 M2 q a b : Nat},
    Valid n1 M1 a → Valid n2 M2 b → n1 * M1 * M2 + 1 ≤ B →
    let e : Nat → Nat := fun k =>
      ∑ i ∈ Finset.range n1, ∑ j ∈ Finset.range n2, if i + j = k then lane a i * lane b j else 0
    (∀ k, e k ≤ n1 * M1 * M2) ∧
    Valid (n1 + n2) (n1 * M1 * M2 + 1) (a * b) ∧
    decode (n1 + n2) q (a * b) = decode n1 q a * decode n2 q b) := chain buildFOuter_sound_cert (by
  intro n1 n2 M1 M2 q a b ha hb hB e
  have he_le : ∀ k, e k ≤ n1 * M1 * M2 := by
    intro k
    dsimp only [e]
    calc ∑ i ∈ Finset.range n1, ∑ j ∈ Finset.range n2, (if i + j = k then lane a i * lane b j else 0)
        ≤ ∑ i ∈ Finset.range n1, (M1 * M2) := by
          apply Finset.sum_le_sum; intro i _
          by_cases hk : i ≤ k ∧ k - i < n2
          · rw [Finset.sum_eq_single (k - i)]
            · rw [if_pos (by omega)]
              exact Nat.mul_le_mul (le_of_lt (ha.2 i)) (le_of_lt (hb.2 (k - i)))
            · intro j _ hne; rw [if_neg (by omega)]
            · intro hnot; exfalso; exact hnot (Finset.mem_range.mpr hk.2)
          · have h0 : ∀ j ∈ Finset.range n2, (if i + j = k then lane a i * lane b j else 0) = 0 := by
              intro j hj; rw [if_neg]; intro heq
              have := Finset.mem_range.mp hj; omega
            rw [Finset.sum_eq_zero h0]; exact Nat.zero_le _
      _ = n1 * (M1 * M2) := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
      _ = n1 * M1 * M2 := (Nat.mul_assoc _ _ _).symm
  have hmul_nat : a * b = ∑ k ∈ Finset.range (n1 + n2), e k * B ^ k := by
    conv_lhs => rw [eq_sum_lanes ha.1, eq_sum_lanes hb.1]
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    have hrhs : ∑ k ∈ Finset.range (n1 + n2), e k * B ^ k =
        ∑ i ∈ Finset.range n1, ∑ j ∈ Finset.range n2,
          ∑ k ∈ Finset.range (n1 + n2), (if i + j = k then lane a i * lane b j * B ^ k else 0) := by
      dsimp only [e]
      simp_rw [Finset.sum_mul, ite_mul, zero_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro i _
      rw [Finset.sum_comm]
    rw [hrhs]
    apply Finset.sum_congr rfl; intro i hi
    apply Finset.sum_congr rfl; intro j hj
    have hij : i + j < n1 + n2 := by
      have := Finset.mem_range.mp hi; have := Finset.mem_range.mp hj; omega
    rw [Finset.sum_eq_single (i + j)]
    · rw [if_pos rfl, pow_add]; ac_rfl
    · intro k _ hne; rw [if_neg (Ne.symm hne)]
    · intro hnot; exfalso; exact hnot (Finset.mem_range.mpr hij)
  have heB : ∀ k < n1 + n2, e k < B := fun k _ => lt_of_le_of_lt (he_le k) (by omega)
  have hvalid : Valid (n1 + n2) (n1 * M1 * M2 + 1) (a * b) := by
    rw [hmul_nat]
    exact valid_of_sum hB (fun k _ => by have := he_le k; omega) (by omega)
  have hmul_poly : decode (n1 + n2) q (a * b) = decode n1 q a * decode n2 q b := by
    simp only [decode]
    have hlhs : ∑ k ∈ Finset.range (n1 + n2), C ((lane (a * b) k : Nat) : ZMod q) * X ^ k =
        ∑ k ∈ Finset.range (n1 + n2), C ((e k : Nat) : ZMod q) * X ^ k := by
      apply Finset.sum_congr rfl; intro k hk
      rw [hmul_nat, lane_sum heB, if_pos (Finset.mem_range.mp hk)]
    rw [hlhs, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    have hlhs2 : ∑ k ∈ Finset.range (n1 + n2), C ((e k : Nat) : ZMod q) * X ^ k =
        ∑ i ∈ Finset.range n1, ∑ j ∈ Finset.range n2,
          ∑ k ∈ Finset.range (n1 + n2),
            (if i + j = k then C ((lane a i : Nat) : ZMod q) * C ((lane b j : Nat) : ZMod q) * X ^ k else 0) := by
      dsimp only [e]
      have hcast : ∀ k, C ((∑ i ∈ Finset.range n1, ∑ j ∈ Finset.range n2,
          if i + j = k then lane a i * lane b j else 0 : Nat) : ZMod q) * X ^ k =
          ∑ i ∈ Finset.range n1, ∑ j ∈ Finset.range n2,
            if i + j = k then C ((lane a i : Nat) : ZMod q) * C ((lane b j : Nat) : ZMod q) * X ^ k else 0 := by
        intro k
        rw [Nat.cast_sum, map_sum, Finset.sum_mul]
        apply Finset.sum_congr rfl; intro i _
        rw [Nat.cast_sum, map_sum, Finset.sum_mul]
        apply Finset.sum_congr rfl; intro j _
        split_ifs
        · simp only [Nat.cast_mul, map_mul]
        · simp only [Nat.cast_zero, map_zero, zero_mul]
      simp_rw [hcast]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro i _
      rw [Finset.sum_comm]
    rw [hlhs2]
    apply Finset.sum_congr rfl; intro i hi
    apply Finset.sum_congr rfl; intro j hj
    have hij : i + j < n1 + n2 := by
      have := Finset.mem_range.mp hi; have := Finset.mem_range.mp hj; omega
    rw [Finset.sum_eq_single (i + j)]
    · rw [if_pos rfl, pow_add]; ac_rfl
    · intro k _ hne; rw [if_neg (Ne.symm hne)]
    · intro hnot; exfalso; exact hnot (Finset.mem_range.mpr hij)
  exact ⟨he_le, hvalid, hmul_poly⟩)

private lemma mul_lanes_decomp {n1 n2 M1 M2 q a b : Nat}
    (ha : Valid n1 M1 a) (hb : Valid n2 M2 b) (hB : n1 * M1 * M2 + 1 ≤ B) :
    Valid (n1 + n2) (n1 * M1 * M2 + 1) (a * b) ∧
    decode (n1 + n2) q (a * b) = decode n1 q a * decode n2 q b :=
  let h := mul_lanes_decomp_cert.down ha hb hB
  ⟨h.2.1, h.2.2⟩

private lemma mkCtx_FG_valid {n q : Nat} (hn1 : 1 ≤ n) (hn400 : n ≤ 400)
    (hq : 2 ≤ q) (hq16 : q < 16384) :
    let ctx := mkCtx n q
    Valid (n + 1) q ctx.F ∧ Valid (n + 1) q ctx.G ∧
    decode (n + 1) q ctx.F = (OMA.S_oeis_a224480.P n).map (Int.castRingHom (ZMod q)) := by
  intro ctx
  have hF := buildF_sound hn1 hn400 hq hq16
  have hG0 : Valid (n + 1) 16384 (Nat.land (buildG n q (H / q) (buildF n q)) (16383 * mkOnes (n + 1))) :=
    land_mask14_valid
  have hG := swarModExact_sound hq (by dsimp only [H]; omega)
    (valid_mono hG0 (by dsimp only [H]; omega))
    (fun i => by
      have h1 : lane (Nat.land (buildG n q (H / q) (buildF n q)) (16383 * mkOnes (n + 1))) i < 16384 := hG0.2 i
      have h2 : H / q ≤ H := Nat.div_le_self H q
      have h3 : 16384 * H < B := by decide
      calc lane _ i * (H / q) ≤ 16384 * H := Nat.mul_le_mul (le_of_lt h1) h2
        _ < B := h3)
  exact ⟨hF.1, hG.1, hF.2⟩

private noncomputable def mulMod_sound_cert : PLift (∀ {n q a b r : Nat},
    2 ≤ n → n ≤ 400 → 2 ≤ q → q < 16384 →
    Valid n q a → Valid n q b →
    let ctx := mkCtx n q
    mulMod ctx a b = some r →
    Valid n q r ∧
    decode (n + 1) q ctx.F ∣ (decode n q a * decode n q b - decode n q r)) := chain mul_lanes_decomp_cert (by
  intro n q a b r hn hn400 hq hq16 ha hb ctx hmul
  obtain ⟨hF_v, hG_v, _⟩ := mkCtx_FG_valid (by omega) hn400 hq hq16
  have hnqq := nqq_le hn400 hq16
  have h1 : n * q * q + 1 ≤ B := by dsimp only [B]; omega
  obtain ⟨hab_v, hab_d⟩ := mul_lanes_decomp (q := q) ha hb h1
  simp only [mulMod, force_eq] at hmul
  set h := a * b
  have hpowN : 2 ^ (64 * n) = B ^ n := by rw [B_eq_pow, ← pow_mul]
  have hHi_raw_eq : h >>> ctx.shN = h / B ^ n := by
    change h >>> (64 * n) = h / B ^ n
    rw [Nat.shiftRight_eq_div_pow, hpowN]
  have hHi_raw_v : Valid n (n * q * q + 1) (h >>> ctx.shN) := by
    rw [hHi_raw_eq]
    refine ⟨?_, fun i => ?_⟩
    · rw [Nat.div_lt_iff_lt_mul (Nat.pow_pos B_pos), ← pow_add]
      exact hab_v.1
    · simp only [lane, Nat.div_div_eq_div_mul, ← pow_add]
      exact hab_v.2 (n + i)
  have hM1_1300 : n * q * q + 1 ≤ 1300 * q * q + 1 := by
    have : n * q * q = n * (q * q) := by ac_rfl
    have : 1300 * q * q = 1300 * (q * q) := by ac_rfl
    have := Nat.mul_le_mul_right (q * q) (show n ≤ 1300 by omega)
    omega
  have hHi_v : Valid n (2 * q) (swarModLazy ctx.q ctx.mu ctx.mask25N (h >>> ctx.shN)) :=
    (swarModLazy_sound hq (valid_mono hHi_raw_v (by dsimp only [H]; omega))
      (fun i => lane_mul_mu_lt_B hq (hHi_raw_v.2 i) hM1_1300 hq16)).1
  set hHi := swarModLazy ctx.q ctx.mu ctx.mask25N (h >>> ctx.shN)
  have h2nqq : n * (2 * q) * q = 2 * (n * q * q) := by ac_rfl
  obtain ⟨hHiG_v, _⟩ := mul_lanes_decomp (q := q) hHi_v hG_v (by rw [h2nqq]; dsimp only [B]; omega)
  set qRaw := Nat.land ((hHi * ctx.G) >>> ctx.shN) ctx.maskN
  have hqRaw_eq : qRaw = ((hHi * ctx.G) / B ^ n) % B ^ n := by
    dsimp only [qRaw]
    change Nat.land ((hHi * ctx.G) >>> (64 * n)) ((1 <<< (64 * n)) - 1) = _
    rw [land_eq_and, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, one_mul,
        Nat.and_two_pow_sub_one_eq_mod, hpowN]
  have hqRaw_v : Valid n (n * (2 * q) * q + 1) qRaw := by
    rw [hqRaw_eq]
    refine ⟨Nat.mod_lt _ (Nat.pow_pos B_pos), fun i => ?_⟩
    by_cases hi : i < n
    · have hdiv : (((hHi * ctx.G) / B ^ n) % B ^ n) / B ^ i =
          (((hHi * ctx.G) / B ^ n) / B ^ i) % B ^ (n - i) := by
        have hpow : B ^ n = B ^ i * B ^ (n - i) := by rw [← pow_add, Nat.add_sub_of_le (le_of_lt hi)]
        rw [hpow, Nat.mod_mul_right_div_self]
      have hB_dvd : B ∣ B ^ (n - i) := dvd_pow_self B (by omega)
      simp only [lane, hdiv, Nat.mod_mod_of_dvd _ hB_dvd, Nat.div_div_eq_div_mul, ← pow_add]
      exact hHiG_v.2 (n + i)
    · rw [lane_eq_zero_of_lt (Nat.mod_lt _ (Nat.pow_pos B_pos)) (Nat.le_of_not_lt hi)]
      omega
  have hM2_1300 : n * (2 * q) * q + 1 ≤ 1300 * q * q + 1 := by
    have : n * (2 * q) * q = (2 * n) * (q * q) := by ac_rfl
    have : 1300 * q * q = 1300 * (q * q) := by ac_rfl
    have := Nat.mul_le_mul_right (q * q) (show 2 * n ≤ 1300 by omega)
    omega
  have hquo_v : Valid n (2 * q) (swarModLazy ctx.q ctx.mu ctx.mask25N qRaw) :=
    (swarModLazy_sound hq (valid_mono hqRaw_v (by rw [h2nqq]; dsimp only [H]; omega))
      (fun i => lane_mul_mu_lt_B hq (hqRaw_v.2 i) hM2_1300 hq16)).1
  set quo := swarModLazy ctx.q ctx.mu ctx.mask25N qRaw
  obtain ⟨hqF_v, hqF_d⟩ := mul_lanes_decomp (q := q) hquo_v hF_v (by rw [h2nqq]; dsimp only [B]; omega)
  have hqF_len : n + (n + 1) = 2 * n + 1 := by omega
  rw [hqF_len] at hqF_v hqF_d
  have hqF_le_pad : ∀ i, lane (quo * ctx.F) i ≤ 2 * n * q * q := fun i => by
    have hlt : lane (quo * ctx.F) i < n * (2 * q) * q + 1 := hqF_v.2 i
    have : n * (2 * q) * q = 2 * n * q * q := by ac_rfl
    omega
  have hpad_c : 2 * n * q * q = 2 * (n * q * q) := by ac_rfl
  have hones2_v : Valid (2 * n + 1) 2 ctx.ones2N1 :=
    ⟨mkOnes_lt (2 * n + 1), fun i => by change lane (mkOnes (2 * n + 1)) i < 2; rw [lane_mkOnes]; split_ifs <;> omega⟩
  have hpad_mul := lane_mul_scalar (c := 2 * n * q * q) hones2_v (fun i => by
    change 2 * n * q * q * lane (mkOnes (2 * n + 1)) i < B
    rw [lane_mkOnes]; split_ifs <;> (rw [hpad_c]; dsimp only [B]; omega))
  have hpad_lane : ∀ i, lane ctx.pad2N1 i = if i < 2 * n + 1 then 2 * n * q * q else 0 := fun i => by
    change lane ((2 * n * q * q) * ctx.ones2N1) i = _
    rw [hpad_mul.2]
    change 2 * n * q * q * lane (mkOnes (2 * n + 1)) i = _
    rw [lane_mkOnes]; split_ifs <;> simp only [mul_one, mul_zero]
  have hpad_v : Valid (2 * n + 1) (2 * n * q * q + 1) ctx.pad2N1 :=
    ⟨hpad_mul.1, fun i => by rw [hpad_lane]; split_ifs <;> omega⟩
  have hab_v' : Valid (2 * n + 1) (n * q * q + 1) h :=
    valid_le_len hab_v (by omega)
  have hadd := lane_add_of_valid hab_v' hpad_v (by rw [hpad_c]; dsimp only [B]; omega)
  have hqF_le_hp : ∀ i, lane (quo * ctx.F) i ≤ lane (h + ctx.pad2N1) i := fun i => by
    rw [hadd.2, hpad_lane]
    by_cases hi : i < 2 * n + 1
    · rw [if_pos hi]; have := hqF_le_pad i; omega
    · rw [lane_eq_zero_of_lt hqF_v.1 (Nat.le_of_not_lt hi)]; exact Nat.zero_le _
  have hsub := lane_sub_of_valid (valid_mono hadd.1 (by rw [hpad_c]; dsimp only [B]; omega))
    (valid_mono hqF_v (by rw [h2nqq]; dsimp only [B]; omega)) hqF_le_hp
  set diff := h + ctx.pad2N1 - quo * ctx.F
  have hdiff_v : Valid (2 * n + 1) (3 * n * q * q + 1) diff := by
    refine ⟨hsub.1.1, fun i => ?_⟩
    rw [hsub.2, hadd.2, hpad_lane]
    have := hab_v'.2 i
    have h3 : 3 * n * q * q = 3 * (n * q * q) := by ac_rfl
    split_ifs <;> omega
  have h3_H : 3 * n * q * q + 1 ≤ H := by
    have : 3 * n * q * q = 3 * (n * q * q) := by ac_rfl
    dsimp only [H]; omega
  have h3_1300 : 3 * n * q * q + 1 ≤ 1300 * q * q + 1 := by
    have : 3 * n * q * q = (3 * n) * (q * q) := by ac_rfl
    have : 1300 * q * q = 1300 * (q * q) := by ac_rfl
    have := Nat.mul_le_mul_right (q * q) (show 3 * n ≤ 1300 by omega)
    omega
  have hr_swar := swarModExact_sound hq (by dsimp only [H]; omega)
    (valid_mono hdiff_v h3_H) (fun i => lane_mul_mu_lt_B hq (hdiff_v.2 i) h3_1300 hq16)
  set r0 := swarModExact ctx.q ctx.mu ctx.mask25_2N1 ctx.ones2N1 ctx.hqOnes2N1 diff
  by_cases hr_hi : (r0 >>> ctx.shN == 0) = true
  · simp only [hr_hi, ite_true, Option.some.injEq] at hmul
    subst hmul
    have hr0_lt : r0 < B ^ n := by
      have hdiv0 : r0 / B ^ n = 0 := by
        rw [beq_iff_eq] at hr_hi
        change r0 >>> (64 * n) = 0 at hr_hi
        rwa [Nat.shiftRight_eq_div_pow, hpowN] at hr_hi
      rcases (Nat.div_eq_zero_iff).mp hdiv0 with h0 | hlt
      · exact absurd h0 (ne_of_gt (Nat.pow_pos B_pos))
      · exact hlt
    refine ⟨⟨hr0_lt, hr_swar.1.2⟩, ?_⟩
    have hpad_dec : decode (2 * n + 1) q ctx.pad2N1 = 0 := by
      simp only [decode]
      apply Finset.sum_eq_zero; intro i hi
      rw [hpad_lane, if_pos (Finset.mem_range.mp hi)]
      have hmulq : ((2 * n * q * q : Nat) : ZMod q) = 0 := by
        rw [show 2 * n * q * q = (2 * n * q) * q by ac_rfl, Nat.cast_mul, ZMod.natCast_self, mul_zero]
      rw [hmulq, map_zero, zero_mul]
    have hr0_mod : ∀ i, lane r0 i = lane diff i % q := hr_swar.2
    have hr0_dec : decode n q r0 = decode n q a * decode n q b - decode n q quo * decode (n + 1) q ctx.F := by
      rw [← decode_eq_of_lt hr0_lt (by omega : n ≤ 2 * n + 1),
          decode_mod_eq (fun i _ => hr0_mod i),
          decode_sub (fun i _ => hqF_le_hp i) (fun i _ => hsub.2 i),
          decode_add (fun i _ => hadd.2 i), hpad_dec, add_zero, hqF_d,
          decode_eq_of_lt hab_v.1 (by omega : n + n ≤ 2 * n + 1), hab_d]
    refine ⟨decode n q quo, ?_⟩
    rw [hr0_dec, sub_sub_cancel, mul_comm]
  · simp only [hr_hi, ite_false, reduceCtorEq] at hmul)

private lemma mulMod_sound {n q a b r : Nat}
    (hn : 2 ≤ n) (hn400 : n ≤ 400) (hq : 2 ≤ q) (hq16 : q < 16384)
    (ha : Valid n q a) (hb : Valid n q b)
    (hmul : mulMod (mkCtx n q) a b = some r) :
    Valid n q r ∧
    decode (n + 1) q (mkCtx n q).F ∣ (decode n q a * decode n q b - decode n q r) :=
  mulMod_sound_cert.down hn hn400 hq hq16 ha hb hmul

-- ============================================================
-- Soundness of powMod, mkFrobOp, evalFrob, frobTable, applyFrob, prodDiffs
-- ============================================================

private lemma dvd_sub_trans {R : Type*} [CommRing R] {f a b c : R}
    (h1 : f ∣ a - b) (h2 : f ∣ b - c) : f ∣ a - c := by
  rw [← sub_add_sub_cancel a b c]; exact dvd_add h1 h2

private lemma dvd_sub_mul {R : Type*} [CommRing R] {f a₁ a₂ b₁ b₂ : R}
    (ha : f ∣ a₁ - a₂) (hb : f ∣ b₁ - b₂) : f ∣ a₁ * b₁ - a₂ * b₂ := by
  have : a₁ * b₁ - a₂ * b₂ = (a₁ - a₂) * b₁ + a₂ * (b₁ - b₂) := by
    rw [sub_mul, mul_sub, sub_add_sub_cancel]
  rw [this]; exact dvd_add (dvd_mul_of_dvd_left ha _) (dvd_mul_of_dvd_right hb _)

private lemma dvd_sub_pow {R : Type*} [CommRing R] {f a b : R} (h : f ∣ a - b) (k : Nat) :
    f ∣ a ^ k - b ^ k := by
  induction k with
  | zero => simp only [pow_zero, sub_self, dvd_zero]
  | succ k ih => rw [pow_succ, pow_succ]; exact dvd_sub_mul ih h

private noncomputable def powModGo_sound_cert : PLift (∀ {n q : Nat},
    2 ≤ n → n ≤ 400 → 2 ≤ q → q < 16384 →
    ∀ (fuel b e acc r : Nat), e < 2 ^ fuel →
    Valid n q b → Valid n q acc →
    powModGo (mkCtx n q) fuel b e acc = some r →
    Valid n q r ∧
    decode (n + 1) q (mkCtx n q).F ∣ (decode n q acc * (decode n q b) ^ e - decode n q r)) := chain mulMod_sound_cert (by
  intro n q hn hn400 hq hq16 fuel b e acc r he hb hacc hpow
  set ctx := mkCtx n q
  induction fuel generalizing b e acc r with
  | zero =>
    have he0 : e = 0 := by simp only [pow_zero] at he; omega
    subst he0
    simp only [powModGo, Option.some.injEq] at hpow
    subst hpow
    simp only [pow_zero, mul_one, sub_self, dvd_zero, hacc, and_self]
  | succ fuel ih =>
    simp only [powModGo] at hpow
    by_cases he0 : e = 0
    · subst he0
      simp only [beq_self_eq_true, ite_true, Option.some.injEq] at hpow
      subst hpow
      simp only [pow_zero, mul_one, sub_self, dvd_zero, hacc, and_self]
    · have hbe : (e == 0) = false := beq_false_of_ne he0
      simp only [hbe, Bool.false_eq_true, ite_false] at hpow
      cases hna : (if e % 2 == 1 then mulMod ctx acc b else some acc) with
      | none => simp only [hna, reduceCtorEq] at hpow
      | some acc' =>
        simp only [hna] at hpow
        have hacc' : Valid n q acc' ∧
            decode (n + 1) q ctx.F ∣ (decode n q acc * (decode n q b) ^ (e % 2) - decode n q acc') := by
          by_cases hodd : e % 2 = 1
          · simp only [hodd, beq_self_eq_true, ite_true] at hna
            rw [hodd, pow_one]
            exact mulMod_sound hn hn400 hq hq16 hacc hb hna
          · have heven : e % 2 = 0 := by omega
            simp only [heven, show ((0 : Nat) == 1) = false by decide, Bool.false_eq_true,
              ite_false, Option.some.injEq] at hna
            subst hna
            simp only [heven, pow_zero, mul_one, sub_self, dvd_zero, hacc, and_self]
        by_cases he'0 : e / 2 = 0
        · simp only [he'0, beq_self_eq_true, ite_true, Option.some.injEq] at hpow
          subst hpow
          have he1 : e = e % 2 := by omega
          rw [he1]; exact hacc'
        · have hbe' : (e / 2 == 0) = false := beq_false_of_ne he'0
          simp only [hbe', Bool.false_eq_true, ite_false] at hpow
          cases hb' : mulMod ctx b b with
          | none => simp only [hb', reduceCtorEq] at hpow
          | some b' =>
            simp only [hb'] at hpow
            obtain ⟨hb'_v, hb'_d⟩ := mulMod_sound hn hn400 hq hq16 hb hb hb'
            have he'_lt : e / 2 < 2 ^ fuel := by rw [pow_succ'] at he; omega
            obtain ⟨hres_v, hres_d⟩ := ih b' (e / 2) acc' r he'_lt hb'_v hacc'.1 hpow
            refine ⟨hres_v, ?_⟩
            have hstep1 : decode (n + 1) q ctx.F ∣ (decode n q acc * (decode n q b) ^ e -
                decode n q acc' * (decode n q b') ^ (e / 2)) := by
              have hexp : (decode n q b) ^ e =
                  (decode n q b) ^ (e % 2) * ((decode n q b) * (decode n q b)) ^ (e / 2) := by
                rw [← sq, ← pow_mul, ← pow_add]; congr 1; omega
              rw [hexp, ← mul_assoc]
              exact dvd_sub_mul hacc'.2 (dvd_sub_pow hb'_d (e / 2))
            exact dvd_sub_trans hstep1 hres_d)

private lemma powModGo_sound {n q : Nat}
    (hn : 2 ≤ n) (hn400 : n ≤ 400) (hq : 2 ≤ q) (hq16 : q < 16384)
    (fuel b e acc r : Nat) (he : e < 2 ^ fuel)
    (hb : Valid n q b) (hacc : Valid n q acc)
    (hpow : powModGo (mkCtx n q) fuel b e acc = some r) :
    Valid n q r ∧
    decode (n + 1) q (mkCtx n q).F ∣ (decode n q acc * (decode n q b) ^ e - decode n q r) :=
  powModGo_sound_cert.down hn hn400 hq hq16 fuel b e acc r he hb hacc hpow

private noncomputable def mkBabyGo_sound_cert : PLift (∀ {n q : Nat},
    2 ≤ n → n ≤ 400 → 2 ≤ q → q < 16384 →
    ∀ (h : Nat) (Hpoly : (ZMod q)[X]),
    Valid n q h → decode (n + 1) q (mkCtx n q).F ∣ (decode n q h - Hpoly) →
    ∀ (k cur : Nat) (rev : List Nat) (start : Nat) (res : List Nat × Nat),
    Valid n q cur → decode (n + 1) q (mkCtx n q).F ∣ (decode n q cur - Hpoly ^ start) →
    rev.length + 1 = start →
    (∀ j (hj : j < rev.length),
      Valid n q (rev.reverse[j]'(by rw [List.length_reverse]; exact hj)) ∧
      decode (n + 1) q (mkCtx n q).F ∣ (decode n q (rev.reverse[j]'(by rw [List.length_reverse]; exact hj)) - Hpoly ^ (j + 1))) →
    mkBabyGo (mkCtx n q) h k cur rev = some res →
    res.1.length = rev.length + k ∧
    (∀ j (hj : j < res.1.length),
      Valid n q (res.1[j]'hj) ∧
      decode (n + 1) q (mkCtx n q).F ∣ (decode n q (res.1[j]'hj) - Hpoly ^ (j + 1))) ∧
    Valid n q res.2 ∧
    decode (n + 1) q (mkCtx n q).F ∣ (decode n q res.2 - Hpoly ^ (start + k))) := chain powModGo_sound_cert (by
  intro n q hn hn400 hq hq16 h Hpoly hh_v hh_d k cur rev start res hcur_v hcur_d hrev_len hrev hmk
  induction k generalizing cur rev start res with
  | zero =>
    simp only [mkBabyGo, Option.some.injEq] at hmk
    subst hmk
    simp only [add_zero, List.length_reverse]
    exact ⟨trivial, hrev, hcur_v, hcur_d⟩
  | succ k ih =>
    simp only [mkBabyGo] at hmk
    cases hnxt : mulMod (mkCtx n q) cur h with
    | none => simp only [hnxt, reduceCtorEq] at hmk
    | some nxt =>
      simp only [hnxt] at hmk
      obtain ⟨hnxt_v, hnxt_d⟩ := mulMod_sound hn hn400 hq hq16 hcur_v hh_v hnxt
      have hnxt_pow : decode (n + 1) q (mkCtx n q).F ∣ (decode n q nxt - Hpoly ^ (start + 1)) := by
        have h1 : decode (n + 1) q (mkCtx n q).F ∣ (decode n q cur * decode n q h - Hpoly ^ (start + 1)) := by
          rw [pow_succ]; exact dvd_sub_mul hcur_d hh_d
        have h2 : decode (n + 1) q (mkCtx n q).F ∣ (decode n q nxt - decode n q cur * decode n q h) := by
          have := dvd_neg.mpr hnxt_d; rwa [neg_sub] at this
        exact dvd_sub_trans h2 h1
      have hrev' : ∀ j (hj : j < (cur :: rev).length),
          Valid n q ((cur :: rev).reverse[j]'(by rw [List.length_reverse]; exact hj)) ∧
          decode (n + 1) q (mkCtx n q).F ∣ (decode n q ((cur :: rev).reverse[j]'(by rw [List.length_reverse]; exact hj)) - Hpoly ^ (j + 1)) := by
        intro j hj
        simp only [List.reverse_cons]
        by_cases hlt : j < rev.length
        · have hidx : (rev.reverse ++ [cur])[j]'(by rw [List.length_append, List.length_reverse, List.length_singleton]; exact hj) =
              rev.reverse[j]'(by rw [List.length_reverse]; exact hlt) :=
            List.getElem_append_left (by rw [List.length_reverse]; exact hlt)
          simp_rw [hidx]; exact hrev j hlt
        · have jeq : j = rev.length := by simp only [List.length_cons] at hj; omega
          have hidx : (rev.reverse ++ [cur])[j]'(by rw [List.length_append, List.length_reverse, List.length_singleton]; exact hj) = cur := by
            rw [List.getElem_append_right (by rw [List.length_reverse, jeq])]
            simp only [List.length_reverse, jeq, Nat.sub_self, List.getElem_cons_zero]
          simp_rw [hidx]
          have hst : j + 1 = start := by omega
          rw [hst]; exact ⟨hcur_v, hcur_d⟩
      have hih := ih nxt (cur :: rev) (start + 1) res hnxt_v hnxt_pow
        (by simp only [List.length_cons]; omega) hrev' hmk
      refine ⟨by rw [hih.1, List.length_cons]; omega, hih.2.1, hih.2.2.1,
              by rw [show start + (k + 1) = start + 1 + k by omega]; exact hih.2.2.2⟩)

def ValidFrobOp (n q : Nat) (Hpoly : (ZMod q)[X]) (op : FrobOp) : Prop :=
  Valid n q op.poly ∧
  decode (n + 1) q (mkCtx n q).F ∣ (decode n q op.poly - Hpoly) ∧
  op.baby.length = 24 ∧
  (∀ j (hj : j < op.baby.length),
    Valid n q (op.baby[j]'hj) ∧
    decode (n + 1) q (mkCtx n q).F ∣ (decode n q (op.baby[j]'hj) - Hpoly ^ j)) ∧
  Valid n q op.hm ∧
  decode (n + 1) q (mkCtx n q).F ∣ (decode n q op.hm - Hpoly ^ 24)

private lemma mkFrobOp_sound {n q : Nat}
    (hn : 2 ≤ n) (hn400 : n ≤ 400) (hq : 2 ≤ q) (hq16 : q < 16384)
    (h : Nat) (Hpoly : (ZMod q)[X]) (op : FrobOp)
    (hh_v : Valid n q h) (hh_d : decode (n + 1) q (mkCtx n q).F ∣ (decode n q h - Hpoly))
    (hmk : mkFrobOp (mkCtx n q) h = some op) :
    ValidFrobOp n q Hpoly op := by
  simp only [mkFrobOp] at hmk
  cases hbg : mkBabyGo (mkCtx n q) h 23 h [] with
  | none => simp only [hbg, reduceCtorEq] at hmk
  | some res =>
    simp only [hbg, Option.some.injEq] at hmk
    subst hmk
    have h1 := valid_one (n := n) (q := q) (by omega) hq
    have hbaby := mkBabyGo_sound_cert.down hn hn400 hq hq16 h Hpoly hh_v hh_d 23 h [] 1 res
      hh_v (by rw [pow_one]; exact hh_d) rfl
      (fun j hj => by simp only [List.length_nil] at hj; omega) hbg
    refine ⟨hh_v, hh_d, by simp only [List.length_cons, hbaby.1, List.length_nil], ?_, hbaby.2.2.1, hbaby.2.2.2⟩
    intro j hj
    cases j with
    | zero =>
      simp only [List.getElem_cons_zero, pow_zero]
      rw [decode_one (by omega)]
      exact ⟨h1, by rw [sub_self]; exact dvd_zero _⟩
    | succ j =>
      simp only [List.getElem_cons_succ]
      exact hbaby.2.1 j (by simp only [List.length_cons] at hj; omega)

private noncomputable def linCombList_sound_cert : PLift (∀ {n q : Nat}, q < 16384 →
    ∀ (Hpoly : (ZMod q)[X]) (hs : List Nat) (off : Nat),
    (∀ j (hj : j < hs.length),
      Valid n q (hs[j]'hj) ∧
      decode (n + 1) q (mkCtx n q).F ∣ (decode n q (hs[j]'hj) - Hpoly ^ (off + j))) →
    ∀ (blk acc M : Nat),
    (∀ j < hs.length, lane blk j < q) →
    Valid n M acc →
    M + hs.length * q * q ≤ B →
    Valid n (M + hs.length * q * q) (linCombList hs blk acc) ∧
    decode (n + 1) q (mkCtx n q).F ∣ (decode n q (linCombList hs blk acc) -
      (decode n q acc + ∑ j ∈ Finset.range hs.length, C ((lane blk j : Nat) : ZMod q) * Hpoly ^ (off + j)))) := chain mkBabyGo_sound_cert (by
  intro n q hq16 Hpoly hs off hhs blk acc M hblk hacc hbound
  induction hs generalizing off blk acc M with
  | nil =>
    simp only [linCombList, List.length_nil, zero_mul, add_zero, Finset.range_zero,
      Finset.sum_empty, sub_self, dvd_zero, hacc, and_self]
  | cons h rest ih =>
    simp only [linCombList]
    by_cases hblk0 : blk = 0
    · subst hblk0
      simp only [beq_self_eq_true, ite_true]
      refine ⟨valid_mono hacc (by omega), ?_⟩
      have hsum0 : ∑ j ∈ Finset.range (h :: rest).length,
          C ((lane 0 j : Nat) : ZMod q) * Hpoly ^ (off + j) = 0 := by
        apply Finset.sum_eq_zero; intro j _; simp only [lane_zero, Nat.cast_zero, map_zero, zero_mul]
      rw [hsum0, add_zero, sub_self]; exact dvd_zero _
    · have hbne : (blk == 0) = false := beq_false_of_ne hblk0
      simp only [hbne, Bool.false_eq_true, ite_false]
      have hc_eq : Nat.land blk mask64 = lane blk 0 := by
        change Nat.land blk (B - 1) = (blk / B ^ 0) % B
        rw [land_eq_and, B_eq_pow, Nat.and_two_pow_sub_one_eq_mod, pow_zero, Nat.div_one, ← B_eq_pow]
      have hblk'_eq : blk >>> 64 = blk / B := by rw [Nat.shiftRight_eq_div_pow, ← B_eq_pow]
      have hlane_blk' : ∀ j, lane (blk >>> 64) j = lane blk (j + 1) := fun j => by
        rw [hblk'_eq, lane, lane, pow_succ', Nat.div_div_eq_div_mul]
      have hh0 := hhs 0 (by simp only [List.length_cons]; omega)
      simp only [List.getElem_cons_zero, add_zero] at hh0
      have hrest : ∀ j (hj : j < rest.length),
          Valid n q (rest[j]'hj) ∧
          decode (n + 1) q (mkCtx n q).F ∣ (decode n q (rest[j]'hj) - Hpoly ^ ((off + 1) + j)) := by
        intro j hj
        have := hhs (j + 1) (by simp only [List.length_cons]; omega)
        simp only [List.getElem_cons_succ] at this
        rwa [show off + (j + 1) = (off + 1) + j by omega] at this
      have hc_lt : lane blk 0 < q := hblk 0 (by simp only [List.length_cons]; omega)
      set c := Nat.land blk mask64
      have hc_lt' : c < q := hc_eq ▸ hc_lt
      have hrest_len : (h :: rest).length = rest.length + 1 := rfl
      have hsum_split :
          ∑ j ∈ Finset.range (h :: rest).length, C ((lane blk j : Nat) : ZMod q) * Hpoly ^ (off + j) =
          C ((c : Nat) : ZMod q) * Hpoly ^ off +
          ∑ j ∈ Finset.range rest.length, C ((lane (blk >>> 64) j : Nat) : ZMod q) * Hpoly ^ ((off + 1) + j) := by
        rw [hrest_len, Finset.sum_range_succ']
        simp only [add_zero, hc_eq]
        rw [add_comm]
        congr 1
        apply Finset.sum_congr rfl; intro j _
        rw [hlane_blk', show off + (j + 1) = (off + 1) + j by omega]
      have hstep_len : (h :: rest).length * q * q = rest.length * q * q + q * q := by
        rw [hrest_len, Nat.add_mul, Nat.add_mul, Nat.one_mul]
      have hch_bound : ∀ i, c * lane h i < q * q := fun i =>
        Nat.mul_lt_mul_of_lt_of_lt hc_lt' (hh0.1.2 i)
      have hch_B : q * q ≤ B := by have := qq_le hq16; dsimp only [B]; omega
      have hch_mul := lane_mul_scalar (c := c) hh0.1 (fun i => lt_of_lt_of_le (hch_bound i) hch_B)
      have hch_valid : Valid n (q * q) (c * h) := ⟨hch_mul.1, fun i => by rw [hch_mul.2]; exact hch_bound i⟩
      have hadd := lane_add_of_valid hacc hch_valid (by rw [hstep_len] at hbound; omega)
      have hih := ih (off + 1) hrest (blk >>> 64) (acc + c * h) (M + q * q)
        (fun j hj => by rw [hlane_blk']; exact hblk (j + 1) (by simp only [List.length_cons]; omega))
        hadd.1 (by rw [hstep_len] at hbound; omega)
      refine ⟨valid_mono hih.1 (by rw [hstep_len]; omega), ?_⟩
      rw [hsum_split]
      have hstep : decode (n + 1) q (mkCtx n q).F ∣
          (decode n q (acc + c * h) - (decode n q acc + C (c : ZMod q) * Hpoly ^ off)) := by
        rw [decode_add (fun i _ => hadd.2 i), decode_mul_scalar (fun i _ => hch_mul.2 i)]
        have : decode n q acc + C (c : ZMod q) * decode n q h -
            (decode n q acc + C (c : ZMod q) * Hpoly ^ off) =
            C (c : ZMod q) * (decode n q h - Hpoly ^ off) := by
          rw [add_sub_add_left_eq_sub, mul_sub]
        rw [this]; exact dvd_mul_of_dvd_right hh0.2 _
      have hstep2 : decode (n + 1) q (mkCtx n q).F ∣
          ((decode n q (acc + c * h) +
            ∑ j ∈ Finset.range rest.length, C ((lane (blk >>> 64) j : Nat) : ZMod q) * Hpoly ^ ((off + 1) + j)) -
           (decode n q acc + (C (c : ZMod q) * Hpoly ^ off +
            ∑ j ∈ Finset.range rest.length, C ((lane (blk >>> 64) j : Nat) : ZMod q) * Hpoly ^ ((off + 1) + j)))) := by
        have : (decode n q (acc + c * h) +
            ∑ j ∈ Finset.range rest.length, C ((lane (blk >>> 64) j : Nat) : ZMod q) * Hpoly ^ ((off + 1) + j)) -
           (decode n q acc + (C (c : ZMod q) * Hpoly ^ off +
            ∑ j ∈ Finset.range rest.length, C ((lane (blk >>> 64) j : Nat) : ZMod q) * Hpoly ^ ((off + 1) + j))) =
            decode n q (acc + c * h) - (decode n q acc + C (c : ZMod q) * Hpoly ^ off) := by
          rw [← add_assoc, add_sub_add_right_eq_sub]
        rw [this]; exact hstep
      exact dvd_sub_trans hih.2 hstep2)

private noncomputable def evalBlocksGo_sound_cert : PLift (∀ {n q : Nat},
    2 ≤ n → n ≤ 400 → 2 ≤ q → q < 16384 →
    ∀ (Hpoly : (ZMod q)[X]) (op : FrobOp), ValidFrobOp n q Hpoly op →
    ∀ (g idx acc r : Nat) (P : (ZMod q)[X]),
    Valid n q g → Valid n q acc → decode (n + 1) q (mkCtx n q).F ∣ (decode n q acc - P) →
    evalBlocksGo (mkCtx n q) op.baby op.hm g idx acc = some r →
    Valid n q r ∧
    decode (n + 1) q (mkCtx n q).F ∣ (decode n q r -
      (P * Hpoly ^ (24 * idx) +
       ∑ k ∈ Finset.range (24 * idx), C ((lane g k : Nat) : ZMod q) * Hpoly ^ k))) := chain linCombList_sound_cert (by
  intro n q hn hn400 hq hq16 Hpoly op hop g idx acc r P hg hacc hP hev
  set ctx := mkCtx n q
  have hqq := qq_le hq16
  induction idx generalizing acc r P with
  | zero =>
    simp only [evalBlocksGo, Option.some.injEq] at hev
    subst hev
    simp only [mul_zero, pow_zero, mul_one, Finset.range_zero, Finset.sum_empty, add_zero, hacc, hP, and_self]
  | succ idx ih =>
    simp only [evalBlocksGo, force_eq] at hev
    set blk := Nat.land (g >>> (1536 * idx)) mask1536
    have hblk_lane : ∀ j < 24, lane blk j = lane g (24 * idx + j) := by
      intro j hj
      have hblk_eq : blk = (g / B ^ (24 * idx)) % B ^ 24 := by
        dsimp only [blk]; unfold mask1536
        rw [land_eq_and, and_B_pow_sub_one, Nat.shiftRight_eq_div_pow]
        have h1 : 2 ^ (1536 * idx) = B ^ (24 * idx) := by rw [B_eq_pow, ← pow_mul]; congr 1; omega
        rw [h1]
      rw [hblk_eq, lane, lane, pow_add, ← Nat.div_div_eq_div_mul]
      have hdiv : ((g / B ^ (24 * idx)) % B ^ 24) / B ^ j =
          ((g / B ^ (24 * idx)) / B ^ j) % B ^ (24 - j) := by
        have hpow : B ^ 24 = B ^ j * B ^ (24 - j) := by rw [← pow_add, Nat.add_sub_of_le (le_of_lt hj)]
        rw [hpow, Nat.mod_mul_right_div_self]
      rw [hdiv]
      exact Nat.mod_mod_of_dvd _ (dvd_pow_self B (by omega))
    have hbaby_len : op.baby.length = 24 := hop.2.2.1
    have h0_valid : Valid n 1 0 := ⟨Nat.pow_pos B_pos, fun i => by rw [lane_zero]; omega⟩
    have h24qq : 24 * q * q = 24 * (q * q) := by ac_rfl
    have hlo := linCombList_sound_cert.down hq16 Hpoly op.baby 0
      (fun j hj => by simp only [zero_add]; exact hop.2.2.2.1 j hj)
      blk 0 1
      (fun j hj => by rw [hblk_lane j (hbaby_len ▸ hj)]; exact hg.2 _)
      h0_valid (by rw [hbaby_len, h24qq]; dsimp only [B]; omega)
    set lo := linCombList op.baby blk 0
    have hlo_poly : decode (n + 1) q ctx.F ∣ (decode n q lo -
        ∑ j ∈ Finset.range 24, C ((lane g (24 * idx + j) : Nat) : ZMod q) * Hpoly ^ j) := by
      have h := hlo.2
      rw [decode_zero, zero_add, hbaby_len] at h
      have hsum : ∑ j ∈ Finset.range 24, C ((lane blk j : Nat) : ZMod q) * Hpoly ^ (0 + j) =
          ∑ j ∈ Finset.range 24, C ((lane g (24 * idx + j) : Nat) : ZMod q) * Hpoly ^ j := by
        apply Finset.sum_congr rfl; intro j hj
        rw [zero_add, hblk_lane j (Finset.mem_range.mp hj)]
      rwa [hsum] at h
    set P' := P * Hpoly ^ 24 +
        ∑ j ∈ Finset.range 24, C ((lane g (24 * idx + j) : Nat) : ZMod q) * Hpoly ^ j
    have hcombine :
        P' * Hpoly ^ (24 * idx) +
          ∑ k ∈ Finset.range (24 * idx), C ((lane g k : Nat) : ZMod q) * Hpoly ^ k =
        P * Hpoly ^ (24 * (idx + 1)) +
          ∑ k ∈ Finset.range (24 * (idx + 1)), C ((lane g k : Nat) : ZMod q) * Hpoly ^ k := by
      dsimp only [P']
      rw [add_mul, mul_assoc, ← pow_add, show 24 + 24 * idx = 24 * (idx + 1) by omega]
      rw [show 24 * (idx + 1) = 24 * idx + 24 by omega, Finset.sum_range_add, Finset.sum_mul]
      have hsum_eq :
          ∑ j ∈ Finset.range 24, C ((lane g (24 * idx + j) : Nat) : ZMod q) * Hpoly ^ j * Hpoly ^ (24 * idx) =
          ∑ j ∈ Finset.range 24, C ((lane g (24 * idx + j) : Nat) : ZMod q) * Hpoly ^ (24 * idx + j) := by
        apply Finset.sum_congr rfl; intro j _
        rw [mul_assoc, ← pow_add, add_comm j]
      rw [hsum_eq]; ac_rfl
    by_cases hacc0 : acc = 0
    · simp only [hacc0, beq_self_eq_true, ite_true] at hev
      have hP0 : decode (n + 1) q ctx.F ∣ P := by
        rw [hacc0, decode_zero, zero_sub, dvd_neg] at hP; exact hP
      by_cases hlo0 : lo = 0
      · simp only [hlo0, beq_self_eq_true, ite_true] at hev
        have hP'_dvd : decode (n + 1) q ctx.F ∣ (decode n q 0 - P') := by
          rw [decode_zero]
          have h1 : decode (n + 1) q ctx.F ∣ (0 - ∑ j ∈ Finset.range 24, C ((lane g (24 * idx + j) : Nat) : ZMod q) * Hpoly ^ j) := by
            rw [hlo0, decode_zero] at hlo_poly; exact hlo_poly
          have h2 : decode (n + 1) q ctx.F ∣ (0 - P * Hpoly ^ 24) := by
            rw [zero_sub, dvd_neg]; exact dvd_mul_of_dvd_left hP0 _
          have : 0 - P' = (0 - P * Hpoly ^ 24) +
              (0 - ∑ j ∈ Finset.range 24, C ((lane g (24 * idx + j) : Nat) : ZMod q) * Hpoly ^ j) := by
            dsimp only [P']; rw [zero_sub, zero_sub, zero_sub, neg_add]
          rw [this]; exact dvd_add h2 h1
        have h0q : Valid n q 0 := ⟨Nat.pow_pos B_pos, fun i => by rw [lane_zero]; omega⟩
        have hres := ih 0 r P' h0q hP'_dvd hev
        rwa [hcombine] at hres
      · have hblone : (lo == 0) = false := beq_false_of_ne hlo0
        simp only [hblone, Bool.false_eq_true, ite_false] at hev
        have hlo_H : 1 + 24 * q * q ≤ H := by rw [h24qq]; dsimp only [H]; omega
        have hlo_1300 : 1 + op.baby.length * q * q ≤ 1300 * q * q + 1 := by
          rw [hbaby_len, h24qq, show 1300 * q * q = 1300 * (q * q) by ac_rfl]; omega
        have hswar := swarModExact_sound hq (by dsimp only [H]; omega)
          (valid_mono hlo.1 (by rw [hbaby_len]; exact hlo_H))
          (fun i => lane_mul_mu_lt_B hq (hlo.1.2 i) hlo_1300 hq16)
        set acc' := swarModExact ctx.q ctx.mu ctx.mask25N ctx.onesN ctx.hqOnesN lo
        have hacc'_mod : ∀ i, lane acc' i = lane lo i % q := hswar.2
        have hacc'_d : decode (n + 1) q ctx.F ∣ (decode n q acc' - P') := by
          rw [decode_mod_eq (fun i _ => hacc'_mod i)]
          have : decode n q lo - P' =
              (decode n q lo - ∑ j ∈ Finset.range 24, C ((lane g (24 * idx + j) : Nat) : ZMod q) * Hpoly ^ j) -
              P * Hpoly ^ 24 := by dsimp only [P']; rw [add_comm (P * Hpoly ^ 24), sub_add_eq_sub_sub]
          rw [this]
          exact dvd_sub hlo_poly (dvd_mul_of_dvd_left hP0 _)
        have hres := ih acc' r P' hswar.1 hacc'_d hev
        rwa [hcombine] at hres
    · have hbaccne : (acc == 0) = false := beq_false_of_ne hacc0
      simp only [hbaccne, Bool.false_eq_true, ite_false] at hev
      cases hpm : mulMod ctx acc op.hm with
      | none => simp only [hpm, reduceCtorEq] at hev
      | some prod =>
        simp only [hpm] at hev
        obtain ⟨hprod_v, hprod_d⟩ := mulMod_sound hn hn400 hq hq16 hacc hop.2.2.2.2.1 hpm
        have hlo_v' : Valid n (1 + 24 * q * q) lo := by have h := hlo.1; rwa [hbaby_len] at h
        have hadd_H : (1 + 24 * q * q) + q ≤ H := by rw [h24qq]; dsimp only [H]; omega
        have hadd_1300 : (1 + 24 * q * q) + q ≤ 1300 * q * q + 1 := by
          have : q ≤ q * q := Nat.le_mul_self q
          rw [h24qq, show 1300 * q * q = 1300 * (q * q) by ac_rfl]; omega
        have hsum := lane_add_of_valid hlo_v' hprod_v (le_trans hadd_H (by decide))
        have hswar := swarModExact_sound hq (by dsimp only [H]; omega)
          (valid_mono hsum.1 hadd_H)
          (fun i => lane_mul_mu_lt_B hq (hsum.1.2 i) hadd_1300 hq16)
        set acc' := swarModExact ctx.q ctx.mu ctx.mask25N ctx.onesN ctx.hqOnesN (lo + prod)
        have hacc'_mod : ∀ i, lane acc' i = lane (lo + prod) i % q := hswar.2
        have hacc'_d : decode (n + 1) q ctx.F ∣ (decode n q acc' - P') := by
          rw [decode_mod_eq (fun i _ => hacc'_mod i), decode_add (fun i _ => hsum.2 i)]
          have hprod_P : decode (n + 1) q ctx.F ∣ (decode n q prod - P * Hpoly ^ 24) := by
            have h1 : decode (n + 1) q ctx.F ∣ (decode n q prod - decode n q acc * decode n q op.hm) := by
              have := dvd_neg.mpr hprod_d; rwa [neg_sub] at this
            exact dvd_sub_trans h1 (dvd_sub_mul hP hop.2.2.2.2.2)
          have : decode n q lo + decode n q prod - P' =
              (decode n q prod - P * Hpoly ^ 24) +
              (decode n q lo - ∑ j ∈ Finset.range 24, C ((lane g (24 * idx + j) : Nat) : ZMod q) * Hpoly ^ j) := by
            dsimp only [P']; rw [add_comm (decode n q lo), add_sub_add_comm]
          rw [this]; exact dvd_add hprod_P hlo_poly
        have hres := ih acc' r P' hswar.1 hacc'_d hev
        rwa [hcombine] at hres)

private lemma decode_pow_char_pow {n q : Nat} [Fact q.Prime] (g s : Nat) :
    (decode n q g) ^ (q ^ s) =
      ∑ k ∈ Finset.range n, C ((lane g k : Nat) : ZMod q) * (X ^ (q ^ s)) ^ k := by
  have hiter : (decode n q g) ^ (q ^ s) = iterateFrobenius (ZMod q)[X] q s (decode n q g) :=
    (iterateFrobenius_def q s (decode n q g)).symm
  rw [hiter, decode, map_sum]
  apply Finset.sum_congr rfl; intro k _
  rw [map_mul, iterateFrobenius_def, iterateFrobenius_def, ← map_pow, ZMod.pow_card_pow,
      ← pow_mul, mul_comm k, pow_mul]

private lemma evalFrob_sound {n q : Nat} [Fact q.Prime]
    (hn : 2 ≤ n) (hn400 : n ≤ 400) (hq : 2 ≤ q) (hq16 : q < 16384)
    (s : Nat) (op : FrobOp) (hop : ValidFrobOp n q (X ^ (q ^ s)) op)
    (g r : Nat) (hg : Valid n q g)
    (hev : evalFrob (mkCtx n q) op g = some r) :
    Valid n q r ∧
    decode (n + 1) q (mkCtx n q).F ∣ (decode n q r - (decode n q g) ^ (q ^ s)) := by
  have h0_valid : Valid n q 0 := ⟨Nat.pow_pos B_pos, fun i => by rw [lane_zero]; omega⟩
  have hres := evalBlocksGo_sound_cert.down hn hn400 hq hq16 (X ^ (q ^ s)) op hop g (mkCtx n q).nBlocks 0 r 0 hg h0_valid
    (by rw [decode_zero, sub_self]; exact dvd_zero _) hev
  simp only [zero_mul, zero_add] at hres
  refine ⟨hres.1, ?_⟩
  have hge : n ≤ 24 * (mkCtx n q).nBlocks := by
    change n ≤ 24 * ((n + 23) / 24); omega
  have hsum : ∑ k ∈ Finset.range (24 * (mkCtx n q).nBlocks), C ((lane g k : Nat) : ZMod q) * (X ^ (q ^ s)) ^ k =
      ∑ k ∈ Finset.range n, C ((lane g k : Nat) : ZMod q) * (X ^ (q ^ s)) ^ k := by
    symm
    apply Finset.sum_subset (Finset.range_mono hge)
    intro k _ hk
    rw [Finset.mem_range, not_lt] at hk
    rw [lane_eq_zero_of_lt hg.1 hk, Nat.cast_zero, map_zero, zero_mul]
  rw [decode_pow_char_pow, ← hsum]
  exact hres.2

def ValidFrobTab (n q : Nat) : Nat → List FrobOp → Prop
  | _, [] => True
  | s, op :: rest => ValidFrobOp n q (X ^ (q ^ s)) op ∧ ValidFrobTab n q (2 * s) rest

private noncomputable def frobTableGo_sound_cert : PLift (∀ {n q : Nat} [Fact q.Prime],
    2 ≤ n → n ≤ 400 → 2 ≤ q → q < 16384 →
    ∀ (k s cur : Nat) (ftab : List FrobOp),
    Valid n q cur →
    decode (n + 1) q (mkCtx n q).F ∣ (decode n q cur - X ^ (q ^ s)) →
    frobTableGo (mkCtx n q) k cur = some ftab →
    ftab.length = k ∧ ValidFrobTab n q s ftab) := chain evalBlocksGo_sound_cert (by
  intro n q _ hn hn400 hq hq16 k s cur ftab hcur_v hcur_d hft
  induction k generalizing s cur ftab with
  | zero =>
    simp only [frobTableGo, Option.some.injEq] at hft
    subst hft; exact ⟨rfl, trivial⟩
  | succ k ih =>
    simp only [frobTableGo] at hft
    cases hop_m : mkFrobOp (mkCtx n q) cur with
    | none => simp only [hop_m, reduceCtorEq] at hft
    | some op =>
      simp only [hop_m] at hft
      have hop := mkFrobOp_sound hn hn400 hq hq16 cur (X ^ (q ^ s)) op hcur_v hcur_d hop_m
      by_cases hk0 : k = 0
      · subst hk0
        simp only [beq_self_eq_true, ite_true, Option.some.injEq] at hft
        subst hft
        exact ⟨rfl, hop, trivial⟩
      · have hkne : (k == 0) = false := beq_false_of_ne hk0
        simp only [hkne, Bool.false_eq_true, ite_false] at hft
        cases hev : evalFrob (mkCtx n q) op cur with
        | none => simp only [hev, reduceCtorEq] at hft
        | some nxt =>
          simp only [hev] at hft
          cases hrest_m : frobTableGo (mkCtx n q) k nxt with
          | none => simp only [hrest_m, reduceCtorEq] at hft
          | some rest =>
            simp only [hrest_m, Option.some.injEq] at hft
            subst hft
            obtain ⟨hnxt_v, hnxt_d⟩ := evalFrob_sound hn hn400 hq hq16 s op hop cur nxt hcur_v hev
            have hnxt_pow : decode (n + 1) q (mkCtx n q).F ∣ (decode n q nxt - X ^ (q ^ (2 * s))) := by
              have h1 : decode (n + 1) q (mkCtx n q).F ∣ ((decode n q cur) ^ (q ^ s) - (X ^ (q ^ s)) ^ (q ^ s)) :=
                dvd_sub_pow hcur_d (q ^ s)
              have h2 : (X ^ (q ^ s) : (ZMod q)[X]) ^ (q ^ s) = X ^ (q ^ (2 * s)) := by
                rw [← pow_mul, ← pow_add, two_mul]
              rw [h2] at h1
              exact dvd_sub_trans hnxt_d h1
            obtain ⟨hlen, htab⟩ := ih (2 * s) nxt rest hnxt_v hnxt_pow hrest_m
            exact ⟨by simp only [List.length_cons]; omega, hop, htab⟩)

private lemma frobTableGo_sound {n q : Nat} [Fact q.Prime]
    (hn : 2 ≤ n) (hn400 : n ≤ 400) (hq : 2 ≤ q) (hq16 : q < 16384)
    (k s cur : Nat) (ftab : List FrobOp)
    (hcur_v : Valid n q cur)
    (hcur_d : decode (n + 1) q (mkCtx n q).F ∣ (decode n q cur - X ^ (q ^ s)))
    (hft : frobTableGo (mkCtx n q) k cur = some ftab) :
    ftab.length = k ∧ ValidFrobTab n q s ftab :=
  frobTableGo_sound_cert.down hn hn400 hq hq16 k s cur ftab hcur_v hcur_d hft

private noncomputable def applyFrob_sound_cert : PLift (∀ {n q : Nat} [Fact q.Prime],
    2 ≤ n → n ≤ 400 → 2 ≤ q → q < 16384 →
    ∀ (ftab : List FrobOp) (s e acc r : Nat),
    ValidFrobTab n q s ftab → e < 2 ^ ftab.length → Valid n q acc →
    applyFrob (mkCtx n q) ftab e acc = some r →
    Valid n q r ∧
    decode (n + 1) q (mkCtx n q).F ∣ (decode n q r - (decode n q acc) ^ (q ^ (s * e)))) := chain frobTableGo_sound_cert (by
  intro n q _ hn hn400 hq hq16 ftab s e acc r htab he hacc happ
  induction ftab generalizing s e acc r with
  | nil =>
    have he0 : e = 0 := by simp only [List.length_nil, pow_zero] at he; omega
    subst he0
    simp only [applyFrob, Option.some.injEq] at happ
    subst happ
    simp only [mul_zero, pow_zero, pow_one, sub_self, dvd_zero, hacc, and_self]
  | cons op rest ih =>
    simp only [applyFrob] at happ
    by_cases he0 : e = 0
    · subst he0
      simp only [beq_self_eq_true, ite_true, Option.some.injEq] at happ
      subst happ
      simp only [mul_zero, pow_zero, pow_one, sub_self, dvd_zero, hacc, and_self]
    · have hne : (e == 0) = false := beq_false_of_ne he0
      simp only [hne, Bool.false_eq_true, ite_false] at happ
      obtain ⟨hop, hrest⟩ := htab
      cases hna : (if e % 2 == 1 then (if acc == B then some op.poly else evalFrob (mkCtx n q) op acc) else some acc) with
      | none => simp only [hna, reduceCtorEq] at happ
      | some acc' =>
        simp only [hna] at happ
        have hacc' : Valid n q acc' ∧
            decode (n + 1) q (mkCtx n q).F ∣ (decode n q acc' - (decode n q acc) ^ (q ^ (s * (e % 2)))) := by
          by_cases hodd : e % 2 = 1
          · simp only [hodd, beq_self_eq_true, ite_true] at hna
            rw [hodd, mul_one]
            by_cases hB : acc = B
            · subst hB
              simp only [beq_self_eq_true, ite_true, Option.some.injEq] at hna
              subst hna
              rw [decode_B hn]
              exact ⟨hop.1, hop.2.1⟩
            · have hBne : (acc == B) = false := beq_false_of_ne hB
              simp only [hBne, Bool.false_eq_true, ite_false] at hna
              exact evalFrob_sound hn hn400 hq hq16 s op hop acc acc' hacc hna
          · have heven : e % 2 = 0 := by omega
            simp only [heven, show ((0 : Nat) == 1) = false by decide, Bool.false_eq_true,
              ite_false, Option.some.injEq] at hna
            subst hna
            simp only [heven, mul_zero, pow_zero, pow_one, sub_self, dvd_zero, hacc, and_self]
        have he'_lt : e / 2 < 2 ^ rest.length := by simp only [List.length_cons, pow_succ'] at he; omega
        obtain ⟨hres_v, hres_d⟩ := ih (2 * s) (e / 2) acc' r hrest he'_lt hacc'.1 happ
        refine ⟨hres_v, ?_⟩
        have hstep : decode (n + 1) q (mkCtx n q).F ∣
            ((decode n q acc') ^ (q ^ (2 * s * (e / 2))) - (decode n q acc) ^ (q ^ (s * e))) := by
          have h1 := dvd_sub_pow hacc'.2 (q ^ (2 * s * (e / 2)))
          have hexp : ((decode n q acc) ^ (q ^ (s * (e % 2)))) ^ (q ^ (2 * s * (e / 2))) =
              (decode n q acc) ^ (q ^ (s * e)) := by
            rw [← pow_mul, ← pow_add]
            congr 2
            have : e = e % 2 + 2 * (e / 2) := by omega
            conv_rhs => rw [this]
            rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm s 2]
          rwa [hexp] at h1
        exact dvd_sub_trans hres_d hstep)

private lemma pd_q1B {n q : Nat} [Fact q.Prime] (hn : 2 ≤ n) (hq : 2 ≤ q) (hq16 : q < 16384) :
    Valid n q ((q - 1) * B) ∧ decode n q ((q - 1) * B) = -X := by
  have hB_valid := valid_B hn hq
  have hq1B_mul := lane_mul_scalar (c := q - 1) hB_valid (fun i => by
    rw [lane_B]; split_ifs <;> (dsimp only [B]; omega))
  have hq1B_v : Valid n q ((q - 1) * B) :=
    ⟨hq1B_mul.1, fun i => by rw [hq1B_mul.2, lane_B]; split_ifs <;> omega⟩
  have hq1B_dec : decode n q ((q - 1) * B) = -X := by
    rw [decode_mul_scalar (fun i _ => hq1B_mul.2 i), decode_B hn]
    have hcast : ((q - 1 : Nat) : ZMod q) = -1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ q), ZMod.natCast_self, zero_sub, Nat.cast_one]
    rw [hcast, map_neg, map_one, neg_one_mul]
  exact ⟨hq1B_v, hq1B_dec⟩

private lemma pd_diff {n q e hr : Nat} [Fact q.Prime]
    (hn : 2 ≤ n) (hq : 2 ≤ q) (hq16 : q < 16384)
    (hr_v : Valid n q hr)
    (hr_d : decode (n + 1) q (mkCtx n q).F ∣ (decode n q hr - X ^ (q ^ e))) :
    let ctx := mkCtx n q
    let diff := swarModExact ctx.q ctx.mu ctx.mask25N ctx.onesN ctx.hqOnesN (hr + (q - 1) * B)
    Valid n q diff ∧ decode (n + 1) q ctx.F ∣ (decode n q diff - (X ^ (q ^ e) - X)) := by
  intro ctx diff
  obtain ⟨hq1B_v, hq1B_dec⟩ := pd_q1B hn hq hq16
  have hadd := lane_add_of_valid hr_v hq1B_v (by dsimp only [B]; omega)
  have h2q_1300 : q + q ≤ 1300 * q * q + 1 := by
    have : q ≤ q * q := Nat.le_mul_self q
    have : 1300 * q * q = 1300 * (q * q) := by ac_rfl
    omega
  have hswar := swarModExact_sound hq (by dsimp only [H]; omega)
    (valid_mono hadd.1 (by dsimp only [H]; omega))
    (fun i => lane_mul_mu_lt_B hq (hadd.1.2 i) h2q_1300 hq16)
  have hdiff_mod : ∀ i, lane diff i = lane (hr + (q - 1) * B) i % q := hswar.2
  refine ⟨hswar.1, ?_⟩
  rw [decode_mod_eq (fun i _ => hdiff_mod i), decode_add (fun i _ => hadd.2 i), hq1B_dec]
  have : decode n q hr + -X - (X ^ (q ^ e) - X) = decode n q hr - X ^ (q ^ e) := by
    rw [← sub_eq_add_neg, sub_sub_sub_cancel_right]
  rw [this]; exact hr_d

private lemma pd_dvd_diff {n q e diff : Nat} [Fact q.Prime]
    (g : (ZMod q)[X]) (hgf : g ∣ decode (n + 1) q (mkCtx n q).F)
    (hdiff_d : decode (n + 1) q (mkCtx n q).F ∣ (decode n q diff - (X ^ (q ^ e) - X)))
    (hgx : g ∣ X ^ (q ^ e) - X) : g ∣ decode n q diff := by
  have h1 : g ∣ decode n q diff - (X ^ (q ^ e) - X) := dvd_trans hgf hdiff_d
  rw [← sub_add_cancel (decode n q diff) (X ^ (q ^ e) - X)]
  exact dvd_add h1 hgx

private lemma pd_mul_step {n q : Nat} [Fact q.Prime]
    (hn : 2 ≤ n) (hn400 : n ≤ 400) (hq : 2 ≤ q) (hq16 : q < 16384)
    (g : (ZMod q)[X]) (hgf : g ∣ decode (n + 1) q (mkCtx n q).F)
    (acc diff acc' : Nat) (hacc : Valid n q acc) (hdiff_v : Valid n q diff)
    (hmul : mulMod (mkCtx n q) acc diff = some acc') :
    Valid n q acc' ∧
    ((g ∣ decode n q acc ∨ g ∣ decode n q diff) → g ∣ decode n q acc') := by
  obtain ⟨hm_v, hm_d⟩ := mulMod_sound hn hn400 hq hq16 hacc hdiff_v hmul
  refine ⟨hm_v, fun hor => ?_⟩
  have hgm : g ∣ decode n q acc * decode n q diff - decode n q acc' := dvd_trans hgf hm_d
  have hprod : g ∣ decode n q acc * decode n q diff := by
    rcases hor with hgacc | hgd
    · exact dvd_mul_of_dvd_left hgacc _
    · exact dvd_mul_of_dvd_right hgd _
  rw [← sub_sub_cancel (decode n q acc * decode n q diff) (decode n q acc')]
  exact dvd_sub hprod hgm

private lemma pd_acc_step {n q : Nat} [Fact q.Prime]
    (hn : 2 ≤ n) (hn400 : n ≤ 400) (hq : 2 ≤ q) (hq16 : q < 16384)
    (g : (ZMod q)[X]) (hgf : g ∣ decode (n + 1) q (mkCtx n q).F)
    (acc diff acc' : Nat) (hacc : Valid n q acc) (hdiff_v : Valid n q diff)
    (hna : (if acc == 1 then some diff else mulMod (mkCtx n q) acc diff) = some acc') :
    Valid n q acc' ∧
    ((g ∣ decode n q acc ∨ g ∣ decode n q diff) → g ∣ decode n q acc') := by
  by_cases h1 : acc = 1
  · simp only [h1, beq_self_eq_true, ite_true, Option.some.injEq] at hna
    subst hna
    refine ⟨hdiff_v, fun hor => ?_⟩
    rcases hor with hgacc | hgd
    · rw [h1, decode_one (by omega)] at hgacc
      exact dvd_trans hgacc (one_dvd _)
    · exact hgd
  · have hne : (acc == 1) = false := beq_false_of_ne h1
    simp only [hne, Bool.false_eq_true, ite_false] at hna
    exact pd_mul_step hn hn400 hq hq16 g hgf acc diff acc' hacc hdiff_v hna

private lemma prodDiffs_step {n q : Nat} [Fact q.Prime]
    (hn : 2 ≤ n) (hn400 : n ≤ 400) (hq : 2 ≤ q) (hq16 : q < 16384)
    (g : (ZMod q)[X]) (hgf : g ∣ decode (n + 1) q (mkCtx n q).F)
    (e hr acc acc' : Nat)
    (hr_v : Valid n q hr) (hr_d : decode (n + 1) q (mkCtx n q).F ∣ (decode n q hr - X ^ (q ^ e)))
    (hacc : Valid n q acc)
    (hna : let ctx := mkCtx n q
      let diff := swarModExact ctx.q ctx.mu ctx.mask25N ctx.onesN ctx.hqOnesN (hr + (ctx.q - 1) * B)
      (if acc == 1 then some diff else mulMod ctx acc diff) = some acc') :
    Valid n q acc' ∧
    ((g ∣ decode n q acc ∨ g ∣ X ^ (q ^ e) - X) → g ∣ decode n q acc') := by
  obtain ⟨hdiff_v, hdiff_d⟩ := pd_diff (e := e) hn hq hq16 hr_v hr_d
  obtain ⟨hv, hd⟩ := pd_acc_step hn hn400 hq hq16 g hgf acc _ acc' hacc hdiff_v hna
  exact ⟨hv, fun hor => hd (hor.imp_right (pd_dvd_diff g hgf hdiff_d))⟩

private noncomputable def prodDiffs_sound_cert : PLift (∀ {n q : Nat} [Fact q.Prime],
    2 ≤ n → n ≤ 400 → 2 ≤ q → q < 16384 →
    ∀ (ftab : List FrobOp), ValidFrobTab n q 1 ftab → n < 2 ^ ftab.length →
    ∀ (g : (ZMod q)[X]), g ∣ decode (n + 1) q (mkCtx n q).F →
    ∀ (pfs : List Nat) (acc res : Nat), Valid n q acc →
    prodDiffs (mkCtx n q) ftab pfs acc = some res →
    Valid n q res ∧
    ((g ∣ decode n q acc ∨ ∃ r ∈ pfs, g ∣ X ^ (q ^ (n / r)) - X) →
      g ∣ decode n q res)) := chain applyFrob_sound_cert (by
  intro n q _ hn hn400 hq hq16 ftab htab hflen g hgf pfs acc res hacc hpd
  have hB_valid := valid_B hn hq
  induction pfs generalizing acc res with
  | nil =>
    simp only [prodDiffs, Option.some.injEq] at hpd
    subst hpd
    simp only [List.not_mem_nil, false_and, exists_false, or_false]
    exact ⟨hacc, id⟩
  | cons r rest ih =>
    simp only [prodDiffs] at hpd
    cases hhr : applyFrob (mkCtx n q) ftab ((mkCtx n q).n / r) B with
    | none => simp only [hhr, reduceCtorEq] at hpd
    | some hr =>
      simp only [hhr, force_eq] at hpd
      have hnr_lt : n / r < 2 ^ ftab.length := lt_of_le_of_lt (Nat.div_le_self n r) hflen
      obtain ⟨hr_v, hr_d⟩ := applyFrob_sound_cert.down hn hn400 hq hq16 ftab 1 (n / r) B hr htab hnr_lt hB_valid hhr
      rw [one_mul, decode_B hn] at hr_d
      cases hna : (if acc == 1 then some (swarModExact (mkCtx n q).q (mkCtx n q).mu (mkCtx n q).mask25N (mkCtx n q).onesN (mkCtx n q).hqOnesN (hr + ((mkCtx n q).q - 1) * B)) else mulMod (mkCtx n q) acc (swarModExact (mkCtx n q).q (mkCtx n q).mu (mkCtx n q).mask25N (mkCtx n q).onesN (mkCtx n q).hqOnesN (hr + ((mkCtx n q).q - 1) * B))) with
      | none => simp only [hna, reduceCtorEq] at hpd
      | some acc' =>
        simp only [hna] at hpd
        obtain ⟨hacc'_v, hacc'_dvd⟩ := prodDiffs_step hn hn400 hq hq16 g hgf (n / r) hr acc acc' hr_v hr_d hacc hna
        obtain ⟨hres_v, hres_d⟩ := ih acc' res hacc'_v hpd
        refine ⟨hres_v, fun h => hres_d ?_⟩
        rcases h with hgacc | ⟨r', hr', hgr'⟩
        · exact Or.inl (hacc'_dvd (Or.inl hgacc))
        · simp only [List.mem_cons] at hr'
          rcases hr' with rfl | hmem
          · exact Or.inl (hacc'_dvd (Or.inr hgr'))
          · exact Or.inr ⟨r', hmem, hgr'⟩)

-- ============================================================
-- log2Ceil bound and main irreducibility theorem
-- ============================================================

private lemma log2CeilGo_spec (fuel n k pw : Nat) (hpw : pw = 2 ^ k) (hbound : n ≤ 2 ^ (k + fuel)) :
    n ≤ 2 ^ (log2CeilGo fuel n k pw) := by
  induction fuel generalizing k pw with
  | zero => simp only [log2CeilGo, add_zero] at hbound ⊢; omega
  | succ fuel ih =>
    simp only [log2CeilGo]
    split_ifs with h
    · omega
    · exact ih (k + 1) (pw * 2) (by rw [hpw, pow_succ]) (by rwa [show k + 1 + fuel = k + (fuel + 1) by omega])

private lemma log2Ceil_spec {n : Nat} (hn : n ≤ 400) : n < 2 ^ log2Ceil (n + 1) :=
  log2CeilGo_spec 12 (n + 1) 0 1 rfl (by omega)

private lemma bezout_contra {n q bw uPack bigG : Nat} [Fact q.Prime]
    (hn2 : 2 ≤ n) (hn400 : n ≤ 400) (hq2 : 2 ≤ q) (hq16 : q < 16384)
    (g : (ZMod q)[X]) (hg : Irreducible g) (hd : g ∣ decode (n + 1) q (mkCtx n q).F)
    (hbigG_v : Valid n q bigG) (hgbigG : g ∣ decode n q bigG)
    (hbez : let ctx := mkCtx n q
      let u := swarModExact ctx.q ctx.mu ctx.mask25N ctx.onesN ctx.hqOnesN
        (Nat.land (unpackPoly bw 10 n uPack) (16383 * ctx.onesN))
      mulMod ctx bigG u = some 1) : False := by
  set ctx := mkCtx n q
  set u := swarModExact ctx.q ctx.mu ctx.mask25N ctx.onesN ctx.hqOnesN
    (Nat.land (unpackPoly bw 10 n uPack) (16383 * ctx.onesN))
  have hu0 : Valid n 16384 (Nat.land (unpackPoly bw 10 n uPack) (16383 * ctx.onesN)) := land_mask14_valid
  have hu_v : Valid n q u :=
    (swarModExact_sound hq2 (by dsimp only [H]; omega)
      (valid_mono hu0 (by dsimp only [H]; omega))
      (fun i => by
        have h1 := hu0.2 i
        have h2 : H / q ≤ H := Nat.div_le_self H q
        have h3 : 16384 * H < B := by decide
        calc lane _ i * (H / q) ≤ 16384 * H := Nat.mul_le_mul (le_of_lt h1) h2
          _ < B := h3)).1
  have hbez_d := (mulMod_sound hn2 hn400 hq2 hq16 hbigG_v hu_v hbez).2
  rw [decode_one (by omega)] at hbez_d
  have hg1 : g ∣ 1 := by
    have hgm : g ∣ decode n q bigG * decode n q u - 1 := dvd_trans hd hbez_d
    have hprod : g ∣ decode n q bigG * decode n q u := dvd_mul_of_dvd_left hgbigG _
    rw [← sub_sub_cancel (decode n q bigG * decode n q u) 1]
    exact dvd_sub hprod hgm
  exact hg.not_isUnit (isUnit_of_dvd_one hg1)

private noncomputable def irred_of_check_cert : PLift (∀ {n q bw uPack : Nat} {pfs : List Nat},
    checkMeta n q pfs = true → checkIrred n q bw uPack pfs = true →
    q.Prime ∧ q ≤ (n + 4) * (n + 5) + 1 ∧ Irreducible ((OMA.S_oeis_a224480.P n).map (Int.castRingHom (ZMod q)))) := chain prodDiffs_sound_cert (by
  intro n q bw uPack pfs hmeta hirred
  simp only [checkMeta, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq] at hmeta
  obtain ⟨⟨⟨⟨⟨⟨hn100, hn400⟩, hq_prime_b⟩, hq16⟩, hq_bound⟩, hpfs_all⟩, hstrip⟩ := hmeta
  have hq_prime : q.Prime := isPrimeBool_sound hq_prime_b
  have : Fact q.Prime := ⟨hq_prime⟩
  have hq2 : 2 ≤ q := hq_prime.two_le
  have hn2 : 2 ≤ n := by omega
  refine ⟨hq_prime, hq_bound, ?_⟩
  set ctx := mkCtx n q
  obtain ⟨_, _, hF_eq⟩ := mkCtx_FG_valid (by omega) hn400 hq2 hq16
  rw [← hF_eq]
  dsimp only [checkIrred] at hirred
  change
    (match powMod ctx B q with
     | none => false
     | some xq =>
       match frobTableGo ctx (log2Ceil (n + 1)) xq with
       | none => false
       | some ftab =>
         match applyFrob ctx ftab n B with
         | none => false
         | some xqn =>
           if xqn != B then false
           else
             match prodDiffs ctx ftab pfs 1 with
             | none => false
             | some bigG =>
               force (swarModExact ctx.q ctx.mu ctx.mask25N ctx.onesN ctx.hqOnesN
                 (Nat.land (unpackPoly bw 10 n uPack) (16383 * ctx.onesN))) fun u =>
               match mulMod ctx bigG u with
               | some 1 => true
               | _ => false) = true at hirred
  cases hxq_m : powMod ctx B q with
  | none => simp only [hxq_m, Bool.false_eq_true] at hirred
  | some xq =>
    simp only [hxq_m] at hirred
    cases hft_m : frobTableGo ctx (log2Ceil (n + 1)) xq with
    | none => simp only [hft_m, Bool.false_eq_true] at hirred
    | some ftab =>
      simp only [hft_m] at hirred
      cases hxqn_m : applyFrob ctx ftab n B with
      | none => simp only [hxqn_m, Bool.false_eq_true] at hirred
      | some xqn =>
        simp only [hxqn_m] at hirred
        have hxqn : xqn = B := by
          by_contra hne
          have hbn : (xqn != B) = true := bne_iff_ne.mpr hne
          simp only [hbn, ite_true, Bool.false_eq_true] at hirred
        have hbn_false : (xqn != B) = false := by rw [hxqn, bne_self_eq_false]
        simp only [hbn_false, Bool.false_eq_true, ite_false] at hirred
        cases hpd_m : prodDiffs ctx ftab pfs 1 with
        | none => simp only [hpd_m, Bool.false_eq_true] at hirred
        | some bigG =>
          simp only [hpd_m, force_eq] at hirred
          set u := swarModExact ctx.q ctx.mu ctx.mask25N ctx.onesN ctx.hqOnesN
            (Nat.land (unpackPoly bw 10 n uPack) (16383 * ctx.onesN))
          have hbez : mulMod ctx bigG u = some 1 := by
            cases hm : mulMod ctx bigG u with
            | none => simp only [hm, Bool.false_eq_true] at hirred
            | some v =>
              rw [hm] at hirred
              cases v with
              | zero => simp only [Bool.false_eq_true] at hirred
              | succ v' =>
                cases v' with
                | zero => rfl
                | succ _ => simp only [Bool.false_eq_true] at hirred
          have hB_valid := valid_B hn2 hq2
          have h1_valid := valid_one (n := n) (q := q) (by omega) hq2
          obtain ⟨hxq_v, hxq_d⟩ := powModGo_sound hn2 hn400 hq2 hq16 18 B q 1 xq (by omega) hB_valid h1_valid hxq_m
          rw [decode_one (by omega), one_mul, decode_B hn2] at hxq_d
          have hxq_d' : decode (n + 1) q ctx.F ∣ (decode n q xq - X ^ q) := by
            have := dvd_neg.mpr hxq_d; rwa [neg_sub] at this
          obtain ⟨hflen, hftab⟩ := frobTableGo_sound hn2 hn400 hq2 hq16 (log2Ceil (n + 1)) 1 xq ftab hxq_v (by rw [pow_one]; exact hxq_d') hft_m
          have hn_lt : n < 2 ^ ftab.length := by rw [hflen]; exact log2Ceil_spec hn400
          have hxn_dvd : decode (n + 1) q ctx.F ∣ (X ^ (q ^ n) - X) := by
            have h := (applyFrob_sound_cert.down hn2 hn400 hq2 hq16 ftab 1 n B xqn hftab hn_lt hB_valid hxqn_m).2
            rw [one_mul, decode_B hn2, hxqn, decode_B hn2] at h
            have := dvd_neg.mpr h; rwa [neg_sub] at this
          have hdeg : (decode (n + 1) q ctx.F).natDegree = n := by
            rw [hF_eq]; exact OMA.S_oeis_a224480.P_map_natDegree (by omega)
          have hf_ne : decode (n + 1) q ctx.F ≠ 0 := by intro e; rw [e, natDegree_zero] at hdeg; omega
          obtain ⟨g, hg, hd⟩ := exists_irreducible_of_natDegree_pos (show 0 < (decode (n + 1) q ctx.F).natDegree by omega)
          have hgn : g.natDegree ∣ n := by
            apply hg.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X.mpr
            rw [Nat.card_zmod]
            exact dvd_trans hd hxn_dvd
          have hge : n ≤ g.natDegree := by
            by_contra hlt
            have hlt' : g.natDegree < n := Nat.lt_of_not_ge hlt
            have hdiv_gt : 1 < n / g.natDegree := by
              have hmul : g.natDegree * (n / g.natDegree) = n := Nat.mul_div_cancel' hgn
              by_contra hle
              have hle1 : n / g.natDegree ≤ 1 := by omega
              have : n ≤ g.natDegree := by rw [← hmul]; exact le_trans (Nat.mul_le_mul_left _ hle1) (by omega)
              omega
            obtain ⟨r, hr_prime, hr_dvd⟩ := Nat.exists_prime_and_dvd (by omega : n / g.natDegree ≠ 1)
            have hr_n : r ∣ n := dvd_trans hr_dvd (Nat.div_dvd_of_dvd hgn)
            have hr_mem : r ∈ pfs :=
              mem_pfs_of_stripAll (fun x hx => isPrimeBool_sound (hpfs_all x hx).1) hstrip hr_prime hr_n
            have hgdvd_nr : g.natDegree ∣ n / r := by
              obtain ⟨k, hk⟩ := hr_dvd
              have hmul : g.natDegree * (r * k) = n := by rw [← hk]; exact Nat.mul_div_cancel' hgn
              refine ⟨k, ?_⟩
              apply Nat.div_eq_of_eq_mul_left hr_prime.pos
              rw [← hmul]; ac_rfl
            have hgx : g ∣ X ^ (q ^ (n / r)) - X := by
              have := hg.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X.mp hgdvd_nr
              rwa [Nat.card_zmod] at this
            obtain ⟨hbigG_v, hbigG_d⟩ := prodDiffs_sound_cert.down hn2 hn400 hq2 hq16 ftab hftab hn_lt g hd pfs 1 bigG h1_valid hpd_m
            have hgbigG : g ∣ decode n q bigG := hbigG_d (Or.inr ⟨r, hr_mem, hgx⟩)
            exact bezout_contra hn2 hn400 hq2 hq16 g hg hd hbigG_v hgbigG hbez
          exact (associated_of_dvd_of_natDegree_le hd hf_ne (by rwa [hdeg])).irreducible_iff.mp hg)

theorem irred_of_check {n q bw uPack : Nat} {pfs : List Nat}
    (hmeta : checkMeta n q pfs = true)
    (hirred : checkIrred n q bw uPack pfs = true) :
    q.Prime ∧ q ≤ (n + 4) * (n + 5) + 1 ∧ Irreducible ((OMA.S_oeis_a224480.P n).map (Int.castRingHom (ZMod q))) :=
  irred_of_check_cert.down hmeta hirred

private noncomputable def block_0 : PLift (∀ n : Nat, 101 ≤ n → n ≤ 110 →
    ∃ q : Nat, q.Prime ∧ q ≤ (n + 4) * (n + 5) + 1 ∧ Irreducible ((OMA.S_oeis_a224480.P n).map (Int.castRingHom (ZMod q)))) := chain irred_of_check_cert (by
  intro n hlo hhi
  have hcases : n = 101 ∨ n = 102 ∨ n = 103 ∨ n = 104 ∨ n = 105 ∨ n = 106 ∨ n = 107 ∨ n = 108 ∨ n = 109 ∨ n = 110 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨23, irred_of_check (by decide +kernel) cert_101.down⟩
  · exact ⟨683, irred_of_check (by decide +kernel) cert_102.down⟩
  · exact ⟨107, irred_of_check (by decide +kernel) cert_103.down⟩
  · exact ⟨197, irred_of_check (by decide +kernel) cert_104.down⟩
  · exact ⟨139, irred_of_check (by decide +kernel) cert_105.down⟩
  · exact ⟨271, irred_of_check (by decide +kernel) cert_106.down⟩
  · exact ⟨1747, irred_of_check (by decide +kernel) cert_107.down⟩
  · exact ⟨79, irred_of_check (by decide +kernel) cert_108.down⟩
  · exact ⟨97, irred_of_check (by decide +kernel) cert_109.down⟩
  · exact ⟨331, irred_of_check (by decide +kernel) cert_110.down⟩
)

private noncomputable def block_1 : PLift (∀ n : Nat, 111 ≤ n → n ≤ 120 →
    ∃ q : Nat, q.Prime ∧ q ≤ (n + 4) * (n + 5) + 1 ∧ Irreducible ((OMA.S_oeis_a224480.P n).map (Int.castRingHom (ZMod q)))) := chain block_0 (by
  intro n hlo hhi
  have hcases : n = 111 ∨ n = 112 ∨ n = 113 ∨ n = 114 ∨ n = 115 ∨ n = 116 ∨ n = 117 ∨ n = 118 ∨ n = 119 ∨ n = 120 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨1901, irred_of_check (by decide +kernel) cert_111.down⟩
  · exact ⟨677, irred_of_check (by decide +kernel) cert_112.down⟩
  · exact ⟨23, irred_of_check (by decide +kernel) cert_113.down⟩
  · exact ⟨149, irred_of_check (by decide +kernel) cert_114.down⟩
  · exact ⟨7, irred_of_check (by decide +kernel) cert_115.down⟩
  · exact ⟨97, irred_of_check (by decide +kernel) cert_116.down⟩
  · exact ⟨6691, irred_of_check (by decide +kernel) cert_117.down⟩
  · exact ⟨67, irred_of_check (by decide +kernel) cert_118.down⟩
  · exact ⟨29, irred_of_check (by decide +kernel) cert_119.down⟩
  · exact ⟨619, irred_of_check (by decide +kernel) cert_120.down⟩
)

private noncomputable def block_2 : PLift (∀ n : Nat, 121 ≤ n → n ≤ 130 →
    ∃ q : Nat, q.Prime ∧ q ≤ (n + 4) * (n + 5) + 1 ∧ Irreducible ((OMA.S_oeis_a224480.P n).map (Int.castRingHom (ZMod q)))) := chain block_1 (by
  intro n hlo hhi
  have hcases : n = 121 ∨ n = 122 ∨ n = 123 ∨ n = 124 ∨ n = 125 ∨ n = 126 ∨ n = 127 ∨ n = 128 ∨ n = 129 ∨ n = 130 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨197, irred_of_check (by decide +kernel) cert_121.down⟩
  · exact ⟨151, irred_of_check (by decide +kernel) cert_122.down⟩
  · exact ⟨5641, irred_of_check (by decide +kernel) cert_123.down⟩
  · exact ⟨1657, irred_of_check (by decide +kernel) cert_124.down⟩
  · exact ⟨2789, irred_of_check (by decide +kernel) cert_125.down⟩
  · exact ⟨211, irred_of_check (by decide +kernel) cert_126.down⟩
  · exact ⟨2, irred_of_check (by decide +kernel) cert_127.down⟩
  · exact ⟨19, irred_of_check (by decide +kernel) cert_128.down⟩
  · exact ⟨2843, irred_of_check (by decide +kernel) cert_129.down⟩
  · exact ⟨967, irred_of_check (by decide +kernel) cert_130.down⟩
)

private noncomputable def block_3 : PLift (∀ n : Nat, 131 ≤ n → n ≤ 140 →
    ∃ q : Nat, q.Prime ∧ q ≤ (n + 4) * (n + 5) + 1 ∧ Irreducible ((OMA.S_oeis_a224480.P n).map (Int.castRingHom (ZMod q)))) := chain block_2 (by
  intro n hlo hhi
  have hcases : n = 131 ∨ n = 132 ∨ n = 133 ∨ n = 134 ∨ n = 135 ∨ n = 136 ∨ n = 137 ∨ n = 138 ∨ n = 139 ∨ n = 140 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨1103, irred_of_check (by decide +kernel) cert_131.down⟩
  · exact ⟨5861, irred_of_check (by decide +kernel) cert_132.down⟩
  · exact ⟨691, irred_of_check (by decide +kernel) cert_133.down⟩
  · exact ⟨211, irred_of_check (by decide +kernel) cert_134.down⟩
  · exact ⟨1381, irred_of_check (by decide +kernel) cert_135.down⟩
  · exact ⟨151, irred_of_check (by decide +kernel) cert_136.down⟩
  · exact ⟨7, irred_of_check (by decide +kernel) cert_137.down⟩
  · exact ⟨853, irred_of_check (by decide +kernel) cert_138.down⟩
  · exact ⟨647, irred_of_check (by decide +kernel) cert_139.down⟩
  · exact ⟨223, irred_of_check (by decide +kernel) cert_140.down⟩
)

private noncomputable def block_4 : PLift (∀ n : Nat, 141 ≤ n → n ≤ 150 →
    ∃ q : Nat, q.Prime ∧ q ≤ (n + 4) * (n + 5) + 1 ∧ Irreducible ((OMA.S_oeis_a224480.P n).map (Int.castRingHom (ZMod q)))) := chain block_3 (by
  intro n hlo hhi
  have hcases : n = 141 ∨ n = 142 ∨ n = 143 ∨ n = 144 ∨ n = 145 ∨ n = 146 ∨ n = 147 ∨ n = 148 ∨ n = 149 ∨ n = 150 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨113, irred_of_check (by decide +kernel) cert_141.down⟩
  · exact ⟨2339, irred_of_check (by decide +kernel) cert_142.down⟩
  · exact ⟨409, irred_of_check (by decide +kernel) cert_143.down⟩
  · exact ⟨1109, irred_of_check (by decide +kernel) cert_144.down⟩
  · exact ⟨367, irred_of_check (by decide +kernel) cert_145.down⟩
  · exact ⟨3, irred_of_check (by decide +kernel) cert_146.down⟩
  · exact ⟨509, irred_of_check (by decide +kernel) cert_147.down⟩
  · exact ⟨2903, irred_of_check (by decide +kernel) cert_148.down⟩
  · exact ⟨1303, irred_of_check (by decide +kernel) cert_149.down⟩
  · exact ⟨241, irred_of_check (by decide +kernel) cert_150.down⟩
)

private noncomputable def block_5 : PLift (∀ n : Nat, 151 ≤ n → n ≤ 160 →
    ∃ q : Nat, q.Prime ∧ q ≤ (n + 4) * (n + 5) + 1 ∧ Irreducible ((OMA.S_oeis_a224480.P n).map (Int.castRingHom (ZMod q)))) := chain block_4 (by
  intro n hlo hhi
  have hcases : n = 151 ∨ n = 152 ∨ n = 153 ∨ n = 154 ∨ n = 155 ∨ n = 156 ∨ n = 157 ∨ n = 158 ∨ n = 159 ∨ n = 160 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨1741, irred_of_check (by decide +kernel) cert_151.down⟩
  · exact ⟨227, irred_of_check (by decide +kernel) cert_152.down⟩
  · exact ⟨367, irred_of_check (by decide +kernel) cert_153.down⟩
  · exact ⟨857, irred_of_check (by decide +kernel) cert_154.down⟩
  · exact ⟨523, irred_of_check (by decide +kernel) cert_155.down⟩
  · exact ⟨1429, irred_of_check (by decide +kernel) cert_156.down⟩
  · exact ⟨857, irred_of_check (by decide +kernel) cert_157.down⟩
  · exact ⟨1453, irred_of_check (by decide +kernel) cert_158.down⟩
  · exact ⟨647, irred_of_check (by decide +kernel) cert_159.down⟩
  · exact ⟨727, irred_of_check (by decide +kernel) cert_160.down⟩
)

private noncomputable def block_6 : PLift (∀ n : Nat, 161 ≤ n → n ≤ 170 →
    ∃ q : Nat, q.Prime ∧ q ≤ (n + 4) * (n + 5) + 1 ∧ Irreducible ((OMA.S_oeis_a224480.P n).map (Int.castRingHom (ZMod q)))) := chain block_5 (by
  intro n hlo hhi
  have hcases : n = 161 ∨ n = 162 ∨ n = 163 ∨ n = 164 ∨ n = 165 ∨ n = 166 ∨ n = 167 ∨ n = 168 ∨ n = 169 ∨ n = 170 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨127, irred_of_check (by decide +kernel) cert_161.down⟩
  · exact ⟨1867, irred_of_check (by decide +kernel) cert_162.down⟩
  · exact ⟨1867, irred_of_check (by decide +kernel) cert_163.down⟩
  · exact ⟨1493, irred_of_check (by decide +kernel) cert_164.down⟩
  · exact ⟨8233, irred_of_check (by decide +kernel) cert_165.down⟩
  · exact ⟨719, irred_of_check (by decide +kernel) cert_166.down⟩
  · exact ⟨1201, irred_of_check (by decide +kernel) cert_167.down⟩
  · exact ⟨1423, irred_of_check (by decide +kernel) cert_168.down⟩
  · exact ⟨1423, irred_of_check (by decide +kernel) cert_169.down⟩
  · exact ⟨127, irred_of_check (by decide +kernel) cert_170.down⟩
)

private noncomputable def block_7 : PLift (∀ n : Nat, 171 ≤ n → n ≤ 180 →
    ∃ q : Nat, q.Prime ∧ q ≤ (n + 4) * (n + 5) + 1 ∧ Irreducible ((OMA.S_oeis_a224480.P n).map (Int.castRingHom (ZMod q)))) := chain block_6 (by
  intro n hlo hhi
  have hcases : n = 171 ∨ n = 172 ∨ n = 173 ∨ n = 174 ∨ n = 175 ∨ n = 176 ∨ n = 177 ∨ n = 178 ∨ n = 179 ∨ n = 180 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨6101, irred_of_check (by decide +kernel) cert_171.down⟩
  · exact ⟨691, irred_of_check (by decide +kernel) cert_172.down⟩
  · exact ⟨181, irred_of_check (by decide +kernel) cert_173.down⟩
  · exact ⟨1019, irred_of_check (by decide +kernel) cert_174.down⟩
  · exact ⟨1091, irred_of_check (by decide +kernel) cert_175.down⟩
  · exact ⟨421, irred_of_check (by decide +kernel) cert_176.down⟩
  · exact ⟨131, irred_of_check (by decide +kernel) cert_177.down⟩
  · exact ⟨1051, irred_of_check (by decide +kernel) cert_178.down⟩
  · exact ⟨5051, irred_of_check (by decide +kernel) cert_179.down⟩
  · exact ⟨359, irred_of_check (by decide +kernel) cert_180.down⟩
)

private noncomputable def block_8 : PLift (∀ n : Nat, 181 ≤ n → n ≤ 190 →
    ∃ q : Nat, q.Prime ∧ q ≤ (n + 4) * (n + 5) + 1 ∧ Irreducible ((OMA.S_oeis_a224480.P n).map (Int.castRingHom (ZMod q)))) := chain block_7 (by
  intro n hlo hhi
  have hcases : n = 181 ∨ n = 182 ∨ n = 183 ∨ n = 184 ∨ n = 185 ∨ n = 186 ∨ n = 187 ∨ n = 188 ∨ n = 189 ∨ n = 190 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨1013, irred_of_check (by decide +kernel) cert_181.down⟩
  · exact ⟨277, irred_of_check (by decide +kernel) cert_182.down⟩
  · exact ⟨2, irred_of_check (by decide +kernel) cert_183.down⟩
  · exact ⟨1123, irred_of_check (by decide +kernel) cert_184.down⟩
  · exact ⟨127, irred_of_check (by decide +kernel) cert_185.down⟩
  · exact ⟨919, irred_of_check (by decide +kernel) cert_186.down⟩
  · exact ⟨263, irred_of_check (by decide +kernel) cert_187.down⟩
  · exact ⟨2063, irred_of_check (by decide +kernel) cert_188.down⟩
  · exact ⟨1063, irred_of_check (by decide +kernel) cert_189.down⟩
  · exact ⟨2393, irred_of_check (by decide +kernel) cert_190.down⟩
)

private noncomputable def block_9 : PLift (∀ n : Nat, 191 ≤ n → n ≤ 200 →
    ∃ q : Nat, q.Prime ∧ q ≤ (n + 4) * (n + 5) + 1 ∧ Irreducible ((OMA.S_oeis_a224480.P n).map (Int.castRingHom (ZMod q)))) := chain block_8 (by
  intro n hlo hhi
  have hcases : n = 191 ∨ n = 192 ∨ n = 193 ∨ n = 194 ∨ n = 195 ∨ n = 196 ∨ n = 197 ∨ n = 198 ∨ n = 199 ∨ n = 200 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨3499, irred_of_check (by decide +kernel) cert_191.down⟩
  · exact ⟨2797, irred_of_check (by decide +kernel) cert_192.down⟩
  · exact ⟨577, irred_of_check (by decide +kernel) cert_193.down⟩
  · exact ⟨3, irred_of_check (by decide +kernel) cert_194.down⟩
  · exact ⟨83, irred_of_check (by decide +kernel) cert_195.down⟩
  · exact ⟨1667, irred_of_check (by decide +kernel) cert_196.down⟩
  · exact ⟨53, irred_of_check (by decide +kernel) cert_197.down⟩
  · exact ⟨1123, irred_of_check (by decide +kernel) cert_198.down⟩
  · exact ⟨101, irred_of_check (by decide +kernel) cert_199.down⟩
  · exact ⟨619, irred_of_check (by decide +kernel) cert_200.down⟩
)

private noncomputable def block_10 : PLift (∀ n : Nat, 201 ≤ n → n ≤ 210 →
    ∃ q : Nat, q.Prime ∧ q ≤ (n + 4) * (n + 5) + 1 ∧ Irreducible ((OMA.S_oeis_a224480.P n).map (Int.castRingHom (ZMod q)))) := chain block_9 (by
  intro n hlo hhi
  have hcases : n = 201 ∨ n = 202 ∨ n = 203 ∨ n = 204 ∨ n = 205 ∨ n = 206 ∨ n = 207 ∨ n = 208 ∨ n = 209 ∨ n = 210 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨367, irred_of_check (by decide +kernel) cert_201.down⟩
  · exact ⟨3343, irred_of_check (by decide +kernel) cert_202.down⟩
  · exact ⟨2531, irred_of_check (by decide +kernel) cert_203.down⟩
  · exact ⟨487, irred_of_check (by decide +kernel) cert_204.down⟩
  · exact ⟨47, irred_of_check (by decide +kernel) cert_205.down⟩
  · exact ⟨19, irred_of_check (by decide +kernel) cert_206.down⟩
  · exact ⟨6869, irred_of_check (by decide +kernel) cert_207.down⟩
  · exact ⟨4451, irred_of_check (by decide +kernel) cert_208.down⟩
  · exact ⟨41, irred_of_check (by decide +kernel) cert_209.down⟩
  · exact ⟨601, irred_of_check (by decide +kernel) cert_210.down⟩
)

private noncomputable def block_11 : PLift (∀ n : Nat, 211 ≤ n → n ≤ 220 →
    ∃ q : Nat, q.Prime ∧ q ≤ (n + 4) * (n + 5) + 1 ∧ Irreducible ((OMA.S_oeis_a224480.P n).map (Int.castRingHom (ZMod q)))) := chain block_10 (by
  intro n hlo hhi
  have hcases : n = 211 ∨ n = 212 ∨ n = 213 ∨ n = 214 ∨ n = 215 ∨ n = 216 ∨ n = 217 ∨ n = 218 ∨ n = 219 ∨ n = 220 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨4073, irred_of_check (by decide +kernel) cert_211.down⟩
  · exact ⟨1427, irred_of_check (by decide +kernel) cert_212.down⟩
  · exact ⟨197, irred_of_check (by decide +kernel) cert_213.down⟩
  · exact ⟨53, irred_of_check (by decide +kernel) cert_214.down⟩
  · exact ⟨31, irred_of_check (by decide +kernel) cert_215.down⟩
  · exact ⟨251, irred_of_check (by decide +kernel) cert_216.down⟩
  · exact ⟨31, irred_of_check (by decide +kernel) cert_217.down⟩
  · exact ⟨811, irred_of_check (by decide +kernel) cert_218.down⟩
  · exact ⟨2719, irred_of_check (by decide +kernel) cert_219.down⟩
  · exact ⟨263, irred_of_check (by decide +kernel) cert_220.down⟩
)

private noncomputable def block_12 : PLift (∀ n : Nat, 221 ≤ n → n ≤ 230 →
    ∃ q : Nat, q.Prime ∧ q ≤ (n + 4) * (n + 5) + 1 ∧ Irreducible ((OMA.S_oeis_a224480.P n).map (Int.castRingHom (ZMod q)))) := chain block_11 (by
  intro n hlo hhi
  have hcases : n = 221 ∨ n = 222 ∨ n = 223 ∨ n = 224 ∨ n = 225 ∨ n = 226 ∨ n = 227 ∨ n = 228 ∨ n = 229 ∨ n = 230 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨4231, irred_of_check (by decide +kernel) cert_221.down⟩
  · exact ⟨1249, irred_of_check (by decide +kernel) cert_222.down⟩
  · exact ⟨367, irred_of_check (by decide +kernel) cert_223.down⟩
  · exact ⟨661, irred_of_check (by decide +kernel) cert_224.down⟩
  · exact ⟨13, irred_of_check (by decide +kernel) cert_225.down⟩
  · exact ⟨727, irred_of_check (by decide +kernel) cert_226.down⟩
  · exact ⟨293, irred_of_check (by decide +kernel) cert_227.down⟩
  · exact ⟨1109, irred_of_check (by decide +kernel) cert_228.down⟩
  · exact ⟨67, irred_of_check (by decide +kernel) cert_229.down⟩
  · exact ⟨461, irred_of_check (by decide +kernel) cert_230.down⟩
)

private noncomputable def block_13 : PLift (∀ n : Nat, 231 ≤ n → n ≤ 240 →
    ∃ q : Nat, q.Prime ∧ q ≤ (n + 4) * (n + 5) + 1 ∧ Irreducible ((OMA.S_oeis_a224480.P n).map (Int.castRingHom (ZMod q)))) := chain block_12 (by
  intro n hlo hhi
  have hcases : n = 231 ∨ n = 232 ∨ n = 233 ∨ n = 234 ∨ n = 235 ∨ n = 236 ∨ n = 237 ∨ n = 238 ∨ n = 239 ∨ n = 240 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨631, irred_of_check (by decide +kernel) cert_231.down⟩
  · exact ⟨101, irred_of_check (by decide +kernel) cert_232.down⟩
  · exact ⟨3833, irred_of_check (by decide +kernel) cert_233.down⟩
  · exact ⟨2087, irred_of_check (by decide +kernel) cert_234.down⟩
  · exact ⟨2711, irred_of_check (by decide +kernel) cert_235.down⟩
  · exact ⟨53, irred_of_check (by decide +kernel) cert_236.down⟩
  · exact ⟨1223, irred_of_check (by decide +kernel) cert_237.down⟩
  · exact ⟨23, irred_of_check (by decide +kernel) cert_238.down⟩
  · exact ⟨3, irred_of_check (by decide +kernel) cert_239.down⟩
  · exact ⟨1301, irred_of_check (by decide +kernel) cert_240.down⟩
)

private noncomputable def block_14 : PLift (∀ n : Nat, 241 ≤ n → n ≤ 250 →
    ∃ q : Nat, q.Prime ∧ q ≤ (n + 4) * (n + 5) + 1 ∧ Irreducible ((OMA.S_oeis_a224480.P n).map (Int.castRingHom (ZMod q)))) := chain block_13 (by
  intro n hlo hhi
  have hcases : n = 241 ∨ n = 242 ∨ n = 243 ∨ n = 244 ∨ n = 245 ∨ n = 246 ∨ n = 247 ∨ n = 248 ∨ n = 249 ∨ n = 250 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨1709, irred_of_check (by decide +kernel) cert_241.down⟩
  · exact ⟨7573, irred_of_check (by decide +kernel) cert_242.down⟩
  · exact ⟨127, irred_of_check (by decide +kernel) cert_243.down⟩
  · exact ⟨179, irred_of_check (by decide +kernel) cert_244.down⟩
  · exact ⟨1223, irred_of_check (by decide +kernel) cert_245.down⟩
  · exact ⟨6323, irred_of_check (by decide +kernel) cert_246.down⟩
  · exact ⟨1103, irred_of_check (by decide +kernel) cert_247.down⟩
  · exact ⟨3659, irred_of_check (by decide +kernel) cert_248.down⟩
  · exact ⟨1427, irred_of_check (by decide +kernel) cert_249.down⟩
  · exact ⟨1453, irred_of_check (by decide +kernel) cert_250.down⟩
)

private noncomputable def block_15 : PLift (∀ n : Nat, 251 ≤ n → n ≤ 260 →
    ∃ q : Nat, q.Prime ∧ q ≤ (n + 4) * (n + 5) + 1 ∧ Irreducible ((OMA.S_oeis_a224480.P n).map (Int.castRingHom (ZMod q)))) := chain block_14 (by
  intro n hlo hhi
  have hcases : n = 251 ∨ n = 252 ∨ n = 253 ∨ n = 254 ∨ n = 255 ∨ n = 256 ∨ n = 257 ∨ n = 258 ∨ n = 259 ∨ n = 260 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨443, irred_of_check (by decide +kernel) cert_251.down⟩
  · exact ⟨1619, irred_of_check (by decide +kernel) cert_252.down⟩
  · exact ⟨59, irred_of_check (by decide +kernel) cert_253.down⟩
  · exact ⟨281, irred_of_check (by decide +kernel) cert_254.down⟩
  · exact ⟨3541, irred_of_check (by decide +kernel) cert_255.down⟩
  · exact ⟨23, irred_of_check (by decide +kernel) cert_256.down⟩
  · exact ⟨1607, irred_of_check (by decide +kernel) cert_257.down⟩
  · exact ⟨953, irred_of_check (by decide +kernel) cert_258.down⟩
  · exact ⟨5303, irred_of_check (by decide +kernel) cert_259.down⟩
  · exact ⟨3079, irred_of_check (by decide +kernel) cert_260.down⟩
)

private noncomputable def block_16 : PLift (∀ n : Nat, 261 ≤ n → n ≤ 270 →
    ∃ q : Nat, q.Prime ∧ q ≤ (n + 4) * (n + 5) + 1 ∧ Irreducible ((OMA.S_oeis_a224480.P n).map (Int.castRingHom (ZMod q)))) := chain block_15 (by
  intro n hlo hhi
  have hcases : n = 261 ∨ n = 262 ∨ n = 263 ∨ n = 264 ∨ n = 265 ∨ n = 266 ∨ n = 267 ∨ n = 268 ∨ n = 269 ∨ n = 270 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨6911, irred_of_check (by decide +kernel) cert_261.down⟩
  · exact ⟨349, irred_of_check (by decide +kernel) cert_262.down⟩
  · exact ⟨2081, irred_of_check (by decide +kernel) cert_263.down⟩
  · exact ⟨2179, irred_of_check (by decide +kernel) cert_264.down⟩
  · exact ⟨1741, irred_of_check (by decide +kernel) cert_265.down⟩
  · exact ⟨223, irred_of_check (by decide +kernel) cert_266.down⟩
  · exact ⟨101, irred_of_check (by decide +kernel) cert_267.down⟩
  · exact ⟨373, irred_of_check (by decide +kernel) cert_268.down⟩
  · exact ⟨463, irred_of_check (by decide +kernel) cert_269.down⟩
  · exact ⟨193, irred_of_check (by decide +kernel) cert_270.down⟩
)

private noncomputable def block_17 : PLift (∀ n : Nat, 271 ≤ n → n ≤ 280 →
    ∃ q : Nat, q.Prime ∧ q ≤ (n + 4) * (n + 5) + 1 ∧ Irreducible ((OMA.S_oeis_a224480.P n).map (Int.castRingHom (ZMod q)))) := chain block_16 (by
  intro n hlo hhi
  have hcases : n = 271 ∨ n = 272 ∨ n = 273 ∨ n = 274 ∨ n = 275 ∨ n = 276 ∨ n = 277 ∨ n = 278 ∨ n = 279 ∨ n = 280 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨2731, irred_of_check (by decide +kernel) cert_271.down⟩
  · exact ⟨157, irred_of_check (by decide +kernel) cert_272.down⟩
  · exact ⟨3863, irred_of_check (by decide +kernel) cert_273.down⟩
  · exact ⟨6199, irred_of_check (by decide +kernel) cert_274.down⟩
  · exact ⟨773, irred_of_check (by decide +kernel) cert_275.down⟩
  · exact ⟨607, irred_of_check (by decide +kernel) cert_276.down⟩
  · exact ⟨139, irred_of_check (by decide +kernel) cert_277.down⟩
  · exact ⟨541, irred_of_check (by decide +kernel) cert_278.down⟩
  · exact ⟨2441, irred_of_check (by decide +kernel) cert_279.down⟩
  · exact ⟨3079, irred_of_check (by decide +kernel) cert_280.down⟩
)

private noncomputable def block_18 : PLift (∀ n : Nat, 281 ≤ n → n ≤ 290 →
    ∃ q : Nat, q.Prime ∧ q ≤ (n + 4) * (n + 5) + 1 ∧ Irreducible ((OMA.S_oeis_a224480.P n).map (Int.castRingHom (ZMod q)))) := chain block_17 (by
  intro n hlo hhi
  have hcases : n = 281 ∨ n = 282 ∨ n = 283 ∨ n = 284 ∨ n = 285 ∨ n = 286 ∨ n = 287 ∨ n = 288 ∨ n = 289 ∨ n = 290 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨4229, irred_of_check (by decide +kernel) cert_281.down⟩
  · exact ⟨1213, irred_of_check (by decide +kernel) cert_282.down⟩
  · exact ⟨1559, irred_of_check (by decide +kernel) cert_283.down⟩
  · exact ⟨1901, irred_of_check (by decide +kernel) cert_284.down⟩
  · exact ⟨1429, irred_of_check (by decide +kernel) cert_285.down⟩
  · exact ⟨1289, irred_of_check (by decide +kernel) cert_286.down⟩
  · exact ⟨733, irred_of_check (by decide +kernel) cert_287.down⟩
  · exact ⟨1009, irred_of_check (by decide +kernel) cert_288.down⟩
  · exact ⟨163, irred_of_check (by decide +kernel) cert_289.down⟩
  · exact ⟨487, irred_of_check (by decide +kernel) cert_290.down⟩
)

private noncomputable def block_19 : PLift (∀ n : Nat, 291 ≤ n → n ≤ 300 →
    ∃ q : Nat, q.Prime ∧ q ≤ (n + 4) * (n + 5) + 1 ∧ Irreducible ((OMA.S_oeis_a224480.P n).map (Int.castRingHom (ZMod q)))) := chain block_18 (by
  intro n hlo hhi
  have hcases : n = 291 ∨ n = 292 ∨ n = 293 ∨ n = 294 ∨ n = 295 ∨ n = 296 ∨ n = 297 ∨ n = 298 ∨ n = 299 ∨ n = 300 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨463, irred_of_check (by decide +kernel) cert_291.down⟩
  · exact ⟨1759, irred_of_check (by decide +kernel) cert_292.down⟩
  · exact ⟨1361, irred_of_check (by decide +kernel) cert_293.down⟩
  · exact ⟨2381, irred_of_check (by decide +kernel) cert_294.down⟩
  · exact ⟨251, irred_of_check (by decide +kernel) cert_295.down⟩
  · exact ⟨467, irred_of_check (by decide +kernel) cert_296.down⟩
  · exact ⟨2687, irred_of_check (by decide +kernel) cert_297.down⟩
  · exact ⟨593, irred_of_check (by decide +kernel) cert_298.down⟩
  · exact ⟨73, irred_of_check (by decide +kernel) cert_299.down⟩
  · exact ⟨73, irred_of_check (by decide +kernel) cert_300.down⟩
)

private noncomputable def block_20 : PLift (∀ n : Nat, 301 ≤ n → n ≤ 310 →
    ∃ q : Nat, q.Prime ∧ q ≤ (n + 4) * (n + 5) + 1 ∧ Irreducible ((OMA.S_oeis_a224480.P n).map (Int.castRingHom (ZMod q)))) := chain block_19 (by
  intro n hlo hhi
  have hcases : n = 301 ∨ n = 302 ∨ n = 303 ∨ n = 304 ∨ n = 305 ∨ n = 306 ∨ n = 307 ∨ n = 308 ∨ n = 309 ∨ n = 310 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨1879, irred_of_check (by decide +kernel) cert_301.down⟩
  · exact ⟨61, irred_of_check (by decide +kernel) cert_302.down⟩
  · exact ⟨1447, irred_of_check (by decide +kernel) cert_303.down⟩
  · exact ⟨223, irred_of_check (by decide +kernel) cert_304.down⟩
  · exact ⟨1087, irred_of_check (by decide +kernel) cert_305.down⟩
  · exact ⟨1619, irred_of_check (by decide +kernel) cert_306.down⟩
  · exact ⟨73, irred_of_check (by decide +kernel) cert_307.down⟩
  · exact ⟨379, irred_of_check (by decide +kernel) cert_308.down⟩
  · exact ⟨1621, irred_of_check (by decide +kernel) cert_309.down⟩
  · exact ⟨1709, irred_of_check (by decide +kernel) cert_310.down⟩
)

private noncomputable def block_21 : PLift (∀ n : Nat, 311 ≤ n → n ≤ 320 →
    ∃ q : Nat, q.Prime ∧ q ≤ (n + 4) * (n + 5) + 1 ∧ Irreducible ((OMA.S_oeis_a224480.P n).map (Int.castRingHom (ZMod q)))) := chain block_20 (by
  intro n hlo hhi
  have hcases : n = 311 ∨ n = 312 ∨ n = 313 ∨ n = 314 ∨ n = 315 ∨ n = 316 ∨ n = 317 ∨ n = 318 ∨ n = 319 ∨ n = 320 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨179, irred_of_check (by decide +kernel) cert_311.down⟩
  · exact ⟨1889, irred_of_check (by decide +kernel) cert_312.down⟩
  · exact ⟨4157, irred_of_check (by decide +kernel) cert_313.down⟩
  · exact ⟨653, irred_of_check (by decide +kernel) cert_314.down⟩
  · exact ⟨3881, irred_of_check (by decide +kernel) cert_315.down⟩
  · exact ⟨113, irred_of_check (by decide +kernel) cert_316.down⟩
  · exact ⟨661, irred_of_check (by decide +kernel) cert_317.down⟩
  · exact ⟨1459, irred_of_check (by decide +kernel) cert_318.down⟩
  · exact ⟨283, irred_of_check (by decide +kernel) cert_319.down⟩
  · exact ⟨619, irred_of_check (by decide +kernel) cert_320.down⟩
)

private noncomputable def block_22 : PLift (∀ n : Nat, 321 ≤ n → n ≤ 330 →
    ∃ q : Nat, q.Prime ∧ q ≤ (n + 4) * (n + 5) + 1 ∧ Irreducible ((OMA.S_oeis_a224480.P n).map (Int.castRingHom (ZMod q)))) := chain block_21 (by
  intro n hlo hhi
  have hcases : n = 321 ∨ n = 322 ∨ n = 323 ∨ n = 324 ∨ n = 325 ∨ n = 326 ∨ n = 327 ∨ n = 328 ∨ n = 329 ∨ n = 330 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨29, irred_of_check (by decide +kernel) cert_321.down⟩
  · exact ⟨1201, irred_of_check (by decide +kernel) cert_322.down⟩
  · exact ⟨307, irred_of_check (by decide +kernel) cert_323.down⟩
  · exact ⟨11491, irred_of_check (by decide +kernel) cert_324.down⟩
  · exact ⟨101, irred_of_check (by decide +kernel) cert_325.down⟩
  · exact ⟨7, irred_of_check (by decide +kernel) cert_326.down⟩
  · exact ⟨269, irred_of_check (by decide +kernel) cert_327.down⟩
  · exact ⟨2647, irred_of_check (by decide +kernel) cert_328.down⟩
  · exact ⟨2297, irred_of_check (by decide +kernel) cert_329.down⟩
  · exact ⟨2699, irred_of_check (by decide +kernel) cert_330.down⟩
)

private noncomputable def block_23 : PLift (∀ n : Nat, 331 ≤ n → n ≤ 340 →
    ∃ q : Nat, q.Prime ∧ q ≤ (n + 4) * (n + 5) + 1 ∧ Irreducible ((OMA.S_oeis_a224480.P n).map (Int.castRingHom (ZMod q)))) := chain block_22 (by
  intro n hlo hhi
  have hcases : n = 331 ∨ n = 332 ∨ n = 333 ∨ n = 334 ∨ n = 335 ∨ n = 336 ∨ n = 337 ∨ n = 338 ∨ n = 339 ∨ n = 340 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨257, irred_of_check (by decide +kernel) cert_331.down⟩
  · exact ⟨199, irred_of_check (by decide +kernel) cert_332.down⟩
  · exact ⟨211, irred_of_check (by decide +kernel) cert_333.down⟩
  · exact ⟨433, irred_of_check (by decide +kernel) cert_334.down⟩
  · exact ⟨1609, irred_of_check (by decide +kernel) cert_335.down⟩
  · exact ⟨467, irred_of_check (by decide +kernel) cert_336.down⟩
  · exact ⟨487, irred_of_check (by decide +kernel) cert_337.down⟩
  · exact ⟨53, irred_of_check (by decide +kernel) cert_338.down⟩
  · exact ⟨3613, irred_of_check (by decide +kernel) cert_339.down⟩
  · exact ⟨2017, irred_of_check (by decide +kernel) cert_340.down⟩
)

private noncomputable def block_24 : PLift (∀ n : Nat, 341 ≤ n → n ≤ 350 →
    ∃ q : Nat, q.Prime ∧ q ≤ (n + 4) * (n + 5) + 1 ∧ Irreducible ((OMA.S_oeis_a224480.P n).map (Int.castRingHom (ZMod q)))) := chain block_23 (by
  intro n hlo hhi
  have hcases : n = 341 ∨ n = 342 ∨ n = 343 ∨ n = 344 ∨ n = 345 ∨ n = 346 ∨ n = 347 ∨ n = 348 ∨ n = 349 ∨ n = 350 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨179, irred_of_check (by decide +kernel) cert_341.down⟩
  · exact ⟨3617, irred_of_check (by decide +kernel) cert_342.down⟩
  · exact ⟨251, irred_of_check (by decide +kernel) cert_343.down⟩
  · exact ⟨15787, irred_of_check (by decide +kernel) cert_344.down⟩
  · exact ⟨3613, irred_of_check (by decide +kernel) cert_345.down⟩
  · exact ⟨4441, irred_of_check (by decide +kernel) cert_346.down⟩
  · exact ⟨4219, irred_of_check (by decide +kernel) cert_347.down⟩
  · exact ⟨347, irred_of_check (by decide +kernel) cert_348.down⟩
  · exact ⟨379, irred_of_check (by decide +kernel) cert_349.down⟩
  · exact ⟨197, irred_of_check (by decide +kernel) cert_350.down⟩
)

private noncomputable def block_25 : PLift (∀ n : Nat, 351 ≤ n → n ≤ 360 →
    ∃ q : Nat, q.Prime ∧ q ≤ (n + 4) * (n + 5) + 1 ∧ Irreducible ((OMA.S_oeis_a224480.P n).map (Int.castRingHom (ZMod q)))) := chain block_24 (by
  intro n hlo hhi
  have hcases : n = 351 ∨ n = 352 ∨ n = 353 ∨ n = 354 ∨ n = 355 ∨ n = 356 ∨ n = 357 ∨ n = 358 ∨ n = 359 ∨ n = 360 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨409, irred_of_check (by decide +kernel) cert_351.down⟩
  · exact ⟨401, irred_of_check (by decide +kernel) cert_352.down⟩
  · exact ⟨349, irred_of_check (by decide +kernel) cert_353.down⟩
  · exact ⟨883, irred_of_check (by decide +kernel) cert_354.down⟩
  · exact ⟨263, irred_of_check (by decide +kernel) cert_355.down⟩
  · exact ⟨2027, irred_of_check (by decide +kernel) cert_356.down⟩
  · exact ⟨241, irred_of_check (by decide +kernel) cert_357.down⟩
  · exact ⟨701, irred_of_check (by decide +kernel) cert_358.down⟩
  · exact ⟨223, irred_of_check (by decide +kernel) cert_359.down⟩
  · exact ⟨751, irred_of_check (by decide +kernel) cert_360.down⟩
)

private noncomputable def block_26 : PLift (∀ n : Nat, 361 ≤ n → n ≤ 370 →
    ∃ q : Nat, q.Prime ∧ q ≤ (n + 4) * (n + 5) + 1 ∧ Irreducible ((OMA.S_oeis_a224480.P n).map (Int.castRingHom (ZMod q)))) := chain block_25 (by
  intro n hlo hhi
  have hcases : n = 361 ∨ n = 362 ∨ n = 363 ∨ n = 364 ∨ n = 365 ∨ n = 366 ∨ n = 367 ∨ n = 368 ∨ n = 369 ∨ n = 370 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨2389, irred_of_check (by decide +kernel) cert_361.down⟩
  · exact ⟨13, irred_of_check (by decide +kernel) cert_362.down⟩
  · exact ⟨967, irred_of_check (by decide +kernel) cert_363.down⟩
  · exact ⟨599, irred_of_check (by decide +kernel) cert_364.down⟩
  · exact ⟨2, irred_of_check (by decide +kernel) cert_365.down⟩
  · exact ⟨823, irred_of_check (by decide +kernel) cert_366.down⟩
  · exact ⟨13829, irred_of_check (by decide +kernel) cert_367.down⟩
  · exact ⟨929, irred_of_check (by decide +kernel) cert_368.down⟩
  · exact ⟨857, irred_of_check (by decide +kernel) cert_369.down⟩
  · exact ⟨7297, irred_of_check (by decide +kernel) cert_370.down⟩
)

private noncomputable def block_27 : PLift (∀ n : Nat, 371 ≤ n → n ≤ 380 →
    ∃ q : Nat, q.Prime ∧ q ≤ (n + 4) * (n + 5) + 1 ∧ Irreducible ((OMA.S_oeis_a224480.P n).map (Int.castRingHom (ZMod q)))) := chain block_26 (by
  intro n hlo hhi
  have hcases : n = 371 ∨ n = 372 ∨ n = 373 ∨ n = 374 ∨ n = 375 ∨ n = 376 ∨ n = 377 ∨ n = 378 ∨ n = 379 ∨ n = 380 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨23, irred_of_check (by decide +kernel) cert_371.down⟩
  · exact ⟨701, irred_of_check (by decide +kernel) cert_372.down⟩
  · exact ⟨2213, irred_of_check (by decide +kernel) cert_373.down⟩
  · exact ⟨223, irred_of_check (by decide +kernel) cert_374.down⟩
  · exact ⟨1693, irred_of_check (by decide +kernel) cert_375.down⟩
  · exact ⟨443, irred_of_check (by decide +kernel) cert_376.down⟩
  · exact ⟨17, irred_of_check (by decide +kernel) cert_377.down⟩
  · exact ⟨1303, irred_of_check (by decide +kernel) cert_378.down⟩
  · exact ⟨3847, irred_of_check (by decide +kernel) cert_379.down⟩
  · exact ⟨3, irred_of_check (by decide +kernel) cert_380.down⟩
)

private noncomputable def block_28 : PLift (∀ n : Nat, 381 ≤ n → n ≤ 390 →
    ∃ q : Nat, q.Prime ∧ q ≤ (n + 4) * (n + 5) + 1 ∧ Irreducible ((OMA.S_oeis_a224480.P n).map (Int.castRingHom (ZMod q)))) := chain block_27 (by
  intro n hlo hhi
  have hcases : n = 381 ∨ n = 382 ∨ n = 383 ∨ n = 384 ∨ n = 385 ∨ n = 386 ∨ n = 387 ∨ n = 388 ∨ n = 389 ∨ n = 390 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨2647, irred_of_check (by decide +kernel) cert_381.down⟩
  · exact ⟨1069, irred_of_check (by decide +kernel) cert_382.down⟩
  · exact ⟨2, irred_of_check (by decide +kernel) cert_383.down⟩
  · exact ⟨73, irred_of_check (by decide +kernel) cert_384.down⟩
  · exact ⟨1511, irred_of_check (by decide +kernel) cert_385.down⟩
  · exact ⟨1747, irred_of_check (by decide +kernel) cert_386.down⟩
  · exact ⟨3499, irred_of_check (by decide +kernel) cert_387.down⟩
  · exact ⟨97, irred_of_check (by decide +kernel) cert_388.down⟩
  · exact ⟨1901, irred_of_check (by decide +kernel) cert_389.down⟩
  · exact ⟨2671, irred_of_check (by decide +kernel) cert_390.down⟩
)

private noncomputable def block_29 : PLift (∀ n : Nat, 391 ≤ n → n ≤ 400 →
    ∃ q : Nat, q.Prime ∧ q ≤ (n + 4) * (n + 5) + 1 ∧ Irreducible ((OMA.S_oeis_a224480.P n).map (Int.castRingHom (ZMod q)))) := chain block_28 (by
  intro n hlo hhi
  have hcases : n = 391 ∨ n = 392 ∨ n = 393 ∨ n = 394 ∨ n = 395 ∨ n = 396 ∨ n = 397 ∨ n = 398 ∨ n = 399 ∨ n = 400 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨1889, irred_of_check (by decide +kernel) cert_391.down⟩
  · exact ⟨4649, irred_of_check (by decide +kernel) cert_392.down⟩
  · exact ⟨1291, irred_of_check (by decide +kernel) cert_393.down⟩
  · exact ⟨307, irred_of_check (by decide +kernel) cert_394.down⟩
  · exact ⟨839, irred_of_check (by decide +kernel) cert_395.down⟩
  · exact ⟨887, irred_of_check (by decide +kernel) cert_396.down⟩
  · exact ⟨1847, irred_of_check (by decide +kernel) cert_397.down⟩
  · exact ⟨4049, irred_of_check (by decide +kernel) cert_398.down⟩
  · exact ⟨2237, irred_of_check (by decide +kernel) cert_399.down⟩
  · exact ⟨4519, irred_of_check (by decide +kernel) cert_400.down⟩
)

end A224480Cert

theorem OMA.solution : OMA.R_oeis_a224480_R1_H2_R1.H1 := by
  intro n hn1 hn2
  by_cases h_250 : n ≤ 250
  ·
    by_cases h_170 : n ≤ 170
    ·
      by_cases h_130 : n ≤ 130
      ·
        by_cases h_110 : n ≤ 110
        ·
          exact A224480Cert.block_0.down n (by omega) (by omega)
        ·
          by_cases h_120 : n ≤ 120
          ·
            exact A224480Cert.block_1.down n (by omega) (by omega)
          ·
            exact A224480Cert.block_2.down n (by omega) (by omega)
      ·
        by_cases h_150 : n ≤ 150
        ·
          by_cases h_140 : n ≤ 140
          ·
            exact A224480Cert.block_3.down n (by omega) (by omega)
          ·
            exact A224480Cert.block_4.down n (by omega) (by omega)
        ·
          by_cases h_160 : n ≤ 160
          ·
            exact A224480Cert.block_5.down n (by omega) (by omega)
          ·
            exact A224480Cert.block_6.down n (by omega) (by omega)
    ·
      by_cases h_210 : n ≤ 210
      ·
        by_cases h_190 : n ≤ 190
        ·
          by_cases h_180 : n ≤ 180
          ·
            exact A224480Cert.block_7.down n (by omega) (by omega)
          ·
            exact A224480Cert.block_8.down n (by omega) (by omega)
        ·
          by_cases h_200 : n ≤ 200
          ·
            exact A224480Cert.block_9.down n (by omega) (by omega)
          ·
            exact A224480Cert.block_10.down n (by omega) (by omega)
      ·
        by_cases h_230 : n ≤ 230
        ·
          by_cases h_220 : n ≤ 220
          ·
            exact A224480Cert.block_11.down n (by omega) (by omega)
          ·
            exact A224480Cert.block_12.down n (by omega) (by omega)
        ·
          by_cases h_240 : n ≤ 240
          ·
            exact A224480Cert.block_13.down n (by omega) (by omega)
          ·
            exact A224480Cert.block_14.down n (by omega) (by omega)
  ·
    by_cases h_320 : n ≤ 320
    ·
      by_cases h_280 : n ≤ 280
      ·
        by_cases h_260 : n ≤ 260
        ·
          exact A224480Cert.block_15.down n (by omega) (by omega)
        ·
          by_cases h_270 : n ≤ 270
          ·
            exact A224480Cert.block_16.down n (by omega) (by omega)
          ·
            exact A224480Cert.block_17.down n (by omega) (by omega)
      ·
        by_cases h_300 : n ≤ 300
        ·
          by_cases h_290 : n ≤ 290
          ·
            exact A224480Cert.block_18.down n (by omega) (by omega)
          ·
            exact A224480Cert.block_19.down n (by omega) (by omega)
        ·
          by_cases h_310 : n ≤ 310
          ·
            exact A224480Cert.block_20.down n (by omega) (by omega)
          ·
            exact A224480Cert.block_21.down n (by omega) (by omega)
    ·
      by_cases h_360 : n ≤ 360
      ·
        by_cases h_340 : n ≤ 340
        ·
          by_cases h_330 : n ≤ 330
          ·
            exact A224480Cert.block_22.down n (by omega) (by omega)
          ·
            exact A224480Cert.block_23.down n (by omega) (by omega)
        ·
          by_cases h_350 : n ≤ 350
          ·
            exact A224480Cert.block_24.down n (by omega) (by omega)
          ·
            exact A224480Cert.block_25.down n (by omega) (by omega)
      ·
        by_cases h_380 : n ≤ 380
        ·
          by_cases h_370 : n ≤ 370
          ·
            exact A224480Cert.block_26.down n (by omega) (by omega)
          ·
            exact A224480Cert.block_27.down n (by omega) (by omega)
        ·
          by_cases h_390 : n ≤ 390
          ·
            exact A224480Cert.block_28.down n (by omega) (by omega)
          ·
            exact A224480Cert.block_29.down n (by omega) (by omega)
