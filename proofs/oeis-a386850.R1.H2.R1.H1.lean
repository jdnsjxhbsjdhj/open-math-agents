import OMAReductions.R_oeis_a386850_R1_H2_R1
namespace OMA_oeis_a386850_H1
def force {α : Type} (x : Nat) (k : Nat → α) : α :=
  match x with
  | 0 => k 0
  | n + 1 => k (n + 1)
def cp {P Q : Prop} (_ : PLift P) (hq : Q) : PLift Q := ⟨hq⟩
abbrev R (b : Bool) : Type := PLift (b = true)
abbrev H : Nat := 18446744073709551616
abbrev B : Nat := 340282366920938463463374607431768211456
abbrev B1 : Nat := 340282366920938463463374607431768211455
def limb (x i : Nat) : Nat := (x / B ^ i) % B
def mkOnes (k : Nat) : Nat := ((1 <<< (128 * k)) - 1) / (B - 1)
def swarModLazy (p mu mask64 c : Nat) : Nat :=
  force (Nat.land ((c * mu) >>> 64) mask64) fun q =>
  c - p * q
def swarSubP (p hpOnes ones r1 : Nat) : Nat :=
  force (Nat.land ((r1 + hpOnes) >>> 64) ones) fun cy =>
  r1 - p * cy
def swarModExact (p mu mask64 ones hpOnes c : Nat) : Nat :=
  force (Nat.land ((c * mu) >>> 64) mask64) fun q =>
  force (c - p * q) fun r1 =>
  swarSubP p hpOnes ones r1
def noDivInner (p : Nat) : Nat → Nat → Bool × Nat
  | 0, d => (true, d)
  | k + 1, d =>
    if d * d > p then (true, d)
    else if p % d == 0 then (false, d)
    else force (d + 2) fun d' => noDivInner p k d'
def noDivOuter (p : Nat) : Nat → Nat → Bool
  | 0, d => d * d > p
  | k + 1, d =>
    if d * d > p then true
    else
      match noDivInner p 20 d with
      | (false, _) => false
      | (true, d') => noDivOuter p k d'
def isPrimeCheck (p : Nat) : Bool :=
  if p < 2 then false
  else if p == 2 then true
  else if p % 2 == 0 then false
  else noDivOuter p 25 3
def divOut (d q : Nat) : Nat → Nat
  | 0 => d
  | k + 1 => if d % q == 0 then divOut (d / q) q k else d
def checkPrimeFactors : Nat → List Nat → Bool
  | d, [] => d == 1
  | d, q :: rest =>
    if isPrimeCheck q then checkPrimeFactors (divOut d q 10) rest else false
def buildFInner (n p inv : Nat) : Nat → Nat → Nat → Nat → Nat → (Nat × Nat × Nat × Nat)
  | 0, j, c, bj, acc => (j, c, bj, acc)
  | k + 1, j, c, bj, acc =>
    if j >= n then (j, c, bj, acc)
    else
      force ((c * inv) % p) fun a =>
      force (acc + a * bj) fun acc' =>
      force ((c * (n - j)) % p) fun c' =>
      force (bj <<< 128) fun bj' =>
      force (j + 1) fun j' =>
      buildFInner n p inv k j' c' bj' acc'
def buildFOuter (n p inv : Nat) : Nat → Nat → Nat → Nat → Nat → (Nat × Nat × Nat × Nat)
  | 0, j, c, bj, acc => (j, c, bj, acc)
  | k + 1, j, c, bj, acc =>
    if j >= n then (j, c, bj, acc)
    else
      match buildFInner n p inv 20 j c bj acc with
      | (j', c', bj', acc') =>
        force c' fun c'' =>
        force bj' fun bj'' =>
        force acc' fun acc'' =>
        buildFOuter n p inv k j' c'' bj'' acc''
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
      force ((1 <<< (128 * l1)) - 1) fun m1 =>
      force (revPolyTree fuel l1 (Nat.land x m1)) fun lo =>
      force (revPolyTree fuel l2 (x >>> (128 * l1))) fun hi =>
      hi + (lo <<< (128 * l2))
def newtonGo (p mu : Nat) (fRev : Nat) : Nat → Nat → Nat → Nat
  | 0, _, h => h
  | fuel + 1, m, h =>
    let m2 := 2 * m
    force ((1 <<< (128 * m2)) - 1) fun maskM2 =>
    force (mkOnes m2) fun ones =>
    force ((H - 1) * ones) fun mask64 =>
    force (Nat.land (Nat.land fRev maskM2 * h) maskM2) fun fh =>
    force ((m * p * p) * ones) fun pad =>
    force ((H - p) * ones) fun hpOnes =>
    force (Nat.land (h * (2 + pad - fh)) maskM2) fun diff =>
    force (swarModExact p mu mask64 ones hpOnes diff) fun h' =>
    newtonGo p mu fRev fuel m2 h'
def buildG (d p mu : Nat) (F : Nat) : Nat :=
  let k := log2Ceil (d + 1)
  force (revPolyTree 10 (d + 1) F) fun fRev =>
  force (newtonGo p mu fRev k 1 1) fun h =>
  revPolyTree 10 (d + 1) (Nat.land h ((1 <<< (128 * (d + 1))) - 1))
structure Ctx where
  d : Nat
  p : Nat
  mu : Nat
  shD : Nat
  maskD : Nat
  mask64D : Nat
  onesD : Nat
  hpOnesD : Nat
  mask64_2D1 : Nat
  ones2D1 : Nat
  hpOnes2D1 : Nat
  pad2D1 : Nat
  F : Nat
  G : Nat
def mulMod (ctx : Ctx) (a b : Nat) : Option Nat :=
  force (a * b) fun h =>
  force (Nat.land (((h >>> ctx.shD) * ctx.G) >>> ctx.shD) ctx.maskD) fun qRaw =>
  force (swarModLazy ctx.p ctx.mu ctx.mask64D qRaw) fun q =>
  force (h + ctx.pad2D1 - q * ctx.F) fun diff =>
  force (swarModExact ctx.p ctx.mu ctx.mask64_2D1 ctx.ones2D1 ctx.hpOnes2D1 diff) fun r =>
  if r >>> ctx.shD == 0 then some r else none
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
def powMod (ctx : Ctx) (base exp : Nat) : Option Nat := powModGo ctx 16 base exp 1
def doubleBabyMap (ctx : Ctx) (pw : Nat) : List Nat → Option (List Nat)
  | [] => some []
  | y :: rest =>
    match mulMod ctx y pw, doubleBabyMap ctx pw rest with
    | some y', some rest' => some (y' :: rest')
    | _, _ => none
def babyTree (ctx : Ctx) (h : Nat) : Nat → Option (List Nat × Nat)
  | 0 => some ([1], h)
  | k + 1 =>
    match babyTree ctx h k with
    | none => none
    | some (xs, pw) =>
      match doubleBabyMap ctx pw xs, mulMod ctx pw pw with
      | some hi, some pw2 => some (xs ++ hi, pw2)
      | _, _ => none
def linCombGo : Nat → List Nat → Nat → Nat
  | blk, h0 :: h1 :: h2 :: h3 :: rest, acc =>
    if blk == 0 then acc
    else
      force (Nat.land blk B1) fun c0 =>
      force (Nat.land (blk >>> 128) B1) fun c1 =>
      force (Nat.land (blk >>> 256) B1) fun c2 =>
      force (Nat.land (blk >>> 384) B1) fun c3 =>
      force (acc + c0 * h0 + c1 * h1 + c2 * h2 + c3 * h3) fun a =>
      force (blk >>> 512) fun blk' => linCombGo blk' rest a
  | _, _, acc => acc
def giantPowsGo (ctx : Ctx) : Nat → Nat → List Nat → Option (List Nat)
  | 0, _, acc => some acc
  | 1, pw, acc => some (pw :: acc)
  | s + 1, pw, acc =>
    match mulMod ctx pw pw with
    | none => none
    | some pw2 => giantPowsGo ctx s pw2 (pw :: acc)
def evalBlocks (ctx : Ctx) (baby : List Nat) (m : Nat) : Nat → List Nat → Nat → Option Nat
  | 0, [], g =>
    force (linCombGo g baby 0) fun lc =>
    force (swarModExact ctx.p ctx.mu ctx.mask64D ctx.onesD ctx.hpOnesD lc) fun v => some v
  | s + 1, gp :: gRest, g =>
    if g == 0 then some 0
    else
      let sz := m * (1 <<< s)
      force ((1 <<< (128 * sz)) - 1) fun msk =>
      match evalBlocks ctx baby m s gRest (Nat.land g msk),
            evalBlocks ctx baby m s gRest (g >>> (128 * sz)) with
      | some lo, some hi =>
        if hi == 0 then some lo
        else
          match mulMod ctx hi gp with
          | none => none
          | some prod =>
            force (lo + prod) fun lp =>
            force (swarSubP ctx.p ctx.hpOnesD ctx.onesD lp) fun v => some v
      | _, _ => none
  | _, _, _ => none
def composeMod (ctx : Ctx) (g h : Nat) : Option Nat :=
  let kBaby := if ctx.d <= 16 then 2 else if ctx.d <= 64 then 3 else 4
  let m := 1 <<< kBaby
  let s := if ctx.d <= m then 0
    else if ctx.d <= 2 * m then 1
    else if ctx.d <= 4 * m then 2
    else if ctx.d <= 8 * m then 3
    else if ctx.d <= 16 * m then 4
    else 5
  match babyTree ctx h kBaby with
  | none => none
  | some (baby, hm) =>
    match giantPowsGo ctx s hm [] with
    | none => none
    | some giants => evalBlocks ctx baby m s giants g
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
      lo + (hi <<< (128 * l1))
def listAt {α : Type} : List α → Nat → Option α
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: xs, i + 1 => listAt xs i
def runChainStep (ctx : Ctx) (step : Nat × Nat) (acc : List (Nat × Nat)) : Option (List (Nat × Nat)) :=
  match listAt acc step.1, listAt acc step.2 with
  | some (e1, p1), some (e2, p2) =>
    match composeMod ctx p1 p2 with
    | none => none
    | some p3 => force (e1 + e2) fun e3 => some ((e3, p3) :: acc)
  | _, _ => none
def runChain (ctx : Ctx) : List (Nat × Nat) → List (Nat × Nat) → Option (List (Nat × Nat))
  | [], acc => some acc
  | s :: rest, acc =>
    match runChainStep ctx s acc with
    | none => none
    | some acc' => runChain ctx rest acc'
def checkBezout (ctx : Ctx) (bits : Nat) (chain : List (Nat × Nat)) : List (Nat × Nat × Nat) → Bool
  | [] => true
  | (q, idx, uPack) :: rest =>
    match listAt chain idx with
    | none => false
    | some (e, hk) =>
      if e != ctx.d / q then false
      else
        force (hk + (ctx.p - 1) * B) fun gRaw =>
        force (swarSubP ctx.p ctx.hpOnesD ctx.onesD gRaw) fun g =>
        force (Nat.land (unpackPoly bits 10 ctx.d uPack) (16383 * ctx.onesD)) fun uRaw =>
        force (swarModExact ctx.p ctx.mu ctx.mask64D ctx.onesD ctx.hpOnesD uRaw) fun u =>
        match mulMod ctx g u with
        | some 1 => checkBezout ctx bits chain rest
        | _ => false
def unpackInits (ctx : Ctx) (bits : Nat) : List (Nat × Nat) → Option (List (Nat × Nat))
  | [] => some []
  | (e, pk) :: rest =>
    match unpackInits ctx bits rest with
    | none => none
    | some rest' =>
      if e == 1 && pk == 0 then
        match powMod ctx B ctx.p with
        | none => none
        | some xp => some ((1, xp) :: rest')
      else some ((e, unpackPoly bits 10 ctx.d pk) :: rest')
def checkOuts (ctx : Ctx) (bits : Nat) (chain : List (Nat × Nat)) : List (Nat × Nat × Nat) → Bool
  | [] => true
  | (e, idx, pk) :: rest =>
    if e == 1 && pk == 0 then checkOuts ctx bits chain rest
    else
      match listAt chain idx with
      | some (e', y) =>
        if e' == e && y == unpackPoly bits 10 ctx.d pk then checkOuts ctx bits chain rest else false
      | none => false
def mkCtx (n p inv : Nat) : Option Ctx :=
  if !(2 < n && n <= 302 && n < p && p <= (n - 1) * (2 * n - 1) && p < 16384) then none
  else if !isPrimeCheck p then none
  else
    let d := n - 1
    match buildFOuter n p inv 20 0 1 1 0 with
    | (jFin, cFin, _, F) =>
      if jFin != n || (cFin * inv) % p != 1 then none
      else
        force (H / p) fun mu =>
        force (mkOnes (d + 1)) fun onesD1 =>
        force (Nat.land (buildG d p mu F) (16383 * onesD1)) fun G =>
        force (mkOnes d) fun onesD =>
        force ((H - 1) * onesD) fun mask64D =>
        force (mkOnes (2 * d + 1)) fun ones2D1 =>
        force ((H - 1) * ones2D1) fun mask64_2D1 =>
        force ((2 * d * p * p) * ones2D1) fun pad2D1 =>
        force ((H - p) * onesD) fun hpOnesD =>
        force ((H - p) * ones2D1) fun hpOnes2D1 =>
        force ((1 <<< (128 * d)) - 1) fun maskD =>
        some { d, p, mu, shD := 128 * d, maskD, mask64D, onesD, hpOnesD,
               mask64_2D1, ones2D1, hpOnes2D1, pad2D1, F, G }
def vc (n p inv bits : Nat) (steps : List (Nat × Nat))
    (checks : List (Nat × Nat × Nat)) : Bool :=
  if !checkPrimeFactors (n - 1) (checks.map Prod.fst) then false
  else
    match mkCtx n p inv with
    | none => false
    | some ctx =>
      match powMod ctx B p with
      | none => false
      | some xp =>
        match runChain ctx steps [(1, xp)] with
        | none => false
        | some chain =>
          match chain with
          | (ed, hd) :: _ =>
            if ed != ctx.d || hd != B then false
            else checkBezout ctx bits chain checks
          | [] => false
def vf (n p inv bits : Nat) (steps : List (Nat × Nat))
    (checks : List (Nat × Nat × Nat)) (outs : List (Nat × Nat × Nat)) : Bool :=
  match mkCtx n p inv with
  | none => false
  | some ctx =>
    match powMod ctx B p with
    | none => false
    | some xp =>
      match runChain ctx steps [(1, xp)] with
      | none => false
      | some chain =>
        if checkBezout ctx bits chain checks then checkOuts ctx bits chain outs else false
def vm (n p inv bits : Nat) (inits : List (Nat × Nat)) (steps : List (Nat × Nat))
    (checks : List (Nat × Nat × Nat)) (outs : List (Nat × Nat × Nat)) : Bool :=
  match mkCtx n p inv with
  | none => false
  | some ctx =>
    match unpackInits ctx bits inits with
    | none => false
    | some initChain =>
      match runChain ctx steps initChain with
      | none => false
      | some chain =>
        if checkBezout ctx bits chain checks then checkOuts ctx bits chain outs else false
def vl (n p inv bits : Nat) (prevQs : List Nat) (inits : List (Nat × Nat))
    (steps : List (Nat × Nat)) (checks : List (Nat × Nat × Nat)) : Bool :=
  if !checkPrimeFactors (n - 1) (prevQs ++ checks.map Prod.fst) then false
  else
    match mkCtx n p inv with
    | none => false
    | some ctx =>
      match unpackInits ctx bits inits with
      | none => false
      | some initChain =>
        match runChain ctx steps initChain with
        | none => false
        | some chain =>
          match chain with
          | (ed, hd) :: _ =>
            if ed != ctx.d || hd != B then false
            else checkBezout ctx bits chain checks
          | [] => false
def c3 : R (vc 3 7 6 3 [(0,0)] [(2,1,0x14)]) := ⟨by decide +kernel⟩
def c4 : R (vc 4 7 5 3 [(0,0),(1,0)] [(3,2,0x19e)]) := cp c3 (by decide +kernel)
def c5 : R (vc 5 13 9 4 [(0,0),(0,0)] [(2,1,0x53c4)]) := cp c4 (by decide +kernel)
def c6 : R (vc 6 41 25 6 [(0,0),(0,0),(0,2)] [(5,3,0x1d460a25)]) := cp c5 (by decide +kernel)
def c7 : R (vc 7 13 3 4 [(0,0),(0,1),(0,0)] [(2,1,0xc1a1b7),(3,2,0x530a88)]) := cp c6 (by decide +kernel)
def c8 : R (vc 8 31 14 5 [(0,0),(1,0),(0,0),(0,3)] [(7,4,0x40c734c81)]) := cp c7 (by decide +kernel)
def c9 : R (vc 9 29 10 5 [(0,0),(0,0),(0,0)] [(2,1,0x4ba1c7e216)]) := cp c8 (by decide +kernel)
def c10 : R (vc 10 31 16 5 [(0,0),(1,0),(0,0),(1,0)] [(3,2,0x1888b4b01bb5)]) := cp c9 (by decide +kernel)
def c11 : R (vc 11 37 7 6 [(0,0),(0,1),(1,0),(0,0)] [(2,1,0x1646e35da5d34d3),(5,3,0x2cd2cf78918164d)]) := cp c10 (by decide +kernel)
def c12 : R (vc 12 23 2 5 [(0,0),(0,0),(0,2),(0,0),(0,4)] [(11,5,0x3a6fa9e815d6b6)]) := cp c11 (by decide +kernel)
def c13 : R (vc 13 97 79 7 [(0,0),(0,0),(0,1),(0,0)] [(2,1,0x9cb51dd84659c20cde347),(3,2,0x54bc65f7aeeb3e231acc4)]) := cp c12 (by decide +kernel)
def c14 : R (vc 14 331 156 9 [(0,0),(1,0),(0,0),(0,0),(0,4)] [(13,5,0x10d289a98c560f8090a3f608c012f6)]) := cp c13 (by decide +kernel)
def c15 : R (vc 15 53 1 6 [(0,0),(0,1),(0,0),(0,3),(0,0)] [(2,1,0x4186925a28d26576a53dd),(7,4,0x16972041e623691934cd1)]) := cp c14 (by decide +kernel)
def c16 : R (vc 16 101 4 7 [(0,0),(1,0),(0,1),(0,0),(1,0)] [(3,2,0xc1b46445120f1e8ec0a84ece48),(5,3,0x1094cc9b6d4d4800c740186e70e)]) := cp c15 (by decide +kernel)
def c17 : R (vc 17 47 41 6 [(0,0),(0,0),(0,0),(0,0)] [(2,1,0x44f5aa543a086c38eb6883d0)]) := cp c16 (by decide +kernel)
def c18 : R (vc 18 89 59 7 [(0,0),(0,0),(0,0),(0,0),(0,4)] [(17,5,0x2d6691b9b0e2da99ac66ac8a0107a2)]) := cp c17 (by decide +kernel)
def c19 : R (vc 19 43 10 6 [(0,0),(1,0),(0,0),(0,1),(0,0)] [(2,1,0x51a320a1b94769544d9418dd142),(3,2,0x5e73ce5e33c66134cc1aa7185e5)]) := cp c18 (by decide +kernel)
def c20 : R (vc 20 199 82 8 [(0,0),(0,0),(0,0),(0,3),(0,0),(0,5)] [(19,6,0x8358398c683295348bc3adb157582d4d92a740)]) := cp c19 (by decide +kernel)
def c21 : R (vc 21 53 25 6 [(0,0),(0,0),(0,2),(0,0),(0,0)] [(2,1,0x5c96eb1738173e026d208c1f76c38a),(5,3,0x6c7392755c9dcafc5e3d76d955d371)]) := cp c20 (by decide +kernel)
def c22 : R (vc 22 43 41 6 [(0,0),(1,0),(0,2),(1,0),(0,0),(1,0)] [(3,2,0x2a9978440de6423cd31b15e5da45e261),(7,4,0x284017e5a2a92008b80605394b0400a4)]) := cp c21 (by decide +kernel)
def c23 : R (vc 23 47 46 6 [(0,0),(0,1),(1,0),(0,0),(0,4),(0,0)] [(2,1,0x14865c65fb8342766764716149a28022c),(11,5,0x89074815545d0686eab4265a21da6b21c)]) := cp c22 (by decide +kernel)
def c24 : R (vc 24 107 64 7 [(0,0),(0,0),(0,2),(0,0),(0,4),(0,0),(0,6)] [(23,7,0x1804d863084a0a30570440ad41e091202d8153154)]) := cp c23 (by decide +kernel)
def c25 : R (vc 25 83 33 7 [(0,0),(0,0),(0,0),(0,1),(0,0)] [(2,1,0xa2a812e8e1a4d13cb9439643d6195c3959f383a104),(3,2,0x5ce64a20a80e073c7631764b1337a024fae30a8891)]) := cp c24 (by decide +kernel)
def c26 : R (vc 26 61 46 6 [(0,0),(0,0),(0,2),(0,3),(0,0),(0,0),(0,6)] [(5,4,0x3cd2265b32de38d552db779f72433fa343391)]) := cp c25 (by decide +kernel)
def c27 : R (vc 27 149 97 8 [(0,0),(0,1),(0,0),(0,0),(0,4),(0,0)] [(2,1,0x711d5455178c5806454536485e7e8e20879320244c0c0d596a90),(13,5,0x26e61872705607587601052161a7b847e8f7274027d803b288f)]) := cp c26 (by decide +kernel)
def c28 : R (vc 28 37 10 6 [(0,0),(0,0),(0,0),(0,3),(0,0),(1,0)] [(3,2,0x11237170158432e23cf10600d6c67643d42d4292)]) := cp c27 (by decide +kernel)
def c29 : R (vc 29 353 230 9 [(0,0),(0,0),(1,2),(1,0),(0,0),(0,0)] [(2,1,0x10414a0647dc5ebcfd5d9ae480e230259edf769b554251ec519ac120bb87724),(7,4,0xd50049126953c4252a087c207021184ad441cbcdb23aa780154936517c28e5)]) := cp c28 (by decide +kernel)
def c30 : R (vc 30 127 12 7 [(0,0),(1,0),(0,0),(0,3),(0,0),(0,0),(0,6)] [(29,7,0x33fd5a1b392b3e62681eccdaa4566e641c3508e99310846e925)]) := cp c29 (by decide +kernel)
def c31 : R (vc 31 113 23 7 [(0,0),(1,0),(0,0),(1,2),(0,0),(0,1),(0,0)] [(2,1,0x2cb16f96be714a0a10218a1289c8063d5b827b71d02e0b525b4e9),(3,2,0x18870d52a868d9ea140506ba8814e82ab85d7097b602022e28baf),(5,4,0x374ad850ca358ff7698eb6b13e09080092363c78c1722e1bc2ddc)]) := cp c30 (by decide +kernel)
def c32 : R (vc 32 199 126 8 [(0,0),(1,0),(0,0),(0,3),(0,0),(0,5),(0,0),(0,7)] [(31,8,0xb9573c0128719582b68c7c4ca9860c640a5a5325c2b35b78be1a581229aab6)]) := cp c31 (by decide +kernel)
def c33 : R (vc 33 173 31 8 [(0,0),(0,0),(0,0),(0,0),(0,0)] [(2,1,0x5293520953954a243c2a3d2d0e1e7d8d7215554603615f5d37527805508b8159)]) := cp c32 (by decide +kernel)
def c34 : R (vc 34 107 76 7 [(0,0),(1,0),(0,1),(0,0),(0,4),(0,0),(1,0)] [(3,2,0x320f734121c8e8865f0a4bb4c6c1b3d25ccadbe423b3834348caf15632),(11,5,0x322279fbc5918de582b0e68a069553438973828d1c354292f828c580b3)]) := cp c33 (by decide +kernel)
def c35 : R (vc 35 67 21 7 [(0,0),(0,0),(0,0),(0,0),(0,4),(0,0)] [(2,1,0x33a7c4909700d5d0f4c5212684a572f40b9c917634099823c1084831b89),(17,5,0x1fa70e7cdb256a891e2ab9422429501e522caa914f8b8b84c570154acda6)]) := cp c34 (by decide +kernel)
def c36 : R (vc 36 401 176 9 [(0,0),(0,0),(0,2),(0,2),(1,1),(1,0),(0,0),(0,7)] [(5,4,0x3b511392e010790c09b44f64e39491df7f48ca2bc8ec55b428a9be2652d66ab455460e17e364d24),(7,5,0x47cdd4382520aa883787c705d463d95c17280616f2676c85811633150c7833da6a0177624c4df72)]) := cp c35 (by decide +kernel)
def c37 : R (vc 37 349 234 9 [(0,0),(1,0),(0,0),(0,0),(0,1),(0,0)] [(2,1,0xea36866922d421a8f02285d013493f18d573b21426937d1861cda531449f532400a3c9f5e8cdf8da),(3,2,0xf0e058095783cd64b34bd44c1ea12814b0f9803e5ecd389da3a92224cdaaf48bd60a819001fd4106)]) := cp c36 (by decide +kernel)
def c38 : R (vc 38 101 44 7 [(0,0),(0,0),(0,0),(0,3),(0,0),(0,0),(0,6)] [(37,7,0x1f8b8845b57903c7b416cb9b61c43b02566ab778af4d68e5b09bf5841f1f3b239)]) := cp c37 (by decide +kernel)
def c39 : R (vc 39 347 285 9 [(0,0),(0,0),(0,0),(0,3),(0,0),(0,5),(0,0)] [(2,1,0x2891548ca804a2d26c14c2710b086da7b430e52caa978bb4871bf4b81d0513a741c7822070c623306740c),(19,6,0x39324a2012244972a51308ad21882231655c723a6239c310d142b5b02083b00ae786ecf0d25359d408ecc)]) := cp c38 (by decide +kernel)
def c40 : R (vc 40 47 32 6 [(0,0),(1,0),(0,0),(0,0),(0,4),(0,0),(1,0)] [(3,2,0x2075fac07d10ad5110111662449a319419401524d4a90a01eaac36dc3ca),(13,5,0x1ba6b7e58433165ec8a9997355819b970daa0f7a5b6c2a5a4e98680a898)]) := cp c39 (by decide +kernel)
def c41 : R (vc 41 79 25 7 [(0,0),(0,0),(0,0),(0,2),(0,0),(0,0)] [(2,1,0x42b440872712131b1453074466bd22ad715800da9b0aa95a508b1248549e5af9d11bc5),(5,3,0x386ddb66310a854e421a816ac4431ef804186bc90b33085960eca1bf844090020e5c9f)]) := cp c40 (by decide +kernel)
def c42 : R (vc 42 89 19 7 [(0,0),(0,0),(0,2),(0,0),(0,0),(0,0),(0,6)] [(41,7,0x561c4ab270028e5212328ba0028402007409b0c30d9f34da2349314fce7ec48cfaaf1a23)]) := cp c41 (by decide +kernel)
def c43 : R (vc 43 83 29 7 [(0,0),(1,0),(0,0),(0,3),(0,0),(0,1),(0,0)] [(2,1,0x8950441c074ae1785749150d50f872f32a663e74bd5456f009366ed04b43ac682a0635708),(3,2,0x2792a205c0046bd42c704ce420ed91436310d14210d587645a11752b40302af20a518ba42d),(7,4,0x8079729c4f84fe83e5b39e9d0480aa69efcd460aa0e8e7901fb98748332420d0989d062b8)]) := cp c42 (by decide +kernel)
def c44 : R (vc 44 241 173 8 [(0,0),(0,0),(0,2),(0,0),(0,0),(0,5),(0,0),(0,7)] [(43,8,0x420a4514524fc40fe64c2ba94db088e55e656a560ac0160e6bb06114af7c44c39d6da38f4476735d67c1d3)]) := cp c43 (by decide +kernel)
def c45 : R (vc 45 139 121 8 [(0,0),(0,0),(0,2),(0,0),(0,4),(0,0),(0,0)] [(2,1,0x18037a5871217841358469695f505000025a4e4957095d5d53710b52310c493280194a4b6f61708a30178250),(11,5,0x27179333571425706772f5c293b3f6f0380730f4c4b0e0b0054795c36270842874a7f756109536b4e0f5918)]) := cp c44 (by decide +kernel)
def c46 : R (vc 46 641 251 10 [(0,0),(0,0),(0,0),(0,3),(2,3),(1,0),(0,0),(1,0)] [(3,2,0x1f02b8f870cbb84948818f80458985c4f8fc9d4791908e5e0fe668d03a2565e725660ecad655790a1f063dd4594d98d4e32ee7d5893598d0e),(5,4,0x815a4237ee00948529c8b3814511d1d6905a90f0a099207744c364da9755ed865dd85520810ac16969274d0801157922a5551f31e0268957)]) := cp c45 (by decide +kernel)
def c47 : R (vc 47 673 576 10 [(0,0),(0,1),(1,0),(0,0),(0,4),(0,0),(0,6),(0,0)] [(2,1,0x1e15694a4b2b41b92d5797549a5d559a40d6a9a99b0462c9f0974e81c93835dbd9f09f80c7f1d4608755b0e4ae3ace45084144a1772e765f1f5),(23,7,0x3840c7bcfe1d4cb71e01694611720f2fa099c24a6b0ff61cc80d4344854b130313bded93df72798675d6a5653331a0b3f67013d9a65a42369b6)]) := cp c46 (by decide +kernel)
def c48 : R (vc 48 103 92 7 [(0,0),(0,0),(0,2),(0,0),(0,4),(0,0),(0,6),(0,0),(0,8)] [(47,9,0xdc53cbeae2657150954b6309622aca7c05f11e319c0a94937362165773036b4ef0963b41e6122182dc)]) := cp c47 (by decide +kernel)
def c49 : R (vc 49 491 388 9 [(0,0),(0,0),(0,0),(0,0),(0,1),(0,0)] [(2,1,0xd3865aacfee6910dcccd73272a6b28aa0ccc426a648c1a6152b20ec03ac33e85a715c628dea36a6aa8fbb6a431109d2ce81c8d0c6ad8),(3,2,0x5fd3f78e38ae946b1902239b761bb01518b925ab37da7f2185d3cb52dd1e66c6e81c6d845f33eec088e354ea447679c8c9e90ca2675b)]) := cp c48 (by decide +kernel)
def c50 : R (vc 50 179 10 8 [(0,0),(1,0),(0,0),(0,3),(1,1),(0,0),(0,0),(0,7)] [(7,4,0x5669ae9f977a6d7a42219591427b7fa70855910b764e813267a40a3c9a0850775d297c3384b08d75229804756a7066753a)]) := cp c49 (by decide +kernel)
def c51 : R (vc 51 383 51 9 [(0,0),(0,0),(0,2),(0,0),(0,1),(1,0),(0,0)] [(2,1,0x103344e131220c174c61a8b05a55074b2993514915c99958129b3cd80e6b92386a5fba46204953fccc909e5c25106dc8c4050d7d5388a654d),(5,3,0x11253a00dc517a3cb06d7617ca3df0fc6b49ecf257b8589a752fcb1b1368c2854e209b2dcf7371151548683851ede5d7515cc4276d9a8e088)]) := cp c50 (by decide +kernel)
def c52 : R (vc 52 293 213 9 [(0,0),(1,0),(0,2),(0,0),(0,0),(0,5),(0,0),(1,0)] [(3,2,0x2d83a4e4a07a3f1b13854a03a02b1d9cbc2b824060d76a6ccc0e870745c57574699ad66b83202a21780c26a120acd8aaf08b454d16913a5b209),(17,6,0x4d0e10781448e2e263143a43618c0369f790f8192467038984260b1934854b0d5e45e5624d5c337bc6808124e34c08e37222cea76502dc62cd)]) := cp c51 (by decide +kernel)
def c53 : R (vc 53 61 38 6 [(0,0),(0,0),(0,1),(0,0),(0,4),(0,0),(0,0)] [(2,1,0x80c0dcbe50c410308647275089fd118f3b22e7899b4a5ced9225114ab4e7196defb4d11ee3243a),(13,5,0x8322ba61a8257a01bcd1831950481872c2f98b118c79a0d3ea8cbec57288f45b27a6a7491d4ec)]) := cp c52 (by decide +kernel)
def c54 : R (vc 54 439 109 9 [(0,0),(1,0),(0,0),(0,0),(0,4),(0,0),(0,0),(0,7)] [(53,8,0x138323d161725314c4027062f54b5c1a5ee62a0525dc89079baa0c71c15065257f93904b6922ae2cce978e3b86a8c5cdf88d2ad43f10833319ac4723)]) := cp c53 (by decide +kernel)
def c55 : R (vc 55 397 188 9 [(0,0),(0,0),(0,0),(0,3),(0,0),(0,1),(0,0)] [(2,1,0x19a54458b85c2464d7af8950b3e56f889251ef878072319b0eafabae49d73d9876ce3eb9ebeec9b20ca125622eae4b782585b8f8b337cc353b43727458),(3,2,0x21d14384b0be76a59c1f304772604901410f5f58a65c995d46bb151f05542c76bee89f20862a76449a8ee311c1c7430a894dd71ab55aa8e87119aa8477)]) := cp c54 (by decide +kernel)
def c56 : R (vc 56 547 195 10 [(0,0),(0,0),(0,2),(0,3),(1,0),(0,2),(1,0),(0,0),(0,8)] [(5,4,0xf69211865c17c8f840a027b06351dc861c6e7e40f45c18198ed7c45004c834b5bf6b8c1405c1211cf7f5ab040874bc7725c664fd9d5e5c67fa17401e716062888866921a),(11,6,0x1147b11b5f5e759e12114c21a5aa6221834cdc55dad5587d074174921e1f89b28d7636a153ca1a0d1935c10644d9925d00094ce87848356125f555401c11052d5656b4503e)]) := cp c55 (by decide +kernel)
def c57 : R (vc 57 79 37 7 [(0,0),(0,0),(0,0),(1,2),(1,0),(0,0),(0,0)] [(2,1,0x27248b63c68fb70eadebc9b1a62e0d2d7302c9c41e843810a52bd38b5b144aa240a2cd3cda69e9858d2b4c19f2c90bdcad),(7,4,0x8c30a380a60e8b427da18591e28f8839e3c94150414b118097480d9f6cd123736a572d1cb63b01055015563df1368eca8a)]) := cp c56 (by decide +kernel)
def c58 : R (vc 58 1301 1215 11 [(0,0),(1,0),(0,0),(1,0),(0,0),(0,5),(0,0),(1,0)] [(3,2,0x2697201a131b9f27a05e10be61af189c424946c6b5e09d08c04c85242b63e2ac084b57f41122b9337132257b87790ca0a3fa411f0d59429fd82e744d31518811fd462157ca7e57940242420061b57),(19,6,0x4131c8db8b249f7404987b0ff63c9ca7a00a542e8d88be6522c6d3e028948b81a430b360c606fc169a881942a025d03492c9e83d27c14c92e840f7245d00136ec1eb1c347ad31243a024036244b3b)]) := cp c57 (by decide +kernel)
def c59 : R (vc 59 379 342 9 [(0,0),(0,1),(0,0),(0,3),(0,0),(0,0),(0,6),(0,0)] [(2,1,0x1300040bf570db22cb8c887663c9e06069dd4cf132e2ccee8b49a5c6c2c054b25eed62d95370aab2f20c529b29a833e91a996ac9422d4527423daa947340d746f12),(29,7,0x2df2a8758d81038e5dece9a8690d793403b65566a8313190deadc2d3125b7dcec4e783c6818b8b3d5546846aad8a8c11c896f2459e562a0fbb3d91a82c14405bb5a)]) := cp c58 (by decide +kernel)
def c60 : R (vc 60 277 113 9 [(0,0),(1,0),(0,0),(0,3),(0,0),(0,0),(0,6),(0,0),(0,8)] [(59,9,0x30d2477482709ed7279d4d28f3fbe42ab13d96d72d50f44ccaeb2895836f78222cc2e8238edf8303488108d35f3f466bf6a881e23a391519e2473a74bcb13b235a2f5)]) := cp c59 (by decide +kernel)
def c61 : R (vc 61 109 12 7 [(0,0),(1,0),(0,0),(0,0),(1,3),(1,0),(2,4),(0,0),(0,0)] [(2,1,0x9db181ba3206ba0e7e89640045560ca265d260d953c77188341a139565aa25e2675bec26d17128ecedc612aa9b7cd1dee68eadda6),(3,3,0x849440978f0048ba2e8b90f568d2c02c203582469ba24e64d8f15d9d2b1c4ce1c189de866246aa30e842589efbeab9b1456416ab3),(5,5,0xd80c251cad5b573835117b211c0617d01c4a850ab4a4421a858b21929a62da8581f3230d93224173349944b4329b7e388c146cdd)]) := cp c60 (by decide +kernel)
def c62 : R (vc 62 241 229 8 [(0,0),(1,0),(0,0),(0,3),(0,0),(0,5),(0,0),(0,0),(0,8)] [(61,9,0xdf9032570adca138d90c2e0e5a9a077e3aa5781623213d90988dbfd0cf1838a9396117536b323a5a2e24c5a3bc229c05bf52e03845afd67619822562c2)]) := cp c61 (by decide +kernel)
def c63 : R (vc 63 389 268 9 [(0,0),(0,1),(0,0),(0,3),(0,0),(0,5),(0,0),(0,7),(0,0)] [(2,1,0xdd1296334ea084c34216cbb19cd2062a9c99d538248e408312a5c89e298f0eca50f14d611c63140842a66719dc4e736be0c3cba56802ae443183dad02b031a6c4f9609e80d5),(31,8,0x1b8d1bb1b1a95772d6a7c863ac31af232b0e60ec86c04a0a6263b31c7064130647840a1fd7e1c58b90f01d9ed469e666138708e5574b0c02813a56e75e79914bf3882236b688)]) := cp c62 (by decide +kernel)
def c64 : R (vc 64 79 46 7 [(0,0),(0,0),(0,0),(0,3),(1,2),(1,0),(0,0),(1,0)] [(3,2,0x2df315841c2e7ae04a57c68e130a5cb16106c7bd8066501781d921030068016960013c5628e58f57b83c3e18518098441720a9d4e05fbf),(7,4,0xec600863842f0adcd423098692204980d546c140165a71c2129c296000bac193629d2a55f254f296aa4c418c707102294c9083d7015e0a)]) := cp c63 (by decide +kernel)
def c65 : R (vc 65 439 416 9 [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)] [(2,1,0x1e0443c0c914be7200225bcb890069f8d16f19607390ca65b2dcdf35e7a0c4cd80a55d1d5667cfa255d035a95473250412e09c21c4a504ebd12f8969d12f429086df5943e86ad809)]) := cp c64 (by decide +kernel)
def c66 : R (vc 66 457 357 9 [(0,0),(0,0),(0,2),(1,1),(1,0),(1,1),(0,0),(0,0),(0,8)] [(5,4,0x161d2532bd4d9768f4f180ab99a482146f81c3d6349cfc743957d1aff8767dc85826592b9718bbf6f9bb77339fbae5a5f46b1a6443a083090d8dce6399e2ed18478c488894b8da4fcfb),(13,6,0x1157f6dee93d7408ca2640a60dcc2944ae262ca089b4297d3cba03f9877650d4dfc657314a65f4909001c5ddb29000f64cd580899c472a6360da136421259ddb3acee95d6666a3f3e8e)]) := cp c65 (by decide +kernel)
def c67 : R (vc 67 1277 38 11 [(0,0),(1,0),(0,0),(1,2),(1,0),(0,0),(0,1),(0,0)] [(2,1,0x3100099091e6031c6d6d5ce49e445a549051666e3001ba1a23923b433cfb71505d452b38f023a401bb4faac429a6e220d06748322a2f2c6987d58669d64373765309c182f921044369676709f83981137eff1520c80eef9ca7158),(3,2,0xf5a1b0442b58e27f5267066e49b9508bd7c30b16c8952499c20f101aa4c430b09de301110ac8590c852c6ad1a296471a4b0dd4bb5f08a91e8659ee4796837f72b2a9c236e07ec4ccd32600e5003ece581437a71ce588210103230),(11,5,0x1b41ec52a35c3b8ce7d2944a42d35f0540f12c128ce9d52b4070c69c1245520c798963f26eaeea544d137c1d5e30e4390694edb5a32d10518a4b8287187d1fe6870984b4442f6db87ab67388759cb89893e0915aa22332334f5cc2)]) := cp c66 (by decide +kernel)
def c68 : R (vc 68 211 105 8 [(0,0),(0,0),(0,0),(0,0),(0,0),(0,5),(0,0),(0,7)] [(67,8,0x1f8b99ad0167b37ca7c066bdcf9970a3c21e2a28003bbc9ba2c85b4bb662b9ad3f2d4b8f66b234b1a3929b3f3b32189960633966adc36a89499f9514930b891954c0bf)]) := cp c67 (by decide +kernel)
def c69 : R (vc 69 457 248 9 [(0,0),(0,0),(0,0),(0,0),(0,4),(0,0),(0,0)] [(2,1,0x7acc628c7312a28fdc2cac8b220815b6ceae3353399c8ab989ce3b6b747b39048a1387f8424a74a38607cff9b51be0f6afdd3c6791c932e6aaa8601f29e041067efb0f25ce052e011a214514),(17,5,0xcbcfdc4ebd304d71a80d6ce6909d12085648d8ebac7c58f502a0a9e042ae00a1645dc6c544a6e55a5dc174905546e8ed04eb74e03394a74ab8227a5b82dea5526746b8fb03e2f746dd1d8c1b3)]) := cp c68 (by decide +kernel)
def c70 : R (vc 70 631 95 10 [(0,0),(1,0),(0,1),(0,0),(0,4),(0,0),(0,6),(0,0),(1,0)] [(3,2,0xfc8ccc76c2026a254636447ba172c0ba4266c499873f8a65b5e08588169e22771e35d44b32959668cf2e5a41c8a8264305c5729d0bc6e0d15f97d2fc91702282790283918344f424a7253955840268fc6e4d83f0cd80),(23,7,0x38980bf948f36b99c96cdf21ce2136046ad3d6e1848a41074d243f90184d9922cca7ec3e431f57985c990f56f9cc53dcf1021655e45584cb69def39e3585e3e14553380461391e8e56f3d22c2613c8485088e0c141f1)]) := cp c69 (by decide +kernel)
def c71 : R (vc 71 149 8 8 [(0,0),(0,0),(0,2),(0,0),(0,2),(4,5),(1,0),(0,0),(0,8),(0,0)] [(2,1,0x6661222a746c2266488a03738505553340678a358d5b6522498f0f5b925e182e112939851e077b7d5874761f60815526756e7d925d88147d584655293a89868e466587731d7d),(5,5,0x2b673d4e516b72603a0c518e8c5569446c69094c6013734a7c499469265c044486810a1904050f368b38260469578907018d6460573b541971452b1a16146427380261801763),(7,6,0x303f8637555b3f73400f1b3c0d0c63386f1c2b81426d932947944a5794425d440e33653f704b456f563f3a7a4b8c58046d8b4620062f4d0d55569336072b173f70455e8e3a65)]) := cp c70 (by decide +kernel)
def c72 : R (vc 72 773 63 10 [(0,0),(0,0),(0,0),(0,0),(0,4),(0,0),(0,6),(0,0),(0,8)] [(71,9,0xa752aae1d8a5b5d2f7a07e0cab451562392df2dca24a8f1091c3a7a5c620c4b919eaf02114ee335111762491b5aa74eb83fca9b101eb55c755a5c46a6f282499713a504b45bd0874d9e7300c59a463e59f7e701a028aa2420)]) := cp c71 (by decide +kernel)
def c73 : R (vc 73 613 500 10 [(0,0),(1,0),(0,0),(0,0),(0,0),(0,1),(0,0)] [(2,1,0x7a465898fe15c7541d2d2b50679cce0b47b7ec5a3e1ee8249350e25670b9460f59108323804716337b0e50d2548f5780694e19c9d1dd5d8341a6bd2a598c17456b2b01c1105894589874f27891d3b54e026407010d8a1036cd74),(3,2,0x26c392040191d979798298936245002bc5151dba1a915790500a4b554a3a41d9d30618181010a44341e226f2425a5403bc8656d5475d639123143dab1f63e5d57b5389e169c8671f4452618f59a2e81833c7b761d33054183232)]) := cp c72 (by decide +kernel)
def c74 : R (vc 74 593 125 10 [(0,0),(0,0),(0,0),(0,3),(0,0),(0,0),(0,0),(0,7)] [(73,8,0x56808d97be1e5e8d05798b3a5e63d007305811061b12534405be888d280186198b359e2169e46005de390114e053038d21dda20e5103603e7f99b775df1dcc10458f37a2b44617611ae1b8b01a021651a051856679ba4b52f7d838)]) := cp c73 (by decide +kernel)
def c75 : R (vc 75 577 264 10 [(0,0),(0,0),(0,0),(0,3),(0,0),(0,0),(0,6),(0,0)] [(2,1,0xfe2e4b98c0619b5b44d8bc6d7d0081c5bc2697209e1b318b842c97681742fd07129b138c5c6c17d454b45358b1c23571d1c64c5f57855151f37bd7a1002087dbd345cf17cfa13c81790c1894978a1a5698348a81f2ba2e6123d6e01b),(37,7,0x4aa1b1de1347cbd3a1a60106a7f55e7e18e465512423d7290d8557f3c8525f43d371ce4a5a6251d74d5824b9dc53db275d1f16a1b26e3d0240d560046f414720e50a52d8d4140a0b83f5e97758f22238271850d86a62a0f6a56e10800)]) := cp c74 (by decide +kernel)
def c76 : R (vc 76 149 140 8 [(0,0),(1,0),(0,0),(0,3),(0,0),(0,5),(2,4),(1,0),(0,0),(1,0)] [(3,2,0x526a8f8b413b591d1214232e1b49130474163a348e33411e484b4c42782f922033276a8d0c0c29273a2f116f44495606214c4b7a350c186c5229350a4516303b0058925e355335476a7e38),(5,4,0x77c894c458f702f448d2a42500d2f8e4818017617156d4b84657c7010942e146589480c7a218004884c5b037e44445e394a1e7b3f1f8889828c405f222c930a1d1655714a0a016410903c)]) := cp c75 (by decide +kernel)
def c77 : R (vc 77 307 17 9 [(0,0),(0,0),(0,2),(1,0),(0,0),(0,5),(0,0),(0,0)] [(2,1,0x793684ebe4e8fd390c5ab04f31a0b2a4f515460416c6e67b1028e107c542cc783a9cc227983751f1a23bf00a16213dc82807695026417e4487082643b9826842bd166584027de1083d479a51634064f8cb2a0f138f8),(19,6,0x4bac80e95030842ee918104b23b05c890a3569ad5a28a0c0a4f0731927829034b9a0160c808aca61365bde5a1f621dcff1b08bdcba5f2237d4a26689d537300ac7a1ead5543e64f078a38b250843ecae0e838e82c19)]) := cp c76 (by decide +kernel)
def c78 : R (vc 78 83 59 7 [(0,0),(1,0),(0,0),(0,3),(2,4),(1,0),(1,1),(1,0),(0,0),(0,0),(0,10)] [(7,5,0x96e2c6b8221e6371eac4896ed8ab2069a22581311d18468640801a5337e4c7b334bc0c7a225a202cf612f432e8cd114491b184611e891ccc33e6d33282a5c122034901),(11,7,0x116d0164e641150d7af5b2229497c808117a210e54382132540553030e1e3e3a75ce5a366cc8493086005021418427e0ceb75aac52446ec1b072a9aa9208240d2276891)]) := cp c77 (by decide +kernel)
def c79 : R (vc 79 773 376 10 [(0,0),(1,0),(0,0),(0,3),(1,0),(0,0),(0,1),(0,0)] [(2,1,0x6d943bf1f0c0d1068a1b59d2923db2709a8954c73729690d66596ae621753d1dc16ea6a6d815216b5d1ac26011112224e2652bd5600e109bc72a8e8828c021917e756f1540bb29f034a6dfa313cb243c35166a9e552757d02ca36e1d71dc3c38d33),(3,2,0x1f28c6845a1b4505541a1e84c194ab3ae718ae3b3d1d857e8c98a7a70ed95026c8386e4de11561860c08b004f70b5013564e9b9b4a0a8b70401a4d57aa460588a17b2f59a2cdb3109b9d866f1717eece4613b970e23169d446223955160aaa011e8),(13,5,0xda1a0be3a876c9bd58a9f8c015aa9924fb174f4846c8821540b2fd8eab048488334f93a5feaf9338758cbfab0afde10e48aa42bdab0db646131d18b24d2599289be9c92055a87c694f1df07a360a555128122788b38c621127f789fe88b04bdefc)]) := cp c78 (by decide +kernel)
def c80 : R (vc 80 131 3 8 [(0,0),(0,0),(0,0),(0,3),(0,0),(0,5),(0,0),(0,7),(0,0),(0,9)] [(79,10,0x67193d10123f504e165b557e707f420716626a71733d001c154d09183c2c734207570a642d4e7f29575d552b2d5960561d5101097e720b054b7c006874143f300c5d191d094260051b783f1b086039)]) := cp c79 (by decide +kernel)
def c81 : R (vc 81 113 59 7 [(0,0),(0,0),(0,0),(0,0),(0,2),(0,0),(0,0)] [(2,1,0x68982055d905869416e0765b4101d11a1ee9a189d1b89e26543ab6ab2c79184544a68d4edb00900a1470702849928209c5816aa9d2509484df1234c79b0cd0b426b302486ee0),(5,3,0x2a6a761218470405b621d2f8549a831ea9c43952d370425597d2025a9b5e24395236a052152a0a44182b15566a766f31dbbba04b571b0a4d2ae9165356cec86676607462f81a)]) := cp c80 (by decide +kernel)
def c82 : R (vc 82 859 283 10 [(0,0),(1,0),(0,0),(0,0),(0,4),(0,0),(0,6),(0,0),(1,0)] [(3,2,0x14c51f4e4de033b66e3549ebf2751926b306b828f256cf3a0fd8c5a03904a7254d44bdaa39b155cdd290d0af20dfd4307b7f63480a2d111408518b2c60ea7193c0cd9150325d9b1d62ad4aa4b2b0e7cf244a2050c0246871767798a690ceb5a7d027026119c)]) := cp c81 (by decide +kernel)
def c83 : R (vc 83 97 70 7 [(0,0),(0,1),(1,0),(0,0),(0,0),(0,0),(0,6),(0,0)] [(2,1,0xeb69afa81ea7802b41d8184f88f84438802c0447505bb3934ed30d6e9ad340d4598204c4554497ca2aa43196c487cd5639f512a0a1554405324665ebab82cd95594a08025842988),(41,7,0x223f3170a02a0edbd91e0614da071e3b36bed5c2342f234c3d513b09159d983809b72062a6baa50c2a834492ad7dd5410e2486b83c3bf7b79ed622f1d30695a2c27a9669748e2433)]) := cp c82 (by decide +kernel)
def c84 : R (vc 84 683 505 10 [(0,0),(0,0),(0,2),(0,0),(0,0),(0,0),(0,6),(0,0),(0,8)] [(83,9,0x2162d80d422619bcec4b95f3cea17715e35c098b24b6ec306d5d16b24c6f67057c8a588fc9de2a59662a612a1e987a850f84046a6d3f9fe59948700c5a0974509bc2b1cc5b8d0970694b5ac6179590a3a5d20a7b0960a38dc6342aa08d503b577a76a64728618513)]) := cp c83 (by decide +kernel)
def c85 : R (vc 85 4217 1640 13 [(0,0),(1,0),(0,0),(0,0),(0,3),(0,0),(0,1),(0,0)] [(2,1,0x81212c0f463b73ac1e51bb0d3235e823c900e346db90ac21264b106ada47903a80849f3174eadd0dd3f957bed267a4951dad6e61584bfd04a81ec3e9bbe1ad81ba3a00e8d19c37901d0b9cd16f0867b9b6cf8ecbd16c28c4ce22ca100a8c0b80af3276b10917a82d25dbe51fa0d778248d702064a83540e01d98e820a99b54846cb92850dd9fc86bb),(3,2,0x1c88f111b61a10a9b7e48b088c7f00c307a85854ab2f584aafc109390410989a82c328a544616c65637dce110368201d620ba0e14f8b47564aee53f424e003499e653b67c6a88772fc87296126376a11d81b9e3465bc0aad1dc37e5c2aa8c0b8bd04a895543f63d90fd1871e2a417244b1f1f803765991099278ec37dcb3fd69ac8e3113a1daa4a0e),(7,4,0x71bad45baa0cd2b7aab85c609f106042d0ce78f45283a53e404f8163a01bf4d2d75d36184f2df526f250d8d2203598a6552426a000385450a67e75f6a64ccf811e70b3b3c62441734606c19ec8ec2ae1a54ec6cba57e2415b466b6262b214ee830f16601e4a8406412f938ce5900936aa2a5eb455e277098e07cbca3708e65ec4d977908571618981)]) := cp c84 (by decide +kernel)
def c86 : R (vc 86 151 81 8 [(0,0),(0,0),(0,2),(1,1),(0,0),(0,5),(0,4),(0,0),(0,0),(0,9)] [(5,4,0xb5a63581509685e7e85703224086521072709263940350557894d3242592b788912052203203a7e134b5f1d640b762705568b3164233368715203753a322e524b84366c440178035a46303a781c5f013989432336),(17,7,0x86e4a3f3996023d08580a5a2d3a2c8e210418246453834d107f5115620d5b79095e823a1049908b371b3a78400a077587723a61906a441e8b8f27442b755772834d2d5559540c777c0c58771c5173193e261f8f95)]) := cp c85 (by decide +kernel)
def c87 : R (vc 87 149 133 8 [(0,0),(0,1),(1,0),(0,0),(0,0),(0,5),(0,0),(0,7),(0,0)] [(2,1,0x147f247475694a1b185d1304425f480336871227250c5a1339660d8b147b120d6d3a5f57485773387d32756f476e2b2b001c80838a2b670c346d77488d1a77477584251e4114061d73632d181415366091037e0a6507),(43,8,0x7260711e014534600790787b0635240e198728265e83934a55374b5d0d1c1873883e903a1a90866e8e3a6d81653c8127500c68636d062e4a59274f5c667f7571047957684b570421500b336e5a04903d73428e281a5e)]) := cp c86 (by decide +kernel)
def c88 : R (vc 88 883 71 10 [(0,0),(1,0),(0,2),(1,0),(0,0),(0,0),(0,6),(0,0),(1,0)] [(3,2,0xadb0fcb474d51dbbba0a08dcfb26c9a2c2d9126b8364f31d2a4305bd71b233701c9368db5daa9f9c562cf571d8a964599991b4ee6e64010d1476d489a1cedccc66307cd955adbcaf4d640a20472e1d94b28e61b41c2469e0b04276e2827f03a6cb58ce4864611f5161c0e200),(29,7,0x16236087ae4f30e1aa5536cd163d19a361a1556148dac876a15781e361c3219a5f884c5a4d4aa9bd023269db84499cc8232c3bc2f114e875d0e7735b37c8cad8d6143c8845d34b759a6914fe0aa639db477a9703a2fd362fbce71acb5b3938ed4d689b75982c48761caf97d72)]) := cp c87 (by decide +kernel)
def c89 : R (vc 89 733 732 10 [(0,0),(0,0),(0,0),(2,3),(1,0),(0,0),(0,0),(0,0)] [(2,1,0x680e79755f5e17f448f11221271df14cc688747c9644043ceb88d606eddf796daa426e0da2a429587cc394fc03809fa5da5e63c96a81210f4571413d4b5c60a9e532c1928a5c669f47c5f9186807080d7b45297ed25adc77569c69c1702dfeb303e96e8021ab5b2440828f7a058e),(11,5,0x8a11b28a6c9b19e4a289025496019580a31a40838edbb7a9f6a452f67ca6458f098ec7b1c94659f14dc437eeba69a6a86492430bdafa4696d3e63418259b1ab64f9123ba54c23f6d177c209455d35e714f5590c818a264a735600aab83a1ac0482f7d5378a52b2ad985fe7b66caf)]) := cp c88 (by decide +kernel)
def c90 : R (vc 90 257 68 9 [(0,0),(0,0),(0,2),(0,0),(0,4),(0,0),(0,0),(0,0),(0,8)] [(89,9,0xf76c0358e4f34b2dd64a04819a23e3f384b4d12ea5990444d29c36ff470399816773f8169a79a815c4338365aa6b212c51e7b7510588577b3115a1a29985e42c3b14864517102d24ce11b8008f534b944ad51eae9ae8e4f85514e529175f40114030fc3d)]) := cp c89 (by decide +kernel)
def c91 : R (vc 91 683 531 10 [(0,0),(0,0),(0,0),(0,3),(0,0),(2,3),(1,0),(2,3),(3,0),(0,0)] [(2,1,0x80b24186d494012e2980a004840e6676629f88021a6fa9c100dc813386968d9d4d05d21288514a67854e0181a245fb34c0f6ca0e4b6aa906546e8c38cc9a7e5551be8a8f4ee4088d884ca5248655a014114fa98ba8c9289a4102997a864fc18982331736557b4750e0dcbc3e99414c54),(3,3,0x6353a815bcaa637a5911229c59dc4e2089a1482e8c0ed2a0bc8b1c94a9696ca67265b27c84a01cd49917042417a78298aa2c4c4521660e2663c961a902a626643851cb90e43d6e4246a14514545891863a86308694a41f77fd163b5ba5993581e0b7525e5862c41e4308c3d6fda89b9a0),(5,5,0x551de4b4cc1a9977de1d72ceb7c25d9d5f9a7c2c1624793d570d04ba117e815da0c00c51d09198df056231a24e251130482f8981e3bd872f939648b415173486342ce960c8c519e109a59c3362624659938568fe51458e336120004d158e15838fc66c6b690a02e23f66c693596c38dce)]) := cp c90 (by decide +kernel)
def c92 : R (vc 92 349 16 9 [(0,0),(1,0),(0,0),(0,3),(0,1),(1,4),(1,0),(0,0),(0,8),(0,0),(0,10)] [(7,6,0x2d22e0177b189ac9220dcf7053e30d508d42391213c83306245f5cb095f564719a1f106457058c62200568c83d1106929a19e52e18090e9cec970439ba56aca31fb489ccd628796e099caf120c3090f108ad8903652d01680e5586639572cd65bcb3abce25638),(13,7,0x1c87ece2945e1eb1a00ee90963fd6560615001d5e1147a780063352b50f5b12c0aa81f5d382b6c09d476549602cd816f2404e8da7d3acc89860552d15f220d50db21f6c516ab4754931030849249eaa967abeab1e6f4c1433a4e0421a1d0fa39a6c80156a661a)]) := cp c91 (by decide +kernel)
def c93 : R (vc 93 499 449 9 [(0,0),(0,0),(0,2),(0,0),(0,4),(0,0),(0,6),(0,0),(0,0)] [(2,1,0xa247ece4a23d8adda40bb7532c50cbc15f6c776daf668efabf7c0d7c6e02c0dea95f8fc1cbc0c4a60c198e945fc81c8c6eccdcbadd511a6e833b16e318b858ab0c007ac8e35ade95c93288435bcc330e20e803b119b8d65c1246317bc892b8ccacc8a8d3a951b1a),(23,7,0x814f9a70dd072eaaf7f2af037780d67cf82e51cd31d1b6ce178599ef3024f652e6e300f6675f1bc3ab8cafc6679eaf164ddf62ec20343b56cb9a3bb699a5a40adb0754f6aa3f3829e628087951c0a81a3f1920c28362256cf290a467efc59e50e08262d0039894a)]) := cp c92 (by decide +kernel)
def c94 : R (vc 94 1933 739 11 [(0,0),(1,0),(0,2),(1,0),(0,0),(0,5),(0,0),(0,7),(0,0),(1,0)] [(3,2,0x2671ecd88715526d70ef599e04fd7f7a919ed15ac0ce273029694a8b4a55d61b0c0f83c1a4c88f0ec5f76539184c7385e47a5a5f6b336e95b4cbcfd4a0c298d8f1207715d5c6d2d9a6ec93383f155390191cbf420b44bb633d76d554e9b834251b170bcfedf678639d903115980577170a4af783fc3f5833bd6bd1ef9e21e86d),(31,8,0x8c9b0f52f497564d7c4884286d5d51d5c2d0e4507164ddb20961b7c0ad19abcac9cf0e1b048f2516ebc0327618c9d538c8ca27aaa5f02e8c5f14f0aa14325ea6861432384a0cc75e69d854e32bbd8bbcf377e6eeff8fb2e6d6f0f8ee298ec7fd52f7c51c31b214068382dc229c9bcb7f31129ce9dbcd25e8f67eb4ed55d7912)]) := cp c93 (by decide +kernel)
def c95 : R (vc 95 113 97 7 [(0,0),(0,1),(1,0),(0,0),(0,4),(0,0),(0,6),(0,0),(0,8),(0,0)] [(2,1,0x29a12f49ee4b14c10570a6ab97e96b09690f1c56a685a0716562019058ad8eb19ae13136be62d4d1824116b56871db6d2d88dd7e59f5cb841a240ce932ebefb0d15154b62091e4b20a38f4a243014d7f852c0),(47,9,0x1396321ad1f7162c890495c607235d6578fdbe84b35acfc6249efce88fb65da148e0364ce0244d4b8828d8ae2b9d01fd69dc57c91a65eb0c8219590ee8f691163d854001c38b59a76f0f301d30332273bdc9a)]) := cp c94 (by decide +kernel)
def c96 : R (vc 96 811 389 10 [(0,0),(0,0),(0,2),(0,1),(0,0),(0,5),(0,2),(1,0),(0,0),(0,9)] [(5,4,0x1773447d1a9c5c7d724df149d1199008172c8faade0a2e0e7cd629c86fc11fcbfab787a88bba945321cc17016dc380de8e8a932418e83761a8006305d3792d2f584c1148ea3b1be1f4ba8d5c3381f9aa48bab2509a4468f3034802531ece7740b8863236a7854d27a2e2e1b170ae82170d090e71050af2),(19,7,0x1f0979d7172c3c5e7646d8fc62c2b2246a251f3d5c2c543c509349edf7be1e6984d25f4d185ac15e4e616066119c67ef15782c97be82a90d2a6d2b84e26858d82757ebb10e57a83091e416c190bf0a0d508a5c34542a7b28f922cbb065eaa3082a61de64c8d5a497324f5ba8309d4781d2982e9e81b6d1)]) := cp c95 (by decide +kernel)
def c97 : R (vc 97 487 70 9 [(0,0),(0,0),(0,0),(0,0),(0,0),(0,1),(0,0)] [(2,1,0x25c6d12f7e865e8b2024a3ab1cbde8f5189594b70d40aaf8bab5a653041dfdaa41d8e2e11153492de60ede4e8f25db8c3672ca291eb008912bc01f1dc52ea8a92aed492351beba3c01e964d37ae48ee479921013b3bbb574e7b02260153615dc6d1fc852d44a67160a091e54),(3,2,0xa197b8437bc3a77bbd2514146682a991f1f8cd399c2a54ad3b5675ff74b94bc308dd471e3a853b4759c6c2086f206de2dd7e1d6653b96d8a380417276af38cdd7ac00259e36b8d46599d6f54d00923157c52fb0607341d4653679876ce91a93826d717111b3a962fc7d4c44)]) := cp c96 (by decide +kernel)
def c98 : R (vc 98 107 19 7 [(0,0),(1,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,7)] [(97,8,0x3e2665bdd3cb292908b0215be02c9a0da19d567a9d09d4e62aa3e420b36609e5362f2657882b05da2d71b166d2a9cb6fb4d8a01e84ab6d2512bb159b04584b86185f311a0f5b5992b70b6d1927b3c11918fc2b4221)]) := cp c97 (by decide +kernel)
def c99 : R (vc 99 109 19 7 [(0,0),(1,0),(0,0),(0,3),(0,0),(2,2),(0,0),(0,0),(0,8),(0,0)] [(2,1,0x2ba5bb3e1da92ba2355b5e0217742a2fb4722d902201813efc441896ee31a29d16a9f4349fbe35ea852d0bebb6d3031804d7152104662af4360e788c5665b89e31b8ce946bea17c578295dc0f00652448b5c88ca9baf),(7,5,0xf5414d8fdb4b72e8e1c180268ba290a9cecf1fbf40a2874aca196cc41d0ca827c0935c72a005b4a1ad87357409a531442a3a9263c9e63d7d7ca88c529a632443e90ee12d8f9d0a404b26c13d8a74f15345bc62fef91)]) := cp c98 (by decide +kernel)
def c100 : R (vc 100 457 163 9 [(0,0),(0,0),(0,0),(0,3),(1,1),(0,0),(0,6),(0,0),(1,0)] [(3,2,0x4bb6920b0960b34f3fd60721fa99977a810fd6d6faeb9139c94f3fe1f0e789dd906a9a321dd6777d3aaf18b67c37b20b321028742cdeebeae1272d22af8ada5c9ce7053045daca2b6c45d8bd44eda6fc4a704101260aa014bb1a47db8e041f106297df920e87a018c0940d0fb60e19c),(11,5,0x719913cdad6e1718d01dcb76b3e71dc32847ee06cc38ad05fc25ddd0a55570b8a43352b61327fa386ee5b17ec719ec6ff0fde8a31e4f9bb66d27dd5b8252683786c26571b250c4716ef7861d44dd7c192949736aab630b2a34d38681a031e8bed2882fd2a1e160d97e041b030c85d55)]) := cp c99 (by decide +kernel)
def c101 : R (vc 101 191 11 8 [(0,0),(0,0),(0,2),(0,0),(0,0),(0,2),(0,0),(0,0)] [(2,1,0x899c736564a264208e23a5888009ae66b062bc0e748d8351ac648f612da7be2db27e4f059745160376693b39472d91aa4b9e20575a557d660d2cb94c709a5f6577505118166f7b7638805ba333b12c3120aea583938588498b6847bd5c365e6d0d323f86),(5,3,0x2ba82d10276e5d76147c9318916b3036babd2b89a0aa8a068989133277732500058b197aa4095d0a47154a331d40611e86050607790ca39a4d9287837d5f4159880888b3a4813c51b9961f9db472ab268b877cab66836f1f126153a845625e99800c3c3f)]) := cp c100 (by decide +kernel)
def c102 : R (vc 102 2683 1826 12 [(0,0),(1,0),(0,0),(0,0),(0,0),(0,5),(0,0),(0,0),(0,8)] [(101,9,0x1300a842526073c8372c631909c2851709440d78177859d73f335d2e86fb5be7c912a29a47375270722e30f7047a94865a877996d4998d480461245e0a820f3c7a066d339d3378333779105f39a142e5591c426735f761a387a33190b21261e787806288f77410a2cc92f2fa5b0872a2b5f371830b9d562591423a0725477123ce0a54456c10d708d7370c01d38a1a2e37fa6c848863890)]) := cp c101 (by decide +kernel)
def c103 : R (vc 103 571 121 10 [(0,0),(1,0),(0,0),(0,2),(0,0),(0,5),(0,0),(0,1),(0,0)] [(2,1,0x344815362b18d512c8983f8c01980b1597b6ba212619f4c08b1ea200790f5e0f853e12171313ea1028c9d3d10f0e4ec3e4392a537281248c4986f623871304cdc6285a1228fc3b0357a08b5482d608f93d04123c8c695061108c565df58613064468155f835c40b0561d4bd6b01a07e05894ff478d906c870d5de3d9ec449e6),(3,2,0x8b045126361351201db6035f645418201e0709b3215035f44160e105c4943fcb2850fb4055d5aca50cc3e06c3c7510c52d61101f51260d484c81ec5721dd248c8961a104b52c1ee29345615d96320c18248382488f7b42867e0701c62588b97116e1f19a58471646242d4313f0e90ed481d45d1708e84c8a299c42d4346b4ef),(17,6,0x2797e75da6851974ddc84bcc2119085641d611db4d96b7e1e44b938044854d47d104aa488df2e54a36d613090f6694646dbb24c2e645c6684b26459c278287100a5b08a85da20c0e05158e6820187d2a46d1d89a1f855b54151f171d55610a65c030656d7120e848cc5e90c42a104d5aa6fd036c42d64413359232dc3f3622c)]) := cp c102 (by decide +kernel)
def c104 : R (vc 104 569 276 10 [(0,0),(1,0),(0,0),(0,0),(0,0),(0,5),(0,0),(0,7),(0,0),(0,9)] [(103,10,0x150598fb1c804496334f58b5c0fe2e60d2ac1e539052259e05def5b6122912a4996158d5c7ed4634506529af7c9ee498be05d6577d1a7c23064a1e7d45b635df7d21c4520403d5c671a71288913460280376192b63602788f9119e47d030679293c5082319e7716b0e07c804006b062315b53e576719e2189cf3f02d2ce1b6fd0b)]) := cp c103 (by decide +kernel)
def c105 : R (vc 105 967 186 10 [(0,0),(0,0),(0,0),(1,3),(1,0),(0,0),(0,0),(0,0)] [(2,1,0x44d0656fa2915bed82b3b5496c4ba7276abf475556401ecbc2e37c76518d7f927a8ebe306bcb07198b0ee82402e7b795902ab595c76c5d8cacd0f0202236315f212aa02c2a08c303cfc0e007744e1710e5c05b60b88c694112a08d3f68fa15f47226b0c971b380316b2d0be68dc7833e5fd9a62a1d1110e0d2b53081834a4611ebd),(13,5,0xc2b3f2cb690fdb508c09461830b37118e4ccbb169ea763b121c6e8e436e0bd537d69bb56eb7221e1721089d72486e402e96a74aec8af8ca0b13a71ac11988ac4db84080c344d1fca09ed6e78f307a002e98d374c15dad1673eba9f332692156dbbca237a731392ba79d714bccc28cf1a766a22e318264ad01a5ec89338ed9f6095ec)]) := cp c104 (by decide +kernel)
def c106 : R (vc 106 751 347 10 [(0,0),(1,0),(0,0),(0,3),(0,0),(0,5),(0,3),(0,2),(0,0),(1,0)] [(3,2,0xb174aba360e45415e789709ca7059482311b588ac84d9799715e1faba570be316796d900140a690ec21c817b14981e14b98d59a72b11800c0589e40d0178db836a7e6fd9dac0154fa557da9e8a5aca5acc399969adeb066059e45e60eab08851a5c001068186ab9b46b1a281ca555a318619409f128297e2760faaaac4b38b6c867492),(5,3,0xde08a94a4c687b8bb929e7986cdb30b6432daae0725be0d0f10d3be750e6db528dfa06544c8989fc0430663b8cb558668b60ee68d8c4b56e0067babea7642ad02d0a78d9249130a12631e1b74249355657308ff9ae2647525a664d65a997885a071741e40d2e5f12c9ea70ea607c668d1872b4042656887da59157c869e36f9b633291),(7,4,0x13358406aca4f5d1047d55cb12338cd6cb7d4d54d75278a65e51d52a09605c58168c8b59c9557455c9e5de1f874f3216ac79e24292400cde4448e18cd01a54935b57563049accba9a9c3969824303a538459fae0a18845e4153a0027a6173188cb6093114b34c42a3923b35a2db3ab5875a1af8756906387dc4aa8fd9f978ad47a2dc02)]) := cp c105 (by decide +kernel)
def c107 : R (vc 107 397 142 9 [(0,0),(0,1),(0,0),(0,0),(0,4),(0,0),(0,0),(0,7),(0,0)] [(2,1,0x300f895231d00997cd0c4abc413438129c43db6893c88114097a3bf0ab956b3218aeaf18d7a4e6920c7ef80e48c2278058381eda42228ec118902544238a8bed06829865065b9a5b6ed3ab780d823b18042f2147f52492d347ad8964a815c9393e7a452d69312b689b79a2cad4d8263ae58f5e80da03d85),(53,8,0x20f7a7535f8cd6ea66621f35e194ec2b020841446ba0e9aee680322a3273a5b10c6179ccc57a1b8a10e3ba3d0d80cb54182e2d76e40b068033b7c142d201ea17378bce48c3ec35a3181ca017a837c08e28fd819860ae7294e06d534bc5275eef480e31ba154703c68c22846d6401a30e1c62eaa4b00f3a)]) := cp c106 (by decide +kernel)
def c108 : R (vc 108 353 166 9 [(0,0),(1,0),(0,0),(0,0),(0,4),(0,0),(0,0),(0,7),(0,0),(0,9)] [(107,10,0x3d9855a0cc6a12d62d4c0da1997800821b68bc64f140238ddea87336a81162501e4e11143e1d70c3925ac07d123aa5af7984000adf2e9b46e5091b7220d27c205b0737da5996ad6e499bc7a92174ea9837a2612448f8440b608d4b1601d423d1f474734d402ff7f81968b4013146cce9047d204821a9630d5)]) := cp c107 (by decide +kernel)
def c109 : R (vc 109 173 82 8 [(0,0),(0,0),(0,0),(0,3),(0,0),(0,0),(0,1),(0,0)] [(2,1,0x7ca0308e7714972e14881b1d73a4719f4a1a9c14504f8c82a0006369993d6d0c815e0682784d3476147d1e6695a78c991e6e5d5a21a482406b17154c3d231494466e970957878026271c86918461ab275622292c8871a5932298923eaa47332a371a0a4e046c5b883a5f0f3c),(3,2,0x273115a0725116b9b2c20874830330c9c739d52158a51177a8ea927383e3b3f5b3036a9635a3a04824d800546536d31ac8f8b3d290aa47f2358204d080a9315682fa02da68d1776664d337e1e2a532308847336752007220b789f9492424f86114e99057e5f485b940ca8a1)]) := cp c108 (by decide +kernel)
def c110 : R (vc 110 1361 1304 11 [(0,0),(1,0),(0,0),(0,0),(0,4),(0,0),(0,6),(0,0),(0,0),(0,9)] [(109,10,0x13a86ea153730236acca45877a0f0a4ae1d5082355822b754ec88e18b963899a3ad3024936239bdc8eb5023b160594dccb832644cb39c9ce03b90adbc295826fe97522775a1a430ccb22eec8500c7834a0e794bf4002213ecde46d2f8859e839508540b5c74b3ea0f868200fbe284898fd0a8a104a4e0c4209af01ccbd4a198483610a8f8ad9e12a53a4df8d2d4a7c9a278e2d865a2e)]) := cp c109 (by decide +kernel)
def c111 : R (vc 111 347 56 9 [(0,0),(0,0),(0,2),(0,0),(0,4),(0,0),(0,1),(1,0),(0,0)] [(2,1,0x112ae914724015314358cf9030aa5147129e4c82708becc2941db4a6a863ea68e6f3179e5f8b78156682e95bac463420c52e1c21992c53d446ad0cf6414faa0c63009ac9cf58639658451273da3f481287a72b714ced74bc1da99a6c81c4ea8a1e4f1d03e651d39cf926101e8372121c0cbf370589d60685f1497a7c),(5,3,0x6acb5b46d4ca1379dcf099aa89c2e4b0bc9a603b50ab0292379862031cad21922a3224858aa2292adbf2376440385a293f10e7e312e86e1753c9651550e299d2f841bda945492380a4b04d098ab537b46841382f8a1ec5e93ab0de4e3c21e74c83b2268e5248225cd14923ba42704ac8680b271c8592ca8d87c3e85),(11,5,0x10e8d85a5d3c7b328c512ab2a28c1e5a9b0c11e5147c7873010c82e9554a141104053ecc2167804a30366d503e030445e180a2e57cd1ab0f97594dc70714431be6c39bc17a83342c9b4b580ac942c6900857320aa86e705d01278661562898307e5595cc53a0a31588aa8497aaf0f442cde4c090d2a612340144740b)]) := cp c110 (by decide +kernel)
def c112 : R (vc 112 631 305 10 [(0,0),(1,0),(0,0),(1,0),(0,0),(0,0),(0,6),(0,0),(1,0)] [(3,2,0x173934136b5ef7bd7b1147a73dce712535ba5574e6e4112d1f93c63dac735647e5511bdf7026326c6653f15760d3b394db451a00720d7142b50a486e1a0766574b00a9400b8ccae000ab8e849145008ec12178e41bd3d1524b1fd9d5b4024b43f73516530385c10454c8a8a6295306c9d907279324f44c01c890097e438dd4752665614705f3264a11c66a),(37,7,0x15576236140e2338004b9039903b84108459a52ac5f9c195341109a22c1d027981201f5762f4081f21299d112b064405c36021d169a3012385b55d3460a1893c53cd45ecad2c2588a1cd0d1b61e16a191d00f267424f94c55e2e5b25b4a21841f22dfd1fc553298e171139b0ae96e0a5bc423f10f3fa638051b6d9c3972084d9d12d43c562213502c51d53)]) := cp c111 (by decide +kernel)
def c113 : R (vc 113 503 355 9 [(0,0),(0,0),(0,0),(0,0),(1,2),(1,0),(0,0),(0,0)] [(2,1,0x3199ba7adefd2ab9edf4a957b39f3aa2ca2a9ca8b65444976920991129f5c68555a0a4ce1011d60c5ec47b49050d4c5778bbc0e520c557d7a14e7581c5c4fadaabc6e7922fa5076033869a6bdf834c8742bdf4b5b07722afcf69521dcfe70f71d4b63036a258875421a370c25f6701b2aa6deb51224b67712c3f90035b00),(7,4,0x272e1723ba14c7879c6be0a6fc16905692386d2aa0df6a2f04d681b92cddfdd1986ef77a5db002206598127ad1bd6ba9d4d8af0acefc5bf0000d26c3592bdd2d8b1b7b44edbcc334a89d73380169b46201442eba00d0bad2ca0d5989291255eb2c498afb4ee3de43180c84b2d500e74e169001df77b243cb67d64673c328)]) := cp c112 (by decide +kernel)
def c114 : R (vc 114 1493 1243 11 [(0,0),(1,0),(0,0),(0,3),(0,0),(0,0),(0,0),(0,0),(0,8)] [(113,9,0x55d2d62d106320956774600e20e208e630ab65d44dcc9219591642821c3246d27f8512e51b861d2e6f286c109ec7cce9cdd4256ea82c81d2d088d6ad09ee4795aea71479a0841af91094c061642449a771d9cc4846a862bf3cd16e120e2a1e122a90794f508ea54a322c09edc83f12802c540011cc94353d65a7fb1d6897b8a727677c62b3384532a744de43e0c962993b768fcbba96556c958d4bb)]) := cp c113 (by decide +kernel)
def c115 : R (vc 115 3079 2591 12 [(0,0),(1,0),(0,0),(0,1),(0,0),(0,5),(0,0),(0,1),(0,0)] [(2,1,0x9921f68a7558a9fa6a4444f7b5b1e604e49f3b7bae7c6b9f36945829a95c83c8ac90917662c1d88ab99b94eaf66334aa5756e447862a73640d7a738c9ec439ab27431788ca817bca498059b545e949b1de574aecbbe90e67c5fb67688d25f64d314a04ab214f6a1471a3308f17876b3692266c57f61da59b80cb0c64e3b74625b94cc2c1b09ba972c5ce4b502eb1f7f91ca80639523da1f0fd3bc2da93b900a899204325a798d6c5ae2c02),(3,2,0x45b3890ce2f588992fb4d2535ba8f82481b82f246248529085000a807bd812bb076f7b6b5a68fe4c730a0d69ff3eaaeba7612968b6a348272ab90af5423b7cae51023d55db50a21ea1b6954ed2a2a68ad61f607d61b8652bd06d8800bbb1f6db155960ac88bc8582f3308527437a6d923833b3dadf9b07573c47f1040609a0db06a83b346e40894879fd4824c442f3610f26ea9459377713b7bb0913504a383197489190686435d13b3b03),(19,6,0x32c86e58d1fd4e0bb90a672d1d01833e40eb5900160d92aa91537b20543157b7dcbad492a8e79022f4627245576a29342934a0b6c9c3a1011f75d15e48547c37b403303a889236d53c54213335e57e6538b1048468b2821001ca29429001105070d3c9236825469bf0336b9363f99ca3282f05e0956f680a23a04fa5841ea6e92847a97406916129b2905a08576397154e3adca9250c564166a84bf72131396284373b4738b89ac73fd032)]) := cp c114 (by decide +kernel)
def c116 : R (vc 116 1973 909 11 [(0,0),(0,0),(0,2),(0,3),(1,0),(0,0),(0,6),(0,2),(1,0),(0,0),(0,10)] [(5,4,0xaf0a66f46e89fc99ebf0f2e148fa8aab11544905d97309a011192aa0d4fd9331307464cf93ba5aa04c69d8ae09b2d7623fdb74f633e831a0b3054070558bc6934d601d78bf88840f8094549710c6c85bbb86db7747a458f7b8052b4c547414c138078ee72e7ea323de27403e19450b3527ad2d7277b73b9efc1966c867681056a4974e4866edca0d3db7f49df706febb075f5d9ef6fa9ecb205e238ab0ef),(23,8,0x10d1de3638d9ad249d7ab8c3417abfc668c1281f2f48bd745f1c781872399d788da1e3adbfde1d9909ffa59c4e0095b3f066c3cb1b84695c7fc9a8b3810113eac4e3cd8384c9dc2ec289be4812923bba30869b64d27354739549a9afc56e808fde53ccf59e33be31266f61a0394a81d0f2b8fce992d3a1cdcf51d2ebec67b83b842c94870a33c66b74d633106b68bfa30035541b49e9ec5bcbd349a37f7a1)]) := cp c115 (by decide +kernel)
def c117 : R (vc 117 1109 110 11 [(0,0),(0,0),(1,2),(1,0),(0,0),(0,0),(0,6),(0,0),(0,0)] [(2,1,0x3a8b10fa3f40c2551cab80309993d3d71f6cbc1ebb23950547eb964164a1f2a6078a899492904783fc62bb67c25fd93a9445a931298ec3eebe57429151e18d5f35d17e6d1b789f6f912017afd10a8c21b8f650630d501fe1369800f3794a210ce994721ca5cb49ab1808c1539bf078c78373d5605120fc9be81e0613317c1ccad96ca897a3000f817f5c05843a9610863b4463784ca59dce1fe8122d0e8187),(29,7,0x29c449561c830908c152866eaf156941a2bcdc9e83de7b22e1550c2152c8a251e1754b85671742b010dfe2e372c6e8ea87480095d6b81a4d48b437b816b0d2c5c0764aac6d2a80b69023c508682084621c1ab51cdfcdc9dd808fd5230182185c93caf832a564ac9c964a43e281a72c6afc9816483cffe0106e4d25c5c038a528961f89013785d8c10616465a9032b988d0bcc81267a8518761bb614ccd75877)]) := cp c116 (by decide +kernel)
def c118 : R (vc 118 181 101 8 [(0,0),(0,0),(0,0),(0,3),(0,4),(1,0),(0,0),(0,7),(0,0),(1,0)] [(3,2,0xa25118456d618517ae1f8831603b323476a95b6867542b6e5c227bb4290f5b309109949d5805a3b19c6eacb07312054e9c726f5fa352a18b44809e9c196f879067726b6e9c237e363cad802f4c99ab2c0e9a3a9d9856145d7b8f793f1251841705662f5647331771368c9e752f5d366f871e996c46),(13,6,0x601b615d8738376c67b26b312aaa4c50a0882bac7c29a1693a4f421a9d708eaf5dac9aad113e826148927634a86d2b95a35b833e2ca3090fada951282f35ac896b228f3d18b4496d6b601d9b3f0a3e654f075475341a482f3aa26b58818f054b4e48796b5509710d64192daf7b676a0d5004870442)]) := cp c117 (by decide +kernel)
def c119 : R (vc 119 3449 3293 12 [(0,0),(0,1),(0,0),(0,3),(0,0),(0,0),(0,6),(0,0),(0,8),(0,0)] [(2,1,0xd3d4652e85779ad34104f3107dc011b191b09c436cbacd775c2931400942231c3d4b97ac52473793900507d0742aebccab53666c315d430d3e8a515147421c44f2bc64c8a84f16f48556779d32845d651cd2c03017953c7ddc72a1e8cb7e9ab75e83daad129c68d879bea4ecb2046e30f877afd3e6c2d25ca6689a689a8dc6033a13bca656337260405d61f5995ae6ff53f2b582541ac6c1985431d911ccc478ad14cee9e2c662a3409cff76d72d8d98da),(59,9,0xd0b9341c740a4a502c2d20713b60908ddaff6ff7e62817a74d02272914d154dad68a031b5dba11833bc22818c578ad0274cb4d4bab7b652954d558f37025e557863b3c2a895a141798bd585a0be3ac940d7785bf53bbf11561fb7c0a77b219422e41d49d3161cc84f74780d66edd1a8c08a804fbb92bf8ff3d5047606bf6afeb9ca5c811bed33ba5abf44ce1d60fb7793e2660a8e6ced6475fbf160a5f92b6756ac25fbaf2cd8b09506ad885624e901512)]) := cp c118 (by decide +kernel)
def c120 : R (vc 120 421 401 9 [(0,0),(1,0),(0,0),(0,3),(0,2),(1,0),(1,5),(1,0),(0,0),(0,9),(0,0),(0,11)] [(7,6,0x243495d1484c8d5a92bc2b77662904ac6f0eb497199b8a0c6b30655449b5acf378bc683ed5f02d020d52e57817369106d64b3619934a611948e8cba520ad7fe29c5750db1a9a7f0fa6e2582ac99e2b691de84359561467487a9745c7e746d10414741cdf6ccedc12f71b2c948cd04311a2db12ef92c3272ec7d3a0e90bb8a005d45973b0ca2b),(17,8,0x3790214aab416e5d45165f57b288b67d1b1cc4f295c9ae75dea536e8f1265aae6e7f2d8f8e089106ed7da2583666d7e5acc8924e76390f079480220c7e942004a2489bebb4c995899c31f729007727573317b0b636dd5b20c7323260a5a73934b95c762a70f36115daab9ab4ae020d959098812664d3453670764d539e226171a329abc8b2a2)]) := cp c119 (by decide +kernel)
def c121 : R (vc 121 503 159 9 [(0,0),(1,0),(0,0),(0,0),(0,0),(2,4),(2,0),(0,0),(0,1),(0,0)] [(2,1,0x28ecc77a81caae9e604f760e09b238c391ef3fdd4e905602b09a8ab2fd568d830d696b16704c57734b44bd5d0f3679e84049de14af47e0a95687fc963cf43c9de198c43faabfad438f0cde6aa306aaf2f660d6266c9852faaa7922630172263b22e746e657e68703728b1976932d4afc83abc2bc0a03c801d11024411beb89b4aeaad6d236c273),(3,2,0xba20a92d79050bc42bdf0a340048cf45e9b83515ab8c2d65bc63e2afaa871b5f1a2d38ab65da57b31c9adb1ba44a02ca60e187a05931cedcf65f0cd92f565f022dd8de03121fd6fb85eeb96c63b8a18850d8fb06f71e6454ff2152942b7adf7a88ef8b916515602705c6be37abbaac72f0842b4911132bf0f4ccd5a5b5cee4fd408f5e110000e0),(5,5,0x3e7b5d541cfc0b5a042a72b46f57bf20503af11c36431989de429c592c50b2166887b513edc26243c7d6617a403e61301d08e230fd4c215e81a180996059f25c1a42f327fc644128cea18a1623f753388a9b2b6cb44f0ee2ae493f696e21d2d9d854368617362dcbc430d2a827662590f06dda76c0bebdbbf3253273cca43261463f828a71595)]) := cp c120 (by decide +kernel)
def c122 : R (vc 122 601 259 10 [(0,0),(0,0),(0,2),(0,0),(0,4),(0,3),(0,0),(0,0),(0,0),(0,9)] [(11,5,0x1b21602f8d966680fc6fa521589c374d015dd44f9806d065554c45dd5c264050c10342c310992c0585f1be0d015538896c90c9b17d9c880677c20d0408f230ba37c256f99339cb2545501445c07d228fa1a050200a8258b95162c880a882232053290c460142a23b3dd34419293c4e70d979325983c5bc05250914837208c481f76194f29cb8589d66710c8a0944cd7395a05210ea6d522)]) := cp c121 (by decide +kernel)
def c123 : R (vc 123 787 343 10 [(0,0),(0,1),(0,0),(0,3),(0,0),(0,5),(0,0),(0,0),(0,8),(0,0)] [(2,1,0x2161e471d4535d34be80bd21fc2de84bdde395040b1e63f85a13c405e5508e9b5979fb7bdb33c6579d26d30ea350adeaadc24f6010010b6d53b209ba095b53845ab8aca16c205f5bf8a1040fd9735e1c5d1562de7c62895941194282c4e6368a825382227352178ddb6009380dee2b9119594157c465ec5a07a8c614d7a01f7590ab3b6fa856b6648bc7e6e702abb4f0b39fc023ce6721f05),(61,9,0xc2a762347e9524346cbc35de88a8521b4afb85c8501628f1a02403a6e4965f9175368589af1801de3d64691cf6a43089ecd3549dfb6abf2e5540102d82eec501969fdc99ac18290446f82db59911c4670a23e744d439e5a9a0fe6bc7b9cde6422bd6cddd3ccc5ada342666e0ac0918e2a0c1112c5113c089bb2784491c053116642f48ecb33a932f445750f0a88dabdc572498c5becf52dca)]) := cp c122 (by decide +kernel)
def c124 : R (vc 124 1433 1368 11 [(0,0),(1,0),(0,1),(0,0),(0,0),(0,0),(0,6),(0,0),(1,0)] [(3,2,0xc497bacd1569028c3798ce7be744a86450e4a43d0813474332136debed5ad1f2d8eb80dd98103399a00052a4d8dead3d3b24a52db160c4a1e1f0203ee9808e2f390c7a6943c60db138a0c328d816de3a2e48e204723a63da3318999fa98332018c812a43c114fc7c51006507e1980543648e5e346e140c3115410a6a35380d847b3b582711e479b85b672c0e4408001c9730c47652e5c8bbb30a21a5d81555d4c0351db32ade5c10f5),(41,7,0x10d4c29319e0a39db0d07b698150a1b297204ad3f18ae3e93c3371a44644303240e46d360ce77f2dcb89c31db609dc18f5d8eca4d81209804a2fbff9ac5b98a4dc362fe5fe08a350add168943fe414ab30f0a26684e24f63b2c2abaea93d64c761a17d2aecfece00fa3ace2a6d2849e9458164f802457d676d34851bbb01cf108b84c17cd5ea352744bac9859b9e06ecc4c6b9582e1a0f3a1d05951824d346341d0a0b20390c211e91b)]) := cp c123 (by decide +kernel)
def c125 : R (vc 125 421 223 9 [(0,0),(0,0),(1,2),(1,0),(0,0),(0,5),(0,0),(0,7),(0,0),(0,0)] [(2,1,0x4f109ba5c7d0227f2f21e2ac379843361d5b572b7225120e89f03c0689c2803c89b5fab74813a365e6b1c8a4d311819ac518a1a1f35ca9960e77dc3a0a86527d94e526658be00ba40e1fec95145c1f2c0a240dc3164834cd1e8383655b8d5c729a898d72a802d917b56f26661a85a8ad69302b3b773ba1e2f8ea52bf2a1bcd5f9b30076346b20662aed979c),(31,8,0xcf912ae165a45316ff3f574a921a5a3b24346e53eff35d1ca2ad1c3325de1a2aa2a16063c55fd906d4c231c56c5c191b89562bbe68f73114268811136918d742a9d00f591d56382a4f917266374e143cb8af342fea07542442873180222406401a2effc60f4aa9aa68e3257a1f21f16ad9532dcccb30475f99b7bd79f3604b5e8e350951e594c7a6db86f3a)]) := cp c124 (by decide +kernel)
def c126 : R (vc 126 277 58 9 [(0,0),(1,0),(0,0),(0,0),(0,0),(0,5),(0,3),(0,0),(0,0),(0,9)] [(5,4,0xce6cb5c86f1259408af4171ecac58074105b0810c11e87a49b29e034241a918201e2ccea016b11932b4192bce66c60214f8c58980d5efb50319588f4218610a849a54a0842387c6416619e1bf0645190b8970e8885d0c79065a8b41a339a2dd4b3207e194f0e9cc3a6688d0eb6738bdd6ac2aa3949092a9088e12393253a1c43aa604ac1403dff00133a95af1)]) := cp c125 (by decide +kernel)
def c127 : R (vc 127 2693 1842 12 [(0,0),(0,0),(0,0),(0,3),(0,0),(4,5),(1,0),(0,0),(0,1),(0,0)] [(2,1,0x11e6d034e33e8a22612e07000b82738615db6e4a5448a5d177890291258f6ea0618f491e93f4826df1c97ff76199c03d7ac71d2617a09e412071192e01a351a46a2a4c048f44800a7940735a274a39a2693477a201a8cf54987d73905025d3d337d1a480ea0c67c7756e74f617a78417d48c5692a78df9be3ad9a4a0950382d3bc3de42865734d6724411473057429c683f4160047ec7980e92a503617d6000bf9db65e3cd7ac8f928267aa1c37244017490e7628579e057f8985639a3),(3,2,0x7200e57c48a12c19374a2b243a2379a18f879b1790204960762192e32147f10b35dc63b0f816275a66873e867366948a6e6c68a853653b74358075c8861de23f05d8d116a83a62194f3e29e987938966e1a374f7b597b3281f33d196f77f1df6f132a09593827f5ff3ce1250985e369e4833829d423387ba6151094513f34c6573083b870658370a3a92f20af5f06d290c2577858847a65f73661bd49f3fd3c38205a26429055b853c67f06c9c27ad53d6789715c85686bc997402a36),(7,5,0x98e773a1b45c39842185b3714535ce894903635a667f93366406586c23372f312d2ca4603b520b5003a439a2736f171191b81a87f5b34fe8252b493796a91572392e079a110724171283bf88606993c50e28f7d49782613a00ce60481c9b19bf68796037d81b1df7e374b0a910f20286474915040f6da51b43aa4c7623d515a2c704f9202891037556b9a4a77954826199a31367ba4230f5a451321456141f9e94ca4c06f070152d7e098b92f26e7cf1ca1ba8bf8ff3e12bd2f51d77a0)]) := cp c126 (by decide +kernel)
def c128 : R (vc 128 2339 420 12 [(0,0),(1,0),(0,0),(0,3),(0,0),(0,5),(0,0),(0,7),(0,0),(0,9),(0,0),(0,11)] [(127,12,0x51e7b23e68805ec5f30542f12112f25bc34656837e1a17fe05d7bb4d31c64f24eb35c4cf14a68d3e97b64dd14140c42c8938b90be6b18022aa8f477d75415808d5792553cd76175a3b06d04d523e05c6fd49e3390a22bc1081cd0c36c53de85c6b00642e35702cb7cd3ba2a574f09215e8e919c0c512f0bc0ba31107d32e76608455510a59503404f9024c37e32711011110897c04b14bf48455f0d91654104e00cb4455d850132b3ac6000ad2a886f37423c8667ff5316ba48b8a915e402)]) := cp c127 (by decide +kernel)
def c129 : R (vc 129 1109 896 11 [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)] [(2,1,0x8027154ea6e766e45cf028540e750bba712eeb41c417156755933274603bd9d8d259aab4e73b389f06dc5b6c3fafcd86a4e7547243a8f74310ecc8975432ec4f827366894cf89603cae5c7c33e11c22404bc420b00d3836e444888e697b3046a5e32a1456005a32f65c049dac83f5407f1578824e6f45a0094736cf0cd0ee4d87498ba571063b02c063742f4cde1dc40b008cd127512acdb6ab428e75cdf14f4b434c6c9413be2548c312024164f090f)]) := cp c128 (by decide +kernel)
def c130 : R (vc 130 983 12 10 [(0,0),(1,0),(0,1),(0,0),(0,0),(0,5),(0,0),(0,7),(0,0),(1,0)] [(3,2,0x2d5249856b043549e2aab23de1e6e0ad829ac3b1baca89c35ce5ace40bc55eac592793661da395bf6498073a4e1ef2e633b1d7672ef98fa43b4b08f28e404669170fdf2e3dd75cde33d4b2faff49a1e6ac316bb0bf03c2c0883fa1e4d08a52c9c3753d5df9865abfc73a0f42b815cd0be7a45f795a51bb47eb3dad409970dae6861a579e33abd014a186a58f1df27815957bd8a0683cc548dc36923ac1116888f6e),(43,8,0x344a81ab914b9e9b252103d2bdc0a475c5da39004ebcc29fd47080dea02429e1c2378c62c0d55c31004edc56bf2780d77b78e3dc67107126f653a3ce983cd88d7f18426f82f13cc635dad5523339265825bca7abe3eb474d4b522cd7794bdd6c37076057a5d176e15ffca6eccc91d965ee47b75bfd770f96a8fe90b40ab60873c09ba1d629c8ea923140e0258ec552e8029fdc41c411a349066edfadb3cd2900dd3)]) := cp c129 (by decide +kernel)
def c131 : R (vc 131 1129 545 11 [(0,0),(0,0),(0,2),(0,0),(3,4),(1,0),(0,0),(0,1),(1,0),(0,0)] [(2,1,0x17e8c5292fc41c9c27a614447bf76b848dca16b2bc4fd1c81a7763dd128178b880ceba1e3f0e654890a850849911bd81e94d9db0004502d00204506d855b90a4d28e8cec14506d1cacade43a94dc49bb25a6088006b336499380df830c0c5a91f162745d62d12feeed944448c633c1d85e7865e1762861c2b985dad1691038e314c82f064710bb6d0a3de0b68868db8a133c28eda9e78be7820d95a23c4310dcb882557cb0cfcb20284780b326b074da8f3834),(5,3,0x1c12541b84040b1886e4494580d589e3322ab7d4d410d4e0e903e0546989e1e8b6d10a15865054fea1a6ec285de8973eebc47f8c24821bd2645566ac1632c328b283057b5e22f024d686c186c6c7d2bb744f497e3a229ebcce982f024daa07be857059e22ab683e7c4da0842f4a28161556951003842200258cc6a184d6ec0bf0a80ec8d1223bd6c302856b374844fdda09f7ee9b442ba84d402cbb267090649254631dceb1833cd13865988289812c74af17f),(13,6,0xa5a3d166631733f3794404bf9938aece9f828021cfe0fc2475867edc244f3830b45f06021603c621e40c81445e2822d22c0e99e80eebf56f8dc3c0b6caac36650e4c7f0da08a828c1a5d6d6f2d663e70d8aa40ca11298375422e450a4c1b3c683ee7c08539216017dab23c1f81b9ab0256de15d1f3af1fed0c9401f5dc9715d006166fe9a5bd30ccd09672b93c6195dc92e0ac661603f17e4ad8d3a666608dccea2a5988e9b189d2aef00861b107c84d57a0a)]) := cp c130 (by decide +kernel)
def c132 : R (vc 132 211 38 8 [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,6),(0,0),(0,8)] [(131,9,0xe422269b3474703c186a4cf7b081da0953d3c539eb833084e9d005a3011078a89b914ccab9079ce680aaeac804931731bbd9e7325258735bb77c59e273318066f525c35cec28911067f606783a9ab9a165b6a46cd5132c3677481c98327699b974d302e3a618616599c7282a861cb9ba19e08324076560f5432adb18c9975736f9618)]) := cp c131 (by decide +kernel)
def c133 : R (vc 133 823 424 10 [(0,0),(1,0),(0,0),(0,0),(2,3),(2,0),(0,0),(0,0),(0,1),(0,0)] [(2,1,0x4b19fcc9cbb564ec5c918ecc53d5273addc385748107b5993c0ac7da55b8854a817515709eaaee562016db3c349c9384e1e13cd169a640734ac981083c44b2ba053658704a0454e9b184991c0002eca729d6f13605a0dffa558596ed59a6c78849d10c1359e1fc3ab39524b37257bfb30785af773070f20a261708ac6f6b10bab8236df2d31f049124b5223bbcdd895e6b7d9b6b81c3411a46d439788683c247b4106812da),(3,2,0xb00f955c6c29e4c752606d1568eacf0ff220c94f7f86b5b16f0fea4c496665913335b061d4e27705b75856a67a75f0b7f07591a867f4af9fc0a1632d3453bb160a1470e732c73b61d70cad1771c31e101173315544322c6a9dcf85687c85d80e5ae1987c41c8a689584990826c1f6a0643649e5b8287f95481a0d4a20a4d86d2762c2b2c1916235aab834d14244679a60e42ea5008e53c175540260642bc341cbb83f75c03),(11,6,0x755dfc5189a541f58590bd4e9b884171aec0c8b9335ec734aa18135b62ad6a1b7b7d8f6de066dce5b352032d91b64230c8526d494b16cf4716d4dcf4011319a9711091ecc6e765274119a39fd939c65f260172e2c1371776840bbe8520e57522ab19b41e8a9bc8748824ac615c7a06cda5155024d0a9fad85922eb88bc1c29ea2d482fd166b2cdad81b39854b7e582889e080ee1f305054ea1c1263f159b0878618a6be693)]) := cp c132 (by decide +kernel)
def c134 : R (vc 134 1409 905 11 [(0,0),(1,0),(0,0),(0,3),(1,1),(1,0),(1,5),(1,0),(0,0),(0,0),(0,10)] [(7,5,0x179326c58fec812fe95e4aa2041ab0c4c2eba307e0714099cafd8bc077a03195034ab9a8731d33758da8b6b83fa0cf5b2164f797ecfe2382923eb0a71c7483c649f184c76ec0cd03a634ee4db2a991a89b8c63995e2608e88ef8e0c31df1e82cc8baa317869413da4c9f76f4168c8e86b8064a446e5e243ccacc221ec7447197ac6389a33ef4723f93540e4fb1801a8a891a334d23c20ff1b028d6c3a334198cb42048d22814d6810393535f5fcf988ec7945529a2c41d),(19,7,0x1212150791696c20cce68ea426d322c6ac4243cbc43fc34428024c513598e00804b2b1b05421a9a330cd3a153204366b0a91c0418538a426c9992b63a151708390384d4396b3a65af72d7309101151f4ae5ffb1b80f4dd6f1ca7c4dec87a904a8e490e1875c0a4c282e3890a8c29a962693bd8a51b1912211f01ea589f85bd5c8142f49b15083404ab42b88ce8b11685591435df5d7a4788f1c01ad5f00cd1b11e304a28b8032012edcae822a049c67f92a2523f05da77)]) := cp c133 (by decide +kernel)
def c135 : R (vc 135 733 242 10 [(0,0),(0,0),(0,0),(0,0),(0,0),(0,5),(0,0),(0,7),(0,0)] [(2,1,0x5451d775910b0eb37e203acd8432d54723710639028bb7e45721d3874e0d5b656365802b8e30bea277e8b21c7e6154a750d240438241888ac15924844d53b70e59a6daf230117c8650b2188a5e3414008e45c2de83092d7b5dab6145a894919ccf339c8f92aa689a3a450615c81d34e3dae17f3e29e0fd0a7f0825b4fb7a16eab0b32b6884549649c7ca48831eaa184cbd588eb4068bb005698d176f4592e9fb6fc3a3794130419),(67,8,0x442d6a64bc35a227c95e5ee3b23e0e4ba8569aaf98e4db46aa3a2041b0824fa3e1a45f7ee3232d4c896bb85cc52046003d58a65f13f0902f8aba3a898d1e9841a54ce3365d4d410646b9c50fce28d11b57a833ba6308de966a2e2ceb5419400cc088f4182c85f574100b1ea4fd741728b93ddd2ba04b42815224182a9a0541f3d5778ea2100978a6447710ef6b030888a519d98b6a7981cdea4e30a55efa28ec2222f968dda20f5)]) := cp c134 (by decide +kernel)
def c136 : R (vc 136 2609 1755 12 [(0,0),(1,0),(0,0),(0,0),(0,4),(0,0),(0,6),(3,4),(1,0),(0,0),(1,0)] [(3,2,0x1d62154943d03fd37f3f68f933463f8fa93e8ca9a43ec62525f2220fb54e9184e46226f226268c08c19212b5dc8ea69775a7c247271a4393cc3579e800a3e75ec5b77dfa1055a37a5092713e022416269913184fa151812547cf3419c54625d907037f56f0239f05a817c3e501b56959a84b64455b0325d956b26d01329b28d8c71792820ce9c04549746351008f47f115d8df6c44f634a4f77de2633a45555f20b961e64985056037213707575924f04e54b8a82575154777194df06922d32a68252c3d858b0eb17a8c2),(5,4,0x1a084b8512854a688123130f7350c2a0ea021661f2831a0f75528181b2b82019589223612ea8092d190347d1527172e05b51832a70d44ec9047c121f4b271099670c5570113856bd8cb2eb3165474239c441f471a1398c34a8087284e67f21d42f959c7cd95b45f3074f120e5144105ba38a2fb82a26d4718d22649f59b25b94f30c890ba144470b74b64f04ca0fe5ae1e209b3360217ab1e55086e24b83ce13d8e78ab7a469a2fc50d33b40c4721a12377659ee94270219d5e68280be17e2907302f131b6c934e61f054)]) := cp c135 (by decide +kernel)
def c137 : R (vc 137 461 252 9 [(0,0),(0,0),(0,0),(0,3),(1,0),(0,0),(0,0),(0,0)] [(2,1,0x5b59ab1d3de45c4aa065212a0a12b1ac1ac9654f78781159e1c121637a2a8d80a6e28f81e70d255b3d72b24b393206575d2a22275ca17c71669cb5574b16f6ccdb7089b193d7cb082d90c2c20419c80481437d9213c0e81f860b4335e6f2c1d196833b9bf3004ee4ee3875a1d3f13f5ee24522019dbd4150c409e7f6f19cd5e632429a212703b50e76d8f85e20e189f6271ed32f5236c5932),(17,5,0x77b735ea00a87171b04fbdf7c94162ac5f3bdb5f919c2b393c2230741ee8d62336e1d05cd26ccae174eaa0aae5c491acdc28d93415b43a3a4c4382c1ea6a514a594ddbf92ad26a2c5f42612c6b11813339521a74fae10be2bb659c5c892a2432bed01d85ab1a86f6bf2c24ab8f36ccaca053eac594a5bdc9fb39f0b29a696d9c4bdb35c2771d4563e6256baa4b557e3e9a4947a951e4260e05)]) := cp c136 (by decide +kernel)
def c138 : R (vc 138 461 82 9 [(0,0),(0,0),(0,0),(0,0),(0,4),(0,0),(0,0),(0,0),(0,8)] [(137,9,0x13aa0f18c2f430b384a04c185a48824b9f9aa36c8c0c401398908cef7ca05efb1c07805773edcdcb921c14d6d6f67940d5459c00ba8e2603d3f6d97a1b99056b6176491122284fb21bb46a73458628c505ba98ee7670991e827442e185066c0b7032b332ccb985ac63328ee41827f3ff2f715a199a0775f955a3af479f1ec0e0f88f787b9d1354602e19b6b2ef81546cb57750dc9b952b32752f2)]) := cp c137 (by decide +kernel)
def c139 : R (vc 139 2347 787 12 [(0,0),(1,0),(0,0),(1,2),(1,0),(0,0),(0,6),(0,0),(0,1),(0,0)] [(2,1,0x1bd4670686516054466821be47c8fc6e721b1135485d73925fa5534ea3483df22e4d385e0268aa6378b233468a5459248095d58ed83a4e539e0e43f91e66864a873925b8140e45c04bf2d63a53406ec7a069a89088502a0ec4b10170410b111d3003ce2497593557e138a3ce5752bf7187a22538998bc4986ad74a6f042267042f89701856553085a12433c19b48b46963618944e4e68ea78756b0594ed77e60a5f187507c36885562062856f8803aa82c8e876973d5171956df3016916fc51c5b75ea1a734a4957918465be6ed2c3),(3,2,0x1aa26c1ae64184885b5276eb8588d877d46151402a6a949f4fe2ef4a64256de8490983938327196528566d843567878054828e75552c50f7d08a27cf7fb0422de15206333f7fb1d460963e72c6e500f1fd53f60858b43636763c6d386221f44c12b8da4500937378476319250e57a03db5032cc4d114e87550857b3cc0ec26178b9021cf0ba33a46d6761d860c8a25b58028ae5f10d418604f7ac4f575e07a13091a5856c10d92e04ab18974585c1636b720b71f2073365644f24e62f942d03c14956591c78002e66d1ac35e19972e),(23,7,0x4ea8c434e1b14487ec1c937d6c749909550f62090248d21072381361d4be38e31e1294388b00a73b49248a547d4086b022d1a85542885203a30221944be90d42078a3022b53f13cc6267c32335672677a03d77c67a682409a13004375263e2c355132610d21a1702762283e85b58398f816d2bf37b6872ee3367540f117b80d70e63b37986a39f0255481a37d083911a8490f78102a691982171f26a80432978230f0a38946051998ff7bf4b48e56563de0c587234516167733f10726c44066008b78628b15606c06f8d53d62585a1)]) := cp c138 (by decide +kernel)
def c140 : R (vc 140 1571 1374 11 [(0,0),(0,0),(0,0),(0,0),(0,4),(0,0),(0,0),(0,7),(0,0),(0,9)] [(139,10,0x1006e4b423bc3e28489eb668763e60018c87daca14130fc6f6154b2a9c1ad02f2f51882348d7a666d9754f8ed311f5a784832aca6365989488add516ca21d183c9b3b1dd239cf8784f4a6c02b4226001b6c51470423c775ea27506cdb0e2705ba07f7991059b98c2e71609405d8c4311d808e41b2e5f3074ac25ed580b31c53d5961c17428ddb731f9c18358f334acf7b94ea0974061051a867a4b041158d6eb581514c5b4f6aa9d32b47f5d64eda444313d3ba473949a6115a51ae599cd05a)]) := cp c139 (by decide +kernel)
def c141 : R (vc 141 647 90 10 [(0,0),(0,0),(0,2),(0,0),(0,0),(1,3),(0,0),(0,1),(1,0),(0,0)] [(2,1,0x798c7849248ecfa90211222182b49971a46260871c66d01637578a49c5d47b0b59618e2e1d24e1e62299e5186e4b5359d45b71cf80697097c2d4619d6565319c2e42d3b759a123caf0f9fa200b5814978896464d2f29a783690c28c3e1b9528523b80d0381d05441324f09e7e5d71a66b2a91156d5d7587076c3d3a8363927b079961fca25d1f08dd239299857218718060f0992a83e811e9666831f2056067e3b5c40b0a20b9897f022272661e92c),(5,3,0x83552104219c4b886cf6559308ecf4651d10500e829c21465162a0541cfa7867b491b58a1d15d8bf67e306a4b873d9999d21768db0f0bd1b6367c48a9d5a7090450f1cc1717e315555bdb55e9b01d83112d8556e0e7247193d1637cfe449928488602a02548b2470e49498d6b8c074e759193d3ed797358d6f992055241a5e2379693c083854ca3247403e3d935802f604421c73fc316a0ae545652b1715cc1090c861823e78d725623b359a344457),(7,5,0x61d6b911bb0319f82cde0b5f71d0ab0503171c210e8c37c4143154e26a682950492ca277a825463d7582a94c591a8835e04c824df40c9f4544c5d24a5fa697716a1288c2f1d683c004a0c39a500710907c8048bc1e0bc66751e195646375b5668a98aced0351941dd70626a3f90704c2476a403be530b1006b18a7b65c4b0a7561120b1fd70d0d3a90b151f70052f3dc45491eb439ef3697a950ef756756fc5d2817e64007009882ba387e08a6e113)]) := cp c140 (by decide +kernel)
def c142 : R (vc 142 2069 444 12 [(0,0),(1,0),(0,1),(0,0),(0,4),(0,0),(0,6),(0,0),(0,8),(0,0),(1,0)] [(3,2,0x3df3a012d6e054c5966fd4906bd6a631913f20464264b53242c10780b13b63f05560e2265f22da1296cf52744b7813721d81570d23de2461f37412a372536514a7b540678a18219c40b36008453d6383a74b85be5cd34730d0fd5cf3ac3464f04a966a6074a82431617d74c600145b5d56381ce81012428477532319408374c5005d73aa59b70d4d641956a0d74d15724ad60034f2ab13e4d44942ed3f639972d2906c64326933655aa2cb26525b0f40c025a4802c54a52152c339b6314613106c00cd05f02775105836d32e61a78d23e26254e),(47,9,0x2ed13433563010a2231d358777256216e43b6c370051876a1784700875c741026d14e1504003834da6c87482e91682dd2eb3c56ba2874266ae2792022f73110a324738b59560c15256475180b0d260c64035e47c4f530509c4f841c1314f718e37f62224f0fe5715033c97a52620aa7c00817146dc60d6ef2d73244d31410ff27a4de73f3f95c010b02a5f823455d6046813d353054a27a38f7286a76964fc13245c0114da3a356e12b1dd52b53801f6b82825d628a20c6cb4b33a524c4793fd7283cc6956f247e2a71ad3b46370b03eb5f42d7)]) := cp c141 (by decide +kernel)
def c143 : R (vc 143 227 83 8 [(0,0),(0,0),(0,0),(0,0),(0,4),(0,0),(0,6),(0,0),(0,8),(0,0)] [(2,1,0xaa42d9d402cf7f7f5c2f8c0db43077b1b86037a0641b91a0e0627f942e7641dc5f57dc8571646f1cb5b4a124953992ab95255bbc07b2ae73de4f94b37f4ba5bba3462447c4c812949a1b1d4e736300911577489b257d8d2adccc2e1219784151729a65d740c8de6f23b4138c498d4c4373aa40d522aa8c535f7a60a571c23cc40f38125148843f88c84810716d36),(71,9,0xbd90311a2b35b983424191b23767158473d858421c8665159ba00438218b228b61846e63cb98a13b5cceaa07170c640bd47502c9b0c8a35298bdb12811c95fbd2ab03b17d134d69c0e6e96b151839786354672decbcd0758de4278da76bf859c740d090a74529900924026001c09aba3159459cb6f1f31980f4c00d7d47b8270c719de3053d11432bc7b387bc9b0)]) := cp c142 (by decide +kernel)
def c144 : R (vc 144 367 160 9 [(0,0),(0,0),(0,2),(0,0),(0,4),(0,4),(1,1),(1,0),(0,0),(0,9),(0,0),(0,11)] [(11,6,0xaa2a33b621c52523d131ccc65ebfd92a86f3652ef6a4492c55a480c2613d83ae0551762b52c0b17247142bf98b99ac59704098961155b6947a14a756e1e165ad8c3a4e5b834b57396e38a56fc1dc727131ba87376e83e4c5a955197f4d6ea8639507a19d18564b9c99e1d013e6d687401f074564403153662a4bc7c3f43be45d5026ba1b2e004a38472839c68ba1b0685ce0040336874ea444a64d53a2049912b),(13,7,0x4f5ca113e22559475f1bd2b3a4218d71188a53ea86d218ea24da5ec4dfcde5633842497703aa94c809696e9600d3ab8f8141cc4b5da6a584ec1561bce4cdaf16a3c7ea5c087a387849de4d91f13571187c164c07c553ed61437ed34685006ad462bba59361c22b586c802a5d92e5eaba1ce5495841829b348474aa27540d49236b5273aa510e65d1a8e9e4cd25ee6bad11d7e7f13c2a7aa68fd852d30a5d968ecf)]) := cp c143 (by decide +kernel)
def c145 : R (vc 145 2383 1853 12 [(0,0),(1,0),(0,0),(0,0),(0,0),(0,0),(0,1),(0,0)] [(2,1,0x1d02e03e96c238b1418c52c064d8b18036865f38762020dd5bd4c446f5b13c86cc21e69a8e869a2483bb39c34915d2542b46bf7808b920646d41a22143719c3712004d965994118830233556a08e1f14608086874b113642c3511ff2e624d8b41803c31758836c602d85891e31656f83f4e771b52090a75193b90090e3da83e18c7ca1235500ac28e9200604571467ad03e2da22e5ba8b78ea42173b34f94c4b244652412f3577d343726274509f46e8f824f48610b7b070375f7d47193cf1105a78ad9472047d38d32288212140755b474441d8ed369647),(3,2,0x2f854d1199414fe3647183323895fd6b41d632090d6a44c668b53a4022ac5fc56564e3a96ab42844f08b47734b3765924bd15537a3eb32d90075b2970e248901026c6b922a5642206351ea7880a17fa15f47c44a10f3445855741397a79026592ec3542b18962ee5d20b864f67515a8bf4a608f1392928db9194380b58ab7885461c31421384f839e3238a73ef5352106cf03300e7fb62967b81a70d4f03db36413d62756b8a583b11a6720893c31e589286b5231d12013a56148d16d643d2546713a412263189581210161f13f2bf34742410339642e417)]) := cp c144 (by decide +kernel)
def c146 : R (vc 146 1319 1050 11 [(0,0),(0,0),(0,2),(0,2),(0,0),(0,0),(0,6),(0,3),(0,0),(0,0),(0,10)] [(5,4,0x3884291c1a0bfda312121a25851ebbd73cfb626090c9ad0865456193251663a1759d68126a67539754ee425c343628e546fb592669c9c027f34af28ed93e9c2d05bf024740f5d860b0327180218557ab3d40f4527a617a819463186e140a68950ff09d989244440775087e03d18c2fb6a035a224a50221dc6d50600f289343355e3238e71970d2c0a83c681400b267ce74d5344200fa0fa1e58d96a7b2cc4b99faa28cf4414ec9da7b1848845c2e5e23ad897055474c3a0d7238cc889474934b388d7e53e8f0c43),(29,8,0x17131c4ec84128834bda008629728922fa240333e97da0d3ed0e4ea2a02d43b9f0bca08b4517dc1e96e83478457442601831f408332167471540ce9d40db87ee10a7c5d8842ade6a07530948e34f796ab15aca0157c545f18e91c73e5ed4c26b0740a4ca43630edf71b285f035e710c8b82a07bb0a69e7bcba45651631cd610b5fd261c1afc9dc12a4843e9f4b45ae04a888cd01d4448c4b924046e92328648bbc72c2dd8d9de4e076224c931b72823e3599d621a359d696c3a9a1a150ecd08500ca01438827d1a)]) := cp c145 (by decide +kernel)
def c147 : R (vc 147 1523 616 11 [(0,0),(0,0),(0,0),(0,3),(0,0),(0,0),(0,0),(0,7),(0,0)] [(2,1,0xd3c592bc0c64227d006b1a53de86fd0e4e0b544f6e259ab5097e472c2dbdaf81652abbc3c8fcc6391800d6319a1180d456aa6a489bd458cf07b3fa75548c1c8f4e76ac45b2165c1778d563a4715fc228cc55cc818ea22f8803ae5a740edbac6119d239cc34a32120526d7a9974f0bdb919e034c09591a3d10e939101b028982444a44ac4789b7aea2d27aaac8a85516a83733d5faea9671a2c3511ad82702ec6f2e06cc0c169550bce234b62ca3fb4f07285c60c18d8e856950ed2179e44fe0609e29c8f908a75cf5),(73,8,0x24686f1160b18fb63964202d51a9930d04fed097102a4aed825c516af68a4796b54802fc1b694eb240f5af1e0a14f61d039ea73476fe75021afd55c529e5c5782e6e88c3aa97473c03c0b40ae2a148192b94b02c54f11f0627e55736280caa81e3024e6cab380746ca9989396e640555eb22a06cd6c9b8c15792953b3d0f2649a5da3172c8345db1e5b092c256ba8a6d6ba2084fa2b445769af29e3981898a86c549e319685964a1554d68eb52219ce4ee3053bc33e692cea30af6ed60d62053fd09c9dbcaf86c99a3)]) := cp c146 (by decide +kernel)
def c148 : R (vc 148 1231 657 11 [(0,0),(0,0),(0,2),(0,0),(0,0),(0,5),(1,4),(0,0),(0,8),(0,0),(1,0)] [(3,2,0x348d4a752df298eb13d66ee48633a8532459931bb311305e91d681107ddfa1a900f6229a9c01d2dcda3dc33c5cd6c9486887318a2d37342ba132ac7383cc2b23081cad9d311c35036c5ebd01aef65813558e069e2a9eb0f2e75db83e1e05b89d09e78e4ed2f8cb5607b0c12b6796b1882c398ac4e17b9924250311cb5341cce9ddc0f2521d0a498728a9f91fb7713847a108f097514a10a138504342a1b683cc78e822f14284a0846e72f18cd697a6743903086304ea58b014488af44faad432edc146a8395c3e0152c8),(7,5,0x132e1034a3b0d48b71da97285c33a8130ce3193c6b5d06517614e7760685a8c447ca3a5111783e7bc239c13da68d1b4b3544e29021fe314f3595090100cccaf9b25a20a9c616071519181c7968c570cf1a314b1c8bda4635c168c01312d8401a3380664d91c139c29e8654415c8ecd6c0c8d489326452a0b632b94bb0c898c72cb01f35701ec18adf7480786e9f495aa988cc1e92e84a308370da9055a0415b8260309f1895288758d1016bfc6fb5399b3087a8f2824d012d11c05f251d381533a8620b06827e17982961)]) := cp c147 (by decide +kernel)
def c149 : R (vc 149 701 195 10 [(0,0),(0,0),(0,2),(1,0),(0,0),(0,0),(0,6),(0,0),(0,0)] [(2,1,0x6dc9564de32e498430ec55ca00f220859c993a799917c4bd86511103fced1d80d46e2f8ee297c4f93862738d4c4348203c3f670f08aa188aeb5438a9a9445929b725d8a50eae69e5e5861998d1758cd61253f051036ae50255887917421d85201387bde3492825ac837b9e50e4b11711b315637e914711880bcea7618e0857c46d8d7ee4c438455aa1e9f13b97dbe4f2207bd350614d46a625f40f6b2038f12774c346211ea7db67a9c3728670410f9b28b1cdd5a285925d9c),(37,7,0x260cd8ee5673d653be28454432488c0cd589ee0097853052764b289422260c1d5249aa9ae2f14262a399268dda90c4e1417c24d808310355ca56b80b7cebaa5e514e14976273a9c490c2941e4a29acee8d53b3eeae658036d065a1ceb62cf11fa7368e606824a34a971d4d868d460fe74a2a007881b6fd12abc2d9292435c0f6e19629c438f5f7355b64e51f7408f3b0716a52b7a2b952d8c880fc030b820c74ac46311e2044538159472558b719f5812449020c4992409ccc)]) := cp c148 (by decide +kernel)
def c150 : R (vc 150 521 100 10 [(0,0),(0,0),(0,0),(0,3),(0,0),(0,0),(0,6),(0,0),(0,0),(0,9)] [(149,10,0x81588bb119ef4f1042b4802ccbc3c0b815d047289880c0712c7823d407f193795920c4bf12cd4711722794a1041f245202b861789db0ac58220d234d325dc774d9c144968011c944c9e0b022685302259e508766e4520587b0d5cf0810c48dec374031d9a17916323c4b784bf0909610ca3285a4074022fc282c1b037c605f49a6b59b2c8ba0d1624ec900d0d66653b0544160d2b6992b080850b873310aa6e1b57759e1b40309009479d203c34255c771cdd1ad730505d7bd51)]) := cp c149 (by decide +kernel)
def c151 : R (vc 151 563 196 10 [(0,0),(1,0),(0,0),(0,3),(0,0),(0,5),(0,0),(2,4),(1,0),(2,3),(3,0),(0,0)] [(2,1,0x3a86129226264215f93849c022ec350ade46fa3226160450e1178bb12cc0408812485f01e147fc6b1c9e94911a695f50c4b62dd3f2bd4d8a96d729e050c2a0e88087c0d23db4181ea0a62450c414746a7ac883c9477f825761634e197456005b0e97a0a75417f078a647a3268c60112316d4d160192791295dd0c5685c76507491700a1d04bd94730981e0fa7198c0ad5204846171c8392316442b02a1721d8576c79565216b9d7548bb644bb34cbc6d5a9061df25d8343d672a4eb),(3,3,0xcd7c240474ad605f57a2e9b675dd98a63077d375f17c888bc461502899c29d88084ff768e24949d0a1fa6d22700d9b4f50660e2017c6905d920086d0e4d0551a9169353561c255da7b9d0809492856f65515639bc26d781ccec8a916895692b07b1004d82d090b1153447a5a87a809a321a1a25a02281848ca00440437e0f926d126a9012b854421b52013189a244ed7523ca8590f17206a2e930535fe87dcd24dad025dd23cb57fe2977d5b2359966d210200b3294c1dd3f7299d),(5,5,0x3a9453fc16016305d47874d9d7715b375615f62f69d4f84d317421407566184a481d2b09cd07807d1ecb116dae80dd86a80555de38ad7f5c5ec531040b4ea7911f7e03f5dcd33fe2c189b32c95f28e0e649907054b5486e06810358034f42c155244197f6f8422657c058134288e01605284a75421231dba6595e6294b5897c395f7271df5e920079f7319e10ac483cd8312d4d2e80f7cc956b5311f51706c9c52d211640f201dd099363ad1a15d14265a88152b3c930831d04d111)]) := cp c150 (by decide +kernel)
def c152 : R (vc 152 631 222 10 [(0,0),(0,0),(0,0),(0,3),(0,0),(0,0),(0,6),(0,0),(0,8),(0,0),(0,10)] [(151,11,0x614a42d5fd9051e1f7c8ef7f1f957df60986a41c2d4e1d843de1335815cd0f96dfc84c669d6237262d221cd866596e48e694d237a2a33a466acb316d48725329c1d53d53a6fe3f9685783815105ca83a234510a0d87924c12311f2955d647e5874dc33a4a33d60136cec6fc5e3ac62470bd0a833744e913cfe4546958e1b494752adb597e640b57331988545b53c6698c4c92049236e4f62dcb4a5e600d81819233ed846657a07a26000948c6238c624610dd1123e4dc8787d514a9fd)]) := cp c151 (by decide +kernel)
def c153 : R (vc 153 3467 249 12 [(0,0),(0,0),(0,0),(0,3),(0,0),(0,5),(0,0),(0,0),(0,0)] [(2,1,0x280356d8a121ac28e470151605b362d72c7f792801aa84b857f1ff0184d5a5cd72835d16378a4490e69f5091a072248758127e44bc30bf4777d2d2406d460985f3286beb3938bd284e414dce199d0934b91514cd6a8b35575bf62fe17811027f2577e09f51fec7bc0ecca2017502ffd740fe6392db17e782b5c6db5975d22c0175d2da700fc3165630ab94335e16c32d47932d35c50043d5b3b0b5026b10057f1d0916e594bc1ba52616b6723d251099c67109fd5c253e444b8b73720f2597cdb897e758f9c82670f7a9fa438a2722d427092cd48dc8c3343f3b0e8fdaf5b581f6288b1a),(19,6,0xa4d30077f9586482a25ef5a7c2cb0f9cc5b949c4634bd79353ecf5168a1058c19f611c0356191fbc08f0a5ab15d05bfa655528bb9bfa910442ce2a9a8fb25d1c77222d20681e1a8b379c90589653c2c382c155957eb5c12ad1347ce8214ce62a7a470524954067ac1b4e896c67d691a79097cbd4126f901a680a3102fc52b743786d367f03dcdca12a0097e35b39a1b0771021cf7b37ca3887334c9200372a7dfbc818f3364354d2bc86c57624bd4210abb20b39093211208c3ad3f378ca4cbc3d50b216f6e11472bc528b8f739d017866eeb069527132d490dd257d267f45617861f1d7)]) := cp c152 (by decide +kernel)
def c154 : R (vc 154 1693 547 11 [(0,0),(0,0),(0,0),(0,3),(1,1),(1,0),(0,0),(0,7),(0,0),(1,0)] [(3,2,0x69933f34a67be4d1cf661234d8a637e043f084388cad9e46f75ef410eb300360094d0cf73247b2e79f23c96b5cc5caae59e6256e8b7723ab29182f5711e47cd044a91ce7161190c5b214c1644d65386d2625c0d3bc37816167369ec064a31ac366740ccf1c602bdc9956a5d51839c2e672ae81498c3770213d08c382f9d118ed5694a1bc0ab752e942e53fbce9fd68b8531da4ce239d6b9511448a002d9f2152c2a7af21f6dc55dace9cba7e9c962e05d4e5ba72b36110bf50dca7b33b644568293ba56d9aa0ce56ea86a5f64aaab9225c8dd),(17,6,0x4f12f485d02b6e00cfe08140638c27e2f8c953360c9731b7bec908f0d7878665d9a34444a74f3580b536bd6a88d42841ab8bfd348bf935ab170f6f6c41341b38fe87b2a8359ac319516d2f59e44b1a2955a504174e5850e6a153a28b85208b488388e53cab70ab70637b4b3764165fb9b2ddd0f586a7d82821131b5ca52a18091dc7865c1362443da69bd310d7568cbcd7446aa8facb6bd3602b68e51cbc9a338fbbe7cd0a268377a6e5fcd2170ce0c1ba2a046fc04e9ca8c9a1f7aec4d65d0e9379c94acedbdae5e0e82e9d069625dc223f4)]) := cp c153 (by decide +kernel)
def c155 : R (vc 155 1283 908 11 [(0,0),(1,0),(0,0),(0,3),(0,0),(1,5),(1,0),(1,1),(1,0),(0,0),(0,10),(0,0)] [(2,1,0xce93a43ca19c334230059cb90e242724a084140443e4c8a8134c3e97515050c0f9678f51180e8d8af27f63ade50b30b0f65242c8020725eccf858a435330e988297a028f35540ad620c748238d2a1d531a2f87c38611073a37cf58346cd5fb453ad3926480c6ad1ce7027298634547a3a88e4423e23d1eb2101e1db960834b12b3668e9cbcc9227687d13c617dc8ecfe4137f07e466b4c11140243b96402558ba0085fed222a0216ba1000791f1248c1c5b71464d41d7a644e4c714823b9a8f85e8be993c1edfc9cf1803d42f4765de5406a907),(7,5,0x188af5820ce0548a7618ff4069eb1ea5ec0dad00a2e75a4afc53a045764503d330d473bb1a06056435f4c451a4ac2c99100e6d4844d67e9911df76a26d770db442cc0d1a659ed0d44e93e3393f0b0357470c3481881174be001c061466882ecaa6ef28e6537900e835c2ccf4746045e9749e0a967f9d49ea71270ade90a222048990881ea468490628c8bca720673e921a385dec065142f720c4ca039805c9e11500291f0b9d63ec9c5172379d157eead68c6749a1c5bc1102ee8e1eeab119494046c3d56cba021341154fca6b8020d8928f02b1),(11,7,0xd889a718418c008596e2b84d14818d0ac7a99d0cc849411af38cc0149ce31f32013b8a545ae54e23466b5119cf016524df87ecb839cee1831bd024198611dda02258e000a242cd49c96e3ac81c8141f41a9fde1cb17a67c501c8b114bc81003881d0e409cd59fa5104b12a148e2a520e979d0586c49e9962ac97a2c7b48b2238805e68454521c2e445d1122041ce39b241d5d0f5d62bba6a21b1acbda5829f1ea1540be0e0ce41b47f2188aaa34bd40155ae8240494231ca6d324a499ce945171ff3c02d4bd6188c96a2d5188b610e46109e8a3)]) := cp c154 (by decide +kernel)
def c156 : R (vc 156 337 12 9 [(0,0),(0,0),(0,2),(0,0),(1,0),(0,0),(0,6),(0,2),(1,0),(0,0),(0,10)] [(5,4,0x4fe4ef31c3c846277b5017cb55bcd4521425a41301e458be3e2f343dd24ab2b891e8ca4f38dd6a8911c2905d20a410a89568525ce28538cb65e50c7006889b4bcf0cc72be83d0985bb86a888604a6f42741246d25960081cf129c1d607a781794f1b5f0b9220e309da4f22113003b1c144386a219bb2868da53ae14ad352aa13a7e292492eb489c60d08a91cf1eb1d5417116ea7220048c38fd2526cf1c4fd56e77899068f84fa1dc5503d0445a42),(31,8,0x3309f0c553955405a53450c6b6e402523c3003d6c6322c88f5415f860162965c55804f56c043c1a14b2c5eba38b90813d4abb8bb2a26049608e81c8d4336414fdbf357a525e91b823add5174c3d110bc5ab354e9a3ac05def824caa7cf5560f940280889c5c72579120c957a0c432ba0c0e14a5f912c94ec95b08db024189d17ccd73b0d780b0d50c40cc5ed31a6ac4ec7072c119532784d214da6f2a753680a9c43d1039226507232126a1819281)]) := cp c155 (by decide +kernel)
def c157 : R (vc 157 1993 595 11 [(0,0),(1,0),(0,0),(0,0),(0,4),(0,0),(0,0),(0,1),(0,0)] [(2,1,0x42ce41cee0195d2262804ad8dc8ea7c6f3988c92731c1d3386cce84f449b2bfce98b419acf8fa6372b357b9c8e37d4acdc0ced1a3869536e060cc9991968b1893acbae66ac343c6466d384c2d5bce472e473d6442b7c6ce8520fc2e06612e7d871444a6314bb6e7c67bf2484cc00192b9742c77cdb3a97bcc600b36884f6313698b3207315eda9149d47d30799dfa89a1e2c3a6cc0c153a85705af0adeee38f4dc7a98bebe85e1f3c8fa26c9eac0f8408e9cb0337291ced59abc11a6486f342aa5c815e36b6ae0584e708a26ac456b3616045940801fb),(3,2,0x88afbebde33bc23257dbba4816be59b0c16cbc5db080e67a19187c2acc23b015a05a04359596fbdd3ec1d9dedbe21b78e93b9e2b2d4afae0b1c20333b485c339bcdfc833a5e23026b0c8c22608307c10ae3a26819e94157d17756d25b76753370bf9412d3a439dec1922c3d11035acf555abb430d248ad1efce39b39b6eb2cdc72f0da28acbcd75eae36d6b6d73a41f551ff8827a49cfe336aaa35dcecf01130f5705ddc37e56c5c21843adf975390b30b016f1678d37b25565e1cf6be558d0dae1c7923e830ae8da75655185b9838dbb09584095ff53),(13,5,0xe82a4ed89d4dc808e69f740a3ee0e1f92e41b89906bcce4827410a4855e384f737b1c022b703bbd2c36060adc3aa73cfdf635a67a822a2c8e6965f265e25379b95728a1217abb66525465464fb1b727927a4c2fa99501fc057a76bd1b3edadd08be478ce6893a37bd098ebb8264212bb258f701be79aef184b283cc09b4e6550359fbd051db96dac27c433e3b2e97d175a7d1fb631ae2ec55532a095e8855402ef4b71e92fd2c4d5d22fb5b012635b3c027f2156c326dfd4a8e93571f01b205ea3e9ed0d0a348abccca022066d3bb9b4a24b6638f2635)]) := cp c156 (by decide +kernel)
def c158 : R (vc 158 641 519 10 [(0,0),(0,0),(0,0),(0,3),(0,0),(0,5),(0,0),(0,7),(0,0),(0,0),(0,10)] [(157,11,0x67da6a3b5056885e8d60e4ce7e8440b854ca1e2398d4d03965a3349f6ac5f5294401c4f144b883d5a721624d630064675113b77141360e1961152f5c36e04f0103b65940165c873ddb5fc0983e1f351059621431e4d3c2102447b0c04b33a765d6619921c3a1401399f4b9617a05a5bde89d5e33e87f319062c01d374e9144b37924d5a22476c6e3de009920217cac7194163d5112d326602e3f5127f0eb4957b7a9c879cbb3503b330ea214900b0f86ccfc9049d1850c2802895c467059a1019b04842)]) := cp c157 (by decide +kernel)
def c159 : R (vc 159 509 419 9 [(0,0),(0,0),(0,0),(0,3),(0,0),(0,5),(0,0),(0,7),(0,0),(0,9),(0,0)] [(2,1,0x1f2dd6715f6d3c0b0f797f3a3888b650d9948ba1f46992f746561ec47ccc94481d059a47f4e1f8b01078bf4ae8babde83aac6fbea742eb6d57041eda987cb86de3082917b9f3408651ce99115cb2bf11068ea6cd461322602c00b52147d48bb2355396f4fa2f26012bfbea27102e4cca77692b738996d9ff80248422b535802d50657878c3eda6dd157a7e947fed78b5124d285e219baa1b969805880e4b1b74219bb37964cb027ec19c25c0609fdfdf4794),(79,10,0x1766475a22d782738df83a88ad942192b6f7cf66dca8c254a9f868cc5ec20458d9d3d92245225a601cf30cd396b2b152f442270466fe1ca160c1616141dcf439851cec99c150f72c4794d57157248e4987dd2c1d8ed7a3c9124c78795396424bc8de93cfb36a5c6b2dd507257d312ca1449e924d1c09a259a539547ccff3bed8339666968606519be1d4083c27a90f9e6eafb348ccf1887b41ed608bcf89199c18ab94f57562a7ea2885068e43f8f913d756)]) := cp c158 (by decide +kernel)
def c160 : R (vc 160 277 230 9 [(0,0),(1,0),(0,0),(0,0),(0,4),(0,0),(0,0),(0,7),(0,0),(1,0)] [(3,2,0xd5a4a80e388860c70b3182eb3099dcceb5596cfe6b7b200510d4eb0c1e4f3393052c61b91c14e0332e4fce6254295e037d399fa6a081206e4862059d87976a0030cb8404c783c771d06e6c7e3dd8c4286c02281c2d23026a1319a9308564a853a6c1506a0c326c43d210808b7c60b0152108212350750c374b1c1c0627c2502865854052e3c080c8d0653b0dc602a632647b0e1fa21b6106e28d78eb2c8a9b6f37b2f17a813f985fa7b10c51f02d7b8213c9e),(53,8,0x2d46ad17c19dcee7836136d6021d826502d80d08ae34a64a0db59300783375040d64f738b9caf665254ae572a00c50e51600ca880212a97eff38b9968fc6a365329e07341ca037017c76e66a984a87063289e4122b0a158d3533e55a6c379a0ae035c2c190ea6042c2a3137bcd0cc77336984b9552ad9e5439b8d1ed14aa356e50552ac485a880cdb2360fbf488097d42d50061236cea5f60bb931042a08064157f108e3054b9f9f4668939490e65fa2102dc)]) := cp c159 (by decide +kernel)
def c161 : R (vc 161 977 799 10 [(0,0),(0,0),(0,0),(0,0),(0,0),(0,2),(0,0),(0,0)] [(2,1,0x599222bb7fb8226a0cd4769ed520b5550beaad9e10fbf02e06274a67a09eba30063c3931d46d5a569c066930c8a09010a61490cb7649693fa35154d3a785a5174a279aa668532de9f089ac0e65f590358e42bb330fb0bbfe55022bf150e1e1d061f1a192a37a746dd3d342992aa13f540dd7990ecbcb4c8f0f87b3ddaf9cc0fbc1dd4f363039e3a89518fe8cd5d5a6156fea0fd53bc6ab6864ed1e7620b34b679332719dd696f23e255cd931cf1831e7c317e8c087c6a380db92179c842bdc5cedfba85bd68e4847),(5,3,0xef2eb5de61aff4411cd7b29c6e8d8849ae73ea6a465aa69471046e60d071eb7060365e16dd7df52891635aac8a8db3d41733058a183d4044c7a8b676122ea185adca45294dac296725ed82829873d9372196f436ac13f1a0b073bbb2dc095002c1a9ea1f2fa0157610e07c82576559172ef55fb996bc4afeed148e799e08a539bbce45d369bb49521833d8347ca0c9bd4a7f4f9b451b804f3bce5e1d6a7001f0c8163b5a3a5c11f95f5972fca4cca5386f809d3d445efa3a026a9e27a88dcdc214fb8d2b6308fe12)]) := cp c160 (by decide +kernel)
def c162 : R (vc 162 1723 913 11 [(0,0),(1,0),(0,0),(0,3),(2,4),(1,0),(0,0),(0,7),(2,5),(1,0),(0,0),(0,0),(0,12)] [(7,5,0x488df8d41048f63f8135ad458da0c00b8762318b4fc1c9b5efee6042b07cf9b3ebb69f91c276a65d3286703a9a840649352efa4d86adbc841d20e1cde947ae0665cb7fc9132c5b06caae910231ac7185091eb75845aa83216e6036b6016b723d9413ede932f8457b21baf6a1412d73168ffd9feab01f4a253be90d57adafe7b5ae689a868f94cf5a9089b5290ad7d0f49e365cfc5231bc0e300e9d8fb084b9b1914833121d764df5d6310b3ce0e20cca20ce544ece54d59b3e52340c27e4e03b200938de150c9d99f9642c8db3ce9ef07b051c6976d25c485cdfdbd346),(23,9,0x195c7e2c592b719012aa6b5de418da91961db5ae423e635642d2c3a8793cc99740c1a8440d6abdfb389839f92c95bd67eff8975e612b1d8fb6557943dd89c1c7989fc113351762bb62b76a4cba0e0a07a99a897fcf2b72b385f82415015ca93d8df14d63a19a92d0fa37ad98853d930140f18bb1226c0fc6338ac40eeb4bdd8c1ab6ae1ce813b34b0d542a08d98335292a484a5d4c5722314dbcb81cca8cd09a5a4299f8802ff233388476756b66d42d0cca2e00d9144f4064ec04a9f56a990908d5d49ad6bb93da5543ca99d8553242fa954648bff4b65d7fb9eaba3f6)]) := cp c161 (by decide +kernel)
def c163 : R (vc 163 3461 3094 12 [(0,0),(1,0),(0,0),(0,0),(0,4),(0,0),(0,6),(0,0),(0,1),(0,0)] [(2,1,0xbd91cc71961fbbd2e48cb6145cab527ac2880576eb6d2a6c2a4439b5747c94e9ab3d75ff51212cc80712af5cddd45430a415e4270d4f855704622cb2b6396699516e0707d6cd084e045c7790989c8002715b839ccaac230b7714a967c1c81b03061b5116a8489feaaa9174645e1d5148a2377c152721abee76f16017731d0889c498d64e76609e12fbc31eec8cd6c8fc409b337d111e9049c6b4568ba4494f70c79e3868ec9f71021e78910497e444418c08f8c85b40a36b64be6cc84aba5ba43ac5802f31d664e22eab353005c51991f842b069b080ba7ea2bccd63d0ef14ecde8cd679b0aa51c27b50952a30ad2bc422588c),(3,2,0x6483c82c646650fc8b2c043f07aafd7324b51df0744e1ab6a1c5a75407fb7b827828dd2d52a20ca2832190abfe720b8e9d52a4c4966041c0c12264d29c22a0cbfab4054b7a2c019f27e18e31b1e27d53bfd36283baac4383cd7d609b874d3cf1537c38157a4c10fc3b11cb7c6b993261d7ec0b645e012c8ab2b6adabc9fecb9a727223accd2a63c90636b1562cbf90234848dc67873845b21239e0dcce6cd66a936e07365361d47f7130962252c870324046c79fc669c28c07287c113901936c65cceb5bb6fcbde8ca04194590689391d4c235c4d615ec127e46ea1309ae7cc1efacb4458577f423e82e3763107b71373f01e1)]) := cp c162 (by decide +kernel)
def c164 : R (vc 164 2129 1533 12 [(0,0),(0,0),(0,2),(0,0),(0,0),(0,0),(0,0),(0,7),(0,0),(0,9)] [(163,10,0x7620a131b3825aa3c333301a4633ae4d900d01a37e4508031d90d56b208e11950433e16f02f3bd6eb72447630257631532502c43479e3011db10552878e13e67921732d83e2931f30a732a0b31290a670881e0b52981fb41113d64d38025e4c95961d113d05a25468504854c0fb6c64ab31267732028d5997480864a337b26d3193ec4636c784b2cd11525d48951377e1e70a12851fc7f85fe12328400e0811fe31059d6e47b74921e62005cd67a5f927e6fd7d320c6585e813b3767e769875b1fd7395ce6c01984b765461401b1fc0562076e755770668978041d05045069d5513e26524f21ca0e75bf5ed7e881d84c4782c86b9)]) := cp c163 (by decide +kernel)
def c165 : R (vc 165 191 80 8 [(0,0),(0,0),(0,2),(0,0),(0,0),(0,0),(0,6),(0,0),(0,0)] [(2,1,0xaf866995717d7342189aba62ab724e767649a77533473a9f464d69819494b592298aa9575b2f84b2ae1b7044a0af91a0757b254d44130f0683969c2186248f174e90a079be769c3a3c30a26c802f764d81373c547c06546d928f45a795789058ab2168aa160e566b72653d49904b59203d9c3e9e3a878c30963b772013285a0e5ab48fa30a9b1208489c117988294e869520949b3cacacacb4b86499a6a7963e1d5602ad),(41,7,0x26788c7e1b69bc2c48320c04642a400901531c378c5670201154b61a3c17812831811f4783362443b28d5a92b7b4a1b1a84d514f5a2e5f181b9a401f90770f60af785413033b9223271b0d2f57b97d994025027d3e05236b3c347a61b5215039b7b9b48c925607a35c0247074aaca527113f978395a078364a982526a52bab44160220a412b79f8b4668446f7397030b6032908d0f403369847c9a90971338b570a12754)]) := cp c164 (by decide +kernel)
def c166 : R (vc 166 811 153 10 [(0,0),(1,0),(0,0),(0,3),(0,0),(0,5),(0,4),(1,0),(2,4),(1,0),(0,0),(1,0)] [(3,2,0x2c0139a81b9bb601a47a48b3bb0b8b1cc406cc402ebbd444619398f1dd22195726b5094007668f1c08400864a728f1fa292bc736f017348e1b16a970565bfe69694f769c3f56128a72581588fa1dba56a8037cf76d689c862e82a3e0b52b834a56b15bc35855f71b9aa6527a46517224348fc748a2bddc771f968054524c302ec65cc4e6f49f9621169e1d48032144d22ac2f234da182eb7e01a5704c5510518a984e02c0d2c5764649aed2231c2804605de9a48cf93a6e137c5038db55a613559f759f0b1a1307372aaa8d7372c9),(5,4,0xdd60982711ffc6cc46a1ffae8ecad0b0b51cc44504bc67d34a9067a0074c37bd605870c5abaf3a66a82206c9ba9eb9a126b9b30be0f809f74381500e0aa028a83de441181022cbb06f13203355ee8bfed13199a14b1ea6900c06b1401a82c4cbc4ac4a992b0bca97dee6085d5b4287239284bd53ad8cda4c2964019655658a7076d96eae428a4239c843809d91585ec8a4bd635dda0daaa851ca3cc2834a0910b3105028de611ed6f798d68b28d20cd3912640a2e7220464c80ab45594302d4995c676595f46b0dd2463274402fa),(11,6,0x1eb27ea69019a98e5a702b7368ee822a05b0ebc0208a34a8b35814e07b0f4a103d5f636c42e05c119981e40b8388f93ec28131346ec05b132614ad55e305010786ce818e35562eeac5bf1727759950799421f04b60509c5692065fe2827cb6d7d9c886002a556824b5129aa58e9b4bc646a92d05662c94468b014645020a4a71e5a498d2b8e86ea7c4c9a0465dcbe5c99e56c27eea89077aa2442cdd8a68532bae5c7cfd38aef09a4c37023b29aec2cd77edc282c75b52462470e3a090a0ddf995445de1d589f6046f2522b142041)]) := cp c165 (by decide +kernel)
def c167 : R (vc 167 191 102 8 [(0,0),(0,1),(1,0),(0,0),(0,0),(0,0),(0,6),(0,0),(0,8),(0,0)] [(2,1,0x7b45074e77be8d4506b1babe79744a4c7bb43e8854ba33454caf29a2545c0fa6b685598f8260626a120d5e37271f81453186284317541c8914a48902670eaa638769a4708673b041b6b8549404475f9aa82e437b96a85e15a41414059a56689889268a90298d992ea314713aa1a33aa1b215a88f7295a63c46ae752a25664d32b06e250a0b572d0c56b23e80be0a0105a81a881dae638f618cbb1d9018271ea061aa78206629),(83,9,0x57a5314c85822cbd506b3e8d38a25b17499658ada7ab5f0f34637c18450a81722447bcbc8592927bbea0b4627a0d6f038cb9ad33aa1f4d0b15936d144c4e32b68a12837992a77c4b45415a878d943d59119d5505296d9527794b44a7169bbe232da05b3f53a168625075aa106f6c2c137079a7909a4e815c6bb7a66c8f22a72d97608f91123c0a2a81599cb3a538989152035da2034d0a2b0c0f5c5d34412c384b1e65821293)]) := cp c166 (by decide +kernel)
def c168 : R (vc 168 587 372 10 [(0,0),(0,0),(0,2),(0,0),(0,0),(0,0),(0,6),(0,0),(0,8),(0,0),(0,10)] [(167,11,0x2424650a89c723811e461b73ace34653b68cd87a4b32b97416cf4128016e847511e830d5b0694989d113982d5796c78e030257886e1b7d1a71c000929ce7f113004f512e38430110bd9a1948c2d9460a1853b0ef825d25ce492bcf01fc277a61f3d1e05ed3f1643d1d63d4d90a0b14e0c47c355f77ac7e279ac00c8c72a0c7b9d62c0f24464738cfb6062c8d0485a1488b6111890a858f7320c9054c068db78605473c303c07e0003659a2819a452182d8ee472186f3f960129ac3941c530f08658c0c5a41f0f76cd825f9ed5cdad01a2c)]) := cp c167 (by decide +kernel)
def c169 : R (vc 169 691 602 10 [(0,0),(1,0),(0,0),(0,0),(0,0),(1,4),(0,0),(0,0),(0,1),(0,0)] [(2,1,0x5fcb63043f0d54b4d47a09a269f8f8874074a2489e64394c07415796add9484717ba4001c9c004a7239f54a67257e3669e6622a2c6ed0d448d50d5d0a94cba754014e2197dae5eca4779e4a2a683e5752986c2300335e9c99e260d9e698aad60d0f7ca9b574ea6065c67e178143054cc53a59768a701b23f8ed8769e3f98aa427c7e4792a430b89f0ce8e856375a530c8226d3c486260603275d3493a092f6105edb93da835696ea5a037099855ea55e9f15583680cdc81e0b41267601ec3156d2c11a061cd661844f17f8519a39dcb3a172),(3,2,0x80503808fe1ba9078a6873cec5809c4c12337a57841791f05670c06649ad1f2572811da655b7e0373dcb84edeb379ea3d208a35c89e48744801064a16a8bd0ec9a266081d1633e804300ec2e2308f4bc79e350da5186e37794af4b9fb291f899c2c7d8e6a759403db866ab28b920291b08328f220a8175fc928471129589deb9de408c5b743ca02c1c221e7a88ea39564730d0a569ab7b8d40fa487a45f56980a557d46c89695417927856d3808d907ccbe190ad624eb941f77c6812f18d42db98740181a448846241e020a9e3a019c43873),(7,5,0xa21b510999e1e79d92b7cd6b3c8baa303f86c674a22d9856caa1dca4db958d8b01d218c1874042888c32334df3b6204409c55226185d11cd634c28a171df72a2899aad3e622a627f40c866356e5911f0329297d09a1d3c2d97f4494d9228902a7f14492629cd3d5954f8aa8e53e0585d3a95b651c54ae261c563820f018dd70d9d29d6a9974fd569cc23dd93f6117c48f64d0598d2d31045468d9564cf0a41d954a635d946bd815c053329caaacdb46583989f7a69c98525c3e1ba6c861920e3960446413c8180ea8d940c64b2f68808ca6)]) := cp c168 (by decide +kernel)
def c170 : R (vc 170 179 134 8 [(0,0),(1,0),(0,0),(0,0),(0,4),(2,4),(1,0),(0,0),(0,0),(0,0),(0,10)] [(13,6,0x8204e7320057d889f5f3978924953ad67a2ad2e2a5679846ca2446a8a393672621e8fa5149a00af88003ba53f8f73a14b0c2a3c480c246316375d8615a1463b187b45861a9872288ea98c9e57665a6c899d80689c1651967576343d278f1cb0656c0fb061715b25607516779e6a48123c3e60ad31533b447c83884a6a146c0a8967456e88858ca74d17087da11c5b9649044f41309c6f83950f518f0d184db1ac9267016a25429f9a)]) := cp c169 (by decide +kernel)
def c171 : R (vc 171 509 244 9 [(0,0),(0,0),(0,2),(0,0),(1,3),(1,0),(0,0),(0,1),(1,0),(0,0)] [(2,1,0x305ab532825609a2e7ae9b0097fea7c8bfd0379363a14844fe496623119bab741ecc1a26d683dac797e3d237658a69bb03441f2bfb3e0d63cd315776fe31865016eee3cb047999821e73f4a68b35f92e49b30d38917efab3fb572511c17169a22e2f2a69e3adbe77890e69c00511ddb11d35a2cd7a44a8b80d88db79c55378065388b3d5c37738bec10e31dac2610930d16ba4a29b6a44cc508422832e1d09ca358cc581144661fdce4be312a4aaeebbc1dcf6a523af27d8bc0a05b73e09ad),(5,3,0xa275679ffcfcd76ec8ea148dfcbada56a49bf418d03d59f125a321e5d3bcd2e4c609541e705c5022f9ca91fd7cc908231b77a4ce6d9a72f1d13b327bbd27a3c8148939fb38cdcc0686b7cb31574ba200fa1e9eb3f79b146a4beae82dcd8898c3777f3faf6e8cca40e7a0875c0daa68975200e941b3b4b0f4505220630d54813340d1468a6e4d87f7f129cfe868af6fc5ca916cfc624adcaca2cb0019c69646fcaae19e5ab6259ebd0017ef957bce166c3b320b66b7b4510f1c9665bf0a7041),(17,6,0x1fd45fb7042cbc2799a4597abd2f51149d32f05214e00697562ea57a0cc41489ab0f79e2e2f7b9a065a6aa43cb0e6b595f658ca9cbf020c27d3bad8970327bedd95bbe876cd5d50e056ba60ac10bcf11a0b7e065fb6014f326a488251b315221449cd4acdb15c4867a7c8e32e5c3dd68f09e0876a0ce73a3c53cd4a821e5ab68dd7d68ed7c61f142cb08e2457180d49ca5a24f465be4dd573cf73133ce1b72651679e2225561194af0d68ae5dfa1891fe6a921cdda44c1bc27f357a2ca53083)]) := cp c170 (by decide +kernel)
def c172 : R (vc 172 1361 894 11 [(0,0),(0,0),(0,0),(0,3),(2,4),(1,0),(0,0),(0,0),(0,8),(0,0),(1,0)] [(3,2,0x13c4f38e13980d83c1ae6ecccdd1454a5e02a96b2d9ba476a000a7788f5c4bcd01b37a20543072ff926cac030655bbd18556e7a8f3043c09f9fbb1070aff0c336a2c02e0208be444ec9425245c2d084eca9050f467b4391566d4268f2a453dc224cf9a8a3a9ea521065dc24b9848668ca21e62e670a5c24c114470d6aa436316a4225f2e4b411b0f3a7a0b83d85662707cb904da8400e6f43982cc9cd544c65488d57a156ee14c1d28f8b0e81a654d85a0f520919a760c478bac8b0e0dfbc156e0ee42d9ae208435942740dc11d713c65b4045939bf06c3b1d4338858e30dc22c68ae05fe32e51d2549a483),(19,7,0x7b87b13b7fb22da8cb52604f2893ff53a18846c8c0c040252c8869a2b5cebaf0c23fa4e3274a2a78ec4170a43028f0cd2baf7cdf8a7470ee2964350a87b44cb622ab2712e4c6a3007c6d430865495d3b821daed44f3c36d51f53485729cdf1c5d381dadb5c03bf4b6851088dea5f404d0cd499e3ce2e49b2764b91b2d55ac6151e3dc3e3208c7b85508701be8ff11d034b59b0a482d928ab893b458081cd55c3f08b1c160d1c69a24a83cab97caa88808c83d0726825946e1853f8bce721433c6b7cf3cc31744783f96294293037a7c5451324f36b4be3e5ab3e03a05be73d2276c5751844584e3b10b486)]) := cp c171 (by decide +kernel)
def c173 : R (vc 173 1151 100 11 [(0,0),(0,0),(0,2),(0,0),(0,0),(0,5),(0,0),(0,7),(0,0),(0,0)] [(2,1,0x79f1b183bec888e09f303f6eaa147a14c8191705a251328bcc2209c4e69d19885b202485cf2738ce4c16e314110f54813e56a6ff13e9ab84116c808ff5c6fb9711ed4d8098b82f28a9130959ac7390500db3b482129f38db5601d921a8858ee8d4f90b2391bd6f0020ac504dc12b51af89570e2396ed477c7b22b0c13e1e50d415e264650e0bfc383e777a039c5aa90de8554bbee43863da51854749c9c49b931cb35364762dcabc7942a26b048c78fd618d04ee236543080d02002b89781088409288c5dc750a8eea134283430b46e4773620811144b4ac88c0302c272981c328b2a871d6836f7accdc47025),(43,8,0x43a7dcb39077b24bd92a70002c58882616602647b1d3548b4563adb1ba8b9caace06a439a99580c0a4073c531566ca2187d562148ee4437246745f01a53c9a186387498328d496a5d4124d04630525221f4638b4a28c12a4358d5c4d9bc634651b888302a82dee14c1f28dca7022406260761d082e631cac5d30a688a89ae0ec8a8568d873c4348039f70adc4c703588e110c10832caaa58c80263a56519453682dce319cf5384908a87020402dcb24433e96dec2197f5108bc1f834f1f87c1410b06817db1812e79d9b110320168d29704c812c7293a36643c7e312882f188392c1a8aa9ceba22aec161537e)]) := cp c172 (by decide +kernel)
def c174 : R (vc 174 3119 503 12 [(0,0),(0,0),(0,2),(0,0),(0,0),(0,5),(0,0),(0,7),(0,0),(0,0),(0,10)] [(173,11,0x357770e190986a0d849e94f9116326ea8dd3850af40f55d83119008674e6a73a238eb0f45b7d91351a38831d8348583435a45974015124a174c874603a725b1b52a4385a9b814f255fadd5a24fd724615a38b692238bb844814bb90632c15146c76737c79fc2d88bc1c5246b015b78752ea965aed7da9edbe94e381a39f2a117b2512831ce6589016e114b90f8414f24cd9b294cadf0c801827d5b099b07f568aea340815bd18e90808463538db6b73a59e08afba5177af33618731a9a9c385a482a4bf74b81d739445981c19fbe3b43a4f6fdc1aae4afd7e548952894121cc063749616192e27151c421a7961bd420a794e21df9d64d619c219c2b7a608b198591890)]) := cp c173 (by decide +kernel)
def c175 : R (vc 175 197 61 8 [(0,0),(1,0),(0,0),(0,3),(0,0),(0,0),(0,6),(0,0),(0,1),(0,0)] [(2,1,0x10c15b0302728d1676643ec30c482360a7b6be060d876f0a20265592ab884812805c04b3b18a27770c3e73349391ba1b0854811b26938202ad1a3f5076a5b773a9b7a138043d1f47752d010ba89821671132596c8726675e20158c984c497d289a808f38ac324eadb06c6d8d8a5bbf0b9b7f8d06c35a3e4fbf2c513b666c7b4c387a133c0fb5725ca34604353202a6bb704ca3108e714c30c22049bc1a3a180698925964758718a8af0429c27930),(3,2,0x5799bc420b425fb104b396253c3742881e357e6fb07cbf250c77b51d382a4573354464459e905b5c044ead6518b97b7b0d24ba079986c39b0817a811973753000f080d78962997114950044fb16498c3633616a6808f848c55209253c33c6265425c812c16a484c1160a36b63908161c0e628089be96a6666f28148d6306456c176540bab912361b00344d16952ab8803b4c766e152c9b06a71b9867be1121a57dadbfb30085ae9f202821a01e8c),(29,7,0xa9760214848fc4122d0fbc86133058779dc267b5665d1c784097a9244c3d3d6e2ec324915925a248b659489f3e122034804c7f43849f7800a7c406769dbd6d1413b830078bb51248b50e63a6048537211fa30385013b88773b5a296c41b0a26660207b25136dbf60a92a1615b00c0bb32f1aba796ba28b2e9515873f828e32321f429755ac0a33884f4373346d6b8153886e1e346842121a5f1da416934098506e902b55195c7b8db22d2329209c)]) := cp c174 (by decide +kernel)
def c176 : R (vc 176 1063 360 11 [(0,0),(1,0),(0,0),(0,0),(0,0),(0,5),(4,5),(3,0),(0,0),(0,9),(0,2),(1,0),(0,0),(0,13)] [(5,4,0xea5f73c620307c5abd708c9b1cb3717a8e8d189043a0d9d3e9d14464a5dc1f60f701d328ab0d894142897770a7cc503139c110f6a0f1e4f90c08164129a41c0f90f6ff4a42554f0ff98a84882ee856b3b76487a58f8cd754a4519c01222fb49592562ef6512b1e3f82ca112b9380191122154d445800bc13ce3902799474c148b08096b6f344a2e946ae35733841784902b2491c625cc8228516ec056a3d728d29c889e1541003a13b7c6aed3b3b17ea43c7902306a815eb1bf1dac9539b6b760edc49b9c02ca19a3b2b6d8264a6b0e64e8c87308b218084d837478a3a941bfa16a6ad5ba8b824b75e4a4b6ea979232bd),(7,8,0xfe82b88e00e2a5a72451de608c2b0f084224c230f77c5d9dfb5a3beda950aee7aca1d0809c6bcf71351f53de919c423a6f8484c0203596468349511a0d6dfc3da000281afaab546289672180bc7506323210caf89d2917d4ba4ee1645642c49f981278f6171b5b796b94e610870c5791cbbc1c87e5a4bd712895d7b976172af4fd0c3054118ed9aa4e0fe598bd814002c2c9d95904603c8e856c91dbdb5304aec43997c6484d1c113a346cb8ac2a418e72d4f8b3059082098792b8c04fb8c862aceddb9275d800c3593282244cdb37f6406a9a31fa410b158f35858e7e1ef976062838511460a262196ab228ef9d1328a)]) := cp c175 (by decide +kernel)
def c177 : R (vc 177 769 477 10 [(0,0),(0,0),(0,0),(0,0),(2,3),(1,0),(0,0),(0,0),(0,0)] [(2,1,0x6ba4b1118940a7e16a4c3e9f9acd6a1c57c5e44e7569304180925b073ae7624592090641080804fc54ccc5a95e23191a141f5d1e577d66026f91082c1b803bd65e5569eafd84390bc9c80e0989d57eaea169c1ec0e7d8dc88d147f15504d718699f3b2b7a16fb6fd53368e36c0559498445d9e1da6d3b1859e0a46fad7424d908296bbaef844fc189b08fa11669525dd922092c29cea4646e51e9504d951145c3df00c01af9ed63a141875cd44debc2ce897f1958c18f0365ab85242488496d145687ebcc95030f99a8d1821c04b4424b9294b9179325c8b5751983c),(11,5,0x7c4ba861a31e9fc6cc04aa68d9d6948fe214dc792cd2c8fa1f9315c094afb6ca49789364e5fb6d69682aebe9355bc68a7aa52793f7a2c8afc18a5a2a04c364dd5150aa9976309a1c4838fb4224e8b9995cec092c454f8071128e774d58a5dd2d45d7fe8b97c3468e5d29ec0b328ebc4b9b1a683a090875356ae8f3142640a628361e449df48ef09ca19b94269dd200e2e167c781d62a0807d8ba215517b34678576b6bb01212ed0a0af52513c855c5986995583e61c8d62e626d504061b0b1542b42bb4546fb142038ec7925283309ebfeb4afda76e8143ae89ac697)]) := cp c176 (by decide +kernel)
def c178 : R (vc 178 3541 3013 12 [(0,0),(1,0),(0,2),(1,0),(0,0),(0,0),(0,6),(0,0),(0,8),(0,0),(1,0)] [(3,2,0xac43e3549585aa87bc9bb240c2302bc8183d9566f3605dc77a046ec287733e97713d153699ea56b63bd69224ba68627a92e949c782f83e1775b1043fcc3d2614ca5da0cbdd78a4a4c1843c364d5456720e2a6298d5f631c2ccaa8b29478c046d98c5f4b994e175f6c29eb08acd4a5f1b1b8823a5345ef2513f559c9848e8748048c594cac69a04c2fadea0a4204422ffc3e6f6b8f83c2446431ce89601fc1a8749330942d08fcd73d240e7618994d8e9020c61fbd2c72bbfc30a697cd0d9e9497c288612797161b0b843ec3dc924651b8b98a1bc86c006593b3d9b672bab9d882cceb18c2799d37e4a7fae49e4358d37c4874d4b52cf58f2e9dd31471b366506e741d8d83913abb91cd),(59,9,0xc7d5d711b2137763321b75206e6d3f25d10a14588004442fd03704c750979a9090c53a2f441215913d9c2a40225231728db7fb3b4052a1ca1f7dc2383ad01800dbbb6bf4cb6635ae7e18717707928406769ee0328f6a343e289bcf975b3464e4a6d5c9c7f84a4440c293cd6d8075f34b8c1a1b69f11b427204376f7d3a2117734ed9b0624cd01037249017f5dc713203ad75f27df8aed2294676b7e5450bd82686bdb4e29bafe1c3166061c1c0ea71e8d1734dc60551282dfb7a632c6785103c1bdc2a2f270ed99aa2305609d04d9fdbb8e8cfe3b641c2b834174a71357547a454328090841267bc114c448daebc2d24706a844c668a602699a5eb9d4ccc035d2b3f6f81ff85fb13689)]) := cp c177 (by decide +kernel)
def c179 : R (vc 179 251 132 8 [(0,0),(0,1),(1,0),(0,0),(0,4),(0,0),(0,0),(0,0),(0,8),(0,0)] [(2,1,0x1e571600230bd3a354cd3b5e1ab8b3cc7a67d289bf60b86795a698ae2d990678efacb0c6d74e08e7146743187297b5b35d3c72a73ec029967a08cd15d228a2e6aa3ff6885f017502582fdd6aa01aa52c4352310fd3671ad50ef12c97e10180e400f37650efe5d078ab835b66d5dd6393411d52ce1a69219c010153627b1201b3448e5701028abcebd4342c44e9bb21860bb33f52cf2b022489baf8b5352486edcd7b6a721a935c43671a5ff9ae334494cf55),(89,9,0xd2b5ef40c2e05a35739211b754439db914c2f02130862961c2df1975e5b2ebd17edc12023ae7b092a685a777939a6682203bb865541ee641c58687262fa5f70b9c1188aa148e5964d8ce4991122599ebd4bb12936ab6f34c94511c32899ac9255e8b6d952c3ebd22cf6c14b39a7f8b3d85d2f2b400ef7e85f467b074e357ae9a43bef97a1dc4b7a5db903c5ef2e98695e8c6d62aef3e7b14d55f96b8cc57e69021ce1d2664802664e3851d3a27ac189f0de1)]) := cp c178 (by decide +kernel)
def c180 : R (vc 180 1009 438 10 [(0,0),(0,0),(0,2),(0,0),(0,4),(0,0),(0,0),(0,0),(0,8),(0,0),(0,10)] [(179,11,0x330e623007fc5a672e89ebb910d70f0a163e8f6184293b5a7e89acca2c8af4aa92697c56d479eb4d8d99dddc9c8674984ddbbec35eec49567a1f3a687465e24159d089c3d0313c741ca42090b87215a7970eb69006f8362f22a7853209e3de391b5b3b1717c110d5396d19d3c59d71c79b2dd1f421646062404b87c97f7ac67319f1db8539e09eb51c2492d01837a0b0558e2e9e8686c41a68acbeedebd3c29a7b04198875efa771704b915be0abdee637903ba586fe75c5b530e36c125199d473b6724c6178d09445f48b1a7c8a09a62be15d91cdb60e77f87620be38b28032)]) := cp c179 (by decide +kernel)
def c181 : R (vc 181 431 136 9 [(0,0),(0,0),(0,0),(0,3),(0,0),(0,0),(3,4),(2,0),(0,0),(0,1),(0,0)] [(2,1,0x14b6242b591d536de01a95489382b48d9a9bd45edcd047850420749e127d4196dfdf37f90a074d3e87a6e5327089569c0db70b0accaae93f5b395630e4f4377087572d5b0d520f598ac8769a913af4e056f2d654013e4e5f62a9fd7633045304f1b8f231c69a64b0bc62e3f8f36422253203cdf09805721b9705d0451a971c9e9632b497ccb435286c1791392be40d2434834f5b051d7533255cd056a586bd51ad34c5c55cd745a65907fbb9598967c30be8d19578380bab78848d21da64d13f3e2f69eff6207e799c9c),(3,2,0x56cc246c93ed1341370291cf30b4a9b06880a72f1c444c82b23230c8cd8c47d055a1cf1fce09a9d671ad2c9344179de195e34ad04e562bd2355120888993529266ae6c3953dc675c89c1d7383191849d8b8f1256c0aaa3ee96fd31c103402265257a2253eb2d30858bc080c519e9a6c3f245bd9b16af4d685492eeb5a09c5040d9f343700da6b97a84afe09bf90f40daaa356baf01fe6b299663b1c7128768aa7960752426575c2c926b4152ca5983a0ddc2961cb1e60b8cda45a278080891b4973d74362e1572b41888d),(5,5,0x7806e5111045d272262db12f9a599df6c96306026d47620e9e0c63a8120a1265226817006130e71aa575413f8c19645044d50348e328cee4b1aa3870c6723fd492723342dc49e7752f0720a38c02553d20911ce4b186535e2e84c0b7528440e620362203e9f0e4d5d50f4299ab801e1631abed70febc48ef9614f5f5780f0439e64aa7f1d31f8898e19629da6e353f9511dd177648d90c106b690e6294c6045338697f984e28e6d04d34a3d429f495ea648efc522491246ec0832496c3b85106d7314c444f189f2ce521f)]) := cp c180 (by decide +kernel)
def c182 : R (vc 182 1303 598 11 [(0,0),(0,0),(0,2),(0,0),(0,4),(0,0),(0,0),(0,7),(0,0),(0,0),(0,10)] [(181,11,0x50a605449af04428260c85c351d936def15f5dd0fc62c8797f4150cc7c85686d25c5424b2d40a1157da6d4ab2cb0a2b7126d0d67a5dc2188794a734979f852b0e054ab39731de77890889110228fd5844d21b9d94410d4c12fc1c224cf9ad57684b4a8a2c56724e7591f4be4c9bf83b7fe95e6380124f23c5aa894ad2496b92901c970c632d92ce3c88bbb623435c9bfd47cc952f0016a644dc9ca23e8a38b13dd91ecde1b8079ad054fa0883a23ae644798346f4bb1627f801569b3917505dae437777141d5b7029d1694fbbc39ab56791b06403e892ae063074848a8524c01a272f435e40dc18ff9aedd62e9809d544084b8f78462c0f103)]) := cp c181 (by decide +kernel)
def c183 : R (vc 183 4127 379 13 [(0,0),(1,0),(0,0),(0,3),(0,0),(1,2),(0,0),(1,4),(1,0),(0,0),(0,10),(0,0)] [(2,1,0x13c8e0612d02e803ee0c61ca5d8c149f822137c420a61b34092c08bad723f122f8c7a88d357943d194ee380ca1d502e3ad1459abd704514347b048490c770c732f4946e343df39d0a342a906b2b60e9465d6ed007c904e8a59497851d82ce14614cd0da7834e89881fa407f7e896ac7de9147050de06ca0e0336b3b9d6e1230f9aebdf525cd3d12a745d44ab71c1a5577a4a952a3d8ceb67911a194c1f8a27a6350cc45eecc1807abcddee0c30751b6979c09f45b83f09063c375d03c1cfcc316830371bc8c5b6f001f94e430f243b5c81fe4f37108331af69310a0a735d96e8d7d2b8c5a7ae2c4650ed578268a333a5a553c083441235006c9765e13a5c6aac447ce3a694547562ca18383b4db90449c2955214d6f1a4ac9c68720e6369cd003656af9b11758d2b),(7,5,0x1fdc9190cec0696c2d8329011d0118b0669110b1316c0a389b4c1a922af31d0034c2c84d7428c151c0b2d6431449dda8d25c11cd01044d27763d54eec4d40371aadcdc690080bce91e6bf30b8322de2642b2772aecfb274c5cb263104a1cd45f017d1d405b6610cf14d8d44072b3783864cc2901cf08a22da46e286dfb6cd01e7922cef639724f1c5407000f29e3ba8f9867a155b0190baac604a3149a7af821d082d9eb831651d3d0c13c13d08130c80c090552e0a7567022727631fce4071252310b8350d0f0738b508b838f5ea24b9a9ca3f0559dd556ad242853fb4c16248067a9ac3220cb4d9a95de283dd6268410fb22ea7660901af8df93271b71ff6e81686a0fc1481cb35ab34826a51f4e337895cc17b0ce356040ab7d0e12d38d604a33cf34e85087fe),(13,7,0xaa2b4623d8871508bb766e03c4c0416d4523e442b84753a80cdc46c544426ad484001eb69cab5d6d2e800429ac4b468f2749b3299a026c14a059952c5ab3329d64ac49bd0309ef94d84cc4b39c29acc4310d5062840caa76f19b7d46427323923512bc3a95e33d4d2721ee70a951cb2028b22d36d1ef026d32111d894cec23b29a5461a7db7b6206522058d12092b917cff311d99b13ccf502653c546beb4e00820316dc65a6e4107469277249d36d85e87011113ff028c4df7aa109dac044c1e32dad8ec3460079995342e7744d25017a00856482419b367904d1a31c1d4e914e81a41abec5d10bae581681184fcb4849c65eb52f9ff15229185c02fb1564f6c4f08c2923e6dd55904d056279b715364cd0e887172191df80726142078c8a4f7b48a8d5c696ace)]) := cp c182 (by decide +kernel)
def c184 : R (vc 184 839 367 10 [(0,0),(1,0),(0,2),(1,0),(0,0),(0,5),(0,0),(0,0),(0,8),(0,0),(1,0)] [(3,2,0x1a434c044e03e52a6d3d317476dac4c74275ce21c6ea41fe219bf85d51c22bc780b4952c6bf8be38864b8932102b57e1df92dc025a402bc706541d1fd97966a51c016b0d502bdf65043f8d8acca89556db85ae720302d9b6a89e51f7ce7cbe66541d252d8891548d4a9f369b1c58ab8a4217155736d1f2a15de24c66970c6209895c85d7c2471420279e4e14627bdd565bd4489e97c1deb3385e9f27ccf93fb25b31aa81a1f2aa630a4c320a5a8026ea68a42408410556a3c99f48e8772a6607ae646186e52ad7be4ee90142c543cc716c8f4421e46db7836178152002bce92446d0bcd182),(61,9,0x2802560bae6ed159f00563da88b1c29cfcdab174a9305df80c6074fef554de643d891ab11a52e3bc22713e47cd5d72c69f236b52e9bbc181dc7951a8161bde8e96f2891eb409cd47c4b8cb8a76b2f71cc3d7fa14cf2ec57274a75ce55456aae7095c448c6b995cba88b3b2c00772587445160ead1c52e33842cc4979495df060e55206f48a759952a388d743aed32d6562a593a6ebaae707b655b0845cea9e1c6092e41daddd451510561fad1a3d48e96502ad2e7359649637cce13a060ddf8c2aa23e189af8711e85c4512c2dc607399d43823a6e07a4f3fa944ac5029156de7b606716f7)]) := cp c183 (by decide +kernel)
def c185 : R (vc 185 1831 1110 11 [(0,0),(0,0),(0,0),(2,3),(1,0),(0,0),(0,6),(0,0),(0,0),(0,0)] [(2,1,0x87e25484aca01c6655f549a5b2c5d63658f4fa61c632d9644ececbe8f86f5b91dcdb228d30a350f8e6b4613d01a37203b440bf7e6e697e9c94c4e35851c14a4dbbf8e14cfcb7aed634522f930294222a0c59e2897ae3b9668c5810c51a90729b1c0e451f6e3563ec48847c67b88922d906a3aaec62d64734c9640964d3d894fd6417fbcd71e31f85e260276243364ccf90ac782ab5acf76126040645b9f7a0f6d3982e14a0e3013c6cc3d4ae23c3584f9e4ee10fefe17f34c51b68b2e09df23be2a50e51817d9b893054a2d624e6f80ee35450342adc16669499dea7c532b33c1fbd5005a6c192b1d27ebf39de4b1bf4196db0d79c2489784118842a4a),(23,7,0x586494c2569df28fcdf9d38c398725ae65a4ef051eb324d5a67ab8acc741300ad337874c6fc8b030b1df4ba055a44ce8bc8260a9220a00d6241dbcc636d8c51ef915d949f9bb996de062b5c8ceda1376146db9573f40fe1aa4eba842b6c28163f47bfe931461d7db4a4fc46bfc201ae89832e04afee392c09f7f47ae74c539a832358235a15a328434d1eba3900d8fcbc1487c2804c77815ba0fc18a45a4da13d2e30939b3d0261c906936431ad88555ac8ecf5020e1b500b4188fa50348f8de81ac80502f1d8622fae386837993c9414a1af7c4486342023e6addbb0e82611e70e52d83b332dc28cda63db32ab639505a4c974dac0b475a9aa30f230f)]) := cp c184 (by decide +kernel)
def c186 : R (vc 186 2179 2118 12 [(0,0),(0,0),(0,2),(0,1),(0,0),(0,0),(0,6),(0,3),(0,0),(0,0),(0,10)] [(5,4,0x38509c4f57db55570d38732376a5002a16654b62ae05e3c54345396d738d49134000d7175563314726e851266318b56f4af4025a63a46fd4f269e6207454a913259d3da17f6801fa2511621a91c15e806c7874007071055cb1905a704b70e2623c205008d2d413003612379152a7e135480e67316385872a8405804e20532cf0356ac5826765053f62ae7b50ae5ca7306d487b1f506137f6042575ab0760f23dc00c2a06ee3e418968986e44f7687c66291464f300a2a532a0cb5028545114d71e77ea3223ab3335e00c265702d1416325f62035555cf41a18b5ef22e56785a7a705b35e5d853059323d74371445264e1b85bb51c24035e1bf0533200660527e182966772371b4936976853180684096fe2923d51eb),(37,8,0x7105cc19725938e48483a0f860b7112914b438d5f719472c3fb01555537372369a6385c95a965b51c8586264c50992d95ba83c2a570f4dc7ab5e773b75608a5df51352e03672c71b13c3e62b95b56f062d2ee49734b6c23ba5454ae0114562122b580011b83b0197e02782c621406610a6f25be11b4442f655079a41b1e820e3047f27d533f2216b92b153b74e5df6bb3141f55096db3fc6a40358536d74545bb23986764e2694777ae2b760234d49e1343b36675493ab86303d2976fa3fb30b4b769412129f2e31d441c6e608b6dc49d3258707f344f6ea6e454d47f3ba7088033da33f5a30af5993fe57d2658617212331c923057c28a3803a17f16432692fc06e10a4b269d58674d30c73d86128f3da7b8096222)]) := cp c185 (by decide +kernel)
def c187 : R (vc 187 1123 1066 11 [(0,0),(1,0),(0,0),(0,1),(1,0),(0,0),(0,6),(0,0),(0,1),(0,0)] [(2,1,0x1f2b20244410a5b3b7d50a9bbc2d7af14940862606729fc8a33023dc5d2d65be88cc5a6f808f54a299e2fe1b0ee25a4bee70faa513f89889794835e5280517e556688a7abd87a8f52d939048d1dc1c214f6801684112e27ed1832f35ce29eec49632bb1b0134076a21881d41b4d455c01d516491a13c0514528c02f573e1b45bb4a72e9fd431243623dd5820b7770b585161312129e60537649d84103e030afce996150eae11d15689e18d66145212c9a222cf4de26ce028c67c56927b6354664d33c2b32431e240113508551180f46c5509b9db1f20184f1fe6df090d3bd35387a56b40b0c03485e1c114e7bc51b0f518990450bb68f0e05f8674d2a0101277),(3,2,0xf10aa0da3662e972068d41f0a3a324e89e3bd489aaa03b8fe73b15cca2f372e844a5c3550051cb88513a67bd8206f7e2715889832c612c27c0c54ccb99d2bb13a198350df890e0569b0f5f852578bed8925e94aa3c2d06dd902215ee460042ff216d4a290a1634b29c72e70d454629b52038ef0cb39e7466a167c2035ebb1e3a1d69c25823b46286c05650ff34c2586c1de86226d6ec1b12633047bda10702922b3653e3705a88d1ce6321ca047223782c43a656b18670fc8aa3fc3a1fe2123fcb4bec1e290c1745d3064ae031e55d63d93819b17a6d9d42ff14e099b80704d110df00fd5dce6ddb255226fe5fdbdf8b2fe60cb0d320cbc8714364105d9d15c),(31,7,0xf714d2250f5cdbda44a78c74af43925313f3b855e1584289244e2a8e981e2ac37dfba415ca751c043b6d0b74e9aa78563e0d0c2b2983d8142883e4084a921f1ac4a0a625c02a348799a786c2f9d90ab20c2359d92859eeec8945d08b05cc987b78c1b2230b683215da995a1eb035d00110a6895a217223a90c0187e5de5e9efb01559185c4adb840ec1401d806ce4c74abd768cc84d92c030ce81c2d560ab352dc1f8970417cbb4892cbd96277810ca00606e5eee35a135a3c27542b97369300848b438bcf60a9c601d6f10d1ad67f0ac17538a6e7009492522830f0f8818544755a341f4a6388ecb7e5d23de1c85e2780322e9cf4265c131b178568c97dc13)]) := cp c186 (by decide +kernel)
def c188 : R (vc 188 4703 1974 13 [(0,0),(0,0),(0,2),(0,0),(0,4),(2,5),(1,0),(0,1),(0,0),(0,0),(0,10),(0,0),(0,12)] [(11,6,0x1641c144277e346dc67ed2553c18f20dcf9a126b958b6edcc413b354b0c3bc42908558f859790908ed160bca5e4886d6ba7948d31b3dece9fa47525a906a1791c389655acca11e8c005428b7761fb5b0fd654f89c00e90e830d3edb8de096cd03e2017cd1ed3f83a033dd780e93a01cf605090f36b43c83ba8ee2ca1f1630adb03e42aec2625f07723091e43083217bb0158acb53770180c728075bd471978007e2eb3a192306a184c24b56069137cb20f52ee094550aae61b50426c9b394514c3e703aaac5127dc8c8252481a90830728418f879d4ebab40dac253115c33c2961e404f8eb6494503584bcb4652070709c63c2e6b6b0671e6a4024c833ea1b1eb88ca19b08d63e8ab31309fd95e889b6632bf23e80d10da8bf22e610858332c199431e33bbf788fa529775bbd54c2bd6),(17,8,0x4475fe60b780c151951c59959d066cf5c76c40a27bc77893919e3a49ce2f6d2421f421507a51481535b6ea1c5bc8fb5abb03001a15503f524684021a500499178ec90a03458c499c3e5740a113da35c9870d2782540c9af80537a5b774516f9e030ae7522e10a3c8b2fc45824f3722939fc67685453845096a47689aa7c2771c1068a5906d121e802407c0f41fb5aba0413daaf7242361c1d261c7d0afb0c2879d1439a2a13667a39a0ae8eb8672037b721c0095405c97794acd5366499492268f2439a15894825012da2046b4be50dbbc44c1eac949b83120903624d50678db0aec123014c24c4fc6dc3988f627b13831db1ec0b533aba8acbe2be22a5c3a230c09103f1aaa0a8d715089f0e1764e74e4b6ca3d027125baf3d2b051d039270c2b881e63e04b5b829f080e9000e52ca4)]) := cp c187 (by decide +kernel)
def c189 : R (vc 189 251 41 8 [(0,0),(0,0),(0,2),(0,0),(0,4),(0,0),(0,6),(0,0),(0,8),(0,0),(0,0)] [(2,1,0xdbbd8fe2308b653641ec5fd2454176b3b09c4bf9ad9757a6ce44c0c5e7a6c7d45c1f355388a3907897c24505ce0539b63591386239beceb44561e09545271de76492701a3d571260faea7d03cec8cf277d5a336fbc92bb0e12cb287a9038fa9e90ebcbead6a8dc3b958ff40079b7bdc40f7862d947de6aa22e667e20f78a499d769467ad0e5660faa33e5eca9261990b409f7eeb359693fa8eb49a946ef2e29c2908025dc5227ea17707d09ca3aa85b9f3d157a88dcb5eb17b57897e),(47,9,0x2f2d428a209dcdba550b359e785298c8f9046ec87007d730b1eda62cad9c5a51ad076a15178fc3f54541e0041329542cb82836a82476b0e4173dc357794ff6d49ec8d98be02cd267bf3571a0832c2a15b0df879d378d02617ee8bb128c2603c9086933e61d8e117b1f37071e26c4a072a958005efad38a30147fd719016c95d8e8535802f309c3c11b7d548907a026cb10cc4119e9294b337a0969b05c7327a25dec510eb6a84c97b4b6992042c61697d1cf88f2a8c0d5bf07250f43)]) := cp c188 (by decide +kernel)
def c190 : R (vc 190 5939 2017 13 [(0,0),(1,0),(0,0),(0,0),(0,4),(0,0),(0,6),(5,7),(1,0),(0,0),(0,10),(0,0),(1,0)] [(3,2,0x8b2a439c819345ff83a92f6d9a418988bf621c27db85b52e13df031ad930c25f48f550ca84553c185563aa96569174210bed5a4933209d1d70e7542a44eb405ec472b24080295663cf167d5e837e15cb5ec9c6aeb6673e8cf3628025e6911c7dcd0c081d2bcdc87a0fb6fc23fc5cf0b913224e4ab61272d9d0a4b3717d6c187285de9202161ce1f9d16f9714f604d684a409257572d669aeb3200d2672c18e2316538fd093c2d7235efaaa2b15290f6d4aab0555ec3127755a80889e87bfa291e1521f632038db99d54c5c93c032d1166af933ab76beb6d52609ca654271c1d45115d867f22a0bf8d7bac9ba27291d382bf45f7b01c1680cd80301216026f850f166544668a3d459dc3bd5588144641e0b31499d88293d81a062235122a41eb8cf1d526fc4c889f15a44dcdc07fe46f198e480),(7,6,0x4620e9b4c0b68d7d43b1ad85ed684487865e2c22cd95d39511096b9adf0c35538f2d6f54c45d693a58a218e90bd1005ef4ab5f2215e543530dd58403737919637550e5915b2c5ed0255f308f087a9bd4fa0c0aad207c2ca0ae951714f46c966d416d4a0821424acd3b679f1d315d556b71d4216cf413408cd3628dd42d79393b0778b34a28b11608b49837fa0818c868965851b5d5d5327600070a2216b0ff4c9c8285e0a62069084056cac6b1e65d802aa81c47583034c4bb97aa6b0e782d79b6ccfea410ed92696e6f2c204b099cfd6091ae221cb282a972f0b649707ea1ab9418e5a98165e889970a2ae2c3cf3a8d0b2b4be559560244ba6c261519a201a39442e938a97720d60249a770119c650c2c4be8b685fd03542887dd1e9a5cc3958239a56741403d2bfa2a1c9bd42b99322c510d)]) := cp c189 (by decide +kernel)
def c191 : R (vc 191 2213 2045 12 [(0,0),(0,0),(0,2),(0,0),(1,2),(1,0),(0,0),(0,1),(1,0),(0,0)] [(2,1,0x4e63ce0d085746b87508e0981da7c925059f7915b015142709818477b69b1758773b305056d5101c32fa6384c60396a86f86074a55be72355b0454d41e10a20d76dc4e90fd4fb5bd1cb49a23d17137f34d86b1b240b6126237a95fa73512f2fa4bd4c683c7640cd0e13430c463a7577db4172ae08511f2e35d26aa6df6d88733b54d43c24c605a4ee23582711f31c85b00476a3a077f30d7ed51c3f585f27f84f15b4311ec4d073b19e2141dd42481f50449555644e7152d52d40e51993cb0b13024101dc68e71b85680154607d7098910b32aa59b0260ba8522e87e027752423b59f85161d4917f60685662264e531121d2233044cb5576c100668377413a4983465b021718548a3d90cc73c24c2bf70969157a29527a8143e60d8391),(5,3,0x51d47709d2073f670685f7641081005ca2ff3495d98120c600179b40e6964821901ba00012153a06f4342be86a17d2a556842247b86874653976c5c980329822662e49e4240324910866622de10b2b16564992f364e82c6184cb74f35d72a50e25f7a958914036979476281889e4f781842b8a038a54c8796e25136a20a16987b05ca0df00300f44412d6fe23d7f27c567106d7e681585d1c61030414a265b5cf6105630fc2ef1c02027df6e523983229513e24386a1601c37062231676945d20a31714ac3961df48f5e32b72117d422446969e5be4dd2630b10ff6e202a7f98933aa4bf85d87f3cb4be35b4c63a11190ae24d77079f53365f7ef2f48294b214d77063a80c5456664106903810d451455e4cb8680fd2d826d6c04be4ad),(19,6,0x14c81714f01359f5f766532461c65a12144a2186845ce05c76a6895dd6883b177842811506d1856ad6b60c86481a53d314b5721f005939a8655717c14b35df29b2ee5d803d3e963d08748348a6210542e101717b82b4633705b26dd21c7102673b58534b32542c75773b111c60c4a024c83564252264c1d20fc1177635656d80127c41a35f20840174c845934e31a79a30576b03d6e415d3cc57d0757cf00567a22c7f03a44600087696e359229a5385c10ef46342b01029d3b948875b2915d935333b48108870e4f48285585b86186262cf1a43124d981964576119100953716d81a1f231359b0aa3a34b74e50e75382686217284d72380a701560a32602061f3744a162e68c5f92782fa0a06a954306611681d3ef2ec2d25f61ca5cc)]) := cp c190 (by decide +kernel)
def c192 : R (vc 192 1741 28 11 [(0,0),(0,0),(0,2),(0,0),(0,4),(0,0),(0,6),(0,0),(0,8),(0,0),(0,10),(0,0),(0,12)] [(191,13,0x12d617c563acf399e43e96556f62bc89ff4f6d4a3fd5c64688e481b0badf3a619d0c1259a2167c00e1ae6d43a5f6e93ec88257e4b13a8751b0a6eb749397d1067b5de7287104ea95146aaaca1da53745cbdb505305fe8f07006c7fb8e2715106ea984e6d91d18227d427c630598044d639e8b534642203e062819a34518c6893000ba2d032a86fa2b5790748ee6e91b98a986c89d9a4d8f17974ac71e12da10f2320b3c06aac55cb66d4c0bca764dcd10084a94db0683a6d54142690b2f2a8d1d80e488c6c45f888e802219771a2c177649b21cd42b16177c2aa7475e2eb3457182b070135034e21eda8c70a375299fdc3c9c1ba0da088d608e0130f5401e8885a167cb901ca9e)]) := cp c191 (by decide +kernel)
def c193 : R (vc 193 2089 597 12 [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,1),(0,0)] [(2,1,0xf53540e67ac5c865a5d206a42667619029852653e2116cd0b83981c05e749235571858613115001d5ba27355f53c4162561cb0a40fd3f20160491b62c55f73b66ed41821e74771610b1613de7f867e53b19b7b501d6455b16392b67ea2df7590f081910209d1df4ea7797794032be1be20f68d77536f05d09d2f33688116181054d94d26d17137f257d5de3823f40134ed0bc78455a45c6097e311e4900fa2e73c76fa0a576650609a58214733e30831c1724656df3b846038481b5391d56c27c73a25ea2bc3132f07c42125493ea1773522884033207dc03c5bc0636205b374c3485db2903810656934a81565fd41b79772f1b95937717823d766d5c943c7c65e341326d7b007627f5c20dd37026682732322222e7af63c5af6081b74ae489),(3,2,0x4ff46a52367765b2ae7434422df7466091157ae6cd6320335090fb28d3897bc12206c3d413557d7e01f81a567e4d881822a74e6e00715af3d448575735b7757454de5ae5a13ff3d91d64c52fc3a171e1d21c064162d5a92b11b632b5e01901c61ad2f407e3e52c672c4b615e5a66a153d1111bf1a076328d5a92d02a58235913ab72834a4177ac27408c4f62465824cb6e13b10a20c33b324941e7947194c15797d93757ea35915b6402be5d10866e41f50700af01f3e960b2af0a54435334765c05471ea1f73b84ec70f7562fd8067fd0ab7595235690583a04dc43968031f14609813c07a2937621c364f60b43c3874fb7e80276a221d1d704b5854b87881803657c175c7a822a51f6fc4110da5047e73927ea43e0bf25e02f07e48423d1c5)]) := cp c192 (by decide +kernel)
def c194 : R (vc 194 409 17 9 [(0,0),(1,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,8)] [(193,9,0xbb0454d244136c471f040ebbb16b831ca91e0ac752e10e9782a2d660b30c56978399093b202d62217666e1eda16d8427c3a8a389c0541638e303f647d02eda6c3b025a285133903e52820a8684c86aaca26e4fd8e30144ace45a039b372b37e113ee8b4d3390ae2d71dd0e2abe00d6d7509828956f021ca309c66a5250984e3d0c96d241553c0e7ec6aacf8e517b960504478300add08019611326a2ddec4870fd4779144de452d23d049d59a986adeecbb2ea4b6a13acd927c3a1fe78dc67956d8013106803949f4702ebe4796a860114a768195cba3a48b1)]) := cp c193 (by decide +kernel)
def c195 : R (vc 195 587 74 10 [(0,0),(0,1),(0,0),(0,0),(0,0),(0,0),(0,0),(0,7),(0,0)] [(2,1,0x6a0782c1216f4d04f9ed195bd0d92b118b37261e09ca17a207591e1709d95b23e4321a0c83c89c90880647806c8a2375e6111b11c915e850648279b310c68660bc73e331a58a7655b610691ed02595b68cc7235e3410e2b4b63d2140a634276b96e401285b9db63434188e30f0cb101a3320f281e450d5387a6196a9f468c2d3843712c9a4d9808a9dd828e9700b7832387c13e67cd1198d23c9c47adc67c5093ba2819571774d533159849eb6addc171d10050b841e45ba0669cee139668c91a75d3254d90825a75a5ba3ae1e5180089a115c9ab721508f16b4b4fb6590a4e04529c895f57506e040b6486900a0095c08c35),(97,8,0x1dc1b54189611180ad5f4a5117f20c4741b6c4e05fc291dd1548a2574c2860c3b438cc908515c86e3300b005d860832390dc861917894a0d80c3ea4a6243f57cee7e1d5230d565d383a8a120c045c1ac8791c4a56c38cb27a5518aa402d8d605db0785a7561582284737e3d10c770d4b63895363e10006053606070d4e304350fc784f63c0de4a2b9dd3e191710b134215561ef285c068c20545b3071488193c054c748c23005c96421111d7c874508a85638d152ecbd2b200169898ec5d63609529b57e61423c99609e744dcd1e4a358dfa58c4101588178b116635354143519e7a02e0895d3b8c21dd3a8e0fe8ac8311872)]) := cp c194 (by decide +kernel)
def c196 : R (vc 196 3461 3279 12 [(0,0),(1,0),(0,0),(0,3),(0,0),(0,5),(4,6),(1,0),(0,0),(0,9),(2,6),(1,0),(0,0),(1,0)] [(3,2,0x39545fa628bd677620ced350a4d1287037496732255b8105374c986d3d181cd535ae6cf9d3cb410adbec3550035360b683b3fea5cb4071712d38d20fa6f08403b8ce10cb6d42439e0fdcd45ff22d270171a0fa36ba6221b115d9172be07d16e927d63457492ac4074647372a9334323dc3972c410800379c1d12d96c54526839ea6d863eceacdf14a96dd608934ed49e6270efa0007cbb82995911db90c20ad4ec9aace11109f83ccfe8919049c613d3cfb6e6b26c3b63b199f55124d04fad4934d40a1e87f34757b23d8a0a645c5fc3d1e06c4cbe32fa8735b0952e827629fc973e77b5b91b46a4367623718c147cb4d358c7d6e555d10055b26ae74534897dd6fc393c87c0fbba199bcb8984ce036b2c6620c6233b977754118736b82ca152caa74c9c3),(5,4,0x85b4b51c6990ab1c630e8579a9cbe6c2dc3b26b8b58d0191c5261fa7cc9b30484c740a6d68abe19916af331d7432550917d9a44ff83496caa27b658f26c93734bcfd77e7ef49d6b6b6864fb06cae46405350d93c6f094f92e1ac0028316b26f570e21e13a7c0784bc30476cc69a5bfa6fca4c8fb5f8ebbe7082c158a5a7c34c16b46bbb7a128fda712c17dfb08d2c8b31589c966a43c8e02a511eb8d1b06dd7d61a4cfacc42804c80be58685583d47485ca90b3a56b25f2f4c1fcdf6956580c823c4379a22769aa30ad00d2642336d8c94051a97fad0548970d04b64ac54c202b0587c71c8649b33c17b6beb87c1866520fbd92d353b53cb5158a74a41dbbe3db1298ee25b6f3a0645f9f27399116608519cc3633911814f54fa312cb989b6a945f3d20be),(13,8,0xcf508f6fa3e4955b51cf18af9f388e9e2229d2538268a891b99633c2296e8ff8ee6f5118cb77fe76a24f945430d4a059bbb54c8867562163e2c934a41fab877e052d9a04a8607b4ba07b2265a43b5269dd69a24540b6c887f4cdc8397676671a6df712b528c13d470528d3020bb102cf751db6ab5b6e8a595e20965ac6050f3c0140a53435dba41722cb922bf880c439188bcf1d31c116b2f2ce6bf5cde22e670a698a26856f96f908fd6aa4372f559c3f3576070fb22b602bc1cc0bc34fb648aebbba0cf925a116d0c16cdc8a61651cf4be1243bc2758c9145859084b13766789ceb0ae1fdd5b28688601db921cfb7f3be0bec4c1d8a5354b82265c3ef5e10b414934645304e0fbbf748b98205449790bc865c70e77ff550b1db437b57ed5372e0c9c9a6)]) := cp c195 (by decide +kernel)
def c197 : R (vc 197 2633 2396 12 [(0,0),(1,0),(0,0),(0,3),(0,0),(0,0),(1,2),(1,0),(0,0),(0,0)] [(2,1,0x9946712543852b78df5679770521ef5ac6834ff2da1a95944cf7c090103810e37f02f3933fb1a255f3c70977c654398649fa3673e7611062d056657714f84893f02172757c2e880e67a45a2bb85b5927894c570088743a64e0cc3a885b4365e72915450dc7338b165c9671767f067a15425d74045c7e00442e63ea56e8b113d56d20a7763b68f25e30943dea001b53da5a285c7ad8b53828505f3a436fc8c679c1a83295139fa01964b46b68677a1b73dd4f490067f0244895ad4ee1bd57b1c362998052b72f4398f814a0f63cd494a1f4c65da7f42d84c00bf5d002e82353f2ea73b8c486c93e2da77981367f75376d67a8800fa9a59f019156831456842b1f06a99026678c637545681b06130e99f10f5d583c21520d8805bf4ca7850db3b26932e47e084d),(7,4,0x97852e5e324d8f01096986a07296ad3af0c56d35521e08673872ab78437c49f90a7757b690a8dd50b0b516387d32895d3ff2fa78b997a3e40e9dd0ab35129a26d802a0555f5956ff0853314b414641a20b0f334b51a3f74c98dc80d2f267d6d746ca488b08ef13329b93617b00b4a27af41a9425295010068c99ae6022728366757df7ca16f8125e58f0701a3b8648093ad1ab7569f5004017964083a3079180d07f9cd8524043a868e95182d5ac298a137c00c24dd0e91f127677d72835726ba3b3069148712bc6826f157375821823a11e32332e9d90e340e47240d15a0b83f140393d0f282102a53f4cda306b15c877d7d325f4454b160f8ca4150233793c803a5c475993011c5117ef68a5b53e05978464197ed4998864667ac3a42f19cb1c74081831e8)]) := cp c196 (by decide +kernel)
def c198 : R (vc 198 1061 942 11 [(0,0),(1,0),(0,0),(0,0),(0,0),(0,0),(0,6),(0,0),(0,0),(0,9)] [(197,10,0x34b6446942dbe6164d71b2a7952cf594e33b49868cf34114c850d880df1665d91686d6b8122030af412fd1cf2ef7342a9a507183abe4790fc5bc80c25b5b6080896612863ec18bb3528461dd008807faed91ab0c1e2e85f694340026d57ae9206f4caa09976c13949aba7944a1cfb7d4a88920c8dc1bcccc93817682159083b4666014ca3fa26ef1580a824d43184a8a55a8994a6b112c21e10c1961ec394708b71eee79c3a4f126ff02e1085da9314c9b681ade0b283e3f2fbc239b004e1a89e2d16787987a003682945dd0a52ca54c91b867088708d8f12140755ca7b462045fdac82e2d7561afa38e6890386b17ae28091847ac1bc7d20e30c2d890890208870ed9ff304b59e100040e3f072a42)]) := cp c197 (by decide +kernel)
def c199 : R (vc 199 1433 464 11 [(0,0),(0,0),(0,0),(0,3),(0,0),(2,2),(0,0),(0,7),(0,0),(0,1),(0,0)] [(2,1,0x1262f341c65e77952336f087aaf77d14c8672d29b60c01bbbd31276d1d2dc1b0aac312a6accbf1789993ae3c99c0b000b128231f7b143889c0a83ed560dd9640542b4902043aca701fc736075e6589109d42d5ddd174c065dc491c4ef20cfea7d9c8225065452333e20608f64d0890ebc0852c0d231f6afcf7862c7c542a146d0a5262bad9fd6653406d7d11d6042d66651f8e8cb62b25d694de59b03fa6ec4264b70809079edd1969c31267b1f71c045e0b73979650972a297238931959822d960942020f4c0c228c789530a8c3e2b66b0e9a0434cd02862610da40e560d925e9681a1334aa95d9e57b3253261f9676301aa6ec3a930bdcb83cd16f39c57851390130b4ceb23ac05671322d8f251fb68),(3,2,0x12f140704e4cec80326d5b02c288a588cc7dc974328cce089e2b09c1c51bf76b0e15994384f03cf040561d12da61a66be331529ce74d170d2c6aa3a9ec60c1e4c8b9d0902395e57571847701572aa39d4fe0dc53d1d53f41cc399d7a4f1512d5b4b01c55921c5a4305992a469cf05088785882f54087878e80c509894933f802c7f928082314e630d0dd4d1ffab674c2b3477d06563e3ca80a7a0af13b3fd128ead6440c5b0a93cd3b47c1cfcf18a73ec66aeb352a2c433feb1aee5364896dd22daa05e5df6590d8f04212dc3d2383d2e1e4bb9117a0bec70d83fe9f4af8aa515419aaca96969fe2b2570549c4dfb6b36aa2a832eb2388001340a0094e44492d41a19d98b926d87a5e2b112fe16e08ac1),(11,6,0x192e21444a4f353813d4da15d4d20ab459a4c43d81f200a598580a9eeab9b22d59bdd3f42a7cc77b510c8651f5a686800ade094729c9966eb044ac9bcfc97f0b11cc9b3560c4e9e4ac4c75d1616bd7e049124c289e25e222c53185ee591dec996188f1dc5024e15ec073ae59e0d816d574f66c5244f87664f143a453467444010e03b27052808a62679bd28339530ea9cd5192c12c7bfb5b0f467a99b0c5190e22d36aa468a8d123c6352545936508a9d90d1728a7c960287e3338833f37554c851c1439a27c0513f1e740de884c56efc800b26901510661118742e42d0ab9f48f4d224d53ea28ee14652244e2dbd31d4a8c5c4503269b92432f76cb0a5b89605f2a0c8d4c78a2d24ca28122d20b0344)]) := cp c198 (by decide +kernel)
def c200 : R (vc 200 653 364 10 [(0,0),(1,0),(0,0),(0,0),(0,0),(0,0),(0,6),(0,0),(0,8),(0,0),(0,10)] [(199,11,0xe96c21a639b59ac2071d686e5bb96cb52fc526c145314087c9e5128d15b9928580e1a4de674aa5c5f89f68b3b47b089715ca017158e4c14a04c5260d192e5a69da2d584a57c4c3810d501d6849d9e695404ee6d3ee6e1857d51c0a0140c164af355e480c838eda4071e12dc643b964575a5998df0350a235da93556788f67e464294959867a46c6d36418731752504b3c973494c45b4c8461043ee396ac1265cbf904089fd6a00c096100a8d8f17d8b32457d44c227aa73614a90f83f8766548c235548952a4f28a181ea1f65674791ca2bcfe889f3912538414f9adf2730c4351de538de494285d43a196086da4c1d45136d0f8249b8b1e9)]) := cp c199 (by decide +kernel)
def c201 : R (vc 201 2131 1083 12 [(0,0),(0,0),(0,2),(0,0),(0,0),(0,0),(0,2),(0,0),(0,0)] [(2,1,0x80954fd15201b3e771029481e46c48b2122f33f673c00352d2004742e87b006433203b43e4443874b62d656c58572f4375903b75d12570070073772492066641b60ab30413d4700670f668e6b545414364f3294808292f659a59939f2545da7df1654a93ab10982e4be2091ba59011b55d47172900d44959d1b927330201c5122575153874290a846e6e00860fe1b46eb7d019f2f93e67b250d77840b5e10ec72d6f80f012169255f3884e70a50513486b02090db69027356a6ae3870ae8124da7801f11c23641b56c463b4f21aa56f7433ef67875d75d48778b1742442437e26893464381197a55683e282c2590f35b32ca7b921370606876941d2850431462ec0df2c829f09578272d4184a55331a94773fd4853b006b4725674485426717045972254cc5b5639250028),(5,3,0x1b77572ab17b83d60246d75e45003a1755184402411462d61762192873524704a63e74874433e143c15d2067906fb4fa78b02e2cb78e7ba55126d82c13d2647af76262a46f5ae75d66913e1a46446725f87b078d5247858035cc2587120ad1720841d950e2b28312e651479b31e5b968074b6a46db10b2e821f2f77ed4b41dd4a135d12d67f26c68366646f46c5dc36365b40e6ec8463d758a04e7ce45483653e6100b27db7d97614e70cc06002967b4e301b1130e42277903545ad1530dd0a02e675d7b02c85241f50bc03b58c7a97090114cc36d1f45d67512593f507e44d45a76255d61d81b4331447515941c61033151dc54a53c2a483e35d0e933b01e1ba79f7ad6974817de81c7046754c47591da64519650b3890956aa1896ac3412ba6ff40657a48501f43b378688)]) := cp c200 (by decide +kernel)
def c202 : R (vc 202 683 467 10 [(0,0),(1,0),(0,2),(0,0),(0,0),(0,0),(0,6),(0,0),(0,8),(0,0),(1,0)] [(3,2,0x17a599f81f0f05dd3c1784b2910d55caf16dce33ca44f0f341a1d52040534ae678a707000a9d903ad3374d3985a578141d97d0a941091c5bfaa89d3be3f0e5f15163995a24a20135d2789653ea116537cc52c68560c053f271289f528c591c0932f4024983b30c8085a721cc167918f9d64849e7f6146e2219996cde73d8d8ce6c67412028678321da2053a4d2332c4340d0e5f9628dc3094c5773c1426ce74d188888e8181bb39109588998be79870e79f80103534a9d1520113a15a538253615a88791f9fa8c6421183cad21e477d8e97f619030e0335013da4a28dc3955a12b05b4b29e73cbb9c9dd7417d30c5961e67a18305b1ec219d0219f6),(67,9,0x101998ef3e56b66a60439a48fea78f4587280b3fc768dcee0dddb592891ea5c2386c790e8114093ba2947a8424412240aa1315180c0783995431363059076828484c64069e58a4938c17689e98fa402f69f4ae87162868ddeda7db44682d1c9ea849269296e44dcc59a2a41a437e5a73892601a7c7a8ed47d447253479a4a19510aa10a9e57222640a510da11b60e1f0550638d47f37e9795cf18ede53fda9314637f29a7b97950d9b280b422e0b4569375a5d07e4f8a0850b1aa9718e33a01a61c02127f25de65280903a7d0f167a990a0595a298e16e5b814e2843805296a0a7071164e560a8d4b1d12d15d1fa0225e4709815814771e0ed9d9f4)]) := cp c201 (by decide +kernel)
def c203 : R (vc 203 1747 1251 11 [(0,0),(0,1),(0,0),(0,0),(0,0),(0,5),(0,0),(0,0),(0,8),(0,0)] [(2,1,0x1470d51c9509389094b7b20bb8572b96ae8ae2e81a0664f90fb95928e69247badef49675517183082d30a07f11415f4d191b170c562d499779de31962896524131959da14955b1b2d6cc431f58dc4846a1a6060be3d09863f1fb120ccc328ac9f9982603711604d0a1b60e56e110828691bbceac5b077b285d82e0213f497c3b569a346daba8af751a8c36d8c1e20016de7099095a06a8456a2acf2a7d37ed1688df5d82ece8a93b9266be6e314c56017451f64fcc700e07f512048d08f2872aaecda29d2c8392ec32c69595dd2fa34221e47e2f74ccc8041824a2488523bd4478b609acad8a118651b8874116ce68976b9ce6c6790823fda225060413ab085691903b6461c7bd54b158f00b370211d0e0240542ac37),(101,9,0x68b708314d4350fd697a367cd1b50161693ba7697834fb8a4d51088a48716949e4a18e32a58b1a742484e8a4511e44f996f65aa654c059af527d4191046c8349cdbcf9b8fd8704304ca4572f488c9157e89b5a1e1d18ee70bb4475c7010f48c806f29c5929c2fc6b64d3d9cac782e8ba8673b0d6be7c6ae8d25f3efa764f4fbb186757f99c90e8e853e6fb50a2ab5f4a189942289d8bd0d17115808481e50cd994fa0ad139055f2b62c3b1b6b090073c430a665f64b1e871b488249c31102659adb8f59de0a5650082e0bc2883b18b2609c835648747de53e1c249765359d8c85451e318636e3821d0e82657d7c8fac126b0585f63817a2af69988b962e08f660ce45698df7b0022fc69f7f76b24c40c5648e80e541)]) := cp c202 (by decide +kernel)
def c204 : R (vc 204 5179 2071 13 [(0,0),(1,0),(0,0),(0,3),(0,0),(0,0),(0,6),(2,3),(1,0),(0,0),(0,10),(0,0),(0,12)] [(7,6,0x207b8ce168fba4cf123678321e526e0563985050cdf6b919292205caf19520945ccd081d57000de53e07fe055c7b6652dd587b9804228aa54364c883fe0ff7223865c8874a13432307b6fd761b9a20776a3e87c21cddf474d21bbd1df9f1852ec0a254b8f8f6a4b7a430f1b363b04c13104b94d2043d7f114245d8ed43188dd204bcc06126c26f31fda5369689eec1ca1ce9d7a1acca066004c7148dbd3daf391dc90ac29e8b37b13a48c669730d40c1cbb866053f3cde70648793e17e0e54c2d86b39de66d0399e4c6c98353ce3ddb81489648a917c0a0d380e51aac455358ff2173077864aff040124488971f78edc1953ac493a05b160d0093118c9eb9352e4406714405d076082e18722b83a515f2e3430afc760f9dcd21e0ed95f25010fd06c13c1de464263772e0edd48afc74340c8489efec3af19e167e01c2188b216164852e3c93109b0b2),(29,9,0x40a4c7ae307c94ad9dfe70b360af622801768c1a06871640b9ac9ab2322dd57630d6d3868ad81d1de9b7ae33529b71e5301eb5e49c098647307682a861d49237a7b9d467673d557850d7503889e4a09c9e075f6d595164b8ed25eb47b0bb91f373689a897f15c77d2cf98bc38e736044d153077765ab3c38e5e101d99840a307e737939ca344e68ae8568b4ac7b6fba78a7ee8a00b7ca72606a114101fd56acaca2d31b502944d09cac985e8e3d6965cc216087a820bac0e05aff1586cee5f9af11937885501f2a379e14761948b861d25aa70c19b45e36de26f11f8d302f139a7eb3a2ab3586ed6046433bcbbc4db5ce216572488c1e10ea5a54ce877a34f244caf91d08b0e09f1081f90ef99665ae4ddc324f98f9a3a199d4d6085e14680d910c40a150b5c282e84b94808ae55929224fb7089680aa5ddcb4522044a6b92975d66c7a6e909b52af008)]) := cp c203 (by decide +kernel)
def c205 : R (vc 205 673 502 10 [(0,0),(1,0),(0,0),(0,0),(2,3),(1,0),(0,0),(0,0),(0,1),(0,0)] [(2,1,0x729f500670c8724266c39990000e275026a29db6391405993044e951c50158f05aa7c0ea378588183e878cd9f610ff12dff8dca6a0dde054d7a61fb280532983216c3f20c326795497d1d5f43f0aa3d93a8e21d7868e270808960d8e65d3c99db96550b581de0b55b19142a69fc36dee8da9a99a973e0073f5b12b8d98e6517c41b3557a8689e7a6008148678426a6a5956e691c0474795f71468505f152ced519121411b5264b76d665954f82c39309728998d3d4da3a63733df426c312f05d43e862d8f965cf712892250dc9502d8f17d79dbf074976cda99900119d7c2b6423d9a99f0849cdc60e85c5fe399fa6c078cd5315f9b93c89536780032d52d),(3,2,0x1968318879812522b4342027d6fa52260e10e5648d2013fd728a26d869593a4160fc719c0743186d7e9ab2ada7079ca268aa7043463652901082619a5166c43e396fd9b52d3c2199421a9b7ec2d6b8f7194ca1d8c9a1a1d2f44853dfc5d9cf7f17c1914c3a8b11d8c16e1073164284dab5ad1391e5e02482374713b82f32db73629d8bc611d4946188b18c80859d5218077adb05c57283e8a2442306e4a021541a26a5ac9c1b5b4680c38140e8043b3b93035c290a40368a7b30d17619c472ce7995305199177c6b12e7ba68703850572c832d8594fc4f76d7b6c83310dc38649f2189a01801828f8830fa389b71d25842a5c8613e3887252947470ed9d4d4),(17,6,0x7687019140ec8052146a04d418a5d3043f5be195a5f2a65da5a5ca4c84a03e867b6a04d01ca541c779814e0d77029647c1d6acda88e1b9d4ad7326e1c912a060796252171f0460401bc7341530924318da3d4992da6c888bd0b7c80a709da10a4b3320872c85515144b8eb8e29f3123923c1135c95312950843c2ed590643502478281234de5254052671fc71808544d990e3e5d5a09623a8290d4f07863a1692c6f0d13d1f13f5e6315acac4a87e839b139ce54445f565706e86258d328a5a438c2f64e4228d8b1e1aea76235948066d56531cf7cc7709c8d30a1147a9a075dc95dcb68175161da769a69859d62d2e6b05b5803753cfc29c34019127a50d)]) := cp c204 (by decide +kernel)
def c206 : R (vc 206 991 546 10 [(0,0),(0,0),(0,2),(0,0),(0,0),(0,0),(0,6),(0,3),(0,0),(0,0),(0,10)] [(5,4,0x3127b82f11cdac38acb950305ed2a590d36807b03d2e7447d4aa573a1f545ec641a565ac94a73be851418bb8dcee351c437da91906e295ed622c1e7188ac4327588dfa9112807993688bb4f59abc1858eef9bb6b56940d719390ebe6862567f9fe7e19d912fcb42ed3318bde560c8a1318d0287b7f7b46844cd3c11f7655e4690b5124bac6c96c30d0f22ba080ebb9200dd867c1456c49a443819c4aec10043f1e35b969e1ef6c05a88b2651dc3355cbac72f16d742ae4638a6b01e99c4af23ec51c64cb8ac7a81fca5eec9a7c67e780fe0d6c43f4397c4ba1f6e799d777139aea14035a14167566f4f2aaf8f35d0334b2ce4f3bb9d974211818d11b9eb605609),(41,8,0x28970e946a82af1fba9b770c82613550f79cf984aaf578f327a46971a6a8588e6ef6e24cb1076b49f78c933c6a95144cf70113b6403df7836bef8cda5685f2e067c3f545faa8af34ac2661c06c8ddd91c1383ef76190e4a9a1eafa313268c92cc05f621f86aa9d8842e9db1582c573806a0a574d465ccd4d1953d56893d9a1f7505bbc451bb11738b6acf09b42213cd2f1b521b8d4e84ed784ea614e2f0cd08241f3d6b73dc9a3544604dce99a08d8d5d8043b8c584cf0e0ac46eddf1d3341688fd72a9093476ecdecd9ddf7ef7106eb2e4ff99749972ab0f910bff11f1ca0dc02e017cd1b1ab8995b1f4225319cd604937eff108b2ed48b5463bc6e45ec81d04)]) := cp c205 (by decide +kernel)
def c207 : R (vc 207 1153 371 11 [(0,0),(0,1),(0,0),(0,0),(0,0),(0,5),(0,0),(0,7),(0,0),(0,9),(0,0)] [(2,1,0x3a8e1054d208b911340f69cec628e0deddaae838c7b09885e58403dc397e2febc902b80362e2872246500ac8d511b67eb94a23a447cd19f1804242eb49831764a7f59e8d81a6badc888d58cd9d6a9041cefc9b88457d08a0b63cf2370c9f70df79aa9448c4d792fb88b12c228b5d22c0b0c0048d4b090ea11868b7c7f475d9bae33d08b8d7a8e7ce180442f61beb91201e165c9b96135f2ce56c932094d65361ab6115a3490a128862b20712a21ce08c3c15d0444450082d0010c99a1fe7d03619910d8a2cdd16c0f8e08e59026950e6a469193270970c8437156608421b9114005d30fc1e4bf01f1a67406c4189a5660be87442b1b8b11b0932424a1df795115c6c535431134384d88593dd060870eb0c718e059ec6ec1fd3e381),(103,10,0x23145e8225954b83448aa496119182278184a80118368eeb2d6d22bcff8671544c82f07c2cc0b87d36267a8760f2721ce38e141fd17887d1d28184a63932ba713ac64da0958140a902081246625c39b645908d2d4270b8b78eac122890647ca146585d91684c3ba0ac8b969350660fd97c4e88aa3aac31a71bd1ea676ee444ada5626117920365110171b1b911b4480f73c003ec11c423414f1099a22e6cce51ec2d31a85e406aa81042f617951060cac2da498d489176a021e112828b005fc280cd43d2acea46091a342b98361b204272d59ad60e0250a218a3ac8b61e11221c4f5eab7608475d8c22b4b103cd788d7f04480bb052243495da988b91751b21e4ea69d9c9763823d015b202a2e9d3883b51f015d62227ed0da11bdd)]) := cp c206 (by decide +kernel)
def c208 : R (vc 208 2551 2511 12 [(0,0),(0,0),(0,0),(0,3),(0,1),(0,0),(0,0),(0,7),(0,0),(1,0)] [(3,2,0x66a6424f04935a01eb1191ed1887762c54df59f7f660f2c008835989639e23f2fe20e08b1404927900559e28a37a74e97678ee5ae21189240a1b63385e724b9c81b45209351ab2934738ca6db5d37d053e4ff95d0e41f531e4d52407c03090710d06281917dc8690a850c0ea0ba1cd1dd1df0f439b93b4148f67693966626450ee6cd5aa4ce3526fb0d538b58140105403f7a68ba4543d37b274a10512045845b0f224773e8009345d711a3ad6fd3ef95070938a53c7608e57979b541b9a42ee8b026b25d0af7ac6b377783117f4dd4a567d1c964f0cf72511a53946b5cc6d03603561a832672b13a0e693a8047106205c54d69b048932d49121a0f75045ea2e60ed6329ad8658af61696d74133f0866615c41d725658310515a9db9f23037717f12554e06904b41c63051131005c517a8496688e42ad),(23,6,0x4a43511871864bb3c87c010639198788d6cc6ce43b6e617679e1d570014774c1c729e1184e25d310d8e992d62723c1e353e3b10e88c023d1a436c3bd4b62037927884511ca4c27e77da5e45a35ed54a39f7579ac0aa69c4499724649a738e2f36ad51d02493528b77b5911b01bf5240014e388856a51b41b2c09d07511166761a77c23b46907eb18974f3e06fb5b76f065c6da6b359d9663d155f65624112958604e38d7c61959675f330743f63a1132a15712661b013b0de1f057848724317817762658d19c2c555670888b31d1cb1c30798c34907bf9b05126bb9104d454c0990770157d55c503b15e9ca9115c736345f7b14b77dc3ca8b95a126679592539199559e59b9a834e6782640a129d8c142b66e1498d95052e41cc1da5cf62017f4f817b1789375ce3264dc0904634df7e71e23c9908503)]) := cp c207 (by decide +kernel)
def c209 : R (vc 209 5059 2511 13 [(0,0),(0,0),(0,0),(0,0),(1,3),(1,0),(0,0),(0,0),(0,0)] [(2,1,0x32eca19be0bf86e086221128d97702c156ba3882bf068855491a63023e9ea667e640c7d91307ba32fc209c84c0c03cb5749a4e5249f23d0b7492b36d0ca49ef109608bca0cbc79e2d4c3757131b2416b11538488b06a20d53047b3340088a5c4c3441583cc17224148c82a40d68fa4c49200fe90e30671bd41ecd7178907ccaec2f02f1ccece1af9159742ccdc043b0c797fc3484c9849084204003897705b0722b5684f06a8ab50ad1c9af09a6097b02d27041c40376d32391758b138aba2f14fc61497eced54100b622a1b71a962a574f453ca88c8b34047ad422fb1501cd89006c6204e1d4512451c95645d1d550eb2de44fa388d6952fa48940e98a0d211f4ceaeee5099abc4185102a54ea8b863cc1ea4dede884192bbb635156c3b05c480c0bc4a242194191590f976a2d940d245d32d2a8d25ecdc57d031dfc0e6b3ac3f3d046254418bad5408ca999bbbd093ca54),(13,5,0xfea12cb96d6b7339fd5de09f614305615c292781589400ea72147082ecb985398fd2bb1134ffc1282a50b885788e102f26547cd34c1e35e1e68b284a94da9e7d740c222264a32d96a4848bc73c25b539a0a9c0ee794af1d304559548b0e9b8483979b49891f33872be39e952aee95dd9d025faa267a8a8c2232ea44460f487ab381556bf309e924215e8ea58e63f344ea40902e7847dcadde0330f384c09a54e4fe64fe871d9a40219261725c76143177c47185229643bc881a02d5764198dce263138c30998afcd0e3184c38744cbb10c0a84b1121e5893e2a41a4104621854566af795e338cd44215385b6566a2a2d061068db6012d867a4fe204eec3da453e242d32079228c8f05c373683b984e6042128f5556efdf8edc21113c54f7bcb87539823e20d996c77885c5ea157963d0f023627d5fb82753df0eb1fa03ab25b900ddaefbb5ad36d082aabc8bf2f2cbf8eac)]) := cp c208 (by decide +kernel)
def c210 : R (vc 210 541 434 10 [(0,0),(0,0),(0,2),(0,0),(0,4),(3,3),(1,0),(1,4),(0,0),(0,0),(0,0),(0,0),(0,12)] [(11,6,0x506dd810e9ee6c5fd2f9a33d5012b4712d81b2d1fd5a5ce855a46c9505b8774f40e715c749c4e0ad4a76d802a8765500c600f61bc6b4d93e0bdb74a1996e0ff4e88a3b0b27dc830d015300ae73c202240c408aa468c52681a6bd5c52cef6b4305cc1d5543820ddf6f0c911e1168dd97d92d0b49c5c537465670f8c0369bf6e57236c9e02d4d8644f290281ac22818641c0d559c4d601080b9812c9483909c2fd901e0992bd5321d470097713c047ed4a2a0d07017d868e01e0631ad88418da581c27e8922a1b52909d03c014241a69c270d91a500911905107a0b3753c500fb3445b4404b474423c0f35ec054f9be42525139550e2157ac1e1580e7bd643fc106f5cf12802),(19,8,0x303ac1b51cbb5f0c36b1672a1ac0f20d7c5d136d0959c4f6f0c14e8a0604e072c941350a6a89f06d49051a5621fd440f5204ef31c437050a639d9199bc03893671b90ad1a181c7728c14d9e08341713e0e1e839529a725caf5e4ba5bd926650c3d4da229cd439701d46814d5a698601e83785055025003b8394ed666b4770e84c4d90f214bc4a807001e52e40c2a4ee1fc4e212156952a10175031d0205050084b1901553d39851d181c87508581c0097345c3ae102cdb37756d585812edb31ed1806c81354e07b210189fc841ea3d8d40b1b3340a576537601a97b138634ec4f52f3e5ab75a125fcd523892224dd075ca705185456a0308e8417e250cd3f1ec355842717b)]) := cp c209 (by decide +kernel)
def c211 : R (vc 211 1597 1590 11 [(0,0),(1,0),(0,0),(0,3),(0,0),(0,5),(0,0),(1,4),(0,0),(1,4),(0,0),(0,1),(0,0)] [(2,1,0x271dd261e6cec498e2c0e88058ab2ff31093a0e730bd62b52a9e64a8f0d453bcfe51d31268f6f0781b257ee905106519eb9eca238b911b8532db6aef300a1814dc5f54f6396c15b282d365b60085de2457c996e9be68b966efdc2300638a855455a6e1425bf202c9fced21172357188c136760892b2a5a6477a1490806ad870bd2c132ef57729116f462595d99d4762230ad35ad8ef6062b4b80d4633d5ca7f935c6eae6be53a0007c62d07123390b1e07d85d111280b7a6aaac756ace0aa500963a53844e46129cd161937d6aacd6dd589cbe293645eaa74013ba6a992856460229e21397401aca7d5d55efa1362eb8b261d4e95d5f778d9794b044275ca3ab5e2f401c84c62694dc95992824898eca835221920dbf9c7010cf9408b0f80dda49),(3,2,0x15f4ad2dab6521dd9b043725b58559f7205ad002db550b85cdb9d80c7b1d42d761a979f81853bb01d848c4ad5d4538c14504341e477cddaf038a88344e222882460903bce4b7cd98f206a511865522e540b25eb1238595294ebcb47b83e5dc3ad3af2781c4eab011b1d6896610d05c70004a5068c79102211be001372a048160ddb2235b51d50c542c0a088989995ad6cdd22c92b4d90fe9d6b9aa0dfda9070ce58f19aa5309b9de5332440907a4b95e280c124c4ee4fb94036502283a9a1012c47fd090526f0cd287864fa487d0753a070ceae3c6c0d23391f74b63a56e287901130f15e446501b82bc3403daa8142256c1f14266a4cb3ad19dbab91771d041b2af45d9b7506b1cc09c894de3f65628957b6641d9468055c9c160f2c2291e8c88),(5,4,0xfca9c60d21aa120975892da4a126e258d09ba223312cb94be5f630df56112dc445272ec5c8078bb808c768f6cfba8bbebf460a7809b6e9005b77bc87967e1d798d780bdcb4388e1c8db41d49b53a83261ecc48b3aa0ae9dd1452520139a2b975b6d13264b57700ebc473906c35fc3883e6df6f2a0adcab072011bd58125a27c9c95b05453fcd18c6d5a813aa77e145a0c71693768a55f8840e844a2fa366d3020996322e720442e5c45d2f8d183973bc80169170495d09c87d0328388de2660a52242d9a471d35bad0017aea60bf3080aa2e8be9f682547849310acefdd6b87cd56a9437a0366979aa2490d29004366cf2e47ec6d2f4130c087a87c4b8e00bb9237ec6b310373049601b0950574f48179803c91e119b92b34f936c2fc3b2260d2),(7,6,0x29e59554a04de943f3286deea3ae36b36d5116f896bfdaf3105a56352f94582f1714a5191277d1bc18411043cf78ba0390651facb6ce7b6002e4bdd4b055e02c62b91dad394ac8a18fce1790decbf3f2764f3470cd46d3654e3d729178b48289611a7d24519c1ff071758c728e36106d3f1306ea1fc865ab3fa26467ae21495a1510fa312acb3298f4167e26318e4d03799d45cea6e44749cf632b2d3a8c32f2844e7c76fca470d03c8bf2cac92bc8a163bcdfbd98c470ce881eb72399fdb3948885a28344174df5a6972790c58af0dea28f59960f6ccafcb67b86944be97f88eb619a8b197875133528680d2d900bc612b800aaf08934d961d2154b4249cc4daf62c1a70a48f23dc9e33d8c94edbf52d9ae3e0e78799ff616612e0ad587168cc5)]) := cp c210 (by decide +kernel)
def c212 : R (vc 212 2141 1150 12 [(0,0),(1,0),(0,0),(0,0),(0,4),(0,0),(0,0),(0,0),(0,8),(0,0),(0,10)] [(211,11,0x7865b16b43723553711302b45078505305f7da4515670986c52435ed61c4467d732b32e23e3c04e075037168267623a2cb03b80709a2854db41843b65b52f3c35c81da69d23658e4a30544d957f5517c874e3e480b1fa0f721f36c1a25a904224741e71822c5177590658013fa8041305580426b761c04b7520eb5436fc2d44ff3f962c00117c01e2782a17ca20a37e7105545a22e382329456e4fb2262c782680c3f92a522a69b1d10ae80236b84663f4f96614fe29d15b71152842b7f841f70265131a3923851317ed59809b6a21977f53575cf6db61f5063fb68f3811c07dc0fd6fe8255763674a93ff5b345961e2b48244282f540e6ea42f2933d980b43e26982861a56a0b068417b1a676d4902c362036d3711db3870eb6ec7bb74525b4fb67b0cd1850e56f458b50f00d72d0d366d22116b61c35c1fc6bb3f8)]) := cp c211 (by decide +kernel)
def c213 : R (vc 213 433 368 9 [(0,0),(0,0),(0,1),(0,0),(0,4),(0,0),(0,0),(0,7),(0,0),(0,0)] [(2,1,0xcea98f85f94381eb1da862e94248939ac87549c5d083f5fbf3063f98c373cc85589eb28d8917e711c344c33a29275a68b81b1c41674b970522628b3031e04a933032168380a4ec306a048bf1408ba238232e0e9ba740942f3f31884fd3adf2f1b12aff3241972921e676097f44a9f10583a169ceb86402c3d2b6a5083f245caf6c4c1178c55729b91bdf4512d959069a77ad4d4b9c8921b92817e9b3a9dcf0b80e307e69d6e7d43919cb32c106b0f5fb862f531b46ea3212207d9aa2d2056b1dcf66e4f61e9d1d46947638530d05400aca52d7b094946f3da91c9b8420f2c6fd5f50294b63134d6ceb8699b70685b),(53,8,0xc23a14861fea298737715a7e1bc7cf5a6101f8843cda1b025599468bb696cb5dbfb00ec4dabcd45745358289772346ccf0c0a7982e4640ec663c840baff8c8605cb2655c43c692a7ba49febc005c3363d56669a16e685ed6cc64d5b4da144f3c30ab563c5ceb8e00d45b34ba4115c70a12259d7711fb9696d0cb68754c9d4389fb703bdad483ba6cc0187079ca6a7014e9a290361a8e2924a9e0e0bb927bd493c94724a0f070bf5a0e06a44c41f02a2c17e30055953b2cff9aa4ce86560c523f7f04d332443072be49ac6d1462ce17a82f5d991939c725781cf644cf11af8278f12618d9a587812477ebb6a28551)]) := cp c212 (by decide +kernel)
def c214 : R (vc 214 2129 1957 12 [(0,0),(1,0),(0,2),(0,0),(0,0),(0,5),(0,0),(0,7),(0,0),(0,9),(0,0),(1,0)] [(3,2,0x4195da5ee03708750a6d679121c4e71bc79f6ad47b7a305b0ed6435363491180881f469468977c5da4c02f74e94147ce4ce3b15f82a04934520e71db3f625b4a01055d92665dc3543be46f66c2a25a15c334f5065f43e835103973f7bf7be4ca2a15b934347b76b44c4d00df2a57c96242e51e22d746c00424933c0b859b74b2337f829c11380e6d46fe23345f7526f53141cf1e94690844a646947b63d0ef68d2042c32443375dd09d0491fb50c7d424218b6e04253ec5b502235e5ca23a4142dc5ff4855a856840154c3488141ef6dd2d961705055438a43a31472b1c067840743839b65d7d484e5436b17cd0ad1f12394a727339a76843961223920e7b60146f967c2255343b10250782156254006d960d79b3fe7215d42ad27f15c3a04697563f614079215d69f14355b1553fd32704b4b63f360412e37b4c70c9470031),(71,10,0x5d20407913f471a45a0415f81f370d5703f103b0346f30861172070046a851d7bd2151e15627dd21c1137d172d23e43a09b6ee07f04f1a22be8280942173cf5a07887485c367e5bb3f04b463104f6db1fa74469e07d74354a4f03ca6a51042d172119a02e21123c2ce22a31329d40901431f52484b09d3eb4a254b17079d84312841d0c553f8460033a21320781a679064809c08372f62376c58b7e936f4806c90375071030504bf2d603982025348e0ec6801845990d84c60e732d5665fb1ef31625079e26d11c3b610778601719404c78c2296693ce38a3b532281653677f2404792760a255c42c5145614b323a56732162776d5ef65b6fa46530545423676082016801669907202f36881274a2a133a1863390594db6383c829a62f7fd33f0852d35152bd07605b82308b48e42d45d0d81d46ec2662e122d1f98331cf703)]) := cp c213 (by decide +kernel)
def c215 : R (vc 215 3607 2435 12 [(0,0),(0,1),(0,0),(0,0),(0,4),(0,0),(0,0),(0,7),(0,0),(0,9),(0,0)] [(2,1,0xa61a20cbb3f69309c6bdc705f966fd086a74011e71b22f54b49426929df9eb12144577923fa41ad04304312fa7916582675c17d975aadd61d1bdd4135b2bf9ed52628cd7a9ee0643547eb50a64b004cfa4af6912a580125d63cc9d6ee9b92ee915a6b9f8a06bc7a59727db2bad8d2006728182df99b796622733db9392d9bbd32d8ad8517d3c7620d1051328e2a73ea840d8c42667b5852e56475d7b2c5803483d5d1788886176ab667d2db4ae36a1b172a5cc27cbbda9a8366a4dcad402558d750453c7518032892bda989480257a7b85daedad3c4c4450c00d157988197630f7919a0ab25195fc0a636502a3678ab9d67f372aa833636690289dfc4245eae139b8ac136a80c1a72583636877544c106752b4ca108233364993d8a96372a6bbf15d0c08d8a7ecd3221f3129008db7a040f28f95be12916de3841940a0941cbb3),(107,10,0x885af6dda33baf6b2f585a7f3af2c492ead92a166c5424e5d818b0dcfc24a6adb4973476b3663db413df8d3653a097658613d0d9dba00aa5b60362c5cb88996a863862b5304a58300306203545181c697b10c6581508ea161c0f927b37c4fb7853e3215a6a27c944fe67b1ca93adf9c07c968491811777669e6620c900c9a426eb9959fe49d740209d8857f46ed602b9b0589d52d03506a40401128c2b596dc9a37290d7aa7efd8434b8ae9663d4378055c805c8d5ad609d73d3d3a0317d70e504a6ba0a30e336fa7a35210c70dd7b4d08f3a65b8eb7d6908aa48090d3ad5baca2559d2156563339c09581a0694d35666114fed284da2e58c44d7379c465320102d3be62250efb5e554acdadd6652e5136bd32fe3e90491296d26f57258a250c455a93aac5a9926d5933c9a476877565b85bc570834c7a0acd6470b4cc3c071d74)]) := cp c214 (by decide +kernel)
def c216 : R (vc 216 433 179 9 [(0,0),(0,0),(0,2),(0,0),(0,0),(0,5),(0,0),(0,7),(0,2),(1,0),(0,0),(0,11)] [(5,4,0x6498ee8cc98e86aec50f5bf5ba9ce21e192e61a80e2d764752b35bd985815483a2a5456c10d5722a75a6b24789cd2884391348e2423ca635b5169bd15b5a6fc04bd1937e16aab10c9c122c411ac4ed051bbdd8d389e6ac3413189ad364c32b9ed345ceae65709603fc34d0516764a9fca091c1845b14aed1a8a24f40c4b5a5c8457d29f418fb682dd197ac83489f1e66ded1eeb6c1aeb19ba29a50f48a52f9896cad95ab21da42782a0a8451c223e6d8e0c6e5cf90e0ae292cd8a191c91e085b004e0c1d009e0f2391baec7ccaa8b23b28cffa8c5e5cad6203aad4c965ab5b050325a222e1b4cc925004454236475a4e00cd),(43,9,0x16085a8644491f4b28c35a6fbb4aa0ea50469f66d7f124e076b77e5331d4536e84fc5b54996a60c624e8babead8ef4b077a3070ab6abe1b1696c7b32c2e2c30b018ced800b2d5742b6dde87a22e963a49388d237751a26fe6a7ed9b0cc25cd8430d42b55b4437a0002f2f2cfaec7b1c63b58b712d2074210a45d48321accd229f4ba05415ec0181c1714b4d66298b39e8ea894d83c56cd296d9f8093a9680301ad5f93b40fcaddeb2baf342d5ce6d1e28e6d6dc4a02f0e51625b0260aa8591aeb35a47110968855272238b652f36a5be488b2ab1e25a124056916c230e225cd131da9c043c8b8c2ecf8355ca14419ad841a1)]) := cp c215 (by decide +kernel)
def c217 : R (vc 217 1129 79 11 [(0,0),(0,0),(0,0),(0,3),(0,0),(0,0),(0,0),(0,1),(0,0)] [(2,1,0x36a714b90dc5f687949b4b36a2014c218314e0e0310e0a43a19d8661f2d1d7a3c140a6108e3843aac7de0ae923e059ab2f446a5ed0c8c372ef151e3417b25b44999d87c2c1b8ad61b2834e43c1562735001d7756fc2170792020edb2be3034a55160186124793dc2b76a7449a85d470fe212bdc7945815b16963476c7a131292ac62596458f014d801e1c0f9d829b1264034e1bef538d981807a868125ceb2813c908c421b64f0e53a3907688d8a1172082ae07c14d7b2e899417508d184b2bd85fa2a002852026c71f72ab1524449114513ed897b1745ca24508c0069c3da0aa192e6234279774026a8efb8f6970957992341e0c1f4aa7714dbc6fb3689662a070fc11c549e9b392c87cd6a4294ee2e8d31dd57c3f44ea2d492284f48cb17cf887d1c7410abc9f291),(3,2,0x7d6395c89a27d8729eb20441e265e0add0d6bf4d60d6738114a13133345b0413a93f64cce0b6758f00d4dad540c50d5e430796fb85231c576eecdc2d53ea3680f30961212901c535107d5200ac27ac51b100c889149cb0648400c1ae24d834498adaa4774bc0db0f526a949530307eca74808246d47b9c39fd09cd408b4517585250ac521868f9f626e7489e4ba1a36463001942977a98d15bc655c7e8038316868412aa1830060899c4d49425817861654928f5bee710bc0248d55e0914a7c21638f9cc54496e8165000c12f6b450e43942a034d90b62f277c98102606c21b4aac5eb1356d2b0324141c498659ca2592ab46b2878beaa82f06b909bb245240d3d23709a471c493810cde49bbbf7c24dd4198065e4203582169d045348a86ccd6d7b34b2a6504b608c)]) := cp c216 (by decide +kernel)
def c218 : R (vc 218 1747 906 11 [(0,0),(1,0),(0,0),(0,3),(0,4),(1,0),(0,0),(0,7),(2,3),(1,0),(0,0),(0,0),(0,12)] [(7,5,0x18fce479dc634ed28b675f15c921728874200f05246fe809b4014d7e4f00845906c606aa05d03ea6186951c80a4c9e668b20678f5316a50ef496bf4daa288a541b2e5c3d1614d3a24bb2b5293951fc143218401b5064fe5ce6f9b2df4a684fb1c0a96221a28ac9cd0c0bcaf0ce8ad8f67809194d1d58abf0836311836d482b9f21efc961d0e86111e66c2b8356d65bdf67c39fdad8311782682bd2d6a21b421113018f4961aca0c2ec932a432b64db32be47119099b873b4f3dddb2ff62edb5f30d01907e639ae6b4d9a1945a12e951e414b64f20df4b01d084f1c3194b726c7cdcb3416cad60f4ac028dc9d40a21db3d62c0ef82114e98c522eeab841542add1baf7a68bdc852b25b58c41f51ab3d91a9ecf7587915aed7b99e872a0ce9e3e4c76dde0e8d4b89b20490b),(31,9,0x3c37ab09d6d2a76152532656a8a2fc14113e7c36c8914dd73baf4da30447d8780eb697ef63216c4805ee6c4ad566163289ca177c46cb1a03809d4cd316321c5ab42a9fc710f4f59a98a0897f151212784fd2b3f70a09ef3949f72ef863a6625fcd8997a5d014aee7bb0a6c59b526afa487744d8af1bd56e91a1204c73dd6e56128c1bdefc4162f2ac793d90ef64c243004b0bdb24e7930b9284c426693188c69804425de3004b8206e221cf34cb2e85ad11ae030e355d0ca4cfc0ee688da3172443e4fd32600d1231da88e82d2229b08d8dbfa69ad4a614539945eb53cd25f5c9453152c8b92b3b9ebec6b31d9e95df2a2ac29fa5984319e5b4453f623e3117b54cde0e466308a4aecc8e7576584877249c95036fa956949fbf192fa5a452135ba8c35f3cfa6e6a290646)]) := cp c217 (by decide +kernel)
def c219 : R (vc 219 1831 1429 11 [(0,0),(0,1),(0,0),(0,0),(0,4),(0,0),(0,6),(0,0),(0,0),(0,9),(0,0)] [(2,1,0x15f1c97906c4921ec8c1c50be2698b8ec81040040908773e9275855566700388fef1a951c0945c3c57bbc47677a1e45d995666221140bdee7a918f36d439d0224641285d5c9dae386d6d38b0efc8b2b96b61682a58e071610724b1c00a7ae568e12d3e9dce0f2fcae57aee685158f23ecd3cba536d9edc733f4e2bcd2e3016534b7b4c37eee305c79b839102b0813b0ae8f8c792fc349aa2f651f3151b4c51dece94dae6134f42069faea52ac70ba582828b7ad920122b295de50ba23c61973a5591e6b945b4c832103d3bb43cc863db419bf2ed1be4090ee50d5749eb1166e2673e333ab87dc6c6946ad641829bbd66e290198550abb7fcf227bc8d645fc70739d80e25e380ed8ed4bd586cc786d0e6a78f1f8e95a76da68a76e035b94b21fc818b9412de47752637814715),(109,10,0x7b3c87cb4c651e7d55421cf40c46a12f463bd01af1637a4f9d0d349e0c668100aabca9e3bb6faaeced4e96340ef192ea0407a89f40af8f2107c69bc62f7aebc6cf3c609f73c8801ce24f58ba4746e53314772d407195832d96ba0514dce899efe3b423671ea687a2655df922a983562c0bda62c6c9af3eb17a0430467061518b84319b2c0f8c700d279d6dccc828ecf84e82ffbaf5d0334cd81323087268dcad7934045485dfa44418d3d372516625067d5513efbfdb812e5c69ccb95574f3b29eb50dda6e95a19a7a252d445b1ea34e883656f0009f6f64874b109eaa1c3d502addace8e2e38015348d58258a43912da8b91dd75492b789e1d0bfc45d9330f9b1630a4df0b7e90ee9224926a4e40bb4a80ba5473e21709b42e91baab9228981f930288e1ea3a62e5f36c36)]) := cp c218 (by decide +kernel)
def k220_3 := 0x7302c49dd490bbbd211bb3e26f2ccf946606056ee8c54c60361f95554b7de68d405c61b21147f1598860f10fd17f7116444887148d44bf84e505ee32fc8d3af1a9561b65d8bd3d6cd45f833d8ebea8d47a53d1efaf8c507bdfb7907530d7c72f0325495f802874d41323a0f21924cea1dbef2fbdd56116278d3ca67eb342f3d06a76599e7834707753d211e35a4dd5fa4b9367b4c8454f1ec19336831286dd3e92badf94cea3793d15a91afb4889146cf8539a2bc86d0eddf4d0bb10f1cc1f89712d75bd4928739b217dc55dc5412dde9d228cd2b13158137d414d4c062e403e50d3116154e79853795da6971f1a128ab459cc92718ada64b4637bcb2bb64018e40e6ea9f950f2e2838f0cf139aad4e5fdf215f0bd1242d5dfbcbe58973ecfe66f6d92486a3fb80d6fa3778d32fc15bc4573078eb0827dd40bcf2474024f9ba8e8583ad36d28a18420b6999a4084120999f89b10ef9d639093b9272e20e75186e42daca6
def c220_0 : R (vf 220 7873 7473 13 [(0,0),(1,0),(0,0),(1,0),(0,0),(0,0),(0,0),(0,7)] [(3,0,0x4ace8b08ad1f4bbaeaf4e562a3bb0b064151719330a89e5d8e589358db5a81879685912cd6fcb378666b84a338f79db01c882253826b29aa8e05b636b0967894ae8d0eb76eaea405de6c60d4ca538cbed88ae8ea684ddb4a8f8748dc78f2629129bfaccb5650f65e3d6c57923e31e35dd738253a147111596d35ebc229e11d3d7c25f6bb85a6dc065bd23c39ebd553246cb2c3a61a2f26e1e2c3024a948676483bc7e651ab9c7150b5f3573363c512086997100a42c3a258bd298883a96cdd32f9dbe9bb8dc0b02e682cfbbaac09bb9455ec04c24b4d7ab5f156ac0557f83afacb1caca60f48394362c7b3d95f7cec4759b492199025d1c7b23d52a9bcd978ed2c48b022b02ef48664302144a870e2b01a49d03702537bd2cf8ae411a2f3609c72c35d10e10ea73657db09b6097193065f5598db4c964385e0a1d865cf290248b2af5ee7671aca106a6db87b9ac0efc5a00ada833e1d9fe8b8f478df00fea1541eb930a1),(73,6,0x3d1cf4789a2ca956f70a32132b5565d8d756e059ddea6aa206919cacc560efa75753bbe76f01891a2c95d3525033fbea1621127c13ff2f771409dc8a4ca21890be60736d0d8db5427fc52dcfa6bb3103d5040b144c4ee490c4f5593d5103bddfe7a91a8accd72b62b08181bdb6a5b8f0c0ff1487800705de301fe551358519747cd2f63c7281d679d80259b18185303940b227909d4ccc06533e6bb4c229d242a26a450f58050b1970ddb12ceb1ec434d64137b4050fbd3bac72d2b4f93d9bccf7a9e139dea3c42a1676a44fa60e63f1da96d6361e31fe698946133235cbfc6e8a267041bc42168ac71f15b6fb8ae59c280562654f4ec155de50a9d60e55bbdd835d41afd7b520a8b6d3b3be06192254044f101e31e4e6a35ff5b1c9197e696cc7d42c7c63d4769a247bbc81e5d490b279cd05a69414566fe6e440143d703eadf1c95de3298fd12abc66ce7a018271b36241b2bad8a13fc1aa7766efa879dc1d0a0a3271)] [(3,6,k220_3)]) := cp c219 (by decide +kernel)
def c220_1 : R (vl 220 7873 7473 13 [3,73] [(3,k220_3)] [(0,0),(0,0),(0,0),(0,3),(0,0),(0,0),(0,0),(0,7)] []) := cp c220_0 (by decide +kernel)
def k221_11 := 0x81f557055320dccb00508d5a383b24ddc7e4d8e26aa90f0d69cb357a212ef195196b8628b35dfe2b362bd80254ea2cbc755ec020364a3c916cb48fb993615a839e855c5147d6a6d57a4a634d203b9fcfc960322c9846908702fad95228c72816ea92151be016ec1cbf8713e902128e8b8fc00c88b57b588aea12c21fe7029bde6a882ccb5d66b2506923111b255430a0fd28004b59464951f87a36ca4f41be938cd718929e436dc4e84708dca966dc7989aa6a8980923ac612a38505c9787ac5603ccaa902d50b841d4b404399ca22b52e6e9099349dcac3980850702ad88692609876884927506450a235820eea352c44a19b21429c65
def c221_0 : R (vf 221 359 104 9 [(0,0),(0,0),(0,2),(0,0),(0,4),(1,1)] [(11,0,0xa1d84f4b17c018e765758986a842d3a95d282620d4d043ac75c4c56abb66c04b181cbab9770d098337f52ec87aadc02c6600acad12702bbde97235387e57118f11466c76a0fe26ee6fb35075da923a9e692f51414af72150faf30832ac006672bdda0b8a14a94d78f83cd23a73b19fa4d7c0968856703cc9f2c3f0a6a7501013d210b4546506ac1d0ee789b1fbb4b65c179756e358011d2acc4fb89d42d6fd9040f923d11c615308de491445d8454c964d71a4a47b85a50c59c11cc2f30eba1d5580e0be44aa669bc06cd65190494078b4c9268adb18312c26a6c205b472164f3a8ca161519113ee5f550936ea74093cbaa895262c2be40)] [(11,1,k221_11)]) := cp c220_1 (by decide +kernel)
def c221_1 : R (vl 221 359 104 9 [11] [(11,k221_11)] [(0,0),(0,0),(0,2),(0,0),(0,0)] [(2,1,0x200ec4c9068975e90e2498406ada11719c8e2eca050303953c96f508b89be0db2cdde68c1db1d7c9f1d3dc3a079e84db0683a91a7f54208766b44664babc4f22319d0ad70d5d7e821acc65a663f980f2898b2748a09422d128209f16917023ebf1f831aec8964144bd968b3d3a895fa7d462087ac02d12600a71b47d243e17824e7460c389556099211d4615720d894a5c550ee7f742d8da334016d08df56b3d667919c39d557442a8a0a51c390d02794035b4c5340ca08fa1a82c4c1390ade0a1163089720e1c3a954939d3ea26e00f235247c4fcc6b26d5ca81b03e4213888328a4357cdd38ba67cf77a131807b28410343a760d0c25a),(5,3,0x822109c8c461ac443422b1c553b803e5cd1fa91fa10b3a11b2112b044ec67574157ab85a5009c9acb17b4934764f04a34da9a2a0d50734c6e5221274d6932e109fcf2cf3e33e455f4fbd05c51b0492805e01beab4876509c2b315c12dd4b9ab0994ea27e38ebb3f0dc5cf293868b25e9f8bbd5e0dc3a01666fe0ac61e12417accf11648cc9ccdc3214898ce4b99644706e50dcd32179d0173797994004c580406ebe1fcf5c5594026620487fc099c5da49301c6e5d1a135660f8529e7b76bb096167532c8257679f4f2f62ca997c4879c768a1f3619254d86e265f83155ab57297600863f619da7590f759c2676beb324974be548de0d40)]) := cp c221_0 (by decide +kernel)
def k222_13 := 0x4f54acd30f9cae904c10ead0d3541d0519c501a46e9513f86881e5a26c8761950e90799ad4068aa98bb424be3538dab4a0bbe52b6810d3d1673cc3e252b73404ce2fb38878a1a6736802b214c727c02482e3dcad254189fd94f6ed3d45a9d640100d7440a63aade685146b8844f342d148c7cf251f2504296912b964cade9b405d887c2b07e49d2f0ae1da02527e319b199cd005ad1d8a812ca60e545738923a22a2949062d00290ced090476940223f2bba4e2f66f10fa0b025569036e882039517374c7d8c04c246af6218614ff3320d4ad110ff09ab9832672a64d1e216b0a388a27741a46091e6b8d65e229f41b118481bd64494d9513d41e92d328cf04d38c4d23106c3f927c1e44f1f1e5cf331d0043f2fb00c5142faa20142ddd6bd23213411244c6e11ca8441c2ae65dbd41e
def c222_0 : R (vf 222 1327 307 11 [(0,0),(1,0),(0,0),(0,0),(0,4),(3,5),(1,0)] [(13,0,0x3f992a619c8a0028015e1ea3a250ce93e8a71162de3c35b7ef019cf965732224ae89736c1f9749c36650ed331753a12318798384c261a7adf1e92566c3bf612309c74b96b84fc22a2586ab685808b3eb1a13f8953887a4535069f064cc325d0f2019ab03e4f0d656883e9a04ba6796509824927cdf2b83b6363f66da4558382c29533cb636e71466d7b3ec7e41d20ebbf492d6a3ac5623cc468088a756e08c0816452fc1d91291cab413fc3c5f8ca4048b88309792e8d4124dda73a2b50853179a1d3fcbae7c19a6f64d055bb75ba2d4f42b90f23f535a513a00f160c071930600041a100d383b88c8bf36c171cd2673fe7dcb04a044189b3016ca7cdca1587c9864d237226d125e40840c87e58a830c025c1aab67ec401341bea2a0613225069efe8a093907cda1a12265b24a5df333),(17,2,0x3ac91012d30cc94c92dc6e4f88189fdc3af65b4e756ebf13244e0a8cdf98a78c6fc553de7a155afc0b89b2502990ab1ba37ae974484115c3f564ae41e0261b06706d8429f7071d7ba038670a4cb009452c0f9a7656f3089d105662aad039d707c3bc653cd93929dceaf9a5a3663a2a727acf46089267cf9a6dc603950ed0eb0f7ce9f243b8941032600bb99dca2673255872a8d8a028114d36309b88da53535523317138c44ea282b166586d17cfa1018ad666f0c0092d5206442a8a7a312cd504f118d21c1b27647c56e2a4803f12606314d1a46760c46661ab650d40721a2f96e4088d06d5484225ca5742e07e65275a80bbb3bf13a939552868528fc5b840d2c5bae04f29766e0d7072e60868979a0c054b35e2e7059bbb64978b30adaf875b1ea1c4674f67b9a927035c66e2c16d)] [(13,2,k222_13)]) := cp c221_1 (by decide +kernel)
def c222_1 : R (vl 222 1327 307 11 [13,17] [(13,k222_13)] [(0,0),(0,0),(0,0),(0,0),(0,4)] []) := cp c222_0 (by decide +kernel)
def k223_37 := 0x37639408d98584e6e8b7796aa9db3a24ea42a52b6e7eb9460dfb660a254337271b7364a65a29c0ae59f31665673666462e8b1ca63a693259c56875301aabac1e173d853bf78280c87df6a9d20998a785b076ba1822d3f3b04bb46804b80239f4b58bd042c3dfaa363a86b2aac5343882b8e4ca76cb26806ea1d57111c2f7ab2c0a9e3875034c74426ad33978c798c88b3e8a1dac196e29aa6992036eb36448a041300aac596c67eaa6e0d61593ce11a73f35486064246a36a0612600936db224607087c0a6c6bda1563efbeb84d52b4b606c91a87170eb5e3b365cac48616ffb05c194585e6a3c53754c8ba96b7569e449b1e9884288b3f480177b234ad6c93ab18ea419cd7472fd56c07b4cf6a8c96c982557525e778595a9dcb5d3ba09752d39525626725f4c2674b9f8d7d0566987dc69c5f594cc65998006d15cf2701236e8b76ae949f10591b5df1051eb
def c223_0 : R (vf 223 3361 1778 12 [(0,0),(1,0),(0,0),(0,1),(0,0),(0,0),(0,6)] [(37,4,0x58098c2e420f2db53d40000b45cb05c837f644f9cb76ccab71e41e5760fd8cc6140b2c2d34017c71c2d29598d85b0c9700e0c07cf3a4c90ca25b4842ae48b33a2a888b6ce0a56cd0a8085bb02cbed12095a713612ac52b6b715753529f8e80f508dcee96113dc50c98a9a327b095335b7246a5ca68a242d50901d84c0b5f6653f774f30b88b58d21e631c1c196c5319a8a90866383d7a99012c6e154594bb5c8d55d3a506a7c8075509cf67c2569b066e760b0329b6561cea0bbaaa68179985237538d8a64159e0ce58e11eb95b5fd11bb140d3848306b0c5de0c6773b67a5b2c7cad61a5db861ab06e171909e782b97c1c032c12bfa2ad93b24a1ad7fa8c3cc1b6e7e5a0a20a4f9cdb6380dcca95e45a43c03d6644a2f8a826710e492a99c442e14e08a06f5112c14633bf58272aa5ffbe11dc5e08530dd43dd05a2dac94500326fe8ea17974a650b967c452b)] [(37,0,k223_37)]) := cp c222_1 (by decide +kernel)
def c223_1 : R (vl 223 3361 1778 12 [37] [(37,k223_37)] [(0,0),(0,1),(0,0)] [(2,1,0x529ccf2d453bb41783c3ebde7f394671aababa0cb5288b5cb4426eb6544ccab2d245e7cd9930f4a064b688c68f03c1655fe017c4abf951708486a41b068091c961e77192350593b13716fe3396ae1544a34c168916caa06f534cc61434af991b47fc5d29a4e59b7cbb71d6cdb8d80acc05dc8ce83d4e4c1b537b4ccc985e7fe32a31a9b834084f9a51bf1dc84c45b5ac0ee71dd055ce35d84001b213aba234cfd625754c6479846288078070f8a21ac9be2cf5694ebc273433ab8d10139c123b418aff43772f833b420d74bf44bb2c10a553bd288543d92b5a5c536a271c7bb502843961c68936b8d9bc48685879414bb3cb8327daba97d42aa351a49f095b9fab8a605660cb39348f9c313d171c6c86fbb4dc365c89af95dc69c11450ca229d919b6b03f1945d2b26af82717aeaae6c82237287077048ff591cec5d11d03d03d62bfa42863a7ea3872ebe8b89),(3,2,0xa2c36fd117dd5e11964a66725b8b603f36c87889e46fc3cc1a9a52a29285be1c767699510f25f5cca89a27a5a138625146c34f11e76c4c4afd8d2a1dac33ae5188faa27ce2340738aeb4583ab836c9aa1d3bf93c34758ebfa453d07bcaa4b4a85f7cb998948693251c16a8c1a6bb7d3b989688726e1f37b85662677d159380383c18a9bace5cce4c4c7f486b42ba34774199089c77b17d042c345985b85adc7be0cc40378425471e0494e7570c0597a81c08c69e7b53c4b08b4308daab160bc200f9daa365164a1b9e87c433c7e7b2a3b090974d0e590857a4d8698d3c74c585188427573d7a5bb453fc4ca3d7cc238a25020d7060f64b199f9182f898e22806b0430e16481c38f614220a1481466ec9231cc8020c0c20d061e415460fa1f9c60aab13bfc85cc571c93649067745f91447e2becc0f9532359cebcba0914006551e85c41dcb869cbff9c963cb61)]) := cp c223_0 (by decide +kernel)
def k224_3 := 0x33c25b00f0a86f138e41806e2504eb0a50172b771199a0a04297cb1436b32380aa5378cb84b4667cb41b13197e55b2d035e0797025461747c79870c621a99d81d7237a31fb0cb7d184295931e43d6ad7fc0d85278d970f38b41d5667887808744b32f617f3b15af3929171a80401e758438114570c37675d0504d41bc4443625546eb5209863ed90859f2429602440955814857ff5368343877c37638de96046035d3ce0344951dc46e7df87898c2647b637968d8dc2b67417445521679aa3b808a71954a77b8428632bc90f9015c215e63b8db88959051d77b85d2251878502cf88c1939435fb4dd5ca1a93a103535306d6a06679088c67ab3a16ba22d4e844829399e1b88205d13d20ba7bf68a8b98eb7430d37a04e536f1b59164e16da1a34b78165046cb3ae06181d5b76d927424b7c874a5381d787853f9741885852442c298238b6b25cc76514e1f791a111
def k224_22 := 0x8690240577c2351b190132497f5f934a6f524a4ec1152d947b6c025247d83c74c8553056c20ec4dd52d3b096075f4351810de22a5593812ff5a774970b25632840d8177497692bd85a20c7d92074ed0ad3045138b44fe6853b671324779b63243828520b3229652ad2cf8dd23a97a3868742e24524ce7f94699776483cf61983b4a658b64d6722dc1474d27609509438183ee5815ae6973f75f70a25f16131388653672091fd41e70138444e8d730048107862d0e65f96215c24a48b17eb7c47b228126757a5ca7758fa63666741d50534d30f6ce1be1210bd1b60c366e03755098672a05d8d57372910ee63e85728186d9892223ae6596eb99011a16d2432da40f5dc0171c04cf3fd8216f922d5b050771d2dd0a57404db44885269240635455b33530837446c54f96c7528bd7ca8e51e47a52f598183687a0e46592415f51f87a38708266f61258fe87096e75f
def c224_0 : R (vf 224 2477 1306 12 [(0,0),(1,0),(0,1),(0,0),(0,0),(0,4)] [(223,6,0x56286336295a2fe8ba3fe0766bb78278697d2936fa6765e44510ac5941b65743148467f41648b20650fd1c06be8c732a07f7cd1dc2228c062323d4eb43912021880f00755a85016206283d2a12555306d34003283c753c2144230ba00617c7076314d24fa4bf0580b24d50525621207eb99484769228e2a767942a0e547994b4df50c7f407e50c81d66b4c24361ef6425624ee2f88ce36189269c3b558e4ac90497c29475f0ae35d70648c2e26a726934198984a5db98452b48d6248a46d96f059319c2be21e28984620d57863756306c8013650d238571d42d8026a90fc2c24861ac70f5288a050557167f13879d10075f8136887671194ad6597233785ae7d46492ad97714478f37132c07128a6b02893f115e6d265c22522f73b82d4e968d5bf5fe7386da8bb0e14a81611a849a22f4751276825982cc5878877dd0588d95401ca11903600398999f67d807444)] [(22,0,k224_22),(3,4,k224_3)]) := cp c223_1 (by decide +kernel)
def c224_1 : R (vl 224 2477 1306 12 [223] [(22,k224_22),(3,k224_3)] [(0,0),(0,0),(0,0),(0,3),(0,5),(0,5)] []) := cp c224_0 (by decide +kernel)
def k225_16 := 0x6f80eb1ef35da5c992383c0af71628a5daf388b921a576a2ed0c4f143c3fb89cb2e090702d48e23e4aefdb90828eacf9fdcea782264abc1f13c8f0a224d5f306f97413467dbd7c062a9e9368156238cf4092e4ae96a1d52080e76eccf570be7e61a4ad935f69180c7e6cad954569ae4c350557840e59c04079c3260ec37d49f40842100c500e7d6d9e3a752f721ac4a4845ee8f0a87848af8a491f60164186eb791259b9541e5a116d5d0085650dd87767fa5691868a2b1e4f27ae76ee0db21bda34ab81afe2f4f14fad8934804dcd40c179035a07d9899fe4060553b3da6066cb0e0ae47dbf33e7a1f92fbd4f9979c9a1ec438cdd985e41fac64c5a8bfd8f051e66266e8bc8f3f4cc7202699d9c92552b615e0609a74005
def c225_0 : R (vf 225 773 15 10 [(0,0),(0,0),(0,0),(0,0)] [] [(16,0,k225_16)]) := cp c224_1 (by decide +kernel)
def c225_1 : R (vl 225 773 15 10 [] [(16,k225_16)] [(0,0),(0,1),(0,0),(0,3),(0,0)] [(2,1,0x2edf59632496a546c545d15737e6e3142e07a8770d764e655701d6a91ac6a3017253a01ab918e7c829893f9d467a751e8dd2adc359453a5910808b0592a4aa8001fa113b4307ea7967a1ba408e92af46e6453a1baab860775518f4b412ec61c3005edce645ba85518798fc4f9e85be1380a94bd6df6ad42742057a5ffb3506abaa11bc48771790e24da7c069d1428cc158a1243ba6967809acaa701d21ae867bc02678a8b4a2468a2b9492d4b7c7fa32be8ad7e5e69e165209f221b356e4343dab88788a485a9f35366d5b5a76f8c04cc0d7993990e0644926014b969c959817cb0ca17d4acbcac0046ba4a2445ccc5256d56fc801351d1f98f7c5ca10caa0c658a95d8590901aaec44473121978e439431f086ae9525a9),(7,4,0xb7e7b30d5098c1c346e25c5feaf6f425448600b960e16a06a071a4907d7a7f97366cf0a062eb22afa9e9db0a07034c71166507a5d19d934b2c8842991d0ce7744b6362c7ada3a3871b71a596eccb8df1281e37fdb4139044cea416a785644f728e4adcdeaaa7117841a5a3f5b8c287dfc1362104caeb3c7db40890f47ca1e6c07ec3968224cac76d4adbfdd92be689c98e44134602acb5afa008395b6313144e742964985b170019e83889db3002a1b1d96c02ec59c1e6d0d91ce70a11c9b9201751e23d53e2da6d3ca04c09b07eae154c5994efd68690a48e05cad13208e0fee66e1afbd1668d2d864ada271a89e17e9ac188f0a3abd1d219732804e7ce664ba6f41aaf8d08b3e93dbb87624ce2936e293114c06496b220)]) := cp c225_0 (by decide +kernel)
def k226_15 := 0x2370cd99185457e8e56459517d8d6d5ca36290845398c1c540a459bd3e1a0036e9d3064c170a2c21c1586c6345d1984dc5518787229156d30320a85dc1717485921877e4db5c6673ea30748df0e40e4a9947cde611e6b902061124234c3f2da553020b848f971d154522e58dc39ed4c4a90576c7f98c5b6e548028af6208b755628b9965568a9b815118b0969071b50494e17a2d2d3c9fc6660a6b4af848e9544c43b4df90cdd9683d4b0e2904a215e144be575f0e637a4e690592e8f14f91a39403a282c9e9085259e27c914844c11dfc9f5ce5503114e5c4cccc19e0d19117324fe4dc65765f09592b011a12f5d42cd9b14da4216733002f5ac1b9d44729556755f195e123dc040fe810698f1181c1264341e58299b9a44f1
def c226_0 : R (vf 226 661 451 10 [(0,0),(1,0),(0,0),(0,3),(0,0),(0,5)] [] [(15,0,k226_15)]) := cp c225_1 (by decide +kernel)
def c226_1 : R (vl 226 661 451 10 [] [(15,k226_15)] [(0,0),(1,0),(0,1),(0,0),(1,0)] [(3,2,0x1d55fce84cc904dcff3ed3e818431186d91a1194d38971af07dc19e87d2aa5ca04845b467558f28113e7922d13a768f9cf13890581ca875540a57295151290be415ca211dc9b99f06170a39843f993398008c60944e785ec36488ad4f847428de04a4e7f45c45c6a2ed2214a8b3e5ad4e05a4968a6048f5e87522a794e0d691df2268ac75db65856e790d271e0609224965016346b1ad60718f322e688883807cf0992162a167205849c647838bc4ec6010083250df5fa402c5ac18133a4e4f7747b550621d13585a6c7655b5c4c12d675581cb3a4371365860e58344f492df203dfe7210e695c16d850989db43dc75ea93490913d9d26557c1b41980cf591e229001242c9991157431b50a47c3193977048551613a6836fa8a),(5,3,0x1905695b22582a36119f2690c5335363878db3835fc2a4932a5dc47a6f1053e27d919158b8e0a0944b7521f10ac7073805995625c9e46217d5704e870be5e4c4169e0891241b1044ddd03d1562c5db719167486e192107edc88cc9680cf77450aa22899eda08551750676869570065885a416cca9094eb68e1c10d929be708dc199bdbf7a036264ee6724d394ac721992e46d8251b9197e0053e020de3f8ff2007422605195167c9946fdda7060e4f51b4d61d229684bc8e0e0128996e441ff67d3e0092899c41000601c5e893c3361cf598c5a471c73987e6e15b2822273c7a69a733e45359d19961d96498a169b98a60c1ac9791e2a730e0602473244872d515c85a7853a7fe5b245aa18114000ec6e27d7050c0417a70e48)]) := cp c226_0 (by decide +kernel)
def k227_14 := 0x1437984954ea8e8ca9a048fbf841d448aa3d612c013d7eb37e389b12e73a0a1cf85487ab60f772d1c8eb58734ea6f420b8f60c0279b00a4c34aaab04e3aec99ac6cb6d4e4b226f10166876fd7e9c8b344a0756816b16207db4261ce65c10e02a6046d2e7c4483bd2728088052c678879111c560bc9c26d76233d884067991826e1b1b2736820215a210179c570009802df308183854aa830ce497784f531812c19005db2c9f21131261a1a62f1486a34e6838b5f0a4c548bae9c53920aab22d0c8fecf6d61576bb4a7cdcc28e2822d2e94c81bacf4326327524cf084320a31aa3553e6288e06f70b6e04e3b696e25068c90d2ff06fb13805277e124c56064
def c227_0 : R (vf 227 389 59 9 [(0,0),(0,1),(0,0),(0,0),(0,3)] [(113,4,0xbe55172d83caa881ae66d43ca721f79408b81a846251e10567a5dae90737c4a285d56320b4a263b9c06bb8e4386779b94841f033c5b9acadb1b5cf5567f2ae787e8c0d07a083d8be6d39808c1854d575c9fe50b4152fe77601cceb2093be864b110ab0f128c25dc4c6645875fb4bb63eefee87e33a3f7c0a5c01a947ab427cce320d9ab64232e8062d02d450e85ada8901497e87e7a107bc91a30ebf3629e0c35d9c31702231a86729da411d30b0d968b1d038380a5b125f69159b72446f72a519a8d3638999f752b0b8d145bbd19411710d1d2909b7b972b49f2c436050e3c400fe9d4404a802867c9c740b02522182a3ac5c44bca44f26122008719d51)] [(14,0,k227_14),(1,0,0)]) := cp c226_1 (by decide +kernel)
def c227_1 : R (vl 227 389 59 9 [113] [(14,k227_14),(1,0)] [(0,0),(0,0),(0,0),(0,4),(0,0)] [(2,1,0xd84f32874e03073ae64a003db0884b308bb41e3967536930cc0de8ab3d53c8c7ea0a9822757799b2304cd0c14caa03030c9b4543a276bc2e032fd36945948ee70456c1ef1044847cd6712a83e563e7c9f2c2364b0bc29654e33106eeb9c82ed6a865920d3508a8dd75678442555f52b6c690d969e6bec5a016a36a6642ac6cd406d543353154ee170e388706e11990e81d486f314e11f57afc6747895464257be124aa9a251c4ba3a8b0823f529e1780ebe6a9b6908463285fc363140e381a3b4f23cee6848ceea5bb1124ce1569bd2aac364460a8d7e27f007bb45f2e905a1865e4822781ebe886790606a24096acb155d37e76f3578a97ce24d5e12150)]) := cp c227_0 (by decide +kernel)
def k228_17 := 0x124447a154c8aba1646543868c7a82d4541bc3e15b06b000bb95502621ce417172ca10d0c2e8ceb383807e6df004211955f24896f2009207b62ca4589f0ec2fc40218e29be1a56382019e00662e07a06af56fade9dd46451a8fd5ea2952a9141f86c7a03e0000b185ac11c9358660a419020228c9a21d9c71f66789630c42cc018723b04b11d9814e460ee91c38b1e65b04c11c7f90b1eca5f1ec0319b8fa4acbc5ef24c7628310683576625d25033548e81ef8ab2085508f44e302a09a683161a6da07141162040d0065878341d4442180b1cec95809673d9d99945251589a84496569e8a1c5529655405262002dc0bb16d82352d9b1312cc21320a2d2c056cbb81a4b194208738c31c6fbd702e6b443bbc5f9098dbb5b86709da49c445a0017c47d1f0b9d9815039edadd5c215c3021f7a1f12306172a25
def k228_21 := 0x5724125733909cbf99a58d1dd0f058842a082fad222a6550506c17477ca5bf48441ad361b34ac14052aab8cd21908a4a166579d41db8ecb3040ab0278b48c742763cb3d012ec64922d982ed096b5062bb4556211f09f721089d5b9513a6b995f2441288885b23c8063300c0dd412c15fa044444b31b2342662ca5f9aa642b13d4cb4f2822f8789cc31aa312802c15a5edf1c5a494d69d12ba2b90b423c526e3245a6137268ff131bb0456a1c9234134eaf9e2c2219cf60b42b51b91a5b58678ec5895324c5200b12a9a87d4021f742c1a4db53abde294a689a92409ebea1d1278cc00060bcb5dee19833d70f830df10be8fcb897dc4323ec40258182c8e2c8b9201c28c1f5a778a2f397114f3da81d4025c8f6ed05680e2e677c0d8982a04e4dbc263f4325850990ae3f8f30d246c95a083d48fa5b21929b
def c228_0 : R (vf 228 1171 663 11 [(0,0),(0,0),(0,0),(0,0),(0,4),(0,3)] [(227,6,0xa99dc2173388150bbec10aff61190c23b070fa8435185fe322ed5242981113474eab1929b2018c1debc242de2c0c738b05e0715e9df62ac040f1a8212dad16042370c943b9090ee974b6878706ffd061d3588525c89fb3703895f1ab8f61095834518249c3209721eb44618c518255c6a1a74466ce320784d887df50a8198a7ccd45938c2204d14474ee9c979be6ce92d8ac8202c4b06580909869cae9732867ba241df03af66442b12f637577a595c432e48a015f84088203c540c193c1b602067dd72178d2875bc09a89a9202cc915c63c201b8b0da261498875c2be96bb338585602920c7263752faca2fc044a4b465eed491ea7b88c3e14a2c6656580b92c57a2ab00ebca824a1888c0d6e91e0620ce3c0dee3e0d3812f3a313638371c19447477acc513c6d75a04204c061a65e46d2cf2ead5cac12c)] [(21,0,k228_21),(17,1,k228_17)]) := cp c227_1 (by decide +kernel)
def c228_1 : R (vl 228 1171 663 11 [227] [(21,k228_21),(17,k228_17)] [(0,0),(0,0),(0,2),(0,0),(0,5)] []) := cp c228_0 (by decide +kernel)
def k229_19 := 0x95e88a47616a7b7422328fd655484bba57608784163b0a6658464f4e5da4c41276bc9dd2351743e43896539788b279b0e27c15ee3c560c564e085a9f9a03948f1216a0085273802a0e53b07a1e08c39f1063279a57a839651e0f589442a7b1363158b9e14f278824bab9d095a74dcbdb8178b85c17c5613c0a9134399b0a5f839c72e11aa6ae9b0f1d25898bc4084d93409a033ee5bbc83c053f7dca39408c8357c3e90e96cdc88ecaecc15cc7b2ea260c4b5dd9525f1a6d49af2499b3e5b0751f800905e509463dc954b0c64c42be6601431c483437c7108e218de4e151d5214e0a7a97
def c229_0 : R (vf 229 241 211 8 [(0,0),(1,0),(0,0),(0,0),(1,4),(1,0)] [(19,2,0xefbd93d6581e97bee5b0b7955e1f516163e2c8374a3916cec62322d7a0dd3dc4d6391c27160604d0b01ccf7ba20035950206d7ac91c353b55267539d0511572bdac30c443d6b356cdd00a7cbd68ea6a4970dc57c134fa82c58da1bba3722878a5675885c6362500d836e29d0747515e376d1b748c312153017b94de740882648dbd97391276537599a70005342e49a0250191774d96a886075c24406546461e5320da86497cb00c70378df0a9ff0d8426e82bc55a55f94abd7e2acba3db983571fea0ee2b19b86e2ac6eb2e321aa048c24281b2d742715069c5b175bdf13646b732f9a09)] [(19,0,k229_19)]) := cp c228_1 (by decide +kernel)
def c229_1 : R (vl 229 241 211 8 [19] [(19,k229_19)] [(0,0),(0,0),(0,1),(0,0)] [(2,1,0xeb84c4e0035abb3125e163daa824073247ec458a7a51d4ac85b326c97c43600cb6a9c49e2cdd7381efb373c0313b10760872474a2b5609a9b53f3a82af60d0d6a3c7b4a3d008524791911f7890104b379164ef263c6fdc9a747852561e2b341a80b5e9ee6195e6ca5cac6a4359cea7705f64c6a3128eaf4f270a60a994a30c272606327512a60a251eaf9a9ee53c4dc00fdd89aec4bec1ebe3a1b79f14325d5c6f4310871c6e885d26539878788173706bde6cedd5b38f41776ceb2e0cde96aea0bf8a3ed47dafc5af650e6a3c63c03bac49458b840edc5c80efb4a5c557602b9235aa12),(3,2,0xe04c3b623815d5ce9a44a3728f93206e428edc6755bcd8d1a0685dc51115a31f43000d88678a57372622b0697a8238065e03b06b4edfa6a73e040d7fb1b16bea4d7d4492484fa0cfa5eddb16452574aa16dae424715496012dc391108fb59edc93929db587e04c84c309ef374f14b337a162baab8e59c571c830b5f0ac2dd06c9ddf458b5b551c224c817a93af3ac653d52818247cdb270fb7ce8254729c3bca560e6db91be20b007393a359b701205ab641db9bd861b7e50bdcc98930a4d23b59821a3374d0e6ec636dd8016db09eae455e563d3f99367eee3a5e66cf36162d32bea037)]) := cp c229_0 (by decide +kernel)
def k230_4 := 0x22d6666a9b1a17255f47d037b8ce3b6e54d909d15b0bdcbc1655ec06861ec5876db37c82e0a2a8599581a1cb14aec67dfb45dabd499f0a4408764584661c54906797e9d8d1ab813a3d8256c61bd61a0be0e52833410a48e8609ca0b9366459c5e0c5e70bdccc40ed4bb24a1943a6a49d5b16c9a0b6d6e879e3828035af1286396e25d165d1f68512d2bae14396b434ce47ab6235bc87af63b81a1525732cc01c1918c2bd1f989128dd45e4abf31e4581940ab01f69d2f8cb62f597df3d795dda06609956d412bb5c4dc09528565a6cbeff8328a7d43093b05aa708b8a873c839449d79a2e71e4677a8c36e87f0be937460c41aafb2cd8d5269c82b739736b734371b56b687e1ab0b9c61752e79a25833d24e292e40d703985ce2ab33ca557
def k230_25 := 0x149b66a82e9768b93985aea80a6925802b78c9399612693e2fd1780eea56106c725d525863c89b8ba81192d47470f46c8981953b0a4c3a2fa9c4d80a17451872598e2a8e82c25ba728481856a8b0ad16f4b02d1eb1ab299ec6c6cbf9c92e55efe386d1baeab76120d0e08bf4c34897c89d37ab90d546f51061b5046981022ac0ada88d74c9ae7c29dba1305aa226eeb949dcbaa11802d50299ddb327fcad8ea43554107b67cd333b144407fb7462ac6145d91a530f036b3f514eea5a1cb071777f307d08293ecfc7f40250cbd363f0dccc68efa99555cfb39c151b7de5a640be48a279e17e3a1b69a6728d491141382a6f79071d44cf481de56e4775e5d4782657d96e7028d3eb58286628b7023e15256b03139d81055e26326b46bf410e8
def c230_0 : R (vf 230 859 172 10 [(0,0),(0,0),(0,1),(0,0),(0,0),(0,5)] [(229,6,0x3549e81cf2ef6d2560fea87420180aee5c4586687fcbe32799a83358d28e58cc5e73e2e5260b8348c39ade602951a9d84af6745244583f0226d5281ccd3547fa9f210259f121d8b43548fa86a453a5ecd4baaba6dcbc180af3c075261fc2b4e41604d55abd0e1c638e9c5a1854d21a836d54705928d94ae1a61f03cbbddf71492016b2ccdd2d06ec416a8b744f602b2cb55b3620b9534131ab7c29df61f596046c8e8092185854daa67a5a812b99b07cae0b20a17758821568deb0b1604ee4586d09c13d039ef5ca3c6c877ca19227c4424ef8b34890420235d8b6be949c68f04f0d5359ed40620740852137d121c9bb2f7fe780b03691b1a39e5a27b5668e030326fa5d21438053e83fd1c716598e5156198409af9829cde3375b525221)] [(25,0,k230_25),(4,4,k230_4)]) := cp c229_1 (by decide +kernel)
def c230_1 : R (vl 230 859 172 10 [229] [(25,k230_25),(4,k230_4)] [(0,0),(0,0),(0,0),(0,4),(0,4)] []) := cp c230_0 (by decide +kernel)
def k231_23 := 0x3fb6bf71b0643f43826a04cb79a08268381a36142807a35715c8b65f56f56993700923c733738e4d736e8971e86e93e76f71f030056d14443d5976901cc1e651224143000a7c44b784e75e78012c02f6dd71c1721ee05a5268f28087953857c91667d96bf71a4f245161c81561d2a11e503816c48a5828ba27669c5c78e804040314c22790122153071240663724f68d40f3ab2594fa3a82ad8be6b55276b877e5a009e2ff17166b13050825470950359038234313d8076541cc2e092d84b02a08716261b3878580836ae4474be60a2277c56a57df0573a68628ef63928b0cd3a50677ee7ad4c03ec2f70915d61733c42895350cb62a8da8ce2308b507508a7f70fb0b13ce0176475061a22c112c6ee0c28c92c42320ff1d375e6de5996d523e27a2866f773d6232ad90164c80f2f47fd1ab2a95dd7b32b290686925d7a627b36c7344cf2566fa8858bd01857870f03338f4e747d1e26db1c8
def c231_0 : R (vf 231 2351 1401 12 [(0,0),(0,0),(0,2),(0,0),(0,4),(0,0),(0,6)] [(23,3,0x275796df3728658d642307a8d958c0b46838c35238f44d73c908467e55d20b1c951b90d5ee7cb0f010500a6722fc6cf81a06f8cf4e840b8e98fe71c8580c67843358e91476d618d4b878704e8eb16771d8177832e42e051d33c0692817916ef8885104403c962e50b61631355739d74c8aa0e43c888539e16e7024ab40740a57959e5ce4474592aa3e744f56e31936d3302a40350c00eb6640bf54c5161be03631b42d8a02fc45429951b7f781a6df6f570a1086a06790244c926471503c29f25a3f88bd2c114f9213d856d86146b81a6b585a1fc7c36ce63271c2e954d3265b843024f24c3fa74c1b377f0f20ea8940de1182895335d90e704a1923e62f410b45d3668b70e84246c352f0c82331d28197418b32c85c20aa1f566f0383972b34a102a92e1712363dd1df6787d75db13365f2193da5f46ac7b125b67162b4fe7c66214c41c86db3f86ef0237787ec42324e41a03734d7747f5)] [(23,0,k231_23)]) := cp c230_1 (by decide +kernel)
def c231_1 : R (vl 231 2351 1401 12 [23] [(23,k231_23)] [(0,0),(0,1),(1,0),(0,0)] [(2,1,0x24c25905c0643703184511db8563a41cd20f4b17a94e661a6c06eb56e8a703553d2b18608596ca42d4455950248ef23713482e76a0562f542512d8f61373ad25c1233fa7208127940908e61090aa65214a6b944f7c477d67420f1f50d05161e005909a86271c5655b44366356647da35332e7e057b79c56f7f15963a76982b936b1911d97c84eb4946a53d233808b78f44f3e72fc6f488a8757be75f5906c56c05d75358766dd0bb0ef5133471ae3a08b741025e6a18db0981fc6e943b66a81d17d8e620a2b04f825127d3911003e455b2ed2766985c010719c80d4a754167b43d2833f73ea22f8905f428c8885825fe5ed7b585412f4920e218c38c1e88c51c91f81286670b644e35a2cf1e574534244b6060f122a4f22918414be5a68437e97d75672586df4e73c115d3dd4534ce69f6181cf73b3785fd6a05360fe4df2f50303830515315a00bf87472b4f98133ac7992204e012d0ec633),(5,3,0x3720168e74278974f65f523583607c1780661b53315de2964f62880f67722444ca6973751e906c9107e657960969e8f238c1fe3166ad3664c63798b04870f834b53945f83610a2c629c4f286d7233cb0135d83cf0848a023355003155f0b087f63533b2e42b502b51759c2716b73e40443240d901c5e65d933a29a03023316e2b97436902225ab8f154936766563b92768f4f26db3cf6b45f24ea2351cf2bc5ef53b5a67180f412d33101750a3a546c4378fd2b785373e1d20f616427a5334454095901c45fb60e8f33998fb6117db2094d95742fb34200e9113e84624a25cc6c63119011d207266567d4491323a52e947b7255cd0ea0b51520af3142205e90336838c17066a03144de7ba3006d82ad21a2771e669186a2065960fb5c51846d52193ec3413e67655990e040938417448b4921c45005611a272a4885ab04f7504cb5ba2311e42ce36c0e131275974b2070a22f90e04306ea85a)]) := cp c231_0 (by decide +kernel)
def k232_11 := 0x717352fedce39e81993eeed31137da1d9a7e2c3457cabfefcb6e8943e19b9dc48624c21927f6eebed5d207932e03e65d1f003a848924be7eeeab9c95236216619abd82e17b5e4ce9a44bcaa9dc9aeffcbb8c0040fa7818ac63e17df1ee92672ac524f3442d316f2ae04c62613bd6585fda1578794ad9773f33d3725c18ea80a39a3c7a61e64a965576a3266fd55c8277987f2109f08cce71f2a8ba81acaf61fa0a37d4acf91f30ca08242d3c8baca7232e357c4761719b8e300e2add7426173632ab92c2919404c38bb24e3c1bfca7e64835240d031d8f2541e25f2fabeccb74af31f7eacdbf5c997580f22ed3fd84ac7b62b5022f0dc036f38103481d46d9a606a2d296
def c232_0 : R (vf 232 509 266 9 [(0,0),(0,0),(0,2),(0,0),(0,4),(0,1)] [(11,0,0x79c5c64561cd78533801ca1a2efc15fbeca96902f560394eb0a93f09bde035268416d6b40f7438e1b7a5b43418fa77a8c4aac89c0490c619c082505b87f08d4155f953199f4f0266e0361ca324684b91cc10c002ec5cc478dc4e01ac1645a92d5f36d486bec378fd6a7d1846282f373511c52745a4feed8140c967e2948f5e90bc27e94de4b770087a1a2f6a68161f8134090802487db3bbc2c1e8853784fe8bd04e8b940c98181a0a1c7b5a2ba52cd0a391ce041e2c1d9016297fd094b0a30b277c6c5481de4ac0a62bb6f898c13f9cd0da568f04e520743bb2ec4f05232ea1cc836b7a9095e43077665c28f9e90c9f26829e81e646233f980a7a7fac2c3e5751d95105)] [(11,1,k232_11)]) := cp c231_1 (by decide +kernel)
def c232_1 : R (vl 232 509 266 9 [11] [(11,k232_11)] [(0,0),(1,0),(0,2),(1,0),(0,0),(1,0)] [(3,2,0x74793670e2133b47909e3d0ad48d5de21d6ccb113990c82136a9a1b944587a48467c1ec598c351d3b7be4a7f7b9020a6cba20a0dc68634fd3dc4b071b318e0da2e68e739923ad4d89e8a9ce659c83da47b59678859d7a372ea4637ef38545dfdd52a626215444454442134e6dbab44dde3fadb090234b047a773f28777d2e8bd8e44d7ce18bb28a1a562379c3f079a7f07876f54d5a7952c8b6139f7bea71ab764be23afc60fa255a0c8f709ce72494881b662844b0a76c592ac33ec3628f02c2c99fdc8e300afbf7ce3e86d93ef19a6458bc5ff1f46e40756c3b9882f3d3a20282e70736ad29fa75ed0add076c3cb3d9495e2013a363ac7391a1bab2a56534fc2276231),(7,4,0x6568afbd87f3b55088ae2f73755d56cc1039645a589d48fba97a693fcbea82071be74df3d46e92564b90bf42bed66bd03e207f2eae6d458543cc3a5fdfdb9458c297b56be54de4dceb54ccc38bf661348dbeb51e0d95e5b4633b3027fcee495d28a3080d1e2731062309d1f11a6bbf947aabceeade416ed3345e51a46e3b7d4489392e25e8684c1f39ae7b8c5a76969b2dac2705b9147d60345446b341cab2f5765f50f80a1862a41f9aaff3d6c03518dbcd54ef3581705935bbd98a85fc1f89b067c53cb12e554a9b72ba44fd7909c97bd32941a6d050a976718b4e54f29156ea7cbede1670cf33987f33d58633861286b6ab1c1be1fe91994abb4032c7b6d553dcd46d)]) := cp c232_0 (by decide +kernel)
def k233_29 := 0xbf658f00c6c56b4ce2469fc799e55d2a77b48049606ba572342dd3b7eec32e60563c6256bcb1d80cd2ccecf7a1e53549c0a0047252730e8e79e435d261ba79f4330537cc1120bd6466481d6566729aad7eba606379ac558cce77d641625624284b8a684603c47dbcd1a987a3e30a2f8e722bb646d4cd06e117333645fd9ee8a522d625046af4f14bda1464c4c33a9165942af941f644305da1fa6103b22b1cf5034d92730505aa80653ceb36361acb1e4a216719c3cce74e4ac290cc01427833c430ecc198fa804b4a90d3d9253d2c4db11f47c55f5913717f105c26421380fd454aaa49e6caa448096adc9b0708db8158a03429980be9a6d04be325751cca34fb4f12b72173b961a1880963d87027a2b141838031ef1a119588286d06aec9e64d9a5979db2a069da6d35504acb677ec70ec60927aca36cd4b712f7febbbf8
def c233_0 : R (vf 233 1721 485 11 [(0,0),(0,0),(0,0),(0,1),(0,0),(0,3),(0,6)] [(29,4,0x79066a6538927b1e8c6358710414a5465a496c5c72ba13ca060b21e7baf2f1338066afea15e089a5645783020f896cffa8252c2adbc8147857394525f4fd6253a3ab5bd505f7b5ac9a2fd501343f2ed4babdb02b58cc6e0911edc84c2e60ff9798b30ec31568710dcb831d215070b68816a40e309c8b5781b09cb5b857a6600218003ceb0f335024584bf8cbee703ad0ac9ccde53cc0421343ff883ace8c0917467d2a2b176557612a5e7026a847757384a7eb0134693c566ca012d2cf70813c9144545f737fb74beb184c7576fb09490dccc9492d91bc9fa747d0eb70ceb270a2ad684a95ce0387e6922baa39787df4bd534e9136eec392584f54a5cac239db4fddc864c196ddcec1b1de79c0375854ac19f3295959215991bf6c45cd83566e59213c79ff9189c61e3fadcf5a5c5b209ad50667b881b1ef1e79038ca7b11b)] [(29,0,k233_29)]) := cp c232_1 (by decide +kernel)
def c233_1 : R (vl 233 1721 485 11 [29] [(29,k233_29)] [(0,0),(0,0),(0,0)] [(2,1,0x47d5df0b8e4bec77dff07aa1f8c2b391b7b0f7a830e563812138cc590b344480cebaea588c2067331f8ae0522e748cf700d10970da55f730a99c662a747846ec14540d24d9aa3496acc98dfcdb75702a260b91fb99d57bea01614e33d11cf79486c30702aff28763c89b14c5e9c70dcc01cbd2667680882be1b90e4c5959d85d52c0d1c473e5900514ab84e5116a50aa0965845f2ac3184426b5a9233d579409fc686f96360bf3f2e951bc509914649e4e4fbd32d658718f0fe6218077f697af0b641beaf987baa23c2bc6b6e88c91f8464f823cb2b8234432f338e95f2b50170f00061da0d29fbc02fc3a29f0132a4aa176bfaddcb1e456a0829dee70d0c415ef30896a2118d40c860550621eeca23026ac9e5275320a5bac13aca87131734630da2afd268bb322ca6528ea4a3fe5a644830b0ec4ebb35ad5d776764b9380)]) := cp c233_0 (by decide +kernel)
def k234_5 := 0x1a05fa3723428b360ab8fe2ba408d020d8a21e8cedad2e11cc1ca3cb8f4f42696029222327d9b31f32427e17b9f77d36dd14a77b65ac3a4040e8bf996a3c0769542c8df2d66fda616a7907291908f4649ec509233c679a462a466cc4d10b2c2e918c5f0523a8d95bfa4465a1a5ec2438b2798e01e697edfc8eb3f4a41b5f7c0d3f23699f4a5872e1cf73b0180ec48a3a02bc81c9806488018e1f42f6846161d8e59a834265c0c6c83b242c8d7f6185e0a6b6252ec0a1745146960dbba84663c5918c5b86eccfaf520310cb886f2dc5d17f09d504631b0ba89347660a8a90a20584aadb3ca4d1790f5449140102057092290c4c81ee69d0ea1b9566dc1039a6bb27224b443dee8e1d45523e5122e00033e265332a89970b0bdb0847229e002980b67a04bbe47fa4f93ab2c8fa4e80905a4c2b1ca380e17e8592436f50e6ed11010
def k234_19 := 0x1845bd1fd56cb07aa43518b952686480aaf022abecf82366d4a1982c503fab3ca2c2c16eac0f321264c7411730d8febda5710325c3097614988669e24af11b6cfdd8427670d853a31f99f20cc9a2c49ab2c9a98f13451c922196d12fd9198016a52a47b875842594b2882ff0003f1454eafe024b768a89f56bb876c05c6469607b903cd1cb16e0a506cb9a3241f4bb3cf020f7d014125cab353abf617052c049822c2e45d08b34549403ac762221595cb180d2480aa1d93b2451fc24771c7b237c5c23e44d123ec83c3066abf88e2b0c303174f81e56a39281044021ab8062b65e60c72d2c65a70dc0a8da0434564329e162c643ca7682f2bc54f1606e3fd9a8d004b3417fb0e0c045438e971818f34263e64aa6d47d2d078bc57b83e44a15830c975178f0430c55e504c91af7057401252c7da8ac0468fba6acbe1ecbb63b3dc
def c234_0 : R (vf 234 1249 1247 11 [(0,0),(0,0),(0,2),(0,1),(0,0),(0,5)] [(233,6,0x37948a76cd5c0557ae81a4aac07d33147ccb52c380244c905443a011aa8327f45203f6cd25c023213428e4de89a06668d8a8486988bc4d93d80a2b134af4230aa1568c7903199a21449a0e24bd9fd71b0ba10c8953e42e2ab555e60223a2080cca08914953b277c1448c4b27b4a346d3fe83d859440769b4a5a9c5f7115c2c2f77ea764b2aa7bef6d182277b88ec7e15422e0e5371846848f582a078201dd9e12c3a31dc42c614daaa5611a05f44906dabf7fb30d97a945686345d1e595111821a1a41af656c97a43aad1ebc71422f75763bb0b722ce79f20a10321391c1f63cd461c926307c6599989ea04bb2c34109cdfabbb6ad3117e8b17b02dcb30ee5f8f890708c8ec0ba2cacc5707093a3fe5229b5f437368d0dce0258120af8313347b81c01499c5510fa581e622925201c716963ca4045a9ae590aecde74695cc3a40)] [(19,0,k234_19),(5,3,k234_5)]) := cp c233_1 (by decide +kernel)
def c234_1 : R (vl 234 1249 1247 11 [233] [(19,k234_19),(5,k234_5)] [(0,0),(1,0),(0,0),(0,0),(0,5)] []) := cp c234_0 (by decide +kernel)
def k235_13 := 0x21f3b93e863a0430e0c745ce78f4144cf63699205406df0c9d45c0d0139d599cfb8dfbbc1a629e76c90328b30323b8460144c32c61f22d2454f9538d61e70f66b0b55b90912d479826c682187a54b86e2f730c8ed163b3466779de32473cb59f083f39cc18cb8248820f0a324131021bbd9b0e5863c957bae74020553cb446488bd1d0db188c577223ae4111f2363555eba45c4955549842e24b1a9aff42ad6557cf77d8d1d768418f218d523492cd20d1329c6933bc174c27ec13882c8500c805fd2c434c1550a3cc66f1cc43b2b560f6417c928192908b00079b39c7024f85524ce100648b3a036cd038e84e7585f8640a94d0dd16e5c5ebac63a08154f8688e6bd845ba19dd3a5f19da6028905732101ac1c7e07d66e9b0d64bb3f93062527f834c349ec29576a893b4d20a82ed46a275fa15c06b47172c3281029430e64cd34d
def c235_0 : R (vf 235 1307 608 11 [(0,0),(1,0),(0,0),(0,0),(0,4),(1,2)] [(13,0,0x1f307e222371df4bc816c563fa8999ec99f19462a80a11bbed119381193cc742e5e4214f7325a98083e1b72d66c38a85c2e1065196ab29da70d26988bc78510964194541cb9168445d97d4ec8505e51646c9086340425c569c12053521f22087c97202c3c31c2c821a7125950e815cab30158f14f59351ecb25b40fb1e530c84b1a026851d4b759d89dd59cae1b8585943710d8da1d4b937e4911cdb6b05c6767b16f8c60ca409c5398b94690eb9c6f59d64533823a9be1445d619e553904ed3b99bac89fd0bd32c0c6e61e2129e37b8ef0ccbd67db4124faaf7582f0d7b1b9f0dd14ab5e2026d62201126e92023988622e5a3d4a372482e5401735d15cc08ed22c5d2729579e6c98378bf2b6d28fe13ea105d051a441ad3ea3e8a03beab217916a1f3f00ca0505a6d82e02f1ae3049125662c682501cc838114488700bb3bdff30c)] [(13,1,k235_13)]) := cp c234_1 (by decide +kernel)
def c235_1 : R (vl 235 1307 608 11 [13] [(13,k235_13)] [(0,0),(1,0),(0,0),(0,1),(0,0)] [(2,1,0x92c6b1ef20969ab22424467112e856a19ed38799879a6131b5949ce5a4a40260a0d3234198e314f21a2d63291d170963349099ef5ca91508cbb794a34353f510e1786bc527e0e95e912e9e6820d347510b1517db4262a77434cc20cd235160996785a4e3c9287e8bdd2192208a8868c987f4bd2834e618c6ac180856661f4afb797ed0865425043ef60c118f7924ddfa8be0a6d3a17ca661f0b94ba22728758f909e12a65cbd2e298815e1d8e9098b7c13a2e56812255506606540160867230a18027d922c096938546a8da4942d71ca7d7a1ec5fe025d742b8d48c1030396db3696685944715500cec4e683e383694cb346268c32502f5c122d69a96cf91558bcb059b1720fc48265b7195c180901ff3aae791f1dc78ace1e347a970c3c039a62a6c4a39b8425a77e1021e7d6170da3a103c0c0804ff40941a3bbe0096d95299a7),(3,2,0x12696122a94538ce1318b089e11904cac67bcd10703c162c625b86110818a464560a6ad566aa80739c194036cfd9d379920ce2c7023302d2d08d86e68417c923085f57624a2a803122b29648398593317dc8f41e48866e0c459c21702bf91f19b685365c11f7199110f4b593504c53800f73a860051804f209e7aa300e73124d06273d2e60718e1c837489cf922423d7d1503512f4b34798c6b094aa2c48ea82411c00441865829c42abacaf99c870e68c23fb3360a68c08f7ed1111d09885ccf0e290b79a1b83c2783207028127207ccfd69bca60aaf04e0046230e09eb90763081ff3378552ba0bab92a4ae5064090ae22a06b9943c5794aa3c13c44039d1155e37803abc0112416d3c135a8e57986f67aa74ed94b7ba6a86b1390ff455630fb846ad23ebe0574a48a609f8761a2859e14b71b8ebcbe486a385b83b71cb9288837)]) := cp c235_0 (by decide +kernel)
def k236_7 := 0x76d2197389f2a5c00670250a5eb9315e89ec0ae3920b42b58364fb65428d6a979b73dc92b4a5838d8b7c55829ac99cae783b44c0d8759383141448d27215c357469b93dbc33fa2bac8d9bc0bd4bd4402cc0b99e01720bf2d05b5b92bc32ec2555d31b07ad387111386b61820acb6b12350433624c58095bb9065ef85369e14a3608a4189a69345abbaa950703516746b1061498349647019df65b2d7853be4bd93179778293491078d3c802ee9812277e37743b107e3282966d18c202d2bdac7b8e2caa023bb9d0042b684e41cb666a1b77e9f763dc8145c9d2868963a554ca2b44cc5283fe50257b2bb0dccae2a2c1623403c4b18f451c68093670b5adc0894d1545cfa9d70c9c27aa788b97a53148c448523b09bd5a0baf56cc5b0641e606e4efc9939bc122cdc4521936f2ce9acb7e7244504de4c97b90be9610522a84d67eec70c045cb7a97807441114be30a18e895a2e79d83518c934a7c929316ca920b
def k236_19 := 0x67c0b61e74d45244c07c8159413128ca17f991957954598b0278bb60e8e932456ec9e9fb25f243b0d3278c346f25eb00bfd74f49c093a070bb5e70a8c665af7798a08bdb561e974cc7fa121506c041fc94836bca5299f330f3de5ae0510afa047ab9626aecaa002afb19a1530321114e874a6e54cb5b372e12a78b5ff6fd8feb1cbdbbe90109b7a37232bab8d62ce1c26857251c29da6a0c664307af94c3e8318be3ca30f85e8ab08c4c6abba84eabf119307351a959522a79be58546f2289694bd8df7afa6f7dca4abb3cb0512380b8ac71c99be57f66f1208aee3be63c76217090d07806831ab1a6757497d604aaf96203650c40ceab000222aa1310487d1876a97a67daa38ca936422fc73273439c119212e0cadb1e0e6a53019075aac48c00776b65a0b5bad4a55e81c26681dea513c6b5fc3ca1c97283516500a1402ae3deadf4e33a52db4d6084b9a76b54178ec9a28b291abd520a811534d374735a877
def c236_0 : R (vf 236 3253 1329 12 [(0,0),(0,0),(0,2),(0,2),(0,1),(1,0)] [(47,3,0x3fb200677655a7b76413b0cf0888ab738b9ec678ca4d285b3b085281ec5cb8ec2eae900954b1dc6ea5e18b02edc1d1e836e088113bfe5df301a3fc843e687152f8cf3736af55895949e98f8cca630275d48a947b72d3369c895298a31578527233eb27aa653481c1699488747d13bd4d7b63ab52f80d39056fe788aa016f80a5d899ba464ed291a17bdb49634d13a83836bb8137a8fb7690908f91e206ab860c6c9b7f575c5417df5370703011c4c2705237aadaa04bbe4d9346402a0a28152346d2a046251ab9747d709c7d5407c7a8038a14165867247693b44b32e9d399a5313c02adb2c8ab04d2a8a0e8c8af1300c83a83534ad4bae386b848274e19294f86a0081b1e33b1f7041c925c6377573148ba56809de5f17852eea916dc7199816ac6eb0b3bdb23e035b441e1a4e83817c9e9716c42b33b83753bce86cc609ad91539d1b04737c65db27ba6d081b0413c86b1d2267c3421a1d9405b66b4900aa5c)] [(19,0,k236_19),(7,2,k236_7)]) := cp c235_1 (by decide +kernel)
def c236_1 : R (vl 236 3253 1329 12 [47] [(19,k236_19),(7,k236_7)] [(1,1),(0,0),(0,2),(0,0),(0,0),(0,2)] [(5,3,0xca044734a77bc7a3bcacb772b684a13c332cc3d0b78312edb820e42e76cd094721a8d21624d56d8084a08b492c8ebb5c7e758172d360530a5b12682f6c606b0ad52b3de86f8af91e6fb069b79a419658c963ab618c04332647a140cc5125339685db3f59045a21489b4bc732154a4019751912f2acc53b6f5790aaa317f233a077ba65933945a274d17c369bcb6355af7b2649a40b8aa82bcf1ed43784033280812bc4e24597a4bcc7233a7af4835723cc00110994c762b2670f2ec41c0796055852298833f94f751ba70c8ca69c46aaa89e1fe7b48ed25f10c3f9438222842c0868840f88cb72ae7648273388bd4ae8bf09714d25fbc8b2c89181a4af9a470257f69bc3d37af61a9bb48575270c09134e0e28ec5413d121a7d123151660c09a9878dd98ba18c995d6bed1481ce87689f6a540bc532cf6e29481943914c551e41c083a361610f085b16eb84a5320b3e9c752485c25328366fb6ab3971388d0a6a)]) := cp c236_0 (by decide +kernel)
def k237_16 := 0xaba9649ff5dfa0d44f4c40302910325619796275b241bb68bc02570ce45234062769a0e749436b8e4c07af8c686245ac983c249560f6b651241302b40a80a978a6950791f1bd1bbe29d6518e93fa8be8830b411897d99f0410bd48609e922964c1d4522b3aef913b4ac2c3e8a55bb0c046182315790333c733e40c7318de2f9ad68dd711ae415c84a29fa0001858496000965131a3c34728716918525f22cfab52e52023cb0a3c189fdb045b57d880e3178ceba3a45155ba57aa7772d39324119a926b3288e17b1a13bea73b1bc7494857340e836975627889a3546057bf8c413728a43257c0df40e1eebdfa69b693ee90846549119600a60e8060f3161ad09989999438bc04518775076b15d7322ce10d76248e11866c5a956a84156ebba2fe2503ad65c2c18db08543e07644b2dc6e25e020419610d474b8b7e813e8747bc7e9b5e9f85df205a93a7402727648c4d62a299db255f029b9dd1ce5558bba6023077c
def k237_22 := 0x77187a121021603100ac28c73e4234923002ae719a40463609cb6a36c4808b007face1248067b971859f1db9e066533bc562224dea809c008989ea817aca3ea7e28d8ac302b289d246803b53c0e79671807e07097375daaaf99391175e3b93dd23d82555b6d141b4a602b62516054352c73da869e44acb389ee15498841c1bc88a9e04526e584869fa7418d6900a999eadfbba2978e9be21259785fd70ca1858b3dc4f174d1c5c69bbfa8e4e3173b1036a0aa28a1da240873170c1024ab111d73df7fc2f53177206ad6598f643d39b1a71ef3b9490a1ac0eb5c67d32d6123725be11f9d97f92da92f4dc9149e31071447d39094ec276b822b7c38a79c545788124de6bc91556d77d187ba714fb95a68314a7e79d9ff1e2bc54a496a24f8d76117420dea72b5e44f6903913a02363824697dbbd52722c832e5b956e61c48eb9274e7d54e34cd7cac61347b01074b3196f7705938242cf04d64a8b30ee33a88c6b21f5
def c237_0 : R (vf 237 3187 430 12 [(0,0),(0,0),(0,0),(0,0),(2,3),(1,0)] [(59,4,0x538bac3d367c4be667713732a83ae77e331c1de58c0a62e78d38afa372788a228a6e65b1718247c664ad18953b842a725146c84d73d35a5030bad7d243772b7a5a6990ba5d32131644c6f3bb28b70478107ff4e12db67068b90c27358204f0699056505346166fb84e1a836a71f35649e8a3be0b1e392208b055fbb5c6a960f3103acc21a8a4728eb9204577f512c19cc62b8f8ed5315d5332b5c8ec6cf2720de9d815b20435a15e8580a615910827e9a0b062d89dc95020f16c055c3162b5916eec1a1da6a633c0741df5652f677e3c03541ff65994aab2b3293e3b2a69655908c23258907ade4a232a2d3b259be34f5555eb000b0e79210eae845265e4f32464671932040271464d93f591d30a91e0fba0059f9325348a824c80c4da3722f66a8268bd130246cbacb98524b2872f88c0a36647cc2c9bb861f7596ea3700a89b790dc1d9984eabd06b0609c413b40ee16e1d722a2cf0a257f6c180a2344bc3082ec)] [(22,0,k237_22),(16,2,k237_16)]) := cp c236_1 (by decide +kernel)
def c237_1 : R (vl 237 3187 430 12 [59] [(22,k237_22),(16,k237_16)] [(1,1),(2,0),(0,0),(0,3),(0,0)] [(2,1,0x2cab39675380b379edb4a66aa4d1f22bfa162649ee1e96a2612550900b0a01607e8a987327805520d0580e2993031043abc3c04881b990b6541c945b26d4253616fa8af11c4bc04f7d8a329ab2f97351e6498b2d9044d7bad06164f5506976da1ba2479374ef1e675f2f4c2dc3333cb6cbe759b2a27790110395952b289d6df9c09de7a69a011f07bbe711b7747ff67031d0067e7c38ba084515dbbb6b29f0563abd438b2ca1b1267612ad0cb2a213016ab7764c65f2c77d1b51080c6866c9bbb3a9c4046323289196bdb5623266d56f18f829e8c481097b7675a2af110577808711948786d3845f37691e4b4592708885883fc5d9ea8863b745a7515f99934bb40f4280be7090f08e76daab16de10ebd48f996473c6090ee3e00e440a54b24019a17f4ef0f96f4c545b74a8bcc90536ec6f5aeae934f6c87de21d630418c722b68712ae8938380f83de1237194f76d48d62e831a48bae6bd84f25e857f3d438d36b)]) := cp c237_0 (by decide +kernel)
def k238_26 := 0xae66d950608f7c0ca155b97f1b743d405f5823089505d711902822c096dd9a51d3639a127211b0b8087d4805157344cb05f8629495e96d2c4151b168500fca5810fd34dd47f862505ff8002d3ac67449ff41a2f3b9f78f9ba560e424656361ff0111f6897c181451a42b7fe7c105d51e4c53c950418028514a8850975512365c3129259ed48241c64511d05926898ac0b524309614b2498367e6d81ca02426a4235c9cd0d51e5bda02fcfb9b87b134278d4e8340794600a62e47271269c1fd47c456c1744a0c186cc36e92d82c347f25a3958f2b0e151c2a6611e4acd928dda921631562a419769722c8a83f168b21a4b12c4637b6377351323a3f361443dd9f7fa6d13a316e84c374c2409cb7608f640ca0f1ae65d76944fc8b67b94c6f930876916112cdb239da
def c238_0 : R (vf 238 643 240 10 [(0,0),(1,0),(0,0),(0,0),(0,0),(0,4)] [(79,4,0xa8516067655e691f1550107b4e1912052f9a5145ae2908659e7b7208b93956819868cd06174224bc369c4869b005240d28e13f470ff6e16f3009267145794c3a05f9954055e8f3352003948588d909bd487e26a7e509039aa3e654334a307945635e6529ce999489c4113da810f180685ef981ff0a11a5dd485aa543897a634d44e23e26c217653f549467adae54dd46b400911841e94a0fc4a18d835ad4869c02045b6708486a5dc5f82e284b67cc7f9c8da10995314fb33dd892d6e7e62254cff3f9af5e674480fe570f885cce08c6289c787acf366cba3c00b68c1854a24790ac21a6610a2e80c7070211011f69063759e352303d8f8a27a9d387d6d53248752262b4d1141653a0ed9fce33a176195a18821a0acf56b0290d4ab7d842768fa034d80c21587e36)] [(26,0,k238_26),(1,0,0)]) := cp c237_1 (by decide +kernel)
def c238_1 : R (vl 238 643 240 10 [79] [(26,k238_26),(1,0)] [(0,0),(1,0),(0,3),(0,0),(1,0)] [(3,2,0x60982633fa423be2b929403fd5b5860f804ba4b88151a5e5c11d9fe82511802296a8add96a0d64396b71551061e61f84727837179ac0f9433b88e7bc5b5164c631512b63e6fa78054a151c365f2075fc6c1dc20264917d57e0e252544b87883996d063e1bd180b8649b8334e5155e60f6698bde654e5f1793c5c4946122380802088b52e06b5b60d8244553e707b8b332221256011d4fc1ac121c548988738a8765b8d078dbe0f80450c57209d65f8f22e04e78c721655662cbe02ca9475667c1b80f88f0bc675ce12755b28bc69619ca8da4b91d3f54c617adf45d4120cd1729c6016dec8c159718bc460cf4199856a1f3acdb6b5c37a631418e03622e028ed30de54a03487a360885f7b9ab286376e46e5723f549d8620e51d4669bde48c8fa76a309326d6f202)]) := cp c238_0 (by decide +kernel)
def k239_17 := 0x7832166589b52e269b03a4fe9c46284d4a615fb43766021b8001e02f01cb1f14914673d31dc3681362bc4f621d2c73f667d04736809a8b24d60e45674833f357081e8c36a80fc92c91746d9967d34f46c22c300c0d719d0db6372c00cd5e22a55629ea4696872c313f92c2571d814097520fa2951630b2811dca432df8080b14f993500b4380a07848971c138609d0f250895419710c39173b6f04b43731c692e3bc53605283194534b9736c88832c141806713a0665752313217454889885233a08db9bb2df0fa890a4526371e3dd93a5c79178249b11d308f38d0af2ab9ff9b537d35a2fe8060526092349009541dc4f969a6d370d2ff4ed2765276158ce9321111b97503028f59e50dc7ec9f797476d70d4661a46ed47e76a5cd27d0cd693a395b813665791976f2617f24164cf71a77302c85901c03142a21788c6c288f62f1d78027cb4f68830ac3884b497729b99e542a5396838900da252c42ea3b8521a075261f4
def c239_0 : R (vf 239 2677 2222 12 [(0,0),(1,0),(0,0),(0,3),(0,0),(0,3)] [(17,1,0x293a514df9d714101d2b250479b6966f692c00d75168f15769979c26c65099b97c9ad94c8b80a16c924058e9ab28674c9e775724103f7bf32a8259233c238a88e9bb2b76564980e12ec0b14ab7326d800c6341796151e268081a040a5e6025f800c1490fa4391db7b20272b72e84bf78d7a5a6c15596a8d06c137878196d0232832c10532bf9182a683a7975174336bd5833dd67a2104ad43ba201dd96e9799e65b18681d70b95f450e49540a0120aa5de897781316a107581798033d120d6fb5355d999f8f56c562ba596974960c722f74773816d64e27937998a7970108f43661761e94ca6c085a47f796a5f3447ec4f122a18360e1f343c56a38b5d831966662043230c6a218425d6ae7ce6fa0c838a78701f97d2aca282121c403b2d38d63333de018a216b12a59d790644a5d07600f69a5a164fe2dd4f146422393c81516a92105d1927e40a55495865d195811441e3ca9f91fe83d8ed0454f567856e8d19492e64bf)] [(17,0,k239_17)]) := cp c238_1 (by decide +kernel)
def c239_1 : R (vl 239 2677 2222 12 [17] [(17,k239_17)] [(0,0),(0,1),(0,0),(0,3),(0,0)] [(2,1,0x727a0c22f09e1b884b843a0f2a82a59560407ca0660ff2e011f83f70e8147597b005642578f7a286b15d9fa41112173a1b72975875e718a1b03c12985791a44b777a6e807f5129581d98336e56fc17565412993104556f7ec0ca98d089a5f56765f8935594ae66c0a840270b06097238f08306e4cb38f40f3dea1a45b297a4f4c95410546429309f39b3a378533e96778099562c354a1523d31b42d535f5ac248a61407a439af55620b6d31bd12376f53d0745b82f01e16266860bd94455c4f56c13627b98350329c42fc13496538a7d75f918319168d605187201a3901a0af0b37126ef61d3e058f4596d67ba94054a4d5a1b970150a1310c5e991e6718673976fa86102d1c668b7a11c72bd88725d47e8a188302c9111b99170c244c52ba5597851c25194ca413823ff42c3fca0772299e5ea3c30c631a8ad5353af00262c7f68fc2f91990be1849272229819125056230da18391f00d6100df84e9ec0ca1be2b761759d),(7,4,0x1b79694340219f76c02be9487f56ea06a88c1940214e77d436a99773b90e8b41339b2944a3072f51c4a04cf1fc60b9334fd85e1e742b52758c7ea06d3d5987a0e90980345585840a83f0e128b4044b38386693835750836bc78b23b29942a4bf6a6a4537427a13f89b7e55fb3d92d707794ea3227f52a36093b4cb4611d602248c86344b3949090519590888080fe99452228e11f93625363a0fa79d5366756fe0300e160647006427736c60e140a632a53346bc68e8f35236732ee1002810a34360b76291463db8d32b791aa6f3943f48522df21e73fa4b98b3446b89025ac8e46f69816f72bd99691c1962ee7e839f0687941759841011b68a10a015b38c1894a9779a6b4f95c44be10b41495b9597de64b3c011d3f778070f4e338b5913e00d835982892e68596a7f893c0ca1cb4e861c6337d049e10e76275042298f50413c32a8f76b97135438006225b6193454378a2e9e387d7b489060a8566347184d31367c69eb)]) := cp c239_0 (by decide +kernel)
def k240_14 := 0x2eeb2281a54d16a958842643a0b56e580b60624364569a0245c331e8f16258aad8e552cc0aa2828265f1895c2e89e8a159279e38b46f396cd284cf9b998aa6544ed8f608998163e3c5a61a90586a8800a3e90dc33d85f7f2ab896c1b2e906a89cb56ae4025965036549d82d66320da0236d1a0dea6bacf18d7702eae19e88700399c1126044698ab03c66c506619ddc3891ce090155d595386ab2357fbba3e4dd26b3a261b28f060848764eb68e0ac63c7e17b6ca7027e2b0886c5896a009c76745868a44b0053376c19c62741c8695c015b66546639536e2048034206a83e436a0523418b85cc0a462396c1771c1c6f1e07d1980928a4d9ea6710a6cd45305734de4e2c46b2ead69403e21e88270355f1a7560390f6502e23da6a8a6d8e479d6c2b5b7202deadad0b36ab
def k240_15 := 0x4e5fe3c0586ca0c600c629199ac0863a5456d41adb17a236f19f92562729f0a0cc779e814c4f942c431e865268c58692d0209fb75990713d87aa44e429446168499d72641abca39083087d7a709f505d7218ce31e9c6ad6396591858e5eaa4ef91c626fa39618dab74127fe8b8f8a29edb04ccb91187067e55710358b58f7f539246289ad4f5315f62d8d4e0696ac6d7bd16349a992ea91aa6e9ed7d1fc882c6b05b5360b0f39e69fa9896556843ec55a758b1b07385c8a35d296f63d501d206c5a0dd7e23a473dcf2222067623814d27b42df1c9f7350d186ae3a757e22c695f87b94abd408fca89572406928aed5c92789221684f31e6bd75d6c1f01355a696298d578d8970385aa06a9e473d5538a1d830e4893280404930682d4aeb1170cb62c8a54c22a91585386f
def c240_0 : R (vf 240 751 537 10 [(0,0),(1,0),(0,0),(0,3),(0,0),(0,5)] [(239,6,0xc45d6b0001916967d45d5d6b8379e10d88cfc91ccd03614b66eb366e444e65498d31d8df8315335170b952495455ad4c72452eb504a058b2341eea89027682910c667cd1f981ea78c3cb21657f2a19dcda8b092718cdb32697d4c85d95c371f6b6290089f92193a180b09e05d346b5608ec0485d86c0ea62053e2ba3b12cb2884a82d6b5c9a395c6730b86141d8d62913de3a81b4b908b5d27b9326606103504824715c7cde6352e690a83780202f963b05e63fd133b5e1650f907dea0f9919520c3c51987e7a0153a64ae330d5c2a8f2600433512e1e8ef5398692495af8d0684833d6b77c5b54ae199c9d3216d23f5256e42b3000ca74642ca38420065da4f4ecbb53d774e4bf43dbe3309779ea6aad9e768d66053ba78402f2744aed949945981f503e7d249343c0ba)] [(15,0,k240_15),(14,1,k240_14)]) := cp c239_1 (by decide +kernel)
def c240_1 : R (vl 240 751 537 10 [239] [(15,k240_15),(14,k240_14)] [(1,1),(0,0),(0,0),(0,0),(0,4)] []) := cp c240_0 (by decide +kernel)
def k241_3 := 0x9307a24f3a07bcdbe13873168eadcd820a19165aba6066318a77b237880e041ad0150860c6a13356d50153aa4c2306474bb38e438259b685a0703dcf19bd4252fb267c73a13147f8b04556512f05200c35a5c33cfba6e11e0eeb69d79ee4b4065850ea40c5b428ab9a22a31f8b6f9aa936193465708981b0673646c9f4a923c08b56e9c95ac509eb4f0302f7d18415448fad7fad62cf1f986a099592f4421117cf26555a638672fd3b4b23c9121cd2f86b236a5c391658396802ad282dd4de8c28f68007dc6c674b04aac0432cc85ef9936363853bb5d9b05e1fb2016f08310895f0502fdf549c97f4506c2c3479355e03fd4eafeccb8155e0a3cedd0a6b08c5d34a49da5382bb4754730a5029a76ac6cfc9c16c8aa1739cb976eae5e4987ef12e2c13467523a89b5499c81a072249f2b7c80c8b1e71545840e4047c67f0659084d5b211d9327ae52013
def c241_0 : R (vf 241 1301 185 11 [(0,0),(1,0),(0,1),(0,0),(0,0),(0,0),(0,0)] [(3,0,0x9092463fb0b1bccd83d1600573da858130f4630129c99f05ee679837f540080b2450a23676a358280d84147c1ba491f195762c95e7a4a56791b552cf89f4f4224abe61c0d048af04e0958553e6172dece60a80872dd8a1319badfa24ace554ff623b392642f08f0581c2951e9acc8e93b6520598ca555633ff7429b8c401351332120af31e10bcc09644601006631590b23a760fc51c18df23652db3ce8499c8c8ba66b91f5a4f72333e638ad8c5d9991fcf0878329418c3485b0d2286fc3085207a06681bf39c05a5a7b706d0c9e763bb138e5d4e20a796208d2b754552ccad2d55d4469332963b1235a2a4009c3e9b21f48e328cf1482544fb17f18368ab2c3ba372daabd20a869dc920723f0990595ee17836d06ca50761fb2c807ca633662cafc740f697ddebd092cbf67d9de1fb414c6b664ced513b1b56108485dbe07f2961c7499a2684d60b78)] [(3,5,k241_3)]) := cp c240_1 (by decide +kernel)
def c241_1 : R (vl 241 1301 185 11 [3] [(3,k241_3)] [(0,0),(0,0),(0,0),(0,0),(0,2),(0,0),(0,0)] [(2,1,0xd51b057cdd694371f8b3123738d0e8c714129d5b85206e1dce21f16cd09c5633e6272e0438652e4319758f3052ebcaa8cb48c7718c4cd4c8e3e79aff018d3c2f39e6809124e1ec7e49a905a0e5569945186c300355302192c6974921a2864b653a2e42145b254c430c674209a14976f4a619613b29c46c3cd3945e94d8a25a6524ec8864f2114caa0e6ee65856425644e28e087930612e130060fcf851a8c0276598b49333f7229e931947682a5c0c571b3b4658a2730a5c94253154b400db0c78c741471cf998de58d06e205008923c7398a7d758655a912ddc46fa22bbd3c1e5518b04a013839c36da9b6f1450ac8aa8a6ece6211a2b3944515eb243c603d789cb3e21f1ccce33dcb7c47a0d19e3814fd116ae725332d38672c68123454cbe03cc907791185105d5af284808864b449541c0fa2943400beb49a8b10e21c24426d8c0e3588525b428f),(5,3,0x1b2adc751787e64c587a9811a6e5f8c2205e73df4068582acc49c69828f60e61221b0d449d0b297ecf522c9328c9f8c7ac9628bf56a9ba2eebadf691f6a27b8d080e27af159f41716c7580491b26016c150786069121505c0e4db9c129f9783c42035d6226ea1543d83b42d0410684b1d01c3c413c265ce1489503310514245b1e46b9eb0f00781f27e1185b98a053354cd9784880947b469c931ce63d65a5492e7720b00356cc4861a639226048316122717c479bd994766564484f04387e15fa0d040d58c249239d3d9423c86de5f0b632e07e4d3979c8cd5b84ee3b25a579bc98c90ad4f8cd0e881835199942d61c344733f3b005ae46f23cd080880f8b4009ca809f34da841b3e2e7985bbf0c8e70c3b1270a8720faa7042df8bf2b617ec583643919aca83d85c4571e5e149f0e417de7cdf65721419362698f445202b3a056d27a1a6bc40229338)]) := cp c241_0 (by decide +kernel)
def k242_24 := 0x18d0d1190bc420274094d41570c72e4ea0538c0059ddc1068a4684431a27833cc232c9ba7128d3094701b9cc2290b73f9682f61dacc41196b90ee1de1d5e3444f851cb635965dda068182aae5cac1842acc880a56c0615f3c708faa8621b4d9de1fa0e3ed2b2be5cf2da8503e5cb8bd91c9296fb7b7cd6d8c8c52b622816593b8780b93586b8f52688c37b96a0b5af1a48c8de89bd0f10e3f9b64df48d505a302624202929849314572a55427985354d28e7eb1e98bc039d9059448413146b49fbc93b2c8e8320a4b303a589b54f64e0d29b2a6541aca188a2affcb39fc2f08a624c672788084a2053ce7eda437cabc97c934f345a982baa9d44137d10149a6e859351016432189acab2212360e04c17483658bca5a526e52aff9f4e093f1499e55ad335a882cedccc9aaa94f9d1d94a98961cd31b190f215b0c640f40ecac93e73d41c4bd4575c77298098
def c242_0 : R (vf 242 1471 421 11 [(0,0),(1,0),(0,0),(0,0),(0,0)] [(241,5,0x2e77356806c2430ed4de1998e2f03512bd825eccb1569d55a55314a23e31293cd93888eb20a81d808e6cc25e1e81fe1767fcf17a6c0ec6232b1accc470c127316033d132b42e9ce24836743472351092191010b91e6e617206230151dea3aca4c4262d923664702362cd26c578a08717de2dea886d230e95678163a3669600e65e697d5d93c7846d2b78c337500c8f962a52aa52d284224300ead6ca1a97d5f4e75287ace89b44f2d8ad0a63072a34bc3e56aac8ac6b8a16a7a1e9a5852ec95251833194b60630c48d4de9722e4562999f1844182d1dc323386f85a482c30a5c97f9746d4e9c0d1e62ac604c821763e1c030da2352810f8db5848e16b087ba70d6e27bb552e858a71042810b62590b9bc338979eb3c2bf45c3397435d8cd5516af361b025896c5b50d9e4930fced9da4796b14ca82188c776b2bb2a07278929663a2d4050a895904e4ef4b1)] [(24,0,k242_24),(1,0,0)]) := cp c241_1 (by decide +kernel)
def c242_1 : R (vl 242 1471 421 11 [241] [(24,k242_24),(1,0)] [(0,0),(0,0),(0,2),(0,0),(0,5)] []) := cp c242_0 (by decide +kernel)
def k243_11 := 0x8c268068533ac872d8d29113d46b0249151a7f42366130328f919a4ad07c0222dbfef36503154ce0c5245adbb0ca846a30fc02402f093712230adb783306e183b089462c3e492f45f852b312a2d5d289763f638ddf8464724892c9ed29b62d33a0d13ac960a81dd18deb950b53024f24ddd2f7bc050ded4334b9a713c829e586a6b0ac8dfa81198484ecdbf2f50040272b4e45daa4c4386227b30101296ec220504311a074e5c63cc496660f193ad14a66e696a238219447a126b22798a6a7d6e30ac101a0864b22c60b384d47ad1b7198ce256d1807c28271772fae2c0b89f87bca580b2485f3080338f443c07b8b979592f8154d31d04b650a53d15e06a85d577b11c938a21c76c951110014608b223593699e2731438d2a7dd17c9f682b6b454721d5d1b89e75cb803d5081d30b5accdfbad83226a4b9f7417b5d9b4802bc1e97d6009cdb80f320781dc02ece217396b8ad0dee147a35582a7cb6fb321096482005da5c851658d04c2ee1c76ac30ce1aa1cd43cc42213817ba00f7acb544514b4b0d133b8b3ea1c
def c243_0 : R (vf 243 4177 232 13 [(0,0),(0,0),(0,2),(0,0),(0,4)] [] [(11,0,k243_11)]) := cp c242_1 (by decide +kernel)
def c243_1 : R (vl 243 4177 232 13 [] [(11,k243_11)] [(0,0),(0,0),(0,0),(0,2),(0,4),(0,0)] [(2,1,0x15cc3fe73082ec2b6ad91a72ae5f7cac27d685ada8edda4d59c10de2e9b8203c70c084310202234350a656fc9ab4e8c7946f30c2c5e85be13e2f788267cb704b3e17983aa6b49618d86de57502a6c2367952d613e5f0e1ed70727546646055a2064c2fe29e3152b7d5c83654db1034e547a02d59f2c5fcac0453a7297047ab71497d85ecb4a3d1abc423205f7929fbcd64f3527c1b8db92c073aa22e97f05f859cacc85ba8a225f04f5af0e1c2f01ad4320dd5080b731d6064926fbca17c61cb17308c82585556b69601c90d512b127697664e809da0b5ceab667cf351de183494931ea995a96a214314001e6fe118106d534a493541a3d8a0dbd2ee99a56786571ca3359dfc1130f92601e36d2c5308f540e48442a6974d8bacd25ebbf4cc263283418225fe60711648c29a3accb7fa3a7d4e6450444033cea83887d40e4165a7b9212990092cd1453037502b27c94ad0f2cbe824323aad945d4d4962c8648f9430c5a903ec12ee786fbb77cf6406f6d29c0983c9c87bba3f025a4fa1189f8ded4fca0dc2c95d6c40e),(11,5,0xe2945548937494a0a76190aad2600240feb1fdb6e53f18eb98d4d8d9749e0674ee4fc85dbb37905250e7bb87ac3429a01e4aa1c0fc6363d4111c0fa43f1803df48de61e8212de411aa554a5a5b5840a4529fc050c085160fd22b97da6a0504382558048d2da2b002f2e8c1ef845518d01a45c810130434a2a193105129b17b718e5708b8c2f609248f63c83941540892b580ff07c5eb41bb3dc3cd831c33e250aa5040c89205b24ad5bc7be3ba374117e39d43fa2683ae33a3768ed1480d7a0452e489cc97436f8649a9eeb451e811c1f29427978a39b7e0d556c0a5cf7c9b45bf1c50ca4efb18298fe014e254939c203eeb676a912d07bcaaa1750e85b8233a1a68460006d65792142454ca0c40baa65b1e5952bbb2ec4b0ada75914046b8e5404ebe8882833c3bea0281941991a7a60dcee88b3da380439a2b23bc2f80ce20ed5baaa2495ed4917823a0c00cd1110b44905ed6d1d71415d182a97408f3975e8f204b110c5e8bd76e092e98ec6e176f236429ecfa3a02b7dc9e2507ec18398ce69b4e302a9c84e84)]) := cp c243_0 (by decide +kernel)
def k244_9 := 0x2173f04574c921107a39d85714e4a1d849cdd8018058b58423c3e9e9e22ca5c5d05e9b5ff1e621480e13ec209d26f4fc705c44a0edcf905628453d60c985587f56dd9489ff12408022709ac509e889251d9120f92c22039d037bdde8b10335103589769aa670b9cd2d9ad2149670a582494e53cb25e4d253272a24780ca5a96942008b824937671e90a83c6eded599aa118d13d62e5e064a19318956031cc6009fb93cd98f5fc64244481ac2e0fb9ddbb9a5b58fa4675cf9359a0659031d13489df133d6e6ec864143c3621630059a3a737c9b23a6200046f7fa76321e8708e0865e81e6814080e96cc58c1001790c400b60327e05e33646227c62385d0b00cf58e9cb1d83461a3b1021c9d13a868bf6ec9f46c17616084f9286a84817c072218e20cbd0d8a3759515585ca104297a7d
def c244_0 : R (vf 244 659 323 10 [(0,0),(0,0),(0,0),(0,3)] [] [(9,0,k244_9)]) := cp c243_1 (by decide +kernel)
def c244_1 : R (vl 244 659 323 10 [] [(9,k244_9)] [(0,0),(0,0),(0,0),(0,3),(0,0),(1,0)] [(3,2,0x1dd0257017117581331dca9974347209572c7e77de6115db726507aa3c7290a5f6144f4c39921e918710b9b570094338107fe64794071d52ba0622578112da4d6a8b03e6490d4261a4b08c53946e133917e2865da38068c4e73847f0ba5d86dcc9567d949a7504d74ba278a66556a4075155270dc380c34d8896d4f70ae1c06286271b7120f61c6683b878371809c8cb9ca09075f519a6027e485de84870fb1626453d7ca396d2dcbc515857e0d769964451b66cd7c6c9bb660cb2f02b7a9295c47f6d0b1821a19a8c0572645b681265912645748e7a8396a049c99f04804d939ce4705e416228f2ae490f4197d1aa362923b1c7350979e27392883535a61a5054f07c490e182673371bc435f08d25a1684a5f1a132ca858dea59a48041093d8485762a8898d3002d0447c3ac051da1a)]) := cp c244_0 (by decide +kernel)
def k245_20 := 0x92b4a9b0fa834158f6fed4501e52dbc0caa23b6f44a64adc5ee824e94f0d622fca96e9e113748c37c2f1520249c65f5e60c684d6d4dac08e39f28f34a8a07dde928434bb517c33dc0dfd1974a88e12072f632b44d5471661c469e2455b1e059c44100de389df17dd3b776879e6f4a039cb36dd432b71498be4e27c7217324b77624fc6e5c236a814c631504847ef0d2ba2a40273179e73cafd063260221219bc38252d221459786b651a3bf962e04544976a02918b9dfba0649357416a4938240065416fd2fcd3062ef305b9649d62d7a2885dd98c738cc52a5a3f9fe7d93a311273a06ab4a26596ebb55b7021bacb02c4ed84b76acd0a69d8d5425ded08c89bf9e078ab6c0ab3e0401e8eee1e5278d23892eb3266eb36fa5334b5cacb3433d6d504697a3040e8995549205509eceb85ca
def c245_0 : R (vf 245 937 688 10 [(0,0),(0,0),(0,0),(0,0),(0,2)] [(61,3,0x2cb07695f58804b3fd6d490674416f3e8d4d167fe849382ca99eca1e9a543f79825ce8a428b4ad185767cb1cb647dab0acc9d54f70dfa37badbad945e427a3a8e84a110a3310011a573ec2a16f987ab9961ac7102fc62ba83990c52d780b850345434a12b321aba64d209e0c78d4df423a0d79cef3ad667d7b81b8cfa7a658309f409163bd0198de0e541589591e78d2972c78fd4b867f2724c91056386aac335e327e1760934b3e4650369090964c09e062ea157b499679952012d5734d0802d0faa7645df17eeb9ac9fa95cf7ff4a4fa6586900091480db6b1970483288bba0c48a5a969f57095a68a7e222aa0c590bd95667b15922366fec75621411daa406a416e588f73b9cea01219919f40565551f152cb82b68c850d791dd91674b7393589c5c66d1a206298c29d568d898e2375)] [(20,0,k245_20),(1,0,0)]) := cp c244_1 (by decide +kernel)
def c245_1 : R (vl 245 937 688 10 [61] [(20,k245_20),(1,0)] [(0,0),(1,0),(0,3),(0,0),(0,0)] [(2,1,0xf022b94e7e492f7d5e9d14bda3a8340f1c28b07ce0d7034d1e1aba69990720e7b9ddb83b50b536ae313ec3e8046ee6a09ccb4e7aad86f21ae7a9e8181f6390f710f0a76b085b2ad3a933d1e2f34debf3d06be13a2becadcd077ac521e851c8448465eedb9aa2173216447bab1911f298e65ffc5b4194126c61ecb0e62190ae458c85f5f40415586c0a8d784d240d3b12b8aeb927d446dec6af6dda94d1d7f4be99901eecc2faa97e0ffe6b46cb1d35c9fa951accab9b0bb2ee7105c190c7f1eca7412c9c552b0b262529614465536164322779cacd765140ccb5105e6084a31a3c7c3f74d92a8881d3cbf6dd57e0a201cf268408628c711745108e40d507d7f66ed2244316b024c231db407d930291d91fc50e7b16e89593e729716185d0d99322ce2d2ca61426c9282d756db085d18a3)]) := cp c245_0 (by decide +kernel)
def k246_7 := 0x736a4fcdc02932f7888b9153530cf02528396851718b950600140bb4bda1b5a060ec22147916e43de9a41d240f03b0935314a015517790388251c4ff4bfd22047688637611510b20b1113519191652042116104620658372af4d771174f23409be8403189d39d74c5ca158a7d8d964a269b8f925030a83589371e526ee88db628248337069d28979f1a982316185ed2d5076976619d1b71d015a83ca8ad0d93f302704f515b4f252073c317d952ce3af9910421252123eb8ad93f19a333c4001cc5ac8ad63630ac27d2a047f495d907c3b76e64ee688d2210d3111d4f0ccd29fae89cd89aa6918cd98b51058cdcc2183024f64850f8cec88343c0364f709734ef374db8ce170511298ea5474486afd086099b480bc600869897d511fa32e90a9409910682e1e59ac3523e066f4ef91a42b65e827f90b461cd12a3d2a142f64681538ea29ac5c834638f6224f4a8ef45e4b2e40f8bfbea141ca489af071e95f1b638629c09d71003a9991c8f0f8f81c98f515b45b213375288103a07fcb6a75eafc3d91c5633617d8818dea63945a
def c246_0 : R (vf 246 5407 2775 13 [(0,0),(1,0),(0,0),(0,3)] [] [(7,0,k246_7)]) := cp c245_1 (by decide +kernel)
def c246_1 : R (vl 246 5407 2775 13 [] [(7,k246_7)] [(0,0),(0,0),(0,2),(0,2),(0,0),(0,0),(0,2)] [(5,3,0x25209eaf1d0ec9897c7295c516fe70331aaa5da9a13cb0a4468b22712d9759b1248c2a10c2129a043a06b7e051c0685d7bc0293655e9109205faa37d7950559de25ce3ed10ac0de6ff4fbb77504637531623cdbe2f2741f92dcdd4d866fbba1470c7fe5dbb598150a0338ab0b822831c53636e50c08cd086c1801decd27ecd1ece32bf057bb3193331372c919762506df499be2d61087f70cc7a51ace2275c4fa0ce800e421b7e54989335bb0f9a30e94504107e83b91d221f2c56400e2b65aaac26ec5201302eb41c54e20bd12e4528b5f39fbd5a3d29b98afc44a95b16f0f08bd9a924d8480d24e8e54c8569294623266d199950c4dc19d10a44c9eea9bea5a811946e2a04aa86a5c02bdf788ada0f90c3839e4bc999688244f04cc752dea703001c9c2442277150420d2104b0d0ac028bd661fcf15eb488e7ea47f59220060d551f8f461ca4652678f4826a2d714a90bc01841daf39abec636c3cdf8db82e04aa308915d5055e82ab067d1eb47da601f4d2383592ca5f48a842ad358c38838d5bd02428e88903340e6591429e),(7,4,0xb93191cbccffc0a913b46819dc73e67948e8024dcd6504fe4f18ea4107c9e1a850d81b5bedcff4cc71883acc3383173e1ad5d2c66be83d8f5641e6473c6500e71ae21807482d320f1960327016c949a5a74864ef28b6327b880b6a21135f93f1d36cc658d8ebd4d728e0b3b3fc39d1fa735b83d3114918189908b9ecf445309a22d7037192199404698d1d381e187e4041763e68c84e1017e3ad04cc260718b538c4433f7e6a6cd784710553c2011a2c24694838c6222346b5ae21bd6b5d2c2cd828a0e8f113a78cf213b9a2d2b8e58743a1eace229241e4a6ec261e5c09929b337cbaa09b22ed110848fda33645ac4161c883dc605ba6cd95e19cbd59039151d0856810d2563287091a69ff94aa944b7c11252ccf097a11e031d35021492338e2cc259054c367a8d45b22b7a17ab6594dea10515c1b97ee1531e852e2a2f08080653ca6baa0b5ab15305560a4a1cc3b00ee33d3028c0c12721a9d50ec63a82397d43edc0a03992c3a3d84ca24c12fc9881ee1a989f3c407f6cd323e9a011513088182a0a9ca71d3dfa5e83da994)]) := cp c246_0 (by decide +kernel)
def k247_10 := 0xae2f5885d9c410fa84c0674eb29960b418c4168327359c65e0da645055201f070404d3f81e4f10b1d84c36b03978c440bedda3678a5140573a1c09e0f5c82162a950088ca4061c0cbaf56a0e406f2192305a5031b4508ec40b54601a6ca8882c74c0189f0457ad45c22832ea0a6a5a864c4a8312d8205637aa526fe3a192009d18214c45e6e0cc7c3720829da5d0d9315e0819a8d989e1e885021164b80fc8962201d6a401aa8a22f7eaa98d005602870fd3793d40a8219cdbca9698d0a0701bafca20f351649e997e200f468688b938b1363f9ce4f08af9489250112080e633cc52e23e299c04d1d900c0880ab160c1a1fab4eef5612dc8a52020c1cc54423e83ab8761541c340c221c04936298389f039511a46
def c247_0 : R (vf 247 263 245 9 [(0,0),(1,0),(0,0),(1,2),(0,0)] [(41,2,0x1601d15bcc4e0e570e0ce9010304d08a3d21004030a2d038e776158ba8923871aa221d3c558681e21552fb21954d2b83013cb67f48171a652624191616192803c25483f0fc9443ab45882232459acf0d229ae174f0cdf80b5b22d426b66bd0b816750f828c90a08dea876c8edb4b631069cc1b10af828e302a402806288e42cc7748195442350a14eb800135228808adc723d10306083728abdfe8d20254467e369209e9681a904ab64b0c1947c043dceea3210f89a4c20831aa32101044230209c8b2b11d91202967b894f46c05049e2ef3f9c83a950e10594cb24b45f8c2071e5de256110c24736ea98aa855aae996af041e51e2e43a99009f219d0e44e8009990a8728011c2d77bf8e65a27bb994ab0f079920f)] [(10,0,k247_10),(1,0,0)]) := cp c246_1 (by decide +kernel)
def c247_1 : R (vl 247 263 245 9 [41] [(10,k247_10),(1,0)] [(0,0),(0,0),(0,3),(0,0),(0,1),(0,0)] [(2,1,0x17eb45ebbd002b07ab97a365ac09762b34c0082b27e3797e620fbb4e6ec4822c2a5525b1d288e0e1c9546f801001b032c94c0efb5a02950840aad97ef06e04872845a935f67b012e0ae5c2139cd2860c930d8cd693fc7859189993aee29a60a67417349c702469a92e8d690dc34e343130dc4b7b2a04efe0f2cc28da76adc5456572f50cd22095006f4553e08705301058c026ba7cea3a2012102ba19b8122bd091a01d051c8ec10fe360edba2118200e8421f25d2276220ac12307c3949256269719e496e2a4bacd3b2ccba3624c0d4e63691a93829182f06e127fad9ce0364194065d1310d70356d0bca0c24392472a37333c04545309cf62222219a23100ae0ca37193e82489369fcbe3c00b10e40e3f18c98a6),(3,2,0x407f4c9b0bea71f2f8a80634200900b04a95aa5c7d184f89f2836dc8be1c1b8d6634ba1d2a112fc19806f6d3b950a16e0884a977702cb49f6d3905ada2a15c720b258c4647929aa938e1043a8c8a93c01890757935cbcea062ccbc91304091a972833c2280263b58c2c19ab471067490c04411726c7af240b54a4633492d3c48354188e554a8f8306081100f4110f0fcded546b34687f70aa47ce5463e882f91d275aec977934928061a01fcf14180c08fe2929cb24d7a94834bf7f8bd3a4b0b2dd78ee2a2e0d04049164aa7d26279c039183e87ee28183c34a076c19cc8779ac5c2223e2a5983b41af8de000d3ac36ae51ba5b2445cbe4be9d518d89882378a5e07e1627572a47ea4ce0ce000312a873bae1e2fb)]) := cp c247_0 (by decide +kernel)
def k248_13 := 0x3ed75f5d86b00da16bc66033dd473c672f375e44bcc6c319a6eef064096a2a123cbacd8102702ea026b60ad23e350e6fab59622e476dadecafc8bc8aaeb688fa4fbb7d637790ea4f6eb704cebe012a99db000a9938bd01fa3c01c153df9951f1bd514858246f1b4c4cd130c31ff1b926a37337d10abfbbd95610233f3e9e0bd9365eaacb29bcb6b61ac96c6d457d590a4cc1f2746b2a5cea684c6391c15ccde35cdeab901b60debf70e204a9cf935e110f50c5ee18d9ca1914b2c21c7bc0183074ed83211665cb15f82d42de6a9385ab69265e0cd57d2c21f13488a4c75ae46c009cc587ca56290e937c34b6f2fa3a3459c42d0124cf1a
def c248_0 : R (vf 248 251 249 8 [(0,0),(1,0),(0,0),(0,0),(0,4),(0,2)] [(13,0,0x78ccc218d152448558be96730bb3b5c5545d89b22bcf0301d5a05543245d3476c673b6369e81b232093fb03973e5c5a293f63ce80257b9484f7df3367426332c09956b6a49ceb12e69f097104f3ff9372ebf238d5f72458d0c5e1c68c1c29707a4b581d4469e155d17e368f8fa84948e6c02554150ab2987ab5ed433bff6f0a402e67df773d810720917c6e30318d56c55f227bd7cc38b69c1f2b1e69bd47e88beb0719b738b2915cf884e19f0b1e7f6ba23426f719194668fb3e1258ab75e2e2137dc5dd18ddbe7c2499bb5c64604018e891ff5df36638854182dd9cba6dabc5f08b29f9edb290a00bce63fb2daadaba63400ac55ca40),(19,1,0x42bb30f268cd45400050de3ef436aaa828b696624f53e059315221902ff5a056dc5e739edf923c294fea727fbc6e9b0450d5afba1beecd176734c6b501ba193ce0d235576f5c9a4bca3144ebae62618131ca7c441f7268010e7532e684e727cecb06f7c7a1f9f684619992f6ca05cd4d0240398bec681dd9753cd41d9605bdb3284ee05af5b58e95b144ea7b9a1751e70e70d358575cd384e3f2717b014ea73104d0c47dc1f4227ddf1f75909f277313d159e6f0babc5d1df42059430568277a65bab14ad184d595f94e703af1b0e56e8d636747d82f43f4f7d259dc434622b8c803496dca13bd18b74064bd82543aa5bd0ee2be027247)] [(13,1,k248_13)]) := cp c247_1 (by decide +kernel)
def c248_1 : R (vl 248 251 249 8 [13,19] [(13,k248_13)] [(0,0),(0,0),(0,0),(0,3),(0,0),(0,5)] []) := cp c248_0 (by decide +kernel)
def k249_15 := 0x1239cf01fcd6d97f8e9d1788fe12851e723635366721a90abd489a122ec8f7abee523f3eb0ec6696070523d3db35adf76bd39b3e76c5dc2fc5c9e8e27fcd60a5db55a23605f3acd143f9501b95ed383ce2aa728b2846f06b764fe9460d87bf6a607952e87c2684d6fd4587f59fdd4e11e6036b97fe73ba5517b41318ada36e4848bcc952a18fc914ab902fb64e3797a476a86d0da369e5955ec7c7dc25962dde613f13d7b5f1d70493689ab37a4f0356ce25149c7a18c238b94316d942ac70113e7bb25788f8653bbf827808949940786c9525955be18b03142dbab90ceb5a9068785886b3eca0f8a2250d05afcd2721aeb68b4064acb17675eb95fcc691bee8a2dfce8a30bace548619c59ffec6ed6f825e190d37866517d9b922c235c74cf79212ae900af7e40290410281c7be05f9e7b3f9d41d7f769f694ef8cd2e7324dfa3718264b2c36635f209c3383adac83c3d9811d61137e96ecae2c46cb2930f854fe40afef86d2690d26300cef3f620f2715c1e23
def c249_0 : R (vf 249 4073 2383 12 [(0,0),(0,0),(0,0),(1,2),(1,0),(0,5)] [(31,3,0xcd495b97b7090477c2ddda3d486e442a070ab8ca993209258d29785eb8a305b9f4a2f8bf6edee63eaab27246cfd2569dec8bd0d6161883b8951d35a6591419d14d5d58cee0515eabe1fbf7b0fbdee51cf0e128ccf364cd314c8d54a139244363c880318db5a5493382a195e1832b88406276b75fd66a435ebaf8808201c745151acc954aadc312fc202fc7f53251d3ea82b3e92de525fd794d74c810758c7aed7a5fb0502cc31727a2defcb58af201e0e67740bc9942e87cf165478bfa84453ac296c86c90e8a40f0f30325a9363d3a611329b72eb35e22ef322aaae4a4726d9bf2d87e521bdb177b5b5d34b0df71040e27e227000eafa3588a09e8373d39a56b2729fc65f4f6d516921980849de496f3cae9dcee1ab7f6b154ddd8085cfc94acd25aa3ab538aa194f86e3fe15a44f16a42b9c89b8cf85620c60ecca2a537482e61267490bb84ed888ba835c8e7421692d524040199263bef58407a991b7339d7bc0eaff80ed92bae14bbf5648358bb7bd49582c)] [(15,0,k249_15),(1,0,0)]) := cp c248_1 (by decide +kernel)
def c249_1 : R (vl 249 4073 2383 12 [31] [(15,k249_15),(1,0)] [(0,1),(1,0),(0,0),(0,0),(0,0)] [(2,1,0x4e844e25b379f88f537e8334d4556d40063c449240984ad0ce3f13d0ae4719e4ea2d72aa89e09b39398fdda1407bd3b4f7709c3dba9a33f8d2d6c6c33a6c2e1c9f40be66a410a928b26c0a0d097aa1d52c14e795c60ca98645a36fd0cd35383ce69944ca6c13b3bc6737304369186144c3a1aeee9c0fc2ec811a25fef861b4e280da89bf4efb0ab5b4c2d7c51d40e804616068649cb178c2ab1bca6ba105a53c8f7c79a908ecdcbe15d6316f75ba1a2a8a3c0df2d0f856870a93b62aaac46c74536a2bd5ad35db7c09fb706440d3ed69fba7501c2669df90c2fc7fcfba68c6e9cf2fef94e614b61d05912db444e9afcedb47667ddba1b15c1c008a0d9702b7be46612f020c2d5ed45b1b97a2cfea7f7c70c68af9e9af44e5b9eba74eb0a209bee038f37c780a59067f4ccdd06b5fa2b3c1486cb451b3012173a0adc8c2fd6a72f379ef4b8ce8e0d2df19679df2da04be72985a8d3bbcbf5821b4965d6333b218afb4304d3c13db26e4d64f7596a8503791d431b)]) := cp c249_0 (by decide +kernel)
def k250_40 := 0x62b8ba45825a1ce2424da36c33600e8c074c87f5b31867a71e581028528a23f07b5c02967493276562b67e55c17850cc6c751d6d42ef8519124ec1688145714ce60e55d7df72624c6c870017855f7ac4b65625bf12890210f5a019040b43a6b01c26cb4d71da19213e2b11c693546a2f018c7c049b03063509f2eb85f0a32ed34d31b57b1cb16a59439a1964f85ab78b25b04142e7920d151e0f70cf6742e507e72310210448f3c63e98d805980252216016e91f36906636572565a1ee06237f0ba0ca5be31035661f3de8a959c8fb6e24761ee3802f234f83049023205a66e62221632a2fa39f0c10ed77633e60f1c56b73366700888495c626637d1e66743fc87406f31b16c30d78d1834855da48a51c80d53e45f43d2293bb6e039d6ec8364216dc0d76ee0307294973fd7cb28f94a3327ac4cd21a22b3422a650017f10c16c11c8092302533214440c171a0f864f07d13070c7271a84e681560f8003981cd1714215d239a3ca2b14190731506073245c83b3501
def c250_0 : R (vf 250 2381 203 12 [(0,0),(1,0),(0,1),(0,0),(0,0),(0,0)] [(83,4,0x8b512443d30b1e271d3a53b72646fb8561571c475773952d7dd73b8f87cb10c3eb54f7592327b35955c02607f57f77150c323a4453100643580798b649003b59326333774a7386b53d80f87cc0925be01e49f8a971f7de3eb1057957f31cd8996da42238c53f31c67c8999083181ee4924227544125cd0044b32f24792851f223f3084832016d26eb81d7d66524701936b32254da5262e23d65992843eb5ba55694691708f7a04f823f8813f420a3e612b6528bf3df6d655e4f140945b7451987560094c07863612bb8ab0215e30e403d2f78dd3815ee03c1f425183014783111c04f25053d72f8cf67b8653c58672ee30754a32044771d6172f80748e56dc38a8b15cc3c453417171391c6191727950c213a6303f554828f7da7de3eb8550e721b1a79148a24834297b260471577410033b1de7d941752c2b74862670b66e943e25690152479051c6d74636ad1bd62318e59613138328c59080d4fc6ec3822572087f047718c0899305b049f89b31f4354f527c192)] [(40,0,k250_40),(1,0,0)]) := cp c249_1 (by decide +kernel)
def c250_1 : R (vl 250 2381 203 12 [83] [(40,k250_40),(1,0)] [(0,1),(0,0),(0,3),(0,0),(1,0)] [(3,2,0x5e80251a43a36c927e7d236c4d52332bd57218908378b5dc44421050459153e73b00c7f762264424a1087dd2548450c827e6400d084490e10150d39a6cb8c44541026a441e46228e7e256675629220d69f7ab71078a2d48f10f090374937c8c184c8b58b03ca10b8f98137143260cb5645697794651d174604a2ae34d1d67116b552311e00054962b60166779f76e50835a7490fa7c78817ea55a0e376826542280c4ea6fb25868f3ab90b0b77023986d002909634576873191a1a503026707280586119257b3e520e1ef5c704b3d36021855a17cd46d2ac5a69109021433921d023068057115e6fd79d1916f01af7697985b55d18291c843e2bd5dd18a4cb32d88d91378447c6d00ca25940886321174f9286218037ef0c176e6663658284321343034312980f725334388188a16d2de49f7c75f314e7466f35cb0fb0608650992f312386e6dc70483413c67c4000e71f83a86f18a940f0433253521c49156bd31388634f1ff0ce10823416915b42d0e854503a69c)]) := cp c250_0 (by decide +kernel)
def k251_25 := 0x2ba1809182c4a84be301525a9df53017ed8c174bc8fe711033b26741f738b77e96a8625784667d61d86bb6c1c87d1e03b822bf15f9c705840a05ba86cb2c97b2ae112acc8e24a24ef385aaf1940ee44a964eeef7c997c85591e30f77011898bb8abe399ebbc116785eaa999930e7ea1a99285625b5256c5233f192c496196a2ea89af42b9f2d5137b2161d836ca29f2a84124f1595f4e0e580b14b1394abab65a0280c381becf44f52ae59fd972ba6024b805370e969c8c7c5e948ef9db644b7d2c14f475af42911e3c2c8155dc86b9404ea28aa9145ed0a0e480ad3c22c8104774901a7b754ef158293ae487c832b636efd81ca5918ceeed6aa52d371127413c581d24034b2de82145b5e6835b9e02816895f69a16e9cd9116ab762b82a661db95a389257588b36170118394f73ce384de392a0678a7906e45c0fa811212a14982e8fc466c012a65360692bbe6ae94a04b3b7ea617004e9
def c251_0 : R (vf 251 1627 478 11 [(0,0),(1,0),(0,0),(0,0),(0,0),(0,5)] [] [(25,0,k251_25)]) := cp c250_1 (by decide +kernel)
def c251_1 : R (vl 251 1627 478 11 [] [(25,k251_25)] [(0,0),(0,1),(1,0),(0,0)] [(2,1,0x1a5bdb37306553629a56116ae1957b6db9b094b7b8442abd0a7af5046f54f7be6a21189582524d4563270b4548a11696894b1335a46c7b867bc16d63d2b5af9574159105fb47a97d511e257b36576d0f9366d7180fa6ad45b0f29c063522a9cfb6dae70e761a8e0ce1b59b109b50f06d6c4b4fa15987f9ccd9b17c5b2e0ad4430efa068a129cf9b629bf0b90d44d84917b8f99ab2e2218d4aa8b2ab4cf509319cf4b17f22fc365900eecfb1e3ac9309843a4965ab20f18b146e8745488231aa54c38da81d2dde77d5e89641f1f4cc07eab06bcf36ac66c814ad3fc31d21d981f74f5c60ac44d6a693dfcb3d420b1b0e3550cc18bd22764b5009c01f07421eb414b38cb02e08150b1883d62564a3afd02b1d34460936e8977f58118722e97a7e9a371875f2c103b732e222a6189cab6894170d83c6f796d59e8e2bb9976f6e4a09dc4c496d891d78bb2045b229ec467051b801afc822fd4b0),(5,3,0x19a09bb583cc0e2859e0860e0a0b7eacaef0acf22b1e30302c95713dd5c10659725965af73c2f65665a088e5ef5b3b6a8314eb51d2d0224fe01d78081dad638694f44db5963c71b65908b100895caab57a7205d24aea21591724f70334f569b3bbb5536aa2e94cc51d7b8c3a3cccee4ca4a6c26a51a2f66a3ba1b3cf1ac31a4324186d181e70268078a5875d73b046dc28c35f6b8a37417c29867228bf2fe151ec0ce13263ded8ea1d14053d33910463d21d440878699852d576a9c713011151b2e0bdfac5066d2b39c65650fe53c034b7c554fe42e5806531c127674949a021922a11d4dc1c90018d81a1611c7fc289390569314cbbcc36688329e8556738925513dad7a4022cf627fc10b8f83d9d99f3f3689186488aa2291e3c13965755c5487a893503dcd3d4394d14017362a197cfe034f10bdbb687c0d1370be969275ff3e238a15300dd75003d962cc66724d95184c096770acb53)]) := cp c251_0 (by decide +kernel)
def k252_13 := 0x1fc78c968c52170d9b40cc1721758e9ae7396917003380a12acbd11c1e678cf01dfd68ca22842b2e1048ec4c0a8c58e0080e9c331c5f145f344dea455bf6691d84455414940d4fd585063e05829a087b4f0678086145b86969108ab2022538c1217487865fd87cc33bc647191f6403b2f9038b43d64472329fa465046783f105cf08d984a02160ce359c713d0a722545299194f93964ce61242d10c964b0c63e5514d93407cb50c0d22bdb1605802ed2123200350b76e8b530c00661355bc022ed3368db91e84c1a4967709e00a16419011dcb65fc8b188a56dd8d3ed551209129524199ee3c9191cd670d4075dd428580d768d56ac2d265668e4d00bc4d0523e8848d068947f9156083b28a0d424cb204de2ae041b20601cd42f5448f61744cfa7f998759e98f93c4e0dc071df026367f5ea60a4053a2b8b0dc
def k252_14 := 0x1e74f5875c4ca0d8da874202a5d9770dc161be1c8078b23c1fc0d09d2131d434406a2c1fd6157419e01571db37440859fb2cdd36f1b2635083b09a721eb53c2771c61745395ace81bd330b4508c5114ed5652c126e60b8f5414fcef000ca38d7e82ca07d5628f8842e470399ee4e0d34ad3d4dc4b25a1231dd96be400899971d5f198823813e594d4861aa2c205314765e4b501d92115815997b7d56e5ec123094e03dc24b13925dc21c5136ddb485c0d23e25231810ac92384ab09e2d7511f4742d3302e445bb051d1535f08a0e6628d0415fa840597fa405604e095cb41cc76c4ca4d84f15cc363d0f72c435582912834834457a6302dc771d9455b87b691f44ac476d5f58b51c2c8be188f3100b947da026a174b5c48e4928e1572b9823dd6a229980c5f91c55721de010dae26e3c4523413890105740d063
def c252_0 : R (vf 252 577 279 10 [(0,0),(1,0),(0,0),(0,0),(0,4),(0,5)] [(251,6,0x1555f13770045614c065d2b7102a2b0d75ea270b8687b0b10dce70c0b932d8d6bc706b48450df5315ae6e43e1acaa6494a441c15e4ce8d80e1ed32561b44410e642238a46328c0f6d80b54d89685fa569835996428a2d268e611c7f0c5504a6215ad6b78118149aa2b48921dc64444438070108da5a9fa0c1bc64c71398b1378fc27592768f68b8e134852360775ce0d24144891c35308407896129024a1173c1b18c959334c63d21d2a5204e16a8d19624a1f8840e5750a524ca62e39046082b98d85905025936d9b653c6e491165e91a3892b3258207189140b986d92425302658d5cc895dd5162c5078802755d67b0bb5520f8e0b06b5954c1bd48824184cc1dca3080793319b7fc2c46e3409d306ddc176cbe5000606cdc37d9a6317e6fd0b709180b02c2a006695be20dbb170ce27d75388867e1d973060)] [(14,0,k252_14),(13,1,k252_13)]) := cp c251_1 (by decide +kernel)
def c252_1 : R (vl 252 577 279 10 [251] [(14,k252_14),(13,k252_13)] [(0,0),(0,0),(0,0),(0,0),(0,4),(0,6)] []) := cp c252_0 (by decide +kernel)
def k253_6 := 0xb8022a692da0af03e14ac9332ef2f23748ce8b5185621c11d6fd38292a1f9bbc1e3aef7e2009c0dd3a0dc99329e5500bb29388372d157375a9b09551300ec7170a03bcf0ec1899eb1eb45a6cf58bae3cd398172468eb70b51ead223ccb30241a150ca7bd1074eb99093af0825d019b5681bf877386e65873750c642e330a11f8610f30c380ca08a8a2a30c25c5b547242c9dab2fe332f5ada3c86e4c68431ee696aa4e9c9f1b28ed823351e5575a31895cf59ef4a815c52021eae7162dacc5a2fa1e4a66c101abab54c33c547260ab70602ea7250b5509d75a8ea463442cc4d2a2e9b9235a40f49b05a0d71d49ae8fcd7c3e800fedaa5066e26a5f933d27e8c68d128176b265f307aaccfe0e9f056ee4c92b1e1091ca884faa5a5b663aab60c5a1fbb5bb4eaea36a9610cb5e0121a4e34002fa1d124455975b96c880980dbd2aa09627a16726a987e4823f91b4cb57875b382e33a78890118c490
def c253_0 : R (vf 253 1531 544 11 [(0,0),(1,0),(0,0)] [] [(6,0,k253_6)]) := cp c252_1 (by decide +kernel)
def c253_1 : R (vl 253 1531 544 11 [] [(6,k253_6)] [(0,0),(1,0),(0,0),(0,3),(0,0),(0,1),(0,0)] [(2,1,0x2a682a0902b814c32ba1059777b94fa8d4c07787100698d57c83cb828c3acab25022911d87884521729ba859753404fdc3aa527c0f9b199c952cae9ee239226acb4bbb0a41a449bb5a3fa5c34db4e0be9d8a608e49d8153e70cfc4fe5ac10524c533a7bd51b8eeda30d10f83213445e408de4719a0849213467da9b5c6aa743636557810a435925c5f68a24c57104f99646dff12a9e72f6fb91e3dd5d1060abaaab655e94328e5ace32606e93798bbb3010dbd4ad350d47184a5581ceb4caea924c462a4ec6b3b6a18f04596880ea9c25c19860de80109b0c00812410bceeca48b0b8b44dad9d613ad06218f97549d098cd703cfc4fb0d438537c1524416c5d66d1a310834aebae333f670a31ba5c4070f54a9bd35b5a745a5704647b2a65c365a2353e77ab6904cefab0f32cf84813828957cd31e45b6e534e81c876f413d562ae5dd32d7f8b7ecbdc761caf891122b510a85dd8c48c2712c2ac),(3,2,0x1ef755e43eb6d348ecc851940e894dd3711e274a64009e8d929529802b2f0f740e40b4ad6008051732cd93156300d63595f7753c97494c58c9eca919e0d173e3b57c6c033ce441324cb843abb80190340e10f310e214e9127770458025998ac753e0ee1bc4253e8ce6df224a2dd8860a95df21f4decf689950a7b16ddb16803f4d8f9b966996c638b689400358a0dba52aae57b223cd6f2062034e173d6d1d09f5579b8d1ea2a6c6562e0ad600847abd9aa0592a5510a4418c3cfb86979d1511cada9e168147a8c225eb1bc19b6240bd4920e288f2c996a4acdb4c1683aa05911ba038910aa802bec9227f54038a64c9e2f7a94f446e46450d73dac93d6209e830cb14440eec23af5b9260dc37d919449554897109cd71a4d4a91c0a2528beca01b6c716108f435981b996a9fad7b11d7b8088e44fef907f9174cb52114cf5452d75c715417aed05d29e9ead86da09e45ececbe0e1b39196afc21),(7,4,0x2585821eb07be047044a4b44a3c64c8021aa072e321e45119c8bcba8a40ee3394c49e576dfa030136d5edd23ac8d623e38974f4a6292a5a1b1442bb576e88307dd867e6c529296738b284bcd4b2f487a513466c206aab3ef912dedab1a781b6a9263e9bc2356a24e40c49818712a6e2cd02019f796a5515c3a1d0ee86c15b3d029addae7ab5382fb2e63ba325539f68b23dc652ea5f97de315914a8f14f8dae93f00461c4e3a2de9dc26b00875484ba8b521846b35367af4e1dcfaa54cba42ca9a586eeb7807682eaadb45c7ec8b67505dabd141f2d601f137031475753634ce4a1b574da28df82987c01624b9cb4ad691e5355379885f11dd5ac4ec3a48a474c22850ee56279da039d5caf1d8c8bce11e61e099c0ca032f565d51ac53cdbd0f4c1655aa9cbb1199a72623c4b0a923145c8de1b5be60e0c04d4b501ddb01f674481987081a06d6c351cdac85dd6899d23717999bcd55891905d5c)]) := cp c253_0 (by decide +kernel)
def k254_11 := 0x1b0e54deee0afebcb8c92b1a11f9e3aff094c86f5d3c5e9a8d000e011d2655f7ab880d390921111492debc1a87bab83b49407811900bcad1de4d780f4f1df3248471f0c5bb0dc48c6685e16158e15b26b2ad13381594878e647c155e9c4b6e3cce658a47c1798efdd16fe665d5ee0e52a334031dea08a14e349ae2a7f3a66760ae7362f712e7745365466667a73ed236c8ce030a2e1a9b98cf0b07f4083fbd5332c6656ce2ed20de5850ad8aafdd91c24c13a6075373185234e78881cb9777dc6eb8504430b44907d2f828aae938b352a868d8462218b857219dd14f93761416136ab7b292ce79871f9de6311f0054b0de9712e7a203f3c6d02d52b7bf86962fc8673eb2efec1944da5dbc0dd9b87848531c7253f8786ba47a07caa5673661755031fa32a0da1bafd110ba43721073420c51cbbe7c882c69a1fad3c05
def c254_0 : R (vf 254 991 957 10 [(0,0),(0,0),(0,2),(0,0),(0,4),(0,5),(1,0)] [(11,0,0x1ec522a8357b3e389709a93de1ab89ab73ad6e98d343e3445b4b023a96a96203359273eacb4257d65d6d777ede0d28e5b3cbcb3328274b7ce5ef9b2bf4fdf2180f4960f23b7783a3e128120abe7f1ad134f03131a17b1a6dcf1fef3b98986e03b1447f830e2e4568395045cfc79e3b342eb487c6b99382c276c48c34e590b2e6af11141de42e58b35b4167f712901914d669b148c00ba3b70ce0a9a9bd5018e40829ef68ed256d9fced92fada0180b2540cdd0f0edbe702ef03d49b28156c04b3d4409d8e0403d8cf89756475f0166db5737f978b4ffd8ec5aa8e29f3cbcee3d2401ba2aff6a5ee2f541254b0b4b1f06caade328b6b4c6fc9f6f30447fb93b2783e6b1ca2634bf6159baa018a69f0f921ae8dd8d6cde81a7c5ce72e308107cb541b770d6ca26d0d01d5a58396325c3ae92742dd8bb2cd4e5983876bb7),(23,2,0x28a314dec74d691b776310eac40d7dd613b762cfebbc4a4a99e3fb2373857d571f1b42bb2e13d81cd7ad867902f582e5997238036c0f81d6e0669265e4a8aa8b0ff4f1f5588504edd2b0d0668856316c69d137418b9a6b75d9f57b8c9d9c2dc4a2a7105f15a3ab25bf911afb6945dbc18922b57b8c3b9c3cd31216d68fb482500f7c450e28f9a0de90956966362244c3f6330e0397b849b77e765a3064cdde31aeb53d7a20775d5bd3a26c08adb6bb5ec55090ddb0a826ffda2b05258577cd000cc523e904a93fa95560db8970264c4d562d3a048028bdd0fbae037db48e31ed3af6382c8407d94c0597b2c0c8a96ee196c98d8f5c83c94e1e7f4cea876d6431f750e91c0850e096b38efb1892415d2e698b5ba8545668d0f56e1b14b9239debaedd7c282403a3a4dd0d52e4ac03ece804d4073ad8f2ebd51c49934f0)] [(11,2,k254_11)]) := cp c253_1 (by decide +kernel)
def c254_1 : R (vl 254 991 957 10 [11,23] [(11,k254_11)] [(0,0),(0,0),(0,2),(0,0),(0,4),(0,0),(0,6)] []) := cp c254_0 (by decide +kernel)
def k255_14 := 0xd3e1b105a81e13abd403e39a1c0143e19fc5138d761528296096bac9fe4d485e910767d9db601c738e6bd2ed3fb0e030fe95c4127d897993401c1598db9dde224d4fccf6bd2cc9987baba056f76376b6d7c627398474c52455c26d4c7a8838a9c11329abcd23ddf95e900e3195c3571f1192fecfdfb8ddd85f0e1c224f68f559284099c7e37ad80c5323fee9e9ec602c034c52cb47353cc6a586ce735d7cc6ad0b65ac397fb5ad31d681091bf169baa8275ae287701ec7e0c29aedbc6029d84fdc5afa534db85d9328ab245d3164aba3eb3f78a26eab4aa4ec381044d48a29a9322481262ca9e45fadb0de5d6c7839398fa912a6f6d117be79d94672004f01daba206dfe991096c63b7d39d03ab7df0f11505a0fb478e8392d4d333ab0de9e333e96560355d2c730e7cde90ac9b300deb71f9235a3063a989c6a054f67c
def k255_15 := 0x90a646b4b7ef4c9af64eaef9e776cb875dc8d17e12b610dfa5db0335490676df46dc8c4454e5b8118166d5decd3aaed9f616e785d277870ef11e6040e5a2be18f4e1a67a48e024985a0ae3cb1f27dd9695d33186818db3b071ec2650383259634728200bf73d16680564da28d056661f31f4e73dfc19de9d3120a2c3591b1107346da776b9336a2e07b6e56e162f27e387aaff08063bd985b92cb4162b15ecbb6663e1547bfdc044b96991a205921281d572ca71a2993451bc1a2d16a421009026546cf9bb4f11bcb7100684bc2937ddf7c9e8a10c5226177d32aa7a9d82bd231211363409ac26010618b41e5300ba00251d782132377a89604e186dbbf045f100af3843912d3fa8c5c53831e531258142661680b764850d1a310768f63321c954cd4806ac4abaf99534e2f5b8d1a78ceda47d677060c2a03183d158a3
def c255_0 : R (vf 255 941 310 10 [(0,0),(0,1),(0,0),(0,0),(0,3),(0,5)] [(127,5,0x31ba625d7d740685dd97426d482ce49bea027d11941771b6d08798a7902145a9e46e883f5ddb54bc8f79eb7d960005aba00da27aa8325e38dc98ad5e2681b5bc4feb29a38f2d2a6ecbf93562115e2f0e0b928478ce01e7ae7c554a49d6ae72ab1d96d2b35182551a7b99710496f2da17f09cf686856c1abdbcd201502f7ccce2dc7170a42db2759f1110ed482a2559dd35dd451635ddc1f0f28cc40918672e2b222a657561aa446ba3661e302e34f0c2d8a85155e28d98b094e50e367c85c6a7623eb41414027ce34f4620a8b4d032bb27987233f52dbfd729bc0d89602f73e241e0f4b1bb015fe5192703cc2a467ee46a01c21c895e0cad2566726eb8ea449d028a74cbbd76b01c623b918bdc53c959ce6cca3254616451718d5baf4377b71a2e5190789cbc71e4504a60f1722fdeacc14406144911d1d79159f027860)] [(15,0,k255_15),(14,1,k255_14)]) := cp c254_1 (by decide +kernel)
def c255_1 : R (vl 255 941 310 10 [127] [(15,k255_15),(14,k255_14)] [(1,1),(0,0),(0,0),(0,3),(0,0)] [(2,1,0x6ff776547b5303bd744f1eefbadcc183c8613cb1254bd8a5b4c10c51f4785be2984d47e4c9476562b74044de822b483af6eabbe281b82a1ee407a2cc68604dc167cd31ec30b34d96a64018446128fa55d66a6eb27d3f049ba4db630627247d600b13bea69283f427a3ba4d6554167911d4baf3b0d737e462640c69a513573266e8b92b6815d0a80d451df7a0de7abb029233d024d2b752444959f97a07726d043bad03665d530319a934d902f7375284911d68771a6062b6bd174b4eb2fd419c4d962e700cea2b0ad22927b53b5605958b2c065831d8de71b154d10cadb822699d452c4e806b7bc2c64cbb139c7bc371df84000949114367cc8fb32f69393d309a496d53bf734c8c62d7e7a7a95166a3e06d59b70c8b93806c087af5be824f5a74688c1bc8b65755b94d244fc7cb02de4d635d319e8f57f767025c176f8)]) := cp c255_0 (by decide +kernel)
def k256_17 := 0x5b31cc5dc0504436494eb6678038285fc35c0f30b90bd2d16ee5056c93b328332a6e109b5d50f956f8282e34132be24756063d24b32804a23b1d64e364437c0cc7eb46032433718c26d7490b90237ef5133621084016254982d58618270974011d142d1d738f2d10a72ee1e94f12903860471083752ad1fb2293f04c37bf71973a7e02464a01fa55914762f37902832a46007b82859b0cd7f225d34a5713801e96953d23b04ff8505210ab80155d15f07f23432d31441f10a5bf5e03914e206277b82219701070d7cb58042c1ce67b1c14cc2b254e1df7a803e32248e65c78a7d311403c02602d01a35278c5591207f830342f0b415f45714f70f82d2318183be1c46353307db46d7e669867d40e4956ae58e6da2b437f2182600676577aa46e1e831022832e0585d303b55c6837cc1d87976983a71467371e97de23d4bf69b01942423567667e1c027130c4e70d868e6a082a6f67d500e44f5c51de49824b37250e7fc16e6c137d1fe1091a90fa28227620d7a67192a05bd4050302444d2
def c256_0 : R (vf 256 2153 1818 12 [(0,0),(1,0),(0,0),(0,3),(0,0),(0,5),(0,5)] [(17,1,0x12c24c02a76e1bb0ed43b1d62753c625c66a37b2946db08809b1910e76d40e47c64555fe4b480685e36f3d031f6a972314a4ad7df25b6f90254850a809b19843266a0f54e218b10e0ab0ee83982477641f1346ad4f78271017a664d44852d51626a0d23206c67d024855772739731524875313482d39c52232d4c03266e727113211b1c80992ec01851e0ec60202077037c05e4cc5793912a785b5913f91bf2b23c234e61301a6f67cd0a53453f960805f53a0988021e34ad46621a69219a38f26249d39b5d76d817b1760f77615640e43f652f5427a44901332e03ed29a7a33ea08557f6b654c40622966a02332e60048452802f4224154b76403d83521f260872968024f18762b5940981387be4487674a95907ae27a0296ad01f43701635c3134b119711a69d6c35de4db03c27379e08877959a1462a169965f73762a64934a22d0943b86cb5b84f678f7e762851b48966d1842a062e2a715779f64f63166053b4b15916db57d3201db16f46a5985b23f418a5d12583968281db23d036)] [(17,0,k256_17)]) := cp c255_1 (by decide +kernel)
def c256_1 : R (vl 256 2153 1818 12 [17] [(17,k256_17)] [(0,0),(1,0),(0,1),(0,0),(1,0)] [(3,2,0x3886517d6a90c26cd5d543d02056c3f85f84e05493b71a13b367d1a74bd33f1744e129657a4968357191464a56096695ce14c19824720f49c13d6b568609b3a75e42b33467d20003921a02d61a836729824803b1983001bd1976813447c56104861dc3925145cd7121781e258d15217b0e30bf1b31c214a6b25c26073fd7227950792ab03f7c034d7953f250d68226a82f1af22d82234b36d7147ac51263e0170cf2a613378363d64c1e50eb5876944423e33355ed6ed2111ff75c4d60854bc5071ce4cd1fb28a56118c7be1c61c54274dd7a65d20ab0065ee7942b73d240f7903da43e1445a22ce55a7270981a71cf4bd2c75f834e0e12532751dc5d839a80607d42c0c204f18b29757640301b6d25411f17ee2956923360161cd30c17e8636331b146a31b3c06834b73bc1a23510ef1a82a312e86468680759325001d06d0cf3612cb1e580a6fd5396a03c23b41a05933ee4f33652242d463959030e50627d47b5b83be0f044f5c685566209c5141041347da26864212364c5e96c1701),(5,3,0x3f54cc2d26934d13c445e6d46b03337a57334a851620c22c06e6a27b041b70701926f1c310129d06d60972802500e29b31433c3951687102e775366d4433e050f4a96d061943643600333e3d16375104736fc0087f32bd60a4ca85553509e36724f3c06161e907f6144125061300ba5310796e750679b4cb2d75d556e1b832864b32333052172520085273d78c8635e53c74bb06959941500d5443023a92ba15f1cf6f16f261a6ba3630998065c75282432932ca81a0bb02185505420d6686762714de39c0a13a54884ea6bc66d7805875f80ee46219809500f44432a30106b69e05578e8455a11bd2382b209e5c44cc75a0ff0eb6d113f5e880657355b7b54e27d35aa07d65c7493f929a8254fe7ae03c5961bf0b72735bc0e21616a15bd43d61c0cf8041002a10a91fc1f110732339a39d4ce1de6de8223aa51a84124370b44b2313f47026457597bf10459437440c36c4c67e52ec6c90671c625807d03d3fc61585602f0fb70270636046859c24a49325f4c075a5816087681b40c558b)]) := cp c256_0 (by decide +kernel)
def k257_16 := 0xb101fd44bd993a06dfb49c1d0ab499959b497226656a97f5dcb941e58b09de722b01ec200f8cb022ea2c996ab123817cd235b32ce74ad88456ec4d8119324a93839d48f52445922700c85fe8b05a48fa654b807cb9695ce69e091599be097d69ab63b8056230c4ce009e28e632f73f2d787087e00766d86d771ed37169c365ec265991150a14d6583d1646bf1050672b7492248001e00c8e6ae569c880a105a680f4cedc99b50de5ae4f00276bc0eb78b425e0ea0e0242d3cc23baa1ac6c2821d52ee3c64851b004eeb8a2c0e05ed860de1e8396501837d6ab8563b78069d9ce2de0eaaad0936ab9c4864fc6f7155aad003e478f822b853980000a52ce0552214835cb11225834c93b40cea3cb36d23b0758b886cb6179068afa9f4c189f68c6e64e456022064da48cadcc02bc0a7884ff9478248d0f4d8ea9826ec3e9699fb02f71b80a615827c2854649548621366677258e0c890c8f88fa91b79081d8983e
def c257_0 : R (vf 257 1487 170 11 [(0,0),(0,0),(0,0),(0,0)] [] [(16,0,k257_16)]) := cp c256_1 (by decide +kernel)
def c257_1 : R (vl 257 1487 170 11 [] [(16,k257_16)] [(0,0),(0,0),(0,0),(0,0)] [(2,1,0x6febbe27d8e550f1dbdd8b52aebd40dc36fceaa013a2269431a184eaac03dc28be3d8d74e2586870da8b4c269ae1fcf396784a7d908ad466b0e6cf2568405353d24e58718c6a0b23ff144f90b34f0672619179c55304a8ac99281ae5d819a4f84d88cfb38820dd20b7650de180b4b2602adf1ff6c80ba882bb3f6344a11606ec62d3e11b328ba1d1d47b228cd508ee36ac115d097a98ba1b350982d42dc0a782b40994cd779ca7013ca9740100eb9295860482179886a1471e1b0177542d4b39e963474d04498f4285e1ae58a0520642696eb0e8690cf14abb5410e7390d49a2b77800c460f0073af530a8cdf33b542700ec292ea1f5c0e20222d18dcc1ae008823e94b924983da72f52b0254e6074c1c61d363eb2cdc9c7d9703be15356520af45bc8a4b8864db8e17beb6e1d4788062dca6286262d7c7705ea44eba6bdc49c4e994290682b154635050ad4fd72ab91681f98006a1e8db1704c53756010cd7e)]) := cp c257_0 (by decide +kernel)
def k258_32 := 0x2231aa88842286f5b5a7a1c9b09f83551849ed6a619499ee2956b928103157b5dc5614e10511967accb8b6b38f005745e57ddb50acc0150581b82102ae1aae193fdd16e6d63f8b784d40b9029080ac6a59352494272b79a6742e21550c3c7b2157b5b89da4d374850d011729ae6bcce6e54d8415088e8d934b41a1f147ee0b66b241c67386577026caa2698fc4aac4d3762c53aebf5aaa90a42b22ec1216c2810f2750eda920c099e3abc509c0d82896b95532a41999f0ee2951eb7ec42711db029697ae654037b1c068b9105c6ae06d4bb0da66c2b8b0d2a1f8415d9ec969ca6da95b7dcc4806888eb4b226112ecd99a7b5d910a680a5b0de0c9867d99d555af31ae17396232943882072427d9a92d030f198428ae17fa44c53aa569956b80a3e594934d93e9a6798aca5400713c84a39eb0361d0700af760f3b68029b4d172ea2
def c258_0 : R (vf 258 743 20 10 [(0,0),(0,0),(0,0),(0,0),(0,0)] [(257,5,0x902d5ed210e4914df5c0ce612ba4bd9718077acadd422a3120b46606c314f2969a809c7931da14f82597ac6aed329b64697d44530aa934012c25e590d7abe7a3aa8f116c1b5eae2c2d94c28c406ae48c3f4d8c45b5eca18ae14c594aa6c678cea1664739ea5ac85996947da324a62544d6fa513b8dd0379c34ae1d427489a564f3be85988ad8ea774054a50a6a88d7a5006d6c46822805ae8be7e831649830ca267a2388624a28d8784ac2a5cadb94d318e3b3e8447e4a79feaa99a0f6a470a022044e445bdb247c52b7ee6a82853699e004bc5791125ea41f61537424528ae095e78dd1c0a67b569fe82241322ad85650944bf8140512911581efaa6e16cee41d9867b12eb28553f0350bc938dc80b11928e8d98e0f90513572001771314f5d65a44084c073b846aed329a4f5ac5d4901cf41e6a4622c8eebd8aed6a726a91a84)] [(32,0,k258_32),(1,0,0)]) := cp c257_1 (by decide +kernel)
def c258_1 : R (vl 258 743 20 10 [257] [(32,k258_32),(1,0)] [(0,0),(0,0),(0,0),(0,4)] []) := cp c258_0 (by decide +kernel)
def k259_21 := 0xe8805e29a98316d4a7850fdecf9f89468392ea06b687197b840d1e6b2551a9c60522872204f4ca44f945f754904276c9080291e1f49f49c260260718ddcc3662087910715adcb8b687731d9c1c09fbb0138328c7e51445887a8051641c0ccc0e736e72fd240a305c86516ae1ee2f1d48ae65c9fdbf29317149afe32cef0c3eba4e2441f692281948904f4fc9b3f5fdb2599342aa20b05cfeb642c0ced8b7cce2a510dbcd47cdd68ec309a9af68c3f22ab16bad2c4ee40214d13279ae10eaca2b017149e58b1ed8104250c565ddee39d8df394fe613507ad58f358ba5d050d36079aab943d98247ade4a100a70d46d520b2b88a60cb0e1d8d5824b4646ede1b4549351df64efd6fce710c6c436982641193eb67aa04948694352e110061ccd676eec5
def c259_0 : R (vf 259 463 7 9 [(0,0),(1,0),(0,0),(0,1),(0,0),(0,3)] [(43,3,0x262d1168c8e6ee284dcdf3e203b5cb477933183794b7397d7f93719149abae1c321a48f2200978d363242adfd5d52166d24a46cfccc2ed04a22536ad037e000f6d8841fa78a3de8d44dab2e895938289910149d75d2a2695356aed1469d736f19765bbb587e87dfad6c62627d436792ac0a5c85131d0136085611b8abe1eb981141be662e7581a69041c7a098692215b0c405a2c334343ab409d850b947f71b9732bc73c8317305a1bcd50d97905338b2d491f9c72407c8b5a7117b1a9466a32a2a30b9c8d5f09b21d1d6947c578d2d770434a16d062a0c7dd6644bb49f4697acd5147d779b2cd4e5de21786636dae1e09de8739cc08da0cf50acecadbfb59a28e0e9a6e8dd1a9caae70ccd7863e68ada96be287634963b179eccae2af685f59374b2)] [(21,0,k259_21),(1,0,0)]) := cp c258_1 (by decide +kernel)
def c259_1 : R (vl 259 463 7 9 [43] [(21,k259_21),(1,0)] [(0,1),(1,0),(0,0),(0,1),(0,0)] [(2,1,0x1972ebab7e92481381ca8848dda3569535d1b8c9e1767b4015816e986791b03d9f2ee5e201dba4bc6494f5288a58abea5df858bf378534c30210f6d262d31d8e6d81b4877c18561d5c33e079f000d50cc624aae524da4e04a8664589d0a71ad316b2a9509534103f451c678e1eee438bbc5e659df301c03bf0d86d7b6c4f4cdae851a9f857203d966f6a26680e9c084f45d676feaf0824794a05ea6d55938839718772f4b0bea55eac2f89dccf98cc598c89814ee8717a72268ba13497aa74dbf552578fbae2d0d3ae288b6e697b6a6158e66e09272f188f099b85b714ae7269234de732b5f5d7257734783758ec69efc0dd58ad6b582b7666007ef3aaac7db352891a49150101d82230712b7c5dc9534d460108375bdd0c2b77dc0e26e5d34c5ab16),(3,2,0x3390d6233f9a9501ea4c6c28d20561946a618358c571177a8e734f60e5d92056e9c215ef81d5f70adafcd55e71e7f2bbcdc3191167b2218ff1b215d098009e1e4376f3d54b960c622ef82e0960308ca2a9598bb4267b05b7bd0a96857228956cda9feedac0fc1c7eaa0aa5a51ab7b1a3d3792a19559b6e023e136c23e42f712d2d2a383ab084af2ef44c7e930ce70be371c393ec356ee790a7955560454f0bcb630c51e580c1fb642d538f598ba869372db96870dda6392c01a85667cdb803b63ae76e83a1ea8aed6c251f1f1f4aec2ff59d3ad70f560da5cc6e84accd10faa29ce5ea3299406a56e280ad6e165623238c7db4b4ec1106164ac43b08e08572a4bd18f835c8360eb1fa5033a69a87698efb3c4dde9e4c9f1d7b87e00665263180e854d)]) := cp c259_0 (by decide +kernel)
def k260_12 := 0x715007f8963d160b8384f3f0a0310474b50870599d467508894022ed8d61fb5a3272279ef9e2a623a0196b4b04edcfa87ae111f8be3906bd6bbeb74145e08328132f7454cc829523a290f58a70c18f0a38191528228f0cec0db099678a47e69b773f5182812096d7171eb06d2d3388b2a366b60a4629a112139282cbf4348f5dd3d26c64bc220662784901ead01b54446c00c73cef24f4ad657204c7365316b105cd12640cbd4e397056d79a722d432eac45bac1e80bc76a732993400f1a9a213963530b976b1e55a632f6c5c9baa84df080a11b0a084b48d4bda08d8c561d89b4f52311f510c5fe144241ded257d4f84d8fb0d750952d40e6f0045fe6c19a3c65c6094d92e57314658ea10282cb64e4f227eb755b1b903e929fa3a4284161bd94052af24658ce12294122a9e1bac8d9aa905353956025d71601d0fc1b4e846156122492f0d92a6c590ab9913a52732fcca27ca2eea9ff30f35afd8eebc1390788eabaa
def k260_13 := 0x102270b8a0b83c5402010ecd38069373d70584b94d2f21ba635133b80ca8b3c5470d585748e02aab561c0342486522408988c8e0d4e0884d662ebd2673301301367863d464c3514c62482aea7603acb419707f434afc4c92515a38aff1d8285be8bc08a9da4ea8307ae24ebaf398474c948cf14cfaa03abf748298cb3114ab04587a1f8745e8980dc982124f34544fa3b66d1ec7b009d1e87d120314f8d1054a786133d07e2889eb27393ee818fc240a4cb1bcac25a2f7e52c6c40e1560e4637c06a4393c98d93ed2ab9597e9289239600c588663aa418c790ba1b2e6ed89a00b252c01830e5492e1e62b4e0d873e7985e02851a883e629c428cb2db4789b4874b7668b515b2ff76efd5d8cd96be77906a5558a80823c8f3127699dc613dcecdd55127dc2ad23ce093698928a5a4442755cae32c62d82e828774b862d8742ca3c1438750b6ce9aabf9302f2556c72436325ac2af47a93dfe050222db9aa28b7fef027d216
def c260_0 : R (vf 260 1307 674 11 [(0,0),(1,0),(0,0),(0,3),(1,1),(0,5)] [(37,2,0xa64b58d38963e546ab57d53840542387c4000627a228ba0989f31d8ab12d03f506b3975abf39d158134ad9b8e248bcf148b3899e0771123a5ca3594a50c81204755d0215150b3269ac24c218ca40d6039368cd4a2fca7a20d62870e54da4b8b139e050e242c47353703c5d881874d70003573874126043034d18c5d3fd788942612d42ee100078824c2988102c80126a03da209628a16b3f216a580423629d4a98a8b7b350570158172e2da4be8572c72584916788458d8da0d14c88e36b8995328407815a28dfa174893946e893a5d36b1a9b9a8e5227acb73492d448d1d8b93cc085c0c5b688bf2682e3624e666eaec0267ea4105c2c1189751384826d4ca17742e2a8b84f580478cffbf22763428018c4d10e5d12fb39c501f52d09d8e2150a2c3f2b90f08e80928be25a25712991759051b06b9ef48f736d6dfecec77289a2746d20c88cacbf78bc148ce9085441c273d124146ac9839d7f5245d833c732f294dc1a)] [(13,0,k260_13),(12,1,k260_12)]) := cp c259_1 (by decide +kernel)
def c260_1 : R (vl 260 1307 674 11 [37] [(13,k260_13),(12,k260_12)] [(1,1),(1,0),(0,0),(1,0),(0,0),(0,3)] [(7,4,0x6b5cc45fa28c087ba44406d3c754d5a08359fb0689b80415b92d5043e6492960a50048639136ac5cf245711c0a4d001d03b4180aac791e966250141c22f97a4920b51fa739ed9ecdd1a882b0da8323e38c922d798d0224f24ecca1ea026731b031e58ebb94241b2741d12a14189e392011b39daad9db3cc1defe4e694d666800d320f79e168ac2b39c228dabb8a9b8475faa335182c0b9aa231c0903e3861b7424524e09ba1d60fcbe566b22579618bc5ad903af6fc14dfe2dd75b2e485a070f0e4d46bdd22c6c90c3ca392ebd67be9a07280a5c2a236f1933877648ab5c32b9a20b0e2abf323e85c518e84d427ce1bc91153e98b9751dedc884d1830e62dc20536c4afd021c83aa7f8b43c9414a45de33871b2b51d48a7b45fcc149a76250a5bafc30ca44ffca638e9da0242d43286d3baba66e7354b0d45ed43cf7ad42d845dcaa389dcafa3d0886b4fc4f24c82070857419d9ff0b0709928a26aa49b222ca07ccf3ff)]) := cp c260_0 (by decide +kernel)
def k261_13 := 0x2168fe08b9f2255174060114a10b0aa6e5b948862c3b502ea6a9d196f5077bd93670b06e3b83423b14f94728341fe4f09e14fb40590e76f9132cb3f60236b493f4b85e27d87e407370a611a1a7ca30d6700e501a67c3364784b015216e5e7ad85980b9281813a30417a4d0819716038c9a098213b67fc43da300e9ad20845e15fa18daf4626b155531bda8a77763fa4915811688e7083a498d209225aeb65987eae81be229aab3812729734b961e5c3ac88fd6694402102112c01806ae40f3f1a971f737f907409661684b4261d1c917274d1e42b752d4706be447a8651550fa9433143aa3f20c17b8802ebb3d98a63581c56784031a4330afad11659b181d08474e37b9f63da53c2481bc2072004ef8b58333dd28c2756659864043dcb492cd7d872a8d95ab0978c893f83d029168429448a739ac53411a5aa70839aaec5ef3622bf308229a5da8d7092d1aae7944e04cf8946217eba5986b01b6f44b377c9349d69e75873765aca7e9a4896afaa148c777a385a2e06746936346410b962511798678819aa7
def c261_0 : R (vf 261 2897 1014 12 [(0,0),(1,0),(0,0),(0,0),(0,4),(2,5),(1,0)] [(13,0,0x2f33264a94708174364e426b9894f23fe06012d4cc61b76e0895364a87c739241e8b3a72213a115406b006a34c59a14b330afe8a20a3a890252da7d49cc109346009a269748d206f85608da5e5413b499f65496212139b35421ab17a6731a4bd3c73fc5d97ab8e45d042a6bb25d1b02ff7dd0be1d69b42753b8258ae21896f83c9083565562a531122d3238125337a6d7b8b1295da95789a434929362807f56ca02d0ac89c5c9861a637bf1432501c323127566e65a30c30d27d9ad6d14db4a498c22347f2bf7805727c9611aee1f859285a39f459620ae05fb9af28f9f74d9acb2c774c3353265c54019e02e3676765b03b3b8019899bf15469f1db1f622e2961d4ac578e7c10607221a6b36172499a7815138075b59b5a196107f932a106191628776b82f09a65f910ea7283f37b1c21392b276c13a7bb2f4a5704526036427946755b47b724b31a3b0e10a83534945ee9180778e18427c78fb5ab0454e03299d5708520a5c11ea55b4509c0039153686376930741ab0521f25cb78d67e86671b4cb1a25f5)] [(13,2,k261_13)]) := cp c260_1 (by decide +kernel)
def c261_1 : R (vl 261 2897 1014 12 [13] [(13,k261_13)] [(0,0),(0,0),(0,2),(0,0),(0,0)] [(2,1,0xb67ed2819bd93a27c3c86de83d5a526f2d73bf36a14d285a2b16099d6d299e12b6166683a477911140470b1308d544c7218772eaa2579e10c99346c40a5d819164fb3465e7cf09f61369b4d64381fd92f7e74e4a802fd6259d70fdac6a079c39576c944a2749c81f391aa033dca7305c15593b2c05a61a7a447331494679b07847b6aec32b38c2cf276ae7428028a717359f241fadd7599693352425d18b69442980d91d02e770f1aba0d0eab2e3668893831f787e341a2a3f91452e21670d99dc64c474a745b353767e5360ff40b494a905faa9054b0c80659f0ae163721f0e442a7334205262781d65296b70f297736b16288c32106933b5dca5d4341e926181c8e25e230ea747739a155e2040fb4b71f35e21085183b205032e1b88b756a1a613b1170563fb15c52834a35e4260ad78f55428c561a6a4599477d01ad6d0ae067d6118416c015eb073115396fb82d6e68904ba45427c6705626d35c459188528a9cf0999830ff4487637bc81171ab0220b8884d52555ca60907f42400a59980f85887a463),(5,3,0x942a9f8a35ae0946cda6740a683a577183a86e31029493d0009b2037e3958b4182ab00e177a9df8ec44881a00f78635d3d58964c27b77d88df9561cf0130587718b276bb419ec65203b5b38a62a78eda3a970b186a4b2061a6e214516b82e4c5b005394ab748204a7f9e50f76d911855d45b5671a48024628169d31ad1fd644b408c74cd2622d946d7833b33a5abc6f24a2a8f58884e6da331035779869b2b69394f13f9ae39f1949851952ae7f524a66233974baa17ae911ab310a0156a19329e17579e9a3447a9376eb2828db773ae29045555b50948446f1a615c681c2d818d15c15d60a4326fc61004b37e467a93b36affa7861f4e86ea1820c710907a50b584b1d48d4ef7198791da9c27818ac67ea604300d0830b3472f5766e69e64c34423a00ba6fea02a498da20f27b6c92fd3b359facc50b3b0b0f8c217da4e53281608155fa646e76b03494826c4349af42649143646d415b11c0ef0c547c8a440a31790b37e30095b668af755aa213f311423e6bb0a2abf5fcaac2bd630780a897a8048901998)]) := cp c261_0 (by decide +kernel)
def k262_9 := 0x8963561697354481053295f21e746a18a01304f7004a32f33f02bb72180e7cc29826637e00a1f86951a415e32102a1033867744ad7c54c58fc05b3230063300fd0190d510f3a13c14de7ef80b03f5ad7c34d43220771a353d0de66a4941fd2e61136c40bf2e911b2556176260385b30f78073848ce89f26a1ad5090032f22fe83301e3ac32a4633bf39988713f79f59443b88f2932c629459851b8d42cc3036fb37d90028b53127d6c85e919082188f35a5046402a78ff8d05ca86949e3d21d58f119919386278e6a661a8296d319e07012d2431b055b33b6c245f6fa4c832f1f88092ec64f36820c7593921330da4121b45d774453060e61b4f30bf5a26b62a42d91254555f36b76347a15a16340af0063d18188218314061375942233b25d24c147d3651936642ad8246c761f70b66951e46b69238886f65b25921d23757961a4da6416041898f30812ad83c3e42ea2dd7ce2626c559c5d43ae2d644b5286f274409f6755144c660f02757f73107284b0ef3fb50d39779847274882d4111886305250ee736800
def k262_21 := 0xa683963f7257168323bc0554220d52401f720b63d4b75cf1cd2cf58b3781be8f77844c42c30a07e44ba2268324d61801ba25e4375513190035ad3844cc32f16e1aa4518304ce44f03711f7835215cf4d20bb63214182c2ae51951037833985d1ee4f453735c5c37ea81b6406915541d83fe1726de47c8cb51e52a2f687458906b7ff2167e309558056d1c12401ad5ae0bb0181970554d17ce74a5352c324784b4d95880837f81c41d04f01cf5388c809d40201b6ac2327ea88a17d7fe69d24f1100ae65a01f6a12bf7ce3ed1fd21027a7d74c976889734a2dd1cd8e08b701c83011a8e81003e06dc24f7563a974972e2888d268f6d91013e50285803165f44153fe70747558e64165f5bf5887c28e92460113d342252655362889b14321648039a3e41567e02010d35d35710e21db4bd5f453118c49d34e3213d512908703f67d1c979623b3d267b5068080ca32f39674047d0833dc1d06e265f24755d5844545ee33d57f75f2ed0ac40a1a21fa16755b3c766648603553f18b0124125f81074b83b340708c516
def c262_0 : R (vf 262 2311 2042 12 [(0,0),(0,0),(0,0),(0,3),(1,2),(1,0)] [(29,2,0x1806d91ad3181d04303e61cf38284a3421cd8486fc2d72b88fe76c58b65b1b247f49c5a66810974c28784a42ba82c6380216213a71073ae09381d7fd0f57207b64b685613853327c8005b41506545955eb7583e66d745a7ce8c71f10bb6327f85b88821260321dc1f131174148a1d65a750256447664b4eb8f96365370743bf3d74aa10221c3876310ba1bc2cd0f251768319000b3d24d70077140fa24e22424c7eb3c988e5115a237410d5de86a0455dc60c61f3bf1b770e1ff5616a747858c63f29403d7358974ea5457fc4844481e302086732c1b61c33e981d6115a04da20a5d48104613044841af0837be7816450768a267f6fb7bc51a7486d41581240e614675651f1fe56c3048f70ee7ee2ff7448a64468914e972616b6b86ff82e8aa2ce8455920648d42956fe1f18fb74c1f250326b7ca8e47ab2e51be86a2247ae14316b16608771d14521543b7cd44e66d0900858bd4e98e83d050b5f218f1695e68a946964a0744b428243736741884f83d3608702cc59245475935f3371ba6293b306b0d18c74b8)] [(21,0,k262_21),(9,2,k262_9)]) := cp c261_1 (by decide +kernel)
def c262_1 : R (vl 262 2311 2042 12 [29] [(21,k262_21),(9,k262_9)] [(1,1),(1,0),(0,0),(0,4),(0,0),(1,0)] [(3,2,0x28c59905b2b74f94a589d05473d0f95685106e06c149703d73751907f0c231345116f2ab0df3af6ba10d65964934e4ac0e250a8c54e164188f4b12992d07c203155e4d75100524f33de8c90467845991ac4d27c66391771396706491c03a439c34c2de2880b02bb4cf82e1c21848825544707e117a7ca73a17d2488a88dc8c94857177b28461692298f483b10438b4ee8873178d07002e479f4d566222c4973054cb6c00585027365ef22062d67d2c75e47f91d813136953269722e8eb7a55076987ae4493ee19a5d84398235540a080006b86c6b01e91de8bd5fb4d84973364d80454c85d410435e25323429f88d6e64e81ed3391143596f287f3920cc83f89e67c8948f832859a4db5175955b95e04aa5fb1cd7e00283941887551d981576a7e51c18d67d011171838b8c52790c954f49381f6091dc10f6fc6078c63a727382790565d58d3202800378b18458c512f4380ba27c05700a4e57e805c67a63c8696d04c251e65f21f3204698a61251f03ae7615323a24a81ef0435a442222f18c52b02a3e20d2872)]) := cp c262_0 (by decide +kernel)
def k263_32 := 0x195709e9343e78bcec5624344e4818f0578580a9cee6ff3b5958e5b72b496585ee4a852503013710d67b82d542a5a0c5d502b30fcf4723c8e50b5dec47617ad82f1332b4933b023914e16951bb8b1a5d2433b31f682063a16dcbda0800e54055c2f09b45fa7a3929d5d81c458e403518e18e4ac48482d818e1ebab356d40476df3860ebac3385434fdd9e32692ab35185c27d23da5494da39b2b28ef666ec53517c85939c56c2b5a1982acf5f34c3dd971a916443c6a8ceaf903ddbee03247d16aaad0dc06974475afa15d842f6fbaa26006f1b429386180617e5d3cac83da7d23b49c0c954fca720a9297a6b3c5c24d581db0e3857c17501ee697f9a4a0bdcd6371127cdc266738aa1975396b0f34dace12d297c44112611ca1667cb2eb222730f6c4ac382f521506035f224b100239380cb24551450b74a070cd9290b07638877d504b1d49e60fd1ce9224738d8266fa3f0ef6d678599d149e642d70fbe486e2a833b2c97d854a9520fc22619270f1d193b45d4f154c1348c69e5107eb0f0e0cabc97529fd40da8346ce9a3c5cc7585d8879948025b77802f5d86d3d3b3bf1d74b0c327417385848b5
def c263_0 : R (vf 263 4967 18 13 [(0,0),(0,0),(0,0),(0,0),(0,0)] [(131,4,0x16e27d71991b09e02db96a60a952143334ff9149736f2c52da8ee21050c159056cb14e2897384817cf35a1b94b48b42d337d6bea4788aa783585a22ca3d555abf0d2cd11a666c5250622a76d5b7d4dfaedc99f1adde5c26a24daa5d2544400ad26899a06d499d19c88e86a128d140e39640d1a02a51696202549b848b221639a621c4890a5b0e61d1d4a4c8264a1dc8efc76a854c0f94e06df8f1b600a80bf85411afd0872ff1f80d19fa82a14e72bb47827905071384cbefce6b61b202ae4c00419c3a1c52a1526c115b770128fa14d55ea0992c097ed05ee0b1dc17f5f08f291292371f530b90efac9463cf4c451888d3024d31283ce188e38f22db19601ab5191825145447157d19f49284beb1222be24588630cf810598ac5007e83a17828bf97f1a14ddd0b897b8a0d0663d45d43e95a6c1291983ad86bea656a786cd73e2bc58a9d7a02cbef167ca8a106c592f19238f60ceb67d00c0f80ce186a4395bda9bf81dc40c4744d00874c52220ae24f51ad09463bd8cc8ea0e9f1df16f12552f71041feb134ea475e7bd918c4c0b2b754c9e63c249561da694bc4ac68df93b03e2e239763948dd2e38)] [(32,0,k263_32),(1,0,0)]) := cp c262_1 (by decide +kernel)
def c263_1 : R (vl 263 4967 18 13 [131] [(32,k263_32),(1,0)] [(0,1),(1,0),(0,0),(0,4),(0,0)] [(2,1,0x16fafeb56c1d3402e00e2bdc4a5cdf0358f296d0dac6943f823edd24c8c64b4af63046e07c5b3206b925781da1187452ee0c4827d9727fa4870fbd5d8038580b0c814d1aa02cbe74bb67f6489aea827471822c2294c853457e24a88b5429627f32a905b0de595ac78c58663847a6d5ac516335bb30c642652140c3598c8b7a6803264a3c6f27d334d48945037142e79eca4ed5e4aed4acb315448138c30c9527c63d75b7215835ca9763849e520d9ced2f05cc1d23075bcf3596cb4bb083037581b3ea865e49d55d23b20c64dc8c207f18e71f711a84f1d002d31b59c014365cb7609f21cc23b2049bb5d14f352924c4aa4c2cc346023118d8b812f2a31487d0099443164322c3d20d19d8df882b3e8244a04699338c04ba2986295d64b38c006ae729b16912cc106ee25bc790cd001d3a59e1644f45899f2012e9059849aa53abaa2c30d8a28a1f5388106a11cc9d27c89699029f667d3b7d4543eb63c2685aba46e0f12c789c286d42c46c496849e1843d546fa22c02bcb922585e87bb8579f9cd4873735bc6900da7df0fb1504a1579dc911258d2279b02512d721a237c71e0a8444368ace909f013)]) := cp c263_0 (by decide +kernel)
def k264_3 := 0x12ad86cd20803ba0b33209f18931abd20b0c0d851f4a36053d9320fa6d44843e4624200312662cd7e3696a5f05226fd5526b66433d582534aa37d20468c89dfa2b3e90c5d1a227aaf619a122b36f6c9680b53d3e8e4cd10de1fa6c437a4e8e40e801655415ac057524dc45fa15322f72d23085245d59bc9697405c621d0925412a32752b215ce1822aa42225e05f47c27197bb01c0e9c925a52da7a858b173fe8e49f0ad9ec77a2d299a08121220bb4bb64e44bc0a264c19b9951707eac3c2186e3bd8c17ba481dec953e29cfa8f38f527d1f6aba26394e647eb451d8262414b8a93690c6cf12722de2c12010406513033162ffa2b0683c749a4d51247c6647c2374dc33eac83b8ee4395d8c67a8622d3a9f25ccc5253ff5dc705bc2fb8bcd2ebd5830ba5de1d3d3a14210d9c5422f1157a0aa4a01f12358da311a04987c4b65e9af2732d8e1dbca773b2c30cf08b7d34fd75c866047650ba944c4872898e541212400bc668e2a026caf
def k264_13 := 0x144e8335a5ed59d251c963e67e37af95fcc064e80c3f75e1680866d453e22afd5531f57052208ca55f34654e83421232f956122b02f602ab510ebf213cb5d83a5f5189293d3277663f00e31239d189e6acd9641980c2f839c6b22121c5d4b5c102785426797b53243963abf17c349189cb3d8093060ada779a082c15bb52be02475cf9b30644d09d627cb04d08443616004a28728b2de419fd89ca9976d6d55d458cd0fe72a66c8b44a40a05cf234b4bc20096d29941278bcc60466d78afc3e3948486a40133d11c8205142afa66babaa9907c632f12d74edd7d8c5372348944637ab20c604b1ea004778982595b105b8d1ff2b53e9f009f5948002c98672dd7a632cab3c5742283332daeaef5e44646085e7eed9198a9a8e094e4ec2a2452e886ae14feda07d13ca5f285558b54ab3255581c54007c0fb90024f020fd1074e74aaf554a5b38900460642c5cbfa2d9202e162ae57a0d399d1a46fb1d97ab813b68f1c756868512921c1f
def c264_0 : R (vf 264 1451 332 11 [(0,0),(1,0),(0,0),(0,0),(0,4)] [(263,5,0x13635580a16bdcbd1bf0be074e359ba572c5c805693ac065d47f80c8d8e02e35da2a6a8981a122cc3387944e7f0a83013b847c2cd9f068f053f22261ed50b73b39ab119408132de6185d5002a8de61957d8110cc3bbfa0a46b4029295a1649dc2f25929d941c9741f55e07cad020ef1adc643c65d1f397f33424d5ec0c98a208981566ce68541b8791c3c9812c77b12b07e235315475a488255a854bd13d8648292dcbf4ee50d1ec2ba352b8f62c56ae8061f04b0cecd036bc834e924fc1416082d8cbbe9656b0672c477ea9edb61f876aebc3d93244a6360d0ad582fba6fd1e2763ea01d7069e68e23d92a60b066dac90bf2f007d2d9ecc3da4acc67a66d4233d8fd6807547412e258f8d0690e33df1cbda38f41cbda96372d86d1c819a06a611f330d062b741e994fee48b9079814e49c585695500420923156e0728774b0012bb347a349dbed0983e2d61123d40ab8e420007e0ece5184c5270de7d117740aac0f87ca08d19cdcbe)] [(13,0,k264_13),(3,3,k264_3)]) := cp c263_1 (by decide +kernel)
def c264_1 : R (vl 264 1451 332 11 [263] [(13,k264_13),(3,k264_3)] [(0,0),(0,0),(0,2),(0,0),(0,0),(0,6)] []) := cp c264_0 (by decide +kernel)
def k265_11 := 0x8c509475358397720c199575d32d5b58d7b84d5c3326411317d394a78f0224c86a1f1a0c3499252e45c7582d5488aa1dfa75ac09e51c182525cdc2c12245196491a038dd59ed0c71327059deb76dedc5756d231f6861b6378d9c40744024f7b2c4f75d484810e496328b21a6f18815d46b299b86ce9d6359604887205f573a9db6b8498cce620188305c22ad6358b9c6a544cf775031c76ddcb5050045e8b098291da45f47fcdb082884f2a61f474903a217424ecfa88220ab37da07e3068535064489a036b889e16942094c1850f74a92535db142c77501ed0ab148f0d317613698fc9696c6a366e4b607c00ee215e0fa06d4c9852caccd1620469f50d08905b51fae7cd11c6628dac12eb981d07505eb8ae1d707faa0298080fa268d84a67ab094f201021c72bcd6b3dc8a268ce93dd679df493b04464791a0ee16684d66b88d8730505da2db4cb75939ad67a1494e8b652a153983dc52bdcdd4f918b64c460284038cc98e55a4e4762069264d8aa44d08560259d5e84705b14df4bb26b0068e5bdd80d53486890e59ff057910946dc496302852de55852c85af00b20ce0fd760760738c20143562cd7a2d984160a0052b33c844508d53aa79b89380371b183e987531c307278550c63802d79a
def c265_0 : R (vf 265 9187 1395 14 [(0,0),(0,0),(0,2),(0,0),(0,4),(0,5),(0,0)] [(11,0,0x9528957a5c0883f984448e825e75055b249be0a622fc5fa641db6f6ba422382109d42c08d4b68c88a22a1144f24ee37f1368a01096904b86048105f752b7738e17671917062c185837ad9f1b6125e8b651c9fe6ba4c4375e1a7f2524d351c3ce856e309ef193debd3be107d60e994d6684ac63399c4d69508155f8ce25503d8028d5028103f17e142714e774b9333328d52f208d3f8349cac56065f11366d32e32b14f340840bf3f64bde49c8d9904395cb06f84286ac5fdb39bdd474754bed172e338892487160199702e14e2f79a8fb57c2609a0f5e1cb001cfd980b1c837f29ac472450280dca3de345008d45d1f341970e1a44904668ce0eb055619374408fc727290ba58de1e649117e00f65687751091517a9683893df520ba4fc424c22645cf45780afdf7067b82fe1a58da98139dd4243d92752c8953322c8c45969eec2c10a7946a63113e48aee78754ea79bcf4b79422461d510c95cb109d0c88ddd699db434d7896020481337ee06446d59ecf434840f66391845f9092c20c923c16a184d10e5af27371e34781143a78a0e336ef81ca2d8daa367613592c28bba6bb8e8343f855704c0038741c291295cfd41c4d7518db91ad4cd42d74218160840106b19102c385d166a63a1bed)] [(11,2,k265_11)]) := cp c264_1 (by decide +kernel)
def c265_1 : R (vl 265 9187 1395 14 [11] [(11,k265_11)] [(0,0),(0,0),(0,0),(0,1),(0,0)] [(2,1,0x6b29ee949a452828222be7c4911c16bcfe788e5eea85e8c78121d98e29451fa34858878df8128158cedd640c1cd59bc2ec8d44b6521892b61d2db701219e9832d1f2b700d7ca817e07e7a323b41018d3467c42de5d890122eea2cd3c2816449fd2761109b2727c80dc3a0c0e018fd6c52e556d658713953b8d47786609736da176c24105d665a96a006ad5de7295bc879481b45f4547f8f4d30c74352ef857591b2994f32668d3a489093ae4331b4101690f84b2df740ace0d5775dffb51b8e4729b83be72859c07160abd0cea15b2ce102a6239cfe8c042e906e937d0af8caf1a210865548e5147522af13a802c83e099043e8e7938a193b62f47a38f658a0465927c85983d683cca6382cc8133dedc07282c48d6120b327c24c0455e1d8753e0a1821682d1656839b369cc3535c536a24ce0b1730d2be51952183498ca33d00bee39fe2015931abd0978d626e75e47166cb4345981ab1ac8cfd52a9db32e70d5542107186bbe0164438d3930653ca8b7c08f62bc3b467b435c7360fc40c31c8b030416751519344f88d7954a87d018f212f515625b8529ae20aa598069449d16fa88752d8852d81b423266221e02b69b6728c426e7945c9149152c035948bf5d803cf7a21af12350b4a75de132),(3,2,0x69c0b16356d07d379ce675f8cdf72bd4f1814bcc848c71c0c5974b65122215e3f7d9116d3197d247915f3028478624e37972f4d2f6f5219d5619478328dce814e15605f04e0f0ec8ff45c488bf0ac09db5c340128a789e5616dacc0bb57da035200469896c203f5917865864865ad2b836448a42474f381358cd600e12e55bd8ee555b9c525141de06f8204784b0f495f7572457b0ac47fecc0e155235f0afcbe14f445330071cda80c1b7669aa1da84d807c58d5d7a2b0900c648d3d72c74cb35ee97df11591a45bb58e674f869e8efcdea5629f915f2db9c6e923c327343311759ea14c08a771ab5df66c50d158c8cbb20485d0d13d9c9a87708b1178608b4dcd1d6410dc670038a2466ed6a40939ff968015d932e90fe54d8ee80339b515f29ba7872a18049b85d81ce0a1316ac1e36a8050a7abd0465dfde938e9e1225d84020596d7158b4473f64d02920a546cf2c95e6008417b14dfcd5c7c0db0662e4ca60e9537e88dddc806adb5487c58a17d799d859a9a46739de5441ec2c97141a472ef02d16e246bf07ace7217adde53241e921ad9ff7341e3b358062470c19f395aad857488e14e1f191da53cd37f4784aaa63c62552e81d69343c1f52b683a8059c412810d9a67fa91436c60125)]) := cp c265_0 (by decide +kernel)
def k266_13 := 0x59d7be52f2b9f56a25aa3dd77d7d6a1e0e1459f16d5aaf8b335b4b51a44105d16187f330c20e043491a985efa26b4d518705529607c8cf11257c35a1e8761ee01021ed9d279e427d853710b5a7c9b7093f51d96d5e90f9004735eca4644d9e2efcb450927cc586890442456a2e95cc6c0129f56349031a7376e30d7e560d40fd17a00b35cb76d24b30a0eeb2974e6ae0cc2fb30cfc25e8b55a9b45539010c0fe8e1796d3072b8063a5160dff3b6cca8bbf7b4e5f252a78be70f6b61f38d3a598cbd18a1c4043bcf80e10a5c2b5d1f13b6915229c9fc53ade69f1888c314360318fd3540c15f979bafe3ee027780617fab92952320c2b774551dce2cd27afe86c596101664b25d95946a04a1506a49dd9157e5f89d7a100e5d2393669191a083e0ea6d5ad483e88331336f560dec66201204c30e56ba1ebbe883e2ad1c799fb54b8d2f4b35cbf6acf095d1154e2d2597bdeb824cc4c6ecb12616d9df4ac4923733539736559cab16099ea3ea5c
def k266_14 := 0x4db78b95570d64d50fea5d85b2c75aebf13b21907c2c48cba18ec02a9d3a24486b369d4fa09ec5af43478cfcea445fcc79fe541863a0ef3bed177b593b96d668292138cdbab5d671e43b065e059087ccaba1e21de02ce3aa3c12fce6bb8b9a67c79948e24d4d6dc419809934d34310d525036f329e7a277b0f8177b2f565e1c7a150dcb9a72d95be831abb10c0a76246883091e826388b870a709edd58b8a9e9f6b13256fba7a9b0005e4f391c866e55e2db5c21a0e0763290e4d454798cbd6d86e77997d8084d46737836fc3b8d5d7cbd8f00c090e279bb70aed72fbc39b975bb1276d978a53587a966bb47c3e28715e22bcaf73707e62c1a3d52bf94cb761daf04bdaab32273973fe2eef5f67d9351d62039689bdb03857a296d50705c2bc0586ca5d981b70a39762cd577941b3f187dedfbafd4f0ffb5c9330176367a716e6b404ca889cba33c40cf287e023acb19d31c02dea7052a6fc62dad82e3d1bc042bd61a172426e7a3b34cb08c5
def c266_0 : R (vf 266 1907 458 11 [(0,0),(0,0),(0,2),(1,1),(1,0),(0,5)] [(53,3,0x477586886f16f2927f0caaafe825e99bd3630337c3834a8b932812c2a94810729145c92e9482646151c323884f2f27ae504551fc2069334ee925a8c4013ea4ba01e866dad0f885f3952afa23b6db1e9be7abac2a8a45b93004b3ea2a63368e9d7674f2600166e20e3344996d33cefbb2a69e0f662386d8940e7f62c6427cce5b50b55fb720a7a7d5e41782ad83e5a29b34869b98219d5226e533b7514f7c5a692c498b75cdac19d952eb7014aee8eddf5131633e77500d29360fd075e80089c81ef86d09fb53b1460d3e0464c2614001b0f73391e9c741f8fdb64b85c10f03fd3db71d0afcc138b5da97de4224c6db959614f95430e1b73607726ac2f86e4bb751c37668f6aeb69a709fe8c7a5c628cad5df887c752f3ed607290fad1690b0622a603194354b80a579ea5a9d4e902b2a9a66b112b97935089a6722cecc17683964092b925896c25635f138cf52c1f71bd89d9b1e640275abfa5563c4972890d1ea2850ddced88406d85fcd2c)] [(14,0,k266_14),(13,1,k266_13)]) := cp c265_1 (by decide +kernel)
def c266_1 : R (vl 266 1907 458 11 [53] [(14,k266_14),(13,k266_13)] [(1,1),(2,0),(0,2),(0,0),(0,0),(0,2)] [(5,3,0x73b1fb712971f99561a88e66305793a76dfa64a6c5a2c63915d5610e809ac11ae0599663d313b24d3752959a0e7a28bb112be7a40a40205d849f4f0b686375a827123fed8e17a81dbe75b6f9a9609c2d61b7fe6ed1f5f98d992cf6807980f65547ff13571d88a0e84156d42c9a8e888ca068db0550d28ee73b638c79ab2e32295ad970e65b794fcb7284d0ca5a9e90061d9db98f3b2bc267c098368ac7a9fb449b019205a41e01ee10dbdec4ba9c64ebc35a21ab976a566ff6a4ab67c3cd2d12310a1fd40face472445d3571ebde5d15beace1b2cde67e6e0a68ca9ed1dc80b38fb6338143700bdc842b00e19933a649380aec8799370021b990ee50ecde27bc310780888759fb9c88f15636f11aeaa48f11f2eadcc0a03afcb59f4156e23bbb31c9ba43126b4bd044882dffc617cda8d005c8ab27fbe012d34256b724688e89bc6537e9cf02a204895b5718277ba8fb5f53410c865e232b19ac4335b9b2d08f403c914752e3729bb11b4f5ad)]) := cp c266_0 (by decide +kernel)
def k267_19 := 0x443918c202c95712c625355ac69c682750e5eea4512c9ae3d3c4849e320e9fd488a855218a9d5e3922e749f3a0361035cd1fd0565cc6387c50c4a2f04a0a068ec2181198a570d4be68c394384b2a07912d9eae7a868d0975f19e5d078fb6e54a32049ce03927a084e878fc95ae621fbb984e87298d968218374567f2337c851654c94f8ea17ace5c89052102e319628854b46341999374b8dcab2495518322f8450604168db2a12ef51389a8dc851d9b07f1b0544a235ecb881150a1b9bd12072dcf8ef0408190e40a5083c8a549795ced2fba8aaad41cad340c9613a160d14188c7227ac897c8aa514a668b7829ce2782c1248e4885ab1301137c2caece94cb4084387248785e4226960a84a058e8a40fab908b6332f249361e9d46ce94d0cd3a13751ed28063bbe126ee
def c267_0 : R (vf 267 331 138 9 [(0,0),(1,0),(0,0),(0,3),(0,0),(3,4),(1,0)] [(19,2,0x28c8a3fa19a0c64182d527d4d289ea581584caa8b36866945584bbe865e2f40e84540c97d1c107045d52db662b03d285546462aa1f4e576c48db96202d75ba87e5e858d826ea0923dc29c4611862de7cc1d04693610e093e2913102496c34e1c49658ddb31f8c818fc2320468800321516523b1fbca125711889ff3a5e976562a071de386a6fc2c881581adde0388c97e2916a393957436fab5da9b61a6c24796c9fe2a1a7dad5e541652a9081b911b47a47353b04259a0c295af31fcd95b16718482e0099435404706cde306e4b11554755b2019129753718e3e8c9e07705378b57257233a0f8be4e1bda7499593556a70638cf931a3b0e8aee154a43d0283898005e4a1ba326845cc64ad217844e2f11f2609b41872c2433d1d38ded1d6da7914376d3a42a138b9fc2923)] [(19,0,k267_19)]) := cp c266_1 (by decide +kernel)
def c267_1 : R (vl 267 331 138 9 [19] [(19,k267_19)] [(0,0),(0,1),(0,0),(0,3),(0,0)] [(2,1,0xc2fa4f4b5001b21020e251a0cf21b260919e6a4468c02665b1598a46d81eb881099618a658959cca8711d1216906ec1784c7e931803e648e73896186a6a015ab125f860a01a0db88ed333d94242609d0803d448d8b81ec44650e4b3835cfa886758a80aaef14b5474d51cae050165131180918ec6094f65ece4260b128b0d02f42c29149d95a25ba0b1c054f90755c283a1445cee3b000900550f50c4bded092cc9cf68e3b25882db3b028d8892dbe652f57c9a47e5e97938a306888ba7ac6432a27ed777828427887c0a34417201c4ea27689e89016dad24cfc059ed6c13321454317163a4aa6b46af4c4082ed14a683799926f192113434ff08470ce26941a6332f2e2b878af0004a59093f278a09d29c9d2c78873b1f90509b2a2cc023128c00f2646c2d049fc906c40),(7,4,0x108d14cd14a82222c2cd86f0fb7920120839cc2bf28330bc70208b12a1596d145722184250a520b2c9af2157d2174ff59ab8ecc51095638f17c4b4ac91122386a4d9c1d83349283dd50094308932ed37338ac4b4f9c5468664a39dd2042220b6b70ccb0003960a889f0c6a3bc970d1cbb4705382b15362d7bb94ee5d87b70c48d1fc3896ea1930d6a6d1a3526e9515a3d6c13073ad290b8cc5668a252c24c8d32b3f1246e3b8f4d105079f0c27a75891fe161fa527c577b319893460cb96c03170b9303190929f4ce9693deb46081adde6349100cb195312048595d4b4d4a60c88a6a67124065a1a302a518cb0a82d5ca59c8150319991c4f10105231c31972c06174810372252a703f0fc0c779a9b26085a767e2906b4a4adb6025db44991a31304043b252d4a22b80e016)]) := cp c267_0 (by decide +kernel)
def k268_21 := 0x3c325b2e78a581c72e2734dc7f3564059ba8132a70b85b8e87d26a60180f82454a18306b9dcbbf4373973362d3875aab7a26f34826968d334b487615542b003fb2ae387b6d30017aa43b3f1400daa9d55b369a3c41d87550d4272598d569d4278e76dd8c81d3911779a6661a7f40d158202459f29f2b89064e96c85f435a67e2fe16f3f9723bac3a5371aeeaad1d2aed9f11df74557014a7735cd356663214b4e2df38cb6447050186e80a8bb7093a1a9080ea2e62e2594450629ab75617b952ba780c5872e60a946847b833449a066dcb4f7af1c893b8e305d86a7720511826d796e8f2b771674f21f86de22e8ef20ab73b2811a92e8cd8ff50c84d4769f5a2b85b905a0bb2553f50c3e43a424e1e773913b5a97b71b231fb21bc240fa4f3b97c187d490ab12aeaff50cb883f4a213442ff4e836aaa973855fb245df2dc682a0eb475d339a137776712009b9e53dbbb2783036680bc5c01374199b0b9d71a1dd36d31d499a351210988730a204c79e5db9a54ea5479ba41740965194d8fd2bd1f2001796338ad6b20a7393e016437a4a
def c268_0 : R (vf 268 3019 2529 12 [(0,0),(1,0),(0,0),(1,0),(0,0),(0,3)] [(89,4,0x17fa812d060689c2a51f44e11f38fc083571b2f2c0ac79cf0744e2ad80459472a6356b2b66d7fe2517a92a63e466a7cd6a469e3f469ab2588b0568059b888f28079b03b0f97010062d10e93683166588ea8363c31bc20726e22f23b25266982c9616d25412859374544ae2bda7e08f8cf2bb4d50026571305a977d1297128c020735e4397fe49b94e62975404d8d89046189346a6b260e8b2b0240045e750c9d63142305c485e42855c489b7a8815926213509b4574bb685715e6fd1817070b700293a8f396b5c26188858425e1803109b6f57f1d60b1ab23920549604b00689637158638aa2666f56f33b6944b7204a94d3490e1ab47033acb939bd1c19c6a891c383d08c0a959d2e96863344352aa8097ec5d16d22b7180266b0144ba1f3d27fea739dab9b7319f0a3b25b583ae4b7102379b86e58985f28bacb6489160b5a4427f21d5f4bc39c892d65505e6cf1c727f6925a44df5f719a3a9b2cb7401b76383c69a003280936640acb9cf8702614f7ad708072c7cc484af5b0a7166934e8bbf613083b84afc9a015d6116518ef010)] [(21,0,k268_21),(1,0,0)]) := cp c267_1 (by decide +kernel)
def c268_1 : R (vl 268 3019 2529 12 [89] [(21,k268_21),(1,0)] [(0,1),(0,0),(0,0),(0,4),(0,0),(1,0)] [(3,2,0x6a7b5239479b75b4d743883320810b2993ee32844636784577f4eb21659e5a705e8f167045248f6c67b018033d89c1b4b28189227a9973652c9a6b3d0e70688553a674cb7f77367d6243e9140b1ebb4a0188b87c8a70f9b827f853e84427501e18a6bb702ab71d4bc822b8957b97f45af7d598c1501c0bae75a2a1a72a18a597eb066af10768886b321e5797f438d3037228ae83169425fa293099d30e366c7194d4b0ea1981e6e91584772f1a4f06c7463437b699b5407d271d201b14a602e99ac7e826e9f74168a01847dd4f3a0837253b40233c7b00b05d014c3802ff8529cd044761b737c29bf1d28f601eb89ae7b1d682a0f5654ce49b4c675aa5e3646614055325bf1f463122a0e46da78e0d8a0d7257090208f11d14561ac4313ea30b42152da6237e8887b96343562578c32b45ee3935a178a346235a7782d1d253c66c58306387480b320b76979b204f1ae97a6a3c29e1fd41a8294453cb1d53a5898a59b077f9b673a964d9c709873d60f250b8821d8bc4a185f68b1f72ac89bbbc92e2cca1f2bf881bb71252345a718f702)]) := cp c268_0 (by decide +kernel)
def k269_32 := 0x7d531dae51ba9748188881b7768202018421a33a1571b4290cf0ec99e6064871f9ae50eac4103b8322db0dc12118ca0ab367a137c119bee53c53495e6bb8627682463f63567f6b2713d26b5fa0ac9fc5e2b902ab6830db79e2a276611c1c18e664b5517d81c2c213e3b4f1658bb6fb0067a605e0ef8f306859cbe828a23739d11460c5eba48530375aa5078716ab202b5d359f8f452941043960f12406720f6abbbe4d84d2249247b9053fbd429822a7cd1c286e6923be22e8201029381c8b37b41aeaabc43933a29e3c7bc8053aa080987647c2554c8973b4e28840e46f87d26027ca1cb19960b2129dab836077d76772868f77e29f7369c89b26359a935673e936452ae7897005c0964f0544eb528350900a1264c3f8ba231c71d7829df3839bf3885ecb4f79f5fb23a638b7b84a242ac289451b275889b4a3e02084ffbb20c9a476e564aa5eaee0e460e8e89407f170d4adbfb26b71b8f97f116632d3c7728c3a08e8cf55f66955203d23433d8d726e734ad05cfb9d55e8d53f6592912b05ba732065862cab02050bc2ce67738553f10b
def c269_0 : R (vf 269 3167 539 12 [(0,0),(0,0),(0,0),(0,0),(0,0)] [(67,3,0x29a2768c44b95d7a4f1105fd81c24705fbb222005d1625d6b2cb520011784f78efa219e6aee64e855214202bb2068a3c07d1dcb036fb584c18bb175a50e779c315095a06220fbb4aa1f4ef56d807b60c2a5db1e36f692b6cb3fa2b2175308aa81eb1a5c3810a7a832ba02534c206f68785172cf41682d7bfa9d158a292c3ab6a5f88261365b59d1186082b14b819c98f7de619baf05183f79269c4e97bf208bb2a5e39a11f902c017585963f16f3373b83a2c1068b1499c13474b720654a0479236663a956e917399c3aaa775ad55396c9508268212867fe019250b3b3a7738a0e5f65e9ab232316c64461c8560958d76628607624374d67b13eb4306345e61b998d324bb008f9ba24f55b2230c122e6317978c81bf1fd94bc42c25bf95524059daa2443d8fd1fa4599373c4815b1d35760e7dd60f0ed6dabcf1703f899c409532a657b0a366cc53dc54b0e4c6a3808159056c5b4c2a65c2de19109a2dba80a7653fc0f9f897243b1327c14367028951b14d77ad22a13c40277dbb610d1d961f570c4648e30c6980249c182c7f86635d320c)] [(32,0,k269_32),(1,0,0)]) := cp c268_1 (by decide +kernel)
def c269_1 : R (vl 269 3167 539 12 [67] [(32,k269_32),(1,0)] [(0,1),(0,0),(0,3),(0,0),(0,0)] [(2,1,0x2ef20f78d99f70079a15f76d0d283649d8d6a477e82efaa26e38408da7951adc215294f236094baca91b219031992039317aacb824447e19a2b73a81064b9e68bb649713ad820235b032ec0962491c22a595092f54450868b7b151b05a8f2a440c80fb4dd6e146a35b2891fd58b57eb673001574a62d2757220779c048308b984daa164b0e95952127cb90e9447db5e175477b0a5577ac27623398d32700fb0f27941790b78572ae6791e8c340b586c1eb0773c94fe3f61c081b057b85780aedb1f71128a0e91eb7e661f12dbd86a13198e342938d1c813882930c5b04bb0176243e382701d32c04fb2d9c4c3c61a9aa9fb6337019d034bbf74d932f3b3698a280a016e7c054b131c38bf9100a5590e64c1032143eeb8b12c576aaba7c4e513400d159c508399bea84a0092ea699b654c841511198245997a3e8b946381d8b33b035d97a00f0b32074200425c86ae2008b4408b4d5925064f98508c0aac33c95b3878843e09708ce84f93095a20863b4693cd0949ba9d5487bb92147bfbc534b90b1435a65dd184412bfa327a538c39e0142)]) := cp c269_0 (by decide +kernel)
def k270_17 := 0x10e34e8b6a284285705f4b051b770b9ea7916fa5717a41e805e4059828f6850a3f36f4524775a7ae850616a1c331f3838d512b9827a229e13735623254fa175c04475765ac6fd2953c949e7007127a3b104b28140fb1b553e8ae83d6240d17bb23952b7480fc8452de03008f9c49ee8530abb3e1656e61fd77b770aec5052f946e6339cd8dcaf009f8e04fa68a140a9c5e77ba4014e44f50f941595e5a697d2b299594507807138142e0c89b50ec54f3cb4717f88706be5ef53257b701b442708b8af45444120db2ca0b790f33e353b4126b4702db9cf3ca2114e50b5a65a3e29ca193cf1723154ea94cb280bf474195ab59df0b84412e565544598eaeb5603816ef23477509d99c1906f675480f5090d46494fa09f405889a7010d2b88303c7ac144d63845221a21197791745d7bc70803292e7992c92f186323f3da95baed78e7736442bf50e099028996801a4757b91a2b12b56d929ba5c31c4251d149409e14892c02ba997572897e17014802be6dc0743b33681ec606acf34c34c9b6acb8082738cc1d566e02626a1f957d52772d3638af
def k270_21 := 0x56e03828eadd654895b099a31649d32d417119ba5f6c978328ea490100352d1b2f08b7499542cf6340f04c549346b55173728a8752feae991ba2d745b1d66ea1266e189a3663654677922393f09263c40e0247ad5e9b044a212496c7871135c203d4a37aa6cf3f842108029d39b93221702287f3fd1132a994845b3725d91c55955934ea9d59ad115b0a2366827612498ff1727b95b491149f63a9bb88200434952a6bf67159b8fe9d3a7f50356d35e7c33a68fa7c1a531086a76c144d0855c677d4d158a5cba5e1a85435c02fcaf47043455c9515aab50272830a2169dc10a06359030750d2804550f60bfb3b9572d72462cab07b032580f689586b67ea3c582aa560e52054090197a78739f38e2521e11e18c511d2ff7c776e48e31366558d0be6a152da630e4a6182b9c1a8e96494fa100a93744a462fa8970c6d63785f27289c032aa770acad24db13a0b923088e8d29128012b0a0272d8d416d42f3b2868aea2303af4e93b567c7c43aa6e4b18aec6ea4cfa0b8e4041399120a8e8a59708ef84e95d87b4e86493ccaf520d930742603126
def c270_0 : R (vf 270 2887 1213 12 [(0,0),(0,0),(0,0),(0,0),(0,4),(0,3)] [(269,6,0x4982f66ee27aafe5a38d5a775d558723a4780392b6343a2a1305e72343a07b04063f96712bb5c212f8e700ab1c1c74cd6816bb2f99a473434620863760da314e83cc70720f60ca8803e7932ca8ce8b58851699d241dad758a803adb67338381e2c17c938797b4324d2a739eb011174a562f938c78b9569a51931104a49909f340f9f48d76d944641e12a79d07a74667b37e16d4e88979508d7ade7a487c12c82176099a7310fb8f34fd1f575570513926d5c89d5495a909e122c4f440281026f4e711b8ecb0f1740c9919a331f538154b8de2ae8716226e81dd61c8e04610ca0b1a764de97516a462ab135574c93403c47da8b5966cab36b21aaa8698260ef60093ba5f6e83595f456a3ac08f3dc89d70a05858d0d52b384ea6f28d1ac6bd5bd9be41585cb0a9555cc69e2643c86a8690420243775b2e5a85695812832af61f362a0e1eb5af95f2cc1c28d659b78a11291693201c56145c2b98fd1ed2a6a779d8b0602bb4523d2c73b59908a249a28c4cb62243e4e684335500c0ce11f169783a235e93470601564475697b802669799211bae4)] [(21,0,k270_21),(17,1,k270_17)]) := cp c269_1 (by decide +kernel)
def c270_1 : R (vl 270 2887 1213 12 [269] [(21,k270_21),(17,k270_17)] [(0,0),(1,0),(0,0),(0,0),(0,5)] []) := cp c270_0 (by decide +kernel)
def k271_9 := 0x6d91b17a2e3710627cc972db99beb00b150bce9abf8f48287e5e1878f291706e45948c9c0c4235f89a4b84fe82aa565b74a3941da49e888a25f9f0dba2dbe7ec17a6886b7c819a67650c2d0114a3098a61df168a475870d44defb5631908a2179a78af1528e61746a4241941beb03a53987df26a935726598c4e82ba0f44cf7b9b049d8a0575c63e85ebdec2310c702f0941df0827156be4b0b94c9a4d87d47b907026744432589b242645cc6c15cb1e85db25d1b84403e6f87c81b9b1850d2b465e404c9f99f8c2c09ad971ac8093d2d95d754e99119e7987d2806f5a8f16fe7a322d321a8c58848b081bbe8b4bf64139a06bbc28406542e62405cfcb48e3521360422ca4ab4a08fcac03f36c73a852057ede8db1415b0a80938a689b07563afd93bf0032a5ee9d6aa6c66147a63b4ab0a9520949b22c1986cad82e23591ee759d2c34aaaa40d19343f29afc3d43928a6e
def c271_0 : R (vf 271 797 363 10 [(0,0),(0,0),(0,0),(0,3)] [] [(9,0,k271_9)]) := cp c270_1 (by decide +kernel)
def c271_1 : R (vl 271 797 363 10 [] [(9,k271_9)] [(0,0),(1,0),(0,0),(1,2),(0,0),(0,1),(0,0)] [(2,1,0xb5064bd94325d7d6ef173a6477068b73ac23470621d0a7013bc08ea401bc2fcc87eae45fea34e9b9bd183ba45b580a21aecbb1eed56652c71ad58283345283b8f3650f339e786c81c65840385c1574cf45e8b9a8224a2e89ba30929d219b1b7e4631d9d318490ba250abc587e10718581b1e251aafb8a84439d2b432563b407450f83cdf7024358dc3a2091807806070b8615403daf4181b76b093b1aa1579b394a65af9f9075fc94d2c4cd21231fe829bf92d27505f307a0a5d1b072efb9e3187162a3e8fb235314d4601fd94bd6ea9001f1b1d03606cab009712072e577abc2f200a31a85c8a30f9980d6f6708a5f49eb0c7c167b2a5f8a2da851e55bb05bba2e7398e3840635873945d76cd92a5f080420b585dac168e5c4062b872154c3b1ee650a50601b074f1231d0c20e3a924d9a15636e8ed892e792ed7a41e9a52279655c3cd9b211951aa6aae2766f31c1e13b),(3,2,0xb4453b6efbc031384d16b54aa4ea6c4fc8e79434681c2b0f0e339eb73d629ed3ca72f6b8afb1bdd6721e8b2820ade7d10f16a9201046f349a4f45d267eeb430a624dd1981d003f67fc01e1b710a888cc02c5938cf750a6f29a0d48dd7686e19eb16b7439a6b06b3a7daa442b9c4dad966a15d3149b170e64aac40be8173fc7849deb3024772e32742cf7f99198eccba59a9ae0a3ac6d3f0ecb33067ea13b68ea74039308a2b34ec56c7e0087ba96ec365ea3289470c07526227b2f177828399a9bd17aab2ea718e8bf07eb66149df068c2c9880c9c130c920462fcf422dcf69576346d713e942e8fe68aae211c81a9f6b89ff9f6ba0ae28a2e3ab36dc88c5a5b9723cabac7133bb8cca1c0b0896a49d9d420c19862b6119235455315ea92245628f5b1d69034877ae64946c7bd245bdd2c5feabaa60c0c976192b249a294707d6b5f143edb759f4bc22cafeb3a19db9e5bb),(5,4,0x8f2159b599a9444689574bae9350ff0f2359d8644cc7b930f589ce75a56bad932195fb6ccf547835bb46a986fa0fe56baa4eb9e744865a1fe2e3be817ad93131366b8a3b948a8097d75225101be4301c0bcb49218c6e087af5cd135f1109c3113085aeca4965f75cdd1090d042461e9f140d9885e7031eaf59f19981c905ce2c1dc14b670a5a9d3beeb96d3d3b411a7035bc9dd800316acab9ac2296182151de68ad209cb9778e04eeed99e039b04d2d03666cc6c263ea783f411b00b88eb0eee1dcce2283c7581a49a0d70c536ad473ea87166c7c21a67be2a5ade0b8ece7a67473e38419255e67104d409a69c3a2510d033b8d4346187bb2346a19b0f0248016e5658e9b638c5a142a1f6bb18b42da595def490b0140ab80a57018fa5c80329814605e5450098517b318acb844a0d0ec05cad251ae9c288615932ca5976e613d9d577ae42698f21a16675b910a7875a8c)]) := cp c271_0 (by decide +kernel)
def k272_5 := 0x62119c2e559530a5643485ea7b511a52b17a1217f87635bc3c077118d7956280cf8397123ee3e20ae2f46ac3b81525023e939705f35535310f1d670b7b55a24be25d2b373782d5780686f33061ed8154d771940b1e94740cf8071bf6280b239e1385f65d884711923b2b466672f74a1940c02500c01d744c0d20595be2de5f74807a90586fc7f954154e7945306048250b52704008114853662ff0a70cc01051e30681727372d3be0cd1200b162e7890096d235a0f541c5dc2ff5ab2f300a61c78020a0d81a038d5f963864e7111ac68d4b401d1226f37d376d6e10514bb5d24ae67627900860f63938a6537f434e66335270a01536c51e7546052026db2d36f51564b22102c11f423f64e77c5d70195f13f88471f731e6ae1e37e020830163774253c23d5cd61f1e360c80082b4945d42037ad80d1830775890116ee0bb74e6ea24e20231d38315f0c35580172b939e42b23620465123952730d45c6fc0d559642965d35615164e4686887da4a61e625777b69680e0a408144379a2a47db59f34c82722d51382e6ab59f40f6570a26653fc6171b0821
def k272_19 := 0x7d907b3d569a4387ad7a149413d4eb43f01b7c054b0b55d74936882ef16949d4a849a47675e2816380ec37568671626940937d7033a963d0566bc73e40646b54008146710f53600c35f35e2e10b16735413c43084d252741949f4f362b0662f77de7444877067002be40a37415e1bb2f400706824a7b77560171da0018432980b54772b623b6b717640062772219e24711e6542954bc49e6422690770543272a331d7ce02e7d821978003b3f706730a2e511f0db53767b04b3667bd0d083b40e1965b60df3d359779161c3e419f3402273395331125e00e00870d247075b4580923354933134410cb26a7676603f12fb6711900806694c573b6c37034a30e40e060b7a74cc5c54606e930502b5682583b11f23fe5db60d1e536816074a0ef7dd64873726a4ac01537c26e83c2594a81497836b08464f22d776540c19c7626be0bb8515a584876d6422bf50131f67c81708f00b5a92266766a582913b3385566cd47f24e51b00b7ef65a6ce4f267b2ed6565dd39183877a27743015d16d7190294b720d33b6bd3821a954907237d3d806d6ff4fa6863ba
def c272_0 : R (vf 272 2131 1479 12 [(0,0),(0,0),(0,2),(0,1),(0,0),(0,5)] [(271,6,0x44b2585f85e40c703a0800b61144022464dc2c76ef5d04595550d43994302a15b95553a33bb1552862d281a47173750c26e2d333180906b03d08b42e6b567d25461920b16565c7a56c57f75297540c12766400095da71a4671b13526816653798054153f14b90fa20651553a4965b04883597bd5af3ec7e328e6d275518f7ae22854334954b3142906175e741e3e565050602441980d5dc1846f03763a82bc54f17279a1a433d7047640e00095ad3bc7c41522e31ab1380586595d23ce0052995ea2c46694f107267f7fb00e7053aa32f24d0886c31510a62103d84cc6e52c88515244ac67225275d24526267c64b2904f88150220b12dc73b15f7e26db6ca3636494d284a23365b43a17c0c474805f0991014916693fe3214c81aa7b91f41c625e70c6d65b684b0d95a77ae55b4cb3a43fd0d960568a4143a351605a0cd4f60ee09f84f3da3ea5d171546848c5711bb72b12069075e05309d3cb6357d76a74dc0ab4ce2ea5cd3ff6744f005044607244c7627cd0e109d39b0a367123113a3ce08277b51a66459e02837660b5896147995fb51e148666)] [(19,0,k272_19),(5,3,k272_5)]) := cp c271_1 (by decide +kernel)
def c272_1 : R (vl 272 2131 1479 12 [271] [(19,k272_19),(5,k272_5)] [(0,0),(1,0),(0,0),(0,3),(0,0),(0,6)] []) := cp c272_0 (by decide +kernel)
def k273_17 := 0x264c8c32e9e46e5f37b6b44c8a55a1e1f964b25d0d2189135526c647544ca5b03285fe1d79c88545418cfc1ee0b80e2425748b348f1095a32df3f64242bb020aa2a5667030810768909d9acce51c2a0345603ee5ebb6c859b0617786deeff7732e7b3e0ed9134f88294477059f9b830ee0aceaae6a950a8165139484b6f685202640b15b30693f8690c14c68247d3875461ce162f481ad486dadda5ec7570572700859cd41e9b9fbbee73a84801bb52a8075a93f7b520ba9d971391cb0784916923028f580636bc9ac44c3c36c72ab7111eb251b5a741f1eba1150aa70cbf51706025612e7d03292babb582edec91a114eaaf01724da4000f585186517a9254ba42290fe97541c2b23b3207106a527d693b1b1b98ae3063738459137455c1efc01975daf0aa598e74b63b40ee9f8f4a41250
def c273_0 : R (vf 273 373 64 9 [(0,0),(0,0),(0,0),(0,0),(0,4)] [(17,1,0x365d2c8e9553c08e6a4b1fe38f9a1aadd61117515acc1743543ee91f2c5702b00aca6ca8a95105ee74204d58342f9f859364fc0aceaa62a0cc03a1d9259e7747531af3978034d4d32a4d132c24fc42c33e7e06ada6fa3bb042395bc3e9c342608d02dca31318f43829a63c186106ca34217218401e370542ec6079c568dc1d4ecca3a62b16336f874a69f049b524872a302e4b66b48d198f62438591f609f5bd5015728bac45e3aa9d76f25849dd71637031288f4fa5e5d1259b16e1129bd251c464b1222f59520f6e31e5a254bc0da79a9604f05310af15aa83456d47c49c195a2d452c66e56d8d4243581a206706faf4ea1c62cb1611a1ea4a5e24b11e6233864bf87b186680d7cae7abae4c012a23c53313a49942bd07582e2e46d294e0381b3f0a62795a0940f23e88a5810718cd7b2c)] [(17,0,k273_17)]) := cp c272_1 (by decide +kernel)
def c273_1 : R (vl 273 373 64 9 [17] [(17,k273_17)] [(0,0),(0,0),(0,0),(0,0)] [(2,1,0x683a45e249e1805b069cccdde3e3fa06505d9a46802880e9995c6231ab893021e392b4437e3e15b010c049b92d300e95ad345cc2531c811ad96ab14c22dd43365384e020099a476640534bd0cb54c844e7b73968f55542d1c0ab6158c843f90dc5b2d8452b4c160ae259a4171099d10ed2715c72519e4c87c826fd1424e0a2a0c2cb3a4a655b6f4c2d5ae3388201eec62d8b5db526727db27b794758d700551e2a3f6fc0e4e21ab29a1d1a0f00aac3348a9c7f373d289414b11ad6a0a38832e16b95710e3c3980165fe2f0632d4a7811da55cbc24195034db424840c851aa2a6b03300c68142250203473f932d7470352ae70b4983c92f4b8d3cc32150daad1166081666849404172f2251fd506b979d40842a8aac0d36633a5dcbf8aaadc92794d1a0c341bd487b3873202286aac232be08)]) := cp c273_0 (by decide +kernel)
def k274_13 := 0x91608074d387c0c76b872aef68c9bd90a54b9e8a365b047f5486eab538ee6be87f2ae7b97ea89baf973c0e3b8671b204808b356a215f98d9b62c934d6bbba9146b216a9ce84ea4aca1094ab6ac6bca7905a009976b390eaf732dba6b408231e57424c44883fa8673c789516a1f918e41325283c62d8865068d8b8f867806601222cf62f9805513bc225775d6668692bc8949e786c88a1cf03e20daac98769c0b8b2392e10d26f853b091cb6d2c315df2c24a78f14b20e70cf0a116e2d4b3ec261128f269d14596d0705687040a432b18a3fc4f15cf8ec28a93046b9934106605cd56824c32677956f26733fccd68c8b550cccd236405c3799701633e4bb7306426674d9cd69a15bd14d16326073e5ae85f5f65be87a14968dbd9c1e4869b85f078c27f7b57e02f1b711ba1b722bac2bd3a0c37e16c3aa74a9d2b3aa7a167819b8fbf196acad5026e717cb433ef93f16e8e3a8b0f0070c9b0a85a48ae5c35d4063ca2bf84e85ea63daf9b1ea1d558a99408a522e26f666842166a6b4a7a899a8d97f906ce7a40181151c9caeaa5351b58b5a056750abce97a78e
def k274_21 := 0x8937824517003dbca86ce67c0660a78eb1a366a63e788a877de5eb6a592fa32085cee7a2c1e4c74b936101fbc0384768aeec502557f60a8ca7864bf545c5bea3634ec844ab606be229e7b84a29081eb355278bc94a411919e89c2debbb144cf3494555ab1b2d96eb51cd61f743267d19471d9292362b385b8586cb8c230d795b1dcda115445b1946f52f242c52ca40816284b4096bdeb57cf575b345ae310a59e9e98350cb5f4547574184ae803d3a52a74ea90e90c76ca5a2dc01bcdb936a94800b02b370123bb8d7882764a9b14307bbf83a45b947c9c85cf99038cab4b576ab17a2e9c5f7c275aa66c494403febd7661695425c57cef71c7b927c72b1b5a0a5d57343874786fbbb009253e8aa5154d5b596ce1c8c9354494e824bf085f6986d0055509c7ac3d0f625887974210610e37664555d2e550c1a816703b7ebbbea28955962b0891382f24ca530748396e29f91ea05cc8226422a7e1499c915211ef0c08bd5832039ae782186cd93a12841529455d570a3576e819b916cf1c5624b0e0b0e1846cb415288a0976860c4b33ea56f1599470eb1ef13f
def c274_0 : R (vf 274 3319 3307 12 [(0,0),(1,0),(0,0),(0,0),(0,4)] [] [(13,0,k274_13),(1,0,0)]) := cp c273_1 (by decide +kernel)
def c274_1 : R (vm 274 3319 3307 12 [(13,k274_13),(1,0)] [(1,1),(0,0),(0,3),(0,0),(0,0),(0,6)] [(13,0,0x37141d9f9ae182f33215706e7177a05dba25869641471cce0d48056367ac2b868a5e57497023fa10fca27da35b4ed81fa9467ebb5a477298d16e301124e07027954618ba1bbed255226ac9b3228367d9f6a374132188139ac16089c0885a55ac1fc9931d9a88c256b8af5c49bea551a225f32d1105b02a7943c1725bc15549782c7131a189526b24d34aa0420cca2a5966a9066854c319286784fcac5b3879cae6bd5ee1d83e613ea9f1435d48a56e62d644b22ba38821866ca61e6afd79e6539ae6d92af7b55b2c99cab27d9973d52bf23a7bb8cf9cd4ec151877bce7f83dbc6925e73e17743a73da4a2668170a1aff7d86f8a3d2c7ae70740a8af31679a9ca65e851b40c8846cc8c3af0b9b4cfbe91a9b717556b44d7296ad79a851a1b00f867fbc5c326093469fb6658deca3bddca75cea759d25c61646d50855bbcd905c0c16e14cca285e577e69c56e8ed251a99163618b0d43bc2a52b4710a2c705fe14b9669e56ffcc51718ac8106e5cbf77907f01e85b6cf173c705de503599b34a9836d939a72783adb4ce76d2fe7269a23fd65fabf5c5a62793a8e)] [(21,0,k274_21),(13,6,k274_13),(1,0,0)]) := cp c274_0 (by decide +kernel)
def c274_2 : R (vl 274 3319 3307 12 [13] [(21,k274_21),(13,k274_13),(1,0)] [(1,1),(2,0),(0,3),(1,0),(0,0),(1,0)] [(3,2,0x1cc1ab7b88eaa747cc0e5ccbc6484a2ca23b26f24660167014564149a2899fa229caac772ba83c9dc522b2b75f16a2e8ae97d73705b49e20165414123d5a0e2541f010e9413f571973e8871a8914029c4991fbb8bcf8cc98c93246c64b024bdd4d968b2fb9b282235b0d11f079ca559e11d087d5f31d97ad6f98dd28b3380e18ce6967aaa0f7899462c485d29d5cc4de06a150b0d3a1ae02361d89e458d39651c28f8513a11619ee85a1b62e79a65b3cbf4a9551ba27ee7666700146dd5457d83735bd12e4133d3565c6d3936336a58ab6b31b7c790d46bc43098f8fd671c7e1912213f2bf8c1992f6e667a29ccf159707000977397e1181dfa8b463c2872ec84ad4759ad433a2bf82647452cc3271513b137c1e1fcb6d2a9ca55781fc1ee2ee31e2edae08a798c041c24c200470780704093658000238ee6ee7c73ab7f805324684eac937157156691e6b836583772908108490e71e5e087d0c210a3f11d7c49cf06438be19e6b00ea67261aa2b61c519586a3a40e9239992103dcc7387e5c5c2a213af0b5d4b20c43ad9b3b0b0aacb611f16e2f85fe65650d),(7,4,0x6b6a584029366a4bed3d296b68281b85f0b75df040ab967180aca60614609ce75f4f713a7d9b754688dd1c13d392c913a128b45d244fb2f56607a2a9b6534d5fc34ab87134101b592c47931f082246089bc9b3773281274dcba1c7914926582857ca3c392184a73a0069b6983075f02cc4aeb1619cb1a4cba7896228563203e1066b17c15671cb6101da7ca1696aabd8c85aa6c5a51c7134cdc612825527cf4f1309bd5367b4c614cd756abbf7f37063aec26c773951c69f574e2345a98ed7b3b5415301d519a7853aa4246050114620c7870ebcda4264197cb94636e39f81942880d93008887d9cf4708eb49864e2cca2fb68aa4095569bf3120826c6f1a428d29e305029a3b8503299bd09481e49854aae14cf96aac31a1c3121148fb3b60685e1ca1cbcf3b6e33d7c72611f1416a5590ac0b9602373256d22319b156369311720a11c604a81b15c658f84fe8f07c019eb2a2d152b5f93665dab6f8023985f11ae51c0872440b8b3e0edaa7b325e833a86e9309413896262be7f9ac004860c38867c01f71a7c73391b88e244f99996d4e25145e6b98c9128d)]) := cp c274_1 (by decide +kernel)
def k275_17 := 0x6c38a8448d1feac341842c2806121e8280d9a15463781286f3965160a0982e4834aea596ee734f79d727a600a0b581a2b2c121622bef053d1c55fc124723e820ed8cd31b470cac46b27810ea08e0c1b250e95f89c47b01a18c2f53ec2f5da83502a7302898d74480019abc4028007aa738266e5bd0681c277829c023cc2d0460a558a880859c27dc830aa19e628fa59f1701809a4430fb418d65a40241b08dc353f265c1e155b6e5d2c160ea5e818cbc9e9230f6388962493224c461b0037a2fdb2078492ce54034c57293c778e56c0b1064306424a511219578108d3eb2c51a92c461052d63f1f586805a92890851570fe41c0484727cd2f2c1502e24188a315aba91ba5328e6d9551e46225e00926d69a96d5328f7eee398f041752bf94f90727ac3493ae91604b1f2b9a04237898ae2100501c62e7818c586e3cb6c85313eb3b31cf78d5398478ec87f9a66285a1901bd1e2195ed1a4436cbc15b8b3744051e09d222f15609e26bec5d5804874c718de14b7b8040a8160
def c275_0 : R (vf 275 1061 102 11 [(0,0),(0,0),(0,0),(0,0),(0,4)] [(137,4,0x16f3f02b23b5322013f281cfb1097ca750073ef74c8e93d03e288accc098b4e63745a310614348aa254426b34342f42a61b60d0d20105d0e5a083fab10a30b0144a709e897346234b0a8406c601f788123a8f82387005a4b4538815da820c33f471221cf4b7d16a2f18d8d87f29dd032c70a6684b28863b4eb203bb9816db4688d075c954223932924109194756ab48bdb71574e853d9e55a4aad1104d2185b9660784f821db7ba44feee4b0bfd1b6a64bfa053945e92d3072ce155ff8594da455979b44702a5d219e49a689d4820416bb1323da436f61003e55824dd911f353cd1c0ab95088cbd7105c112a2c8cb0140277cbd322582ab87eadb28a86402ac41a642044a111cb055818b220e421d00cf538bd02b2f1558970a035500490052096464de9ed97b63232cde1b23dcc680a96d1a264e0f926424f74929f751e9ad1abce61a758853834903a0050c01564285628f46c9cd7c2d14ba709cb2093ff0481b80535eee481aa627a1943d8bb3f4d244d0194c89fca7af2)] [(17,0,k275_17),(1,0,0)]) := cp c274_2 (by decide +kernel)
def c275_1 : R (vl 275 1061 102 11 [137] [(17,k275_17),(1,0)] [(0,0),(0,0),(0,0),(0,4),(0,0)] [(2,1,0xa88754e8d97ca1b5202d43933a412918168a8592eb446ad93142c8100870266208a9d949ea58240f65ba29c3707017a8c881b3a4ceb6546bd9162a3df2bf91db008b52561985a922b160761f13b3b275ca5560abd1dc021cc02d5d67f0f01bc55505d2609f67a7f11ea3a3326ecc598b24cd14d9b906ea78d6a3781720b0e82fc4046dd29a0c49478c5db99466da020250364a3da33345f1049b1bf238c504352b53ea1257aa2e48260d1b3af0225a02584f7c85041540e2a612c8a0b200050d7a05f046f41eaadf03ee20f13b326eb04912446d66b1fb1c76625311d2d25bc1ad0f3316fe671dea111849a58224d0368851c2a623a5b80b8123f0269f402f318c64ee9896102b80034e48ad1910baf59a4790e38900042ccd3953d2044b2aa853cebcdf34c050e44cda8d04463da79d25c4d5cdba355beed97cad64244ec46b538187c859bf446e86e0a9ee406bd0e53631720720936b62ea9d7996c0d4edc309414a48fa098e943ac69fab2747067c3581a40a0c0fd0c2)]) := cp c275_0 (by decide +kernel)
def k276_5 := 0x38907fcec492f332f4450a56e5b0282c6d4a0a44b2abb8d7096ccdfc3297487dc1e630f4439b9e8ad00e835e9aa0aa8ef4969cabb912b974037ea09d5bd94c2339d3665ba7707839fd15f6af9d091c19ed79c858f85ea97e30814f223190d0ee331d394c927141e8d7a41db3e9961559228179c6e6e871e72f32a2821b1054e278814cb0e34ab860e3182d57431cd7cfb97ee3f8441193da918f47e3a40e7128d4835d139c256281dd9f65eb4cf36bd4f1e7fc0cf0bb935f18076c5b3b76d18372bcd6bc0e840ccd6d88fcde601cd0f41474aaf9152af472ce8b4bd55ddb330b8ca01fd61e5afb5616d026be1ec045448415cad995412a6816a2912aa7a3c7a388c3c2214fb1570826a5b8b7093a8731f69b3a8ec3c0053062023084c5dea8b0d2981393788f2f247fe6e0304d1bf096b8cc8bc964f61b9e35a22babb2ac687d422860ba7453b96fc9a613ac08803030b29de6e45368af57ddd8b15441959799983ca24d5bbd3888628c4ad84048d4624ca3eb15ecc77e36b9dce0e021f86828279b72858989596002c31685230823a4c8cac6c6765b0138604286d7ba067248283c04fa2c90f8f4d5ae2674e343f10ac80b04b1d3c68cacf488b45dffa695
def k276_25 := 0x6624900a35946dc7de5a8b9a81d2b8db653c558a940ca321c03cd0198e62ef739bae0349401c911f44d28cd60c44b666e41284588c31dc89346e331292b192b798aef0f0326ec658bb20cada0b8f80d91955275ab515a934c19bc0b2f1864e363c2559f39839fc7b3f0c9368699c059a97b56821c3da9e25440400b353254273e7673eecb068cfa6ace9d3fa54493eac30924bf0c700fcabba5a2bfd36f522ace42dc8c54ba474216fd02abcee2c82334ff06043130d15a08ca7908a31f5964f28f9869f66cfd50b471bd32afe0e9c970a0c0af7d080b96e157894dc8ec3523584413ba18bd2c984a9d0a740f7a4b93f3a54731067a2a2e4cc99687371d997ab26b3ab5fa6a022acbb9d0541655c8ff4f2434ed2c4f0350c40125e55d128acd88af3430c984650f697157137b73e16988cbd82c5cd0dcac803a52ae4fc987678265e75c2c349d1710380ad5a7171b3954affb8f8e4833a58c936473a4159959db4fc4e1ac9412507e12785a060924019c74f889c60e096c9eed90c10d2315724d8e4a67dc4653cd9c846c921b04d2c4146d97cb226dd80a650066a888822d3b4d129a206919895f3673a5c002ecdf08eb2ba95b1ef51466ca48f030a46ee25
def c276_0 : R (vf 276 6703 5647 13 [(0,0),(0,0),(0,2),(0,0),(0,0),(0,2)] [(11,0,0x3269d78b3ebf40f165de7de341c8be6be9e023b97eab9edb1ab8d7a1cb740479482759cb7a5a3f98b93501812013cb61c10d11e43c389ba18b8aea6a584399a3c7898d1fd5e1465aaaccfd4ff44e61b01377b200ebbc2cbf76a231042a69b8383435ae2f050c04a439aed7cf840f93418f85580c1ce074e1b6e15e2ca2725cc0dcdcb748fd0c207d6b796f389ae327b728caa8536b5ca82360dcbcc6d18f45d60d70099b83834fd9eea80af1f7ee18d47ac76ec4964fad9adf048c3155379d9a21cb374f00958ea24af2c713fee6e98b01250e609c035a9fa05c53ab0001422f8c6e8d83f15d263727b4e42eafe5a48d5d098f7c8e89455f663ee711b9a5e4c4213b0704d736de50f30644de882e0ffbe5dc3509d64c2f210b2534e4764fb12e760c520e9d956682cfc73d06fa1901609b8017337277acab0224a9e2570a3880e79051118a1da849a71ad0ada780b84e7695d961656b292f1b0163b261a3e23f293f193d2750a54836043be56524e392add0b60d1a4c0bf6b93515e8518b6de60543b688d0f109282f98c1222395143b7ac108dfea9739d12bc3d88794c58ab63000d3a3a27a65a7864e9581fc94d04029eb8011da2314e924125e3d1a303e)] [(25,0,k276_25),(5,3,k276_5)]) := cp c275_1 (by decide +kernel)
def c276_1 : R (vl 276 6703 5647 13 [11] [(25,k276_25),(5,k276_5)] [(0,1),(1,0),(0,0),(0,0),(0,2)] [(5,3,0x5bdddcac493da986335aa26c04836225260005f1adc217152100cea16f8f36547cbc053c39c574d549ac4d1a7c7d270838ee32aabf4ec2b9bb98c101909262230a95ed9f22c412004f23350e77b5e1a4b52986b0b125ee8e24157942155e275c21cc0f30e3497892c4e28ea0f8cbe4c4983849413410cac7615d476591e66ac9b3b656ddce4cadb588624c746d1b8ecc1b0f45327a055cd432b343b031071e59564924df4b8e99c48a21de67e6d11e4e2b89608f31e0421c866dfd43f65d176ea9bc07a8ca952c47c581454b345d4114d35211c7a81728b826cc8355890b4849604026965c492fa1fcf827a1a499bdbe10ec7304e617de8edd71654d47b377176eede3bf48268fc389be143e02f80ad7771dcd718e5380ecc956f48005e00289daa1c9097388f04931103c9418c536fdbcd2d7c1c4d5581bd93335b4df10e3cda0d17d195406b85f19b5562cafe7ba237823a3281a23a8ce239a47038327e35f3e95414e12c3a6491a95c244b0caada5f56a7ba267dafb6ba5028a2ad6316c09bb70e1154715bf755228689a79b91b4977d9b35aac3d0e6461c8e4ab4684a638d51111383e860a496448c3c2a00d96af71c392f8cdb38e5fb6701dfc5e8e13)]) := cp c276_0 (by decide +kernel)
def k277_21 := 0x188885a1bb568807b2ab67f3a7a9c02c57a78b0f72c207b8951929417eb9978f065c6e0eeea888f2c85dece0207446a1623aa865b7cd335f1af91d1e48469924ef61576818fa5de036a308a58a3466d1349a7c29fb88d560c02e164e70bc5e379501a418a55b34fcf1710e80b1f86eec1a8d66ac0f669e0c71d947994600af5c8d3b48c3cba0959d03ab7de98412f1714949aed463027bcdd70667be1b89f0173d1a5708f3865f3a88085f24325035620d3ce087b7c72861925ef2874a75c510945e2c960a6bde1037cf4644c27c5c27f31c332ce2d61f8ae556455fa1325af26e77601b9a814183c2206205656894aec55ae60e54900c01c0cb978ea468f0c78563d9159780c9422d8e2039794b6482696054005d9c8a1763e4b9452b3f2b77f6b827b25646c168a77a0ccf651b30eae19006464c1da895a669965273cb63371809ac40c37840a479ad618a7c165b2a8260def6a843b17143
def c277_0 : R (vf 277 829 549 10 [(0,0),(1,0),(0,0),(0,0),(1,2),(1,0)] [(23,2,0xc55922d263cd2d359005c521446ca24cc6ab66ea502118c01c3846ecd21d2320558707cd8479c2982e04744a1648e18b8db3580f4c8592b85cb92efe0881d22c7a2c6a81bd14082355393e0022d1c31946c91446aba2912a692d2396c11ca867995869577761203974426579ecc6c58ac71c98964dc793077e18d3919691e10b62496291807cc02a8c559563c9b2139d65c3d1b2b08730dd93beeca496da4f0a2c84d75d2929946100f4732e80993410486282ad5101c5128aa4d46094ba0ea12b930d6ed0e55805706d05c4c051d0d1b0957f056a5732b8678679488c6ae27a5a88b265cccd7cc350e56f374cb1ce64964d932cb6726680c83cad49d83aa694312305af33c035b12bb94d91885214dd63fe721302b358d732205485ec93ce347d5f67dc546ca7036887e46c6baf5858ed1749d9cb17014e563ce045e4a4104245d5b00db434650451e4076e73798aa99f67dd41b771da2429)] [(21,0,k277_21),(1,0,0)]) := cp c276_1 (by decide +kernel)
def c277_1 : R (vl 277 829 549 10 [23] [(21,k277_21),(1,0)] [(1,1),(1,0),(0,0),(0,0),(0,1),(0,0)] [(2,1,0x1db51235128866b9f06726714b18258e7376217fee6594534080141b18ae83a098e0850495124b530c18131ac014469d408c1ab69af404488314d1b613c4f4504adc046322302ac09414a7507219b0ba313869d9709cb08af923034080fe62abfce2520d95c486d60c4e79519b37f1724b24a8e799032daddd05c487452408e6a544d0b7d05aaa85d515589e90d427365c98d51a0fa7492b230e596627501d2b2923c697a70bd67331b11da2f97a9a5a232b1bb9637202db5341b40543871af76147c160f2a57366ef4c6c315a1c7b4189b38bc5c624910e8c9eac9fccf75ab61430c58c1b4f2e2225a62c0e24330e270d857e193726e4023e18a990dd9c77a9d38c4a204a8880bb3defb78c128c1ffb791c9651b5047b9f8e2b8e53681ce9df1aa4e3e8f08f5bb2d5e91966484b84347866d42a62c2f0a1372d530d0942d8380398e57baa9f4072bc436143500c2065e18d2c74d4c7221c),(3,2,0x1f91c196e7424ee57d99367092451314957b4d42b0d2e639b4bfedc8b5297a2f24144e0b67099e016bc675027844a9f7891da84e64dd96a6020bb9108ce2c0cc2c9a8f1529f7ce67a6981b020850b31d6b4dc0fb1c46c2fc7657398b39f53158c518c4846a903646066faf5454de5907cc6576522bd6ba91ad42361f11bb9c2c1daf2badf1aa00ac41b88c094d071ad71c9f0481d6e7c256ec54681d92c456b4bd93ec5b2a5643d3de8a687079c712105d25a50b9b07d1843ba190a342be778b76c2ebad56490c22b10ba85ce6171520e1606508b2e5a2bcce6bd09b72a869d117cbc9b0bdee310ba5313dc71a55650528d347f61a27d8a51c759c45bb293bc295f8b2619a1a9548d51650bb588c89e79b7e65190ed2b2f49b96455056c8f372409837f2623b2aa709cc5d2f3526f73a847edea2bd50b785682c82bf2aac64b89086e00f1c61e9f944cbaa939046bdbf0a356287349348fa37)]) := cp c277_0 (by decide +kernel)
def k278_33 := 0x1e74c63b930a62c896729f01ba7d3667a1818e19cdf8380370c462297d068e79692e01c66801e1244e24f00b641770311d588fe5b0128bc9b3851f284cb2482c3425a62cd37b1a58bc3c8499e7a04a415e78624a5a4cb9e93c961630e4e85e5d47749c6e0810012a28c6a708d28127b315705627b541003cdf435a27211347a256158ad5fdbb6f1091b25b35940a091b1fc2885cbc0a16e319334ae117e89006c9b3dc67645284ae4d9916288df43bc86794344419c6c45d9c4f6592531055b24e020e67e02c75545793866b615e241843788fb1756a329077a5053e5ee388db2a6531d41b11d0b54a72509ab2925b7519f658488b8d5771e77953b33e842165b3c092705b0135d3700eb6d9921a14c05e357917a6c1e80c8a76f9ce2341d1556d37c6e91ddd468ad41c0e44063868fd38a5621cce115e55f4720d67f3149a401e11a07e64e272e0de80045678d017a3d589ae7610e3edbd29a48
def c278_0 : R (vf 278 647 630 10 [(0,0),(0,0),(0,0),(0,0),(0,0),(0,5)] [(277,6,0xee035ec5bc643662b02d2489151918053613c921519b400671d1285bc8d53487d1a4c05a924f879e655e5d08a4f086210299e50844f4f8f339c26539196667808ccc1dd655342265cce7ed1e9b6306fc4e77e71895124e5159bc320c55b7a152308d74e236299d282a79231b33ee6e8167c87116a067d70db831ce87b81999c9226a308440b34c699adad10928924060ec61064d20d0e8999e8455e818ce794923725ae38dba5a5b09fc054bc16924df94e624014a6c5994209a59a1736461480130f8d3169c99605e3924d188f097cb3292501ba8561a563ae5c0764966a6515dae4aca576e522d0882a4007450689da596a57428211dc4e5bdd48fd566a1909863f3cce5225d51c878549f537c860b99272e1d71e49784e708d2b9d4520f99188c531a65d6587d57e1f5d99430dd055e41315637d82c24503300f9699385fa857b25e8206e7be1e1e80e7f81f520d54140f361da1523044666)] [(33,0,k278_33),(1,0,0)]) := cp c277_1 (by decide +kernel)
def c278_1 : R (vl 278 647 630 10 [277] [(33,k278_33),(1,0)] [(0,1),(0,0),(0,3),(0,0),(0,0),(0,6)] []) := cp c278_0 (by decide +kernel)
def k279_33 := 0x2684c65eb6a183dd74497a03d959a196dd2d5d325cf4ce635e6d6382ed9636cd48b104df37102808450c9a9cc9d64441a87cfcc2e4148f945922c100144c193b66b6f1022c8846097f153988b7b07bbf454db0051119215f9422ac12d11a70d752ab249420cc298f599f5de7b111cc03c050621ae616f5080bc295391d852275ac852918554b9c3544207b51cc74c5121a5f3d2f213584e2ecca1acbe62b51e002a634cc9c664bf46fa1b0cdb011b87a9c6d2d3f855f202e36240893512931129c60c107cca1efb39765e6b458987626c0847a157f80c81587e915025ca5c03ef29adade34d4f38bd63e73d4022d92297aa624c04b80167483aecb3a11533d1d79efcc510ce0f29dd04d13c882c02319270a5c60ba6b31c0042e2f341e221802cf3f43819e4c3b8812abc8dd79e5593999d1a38ced8dd588640249193b193aaaebbfb846adaeae1924dba2d1bfb74c90f5cbec611dabca8f8b86f225802056fd1d0d3f01d886ddc5323f5ee0b10ac52eb885063be68bb00a0c4f42b2ca398
def c279_0 : R (vf 279 1619 693 11 [(0,0),(0,0),(0,0),(0,0),(0,0),(0,5)] [(139,5,0x16f5747822e19e08c3966bf1abd862243532afc0bf3f93c3e6bd56cd9444364f2c4e1e10b04ee1f4be61a76baff900c3e76678e5051e0b4cbb020f40e13d84a8f77b4870c044ccfccf34263622e5187c332c05aa26867f05ed9e3d5243ce00bb455b6b914a8c299055bf8ec93755cf980faf36a6020be5129fb0a1e06c4221ce80294682e7c339b935e2e546aa51620ef5fea2f6b14dbb617c8ed43d8981d3845e8f9356ef07713c84a86e5cdcd96e7dc352e45be7006f384c4477c5eb6808924eee94b974be4fc9ed026afca44618aa5e97e25b2f0e2c082d83af3b63161259ed0444b3741a5c4261870e98fc4359867468dcbabc31190cf2c8b312d04a88da8e073e5cb7230f3d320cc865d1163792b7463fe9b4b4315190871e72bcfe71a1836dec2d080f63c10cad2b469c0c59b8b5a57d78a680c49ed850a319203e10e8cb699a0d59349bf830123231436f5728ba193c7d680302a19c98e4128926a60bcb2b3122cc12721eda6c784e9ddd6477cd649f4676e0eafa50a0f3edfc8ba)] [(33,0,k279_33),(1,0,0)]) := cp c278_1 (by decide +kernel)
def c279_1 : R (vl 279 1619 693 11 [139] [(33,k279_33),(1,0)] [(0,1),(0,0),(0,3),(0,0),(0,5),(0,0)] [(2,1,0x1de09509022c62b2260e29802049a7ad247fcec190c7eedbd603096ed4dbd63f8d4262725bc9a5d4bc86f16faf3af671484e6763c99d58f25dc32333c8de5b00ad5a2c53d10f64c1d3cdf2c6ccdeb45470d3e43f1c29ea5a1b1999bbf7ce6dcfa01f901dbd5b2af2d9098e464388e9fba314905812471bb48bac39436fd3ac3754e9c9698c7aee406a661d4b7222a0996b7e73cb2091ad88bf2c70c857bd6bc89c956abe2780e21cb68c91bbcf933d5a4340bb2f72116d300b4f492daca6286bb2c637d2b121259cee5001b84b9d9a1466af72d45f85c18ac5d865244efb4650408c28439830c3a4535b412a7054ca48ba5fe1718954851cdf85b18a9d27f6515f4fb503a86a9881d402b87fa81658b3bc788502898933d040f5dd3990b49fc2afba449de08e662361c3a2ea72b401859db1674783ecd5ad71e1f91508aaf140a5864372528484b1f2e5ea4521413748941778dcf54d3c9ec629548bbdd8454e4f0c4d0b292414ba1858da5289bd3808be299622e52317f4bdc197d12b621)]) := cp c279_0 (by decide +kernel)
def k280_13 := 0x4529c670c01a54e596e23f0e0bc080460752b99d0c6154d74c7e044f391cfb7125115982785dd548002c5cd3268b928b0050a66289e695933ce89250f33fc15010c10e9eb05c2b184d71d5ef2c82f7540a2762c6ed7095c203369d57ce30ed4b5955798a3c2e91867e845b95e086995e66b4967f47127319ce46e80800cf639bc6c8df0b873485fe816803942b50618785de17e132aa0355c32998f416cb9a18eb01d92a64fa6c6600a5d395cf54a81e5d403784e81798a09c114500f4c44e1e14b3567935a192ed993cc5d8e5d79f1ad7d02a2ee759c09d5c5e905ccf400987fe038a067715f674a691324b7bc8576ce3090cf86dd27d27b20dba628ae7a5b6656632114e13d8b748003d83075d6b2027787a5f4cea71652c2e5063cc816cc97a1c60781b4124689954271e0b9ed713e570340da7e61470e338ccb545ccb6396e56895020e5356055ce5a2f19071cdc30d588f99a8ce54a96704185f
def k280_14 := 0x29218d28a50fe9902f0308b3ddd92793d4de39691021e1da5303c41a712b6898640aaa84f93169339d0a61e232e4c9096f69132a5d83178cea3a0c3dded82a6b5163a4feaca718940da77d9766ae3502c75530d836ddd5b6aca71f84a29373579a70723a9bc442a4398de8726f5dc9a9ee217b1550faa019a296d5040fa39a30831dd976820f1de7d424ea22e387fa99815bb0b8da2259099c1095cd1a727daa22e2aa7044a8356a1361e9e415b201ea29643d4c084a2aac360958e9a72960e0202d9116d7114c6b06744e521fcd1350e524a3ca5564894558094f8d19a595387ce6752c2f941798d13e8ac3c74500a44e1310017ec921017d888533ee4b1dd7e13a5542eb24e96d8c0a24646213c47232383a209560bd05531951248222193614005688ad38301cf46c3f680de08d1f04c24052437b1a54c4f945e1b42ea28e9f35a8d30a419a64cd9c5e2abd535c6274880f07c2727ccf49e5d8d5fe
def c280_0 : R (vf 280 691 94 10 [(0,0),(0,0),(0,0),(0,3),(0,2),(0,5)] [(31,2,0x1663da0209c598dd062289ea4dcca1e28771a409e1583025aa94e6b0b3168ad5a4150de259e4334a9342e1592ed2f4cd965c4e87d28857c9c0843017db03ca47239c885d26844491c1f8a3e26644f01a22e7b67e098b70a2ac79294369882c1998f9622387402d19344b12a035805e79aa6b4f9211e9054ca091d1e472d62865207f21c8091107a499deab7412a4fe7d3f4e70a1d5625e995a0f03c8a731369c8152fd91881d78a45315a855c5bb6015a2219a8d14655151249576ed436adec8bd1487cd246500270d2660532693fa95b28486d480eb7464689e044103d7a103210720ba4f3999f166031ddae798757f0e4309308ecbe8bc1e25d4e47dd54d2770899329ca56f12ba6518369e16e6667ea08079512fdc07fa986404947007899df106838e0e050dfe89e3b518013098974243aaa657265c862579e4016352a368475e1ca741e9705853b9c3a2969866387354363c604316f4dd7b639a8)] [(14,0,k280_14),(13,1,k280_13)]) := cp c279_1 (by decide +kernel)
def c280_1 : R (vl 280 691 94 10 [31] [(14,k280_14),(13,k280_13)] [(1,1),(1,0),(0,0),(0,4),(0,0),(1,0)] [(3,2,0x100139e3751f4ab07f345f618eae9b2af536521d4955f25e314d316dc960a778f9af3c5344c5bca762118e23208bda38ec129e49cca5a05578b59e6e5c01ed3c8854249a8c3019e41cdf7c9f93a47e2bc78aaab13de7a960c6a101e928433f4a064cea269555e5d80058a080759ad8f034fa112766401e930e8499ec6290405a0f07c1e85df272d9c23a4d924ff09148780bf3b5561b965a203b8017383c939327b82a624b5626dd05050036b1df6b4e7730896195f331716cc8422c91848610a4bf75e881dd3c701f752e435901b3c0849a0df6e4976c5d34faac7809f3a0fa3a84e9ae2d290c4742024f0c20fcda749ca1d80c8fa11250477e0127ac7a5218ca4401004c337ea4a7cce432772ec15764d47101e2489e119c01026e8d15d288094b9343edc0258666a1f26762d3ba92538759c83f90c434d02013212a21c80aa2256c78650c16ee1ca25c3501fd9f0f22197b921f55c6489e8dd58c0a)]) := cp c280_0 (by decide +kernel)
def k281_4 := 0x5a34f4b5992c654c871bbd06a3d45b1a7ef16cece9d53c7661f85a9a5d37d1f4d2806a60ac38d5012718f5f3332bbd76ae87f884bbd2cc6756675e7c5414542abbd5f707e40b6c96a5da24ca5762448e6008d713e0898a30f275bd74ac18d9b1ec44a046201ecff4e0475905e0374540f72e48a26bab6b3065aa4b00db577f05702f3493c7644c90c1249887de0d793c99171aa087454f9b043980763ab17ecdf2655cd5e93bf5869e35b3799b0e460b1bf29cc142d5026a82f4377c8d6b19134e3da9cb54b06e5be688a1ef201adc8658514167f949977d94249af6c88ce544e173346570e5493d3c0e561017cfc12be961b6a54d85838d6dfc2e68b686752221551e628d6d2f32ed500cf37e840682cf4c6719efa3ba68b42d606231419aa02606b84f63edae1bc15b1eb71bf6f9cd1886d4f3f787f598832a16
def k281_20 := 0x31912d47b6ccacde151a4755e5907d6f291943b3d30ff17484b206e11a5c5070c10a18ca98602ec21a1b45ce18750ccdc3f47168015b6f56ea93f1e64f6e66af0f2dcce1a1569f8f5a8dca146233f04a8c7c9c32ecfceb627f72c13a051990aaf1889943978d967809552d642a22383161cda43f3a4aa340b1865835c0cdcd61a7054db34cfebc633bcc62609840064990c5459b4e06a2902c4c869cdd02fd02602393e95a49d14e71b2ba2a192fbcec2e737f87dd93f7293e2c539dc0172a46f095926d13993a6e0cfaa961c5596c588cf471254988f7772dd1c0b5e44041810d4b8f35465e8caa5e200a17c41b27cdbd4d1ce76d4524aa9c9c915362b61bc1310b60385ad13e0bd8c396f37aaa9147f7e1a7a17aec415420a3b5095ed682fb3a650810b6d3cd550d6b17d250799bd2068527c00955f715a144ef
def c281_0 : R (vf 281 467 456 9 [(0,0),(0,0)] [] [(4,0,k281_4)]) := cp c280_1 (by decide +kernel)
def c281_1 : R (vm 281 467 456 9 [(4,k281_4)] [(0,0),(0,0),(0,2),(0,2),(0,0)] [(5,0,0x9018a782b5cafacd78b940ecd0cd515610117e0fa9a5acc8d593cb448d0876d7a2df40d5540ed1a3ec70dcd8afbbade4e7d61701bc6e6d15d3960d89764d7598d3491b8659fa117f6a8cb88ff4d74ab39f0b03ae8e9e2d2645b8d220266565de5b1a55c950898238626c6797632396f46271f9e5892d2687163613872669e6ad73193b8013419b6ded0663aa31474ec2709c36edb9598056a792b62e31201ebe31c7ae0745cced213f84324c1cf1a930bbce5cb165d9f27cde963450cd479b6563be8f4a17652b14c9959de2c05ed0a796c7d7ec448c58b063f48beee336befd910ac0c309e3f71e5267dde6d5b860e7143aa70fc23277979269f4e98d216e252cc2240094d15897a2e5ec4a575f521b2fc173d315365210b0a6b288fa2e28927fd9a34a5d6edd8c56df1b99b1330e7a38a771d07380416c5d1d5d)] [(20,2,k281_20)]) := cp c281_0 (by decide +kernel)
def c281_2 : R (vl 281 467 456 9 [5] [(20,k281_20)] [(0,0),(0,1),(0,0),(0,3),(0,0)] [(2,1,0x6957868030c4261715c21d9a091a25e59fbc01ac3444a38a6a0b6641f0744ea2f4c2ccd54fcaee584b2357743fc917c5191134761f8eb309b885471b5e4d734cb0726653c6531250cbb4856717c3458ee18f8d4bb955f5255bb0e80fb14740b2e98e161252dac1d923a39a3103daec5c5446789c5a6502ab72b76a6e4301b2410617c3951d188938e666f0e461a1e952001a9ce3bd4e5a4aedc766c4f88c348adf09623161862b59b0d5106753fa2ef67dbd185781c414fcf62236aeb819878542ba5afca2707d30c787c50617375a9d6d6d28fc53c0c3471cec4d24aa5c787356bc09a0587a1dfa8efe9ac24e69795b41eecbb1d24120507a8200e4105c6d326d35bdd344e3566fea673d13456f3858c8662346ad56b528479f75e53cbb3938308710aef553e4b12b723693f29b667ce621c23d977d047bb9cc67),(7,4,0xdcebc0320e111ccc061995e2cd35baa531aa0de7d202261a584e02bec655b4c69e59ffd180b7118f6615f4cfa382ef0545005cc1fd260b0db22a9dd8e7029743bac8f7a29293026d64c996207c12df6a7c263414f577b4f982c783d729dd28d169ad898858d21c35bbfec904e327c735e0d8db8e6c9bd3a2523b0d1b05811c3124e47596a52c5a1287f2d3ae3e1203be761ae90377adfc852003b606229e6db35ce848a9f9bd10c9007322a93d0a793c768c8434d045c1cdd7c44e7a642fa45ba975271409827ac033709ce155fbbb21259848e3e1a420a57b95cb8dc8ce273e21393f03a440bac0e91c7881783b83d3c6495624c2ae532d68b8cfb17ec894cc3e143ab32eae46d85a032859492c374d86705608715e1e37a260f9cdbdf6321004a1595b8711c64b9cdfd4de5ab2e32696d6426b26c1ca98db8768)]) := cp c281_1 (by decide +kernel)
def k282_9 := 0x893b4789b7b41271fd0990b4a99968a4eb0f93389f6b2429cbfefd965914de2915e83070fa33d19e46478daa4e71874d90ea78ac3da3a911a7560548c47db29c36989998f7f34e3166bed19efad2822d162daf656973012a2af31a672dea143b82334b2f422b5faa0c3ac32a8b87d88b839d523694947440a0c25aa46c746190ba2c5034aa732f47b2ab18361553f6f4e0baccc4e50aa10dae1f51cc6dabd83d50cc1f21e7594547f1b8a4e93b3e074b8772f20d287dd01274f0b8d85cdc950322f957e0ec94fa4ce6acef51253a67604f67c115b648ed2f3c2abed80ec3b86dc2a7200bd4a05a3692a5225fb25f22d8b5ee613d7caad1ef468e21903763069ec87488b0b667b5eab18c399bbd3755ab009a26eb9aba0229d11ce6f1e7d0d63712680600b6c7047a0c878340a3d7239d945ca7d3bcdb17bc2a208529
def k282_17 := 0x1a338988f5e0fd9ce455ae67c94a6a2614660187e6db9879bbd2fce7662de5a735a1d5a6c92ae51bd628c16d1074aea361ecb10612f4c05d0647d22a8aee48ef56ab11ad0a49b425489199144fd34459681f6fb0b16d5349ea9a14189474a4f792f26f0706c4ca32052aa1bd12271626d42b0d5677915f44427146a8702b4402c034d8a82de232af74e3a0e4f114464f78cc1f4c1940f54424dbb28229f6b4189d719e753004550065dd534dc8880b082c6b5336d48aa065ab4504a086b66a044190a75255baa9200bdf4fa80326691848551a0c6582110125acab0b2ddd04b8d6c4b3558dcb0510e5b2759115e244867c80118852841a985c140df835093cd225a2adfa19567d6781a94ab10af9554c35e5904c73351316ac06a3277bc4af0786501534727151fdb584483c506d26b8ba1004222da965c7d086cecd
def c282_0 : R (vf 282 431 125 9 [(0,0),(0,0),(0,0),(0,3),(0,1)] [(281,5,0x2614d65e5a6c3cf92c5b8d2558c1327e6d9a2860d9818d7309fea72d96e5a3823848512a60c539a5d1a6c941123799927207d2b5d25474cf2f19674b49e07e052f3f08626763e1a912d2672c68bb3be0d8b20f33c7907adbd09b165319b4ed8b92a886a85b638762305a6df99cd612ab10d30b43582f45b22e053810ae0e3175362309a9be96278d1598e056e5551494198f0c15515b6977474b4c43648edcd509d0f7c65666f15b42eea132182d183465a4b86fa3ad4a53f68aae58d8b011b34cea0c3d99c0b9ccc22a83498086aab818c645a6cb4a84a41714308924ec5bbd491b9bb1c2841784b2f26e10bb47cdd796a495990859cd062cc36b320d520d1529ac3de340ef7850a1f2326b068a98d008aa90c612765ad350cd1875a8a006dae20cd3c595dbdaad3306a2931b808318bb155b5f529f80a91151fec6)] [(17,0,k282_17),(9,1,k282_9)]) := cp c281_2 (by decide +kernel)
def c282_1 : R (vl 282 431 125 9 [281] [(17,k282_17),(9,k282_9)] [(0,0),(0,0),(0,0),(0,0),(0,5)] []) := cp c282_0 (by decide +kernel)
def k283_10 := 0x3e23f18a4917e0538a8168e0e4f83d13105754872dd6c6462a01d13a7537448386f61a6d5546c55b0045f63cdb4b4cb841b79083501d9920a7f7e5ee8f832650e40ddf756a7a1ed900a4063a1e877d0d898026d63a219b97820171d2aa2d2a76ce783e2e0e1f15aa9f6f5c75e0ac1fdd34bceca58dd11c416fa582942800cce69e771b8bb50c453ce7fa2c4a61d7803a6b695fe6566a60cee70cc6568cb8c5905d5218f128314039722686c779ee95054da9345c34571a558993de09b9450da4d3743464cc517dc39ca0234199a816993a6e2503a800cc29d7f505b78e8354e1e2425ec4011226d2002d7836669000635ee656829a1f90c1620c4c5e6014c71b13e11dc151638031e7808205d4de87e3c8781c5bcd3869cb280ce9da540a092905d048152469146b0f686da40110c6d4be8422f3e256421a920e166da4576c3b42e7a8e9215a9279ea4596a2090a312b5ae670840da65219e308c39878131b4e7
def k283_47 := 0x91cbe4126728826606791705975a418aa0a68e61959a9984ada5e218fcdf9a827a41005ea91809f18d10279a1b97e6e99db8190aa111da908cb81e628a90214d68980b41655da24643d61e77c5f2e19e7c872064cc8b9709292962e6f3f23b0386b2ee2d21c159962a30020a5cab7566629e54000ea610012423e141e9892929b5a51d071251f448dc20a59f6cc155fe42880bf149f1431d98a835744a12956b3727e5506f02cb5784826f52e3de2a4fcdb51c0d63995269a615a6326dd48020e1d9562e1bb6366d8d0fc3645a6964f3d442775c677e047a28b54a5e9f027928251d531405ca07d0e41a57995f54b8397a80b2813507e055021d604763986d84c653a56159d3d1290d21d439e16b774987210c599049f5070a0de654a765e5d7023f7b8b4114f9361737368d509054797ea25f34117a6a47757a222e146365576b04f6786a8721a0de9a81cd2935ad00c8e52d512b5bd33a1c77cc3834b6950c3
def c283_0 : R (vf 283 673 145 10 [(0,0),(1,0),(0,0),(1,2),(0,0)] [(47,2,0x2d4835040196cf946dab1c1875c18d7ba3b25a7159414161286ac0e6ccfaa6d12281c90fcde72411a086e5c8695fe387d4ea652a067e765dd27901779766c2c58b7b9b82401a67c571c1b237a30689b76c1ef04e821dd633e1e8798df4109436c051dde3779546e141a054733d3b6a1ca7163d751258ecd960dcd58065001246d4d99a06d3887b960656505463e54125a77093065c0500d1f1d4509c03b1393f1fd8b7b9785398a39557998ce0416d01918225e56b912788fc3da6c331ea6b44f47a5c2fe122be9a44578445e80a034164b65d86f08a297a16a5942c442745b8a3472012556450dc89cd0466dcb9461e2f86f03ddb25c9919dc505d894088137c630f9d94324ba11ce099f441d7541d484353733dbd72104710e29c62c7e8785297436681a4a4126cbe201a83e1723b939150678542b129d78ec67a649f22d437acfb7752a605e03c9f50a5f96dd300e0ce75540675199fa464391633d7b47652)] [(10,0,k283_10),(1,0,0)]) := cp c282_1 (by decide +kernel)
def c283_1 : R (vm 283 673 145 10 [(10,k283_10),(1,0)] [(0,1),(0,0),(0,3),(0,0),(0,5)] [] [(47,0,k283_47),(10,5,k283_10),(1,0,0)]) := cp c283_0 (by decide +kernel)
def c283_2 : R (vl 283 673 145 10 [47] [(47,k283_47),(10,k283_10),(1,0)] [(0,0),(0,1),(0,0)] [(2,1,0x2ad5f2b9ff5652b1ee5625a133c5de1457960a8948ea05b9768c5bd4e8bca067223ce69a9c424c7e9a80e341a11e8722504479a2e5c9d840915658e2a508b00d05a193a1f07c074f16762d6755561caa9d2094656b8ed4e2e062a140883d517fa4a628d01e9d46f1296dd9a9a1e711865909dc672785c80ca26319f2538c458689359a64c598055f15625dc0749ec4c063490e2875819ca029104276158995340fe42965b52f896111f9a0c8a45c8d55c813e43c53cd88dd4d7294187d910c6740cd2f6edcb3aa2f0aa84a141e8e4023021840c542e57f47c4e34484035243d07601c1077894751473a5e4204b17aceb069bd7062198df54d58c5e1687b55a971c26e8783454583cb86d8228750b85276901413da804252ea7a5c3b2011d149961355ae61705c018d501d85c165d91b8e90f9dd7413c1f6977521b0ccc773c735466f181395513a4c598248f62ce7651e0c5e8a17e680a180769e6d1fd7627650),(3,2,0x567730c836967f780269b5ab9092e71d2e905567ac92258665717c5b5d119d81300ab895df6ce778e1572f4121927021cf87b68a499965c93424478035e97697f1b9861f89f40c5d3fe490a8170ce470764e0d4cc42de0248964de2c179af37e236f2361b5c847d07785e2401aa84020236649b4108e56c705597029ba790000e144f22ca10ce3581f3f0372b9ed1d51d61dce32dbb92d868fa515b8ba3a4200ae7d4b5f02c9b53321521547595419e078230d61fd483d081875881199c344e9485ab39cc6531758ca71551f1a09d64f662046916569f8ea9c34d883ac2e566304611d5a0081149b875ee0ea7d3563f620c20353328c424559e2de040a2063569b3a491690131015c158816080b039b71c9835f5d11f0f9544488d90d7da7e9c5ea7965c774c3a584d8e9f91058f3d1f8761f51dcea9212b864aa788f239639175cd6262c0405e7045d318dd4585e340c31611578d0d3109e548c3730635c65a)]) := cp c283_1 (by decide +kernel)
def k284_3 := 0x31c17db3b6681422e63a909448a8b81acb5e4885f51fcad0b2b47969f56fc1c5a47b318d2f16e8ad643b3c2a3e7ef00c871b4a7793644a26314f56254345599bf0ef2030209981c21287f57f16067498ee5d43b351a4dc1afc044002fa82a32908869236f8601d877aa9e3a94c81f554d08369767b23a20f633396a5775cb2c494a8a4db97644fb2f2ca854510736337c2e43a5d16b6b25196a3b3d6578b247583c276b45a73889037429553009a7c2468948c516ca82e9fd308b9141038eadf0b16c332ea982e18bf4218272b32451688952a42b67100a17049d89649cc790654871436431793c118716b05ad0bda897bf74cc4d78519e2f1a95107a8802631157038100a014a5810bb9ca84733afb78143c99f1c9189400277537c3542357f99618b42406d898b6b0d85b82ea14f62910c20867320d201bef0398181170be9087276da4a2531a63bcd0cda3206a31eb384f61620b2b5a4aec0392ea771f1b46a7b81831c00b72607dab073e85013cc00c2882a5fd0798ad6390c9c468096c577759f2a758390f0f9407be754c836b3a7272d63a66980e026d46110a431c3412450068894856f6fa
def k284_40 := 0x36b0f0c038c91c17c5075ae7309af012a4787c861a6aa259945ba5bb16bd0b332a98638516f1f96e1c41131bfd1c54acaa193817ec2897097148b388020a728622fd8926650d7ae88af3e379d54c6476ff88777cb79bac31c83512a3cf9db39166e87fa60bad2bfabc38d3bd3f837520a4d668e20f31e67f0963eea0d58bb7d038827500b0d27c7345827839c2b96284c014cbb394a87b88afaa066c63ac2c0ee23c87741a94239d19b4c9946c3c8b00d6adf3f25d5865a452490ca07670d766753a941de3943d31594a410851a18a53591ec593a18fd1ce6f83cb5525b92d41be43e89868b47860d0b85148882268489074fd4eb869bd3962a0a3250fd97dafb1ef34115a76f9e999139e9c44152d978c8ffb7b835b895b17098017bd5c17bc49351888cbf38654b01dd5474d489702b7d77ff88f53f06633793743630e6160fc91b1d8b05603baf12faed67a4ce5f39626ec14f9105d16c0c381792885b1a324959cd08eaeb42d99a2ad26dba176c4695b312599574a50d7823ae4045b95ef2605e67833aa7f2619abe9070c021110ea7e9024ab9b5030bc90574e913f47d9913028055fa1cbc57
def c284_0 : R (vf 284 3163 3134 12 [(0,0),(1,0),(0,1),(0,0),(0,0),(0,0)] [(283,6,0x7b4727338931b8908e02d87330f6ffc316c9470c117645a6a3f03228837ca25c552b37b62bb90134cbf6a387c3214bb34837f67138d2274b7eb247451a3a67384a2a9dd569b718f94fcc4a33a6d82a19cb63c5410f1c4d037c044df6f8260807624191852c219652719661729bf6a00569d082a892aed8c62adc570a03c9b2a28879f3094621e85747a39b67f91b5744a6ba5e618c585bc5dbbaaa95045a6502d41b9cf76a44b14d7db1dd3408c89261c84129ce0ae4929dbbc81e00fa8f91d88a0912bba78eada4ea7759e66b05540cf64a08373bc351454eb6a11786244294274027cd29d299749a39a363e45b347dae09d603c85269e4cf8033068692fe6147af416154504bf414e2fa36c9e124017868b9908da1619bc24f843b429765fc7f311f22a2c81374bfb1bb7e6e793038272711b397429ba90bf89d26aa3aad9aa82ee3a5558a7e2683994586eb1ad66f72a9d2c0f1769711ed74506b10c49a3029fb9a80a41fb070b80307c3e9ea9790a716fb4e71706baa9ab6b654e056b4f78541bd4273fd79d29e81217e91d5069dd523c469b37bf660ab87019835f1c4311f3af10261f014a40)] [(40,0,k284_40),(3,4,k284_3)]) := cp c283_2 (by decide +kernel)
def c284_1 : R (vl 284 3163 3134 12 [283] [(40,k284_40),(3,k284_3)] [(0,0),(1,0),(0,0),(0,4),(0,4)] []) := cp c284_0 (by decide +kernel)
def k285_33 := 0x2043708b7f0864093e211f2c3371ab7b450a88e22c2c31b4c97b0372f8a0945716082ad5d8c96648b024c0c61ef18921d1c989f7583069010aa420c5aa1119e01a1b6946501ca8804d05d0c5cbd71f8bef2114fa21f3a7c508a808358b20c9f28713a8c42a1fcf814cc1791e96fe92fa36492a47700dbbaf52faa410a044d851e5352342988922f4805da025d20cd41ff1a68b2222159d253c7244d60f12a6134c0b462f421589cc6d4b0a98549cc527bf84dc280c080e10b682bac42318b0512986674bfbb8c7fac40850bdb53d27bf6bd84d038ad2400191a1d0b00c8519d71d4656d76f05301c81844353461d7c42a4401035f6c54c74c1010e00d251c2a49d9065d436daee99ea26301d918449cda467d15b43f2e157c62368194fec0781c206722df6b93fca0b491d524c0bd054b07119a0d0c8a74d344ba800ee0e706cb4999e4b70872b4f5fc46867562080c4836571531518babd43650e349383f26883f10fc08e85131d951de3105883841872fec275b35d356ca778d291c0b449b1e71c297a29d835c43541f6f1444bbe68bfc9ce2509eecef60ac83e9e393584f97061320a78d4a2ffbac61469ef2319405530a623c3bd7051a6033c185a02268bf057ae5971f0ec4e534e8f00c2a
def c285_0 : R (vf 285 4421 2045 13 [(0,0),(0,0),(0,0),(0,0),(0,0),(0,5)] [(71,4,0x3079151ab68b584e0cd5f1aa441961b78c4a6895a19181e824d47420a10cfe93513e28e60107516c49c41299115117157e042ed352a3908f24d175bd1199f6a6f471bb3b0cc2c2c286b52a1e46e36050de4ea21365f7ae0db7c6c8330ad5cc443ac21629b463236a2fa06d92d0aeb2cebcd07becb64599bf4f2831c6ccb5e8966c6442c86b1c30b8878b904c2425170141e08b4ce0a1e429d191ec803c12d5c2fc28478d031de3877d2d61b0dbdcd193b1331cac4a0874405dc656e3d092b16591c0855bd959196a0db06525f1270fa95a092300dc4242040c9ce4687e1972e6149aa692501698ca449586bae253ae14e2868234018f701c48cccc2e9958760c346e218b26b105d3580dd390ba3583e1fa84a2ff9276b5a65f3e8caae7bf486a24d90acf32f44334d603d15bc12ddf528cd47099e61b46cf6e41f88e3cf3e246bdece38f825d7380d4a22410db13b54b0b3a5acc1a8a481680dc04001cae6e625108cf9c1021a6bb214c4c574b285c140ee1756d44f41ec93800e1ff999cafe815c305414aa24dca1e8e0470f5b50ce84680bb1568438bd04768970021ff04e747580d993eaa57df8d884b6ef5489209a21b05d30c3a65ec60392c01879fcedb55ba1e1955207881aa26066ad4c)] [(33,0,k285_33),(1,0,0)]) := cp c284_1 (by decide +kernel)
def c285_1 : R (vl 285 4421 2045 13 [71] [(33,k285_33),(1,0)] [(1,1),(1,0),(0,0),(0,4),(0,0),(0,0)] [(2,1,0x8528becf30eb4795bd9d082156763227ce1c71f2cd117ceb0198149a57dcbad0f19a959149671e1f7c1b903023c83a97d9ae6c381f2021874484e5f538322540bf5e087514ca5ce16424009866e434e98e4acc8230c61b6215e1a9855a368c7c42f1e03ff019a1cc62fae85218a3364d8401d5658e49708cc20a8a0134256527e6ba2fa0fe8d261ad02783387c83165aa08a0e42a5011c3e6d3fc9194f62ad1e8b05845eb3a4f4eeda77d3aba060aa0593b054a842d131a92dd30c0854f92c04b1ee1b74d16c4f6ad7700d86f9996144341817d2a4f5c51e429dd125b36a0015dcad00e7c421edd00ee42bd97b9996d0946eb90d7a6cf286ca19c3f247671486d589cc3862b88a9f648fc67c17316c430a37d14b200056a81f1e916b4d035daa52d732d57877a31d64c71c6e62ea8e42c6f537b5340a2a6076211fca5c49c46280750e460f600b65c4481f74d928612687c27318724a68ee42b02a69d066d20e12f6192295e62c3fdd832fa76f729f954d0d4597b33d4250c2570b57d5ce20513f04b9ae4adc81c1be928e8e63c8ae58058bc22093701ceb1341e89c9a08e087316b8f5a0e26567cc1450fa5ad4debc16286d513f026f923c32f03b8d70b1091c07d8b512a80eb3ce2a34513072)]) := cp c285_0 (by decide +kernel)
def k286_6 := 0xea1d5a5b920f3df719cb42848341e2b17ff7d5745f51d860e8d8c02c75489b891d71e687b6e44040c29caac1b5c834c59771c805f3c5ec0a285e39fc1655f6a83a9777da0921460641db81463d129d2896e247b1cea2278af1c480145739ac3b2ce94aa554c5c9c315c189207b144db7425c9b845c81405dca9b1e7a77550b9bc078c27d8b0b219e34859b1eda2e9ab70a2572c273745492d40dad571e84931a6ec6b5024eeea060a0c26bd24e62806ed52f095b4c75dcc515fa3528a6be64ae2de83c6b28d652eea46e97cd21f267cd5b5daa74afe556c2c401141aa8a7d3f4c74e3d560360603a5abb8eba4dcec61695c58ca50a6583487d6740b9e1cb62876f0c8d2cdb902449403108d73cb8a0698642bd6db537fb05264c363c8f4c272be3777f4a84230282abe675556409f1a0652c9b4d9a7f7cca53664441a273a11226b5d83239b72f183166e4025dc08e7e5cd3e73d7883c8e696367ad4d0515ca2cad2a40c
def k286_19 := 0xb0b990251fa91b5f63d42b551d6f0cad8003cfb0dc8b756fcfea02baa28a3d2521d68419ac30248d78c2169bcf303ecb6c46299649859ff70a7313aac7fb210c304d6d50c2dcb7a04f7ff87c8f343d6d81cb53947805ea6572a1360afa70e2eae629bbd596c9306da02dc91f1dc9dcb47805ecf1c7561312d602c1be8c674f7771d273217a7205ca599b9589919e06e20567e48d1d32e16acf8c10269268b04662c8f9de4eb96e0b416965b021e26daa8f1440c787019b309399397addb0fcb6e86509f3ab427568f1fdf924409e0c8144c2cdb84d3e64d7b095de75a1e9b581e339156b4b92c5983952f05065022bc4861f6f3d4296b20c80627459f547c9d62b665304c8144201a316cb172c68d673139acbfc04f546814e02049bdbf71aabac5bb455532f71f951886a6f39153c7c8ea02783a807226db1a0b4126d33528503b6a7422d150a7bbb18faacdf27831af45a1ed4ec0a555098b9af5e6eb2f6e8736e554
def c286_0 : R (vf 286 907 889 10 [(0,0),(1,0),(0,0)] [] [(6,0,k286_6),(1,0,0)]) := cp c285_1 (by decide +kernel)
def c286_1 : R (vm 286 907 889 10 [(6,k286_6),(1,0)] [(0,1),(0,0),(0,3),(3,3),(3,0)] [(19,2,0x1a98772e1d22308f7ec657f0b732d7c6153eee8fe40249d74592c38c6e89e3c06e703959b539d81ba499057426c47c661904de913012d0543db71d734536d05026b623816ec13461de432d9be7b1bd92a8d952e0b568b2c0ef378b9265ee27dd34c232db8f29b4f1528b3e074c63475be1929b2ab0ae5465051cb48d436184cec66a02610c507a53ba540eb5d655241db5a4080b58c09847869a4ea97a49c6cc1af0b2d8d8a271580a3390a4451318a26d7968ab0b60fa0034f329f8204e538d9d5ca2ac3c529ab642dc79fc13d9455405029f0157840d50a1a0575cf1721c3ab2d46bb006df36fa0c3ed3e10b0a952f06a29edd0733136d97a186d3252e7c32a1b2b497a4e6ed3cd133e247891d47b94a074632003b4d9a7047febe6847934f1c24282016d81194c8475b1772133a78a1a40c2cd05580e810b91a67e4db130ca45b8316379028365c5519239dbf4ceb2c802a7c9d9921d7b3ec6b3f7b2d331ada86cb90c)] [(19,0,k286_19),(6,5,k286_6),(1,0,0)]) := cp c286_0 (by decide +kernel)
def c286_2 : R (vl 286 907 889 10 [19] [(19,k286_19),(6,k286_6),(1,0)] [(0,0),(1,0),(0,1),(0,0),(1,0)] [(3,2,0x324bac85345733062a33aaf1c688048136df333f0303f1f2162320c185788d091163a1f7e18c4daa6c6caf0b09e305801bdbabf16b06c60df17315b732e3990a6daa931a415bcc5a17289a12b0a924389010b04f4f14a70097a415211c7ec84fb3f51dd1c504e655e0a63bd8d103cd1d010b4f8a5b6f7351e0ce22cddaf7581840249b4899dd8fa41895b9d9af1d31836bcd1c1383c24ae461fd37d888ece237d027d5858a48f285e49f87ea5e823bc424ce7cde2988350a61b1c5f111c28863b5ef62f8999506704d14dd213c85c1537256a6cbc1e4b9e3b219356df85a1ae428898ada03170a26d4233650c510f0639c403c9e74117b9e4693dba5e2f55466a87f6ee0eba8b2aeaf1cc7da3cca1e4540ce77a43b4e88798f61e33b6dc5260ea49bc8c5bb7d55d671eabd3832c2591415ae808568805f820693afb0c45aff3a1ed4d5fc04961c6c662d95f24f0f6f149825cd9b35d8e01b1eb692d11334091024cbb181d),(5,3,0xd47c55595a460f389ba128646571baa6c362aadcd9c0ae43d730c4a9364b0f95b4589f572873c752e57f732abc1980b17120318c6313b2d5a1412436404eb147055656f7b62e924e89bbe4bbdd30a549472a77a586825b1f7d5cbf75ad4a6787485798f5d0e25760937f31737865b616246bc27b0cc28c2f7b2799b8c2642d1fb0910d959ac21502bb822dea2f67dc49304c161503eb6d51ca00d31b4f0f9baaa385dfcdcccc7491443ea5856bb675324c8bd260477b577c1c7506d02b3856d055002e828a6eb94f2f3199e55270ab5846bd7492dd155349b804c1c19c22996a94026cad10c6eb0c260d3c4c39e39949332bac67be54b887190cff903273e2b9a6f1e2041ab42f563a655e80b60a6862406da36de09ff92a7592afe336bc16a370cef2d52cc76d965a5d27ba62dd9adc899b3435ba30ecbed3c9545fd9ae7dfdc0ae3378118e1796d4b0e8d8199e222d985b68cae244681c8d7489a978127d560478a480)]) := cp c286_1 (by decide +kernel)
def k287_9 := 0x2015cebae184d19d6f24502bfa8fb633d4461141f97e0ae7b9b117c34a87d0601c681a2f806aa987382309476aecf9e64801f000380d83c5f0a740e15aa541c00d903e4405695057df87f1a509c09a650eac33b684c2122068ca10fcb1f4c32cfd77338ebd006f0a04224fb4576ab9fe16d8b0e7df2512d90ad539318c6c553bfcff74c23c2e9669f5b151f5f1d6ddbce2aba90894e2d7d2c4d13a700df8b43c173799f361830383d1bc498279018a0d5c7c663bd13d7974247cf9ea614016b4d377592ec802eb03595970c7634eb48df4d0115fb64d330d59c709b07e923fa267972cc79b8c08dfcbdec11603fc0d6658cdd4b38c003d65e896e0ae1d0bb306a31f155271a5dcd1e4ef021db5b3e09041e2d5b8bf3322d3967210b6fddd75d1f55a4d6bdd2a6a312e60cb8bc460cd538b88795a2eaf72ec563264d200d1da6df7b1
def k287_26 := 0x5aa3598759676c7e37080d55b45cf34e3e985f075cf282c4d9416e4c93d03230fb4772e5e53f8ef0b2a926748e86d4aa145495a55f758e44ee676248fef0805fada9cf99789b23c43a6bde7398390dc3460576ec66a87dc74b1d324ebe842251f91c26720d65083a43455ca652c002374d717ab67b20dc796853b321b9f4000b00b2b3a67c0bf454e366910045669587945897f1342b81f2f1a88f9ef38adbe47710cab73c4bf0c9b9ff2bbba8e62aad3a381ac28e9e0a1d5a77aad48e73b8d31daa232ca08fbaad143ba68b60d8eb6d37609c61dcbad626d8cd50afa19a011ee1e10ee783937dd6671d56558c18f06adbcc3a4386be4e245ddc6341b80ac283a627edb4401d6b1e8598170ba0ccac237061f6fae3ee656705ebd024534d658a7604086a1c5c6742f12e0b066a3ba516c80cc091853a0d179d7c6302a90bacb4aed
def c287_0 : R (vf 287 479 392 9 [(0,0),(0,0),(0,0),(0,3)] [] [(9,0,k287_9),(1,0,0)]) := cp c286_2 (by decide +kernel)
def c287_1 : R (vm 287 479 392 9 [(9,k287_9),(1,0)] [(1,1),(1,0),(0,0),(1,2),(0,0)] [(11,0,0x7cb13794b608b99de510b9e3924151946da8f83c81d4fafb5b3c85ee27dbb63795473f312d7d398cb4711a66fd1903053bc3644c651aac4dac02ca58c67ba0929204e3b0ab2b003b99a4c6b405d57a76af285602a48b2b3bcab62115c03f1401102ac4eb420bab17c075b08b9321aa287a662201728c327e460787647a66df68a340f2584591473ea151e9e50b2c3a1d28baa95f0c17be53f4c6029df170809be8f985bc2fdcd642e8536a44f03aeb0c9accfbeee0f19bbb9acd040b1cffd0dc6d54768565588c7da30c707bde92cc33cc239d68c4698c4ef27fc827ab71b9cd3a8eb8e868ce8d1738af4a4686a729c88851e2cb6ea2e5f49ccc7211995878dc4099fb0304bf0b3331c4ec31159f91aedfde0a228ed89e4885050b94a7c18bc386e03664924c88be3558eebd4b9340a3e6201b678a4645d8cd5d47483422028cfca),(13,2,0x3bc94c8e96f63e65ae36f15386297618c837b4a4fa0ed6dbb4d070ea5af6188ab018626b944f545ec2e964aaebf091e25029443e02baf97d87a753ba2e5e578d0b72272f504150c176e90a9988568c1c06590ab4d46bb4d9295e594ff1af41d9c16ad7c5b7d73c87941dce9030280629371cb06413b96a67f6f191c0ea1dc54076b260132170018e9ca2e5a0d4138f8f26f402028b1fd1eab567b774b05b21b64001c53a95e6a1a2360f1bc43c0d4c3b154859633b3ac8e200f2929c3cd4a8920d5ca2f6a4ef84ea42c651566d158c63588ac5649a0bacdf53173a7e601e2a46df214eb2958ee0a6a4f3dc728155fa37a150bd54a2515e0080d7e45246595509a813399bd9b2b7519c087fc75d01a14491426bba1b87ec46205b4d1293d5742894985151a62694bec4e73cc08d833415dba32c550d286152b66fc6cfbaf369789193)] [(26,0,k287_26),(9,5,k287_9),(1,0,0)]) := cp c287_0 (by decide +kernel)
def c287_2 : R (vl 287 479 392 9 [11,13] [(26,k287_26),(9,k287_9),(1,0)] [(0,1),(0,0),(0,4),(0,0),(0,6),(0,0)] [(2,1,0x22549653d8015be4d7679a212af06a12894a5878c83ee0fcff19bbdf5dd928346e128f07dd677344d28e53a6895b056cb09459907a68c38ec371627aa6d4179e0e381a9f9a52da09e0e990690e660fba8da39450e8db97c9b12bad00b693969d476b73c278b70b4ee1c46b612ebd5734d71cc9678551207cf536c20c68e1c56764f9c40f7198c788c3ba4626eca06b659a2a988a829230819deb38f4b83f6b28bce6b07bb6e56d62f4420085a3f72447b7ba0459f49a4dbd8d09930c585a4566a9ca7c1fbbc686e1dc767e4ce9cdf1263ad47ec818a568652c71b28c0c67add39e66f5585f70699e92b238d476add3004a3a29d5a908f1259f97e46fb933f6d2944910ef762fcb74574f2253e2e15a1235b901550347c5cf89deeb9e5081d56922f02239eeee0886daddd7020f711cc23e21f0db2eec0ce53ba34edaac78337ca17f)]) := cp c287_1 (by decide +kernel)
def k288_20 := 0x11013646fa7f9c59d986962ab1e92858e8e4ed08dd4b6859aac08ca308d540873019802c1b869c320524e78502db755c855400282b51174c5f2151476763c8dafd426ef90005c896aaf2e4321a096a44cdece382a152687bc83008a20d26c231c142e0007697a238558000ea840e0cc5a5ac16a1b9e74ee0b83ba6566e2d86229154c85bc08f0918a2c16062e2f37432a2adb9134b2bca6a0d3b4617781f7b80504b6b2440b39276bea4bf446681dd63a666738960179836cd902ff43dfe88f10bac30cbfcc2aba214be6bdb4e020cae0ca15b6755adc79d5f1253172c7721172030681fc6537e47ab512b13e60076ae3f76eb09d7e65a6dba5ac1b6d623c4341ea9f235774ef89fca126c1702df36b634afd9e7c5f2c7c109a07039bc5554f7228ec9e761d55257197526b3d1b2256e62b2ee7c35a957046396b51b6a3651fb32054bf4cd00c189a33a65f74e8331166814a6ebc0cfb9a66cf862f5f820aca911f2be8ca26d7e507dc4014d8f3a451c8511dff6f2338e1f8442ecc67fde8e7f4549ead6583a64c31ea10e
def c288_0 : R (vf 288 1801 1580 11 [(0,0),(1,0),(0,0),(0,3),(0,2),(0,0)] [(41,2,0xf746b17dbeae81d704faa265d89b9b3070b48695c2688e64a6c35aee4b079ad61d3e4ab6d816155e3b1393997eef0befbbf9a9d525423f80b62e7b27f62ab6134614c16d4bd059088a94b2fdb417db79c738e0609d45ba7193061c711d27de584590302cc3da22cd6ff9e5edb170c1b806b274a4f0432a42eac921fd357ec24f7613700f8f4b719438d7fa40d5f1493a2b764dde43c43d202d515ac5a6df0381f9382303017fa7e15c81d7a9751383f9bec48ad323b7eb604702678ac45eafaa74075a8e6b1456f4d30ebef06b26cf36079e5ede75ca6925db463b1f8de6ae21a2b8c90f3461580c727a1c69e6697969c73e5635094e4e112dc1e05cff8aa88c1c1004c490c14dafa65363d77c21e7164002eba7da63636387d4971941442ba2d0c60f33a62e4a224c372bee200ece80d661ddd6114608877939f0ee4bb94c544d18ec7080a18ca1530a87b40d49c0678cb562ac233fe99e55dacd8278d723169ae14241cee516f2438ad42b9f4e4da578a094aaf1768cf6fd8738453e9fa7ec325f618397b30305f35f9)] [(20,0,k288_20),(1,0,0)]) := cp c287_2 (by decide +kernel)
def c288_1 : R (vl 288 1801 1580 11 [41] [(20,k288_20),(1,0)] [(0,1),(1,0),(0,0),(1,0),(0,0),(0,3)] [(7,4,0x8f0518204cc38ca130039955f256fdb69b16e1c8c092765e88e037ee653765691955a118b44107d8cb39ed576e8da8a57947f67fa90793a825f31fbb356f66298a0c9a20956c7b254644d66a3d9dd0c1e401da75a1e9c33d2dd4428abb11d80f9627c89bceb17b68375f4a3fc05a13a3c82310c83a3331499b064118485143d4e4ab5a83684881833cf413442a519e52d268e54cb66f81d80c33656b1105c5d65081badbd92d4d181bdb025eec8ab54721c09707a324bf5d6ad1ce9a2e4e86a487a57f3698c9b6ade8c094695929556ceb8bb18999ac43cf1debea55a81fe9e051550a1e0983f9b0a47c165cb3448c31937199943a64ad55eb2a53a382ebafc586174dee448f5dd4c74ffb6e96764f3406036a354a0ab79303cf1637e7fd0bce819775ae81b523e5219541a4360684e128ec244336651a5757c7cacc5a652430514498b363e0b9efbb484c4b34dc5329d4fcc564ee8d0cf5c23ecc7587ceb4300d455b2e282309c3c7230b357170d55f061af5b2f53e6666bb96c0e08864bc08e21a90cc318f949d73664)]) := cp c288_0 (by decide +kernel)
def k289_12 := 0x5876af146ff126b13bab57e179d4a95a122d6cdaf82829089f154fcde47c45dd15446203146854bb7ed5938d100394eb0e7c644adbe3213c9a0330560abc960d1f71d08cd31c8d0a71ad2b6d4d25273803aaa68d61222815a3611c05dff469129250714f578352974c168c9daa081fb00d0099fe4fdb991cccd42a5a1ee04dd06b359d160e61e722996094b7389704bb74ee5ad893eceb6a5dc932147357010a2b1faba015ced3075091175857c1dcb677e712f536b8d0c4defdbd129095fbc4dddaafb902ce40db5eabbe589f2a1fc45b225d9cf0db5ca81e3bd4e421d3b4e2b63cd8e4e54a125c7a9c9f02626ac497f0cf961b71bfc8c52c619114ba8794a67700b6ca080c163220cf0e456d149150314a1f3da4aa439ff8086626c4594945136a83748f3670b6a9be86c2788708564cc83d4735f5bc3ebf02f9b3ca6c3a769d121f159eff5fddce46bcc4e12ad8fead3433ce3ce693acf8c909442d7c5e3e0a8fb2ce08b391389c0102773751bf843e0e86841db016a50c93f7e7766cd1ae24b9d57563735b36b08c4820
def c289_0 : R (vf 289 1933 1223 11 [(0,0),(1,0),(0,0),(0,0)] [] [(12,0,k289_12)]) := cp c288_1 (by decide +kernel)
def c289_1 : R (vl 289 1933 1223 11 [] [(12,k289_12)] [(0,0),(0,0),(0,0),(0,1),(0,0)] [(2,1,0x5be358c9788b65a71f10d5af6914430a1a9531ee1a15948990c43264cc5f5e21e6758dc07bd7f1ff339648e03fba657a72dce5060cadafb97cf0486d8079534360412577eec1ef20433b0539d83f07eb36a77475786ce5c3c2fcb37a73a5186ea6429a0b6b8d66e8d5295b7ade2a2e44ae0ea1a29bada467500e5c0d68b11bc0e31b0b0f0154a964bf97019d9f4e19b3c51dc3cac2b4bab5abb6bb2666c80096983f26edbdb3cf30c087c7dd3c5e28436224424ddf2e920a34f322bd6c16548185997e258c9946c26d1f83b1e1b9d180112fc20aa009f5515d38b149a53b56bc49c7450e90e46e762c35224fe9e78be7297c03a22820a5c7473f8bdacd45104f8865a64d293bbc5ed3548849114069cb05410f5cb80d36969bceeb6dc53ece01be6a8dc8624db458bf1476de3080fe9560aa86e716293dedeea2ce4d131c578caff336d25a7d16c0ce59075a8c0eabb7bb0591701e044709bcb66e8dba9e9820ca2bfcaae69c1d1cf349242cc2248f305dec2d5d9bb666bba7270ad60304aa923843b3d934264dff4caf62b0),(3,2,0x46fc4603172db3ae1188a02f4cc900e7b51a121210605208e129ebd82faab207449d40374cf035ff7d6fc8dc6daf4a575d2636be9daea7b299464464494451b66b1e8f0bfec3836ef795f30afec7c4d76906c8e2c7ad05d536f3a30b4ffa1bbd8cde67136aa31870cc0eb5f9b2776bb77a910453c814ad449da783672a5457a3d0f063c93e14e9fb1ba0181c24f100d50b651748f2a94b69101be1a21c5db208a633a4eaf9977cc8a1135c5921aa9efa7cac40372ce01c14003277d855d33c7317321ee057227701119c01b90e472a0765aa588b9582d5f6f482d6b3c67b7473149d4645e2b15e751af17331f5948f36ccba142902f52eb3b6f1e0e11b7c049a316d0adabba00a236684b6e2f38d5612d943ee284ef076935b4ef10b9eb521080863b22b9913d3619ae53dd49d1e30be0dc5c0c44964136659baae9816c5824784f0f9a775650ae6c4be4de9d1d26b518009f3d47008885bb86a66328aec520a45518548d1c329169d0d488f6cd044b481b8706ddb65cae7d7950c7292dc26993620d6395fc0f65b261d0ac5)]) := cp c289_0 (by decide +kernel)
def k290_17 := 0xee9284a2e09e310b01686c86c944dc4a30133895e739540330241443d5c4a27242290e447296958db23a833404117440d879a63b5e660d7b7c645109f80ccb66acb41c912051131896a160244d182631578ae3a070ba49090825af776452c0e160e0e620c71b4047359e2c10a7ba455dca36796b074c55416f09dc6304120ec4a30dce7a4077f5226c94800c1a75ca5629d57a0b14a1bd1ad531790673472876438e60262c2e788b21fd410649068449790c12dc781ac941858b461ac3c9e08e0fd3e861638c6899202cc4c820bf83c98806326123a8a40955024709de774240614c254c724d774119b10d054fd56630066f22784cf77e06e0ecc75e8f0488af3e0797f53f6bcb5441731e979059fd276497752648c6c3dc1f2993418cb70049c845192e1ef3f0a30d9da88c8b55848514481f55422c75308ac5652a0c62556c5f644621989b4597a115eb769bd2f4d0104874f44123a175e8fd041a239c706ac1a728e25f44088d86
def c290_0 : R (vf 290 587 365 10 [(0,0),(0,0),(0,0),(0,0),(0,4)] [(17,0,0x8413a1d7b1957d64091a4859dc01183a579f08940d5f90a6eda5502133edc37aa0c89183175ee3750f6e60b41c213b57b480c424dc3849a47c8ec50cc07a4211ed083504883202624783294c648c15053a5d8e70b5d07f41c5c8214acd42d8206a5311a46252d59678eb638bf0251e1dcfa538ca7b1ee2862f52d67648294a5723a5434d9e847462715266422314c4c8e13f3c0e603d6f605d9608b24501882de14c5d13b1fc579291a4625615d618846220a475e95151156405841de714756bd06561916e988745218e01045591500348f4bc1004d25502861268822a8e8c02112b3614f468c165936418992988e875145ac813e0864ac41870d02404a229ee3c6002293f015ed40499894bb72ddd1ce114ed28175f775e1232d820551a6adef1d05b578ea2648b86cce06567700390e23332d573dd55228a28b13c6960f658f025d91432015c9c23fa4739ca28e91d685d061c7d3b2091f09e3261f6041e358655ca0b3ed7b0d96d)] [(17,0,k290_17)]) := cp c289_1 (by decide +kernel)
def c290_1 : R (vl 290 587 365 10 [17] [(17,k290_17)] [(0,0),(0,0),(0,0),(0,0),(0,4)] []) := cp c290_0 (by decide +kernel)
def k291_5 := 0x2042305823be119c35c8d74262c6250765bd38931494a082ed60073594bdd2890ec459f276c2d6240f6762a407ca0945a5fdb60fb8d06088d1ed224590ff94159883d1a30a32241a1eacd2f4a891a2234646f4dca1089713233bbb7fc1fd323ab10c84cb02220b28c03d8354b696db624c4a6e10bdc4b5c01f51f3730565f1a610b2c89bd151e3282a252f3c9362a3c9f20172c574a282d2c90d90e44958095a2801f5a4b617dc466f66f20ab7c124821dfab422c6f9dd0710e8ab4ef1e2302f98113bc12702c9f4498648b97120943acbc741803f296c7024d102140a747c220f80140fd6fc3f9e99da6c85e45a42c152d996c8d034cd941691e00252c189f03201508a0b78d69f1ecc3e56e83854206190444dc00437ab8cd60457683acee22c190a4083aed3b314d489703ee0d8e9b9d6089b098c61264fdcbf8a70811d171b7c3161782b8621b2f4d10bc2216550a5b1a8a421970a2974e1689206064e3557e3e6560825dc91257ab8a30083290c462ab8f65a610a4a5e66c8159f3b9238091061660ce544002372580252c421
def k291_19 := 0xa697761907cc120553c8a9be2f916cd496ca2335c0501d2581128a8ce27200ed3a199cb14489c540bb860f1dc2c0f1846885931f32cdf4f22ea64710d268ad0640703e25b758c99069b03a8ed9e20528e208e2814e4e0168bfb7e028314c29f04be5bda5b614b675cf12a86c80a16a2d567070d3f1fd8bac399a3bc1b2a8dadc4b6c2a04e53b08fa9302e03e6d6e10b732a646148d823f8cc876113a263eaa63115f1fca920e1d78242212d86f350104441d27e8d3c6fb6d1c8eb13981e13efe1970b70e618c2233d8bee75659808a654a0e95f6caeb976bca40e169a80552fc0a0739642727987e3ca5ea0fa21813682424ab843854d14f597230e245992a15c20dd03a153542f180352674d923e02b50912d6ead12383a1e440c77abc08100c2b281d398f761e16dfc2118a71f99021765a545d22c681492458ad0614745d2906440e862028c8aebe8d722922d0607894e1b6a343d29732ab513a45d8b1139b128a88a3e85dc6931518c6e05c882479fac48560d74ad3f43e433c13206238d94c6a0f09e59c8f3dc7dc48dff30e
def c291_0 : R (vf 291 1151 332 11 [(0,0),(0,0),(0,2),(0,0),(1,2),(1,0)] [(29,2,0x1bc137760f304b3bd840d96279cd8740684525074919d2323b6c01f4b388289a28474248802ddce31844ee649a89845ee5dd77865224ab8689b78250d56d3ca55a0f1abc4912c3a9888c72ecb2173a73436301a2be93968394842561c315ee9b34ee1bdd6b622f2ab0c244d450629293d08eaa69b5243568524fa1d80ae7c15a39a7f0bcc2928853eac492a1744ac15c690530899cceab67de480e633447217da11700f639da6b44664021f03a47547c14a19d4caa2d418bc0c091e2cc1f7764057343e5b0f31e60695c90a41f315688f65010d619cb3086337506d606d35e548ee831464376d5dd9c701f2ad1501f60fe5152db6b8fd179e229437e43d1104503e5e5309f24845021428977ab6ce48955b6f3cf2398860265738e262ec789f4437a697d743d97ca900ee3268be644df47528eb551925b3340b07b36a52066d8ca105da3a23baff7c87d52d8eb1b4945320c08fcd3402b5915e4142d1341fc92e0503575a88d983b9624ced9f38d59e9405eba32683c21e091864ffdee33505c6dd891d4806a39cf1df2f0fec96855)] [(19,0,k291_19),(5,3,k291_5)]) := cp c290_1 (by decide +kernel)
def c291_1 : R (vl 291 1151 332 11 [29] [(19,k291_19),(5,k291_5)] [(1,1),(1,0),(0,0),(0,1),(1,0),(0,0)] [(2,1,0x17dc708bc3e9cf0dd2c4e6101c192ba184243972846f04c87748e1092d035584138573b63b6e85368bb3bae79968748d2218f930a5b0a859ca2b8d4e18a34650f90dddfb9983ec35e39be406e6e2c9b1629009c3b0c4a85d8bfaae772a80a7b045a661c469e1014a85d82ae09a3144dc027149796aa613ba094b1b676e6d046520e5710a4f333d142d3508013370e108c2737b8fdc3db6c71246c9c8b50810adb12234a0030e4aec674eb05c23a700651e88d60289960e02b4460a4ff18782249495a926f6db5b1145238ec9a32407464618628a2ded9daf82a662b65361730cebb4711bc63a6fa390b90830ae253c85b87e8bf2266bd17d5437c428d3da32808226fd5e9fc11e1c406c5c1646556e0dd29ae04318f478854caa40e89f00c2e0b78de52e0f1a0066e91a88c067ae8c4732f82c4bde594279cf1063b1989eb15a101a2f6ab4ca95115eb88b9b710ea779180ba0cb0306641028eef8f7351780fa6224503649d8e498868512ccb30b5ea46a29aed6fa276399e2534fa20d3da1b8b64bbbe6794125090c85fe41cb035a),(5,3,0x4bbb955e25863ac24c8bb5950f37fc8c63a0785cee1dd515359ebe0d4a441182d1189fb75231a282234462fc971c204cc252834d1f20903b0532ea330af29d1e6f9986c582d2aacecb19734d7c1215116ed2d529d869ad209897282892d319b77fe93db686f45eaf88a994622d220781442ec147331836abcc393100100114d41b62074c01853300025b72c08648a0f580e3b710a019b91e44f05b412826611670f07fa010650f071cba53fb7b40d1b1343d8562d3a1d88430cc9c4d3816c673c8c37f807105063970151857a01638f09085b4a4fa7e9561305be8b1160835011382aa8e0100cd9984d1c8b384a1405c0a8969a037341edba22c6d8739e4b1b33aef0809a15c69d62e24d79e909a19261d440962a2c728c746980272c319289223f4aa60698f02a3d5c4b4040ef4c5d2a66507d4013450e831ca584a39245c6935c5b8ad8f345d3e0280ba8144124894645780e014f090c1403d101ac90b2bcca316e5485b1bb9262fef89f81a807caf03e2c24606f0241318d2ee1dfbf71a8e89318880fd0919bc463762f6293a6)]) := cp c291_0 (by decide +kernel)
def k292_24 := 0x58d04ba9a0bf784804c9e95ac127f65e30225ecc1bbff9ecbf54f64b6b0f4e864dc7912546d41f2180a551c619575ceda28ce26b151b6282c16b035e55082758bac3353cc2b7ace491c0682230904e40af7f36022ba3e71167d0cf25edc8246252616f0ddc817078721a78fa0d88763c68cf1c1bb26144cc2771bb310485b0d977c56b623227af85818c2469a64ba51c3c95afb0c27ca8d36791118b7cc09ac950db2fa4ea341828cc75c1c5c8f72ad77248a3ba5bf8fbbcb031c657d578ba1e6a096ebf9b615f9bd26be6599107083bcaf36430b080f0726eaaa43473f8c07ca5b5a6d38443258306db6bd41fa72921851621c319429a155837e18024a0c395d32950e61b560558433286125cdc1821d84698c17e1a2b1e8b657f1273303bcd6759c6aca47633abbecc9ab2a70c87b85819cff997764c5987011faec7fd69f0c6182615a28b4a77463bc200c7cfd0710adba30d8a648493ed91eb8d7f962abf464e1a0c9008a1114560e22420172244412fa6499d3b9e9f57bea52b0e9160798e3cd0a333527e0b3ab2da7c41e9d1b7dc239424f2262a5960182a373b9f50575125160a86732301ec6655c86d6ad368c22377832
def c292_0 : R (vf 292 3331 1844 12 [(0,0),(1,0),(0,0),(0,0),(0,0)] [(97,3,0x765345210d913ac6a5c6755c40bdb0c7a134e2cf795037a40569ca4481ba9e8c3197c7a01700aaec76d47e74335754046e7e817e4f5c3f3166cd22f7ff0a4bbeba88709212126f65b21adbb08976f029e75b8a318ccc41eb7b38514dec8c599b008b861309f2c6748c99c7ba563a368d3fd4edb79bcc982cce51a10a3b30ff731447b9dcc5cbe96c6e25a959fa6f5ecc3a5aa6d35134ab20497406e4fa624b366c395f7b365e5200f83aec5d40380197da812b1c8d397b04b081628ea424c6b84154e05f11976b62e695c9ccef779390290c9acbe21ac248ee0d5b6209a82a6f4a47601a978cf55cc9691e9f33619a5bca689b10b5f78e2e063c06f3ffb107275f6486a5168f22c7a08a0641244575bc54eb5a84a0b93160833b61b4e116b625dbacba18481c4c91e652c799c55105e1cca9798487f911c7602744ef1d018d95a3b00c1643bbcb2078abc24039622e91407733e00464824e06bb27e5f2430c9a0e374016d60b72bc418662e67407ac6ab64994793324829005b8c8b2b2449bacbb9445fb6085f81727968686fc46cceb9f70183b03bd5351f85bd302ab2954a0f3fc2e72db0c460c4c13901f678bca09800ec8c7)] [(24,0,k292_24),(1,0,0)]) := cp c291_1 (by decide +kernel)
def c292_1 : R (vl 292 3331 1844 12 [97] [(24,k292_24),(1,0)] [(0,0),(0,0),(0,3),(0,0),(1,0)] [(3,2,0x7818fa2acc5ac9c9b0128c8687144b66c9031d0d00b9c34291f52e183321cbb3991d748d5f9ac05c49e77858e09617c6c60a282d426dad04e36b9c641c91900fb70760c1ac68c6486d27c8445c09b8c44173a67e8b44bb5b977a6584731b0a4010fcf43f04f218b9b3cf83bcb063cf78f5dc1437bdad76836f57614ecc48a34c34051914323a7eabc4f268732491acea43dc23625ce659a2a25352f5bcacaf49c0f97acccf91a71f8d64a08ec1490e06f06adceb3c667aa734350ca31217ba8d2378b067d28b92630707c2644392469ca9604843109611094207dbc9938e376a5259116f3b311f65860282847f809af83831b08225876a5095376968a49a219c29e96c431245b09063f70f512888c005389502856ea35344acacbf78d4144bbb23714b0de57874f96dcf07a9aa72fd1a52d3447733b29b67cb81be1621390d5797c021787b77e178e17020f9b37b991393c1bf0b387abc47b500e45543e1f98af2784c44a996a9fe9e7ca4c866cb746b4f107afc336bd75f34373342d1774911785baa5623b88166e215d682c3870e8744e21a68c781e6de3a61a80b87729631580be1cb8998e2c7ca845ef8589be6fa663912af5)]) := cp c292_0 (by decide +kernel)
def k293_24 := 0x50886455aa37ae10e6ac0f8d771a381d25f55c4eb414259aaf888735b414266acad1c4b1657495062ae5627dd9b30657f8604ccd772d7a7203e26ca77e885b19ab4518c0f90b28d6231c4e72ca83b5b82c4c5218138826150c1a21cb65c8937f268116a5ad0395ac15094de9015f1a4c588e953b13f614ce42e2a385b5784be1303a2687228e1187270748d184c5f1e8124483586c5c512b34c9217a5db3e49f3f8981865d6d9737759ca44ce1e98f100ac7829196a3d14462a60048ca4c5c53222e66159b04e87c2c8254a4d33b970056892c2b46416b5e1a1a2275710fa3027c59db65be54231b6b46260a8c73990a41e9e6125860a976dc7800e552954a20c8a191e4a41742ca73aa697b81c9266489fe433b2bd4aa3d8929f8510140898045ff2c84b06a7304956b60f48ca1961895042a09ba96219d18a4a79661c208395b9bc30d29086090f6560aedb37a2942502b4414890f02f5cc1aa9e65c0e8fcaf6d8b80a9d5596b18b6741d5a7
def c293_0 : R (vf 293 739 661 10 [(0,0),(0,0),(0,1),(0,0),(0,0)] [(73,3,0x5888138d5235dbaa02551803c9d4ee138f365e48aea5bb1eb792c08310473e9e932ec3080aa5bc781d916266b60ba22828fa019947768a4c2149f18b998189e8788bc9a722576c1f83cd727098445249aeaa9b2de581d0e6603e761062e4418b6c82e5811846524990b16c9a1c966b4da5fe7c6528991664aa53e601516c1a0b52b400a68b35fab4e067daa6239c380292828bf1b0d5744eb61586511522209b3dec340e259057b8fc1a27d835b8451c67d66235625aeacacc146a987d5db76277500a76eaf669b7050d7614b56a6bc4fd260815c2d1cb3a26455ea73260e740ff03c7cb417f772713812219c09a20fc4aeb37926c5c1b9971ff70d4e7e8d98e631b241a4fc0f8159d8c441b02a910240482d1a70aa89a304b88e7654c5d6d16d81f9f618808a03e9ad77a2336490864dd542947521423e60001c14bec046504a04dc3d9b6ab20b97e00544f9a3a12028821d9a85395b2ad1b908052e032afcee568894443632e82259a56e98a)] [(24,0,k293_24),(1,0,0)]) := cp c292_1 (by decide +kernel)
def c293_1 : R (vl 293 739 661 10 [73] [(24,k293_24),(1,0)] [(0,0),(1,0),(0,3),(0,0),(0,0)] [(2,1,0x1e7127df3048c752cd905e0c32c10351296eab5b64144896d3ad167524e6ca1a46a0345ddd5282072847985ab2b8e10a0f167a27436d8395798feb08b025255275a1b0230598715001a425297598d121189da0e59a765d1e221408ff9020a2007d690b92e4bb0d8a56263d9de3e404457adaa309d23ed3487a989b0304a05ba5426244e61e80eb7442aa11901d960c22885db0639605d224b407e148355a1c7844e899c9d56a692c5d18161e3ea9439c051b400a85d67c17c6f62686080290d8841fe1ae2616c3737d6b8b6a4792e06c4d84d2cd6700dab8a51e142a45c07a45b8b5343803b789cc6adbd8643fb2d0eadd0088e2434410462bb0dda059d4b3ae842a65a09e16a8ecb7b1363fd1a2f9f4465a2ad6219edb97727e705983390b9ae7b301c689622245da5ec27981990e8792363c7242a6e53f61ed874abb5c9cb6ea2858e6c981776d82c3bd674ae64539647be317e1210167d0f12e45965035bb5f8db3409b865696655245e48)]) := cp c293_0 (by decide +kernel)
def k294_7 := 0x265e3925b1500400634495d6103f51ad700853a82d8a1179905a482c41197cfe67e8de16e98094e9703c0c821e2d4ac40e83eb16689317e6599b168da1a025c2f94c197b870ccd224674a370b2c2466bd981564a4ef058c958c6a68f58631c3d98f7d2e062b8ba00b120c31ae13211d1c5b11c41140317e02a793141f928805b619169b8d3c50650642e2828652f1df4f5f54906c40b082b204143b5873d8583d2c403261d3a11e4d573499a3ab40e404284c267d36dc68a203a5678270fd91455e052984b544e2042778882af6a0171809de4e9493d2a0260576d1e5572950a49f315c25393c14ce93fa9e7545bc219054971048ba20b3aa0ce06bde3eb90d612c3699f945c6889c06e518c034cef67b30ae99314669122972471ae1df1f1142668658092afa33a66842d921de59563b5a14705911b2f154e13238f3014780330b8a3ca7f3999e6c75c066f5421a5001e157b998f1362d10173fa5fb47c0f0b1de22627d40b65056e56045456d170e64520c1484d3bc557c0269e9556ec75248c5f593b5d2b67f75717605de4712161f749aa4575b6a3835a9d3e50896025435c3d9142d6e349ec18993811f78120c2316a10cd2cbdbc22b50b1a166e1616ad9cfb834d20b177de85164552807e65b2241dff474164be497237b214194e5d3d51a2dd01d0601084616fcee14359b582aba4a3932800938f99a204610fe9159864
def k294_26 := 0x1a3098540108ef659743992f640c614b0f08a6c065db9e5e3d63e085a20f4949aaf4dc087f68e808a376031704acaa5117634e29e8a1a63d9666255568a614916b75c6573932d6fc9825cd6471c04a8dc0856489dc5c21fdfa85538e221bf4bcf01a800080712cf98759c71e1897b3e7c72216b90d94c2442d98c5b658c91ce27cda1fd3476278741d52816603677638367592646f16e2515417d88c2a650248149882720e2412dc8c1e127103217754264b30a025f34a4e709802439852ff2ec0c3023d4a9d30ac5b68d39d7c5da87a72de98aa8a3826f848a674556422c328894c22454a3595024b2121ea70b5168524a417e1ec1b57435d5b3462c87a853205204741e870a655488fc2f81a69da55fec6d5744997b694107157dc97f2749bd946c85535ece52998c521f75edfc7449d8b54404074496d92f13e090e22922672da857f0585dcd3825c425e3a669589c3271b10ea50c58c26146d5c0067d1365f59f45706d1f464d4c381cf61ba22ed6a16151d184f8e11181a88c53bb104394090f0541d3d08ef8b3487de10736d264a4de1400957a1a51641fc523fdf160e7d2fd0f9101e3b1c70e511c6f1507dad61c9cde14611fa2844a36d0435a7b55a82b041d5a6178d9276243502491b9b8198703768b94cf95b74b9042a4038646d53423c9a000f2418a9251ab952905e77efdc4753b8e7c10f909669a8c8346cd11d
def c294_0 : R (vf 294 9859 5091 14 [(0,0),(1,0),(0,0),(0,3),(0,1),(0,0)] [(293,6,0x17f97170d6c7610491980dafd04c8d673828aec727a3d4491c68b1905d092c805da253822f70218f39009ca415b56ad63c51213c3873c26a9777862da075c1e41d1420c8380ec8875d54e665add79e79ec644868030b7a2d6577295f271484f7750396bc7db1dbb7fcc55084fd59d1e54c8d753d1f297f916034187976939be930794845bd0b0b1b19dc77b64ca529259d119ac1df80398146e3ced623f1c82756808019a0c498f9e1c279421728ba964d865969306e01623f14f554885cd9431c37320ecb170cb19a8002c3634aa9ea24aa4f058a2605686e9ed22b71778233c9f744c9f4e84c5c6b98f027198d640298c494b6cfcaf887e42c161d8345347882b1a249fe45121bf93c659b489192699760480e7924c733238705787941bb09ae83589656a2590a7048dab01d201910313078ab5f2c739a25d3eb01283625a571e9e1e08c051f35b412e548accc541acd653889acc01f1e1c7f3cb656425bfe7065f0d968ceb337782c637d0a81576843c66b866b00525ba3d44ffd8b6c4815660bd674b4b47489c6358881e6b0738b9f07597e859f00da0e921215ac1c2c22d897c7eb60ae42065eb837621a36765f47e698102e5042615f893a7f518a22e154dd90094fa72655469965e825c915178d80dc235308bf3f6a0660c2897d2a492a953e51fb0aecaae32e62c99530dc52d10b3528da55613fd4e442ace449195ad9)] [(26,0,k294_26),(7,2,k294_7)]) := cp c293_1 (by decide +kernel)
def c294_1 : R (vl 294 9859 5091 14 [293] [(26,k294_26),(7,k294_7)] [(0,0),(0,0),(0,2),(0,0),(0,4),(0,6)] []) := cp c294_0 (by decide +kernel)
def k295_7 := 0x12965b22a9aa18398428968760dccd2e94106ca09569d9e6aa02c6e2b4aa8c49ec7a19c204923acb044699b49747aea3f496a2487ed8890cd2416d321e2f51e0c05010f1a25e9dc827c270c2d8385f419c1d63f09d0da90b273a606263e24942da7c8e8481db1245f73035a8d46346ab7e9c134b26ce6937dd6deee812d618c608f8f52e294904a60d5b5b1ce47643918c44352c998a967210590e7a22348e96920a482ba9733ace29609fe265e89934d8806e99a1c12b15a40a6c95085e76979c1964876baecf11b6ba89d72092bed846a98be9209c362dcad5d7acbc70d70c06232f61fa952e2b7b9256027491f992fcb04502259538bc3d0c4259638909e1669ae97c37c84d01443acf3f9cc71b25c870f9d25c7cc16945401870dd3447d1a8d6d1e43630c7692646ee16904541595e40994b30309600a66e359a48a3707a1ed036b8e14a024c9a5121
def k295_49 := 0x6535712ca6235a8ca2407567bcd5d432ec89196d568b09044660e9fb434f58da6fb65af6ca090b98666155040ca73daf371215c02aeebe3513084e32b2c5296e8857082691508d840ec35180d2865724d060c07bb0e8316233301693395708ef565c5c59099bbad3e40674bdd66881c341e99658ddbd2c20a16367c7886d2cb1204302f1545398b077a954a6e0990359a028531da4e5185255613181b0c1a5e8e142ae1e81d6c674a5d1064c3d874948c77a54e288f0a515466d303db15f3529ccdf48da629cca258533832de703e02d6932950e294a70199cfd6e9fa1e205cca6d34da48f56074990ae8cbf7a8f2c633473a4175104a7a90845a1eabca6355287827ae844e91d2e13eae1d923b15ca3124d84ab7b2568b50647ac62e162b4f4547fb0b0e2cf09455292ed718ecf36d658ac8a65050286e0e53196b92f1e2e997473fb6a0ea294d600ade
def c295_0 : R (vf 295 367 155 9 [(0,0),(1,0),(0,0),(0,3)] [] [(7,0,k295_7)]) := cp c294_1 (by decide +kernel)
def c295_1 : R (vm 295 367 155 9 [(7,k295_7)] [(0,0),(1,0),(0,0),(0,3)] [(7,1,0xf4149e0f0a2a9a7229eb4216971fd440ea2cfb142a55de2f408258bb6772a81f642843608e3b8489df31d3092c488b0a46eba7b424fa6e0671c4116bd715b281271485cf32cacb018d4b61529ec53a20ba8ce00f5a9c2fe698521c3d605604f6057c02070b2721a90746e3b66a522b53acc2e37566c8df99d446a26aaadcc41f0a5498c7084b2d5673a5d99dab024db9a6676d8e5b4fb16b0cfa806c91cde33335506628520d1470b41bbcdd28af19a84562b1b66b38a9b9d821316ce5cd1ca744a9755184996e4ea151e00c474b556e7f7b306911817524570376ae426faa100e3f449f2f4d40856141472da19d0bb2198d00e43d20319b08b2b49a20cc2a840186756b25924cb6590d4ab1632158c93e8949471af87e2028520a6aaa32bc8c8a7e35a2604a54f898dcbb500565406b31019e6166a00ac1b2cda8eac98f54e881c1fa4456cc1687d6cd3)] [(49,0,k295_49)]) := cp c295_0 (by decide +kernel)
def c295_2 : R (vl 295 367 155 9 [7] [(49,k295_49)] [(0,0),(0,1),(0,0)] [(2,1,0xc858960e2d56e51c88a809aa3c12f2d142bcc34a9b000284d0e50c46136da3cbcae2f995a40f94ac0c60c32b7a8c4e773f0a8f325a69756a1b871eead1a31e063163a8cc0f0760348a0e3831026ad24a961ac658888c924b51f814aaad26dfd1896918f8aa4da2c0ec40828838910040917016351e33095240258d300b61db01345b82cd45e11e5850239025c52238a6c83970b862629075701b3d000750cb8829ed10f1359ac8a80843f06ccf80aacd31933362cef054b3e9f4432c79a2536ed28f6874ed75ee972e024d881a7c90b3596138e2cb50719d3489238d082f2299de3c3d762c6c24f009f8014793cdd6d49330ea0eb17f8c60e1eb34ca946a114265d5e9c3aa25528d47c88bc9b1cd9544895a25a9cb09e2b5543a1c408864aaaec67e1b846b959a602559207db68893d6c24946555f1e270785187e696a131e51e2619c8aaaee4c2895e06),(3,2,0x190b15504658174c25e74c8949f6ad5d032e114773a588dae25d092840502d2d4b3d3ca1872e936d12d22a879d09f119fa15d08f1630a65672c4a21c0314560dc28ae41216a17fc74a8967c1f20a564d4fa235b053b499583a519615416b7cce9127b14bb59b52fa1f0163cdad495b4b84f4768b9fde544aebf451305d3ccee7c913b864bd24c709f10999897b2b0bc64b6e956946d6a05731d7681451dda865aa5222aeca493e803161aa1e62b525621c076cca4c8a78ec8498c957c8a5ab20908c10164ad8e861a4f141b4a871cfa83011ecfc22ad7697a2f007485e69122fcda04eda5236c51b36264863a01a321039452d41aaaa20844a6c45b28b33f0a0551673192a5e03b29b8cab2a4d3753719818c652af803dabb3575901b04c4f1642661b011a752d24beea87541886a564159e886be5a996c084680a6708d66cc63c9679a92921c53204a831)]) := cp c295_1 (by decide +kernel)
def k296_10 := 0x1ae3622206901889adaead21686694fc466fc83f6c829ef23f26c427948b2d9372fdaa2a224e910441d8aec0bee0fd615eaf8a09435c838c5507b40d0335541c19bb3227a50c5af23720b3f7ac0fd43bee5b0333c24d4a845c10d560655a07c6006b9bb2b019dbcac854b2f82b5036dbcbd06f7abbf275aa8fa780361148d82ad8300ed0a56803d0d4cd1c72eeb2bde49e5330df07487d85482612028b812548acc4df0ab9899ebd395f3b89d4941130aab1188b91da8ebeec49279f5dc9593a123a301527fa32441027ecdc4c35bd854cd4169c89f3f0458de3d022bad41338b5b83648b8526cdc82d957dcdea612912374da6a5b92704fdf9efd5e245897ad36b06cd52de92d0c8e33382723679e86b50d99405f12ca9ee6aa59823908143d325d41c5c64fdf425790eef5aff340d6cb2e90cba19853fde26a7ff6c74958895750fa718906f58ec5e02dbef5ae44f3e177deecb6bd6f42f9e36e522e9f46d529e62e37a0dd251a13fe5fd72b0d50a54b
def k296_19 := 0xfbf698744a2303f0d53613ad6fdcf84957eba553703c1273c0d341ddb9b34bb7b2f5f6cd16207dd89a6287ebf44101d6c0cc607d76d75c1e5213a009dd89292e9f1951c5bc35872ed0617eba4a96bbbe0a1f1f88f0e79ad29fa4c53b349774e7b079ad4a3692b163004bb0882dbe69c0f8ad2918775138fe48f1977426383af44f2afa766b90bab032a402066d292963eca07dbab7969867666401369cc985e093a171eee8e404544080a34ae83b53d43c702d137f6fd78c7bc2adfe5c9523e9b91c72fd926a1cd8c4bf9c3ba86e5df12c1a9d6bef495496c492bb78d2fb68440ab67c5a137a2e8a3939efc20a8b3eb98e4b8ecb39e2160431f0e7bb5b6028fae67d83d309c6b503f7678425c664d89dc64e50b18a01e896f6fbdc55703554c73822524564b88762a146376c52f27587aa8d53778b6e3f28289f869c36248d4d57b19e4a55707a77ab70c8e51d86c00023de21e8c60b55fc0fa93760fbe4d210e260174ca926c132761ec404b7a52d81b
def c296_0 : R (vf 296 1009 1005 10 [(0,0),(0,0),(0,2),(0,0),(1,2),(1,0)] [(59,3,0x11b44c604bada9c45cd45c87e94c1e3e6ba7a20040316b4035db34ce4fcf4b77585c23281e76d30e80fc7152d4c4466555ba010d43ea67d03b57a3874d9b06d2c3fbb85adb57cfdeff3eab2399b5f3beb8a23f516b87e4d6b1cc8977e80f8e6a542efcae6f468163f27b775054e1b70e93720bcfaef9fd0bce0769520ccd778851fab918559bb3e46351d18d50bb9e6dc9df6e8415b167449294b70115f8b21a1de46695b689058ead748c0d9fb16fa9d56991a5cd8ccfef5904431e35ea8c7f2fc7274476b4e653997212683af87ef465c26af1369a95da2ef0ec5f4c2b6be26db67ad9d91352ae8aadbf39d15aa653e512e0a027237ae717e36c4206d8d9027c1f7449474e494ed70cd98fc6962046bb9b974029b5cbde50274b0cf73deed0ceb3fd86af17f2c5fc5dff5c2aa03655e1b2850ec3946a8589655d21e83695f321175a2b546c1765357e8b1bf08f9e78d092c4eec5545f06027b3f7e84a1654b81744a92748615cd866a30e64e79bebc8f)] [(19,0,k296_19),(10,2,k296_10)]) := cp c295_2 (by decide +kernel)
def c296_1 : R (vl 296 1009 1005 10 [59] [(19,k296_19),(10,k296_10)] [(1,1),(0,0),(0,2),(0,0),(0,0),(0,2)] [(5,3,0x25405d0686559f7048e88cea9ccb85bd282f4055885077df775c619ba5d2ac6bc18520b165cc533468c3461136f28b95be90d3bf838cc400b6cac5d7b468e951f1c92bdf6e6b2a1d15921e2e0cd6119a2ea4c0b2cf2ddeed462313a04bc4863025edd3b52cd7116723841910d876a8d213cf3a71100e8f139c455846e71b4b87c2fb589f7dfa6ab9bf8c5418895d4dc27e8e28ef43efb51c803b11e6346f0939bb102132a367ef87780517cdfe849e05ced2b0e357e420a82b8e9ed7378ec2b2832fb56426bda3d854ede698b745efbcaf09d8fa2f8ed902be2a81e7b8f89b98e988b557063ec508d16f5f944294422469597c720555c1c923d3a494111a3c8d172318f659e4901feb8563323dde6a9ef927fbf9dcd0214c3c9f9359fc236685d70d50035df5535ab6bb66379c49fc4fccf765ff44b7573548c8ef8df458e008a17f37b1637e36c511bf5fcb36fe009b555f6ce2fb5f858f6ba6289ee667b442b88a2780d9fb87090df59a786e15335624)]) := cp c296_0 (by decide +kernel)
def k297_16 := 0x2a3141a66c5a2b74b9409ce8ae33620d89ef3c23c59f544f86e30b3985285adf32dd5cee5ae1c489644bc1b10a544a5d49fd074d7a5d2b68e636a8124646aa563fad4419d7b725d9403e64a28ee3113529d0b21b6acd41ca43740a07c5beedaaf7479a17709fe431860dc8a1541ac78ed0a8ddf2b938f1f62d86fd8634868d7ec3c2766a4e5710a01560253148c2752cc978aec8ca481559f4fe295d244bedd9e31d894081ec11087e90c8816540c6d0941cb922344c23857b52615ce4f2ac61c5b3f16a02d1d620b0f7a59805d8ec147f6c71151aa8fad4b2a26d4c445d1b6e55c6c7a9858ac4676c075fb32d5a701a3b3fb05cfd6ce6652373a35828a15ddd5a0a36fd370d714ec03c50629c1a936eb524f1e9e67b6f5665c60817ae5c4440b490a26f835f8a9db6f50ab5743ca8dee9456288b96791f0369403e03ed03474a5d8040a725a91184d86bd328393fe4f75aea982bb13576d0af40384e9cfd5ad6cd48176abe3a41e79a4d289b9f502917433972020ac7654a2ab18c802b777e20fc1f26872569210da63376ff40ec6e880080d9b23d11c594692a2561c4442d9ab384c50e80769f38bbe6de4829553df827a4ff7b326f086e9381665472c745a982b8bbca8608789f55f4d7881d21658793e50b9350383ea4e07478755286a6a96
def k297_20 := 0x960cafa18ec2d03ac142128a77758bf561995eba69c9f18b8af6a255a5401d1de181219d998d808940e24ebabb6161ae92114db203da308204b158873999ce6b009a22fc65b92735efb57862cbde2602052a0a56f4bb11d270e6975a3dd801595e19f3b0e937486795a37d679d52d4e89c792d4240b1c4da2a8f6553ff3eaadbc24742bd5f5006ebe5541f1006970185ad96de4830a94dbef9f2f2d40b38ff0d9108a11c57425b225a1aca14dbc46d5a3a8c653113288dd54be3aec99b5a1471adee77129b0b2b58e4812b548ee3a5802da2206b7a70a502b8e0a9cf0a5c74e0c8a289b0734f780dea5b210a48dd570ca26845cd8c289143fbe006c936b226a1a214003728f1dd2d1b63254b48048bc031477c95034ea2f2dea8bc9a03ebaf58732e0d5e2846afbd9be29b503124d172156668acb4bbe6f820b0ee5e9e944bb196d6d00ef600832341602adbc54c8a8ba7b333e2a3e2028cb8711fd9a877053af3b623552431ee02f17cef44bb6cd966b8d6ba890e258d56555c05c124f4eb73daa7acbf2b3a3d2134e0d2331a36d559cba1812888db9eb32503e12f5d93528a17f9c0e3ca56d31f1ad5f9ac7e10796b023445129196c2226895567b7180423892b0c009b80caa6614a065210841269c28d4c2fc1cf44b60426553775ac6447014
def c297_0 : R (vf 297 6047 2508 13 [(0,0),(0,0),(0,0),(0,0),(0,2)] [(37,2,0x2500c62d214ed9d504443f434814443855b2ce0a9d05cce84f0159d2794bb3118985949dbe05ca287285a6fb00d9b825361b3370216c8810ee3f35c253a078d21b61eda64202ed054b093df8069c4323734338f82679d0f05728a304fb970cf8f29640dbdc3ab6e448b3306368aa5779d610268928098544c82cf3aa6ccdb48c0d70a19c105c981883484bfc6c015159319b09e82f127c0d7e54091e54a4c2aacc37b0d40ed816f0d9a2c95d852ed0841a27f2b274db345ba4023caccb54427665d1c79d106d4ce939bac7480a72825a56b0b1993032d3b88c8e4841be2664f0412d1093da28ed85c8cf99ea2a5652b8597c9a65a48f90332c89498a1681093728eeea1d2ee0d7610c2084ac008ade071221b5baa6916b2462c03090831e755a176c46384130dc29c24d11b54955e384c0c74a5c222a8bdb719c969e03381b2fc889a90b5299619d035ee6b0b4ac662ace571add256c6ad84a9c39f8d9d756ac582fa01ad552d58620bb0251abaa664161550a0d45e9720a0eb619fe45d6c0a57d9758cd8e6727d994db426ed7148cd82bc8503a8052c51ca94a4726cd3e20891d64d8c3a409861a0c88208fc15b417ea5d6bd662ba24621cf1e3a415a8a854e42cf5aaedc6d200d942cea0c5c979e5dbd84436683fc991d5a5eb7ad82e2a5492d)] [(20,0,k297_20),(16,1,k297_16)]) := cp c296_1 (by decide +kernel)
def c297_1 : R (vl 297 6047 2508 13 [37] [(20,k297_20),(16,k297_16)] [(1,1),(0,0),(0,0),(0,3),(0,0)] [(2,1,0x71d1c6c29ee1431f5c10e40598701c71166c6af5f40165cc12d537f8b8452e0914772526d2688a6c4ab513faba10adcbd8df89053ddd7007be4b9b42889487378c5029551c060d58d9910d26f5e5125907d31a16076ed0c427ad6ab329fe2336dee2cd17669332e06b9c359ae54bfb2d85a69596a73965bd05311af8e2a951436f2f1900a8024c18d6cd9794afc74a55d54eef04a8b6b13de8fcf27b56b1acc30c06e646807661322144833714d031f6e14281778ea24ad4a18673214a6031c1288a78a07db2d7d93d175fa421186ee6ad3a9194d0901b16d52d54c2f329d2c59ca686e2da9716e46c765c6a24d3d563b54d333a2a02491a8844e414b6291e80764586878f196c68e2deb0793319cfef580ecc63ac3f6c14bedd7e188bf0784de3df4873eb5cb92c450d4947d9046a333d2519823a0a67b971181c68d68d34858ce58e12d6acdbd625e92b5682b8b6a9cd35b6b579eabe03b3ed1106098d34757c24a21b136103400a3b368e615cdc62549c8b863601f35029331d7ec154c5f59257c91c126b7ff02aea5c9e14a2209e4b2e09a330920f3f1caac700127a034e3a1a8f657c8e29b53d5882ca5daeec8252ba8987b651648ce7e30859eed97c77e24b5d28a2771b049cd50d2311898ddde1d02dcf3b82e6ea58d30299adfe45a4fe)]) := cp c297_0 (by decide +kernel)
def k298_9 := 0x78b5cc043047818e781a62d8970af3a03c760c22dc70b24d123aefb66da3f0b025db80e11b5c4c7d05bc41c4690c46806b9d18fa13368e293c2805982409bc8d2a7fa1308bc919c47a12f0070f6825f105004c2ea78b623891d284a456c231bd674f397831dbcdec3062038f940a03af0c724b056600e1822dbd278c4b13ab9909aad8b7d707607541814741cf60b6a7b6fe00a5e22be20838df5614e040f09ee4f28b366af3090dec85b09d2d2547a74629a98951488d3202257c182e3d693af9cbd47ef8852bed87a53c6bf09519f460d16920b8c9298f367bbe86c4d4b0433f408ca9d57f43c3c9448de138268097af945d9c03c7fe66015388102e4d713958108dd706b193a8b85b250a3ba00f20a63a93cd9a2852e89d5bf01f559a0446aba52df10f1d00641d61f22906bb2e70f066034c49590192c13126b59596ee9c667b239acaece4e59f8c6049287b82c8dd1e1a179c8d721e8f29316a7a05a908c3903aa433a35985598995400e06a4ba28f9502b123abd8b6ee444a736c107cbcf83230002b8ee03a7b321d78f5620f2fecd5ec6d1759e088c2c7a0d9a7ec6543013e9c16461e4760ab885dc7686a7063ad474aff68112521cb040a39a80140ce12810d35248342b152d0f0e1de301054a20c0ba095350b52c26e1eb61121c9292d1e
def k298_18 := 0xf34100b08218ed306fda78479880e2dbb2cd2ac2964832dd545e927303950c7a309f2d6bdade7a31478040b996073433188201e00485e4b2747b8d0d1d01389c9a26f5fa39f9b1aad551018c1b643df4a0a3e0d8805501f118839aa87410a0d582ca48420179083e88655bb7899830ca2a3be046888582ac8bcd1d20261f88274228ffc0b00b898021b532c2e393320c63acae0dcec2581f1b5ddd3309957815de1561e77f3072dae4a460d0b8f414683a41b294a222adf5c38484f5ad043fbbfb44b80cd52b3c0c9f6a677598b684aeed43be1b420230515a881c5d307066c9b351c00a4c8043c086f2e6b659bf998005f02d68b0613e6ef5d9899d0d693f1393f3d0346948439528094bed782aab00d08441fa9c803a6edd5a0c20cfd900b64fb140c147794109b69f547366a814d4e300d637e93a4ad90c732c328c14824006e41ad92408d089202129aa233a086d12668d17491a8804e0c57d33ef9cfe9854ae08b4766ac112d0ee969cd031a0b67d31902403937e2222e937979c18522093056b189ebe1497830620e30bde6921add6488bd0cd820c95ced275ca6358906d518b88a524e6cb84116a61eed1f093b80d0c698c01eb118500edf112a05ca624363df19d479f10306fb004b383e56fb3be05fa70e1de8f35c42a7078c852513a865
def c298_0 : R (vf 298 4373 2250 13 [(0,0),(0,0),(0,0),(0,3),(0,0)] [] [(18,0,k298_18),(9,1,k298_9)]) := cp c297_1 (by decide +kernel)
def c298_1 : R (vl 298 4373 2250 13 [] [(18,k298_18),(9,k298_9)] [(0,1),(0,1),(0,0),(0,4),(0,0),(1,0)] [(3,2,0x10a312635d0d3841036a9389148fa923b21e15a641311cb7781ceb804d3b76521adf77ab2c045a8a1a5e302dda8ab066903cb5528f3e32eb0e09b640b578c0b1930dd219b10a9e2474245005d5a348a9522b3b9f346792dbb3d432cb311b19d3a08a33b5c5937c8961cf4b49f2620e5e7152a3398ca2025cd884cdaa20449b005908acc06650e043bce885373b14ee404874d0f89c06d984213b9a20eac835dac84c1ec9129782cdf5a9d01e3c07d8d855650d85f5632ab8216862a0570bb6943508a58c528048ced2b109540199d40806b547c0694e82d077622438fd4cd886e0094cf4add5133720aa23ea0119be1436bb57ee40ed7409847c30488332ee03bc81e18100d26432288b6a7fc33a2e683a443761ec20cdec02b5929460bbcbb427eb33d2bc61c7f7c215742e884481f2dacc6218613b45972c7334a0008a34aa5134376a1201815d2b3895ca02e049be309ea5db37c083d1963046b18561d2ef37338373dd6453d1ad9e7e1f0e4f65103b4ce65d71a32fa49b2188751817483658a72a09c5d38bb551f39a5e96b782260d9d74442d4830ffd8fa6205302dbcf02dc051526b0b007de01aa08165ef091090dad28ae587c4ab98d50cd947928614cc7641921fe84a066c4c02778ffe0f04e435895feda545c30f138c2c6672bab476e28f),(11,5,0x2b03bab9691b04f67c6404961b0dd61a26dcd702d92220e21c0457f6b1b3211c6ed32701664c3855616896bd96a2112a386401130260a50065b4e39e383973813c89010b1191e2900054bc3905b287273491d5a64e0684b0e759d636f49d0e9c18c9f8336bc789c089b615400970c17a7c09a749525e678d1138ec50b602724d00eaa8782ea0347dec158579b6969af4d623a774636135530826079c8e7098be35a10cb8601bb20cacf0d01699a181a0bb62a3ba4e563dd0de99752149ee24f82018ace78516b53cc0e73474638949e8004888ac6e066a412dc1ff1f60c9325796ddc20edd2c2305ceec645031aaa06a64eb1ed36ac5a05b62993a400bc4902c43e8975253b582916cc8221e70db1f1a44f08521addd27250c1742b99cc91084f6a60d30e02638ab33578a55819aa9c19ae08185d01dd07aec34b91aa8fc81592388495d0e0c64cb0834ab51075ebb11d2a8b8b39b04d9a363c346c0b4d6b05c36862605d46b8a3c6af0465a0624920ebd0d01f0483b81405c0db0b43e6c0689a06d80d4c97a27240181d597e8632a58a5444810a0873db85ce1f87db10541865b03662f40afed807182401e36cef6253f70d588e659d1de562089b639873d1dc1631a104b8b5b0a64d3b8605d26171713579b9231a8653c54754edb32d05488aa0ec)]) := cp c298_0 (by decide +kernel)
def k299_9 := 0xf5521056f74339816e9159b6cbe35e40e322836caa64b99d8a954f535b2fa8602cb11f30b6b914f22d7586dc8c9100b491289bd7aa83d29c9f677c2c423c032349120b1342ee194a882158ab59cdb6b300955712c92601fe454e388866244adc99a4fc06b2114c570efb372960512bc643447de8246a0b096db02374426992719c9c2a441423f9344e922c64705021d3cce71e3d026bcb7f8ea8c60c69431393c12d817249d8ae021a3adc30938b02ee723be8deb6552d114d4f74bd49da12968d6410636c664e92da38f49a725360ecca923806b50c29399a8702752c4474184869f4473e4ee427c523a51e474d33a6c819e647324a35428b661a6e2c6a007146ad22c8518faad49c4228ef332890d43313e8e90b92250dc83c375da692809d8538b49ff803aa0728b9b7c58adcc28d2d8f450dc394da650a1da3613c925d0c8a831e13000ce82d3031071dc32c5f82646c3854b45f0575e5451a94c31263a0201c868403a30b3eaaccf19c5417fc922161c91c6afca10f9016af964c3b33f1705998d52c369031996af1513e46f77cbb11181846cf6c972fd
def k299_17 := 0xc18bf75abfa3b37215834918cca18cf3d944c8790bd1f216a27c64a1206e2be3068943692211e2419304ee26068c21cb3ee93924086904069ca656fd9a62f75af3e17a2e03fae8e893d426c7204838daa4265c71999a2c0147a303be0f1cd93127f2695c4eb7c0d0182cdf21ca2a4601f404e05914bf8554b9db3435981c00219e62c6fc3d3d06520c5808236405a0b9a08a70440f947e9a42054288d328651f7c916a424209c1d80c24d5a8ab65b4de75a7a754629edc0e0b91f1592f3a98b9639c039369d02c3719e152a421b2574049eb8406f54a0aa226746198593484c545a4aa893686441fc9958f2d6563c73365667f1700226a0919ed0545d5ee9bd84c426641955a60a62cc9b2603c15a09841a5fca1a055a69a5e511462c74a01d188b8e6ca30f66c3510cdac359ae058fc956247614917a3a8c5845b30152660859188743fa2faf034e36a53c613a0f7d23a8c11e774009d4442dbde8354694b35d049d3191dd43367728bd00d4b34f4e715381c2730aa72cc3a4d33ea18d26a60653ea2e3a14215f1da71738464c08a8026487a8217b52a553b5
def c299_0 : R (vf 299 1367 625 11 [(0,0),(0,0),(0,0),(0,3),(0,1)] [(149,4,0x1f53ca3ccc340d82b45049e082134fa4e1180d114abba4c08627c5a5852a609d2319d3849f13667953f890334409b080696246183210a256a29701a6b066195a77121ddca36622c985b771be34659a752dcb1c0e8071744f261c1928f43c9929f326d7c6c0bb3480767cd3d51f0984fa0a9e70da6128d68e45566b8caa6d71ae99c8e0f8dd50189def691f3b67e8c50778d41dc66846aba6dd4949841466e778ab48c46cf1990be938aef58aa7e5692bc96b6f24efed573253b2308a5c665b04814e861024b5164aa95113c42e8d03f80608ca6054c788a7b297c881e4d1586414489310924812075a7c9ce030d4abe23afba93ac3574aac9ac9d04eb998301c3b6cf8723e203ec8e094573250307c50890b260cba806581d65f2ee03e7ad148ab4cc6a90dca00549f9e9b0808333d6c1971eeccd5e2d61dcf42532140b4289ec1612713654980da4edb1dd35c286428578e96eafd9050826e4230681163525b9b98b258a1a5d53c1a50c963d09a552f5c539a332c31174ba52fb2ba2643e39e4f9264d959b4906e3f8552ac978d216f675c21ade7da33573980)] [(17,0,k299_17),(9,1,k299_9)]) := cp c298_1 (by decide +kernel)
def c299_1 : R (vl 299 1367 625 11 [149] [(17,k299_17),(9,k299_9)] [(1,1),(1,0),(0,0),(0,0),(0,5),(0,0)] [(2,1,0x284004282558ff37e3e27c9340bb804828794f9816ef8719dd6d41393a8b30b2e4c6a1645d4b99feb2e63482a014aa5091d07e0b5a2e0753e8dfa4a490ab29b4a207d5246a84cb59f991c2c29ae960595d24b9b4477358c465daab33ed5d484101fc3e01a9789ab278928669ec57244c2b0aea4400bf44e6a8dee03e7d6ce9ce2122cf4265a8776f343d4a0f48deefc8ccab556f40bbbac11c2d68c47aaa2c20e5461564bb9b630c1eb2c6a5c821666f81e82ba33538bb3d90645d516af28f67081486e1fd3549514624c57d555156ba219e7c2a72913dfe27e8640358744d5c4115e3aec5d45297c2850004518334d1471a50d10c9f01e9c4d277d64d921bc62c0000c7abfa053c278ce99e449027b4273d4410594335e9f14e0f293e1895540b030bf11a2d247c2a90399552a8023fc6a5743cd148ed6dd4410b4caa1acdd824e65ae464fbcfe1f517a4eccf2908de9216a3f2e14491be4b21694727b26664d213e33f0cdc138e836f3216a4468f42bc8b24537f4604a3a115adfa22bfe5dae04302c329b339ed3281fe258008d8a18e888101a89751a2b4c2)]) := cp c299_0 (by decide +kernel)
def k300_5 := 0x1243656c64ca276a8fa941b274ad5dcc90467c0559521509954b2acc9c37c2f3fa7e8aeda2d8c77241b19dc86dde6236c39ee0db5595a8e67059ae07c0e06847b44c9330de5b01bb51e78b46e478f874ca6ade838a53b81607439cb3467882ec24bc1dac9bc3d12497d6f14a7da7152942cca6dd7235d33e890874b2862dd1e91c260052913e5be9301a4c52417124a084247348645449eb65957760e2e8c86d55b6f90e5c4005e89a1ae5c72c6cb40db79178aa5979c681911860c12289edd812e60cd34ad9342c1996f49b8b620a4d388967bb88a9300780144a6dd955e5d28d6dfb7a960f13ab457bb25135b19668e118d4cb400fa8edb61eab73d0f281e3690de661d71456046b42b20e278917a39e6345cc13fa4d7c44d19e97081dfa61dc67eb2900bf3f2a15c97619cd007280019be21099a900d6fc2a51862228ad41e9b7c5a1550489355860c636f85aabe224411944c1c7c994a881fa9eaeb5a94ae4e555c0c08a7fb958a3c9b84c02c3860ab0e0146661
def k300_23 := 0x300f4fa014e5a286c41803274bc88d65b8ca873a728e65d9558e284fa8641f73ddc6bd5a01ebe22cad3985d840a666e520459e3a5ad1ad0f581bc6c8511122a8b1f023a898bc842989e230839da7b824e0201fb656a65f40d1714e57d21272893466ba265e95dd51e437b08677f938174bd0862eae8b2441e3b492e64cbfa5cd840cf03b84c2c5560f8c3210cb5fe4a87a339f05a1eccdb963b8b2996a07c83d084951fa5ec02158b4c0db7f5603ea82165a83fcee972bf86e196008f0442fa09716d4cb80886aa0dd719ba2dd9c42c1a69215164223d06e6ea18919ad5cc800b51000df875d3077a6192ebe779bd2c67cb38aa3f0d11620f530c2529f42366baf92659a016809d8c8021e4b171a104a9bd778396de60a84458c232208830749d0cab582a3b311028c4fba221e5e99e8daa936581b780733d6f0966b8c4e0078d520c183e1517d6d16fd9e80e7a10919a619e28ee625686101a651aa71a8191b125518e99b640ae1034d14eaed609c04d6bd038b8b9
def c300_0 : R (vf 300 743 370 10 [(0,0),(0,0),(0,2)] [] [(5,0,k300_5),(1,0,0)]) := cp c299_1 (by decide +kernel)
def c300_1 : R (vm 300 743 370 10 [(5,k300_5),(1,0)] [(0,1),(0,0),(0,3),(3,3),(1,0)] [(13,0,0xdf12dc757eb4a06069942586a5086e3a4b43ab72945a56294676a7d8197cf3a51bc899c56b1660b20777258044bc7fcceaf1c8621b492c4a7f9d77ae951dc26386d239a69019d31b9fb410ce696397b57a9ac480247a6ddbb749271c03047d087359c0c9e63ca45568982d0a256e858b59c529e865523a21bf25ebe15051b19ab2a4f85fa766c14aad9163d45b848223a22b7fca05bea1611158fd7b169b81eec77b85b6f09646c8396dc79c1888095f328c612e977551b3e1bc74126a885d155c5664a965c37b20ff9b92633c983ecb45bdd22e4b70a90e8c8ec1340e702e52852280e9100ce8514652ae28250e73f179164029190a6d8308f01b8789e290906b595934129e2a1819135048866893149045ea46a2da65d52b73a54895b59d5fa9c9a92cc8e520ae9762f405eb3b13c9a228721619100a2fcd44602d5da0d87deb4e47c8e8070bc5c06c944410f2440a2ed0e334166388a82d2eb7d66a919c17eb941a52185252cae23da3bac5cc48e946cc835c21a),(23,2,0x2066ca008a6147741421251480233602c57a21ad5ff7c4bb211058f27a2059ca6dfb871637a5f60d4ca4dc529f5f072c99580c060d830e65a681efa2ec78d9cb8e9966045e7650f3edd92d4b2020b72a259469ae01e6988c3d148b14a13b9951a825f877ea6111c9488e856526734860b24a0a5d5ace5628e8d7ea45add643c2517f22c0bcae3718752cdd6710f6c0e0b2696b268652808072be5794d835308a94e24a7d96d0f86ca306471b720aa868202e94305168bdaa7084f7e25a631330682e58cf0775f13ecb05e19a7b8ca32a6971d4c2c5d92ae985bad7b06541ce7c4acb03a85e301ca3721ab69b5a840446d1c80c6f1227759c9439d6d8dd411aa37152848660f66ad7b6a17b7ee5120571890e3ad92a92d490585404fa895496d978ae2e2306a1b81da1314e610121f4518b821966373ac031fde06de07714ab54db9835f88f47e82dc9960b379d3ab5941a86d15c6b71b6a9354d7331de2f989900c02260c0368eb06081c5141c41aafc855442b67dc7)] [(23,0,k300_23),(5,5,k300_5),(1,0,0)]) := cp c300_0 (by decide +kernel)
def c300_2 : R (vl 300 743 370 10 [13,23] [(23,k300_23),(5,k300_5),(1,0)] [(0,0),(1,0),(0,0),(0,0),(0,4)] []) := cp c300_1 (by decide +kernel)
def k301_10 := 0x8a45733391995b678595e42d117d7b825faa05c96d72ed0810ed61646f74e911945bca928d02f9cd06aa19f9aba49d119b29da77a01dcaee1f4a2fa8d3476f61fcaba4e45df05b109841a98c8f94c9ad7358034a6c15b9c84bc07717428c16d0a4379a95fcd587ce6a17892fe3055fc443e577e3729cce66fd970384d6505ff058d93b59a64cfc88161008b83b522ac816c7a20f7534c273a1b35fec79d8b8d6b58651dd645c83480e90b06410c813995cba026e49168c71ad899b54bc0b7d31854ba7107fd99de0d35e2532ee35c4ba21ce21167ad5a8461d2f880206eb201f7450fc288f66a75ac54d50cc14aa36406aa8b710ec67108266b5442f93c8a4ba2ae0111188b0160e569c10b91ff83f64e61f71b4a00bd85c6f55aa327456676b6dd07698a78902912db31d9dd89564d8e5165740788a6b97432561210250022d84013cc8cc939b0ccb9ed227a1ba283d84e0a964c6d5e59ecda9c58f533b173591912343fd9e798737eaa09e3ed51da154c9678a1d83c7465ec1521279c1918e47222578f00c024343cd81a4d8586e785deaf7adc7ce41895ce9f442bf19bde4d5bf49678a5d3ec37d885f0658a642c50a036714b1a19d9a2d007de1a1469d1c0531773696811e8d3a3f192563d5665e08340b031b854436394d8ae243e8015905546e53da4bf42ee5a89afdc2b3401b1f2cdc4a29f7479685281c666c5b769c68a47218574c33f08a480b069f
def k301_30 := 0xbde79f076192d42d4a514819a3c1e65be50cd64533d101975c186aa0ac4d248b4535a94ae5cb3740dfe596e2270b04f483f11ec61e05d256751ee42fcc0eb7cce07a08302ef1ea4dad1ebcef701e183423208017d284bd9bc0e9870990b32d6062a737a5452068b9f7a1d5fe9d79de39ee0e910bf5f6827c89b033e04142888993321613d956529b5c6133294ad40e7ddd60b0c64f9431ccabb7acccdb8d822bc154dba17c10d217d81bb9745dab24a0004028361692b851441e2e77b9c144f76ef265c65b97717d684b44bec32d7d3c12b01f45310d003bc4508b79283e2098d651cc5b2e7bc4a31d318f088fd9dd2651a0c9f448019a6033b58eb2e9910f70160af3b5a0440ba90c1711e33b2014a6223fe2437385f7066365981a95d590ac5eb285cd326a095478380c0419b9c5d06e5d6a26a690a66ad5f2026a54f4067148c1851fda4541d8f45b067a903a331694113235a9cdb06560571b6c5d299c9e41066c3a59eec2d64a19feca09e3860e922d035bcc9fa2701c36f9cced44a238550a82f221b183f0948dc814d492a782c21f8f81a9f0df9fa973bdde62770899235a2a78ba91542000e8339767f82cf984e94ba741031d17091f00e940114663bc5ed4005cce21ca41ff494a86a4cdd7f55b2e176768def405d4949469cec293e4cba929e7a33438ede5174fa32209f8e48f06c225f5ccd581e7ec22193d16000b2b60a272646fc87d516e882
def c301_0 : R (vf 301 10477 2128 14 [(0,0),(0,0),(0,2),(0,0)] [] [(10,0,k301_10)]) := cp c300_2 (by decide +kernel)
def c301_1 : R (vm 301 10477 2128 14 [(10,k301_10)] [(0,0),(1,0),(0,1),(0,0)] [(3,0,0x147e286990d9cf8a5e0e05acd1469f1dadaa184ca85df9efe7c642ab0efcadd1b047777304ee634489ea53f95f848bdb982485b713dddfb295d137505148505a14bf1812606b3b81bc40f459391e01d5e8af1e278ed834217762a57cfa3af7f350e94aed10696d4d609305c9e22b00e7a0a5a5a8fc1a5d216a2012e55b536b549d48f8239731b19121eac0906cb260221102ba08e88139670da03bad62c81441843fd444772a831460c82098ddd78386507023e441d304a89053b2e04e82d04e37184e8b21b953205f81df7ae83595f0013f5fdc45a3ff02884d50dd65e256873c9a79b4c321ea97468e47d7d18631a9ef4005059b126266027a4d651449e0e2aa41821e362ee4c01c718f5c00e2be579b73a271d637d3337a557d958c063d0a68dd981362dd02096a55211b208bc881615a1af03eac70d6ef151209c613233f9df15895f1f39f0aa6308211551f96dd91423d18c75e2e98fdf520321ece27b82516b551a9407a2bc13f5e31617dba042dcd082e743b919c9e710ebc1b163bc27874213d218c44f334cd6ca4d028323aca6550da5e0f7c854972f2589d6c7a7185e408fd8f100202a209ee95c5a4613052938e3d31b50dd9027dc0a36866a09d2cbcc44462e7e180999024d0182c60f22f576cc0e0978227a62f81fa7ba88ef1fe51de3b288ba5dbe7de39b454e8e28bd5342817777799ff1746856462988e5a0d8df11e12c02c4986e40f0b98)] [(30,2,k301_30)]) := cp c301_0 (by decide +kernel)
def c301_2 : R (vl 301 10477 2128 14 [3] [(30,k301_30)] [(0,0),(0,1),(1,0),(0,0)] [(2,1,0x38fa8578cd94f82a625451731e9f082cc944bf9b5520f269e1980ac010e620a68806f81280c0469c0a370c1c2e3452a27f0a41b481e58e6357e84964e4a5fa34b5ce9059cc3d6ad91e88fd8b3e23411b66156172707c2ec62812591ea00779db932295e00c026727d622213da4a6663069d62de5b4548c7ac4b126fbc3201f5463490a10e8914146c4ad20cf36ee53824b061a4c59d9250b89ff55908ab211df6a77a163c23c562a7d0914c05e439990d8f0d8df87ab12b5f2d4a449b35f2649a944a4285e140013bf105c28e49e613ec922670c27a7a549a06591fc72efd7bc3746381a07a3b22f89a6b56384bd85d615422f19508cec3f7166d67e73b52c258505f03e6ca468bfce57223411866424d43eb909994e82f127708632394f750df01659fa886a4c38fa29609dcd0c6c91c24699cd8f54be82abc0ea73a43322124d3c30c0c1f3c490442d9a8cb576cd5c5630f7a2b1c1e3659813434189bd23bc79c63f8fee5a14d0964a82987bccabe46d62d85349e260bdd211186d6ae1ac856f54816ba2c3c57293da17272060e941968bf24055497c8c46680cdd270b69a6c772a536441544e217441f1fe67d58bb256e36e092836894a1664a6b46990e0586e19b803d812c5e450ad41ce6a176e613192dcb7e7ee67e74c858699fed4fd85d14d05e65e6f7b74c991c148782cd802e30355a56698a11a3640725d7468d8f5a5cb4e8d2d56f1dbb0533122e),(5,3,0x69c85b22caa3617099e54a0c28ec05d49a384014092c5584a14cc4c920b9abd18a8f8123b1d5d43c458545bd75829f85e53b7a1132bb9621469080d2f2601e3d98df211d9a9a2a858366b517d5115820032867b48020e6e19120d756e0cdb8838d931548a139ef92d354811c338248dc6ca57361796886261d99c286e79a410e16d7a821b58aa102a00155685e29ec82d5d2c878617747c362a580752843e70fcf1ebc5047d6e3b6775288e5715d1659ec26f6f0d84d07747443a7a4ff5d249d368982f74100bf633d9d3079fe87a8e6d45d4e1cd919599ced219561296a41c40795b9f00c9eb6a1dc46d54152a59d1cf442bac41401406ae53a5ede2be050086a12fd4cb941784dd34d74061c380fc6483a162af7339592577dc471fa662d0549dbe9a9d0764dc00ee8f3d17362d1eed066cf8895c47170dd1dd322ba81d8e00a4b5ee648b4b4cede03a1eef134228f611a35b1044e967df8a2f348014a69663723be5e651b861dd13ac7b541107cc86e8b6e8481ddd4d1190574ccb7988b4728796d1a93ce46b08f24757036a7b3662835e494878e123deeb09955bd856510147f503343f854b87610ce3a926671a2444f6c49a104d68a6c4dacc217d4596e53d0b3a945da521a6e4c731555fb0ecdb537575a4c9c1db205edcc47818e02675e10a050987ed40f4bb67cc98017dbd40d59e88fb7629fbb9bc09963b196ab64ed8868d2ccbb8d68725843dbd4)]) := cp c301_1 (by decide +kernel)
def k302_21 := 0x1ce6be11c8ed12108db1d59f50fb5bec5808baea79370725575b07953e964ce2272a46e4e3c29678f48737beb6f079e7381e173741c2ce40a7bef8d849ce911423c845de308446b213160bb3cb2c9f8a93028b922a6c4af53da84e30661ef1e812eef273f60abfc1d93ad75246d263af24785c40d24da3c34e34a3f8977b5a52ecdb742ef735381cb78875a154d89218ef2e407b361a8c9fd1cd6c5f18af892c2fd3a01ab2ed0b0729d96396d2b1b19be1e8fbd4f071e8991932d3425db512e1191b00c4fd59d68d42e430b35ceae9c0af5f70c487c1a06ca8db6dd05c7f3e8c33630f3be55e088bc3ed35f6feee2bacc2044f28ec3c6e7d5c5bebd1318c215081b6b9dbd88e5fa61240bb3c8e866593823ab0e359200ffe62f4a33d21a2bef4ee899f0122a46502c1cfc8dd502b0c9707a379f928a43d01907a6546593aca598438b5f0d172cd3a5bcadbe2779c7604734a95
def c302_0 : R (vf 302 503 500 9 [(0,0),(1,0),(0,0),(0,3),(0,0),(1,0)] [(43,2,0x5814e60db052a1d1699da4fb3bc1c2472a0fdce707f1a2716a4180186f98fbcd42a076273bfae4e031c04614b6c6a15286b791e67f94470e52b3c04af21ece019dee9b6d6559ad588003863c1d219321c9de8ce82f65e1b64312f5ad09790de00cac2a15eacaeb36acc8799aa2f8bca01a681a7958bdd588447e395480bc0dc7450a72373f89903813749e9f3444a690c4cdbf0fb8669c1cbae743397b9de48313648004ef82f917eb6a5c77385e7019d5a6e36730437650e97b9e7c7c701edd4e99dc3264807128549ed8aded1fb74991f30a905a17417a4116670fa19b0159f9a831f55239c6c97dd563ac9a0dd2d631b4729bd3fb92dcf8bbfba4e66db0e73cc1012122695ef0d1771f446fc499501ae3b679bc702471dd5468703d8e96fed2cc6fa51f5b51c93f5ca88456bccc1e7ec2a4abef268758ea045588de8b122c8bdb0d7cadd755de06c031c4a7381bd78c3b6)] [(21,0,k302_21),(1,0,0)]) := cp c301_2 (by decide +kernel)
def c302_1 : R (vl 302 503 500 9 [43] [(21,k302_21),(1,0)] [(0,1),(1,0),(0,0),(1,0),(0,0),(0,3)] [(7,4,0x7a18c353167dc509a4c894aa6676f5638e261dd3a8d8685be437b126bcd66d4ff27d4193f4323898ac3871580ec548a808e75d6c751bd816769fc408e3e0ee8d2eee544363dd63d46a89cdd256ef91731d6d925522f87911c673228c04e07d32a6f180867278d1e5453b33df1011ac64117a75298c87346b2c45ed6d87bf616244d3abc8ff3e13236b3bedf60f6db78269d7f7d0018cc2d49a23171692c320c8e28f9acb276ecccbbabc6984cb9fa49323a955545146788672522acfd836ba6f0c51306849c96770c517e1d218820f69d852f2e3471561b8a621eb757ad38fa127e37cbce427dd4567e4293786008742bac20bce562a70fee744a7460f561c12871cdb2e8942a419079f35eefbd01c4447424df115f0bd517dec06a6651cdded736a66151a312b88b891ae619919276f78bd3999724a01a990ab1b297caa0389db3d56ec2863ba834077945ec8bf7b4479dbf)]) := cp c302_0 (by decide +kernel)
open Polynomial
@[simp] theorem force_eq {α : Type} (x : Nat) (k : Nat → α) : force x k = k x := by
  cases x <;> rfl
lemma H_eq : H = 2 ^ 64 := by decide
lemma B_eq : B = 2 ^ 128 := by decide
lemma B1_eq : B1 = B - 1 := by decide
lemma B_eq_HH : B = H * H := by decide
lemma H_pos : 0 < H := by decide
lemma B_pos : 0 < B := by decide
lemma one_lt_B : 1 < B := by decide
noncomputable def decode (p k x : Nat) : (ZMod p)[X] :=
  ∑ i ∈ Finset.range k, C ((limb x i : Nat) : ZMod p) * X ^ i
def Bounded (p k x : Nat) : Prop :=
  x < B ^ k ∧ ∀ i, limb x i < p
lemma limb_lt_B (x i : Nat) : limb x i < B := Nat.mod_lt _ B_pos
lemma limb_zero (i : Nat) : limb 0 i = 0 := by simp [limb]
lemma limb_of_lt {x k i : Nat} (hx : x < B ^ k) (hi : k ≤ i) : limb x i = 0 := by
  unfold limb
  have hle : B ^ k ≤ B ^ i := Nat.pow_le_pow_right B_pos hi
  rw [Nat.div_eq_of_lt (lt_of_lt_of_le hx hle), Nat.zero_mod]
lemma limb_div_B (x i : Nat) : limb (x / B) i = limb x (i + 1) := by
  unfold limb; rw [Nat.div_div_eq_div_mul, ← pow_succ']
lemma limb_zero_idx (x : Nat) : limb x 0 = x % B := by simp [limb]
lemma shiftLeft_128_eq (x s : Nat) : x <<< (128 * s) = x * B ^ s := by
  rw [Nat.shiftLeft_eq, B_eq, ← pow_mul]
lemma shiftRight_128_eq (x s : Nat) : x >>> (128 * s) = x / B ^ s := by
  rw [Nat.shiftRight_eq_div_pow, B_eq, ← pow_mul]
lemma land_two_pow_sub_one (x n : Nat) : Nat.land x ((1 <<< n) - 1) = x % (2 ^ n) := by
  rw [Nat.shiftLeft_eq, one_mul, Nat.land_eq, Nat.and_two_pow_sub_one_eq_mod]
lemma land_mask_128 (x s : Nat) : Nat.land x ((1 <<< (128 * s)) - 1) = x % B ^ s := by
  rw [land_two_pow_sub_one, B_eq, ← pow_mul]
lemma land_le_right (x y : Nat) : Nat.land x y ≤ y := by
  rw [Nat.land_eq]; exact Nat.and_le_right
lemma land_B_sub_one (x : Nat) : Nat.land x (B - 1) = x % B := by
  have h1 : B - 1 = (1 <<< 128) - 1 := by rw [Nat.shiftLeft_eq, one_mul, B_eq]
  rw [h1, land_two_pow_sub_one, B_eq]
lemma land_B1 (x : Nat) : Nat.land x B1 = x % B := by
  rw [B1_eq]; exact land_B_sub_one x
lemma land_shift_B1 (x k : Nat) : Nat.land (x >>> (128 * k)) B1 = limb x k := by
  rw [land_B1, shiftRight_128_eq]; rfl
lemma decode_eq_of_lt {p k k' x : Nat} (hx : x < B ^ k) (hle : k ≤ k') :
    decode p k' x = decode p k x := by
  unfold decode; symm
  apply Finset.sum_subset (Finset.range_mono hle)
  intro i _ hi
  have hki : k ≤ i := by simp only [Finset.mem_range, not_lt] at hi; exact hi
  rw [limb_of_lt hx hki]; simp
lemma decode_zero (p k : Nat) : decode p k 0 = 0 := by simp [decode, limb]
lemma decode_one {p k : Nat} (hk : 1 ≤ k) : decode p k 1 = 1 := by
  have h1 : (1 : Nat) < B ^ 1 := by simp
  rw [decode_eq_of_lt h1 hk]
  simp [decode, limb, Nat.mod_eq_of_lt one_lt_B]
lemma decode_B {p k : Nat} (hk : 2 ≤ k) : decode p k B = X := by
  have hB2 : B < B ^ 2 := by rw [sq]; exact lt_mul_of_one_lt_right B_pos one_lt_B
  rw [decode_eq_of_lt hB2 hk]
  simp [decode, Finset.sum_range_succ, limb, Nat.div_self B_pos, Nat.mod_eq_of_lt one_lt_B]
lemma limb_div_B_pow (x a i : Nat) : limb (x / B ^ a) i = limb x (a + i) := by
  unfold limb; rw [Nat.div_div_eq_div_mul, ← pow_add]
lemma limb_mod_B_pow (x a i : Nat) : limb (x % B ^ a) i = if i < a then limb x i else 0 := by
  split_ifs with h
  · unfold limb
    have hpow : B ^ a = B ^ i * B ^ (a - i) := by rw [← pow_add, Nat.add_sub_of_le (le_of_lt h)]
    have hpow2 : B ^ (a - i) = B * B ^ (a - i - 1) := by
      conv_lhs => rw [show a - i = (a - i - 1) + 1 by omega, pow_succ']
    rw [hpow, Nat.mod_mul_right_div_self, hpow2, Nat.mod_mul_right_mod]
  · apply limb_of_lt (Nat.mod_lt _ (pow_pos B_pos a)) (by omega)
lemma limb_mul_B_pow (x s i : Nat) :
    limb (x * B ^ s) i = if s ≤ i then limb x (i - s) else 0 := by
  split_ifs with h
  · unfold limb
    have hpow : B ^ i = B ^ (i - s) * B ^ s := by rw [← pow_add, Nat.sub_add_cancel h]
    rw [hpow, Nat.mul_div_mul_right _ _ (pow_pos B_pos s)]
  · unfold limb
    have hpow : B ^ s = B ^ i * B ^ (s - i) := by rw [← pow_add, Nat.add_sub_of_le (by omega)]
    have hpow2 : B ^ (s - i) = B * B ^ (s - i - 1) := by
      conv_lhs => rw [show s - i = (s - i - 1) + 1 by omega, pow_succ']
    rw [hpow, ← mul_assoc, mul_comm x (B ^ i), mul_assoc,
        Nat.mul_div_cancel_left _ (pow_pos B_pos i), hpow2, ← mul_assoc, mul_comm x B,
        mul_assoc, Nat.mul_mod_right]
lemma decode_split (p a b x : Nat) :
    decode p (a + b) x = decode p a (x % B ^ a) + X ^ a * decode p b (x / B ^ a) := by
  unfold decode
  rw [Finset.sum_range_add, Finset.mul_sum]
  congr 1
  · apply Finset.sum_congr rfl; intro i hi
    rw [Finset.mem_range] at hi; rw [limb_mod_B_pow, if_pos hi]
  · apply Finset.sum_congr rfl; intro i _
    rw [limb_div_B_pow, pow_add]; ring
lemma decode_mul_B_pow (p k s x : Nat) :
    decode p (s + k) (x * B ^ s) = X ^ s * decode p k x := by
  rw [decode_split]
  have hmod : x * B ^ s % B ^ s = 0 := Nat.mul_mod_left x (B ^ s)
  have hdiv : x * B ^ s / B ^ s = x := Nat.mul_div_cancel x (pow_pos B_pos s)
  rw [hmod, hdiv, decode_zero, zero_add]
lemma limb_add {x y : Nat} (h : ∀ i, limb x i + limb y i < B) :
    ∀ i, limb (x + y) i = limb x i + limb y i := by
  intro i
  induction i generalizing x y with
  | zero =>
    have h0 := h 0; simp only [limb_zero_idx] at h0 ⊢
    rw [Nat.add_mod, Nat.mod_eq_of_lt h0]
  | succ i ih =>
    have h0 := h 0; simp only [limb_zero_idx] at h0
    have hdiv : (x + y) / B = x / B + y / B := by
      have h1 : x = B * (x / B) + x % B := (Nat.div_add_mod x B).symm
      have h2 : y = B * (y / B) + y % B := (Nat.div_add_mod y B).symm
      calc (x + y) / B
          = (B * (x / B + y / B) + (x % B + y % B)) / B := by congr 1; rw [mul_add]; omega
        _ = (x / B + y / B) + (x % B + y % B) / B := Nat.mul_add_div B_pos _ _
        _ = x / B + y / B := by rw [Nat.div_eq_of_lt h0, add_zero]
    rw [← limb_div_B, hdiv, ih (fun j => by simpa [limb_div_B] using h (j + 1)),
        limb_div_B, limb_div_B]
lemma add_lt_B_pow {x y k : Nat} (hx : x < B ^ k) (hy : y < B ^ k)
    (h : ∀ i, limb x i + limb y i < B) : x + y < B ^ k := by
  induction k generalizing x y with
  | zero => simp only [pow_zero] at hx hy ⊢; omega
  | succ k ih =>
    have h0 : x % B + y % B < B := by simpa [limb_zero_idx] using h 0
    have hx' : x / B < B ^ k := by rw [Nat.div_lt_iff_lt_mul B_pos]; simpa [pow_succ] using hx
    have hy' : y / B < B ^ k := by rw [Nat.div_lt_iff_lt_mul B_pos]; simpa [pow_succ] using hy
    have hsum : x / B + y / B < B ^ k :=
      ih hx' hy' (fun j => by simpa [limb_div_B] using h (j + 1))
    have h1 : x = B * (x / B) + x % B := (Nat.div_add_mod x B).symm
    have h2 : y = B * (y / B) + y % B := (Nat.div_add_mod y B).symm
    have h3 : B ^ (k + 1) = B * B ^ k := by rw [pow_succ']
    nlinarith
lemma decode_add {p k x y : Nat} (h : ∀ i, limb x i + limb y i < B) :
    decode p k (x + y) = decode p k x + decode p k y := by
  unfold decode; rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro i _
  rw [limb_add h i, Nat.cast_add, map_add, add_mul]
lemma sub_limbs_aux : ∀ k x y : Nat, x < B ^ k → y < B ^ k →
    (∀ i, limb y i ≤ limb x i) →
    y ≤ x ∧ x - y < B ^ k ∧ ∀ i, limb (x - y) i = limb x i - limb y i
  | 0, x, y, hx, hy, _ => by
    simp only [pow_zero] at hx hy
    have hx0 : x = 0 := by omega
    have hy0 : y = 0 := by omega
    subst hx0; subst hy0
    exact ⟨le_refl 0, by simp, fun i => by simp [limb]⟩
  | k + 1, x, y, hx, hy, hle => by
    have h0 : y % B ≤ x % B := by simpa [limb_zero_idx] using hle 0
    have hx' : x / B < B ^ k := by rw [Nat.div_lt_iff_lt_mul B_pos]; simpa [pow_succ] using hx
    have hy' : y / B < B ^ k := by rw [Nat.div_lt_iff_lt_mul B_pos]; simpa [pow_succ] using hy
    have ih := sub_limbs_aux k (x / B) (y / B) hx' hy' (fun j => by simpa [limb_div_B] using hle (j + 1))
    obtain ⟨hdy, hlt', hlimb'⟩ := ih
    have h1 : x = B * (x / B) + x % B := (Nat.div_add_mod x B).symm
    have h2 : y = B * (y / B) + y % B := (Nat.div_add_mod y B).symm
    have hyx : y ≤ x := by nlinarith
    have hsub_eq : x - y = B * (x / B - y / B) + (x % B - y % B) := by
      have hmul : B * (x / B - y / B) = B * (x / B) - B * (y / B) := Nat.mul_sub_left_distrib B _ _
      have hB1 : B * (y / B) ≤ B * (x / B) := Nat.mul_le_mul_left B hdy
      omega
    have hrm_lt : x % B - y % B < B := lt_of_le_of_lt (Nat.sub_le _ _) (Nat.mod_lt _ B_pos)
    have hsub_div : (x - y) / B = x / B - y / B := by
      rw [hsub_eq, Nat.mul_add_div B_pos, Nat.div_eq_of_lt hrm_lt, add_zero]
    have hsub_mod : (x - y) % B = x % B - y % B := by
      rw [hsub_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt hrm_lt]
    refine ⟨hyx, ?_, ?_⟩
    · have h3 : B ^ (k + 1) = B * B ^ k := by rw [pow_succ']
      nlinarith
    · intro i
      cases i with
      | zero => simpa [limb_zero_idx] using hsub_mod
      | succ i => rw [← limb_div_B, hsub_div, hlimb' i, limb_div_B, limb_div_B]
lemma decode_sub {p k x y : Nat} (hx : x < B ^ k) (hy : y < B ^ k)
    (h : ∀ i, limb y i ≤ limb x i) :
    decode p k (x - y) = decode p k x - decode p k y := by
  have hsub := (sub_limbs_aux k x y hx hy h).2.2
  unfold decode; rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl; intro i _
  rw [hsub i, Nat.cast_sub (h i), map_sub, sub_mul]
lemma limb_mul_scalar {c x : Nat} (h : ∀ i, c * limb x i < B) :
    ∀ i, limb (c * x) i = c * limb x i := by
  intro i
  induction i generalizing x with
  | zero =>
    have h0 : c * (x % B) < B := by simpa [limb_zero_idx] using h 0
    have h1 : x = B * (x / B) + x % B := (Nat.div_add_mod x B).symm
    have h2 : c * x = B * (c * (x / B)) + c * (x % B) := by
      calc c * x = c * (B * (x / B) + x % B) := by rw [← h1]
        _ = B * (c * (x / B)) + c * (x % B) := by ring
    simp only [limb_zero_idx]; rw [h2, Nat.mul_add_mod, Nat.mod_eq_of_lt h0]
  | succ i ih =>
    have h0 : c * (x % B) < B := by simpa [limb_zero_idx] using h 0
    have h1 : x = B * (x / B) + x % B := (Nat.div_add_mod x B).symm
    have h2 : c * x = B * (c * (x / B)) + c * (x % B) := by
      calc c * x = c * (B * (x / B) + x % B) := by rw [← h1]
        _ = B * (c * (x / B)) + c * (x % B) := by ring
    have hdiv : (c * x) / B = c * (x / B) := by
      rw [h2, Nat.mul_add_div B_pos, Nat.div_eq_of_lt h0, add_zero]
    rw [← limb_div_B, hdiv, ih (fun j => by simpa [limb_div_B] using h (j + 1)), limb_div_B]
lemma mul_scalar_lt_B_pow {c x k : Nat} (hx : x < B ^ k) (h : ∀ i, c * limb x i < B) :
    c * x < B ^ k := by
  induction k generalizing x with
  | zero =>
    simp only [pow_zero] at hx ⊢
    have hx0 : x = 0 := by omega
    subst hx0; simp
  | succ k ih =>
    have h0 : c * (x % B) < B := by simpa [limb_zero_idx] using h 0
    have hx' : x / B < B ^ k := by rw [Nat.div_lt_iff_lt_mul B_pos]; simpa [pow_succ] using hx
    have hrec : c * (x / B) < B ^ k := ih hx' (fun j => by simpa [limb_div_B] using h (j + 1))
    have h1 : x = B * (x / B) + x % B := (Nat.div_add_mod x B).symm
    have h2 : c * x = B * (c * (x / B)) + c * (x % B) := by
      calc c * x = c * (B * (x / B) + x % B) := by rw [← h1]
        _ = B * (c * (x / B)) + c * (x % B) := by ring
    have h3 : B ^ (k + 1) = B * B ^ k := by rw [pow_succ']
    nlinarith
lemma decode_mul_scalar {p k c x : Nat} (h : ∀ i, c * limb x i < B) :
    decode p k (c * x) = C (c : ZMod p) * decode p k x := by
  unfold decode; rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro i _
  rw [limb_mul_scalar h i, Nat.cast_mul, map_mul, mul_assoc]
lemma decode_mul_aux (p : Nat) : ∀ kx ky x y mx my : Nat,
    x < B ^ kx → y < B ^ ky →
    (∀ i, limb x i < mx) → (∀ i, limb y i < my) →
    kx * mx * my < B →
    x * y < B ^ (kx + ky) ∧
    (∀ i, limb (x * y) i ≤ kx * mx * my) ∧
    decode p (kx + ky) (x * y) = decode p kx x * decode p ky y
  | 0, ky, x, y, _, _, hx, _, _, _, _ => by
    simp only [pow_zero] at hx
    have hx0 : x = 0 := by omega
    subst hx0
    exact ⟨by simp [pow_pos B_pos], fun i => by simp [limb], by simp [decode_zero]⟩
  | kx + 1, ky, x, y, mx, my, hx, hy, hmx, hmy, hbound => by
    have hx' : x / B < B ^ kx := by rw [Nat.div_lt_iff_lt_mul B_pos]; simpa [pow_succ] using hx
    have hmx' : ∀ i, limb (x / B) i < mx := fun i => by simpa [limb_div_B] using hmx (i + 1)
    have hbound' : kx * mx * my < B :=
      lt_of_le_of_lt (Nat.mul_le_mul_right my (Nat.mul_le_mul_right mx (Nat.le_succ kx))) hbound
    have ih := decode_mul_aux p kx ky (x / B) y mx my hx' hy hmx' hmy hbound'
    obtain ⟨hxy_lt, hxy_limb, hxy_dec⟩ := ih
    have h0_lt : x % B < mx := by simpa [limb_zero_idx] using hmx 0
    have hsc_bound : ∀ i, (x % B) * limb y i < B := fun i => by
      have h1 : (x % B) * limb y i ≤ mx * my := Nat.mul_le_mul (le_of_lt h0_lt) (le_of_lt (hmy i))
      have h2 : mx * my ≤ (kx + 1) * mx * my := by
        calc mx * my = 1 * mx * my := by ring
          _ ≤ (kx + 1) * mx * my := Nat.mul_le_mul_right my (Nat.mul_le_mul_right mx (Nat.succ_pos kx))
      exact lt_of_le_of_lt (le_trans h1 h2) hbound
    have hsc_lt : (x % B) * y < B ^ ky := mul_scalar_lt_B_pow hy hsc_bound
    have hsc_lt' : (x % B) * y < B ^ (kx + 1 + ky) :=
      lt_of_lt_of_le hsc_lt (Nat.pow_le_pow_right B_pos (by omega))
    have hsh_lt : (x / B) * y * B < B ^ (kx + 1 + ky) := by
      have : B ^ (kx + 1 + ky) = B ^ (kx + ky) * B := by
        rw [show kx + 1 + ky = (kx + ky) + 1 by omega, pow_succ]
      rw [this]; exact Nat.mul_lt_mul_of_pos_right hxy_lt B_pos
    have hadd_bound : ∀ i, limb ((x % B) * y) i + limb (((x / B) * y) * B) i < B := fun i => by
      rw [limb_mul_scalar hsc_bound i]
      have h1 : (x % B) * limb y i ≤ mx * my := Nat.mul_le_mul (le_of_lt h0_lt) (le_of_lt (hmy i))
      have h2 : limb (((x / B) * y) * B) i ≤ kx * mx * my := by
        have hB1 : ((x / B) * y) * B = ((x / B) * y) * B ^ 1 := by simp
        rw [hB1, limb_mul_B_pow]; split_ifs
        · exact hxy_limb _
        · exact Nat.zero_le _
      have h3 : mx * my + kx * mx * my = (kx + 1) * mx * my := by ring
      omega
    have hdecomp : x * y = (x % B) * y + ((x / B) * y) * B := by
      have h1 : x = x % B + (x / B) * B := by have := Nat.div_add_mod x B; linarith
      calc x * y = (x % B + (x / B) * B) * y := by rw [← h1]
        _ = (x % B) * y + ((x / B) * y) * B := by ring
    refine ⟨?_, ?_, ?_⟩
    · rw [hdecomp]; exact add_lt_B_pow hsc_lt' hsh_lt hadd_bound
    · intro i
      rw [hdecomp, limb_add hadd_bound i, limb_mul_scalar hsc_bound i]
      have h1 : (x % B) * limb y i ≤ mx * my := Nat.mul_le_mul (le_of_lt h0_lt) (le_of_lt (hmy i))
      have h2 : limb (((x / B) * y) * B) i ≤ kx * mx * my := by
        have hB1 : ((x / B) * y) * B = ((x / B) * y) * B ^ 1 := by simp
        rw [hB1, limb_mul_B_pow]; split_ifs
        · exact hxy_limb _
        · exact Nat.zero_le _
      have h3 : mx * my + kx * mx * my = (kx + 1) * mx * my := by ring
      omega
    · rw [hdecomp, decode_add hadd_bound, decode_eq_of_lt hsc_lt (by omega : ky ≤ kx + 1 + ky),
          decode_mul_scalar hsc_bound]
      have hsh_dec : decode p (kx + 1 + ky) (((x / B) * y) * B) = X * decode p (kx + ky) ((x / B) * y) := by
        have h1 : kx + 1 + ky = 1 + (kx + ky) := by omega
        rw [h1]; simpa [pow_one] using decode_mul_B_pow p (kx + ky) 1 ((x / B) * y)
      rw [hsh_dec, hxy_dec]
      have hx_dec : decode p (kx + 1) x = C ((x % B : Nat) : ZMod p) + X * decode p kx (x / B) := by
        have h1 : kx + 1 = 1 + kx := by omega
        rw [h1, decode_split]; simp [decode, limb, pow_one]
      rw [hx_dec]; ring
lemma shiftLeft_one_128 (k : Nat) : 1 <<< (128 * k) = B ^ k := by
  rw [Nat.shiftLeft_eq, one_mul, B_eq, ← pow_mul]
lemma sum_B_pow_mul (k : Nat) : (B - 1) * (∑ i ∈ Finset.range k, B ^ i) = B ^ k - 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    have h1 : 1 ≤ B ^ k := pow_pos B_pos k
    have h2 : (B - 1) * B ^ k = B ^ (k + 1) - B ^ k := by
      rw [pow_succ', Nat.mul_sub_right_distrib, one_mul]
    have h3 : B ^ k ≤ B ^ (k + 1) := Nat.pow_le_pow_right B_pos (Nat.le_succ k)
    omega
lemma mkOnes_eq_sum (k : Nat) : mkOnes k = ∑ i ∈ Finset.range k, B ^ i := by
  unfold mkOnes
  rw [shiftLeft_one_128, ← sum_B_pow_mul, Nat.mul_div_cancel_left _ (by decide : 0 < B - 1)]
lemma mkOnes_lt (k : Nat) : mkOnes k < B ^ k := by
  rw [mkOnes_eq_sum]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, pow_succ']
    have h2B : 2 ≤ B := by decide
    have hpos : 0 < B ^ k := pow_pos B_pos k
    nlinarith
lemma limb_mkOnes (k i : Nat) : limb (mkOnes k) i = if i < k then 1 else 0 := by
  induction k generalizing i with
  | zero => simp [mkOnes_eq_sum, limb]
  | succ k ih =>
    have hsum : mkOnes (k + 1) = mkOnes k + B ^ k := by
      rw [mkOnes_eq_sum, Finset.sum_range_succ, ← mkOnes_eq_sum]
    have hBk : ∀ j, limb (B ^ k) j = if j = k then 1 else 0 := fun j => by
      have := limb_mul_B_pow 1 k j; rw [one_mul] at this; rw [this]
      by_cases hjk : j = k
      · subst hjk; simp [limb, Nat.mod_eq_of_lt one_lt_B]
      · split_ifs with hle
        · have h1 : (1 : Nat) < B ^ 1 := by simp
          rw [limb_of_lt h1 (by omega : 1 ≤ j - k)]
        · rfl
    have hadd : ∀ j, limb (mkOnes k) j + limb (B ^ k) j < B := fun j => by
      rw [ih j, hBk j]; split_ifs <;> decide
    rw [hsum, limb_add hadd i, ih i, hBk i]
    by_cases hik : i < k
    · have hne : i ≠ k := by omega
      have hlt1 : i < k + 1 := by omega
      simp [hik, hne, hlt1]
    · by_cases heq : i = k
      · subst heq; simp
      · have : ¬ i < k + 1 := by omega
        simp [hik, heq, this]
lemma decode_pad (p k c : Nat) (hc : c < B) (hdiv : p ∣ c) :
    decode p k (c * mkOnes k) = 0 := by
  have hsc : ∀ i, c * limb (mkOnes k) i < B := fun i => by rw [limb_mkOnes]; split_ifs <;> omega
  rw [decode_mul_scalar hsc]; obtain ⟨m, rfl⟩ := hdiv; simp
lemma limb_testBit (x i t : Nat) :
    (limb x i).testBit t = (decide (t < 128) && x.testBit (128 * i + t)) := by
  unfold limb
  rw [B_eq, ← pow_mul, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, add_comm t (128 * i)]
lemma testBit_of_limb (x n : Nat) :
    x.testBit n = (limb x (n / 128)).testBit (n % 128) := by
  rw [limb_testBit]
  have hlt : n % 128 < 128 := Nat.mod_lt _ (by decide)
  have hdm : 128 * (n / 128) + n % 128 = n := Nat.div_add_mod n 128
  simp [hlt, hdm]
lemma limb_land_mask14 (x k i : Nat) :
    limb (Nat.land x (16383 * mkOnes k)) i < 16384 := by
  have hsc : ∀ j, 16383 * limb (mkOnes k) j < B := fun j => by rw [limb_mkOnes]; split_ifs <;> decide
  have hlt : limb (Nat.land x (16383 * mkOnes k)) i ≤ 16383 := by
    have hle : limb (Nat.land x (16383 * mkOnes k)) i =
        Nat.land (limb x i) (limb (16383 * mkOnes k) i) := by
      apply Nat.eq_of_testBit_eq; intro t
      rw [limb_testBit, Nat.land_eq, Nat.testBit_land, Nat.land_eq, Nat.testBit_land,
          limb_testBit, limb_testBit]
      cases decide (t < 128) <;> simp
    rw [hle, limb_mul_scalar hsc i, limb_mkOnes]
    split_ifs
    · rw [mul_one]; exact land_le_right _ _
    · simp
  omega
lemma limb_land_shiftRight_mask64 {x k : Nat} (hx : x < B ^ k) (i : Nat) :
    limb (Nat.land (x >>> 64) ((H - 1) * mkOnes k)) i = limb x i / H := by
  apply Nat.eq_of_testBit_eq; intro t
  have hmask : ∀ n, ((H - 1) * mkOnes k).testBit n = (decide (n / 128 < k) && decide (n % 128 < 64)) := by
    intro n; rw [testBit_of_limb]
    have hsc : ∀ j, (H - 1) * limb (mkOnes k) j < B := fun j => by rw [limb_mkOnes]; split_ifs <;> decide
    rw [limb_mul_scalar hsc, limb_mkOnes]
    split_ifs with hlt
    · rw [mul_one, H_eq, Nat.testBit_two_pow_sub_one]; simp [hlt]
    · simp [hlt]
  rw [limb_testBit, Nat.land_eq, Nat.testBit_land, Nat.testBit_shiftRight]
  conv_rhs => rw [H_eq, Nat.testBit_div_two_pow, limb_testBit]
  by_cases ht128 : t < 128
  · have hdiv : (128 * i + t) / 128 = i := by omega
    have hmod : (128 * i + t) % 128 = t := by omega
    rw [hmask, hdiv, hmod]
    by_cases ht64 : t < 64
    · have hadd : 64 + (128 * i + t) = 128 * i + (t + 64) := by omega
      have ht64_128 : t + 64 < 128 := by omega
      by_cases hik : i < k
      · simp [ht128, ht64, hik, ht64_128, hadd]
      · have hzero : x.testBit (128 * i + (t + 64)) = false := by
          apply Nat.testBit_lt_two_pow
          calc x < B ^ k := hx
            _ = 2 ^ (128 * k) := by rw [B_eq, ← pow_mul]
            _ ≤ 2 ^ (128 * i + (t + 64)) := Nat.pow_le_pow_right (by decide) (by omega)
        simp [ht128, ht64, hik, ht64_128, hadd, hzero]
    · have : ¬ t + 64 < 128 := by omega
      simp [ht128, ht64, this]
  · have : ¬ t + 64 < 128 := by omega
    simp [ht128, this]
lemma limb_land_shiftRight_ones {x k : Nat} (hx : x < B ^ k) (i : Nat) :
    limb (Nat.land (x >>> 64) (mkOnes k)) i = (limb x i / H) % 2 := by
  apply Nat.eq_of_testBit_eq; intro t
  rw [limb_testBit, Nat.land_eq, Nat.testBit_land, Nat.testBit_shiftRight]
  have hmask : ∀ n, (mkOnes k).testBit n = (decide (n / 128 < k) && decide (n % 128 = 0)) := by
    intro n; rw [testBit_of_limb, limb_mkOnes]
    split_ifs with hlt
    · cases hm : n % 128 with
      | zero => simp [hlt]
      | succ m =>
        simp only [hlt, decide_true, Bool.true_and, Nat.succ_ne_zero, decide_false]
        apply Nat.testBit_lt_two_pow
        calc (1 : Nat) < 2 ^ 1 := by decide
          _ ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by decide) (by omega)
    · simp [hlt]
  by_cases ht0 : t = 0
  · subst ht0
    have hdiv : (128 * i + 0) / 128 = i := by omega
    have hmod : (128 * i + 0) % 128 = 0 := by omega
    rw [hmask, hdiv, hmod]
    have hrhs : ((limb x i / H) % 2).testBit 0 = (limb x i).testBit 64 := by
      rw [H_eq, Nat.testBit_zero, Nat.mod_mod, ← Nat.testBit_zero, Nat.testBit_div_two_pow]
    rw [hrhs, limb_testBit]
    have hadd : 64 + 128 * i = 128 * i + 64 := by omega
    by_cases hik : i < k
    · simp [hik, hadd]
    · have hzero : x.testBit (128 * i + 64) = false := by
        apply Nat.testBit_lt_two_pow
        calc x < B ^ k := hx
          _ = 2 ^ (128 * k) := by rw [B_eq, ← pow_mul]
          _ ≤ 2 ^ (128 * i + 64) := Nat.pow_le_pow_right (by decide) (by omega)
      simp [hik, hadd, hzero]
  · have hrhs : ((limb x i / H) % 2).testBit t = false := by
      apply Nat.testBit_lt_two_pow
      calc (limb x i / H) % 2 < 2 := Nat.mod_lt _ (by decide)
        _ = 2 ^ 1 := by simp
        _ ≤ 2 ^ t := Nat.pow_le_pow_right (by decide) (by omega)
    rw [hrhs]
    by_cases ht128 : t < 128
    · have hmod : (128 * i + t) % 128 = t := by omega
      rw [hmask, hmod]; simp [ht128, ht0]
    · simp [ht128]
lemma barrett_scalar_bounds {p c : Nat} (hp : 0 < p) (_hpH : p < H / 4) (hc : c < H / 2) :
    let mu := H / p
    let q := (c * mu) / H
    p * q ≤ c ∧ c - p * q < 2 * p := by
  intro mu q
  have h1 : mu * p ≤ H := Nat.div_mul_le_self H p
  have h2 : H < (mu + 1) * p := by
    have hdm : p * mu + H % p = H := Nat.div_add_mod H p
    have hm : H % p < p := Nat.mod_lt H hp
    nlinarith
  have hq_le : q * H ≤ c * mu := Nat.div_mul_le_self (c * mu) H
  have hq_gt : c * mu < (q + 1) * H := by
    have hdm2 : H * q + c * mu % H = c * mu := Nat.div_add_mod (c * mu) H
    have hm : c * mu % H < H := Nat.mod_lt (c * mu) H_pos
    nlinarith
  constructor
  · have hmul : (p * q) * H ≤ c * H := by
      calc (p * q) * H = p * (q * H) := by ring
        _ ≤ p * (c * mu) := Nat.mul_le_mul_left p hq_le
        _ = c * (mu * p) := by ring
        _ ≤ c * H := Nat.mul_le_mul_left c h1
    exact Nat.le_of_mul_le_mul_right hmul H_pos
  · by_cases hc0 : c = 0
    · subst hc0; simp [hp]
    · have hcpos : 0 < c := Nat.pos_of_ne_zero hc0
      have hcH_lt : c < H := by unfold H at hc ⊢; omega
      have hmul : c * H < (p * q + 2 * p) * H := by
        have hcH : c * p < H * p := Nat.mul_lt_mul_of_pos_right hcH_lt hp
        calc c * H < c * ((mu + 1) * p) := Nat.mul_lt_mul_of_pos_left h2 hcpos
          _ = p * (c * mu) + c * p := by ring
          _ < p * ((q + 1) * H) + H * p := by nlinarith
          _ = (p * q + 2 * p) * H := by ring
      have hlt : c < p * q + 2 * p := Nat.lt_of_mul_lt_mul_right hmul
      omega
lemma swarModLazy_sound {p k c : Nat} (hp : 0 < p) (hpH : p < H / 4)
    (hc_lt : c < B ^ k) (hc_limb : ∀ i, limb c i < H / 2) :
    let mu := H / p
    let mask64 := (H - 1) * mkOnes k
    let r := swarModLazy p mu mask64 c
    r < B ^ k ∧ (∀ i, limb r i < 2 * p) ∧ decode p k r = decode p k c := by
  intro mu mask64 r
  have hmu_le : mu ≤ H := Nat.div_le_self H p
  have hcm_bound : ∀ i, mu * limb c i < B := fun i => by
    have hi : limb c i < H := by have := hc_limb i; unfold H at *; omega
    rw [B_eq_HH]
    calc mu * limb c i ≤ H * limb c i := Nat.mul_le_mul_right _ hmu_le
      _ < H * H := Nat.mul_lt_mul_of_pos_left hi H_pos
  have hcm_lt : c * mu < B ^ k := by rw [mul_comm]; exact mul_scalar_lt_B_pow hc_lt hcm_bound
  set q := Nat.land ((c * mu) >>> 64) mask64
  have hq_limb : ∀ i, limb q i = (limb c i * mu) / H := fun i => by
    rw [limb_land_shiftRight_mask64 hcm_lt i, mul_comm c mu, limb_mul_scalar hcm_bound i, mul_comm mu]
  have hq_lt : q < B ^ k := by
    apply Nat.lt_of_le_of_lt (land_le_right _ _)
    have hsc : ∀ j, (H - 1) * limb (mkOnes k) j < B := fun j => by rw [limb_mkOnes]; split_ifs <;> decide
    exact mul_scalar_lt_B_pow (mkOnes_lt k) hsc
  have hpq_bound : ∀ i, p * limb q i < B := fun i => by
    rw [hq_limb i]
    have hle := (barrett_scalar_bounds hp hpH (hc_limb i)).1
    have hi : limb c i < H := by have := hc_limb i; unfold H at *; omega
    have hHB : H < B := by decide
    exact lt_trans (lt_of_le_of_lt hle hi) hHB
  have hpq_lt : p * q < B ^ k := mul_scalar_lt_B_pow hq_lt hpq_bound
  have hpq_le : ∀ i, limb (p * q) i ≤ limb c i := fun i => by
    rw [limb_mul_scalar hpq_bound i, hq_limb i]
    exact (barrett_scalar_bounds hp hpH (hc_limb i)).1
  have hsub := sub_limbs_aux k c (p * q) hc_lt hpq_lt hpq_le
  have hr_eq : r = c - p * q := by simp [r, swarModLazy, q]
  rw [hr_eq]
  refine ⟨hsub.2.1, ?_, ?_⟩
  · intro i; rw [hsub.2.2 i, limb_mul_scalar hpq_bound i, hq_limb i]
    exact (barrett_scalar_bounds hp hpH (hc_limb i)).2
  · rw [decode_sub hc_lt hpq_lt hpq_le, decode_mul_scalar hpq_bound]; simp
lemma swarSubP_sound {p k r1 : Nat} (hp : 0 < p) (hpH : p < H / 4)
    (hr1_lt : r1 < B ^ k) (hr1_limb : ∀ i, limb r1 i < 2 * p) :
    let ones := mkOnes k
    let hpOnes := (H - p) * ones
    let r := swarSubP p hpOnes ones r1
    Bounded p k r ∧ decode p k r = decode p k r1 := by
  intro ones hpOnes r
  have hHp_bound : ∀ i, (H - p) * limb ones i < B := fun i => by
    rw [limb_mkOnes]; split_ifs <;> (unfold B H at *; omega)
  have hHp_lt : hpOnes < B ^ k := mul_scalar_lt_B_pow (mkOnes_lt k) hHp_bound
  have hadd_bound : ∀ i, limb r1 i + limb hpOnes i < B := fun i => by
    rw [limb_mul_scalar hHp_bound i, limb_mkOnes]
    have := hr1_limb i; split_ifs <;> (unfold B H at *; omega)
  have hy_lt : r1 + hpOnes < B ^ k := add_lt_B_pow hr1_lt hHp_lt hadd_bound
  set cy := Nat.land ((r1 + hpOnes) >>> 64) ones
  have hcy_limb : ∀ i, limb cy i = if limb r1 i < p then 0 else 1 := fun i => by
    rw [limb_land_shiftRight_ones hy_lt i, limb_add hadd_bound i,
        limb_mul_scalar hHp_bound i, limb_mkOnes]
    have hri := hr1_limb i
    by_cases hik : i < k
    · simp only [hik, ↓reduceIte, mul_one]
      by_cases hlt : limb r1 i < p
      · simp only [hlt, ↓reduceIte]
        have h1 : limb r1 i + (H - p) < H := by omega
        rw [Nat.div_eq_of_lt h1]
      · simp only [hlt, ↓reduceIte]
        have h1 : limb r1 i + (H - p) = H + (limb r1 i - p) := by omega
        have h2 : limb r1 i - p < H := by omega
        rw [h1, Nat.add_div_left _ H_pos, Nat.div_eq_of_lt h2]
    · have h0 : limb r1 i = 0 := limb_of_lt hr1_lt (by omega)
      simp [hik, h0, hp]
  have hcy_lt : cy < B ^ k := lt_of_le_of_lt (land_le_right _ _) (mkOnes_lt k)
  have hpcy_bound : ∀ i, p * limb cy i < B := fun i => by
    rw [hcy_limb i]; split_ifs <;> (unfold B H at *; nlinarith)
  have hpcy_lt : p * cy < B ^ k := mul_scalar_lt_B_pow hcy_lt hpcy_bound
  have hpcy_le : ∀ i, limb (p * cy) i ≤ limb r1 i := fun i => by
    rw [limb_mul_scalar hpcy_bound i, hcy_limb i]
    split_ifs with hlt
    · simp
    · omega
  have hsub := sub_limbs_aux k r1 (p * cy) hr1_lt hpcy_lt hpcy_le
  have hr_eq : r = r1 - p * cy := by simp [r, swarSubP, cy]
  rw [hr_eq]
  refine ⟨⟨hsub.2.1, ?_⟩, ?_⟩
  · intro i; rw [hsub.2.2 i, limb_mul_scalar hpcy_bound i, hcy_limb i]
    have := hr1_limb i; split_ifs <;> omega
  · rw [decode_sub hr1_lt hpcy_lt hpcy_le, decode_mul_scalar hpcy_bound]; simp
lemma swarModExact_sound {p k c : Nat} (hp : 0 < p) (hpH : p < H / 4)
    (hc_lt : c < B ^ k) (hc_limb : ∀ i, limb c i < H / 2) :
    let mu := H / p
    let ones := mkOnes k
    let mask64 := (H - 1) * ones
    let hpOnes := (H - p) * ones
    let r := swarModExact p mu mask64 ones hpOnes c
    Bounded p k r ∧ decode p k r = decode p k c := by
  intro mu ones mask64 hpOnes r
  have hlazy := swarModLazy_sound hp hpH hc_lt hc_limb
  dsimp only at hlazy
  set q := Nat.land ((c * mu) >>> 64) mask64
  set r1 := c - p * q
  have hr1_eq : r1 = swarModLazy p mu mask64 c := by simp [r1, swarModLazy, q]
  rw [← hr1_eq] at hlazy
  have hsub := swarSubP_sound hp hpH hlazy.1 hlazy.2.1
  dsimp only at hsub
  have hr_eq : r = swarSubP p hpOnes ones r1 := by simp [r, swarModExact, r1, q]
  rw [hr_eq]
  exact ⟨hsub.1, by rw [hsub.2, hlazy.2.2]⟩
lemma comp_X_pow_prime {p : Nat} [Fact p.Prime] (f : (ZMod p)[X]) :
    f.comp (X ^ p) = f ^ p := by
  induction f using Polynomial.induction_on' with
  | add a b ha hb => rw [Polynomial.add_comp, ha, hb, add_pow_char]
  | monomial n c =>
    rw [Polynomial.monomial_comp, ← Polynomial.C_mul_X_pow_eq_monomial, mul_pow, ← C_pow,
        ZMod.pow_card, ← pow_mul, ← pow_mul, mul_comm p n]
lemma comp_X_pow_prime_pow {p : Nat} [Fact p.Prime] (f : (ZMod p)[X]) (k : Nat) :
    f.comp (X ^ (p ^ k)) = f ^ (p ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_mul, ← Polynomial.X_pow_comp, ← Polynomial.comp_assoc,
        comp_X_pow_prime, Polynomial.pow_comp, ih, ← pow_mul]
lemma dvd_comp_sub_comp {R : Type*} [CommRing R] (f g a b : R[X])
    (h : f ∣ a - b) : f ∣ g.comp a - g.comp b := by
  induction g using Polynomial.induction_on' with
  | add u v hu hv => rw [Polynomial.add_comp, Polynomial.add_comp, add_sub_add_comm]; exact dvd_add hu hv
  | monomial n c =>
    simp only [Polynomial.monomial_comp, ← mul_sub]
    exact dvd_mul_of_dvd_right (dvd_trans h (sub_dvd_pow_sub_pow a b n)) _
lemma comp_frob_mod {p : Nat} [Fact p.Prime] {f ha hb : (ZMod p)[X]} {a b : Nat}
    (h1 : f ∣ ha - X ^ (p ^ a)) (h2 : f ∣ hb - X ^ (p ^ b)) :
    f ∣ ha.comp hb - X ^ (p ^ (a + b)) := by
  have h3 : f ∣ ha.comp hb - ha.comp (X ^ (p ^ b)) := dvd_comp_sub_comp f ha hb _ h2
  obtain ⟨q, hq⟩ := h1
  have h4 : ha.comp (X ^ (p ^ b)) = X ^ (p ^ (a + b)) + q.comp (X ^ (p ^ b)) * f ^ (p ^ b) := by
    have heq : ha = X ^ (p ^ a) + f * q := eq_add_of_sub_eq' hq
    rw [heq, Polynomial.add_comp, Polynomial.mul_comp, Polynomial.X_pow_comp,
        comp_X_pow_prime_pow, ← pow_mul, ← pow_add, add_comm b a, mul_comm (f ^ (p ^ b))]
  have h5 : f ∣ ha.comp (X ^ (p ^ b)) - X ^ (p ^ (a + b)) := by
    rw [h4, add_sub_cancel_left]
    exact dvd_mul_of_dvd_right (dvd_pow_self f (pow_ne_zero b (Fact.out : p.Prime).ne_zero)) _
  have := dvd_add h3 h5; rwa [sub_add_sub_cancel] at this
theorem rabin_irreducible {p : Nat} [Fact p.Prime] {f : (ZMod p)[X]}
    (hd : 1 ≤ f.natDegree) (hmon : f.Monic)
    (hfrob : f ∣ X ^ (p ^ f.natDegree) - X)
    (hcop : ∀ q : Nat, q.Prime → q ∣ f.natDegree →
      ∀ g : (ZMod p)[X], Irreducible g → g ∣ f → g ∣ X ^ (p ^ (f.natDegree / q)) - X → False) :
    Irreducible f := by
  have hf0 : f ≠ 0 := hmon.ne_zero
  have hfnu : ¬ IsUnit f := by intro hu; have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega
  obtain ⟨g, hg, hgf⟩ := WfDvdMonoid.exists_irreducible_factor hfnu hf0
  have hgdvd_frob : g ∣ X ^ (Nat.card (ZMod p)) ^ f.natDegree - X := by
    rw [Nat.card_zmod]; exact dvd_trans hgf hfrob
  have hdeg_dvd : g.natDegree ∣ f.natDegree :=
    hg.natDegree_dvd_of_dvd_X_pow_card_pow_sub_X hgdvd_frob
  have hg_pos : 0 < g.natDegree := hg.natDegree_pos
  have hg_le : g.natDegree ≤ f.natDegree := Nat.le_of_dvd (by omega) hdeg_dvd
  by_cases hlt : g.natDegree < f.natDegree
  · exfalso
    obtain ⟨m, hm⟩ := hdeg_dvd
    have hm1 : 1 < m := by nlinarith
    obtain ⟨q, hq, hqm⟩ := Nat.exists_prime_and_dvd (by omega : m ≠ 1)
    have hqd : q ∣ f.natDegree := by rw [hm]; exact dvd_mul_of_dvd_right hqm _
    have hgd_dq : g.natDegree ∣ f.natDegree / q := by
      obtain ⟨r, rfl⟩ := hqm
      have : f.natDegree / q = g.natDegree * r := by
        rw [hm, mul_comm q r, ← mul_assoc, Nat.mul_div_cancel _ hq.pos]
      rw [this]; exact dvd_mul_right _ _
    have hgdvd_sub : g ∣ X ^ (p ^ (f.natDegree / q)) - X := by
      have := (hg.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X (n := f.natDegree / q)).mp hgd_dq
      rwa [Nat.card_zmod] at this
    exact hcop q hq hqd g hg hgf hgdvd_sub
  · have hdeg_eq : g.natDegree = f.natDegree := by omega
    obtain ⟨u, rfl⟩ := hgf
    have hu0 : u ≠ 0 := right_ne_zero_of_mul hf0
    have hg0 : g ≠ 0 := hg.ne_zero
    have hdu : u.natDegree = 0 := by have := Polynomial.natDegree_mul hg0 hu0; omega
    have hu_unit : IsUnit u := by
      rw [Polynomial.eq_C_of_natDegree_eq_zero hdu]
      have hcoeff : u.coeff 0 ≠ 0 := by
        intro hc; apply hu0; rw [Polynomial.eq_C_of_natDegree_eq_zero hdu, hc, map_zero]
      exact Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hcoeff)
    exact (associated_mul_unit_right g u hu_unit).irreducible hg
lemma noDivInner_sound {p : Nat} : ∀ k d : Nat,
    let res := noDivInner p k d
    res.1 = true → Odd d →
    (∀ m, d ≤ m → m < res.2 → Odd m → ¬ m ∣ p) ∧ (res.2 * res.2 > p ∨ Odd res.2)
  | 0, d, _, hodd => by dsimp only [noDivInner]; exact ⟨fun _ h1 h2 => by omega, Or.inr hodd⟩
  | k + 1, d, hres, hodd => by
    dsimp only [noDivInner] at hres ⊢
    by_cases hsq : d * d > p
    · simp only [hsq, ↓reduceIte]; exact ⟨fun _ h1 h2 => by omega, Or.inl trivial⟩
    · simp only [hsq, ↓reduceIte] at hres ⊢
      by_cases hmod : (p % d == 0) = true
      · simp [hmod] at hres
      · simp only [hmod, Bool.false_eq_true, ↓reduceIte, force_eq] at hres ⊢
        have hodd' : Odd (d + 2) := by obtain ⟨t, rfl⟩ := hodd; exact ⟨t + 1, by omega⟩
        have ih := noDivInner_sound k (d + 2) hres hodd'
        refine ⟨fun m h1 h2 hm => ?_, ih.2⟩
        by_cases hmd : m = d
        · subst hmd; intro hdvd
          have : p % m = 0 := Nat.mod_eq_zero_of_dvd hdvd; simp [this] at hmod
        · have hle2 : d + 2 ≤ m := by
            obtain ⟨t1, rfl⟩ := hodd; obtain ⟨t2, rfl⟩ := hm; omega
          exact ih.1 m hle2 h2 hm
lemma noDivOuter_sound {p : Nat} : ∀ k d : Nat,
    noDivOuter p k d = true → Odd d →
    ∀ m, d ≤ m → m * m ≤ p → Odd m → ¬ m ∣ p
  | 0, d, h, _ => by simp only [noDivOuter, decide_eq_true_eq] at h; intro m hdm hms _; nlinarith
  | k + 1, d, h, hodd => by
    simp only [noDivOuter] at h
    split_ifs at h with hsq
    · intro m hdm hms _; nlinarith
    · cases hres : noDivInner p 20 d with
      | mk ok d' =>
        rw [hres] at h; cases ok
        · simp at h
        · have hs := noDivInner_sound 20 d (by rw [hres]) hodd
          rw [hres] at hs
          rcases hs.2 with hsq' | hodd'
          · intro m hdm hms hm; exact hs.1 m hdm (by nlinarith) hm
          · have ih := noDivOuter_sound k d' h hodd'
            intro m hdm hms hm
            by_cases hlt : m < d'
            · exact hs.1 m hdm hlt hm
            · exact ih m (by omega) hms hm
lemma isPrimeCheck_sound {p : Nat} (h : isPrimeCheck p = true) : Nat.Prime p := by
  unfold isPrimeCheck at h
  by_cases hlt : p < 2
  · simp [hlt] at h
  · simp only [hlt, ↓reduceIte] at h
    by_cases h2 : p = 2
    · subst h2; decide
    · have h2b : (p == 2) = false := by simp [h2]
      simp only [h2b, Bool.false_eq_true, ↓reduceIte] at h
      by_cases hmod2 : p % 2 = 0
      · simp [hmod2] at h
      · have hmod2b : (p % 2 == 0) = false := by simp [hmod2]
        simp only [hmod2b, Bool.false_eq_true, ↓reduceIte] at h
        by_contra hnp
        have hp0 : 0 < p := by omega
        have hmf_sq : p.minFac ^ 2 ≤ p := Nat.minFac_sq_le_self hp0 hnp
        have hmf_p : p.minFac.Prime := Nat.minFac_prime (by omega)
        have hmf_dvd : p.minFac ∣ p := Nat.minFac_dvd p
        have hmf_ne2 : p.minFac ≠ 2 := by
          intro heq; rw [heq] at hmf_dvd; exact hmod2 (Nat.mod_eq_zero_of_dvd hmf_dvd)
        have hmf_ge3 : 3 ≤ p.minFac := by have := hmf_p.two_le; omega
        exact noDivOuter_sound 25 3 h ⟨1, rfl⟩ p.minFac hmf_ge3 (by simpa [sq] using hmf_sq)
          (hmf_p.odd_of_ne_two hmf_ne2) hmf_dvd
lemma divOut_dvd {d q : Nat} (hq : q.Prime) : ∀ k : Nat,
    ∀ r : Nat, r.Prime → r ∣ d → r ≠ q → r ∣ divOut d q k
  | 0, _, _, hr, _ => hr
  | k + 1, r, hrp, hrd, hrne => by
    simp only [divOut]; split_ifs with hmod
    · apply divOut_dvd hq k r hrp _ hrne
      have hqd : q ∣ d := Nat.dvd_of_mod_eq_zero (by simpa using hmod)
      rw [← Nat.mul_div_cancel' hqd] at hrd
      rcases hrp.dvd_mul.mp hrd with hrq | hrdiv
      · exfalso; rcases hq.eq_one_or_self_of_dvd r hrq with h1 | h2
        · exact hrp.ne_one h1
        · exact hrne h2
      · exact hrdiv
    · exact hrd
lemma checkPrimeFactors_sound : ∀ (qs : List Nat) (d : Nat),
    checkPrimeFactors d qs = true →
    ∀ r : Nat, r.Prime → r ∣ d → r ∈ qs
  | [], d, h, r, hrp, hrd => by
    simp only [checkPrimeFactors, beq_iff_eq] at h; subst h
    exact absurd (Nat.eq_one_of_dvd_one hrd) hrp.ne_one
  | q :: rest, d, h, r, hrp, hrd => by
    simp only [checkPrimeFactors] at h
    by_cases hqp : isPrimeCheck q = true
    · simp only [hqp, ↓reduceIte] at h
      by_cases hrq : r = q
      · subst hrq; exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem q
          (checkPrimeFactors_sound rest _ h r hrp (divOut_dvd (isPrimeCheck_sound hqp) 10 r hrp hrd hrq))
    · simp [hqp] at h
lemma factorial_div_step {n j : Nat} (hj : j + 1 ≤ n) :
    (n.factorial / (n - j).factorial) * (n - j) = n.factorial / (n - (j + 1)).factorial := by
  have h1 : (n - j).factorial ∣ n.factorial := Nat.factorial_dvd_factorial (by omega)
  have h2 : n - j = (n - (j + 1)) + 1 := by omega
  have h3 : (n - j).factorial = (n - j) * (n - (j + 1)).factorial := by
    conv_lhs => rw [h2, Nat.factorial_succ]; rw [← h2]
  obtain ⟨q, hq⟩ := h1
  have hdiv1 : n.factorial / (n - j).factorial = q := by
    rw [hq, Nat.mul_div_cancel_left _ (Nat.factorial_pos _)]
  have hdiv2 : n.factorial / (n - (j + 1)).factorial = q * (n - j) := by
    have : n.factorial = (n - (j + 1)).factorial * (q * (n - j)) := by rw [hq, h3]; ring
    rw [this, Nat.mul_div_cancel_left _ (Nat.factorial_pos _)]
  rw [hdiv1, hdiv2]
def BuildFInv (n p inv : Nat) (st : Nat × Nat × Nat × Nat) : Prop :=
  let (j, c, bj, acc) := st
  j ≤ n ∧
  c = (n.factorial / (n - j).factorial) % p ∧
  bj = B ^ j ∧
  Bounded p j acc ∧
  decode p j acc = ∑ t ∈ Finset.range j, C (((n.factorial / (n - t).factorial * inv : Nat) : ZMod p)) * X ^ t
lemma buildFInner_sound {n p inv : Nat} (hp : 0 < p) (hpB : p < B) :
    ∀ k j c bj acc, BuildFInv n p inv (j, c, bj, acc) →
    BuildFInv n p inv (buildFInner n p inv k j c bj acc)
  | 0, _, _, _, _, hinv => hinv
  | k + 1, j, c, bj, acc, hinv => by
    simp only [buildFInner]; split_ifs with hge
    · exact hinv
    · simp only [force_eq]
      obtain ⟨hjn, hc, hbj, ⟨hacc_lt, hacc_limb⟩, hacc_dec⟩ := hinv
      have hlt : j < n := by omega
      set a := (c * inv) % p
      have ha_lt_p : a < p := Nat.mod_lt _ hp
      have ha_lt_B : a < B := lt_trans ha_lt_p hpB
      have ha_mul_limb : ∀ i, limb (a * B ^ j) i = if i = j then a else 0 := fun i => by
        rw [limb_mul_B_pow]
        by_cases hij : i = j
        · subst hij; simp [limb, Nat.mod_eq_of_lt ha_lt_B]
        · split_ifs with hle
          · have h1 : a < B ^ 1 := by simpa using ha_lt_B
            rw [limb_of_lt h1 (by omega : 1 ≤ i - j)]
          · rfl
      have hadd_bound : ∀ i, limb acc i + limb (a * B ^ j) i < B := fun i => by
        rw [ha_mul_limb i]; split_ifs with hij
        · rw [hij, limb_of_lt hacc_lt (le_refl j)]; omega
        · rw [add_zero]; exact lt_trans (hacc_limb i) hpB
      have ha_lt_Bj1 : a * B ^ j < B ^ (j + 1) := by
        rw [pow_succ']; exact Nat.mul_lt_mul_of_pos_right ha_lt_B (pow_pos B_pos j)
      have hacc_lt' : acc < B ^ (j + 1) :=
        lt_of_lt_of_le hacc_lt (Nat.pow_le_pow_right B_pos (Nat.le_succ j))
      apply buildFInner_sound hp hpB k
      refine ⟨by omega, ?_, ?_, ⟨?_, ?_⟩, ?_⟩
      · rw [hc, Nat.mod_mul_mod, factorial_div_step (by omega)]
      · rw [hbj, show 128 = 128 * 1 by rfl, shiftLeft_128_eq, pow_one, pow_succ]
      · rw [hbj]; exact add_lt_B_pow hacc_lt' ha_lt_Bj1 hadd_bound
      · intro i; rw [hbj, limb_add hadd_bound i, ha_mul_limb i]
        split_ifs with hij
        · rw [hij, limb_of_lt hacc_lt (le_refl j), zero_add]; exact ha_lt_p
        · rw [add_zero]; exact hacc_limb i
      · rw [hbj, decode_add hadd_bound, decode_eq_of_lt hacc_lt (Nat.le_succ j), hacc_dec,
            Finset.sum_range_succ]
        congr 1
        have hdec_a : decode p (j + 1) (a * B ^ j) = C ((a : Nat) : ZMod p) * X ^ j := by
          rw [decode_mul_B_pow p 1 j a]
          have : decode p 1 a = C ((a : Nat) : ZMod p) := by
            simp [decode, limb, Nat.mod_eq_of_lt ha_lt_B]
          rw [this, mul_comm]
        rw [hdec_a]; congr 2
        simp only [a, hc, Nat.mod_mul_mod]; rw [ZMod.natCast_mod]
lemma buildFOuter_sound {n p inv : Nat} (hp : 0 < p) (hpB : p < B) :
    ∀ k j c bj acc, BuildFInv n p inv (j, c, bj, acc) →
    BuildFInv n p inv (buildFOuter n p inv k j c bj acc)
  | 0, _, _, _, _, hinv => hinv
  | k + 1, j, c, bj, acc, hinv => by
    simp only [buildFOuter]; split_ifs with hge
    · exact hinv
    · have hinner := buildFInner_sound hp hpB 20 j c bj acc hinv
      cases hres : buildFInner n p inv 20 j c bj acc with
      | mk j' rest =>
        cases rest with
        | mk c' rest2 =>
          cases rest2 with
          | mk bj' acc' =>
            rw [hres] at hinner; simp only [force_eq]
            exact buildFOuter_sound hp hpB k j' c' bj' acc' hinner
lemma P_map_eq_range (n p : Nat) :
    (OMA.S_oeis_a386850.P n).map (algebraMap ℤ (ZMod p)) =
      ∑ t ∈ Finset.range n, C (((n.factorial / (n - t).factorial : Nat) : ZMod p)) * X ^ t := by
  unfold OMA.S_oeis_a386850.P; rw [Polynomial.map_sum]
  refine Finset.sum_bij (fun k _ => n - k) ?_ ?_ ?_ ?_
  · intro k hk; rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega
  · intro k1 hk1 k2 hk2 heq; rw [Finset.mem_Icc] at hk1 hk2; omega
  · intro t ht; rw [Finset.mem_range] at ht; exact ⟨n - t, by rw [Finset.mem_Icc]; omega, by omega⟩
  · intro k hk; rw [Finset.mem_Icc] at hk
    have hsub : n - (n - k) = k := by omega
    rw [hsub, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
        Int.ofNat_eq_natCast, map_natCast]
lemma buildF_complete {n p inv c bj F : Nat} [Fact p.Prime] (hn : 2 < n) (hpB : p < B)
    (hres : buildFOuter n p inv 20 0 1 1 0 = (n, c, bj, F))
    (hinv1 : (c * inv) % p = 1) :
    Bounded p n F ∧
    decode p n F = C (inv : ZMod p) * ((OMA.S_oeis_a386850.P n).map (algebraMap ℤ (ZMod p))) ∧
    (decode p n F).Monic ∧
    (decode p n F).natDegree = n - 1 ∧
    (Irreducible (decode p n F) → Irreducible ((OMA.S_oeis_a386850.P n).map (algebraMap ℤ (ZMod p)))) := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hinit : BuildFInv n p inv (0, 1, 1, 0) := by
    refine ⟨Nat.zero_le n, ?_, rfl, ⟨pow_pos B_pos 0, fun i => by simp [limb, hp]⟩, by simp [decode]⟩
    simp [Nat.div_self (Nat.factorial_pos n), Nat.mod_eq_of_lt (Fact.out : p.Prime).one_lt]
  have hfinal := buildFOuter_sound hp hpB 20 0 1 1 0 hinit
  rw [hres] at hfinal
  obtain ⟨_, hc, _, hF_bdd, hF_dec⟩ := hfinal
  have hdec_eq : decode p n F = C (inv : ZMod p) * ((OMA.S_oeis_a386850.P n).map (algebraMap ℤ (ZMod p))) := by
    rw [hF_dec, P_map_eq_range, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro t _; rw [Nat.cast_mul, map_mul]; ring
  have hinv_c : ((n.factorial * inv : Nat) : ZMod p) = 1 := by
    have hc' : c = n.factorial % p := by simpa using hc
    have h1 : (((c * inv) % p : Nat) : ZMod p) = (1 : ZMod p) := by rw [hinv1]; simp
    rw [ZMod.natCast_mod, hc', Nat.cast_mul, ZMod.natCast_mod] at h1
    simpa [Nat.cast_mul] using h1
  have hcoeff_top : (decode p n F).coeff (n - 1) = 1 := by
    rw [hF_dec, Polynomial.finsetSum_coeff]
    have hmem : n - 1 ∈ Finset.range n := by rw [Finset.mem_range]; omega
    rw [Finset.sum_eq_single (n - 1)]
    · rw [Polynomial.coeff_C_mul_X_pow, if_pos rfl]
      have : n - (n - 1) = 1 := by omega
      rw [this, Nat.factorial_one, Nat.div_one]; exact hinv_c
    · intro t _ hne; rw [Polynomial.coeff_C_mul_X_pow, if_neg (Ne.symm hne)]
    · intro hnm; exact absurd hmem hnm
  have hdeg_le : (decode p n F).natDegree ≤ n - 1 := by
    rw [hF_dec]; apply Polynomial.natDegree_sum_le_of_forall_le; intro t ht
    rw [Finset.mem_range] at ht
    exact le_trans (Polynomial.natDegree_C_mul_X_pow_le _ _) (by omega)
  have hdeg_ge : n - 1 ≤ (decode p n F).natDegree := by
    apply Polynomial.le_natDegree_of_ne_zero; rw [hcoeff_top]; exact one_ne_zero
  have hdeg : (decode p n F).natDegree = n - 1 := le_antisymm hdeg_le hdeg_ge
  have hmon : (decode p n F).Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg, hcoeff_top]
  refine ⟨hF_bdd, hdec_eq, hmon, hdeg, ?_⟩
  intro hirr
  have hinv_ne : (inv : ZMod p) ≠ 0 := by
    intro hz; rw [Nat.cast_mul, hz, mul_zero] at hinv_c; exact zero_ne_one hinv_c
  have hunit : IsUnit (C (inv : ZMod p)) := Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hinv_ne)
  have hassoc : Associated (decode p n F) ((OMA.S_oeis_a386850.P n).map (algebraMap ℤ (ZMod p))) := by
    rw [hdec_eq]; exact associated_unit_mul_left _ _ hunit
  exact hassoc.irreducible hirr
structure ValidCtx (ctx : Ctx) : Prop where
  hd2 : 2 ≤ ctx.d
  hd305 : ctx.d ≤ 305
  hp_prime : Nat.Prime ctx.p
  hp_lt : ctx.p < 16384
  hmu : ctx.mu = H / ctx.p
  hshD : ctx.shD = 128 * ctx.d
  hmaskD : ctx.maskD = (1 <<< (128 * ctx.d)) - 1
  honesD : ctx.onesD = mkOnes ctx.d
  hmaskD64 : ctx.mask64D = (H - 1) * ctx.onesD
  hhpOnesD : ctx.hpOnesD = (H - ctx.p) * ctx.onesD
  hones2 : ctx.ones2D1 = mkOnes (2 * ctx.d + 1)
  hmask2 : ctx.mask64_2D1 = (H - 1) * ctx.ones2D1
  hhpOnes2 : ctx.hpOnes2D1 = (H - ctx.p) * ctx.ones2D1
  hpad2 : ctx.pad2D1 = (2 * ctx.d * ctx.p * ctx.p) * ctx.ones2D1
  hF_bdd : Bounded ctx.p (ctx.d + 1) ctx.F
  hG_bdd : Bounded 16384 (ctx.d + 1) ctx.G
lemma mulMod_sound {ctx : Ctx} (hctx : ValidCtx ctx) {a b r : Nat}
    (ha : Bounded ctx.p ctx.d a) (hb : Bounded ctx.p ctx.d b)
    (hmul : mulMod ctx a b = some r) :
    Bounded ctx.p ctx.d r ∧
    decode ctx.p (ctx.d + 1) ctx.F ∣ decode ctx.p ctx.d r - decode ctx.p ctx.d a * decode ctx.p ctx.d b := by
  have hd305 := hctx.hd305
  have hp_pos : 0 < ctx.p := hctx.hp_prime.pos
  have hp_lt := hctx.hp_lt
  have hpH : ctx.p < H / 4 := by unfold H; omega
  have hdp : ctx.d * ctx.p ≤ 305 * 16384 := Nat.mul_le_mul hd305 (le_of_lt hp_lt)
  have hdp2 : ctx.d * ctx.p * ctx.p ≤ 305 * 16384 * 16384 := Nat.mul_le_mul hdp (le_of_lt hp_lt)
  have hdp2_B : ctx.d * ctx.p * ctx.p < B := by unfold B; omega
  obtain ⟨hab_lt, hab_limb, hab_dec⟩ :=
    decode_mul_aux ctx.p ctx.d ctx.d a b ctx.p ctx.p ha.1 hb.1 ha.2 hb.2 hdp2_B
  simp only [mulMod, force_eq] at hmul
  set h := a * b
  set qRaw := Nat.land (((h >>> ctx.shD) * ctx.G) >>> ctx.shD) ctx.maskD
  set q := swarModLazy ctx.p ctx.mu ctx.mask64D qRaw
  set r0 := swarModExact ctx.p ctx.mu ctx.mask64_2D1 ctx.ones2D1 ctx.hpOnes2D1 (h + ctx.pad2D1 - q * ctx.F)
  by_cases hr_hi : (r0 >>> ctx.shD == 0) = true
  · simp only [hr_hi, ↓reduceIte, Option.some.injEq] at hmul; subst hmul
    have hHi_lt : h / B ^ ctx.d < B ^ ctx.d := by
      rw [Nat.div_lt_iff_lt_mul (pow_pos B_pos ctx.d), ← pow_add]; simpa [two_mul] using hab_lt
    have hHi_limb : ∀ i, limb (h / B ^ ctx.d) i < ctx.d * ctx.p * ctx.p + 1 := fun i => by
      rw [limb_div_B_pow]; have := hab_limb (ctx.d + i); omega
    have hHiG_bound : ctx.d * (ctx.d * ctx.p * ctx.p + 1) * 16384 < B := by
      have h1 : ctx.d * (ctx.d * ctx.p * ctx.p + 1) ≤ 305 * (305 * 16384 * 16384 + 1) :=
        Nat.mul_le_mul hd305 (by omega)
      unfold B; omega
    have hHiG := decode_mul_aux ctx.p ctx.d (ctx.d + 1) (h / B ^ ctx.d) ctx.G
      (ctx.d * ctx.p * ctx.p + 1) 16384 hHi_lt hctx.hG_bdd.1 hHi_limb hctx.hG_bdd.2 hHiG_bound
    have hqRaw_eq : qRaw = (((h / B ^ ctx.d) * ctx.G) / B ^ ctx.d) % B ^ ctx.d := by
      simp only [qRaw, hctx.hshD, hctx.hmaskD, shiftRight_128_eq, land_mask_128]
    have hqRaw_lt : qRaw < B ^ ctx.d := by rw [hqRaw_eq]; exact Nat.mod_lt _ (pow_pos B_pos ctx.d)
    have hqRaw_limb : ∀ i, limb qRaw i < H / 2 := fun i => by
      rw [hqRaw_eq, limb_mod_B_pow]; split_ifs
      · rw [limb_div_B_pow]
        have hle := hHiG.2.1 (ctx.d + i)
        have h1 : ctx.d * (ctx.d * ctx.p * ctx.p + 1) ≤ 305 * (305 * 16384 * 16384 + 1) :=
          Nat.mul_le_mul hd305 (by omega)
        unfold H; omega
      · unfold H; decide
    have hq_sound := swarModLazy_sound hp_pos hpH hqRaw_lt hqRaw_limb
    dsimp only at hq_sound
    have hq_eq' : q = swarModLazy ctx.p (H / ctx.p) ((H - 1) * mkOnes ctx.d) qRaw := by
      simp only [q, hctx.hmu, hctx.hmaskD64, hctx.honesD]
    rw [← hq_eq'] at hq_sound
    obtain ⟨hq_lt, hq_limb, _⟩ := hq_sound
    have hqF_bound : ctx.d * (2 * ctx.p) * ctx.p < B := by
      have : ctx.d * (2 * ctx.p) * ctx.p = 2 * (ctx.d * ctx.p * ctx.p) := by ring
      unfold B; omega
    obtain ⟨hqF_lt, hqF_limb, hqF_dec⟩ :=
      decode_mul_aux ctx.p ctx.d (ctx.d + 1) q ctx.F (2 * ctx.p) ctx.p
        hq_lt hctx.hF_bdd.1 hq_limb hctx.hF_bdd.2 hqF_bound
    have hpad_c_lt : 2 * ctx.d * ctx.p * ctx.p < B := by
      have : 2 * ctx.d * ctx.p * ctx.p = 2 * (ctx.d * ctx.p * ctx.p) := by ring
      unfold B; omega
    have hpad_sc : ∀ i, (2 * ctx.d * ctx.p * ctx.p) * limb (mkOnes (2 * ctx.d + 1)) i < B := fun i => by
      rw [limb_mkOnes]; split_ifs <;> omega
    have hpad_lt : ctx.pad2D1 < B ^ (2 * ctx.d + 1) := by
      rw [hctx.hpad2, hctx.hones2]; exact mul_scalar_lt_B_pow (mkOnes_lt _) hpad_sc
    have hab_lt' : h < B ^ (2 * ctx.d + 1) :=
      lt_of_lt_of_le hab_lt (Nat.pow_le_pow_right B_pos (by omega))
    have hadd_b : ∀ i, limb h i + limb ctx.pad2D1 i < B := fun i => by
      rw [hctx.hpad2, hctx.hones2, limb_mul_scalar hpad_sc i, limb_mkOnes]
      have := hab_limb i
      have : 2 * ctx.d * ctx.p * ctx.p = 2 * (ctx.d * ctx.p * ctx.p) := by ring
      split_ifs <;> (unfold B; omega)
    have hhp_lt : h + ctx.pad2D1 < B ^ (2 * ctx.d + 1) := add_lt_B_pow hab_lt' hpad_lt hadd_b
    have hqF_lt' : q * ctx.F < B ^ (2 * ctx.d + 1) := by simpa [two_mul, add_assoc] using hqF_lt
    have hqF_le_hp : ∀ i, limb (q * ctx.F) i ≤ limb (h + ctx.pad2D1) i := fun i => by
      rw [limb_add hadd_b i, hctx.hpad2, hctx.hones2, limb_mul_scalar hpad_sc i, limb_mkOnes]
      by_cases hi : i < 2 * ctx.d + 1
      · simp only [hi, ↓reduceIte, mul_one]
        have := hqF_limb i
        have : ctx.d * (2 * ctx.p) * ctx.p = 2 * ctx.d * ctx.p * ctx.p := by ring
        omega
      · have h0 : limb (q * ctx.F) i = 0 := limb_of_lt hqF_lt' (by omega); omega
    have hsub := sub_limbs_aux (2 * ctx.d + 1) (h + ctx.pad2D1) (q * ctx.F) hhp_lt hqF_lt' hqF_le_hp
    have hdiff_limb : ∀ i, limb (h + ctx.pad2D1 - q * ctx.F) i < H / 2 := fun i => by
      rw [hsub.2.2 i, limb_add hadd_b i, hctx.hpad2, hctx.hones2, limb_mul_scalar hpad_sc i, limb_mkOnes]
      have := hab_limb i
      have : 2 * ctx.d * ctx.p * ctx.p = 2 * (ctx.d * ctx.p * ctx.p) := by ring
      split_ifs <;> (unfold H; omega)
    have hr_sound := swarModExact_sound hp_pos hpH hsub.2.1 hdiff_limb
    dsimp only at hr_sound
    have hr0_eq : r0 = swarModExact ctx.p (H / ctx.p) ((H - 1) * mkOnes (2 * ctx.d + 1))
        (mkOnes (2 * ctx.d + 1)) ((H - ctx.p) * mkOnes (2 * ctx.d + 1)) (h + ctx.pad2D1 - q * ctx.F) := by
      simp only [r0, hctx.hmu, hctx.hmask2, hctx.hhpOnes2, hctx.hones2]
    rw [← hr0_eq] at hr_sound
    obtain ⟨hr0_bdd, hr0_dec⟩ := hr_sound
    have hr0_lt_d : r0 < B ^ ctx.d := by
      rw [beq_iff_eq, hctx.hshD, shiftRight_128_eq, Nat.div_eq_zero_iff] at hr_hi
      rcases hr_hi with h0 | hlt
      · exact absurd h0 (ne_of_gt (pow_pos B_pos ctx.d))
      · exact hlt
    refine ⟨⟨hr0_lt_d, hr0_bdd.2⟩, ?_⟩
    have hdec_eq : decode ctx.p ctx.d r0 =
        decode ctx.p ctx.d a * decode ctx.p ctx.d b - decode ctx.p ctx.d q * decode ctx.p (ctx.d + 1) ctx.F := by
      rw [← decode_eq_of_lt hr0_lt_d (by omega : ctx.d ≤ 2 * ctx.d + 1), hr0_dec,
          decode_sub hhp_lt hqF_lt' hqF_le_hp, decode_add hadd_b]
      have hpad_zero : decode ctx.p (2 * ctx.d + 1) ctx.pad2D1 = 0 := by
        rw [hctx.hpad2, hctx.hones2]
        exact decode_pad ctx.p (2 * ctx.d + 1) (2 * ctx.d * ctx.p * ctx.p) hpad_c_lt
          ⟨2 * ctx.d * ctx.p, by ring⟩
      rw [hpad_zero, add_zero, decode_eq_of_lt hab_lt (by omega : ctx.d + ctx.d ≤ 2 * ctx.d + 1), hab_dec]
      have hqF_dec' : decode ctx.p (2 * ctx.d + 1) (q * ctx.F) =
          decode ctx.p ctx.d q * decode ctx.p (ctx.d + 1) ctx.F := by
        simpa [two_mul, add_assoc] using hqF_dec
      rw [hqF_dec']
    refine ⟨-decode ctx.p ctx.d q, ?_⟩; rw [hdec_eq]; ring
  · simp [hr_hi] at hmul
lemma powModGo_sound {ctx : Ctx} (hctx : ValidCtx ctx) :
    ∀ fuel b e acc r : Nat,
    e < 2 ^ fuel → Bounded ctx.p ctx.d b → Bounded ctx.p ctx.d acc →
    powModGo ctx fuel b e acc = some r →
    Bounded ctx.p ctx.d r ∧
    decode ctx.p (ctx.d + 1) ctx.F ∣
      decode ctx.p ctx.d r - decode ctx.p ctx.d acc * (decode ctx.p ctx.d b) ^ e
  | 0, b, e, acc, r, he, _, hacc, hres => by
    have he0 : e = 0 := by simpa using he
    subst he0; simp only [powModGo, Option.some.injEq] at hres; subst hres; exact ⟨hacc, by simp⟩
  | fuel + 1, b, e, acc, r, he, hb, hacc, hres => by
    simp only [powModGo] at hres
    by_cases he0 : (e == 0) = true
    · simp only [he0, ↓reduceIte, Option.some.injEq] at hres
      simp only [beq_iff_eq] at he0; subst he0; subst hres; exact ⟨hacc, by simp⟩
    · simp only [he0, Bool.false_eq_true, ↓reduceIte] at hres
      have hnext : ∃ acc', (if e % 2 == 1 then mulMod ctx acc b else some acc) = some acc' ∧
          Bounded ctx.p ctx.d acc' ∧
          decode ctx.p (ctx.d + 1) ctx.F ∣
            decode ctx.p ctx.d acc' - decode ctx.p ctx.d acc * (decode ctx.p ctx.d b) ^ (e % 2) := by
        by_cases hodd : e % 2 = 1
        · simp only [hodd, beq_self_eq_true, ↓reduceIte] at hres ⊢
          cases hm : mulMod ctx acc b with
          | none => rw [hm] at hres; simp at hres
          | some acc' =>
            have hs := mulMod_sound hctx hacc hb hm
            exact ⟨acc', rfl, hs.1, by simpa using hs.2⟩
        · have heven : e % 2 = 0 := by omega
          have hne : (e % 2 == 1) = false := by simp [heven]
          simp only [hne, Bool.false_eq_true, ↓reduceIte] at hres ⊢
          exact ⟨acc, rfl, hacc, by simp [heven]⟩
      obtain ⟨acc', hacc'_eq, hacc'_bdd, hacc'_dvd⟩ := hnext
      rw [hacc'_eq] at hres; dsimp only at hres
      by_cases he'0 : (e / 2 == 0) = true
      · simp only [he'0, ↓reduceIte, Option.some.injEq] at hres; subst hres
        have he' : e / 2 = 0 := by simpa using he'0
        have he_eq : e = e % 2 := by omega
        exact ⟨hacc'_bdd, by simpa [← he_eq] using hacc'_dvd⟩
      · simp only [he'0, Bool.false_eq_true, ↓reduceIte] at hres
        cases hsq : mulMod ctx b b with
        | none => rw [hsq] at hres; simp at hres
        | some b' =>
          rw [hsq] at hres; dsimp only at hres
          have hsq_s := mulMod_sound hctx hb hb hsq
          have he'_lt : e / 2 < 2 ^ fuel := by
            rw [Nat.div_lt_iff_lt_mul (by decide)]; simpa [pow_succ, mul_comm] using he
          have ih := powModGo_sound hctx fuel b' (e / 2) acc' r he'_lt hsq_s.1 hacc'_bdd hres
          refine ⟨ih.1, ?_⟩
          set F := decode ctx.p (ctx.d + 1) ctx.F
          set Bpoly := decode ctx.p ctx.d b
          set B'poly := decode ctx.p ctx.d b'
          have hpow_dvd : F ∣ B'poly ^ (e / 2) - (Bpoly * Bpoly) ^ (e / 2) :=
            dvd_trans hsq_s.2 (sub_dvd_pow_sub_pow _ _ _)
          have h1 : F ∣ decode ctx.p ctx.d r - decode ctx.p ctx.d acc' * B'poly ^ (e / 2) := ih.2
          have h2 : F ∣ decode ctx.p ctx.d acc' * (B'poly ^ (e / 2) - (Bpoly * Bpoly) ^ (e / 2)) :=
            dvd_mul_of_dvd_right hpow_dvd _
          have h3 : F ∣ (decode ctx.p ctx.d acc' - decode ctx.p ctx.d acc * Bpoly ^ (e % 2)) *
              (Bpoly * Bpoly) ^ (e / 2) := dvd_mul_of_dvd_left hacc'_dvd _
          have hsum := dvd_add (dvd_add h1 h2) h3
          have he_decomp : (Bpoly ^ (e % 2)) * (Bpoly * Bpoly) ^ (e / 2) = Bpoly ^ e := by
            rw [← sq, ← pow_mul, ← pow_add]; congr 1; omega
          have halg : (decode ctx.p ctx.d r - decode ctx.p ctx.d acc' * B'poly ^ (e / 2)) +
              decode ctx.p ctx.d acc' * (B'poly ^ (e / 2) - (Bpoly * Bpoly) ^ (e / 2)) +
              (decode ctx.p ctx.d acc' - decode ctx.p ctx.d acc * Bpoly ^ (e % 2)) *
              (Bpoly * Bpoly) ^ (e / 2) =
              decode ctx.p ctx.d r - decode ctx.p ctx.d acc * Bpoly ^ e := by
            rw [← he_decomp]; ring
          rwa [halg] at hsum
lemma powMod_sound {ctx : Ctx} (hctx : ValidCtx ctx) {base exp r : Nat}
    (hexp : exp < 65536) (hbase : Bounded ctx.p ctx.d base)
    (hres : powMod ctx base exp = some r) :
    Bounded ctx.p ctx.d r ∧
    decode ctx.p (ctx.d + 1) ctx.F ∣ decode ctx.p ctx.d r - (decode ctx.p ctx.d base) ^ exp := by
  have hd2 := hctx.hd2
  have h1_bdd : Bounded ctx.p ctx.d 1 := by
    refine ⟨?_, fun i => ?_⟩
    · calc (1 : Nat) < B := one_lt_B
        _ = B ^ 1 := (pow_one B).symm
        _ ≤ B ^ ctx.d := Nat.pow_le_pow_right B_pos (by omega)
    · cases i with
      | zero => simp [limb, Nat.mod_eq_of_lt one_lt_B]; exact hctx.hp_prime.one_lt
      | succ i =>
        have h1lt : (1 : Nat) < B ^ 1 := by simp
        rw [limb_of_lt h1lt (by omega : 1 ≤ i + 1)]; exact hctx.hp_prime.pos
  have hs := powModGo_sound hctx 16 base exp 1 r (by omega) hbase h1_bdd hres
  rw [decode_one (by omega : 1 ≤ ctx.d), one_mul] at hs; exact hs
def BabyValid (ctx : Ctx) (h : Nat) (offset : Nat) : List Nat → Prop
  | [] => True
  | y :: rest =>
    Bounded ctx.p ctx.d y ∧
    decode ctx.p (ctx.d + 1) ctx.F ∣ decode ctx.p ctx.d y - (decode ctx.p ctx.d h) ^ offset ∧
    BabyValid ctx h (offset + 1) rest
lemma babyValid_append {ctx : Ctx} {h : Nat} : ∀ (xs ys : List Nat) (off : Nat),
    BabyValid ctx h off xs → BabyValid ctx h (off + xs.length) ys →
    BabyValid ctx h off (xs ++ ys)
  | [], ys, off, _, hys => by simpa using hys
  | x :: xs, ys, off, ⟨hx1, hx2, hxs⟩, hys => by
    refine ⟨hx1, hx2, babyValid_append xs ys (off + 1) hxs ?_⟩
    simpa [Nat.add_assoc, Nat.add_comm 1] using hys
lemma doubleBabyMap_sound {ctx : Ctx} (hctx : ValidCtx ctx) {h pw m : Nat}
    (hpw_bdd : Bounded ctx.p ctx.d pw)
    (hpw_dvd : decode ctx.p (ctx.d + 1) ctx.F ∣ decode ctx.p ctx.d pw - (decode ctx.p ctx.d h) ^ m) :
    ∀ (xs ys : List Nat) (off : Nat),
    BabyValid ctx h off xs → doubleBabyMap ctx pw xs = some ys →
    ys.length = xs.length ∧ BabyValid ctx h (off + m) ys
  | [], ys, _, _, hres => by simp only [doubleBabyMap, Option.some.injEq] at hres; subst hres; exact ⟨rfl, trivial⟩
  | x :: xs, ys, off, ⟨hx_bdd, hx_dvd, hxs⟩, hres => by
    simp only [doubleBabyMap] at hres
    cases hm : mulMod ctx x pw with
    | none => rw [hm] at hres; simp at hres
    | some y' =>
      rw [hm] at hres
      cases hr : doubleBabyMap ctx pw xs with
      | none => rw [hr] at hres; simp at hres
      | some rest' =>
        rw [hr] at hres; injection hres with hyeq; subst hyeq
        have hms := mulMod_sound hctx hx_bdd hpw_bdd hm
        have ih := doubleBabyMap_sound hctx hpw_bdd hpw_dvd xs rest' (off + 1) hxs hr
        refine ⟨by simp [ih.1], hms.1, ?_, by simpa [Nat.add_assoc, Nat.add_comm 1] using ih.2⟩
        set F := decode ctx.p (ctx.d + 1) ctx.F
        set Hpoly := decode ctx.p ctx.d h
        have h1 : F ∣ decode ctx.p ctx.d y' - decode ctx.p ctx.d x * decode ctx.p ctx.d pw := hms.2
        have h2 : F ∣ decode ctx.p ctx.d x * (decode ctx.p ctx.d pw - Hpoly ^ m) :=
          dvd_mul_of_dvd_right hpw_dvd _
        have h3 : F ∣ (decode ctx.p ctx.d x - Hpoly ^ off) * Hpoly ^ m :=
          dvd_mul_of_dvd_left hx_dvd _
        have hsum := dvd_add (dvd_add h1 h2) h3
        have halg : (decode ctx.p ctx.d y' - decode ctx.p ctx.d x * decode ctx.p ctx.d pw) +
            decode ctx.p ctx.d x * (decode ctx.p ctx.d pw - Hpoly ^ m) +
            (decode ctx.p ctx.d x - Hpoly ^ off) * Hpoly ^ m =
            decode ctx.p ctx.d y' - Hpoly ^ (off + m) := by rw [pow_add]; ring
        rwa [halg] at hsum
lemma babyTree_sound {ctx : Ctx} (hctx : ValidCtx ctx) {h : Nat} (hh : Bounded ctx.p ctx.d h) :
    ∀ k baby hm, babyTree ctx h k = some (baby, hm) →
    baby.length = 2 ^ k ∧ BabyValid ctx h 0 baby ∧ Bounded ctx.p ctx.d hm ∧
    decode ctx.p (ctx.d + 1) ctx.F ∣ decode ctx.p ctx.d hm - (decode ctx.p ctx.d h) ^ (2 ^ k)
  | 0, baby, hm, hres => by
    simp only [babyTree, Option.some.injEq, Prod.mk.injEq] at hres
    obtain ⟨rfl, rfl⟩ := hres
    have hd2 := hctx.hd2
    have h1_bdd : Bounded ctx.p ctx.d 1 := by
      refine ⟨?_, fun i => ?_⟩
      · calc (1 : Nat) < B := one_lt_B
          _ = B ^ 1 := (pow_one B).symm
          _ ≤ B ^ ctx.d := Nat.pow_le_pow_right B_pos (by omega)
      · cases i with
        | zero => simp [limb, Nat.mod_eq_of_lt one_lt_B]; exact hctx.hp_prime.one_lt
        | succ i =>
          have h1lt : (1 : Nat) < B ^ 1 := by simp
          rw [limb_of_lt h1lt (by omega : 1 ≤ i + 1)]; exact hctx.hp_prime.pos
    refine ⟨rfl, ⟨h1_bdd, ?_, trivial⟩, hh, by simp⟩
    rw [decode_one (by omega : 1 ≤ ctx.d)]; simp
  | k + 1, baby, hm, hres => by
    simp only [babyTree] at hres
    cases hrec : babyTree ctx h k with
    | none => rw [hrec] at hres; simp at hres
    | some p0 =>
      cases p0 with
      | mk xs pw =>
        rw [hrec] at hres; dsimp only at hres
        cases hhi : doubleBabyMap ctx pw xs with
        | none => rw [hhi] at hres; simp at hres
        | some hi =>
          rw [hhi] at hres
          cases hsq : mulMod ctx pw pw with
          | none => rw [hsq] at hres; simp at hres
          | some pw2 =>
            rw [hsq] at hres; injection hres with hpeq; cases hpeq
            obtain ⟨hlen, hbv, hpw_bdd, hpw_dvd⟩ := babyTree_sound hctx hh k xs pw hrec
            have hdb := doubleBabyMap_sound hctx hpw_bdd hpw_dvd xs hi 0 hbv hhi
            have hsqs := mulMod_sound hctx hpw_bdd hpw_bdd hsq
            refine ⟨by simp [hlen, hdb.1, pow_succ, mul_two], ?_, hsqs.1, ?_⟩
            · apply babyValid_append xs hi 0 hbv; simpa [hlen] using hdb.2
            · set F := decode ctx.p (ctx.d + 1) ctx.F
              set Hpoly := decode ctx.p ctx.d h
              have h2 : F ∣ (decode ctx.p ctx.d pw + Hpoly ^ (2 ^ k)) *
                  (decode ctx.p ctx.d pw - Hpoly ^ (2 ^ k)) := dvd_mul_of_dvd_right hpw_dvd _
              have hsum := dvd_add hsqs.2 h2
              have halg : (decode ctx.p ctx.d hm - decode ctx.p ctx.d pw * decode ctx.p ctx.d pw) +
                  (decode ctx.p ctx.d pw + Hpoly ^ (2 ^ k)) * (decode ctx.p ctx.d pw - Hpoly ^ (2 ^ k)) =
                  decode ctx.p ctx.d hm - Hpoly ^ (2 ^ (k + 1)) := by
                rw [pow_succ, mul_two, pow_add]; ring
              rwa [halg] at hsum
lemma linCombAdd_sound {p d acc hi c bound : Nat} (hp_lt : p < 16384)
    (hacc_lt : acc < B ^ d) (hacc_limb : ∀ i, limb acc i ≤ bound)
    (hc_lt : c < p) (hhi_bdd : Bounded p d hi) (hbound : bound + p * p < H / 2) :
    acc + c * hi < B ^ d ∧
    (∀ i, limb (acc + c * hi) i ≤ bound + p * p) ∧
    decode p d (acc + c * hi) = decode p d acc + C ((c : Nat) : ZMod p) * decode p d hi := by
  have hsc_b : ∀ i, c * limb hi i < B := fun i => by have := hhi_bdd.2 i; unfold B; nlinarith
  have hsc_lt : c * hi < B ^ d := mul_scalar_lt_B_pow hhi_bdd.1 hsc_b
  have hadd_b : ∀ i, limb acc i + limb (c * hi) i < B := fun i => by
    rw [limb_mul_scalar hsc_b i]
    have h1 := hacc_limb i; have h2 := hhi_bdd.2 i
    have h3 : c * limb hi i ≤ p * p := by nlinarith
    unfold B H at *; nlinarith
  refine ⟨add_lt_B_pow hacc_lt hsc_lt hadd_b, ?_, ?_⟩
  · intro i; rw [limb_add hadd_b i, limb_mul_scalar hsc_b i]
    have := hacc_limb i; have := hhi_bdd.2 i; nlinarith
  · rw [decode_add hadd_b, decode_mul_scalar hsc_b]
lemma linCombGo_sound {ctx : Ctx} (hctx : ValidCtx ctx) {h : Nat} :
    ∀ (baby : List Nat) (off blk acc bound : Nat),
    4 ∣ baby.length →
    Bounded ctx.p baby.length blk →
    BabyValid ctx h off baby →
    acc < B ^ ctx.d →
    (∀ i, limb acc i ≤ bound) →
    bound + baby.length * (ctx.p * ctx.p) < H / 2 →
    let res := linCombGo blk baby acc
    res < B ^ ctx.d ∧
    (∀ i, limb res i ≤ bound + baby.length * (ctx.p * ctx.p)) ∧
    decode ctx.p (ctx.d + 1) ctx.F ∣
      decode ctx.p ctx.d res -
        (decode ctx.p ctx.d acc +
         (decode ctx.p baby.length blk).comp (decode ctx.p ctx.d h) * (decode ctx.p ctx.d h) ^ off)
  | [], off, blk, acc, bound, _, _, _, hacc_lt, hacc_limb, _ => by
    simp only [linCombGo, List.length_nil]
    exact ⟨hacc_lt, by simpa using hacc_limb, by simp [decode]⟩
  | [_], _, _, _, _, hdiv, _, _, _, _, _ => by simp at hdiv
  | [_, _], _, _, _, _, hdiv, _, _, _, _, _ => by simp at hdiv
  | [_, _, _], _, _, _, _, hdiv, _, _, _, _, _ => by simp at hdiv
  | h0 :: h1 :: h2 :: h3 :: rest, off, blk, acc, bound, hdiv, hblk,
      ⟨hh0_bdd, hh0_dvd, hh1_bdd, hh1_dvd, hh2_bdd, hh2_dvd, hh3_bdd, hh3_dvd, hrest⟩,
      hacc_lt, hacc_limb, hbound => by
    simp only [linCombGo]
    by_cases hblk0 : (blk == 0) = true
    · simp only [hblk0, ↓reduceIte]; simp only [beq_iff_eq] at hblk0; subst hblk0
      exact ⟨hacc_lt, fun i => le_trans (hacc_limb i) (Nat.le_add_right _ _), by simp [decode_zero]⟩
    · simp only [hblk0, Bool.false_eq_true, ↓reduceIte, force_eq]
      have hp_lt := hctx.hp_lt
      have hc0 : Nat.land blk B1 = limb blk 0 := by simpa [limb_zero_idx] using land_B1 blk
      have hc1 : Nat.land (blk >>> 128) B1 = limb blk 1 := land_shift_B1 blk 1
      have hc2 : Nat.land (blk >>> 256) B1 = limb blk 2 := land_shift_B1 blk 2
      have hc3 : Nat.land (blk >>> 384) B1 = limb blk 3 := land_shift_B1 blk 3
      have hlen : (h0 :: h1 :: h2 :: h3 :: rest).length = rest.length + 4 := by simp
      have hdiv' : 4 ∣ rest.length := by rw [hlen] at hdiv; obtain ⟨k, hk⟩ := hdiv; exact ⟨k - 1, by omega⟩
      rw [hlen] at hbound
      have hmul4 : (rest.length + 4) * (ctx.p * ctx.p) = 4 * (ctx.p * ctx.p) + rest.length * (ctx.p * ctx.p) := by ring
      have hs0 := linCombAdd_sound hp_lt hacc_lt hacc_limb (hblk.2 0) hh0_bdd (by omega)
      have hs1 := linCombAdd_sound hp_lt hs0.1 hs0.2.1 (hblk.2 1) hh1_bdd (by omega)
      have hs2 := linCombAdd_sound hp_lt hs1.1 hs1.2.1 (hblk.2 2) hh2_bdd (by omega)
      have hs3 := linCombAdd_sound hp_lt hs2.1 hs2.2.1 (hblk.2 3) hh3_bdd (by omega)
      have hblk'_eq : blk >>> 512 = blk / B ^ 4 := by
        rw [show (512 : Nat) = 128 * 4 by rfl, shiftRight_128_eq]
      have hblk'_bdd : Bounded ctx.p rest.length (blk >>> 512) := by
        rw [hblk'_eq]
        refine ⟨?_, fun i => by rw [limb_div_B_pow]; exact hblk.2 (4 + i)⟩
        rw [Nat.div_lt_iff_lt_mul (pow_pos B_pos 4), ← pow_add]
        simpa [hlen] using hblk.1
      have hrest' : BabyValid ctx h (off + 4) rest := by
        rwa [show off + 1 + 1 + 1 + 1 = off + 4 by omega] at hrest
      have hbound' : bound + ctx.p * ctx.p + ctx.p * ctx.p + ctx.p * ctx.p + ctx.p * ctx.p +
          rest.length * (ctx.p * ctx.p) < H / 2 := by omega
      rw [hc0, hc1, hc2, hc3]
      have ih := linCombGo_sound hctx rest (off + 4) (blk >>> 512)
        (acc + limb blk 0 * h0 + limb blk 1 * h1 + limb blk 2 * h2 + limb blk 3 * h3)
        (bound + ctx.p * ctx.p + ctx.p * ctx.p + ctx.p * ctx.p + ctx.p * ctx.p)
        hdiv' hblk'_bdd hrest' hs3.1 hs3.2.1 hbound'
      refine ⟨ih.1, ?_, ?_⟩
      · intro i; have := ih.2.1 i; rw [hlen]; omega
      · set F := decode ctx.p (ctx.d + 1) ctx.F
        set Hpoly := decode ctx.p ctx.d h
        have hih := ih.2.2
        rw [hs3.2.2, hs2.2.2, hs1.2.2, hs0.2.2, hblk'_eq] at hih
        have hd0 : F ∣ C ((limb blk 0 : Nat) : ZMod ctx.p) * (decode ctx.p ctx.d h0 - Hpoly ^ off) :=
          dvd_mul_of_dvd_right hh0_dvd _
        have hd1 : F ∣ C ((limb blk 1 : Nat) : ZMod ctx.p) * (decode ctx.p ctx.d h1 - Hpoly ^ (off + 1)) :=
          dvd_mul_of_dvd_right hh1_dvd _
        have hd2 : F ∣ C ((limb blk 2 : Nat) : ZMod ctx.p) * (decode ctx.p ctx.d h2 - Hpoly ^ (off + 2)) :=
          dvd_mul_of_dvd_right (by rwa [show off + 1 + 1 = off + 2 by omega] at hh2_dvd) _
        have hd3 : F ∣ C ((limb blk 3 : Nat) : ZMod ctx.p) * (decode ctx.p ctx.d h3 - Hpoly ^ (off + 3)) :=
          dvd_mul_of_dvd_right (by rwa [show off + 1 + 1 + 1 = off + 3 by omega] at hh3_dvd) _
        have hsum := dvd_add hih (dvd_add (dvd_add hd0 hd1) (dvd_add hd2 hd3))
        have hblk_dec : decode ctx.p (rest.length + 4) blk =
            C ((limb blk 0 : Nat) : ZMod ctx.p) +
            C ((limb blk 1 : Nat) : ZMod ctx.p) * X +
            C ((limb blk 2 : Nat) : ZMod ctx.p) * X ^ 2 +
            C ((limb blk 3 : Nat) : ZMod ctx.p) * X ^ 3 +
            X ^ 4 * decode ctx.p rest.length (blk / B ^ 4) := by
          have hsp := decode_split ctx.p 4 rest.length blk
          rw [add_comm 4 rest.length] at hsp; rw [hsp]
          congr 1
          simp only [decode, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
                     pow_zero, mul_one, pow_one, limb_mod_B_pow,
                     show (0 : Nat) < 4 by decide, show (1 : Nat) < 4 by decide,
                     show (2 : Nat) < 4 by decide, show (3 : Nat) < 4 by decide, ↓reduceIte]
        have hcomp : (decode ctx.p (h0 :: h1 :: h2 :: h3 :: rest).length blk).comp Hpoly * Hpoly ^ off =
            C ((limb blk 0 : Nat) : ZMod ctx.p) * Hpoly ^ off +
            C ((limb blk 1 : Nat) : ZMod ctx.p) * Hpoly ^ (off + 1) +
            C ((limb blk 2 : Nat) : ZMod ctx.p) * Hpoly ^ (off + 2) +
            C ((limb blk 3 : Nat) : ZMod ctx.p) * Hpoly ^ (off + 3) +
            (decode ctx.p rest.length (blk / B ^ 4)).comp Hpoly * Hpoly ^ (off + 4) := by
          rw [hlen, hblk_dec]
          simp only [Polynomial.add_comp, Polynomial.C_comp, Polynomial.mul_comp,
                     Polynomial.X_comp, Polynomial.X_pow_comp, pow_add]
          ring
        rw [hcomp, hblk'_eq]
        have halg : decode ctx.p ctx.d (linCombGo (blk / B ^ 4) rest
              (acc + limb blk 0 * h0 + limb blk 1 * h1 + limb blk 2 * h2 + limb blk 3 * h3)) -
            (decode ctx.p ctx.d acc +
              C ((limb blk 0 : Nat) : ZMod ctx.p) * decode ctx.p ctx.d h0 +
              C ((limb blk 1 : Nat) : ZMod ctx.p) * decode ctx.p ctx.d h1 +
              C ((limb blk 2 : Nat) : ZMod ctx.p) * decode ctx.p ctx.d h2 +
              C ((limb blk 3 : Nat) : ZMod ctx.p) * decode ctx.p ctx.d h3 +
              (decode ctx.p rest.length (blk / B ^ 4)).comp Hpoly * Hpoly ^ (off + 4)) +
            (C ((limb blk 0 : Nat) : ZMod ctx.p) * (decode ctx.p ctx.d h0 - Hpoly ^ off) +
             C ((limb blk 1 : Nat) : ZMod ctx.p) * (decode ctx.p ctx.d h1 - Hpoly ^ (off + 1)) +
             (C ((limb blk 2 : Nat) : ZMod ctx.p) * (decode ctx.p ctx.d h2 - Hpoly ^ (off + 2)) +
              C ((limb blk 3 : Nat) : ZMod ctx.p) * (decode ctx.p ctx.d h3 - Hpoly ^ (off + 3)))) =
            decode ctx.p ctx.d (linCombGo (blk / B ^ 4) rest
              (acc + limb blk 0 * h0 + limb blk 1 * h1 + limb blk 2 * h2 + limb blk 3 * h3)) -
            (decode ctx.p ctx.d acc +
              (C ((limb blk 0 : Nat) : ZMod ctx.p) * Hpoly ^ off +
               C ((limb blk 1 : Nat) : ZMod ctx.p) * Hpoly ^ (off + 1) +
               C ((limb blk 2 : Nat) : ZMod ctx.p) * Hpoly ^ (off + 2) +
               C ((limb blk 3 : Nat) : ZMod ctx.p) * Hpoly ^ (off + 3) +
               (decode ctx.p rest.length (blk / B ^ 4)).comp Hpoly * Hpoly ^ (off + 4))) := by ring
        rwa [halg] at hsum
def GiantsValid (ctx : Ctx) (h : Nat) (m : Nat) : Nat → List Nat → Prop
  | 0, [] => True
  | s + 1, gp :: rest =>
    Bounded ctx.p ctx.d gp ∧
    decode ctx.p (ctx.d + 1) ctx.F ∣ decode ctx.p ctx.d gp - (decode ctx.p ctx.d h) ^ (m * 2 ^ s) ∧
    GiantsValid ctx h m s rest
  | _, _ => False
lemma giantPowsGo_sound {ctx : Ctx} (hctx : ValidCtx ctx) {h m : Nat} :
    ∀ (s k pw : Nat) (acc res : List Nat),
    GiantsValid ctx h m k acc → Bounded ctx.p ctx.d pw →
    decode ctx.p (ctx.d + 1) ctx.F ∣ decode ctx.p ctx.d pw - (decode ctx.p ctx.d h) ^ (m * 2 ^ k) →
    giantPowsGo ctx s pw acc = some res →
    GiantsValid ctx h m (k + s) res
  | 0, k, _, acc, res, hacc, _, _, hres => by
    simp only [giantPowsGo, Option.some.injEq] at hres; subst hres; simpa using hacc
  | 1, k, pw, acc, res, hacc, hpw_bdd, hpw_dvd, hres => by
    simp only [giantPowsGo, Option.some.injEq] at hres; subst hres
    exact ⟨hpw_bdd, hpw_dvd, hacc⟩
  | s + 2, k, pw, acc, res, hacc, hpw_bdd, hpw_dvd, hres => by
    simp only [giantPowsGo] at hres
    cases hsq : mulMod ctx pw pw with
    | none => rw [hsq] at hres; simp at hres
    | some pw2 =>
      rw [hsq] at hres
      have hsqs := mulMod_sound hctx hpw_bdd hpw_bdd hsq
      have hpw2_dvd : decode ctx.p (ctx.d + 1) ctx.F ∣
          decode ctx.p ctx.d pw2 - (decode ctx.p ctx.d h) ^ (m * 2 ^ (k + 1)) := by
        set F := decode ctx.p (ctx.d + 1) ctx.F
        set Hpoly := decode ctx.p ctx.d h
        have h2 : F ∣ (decode ctx.p ctx.d pw + Hpoly ^ (m * 2 ^ k)) *
            (decode ctx.p ctx.d pw - Hpoly ^ (m * 2 ^ k)) := dvd_mul_of_dvd_right hpw_dvd _
        have hsum := dvd_add hsqs.2 h2
        have halg : (decode ctx.p ctx.d pw2 - decode ctx.p ctx.d pw * decode ctx.p ctx.d pw) +
            (decode ctx.p ctx.d pw + Hpoly ^ (m * 2 ^ k)) * (decode ctx.p ctx.d pw - Hpoly ^ (m * 2 ^ k)) =
            decode ctx.p ctx.d pw2 - Hpoly ^ (m * 2 ^ (k + 1)) := by
          have : m * 2 ^ (k + 1) = m * 2 ^ k + m * 2 ^ k := by rw [pow_succ]; ring
          rw [this, pow_add]; ring
        rwa [halg] at hsum
      have ih := giantPowsGo_sound hctx (s + 1) (k + 1) pw2 (pw :: acc) res
        ⟨hpw_bdd, hpw_dvd, hacc⟩ hsqs.1 hpw2_dvd hres
      simpa [Nat.add_assoc, Nat.add_comm 1] using ih
lemma evalBlocks_sound {ctx : Ctx} (hctx : ValidCtx ctx) {h m : Nat}
    {baby : List Nat} (hm_len : baby.length = m) (hm_div4 : 4 ∣ m) (hm_le : m ≤ 16)
    (hbv : BabyValid ctx h 0 baby) :
    ∀ (s : Nat) (giants : List Nat) (g r : Nat),
    GiantsValid ctx h m s giants → Bounded ctx.p (m * 2 ^ s) g →
    evalBlocks ctx baby m s giants g = some r →
    Bounded ctx.p ctx.d r ∧
    decode ctx.p (ctx.d + 1) ctx.F ∣
      decode ctx.p ctx.d r - (decode ctx.p (m * 2 ^ s) g).comp (decode ctx.p ctx.d h)
  | 0, [], g, r, _, hg_bdd, hres => by
    simp only [evalBlocks, force_eq, Option.some.injEq] at hres; subst hres
    have hp_pos : 0 < ctx.p := hctx.hp_prime.pos
    have hpH : ctx.p < H / 4 := by have := hctx.hp_lt; unfold H; omega
    have hg_bdd' : Bounded ctx.p baby.length g := by simpa [hm_len] using hg_bdd
    have hbound : 0 + baby.length * (ctx.p * ctx.p) < H / 2 := by
      have := hctx.hp_lt; unfold H; nlinarith
    have hlc := linCombGo_sound hctx baby 0 g 0 0 (by rwa [hm_len]) hg_bdd' hbv (pow_pos B_pos ctx.d)
      (fun i => by simp [limb]) hbound
    have hlc_limb : ∀ i, limb (linCombGo g baby 0) i < H / 2 := fun i =>
      lt_of_le_of_lt (hlc.2.1 i) hbound
    have hsw := swarModExact_sound hp_pos hpH hlc.1 hlc_limb
    have hsw_eq : swarModExact ctx.p ctx.mu ctx.mask64D ctx.onesD ctx.hpOnesD (linCombGo g baby 0) =
        swarModExact ctx.p (H / ctx.p) ((H - 1) * mkOnes ctx.d) (mkOnes ctx.d)
          ((H - ctx.p) * mkOnes ctx.d) (linCombGo g baby 0) := by
      rw [hctx.hmu, hctx.hmaskD64, hctx.hhpOnesD, hctx.honesD]
    rw [hsw_eq]; refine ⟨hsw.1, ?_⟩
    rw [hsw.2]; simpa [hm_len, decode_zero] using hlc.2.2
  | 0, _ :: _, _, _, hgv, _, _ => False.elim hgv
  | s + 1, [], _, _, hgv, _, _ => False.elim hgv
  | s + 1, gp :: gRest, g, r, ⟨hgp_bdd, hgp_dvd, hrest_gv⟩, hg_bdd, hres => by
    simp only [evalBlocks] at hres
    split_ifs at hres with hg0
    · simp only [beq_iff_eq] at hg0; subst hg0; injection hres with hre; subst hre
      exact ⟨⟨pow_pos B_pos ctx.d, fun i => by simp [limb, hctx.hp_prime.pos]⟩, by simp [decode_zero]⟩
    · simp only [force_eq] at hres
      have hsz : m * (1 <<< s) = m * 2 ^ s := by rw [Nat.shiftLeft_eq, one_mul]
      set sz := m * (1 <<< s)
      have hlo_eq : Nat.land g ((1 <<< (128 * sz)) - 1) = g % B ^ sz := land_mask_128 g sz
      have hhi_eq : g >>> (128 * sz) = g / B ^ sz := shiftRight_128_eq g sz
      have hlo_bdd : Bounded ctx.p (m * 2 ^ s) (Nat.land g ((1 <<< (128 * sz)) - 1)) := by
        rw [hlo_eq, hsz]
        refine ⟨Nat.mod_lt _ (pow_pos B_pos _), fun i => ?_⟩
        rw [limb_mod_B_pow]; split_ifs
        · exact hg_bdd.2 i
        · exact hctx.hp_prime.pos
      have hhi_bdd : Bounded ctx.p (m * 2 ^ s) (g >>> (128 * sz)) := by
        rw [hhi_eq, hsz]
        refine ⟨?_, fun i => by rw [limb_div_B_pow]; exact hg_bdd.2 _⟩
        rw [Nat.div_lt_iff_lt_mul (pow_pos B_pos _), ← pow_add]
        have : m * 2 ^ s + m * 2 ^ s = m * 2 ^ (s + 1) := by rw [pow_succ]; ring
        rw [this]; exact hg_bdd.1
      cases hlo_r : evalBlocks ctx baby m s gRest (Nat.land g ((1 <<< (128 * sz)) - 1)) with
      | none => rw [hlo_r] at hres; simp at hres
      | some lo =>
        rw [hlo_r] at hres
        cases hhi_r : evalBlocks ctx baby m s gRest (g >>> (128 * sz)) with
        | none => rw [hhi_r] at hres; simp at hres
        | some hi =>
          rw [hhi_r] at hres; dsimp only at hres
          have ih_lo := evalBlocks_sound hctx hm_len hm_div4 hm_le hbv s gRest _ lo hrest_gv hlo_bdd hlo_r
          have ih_hi := evalBlocks_sound hctx hm_len hm_div4 hm_le hbv s gRest _ hi hrest_gv hhi_bdd hhi_r
          have hg_split : decode ctx.p (m * 2 ^ (s + 1)) g =
              decode ctx.p (m * 2 ^ s) (Nat.land g ((1 <<< (128 * sz)) - 1)) +
              X ^ (m * 2 ^ s) * decode ctx.p (m * 2 ^ s) (g >>> (128 * sz)) := by
            have : m * 2 ^ (s + 1) = m * 2 ^ s + m * 2 ^ s := by rw [pow_succ]; ring
            rw [this, decode_split, hlo_eq, hhi_eq, hsz]
          have hg_comp : (decode ctx.p (m * 2 ^ (s + 1)) g).comp (decode ctx.p ctx.d h) =
              (decode ctx.p (m * 2 ^ s) (Nat.land g ((1 <<< (128 * sz)) - 1))).comp (decode ctx.p ctx.d h) +
              (decode ctx.p ctx.d h) ^ (m * 2 ^ s) *
              (decode ctx.p (m * 2 ^ s) (g >>> (128 * sz))).comp (decode ctx.p ctx.d h) := by
            rw [hg_split, Polynomial.add_comp, Polynomial.mul_comp, Polynomial.X_pow_comp]
          by_cases hhi0 : (hi == 0) = true
          · simp only [hhi0, ↓reduceIte, Option.some.injEq] at hres; subst hres
            simp only [beq_iff_eq] at hhi0; subst hhi0
            refine ⟨ih_lo.1, ?_⟩; rw [hg_comp]
            have hhi_dvd : decode ctx.p (ctx.d + 1) ctx.F ∣
                (decode ctx.p (m * 2 ^ s) (g >>> (128 * sz))).comp (decode ctx.p ctx.d h) := by
              have := ih_hi.2; rw [decode_zero, zero_sub, dvd_neg] at this; exact this
            have hsub := dvd_sub ih_lo.2 (dvd_mul_of_dvd_right hhi_dvd ((decode ctx.p ctx.d h) ^ (m * 2 ^ s)))
            have halg : (decode ctx.p ctx.d lo - (decode ctx.p (m * 2 ^ s) (Nat.land g ((1 <<< (128 * sz)) - 1))).comp (decode ctx.p ctx.d h)) -
                (decode ctx.p ctx.d h) ^ (m * 2 ^ s) * (decode ctx.p (m * 2 ^ s) (g >>> (128 * sz))).comp (decode ctx.p ctx.d h) =
                decode ctx.p ctx.d lo -
                ((decode ctx.p (m * 2 ^ s) (Nat.land g ((1 <<< (128 * sz)) - 1))).comp (decode ctx.p ctx.d h) +
                 (decode ctx.p ctx.d h) ^ (m * 2 ^ s) * (decode ctx.p (m * 2 ^ s) (g >>> (128 * sz))).comp (decode ctx.p ctx.d h)) := by ring
            rwa [halg] at hsub
          · simp only [hhi0, Bool.false_eq_true, ↓reduceIte] at hres
            cases hm : mulMod ctx hi gp with
            | none => rw [hm] at hres; simp at hres
            | some prod =>
              rw [hm] at hres; simp only [Option.some.injEq] at hres; subst hres
              have hms := mulMod_sound hctx ih_hi.1 hgp_bdd hm
              have hp_pos : 0 < ctx.p := hctx.hp_prime.pos
              have hpH : ctx.p < H / 4 := by have := hctx.hp_lt; unfold H; omega
              have hadd_b : ∀ i, limb lo i + limb prod i < B := fun i => by
                have := ih_lo.1.2 i; have := hms.1.2 i; have := hctx.hp_lt; unfold B; omega
              have hadd_lt : lo + prod < B ^ ctx.d := add_lt_B_pow ih_lo.1.1 hms.1.1 hadd_b
              have hadd_limb : ∀ i, limb (lo + prod) i < 2 * ctx.p := fun i => by
                rw [limb_add hadd_b i]; have := ih_lo.1.2 i; have := hms.1.2 i; omega
              have hsw := swarSubP_sound hp_pos hpH hadd_lt hadd_limb
              have hsw_eq : swarSubP ctx.p ctx.hpOnesD ctx.onesD (lo + prod) =
                  swarSubP ctx.p ((H - ctx.p) * mkOnes ctx.d) (mkOnes ctx.d) (lo + prod) := by
                rw [hctx.hhpOnesD, hctx.honesD]
              rw [hsw_eq]; refine ⟨hsw.1, ?_⟩
              rw [hsw.2, decode_add hadd_b, hg_comp]
              set F := decode ctx.p (ctx.d + 1) ctx.F
              set Hpoly := decode ctx.p ctx.d h
              set LoC := (decode ctx.p (m * 2 ^ s) (Nat.land g ((1 <<< (128 * sz)) - 1))).comp Hpoly
              set HiC := (decode ctx.p (m * 2 ^ s) (g >>> (128 * sz))).comp Hpoly
              have h3 : F ∣ decode ctx.p ctx.d hi * (decode ctx.p ctx.d gp - Hpoly ^ (m * 2 ^ s)) :=
                dvd_mul_of_dvd_right hgp_dvd _
              have h4 : F ∣ (decode ctx.p ctx.d hi - HiC) * Hpoly ^ (m * 2 ^ s) :=
                dvd_mul_of_dvd_left ih_hi.2 _
              have hsum := dvd_add (dvd_add ih_lo.2 hms.2) (dvd_add h3 h4)
              have halg : (decode ctx.p ctx.d lo - LoC) +
                  (decode ctx.p ctx.d prod - decode ctx.p ctx.d hi * decode ctx.p ctx.d gp) +
                  (decode ctx.p ctx.d hi * (decode ctx.p ctx.d gp - Hpoly ^ (m * 2 ^ s)) +
                   (decode ctx.p ctx.d hi - HiC) * Hpoly ^ (m * 2 ^ s)) =
                  decode ctx.p ctx.d lo + decode ctx.p ctx.d prod - (LoC + Hpoly ^ (m * 2 ^ s) * HiC) := by ring
              rwa [halg] at hsum
lemma composeMod_sound {ctx : Ctx} (hctx : ValidCtx ctx) {g h r : Nat}
    (hg : Bounded ctx.p ctx.d g) (hh : Bounded ctx.p ctx.d h)
    (hres : composeMod ctx g h = some r) :
    Bounded ctx.p ctx.d r ∧
    decode ctx.p (ctx.d + 1) ctx.F ∣
      decode ctx.p ctx.d r - (decode ctx.p ctx.d g).comp (decode ctx.p ctx.d h) := by
  simp only [composeMod] at hres
  set kBaby := if ctx.d <= 16 then 2 else if ctx.d <= 64 then 3 else 4
  set m := 1 <<< kBaby
  set s := if ctx.d <= m then 0
    else if ctx.d <= 2 * m then 1
    else if ctx.d <= 4 * m then 2
    else if ctx.d <= 8 * m then 3
    else if ctx.d <= 16 * m then 4
    else 5
  have hm_eq : m = 2 ^ kBaby := by simp [m, Nat.shiftLeft_eq]
  have hm_div4 : 4 ∣ m := by simp only [m, kBaby]; split_ifs <;> decide
  have hm_le : m ≤ 16 := by
    have hk : kBaby ≤ 4 := by simp only [kBaby]; split_ifs <;> omega
    rw [hm_eq]; calc 2 ^ kBaby ≤ 2 ^ 4 := Nat.pow_le_pow_right (by decide) hk
      _ = 16 := by decide
  have hd_le : ctx.d ≤ m * 2 ^ s := by
    have hd305 := hctx.hd305; simp only [m, s, kBaby] at *; split_ifs <;> omega
  cases hbt : babyTree ctx h kBaby with
  | none => rw [hbt] at hres; simp at hres
  | some p0 =>
    cases p0 with
    | mk baby hm =>
      rw [hbt] at hres; dsimp only at hres
      cases hgp : giantPowsGo ctx s hm [] with
      | none => rw [hgp] at hres; simp at hres
      | some giants =>
        rw [hgp] at hres; dsimp only at hres
        have hbts := babyTree_sound hctx hh kBaby baby hm hbt
        have hgps := giantPowsGo_sound hctx (m := m) s 0 hm [] giants trivial hbts.2.2.1
          (by simpa [hm_eq] using hbts.2.2.2) hgp
        have hg_bdd' : Bounded ctx.p (m * 2 ^ s) g :=
          ⟨lt_of_lt_of_le hg.1 (Nat.pow_le_pow_right B_pos hd_le), hg.2⟩
        have hev := evalBlocks_sound hctx (by rw [hbts.1, hm_eq]) hm_div4 hm_le hbts.2.1 s giants g r
          (by simpa using hgps) hg_bdd' hres
        refine ⟨hev.1, ?_⟩; rw [decode_eq_of_lt hg.1 hd_le] at hev; exact hev.2
lemma listAt_mem {α : Type} : ∀ (l : List α) (i : Nat) (x : α),
    listAt l i = some x → x ∈ l
  | [], _, _, h => by simp [listAt] at h
  | y :: _, 0, x, h => by simp [listAt] at h; subst h; exact List.mem_cons_self ..
  | _ :: xs, i + 1, x, h => List.mem_cons_of_mem _ (listAt_mem xs i x h)
def ChainValid (ctx : Ctx) (acc : List (Nat × Nat)) : Prop :=
  ∀ e y, (e, y) ∈ acc →
    Bounded ctx.p ctx.d y ∧
    decode ctx.p (ctx.d + 1) ctx.F ∣ decode ctx.p ctx.d y - X ^ (ctx.p ^ e)
lemma runChain_sound {ctx : Ctx} (hctx : ValidCtx ctx) :
    ∀ steps acc res, ChainValid ctx acc → runChain ctx steps acc = some res → ChainValid ctx res
  | [], acc, res, hval, hres => by
    simp only [runChain, Option.some.injEq] at hres; subst hres; exact hval
  | s :: rest, acc, res, hval, hres => by
    have : Fact ctx.p.Prime := ⟨hctx.hp_prime⟩
    unfold runChain at hres; unfold runChainStep at hres
    cases hi : listAt acc s.1 with
    | none => rw [hi] at hres; simp at hres
    | some a1 =>
      cases a1 with
      | mk e1 p1 =>
        rw [hi] at hres
        cases hj : listAt acc s.2 with
        | none => rw [hj] at hres; simp at hres
        | some a2 =>
          cases a2 with
          | mk e2 p2 =>
            rw [hj] at hres; dsimp only at hres
            cases hc : composeMod ctx p1 p2 with
            | none => rw [hc] at hres; simp at hres
            | some p3 =>
              rw [hc] at hres; simp only [force_eq] at hres
              have h1 := hval e1 p1 (listAt_mem acc s.1 (e1, p1) hi)
              have h2 := hval e2 p2 (listAt_mem acc s.2 (e2, p2) hj)
              have hcs := composeMod_sound hctx h1.1 h2.1 hc
              have hp3_dvd : decode ctx.p (ctx.d + 1) ctx.F ∣
                  decode ctx.p ctx.d p3 - X ^ (ctx.p ^ (e1 + e2)) := by
                have hsum := dvd_add hcs.2 (comp_frob_mod h1.2 h2.2)
                rwa [sub_add_sub_cancel] at hsum
              apply runChain_sound hctx rest ((e1 + e2, p3) :: acc) res _ hres
              intro e y hmem
              rcases List.mem_cons.mp hmem with heq | hmem_old
              · injection heq with he hy; subst he; subst hy; exact ⟨hcs.1, hp3_dvd⟩
              · exact hval e y hmem_old
def CoprimeAt (ctx : Ctx) (q : Nat) : Prop :=
  ∀ g : (ZMod ctx.p)[X], Irreducible g →
    g ∣ decode ctx.p (ctx.d + 1) ctx.F →
    g ∣ X ^ (ctx.p ^ (ctx.d / q)) - X → False
lemma checkBezout_sound {ctx : Ctx} (hctx : ValidCtx ctx) {bits : Nat}
    {chain : List (Nat × Nat)} (hcv : ChainValid ctx chain) :
    ∀ checks : List (Nat × Nat × Nat),
    checkBezout ctx bits chain checks = true →
    ∀ q ∈ checks.map Prod.fst, CoprimeAt ctx q
  | [], _, _, hmem => nomatch hmem
  | (q, idx, uPack) :: rest, hchk, q', hq'_mem => by
    have : Fact ctx.p.Prime := ⟨hctx.hp_prime⟩
    simp only [checkBezout] at hchk
    cases hidx : listAt chain idx with
    | none => rw [hidx] at hchk; simp at hchk
    | some pair =>
      cases pair with
      | mk e hk =>
        rw [hidx] at hchk; dsimp only at hchk
        by_cases he : (e != ctx.d / q) = true
        · simp [he] at hchk
        · simp only [he, Bool.false_eq_true, ↓reduceIte, force_eq] at hchk
          have he_eq : e = ctx.d / q := by simpa using he
          subst he_eq
          set gNat := swarSubP ctx.p ctx.hpOnesD ctx.onesD (hk + (ctx.p - 1) * B)
          set uRaw := Nat.land (unpackPoly bits 10 ctx.d uPack) (16383 * ctx.onesD)
          set uNat := swarModExact ctx.p ctx.mu ctx.mask64D ctx.onesD ctx.hpOnesD uRaw
          cases hmul : mulMod ctx gNat uNat with
          | none => rw [hmul] at hchk; simp at hchk
          | some prod =>
            rw [hmul] at hchk
            cases prod with
            | zero => simp at hchk
            | succ k =>
              cases k with
              | succ _ => simp at hchk
              | zero =>
                rcases List.mem_cons.mp hq'_mem with hq_eq | hq'_rest
                · subst q'
                  intro g hgirr hgf hgx
                  have hd2 := hctx.hd2
                  have hp_pos : 0 < ctx.p := hctx.hp_prime.pos
                  have hp_lt := hctx.hp_lt
                  have hpH : ctx.p < H / 4 := by unfold H; omega
                  have hhk := hcv (ctx.d / q) hk (listAt_mem chain idx (ctx.d / q, hk) hidx)
                  have hpm1_lt : ctx.p - 1 < B := by unfold B; omega
                  have hpm1_B_lt : (ctx.p - 1) * B < B ^ ctx.d := by
                    have h1 : (ctx.p - 1) * B < B ^ 2 := by
                      rw [sq]; exact Nat.mul_lt_mul_of_pos_right hpm1_lt B_pos
                    exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right B_pos hd2)
                  have hpm1_limb : ∀ i, limb ((ctx.p - 1) * B) i = if i = 1 then ctx.p - 1 else 0 := fun i => by
                    have h1 := limb_mul_B_pow (ctx.p - 1) 1 i; rw [pow_one] at h1; rw [h1]
                    by_cases hi1 : i = 1
                    · subst hi1; simp [limb, Nat.mod_eq_of_lt hpm1_lt]
                    · split_ifs with hle
                      · have : ctx.p - 1 < B ^ 1 := by simpa using hpm1_lt
                        rw [limb_of_lt this (by omega : 1 ≤ i - 1)]
                      · rfl
                  have hadd_b : ∀ i, limb hk i + limb ((ctx.p - 1) * B) i < B := fun i => by
                    rw [hpm1_limb i]; have := hhk.1.2 i; split_ifs <;> (unfold B; omega)
                  have hadd_lt : hk + (ctx.p - 1) * B < B ^ ctx.d := add_lt_B_pow hhk.1.1 hpm1_B_lt hadd_b
                  have hadd_limb : ∀ i, limb (hk + (ctx.p - 1) * B) i < 2 * ctx.p := fun i => by
                    rw [limb_add hadd_b i, hpm1_limb i]; have := hhk.1.2 i; split_ifs <;> omega
                  have hsw_g := swarSubP_sound hp_pos hpH hadd_lt hadd_limb
                  dsimp only at hsw_g
                  have hgNat_eq : gNat = swarSubP ctx.p ((H - ctx.p) * mkOnes ctx.d) (mkOnes ctx.d)
                      (hk + (ctx.p - 1) * B) := by simp only [gNat, hctx.hhpOnesD, hctx.honesD]
                  rw [← hgNat_eq] at hsw_g
                  have huRaw_lt : uRaw < B ^ ctx.d := by
                    apply lt_of_le_of_lt (land_le_right _ _); rw [hctx.honesD]
                    have hsc : ∀ j, 16383 * limb (mkOnes ctx.d) j < B := fun j => by
                      rw [limb_mkOnes]; split_ifs <;> decide
                    exact mul_scalar_lt_B_pow (mkOnes_lt ctx.d) hsc
                  have huRaw_limb : ∀ i, limb uRaw i < H / 2 := fun i => by
                    have h1 : limb uRaw i < 16384 := by
                      simpa only [uRaw, hctx.honesD] using limb_land_mask14 (unpackPoly bits 10 ctx.d uPack) ctx.d i
                    unfold H; omega
                  have hsw_u := swarModExact_sound hp_pos hpH huRaw_lt huRaw_limb
                  dsimp only at hsw_u
                  have huNat_eq : uNat = swarModExact ctx.p (H / ctx.p) ((H - 1) * mkOnes ctx.d)
                      (mkOnes ctx.d) ((H - ctx.p) * mkOnes ctx.d) uRaw := by
                    simp only [uNat, hctx.hmu, hctx.hmaskD64, hctx.hhpOnesD, hctx.honesD]
                  rw [← huNat_eq] at hsw_u
                  have hms := mulMod_sound hctx hsw_g.1 hsw_u.1 hmul
                  have hdec_gNat : decode ctx.p ctx.d gNat = decode ctx.p ctx.d hk - X := by
                    rw [hsw_g.2, decode_add hadd_b]
                    have hdec_pm1 : decode ctx.p ctx.d ((ctx.p - 1) * B) = -X := by
                      have hsc : ∀ i, (ctx.p - 1) * limb B i < B := fun i => by
                        have hB2 : B < B ^ 2 := by rw [sq]; exact lt_mul_of_one_lt_right B_pos one_lt_B
                        by_cases hi1 : i = 1
                        · subst hi1; simp [limb, Nat.div_self B_pos, Nat.mod_eq_of_lt one_lt_B, hpm1_lt]
                        · by_cases hi0 : i = 0
                          · subst hi0; simp [limb]
                          · rw [limb_of_lt hB2 (by omega : 2 ≤ i), mul_zero]; exact B_pos
                      rw [decode_mul_scalar hsc, decode_B hd2]
                      have hneg1 : ((ctx.p - 1 : Nat) : ZMod ctx.p) = -1 := by
                        rw [Nat.cast_sub hp_pos, ZMod.natCast_self, zero_sub, Nat.cast_one]
                      rw [hneg1, map_neg, map_one, neg_one_mul]
                    rw [hdec_pm1, sub_eq_add_neg]
                  have hg_dvd_gNat : g ∣ decode ctx.p ctx.d gNat := by
                    rw [hdec_gNat]
                    have hsum := dvd_add (dvd_trans hgf hhk.2) hgx
                    rwa [sub_add_sub_cancel] at hsum
                  have hg_dvd_1sub : g ∣ 1 - decode ctx.p ctx.d gNat * decode ctx.p ctx.d uNat := by
                    have h1 := dvd_trans hgf hms.2; rwa [decode_one (by omega : 1 ≤ ctx.d)] at h1
                  have hg_dvd_1 : g ∣ 1 := by
                    have h2 := dvd_add hg_dvd_1sub (dvd_mul_of_dvd_left hg_dvd_gNat (decode ctx.p ctx.d uNat))
                    rwa [sub_add_cancel] at h2
                  exact hgirr.not_isUnit (isUnit_of_dvd_one hg_dvd_1)
                · exact checkBezout_sound hctx hcv rest hchk q' hq'_rest
def InitsValid (ctx : Ctx) (bits : Nat) (inits : List (Nat × Nat)) : Prop :=
  ∀ e pk, (e, pk) ∈ inits →
    (e = 1 ∧ pk = 0) ∨
    (Bounded ctx.p ctx.d (unpackPoly bits 10 ctx.d pk) ∧
     decode ctx.p (ctx.d + 1) ctx.F ∣ decode ctx.p ctx.d (unpackPoly bits 10 ctx.d pk) - X ^ (ctx.p ^ e))
lemma checkOuts_sound {ctx : Ctx} {bits : Nat} {chain : List (Nat × Nat)}
    (hcv : ChainValid ctx chain) :
    ∀ outs : List (Nat × Nat × Nat),
    checkOuts ctx bits chain outs = true →
    InitsValid ctx bits (outs.map fun t => (t.1, t.2.2))
  | [], _, _, _, hmem => nomatch hmem
  | (e, idx, pk) :: rest, hchk, e0, pk0, hmem => by
    simp only [checkOuts] at hchk
    simp only [List.map_cons, List.mem_cons] at hmem
    by_cases he1 : (e == 1 && pk == 0) = true
    · simp only [he1, ↓reduceIte] at hchk
      simp only [Bool.and_eq_true, beq_iff_eq] at he1
      rcases hmem with hhead | htail
      · injection hhead with he0 hpk0; subst he0; subst hpk0; exact Or.inl he1
      · exact checkOuts_sound hcv rest hchk e0 pk0 htail
    · simp only [he1, Bool.false_eq_true, ↓reduceIte] at hchk
      cases hidx : listAt chain idx with
      | none => rw [hidx] at hchk; simp at hchk
      | some pair =>
        cases pair with
        | mk e' y =>
          rw [hidx] at hchk; dsimp only at hchk
          by_cases heq : (e' == e && y == unpackPoly bits 10 ctx.d pk) = true
          · simp only [heq, ↓reduceIte] at hchk
            simp only [Bool.and_eq_true, beq_iff_eq] at heq
            obtain ⟨he_eq, hy_eq⟩ := heq
            subst e'
            rcases hmem with hhead | htail
            · injection hhead with he0 hpk0; subst e0; subst pk0; rw [← hy_eq]
              exact Or.inr (hcv e y (listAt_mem chain idx (e, y) hidx))
            · exact checkOuts_sound hcv rest hchk e0 pk0 htail
          · simp [heq] at hchk
structure MkCtxSpec (n p : Nat) (ctx : Ctx) : Prop where
  hn_lo : 2 < n
  hn_hi : n ≤ 302
  hp_prime : Nat.Prime p
  hnp : n < p
  hp_ub : p ≤ (n - 1) * (2 * n - 1)
  hd : ctx.d = n - 1
  hp : ctx.p = p
  hvalid : ValidCtx ctx
  hmon : (decode ctx.p (ctx.d + 1) ctx.F).Monic
  hdeg : (decode ctx.p (ctx.d + 1) ctx.F).natDegree = ctx.d
  hirr : Irreducible (decode ctx.p (ctx.d + 1) ctx.F) →
    Irreducible ((OMA.S_oeis_a386850.P n).map (algebraMap ℤ (ZMod p)))
lemma mkCtx_sound {n p inv : Nat} {ctx : Ctx} (h : mkCtx n p inv = some ctx) :
    MkCtxSpec n p ctx := by
  unfold mkCtx at h
  by_cases hrange : (!(decide (2 < n) && decide (n ≤ 302) && decide (n < p) &&
      decide (p ≤ (n - 1) * (2 * n - 1)) && decide (p < 16384))) = true
  · simp [hrange] at h
  · simp only [hrange, Bool.false_eq_true, ↓reduceIte] at h
    by_cases hprime : (!isPrimeCheck p) = true
    · simp [hprime] at h
    · simp only [hprime, Bool.false_eq_true, ↓reduceIte] at h
      simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true, decide_eq_true_eq] at hrange
      have hn_lo : 2 < n := hrange.1.1.1.1
      have hn_hi : n ≤ 302 := hrange.1.1.1.2
      have hnp : n < p := hrange.1.1.2
      have hp_ub : p ≤ (n - 1) * (2 * n - 1) := hrange.1.2
      have hp_lt : p < 16384 := hrange.2
      have hp_prime : Nat.Prime p := isPrimeCheck_sound (by simpa using hprime)
      have : Fact p.Prime := ⟨hp_prime⟩
      cases hbf : buildFOuter n p inv 20 0 1 1 0 with
      | mk jFin rest =>
        cases rest with
        | mk cFin rest2 =>
          cases rest2 with
          | mk bjFin F =>
            rw [hbf] at h; dsimp only at h
            by_cases hcheckF : (jFin != n || (cFin * inv) % p != 1) = true
            · simp [hcheckF] at h
            · simp only [hcheckF, Bool.false_eq_true, ↓reduceIte, force_eq, Option.some.injEq] at h
              simp only [Bool.or_eq_true, bne_iff_ne, not_or, not_ne_iff] at hcheckF
              obtain ⟨hjFin, hinv1⟩ := hcheckF
              subst jFin
              subst h
              have hpB : p < B := by unfold B; omega
              obtain ⟨hF_bdd, _, hF_mon, hF_deg, hF_irr⟩ := buildF_complete hn_lo hpB hbf hinv1
              have hd_eq : n - 1 + 1 = n := by omega
              have hF_bdd' : Bounded p (n - 1 + 1) F := by rwa [hd_eq]
              have hG_bdd : Bounded 16384 (n - 1 + 1)
                  (Nat.land (buildG (n - 1) p (H / p) F) (16383 * mkOnes (n - 1 + 1))) := by
                refine ⟨?_, fun i => limb_land_mask14 _ (n - 1 + 1) i⟩
                apply lt_of_le_of_lt (land_le_right _ _)
                have hsc : ∀ j, 16383 * limb (mkOnes (n - 1 + 1)) j < B := fun j => by
                  rw [limb_mkOnes]; split_ifs <;> decide
                exact mul_scalar_lt_B_pow (mkOnes_lt _) hsc
              exact {
                hn_lo, hn_hi, hp_prime, hnp, hp_ub, hd := rfl, hp := rfl,
                hvalid := {
                  hd2 := by dsimp only; omega, hd305 := by dsimp only; omega, hp_prime, hp_lt,
                  hmu := rfl, hshD := rfl, hmaskD := rfl, honesD := rfl,
                  hmaskD64 := rfl, hhpOnesD := rfl, hones2 := rfl, hmask2 := rfl,
                  hhpOnes2 := rfl, hpad2 := rfl, hF_bdd := hF_bdd', hG_bdd
                },
                hmon := by rwa [hd_eq],
                hdeg := by rwa [hd_eq],
                hirr := by rwa [hd_eq]
              }
lemma B_bounded {ctx : Ctx} (hctx : ValidCtx ctx) : Bounded ctx.p ctx.d B := by
  have hd2 := hctx.hd2
  have hB2 : B < B ^ 2 := by rw [sq]; exact lt_mul_of_one_lt_right B_pos one_lt_B
  refine ⟨lt_of_lt_of_le hB2 (Nat.pow_le_pow_right B_pos hd2), fun i => ?_⟩
  by_cases hi1 : i = 1
  · subst hi1; simp [limb, Nat.div_self B_pos, Nat.mod_eq_of_lt one_lt_B, hctx.hp_prime.one_lt]
  · by_cases hi0 : i = 0
    · subst hi0; simp [limb, hctx.hp_prime.pos]
    · rw [limb_of_lt hB2 (by omega : 2 ≤ i)]; exact hctx.hp_prime.pos
lemma init_chain_valid {ctx : Ctx} (hctx : ValidCtx ctx) {xp : Nat}
    (hxp : powMod ctx B ctx.p = some xp) : ChainValid ctx [(1, xp)] := by
  have hlt : ctx.p < 65536 := by have := hctx.hp_lt; omega
  have hxps := powMod_sound hctx hlt (B_bounded hctx) hxp
  have hxp_dvd : decode ctx.p (ctx.d + 1) ctx.F ∣ decode ctx.p ctx.d xp - X ^ (ctx.p ^ 1) := by
    have := hxps.2; rw [decode_B hctx.hd2] at this; simpa using this
  intro e y hmem
  simp only [List.mem_singleton, Prod.mk.injEq] at hmem
  obtain ⟨rfl, rfl⟩ := hmem
  exact ⟨hxps.1, hxp_dvd⟩
lemma unpackInits_sound {ctx : Ctx} (hctx : ValidCtx ctx) {bits : Nat} :
    ∀ inits res, InitsValid ctx bits inits → unpackInits ctx bits inits = some res → ChainValid ctx res
  | [], res, _, hres => by
    simp only [unpackInits, Option.some.injEq] at hres; subst hres
    intro _ _ hmem; exact nomatch hmem
  | (e, pk) :: rest, res, hval, hres => by
    simp only [unpackInits] at hres
    cases hrec : unpackInits ctx bits rest with
    | none => rw [hrec] at hres; simp at hres
    | some rest' =>
      rw [hrec] at hres; dsimp only at hres
      have hrest_cv := unpackInits_sound hctx rest rest'
        (fun e0 pk0 hm => hval e0 pk0 (List.mem_cons_of_mem _ hm)) hrec
      by_cases he1 : (e == 1 && pk == 0) = true
      · simp only [he1, ↓reduceIte] at hres
        cases hxp : powMod ctx B ctx.p with
        | none => rw [hxp] at hres; simp at hres
        | some xp =>
          rw [hxp] at hres; simp only [Option.some.injEq] at hres; subst hres
          have hxp_cv := init_chain_valid hctx hxp
          intro e0 y0 hmem
          rcases List.mem_cons.mp hmem with hhead | htail
          · injection hhead with he0 hy0; subst e0; subst y0
            exact hxp_cv 1 xp (List.mem_cons_self ..)
          · exact hrest_cv e0 y0 htail
      · simp only [he1, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hres; subst hres
        have hhead_v := hval e pk (List.mem_cons_self ..)
        rcases hhead_v with ⟨he_eq, hpk_eq⟩ | hv
        · exfalso; subst he_eq; subst hpk_eq; simp at he1
        · intro e0 y0 hmem
          rcases List.mem_cons.mp hmem with hhead | htail
          · injection hhead with he0 hy0; subst he0; subst hy0; exact hv
          · exact hrest_cv e0 y0 htail
abbrev Goal (n : Nat) : Prop :=
  ∃ p : Nat, Nat.Prime p ∧ n < p ∧ p ≤ (n - 1) * (2 * n - 1) ∧
    Irreducible ((OMA.S_oeis_a386850.P n).map (algebraMap ℤ (ZMod p)))
lemma finish_rabin {n p : Nat} {ctx : Ctx} (hspec : MkCtxSpec n p ctx)
    {qs : List Nat} (hpf : checkPrimeFactors (n - 1) qs = true)
    {tail : List (Nat × Nat)} (hcv : ChainValid ctx ((ctx.d, B) :: tail))
    (hcop : ∀ q ∈ qs, CoprimeAt ctx q) : Goal n := by
  have : Fact ctx.p.Prime := ⟨hspec.hvalid.hp_prime⟩
  have hhead := hcv ctx.d B (List.mem_cons_self ..)
  have hfrob : decode ctx.p (ctx.d + 1) ctx.F ∣ X ^ (ctx.p ^ ctx.d) - X := by
    have h1 := hhead.2; rw [decode_B hspec.hvalid.hd2] at h1
    have h2 : (X : (ZMod ctx.p)[X]) ^ (ctx.p ^ ctx.d) - X = -(X - X ^ (ctx.p ^ ctx.d)) := by ring
    rw [h2]; exact dvd_neg.mpr h1
  refine ⟨p, hspec.hp_prime, hspec.hnp, hspec.hp_ub, hspec.hirr ?_⟩
  apply rabin_irreducible (by rw [hspec.hdeg]; have := hspec.hvalid.hd2; omega) hspec.hmon
  · rw [hspec.hdeg]; exact hfrob
  · intro q hqp hqd g hgirr hgf hgx
    rw [hspec.hdeg] at hqd hgx
    have hqd' : q ∣ n - 1 := by rwa [← hspec.hd]
    have hq_mem : q ∈ qs := checkPrimeFactors_sound qs (n - 1) hpf q hqp hqd'
    exact hcop q hq_mem g hgirr hgf hgx
theorem s1 {n p inv bits : Nat} {steps : List (Nat × Nat)}
    {checks : List (Nat × Nat × Nat)} (hp : R (vc n p inv bits steps checks)) : Goal n := by
  have h := hp.down
  unfold vc at h
  by_cases hpf : (!checkPrimeFactors (n - 1) (checks.map Prod.fst)) = true
  · simp [hpf] at h
  · simp only [hpf, Bool.false_eq_true, ↓reduceIte] at h
    have hpf_ok : checkPrimeFactors (n - 1) (checks.map Prod.fst) = true := by simpa using hpf
    cases hmk : mkCtx n p inv with
    | none => rw [hmk] at h; simp at h
    | some ctx =>
      rw [hmk] at h; dsimp only at h
      have hspec := mkCtx_sound hmk
      cases hxp : powMod ctx B p with
      | none => rw [hxp] at h; simp at h
      | some xp =>
        rw [hxp] at h; dsimp only at h
        cases hch : runChain ctx steps [(1, xp)] with
        | none => rw [hch] at h; simp at h
        | some chain =>
          rw [hch] at h; dsimp only at h
          cases chain with
          | nil => simp at h
          | cons head tail =>
            cases head with
            | mk ed hd =>
              dsimp only at h
              by_cases hhead : (ed != ctx.d || hd != B) = true
              · simp [hhead] at h
              · simp only [hhead, Bool.false_eq_true, ↓reduceIte] at h
                simp only [Bool.or_eq_true, bne_iff_ne, not_or, not_ne_iff] at hhead
                obtain ⟨hed, hhd⟩ := hhead
                subst hed; subst hhd
                have hinit := init_chain_valid hspec.hvalid (by rwa [hspec.hp])
                have hcv := runChain_sound hspec.hvalid steps [(1, xp)] ((ctx.d, B) :: tail) hinit hch
                exact finish_rabin hspec hpf_ok hcv (checkBezout_sound hspec.hvalid hcv checks h)
lemma vf_sound {n p inv bits : Nat} {steps : List (Nat × Nat)}
    {checks outs : List (Nat × Nat × Nat)}
    (h : vf n p inv bits steps checks outs = true) :
    ∃ ctx, mkCtx n p inv = some ctx ∧ MkCtxSpec n p ctx ∧
      InitsValid ctx bits (outs.map fun t => (t.1, t.2.2)) ∧
      (∀ q ∈ checks.map Prod.fst, CoprimeAt ctx q) := by
  unfold vf at h
  cases hmk : mkCtx n p inv with
  | none => rw [hmk] at h; simp at h
  | some ctx =>
    rw [hmk] at h; dsimp only at h
    have hspec := mkCtx_sound hmk
    cases hxp : powMod ctx B p with
    | none => rw [hxp] at h; simp at h
    | some xp =>
      rw [hxp] at h; dsimp only at h
      cases hch : runChain ctx steps [(1, xp)] with
      | none => rw [hch] at h; simp at h
      | some chain =>
        rw [hch] at h; dsimp only at h
        by_cases hbz : checkBezout ctx bits chain checks = true
        · simp only [hbz, ↓reduceIte] at h
          have hinit := init_chain_valid hspec.hvalid (by rwa [hspec.hp])
          have hcv := runChain_sound hspec.hvalid steps [(1, xp)] chain hinit hch
          exact ⟨ctx, rfl, hspec, checkOuts_sound hcv outs h, checkBezout_sound hspec.hvalid hcv checks hbz⟩
        · simp [hbz] at h
lemma vm_sound {n p inv bits : Nat} {ctx : Ctx}
    (hmk : mkCtx n p inv = some ctx) (hspec : MkCtxSpec n p ctx)
    {inits : List (Nat × Nat)} {steps : List (Nat × Nat)}
    {checks outs : List (Nat × Nat × Nat)}
    (hinit : InitsValid ctx bits inits)
    (h : vm n p inv bits inits steps checks outs = true) :
    InitsValid ctx bits (outs.map fun t => (t.1, t.2.2)) ∧
    (∀ q ∈ checks.map Prod.fst, CoprimeAt ctx q) := by
  unfold vm at h; rw [hmk] at h; dsimp only at h
  cases hui : unpackInits ctx bits inits with
  | none => rw [hui] at h; simp at h
  | some initChain =>
    rw [hui] at h; dsimp only at h
    cases hch : runChain ctx steps initChain with
    | none => rw [hch] at h; simp at h
    | some chain =>
      rw [hch] at h; dsimp only at h
      by_cases hbz : checkBezout ctx bits chain checks = true
      · simp only [hbz, ↓reduceIte] at h
        have hcv := runChain_sound hspec.hvalid steps initChain chain
          (unpackInits_sound hspec.hvalid inits initChain hinit hui) hch
        exact ⟨checkOuts_sound hcv outs h, checkBezout_sound hspec.hvalid hcv checks hbz⟩
      · simp [hbz] at h
lemma vl_sound {n p inv bits : Nat} {ctx : Ctx}
    (hmk : mkCtx n p inv = some ctx) (hspec : MkCtxSpec n p ctx)
    {prevQs : List Nat} {inits : List (Nat × Nat)} {steps : List (Nat × Nat)}
    {checks : List (Nat × Nat × Nat)}
    (hinit : InitsValid ctx bits inits)
    (hprev : ∀ q ∈ prevQs, CoprimeAt ctx q)
    (h : vl n p inv bits prevQs inits steps checks = true) : Goal n := by
  unfold vl at h
  by_cases hpf : (!checkPrimeFactors (n - 1) (prevQs ++ checks.map Prod.fst)) = true
  · simp [hpf] at h
  · simp only [hpf, Bool.false_eq_true, ↓reduceIte] at h
    have hpf_ok : checkPrimeFactors (n - 1) (prevQs ++ checks.map Prod.fst) = true := by simpa using hpf
    rw [hmk] at h; dsimp only at h
    cases hui : unpackInits ctx bits inits with
    | none => rw [hui] at h; simp at h
    | some initChain =>
      rw [hui] at h; dsimp only at h
      cases hch : runChain ctx steps initChain with
      | none => rw [hch] at h; simp at h
      | some chain =>
        rw [hch] at h; dsimp only at h
        cases chain with
        | nil => simp at h
        | cons head tail =>
          cases head with
          | mk ed hd =>
            dsimp only at h
            by_cases hhead : (ed != ctx.d || hd != B) = true
            · simp [hhead] at h
            · simp only [hhead, Bool.false_eq_true, ↓reduceIte] at h
              simp only [Bool.or_eq_true, bne_iff_ne, not_or, not_ne_iff] at hhead
              obtain ⟨hed, hhd⟩ := hhead
              subst hed; subst hhd
              have hcv := runChain_sound hspec.hvalid steps initChain ((ctx.d, B) :: tail)
                (unpackInits_sound hspec.hvalid inits initChain hinit hui) hch
              have hbz := checkBezout_sound hspec.hvalid hcv checks h
              refine finish_rabin hspec hpf_ok hcv (fun q hq => ?_)
              rcases List.mem_append.mp hq with hq1 | hq2
              · exact hprev q hq1
              · exact hbz q hq2
theorem s2 {n p inv bits : Nat}
    {s0 s1 : List (Nat × Nat)} {c0 o0 c1 : List (Nat × Nat × Nat)}
    {i1 : List (Nat × Nat)} {pq : List Nat}
    (h0 : R (vf n p inv bits s0 c0 o0))
    (h1 : R (vl n p inv bits pq i1 s1 c1))
    (hlink : o0.map (fun t => (t.1, t.2.2)) = i1 := by rfl)
    (hqs : pq = c0.map Prod.fst := by rfl) : Goal n := by
  obtain ⟨ctx, hmk, hspec, hcv0, hbz0⟩ := vf_sound h0.down
  rw [hlink] at hcv0
  exact vl_sound hmk hspec hcv0 (by rw [hqs]; exact hbz0) h1.down
theorem s3 {n p inv bits : Nat}
    {s0 s1 s2 : List (Nat × Nat)} {c0 o0 c1 o1 c2 : List (Nat × Nat × Nat)}
    {i1 i2 : List (Nat × Nat)} {pq : List Nat}
    (h0 : R (vf n p inv bits s0 c0 o0))
    (h1 : R (vm n p inv bits i1 s1 c1 o1))
    (h2 : R (vl n p inv bits pq i2 s2 c2))
    (hlink01 : o0.map (fun t => (t.1, t.2.2)) = i1 := by rfl)
    (hlink12 : o1.map (fun t => (t.1, t.2.2)) = i2 := by rfl)
    (hqs : pq = c0.map Prod.fst ++ c1.map Prod.fst := by rfl) : Goal n := by
  obtain ⟨ctx, hmk, hspec, hcv0, hbz0⟩ := vf_sound h0.down
  rw [hlink01] at hcv0
  obtain ⟨hcv1, hbz1⟩ := vm_sound hmk hspec hcv0 h1.down
  rw [hlink12] at hcv1
  refine vl_sound hmk hspec hcv1 (fun q hq => ?_) h2.down
  rw [hqs] at hq
  rcases List.mem_append.mp hq with hq0 | hq1
  · exact hbz0 q hq0
  · exact hbz1 q hq1
private lemma rc {k m : Nat} (h : Goal k) (rest : ∀ n, k + 1 ≤ n → n ≤ m → Goal n) :
    ∀ n, k ≤ n → n ≤ m → Goal n := fun n hlo hhi =>
  if heq : n = k then heq.symm ▸ h else rest n (Nat.succ_le_of_lt (Nat.lt_of_le_of_ne hlo (Ne.symm heq))) hhi
private theorem b0 : ∀ n, 3 ≤ n → n ≤ 27 → Goal n :=
  rc (s1 c3) <|
  rc (s1 c4) <|
  rc (s1 c5) <|
  rc (s1 c6) <|
  rc (s1 c7) <|
  rc (s1 c8) <|
  rc (s1 c9) <|
  rc (s1 c10) <|
  rc (s1 c11) <|
  rc (s1 c12) <|
  rc (s1 c13) <|
  rc (s1 c14) <|
  rc (s1 c15) <|
  rc (s1 c16) <|
  rc (s1 c17) <|
  rc (s1 c18) <|
  rc (s1 c19) <|
  rc (s1 c20) <|
  rc (s1 c21) <|
  rc (s1 c22) <|
  rc (s1 c23) <|
  rc (s1 c24) <|
  rc (s1 c25) <|
  rc (s1 c26) <|
  rc (s1 c27) <|
  fun _ h1 h2 => False.elim ((by decide : ¬ (28 ≤ 27)) (le_trans h1 h2))
private theorem b1 : ∀ n, 28 ≤ n → n ≤ 52 → Goal n :=
  rc (s1 c28) <|
  rc (s1 c29) <|
  rc (s1 c30) <|
  rc (s1 c31) <|
  rc (s1 c32) <|
  rc (s1 c33) <|
  rc (s1 c34) <|
  rc (s1 c35) <|
  rc (s1 c36) <|
  rc (s1 c37) <|
  rc (s1 c38) <|
  rc (s1 c39) <|
  rc (s1 c40) <|
  rc (s1 c41) <|
  rc (s1 c42) <|
  rc (s1 c43) <|
  rc (s1 c44) <|
  rc (s1 c45) <|
  rc (s1 c46) <|
  rc (s1 c47) <|
  rc (s1 c48) <|
  rc (s1 c49) <|
  rc (s1 c50) <|
  rc (s1 c51) <|
  rc (s1 c52) <|
  fun _ h1 h2 => False.elim ((by decide : ¬ (53 ≤ 52)) (le_trans h1 h2))
private theorem b2 : ∀ n, 53 ≤ n → n ≤ 77 → Goal n :=
  rc (s1 c53) <|
  rc (s1 c54) <|
  rc (s1 c55) <|
  rc (s1 c56) <|
  rc (s1 c57) <|
  rc (s1 c58) <|
  rc (s1 c59) <|
  rc (s1 c60) <|
  rc (s1 c61) <|
  rc (s1 c62) <|
  rc (s1 c63) <|
  rc (s1 c64) <|
  rc (s1 c65) <|
  rc (s1 c66) <|
  rc (s1 c67) <|
  rc (s1 c68) <|
  rc (s1 c69) <|
  rc (s1 c70) <|
  rc (s1 c71) <|
  rc (s1 c72) <|
  rc (s1 c73) <|
  rc (s1 c74) <|
  rc (s1 c75) <|
  rc (s1 c76) <|
  rc (s1 c77) <|
  fun _ h1 h2 => False.elim ((by decide : ¬ (78 ≤ 77)) (le_trans h1 h2))
private theorem b3 : ∀ n, 78 ≤ n → n ≤ 102 → Goal n :=
  rc (s1 c78) <|
  rc (s1 c79) <|
  rc (s1 c80) <|
  rc (s1 c81) <|
  rc (s1 c82) <|
  rc (s1 c83) <|
  rc (s1 c84) <|
  rc (s1 c85) <|
  rc (s1 c86) <|
  rc (s1 c87) <|
  rc (s1 c88) <|
  rc (s1 c89) <|
  rc (s1 c90) <|
  rc (s1 c91) <|
  rc (s1 c92) <|
  rc (s1 c93) <|
  rc (s1 c94) <|
  rc (s1 c95) <|
  rc (s1 c96) <|
  rc (s1 c97) <|
  rc (s1 c98) <|
  rc (s1 c99) <|
  rc (s1 c100) <|
  rc (s1 c101) <|
  rc (s1 c102) <|
  fun _ h1 h2 => False.elim ((by decide : ¬ (103 ≤ 102)) (le_trans h1 h2))
private theorem b4 : ∀ n, 103 ≤ n → n ≤ 127 → Goal n :=
  rc (s1 c103) <|
  rc (s1 c104) <|
  rc (s1 c105) <|
  rc (s1 c106) <|
  rc (s1 c107) <|
  rc (s1 c108) <|
  rc (s1 c109) <|
  rc (s1 c110) <|
  rc (s1 c111) <|
  rc (s1 c112) <|
  rc (s1 c113) <|
  rc (s1 c114) <|
  rc (s1 c115) <|
  rc (s1 c116) <|
  rc (s1 c117) <|
  rc (s1 c118) <|
  rc (s1 c119) <|
  rc (s1 c120) <|
  rc (s1 c121) <|
  rc (s1 c122) <|
  rc (s1 c123) <|
  rc (s1 c124) <|
  rc (s1 c125) <|
  rc (s1 c126) <|
  rc (s1 c127) <|
  fun _ h1 h2 => False.elim ((by decide : ¬ (128 ≤ 127)) (le_trans h1 h2))
private theorem b5 : ∀ n, 128 ≤ n → n ≤ 152 → Goal n :=
  rc (s1 c128) <|
  rc (s1 c129) <|
  rc (s1 c130) <|
  rc (s1 c131) <|
  rc (s1 c132) <|
  rc (s1 c133) <|
  rc (s1 c134) <|
  rc (s1 c135) <|
  rc (s1 c136) <|
  rc (s1 c137) <|
  rc (s1 c138) <|
  rc (s1 c139) <|
  rc (s1 c140) <|
  rc (s1 c141) <|
  rc (s1 c142) <|
  rc (s1 c143) <|
  rc (s1 c144) <|
  rc (s1 c145) <|
  rc (s1 c146) <|
  rc (s1 c147) <|
  rc (s1 c148) <|
  rc (s1 c149) <|
  rc (s1 c150) <|
  rc (s1 c151) <|
  rc (s1 c152) <|
  fun _ h1 h2 => False.elim ((by decide : ¬ (153 ≤ 152)) (le_trans h1 h2))
private theorem b6 : ∀ n, 153 ≤ n → n ≤ 177 → Goal n :=
  rc (s1 c153) <|
  rc (s1 c154) <|
  rc (s1 c155) <|
  rc (s1 c156) <|
  rc (s1 c157) <|
  rc (s1 c158) <|
  rc (s1 c159) <|
  rc (s1 c160) <|
  rc (s1 c161) <|
  rc (s1 c162) <|
  rc (s1 c163) <|
  rc (s1 c164) <|
  rc (s1 c165) <|
  rc (s1 c166) <|
  rc (s1 c167) <|
  rc (s1 c168) <|
  rc (s1 c169) <|
  rc (s1 c170) <|
  rc (s1 c171) <|
  rc (s1 c172) <|
  rc (s1 c173) <|
  rc (s1 c174) <|
  rc (s1 c175) <|
  rc (s1 c176) <|
  rc (s1 c177) <|
  fun _ h1 h2 => False.elim ((by decide : ¬ (178 ≤ 177)) (le_trans h1 h2))
private theorem b7 : ∀ n, 178 ≤ n → n ≤ 202 → Goal n :=
  rc (s1 c178) <|
  rc (s1 c179) <|
  rc (s1 c180) <|
  rc (s1 c181) <|
  rc (s1 c182) <|
  rc (s1 c183) <|
  rc (s1 c184) <|
  rc (s1 c185) <|
  rc (s1 c186) <|
  rc (s1 c187) <|
  rc (s1 c188) <|
  rc (s1 c189) <|
  rc (s1 c190) <|
  rc (s1 c191) <|
  rc (s1 c192) <|
  rc (s1 c193) <|
  rc (s1 c194) <|
  rc (s1 c195) <|
  rc (s1 c196) <|
  rc (s1 c197) <|
  rc (s1 c198) <|
  rc (s1 c199) <|
  rc (s1 c200) <|
  rc (s1 c201) <|
  rc (s1 c202) <|
  fun _ h1 h2 => False.elim ((by decide : ¬ (203 ≤ 202)) (le_trans h1 h2))
private theorem b8 : ∀ n, 203 ≤ n → n ≤ 227 → Goal n :=
  rc (s1 c203) <|
  rc (s1 c204) <|
  rc (s1 c205) <|
  rc (s1 c206) <|
  rc (s1 c207) <|
  rc (s1 c208) <|
  rc (s1 c209) <|
  rc (s1 c210) <|
  rc (s1 c211) <|
  rc (s1 c212) <|
  rc (s1 c213) <|
  rc (s1 c214) <|
  rc (s1 c215) <|
  rc (s1 c216) <|
  rc (s1 c217) <|
  rc (s1 c218) <|
  rc (s1 c219) <|
  rc (s2 c220_0 c220_1) <|
  rc (s2 c221_0 c221_1) <|
  rc (s2 c222_0 c222_1) <|
  rc (s2 c223_0 c223_1) <|
  rc (s2 c224_0 c224_1) <|
  rc (s2 c225_0 c225_1) <|
  rc (s2 c226_0 c226_1) <|
  rc (s2 c227_0 c227_1) <|
  fun _ h1 h2 => False.elim ((by decide : ¬ (228 ≤ 227)) (le_trans h1 h2))
private theorem b9 : ∀ n, 228 ≤ n → n ≤ 252 → Goal n :=
  rc (s2 c228_0 c228_1) <|
  rc (s2 c229_0 c229_1) <|
  rc (s2 c230_0 c230_1) <|
  rc (s2 c231_0 c231_1) <|
  rc (s2 c232_0 c232_1) <|
  rc (s2 c233_0 c233_1) <|
  rc (s2 c234_0 c234_1) <|
  rc (s2 c235_0 c235_1) <|
  rc (s2 c236_0 c236_1) <|
  rc (s2 c237_0 c237_1) <|
  rc (s2 c238_0 c238_1) <|
  rc (s2 c239_0 c239_1) <|
  rc (s2 c240_0 c240_1) <|
  rc (s2 c241_0 c241_1) <|
  rc (s2 c242_0 c242_1) <|
  rc (s2 c243_0 c243_1) <|
  rc (s2 c244_0 c244_1) <|
  rc (s2 c245_0 c245_1) <|
  rc (s2 c246_0 c246_1) <|
  rc (s2 c247_0 c247_1) <|
  rc (s2 c248_0 c248_1) <|
  rc (s2 c249_0 c249_1) <|
  rc (s2 c250_0 c250_1) <|
  rc (s2 c251_0 c251_1) <|
  rc (s2 c252_0 c252_1) <|
  fun _ h1 h2 => False.elim ((by decide : ¬ (253 ≤ 252)) (le_trans h1 h2))
private theorem b10 : ∀ n, 253 ≤ n → n ≤ 277 → Goal n :=
  rc (s2 c253_0 c253_1) <|
  rc (s2 c254_0 c254_1) <|
  rc (s2 c255_0 c255_1) <|
  rc (s2 c256_0 c256_1) <|
  rc (s2 c257_0 c257_1) <|
  rc (s2 c258_0 c258_1) <|
  rc (s2 c259_0 c259_1) <|
  rc (s2 c260_0 c260_1) <|
  rc (s2 c261_0 c261_1) <|
  rc (s2 c262_0 c262_1) <|
  rc (s2 c263_0 c263_1) <|
  rc (s2 c264_0 c264_1) <|
  rc (s2 c265_0 c265_1) <|
  rc (s2 c266_0 c266_1) <|
  rc (s2 c267_0 c267_1) <|
  rc (s2 c268_0 c268_1) <|
  rc (s2 c269_0 c269_1) <|
  rc (s2 c270_0 c270_1) <|
  rc (s2 c271_0 c271_1) <|
  rc (s2 c272_0 c272_1) <|
  rc (s2 c273_0 c273_1) <|
  rc (s3 c274_0 c274_1 c274_2) <|
  rc (s2 c275_0 c275_1) <|
  rc (s2 c276_0 c276_1) <|
  rc (s2 c277_0 c277_1) <|
  fun _ h1 h2 => False.elim ((by decide : ¬ (278 ≤ 277)) (le_trans h1 h2))
private theorem b11 : ∀ n, 278 ≤ n → n ≤ 302 → Goal n :=
  rc (s2 c278_0 c278_1) <|
  rc (s2 c279_0 c279_1) <|
  rc (s2 c280_0 c280_1) <|
  rc (s3 c281_0 c281_1 c281_2) <|
  rc (s2 c282_0 c282_1) <|
  rc (s3 c283_0 c283_1 c283_2) <|
  rc (s2 c284_0 c284_1) <|
  rc (s2 c285_0 c285_1) <|
  rc (s3 c286_0 c286_1 c286_2) <|
  rc (s3 c287_0 c287_1 c287_2) <|
  rc (s2 c288_0 c288_1) <|
  rc (s2 c289_0 c289_1) <|
  rc (s2 c290_0 c290_1) <|
  rc (s2 c291_0 c291_1) <|
  rc (s2 c292_0 c292_1) <|
  rc (s2 c293_0 c293_1) <|
  rc (s2 c294_0 c294_1) <|
  rc (s3 c295_0 c295_1 c295_2) <|
  rc (s2 c296_0 c296_1) <|
  rc (s2 c297_0 c297_1) <|
  rc (s2 c298_0 c298_1) <|
  rc (s2 c299_0 c299_1) <|
  rc (s3 c300_0 c300_1 c300_2) <|
  rc (s3 c301_0 c301_1 c301_2) <|
  rc (s2 c302_0 c302_1) <|
  fun _ h1 h2 => False.elim ((by decide : ¬ (303 ≤ 302)) (le_trans h1 h2))
end OMA_oeis_a386850_H1
theorem OMA.solution : OMA.R_oeis_a386850_R1_H2_R1.H1 := by
  intro n hlo hhi
  by_cases h0 : n ≤ 27
  · exact OMA_oeis_a386850_H1.b0 n (by omega) h0
  by_cases h1 : n ≤ 52
  · exact OMA_oeis_a386850_H1.b1 n (by omega) h1
  by_cases h2 : n ≤ 77
  · exact OMA_oeis_a386850_H1.b2 n (by omega) h2
  by_cases h3 : n ≤ 102
  · exact OMA_oeis_a386850_H1.b3 n (by omega) h3
  by_cases h4 : n ≤ 127
  · exact OMA_oeis_a386850_H1.b4 n (by omega) h4
  by_cases h5 : n ≤ 152
  · exact OMA_oeis_a386850_H1.b5 n (by omega) h5
  by_cases h6 : n ≤ 177
  · exact OMA_oeis_a386850_H1.b6 n (by omega) h6
  by_cases h7 : n ≤ 202
  · exact OMA_oeis_a386850_H1.b7 n (by omega) h7
  by_cases h8 : n ≤ 227
  · exact OMA_oeis_a386850_H1.b8 n (by omega) h8
  by_cases h9 : n ≤ 252
  · exact OMA_oeis_a386850_H1.b9 n (by omega) h9
  by_cases h10 : n ≤ 277
  · exact OMA_oeis_a386850_H1.b10 n (by omega) h10
  exact OMA_oeis_a386850_H1.b11 n (by omega) hhi
