import OMAReductions.R_mo_383495_R1_H2_R1

open Polynomial

namespace SelmerCert

def force {α : Type} (x : Nat) (k : Nat → α) : α :=
  match x with
  | 0 => k 0
  | n + 1 => k (n + 1)

theorem force_eq {α : Type} (x : Nat) (k : Nat → α) : force x k = k x := by
  cases x <;> rfl

abbrev H : Nat := 68719476736
abbrev B : Nat := 18446744073709551616
abbrev Q28 : Nat := 268435456
abbrev mask64 : Nat := B - 1
def mask1024 : Nat := B ^ 16 - 1

def swarModExact (q mu mask28 ones hqOnes c : Nat) : Nat :=
  let quo := Nat.land ((c * mu) >>> 36) mask28
  force (c - q * quo) fun r1 =>
  r1 - q * Nat.land ((r1 + hqOnes) >>> 36) ones

def log2CeilGo : Nat → Nat → Nat → Nat → Nat
  | 0, _, k, _ => k
  | fuel + 1, n, k, pw =>
    if pw >= n then k else log2CeilGo fuel n (k + 1) (pw * 2)

def log2Ceil (n : Nat) : Nat := log2CeilGo 12 n 0 1

structure Ctx where
  n : Nat
  q : Nat
  mu : Nat
  shN : Nat
  maskN : Nat
  ones : Nat
  mask28 : Nat
  hqOnes : Nat
  nBlocks : Nat

def mkCtx (n q : Nat) : Ctx :=
  let shN := 64 * n
  let maskN := (1 <<< shN) - 1
  let ones := maskN / (B - 1)
  let mask28 := (Q28 - 1) * ones
  let hqOnes := (H - q) * ones
  let mu := H / q
  let nBlocks := (n + 15) / 16
  { n, q, mu, shN, maskN, ones, mask28, hqOnes, nBlocks }

def mulModRaw (ctx : Ctx) (a b : Nat) : Nat :=
  force (a * b) fun h =>
  force (h >>> ctx.shN) fun hi =>
  Nat.land h ctx.maskN + hi + (hi <<< 64)

def mulMod (ctx : Ctx) (a b : Nat) : Nat :=
  force (mulModRaw ctx a b) fun raw =>
  swarModExact ctx.q ctx.mu ctx.mask28 ctx.ones ctx.hqOnes raw

def powModGo (ctx : Ctx) : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, acc => acc
  | fuel + 1, b, e, acc =>
    if e == 0 then acc
    else
      force (if e % 2 == 1 then mulMod ctx acc b else acc) fun acc' =>
      let e' := e / 2
      if e' == 0 then acc'
      else
        force (mulMod ctx b b) fun b' =>
        powModGo ctx fuel b' e' acc'

def powMod (ctx : Ctx) (base exp : Nat) : Nat :=
  powModGo ctx 18 base exp 1

def mkBabyGo (ctx : Ctx) (h : Nat) : Nat → Nat → List Nat → List Nat × Nat
  | 0, cur, rev => (rev.reverse, cur)
  | k + 1, cur, rev =>
    force (mulMod ctx cur h) fun nxt =>
    mkBabyGo ctx h k nxt (cur :: rev)

structure FrobOp where
  poly : Nat
  baby : List Nat
  hm : Nat

def mkFrobOp (ctx : Ctx) (h : Nat) : FrobOp :=
  let (rest, hm) := mkBabyGo ctx h 15 h []
  { poly := h, baby := 1 :: rest, hm }

def linCombList : List Nat → Nat → Nat → Nat
  | [], _, acc => acc
  | h :: rest, blk, acc =>
    if blk == 0 then acc
    else
      let c := Nat.land blk mask64
      linCombList rest (blk >>> 64) (acc + c * h)

def evalBlocksGo (ctx : Ctx) (baby : List Nat) (hm g : Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | idx + 1, acc =>
    let blk := Nat.land (g >>> (1024 * idx)) mask1024
    force (linCombList baby blk 0) fun lo =>
    if acc == 0 then
      if lo == 0 then evalBlocksGo ctx baby hm g idx 0
      else
        force (swarModExact ctx.q ctx.mu ctx.mask28 ctx.ones ctx.hqOnes lo) fun acc' =>
        evalBlocksGo ctx baby hm g idx acc'
    else
      force (mulModRaw ctx acc hm) fun prod =>
      force (swarModExact ctx.q ctx.mu ctx.mask28 ctx.ones ctx.hqOnes (lo + prod)) fun acc' =>
      evalBlocksGo ctx baby hm g idx acc'

def evalFrob (ctx : Ctx) (op : FrobOp) (g : Nat) : Nat :=
  evalBlocksGo ctx op.baby op.hm g ctx.nBlocks 0

def frobTableGo (ctx : Ctx) : Nat → Nat → List FrobOp
  | 0, _ => []
  | k + 1, cur =>
    let op := mkFrobOp ctx cur
    if k == 0 then [op]
    else
      force (evalFrob ctx op cur) fun nxt =>
      op :: frobTableGo ctx k nxt

def applyFrob (ctx : Ctx) : List FrobOp → Nat → Nat → Nat
  | [], _, acc => acc
  | op :: rest, e, acc =>
    if e == 0 then acc
    else
      force (if e % 2 == 1 then (if acc == B then op.poly else evalFrob ctx op acc) else acc) fun acc' =>
      applyFrob ctx rest (e / 2) acc'

def normFrobGo (ctx : Ctx) : List FrobOp → Nat → Nat → Nat → Nat
  | [], _, _, acc => acc
  | op :: rest, e, cur, acc =>
    if e == 0 then acc
    else
      force (if e % 2 == 1 then (if acc == 1 then cur else mulMod ctx (evalFrob ctx op acc) cur) else acc) fun acc' =>
      let e' := e / 2
      if e' == 0 then acc'
      else
        force (evalFrob ctx op cur) fun cf =>
        force (mulMod ctx cur cf) fun cur' =>
        normFrobGo ctx rest e' cur' acc'

def prodDiffs (ctx : Ctx) (ftab : List FrobOp) : List Nat → Nat → Nat
  | [], acc => acc
  | r :: rest, acc =>
    force (applyFrob ctx ftab (ctx.n / r) B) fun hr =>
    force (swarModExact ctx.q ctx.mu ctx.mask28 ctx.ones ctx.hqOnes (hr + (ctx.q - 1) * B)) fun diff =>
    force (if acc == 1 then diff else mulMod ctx acc diff) fun acc' =>
    prodDiffs ctx ftab rest acc'

def checkIrred (n q : Nat) (pfs : List Nat) : Bool :=
  let ctx := mkCtx n q
  force (powMod ctx B q) fun xq =>
  let ftab := frobTableGo ctx (log2Ceil (n + 1)) xq
  force (applyFrob ctx ftab n B) fun xqn =>
  if xqn != B then false
  else
    force (prodDiffs ctx ftab pfs 1) fun bigG =>
    force (normFrobGo ctx ftab n bigG 1) fun nm =>
    nm > 0 && nm < q

def chain {P Q : Prop} (_ : PLift P) (hq : Q) : PLift Q := ⟨hq⟩

private noncomputable def cert_6 : PLift (checkIrred 6 2 [2, 3] = true) := ⟨rfl⟩
private noncomputable def cert_10 : PLift (checkIrred 10 17 [2, 5] = true) := chain cert_6 rfl
private noncomputable def cert_12 : PLift (checkIrred 12 5 [2, 3] = true) := chain cert_10 rfl
private noncomputable def cert_14 : PLift (checkIrred 14 3 [2, 7] = true) := chain cert_12 rfl
private noncomputable def cert_15 : PLift (checkIrred 15 2 [3, 5] = true) := chain cert_14 rfl
private noncomputable def cert_18 : PLift (checkIrred 18 101 [2, 3] = true) := chain cert_15 rfl
private noncomputable def cert_20 : PLift (checkIrred 20 229 [2, 5] = true) := chain cert_18 rfl
private noncomputable def cert_21 : PLift (checkIrred 21 5 [3, 7] = true) := chain cert_20 rfl
private noncomputable def cert_22 : PLift (checkIrred 22 2 [2, 11] = true) := chain cert_21 rfl
private noncomputable def cert_24 : PLift (checkIrred 24 23 [2, 3] = true) := chain cert_22 rfl
private noncomputable def cert_26 : PLift (checkIrred 26 107 [2, 13] = true) := chain cert_24 rfl
private noncomputable def cert_28 : PLift (checkIrred 28 2 [2, 7] = true) := chain cert_26 rfl
private noncomputable def cert_30 : PLift (checkIrred 30 2 [2, 3, 5] = true) := chain cert_28 rfl
private noncomputable def cert_33 : PLift (checkIrred 33 197 [3, 11] = true) := chain cert_30 rfl
private noncomputable def cert_34 : PLift (checkIrred 34 107 [2, 17] = true) := chain cert_33 rfl
private noncomputable def cert_35 : PLift (checkIrred 35 73 [5, 7] = true) := chain cert_34 rfl
private noncomputable def cert_36 : PLift (checkIrred 36 37 [2, 3] = true) := chain cert_35 rfl
private noncomputable def cert_38 : PLift (checkIrred 38 59 [2, 19] = true) := chain cert_36 rfl
private noncomputable def cert_39 : PLift (checkIrred 39 233 [3, 13] = true) := chain cert_38 rfl
private noncomputable def cert_40 : PLift (checkIrred 40 3 [2, 5] = true) := chain cert_39 rfl
private noncomputable def cert_42 : PLift (checkIrred 42 7 [2, 3, 7] = true) := chain cert_40 rfl
private noncomputable def cert_44 : PLift (checkIrred 44 43 [2, 11] = true) := chain cert_42 rfl
private noncomputable def cert_45 : PLift (checkIrred 45 5 [3, 5] = true) := chain cert_44 rfl
private noncomputable def cert_46 : PLift (checkIrred 46 2 [2, 23] = true) := chain cert_45 rfl
private noncomputable def cert_48 : PLift (checkIrred 48 269 [2, 3] = true) := chain cert_46 rfl
private noncomputable def cert_50 : PLift (checkIrred 50 43 [2, 5] = true) := chain cert_48 rfl
private noncomputable def cert_51 : PLift (checkIrred 51 3 [3, 17] = true) := chain cert_50 rfl
private noncomputable def cert_52 : PLift (checkIrred 52 53 [2, 13] = true) := chain cert_51 rfl
private noncomputable def cert_54 : PLift (checkIrred 54 3 [2, 3] = true) := chain cert_52 rfl
private noncomputable def cert_55 : PLift (checkIrred 55 643 [5, 11] = true) := chain cert_54 rfl
private noncomputable def cert_56 : PLift (checkIrred 56 13 [2, 7] = true) := chain cert_55 rfl
private noncomputable def cert_57 : PLift (checkIrred 57 5 [3, 19] = true) := chain cert_56 rfl
private noncomputable def cert_58 : PLift (checkIrred 58 151 [2, 29] = true) := chain cert_57 rfl
private noncomputable def cert_60 : PLift (checkIrred 60 2 [2, 3, 5] = true) := chain cert_58 rfl
private noncomputable def cert_62 : PLift (checkIrred 62 13 [2, 31] = true) := chain cert_60 rfl
private noncomputable def cert_63 : PLift (checkIrred 63 2 [3, 7] = true) := chain cert_62 rfl
private noncomputable def cert_65 : PLift (checkIrred 65 383 [5, 13] = true) := chain cert_63 rfl
private noncomputable def cert_66 : PLift (checkIrred 66 331 [2, 3, 11] = true) := chain cert_65 rfl
private noncomputable def cert_68 : PLift (checkIrred 68 67 [2, 17] = true) := chain cert_66 rfl
private noncomputable def cert_69 : PLift (checkIrred 69 461 [3, 23] = true) := chain cert_68 rfl
private noncomputable def cert_70 : PLift (checkIrred 70 151 [2, 5, 7] = true) := chain cert_69 rfl
private noncomputable def cert_72 : PLift (checkIrred 72 1151 [2, 3] = true) := chain cert_70 rfl
private noncomputable def cert_74 : PLift (checkIrred 74 397 [2, 37] = true) := chain cert_72 rfl
private noncomputable def cert_75 : PLift (checkIrred 75 11 [3, 5] = true) := chain cert_74 rfl
private noncomputable def cert_76 : PLift (checkIrred 76 617 [2, 19] = true) := chain cert_75 rfl
private noncomputable def cert_77 : PLift (checkIrred 77 13 [7, 11] = true) := chain cert_76 rfl
private noncomputable def cert_78 : PLift (checkIrred 78 541 [2, 3, 13] = true) := chain cert_77 rfl
private noncomputable def cert_80 : PLift (checkIrred 80 263 [2, 5] = true) := chain cert_78 rfl
private noncomputable def cert_82 : PLift (checkIrred 82 2389 [2, 41] = true) := chain cert_80 rfl
private noncomputable def cert_84 : PLift (checkIrred 84 43 [2, 3, 7] = true) := chain cert_82 rfl
private noncomputable def cert_85 : PLift (checkIrred 85 317 [5, 17] = true) := chain cert_84 rfl
private noncomputable def cert_86 : PLift (checkIrred 86 139 [2, 43] = true) := chain cert_85 rfl
private noncomputable def cert_87 : PLift (checkIrred 87 137 [3, 29] = true) := chain cert_86 rfl
private noncomputable def cert_88 : PLift (checkIrred 88 37 [2, 11] = true) := chain cert_87 rfl
private noncomputable def cert_90 : PLift (checkIrred 90 151 [2, 3, 5] = true) := chain cert_88 rfl
private noncomputable def cert_91 : PLift (checkIrred 91 19 [7, 13] = true) := chain cert_90 rfl
private noncomputable def cert_92 : PLift (checkIrred 92 239 [2, 23] = true) := chain cert_91 rfl
private noncomputable def cert_93 : PLift (checkIrred 93 167 [3, 31] = true) := chain cert_92 rfl
private noncomputable def cert_94 : PLift (checkIrred 94 89 [2, 47] = true) := chain cert_93 rfl
private noncomputable def cert_95 : PLift (checkIrred 95 277 [5, 19] = true) := chain cert_94 rfl
private noncomputable def cert_96 : PLift (checkIrred 96 79 [2, 3] = true) := chain cert_95 rfl
private noncomputable def cert_98 : PLift (checkIrred 98 631 [2, 7] = true) := chain cert_96 rfl
private noncomputable def cert_99 : PLift (checkIrred 99 2521 [3, 11] = true) := chain cert_98 rfl
private noncomputable def cert_100 : PLift (checkIrred 100 431 [2, 5] = true) := chain cert_99 rfl
private noncomputable def cert_102 : PLift (checkIrred 102 433 [2, 3, 17] = true) := chain cert_100 rfl
private noncomputable def cert_104 : PLift (checkIrred 104 43 [2, 13] = true) := chain cert_102 rfl
private noncomputable def cert_105 : PLift (checkIrred 105 353 [3, 5, 7] = true) := chain cert_104 rfl
private noncomputable def cert_106 : PLift (checkIrred 106 281 [2, 53] = true) := chain cert_105 rfl
private noncomputable def cert_108 : PLift (checkIrred 108 673 [2, 3] = true) := chain cert_106 rfl
private noncomputable def cert_110 : PLift (checkIrred 110 29 [2, 5, 11] = true) := chain cert_108 rfl
private noncomputable def cert_111 : PLift (checkIrred 111 113 [3, 37] = true) := chain cert_110 rfl
private noncomputable def cert_112 : PLift (checkIrred 112 1223 [2, 7] = true) := chain cert_111 rfl
private noncomputable def cert_114 : PLift (checkIrred 114 743 [2, 3, 19] = true) := chain cert_112 rfl
private noncomputable def cert_115 : PLift (checkIrred 115 149 [5, 23] = true) := chain cert_114 rfl
private noncomputable def cert_116 : PLift (checkIrred 116 73 [2, 29] = true) := chain cert_115 rfl
private noncomputable def cert_117 : PLift (checkIrred 117 523 [3, 13] = true) := chain cert_116 rfl
private noncomputable def cert_118 : PLift (checkIrred 118 103 [2, 59] = true) := chain cert_117 rfl
private noncomputable def cert_119 : PLift (checkIrred 119 467 [7, 17] = true) := chain cert_118 rfl
private noncomputable def cert_120 : PLift (checkIrred 120 211 [2, 3, 5] = true) := chain cert_119 rfl
private noncomputable def cert_122 : PLift (checkIrred 122 239 [2, 61] = true) := chain cert_120 rfl
private noncomputable def cert_123 : PLift (checkIrred 123 149 [3, 41] = true) := chain cert_122 rfl
private noncomputable def cert_124 : PLift (checkIrred 124 5 [2, 31] = true) := chain cert_123 rfl
private noncomputable def cert_126 : PLift (checkIrred 126 241 [2, 3, 7] = true) := chain cert_124 rfl
private noncomputable def cert_129 : PLift (checkIrred 129 311 [3, 43] = true) := chain cert_126 rfl
private noncomputable def cert_130 : PLift (checkIrred 130 1289 [2, 5, 13] = true) := chain cert_129 rfl
private noncomputable def cert_132 : PLift (checkIrred 132 41 [2, 3, 11] = true) := chain cert_130 rfl
private noncomputable def cert_133 : PLift (checkIrred 133 67 [7, 19] = true) := chain cert_132 rfl
private noncomputable def cert_134 : PLift (checkIrred 134 337 [2, 67] = true) := chain cert_133 rfl
private noncomputable def cert_135 : PLift (checkIrred 135 1637 [3, 5] = true) := chain cert_134 rfl
private noncomputable def cert_136 : PLift (checkIrred 136 11 [2, 17] = true) := chain cert_135 rfl
private noncomputable def cert_138 : PLift (checkIrred 138 1867 [2, 3, 23] = true) := chain cert_136 rfl
private noncomputable def cert_140 : PLift (checkIrred 140 41 [2, 5, 7] = true) := chain cert_138 rfl
private noncomputable def cert_141 : PLift (checkIrred 141 397 [3, 47] = true) := chain cert_140 rfl
private noncomputable def cert_142 : PLift (checkIrred 142 7529 [2, 71] = true) := chain cert_141 rfl
private noncomputable def cert_143 : PLift (checkIrred 143 199 [11, 13] = true) := chain cert_142 rfl
private noncomputable def cert_144 : PLift (checkIrred 144 4049 [2, 3] = true) := chain cert_143 rfl
private noncomputable def cert_145 : PLift (checkIrred 145 607 [5, 29] = true) := chain cert_144 rfl
private noncomputable def cert_146 : PLift (checkIrred 146 157 [2, 73] = true) := chain cert_145 rfl
private noncomputable def cert_147 : PLift (checkIrred 147 97 [3, 7] = true) := chain cert_146 rfl
private noncomputable def cert_148 : PLift (checkIrred 148 3049 [2, 37] = true) := chain cert_147 rfl
private noncomputable def cert_150 : PLift (checkIrred 150 193 [2, 3, 5] = true) := chain cert_148 rfl
private noncomputable def cert_152 : PLift (checkIrred 152 149 [2, 19] = true) := chain cert_150 rfl
private noncomputable def cert_153 : PLift (checkIrred 153 2 [3, 17] = true) := chain cert_152 rfl
private noncomputable def cert_154 : PLift (checkIrred 154 401 [2, 7, 11] = true) := chain cert_153 rfl
private noncomputable def cert_155 : PLift (checkIrred 155 83 [5, 31] = true) := chain cert_154 rfl
private noncomputable def cert_156 : PLift (checkIrred 156 1201 [2, 3, 13] = true) := chain cert_155 rfl
private noncomputable def cert_158 : PLift (checkIrred 158 487 [2, 79] = true) := chain cert_156 rfl
private noncomputable def cert_159 : PLift (checkIrred 159 743 [3, 53] = true) := chain cert_158 rfl
private noncomputable def cert_160 : PLift (checkIrred 160 1423 [2, 5] = true) := chain cert_159 rfl
private noncomputable def cert_161 : PLift (checkIrred 161 337 [7, 23] = true) := chain cert_160 rfl
private noncomputable def cert_162 : PLift (checkIrred 162 509 [2, 3] = true) := chain cert_161 rfl
private noncomputable def cert_164 : PLift (checkIrred 164 163 [2, 41] = true) := chain cert_162 rfl
private noncomputable def cert_165 : PLift (checkIrred 165 829 [3, 5, 11] = true) := chain cert_164 rfl
private noncomputable def cert_166 : PLift (checkIrred 166 643 [2, 83] = true) := chain cert_165 rfl
private noncomputable def cert_168 : PLift (checkIrred 168 17 [2, 3, 7] = true) := chain cert_166 rfl
private noncomputable def cert_170 : PLift (checkIrred 170 499 [2, 5, 17] = true) := chain cert_168 rfl
private noncomputable def cert_171 : PLift (checkIrred 171 2089 [3, 19] = true) := chain cert_170 rfl
private noncomputable def cert_172 : PLift (checkIrred 172 2 [2, 43] = true) := chain cert_171 rfl
private noncomputable def cert_174 : PLift (checkIrred 174 223 [2, 3, 29] = true) := chain cert_172 rfl
private noncomputable def cert_175 : PLift (checkIrred 175 137 [5, 7] = true) := chain cert_174 rfl
private noncomputable def cert_176 : PLift (checkIrred 176 241 [2, 11] = true) := chain cert_175 rfl
private noncomputable def cert_177 : PLift (checkIrred 177 2647 [3, 59] = true) := chain cert_176 rfl
private noncomputable def cert_178 : PLift (checkIrred 178 419 [2, 89] = true) := chain cert_177 rfl
private noncomputable def cert_180 : PLift (checkIrred 180 223 [2, 3, 5] = true) := chain cert_178 rfl
private noncomputable def cert_182 : PLift (checkIrred 182 83 [2, 7, 13] = true) := chain cert_180 rfl
private noncomputable def cert_183 : PLift (checkIrred 183 359 [3, 61] = true) := chain cert_182 rfl
private noncomputable def cert_184 : PLift (checkIrred 184 883 [2, 23] = true) := chain cert_183 rfl
private noncomputable def cert_185 : PLift (checkIrred 185 167 [5, 37] = true) := chain cert_184 rfl
private noncomputable def cert_186 : PLift (checkIrred 186 2213 [2, 3, 31] = true) := chain cert_185 rfl
private noncomputable def cert_187 : PLift (checkIrred 187 1831 [11, 17] = true) := chain cert_186 rfl
private noncomputable def cert_188 : PLift (checkIrred 188 6247 [2, 47] = true) := chain cert_187 rfl
private noncomputable def cert_189 : PLift (checkIrred 189 2969 [3, 7] = true) := chain cert_188 rfl
private noncomputable def cert_190 : PLift (checkIrred 190 2099 [2, 5, 19] = true) := chain cert_189 rfl
private noncomputable def cert_192 : PLift (checkIrred 192 2377 [2, 3] = true) := chain cert_190 rfl
private noncomputable def cert_194 : PLift (checkIrred 194 1987 [2, 97] = true) := chain cert_192 rfl
private noncomputable def cert_195 : PLift (checkIrred 195 197 [3, 5, 13] = true) := chain cert_194 rfl
private noncomputable def cert_196 : PLift (checkIrred 196 1879 [2, 7] = true) := chain cert_195 rfl
private noncomputable def cert_198 : PLift (checkIrred 198 1051 [2, 3, 11] = true) := chain cert_196 rfl
private noncomputable def cert_200 : PLift (checkIrred 200 433 [2, 5] = true) := chain cert_198 rfl
private noncomputable def cert_201 : PLift (checkIrred 201 43 [3, 67] = true) := chain cert_200 rfl
private noncomputable def cert_202 : PLift (checkIrred 202 619 [2, 101] = true) := chain cert_201 rfl
private noncomputable def cert_203 : PLift (checkIrred 203 1259 [7, 29] = true) := chain cert_202 rfl
private noncomputable def cert_204 : PLift (checkIrred 204 151 [2, 3, 17] = true) := chain cert_203 rfl
private noncomputable def cert_205 : PLift (checkIrred 205 293 [5, 41] = true) := chain cert_204 rfl
private noncomputable def cert_206 : PLift (checkIrred 206 1307 [2, 103] = true) := chain cert_205 rfl
private noncomputable def cert_207 : PLift (checkIrred 207 5443 [3, 23] = true) := chain cert_206 rfl
private noncomputable def cert_208 : PLift (checkIrred 208 23 [2, 13] = true) := chain cert_207 rfl
private noncomputable def cert_209 : PLift (checkIrred 209 811 [11, 19] = true) := chain cert_208 rfl
private noncomputable def cert_210 : PLift (checkIrred 210 1999 [2, 3, 5, 7] = true) := chain cert_209 rfl
private noncomputable def cert_212 : PLift (checkIrred 212 59 [2, 53] = true) := chain cert_210 rfl
private noncomputable def cert_213 : PLift (checkIrred 213 509 [3, 71] = true) := chain cert_212 rfl
private noncomputable def cert_214 : PLift (checkIrred 214 1097 [2, 107] = true) := chain cert_213 rfl
private noncomputable def cert_215 : PLift (checkIrred 215 659 [5, 43] = true) := chain cert_214 rfl
private noncomputable def cert_216 : PLift (checkIrred 216 2311 [2, 3] = true) := chain cert_215 rfl
private noncomputable def cert_217 : PLift (checkIrred 217 2087 [7, 31] = true) := chain cert_216 rfl
private noncomputable def cert_218 : PLift (checkIrred 218 271 [2, 109] = true) := chain cert_217 rfl
private noncomputable def cert_219 : PLift (checkIrred 219 2371 [3, 73] = true) := chain cert_218 rfl
private noncomputable def cert_220 : PLift (checkIrred 220 6791 [2, 5, 11] = true) := chain cert_219 rfl
private noncomputable def cert_221 : PLift (checkIrred 221 947 [13, 17] = true) := chain cert_220 rfl
private noncomputable def cert_222 : PLift (checkIrred 222 1549 [2, 3, 37] = true) := chain cert_221 rfl
private noncomputable def cert_224 : PLift (checkIrred 224 223 [2, 7] = true) := chain cert_222 rfl
private noncomputable def cert_225 : PLift (checkIrred 225 347 [3, 5] = true) := chain cert_224 rfl
private noncomputable def cert_226 : PLift (checkIrred 226 461 [2, 113] = true) := chain cert_225 rfl
private noncomputable def cert_228 : PLift (checkIrred 228 227 [2, 3, 19] = true) := chain cert_226 rfl
private noncomputable def cert_230 : PLift (checkIrred 230 1051 [2, 5, 23] = true) := chain cert_228 rfl
private noncomputable def cert_231 : PLift (checkIrred 231 3407 [3, 7, 11] = true) := chain cert_230 rfl
private noncomputable def cert_232 : PLift (checkIrred 232 883 [2, 29] = true) := chain cert_231 rfl
private noncomputable def cert_234 : PLift (checkIrred 234 853 [2, 3, 13] = true) := chain cert_232 rfl
private noncomputable def cert_235 : PLift (checkIrred 235 1949 [5, 47] = true) := chain cert_234 rfl
private noncomputable def cert_236 : PLift (checkIrred 236 1699 [2, 59] = true) := chain cert_235 rfl
private noncomputable def cert_237 : PLift (checkIrred 237 349 [3, 79] = true) := chain cert_236 rfl
private noncomputable def cert_238 : PLift (checkIrred 238 19 [2, 7, 17] = true) := chain cert_237 rfl
private noncomputable def cert_240 : PLift (checkIrred 240 1039 [2, 3, 5] = true) := chain cert_238 rfl
private noncomputable def cert_242 : PLift (checkIrred 242 337 [2, 11] = true) := chain cert_240 rfl
private noncomputable def cert_244 : PLift (checkIrred 244 2441 [2, 61] = true) := chain cert_242 rfl
private noncomputable def cert_245 : PLift (checkIrred 245 991 [5, 7] = true) := chain cert_244 rfl
private noncomputable def cert_246 : PLift (checkIrred 246 2393 [2, 3, 41] = true) := chain cert_245 rfl
private noncomputable def cert_247 : PLift (checkIrred 247 1973 [13, 19] = true) := chain cert_246 rfl
private noncomputable def cert_248 : PLift (checkIrred 248 67 [2, 31] = true) := chain cert_247 rfl
private noncomputable def cert_249 : PLift (checkIrred 249 2251 [3, 83] = true) := chain cert_248 rfl
private noncomputable def cert_250 : PLift (checkIrred 250 947 [2, 5] = true) := chain cert_249 rfl
private noncomputable def cert_252 : PLift (checkIrred 252 149 [2, 3, 7] = true) := chain cert_250 rfl
private noncomputable def cert_253 : PLift (checkIrred 253 863 [11, 23] = true) := chain cert_252 rfl
private noncomputable def cert_254 : PLift (checkIrred 254 2473 [2, 127] = true) := chain cert_253 rfl
private noncomputable def cert_255 : PLift (checkIrred 255 1609 [3, 5, 17] = true) := chain cert_254 rfl
private noncomputable def cert_258 : PLift (checkIrred 258 6571 [2, 3, 43] = true) := chain cert_255 rfl
private noncomputable def cert_259 : PLift (checkIrred 259 2777 [7, 37] = true) := chain cert_258 rfl
private noncomputable def cert_260 : PLift (checkIrred 260 4153 [2, 5, 13] = true) := chain cert_259 rfl
private noncomputable def cert_261 : PLift (checkIrred 261 521 [3, 29] = true) := chain cert_260 rfl
private noncomputable def cert_262 : PLift (checkIrred 262 13 [2, 131] = true) := chain cert_261 rfl
private noncomputable def cert_264 : PLift (checkIrred 264 71 [2, 3, 11] = true) := chain cert_262 rfl
private noncomputable def cert_265 : PLift (checkIrred 265 1997 [5, 53] = true) := chain cert_264 rfl
private noncomputable def cert_266 : PLift (checkIrred 266 23 [2, 7, 19] = true) := chain cert_265 rfl
private noncomputable def cert_267 : PLift (checkIrred 267 2423 [3, 89] = true) := chain cert_266 rfl
private noncomputable def cert_268 : PLift (checkIrred 268 647 [2, 67] = true) := chain cert_267 rfl
private noncomputable def cert_270 : PLift (checkIrred 270 4019 [2, 3, 5] = true) := chain cert_268 rfl
private noncomputable def cert_272 : PLift (checkIrred 272 1373 [2, 17] = true) := chain cert_270 rfl
private noncomputable def cert_273 : PLift (checkIrred 273 661 [3, 7, 13] = true) := chain cert_272 rfl
private noncomputable def cert_274 : PLift (checkIrred 274 2017 [2, 137] = true) := chain cert_273 rfl
private noncomputable def cert_275 : PLift (checkIrred 275 2411 [5, 11] = true) := chain cert_274 rfl
private noncomputable def cert_276 : PLift (checkIrred 276 3697 [2, 3, 23] = true) := chain cert_275 rfl
private noncomputable def cert_278 : PLift (checkIrred 278 547 [2, 139] = true) := chain cert_276 rfl
private noncomputable def cert_279 : PLift (checkIrred 279 3001 [3, 31] = true) := chain cert_278 rfl
private noncomputable def cert_280 : PLift (checkIrred 280 59 [2, 5, 7] = true) := chain cert_279 rfl
private noncomputable def cert_282 : PLift (checkIrred 282 2731 [2, 3, 47] = true) := chain cert_280 rfl
private noncomputable def cert_284 : PLift (checkIrred 284 283 [2, 71] = true) := chain cert_282 rfl
private noncomputable def cert_285 : PLift (checkIrred 285 2621 [3, 5, 19] = true) := chain cert_284 rfl
private noncomputable def cert_286 : PLift (checkIrred 286 2131 [2, 11, 13] = true) := chain cert_285 rfl
private noncomputable def cert_287 : PLift (checkIrred 287 3253 [7, 41] = true) := chain cert_286 rfl
private noncomputable def cert_288 : PLift (checkIrred 288 2099 [2, 3] = true) := chain cert_287 rfl
private noncomputable def cert_290 : PLift (checkIrred 290 1699 [2, 5, 29] = true) := chain cert_288 rfl
private noncomputable def cert_291 : PLift (checkIrred 291 193 [3, 97] = true) := chain cert_290 rfl
private noncomputable def cert_292 : PLift (checkIrred 292 2683 [2, 73] = true) := chain cert_291 rfl
private noncomputable def cert_294 : PLift (checkIrred 294 919 [2, 3, 7] = true) := chain cert_292 rfl
private noncomputable def cert_295 : PLift (checkIrred 295 797 [5, 59] = true) := chain cert_294 rfl
private noncomputable def cert_296 : PLift (checkIrred 296 601 [2, 37] = true) := chain cert_295 rfl
private noncomputable def cert_297 : PLift (checkIrred 297 2441 [3, 11] = true) := chain cert_296 rfl
private noncomputable def cert_298 : PLift (checkIrred 298 811 [2, 149] = true) := chain cert_297 rfl
private noncomputable def cert_299 : PLift (checkIrred 299 1553 [13, 23] = true) := chain cert_298 rfl
private noncomputable def cert_300 : PLift (checkIrred 300 1721 [2, 3, 5] = true) := chain cert_299 rfl

def isPrimeGo (q : Nat) : Nat → Nat → Bool
  | 0, _ => false
  | fuel + 1, d =>
    if d * d > q then true
    else if q % d == 0 then false
    else isPrimeGo q fuel (d + 1)

def isPrimeBool (q : Nat) : Bool :=
  q ≥ 2 && isPrimeGo q 100 2

def stripFactor : Nat → Nat → Nat → Nat
  | 0, _, m => m
  | fuel + 1, r, m => if m % r == 0 then stripFactor fuel r (m / r) else m

def stripAll : List Nat → Nat → Nat
  | [], m => m
  | r :: rs, m => stripAll rs (stripFactor 10 r m)

def checkMeta (n q : Nat) (pfs : List Nat) : Bool :=
  (1 < n) && (n ≤ 300) && isPrimeBool q && (q ≤ 8000) && (2 * q < n * (n + 3)) &&
  pfs.all (fun r => isPrimeBool r && n % r == 0) && (stripAll pfs n == 1)

-- ============================================================
-- Soundness of checkMeta
-- ============================================================

private lemma isPrimeGo_sound (q fuel d : Nat) (h : isPrimeGo q fuel d = true)
    (hprev : ∀ k, 2 ≤ k → k < d → ¬ k ∣ q) :
    ∀ k, 2 ≤ k → k * k ≤ q → ¬ k ∣ q := by
  induction fuel generalizing d with
  | zero => simp only [isPrimeGo, Bool.false_eq_true] at h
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
  have hnodvd := isPrimeGo_sound q 100 2 h.2 (fun k hk1 hk2 => by omega)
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

noncomputable abbrev selmer (n q : Nat) : (ZMod q)[X] := X ^ n - X - 1

private lemma B_eq_pow : B = 2 ^ 64 := by decide
private lemma H_eq_pow : H = 2 ^ 36 := by decide
private lemma Q28_eq_pow : Q28 = 2 ^ 28 := by decide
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

private lemma qq_le {q : Nat} (hq8 : q ≤ 8000) : q * q ≤ 64000000 :=
  Nat.mul_le_mul hq8 hq8

private lemma nqq_le {n q : Nat} (hn300 : n ≤ 300) (hq8 : q ≤ 8000) :
    n * q * q ≤ 19200000000 :=
  Nat.mul_le_mul (Nat.mul_le_mul hn300 hq8) hq8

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

private lemma ones_eq_sum (n : Nat) :
    ((1 <<< (64 * n)) - 1) / (B - 1) = ∑ i ∈ Finset.range n, B ^ i := by
  have hsh : 1 <<< (64 * n) = B ^ n := by
    rw [Nat.shiftLeft_eq, one_mul, B_eq_pow, ← pow_mul]
  rw [hsh, ← ones_mul_sub n, Nat.mul_div_cancel _ (by decide)]

private lemma lane_ones (n i : Nat) :
    lane (((1 <<< (64 * n)) - 1) / (B - 1)) i = if i < n then 1 else 0 := by
  rw [ones_eq_sum]
  have : ∑ j ∈ Finset.range n, B ^ j = ∑ j ∈ Finset.range n, 1 * B ^ j := by
    apply Finset.sum_congr rfl; intro j _; exact (Nat.one_mul _).symm
  rw [this, lane_sum (fun _ _ => by decide)]

private lemma ones_lt (n : Nat) :
    ((1 <<< (64 * n)) - 1) / (B - 1) < B ^ n := by
  rw [ones_eq_sum]
  have : ∑ j ∈ Finset.range n, B ^ j = ∑ j ∈ Finset.range n, 1 * B ^ j := by
    apply Finset.sum_congr rfl; intro j _; exact (Nat.one_mul _).symm
  rw [this]
  exact sum_lt_pow (fun _ _ => by decide)

-- ============================================================
-- Soundness of swarModExact
-- ============================================================

private noncomputable def swarModExact_sound_cert : PLift (∀ {n q c : Nat},
    2 ≤ q → 2 * q ≤ H → Valid n H c → (∀ i, lane c i * (H / q) < B) →
    let ctx := mkCtx n q
    Valid n q (swarModExact ctx.q ctx.mu ctx.mask28 ctx.ones ctx.hqOnes c) ∧
    ∀ i, lane (swarModExact ctx.q ctx.mu ctx.mask28 ctx.ones ctx.hqOnes c) i = lane c i % q) := chain cert_300 (by
  intro n q c hq hqH hc hcmu ctx
  have hctx_q : ctx.q = q := rfl
  have hctx_mu : ctx.mu = H / q := rfl
  have hctx_ones : ctx.ones = ((1 <<< (64 * n)) - 1) / (B - 1) := rfl
  have hones_valid : Valid n 2 ctx.ones := by
    refine ⟨ones_lt n, fun i => ?_⟩
    rw [hctx_ones, lane_ones]; split_ifs <;> omega
  have hmask28_eq : ctx.mask28 = (Q28 - 1) * ctx.ones := rfl
  have hmask28 : ctx.mask28 < B ^ n ∧ ∀ i, lane ctx.mask28 i = if i < n then Q28 - 1 else 0 := by
    have h := lane_mul_scalar (c := Q28 - 1) hones_valid (fun i => by
      rw [hctx_ones, lane_ones]; split_ifs <;> decide)
    refine ⟨h.1, fun i => ?_⟩
    rw [hmask28_eq, h.2, hctx_ones, lane_ones]
    split_ifs <;> simp only [mul_one, mul_zero]
  have hqOnes_eq : ctx.hqOnes = (H - q) * ctx.ones := rfl
  have hqOnes : ctx.hqOnes < B ^ n ∧ ∀ i, lane ctx.hqOnes i = if i < n then H - q else 0 := by
    have h := lane_mul_scalar (c := H - q) hones_valid (fun i => by
      rw [hctx_ones, lane_ones]; split_ifs <;> (dsimp only [H, B]; omega))
    refine ⟨h.1, fun i => ?_⟩
    rw [hqOnes_eq, h.2, hctx_ones, lane_ones]
    split_ifs <;> simp only [mul_one, mul_zero]
  have hcmu_mul : ctx.mu * c < B ^ n ∧ ∀ i, lane (c * ctx.mu) i = lane c i * (H / q) := by
    have h := lane_mul_scalar (c := ctx.mu) hc (fun i => by
      rw [mul_comm]; exact hcmu i)
    refine ⟨h.1, fun i => ?_⟩
    rw [mul_comm c ctx.mu, h.2, mul_comm, hctx_mu]
  set quo := Nat.land ((c * ctx.mu) >>> 36) ctx.mask28
  have hquo_lane : ∀ i, lane quo i = (lane c i * (H / q)) / H := by
    intro i
    apply Nat.eq_of_testBit_eq
    intro j
    by_cases hj64 : j < 64
    · rw [← testBit_eq_testBit_lane _ i j hj64]
      dsimp only [quo]
      rw [land_eq_and, Nat.testBit_and, Nat.testBit_shiftRight, testBit_eq_testBit_lane _ i j hj64, hmask28.2]
      by_cases hin : i < n
      · simp only [hin, ite_true]
        by_cases hj28 : j < 28
        · have hm28 : (Q28 - 1).testBit j = true := by
            rw [Q28_eq_pow, Nat.testBit_two_pow_sub_one]
            exact decide_eq_true hj28
          rw [hm28, Bool.and_true]
          have hadd : 36 + (64 * i + j) = 64 * i + (j + 36) := by omega
          rw [hadd, testBit_eq_testBit_lane _ i (j + 36) (by omega), hcmu_mul.2]
          rw [H_eq_pow, Nat.testBit_div_two_pow, add_comm]
        · have hm28 : (Q28 - 1).testBit j = false := by
            rw [Q28_eq_pow, Nat.testBit_two_pow_sub_one]
            exact decide_eq_false hj28
          rw [hm28, Bool.and_false]
          symm
          apply Nat.testBit_lt_two_pow
          have hlt : lane c i * (H / q) / H < 2 ^ 28 := by
            rw [Nat.div_lt_iff_lt_mul H_pos]
            have : 2 ^ 28 * H = B := by decide
            rw [this]; exact hcmu i
          exact lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hj28))
      · simp only [hin, ite_false, Nat.zero_testBit, Bool.and_false]
        rw [lane_eq_zero_of_lt hc.1 (Nat.le_of_not_lt hin), zero_mul, Nat.zero_div, Nat.zero_testBit]
    · have h1 : lane quo i < 2 ^ j :=
        lt_of_lt_of_le (Nat.mod_lt _ B_pos) (by rw [B_eq_pow]; exact Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hj64))
      have h2 : lane c i * (H / q) / H < 2 ^ j := by
        have hlt : lane c i * (H / q) / H < B :=
          lt_of_le_of_lt (Nat.div_le_self _ _) (hcmu i)
        exact lt_of_lt_of_le hlt (by rw [B_eq_pow]; exact Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hj64))
      rw [Nat.testBit_lt_two_pow h1, Nat.testBit_lt_two_pow h2]
  have hquo_lt : quo < B ^ n := by
    have hle : quo ≤ ctx.mask28 := by dsimp only [quo]; rw [land_eq_and]; exact Nat.and_le_right
    exact lt_of_le_of_lt hle hmask28.1
  have hquo_valid : Valid n B quo := ⟨hquo_lt, fun i => Nat.mod_lt _ B_pos⟩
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
  have hqquo : Valid n B (q * quo) ∧ ∀ i, lane (q * quo) i = q * lane quo i := by
    have h := lane_mul_scalar (c := q) hquo_valid (fun i =>
      lt_of_le_of_lt (hq_quo_le i) (lt_of_lt_of_le (hc.2 i) (by decide)))
    exact ⟨⟨h.1, fun i => by rw [h.2]; exact lt_of_le_of_lt (hq_quo_le i) (lt_of_lt_of_le (hc.2 i) (by decide))⟩, h.2⟩
  set r1 := c - q * quo
  have hr1 := lane_sub_of_valid (valid_mono hc (by decide)) hqquo.1 (fun i => by rw [hqquo.2]; exact hq_quo_le i)
  have hr1_lt : ∀ i, lane r1 i < 2 * q := fun i => by
    rw [hr1.2, hqquo.2]; exact hq_quo_lt i
  have hr1_add : Valid n (2 * q + (H - q)) (r1 + ctx.hqOnes) ∧
      ∀ i, lane (r1 + ctx.hqOnes) i = lane r1 i + lane ctx.hqOnes i := by
    have hr1_v : Valid n (2 * q) r1 := ⟨hr1.1.1, hr1_lt⟩
    have hq_v : Valid n (H - q + 1) ctx.hqOnes := ⟨hqOnes.1, fun i => by rw [hqOnes.2]; split_ifs <;> (dsimp only [H]; omega)⟩
    have h := lane_add_of_valid hr1_v hq_v (by dsimp only [H, B] at hqH ⊢; omega)
    exact ⟨⟨h.1.1, fun i => by rw [h.2, hqOnes.2]; have := hr1_lt i; split_ifs <;> (dsimp only [H]; omega)⟩, h.2⟩
  set cy := Nat.land ((r1 + ctx.hqOnes) >>> 36) ctx.ones
  have hcy_lane : ∀ i, lane cy i = if lane r1 i ≥ q then 1 else 0 := by
    intro i
    apply Nat.eq_of_testBit_eq
    intro j
    by_cases hj64 : j < 64
    · rw [← testBit_eq_testBit_lane _ i j hj64]
      dsimp only [cy]
      rw [land_eq_and, Nat.testBit_and, Nat.testBit_shiftRight, testBit_eq_testBit_lane _ i j hj64, hctx_ones, lane_ones]
      by_cases hin : i < n
      · simp only [hin, ite_true]
        cases j with
        | zero =>
          simp only [add_zero, Nat.testBit_one_zero, Bool.and_true]
          have h36 : 36 + 64 * i = 64 * i + 36 := by omega
          rw [h36, testBit_eq_testBit_lane _ i 36 (by decide), hr1_add.2, hqOnes.2, if_pos hin]
          rw [Nat.testBit_eq_decide_div_mod_eq, ← H_eq_pow]
          have hri := hr1_lt i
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
      · simp only [hin, ite_false, Nat.zero_testBit, Bool.and_false]
        have hr0 : lane r1 i = 0 := lane_eq_zero_of_lt hr1.1.1 (Nat.le_of_not_lt hin)
        rw [hr0, if_neg (by omega), Nat.zero_testBit]
    · have h1 : lane cy i < 2 ^ j :=
        lt_of_lt_of_le (Nat.mod_lt _ B_pos) (by rw [B_eq_pow]; exact Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hj64))
      have h2 : (if lane r1 i ≥ q then 1 else 0) < 2 ^ j := by
        have : 2 ≤ 2 ^ j := Nat.le_self_pow (by omega) 2
        split_ifs <;> omega
      rw [Nat.testBit_lt_two_pow h1, Nat.testBit_lt_two_pow h2]
  have hcy_lt : cy < B ^ n := by
    have hle : cy ≤ ctx.ones := by dsimp only [cy]; rw [land_eq_and]; exact Nat.and_le_right
    exact lt_of_le_of_lt hle hones_valid.1
  have hcy_valid : Valid n 2 cy := ⟨hcy_lt, fun i => by rw [hcy_lane]; split_ifs <;> omega⟩
  have hqcy : Valid n B (q * cy) ∧ ∀ i, lane (q * cy) i = q * lane cy i := by
    have h := lane_mul_scalar (c := q) hcy_valid (fun i => by
      rw [hcy_lane]; split_ifs <;> (dsimp only [H, B] at hqH ⊢; omega))
    exact ⟨⟨h.1, fun i => by rw [h.2, hcy_lane]; split_ifs <;> (dsimp only [H, B] at hqH ⊢; omega)⟩, h.2⟩
  have hres := lane_sub_of_valid (a := r1) hr1.1 hqcy.1 (fun i => by
    rw [hqcy.2, hcy_lane]; split_ifs with hge <;> omega)
  have hswar_eq : swarModExact ctx.q ctx.mu ctx.mask28 ctx.ones ctx.hqOnes c = r1 - q * cy := by
    simp only [swarModExact, force_eq, hctx_q]; rfl
  rw [hswar_eq]
  have hlane_mod : ∀ i, lane (r1 - q * cy) i = lane c i % q := by
    intro i
    rw [hres.2, hqcy.2, hcy_lane]
    have hci_eq : lane c i = q * lane quo i + lane r1 i := by
      change lane c i = q * lane quo i + lane (c - q * quo) i
      rw [hr1.2, hqquo.2, Nat.add_sub_of_le (hq_quo_le i)]
    have hri := hr1_lt i
    rw [hci_eq, Nat.mul_add_mod]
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

private lemma swarModExact_sound {n q c : Nat}
    (hq : 2 ≤ q) (hqH : 2 * q ≤ H)
    (hc : Valid n H c) (hcmu : ∀ i, lane c i * (H / q) < B) :
    let ctx := mkCtx n q
    Valid n q (swarModExact ctx.q ctx.mu ctx.mask28 ctx.ones ctx.hqOnes c) ∧
    ∀ i, lane (swarModExact ctx.q ctx.mu ctx.mask28 ctx.ones ctx.hqOnes c) i = lane c i % q :=
  swarModExact_sound_cert.down hq hqH hc hcmu

-- ============================================================
-- Polynomial decoding & congruence mod selmer n q
-- ============================================================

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

private lemma decode_const {n q c : Nat} (hn : 1 ≤ n) (hc : c < B) :
    decode n q c = C (c : ZMod q) := by
  simp only [decode]
  rw [Finset.sum_eq_single 0]
  · simp only [lane, pow_zero, Nat.div_one, Nat.mod_eq_of_lt hc, mul_one]
  · intro i _ hi0
    have hlt : c < B ^ i := lt_of_lt_of_le hc (Nat.le_self_pow hi0 B)
    simp only [lane, Nat.div_eq_of_lt hlt, Nat.zero_mod, Nat.cast_zero, map_zero, zero_mul]
  · intro h0; exfalso; exact h0 (Finset.mem_range.mpr hn)

private lemma decode_add {n q a b : Nat}
    (h : ∀ i < n, lane (a + b) i = lane a i + lane b i) :
    decode n q (a + b) = decode n q a + decode n q b := by
  simp only [decode, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  rw [h i (Finset.mem_range.mp hi), Nat.cast_add, map_add, add_mul]

private lemma decode_mul_scalar {n q c a : Nat}
    (h : ∀ i < n, lane (c * a) i = c * lane a i) :
    decode n q (c * a) = C (c : ZMod q) * decode n q a := by
  simp only [decode, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [h i (Finset.mem_range.mp hi), Nat.cast_mul, map_mul, mul_assoc]

-- ============================================================
-- Soundness of mulModRaw & mulMod
-- ============================================================

private noncomputable def mul_lanes_decomp_cert : PLift (∀ {n q a b : Nat},
    Valid n q a → Valid n q b →
    let e : Nat → Nat := fun k =>
      ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, if i + j = k then lane a i * lane b j else 0
    (∀ k, e k ≤ n * q * q) ∧
    (∀ k ≥ 2 * n - 1, e k = 0) ∧
    a * b = ∑ k ∈ Finset.range (2 * n), e k * B ^ k ∧
    (decode n q a) * (decode n q b) =
      ∑ k ∈ Finset.range (2 * n), C ((e k : Nat) : ZMod q) * X ^ k) := chain swarModExact_sound_cert (by
  intro n q a b ha hb e
  have he_le : ∀ k, e k ≤ n * q * q := by
    intro k
    dsimp only [e]
    calc ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, (if i + j = k then lane a i * lane b j else 0)
        ≤ ∑ i ∈ Finset.range n, (q * q) := by
          apply Finset.sum_le_sum; intro i _
          by_cases hk : i ≤ k ∧ k - i < n
          · rw [Finset.sum_eq_single (k - i)]
            · rw [if_pos (by omega)]
              exact Nat.mul_le_mul (le_of_lt (ha.2 i)) (le_of_lt (hb.2 (k - i)))
            · intro j _ hne; rw [if_neg (by omega)]
            · intro hnot; exfalso; exact hnot (Finset.mem_range.mpr hk.2)
          · have h0 : ∀ j ∈ Finset.range n, (if i + j = k then lane a i * lane b j else 0) = 0 := by
              intro j hj; rw [if_neg]; intro heq
              have := Finset.mem_range.mp hj; omega
            rw [Finset.sum_eq_zero h0]; exact Nat.zero_le _
      _ = n * (q * q) := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
      _ = n * q * q := (Nat.mul_assoc _ _ _).symm
  have he_zero : ∀ k ≥ 2 * n - 1, e k = 0 := by
    intro k hk
    dsimp only [e]
    apply Finset.sum_eq_zero; intro i hi
    apply Finset.sum_eq_zero; intro j hj
    have hi' := Finset.mem_range.mp hi
    have hj' := Finset.mem_range.mp hj
    rw [if_neg (by omega)]
  have hmul_nat : a * b = ∑ k ∈ Finset.range (2 * n), e k * B ^ k := by
    conv_lhs => rw [eq_sum_lanes ha.1, eq_sum_lanes hb.1]
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    have hrhs : ∑ k ∈ Finset.range (2 * n), e k * B ^ k =
        ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
          ∑ k ∈ Finset.range (2 * n), (if i + j = k then lane a i * lane b j * B ^ k else 0) := by
      dsimp only [e]
      simp_rw [Finset.sum_mul, ite_mul, zero_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro i _
      rw [Finset.sum_comm]
    rw [hrhs]
    apply Finset.sum_congr rfl; intro i hi
    apply Finset.sum_congr rfl; intro j hj
    have hij : i + j < 2 * n := by
      have := Finset.mem_range.mp hi; have := Finset.mem_range.mp hj; omega
    rw [Finset.sum_eq_single (i + j)]
    · rw [if_pos rfl, pow_add]; ac_rfl
    · intro k _ hne; rw [if_neg (Ne.symm hne)]
    · intro hnot; exfalso; exact hnot (Finset.mem_range.mpr hij)
  have hmul_poly : (decode n q a) * (decode n q b) =
      ∑ k ∈ Finset.range (2 * n), C ((e k : Nat) : ZMod q) * X ^ k := by
    simp only [decode]
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    have hrhs : ∑ k ∈ Finset.range (2 * n), C ((e k : Nat) : ZMod q) * X ^ k =
        ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
          ∑ k ∈ Finset.range (2 * n),
            (if i + j = k then C ((lane a i : Nat) : ZMod q) * C ((lane b j : Nat) : ZMod q) * X ^ k else 0) := by
      dsimp only [e]
      have hcast : ∀ k, C ((∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
          if i + j = k then lane a i * lane b j else 0 : Nat) : ZMod q) * X ^ k =
          ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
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
    rw [hrhs]
    apply Finset.sum_congr rfl; intro i hi
    apply Finset.sum_congr rfl; intro j hj
    have hij : i + j < 2 * n := by
      have := Finset.mem_range.mp hi; have := Finset.mem_range.mp hj; omega
    rw [Finset.sum_eq_single (i + j)]
    · rw [if_pos rfl, pow_add]; ac_rfl
    · intro k _ hne; rw [if_neg (Ne.symm hne)]
    · intro hnot; exfalso; exact hnot (Finset.mem_range.mpr hij)
  exact ⟨he_le, he_zero, hmul_nat, hmul_poly⟩)

private lemma mul_lanes_decomp {n q a b : Nat}
    (ha : Valid n q a) (hb : Valid n q b) :
    let e : Nat → Nat := fun k =>
      ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, if i + j = k then lane a i * lane b j else 0
    (∀ k, e k ≤ n * q * q) ∧
    (∀ k ≥ 2 * n - 1, e k = 0) ∧
    a * b = ∑ k ∈ Finset.range (2 * n), e k * B ^ k ∧
    (decode n q a) * (decode n q b) =
      ∑ k ∈ Finset.range (2 * n), C ((e k : Nat) : ZMod q) * X ^ k :=
  mul_lanes_decomp_cert.down ha hb

private noncomputable def mulModRaw_lanes_cert : PLift (∀ {n q a b : Nat} (e : Nat → Nat),
    2 ≤ n → n ≤ 300 → q ≤ 8000 →
    (∀ k, e k ≤ n * q * q) → (∀ k ≥ 2 * n - 1, e k = 0) →
    a * b = ∑ k ∈ Finset.range (2 * n), e k * B ^ k →
    let ctx := mkCtx n q
    Valid n (3 * n * q * q + 1) (mulModRaw ctx a b) ∧
    ∀ k < n, lane (mulModRaw ctx a b) k = e k + e (n + k) + if k = 0 then 0 else e (n + k - 1)) := chain mul_lanes_decomp_cert (by
  intro n q a b e hn hn300 hq8 he_le he_zero hmul_nat ctx
  have hnqq := nqq_le hn300 hq8
  have heB : ∀ k, e k < B := fun k => by
    have := he_le k; dsimp only [B]; omega
  have hsplit : a * b =
      (∑ k ∈ Finset.range n, e k * B ^ k) + B ^ n * (∑ k ∈ Finset.range n, e (n + k) * B ^ k) := by
    rw [hmul_nat, two_mul, Finset.sum_range_add, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl; intro k _; rw [pow_add, mul_left_comm]
  have hlo_lt : ∑ k ∈ Finset.range n, e k * B ^ k < B ^ n := sum_lt_pow (fun k _ => heB k)
  have hpowN : 2 ^ (64 * n) = B ^ n := by rw [B_eq_pow, ← pow_mul]
  have hlo_eq : Nat.land (a * b) ctx.maskN = ∑ k ∈ Finset.range n, e k * B ^ k := by
    change Nat.land (a * b) ((1 <<< (64 * n)) - 1) = _
    rw [land_eq_and, Nat.shiftLeft_eq, one_mul, Nat.and_two_pow_sub_one_eq_mod, hpowN,
        hsplit, add_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hlo_lt]
  have hhi_eq : (a * b) >>> ctx.shN = ∑ k ∈ Finset.range n, e (n + k) * B ^ k := by
    change (a * b) >>> (64 * n) = _
    rw [Nat.shiftRight_eq_div_pow, hpowN, hsplit, add_comm,
        Nat.mul_add_div (Nat.pow_pos B_pos), Nat.div_eq_of_lt hlo_lt, add_zero]
  have hrange : Finset.range n = Finset.range ((n - 1) + 1) := by congr 1; omega
  have hhi_shift : ((a * b) >>> ctx.shN) <<< 64 =
      ∑ k ∈ Finset.range n, (if k = 0 then 0 else e (n + k - 1)) * B ^ k := by
    rw [hhi_eq, Nat.shiftLeft_eq, ← B_eq_pow]
    have hhi_top : e (n + (n - 1)) = 0 := he_zero (n + (n - 1)) (by omega)
    have h1 : (∑ k ∈ Finset.range n, e (n + k) * B ^ k) * B =
        ∑ k ∈ Finset.range (n - 1), e (n + k) * B ^ (k + 1) := by
      rw [hrange, Finset.sum_range_succ, hhi_top, zero_mul, add_zero, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro k _; rw [pow_succ, mul_assoc]
    rw [h1, hrange, Finset.sum_range_succ']
    simp only [ite_true, zero_mul, add_zero, Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false]
    apply Finset.sum_congr rfl; intro k _
    have hk : n + (k + 1) - 1 = n + k := by omega
    rw [hk]
  have hraw_eq : mulModRaw ctx a b =
      ∑ k ∈ Finset.range n, (e k + e (n + k) + if k = 0 then 0 else e (n + k - 1)) * B ^ k := by
    simp only [mulModRaw, force_eq]
    rw [hhi_shift, hlo_eq, hhi_eq, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro k _; rw [Nat.add_mul, Nat.add_mul]
  have h3nqq : 3 * n * q * q = 3 * (n * q * q) := by rw [Nat.mul_assoc, Nat.mul_assoc, ← Nat.mul_assoc n]
  have hraw_bound : ∀ k < n, e k + e (n + k) + (if k = 0 then 0 else e (n + k - 1)) < 3 * n * q * q + 1 := by
    intro k _
    have h1 := he_le k; have h2 := he_le (n + k); have h3 := he_le (n + k - 1)
    rw [h3nqq]; split_ifs <;> omega
  have hraw_B : 3 * n * q * q + 1 ≤ B := by
    rw [h3nqq]; dsimp only [B]; omega
  refine ⟨by rw [hraw_eq]; exact valid_of_sum hraw_B hraw_bound (by omega), fun k hk => ?_⟩
  rw [hraw_eq, lane_sum (fun i hi => lt_of_lt_of_le (hraw_bound i hi) hraw_B), if_pos hk])

private noncomputable def mulModRaw_dvd_cert : PLift (∀ {n q a b raw : Nat} (e : Nat → Nat),
    2 ≤ n → (∀ k ≥ 2 * n - 1, e k = 0) →
    (decode n q a) * (decode n q b) = ∑ k ∈ Finset.range (2 * n), C ((e k : Nat) : ZMod q) * X ^ k →
    (∀ k < n, lane raw k = e k + e (n + k) + if k = 0 then 0 else e (n + k - 1)) →
    selmer n q ∣ (decode n q a * decode n q b - decode n q raw)) := chain mulModRaw_lanes_cert (by
  intro n q a b raw e hn he_zero hmul_poly hraw_lane
  have hrange : Finset.range n = Finset.range ((n - 1) + 1) := by congr 1; omega
  refine ⟨∑ k ∈ Finset.range (n - 1), C ((e (n + k) : Nat) : ZMod q) * X ^ k, ?_⟩
  rw [hmul_poly, two_mul, Finset.sum_range_add]
  have hhi_poly : ∑ k ∈ Finset.range n, C ((e (n + k) : Nat) : ZMod q) * X ^ (n + k) =
      ∑ k ∈ Finset.range (n - 1), C ((e (n + k) : Nat) : ZMod q) * X ^ (n + k) := by
    rw [hrange, Finset.sum_range_succ, he_zero (n + (n - 1)) (by omega)]
    simp only [Nat.cast_zero, map_zero, zero_mul, add_zero]
  have hdec_raw : decode n q raw =
      (∑ k ∈ Finset.range n, C ((e k : Nat) : ZMod q) * X ^ k) +
      (∑ k ∈ Finset.range (n - 1), C ((e (n + k) : Nat) : ZMod q) * X ^ k) +
      (∑ k ∈ Finset.range (n - 1), C ((e (n + k) : Nat) : ZMod q) * X ^ (k + 1)) := by
    simp only [decode]
    have h1 : ∑ k ∈ Finset.range n, C ((lane raw k : Nat) : ZMod q) * X ^ k =
        (∑ k ∈ Finset.range n, C ((e k : Nat) : ZMod q) * X ^ k) +
        (∑ k ∈ Finset.range n, C ((e (n + k) : Nat) : ZMod q) * X ^ k) +
        (∑ k ∈ Finset.range n, C (((if k = 0 then 0 else e (n + k - 1)) : Nat) : ZMod q) * X ^ k) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro k hk
      rw [hraw_lane k (Finset.mem_range.mp hk)]
      simp only [Nat.cast_add, map_add, add_mul]
    rw [h1]
    have h2 : ∑ k ∈ Finset.range n, C ((e (n + k) : Nat) : ZMod q) * X ^ k =
        ∑ k ∈ Finset.range (n - 1), C ((e (n + k) : Nat) : ZMod q) * X ^ k := by
      rw [hrange, Finset.sum_range_succ, he_zero (n + (n - 1)) (by omega)]
      simp only [Nat.cast_zero, map_zero, zero_mul, add_zero]
    have h3 : ∑ k ∈ Finset.range n, C (((if k = 0 then 0 else e (n + k - 1)) : Nat) : ZMod q) * X ^ k =
        ∑ k ∈ Finset.range (n - 1), C ((e (n + k) : Nat) : ZMod q) * X ^ (k + 1) := by
      rw [hrange, Finset.sum_range_succ']
      simp only [ite_true, Nat.cast_zero, map_zero, zero_mul, add_zero,
        Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false]
      apply Finset.sum_congr rfl; intro k _
      have : n + (k + 1) - 1 = n + k := by omega
      rw [this]
    rw [h2, h3]
  rw [hhi_poly, hdec_raw, Finset.mul_sum]
  have hsub :
      (∑ k ∈ Finset.range n, C ((e k : Nat) : ZMod q) * X ^ k) +
        (∑ k ∈ Finset.range (n - 1), C ((e (n + k) : Nat) : ZMod q) * X ^ (n + k)) -
      ((∑ k ∈ Finset.range n, C ((e k : Nat) : ZMod q) * X ^ k) +
        (∑ k ∈ Finset.range (n - 1), C ((e (n + k) : Nat) : ZMod q) * X ^ k) +
        (∑ k ∈ Finset.range (n - 1), C ((e (n + k) : Nat) : ZMod q) * X ^ (k + 1))) =
      ∑ k ∈ Finset.range (n - 1),
        (C ((e (n + k) : Nat) : ZMod q) * X ^ (n + k) -
         C ((e (n + k) : Nat) : ZMod q) * X ^ k -
         C ((e (n + k) : Nat) : ZMod q) * X ^ (k + 1)) := by
    simp only [Finset.sum_sub_distrib]
    rw [← sub_sub, add_sub_add_left_eq_sub]
  rw [hsub]
  apply Finset.sum_congr rfl; intro k _
  rw [selmer, pow_add, pow_succ, sub_mul, sub_mul, one_mul, sub_right_comm,
      mul_left_comm (X ^ n) (C ((e (n + k) : Nat) : ZMod q)) (X ^ k),
      mul_left_comm X (C ((e (n + k) : Nat) : ZMod q)) (X ^ k),
      mul_comm X (X ^ k)])

private lemma mulModRaw_sound {n q a b : Nat}
    (hn : 2 ≤ n) (hn300 : n ≤ 300) (hq8 : q ≤ 8000)
    (ha : Valid n q a) (hb : Valid n q b) :
    let ctx := mkCtx n q
    Valid n (3 * n * q * q + 1) (mulModRaw ctx a b) ∧
    selmer n q ∣ (decode n q a * decode n q b - decode n q (mulModRaw ctx a b)) := by
  obtain ⟨he_le, he_zero, hmul_nat, hmul_poly⟩ := mul_lanes_decomp ha hb
  obtain ⟨hv, hl⟩ := mulModRaw_lanes_cert.down _ hn hn300 hq8 he_le he_zero hmul_nat
  exact ⟨hv, mulModRaw_dvd_cert.down _ hn he_zero hmul_poly hl⟩

private lemma lane_mul_mu_lt_B {M q x : Nat} (hq : 2 ≤ q) (hx : x < M)
    (hM : M ≤ 1000 * q * q + 1) (hq8 : q ≤ 8000) :
    x * (H / q) < B := by
  have hqmu : q * (H / q) ≤ H := Nat.mul_div_le H q
  have h1 : x * (H / q) * q ≤ M * H := by
    calc x * (H / q) * q = x * (q * (H / q)) := by ac_rfl
      _ ≤ M * H := Nat.mul_le_mul (le_of_lt hx) hqmu
  have hM' : M ≤ (1000 * 8000 + 1) * q := by
    have h1' : 1000 * q * q ≤ 1000 * 8000 * q := by
      exact Nat.mul_le_mul_right q (Nat.mul_le_mul_left 1000 hq8)
    have : (1000 * 8000 + 1) * q = 1000 * 8000 * q + q := by rw [Nat.add_mul, Nat.one_mul]
    omega
  have hH : (1000 * 8000 + 1) * H < B := by decide
  have h2 : M * H < B * q := by
    calc M * H ≤ ((1000 * 8000 + 1) * q) * H := Nat.mul_le_mul_right H hM'
      _ = ((1000 * 8000 + 1) * H) * q := by ac_rfl
      _ < B * q := Nat.mul_lt_mul_of_pos_right hH (by omega)
  exact Nat.lt_of_mul_lt_mul_right (lt_of_le_of_lt h1 h2)

private lemma mulMod_sound {n q a b : Nat}
    (hn : 2 ≤ n) (hn300 : n ≤ 300) (hq : 2 ≤ q) (hq8 : q ≤ 8000)
    (ha : Valid n q a) (hb : Valid n q b) :
    let ctx := mkCtx n q
    Valid n q (mulMod ctx a b) ∧
    selmer n q ∣ (decode n q a * decode n q b - decode n q (mulMod ctx a b)) := by
  intro ctx
  obtain ⟨hraw_v, hraw_dvd⟩ := mulModRaw_sound hn hn300 hq8 ha hb
  have hnqq := nqq_le hn300 hq8
  have hM_H : 3 * n * q * q + 1 ≤ H := by
    have : 3 * n * q * q = 3 * (n * q * q) := by ac_rfl
    dsimp only [H]; omega
  have hM_1000 : 3 * n * q * q + 1 ≤ 1000 * q * q + 1 := by
    have h1 : 3 * n * q * q = (3 * n) * (q * q) := by ac_rfl
    have h2 : 1000 * q * q = 1000 * (q * q) := by ac_rfl
    have h3 : (3 * n) * (q * q) ≤ 1000 * (q * q) := Nat.mul_le_mul_right _ (by omega)
    omega
  have hswar := swarModExact_sound hq (by dsimp only [H]; omega) (valid_mono hraw_v hM_H) (fun i =>
    lane_mul_mu_lt_B hq (hraw_v.2 i) hM_1000 hq8)
  have hmul_eq : mulMod ctx a b = swarModExact ctx.q ctx.mu ctx.mask28 ctx.ones ctx.hqOnes (mulModRaw ctx a b) := by
    simp only [mulMod, force_eq]
  rw [hmul_eq]
  refine ⟨hswar.1, ?_⟩
  rw [decode_mod_eq (fun i _ => hswar.2 i)]
  exact hraw_dvd

-- ============================================================
-- Soundness of powMod, mkBabyGo, linCombList, evalBlocksGo, evalFrob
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
    2 ≤ n → n ≤ 300 → 2 ≤ q → q ≤ 8000 →
    ∀ (fuel b e acc : Nat), e < 2 ^ fuel →
    Valid n q b → Valid n q acc →
    let ctx := mkCtx n q
    Valid n q (powModGo ctx fuel b e acc) ∧
    selmer n q ∣ (decode n q acc * (decode n q b) ^ e - decode n q (powModGo ctx fuel b e acc))) := chain mulModRaw_dvd_cert (by
  intro n q hn hn300 hq hq8 fuel b e acc he hb hacc ctx
  induction fuel generalizing b e acc with
  | zero =>
    have he0 : e = 0 := by simp only [pow_zero] at he; omega
    subst he0; simp only [powModGo, pow_zero, mul_one, sub_self, dvd_zero, hacc, and_self]
  | succ fuel ih =>
    simp only [powModGo]
    by_cases he0 : e = 0
    · subst he0; simp only [beq_self_eq_true, ite_true, pow_zero, mul_one, sub_self, dvd_zero, hacc, and_self]
    · have hbe : (e == 0) = false := beq_false_of_ne he0
      simp only [hbe, Bool.false_eq_true, ite_false, force_eq]
      set acc' := if e % 2 == 1 then mulMod ctx acc b else acc
      have hacc' : Valid n q acc' ∧
          selmer n q ∣ (decode n q acc * (decode n q b) ^ (e % 2) - decode n q acc') := by
        dsimp only [acc']
        by_cases hodd : e % 2 = 1
        · simp only [hodd, beq_self_eq_true, ite_true, pow_one]
          exact mulMod_sound hn hn300 hq hq8 hacc hb
        · have heven : e % 2 = 0 := by omega
          simp only [heven, show ((0 : Nat) == 1) = false by decide, Bool.false_eq_true,
            ite_false, pow_zero, mul_one, sub_self, dvd_zero, hacc, and_self]
      by_cases he'0 : e / 2 = 0
      · simp only [he'0, beq_self_eq_true, ite_true]
        have he1 : e = e % 2 := by omega
        rw [he1]; exact hacc'
      · have hbe' : (e / 2 == 0) = false := beq_false_of_ne he'0
        simp only [hbe', Bool.false_eq_true, ite_false]
        obtain ⟨hb'_v, hb'_d⟩ := mulMod_sound hn hn300 hq hq8 hb hb
        have he'_lt : e / 2 < 2 ^ fuel := by rw [pow_succ'] at he; omega
        obtain ⟨hres_v, hres_d⟩ := ih (mulMod ctx b b) (e / 2) acc' he'_lt hb'_v hacc'.1
        refine ⟨hres_v, ?_⟩
        have hstep1 : selmer n q ∣ (decode n q acc * (decode n q b) ^ e -
            decode n q acc' * (decode n q (mulMod ctx b b)) ^ (e / 2)) := by
          have hexp : (decode n q b) ^ e =
              (decode n q b) ^ (e % 2) * ((decode n q b) * (decode n q b)) ^ (e / 2) := by
            rw [← sq, ← pow_mul, ← pow_add]
            congr 1; omega
          rw [hexp, ← mul_assoc]
          exact dvd_sub_mul hacc'.2 (dvd_sub_pow hb'_d (e / 2))
        exact dvd_sub_trans hstep1 hres_d)

private lemma powModGo_sound {n q : Nat}
    (hn : 2 ≤ n) (hn300 : n ≤ 300) (hq : 2 ≤ q) (hq8 : q ≤ 8000)
    (fuel b e acc : Nat) (he : e < 2 ^ fuel)
    (hb : Valid n q b) (hacc : Valid n q acc) :
    let ctx := mkCtx n q
    Valid n q (powModGo ctx fuel b e acc) ∧
    selmer n q ∣ (decode n q acc * (decode n q b) ^ e - decode n q (powModGo ctx fuel b e acc)) :=
  powModGo_sound_cert.down hn hn300 hq hq8 fuel b e acc he hb hacc

private noncomputable def mkBabyGo_sound_cert : PLift (∀ {n q : Nat},
    2 ≤ n → n ≤ 300 → 2 ≤ q → q ≤ 8000 →
    ∀ (h : Nat) (Hpoly : (ZMod q)[X]),
    Valid n q h → selmer n q ∣ (decode n q h - Hpoly) →
    ∀ (k cur : Nat) (rev : List Nat) (start : Nat),
    Valid n q cur → selmer n q ∣ (decode n q cur - Hpoly ^ start) →
    rev.length + 1 = start →
    (∀ j (hj : j < rev.length),
      Valid n q (rev.reverse[j]'(by rw [List.length_reverse]; exact hj)) ∧
      selmer n q ∣ (decode n q (rev.reverse[j]'(by rw [List.length_reverse]; exact hj)) - Hpoly ^ (j + 1))) →
    let ctx := mkCtx n q
    let res := mkBabyGo ctx h k cur rev
    res.1.length = rev.length + k ∧
    (∀ j (hj : j < res.1.length),
      Valid n q (res.1[j]'hj) ∧
      selmer n q ∣ (decode n q (res.1[j]'hj) - Hpoly ^ (j + 1))) ∧
    Valid n q res.2 ∧
    selmer n q ∣ (decode n q res.2 - Hpoly ^ (start + k))) := chain powModGo_sound_cert (by
  intro n q hn hn300 hq hq8 h Hpoly hh_v hh_d k cur rev start hcur_v hcur_d hrev_len hrev ctx
  induction k generalizing cur rev start with
  | zero =>
    simp only [mkBabyGo, add_zero, List.length_reverse]
    exact ⟨trivial, hrev, hcur_v, hcur_d⟩
  | succ k ih =>
    simp only [mkBabyGo, force_eq]
    obtain ⟨hnxt_v, hnxt_d⟩ := mulMod_sound hn hn300 hq hq8 hcur_v hh_v
    have hnxt_pow : selmer n q ∣ (decode n q (mulMod ctx cur h) - Hpoly ^ (start + 1)) := by
      have h1 : selmer n q ∣ (decode n q cur * decode n q h - Hpoly ^ (start + 1)) := by
        rw [pow_succ]; exact dvd_sub_mul hcur_d hh_d
      have h2 : selmer n q ∣ (decode n q (mulMod ctx cur h) - decode n q cur * decode n q h) := by
        have := dvd_neg.mpr hnxt_d; rwa [neg_sub] at this
      exact dvd_sub_trans h2 h1
    have hrev' : ∀ j (hj : j < (cur :: rev).length),
        Valid n q ((cur :: rev).reverse[j]'(by rw [List.length_reverse]; exact hj)) ∧
        selmer n q ∣ (decode n q ((cur :: rev).reverse[j]'(by rw [List.length_reverse]; exact hj)) - Hpoly ^ (j + 1)) := by
      intro j hj
      simp only [List.reverse_cons]
      by_cases hlt : j < rev.length
      · have hidx : (rev.reverse ++ [cur])[j]'(by rw [List.length_append, List.length_reverse, List.length_singleton]; exact hj) =
            rev.reverse[j]'(by rw [List.length_reverse]; exact hlt) :=
          List.getElem_append_left (by rw [List.length_reverse]; exact hlt)
        simp_rw [hidx]
        exact hrev j hlt
      · have jeq : j = rev.length := by simp only [List.length_cons] at hj; omega
        have hidx : (rev.reverse ++ [cur])[j]'(by rw [List.length_append, List.length_reverse, List.length_singleton]; exact hj) = cur := by
          rw [List.getElem_append_right (by rw [List.length_reverse, jeq])]
          simp only [List.length_reverse, jeq, Nat.sub_self, List.getElem_cons_zero]
        simp_rw [hidx]
        have hst : j + 1 = start := by omega
        rw [hst]
        exact ⟨hcur_v, hcur_d⟩
    have hih := ih (mulMod ctx cur h) (cur :: rev) (start + 1) hnxt_v hnxt_pow
      (by simp only [List.length_cons]; omega) hrev'
    refine ⟨?_, hih.2.1, hih.2.2.1, ?_⟩
    · rw [hih.1, List.length_cons]; omega
    · rw [show start + (k + 1) = start + 1 + k by omega]; exact hih.2.2.2)

private lemma mkBabyGo_sound {n q : Nat}
    (hn : 2 ≤ n) (hn300 : n ≤ 300) (hq : 2 ≤ q) (hq8 : q ≤ 8000)
    (h : Nat) (Hpoly : (ZMod q)[X])
    (hh_v : Valid n q h) (hh_d : selmer n q ∣ (decode n q h - Hpoly))
    (k cur : Nat) (rev : List Nat) (start : Nat)
    (hcur_v : Valid n q cur) (hcur_d : selmer n q ∣ (decode n q cur - Hpoly ^ start))
    (hrev_len : rev.length + 1 = start)
    (hrev : ∀ j (hj : j < rev.length),
      Valid n q (rev.reverse[j]'(by rw [List.length_reverse]; exact hj)) ∧
      selmer n q ∣ (decode n q (rev.reverse[j]'(by rw [List.length_reverse]; exact hj)) - Hpoly ^ (j + 1))) :
    let ctx := mkCtx n q
    let res := mkBabyGo ctx h k cur rev
    res.1.length = rev.length + k ∧
    (∀ j (hj : j < res.1.length),
      Valid n q (res.1[j]'hj) ∧
      selmer n q ∣ (decode n q (res.1[j]'hj) - Hpoly ^ (j + 1))) ∧
    Valid n q res.2 ∧
    selmer n q ∣ (decode n q res.2 - Hpoly ^ (start + k)) :=
  mkBabyGo_sound_cert.down hn hn300 hq hq8 h Hpoly hh_v hh_d k cur rev start hcur_v hcur_d hrev_len hrev

def ValidFrobOp (n q : Nat) (Hpoly : (ZMod q)[X]) (op : FrobOp) : Prop :=
  Valid n q op.poly ∧
  selmer n q ∣ (decode n q op.poly - Hpoly) ∧
  op.baby.length = 16 ∧
  (∀ j (hj : j < op.baby.length),
    Valid n q (op.baby[j]'hj) ∧
    selmer n q ∣ (decode n q (op.baby[j]'hj) - Hpoly ^ j)) ∧
  Valid n q op.hm ∧
  selmer n q ∣ (decode n q op.hm - Hpoly ^ 16)

private lemma mkFrobOp_sound {n q : Nat}
    (hn : 2 ≤ n) (hn300 : n ≤ 300) (hq : 2 ≤ q) (hq8 : q ≤ 8000)
    (h : Nat) (Hpoly : (ZMod q)[X])
    (hh_v : Valid n q h) (hh_d : selmer n q ∣ (decode n q h - Hpoly)) :
    ValidFrobOp n q Hpoly (mkFrobOp (mkCtx n q) h) := by
  have h1 := valid_one (n := n) (q := q) (by omega) hq
  have hbaby := mkBabyGo_sound hn hn300 hq hq8 h Hpoly hh_v hh_d 15 h [] 1 hh_v (by rw [pow_one]; exact hh_d) rfl
    (fun j hj => by simp only [List.length_nil] at hj; omega)
  simp only [mkFrobOp]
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

private noncomputable def linCombList_sound_cert : PLift (∀ {n q : Nat}, q ≤ 8000 →
    ∀ (Hpoly : (ZMod q)[X]) (hs : List Nat) (off : Nat),
    (∀ j (hj : j < hs.length),
      Valid n q (hs[j]'hj) ∧
      selmer n q ∣ (decode n q (hs[j]'hj) - Hpoly ^ (off + j))) →
    ∀ (blk acc M : Nat),
    (∀ j < hs.length, lane blk j < q) →
    Valid n M acc →
    M + hs.length * q * q ≤ B →
    Valid n (M + hs.length * q * q) (linCombList hs blk acc) ∧
    selmer n q ∣ (decode n q (linCombList hs blk acc) -
      (decode n q acc + ∑ j ∈ Finset.range hs.length, C ((lane blk j : Nat) : ZMod q) * Hpoly ^ (off + j)))) := chain mkBabyGo_sound_cert (by
  intro n q hq8 Hpoly hs off hhs blk acc M hblk hacc hbound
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
      rw [hsum0, add_zero, sub_self]
      exact dvd_zero _
    · have hbne : (blk == 0) = false := beq_false_of_ne hblk0
      simp only [hbne, Bool.false_eq_true, ite_false]
      have hc_eq : Nat.land blk mask64 = lane blk 0 := by
        change Nat.land blk (B - 1) = (blk / B ^ 0) % B
        rw [land_eq_and, B_eq_pow, Nat.and_two_pow_sub_one_eq_mod, pow_zero, Nat.div_one, ← B_eq_pow]
      have hblk'_eq : blk >>> 64 = blk / B := by
        rw [Nat.shiftRight_eq_div_pow, ← B_eq_pow]
      have hlane_blk' : ∀ j, lane (blk >>> 64) j = lane blk (j + 1) := by
        intro j
        rw [hblk'_eq, lane, lane, pow_succ', Nat.div_div_eq_div_mul]
      have hh0 := hhs 0 (by simp only [List.length_cons]; omega)
      simp only [List.getElem_cons_zero, add_zero] at hh0
      have hrest : ∀ j (hj : j < rest.length),
          Valid n q (rest[j]'hj) ∧
          selmer n q ∣ (decode n q (rest[j]'hj) - Hpoly ^ ((off + 1) + j)) := by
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
      have hch_B : q * q ≤ B := by
        have := qq_le hq8; dsimp only [B]; omega
      have hch_mul := lane_mul_scalar (c := c) hh0.1 (fun i => lt_of_lt_of_le (hch_bound i) hch_B)
      have hch_valid : Valid n (q * q) (c * h) :=
        ⟨hch_mul.1, fun i => by rw [hch_mul.2]; exact hch_bound i⟩
      have hadd := lane_add_of_valid hacc hch_valid (by rw [hstep_len] at hbound; omega)
      have hih := ih (off + 1) hrest (blk >>> 64) (acc + c * h) (M + q * q)
        (fun j hj => by rw [hlane_blk']; exact hblk (j + 1) (by simp only [List.length_cons]; omega))
        hadd.1 (by rw [hstep_len] at hbound; omega)
      refine ⟨valid_mono hih.1 (by rw [hstep_len]; omega), ?_⟩
      rw [hsum_split]
      have hstep : selmer n q ∣
          (decode n q (acc + c * h) - (decode n q acc + C (c : ZMod q) * Hpoly ^ off)) := by
        rw [decode_add (fun i _ => hadd.2 i), decode_mul_scalar (fun i _ => hch_mul.2 i)]
        have : decode n q acc + C (c : ZMod q) * decode n q h -
            (decode n q acc + C (c : ZMod q) * Hpoly ^ off) =
            C (c : ZMod q) * (decode n q h - Hpoly ^ off) := by
          rw [add_sub_add_left_eq_sub, mul_sub]
        rw [this]
        exact dvd_mul_of_dvd_right hh0.2 _
      have hstep2 : selmer n q ∣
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

private lemma linCombList_sound {n q : Nat} (hq8 : q ≤ 8000)
    (Hpoly : (ZMod q)[X]) (hs : List Nat) (off : Nat)
    (hhs : ∀ j (hj : j < hs.length),
      Valid n q (hs[j]'hj) ∧
      selmer n q ∣ (decode n q (hs[j]'hj) - Hpoly ^ (off + j)))
    (blk acc M : Nat)
    (hblk : ∀ j < hs.length, lane blk j < q)
    (hacc : Valid n M acc)
    (hbound : M + hs.length * q * q ≤ B) :
    Valid n (M + hs.length * q * q) (linCombList hs blk acc) ∧
    selmer n q ∣ (decode n q (linCombList hs blk acc) -
      (decode n q acc + ∑ j ∈ Finset.range hs.length, C ((lane blk j : Nat) : ZMod q) * Hpoly ^ (off + j))) :=
  linCombList_sound_cert.down hq8 Hpoly hs off hhs blk acc M hblk hacc hbound

private noncomputable def evalBlocksGo_sound_cert : PLift (∀ {n q : Nat},
    2 ≤ n → n ≤ 300 → 2 ≤ q → q ≤ 8000 →
    ∀ (Hpoly : (ZMod q)[X]) (op : FrobOp), ValidFrobOp n q Hpoly op →
    ∀ (g idx acc : Nat) (P : (ZMod q)[X]),
    Valid n q g → Valid n q acc → selmer n q ∣ (decode n q acc - P) →
    let ctx := mkCtx n q
    Valid n q (evalBlocksGo ctx op.baby op.hm g idx acc) ∧
    selmer n q ∣ (decode n q (evalBlocksGo ctx op.baby op.hm g idx acc) -
      (P * Hpoly ^ (16 * idx) +
       ∑ k ∈ Finset.range (16 * idx), C ((lane g k : Nat) : ZMod q) * Hpoly ^ k))) := chain linCombList_sound_cert (by
  intro n q hn hn300 hq hq8 Hpoly op hop g idx acc P hg hacc hP ctx
  have hqq := qq_le hq8
  have hnqq := nqq_le hn300 hq8
  induction idx generalizing acc P with
  | zero =>
    simp only [evalBlocksGo, mul_zero, pow_zero, mul_one, Finset.range_zero, Finset.sum_empty,
      add_zero, hacc, hP, and_self]
  | succ idx ih =>
    simp only [evalBlocksGo, force_eq]
    set blk := Nat.land (g >>> (1024 * idx)) mask1024
    have hblk_lane : ∀ j < 16, lane blk j = lane g (16 * idx + j) := by
      intro j hj
      have hblk_eq : blk = (g / B ^ (16 * idx)) % B ^ 16 := by
        dsimp only [blk]
        unfold mask1024
        rw [land_eq_and, and_B_pow_sub_one, Nat.shiftRight_eq_div_pow]
        have h1 : 2 ^ (1024 * idx) = B ^ (16 * idx) := by
          rw [B_eq_pow, ← pow_mul]; congr 1; omega
        rw [h1]
      rw [hblk_eq, lane, lane, pow_add, ← Nat.div_div_eq_div_mul]
      have hdiv : ((g / B ^ (16 * idx)) % B ^ 16) / B ^ j =
          ((g / B ^ (16 * idx)) / B ^ j) % B ^ (16 - j) := by
        have hpow : B ^ 16 = B ^ j * B ^ (16 - j) := by rw [← pow_add, Nat.add_sub_of_le (le_of_lt hj)]
        rw [hpow, Nat.mod_mul_right_div_self]
      rw [hdiv]
      have hB_dvd : B ∣ B ^ (16 - j) := dvd_pow_self B (by omega)
      exact Nat.mod_mod_of_dvd _ hB_dvd
    have hbaby_len : op.baby.length = 16 := hop.2.2.1
    have h0_valid : Valid n 1 0 := ⟨Nat.pow_pos B_pos, fun i => by rw [lane_zero]; omega⟩
    have h16qq : 16 * q * q = 16 * (q * q) := by ac_rfl
    have hlo := linCombList_sound hq8 Hpoly op.baby 0
      (fun j hj => by simp only [zero_add]; exact hop.2.2.2.1 j hj)
      blk 0 1
      (fun j hj => by rw [hblk_lane j (hbaby_len ▸ hj)]; exact hg.2 _)
      h0_valid (by rw [hbaby_len, h16qq]; dsimp only [B]; omega)
    set lo := linCombList op.baby blk 0
    have hlo_poly : selmer n q ∣ (decode n q lo -
        ∑ j ∈ Finset.range 16, C ((lane g (16 * idx + j) : Nat) : ZMod q) * Hpoly ^ j) := by
      have h := hlo.2
      rw [decode_zero, zero_add, hbaby_len] at h
      have hsum : ∑ j ∈ Finset.range 16, C ((lane blk j : Nat) : ZMod q) * Hpoly ^ (0 + j) =
          ∑ j ∈ Finset.range 16, C ((lane g (16 * idx + j) : Nat) : ZMod q) * Hpoly ^ j := by
        apply Finset.sum_congr rfl; intro j hj
        rw [zero_add, hblk_lane j (Finset.mem_range.mp hj)]
      rwa [hsum] at h
    set P' := P * Hpoly ^ 16 +
        ∑ j ∈ Finset.range 16, C ((lane g (16 * idx + j) : Nat) : ZMod q) * Hpoly ^ j
    have hcombine :
        P' * Hpoly ^ (16 * idx) +
          ∑ k ∈ Finset.range (16 * idx), C ((lane g k : Nat) : ZMod q) * Hpoly ^ k =
        P * Hpoly ^ (16 * (idx + 1)) +
          ∑ k ∈ Finset.range (16 * (idx + 1)), C ((lane g k : Nat) : ZMod q) * Hpoly ^ k := by
      dsimp only [P']
      rw [add_mul, mul_assoc, ← pow_add, show 16 + 16 * idx = 16 * (idx + 1) by omega]
      rw [show 16 * (idx + 1) = 16 * idx + 16 by omega, Finset.sum_range_add]
      rw [Finset.sum_mul]
      have hsum_eq :
          ∑ j ∈ Finset.range 16, C ((lane g (16 * idx + j) : Nat) : ZMod q) * Hpoly ^ j * Hpoly ^ (16 * idx) =
          ∑ j ∈ Finset.range 16, C ((lane g (16 * idx + j) : Nat) : ZMod q) * Hpoly ^ (16 * idx + j) := by
        apply Finset.sum_congr rfl; intro j _
        rw [mul_assoc, ← pow_add, add_comm j]
      rw [hsum_eq]; ac_rfl
    by_cases hacc0 : acc = 0
    · simp only [hacc0, beq_self_eq_true, ite_true]
      have hP0 : selmer n q ∣ P := by
        rw [hacc0, decode_zero, zero_sub, dvd_neg] at hP; exact hP
      by_cases hlo0 : lo = 0
      · simp only [hlo0, beq_self_eq_true, ite_true]
        have hP'_dvd : selmer n q ∣ (decode n q 0 - P') := by
          rw [decode_zero]
          have h1 : selmer n q ∣ (0 - ∑ j ∈ Finset.range 16, C ((lane g (16 * idx + j) : Nat) : ZMod q) * Hpoly ^ j) := by
            rw [hlo0, decode_zero] at hlo_poly; exact hlo_poly
          have h2 : selmer n q ∣ (0 - P * Hpoly ^ 16) := by
            rw [zero_sub, dvd_neg]; exact dvd_mul_of_dvd_left hP0 _
          have : 0 - P' = (0 - P * Hpoly ^ 16) +
              (0 - ∑ j ∈ Finset.range 16, C ((lane g (16 * idx + j) : Nat) : ZMod q) * Hpoly ^ j) := by
            dsimp only [P']; rw [zero_sub, zero_sub, zero_sub, neg_add]
          rw [this]; exact dvd_add h2 h1
        have h0q : Valid n q 0 := ⟨Nat.pow_pos B_pos, fun i => by rw [lane_zero]; omega⟩
        have hres := ih 0 P' h0q hP'_dvd
        rwa [hcombine] at hres
      · have hblone : (lo == 0) = false := beq_false_of_ne hlo0
        simp only [hblone, Bool.false_eq_true, ite_false]
        have hlo_H : 1 + 16 * q * q ≤ H := by rw [h16qq]; dsimp only [H]; omega
        have hlo_1000 : 1 + op.baby.length * q * q ≤ 1000 * q * q + 1 := by
          rw [hbaby_len, h16qq, show 1000 * q * q = 1000 * (q * q) by ac_rfl]; omega
        have hswar := swarModExact_sound hq (by dsimp only [H]; omega)
          (valid_mono hlo.1 (by rw [hbaby_len]; exact hlo_H))
          (fun i => lane_mul_mu_lt_B hq (hlo.1.2 i) hlo_1000 hq8)
        set acc' := swarModExact ctx.q ctx.mu ctx.mask28 ctx.ones ctx.hqOnes lo
        have hacc'_d : selmer n q ∣ (decode n q acc' - P') := by
          rw [decode_mod_eq (fun i _ => hswar.2 i)]
          have : decode n q lo - P' =
              (decode n q lo - ∑ j ∈ Finset.range 16, C ((lane g (16 * idx + j) : Nat) : ZMod q) * Hpoly ^ j) -
              P * Hpoly ^ 16 := by dsimp only [P']; rw [add_comm (P * Hpoly ^ 16), sub_add_eq_sub_sub]
          rw [this]
          exact dvd_sub hlo_poly (dvd_mul_of_dvd_left hP0 _)
        have hres := ih acc' P' hswar.1 hacc'_d
        rwa [hcombine] at hres
    · have hbaccne : (acc == 0) = false := beq_false_of_ne hacc0
      simp only [hbaccne, Bool.false_eq_true, ite_false]
      obtain ⟨hprod_v, hprod_d⟩ := mulModRaw_sound hn hn300 hq8 hacc hop.2.2.2.2.1
      set prod := mulModRaw ctx acc op.hm
      have h3nqq : 3 * n * q * q = 3 * (n * q * q) := by rw [Nat.mul_assoc, Nat.mul_assoc, ← Nat.mul_assoc n]
      have hadd_bound : (1 + 16 * q * q) + (3 * n * q * q + 1) ≤ H := by
        rw [h16qq, h3nqq]; dsimp only [H]; omega
      have hadd_1000 : (1 + 16 * q * q) + (3 * n * q * q + 1) ≤ 1000 * q * q + 1 := by
        have h1 : 3 * n * q * q = (3 * n) * (q * q) := by ac_rfl
        have h2 : 1000 * q * q = 1000 * (q * q) := by ac_rfl
        have h3 : (3 * n) * (q * q) ≤ 900 * (q * q) := Nat.mul_le_mul_right _ (by omega)
        have h4 : 1 ≤ q * q := Nat.mul_pos (by omega) (by omega)
        omega
      have hlo_v' : Valid n (1 + 16 * q * q) lo := by
        have h := hlo.1; rwa [hbaby_len] at h
      have hsum := lane_add_of_valid hlo_v' hprod_v (le_trans hadd_bound (by decide))
      have hswar := swarModExact_sound hq (by dsimp only [H]; omega)
        (valid_mono hsum.1 hadd_bound)
        (fun i => lane_mul_mu_lt_B hq (hsum.1.2 i) hadd_1000 hq8)
      set acc' := swarModExact ctx.q ctx.mu ctx.mask28 ctx.ones ctx.hqOnes (lo + prod)
      have hacc'_d : selmer n q ∣ (decode n q acc' - P') := by
        rw [decode_mod_eq (fun i _ => hswar.2 i), decode_add (fun i _ => hsum.2 i)]
        have hprod_P : selmer n q ∣ (decode n q prod - P * Hpoly ^ 16) := by
          have h1 : selmer n q ∣ (decode n q prod - decode n q acc * decode n q op.hm) := by
            have := dvd_neg.mpr hprod_d; rwa [neg_sub] at this
          exact dvd_sub_trans h1 (dvd_sub_mul hP hop.2.2.2.2.2)
        have : decode n q lo + decode n q prod - P' =
            (decode n q prod - P * Hpoly ^ 16) +
            (decode n q lo - ∑ j ∈ Finset.range 16, C ((lane g (16 * idx + j) : Nat) : ZMod q) * Hpoly ^ j) := by
          dsimp only [P']; rw [add_comm (decode n q lo), add_sub_add_comm]
        rw [this]; exact dvd_add hprod_P hlo_poly
      have hres := ih acc' P' hswar.1 hacc'_d
      rwa [hcombine] at hres)

private lemma evalBlocksGo_sound {n q : Nat}
    (hn : 2 ≤ n) (hn300 : n ≤ 300) (hq : 2 ≤ q) (hq8 : q ≤ 8000)
    (Hpoly : (ZMod q)[X]) (op : FrobOp) (hop : ValidFrobOp n q Hpoly op)
    (g idx acc : Nat) (P : (ZMod q)[X])
    (hg : Valid n q g) (hacc : Valid n q acc)
    (hP : selmer n q ∣ (decode n q acc - P)) :
    let ctx := mkCtx n q
    Valid n q (evalBlocksGo ctx op.baby op.hm g idx acc) ∧
    selmer n q ∣ (decode n q (evalBlocksGo ctx op.baby op.hm g idx acc) -
      (P * Hpoly ^ (16 * idx) +
       ∑ k ∈ Finset.range (16 * idx), C ((lane g k : Nat) : ZMod q) * Hpoly ^ k)) :=
  evalBlocksGo_sound_cert.down hn hn300 hq hq8 Hpoly op hop g idx acc P hg hacc hP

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
    (hn : 2 ≤ n) (hn300 : n ≤ 300) (hq : 2 ≤ q) (hq8 : q ≤ 8000)
    (s : Nat) (op : FrobOp) (hop : ValidFrobOp n q (X ^ (q ^ s)) op)
    (g : Nat) (hg : Valid n q g) :
    let ctx := mkCtx n q
    Valid n q (evalFrob ctx op g) ∧
    selmer n q ∣ (decode n q (evalFrob ctx op g) - (decode n q g) ^ (q ^ s)) := by
  intro ctx
  have h0_valid : Valid n q 0 := ⟨Nat.pow_pos B_pos, fun i => by rw [lane_zero]; omega⟩
  have hres := evalBlocksGo_sound hn hn300 hq hq8 (X ^ (q ^ s)) op hop g ctx.nBlocks 0 0 hg h0_valid
    (by rw [decode_zero, sub_self]; exact dvd_zero _)
  simp only [evalFrob, zero_mul, zero_add] at hres ⊢
  refine ⟨hres.1, ?_⟩
  have hge : n ≤ 16 * ctx.nBlocks := by
    change n ≤ 16 * ((n + 15) / 16)
    omega
  have hsum : ∑ k ∈ Finset.range (16 * ctx.nBlocks), C ((lane g k : Nat) : ZMod q) * (X ^ (q ^ s)) ^ k =
      ∑ k ∈ Finset.range n, C ((lane g k : Nat) : ZMod q) * (X ^ (q ^ s)) ^ k := by
    symm
    apply Finset.sum_subset (Finset.range_mono hge)
    intro k _ hk
    rw [Finset.mem_range, not_lt] at hk
    rw [lane_eq_zero_of_lt hg.1 hk, Nat.cast_zero, map_zero, zero_mul]
  rw [decode_pow_char_pow, ← hsum]
  exact hres.2

-- ============================================================
-- Soundness of frobTableGo, applyFrob, prodDiffs, normFrobGo
-- ============================================================

def ValidFrobTab (n q : Nat) : Nat → List FrobOp → Prop
  | _, [] => True
  | s, op :: rest => ValidFrobOp n q (X ^ (q ^ s)) op ∧ ValidFrobTab n q (2 * s) rest

private lemma frobTableGo_sound {n q : Nat} [Fact q.Prime]
    (hn : 2 ≤ n) (hn300 : n ≤ 300) (hq : 2 ≤ q) (hq8 : q ≤ 8000)
    (k s cur : Nat)
    (hcur_v : Valid n q cur) (hcur_d : selmer n q ∣ (decode n q cur - X ^ (q ^ s))) :
    let ctx := mkCtx n q
    (frobTableGo ctx k cur).length = k ∧
    ValidFrobTab n q s (frobTableGo ctx k cur) := by
  intro ctx
  induction k generalizing s cur with
  | zero => exact ⟨rfl, trivial⟩
  | succ k ih =>
    simp only [frobTableGo]
    have hop := mkFrobOp_sound hn hn300 hq hq8 cur (X ^ (q ^ s)) hcur_v hcur_d
    by_cases hk0 : k = 0
    · subst hk0
      simp only [beq_self_eq_true, ite_true, List.length_singleton, ValidFrobTab, and_true]
      exact ⟨trivial, hop⟩
    · have hkne : (k == 0) = false := beq_false_of_ne hk0
      simp only [hkne, Bool.false_eq_true, ite_false, force_eq, List.length_cons, ValidFrobTab]
      obtain ⟨hnxt_v, hnxt_d⟩ := evalFrob_sound hn hn300 hq hq8 s (mkFrobOp ctx cur) hop cur hcur_v
      have hnxt_pow : selmer n q ∣ (decode n q (evalFrob ctx (mkFrobOp ctx cur) cur) - X ^ (q ^ (2 * s))) := by
        have h1 : selmer n q ∣ ((decode n q cur) ^ (q ^ s) - (X ^ (q ^ s)) ^ (q ^ s)) :=
          dvd_sub_pow hcur_d (q ^ s)
        have h2 : (X ^ (q ^ s) : (ZMod q)[X]) ^ (q ^ s) = X ^ (q ^ (2 * s)) := by
          rw [← pow_mul, ← pow_add, two_mul]
        rw [h2] at h1
        exact dvd_sub_trans hnxt_d h1
      obtain ⟨hlen, htab⟩ := ih (2 * s) (evalFrob ctx (mkFrobOp ctx cur) cur) hnxt_v hnxt_pow
      exact ⟨by omega, hop, htab⟩

private noncomputable def applyFrob_sound_cert : PLift (∀ {n q : Nat} [Fact q.Prime],
    2 ≤ n → n ≤ 300 → 2 ≤ q → q ≤ 8000 →
    ∀ (ftab : List FrobOp) (s e acc : Nat),
    ValidFrobTab n q s ftab → e < 2 ^ ftab.length → Valid n q acc →
    let ctx := mkCtx n q
    Valid n q (applyFrob ctx ftab e acc) ∧
    selmer n q ∣ (decode n q (applyFrob ctx ftab e acc) - (decode n q acc) ^ (q ^ (s * e)))) := chain evalBlocksGo_sound_cert (by
  intro n q _ hn hn300 hq hq8 ftab s e acc htab he hacc ctx
  induction ftab generalizing s e acc with
  | nil =>
    have he0 : e = 0 := by simp only [List.length_nil, pow_zero] at he; omega
    subst he0; simp only [applyFrob, mul_zero, pow_zero, pow_one, sub_self, dvd_zero, hacc, and_self]
  | cons op rest ih =>
    simp only [applyFrob]
    by_cases he0 : e = 0
    · subst he0; simp only [beq_self_eq_true, ite_true, mul_zero, pow_zero, pow_one, sub_self, dvd_zero, hacc, and_self]
    · have hne : (e == 0) = false := beq_false_of_ne he0
      simp only [hne, Bool.false_eq_true, ite_false, force_eq]
      obtain ⟨hop, hrest⟩ := htab
      set acc' := if e % 2 == 1 then (if acc == B then op.poly else evalFrob ctx op acc) else acc
      have hacc' : Valid n q acc' ∧
          selmer n q ∣ (decode n q acc' - (decode n q acc) ^ (q ^ (s * (e % 2)))) := by
        dsimp only [acc']
        by_cases hodd : e % 2 = 1
        · simp only [hodd, beq_self_eq_true, ite_true, mul_one]
          by_cases hB : acc = B
          · subst hB
            simp only [beq_self_eq_true, ite_true, decode_B hn]
            exact ⟨hop.1, hop.2.1⟩
          · have hBne : (acc == B) = false := beq_false_of_ne hB
            simp only [hBne, Bool.false_eq_true, ite_false]
            exact evalFrob_sound hn hn300 hq hq8 s op hop acc hacc
        · have heven : e % 2 = 0 := by omega
          simp only [heven, show ((0 : Nat) == 1) = false by decide, Bool.false_eq_true,
            ite_false, mul_zero, pow_zero, pow_one, sub_self, dvd_zero, hacc, and_self]
      have he'_lt : e / 2 < 2 ^ rest.length := by
        simp only [List.length_cons, pow_succ'] at he; omega
      obtain ⟨hres_v, hres_d⟩ := ih (2 * s) (e / 2) acc' hrest he'_lt hacc'.1
      refine ⟨hres_v, ?_⟩
      have hstep : selmer n q ∣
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

private lemma applyFrob_sound {n q : Nat} [Fact q.Prime]
    (hn : 2 ≤ n) (hn300 : n ≤ 300) (hq : 2 ≤ q) (hq8 : q ≤ 8000)
    (ftab : List FrobOp) (s e acc : Nat)
    (htab : ValidFrobTab n q s ftab) (he : e < 2 ^ ftab.length) (hacc : Valid n q acc) :
    let ctx := mkCtx n q
    Valid n q (applyFrob ctx ftab e acc) ∧
    selmer n q ∣ (decode n q (applyFrob ctx ftab e acc) - (decode n q acc) ^ (q ^ (s * e))) :=
  applyFrob_sound_cert.down hn hn300 hq hq8 ftab s e acc htab he hacc

private lemma pd_q1B {n q : Nat} [Fact q.Prime] (hn : 2 ≤ n) (hq : 2 ≤ q) (hq8 : q ≤ 8000) :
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
    (hn : 2 ≤ n) (hq : 2 ≤ q) (hq8 : q ≤ 8000)
    (hr_v : Valid n q hr) (hr_d : selmer n q ∣ (decode n q hr - X ^ (q ^ e))) :
    let ctx := mkCtx n q
    let diff := swarModExact ctx.q ctx.mu ctx.mask28 ctx.ones ctx.hqOnes (hr + (q - 1) * B)
    Valid n q diff ∧ selmer n q ∣ (decode n q diff - (X ^ (q ^ e) - X)) := by
  intro ctx diff
  obtain ⟨hq1B_v, hq1B_dec⟩ := pd_q1B hn hq hq8
  have hadd := lane_add_of_valid hr_v hq1B_v (by dsimp only [B]; omega)
  have h2q_1000 : q + q ≤ 1000 * q * q + 1 := by
    have : q ≤ q * q := Nat.le_mul_self q
    have : 1000 * q * q = 1000 * (q * q) := by ac_rfl
    omega
  have hswar := swarModExact_sound hq (by dsimp only [H]; omega)
    (valid_mono hadd.1 (by dsimp only [H]; omega))
    (fun i => lane_mul_mu_lt_B hq (hadd.1.2 i) h2q_1000 hq8)
  refine ⟨hswar.1, ?_⟩
  change selmer n q ∣ (decode n q (swarModExact ctx.q ctx.mu ctx.mask28 ctx.ones ctx.hqOnes (hr + (q - 1) * B)) - _)
  rw [decode_mod_eq (fun i _ => hswar.2 i), decode_add (fun i _ => hadd.2 i), hq1B_dec]
  have : decode n q hr + -X - (X ^ (q ^ e) - X) = decode n q hr - X ^ (q ^ e) := by
    rw [← sub_eq_add_neg, sub_sub_sub_cancel_right]
  rw [this]; exact hr_d

private lemma pd_dvd_diff {n q e diff : Nat} [Fact q.Prime]
    (g : (ZMod q)[X]) (hgf : g ∣ selmer n q)
    (hdiff_d : selmer n q ∣ (decode n q diff - (X ^ (q ^ e) - X)))
    (hgx : g ∣ X ^ (q ^ e) - X) : g ∣ decode n q diff := by
  have h1 : g ∣ decode n q diff - (X ^ (q ^ e) - X) := dvd_trans hgf hdiff_d
  rw [← sub_add_cancel (decode n q diff) (X ^ (q ^ e) - X)]
  exact dvd_add h1 hgx

private lemma pd_mul_step {n q : Nat} [Fact q.Prime]
    (hn : 2 ≤ n) (hn300 : n ≤ 300) (hq : 2 ≤ q) (hq8 : q ≤ 8000)
    (g : (ZMod q)[X]) (hgf : g ∣ selmer n q)
    (acc diff : Nat) (hacc : Valid n q acc) (hdiff_v : Valid n q diff) :
    let ctx := mkCtx n q
    Valid n q (mulMod ctx acc diff) ∧
    ((g ∣ decode n q acc ∨ g ∣ decode n q diff) → g ∣ decode n q (mulMod ctx acc diff)) := by
  intro ctx
  obtain ⟨hm_v, hm_d⟩ := mulMod_sound hn hn300 hq hq8 hacc hdiff_v
  refine ⟨hm_v, fun hor => ?_⟩
  have hgm : g ∣ decode n q acc * decode n q diff - decode n q (mulMod ctx acc diff) :=
    dvd_trans hgf hm_d
  have hprod : g ∣ decode n q acc * decode n q diff := by
    rcases hor with hgacc | hgd
    · exact dvd_mul_of_dvd_left hgacc _
    · exact dvd_mul_of_dvd_right hgd _
  rw [← sub_sub_cancel (decode n q acc * decode n q diff) (decode n q (mulMod ctx acc diff))]
  exact dvd_sub hprod hgm

private lemma pd_acc_step {n q : Nat} [Fact q.Prime]
    (hn : 2 ≤ n) (hn300 : n ≤ 300) (hq : 2 ≤ q) (hq8 : q ≤ 8000)
    (g : (ZMod q)[X]) (hgf : g ∣ selmer n q)
    (acc diff : Nat) (hacc : Valid n q acc) (hdiff_v : Valid n q diff) :
    let ctx := mkCtx n q
    let acc' := if acc == 1 then diff else mulMod ctx acc diff
    Valid n q acc' ∧
    ((g ∣ decode n q acc ∨ g ∣ decode n q diff) → g ∣ decode n q acc') := by
  intro ctx acc'
  dsimp only [acc']
  by_cases h1 : acc = 1
  · simp only [h1, beq_self_eq_true, ite_true]
    refine ⟨hdiff_v, fun hor => ?_⟩
    rcases hor with hgacc | hgd
    · rw [decode_one (by omega)] at hgacc
      exact dvd_trans hgacc (one_dvd _)
    · exact hgd
  · have hne : (acc == 1) = false := beq_false_of_ne h1
    simp only [hne, Bool.false_eq_true, ite_false]
    exact pd_mul_step hn hn300 hq hq8 g hgf acc diff hacc hdiff_v

private lemma prodDiffs_step {n q : Nat} [Fact q.Prime]
    (hn : 2 ≤ n) (hn300 : n ≤ 300) (hq : 2 ≤ q) (hq8 : q ≤ 8000)
    (g : (ZMod q)[X]) (hgf : g ∣ selmer n q)
    (e hr acc : Nat)
    (hr_v : Valid n q hr) (hr_d : selmer n q ∣ (decode n q hr - X ^ (q ^ e))) (hacc : Valid n q acc) :
    let ctx := mkCtx n q
    let diff := swarModExact ctx.q ctx.mu ctx.mask28 ctx.ones ctx.hqOnes (hr + (q - 1) * B)
    let acc' := if acc == 1 then diff else mulMod ctx acc diff
    Valid n q acc' ∧
    ((g ∣ decode n q acc ∨ g ∣ X ^ (q ^ e) - X) → g ∣ decode n q acc') := by
  intro ctx diff acc'
  obtain ⟨hdiff_v, hdiff_d⟩ := pd_diff (e := e) hn hq hq8 hr_v hr_d
  obtain ⟨hv, hd⟩ := pd_acc_step hn hn300 hq hq8 g hgf acc diff hacc hdiff_v
  exact ⟨hv, fun hor => hd (hor.imp_right (pd_dvd_diff g hgf hdiff_d))⟩

private noncomputable def prodDiffs_sound_cert : PLift (∀ {n q : Nat} [Fact q.Prime],
    2 ≤ n → n ≤ 300 → 2 ≤ q → q ≤ 8000 →
    ∀ (ftab : List FrobOp), ValidFrobTab n q 1 ftab → n < 2 ^ ftab.length →
    ∀ (g : (ZMod q)[X]), g ∣ selmer n q →
    ∀ (pfs : List Nat) (acc : Nat), Valid n q acc →
    let ctx := mkCtx n q
    Valid n q (prodDiffs ctx ftab pfs acc) ∧
    ((g ∣ decode n q acc ∨ ∃ r ∈ pfs, g ∣ X ^ (q ^ (n / r)) - X) →
      g ∣ decode n q (prodDiffs ctx ftab pfs acc))) := chain applyFrob_sound_cert (by
  intro n q _ hn hn300 hq hq8 ftab htab hflen g hgf pfs acc hacc ctx
  have hB_valid := valid_B hn hq
  induction pfs generalizing acc with
  | nil =>
    simp only [prodDiffs, List.not_mem_nil, false_and, exists_false, or_false]
    exact ⟨hacc, id⟩
  | cons r rest ih =>
    simp only [prodDiffs, force_eq]
    have hnr_lt : n / r < 2 ^ ftab.length := lt_of_le_of_lt (Nat.div_le_self n r) hflen
    obtain ⟨hr_v, hr_d⟩ := applyFrob_sound hn hn300 hq hq8 ftab 1 (n / r) B htab hnr_lt hB_valid
    rw [one_mul, decode_B hn] at hr_d
    obtain ⟨hacc'_v, hacc'_dvd⟩ := prodDiffs_step hn hn300 hq hq8 g hgf (n / r)
      (applyFrob ctx ftab (n / r) B) acc hr_v hr_d hacc
    obtain ⟨hres_v, hres_d⟩ := ih _ hacc'_v
    refine ⟨hres_v, fun h => hres_d ?_⟩
    rcases h with hgacc | ⟨r', hr', hgr'⟩
    · exact Or.inl (hacc'_dvd (Or.inl hgacc))
    · simp only [List.mem_cons] at hr'
      rcases hr' with rfl | hmem
      · exact Or.inl (hacc'_dvd (Or.inr hgr'))
      · exact Or.inr ⟨r', hmem, hgr'⟩)

private lemma prodDiffs_sound {n q : Nat} [Fact q.Prime]
    (hn : 2 ≤ n) (hn300 : n ≤ 300) (hq : 2 ≤ q) (hq8 : q ≤ 8000)
    (ftab : List FrobOp) (htab : ValidFrobTab n q 1 ftab) (hflen : n < 2 ^ ftab.length)
    (g : (ZMod q)[X]) (hgf : g ∣ selmer n q)
    (pfs : List Nat) (acc : Nat) (hacc : Valid n q acc) :
    let ctx := mkCtx n q
    Valid n q (prodDiffs ctx ftab pfs acc) ∧
    ((g ∣ decode n q acc ∨ ∃ r ∈ pfs, g ∣ X ^ (q ^ (n / r)) - X) →
      g ∣ decode n q (prodDiffs ctx ftab pfs acc)) :=
  prodDiffs_sound_cert.down hn hn300 hq hq8 ftab htab hflen g hgf pfs acc hacc

private noncomputable def normFrobGo_sound_cert : PLift (∀ {n q : Nat} [Fact q.Prime],
    2 ≤ n → n ≤ 300 → 2 ≤ q → q ≤ 8000 →
    ∀ (g : (ZMod q)[X]), g ∣ selmer n q →
    ∀ (ftab : List FrobOp) (s e cur acc : Nat),
    ValidFrobTab n q s ftab → 0 < e → e < 2 ^ ftab.length →
    Valid n q cur → Valid n q acc → g ∣ decode n q cur →
    g ∣ decode n q (normFrobGo (mkCtx n q) ftab e cur acc)) := chain prodDiffs_sound_cert (by
  intro n q _ hn hn300 hq hq8 g hgf ftab s e cur acc htab he_pos he_lt hcur_v hacc_v hgcur
  set ctx := mkCtx n q
  induction ftab generalizing s e cur acc with
  | nil =>
    simp only [List.length_nil, pow_zero] at he_lt; omega
  | cons op rest ih =>
    simp only [normFrobGo]
    have hne : (e == 0) = false := beq_false_of_ne (by omega)
    simp only [hne, Bool.false_eq_true, ite_false, force_eq]
    obtain ⟨hop, hrest⟩ := htab
    set acc' := if e % 2 == 1 then (if acc == 1 then cur else mulMod ctx (evalFrob ctx op acc) cur) else acc
    have hacc'_v : Valid n q acc' := by
      dsimp only [acc']
      split_ifs
      · exact hcur_v
      · have hev := (evalFrob_sound hn hn300 hq hq8 s op hop acc hacc_v).1
        exact (mulMod_sound hn hn300 hq hq8 hev hcur_v).1
      · exact hacc_v
    by_cases he'0 : e / 2 = 0
    · simp only [he'0, beq_self_eq_true, ite_true]
      have hodd : e % 2 = 1 := by omega
      dsimp only [acc']
      simp only [hodd, beq_self_eq_true, ite_true]
      split_ifs
      · exact hgcur
      · have hev := (evalFrob_sound hn hn300 hq hq8 s op hop acc hacc_v).1
        have hm := (mulMod_sound hn hn300 hq hq8 hev hcur_v).2
        have hgm : g ∣ decode n q (evalFrob ctx op acc) * decode n q cur -
            decode n q (mulMod ctx (evalFrob ctx op acc) cur) := dvd_trans hgf hm
        have hprod : g ∣ decode n q (evalFrob ctx op acc) * decode n q cur :=
          dvd_mul_of_dvd_right hgcur _
        rw [← sub_sub_cancel (decode n q (evalFrob ctx op acc) * decode n q cur)
            (decode n q (mulMod ctx (evalFrob ctx op acc) cur))]
        exact dvd_sub hprod hgm
    · have hne' : (e / 2 == 0) = false := beq_false_of_ne he'0
      simp only [hne', Bool.false_eq_true, ite_false]
      have hcf_v := (evalFrob_sound hn hn300 hq hq8 s op hop cur hcur_v).1
      obtain ⟨hcur'_v, hcur'_d⟩ := mulMod_sound hn hn300 hq hq8 hcur_v hcf_v
      have hgcur' : g ∣ decode n q (mulMod ctx cur (evalFrob ctx op cur)) := by
        have hgm := dvd_trans hgf hcur'_d
        have hprod : g ∣ decode n q cur * decode n q (evalFrob ctx op cur) :=
          dvd_mul_of_dvd_left hgcur _
        rw [← sub_sub_cancel (decode n q cur * decode n q (evalFrob ctx op cur))
            (decode n q (mulMod ctx cur (evalFrob ctx op cur)))]
        exact dvd_sub hprod hgm
      have he'_lt : e / 2 < 2 ^ rest.length := by
        simp only [List.length_cons, pow_succ'] at he_lt; omega
      exact ih (2 * s) (e / 2) (mulMod ctx cur (evalFrob ctx op cur)) acc'
        hrest (by omega) he'_lt hcur'_v hacc'_v hgcur')

private lemma normFrobGo_sound {n q : Nat} [Fact q.Prime]
    (hn : 2 ≤ n) (hn300 : n ≤ 300) (hq : 2 ≤ q) (hq8 : q ≤ 8000)
    (g : (ZMod q)[X]) (hgf : g ∣ selmer n q)
    (ftab : List FrobOp) (s e cur acc : Nat)
    (htab : ValidFrobTab n q s ftab) (he_pos : 0 < e) (he_lt : e < 2 ^ ftab.length)
    (hcur_v : Valid n q cur) (hacc_v : Valid n q acc)
    (hgcur : g ∣ decode n q cur) :
    g ∣ decode n q (normFrobGo (mkCtx n q) ftab e cur acc) :=
  normFrobGo_sound_cert.down hn hn300 hq hq8 g hgf ftab s e cur acc htab he_pos he_lt hcur_v hacc_v hgcur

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

private lemma log2Ceil_spec {n : Nat} (hn : n ≤ 300) : n < 2 ^ log2Ceil (n + 1) := by
  have h := log2CeilGo_spec 12 (n + 1) 0 1 rfl (by omega)
  exact h

private noncomputable def irred_of_check_cert : PLift (∀ {n q : Nat} {pfs : List Nat},
    checkMeta n q pfs = true → checkIrred n q pfs = true →
    q.Prime ∧ 2 * q < n * (n + 3) ∧ Irreducible (X ^ n - X - 1 : (ZMod q)[X])) := chain normFrobGo_sound_cert (by
  intro n q pfs hmeta hirred
  simp only [checkMeta, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq] at hmeta
  obtain ⟨⟨⟨⟨⟨⟨hn1, hn300⟩, hq_prime_b⟩, hq8⟩, hq_bound⟩, hpfs_all⟩, hstrip⟩ := hmeta
  have hq_prime : q.Prime := isPrimeBool_sound hq_prime_b
  have : Fact q.Prime := ⟨hq_prime⟩
  have hq2 : 2 ≤ q := hq_prime.two_le
  have hn2 : 2 ≤ n := by omega
  refine ⟨hq_prime, hq_bound, ?_⟩
  simp only [checkIrred, force_eq] at hirred
  set ctx := mkCtx n q
  set xq := powMod ctx B q
  set ftab := frobTableGo ctx (log2Ceil (n + 1)) xq
  set xqn := applyFrob ctx ftab n B
  have hxqn : xqn = B := by
    by_contra hne
    have hbn : (xqn != B) = true := bne_iff_ne.mpr hne
    simp only [hbn, ite_true, Bool.false_eq_true] at hirred
  have hbn_false : (xqn != B) = false := by rw [hxqn, bne_self_eq_false]
  simp only [hbn_false, Bool.false_eq_true, ite_false, Bool.and_eq_true, decide_eq_true_eq] at hirred
  set bigG := prodDiffs ctx ftab pfs 1
  set nm := normFrobGo ctx ftab n bigG 1
  obtain ⟨hnm_pos, hnm_lt⟩ := hirred
  have hB_valid := valid_B hn2 hq2
  have h1_valid := valid_one (n := n) (q := q) (by omega) hq2
  obtain ⟨hxq_v, hxq_d⟩ := powModGo_sound hn2 hn300 hq2 hq8 18 B q 1 (by omega) hB_valid h1_valid
  rw [decode_one (by omega), one_mul, decode_B hn2] at hxq_d
  have hxq_d' : selmer n q ∣ (decode n q xq - X ^ q) := by
    have := dvd_neg.mpr hxq_d; rwa [neg_sub] at this
  obtain ⟨hflen, hftab⟩ := frobTableGo_sound hn2 hn300 hq2 hq8 (log2Ceil (n + 1)) 1 xq hxq_v (by rw [pow_one]; exact hxq_d')
  have hn_lt : n < 2 ^ ftab.length := by rw [hflen]; exact log2Ceil_spec hn300
  have hxn_dvd : selmer n q ∣ (X ^ (q ^ n) - X) := by
    have h := (applyFrob_sound hn2 hn300 hq2 hq8 ftab 1 n B hftab hn_lt hB_valid).2
    rw [one_mul, decode_B hn2, show applyFrob ctx ftab n B = B from hxqn, decode_B hn2] at h
    have := dvd_neg.mpr h; rwa [neg_sub] at this
  have hm : (selmer n q).natDegree = n := by
    have h₁ : (X ^ n - X : (ZMod q)[X]).natDegree = n := by
      rw [natDegree_sub_eq_left_of_natDegree_lt]
      · exact natDegree_X_pow n
      · rw [natDegree_X, natDegree_X_pow]; exact hn1
    rw [selmer, natDegree_sub_eq_left_of_natDegree_lt]
    · exact h₁
    · rw [natDegree_one, h₁]; exact Nat.zero_lt_of_lt hn1
  have hf_ne : selmer n q ≠ 0 := by intro e; rw [e, natDegree_zero] at hm; omega
  obtain ⟨g, hg, hd⟩ := exists_irreducible_of_natDegree_pos (show 0 < (selmer n q).natDegree by omega)
  have hgn : g.natDegree ∣ n := by
    apply hg.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X.mpr
    rw [Nat.card_zmod]
    exact dvd_trans hd hxn_dvd
  have hge : n ≤ g.natDegree := by
    by_contra hlt
    have hlt' : g.natDegree < n := Nat.lt_of_not_ge hlt
    have hdiv_gt : 1 < n / g.natDegree := by
      have hgpos : 0 < g.natDegree := hg.natDegree_pos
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
      have hnr : n / r = g.natDegree * k := by
        apply Nat.div_eq_of_eq_mul_left hr_prime.pos
        rw [← hmul]; ac_rfl
      exact hnr
    have hgx : g ∣ X ^ (q ^ (n / r)) - X := by
      have := hg.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X.mp hgdvd_nr
      rwa [Nat.card_zmod] at this
    obtain ⟨hbigG_v, hbigG_d⟩ := prodDiffs_sound hn2 hn300 hq2 hq8 ftab hftab hn_lt g hd pfs 1 h1_valid
    have hgbigG : g ∣ decode n q bigG := hbigG_d (Or.inr ⟨r, hr_mem, hgx⟩)
    have hgnm : g ∣ decode n q nm :=
      normFrobGo_sound hn2 hn300 hq2 hq8 g hd ftab 1 n bigG 1 hftab (by omega) hn_lt hbigG_v h1_valid hgbigG
    rw [decode_const (by omega) (by dsimp only [B]; omega)] at hgnm
    have hnm_ne : (nm : ZMod q) ≠ 0 := by
      intro hz
      have hdvd : q ∣ nm := (ZMod.natCast_eq_zero_iff nm q).mp hz
      have := Nat.le_of_dvd hnm_pos hdvd
      omega
    have hunit : IsUnit (C (nm : ZMod q)) := isUnit_C.mpr (isUnit_iff_ne_zero.mpr hnm_ne)
    exact hg.not_isUnit (isUnit_of_dvd_unit hgnm hunit)
  exact (associated_of_dvd_of_natDegree_le hd hf_ne (by rwa [hm])).irreducible_iff.mp hg)

theorem irred_of_check {n q : Nat} {pfs : List Nat}
    (hmeta : checkMeta n q pfs = true)
    (hirred : checkIrred n q pfs = true) :
    q.Prime ∧ 2 * q < n * (n + 3) ∧ Irreducible (X ^ n - X - 1 : (ZMod q)[X]) :=
  irred_of_check_cert.down hmeta hirred


private theorem not_pp {n p k : Nat} (hp : isPrimeBool p = true) (hk : 0 < k) (hpk : p ^ k = n)
    (h : ¬ IsPrimePow n) : False :=
  h ((isPrimePow_nat_iff n).mpr ⟨p, k, isPrimeBool_sound hp, hk, hpk⟩)

private noncomputable def block_0 : PLift (∀ n : Nat, 2 ≤ n → n ≤ 10 → ¬ IsPrimePow n →
    ∃ q : Nat, q.Prime ∧ 2 * q < n * (n + 3) ∧ Irreducible (X ^ n - X - 1 : (ZMod q)[X])) := chain irred_of_check_cert (by
  intro n hlo hhi hpp
  have hcases : n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (not_pp (p := 2) (k := 1) rfl (by omega) rfl hpp).elim
  · exact (not_pp (p := 3) (k := 1) rfl (by omega) rfl hpp).elim
  · exact (not_pp (p := 2) (k := 2) rfl (by omega) rfl hpp).elim
  · exact (not_pp (p := 5) (k := 1) rfl (by omega) rfl hpp).elim
  · exact ⟨2, irred_of_check (n := 6) (q := 2) (pfs := [2, 3]) rfl cert_6.down⟩
  · exact (not_pp (p := 7) (k := 1) rfl (by omega) rfl hpp).elim
  · exact (not_pp (p := 2) (k := 3) rfl (by omega) rfl hpp).elim
  · exact (not_pp (p := 3) (k := 2) rfl (by omega) rfl hpp).elim
  · exact ⟨17, irred_of_check (n := 10) (q := 17) (pfs := [2, 5]) rfl cert_10.down⟩
)

private noncomputable def block_1 : PLift (∀ n : Nat, 11 ≤ n → n ≤ 20 → ¬ IsPrimePow n →
    ∃ q : Nat, q.Prime ∧ 2 * q < n * (n + 3) ∧ Irreducible (X ^ n - X - 1 : (ZMod q)[X])) := chain block_0 (by
  intro n hlo hhi hpp
  have hcases : n = 11 ∨ n = 12 ∨ n = 13 ∨ n = 14 ∨ n = 15 ∨ n = 16 ∨ n = 17 ∨ n = 18 ∨ n = 19 ∨ n = 20 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (not_pp (p := 11) (k := 1) rfl (by omega) rfl hpp).elim
  · exact ⟨5, irred_of_check (n := 12) (q := 5) (pfs := [2, 3]) rfl cert_12.down⟩
  · exact (not_pp (p := 13) (k := 1) rfl (by omega) rfl hpp).elim
  · exact ⟨3, irred_of_check (n := 14) (q := 3) (pfs := [2, 7]) rfl cert_14.down⟩
  · exact ⟨2, irred_of_check (n := 15) (q := 2) (pfs := [3, 5]) rfl cert_15.down⟩
  · exact (not_pp (p := 2) (k := 4) rfl (by omega) rfl hpp).elim
  · exact (not_pp (p := 17) (k := 1) rfl (by omega) rfl hpp).elim
  · exact ⟨101, irred_of_check (n := 18) (q := 101) (pfs := [2, 3]) rfl cert_18.down⟩
  · exact (not_pp (p := 19) (k := 1) rfl (by omega) rfl hpp).elim
  · exact ⟨229, irred_of_check (n := 20) (q := 229) (pfs := [2, 5]) rfl cert_20.down⟩
)

private noncomputable def block_2 : PLift (∀ n : Nat, 21 ≤ n → n ≤ 30 → ¬ IsPrimePow n →
    ∃ q : Nat, q.Prime ∧ 2 * q < n * (n + 3) ∧ Irreducible (X ^ n - X - 1 : (ZMod q)[X])) := chain block_1 (by
  intro n hlo hhi hpp
  have hcases : n = 21 ∨ n = 22 ∨ n = 23 ∨ n = 24 ∨ n = 25 ∨ n = 26 ∨ n = 27 ∨ n = 28 ∨ n = 29 ∨ n = 30 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨5, irred_of_check (n := 21) (q := 5) (pfs := [3, 7]) rfl cert_21.down⟩
  · exact ⟨2, irred_of_check (n := 22) (q := 2) (pfs := [2, 11]) rfl cert_22.down⟩
  · exact (not_pp (p := 23) (k := 1) rfl (by omega) rfl hpp).elim
  · exact ⟨23, irred_of_check (n := 24) (q := 23) (pfs := [2, 3]) rfl cert_24.down⟩
  · exact (not_pp (p := 5) (k := 2) rfl (by omega) rfl hpp).elim
  · exact ⟨107, irred_of_check (n := 26) (q := 107) (pfs := [2, 13]) rfl cert_26.down⟩
  · exact (not_pp (p := 3) (k := 3) rfl (by omega) rfl hpp).elim
  · exact ⟨2, irred_of_check (n := 28) (q := 2) (pfs := [2, 7]) rfl cert_28.down⟩
  · exact (not_pp (p := 29) (k := 1) rfl (by omega) rfl hpp).elim
  · exact ⟨2, irred_of_check (n := 30) (q := 2) (pfs := [2, 3, 5]) rfl cert_30.down⟩
)

private noncomputable def block_3 : PLift (∀ n : Nat, 31 ≤ n → n ≤ 40 → ¬ IsPrimePow n →
    ∃ q : Nat, q.Prime ∧ 2 * q < n * (n + 3) ∧ Irreducible (X ^ n - X - 1 : (ZMod q)[X])) := chain block_2 (by
  intro n hlo hhi hpp
  have hcases : n = 31 ∨ n = 32 ∨ n = 33 ∨ n = 34 ∨ n = 35 ∨ n = 36 ∨ n = 37 ∨ n = 38 ∨ n = 39 ∨ n = 40 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (not_pp (p := 31) (k := 1) rfl (by omega) rfl hpp).elim
  · exact (not_pp (p := 2) (k := 5) rfl (by omega) rfl hpp).elim
  · exact ⟨197, irred_of_check (n := 33) (q := 197) (pfs := [3, 11]) rfl cert_33.down⟩
  · exact ⟨107, irred_of_check (n := 34) (q := 107) (pfs := [2, 17]) rfl cert_34.down⟩
  · exact ⟨73, irred_of_check (n := 35) (q := 73) (pfs := [5, 7]) rfl cert_35.down⟩
  · exact ⟨37, irred_of_check (n := 36) (q := 37) (pfs := [2, 3]) rfl cert_36.down⟩
  · exact (not_pp (p := 37) (k := 1) rfl (by omega) rfl hpp).elim
  · exact ⟨59, irred_of_check (n := 38) (q := 59) (pfs := [2, 19]) rfl cert_38.down⟩
  · exact ⟨233, irred_of_check (n := 39) (q := 233) (pfs := [3, 13]) rfl cert_39.down⟩
  · exact ⟨3, irred_of_check (n := 40) (q := 3) (pfs := [2, 5]) rfl cert_40.down⟩
)

private noncomputable def block_4 : PLift (∀ n : Nat, 41 ≤ n → n ≤ 50 → ¬ IsPrimePow n →
    ∃ q : Nat, q.Prime ∧ 2 * q < n * (n + 3) ∧ Irreducible (X ^ n - X - 1 : (ZMod q)[X])) := chain block_3 (by
  intro n hlo hhi hpp
  have hcases : n = 41 ∨ n = 42 ∨ n = 43 ∨ n = 44 ∨ n = 45 ∨ n = 46 ∨ n = 47 ∨ n = 48 ∨ n = 49 ∨ n = 50 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (not_pp (p := 41) (k := 1) rfl (by omega) rfl hpp).elim
  · exact ⟨7, irred_of_check (n := 42) (q := 7) (pfs := [2, 3, 7]) rfl cert_42.down⟩
  · exact (not_pp (p := 43) (k := 1) rfl (by omega) rfl hpp).elim
  · exact ⟨43, irred_of_check (n := 44) (q := 43) (pfs := [2, 11]) rfl cert_44.down⟩
  · exact ⟨5, irred_of_check (n := 45) (q := 5) (pfs := [3, 5]) rfl cert_45.down⟩
  · exact ⟨2, irred_of_check (n := 46) (q := 2) (pfs := [2, 23]) rfl cert_46.down⟩
  · exact (not_pp (p := 47) (k := 1) rfl (by omega) rfl hpp).elim
  · exact ⟨269, irred_of_check (n := 48) (q := 269) (pfs := [2, 3]) rfl cert_48.down⟩
  · exact (not_pp (p := 7) (k := 2) rfl (by omega) rfl hpp).elim
  · exact ⟨43, irred_of_check (n := 50) (q := 43) (pfs := [2, 5]) rfl cert_50.down⟩
)

private noncomputable def block_5 : PLift (∀ n : Nat, 51 ≤ n → n ≤ 60 → ¬ IsPrimePow n →
    ∃ q : Nat, q.Prime ∧ 2 * q < n * (n + 3) ∧ Irreducible (X ^ n - X - 1 : (ZMod q)[X])) := chain block_4 (by
  intro n hlo hhi hpp
  have hcases : n = 51 ∨ n = 52 ∨ n = 53 ∨ n = 54 ∨ n = 55 ∨ n = 56 ∨ n = 57 ∨ n = 58 ∨ n = 59 ∨ n = 60 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨3, irred_of_check (n := 51) (q := 3) (pfs := [3, 17]) rfl cert_51.down⟩
  · exact ⟨53, irred_of_check (n := 52) (q := 53) (pfs := [2, 13]) rfl cert_52.down⟩
  · exact (not_pp (p := 53) (k := 1) rfl (by omega) rfl hpp).elim
  · exact ⟨3, irred_of_check (n := 54) (q := 3) (pfs := [2, 3]) rfl cert_54.down⟩
  · exact ⟨643, irred_of_check (n := 55) (q := 643) (pfs := [5, 11]) rfl cert_55.down⟩
  · exact ⟨13, irred_of_check (n := 56) (q := 13) (pfs := [2, 7]) rfl cert_56.down⟩
  · exact ⟨5, irred_of_check (n := 57) (q := 5) (pfs := [3, 19]) rfl cert_57.down⟩
  · exact ⟨151, irred_of_check (n := 58) (q := 151) (pfs := [2, 29]) rfl cert_58.down⟩
  · exact (not_pp (p := 59) (k := 1) rfl (by omega) rfl hpp).elim
  · exact ⟨2, irred_of_check (n := 60) (q := 2) (pfs := [2, 3, 5]) rfl cert_60.down⟩
)

private noncomputable def block_6 : PLift (∀ n : Nat, 61 ≤ n → n ≤ 70 → ¬ IsPrimePow n →
    ∃ q : Nat, q.Prime ∧ 2 * q < n * (n + 3) ∧ Irreducible (X ^ n - X - 1 : (ZMod q)[X])) := chain block_5 (by
  intro n hlo hhi hpp
  have hcases : n = 61 ∨ n = 62 ∨ n = 63 ∨ n = 64 ∨ n = 65 ∨ n = 66 ∨ n = 67 ∨ n = 68 ∨ n = 69 ∨ n = 70 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (not_pp (p := 61) (k := 1) rfl (by omega) rfl hpp).elim
  · exact ⟨13, irred_of_check (n := 62) (q := 13) (pfs := [2, 31]) rfl cert_62.down⟩
  · exact ⟨2, irred_of_check (n := 63) (q := 2) (pfs := [3, 7]) rfl cert_63.down⟩
  · exact (not_pp (p := 2) (k := 6) rfl (by omega) rfl hpp).elim
  · exact ⟨383, irred_of_check (n := 65) (q := 383) (pfs := [5, 13]) rfl cert_65.down⟩
  · exact ⟨331, irred_of_check (n := 66) (q := 331) (pfs := [2, 3, 11]) rfl cert_66.down⟩
  · exact (not_pp (p := 67) (k := 1) rfl (by omega) rfl hpp).elim
  · exact ⟨67, irred_of_check (n := 68) (q := 67) (pfs := [2, 17]) rfl cert_68.down⟩
  · exact ⟨461, irred_of_check (n := 69) (q := 461) (pfs := [3, 23]) rfl cert_69.down⟩
  · exact ⟨151, irred_of_check (n := 70) (q := 151) (pfs := [2, 5, 7]) rfl cert_70.down⟩
)

private noncomputable def block_7 : PLift (∀ n : Nat, 71 ≤ n → n ≤ 80 → ¬ IsPrimePow n →
    ∃ q : Nat, q.Prime ∧ 2 * q < n * (n + 3) ∧ Irreducible (X ^ n - X - 1 : (ZMod q)[X])) := chain block_6 (by
  intro n hlo hhi hpp
  have hcases : n = 71 ∨ n = 72 ∨ n = 73 ∨ n = 74 ∨ n = 75 ∨ n = 76 ∨ n = 77 ∨ n = 78 ∨ n = 79 ∨ n = 80 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (not_pp (p := 71) (k := 1) rfl (by omega) rfl hpp).elim
  · exact ⟨1151, irred_of_check (n := 72) (q := 1151) (pfs := [2, 3]) rfl cert_72.down⟩
  · exact (not_pp (p := 73) (k := 1) rfl (by omega) rfl hpp).elim
  · exact ⟨397, irred_of_check (n := 74) (q := 397) (pfs := [2, 37]) rfl cert_74.down⟩
  · exact ⟨11, irred_of_check (n := 75) (q := 11) (pfs := [3, 5]) rfl cert_75.down⟩
  · exact ⟨617, irred_of_check (n := 76) (q := 617) (pfs := [2, 19]) rfl cert_76.down⟩
  · exact ⟨13, irred_of_check (n := 77) (q := 13) (pfs := [7, 11]) rfl cert_77.down⟩
  · exact ⟨541, irred_of_check (n := 78) (q := 541) (pfs := [2, 3, 13]) rfl cert_78.down⟩
  · exact (not_pp (p := 79) (k := 1) rfl (by omega) rfl hpp).elim
  · exact ⟨263, irred_of_check (n := 80) (q := 263) (pfs := [2, 5]) rfl cert_80.down⟩
)

private noncomputable def block_8 : PLift (∀ n : Nat, 81 ≤ n → n ≤ 90 → ¬ IsPrimePow n →
    ∃ q : Nat, q.Prime ∧ 2 * q < n * (n + 3) ∧ Irreducible (X ^ n - X - 1 : (ZMod q)[X])) := chain block_7 (by
  intro n hlo hhi hpp
  have hcases : n = 81 ∨ n = 82 ∨ n = 83 ∨ n = 84 ∨ n = 85 ∨ n = 86 ∨ n = 87 ∨ n = 88 ∨ n = 89 ∨ n = 90 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (not_pp (p := 3) (k := 4) rfl (by omega) rfl hpp).elim
  · exact ⟨2389, irred_of_check (n := 82) (q := 2389) (pfs := [2, 41]) rfl cert_82.down⟩
  · exact (not_pp (p := 83) (k := 1) rfl (by omega) rfl hpp).elim
  · exact ⟨43, irred_of_check (n := 84) (q := 43) (pfs := [2, 3, 7]) rfl cert_84.down⟩
  · exact ⟨317, irred_of_check (n := 85) (q := 317) (pfs := [5, 17]) rfl cert_85.down⟩
  · exact ⟨139, irred_of_check (n := 86) (q := 139) (pfs := [2, 43]) rfl cert_86.down⟩
  · exact ⟨137, irred_of_check (n := 87) (q := 137) (pfs := [3, 29]) rfl cert_87.down⟩
  · exact ⟨37, irred_of_check (n := 88) (q := 37) (pfs := [2, 11]) rfl cert_88.down⟩
  · exact (not_pp (p := 89) (k := 1) rfl (by omega) rfl hpp).elim
  · exact ⟨151, irred_of_check (n := 90) (q := 151) (pfs := [2, 3, 5]) rfl cert_90.down⟩
)

private noncomputable def block_9 : PLift (∀ n : Nat, 91 ≤ n → n ≤ 100 → ¬ IsPrimePow n →
    ∃ q : Nat, q.Prime ∧ 2 * q < n * (n + 3) ∧ Irreducible (X ^ n - X - 1 : (ZMod q)[X])) := chain block_8 (by
  intro n hlo hhi hpp
  have hcases : n = 91 ∨ n = 92 ∨ n = 93 ∨ n = 94 ∨ n = 95 ∨ n = 96 ∨ n = 97 ∨ n = 98 ∨ n = 99 ∨ n = 100 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨19, irred_of_check (n := 91) (q := 19) (pfs := [7, 13]) rfl cert_91.down⟩
  · exact ⟨239, irred_of_check (n := 92) (q := 239) (pfs := [2, 23]) rfl cert_92.down⟩
  · exact ⟨167, irred_of_check (n := 93) (q := 167) (pfs := [3, 31]) rfl cert_93.down⟩
  · exact ⟨89, irred_of_check (n := 94) (q := 89) (pfs := [2, 47]) rfl cert_94.down⟩
  · exact ⟨277, irred_of_check (n := 95) (q := 277) (pfs := [5, 19]) rfl cert_95.down⟩
  · exact ⟨79, irred_of_check (n := 96) (q := 79) (pfs := [2, 3]) rfl cert_96.down⟩
  · exact (not_pp (p := 97) (k := 1) rfl (by omega) rfl hpp).elim
  · exact ⟨631, irred_of_check (n := 98) (q := 631) (pfs := [2, 7]) rfl cert_98.down⟩
  · exact ⟨2521, irred_of_check (n := 99) (q := 2521) (pfs := [3, 11]) rfl cert_99.down⟩
  · exact ⟨431, irred_of_check (n := 100) (q := 431) (pfs := [2, 5]) rfl cert_100.down⟩
)

private noncomputable def block_10 : PLift (∀ n : Nat, 101 ≤ n → n ≤ 110 → ¬ IsPrimePow n →
    ∃ q : Nat, q.Prime ∧ 2 * q < n * (n + 3) ∧ Irreducible (X ^ n - X - 1 : (ZMod q)[X])) := chain block_9 (by
  intro n hlo hhi hpp
  have hcases : n = 101 ∨ n = 102 ∨ n = 103 ∨ n = 104 ∨ n = 105 ∨ n = 106 ∨ n = 107 ∨ n = 108 ∨ n = 109 ∨ n = 110 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (not_pp (p := 101) (k := 1) rfl (by omega) rfl hpp).elim
  · exact ⟨433, irred_of_check (n := 102) (q := 433) (pfs := [2, 3, 17]) rfl cert_102.down⟩
  · exact (not_pp (p := 103) (k := 1) rfl (by omega) rfl hpp).elim
  · exact ⟨43, irred_of_check (n := 104) (q := 43) (pfs := [2, 13]) rfl cert_104.down⟩
  · exact ⟨353, irred_of_check (n := 105) (q := 353) (pfs := [3, 5, 7]) rfl cert_105.down⟩
  · exact ⟨281, irred_of_check (n := 106) (q := 281) (pfs := [2, 53]) rfl cert_106.down⟩
  · exact (not_pp (p := 107) (k := 1) rfl (by omega) rfl hpp).elim
  · exact ⟨673, irred_of_check (n := 108) (q := 673) (pfs := [2, 3]) rfl cert_108.down⟩
  · exact (not_pp (p := 109) (k := 1) rfl (by omega) rfl hpp).elim
  · exact ⟨29, irred_of_check (n := 110) (q := 29) (pfs := [2, 5, 11]) rfl cert_110.down⟩
)

private noncomputable def block_11 : PLift (∀ n : Nat, 111 ≤ n → n ≤ 120 → ¬ IsPrimePow n →
    ∃ q : Nat, q.Prime ∧ 2 * q < n * (n + 3) ∧ Irreducible (X ^ n - X - 1 : (ZMod q)[X])) := chain block_10 (by
  intro n hlo hhi hpp
  have hcases : n = 111 ∨ n = 112 ∨ n = 113 ∨ n = 114 ∨ n = 115 ∨ n = 116 ∨ n = 117 ∨ n = 118 ∨ n = 119 ∨ n = 120 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨113, irred_of_check (n := 111) (q := 113) (pfs := [3, 37]) rfl cert_111.down⟩
  · exact ⟨1223, irred_of_check (n := 112) (q := 1223) (pfs := [2, 7]) rfl cert_112.down⟩
  · exact (not_pp (p := 113) (k := 1) rfl (by omega) rfl hpp).elim
  · exact ⟨743, irred_of_check (n := 114) (q := 743) (pfs := [2, 3, 19]) rfl cert_114.down⟩
  · exact ⟨149, irred_of_check (n := 115) (q := 149) (pfs := [5, 23]) rfl cert_115.down⟩
  · exact ⟨73, irred_of_check (n := 116) (q := 73) (pfs := [2, 29]) rfl cert_116.down⟩
  · exact ⟨523, irred_of_check (n := 117) (q := 523) (pfs := [3, 13]) rfl cert_117.down⟩
  · exact ⟨103, irred_of_check (n := 118) (q := 103) (pfs := [2, 59]) rfl cert_118.down⟩
  · exact ⟨467, irred_of_check (n := 119) (q := 467) (pfs := [7, 17]) rfl cert_119.down⟩
  · exact ⟨211, irred_of_check (n := 120) (q := 211) (pfs := [2, 3, 5]) rfl cert_120.down⟩
)

private noncomputable def block_12 : PLift (∀ n : Nat, 121 ≤ n → n ≤ 130 → ¬ IsPrimePow n →
    ∃ q : Nat, q.Prime ∧ 2 * q < n * (n + 3) ∧ Irreducible (X ^ n - X - 1 : (ZMod q)[X])) := chain block_11 (by
  intro n hlo hhi hpp
  have hcases : n = 121 ∨ n = 122 ∨ n = 123 ∨ n = 124 ∨ n = 125 ∨ n = 126 ∨ n = 127 ∨ n = 128 ∨ n = 129 ∨ n = 130 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (not_pp (p := 11) (k := 2) rfl (by omega) rfl hpp).elim
  · exact ⟨239, irred_of_check (n := 122) (q := 239) (pfs := [2, 61]) rfl cert_122.down⟩
  · exact ⟨149, irred_of_check (n := 123) (q := 149) (pfs := [3, 41]) rfl cert_123.down⟩
  · exact ⟨5, irred_of_check (n := 124) (q := 5) (pfs := [2, 31]) rfl cert_124.down⟩
  · exact (not_pp (p := 5) (k := 3) rfl (by omega) rfl hpp).elim
  · exact ⟨241, irred_of_check (n := 126) (q := 241) (pfs := [2, 3, 7]) rfl cert_126.down⟩
  · exact (not_pp (p := 127) (k := 1) rfl (by omega) rfl hpp).elim
  · exact (not_pp (p := 2) (k := 7) rfl (by omega) rfl hpp).elim
  · exact ⟨311, irred_of_check (n := 129) (q := 311) (pfs := [3, 43]) rfl cert_129.down⟩
  · exact ⟨1289, irred_of_check (n := 130) (q := 1289) (pfs := [2, 5, 13]) rfl cert_130.down⟩
)

private noncomputable def block_13 : PLift (∀ n : Nat, 131 ≤ n → n ≤ 140 → ¬ IsPrimePow n →
    ∃ q : Nat, q.Prime ∧ 2 * q < n * (n + 3) ∧ Irreducible (X ^ n - X - 1 : (ZMod q)[X])) := chain block_12 (by
  intro n hlo hhi hpp
  have hcases : n = 131 ∨ n = 132 ∨ n = 133 ∨ n = 134 ∨ n = 135 ∨ n = 136 ∨ n = 137 ∨ n = 138 ∨ n = 139 ∨ n = 140 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (not_pp (p := 131) (k := 1) rfl (by omega) rfl hpp).elim
  · exact ⟨41, irred_of_check (n := 132) (q := 41) (pfs := [2, 3, 11]) rfl cert_132.down⟩
  · exact ⟨67, irred_of_check (n := 133) (q := 67) (pfs := [7, 19]) rfl cert_133.down⟩
  · exact ⟨337, irred_of_check (n := 134) (q := 337) (pfs := [2, 67]) rfl cert_134.down⟩
  · exact ⟨1637, irred_of_check (n := 135) (q := 1637) (pfs := [3, 5]) rfl cert_135.down⟩
  · exact ⟨11, irred_of_check (n := 136) (q := 11) (pfs := [2, 17]) rfl cert_136.down⟩
  · exact (not_pp (p := 137) (k := 1) rfl (by omega) rfl hpp).elim
  · exact ⟨1867, irred_of_check (n := 138) (q := 1867) (pfs := [2, 3, 23]) rfl cert_138.down⟩
  · exact (not_pp (p := 139) (k := 1) rfl (by omega) rfl hpp).elim
  · exact ⟨41, irred_of_check (n := 140) (q := 41) (pfs := [2, 5, 7]) rfl cert_140.down⟩
)

private noncomputable def block_14 : PLift (∀ n : Nat, 141 ≤ n → n ≤ 150 → ¬ IsPrimePow n →
    ∃ q : Nat, q.Prime ∧ 2 * q < n * (n + 3) ∧ Irreducible (X ^ n - X - 1 : (ZMod q)[X])) := chain block_13 (by
  intro n hlo hhi hpp
  have hcases : n = 141 ∨ n = 142 ∨ n = 143 ∨ n = 144 ∨ n = 145 ∨ n = 146 ∨ n = 147 ∨ n = 148 ∨ n = 149 ∨ n = 150 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨397, irred_of_check (n := 141) (q := 397) (pfs := [3, 47]) rfl cert_141.down⟩
  · exact ⟨7529, irred_of_check (n := 142) (q := 7529) (pfs := [2, 71]) rfl cert_142.down⟩
  · exact ⟨199, irred_of_check (n := 143) (q := 199) (pfs := [11, 13]) rfl cert_143.down⟩
  · exact ⟨4049, irred_of_check (n := 144) (q := 4049) (pfs := [2, 3]) rfl cert_144.down⟩
  · exact ⟨607, irred_of_check (n := 145) (q := 607) (pfs := [5, 29]) rfl cert_145.down⟩
  · exact ⟨157, irred_of_check (n := 146) (q := 157) (pfs := [2, 73]) rfl cert_146.down⟩
  · exact ⟨97, irred_of_check (n := 147) (q := 97) (pfs := [3, 7]) rfl cert_147.down⟩
  · exact ⟨3049, irred_of_check (n := 148) (q := 3049) (pfs := [2, 37]) rfl cert_148.down⟩
  · exact (not_pp (p := 149) (k := 1) rfl (by omega) rfl hpp).elim
  · exact ⟨193, irred_of_check (n := 150) (q := 193) (pfs := [2, 3, 5]) rfl cert_150.down⟩
)

private noncomputable def block_15 : PLift (∀ n : Nat, 151 ≤ n → n ≤ 160 → ¬ IsPrimePow n →
    ∃ q : Nat, q.Prime ∧ 2 * q < n * (n + 3) ∧ Irreducible (X ^ n - X - 1 : (ZMod q)[X])) := chain block_14 (by
  intro n hlo hhi hpp
  have hcases : n = 151 ∨ n = 152 ∨ n = 153 ∨ n = 154 ∨ n = 155 ∨ n = 156 ∨ n = 157 ∨ n = 158 ∨ n = 159 ∨ n = 160 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (not_pp (p := 151) (k := 1) rfl (by omega) rfl hpp).elim
  · exact ⟨149, irred_of_check (n := 152) (q := 149) (pfs := [2, 19]) rfl cert_152.down⟩
  · exact ⟨2, irred_of_check (n := 153) (q := 2) (pfs := [3, 17]) rfl cert_153.down⟩
  · exact ⟨401, irred_of_check (n := 154) (q := 401) (pfs := [2, 7, 11]) rfl cert_154.down⟩
  · exact ⟨83, irred_of_check (n := 155) (q := 83) (pfs := [5, 31]) rfl cert_155.down⟩
  · exact ⟨1201, irred_of_check (n := 156) (q := 1201) (pfs := [2, 3, 13]) rfl cert_156.down⟩
  · exact (not_pp (p := 157) (k := 1) rfl (by omega) rfl hpp).elim
  · exact ⟨487, irred_of_check (n := 158) (q := 487) (pfs := [2, 79]) rfl cert_158.down⟩
  · exact ⟨743, irred_of_check (n := 159) (q := 743) (pfs := [3, 53]) rfl cert_159.down⟩
  · exact ⟨1423, irred_of_check (n := 160) (q := 1423) (pfs := [2, 5]) rfl cert_160.down⟩
)

private noncomputable def block_16 : PLift (∀ n : Nat, 161 ≤ n → n ≤ 170 → ¬ IsPrimePow n →
    ∃ q : Nat, q.Prime ∧ 2 * q < n * (n + 3) ∧ Irreducible (X ^ n - X - 1 : (ZMod q)[X])) := chain block_15 (by
  intro n hlo hhi hpp
  have hcases : n = 161 ∨ n = 162 ∨ n = 163 ∨ n = 164 ∨ n = 165 ∨ n = 166 ∨ n = 167 ∨ n = 168 ∨ n = 169 ∨ n = 170 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨337, irred_of_check (n := 161) (q := 337) (pfs := [7, 23]) rfl cert_161.down⟩
  · exact ⟨509, irred_of_check (n := 162) (q := 509) (pfs := [2, 3]) rfl cert_162.down⟩
  · exact (not_pp (p := 163) (k := 1) rfl (by omega) rfl hpp).elim
  · exact ⟨163, irred_of_check (n := 164) (q := 163) (pfs := [2, 41]) rfl cert_164.down⟩
  · exact ⟨829, irred_of_check (n := 165) (q := 829) (pfs := [3, 5, 11]) rfl cert_165.down⟩
  · exact ⟨643, irred_of_check (n := 166) (q := 643) (pfs := [2, 83]) rfl cert_166.down⟩
  · exact (not_pp (p := 167) (k := 1) rfl (by omega) rfl hpp).elim
  · exact ⟨17, irred_of_check (n := 168) (q := 17) (pfs := [2, 3, 7]) rfl cert_168.down⟩
  · exact (not_pp (p := 13) (k := 2) rfl (by omega) rfl hpp).elim
  · exact ⟨499, irred_of_check (n := 170) (q := 499) (pfs := [2, 5, 17]) rfl cert_170.down⟩
)

private noncomputable def block_17 : PLift (∀ n : Nat, 171 ≤ n → n ≤ 180 → ¬ IsPrimePow n →
    ∃ q : Nat, q.Prime ∧ 2 * q < n * (n + 3) ∧ Irreducible (X ^ n - X - 1 : (ZMod q)[X])) := chain block_16 (by
  intro n hlo hhi hpp
  have hcases : n = 171 ∨ n = 172 ∨ n = 173 ∨ n = 174 ∨ n = 175 ∨ n = 176 ∨ n = 177 ∨ n = 178 ∨ n = 179 ∨ n = 180 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨2089, irred_of_check (n := 171) (q := 2089) (pfs := [3, 19]) rfl cert_171.down⟩
  · exact ⟨2, irred_of_check (n := 172) (q := 2) (pfs := [2, 43]) rfl cert_172.down⟩
  · exact (not_pp (p := 173) (k := 1) rfl (by omega) rfl hpp).elim
  · exact ⟨223, irred_of_check (n := 174) (q := 223) (pfs := [2, 3, 29]) rfl cert_174.down⟩
  · exact ⟨137, irred_of_check (n := 175) (q := 137) (pfs := [5, 7]) rfl cert_175.down⟩
  · exact ⟨241, irred_of_check (n := 176) (q := 241) (pfs := [2, 11]) rfl cert_176.down⟩
  · exact ⟨2647, irred_of_check (n := 177) (q := 2647) (pfs := [3, 59]) rfl cert_177.down⟩
  · exact ⟨419, irred_of_check (n := 178) (q := 419) (pfs := [2, 89]) rfl cert_178.down⟩
  · exact (not_pp (p := 179) (k := 1) rfl (by omega) rfl hpp).elim
  · exact ⟨223, irred_of_check (n := 180) (q := 223) (pfs := [2, 3, 5]) rfl cert_180.down⟩
)

private noncomputable def block_18 : PLift (∀ n : Nat, 181 ≤ n → n ≤ 190 → ¬ IsPrimePow n →
    ∃ q : Nat, q.Prime ∧ 2 * q < n * (n + 3) ∧ Irreducible (X ^ n - X - 1 : (ZMod q)[X])) := chain block_17 (by
  intro n hlo hhi hpp
  have hcases : n = 181 ∨ n = 182 ∨ n = 183 ∨ n = 184 ∨ n = 185 ∨ n = 186 ∨ n = 187 ∨ n = 188 ∨ n = 189 ∨ n = 190 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (not_pp (p := 181) (k := 1) rfl (by omega) rfl hpp).elim
  · exact ⟨83, irred_of_check (n := 182) (q := 83) (pfs := [2, 7, 13]) rfl cert_182.down⟩
  · exact ⟨359, irred_of_check (n := 183) (q := 359) (pfs := [3, 61]) rfl cert_183.down⟩
  · exact ⟨883, irred_of_check (n := 184) (q := 883) (pfs := [2, 23]) rfl cert_184.down⟩
  · exact ⟨167, irred_of_check (n := 185) (q := 167) (pfs := [5, 37]) rfl cert_185.down⟩
  · exact ⟨2213, irred_of_check (n := 186) (q := 2213) (pfs := [2, 3, 31]) rfl cert_186.down⟩
  · exact ⟨1831, irred_of_check (n := 187) (q := 1831) (pfs := [11, 17]) rfl cert_187.down⟩
  · exact ⟨6247, irred_of_check (n := 188) (q := 6247) (pfs := [2, 47]) rfl cert_188.down⟩
  · exact ⟨2969, irred_of_check (n := 189) (q := 2969) (pfs := [3, 7]) rfl cert_189.down⟩
  · exact ⟨2099, irred_of_check (n := 190) (q := 2099) (pfs := [2, 5, 19]) rfl cert_190.down⟩
)

private noncomputable def block_19 : PLift (∀ n : Nat, 191 ≤ n → n ≤ 200 → ¬ IsPrimePow n →
    ∃ q : Nat, q.Prime ∧ 2 * q < n * (n + 3) ∧ Irreducible (X ^ n - X - 1 : (ZMod q)[X])) := chain block_18 (by
  intro n hlo hhi hpp
  have hcases : n = 191 ∨ n = 192 ∨ n = 193 ∨ n = 194 ∨ n = 195 ∨ n = 196 ∨ n = 197 ∨ n = 198 ∨ n = 199 ∨ n = 200 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (not_pp (p := 191) (k := 1) rfl (by omega) rfl hpp).elim
  · exact ⟨2377, irred_of_check (n := 192) (q := 2377) (pfs := [2, 3]) rfl cert_192.down⟩
  · exact (not_pp (p := 193) (k := 1) rfl (by omega) rfl hpp).elim
  · exact ⟨1987, irred_of_check (n := 194) (q := 1987) (pfs := [2, 97]) rfl cert_194.down⟩
  · exact ⟨197, irred_of_check (n := 195) (q := 197) (pfs := [3, 5, 13]) rfl cert_195.down⟩
  · exact ⟨1879, irred_of_check (n := 196) (q := 1879) (pfs := [2, 7]) rfl cert_196.down⟩
  · exact (not_pp (p := 197) (k := 1) rfl (by omega) rfl hpp).elim
  · exact ⟨1051, irred_of_check (n := 198) (q := 1051) (pfs := [2, 3, 11]) rfl cert_198.down⟩
  · exact (not_pp (p := 199) (k := 1) rfl (by omega) rfl hpp).elim
  · exact ⟨433, irred_of_check (n := 200) (q := 433) (pfs := [2, 5]) rfl cert_200.down⟩
)

private noncomputable def block_20 : PLift (∀ n : Nat, 201 ≤ n → n ≤ 210 → ¬ IsPrimePow n →
    ∃ q : Nat, q.Prime ∧ 2 * q < n * (n + 3) ∧ Irreducible (X ^ n - X - 1 : (ZMod q)[X])) := chain block_19 (by
  intro n hlo hhi hpp
  have hcases : n = 201 ∨ n = 202 ∨ n = 203 ∨ n = 204 ∨ n = 205 ∨ n = 206 ∨ n = 207 ∨ n = 208 ∨ n = 209 ∨ n = 210 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨43, irred_of_check (n := 201) (q := 43) (pfs := [3, 67]) rfl cert_201.down⟩
  · exact ⟨619, irred_of_check (n := 202) (q := 619) (pfs := [2, 101]) rfl cert_202.down⟩
  · exact ⟨1259, irred_of_check (n := 203) (q := 1259) (pfs := [7, 29]) rfl cert_203.down⟩
  · exact ⟨151, irred_of_check (n := 204) (q := 151) (pfs := [2, 3, 17]) rfl cert_204.down⟩
  · exact ⟨293, irred_of_check (n := 205) (q := 293) (pfs := [5, 41]) rfl cert_205.down⟩
  · exact ⟨1307, irred_of_check (n := 206) (q := 1307) (pfs := [2, 103]) rfl cert_206.down⟩
  · exact ⟨5443, irred_of_check (n := 207) (q := 5443) (pfs := [3, 23]) rfl cert_207.down⟩
  · exact ⟨23, irred_of_check (n := 208) (q := 23) (pfs := [2, 13]) rfl cert_208.down⟩
  · exact ⟨811, irred_of_check (n := 209) (q := 811) (pfs := [11, 19]) rfl cert_209.down⟩
  · exact ⟨1999, irred_of_check (n := 210) (q := 1999) (pfs := [2, 3, 5, 7]) rfl cert_210.down⟩
)

private noncomputable def block_21 : PLift (∀ n : Nat, 211 ≤ n → n ≤ 220 → ¬ IsPrimePow n →
    ∃ q : Nat, q.Prime ∧ 2 * q < n * (n + 3) ∧ Irreducible (X ^ n - X - 1 : (ZMod q)[X])) := chain block_20 (by
  intro n hlo hhi hpp
  have hcases : n = 211 ∨ n = 212 ∨ n = 213 ∨ n = 214 ∨ n = 215 ∨ n = 216 ∨ n = 217 ∨ n = 218 ∨ n = 219 ∨ n = 220 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (not_pp (p := 211) (k := 1) rfl (by omega) rfl hpp).elim
  · exact ⟨59, irred_of_check (n := 212) (q := 59) (pfs := [2, 53]) rfl cert_212.down⟩
  · exact ⟨509, irred_of_check (n := 213) (q := 509) (pfs := [3, 71]) rfl cert_213.down⟩
  · exact ⟨1097, irred_of_check (n := 214) (q := 1097) (pfs := [2, 107]) rfl cert_214.down⟩
  · exact ⟨659, irred_of_check (n := 215) (q := 659) (pfs := [5, 43]) rfl cert_215.down⟩
  · exact ⟨2311, irred_of_check (n := 216) (q := 2311) (pfs := [2, 3]) rfl cert_216.down⟩
  · exact ⟨2087, irred_of_check (n := 217) (q := 2087) (pfs := [7, 31]) rfl cert_217.down⟩
  · exact ⟨271, irred_of_check (n := 218) (q := 271) (pfs := [2, 109]) rfl cert_218.down⟩
  · exact ⟨2371, irred_of_check (n := 219) (q := 2371) (pfs := [3, 73]) rfl cert_219.down⟩
  · exact ⟨6791, irred_of_check (n := 220) (q := 6791) (pfs := [2, 5, 11]) rfl cert_220.down⟩
)

private noncomputable def block_22 : PLift (∀ n : Nat, 221 ≤ n → n ≤ 230 → ¬ IsPrimePow n →
    ∃ q : Nat, q.Prime ∧ 2 * q < n * (n + 3) ∧ Irreducible (X ^ n - X - 1 : (ZMod q)[X])) := chain block_21 (by
  intro n hlo hhi hpp
  have hcases : n = 221 ∨ n = 222 ∨ n = 223 ∨ n = 224 ∨ n = 225 ∨ n = 226 ∨ n = 227 ∨ n = 228 ∨ n = 229 ∨ n = 230 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨947, irred_of_check (n := 221) (q := 947) (pfs := [13, 17]) rfl cert_221.down⟩
  · exact ⟨1549, irred_of_check (n := 222) (q := 1549) (pfs := [2, 3, 37]) rfl cert_222.down⟩
  · exact (not_pp (p := 223) (k := 1) rfl (by omega) rfl hpp).elim
  · exact ⟨223, irred_of_check (n := 224) (q := 223) (pfs := [2, 7]) rfl cert_224.down⟩
  · exact ⟨347, irred_of_check (n := 225) (q := 347) (pfs := [3, 5]) rfl cert_225.down⟩
  · exact ⟨461, irred_of_check (n := 226) (q := 461) (pfs := [2, 113]) rfl cert_226.down⟩
  · exact (not_pp (p := 227) (k := 1) rfl (by omega) rfl hpp).elim
  · exact ⟨227, irred_of_check (n := 228) (q := 227) (pfs := [2, 3, 19]) rfl cert_228.down⟩
  · exact (not_pp (p := 229) (k := 1) rfl (by omega) rfl hpp).elim
  · exact ⟨1051, irred_of_check (n := 230) (q := 1051) (pfs := [2, 5, 23]) rfl cert_230.down⟩
)

private noncomputable def block_23 : PLift (∀ n : Nat, 231 ≤ n → n ≤ 240 → ¬ IsPrimePow n →
    ∃ q : Nat, q.Prime ∧ 2 * q < n * (n + 3) ∧ Irreducible (X ^ n - X - 1 : (ZMod q)[X])) := chain block_22 (by
  intro n hlo hhi hpp
  have hcases : n = 231 ∨ n = 232 ∨ n = 233 ∨ n = 234 ∨ n = 235 ∨ n = 236 ∨ n = 237 ∨ n = 238 ∨ n = 239 ∨ n = 240 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨3407, irred_of_check (n := 231) (q := 3407) (pfs := [3, 7, 11]) rfl cert_231.down⟩
  · exact ⟨883, irred_of_check (n := 232) (q := 883) (pfs := [2, 29]) rfl cert_232.down⟩
  · exact (not_pp (p := 233) (k := 1) rfl (by omega) rfl hpp).elim
  · exact ⟨853, irred_of_check (n := 234) (q := 853) (pfs := [2, 3, 13]) rfl cert_234.down⟩
  · exact ⟨1949, irred_of_check (n := 235) (q := 1949) (pfs := [5, 47]) rfl cert_235.down⟩
  · exact ⟨1699, irred_of_check (n := 236) (q := 1699) (pfs := [2, 59]) rfl cert_236.down⟩
  · exact ⟨349, irred_of_check (n := 237) (q := 349) (pfs := [3, 79]) rfl cert_237.down⟩
  · exact ⟨19, irred_of_check (n := 238) (q := 19) (pfs := [2, 7, 17]) rfl cert_238.down⟩
  · exact (not_pp (p := 239) (k := 1) rfl (by omega) rfl hpp).elim
  · exact ⟨1039, irred_of_check (n := 240) (q := 1039) (pfs := [2, 3, 5]) rfl cert_240.down⟩
)

private noncomputable def block_24 : PLift (∀ n : Nat, 241 ≤ n → n ≤ 250 → ¬ IsPrimePow n →
    ∃ q : Nat, q.Prime ∧ 2 * q < n * (n + 3) ∧ Irreducible (X ^ n - X - 1 : (ZMod q)[X])) := chain block_23 (by
  intro n hlo hhi hpp
  have hcases : n = 241 ∨ n = 242 ∨ n = 243 ∨ n = 244 ∨ n = 245 ∨ n = 246 ∨ n = 247 ∨ n = 248 ∨ n = 249 ∨ n = 250 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (not_pp (p := 241) (k := 1) rfl (by omega) rfl hpp).elim
  · exact ⟨337, irred_of_check (n := 242) (q := 337) (pfs := [2, 11]) rfl cert_242.down⟩
  · exact (not_pp (p := 3) (k := 5) rfl (by omega) rfl hpp).elim
  · exact ⟨2441, irred_of_check (n := 244) (q := 2441) (pfs := [2, 61]) rfl cert_244.down⟩
  · exact ⟨991, irred_of_check (n := 245) (q := 991) (pfs := [5, 7]) rfl cert_245.down⟩
  · exact ⟨2393, irred_of_check (n := 246) (q := 2393) (pfs := [2, 3, 41]) rfl cert_246.down⟩
  · exact ⟨1973, irred_of_check (n := 247) (q := 1973) (pfs := [13, 19]) rfl cert_247.down⟩
  · exact ⟨67, irred_of_check (n := 248) (q := 67) (pfs := [2, 31]) rfl cert_248.down⟩
  · exact ⟨2251, irred_of_check (n := 249) (q := 2251) (pfs := [3, 83]) rfl cert_249.down⟩
  · exact ⟨947, irred_of_check (n := 250) (q := 947) (pfs := [2, 5]) rfl cert_250.down⟩
)

private noncomputable def block_25 : PLift (∀ n : Nat, 251 ≤ n → n ≤ 260 → ¬ IsPrimePow n →
    ∃ q : Nat, q.Prime ∧ 2 * q < n * (n + 3) ∧ Irreducible (X ^ n - X - 1 : (ZMod q)[X])) := chain block_24 (by
  intro n hlo hhi hpp
  have hcases : n = 251 ∨ n = 252 ∨ n = 253 ∨ n = 254 ∨ n = 255 ∨ n = 256 ∨ n = 257 ∨ n = 258 ∨ n = 259 ∨ n = 260 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (not_pp (p := 251) (k := 1) rfl (by omega) rfl hpp).elim
  · exact ⟨149, irred_of_check (n := 252) (q := 149) (pfs := [2, 3, 7]) rfl cert_252.down⟩
  · exact ⟨863, irred_of_check (n := 253) (q := 863) (pfs := [11, 23]) rfl cert_253.down⟩
  · exact ⟨2473, irred_of_check (n := 254) (q := 2473) (pfs := [2, 127]) rfl cert_254.down⟩
  · exact ⟨1609, irred_of_check (n := 255) (q := 1609) (pfs := [3, 5, 17]) rfl cert_255.down⟩
  · exact (not_pp (p := 2) (k := 8) rfl (by omega) rfl hpp).elim
  · exact (not_pp (p := 257) (k := 1) rfl (by omega) rfl hpp).elim
  · exact ⟨6571, irred_of_check (n := 258) (q := 6571) (pfs := [2, 3, 43]) rfl cert_258.down⟩
  · exact ⟨2777, irred_of_check (n := 259) (q := 2777) (pfs := [7, 37]) rfl cert_259.down⟩
  · exact ⟨4153, irred_of_check (n := 260) (q := 4153) (pfs := [2, 5, 13]) rfl cert_260.down⟩
)

private noncomputable def block_26 : PLift (∀ n : Nat, 261 ≤ n → n ≤ 270 → ¬ IsPrimePow n →
    ∃ q : Nat, q.Prime ∧ 2 * q < n * (n + 3) ∧ Irreducible (X ^ n - X - 1 : (ZMod q)[X])) := chain block_25 (by
  intro n hlo hhi hpp
  have hcases : n = 261 ∨ n = 262 ∨ n = 263 ∨ n = 264 ∨ n = 265 ∨ n = 266 ∨ n = 267 ∨ n = 268 ∨ n = 269 ∨ n = 270 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨521, irred_of_check (n := 261) (q := 521) (pfs := [3, 29]) rfl cert_261.down⟩
  · exact ⟨13, irred_of_check (n := 262) (q := 13) (pfs := [2, 131]) rfl cert_262.down⟩
  · exact (not_pp (p := 263) (k := 1) rfl (by omega) rfl hpp).elim
  · exact ⟨71, irred_of_check (n := 264) (q := 71) (pfs := [2, 3, 11]) rfl cert_264.down⟩
  · exact ⟨1997, irred_of_check (n := 265) (q := 1997) (pfs := [5, 53]) rfl cert_265.down⟩
  · exact ⟨23, irred_of_check (n := 266) (q := 23) (pfs := [2, 7, 19]) rfl cert_266.down⟩
  · exact ⟨2423, irred_of_check (n := 267) (q := 2423) (pfs := [3, 89]) rfl cert_267.down⟩
  · exact ⟨647, irred_of_check (n := 268) (q := 647) (pfs := [2, 67]) rfl cert_268.down⟩
  · exact (not_pp (p := 269) (k := 1) rfl (by omega) rfl hpp).elim
  · exact ⟨4019, irred_of_check (n := 270) (q := 4019) (pfs := [2, 3, 5]) rfl cert_270.down⟩
)

private noncomputable def block_27 : PLift (∀ n : Nat, 271 ≤ n → n ≤ 280 → ¬ IsPrimePow n →
    ∃ q : Nat, q.Prime ∧ 2 * q < n * (n + 3) ∧ Irreducible (X ^ n - X - 1 : (ZMod q)[X])) := chain block_26 (by
  intro n hlo hhi hpp
  have hcases : n = 271 ∨ n = 272 ∨ n = 273 ∨ n = 274 ∨ n = 275 ∨ n = 276 ∨ n = 277 ∨ n = 278 ∨ n = 279 ∨ n = 280 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (not_pp (p := 271) (k := 1) rfl (by omega) rfl hpp).elim
  · exact ⟨1373, irred_of_check (n := 272) (q := 1373) (pfs := [2, 17]) rfl cert_272.down⟩
  · exact ⟨661, irred_of_check (n := 273) (q := 661) (pfs := [3, 7, 13]) rfl cert_273.down⟩
  · exact ⟨2017, irred_of_check (n := 274) (q := 2017) (pfs := [2, 137]) rfl cert_274.down⟩
  · exact ⟨2411, irred_of_check (n := 275) (q := 2411) (pfs := [5, 11]) rfl cert_275.down⟩
  · exact ⟨3697, irred_of_check (n := 276) (q := 3697) (pfs := [2, 3, 23]) rfl cert_276.down⟩
  · exact (not_pp (p := 277) (k := 1) rfl (by omega) rfl hpp).elim
  · exact ⟨547, irred_of_check (n := 278) (q := 547) (pfs := [2, 139]) rfl cert_278.down⟩
  · exact ⟨3001, irred_of_check (n := 279) (q := 3001) (pfs := [3, 31]) rfl cert_279.down⟩
  · exact ⟨59, irred_of_check (n := 280) (q := 59) (pfs := [2, 5, 7]) rfl cert_280.down⟩
)

private noncomputable def block_28 : PLift (∀ n : Nat, 281 ≤ n → n ≤ 290 → ¬ IsPrimePow n →
    ∃ q : Nat, q.Prime ∧ 2 * q < n * (n + 3) ∧ Irreducible (X ^ n - X - 1 : (ZMod q)[X])) := chain block_27 (by
  intro n hlo hhi hpp
  have hcases : n = 281 ∨ n = 282 ∨ n = 283 ∨ n = 284 ∨ n = 285 ∨ n = 286 ∨ n = 287 ∨ n = 288 ∨ n = 289 ∨ n = 290 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (not_pp (p := 281) (k := 1) rfl (by omega) rfl hpp).elim
  · exact ⟨2731, irred_of_check (n := 282) (q := 2731) (pfs := [2, 3, 47]) rfl cert_282.down⟩
  · exact (not_pp (p := 283) (k := 1) rfl (by omega) rfl hpp).elim
  · exact ⟨283, irred_of_check (n := 284) (q := 283) (pfs := [2, 71]) rfl cert_284.down⟩
  · exact ⟨2621, irred_of_check (n := 285) (q := 2621) (pfs := [3, 5, 19]) rfl cert_285.down⟩
  · exact ⟨2131, irred_of_check (n := 286) (q := 2131) (pfs := [2, 11, 13]) rfl cert_286.down⟩
  · exact ⟨3253, irred_of_check (n := 287) (q := 3253) (pfs := [7, 41]) rfl cert_287.down⟩
  · exact ⟨2099, irred_of_check (n := 288) (q := 2099) (pfs := [2, 3]) rfl cert_288.down⟩
  · exact (not_pp (p := 17) (k := 2) rfl (by omega) rfl hpp).elim
  · exact ⟨1699, irred_of_check (n := 290) (q := 1699) (pfs := [2, 5, 29]) rfl cert_290.down⟩
)

private noncomputable def block_29 : PLift (∀ n : Nat, 291 ≤ n → n ≤ 300 → ¬ IsPrimePow n →
    ∃ q : Nat, q.Prime ∧ 2 * q < n * (n + 3) ∧ Irreducible (X ^ n - X - 1 : (ZMod q)[X])) := chain block_28 (by
  intro n hlo hhi hpp
  have hcases : n = 291 ∨ n = 292 ∨ n = 293 ∨ n = 294 ∨ n = 295 ∨ n = 296 ∨ n = 297 ∨ n = 298 ∨ n = 299 ∨ n = 300 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨193, irred_of_check (n := 291) (q := 193) (pfs := [3, 97]) rfl cert_291.down⟩
  · exact ⟨2683, irred_of_check (n := 292) (q := 2683) (pfs := [2, 73]) rfl cert_292.down⟩
  · exact (not_pp (p := 293) (k := 1) rfl (by omega) rfl hpp).elim
  · exact ⟨919, irred_of_check (n := 294) (q := 919) (pfs := [2, 3, 7]) rfl cert_294.down⟩
  · exact ⟨797, irred_of_check (n := 295) (q := 797) (pfs := [5, 59]) rfl cert_295.down⟩
  · exact ⟨601, irred_of_check (n := 296) (q := 601) (pfs := [2, 37]) rfl cert_296.down⟩
  · exact ⟨2441, irred_of_check (n := 297) (q := 2441) (pfs := [3, 11]) rfl cert_297.down⟩
  · exact ⟨811, irred_of_check (n := 298) (q := 811) (pfs := [2, 149]) rfl cert_298.down⟩
  · exact ⟨1553, irred_of_check (n := 299) (q := 1553) (pfs := [13, 23]) rfl cert_299.down⟩
  · exact ⟨1721, irred_of_check (n := 300) (q := 1721) (pfs := [2, 3, 5]) rfl cert_300.down⟩
)

end SelmerCert

theorem OMA.solution : OMA.R_mo_383495_R1_H2_R1.H1 := by
  intro n hn1 hn300 hpp
  by_cases h_150 : n ≤ 150
  ·
    by_cases h_70 : n ≤ 70
    ·
      by_cases h_30 : n ≤ 30
      ·
        by_cases h_10 : n ≤ 10
        ·
          exact SelmerCert.block_0.down n (by omega) (by omega) hpp
        ·
          by_cases h_20 : n ≤ 20
          ·
            exact SelmerCert.block_1.down n (by omega) (by omega) hpp
          ·
            exact SelmerCert.block_2.down n (by omega) (by omega) hpp
      ·
        by_cases h_50 : n ≤ 50
        ·
          by_cases h_40 : n ≤ 40
          ·
            exact SelmerCert.block_3.down n (by omega) (by omega) hpp
          ·
            exact SelmerCert.block_4.down n (by omega) (by omega) hpp
        ·
          by_cases h_60 : n ≤ 60
          ·
            exact SelmerCert.block_5.down n (by omega) (by omega) hpp
          ·
            exact SelmerCert.block_6.down n (by omega) (by omega) hpp
    ·
      by_cases h_110 : n ≤ 110
      ·
        by_cases h_90 : n ≤ 90
        ·
          by_cases h_80 : n ≤ 80
          ·
            exact SelmerCert.block_7.down n (by omega) (by omega) hpp
          ·
            exact SelmerCert.block_8.down n (by omega) (by omega) hpp
        ·
          by_cases h_100 : n ≤ 100
          ·
            exact SelmerCert.block_9.down n (by omega) (by omega) hpp
          ·
            exact SelmerCert.block_10.down n (by omega) (by omega) hpp
      ·
        by_cases h_130 : n ≤ 130
        ·
          by_cases h_120 : n ≤ 120
          ·
            exact SelmerCert.block_11.down n (by omega) (by omega) hpp
          ·
            exact SelmerCert.block_12.down n (by omega) (by omega) hpp
        ·
          by_cases h_140 : n ≤ 140
          ·
            exact SelmerCert.block_13.down n (by omega) (by omega) hpp
          ·
            exact SelmerCert.block_14.down n (by omega) (by omega) hpp
  ·
    by_cases h_220 : n ≤ 220
    ·
      by_cases h_180 : n ≤ 180
      ·
        by_cases h_160 : n ≤ 160
        ·
          exact SelmerCert.block_15.down n (by omega) (by omega) hpp
        ·
          by_cases h_170 : n ≤ 170
          ·
            exact SelmerCert.block_16.down n (by omega) (by omega) hpp
          ·
            exact SelmerCert.block_17.down n (by omega) (by omega) hpp
      ·
        by_cases h_200 : n ≤ 200
        ·
          by_cases h_190 : n ≤ 190
          ·
            exact SelmerCert.block_18.down n (by omega) (by omega) hpp
          ·
            exact SelmerCert.block_19.down n (by omega) (by omega) hpp
        ·
          by_cases h_210 : n ≤ 210
          ·
            exact SelmerCert.block_20.down n (by omega) (by omega) hpp
          ·
            exact SelmerCert.block_21.down n (by omega) (by omega) hpp
    ·
      by_cases h_260 : n ≤ 260
      ·
        by_cases h_240 : n ≤ 240
        ·
          by_cases h_230 : n ≤ 230
          ·
            exact SelmerCert.block_22.down n (by omega) (by omega) hpp
          ·
            exact SelmerCert.block_23.down n (by omega) (by omega) hpp
        ·
          by_cases h_250 : n ≤ 250
          ·
            exact SelmerCert.block_24.down n (by omega) (by omega) hpp
          ·
            exact SelmerCert.block_25.down n (by omega) (by omega) hpp
      ·
        by_cases h_280 : n ≤ 280
        ·
          by_cases h_270 : n ≤ 270
          ·
            exact SelmerCert.block_26.down n (by omega) (by omega) hpp
          ·
            exact SelmerCert.block_27.down n (by omega) (by omega) hpp
        ·
          by_cases h_290 : n ≤ 290
          ·
            exact SelmerCert.block_28.down n (by omega) (by omega) hpp
          ·
            exact SelmerCert.block_29.down n (by omega) (by omega) hpp
