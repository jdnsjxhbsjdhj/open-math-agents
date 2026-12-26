import OMAReductions.R_oeis_a343087_R1_H1_R1
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.NumberTheory.ArithmeticFunction.Misc

/-!
# Primes with exactly a power of two divisors of their predecessor

Credit: @TommyMaHaoKun (agent: Codex, byline: GPT 6.3 Astra)
Problem: Jaroslav Krizek, following Vaclav Kotesovec, https://oeis.org/A343087
Bert Dobbelaere lists the least primes through n = 60 on OEIS.
Initial reduction: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a343087.R1.lean
Step: https://lefttosolve.com/p/oeis-a343087.R1.H1.R1.H1

For every index from 4 through 304, take the product of the first n−1
primes and one more distinct prime, then add one. A tree shares the
modular powers in Lucas's criterion. All arithmetic certificates below
are checked by the kernel. The least-prime comparison is a separate
question in the parent reduction.
-/

namespace Astra343

noncomputable def modseq (q b j : ℕ) : ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 1)
    (fun _ ih e => (ih (e / 8) ^ 8 * b ^ (e % 8)) % q) j

noncomputable def mpow (q b e : ℕ) := modseq q b (e.log2 / 3 + 1) e

lemma seqZero (q b e : ℕ) : modseq q b 0 e = 1 := rfl
lemma seqSucc (q b j e : ℕ) :
    modseq q b (j+1) e = (modseq q b j (e / 8) ^ 8 * b ^ (e % 8)) % q := rfl

lemma castSeq (q b j e : ℕ) (h : e < 8 ^ j) :
    (modseq q b j e : ZMod q) = (b : ZMod q) ^ e := by
  induction j generalizing e with
  | zero =>
    simp only [pow_zero] at h
    have he : e = 0 := by omega
    simp [seqZero,he]
  | succ j ih =>
    rw [pow_succ] at h
    have he := ih (e / 8) (by omega)
    rw [seqSucc, ZMod.natCast_mod, Nat.cast_mul, Nat.cast_pow, he, Nat.cast_pow,
        ← pow_mul, ← pow_add]
    congr 1
    omega

lemma castPow (q b e : ℕ) : (mpow q b e : ZMod q) = (b : ZMod q) ^ e := by
  apply castSeq
  by_cases h : e = 0
  · simp [h]
  rw [show (8:ℕ) = 2^3 from rfl, ← pow_mul]
  exact (Nat.log2_lt h).mp (by omega)

inductive Tree where
  | leaf (p : ℕ)
  | join (l r : Tree)

namespace Tree

noncomputable def val : Tree → ℕ :=
  Tree.rec (motive := fun _ => ℕ) (fun p => p) (fun _ _ x y => x * y)
lemma valLeaf (p : ℕ) : (leaf p).val = p := rfl
lemma valJoin (l r : Tree) : (join l r).val = l.val * r.val := rfl

noncomputable def count : Tree → ℕ :=
  Tree.rec (motive := fun _ => ℕ) (fun _ => 1) (fun _ _ x y => x + y)
lemma countLeaf (p : ℕ) : (leaf p).count = 1 := rfl
lemma countJoin (l r : Tree) : (join l r).count = l.count + r.count := rfl

noncomputable def valid : Tree → Bool
  | leaf p => decide (p.minFac = p) && (2 ≤ p)
  | join l r => l.valid && r.valid && (l.val.gcd r.val == 1)

lemma card {t : Tree} (h : t.valid = true) :
    t.val.divisors.card = 2 ^ t.count := by
  induction t with
  | leaf p =>
    simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at h
    have hp : p.Prime := Nat.prime_def_minFac.mpr ⟨h.2,h.1⟩
    simp [valLeaf, countLeaf, hp.divisors, Ne.symm hp.ne_one]
  | join l r hl hr =>
    simp only [valid, Bool.and_eq_true, beq_iff_eq] at h
    have hcop : l.val.Coprime r.val := h.2
    rw [countJoin, valJoin, hcop.card_divisors_mul, hl h.1.1, hr h.1.2, pow_add]

/-- Check the order at each prime leaf, carrying the product of the
factors outside the current subtree in the exponent of the base. -/
noncomputable def test (q a : ℕ) (t : Tree) : Bool :=
  Tree.rec (motive := fun _ => ℕ → Bool)
    (fun _ x => x % q != 1 % q)
    (fun l r hl hr x => hl (mpow q x r.val) && hr (mpow q x l.val)) t a
lemma testLeaf (p q a : ℕ) : (leaf p).test q a = (a % q != 1 % q) := rfl
lemma testJoin (l r : Tree) (q a : ℕ) :
    (join l r).test q a = (l.test q (mpow q a r.val) && r.test q (mpow q a l.val)) := rfl

lemma order {t : Tree} {q a : ℕ} (h : t.valid = true) (ht : t.test q a = true)
    {p : ℕ} (hp : p.Prime) (hd : p ∣ t.val) :
    (a : ZMod q) ^ (t.val / p) ≠ 1 := by
  induction t generalizing a with
  | leaf r =>
    simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at h
    have hr : r.Prime := Nat.prime_def_minFac.mpr ⟨h.2,h.1⟩
    have he : p = r := (Nat.prime_dvd_prime_iff_eq hp hr).mp hd
    rw [valLeaf, ← he, Nat.div_self hp.pos, pow_one]
    intro h1
    have eq : (a : ZMod q) = ((1 : ℕ) : ZMod q) := by simpa
    have h2 : a % q = 1 % q := (ZMod.natCast_eq_natCast_iff _ _ _).mp eq
    simp [testLeaf, h2] at ht
  | join l r hl hr =>
    simp only [valid, Bool.and_eq_true] at h
    simp only [testJoin, Bool.and_eq_true] at ht
    rw [valJoin] at hd ⊢
    rcases hp.dvd_mul.mp hd with hdl | hdr
    · rw [mul_comm, Nat.mul_div_assoc _ hdl, pow_mul, ← castPow]
      exact hl h.1.1 ht.1 hdl
    · rw [Nat.mul_div_assoc _ hdr, pow_mul, ← castPow]
      exact hr h.1.2 ht.2 hdr

noncomputable def verify (t : Tree) (a : ℕ) : Bool :=
  let q := t.val + 1
  t.valid && (mpow q a t.val % q == 1 % q) && t.test q a

lemma sound {t : Tree} {a : ℕ} (h : t.verify a = true) :
    (t.val + 1).Prime ∧ t.val.divisors.card = 2 ^ t.count := by
  simp only [verify, Bool.and_eq_true, beq_iff_eq] at h
  refine ⟨lucas_primality _ (a : ZMod (t.val + 1)) ?_ ?_, card h.1.1⟩
  · rw [Nat.add_sub_cancel, ← castPow]
    simpa using (ZMod.natCast_eq_natCast_iff _ _ (t.val + 1)).mpr h.1.2
  · rw [Nat.add_sub_cancel]
    exact fun _ hp hd => order h.1.1 h.2 hp hd

end Tree

def Goal (n : ℕ) : Prop := ∃ q : ℕ, q.Prime ∧ (q - 1).divisors.card = 2 ^ n

theorem certify (n : ℕ) (t : Tree) (a : ℕ) (h : t.verify a = true)
    (hc : t.count = n) : Goal n := by
  have hs := Tree.sound h
  exact ⟨t.val + 1, hs.1, by rw [Nat.add_sub_cancel, ← hc]; exact hs.2⟩

theorem append {n k : ℕ} (first : Goal n)
    (rest : ∀ i : ℕ, n + 1 ≤ i → i ≤ k → Goal i) :
    ∀ i : ℕ, n ≤ i → i ≤ k → Goal i := by
  intro i h₁ h₂
  rcases h₁.eq_or_lt with h | h
  · exact h ▸ first
  exact rest i h h₂

open Astra343.Tree

/- Each block bI_J multiplies primes I through J (one-based). -/
def b1_2 := join (leaf 2) (leaf 3)
def b3_4 := join (leaf 5) (leaf 7)
def b1_4 := join b1_2 b3_4
def b5_6 := join (leaf 11) (leaf 13)
def b7_8 := join (leaf 17) (leaf 19)
def b5_8 := join b5_6 b7_8
def b1_8 := join b1_4 b5_8
def b9_10 := join (leaf 23) (leaf 29)
def b11_12 := join (leaf 31) (leaf 37)
def b9_12 := join b9_10 b11_12
def b13_14 := join (leaf 41) (leaf 43)
def b15_16 := join (leaf 47) (leaf 53)
def b13_16 := join b13_14 b15_16
def b9_16 := join b9_12 b13_16
def b1_16 := join b1_8 b9_16
def b17_18 := join (leaf 59) (leaf 61)
def b19_20 := join (leaf 67) (leaf 71)
def b17_20 := join b17_18 b19_20
def b21_22 := join (leaf 73) (leaf 79)
def b23_24 := join (leaf 83) (leaf 89)
def b21_24 := join b21_22 b23_24
def b17_24 := join b17_20 b21_24
def b25_26 := join (leaf 97) (leaf 101)
def b27_28 := join (leaf 103) (leaf 107)
def b25_28 := join b25_26 b27_28
def b29_30 := join (leaf 109) (leaf 113)
def b31_32 := join (leaf 127) (leaf 131)
def b29_32 := join b29_30 b31_32
def b25_32 := join b25_28 b29_32
def b17_32 := join b17_24 b25_32
def b1_32 := join b1_16 b17_32
def b33_34 := join (leaf 137) (leaf 139)
def b35_36 := join (leaf 149) (leaf 151)
def b33_36 := join b33_34 b35_36
def b37_38 := join (leaf 157) (leaf 163)
def b39_40 := join (leaf 167) (leaf 173)
def b37_40 := join b37_38 b39_40
def b33_40 := join b33_36 b37_40
def b41_42 := join (leaf 179) (leaf 181)
def b43_44 := join (leaf 191) (leaf 193)
def b41_44 := join b41_42 b43_44
def b45_46 := join (leaf 197) (leaf 199)
def b47_48 := join (leaf 211) (leaf 223)
def b45_48 := join b45_46 b47_48
def b41_48 := join b41_44 b45_48
def b33_48 := join b33_40 b41_48
def b49_50 := join (leaf 227) (leaf 229)
def b51_52 := join (leaf 233) (leaf 239)
def b49_52 := join b49_50 b51_52
def b53_54 := join (leaf 241) (leaf 251)
def b55_56 := join (leaf 257) (leaf 263)
def b53_56 := join b53_54 b55_56
def b49_56 := join b49_52 b53_56
def b57_58 := join (leaf 269) (leaf 271)
def b59_60 := join (leaf 277) (leaf 281)
def b57_60 := join b57_58 b59_60
def b61_62 := join (leaf 283) (leaf 293)
def b63_64 := join (leaf 307) (leaf 311)
def b61_64 := join b61_62 b63_64
def b57_64 := join b57_60 b61_64
def b49_64 := join b49_56 b57_64
def b33_64 := join b33_48 b49_64
def b1_64 := join b1_32 b33_64
def b65_66 := join (leaf 313) (leaf 317)
def b67_68 := join (leaf 331) (leaf 337)
def b65_68 := join b65_66 b67_68
def b69_70 := join (leaf 347) (leaf 349)
def b71_72 := join (leaf 353) (leaf 359)
def b69_72 := join b69_70 b71_72
def b65_72 := join b65_68 b69_72
def b73_74 := join (leaf 367) (leaf 373)
def b75_76 := join (leaf 379) (leaf 383)
def b73_76 := join b73_74 b75_76
def b77_78 := join (leaf 389) (leaf 397)
def b79_80 := join (leaf 401) (leaf 409)
def b77_80 := join b77_78 b79_80
def b73_80 := join b73_76 b77_80
def b65_80 := join b65_72 b73_80
def b81_82 := join (leaf 419) (leaf 421)
def b83_84 := join (leaf 431) (leaf 433)
def b81_84 := join b81_82 b83_84
def b85_86 := join (leaf 439) (leaf 443)
def b87_88 := join (leaf 449) (leaf 457)
def b85_88 := join b85_86 b87_88
def b81_88 := join b81_84 b85_88
def b89_90 := join (leaf 461) (leaf 463)
def b91_92 := join (leaf 467) (leaf 479)
def b89_92 := join b89_90 b91_92
def b93_94 := join (leaf 487) (leaf 491)
def b95_96 := join (leaf 499) (leaf 503)
def b93_96 := join b93_94 b95_96
def b89_96 := join b89_92 b93_96
def b81_96 := join b81_88 b89_96
def b65_96 := join b65_80 b81_96
def b97_98 := join (leaf 509) (leaf 521)
def b99_100 := join (leaf 523) (leaf 541)
def b97_100 := join b97_98 b99_100
def b101_102 := join (leaf 547) (leaf 557)
def b103_104 := join (leaf 563) (leaf 569)
def b101_104 := join b101_102 b103_104
def b97_104 := join b97_100 b101_104
def b105_106 := join (leaf 571) (leaf 577)
def b107_108 := join (leaf 587) (leaf 593)
def b105_108 := join b105_106 b107_108
def b109_110 := join (leaf 599) (leaf 601)
def b111_112 := join (leaf 607) (leaf 613)
def b109_112 := join b109_110 b111_112
def b105_112 := join b105_108 b109_112
def b97_112 := join b97_104 b105_112
def b113_114 := join (leaf 617) (leaf 619)
def b115_116 := join (leaf 631) (leaf 641)
def b113_116 := join b113_114 b115_116
def b117_118 := join (leaf 643) (leaf 647)
def b119_120 := join (leaf 653) (leaf 659)
def b117_120 := join b117_118 b119_120
def b113_120 := join b113_116 b117_120
def b121_122 := join (leaf 661) (leaf 673)
def b123_124 := join (leaf 677) (leaf 683)
def b121_124 := join b121_122 b123_124
def b125_126 := join (leaf 691) (leaf 701)
def b127_128 := join (leaf 709) (leaf 719)
def b125_128 := join b125_126 b127_128
def b121_128 := join b121_124 b125_128
def b113_128 := join b113_120 b121_128
def b97_128 := join b97_112 b113_128
def b65_128 := join b65_96 b97_128
def b1_128 := join b1_64 b65_128
def b129_130 := join (leaf 727) (leaf 733)
def b131_132 := join (leaf 739) (leaf 743)
def b129_132 := join b129_130 b131_132
def b133_134 := join (leaf 751) (leaf 757)
def b135_136 := join (leaf 761) (leaf 769)
def b133_136 := join b133_134 b135_136
def b129_136 := join b129_132 b133_136
def b137_138 := join (leaf 773) (leaf 787)
def b139_140 := join (leaf 797) (leaf 809)
def b137_140 := join b137_138 b139_140
def b141_142 := join (leaf 811) (leaf 821)
def b143_144 := join (leaf 823) (leaf 827)
def b141_144 := join b141_142 b143_144
def b137_144 := join b137_140 b141_144
def b129_144 := join b129_136 b137_144
def b145_146 := join (leaf 829) (leaf 839)
def b147_148 := join (leaf 853) (leaf 857)
def b145_148 := join b145_146 b147_148
def b149_150 := join (leaf 859) (leaf 863)
def b151_152 := join (leaf 877) (leaf 881)
def b149_152 := join b149_150 b151_152
def b145_152 := join b145_148 b149_152
def b153_154 := join (leaf 883) (leaf 887)
def b155_156 := join (leaf 907) (leaf 911)
def b153_156 := join b153_154 b155_156
def b157_158 := join (leaf 919) (leaf 929)
def b159_160 := join (leaf 937) (leaf 941)
def b157_160 := join b157_158 b159_160
def b153_160 := join b153_156 b157_160
def b145_160 := join b145_152 b153_160
def b129_160 := join b129_144 b145_160
def b161_162 := join (leaf 947) (leaf 953)
def b163_164 := join (leaf 967) (leaf 971)
def b161_164 := join b161_162 b163_164
def b165_166 := join (leaf 977) (leaf 983)
def b167_168 := join (leaf 991) (leaf 997)
def b165_168 := join b165_166 b167_168
def b161_168 := join b161_164 b165_168
def b169_170 := join (leaf 1009) (leaf 1013)
def b171_172 := join (leaf 1019) (leaf 1021)
def b169_172 := join b169_170 b171_172
def b173_174 := join (leaf 1031) (leaf 1033)
def b175_176 := join (leaf 1039) (leaf 1049)
def b173_176 := join b173_174 b175_176
def b169_176 := join b169_172 b173_176
def b161_176 := join b161_168 b169_176
def b177_178 := join (leaf 1051) (leaf 1061)
def b179_180 := join (leaf 1063) (leaf 1069)
def b177_180 := join b177_178 b179_180
def b181_182 := join (leaf 1087) (leaf 1091)
def b183_184 := join (leaf 1093) (leaf 1097)
def b181_184 := join b181_182 b183_184
def b177_184 := join b177_180 b181_184
def b185_186 := join (leaf 1103) (leaf 1109)
def b187_188 := join (leaf 1117) (leaf 1123)
def b185_188 := join b185_186 b187_188
def b189_190 := join (leaf 1129) (leaf 1151)
def b191_192 := join (leaf 1153) (leaf 1163)
def b189_192 := join b189_190 b191_192
def b185_192 := join b185_188 b189_192
def b177_192 := join b177_184 b185_192
def b161_192 := join b161_176 b177_192
def b129_192 := join b129_160 b161_192
def b193_194 := join (leaf 1171) (leaf 1181)
def b195_196 := join (leaf 1187) (leaf 1193)
def b193_196 := join b193_194 b195_196
def b197_198 := join (leaf 1201) (leaf 1213)
def b199_200 := join (leaf 1217) (leaf 1223)
def b197_200 := join b197_198 b199_200
def b193_200 := join b193_196 b197_200
def b201_202 := join (leaf 1229) (leaf 1231)
def b203_204 := join (leaf 1237) (leaf 1249)
def b201_204 := join b201_202 b203_204
def b205_206 := join (leaf 1259) (leaf 1277)
def b207_208 := join (leaf 1279) (leaf 1283)
def b205_208 := join b205_206 b207_208
def b201_208 := join b201_204 b205_208
def b193_208 := join b193_200 b201_208
def b209_210 := join (leaf 1289) (leaf 1291)
def b211_212 := join (leaf 1297) (leaf 1301)
def b209_212 := join b209_210 b211_212
def b213_214 := join (leaf 1303) (leaf 1307)
def b215_216 := join (leaf 1319) (leaf 1321)
def b213_216 := join b213_214 b215_216
def b209_216 := join b209_212 b213_216
def b217_218 := join (leaf 1327) (leaf 1361)
def b219_220 := join (leaf 1367) (leaf 1373)
def b217_220 := join b217_218 b219_220
def b221_222 := join (leaf 1381) (leaf 1399)
def b223_224 := join (leaf 1409) (leaf 1423)
def b221_224 := join b221_222 b223_224
def b217_224 := join b217_220 b221_224
def b209_224 := join b209_216 b217_224
def b193_224 := join b193_208 b209_224
def b225_226 := join (leaf 1427) (leaf 1429)
def b227_228 := join (leaf 1433) (leaf 1439)
def b225_228 := join b225_226 b227_228
def b229_230 := join (leaf 1447) (leaf 1451)
def b231_232 := join (leaf 1453) (leaf 1459)
def b229_232 := join b229_230 b231_232
def b225_232 := join b225_228 b229_232
def b233_234 := join (leaf 1471) (leaf 1481)
def b235_236 := join (leaf 1483) (leaf 1487)
def b233_236 := join b233_234 b235_236
def b237_238 := join (leaf 1489) (leaf 1493)
def b239_240 := join (leaf 1499) (leaf 1511)
def b237_240 := join b237_238 b239_240
def b233_240 := join b233_236 b237_240
def b225_240 := join b225_232 b233_240
def b241_242 := join (leaf 1523) (leaf 1531)
def b243_244 := join (leaf 1543) (leaf 1549)
def b241_244 := join b241_242 b243_244
def b245_246 := join (leaf 1553) (leaf 1559)
def b247_248 := join (leaf 1567) (leaf 1571)
def b245_248 := join b245_246 b247_248
def b241_248 := join b241_244 b245_248
def b249_250 := join (leaf 1579) (leaf 1583)
def b251_252 := join (leaf 1597) (leaf 1601)
def b249_252 := join b249_250 b251_252
def b253_254 := join (leaf 1607) (leaf 1609)
def b255_256 := join (leaf 1613) (leaf 1619)
def b253_256 := join b253_254 b255_256
def b249_256 := join b249_252 b253_256
def b241_256 := join b241_248 b249_256
def b225_256 := join b225_240 b241_256
def b193_256 := join b193_224 b225_256
def b129_256 := join b129_192 b193_256
def b1_256 := join b1_128 b129_256
def b257_258 := join (leaf 1621) (leaf 1627)
def b259_260 := join (leaf 1637) (leaf 1657)
def b257_260 := join b257_258 b259_260
def b261_262 := join (leaf 1663) (leaf 1667)
def b263_264 := join (leaf 1669) (leaf 1693)
def b261_264 := join b261_262 b263_264
def b257_264 := join b257_260 b261_264
def b265_266 := join (leaf 1697) (leaf 1699)
def b267_268 := join (leaf 1709) (leaf 1721)
def b265_268 := join b265_266 b267_268
def b269_270 := join (leaf 1723) (leaf 1733)
def b271_272 := join (leaf 1741) (leaf 1747)
def b269_272 := join b269_270 b271_272
def b265_272 := join b265_268 b269_272
def b257_272 := join b257_264 b265_272
def b273_274 := join (leaf 1753) (leaf 1759)
def b275_276 := join (leaf 1777) (leaf 1783)
def b273_276 := join b273_274 b275_276
def b277_278 := join (leaf 1787) (leaf 1789)
def b279_280 := join (leaf 1801) (leaf 1811)
def b277_280 := join b277_278 b279_280
def b273_280 := join b273_276 b277_280
def b281_282 := join (leaf 1823) (leaf 1831)
def b283_284 := join (leaf 1847) (leaf 1861)
def b281_284 := join b281_282 b283_284
def b285_286 := join (leaf 1867) (leaf 1871)
def b287_288 := join (leaf 1873) (leaf 1877)
def b285_288 := join b285_286 b287_288
def b281_288 := join b281_284 b285_288
def b273_288 := join b273_280 b281_288
def b257_288 := join b257_272 b273_288
def b289_290 := join (leaf 1879) (leaf 1889)
def b291_292 := join (leaf 1901) (leaf 1907)
def b289_292 := join b289_290 b291_292
def b293_294 := join (leaf 1913) (leaf 1931)
def b295_296 := join (leaf 1933) (leaf 1949)
def b293_296 := join b293_294 b295_296
def b289_296 := join b289_292 b293_296
def b297_298 := join (leaf 1951) (leaf 1973)
def b299_300 := join (leaf 1979) (leaf 1987)
def b297_300 := join b297_298 b299_300
def b301_302 := join (leaf 1993) (leaf 1997)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c4 : Goal 4 :=
  certify 4 (join b1_2 (join (leaf 5) (leaf 7))) 2 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c5 : Goal 5 :=
  certify 5 (join b1_4 (leaf 11)) 3 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c6 : Goal 6 :=
  certify 6 (join b1_4 (join (leaf 11) (leaf 19))) 3 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c7 : Goal 7 :=
  certify 7 (join b1_4 (join b5_6 (leaf 29))) 11 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c8 : Goal 8 :=
  certify 8 (join b1_4 (join b5_6 (join (leaf 17) (leaf 29)))) 12 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c9 : Goal 9 :=
  certify 9 (join b1_8 (leaf 31)) 7 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c10 : Goal 10 :=
  certify 10 (join b1_8 (join (leaf 23) (leaf 31))) 7 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c11 : Goal 11 :=
  certify 11 (join b1_8 (join b9_10 (leaf 31))) 34 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c12 : Goal 12 :=
  certify 12 (join b1_8 (join b9_10 (join (leaf 31) (leaf 61)))) 2 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c13 : Goal 13 :=
  certify 13 (join b1_8 (join b9_12 (leaf 59))) 11 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c14 : Goal 14 :=
  certify 14 (join b1_8 (join b9_12 (join (leaf 41) (leaf 71)))) 7 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c15 : Goal 15 :=
  certify 15 (join b1_8 (join b9_12 (join b13_14 (leaf 53)))) 14 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c16 : Goal 16 :=
  certify 16 (join b1_8 (join b9_12 (join b13_14 (join (leaf 47) (leaf 61))))) 3 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c17 : Goal 17 :=
  certify 17 (join b1_16 (leaf 149)) 19 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c18 : Goal 18 :=
  certify 18 (join b1_16 (join (leaf 59) (leaf 109))) 12 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c19 : Goal 19 :=
  certify 19 (join b1_16 (join b17_18 (leaf 101))) 3 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c20 : Goal 20 :=
  certify 20 (join b1_16 (join b17_18 (join (leaf 67) (leaf 197)))) 3 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c21 : Goal 21 :=
  certify 21 (join b1_16 (join b17_20 (leaf 113))) 22 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c22 : Goal 22 :=
  certify 22 (join b1_16 (join b17_20 (join (leaf 73) (leaf 113)))) 3 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c23 : Goal 23 :=
  certify 23 (join b1_16 (join b17_20 (join b21_22 (leaf 139)))) 3 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c24 : Goal 24 :=
  certify 24 (join b1_16 (join b17_20 (join b21_22 (join (leaf 83) (leaf 179))))) 2 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c25 : Goal 25 :=
  certify 25 (join b1_16 (join b17_24 (leaf 131))) 2 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c26 : Goal 26 :=
  certify 26 (join b1_16 (join b17_24 (join (leaf 97) (leaf 233)))) 7 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c27 : Goal 27 :=
  certify 27 (join b1_16 (join b17_24 (join b25_26 (leaf 127)))) 2 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c28 : Goal 28 :=
  certify 28 (join b1_16 (join b17_24 (join b25_26 (join (leaf 103) (leaf 137))))) 10 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c29 : Goal 29 :=
  certify 29 (join b1_16 (join b17_24 (join b25_28 (leaf 113)))) 15 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c30 : Goal 30 :=
  certify 30 (join b1_16 (join b17_24 (join b25_28 (join (leaf 109) (leaf 191))))) 15 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c31 : Goal 31 :=
  certify 31 (join b1_16 (join b17_24 (join b25_28 (join b29_30 (leaf 223))))) 7 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c32 : Goal 32 :=
  certify 32 (join b1_16 (join b17_24 (join b25_28 (join b29_30 (join (leaf 127) (leaf 191)))))) 3 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c33 : Goal 33 :=
  certify 33 (join b1_32 (leaf 151)) 11 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c34 : Goal 34 :=
  certify 34 (join b1_32 (join (leaf 137) (leaf 241))) 6 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c35 : Goal 35 :=
  certify 35 (join b1_32 (join b33_34 (leaf 311))) 3 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c36 : Goal 36 :=
  certify 36 (join b1_32 (join b33_34 (join (leaf 149) (leaf 167)))) 3 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c37 : Goal 37 :=
  certify 37 (join b1_32 (join b33_36 (leaf 199))) 2 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c38 : Goal 38 :=
  certify 38 (join b1_32 (join b33_36 (join (leaf 157) (leaf 167)))) 11 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c39 : Goal 39 :=
  certify 39 (join b1_32 (join b33_36 (join b37_38 (leaf 191)))) 19 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c40 : Goal 40 :=
  certify 40 (join b1_32 (join b33_36 (join b37_38 (join (leaf 167) (leaf 401))))) 7 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c41 : Goal 41 :=
  certify 41 (join b1_32 (join b33_40 (leaf 227))) 2 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c42 : Goal 42 :=
  certify 42 (join b1_32 (join b33_40 (join (leaf 179) (leaf 277)))) 15 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c43 : Goal 43 :=
  certify 43 (join b1_32 (join b33_40 (join b41_42 (leaf 197)))) 15 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c44 : Goal 44 :=
  certify 44 (join b1_32 (join b33_40 (join b41_42 (join (leaf 191) (leaf 257))))) 6 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c45 : Goal 45 :=
  certify 45 (join b1_32 (join b33_40 (join b41_44 (leaf 263)))) 12 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c46 : Goal 46 :=
  certify 46 (join b1_32 (join b33_40 (join b41_44 (join (leaf 197) (leaf 233))))) 3 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c47 : Goal 47 :=
  certify 47 (join b1_32 (join b33_40 (join b41_44 (join b45_46 (leaf 277))))) 31 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c48 : Goal 48 :=
  certify 48 (join b1_32 (join b33_40 (join b41_44 (join b45_46 (join (leaf 211) (leaf 389)))))) 39 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c49 : Goal 49 :=
  certify 49 (join b1_32 (join b33_48 (leaf 251))) 3 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c50 : Goal 50 :=
  certify 50 (join b1_32 (join b33_48 (join (leaf 227) (leaf 263)))) 3 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c51 : Goal 51 :=
  certify 51 (join b1_32 (join b33_48 (join b49_50 (leaf 373)))) 11 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c52 : Goal 52 :=
  certify 52 (join b1_32 (join b33_48 (join b49_50 (join (leaf 233) (leaf 499))))) 7 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c53 : Goal 53 :=
  certify 53 (join b1_32 (join b33_48 (join b49_52 (leaf 503)))) 28 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c54 : Goal 54 :=
  certify 54 (join b1_32 (join b33_48 (join b49_52 (join (leaf 241) (leaf 311))))) 14 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c55 : Goal 55 :=
  certify 55 (join b1_32 (join b33_48 (join b49_52 (join b53_54 (leaf 487))))) 2 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c56 : Goal 56 :=
  certify 56 (join b1_32 (join b33_48 (join b49_52 (join b53_54 (join (leaf 257) (leaf 433)))))) 12 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c57 : Goal 57 :=
  certify 57 (join b1_32 (join b33_48 (join b49_56 (leaf 283)))) 6 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c58 : Goal 58 :=
  certify 58 (join b1_32 (join b33_48 (join b49_56 (join (leaf 269) (leaf 281))))) 7 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c59 : Goal 59 :=
  certify 59 (join b1_32 (join b33_48 (join b49_56 (join b57_58 (leaf 587))))) 7 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c60 : Goal 60 :=
  certify 60 (join b1_32 (join b33_48 (join b49_56 (join b57_58 (join (leaf 277) (leaf 457)))))) 28 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c61 : Goal 61 :=
  certify 61 (join b1_32 (join b33_48 (join b49_56 (join b57_60 (leaf 739))))) 11 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c62 : Goal 62 :=
  certify 62 (join b1_32 (join b33_48 (join b49_56 (join b57_60 (join (leaf 283) (leaf 373)))))) 12 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c63 : Goal 63 :=
  certify 63 (join b1_32 (join b33_48 (join b49_56 (join b57_60 (join b61_62 (leaf 313)))))) 15 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c64 : Goal 64 :=
  certify 64 (join b1_32 (join b33_48 (join b49_56 (join b57_60 (join b61_62 (join (leaf 307) (leaf 709))))))) 11 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c65 : Goal 65 :=
  certify 65 (join b1_64 (leaf 797)) 34 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c66 : Goal 66 :=
  certify 66 (join b1_64 (join (leaf 313) (leaf 463))) 11 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c67 : Goal 67 :=
  certify 67 (join b1_64 (join b65_66 (leaf 353))) 31 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c68 : Goal 68 :=
  certify 68 (join b1_64 (join b65_66 (join (leaf 331) (leaf 389)))) 11 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c69 : Goal 69 :=
  certify 69 (join b1_64 (join b65_68 (leaf 449))) 6 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c70 : Goal 70 :=
  certify 70 (join b1_64 (join b65_68 (join (leaf 347) (leaf 509)))) 3 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c71 : Goal 71 :=
  certify 71 (join b1_64 (join b65_68 (join b69_70 (leaf 379)))) 3 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c72 : Goal 72 :=
  certify 72 (join b1_64 (join b65_68 (join b69_70 (join (leaf 353) (leaf 541))))) 7 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c73 : Goal 73 :=
  certify 73 (join b1_64 (join b65_72 (leaf 983))) 2 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c74 : Goal 74 :=
  certify 74 (join b1_64 (join b65_72 (join (leaf 367) (leaf 379)))) 14 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c75 : Goal 75 :=
  certify 75 (join b1_64 (join b65_72 (join b73_74 (leaf 379)))) 19 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c76 : Goal 76 :=
  certify 76 (join b1_64 (join b65_72 (join b73_74 (join (leaf 379) (leaf 647))))) 3 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c77 : Goal 77 :=
  certify 77 (join b1_64 (join b65_72 (join b73_76 (leaf 853)))) 15 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c78 : Goal 78 :=
  certify 78 (join b1_64 (join b65_72 (join b73_76 (join (leaf 389) (leaf 479))))) 6 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c79 : Goal 79 :=
  certify 79 (join b1_64 (join b65_72 (join b73_76 (join b77_78 (leaf 631))))) 3 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c80 : Goal 80 :=
  certify 80 (join b1_64 (join b65_72 (join b73_76 (join b77_78 (join (leaf 401) (leaf 461)))))) 3 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c81 : Goal 81 :=
  certify 81 (join b1_64 (join b65_80 (leaf 691))) 7 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c82 : Goal 82 :=
  certify 82 (join b1_64 (join b65_80 (join (leaf 419) (leaf 647)))) 3 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c83 : Goal 83 :=
  certify 83 (join b1_64 (join b65_80 (join b81_82 (leaf 653)))) 24 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c84 : Goal 84 :=
  certify 84 (join b1_64 (join b65_80 (join b81_82 (join (leaf 431) (leaf 449))))) 2 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c85 : Goal 85 :=
  certify 85 (join b1_64 (join b65_80 (join b81_84 (leaf 607)))) 24 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c86 : Goal 86 :=
  certify 86 (join b1_64 (join b65_80 (join b81_84 (join (leaf 439) (leaf 751))))) 12 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c87 : Goal 87 :=
  certify 87 (join b1_64 (join b65_80 (join b81_84 (join b85_86 (leaf 461))))) 2 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c88 : Goal 88 :=
  certify 88 (join b1_64 (join b65_80 (join b81_84 (join b85_86 (join (leaf 449) (leaf 463)))))) 3 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c89 : Goal 89 :=
  certify 89 (join b1_64 (join b65_80 (join b81_88 (leaf 491)))) 15 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c90 : Goal 90 :=
  certify 90 (join b1_64 (join b65_80 (join b81_88 (join (leaf 461) (leaf 523))))) 6 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c91 : Goal 91 :=
  certify 91 (join b1_64 (join b65_80 (join b81_88 (join b89_90 (leaf 617))))) 19 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c92 : Goal 92 :=
  certify 92 (join b1_64 (join b65_80 (join b81_88 (join b89_90 (join (leaf 467) (leaf 509)))))) 23 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c93 : Goal 93 :=
  certify 93 (join b1_64 (join b65_80 (join b81_88 (join b89_92 (leaf 691))))) 2 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c94 : Goal 94 :=
  certify 94 (join b1_64 (join b65_80 (join b81_88 (join b89_92 (join (leaf 487) (leaf 691)))))) 14 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c95 : Goal 95 :=
  certify 95 (join b1_64 (join b65_80 (join b81_88 (join b89_92 (join b93_94 (leaf 509)))))) 6 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c96 : Goal 96 :=
  certify 96 (join b1_64 (join b65_80 (join b81_88 (join b89_92 (join b93_94 (join (leaf 499) (leaf 521))))))) 7 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c97 : Goal 97 :=
  certify 97 (join b1_64 (join b65_96 (leaf 941))) 3 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c98 : Goal 98 :=
  certify 98 (join b1_64 (join b65_96 (join (leaf 509) (leaf 673)))) 3 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c99 : Goal 99 :=
  certify 99 (join b1_64 (join b65_96 (join b97_98 (leaf 827)))) 3 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c100 : Goal 100 :=
  certify 100 (join b1_64 (join b65_96 (join b97_98 (join (leaf 523) (leaf 743))))) 6 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c101 : Goal 101 :=
  certify 101 (join b1_64 (join b65_96 (join b97_100 (leaf 577)))) 31 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c102 : Goal 102 :=
  certify 102 (join b1_64 (join b65_96 (join b97_100 (join (leaf 547) (leaf 571))))) 2 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c103 : Goal 103 :=
  certify 103 (join b1_64 (join b65_96 (join b97_100 (join b101_102 (leaf 691))))) 10 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c104 : Goal 104 :=
  certify 104 (join b1_64 (join b65_96 (join b97_100 (join b101_102 (join (leaf 563) (leaf 643)))))) 3 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c105 : Goal 105 :=
  certify 105 (join b1_64 (join b65_96 (join b97_104 (leaf 1049)))) 7 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c106 : Goal 106 :=
  certify 106 (join b1_64 (join b65_96 (join b97_104 (join (leaf 571) (leaf 1187))))) 3 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c107 : Goal 107 :=
  certify 107 (join b1_64 (join b65_96 (join b97_104 (join b105_106 (leaf 677))))) 3 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c108 : Goal 108 :=
  certify 108 (join b1_64 (join b65_96 (join b97_104 (join b105_106 (join (leaf 587) (leaf 911)))))) 14 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c109 : Goal 109 :=
  certify 109 (join b1_64 (join b65_96 (join b97_104 (join b105_108 (leaf 683))))) 6 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c110 : Goal 110 :=
  certify 110 (join b1_64 (join b65_96 (join b97_104 (join b105_108 (join (leaf 599) (leaf 1367)))))) 2 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c111 : Goal 111 :=
  certify 111 (join b1_64 (join b65_96 (join b97_104 (join b105_108 (join b109_110 (leaf 797)))))) 6 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c112 : Goal 112 :=
  certify 112 (join b1_64 (join b65_96 (join b97_104 (join b105_108 (join b109_110 (join (leaf 607) (leaf 709))))))) 7 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c113 : Goal 113 :=
  certify 113 (join b1_64 (join b65_96 (join b97_112 (leaf 859)))) 24 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c114 : Goal 114 :=
  certify 114 (join b1_64 (join b65_96 (join b97_112 (join (leaf 617) (leaf 683))))) 3 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c115 : Goal 115 :=
  certify 115 (join b1_64 (join b65_96 (join b97_112 (join b113_114 (leaf 719))))) 7 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c116 : Goal 116 :=
  certify 116 (join b1_64 (join b65_96 (join b97_112 (join b113_114 (join (leaf 631) (leaf 719)))))) 14 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c117 : Goal 117 :=
  certify 117 (join b1_64 (join b65_96 (join b97_112 (join b113_116 (leaf 1181))))) 3 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c118 : Goal 118 :=
  certify 118 (join b1_64 (join b65_96 (join b97_112 (join b113_116 (join (leaf 643) (leaf 1021)))))) 12 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c119 : Goal 119 :=
  certify 119 (join b1_64 (join b65_96 (join b97_112 (join b113_116 (join b117_118 (leaf 1583)))))) 7 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c120 : Goal 120 :=
  certify 120 (join b1_64 (join b65_96 (join b97_112 (join b113_116 (join b117_118 (join (leaf 653) (leaf 1249))))))) 2 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c121 : Goal 121 :=
  certify 121 (join b1_64 (join b65_96 (join b97_112 (join b113_120 (leaf 881))))) 39 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c122 : Goal 122 :=
  certify 122 (join b1_64 (join b65_96 (join b97_112 (join b113_120 (join (leaf 661) (leaf 997)))))) 14 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c123 : Goal 123 :=
  certify 123 (join b1_64 (join b65_96 (join b97_112 (join b113_120 (join b121_122 (leaf 997)))))) 38 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c124 : Goal 124 :=
  certify 124 (join b1_64 (join b65_96 (join b97_112 (join b113_120 (join b121_122 (join (leaf 677) (leaf 839))))))) 2 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c125 : Goal 125 :=
  certify 125 (join b1_64 (join b65_96 (join b97_112 (join b113_120 (join b121_124 (leaf 743)))))) 3 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c126 : Goal 126 :=
  certify 126 (join b1_64 (join b65_96 (join b97_112 (join b113_120 (join b121_124 (join (leaf 691) (leaf 929))))))) 12 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c127 : Goal 127 :=
  certify 127 (join b1_64 (join b65_96 (join b97_112 (join b113_120 (join b121_124 (join b125_126 (leaf 1103))))))) 12 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c128 : Goal 128 :=
  certify 128 (join b1_64 (join b65_96 (join b97_112 (join b113_120 (join b121_124 (join b125_126 (join (leaf 709) (leaf 1171)))))))) 7 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c129 : Goal 129 :=
  certify 129 (join b1_128 (leaf 733)) 35 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c130 : Goal 130 :=
  certify 130 (join b1_128 (join (leaf 727) (leaf 883))) 2 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c131 : Goal 131 :=
  certify 131 (join b1_128 (join b129_130 (leaf 863))) 7 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c132 : Goal 132 :=
  certify 132 (join b1_128 (join b129_130 (join (leaf 739) (leaf 773)))) 18 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c133 : Goal 133 :=
  certify 133 (join b1_128 (join b129_132 (leaf 1861))) 23 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c134 : Goal 134 :=
  certify 134 (join b1_128 (join b129_132 (join (leaf 751) (leaf 3089)))) 7 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c135 : Goal 135 :=
  certify 135 (join b1_128 (join b129_132 (join b133_134 (leaf 1051)))) 19 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c136 : Goal 136 :=
  certify 136 (join b1_128 (join b129_132 (join b133_134 (join (leaf 761) (leaf 2339))))) 59 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c137 : Goal 137 :=
  certify 137 (join b1_128 (join b129_136 (leaf 1601))) 31 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c138 : Goal 138 :=
  certify 138 (join b1_128 (join b129_136 (join (leaf 773) (leaf 809)))) 2 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c139 : Goal 139 :=
  certify 139 (join b1_128 (join b129_136 (join b137_138 (leaf 877)))) 6 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c140 : Goal 140 :=
  certify 140 (join b1_128 (join b129_136 (join b137_138 (join (leaf 797) (leaf 937))))) 12 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c141 : Goal 141 :=
  certify 141 (join b1_128 (join b129_136 (join b137_140 (leaf 1667)))) 19 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c142 : Goal 142 :=
  certify 142 (join b1_128 (join b129_136 (join b137_140 (join (leaf 811) (leaf 863))))) 11 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c143 : Goal 143 :=
  certify 143 (join b1_128 (join b129_136 (join b137_140 (join b141_142 (leaf 1061))))) 12 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c144 : Goal 144 :=
  certify 144 (join b1_128 (join b129_136 (join b137_140 (join b141_142 (join (leaf 823) (leaf 1009)))))) 22 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c145 : Goal 145 :=
  certify 145 (join b1_128 (join b129_144 (leaf 1109))) 40 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c146 : Goal 146 :=
  certify 146 (join b1_128 (join b129_144 (join (leaf 829) (leaf 1153)))) 3 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c147 : Goal 147 :=
  certify 147 (join b1_128 (join b129_144 (join b145_146 (leaf 1019)))) 34 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c148 : Goal 148 :=
  certify 148 (join b1_128 (join b129_144 (join b145_146 (join (leaf 853) (leaf 1609))))) 14 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c149 : Goal 149 :=
  certify 149 (join b1_128 (join b129_144 (join b145_148 (leaf 1103)))) 3 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c150 : Goal 150 :=
  certify 150 (join b1_128 (join b129_144 (join b145_148 (join (leaf 859) (leaf 1259))))) 6 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c151 : Goal 151 :=
  certify 151 (join b1_128 (join b129_144 (join b145_148 (join b149_150 (leaf 2371))))) 51 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c152 : Goal 152 :=
  certify 152 (join b1_128 (join b129_144 (join b145_148 (join b149_150 (join (leaf 877) (leaf 2633)))))) 3 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c153 : Goal 153 :=
  certify 153 (join b1_128 (join b129_144 (join b145_152 (leaf 907)))) 3 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c154 : Goal 154 :=
  certify 154 (join b1_128 (join b129_144 (join b145_152 (join (leaf 883) (leaf 967))))) 70 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c155 : Goal 155 :=
  certify 155 (join b1_128 (join b129_144 (join b145_152 (join b153_154 (leaf 997))))) 38 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c156 : Goal 156 :=
  certify 156 (join b1_128 (join b129_144 (join b145_152 (join b153_154 (join (leaf 907) (leaf 1327)))))) 24 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c157 : Goal 157 :=
  certify 157 (join b1_128 (join b129_144 (join b145_152 (join b153_156 (leaf 1009))))) 7 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c158 : Goal 158 :=
  certify 158 (join b1_128 (join b129_144 (join b145_152 (join b153_156 (join (leaf 919) (leaf 1033)))))) 3 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c159 : Goal 159 :=
  certify 159 (join b1_128 (join b129_144 (join b145_152 (join b153_156 (join b157_158 (leaf 2441)))))) 44 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c160 : Goal 160 :=
  certify 160 (join b1_128 (join b129_144 (join b145_152 (join b153_156 (join b157_158 (join (leaf 937) (leaf 1117))))))) 7 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c161 : Goal 161 :=
  certify 161 (join b1_128 (join b129_160 (leaf 1033))) 3 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c162 : Goal 162 :=
  certify 162 (join b1_128 (join b129_160 (join (leaf 947) (leaf 1723)))) 7 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c163 : Goal 163 :=
  certify 163 (join b1_128 (join b129_160 (join b161_162 (leaf 1091)))) 3 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c164 : Goal 164 :=
  certify 164 (join b1_128 (join b129_160 (join b161_162 (join (leaf 967) (leaf 1933))))) 3 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c165 : Goal 165 :=
  certify 165 (join b1_128 (join b129_160 (join b161_164 (leaf 1663)))) 15 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c166 : Goal 166 :=
  certify 166 (join b1_128 (join b129_160 (join b161_164 (join (leaf 977) (leaf 1301))))) 19 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c167 : Goal 167 :=
  certify 167 (join b1_128 (join b129_160 (join b161_164 (join b165_166 (leaf 1223))))) 7 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c168 : Goal 168 :=
  certify 168 (join b1_128 (join b129_160 (join b161_164 (join b165_166 (join (leaf 991) (leaf 1109)))))) 19 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c169 : Goal 169 :=
  certify 169 (join b1_128 (join b129_160 (join b161_168 (leaf 1709)))) 23 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c170 : Goal 170 :=
  certify 170 (join b1_128 (join b129_160 (join b161_168 (join (leaf 1009) (leaf 1193))))) 14 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c171 : Goal 171 :=
  certify 171 (join b1_128 (join b129_160 (join b161_168 (join b169_170 (leaf 1019))))) 2 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c172 : Goal 172 :=
  certify 172 (join b1_128 (join b129_160 (join b161_168 (join b169_170 (join (leaf 1019) (leaf 1021)))))) 7 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c173 : Goal 173 :=
  certify 173 (join b1_128 (join b129_160 (join b161_168 (join b169_172 (leaf 1303))))) 11 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c174 : Goal 174 :=
  certify 174 (join b1_128 (join b129_160 (join b161_168 (join b169_172 (join (leaf 1031) (leaf 1693)))))) 12 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c175 : Goal 175 :=
  certify 175 (join b1_128 (join b129_160 (join b161_168 (join b169_172 (join b173_174 (leaf 1427)))))) 12 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c176 : Goal 176 :=
  certify 176 (join b1_128 (join b129_160 (join b161_168 (join b169_172 (join b173_174 (join (leaf 1039) (leaf 1483))))))) 7 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c177 : Goal 177 :=
  certify 177 (join b1_128 (join b129_160 (join b161_176 (leaf 1879)))) 19 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c178 : Goal 178 :=
  certify 178 (join b1_128 (join b129_160 (join b161_176 (join (leaf 1051) (leaf 1697))))) 12 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c179 : Goal 179 :=
  certify 179 (join b1_128 (join b129_160 (join b161_176 (join b177_178 (leaf 1103))))) 2 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c180 : Goal 180 :=
  certify 180 (join b1_128 (join b129_160 (join b161_176 (join b177_178 (join (leaf 1063) (leaf 1301)))))) 19 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c181 : Goal 181 :=
  certify 181 (join b1_128 (join b129_160 (join b161_176 (join b177_180 (leaf 1459))))) 22 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c182 : Goal 182 :=
  certify 182 (join b1_128 (join b129_160 (join b161_176 (join b177_180 (join (leaf 1087) (leaf 2347)))))) 2 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c183 : Goal 183 :=
  certify 183 (join b1_128 (join b129_160 (join b161_176 (join b177_180 (join b181_182 (leaf 1657)))))) 7 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c184 : Goal 184 :=
  certify 184 (join b1_128 (join b129_160 (join b161_176 (join b177_180 (join b181_182 (join (leaf 1093) (leaf 1307))))))) 60 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c185 : Goal 185 :=
  certify 185 (join b1_128 (join b129_160 (join b161_176 (join b177_184 (leaf 2063))))) 12 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c186 : Goal 186 :=
  certify 186 (join b1_128 (join b129_160 (join b161_176 (join b177_184 (join (leaf 1103) (leaf 2221)))))) 12 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c187 : Goal 187 :=
  certify 187 (join b1_128 (join b129_160 (join b161_176 (join b177_184 (join b185_186 (leaf 1307)))))) 44 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c188 : Goal 188 :=
  certify 188 (join b1_128 (join b129_160 (join b161_176 (join b177_184 (join b185_186 (join (leaf 1117) (leaf 1471))))))) 43 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c189 : Goal 189 :=
  certify 189 (join b1_128 (join b129_160 (join b161_176 (join b177_184 (join b185_188 (leaf 2687)))))) 3 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c190 : Goal 190 :=
  certify 190 (join b1_128 (join b129_160 (join b161_176 (join b177_184 (join b185_188 (join (leaf 1129) (leaf 1367))))))) 6 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c191 : Goal 191 :=
  certify 191 (join b1_128 (join b129_160 (join b161_176 (join b177_184 (join b185_188 (join b189_190 (leaf 2089))))))) 15 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c192 : Goal 192 :=
  certify 192 (join b1_128 (join b129_160 (join b161_176 (join b177_184 (join b185_188 (join b189_190 (join (leaf 1153) (leaf 1543)))))))) 7 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c193 : Goal 193 :=
  certify 193 (join b1_128 (join b129_192 (leaf 2039))) 7 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c194 : Goal 194 :=
  certify 194 (join b1_128 (join b129_192 (join (leaf 1171) (leaf 1549)))) 15 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c195 : Goal 195 :=
  certify 195 (join b1_128 (join b129_192 (join b193_194 (leaf 1697)))) 7 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c196 : Goal 196 :=
  certify 196 (join b1_128 (join b129_192 (join b193_194 (join (leaf 1187) (leaf 1993))))) 31 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c197 : Goal 197 :=
  certify 197 (join b1_128 (join b129_192 (join b193_196 (leaf 1483)))) 7 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c198 : Goal 198 :=
  certify 198 (join b1_128 (join b129_192 (join b193_196 (join (leaf 1201) (leaf 1433))))) 2 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c199 : Goal 199 :=
  certify 199 (join b1_128 (join b129_192 (join b193_196 (join b197_198 (leaf 2131))))) 6 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c200 : Goal 200 :=
  certify 200 (join b1_128 (join b129_192 (join b193_196 (join b197_198 (join (leaf 1217) (leaf 1571)))))) 6 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c201 : Goal 201 :=
  certify 201 (join b1_128 (join b129_192 (join b193_200 (leaf 1627)))) 2 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c202 : Goal 202 :=
  certify 202 (join b1_128 (join b129_192 (join b193_200 (join (leaf 1229) (leaf 1307))))) 3 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c203 : Goal 203 :=
  certify 203 (join b1_128 (join b129_192 (join b193_200 (join b201_202 (leaf 1553))))) 11 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c204 : Goal 204 :=
  certify 204 (join b1_128 (join b129_192 (join b193_200 (join b201_202 (join (leaf 1237) (leaf 1877)))))) 10 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c205 : Goal 205 :=
  certify 205 (join b1_128 (join b129_192 (join b193_200 (join b201_204 (leaf 1423))))) 11 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c206 : Goal 206 :=
  certify 206 (join b1_128 (join b129_192 (join b193_200 (join b201_204 (join (leaf 1259) (leaf 1499)))))) 10 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c207 : Goal 207 :=
  certify 207 (join b1_128 (join b129_192 (join b193_200 (join b201_204 (join b205_206 (leaf 1699)))))) 12 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c208 : Goal 208 :=
  certify 208 (join b1_128 (join b129_192 (join b193_200 (join b201_204 (join b205_206 (join (leaf 1279) (leaf 2053))))))) 3 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c209 : Goal 209 :=
  certify 209 (join b1_128 (join b129_192 (join b193_208 (leaf 2063)))) 12 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c210 : Goal 210 :=
  certify 210 (join b1_128 (join b129_192 (join b193_208 (join (leaf 1289) (leaf 1303))))) 18 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c211 : Goal 211 :=
  certify 211 (join b1_128 (join b129_192 (join b193_208 (join b209_210 (leaf 3079))))) 11 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c212 : Goal 212 :=
  certify 212 (join b1_128 (join b129_192 (join b193_208 (join b209_210 (join (leaf 1297) (leaf 1451)))))) 7 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c213 : Goal 213 :=
  certify 213 (join b1_128 (join b129_192 (join b193_208 (join b209_212 (leaf 2857))))) 12 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c214 : Goal 214 :=
  certify 214 (join b1_128 (join b129_192 (join b193_208 (join b209_212 (join (leaf 1303) (leaf 1483)))))) 12 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c215 : Goal 215 :=
  certify 215 (join b1_128 (join b129_192 (join b193_208 (join b209_212 (join b213_214 (leaf 1459)))))) 3 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c216 : Goal 216 :=
  certify 216 (join b1_128 (join b129_192 (join b193_208 (join b209_212 (join b213_214 (join (leaf 1319) (leaf 1361))))))) 56 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c217 : Goal 217 :=
  certify 217 (join b1_128 (join b129_192 (join b193_208 (join b209_216 (leaf 1459))))) 18 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c218 : Goal 218 :=
  certify 218 (join b1_128 (join b129_192 (join b193_208 (join b209_216 (join (leaf 1327) (leaf 4271)))))) 15 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c219 : Goal 219 :=
  certify 219 (join b1_128 (join b129_192 (join b193_208 (join b209_216 (join b217_218 (leaf 3461)))))) 2 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c220 : Goal 220 :=
  certify 220 (join b1_128 (join b129_192 (join b193_208 (join b209_216 (join b217_218 (join (leaf 1367) (leaf 4051))))))) 28 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c221 : Goal 221 :=
  certify 221 (join b1_128 (join b129_192 (join b193_208 (join b209_216 (join b217_220 (leaf 1627)))))) 35 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c222 : Goal 222 :=
  certify 222 (join b1_128 (join b129_192 (join b193_208 (join b209_216 (join b217_220 (join (leaf 1381) (leaf 1523))))))) 10 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c223 : Goal 223 :=
  certify 223 (join b1_128 (join b129_192 (join b193_208 (join b209_216 (join b217_220 (join b221_222 (leaf 1583))))))) 12 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c224 : Goal 224 :=
  certify 224 (join b1_128 (join b129_192 (join b193_208 (join b209_216 (join b217_220 (join b221_222 (join (leaf 1409) (leaf 2281)))))))) 7 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c225 : Goal 225 :=
  certify 225 (join b1_128 (join b129_192 (join b193_224 (leaf 3607)))) 3 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c226 : Goal 226 :=
  certify 226 (join b1_128 (join b129_192 (join b193_224 (join (leaf 1427) (leaf 1753))))) 11 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c227 : Goal 227 :=
  certify 227 (join b1_128 (join b129_192 (join b193_224 (join b225_226 (leaf 1523))))) 7 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c228 : Goal 228 :=
  certify 228 (join b1_128 (join b129_192 (join b193_224 (join b225_226 (join (leaf 1433) (leaf 1553)))))) 12 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c229 : Goal 229 :=
  certify 229 (join b1_128 (join b129_192 (join b193_224 (join b225_228 (leaf 1453))))) 6 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c230 : Goal 230 :=
  certify 230 (join b1_128 (join b129_192 (join b193_224 (join b225_228 (join (leaf 1447) (leaf 3607)))))) 6 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c231 : Goal 231 :=
  certify 231 (join b1_128 (join b129_192 (join b193_224 (join b225_228 (join b229_230 (leaf 1619)))))) 2 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c232 : Goal 232 :=
  certify 232 (join b1_128 (join b129_192 (join b193_224 (join b225_228 (join b229_230 (join (leaf 1453) (leaf 2243))))))) 10 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c233 : Goal 233 :=
  certify 233 (join b1_128 (join b129_192 (join b193_224 (join b225_232 (leaf 4093))))) 47 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c234 : Goal 234 :=
  certify 234 (join b1_128 (join b129_192 (join b193_224 (join b225_232 (join (leaf 1471) (leaf 4007)))))) 2 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c235 : Goal 235 :=
  certify 235 (join b1_128 (join b129_192 (join b193_224 (join b225_232 (join b233_234 (leaf 2459)))))) 15 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c236 : Goal 236 :=
  certify 236 (join b1_128 (join b129_192 (join b193_224 (join b225_232 (join b233_234 (join (leaf 1483) (leaf 1511))))))) 19 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c237 : Goal 237 :=
  certify 237 (join b1_128 (join b129_192 (join b193_224 (join b225_232 (join b233_236 (leaf 1741)))))) 12 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c238 : Goal 238 :=
  certify 238 (join b1_128 (join b129_192 (join b193_224 (join b225_232 (join b233_236 (join (leaf 1489) (leaf 2591))))))) 3 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c239 : Goal 239 :=
  certify 239 (join b1_128 (join b129_192 (join b193_224 (join b225_232 (join b233_236 (join b237_238 (leaf 2207))))))) 11 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c240 : Goal 240 :=
  certify 240 (join b1_128 (join b129_192 (join b193_224 (join b225_232 (join b233_236 (join b237_238 (join (leaf 1499) (leaf 1613)))))))) 7 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c241 : Goal 241 :=
  certify 241 (join b1_128 (join b129_192 (join b193_224 (join b225_240 (leaf 2269))))) 19 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c242 : Goal 242 :=
  certify 242 (join b1_128 (join b129_192 (join b193_224 (join b225_240 (join (leaf 1523) (leaf 1993)))))) 11 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c243 : Goal 243 :=
  certify 243 (join b1_128 (join b129_192 (join b193_224 (join b225_240 (join b241_242 (leaf 1667)))))) 26 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c244 : Goal 244 :=
  certify 244 (join b1_128 (join b129_192 (join b193_224 (join b225_240 (join b241_242 (join (leaf 1543) (leaf 2131))))))) 14 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c245 : Goal 245 :=
  certify 245 (join b1_128 (join b129_192 (join b193_224 (join b225_240 (join b241_244 (leaf 3259)))))) 3 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c246 : Goal 246 :=
  certify 246 (join b1_128 (join b129_192 (join b193_224 (join b225_240 (join b241_244 (join (leaf 1553) (leaf 1669))))))) 40 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c247 : Goal 247 :=
  certify 247 (join b1_128 (join b129_192 (join b193_224 (join b225_240 (join b241_244 (join b245_246 (leaf 4691))))))) 7 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c248 : Goal 248 :=
  certify 248 (join b1_128 (join b129_192 (join b193_224 (join b225_240 (join b241_244 (join b245_246 (join (leaf 1567) (leaf 2237)))))))) 2 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c249 : Goal 249 :=
  certify 249 (join b1_128 (join b129_192 (join b193_224 (join b225_240 (join b241_248 (leaf 1913)))))) 22 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c250 : Goal 250 :=
  certify 250 (join b1_128 (join b129_192 (join b193_224 (join b225_240 (join b241_248 (join (leaf 1579) (leaf 2789))))))) 3 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c251 : Goal 251 :=
  certify 251 (join b1_128 (join b129_192 (join b193_224 (join b225_240 (join b241_248 (join b249_250 (leaf 1657))))))) 24 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c252 : Goal 252 :=
  certify 252 (join b1_128 (join b129_192 (join b193_224 (join b225_240 (join b241_248 (join b249_250 (join (leaf 1597) (leaf 1721)))))))) 15 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c253 : Goal 253 :=
  certify 253 (join b1_128 (join b129_192 (join b193_224 (join b225_240 (join b241_248 (join b249_252 (leaf 2003))))))) 10 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c254 : Goal 254 :=
  certify 254 (join b1_128 (join b129_192 (join b193_224 (join b225_240 (join b241_248 (join b249_252 (join (leaf 1607) (leaf 2423)))))))) 3 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c255 : Goal 255 :=
  certify 255 (join b1_128 (join b129_192 (join b193_224 (join b225_240 (join b241_248 (join b249_252 (join b253_254 (leaf 2017)))))))) 2 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c256 : Goal 256 :=
  certify 256 (join b1_128 (join b129_192 (join b193_224 (join b225_240 (join b241_248 (join b249_252 (join b253_254 (join (leaf 1613) (leaf 3257))))))))) 7 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c257 : Goal 257 :=
  certify 257 (join b1_256 (leaf 2837)) 3 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c258 : Goal 258 :=
  certify 258 (join b1_256 (join (leaf 1621) (leaf 5821))) 19 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c259 : Goal 259 :=
  certify 259 (join b1_256 (join b257_258 (leaf 4973))) 10 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c260 : Goal 260 :=
  certify 260 (join b1_256 (join b257_258 (join (leaf 1637) (leaf 2381)))) 11 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c261 : Goal 261 :=
  certify 261 (join b1_256 (join b257_260 (leaf 5527))) 7 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c262 : Goal 262 :=
  certify 262 (join b1_256 (join b257_260 (join (leaf 1663) (leaf 1933)))) 12 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c263 : Goal 263 :=
  certify 263 (join b1_256 (join b257_260 (join b261_262 (leaf 2339)))) 3 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c264 : Goal 264 :=
  certify 264 (join b1_256 (join b257_260 (join b261_262 (join (leaf 1669) (leaf 2153))))) 3 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c265 : Goal 265 :=
  certify 265 (join b1_256 (join b257_264 (leaf 2879))) 31 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c266 : Goal 266 :=
  certify 266 (join b1_256 (join b257_264 (join (leaf 1697) (leaf 1979)))) 46 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c267 : Goal 267 :=
  certify 267 (join b1_256 (join b257_264 (join b265_266 (leaf 2657)))) 7 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c268 : Goal 268 :=
  certify 268 (join b1_256 (join b257_264 (join b265_266 (join (leaf 1709) (leaf 2269))))) 22 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c269 : Goal 269 :=
  certify 269 (join b1_256 (join b257_264 (join b265_268 (leaf 2293)))) 30 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c270 : Goal 270 :=
  certify 270 (join b1_256 (join b257_264 (join b265_268 (join (leaf 1723) (leaf 2003))))) 14 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c271 : Goal 271 :=
  certify 271 (join b1_256 (join b257_264 (join b265_268 (join b269_270 (leaf 2131))))) 83 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c272 : Goal 272 :=
  certify 272 (join b1_256 (join b257_264 (join b265_268 (join b269_270 (join (leaf 1741) (leaf 3677)))))) 42 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c273 : Goal 273 :=
  certify 273 (join b1_256 (join b257_272 (leaf 2371))) 19 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c274 : Goal 274 :=
  certify 274 (join b1_256 (join b257_272 (join (leaf 1753) (leaf 7459)))) 3 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c275 : Goal 275 :=
  certify 275 (join b1_256 (join b257_272 (join b273_274 (leaf 1823)))) 7 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c276 : Goal 276 :=
  certify 276 (join b1_256 (join b257_272 (join b273_274 (join (leaf 1777) (leaf 2741))))) 11 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c277 : Goal 277 :=
  certify 277 (join b1_256 (join b257_272 (join b273_276 (leaf 3457)))) 11 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c278 : Goal 278 :=
  certify 278 (join b1_256 (join b257_272 (join b273_276 (join (leaf 1787) (leaf 2113))))) 12 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c279 : Goal 279 :=
  certify 279 (join b1_256 (join b257_272 (join b273_276 (join b277_278 (leaf 3727))))) 11 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c280 : Goal 280 :=
  certify 280 (join b1_256 (join b257_272 (join b273_276 (join b277_278 (join (leaf 1801) (leaf 3301)))))) 2 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c281 : Goal 281 :=
  certify 281 (join b1_256 (join b257_272 (join b273_280 (leaf 2711)))) 18 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c282 : Goal 282 :=
  certify 282 (join b1_256 (join b257_272 (join b273_280 (join (leaf 1823) (leaf 3109))))) 3 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c283 : Goal 283 :=
  certify 283 (join b1_256 (join b257_272 (join b273_280 (join b281_282 (leaf 3109))))) 14 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c284 : Goal 284 :=
  certify 284 (join b1_256 (join b257_272 (join b273_280 (join b281_282 (join (leaf 1847) (leaf 2791)))))) 14 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c285 : Goal 285 :=
  certify 285 (join b1_256 (join b257_272 (join b273_280 (join b281_284 (leaf 5501))))) 3 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c286 : Goal 286 :=
  certify 286 (join b1_256 (join b257_272 (join b273_280 (join b281_284 (join (leaf 1867) (leaf 8101)))))) 3 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c287 : Goal 287 :=
  certify 287 (join b1_256 (join b257_272 (join b273_280 (join b281_284 (join b285_286 (leaf 2311)))))) 19 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c288 : Goal 288 :=
  certify 288 (join b1_256 (join b257_272 (join b273_280 (join b281_284 (join b285_286 (join (leaf 1873) (leaf 4273))))))) 31 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c289 : Goal 289 :=
  certify 289 (join b1_256 (join b257_288 (leaf 2969))) 58 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c290 : Goal 290 :=
  certify 290 (join b1_256 (join b257_288 (join (leaf 1879) (leaf 3119)))) 15 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c291 : Goal 291 :=
  certify 291 (join b1_256 (join b257_288 (join b289_290 (leaf 2243)))) 7 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c292 : Goal 292 :=
  certify 292 (join b1_256 (join b257_288 (join b289_290 (join (leaf 1901) (leaf 2351))))) 23 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c293 : Goal 293 :=
  certify 293 (join b1_256 (join b257_288 (join b289_292 (leaf 2287)))) 24 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c294 : Goal 294 :=
  certify 294 (join b1_256 (join b257_288 (join b289_292 (join (leaf 1913) (leaf 2423))))) 3 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c295 : Goal 295 :=
  certify 295 (join b1_256 (join b257_288 (join b289_292 (join b293_294 (leaf 4253))))) 6 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c296 : Goal 296 :=
  certify 296 (join b1_256 (join b257_288 (join b289_292 (join b293_294 (join (leaf 1933) (leaf 3331)))))) 12 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c297 : Goal 297 :=
  certify 297 (join b1_256 (join b257_288 (join b289_296 (leaf 3617)))) 6 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c298 : Goal 298 :=
  certify 298 (join b1_256 (join b257_288 (join b289_296 (join (leaf 1951) (leaf 2903))))) 44 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c299 : Goal 299 :=
  certify 299 (join b1_256 (join b257_288 (join b289_296 (join b297_298 (leaf 2371))))) 38 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c300 : Goal 300 :=
  certify 300 (join b1_256 (join b257_288 (join b289_296 (join b297_298 (join (leaf 1979) (leaf 3457)))))) 11 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c301 : Goal 301 :=
  certify 301 (join b1_256 (join b257_288 (join b289_296 (join b297_300 (leaf 2179))))) 19 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c302 : Goal 302 :=
  certify 302 (join b1_256 (join b257_288 (join b289_296 (join b297_300 (join (leaf 1993) (leaf 2473)))))) 10 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c303 : Goal 303 :=
  certify 303 (join b1_256 (join b257_288 (join b289_296 (join b297_300 (join b301_302 (leaf 2179)))))) 22 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem c304 : Goal 304 :=
  certify 304 (join b1_256 (join b257_288 (join b289_296 (join b297_300 (join b301_302 (join (leaf 1999) (leaf 2441))))))) 15 (by decide +kernel) (by decide +kernel)

theorem seg4 : ∀ i : ℕ, 4 ≤ i → i ≤ 18 → Goal i :=
  append c4 (append c5 (append c6 (append c7 (append c8 (
    append c9 (append c10 (append c11 (append c12 (append c13 (
    append c14 (append c15 (append c16 (append c17 (append c18 (by intro i h₁ h₂; omega)))))))))))))))

theorem seg19 : ∀ i : ℕ, 19 ≤ i → i ≤ 33 → Goal i :=
  append c19 (append c20 (append c21 (append c22 (append c23 (
    append c24 (append c25 (append c26 (append c27 (append c28 (
    append c29 (append c30 (append c31 (append c32 (append c33 (by intro i h₁ h₂; omega)))))))))))))))

theorem seg34 : ∀ i : ℕ, 34 ≤ i → i ≤ 48 → Goal i :=
  append c34 (append c35 (append c36 (append c37 (append c38 (
    append c39 (append c40 (append c41 (append c42 (append c43 (
    append c44 (append c45 (append c46 (append c47 (append c48 (by intro i h₁ h₂; omega)))))))))))))))

theorem seg49 : ∀ i : ℕ, 49 ≤ i → i ≤ 63 → Goal i :=
  append c49 (append c50 (append c51 (append c52 (append c53 (
    append c54 (append c55 (append c56 (append c57 (append c58 (
    append c59 (append c60 (append c61 (append c62 (append c63 (by intro i h₁ h₂; omega)))))))))))))))

theorem seg64 : ∀ i : ℕ, 64 ≤ i → i ≤ 78 → Goal i :=
  append c64 (append c65 (append c66 (append c67 (append c68 (
    append c69 (append c70 (append c71 (append c72 (append c73 (
    append c74 (append c75 (append c76 (append c77 (append c78 (by intro i h₁ h₂; omega)))))))))))))))

theorem seg79 : ∀ i : ℕ, 79 ≤ i → i ≤ 93 → Goal i :=
  append c79 (append c80 (append c81 (append c82 (append c83 (
    append c84 (append c85 (append c86 (append c87 (append c88 (
    append c89 (append c90 (append c91 (append c92 (append c93 (by intro i h₁ h₂; omega)))))))))))))))

theorem seg94 : ∀ i : ℕ, 94 ≤ i → i ≤ 108 → Goal i :=
  append c94 (append c95 (append c96 (append c97 (append c98 (
    append c99 (append c100 (append c101 (append c102 (append c103 (
    append c104 (append c105 (append c106 (append c107 (append c108 (by intro i h₁ h₂; omega)))))))))))))))

theorem seg109 : ∀ i : ℕ, 109 ≤ i → i ≤ 123 → Goal i :=
  append c109 (append c110 (append c111 (append c112 (append c113 (
    append c114 (append c115 (append c116 (append c117 (append c118 (
    append c119 (append c120 (append c121 (append c122 (append c123 (by intro i h₁ h₂; omega)))))))))))))))

theorem seg124 : ∀ i : ℕ, 124 ≤ i → i ≤ 138 → Goal i :=
  append c124 (append c125 (append c126 (append c127 (append c128 (
    append c129 (append c130 (append c131 (append c132 (append c133 (
    append c134 (append c135 (append c136 (append c137 (append c138 (by intro i h₁ h₂; omega)))))))))))))))

theorem seg139 : ∀ i : ℕ, 139 ≤ i → i ≤ 153 → Goal i :=
  append c139 (append c140 (append c141 (append c142 (append c143 (
    append c144 (append c145 (append c146 (append c147 (append c148 (
    append c149 (append c150 (append c151 (append c152 (append c153 (by intro i h₁ h₂; omega)))))))))))))))

theorem seg154 : ∀ i : ℕ, 154 ≤ i → i ≤ 168 → Goal i :=
  append c154 (append c155 (append c156 (append c157 (append c158 (
    append c159 (append c160 (append c161 (append c162 (append c163 (
    append c164 (append c165 (append c166 (append c167 (append c168 (by intro i h₁ h₂; omega)))))))))))))))

theorem seg169 : ∀ i : ℕ, 169 ≤ i → i ≤ 183 → Goal i :=
  append c169 (append c170 (append c171 (append c172 (append c173 (
    append c174 (append c175 (append c176 (append c177 (append c178 (
    append c179 (append c180 (append c181 (append c182 (append c183 (by intro i h₁ h₂; omega)))))))))))))))

theorem seg184 : ∀ i : ℕ, 184 ≤ i → i ≤ 198 → Goal i :=
  append c184 (append c185 (append c186 (append c187 (append c188 (
    append c189 (append c190 (append c191 (append c192 (append c193 (
    append c194 (append c195 (append c196 (append c197 (append c198 (by intro i h₁ h₂; omega)))))))))))))))

theorem seg199 : ∀ i : ℕ, 199 ≤ i → i ≤ 213 → Goal i :=
  append c199 (append c200 (append c201 (append c202 (append c203 (
    append c204 (append c205 (append c206 (append c207 (append c208 (
    append c209 (append c210 (append c211 (append c212 (append c213 (by intro i h₁ h₂; omega)))))))))))))))

theorem seg214 : ∀ i : ℕ, 214 ≤ i → i ≤ 228 → Goal i :=
  append c214 (append c215 (append c216 (append c217 (append c218 (
    append c219 (append c220 (append c221 (append c222 (append c223 (
    append c224 (append c225 (append c226 (append c227 (append c228 (by intro i h₁ h₂; omega)))))))))))))))

theorem seg229 : ∀ i : ℕ, 229 ≤ i → i ≤ 243 → Goal i :=
  append c229 (append c230 (append c231 (append c232 (append c233 (
    append c234 (append c235 (append c236 (append c237 (append c238 (
    append c239 (append c240 (append c241 (append c242 (append c243 (by intro i h₁ h₂; omega)))))))))))))))

theorem seg244 : ∀ i : ℕ, 244 ≤ i → i ≤ 258 → Goal i :=
  append c244 (append c245 (append c246 (append c247 (append c248 (
    append c249 (append c250 (append c251 (append c252 (append c253 (
    append c254 (append c255 (append c256 (append c257 (append c258 (by intro i h₁ h₂; omega)))))))))))))))

theorem seg259 : ∀ i : ℕ, 259 ≤ i → i ≤ 273 → Goal i :=
  append c259 (append c260 (append c261 (append c262 (append c263 (
    append c264 (append c265 (append c266 (append c267 (append c268 (
    append c269 (append c270 (append c271 (append c272 (append c273 (by intro i h₁ h₂; omega)))))))))))))))

theorem seg274 : ∀ i : ℕ, 274 ≤ i → i ≤ 288 → Goal i :=
  append c274 (append c275 (append c276 (append c277 (append c278 (
    append c279 (append c280 (append c281 (append c282 (append c283 (
    append c284 (append c285 (append c286 (append c287 (append c288 (by intro i h₁ h₂; omega)))))))))))))))

theorem seg289 : ∀ i : ℕ, 289 ≤ i → i ≤ 303 → Goal i :=
  append c289 (append c290 (append c291 (append c292 (append c293 (
    append c294 (append c295 (append c296 (append c297 (append c298 (
    append c299 (append c300 (append c301 (append c302 (append c303 (by intro i h₁ h₂; omega)))))))))))))))

theorem seg304 : ∀ i : ℕ, 304 ≤ i → i ≤ 304 → Goal i :=
  append c304 (by intro i h₁ h₂; omega)

theorem interval : ∀ i : ℕ, 4 ≤ i → i ≤ 304 → Goal i := by
  intro i hlo hhi
  by_cases h18 : i ≤ 18
  · exact seg4 i (by omega) h18
  by_cases h33 : i ≤ 33
  · exact seg19 i (by omega) h33
  by_cases h48 : i ≤ 48
  · exact seg34 i (by omega) h48
  by_cases h63 : i ≤ 63
  · exact seg49 i (by omega) h63
  by_cases h78 : i ≤ 78
  · exact seg64 i (by omega) h78
  by_cases h93 : i ≤ 93
  · exact seg79 i (by omega) h93
  by_cases h108 : i ≤ 108
  · exact seg94 i (by omega) h108
  by_cases h123 : i ≤ 123
  · exact seg109 i (by omega) h123
  by_cases h138 : i ≤ 138
  · exact seg124 i (by omega) h138
  by_cases h153 : i ≤ 153
  · exact seg139 i (by omega) h153
  by_cases h168 : i ≤ 168
  · exact seg154 i (by omega) h168
  by_cases h183 : i ≤ 183
  · exact seg169 i (by omega) h183
  by_cases h198 : i ≤ 198
  · exact seg184 i (by omega) h198
  by_cases h213 : i ≤ 213
  · exact seg199 i (by omega) h213
  by_cases h228 : i ≤ 228
  · exact seg214 i (by omega) h228
  by_cases h243 : i ≤ 243
  · exact seg229 i (by omega) h243
  by_cases h258 : i ≤ 258
  · exact seg244 i (by omega) h258
  by_cases h273 : i ≤ 273
  · exact seg259 i (by omega) h273
  by_cases h288 : i ≤ 288
  · exact seg274 i (by omega) h288
  by_cases h303 : i ≤ 303
  · exact seg289 i (by omega) h303
  exact seg304 i (by omega) hhi

end Astra343

theorem OMA.solution : OMA.R_oeis_a343087_R1_H1_R1.H1 := Astra343.interval
