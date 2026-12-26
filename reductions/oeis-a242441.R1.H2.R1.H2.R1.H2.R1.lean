import OMAReductions.R_oeis_a242441_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a242441.R1.H2.R1.H2.R1 at n = 2298 (cases in [2149, 2298]). -/

namespace OMA.R_oeis_a242441_R1_H2_R1_H2_R1_H2_R1

private lemma pow_bits (p a n : ℕ) :
    ((n.bits.foldr (fun b v => (if b then v * v * a else v * v) % p) 1 : ℕ) : ZMod p) = (a : ZMod p) ^ n := by
  induction n using Nat.binaryRec' with
  | zero => simp
  | bit b n hb ih =>
    rw [Nat.bits_append_bit n b hb, List.foldr_cons, ZMod.natCast_mod]
    cases b <;> simp [Nat.bit_val, Nat.cast_mul, ih, two_mul, pow_add]

private lemma lucas_prime (p a : ℕ) (factors : List ℕ) (h1 : 1 < p) (hf : factors.prod = p - 1)
    (hp : ∀ q ∈ factors, q.Prime)
    (hc : let v (n : ℕ) := n.bits.foldr (fun b t => (if b then t * t * a else t * t) % p) 1
      v (p - 1) = 1 ∧ factors.all (fun q => decide (v ((p - 1) / q) ≠ 1)) = true) : p.Prime := by
  let v (n : ℕ) := n.bits.foldr (fun b t => (if b then t * t * a else t * t) % p) 1
  change v (p - 1) = 1 ∧ factors.all (fun q => decide (v ((p - 1) / q) ≠ 1)) = true at hc
  have hpow (n : ℕ) : (v n : ZMod p) = (a : ZMod p) ^ n := pow_bits p a n
  have hlt (n : ℕ) : v n < p := by
    cases hb : n.bits with
    | nil => dsimp only [v]; rw [hb]; exact h1
    | cons b bs =>
      dsimp only [v]; rw [hb, List.foldr_cons]
      exact Nat.mod_lt _ (by omega)
  apply lucas_primality p (a : ZMod p)
  · rw [← hpow, hc.1, Nat.cast_one]
  · intro q hq hd
    have hmem : q ∈ factors := mem_list_primes_of_dvd_prod (Nat.prime_iff.mp hq)
      (fun b hb => Nat.prime_iff.mp (hp b hb)) (hf ▸ hd)
    have hv : v ((p - 1) / q) ≠ 1 := of_decide_eq_true (List.all_eq_true.mp hc.2 q hmem)
    rw [← hpow]
    intro heq
    haveI : Fact (1 < p) := ⟨h1⟩
    have := congr_arg ZMod.val heq
    rw [ZMod.val_natCast_of_lt (hlt _), ZMod.val_one] at this
    exact hv this

private theorem exists_2149 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2149 ∧ p.Prime ∧ p < 2149 ∧ k ^ 2 * p ≡ 1 [MOD 2149] :=
  ⟨6, 1373, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2150 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2150 ∧ p.Prime ∧ p < 2150 ∧ k ^ 2 * p ≡ 1 [MOD 2150] :=
  ⟨3, 239, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2151 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2151 ∧ p.Prime ∧ p < 2151 ∧ k ^ 2 * p ≡ 1 [MOD 2151] :=
  ⟨7, 439, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2152 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2152 ∧ p.Prime ∧ p < 2152 ∧ k ^ 2 * p ≡ 1 [MOD 2152] :=
  ⟨3, 1913, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2153 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2153 ∧ p.Prime ∧ p < 2153 ∧ k ^ 2 * p ≡ 1 [MOD 2153] :=
  ⟨10, 1787, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2154 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2154 ∧ p.Prime ∧ p < 2154 ∧ k ^ 2 * p ≡ 1 [MOD 2154] :=
  ⟨13, 1453, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2155 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2155 ∧ p.Prime ∧ p < 2155 ∧ k ^ 2 * p ≡ 1 [MOD 2155] :=
  ⟨3, 479, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2156 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2156 ∧ p.Prime ∧ p < 2156 ∧ k ^ 2 * p ≡ 1 [MOD 2156] :=
  ⟨13, 421, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2157 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2157 ∧ p.Prime ∧ p < 2157 ∧ k ^ 2 * p ≡ 1 [MOD 2157] :=
  ⟨4, 1483, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2158 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2158 ∧ p.Prime ∧ p < 2158 ∧ k ^ 2 * p ≡ 1 [MOD 2158] :=
  ⟨9, 373, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2159 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2159 ∧ p.Prime ∧ p < 2159 ∧ k ^ 2 * p ≡ 1 [MOD 2159] :=
  ⟨16, 953, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2160 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2160 ∧ p.Prime ∧ p < 2160 ∧ k ^ 2 * p ≡ 1 [MOD 2160] :=
  ⟨11, 1321, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2161 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2161 ∧ p.Prime ∧ p < 2161 ∧ k ^ 2 * p ≡ 1 [MOD 2161] :=
  ⟨2, 1621, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2162 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2162 ∧ p.Prime ∧ p < 2162 ∧ k ^ 2 * p ≡ 1 [MOD 2162] :=
  ⟨5, 173, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2163 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2163 ∧ p.Prime ∧ p < 2163 ∧ k ^ 2 * p ≡ 1 [MOD 2163] :=
  ⟨2, 541, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2164 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2164 ∧ p.Prime ∧ p < 2164 ∧ k ^ 2 * p ≡ 1 [MOD 2164] :=
  ⟨27, 941, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2165 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2165 ∧ p.Prime ∧ p < 2165 ∧ k ^ 2 * p ≡ 1 [MOD 2165] :=
  ⟨6, 421, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2166 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2166 ∧ p.Prime ∧ p < 2166 ∧ k ^ 2 * p ≡ 1 [MOD 2166] :=
  ⟨5, 1213, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2167 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2167 ∧ p.Prime ∧ p < 2167 ∧ k ^ 2 * p ≡ 1 [MOD 2167] :=
  ⟨5, 1907, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2168 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2168 ∧ p.Prime ∧ p < 2168 ∧ k ^ 2 * p ≡ 1 [MOD 2168] :=
  ⟨3, 241, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2169 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2169 ∧ p.Prime ∧ p < 2169 ∧ k ^ 2 * p ≡ 1 [MOD 2169] :=
  ⟨2, 1627, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2170 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2170 ∧ p.Prime ∧ p < 2170 ∧ k ^ 2 * p ≡ 1 [MOD 2170] :=
  ⟨11, 1901, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2171 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2171 ∧ p.Prime ∧ p < 2171 ∧ k ^ 2 * p ≡ 1 [MOD 2171] :=
  ⟨15, 907, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2172 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2172 ∧ p.Prime ∧ p < 2172 ∧ k ^ 2 * p ≡ 1 [MOD 2172] :=
  ⟨23, 349, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2173 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2173 ∧ p.Prime ∧ p < 2173 ∧ k ^ 2 * p ≡ 1 [MOD 2173] :=
  ⟨13, 2083, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2174 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2174 ∧ p.Prime ∧ p < 2174 ∧ k ^ 2 * p ≡ 1 [MOD 2174] :=
  ⟨15, 1459, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2175 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2175 ∧ p.Prime ∧ p < 2175 ∧ k ^ 2 * p ≡ 1 [MOD 2175] :=
  ⟨13, 1879, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2176 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2176 ∧ p.Prime ∧ p < 2176 ∧ k ^ 2 * p ≡ 1 [MOD 2176] :=
  ⟨5, 2089, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2177 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2177 ∧ p.Prime ∧ p < 2177 ∧ k ^ 2 * p ≡ 1 [MOD 2177] :=
  ⟨8, 2143, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2178 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2178 ∧ p.Prime ∧ p < 2178 ∧ k ^ 2 * p ≡ 1 [MOD 2178] :=
  ⟨17, 829, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2179 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2179 ∧ p.Prime ∧ p < 2179 ∧ k ^ 2 * p ≡ 1 [MOD 2179] :=
  ⟨5, 523, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2180 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2180 ∧ p.Prime ∧ p < 2180 ∧ k ^ 2 * p ≡ 1 [MOD 2180] :=
  ⟨7, 89, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2181 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2181 ∧ p.Prime ∧ p < 2181 ∧ k ^ 2 * p ≡ 1 [MOD 2181] :=
  ⟨4, 409, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2182 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2182 ∧ p.Prime ∧ p < 2182 ∧ k ^ 2 * p ≡ 1 [MOD 2182] :=
  ⟨11, 541, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2183 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2183 ∧ p.Prime ∧ p < 2183 ∧ k ^ 2 * p ≡ 1 [MOD 2183] :=
  ⟨8, 307, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2184 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2184 ∧ p.Prime ∧ p < 2184 ∧ k ^ 2 * p ≡ 1 [MOD 2184] :=
  ⟨25, 1873, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2185 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2185 ∧ p.Prime ∧ p < 2185 ∧ k ^ 2 * p ≡ 1 [MOD 2185] :=
  ⟨8, 239, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2186 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2186 ∧ p.Prime ∧ p < 2186 ∧ k ^ 2 * p ≡ 1 [MOD 2186] :=
  ⟨5, 787, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2187 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2187 ∧ p.Prime ∧ p < 2187 ∧ k ^ 2 * p ≡ 1 [MOD 2187] :=
  ⟨2, 547, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2188 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2188 ∧ p.Prime ∧ p < 2188 ∧ k ^ 2 * p ≡ 1 [MOD 2188] :=
  ⟨9, 2161, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2189 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2189 ∧ p.Prime ∧ p < 2189 ∧ k ^ 2 * p ≡ 1 [MOD 2189] :=
  ⟨12, 2113, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2190 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2190 ∧ p.Prime ∧ p < 2190 ∧ k ^ 2 * p ≡ 1 [MOD 2190] :=
  ⟨7, 1609, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2191 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2191 ∧ p.Prime ∧ p < 2191 ∧ k ^ 2 * p ≡ 1 [MOD 2191] :=
  ⟨3, 487, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2192 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2192 ∧ p.Prime ∧ p < 2192 ∧ k ^ 2 * p ≡ 1 [MOD 2192] :=
  ⟨9, 433, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2193 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2193 ∧ p.Prime ∧ p < 2193 ∧ k ^ 2 * p ≡ 1 [MOD 2193] :=
  ⟨5, 1579, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2194 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2194 ∧ p.Prime ∧ p < 2194 ∧ k ^ 2 * p ≡ 1 [MOD 2194] :=
  ⟨17, 1283, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2195 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2195 ∧ p.Prime ∧ p < 2195 ∧ k ^ 2 * p ≡ 1 [MOD 2195] :=
  ⟨6, 61, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2196 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2196 ∧ p.Prime ∧ p < 2196 ∧ k ^ 2 * p ≡ 1 [MOD 2196] :=
  ⟨5, 1669, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2197 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2197 ∧ p.Prime ∧ p < 2197 ∧ k ^ 2 * p ≡ 1 [MOD 2197] :=
  ⟨8, 103, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2198 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2198 ∧ p.Prime ∧ p < 2198 ∧ k ^ 2 * p ≡ 1 [MOD 2198] :=
  ⟨3, 977, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2199 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2199 ∧ p.Prime ∧ p < 2199 ∧ k ^ 2 * p ≡ 1 [MOD 2199] :=
  ⟨4, 1237, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2200 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2200 ∧ p.Prime ∧ p < 2200 ∧ k ^ 2 * p ≡ 1 [MOD 2200] :=
  ⟨7, 449, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2201 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2201 ∧ p.Prime ∧ p < 2201 ∧ k ^ 2 * p ≡ 1 [MOD 2201] :=
  ⟨5, 2113, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2202 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2202 ∧ p.Prime ∧ p < 2202 ∧ k ^ 2 * p ≡ 1 [MOD 2202] :=
  ⟨7, 1483, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2203 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2203 ∧ p.Prime ∧ p < 2203 ∧ k ^ 2 * p ≡ 1 [MOD 2203] :=
  ⟨8, 1549, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2204 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2204 ∧ p.Prime ∧ p < 2204 ∧ k ^ 2 * p ≡ 1 [MOD 2204] :=
  ⟨11, 1949, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2205 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2205 ∧ p.Prime ∧ p < 2205 ∧ k ^ 2 * p ≡ 1 [MOD 2205] :=
  ⟨8, 379, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2206 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2206 ∧ p.Prime ∧ p < 2206 ∧ k ^ 2 * p ≡ 1 [MOD 2206] :=
  ⟨5, 353, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2207 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2207 ∧ p.Prime ∧ p < 2207 ∧ k ^ 2 * p ≡ 1 [MOD 2207] :=
  ⟨6, 797, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2208 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2208 ∧ p.Prime ∧ p < 2208 ∧ k ^ 2 * p ≡ 1 [MOD 2208] :=
  ⟨11, 73, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2209 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2209 ∧ p.Prime ∧ p < 2209 ∧ k ^ 2 * p ≡ 1 [MOD 2209] :=
  ⟨2, 1657, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2210 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2210 ∧ p.Prime ∧ p < 2210 ∧ k ^ 2 * p ≡ 1 [MOD 2210] :=
  ⟨7, 1759, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2211 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2211 ∧ p.Prime ∧ p < 2211 ∧ k ^ 2 * p ≡ 1 [MOD 2211] :=
  ⟨4, 691, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2212 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2212 ∧ p.Prime ∧ p < 2212 ∧ k ^ 2 * p ≡ 1 [MOD 2212] :=
  ⟨3, 1229, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2213 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2213 ∧ p.Prime ∧ p < 2213 ∧ k ^ 2 * p ≡ 1 [MOD 2213] :=
  ⟨7, 271, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2214 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2214 ∧ p.Prime ∧ p < 2214 ∧ k ^ 2 * p ≡ 1 [MOD 2214] :=
  ⟨13, 2083, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2215 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2215 ∧ p.Prime ∧ p < 2215 ∧ k ^ 2 * p ≡ 1 [MOD 2215] :=
  ⟨14, 1051, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2216 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2216 ∧ p.Prime ∧ p < 2216 ∧ k ^ 2 * p ≡ 1 [MOD 2216] :=
  ⟨11, 641, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2217 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2217 ∧ p.Prime ∧ p < 2217 ∧ k ^ 2 * p ≡ 1 [MOD 2217] :=
  ⟨2, 1663, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2218 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2218 ∧ p.Prime ∧ p < 2218 ∧ k ^ 2 * p ≡ 1 [MOD 2218] :=
  ⟨5, 1597, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2219 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2219 ∧ p.Prime ∧ p < 2219 ∧ k ^ 2 * p ≡ 1 [MOD 2219] :=
  ⟨15, 1933, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2220 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2220 ∧ p.Prime ∧ p < 2220 ∧ k ^ 2 * p ≡ 1 [MOD 2220] :=
  ⟨11, 1321, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2221 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2221 ∧ p.Prime ∧ p < 2221 ∧ k ^ 2 * p ≡ 1 [MOD 2221] :=
  ⟨8, 937, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2222 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2222 ∧ p.Prime ∧ p < 2222 ∧ k ^ 2 * p ≡ 1 [MOD 2222] :=
  ⟨5, 1511, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2223 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2223 ∧ p.Prime ∧ p < 2223 ∧ k ^ 2 * p ≡ 1 [MOD 2223] :=
  ⟨4, 139, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2224 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2224 ∧ p.Prime ∧ p < 2224 ∧ k ^ 2 * p ≡ 1 [MOD 2224] :=
  ⟨5, 89, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2225 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2225 ∧ p.Prime ∧ p < 2225 ∧ k ^ 2 * p ≡ 1 [MOD 2225] :=
  ⟨2, 1669, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2226 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2226 ∧ p.Prime ∧ p < 2226 ∧ k ^ 2 * p ≡ 1 [MOD 2226] :=
  ⟨5, 2137, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2227 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2227 ∧ p.Prime ∧ p < 2227 ∧ k ^ 2 * p ≡ 1 [MOD 2227] :=
  ⟨2, 557, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2228 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2228 ∧ p.Prime ∧ p < 2228 ∧ k ^ 2 * p ≡ 1 [MOD 2228] :=
  ⟨3, 1733, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2229 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2229 ∧ p.Prime ∧ p < 2229 ∧ k ^ 2 * p ≡ 1 [MOD 2229] :=
  ⟨10, 691, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2230 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2230 ∧ p.Prime ∧ p < 2230 ∧ k ^ 2 * p ≡ 1 [MOD 2230] :=
  ⟨9, 881, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2231 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2231 ∧ p.Prime ∧ p < 2231 ∧ k ^ 2 * p ≡ 1 [MOD 2231] :=
  ⟨8, 1987, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2232 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2232 ∧ p.Prime ∧ p < 2232 ∧ k ^ 2 * p ≡ 1 [MOD 2232] :=
  ⟨7, 1321, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2233 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2233 ∧ p.Prime ∧ p < 2233 ∧ k ^ 2 * p ≡ 1 [MOD 2233] :=
  ⟨4, 977, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2234 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2234 ∧ p.Prime ∧ p < 2234 ∧ k ^ 2 * p ≡ 1 [MOD 2234] :=
  ⟨5, 983, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2235 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2235 ∧ p.Prime ∧ p < 2235 ∧ k ^ 2 * p ≡ 1 [MOD 2235] :=
  ⟨14, 1471, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2236 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2236 ∧ p.Prime ∧ p < 2236 ∧ k ^ 2 * p ≡ 1 [MOD 2236] :=
  ⟨9, 1049, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2237 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2237 ∧ p.Prime ∧ p < 2237 ∧ k ^ 2 * p ≡ 1 [MOD 2237] :=
  ⟨5, 179, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2238 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2238 ∧ p.Prime ∧ p < 2238 ∧ k ^ 2 * p ≡ 1 [MOD 2238] :=
  ⟨11, 37, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2239 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2239 ∧ p.Prime ∧ p < 2239 ∧ k ^ 2 * p ≡ 1 [MOD 2239] :=
  ⟨5, 1433, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2240 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2240 ∧ p.Prime ∧ p < 2240 ∧ k ^ 2 * p ≡ 1 [MOD 2240] :=
  ⟨11, 1481, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2241 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2241 ∧ p.Prime ∧ p < 2241 ∧ k ^ 2 * p ≡ 1 [MOD 2241] :=
  ⟨23, 1237, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2242 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2242 ∧ p.Prime ∧ p < 2242 ∧ k ^ 2 * p ≡ 1 [MOD 2242] :=
  ⟨3, 1993, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2243 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2243 ∧ p.Prime ∧ p < 2243 ∧ k ^ 2 * p ≡ 1 [MOD 2243] :=
  ⟨3, 997, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2244 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2244 ∧ p.Prime ∧ p < 2244 ∧ k ^ 2 * p ≡ 1 [MOD 2244] :=
  ⟨7, 229, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2245 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2245 ∧ p.Prime ∧ p < 2245 ∧ k ^ 2 * p ≡ 1 [MOD 2245] :=
  ⟨3, 499, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2246 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2246 ∧ p.Prime ∧ p < 2246 ∧ k ^ 2 * p ≡ 1 [MOD 2246] :=
  ⟨3, 1747, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2247 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2247 ∧ p.Prime ∧ p < 2247 ∧ k ^ 2 * p ≡ 1 [MOD 2247] :=
  ⟨13, 1303, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2248 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2248 ∧ p.Prime ∧ p < 2248 ∧ k ^ 2 * p ≡ 1 [MOD 2248] :=
  ⟨3, 1249, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2249 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2249 ∧ p.Prime ∧ p < 2249 ∧ k ^ 2 * p ≡ 1 [MOD 2249] :=
  ⟨6, 1187, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2250 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2250 ∧ p.Prime ∧ p < 2250 ∧ k ^ 2 * p ≡ 1 [MOD 2250] :=
  ⟨7, 1699, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2251 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2251 ∧ p.Prime ∧ p < 2251 ∧ k ^ 2 * p ≡ 1 [MOD 2251] :=
  ⟨2, 563, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2252 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2252 ∧ p.Prime ∧ p < 2252 ∧ k ^ 2 * p ≡ 1 [MOD 2252] :=
  ⟨9, 2113, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2253 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2253 ∧ p.Prime ∧ p < 2253 ∧ k ^ 2 * p ≡ 1 [MOD 2253] :=
  ⟨4, 1549, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2254 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2254 ∧ p.Prime ∧ p < 2254 ∧ k ^ 2 * p ≡ 1 [MOD 2254] :=
  ⟨5, 541, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2255 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2255 ∧ p.Prime ∧ p < 2255 ∧ k ^ 2 * p ≡ 1 [MOD 2255] :=
  ⟨8, 599, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2256 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2256 ∧ p.Prime ∧ p < 2256 ∧ k ^ 2 * p ≡ 1 [MOD 2256] :=
  ⟨17, 1249, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2257 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2257 ∧ p.Prime ∧ p < 2257 ∧ k ^ 2 * p ≡ 1 [MOD 2257] :=
  ⟨2, 1693, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2258 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2258 ∧ p.Prime ∧ p < 2258 ∧ k ^ 2 * p ≡ 1 [MOD 2258] :=
  ⟨3, 251, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2259 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2259 ∧ p.Prime ∧ p < 2259 ∧ k ^ 2 * p ≡ 1 [MOD 2259] :=
  ⟨11, 2203, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2260 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2260 ∧ p.Prime ∧ p < 2260 ∧ k ^ 2 * p ≡ 1 [MOD 2260] :=
  ⟨19, 601, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2261 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2261 ∧ p.Prime ∧ p < 2261 ∧ k ^ 2 * p ≡ 1 [MOD 2261] :=
  ⟨9, 1619, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2262 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2262 ∧ p.Prime ∧ p < 2262 ∧ k ^ 2 * p ≡ 1 [MOD 2262] :=
  ⟨5, 181, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2263 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2263 ∧ p.Prime ∧ p < 2263 ∧ k ^ 2 * p ≡ 1 [MOD 2263] :=
  ⟨3, 503, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2264 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2264 ∧ p.Prime ∧ p < 2264 ∧ k ^ 2 * p ≡ 1 [MOD 2264] :=
  ⟨11, 1553, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2265 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2265 ∧ p.Prime ∧ p < 2265 ∧ k ^ 2 * p ≡ 1 [MOD 2265] :=
  ⟨2, 1699, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2266 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2266 ∧ p.Prime ∧ p < 2266 ∧ k ^ 2 * p ≡ 1 [MOD 2266] :=
  ⟨3, 1259, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2267 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2267 ∧ p.Prime ∧ p < 2267 ∧ k ^ 2 * p ≡ 1 [MOD 2267] :=
  ⟨14, 1307, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2268 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2268 ∧ p.Prime ∧ p < 2268 ∧ k ^ 2 * p ≡ 1 [MOD 2268] :=
  ⟨13, 1597, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2269 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2269 ∧ p.Prime ∧ p < 2269 ∧ k ^ 2 * p ≡ 1 [MOD 2269] :=
  ⟨3, 2017, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2270 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2270 ∧ p.Prime ∧ p < 2270 ∧ k ^ 2 * p ≡ 1 [MOD 2270] :=
  ⟨3, 1009, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2271 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2271 ∧ p.Prime ∧ p < 2271 ∧ k ^ 2 * p ≡ 1 [MOD 2271] :=
  ⟨8, 1171, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2272 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2272 ∧ p.Prime ∧ p < 2272 ∧ k ^ 2 * p ≡ 1 [MOD 2272] :=
  ⟨7, 881, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2273 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2273 ∧ p.Prime ∧ p < 2273 ∧ k ^ 2 * p ≡ 1 [MOD 2273] :=
  ⟨4, 2131, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2274 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2274 ∧ p.Prime ∧ p < 2274 ∧ k ^ 2 * p ≡ 1 [MOD 2274] :=
  ⟨7, 1021, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2275 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2275 ∧ p.Prime ∧ p < 2275 ∧ k ^ 2 * p ≡ 1 [MOD 2275] :=
  ⟨2, 569, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2276 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2276 ∧ p.Prime ∧ p < 2276 ∧ k ^ 2 * p ≡ 1 [MOD 2276] :=
  ⟨7, 929, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2277 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2277 ∧ p.Prime ∧ p < 2277 ∧ k ^ 2 * p ≡ 1 [MOD 2277] :=
  ⟨5, 1093, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2278 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2278 ∧ p.Prime ∧ p < 2278 ∧ k ^ 2 * p ≡ 1 [MOD 2278] :=
  ⟨29, 967, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2279 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2279 ∧ p.Prime ∧ p < 2279 ∧ k ^ 2 * p ≡ 1 [MOD 2279] :=
  ⟨3, 1013, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2280 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2280 ∧ p.Prime ∧ p < 2280 ∧ k ^ 2 * p ≡ 1 [MOD 2280] :=
  ⟨7, 1489, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2281 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2281 ∧ p.Prime ∧ p < 2281 ∧ k ^ 2 * p ≡ 1 [MOD 2281] :=
  ⟨22, 919, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2282 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2282 ∧ p.Prime ∧ p < 2282 ∧ k ^ 2 * p ≡ 1 [MOD 2282] :=
  ⟨15, 71, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2283 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2283 ∧ p.Prime ∧ p < 2283 ∧ k ^ 2 * p ≡ 1 [MOD 2283] :=
  ⟨2, 571, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2284 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2284 ∧ p.Prime ∧ p < 2284 ∧ k ^ 2 * p ≡ 1 [MOD 2284] :=
  ⟨29, 1013, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2285 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2285 ∧ p.Prime ∧ p < 2285 ∧ k ^ 2 * p ≡ 1 [MOD 2285] :=
  ⟨4, 1571, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2286 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2286 ∧ p.Prime ∧ p < 2286 ∧ k ^ 2 * p ≡ 1 [MOD 2286] :=
  ⟨5, 823, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2287 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2287 ∧ p.Prime ∧ p < 2287 ∧ k ^ 2 * p ≡ 1 [MOD 2287] :=
  ⟨16, 2153, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2288 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2288 ∧ p.Prime ∧ p < 2288 ∧ k ^ 2 * p ≡ 1 [MOD 2288] :=
  ⟨9, 113, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2289 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2289 ∧ p.Prime ∧ p < 2289 ∧ k ^ 2 * p ≡ 1 [MOD 2289] :=
  ⟨10, 2083, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2290 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2290 ∧ p.Prime ∧ p < 2290 ∧ k ^ 2 * p ≡ 1 [MOD 2290] :=
  ⟨3, 509, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2291 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2291 ∧ p.Prime ∧ p < 2291 ∧ k ^ 2 * p ≡ 1 [MOD 2291] :=
  ⟨5, 1283, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2292 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2292 ∧ p.Prime ∧ p < 2292 ∧ k ^ 2 * p ≡ 1 [MOD 2292] :=
  ⟨5, 2017, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2293 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2293 ∧ p.Prime ∧ p < 2293 ∧ k ^ 2 * p ≡ 1 [MOD 2293] :=
  ⟨33, 977, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2294 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2294 ∧ p.Prime ∧ p < 2294 ∧ k ^ 2 * p ≡ 1 [MOD 2294] :=
  ⟨13, 733, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2295 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2295 ∧ p.Prime ∧ p < 2295 ∧ k ^ 2 * p ≡ 1 [MOD 2295] :=
  ⟨4, 1291, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2296 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2296 ∧ p.Prime ∧ p < 2296 ∧ k ^ 2 * p ≡ 1 [MOD 2296] :=
  ⟨15, 449, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2297 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2297 ∧ p.Prime ∧ p < 2297 ∧ k ^ 2 * p ≡ 1 [MOD 2297] :=
  ⟨2, 1723, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2298 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2298 ∧ p.Prime ∧ p < 2298 ∧ k ^ 2 * p ≡ 1 [MOD 2298] :=
  ⟨11, 19, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩

private theorem block_2149_2173 (n : ℕ) (hlo : 2149 ≤ n) (hhi : n ≤ 2173) :
    ∃ k p : ℕ, 0 < k ∧ k ^ 2 < n ∧ p.Prime ∧ p < n ∧ k ^ 2 * p ≡ 1 [MOD n] := by
  interval_cases n
  · exact exists_2149
  · exact exists_2150
  · exact exists_2151
  · exact exists_2152
  · exact exists_2153
  · exact exists_2154
  · exact exists_2155
  · exact exists_2156
  · exact exists_2157
  · exact exists_2158
  · exact exists_2159
  · exact exists_2160
  · exact exists_2161
  · exact exists_2162
  · exact exists_2163
  · exact exists_2164
  · exact exists_2165
  · exact exists_2166
  · exact exists_2167
  · exact exists_2168
  · exact exists_2169
  · exact exists_2170
  · exact exists_2171
  · exact exists_2172
  · exact exists_2173
private theorem block_2174_2198 (n : ℕ) (hlo : 2174 ≤ n) (hhi : n ≤ 2198) :
    ∃ k p : ℕ, 0 < k ∧ k ^ 2 < n ∧ p.Prime ∧ p < n ∧ k ^ 2 * p ≡ 1 [MOD n] := by
  interval_cases n
  · exact exists_2174
  · exact exists_2175
  · exact exists_2176
  · exact exists_2177
  · exact exists_2178
  · exact exists_2179
  · exact exists_2180
  · exact exists_2181
  · exact exists_2182
  · exact exists_2183
  · exact exists_2184
  · exact exists_2185
  · exact exists_2186
  · exact exists_2187
  · exact exists_2188
  · exact exists_2189
  · exact exists_2190
  · exact exists_2191
  · exact exists_2192
  · exact exists_2193
  · exact exists_2194
  · exact exists_2195
  · exact exists_2196
  · exact exists_2197
  · exact exists_2198
private theorem block_2199_2223 (n : ℕ) (hlo : 2199 ≤ n) (hhi : n ≤ 2223) :
    ∃ k p : ℕ, 0 < k ∧ k ^ 2 < n ∧ p.Prime ∧ p < n ∧ k ^ 2 * p ≡ 1 [MOD n] := by
  interval_cases n
  · exact exists_2199
  · exact exists_2200
  · exact exists_2201
  · exact exists_2202
  · exact exists_2203
  · exact exists_2204
  · exact exists_2205
  · exact exists_2206
  · exact exists_2207
  · exact exists_2208
  · exact exists_2209
  · exact exists_2210
  · exact exists_2211
  · exact exists_2212
  · exact exists_2213
  · exact exists_2214
  · exact exists_2215
  · exact exists_2216
  · exact exists_2217
  · exact exists_2218
  · exact exists_2219
  · exact exists_2220
  · exact exists_2221
  · exact exists_2222
  · exact exists_2223
private theorem block_2224_2248 (n : ℕ) (hlo : 2224 ≤ n) (hhi : n ≤ 2248) :
    ∃ k p : ℕ, 0 < k ∧ k ^ 2 < n ∧ p.Prime ∧ p < n ∧ k ^ 2 * p ≡ 1 [MOD n] := by
  interval_cases n
  · exact exists_2224
  · exact exists_2225
  · exact exists_2226
  · exact exists_2227
  · exact exists_2228
  · exact exists_2229
  · exact exists_2230
  · exact exists_2231
  · exact exists_2232
  · exact exists_2233
  · exact exists_2234
  · exact exists_2235
  · exact exists_2236
  · exact exists_2237
  · exact exists_2238
  · exact exists_2239
  · exact exists_2240
  · exact exists_2241
  · exact exists_2242
  · exact exists_2243
  · exact exists_2244
  · exact exists_2245
  · exact exists_2246
  · exact exists_2247
  · exact exists_2248
private theorem block_2249_2273 (n : ℕ) (hlo : 2249 ≤ n) (hhi : n ≤ 2273) :
    ∃ k p : ℕ, 0 < k ∧ k ^ 2 < n ∧ p.Prime ∧ p < n ∧ k ^ 2 * p ≡ 1 [MOD n] := by
  interval_cases n
  · exact exists_2249
  · exact exists_2250
  · exact exists_2251
  · exact exists_2252
  · exact exists_2253
  · exact exists_2254
  · exact exists_2255
  · exact exists_2256
  · exact exists_2257
  · exact exists_2258
  · exact exists_2259
  · exact exists_2260
  · exact exists_2261
  · exact exists_2262
  · exact exists_2263
  · exact exists_2264
  · exact exists_2265
  · exact exists_2266
  · exact exists_2267
  · exact exists_2268
  · exact exists_2269
  · exact exists_2270
  · exact exists_2271
  · exact exists_2272
  · exact exists_2273
private theorem block_2274_2298 (n : ℕ) (hlo : 2274 ≤ n) (hhi : n ≤ 2298) :
    ∃ k p : ℕ, 0 < k ∧ k ^ 2 < n ∧ p.Prime ∧ p < n ∧ k ^ 2 * p ≡ 1 [MOD n] := by
  interval_cases n
  · exact exists_2274
  · exact exists_2275
  · exact exists_2276
  · exact exists_2277
  · exact exists_2278
  · exact exists_2279
  · exact exists_2280
  · exact exists_2281
  · exact exists_2282
  · exact exists_2283
  · exact exists_2284
  · exact exists_2285
  · exact exists_2286
  · exact exists_2287
  · exact exists_2288
  · exact exists_2289
  · exact exists_2290
  · exact exists_2291
  · exact exists_2292
  · exact exists_2293
  · exact exists_2294
  · exact exists_2295
  · exact exists_2296
  · exact exists_2297
  · exact exists_2298

private theorem of_range (n : ℕ) (hlo : 2149 ≤ n) (hN : n ≤ 2298) :
    ∃ k p : ℕ, 0 < k ∧ k ^ 2 < n ∧ p.Prime ∧ p < n ∧ k ^ 2 * p ≡ 1 [MOD n] := by
  rcases Nat.lt_or_ge n 2174 with h2174 | h2174
  · exact block_2149_2173 n hlo (Nat.lt_succ_iff.mp h2174)
  rcases Nat.lt_or_ge n 2199 with h2199 | h2199
  · exact block_2174_2198 n h2174 (Nat.lt_succ_iff.mp h2199)
  rcases Nat.lt_or_ge n 2224 with h2224 | h2224
  · exact block_2199_2223 n h2199 (Nat.lt_succ_iff.mp h2224)
  rcases Nat.lt_or_ge n 2249 with h2249 | h2249
  · exact block_2224_2248 n h2224 (Nat.lt_succ_iff.mp h2249)
  rcases Nat.lt_or_ge n 2274 with h2274 | h2274
  · exact block_2249_2273 n h2249 (Nat.lt_succ_iff.mp h2274)
  exact block_2274_2298 n h2274 hN

def H1 : Prop := ∀ n : ℕ, 2148 < n → n ≤ 2298 → ∃ k p : ℕ, 0 < k ∧ k ^ 2 < n ∧ p.Prime ∧ p < n ∧ k ^ 2 * p ≡ 1 [MOD n]

def H2 : Prop := ∀ n : ℕ, 2298 < n → ∃ k p : ℕ, 0 < k ∧ k ^ 2 < n ∧ p.Prime ∧ p < n ∧ k ^ 2 * p ≡ 1 [MOD n]

theorem H1_holds : H1 := by
  intro n hlo hhi
  have hl : 2149 ≤ n := by omega
  exact of_range n hl hhi

theorem main : H1 → H2 → OMA.R_oeis_a242441_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 2298
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a242441_R1_H2_R1_H2_R1_H2_R1
