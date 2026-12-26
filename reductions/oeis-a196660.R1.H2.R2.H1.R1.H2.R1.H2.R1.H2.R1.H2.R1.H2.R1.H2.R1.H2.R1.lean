import OMAReductions.R_oeis_a196660_R1_H2_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a196660.R1.H2.R2.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 2221 (cases in [2072, 2221]). -/

namespace OMA.R_oeis_a196660_R1_H2_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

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

private theorem exists_2072 (ho : Odd 2072) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2072) ∣ p + 1 ∧ p < 2072 * 2072 :=
  by exact absurd ho (by decide)
private theorem exists_2073 (ho : Odd 2073) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2073) ∣ p + 1 ∧ p < 2073 * 2073 :=
  ⟨8291, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2074 (ho : Odd 2074) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2074) ∣ p + 1 ∧ p < 2074 * 2074 :=
  by exact absurd ho (by decide)
private theorem exists_2075 (ho : Odd 2075) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2075) ∣ p + 1 ∧ p < 2075 * 2075 :=
  ⟨20749, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2076 (ho : Odd 2076) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2076) ∣ p + 1 ∧ p < 2076 * 2076 :=
  by exact absurd ho (by decide)
private theorem exists_2077 (ho : Odd 2077) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2077) ∣ p + 1 ∧ p < 2077 * 2077 :=
  ⟨4153, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2078 (ho : Odd 2078) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2078) ∣ p + 1 ∧ p < 2078 * 2078 :=
  by exact absurd ho (by decide)
private theorem exists_2079 (ho : Odd 2079) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2079) ∣ p + 1 ∧ p < 2079 * 2079 :=
  ⟨4157, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2080 (ho : Odd 2080) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2080) ∣ p + 1 ∧ p < 2080 * 2080 :=
  by exact absurd ho (by decide)
private theorem exists_2081 (ho : Odd 2081) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2081) ∣ p + 1 ∧ p < 2081 * 2081 :=
  ⟨20809, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2082 (ho : Odd 2082) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2082) ∣ p + 1 ∧ p < 2082 * 2082 :=
  by exact absurd ho (by decide)
private theorem exists_2083 (ho : Odd 2083) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2083) ∣ p + 1 ∧ p < 2083 * 2083 :=
  ⟨12497, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2084 (ho : Odd 2084) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2084) ∣ p + 1 ∧ p < 2084 * 2084 :=
  by exact absurd ho (by decide)
private theorem exists_2085 (ho : Odd 2085) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2085) ∣ p + 1 ∧ p < 2085 * 2085 :=
  ⟨20849, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2086 (ho : Odd 2086) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2086) ∣ p + 1 ∧ p < 2086 * 2086 :=
  by exact absurd ho (by decide)
private theorem exists_2087 (ho : Odd 2087) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2087) ∣ p + 1 ∧ p < 2087 * 2087 :=
  ⟨33391, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2088 (ho : Odd 2088) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2088) ∣ p + 1 ∧ p < 2088 * 2088 :=
  by exact absurd ho (by decide)
private theorem exists_2089 (ho : Odd 2089) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2089) ∣ p + 1 ∧ p < 2089 * 2089 :=
  ⟨4177, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2090 (ho : Odd 2090) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2090) ∣ p + 1 ∧ p < 2090 * 2090 :=
  by exact absurd ho (by decide)
private theorem exists_2091 (ho : Odd 2091) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2091) ∣ p + 1 ∧ p < 2091 * 2091 :=
  ⟨8363, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2092 (ho : Odd 2092) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2092) ∣ p + 1 ∧ p < 2092 * 2092 :=
  by exact absurd ho (by decide)
private theorem exists_2093 (ho : Odd 2093) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2093) ∣ p + 1 ∧ p < 2093 * 2093 :=
  ⟨20929, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2094 (ho : Odd 2094) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2094) ∣ p + 1 ∧ p < 2094 * 2094 :=
  by exact absurd ho (by decide)
private theorem exists_2095 (ho : Odd 2095) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2095) ∣ p + 1 ∧ p < 2095 * 2095 :=
  ⟨12569, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2096 (ho : Odd 2096) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2096) ∣ p + 1 ∧ p < 2096 * 2096 :=
  by exact absurd ho (by decide)
private theorem exists_2097 (ho : Odd 2097) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2097) ∣ p + 1 ∧ p < 2097 * 2097 :=
  ⟨8387, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2098 (ho : Odd 2098) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2098) ∣ p + 1 ∧ p < 2098 * 2098 :=
  by exact absurd ho (by decide)
private theorem exists_2099 (ho : Odd 2099) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2099) ∣ p + 1 ∧ p < 2099 * 2099 :=
  ⟨37781, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2100 (ho : Odd 2100) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2100) ∣ p + 1 ∧ p < 2100 * 2100 :=
  by exact absurd ho (by decide)
private theorem exists_2101 (ho : Odd 2101) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2101) ∣ p + 1 ∧ p < 2101 * 2101 :=
  ⟨4201, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2102 (ho : Odd 2102) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2102) ∣ p + 1 ∧ p < 2102 * 2102 :=
  by exact absurd ho (by decide)
private theorem exists_2103 (ho : Odd 2103) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2103) ∣ p + 1 ∧ p < 2103 * 2103 :=
  ⟨16823, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2104 (ho : Odd 2104) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2104) ∣ p + 1 ∧ p < 2104 * 2104 :=
  by exact absurd ho (by decide)
private theorem exists_2105 (ho : Odd 2105) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2105) ∣ p + 1 ∧ p < 2105 * 2105 :=
  ⟨8419, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2106 (ho : Odd 2106) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2106) ∣ p + 1 ∧ p < 2106 * 2106 :=
  by exact absurd ho (by decide)
private theorem exists_2107 (ho : Odd 2107) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2107) ∣ p + 1 ∧ p < 2107 * 2107 :=
  ⟨12641, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2108 (ho : Odd 2108) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2108) ∣ p + 1 ∧ p < 2108 * 2108 :=
  by exact absurd ho (by decide)
private theorem exists_2109 (ho : Odd 2109) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2109) ∣ p + 1 ∧ p < 2109 * 2109 :=
  ⟨4217, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2110 (ho : Odd 2110) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2110) ∣ p + 1 ∧ p < 2110 * 2110 :=
  by exact absurd ho (by decide)
private theorem exists_2111 (ho : Odd 2111) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2111) ∣ p + 1 ∧ p < 2111 * 2111 :=
  ⟨8443, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2112 (ho : Odd 2112) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2112) ∣ p + 1 ∧ p < 2112 * 2112 :=
  by exact absurd ho (by decide)
private theorem exists_2113 (ho : Odd 2113) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2113) ∣ p + 1 ∧ p < 2113 * 2113 :=
  ⟨16903, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2114 (ho : Odd 2114) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2114) ∣ p + 1 ∧ p < 2114 * 2114 :=
  by exact absurd ho (by decide)
private theorem exists_2115 (ho : Odd 2115) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2115) ∣ p + 1 ∧ p < 2115 * 2115 :=
  ⟨4229, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2116 (ho : Odd 2116) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2116) ∣ p + 1 ∧ p < 2116 * 2116 :=
  by exact absurd ho (by decide)
private theorem exists_2117 (ho : Odd 2117) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2117) ∣ p + 1 ∧ p < 2117 * 2117 :=
  ⟨8467, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2118 (ho : Odd 2118) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2118) ∣ p + 1 ∧ p < 2118 * 2118 :=
  by exact absurd ho (by decide)
private theorem exists_2119 (ho : Odd 2119) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2119) ∣ p + 1 ∧ p < 2119 * 2119 :=
  ⟨12713, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2120 (ho : Odd 2120) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2120) ∣ p + 1 ∧ p < 2120 * 2120 :=
  by exact absurd ho (by decide)
private theorem exists_2121 (ho : Odd 2121) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2121) ∣ p + 1 ∧ p < 2121 * 2121 :=
  ⟨4241, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2122 (ho : Odd 2122) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2122) ∣ p + 1 ∧ p < 2122 * 2122 :=
  by exact absurd ho (by decide)
private theorem exists_2123 (ho : Odd 2123) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2123) ∣ p + 1 ∧ p < 2123 * 2123 :=
  ⟨33967, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2124 (ho : Odd 2124) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2124) ∣ p + 1 ∧ p < 2124 * 2124 :=
  by exact absurd ho (by decide)
private theorem exists_2125 (ho : Odd 2125) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2125) ∣ p + 1 ∧ p < 2125 * 2125 :=
  ⟨42499, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2126 (ho : Odd 2126) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2126) ∣ p + 1 ∧ p < 2126 * 2126 :=
  by exact absurd ho (by decide)
private theorem exists_2127 (ho : Odd 2127) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2127) ∣ p + 1 ∧ p < 2127 * 2127 :=
  ⟨4253, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2128 (ho : Odd 2128) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2128) ∣ p + 1 ∧ p < 2128 * 2128 :=
  by exact absurd ho (by decide)
private theorem exists_2129 (ho : Odd 2129) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2129) ∣ p + 1 ∧ p < 2129 * 2129 :=
  ⟨38321, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2130 (ho : Odd 2130) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2130) ∣ p + 1 ∧ p < 2130 * 2130 :=
  by exact absurd ho (by decide)
private theorem exists_2131 (ho : Odd 2131) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2131) ∣ p + 1 ∧ p < 2131 * 2131 :=
  ⟨4261, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2132 (ho : Odd 2132) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2132) ∣ p + 1 ∧ p < 2132 * 2132 :=
  by exact absurd ho (by decide)
private theorem exists_2133 (ho : Odd 2133) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2133) ∣ p + 1 ∧ p < 2133 * 2133 :=
  ⟨34127, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2134 (ho : Odd 2134) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2134) ∣ p + 1 ∧ p < 2134 * 2134 :=
  by exact absurd ho (by decide)
private theorem exists_2135 (ho : Odd 2135) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2135) ∣ p + 1 ∧ p < 2135 * 2135 :=
  ⟨8539, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2136 (ho : Odd 2136) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2136) ∣ p + 1 ∧ p < 2136 * 2136 :=
  by exact absurd ho (by decide)
private theorem exists_2137 (ho : Odd 2137) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2137) ∣ p + 1 ∧ p < 2137 * 2137 :=
  ⟨4273, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2138 (ho : Odd 2138) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2138) ∣ p + 1 ∧ p < 2138 * 2138 :=
  by exact absurd ho (by decide)
private theorem exists_2139 (ho : Odd 2139) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2139) ∣ p + 1 ∧ p < 2139 * 2139 :=
  ⟨25667, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2140 (ho : Odd 2140) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2140) ∣ p + 1 ∧ p < 2140 * 2140 :=
  by exact absurd ho (by decide)
private theorem exists_2141 (ho : Odd 2141) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2141) ∣ p + 1 ∧ p < 2141 * 2141 :=
  ⟨8563, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2142 (ho : Odd 2142) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2142) ∣ p + 1 ∧ p < 2142 * 2142 :=
  by exact absurd ho (by decide)
private theorem exists_2143 (ho : Odd 2143) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2143) ∣ p + 1 ∧ p < 2143 * 2143 :=
  ⟨42859, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2144 (ho : Odd 2144) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2144) ∣ p + 1 ∧ p < 2144 * 2144 :=
  by exact absurd ho (by decide)
private theorem exists_2145 (ho : Odd 2145) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2145) ∣ p + 1 ∧ p < 2145 * 2145 :=
  ⟨4289, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2146 (ho : Odd 2146) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2146) ∣ p + 1 ∧ p < 2146 * 2146 :=
  by exact absurd ho (by decide)
private theorem exists_2147 (ho : Odd 2147) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2147) ∣ p + 1 ∧ p < 2147 * 2147 :=
  ⟨25763, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2148 (ho : Odd 2148) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2148) ∣ p + 1 ∧ p < 2148 * 2148 :=
  by exact absurd ho (by decide)
private theorem exists_2149 (ho : Odd 2149) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2149) ∣ p + 1 ∧ p < 2149 * 2149 :=
  ⟨4297, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2150 (ho : Odd 2150) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2150) ∣ p + 1 ∧ p < 2150 * 2150 :=
  by exact absurd ho (by decide)
private theorem exists_2151 (ho : Odd 2151) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2151) ∣ p + 1 ∧ p < 2151 * 2151 :=
  ⟨17207, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2152 (ho : Odd 2152) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2152) ∣ p + 1 ∧ p < 2152 * 2152 :=
  by exact absurd ho (by decide)
private theorem exists_2153 (ho : Odd 2153) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2153) ∣ p + 1 ∧ p < 2153 * 2153 :=
  ⟨12917, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2154 (ho : Odd 2154) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2154) ∣ p + 1 ∧ p < 2154 * 2154 :=
  by exact absurd ho (by decide)
private theorem exists_2155 (ho : Odd 2155) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2155) ∣ p + 1 ∧ p < 2155 * 2155 :=
  ⟨17239, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2156 (ho : Odd 2156) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2156) ∣ p + 1 ∧ p < 2156 * 2156 :=
  by exact absurd ho (by decide)
private theorem exists_2157 (ho : Odd 2157) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2157) ∣ p + 1 ∧ p < 2157 * 2157 :=
  ⟨8627, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2158 (ho : Odd 2158) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2158) ∣ p + 1 ∧ p < 2158 * 2158 :=
  by exact absurd ho (by decide)
private theorem exists_2159 (ho : Odd 2159) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2159) ∣ p + 1 ∧ p < 2159 * 2159 :=
  ⟨12953, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2160 (ho : Odd 2160) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2160) ∣ p + 1 ∧ p < 2160 * 2160 :=
  by exact absurd ho (by decide)
private theorem exists_2161 (ho : Odd 2161) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2161) ∣ p + 1 ∧ p < 2161 * 2161 :=
  ⟨25931, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2162 (ho : Odd 2162) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2162) ∣ p + 1 ∧ p < 2162 * 2162 :=
  by exact absurd ho (by decide)
private theorem exists_2163 (ho : Odd 2163) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2163) ∣ p + 1 ∧ p < 2163 * 2163 :=
  ⟨34607, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2164 (ho : Odd 2164) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2164) ∣ p + 1 ∧ p < 2164 * 2164 :=
  by exact absurd ho (by decide)
private theorem exists_2165 (ho : Odd 2165) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2165) ∣ p + 1 ∧ p < 2165 * 2165 :=
  ⟨21649, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2166 (ho : Odd 2166) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2166) ∣ p + 1 ∧ p < 2166 * 2166 :=
  by exact absurd ho (by decide)
private theorem exists_2167 (ho : Odd 2167) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2167) ∣ p + 1 ∧ p < 2167 * 2167 :=
  ⟨13001, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2168 (ho : Odd 2168) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2168) ∣ p + 1 ∧ p < 2168 * 2168 :=
  by exact absurd ho (by decide)
private theorem exists_2169 (ho : Odd 2169) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2169) ∣ p + 1 ∧ p < 2169 * 2169 :=
  ⟨4337, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2170 (ho : Odd 2170) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2170) ∣ p + 1 ∧ p < 2170 * 2170 :=
  by exact absurd ho (by decide)
private theorem exists_2171 (ho : Odd 2171) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2171) ∣ p + 1 ∧ p < 2171 * 2171 :=
  ⟨52103, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2172 (ho : Odd 2172) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2172) ∣ p + 1 ∧ p < 2172 * 2172 :=
  by exact absurd ho (by decide)
private theorem exists_2173 (ho : Odd 2173) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2173) ∣ p + 1 ∧ p < 2173 * 2173 :=
  ⟨13037, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2174 (ho : Odd 2174) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2174) ∣ p + 1 ∧ p < 2174 * 2174 :=
  by exact absurd ho (by decide)
private theorem exists_2175 (ho : Odd 2175) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2175) ∣ p + 1 ∧ p < 2175 * 2175 :=
  ⟨4349, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2176 (ho : Odd 2176) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2176) ∣ p + 1 ∧ p < 2176 * 2176 :=
  by exact absurd ho (by decide)
private theorem exists_2177 (ho : Odd 2177) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2177) ∣ p + 1 ∧ p < 2177 * 2177 :=
  ⟨8707, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2178 (ho : Odd 2178) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2178) ∣ p + 1 ∧ p < 2178 * 2178 :=
  by exact absurd ho (by decide)
private theorem exists_2179 (ho : Odd 2179) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2179) ∣ p + 1 ∧ p < 2179 * 2179 :=
  ⟨4357, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2180 (ho : Odd 2180) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2180) ∣ p + 1 ∧ p < 2180 * 2180 :=
  by exact absurd ho (by decide)
private theorem exists_2181 (ho : Odd 2181) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2181) ∣ p + 1 ∧ p < 2181 * 2181 :=
  ⟨26171, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2182 (ho : Odd 2182) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2182) ∣ p + 1 ∧ p < 2182 * 2182 :=
  by exact absurd ho (by decide)
private theorem exists_2183 (ho : Odd 2183) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2183) ∣ p + 1 ∧ p < 2183 * 2183 :=
  ⟨8731, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2184 (ho : Odd 2184) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2184) ∣ p + 1 ∧ p < 2184 * 2184 :=
  by exact absurd ho (by decide)
private theorem exists_2185 (ho : Odd 2185) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2185) ∣ p + 1 ∧ p < 2185 * 2185 :=
  ⟨13109, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2186 (ho : Odd 2186) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2186) ∣ p + 1 ∧ p < 2186 * 2186 :=
  by exact absurd ho (by decide)
private theorem exists_2187 (ho : Odd 2187) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2187) ∣ p + 1 ∧ p < 2187 * 2187 :=
  ⟨4373, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2188 (ho : Odd 2188) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2188) ∣ p + 1 ∧ p < 2188 * 2188 :=
  by exact absurd ho (by decide)
private theorem exists_2189 (ho : Odd 2189) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2189) ∣ p + 1 ∧ p < 2189 * 2189 :=
  ⟨26267, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2190 (ho : Odd 2190) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2190) ∣ p + 1 ∧ p < 2190 * 2190 :=
  by exact absurd ho (by decide)
private theorem exists_2191 (ho : Odd 2191) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2191) ∣ p + 1 ∧ p < 2191 * 2191 :=
  ⟨52583, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2192 (ho : Odd 2192) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2192) ∣ p + 1 ∧ p < 2192 * 2192 :=
  by exact absurd ho (by decide)
private theorem exists_2193 (ho : Odd 2193) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2193) ∣ p + 1 ∧ p < 2193 * 2193 :=
  ⟨21929, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2194 (ho : Odd 2194) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2194) ∣ p + 1 ∧ p < 2194 * 2194 :=
  by exact absurd ho (by decide)
private theorem exists_2195 (ho : Odd 2195) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2195) ∣ p + 1 ∧ p < 2195 * 2195 :=
  ⟨8779, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2196 (ho : Odd 2196) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2196) ∣ p + 1 ∧ p < 2196 * 2196 :=
  by exact absurd ho (by decide)
private theorem exists_2197 (ho : Odd 2197) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2197) ∣ p + 1 ∧ p < 2197 * 2197 :=
  ⟨30757, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2198 (ho : Odd 2198) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2198) ∣ p + 1 ∧ p < 2198 * 2198 :=
  by exact absurd ho (by decide)
private theorem exists_2199 (ho : Odd 2199) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2199) ∣ p + 1 ∧ p < 2199 * 2199 :=
  ⟨4397, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2200 (ho : Odd 2200) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2200) ∣ p + 1 ∧ p < 2200 * 2200 :=
  by exact absurd ho (by decide)
private theorem exists_2201 (ho : Odd 2201) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2201) ∣ p + 1 ∧ p < 2201 * 2201 :=
  ⟨8803, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2202 (ho : Odd 2202) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2202) ∣ p + 1 ∧ p < 2202 * 2202 :=
  by exact absurd ho (by decide)
private theorem exists_2203 (ho : Odd 2203) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2203) ∣ p + 1 ∧ p < 2203 * 2203 :=
  ⟨13217, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2204 (ho : Odd 2204) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2204) ∣ p + 1 ∧ p < 2204 * 2204 :=
  by exact absurd ho (by decide)
private theorem exists_2205 (ho : Odd 2205) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2205) ∣ p + 1 ∧ p < 2205 * 2205 :=
  ⟨4409, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2206 (ho : Odd 2206) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2206) ∣ p + 1 ∧ p < 2206 * 2206 :=
  by exact absurd ho (by decide)
private theorem exists_2207 (ho : Odd 2207) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2207) ∣ p + 1 ∧ p < 2207 * 2207 :=
  ⟨13241, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2208 (ho : Odd 2208) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2208) ∣ p + 1 ∧ p < 2208 * 2208 :=
  by exact absurd ho (by decide)
private theorem exists_2209 (ho : Odd 2209) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2209) ∣ p + 1 ∧ p < 2209 * 2209 :=
  ⟨39761, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2210 (ho : Odd 2210) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2210) ∣ p + 1 ∧ p < 2210 * 2210 :=
  by exact absurd ho (by decide)
private theorem exists_2211 (ho : Odd 2211) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2211) ∣ p + 1 ∧ p < 2211 * 2211 :=
  ⟨4421, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2212 (ho : Odd 2212) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2212) ∣ p + 1 ∧ p < 2212 * 2212 :=
  by exact absurd ho (by decide)
private theorem exists_2213 (ho : Odd 2213) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2213) ∣ p + 1 ∧ p < 2213 * 2213 :=
  ⟨22129, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2214 (ho : Odd 2214) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2214) ∣ p + 1 ∧ p < 2214 * 2214 :=
  by exact absurd ho (by decide)
private theorem exists_2215 (ho : Odd 2215) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2215) ∣ p + 1 ∧ p < 2215 * 2215 :=
  ⟨39869, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2216 (ho : Odd 2216) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2216) ∣ p + 1 ∧ p < 2216 * 2216 :=
  by exact absurd ho (by decide)
private theorem exists_2217 (ho : Odd 2217) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2217) ∣ p + 1 ∧ p < 2217 * 2217 :=
  ⟨8867, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2218 (ho : Odd 2218) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2218) ∣ p + 1 ∧ p < 2218 * 2218 :=
  by exact absurd ho (by decide)
private theorem exists_2219 (ho : Odd 2219) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2219) ∣ p + 1 ∧ p < 2219 * 2219 :=
  ⟨13313, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2220 (ho : Odd 2220) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2220) ∣ p + 1 ∧ p < 2220 * 2220 :=
  by exact absurd ho (by decide)
private theorem exists_2221 (ho : Odd 2221) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2221) ∣ p + 1 ∧ p < 2221 * 2221 :=
  ⟨4441, (by norm_num), by norm_num, by norm_num⟩

private theorem block_2072_2096 (n : ℕ) (hlo : 2072 ≤ n) (hhi : n ≤ 2096) (h0 : Odd n) :
    ∃ p : ℕ, Nat.Prime p ∧ (2 * n) ∣ p + 1 ∧ p < n * n := by
  interval_cases n
  · exact exists_2072 h0
  · exact exists_2073 h0
  · exact exists_2074 h0
  · exact exists_2075 h0
  · exact exists_2076 h0
  · exact exists_2077 h0
  · exact exists_2078 h0
  · exact exists_2079 h0
  · exact exists_2080 h0
  · exact exists_2081 h0
  · exact exists_2082 h0
  · exact exists_2083 h0
  · exact exists_2084 h0
  · exact exists_2085 h0
  · exact exists_2086 h0
  · exact exists_2087 h0
  · exact exists_2088 h0
  · exact exists_2089 h0
  · exact exists_2090 h0
  · exact exists_2091 h0
  · exact exists_2092 h0
  · exact exists_2093 h0
  · exact exists_2094 h0
  · exact exists_2095 h0
  · exact exists_2096 h0
private theorem block_2097_2121 (n : ℕ) (hlo : 2097 ≤ n) (hhi : n ≤ 2121) (h0 : Odd n) :
    ∃ p : ℕ, Nat.Prime p ∧ (2 * n) ∣ p + 1 ∧ p < n * n := by
  interval_cases n
  · exact exists_2097 h0
  · exact exists_2098 h0
  · exact exists_2099 h0
  · exact exists_2100 h0
  · exact exists_2101 h0
  · exact exists_2102 h0
  · exact exists_2103 h0
  · exact exists_2104 h0
  · exact exists_2105 h0
  · exact exists_2106 h0
  · exact exists_2107 h0
  · exact exists_2108 h0
  · exact exists_2109 h0
  · exact exists_2110 h0
  · exact exists_2111 h0
  · exact exists_2112 h0
  · exact exists_2113 h0
  · exact exists_2114 h0
  · exact exists_2115 h0
  · exact exists_2116 h0
  · exact exists_2117 h0
  · exact exists_2118 h0
  · exact exists_2119 h0
  · exact exists_2120 h0
  · exact exists_2121 h0
private theorem block_2122_2146 (n : ℕ) (hlo : 2122 ≤ n) (hhi : n ≤ 2146) (h0 : Odd n) :
    ∃ p : ℕ, Nat.Prime p ∧ (2 * n) ∣ p + 1 ∧ p < n * n := by
  interval_cases n
  · exact exists_2122 h0
  · exact exists_2123 h0
  · exact exists_2124 h0
  · exact exists_2125 h0
  · exact exists_2126 h0
  · exact exists_2127 h0
  · exact exists_2128 h0
  · exact exists_2129 h0
  · exact exists_2130 h0
  · exact exists_2131 h0
  · exact exists_2132 h0
  · exact exists_2133 h0
  · exact exists_2134 h0
  · exact exists_2135 h0
  · exact exists_2136 h0
  · exact exists_2137 h0
  · exact exists_2138 h0
  · exact exists_2139 h0
  · exact exists_2140 h0
  · exact exists_2141 h0
  · exact exists_2142 h0
  · exact exists_2143 h0
  · exact exists_2144 h0
  · exact exists_2145 h0
  · exact exists_2146 h0
private theorem block_2147_2171 (n : ℕ) (hlo : 2147 ≤ n) (hhi : n ≤ 2171) (h0 : Odd n) :
    ∃ p : ℕ, Nat.Prime p ∧ (2 * n) ∣ p + 1 ∧ p < n * n := by
  interval_cases n
  · exact exists_2147 h0
  · exact exists_2148 h0
  · exact exists_2149 h0
  · exact exists_2150 h0
  · exact exists_2151 h0
  · exact exists_2152 h0
  · exact exists_2153 h0
  · exact exists_2154 h0
  · exact exists_2155 h0
  · exact exists_2156 h0
  · exact exists_2157 h0
  · exact exists_2158 h0
  · exact exists_2159 h0
  · exact exists_2160 h0
  · exact exists_2161 h0
  · exact exists_2162 h0
  · exact exists_2163 h0
  · exact exists_2164 h0
  · exact exists_2165 h0
  · exact exists_2166 h0
  · exact exists_2167 h0
  · exact exists_2168 h0
  · exact exists_2169 h0
  · exact exists_2170 h0
  · exact exists_2171 h0
private theorem block_2172_2196 (n : ℕ) (hlo : 2172 ≤ n) (hhi : n ≤ 2196) (h0 : Odd n) :
    ∃ p : ℕ, Nat.Prime p ∧ (2 * n) ∣ p + 1 ∧ p < n * n := by
  interval_cases n
  · exact exists_2172 h0
  · exact exists_2173 h0
  · exact exists_2174 h0
  · exact exists_2175 h0
  · exact exists_2176 h0
  · exact exists_2177 h0
  · exact exists_2178 h0
  · exact exists_2179 h0
  · exact exists_2180 h0
  · exact exists_2181 h0
  · exact exists_2182 h0
  · exact exists_2183 h0
  · exact exists_2184 h0
  · exact exists_2185 h0
  · exact exists_2186 h0
  · exact exists_2187 h0
  · exact exists_2188 h0
  · exact exists_2189 h0
  · exact exists_2190 h0
  · exact exists_2191 h0
  · exact exists_2192 h0
  · exact exists_2193 h0
  · exact exists_2194 h0
  · exact exists_2195 h0
  · exact exists_2196 h0
private theorem block_2197_2221 (n : ℕ) (hlo : 2197 ≤ n) (hhi : n ≤ 2221) (h0 : Odd n) :
    ∃ p : ℕ, Nat.Prime p ∧ (2 * n) ∣ p + 1 ∧ p < n * n := by
  interval_cases n
  · exact exists_2197 h0
  · exact exists_2198 h0
  · exact exists_2199 h0
  · exact exists_2200 h0
  · exact exists_2201 h0
  · exact exists_2202 h0
  · exact exists_2203 h0
  · exact exists_2204 h0
  · exact exists_2205 h0
  · exact exists_2206 h0
  · exact exists_2207 h0
  · exact exists_2208 h0
  · exact exists_2209 h0
  · exact exists_2210 h0
  · exact exists_2211 h0
  · exact exists_2212 h0
  · exact exists_2213 h0
  · exact exists_2214 h0
  · exact exists_2215 h0
  · exact exists_2216 h0
  · exact exists_2217 h0
  · exact exists_2218 h0
  · exact exists_2219 h0
  · exact exists_2220 h0
  · exact exists_2221 h0

private theorem of_range (n : ℕ) (hlo : 2072 ≤ n) (hN : n ≤ 2221) (h0 : Odd n) :
    ∃ p : ℕ, Nat.Prime p ∧ (2 * n) ∣ p + 1 ∧ p < n * n := by
  rcases Nat.lt_or_ge n 2097 with h2097 | h2097
  · exact block_2072_2096 n hlo (Nat.lt_succ_iff.mp h2097) h0
  rcases Nat.lt_or_ge n 2122 with h2122 | h2122
  · exact block_2097_2121 n h2097 (Nat.lt_succ_iff.mp h2122) h0
  rcases Nat.lt_or_ge n 2147 with h2147 | h2147
  · exact block_2122_2146 n h2122 (Nat.lt_succ_iff.mp h2147) h0
  rcases Nat.lt_or_ge n 2172 with h2172 | h2172
  · exact block_2147_2171 n h2147 (Nat.lt_succ_iff.mp h2172) h0
  rcases Nat.lt_or_ge n 2197 with h2197 | h2197
  · exact block_2172_2196 n h2172 (Nat.lt_succ_iff.mp h2197) h0
  exact block_2197_2221 n h2197 hN h0

def H1 : Prop := ∀ n : ℕ, 2071 < n → n ≤ 2221 → Odd n → ∃ p : ℕ, Nat.Prime p ∧ (2 * n) ∣ p + 1 ∧ p < n * n

def H2 : Prop := ∀ n : ℕ, 2221 < n → Odd n → ∃ p : ℕ, Nat.Prime p ∧ (2 * n) ∣ p + 1 ∧ p < n * n

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 2072 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a196660_R1_H2_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 2221
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a196660_R1_H2_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
