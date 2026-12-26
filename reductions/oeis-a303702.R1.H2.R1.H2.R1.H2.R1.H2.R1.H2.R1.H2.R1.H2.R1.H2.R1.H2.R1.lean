import OMAReductions.R_oeis_a303702_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a303702.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 2221 (cases in [2072, 2221]). -/

namespace OMA.R_oeis_a303702_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_2072 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2072 :=
  ⟨4139, 1, 1, by norm_num, by norm_num⟩
private theorem exists_2073 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2073 :=
  ⟨4139, 2, 1, by norm_num, by norm_num⟩
private theorem exists_2074 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2074 :=
  ⟨4139, 3, 0, by norm_num, by norm_num⟩
private theorem exists_2075 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2075 :=
  ⟨4139, 1, 2, by norm_num, by norm_num⟩
private theorem exists_2076 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2076 :=
  ⟨3907, 1, 5, by norm_num, by norm_num⟩
private theorem exists_2077 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2077 :=
  ⟨3907, 2, 5, by norm_num, by norm_num⟩
private theorem exists_2078 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2078 :=
  ⟨4153, 1, 0, by norm_num, by norm_num⟩
private theorem exists_2079 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2079 :=
  ⟨4153, 1, 1, by norm_num, by norm_num⟩
private theorem exists_2080 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2080 :=
  ⟨4157, 1, 0, by norm_num, by norm_num⟩
private theorem exists_2081 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2081 :=
  ⟨4159, 1, 0, by norm_num, by norm_num⟩
private theorem exists_2082 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2082 :=
  ⟨4159, 1, 1, by norm_num, by norm_num⟩
private theorem exists_2083 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2083 :=
  ⟨4159, 2, 1, by norm_num, by norm_num⟩
private theorem exists_2084 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2084 :=
  ⟨4157, 1, 2, by norm_num, by norm_num⟩
private theorem exists_2085 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2085 :=
  ⟨4159, 1, 2, by norm_num, by norm_num⟩
private theorem exists_2086 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2086 :=
  ⟨4159, 2, 2, by norm_num, by norm_num⟩
private theorem exists_2087 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2087 :=
  ⟨4091, 1, 4, by norm_num, by norm_num⟩
private theorem exists_2088 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2088 :=
  ⟨4093, 1, 4, by norm_num, by norm_num⟩
private theorem exists_2089 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2089 :=
  ⟨4093, 2, 4, by norm_num, by norm_num⟩
private theorem exists_2090 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2090 :=
  ⟨4177, 1, 0, by norm_num, by norm_num⟩
private theorem exists_2091 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2091 :=
  ⟨4177, 1, 1, by norm_num, by norm_num⟩
private theorem exists_2092 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2092 :=
  ⟨4177, 2, 1, by norm_num, by norm_num⟩
private theorem exists_2093 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2093 :=
  ⟨4157, 1, 3, by norm_num, by norm_num⟩
private theorem exists_2094 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2094 :=
  ⟨4177, 1, 2, by norm_num, by norm_num⟩
private theorem exists_2095 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2095 :=
  ⟨4177, 2, 2, by norm_num, by norm_num⟩
private theorem exists_2096 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2096 :=
  ⟨3947, 1, 5, by norm_num, by norm_num⟩
private theorem exists_2097 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2097 :=
  ⟨4111, 1, 4, by norm_num, by norm_num⟩
private theorem exists_2098 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2098 :=
  ⟨4111, 2, 4, by norm_num, by norm_num⟩
private theorem exists_2099 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2099 :=
  ⟨3467, 1, 6, by norm_num, by norm_num⟩
private theorem exists_2100 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2100 :=
  ⟨3469, 1, 6, by norm_num, by norm_num⟩
private theorem exists_2101 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2101 :=
  ⟨3469, 2, 6, by norm_num, by norm_num⟩
private theorem exists_2102 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2102 :=
  ⟨4201, 1, 0, by norm_num, by norm_num⟩
private theorem exists_2103 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2103 :=
  ⟨4201, 1, 1, by norm_num, by norm_num⟩
private theorem exists_2104 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2104 :=
  ⟨4201, 2, 1, by norm_num, by norm_num⟩
private theorem exists_2105 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2105 :=
  ⟨4127, 1, 4, by norm_num, by norm_num⟩
private theorem exists_2106 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2106 :=
  ⟨4201, 1, 2, by norm_num, by norm_num⟩
private theorem exists_2107 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2107 :=
  ⟨4211, 1, 0, by norm_num, by norm_num⟩
private theorem exists_2108 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2108 :=
  ⟨4211, 1, 1, by norm_num, by norm_num⟩
private theorem exists_2109 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2109 :=
  ⟨2029, 1, 7, by norm_num, by norm_num⟩
private theorem exists_2110 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2110 :=
  ⟨4217, 1, 0, by norm_num, by norm_num⟩
private theorem exists_2111 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2111 :=
  ⟨4219, 1, 0, by norm_num, by norm_num⟩
private theorem exists_2112 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2112 :=
  ⟨4219, 1, 1, by norm_num, by norm_num⟩
private theorem exists_2113 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2113 :=
  ⟨4219, 2, 1, by norm_num, by norm_num⟩
private theorem exists_2114 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2114 :=
  ⟨4217, 1, 2, by norm_num, by norm_num⟩
private theorem exists_2115 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2115 :=
  ⟨4219, 1, 2, by norm_num, by norm_num⟩
private theorem exists_2116 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2116 :=
  ⟨4229, 1, 0, by norm_num, by norm_num⟩
private theorem exists_2117 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2117 :=
  ⟨4231, 1, 0, by norm_num, by norm_num⟩
private theorem exists_2118 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2118 :=
  ⟨4231, 1, 1, by norm_num, by norm_num⟩
private theorem exists_2119 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2119 :=
  ⟨4231, 2, 1, by norm_num, by norm_num⟩
private theorem exists_2120 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2120 :=
  ⟨4229, 1, 2, by norm_num, by norm_num⟩
private theorem exists_2121 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2121 :=
  ⟨4231, 1, 2, by norm_num, by norm_num⟩
private theorem exists_2122 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2122 :=
  ⟨4241, 1, 0, by norm_num, by norm_num⟩
private theorem exists_2123 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2123 :=
  ⟨4243, 1, 0, by norm_num, by norm_num⟩
private theorem exists_2124 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2124 :=
  ⟨4243, 1, 1, by norm_num, by norm_num⟩
private theorem exists_2125 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2125 :=
  ⟨4243, 2, 1, by norm_num, by norm_num⟩
private theorem exists_2126 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2126 :=
  ⟨4241, 1, 2, by norm_num, by norm_num⟩
private theorem exists_2127 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2127 :=
  ⟨4243, 1, 2, by norm_num, by norm_num⟩
private theorem exists_2128 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2128 :=
  ⟨4253, 1, 0, by norm_num, by norm_num⟩
private theorem exists_2129 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2129 :=
  ⟨4253, 1, 1, by norm_num, by norm_num⟩
private theorem exists_2130 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2130 :=
  ⟨4231, 1, 3, by norm_num, by norm_num⟩
private theorem exists_2131 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2131 :=
  ⟨4259, 1, 0, by norm_num, by norm_num⟩
private theorem exists_2132 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2132 :=
  ⟨4261, 1, 0, by norm_num, by norm_num⟩
private theorem exists_2133 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2133 :=
  ⟨4261, 1, 1, by norm_num, by norm_num⟩
private theorem exists_2134 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2134 :=
  ⟨4261, 2, 1, by norm_num, by norm_num⟩
private theorem exists_2135 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2135 :=
  ⟨4259, 1, 2, by norm_num, by norm_num⟩
private theorem exists_2136 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2136 :=
  ⟨4261, 1, 2, by norm_num, by norm_num⟩
private theorem exists_2137 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2137 :=
  ⟨4271, 1, 0, by norm_num, by norm_num⟩
private theorem exists_2138 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2138 :=
  ⟨4273, 1, 0, by norm_num, by norm_num⟩
private theorem exists_2139 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2139 :=
  ⟨4273, 1, 1, by norm_num, by norm_num⟩
private theorem exists_2140 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2140 :=
  ⟨4273, 2, 1, by norm_num, by norm_num⟩
private theorem exists_2141 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2141 :=
  ⟨4271, 1, 2, by norm_num, by norm_num⟩
private theorem exists_2142 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2142 :=
  ⟨4273, 1, 2, by norm_num, by norm_num⟩
private theorem exists_2143 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2143 :=
  ⟨4283, 1, 0, by norm_num, by norm_num⟩
private theorem exists_2144 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2144 :=
  ⟨4283, 1, 1, by norm_num, by norm_num⟩
private theorem exists_2145 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2145 :=
  ⟨4261, 1, 3, by norm_num, by norm_num⟩
private theorem exists_2146 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2146 :=
  ⟨4289, 1, 0, by norm_num, by norm_num⟩
private theorem exists_2147 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2147 :=
  ⟨4289, 1, 1, by norm_num, by norm_num⟩
private theorem exists_2148 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2148 :=
  ⟨4051, 1, 5, by norm_num, by norm_num⟩
private theorem exists_2149 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2149 :=
  ⟨4051, 2, 5, by norm_num, by norm_num⟩
private theorem exists_2150 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2150 :=
  ⟨4297, 1, 0, by norm_num, by norm_num⟩
private theorem exists_2151 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2151 :=
  ⟨4297, 1, 1, by norm_num, by norm_num⟩
private theorem exists_2152 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2152 :=
  ⟨4297, 2, 1, by norm_num, by norm_num⟩
private theorem exists_2153 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2153 :=
  ⟨4297, 3, 0, by norm_num, by norm_num⟩
private theorem exists_2154 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2154 :=
  ⟨4297, 1, 2, by norm_num, by norm_num⟩
private theorem exists_2155 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2155 :=
  ⟨4297, 2, 2, by norm_num, by norm_num⟩
private theorem exists_2156 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2156 :=
  ⟨4283, 1, 3, by norm_num, by norm_num⟩
private theorem exists_2157 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2157 :=
  ⟨4231, 1, 4, by norm_num, by norm_num⟩
private theorem exists_2158 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2158 :=
  ⟨4231, 2, 4, by norm_num, by norm_num⟩
private theorem exists_2159 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2159 :=
  ⟨4289, 1, 3, by norm_num, by norm_num⟩
private theorem exists_2160 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2160 :=
  ⟨2131, 1, 7, by norm_num, by norm_num⟩
private theorem exists_2161 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2161 :=
  ⟨2131, 2, 7, by norm_num, by norm_num⟩
private theorem exists_2162 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2162 :=
  ⟨4241, 1, 4, by norm_num, by norm_num⟩
private theorem exists_2163 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2163 :=
  ⟨4297, 1, 3, by norm_num, by norm_num⟩
private theorem exists_2164 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2164 :=
  ⟨4297, 2, 3, by norm_num, by norm_num⟩
private theorem exists_2165 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2165 :=
  ⟨4327, 1, 0, by norm_num, by norm_num⟩
private theorem exists_2166 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2166 :=
  ⟨4327, 1, 1, by norm_num, by norm_num⟩
private theorem exists_2167 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2167 :=
  ⟨4327, 2, 1, by norm_num, by norm_num⟩
private theorem exists_2168 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2168 :=
  ⟨4253, 1, 4, by norm_num, by norm_num⟩
private theorem exists_2169 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2169 :=
  ⟨4327, 1, 2, by norm_num, by norm_num⟩
private theorem exists_2170 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2170 :=
  ⟨4337, 1, 0, by norm_num, by norm_num⟩
private theorem exists_2171 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2171 :=
  ⟨4339, 1, 0, by norm_num, by norm_num⟩
private theorem exists_2172 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2172 :=
  ⟨4339, 1, 1, by norm_num, by norm_num⟩
private theorem exists_2173 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2173 :=
  ⟨4339, 2, 1, by norm_num, by norm_num⟩
private theorem exists_2174 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2174 :=
  ⟨4337, 1, 2, by norm_num, by norm_num⟩
private theorem exists_2175 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2175 :=
  ⟨4339, 1, 2, by norm_num, by norm_num⟩
private theorem exists_2176 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2176 :=
  ⟨4349, 1, 0, by norm_num, by norm_num⟩
private theorem exists_2177 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2177 :=
  ⟨4349, 1, 1, by norm_num, by norm_num⟩
private theorem exists_2178 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2178 :=
  ⟨4327, 1, 3, by norm_num, by norm_num⟩
private theorem exists_2179 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2179 :=
  ⟨4327, 2, 3, by norm_num, by norm_num⟩
private theorem exists_2180 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2180 :=
  ⟨4357, 1, 0, by norm_num, by norm_num⟩
private theorem exists_2181 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2181 :=
  ⟨4357, 1, 1, by norm_num, by norm_num⟩
private theorem exists_2182 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2182 :=
  ⟨4357, 2, 1, by norm_num, by norm_num⟩
private theorem exists_2183 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2183 :=
  ⟨4363, 1, 0, by norm_num, by norm_num⟩
private theorem exists_2184 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2184 :=
  ⟨4363, 1, 1, by norm_num, by norm_num⟩
private theorem exists_2185 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2185 :=
  ⟨4363, 2, 1, by norm_num, by norm_num⟩
private theorem exists_2186 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2186 :=
  ⟨4289, 1, 4, by norm_num, by norm_num⟩
private theorem exists_2187 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2187 :=
  ⟨4363, 1, 2, by norm_num, by norm_num⟩
private theorem exists_2188 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2188 :=
  ⟨4373, 1, 0, by norm_num, by norm_num⟩
private theorem exists_2189 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2189 :=
  ⟨4373, 1, 1, by norm_num, by norm_num⟩
private theorem exists_2190 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2190 :=
  ⟨4297, 1, 4, by norm_num, by norm_num⟩
private theorem exists_2191 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2191 :=
  ⟨4297, 2, 4, by norm_num, by norm_num⟩
private theorem exists_2192 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2192 :=
  ⟨4373, 1, 2, by norm_num, by norm_num⟩
private theorem exists_2193 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2193 :=
  ⟨4357, 1, 3, by norm_num, by norm_num⟩
private theorem exists_2194 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2194 :=
  ⟨4357, 2, 3, by norm_num, by norm_num⟩
private theorem exists_2195 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2195 :=
  ⟨3659, 1, 6, by norm_num, by norm_num⟩
private theorem exists_2196 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2196 :=
  ⟨4363, 1, 3, by norm_num, by norm_num⟩
private theorem exists_2197 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2197 :=
  ⟨4391, 1, 0, by norm_num, by norm_num⟩
private theorem exists_2198 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2198 :=
  ⟨4391, 1, 1, by norm_num, by norm_num⟩
private theorem exists_2199 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2199 :=
  ⟨4153, 1, 5, by norm_num, by norm_num⟩
private theorem exists_2200 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2200 :=
  ⟨4397, 1, 0, by norm_num, by norm_num⟩
private theorem exists_2201 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2201 :=
  ⟨4397, 1, 1, by norm_num, by norm_num⟩
private theorem exists_2202 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2202 :=
  ⟨4159, 1, 5, by norm_num, by norm_num⟩
private theorem exists_2203 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2203 :=
  ⟨4159, 2, 5, by norm_num, by norm_num⟩
private theorem exists_2204 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2204 :=
  ⟨4397, 1, 2, by norm_num, by norm_num⟩
private theorem exists_2205 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2205 :=
  ⟨4327, 1, 4, by norm_num, by norm_num⟩
private theorem exists_2206 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2206 :=
  ⟨4409, 1, 0, by norm_num, by norm_num⟩
private theorem exists_2207 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2207 :=
  ⟨4409, 1, 1, by norm_num, by norm_num⟩
private theorem exists_2208 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2208 :=
  ⟨4409, 2, 1, by norm_num, by norm_num⟩
private theorem exists_2209 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2209 :=
  ⟨4409, 3, 0, by norm_num, by norm_num⟩
private theorem exists_2210 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2210 :=
  ⟨4409, 1, 2, by norm_num, by norm_num⟩
private theorem exists_2211 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2211 :=
  ⟨4339, 1, 4, by norm_num, by norm_num⟩
private theorem exists_2212 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2212 :=
  ⟨4421, 1, 0, by norm_num, by norm_num⟩
private theorem exists_2213 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2213 :=
  ⟨4423, 1, 0, by norm_num, by norm_num⟩
private theorem exists_2214 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2214 :=
  ⟨4423, 1, 1, by norm_num, by norm_num⟩
private theorem exists_2215 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2215 :=
  ⟨4423, 2, 1, by norm_num, by norm_num⟩
private theorem exists_2216 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2216 :=
  ⟨4421, 1, 2, by norm_num, by norm_num⟩
private theorem exists_2217 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2217 :=
  ⟨4423, 1, 2, by norm_num, by norm_num⟩
private theorem exists_2218 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2218 :=
  ⟨4423, 2, 2, by norm_num, by norm_num⟩
private theorem exists_2219 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2219 :=
  ⟨4409, 1, 3, by norm_num, by norm_num⟩
private theorem exists_2220 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2220 :=
  ⟨4357, 1, 4, by norm_num, by norm_num⟩
private theorem exists_2221 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2221 :=
  ⟨4357, 2, 4, by norm_num, by norm_num⟩

private theorem block_2072_2096 (n : ℕ) (hlo : 2072 ≤ n) (hhi : n ≤ 2096) (h0 : 1 < n) :
    ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * n := by
  interval_cases n
  · exact exists_2072
  · exact exists_2073
  · exact exists_2074
  · exact exists_2075
  · exact exists_2076
  · exact exists_2077
  · exact exists_2078
  · exact exists_2079
  · exact exists_2080
  · exact exists_2081
  · exact exists_2082
  · exact exists_2083
  · exact exists_2084
  · exact exists_2085
  · exact exists_2086
  · exact exists_2087
  · exact exists_2088
  · exact exists_2089
  · exact exists_2090
  · exact exists_2091
  · exact exists_2092
  · exact exists_2093
  · exact exists_2094
  · exact exists_2095
  · exact exists_2096
private theorem block_2097_2121 (n : ℕ) (hlo : 2097 ≤ n) (hhi : n ≤ 2121) (h0 : 1 < n) :
    ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * n := by
  interval_cases n
  · exact exists_2097
  · exact exists_2098
  · exact exists_2099
  · exact exists_2100
  · exact exists_2101
  · exact exists_2102
  · exact exists_2103
  · exact exists_2104
  · exact exists_2105
  · exact exists_2106
  · exact exists_2107
  · exact exists_2108
  · exact exists_2109
  · exact exists_2110
  · exact exists_2111
  · exact exists_2112
  · exact exists_2113
  · exact exists_2114
  · exact exists_2115
  · exact exists_2116
  · exact exists_2117
  · exact exists_2118
  · exact exists_2119
  · exact exists_2120
  · exact exists_2121
private theorem block_2122_2146 (n : ℕ) (hlo : 2122 ≤ n) (hhi : n ≤ 2146) (h0 : 1 < n) :
    ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * n := by
  interval_cases n
  · exact exists_2122
  · exact exists_2123
  · exact exists_2124
  · exact exists_2125
  · exact exists_2126
  · exact exists_2127
  · exact exists_2128
  · exact exists_2129
  · exact exists_2130
  · exact exists_2131
  · exact exists_2132
  · exact exists_2133
  · exact exists_2134
  · exact exists_2135
  · exact exists_2136
  · exact exists_2137
  · exact exists_2138
  · exact exists_2139
  · exact exists_2140
  · exact exists_2141
  · exact exists_2142
  · exact exists_2143
  · exact exists_2144
  · exact exists_2145
  · exact exists_2146
private theorem block_2147_2171 (n : ℕ) (hlo : 2147 ≤ n) (hhi : n ≤ 2171) (h0 : 1 < n) :
    ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * n := by
  interval_cases n
  · exact exists_2147
  · exact exists_2148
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
private theorem block_2172_2196 (n : ℕ) (hlo : 2172 ≤ n) (hhi : n ≤ 2196) (h0 : 1 < n) :
    ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * n := by
  interval_cases n
  · exact exists_2172
  · exact exists_2173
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
private theorem block_2197_2221 (n : ℕ) (hlo : 2197 ≤ n) (hhi : n ≤ 2221) (h0 : 1 < n) :
    ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * n := by
  interval_cases n
  · exact exists_2197
  · exact exists_2198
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

private theorem of_range (n : ℕ) (hlo : 2072 ≤ n) (hN : n ≤ 2221) (h0 : 1 < n) :
    ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * n := by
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

def H1 : Prop := ∀ n : ℕ, 2071 < n → n ≤ 2221 → 1 < n → ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * n

def H2 : Prop := ∀ n : ℕ, 2221 < n → 1 < n → ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * n

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 2072 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a303702_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 2221
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a303702_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
