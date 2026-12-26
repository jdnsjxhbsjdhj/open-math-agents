import OMAReductions.R_oeis_a064915_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a064915.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 2270 (cases in [2121, 2270]). -/

namespace OMA.R_oeis_a064915_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_2121 (ho : 2121 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2121 = p + q * 2 ^ 2 :=
  ⟨2113, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2122 (ho : 2122 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2122 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2123 (ho : 2123 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2123 = p + q * 2 ^ 2 :=
  ⟨2111, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2124 (ho : 2124 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2124 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2125 (ho : 2125 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2125 = p + q * 2 ^ 2 :=
  ⟨2113, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2126 (ho : 2126 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2126 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2127 (ho : 2127 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2127 = p + q * 2 ^ 2 :=
  ⟨2099, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2128 (ho : 2128 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2128 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2129 (ho : 2129 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2129 = p + q * 2 ^ 2 :=
  ⟨2053, 19, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2130 (ho : 2130 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2130 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2131 (ho : 2131 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2131 = p + q * 2 ^ 2 :=
  ⟨2111, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2132 (ho : 2132 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2132 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2133 (ho : 2133 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2133 = p + q * 2 ^ 2 :=
  ⟨2113, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2134 (ho : 2134 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2134 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2135 (ho : 2135 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2135 = p + q * 2 ^ 2 :=
  ⟨2083, 13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2136 (ho : 2136 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2136 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2137 (ho : 2137 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2137 = p + q * 2 ^ 2 :=
  ⟨2129, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2138 (ho : 2138 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2138 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2139 (ho : 2139 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2139 = p + q * 2 ^ 2 :=
  ⟨2131, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2140 (ho : 2140 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2140 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2141 (ho : 2141 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2141 = p + q * 2 ^ 2 :=
  ⟨2129, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2142 (ho : 2142 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2142 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2143 (ho : 2143 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2143 = p + q * 2 ^ 2 :=
  ⟨2131, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2144 (ho : 2144 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2144 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2145 (ho : 2145 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2145 = p + q * 2 ^ 2 :=
  ⟨2137, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2146 (ho : 2146 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2146 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2147 (ho : 2147 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2147 = p + q * 2 ^ 2 :=
  ⟨1999, 37, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2148 (ho : 2148 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2148 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2149 (ho : 2149 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2149 = p + q * 2 ^ 2 :=
  ⟨2141, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2150 (ho : 2150 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2150 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2151 (ho : 2151 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2151 = p + q * 2 ^ 2 :=
  ⟨2143, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2152 (ho : 2152 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2152 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2153 (ho : 2153 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2153 = p + q * 2 ^ 2 :=
  ⟨2141, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2154 (ho : 2154 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2154 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2155 (ho : 2155 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2155 = p + q * 2 ^ 2 :=
  ⟨2143, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2156 (ho : 2156 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2156 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2157 (ho : 2157 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2157 = p + q * 2 ^ 2 :=
  ⟨2137, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2158 (ho : 2158 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2158 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2159 (ho : 2159 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2159 = p + q * 2 ^ 2 :=
  ⟨2131, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2160 (ho : 2160 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2160 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2161 (ho : 2161 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2161 = p + q * 2 ^ 2 :=
  ⟨2153, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2162 (ho : 2162 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2162 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2163 (ho : 2163 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2163 = p + q * 2 ^ 2 :=
  ⟨2143, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2164 (ho : 2164 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2164 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2165 (ho : 2165 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2165 = p + q * 2 ^ 2 :=
  ⟨2153, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2166 (ho : 2166 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2166 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2167 (ho : 2167 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2167 = p + q * 2 ^ 2 :=
  ⟨2099, 17, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2168 (ho : 2168 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2168 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2169 (ho : 2169 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2169 = p + q * 2 ^ 2 :=
  ⟨2161, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2170 (ho : 2170 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2170 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2171 (ho : 2171 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2171 = p + q * 2 ^ 2 :=
  ⟨2143, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2172 (ho : 2172 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2172 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2173 (ho : 2173 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2173 = p + q * 2 ^ 2 :=
  ⟨2161, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2174 (ho : 2174 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2174 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2175 (ho : 2175 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2175 = p + q * 2 ^ 2 :=
  ⟨2131, 11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2176 (ho : 2176 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2176 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2177 (ho : 2177 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2177 = p + q * 2 ^ 2 :=
  ⟨2053, 31, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2178 (ho : 2178 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2178 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2179 (ho : 2179 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2179 = p + q * 2 ^ 2 :=
  ⟨2111, 17, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2180 (ho : 2180 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2180 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2181 (ho : 2181 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2181 = p + q * 2 ^ 2 :=
  ⟨2161, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2182 (ho : 2182 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2182 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2183 (ho : 2183 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2183 = p + q * 2 ^ 2 :=
  ⟨2131, 13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2184 (ho : 2184 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2184 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2185 (ho : 2185 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2185 = p + q * 2 ^ 2 :=
  ⟨2141, 11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2186 (ho : 2186 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2186 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2187 (ho : 2187 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2187 = p + q * 2 ^ 2 :=
  ⟨2179, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2188 (ho : 2188 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2188 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2189 (ho : 2189 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2189 = p + q * 2 ^ 2 :=
  ⟨2161, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2190 (ho : 2190 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2190 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2191 (ho : 2191 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2191 = p + q * 2 ^ 2 :=
  ⟨2179, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2192 (ho : 2192 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2192 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2193 (ho : 2193 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2193 = p + q * 2 ^ 2 :=
  ⟨2141, 13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2194 (ho : 2194 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2194 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2195 (ho : 2195 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2195 = p + q * 2 ^ 2 :=
  ⟨2143, 13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2196 (ho : 2196 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2196 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2197 (ho : 2197 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2197 = p + q * 2 ^ 2 :=
  ⟨2153, 11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2198 (ho : 2198 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2198 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2199 (ho : 2199 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2199 = p + q * 2 ^ 2 :=
  ⟨2179, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2200 (ho : 2200 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2200 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2201 (ho : 2201 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2201 = p + q * 2 ^ 2 :=
  ⟨2053, 37, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2202 (ho : 2202 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2202 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2203 (ho : 2203 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2203 = p + q * 2 ^ 2 :=
  ⟨2111, 23, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2204 (ho : 2204 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2204 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2205 (ho : 2205 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2205 = p + q * 2 ^ 2 :=
  ⟨2161, 11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2206 (ho : 2206 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2206 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2207 (ho : 2207 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2207 = p + q * 2 ^ 2 :=
  ⟨2179, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2208 (ho : 2208 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2208 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2209 (ho : 2209 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2209 = p + q * 2 ^ 2 :=
  ⟨2141, 17, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2210 (ho : 2210 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2210 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2211 (ho : 2211 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2211 = p + q * 2 ^ 2 :=
  ⟨2203, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2212 (ho : 2212 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2212 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2213 (ho : 2213 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2213 = p + q * 2 ^ 2 :=
  ⟨2161, 13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2214 (ho : 2214 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2214 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2215 (ho : 2215 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2215 = p + q * 2 ^ 2 :=
  ⟨2207, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2216 (ho : 2216 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2216 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2217 (ho : 2217 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2217 = p + q * 2 ^ 2 :=
  ⟨2141, 19, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2218 (ho : 2218 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2218 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2219 (ho : 2219 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2219 = p + q * 2 ^ 2 :=
  ⟨2207, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2220 (ho : 2220 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2220 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2221 (ho : 2221 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2221 = p + q * 2 ^ 2 :=
  ⟨2213, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2222 (ho : 2222 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2222 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2223 (ho : 2223 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2223 = p + q * 2 ^ 2 :=
  ⟨2203, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2224 (ho : 2224 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2224 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2225 (ho : 2225 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2225 = p + q * 2 ^ 2 :=
  ⟨2213, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2226 (ho : 2226 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2226 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2227 (ho : 2227 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2227 = p + q * 2 ^ 2 :=
  ⟨2207, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2228 (ho : 2228 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2228 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2229 (ho : 2229 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2229 = p + q * 2 ^ 2 :=
  ⟨2221, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2230 (ho : 2230 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2230 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2231 (ho : 2231 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2231 = p + q * 2 ^ 2 :=
  ⟨2203, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2232 (ho : 2232 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2232 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2233 (ho : 2233 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2233 = p + q * 2 ^ 2 :=
  ⟨2221, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2234 (ho : 2234 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2234 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2235 (ho : 2235 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2235 = p + q * 2 ^ 2 :=
  ⟨2207, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2236 (ho : 2236 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2236 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2237 (ho : 2237 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2237 = p + q * 2 ^ 2 :=
  ⟨2161, 19, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2238 (ho : 2238 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2238 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2239 (ho : 2239 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2239 = p + q * 2 ^ 2 :=
  ⟨2027, 53, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2240 (ho : 2240 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2240 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2241 (ho : 2241 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2241 = p + q * 2 ^ 2 :=
  ⟨2221, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2242 (ho : 2242 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2242 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2243 (ho : 2243 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2243 = p + q * 2 ^ 2 :=
  ⟨1999, 61, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2244 (ho : 2244 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2244 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2245 (ho : 2245 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2245 = p + q * 2 ^ 2 :=
  ⟨2237, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2246 (ho : 2246 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2246 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2247 (ho : 2247 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2247 = p + q * 2 ^ 2 :=
  ⟨2239, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2248 (ho : 2248 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2248 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2249 (ho : 2249 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2249 = p + q * 2 ^ 2 :=
  ⟨2237, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2250 (ho : 2250 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2250 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2251 (ho : 2251 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2251 = p + q * 2 ^ 2 :=
  ⟨2243, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2252 (ho : 2252 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2252 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2253 (ho : 2253 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2253 = p + q * 2 ^ 2 :=
  ⟨2161, 23, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2254 (ho : 2254 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2254 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2255 (ho : 2255 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2255 = p + q * 2 ^ 2 :=
  ⟨2243, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2256 (ho : 2256 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2256 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2257 (ho : 2257 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2257 = p + q * 2 ^ 2 :=
  ⟨2237, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2258 (ho : 2258 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2258 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2259 (ho : 2259 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2259 = p + q * 2 ^ 2 :=
  ⟨2251, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2260 (ho : 2260 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2260 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2261 (ho : 2261 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2261 = p + q * 2 ^ 2 :=
  ⟨2137, 31, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2262 (ho : 2262 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2262 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2263 (ho : 2263 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2263 = p + q * 2 ^ 2 :=
  ⟨2251, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2264 (ho : 2264 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2264 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2265 (ho : 2265 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2265 = p + q * 2 ^ 2 :=
  ⟨2237, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2266 (ho : 2266 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2266 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2267 (ho : 2267 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2267 = p + q * 2 ^ 2 :=
  ⟨2239, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2268 (ho : 2268 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2268 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2269 (ho : 2269 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2269 = p + q * 2 ^ 2 :=
  ⟨2153, 29, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2270 (ho : 2270 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2270 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)

private theorem block_2121_2145 (n : ℕ) (hlo : 2121 ≤ n) (hhi : n ≤ 2145) (h0 : n % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p + q * 2 ^ 2 := by
  interval_cases n
  · exact exists_2121 h0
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
private theorem block_2146_2170 (n : ℕ) (hlo : 2146 ≤ n) (hhi : n ≤ 2170) (h0 : n % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p + q * 2 ^ 2 := by
  interval_cases n
  · exact exists_2146 h0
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
private theorem block_2171_2195 (n : ℕ) (hlo : 2171 ≤ n) (hhi : n ≤ 2195) (h0 : n % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p + q * 2 ^ 2 := by
  interval_cases n
  · exact exists_2171 h0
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
private theorem block_2196_2220 (n : ℕ) (hlo : 2196 ≤ n) (hhi : n ≤ 2220) (h0 : n % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p + q * 2 ^ 2 := by
  interval_cases n
  · exact exists_2196 h0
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
private theorem block_2221_2245 (n : ℕ) (hlo : 2221 ≤ n) (hhi : n ≤ 2245) (h0 : n % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p + q * 2 ^ 2 := by
  interval_cases n
  · exact exists_2221 h0
  · exact exists_2222 h0
  · exact exists_2223 h0
  · exact exists_2224 h0
  · exact exists_2225 h0
  · exact exists_2226 h0
  · exact exists_2227 h0
  · exact exists_2228 h0
  · exact exists_2229 h0
  · exact exists_2230 h0
  · exact exists_2231 h0
  · exact exists_2232 h0
  · exact exists_2233 h0
  · exact exists_2234 h0
  · exact exists_2235 h0
  · exact exists_2236 h0
  · exact exists_2237 h0
  · exact exists_2238 h0
  · exact exists_2239 h0
  · exact exists_2240 h0
  · exact exists_2241 h0
  · exact exists_2242 h0
  · exact exists_2243 h0
  · exact exists_2244 h0
  · exact exists_2245 h0
private theorem block_2246_2270 (n : ℕ) (hlo : 2246 ≤ n) (hhi : n ≤ 2270) (h0 : n % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p + q * 2 ^ 2 := by
  interval_cases n
  · exact exists_2246 h0
  · exact exists_2247 h0
  · exact exists_2248 h0
  · exact exists_2249 h0
  · exact exists_2250 h0
  · exact exists_2251 h0
  · exact exists_2252 h0
  · exact exists_2253 h0
  · exact exists_2254 h0
  · exact exists_2255 h0
  · exact exists_2256 h0
  · exact exists_2257 h0
  · exact exists_2258 h0
  · exact exists_2259 h0
  · exact exists_2260 h0
  · exact exists_2261 h0
  · exact exists_2262 h0
  · exact exists_2263 h0
  · exact exists_2264 h0
  · exact exists_2265 h0
  · exact exists_2266 h0
  · exact exists_2267 h0
  · exact exists_2268 h0
  · exact exists_2269 h0
  · exact exists_2270 h0

private theorem of_range (n : ℕ) (hlo : 2121 ≤ n) (hN : n ≤ 2270) (h0 : n % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p + q * 2 ^ 2 := by
  rcases Nat.lt_or_ge n 2146 with h2146 | h2146
  · exact block_2121_2145 n hlo (Nat.lt_succ_iff.mp h2146) h0
  rcases Nat.lt_or_ge n 2171 with h2171 | h2171
  · exact block_2146_2170 n h2146 (Nat.lt_succ_iff.mp h2171) h0
  rcases Nat.lt_or_ge n 2196 with h2196 | h2196
  · exact block_2171_2195 n h2171 (Nat.lt_succ_iff.mp h2196) h0
  rcases Nat.lt_or_ge n 2221 with h2221 | h2221
  · exact block_2196_2220 n h2196 (Nat.lt_succ_iff.mp h2221) h0
  rcases Nat.lt_or_ge n 2246 with h2246 | h2246
  · exact block_2221_2245 n h2221 (Nat.lt_succ_iff.mp h2246) h0
  exact block_2246_2270 n h2246 hN h0

def H1 : Prop := ∀ n : ℕ, 2120 < n → n ≤ 2270 → n % 2 = 1 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p + q * 2 ^ 2

def H2 : Prop := ∀ n : ℕ, 2270 < n → n % 2 = 1 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p + q * 2 ^ 2

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 2121 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a064915_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 2270
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a064915_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
