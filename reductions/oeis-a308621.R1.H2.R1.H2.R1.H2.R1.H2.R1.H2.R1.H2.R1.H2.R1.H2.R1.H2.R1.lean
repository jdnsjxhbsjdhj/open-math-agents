import OMAReductions.R_oeis_a308621_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a308621.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 2220 (cases in [2071, 2220]). -/

namespace OMA.R_oeis_a308621_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_2071 : ∃ a b c d : ℕ, 2071 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨24, 59, 0, 0, by norm_num⟩
private theorem exists_2072 : ∃ a b c d : ℕ, 2072 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨10, 63, 0, 0, by norm_num⟩
private theorem exists_2073 : ∃ a b c d : ℕ, 2073 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨10, 63, 1, 0, by norm_num⟩
private theorem exists_2074 : ∃ a b c d : ℕ, 2074 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨15, 62, 0, 0, by norm_num⟩
private theorem exists_2075 : ∃ a b c d : ℕ, 2075 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨43, 47, 0, 0, by norm_num⟩
private theorem exists_2076 : ∃ a b c d : ℕ, 2076 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨43, 47, 1, 0, by norm_num⟩
private theorem exists_2077 : ∃ a b c d : ℕ, 2077 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨15, 62, 2, 0, by norm_num⟩
private theorem exists_2078 : ∃ a b c d : ℕ, 2078 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨43, 47, 2, 0, by norm_num⟩
private theorem exists_2079 : ∃ a b c d : ℕ, 2079 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨10, 63, 3, 0, by norm_num⟩
private theorem exists_2080 : ∃ a b c d : ℕ, 2080 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨42, 48, 0, 0, by norm_num⟩
private theorem exists_2081 : ∃ a b c d : ℕ, 2081 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨0, 64, 0, 0, by norm_num⟩
private theorem exists_2082 : ∃ a b c d : ℕ, 2082 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨1, 64, 0, 0, by norm_num⟩
private theorem exists_2083 : ∃ a b c d : ℕ, 2083 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨11, 63, 0, 0, by norm_num⟩
private theorem exists_2084 : ∃ a b c d : ℕ, 2084 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨2, 64, 0, 0, by norm_num⟩
private theorem exists_2085 : ∃ a b c d : ℕ, 2085 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨2, 64, 1, 0, by norm_num⟩
private theorem exists_2086 : ∃ a b c d : ℕ, 2086 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨11, 63, 2, 0, by norm_num⟩
private theorem exists_2087 : ∃ a b c d : ℕ, 2087 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨3, 64, 0, 0, by norm_num⟩
private theorem exists_2088 : ∃ a b c d : ℕ, 2088 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨3, 64, 1, 0, by norm_num⟩
private theorem exists_2089 : ∃ a b c d : ℕ, 2089 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨29, 57, 0, 0, by norm_num⟩
private theorem exists_2090 : ∃ a b c d : ℕ, 2090 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨16, 62, 0, 0, by norm_num⟩
private theorem exists_2091 : ∃ a b c d : ℕ, 2091 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨4, 64, 0, 0, by norm_num⟩
private theorem exists_2092 : ∃ a b c d : ℕ, 2092 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨4, 64, 1, 0, by norm_num⟩
private theorem exists_2093 : ∃ a b c d : ℕ, 2093 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨31, 56, 0, 0, by norm_num⟩
private theorem exists_2094 : ∃ a b c d : ℕ, 2094 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨31, 56, 1, 0, by norm_num⟩
private theorem exists_2095 : ∃ a b c d : ℕ, 2095 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨12, 63, 0, 0, by norm_num⟩
private theorem exists_2096 : ∃ a b c d : ℕ, 2096 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨5, 64, 0, 0, by norm_num⟩
private theorem exists_2097 : ∃ a b c d : ℕ, 2097 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨5, 64, 1, 0, by norm_num⟩
private theorem exists_2098 : ∃ a b c d : ℕ, 2098 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨36, 53, 0, 0, by norm_num⟩
private theorem exists_2099 : ∃ a b c d : ℕ, 2099 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨36, 53, 1, 0, by norm_num⟩
private theorem exists_2100 : ∃ a b c d : ℕ, 2100 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨31, 56, 3, 0, by norm_num⟩
private theorem exists_2101 : ∃ a b c d : ℕ, 2101 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨36, 53, 2, 0, by norm_num⟩
private theorem exists_2102 : ∃ a b c d : ℕ, 2102 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨6, 64, 0, 0, by norm_num⟩
private theorem exists_2103 : ∃ a b c d : ℕ, 2103 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨6, 64, 1, 0, by norm_num⟩
private theorem exists_2104 : ∃ a b c d : ℕ, 2104 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨29, 57, 4, 0, by norm_num⟩
private theorem exists_2105 : ∃ a b c d : ℕ, 2105 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨6, 64, 2, 0, by norm_num⟩
private theorem exists_2106 : ∃ a b c d : ℕ, 2106 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨4, 64, 4, 0, by norm_num⟩
private theorem exists_2107 : ∃ a b c d : ℕ, 2107 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨17, 62, 0, 0, by norm_num⟩
private theorem exists_2108 : ∃ a b c d : ℕ, 2108 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨13, 63, 0, 0, by norm_num⟩
private theorem exists_2109 : ∃ a b c d : ℕ, 2109 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨7, 64, 0, 0, by norm_num⟩
private theorem exists_2110 : ∃ a b c d : ℕ, 2110 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨7, 64, 1, 0, by norm_num⟩
private theorem exists_2111 : ∃ a b c d : ℕ, 2111 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨13, 63, 2, 0, by norm_num⟩
private theorem exists_2112 : ∃ a b c d : ℕ, 2112 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨7, 64, 2, 0, by norm_num⟩
private theorem exists_2113 : ∃ a b c d : ℕ, 2113 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨36, 53, 4, 0, by norm_num⟩
private theorem exists_2114 : ∃ a b c d : ℕ, 2114 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨17, 62, 3, 0, by norm_num⟩
private theorem exists_2115 : ∃ a b c d : ℕ, 2115 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨13, 63, 3, 0, by norm_num⟩
private theorem exists_2116 : ∃ a b c d : ℕ, 2116 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨35, 54, 0, 0, by norm_num⟩
private theorem exists_2117 : ∃ a b c d : ℕ, 2117 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨8, 64, 0, 0, by norm_num⟩
private theorem exists_2118 : ∃ a b c d : ℕ, 2118 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨28, 58, 0, 0, by norm_num⟩
private theorem exists_2119 : ∃ a b c d : ℕ, 2119 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨30, 57, 0, 0, by norm_num⟩
private theorem exists_2120 : ∃ a b c d : ℕ, 2120 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨38, 52, 0, 0, by norm_num⟩
private theorem exists_2121 : ∃ a b c d : ℕ, 2121 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨38, 52, 1, 0, by norm_num⟩
private theorem exists_2122 : ∃ a b c d : ℕ, 2122 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨14, 63, 0, 0, by norm_num⟩
private theorem exists_2123 : ∃ a b c d : ℕ, 2123 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨21, 61, 0, 0, by norm_num⟩
private theorem exists_2124 : ∃ a b c d : ℕ, 2124 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨21, 61, 1, 0, by norm_num⟩
private theorem exists_2125 : ∃ a b c d : ℕ, 2125 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨18, 62, 0, 0, by norm_num⟩
private theorem exists_2126 : ∃ a b c d : ℕ, 2126 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨9, 64, 0, 0, by norm_num⟩
private theorem exists_2127 : ∃ a b c d : ℕ, 2127 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨9, 64, 1, 0, by norm_num⟩
private theorem exists_2128 : ∃ a b c d : ℕ, 2128 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨18, 62, 2, 0, by norm_num⟩
private theorem exists_2129 : ∃ a b c d : ℕ, 2129 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨42, 49, 0, 0, by norm_num⟩
private theorem exists_2130 : ∃ a b c d : ℕ, 2130 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨42, 49, 1, 0, by norm_num⟩
private theorem exists_2131 : ∃ a b c d : ℕ, 2131 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨24, 60, 0, 0, by norm_num⟩
private theorem exists_2132 : ∃ a b c d : ℕ, 2132 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨24, 60, 1, 0, by norm_num⟩
private theorem exists_2133 : ∃ a b c d : ℕ, 2133 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨9, 64, 3, 0, by norm_num⟩
private theorem exists_2134 : ∃ a b c d : ℕ, 2134 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨24, 60, 2, 0, by norm_num⟩
private theorem exists_2135 : ∃ a b c d : ℕ, 2135 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨37, 53, 0, 0, by norm_num⟩
private theorem exists_2136 : ∃ a b c d : ℕ, 2136 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨10, 64, 0, 0, by norm_num⟩
private theorem exists_2137 : ∃ a b c d : ℕ, 2137 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨15, 63, 0, 0, by norm_num⟩
private theorem exists_2138 : ∃ a b c d : ℕ, 2138 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨15, 63, 1, 0, by norm_num⟩
private theorem exists_2139 : ∃ a b c d : ℕ, 2139 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨10, 64, 2, 0, by norm_num⟩
private theorem exists_2140 : ∃ a b c d : ℕ, 2140 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨15, 63, 2, 0, by norm_num⟩
private theorem exists_2141 : ∃ a b c d : ℕ, 2141 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨9, 64, 4, 0, by norm_num⟩
private theorem exists_2142 : ∃ a b c d : ℕ, 2142 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨37, 53, 3, 0, by norm_num⟩
private theorem exists_2143 : ∃ a b c d : ℕ, 2143 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨10, 64, 3, 0, by norm_num⟩
private theorem exists_2144 : ∃ a b c d : ℕ, 2144 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨19, 62, 0, 0, by norm_num⟩
private theorem exists_2145 : ∃ a b c d : ℕ, 2145 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨22, 61, 0, 0, by norm_num⟩
private theorem exists_2146 : ∃ a b c d : ℕ, 2146 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨0, 65, 0, 0, by norm_num⟩
private theorem exists_2147 : ∃ a b c d : ℕ, 2147 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨1, 65, 0, 0, by norm_num⟩
private theorem exists_2148 : ∃ a b c d : ℕ, 2148 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨1, 65, 1, 0, by norm_num⟩
private theorem exists_2149 : ∃ a b c d : ℕ, 2149 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨2, 65, 0, 0, by norm_num⟩
private theorem exists_2150 : ∃ a b c d : ℕ, 2150 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨31, 57, 0, 0, by norm_num⟩
private theorem exists_2151 : ∃ a b c d : ℕ, 2151 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨31, 57, 1, 0, by norm_num⟩
private theorem exists_2152 : ∃ a b c d : ℕ, 2152 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨3, 65, 0, 0, by norm_num⟩
private theorem exists_2153 : ∃ a b c d : ℕ, 2153 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨16, 63, 0, 0, by norm_num⟩
private theorem exists_2154 : ∃ a b c d : ℕ, 2154 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨16, 63, 1, 0, by norm_num⟩
private theorem exists_2155 : ∃ a b c d : ℕ, 2155 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨3, 65, 2, 0, by norm_num⟩
private theorem exists_2156 : ∃ a b c d : ℕ, 2156 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨4, 65, 0, 0, by norm_num⟩
private theorem exists_2157 : ∃ a b c d : ℕ, 2157 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨4, 65, 1, 0, by norm_num⟩
private theorem exists_2158 : ∃ a b c d : ℕ, 2158 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨33, 56, 0, 0, by norm_num⟩
private theorem exists_2159 : ∃ a b c d : ℕ, 2159 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨12, 64, 0, 0, by norm_num⟩
private theorem exists_2160 : ∃ a b c d : ℕ, 2160 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨12, 64, 1, 0, by norm_num⟩
private theorem exists_2161 : ∃ a b c d : ℕ, 2161 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨5, 65, 0, 0, by norm_num⟩
private theorem exists_2162 : ∃ a b c d : ℕ, 2162 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨5, 65, 1, 0, by norm_num⟩
private theorem exists_2163 : ∃ a b c d : ℕ, 2163 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨46, 46, 0, 0, by norm_num⟩
private theorem exists_2164 : ∃ a b c d : ℕ, 2164 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨20, 62, 0, 0, by norm_num⟩
private theorem exists_2165 : ∃ a b c d : ℕ, 2165 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨20, 62, 1, 0, by norm_num⟩
private theorem exists_2166 : ∃ a b c d : ℕ, 2166 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨46, 46, 2, 0, by norm_num⟩
private theorem exists_2167 : ∃ a b c d : ℕ, 2167 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨6, 65, 0, 0, by norm_num⟩
private theorem exists_2168 : ∃ a b c d : ℕ, 2168 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨23, 61, 0, 0, by norm_num⟩
private theorem exists_2169 : ∃ a b c d : ℕ, 2169 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨23, 61, 1, 0, by norm_num⟩
private theorem exists_2170 : ∃ a b c d : ℕ, 2170 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨17, 63, 0, 0, by norm_num⟩
private theorem exists_2171 : ∃ a b c d : ℕ, 2171 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨35, 55, 0, 0, by norm_num⟩
private theorem exists_2172 : ∃ a b c d : ℕ, 2172 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨13, 64, 0, 0, by norm_num⟩
private theorem exists_2173 : ∃ a b c d : ℕ, 2173 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨38, 53, 0, 0, by norm_num⟩
private theorem exists_2174 : ∃ a b c d : ℕ, 2174 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨7, 65, 0, 0, by norm_num⟩
private theorem exists_2175 : ∃ a b c d : ℕ, 2175 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨7, 65, 1, 0, by norm_num⟩
private theorem exists_2176 : ∃ a b c d : ℕ, 2176 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨38, 53, 2, 0, by norm_num⟩
private theorem exists_2177 : ∃ a b c d : ℕ, 2177 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨28, 59, 0, 0, by norm_num⟩
private theorem exists_2178 : ∃ a b c d : ℕ, 2178 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨28, 59, 1, 0, by norm_num⟩
private theorem exists_2179 : ∃ a b c d : ℕ, 2179 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨42, 50, 0, 0, by norm_num⟩
private theorem exists_2180 : ∃ a b c d : ℕ, 2180 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨42, 50, 1, 0, by norm_num⟩
private theorem exists_2181 : ∃ a b c d : ℕ, 2181 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨7, 65, 3, 0, by norm_num⟩
private theorem exists_2182 : ∃ a b c d : ℕ, 2182 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨8, 65, 0, 0, by norm_num⟩
private theorem exists_2183 : ∃ a b c d : ℕ, 2183 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨8, 65, 1, 0, by norm_num⟩
private theorem exists_2184 : ∃ a b c d : ℕ, 2184 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨28, 59, 3, 0, by norm_num⟩
private theorem exists_2185 : ∃ a b c d : ℕ, 2185 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨21, 62, 0, 0, by norm_num⟩
private theorem exists_2186 : ∃ a b c d : ℕ, 2186 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨14, 64, 0, 0, by norm_num⟩
private theorem exists_2187 : ∃ a b c d : ℕ, 2187 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨14, 64, 1, 0, by norm_num⟩
private theorem exists_2188 : ∃ a b c d : ℕ, 2188 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨18, 63, 0, 0, by norm_num⟩
private theorem exists_2189 : ∃ a b c d : ℕ, 2189 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨37, 54, 0, 0, by norm_num⟩
private theorem exists_2190 : ∃ a b c d : ℕ, 2190 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨37, 54, 1, 0, by norm_num⟩
private theorem exists_2191 : ∃ a b c d : ℕ, 2191 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨9, 65, 0, 0, by norm_num⟩
private theorem exists_2192 : ∃ a b c d : ℕ, 2192 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨24, 61, 0, 0, by norm_num⟩
private theorem exists_2193 : ∃ a b c d : ℕ, 2193 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨24, 61, 1, 0, by norm_num⟩
private theorem exists_2194 : ∃ a b c d : ℕ, 2194 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨9, 65, 2, 0, by norm_num⟩
private theorem exists_2195 : ∃ a b c d : ℕ, 2195 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨24, 61, 2, 0, by norm_num⟩
private theorem exists_2196 : ∃ a b c d : ℕ, 2196 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨37, 54, 3, 0, by norm_num⟩
private theorem exists_2197 : ∃ a b c d : ℕ, 2197 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨8, 65, 4, 0, by norm_num⟩
private theorem exists_2198 : ∃ a b c d : ℕ, 2198 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨9, 65, 3, 0, by norm_num⟩
private theorem exists_2199 : ∃ a b c d : ℕ, 2199 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨40, 52, 0, 0, by norm_num⟩
private theorem exists_2200 : ∃ a b c d : ℕ, 2200 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨40, 52, 1, 0, by norm_num⟩
private theorem exists_2201 : ∃ a b c d : ℕ, 2201 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨10, 65, 0, 0, by norm_num⟩
private theorem exists_2202 : ∃ a b c d : ℕ, 2202 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨10, 65, 1, 0, by norm_num⟩
private theorem exists_2203 : ∃ a b c d : ℕ, 2203 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨18, 63, 4, 0, by norm_num⟩
private theorem exists_2204 : ∃ a b c d : ℕ, 2204 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨10, 65, 2, 0, by norm_num⟩
private theorem exists_2205 : ∃ a b c d : ℕ, 2205 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨7, 65, 5, 0, by norm_num⟩
private theorem exists_2206 : ∃ a b c d : ℕ, 2206 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨29, 59, 0, 0, by norm_num⟩
private theorem exists_2207 : ∃ a b c d : ℕ, 2207 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨19, 63, 0, 0, by norm_num⟩
private theorem exists_2208 : ∃ a b c d : ℕ, 2208 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨31, 58, 0, 0, by norm_num⟩
private theorem exists_2209 : ∃ a b c d : ℕ, 2209 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨27, 60, 0, 0, by norm_num⟩
private theorem exists_2210 : ∃ a b c d : ℕ, 2210 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨46, 47, 0, 0, by norm_num⟩
private theorem exists_2211 : ∃ a b c d : ℕ, 2211 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨46, 47, 1, 0, by norm_num⟩
private theorem exists_2212 : ∃ a b c d : ℕ, 2212 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨0, 66, 0, 0, by norm_num⟩
private theorem exists_2213 : ∃ a b c d : ℕ, 2213 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨1, 66, 0, 0, by norm_num⟩
private theorem exists_2214 : ∃ a b c d : ℕ, 2214 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨1, 66, 1, 0, by norm_num⟩
private theorem exists_2215 : ∃ a b c d : ℕ, 2215 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨2, 66, 0, 0, by norm_num⟩
private theorem exists_2216 : ∃ a b c d : ℕ, 2216 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨44, 49, 0, 0, by norm_num⟩
private theorem exists_2217 : ∃ a b c d : ℕ, 2217 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨16, 64, 0, 0, by norm_num⟩
private theorem exists_2218 : ∃ a b c d : ℕ, 2218 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨3, 66, 0, 0, by norm_num⟩
private theorem exists_2219 : ∃ a b c d : ℕ, 2219 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨3, 66, 1, 0, by norm_num⟩
private theorem exists_2220 : ∃ a b c d : ℕ, 2220 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨16, 64, 2, 0, by norm_num⟩

private theorem block_2071_2095 (n : ℕ) (hlo : 2071 ≤ n) (hhi : n ≤ 2095) :
    ∃ a b c d : ℕ, n = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) := by
  interval_cases n
  · exact exists_2071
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
private theorem block_2096_2120 (n : ℕ) (hlo : 2096 ≤ n) (hhi : n ≤ 2120) :
    ∃ a b c d : ℕ, n = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) := by
  interval_cases n
  · exact exists_2096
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
private theorem block_2121_2145 (n : ℕ) (hlo : 2121 ≤ n) (hhi : n ≤ 2145) :
    ∃ a b c d : ℕ, n = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) := by
  interval_cases n
  · exact exists_2121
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
private theorem block_2146_2170 (n : ℕ) (hlo : 2146 ≤ n) (hhi : n ≤ 2170) :
    ∃ a b c d : ℕ, n = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) := by
  interval_cases n
  · exact exists_2146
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
private theorem block_2171_2195 (n : ℕ) (hlo : 2171 ≤ n) (hhi : n ≤ 2195) :
    ∃ a b c d : ℕ, n = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) := by
  interval_cases n
  · exact exists_2171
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
private theorem block_2196_2220 (n : ℕ) (hlo : 2196 ≤ n) (hhi : n ≤ 2220) :
    ∃ a b c d : ℕ, n = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) := by
  interval_cases n
  · exact exists_2196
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

private theorem of_range (n : ℕ) (hlo : 2071 ≤ n) (hN : n ≤ 2220) :
    ∃ a b c d : ℕ, n = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) := by
  rcases Nat.lt_or_ge n 2096 with h2096 | h2096
  · exact block_2071_2095 n hlo (Nat.lt_succ_iff.mp h2096)
  rcases Nat.lt_or_ge n 2121 with h2121 | h2121
  · exact block_2096_2120 n h2096 (Nat.lt_succ_iff.mp h2121)
  rcases Nat.lt_or_ge n 2146 with h2146 | h2146
  · exact block_2121_2145 n h2121 (Nat.lt_succ_iff.mp h2146)
  rcases Nat.lt_or_ge n 2171 with h2171 | h2171
  · exact block_2146_2170 n h2146 (Nat.lt_succ_iff.mp h2171)
  rcases Nat.lt_or_ge n 2196 with h2196 | h2196
  · exact block_2171_2195 n h2171 (Nat.lt_succ_iff.mp h2196)
  exact block_2196_2220 n h2196 hN

def H1 : Prop := ∀ n : ℕ, 2070 < n → n ≤ 2220 → ∃ a b c d : ℕ, n = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d)

def H2 : Prop := ∀ n : ℕ, 2220 < n → ∃ a b c d : ℕ, n = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d)

theorem H1_holds : H1 := by
  intro n hlo hhi
  have hl : 2071 ≤ n := by omega
  exact of_range n hl hhi

theorem main : H1 → H2 → OMA.R_oeis_a308621_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 2220
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a308621_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
