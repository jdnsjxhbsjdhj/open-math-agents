import OMAReductions.R_oeis_a219026_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a219026.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 2200 (cases in [2051, 2200]). -/

namespace OMA.R_oeis_a219026_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_2051 (ho : Odd 2051) : ∃ p : ℕ, p ≤ 2051 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2051 - p) ∧ Nat.Prime (2 * 2051 + p - 2) :=
  ⟨11, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2052 (ho : Odd 2052) : ∃ p : ℕ, p ≤ 2052 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2052 - p) ∧ Nat.Prime (2 * 2052 + p - 2) :=
  absurd ho (by decide)
private theorem exists_2053 (ho : Odd 2053) : ∃ p : ℕ, p ≤ 2053 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2053 - p) ∧ Nat.Prime (2 * 2053 + p - 2) :=
  ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2054 (ho : Odd 2054) : ∃ p : ℕ, p ≤ 2054 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2054 - p) ∧ Nat.Prime (2 * 2054 + p - 2) :=
  absurd ho (by decide)
private theorem exists_2055 (ho : Odd 2055) : ∃ p : ℕ, p ≤ 2055 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2055 - p) ∧ Nat.Prime (2 * 2055 + p - 2) :=
  ⟨19, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2056 (ho : Odd 2056) : ∃ p : ℕ, p ≤ 2056 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2056 - p) ∧ Nat.Prime (2 * 2056 + p - 2) :=
  absurd ho (by decide)
private theorem exists_2057 (ho : Odd 2057) : ∃ p : ℕ, p ≤ 2057 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2057 - p) ∧ Nat.Prime (2 * 2057 + p - 2) :=
  ⟨41, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2058 (ho : Odd 2058) : ∃ p : ℕ, p ≤ 2058 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2058 - p) ∧ Nat.Prime (2 * 2058 + p - 2) :=
  absurd ho (by decide)
private theorem exists_2059 (ho : Odd 2059) : ∃ p : ℕ, p ≤ 2059 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2059 - p) ∧ Nat.Prime (2 * 2059 + p - 2) :=
  ⟨61, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2060 (ho : Odd 2060) : ∃ p : ℕ, p ≤ 2060 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2060 - p) ∧ Nat.Prime (2 * 2060 + p - 2) :=
  absurd ho (by decide)
private theorem exists_2061 (ho : Odd 2061) : ∃ p : ℕ, p ≤ 2061 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2061 - p) ∧ Nat.Prime (2 * 2061 + p - 2) :=
  ⟨109, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2062 (ho : Odd 2062) : ∃ p : ℕ, p ≤ 2062 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2062 - p) ∧ Nat.Prime (2 * 2062 + p - 2) :=
  absurd ho (by decide)
private theorem exists_2063 (ho : Odd 2063) : ∃ p : ℕ, p ≤ 2063 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2063 - p) ∧ Nat.Prime (2 * 2063 + p - 2) :=
  ⟨53, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2064 (ho : Odd 2064) : ∃ p : ℕ, p ≤ 2064 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2064 - p) ∧ Nat.Prime (2 * 2064 + p - 2) :=
  absurd ho (by decide)
private theorem exists_2065 (ho : Odd 2065) : ∃ p : ℕ, p ≤ 2065 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2065 - p) ∧ Nat.Prime (2 * 2065 + p - 2) :=
  ⟨31, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2066 (ho : Odd 2066) : ∃ p : ℕ, p ≤ 2066 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2066 - p) ∧ Nat.Prime (2 * 2066 + p - 2) :=
  absurd ho (by decide)
private theorem exists_2067 (ho : Odd 2067) : ∃ p : ℕ, p ≤ 2067 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2067 - p) ∧ Nat.Prime (2 * 2067 + p - 2) :=
  ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2068 (ho : Odd 2068) : ∃ p : ℕ, p ≤ 2068 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2068 - p) ∧ Nat.Prime (2 * 2068 + p - 2) :=
  absurd ho (by decide)
private theorem exists_2069 (ho : Odd 2069) : ∃ p : ℕ, p ≤ 2069 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2069 - p) ∧ Nat.Prime (2 * 2069 + p - 2) :=
  ⟨137, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2070 (ho : Odd 2070) : ∃ p : ℕ, p ≤ 2070 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2070 - p) ∧ Nat.Prime (2 * 2070 + p - 2) :=
  absurd ho (by decide)
private theorem exists_2071 (ho : Odd 2071) : ∃ p : ℕ, p ≤ 2071 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2071 - p) ∧ Nat.Prime (2 * 2071 + p - 2) :=
  ⟨13, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2072 (ho : Odd 2072) : ∃ p : ℕ, p ≤ 2072 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2072 - p) ∧ Nat.Prime (2 * 2072 + p - 2) :=
  absurd ho (by decide)
private theorem exists_2073 (ho : Odd 2073) : ∃ p : ℕ, p ≤ 2073 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2073 - p) ∧ Nat.Prime (2 * 2073 + p - 2) :=
  ⟨13, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2074 (ho : Odd 2074) : ∃ p : ℕ, p ≤ 2074 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2074 - p) ∧ Nat.Prime (2 * 2074 + p - 2) :=
  absurd ho (by decide)
private theorem exists_2075 (ho : Odd 2075) : ∃ p : ℕ, p ≤ 2075 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2075 - p) ∧ Nat.Prime (2 * 2075 + p - 2) :=
  ⟨11, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2076 (ho : Odd 2076) : ∃ p : ℕ, p ≤ 2076 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2076 - p) ∧ Nat.Prime (2 * 2076 + p - 2) :=
  absurd ho (by decide)
private theorem exists_2077 (ho : Odd 2077) : ∃ p : ℕ, p ≤ 2077 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2077 - p) ∧ Nat.Prime (2 * 2077 + p - 2) :=
  ⟨211, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2078 (ho : Odd 2078) : ∃ p : ℕ, p ≤ 2078 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2078 - p) ∧ Nat.Prime (2 * 2078 + p - 2) :=
  absurd ho (by decide)
private theorem exists_2079 (ho : Odd 2079) : ∃ p : ℕ, p ≤ 2079 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2079 - p) ∧ Nat.Prime (2 * 2079 + p - 2) :=
  ⟨241, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2080 (ho : Odd 2080) : ∃ p : ℕ, p ≤ 2080 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2080 - p) ∧ Nat.Prime (2 * 2080 + p - 2) :=
  absurd ho (by decide)
private theorem exists_2081 (ho : Odd 2081) : ∃ p : ℕ, p ≤ 2081 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2081 - p) ∧ Nat.Prime (2 * 2081 + p - 2) :=
  ⟨71, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2082 (ho : Odd 2082) : ∃ p : ℕ, p ≤ 2082 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2082 - p) ∧ Nat.Prime (2 * 2082 + p - 2) :=
  absurd ho (by decide)
private theorem exists_2083 (ho : Odd 2083) : ∃ p : ℕ, p ≤ 2083 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2083 - p) ∧ Nat.Prime (2 * 2083 + p - 2) :=
  ⟨13, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2084 (ho : Odd 2084) : ∃ p : ℕ, p ≤ 2084 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2084 - p) ∧ Nat.Prime (2 * 2084 + p - 2) :=
  absurd ho (by decide)
private theorem exists_2085 (ho : Odd 2085) : ∃ p : ℕ, p ≤ 2085 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2085 - p) ∧ Nat.Prime (2 * 2085 + p - 2) :=
  ⟨43, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2086 (ho : Odd 2086) : ∃ p : ℕ, p ≤ 2086 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2086 - p) ∧ Nat.Prime (2 * 2086 + p - 2) :=
  absurd ho (by decide)
private theorem exists_2087 (ho : Odd 2087) : ∃ p : ℕ, p ≤ 2087 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2087 - p) ∧ Nat.Prime (2 * 2087 + p - 2) :=
  ⟨47, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2088 (ho : Odd 2088) : ∃ p : ℕ, p ≤ 2088 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2088 - p) ∧ Nat.Prime (2 * 2088 + p - 2) :=
  absurd ho (by decide)
private theorem exists_2089 (ho : Odd 2089) : ∃ p : ℕ, p ≤ 2089 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2089 - p) ∧ Nat.Prime (2 * 2089 + p - 2) :=
  ⟨67, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2090 (ho : Odd 2090) : ∃ p : ℕ, p ≤ 2090 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2090 - p) ∧ Nat.Prime (2 * 2090 + p - 2) :=
  absurd ho (by decide)
private theorem exists_2091 (ho : Odd 2091) : ∃ p : ℕ, p ≤ 2091 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2091 - p) ∧ Nat.Prime (2 * 2091 + p - 2) :=
  ⟨103, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2092 (ho : Odd 2092) : ∃ p : ℕ, p ≤ 2092 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2092 - p) ∧ Nat.Prime (2 * 2092 + p - 2) :=
  absurd ho (by decide)
private theorem exists_2093 (ho : Odd 2093) : ∃ p : ℕ, p ≤ 2093 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2093 - p) ∧ Nat.Prime (2 * 2093 + p - 2) :=
  ⟨47, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2094 (ho : Odd 2094) : ∃ p : ℕ, p ≤ 2094 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2094 - p) ∧ Nat.Prime (2 * 2094 + p - 2) :=
  absurd ho (by decide)
private theorem exists_2095 (ho : Odd 2095) : ∃ p : ℕ, p ≤ 2095 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2095 - p) ∧ Nat.Prime (2 * 2095 + p - 2) :=
  ⟨13, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2096 (ho : Odd 2096) : ∃ p : ℕ, p ≤ 2096 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2096 - p) ∧ Nat.Prime (2 * 2096 + p - 2) :=
  absurd ho (by decide)
private theorem exists_2097 (ho : Odd 2097) : ∃ p : ℕ, p ≤ 2097 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2097 - p) ∧ Nat.Prime (2 * 2097 + p - 2) :=
  ⟨37, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2098 (ho : Odd 2098) : ∃ p : ℕ, p ≤ 2098 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2098 - p) ∧ Nat.Prime (2 * 2098 + p - 2) :=
  absurd ho (by decide)
private theorem exists_2099 (ho : Odd 2099) : ∃ p : ℕ, p ≤ 2099 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2099 - p) ∧ Nat.Prime (2 * 2099 + p - 2) :=
  ⟨251, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2100 (ho : Odd 2100) : ∃ p : ℕ, p ≤ 2100 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2100 - p) ∧ Nat.Prime (2 * 2100 + p - 2) :=
  absurd ho (by decide)
private theorem exists_2101 (ho : Odd 2101) : ∃ p : ℕ, p ≤ 2101 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2101 - p) ∧ Nat.Prime (2 * 2101 + p - 2) :=
  ⟨43, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2102 (ho : Odd 2102) : ∃ p : ℕ, p ≤ 2102 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2102 - p) ∧ Nat.Prime (2 * 2102 + p - 2) :=
  absurd ho (by decide)
private theorem exists_2103 (ho : Odd 2103) : ∃ p : ℕ, p ≤ 2103 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2103 - p) ∧ Nat.Prime (2 * 2103 + p - 2) :=
  ⟨67, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2104 (ho : Odd 2104) : ∃ p : ℕ, p ≤ 2104 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2104 - p) ∧ Nat.Prime (2 * 2104 + p - 2) :=
  absurd ho (by decide)
private theorem exists_2105 (ho : Odd 2105) : ∃ p : ℕ, p ≤ 2105 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2105 - p) ∧ Nat.Prime (2 * 2105 + p - 2) :=
  ⟨53, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2106 (ho : Odd 2106) : ∃ p : ℕ, p ≤ 2106 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2106 - p) ∧ Nat.Prime (2 * 2106 + p - 2) :=
  absurd ho (by decide)
private theorem exists_2107 (ho : Odd 2107) : ∃ p : ℕ, p ≤ 2107 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2107 - p) ∧ Nat.Prime (2 * 2107 + p - 2) :=
  ⟨61, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2108 (ho : Odd 2108) : ∃ p : ℕ, p ≤ 2108 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2108 - p) ∧ Nat.Prime (2 * 2108 + p - 2) :=
  absurd ho (by decide)
private theorem exists_2109 (ho : Odd 2109) : ∃ p : ℕ, p ≤ 2109 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2109 - p) ∧ Nat.Prime (2 * 2109 + p - 2) :=
  ⟨307, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2110 (ho : Odd 2110) : ∃ p : ℕ, p ≤ 2110 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2110 - p) ∧ Nat.Prime (2 * 2110 + p - 2) :=
  absurd ho (by decide)
private theorem exists_2111 (ho : Odd 2111) : ∃ p : ℕ, p ≤ 2111 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2111 - p) ∧ Nat.Prime (2 * 2111 + p - 2) :=
  ⟨11, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2112 (ho : Odd 2112) : ∃ p : ℕ, p ≤ 2112 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2112 - p) ∧ Nat.Prime (2 * 2112 + p - 2) :=
  absurd ho (by decide)
private theorem exists_2113 (ho : Odd 2113) : ∃ p : ℕ, p ≤ 2113 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2113 - p) ∧ Nat.Prime (2 * 2113 + p - 2) :=
  ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2114 (ho : Odd 2114) : ∃ p : ℕ, p ≤ 2114 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2114 - p) ∧ Nat.Prime (2 * 2114 + p - 2) :=
  absurd ho (by decide)
private theorem exists_2115 (ho : Odd 2115) : ∃ p : ℕ, p ≤ 2115 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2115 - p) ∧ Nat.Prime (2 * 2115 + p - 2) :=
  ⟨13, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2116 (ho : Odd 2116) : ∃ p : ℕ, p ≤ 2116 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2116 - p) ∧ Nat.Prime (2 * 2116 + p - 2) :=
  absurd ho (by decide)
private theorem exists_2117 (ho : Odd 2117) : ∃ p : ℕ, p ≤ 2117 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2117 - p) ∧ Nat.Prime (2 * 2117 + p - 2) :=
  ⟨107, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2118 (ho : Odd 2118) : ∃ p : ℕ, p ≤ 2118 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2118 - p) ∧ Nat.Prime (2 * 2118 + p - 2) :=
  absurd ho (by decide)
private theorem exists_2119 (ho : Odd 2119) : ∃ p : ℕ, p ≤ 2119 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2119 - p) ∧ Nat.Prime (2 * 2119 + p - 2) :=
  ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2120 (ho : Odd 2120) : ∃ p : ℕ, p ≤ 2120 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2120 - p) ∧ Nat.Prime (2 * 2120 + p - 2) :=
  absurd ho (by decide)
private theorem exists_2121 (ho : Odd 2121) : ∃ p : ℕ, p ≤ 2121 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2121 - p) ∧ Nat.Prime (2 * 2121 + p - 2) :=
  ⟨13, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2122 (ho : Odd 2122) : ∃ p : ℕ, p ≤ 2122 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2122 - p) ∧ Nat.Prime (2 * 2122 + p - 2) :=
  absurd ho (by decide)
private theorem exists_2123 (ho : Odd 2123) : ∃ p : ℕ, p ≤ 2123 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2123 - p) ∧ Nat.Prime (2 * 2123 + p - 2) :=
  ⟨17, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2124 (ho : Odd 2124) : ∃ p : ℕ, p ≤ 2124 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2124 - p) ∧ Nat.Prime (2 * 2124 + p - 2) :=
  absurd ho (by decide)
private theorem exists_2125 (ho : Odd 2125) : ∃ p : ℕ, p ≤ 2125 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2125 - p) ∧ Nat.Prime (2 * 2125 + p - 2) :=
  ⟨193, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2126 (ho : Odd 2126) : ∃ p : ℕ, p ≤ 2126 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2126 - p) ∧ Nat.Prime (2 * 2126 + p - 2) :=
  absurd ho (by decide)
private theorem exists_2127 (ho : Odd 2127) : ∃ p : ℕ, p ≤ 2127 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2127 - p) ∧ Nat.Prime (2 * 2127 + p - 2) :=
  ⟨37, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2128 (ho : Odd 2128) : ∃ p : ℕ, p ≤ 2128 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2128 - p) ∧ Nat.Prime (2 * 2128 + p - 2) :=
  absurd ho (by decide)
private theorem exists_2129 (ho : Odd 2129) : ∃ p : ℕ, p ≤ 2129 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2129 - p) ∧ Nat.Prime (2 * 2129 + p - 2) :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2130 (ho : Odd 2130) : ∃ p : ℕ, p ≤ 2130 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2130 - p) ∧ Nat.Prime (2 * 2130 + p - 2) :=
  absurd ho (by decide)
private theorem exists_2131 (ho : Odd 2131) : ∃ p : ℕ, p ≤ 2131 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2131 - p) ∧ Nat.Prime (2 * 2131 + p - 2) :=
  ⟨103, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2132 (ho : Odd 2132) : ∃ p : ℕ, p ≤ 2132 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2132 - p) ∧ Nat.Prime (2 * 2132 + p - 2) :=
  absurd ho (by decide)
private theorem exists_2133 (ho : Odd 2133) : ∃ p : ℕ, p ≤ 2133 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2133 - p) ∧ Nat.Prime (2 * 2133 + p - 2) :=
  ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2134 (ho : Odd 2134) : ∃ p : ℕ, p ≤ 2134 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2134 - p) ∧ Nat.Prime (2 * 2134 + p - 2) :=
  absurd ho (by decide)
private theorem exists_2135 (ho : Odd 2135) : ∃ p : ℕ, p ≤ 2135 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2135 - p) ∧ Nat.Prime (2 * 2135 + p - 2) :=
  ⟨29, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2136 (ho : Odd 2136) : ∃ p : ℕ, p ≤ 2136 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2136 - p) ∧ Nat.Prime (2 * 2136 + p - 2) :=
  absurd ho (by decide)
private theorem exists_2137 (ho : Odd 2137) : ∃ p : ℕ, p ≤ 2137 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2137 - p) ∧ Nat.Prime (2 * 2137 + p - 2) :=
  ⟨331, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2138 (ho : Odd 2138) : ∃ p : ℕ, p ≤ 2138 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2138 - p) ∧ Nat.Prime (2 * 2138 + p - 2) :=
  absurd ho (by decide)
private theorem exists_2139 (ho : Odd 2139) : ∃ p : ℕ, p ≤ 2139 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2139 - p) ∧ Nat.Prime (2 * 2139 + p - 2) :=
  ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2140 (ho : Odd 2140) : ∃ p : ℕ, p ≤ 2140 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2140 - p) ∧ Nat.Prime (2 * 2140 + p - 2) :=
  absurd ho (by decide)
private theorem exists_2141 (ho : Odd 2141) : ∃ p : ℕ, p ≤ 2141 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2141 - p) ∧ Nat.Prime (2 * 2141 + p - 2) :=
  ⟨233, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2142 (ho : Odd 2142) : ∃ p : ℕ, p ≤ 2142 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2142 - p) ∧ Nat.Prime (2 * 2142 + p - 2) :=
  absurd ho (by decide)
private theorem exists_2143 (ho : Odd 2143) : ∃ p : ℕ, p ≤ 2143 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2143 - p) ∧ Nat.Prime (2 * 2143 + p - 2) :=
  ⟨13, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2144 (ho : Odd 2144) : ∃ p : ℕ, p ≤ 2144 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2144 - p) ∧ Nat.Prime (2 * 2144 + p - 2) :=
  absurd ho (by decide)
private theorem exists_2145 (ho : Odd 2145) : ∃ p : ℕ, p ≤ 2145 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2145 - p) ∧ Nat.Prime (2 * 2145 + p - 2) :=
  ⟨61, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2146 (ho : Odd 2146) : ∃ p : ℕ, p ≤ 2146 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2146 - p) ∧ Nat.Prime (2 * 2146 + p - 2) :=
  absurd ho (by decide)
private theorem exists_2147 (ho : Odd 2147) : ∃ p : ℕ, p ≤ 2147 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2147 - p) ∧ Nat.Prime (2 * 2147 + p - 2) :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2148 (ho : Odd 2148) : ∃ p : ℕ, p ≤ 2148 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2148 - p) ∧ Nat.Prime (2 * 2148 + p - 2) :=
  absurd ho (by decide)
private theorem exists_2149 (ho : Odd 2149) : ∃ p : ℕ, p ≤ 2149 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2149 - p) ∧ Nat.Prime (2 * 2149 + p - 2) :=
  ⟨67, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2150 (ho : Odd 2150) : ∃ p : ℕ, p ≤ 2150 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2150 - p) ∧ Nat.Prime (2 * 2150 + p - 2) :=
  absurd ho (by decide)
private theorem exists_2151 (ho : Odd 2151) : ∃ p : ℕ, p ≤ 2151 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2151 - p) ∧ Nat.Prime (2 * 2151 + p - 2) :=
  ⟨73, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2152 (ho : Odd 2152) : ∃ p : ℕ, p ≤ 2152 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2152 - p) ∧ Nat.Prime (2 * 2152 + p - 2) :=
  absurd ho (by decide)
private theorem exists_2153 (ho : Odd 2153) : ∃ p : ℕ, p ≤ 2153 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2153 - p) ∧ Nat.Prime (2 * 2153 + p - 2) :=
  ⟨23, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2154 (ho : Odd 2154) : ∃ p : ℕ, p ≤ 2154 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2154 - p) ∧ Nat.Prime (2 * 2154 + p - 2) :=
  absurd ho (by decide)
private theorem exists_2155 (ho : Odd 2155) : ∃ p : ℕ, p ≤ 2155 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2155 - p) ∧ Nat.Prime (2 * 2155 + p - 2) :=
  ⟨199, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2156 (ho : Odd 2156) : ∃ p : ℕ, p ≤ 2156 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2156 - p) ∧ Nat.Prime (2 * 2156 + p - 2) :=
  absurd ho (by decide)
private theorem exists_2157 (ho : Odd 2157) : ∃ p : ℕ, p ≤ 2157 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2157 - p) ∧ Nat.Prime (2 * 2157 + p - 2) :=
  ⟨61, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2158 (ho : Odd 2158) : ∃ p : ℕ, p ≤ 2158 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2158 - p) ∧ Nat.Prime (2 * 2158 + p - 2) :=
  absurd ho (by decide)
private theorem exists_2159 (ho : Odd 2159) : ∃ p : ℕ, p ≤ 2159 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2159 - p) ∧ Nat.Prime (2 * 2159 + p - 2) :=
  ⟨47, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2160 (ho : Odd 2160) : ∃ p : ℕ, p ≤ 2160 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2160 - p) ∧ Nat.Prime (2 * 2160 + p - 2) :=
  absurd ho (by decide)
private theorem exists_2161 (ho : Odd 2161) : ∃ p : ℕ, p ≤ 2161 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2161 - p) ∧ Nat.Prime (2 * 2161 + p - 2) :=
  ⟨103, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2162 (ho : Odd 2162) : ∃ p : ℕ, p ≤ 2162 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2162 - p) ∧ Nat.Prime (2 * 2162 + p - 2) :=
  absurd ho (by decide)
private theorem exists_2163 (ho : Odd 2163) : ∃ p : ℕ, p ≤ 2163 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2163 - p) ∧ Nat.Prime (2 * 2163 + p - 2) :=
  ⟨67, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2164 (ho : Odd 2164) : ∃ p : ℕ, p ≤ 2164 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2164 - p) ∧ Nat.Prime (2 * 2164 + p - 2) :=
  absurd ho (by decide)
private theorem exists_2165 (ho : Odd 2165) : ∃ p : ℕ, p ≤ 2165 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2165 - p) ∧ Nat.Prime (2 * 2165 + p - 2) :=
  ⟨113, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2166 (ho : Odd 2166) : ∃ p : ℕ, p ≤ 2166 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2166 - p) ∧ Nat.Prime (2 * 2166 + p - 2) :=
  absurd ho (by decide)
private theorem exists_2167 (ho : Odd 2167) : ∃ p : ℕ, p ≤ 2167 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2167 - p) ∧ Nat.Prime (2 * 2167 + p - 2) :=
  ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2168 (ho : Odd 2168) : ∃ p : ℕ, p ≤ 2168 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2168 - p) ∧ Nat.Prime (2 * 2168 + p - 2) :=
  absurd ho (by decide)
private theorem exists_2169 (ho : Odd 2169) : ∃ p : ℕ, p ≤ 2169 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2169 - p) ∧ Nat.Prime (2 * 2169 + p - 2) :=
  ⟨127, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2170 (ho : Odd 2170) : ∃ p : ℕ, p ≤ 2170 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2170 - p) ∧ Nat.Prime (2 * 2170 + p - 2) :=
  absurd ho (by decide)
private theorem exists_2171 (ho : Odd 2171) : ∃ p : ℕ, p ≤ 2171 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2171 - p) ∧ Nat.Prime (2 * 2171 + p - 2) :=
  ⟨83, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2172 (ho : Odd 2172) : ∃ p : ℕ, p ≤ 2172 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2172 - p) ∧ Nat.Prime (2 * 2172 + p - 2) :=
  absurd ho (by decide)
private theorem exists_2173 (ho : Odd 2173) : ∃ p : ℕ, p ≤ 2173 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2173 - p) ∧ Nat.Prime (2 * 2173 + p - 2) :=
  ⟨19, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2174 (ho : Odd 2174) : ∃ p : ℕ, p ≤ 2174 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2174 - p) ∧ Nat.Prime (2 * 2174 + p - 2) :=
  absurd ho (by decide)
private theorem exists_2175 (ho : Odd 2175) : ∃ p : ℕ, p ≤ 2175 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2175 - p) ∧ Nat.Prime (2 * 2175 + p - 2) :=
  ⟨61, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2176 (ho : Odd 2176) : ∃ p : ℕ, p ≤ 2176 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2176 - p) ∧ Nat.Prime (2 * 2176 + p - 2) :=
  absurd ho (by decide)
private theorem exists_2177 (ho : Odd 2177) : ∃ p : ℕ, p ≤ 2177 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2177 - p) ∧ Nat.Prime (2 * 2177 + p - 2) :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2178 (ho : Odd 2178) : ∃ p : ℕ, p ≤ 2178 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2178 - p) ∧ Nat.Prime (2 * 2178 + p - 2) :=
  absurd ho (by decide)
private theorem exists_2179 (ho : Odd 2179) : ∃ p : ℕ, p ≤ 2179 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2179 - p) ∧ Nat.Prime (2 * 2179 + p - 2) :=
  ⟨127, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2180 (ho : Odd 2180) : ∃ p : ℕ, p ≤ 2180 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2180 - p) ∧ Nat.Prime (2 * 2180 + p - 2) :=
  absurd ho (by decide)
private theorem exists_2181 (ho : Odd 2181) : ∃ p : ℕ, p ≤ 2181 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2181 - p) ∧ Nat.Prime (2 * 2181 + p - 2) :=
  ⟨13, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2182 (ho : Odd 2182) : ∃ p : ℕ, p ≤ 2182 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2182 - p) ∧ Nat.Prime (2 * 2182 + p - 2) :=
  absurd ho (by decide)
private theorem exists_2183 (ho : Odd 2183) : ∃ p : ℕ, p ≤ 2183 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2183 - p) ∧ Nat.Prime (2 * 2183 + p - 2) :=
  ⟨83, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2184 (ho : Odd 2184) : ∃ p : ℕ, p ≤ 2184 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2184 - p) ∧ Nat.Prime (2 * 2184 + p - 2) :=
  absurd ho (by decide)
private theorem exists_2185 (ho : Odd 2185) : ∃ p : ℕ, p ≤ 2185 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2185 - p) ∧ Nat.Prime (2 * 2185 + p - 2) :=
  ⟨73, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2186 (ho : Odd 2186) : ∃ p : ℕ, p ≤ 2186 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2186 - p) ∧ Nat.Prime (2 * 2186 + p - 2) :=
  absurd ho (by decide)
private theorem exists_2187 (ho : Odd 2187) : ∃ p : ℕ, p ≤ 2187 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2187 - p) ∧ Nat.Prime (2 * 2187 + p - 2) :=
  ⟨37, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2188 (ho : Odd 2188) : ∃ p : ℕ, p ≤ 2188 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2188 - p) ∧ Nat.Prime (2 * 2188 + p - 2) :=
  absurd ho (by decide)
private theorem exists_2189 (ho : Odd 2189) : ∃ p : ℕ, p ≤ 2189 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2189 - p) ∧ Nat.Prime (2 * 2189 + p - 2) :=
  ⟨107, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2190 (ho : Odd 2190) : ∃ p : ℕ, p ≤ 2190 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2190 - p) ∧ Nat.Prime (2 * 2190 + p - 2) :=
  absurd ho (by decide)
private theorem exists_2191 (ho : Odd 2191) : ∃ p : ℕ, p ≤ 2191 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2191 - p) ∧ Nat.Prime (2 * 2191 + p - 2) :=
  ⟨43, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2192 (ho : Odd 2192) : ∃ p : ℕ, p ≤ 2192 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2192 - p) ∧ Nat.Prime (2 * 2192 + p - 2) :=
  absurd ho (by decide)
private theorem exists_2193 (ho : Odd 2193) : ∃ p : ℕ, p ≤ 2193 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2193 - p) ∧ Nat.Prime (2 * 2193 + p - 2) :=
  ⟨13, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2194 (ho : Odd 2194) : ∃ p : ℕ, p ≤ 2194 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2194 - p) ∧ Nat.Prime (2 * 2194 + p - 2) :=
  absurd ho (by decide)
private theorem exists_2195 (ho : Odd 2195) : ∃ p : ℕ, p ≤ 2195 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2195 - p) ∧ Nat.Prime (2 * 2195 + p - 2) :=
  ⟨53, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2196 (ho : Odd 2196) : ∃ p : ℕ, p ≤ 2196 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2196 - p) ∧ Nat.Prime (2 * 2196 + p - 2) :=
  absurd ho (by decide)
private theorem exists_2197 (ho : Odd 2197) : ∃ p : ℕ, p ≤ 2197 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2197 - p) ∧ Nat.Prime (2 * 2197 + p - 2) :=
  ⟨31, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2198 (ho : Odd 2198) : ∃ p : ℕ, p ≤ 2198 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2198 - p) ∧ Nat.Prime (2 * 2198 + p - 2) :=
  absurd ho (by decide)
private theorem exists_2199 (ho : Odd 2199) : ∃ p : ℕ, p ≤ 2199 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2199 - p) ∧ Nat.Prime (2 * 2199 + p - 2) :=
  ⟨61, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2200 (ho : Odd 2200) : ∃ p : ℕ, p ≤ 2200 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2200 - p) ∧ Nat.Prime (2 * 2200 + p - 2) :=
  absurd ho (by decide)

private theorem block_2051_2075 (n : ℕ) (hlo : 2051 ≤ n) (hhi : n ≤ 2075) (h0 : 150 < n) (h1 : Odd n) :
    ∃ p : ℕ, p ≤ n ∧ Nat.Prime p ∧ Nat.Prime (2 * n - p) ∧ Nat.Prime (2 * n + p - 2) := by
  interval_cases n
  · exact exists_2051 h1
  · exact exists_2052 h1
  · exact exists_2053 h1
  · exact exists_2054 h1
  · exact exists_2055 h1
  · exact exists_2056 h1
  · exact exists_2057 h1
  · exact exists_2058 h1
  · exact exists_2059 h1
  · exact exists_2060 h1
  · exact exists_2061 h1
  · exact exists_2062 h1
  · exact exists_2063 h1
  · exact exists_2064 h1
  · exact exists_2065 h1
  · exact exists_2066 h1
  · exact exists_2067 h1
  · exact exists_2068 h1
  · exact exists_2069 h1
  · exact exists_2070 h1
  · exact exists_2071 h1
  · exact exists_2072 h1
  · exact exists_2073 h1
  · exact exists_2074 h1
  · exact exists_2075 h1
private theorem block_2076_2100 (n : ℕ) (hlo : 2076 ≤ n) (hhi : n ≤ 2100) (h0 : 150 < n) (h1 : Odd n) :
    ∃ p : ℕ, p ≤ n ∧ Nat.Prime p ∧ Nat.Prime (2 * n - p) ∧ Nat.Prime (2 * n + p - 2) := by
  interval_cases n
  · exact exists_2076 h1
  · exact exists_2077 h1
  · exact exists_2078 h1
  · exact exists_2079 h1
  · exact exists_2080 h1
  · exact exists_2081 h1
  · exact exists_2082 h1
  · exact exists_2083 h1
  · exact exists_2084 h1
  · exact exists_2085 h1
  · exact exists_2086 h1
  · exact exists_2087 h1
  · exact exists_2088 h1
  · exact exists_2089 h1
  · exact exists_2090 h1
  · exact exists_2091 h1
  · exact exists_2092 h1
  · exact exists_2093 h1
  · exact exists_2094 h1
  · exact exists_2095 h1
  · exact exists_2096 h1
  · exact exists_2097 h1
  · exact exists_2098 h1
  · exact exists_2099 h1
  · exact exists_2100 h1
private theorem block_2101_2125 (n : ℕ) (hlo : 2101 ≤ n) (hhi : n ≤ 2125) (h0 : 150 < n) (h1 : Odd n) :
    ∃ p : ℕ, p ≤ n ∧ Nat.Prime p ∧ Nat.Prime (2 * n - p) ∧ Nat.Prime (2 * n + p - 2) := by
  interval_cases n
  · exact exists_2101 h1
  · exact exists_2102 h1
  · exact exists_2103 h1
  · exact exists_2104 h1
  · exact exists_2105 h1
  · exact exists_2106 h1
  · exact exists_2107 h1
  · exact exists_2108 h1
  · exact exists_2109 h1
  · exact exists_2110 h1
  · exact exists_2111 h1
  · exact exists_2112 h1
  · exact exists_2113 h1
  · exact exists_2114 h1
  · exact exists_2115 h1
  · exact exists_2116 h1
  · exact exists_2117 h1
  · exact exists_2118 h1
  · exact exists_2119 h1
  · exact exists_2120 h1
  · exact exists_2121 h1
  · exact exists_2122 h1
  · exact exists_2123 h1
  · exact exists_2124 h1
  · exact exists_2125 h1
private theorem block_2126_2150 (n : ℕ) (hlo : 2126 ≤ n) (hhi : n ≤ 2150) (h0 : 150 < n) (h1 : Odd n) :
    ∃ p : ℕ, p ≤ n ∧ Nat.Prime p ∧ Nat.Prime (2 * n - p) ∧ Nat.Prime (2 * n + p - 2) := by
  interval_cases n
  · exact exists_2126 h1
  · exact exists_2127 h1
  · exact exists_2128 h1
  · exact exists_2129 h1
  · exact exists_2130 h1
  · exact exists_2131 h1
  · exact exists_2132 h1
  · exact exists_2133 h1
  · exact exists_2134 h1
  · exact exists_2135 h1
  · exact exists_2136 h1
  · exact exists_2137 h1
  · exact exists_2138 h1
  · exact exists_2139 h1
  · exact exists_2140 h1
  · exact exists_2141 h1
  · exact exists_2142 h1
  · exact exists_2143 h1
  · exact exists_2144 h1
  · exact exists_2145 h1
  · exact exists_2146 h1
  · exact exists_2147 h1
  · exact exists_2148 h1
  · exact exists_2149 h1
  · exact exists_2150 h1
private theorem block_2151_2175 (n : ℕ) (hlo : 2151 ≤ n) (hhi : n ≤ 2175) (h0 : 150 < n) (h1 : Odd n) :
    ∃ p : ℕ, p ≤ n ∧ Nat.Prime p ∧ Nat.Prime (2 * n - p) ∧ Nat.Prime (2 * n + p - 2) := by
  interval_cases n
  · exact exists_2151 h1
  · exact exists_2152 h1
  · exact exists_2153 h1
  · exact exists_2154 h1
  · exact exists_2155 h1
  · exact exists_2156 h1
  · exact exists_2157 h1
  · exact exists_2158 h1
  · exact exists_2159 h1
  · exact exists_2160 h1
  · exact exists_2161 h1
  · exact exists_2162 h1
  · exact exists_2163 h1
  · exact exists_2164 h1
  · exact exists_2165 h1
  · exact exists_2166 h1
  · exact exists_2167 h1
  · exact exists_2168 h1
  · exact exists_2169 h1
  · exact exists_2170 h1
  · exact exists_2171 h1
  · exact exists_2172 h1
  · exact exists_2173 h1
  · exact exists_2174 h1
  · exact exists_2175 h1
private theorem block_2176_2200 (n : ℕ) (hlo : 2176 ≤ n) (hhi : n ≤ 2200) (h0 : 150 < n) (h1 : Odd n) :
    ∃ p : ℕ, p ≤ n ∧ Nat.Prime p ∧ Nat.Prime (2 * n - p) ∧ Nat.Prime (2 * n + p - 2) := by
  interval_cases n
  · exact exists_2176 h1
  · exact exists_2177 h1
  · exact exists_2178 h1
  · exact exists_2179 h1
  · exact exists_2180 h1
  · exact exists_2181 h1
  · exact exists_2182 h1
  · exact exists_2183 h1
  · exact exists_2184 h1
  · exact exists_2185 h1
  · exact exists_2186 h1
  · exact exists_2187 h1
  · exact exists_2188 h1
  · exact exists_2189 h1
  · exact exists_2190 h1
  · exact exists_2191 h1
  · exact exists_2192 h1
  · exact exists_2193 h1
  · exact exists_2194 h1
  · exact exists_2195 h1
  · exact exists_2196 h1
  · exact exists_2197 h1
  · exact exists_2198 h1
  · exact exists_2199 h1
  · exact exists_2200 h1

private theorem of_range (n : ℕ) (hlo : 2051 ≤ n) (hN : n ≤ 2200) (h0 : 150 < n) (h1 : Odd n) :
    ∃ p : ℕ, p ≤ n ∧ Nat.Prime p ∧ Nat.Prime (2 * n - p) ∧ Nat.Prime (2 * n + p - 2) := by
  rcases Nat.lt_or_ge n 2076 with h2076 | h2076
  · exact block_2051_2075 n hlo (Nat.lt_succ_iff.mp h2076) h0 h1
  rcases Nat.lt_or_ge n 2101 with h2101 | h2101
  · exact block_2076_2100 n h2076 (Nat.lt_succ_iff.mp h2101) h0 h1
  rcases Nat.lt_or_ge n 2126 with h2126 | h2126
  · exact block_2101_2125 n h2101 (Nat.lt_succ_iff.mp h2126) h0 h1
  rcases Nat.lt_or_ge n 2151 with h2151 | h2151
  · exact block_2126_2150 n h2126 (Nat.lt_succ_iff.mp h2151) h0 h1
  rcases Nat.lt_or_ge n 2176 with h2176 | h2176
  · exact block_2151_2175 n h2151 (Nat.lt_succ_iff.mp h2176) h0 h1
  exact block_2176_2200 n h2176 hN h0 h1

def H1 : Prop := ∀ n : ℕ, 2050 < n → n ≤ 2200 → 150 < n → Odd n → ∃ p : ℕ, p ≤ n ∧ Nat.Prime p ∧ Nat.Prime (2 * n - p) ∧ Nat.Prime (2 * n + p - 2)

def H2 : Prop := ∀ n : ℕ, 2200 < n → 150 < n → Odd n → ∃ p : ℕ, p ≤ n ∧ Nat.Prime p ∧ Nat.Prime (2 * n - p) ∧ Nat.Prime (2 * n + p - 2)

theorem H1_holds : H1 := by
  intro n hlo hhi h0 h1
  have hl : 2051 ≤ n := by omega
  exact of_range n hl hhi h0 h1

theorem main : H1 → H2 → OMA.R_oeis_a219026_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0 a1
  by_cases hle : n ≤ 2200
  · exact h1 n hlo hle a0 a1
  · exact h2 n (by omega) a0 a1

end OMA.R_oeis_a219026_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
