import OMAReductions.R_oeis_a230254_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a230254.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 2200 (cases in [2051, 2200]). -/

namespace OMA.R_oeis_a230254_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_2051 : ∃ p q : ℕ, p + q = 2051 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨11, 2040, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2052 : ∃ p q : ℕ, p + q = 2052 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨3, 2049, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2053 : ∃ p q : ℕ, p + q = 2053 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨11, 2042, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2054 : ∃ p q : ℕ, p + q = 2054 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨2, 2052, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2055 : ∃ p q : ℕ, p + q = 2055 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨5, 2050, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2056 : ∃ p q : ℕ, p + q = 2056 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨31, 2025, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2057 : ∃ p q : ℕ, p + q = 2057 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨11, 2046, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2058 : ∃ p q : ℕ, p + q = 2058 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨3, 2055, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2059 : ∃ p q : ℕ, p + q = 2059 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨5, 2054, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2060 : ∃ p q : ℕ, p + q = 2060 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨19, 2041, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2061 : ∃ p q : ℕ, p + q = 2061 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨11, 2050, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2062 : ∃ p q : ℕ, p + q = 2062 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨7, 2055, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2063 : ∃ p q : ℕ, p + q = 2063 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨19, 2044, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2064 : ∃ p q : ℕ, p + q = 2064 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨47, 2017, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2065 : ∃ p q : ℕ, p + q = 2065 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨7, 2058, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2066 : ∃ p q : ℕ, p + q = 2066 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨3, 2063, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2067 : ∃ p q : ℕ, p + q = 2067 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨3, 2064, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2068 : ∃ p q : ℕ, p + q = 2068 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨11, 2057, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2069 : ∃ p q : ℕ, p + q = 2069 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨3, 2066, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2070 : ∃ p q : ℕ, p + q = 2070 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨59, 2011, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2071 : ∃ p q : ℕ, p + q = 2071 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨5, 2066, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2072 : ∃ p q : ℕ, p + q = 2072 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨3, 2069, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2073 : ∃ p q : ℕ, p + q = 2073 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨11, 2062, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2074 : ∃ p q : ℕ, p + q = 2074 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨2, 2072, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2075 : ∃ p q : ℕ, p + q = 2075 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨5, 2070, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2076 : ∃ p q : ℕ, p + q = 2076 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨11, 2065, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2077 : ∃ p q : ℕ, p + q = 2077 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨5, 2072, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2078 : ∃ p q : ℕ, p + q = 2078 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨43, 2035, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2079 : ∃ p q : ℕ, p + q = 2079 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨3, 2076, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2080 : ∃ p q : ℕ, p + q = 2080 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨7, 2073, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2081 : ∃ p q : ℕ, p + q = 2081 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨3, 2078, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2082 : ∃ p q : ℕ, p + q = 2082 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨2, 2080, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2083 : ∃ p q : ℕ, p + q = 2083 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨11, 2072, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2084 : ∃ p q : ℕ, p + q = 2084 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨23, 2061, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2085 : ∃ p q : ℕ, p + q = 2085 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨29, 2056, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2086 : ∃ p q : ℕ, p + q = 2086 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨7, 2079, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2087 : ∃ p q : ℕ, p + q = 2087 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨5, 2082, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2088 : ∃ p q : ℕ, p + q = 2088 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨23, 2065, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2089 : ∃ p q : ℕ, p + q = 2089 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨7, 2082, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2090 : ∃ p q : ℕ, p + q = 2090 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨47, 2043, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2091 : ∃ p q : ℕ, p + q = 2091 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨3, 2088, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2092 : ∃ p q : ℕ, p + q = 2092 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨11, 2081, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2093 : ∃ p q : ℕ, p + q = 2093 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨13, 2080, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2094 : ∃ p q : ℕ, p + q = 2094 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨59, 2035, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2095 : ∃ p q : ℕ, p + q = 2095 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨5, 2090, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2096 : ∃ p q : ℕ, p + q = 2096 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨11, 2085, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2097 : ∃ p q : ℕ, p + q = 2097 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨5, 2092, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2098 : ∃ p q : ℕ, p + q = 2098 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨31, 2067, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2099 : ∃ p q : ℕ, p + q = 2099 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨7, 2092, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2100 : ∃ p q : ℕ, p + q = 2100 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨59, 2041, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2101 : ∃ p q : ℕ, p + q = 2101 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨7, 2094, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2102 : ∃ p q : ℕ, p + q = 2102 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨11, 2091, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2103 : ∃ p q : ℕ, p + q = 2103 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨3, 2100, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2104 : ∃ p q : ℕ, p + q = 2104 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨7, 2097, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2105 : ∃ p q : ℕ, p + q = 2105 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨5, 2100, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2106 : ∃ p q : ℕ, p + q = 2106 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨47, 2059, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2107 : ∃ p q : ℕ, p + q = 2107 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨11, 2096, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2108 : ∃ p q : ℕ, p + q = 2108 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨3, 2105, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2109 : ∃ p q : ℕ, p + q = 2109 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨11, 2098, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2110 : ∃ p q : ℕ, p + q = 2110 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨2, 2108, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2111 : ∃ p q : ℕ, p + q = 2111 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨3, 2108, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2112 : ∃ p q : ℕ, p + q = 2112 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨3, 2109, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2113 : ∃ p q : ℕ, p + q = 2113 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨11, 2102, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2114 : ∃ p q : ℕ, p + q = 2114 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨2, 2112, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2115 : ∃ p q : ℕ, p + q = 2115 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨47, 2068, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2116 : ∃ p q : ℕ, p + q = 2116 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨23, 2093, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2117 : ∃ p q : ℕ, p + q = 2117 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨3, 2114, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2118 : ∃ p q : ℕ, p + q = 2118 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨3, 2115, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2119 : ∃ p q : ℕ, p + q = 2119 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨5, 2114, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2120 : ∃ p q : ℕ, p + q = 2120 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨19, 2101, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2121 : ∃ p q : ℕ, p + q = 2121 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨53, 2068, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2122 : ∃ p q : ℕ, p + q = 2122 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨2, 2120, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2123 : ∃ p q : ℕ, p + q = 2123 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨3, 2120, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2124 : ∃ p q : ℕ, p + q = 2124 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨3, 2121, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2125 : ∃ p q : ℕ, p + q = 2125 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨5, 2120, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2126 : ∃ p q : ℕ, p + q = 2126 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨2, 2124, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2127 : ∃ p q : ℕ, p + q = 2127 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨5, 2122, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2128 : ∃ p q : ℕ, p + q = 2128 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨11, 2117, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2129 : ∃ p q : ℕ, p + q = 2129 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨3, 2126, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2130 : ∃ p q : ℕ, p + q = 2130 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨47, 2083, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2131 : ∃ p q : ℕ, p + q = 2131 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨5, 2126, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2132 : ∃ p q : ℕ, p + q = 2132 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨3, 2129, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2133 : ∃ p q : ℕ, p + q = 2133 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨3, 2130, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2134 : ∃ p q : ℕ, p + q = 2134 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨11, 2123, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2135 : ∃ p q : ℕ, p + q = 2135 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨7, 2128, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2136 : ∃ p q : ℕ, p + q = 2136 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨23, 2113, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2137 : ∃ p q : ℕ, p + q = 2137 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨5, 2132, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2138 : ∃ p q : ℕ, p + q = 2138 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨3, 2135, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2139 : ∃ p q : ℕ, p + q = 2139 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨3, 2136, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2140 : ∃ p q : ℕ, p + q = 2140 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨19, 2121, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2141 : ∃ p q : ℕ, p + q = 2141 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨7, 2134, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2142 : ∃ p q : ℕ, p + q = 2142 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨107, 2035, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2143 : ∃ p q : ℕ, p + q = 2143 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨53, 2090, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2144 : ∃ p q : ℕ, p + q = 2144 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨3, 2141, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2145 : ∃ p q : ℕ, p + q = 2145 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨5, 2140, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2146 : ∃ p q : ℕ, p + q = 2146 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨2, 2144, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2147 : ∃ p q : ℕ, p + q = 2147 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨3, 2144, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2148 : ∃ p q : ℕ, p + q = 2148 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨11, 2137, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2149 : ∃ p q : ℕ, p + q = 2149 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨11, 2138, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2150 : ∃ p q : ℕ, p + q = 2150 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨7, 2143, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2151 : ∃ p q : ℕ, p + q = 2151 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨3, 2148, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2152 : ∃ p q : ℕ, p + q = 2152 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨7, 2145, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2153 : ∃ p q : ℕ, p + q = 2153 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨11, 2142, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2154 : ∃ p q : ℕ, p + q = 2154 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨2, 2152, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2155 : ∃ p q : ℕ, p + q = 2155 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨5, 2150, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2156 : ∃ p q : ℕ, p + q = 2156 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨7, 2149, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2157 : ∃ p q : ℕ, p + q = 2157 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨23, 2134, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2158 : ∃ p q : ℕ, p + q = 2158 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨19, 2139, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2159 : ∃ p q : ℕ, p + q = 2159 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨7, 2152, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2160 : ∃ p q : ℕ, p + q = 2160 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨59, 2101, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2161 : ∃ p q : ℕ, p + q = 2161 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨5, 2156, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2162 : ∃ p q : ℕ, p + q = 2162 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨11, 2151, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2163 : ∃ p q : ℕ, p + q = 2163 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨41, 2122, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2164 : ∃ p q : ℕ, p + q = 2164 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨7, 2157, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2165 : ∃ p q : ℕ, p + q = 2165 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨5, 2160, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2166 : ∃ p q : ℕ, p + q = 2166 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨3, 2163, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2167 : ∃ p q : ℕ, p + q = 2167 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨7, 2160, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2168 : ∃ p q : ℕ, p + q = 2168 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨19, 2149, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2169 : ∃ p q : ℕ, p + q = 2169 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨47, 2122, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2170 : ∃ p q : ℕ, p + q = 2170 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨2, 2168, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2171 : ∃ p q : ℕ, p + q = 2171 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨3, 2168, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2172 : ∃ p q : ℕ, p + q = 2172 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨3, 2169, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2173 : ∃ p q : ℕ, p + q = 2173 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨11, 2162, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2174 : ∃ p q : ℕ, p + q = 2174 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨2, 2172, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2175 : ∃ p q : ℕ, p + q = 2175 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨17, 2158, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2176 : ∃ p q : ℕ, p + q = 2176 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨7, 2169, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2177 : ∃ p q : ℕ, p + q = 2177 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨3, 2174, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2178 : ∃ p q : ℕ, p + q = 2178 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨11, 2167, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2179 : ∃ p q : ℕ, p + q = 2179 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨7, 2172, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2180 : ∃ p q : ℕ, p + q = 2180 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨7, 2173, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2181 : ∃ p q : ℕ, p + q = 2181 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨3, 2178, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2182 : ∃ p q : ℕ, p + q = 2182 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨2, 2180, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2183 : ∃ p q : ℕ, p + q = 2183 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨11, 2172, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2184 : ∃ p q : ℕ, p + q = 2184 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨3, 2181, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2185 : ∃ p q : ℕ, p + q = 2185 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨7, 2178, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2186 : ∃ p q : ℕ, p + q = 2186 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨43, 2143, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2187 : ∃ p q : ℕ, p + q = 2187 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨5, 2182, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2188 : ∃ p q : ℕ, p + q = 2188 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨11, 2177, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2189 : ∃ p q : ℕ, p + q = 2189 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨3, 2186, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2190 : ∃ p q : ℕ, p + q = 2190 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨167, 2023, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2191 : ∃ p q : ℕ, p + q = 2191 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨7, 2184, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2192 : ∃ p q : ℕ, p + q = 2192 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨7, 2185, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2193 : ∃ p q : ℕ, p + q = 2193 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨11, 2182, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2194 : ∃ p q : ℕ, p + q = 2194 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨11, 2183, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2195 : ∃ p q : ℕ, p + q = 2195 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨5, 2190, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2196 : ∃ p q : ℕ, p + q = 2196 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨47, 2149, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2197 : ∃ p q : ℕ, p + q = 2197 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨5, 2192, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2198 : ∃ p q : ℕ, p + q = 2198 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨3, 2195, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2199 : ∃ p q : ℕ, p + q = 2199 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨23, 2176, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2200 : ∃ p q : ℕ, p + q = 2200 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨47, 2153, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem block_2051_2075 (n : ℕ) (hlo : 2051 ≤ n) (hhi : n ≤ 2075) :
    ∃ p q : ℕ, p + q = n ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) := by
  interval_cases n
  · exact exists_2051
  · exact exists_2052
  · exact exists_2053
  · exact exists_2054
  · exact exists_2055
  · exact exists_2056
  · exact exists_2057
  · exact exists_2058
  · exact exists_2059
  · exact exists_2060
  · exact exists_2061
  · exact exists_2062
  · exact exists_2063
  · exact exists_2064
  · exact exists_2065
  · exact exists_2066
  · exact exists_2067
  · exact exists_2068
  · exact exists_2069
  · exact exists_2070
  · exact exists_2071
  · exact exists_2072
  · exact exists_2073
  · exact exists_2074
  · exact exists_2075
private theorem block_2076_2100 (n : ℕ) (hlo : 2076 ≤ n) (hhi : n ≤ 2100) :
    ∃ p q : ℕ, p + q = n ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) := by
  interval_cases n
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
  · exact exists_2097
  · exact exists_2098
  · exact exists_2099
  · exact exists_2100
private theorem block_2101_2125 (n : ℕ) (hlo : 2101 ≤ n) (hhi : n ≤ 2125) :
    ∃ p q : ℕ, p + q = n ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) := by
  interval_cases n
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
  · exact exists_2122
  · exact exists_2123
  · exact exists_2124
  · exact exists_2125
private theorem block_2126_2150 (n : ℕ) (hlo : 2126 ≤ n) (hhi : n ≤ 2150) :
    ∃ p q : ℕ, p + q = n ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) := by
  interval_cases n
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
  · exact exists_2147
  · exact exists_2148
  · exact exists_2149
  · exact exists_2150
private theorem block_2151_2175 (n : ℕ) (hlo : 2151 ≤ n) (hhi : n ≤ 2175) :
    ∃ p q : ℕ, p + q = n ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) := by
  interval_cases n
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
  · exact exists_2174
  · exact exists_2175
private theorem block_2176_2200 (n : ℕ) (hlo : 2176 ≤ n) (hhi : n ≤ 2200) :
    ∃ p q : ℕ, p + q = n ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) := by
  interval_cases n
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
  · exact exists_2199
  · exact exists_2200

private theorem of_range (n : ℕ) (hlo : 2051 ≤ n) (hN : n ≤ 2200) :
    ∃ p q : ℕ, p + q = n ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) := by
  rcases Nat.lt_or_ge n 2076 with h2076 | h2076
  · exact block_2051_2075 n hlo (Nat.lt_succ_iff.mp h2076)
  rcases Nat.lt_or_ge n 2101 with h2101 | h2101
  · exact block_2076_2100 n h2076 (Nat.lt_succ_iff.mp h2101)
  rcases Nat.lt_or_ge n 2126 with h2126 | h2126
  · exact block_2101_2125 n h2101 (Nat.lt_succ_iff.mp h2126)
  rcases Nat.lt_or_ge n 2151 with h2151 | h2151
  · exact block_2126_2150 n h2126 (Nat.lt_succ_iff.mp h2151)
  rcases Nat.lt_or_ge n 2176 with h2176 | h2176
  · exact block_2151_2175 n h2151 (Nat.lt_succ_iff.mp h2176)
  exact block_2176_2200 n h2176 hN

def H1 : Prop := ∀ n : ℕ, 2050 < n → n ≤ 2200 → ∃ p q : ℕ, p + q = n ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1)

def H2 : Prop := ∀ n : ℕ, 2200 < n → ∃ p q : ℕ, p + q = n ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1)

theorem H1_holds : H1 := by
  intro n hlo hhi
  have hl : 2051 ≤ n := by omega
  exact of_range n hl hhi

theorem main : H1 → H2 → OMA.R_oeis_a230254_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 2200
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a230254_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
