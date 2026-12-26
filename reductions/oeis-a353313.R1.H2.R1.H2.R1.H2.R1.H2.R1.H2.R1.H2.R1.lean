import OMAReductions.R_oeis_a353313_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a353313.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 2204 (cases in [2055, 2204]). -/

namespace OMA.R_oeis_a353313_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a353313

private lemma step_trans {k1 k2 x y z : ℕ} (h1 : step^[k1] x = y) (h2 : step^[k2] y = z) :
    step^[k1 + k2] x = z := by
  rw [add_comm, Function.iterate_add_apply, h1, h2]

private lemma mk_cycle {n t p y : ℕ} (hp : 0 < p) (h3 : 3 ∣ y)
    (ht : step^[t] n = y) (hper : step^[p] y = y) :
    ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] n ∧ step^[p] (step^[t] n) = step^[t] n :=
  ⟨t, p, hp, ht ▸ h3, by rw [ht, hper]⟩

private theorem exists_2055 (hr : 2055 % 27 = 11) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2055 ∧ step^[p] (step^[t] 2055) = step^[t] 2055 :=
  absurd hr (by decide)
private theorem exists_2056 (hr : 2056 % 27 = 11) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2056 ∧ step^[p] (step^[t] 2056) = step^[t] 2056 :=
  absurd hr (by decide)
private theorem exists_2057 (hr : 2057 % 27 = 11) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2057 ∧ step^[p] (step^[t] 2057) = step^[t] 2057 :=
  absurd hr (by decide)
private theorem exists_2058 (hr : 2058 % 27 = 11) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2058 ∧ step^[p] (step^[t] 2058) = step^[t] 2058 :=
  absurd hr (by decide)
private theorem exists_2059 (hr : 2059 % 27 = 11) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2059 ∧ step^[p] (step^[t] 2059) = step^[t] 2059 :=
  absurd hr (by decide)
private theorem exists_2060 (hr : 2060 % 27 = 11) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2060 ∧ step^[p] (step^[t] 2060) = step^[t] 2060 :=
  absurd hr (by decide)
private theorem exists_2061 (hr : 2061 % 27 = 11) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2061 ∧ step^[p] (step^[t] 2061) = step^[t] 2061 :=
  absurd hr (by decide)
private theorem exists_2062 (hr : 2062 % 27 = 11) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2062 ∧ step^[p] (step^[t] 2062) = step^[t] 2062 :=
  absurd hr (by decide)
private theorem exists_2063 (hr : 2063 % 27 = 11) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2063 ∧ step^[p] (step^[t] 2063) = step^[t] 2063 :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (step_trans (by decide : step^[15] 2063 = 175728) (by decide : step^[15] 175728 = 4790)) (step_trans (by decide : step^[15] 4790 = 655) (by decide : step^[15] 655 = 451))) (step_trans (step_trans (by decide : step^[15] 451 = 311) (by decide : step^[15] 311 = 5341)) (step_trans (by decide : step^[15] 5341 = 18228) (by decide : step^[14] 18228 = 60)))) (by decide : step^[3] 60 = 60)
private theorem exists_2064 (hr : 2064 % 27 = 11) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2064 ∧ step^[p] (step^[t] 2064) = step^[t] 2064 :=
  absurd hr (by decide)
private theorem exists_2065 (hr : 2065 % 27 = 11) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2065 ∧ step^[p] (step^[t] 2065) = step^[t] 2065 :=
  absurd hr (by decide)
private theorem exists_2066 (hr : 2066 % 27 = 11) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2066 ∧ step^[p] (step^[t] 2066) = step^[t] 2066 :=
  absurd hr (by decide)
private theorem exists_2067 (hr : 2067 % 27 = 11) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2067 ∧ step^[p] (step^[t] 2067) = step^[t] 2067 :=
  absurd hr (by decide)
private theorem exists_2068 (hr : 2068 % 27 = 11) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2068 ∧ step^[p] (step^[t] 2068) = step^[t] 2068 :=
  absurd hr (by decide)
private theorem exists_2069 (hr : 2069 % 27 = 11) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2069 ∧ step^[p] (step^[t] 2069) = step^[t] 2069 :=
  absurd hr (by decide)
private theorem exists_2070 (hr : 2070 % 27 = 11) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2070 ∧ step^[p] (step^[t] 2070) = step^[t] 2070 :=
  absurd hr (by decide)
private theorem exists_2071 (hr : 2071 % 27 = 11) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2071 ∧ step^[p] (step^[t] 2071) = step^[t] 2071 :=
  absurd hr (by decide)
private theorem exists_2072 (hr : 2072 % 27 = 11) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2072 ∧ step^[p] (step^[t] 2072) = step^[t] 2072 :=
  absurd hr (by decide)
private theorem exists_2073 (hr : 2073 % 27 = 11) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2073 ∧ step^[p] (step^[t] 2073) = step^[t] 2073 :=
  absurd hr (by decide)
private theorem exists_2074 (hr : 2074 % 27 = 11) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2074 ∧ step^[p] (step^[t] 2074) = step^[t] 2074 :=
  absurd hr (by decide)
private theorem exists_2075 (hr : 2075 % 27 = 11) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2075 ∧ step^[p] (step^[t] 2075) = step^[t] 2075 :=
  absurd hr (by decide)
private theorem exists_2076 (hr : 2076 % 27 = 11) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2076 ∧ step^[p] (step^[t] 2076) = step^[t] 2076 :=
  absurd hr (by decide)
private theorem exists_2077 (hr : 2077 % 27 = 11) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2077 ∧ step^[p] (step^[t] 2077) = step^[t] 2077 :=
  absurd hr (by decide)
private theorem exists_2078 (hr : 2078 % 27 = 11) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2078 ∧ step^[p] (step^[t] 2078) = step^[t] 2078 :=
  absurd hr (by decide)
private theorem exists_2079 (hr : 2079 % 27 = 11) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2079 ∧ step^[p] (step^[t] 2079) = step^[t] 2079 :=
  absurd hr (by decide)
private theorem exists_2080 (hr : 2080 % 27 = 11) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2080 ∧ step^[p] (step^[t] 2080) = step^[t] 2080 :=
  absurd hr (by decide)
private theorem exists_2081 (hr : 2081 % 27 = 11) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2081 ∧ step^[p] (step^[t] 2081) = step^[t] 2081 :=
  absurd hr (by decide)
private theorem exists_2082 (hr : 2082 % 27 = 11) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2082 ∧ step^[p] (step^[t] 2082) = step^[t] 2082 :=
  absurd hr (by decide)
private theorem exists_2083 (hr : 2083 % 27 = 11) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2083 ∧ step^[p] (step^[t] 2083) = step^[t] 2083 :=
  absurd hr (by decide)
private theorem exists_2084 (hr : 2084 % 27 = 11) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2084 ∧ step^[p] (step^[t] 2084) = step^[t] 2084 :=
  absurd hr (by decide)
private theorem exists_2085 (hr : 2085 % 27 = 11) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2085 ∧ step^[p] (step^[t] 2085) = step^[t] 2085 :=
  absurd hr (by decide)
private theorem exists_2086 (hr : 2086 % 27 = 11) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2086 ∧ step^[p] (step^[t] 2086) = step^[t] 2086 :=
  absurd hr (by decide)
private theorem exists_2087 (hr : 2087 % 27 = 11) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2087 ∧ step^[p] (step^[t] 2087) = step^[t] 2087 :=
  absurd hr (by decide)
private theorem exists_2088 (hr : 2088 % 27 = 11) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2088 ∧ step^[p] (step^[t] 2088) = step^[t] 2088 :=
  absurd hr (by decide)
private theorem exists_2089 (hr : 2089 % 27 = 11) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2089 ∧ step^[p] (step^[t] 2089) = step^[t] 2089 :=
  absurd hr (by decide)
private theorem exists_2090 (hr : 2090 % 27 = 11) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2090 ∧ step^[p] (step^[t] 2090) = step^[t] 2090 :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (step_trans (by decide : step^[15] 2090 = 7123) (by decide : step^[15] 7123 = 121319)) (step_trans (by decide : step^[15] 121319 = 2064519) (by decide : step^[15] 2064519 = 18))) (step_trans (by decide : step^[15] 18 = 3685) (by decide : step^[1] 3685 = 6144))) (step_trans (step_trans (step_trans (by decide : step^[15] 6144 = 104960) (by decide : step^[15] 104960 = 1785900)) (step_trans (by decide : step^[15] 1785900 = 48710) (by decide : step^[15] 48710 = 165775))) (step_trans (step_trans (by decide : step^[15] 165775 = 4519) (by decide : step^[15] 4519 = 5)) (by decide : step^[13] 5 = 6144)))
private theorem exists_2091 (hr : 2091 % 27 = 11) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2091 ∧ step^[p] (step^[t] 2091) = step^[t] 2091 :=
  absurd hr (by decide)
private theorem exists_2092 (hr : 2092 % 27 = 11) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2092 ∧ step^[p] (step^[t] 2092) = step^[t] 2092 :=
  absurd hr (by decide)
private theorem exists_2093 (hr : 2093 % 27 = 11) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2093 ∧ step^[p] (step^[t] 2093) = step^[t] 2093 :=
  absurd hr (by decide)
private theorem exists_2094 (hr : 2094 % 27 = 11) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2094 ∧ step^[p] (step^[t] 2094) = step^[t] 2094 :=
  absurd hr (by decide)
private theorem exists_2095 (hr : 2095 % 27 = 11) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2095 ∧ step^[p] (step^[t] 2095) = step^[t] 2095 :=
  absurd hr (by decide)
private theorem exists_2096 (hr : 2096 % 27 = 11) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2096 ∧ step^[p] (step^[t] 2096) = step^[t] 2096 :=
  absurd hr (by decide)
private theorem exists_2097 (hr : 2097 % 27 = 11) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2097 ∧ step^[p] (step^[t] 2097) = step^[t] 2097 :=
  absurd hr (by decide)
private theorem exists_2098 (hr : 2098 % 27 = 11) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2098 ∧ step^[p] (step^[t] 2098) = step^[t] 2098 :=
  absurd hr (by decide)
private theorem exists_2099 (hr : 2099 % 27 = 11) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2099 ∧ step^[p] (step^[t] 2099) = step^[t] 2099 :=
  absurd hr (by decide)
private theorem exists_2100 (hr : 2100 % 27 = 11) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2100 ∧ step^[p] (step^[t] 2100) = step^[t] 2100 :=
  absurd hr (by decide)
private theorem exists_2101 (hr : 2101 % 27 = 11) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2101 ∧ step^[p] (step^[t] 2101) = step^[t] 2101 :=
  absurd hr (by decide)
private theorem exists_2102 (hr : 2102 % 27 = 11) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2102 ∧ step^[p] (step^[t] 2102) = step^[t] 2102 :=
  absurd hr (by decide)
private theorem exists_2103 (hr : 2103 % 27 = 11) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2103 ∧ step^[p] (step^[t] 2103) = step^[t] 2103 :=
  absurd hr (by decide)
private theorem exists_2104 (hr : 2104 % 27 = 11) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2104 ∧ step^[p] (step^[t] 2104) = step^[t] 2104 :=
  absurd hr (by decide)
private theorem exists_2105 (hr : 2105 % 27 = 11) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2105 ∧ step^[p] (step^[t] 2105) = step^[t] 2105 :=
  absurd hr (by decide)
private theorem exists_2106 (hr : 2106 % 27 = 11) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2106 ∧ step^[p] (step^[t] 2106) = step^[t] 2106 :=
  absurd hr (by decide)
private theorem exists_2107 (hr : 2107 % 27 = 11) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2107 ∧ step^[p] (step^[t] 2107) = step^[t] 2107 :=
  absurd hr (by decide)
private theorem exists_2108 (hr : 2108 % 27 = 11) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2108 ∧ step^[p] (step^[t] 2108) = step^[t] 2108 :=
  absurd hr (by decide)
private theorem exists_2109 (hr : 2109 % 27 = 11) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2109 ∧ step^[p] (step^[t] 2109) = step^[t] 2109 :=
  absurd hr (by decide)
private theorem exists_2110 (hr : 2110 % 27 = 11) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2110 ∧ step^[p] (step^[t] 2110) = step^[t] 2110 :=
  absurd hr (by decide)
private theorem exists_2111 (hr : 2111 % 27 = 11) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2111 ∧ step^[p] (step^[t] 2111) = step^[t] 2111 :=
  absurd hr (by decide)
private theorem exists_2112 (hr : 2112 % 27 = 11) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2112 ∧ step^[p] (step^[t] 2112) = step^[t] 2112 :=
  absurd hr (by decide)
private theorem exists_2113 (hr : 2113 % 27 = 11) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2113 ∧ step^[p] (step^[t] 2113) = step^[t] 2113 :=
  absurd hr (by decide)
private theorem exists_2114 (hr : 2114 % 27 = 11) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2114 ∧ step^[p] (step^[t] 2114) = step^[t] 2114 :=
  absurd hr (by decide)
private theorem exists_2115 (hr : 2115 % 27 = 11) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2115 ∧ step^[p] (step^[t] 2115) = step^[t] 2115 :=
  absurd hr (by decide)
private theorem exists_2116 (hr : 2116 % 27 = 11) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2116 ∧ step^[p] (step^[t] 2116) = step^[t] 2116 :=
  absurd hr (by decide)
private theorem exists_2117 (hr : 2117 % 27 = 11) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2117 ∧ step^[p] (step^[t] 2117) = step^[t] 2117 :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (by decide : step^[15] 2117 = 36169) (by decide : step^[15] 36169 = 615519)) (by decide : step^[15] 615519 = 144)) (by decide : step^[6] 144 = 144)
private theorem exists_2118 (hr : 2118 % 27 = 11) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2118 ∧ step^[p] (step^[t] 2118) = step^[t] 2118 :=
  absurd hr (by decide)
private theorem exists_2119 (hr : 2119 % 27 = 11) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2119 ∧ step^[p] (step^[t] 2119) = step^[t] 2119 :=
  absurd hr (by decide)
private theorem exists_2120 (hr : 2120 % 27 = 11) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2120 ∧ step^[p] (step^[t] 2120) = step^[t] 2120 :=
  absurd hr (by decide)
private theorem exists_2121 (hr : 2121 % 27 = 11) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2121 ∧ step^[p] (step^[t] 2121) = step^[t] 2121 :=
  absurd hr (by decide)
private theorem exists_2122 (hr : 2122 % 27 = 11) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2122 ∧ step^[p] (step^[t] 2122) = step^[t] 2122 :=
  absurd hr (by decide)
private theorem exists_2123 (hr : 2123 % 27 = 11) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2123 ∧ step^[p] (step^[t] 2123) = step^[t] 2123 :=
  absurd hr (by decide)
private theorem exists_2124 (hr : 2124 % 27 = 11) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2124 ∧ step^[p] (step^[t] 2124) = step^[t] 2124 :=
  absurd hr (by decide)
private theorem exists_2125 (hr : 2125 % 27 = 11) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2125 ∧ step^[p] (step^[t] 2125) = step^[t] 2125 :=
  absurd hr (by decide)
private theorem exists_2126 (hr : 2126 % 27 = 11) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2126 ∧ step^[p] (step^[t] 2126) = step^[t] 2126 :=
  absurd hr (by decide)
private theorem exists_2127 (hr : 2127 % 27 = 11) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2127 ∧ step^[p] (step^[t] 2127) = step^[t] 2127 :=
  absurd hr (by decide)
private theorem exists_2128 (hr : 2128 % 27 = 11) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2128 ∧ step^[p] (step^[t] 2128) = step^[t] 2128 :=
  absurd hr (by decide)
private theorem exists_2129 (hr : 2129 % 27 = 11) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2129 ∧ step^[p] (step^[t] 2129) = step^[t] 2129 :=
  absurd hr (by decide)
private theorem exists_2130 (hr : 2130 % 27 = 11) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2130 ∧ step^[p] (step^[t] 2130) = step^[t] 2130 :=
  absurd hr (by decide)
private theorem exists_2131 (hr : 2131 % 27 = 11) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2131 ∧ step^[p] (step^[t] 2131) = step^[t] 2131 :=
  absurd hr (by decide)
private theorem exists_2132 (hr : 2132 % 27 = 11) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2132 ∧ step^[p] (step^[t] 2132) = step^[t] 2132 :=
  absurd hr (by decide)
private theorem exists_2133 (hr : 2133 % 27 = 11) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2133 ∧ step^[p] (step^[t] 2133) = step^[t] 2133 :=
  absurd hr (by decide)
private theorem exists_2134 (hr : 2134 % 27 = 11) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2134 ∧ step^[p] (step^[t] 2134) = step^[t] 2134 :=
  absurd hr (by decide)
private theorem exists_2135 (hr : 2135 % 27 = 11) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2135 ∧ step^[p] (step^[t] 2135) = step^[t] 2135 :=
  absurd hr (by decide)
private theorem exists_2136 (hr : 2136 % 27 = 11) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2136 ∧ step^[p] (step^[t] 2136) = step^[t] 2136 :=
  absurd hr (by decide)
private theorem exists_2137 (hr : 2137 % 27 = 11) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2137 ∧ step^[p] (step^[t] 2137) = step^[t] 2137 :=
  absurd hr (by decide)
private theorem exists_2138 (hr : 2138 % 27 = 11) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2138 ∧ step^[p] (step^[t] 2138) = step^[t] 2138 :=
  absurd hr (by decide)
private theorem exists_2139 (hr : 2139 % 27 = 11) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2139 ∧ step^[p] (step^[t] 2139) = step^[t] 2139 :=
  absurd hr (by decide)
private theorem exists_2140 (hr : 2140 % 27 = 11) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2140 ∧ step^[p] (step^[t] 2140) = step^[t] 2140 :=
  absurd hr (by decide)
private theorem exists_2141 (hr : 2141 % 27 = 11) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2141 ∧ step^[p] (step^[t] 2141) = step^[t] 2141 :=
  absurd hr (by decide)
private theorem exists_2142 (hr : 2142 % 27 = 11) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2142 ∧ step^[p] (step^[t] 2142) = step^[t] 2142 :=
  absurd hr (by decide)
private theorem exists_2143 (hr : 2143 % 27 = 11) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2143 ∧ step^[p] (step^[t] 2143) = step^[t] 2143 :=
  absurd hr (by decide)
private theorem exists_2144 (hr : 2144 % 27 = 11) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2144 ∧ step^[p] (step^[t] 2144) = step^[t] 2144 :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (by decide : step^[15] 2144 = 299) (by decide : step^[15] 299 = 1044)) (step_trans (by decide : step^[15] 1044 = 30) (by decide : step^[13] 30 = 6144))) (step_trans (step_trans (step_trans (by decide : step^[15] 6144 = 104960) (by decide : step^[15] 104960 = 1785900)) (step_trans (by decide : step^[15] 1785900 = 48710) (by decide : step^[15] 48710 = 165775))) (step_trans (step_trans (by decide : step^[15] 165775 = 4519) (by decide : step^[15] 4519 = 5)) (by decide : step^[13] 5 = 6144)))
private theorem exists_2145 (hr : 2145 % 27 = 11) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2145 ∧ step^[p] (step^[t] 2145) = step^[t] 2145 :=
  absurd hr (by decide)
private theorem exists_2146 (hr : 2146 % 27 = 11) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2146 ∧ step^[p] (step^[t] 2146) = step^[t] 2146 :=
  absurd hr (by decide)
private theorem exists_2147 (hr : 2147 % 27 = 11) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2147 ∧ step^[p] (step^[t] 2147) = step^[t] 2147 :=
  absurd hr (by decide)
private theorem exists_2148 (hr : 2148 % 27 = 11) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2148 ∧ step^[p] (step^[t] 2148) = step^[t] 2148 :=
  absurd hr (by decide)
private theorem exists_2149 (hr : 2149 % 27 = 11) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2149 ∧ step^[p] (step^[t] 2149) = step^[t] 2149 :=
  absurd hr (by decide)
private theorem exists_2150 (hr : 2150 % 27 = 11) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2150 ∧ step^[p] (step^[t] 2150) = step^[t] 2150 :=
  absurd hr (by decide)
private theorem exists_2151 (hr : 2151 % 27 = 11) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2151 ∧ step^[p] (step^[t] 2151) = step^[t] 2151 :=
  absurd hr (by decide)
private theorem exists_2152 (hr : 2152 % 27 = 11) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2152 ∧ step^[p] (step^[t] 2152) = step^[t] 2152 :=
  absurd hr (by decide)
private theorem exists_2153 (hr : 2153 % 27 = 11) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2153 ∧ step^[p] (step^[t] 2153) = step^[t] 2153 :=
  absurd hr (by decide)
private theorem exists_2154 (hr : 2154 % 27 = 11) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2154 ∧ step^[p] (step^[t] 2154) = step^[t] 2154 :=
  absurd hr (by decide)
private theorem exists_2155 (hr : 2155 % 27 = 11) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2155 ∧ step^[p] (step^[t] 2155) = step^[t] 2155 :=
  absurd hr (by decide)
private theorem exists_2156 (hr : 2156 % 27 = 11) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2156 ∧ step^[p] (step^[t] 2156) = step^[t] 2156 :=
  absurd hr (by decide)
private theorem exists_2157 (hr : 2157 % 27 = 11) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2157 ∧ step^[p] (step^[t] 2157) = step^[t] 2157 :=
  absurd hr (by decide)
private theorem exists_2158 (hr : 2158 % 27 = 11) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2158 ∧ step^[p] (step^[t] 2158) = step^[t] 2158 :=
  absurd hr (by decide)
private theorem exists_2159 (hr : 2159 % 27 = 11) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2159 ∧ step^[p] (step^[t] 2159) = step^[t] 2159 :=
  absurd hr (by decide)
private theorem exists_2160 (hr : 2160 % 27 = 11) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2160 ∧ step^[p] (step^[t] 2160) = step^[t] 2160 :=
  absurd hr (by decide)
private theorem exists_2161 (hr : 2161 % 27 = 11) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2161 ∧ step^[p] (step^[t] 2161) = step^[t] 2161 :=
  absurd hr (by decide)
private theorem exists_2162 (hr : 2162 % 27 = 11) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2162 ∧ step^[p] (step^[t] 2162) = step^[t] 2162 :=
  absurd hr (by decide)
private theorem exists_2163 (hr : 2163 % 27 = 11) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2163 ∧ step^[p] (step^[t] 2163) = step^[t] 2163 :=
  absurd hr (by decide)
private theorem exists_2164 (hr : 2164 % 27 = 11) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2164 ∧ step^[p] (step^[t] 2164) = step^[t] 2164 :=
  absurd hr (by decide)
private theorem exists_2165 (hr : 2165 % 27 = 11) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2165 ∧ step^[p] (step^[t] 2165) = step^[t] 2165 :=
  absurd hr (by decide)
private theorem exists_2166 (hr : 2166 % 27 = 11) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2166 ∧ step^[p] (step^[t] 2166) = step^[t] 2166 :=
  absurd hr (by decide)
private theorem exists_2167 (hr : 2167 % 27 = 11) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2167 ∧ step^[p] (step^[t] 2167) = step^[t] 2167 :=
  absurd hr (by decide)
private theorem exists_2168 (hr : 2168 % 27 = 11) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2168 ∧ step^[p] (step^[t] 2168) = step^[t] 2168 :=
  absurd hr (by decide)
private theorem exists_2169 (hr : 2169 % 27 = 11) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2169 ∧ step^[p] (step^[t] 2169) = step^[t] 2169 :=
  absurd hr (by decide)
private theorem exists_2170 (hr : 2170 % 27 = 11) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2170 ∧ step^[p] (step^[t] 2170) = step^[t] 2170 :=
  absurd hr (by decide)
private theorem exists_2171 (hr : 2171 % 27 = 11) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2171 ∧ step^[p] (step^[t] 2171) = step^[t] 2171 :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (by decide : step^[15] 2171 = 36985) (by decide : step^[15] 36985 = 25185)) (by decide : step^[15] 25185 = 144)) (by decide : step^[6] 144 = 144)
private theorem exists_2172 (hr : 2172 % 27 = 11) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2172 ∧ step^[p] (step^[t] 2172) = step^[t] 2172 :=
  absurd hr (by decide)
private theorem exists_2173 (hr : 2173 % 27 = 11) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2173 ∧ step^[p] (step^[t] 2173) = step^[t] 2173 :=
  absurd hr (by decide)
private theorem exists_2174 (hr : 2174 % 27 = 11) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2174 ∧ step^[p] (step^[t] 2174) = step^[t] 2174 :=
  absurd hr (by decide)
private theorem exists_2175 (hr : 2175 % 27 = 11) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2175 ∧ step^[p] (step^[t] 2175) = step^[t] 2175 :=
  absurd hr (by decide)
private theorem exists_2176 (hr : 2176 % 27 = 11) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2176 ∧ step^[p] (step^[t] 2176) = step^[t] 2176 :=
  absurd hr (by decide)
private theorem exists_2177 (hr : 2177 % 27 = 11) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2177 ∧ step^[p] (step^[t] 2177) = step^[t] 2177 :=
  absurd hr (by decide)
private theorem exists_2178 (hr : 2178 % 27 = 11) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2178 ∧ step^[p] (step^[t] 2178) = step^[t] 2178 :=
  absurd hr (by decide)
private theorem exists_2179 (hr : 2179 % 27 = 11) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2179 ∧ step^[p] (step^[t] 2179) = step^[t] 2179 :=
  absurd hr (by decide)
private theorem exists_2180 (hr : 2180 % 27 = 11) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2180 ∧ step^[p] (step^[t] 2180) = step^[t] 2180 :=
  absurd hr (by decide)
private theorem exists_2181 (hr : 2181 % 27 = 11) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2181 ∧ step^[p] (step^[t] 2181) = step^[t] 2181 :=
  absurd hr (by decide)
private theorem exists_2182 (hr : 2182 % 27 = 11) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2182 ∧ step^[p] (step^[t] 2182) = step^[t] 2182 :=
  absurd hr (by decide)
private theorem exists_2183 (hr : 2183 % 27 = 11) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2183 ∧ step^[p] (step^[t] 2183) = step^[t] 2183 :=
  absurd hr (by decide)
private theorem exists_2184 (hr : 2184 % 27 = 11) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2184 ∧ step^[p] (step^[t] 2184) = step^[t] 2184 :=
  absurd hr (by decide)
private theorem exists_2185 (hr : 2185 % 27 = 11) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2185 ∧ step^[p] (step^[t] 2185) = step^[t] 2185 :=
  absurd hr (by decide)
private theorem exists_2186 (hr : 2186 % 27 = 11) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2186 ∧ step^[p] (step^[t] 2186) = step^[t] 2186 :=
  absurd hr (by decide)
private theorem exists_2187 (hr : 2187 % 27 = 11) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2187 ∧ step^[p] (step^[t] 2187) = step^[t] 2187 :=
  absurd hr (by decide)
private theorem exists_2188 (hr : 2188 % 27 = 11) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2188 ∧ step^[p] (step^[t] 2188) = step^[t] 2188 :=
  absurd hr (by decide)
private theorem exists_2189 (hr : 2189 % 27 = 11) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2189 ∧ step^[p] (step^[t] 2189) = step^[t] 2189 :=
  absurd hr (by decide)
private theorem exists_2190 (hr : 2190 % 27 = 11) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2190 ∧ step^[p] (step^[t] 2190) = step^[t] 2190 :=
  absurd hr (by decide)
private theorem exists_2191 (hr : 2191 % 27 = 11) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2191 ∧ step^[p] (step^[t] 2191) = step^[t] 2191 :=
  absurd hr (by decide)
private theorem exists_2192 (hr : 2192 % 27 = 11) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2192 ∧ step^[p] (step^[t] 2192) = step^[t] 2192 :=
  absurd hr (by decide)
private theorem exists_2193 (hr : 2193 % 27 = 11) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2193 ∧ step^[p] (step^[t] 2193) = step^[t] 2193 :=
  absurd hr (by decide)
private theorem exists_2194 (hr : 2194 % 27 = 11) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2194 ∧ step^[p] (step^[t] 2194) = step^[t] 2194 :=
  absurd hr (by decide)
private theorem exists_2195 (hr : 2195 % 27 = 11) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2195 ∧ step^[p] (step^[t] 2195) = step^[t] 2195 :=
  absurd hr (by decide)
private theorem exists_2196 (hr : 2196 % 27 = 11) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2196 ∧ step^[p] (step^[t] 2196) = step^[t] 2196 :=
  absurd hr (by decide)
private theorem exists_2197 (hr : 2197 % 27 = 11) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2197 ∧ step^[p] (step^[t] 2197) = step^[t] 2197 :=
  absurd hr (by decide)
private theorem exists_2198 (hr : 2198 % 27 = 11) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2198 ∧ step^[p] (step^[t] 2198) = step^[t] 2198 :=
  mk_cycle (by omega) (by decide) (by decide : step^[15] 2198 = 60) (by decide : step^[3] 60 = 60)
private theorem exists_2199 (hr : 2199 % 27 = 11) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2199 ∧ step^[p] (step^[t] 2199) = step^[t] 2199 :=
  absurd hr (by decide)
private theorem exists_2200 (hr : 2200 % 27 = 11) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2200 ∧ step^[p] (step^[t] 2200) = step^[t] 2200 :=
  absurd hr (by decide)
private theorem exists_2201 (hr : 2201 % 27 = 11) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2201 ∧ step^[p] (step^[t] 2201) = step^[t] 2201 :=
  absurd hr (by decide)
private theorem exists_2202 (hr : 2202 % 27 = 11) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2202 ∧ step^[p] (step^[t] 2202) = step^[t] 2202 :=
  absurd hr (by decide)
private theorem exists_2203 (hr : 2203 % 27 = 11) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2203 ∧ step^[p] (step^[t] 2203) = step^[t] 2203 :=
  absurd hr (by decide)
private theorem exists_2204 (hr : 2204 % 27 = 11) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2204 ∧ step^[p] (step^[t] 2204) = step^[t] 2204 :=
  absurd hr (by decide)

private theorem block_2055_2079 (n : ℕ) (hlo : 2055 ≤ n) (hhi : n ≤ 2079) (h0 : n % 27 = 11) :
    ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] n ∧ step^[p] (step^[t] n) = step^[t] n := by
  interval_cases n
  · exact exists_2055 h0
  · exact exists_2056 h0
  · exact exists_2057 h0
  · exact exists_2058 h0
  · exact exists_2059 h0
  · exact exists_2060 h0
  · exact exists_2061 h0
  · exact exists_2062 h0
  · exact exists_2063 h0
  · exact exists_2064 h0
  · exact exists_2065 h0
  · exact exists_2066 h0
  · exact exists_2067 h0
  · exact exists_2068 h0
  · exact exists_2069 h0
  · exact exists_2070 h0
  · exact exists_2071 h0
  · exact exists_2072 h0
  · exact exists_2073 h0
  · exact exists_2074 h0
  · exact exists_2075 h0
  · exact exists_2076 h0
  · exact exists_2077 h0
  · exact exists_2078 h0
  · exact exists_2079 h0
private theorem block_2080_2104 (n : ℕ) (hlo : 2080 ≤ n) (hhi : n ≤ 2104) (h0 : n % 27 = 11) :
    ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] n ∧ step^[p] (step^[t] n) = step^[t] n := by
  interval_cases n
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
  · exact exists_2097 h0
  · exact exists_2098 h0
  · exact exists_2099 h0
  · exact exists_2100 h0
  · exact exists_2101 h0
  · exact exists_2102 h0
  · exact exists_2103 h0
  · exact exists_2104 h0
private theorem block_2105_2129 (n : ℕ) (hlo : 2105 ≤ n) (hhi : n ≤ 2129) (h0 : n % 27 = 11) :
    ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] n ∧ step^[p] (step^[t] n) = step^[t] n := by
  interval_cases n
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
  · exact exists_2122 h0
  · exact exists_2123 h0
  · exact exists_2124 h0
  · exact exists_2125 h0
  · exact exists_2126 h0
  · exact exists_2127 h0
  · exact exists_2128 h0
  · exact exists_2129 h0
private theorem block_2130_2154 (n : ℕ) (hlo : 2130 ≤ n) (hhi : n ≤ 2154) (h0 : n % 27 = 11) :
    ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] n ∧ step^[p] (step^[t] n) = step^[t] n := by
  interval_cases n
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
  · exact exists_2147 h0
  · exact exists_2148 h0
  · exact exists_2149 h0
  · exact exists_2150 h0
  · exact exists_2151 h0
  · exact exists_2152 h0
  · exact exists_2153 h0
  · exact exists_2154 h0
private theorem block_2155_2179 (n : ℕ) (hlo : 2155 ≤ n) (hhi : n ≤ 2179) (h0 : n % 27 = 11) :
    ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] n ∧ step^[p] (step^[t] n) = step^[t] n := by
  interval_cases n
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
  · exact exists_2172 h0
  · exact exists_2173 h0
  · exact exists_2174 h0
  · exact exists_2175 h0
  · exact exists_2176 h0
  · exact exists_2177 h0
  · exact exists_2178 h0
  · exact exists_2179 h0
private theorem block_2180_2204 (n : ℕ) (hlo : 2180 ≤ n) (hhi : n ≤ 2204) (h0 : n % 27 = 11) :
    ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] n ∧ step^[p] (step^[t] n) = step^[t] n := by
  interval_cases n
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
  · exact exists_2197 h0
  · exact exists_2198 h0
  · exact exists_2199 h0
  · exact exists_2200 h0
  · exact exists_2201 h0
  · exact exists_2202 h0
  · exact exists_2203 h0
  · exact exists_2204 h0

private theorem of_range (n : ℕ) (hlo : 2055 ≤ n) (hN : n ≤ 2204) (h0 : n % 27 = 11) :
    ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] n ∧ step^[p] (step^[t] n) = step^[t] n := by
  rcases Nat.lt_or_ge n 2080 with h2080 | h2080
  · exact block_2055_2079 n hlo (Nat.lt_succ_iff.mp h2080) h0
  rcases Nat.lt_or_ge n 2105 with h2105 | h2105
  · exact block_2080_2104 n h2080 (Nat.lt_succ_iff.mp h2105) h0
  rcases Nat.lt_or_ge n 2130 with h2130 | h2130
  · exact block_2105_2129 n h2105 (Nat.lt_succ_iff.mp h2130) h0
  rcases Nat.lt_or_ge n 2155 with h2155 | h2155
  · exact block_2130_2154 n h2130 (Nat.lt_succ_iff.mp h2155) h0
  rcases Nat.lt_or_ge n 2180 with h2180 | h2180
  · exact block_2155_2179 n h2155 (Nat.lt_succ_iff.mp h2180) h0
  exact block_2180_2204 n h2180 hN h0

def H1 : Prop := ∀ n : ℕ, 2054 < n → n ≤ 2204 → n % 27 = 11 → ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] n ∧ step^[p] (step^[t] n) = step^[t] n

def H2 : Prop := ∀ n : ℕ, 2204 < n → n % 27 = 11 → ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] n ∧ step^[p] (step^[t] n) = step^[t] n

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 2055 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a353313_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 2204
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a353313_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
