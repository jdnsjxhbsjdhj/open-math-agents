import OMAReductions.R_oeis_a353313_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a353313.R1.H4.R1.H1.R1.H2.R1.H2.R1.H2.R1 at n = 2200 (cases in [2051, 2200]). -/

namespace OMA.R_oeis_a353313_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a353313

private lemma step_trans {k1 k2 x y z : ℕ} (h1 : step^[k1] x = y) (h2 : step^[k2] y = z) :
    step^[k1 + k2] x = z := by
  rw [add_comm, Function.iterate_add_apply, h1, h2]

private lemma mk_cycle {n t p y : ℕ} (hp : 0 < p) (h3 : 3 ∣ y)
    (ht : step^[t] n = y) (hper : step^[p] y = y) :
    ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] n ∧ step^[p] (step^[t] n) = step^[t] n :=
  ⟨t, p, hp, ht ▸ h3, by rw [ht, hper]⟩

private theorem exists_2051 (hr : 2051 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2051 ∧ step^[p] (step^[t] 2051) = step^[t] 2051 :=
  absurd hr (by decide)
private theorem exists_2052 (hr : 2052 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2052 ∧ step^[p] (step^[t] 2052) = step^[t] 2052 :=
  absurd hr (by decide)
private theorem exists_2053 (hr : 2053 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2053 ∧ step^[p] (step^[t] 2053) = step^[t] 2053 :=
  absurd hr (by decide)
private theorem exists_2054 (hr : 2054 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2054 ∧ step^[p] (step^[t] 2054) = step^[t] 2054 :=
  absurd hr (by decide)
private theorem exists_2055 (hr : 2055 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2055 ∧ step^[p] (step^[t] 2055) = step^[t] 2055 :=
  absurd hr (by decide)
private theorem exists_2056 (hr : 2056 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2056 ∧ step^[p] (step^[t] 2056) = step^[t] 2056 :=
  absurd hr (by decide)
private theorem exists_2057 (hr : 2057 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2057 ∧ step^[p] (step^[t] 2057) = step^[t] 2057 :=
  absurd hr (by decide)
private theorem exists_2058 (hr : 2058 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2058 ∧ step^[p] (step^[t] 2058) = step^[t] 2058 :=
  absurd hr (by decide)
private theorem exists_2059 (hr : 2059 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2059 ∧ step^[p] (step^[t] 2059) = step^[t] 2059 :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 2059 = 35103) (by decide : step^[15] 35103 = 4780)) (step_trans (by decide : step^[15] 4780 = 665) (by decide : step^[15] 665 = 465))) (step_trans (step_trans (by decide : step^[15] 465 = 70) (by decide : step^[15] 70 = 31144)) (step_trans (by decide : step^[15] 31144 = 4249) (by decide : step^[15] 4249 = 580)))) (by decide : step^[5] 580 = 60)) (by decide : step^[3] 60 = 60)
private theorem exists_2060 (hr : 2060 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2060 ∧ step^[p] (step^[t] 2060) = step^[t] 2060 :=
  absurd hr (by decide)
private theorem exists_2061 (hr : 2061 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2061 ∧ step^[p] (step^[t] 2061) = step^[t] 2061 :=
  absurd hr (by decide)
private theorem exists_2062 (hr : 2062 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2062 ∧ step^[p] (step^[t] 2062) = step^[t] 2062 :=
  absurd hr (by decide)
private theorem exists_2063 (hr : 2063 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2063 ∧ step^[p] (step^[t] 2063) = step^[t] 2063 :=
  absurd hr (by decide)
private theorem exists_2064 (hr : 2064 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2064 ∧ step^[p] (step^[t] 2064) = step^[t] 2064 :=
  absurd hr (by decide)
private theorem exists_2065 (hr : 2065 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2065 ∧ step^[p] (step^[t] 2065) = step^[t] 2065 :=
  absurd hr (by decide)
private theorem exists_2066 (hr : 2066 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2066 ∧ step^[p] (step^[t] 2066) = step^[t] 2066 :=
  absurd hr (by decide)
private theorem exists_2067 (hr : 2067 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2067 ∧ step^[p] (step^[t] 2067) = step^[t] 2067 :=
  absurd hr (by decide)
private theorem exists_2068 (hr : 2068 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2068 ∧ step^[p] (step^[t] 2068) = step^[t] 2068 :=
  absurd hr (by decide)
private theorem exists_2069 (hr : 2069 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2069 ∧ step^[p] (step^[t] 2069) = step^[t] 2069 :=
  absurd hr (by decide)
private theorem exists_2070 (hr : 2070 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2070 ∧ step^[p] (step^[t] 2070) = step^[t] 2070 :=
  absurd hr (by decide)
private theorem exists_2071 (hr : 2071 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2071 ∧ step^[p] (step^[t] 2071) = step^[t] 2071 :=
  absurd hr (by decide)
private theorem exists_2072 (hr : 2072 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2072 ∧ step^[p] (step^[t] 2072) = step^[t] 2072 :=
  absurd hr (by decide)
private theorem exists_2073 (hr : 2073 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2073 ∧ step^[p] (step^[t] 2073) = step^[t] 2073 :=
  absurd hr (by decide)
private theorem exists_2074 (hr : 2074 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2074 ∧ step^[p] (step^[t] 2074) = step^[t] 2074 :=
  absurd hr (by decide)
private theorem exists_2075 (hr : 2075 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2075 ∧ step^[p] (step^[t] 2075) = step^[t] 2075 :=
  absurd hr (by decide)
private theorem exists_2076 (hr : 2076 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2076 ∧ step^[p] (step^[t] 2076) = step^[t] 2076 :=
  absurd hr (by decide)
private theorem exists_2077 (hr : 2077 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2077 ∧ step^[p] (step^[t] 2077) = step^[t] 2077 :=
  absurd hr (by decide)
private theorem exists_2078 (hr : 2078 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2078 ∧ step^[p] (step^[t] 2078) = step^[t] 2078 :=
  absurd hr (by decide)
private theorem exists_2079 (hr : 2079 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2079 ∧ step^[p] (step^[t] 2079) = step^[t] 2079 :=
  absurd hr (by decide)
private theorem exists_2080 (hr : 2080 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2080 ∧ step^[p] (step^[t] 2080) = step^[t] 2080 :=
  absurd hr (by decide)
private theorem exists_2081 (hr : 2081 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2081 ∧ step^[p] (step^[t] 2081) = step^[t] 2081 :=
  absurd hr (by decide)
private theorem exists_2082 (hr : 2082 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2082 ∧ step^[p] (step^[t] 2082) = step^[t] 2082 :=
  absurd hr (by decide)
private theorem exists_2083 (hr : 2083 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2083 ∧ step^[p] (step^[t] 2083) = step^[t] 2083 :=
  absurd hr (by decide)
private theorem exists_2084 (hr : 2084 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2084 ∧ step^[p] (step^[t] 2084) = step^[t] 2084 :=
  absurd hr (by decide)
private theorem exists_2085 (hr : 2085 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2085 ∧ step^[p] (step^[t] 2085) = step^[t] 2085 :=
  absurd hr (by decide)
private theorem exists_2086 (hr : 2086 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2086 ∧ step^[p] (step^[t] 2086) = step^[t] 2086 :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (step_trans (by decide : step^[15] 2086 = 35590) (by decide : step^[15] 35590 = 121309)) (step_trans (by decide : step^[15] 121309 = 82565) (by decide : step^[15] 82565 = 18))) (step_trans (by decide : step^[15] 18 = 3685) (by decide : step^[1] 3685 = 6144))) (step_trans (step_trans (step_trans (by decide : step^[15] 6144 = 104960) (by decide : step^[15] 104960 = 1785900)) (step_trans (by decide : step^[15] 1785900 = 48710) (by decide : step^[15] 48710 = 165775))) (step_trans (step_trans (by decide : step^[15] 165775 = 4519) (by decide : step^[15] 4519 = 5)) (by decide : step^[13] 5 = 6144)))
private theorem exists_2087 (hr : 2087 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2087 ∧ step^[p] (step^[t] 2087) = step^[t] 2087 :=
  absurd hr (by decide)
private theorem exists_2088 (hr : 2088 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2088 ∧ step^[p] (step^[t] 2088) = step^[t] 2088 :=
  absurd hr (by decide)
private theorem exists_2089 (hr : 2089 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2089 ∧ step^[p] (step^[t] 2089) = step^[t] 2089 :=
  absurd hr (by decide)
private theorem exists_2090 (hr : 2090 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2090 ∧ step^[p] (step^[t] 2090) = step^[t] 2090 :=
  absurd hr (by decide)
private theorem exists_2091 (hr : 2091 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2091 ∧ step^[p] (step^[t] 2091) = step^[t] 2091 :=
  absurd hr (by decide)
private theorem exists_2092 (hr : 2092 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2092 ∧ step^[p] (step^[t] 2092) = step^[t] 2092 :=
  absurd hr (by decide)
private theorem exists_2093 (hr : 2093 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2093 ∧ step^[p] (step^[t] 2093) = step^[t] 2093 :=
  absurd hr (by decide)
private theorem exists_2094 (hr : 2094 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2094 ∧ step^[p] (step^[t] 2094) = step^[t] 2094 :=
  absurd hr (by decide)
private theorem exists_2095 (hr : 2095 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2095 ∧ step^[p] (step^[t] 2095) = step^[t] 2095 :=
  absurd hr (by decide)
private theorem exists_2096 (hr : 2096 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2096 ∧ step^[p] (step^[t] 2096) = step^[t] 2096 :=
  absurd hr (by decide)
private theorem exists_2097 (hr : 2097 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2097 ∧ step^[p] (step^[t] 2097) = step^[t] 2097 :=
  absurd hr (by decide)
private theorem exists_2098 (hr : 2098 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2098 ∧ step^[p] (step^[t] 2098) = step^[t] 2098 :=
  absurd hr (by decide)
private theorem exists_2099 (hr : 2099 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2099 ∧ step^[p] (step^[t] 2099) = step^[t] 2099 :=
  absurd hr (by decide)
private theorem exists_2100 (hr : 2100 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2100 ∧ step^[p] (step^[t] 2100) = step^[t] 2100 :=
  absurd hr (by decide)
private theorem exists_2101 (hr : 2101 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2101 ∧ step^[p] (step^[t] 2101) = step^[t] 2101 :=
  absurd hr (by decide)
private theorem exists_2102 (hr : 2102 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2102 ∧ step^[p] (step^[t] 2102) = step^[t] 2102 :=
  absurd hr (by decide)
private theorem exists_2103 (hr : 2103 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2103 ∧ step^[p] (step^[t] 2103) = step^[t] 2103 :=
  absurd hr (by decide)
private theorem exists_2104 (hr : 2104 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2104 ∧ step^[p] (step^[t] 2104) = step^[t] 2104 :=
  absurd hr (by decide)
private theorem exists_2105 (hr : 2105 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2105 ∧ step^[p] (step^[t] 2105) = step^[t] 2105 :=
  absurd hr (by decide)
private theorem exists_2106 (hr : 2106 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2106 ∧ step^[p] (step^[t] 2106) = step^[t] 2106 :=
  absurd hr (by decide)
private theorem exists_2107 (hr : 2107 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2107 ∧ step^[p] (step^[t] 2107) = step^[t] 2107 :=
  absurd hr (by decide)
private theorem exists_2108 (hr : 2108 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2108 ∧ step^[p] (step^[t] 2108) = step^[t] 2108 :=
  absurd hr (by decide)
private theorem exists_2109 (hr : 2109 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2109 ∧ step^[p] (step^[t] 2109) = step^[t] 2109 :=
  absurd hr (by decide)
private theorem exists_2110 (hr : 2110 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2110 ∧ step^[p] (step^[t] 2110) = step^[t] 2110 :=
  absurd hr (by decide)
private theorem exists_2111 (hr : 2111 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2111 ∧ step^[p] (step^[t] 2111) = step^[t] 2111 :=
  absurd hr (by decide)
private theorem exists_2112 (hr : 2112 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2112 ∧ step^[p] (step^[t] 2112) = step^[t] 2112 :=
  absurd hr (by decide)
private theorem exists_2113 (hr : 2113 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2113 ∧ step^[p] (step^[t] 2113) = step^[t] 2113 :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (by decide : step^[15] 2113 = 7210) (by decide : step^[15] 7210 = 999)) (step_trans (by decide : step^[15] 999 = 35) (by decide : step^[1] 35 = 60))) (by decide : step^[3] 60 = 60)
private theorem exists_2114 (hr : 2114 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2114 ∧ step^[p] (step^[t] 2114) = step^[t] 2114 :=
  absurd hr (by decide)
private theorem exists_2115 (hr : 2115 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2115 ∧ step^[p] (step^[t] 2115) = step^[t] 2115 :=
  absurd hr (by decide)
private theorem exists_2116 (hr : 2116 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2116 ∧ step^[p] (step^[t] 2116) = step^[t] 2116 :=
  absurd hr (by decide)
private theorem exists_2117 (hr : 2117 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2117 ∧ step^[p] (step^[t] 2117) = step^[t] 2117 :=
  absurd hr (by decide)
private theorem exists_2118 (hr : 2118 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2118 ∧ step^[p] (step^[t] 2118) = step^[t] 2118 :=
  absurd hr (by decide)
private theorem exists_2119 (hr : 2119 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2119 ∧ step^[p] (step^[t] 2119) = step^[t] 2119 :=
  absurd hr (by decide)
private theorem exists_2120 (hr : 2120 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2120 ∧ step^[p] (step^[t] 2120) = step^[t] 2120 :=
  absurd hr (by decide)
private theorem exists_2121 (hr : 2121 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2121 ∧ step^[p] (step^[t] 2121) = step^[t] 2121 :=
  absurd hr (by decide)
private theorem exists_2122 (hr : 2122 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2122 ∧ step^[p] (step^[t] 2122) = step^[t] 2122 :=
  absurd hr (by decide)
private theorem exists_2123 (hr : 2123 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2123 ∧ step^[p] (step^[t] 2123) = step^[t] 2123 :=
  absurd hr (by decide)
private theorem exists_2124 (hr : 2124 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2124 ∧ step^[p] (step^[t] 2124) = step^[t] 2124 :=
  absurd hr (by decide)
private theorem exists_2125 (hr : 2125 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2125 ∧ step^[p] (step^[t] 2125) = step^[t] 2125 :=
  absurd hr (by decide)
private theorem exists_2126 (hr : 2126 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2126 ∧ step^[p] (step^[t] 2126) = step^[t] 2126 :=
  absurd hr (by decide)
private theorem exists_2127 (hr : 2127 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2127 ∧ step^[p] (step^[t] 2127) = step^[t] 2127 :=
  absurd hr (by decide)
private theorem exists_2128 (hr : 2128 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2128 ∧ step^[p] (step^[t] 2128) = step^[t] 2128 :=
  absurd hr (by decide)
private theorem exists_2129 (hr : 2129 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2129 ∧ step^[p] (step^[t] 2129) = step^[t] 2129 :=
  absurd hr (by decide)
private theorem exists_2130 (hr : 2130 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2130 ∧ step^[p] (step^[t] 2130) = step^[t] 2130 :=
  absurd hr (by decide)
private theorem exists_2131 (hr : 2131 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2131 ∧ step^[p] (step^[t] 2131) = step^[t] 2131 :=
  absurd hr (by decide)
private theorem exists_2132 (hr : 2132 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2132 ∧ step^[p] (step^[t] 2132) = step^[t] 2132 :=
  absurd hr (by decide)
private theorem exists_2133 (hr : 2133 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2133 ∧ step^[p] (step^[t] 2133) = step^[t] 2133 :=
  absurd hr (by decide)
private theorem exists_2134 (hr : 2134 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2134 ∧ step^[p] (step^[t] 2134) = step^[t] 2134 :=
  absurd hr (by decide)
private theorem exists_2135 (hr : 2135 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2135 ∧ step^[p] (step^[t] 2135) = step^[t] 2135 :=
  absurd hr (by decide)
private theorem exists_2136 (hr : 2136 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2136 ∧ step^[p] (step^[t] 2136) = step^[t] 2136 :=
  absurd hr (by decide)
private theorem exists_2137 (hr : 2137 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2137 ∧ step^[p] (step^[t] 2137) = step^[t] 2137 :=
  absurd hr (by decide)
private theorem exists_2138 (hr : 2138 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2138 ∧ step^[p] (step^[t] 2138) = step^[t] 2138 :=
  absurd hr (by decide)
private theorem exists_2139 (hr : 2139 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2139 ∧ step^[p] (step^[t] 2139) = step^[t] 2139 :=
  absurd hr (by decide)
private theorem exists_2140 (hr : 2140 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2140 ∧ step^[p] (step^[t] 2140) = step^[t] 2140 :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 2140 = 182335) (by decide : step^[15] 182335 = 3102669)) (step_trans (by decide : step^[15] 3102669 = 2111645) (by decide : step^[15] 2111645 = 35928825))) (step_trans (step_trans (by decide : step^[15] 35928825 = 122262820) (by decide : step^[15] 122262820 = 2080250598)) (step_trans (by decide : step^[15] 2080250598 = 7078918225) (by decide : step^[15] 7078918225 = 602224100794)))) (step_trans (step_trans (step_trans (by decide : step^[15] 602224100794 = 10246590096294) (by decide : step^[15] 10246590096294 = 278946281860)) (step_trans (by decide : step^[15] 278946281860 = 37969230475) (by decide : step^[15] 37969230475 = 25841220275))) (step_trans (step_trans (by decide : step^[15] 25841220275 = 2198387539060) (by decide : step^[15] 2198387539060 = 37404640491534)) (step_trans (by decide : step^[15] 37404640491534 = 5091393961975) (by decide : step^[15] 5091393961975 = 433139647500520))))) (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 433139647500520 = 1473937830289935) (by decide : step^[15] 1473937830289935 = 40125492830715)) (step_trans (by decide : step^[15] 40125492830715 = 17067960120805725) (by decide : step^[15] 17067960120805725 = 1452020858232821340))) (step_trans (step_trans (by decide : step^[15] 1452020858232821340 = 197644199571157569) (by decide : step^[15] 197644199571157569 = 3362833030482889409)) (step_trans (by decide : step^[15] 3362833030482889409 = 286085956872093697728) (by decide : step^[15] 286085956872093697728 = 194705295154469954960)))) (step_trans (step_trans (step_trans (by decide : step^[15] 194705295154469954960 = 662565761278148451985) (by decide : step^[15] 662565761278148451985 = 90186224811156953998)) (step_trans (by decide : step^[15] 90186224811156953998 = 306896146051909956951) (by decide : step^[15] 306896146051909956951 = 5221709005933663054345))) (step_trans (step_trans (by decide : step^[15] 5221709005933663054345 = 3553807409238273567815) (by decide : step^[15] 3553807409238273567815 = 96746464328864952045)) (step_trans (by decide : step^[15] 96746464328864952045 = 526752143957206944) (by decide : step^[15] 526752143957206944 = 1792493290893898519)))))) (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 1792493290893898519 = 30498520364453069225) (by decide : step^[15] 30498520364453069225 = 4151356098887699340)) (step_trans (by decide : step^[15] 4151356098887699340 = 2825343205806560034) (by decide : step^[15] 2825343205806560034 = 240360138965677733575))) (step_trans (step_trans (by decide : step^[15] 240360138965677733575 = 4089626795418453504825) (by decide : step^[15] 4089626795418453504825 = 69583281977519846996309)) (step_trans (by decide : step^[15] 69583281977519846996309 = 47357212508361595473685) (by decide : step^[15] 47357212508361595473685 = 51568836946476127365)))) (step_trans (step_trans (step_trans (by decide : step^[15] 51568836946476127365 = 7019376783269010410) (by decide : step^[15] 7019376783269010410 = 597158736542715673499)) (step_trans (by decide : step^[15] 597158736542715673499 = 2032081010264390782200) (by decide : step^[15] 2032081010264390782200 = 6915000952986590279169))) (step_trans (step_trans (by decide : step^[15] 6915000952986590279169 = 941246691215012693244) (by decide : step^[15] 941246691215012693244 = 204990938337457669)) (step_trans (by decide : step^[15] 204990938337457669 = 1116107105413254) (by decide : step^[15] 1116107105413254 = 759603742034310))))) (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 759603742034310 = 20678941729304) (by decide : step^[15] 20678941729304 = 562949610944)) (step_trans (by decide : step^[15] 562949610944 = 47891755748409) (by decide : step^[15] 47891755748409 = 4074290529852210))) (step_trans (step_trans (by decide : step^[15] 4074290529852210 = 69322341861279294) (by decide : step^[15] 69322341861279294 = 75487393679706)) (step_trans (by decide : step^[15] 75487393679706 = 411003613811) (by decide : step^[15] 411003613811 = 34965269185228)))) (step_trans (step_trans (step_trans (by decide : step^[15] 34965269185228 = 594919367180810) (by decide : step^[15] 594919367180810 = 404892124893218)) (step_trans (by decide : step^[15] 404892124893218 = 275562776813624) (by decide : step^[15] 275562776813624 = 187543395627348))) (step_trans (step_trans (by decide : step^[15] 187543395627348 = 127638883778644) (by decide : step^[15] 127638883778644 = 434344397939465)) (step_trans (by decide : step^[15] 434344397939465 = 59121499792670) (by decide : step^[15] 59121499792670 = 1609483973700))))))) (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 1609483973700 = 219077549695) (by decide : step^[15] 219077549695 = 29820099850)) (step_trans (by decide : step^[15] 29820099850 = 507376472360) (by decide : step^[15] 507376472360 = 69062380335))) (step_trans (step_trans (by decide : step^[15] 69062380335 = 235013478294) (by decide : step^[15] 235013478294 = 3998655610310)) (step_trans (by decide : step^[15] 3998655610310 = 68035445477594) (by decide : step^[15] 68035445477594 = 1852151239800)))) (step_trans (step_trans (step_trans (by decide : step^[15] 1852151239800 = 10084344103) (by decide : step^[15] 10084344103 = 1372647040)) (step_trans (by decide : step^[15] 1372647040 = 4671002575) (by decide : step^[15] 4671002575 = 79475146769))) (step_trans (step_trans (by decide : step^[15] 79475146769 = 270447247394) (by decide : step^[15] 270447247394 = 4601546306678)) (step_trans (by decide : step^[15] 4601546306678 = 391466887087669) (by decide : step^[15] 391466887087669 = 6660644638674519))))) (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 6660644638674519 = 181324912899803) (by decide : step^[15] 181324912899803 = 3085167223080425)) (step_trans (by decide : step^[15] 3085167223080425 = 6561603037711949434) (by decide : step^[15] 6561603037711949434 = 22328583865361924869))) (step_trans (step_trans (by decide : step^[15] 22328583865361924869 = 1899557374040537090960) (by decide : step^[15] 1899557374040537090960 = 6464034152867748055309)) (step_trans (by decide : step^[15] 6464034152867748055309 = 109982825737352507237423) (by decide : step^[15] 109982825737352507237423 = 1871311578978337999003159)))) (step_trans (step_trans (step_trans (by decide : step^[15] 1871311578978337999003159 = 254716643413471590853794) (by decide : step^[15] 254716643413471590853794 = 34671173502409396122409)) (step_trans (by decide : step^[15] 34671173502409396122409 = 4719323621436347158820) (by decide : step^[15] 4719323621436347158820 = 128475694324562359294))) (step_trans (step_trans (by decide : step^[15] 128475694324562359294 = 87438398784541867210) (by decide : step^[15] 87438398784541867210 = 2380364199531829684)) (step_trans (by decide : step^[15] 2380364199531829684 = 8100179385110316869) (by decide : step^[15] 8100179385110316869 = 1102569196493056070)))))) (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 1102569196493056070 = 3751950343500902449) (by decide : step^[15] 3751950343500902449 = 2553514359891732569)) (step_trans (by decide : step^[15] 2553514359891732569 = 1737878966726713115) (by decide : step^[15] 1737878966726713115 = 1182771223232581955))) (step_trans (step_trans (by decide : step^[15] 1182771223232581955 = 20124355511678839345) (by decide : step^[15] 20124355511678839345 = 342407455309555399433)) (step_trans (by decide : step^[15] 342407455309555399433 = 233036760622769173125) (by decide : step^[15] 233036760622769173125 = 31720180714206736544)))) (step_trans (step_trans (step_trans (by decide : step^[15] 31720180714206736544 = 21588222000963220544) (by decide : step^[15] 21588222000963220544 = 367314528692248912560)) (step_trans (by decide : step^[15] 367314528692248912560 = 49997619250863404269) (by decide : step^[15] 49997619250863404269 = 850688488845723462419))) (step_trans (step_trans (by decide : step^[15] 850688488845723462419 = 578964291418434741259) (by decide : step^[15] 578964291418434741259 = 394033368421939857175)) (step_trans (by decide : step^[15] 394033368421939857175 = 53634497923716509110) (by decide : step^[15] 53634497923716509110 = 36502738068223177894))))) (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 36502738068223177894 = 124215750874785086999) (by decide : step^[15] 124215750874785086999 = 2113478821307736393225)) (step_trans (by decide : step^[15] 2113478821307736393225 = 287679634613749510200) (by decide : step^[15] 287679634613749510200 = 1566319403575420803))) (step_trans (step_trans (by decide : step^[15] 1566319403575420803 = 133251333407670172044) (by decide : step^[15] 133251333407670172044 = 18137723699920544825)) (step_trans (by decide : step^[15] 18137723699920544825 = 12344229982606798595) (by decide : step^[15] 12344229982606798595 = 8401275506482446195)))) (step_trans (step_trans (step_trans (by decide : step^[15] 8401275506482446195 = 28588834716815935544) (by decide : step^[15] 28588834716815935544 = 19457080531040142680)) (step_trans (by decide : step^[15] 19457080531040142680 = 2648432414551699225) (by decide : step^[15] 2648432414551699225 = 72099143992936723))) (step_trans (step_trans (by decide : step^[15] 72099143992936723 = 245347329610548998) (by decide : step^[15] 245347329610548998 = 166979269970041478)) (step_trans (by decide : step^[15] 166979269970041478 = 568216426972865035) (by decide : step^[15] 568216426972865035 = 15468742099051553)))))))) (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 15468742099051553 = 52638829759315598) (by decide : step^[15] 52638829759315598 = 179125515228552419)) (step_trans (by decide : step^[15] 179125515228552419 = 121909815824566451) (by decide : step^[15] 121909815824566451 = 2074244305091986825))) (step_trans (step_trans (by decide : step^[15] 2074244305091986825 = 176461977573570010150) (by decide : step^[15] 176461977573570010150 = 600485284259593650745)) (step_trans (by decide : step^[15] 600485284259593650745 = 408680194533116302569) (by decide : step^[15] 408680194533116302569 = 278140873359724464909)))) (step_trans (step_trans (step_trans (by decide : step^[15] 278140873359724464909 = 37859600963384308350) (by decide : step^[15] 37859600963384308350 = 25766608262082253840)) (step_trans (by decide : step^[15] 25766608262082253840 = 87681603138621293673) (by decide : step^[15] 87681603138621293673 = 11934925157025529154))) (step_trans (step_trans (by decide : step^[15] 11934925157025529154 = 203067737993175078294) (by decide : step^[15] 203067737993175078294 = 27640898067561527559)) (step_trans (by decide : step^[15] 27640898067561527559 = 752477231028204575) (by decide : step^[15] 752477231028204575 = 512123359588281725))))) (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 512123359588281725 = 1742712766721295934) (by decide : step^[15] 1742712766721295934 = 9488488210293735)) (step_trans (by decide : step^[15] 9488488210293735 = 6457705641178853) (by decide : step^[15] 6457705641178853 = 21975029753882084))) (step_trans (step_trans (by decide : step^[15] 21975029753882084 = 373895900120223200) (by decide : step^[15] 373895900120223200 = 159042041913521475598)) (step_trans (by decide : step^[15] 159042041913521475598 = 108241341348280615450) (by decide : step^[15] 108241341348280615450 = 1841680953650864984544)))) (step_trans (step_trans (step_trans (by decide : step^[15] 1841680953650864984544 = 6267085556759385354335) (by decide : step^[15] 6267085556759385354335 = 853054624860672281200)) (step_trans (by decide : step^[15] 853054624860672281200 = 72571830479013164087419) (by decide : step^[15] 72571830479013164087419 = 1234779210049958736475945))) (step_trans (step_trans (by decide : step^[15] 1234779210049958736475945 = 168073996481322630161298) (by decide : step^[15] 168073996481322630161298 = 2859708446587458386498044)) (step_trans (by decide : step^[15] 2859708446587458386498044 = 389253903432584074949335) (by decide : step^[15] 389253903432584074949335 = 52983933211203178847390)))))) (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 52983933211203178847390 = 1442398986252140440890) (by decide : step^[15] 1442398986252140440890 = 196334502692345263669)) (step_trans (by decide : step^[15] 196334502692345263669 = 5344878541215534303) (by decide : step^[15] 5344878541215534303 = 3637634525337571215))) (step_trans (step_trans (by decide : step^[15] 3637634525337571215 = 2475712934894603403) (by decide : step^[15] 2475712934894603403 = 67397144966735419)) (step_trans (by decide : step^[15] 67397144966735419 = 1834774575696325) (by decide : step^[15] 1834774575696325 = 49948669862559)))) (step_trans (step_trans (step_trans (by decide : step^[15] 49948669862559 = 1359769016919) (by decide : step^[15] 1359769016919 = 7403487560)) (step_trans (by decide : step^[15] 7403487560 = 201547576) (by decide : step^[15] 201547576 = 137169898))) (step_trans (step_trans (by decide : step^[15] 137169898 = 466777665) (by decide : step^[15] 466777665 = 63536220)) (step_trans (by decide : step^[15] 63536220 = 69194) (by decide : step^[15] 69194 = 9435))))) (by decide : step^[9] 9435 = 60)))) (by decide : step^[3] 60 = 60)
private theorem exists_2141 (hr : 2141 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2141 ∧ step^[p] (step^[t] 2141) = step^[t] 2141 :=
  absurd hr (by decide)
private theorem exists_2142 (hr : 2142 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2142 ∧ step^[p] (step^[t] 2142) = step^[t] 2142 :=
  absurd hr (by decide)
private theorem exists_2143 (hr : 2143 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2143 ∧ step^[p] (step^[t] 2143) = step^[t] 2143 :=
  absurd hr (by decide)
private theorem exists_2144 (hr : 2144 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2144 ∧ step^[p] (step^[t] 2144) = step^[t] 2144 :=
  absurd hr (by decide)
private theorem exists_2145 (hr : 2145 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2145 ∧ step^[p] (step^[t] 2145) = step^[t] 2145 :=
  absurd hr (by decide)
private theorem exists_2146 (hr : 2146 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2146 ∧ step^[p] (step^[t] 2146) = step^[t] 2146 :=
  absurd hr (by decide)
private theorem exists_2147 (hr : 2147 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2147 ∧ step^[p] (step^[t] 2147) = step^[t] 2147 :=
  absurd hr (by decide)
private theorem exists_2148 (hr : 2148 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2148 ∧ step^[p] (step^[t] 2148) = step^[t] 2148 :=
  absurd hr (by decide)
private theorem exists_2149 (hr : 2149 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2149 ∧ step^[p] (step^[t] 2149) = step^[t] 2149 :=
  absurd hr (by decide)
private theorem exists_2150 (hr : 2150 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2150 ∧ step^[p] (step^[t] 2150) = step^[t] 2150 :=
  absurd hr (by decide)
private theorem exists_2151 (hr : 2151 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2151 ∧ step^[p] (step^[t] 2151) = step^[t] 2151 :=
  absurd hr (by decide)
private theorem exists_2152 (hr : 2152 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2152 ∧ step^[p] (step^[t] 2152) = step^[t] 2152 :=
  absurd hr (by decide)
private theorem exists_2153 (hr : 2153 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2153 ∧ step^[p] (step^[t] 2153) = step^[t] 2153 :=
  absurd hr (by decide)
private theorem exists_2154 (hr : 2154 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2154 ∧ step^[p] (step^[t] 2154) = step^[t] 2154 :=
  absurd hr (by decide)
private theorem exists_2155 (hr : 2155 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2155 ∧ step^[p] (step^[t] 2155) = step^[t] 2155 :=
  absurd hr (by decide)
private theorem exists_2156 (hr : 2156 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2156 ∧ step^[p] (step^[t] 2156) = step^[t] 2156 :=
  absurd hr (by decide)
private theorem exists_2157 (hr : 2157 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2157 ∧ step^[p] (step^[t] 2157) = step^[t] 2157 :=
  absurd hr (by decide)
private theorem exists_2158 (hr : 2158 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2158 ∧ step^[p] (step^[t] 2158) = step^[t] 2158 :=
  absurd hr (by decide)
private theorem exists_2159 (hr : 2159 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2159 ∧ step^[p] (step^[t] 2159) = step^[t] 2159 :=
  absurd hr (by decide)
private theorem exists_2160 (hr : 2160 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2160 ∧ step^[p] (step^[t] 2160) = step^[t] 2160 :=
  absurd hr (by decide)
private theorem exists_2161 (hr : 2161 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2161 ∧ step^[p] (step^[t] 2161) = step^[t] 2161 :=
  absurd hr (by decide)
private theorem exists_2162 (hr : 2162 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2162 ∧ step^[p] (step^[t] 2162) = step^[t] 2162 :=
  absurd hr (by decide)
private theorem exists_2163 (hr : 2163 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2163 ∧ step^[p] (step^[t] 2163) = step^[t] 2163 :=
  absurd hr (by decide)
private theorem exists_2164 (hr : 2164 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2164 ∧ step^[p] (step^[t] 2164) = step^[t] 2164 :=
  absurd hr (by decide)
private theorem exists_2165 (hr : 2165 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2165 ∧ step^[p] (step^[t] 2165) = step^[t] 2165 :=
  absurd hr (by decide)
private theorem exists_2166 (hr : 2166 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2166 ∧ step^[p] (step^[t] 2166) = step^[t] 2166 :=
  absurd hr (by decide)
private theorem exists_2167 (hr : 2167 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2167 ∧ step^[p] (step^[t] 2167) = step^[t] 2167 :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (by decide : step^[15] 2167 = 310) (by decide : step^[15] 310 = 284)) (by decide : step^[6] 284 = 6144)) (step_trans (step_trans (step_trans (by decide : step^[15] 6144 = 104960) (by decide : step^[15] 104960 = 1785900)) (step_trans (by decide : step^[15] 1785900 = 48710) (by decide : step^[15] 48710 = 165775))) (step_trans (step_trans (by decide : step^[15] 165775 = 4519) (by decide : step^[15] 4519 = 5)) (by decide : step^[13] 5 = 6144)))
private theorem exists_2168 (hr : 2168 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2168 ∧ step^[p] (step^[t] 2168) = step^[t] 2168 :=
  absurd hr (by decide)
private theorem exists_2169 (hr : 2169 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2169 ∧ step^[p] (step^[t] 2169) = step^[t] 2169 :=
  absurd hr (by decide)
private theorem exists_2170 (hr : 2170 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2170 ∧ step^[p] (step^[t] 2170) = step^[t] 2170 :=
  absurd hr (by decide)
private theorem exists_2171 (hr : 2171 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2171 ∧ step^[p] (step^[t] 2171) = step^[t] 2171 :=
  absurd hr (by decide)
private theorem exists_2172 (hr : 2172 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2172 ∧ step^[p] (step^[t] 2172) = step^[t] 2172 :=
  absurd hr (by decide)
private theorem exists_2173 (hr : 2173 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2173 ∧ step^[p] (step^[t] 2173) = step^[t] 2173 :=
  absurd hr (by decide)
private theorem exists_2174 (hr : 2174 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2174 ∧ step^[p] (step^[t] 2174) = step^[t] 2174 :=
  absurd hr (by decide)
private theorem exists_2175 (hr : 2175 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2175 ∧ step^[p] (step^[t] 2175) = step^[t] 2175 :=
  absurd hr (by decide)
private theorem exists_2176 (hr : 2176 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2176 ∧ step^[p] (step^[t] 2176) = step^[t] 2176 :=
  absurd hr (by decide)
private theorem exists_2177 (hr : 2177 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2177 ∧ step^[p] (step^[t] 2177) = step^[t] 2177 :=
  absurd hr (by decide)
private theorem exists_2178 (hr : 2178 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2178 ∧ step^[p] (step^[t] 2178) = step^[t] 2178 :=
  absurd hr (by decide)
private theorem exists_2179 (hr : 2179 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2179 ∧ step^[p] (step^[t] 2179) = step^[t] 2179 :=
  absurd hr (by decide)
private theorem exists_2180 (hr : 2180 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2180 ∧ step^[p] (step^[t] 2180) = step^[t] 2180 :=
  absurd hr (by decide)
private theorem exists_2181 (hr : 2181 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2181 ∧ step^[p] (step^[t] 2181) = step^[t] 2181 :=
  absurd hr (by decide)
private theorem exists_2182 (hr : 2182 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2182 ∧ step^[p] (step^[t] 2182) = step^[t] 2182 :=
  absurd hr (by decide)
private theorem exists_2183 (hr : 2183 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2183 ∧ step^[p] (step^[t] 2183) = step^[t] 2183 :=
  absurd hr (by decide)
private theorem exists_2184 (hr : 2184 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2184 ∧ step^[p] (step^[t] 2184) = step^[t] 2184 :=
  absurd hr (by decide)
private theorem exists_2185 (hr : 2185 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2185 ∧ step^[p] (step^[t] 2185) = step^[t] 2185 :=
  absurd hr (by decide)
private theorem exists_2186 (hr : 2186 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2186 ∧ step^[p] (step^[t] 2186) = step^[t] 2186 :=
  absurd hr (by decide)
private theorem exists_2187 (hr : 2187 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2187 ∧ step^[p] (step^[t] 2187) = step^[t] 2187 :=
  absurd hr (by decide)
private theorem exists_2188 (hr : 2188 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2188 ∧ step^[p] (step^[t] 2188) = step^[t] 2188 :=
  absurd hr (by decide)
private theorem exists_2189 (hr : 2189 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2189 ∧ step^[p] (step^[t] 2189) = step^[t] 2189 :=
  absurd hr (by decide)
private theorem exists_2190 (hr : 2190 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2190 ∧ step^[p] (step^[t] 2190) = step^[t] 2190 :=
  absurd hr (by decide)
private theorem exists_2191 (hr : 2191 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2191 ∧ step^[p] (step^[t] 2191) = step^[t] 2191 :=
  absurd hr (by decide)
private theorem exists_2192 (hr : 2192 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2192 ∧ step^[p] (step^[t] 2192) = step^[t] 2192 :=
  absurd hr (by decide)
private theorem exists_2193 (hr : 2193 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2193 ∧ step^[p] (step^[t] 2193) = step^[t] 2193 :=
  absurd hr (by decide)
private theorem exists_2194 (hr : 2194 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2194 ∧ step^[p] (step^[t] 2194) = step^[t] 2194 :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (by decide : step^[15] 2194 = 187019) (by decide : step^[15] 187019 = 1020)) (step_trans (by decide : step^[15] 1020 = 17534) (by decide : step^[5] 17534 = 225519))) (step_trans (step_trans (step_trans (by decide : step^[15] 225519 = 153499) (by decide : step^[15] 153499 = 20934)) (step_trans (by decide : step^[15] 20934 = 34) (by decide : step^[15] 34 = 3165))) (step_trans (step_trans (by decide : step^[15] 3165 = 1349825) (by decide : step^[15] 1349825 = 36747)) (by decide : step^[13] 36747 = 225519)))
private theorem exists_2195 (hr : 2195 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2195 ∧ step^[p] (step^[t] 2195) = step^[t] 2195 :=
  absurd hr (by decide)
private theorem exists_2196 (hr : 2196 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2196 ∧ step^[p] (step^[t] 2196) = step^[t] 2196 :=
  absurd hr (by decide)
private theorem exists_2197 (hr : 2197 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2197 ∧ step^[p] (step^[t] 2197) = step^[t] 2197 :=
  absurd hr (by decide)
private theorem exists_2198 (hr : 2198 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2198 ∧ step^[p] (step^[t] 2198) = step^[t] 2198 :=
  absurd hr (by decide)
private theorem exists_2199 (hr : 2199 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2199 ∧ step^[p] (step^[t] 2199) = step^[t] 2199 :=
  absurd hr (by decide)
private theorem exists_2200 (hr : 2200 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2200 ∧ step^[p] (step^[t] 2200) = step^[t] 2200 :=
  absurd hr (by decide)

private theorem block_2051_2075 (n : ℕ) (hlo : 2051 ≤ n) (hhi : n ≤ 2075) (h0 : n % 27 = 7) :
    ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] n ∧ step^[p] (step^[t] n) = step^[t] n := by
  interval_cases n
  · exact exists_2051 h0
  · exact exists_2052 h0
  · exact exists_2053 h0
  · exact exists_2054 h0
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
private theorem block_2076_2100 (n : ℕ) (hlo : 2076 ≤ n) (hhi : n ≤ 2100) (h0 : n % 27 = 7) :
    ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] n ∧ step^[p] (step^[t] n) = step^[t] n := by
  interval_cases n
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
  · exact exists_2097 h0
  · exact exists_2098 h0
  · exact exists_2099 h0
  · exact exists_2100 h0
private theorem block_2101_2125 (n : ℕ) (hlo : 2101 ≤ n) (hhi : n ≤ 2125) (h0 : n % 27 = 7) :
    ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] n ∧ step^[p] (step^[t] n) = step^[t] n := by
  interval_cases n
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
  · exact exists_2122 h0
  · exact exists_2123 h0
  · exact exists_2124 h0
  · exact exists_2125 h0
private theorem block_2126_2150 (n : ℕ) (hlo : 2126 ≤ n) (hhi : n ≤ 2150) (h0 : n % 27 = 7) :
    ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] n ∧ step^[p] (step^[t] n) = step^[t] n := by
  interval_cases n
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
  · exact exists_2147 h0
  · exact exists_2148 h0
  · exact exists_2149 h0
  · exact exists_2150 h0
private theorem block_2151_2175 (n : ℕ) (hlo : 2151 ≤ n) (hhi : n ≤ 2175) (h0 : n % 27 = 7) :
    ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] n ∧ step^[p] (step^[t] n) = step^[t] n := by
  interval_cases n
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
  · exact exists_2172 h0
  · exact exists_2173 h0
  · exact exists_2174 h0
  · exact exists_2175 h0
private theorem block_2176_2200 (n : ℕ) (hlo : 2176 ≤ n) (hhi : n ≤ 2200) (h0 : n % 27 = 7) :
    ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] n ∧ step^[p] (step^[t] n) = step^[t] n := by
  interval_cases n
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
  · exact exists_2197 h0
  · exact exists_2198 h0
  · exact exists_2199 h0
  · exact exists_2200 h0

private theorem of_range (n : ℕ) (hlo : 2051 ≤ n) (hN : n ≤ 2200) (h0 : n % 27 = 7) :
    ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] n ∧ step^[p] (step^[t] n) = step^[t] n := by
  rcases Nat.lt_or_ge n 2076 with h2076 | h2076
  · exact block_2051_2075 n hlo (Nat.lt_succ_iff.mp h2076) h0
  rcases Nat.lt_or_ge n 2101 with h2101 | h2101
  · exact block_2076_2100 n h2076 (Nat.lt_succ_iff.mp h2101) h0
  rcases Nat.lt_or_ge n 2126 with h2126 | h2126
  · exact block_2101_2125 n h2101 (Nat.lt_succ_iff.mp h2126) h0
  rcases Nat.lt_or_ge n 2151 with h2151 | h2151
  · exact block_2126_2150 n h2126 (Nat.lt_succ_iff.mp h2151) h0
  rcases Nat.lt_or_ge n 2176 with h2176 | h2176
  · exact block_2151_2175 n h2151 (Nat.lt_succ_iff.mp h2176) h0
  exact block_2176_2200 n h2176 hN h0

def H1 : Prop := ∀ n : ℕ, 2050 < n → n ≤ 2200 → n % 27 = 7 → ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] n ∧ step^[p] (step^[t] n) = step^[t] n

def H2 : Prop := ∀ n : ℕ, 2200 < n → n % 27 = 7 → ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] n ∧ step^[p] (step^[t] n) = step^[t] n

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 2051 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a353313_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 2200
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a353313_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
