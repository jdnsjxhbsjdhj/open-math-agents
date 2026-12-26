import OMAReductions.R_oeis_a353313_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a353313.R1.H4.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 2182 (cases in [2033, 2182]). -/

namespace OMA.R_oeis_a353313_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a353313

private lemma step_trans {k1 k2 x y z : ℕ} (h1 : step^[k1] x = y) (h2 : step^[k2] y = z) :
    step^[k1 + k2] x = z := by
  rw [add_comm, Function.iterate_add_apply, h1, h2]

private lemma mk_cycle {n t p y : ℕ} (hp : 0 < p) (h3 : 3 ∣ y)
    (ht : step^[t] n = y) (hper : step^[p] y = y) :
    ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] n ∧ step^[p] (step^[t] n) = step^[t] n :=
  ⟨t, p, hp, ht ▸ h3, by rw [ht, hper]⟩

private theorem exists_2033 (hr : 2033 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2033 ∧ step^[p] (step^[t] 2033) = step^[t] 2033 :=
  absurd hr (by decide)
private theorem exists_2034 (hr : 2034 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2034 ∧ step^[p] (step^[t] 2034) = step^[t] 2034 :=
  absurd hr (by decide)
private theorem exists_2035 (hr : 2035 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2035 ∧ step^[p] (step^[t] 2035) = step^[t] 2035 :=
  absurd hr (by decide)
private theorem exists_2036 (hr : 2036 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2036 ∧ step^[p] (step^[t] 2036) = step^[t] 2036 :=
  absurd hr (by decide)
private theorem exists_2037 (hr : 2037 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2037 ∧ step^[p] (step^[t] 2037) = step^[t] 2037 :=
  absurd hr (by decide)
private theorem exists_2038 (hr : 2038 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2038 ∧ step^[p] (step^[t] 2038) = step^[t] 2038 :=
  absurd hr (by decide)
private theorem exists_2039 (hr : 2039 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2039 ∧ step^[p] (step^[t] 2039) = step^[t] 2039 :=
  absurd hr (by decide)
private theorem exists_2040 (hr : 2040 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2040 ∧ step^[p] (step^[t] 2040) = step^[t] 2040 :=
  absurd hr (by decide)
private theorem exists_2041 (hr : 2041 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2041 ∧ step^[p] (step^[t] 2041) = step^[t] 2041 :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 2041 = 6958) (by decide : step^[15] 6958 = 118460)) (step_trans (by decide : step^[15] 118460 = 10077951) (by decide : step^[15] 10077951 = 6858935))) (step_trans (step_trans (by decide : step^[15] 6858935 = 4668083) (by decide : step^[15] 4668083 = 127083)) (step_trans (by decide : step^[15] 127083 = 432584) (by decide : step^[15] 432584 = 11784)))) (step_trans (step_trans (by decide : step^[15] 11784 = 65) (by decide : step^[15] 65 = 59)) (by decide : step^[9] 59 = 6144))) (step_trans (step_trans (step_trans (by decide : step^[15] 6144 = 104960) (by decide : step^[15] 104960 = 1785900)) (step_trans (by decide : step^[15] 1785900 = 48710) (by decide : step^[15] 48710 = 165775))) (step_trans (step_trans (by decide : step^[15] 165775 = 4519) (by decide : step^[15] 4519 = 5)) (by decide : step^[13] 5 = 6144)))
private theorem exists_2042 (hr : 2042 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2042 ∧ step^[p] (step^[t] 2042) = step^[t] 2042 :=
  absurd hr (by decide)
private theorem exists_2043 (hr : 2043 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2043 ∧ step^[p] (step^[t] 2043) = step^[t] 2043 :=
  absurd hr (by decide)
private theorem exists_2044 (hr : 2044 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2044 ∧ step^[p] (step^[t] 2044) = step^[t] 2044 :=
  absurd hr (by decide)
private theorem exists_2045 (hr : 2045 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2045 ∧ step^[p] (step^[t] 2045) = step^[t] 2045 :=
  absurd hr (by decide)
private theorem exists_2046 (hr : 2046 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2046 ∧ step^[p] (step^[t] 2046) = step^[t] 2046 :=
  absurd hr (by decide)
private theorem exists_2047 (hr : 2047 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2047 ∧ step^[p] (step^[t] 2047) = step^[t] 2047 :=
  absurd hr (by decide)
private theorem exists_2048 (hr : 2048 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2048 ∧ step^[p] (step^[t] 2048) = step^[t] 2048 :=
  absurd hr (by decide)
private theorem exists_2049 (hr : 2049 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2049 ∧ step^[p] (step^[t] 2049) = step^[t] 2049 :=
  absurd hr (by decide)
private theorem exists_2050 (hr : 2050 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2050 ∧ step^[p] (step^[t] 2050) = step^[t] 2050 :=
  absurd hr (by decide)
private theorem exists_2051 (hr : 2051 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2051 ∧ step^[p] (step^[t] 2051) = step^[t] 2051 :=
  absurd hr (by decide)
private theorem exists_2052 (hr : 2052 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2052 ∧ step^[p] (step^[t] 2052) = step^[t] 2052 :=
  absurd hr (by decide)
private theorem exists_2053 (hr : 2053 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2053 ∧ step^[p] (step^[t] 2053) = step^[t] 2053 :=
  absurd hr (by decide)
private theorem exists_2054 (hr : 2054 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2054 ∧ step^[p] (step^[t] 2054) = step^[t] 2054 :=
  absurd hr (by decide)
private theorem exists_2055 (hr : 2055 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2055 ∧ step^[p] (step^[t] 2055) = step^[t] 2055 :=
  absurd hr (by decide)
private theorem exists_2056 (hr : 2056 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2056 ∧ step^[p] (step^[t] 2056) = step^[t] 2056 :=
  absurd hr (by decide)
private theorem exists_2057 (hr : 2057 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2057 ∧ step^[p] (step^[t] 2057) = step^[t] 2057 :=
  absurd hr (by decide)
private theorem exists_2058 (hr : 2058 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2058 ∧ step^[p] (step^[t] 2058) = step^[t] 2058 :=
  absurd hr (by decide)
private theorem exists_2059 (hr : 2059 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2059 ∧ step^[p] (step^[t] 2059) = step^[t] 2059 :=
  absurd hr (by decide)
private theorem exists_2060 (hr : 2060 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2060 ∧ step^[p] (step^[t] 2060) = step^[t] 2060 :=
  absurd hr (by decide)
private theorem exists_2061 (hr : 2061 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2061 ∧ step^[p] (step^[t] 2061) = step^[t] 2061 :=
  absurd hr (by decide)
private theorem exists_2062 (hr : 2062 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2062 ∧ step^[p] (step^[t] 2062) = step^[t] 2062 :=
  absurd hr (by decide)
private theorem exists_2063 (hr : 2063 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2063 ∧ step^[p] (step^[t] 2063) = step^[t] 2063 :=
  absurd hr (by decide)
private theorem exists_2064 (hr : 2064 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2064 ∧ step^[p] (step^[t] 2064) = step^[t] 2064 :=
  absurd hr (by decide)
private theorem exists_2065 (hr : 2065 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2065 ∧ step^[p] (step^[t] 2065) = step^[t] 2065 :=
  absurd hr (by decide)
private theorem exists_2066 (hr : 2066 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2066 ∧ step^[p] (step^[t] 2066) = step^[t] 2066 :=
  absurd hr (by decide)
private theorem exists_2067 (hr : 2067 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2067 ∧ step^[p] (step^[t] 2067) = step^[t] 2067 :=
  absurd hr (by decide)
private theorem exists_2068 (hr : 2068 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2068 ∧ step^[p] (step^[t] 2068) = step^[t] 2068 :=
  mk_cycle (by omega) (by decide) (by decide : step^[15] 2068 = 15) (step_trans (step_trans (step_trans (by decide : step^[15] 15 = 2048) (by decide : step^[15] 2048 = 174935)) (step_trans (by decide : step^[15] 174935 = 595300) (by decide : step^[15] 595300 = 81185))) (step_trans (step_trans (by decide : step^[15] 81185 = 276294) (by decide : step^[15] 276294 = 7534)) (by decide : step^[13] 7534 = 15)))
private theorem exists_2069 (hr : 2069 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2069 ∧ step^[p] (step^[t] 2069) = step^[t] 2069 :=
  absurd hr (by decide)
private theorem exists_2070 (hr : 2070 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2070 ∧ step^[p] (step^[t] 2070) = step^[t] 2070 :=
  absurd hr (by decide)
private theorem exists_2071 (hr : 2071 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2071 ∧ step^[p] (step^[t] 2071) = step^[t] 2071 :=
  absurd hr (by decide)
private theorem exists_2072 (hr : 2072 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2072 ∧ step^[p] (step^[t] 2072) = step^[t] 2072 :=
  absurd hr (by decide)
private theorem exists_2073 (hr : 2073 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2073 ∧ step^[p] (step^[t] 2073) = step^[t] 2073 :=
  absurd hr (by decide)
private theorem exists_2074 (hr : 2074 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2074 ∧ step^[p] (step^[t] 2074) = step^[t] 2074 :=
  absurd hr (by decide)
private theorem exists_2075 (hr : 2075 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2075 ∧ step^[p] (step^[t] 2075) = step^[t] 2075 :=
  absurd hr (by decide)
private theorem exists_2076 (hr : 2076 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2076 ∧ step^[p] (step^[t] 2076) = step^[t] 2076 :=
  absurd hr (by decide)
private theorem exists_2077 (hr : 2077 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2077 ∧ step^[p] (step^[t] 2077) = step^[t] 2077 :=
  absurd hr (by decide)
private theorem exists_2078 (hr : 2078 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2078 ∧ step^[p] (step^[t] 2078) = step^[t] 2078 :=
  absurd hr (by decide)
private theorem exists_2079 (hr : 2079 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2079 ∧ step^[p] (step^[t] 2079) = step^[t] 2079 :=
  absurd hr (by decide)
private theorem exists_2080 (hr : 2080 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2080 ∧ step^[p] (step^[t] 2080) = step^[t] 2080 :=
  absurd hr (by decide)
private theorem exists_2081 (hr : 2081 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2081 ∧ step^[p] (step^[t] 2081) = step^[t] 2081 :=
  absurd hr (by decide)
private theorem exists_2082 (hr : 2082 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2082 ∧ step^[p] (step^[t] 2082) = step^[t] 2082 :=
  absurd hr (by decide)
private theorem exists_2083 (hr : 2083 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2083 ∧ step^[p] (step^[t] 2083) = step^[t] 2083 :=
  absurd hr (by decide)
private theorem exists_2084 (hr : 2084 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2084 ∧ step^[p] (step^[t] 2084) = step^[t] 2084 :=
  absurd hr (by decide)
private theorem exists_2085 (hr : 2085 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2085 ∧ step^[p] (step^[t] 2085) = step^[t] 2085 :=
  absurd hr (by decide)
private theorem exists_2086 (hr : 2086 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2086 ∧ step^[p] (step^[t] 2086) = step^[t] 2086 :=
  absurd hr (by decide)
private theorem exists_2087 (hr : 2087 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2087 ∧ step^[p] (step^[t] 2087) = step^[t] 2087 :=
  absurd hr (by decide)
private theorem exists_2088 (hr : 2088 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2088 ∧ step^[p] (step^[t] 2088) = step^[t] 2088 :=
  absurd hr (by decide)
private theorem exists_2089 (hr : 2089 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2089 ∧ step^[p] (step^[t] 2089) = step^[t] 2089 :=
  absurd hr (by decide)
private theorem exists_2090 (hr : 2090 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2090 ∧ step^[p] (step^[t] 2090) = step^[t] 2090 :=
  absurd hr (by decide)
private theorem exists_2091 (hr : 2091 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2091 ∧ step^[p] (step^[t] 2091) = step^[t] 2091 :=
  absurd hr (by decide)
private theorem exists_2092 (hr : 2092 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2092 ∧ step^[p] (step^[t] 2092) = step^[t] 2092 :=
  absurd hr (by decide)
private theorem exists_2093 (hr : 2093 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2093 ∧ step^[p] (step^[t] 2093) = step^[t] 2093 :=
  absurd hr (by decide)
private theorem exists_2094 (hr : 2094 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2094 ∧ step^[p] (step^[t] 2094) = step^[t] 2094 :=
  absurd hr (by decide)
private theorem exists_2095 (hr : 2095 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2095 ∧ step^[p] (step^[t] 2095) = step^[t] 2095 :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (by decide : step^[15] 2095 = 1435) (by decide : step^[15] 1435 = 999)) (step_trans (by decide : step^[15] 999 = 35) (by decide : step^[1] 35 = 60))) (by decide : step^[3] 60 = 60)
private theorem exists_2096 (hr : 2096 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2096 ∧ step^[p] (step^[t] 2096) = step^[t] 2096 :=
  absurd hr (by decide)
private theorem exists_2097 (hr : 2097 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2097 ∧ step^[p] (step^[t] 2097) = step^[t] 2097 :=
  absurd hr (by decide)
private theorem exists_2098 (hr : 2098 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2098 ∧ step^[p] (step^[t] 2098) = step^[t] 2098 :=
  absurd hr (by decide)
private theorem exists_2099 (hr : 2099 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2099 ∧ step^[p] (step^[t] 2099) = step^[t] 2099 :=
  absurd hr (by decide)
private theorem exists_2100 (hr : 2100 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2100 ∧ step^[p] (step^[t] 2100) = step^[t] 2100 :=
  absurd hr (by decide)
private theorem exists_2101 (hr : 2101 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2101 ∧ step^[p] (step^[t] 2101) = step^[t] 2101 :=
  absurd hr (by decide)
private theorem exists_2102 (hr : 2102 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2102 ∧ step^[p] (step^[t] 2102) = step^[t] 2102 :=
  absurd hr (by decide)
private theorem exists_2103 (hr : 2103 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2103 ∧ step^[p] (step^[t] 2103) = step^[t] 2103 :=
  absurd hr (by decide)
private theorem exists_2104 (hr : 2104 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2104 ∧ step^[p] (step^[t] 2104) = step^[t] 2104 :=
  absurd hr (by decide)
private theorem exists_2105 (hr : 2105 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2105 ∧ step^[p] (step^[t] 2105) = step^[t] 2105 :=
  absurd hr (by decide)
private theorem exists_2106 (hr : 2106 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2106 ∧ step^[p] (step^[t] 2106) = step^[t] 2106 :=
  absurd hr (by decide)
private theorem exists_2107 (hr : 2107 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2107 ∧ step^[p] (step^[t] 2107) = step^[t] 2107 :=
  absurd hr (by decide)
private theorem exists_2108 (hr : 2108 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2108 ∧ step^[p] (step^[t] 2108) = step^[t] 2108 :=
  absurd hr (by decide)
private theorem exists_2109 (hr : 2109 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2109 ∧ step^[p] (step^[t] 2109) = step^[t] 2109 :=
  absurd hr (by decide)
private theorem exists_2110 (hr : 2110 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2110 ∧ step^[p] (step^[t] 2110) = step^[t] 2110 :=
  absurd hr (by decide)
private theorem exists_2111 (hr : 2111 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2111 ∧ step^[p] (step^[t] 2111) = step^[t] 2111 :=
  absurd hr (by decide)
private theorem exists_2112 (hr : 2112 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2112 ∧ step^[p] (step^[t] 2112) = step^[t] 2112 :=
  absurd hr (by decide)
private theorem exists_2113 (hr : 2113 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2113 ∧ step^[p] (step^[t] 2113) = step^[t] 2113 :=
  absurd hr (by decide)
private theorem exists_2114 (hr : 2114 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2114 ∧ step^[p] (step^[t] 2114) = step^[t] 2114 :=
  absurd hr (by decide)
private theorem exists_2115 (hr : 2115 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2115 ∧ step^[p] (step^[t] 2115) = step^[t] 2115 :=
  absurd hr (by decide)
private theorem exists_2116 (hr : 2116 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2116 ∧ step^[p] (step^[t] 2116) = step^[t] 2116 :=
  absurd hr (by decide)
private theorem exists_2117 (hr : 2117 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2117 ∧ step^[p] (step^[t] 2117) = step^[t] 2117 :=
  absurd hr (by decide)
private theorem exists_2118 (hr : 2118 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2118 ∧ step^[p] (step^[t] 2118) = step^[t] 2118 :=
  absurd hr (by decide)
private theorem exists_2119 (hr : 2119 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2119 ∧ step^[p] (step^[t] 2119) = step^[t] 2119 :=
  absurd hr (by decide)
private theorem exists_2120 (hr : 2120 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2120 ∧ step^[p] (step^[t] 2120) = step^[t] 2120 :=
  absurd hr (by decide)
private theorem exists_2121 (hr : 2121 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2121 ∧ step^[p] (step^[t] 2121) = step^[t] 2121 :=
  absurd hr (by decide)
private theorem exists_2122 (hr : 2122 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2122 ∧ step^[p] (step^[t] 2122) = step^[t] 2122 :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (by decide : step^[15] 2122 = 1448) (by decide : step^[15] 1448 = 40)) (by decide : step^[1] 40 = 69)) (by decide : step^[3] 69 = 69)
private theorem exists_2123 (hr : 2123 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2123 ∧ step^[p] (step^[t] 2123) = step^[t] 2123 :=
  absurd hr (by decide)
private theorem exists_2124 (hr : 2124 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2124 ∧ step^[p] (step^[t] 2124) = step^[t] 2124 :=
  absurd hr (by decide)
private theorem exists_2125 (hr : 2125 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2125 ∧ step^[p] (step^[t] 2125) = step^[t] 2125 :=
  absurd hr (by decide)
private theorem exists_2126 (hr : 2126 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2126 ∧ step^[p] (step^[t] 2126) = step^[t] 2126 :=
  absurd hr (by decide)
private theorem exists_2127 (hr : 2127 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2127 ∧ step^[p] (step^[t] 2127) = step^[t] 2127 :=
  absurd hr (by decide)
private theorem exists_2128 (hr : 2128 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2128 ∧ step^[p] (step^[t] 2128) = step^[t] 2128 :=
  absurd hr (by decide)
private theorem exists_2129 (hr : 2129 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2129 ∧ step^[p] (step^[t] 2129) = step^[t] 2129 :=
  absurd hr (by decide)
private theorem exists_2130 (hr : 2130 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2130 ∧ step^[p] (step^[t] 2130) = step^[t] 2130 :=
  absurd hr (by decide)
private theorem exists_2131 (hr : 2131 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2131 ∧ step^[p] (step^[t] 2131) = step^[t] 2131 :=
  absurd hr (by decide)
private theorem exists_2132 (hr : 2132 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2132 ∧ step^[p] (step^[t] 2132) = step^[t] 2132 :=
  absurd hr (by decide)
private theorem exists_2133 (hr : 2133 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2133 ∧ step^[p] (step^[t] 2133) = step^[t] 2133 :=
  absurd hr (by decide)
private theorem exists_2134 (hr : 2134 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2134 ∧ step^[p] (step^[t] 2134) = step^[t] 2134 :=
  absurd hr (by decide)
private theorem exists_2135 (hr : 2135 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2135 ∧ step^[p] (step^[t] 2135) = step^[t] 2135 :=
  absurd hr (by decide)
private theorem exists_2136 (hr : 2136 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2136 ∧ step^[p] (step^[t] 2136) = step^[t] 2136 :=
  absurd hr (by decide)
private theorem exists_2137 (hr : 2137 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2137 ∧ step^[p] (step^[t] 2137) = step^[t] 2137 :=
  absurd hr (by decide)
private theorem exists_2138 (hr : 2138 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2138 ∧ step^[p] (step^[t] 2138) = step^[t] 2138 :=
  absurd hr (by decide)
private theorem exists_2139 (hr : 2139 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2139 ∧ step^[p] (step^[t] 2139) = step^[t] 2139 :=
  absurd hr (by decide)
private theorem exists_2140 (hr : 2140 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2140 ∧ step^[p] (step^[t] 2140) = step^[t] 2140 :=
  absurd hr (by decide)
private theorem exists_2141 (hr : 2141 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2141 ∧ step^[p] (step^[t] 2141) = step^[t] 2141 :=
  absurd hr (by decide)
private theorem exists_2142 (hr : 2142 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2142 ∧ step^[p] (step^[t] 2142) = step^[t] 2142 :=
  absurd hr (by decide)
private theorem exists_2143 (hr : 2143 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2143 ∧ step^[p] (step^[t] 2143) = step^[t] 2143 :=
  absurd hr (by decide)
private theorem exists_2144 (hr : 2144 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2144 ∧ step^[p] (step^[t] 2144) = step^[t] 2144 :=
  absurd hr (by decide)
private theorem exists_2145 (hr : 2145 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2145 ∧ step^[p] (step^[t] 2145) = step^[t] 2145 :=
  absurd hr (by decide)
private theorem exists_2146 (hr : 2146 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2146 ∧ step^[p] (step^[t] 2146) = step^[t] 2146 :=
  absurd hr (by decide)
private theorem exists_2147 (hr : 2147 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2147 ∧ step^[p] (step^[t] 2147) = step^[t] 2147 :=
  absurd hr (by decide)
private theorem exists_2148 (hr : 2148 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2148 ∧ step^[p] (step^[t] 2148) = step^[t] 2148 :=
  absurd hr (by decide)
private theorem exists_2149 (hr : 2149 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2149 ∧ step^[p] (step^[t] 2149) = step^[t] 2149 :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (step_trans (by decide : step^[15] 2149 = 298) (by decide : step^[15] 298 = 43)) (step_trans (by decide : step^[15] 43 = 4034) (by decide : step^[15] 4034 = 2750))) (step_trans (by decide : step^[15] 2750 = 1876) (by decide : step^[9] 1876 = 60))) (by decide : step^[3] 60 = 60)
private theorem exists_2150 (hr : 2150 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2150 ∧ step^[p] (step^[t] 2150) = step^[t] 2150 :=
  absurd hr (by decide)
private theorem exists_2151 (hr : 2151 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2151 ∧ step^[p] (step^[t] 2151) = step^[t] 2151 :=
  absurd hr (by decide)
private theorem exists_2152 (hr : 2152 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2152 ∧ step^[p] (step^[t] 2152) = step^[t] 2152 :=
  absurd hr (by decide)
private theorem exists_2153 (hr : 2153 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2153 ∧ step^[p] (step^[t] 2153) = step^[t] 2153 :=
  absurd hr (by decide)
private theorem exists_2154 (hr : 2154 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2154 ∧ step^[p] (step^[t] 2154) = step^[t] 2154 :=
  absurd hr (by decide)
private theorem exists_2155 (hr : 2155 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2155 ∧ step^[p] (step^[t] 2155) = step^[t] 2155 :=
  absurd hr (by decide)
private theorem exists_2156 (hr : 2156 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2156 ∧ step^[p] (step^[t] 2156) = step^[t] 2156 :=
  absurd hr (by decide)
private theorem exists_2157 (hr : 2157 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2157 ∧ step^[p] (step^[t] 2157) = step^[t] 2157 :=
  absurd hr (by decide)
private theorem exists_2158 (hr : 2158 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2158 ∧ step^[p] (step^[t] 2158) = step^[t] 2158 :=
  absurd hr (by decide)
private theorem exists_2159 (hr : 2159 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2159 ∧ step^[p] (step^[t] 2159) = step^[t] 2159 :=
  absurd hr (by decide)
private theorem exists_2160 (hr : 2160 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2160 ∧ step^[p] (step^[t] 2160) = step^[t] 2160 :=
  absurd hr (by decide)
private theorem exists_2161 (hr : 2161 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2161 ∧ step^[p] (step^[t] 2161) = step^[t] 2161 :=
  absurd hr (by decide)
private theorem exists_2162 (hr : 2162 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2162 ∧ step^[p] (step^[t] 2162) = step^[t] 2162 :=
  absurd hr (by decide)
private theorem exists_2163 (hr : 2163 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2163 ∧ step^[p] (step^[t] 2163) = step^[t] 2163 :=
  absurd hr (by decide)
private theorem exists_2164 (hr : 2164 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2164 ∧ step^[p] (step^[t] 2164) = step^[t] 2164 :=
  absurd hr (by decide)
private theorem exists_2165 (hr : 2165 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2165 ∧ step^[p] (step^[t] 2165) = step^[t] 2165 :=
  absurd hr (by decide)
private theorem exists_2166 (hr : 2166 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2166 ∧ step^[p] (step^[t] 2166) = step^[t] 2166 :=
  absurd hr (by decide)
private theorem exists_2167 (hr : 2167 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2167 ∧ step^[p] (step^[t] 2167) = step^[t] 2167 :=
  absurd hr (by decide)
private theorem exists_2168 (hr : 2168 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2168 ∧ step^[p] (step^[t] 2168) = step^[t] 2168 :=
  absurd hr (by decide)
private theorem exists_2169 (hr : 2169 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2169 ∧ step^[p] (step^[t] 2169) = step^[t] 2169 :=
  absurd hr (by decide)
private theorem exists_2170 (hr : 2170 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2170 ∧ step^[p] (step^[t] 2170) = step^[t] 2170 :=
  absurd hr (by decide)
private theorem exists_2171 (hr : 2171 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2171 ∧ step^[p] (step^[t] 2171) = step^[t] 2171 :=
  absurd hr (by decide)
private theorem exists_2172 (hr : 2172 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2172 ∧ step^[p] (step^[t] 2172) = step^[t] 2172 :=
  absurd hr (by decide)
private theorem exists_2173 (hr : 2173 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2173 ∧ step^[p] (step^[t] 2173) = step^[t] 2173 :=
  absurd hr (by decide)
private theorem exists_2174 (hr : 2174 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2174 ∧ step^[p] (step^[t] 2174) = step^[t] 2174 :=
  absurd hr (by decide)
private theorem exists_2175 (hr : 2175 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2175 ∧ step^[p] (step^[t] 2175) = step^[t] 2175 :=
  absurd hr (by decide)
private theorem exists_2176 (hr : 2176 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2176 ∧ step^[p] (step^[t] 2176) = step^[t] 2176 :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 2176 = 37084) (by decide : step^[15] 37084 = 631144)) (step_trans (by decide : step^[15] 631144 = 85915) (by decide : step^[15] 85915 = 292394))) (step_trans (step_trans (by decide : step^[15] 292394 = 4975044) (by decide : step^[15] 4975044 = 677195)) (step_trans (by decide : step^[15] 677195 = 92180) (by decide : step^[15] 92180 = 39211394)))) (step_trans (step_trans (step_trans (by decide : step^[15] 39211394 = 16679136934) (by decide : step^[15] 16679136934 = 11351540374)) (step_trans (by decide : step^[15] 11351540374 = 309026710) (by decide : step^[15] 309026710 = 8412736))) (step_trans (step_trans (by decide : step^[15] 8412736 = 5725584) (by decide : step^[15] 5725584 = 19483809)) (step_trans (by decide : step^[15] 19483809 = 331509085) (by decide : step^[15] 331509085 = 45123910))))) (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 45123910 = 153552919) (by decide : step^[15] 153552919 = 20901124)) (step_trans (by decide : step^[15] 20901124 = 71124825) (by decide : step^[15] 71124825 = 48406419))) (step_trans (step_trans (by decide : step^[15] 48406419 = 6588928) (by decide : step^[15] 6588928 = 112107928)) (step_trans (by decide : step^[15] 112107928 = 1907469434) (by decide : step^[15] 1907469434 = 1298191650)))) (step_trans (step_trans (step_trans (by decide : step^[15] 1298191650 = 883527430) (by decide : step^[15] 883527430 = 120262799)) (step_trans (by decide : step^[15] 120262799 = 81848849) (by decide : step^[15] 81848849 = 55704965))) (step_trans (step_trans (by decide : step^[15] 55704965 = 1516475) (by decide : step^[15] 1516475 = 129011394)) (step_trans (by decide : step^[15] 129011394 = 439014969) (by decide : step^[15] 439014969 = 59757270)))))) (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 59757270 = 40669800) (by decide : step^[15] 40669800 = 27679200)) (step_trans (by decide : step^[15] 27679200 = 18838010) (by decide : step^[15] 18838010 = 320520894))) (step_trans (step_trans (by decide : step^[15] 320520894 = 1090705715) (by decide : step^[15] 1090705715 = 29692641)) (step_trans (by decide : step^[15] 29692641 = 505208173) (by decide : step^[15] 505208173 = 68767250)))) (step_trans (step_trans (step_trans (by decide : step^[15] 68767250 = 374415) (by decide : step^[15] 374415 = 6370653)) (step_trans (by decide : step^[15] 6370653 = 108394269) (by decide : step^[15] 108394269 = 14754284))) (step_trans (step_trans (by decide : step^[15] 14754284 = 10041540) (by decide : step^[15] 10041540 = 6834144)) (step_trans (by decide : step^[15] 6834144 = 930269) (by decide : step^[15] 930269 = 15828225))))) (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 15828225 = 6732768809) (by decide : step^[15] 6732768809 = 7331535)) (step_trans (by decide : step^[15] 7331535 = 39924) (by decide : step^[15] 39924 = 1094))) (step_trans (step_trans (by decide : step^[15] 1094 = 754) (by decide : step^[15] 754 = 520)) (step_trans (by decide : step^[15] 520 = 8904) (by decide : step^[15] 8904 = 6076)))) (by decide : step^[13] 6076 = 60)))) (by decide : step^[3] 60 = 60)
private theorem exists_2177 (hr : 2177 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2177 ∧ step^[p] (step^[t] 2177) = step^[t] 2177 :=
  absurd hr (by decide)
private theorem exists_2178 (hr : 2178 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2178 ∧ step^[p] (step^[t] 2178) = step^[t] 2178 :=
  absurd hr (by decide)
private theorem exists_2179 (hr : 2179 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2179 ∧ step^[p] (step^[t] 2179) = step^[t] 2179 :=
  absurd hr (by decide)
private theorem exists_2180 (hr : 2180 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2180 ∧ step^[p] (step^[t] 2180) = step^[t] 2180 :=
  absurd hr (by decide)
private theorem exists_2181 (hr : 2181 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2181 ∧ step^[p] (step^[t] 2181) = step^[t] 2181 :=
  absurd hr (by decide)
private theorem exists_2182 (hr : 2182 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2182 ∧ step^[p] (step^[t] 2182) = step^[t] 2182 :=
  absurd hr (by decide)

private theorem block_2033_2057 (n : ℕ) (hlo : 2033 ≤ n) (hhi : n ≤ 2057) (h0 : n % 27 = 16) :
    ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] n ∧ step^[p] (step^[t] n) = step^[t] n := by
  interval_cases n
  · exact exists_2033 h0
  · exact exists_2034 h0
  · exact exists_2035 h0
  · exact exists_2036 h0
  · exact exists_2037 h0
  · exact exists_2038 h0
  · exact exists_2039 h0
  · exact exists_2040 h0
  · exact exists_2041 h0
  · exact exists_2042 h0
  · exact exists_2043 h0
  · exact exists_2044 h0
  · exact exists_2045 h0
  · exact exists_2046 h0
  · exact exists_2047 h0
  · exact exists_2048 h0
  · exact exists_2049 h0
  · exact exists_2050 h0
  · exact exists_2051 h0
  · exact exists_2052 h0
  · exact exists_2053 h0
  · exact exists_2054 h0
  · exact exists_2055 h0
  · exact exists_2056 h0
  · exact exists_2057 h0
private theorem block_2058_2082 (n : ℕ) (hlo : 2058 ≤ n) (hhi : n ≤ 2082) (h0 : n % 27 = 16) :
    ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] n ∧ step^[p] (step^[t] n) = step^[t] n := by
  interval_cases n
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
  · exact exists_2080 h0
  · exact exists_2081 h0
  · exact exists_2082 h0
private theorem block_2083_2107 (n : ℕ) (hlo : 2083 ≤ n) (hhi : n ≤ 2107) (h0 : n % 27 = 16) :
    ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] n ∧ step^[p] (step^[t] n) = step^[t] n := by
  interval_cases n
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
  · exact exists_2105 h0
  · exact exists_2106 h0
  · exact exists_2107 h0
private theorem block_2108_2132 (n : ℕ) (hlo : 2108 ≤ n) (hhi : n ≤ 2132) (h0 : n % 27 = 16) :
    ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] n ∧ step^[p] (step^[t] n) = step^[t] n := by
  interval_cases n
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
  · exact exists_2130 h0
  · exact exists_2131 h0
  · exact exists_2132 h0
private theorem block_2133_2157 (n : ℕ) (hlo : 2133 ≤ n) (hhi : n ≤ 2157) (h0 : n % 27 = 16) :
    ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] n ∧ step^[p] (step^[t] n) = step^[t] n := by
  interval_cases n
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
  · exact exists_2155 h0
  · exact exists_2156 h0
  · exact exists_2157 h0
private theorem block_2158_2182 (n : ℕ) (hlo : 2158 ≤ n) (hhi : n ≤ 2182) (h0 : n % 27 = 16) :
    ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] n ∧ step^[p] (step^[t] n) = step^[t] n := by
  interval_cases n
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
  · exact exists_2180 h0
  · exact exists_2181 h0
  · exact exists_2182 h0

private theorem of_range (n : ℕ) (hlo : 2033 ≤ n) (hN : n ≤ 2182) (h0 : n % 27 = 16) :
    ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] n ∧ step^[p] (step^[t] n) = step^[t] n := by
  rcases Nat.lt_or_ge n 2058 with h2058 | h2058
  · exact block_2033_2057 n hlo (Nat.lt_succ_iff.mp h2058) h0
  rcases Nat.lt_or_ge n 2083 with h2083 | h2083
  · exact block_2058_2082 n h2058 (Nat.lt_succ_iff.mp h2083) h0
  rcases Nat.lt_or_ge n 2108 with h2108 | h2108
  · exact block_2083_2107 n h2083 (Nat.lt_succ_iff.mp h2108) h0
  rcases Nat.lt_or_ge n 2133 with h2133 | h2133
  · exact block_2108_2132 n h2108 (Nat.lt_succ_iff.mp h2133) h0
  rcases Nat.lt_or_ge n 2158 with h2158 | h2158
  · exact block_2133_2157 n h2133 (Nat.lt_succ_iff.mp h2158) h0
  exact block_2158_2182 n h2158 hN h0

def H1 : Prop := ∀ n : ℕ, 2032 < n → n ≤ 2182 → n % 27 = 16 → ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] n ∧ step^[p] (step^[t] n) = step^[t] n

def H2 : Prop := ∀ n : ℕ, 2182 < n → n % 27 = 16 → ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] n ∧ step^[p] (step^[t] n) = step^[t] n

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 2033 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a353313_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 2182
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a353313_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
