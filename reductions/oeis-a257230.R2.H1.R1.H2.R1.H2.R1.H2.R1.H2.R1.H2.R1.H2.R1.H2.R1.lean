import OMAReductions.R_oeis_a257230_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a257230.R2.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at k = 2200 (cases in [2051, 2200]). -/

namespace OMA.R_oeis_a257230_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_2051 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2051^2 ∧ 2051^2 < q ∧ q-p < 2051 :=
  ⟨4204579, 4206611, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2052 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2052^2 ∧ 2052^2 < q ∧ q-p < 2052 :=
  ⟨4208689, 4210709, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2053 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2053^2 ∧ 2053^2 < q ∧ q-p < 2053 :=
  ⟨4212799, 4214851, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2054 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2054^2 ∧ 2054^2 < q ∧ q-p < 2054 :=
  ⟨4216871, 4218917, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2055 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2055^2 ∧ 2055^2 < q ∧ q-p < 2055 :=
  ⟨4220977, 4223027, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2056 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2056^2 ∧ 2056^2 < q ∧ q-p < 2056 :=
  ⟨4225099, 4227137, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2057 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2057^2 ∧ 2057^2 < q ∧ q-p < 2057 :=
  ⟨4229207, 4231261, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2058 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2058^2 ∧ 2058^2 < q ∧ q-p < 2058 :=
  ⟨4233331, 4235377, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2059 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2059^2 ∧ 2059^2 < q ∧ q-p < 2059 :=
  ⟨4237433, 4239491, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2060 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2060^2 ∧ 2060^2 < q ∧ q-p < 2060 :=
  ⟨4241581, 4243607, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2061 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2061^2 ∧ 2061^2 < q ∧ q-p < 2061 :=
  ⟨4245679, 4247729, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2062 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2062^2 ∧ 2062^2 < q ∧ q-p < 2062 :=
  ⟨4249789, 4251847, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2063 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2063^2 ∧ 2063^2 < q ∧ q-p < 2063 :=
  ⟨4253941, 4255987, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2064 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2064^2 ∧ 2064^2 < q ∧ q-p < 2064 :=
  ⟨4258043, 4260097, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2065 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2065^2 ∧ 2065^2 < q ∧ q-p < 2065 :=
  ⟨4262173, 4264237, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2066 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2066^2 ∧ 2066^2 < q ∧ q-p < 2066 :=
  ⟨4266343, 4268401, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2067 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2067^2 ∧ 2067^2 < q ∧ q-p < 2067 :=
  ⟨4270447, 4272497, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2068 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2068^2 ∧ 2068^2 < q ∧ q-p < 2068 :=
  ⟨4274579, 4276627, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2069 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2069^2 ∧ 2069^2 < q ∧ q-p < 2069 :=
  ⟨4278709, 4280767, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2070 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2070^2 ∧ 2070^2 < q ∧ q-p < 2070 :=
  ⟨4282879, 4284919, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2071 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2071^2 ∧ 2071^2 < q ∧ q-p < 2071 :=
  ⟨4286987, 4289053, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2072 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2072^2 ∧ 2072^2 < q ∧ q-p < 2072 :=
  ⟨4291117, 4293187, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2073 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2073^2 ∧ 2073^2 < q ∧ q-p < 2073 :=
  ⟨4295321, 4297361, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2074 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2074^2 ∧ 2074^2 < q ∧ q-p < 2074 :=
  ⟨4299433, 4301477, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2075 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2075^2 ∧ 2075^2 < q ∧ q-p < 2075 :=
  ⟨4303561, 4305629, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2076 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2076^2 ∧ 2076^2 < q ∧ q-p < 2076 :=
  ⟨4307717, 4309787, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2077 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2077^2 ∧ 2077^2 < q ∧ q-p < 2077 :=
  ⟨4311913, 4313977, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2078 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2078^2 ∧ 2078^2 < q ∧ q-p < 2078 :=
  ⟨4316017, 4318087, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2079 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2079^2 ∧ 2079^2 < q ∧ q-p < 2079 :=
  ⟨4320187, 4322243, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2080 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2080^2 ∧ 2080^2 < q ∧ q-p < 2080 :=
  ⟨4324337, 4326401, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2081 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2081^2 ∧ 2081^2 < q ∧ q-p < 2081 :=
  ⟨4328497, 4330567, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2082 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2082^2 ∧ 2082^2 < q ∧ q-p < 2082 :=
  ⟨4332659, 4334731, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2083 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2083^2 ∧ 2083^2 < q ∧ q-p < 2083 :=
  ⟨4336837, 4338913, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2084 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2084^2 ∧ 2084^2 < q ∧ q-p < 2084 :=
  ⟨4340977, 4343057, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2085 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2085^2 ∧ 2085^2 < q ∧ q-p < 2085 :=
  ⟨4345147, 4347227, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2086 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2086^2 ∧ 2086^2 < q ∧ q-p < 2086 :=
  ⟨4349353, 4351397, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2087 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2087^2 ∧ 2087^2 < q ∧ q-p < 2087 :=
  ⟨4353493, 4355573, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2088 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2088^2 ∧ 2088^2 < q ∧ q-p < 2088 :=
  ⟨4357673, 4359749, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2089 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2089^2 ∧ 2089^2 < q ∧ q-p < 2089 :=
  ⟨4361897, 4363927, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2090 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2090^2 ∧ 2090^2 < q ∧ q-p < 2090 :=
  ⟨4366027, 4368107, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2091 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2091^2 ∧ 2091^2 < q ∧ q-p < 2091 :=
  ⟨4370203, 4372289, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2092 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2092^2 ∧ 2092^2 < q ∧ q-p < 2092 :=
  ⟨4374401, 4376467, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2093 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2093^2 ∧ 2093^2 < q ∧ q-p < 2093 :=
  ⟨4378609, 4380683, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2094 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2094^2 ∧ 2094^2 < q ∧ q-p < 2094 :=
  ⟨4382747, 4384837, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2095 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2095^2 ∧ 2095^2 < q ∧ q-p < 2095 :=
  ⟨4386947, 4389029, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2096 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2096^2 ∧ 2096^2 < q ∧ q-p < 2096 :=
  ⟨4391131, 4393217, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2097 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2097^2 ∧ 2097^2 < q ∧ q-p < 2097 :=
  ⟨4395353, 4397431, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2098 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2098^2 ∧ 2098^2 < q ∧ q-p < 2098 :=
  ⟨4399553, 4401641, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2099 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2099^2 ∧ 2099^2 < q ∧ q-p < 2099 :=
  ⟨4403747, 4405829, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2100 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2100^2 ∧ 2100^2 < q ∧ q-p < 2100 :=
  ⟨4407929, 4410019, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2101 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2101^2 ∧ 2101^2 < q ∧ q-p < 2101 :=
  ⟨4412141, 4414217, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2102 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2102^2 ∧ 2102^2 < q ∧ q-p < 2102 :=
  ⟨4416319, 4418417, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2103 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2103^2 ∧ 2103^2 < q ∧ q-p < 2103 :=
  ⟨4420517, 4422617, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2104 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2104^2 ∧ 2104^2 < q ∧ q-p < 2104 :=
  ⟨4424759, 4426843, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2105 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2105^2 ∧ 2105^2 < q ∧ q-p < 2105 :=
  ⟨4428947, 4431029, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2106 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2106^2 ∧ 2106^2 < q ∧ q-p < 2106 :=
  ⟨4433147, 4435237, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2107 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2107^2 ∧ 2107^2 < q ∧ q-p < 2107 :=
  ⟨4437347, 4439453, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2108 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2108^2 ∧ 2108^2 < q ∧ q-p < 2108 :=
  ⟨4441589, 4443689, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2109 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2109^2 ∧ 2109^2 < q ∧ q-p < 2109 :=
  ⟨4445797, 4447889, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2110 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2110^2 ∧ 2110^2 < q ∧ q-p < 2110 :=
  ⟨4450031, 4452131, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2111 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2111^2 ∧ 2111^2 < q ∧ q-p < 2111 :=
  ⟨4454239, 4456327, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2112 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2112^2 ∧ 2112^2 < q ∧ q-p < 2112 :=
  ⟨4458457, 4460549, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2113 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2113^2 ∧ 2113^2 < q ∧ q-p < 2113 :=
  ⟨4462673, 4464781, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2114 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2114^2 ∧ 2114^2 < q ∧ q-p < 2114 :=
  ⟨4466923, 4469027, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2115 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2115^2 ∧ 2115^2 < q ∧ q-p < 2115 :=
  ⟨4471141, 4473241, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2116 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2116^2 ∧ 2116^2 < q ∧ q-p < 2116 :=
  ⟨4475351, 4477457, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2117 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2117^2 ∧ 2117^2 < q ∧ q-p < 2117 :=
  ⟨4479661, 4481707, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2118 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2118^2 ∧ 2118^2 < q ∧ q-p < 2118 :=
  ⟨4483837, 4485931, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2119 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2119^2 ∧ 2119^2 < q ∧ q-p < 2119 :=
  ⟨4488061, 4490179, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2120 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2120^2 ∧ 2120^2 < q ∧ q-p < 2120 :=
  ⟨4492289, 4494401, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2121 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2121^2 ∧ 2121^2 < q ∧ q-p < 2121 :=
  ⟨4496533, 4498651, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2122 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2122^2 ∧ 2122^2 < q ∧ q-p < 2122 :=
  ⟨4500779, 4502887, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2123 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2123^2 ∧ 2123^2 < q ∧ q-p < 2123 :=
  ⟨4505029, 4507133, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2124 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2124^2 ∧ 2124^2 < q ∧ q-p < 2124 :=
  ⟨4509269, 4511383, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2125 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2125^2 ∧ 2125^2 < q ∧ q-p < 2125 :=
  ⟨4513513, 4515629, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2126 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2126^2 ∧ 2126^2 < q ∧ q-p < 2126 :=
  ⟨4517753, 4519877, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2127 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2127^2 ∧ 2127^2 < q ∧ q-p < 2127 :=
  ⟨4522027, 4524139, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2128 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2128^2 ∧ 2128^2 < q ∧ q-p < 2128 :=
  ⟨4526287, 4528399, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2129 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2129^2 ∧ 2129^2 < q ∧ q-p < 2129 :=
  ⟨4530527, 4532653, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2130 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2130^2 ∧ 2130^2 < q ∧ q-p < 2130 :=
  ⟨4534807, 4536913, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2131 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2131^2 ∧ 2131^2 < q ∧ q-p < 2131 :=
  ⟨4539083, 4541183, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2132 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2132^2 ∧ 2132^2 < q ∧ q-p < 2132 :=
  ⟨4543303, 4545433, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2133 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2133^2 ∧ 2133^2 < q ∧ q-p < 2133 :=
  ⟨4547561, 4549691, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2134 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2134^2 ∧ 2134^2 < q ∧ q-p < 2134 :=
  ⟨4551839, 4553963, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2135 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2135^2 ∧ 2135^2 < q ∧ q-p < 2135 :=
  ⟨4556131, 4558243, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2136 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2136^2 ∧ 2136^2 < q ∧ q-p < 2136 :=
  ⟨4560373, 4562497, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2137 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2137^2 ∧ 2137^2 < q ∧ q-p < 2137 :=
  ⟨4564663, 4566781, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2138 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2138^2 ∧ 2138^2 < q ∧ q-p < 2138 :=
  ⟨4568923, 4571053, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2139 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2139^2 ∧ 2139^2 < q ∧ q-p < 2139 :=
  ⟨4573201, 4575323, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2140 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2140^2 ∧ 2140^2 < q ∧ q-p < 2140 :=
  ⟨4577473, 4579609, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2141 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2141^2 ∧ 2141^2 < q ∧ q-p < 2141 :=
  ⟨4581781, 4583899, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2142 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2142^2 ∧ 2142^2 < q ∧ q-p < 2142 :=
  ⟨4586059, 4588193, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2143 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2143^2 ∧ 2143^2 < q ∧ q-p < 2143 :=
  ⟨4590337, 4592453, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2144 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2144^2 ∧ 2144^2 < q ∧ q-p < 2144 :=
  ⟨4594691, 4596833, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2145 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2145^2 ∧ 2145^2 < q ∧ q-p < 2145 :=
  ⟨4598887, 4601029, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2146 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2146^2 ∧ 2146^2 < q ∧ q-p < 2146 :=
  ⟨4603189, 4605323, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2147 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2147^2 ∧ 2147^2 < q ∧ q-p < 2147 :=
  ⟨4607483, 4609621, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2148 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2148^2 ∧ 2148^2 < q ∧ q-p < 2148 :=
  ⟨4611767, 4613911, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2149 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2149^2 ∧ 2149^2 < q ∧ q-p < 2149 :=
  ⟨4616071, 4618213, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2150 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2150^2 ∧ 2150^2 < q ∧ q-p < 2150 :=
  ⟨4620377, 4622509, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2151 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2151^2 ∧ 2151^2 < q ∧ q-p < 2151 :=
  ⟨4624681, 4626827, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2152 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2152^2 ∧ 2152^2 < q ∧ q-p < 2152 :=
  ⟨4628969, 4631111, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2153 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2153^2 ∧ 2153^2 < q ∧ q-p < 2153 :=
  ⟨4633289, 4635437, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2154 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2154^2 ∧ 2154^2 < q ∧ q-p < 2154 :=
  ⟨4637573, 4639717, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2155 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2155^2 ∧ 2155^2 < q ∧ q-p < 2155 :=
  ⟨4641907, 4644053, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2156 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2156^2 ∧ 2156^2 < q ∧ q-p < 2156 :=
  ⟨4646197, 4648349, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2157 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2157^2 ∧ 2157^2 < q ∧ q-p < 2157 :=
  ⟨4650521, 4652677, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2158 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2158^2 ∧ 2158^2 < q ∧ q-p < 2158 :=
  ⟨4654817, 4656973, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2159 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2159^2 ∧ 2159^2 < q ∧ q-p < 2159 :=
  ⟨4659181, 4661291, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2160 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2160^2 ∧ 2160^2 < q ∧ q-p < 2160 :=
  ⟨4663499, 4665653, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2161 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2161^2 ∧ 2161^2 < q ∧ q-p < 2161 :=
  ⟨4667791, 4669949, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2162 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2162^2 ∧ 2162^2 < q ∧ q-p < 2162 :=
  ⟨4672097, 4674251, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2163 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2163^2 ∧ 2163^2 < q ∧ q-p < 2163 :=
  ⟨4676473, 4678631, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2164 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2164^2 ∧ 2164^2 < q ∧ q-p < 2164 :=
  ⟨4680743, 4682903, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2165 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2165^2 ∧ 2165^2 < q ∧ q-p < 2165 :=
  ⟨4685071, 4687229, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2166 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2166^2 ∧ 2166^2 < q ∧ q-p < 2166 :=
  ⟨4689403, 4691567, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2167 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2167^2 ∧ 2167^2 < q ∧ q-p < 2167 :=
  ⟨4693747, 4695913, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2168 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2168^2 ∧ 2168^2 < q ∧ q-p < 2168 :=
  ⟨4698091, 4700231, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2169 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2169^2 ∧ 2169^2 < q ∧ q-p < 2169 :=
  ⟨4702409, 4704577, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2170 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2170^2 ∧ 2170^2 < q ∧ q-p < 2170 :=
  ⟨4706783, 4708919, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2171 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2171^2 ∧ 2171^2 < q ∧ q-p < 2171 :=
  ⟨4711081, 4713251, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2172 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2172^2 ∧ 2172^2 < q ∧ q-p < 2172 :=
  ⟨4715419, 4717589, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2173 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2173^2 ∧ 2173^2 < q ∧ q-p < 2173 :=
  ⟨4719763, 4721933, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2174 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2174^2 ∧ 2174^2 < q ∧ q-p < 2174 :=
  ⟨4724117, 4726277, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2175 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2175^2 ∧ 2175^2 < q ∧ q-p < 2175 :=
  ⟨4728487, 4730647, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2176 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2176^2 ∧ 2176^2 < q ∧ q-p < 2176 :=
  ⟨4732837, 4734979, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2177 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2177^2 ∧ 2177^2 < q ∧ q-p < 2177 :=
  ⟨4737217, 4739363, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2178 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2178^2 ∧ 2178^2 < q ∧ q-p < 2178 :=
  ⟨4741547, 4743691, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2179 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2179^2 ∧ 2179^2 < q ∧ q-p < 2179 :=
  ⟨4745869, 4748047, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2180 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2180^2 ∧ 2180^2 < q ∧ q-p < 2180 :=
  ⟨4750241, 4752409, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2181 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2181^2 ∧ 2181^2 < q ∧ q-p < 2181 :=
  ⟨4754591, 4756769, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2182 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2182^2 ∧ 2182^2 < q ∧ q-p < 2182 :=
  ⟨4758959, 4761137, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2183 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2183^2 ∧ 2183^2 < q ∧ q-p < 2183 :=
  ⟨4763321, 4765499, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2184 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2184^2 ∧ 2184^2 < q ∧ q-p < 2184 :=
  ⟨4767757, 4769867, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2185 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2185^2 ∧ 2185^2 < q ∧ q-p < 2185 :=
  ⟨4772069, 4774249, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2186 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2186^2 ∧ 2186^2 < q ∧ q-p < 2186 :=
  ⟨4776451, 4778603, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2187 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2187^2 ∧ 2187^2 < q ∧ q-p < 2187 :=
  ⟨4780819, 4782971, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2188 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2188^2 ∧ 2188^2 < q ∧ q-p < 2188 :=
  ⟨4785161, 4787347, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2189 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2189^2 ∧ 2189^2 < q ∧ q-p < 2189 :=
  ⟨4789549, 4791737, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2190 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2190^2 ∧ 2190^2 < q ∧ q-p < 2190 :=
  ⟨4793923, 4796111, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2191 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2191^2 ∧ 2191^2 < q ∧ q-p < 2191 :=
  ⟨4798307, 4800487, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2192 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2192^2 ∧ 2192^2 < q ∧ q-p < 2192 :=
  ⟨4802683, 4804867, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2193 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2193^2 ∧ 2193^2 < q ∧ q-p < 2193 :=
  ⟨4807063, 4809251, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2194 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2194^2 ∧ 2194^2 < q ∧ q-p < 2194 :=
  ⟨4811447, 4813639, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2195 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2195^2 ∧ 2195^2 < q ∧ q-p < 2195 :=
  ⟨4815857, 4818043, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2196 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2196^2 ∧ 2196^2 < q ∧ q-p < 2196 :=
  ⟨4820227, 4822421, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2197 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2197^2 ∧ 2197^2 < q ∧ q-p < 2197 :=
  ⟨4824619, 4826813, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2198 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2198^2 ∧ 2198^2 < q ∧ q-p < 2198 :=
  ⟨4829047, 4831237, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2199 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2199^2 ∧ 2199^2 < q ∧ q-p < 2199 :=
  ⟨4833443, 4835617, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2200 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2200^2 ∧ 2200^2 < q ∧ q-p < 2200 :=
  ⟨4837831, 4840027, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem block_2051_2075 (k : ℕ) (hlo : 2051 ≤ k) (hhi : k ≤ 2075) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < k^2 ∧ k^2 < q ∧ q-p < k := by
  interval_cases k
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
private theorem block_2076_2100 (k : ℕ) (hlo : 2076 ≤ k) (hhi : k ≤ 2100) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < k^2 ∧ k^2 < q ∧ q-p < k := by
  interval_cases k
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
private theorem block_2101_2125 (k : ℕ) (hlo : 2101 ≤ k) (hhi : k ≤ 2125) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < k^2 ∧ k^2 < q ∧ q-p < k := by
  interval_cases k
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
private theorem block_2126_2150 (k : ℕ) (hlo : 2126 ≤ k) (hhi : k ≤ 2150) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < k^2 ∧ k^2 < q ∧ q-p < k := by
  interval_cases k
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
private theorem block_2151_2175 (k : ℕ) (hlo : 2151 ≤ k) (hhi : k ≤ 2175) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < k^2 ∧ k^2 < q ∧ q-p < k := by
  interval_cases k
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
private theorem block_2176_2200 (k : ℕ) (hlo : 2176 ≤ k) (hhi : k ≤ 2200) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < k^2 ∧ k^2 < q ∧ q-p < k := by
  interval_cases k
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

private theorem of_range (k : ℕ) (hlo : 2051 ≤ k) (hN : k ≤ 2200) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < k^2 ∧ k^2 < q ∧ q-p < k := by
  rcases Nat.lt_or_ge k 2076 with h2076 | h2076
  · exact block_2051_2075 k hlo (Nat.lt_succ_iff.mp h2076)
  rcases Nat.lt_or_ge k 2101 with h2101 | h2101
  · exact block_2076_2100 k h2076 (Nat.lt_succ_iff.mp h2101)
  rcases Nat.lt_or_ge k 2126 with h2126 | h2126
  · exact block_2101_2125 k h2101 (Nat.lt_succ_iff.mp h2126)
  rcases Nat.lt_or_ge k 2151 with h2151 | h2151
  · exact block_2126_2150 k h2126 (Nat.lt_succ_iff.mp h2151)
  rcases Nat.lt_or_ge k 2176 with h2176 | h2176
  · exact block_2151_2175 k h2151 (Nat.lt_succ_iff.mp h2176)
  exact block_2176_2200 k h2176 hN

def H1 : Prop := ∀ k : ℕ, 2050 < k → k ≤ 2200 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < k^2 ∧ k^2 < q ∧ q-p < k

def H2 : Prop := ∀ k : ℕ, 2200 < k → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < k^2 ∧ k^2 < q ∧ q-p < k

theorem H1_holds : H1 := by
  intro k hlo hhi
  have hl : 2051 ≤ k := by omega
  exact of_range k hl hhi

theorem main : H1 → H2 → OMA.R_oeis_a257230_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 k hlo
  by_cases hle : k ≤ 2200
  · exact h1 k hlo hle
  · exact h2 k (by omega)

end OMA.R_oeis_a257230_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
