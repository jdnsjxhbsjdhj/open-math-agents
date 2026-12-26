import OMAReductions.R_oeis_a257230_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a257230.R2.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at k = 2200 (cases in [2051, 2200]). -/

namespace OMA.R_oeis_a257230_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_2051 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2051*(2051+1) ∧ 2051*(2051+1) < q ∧ q-p < 2051 :=
  ⟨4206611, 4208657, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2052 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2052*(2052+1) ∧ 2052*(2052+1) < q ∧ q-p < 2052 :=
  ⟨4210721, 4212763, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2053 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2053*(2053+1) ∧ 2053*(2053+1) < q ∧ q-p < 2053 :=
  ⟨4214851, 4216871, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2054 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2054*(2054+1) ∧ 2054*(2054+1) < q ∧ q-p < 2054 :=
  ⟨4218947, 4220971, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2055 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2055*(2055+1) ∧ 2055*(2055+1) < q ∧ q-p < 2055 :=
  ⟨4223057, 4225099, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2056 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2056*(2056+1) ∧ 2056*(2056+1) < q ∧ q-p < 2056 :=
  ⟨4227161, 4229207, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2057 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2057*(2057+1) ∧ 2057*(2057+1) < q ∧ q-p < 2057 :=
  ⟨4231277, 4233331, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2058 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2058*(2058+1) ∧ 2058*(2058+1) < q ∧ q-p < 2058 :=
  ⟨4235377, 4237423, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2059 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2059*(2059+1) ∧ 2059*(2059+1) < q ∧ q-p < 2059 :=
  ⟨4239533, 4241581, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2060 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2060*(2060+1) ∧ 2060*(2060+1) < q ∧ q-p < 2060 :=
  ⟨4243633, 4245679, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2061 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2061*(2061+1) ∧ 2061*(2061+1) < q ∧ q-p < 2061 :=
  ⟨4247729, 4249789, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2062 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2062*(2062+1) ∧ 2062*(2062+1) < q ∧ q-p < 2062 :=
  ⟨4251857, 4253917, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2063 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2063*(2063+1) ∧ 2063*(2063+1) < q ∧ q-p < 2063 :=
  ⟨4255987, 4258043, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2064 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2064*(2064+1) ∧ 2064*(2064+1) < q ∧ q-p < 2064 :=
  ⟨4260107, 4262161, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2065 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2065*(2065+1) ∧ 2065*(2065+1) < q ∧ q-p < 2065 :=
  ⟨4264259, 4266307, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2066 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2066*(2066+1) ∧ 2066*(2066+1) < q ∧ q-p < 2066 :=
  ⟨4268401, 4270447, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2067 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2067*(2067+1) ∧ 2067*(2067+1) < q ∧ q-p < 2067 :=
  ⟨4272529, 4274579, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2068 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2068*(2068+1) ∧ 2068*(2068+1) < q ∧ q-p < 2068 :=
  ⟨4276637, 4278697, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2069 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2069*(2069+1) ∧ 2069*(2069+1) < q ∧ q-p < 2069 :=
  ⟨4280827, 4282849, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2070 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2070*(2070+1) ∧ 2070*(2070+1) < q ∧ q-p < 2070 :=
  ⟨4284919, 4286981, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2071 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2071*(2071+1) ∧ 2071*(2071+1) < q ∧ q-p < 2071 :=
  ⟨4289053, 4291117, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2072 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2072*(2072+1) ∧ 2072*(2072+1) < q ∧ q-p < 2072 :=
  ⟨4293199, 4295261, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2073 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2073*(2073+1) ∧ 2073*(2073+1) < q ∧ q-p < 2073 :=
  ⟨4297361, 4299403, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2074 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2074*(2074+1) ∧ 2074*(2074+1) < q ∧ q-p < 2074 :=
  ⟨4301497, 4303561, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2075 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2075*(2075+1) ∧ 2075*(2075+1) < q ∧ q-p < 2075 :=
  ⟨4305629, 4307701, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2076 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2076*(2076+1) ∧ 2076*(2076+1) < q ∧ q-p < 2076 :=
  ⟨4309817, 4311871, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2077 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2077*(2077+1) ∧ 2077*(2077+1) < q ∧ q-p < 2077 :=
  ⟨4313977, 4316017, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2078 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2078*(2078+1) ∧ 2078*(2078+1) < q ∧ q-p < 2078 :=
  ⟨4318121, 4320187, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2079 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2079*(2079+1) ∧ 2079*(2079+1) < q ∧ q-p < 2079 :=
  ⟨4322243, 4324321, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2080 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2080*(2080+1) ∧ 2080*(2080+1) < q ∧ q-p < 2080 :=
  ⟨4326437, 4328497, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2081 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2081*(2081+1) ∧ 2081*(2081+1) < q ∧ q-p < 2081 :=
  ⟨4330583, 4332649, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2082 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2082*(2082+1) ∧ 2082*(2082+1) < q ∧ q-p < 2082 :=
  ⟨4334767, 4336837, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2083 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2083*(2083+1) ∧ 2083*(2083+1) < q ∧ q-p < 2083 :=
  ⟨4338913, 4340977, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2084 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2084*(2084+1) ∧ 2084*(2084+1) < q ∧ q-p < 2084 :=
  ⟨4343071, 4345147, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2085 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2085*(2085+1) ∧ 2085*(2085+1) < q ∧ q-p < 2085 :=
  ⟨4347227, 4349311, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2086 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2086*(2086+1) ∧ 2086*(2086+1) < q ∧ q-p < 2086 :=
  ⟨4351409, 4353493, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2087 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2087*(2087+1) ∧ 2087*(2087+1) < q ∧ q-p < 2087 :=
  ⟨4355623, 4357673, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2088 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2088*(2088+1) ∧ 2088*(2088+1) < q ∧ q-p < 2088 :=
  ⟨4359781, 4361837, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2089 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2089*(2089+1) ∧ 2089*(2089+1) < q ∧ q-p < 2089 :=
  ⟨4363943, 4366027, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2090 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2090*(2090+1) ∧ 2090*(2090+1) < q ∧ q-p < 2090 :=
  ⟨4368121, 4370203, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2091 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2091*(2091+1) ∧ 2091*(2091+1) < q ∧ q-p < 2091 :=
  ⟨4372289, 4374373, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2092 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2092*(2092+1) ∧ 2092*(2092+1) < q ∧ q-p < 2092 :=
  ⟨4376483, 4378559, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2093 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2093*(2093+1) ∧ 2093*(2093+1) < q ∧ q-p < 2093 :=
  ⟨4380683, 4382747, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2094 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2094*(2094+1) ∧ 2094*(2094+1) < q ∧ q-p < 2094 :=
  ⟨4384867, 4386947, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2095 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2095*(2095+1) ∧ 2095*(2095+1) < q ∧ q-p < 2095 :=
  ⟨4389041, 4391131, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2096 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2096*(2096+1) ∧ 2096*(2096+1) < q ∧ q-p < 2096 :=
  ⟨4393229, 4395317, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2097 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2097*(2097+1) ∧ 2097*(2097+1) < q ∧ q-p < 2097 :=
  ⟨4397431, 4399511, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2098 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2098*(2098+1) ∧ 2098*(2098+1) < q ∧ q-p < 2098 :=
  ⟨4401641, 4403713, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2099 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2099*(2099+1) ∧ 2099*(2099+1) < q ∧ q-p < 2099 :=
  ⟨4405829, 4407917, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2100 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2100*(2100+1) ∧ 2100*(2100+1) < q ∧ q-p < 2100 :=
  ⟨4410047, 4412141, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2101 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2101*(2101+1) ∧ 2101*(2101+1) < q ∧ q-p < 2101 :=
  ⟨4414219, 4416319, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2102 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2102*(2102+1) ∧ 2102*(2102+1) < q ∧ q-p < 2102 :=
  ⟨4418417, 4420513, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2103 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2103*(2103+1) ∧ 2103*(2103+1) < q ∧ q-p < 2103 :=
  ⟨4422643, 4424729, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2104 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2104*(2104+1) ∧ 2104*(2104+1) < q ∧ q-p < 2104 :=
  ⟨4426847, 4428947, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2105 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2105*(2105+1) ∧ 2105*(2105+1) < q ∧ q-p < 2105 :=
  ⟨4431029, 4433131, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2106 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2106*(2106+1) ∧ 2106*(2106+1) < q ∧ q-p < 2106 :=
  ⟨4435243, 4437347, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2107 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2107*(2107+1) ∧ 2107*(2107+1) < q ∧ q-p < 2107 :=
  ⟨4439473, 4441561, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2108 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2108*(2108+1) ∧ 2108*(2108+1) < q ∧ q-p < 2108 :=
  ⟨4443707, 4445797, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2109 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2109*(2109+1) ∧ 2109*(2109+1) < q ∧ q-p < 2109 :=
  ⟨4447889, 4449997, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2110 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2110*(2110+1) ∧ 2110*(2110+1) < q ∧ q-p < 2110 :=
  ⟨4452131, 4454213, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2111 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2111*(2111+1) ∧ 2111*(2111+1) < q ∧ q-p < 2111 :=
  ⟨4456349, 4458457, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2112 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2112*(2112+1) ∧ 2112*(2112+1) < q ∧ q-p < 2112 :=
  ⟨4460549, 4462657, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2113 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2113*(2113+1) ∧ 2113*(2113+1) < q ∧ q-p < 2113 :=
  ⟨4464799, 4466911, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2114 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2114*(2114+1) ∧ 2114*(2114+1) < q ∧ q-p < 2114 :=
  ⟨4469027, 4471121, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2115 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2115*(2115+1) ∧ 2115*(2115+1) < q ∧ q-p < 2115 :=
  ⟨4473241, 4475351, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2116 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2116*(2116+1) ∧ 2116*(2116+1) < q ∧ q-p < 2116 :=
  ⟨4477471, 4479581, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2117 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2117*(2117+1) ∧ 2117*(2117+1) < q ∧ q-p < 2117 :=
  ⟨4481707, 4483807, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2118 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2118*(2118+1) ∧ 2118*(2118+1) < q ∧ q-p < 2118 :=
  ⟨4485937, 4488049, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2119 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2119*(2119+1) ∧ 2119*(2119+1) < q ∧ q-p < 2119 :=
  ⟨4490179, 4492289, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2120 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2120*(2120+1) ∧ 2120*(2120+1) < q ∧ q-p < 2120 :=
  ⟨4494463, 4496533, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2121 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2121*(2121+1) ∧ 2121*(2121+1) < q ∧ q-p < 2121 :=
  ⟨4498661, 4500779, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2122 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2122*(2122+1) ∧ 2122*(2122+1) < q ∧ q-p < 2122 :=
  ⟨4502941, 4505029, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2123 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2123*(2123+1) ∧ 2123*(2123+1) < q ∧ q-p < 2123 :=
  ⟨4507147, 4509257, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2124 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2124*(2124+1) ∧ 2124*(2124+1) < q ∧ q-p < 2124 :=
  ⟨4511449, 4513513, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2125 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2125*(2125+1) ∧ 2125*(2125+1) < q ∧ q-p < 2125 :=
  ⟨4515629, 4517753, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2126 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2126*(2126+1) ∧ 2126*(2126+1) < q ∧ q-p < 2126 :=
  ⟨4519913, 4522027, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2127 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2127*(2127+1) ∧ 2127*(2127+1) < q ∧ q-p < 2127 :=
  ⟨4524199, 4526287, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2128 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2128*(2128+1) ∧ 2128*(2128+1) < q ∧ q-p < 2128 :=
  ⟨4528417, 4530527, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2129 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2129*(2129+1) ∧ 2129*(2129+1) < q ∧ q-p < 2129 :=
  ⟨4532653, 4534771, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2130 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2130*(2130+1) ∧ 2130*(2130+1) < q ∧ q-p < 2130 :=
  ⟨4536967, 4539083, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2131 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2131*(2131+1) ∧ 2131*(2131+1) < q ∧ q-p < 2131 :=
  ⟨4541183, 4543303, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2132 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2132*(2132+1) ∧ 2132*(2132+1) < q ∧ q-p < 2132 :=
  ⟨4545433, 4547561, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2133 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2133*(2133+1) ∧ 2133*(2133+1) < q ∧ q-p < 2133 :=
  ⟨4549697, 4551829, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2134 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2134*(2134+1) ∧ 2134*(2134+1) < q ∧ q-p < 2134 :=
  ⟨4553981, 4556099, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2135 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2135*(2135+1) ∧ 2135*(2135+1) < q ∧ q-p < 2135 :=
  ⟨4558243, 4560373, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2136 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2136*(2136+1) ∧ 2136*(2136+1) < q ∧ q-p < 2136 :=
  ⟨4562501, 4564633, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2137 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2137*(2137+1) ∧ 2137*(2137+1) < q ∧ q-p < 2137 :=
  ⟨4566781, 4568909, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2138 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2138*(2138+1) ∧ 2138*(2138+1) < q ∧ q-p < 2138 :=
  ⟨4571053, 4573183, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2139 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2139*(2139+1) ∧ 2139*(2139+1) < q ∧ q-p < 2139 :=
  ⟨4575341, 4577467, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2140 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2140*(2140+1) ∧ 2140*(2140+1) < q ∧ q-p < 2140 :=
  ⟨4579657, 4581781, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2141 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2141*(2141+1) ∧ 2141*(2141+1) < q ∧ q-p < 2141 :=
  ⟨4583911, 4586051, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2142 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2142*(2142+1) ∧ 2142*(2142+1) < q ∧ q-p < 2142 :=
  ⟨4588193, 4590307, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2143 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2143*(2143+1) ∧ 2143*(2143+1) < q ∧ q-p < 2143 :=
  ⟨4592519, 4594609, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2144 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2144*(2144+1) ∧ 2144*(2144+1) < q ∧ q-p < 2144 :=
  ⟨4596833, 4598887, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2145 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2145*(2145+1) ∧ 2145*(2145+1) < q ∧ q-p < 2145 :=
  ⟨4601029, 4603171, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2146 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2146*(2146+1) ∧ 2146*(2146+1) < q ∧ q-p < 2146 :=
  ⟨4605323, 4607467, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2147 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2147*(2147+1) ∧ 2147*(2147+1) < q ∧ q-p < 2147 :=
  ⟨4609621, 4611767, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2148 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2148*(2148+1) ∧ 2148*(2148+1) < q ∧ q-p < 2148 :=
  ⟨4613957, 4616063, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2149 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2149*(2149+1) ∧ 2149*(2149+1) < q ∧ q-p < 2149 :=
  ⟨4618213, 4620359, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2150 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2150*(2150+1) ∧ 2150*(2150+1) < q ∧ q-p < 2150 :=
  ⟨4622533, 4624661, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2151 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2151*(2151+1) ∧ 2151*(2151+1) < q ∧ q-p < 2151 :=
  ⟨4626827, 4628969, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2152 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2152*(2152+1) ∧ 2152*(2152+1) < q ∧ q-p < 2152 :=
  ⟨4631111, 4633259, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2153 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2153*(2153+1) ∧ 2153*(2153+1) < q ∧ q-p < 2153 :=
  ⟨4635437, 4637573, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2154 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2154*(2154+1) ∧ 2154*(2154+1) < q ∧ q-p < 2154 :=
  ⟨4639741, 4641877, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2155 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2155*(2155+1) ∧ 2155*(2155+1) < q ∧ q-p < 2155 :=
  ⟨4644053, 4646197, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2156 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2156*(2156+1) ∧ 2156*(2156+1) < q ∧ q-p < 2156 :=
  ⟨4648373, 4650511, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2157 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2157*(2157+1) ∧ 2157*(2157+1) < q ∧ q-p < 2157 :=
  ⟨4652677, 4654807, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2158 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2158*(2158+1) ∧ 2158*(2158+1) < q ∧ q-p < 2158 :=
  ⟨4656979, 4659131, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2159 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2159*(2159+1) ∧ 2159*(2159+1) < q ∧ q-p < 2159 :=
  ⟨4661291, 4663441, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2160 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2160*(2160+1) ∧ 2160*(2160+1) < q ∧ q-p < 2160 :=
  ⟨4665653, 4667771, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2161 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2161*(2161+1) ∧ 2161*(2161+1) < q ∧ q-p < 2161 :=
  ⟨4669949, 4672097, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2162 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2162*(2162+1) ∧ 2162*(2162+1) < q ∧ q-p < 2162 :=
  ⟨4674251, 4676407, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2163 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2163*(2163+1) ∧ 2163*(2163+1) < q ∧ q-p < 2163 :=
  ⟨4678631, 4680733, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2164 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2164*(2164+1) ∧ 2164*(2164+1) < q ∧ q-p < 2164 :=
  ⟨4682903, 4685063, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2165 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2165*(2165+1) ∧ 2165*(2165+1) < q ∧ q-p < 2165 :=
  ⟨4687247, 4689403, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2166 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2166*(2166+1) ∧ 2166*(2166+1) < q ∧ q-p < 2166 :=
  ⟨4691567, 4693727, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2167 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2167*(2167+1) ∧ 2167*(2167+1) < q ∧ q-p < 2167 :=
  ⟨4695913, 4698059, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2168 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2168*(2168+1) ∧ 2168*(2168+1) < q ∧ q-p < 2168 :=
  ⟨4700231, 4702393, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2169 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2169*(2169+1) ∧ 2169*(2169+1) < q ∧ q-p < 2169 :=
  ⟨4704589, 4706749, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2170 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2170*(2170+1) ∧ 2170*(2170+1) < q ∧ q-p < 2170 :=
  ⟨4708919, 4711073, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2171 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2171*(2171+1) ∧ 2171*(2171+1) < q ∧ q-p < 2171 :=
  ⟨4713251, 4715413, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2172 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2172*(2172+1) ∧ 2172*(2172+1) < q ∧ q-p < 2172 :=
  ⟨4717597, 4719763, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2173 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2173*(2173+1) ∧ 2173*(2173+1) < q ∧ q-p < 2173 :=
  ⟨4721957, 4724117, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2174 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2174*(2174+1) ∧ 2174*(2174+1) < q ∧ q-p < 2174 :=
  ⟨4726369, 4728487, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2175 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2175*(2175+1) ∧ 2175*(2175+1) < q ∧ q-p < 2175 :=
  ⟨4730689, 4732837, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2176 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2176*(2176+1) ∧ 2176*(2176+1) < q ∧ q-p < 2176 :=
  ⟨4734991, 4737163, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2177 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2177*(2177+1) ∧ 2177*(2177+1) < q ∧ q-p < 2177 :=
  ⟨4739363, 4741511, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2178 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2178*(2178+1) ∧ 2178*(2178+1) < q ∧ q-p < 2178 :=
  ⟨4743701, 4745869, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2179 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2179*(2179+1) ∧ 2179*(2179+1) < q ∧ q-p < 2179 :=
  ⟨4748063, 4750241, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2180 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2180*(2180+1) ∧ 2180*(2180+1) < q ∧ q-p < 2180 :=
  ⟨4752431, 4754591, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2181 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2181*(2181+1) ∧ 2181*(2181+1) < q ∧ q-p < 2181 :=
  ⟨4756793, 4758959, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2182 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2182*(2182+1) ∧ 2182*(2182+1) < q ∧ q-p < 2182 :=
  ⟨4761143, 4763321, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2183 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2183*(2183+1) ∧ 2183*(2183+1) < q ∧ q-p < 2183 :=
  ⟨4765499, 4767673, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2184 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2184*(2184+1) ∧ 2184*(2184+1) < q ∧ q-p < 2184 :=
  ⟨4769879, 4772057, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2185 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2185*(2185+1) ∧ 2185*(2185+1) < q ∧ q-p < 2185 :=
  ⟨4774267, 4776451, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2186 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2186*(2186+1) ∧ 2186*(2186+1) < q ∧ q-p < 2186 :=
  ⟨4778659, 4780819, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2187 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2187*(2187+1) ∧ 2187*(2187+1) < q ∧ q-p < 2187 :=
  ⟨4782977, 4785161, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2188 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2188*(2188+1) ∧ 2188*(2188+1) < q ∧ q-p < 2188 :=
  ⟨4787371, 4789541, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2189 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2189*(2189+1) ∧ 2189*(2189+1) < q ∧ q-p < 2189 :=
  ⟨4791737, 4793923, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2190 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2190*(2190+1) ∧ 2190*(2190+1) < q ∧ q-p < 2190 :=
  ⟨4796119, 4798307, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2191 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2191*(2191+1) ∧ 2191*(2191+1) < q ∧ q-p < 2191 :=
  ⟨4800541, 4802683, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2192 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2192*(2192+1) ∧ 2192*(2192+1) < q ∧ q-p < 2192 :=
  ⟨4804883, 4807063, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2193 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2193*(2193+1) ∧ 2193*(2193+1) < q ∧ q-p < 2193 :=
  ⟨4809257, 4811447, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2194 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2194*(2194+1) ∧ 2194*(2194+1) < q ∧ q-p < 2194 :=
  ⟨4813667, 4815847, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2195 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2195*(2195+1) ∧ 2195*(2195+1) < q ∧ q-p < 2195 :=
  ⟨4818043, 4820227, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2196 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2196*(2196+1) ∧ 2196*(2196+1) < q ∧ q-p < 2196 :=
  ⟨4822427, 4824619, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2197 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2197*(2197+1) ∧ 2197*(2197+1) < q ∧ q-p < 2197 :=
  ⟨4826813, 4829009, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2198 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2198*(2198+1) ∧ 2198*(2198+1) < q ∧ q-p < 2198 :=
  ⟨4831273, 4833443, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2199 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2199*(2199+1) ∧ 2199*(2199+1) < q ∧ q-p < 2199 :=
  ⟨4835629, 4837817, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2200 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2200*(2200+1) ∧ 2200*(2200+1) < q ∧ q-p < 2200 :=
  ⟨4840027, 4842203, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem block_2051_2075 (k : ℕ) (hlo : 2051 ≤ k) (hhi : k ≤ 2075) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < k*(k+1) ∧ k*(k+1) < q ∧ q-p < k := by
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
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < k*(k+1) ∧ k*(k+1) < q ∧ q-p < k := by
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
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < k*(k+1) ∧ k*(k+1) < q ∧ q-p < k := by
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
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < k*(k+1) ∧ k*(k+1) < q ∧ q-p < k := by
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
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < k*(k+1) ∧ k*(k+1) < q ∧ q-p < k := by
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
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < k*(k+1) ∧ k*(k+1) < q ∧ q-p < k := by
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
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < k*(k+1) ∧ k*(k+1) < q ∧ q-p < k := by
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

def H1 : Prop := ∀ k : ℕ, 2050 < k → k ≤ 2200 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < k*(k+1) ∧ k*(k+1) < q ∧ q-p < k

def H2 : Prop := ∀ k : ℕ, 2200 < k → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < k*(k+1) ∧ k*(k+1) < q ∧ q-p < k

theorem H1_holds : H1 := by
  intro k hlo hhi
  have hl : 2051 ≤ k := by omega
  exact of_range k hl hhi

theorem main : H1 → H2 → OMA.R_oeis_a257230_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 k hlo
  by_cases hle : k ≤ 2200
  · exact h1 k hlo hle
  · exact h2 k (by omega)

end OMA.R_oeis_a257230_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
