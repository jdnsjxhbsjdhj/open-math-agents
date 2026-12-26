import OMAReductions.R_mo_470571_R1_H3_R1_H2_R1_H3_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy
-- Kernel-checked proof of mo-470571.R1.H3.R1.H2.R1.H3.R1.H4.R1.H1:
-- No prime p = (2*m)^4 + 1 with odd m in 30000 < m <= 50000 satisfies p^2 | 2^(4*m^4) + 1.
-- Uses small-prime trial division (60 primes == 1 mod 8), a mod p pre-filter
-- (16^(m^4) = p - 1 mod p), and mod p^2 modular exponentiation for surviving candidates.

namespace OMA.P_mo_470571_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1

private def powModAux (M : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, acc => acc
  | fuel + 1, base, exp, acc =>
    match Nat.beq exp 0 with
    | true => acc
    | false =>
      let acc' :=
        match Nat.beq (exp % 2) 1 with
        | true => (acc * base) % M
        | false => acc
      powModAux M fuel ((base * base) % M) (exp / 2) acc'

private lemma powModAux_lt (M : ℕ) (hM : 0 < M) :
    ∀ fuel base exp acc, acc < M → powModAux M fuel base exp acc < M
  | 0, _, _, _, hacc => hacc
  | fuel + 1, base, exp, acc, hacc => by
    simp only [powModAux]
    cases Nat.beq exp 0
    · apply powModAux_lt M hM fuel
      cases Nat.beq (exp % 2) 1
      · exact hacc
      · exact Nat.mod_lt _ hM
    · exact hacc

private lemma powModAux_mod (M : ℕ) :
    ∀ fuel base exp acc, exp < 2 ^ fuel →
      powModAux M fuel base exp acc % M = (acc * base ^ exp) % M
  | 0, base, exp, acc, hexp => by
    have h0 : exp = 0 := by omega
    subst h0
    simp [powModAux]
  | fuel + 1, base, exp, acc, hexp => by
    simp only [powModAux]
    cases hzero : Nat.beq exp 0
    · have hhalf : exp / 2 < 2 ^ fuel := by
        rw [Nat.pow_succ] at hexp
        omega
      rw [powModAux_mod M fuel ((base * base) % M) (exp / 2) _ hhalf]
      have hsq : ((base * base) % M) ^ (exp / 2) % M = base ^ (2 * (exp / 2)) % M := by
        rw [← Nat.pow_mod, ← sq, ← pow_mul]
      cases hodd : Nat.beq (exp % 2) 1
      · have hmod0 : exp % 2 = 0 := by
          have hne : exp % 2 ≠ 1 := by
            intro h
            rw [h] at hodd
            exact Bool.noConfusion hodd
          omega
        have hexp_eq : 2 * (exp / 2) = exp := by omega
        calc
          (acc * ((base * base) % M) ^ (exp / 2)) % M
              = ((acc % M) * (((base * base) % M) ^ (exp / 2) % M)) % M := by rw [Nat.mul_mod]
          _ = ((acc % M) * (base ^ (2 * (exp / 2)) % M)) % M := by rw [hsq]
          _ = (acc * base ^ (2 * (exp / 2))) % M := by rw [← Nat.mul_mod]
          _ = (acc * base ^ exp) % M := by rw [hexp_eq]
      · have hmod1 : exp % 2 = 1 := Nat.eq_of_beq_eq_true hodd
        have hexp_eq : 2 * (exp / 2) + 1 = exp := by omega
        calc
          ((acc * base) % M * ((base * base) % M) ^ (exp / 2)) % M
              = ((((acc * base) % M) % M) * (((base * base) % M) ^ (exp / 2) % M)) % M := by
                  rw [Nat.mul_mod]
          _ = (((acc * base) % M) * (base ^ (2 * (exp / 2)) % M)) % M := by
                  rw [Nat.mod_mod, hsq]
          _ = ((acc * base) * base ^ (2 * (exp / 2))) % M := by rw [← Nat.mul_mod]
          _ = (acc * (base ^ (2 * (exp / 2)) * base)) % M := by ring_nf
          _ = (acc * base ^ (2 * (exp / 2) + 1)) % M := by rw [pow_succ]
          _ = (acc * base ^ exp) % M := by rw [hexp_eq]
    · have h0 : exp = 0 := Nat.eq_of_beq_eq_true hzero
      subst h0
      simp

private lemma powModAux_eq_mod (M base exp : ℕ) (hM : 1 < M) (hexp : exp < 2 ^ 63) :
    powModAux M 63 base exp 1 = base ^ exp % M := by
  have hlt : powModAux M 63 base exp 1 < M := powModAux_lt M (by omega) 63 base exp 1 hM
  have hmod := powModAux_mod M 63 base exp 1 hexp
  rw [Nat.mod_eq_of_lt hlt, one_mul] at hmod
  exact hmod

private def smallPrimes : List ℕ :=
  [17, 41, 73, 89, 97, 113, 137, 193, 233, 241, 257, 281, 313, 337, 353,
   401, 409, 433, 449, 457, 521, 569, 577, 593, 601, 617, 641, 673, 761, 769,
   809, 857, 881, 929, 937, 953, 977, 1009, 1033, 1049, 1097, 1129, 1153, 1193, 1201,
   1217, 1249, 1289, 1297, 1321, 1361, 1409, 1433, 1481, 1489, 1553, 1601, 1609, 1657, 1697]

private def hasSmallFactor (p : ℕ) : List ℕ → Bool
  | [] => false
  | q :: qs =>
    match Nat.beq (p % q) 0 with
    | true => true
    | false => hasSmallFactor p qs

private lemma hasSmallFactor_sound (p : ℕ) :
    ∀ qs : List ℕ, (∀ q ∈ qs, 1 < q ∧ q < p) → hasSmallFactor p qs = true → ¬ p.Prime
  | [], _, h => by simp [hasSmallFactor] at h
  | q :: qs, hqs, h => by
    simp only [hasSmallFactor] at h
    cases hrem : Nat.beq (p % q) 0
    · rw [hrem] at h
      exact hasSmallFactor_sound p qs (fun x hx => hqs x (List.mem_cons_of_mem q hx)) h
    · have h0 : p % q = 0 := Nat.eq_of_beq_eq_true hrem
      have hdvd : q ∣ p := Nat.dvd_of_mod_eq_zero h0
      have hq := hqs q (List.mem_cons_self ..)
      intro hp
      rcases hp.eq_one_or_self_of_dvd q hdvd with h1 | h2
      · omega
      · omega

private lemma smallPrimes_bounds : ∀ q ∈ smallPrimes, 1 < q ∧ q ≤ 1697 := by
  decide +kernel

private def checkOne (j : ℕ) : Bool :=
  let m := 2 * j + 1
  let m2 := m * m
  let m4 := m2 * m2
  let p1 := 16 * m4
  let p := p1 + 1
  match hasSmallFactor p smallPrimes with
  | true => true
  | false =>
    match Nat.beq (powModAux p 63 16 m4 1) p1 with
    | false => true
    | true =>
      let p2 := p * p
      match Nat.beq (powModAux p2 63 16 m4 1) (p2 - 1) with
      | false => true
      | true => false

private def checkRange : ℕ → ℕ → Bool
  | _, 0 => true
  | start, len + 1 =>
    match checkOne start with
    | true => checkRange (start + 1) len
    | false => false

private lemma checkRange_sound :
    ∀ len start, checkRange start len = true →
      ∀ j, start ≤ j → j < start + len → checkOne j = true
  | 0, start, _, j, hj1, hj2 => by omega
  | len + 1, start, h, j, hj1, hj2 => by
    simp only [checkRange] at h
    cases h1 : checkOne start
    · rw [h1] at h
      exact Bool.noConfusion h
    · rw [h1] at h
      by_cases heq : j = start
      · subst heq
        exact h1
      · exact checkRange_sound len (start + 1) h j (by omega) (by omega)

private lemma merge_range {s m e : ℕ}
    (h1 : ∀ j, s ≤ j → j < m → checkOne j = true)
    (h2 : ∀ j, m ≤ j → j < e → checkOne j = true) :
    ∀ j, s ≤ j → j < e → checkOne j = true := fun j hj1 hj2 =>
  if h : j < m then h1 j hj1 h else h2 j (by omega) hj2

private theorem c001 : checkRange 15000 50 = true := by decide +kernel
private theorem c002 : checkRange 15050 50 = true := by decide +kernel
private theorem c003 : checkRange 15100 50 = true := by decide +kernel
private theorem c004 : checkRange 15150 50 = true := by decide +kernel
private theorem c005 : checkRange 15200 50 = true := by decide +kernel
private theorem c006 : checkRange 15250 50 = true := by decide +kernel
private theorem c007 : checkRange 15300 50 = true := by decide +kernel
private theorem c008 : checkRange 15350 50 = true := by decide +kernel
private theorem c009 : checkRange 15400 50 = true := by decide +kernel
private theorem c010 : checkRange 15450 50 = true := by decide +kernel
private theorem c011 : checkRange 15500 50 = true := by decide +kernel
private theorem c012 : checkRange 15550 50 = true := by decide +kernel
private theorem c013 : checkRange 15600 50 = true := by decide +kernel
private theorem c014 : checkRange 15650 50 = true := by decide +kernel
private theorem c015 : checkRange 15700 50 = true := by decide +kernel
private theorem c016 : checkRange 15750 50 = true := by decide +kernel
private theorem c017 : checkRange 15800 50 = true := by decide +kernel
private theorem c018 : checkRange 15850 50 = true := by decide +kernel
private theorem c019 : checkRange 15900 50 = true := by decide +kernel
private theorem c020 : checkRange 15950 50 = true := by decide +kernel
private theorem c021 : checkRange 16000 50 = true := by decide +kernel
private theorem c022 : checkRange 16050 50 = true := by decide +kernel
private theorem c023 : checkRange 16100 50 = true := by decide +kernel
private theorem c024 : checkRange 16150 50 = true := by decide +kernel
private theorem c025 : checkRange 16200 50 = true := by decide +kernel
private theorem c026 : checkRange 16250 50 = true := by decide +kernel
private theorem c027 : checkRange 16300 50 = true := by decide +kernel
private theorem c028 : checkRange 16350 50 = true := by decide +kernel
private theorem c029 : checkRange 16400 50 = true := by decide +kernel
private theorem c030 : checkRange 16450 50 = true := by decide +kernel
private theorem c031 : checkRange 16500 50 = true := by decide +kernel
private theorem c032 : checkRange 16550 50 = true := by decide +kernel
private theorem c033 : checkRange 16600 50 = true := by decide +kernel
private theorem c034 : checkRange 16650 50 = true := by decide +kernel
private theorem c035 : checkRange 16700 50 = true := by decide +kernel
private theorem c036 : checkRange 16750 50 = true := by decide +kernel
private theorem c037 : checkRange 16800 50 = true := by decide +kernel
private theorem c038 : checkRange 16850 50 = true := by decide +kernel
private theorem c039 : checkRange 16900 50 = true := by decide +kernel
private theorem c040 : checkRange 16950 50 = true := by decide +kernel
private theorem c041 : checkRange 17000 50 = true := by decide +kernel
private theorem c042 : checkRange 17050 50 = true := by decide +kernel
private theorem c043 : checkRange 17100 50 = true := by decide +kernel
private theorem c044 : checkRange 17150 50 = true := by decide +kernel
private theorem c045 : checkRange 17200 50 = true := by decide +kernel
private theorem c046 : checkRange 17250 50 = true := by decide +kernel
private theorem c047 : checkRange 17300 50 = true := by decide +kernel
private theorem c048 : checkRange 17350 50 = true := by decide +kernel
private theorem c049 : checkRange 17400 50 = true := by decide +kernel
private theorem c050 : checkRange 17450 50 = true := by decide +kernel
private theorem c051 : checkRange 17500 50 = true := by decide +kernel
private theorem c052 : checkRange 17550 50 = true := by decide +kernel
private theorem c053 : checkRange 17600 50 = true := by decide +kernel
private theorem c054 : checkRange 17650 50 = true := by decide +kernel
private theorem c055 : checkRange 17700 50 = true := by decide +kernel
private theorem c056 : checkRange 17750 50 = true := by decide +kernel
private theorem c057 : checkRange 17800 50 = true := by decide +kernel
private theorem c058 : checkRange 17850 50 = true := by decide +kernel
private theorem c059 : checkRange 17900 50 = true := by decide +kernel
private theorem c060 : checkRange 17950 50 = true := by decide +kernel
private theorem c061 : checkRange 18000 50 = true := by decide +kernel
private theorem c062 : checkRange 18050 50 = true := by decide +kernel
private theorem c063 : checkRange 18100 50 = true := by decide +kernel
private theorem c064 : checkRange 18150 50 = true := by decide +kernel
private theorem c065 : checkRange 18200 50 = true := by decide +kernel
private theorem c066 : checkRange 18250 50 = true := by decide +kernel
private theorem c067 : checkRange 18300 50 = true := by decide +kernel
private theorem c068 : checkRange 18350 50 = true := by decide +kernel
private theorem c069 : checkRange 18400 50 = true := by decide +kernel
private theorem c070 : checkRange 18450 50 = true := by decide +kernel
private theorem c071 : checkRange 18500 50 = true := by decide +kernel
private theorem c072 : checkRange 18550 50 = true := by decide +kernel
private theorem c073 : checkRange 18600 50 = true := by decide +kernel
private theorem c074 : checkRange 18650 50 = true := by decide +kernel
private theorem c075 : checkRange 18700 50 = true := by decide +kernel
private theorem c076 : checkRange 18750 50 = true := by decide +kernel
private theorem c077 : checkRange 18800 50 = true := by decide +kernel
private theorem c078 : checkRange 18850 50 = true := by decide +kernel
private theorem c079 : checkRange 18900 50 = true := by decide +kernel
private theorem c080 : checkRange 18950 50 = true := by decide +kernel
private theorem c081 : checkRange 19000 50 = true := by decide +kernel
private theorem c082 : checkRange 19050 50 = true := by decide +kernel
private theorem c083 : checkRange 19100 50 = true := by decide +kernel
private theorem c084 : checkRange 19150 50 = true := by decide +kernel
private theorem c085 : checkRange 19200 50 = true := by decide +kernel
private theorem c086 : checkRange 19250 50 = true := by decide +kernel
private theorem c087 : checkRange 19300 50 = true := by decide +kernel
private theorem c088 : checkRange 19350 50 = true := by decide +kernel
private theorem c089 : checkRange 19400 50 = true := by decide +kernel
private theorem c090 : checkRange 19450 50 = true := by decide +kernel
private theorem c091 : checkRange 19500 50 = true := by decide +kernel
private theorem c092 : checkRange 19550 50 = true := by decide +kernel
private theorem c093 : checkRange 19600 50 = true := by decide +kernel
private theorem c094 : checkRange 19650 50 = true := by decide +kernel
private theorem c095 : checkRange 19700 50 = true := by decide +kernel
private theorem c096 : checkRange 19750 50 = true := by decide +kernel
private theorem c097 : checkRange 19800 50 = true := by decide +kernel
private theorem c098 : checkRange 19850 50 = true := by decide +kernel
private theorem c099 : checkRange 19900 50 = true := by decide +kernel
private theorem c100 : checkRange 19950 50 = true := by decide +kernel
private theorem c101 : checkRange 20000 50 = true := by decide +kernel
private theorem c102 : checkRange 20050 50 = true := by decide +kernel
private theorem c103 : checkRange 20100 50 = true := by decide +kernel
private theorem c104 : checkRange 20150 50 = true := by decide +kernel
private theorem c105 : checkRange 20200 50 = true := by decide +kernel
private theorem c106 : checkRange 20250 50 = true := by decide +kernel
private theorem c107 : checkRange 20300 50 = true := by decide +kernel
private theorem c108 : checkRange 20350 50 = true := by decide +kernel
private theorem c109 : checkRange 20400 50 = true := by decide +kernel
private theorem c110 : checkRange 20450 50 = true := by decide +kernel
private theorem c111 : checkRange 20500 50 = true := by decide +kernel
private theorem c112 : checkRange 20550 50 = true := by decide +kernel
private theorem c113 : checkRange 20600 50 = true := by decide +kernel
private theorem c114 : checkRange 20650 50 = true := by decide +kernel
private theorem c115 : checkRange 20700 50 = true := by decide +kernel
private theorem c116 : checkRange 20750 50 = true := by decide +kernel
private theorem c117 : checkRange 20800 50 = true := by decide +kernel
private theorem c118 : checkRange 20850 50 = true := by decide +kernel
private theorem c119 : checkRange 20900 50 = true := by decide +kernel
private theorem c120 : checkRange 20950 50 = true := by decide +kernel
private theorem c121 : checkRange 21000 50 = true := by decide +kernel
private theorem c122 : checkRange 21050 50 = true := by decide +kernel
private theorem c123 : checkRange 21100 50 = true := by decide +kernel
private theorem c124 : checkRange 21150 50 = true := by decide +kernel
private theorem c125 : checkRange 21200 50 = true := by decide +kernel
private theorem c126 : checkRange 21250 50 = true := by decide +kernel
private theorem c127 : checkRange 21300 50 = true := by decide +kernel
private theorem c128 : checkRange 21350 50 = true := by decide +kernel
private theorem c129 : checkRange 21400 50 = true := by decide +kernel
private theorem c130 : checkRange 21450 50 = true := by decide +kernel
private theorem c131 : checkRange 21500 50 = true := by decide +kernel
private theorem c132 : checkRange 21550 50 = true := by decide +kernel
private theorem c133 : checkRange 21600 50 = true := by decide +kernel
private theorem c134 : checkRange 21650 50 = true := by decide +kernel
private theorem c135 : checkRange 21700 50 = true := by decide +kernel
private theorem c136 : checkRange 21750 50 = true := by decide +kernel
private theorem c137 : checkRange 21800 50 = true := by decide +kernel
private theorem c138 : checkRange 21850 50 = true := by decide +kernel
private theorem c139 : checkRange 21900 50 = true := by decide +kernel
private theorem c140 : checkRange 21950 50 = true := by decide +kernel
private theorem c141 : checkRange 22000 50 = true := by decide +kernel
private theorem c142 : checkRange 22050 50 = true := by decide +kernel
private theorem c143 : checkRange 22100 50 = true := by decide +kernel
private theorem c144 : checkRange 22150 50 = true := by decide +kernel
private theorem c145 : checkRange 22200 50 = true := by decide +kernel
private theorem c146 : checkRange 22250 50 = true := by decide +kernel
private theorem c147 : checkRange 22300 50 = true := by decide +kernel
private theorem c148 : checkRange 22350 50 = true := by decide +kernel
private theorem c149 : checkRange 22400 50 = true := by decide +kernel
private theorem c150 : checkRange 22450 50 = true := by decide +kernel
private theorem c151 : checkRange 22500 50 = true := by decide +kernel
private theorem c152 : checkRange 22550 50 = true := by decide +kernel
private theorem c153 : checkRange 22600 50 = true := by decide +kernel
private theorem c154 : checkRange 22650 50 = true := by decide +kernel
private theorem c155 : checkRange 22700 50 = true := by decide +kernel
private theorem c156 : checkRange 22750 50 = true := by decide +kernel
private theorem c157 : checkRange 22800 50 = true := by decide +kernel
private theorem c158 : checkRange 22850 50 = true := by decide +kernel
private theorem c159 : checkRange 22900 50 = true := by decide +kernel
private theorem c160 : checkRange 22950 50 = true := by decide +kernel
private theorem c161 : checkRange 23000 50 = true := by decide +kernel
private theorem c162 : checkRange 23050 50 = true := by decide +kernel
private theorem c163 : checkRange 23100 50 = true := by decide +kernel
private theorem c164 : checkRange 23150 50 = true := by decide +kernel
private theorem c165 : checkRange 23200 50 = true := by decide +kernel
private theorem c166 : checkRange 23250 50 = true := by decide +kernel
private theorem c167 : checkRange 23300 50 = true := by decide +kernel
private theorem c168 : checkRange 23350 50 = true := by decide +kernel
private theorem c169 : checkRange 23400 50 = true := by decide +kernel
private theorem c170 : checkRange 23450 50 = true := by decide +kernel
private theorem c171 : checkRange 23500 50 = true := by decide +kernel
private theorem c172 : checkRange 23550 50 = true := by decide +kernel
private theorem c173 : checkRange 23600 50 = true := by decide +kernel
private theorem c174 : checkRange 23650 50 = true := by decide +kernel
private theorem c175 : checkRange 23700 50 = true := by decide +kernel
private theorem c176 : checkRange 23750 50 = true := by decide +kernel
private theorem c177 : checkRange 23800 50 = true := by decide +kernel
private theorem c178 : checkRange 23850 50 = true := by decide +kernel
private theorem c179 : checkRange 23900 50 = true := by decide +kernel
private theorem c180 : checkRange 23950 50 = true := by decide +kernel
private theorem c181 : checkRange 24000 50 = true := by decide +kernel
private theorem c182 : checkRange 24050 50 = true := by decide +kernel
private theorem c183 : checkRange 24100 50 = true := by decide +kernel
private theorem c184 : checkRange 24150 50 = true := by decide +kernel
private theorem c185 : checkRange 24200 50 = true := by decide +kernel
private theorem c186 : checkRange 24250 50 = true := by decide +kernel
private theorem c187 : checkRange 24300 50 = true := by decide +kernel
private theorem c188 : checkRange 24350 50 = true := by decide +kernel
private theorem c189 : checkRange 24400 50 = true := by decide +kernel
private theorem c190 : checkRange 24450 50 = true := by decide +kernel
private theorem c191 : checkRange 24500 50 = true := by decide +kernel
private theorem c192 : checkRange 24550 50 = true := by decide +kernel
private theorem c193 : checkRange 24600 50 = true := by decide +kernel
private theorem c194 : checkRange 24650 50 = true := by decide +kernel
private theorem c195 : checkRange 24700 50 = true := by decide +kernel
private theorem c196 : checkRange 24750 50 = true := by decide +kernel
private theorem c197 : checkRange 24800 50 = true := by decide +kernel
private theorem c198 : checkRange 24850 50 = true := by decide +kernel
private theorem c199 : checkRange 24900 50 = true := by decide +kernel
private theorem c200 : checkRange 24950 50 = true := by decide +kernel

private lemma r01 : ∀ j, 15000 ≤ j → j < 15500 → checkOne j = true :=
  (merge_range (merge_range (merge_range (checkRange_sound 50 15000 c001) (checkRange_sound 50 15050 c002)) (merge_range (checkRange_sound 50 15100 c003) (merge_range (checkRange_sound 50 15150 c004) (checkRange_sound 50 15200 c005)))) (merge_range (merge_range (checkRange_sound 50 15250 c006) (checkRange_sound 50 15300 c007)) (merge_range (checkRange_sound 50 15350 c008) (merge_range (checkRange_sound 50 15400 c009) (checkRange_sound 50 15450 c010)))))

private lemma r02 : ∀ j, 15500 ≤ j → j < 16000 → checkOne j = true :=
  (merge_range (merge_range (merge_range (checkRange_sound 50 15500 c011) (checkRange_sound 50 15550 c012)) (merge_range (checkRange_sound 50 15600 c013) (merge_range (checkRange_sound 50 15650 c014) (checkRange_sound 50 15700 c015)))) (merge_range (merge_range (checkRange_sound 50 15750 c016) (checkRange_sound 50 15800 c017)) (merge_range (checkRange_sound 50 15850 c018) (merge_range (checkRange_sound 50 15900 c019) (checkRange_sound 50 15950 c020)))))

private lemma r03 : ∀ j, 16000 ≤ j → j < 16500 → checkOne j = true :=
  (merge_range (merge_range (merge_range (checkRange_sound 50 16000 c021) (checkRange_sound 50 16050 c022)) (merge_range (checkRange_sound 50 16100 c023) (merge_range (checkRange_sound 50 16150 c024) (checkRange_sound 50 16200 c025)))) (merge_range (merge_range (checkRange_sound 50 16250 c026) (checkRange_sound 50 16300 c027)) (merge_range (checkRange_sound 50 16350 c028) (merge_range (checkRange_sound 50 16400 c029) (checkRange_sound 50 16450 c030)))))

private lemma r04 : ∀ j, 16500 ≤ j → j < 17000 → checkOne j = true :=
  (merge_range (merge_range (merge_range (checkRange_sound 50 16500 c031) (checkRange_sound 50 16550 c032)) (merge_range (checkRange_sound 50 16600 c033) (merge_range (checkRange_sound 50 16650 c034) (checkRange_sound 50 16700 c035)))) (merge_range (merge_range (checkRange_sound 50 16750 c036) (checkRange_sound 50 16800 c037)) (merge_range (checkRange_sound 50 16850 c038) (merge_range (checkRange_sound 50 16900 c039) (checkRange_sound 50 16950 c040)))))

private lemma r05 : ∀ j, 17000 ≤ j → j < 17500 → checkOne j = true :=
  (merge_range (merge_range (merge_range (checkRange_sound 50 17000 c041) (checkRange_sound 50 17050 c042)) (merge_range (checkRange_sound 50 17100 c043) (merge_range (checkRange_sound 50 17150 c044) (checkRange_sound 50 17200 c045)))) (merge_range (merge_range (checkRange_sound 50 17250 c046) (checkRange_sound 50 17300 c047)) (merge_range (checkRange_sound 50 17350 c048) (merge_range (checkRange_sound 50 17400 c049) (checkRange_sound 50 17450 c050)))))

private lemma r06 : ∀ j, 17500 ≤ j → j < 18000 → checkOne j = true :=
  (merge_range (merge_range (merge_range (checkRange_sound 50 17500 c051) (checkRange_sound 50 17550 c052)) (merge_range (checkRange_sound 50 17600 c053) (merge_range (checkRange_sound 50 17650 c054) (checkRange_sound 50 17700 c055)))) (merge_range (merge_range (checkRange_sound 50 17750 c056) (checkRange_sound 50 17800 c057)) (merge_range (checkRange_sound 50 17850 c058) (merge_range (checkRange_sound 50 17900 c059) (checkRange_sound 50 17950 c060)))))

private lemma r07 : ∀ j, 18000 ≤ j → j < 18500 → checkOne j = true :=
  (merge_range (merge_range (merge_range (checkRange_sound 50 18000 c061) (checkRange_sound 50 18050 c062)) (merge_range (checkRange_sound 50 18100 c063) (merge_range (checkRange_sound 50 18150 c064) (checkRange_sound 50 18200 c065)))) (merge_range (merge_range (checkRange_sound 50 18250 c066) (checkRange_sound 50 18300 c067)) (merge_range (checkRange_sound 50 18350 c068) (merge_range (checkRange_sound 50 18400 c069) (checkRange_sound 50 18450 c070)))))

private lemma r08 : ∀ j, 18500 ≤ j → j < 19000 → checkOne j = true :=
  (merge_range (merge_range (merge_range (checkRange_sound 50 18500 c071) (checkRange_sound 50 18550 c072)) (merge_range (checkRange_sound 50 18600 c073) (merge_range (checkRange_sound 50 18650 c074) (checkRange_sound 50 18700 c075)))) (merge_range (merge_range (checkRange_sound 50 18750 c076) (checkRange_sound 50 18800 c077)) (merge_range (checkRange_sound 50 18850 c078) (merge_range (checkRange_sound 50 18900 c079) (checkRange_sound 50 18950 c080)))))

private lemma r09 : ∀ j, 19000 ≤ j → j < 19500 → checkOne j = true :=
  (merge_range (merge_range (merge_range (checkRange_sound 50 19000 c081) (checkRange_sound 50 19050 c082)) (merge_range (checkRange_sound 50 19100 c083) (merge_range (checkRange_sound 50 19150 c084) (checkRange_sound 50 19200 c085)))) (merge_range (merge_range (checkRange_sound 50 19250 c086) (checkRange_sound 50 19300 c087)) (merge_range (checkRange_sound 50 19350 c088) (merge_range (checkRange_sound 50 19400 c089) (checkRange_sound 50 19450 c090)))))

private lemma r10 : ∀ j, 19500 ≤ j → j < 20000 → checkOne j = true :=
  (merge_range (merge_range (merge_range (checkRange_sound 50 19500 c091) (checkRange_sound 50 19550 c092)) (merge_range (checkRange_sound 50 19600 c093) (merge_range (checkRange_sound 50 19650 c094) (checkRange_sound 50 19700 c095)))) (merge_range (merge_range (checkRange_sound 50 19750 c096) (checkRange_sound 50 19800 c097)) (merge_range (checkRange_sound 50 19850 c098) (merge_range (checkRange_sound 50 19900 c099) (checkRange_sound 50 19950 c100)))))

private lemma r11 : ∀ j, 20000 ≤ j → j < 20500 → checkOne j = true :=
  (merge_range (merge_range (merge_range (checkRange_sound 50 20000 c101) (checkRange_sound 50 20050 c102)) (merge_range (checkRange_sound 50 20100 c103) (merge_range (checkRange_sound 50 20150 c104) (checkRange_sound 50 20200 c105)))) (merge_range (merge_range (checkRange_sound 50 20250 c106) (checkRange_sound 50 20300 c107)) (merge_range (checkRange_sound 50 20350 c108) (merge_range (checkRange_sound 50 20400 c109) (checkRange_sound 50 20450 c110)))))

private lemma r12 : ∀ j, 20500 ≤ j → j < 21000 → checkOne j = true :=
  (merge_range (merge_range (merge_range (checkRange_sound 50 20500 c111) (checkRange_sound 50 20550 c112)) (merge_range (checkRange_sound 50 20600 c113) (merge_range (checkRange_sound 50 20650 c114) (checkRange_sound 50 20700 c115)))) (merge_range (merge_range (checkRange_sound 50 20750 c116) (checkRange_sound 50 20800 c117)) (merge_range (checkRange_sound 50 20850 c118) (merge_range (checkRange_sound 50 20900 c119) (checkRange_sound 50 20950 c120)))))

private lemma r13 : ∀ j, 21000 ≤ j → j < 21500 → checkOne j = true :=
  (merge_range (merge_range (merge_range (checkRange_sound 50 21000 c121) (checkRange_sound 50 21050 c122)) (merge_range (checkRange_sound 50 21100 c123) (merge_range (checkRange_sound 50 21150 c124) (checkRange_sound 50 21200 c125)))) (merge_range (merge_range (checkRange_sound 50 21250 c126) (checkRange_sound 50 21300 c127)) (merge_range (checkRange_sound 50 21350 c128) (merge_range (checkRange_sound 50 21400 c129) (checkRange_sound 50 21450 c130)))))

private lemma r14 : ∀ j, 21500 ≤ j → j < 22000 → checkOne j = true :=
  (merge_range (merge_range (merge_range (checkRange_sound 50 21500 c131) (checkRange_sound 50 21550 c132)) (merge_range (checkRange_sound 50 21600 c133) (merge_range (checkRange_sound 50 21650 c134) (checkRange_sound 50 21700 c135)))) (merge_range (merge_range (checkRange_sound 50 21750 c136) (checkRange_sound 50 21800 c137)) (merge_range (checkRange_sound 50 21850 c138) (merge_range (checkRange_sound 50 21900 c139) (checkRange_sound 50 21950 c140)))))

private lemma r15 : ∀ j, 22000 ≤ j → j < 22500 → checkOne j = true :=
  (merge_range (merge_range (merge_range (checkRange_sound 50 22000 c141) (checkRange_sound 50 22050 c142)) (merge_range (checkRange_sound 50 22100 c143) (merge_range (checkRange_sound 50 22150 c144) (checkRange_sound 50 22200 c145)))) (merge_range (merge_range (checkRange_sound 50 22250 c146) (checkRange_sound 50 22300 c147)) (merge_range (checkRange_sound 50 22350 c148) (merge_range (checkRange_sound 50 22400 c149) (checkRange_sound 50 22450 c150)))))

private lemma r16 : ∀ j, 22500 ≤ j → j < 23000 → checkOne j = true :=
  (merge_range (merge_range (merge_range (checkRange_sound 50 22500 c151) (checkRange_sound 50 22550 c152)) (merge_range (checkRange_sound 50 22600 c153) (merge_range (checkRange_sound 50 22650 c154) (checkRange_sound 50 22700 c155)))) (merge_range (merge_range (checkRange_sound 50 22750 c156) (checkRange_sound 50 22800 c157)) (merge_range (checkRange_sound 50 22850 c158) (merge_range (checkRange_sound 50 22900 c159) (checkRange_sound 50 22950 c160)))))

private lemma r17 : ∀ j, 23000 ≤ j → j < 23500 → checkOne j = true :=
  (merge_range (merge_range (merge_range (checkRange_sound 50 23000 c161) (checkRange_sound 50 23050 c162)) (merge_range (checkRange_sound 50 23100 c163) (merge_range (checkRange_sound 50 23150 c164) (checkRange_sound 50 23200 c165)))) (merge_range (merge_range (checkRange_sound 50 23250 c166) (checkRange_sound 50 23300 c167)) (merge_range (checkRange_sound 50 23350 c168) (merge_range (checkRange_sound 50 23400 c169) (checkRange_sound 50 23450 c170)))))

private lemma r18 : ∀ j, 23500 ≤ j → j < 24000 → checkOne j = true :=
  (merge_range (merge_range (merge_range (checkRange_sound 50 23500 c171) (checkRange_sound 50 23550 c172)) (merge_range (checkRange_sound 50 23600 c173) (merge_range (checkRange_sound 50 23650 c174) (checkRange_sound 50 23700 c175)))) (merge_range (merge_range (checkRange_sound 50 23750 c176) (checkRange_sound 50 23800 c177)) (merge_range (checkRange_sound 50 23850 c178) (merge_range (checkRange_sound 50 23900 c179) (checkRange_sound 50 23950 c180)))))

private lemma r19 : ∀ j, 24000 ≤ j → j < 24500 → checkOne j = true :=
  (merge_range (merge_range (merge_range (checkRange_sound 50 24000 c181) (checkRange_sound 50 24050 c182)) (merge_range (checkRange_sound 50 24100 c183) (merge_range (checkRange_sound 50 24150 c184) (checkRange_sound 50 24200 c185)))) (merge_range (merge_range (checkRange_sound 50 24250 c186) (checkRange_sound 50 24300 c187)) (merge_range (checkRange_sound 50 24350 c188) (merge_range (checkRange_sound 50 24400 c189) (checkRange_sound 50 24450 c190)))))

private lemma r20 : ∀ j, 24500 ≤ j → j < 25000 → checkOne j = true :=
  (merge_range (merge_range (merge_range (checkRange_sound 50 24500 c191) (checkRange_sound 50 24550 c192)) (merge_range (checkRange_sound 50 24600 c193) (merge_range (checkRange_sound 50 24650 c194) (checkRange_sound 50 24700 c195)))) (merge_range (merge_range (checkRange_sound 50 24750 c196) (checkRange_sound 50 24800 c197)) (merge_range (checkRange_sound 50 24850 c198) (merge_range (checkRange_sound 50 24900 c199) (checkRange_sound 50 24950 c200)))))

private lemma checkOne_all (j : ℕ) (hj1 : 15000 ≤ j) (hj2 : j < 25000) : checkOne j = true :=
  (merge_range (merge_range (merge_range (merge_range r01 r02) (merge_range r03 (merge_range r04 r05))) (merge_range (merge_range r06 r07) (merge_range r08 (merge_range r09 r10)))) (merge_range (merge_range (merge_range r11 r12) (merge_range r13 (merge_range r14 r15))) (merge_range (merge_range r16 r17) (merge_range r18 (merge_range r19 r20))))) j hj1 hj2

private lemma mod_eq_sub_one_of_dvd_add_one {a M : ℕ} (hM : 1 < M) (ha : 1 ≤ a)
    (hdvd : M ∣ a + 1) : a % M = M - 1 := by
  obtain ⟨t, ht⟩ := hdvd
  have ht1 : 1 ≤ t := by
    by_contra h0
    have : t = 0 := by omega
    rw [this, mul_zero] at ht
    omega
  have h1 : a = (M - 1) + M * (t - 1) := by
    have : M * t = M + M * (t - 1) := by
      conv_lhs => rw [show t = 1 + (t - 1) by omega]
      ring
    omega
  rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]

theorem h1_main : OMA.R_mo_470571_R1_H3_R1_H2_R1_H3_R1_H4_R1.H1 := by
  intro m hm1 hm2 hodd hp hdvd
  obtain ⟨j, hj⟩ := hodd
  have hmj : m = 2 * j + 1 := by omega
  have hj1 : 15000 ≤ j := by omega
  have hj2 : j < 25000 := by omega
  have hchk := checkOne_all j hj1 hj2
  simp only [checkOne] at hchk
  have heq_m4 : (2 * j + 1) * (2 * j + 1) * ((2 * j + 1) * (2 * j + 1)) = m ^ 4 := by
    rw [hmj]
    ring
  have heq_p : 16 * m ^ 4 + 1 = (2 * m) ^ 4 + 1 := by ring
  rw [heq_m4, heq_p] at hchk
  set p : ℕ := (2 * m) ^ 4 + 1
  have hp_big : 1697 < p := by
    have h1 : 30000 ^ 4 ≤ m ^ 4 := Nat.pow_le_pow_left (by omega) 4
    have h2 : 1697 < 16 * 30000 ^ 4 := by decide +kernel
    have h3 : p = 16 * m ^ 4 + 1 := by simp only [p]; ring
    omega
  have hexp : m ^ 4 < 2 ^ 63 := by
    have h1 : m ^ 4 ≤ 50000 ^ 4 := Nat.pow_le_pow_left hm2 4
    have h2 : 50000 ^ 4 < 2 ^ 63 := by decide +kernel
    omega
  have hp1 : 1 < p := by omega
  have hpp1 : 1 < p * p :=
    calc 1 < p := hp1
      _ = p * 1 := (mul_one p).symm
      _ ≤ p * p := Nat.mul_le_mul_left p (by omega)
  have hpow16 : 2 ^ (4 * m ^ 4) = 16 ^ (m ^ 4) := by
    rw [pow_mul]
    norm_num
  rw [hpow16] at hdvd
  have h16_ge1 : 1 ≤ 16 ^ (m ^ 4) := Nat.one_le_pow (m ^ 4) 16 (by decide)
  have hp1_eq : 16 * m ^ 4 = p - 1 := by
    have : p = 16 * m ^ 4 + 1 := by simp only [p]; ring
    omega
  cases hsf : hasSmallFactor p smallPrimes
  · rw [hsf] at hchk
    cases hf1 : Nat.beq (powModAux p 63 16 (m ^ 4) 1) (16 * m ^ 4)
    · have hpow1 : powModAux p 63 16 (m ^ 4) 1 = 16 ^ (m ^ 4) % p :=
        powModAux_eq_mod p 16 (m ^ 4) hp1 hexp
      have hpdvd : p ∣ 16 ^ (m ^ 4) + 1 := dvd_trans (dvd_pow_self p (by decide)) hdvd
      have hmod1 : 16 ^ (m ^ 4) % p = p - 1 := mod_eq_sub_one_of_dvd_add_one hp1 h16_ge1 hpdvd
      rw [hpow1, hmod1, ← hp1_eq] at hf1
      simp [Nat.beq_refl] at hf1
    · rw [hf1] at hchk
      cases hf2 : Nat.beq (powModAux (p * p) 63 16 (m ^ 4) 1) (p * p - 1)
      · have hpow2 : powModAux (p * p) 63 16 (m ^ 4) 1 = 16 ^ (m ^ 4) % (p * p) :=
          powModAux_eq_mod (p * p) 16 (m ^ 4) hpp1 hexp
        have hpdvd2 : p * p ∣ 16 ^ (m ^ 4) + 1 := by simpa [sq] using hdvd
        have hmod2 : 16 ^ (m ^ 4) % (p * p) = p * p - 1 :=
          mod_eq_sub_one_of_dvd_add_one hpp1 h16_ge1 hpdvd2
        rw [hpow2, hmod2] at hf2
        simp [Nat.beq_refl] at hf2
      · rw [hf2] at hchk
        exact Bool.noConfusion hchk
  · have hnotp : ¬ p.Prime :=
      hasSmallFactor_sound p smallPrimes (fun q hq => by
        have hb := smallPrimes_bounds q hq
        exact ⟨hb.1, by omega⟩) hsf
    exact hnotp hp

end OMA.P_mo_470571_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1

theorem OMA.solution : OMA.R_mo_470571_R1_H3_R1_H2_R1_H3_R1_H4_R1.H1 :=
  OMA.P_mo_470571_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1.h1_main
