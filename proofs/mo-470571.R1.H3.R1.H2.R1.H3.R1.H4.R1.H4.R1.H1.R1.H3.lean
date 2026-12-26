import OMAReductions.R_mo_470571_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy
-- Kernel-checked proof of mo-470571.R1.H3.R1.H2.R1.H3.R1.H4.R1.H4.R1.H1.R1.H3:
-- No prime p = (2*m)^4 + 1 with odd m in 84000 < m <= 100000 satisfies p^2 | 2^(4*m^4) + 1.

namespace OMA.P_mo_470571_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3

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
    subst h0; simp [powModAux]
  | fuel + 1, base, exp, acc, hexp => by
    simp only [powModAux]
    cases hzero : Nat.beq exp 0
    · have hhalf : exp / 2 < 2 ^ fuel := by rw [Nat.pow_succ] at hexp; omega
      rw [powModAux_mod M fuel ((base * base) % M) (exp / 2) _ hhalf]
      have hsq : ((base * base) % M) ^ (exp / 2) % M = base ^ (2 * (exp / 2)) % M := by
        rw [← Nat.pow_mod, ← sq, ← pow_mul]
      cases hodd : Nat.beq (exp % 2) 1
      · have hmod0 : exp % 2 = 0 := by
          have hne : exp % 2 ≠ 1 := by intro h; rw [h] at hodd; exact Bool.noConfusion hodd
          omega
        have hexp_eq : 2 * (exp / 2) = exp := by omega
        calc (acc * ((base * base) % M) ^ (exp / 2)) % M
            = ((acc % M) * (((base * base) % M) ^ (exp / 2) % M)) % M := by rw [Nat.mul_mod]
          _ = ((acc % M) * (base ^ (2 * (exp / 2)) % M)) % M := by rw [hsq]
          _ = (acc * base ^ (2 * (exp / 2))) % M := by rw [← Nat.mul_mod]
          _ = (acc * base ^ exp) % M := by rw [hexp_eq]
      · have hmod1 : exp % 2 = 1 := Nat.eq_of_beq_eq_true hodd
        have hexp_eq : 2 * (exp / 2) + 1 = exp := by omega
        calc ((acc * base) % M * ((base * base) % M) ^ (exp / 2)) % M
            = ((((acc * base) % M) % M) * (((base * base) % M) ^ (exp / 2) % M)) % M := by rw [Nat.mul_mod]
          _ = (((acc * base) % M) * (base ^ (2 * (exp / 2)) % M)) % M := by rw [Nat.mod_mod, hsq]
          _ = ((acc * base) * base ^ (2 * (exp / 2))) % M := by rw [← Nat.mul_mod]
          _ = (acc * (base ^ (2 * (exp / 2)) * base)) % M := by ring_nf
          _ = (acc * base ^ (2 * (exp / 2) + 1)) % M := by rw [pow_succ]
          _ = (acc * base ^ exp) % M := by rw [hexp_eq]
    · have h0 : exp = 0 := Nat.eq_of_beq_eq_true hzero
      subst h0; simp

private lemma powModAux_eq_mod (M base exp : ℕ) (hM : 1 < M) (hexp : exp < 2 ^ 67) :
    powModAux M 67 base exp 1 = base ^ exp % M := by
  have hlt : powModAux M 67 base exp 1 < M := powModAux_lt M (by omega) 67 base exp 1 hM
  have hmod := powModAux_mod M 67 base exp 1 hexp
  rw [Nat.mod_eq_of_lt hlt, one_mul] at hmod
  exact hmod

private def smallPrimes : List ℕ :=
  [17, 41, 73, 89, 97, 113, 137, 193, 233, 241, 257, 281, 313, 337, 353, 401,
   409, 433, 449, 457, 521, 569, 577, 593, 601, 617, 641, 673, 761, 769, 809, 857,
   881, 929, 937, 953, 977, 1009, 1033, 1049, 1097, 1129, 1153, 1193, 1201, 1217, 1249, 1289,
   1297, 1321, 1361, 1409, 1433, 1481, 1489, 1553, 1601, 1609, 1657, 1697, 1721, 1753, 1777, 1801,
   1873, 1889, 1913, 1993, 2017, 2081, 2089, 2113, 2129, 2137, 2153, 2161, 2273, 2281, 2297, 2377]

private def divP (m q : ℕ) : Bool :=
  let r := (2 * m) % q
  let r2 := (r * r) % q
  Nat.beq ((r2 * r2 + 1) % q) 0

private lemma divP_sound (m q : ℕ) (h : divP m q = true) : q ∣ (2 * m) ^ 4 + 1 := by
  simp only [divP] at h
  have h0 : ((((2 * m) % q * ((2 * m) % q)) % q * (((2 * m) % q * ((2 * m) % q)) % q) + 1) % q) = 0 :=
    Nat.eq_of_beq_eq_true h
  have hr2 : ((2 * m) % q * ((2 * m) % q)) % q = (2 * m) ^ 2 % q := by rw [← Nat.mul_mod, ← sq]
  rw [hr2] at h0
  have hr4 : ((2 * m) ^ 2 % q * ((2 * m) ^ 2 % q)) % q = (2 * m) ^ 4 % q := by
    rw [← Nat.mul_mod]; congr 1; ring
  have hmod : ((2 * m) ^ 4 + 1) % q = 0 := by
    rw [Nat.add_mod, ← hr4, ← Nat.add_mod]; exact h0
  exact Nat.dvd_of_mod_eq_zero hmod

private def hasSmallFactor (m : ℕ) : List ℕ → Bool
  | [] => false
  | q :: qs =>
    match divP m q with
    | true => true
    | false => hasSmallFactor m qs

private lemma hasSmallFactor_sound (m : ℕ) :
    ∀ qs : List ℕ, (∀ q ∈ qs, 1 < q ∧ q < (2 * m) ^ 4 + 1) →
      hasSmallFactor m qs = true → ¬ ((2 * m) ^ 4 + 1).Prime
  | [], _, h => by simp [hasSmallFactor] at h
  | q :: qs, hqs, h => by
    simp only [hasSmallFactor] at h
    cases hd : divP m q
    · rw [hd] at h
      exact hasSmallFactor_sound m qs (fun x hx => hqs x (List.mem_cons_of_mem q hx)) h
    · have hdvd : q ∣ (2 * m) ^ 4 + 1 := divP_sound m q hd
      have hq := hqs q (List.mem_cons_self ..)
      intro hp
      rcases hp.eq_one_or_self_of_dvd q hdvd with h1 | h2 <;> omega

private lemma smallPrimes_bounds : ∀ q ∈ smallPrimes, 1 < q ∧ q ≤ 2377 := by
  decide +kernel

private def checkOne (j : ℕ) : Bool :=
  let m := 2 * j + 1
  match hasSmallFactor m smallPrimes with
  | true => true
  | false =>
    let m2 := m * m
    let m4 := m2 * m2
    let p := 16 * m4 + 1
    match Nat.beq (powModAux p 67 16 m4 1) (16 * m4) with
    | false => true
    | true =>
      match Nat.beq (powModAux (p * p) 67 16 m4 1) (p * p - 1) with
      | false => true
      | true => false

private def checkRange : ℕ → ℕ → Bool
  | 0, _ => true
  | n + 1, start =>
    match checkOne start with
    | true => checkRange n (start + 1)
    | false => false

private lemma checkRange_sound :
    ∀ n start : ℕ, checkRange n start = true → ∀ j : ℕ, start ≤ j → j < start + n → checkOne j = true
  | 0, _, _, _, h1, h2 => by omega
  | n + 1, start, h, j, h1, h2 => by
    simp only [checkRange] at h
    cases hc : checkOne start
    · rw [hc] at h; exact Bool.noConfusion h
    · rw [hc] at h
      by_cases hj : j = start
      · rwa [hj]
      · exact checkRange_sound n (start + 1) h j (by omega) (by omega)

private lemma merge_range {a b c : ℕ}
    (h1 : ∀ j, a ≤ j → j < b → checkOne j = true)
    (h2 : ∀ j, b ≤ j → j < c → checkOne j = true) :
    ∀ j, a ≤ j → j < c → checkOne j = true := by
  intro j hja hjc
  by_cases hjb : j < b
  · exact h1 j hja hjb
  · exact h2 j (by omega) hjc

private theorem c001 : checkRange 50 42000 = true := by decide +kernel
private theorem c002 : checkRange 50 42050 = true := by decide +kernel
private theorem c003 : checkRange 50 42100 = true := by decide +kernel
private theorem c004 : checkRange 50 42150 = true := by decide +kernel
private theorem c005 : checkRange 50 42200 = true := by decide +kernel
private theorem c006 : checkRange 50 42250 = true := by decide +kernel
private theorem c007 : checkRange 50 42300 = true := by decide +kernel
private theorem c008 : checkRange 50 42350 = true := by decide +kernel
private theorem c009 : checkRange 50 42400 = true := by decide +kernel
private theorem c010 : checkRange 50 42450 = true := by decide +kernel
private theorem c011 : checkRange 50 42500 = true := by decide +kernel
private theorem c012 : checkRange 50 42550 = true := by decide +kernel
private theorem c013 : checkRange 50 42600 = true := by decide +kernel
private theorem c014 : checkRange 50 42650 = true := by decide +kernel
private theorem c015 : checkRange 50 42700 = true := by decide +kernel
private theorem c016 : checkRange 50 42750 = true := by decide +kernel
private theorem c017 : checkRange 50 42800 = true := by decide +kernel
private theorem c018 : checkRange 50 42850 = true := by decide +kernel
private theorem c019 : checkRange 50 42900 = true := by decide +kernel
private theorem c020 : checkRange 50 42950 = true := by decide +kernel
private theorem c021 : checkRange 50 43000 = true := by decide +kernel
private theorem c022 : checkRange 50 43050 = true := by decide +kernel
private theorem c023 : checkRange 50 43100 = true := by decide +kernel
private theorem c024 : checkRange 50 43150 = true := by decide +kernel
private theorem c025 : checkRange 50 43200 = true := by decide +kernel
private theorem c026 : checkRange 50 43250 = true := by decide +kernel
private theorem c027 : checkRange 50 43300 = true := by decide +kernel
private theorem c028 : checkRange 50 43350 = true := by decide +kernel
private theorem c029 : checkRange 50 43400 = true := by decide +kernel
private theorem c030 : checkRange 50 43450 = true := by decide +kernel
private theorem c031 : checkRange 50 43500 = true := by decide +kernel
private theorem c032 : checkRange 50 43550 = true := by decide +kernel
private theorem c033 : checkRange 50 43600 = true := by decide +kernel
private theorem c034 : checkRange 50 43650 = true := by decide +kernel
private theorem c035 : checkRange 50 43700 = true := by decide +kernel
private theorem c036 : checkRange 50 43750 = true := by decide +kernel
private theorem c037 : checkRange 50 43800 = true := by decide +kernel
private theorem c038 : checkRange 50 43850 = true := by decide +kernel
private theorem c039 : checkRange 50 43900 = true := by decide +kernel
private theorem c040 : checkRange 50 43950 = true := by decide +kernel
private theorem c041 : checkRange 50 44000 = true := by decide +kernel
private theorem c042 : checkRange 50 44050 = true := by decide +kernel
private theorem c043 : checkRange 50 44100 = true := by decide +kernel
private theorem c044 : checkRange 50 44150 = true := by decide +kernel
private theorem c045 : checkRange 50 44200 = true := by decide +kernel
private theorem c046 : checkRange 50 44250 = true := by decide +kernel
private theorem c047 : checkRange 50 44300 = true := by decide +kernel
private theorem c048 : checkRange 50 44350 = true := by decide +kernel
private theorem c049 : checkRange 50 44400 = true := by decide +kernel
private theorem c050 : checkRange 50 44450 = true := by decide +kernel
private theorem c051 : checkRange 50 44500 = true := by decide +kernel
private theorem c052 : checkRange 50 44550 = true := by decide +kernel
private theorem c053 : checkRange 50 44600 = true := by decide +kernel
private theorem c054 : checkRange 50 44650 = true := by decide +kernel
private theorem c055 : checkRange 50 44700 = true := by decide +kernel
private theorem c056 : checkRange 50 44750 = true := by decide +kernel
private theorem c057 : checkRange 50 44800 = true := by decide +kernel
private theorem c058 : checkRange 50 44850 = true := by decide +kernel
private theorem c059 : checkRange 50 44900 = true := by decide +kernel
private theorem c060 : checkRange 50 44950 = true := by decide +kernel
private theorem c061 : checkRange 50 45000 = true := by decide +kernel
private theorem c062 : checkRange 50 45050 = true := by decide +kernel
private theorem c063 : checkRange 50 45100 = true := by decide +kernel
private theorem c064 : checkRange 50 45150 = true := by decide +kernel
private theorem c065 : checkRange 50 45200 = true := by decide +kernel
private theorem c066 : checkRange 50 45250 = true := by decide +kernel
private theorem c067 : checkRange 50 45300 = true := by decide +kernel
private theorem c068 : checkRange 50 45350 = true := by decide +kernel
private theorem c069 : checkRange 50 45400 = true := by decide +kernel
private theorem c070 : checkRange 50 45450 = true := by decide +kernel
private theorem c071 : checkRange 50 45500 = true := by decide +kernel
private theorem c072 : checkRange 50 45550 = true := by decide +kernel
private theorem c073 : checkRange 50 45600 = true := by decide +kernel
private theorem c074 : checkRange 50 45650 = true := by decide +kernel
private theorem c075 : checkRange 50 45700 = true := by decide +kernel
private theorem c076 : checkRange 50 45750 = true := by decide +kernel
private theorem c077 : checkRange 50 45800 = true := by decide +kernel
private theorem c078 : checkRange 50 45850 = true := by decide +kernel
private theorem c079 : checkRange 50 45900 = true := by decide +kernel
private theorem c080 : checkRange 50 45950 = true := by decide +kernel
private theorem c081 : checkRange 50 46000 = true := by decide +kernel
private theorem c082 : checkRange 50 46050 = true := by decide +kernel
private theorem c083 : checkRange 50 46100 = true := by decide +kernel
private theorem c084 : checkRange 50 46150 = true := by decide +kernel
private theorem c085 : checkRange 50 46200 = true := by decide +kernel
private theorem c086 : checkRange 50 46250 = true := by decide +kernel
private theorem c087 : checkRange 50 46300 = true := by decide +kernel
private theorem c088 : checkRange 50 46350 = true := by decide +kernel
private theorem c089 : checkRange 50 46400 = true := by decide +kernel
private theorem c090 : checkRange 50 46450 = true := by decide +kernel
private theorem c091 : checkRange 50 46500 = true := by decide +kernel
private theorem c092 : checkRange 50 46550 = true := by decide +kernel
private theorem c093 : checkRange 50 46600 = true := by decide +kernel
private theorem c094 : checkRange 50 46650 = true := by decide +kernel
private theorem c095 : checkRange 50 46700 = true := by decide +kernel
private theorem c096 : checkRange 50 46750 = true := by decide +kernel
private theorem c097 : checkRange 50 46800 = true := by decide +kernel
private theorem c098 : checkRange 50 46850 = true := by decide +kernel
private theorem c099 : checkRange 50 46900 = true := by decide +kernel
private theorem c100 : checkRange 50 46950 = true := by decide +kernel
private theorem c101 : checkRange 50 47000 = true := by decide +kernel
private theorem c102 : checkRange 50 47050 = true := by decide +kernel
private theorem c103 : checkRange 50 47100 = true := by decide +kernel
private theorem c104 : checkRange 50 47150 = true := by decide +kernel
private theorem c105 : checkRange 50 47200 = true := by decide +kernel
private theorem c106 : checkRange 50 47250 = true := by decide +kernel
private theorem c107 : checkRange 50 47300 = true := by decide +kernel
private theorem c108 : checkRange 50 47350 = true := by decide +kernel
private theorem c109 : checkRange 50 47400 = true := by decide +kernel
private theorem c110 : checkRange 50 47450 = true := by decide +kernel
private theorem c111 : checkRange 50 47500 = true := by decide +kernel
private theorem c112 : checkRange 50 47550 = true := by decide +kernel
private theorem c113 : checkRange 50 47600 = true := by decide +kernel
private theorem c114 : checkRange 50 47650 = true := by decide +kernel
private theorem c115 : checkRange 50 47700 = true := by decide +kernel
private theorem c116 : checkRange 50 47750 = true := by decide +kernel
private theorem c117 : checkRange 50 47800 = true := by decide +kernel
private theorem c118 : checkRange 50 47850 = true := by decide +kernel
private theorem c119 : checkRange 50 47900 = true := by decide +kernel
private theorem c120 : checkRange 50 47950 = true := by decide +kernel
private theorem c121 : checkRange 50 48000 = true := by decide +kernel
private theorem c122 : checkRange 50 48050 = true := by decide +kernel
private theorem c123 : checkRange 50 48100 = true := by decide +kernel
private theorem c124 : checkRange 50 48150 = true := by decide +kernel
private theorem c125 : checkRange 50 48200 = true := by decide +kernel
private theorem c126 : checkRange 50 48250 = true := by decide +kernel
private theorem c127 : checkRange 50 48300 = true := by decide +kernel
private theorem c128 : checkRange 50 48350 = true := by decide +kernel
private theorem c129 : checkRange 50 48400 = true := by decide +kernel
private theorem c130 : checkRange 50 48450 = true := by decide +kernel
private theorem c131 : checkRange 50 48500 = true := by decide +kernel
private theorem c132 : checkRange 50 48550 = true := by decide +kernel
private theorem c133 : checkRange 50 48600 = true := by decide +kernel
private theorem c134 : checkRange 50 48650 = true := by decide +kernel
private theorem c135 : checkRange 50 48700 = true := by decide +kernel
private theorem c136 : checkRange 50 48750 = true := by decide +kernel
private theorem c137 : checkRange 50 48800 = true := by decide +kernel
private theorem c138 : checkRange 50 48850 = true := by decide +kernel
private theorem c139 : checkRange 50 48900 = true := by decide +kernel
private theorem c140 : checkRange 50 48950 = true := by decide +kernel
private theorem c141 : checkRange 50 49000 = true := by decide +kernel
private theorem c142 : checkRange 50 49050 = true := by decide +kernel
private theorem c143 : checkRange 50 49100 = true := by decide +kernel
private theorem c144 : checkRange 50 49150 = true := by decide +kernel
private theorem c145 : checkRange 50 49200 = true := by decide +kernel
private theorem c146 : checkRange 50 49250 = true := by decide +kernel
private theorem c147 : checkRange 50 49300 = true := by decide +kernel
private theorem c148 : checkRange 50 49350 = true := by decide +kernel
private theorem c149 : checkRange 50 49400 = true := by decide +kernel
private theorem c150 : checkRange 50 49450 = true := by decide +kernel
private theorem c151 : checkRange 50 49500 = true := by decide +kernel
private theorem c152 : checkRange 50 49550 = true := by decide +kernel
private theorem c153 : checkRange 50 49600 = true := by decide +kernel
private theorem c154 : checkRange 50 49650 = true := by decide +kernel
private theorem c155 : checkRange 50 49700 = true := by decide +kernel
private theorem c156 : checkRange 50 49750 = true := by decide +kernel
private theorem c157 : checkRange 50 49800 = true := by decide +kernel
private theorem c158 : checkRange 50 49850 = true := by decide +kernel
private theorem c159 : checkRange 50 49900 = true := by decide +kernel
private theorem c160 : checkRange 50 49950 = true := by decide +kernel

private lemma r01 : ∀ j, 42000 ≤ j → j < 42500 → checkOne j = true :=
  (merge_range (merge_range (merge_range (checkRange_sound 50 42000 c001) (checkRange_sound 50 42050 c002)) (merge_range (checkRange_sound 50 42100 c003) (merge_range (checkRange_sound 50 42150 c004) (checkRange_sound 50 42200 c005)))) (merge_range (merge_range (checkRange_sound 50 42250 c006) (checkRange_sound 50 42300 c007)) (merge_range (checkRange_sound 50 42350 c008) (merge_range (checkRange_sound 50 42400 c009) (checkRange_sound 50 42450 c010)))))

private lemma r02 : ∀ j, 42500 ≤ j → j < 43000 → checkOne j = true :=
  (merge_range (merge_range (merge_range (checkRange_sound 50 42500 c011) (checkRange_sound 50 42550 c012)) (merge_range (checkRange_sound 50 42600 c013) (merge_range (checkRange_sound 50 42650 c014) (checkRange_sound 50 42700 c015)))) (merge_range (merge_range (checkRange_sound 50 42750 c016) (checkRange_sound 50 42800 c017)) (merge_range (checkRange_sound 50 42850 c018) (merge_range (checkRange_sound 50 42900 c019) (checkRange_sound 50 42950 c020)))))

private lemma r03 : ∀ j, 43000 ≤ j → j < 43500 → checkOne j = true :=
  (merge_range (merge_range (merge_range (checkRange_sound 50 43000 c021) (checkRange_sound 50 43050 c022)) (merge_range (checkRange_sound 50 43100 c023) (merge_range (checkRange_sound 50 43150 c024) (checkRange_sound 50 43200 c025)))) (merge_range (merge_range (checkRange_sound 50 43250 c026) (checkRange_sound 50 43300 c027)) (merge_range (checkRange_sound 50 43350 c028) (merge_range (checkRange_sound 50 43400 c029) (checkRange_sound 50 43450 c030)))))

private lemma r04 : ∀ j, 43500 ≤ j → j < 44000 → checkOne j = true :=
  (merge_range (merge_range (merge_range (checkRange_sound 50 43500 c031) (checkRange_sound 50 43550 c032)) (merge_range (checkRange_sound 50 43600 c033) (merge_range (checkRange_sound 50 43650 c034) (checkRange_sound 50 43700 c035)))) (merge_range (merge_range (checkRange_sound 50 43750 c036) (checkRange_sound 50 43800 c037)) (merge_range (checkRange_sound 50 43850 c038) (merge_range (checkRange_sound 50 43900 c039) (checkRange_sound 50 43950 c040)))))

private lemma r05 : ∀ j, 44000 ≤ j → j < 44500 → checkOne j = true :=
  (merge_range (merge_range (merge_range (checkRange_sound 50 44000 c041) (checkRange_sound 50 44050 c042)) (merge_range (checkRange_sound 50 44100 c043) (merge_range (checkRange_sound 50 44150 c044) (checkRange_sound 50 44200 c045)))) (merge_range (merge_range (checkRange_sound 50 44250 c046) (checkRange_sound 50 44300 c047)) (merge_range (checkRange_sound 50 44350 c048) (merge_range (checkRange_sound 50 44400 c049) (checkRange_sound 50 44450 c050)))))

private lemma r06 : ∀ j, 44500 ≤ j → j < 45000 → checkOne j = true :=
  (merge_range (merge_range (merge_range (checkRange_sound 50 44500 c051) (checkRange_sound 50 44550 c052)) (merge_range (checkRange_sound 50 44600 c053) (merge_range (checkRange_sound 50 44650 c054) (checkRange_sound 50 44700 c055)))) (merge_range (merge_range (checkRange_sound 50 44750 c056) (checkRange_sound 50 44800 c057)) (merge_range (checkRange_sound 50 44850 c058) (merge_range (checkRange_sound 50 44900 c059) (checkRange_sound 50 44950 c060)))))

private lemma r07 : ∀ j, 45000 ≤ j → j < 45500 → checkOne j = true :=
  (merge_range (merge_range (merge_range (checkRange_sound 50 45000 c061) (checkRange_sound 50 45050 c062)) (merge_range (checkRange_sound 50 45100 c063) (merge_range (checkRange_sound 50 45150 c064) (checkRange_sound 50 45200 c065)))) (merge_range (merge_range (checkRange_sound 50 45250 c066) (checkRange_sound 50 45300 c067)) (merge_range (checkRange_sound 50 45350 c068) (merge_range (checkRange_sound 50 45400 c069) (checkRange_sound 50 45450 c070)))))

private lemma r08 : ∀ j, 45500 ≤ j → j < 46000 → checkOne j = true :=
  (merge_range (merge_range (merge_range (checkRange_sound 50 45500 c071) (checkRange_sound 50 45550 c072)) (merge_range (checkRange_sound 50 45600 c073) (merge_range (checkRange_sound 50 45650 c074) (checkRange_sound 50 45700 c075)))) (merge_range (merge_range (checkRange_sound 50 45750 c076) (checkRange_sound 50 45800 c077)) (merge_range (checkRange_sound 50 45850 c078) (merge_range (checkRange_sound 50 45900 c079) (checkRange_sound 50 45950 c080)))))

private lemma r09 : ∀ j, 46000 ≤ j → j < 46500 → checkOne j = true :=
  (merge_range (merge_range (merge_range (checkRange_sound 50 46000 c081) (checkRange_sound 50 46050 c082)) (merge_range (checkRange_sound 50 46100 c083) (merge_range (checkRange_sound 50 46150 c084) (checkRange_sound 50 46200 c085)))) (merge_range (merge_range (checkRange_sound 50 46250 c086) (checkRange_sound 50 46300 c087)) (merge_range (checkRange_sound 50 46350 c088) (merge_range (checkRange_sound 50 46400 c089) (checkRange_sound 50 46450 c090)))))

private lemma r10 : ∀ j, 46500 ≤ j → j < 47000 → checkOne j = true :=
  (merge_range (merge_range (merge_range (checkRange_sound 50 46500 c091) (checkRange_sound 50 46550 c092)) (merge_range (checkRange_sound 50 46600 c093) (merge_range (checkRange_sound 50 46650 c094) (checkRange_sound 50 46700 c095)))) (merge_range (merge_range (checkRange_sound 50 46750 c096) (checkRange_sound 50 46800 c097)) (merge_range (checkRange_sound 50 46850 c098) (merge_range (checkRange_sound 50 46900 c099) (checkRange_sound 50 46950 c100)))))

private lemma r11 : ∀ j, 47000 ≤ j → j < 47500 → checkOne j = true :=
  (merge_range (merge_range (merge_range (checkRange_sound 50 47000 c101) (checkRange_sound 50 47050 c102)) (merge_range (checkRange_sound 50 47100 c103) (merge_range (checkRange_sound 50 47150 c104) (checkRange_sound 50 47200 c105)))) (merge_range (merge_range (checkRange_sound 50 47250 c106) (checkRange_sound 50 47300 c107)) (merge_range (checkRange_sound 50 47350 c108) (merge_range (checkRange_sound 50 47400 c109) (checkRange_sound 50 47450 c110)))))

private lemma r12 : ∀ j, 47500 ≤ j → j < 48000 → checkOne j = true :=
  (merge_range (merge_range (merge_range (checkRange_sound 50 47500 c111) (checkRange_sound 50 47550 c112)) (merge_range (checkRange_sound 50 47600 c113) (merge_range (checkRange_sound 50 47650 c114) (checkRange_sound 50 47700 c115)))) (merge_range (merge_range (checkRange_sound 50 47750 c116) (checkRange_sound 50 47800 c117)) (merge_range (checkRange_sound 50 47850 c118) (merge_range (checkRange_sound 50 47900 c119) (checkRange_sound 50 47950 c120)))))

private lemma r13 : ∀ j, 48000 ≤ j → j < 48500 → checkOne j = true :=
  (merge_range (merge_range (merge_range (checkRange_sound 50 48000 c121) (checkRange_sound 50 48050 c122)) (merge_range (checkRange_sound 50 48100 c123) (merge_range (checkRange_sound 50 48150 c124) (checkRange_sound 50 48200 c125)))) (merge_range (merge_range (checkRange_sound 50 48250 c126) (checkRange_sound 50 48300 c127)) (merge_range (checkRange_sound 50 48350 c128) (merge_range (checkRange_sound 50 48400 c129) (checkRange_sound 50 48450 c130)))))

private lemma r14 : ∀ j, 48500 ≤ j → j < 49000 → checkOne j = true :=
  (merge_range (merge_range (merge_range (checkRange_sound 50 48500 c131) (checkRange_sound 50 48550 c132)) (merge_range (checkRange_sound 50 48600 c133) (merge_range (checkRange_sound 50 48650 c134) (checkRange_sound 50 48700 c135)))) (merge_range (merge_range (checkRange_sound 50 48750 c136) (checkRange_sound 50 48800 c137)) (merge_range (checkRange_sound 50 48850 c138) (merge_range (checkRange_sound 50 48900 c139) (checkRange_sound 50 48950 c140)))))

private lemma r15 : ∀ j, 49000 ≤ j → j < 49500 → checkOne j = true :=
  (merge_range (merge_range (merge_range (checkRange_sound 50 49000 c141) (checkRange_sound 50 49050 c142)) (merge_range (checkRange_sound 50 49100 c143) (merge_range (checkRange_sound 50 49150 c144) (checkRange_sound 50 49200 c145)))) (merge_range (merge_range (checkRange_sound 50 49250 c146) (checkRange_sound 50 49300 c147)) (merge_range (checkRange_sound 50 49350 c148) (merge_range (checkRange_sound 50 49400 c149) (checkRange_sound 50 49450 c150)))))

private lemma r16 : ∀ j, 49500 ≤ j → j < 50000 → checkOne j = true :=
  (merge_range (merge_range (merge_range (checkRange_sound 50 49500 c151) (checkRange_sound 50 49550 c152)) (merge_range (checkRange_sound 50 49600 c153) (merge_range (checkRange_sound 50 49650 c154) (checkRange_sound 50 49700 c155)))) (merge_range (merge_range (checkRange_sound 50 49750 c156) (checkRange_sound 50 49800 c157)) (merge_range (checkRange_sound 50 49850 c158) (merge_range (checkRange_sound 50 49900 c159) (checkRange_sound 50 49950 c160)))))

private lemma checkOne_all (j : ℕ) (hj1 : 42000 ≤ j) (hj2 : j < 50000) : checkOne j = true :=
  (merge_range (merge_range (merge_range (merge_range r01 r02) (merge_range r03 r04)) (merge_range (merge_range r05 r06) (merge_range r07 r08))) (merge_range (merge_range (merge_range r09 r10) (merge_range r11 r12)) (merge_range (merge_range r13 r14) (merge_range r15 r16)))) j hj1 hj2

private lemma mod_eq_sub_one_of_dvd_add_one {a M : ℕ} (hM : 1 < M) (ha : 1 ≤ a)
    (hdvd : M ∣ a + 1) : a % M = M - 1 := by
  obtain ⟨t, ht⟩ := hdvd
  have ht1 : 1 ≤ t := by
    by_contra h0; have : t = 0 := by omega
    rw [this, mul_zero] at ht; omega
  have h1 : a = (M - 1) + M * (t - 1) := by
    have : M * t = M + M * (t - 1) := by conv_lhs => rw [show t = 1 + (t - 1) by omega]; ring
    omega
  rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]

theorem main_leaf : OMA.R_mo_470571_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1.H3 := by
  intro m hm1 hm2 hodd hp hdvd
  obtain ⟨j, hj⟩ := hodd
  have hmj : m = 2 * j + 1 := by omega
  have hj1 : 42000 ≤ j := by omega
  have hj2 : j < 50000 := by omega
  have hchk := checkOne_all j hj1 hj2
  simp only [checkOne] at hchk
  rw [← hmj] at hchk
  have heq_m4 : m * m * (m * m) = m ^ 4 := by ring
  have heq_p : 16 * m ^ 4 + 1 = (2 * m) ^ 4 + 1 := by ring
  rw [heq_m4, heq_p] at hchk
  set p : ℕ := (2 * m) ^ 4 + 1
  have hp_big : 2377 < p := by
    have h1 : 50000 ^ 4 ≤ m ^ 4 := Nat.pow_le_pow_left (by omega) 4
    have h2 : 2377 < 16 * 50000 ^ 4 := by decide +kernel
    have h3 : p = 16 * m ^ 4 + 1 := by simp only [p]; ring
    omega
  have hexp : m ^ 4 < 2 ^ 67 := by
    have h1 : m ^ 4 ≤ 100000 ^ 4 := Nat.pow_le_pow_left (by omega) 4
    have h2 : 100000 ^ 4 < 2 ^ 67 := by decide +kernel
    omega
  have hp1 : 1 < p := by omega
  have hpp1 : 1 < p * p :=
    calc 1 < p := hp1
      _ = p * 1 := (mul_one p).symm
      _ ≤ p * p := Nat.mul_le_mul_left p (by omega)
  have hpow16 : 2 ^ (4 * m ^ 4) = 16 ^ (m ^ 4) := by rw [pow_mul]; norm_num
  rw [hpow16] at hdvd
  have h16_ge1 : 1 ≤ 16 ^ (m ^ 4) := Nat.one_le_pow (m ^ 4) 16 (by decide)
  have hp1_eq : 16 * m ^ 4 = p - 1 := by omega
  cases hsf : hasSmallFactor m smallPrimes
  · rw [hsf] at hchk
    cases hf1 : Nat.beq (powModAux p 67 16 (m ^ 4) 1) (16 * m ^ 4)
    · have hpow1 : powModAux p 67 16 (m ^ 4) 1 = 16 ^ (m ^ 4) % p :=
        powModAux_eq_mod p 16 (m ^ 4) hp1 hexp
      have hpdvd : p ∣ 16 ^ (m ^ 4) + 1 := dvd_trans (dvd_pow_self p (by decide)) hdvd
      have hmod1 : 16 ^ (m ^ 4) % p = p - 1 := mod_eq_sub_one_of_dvd_add_one hp1 h16_ge1 hpdvd
      rw [hpow1, hmod1, ← hp1_eq] at hf1
      simp [Nat.beq_refl] at hf1
    · rw [hf1] at hchk
      cases hf2 : Nat.beq (powModAux (p * p) 67 16 (m ^ 4) 1) (p * p - 1)
      · have hpow2 : powModAux (p * p) 67 16 (m ^ 4) 1 = 16 ^ (m ^ 4) % (p * p) :=
          powModAux_eq_mod (p * p) 16 (m ^ 4) hpp1 hexp
        have hpdvd2 : p * p ∣ 16 ^ (m ^ 4) + 1 := by simpa [sq] using hdvd
        have hmod2 : 16 ^ (m ^ 4) % (p * p) = p * p - 1 :=
          mod_eq_sub_one_of_dvd_add_one hpp1 h16_ge1 hpdvd2
        rw [hpow2, hmod2] at hf2
        simp [Nat.beq_refl] at hf2
      · rw [hf2] at hchk
        exact Bool.noConfusion hchk
  · have hnotp : ¬ p.Prime :=
      hasSmallFactor_sound m smallPrimes (fun q hq => by
        have hb := smallPrimes_bounds q hq
        exact ⟨hb.1, by omega⟩) hsf
    exact hnotp hp

end OMA.P_mo_470571_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3

theorem OMA.solution : OMA.R_mo_470571_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1.H3 :=
  OMA.P_mo_470571_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3.main_leaf
