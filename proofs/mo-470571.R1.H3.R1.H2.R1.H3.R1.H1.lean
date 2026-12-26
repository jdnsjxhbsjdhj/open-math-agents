import OMAReductions.R_mo_470571_R1_H3_R1_H2_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy
-- Kernel-checked proof of mo-470571.R1.H3.R1.H2.R1.H3.R1.H1:
-- No prime p = (2*m)^4 + 1 with odd m in 10000 < m <= 30000 satisfies p^2 | 2^((2*m)^4 / 4) + 1.
-- Uses small-prime trial division (60 primes == 1 mod 8), a mod p pre-filter
-- (2^(4*m^4) = p - 1 mod p), and mod p^2 modular exponentiation for surviving candidates.

namespace OMA.P_mo_470571_R1_H3_R1_H2_R1_H3_R1_H1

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

private lemma powModAux_eq_mod (M base exp : ℕ) (hM : 1 < M) (hexp : exp < 2 ^ 62) :
    powModAux M 62 base exp 1 = base ^ exp % M := by
  have hlt : powModAux M 62 base exp 1 < M := powModAux_lt M (by omega) 62 base exp 1 hM
  have hmod := powModAux_mod M 62 base exp 1 hexp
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
  let e := 4 * m4
  let p := 4 * e + 1
  match hasSmallFactor p smallPrimes with
  | true => true
  | false =>
    match Nat.beq (powModAux p 62 2 e 1) (4 * e) with
    | false => true
    | true =>
      let p2 := p * p
      match Nat.beq (powModAux p2 62 2 e 1) (p2 - 1) with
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

private theorem c001 : checkRange 5000 100 = true := by decide +kernel
private theorem c002 : checkRange 5100 100 = true := by decide +kernel
private theorem c003 : checkRange 5200 100 = true := by decide +kernel
private theorem c004 : checkRange 5300 100 = true := by decide +kernel
private theorem c005 : checkRange 5400 100 = true := by decide +kernel
private theorem c006 : checkRange 5500 100 = true := by decide +kernel
private theorem c007 : checkRange 5600 100 = true := by decide +kernel
private theorem c008 : checkRange 5700 100 = true := by decide +kernel
private theorem c009 : checkRange 5800 100 = true := by decide +kernel
private theorem c010 : checkRange 5900 100 = true := by decide +kernel
private theorem c011 : checkRange 6000 100 = true := by decide +kernel
private theorem c012 : checkRange 6100 100 = true := by decide +kernel
private theorem c013 : checkRange 6200 100 = true := by decide +kernel
private theorem c014 : checkRange 6300 100 = true := by decide +kernel
private theorem c015 : checkRange 6400 100 = true := by decide +kernel
private theorem c016 : checkRange 6500 100 = true := by decide +kernel
private theorem c017 : checkRange 6600 100 = true := by decide +kernel
private theorem c018 : checkRange 6700 100 = true := by decide +kernel
private theorem c019 : checkRange 6800 100 = true := by decide +kernel
private theorem c020 : checkRange 6900 100 = true := by decide +kernel
private theorem c021 : checkRange 7000 100 = true := by decide +kernel
private theorem c022 : checkRange 7100 100 = true := by decide +kernel
private theorem c023 : checkRange 7200 100 = true := by decide +kernel
private theorem c024 : checkRange 7300 100 = true := by decide +kernel
private theorem c025 : checkRange 7400 100 = true := by decide +kernel
private theorem c026 : checkRange 7500 100 = true := by decide +kernel
private theorem c027 : checkRange 7600 100 = true := by decide +kernel
private theorem c028 : checkRange 7700 100 = true := by decide +kernel
private theorem c029 : checkRange 7800 100 = true := by decide +kernel
private theorem c030 : checkRange 7900 100 = true := by decide +kernel
private theorem c031 : checkRange 8000 100 = true := by decide +kernel
private theorem c032 : checkRange 8100 100 = true := by decide +kernel
private theorem c033 : checkRange 8200 100 = true := by decide +kernel
private theorem c034 : checkRange 8300 100 = true := by decide +kernel
private theorem c035 : checkRange 8400 100 = true := by decide +kernel
private theorem c036 : checkRange 8500 100 = true := by decide +kernel
private theorem c037 : checkRange 8600 100 = true := by decide +kernel
private theorem c038 : checkRange 8700 100 = true := by decide +kernel
private theorem c039 : checkRange 8800 100 = true := by decide +kernel
private theorem c040 : checkRange 8900 100 = true := by decide +kernel
private theorem c041 : checkRange 9000 100 = true := by decide +kernel
private theorem c042 : checkRange 9100 100 = true := by decide +kernel
private theorem c043 : checkRange 9200 100 = true := by decide +kernel
private theorem c044 : checkRange 9300 100 = true := by decide +kernel
private theorem c045 : checkRange 9400 100 = true := by decide +kernel
private theorem c046 : checkRange 9500 100 = true := by decide +kernel
private theorem c047 : checkRange 9600 100 = true := by decide +kernel
private theorem c048 : checkRange 9700 100 = true := by decide +kernel
private theorem c049 : checkRange 9800 100 = true := by decide +kernel
private theorem c050 : checkRange 9900 100 = true := by decide +kernel
private theorem c051 : checkRange 10000 100 = true := by decide +kernel
private theorem c052 : checkRange 10100 100 = true := by decide +kernel
private theorem c053 : checkRange 10200 100 = true := by decide +kernel
private theorem c054 : checkRange 10300 100 = true := by decide +kernel
private theorem c055 : checkRange 10400 100 = true := by decide +kernel
private theorem c056 : checkRange 10500 100 = true := by decide +kernel
private theorem c057 : checkRange 10600 100 = true := by decide +kernel
private theorem c058 : checkRange 10700 100 = true := by decide +kernel
private theorem c059 : checkRange 10800 100 = true := by decide +kernel
private theorem c060 : checkRange 10900 100 = true := by decide +kernel
private theorem c061 : checkRange 11000 100 = true := by decide +kernel
private theorem c062 : checkRange 11100 100 = true := by decide +kernel
private theorem c063 : checkRange 11200 100 = true := by decide +kernel
private theorem c064 : checkRange 11300 100 = true := by decide +kernel
private theorem c065 : checkRange 11400 100 = true := by decide +kernel
private theorem c066 : checkRange 11500 100 = true := by decide +kernel
private theorem c067 : checkRange 11600 100 = true := by decide +kernel
private theorem c068 : checkRange 11700 100 = true := by decide +kernel
private theorem c069 : checkRange 11800 100 = true := by decide +kernel
private theorem c070 : checkRange 11900 100 = true := by decide +kernel
private theorem c071 : checkRange 12000 100 = true := by decide +kernel
private theorem c072 : checkRange 12100 100 = true := by decide +kernel
private theorem c073 : checkRange 12200 100 = true := by decide +kernel
private theorem c074 : checkRange 12300 100 = true := by decide +kernel
private theorem c075 : checkRange 12400 100 = true := by decide +kernel
private theorem c076 : checkRange 12500 100 = true := by decide +kernel
private theorem c077 : checkRange 12600 100 = true := by decide +kernel
private theorem c078 : checkRange 12700 100 = true := by decide +kernel
private theorem c079 : checkRange 12800 100 = true := by decide +kernel
private theorem c080 : checkRange 12900 100 = true := by decide +kernel
private theorem c081 : checkRange 13000 100 = true := by decide +kernel
private theorem c082 : checkRange 13100 100 = true := by decide +kernel
private theorem c083 : checkRange 13200 100 = true := by decide +kernel
private theorem c084 : checkRange 13300 100 = true := by decide +kernel
private theorem c085 : checkRange 13400 100 = true := by decide +kernel
private theorem c086 : checkRange 13500 100 = true := by decide +kernel
private theorem c087 : checkRange 13600 100 = true := by decide +kernel
private theorem c088 : checkRange 13700 100 = true := by decide +kernel
private theorem c089 : checkRange 13800 100 = true := by decide +kernel
private theorem c090 : checkRange 13900 100 = true := by decide +kernel
private theorem c091 : checkRange 14000 100 = true := by decide +kernel
private theorem c092 : checkRange 14100 100 = true := by decide +kernel
private theorem c093 : checkRange 14200 100 = true := by decide +kernel
private theorem c094 : checkRange 14300 100 = true := by decide +kernel
private theorem c095 : checkRange 14400 100 = true := by decide +kernel
private theorem c096 : checkRange 14500 100 = true := by decide +kernel
private theorem c097 : checkRange 14600 100 = true := by decide +kernel
private theorem c098 : checkRange 14700 100 = true := by decide +kernel
private theorem c099 : checkRange 14800 100 = true := by decide +kernel
private theorem c100 : checkRange 14900 100 = true := by decide +kernel

private lemma r01 : ∀ j, 5000 ≤ j → j < 6000 → checkOne j = true :=
  merge_range
    (merge_range
      (merge_range (checkRange_sound 100 5000 c001) (checkRange_sound 100 5100 c002))
      (merge_range (checkRange_sound 100 5200 c003)
        (merge_range (checkRange_sound 100 5300 c004) (checkRange_sound 100 5400 c005))))
    (merge_range
      (merge_range (checkRange_sound 100 5500 c006) (checkRange_sound 100 5600 c007))
      (merge_range (checkRange_sound 100 5700 c008)
        (merge_range (checkRange_sound 100 5800 c009) (checkRange_sound 100 5900 c010))))

private lemma r02 : ∀ j, 6000 ≤ j → j < 7000 → checkOne j = true :=
  merge_range
    (merge_range
      (merge_range (checkRange_sound 100 6000 c011) (checkRange_sound 100 6100 c012))
      (merge_range (checkRange_sound 100 6200 c013)
        (merge_range (checkRange_sound 100 6300 c014) (checkRange_sound 100 6400 c015))))
    (merge_range
      (merge_range (checkRange_sound 100 6500 c016) (checkRange_sound 100 6600 c017))
      (merge_range (checkRange_sound 100 6700 c018)
        (merge_range (checkRange_sound 100 6800 c019) (checkRange_sound 100 6900 c020))))

private lemma r03 : ∀ j, 7000 ≤ j → j < 8000 → checkOne j = true :=
  merge_range
    (merge_range
      (merge_range (checkRange_sound 100 7000 c021) (checkRange_sound 100 7100 c022))
      (merge_range (checkRange_sound 100 7200 c023)
        (merge_range (checkRange_sound 100 7300 c024) (checkRange_sound 100 7400 c025))))
    (merge_range
      (merge_range (checkRange_sound 100 7500 c026) (checkRange_sound 100 7600 c027))
      (merge_range (checkRange_sound 100 7700 c028)
        (merge_range (checkRange_sound 100 7800 c029) (checkRange_sound 100 7900 c030))))

private lemma r04 : ∀ j, 8000 ≤ j → j < 9000 → checkOne j = true :=
  merge_range
    (merge_range
      (merge_range (checkRange_sound 100 8000 c031) (checkRange_sound 100 8100 c032))
      (merge_range (checkRange_sound 100 8200 c033)
        (merge_range (checkRange_sound 100 8300 c034) (checkRange_sound 100 8400 c035))))
    (merge_range
      (merge_range (checkRange_sound 100 8500 c036) (checkRange_sound 100 8600 c037))
      (merge_range (checkRange_sound 100 8700 c038)
        (merge_range (checkRange_sound 100 8800 c039) (checkRange_sound 100 8900 c040))))

private lemma r05 : ∀ j, 9000 ≤ j → j < 10000 → checkOne j = true :=
  merge_range
    (merge_range
      (merge_range (checkRange_sound 100 9000 c041) (checkRange_sound 100 9100 c042))
      (merge_range (checkRange_sound 100 9200 c043)
        (merge_range (checkRange_sound 100 9300 c044) (checkRange_sound 100 9400 c045))))
    (merge_range
      (merge_range (checkRange_sound 100 9500 c046) (checkRange_sound 100 9600 c047))
      (merge_range (checkRange_sound 100 9700 c048)
        (merge_range (checkRange_sound 100 9800 c049) (checkRange_sound 100 9900 c050))))

private lemma r06 : ∀ j, 10000 ≤ j → j < 11000 → checkOne j = true :=
  merge_range
    (merge_range
      (merge_range (checkRange_sound 100 10000 c051) (checkRange_sound 100 10100 c052))
      (merge_range (checkRange_sound 100 10200 c053)
        (merge_range (checkRange_sound 100 10300 c054) (checkRange_sound 100 10400 c055))))
    (merge_range
      (merge_range (checkRange_sound 100 10500 c056) (checkRange_sound 100 10600 c057))
      (merge_range (checkRange_sound 100 10700 c058)
        (merge_range (checkRange_sound 100 10800 c059) (checkRange_sound 100 10900 c060))))

private lemma r07 : ∀ j, 11000 ≤ j → j < 12000 → checkOne j = true :=
  merge_range
    (merge_range
      (merge_range (checkRange_sound 100 11000 c061) (checkRange_sound 100 11100 c062))
      (merge_range (checkRange_sound 100 11200 c063)
        (merge_range (checkRange_sound 100 11300 c064) (checkRange_sound 100 11400 c065))))
    (merge_range
      (merge_range (checkRange_sound 100 11500 c066) (checkRange_sound 100 11600 c067))
      (merge_range (checkRange_sound 100 11700 c068)
        (merge_range (checkRange_sound 100 11800 c069) (checkRange_sound 100 11900 c070))))

private lemma r08 : ∀ j, 12000 ≤ j → j < 13000 → checkOne j = true :=
  merge_range
    (merge_range
      (merge_range (checkRange_sound 100 12000 c071) (checkRange_sound 100 12100 c072))
      (merge_range (checkRange_sound 100 12200 c073)
        (merge_range (checkRange_sound 100 12300 c074) (checkRange_sound 100 12400 c075))))
    (merge_range
      (merge_range (checkRange_sound 100 12500 c076) (checkRange_sound 100 12600 c077))
      (merge_range (checkRange_sound 100 12700 c078)
        (merge_range (checkRange_sound 100 12800 c079) (checkRange_sound 100 12900 c080))))

private lemma r09 : ∀ j, 13000 ≤ j → j < 14000 → checkOne j = true :=
  merge_range
    (merge_range
      (merge_range (checkRange_sound 100 13000 c081) (checkRange_sound 100 13100 c082))
      (merge_range (checkRange_sound 100 13200 c083)
        (merge_range (checkRange_sound 100 13300 c084) (checkRange_sound 100 13400 c085))))
    (merge_range
      (merge_range (checkRange_sound 100 13500 c086) (checkRange_sound 100 13600 c087))
      (merge_range (checkRange_sound 100 13700 c088)
        (merge_range (checkRange_sound 100 13800 c089) (checkRange_sound 100 13900 c090))))

private lemma r10 : ∀ j, 14000 ≤ j → j < 15000 → checkOne j = true :=
  merge_range
    (merge_range
      (merge_range (checkRange_sound 100 14000 c091) (checkRange_sound 100 14100 c092))
      (merge_range (checkRange_sound 100 14200 c093)
        (merge_range (checkRange_sound 100 14300 c094) (checkRange_sound 100 14400 c095))))
    (merge_range
      (merge_range (checkRange_sound 100 14500 c096) (checkRange_sound 100 14600 c097))
      (merge_range (checkRange_sound 100 14700 c098)
        (merge_range (checkRange_sound 100 14800 c099) (checkRange_sound 100 14900 c100))))

private lemma checkOne_all (j : ℕ) (hj1 : 5000 ≤ j) (hj2 : j < 15000) : checkOne j = true :=
  merge_range
    (merge_range (merge_range r01 r02) (merge_range r03 (merge_range r04 r05)))
    (merge_range (merge_range r06 r07) (merge_range r08 (merge_range r09 r10)))
    j hj1 hj2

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

theorem h1_main : OMA.R_mo_470571_R1_H3_R1_H2_R1_H3_R1.H1 := by
  intro m hm1 hm2 hodd hp hdvd
  obtain ⟨j, hj⟩ := hodd
  have hmj : m = 2 * j + 1 := by omega
  have hj1 : 5000 ≤ j := by omega
  have hj2 : j < 15000 := by omega
  have hchk := checkOne_all j hj1 hj2
  simp only [checkOne] at hchk
  have hdiv4 : (2 * m) ^ 4 / 4 = 4 * m ^ 4 := by
    have : (2 * m) ^ 4 = 4 * (4 * m ^ 4) := by ring
    omega
  rw [hdiv4] at hdvd
  have heq_e : 4 * ((2 * j + 1) * (2 * j + 1) * ((2 * j + 1) * (2 * j + 1))) = 4 * m ^ 4 := by
    rw [hmj]
    ring
  have heq_p : 4 * (4 * m ^ 4) + 1 = (2 * m) ^ 4 + 1 := by ring
  rw [heq_e, heq_p] at hchk
  set e : ℕ := 4 * m ^ 4
  set p : ℕ := (2 * m) ^ 4 + 1
  have hp_big : 1697 < p := by
    have h1 : 10000 ^ 4 ≤ m ^ 4 := Nat.pow_le_pow_left (by omega) 4
    have h2 : 1697 < 16 * 10000 ^ 4 := by decide +kernel
    have h3 : p = 16 * m ^ 4 + 1 := by simp only [p]; ring
    omega
  have hexp : e < 2 ^ 62 := by
    have h1 : m ^ 4 ≤ 30000 ^ 4 := Nat.pow_le_pow_left hm2 4
    have h2 : 4 * 30000 ^ 4 < 2 ^ 62 := by decide +kernel
    omega
  have hp1 : 1 < p := by omega
  have hpp1 : 1 < p * p :=
    calc 1 < p := hp1
      _ = p * 1 := (mul_one p).symm
      _ ≤ p * p := Nat.mul_le_mul_left p (by omega)
  have h2e_ge1 : 1 ≤ 2 ^ e := Nat.one_le_pow e 2 (by decide)
  have h4e_eq : 4 * e = p - 1 := by
    have : p = 4 * e + 1 := by simp only [p, e]; ring
    omega
  cases hsf : hasSmallFactor p smallPrimes
  · rw [hsf] at hchk
    cases hf1 : Nat.beq (powModAux p 62 2 e 1) (4 * e)
    · have hpow1 : powModAux p 62 2 e 1 = 2 ^ e % p := powModAux_eq_mod p 2 e hp1 hexp
      have hpdvd : p ∣ 2 ^ e + 1 := dvd_trans (dvd_pow_self p (by decide)) hdvd
      have hmod1 : 2 ^ e % p = p - 1 := mod_eq_sub_one_of_dvd_add_one hp1 h2e_ge1 hpdvd
      rw [hpow1, hmod1, ← h4e_eq] at hf1
      simp [Nat.beq_refl] at hf1
    · rw [hf1] at hchk
      cases hf2 : Nat.beq (powModAux (p * p) 62 2 e 1) (p * p - 1)
      · have hpow2 : powModAux (p * p) 62 2 e 1 = 2 ^ e % (p * p) :=
          powModAux_eq_mod (p * p) 2 e hpp1 hexp
        have hpdvd2 : p * p ∣ 2 ^ e + 1 := by simpa [sq] using hdvd
        have hmod2 : 2 ^ e % (p * p) = p * p - 1 := mod_eq_sub_one_of_dvd_add_one hpp1 h2e_ge1 hpdvd2
        rw [hpow2, hmod2] at hf2
        simp [Nat.beq_refl] at hf2
      · rw [hf2] at hchk
        exact Bool.noConfusion hchk
  · have hnotp : ¬ p.Prime :=
      hasSmallFactor_sound p smallPrimes (fun q hq => by
        have hb := smallPrimes_bounds q hq
        exact ⟨hb.1, by omega⟩) hsf
    exact hnotp hp

end OMA.P_mo_470571_R1_H3_R1_H2_R1_H3_R1_H1

theorem OMA.solution : OMA.R_mo_470571_R1_H3_R1_H2_R1_H3_R1.H1 :=
  OMA.P_mo_470571_R1_H3_R1_H2_R1_H3_R1_H1.h1_main
