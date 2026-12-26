import OMAReductions.R_mo_470571_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_470571_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2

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

private lemma powModAux_eq_mod (M base exp : ℕ) (hM : 1 < M) (hexp : exp < 2 ^ 66) :
    powModAux M 66 base exp 1 = base ^ exp % M := by
  have hlt : powModAux M 66 base exp 1 < M := powModAux_lt M (by omega) 66 base exp 1 hM
  have hmod := powModAux_mod M 66 base exp 1 hexp
  rw [Nat.mod_eq_of_lt hlt, one_mul] at hmod
  exact hmod

private def checkOne (j q : ℕ) : Bool :=
  let m := 2 * j + 1
  let p := (2 * m) ^ 4 + 1
  match Nat.beq q 0 with
  | true =>
    let M := p ^ 2
    !Nat.beq ((powModAux M 66 16 (m ^ 4) 1 + 1) % M) 0
  | false => (Nat.blt 1 q && Nat.blt q p) && Nat.beq (p % q) 0

private def checkRange : List ℕ → ℕ → Bool
  | [], _ => true
  | q :: qs, start => checkOne start q && checkRange qs (start + 1)

private theorem checkRange_sound :
    ∀ qs start, checkRange qs start = true →
      ∀ j, start ≤ j → j < start + qs.length → ∃ q, checkOne j q = true
  | [], _, _, _, _, hi => by
    simp only [List.length_nil, Nat.add_zero] at hi
    omega
  | q :: qs, start, h, j, lo, hi => by
    simp only [checkRange, Bool.and_eq_true] at h
    rcases eq_or_lt_of_le lo with rfl | hlt
    · exact ⟨q, h.1⟩
    · apply checkRange_sound qs (start + 1) h.2 j (by omega)
      simp only [List.length_cons] at hi
      omega

private theorem merge_range {a b c : ℕ}
    (left : ∀ j, a ≤ j → j < b → ∃ q, checkOne j q = true)
    (right : ∀ j, b ≤ j → j < c → ∃ q, checkOne j q = true) :
    ∀ j, a ≤ j → j < c → ∃ q, checkOne j q = true := by
  intro j lo hi
  by_cases hj : j < b
  · exact left j lo hj
  · exact right j (by omega) hi

-- Each entry gives a proper divisor. A zero entry calls for modular exponentiation.

private def factors_33500 : List ℕ :=
  [17, 73, 0, 0, 73, 89, 17, 17, 929, 73,
   4673, 89, 73, 17, 937, 113, 2393, 17, 60649, 4721,
   137, 89, 257, 17, 17, 0, 16369, 10313, 41, 97,
   17, 193, 4457, 0, 17, 0, 16193, 257, 1361, 257,
   17, 17, 0, 1601, 193, 0, 601, 17, 0, 97]
private theorem block_33500 : checkRange factors_33500 33500 = true := by decide +kernel

private def factors_33550 : List ℕ :=
  [0, 17, 353, 0, 257, 0, 113, 17, 17, 0,
   0, 5233, 137, 3881, 17, 113, 0, 137, 17, 41,
   313, 54497, 401, 8849, 17, 17, 0, 73, 0, 2081,
   6073, 17, 41, 3001, 89, 17, 0, 0, 41, 105097,
   50849, 17, 17, 113809, 89, 1129, 0, 0, 17, 0]
private theorem block_33550 : checkRange factors_33550 33550 = true := by decide +kernel

private def factors_33600 : List ℕ :=
  [89, 53233, 17, 0, 0, 0, 113, 0, 17, 17,
   41, 5417, 12689, 0, 1289, 17, 41, 241, 31769, 17,
   0, 241, 0, 41, 0, 17, 17, 281, 113, 41,
   0, 1609, 17, 0, 233, 0, 17, 2297, 1249, 0,
   761, 5273, 17, 17, 449, 87697, 97, 73, 0, 17]
private theorem block_33600 : checkRange factors_33600 33600 = true := by decide +kernel

private def factors_33650 : List ℕ :=
  [73, 41, 2713, 17, 33601, 73, 102337, 41, 73, 17,
   17, 1721, 0, 0, 41, 233, 17, 593, 0, 113,
   17, 97, 3673, 89, 0, 2969, 17, 17, 113, 0,
   10193, 0, 353, 17, 0, 433, 0, 17, 0, 89,
   0, 97, 41, 17, 17, 7177, 0, 0, 41, 89]
private theorem block_33650 : checkRange factors_33650 33650 = true := by decide +kernel

private def factors_33700 : List ℕ :=
  [17, 0, 233, 0, 17, 41, 1153, 68209, 401, 0,
   17, 17, 2273, 0, 3881, 13001, 577, 17, 0, 113,
   73, 17, 24953, 73, 193, 6793, 3761, 17, 17, 0,
   0, 73, 241, 41, 17, 937, 0, 193, 17, 41,
   353, 113, 881, 97, 17, 17, 41, 241, 17377, 0]
private theorem block_33700 : checkRange factors_33700 33700 = true := by decide +kernel

private def factors_33750 : List ℕ :=
  [0, 17, 41, 1009, 0, 17, 337, 0, 0, 0,
   0, 17, 17, 0, 0, 601, 0, 0, 17, 33809,
   0, 0, 17, 0, 41, 457, 0, 0, 17, 17,
   41, 8969, 113, 0, 4721, 17, 15881, 41, 89, 17,
   0, 113, 577, 41, 137, 17, 17, 68473, 0, 11633]
private theorem block_33750 : checkRange factors_33750 33750 = true := by decide +kernel

private def factors_33800 : List ℕ :=
  [3049, 73, 17, 0, 73, 337, 17, 1249, 0, 0,
   0, 257, 17, 17, 0, 41, 0, 0, 95713, 17,
   97, 41, 0, 17, 80177, 193, 0, 0, 41, 17,
   17, 1217, 113, 0, 41, 809, 17, 0, 0, 0,
   17, 137, 1201, 7297, 125329, 281, 17, 17, 19961, 1009]
private theorem block_33800 : checkRange factors_33800 33800 = true := by decide +kernel

private def factors_33850 : List ℕ :=
  [14249, 89, 409, 17, 113, 0, 41, 17, 241, 0,
   457, 89, 41, 17, 17, 97, 73, 89, 1217, 41,
   17, 0, 27337, 0, 17, 41, 449, 73, 1489, 1913,
   17, 17, 0, 137, 38977, 97, 191033, 17, 1033, 617,
   8521, 17, 0, 641, 3929, 113, 0, 17, 17, 190753]
private theorem block_33850 : checkRange factors_33850 33850 = true := by decide +kernel

private def factors_33900 : List ℕ :=
  [0, 0, 32369, 41, 17, 353, 12889, 0, 17, 0,
   41, 0, 4513, 313, 17, 17, 41, 97, 0, 0,
   26177, 17, 449, 0, 12841, 17, 1201, 2713, 569, 0,
   193, 17, 17, 0, 593, 233, 0, 97, 17, 73,
   89, 0, 17, 0, 41, 113, 1609, 73, 17, 17]
private theorem block_33900 : checkRange factors_33900 33900 = true := by decide +kernel

private def factors_33950 : List ℕ :=
  [73, 41, 0, 433, 0, 17, 89, 41, 0, 17,
   1289, 0, 97, 409, 7457, 17, 17, 113, 12601, 0,
   673, 2657, 17, 137, 0, 0, 17, 75209, 137, 41,
   337, 0, 17, 17, 521, 41, 0, 71249, 241, 17,
   0, 0, 41, 17, 1657, 3433, 577, 3137, 41, 17]
private theorem block_33950 : checkRange factors_33950 33950 = true := by decide +kernel

private def factors_34000 : List ℕ :=
  [17, 0, 673, 6529, 15073, 193, 17, 313, 113, 0,
   17, 0, 73, 0, 97, 73, 17, 17, 193, 0,
   41, 18121, 50593, 17, 0, 0, 41, 17, 0, 89,
   6089, 0, 0, 17, 17, 353, 257, 313, 0, 41,
   17, 409, 0, 2281, 17, 89, 14753, 0, 0, 2377]
private theorem block_34000 : checkRange factors_34000 34000 = true := by decide +kernel

private def factors_34050 : List ℕ :=
  [17, 17, 641, 257, 617, 89, 0, 17, 113, 97,
   401, 17, 0, 3793, 0, 0, 2689, 17, 17, 0,
   0, 769, 0, 2953, 17, 0, 0, 47809, 17, 97,
   41, 0, 0, 0, 17, 17, 0, 0, 73, 577,
   0, 17, 17321, 73, 881, 17, 73, 0, 0, 241]
private theorem block_34050 : checkRange factors_34050 34050 = true := by decide +kernel

private def factors_34100 : List ℕ :=
  [233, 17, 17, 241, 26153, 0, 0, 0, 17, 401,
   137, 97, 17, 0, 60017, 41, 0, 2897, 17, 17,
   809, 41, 0, 193, 0, 17, 281, 1873, 89, 17,
   113, 97, 6689, 12281, 89, 17, 17, 233, 0, 0,
   0, 157393, 17, 41, 89, 3041, 17, 601, 0, 41]
private theorem block_34100 : checkRange factors_34100 34100 = true := by decide +kernel

private def factors_34150 : List ℕ :=
  [0, 0, 17, 17, 449, 0, 41, 137, 73, 17,
   1433, 73, 41, 17, 34297, 0, 73, 0, 233, 17,
   17, 113, 2713, 0, 2153, 0, 17, 0, 5449, 2017,
   17, 137321, 0, 0, 41, 3089, 17, 17, 1033, 281,
   41, 50273, 3617, 17, 0, 593, 313, 17, 193, 0]
private theorem block_34150 : checkRange factors_34150 34150 = true := by decide +kernel

private def factors_34200 : List ℕ :=
  [15329, 92297, 1409, 17, 17, 137, 0, 89, 97, 0,
   17, 193, 457, 0, 17, 0, 17257, 89, 0, 0,
   17, 17, 41897, 89, 0, 41, 313, 17, 97, 241,
   769, 17, 457, 89, 73, 114913, 11497, 17, 17, 73,
   0, 673, 73, 113, 17, 0, 88897, 137, 17, 0]
private theorem block_34200 : checkRange factors_34200 34200 = true := by decide +kernel

private def factors_34250 : List ℕ :=
  [1249, 0, 137, 97, 17, 17, 7129, 3041, 353, 0,
   593, 17, 0, 1873, 0, 17, 41, 0, 337, 1481,
   18713, 17, 17, 97, 0, 2129, 0, 8521, 17, 41,
   0, 48953, 17, 1217, 113, 41, 0, 6977, 17, 17,
   0, 0, 8209, 257, 137, 17, 89, 0, 0, 17]
private theorem block_34250 : checkRange factors_34250 34250 = true := by decide +kernel

private def factors_34300 : List ℕ :=
  [81761, 0, 10657, 193, 73, 17, 17, 41, 257, 3329,
   257, 18521, 17, 41, 0, 73, 17, 337, 0, 1601,
   41, 2377, 17, 17, 0, 97, 41, 0, 0, 17,
   16673, 0, 1153, 17, 521, 3049, 4649, 457, 0, 17,
   17, 10457, 137, 0, 241, 107449, 17, 113, 41, 0]
private theorem block_34300 : checkRange factors_34300 34300 = true := by decide +kernel

private def factors_34350 : List ℕ :=
  [17, 569, 0, 0, 41, 144961, 17, 17, 17657, 30529,
   91841, 41, 2521, 17, 233, 0, 601, 17, 929, 577,
   97, 449, 409, 17, 17, 83273, 3169, 73, 0, 0,
   17, 0, 977, 0, 17, 73, 433, 9697, 73, 41,
   17, 17, 601, 809, 0, 41, 9137, 17, 2017, 0]
private theorem block_34350 : checkRange factors_34350 34350 = true := by decide +kernel

private def factors_34400 : List ℕ :=
  [12457, 17, 41, 0, 193, 569, 857, 17, 17, 0,
   1049, 89, 0, 50033, 17, 0, 45841, 0, 17, 113,
   27817, 192817, 97, 0, 17, 17, 0, 0, 0, 34297,
   41, 17, 617, 1553, 29297, 17, 41, 281, 58369, 17137,
   30977, 17, 17, 41, 1249, 26417, 353, 97, 17, 41]
private theorem block_34400 : checkRange factors_34400 34400 = true := by decide +kernel

private def factors_34450 : List ℕ :=
  [73, 937, 17, 73, 2441, 241, 0, 0, 17, 17,
   113, 73, 0, 0, 1697, 17, 0, 97, 47513, 17,
   241, 41, 0, 0, 89, 17, 17, 41, 2473, 137,
   24329, 0, 17, 2281, 41, 184993, 17, 0, 0, 2089,
   41, 0, 17, 17, 0, 1889, 193, 569, 0, 17]
private theorem block_34450 : checkRange factors_34450 34450 = true := by decide +kernel

private def factors_34500 : List ℕ :=
  [89, 2609, 1409, 17, 0, 521, 617, 0, 58937, 17,
   17, 1361, 41, 2593, 0, 0, 17, 9521, 41, 97,
   17, 137, 0, 73, 881, 41, 17, 17, 2417, 0,
   1201, 41, 113, 17, 73, 75553, 0, 17, 1409, 313,
   19249, 84457, 449, 17, 17, 85081, 0, 0, 0, 0]
private theorem block_34500 : checkRange factors_34500 34500 = true := by decide +kernel

private def factors_34550 : List ℕ :=
  [17, 433, 16553, 41, 17, 0, 0, 0, 0, 41,
   17, 17, 75641, 89, 97, 257, 41, 17, 137, 0,
   0, 17, 41, 89, 0, 0, 353, 17, 17, 89,
   0, 241, 113, 1321, 17, 241, 0, 9697, 17, 89,
   5849, 72073, 593, 0, 17, 17, 73, 193, 0, 73]
private theorem block_34550 : checkRange factors_34550 34550 = true := by decide +kernel

private def factors_34600 : List ℕ :=
  [41, 17, 0, 233, 73, 17, 0, 41, 0, 5953,
   53233, 17, 17, 41, 1201, 1489, 97, 1321, 17, 0,
   0, 0, 17, 113, 1777, 0, 149561, 177929, 17, 17,
   0, 4201, 0, 313, 233, 17, 0, 1993, 106961, 17,
   0, 41, 75377, 673, 809, 17, 17, 159697, 41, 0]
private theorem block_34600 : checkRange factors_34600 34600 = true := by decide +kernel

private def factors_34650 : List ℕ :=
  [2617, 0, 17, 0, 41, 281, 17, 0, 137, 0,
   9161, 97, 17, 17, 1913, 937, 577, 0, 89, 17,
   409, 617, 73, 17, 0, 673, 41, 73, 89, 17,
   17, 0, 41, 0, 0, 0, 17, 1193, 281, 41,
   17, 6449, 0, 97, 0, 41, 17, 17, 0, 0]
private theorem block_34650 : checkRange factors_34650 34650 = true := by decide +kernel

private def factors_34700 : List ℕ :=
  [953, 0, 193, 17, 0, 137, 0, 17, 10169, 0,
   0, 241, 0, 17, 17, 1697, 0, 41, 281, 4457,
   17, 2153, 601, 41, 17, 0, 0, 0, 433, 0,
   17, 17, 0, 0, 0, 0, 41, 17, 97, 0,
   0, 17, 73, 2417, 33409, 73, 0, 17, 17, 0]
private theorem block_34700 : checkRange factors_34700 34700 = true := by decide +kernel

private def factors_34750 : List ℕ :=
  [73, 89, 0, 73, 17, 857, 0, 89, 17, 0,
   0, 58889, 1009, 72977, 17, 17, 55817, 89, 2777, 53849,
   19273, 17, 0, 114593, 449, 17, 0, 41, 0, 2273,
   0, 17, 17, 3433, 0, 0, 0, 521, 17, 3929,
   97, 0, 17, 0, 457, 137, 0, 0, 17, 17]
private theorem block_34750 : checkRange factors_34750 34750 = true := by decide +kernel

private def factors_34800 : List ℕ :=
  [137, 0, 0, 179737, 0, 17, 52009, 257, 113, 17,
   97, 17257, 41, 0, 12569, 17, 17, 0, 41, 433,
   449, 0, 17, 73, 257, 0, 17, 5393, 0, 0,
   89, 0, 17, 17, 0, 97, 233, 0, 1409, 17,
   41, 29761, 137, 17, 9433, 0, 41, 1153, 0, 17]
private theorem block_34800 : checkRange factors_34800 34800 = true := by decide +kernel

private def factors_34850 : List ℕ :=
  [17, 0, 313, 41, 0, 97, 17, 0, 1009, 41,
   17, 1697, 401, 0, 0, 0, 17, 17, 953, 0,
   577, 113, 17321, 17, 109913, 0, 0, 17, 23321, 0,
   4657, 41, 193, 17, 17, 0, 937, 41, 73, 0,
   17, 73, 0, 433, 17, 193, 73, 0, 0, 73]
private theorem block_34850 : checkRange factors_34850 34850 = true := by decide +kernel

private def factors_34900 : List ℕ :=
  [17, 17, 9601, 1289, 0, 49009, 63521, 17, 39089, 0,
   0, 17, 113, 0, 673, 0, 0, 17, 17, 89,
   569, 113, 41, 116849, 17, 0, 128273, 0, 17, 89,
   10753, 10657, 97, 0, 17, 17, 281, 137, 3217, 0,
   0, 17, 337, 0, 3329, 17, 313, 166841, 0, 0]
private theorem block_34900 : checkRange factors_34900 34900 = true := by decide +kernel

private def factors_34950 : List ℕ :=
  [0, 17, 17, 0, 0, 23633, 0, 0, 17, 0,
   0, 73, 17, 41, 73, 3769, 5081, 601, 17, 17,
   193, 0, 73, 0, 569, 17, 41, 17681, 65761, 17,
   0, 0, 41, 193, 97, 17, 17, 0, 1801, 0,
   761, 337, 17, 601, 1049, 0, 17, 45737, 401, 281]
private theorem block_34950 : checkRange factors_34950 34950 = true := by decide +kernel

private def factors_35000 : List ℕ :=
  [0, 15193, 17, 17, 41, 5393, 36313, 0, 89, 17,
   41, 0, 569, 17, 27529, 30713, 3137, 41, 89, 17,
   17, 761, 1033, 41, 89, 113, 17, 137, 0, 97,
   17, 0, 233, 2129, 73, 15809, 17, 17, 0, 0,
   0, 0, 73, 17, 0, 41, 0, 17, 1217, 97]
private theorem block_35000 : checkRange factors_35000 35000 = true := by decide +kernel

private def factors_35050 : List ℕ :=
  [1777, 41, 449, 17, 17, 0, 1249, 0, 41, 0,
   17, 13633, 1193, 233, 17, 11953, 569, 241, 5521, 137,
   17, 17, 0, 5441, 137, 113, 0, 17, 0, 257,
   0, 17, 41081, 0, 1609, 1217, 41, 17, 17, 0,
   0, 0, 41, 2081, 17, 0, 257, 89, 17, 41]
private theorem block_35050 : checkRange factors_35050 35050 = true := by decide +kernel

private def factors_35100 : List ℕ :=
  [233, 97, 26497, 5393, 17, 17, 4241, 73, 2633, 0,
   73, 17, 1697, 89, 0, 17, 137, 1993, 73, 0,
   593, 17, 17, 89, 1009, 0, 97, 41, 17, 0,
   14009, 0, 17, 41, 0, 313, 0, 7561, 17, 17,
   41, 6113, 5441, 0, 1601, 17, 41, 113, 0, 17]
private theorem block_35100 : checkRange factors_35100 35100 = true := by decide +kernel

private def factors_35150 : List ℕ :=
  [577, 1657, 353, 337, 0, 17, 17, 409, 15241, 0,
   2017, 433, 17, 193, 137, 313, 17, 5857, 41, 0,
   0, 13721, 17, 17, 41, 641, 193, 2617, 97, 17,
   73, 41, 3121, 17, 0, 593, 89, 41, 73, 17,
   17, 73, 11057, 241, 36353, 0, 17, 0, 97, 0]
private theorem block_35150 : checkRange factors_35150 35150 = true := by decide +kernel

private def factors_35200 : List ℕ :=
  [17, 0, 89, 8353, 0, 0, 17, 17, 4817, 41,
   113, 137, 89, 17, 617, 41, 0, 17, 33857, 0,
   0, 1033, 41, 17, 17, 1097, 9769, 115601, 41, 10009,
   17, 457, 0, 0, 17, 1801, 18329, 929, 0, 0,
   17, 17, 119321, 97, 35897, 0, 0, 17, 0, 1289]
private theorem block_35200 : checkRange factors_35200 35200 = true := by decide +kernel

private def factors_35250 : List ℕ :=
  [41, 17, 433, 73, 0, 75353, 41, 17, 17, 313,
   113, 73, 3361, 41, 17, 233, 0, 40897, 17, 41,
   22921, 0, 2297, 1129, 17, 17, 0, 0, 0, 337,
   281, 17, 353, 0, 172553, 17, 17377, 0, 617, 313,
   0, 17, 17, 3209, 0, 97, 233, 41, 17, 1601]
private theorem block_35250 : checkRange factors_35250 35250 = true := by decide +kernel

private def factors_35300 : List ℕ :=
  [0, 89, 17, 0, 41, 0, 929, 0, 17, 17,
   41, 0, 401, 281, 0, 17, 673, 353, 3361, 17,
   97, 257, 1033, 113, 1193, 17, 17, 0, 337, 73,
   0, 0, 17, 233, 73, 6217, 17, 73, 41, 66593,
   97, 3169, 17, 17, 0, 41, 7457, 0, 137, 17]
private theorem block_35300 : checkRange factors_35300 35300 = true := by decide +kernel

private def factors_35350 : List ℕ :=
  [9001, 41, 6577, 17, 32993, 0, 193, 1361, 1097, 17,
   17, 0, 0, 0, 89, 146849, 17, 1489, 0, 193,
   17, 0, 97, 41, 89, 18521, 17, 17, 0, 41,
   89, 593, 1721, 17, 0, 29201, 41, 17, 937, 99289,
   89, 3593, 41, 17, 17, 1321, 0, 1889, 4649, 73]
private theorem block_35350 : checkRange factors_35350 35350 = true := by decide +kernel

private def factors_35400 : List ℕ :=
  [17, 0, 73, 0, 17, 881, 0, 73, 34673, 0,
   17, 17, 0, 0, 41, 7417, 11657, 17, 0, 241,
   41, 17, 13001, 0, 35521, 0, 0, 17, 17, 1321,
   0, 0, 0, 41, 17, 0, 113, 97, 17, 3001,
   449, 337, 0, 0, 17, 17, 593, 353, 313, 0]
private theorem block_35400 : checkRange factors_35400 35400 = true := by decide +kernel

private def factors_35450 : List ℕ :=
  [3833, 17, 0, 89, 2753, 17, 0, 0, 0, 1049,
   2729, 17, 17, 89, 0, 0, 18313, 0, 17, 89,
   36017, 0, 17, 1153, 41, 73, 31817, 113, 17, 17,
   73, 2617, 6977, 73, 178441, 17, 113, 0, 409, 17,
   337, 0, 0, 2729, 0, 17, 17, 2593, 233, 1249]
private theorem block_35450 : checkRange factors_35450 35450 = true := by decide +kernel

private def factors_35500 : List ℕ :=
  [1217, 449, 17, 0, 881, 353, 17, 0, 0, 41,
   5657, 641, 17, 17, 97, 41, 0, 17881, 857, 17,
   0, 11393, 0, 17, 9257, 6521, 26849, 113, 0, 17,
   17, 281, 0, 0, 97, 233, 17, 41, 0, 0,
   17, 4273, 89, 41, 0, 73, 17, 17, 73, 113]
private theorem block_35500 : checkRange factors_35500 35500 = true := by decide +kernel

private def factors_35550 : List ℕ :=
  [41, 31481, 89, 17, 0, 1609, 41, 17, 89, 0,
   0, 281, 193, 17, 17, 0, 97, 6673, 89, 0,
   17, 21817, 313, 176353, 17, 137, 0, 401, 41, 0,
   17, 17, 0, 457, 41, 6481, 97, 17, 70489, 0,
   113, 17, 0, 257, 281, 257, 129937, 17, 17, 113]
private theorem block_35550 : checkRange factors_35550 35550 = true := by decide +kernel

private def factors_35600 : List ℕ :=
  [14969, 2113, 313, 457, 17, 0, 0, 0, 17, 769,
   257, 97, 857, 1297, 17, 17, 337, 137, 73, 41,
   1753, 17, 137, 3769, 0, 17, 73, 0, 10993, 73,
   0, 17, 17, 0, 0, 353, 4801, 2137, 17, 641,
   113, 89, 17, 170393, 0, 1289, 0, 89, 17, 17]
private theorem block_35600 : checkRange factors_35600 35600 = true := by decide +kernel

private def factors_35650 : List ℕ :=
  [0, 1657, 0, 953, 193, 17, 0, 89, 63097, 17,
   41, 0, 113, 97, 137, 17, 17, 193, 0, 52313,
   353, 99961, 17, 41, 0, 241, 17, 409, 0, 41,
   0, 0, 17, 17, 3169, 433, 0, 0, 457, 17,
   0, 73, 0, 17, 73, 0, 5641, 0, 953, 17]
private theorem block_35650 : checkRange factors_35650 35650 = true := by decide +kernel

private def factors_35700 : List ℕ :=
  [17, 41, 73, 113, 0, 6481, 17, 41, 97, 0,
   17, 1609, 113, 401, 41, 0, 17, 17, 449, 0,
   41, 1297, 11273, 17, 3121, 0, 0, 17, 97, 0,
   89, 233, 15737, 17, 17, 152953, 89, 1993, 809, 1433,
   17, 38321, 41, 0, 17, 43457, 89, 0, 41, 0]
private theorem block_35700 : checkRange factors_35700 35700 = true := by decide +kernel

private def factors_35750 : List ℕ :=
  [17, 17, 139121, 113, 137, 41, 0, 17, 12241, 137,
   97, 17, 233, 0, 73, 6673, 135937, 17, 17, 4937,
   23833, 1009, 73, 0, 17, 73, 953, 5297, 17, 281,
   97, 0, 761, 41, 17, 17, 241, 0, 0, 41,
   241, 17, 1913, 0, 0, 17, 41, 3041, 0, 233]
private theorem block_35750 : checkRange factors_35750 35750 = true := by decide +kernel

private def factors_35800 : List ℕ :=
  [353, 17, 17, 33529, 3793, 97, 0, 0, 17, 89,
   0, 0, 17, 0, 3457, 1201, 113, 0, 17, 17,
   577, 953, 0, 937, 41, 17, 0, 337, 0, 17,
   41, 617, 0, 53993, 0, 17, 17, 41, 40609, 8681,
   73, 0, 17, 41, 0, 73, 17, 193, 73, 137]
private theorem block_35800 : checkRange factors_35800 35800 = true := by decide +kernel

private def factors_35850 : List ℕ :=
  [257, 34457, 17, 17, 13697, 4969, 881, 97, 353, 17,
   193, 49417, 0, 17, 0, 41, 113, 257, 0, 17,
   17, 41, 1049, 0, 0, 281, 17, 97, 41, 7433,
   17, 0, 0, 0, 41, 313, 17, 17, 113, 449,
   140009, 137, 0, 17, 0, 8081, 137, 17, 89, 4793]
private theorem block_35850 : checkRange factors_35850 35850 = true := by decide +kernel

private def factors_35900 : List ℕ :=
  [186481, 241, 97, 17, 17, 617, 41, 769, 89, 2393,
   17, 1409, 41, 73, 17, 313, 241, 0, 73, 41,
   17, 17, 97, 761, 89, 41, 133033, 17, 0, 113,
   36017, 17, 3929, 2441, 2297, 193, 0, 17, 17, 2953,
   30881, 2609, 74857, 23633, 17, 6569, 1097, 41, 17, 14449]
private theorem block_35900 : checkRange factors_35900 35900 = true := by decide +kernel

private def factors_35950 : List ℕ :=
  [449, 12281, 0, 41, 17, 17, 4441, 143537, 0, 88513,
   41, 17, 0, 0, 233, 17, 41, 0, 87833, 0,
   0, 17, 17, 0, 97, 409, 182473, 5273, 17, 113,
   0, 2129, 17, 73, 7489, 2273, 73, 89, 17, 17,
   9209, 73, 31721, 0, 41, 17, 77849, 89, 11633, 17]
private theorem block_35950 : checkRange factors_35950 35950 = true := by decide +kernel

private def factors_36000 : List ℕ :=
  [521, 41, 337, 89, 17569, 17, 17, 41, 409, 0,
   1993, 809, 17, 89, 977, 0, 17, 0, 0, 97,
   0, 673, 17, 17, 577, 0, 4001, 241, 137, 17,
   0, 241, 233, 17, 0, 41, 0, 0, 42089, 17,
   17, 0, 41, 1049, 0, 0, 17, 0, 41, 0]
private theorem block_36000 : checkRange factors_36000 36000 = true := by decide +kernel

private def factors_36050 : List ℕ :=
  [17, 97, 5209, 193, 0, 1033, 17, 17, 569, 73,
   281, 0, 64937, 17, 73, 401, 42649, 17, 521, 0,
   41, 97, 76673, 17, 17, 137, 41, 0, 23417, 1097,
   17, 0, 0, 41, 17, 0, 89, 57881, 0, 41,
   17, 17, 89, 281, 0, 0, 97, 17, 35537, 1657]
private theorem block_36050 : checkRange factors_36050 36050 = true := by decide +kernel

private def factors_36100 : List ℕ :=
  [577, 17, 89, 18353, 313, 10937, 0, 17, 17, 257,
   0, 41, 569, 161873, 17, 337, 97, 41, 17, 14033,
   857, 449, 0, 137, 17, 17, 0, 0, 193, 73,
   41, 17, 73, 1009, 0, 17, 1249, 73, 2609, 0,
   73, 17, 17, 2857, 0, 457, 23201, 13681, 17, 8761]
private theorem block_36100 : checkRange factors_36100 36100 = true := by decide +kernel

private def factors_36150 : List ℕ :=
  [569, 8017, 17, 353, 0, 113, 281, 241, 17, 17,
   175601, 1697, 0, 0, 113, 17, 929, 449, 97, 17,
   137, 41, 0, 2393, 0, 17, 17, 0, 0, 0,
   0, 89, 17, 0, 0, 0, 17, 0, 0, 0,
   0, 89, 17, 17, 0, 601, 2017, 233, 313, 17]
private theorem block_36150 : checkRange factors_36150 36150 = true := by decide +kernel

private def factors_36200 : List ℕ :=
  [2081, 401, 73, 17, 569, 73, 41, 1489, 22129, 17,
   17, 353, 41, 73, 0, 9769, 17, 0, 124777, 0,
   17, 0, 0, 12577, 0, 2521, 17, 17, 233, 0,
   159721, 0, 0, 17, 41, 929, 0, 17, 0, 0,
   41, 0, 0, 17, 17, 97, 193, 41, 0, 0]
private theorem block_36200 : checkRange factors_36200 36200 = true := by decide +kernel

private def factors_36250 : List ℕ :=
  [17, 0, 1753, 41, 17, 1193, 0, 41257, 0, 0,
   17, 17, 809, 4889, 89, 97, 40153, 17, 113, 17657,
   89, 17, 241, 49177, 26321, 41, 18457, 17, 17, 62633,
   89, 41, 0, 73, 17, 0, 73, 0, 17, 0,
   97, 0, 0, 0, 17, 17, 0, 31513, 0, 120233]
private theorem block_36250 : checkRange factors_36250 36250 = true := by decide +kernel

private def factors_36300 : List ℕ :=
  [0, 17, 137, 0, 577, 17, 409, 137, 4657, 0,
   97, 17, 17, 6569, 1297, 0, 41, 1297, 17, 0,
   0, 193, 17, 0, 2281, 937, 3049, 1553, 17, 17,
   3313, 0, 0, 5857, 193, 17, 977, 1049, 449, 17,
   113, 281, 97, 89, 0, 17, 17, 0, 73, 137]
private theorem block_36300 : checkRange factors_36300 36300 = true := by decide +kernel

private def factors_36350 : List ℕ :=
  [521, 73, 17, 89, 9817, 1033, 17, 41, 0, 73,
   8233, 0, 17, 17, 257, 2713, 257, 0, 0, 17,
   41, 593, 83609, 17, 281, 857, 41, 58481, 769, 17,
   17, 113, 2897, 241, 409, 881, 17, 97, 0, 0,
   17, 0, 0, 110969, 0, 5153, 17, 17, 41, 449]
private theorem block_36350 : checkRange factors_36350 36350 = true := by decide +kernel

private def factors_36400 : List ℕ :=
  [67489, 1777, 1129, 17, 41, 35081, 47713, 17, 0, 0,
   0, 41, 1697, 17, 17, 2017, 0, 41, 521, 0,
   17, 73, 0, 673, 17, 0, 193, 0, 0, 73,
   17, 17, 73, 11681, 0, 0, 0, 17, 0, 41,
   0, 17, 89, 0, 137, 41, 0, 17, 17, 0]
private theorem block_36400 : checkRange factors_36400 36400 = true := by decide +kernel

private def factors_36450 : List ℕ :=
  [0, 22153, 41, 113, 17, 1097, 0, 641, 17, 97,
   433, 233, 13249, 0, 17, 17, 401, 233, 3593, 857,
   0, 17, 0, 0, 10169, 17, 26833, 3673, 0, 0,
   41, 17, 17, 0, 97, 0, 41, 19937, 17, 0,
   8377, 0, 17, 41, 73, 409, 38321, 73, 17, 17]
private theorem block_36450 : checkRange factors_36450 36450 = true := by decide +kernel

private def factors_36500 : List ℕ :=
  [0, 337, 73, 113, 97, 17, 353, 0, 1049, 17,
   6329, 313, 761, 241, 193, 17, 17, 457, 0, 1129,
   0, 41, 17, 0, 0, 601, 17, 41, 4073, 2297,
   0, 89, 17, 17, 41, 7417, 97, 89, 1289, 17,
   41, 313, 0, 17, 113, 0, 937, 89, 0, 17]
private theorem block_36500 : checkRange factors_36500 36500 = true := by decide +kernel

private def factors_36550 : List ℕ :=
  [17, 433, 8849, 0, 0, 3313, 17, 0, 1697, 10433,
   17, 5881, 41, 5689, 353, 33377, 17, 17, 41, 0,
   73, 0, 6761, 17, 0, 41, 137, 17, 73, 0,
   46049, 41, 0, 17, 17, 0, 0, 0, 0, 521,
   17, 0, 4457, 0, 17, 0, 12457, 0, 0, 0]
private theorem block_36550 : checkRange factors_36550 36550 = true := by decide +kernel

private def factors_36600 : List ℕ :=
  [17, 17, 401, 41, 0, 0, 257, 17, 29209, 41,
   89, 17, 0, 0, 0, 0, 41, 17, 17, 193,
   89, 257, 41, 137, 17, 433, 89, 337, 17, 0,
   1993, 0, 193, 97, 17, 17, 89, 0, 257, 241,
   73, 17, 0, 73, 41, 17, 0, 7673, 73, 0]
private theorem block_36600 : checkRange factors_36600 36600 = true := by decide +kernel

private def factors_36650 : List ℕ :=
  [41, 17, 17, 97, 53113, 281, 0, 41, 17, 78553,
   0, 0, 17, 41, 0, 0, 0, 2281, 17, 17,
   74297, 137, 0, 60041, 132361, 17, 337, 577, 97, 17,
   15401, 569, 0, 0, 761, 17, 17, 5281, 0, 0,
   0, 41, 17, 1609, 233, 0, 17, 110681, 41, 89]
private theorem block_36650 : checkRange factors_36650 36650 = true := by decide +kernel

private def factors_36700 : List ℕ :=
  [233, 0, 17, 17, 41, 3529, 0, 193, 0, 17,
   9433, 22817, 0, 17, 0, 89, 73, 1217, 137, 17,
   17, 73, 0, 0, 73, 89, 17, 3457, 47657, 113,
   17, 233, 41, 0, 0, 0, 17, 17, 3617, 41,
   57977, 0, 0, 17, 0, 41, 0, 17, 1249, 0]
private theorem block_36700 : checkRange factors_36700 36700 = true := by decide +kernel

private def factors_36750 : List ℕ :=
  [97, 0, 0, 17, 17, 2689, 6569, 38393, 67289, 0,
   17, 0, 0, 0, 17, 1753, 61297, 41, 0, 0,
   17, 17, 0, 41, 953, 97, 4297, 17, 18433, 20809,
   41, 17, 1481, 0, 53377, 1889, 41, 17, 17, 73,
   61673, 0, 113, 409, 17, 97, 601, 73, 17, 82609]
private theorem block_36750 : checkRange factors_36750 36750 = true := by decide +kernel

private def factors_36800 : List ℕ :=
  [0, 101833, 4793, 0, 17, 17, 0, 0, 41, 1697,
   2689, 17, 193, 115777, 41, 17, 24281, 0, 1481, 0,
   809, 17, 17, 47497, 313, 193, 409, 41, 17, 3257,
   20809, 0, 17, 113, 0, 0, 881, 21961, 17, 17,
   0, 0, 113, 0, 0, 17, 29153, 97, 449, 17]
private theorem block_36800 : checkRange factors_36800 36800 = true := by decide +kernel

private def factors_36850 : List ℕ :=
  [137, 2161, 0, 0, 313, 17, 17, 0, 0, 73,
   1753, 3089, 17, 257, 0, 241, 17, 73, 41, 32713,
   73, 521, 17, 17, 2153, 0, 1009, 89, 257, 17,
   241, 577, 0, 17, 0, 1889, 0, 89, 0, 17,
   17, 0, 97, 89, 21521, 257, 17, 137, 0, 593]
private theorem block_36850 : checkRange factors_36850 36850 = true := by decide +kernel

private def factors_36900 : List ℕ :=
  [17, 1913, 0, 41, 409, 113, 17, 17, 0, 41,
   1297, 21649, 52121, 17, 0, 9929, 401, 17, 0, 0,
   15073, 641, 0, 17, 17, 0, 0, 233, 0, 2137,
   17, 41, 73, 233, 17, 73, 281, 41, 977, 521,
   17, 17, 1249, 73, 41, 137, 113, 17, 114281, 0]
private theorem block_36900 : checkRange factors_36900 36900 = true := by decide +kernel

private def factors_36950 : List ℕ :=
  [41, 17, 0, 18433, 457, 113, 0, 17, 17, 3761,
   83777, 11497, 12377, 3361, 17, 0, 89, 0, 17, 97,
   0, 11257, 41, 26729, 17, 17, 89, 857, 41, 0,
   24697, 17, 89, 6089, 433, 17, 0, 137, 2377, 97,
   4241, 17, 17, 49369, 6577, 241, 113, 33769, 17, 281]
private theorem block_36950 : checkRange factors_36950 36950 = true := by decide +kernel

private def factors_37000 : List ℕ :=
  [0, 183577, 17, 401, 1553, 73, 0, 91033, 17, 17,
   67577, 0, 44281, 41, 2897, 17, 73, 0, 113, 17,
   1409, 97, 0, 0, 0, 17, 17, 0, 0, 12497,
   4721, 2657, 17, 7129, 137, 0, 17, 3313, 0, 0,
   53017, 97, 17, 17, 12601, 8537, 1873, 353, 0, 17]
private theorem block_37000 : checkRange factors_37000 37000 = true := by decide +kernel

private def factors_37050 : List ℕ :=
  [0, 1801, 2273, 17, 41, 89, 0, 0, 433, 17,
   17, 0, 0, 0, 0, 89, 17, 41, 113, 0,
   17, 89, 0, 41, 0, 0, 17, 17, 73, 457,
   5113, 73, 137, 17, 0, 9689, 73, 17, 1033, 73,
   0, 57977, 1049, 17, 17, 41, 673, 0, 641, 4273]
private theorem block_37050 : checkRange factors_37050 37050 = true := by decide +kernel

private def factors_37100 : List ℕ :=
  [17, 41, 62401, 1721, 17, 0, 193, 0, 41, 113,
   17, 17, 0, 165457, 41, 15313, 0, 17, 97, 0,
   257, 17, 0, 0, 137, 134489, 337, 17, 17, 137,
   120041, 113, 761, 99401, 17, 257, 41, 257, 17, 617,
   0, 0, 41, 8537, 17, 17, 0, 769, 2833, 41]
private theorem block_37100 : checkRange factors_37100 37100 = true := by decide +kernel

private def factors_37150 : List ℕ :=
  [0, 17, 257, 1153, 73, 17, 15881, 0, 0, 73,
   89, 17, 17, 97, 929, 1153, 233, 313, 17, 0,
   89, 137, 17, 24473, 2081, 337, 1097, 41, 17, 17,
   0, 113, 25633, 41, 281, 17, 3041, 0, 0, 17,
   41, 0, 58313, 2161, 105673, 17, 17, 233, 193, 0]
private theorem block_37150 : checkRange factors_37150 37150 = true := by decide +kernel

private def factors_37200 : List ℕ :=
  [0, 4177, 17, 109441, 0, 0, 17, 0, 0, 7753,
   0, 193, 17, 17, 4993, 97, 7993, 281, 41, 17,
   6337, 0, 113, 17, 41, 593, 0, 73, 0, 17,
   17, 41, 73, 89, 0, 73, 17, 41, 2473, 26113,
   17, 0, 6473, 89, 113, 0, 17, 17, 2969, 89]
private theorem block_37200 : checkRange factors_37200 37200 = true := by decide +kernel

private def factors_37250 : List ℕ :=
  [569, 0, 0, 17, 577, 0, 1657, 17, 0, 41,
   97, 137, 937, 17, 17, 41, 137, 1481, 401, 0,
   17, 0, 41, 761, 17, 0, 6257, 0, 41, 0,
   17, 17, 19489, 0, 0, 113, 193, 17, 569, 0,
   0, 17, 0, 0, 113, 4721, 2441, 17, 17, 193]
private theorem block_37250 : checkRange factors_37250 37250 = true := by decide +kernel

private def factors_37300 : List ℕ :=
  [41, 337, 56681, 0, 17, 73, 41, 4273, 17, 3433,
   100417, 0, 97, 41, 17, 17, 59281, 401, 0, 41,
   1409, 17, 89, 5209, 14593, 17, 313, 0, 0, 147401,
   0, 17, 17, 0, 0, 113, 0, 0, 17, 2473,
   4057, 41, 17, 1433, 0, 3673, 0, 41, 17, 17]
private theorem block_37300 : checkRange factors_37300 37300 = true := by decide +kernel

private def factors_37350 : List ℕ :=
  [337, 0, 2129, 0, 41, 17, 137, 97, 0, 17,
   41, 0, 233, 0, 2657, 17, 17, 673, 0, 7817,
   73, 601, 17, 73, 5849, 0, 17, 97, 73, 0,
   45121, 73, 17, 17, 3049, 1249, 1049, 22481, 41, 17,
   0, 193, 257, 17, 257, 41, 0, 601, 113, 17]
private theorem block_37350 : checkRange factors_37350 37350 = true := by decide +kernel

private def factors_37400 : List ℕ :=
  [17, 41, 13681, 137, 193, 5881, 17, 113, 114713, 97,
   17, 89, 0, 0, 0, 0, 17, 17, 0, 1097,
   136537, 89, 74161, 17, 0, 0, 0, 17, 3433, 41,
   233, 457, 0, 17, 17, 353, 41, 89, 0, 0,
   17, 7121, 41, 73, 17, 137, 73, 0, 113, 0]
private theorem block_37400 : checkRange factors_37400 37400 = true := by decide +kernel

private def factors_37450 : List ℕ :=
  [17, 17, 0, 0, 73, 0, 0, 17, 577, 15329,
   521, 17, 46769, 337, 41, 281, 0, 17, 17, 0,
   41, 0, 0, 241, 17, 0, 937, 41, 17, 193,
   313, 1289, 1217, 41, 17, 17, 0, 3761, 63577, 1433,
   0, 17, 193, 137, 26561, 17, 0, 11321, 281, 0]
private theorem block_37450 : checkRange factors_37450 37450 = true := by decide +kernel

private def factors_37500 : List ℕ :=
  [89, 17, 17, 0, 0, 41, 97, 0, 17, 0,
   89, 41, 17, 0, 449, 23497, 73, 617, 17, 17,
   113, 1601, 13873, 1009, 41, 17, 89, 73, 281, 17,
   0, 1129, 0, 409, 0, 17, 17, 0, 8009, 1553,
   137, 0, 17, 0, 13241, 2777, 17, 0, 9689, 0]
private theorem block_37500 : checkRange factors_37500 37500 = true := by decide +kernel

private def factors_37550 : List ℕ :=
  [0, 97, 17, 17, 1249, 0, 0, 593, 0, 17,
   0, 113, 641, 17, 6857, 41, 115769, 0, 0, 17,
   17, 97, 0, 3833, 4817, 15641, 17, 0, 0, 0,
   17, 857, 137, 113, 193, 165601, 17, 17, 241, 73,
   5153, 617, 73, 17, 0, 233, 4289, 17, 0, 89]
private theorem block_37550 : checkRange factors_37550 37550 = true := by decide +kernel

private def factors_37600 : List ℕ :=
  [41, 0, 0, 17, 17, 89, 41, 809, 0, 0,
   17, 409, 8161, 15889, 17, 89, 0, 0, 881, 4049,
   17, 17, 0, 97, 113, 0, 233, 17, 41, 809,
   137, 17, 233, 113, 41, 0, 5641, 17, 17, 313,
   12641, 41, 0, 0, 17, 0, 0, 41, 17, 257]
private theorem block_37600 : checkRange factors_37600 37600 = true := by decide +kernel

private def factors_37650 : List ℕ :=
  [38977, 257, 43649, 0, 17, 17, 1409, 0, 4337, 0,
   0, 17, 73, 233, 0, 17, 257, 0, 97, 41,
   73, 17, 17, 73, 113, 41, 13513, 137, 17, 0,
   4993, 3257, 17, 0, 0, 193, 0, 337, 17, 17,
   33289, 19433, 16993, 0, 89, 17, 113, 937, 0, 17]
private theorem block_37650 : checkRange factors_37650 37650 = true := by decide +kernel

private def factors_37700 : List ℕ :=
  [97, 0, 71633, 0, 89, 17, 17, 0, 0, 29401,
   41, 0, 17, 0, 241, 34313, 17, 881, 241, 137,
   97, 0, 17, 17, 16001, 1601, 178601, 601, 26489, 17,
   1993, 18169, 3761, 17, 6121, 73, 8233, 113, 73, 17,
   17, 2081, 0, 73, 0, 97, 17, 16633, 0, 0]
private theorem block_37700 : checkRange factors_37700 37700 = true := by decide +kernel

private def factors_37750 : List ℕ :=
  [17, 41, 0, 353, 4337, 577, 17, 17, 56737, 433,
   0, 2729, 0, 17, 41, 97, 2417, 17, 0, 673,
   41, 0, 0, 17, 17, 0, 0, 89, 15121, 281,
   17, 0, 0, 89, 17, 18313, 5081, 113, 353, 1009,
   17, 17, 41, 89, 2617, 0, 0, 17, 41, 0]
private theorem block_37750 : checkRange factors_37750 37750 = true := by decide +kernel

private def factors_37800 : List ℕ :=
  [337, 17, 0, 0, 0, 41, 1777, 17, 17, 113,
   0, 41, 0, 0, 17, 6529, 73, 97, 17, 73,
   0, 13217, 35977, 3929, 17, 17, 10601, 1289, 233, 241,
   0, 17, 0, 41, 857, 17, 0, 0, 46153, 41,
   0, 17, 17, 36721, 241, 20089, 41, 0, 17, 337]
private theorem block_37800 : checkRange factors_37800 37800 = true := by decide +kernel

private def factors_37850 : List ℕ :=
  [113, 12097, 17, 0, 0, 135913, 89, 569, 17, 17,
   0, 0, 97, 0, 0, 17, 89, 0, 457, 17,
   0, 0, 89, 1873, 41, 17, 17, 0, 193, 0,
   41, 73, 17, 0, 73, 1009, 17, 41, 457, 73,
   46649, 257, 17, 17, 97, 6473, 233, 30841, 641, 17]
private theorem block_37850 : checkRange factors_37850 37850 = true := by decide +kernel

private def factors_37900 : List ℕ :=
  [113, 0, 0, 17, 137, 0, 257, 41281, 257, 17,
   17, 569, 0, 521, 97, 41, 17, 449, 353, 0,
   17, 41, 113, 257, 433, 55217, 17, 17, 41, 20369,
   20177, 0, 0, 17, 41, 6841, 0, 17, 55073, 97,
   0, 32257, 409, 17, 17, 89, 137, 0, 0, 0]
private theorem block_37900 : checkRange factors_37900 37900 = true := by decide +kernel

private def factors_37950 : List ℕ :=
  [17, 137, 313, 0, 17, 89, 41, 73, 0, 97,
   17, 17, 41, 113, 37897, 73, 9721, 17, 977, 41,
   193, 17, 113, 457, 0, 41, 353, 17, 17, 97169,
   0, 521, 313, 193, 17, 60521, 128449, 0, 17, 4457,
   0, 97, 0, 137, 17, 17, 48817, 41, 601, 49297]
private theorem block_37950 : checkRange factors_37950 37950 = true := by decide +kernel

private def factors_38000 : List ℕ :=
  [6577, 17, 0, 41, 0, 17, 0, 0, 673, 1873,
   41, 17, 17, 113, 0, 433, 41, 140897, 17, 0,
   409, 0, 17, 70537, 337, 82657, 3697, 73, 17, 17,
   73, 0, 4297, 0, 89, 17, 97, 1321, 41, 17,
   673, 137, 0, 0, 41, 17, 17, 0, 881, 0]
private theorem block_38000 : checkRange factors_38000 38000 = true := by decide +kernel

private def factors_38050 : List ℕ :=
  [89, 41, 17, 409, 0, 769, 17, 41, 193, 0,
   89, 233, 17, 17, 0, 761, 0, 0, 0, 17,
   241, 193, 2593, 17, 7177, 641, 113, 0, 0, 17,
   17, 3257, 0, 137, 521, 41, 17, 42929, 97, 857,
   17, 0, 41, 929, 0, 33329, 17, 17, 41, 0]
private theorem block_38050 : checkRange factors_38050 38050 = true := by decide +kernel

private def factors_38100 : List ℕ :=
  [73, 0, 7321, 17, 0, 0, 313, 17, 73, 1697,
   2129, 73, 0, 17, 17, 63361, 0, 51817, 0, 401,
   17, 1033, 0, 89, 17, 0, 41, 0, 577, 233,
   17, 17, 0, 41, 449, 100313, 1361, 17, 2857, 41,
   1097, 17, 0, 0, 0, 12457, 0, 17, 17, 89]
private theorem block_38100 : checkRange factors_38100 38100 = true := by decide +kernel

private def factors_38150 : List ℕ :=
  [593, 1009, 521, 97, 17, 3217, 0, 0, 17, 0,
   16249, 41, 5449, 193, 17, 17, 39953, 41, 0, 0,
   0, 17, 80369, 73, 41, 17, 73, 17729, 137, 0,
   41, 17, 17, 857, 73, 97, 337, 0, 17, 113,
   0, 1249, 17, 59369, 0, 449, 241, 0, 17, 17]
private theorem block_38150 : checkRange factors_38150 38150 = true := by decide +kernel

private def factors_38200 : List ℕ :=
  [241, 0, 41, 641, 0, 17, 401, 1297, 41, 17,
   0, 0, 89, 2017, 769, 17, 17, 1201, 6529, 0,
   137, 41, 17, 1289, 0, 137, 17, 33961, 89, 48497,
   97, 2297, 17, 17, 0, 0, 0, 977, 89, 17,
   4721, 19289, 1489, 17, 0, 48809, 73, 4889, 0, 17]
private theorem block_38200 : checkRange factors_38200 38200 = true := by decide +kernel

private def factors_38250 : List ℕ :=
  [17, 193, 0, 76561, 73, 1697, 17, 73, 2273, 0,
   17, 113, 41, 1481, 193, 313, 17, 17, 0, 8513,
   7793, 353, 0, 17, 120193, 0, 0, 17, 0, 673,
   0, 2081, 97, 17, 17, 4937, 0, 0, 4177, 11689,
   17, 0, 0, 3329, 17, 313, 0, 41, 0, 617]
private theorem block_38250 : checkRange factors_38250 38250 = true := by decide +kernel

private def factors_38300 : List ℕ :=
  [17, 17, 97, 41, 0, 49697, 1153, 17, 281, 0,
   0, 17, 337, 0, 197233, 137, 0, 17, 17, 73,
   1033, 127649, 73, 0, 17, 41, 241, 73, 17, 353,
   73, 41, 577, 0, 17, 17, 5569, 26297, 41, 32233,
   0, 17, 0, 7673, 41, 17, 593, 97, 49633, 0]
private theorem block_38300 : checkRange factors_38300 38300 = true := by decide +kernel

private def factors_38350 : List ℕ :=
  [0, 17, 17, 2113, 601, 0, 193, 137, 17, 0,
   0, 337, 17, 12577, 0, 0, 41, 0, 17, 17,
   0, 281, 41, 617, 113, 17, 0, 11657, 0, 17,
   641, 0, 0, 0, 401, 17, 17, 4129, 569, 313,
   89, 6113, 17, 0, 7369, 73, 17, 0, 0, 97]
private theorem block_38350 : checkRange factors_38350 38350 = true := by decide +kernel

private def factors_38400 : List ℕ :=
  [73, 0, 17, 17, 137, 257, 89, 41, 577, 17,
   23689, 593, 449, 17, 0, 113, 89, 6961, 181889, 17,
   17, 1033, 257, 15761, 97, 4513, 17, 70793, 5081, 409,
   17, 0, 2017, 41593, 521, 1049, 17, 17, 809, 0,
   3001, 241, 673, 17, 97, 0, 0, 17, 41, 0]
private theorem block_38400 : checkRange factors_38400 38400 = true := by decide +kernel

private def factors_38450 : List ℕ :=
  [457, 29009, 137, 17, 17, 35993, 0, 193, 1609, 353,
   17, 41, 409, 0, 17, 73, 0, 41, 73, 4969,
   17, 17, 0, 73, 337, 0, 73, 17, 59441, 89,
   569, 17, 0, 87337, 0, 0, 0, 17, 17, 41,
   1913, 16361, 0, 0, 17, 41, 97, 0, 17, 137]
private theorem block_38450 : checkRange factors_38450 38450 = true := by decide +kernel

private def factors_38500 : List ℕ :=
  [0, 1601, 41, 2089, 17, 17, 1697, 88321, 41, 26297,
   3169, 17, 953, 3209, 0, 17, 1097, 0, 1753, 0,
   401, 17, 17, 337, 140593, 0, 0, 233, 17, 7649,
   41, 7937, 17, 2129, 0, 0, 41, 113, 17, 17,
   409, 73, 0, 41, 0, 17, 73, 0, 0, 17]
private theorem block_38500 : checkRange factors_38500 38500 = true := by decide +kernel

private def factors_38550 : List ℕ :=
  [2609, 0, 241, 0, 0, 17, 17, 953, 233, 0,
   0, 9049, 17, 78121, 233, 0, 17, 241, 89, 1289,
   0, 41, 17, 17, 0, 0, 0, 41, 89, 17,
   1321, 14009, 0, 17, 41, 0, 24889, 0, 0, 17,
   17, 0, 0, 97, 89, 233, 17, 0, 881, 601]
private theorem block_38550 : checkRange factors_38550 38550 = true := by decide +kernel

private def factors_38600 : List ℕ :=
  [17, 0, 0, 0, 1777, 521, 17, 17, 313, 0,
   0, 73, 41, 17, 73, 2633, 57041, 17, 41, 73,
   1721, 9257, 73, 17, 17, 41, 0, 9161, 0, 0,
   17, 41, 20297, 0, 17, 953, 137, 193, 97, 0,
   17, 17, 0, 0, 449, 95177, 1201, 17, 17713, 337]
private theorem block_38600 : checkRange factors_38600 38600 = true := by decide +kernel

private def factors_38650 : List ℕ :=
  [113, 17, 281, 41, 761, 0, 0, 17, 17, 41,
   1129, 0, 257, 10313, 17, 0, 41, 89, 17, 0,
   97, 0, 41, 89, 17, 17, 0, 257, 137, 257,
   953, 17, 241, 89, 73, 17, 8929, 73, 7393, 809,
   97, 17, 17, 0, 41, 73, 0, 20161, 17, 1217]
private theorem block_38650 : checkRange factors_38650 38650 = true := by decide +kernel

private def factors_38700 : List ℕ :=
  [41, 0, 17, 6329, 0, 577, 0, 41, 17, 17,
   52433, 0, 1481, 41, 0, 17, 433, 0, 3929, 17,
   0, 7873, 0, 14281, 0, 17, 17, 0, 0, 1409,
   1201, 0, 17, 0, 3769, 41, 17, 0, 0, 0,
   0, 41, 17, 17, 0, 0, 89, 2609, 41, 17]
private theorem block_38700 : checkRange factors_38700 38700 = true := by decide +kernel

private def factors_38750 : List ℕ :=
  [0, 617, 5297, 17, 41, 193, 89, 73, 0, 17,
   17, 0, 89, 113, 85889, 73, 17, 97, 73, 98081,
   17, 0, 89, 137, 1889, 2441, 17, 17, 0, 6361,
   1721, 14929, 41, 17, 32089, 401, 8089, 17, 7193, 41,
   433, 233, 0, 17, 17, 41, 0, 233, 1009, 0]
private theorem block_38750 : checkRange factors_38750 38750 = true := by decide +kernel

private def factors_38800 : List ℕ :=
  [17, 0, 457, 1249, 17, 166393, 41681, 0, 241, 0,
   17, 17, 97, 0, 1913, 137, 0, 17, 19417, 0,
   138889, 17, 0, 41, 769, 617, 113, 17, 17, 78929,
   41, 0, 97, 73, 17, 89, 41, 1801, 17, 0,
   3049, 73, 0, 193, 17, 17, 0, 353, 0, 19417]
private theorem block_38800 : checkRange factors_38800 38800 = true := by decide +kernel

private def factors_38850 : List ℕ :=
  [0, 17, 1801, 3169, 119849, 17, 8329, 10457, 41, 0,
   337, 17, 17, 137, 41, 0, 0, 113, 17, 41201,
   281, 41, 17, 0, 103409, 0, 113, 41, 17, 17,
   0, 433, 0, 0, 97, 17, 0, 457, 0, 17,
   0, 313, 977, 0, 1009, 17, 17, 99713, 8273, 41]
private theorem block_38850 : checkRange factors_38850 38850 = true := by decide +kernel

private def factors_38900 : List ℕ :=
  [0, 65657, 17, 73, 0, 41, 17, 457, 1297, 97,
   137, 73, 17, 17, 73, 0, 617, 113, 41, 17,
   0, 313, 1433, 17, 89, 0, 0, 0, 3329, 17,
   17, 0, 1153, 281, 89, 193, 17, 0, 95089, 113,
   17, 0, 9649, 0, 1153, 977, 17, 17, 193, 409]
private theorem block_38900 : checkRange factors_38900 38900 = true := by decide +kernel

private def factors_38950 : List ℕ :=
  [89, 257, 137, 17, 18049, 521, 6737, 17, 0, 41,
   0, 97, 0, 17, 17, 1657, 281, 761, 0, 0,
   17, 0, 0, 0, 17, 0, 73, 353, 0, 73,
   17, 17, 1361, 769, 73, 577, 337, 17, 0, 113,
   617, 17, 42577, 233, 41, 569, 0, 17, 17, 36097]
private theorem block_38950 : checkRange factors_38950 38950 = true := by decide +kernel

private def factors_39000 : List ℕ :=
  [41, 0, 0, 15217, 17, 0, 97, 0, 17, 0,
   0, 0, 2161, 89, 17, 17, 0, 0, 44281, 1049,
   0, 17, 41, 89, 233, 17, 97, 2153, 41, 89,
   113, 17, 17, 0, 241, 41, 193, 6089, 17, 89,
   857, 41, 17, 0, 0, 313, 49529, 137, 17, 17]
private theorem block_39000 : checkRange factors_39000 39000 = true := by decide +kernel

private def factors_39050 : List ℕ :=
  [2857, 0, 73, 1033, 0, 17, 0, 73, 97, 17,
   73, 233, 0, 41, 0, 17, 17, 0, 0, 41,
   0, 0, 17, 5233, 0, 2377, 17, 0, 97, 0,
   0, 0, 17, 17, 0, 0, 3833, 0, 0, 17,
   123601, 0, 1553, 17, 130369, 0, 0, 0, 0, 17]
private theorem block_39050 : checkRange factors_39050 39050 = true := by decide +kernel

private def factors_39100 : List ℕ :=
  [17, 166657, 89, 97, 41, 0, 17, 0, 0, 0,
   17, 24697, 89, 0, 0, 673, 17, 17, 89, 0,
   20161, 13913, 73, 17, 0, 73, 521, 17, 89, 0,
   73, 0, 0, 17, 17, 0, 937, 137, 0, 0,
   17, 193, 0, 113, 17, 41, 50857, 0, 337, 433]
private theorem block_39100 : checkRange factors_39100 39100 = true := by decide +kernel

private def factors_39150 : List ℕ :=
  [17, 17, 0, 0, 1033, 97, 89833, 17, 41, 21017,
   241, 17, 149441, 103177, 41, 113, 0, 17, 17, 409,
   0, 0, 0, 0, 17, 97, 257, 11489, 17, 137,
   641, 0, 0, 93937, 17, 17, 41, 145121, 1217, 577,
   1049, 17, 41, 257, 521, 17, 0, 337, 73, 41]
private theorem block_39150 : checkRange factors_39150 39150 = true := by decide +kernel

private def factors_39200 : List ℕ :=
  [97, 17, 17, 73, 313, 41, 73, 89, 17, 0,
   0, 36217, 17, 0, 281, 113, 193, 89, 17, 17,
   97, 127289, 0, 433, 0, 17, 137, 41, 50969, 17,
   0, 0, 0, 41, 313, 17, 17, 1097, 12577, 457,
   41, 14401, 17, 0, 14969, 0, 17, 281, 0, 42689]
private theorem block_39200 : checkRange factors_39200 39200 = true := by decide +kernel

private def factors_39250 : List ℕ :=
  [96857, 0, 17, 17, 32321, 2081, 113, 233, 0, 17,
   0, 0, 0, 17, 449, 0, 0, 977, 41, 17,
   17, 73, 97, 401, 41, 241, 17, 16097, 113, 73,
   17, 41, 577, 3833, 139361, 2657, 17, 17, 0, 30529,
   89, 2129, 0, 17, 233, 857, 89, 17, 44257, 21929]
private theorem block_39250 : checkRange factors_39250 39250 = true := by decide +kernel

private def factors_39300 : List ℕ :=
  [0, 0, 104089, 17, 17, 0, 89, 0, 0, 41,
   17, 4049, 9521, 4297, 17, 41, 137, 97, 0, 113,
   17, 17, 41, 337, 0, 2273, 1601, 17, 41, 0,
   353, 17, 0, 0, 193, 0, 593, 17, 17, 0,
   0, 73, 2833, 0, 17, 0, 0, 3001, 17, 73]
private theorem block_39300 : checkRange factors_39300 39300 = true := by decide +kernel

private def factors_39350 : List ℕ :=
  [41, 0, 73, 1033, 17, 17, 41, 641, 313, 0,
   0, 17, 2417, 41, 457, 17, 46633, 0, 617, 41,
   1097, 17, 17, 0, 26633, 3049, 11353, 23369, 17, 89,
   881, 0, 17, 58057, 0, 89, 673, 0, 17, 17,
   0, 41, 1321, 0, 97, 17, 0, 41, 5113, 17]
private theorem block_39350 : checkRange factors_39350 39350 = true := by decide +kernel

private def factors_39400 : List ℕ :=
  [0, 241, 93481, 0, 41, 17, 17, 0, 74209, 193,
   41, 137, 17, 1657, 73, 761, 17, 73, 1201, 0,
   0, 5233, 17, 17, 2473, 73, 0, 4153, 0, 17,
   0, 170473, 41, 17, 9137, 33329, 0, 6329, 41, 17,
   17, 113, 617, 0, 2689, 41, 17, 0, 257, 15313]
private theorem block_39400 : checkRange factors_39400 39400 = true := by decide +kernel

private def factors_39450 : List ℕ :=
  [17, 41, 0, 137, 769, 17729, 17, 17, 89, 233,
   20353, 7577, 10337, 17, 35569, 257, 97, 17, 89, 0,
   0, 1153, 569, 17, 17, 0, 521, 0, 0, 41,
   17, 449, 113, 0, 17, 337, 41, 73, 0, 0,
   17, 17, 41, 17569, 0, 73, 233, 17, 73, 2689]
private theorem block_39450 : checkRange factors_39450 39450 = true := by decide +kernel

private def factors_39500 : List ℕ :=
  [137, 17, 0, 0, 113, 0, 0, 17, 17, 0,
   953, 97, 1289, 23473, 17, 0, 241, 313, 17, 0,
   41, 0, 2609, 0, 17, 17, 569, 41, 281, 0,
   601, 17, 593, 41, 337, 17, 0, 4657, 0, 0,
   4441, 17, 17, 97, 521, 113, 0, 89, 17, 2833]
private theorem block_39500 : checkRange factors_39500 39500 = true := by decide +kernel

private def factors_39550 : List ℕ :=
  [157177, 7993, 17, 353, 113, 41, 601, 89, 17, 17,
   73, 41, 577, 73, 569, 17, 3217, 0, 41, 17,
   51977, 73, 197089, 89, 41, 17, 17, 2417, 409, 141353,
   37529, 0, 17, 1777, 0, 3001, 17, 401, 97, 0,
   137, 0, 17, 17, 0, 113, 41, 593, 2713, 17]
private theorem block_39550 : checkRange factors_39550 39550 = true := by decide +kernel

private def factors_39600 : List ℕ :=
  [0, 0, 41, 17, 0, 4289, 4273, 617, 97, 17,
   17, 0, 1297, 769, 5113, 41, 17, 113, 569, 46489,
   17, 0, 8609, 26681, 0, 673, 17, 17, 0, 5569,
   187049, 4657, 0, 17, 4057, 0, 73, 17, 40801, 5897,
   97, 73, 241, 17, 17, 0, 89, 521, 0, 0]
private theorem block_39600 : checkRange factors_39600 39600 = true := by decide +kernel

private def factors_39650 : List ℕ :=
  [17, 0, 89, 6073, 17, 1049, 41, 23929, 113, 7793,
   17, 17, 89, 22193, 0, 0, 4049, 17, 0, 0,
   0, 17, 0, 0, 401, 0, 0, 17, 17, 0,
   0, 0, 3449, 353, 17, 97, 0, 12953, 17, 409,
   257, 41, 233, 0, 17, 17, 457, 41, 0, 2593]
private theorem block_39650 : checkRange factors_39650 39650 = true := by decide +kernel

private def factors_39700 : List ℕ :=
  [5233, 17, 0, 0, 5153, 17, 73, 193, 113, 73,
   0, 17, 17, 281, 73, 521, 457, 73, 17, 41,
   193, 3121, 17, 233, 0, 41, 0, 137, 17, 17,
   113, 1489, 41, 194017, 0, 17, 0, 97, 41, 17,
   0, 89, 4057, 52361, 1481, 17, 17, 433, 0, 151937]
private theorem block_39700 : checkRange factors_39700 39700 = true := by decide +kernel

private def factors_39750 : List ℕ :=
  [0, 89, 17, 82657, 6449, 3889, 17, 97, 1753, 449,
   41, 0, 17, 17, 0, 0, 41, 409, 45833, 17,
   13553, 113, 241, 17, 137, 601, 281, 0, 0, 17,
   17, 0, 73, 809, 2113, 90217, 17, 73, 673, 1129,
   17, 0, 18089, 0, 0, 193, 17, 17, 2777, 12409]
private theorem block_39750 : checkRange factors_39750 39750 = true := by decide +kernel

private def factors_39800 : List ℕ :=
  [0, 41, 97, 17, 0, 0, 1697, 17, 193, 281,
   401, 0, 2473, 17, 17, 0, 176089, 5009, 0, 18553,
   17, 113, 137, 154081, 17, 4241, 0, 2113, 0, 0,
   17, 17, 0, 6353, 97, 0, 0, 17, 1409, 10321,
   89, 17, 41, 113, 0, 0, 0, 17, 17, 0]
private theorem block_39800 : checkRange factors_39800 39800 = true := by decide +kernel

private def factors_39850 : List ℕ :=
  [0, 0, 73, 0, 17, 41, 21577, 0, 17, 577,
   73, 41, 0, 73, 17, 17, 2297, 1321, 3313, 137,
   0, 17, 0, 30937, 48313, 17, 0, 0, 0, 97,
   0, 17, 17, 41, 113, 4793, 0, 241, 17, 41,
   20393, 5881, 17, 113, 0, 123001, 41, 857, 17, 17]
private theorem block_39850 : checkRange factors_39850 39850 = true := by decide +kernel

private def factors_39900 : List ℕ :=
  [193, 1321, 41, 89, 0, 17, 353, 0, 0, 17,
   0, 137, 0, 89, 21529, 17, 17, 30097, 0, 89,
   35281, 0, 17, 0, 41, 73, 17, 0, 73, 89,
   41, 97, 17, 17, 113, 0, 73, 41, 0, 17,
   0, 0, 929, 17, 4561, 2969, 104761, 257, 67801, 17]
private theorem block_39900 : checkRange factors_39900 39900 = true := by decide +kernel

private def factors_39950 : List ℕ :=
  [17, 97, 1697, 1217, 313, 1361, 17, 0, 0, 137,
   17, 0, 233, 9689, 257, 41, 17, 17, 21377, 24481,
   0, 41, 0, 17, 0, 11777, 97, 17, 41, 257,
   0, 2833, 0, 17, 17, 617, 0, 409, 193, 0,
   17, 449, 89, 233, 17, 0, 97, 113, 73, 0]
private theorem block_39950 : checkRange factors_39950 39950 = true := by decide +kernel

private def factors_40000 : List ℕ :=
  [17, 17, 89, 0, 0, 0, 41, 17, 89, 73,
   0, 17, 41, 241, 0, 433, 0, 17, 17, 41,
   0, 2657, 4513, 0, 17, 41, 0, 281, 17, 0,
   0, 68897, 38833, 0, 17, 17, 353, 0, 1433, 0,
   19433, 17, 0, 114161, 0, 17, 337, 41, 97, 0]
private theorem block_40000 : checkRange factors_40000 40000 = true := by decide +kernel

private def factors_40050 : List ℕ :=
  [0, 17, 17, 41, 0, 3793, 809, 281, 17, 617,
   41, 3593, 17, 577, 0, 409, 41, 1609, 17, 17,
   0, 73, 0, 97, 73, 17, 0, 0, 0, 17,
   0, 89, 73, 44633, 0, 17, 17, 53089, 41, 433,
   281, 89, 17, 97, 41, 569, 17, 89, 409, 78929]
private theorem block_40050 : checkRange factors_40050 40050 = true := by decide +kernel

private def factors_40100 : List ℕ :=
  [30137, 41, 17, 17, 0, 0, 193, 41, 0, 17,
   113, 40177, 0, 17, 0, 0, 0, 51481, 0, 17,
   17, 0, 1657, 0, 241, 97, 17, 89657, 241, 41,
   17, 601, 195809, 569, 141697, 41, 17, 17, 137, 577,
   0, 0, 41, 17, 73, 97, 0, 17, 41, 0]
private theorem block_40100 : checkRange factors_40100 40100 = true := by decide +kernel

private def factors_40150 : List ℕ :=
  [617, 0, 73, 17, 17, 73, 0, 601, 233, 337,
   17, 0, 449, 0, 17, 0, 0, 0, 521, 1009,
   17, 17, 0, 313, 1409, 3881, 41, 17, 0, 0,
   89, 17, 113, 41, 3457, 137, 89, 17, 17, 41,
   97, 977, 0, 1481, 17, 233, 89, 0, 17, 0]
private theorem block_40150 : checkRange factors_40150 40150 = true := by decide +kernel

private def factors_40200 : List ℕ :=
  [34273, 0, 27449, 1697, 17, 17, 0, 123121, 337, 1433,
   2777, 17, 0, 0, 0, 17, 74257, 41, 7001, 257,
   73, 17, 17, 113, 41, 73, 233, 3041, 17, 1481,
   41, 30593, 17, 137, 3529, 0, 257, 0, 17, 17,
   0, 0, 97, 10753, 977, 17, 0, 31601, 0, 17]
private theorem block_40200 : checkRange factors_40200 40200 = true := by decide +kernel

private def factors_40250 : List ℕ :=
  [0, 0, 41, 0, 241, 17, 17, 61553, 41, 89,
   0, 881, 17, 0, 0, 41, 17, 97, 0, 89,
   0, 41, 17, 17, 0, 89, 0, 0, 457, 17,
   137, 4001, 60497, 17, 0, 89, 193, 97, 121321, 17,
   17, 16097, 55633, 41, 937, 113, 17, 313, 73, 41]
private theorem block_40250 : checkRange factors_40250 40250 = true := by decide +kernel

private def factors_40300 : List ℕ :=
  [17, 73, 0, 641, 0, 0, 17, 17, 281, 0,
   199081, 4337, 41, 17, 4937, 0, 0, 17, 0, 97,
   7753, 0, 137, 17, 17, 0, 5009, 0, 0, 0,
   17, 0, 0, 0, 17, 0, 113, 0, 281, 97,
   17, 17, 0, 577, 0, 113, 0, 17, 89, 0]
private theorem block_40300 : checkRange factors_40300 40300 = true := by decide +kernel

private def factors_40350 : List ℕ :=
  [3313, 17, 0, 41, 16057, 1433, 0, 17, 17, 17209,
   881, 0, 769, 73, 17, 241, 73, 43649, 17, 241,
   137, 73, 0, 0, 17, 17, 601, 0, 7993, 449,
   183569, 17, 769, 337, 97, 17, 113, 193, 41, 353,
   0, 17, 17, 0, 41, 0, 409, 4441, 17, 0]
private theorem block_40350 : checkRange factors_40350 40350 = true := by decide +kernel

private def factors_40400 : List ℕ :=
  [0, 0, 17, 1913, 0, 857, 1801, 4337, 17, 17,
   0, 2617, 137, 0, 3769, 17, 41, 137, 953, 17,
   0, 0, 41, 0, 2657, 17, 17, 0, 233, 41,
   0, 0, 17, 3049, 10313, 41, 17, 89, 0, 73,
   449, 0, 17, 17, 73, 0, 0, 73, 433, 17]
private theorem block_40400 : checkRange factors_40400 40400 = true := by decide +kernel

private def factors_40450 : List ℕ :=
  [0, 0, 0, 17, 23209, 0, 313, 41, 113, 17,
   17, 97, 641, 41, 0, 95009, 17, 1097, 56809, 0,
   17, 1193, 7561, 187441, 409, 0, 17, 17, 257, 193,
   241, 97, 22073, 17, 0, 0, 313, 17, 7537, 761,
   2729, 0, 193, 17, 17, 241, 337, 0, 41, 113]
private theorem block_40450 : checkRange factors_40450 40450 = true := by decide +kernel

private def factors_40500 : List ℕ :=
  [17, 1721, 57457, 23297, 17, 8753, 0, 137, 937, 73,
   17, 17, 73, 97, 5441, 0, 0, 17, 521, 0,
   73, 17, 433, 0, 26633, 401, 89, 17, 17, 54673,
   0, 2273, 6529, 97, 17, 1201, 89, 0, 17, 41,
   0, 953, 89, 0, 17, 17, 80369, 4201, 11953, 137]
private theorem block_40500 : checkRange factors_40500 40500 = true := by decide +kernel

private def factors_40550 : List ℕ :=
  [1009, 17, 41, 26297, 137, 17, 281, 0, 41, 0,
   0, 17, 17, 1889, 7817, 0, 0, 193, 17, 4297,
   1657, 113, 17, 0, 0, 0, 34273, 353, 17, 17,
   41, 18713, 73, 5441, 29537, 17, 41, 0, 0, 17,
   73, 0, 809, 41, 87721, 17, 17, 17737, 61673, 41]
private theorem block_40550 : checkRange factors_40550 40550 = true := by decide +kernel

private def factors_40600 : List ℕ :=
  [76673, 4073, 17, 0, 0, 7457, 17, 0, 0, 0,
   97, 449, 17, 17, 69833, 89, 1993, 0, 0, 17,
   41113, 41, 1657, 17, 233, 89, 0, 41, 7681, 17,
   17, 89, 0, 2153, 41, 19577, 17, 0, 1801, 641,
   17, 89, 0, 0, 137, 1553, 17, 17, 0, 0]
private theorem block_40600 : checkRange factors_40600 40600 = true := by decide +kernel

private def factors_40650 : List ℕ :=
  [0, 0, 281, 17, 0, 73, 1873, 17, 73, 3209,
   857, 233, 41, 17, 17, 2593, 73, 0, 41, 0,
   17, 337, 193, 19489, 17, 41, 617, 0, 20521, 1321,
   17, 17, 169657, 2593, 113, 193, 137, 17, 0, 521,
   0, 17, 233, 4129, 10369, 2393, 0, 17, 17, 0]
private theorem block_40650 : checkRange factors_40650 40650 = true := by decide +kernel

private def factors_40700 : List ℕ :=
  [673, 83233, 569, 41, 17, 0, 4937, 97, 17, 41,
   1097, 0, 0, 1321, 17, 17, 41, 0, 257, 0,
   89, 17, 41, 1601, 0, 17, 0, 97, 73, 0,
   89, 17, 17, 137, 2777, 257, 73, 0, 17, 73,
   8273, 0, 17, 0, 41, 0, 8329, 113, 17, 17]
private theorem block_40700 : checkRange factors_40700 40700 = true := by decide +kernel

private def factors_40750 : List ℕ :=
  [41, 5641, 97, 4241, 857, 17, 569, 41, 601, 17,
   193, 0, 41897, 41, 44417, 17, 17, 617, 0, 313,
   6833, 0, 17, 193, 0, 0, 17, 6793, 0, 0,
   0, 137, 17, 17, 0, 41, 38329, 8209, 113, 17,
   401, 41, 1873, 17, 12073, 7841, 2081, 113, 41, 17]
private theorem block_40750 : checkRange factors_40750 40750 = true := by decide +kernel

private def factors_40800 : List ℕ :=
  [17, 73, 0, 89, 41, 409, 17, 0, 0, 73,
   17, 929, 73, 23297, 0, 2441, 17, 17, 0, 89,
   15377, 6689, 0, 17, 97, 0, 41, 17, 137, 21713,
   53161, 0, 41, 17, 17, 0, 45289, 281, 113, 41,
   17, 617, 0, 809, 17, 41, 977, 241, 0, 97]
private theorem block_40800 : checkRange factors_40800 40800 = true := by decide +kernel

private def factors_40850 : List ℕ :=
  [17, 17, 0, 0, 0, 0, 29833, 17, 1361, 0,
   113, 17, 0, 0, 0, 193, 0, 17, 17, 97,
   137, 929, 7177, 41, 17, 0, 0, 73, 17, 1753,
   41, 433, 73, 409, 17, 17, 41, 0, 233, 449,
   0, 17, 89, 313, 233, 17, 8233, 4561, 89, 977]
private theorem block_40850 : checkRange factors_40850 40850 = true := by decide +kernel

private def factors_40900 : List ℕ :=
  [281, 17, 17, 0, 63649, 44497, 0, 0, 17, 1297,
   113, 3529, 17, 0, 41, 0, 409, 0, 17, 17,
   577, 41, 0, 313, 0, 17, 401, 41, 53569, 17,
   353, 84449, 3529, 281, 0, 17, 17, 761, 3257, 0,
   929, 0, 17, 0, 641, 2857, 17, 73, 11393, 41]
private theorem block_40900 : checkRange factors_40900 40900 = true := by decide +kernel

private def factors_40950 : List ℕ :=
  [73, 113, 17, 17, 0, 41, 4409, 0, 73, 17,
   137, 0, 41, 17, 0, 137, 97, 3329, 41, 17,
   17, 89, 0, 113, 0, 257, 17, 241, 0, 12049,
   17, 89, 3889, 0, 0, 0, 17, 17, 0, 110641,
   41, 0, 257, 17, 409, 2857, 41, 17, 97, 20873]
private theorem block_40950 : checkRange factors_40950 40950 = true := by decide +kernel

private def factors_41000 : List ℕ :=
  [0, 0, 149953, 17, 17, 13697, 19009, 137, 337, 41,
   17, 10289, 0, 401, 17, 0, 0, 8713, 97, 0,
   17, 17, 0, 73, 5857, 0, 0, 17, 73, 149561,
   0, 17, 0, 0, 4969, 1129, 0, 17, 17, 521,
   0, 8929, 0, 97, 17, 0, 433, 0, 17, 4457]
private theorem block_41000 : checkRange factors_41000 41000 = true := by decide +kernel

private def factors_41050 : List ℕ :=
  [41, 0, 0, 0, 17, 17, 0, 337, 193, 73009,
   89, 17, 19553, 97, 113, 17, 0, 457, 0, 0,
   89, 17, 17, 4297, 4177, 0, 89, 6113, 17, 0,
   5897, 0, 17, 0, 0, 41, 89, 457, 17, 17,
   233, 41, 241, 73, 0, 17, 73, 137, 13553, 17]
private theorem block_41050 : checkRange factors_41050 41050 = true := by decide +kernel

private def factors_41100 : List ℕ :=
  [5441, 73, 137, 641, 73, 17, 17, 521, 0, 761,
   0, 0, 17, 41, 0, 97, 17, 1049, 281, 41,
   0, 233, 17, 17, 0, 21313, 41, 113, 68713, 17,
   0, 769, 41, 17, 673, 0, 113, 0, 0, 17,
   17, 17713, 881, 0, 137, 0, 17, 1289, 110609, 89]
private theorem block_41100 : checkRange factors_41100 41100 = true := by decide +kernel

private def factors_41150 : List ℕ :=
  [17, 281, 4889, 353, 41, 27673, 17, 17, 233, 89,
   41, 0, 9377, 17, 11633, 89, 73, 17, 977, 73,
   337, 0, 457, 17, 17, 89, 13697, 73, 1009, 569,
   17, 281, 0, 0, 17, 0, 0, 0, 1321, 0,
   17, 17, 97, 0, 0, 41, 0, 17, 0, 113]
private theorem block_41150 : checkRange factors_41150 41150 = true := by decide +kernel

private def factors_41200 : List ℕ :=
  [2633, 17, 0, 241, 2897, 0, 313, 17, 17, 3833,
   521, 2017, 97, 0, 17, 60089, 2441, 577, 17, 337,
   1033, 977, 1321, 433, 17, 17, 0, 28201, 0, 2281,
   0, 17, 257, 569, 137, 17, 41, 97, 89, 73,
   113, 17, 17, 0, 8969, 11489, 0, 73, 17, 41]
private theorem block_41200 : checkRange factors_41200 41200 = true := by decide +kernel

private def factors_41250 : List ℕ :=
  [73, 193, 17, 0, 89, 41, 0, 97, 17, 17,
   0, 1481, 857, 0, 89, 17, 0, 2521, 0, 17,
   0, 569, 12049, 0, 38921, 17, 17, 41, 401, 0,
   641, 137, 17, 41, 0, 0, 17, 0, 1049, 97,
   41, 0, 17, 17, 2137, 49369, 41, 0, 0, 17]
private theorem block_41250 : checkRange factors_41250 41250 = true := by decide +kernel

private def factors_41300 : List ℕ :=
  [10289, 1249, 8209, 17, 72353, 0, 40169, 0, 0, 17,
   17, 593, 73, 4049, 433, 73, 17, 0, 41, 0,
   17, 0, 1553, 73, 41, 409, 17, 17, 0, 137,
   13841, 41, 0, 17, 97, 40129, 2081, 17, 449, 193,
   0, 119129, 10321, 17, 17, 337, 19553, 83873, 1289, 0]
private theorem block_41300 : checkRange factors_41300 41300 = true := by decide +kernel

private def factors_41350 : List ℕ :=
  [17, 0, 193, 89, 17, 0, 2609, 0, 0, 41,
   17, 17, 113, 0, 0, 41, 2753, 17, 0, 40993,
   0, 17, 41, 673, 0, 0, 137, 17, 17, 2729,
   0, 1129, 0, 0, 17, 73, 97, 0, 17, 128761,
   0, 233, 31849, 73, 17, 17, 73, 4057, 0, 281]
private theorem block_41350 : checkRange factors_41350 41350 = true := by decide +kernel

private def factors_41400 : List ℕ :=
  [41, 17, 0, 113, 0, 17, 41, 23041, 641, 0,
   67961, 17, 17, 41, 401, 0, 89, 0, 17, 41,
   2129, 7457, 17, 0, 3121, 113, 89, 172993, 17, 17,
   0, 97, 89, 8233, 0, 17, 0, 3697, 0, 17,
   0, 41, 89, 44641, 193, 17, 17, 41, 353, 0]
private theorem block_41400 : checkRange factors_41400 41400 = true := by decide +kernel

private def factors_41450 : List ℕ :=
  [0, 97, 17, 0, 41, 0, 17, 193, 73, 241,
   41, 73, 17, 17, 0, 0, 73, 113761, 15649, 17,
   0, 1433, 0, 17, 0, 113, 3881, 5897, 0, 17,
   17, 0, 41, 97, 0, 2017, 17, 0, 41, 257,
   17, 37369, 0, 3761, 953, 41, 17, 17, 1129, 0]
private theorem block_41450 : checkRange factors_41450 41450 = true := by decide +kernel

private def factors_41500 : List ℕ :=
  [0, 41, 1297, 17, 257, 89, 257, 17, 137, 449,
   18553, 1753, 0, 17, 17, 89, 113, 857, 0, 313,
   17, 89, 0, 41, 17, 0, 0, 2801, 97, 41,
   17, 17, 193, 0, 73, 0, 41, 17, 113, 73,
   0, 17, 41, 0, 457, 193, 133657, 17, 17, 313]
private theorem block_41500 : checkRange factors_41500 41500 = true := by decide +kernel

private def factors_41550 : List ℕ :=
  [0, 0, 6217, 0, 17, 137, 233, 0, 17, 1009,
   521, 83257, 0, 0, 17, 17, 21481, 7057, 2297, 0,
   41, 17, 881, 0, 241, 17, 196033, 41, 601, 113,
   97, 17, 17, 41, 0, 641, 24593, 233, 17, 101537,
   577, 0, 17, 233, 89, 4793, 0, 0, 17, 17]
private theorem block_41550 : checkRange factors_41550 41550 = true := by decide +kernel

private def factors_41600 : List ℕ :=
  [97, 0, 3329, 137, 73, 17, 55609, 73, 0, 17,
   89, 41, 73, 0, 0, 17, 17, 0, 41, 1873,
   89, 28921, 17, 409, 41, 97, 17, 37201, 521, 113,
   0, 10009, 17, 17, 0, 0, 353, 193, 0, 17,
   0, 0, 1433, 17, 673, 97, 41, 152857, 0, 17]
private theorem block_41600 : checkRange factors_41600 41600 = true := by decide +kernel

private def factors_41650 : List ℕ :=
  [17, 113, 41, 48449, 0, 0, 17, 0, 59441, 41,
   17, 0, 0, 1553, 1193, 41, 17, 17, 4049, 0,
   0, 353, 0, 17, 809, 0, 1609, 17, 0, 401,
   73, 20393, 337, 17, 17, 73, 0, 41, 73, 7121,
   17, 0, 113, 41, 17, 83257, 0, 97, 761, 89]
private theorem block_41650 : checkRange factors_41650 41650 = true := by decide +kernel

private def factors_41700 : List ℕ :=
  [17, 17, 0, 1601, 1361, 0, 41, 17, 313, 89,
   1481, 17, 0, 281, 0, 13841, 1993, 17, 17, 0,
   25873, 0, 97, 3697, 17, 193, 449, 88513, 17, 21601,
   17449, 337, 1777, 0, 17, 17, 1201, 0, 193, 39953,
   137, 17, 97, 281, 641, 17, 257, 41, 569, 11321]
private theorem block_41700 : checkRange factors_41700 41700 = true := by decide +kernel

private def factors_41750 : List ℕ :=
  [73, 17, 17, 73, 0, 1873, 8081, 0, 17, 0,
   0, 73, 17, 257, 113, 1153, 0, 3041, 17, 17,
   0, 92297, 89, 32057, 97, 17, 281, 1153, 257, 17,
   0, 26017, 41, 52697, 0, 17, 17, 137, 41, 233,
   30161, 2713, 17, 106297, 97, 0, 17, 0, 89, 521]
private theorem block_41750 : checkRange factors_41750 41750 = true := by decide +kernel

private def factors_41800 : List ℕ :=
  [929, 353, 17, 17, 5801, 113, 0, 673, 0, 17,
   41, 241, 409, 17, 113, 241, 41, 0, 0, 17,
   17, 433, 0, 41, 0, 1009, 17, 11257, 0, 41,
   17, 73, 313, 75793, 73, 0, 17, 17, 6121, 97,
   569, 153353, 0, 17, 337, 1193, 7841, 17, 0, 26921]
private theorem block_41800 : checkRange factors_41800 41800 = true := by decide +kernel

private def factors_41850 : List ℕ :=
  [0, 41, 77849, 17, 17, 113, 16417, 41, 0, 353,
   17, 89, 313, 4817, 17, 0, 857, 115561, 6073, 929,
   17, 17, 0, 36137, 0, 0, 977, 17, 98729, 3041,
   19801, 17, 0, 1409, 0, 4289, 4129, 17, 17, 3049,
   0, 97, 41, 337, 17, 0, 73, 2113, 17, 73]
private theorem block_41850 : checkRange factors_41850 41850 = true := by decide +kernel

private def factors_41900 : List ℕ :=
  [769, 12161, 0, 2081, 17, 17, 0, 73, 0, 39233,
   617, 17, 433, 3889, 0, 17, 97, 33113, 113, 137,
   769, 17, 17, 0, 137, 809, 241, 113, 17, 6577,
   0, 193, 17, 41, 601, 0, 97, 0, 17, 17,
   1097, 241, 2657, 168281, 14537, 17, 41, 937, 0, 17]
private theorem block_41900 : checkRange factors_41900 41900 = true := by decide +kernel

private def factors_41950 : List ℕ :=
  [89, 20353, 41, 0, 0, 17, 17, 8377, 449, 0,
   89, 281, 17, 40801, 0, 25609, 17, 4673, 97, 73,
   80273, 0, 17, 17, 41, 52561, 89, 73, 0, 17,
   41, 457, 6841, 17, 3361, 0, 0, 41, 97, 17,
   17, 1609, 0, 41, 281, 4337, 17, 126233, 0, 0]
private theorem block_41950 : checkRange factors_41950 41950 = true := by decide +kernel

private theorem range_33500 : ∀ j, 33500 ≤ j → j < 34000 → ∃ q, checkOne j q = true :=
  (merge_range
    (merge_range
      (merge_range
        (checkRange_sound factors_33500 33500 block_33500)
        (checkRange_sound factors_33550 33550 block_33550))
      (merge_range
        (checkRange_sound factors_33600 33600 block_33600)
        (merge_range
          (checkRange_sound factors_33650 33650 block_33650)
          (checkRange_sound factors_33700 33700 block_33700))))
    (merge_range
      (merge_range
        (checkRange_sound factors_33750 33750 block_33750)
        (checkRange_sound factors_33800 33800 block_33800))
      (merge_range
        (checkRange_sound factors_33850 33850 block_33850)
        (merge_range
          (checkRange_sound factors_33900 33900 block_33900)
          (checkRange_sound factors_33950 33950 block_33950)))))

private theorem range_34000 : ∀ j, 34000 ≤ j → j < 34500 → ∃ q, checkOne j q = true :=
  (merge_range
    (merge_range
      (merge_range
        (checkRange_sound factors_34000 34000 block_34000)
        (checkRange_sound factors_34050 34050 block_34050))
      (merge_range
        (checkRange_sound factors_34100 34100 block_34100)
        (merge_range
          (checkRange_sound factors_34150 34150 block_34150)
          (checkRange_sound factors_34200 34200 block_34200))))
    (merge_range
      (merge_range
        (checkRange_sound factors_34250 34250 block_34250)
        (checkRange_sound factors_34300 34300 block_34300))
      (merge_range
        (checkRange_sound factors_34350 34350 block_34350)
        (merge_range
          (checkRange_sound factors_34400 34400 block_34400)
          (checkRange_sound factors_34450 34450 block_34450)))))

private theorem range_34500 : ∀ j, 34500 ≤ j → j < 35000 → ∃ q, checkOne j q = true :=
  (merge_range
    (merge_range
      (merge_range
        (checkRange_sound factors_34500 34500 block_34500)
        (checkRange_sound factors_34550 34550 block_34550))
      (merge_range
        (checkRange_sound factors_34600 34600 block_34600)
        (merge_range
          (checkRange_sound factors_34650 34650 block_34650)
          (checkRange_sound factors_34700 34700 block_34700))))
    (merge_range
      (merge_range
        (checkRange_sound factors_34750 34750 block_34750)
        (checkRange_sound factors_34800 34800 block_34800))
      (merge_range
        (checkRange_sound factors_34850 34850 block_34850)
        (merge_range
          (checkRange_sound factors_34900 34900 block_34900)
          (checkRange_sound factors_34950 34950 block_34950)))))

private theorem range_35000 : ∀ j, 35000 ≤ j → j < 35500 → ∃ q, checkOne j q = true :=
  (merge_range
    (merge_range
      (merge_range
        (checkRange_sound factors_35000 35000 block_35000)
        (checkRange_sound factors_35050 35050 block_35050))
      (merge_range
        (checkRange_sound factors_35100 35100 block_35100)
        (merge_range
          (checkRange_sound factors_35150 35150 block_35150)
          (checkRange_sound factors_35200 35200 block_35200))))
    (merge_range
      (merge_range
        (checkRange_sound factors_35250 35250 block_35250)
        (checkRange_sound factors_35300 35300 block_35300))
      (merge_range
        (checkRange_sound factors_35350 35350 block_35350)
        (merge_range
          (checkRange_sound factors_35400 35400 block_35400)
          (checkRange_sound factors_35450 35450 block_35450)))))

private theorem range_35500 : ∀ j, 35500 ≤ j → j < 36000 → ∃ q, checkOne j q = true :=
  (merge_range
    (merge_range
      (merge_range
        (checkRange_sound factors_35500 35500 block_35500)
        (checkRange_sound factors_35550 35550 block_35550))
      (merge_range
        (checkRange_sound factors_35600 35600 block_35600)
        (merge_range
          (checkRange_sound factors_35650 35650 block_35650)
          (checkRange_sound factors_35700 35700 block_35700))))
    (merge_range
      (merge_range
        (checkRange_sound factors_35750 35750 block_35750)
        (checkRange_sound factors_35800 35800 block_35800))
      (merge_range
        (checkRange_sound factors_35850 35850 block_35850)
        (merge_range
          (checkRange_sound factors_35900 35900 block_35900)
          (checkRange_sound factors_35950 35950 block_35950)))))

private theorem range_36000 : ∀ j, 36000 ≤ j → j < 36500 → ∃ q, checkOne j q = true :=
  (merge_range
    (merge_range
      (merge_range
        (checkRange_sound factors_36000 36000 block_36000)
        (checkRange_sound factors_36050 36050 block_36050))
      (merge_range
        (checkRange_sound factors_36100 36100 block_36100)
        (merge_range
          (checkRange_sound factors_36150 36150 block_36150)
          (checkRange_sound factors_36200 36200 block_36200))))
    (merge_range
      (merge_range
        (checkRange_sound factors_36250 36250 block_36250)
        (checkRange_sound factors_36300 36300 block_36300))
      (merge_range
        (checkRange_sound factors_36350 36350 block_36350)
        (merge_range
          (checkRange_sound factors_36400 36400 block_36400)
          (checkRange_sound factors_36450 36450 block_36450)))))

private theorem range_36500 : ∀ j, 36500 ≤ j → j < 37000 → ∃ q, checkOne j q = true :=
  (merge_range
    (merge_range
      (merge_range
        (checkRange_sound factors_36500 36500 block_36500)
        (checkRange_sound factors_36550 36550 block_36550))
      (merge_range
        (checkRange_sound factors_36600 36600 block_36600)
        (merge_range
          (checkRange_sound factors_36650 36650 block_36650)
          (checkRange_sound factors_36700 36700 block_36700))))
    (merge_range
      (merge_range
        (checkRange_sound factors_36750 36750 block_36750)
        (checkRange_sound factors_36800 36800 block_36800))
      (merge_range
        (checkRange_sound factors_36850 36850 block_36850)
        (merge_range
          (checkRange_sound factors_36900 36900 block_36900)
          (checkRange_sound factors_36950 36950 block_36950)))))

private theorem range_37000 : ∀ j, 37000 ≤ j → j < 37500 → ∃ q, checkOne j q = true :=
  (merge_range
    (merge_range
      (merge_range
        (checkRange_sound factors_37000 37000 block_37000)
        (checkRange_sound factors_37050 37050 block_37050))
      (merge_range
        (checkRange_sound factors_37100 37100 block_37100)
        (merge_range
          (checkRange_sound factors_37150 37150 block_37150)
          (checkRange_sound factors_37200 37200 block_37200))))
    (merge_range
      (merge_range
        (checkRange_sound factors_37250 37250 block_37250)
        (checkRange_sound factors_37300 37300 block_37300))
      (merge_range
        (checkRange_sound factors_37350 37350 block_37350)
        (merge_range
          (checkRange_sound factors_37400 37400 block_37400)
          (checkRange_sound factors_37450 37450 block_37450)))))

private theorem range_37500 : ∀ j, 37500 ≤ j → j < 38000 → ∃ q, checkOne j q = true :=
  (merge_range
    (merge_range
      (merge_range
        (checkRange_sound factors_37500 37500 block_37500)
        (checkRange_sound factors_37550 37550 block_37550))
      (merge_range
        (checkRange_sound factors_37600 37600 block_37600)
        (merge_range
          (checkRange_sound factors_37650 37650 block_37650)
          (checkRange_sound factors_37700 37700 block_37700))))
    (merge_range
      (merge_range
        (checkRange_sound factors_37750 37750 block_37750)
        (checkRange_sound factors_37800 37800 block_37800))
      (merge_range
        (checkRange_sound factors_37850 37850 block_37850)
        (merge_range
          (checkRange_sound factors_37900 37900 block_37900)
          (checkRange_sound factors_37950 37950 block_37950)))))

private theorem range_38000 : ∀ j, 38000 ≤ j → j < 38500 → ∃ q, checkOne j q = true :=
  (merge_range
    (merge_range
      (merge_range
        (checkRange_sound factors_38000 38000 block_38000)
        (checkRange_sound factors_38050 38050 block_38050))
      (merge_range
        (checkRange_sound factors_38100 38100 block_38100)
        (merge_range
          (checkRange_sound factors_38150 38150 block_38150)
          (checkRange_sound factors_38200 38200 block_38200))))
    (merge_range
      (merge_range
        (checkRange_sound factors_38250 38250 block_38250)
        (checkRange_sound factors_38300 38300 block_38300))
      (merge_range
        (checkRange_sound factors_38350 38350 block_38350)
        (merge_range
          (checkRange_sound factors_38400 38400 block_38400)
          (checkRange_sound factors_38450 38450 block_38450)))))

private theorem range_38500 : ∀ j, 38500 ≤ j → j < 39000 → ∃ q, checkOne j q = true :=
  (merge_range
    (merge_range
      (merge_range
        (checkRange_sound factors_38500 38500 block_38500)
        (checkRange_sound factors_38550 38550 block_38550))
      (merge_range
        (checkRange_sound factors_38600 38600 block_38600)
        (merge_range
          (checkRange_sound factors_38650 38650 block_38650)
          (checkRange_sound factors_38700 38700 block_38700))))
    (merge_range
      (merge_range
        (checkRange_sound factors_38750 38750 block_38750)
        (checkRange_sound factors_38800 38800 block_38800))
      (merge_range
        (checkRange_sound factors_38850 38850 block_38850)
        (merge_range
          (checkRange_sound factors_38900 38900 block_38900)
          (checkRange_sound factors_38950 38950 block_38950)))))

private theorem range_39000 : ∀ j, 39000 ≤ j → j < 39500 → ∃ q, checkOne j q = true :=
  (merge_range
    (merge_range
      (merge_range
        (checkRange_sound factors_39000 39000 block_39000)
        (checkRange_sound factors_39050 39050 block_39050))
      (merge_range
        (checkRange_sound factors_39100 39100 block_39100)
        (merge_range
          (checkRange_sound factors_39150 39150 block_39150)
          (checkRange_sound factors_39200 39200 block_39200))))
    (merge_range
      (merge_range
        (checkRange_sound factors_39250 39250 block_39250)
        (checkRange_sound factors_39300 39300 block_39300))
      (merge_range
        (checkRange_sound factors_39350 39350 block_39350)
        (merge_range
          (checkRange_sound factors_39400 39400 block_39400)
          (checkRange_sound factors_39450 39450 block_39450)))))

private theorem range_39500 : ∀ j, 39500 ≤ j → j < 40000 → ∃ q, checkOne j q = true :=
  (merge_range
    (merge_range
      (merge_range
        (checkRange_sound factors_39500 39500 block_39500)
        (checkRange_sound factors_39550 39550 block_39550))
      (merge_range
        (checkRange_sound factors_39600 39600 block_39600)
        (merge_range
          (checkRange_sound factors_39650 39650 block_39650)
          (checkRange_sound factors_39700 39700 block_39700))))
    (merge_range
      (merge_range
        (checkRange_sound factors_39750 39750 block_39750)
        (checkRange_sound factors_39800 39800 block_39800))
      (merge_range
        (checkRange_sound factors_39850 39850 block_39850)
        (merge_range
          (checkRange_sound factors_39900 39900 block_39900)
          (checkRange_sound factors_39950 39950 block_39950)))))

private theorem range_40000 : ∀ j, 40000 ≤ j → j < 40500 → ∃ q, checkOne j q = true :=
  (merge_range
    (merge_range
      (merge_range
        (checkRange_sound factors_40000 40000 block_40000)
        (checkRange_sound factors_40050 40050 block_40050))
      (merge_range
        (checkRange_sound factors_40100 40100 block_40100)
        (merge_range
          (checkRange_sound factors_40150 40150 block_40150)
          (checkRange_sound factors_40200 40200 block_40200))))
    (merge_range
      (merge_range
        (checkRange_sound factors_40250 40250 block_40250)
        (checkRange_sound factors_40300 40300 block_40300))
      (merge_range
        (checkRange_sound factors_40350 40350 block_40350)
        (merge_range
          (checkRange_sound factors_40400 40400 block_40400)
          (checkRange_sound factors_40450 40450 block_40450)))))

private theorem range_40500 : ∀ j, 40500 ≤ j → j < 41000 → ∃ q, checkOne j q = true :=
  (merge_range
    (merge_range
      (merge_range
        (checkRange_sound factors_40500 40500 block_40500)
        (checkRange_sound factors_40550 40550 block_40550))
      (merge_range
        (checkRange_sound factors_40600 40600 block_40600)
        (merge_range
          (checkRange_sound factors_40650 40650 block_40650)
          (checkRange_sound factors_40700 40700 block_40700))))
    (merge_range
      (merge_range
        (checkRange_sound factors_40750 40750 block_40750)
        (checkRange_sound factors_40800 40800 block_40800))
      (merge_range
        (checkRange_sound factors_40850 40850 block_40850)
        (merge_range
          (checkRange_sound factors_40900 40900 block_40900)
          (checkRange_sound factors_40950 40950 block_40950)))))

private theorem range_41000 : ∀ j, 41000 ≤ j → j < 41500 → ∃ q, checkOne j q = true :=
  (merge_range
    (merge_range
      (merge_range
        (checkRange_sound factors_41000 41000 block_41000)
        (checkRange_sound factors_41050 41050 block_41050))
      (merge_range
        (checkRange_sound factors_41100 41100 block_41100)
        (merge_range
          (checkRange_sound factors_41150 41150 block_41150)
          (checkRange_sound factors_41200 41200 block_41200))))
    (merge_range
      (merge_range
        (checkRange_sound factors_41250 41250 block_41250)
        (checkRange_sound factors_41300 41300 block_41300))
      (merge_range
        (checkRange_sound factors_41350 41350 block_41350)
        (merge_range
          (checkRange_sound factors_41400 41400 block_41400)
          (checkRange_sound factors_41450 41450 block_41450)))))

private theorem range_41500 : ∀ j, 41500 ≤ j → j < 42000 → ∃ q, checkOne j q = true :=
  (merge_range
    (merge_range
      (merge_range
        (checkRange_sound factors_41500 41500 block_41500)
        (checkRange_sound factors_41550 41550 block_41550))
      (merge_range
        (checkRange_sound factors_41600 41600 block_41600)
        (merge_range
          (checkRange_sound factors_41650 41650 block_41650)
          (checkRange_sound factors_41700 41700 block_41700))))
    (merge_range
      (merge_range
        (checkRange_sound factors_41750 41750 block_41750)
        (checkRange_sound factors_41800 41800 block_41800))
      (merge_range
        (checkRange_sound factors_41850 41850 block_41850)
        (merge_range
          (checkRange_sound factors_41900 41900 block_41900)
          (checkRange_sound factors_41950 41950 block_41950)))))

private theorem checkOne_all : ∀ j, 33500 ≤ j → j < 42000 → ∃ q, checkOne j q = true :=
  (merge_range
    (merge_range
      (merge_range
        (merge_range
          range_33500
          range_34000)
        (merge_range
          range_34500
          range_35000))
      (merge_range
        (merge_range
          range_35500
          range_36000)
        (merge_range
          range_36500
          range_37000)))
    (merge_range
      (merge_range
        (merge_range
          range_37500
          range_38000)
        (merge_range
          range_38500
          range_39000))
      (merge_range
        (merge_range
          range_39500
          range_40000)
        (merge_range
          range_40500
          (merge_range
            range_41000
            range_41500)))))

theorem main_leaf : OMA.R_mo_470571_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1.H2 := by
  intro m hlo hhi hodd hp hdvd
  obtain ⟨j, hj⟩ := hodd
  have hmj : m = 2 * j + 1 := by omega
  obtain ⟨q, hcheck⟩ := checkOne_all j (by omega) (by omega)
  simp only [checkOne, ← hmj] at hcheck
  set p : ℕ := (2 * m) ^ 4 + 1 with hp_def
  cases hq : Nat.beq q 0
  · simp only [hq, Bool.and_eq_true, Nat.blt_eq] at hcheck
    have hdiv : q ∣ p := Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true hcheck.2)
    rcases hp.eq_one_or_self_of_dvd q hdiv with hone | heq
    · exact (ne_of_gt hcheck.1.1) hone
    · exact (ne_of_lt hcheck.1.2) heq
  · simp only [hq] at hcheck
    set M : ℕ := p ^ 2 with hM
    have hM_gt : 1 < M := by
      have hpos : 1 ≤ (2 * m) ^ 4 := Nat.one_le_pow _ _ (by omega)
      rw [hM, hp_def]
      nlinarith
    have hexp : m ^ 4 < 2 ^ 66 := by
      exact lt_of_le_of_lt (Nat.pow_le_pow_left hhi 4) (by decide +kernel)
    have hpow : 2 ^ (4 * m ^ 4) = 16 ^ (m ^ 4) := by rw [pow_mul]; norm_num
    rw [hpow] at hdvd
    have hzero := Nat.mod_eq_zero_of_dvd hdvd
    rw [powModAux_eq_mod M 16 (m ^ 4) hM_gt hexp, Nat.mod_add_mod, hzero] at hcheck
    simp at hcheck

end OMA.P_mo_470571_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2

theorem OMA.solution : OMA.R_mo_470571_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1.H2 :=
  OMA.P_mo_470571_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2.main_leaf
