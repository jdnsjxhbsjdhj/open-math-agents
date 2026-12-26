import OMAReductions.R_mo_326123_R1_H2_R1_H2_R1

/-!
# Proof of `mo-326123.R1.H2.R1.H2.R1.H1`

Verifies that no prime `p` with `10000 ≤ p < 200000` and `p % 8 = 3` satisfies
`p ^ 2 ∣ 2 ^ ((p - 1) / 2) + 1`. Writing `p = 8 * k + 3` (`1250 ≤ k < 25000`), we prove soundness
of binary modular exponentiation `powModAux`, eliminate composites divisible by primes up to `31`,
and verify via 24 binary-split kernel `decide` blocks that `2 ^ (4 * k + 1) % (p * p) ≠ p * p - 1`
for every remaining `k ∈ [1250, 25000)`.
-/

namespace OMA.P_mo_326123_R1_H2_R1_H2_R1_H1

private def powModAux (m : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, acc, _, _ => acc
  | fuel + 1, acc, b, e =>
    if e == 0 then acc
    else
      let acc' := if e % 2 == 1 then (acc * b) % m else acc
      powModAux m fuel acc' ((b * b) % m) (e / 2)

private lemma powModAux_eq (m : ℕ) (hm : 0 < m) :
    ∀ (fuel acc b e : ℕ), acc < m → e < 2 ^ fuel →
      powModAux m fuel acc b e = (acc * b ^ e) % m
  | 0, acc, b, e, hacc, he => by
    have he0 : e = 0 := by simpa using he
    subst he0
    simp only [powModAux, pow_zero, mul_one]
    exact (Nat.mod_eq_of_lt hacc).symm
  | fuel + 1, acc, b, e, hacc, he => by
    unfold powModAux
    by_cases he0 : e = 0
    · simp only [he0, beq_self_eq_true, ↓reduceIte, pow_zero, mul_one]
      exact (Nat.mod_eq_of_lt hacc).symm
    · have hbeq : (e == 0) = false := beq_false_of_ne he0
      rw [hbeq]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have he2 : e / 2 < 2 ^ fuel := by
        rw [pow_succ'] at he
        omega
      by_cases hodd : e % 2 = 1
      · have h1 : (e % 2 == 1) = true := beq_iff_eq.mpr hodd
        rw [h1]
        simp only [↓reduceIte]
        rw [powModAux_eq m hm fuel ((acc * b) % m) ((b * b) % m) (e / 2) (Nat.mod_lt _ hm) he2]
        rw [Nat.mul_mod, Nat.mod_mod, Nat.pow_mod, Nat.mod_mod, ← Nat.pow_mod, ← Nat.mul_mod]
        have hpow : acc * b * (b * b) ^ (e / 2) = acc * b ^ e := by
          rw [← sq, ← pow_mul, mul_assoc, ← pow_succ']
          congr 1
          congr 1
          omega
        rw [hpow]
      · have h0 : (e % 2 == 1) = false := beq_false_of_ne hodd
        rw [h0]
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [powModAux_eq m hm fuel acc ((b * b) % m) (e / 2) hacc he2]
        rw [Nat.mul_mod, Nat.pow_mod, Nat.mod_mod, ← Nat.pow_mod, ← Nat.mul_mod]
        have hpow : (b * b) ^ (e / 2) = b ^ e := by
          rw [← sq, ← pow_mul]
          congr 1
          omega
        rw [hpow]

private def hasSmallFactor (p : ℕ) : Bool :=
  p % 3 == 0 || p % 5 == 0 || p % 7 == 0 || p % 11 == 0 || p % 13 == 0 ||
  p % 17 == 0 || p % 19 == 0 || p % 23 == 0 || p % 29 == 0 || p % 31 == 0

private lemma not_dvd_of_prime_ge {p d : ℕ} (hp : p.Prime) (h1 : 1 < d) (h2 : d < p) :
    (p % d == 0) = false := by
  apply beq_false_of_ne
  intro h0
  rcases hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero h0) with rfl | rfl <;> omega

private lemma hasSmallFactor_false_of_prime {p : ℕ} (hp : p.Prime) (h10k : 10000 ≤ p) :
    hasSmallFactor p = false := by
  unfold hasSmallFactor
  simp only [
    not_dvd_of_prime_ge hp (by decide : 1 < 3) (by omega),
    not_dvd_of_prime_ge hp (by decide : 1 < 5) (by omega),
    not_dvd_of_prime_ge hp (by decide : 1 < 7) (by omega),
    not_dvd_of_prime_ge hp (by decide : 1 < 11) (by omega),
    not_dvd_of_prime_ge hp (by decide : 1 < 13) (by omega),
    not_dvd_of_prime_ge hp (by decide : 1 < 17) (by omega),
    not_dvd_of_prime_ge hp (by decide : 1 < 19) (by omega),
    not_dvd_of_prime_ge hp (by decide : 1 < 23) (by omega),
    not_dvd_of_prime_ge hp (by decide : 1 < 29) (by omega),
    not_dvd_of_prime_ge hp (by decide : 1 < 31) (by omega),
    Bool.false_or]

private def checkOne (k : ℕ) : Bool :=
  let p := 8 * k + 3
  if hasSmallFactor p then true
  else
    let m := p * p
    powModAux m 18 1 2 (4 * k + 1) != m - 1

private def checkRange : ℕ → ℕ → ℕ → Bool
  | _, _, 0 => false
  | lo, len, fuel + 1 =>
    if len == 0 then true
    else if len == 1 then checkOne lo
    else
      let half := len / 2
      checkRange lo half fuel && checkRange (lo + half) (len - half) fuel

private lemma checkRange_sound :
    ∀ (fuel lo len : ℕ), checkRange lo len fuel = true →
      ∀ k : ℕ, lo ≤ k → k < lo + len → checkOne k = true
  | 0, _, _, h, _, _, _ => by simp [checkRange] at h
  | fuel + 1, lo, len, h, k, hlo, hhi => by
    unfold checkRange at h
    split_ifs at h with h0 h1
    · simp only [beq_iff_eq] at h0
      omega
    · simp only [beq_iff_eq] at h1
      have hk : k = lo := by omega
      rwa [hk]
    · simp only [Bool.and_eq_true] at h
      by_cases hlt : k < lo + len / 2
      · exact checkRange_sound fuel lo (len / 2) h.1 k hlo hlt
      · exact checkRange_sound fuel (lo + len / 2) (len - len / 2) h.2 k (by omega) (by omega)

private lemma c00 : checkRange 1250 1000 11 = true := by decide
private lemma c01 : checkRange 2250 1000 11 = true := by decide
private lemma c02 : checkRange 3250 1000 11 = true := by decide
private lemma c03 : checkRange 4250 1000 11 = true := by decide
private lemma c04 : checkRange 5250 1000 11 = true := by decide
private lemma c05 : checkRange 6250 1000 11 = true := by decide
private lemma c06 : checkRange 7250 1000 11 = true := by decide
private lemma c07 : checkRange 8250 1000 11 = true := by decide
private lemma c08 : checkRange 9250 1000 11 = true := by decide
private lemma c09 : checkRange 10250 1000 11 = true := by decide
private lemma c10 : checkRange 11250 1000 11 = true := by decide
private lemma c11 : checkRange 12250 1000 11 = true := by decide
private lemma c12 : checkRange 13250 1000 11 = true := by decide
private lemma c13 : checkRange 14250 1000 11 = true := by decide
private lemma c14 : checkRange 15250 1000 11 = true := by decide
private lemma c15 : checkRange 16250 1000 11 = true := by decide
private lemma c16 : checkRange 17250 1000 11 = true := by decide
private lemma c17 : checkRange 18250 1000 11 = true := by decide
private lemma c18 : checkRange 19250 1000 11 = true := by decide
private lemma c19 : checkRange 20250 1000 11 = true := by decide
private lemma c20 : checkRange 21250 1000 11 = true := by decide
private lemma c21 : checkRange 22250 1000 11 = true := by decide
private lemma c22 : checkRange 23250 1000 11 = true := by decide
private lemma c23 : checkRange 24250 750 11 = true := by decide

private lemma checkOne_all {k : ℕ} (hlo : 1250 ≤ k) (hhi : k < 25000) : checkOne k = true := by
  by_cases h0 : k < 2250; · exact checkRange_sound 11 1250 1000 c00 k hlo h0
  by_cases h1 : k < 3250; · exact checkRange_sound 11 2250 1000 c01 k (by omega) h1
  by_cases h2 : k < 4250; · exact checkRange_sound 11 3250 1000 c02 k (by omega) h2
  by_cases h3 : k < 5250; · exact checkRange_sound 11 4250 1000 c03 k (by omega) h3
  by_cases h4 : k < 6250; · exact checkRange_sound 11 5250 1000 c04 k (by omega) h4
  by_cases h5 : k < 7250; · exact checkRange_sound 11 6250 1000 c05 k (by omega) h5
  by_cases h6 : k < 8250; · exact checkRange_sound 11 7250 1000 c06 k (by omega) h6
  by_cases h7 : k < 9250; · exact checkRange_sound 11 8250 1000 c07 k (by omega) h7
  by_cases h8 : k < 10250; · exact checkRange_sound 11 9250 1000 c08 k (by omega) h8
  by_cases h9 : k < 11250; · exact checkRange_sound 11 10250 1000 c09 k (by omega) h9
  by_cases h10 : k < 12250; · exact checkRange_sound 11 11250 1000 c10 k (by omega) h10
  by_cases h11 : k < 13250; · exact checkRange_sound 11 12250 1000 c11 k (by omega) h11
  by_cases h12 : k < 14250; · exact checkRange_sound 11 13250 1000 c12 k (by omega) h12
  by_cases h13 : k < 15250; · exact checkRange_sound 11 14250 1000 c13 k (by omega) h13
  by_cases h14 : k < 16250; · exact checkRange_sound 11 15250 1000 c14 k (by omega) h14
  by_cases h15 : k < 17250; · exact checkRange_sound 11 16250 1000 c15 k (by omega) h15
  by_cases h16 : k < 18250; · exact checkRange_sound 11 17250 1000 c16 k (by omega) h16
  by_cases h17 : k < 19250; · exact checkRange_sound 11 18250 1000 c17 k (by omega) h17
  by_cases h18 : k < 20250; · exact checkRange_sound 11 19250 1000 c18 k (by omega) h18
  by_cases h19 : k < 21250; · exact checkRange_sound 11 20250 1000 c19 k (by omega) h19
  by_cases h20 : k < 22250; · exact checkRange_sound 11 21250 1000 c20 k (by omega) h20
  by_cases h21 : k < 23250; · exact checkRange_sound 11 22250 1000 c21 k (by omega) h21
  by_cases h22 : k < 24250; · exact checkRange_sound 11 23250 1000 c22 k (by omega) h22
  exact checkRange_sound 11 24250 750 c23 k (by omega) hhi

theorem prove_H1 : OMA.R_mo_326123_R1_H2_R1_H2_R1.H1 := by
  intro p hp h10k h200k hmod8 hdvd
  set k := p / 8
  have hp_eq : p = 8 * k + 3 := by omega
  have hk_lo : 1250 ≤ k := by omega
  have hk_hi : k < 25000 := by omega
  have hexp : (p - 1) / 2 = 4 * k + 1 := by omega
  have hchk := checkOne_all hk_lo hk_hi
  unfold checkOne at hchk
  dsimp only at hchk
  rw [← hp_eq, hasSmallFactor_false_of_prime hp h10k] at hchk
  simp only [Bool.false_eq_true, ↓reduceIte, bne_iff_ne, ne_eq] at hchk
  have hm1 : 1 < p * p := by nlinarith
  have he_lt : 4 * k + 1 < 2 ^ 18 := by omega
  have hpow := powModAux_eq (p * p) (by omega) 18 1 2 (4 * k + 1) hm1 he_lt
  rw [one_mul] at hpow
  rw [hpow, ← hexp] at hchk
  rw [sq] at hdvd
  have hmod0 : (2 ^ ((p - 1) / 2) + 1) % (p * p) = 0 := Nat.mod_eq_zero_of_dvd hdvd
  have hlt : 2 ^ ((p - 1) / 2) % (p * p) < p * p := Nat.mod_lt _ (by omega)
  have hadd : (2 ^ ((p - 1) / 2) % (p * p) + 1) % (p * p) = 0 := by
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, hmod0]
  have heq : 2 ^ ((p - 1) / 2) % (p * p) = p * p - 1 := by
    by_contra hne
    have hlt2 : 2 ^ ((p - 1) / 2) % (p * p) + 1 < p * p := by omega
    rw [Nat.mod_eq_of_lt hlt2] at hadd
    omega
  exact hchk heq

end OMA.P_mo_326123_R1_H2_R1_H2_R1_H1

theorem OMA.solution : OMA.R_mo_326123_R1_H2_R1_H2_R1.H1 :=
  OMA.P_mo_326123_R1_H2_R1_H2_R1_H1.prove_H1
