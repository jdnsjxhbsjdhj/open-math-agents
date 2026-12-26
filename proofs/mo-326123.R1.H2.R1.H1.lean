-- Credit: @bigdegenenergy
import OMAReductions.R_mo_326123_R1_H2_R1
import Mathlib

-- Proof of mo-326123.R1.H2.R1.H1
-- Credit: @longvvy

/-!
Proof of `mo-326123.R1.H2.R1.H1`: no prime `p < 10000` with `p % 8 ∈ {1, 3}` is a Wieferich
prime (the only Wieferich primes below `10000` are `1093 ≡ 5 (mod 8)` and `3511 ≡ 7 (mod 8)`).

We implement purely structurally recursive modular exponentiation `powModFuel` (with fuel `14`,
since `2 ^ 14 = 16384 > 10000`) and trial division by odd integers `3, 5, ..., 99`, and verify
across five disjoint blocks of `k < 1250` (`p = 8 * k + 1` and `p = 8 * k + 3`) via
`decide +kernel` that every composite-free candidate satisfies `2 ^ (p - 1) % (p * p) ≠ 1`.
-/

private def powModFuel : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, acc, _, _, m => acc % m
  | fuel + 1, acc, b, e, m =>
    if e = 0 then acc % m
    else
      let acc' := if e % 2 = 1 then (acc * b) % m else acc % m
      powModFuel fuel acc' ((b * b) % m) (e / 2) m

private lemma powModFuel_eq (fuel acc b e m : ℕ) (he : e < 2 ^ fuel) :
    powModFuel fuel acc b e m = (acc * b ^ e) % m := by
  induction fuel generalizing acc b e with
  | zero =>
    have he0 : e = 0 := by simp at he; omega
    subst he0
    simp [powModFuel]
  | succ k ih =>
    unfold powModFuel
    split_ifs with he0 hodd
    · subst he0; simp
    · have hlt : e / 2 < 2 ^ k := by
        have : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
        omega
      rw [ih _ _ _ hlt]
      have heq : e = 2 * (e / 2) + 1 := by omega
      calc
        acc * b % m * (b * b % m) ^ (e / 2) % m
            = (acc * b) * (b * b) ^ (e / 2) % m := by
              rw [Nat.mul_mod, Nat.mod_mod, ← Nat.pow_mod, ← Nat.mul_mod]
        _ = acc * (b ^ (2 * (e / 2) + 1)) % m := by
              congr 1; rw [pow_succ, pow_mul]; ring
        _ = acc * b ^ e % m := by rw [← heq]
    · have hlt : e / 2 < 2 ^ k := by
        have : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
        omega
      rw [ih _ _ _ hlt]
      have heq : e = 2 * (e / 2) := by omega
      calc
        acc % m * (b * b % m) ^ (e / 2) % m
            = acc * (b * b) ^ (e / 2) % m := by
              rw [Nat.mul_mod, Nat.mod_mod, ← Nat.pow_mod, ← Nat.mul_mod]
        _ = acc * (b ^ (2 * (e / 2))) % m := by
              congr 1; rw [pow_mul]; ring
        _ = acc * b ^ e % m := by rw [← heq]

private def hasOddDiv (n : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, d =>
    if d * d > n then false
    else if n % d = 0 then true
    else hasOddDiv n fuel (d + 2)

private lemma hasOddDiv_sound (n fuel d : ℕ) (hd : 2 ≤ d) (h : hasOddDiv n fuel d = true) :
    ∃ q, 2 ≤ q ∧ q * q ≤ n ∧ q ∣ n := by
  induction fuel generalizing d with
  | zero => simp [hasOddDiv] at h
  | succ k ih =>
    unfold hasOddDiv at h
    split_ifs at h with h1 h2
    · exact ⟨d, hd, by omega, Nat.dvd_of_mod_eq_zero h2⟩
    · exact ih (d + 2) (by omega) h

private def checkCand (p : ℕ) : Bool :=
  if p < 2 then true
  else if hasOddDiv p 50 3 then true
  else powModFuel 14 1 2 (p - 1) (p * p) != 1

private def checkBlock (base : ℕ) : ℕ → Bool
  | 0 => true
  | count + 1 =>
    let k := base + count
    checkCand (8 * k + 1) && checkCand (8 * k + 3) && checkBlock base count

private lemma checkBlock_sound (base count : ℕ) (h : checkBlock base count = true) :
    ∀ k, base ≤ k → k < base + count →
      checkCand (8 * k + 1) = true ∧ checkCand (8 * k + 3) = true := by
  induction count with
  | zero => intro k h1 h2; omega
  | succ c ih =>
    unfold checkBlock at h
    simp only [Bool.and_eq_true] at h
    intro k h1 h2
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h2) with hlt | rfl
    · exact ih h.2 k h1 hlt
    · exact ⟨h.1.1, h.1.2⟩

private lemma block0 : checkBlock 0 250 = true := by decide +kernel
private lemma block1 : checkBlock 250 250 = true := by decide +kernel
private lemma block2 : checkBlock 500 250 = true := by decide +kernel
private lemma block3 : checkBlock 750 250 = true := by decide +kernel
private lemma block4 : checkBlock 1000 250 = true := by decide +kernel

private lemma check_all (p : ℕ) (hlt : p < 10000) (hmod : p % 8 = 1 ∨ p % 8 = 3) :
    checkCand p = true := by
  let k := p / 8
  have hk_lt : k < 1250 := by omega
  have hp_eq : (p = 8 * k + 1) ∨ (p = 8 * k + 3) := by omega
  have hboth : checkCand (8 * k + 1) = true ∧ checkCand (8 * k + 3) = true := by
    by_cases h0 : k < 250
    · exact checkBlock_sound 0 250 block0 k (by omega) h0
    · by_cases h1 : k < 500
      · exact checkBlock_sound 250 250 block1 k (by omega) h1
      · by_cases h2 : k < 750
        · exact checkBlock_sound 500 250 block2 k (by omega) h2
        · by_cases h3 : k < 1000
          · exact checkBlock_sound 750 250 block3 k (by omega) h3
          · exact checkBlock_sound 1000 250 block4 k (by omega) (by omega)
  rcases hp_eq with h1 | h3
  · rw [h1]; exact hboth.1
  · rw [h3]; exact hboth.2

theorem OMA.solution : OMA.R_mo_326123_R1_H2_R1.H1 := by
  intro p hp hlt hmod hdvd
  have h1 := check_all p hlt hmod
  unfold checkCand at h1
  have hp2 : ¬ p < 2 := by have := hp.two_le; omega
  simp only [hp2, ↓reduceIte] at h1
  split_ifs at h1 with hdiv
  · obtain ⟨q, hq2, hqsq, hdvd_p⟩ := hasOddDiv_sound p 50 3 (by omega) hdiv
    rcases hp.eq_one_or_self_of_dvd q hdvd_p with rfl | rfl
    · omega
    · nlinarith
  · rw [bne_iff_ne] at h1
    rw [powModFuel_eq 14 1 2 (p - 1) (p * p) (by omega), one_mul] at h1
    have hpow_ge : 1 ≤ 2 ^ (p - 1) := Nat.one_le_pow _ _ (by decide)
    have hsq_eq : p ^ 2 = p * p := sq p
    rw [hsq_eq] at hdvd
    obtain ⟨k, hk⟩ := hdvd
    have hmod1 : 2 ^ (p - 1) % (p * p) = 1 % (p * p) := by
      have : 2 ^ (p - 1) = 1 + p * p * k := by omega
      rw [this, Nat.add_mul_mod_self_left]
    have hpp : 1 < p * p := by have := hp.two_le; nlinarith
    rw [Nat.mod_eq_of_lt hpp] at hmod1
    exact h1 hmod1
