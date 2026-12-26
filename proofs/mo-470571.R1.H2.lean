-- Credit: @longvvy
import OMAReductions.R_mo_470571_R1
import Mathlib

open OMA.S_mo_470571

private def powModAcc : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, acc, _, _, _ => acc
  | fuel + 1, acc, b, e, m =>
    if e = 0 then acc
    else
      powModAcc fuel (if e % 2 = 1 then acc * b % m else acc) (b * b % m) (e / 2) m

private lemma powModAcc_eq (fuel acc b e m : ℕ) (hm : 0 < m) (hacc : acc < m) (he : e < 2 ^ fuel) :
    powModAcc fuel acc b e m = acc * b ^ e % m := by
  induction fuel generalizing acc b e with
  | zero =>
    have he0 : e = 0 := by omega
    subst he0
    simpa [powModAcc] using (Nat.mod_eq_of_lt hacc).symm
  | succ fuel ih =>
    unfold powModAcc
    split_ifs with h0 hodd
    · subst h0
      simpa using (Nat.mod_eq_of_lt hacc).symm
    · have hhe : e / 2 < 2 ^ fuel := by
        rw [pow_succ] at he; omega
      rw [ih (acc * b % m) (b * b % m) (e / 2) (Nat.mod_lt _ hm) hhe]
      have hsplit : e = 2 * (e / 2) + 1 := by omega
      calc acc * b % m * (b * b % m) ^ (e / 2) % m
          = (acc * b) * ((b * b) ^ (e / 2)) % m := by
            rw [Nat.mul_mod, Nat.mod_mod, ← Nat.pow_mod, ← Nat.mul_mod]
        _ = acc * (b * (b * b) ^ (e / 2)) % m := by ring_nf
        _ = acc * b ^ (2 * (e / 2) + 1) % m := by
            congr 2; rw [pow_add, pow_one, pow_mul, pow_two]; ring
        _ = acc * b ^ e % m := by rw [← hsplit]
    · have hhe : e / 2 < 2 ^ fuel := by
        rw [pow_succ] at he; omega
      rw [ih acc (b * b % m) (e / 2) hacc hhe]
      have hsplit : e = 2 * (e / 2) := by omega
      calc acc * (b * b % m) ^ (e / 2) % m
          = acc * ((b * b) ^ (e / 2)) % m := by
            rw [Nat.mul_mod, ← Nat.pow_mod, ← Nat.mul_mod]
        _ = acc * b ^ (2 * (e / 2)) % m := by
            congr 2; rw [pow_mul, pow_two]
        _ = acc * b ^ e % m := by rw [← hsplit]

private def checkK (k : ℕ) : Bool :=
  let m := (2 * k) ^ 4 + 1
  let r := powModAcc 36 1 65536 (k ^ 4) (m * m)
  (r == 0) || Nat.ble (2 * m + 1) r

private def checkRange (lo : ℕ) : ℕ → Bool
  | 0 => true
  | len + 1 => checkK lo && checkRange (lo + 1) len

private lemma checkRange_sound (lo len : ℕ) (h : checkRange lo len = true) :
    ∀ k, lo ≤ k → k < lo + len → checkK k = true := by
  induction len generalizing lo with
  | zero => intro k h1 h2; omega
  | succ len ih =>
    unfold checkRange at h
    rw [Bool.and_eq_true] at h
    intro k h1 h2
    by_cases hk : k = lo
    · subst hk; exact h.1
    · exact ih (lo + 1) h.2 k (by omega) (by omega)

private lemma c01 : checkRange 1 50 = true := by rfl
private lemma c02 : checkRange 51 50 = true := by rfl
private lemma c03 : checkRange 101 50 = true := by rfl
private lemma c04 : checkRange 151 50 = true := by rfl
private lemma c05 : checkRange 201 50 = true := by rfl
private lemma c06 : checkRange 251 50 = true := by rfl
private lemma c07 : checkRange 301 50 = true := by rfl
private lemma c08 : checkRange 351 50 = true := by rfl
private lemma c09 : checkRange 401 50 = true := by rfl
private lemma c10 : checkRange 451 50 = true := by rfl

private lemma checkK_all (k : ℕ) (h1 : 1 ≤ k) (h2 : k ≤ 500) : checkK k = true := by
  by_cases b1 : k ≤ 50; · exact checkRange_sound 1 50 c01 k (by omega) (by omega)
  by_cases b2 : k ≤ 100; · exact checkRange_sound 51 50 c02 k (by omega) (by omega)
  by_cases b3 : k ≤ 150; · exact checkRange_sound 101 50 c03 k (by omega) (by omega)
  by_cases b4 : k ≤ 200; · exact checkRange_sound 151 50 c04 k (by omega) (by omega)
  by_cases b5 : k ≤ 250; · exact checkRange_sound 201 50 c05 k (by omega) (by omega)
  by_cases b6 : k ≤ 300; · exact checkRange_sound 251 50 c06 k (by omega) (by omega)
  by_cases b7 : k ≤ 350; · exact checkRange_sound 301 50 c07 k (by omega) (by omega)
  by_cases b8 : k ≤ 400; · exact checkRange_sound 351 50 c08 k (by omega) (by omega)
  by_cases b9 : k ≤ 450; · exact checkRange_sound 401 50 c09 k (by omega) (by omega)
  exact checkRange_sound 451 50 c10 k (by omega) (by omega)

theorem OMA.solution : OMA.R_mo_470571_R1.H2 := by
  intro n hn2 hn1000 heven
  obtain ⟨k, hk_eq⟩ := heven
  have hnk : n = 2 * k := by omega
  subst hnk
  have hk1 : 1 ≤ k := by omega
  have hk500 : k ≤ 500 := by omega
  set m := (2 * k) ^ 4 + 1 with hm_def
  have hm_ge17 : 17 ≤ m := by
    have : 2 ^ 4 ≤ (2 * k) ^ 4 := Nat.pow_le_pow_left (by omega : 2 ≤ 2 * k) 4
    omega
  have hsq_pos : 0 < m * m := by positivity
  have hlt_fuel : k ^ 4 < 2 ^ 36 := by
    have h1 : k ^ 4 ≤ 500 ^ 4 := Nat.pow_le_pow_left hk500 4
    have h2 : 500 ^ 4 < 2 ^ 36 := by norm_num
    omega
  have hpow_eq : powModAcc 36 1 65536 (k ^ 4) (m * m) = 2 ^ (m - 1) % (m ^ 2) := by
    rw [powModAcc_eq 36 1 65536 (k ^ 4) (m * m) hsq_pos (by nlinarith) hlt_fuel, one_mul]
    have hexp : 2 ^ (m - 1) = 65536 ^ (k ^ 4) := by
      have hm1 : m - 1 = 16 * k ^ 4 := by
        rw [hm_def, Nat.add_sub_cancel]; ring
      rw [hm1, pow_mul]
      norm_num
    rw [hexp, pow_two]
  have hck := checkK_all k hk1 hk500
  unfold checkK at hck
  simp only [← hm_def, hpow_eq, Bool.or_eq_true, beq_iff_eq, Nat.ble_eq] at hck
  have hge1 : 1 ≤ 2 ^ (m - 1) := Nat.one_le_two_pow
  unfold J
  rcases hck with h0 | hle
  · have hdvd : m ^ 2 ∣ 2 ^ (m - 1) := Nat.dvd_of_mod_eq_zero h0
    obtain ⟨q, hq⟩ := hdvd
    have hq_pos : 1 ≤ q := by
      by_contra hq0
      have : q = 0 := by omega
      subst this; simp at hq
    have hsub : 2 ^ (m - 1) - 1 = m ^ 2 * (q - 1) + (m ^ 2 - 1) := by
      have h1 : m ^ 2 * q = m ^ 2 * (q - 1) + m ^ 2 := by
        calc m ^ 2 * q = m ^ 2 * (q - 1 + 1) := by congr 1; omega
          _ = m ^ 2 * (q - 1) + m ^ 2 := by rw [mul_add, mul_one]
      have h2 : 1 ≤ m ^ 2 := by nlinarith
      omega
    rw [hsub, Nat.mul_add_mod, Nat.mod_eq_of_lt (Nat.sub_lt (by positivity) Nat.one_pos)]
    have hm2 : 2 * m + 1 ≤ m ^ 2 := by nlinarith
    omega
  · have hdiv := Nat.div_add_mod (2 ^ (m - 1)) (m ^ 2)
    have hsub : 2 ^ (m - 1) - 1 = m ^ 2 * (2 ^ (m - 1) / m ^ 2) + (2 ^ (m - 1) % m ^ 2 - 1) := by
      omega
    rw [hsub, Nat.mul_add_mod, Nat.mod_eq_of_lt (by
      have := Nat.mod_lt (2 ^ (m - 1)) (by positivity : 0 < m ^ 2)
      omega)]
    omega
