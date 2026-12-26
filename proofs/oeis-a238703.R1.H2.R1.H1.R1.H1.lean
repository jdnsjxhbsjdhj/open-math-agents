import OMAReductions.R_oeis_a238703_R1_H2_R1_H1_R1

-- Step oeis-a238703.R1.H2.R1.H1.R1.H1: hypothesis H1 of reduction oeis-a238703.R1.H2.R1.H1.R1

namespace OMA_a238703_H1_R1_H1

private def gcdOpt : ℕ → ℕ → ℕ → Option ℕ
  | 0, a, b => if b == 0 then some a else none
  | fuel + 1, a, b => if b == 0 then some a else gcdOpt fuel b (a % b)

private theorem gcdOpt_sound : ∀ fuel a b g, gcdOpt fuel a b = some g → g = Nat.gcd a b
  | 0, a, b, g, h => by
    simp only [gcdOpt] at h
    split at h
    · rename_i hb
      have hb0 : b = 0 := by simpa using hb
      injection h with hga
      subst hb0; simp [hga]
    · contradiction
  | fuel + 1, a, b, g, h => by
    simp only [gcdOpt] at h
    split at h
    · rename_i hb
      have hb0 : b = 0 := by simpa using hb
      injection h with hga
      subst hb0; simp [hga]
    · have ih := gcdOpt_sound fuel b (a % b) g h
      rw [ih, Nat.gcd_comm, ← Nat.gcd_rec]
      exact Nat.gcd_comm _ _

private def noDivFrom (v : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | fuel + 1, d =>
    if d * d > v then true
    else if v % d == 0 then false
    else noDivFrom v fuel (d + 1)

private theorem noDivFrom_sound (v : ℕ) :
    ∀ fuel d, noDivFrom v fuel d = true →
      ∀ x, d ≤ x → x < d + fuel → x * x ≤ v → ¬ (x ∣ v)
  | 0, _, _, _, hdx, hlt, _, _ => by omega
  | fuel + 1, d, h, x, hdx, hlt, hsq, hdvd => by
    simp only [noDivFrom] at h
    by_cases hgt : d * d > v
    · have : d * d ≤ x * x := Nat.mul_le_mul hdx hdx
      omega
    · rw [if_neg hgt] at h
      by_cases hmod : v % d == 0
      · rw [if_pos hmod] at h; contradiction
      · rw [if_neg hmod] at h
        by_cases hxd : x = d
        · subst hxd
          have h0 : v % x = 0 := Nat.mod_eq_zero_of_dvd hdvd
          simp [h0] at hmod
        · exact noDivFrom_sound v fuel (d + 1) h x (by omega) (by omega) hsq hdvd

private def isPrime400 (v : ℕ) : Bool :=
  decide (2 ≤ v) && decide (v < 400) && noDivFrom v 18 2

private theorem isPrime400_sound (v : ℕ) (h : isPrime400 v = true) : v.Prime := by
  simp only [isPrime400, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h2, hlt⟩, hnd⟩ := h
  by_contra hnp
  have hp_dvd : v.minFac ∣ v := Nat.minFac_dvd v
  have hp_ge2 : 2 ≤ v.minFac := (Nat.minFac_prime (by omega)).two_le
  have hp_sq : v.minFac * v.minFac ≤ v := by
    simpa [sq] using Nat.minFac_sq_le_self (by omega) hnp
  have hp_lt20 : v.minFac < 20 := by nlinarith
  exact noDivFrom_sound v 18 2 hnd v.minFac hp_ge2 (by omega) hp_sq hp_dvd

private def findWitness (n m : ℕ) : ℕ → ℕ → Option ℕ
  | 0, _ => none
  | fuel + 1, k =>
    if k < n then
      if isPrime400 (k * n / m) then some k
      else findWitness n m fuel (k + 1)
    else none

private theorem findWitness_sound (n m : ℕ) :
    ∀ fuel k w, findWitness n m fuel k = some w →
      k ≤ w ∧ w < n ∧ Nat.Prime (w * n / m)
  | 0, _, _, h => by simp [findWitness] at h
  | fuel + 1, k, w, h => by
    simp only [findWitness] at h
    split at h
    · rename_i hkn
      split at h
      · rename_i hp
        injection h with hkw
        subst hkw
        exact ⟨le_refl _, hkn, isPrime400_sound _ hp⟩
      · have ih := findWitness_sound n m fuel (k + 1) w h
        exact ⟨by omega, ih.2.1, ih.2.2⟩
    · contradiction

private def checkPair (n m : ℕ) : Bool :=
  let q := n / m
  if !(decide (4 ≤ q) && decide (q ≤ 11) && decide (8 * (n % m) < m)) then true
  else if isPrime400 n || isPrime400 q then true
  else
    match gcdOpt 20 m n with
    | none => false
    | some g =>
      if g != 1 then true
      else (findWitness n m 80 1).isSome

private theorem checkPair_sound (n m : ℕ) (h : checkPair n m = true)
    (hcop : m.Coprime n) (hnp : ¬ n.Prime)
    (hq4 : 4 ≤ n / m) (hqp : ¬ (n / m).Prime) (hq11 : n / m ≤ 11) (hrem : 8 * (n % m) < m) :
    ∃ k : ℕ, 0 < k ∧ k < n ∧ Nat.Prime (k * n / m) := by
  simp only [checkPair] at h
  have hcond : (decide (4 ≤ n / m) && decide (n / m ≤ 11) && decide (8 * (n % m) < m)) = true := by
    simp [hq4, hq11, hrem]
  rw [hcond] at h
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
  have hnp_b : isPrime400 n = false := by
    cases hb : isPrime400 n
    · rfl
    · exact False.elim (hnp (isPrime400_sound n hb))
  have hqp_b : isPrime400 (n / m) = false := by
    cases hb : isPrime400 (n / m)
    · rfl
    · exact False.elim (hqp (isPrime400_sound (n / m) hb))
  rw [hnp_b, hqp_b] at h
  simp only [Bool.false_or, Bool.false_eq_true, ↓reduceIte] at h
  cases hg : gcdOpt 20 m n with
  | none => rw [hg] at h; contradiction
  | some g =>
    rw [hg] at h
    have hgeq : g = 1 := by
      have := gcdOpt_sound 20 m n g hg
      rw [hcop.gcd_eq_one] at this
      exact this
    subst hgeq
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at h
    cases hw : findWitness n m 80 1 with
    | none => rw [hw] at h; simp at h
    | some w =>
      have ⟨hw1, hwn, hwp⟩ := findWitness_sound n m 80 1 w hw
      exact ⟨w, by omega, hwn, hwp⟩

private def checkM (n : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | count + 1, m => checkPair n m && checkM n count (m + 1)

private theorem checkM_sound (n : ℕ) :
    ∀ count start, checkM n count start = true →
      ∀ m, start ≤ m → m < start + count → checkPair n m = true
  | 0, _, _, _, h1, h2 => by omega
  | count + 1, start, h, m, h1, h2 => by
    simp only [checkM, Bool.and_eq_true] at h
    by_cases hm : m = start
    · subst hm; exact h.1
    · exact checkM_sound n count (start + 1) h.2 m (by omega) (by omega)

private def checkN (n : ℕ) : Bool :=
  let lo := max 3 (n / 12)
  let hi := n / 4
  if hi < lo then true else checkM n (hi - lo + 1) lo

private theorem checkN_sound (n : ℕ) (h : checkN n = true)
    (m : ℕ) (hm3 : 3 ≤ m) (hq4 : 4 ≤ n / m) (hq11 : n / m ≤ 11) :
    checkPair n m = true := by
  have hm_le : m ≤ n / 4 := by
    have : 4 * m ≤ n := by
      have := Nat.mul_div_le n m
      nlinarith
    omega
  have hm_ge : n / 12 ≤ m := by
    have : n < 12 * m := by
      have hdm : n = m * (n / m) + n % m := (Nat.div_add_mod n m).symm
      have hmod : n % m < m := Nat.mod_lt n (by omega)
      nlinarith
    omega
  simp only [checkN] at h
  have hnotlt : ¬ (n / 4 < max 3 (n / 12)) := by omega
  rw [if_neg hnotlt] at h
  exact checkM_sound n (n / 4 - max 3 (n / 12) + 1) (max 3 (n / 12)) h m (by omega) (by omega)

private def checkRange : ℕ → ℕ → Bool
  | 0, _ => true
  | count + 1, n => checkN n && checkRange count (n + 1)

private theorem checkRange_sound :
    ∀ count start, checkRange count start = true →
      ∀ n, start ≤ n → n < start + count → checkN n = true
  | 0, _, _, _, h1, h2 => by omega
  | count + 1, start, h, n, h1, h2 => by
    simp only [checkRange, Bool.and_eq_true] at h
    by_cases hn : n = start
    · subst hn; exact h.1
    · exact checkRange_sound count (start + 1) h.2 n (by omega) (by omega)

private theorem b1 : checkRange 50 12 = true := by decide
private theorem b2 : checkRange 50 62 = true := by decide
private theorem b3 : checkRange 50 112 = true := by decide
private theorem b4 : checkRange 50 162 = true := by decide
private theorem b5 : checkRange 50 212 = true := by decide
private theorem b6 : checkRange 39 262 = true := by decide

end OMA_a238703_H1_R1_H1

theorem OMA.solution : OMA.R_oeis_a238703_R1_H2_R1_H1_R1.H1 := by
  intro n m hn_le hm3 _ hcop hnp hq4 hqp hq11 hrem
  have hn12 : 12 ≤ n := by
    have : 4 * m ≤ n := by
      have := Nat.mul_div_le n m
      nlinarith
    omega
  have hN : OMA_a238703_H1_R1_H1.checkN n = true := by
    by_cases h1 : n < 62
    · exact OMA_a238703_H1_R1_H1.checkRange_sound 50 12 OMA_a238703_H1_R1_H1.b1 n hn12 h1
    · by_cases h2 : n < 112
      · exact OMA_a238703_H1_R1_H1.checkRange_sound 50 62 OMA_a238703_H1_R1_H1.b2 n (by omega) h2
      · by_cases h3 : n < 162
        · exact OMA_a238703_H1_R1_H1.checkRange_sound 50 112 OMA_a238703_H1_R1_H1.b3 n (by omega) h3
        · by_cases h4 : n < 212
          · exact OMA_a238703_H1_R1_H1.checkRange_sound 50 162 OMA_a238703_H1_R1_H1.b4 n (by omega) h4
          · by_cases h5 : n < 262
            · exact OMA_a238703_H1_R1_H1.checkRange_sound 50 212 OMA_a238703_H1_R1_H1.b5 n (by omega) h5
            · exact OMA_a238703_H1_R1_H1.checkRange_sound 39 262 OMA_a238703_H1_R1_H1.b6 n (by omega) (by omega)
  have hP := OMA_a238703_H1_R1_H1.checkN_sound n hN m hm3 hq4 hq11
  exact OMA_a238703_H1_R1_H1.checkPair_sound n m hP hcop hnp hq4 hqp hq11 hrem
