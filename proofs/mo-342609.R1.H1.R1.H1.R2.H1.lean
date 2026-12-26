import OMAReductions.R_mo_342609_R1_H1_R1_H1_R2
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_342609_R1_H1_R1_H1_R2_H1

open ArithmeticFunction Finset

private def ln (p : ℕ) (c : Bool) : ℕ :=
  if c then p ^ 4 + p ^ 3 + p ^ 2 + p + 1 else p ^ 2 + p + 1

private def ld (p : ℕ) (c : Bool) : ℕ :=
  if c then p ^ 4 else p ^ 2

private def un (p : ℕ) (c : Bool) : ℕ :=
  if c then p else p ^ 2 + p + 1

private def ud (p : ℕ) (c : Bool) : ℕ :=
  if c then p - 1 else p ^ 2

private def divCheck (q p1 p2 p3 p4 : ℕ) (c1 c2 c3 c4 : Bool) (ab : ℕ) : Bool :=
  q != p1 && q != p2 && q != p3 && q != p4 && ab % q != 0 &&
    ((!c1 && (p1 ^ 2 + p1 + 1) % q == 0) ||
     (!c2 && (p2 ^ 2 + p2 + 1) % q == 0) ||
     (!c3 && (p3 ^ 2 + p3 + 1) % q == 0) ||
     (!c4 && (p4 ^ 2 + p4 + 1) % q == 0))

private def maskElim (p1 p2 p3 p4 : ℕ) (c1 c2 c3 c4 : Bool) : Bool :=
  let a := p1 * p2 * p3 * p4
  let b := (p1 - 1) * (p2 - 1) * (p3 - 1) * (p4 - 1)
  let ab := a + b
  let L := ln p1 c1 * ln p2 c2 * ln p3 c3 * ln p4 c4
  let LD := ld p1 c1 * ld p2 c2 * ld p3 c3 * ld p4 c4
  let U := un p1 c1 * un p2 c2 * un p3 c3 * un p4 c4
  let UD := ud p1 c1 * ud p2 c2 * ud p3 c3 * ud p4 c4
  (ab * LD < a * L) ||
  (if c1 || c2 || c3 || c4 then a * U ≤ ab * UD else a * U != ab * UD) ||
  divCheck 3 p1 p2 p3 p4 c1 c2 c3 c4 ab ||
  divCheck 19 p1 p2 p3 p4 c1 c2 c3 c4 ab

private def elimSupport (p1 p2 p3 p4 : ℕ) : Bool :=
  [false, true].all fun c1 =>
    [false, true].all fun c2 =>
      [false, true].all fun c3 =>
        [false, true].all fun c4 =>
          maskElim p1 p2 p3 p4 c1 c2 c3 c4

private def checkQuad (p3 p4 : ℕ) : Bool :=
  if p4 ≤ p3 || p4 % 2 == 0 || p4 % 3 == 0 || p4 % 5 == 0 then true
  else
    let a := 5 * 7 * p3 * p4
    let b := 4 * 6 * (p3 - 1) * (p4 - 1)
    let T := 31 * 57 * (p3 * p3 + p3 + 1) * (p4 * p4 + p4 + 1)
    if b * (a + b) < a * a && T ≤ a * (a + b) then
      elimSupport 5 7 p3 p4
    else true

private theorem chunk11a :
    (List.range 70).all (fun p4 => decide (p4 ≤ 11) || checkQuad 11 p4) = true := by
  decide +kernel

private theorem chunk11b :
    (List.range 20).all (fun k => checkQuad 11 (k + 70)) = true := by
  decide +kernel

private theorem chunk11c :
    (List.range 27).all (fun k => checkQuad 11 (k + 90)) = true := by
  decide +kernel

private theorem chunk13 :
    (List.range 43).all (fun p4 => decide (p4 ≤ 13) || checkQuad 13 p4) = true := by
  decide +kernel

private theorem chunk17 :
    (List.range 24).all (fun p4 => decide (p4 ≤ 17) || checkQuad 17 p4) = true := by
  decide +kernel

private lemma checkQuad_of_le (p3 p4 : ℕ)
    (h : p3 = 11 ∧ p4 ≤ 116 ∨ p3 = 13 ∧ p4 ≤ 42 ∨ p3 = 17 ∧ p4 ≤ 23)
    (hlt : p3 < p4) : checkQuad p3 p4 = true := by
  rcases h with ⟨rfl, hp4⟩ | ⟨rfl, hp4⟩ | ⟨rfl, hp4⟩
  · by_cases h70 : p4 < 70
    · have := List.all_eq_true.mp chunk11a p4 (List.mem_range.mpr h70)
      simp only [Bool.or_eq_true, decide_eq_true_eq] at this
      rcases this with hle | hok
      · omega
      · exact hok
    · by_cases h90 : p4 < 90
      · have := List.all_eq_true.mp chunk11b (p4 - 70) (List.mem_range.mpr (by omega))
        simpa [show p4 - 70 + 70 = p4 by omega] using this
      · have := List.all_eq_true.mp chunk11c (p4 - 90) (List.mem_range.mpr (by omega))
        simpa [show p4 - 90 + 90 = p4 by omega] using this
  · have := List.all_eq_true.mp chunk13 p4 (List.mem_range.mpr (by omega))
    simp only [Bool.or_eq_true, decide_eq_true_eq] at this
    rcases this with hle | hok
    · omega
    · exact hok
  · have := List.all_eq_true.mp chunk17 p4 (List.mem_range.mpr (by omega))
    simp only [Bool.or_eq_true, decide_eq_true_eq] at this
    rcases this with hle | hok
    · omega
    · exact hok

private lemma geom_sum_succ' (p n : ℕ) :
    ∑ j ∈ Finset.range (n + 1), p ^ j = p * (∑ j ∈ Finset.range n, p ^ j) + 1 := by
  rw [Finset.sum_range_succ', pow_zero, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  ring

private lemma ge4_sum_bound (p k : ℕ) :
    (p ^ 4 + p ^ 3 + p ^ 2 + p + 1) * p ^ k ≤ ∑ j ∈ Finset.range (k + 5), p ^ j := by
  induction k with
  | zero =>
    simp [Finset.sum_range_succ]
    ring_nf
    omega
  | succ k ih =>
    calc (p ^ 4 + p ^ 3 + p ^ 2 + p + 1) * p ^ (k + 1)
        = p * ((p ^ 4 + p ^ 3 + p ^ 2 + p + 1) * p ^ k) := by ring
      _ ≤ p * ∑ j ∈ Finset.range (k + 5), p ^ j := Nat.mul_le_mul_left p ih
      _ ≤ ∑ j ∈ Finset.range (k + 1 + 5), p ^ j := by
        rw [show k + 1 + 5 = (k + 5) + 1 by omega, geom_sum_succ' p (k + 5)]
        omega

private lemma local_lower {p e : ℕ} (hp : p.Prime) (he : e = 2 ∨ 4 ≤ e) :
    ln p (decide (4 ≤ e)) * p ^ e ≤ sigma 1 (p ^ e) * ld p (decide (4 ≤ e)) := by
  rw [sigma_one_apply_prime_pow hp]
  rcases he with rfl | h4
  · simp [ln, ld, Finset.sum_range_succ]
    ring_nf
    omega
  · have hdec : decide (4 ≤ e) = true := decide_eq_true h4
    rw [hdec]
    simp only [ln, ld, ↓reduceIte]
    obtain ⟨k, rfl⟩ : ∃ k, e = k + 4 := ⟨e - 4, by omega⟩
    have hb := ge4_sum_bound p k
    have hmul := Nat.mul_le_mul_right (p ^ 4) hb
    calc (p ^ 4 + p ^ 3 + p ^ 2 + p + 1) * p ^ (k + 4)
        = (p ^ 4 + p ^ 3 + p ^ 2 + p + 1) * p ^ k * p ^ 4 := by ring
      _ ≤ (∑ j ∈ Finset.range (k + 5), p ^ j) * p ^ 4 := hmul
      _ = (∑ j ∈ Finset.range (k + 4 + 1), p ^ j) * p ^ 4 := by rfl

private lemma local_upper_le {p e : ℕ} (hp : p.Prime) (he : e = 2 ∨ 4 ≤ e) :
    sigma 1 (p ^ e) * ud p (decide (4 ≤ e)) ≤ un p (decide (4 ≤ e)) * p ^ e := by
  rw [sigma_one_apply_prime_pow hp]
  by_cases h4 : 4 ≤ e
  · have hdec : decide (4 ≤ e) = true := decide_eq_true h4
    rw [hdec]
    simp only [un, ud, ↓reduceIte]
    have hp1 : p - 1 + 1 = p := by have := hp.two_le; omega
    have hg := OMA.R_mo_342609_R1_H1_R1_H1_R2.geom (p - 1) (e + 1)
    rw [hp1, pow_succ'] at hg
    omega
  · rcases he with rfl | h4'
    · simp [un, ud, Finset.sum_range_succ]
      ring_nf
      omega
    · exact absurd h4' h4

private lemma local_upper_lt {p e : ℕ} (hp : p.Prime) (h4 : 4 ≤ e) :
    sigma 1 (p ^ e) * ud p (decide (4 ≤ e)) < un p (decide (4 ≤ e)) * p ^ e := by
  rw [sigma_one_apply_prime_pow hp, decide_eq_true h4]
  simp only [un, ud, ↓reduceIte]
  have hp1 : p - 1 + 1 = p := by have := hp.two_le; omega
  have hg := OMA.R_mo_342609_R1_H1_R1_H1_R2.geom (p - 1) (e + 1)
  rw [hp1, pow_succ'] at hg
  omega

private lemma local_upper_eq {p e : ℕ} (hp : p.Prime) (h4 : ¬ 4 ≤ e) (he : e = 2 ∨ 4 ≤ e) :
    sigma 1 (p ^ e) * ud p (decide (4 ≤ e)) = un p (decide (4 ≤ e)) * p ^ e := by
  rcases he with rfl | h
  · rw [sigma_one_apply_prime_pow hp]
    have hdec : decide (4 ≤ 2) = false := by decide
    rw [hdec]
    simp only [un, ud, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
      Bool.false_eq_true, ↓reduceIte]
    ring
  · exact absurd h h4

private lemma mul4_le {a1 b1 a2 b2 a3 b3 a4 b4 : ℕ}
    (h1 : a1 ≤ b1) (h2 : a2 ≤ b2) (h3 : a3 ≤ b3) (h4 : a4 ≤ b4) :
    a1 * a2 * a3 * a4 ≤ b1 * b2 * b3 * b4 :=
  Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3) h4

private lemma mul4_lt_of_le_lt {a1 b1 a2 b2 a3 b3 a4 b4 : ℕ}
    (h1 : a1 ≤ b1) (h2 : a2 ≤ b2) (h3 : a3 ≤ b3) (h4 : a4 ≤ b4)
    (hlt : a1 < b1 ∨ a2 < b2 ∨ a3 < b3 ∨ a4 < b4)
    (pa1 : 0 < a1) (pa2 : 0 < a2) (pa3 : 0 < a3) (pa4 : 0 < a4) :
    a1 * a2 * a3 * a4 < b1 * b2 * b3 * b4 := by
  have pb1 : 0 < b1 := lt_of_lt_of_le pa1 h1
  have pb2 : 0 < b2 := lt_of_lt_of_le pa2 h2
  rcases hlt with lt1 | lt2 | lt3 | lt4
  · have m12 := Nat.mul_lt_mul_of_lt_of_le' lt1 h2 pa2
    have m123 := Nat.mul_lt_mul_of_lt_of_le' m12 h3 pa3
    exact Nat.mul_lt_mul_of_lt_of_le' m123 h4 pa4
  · have m12 : a1 * a2 < b1 * b2 := by
      calc a1 * a2 ≤ b1 * a2 := Nat.mul_le_mul_right a2 h1
        _ < b1 * b2 := Nat.mul_lt_mul_of_pos_left lt2 pb1
    have m123 := Nat.mul_lt_mul_of_lt_of_le' m12 h3 pa3
    exact Nat.mul_lt_mul_of_lt_of_le' m123 h4 pa4
  · have m123 : a1 * a2 * a3 < b1 * b2 * b3 := by
      calc a1 * a2 * a3 ≤ b1 * b2 * a3 := Nat.mul_le_mul_right a3 (Nat.mul_le_mul h1 h2)
        _ < b1 * b2 * b3 := Nat.mul_lt_mul_of_pos_left lt3 (Nat.mul_pos pb1 pb2)
    exact Nat.mul_lt_mul_of_lt_of_le' m123 h4 pa4
  · have pb3 : 0 < b3 := lt_of_lt_of_le pa3 h3
    calc a1 * a2 * a3 * a4 ≤ b1 * b2 * b3 * a4 :=
        Nat.mul_le_mul_right a4 (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3)
      _ < b1 * b2 * b3 * b4 := Nat.mul_lt_mul_of_pos_left lt4 (Nat.mul_pos (Nat.mul_pos pb1 pb2) pb3)

private lemma dvd_sigma_two_of_mod {q p e : ℕ} (hp : p.Prime)
    (he : e = 2 ∨ 4 ≤ e) (h4 : ¬ 4 ≤ e) (hm : (p ^ 2 + p + 1) % q = 0) :
    q ∣ sigma 1 (p ^ e) := by
  rcases he with rfl | h
  · rw [sigma_one_apply_prime_pow hp]
    have hval : ∑ j ∈ Finset.range 3, p ^ j = p ^ 2 + p + 1 := by
      simp [Finset.sum_range_succ]; ring
    rw [hval]
    exact Nat.dvd_of_mod_eq_zero hm
  · exact absurd h h4

private lemma divCheck_contra {q p1 p2 p3 p4 e1 e2 e3 e4 a b : ℕ}
    (hq : q.Prime) (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime) (hp4 : p4.Prime)
    (he1 : e1 = 2 ∨ 4 ≤ e1) (he2 : e2 = 2 ∨ 4 ≤ e2)
    (he3 : e3 = 2 ∨ 4 ≤ e3) (he4 : e4 = 2 ∨ 4 ≤ e4)
    (heq : a * (sigma 1 (p1 ^ e1) * sigma 1 (p2 ^ e2) * sigma 1 (p3 ^ e3) * sigma 1 (p4 ^ e4)) =
      (a + b) * (p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4))
    (hd : divCheck q p1 p2 p3 p4 (decide (4 ≤ e1)) (decide (4 ≤ e2)) (decide (4 ≤ e3))
      (decide (4 ≤ e4)) (a + b) = true) : False := by
  simp only [divCheck, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', bne_iff_ne,
    beq_iff_eq, decide_eq_false_iff_not] at hd
  rcases hd with ⟨⟨⟨⟨⟨hn1, hn2⟩, hn3⟩, hn4⟩, hnab⟩, hdiv⟩
  have hdvdS : q ∣ sigma 1 (p1 ^ e1) * sigma 1 (p2 ^ e2) * sigma 1 (p3 ^ e3) * sigma 1 (p4 ^ e4) := by
    rcases hdiv with ((⟨h4, hm⟩ | ⟨h4, hm⟩) | ⟨h4, hm⟩) | ⟨h4, hm⟩
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_sigma_two_of_mod hp1 he1 h4 hm) _) _) _
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
        (dvd_sigma_two_of_mod hp2 he2 h4 hm) _) _) _
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
        (dvd_sigma_two_of_mod hp3 he3 h4 hm) _) _
    · exact dvd_mul_of_dvd_right (dvd_sigma_two_of_mod hp4 he4 h4 hm) _
  have hdvdR : q ∣ (a + b) * (p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4) := by
    rw [← heq]
    exact dvd_mul_of_dvd_right hdvdS a
  rcases hq.dvd_mul.mp hdvdR with hab | hpow
  · exact hnab (Nat.mod_eq_zero_of_dvd hab)
  · have hqp : q ∣ p1 ∨ q ∣ p2 ∨ q ∣ p3 ∨ q ∣ p4 := by
      rcases hq.dvd_mul.mp hpow with h123 | h4
      · rcases hq.dvd_mul.mp h123 with h12 | h3
        · rcases hq.dvd_mul.mp h12 with h1 | h2
          · exact Or.inl (hq.dvd_of_dvd_pow h1)
          · exact Or.inr (Or.inl (hq.dvd_of_dvd_pow h2))
        · exact Or.inr (Or.inr (Or.inl (hq.dvd_of_dvd_pow h3)))
      · exact Or.inr (Or.inr (Or.inr (hq.dvd_of_dvd_pow h4)))
    rcases hqp with h1 | h2 | h3 | h4
    · exact hn1 ((Nat.prime_dvd_prime_iff_eq hq hp1).mp h1)
    · exact hn2 ((Nat.prime_dvd_prime_iff_eq hq hp2).mp h2)
    · exact hn3 ((Nat.prime_dvd_prime_iff_eq hq hp3).mp h3)
    · exact hn4 ((Nat.prime_dvd_prime_iff_eq hq hp4).mp h4)

private lemma maskElim_contra {p1 p2 p3 p4 e1 e2 e3 e4 : ℕ}
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime) (hp4 : p4.Prime)
    (he1 : e1 = 2 ∨ 4 ≤ e1) (he2 : e2 = 2 ∨ 4 ≤ e2)
    (he3 : e3 = 2 ∨ 4 ≤ e3) (he4 : e4 = 2 ∨ 4 ≤ e4)
    (heq : (p1 * p2 * p3 * p4) *
        (sigma 1 (p1 ^ e1) * sigma 1 (p2 ^ e2) * sigma 1 (p3 ^ e3) * sigma 1 (p4 ^ e4)) =
      (p1 * p2 * p3 * p4 + (p1 - 1) * (p2 - 1) * (p3 - 1) * (p4 - 1)) *
        (p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4))
    (hm : maskElim p1 p2 p3 p4 (decide (4 ≤ e1)) (decide (4 ≤ e2)) (decide (4 ≤ e3))
      (decide (4 ≤ e4)) = true) : False := by
  set c1 := decide (4 ≤ e1)
  set c2 := decide (4 ≤ e2)
  set c3 := decide (4 ≤ e3)
  set c4 := decide (4 ≤ e4)
  set a := p1 * p2 * p3 * p4
  set b := (p1 - 1) * (p2 - 1) * (p3 - 1) * (p4 - 1)
  set S := sigma 1 (p1 ^ e1) * sigma 1 (p2 ^ e2) * sigma 1 (p3 ^ e3) * sigma 1 (p4 ^ e4)
  set P := p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4
  have ha : 0 < a := by
    have := hp1.pos; have := hp2.pos; have := hp3.pos; have := hp4.pos; positivity
  have hP : 0 < P := by
    have := hp1.pos; have := hp2.pos; have := hp3.pos; have := hp4.pos; positivity
  dsimp only [maskElim] at hm
  rw [Bool.or_eq_true] at hm
  rcases hm with h123 | hd19
  swap
  · exact divCheck_contra (by norm_num) hp1 hp2 hp3 hp4 he1 he2 he3 he4 heq hd19
  rw [Bool.or_eq_true] at h123
  rcases h123 with h12 | hd3
  swap
  · exact divCheck_contra Nat.prime_three hp1 hp2 hp3 hp4 he1 he2 he3 he4 heq hd3
  rw [Bool.or_eq_true] at h12
  rcases h12 with hlow | hup
  · simp only [decide_eq_true_eq] at hlow
    have hl1 := local_lower hp1 he1
    have hl2 := local_lower hp2 he2
    have hl3 := local_lower hp3 he3
    have hl4 := local_lower hp4 he4
    have hmul := mul4_le hl1 hl2 hl3 hl4
    have hL : ln p1 c1 * ln p2 c2 * ln p3 c3 * ln p4 c4 * P ≤
        S * (ld p1 c1 * ld p2 c2 * ld p3 c3 * ld p4 c4) := by
      calc ln p1 c1 * ln p2 c2 * ln p3 c3 * ln p4 c4 * P
          = (ln p1 c1 * p1 ^ e1) * (ln p2 c2 * p2 ^ e2) *
              (ln p3 c3 * p3 ^ e3) * (ln p4 c4 * p4 ^ e4) := by ring
        _ ≤ (sigma 1 (p1 ^ e1) * ld p1 c1) * (sigma 1 (p2 ^ e2) * ld p2 c2) *
              (sigma 1 (p3 ^ e3) * ld p3 c3) * (sigma 1 (p4 ^ e4) * ld p4 c4) := hmul
        _ = S * (ld p1 c1 * ld p2 c2 * ld p3 c3 * ld p4 c4) := by ring
    have haL := Nat.mul_le_mul_left a hL
    have heq' : a * (S * (ld p1 c1 * ld p2 c2 * ld p3 c3 * ld p4 c4)) =
        ((a + b) * (ld p1 c1 * ld p2 c2 * ld p3 c3 * ld p4 c4)) * P := by
      calc a * (S * (ld p1 c1 * ld p2 c2 * ld p3 c3 * ld p4 c4))
          = (a * S) * (ld p1 c1 * ld p2 c2 * ld p3 c3 * ld p4 c4) := by ring
        _ = ((a + b) * P) * (ld p1 c1 * ld p2 c2 * ld p3 c3 * ld p4 c4) := by rw [heq]
        _ = ((a + b) * (ld p1 c1 * ld p2 c2 * ld p3 c3 * ld p4 c4)) * P := by ring
    rw [heq'] at haL
    have heqP : a * (ln p1 c1 * ln p2 c2 * ln p3 c3 * ln p4 c4 * P) =
        (a * (ln p1 c1 * ln p2 c2 * ln p3 c3 * ln p4 c4)) * P := by ring
    rw [heqP] at haL
    have hle := Nat.le_of_mul_le_mul_right haL hP
    dsimp only [a, b] at hle
    omega
  · by_cases hsome : c1 || c2 || c3 || c4
    · rw [if_pos hsome] at hup
      simp only [decide_eq_true_eq] at hup
      have hu1 := local_upper_le hp1 he1
      have hu2 := local_upper_le hp2 he2
      have hu3 := local_upper_le hp3 he3
      have hu4 := local_upper_le hp4 he4
      have hlt : sigma 1 (p1 ^ e1) * ud p1 c1 < un p1 c1 * p1 ^ e1 ∨
          sigma 1 (p2 ^ e2) * ud p2 c2 < un p2 c2 * p2 ^ e2 ∨
          sigma 1 (p3 ^ e3) * ud p3 c3 < un p3 c3 * p3 ^ e3 ∨
          sigma 1 (p4 ^ e4) * ud p4 c4 < un p4 c4 * p4 ^ e4 := by
        simp only [Bool.or_eq_true, c1, c2, c3, c4, decide_eq_true_eq] at hsome
        rcases hsome with ((h | h) | h) | h
        · exact Or.inl (local_upper_lt hp1 h)
        · exact Or.inr (Or.inl (local_upper_lt hp2 h))
        · exact Or.inr (Or.inr (Or.inl (local_upper_lt hp3 h)))
        · exact Or.inr (Or.inr (Or.inr (local_upper_lt hp4 h)))
      have pos_lhs : ∀ {p e : ℕ}, p.Prime → 0 < sigma 1 (p ^ e) * ud p (decide (4 ≤ e)) := by
        intro p e hp'
        have hs : 0 < sigma 1 (p ^ e) := by
          rw [sigma_one_apply_prime_pow hp', Finset.sum_range_succ', pow_zero]
          omega
        have hud : 0 < ud p (decide (4 ≤ e)) := by
          have hp2 := hp'.two_le
          dsimp only [ud]
          split_ifs
          · omega
          · nlinarith
        exact Nat.mul_pos hs hud
      have hmul := mul4_lt_of_le_lt hu1 hu2 hu3 hu4 hlt
        (pos_lhs hp1) (pos_lhs hp2) (pos_lhs hp3) (pos_lhs hp4)
      have hU : S * (ud p1 c1 * ud p2 c2 * ud p3 c3 * ud p4 c4) <
          un p1 c1 * un p2 c2 * un p3 c3 * un p4 c4 * P := by
        calc S * (ud p1 c1 * ud p2 c2 * ud p3 c3 * ud p4 c4)
            = (sigma 1 (p1 ^ e1) * ud p1 c1) * (sigma 1 (p2 ^ e2) * ud p2 c2) *
                (sigma 1 (p3 ^ e3) * ud p3 c3) * (sigma 1 (p4 ^ e4) * ud p4 c4) := by ring
          _ < (un p1 c1 * p1 ^ e1) * (un p2 c2 * p2 ^ e2) *
                (un p3 c3 * p3 ^ e3) * (un p4 c4 * p4 ^ e4) := hmul
          _ = un p1 c1 * un p2 c2 * un p3 c3 * un p4 c4 * P := by ring
      have haU := Nat.mul_lt_mul_of_pos_left hU ha
      have heq' : a * (S * (ud p1 c1 * ud p2 c2 * ud p3 c3 * ud p4 c4)) =
          ((a + b) * (ud p1 c1 * ud p2 c2 * ud p3 c3 * ud p4 c4)) * P := by
        calc a * (S * (ud p1 c1 * ud p2 c2 * ud p3 c3 * ud p4 c4))
            = (a * S) * (ud p1 c1 * ud p2 c2 * ud p3 c3 * ud p4 c4) := by ring
          _ = ((a + b) * P) * (ud p1 c1 * ud p2 c2 * ud p3 c3 * ud p4 c4) := by rw [heq]
          _ = ((a + b) * (ud p1 c1 * ud p2 c2 * ud p3 c3 * ud p4 c4)) * P := by ring
      rw [heq'] at haU
      have heqP : a * (un p1 c1 * un p2 c2 * un p3 c3 * un p4 c4 * P) =
          (a * (un p1 c1 * un p2 c2 * un p3 c3 * un p4 c4)) * P := by ring
      rw [heqP] at haU
      have hlt' := Nat.lt_of_mul_lt_mul_right haU
      dsimp only [a, b] at hlt'
      omega
    · have hnone : (c1 || c2 || c3 || c4) = false := Bool.eq_false_iff.mpr hsome
      rw [hnone] at hup
      simp only [Bool.false_eq_true, ↓reduceIte, bne_iff_ne, ne_eq] at hup
      simp only [Bool.or_eq_false_iff, c1, c2, c3, c4, decide_eq_false_iff_not] at hnone
      rcases hnone with ⟨⟨⟨hc1, hc2⟩, hc3⟩, hc4⟩
      have hu1 := local_upper_eq hp1 hc1 he1
      have hu2 := local_upper_eq hp2 hc2 he2
      have hu3 := local_upper_eq hp3 hc3 he3
      have hu4 := local_upper_eq hp4 hc4 he4
      have hU : S * (ud p1 c1 * ud p2 c2 * ud p3 c3 * ud p4 c4) =
          un p1 c1 * un p2 c2 * un p3 c3 * un p4 c4 * P := by
        calc S * (ud p1 c1 * ud p2 c2 * ud p3 c3 * ud p4 c4)
            = (sigma 1 (p1 ^ e1) * ud p1 c1) * (sigma 1 (p2 ^ e2) * ud p2 c2) *
                (sigma 1 (p3 ^ e3) * ud p3 c3) * (sigma 1 (p4 ^ e4) * ud p4 c4) := by ring
          _ = (un p1 c1 * p1 ^ e1) * (un p2 c2 * p2 ^ e2) *
                (un p3 c3 * p3 ^ e3) * (un p4 c4 * p4 ^ e4) := by rw [hu1, hu2, hu3, hu4]
          _ = un p1 c1 * un p2 c2 * un p3 c3 * un p4 c4 * P := by ring
      have heqU : (a + b) * (ud p1 c1 * ud p2 c2 * ud p3 c3 * ud p4 c4) * P =
          (a * (un p1 c1 * un p2 c2 * un p3 c3 * un p4 c4)) * P := by
        calc (a + b) * (ud p1 c1 * ud p2 c2 * ud p3 c3 * ud p4 c4) * P
            = ((a + b) * P) * (ud p1 c1 * ud p2 c2 * ud p3 c3 * ud p4 c4) := by ring
          _ = (a * S) * (ud p1 c1 * ud p2 c2 * ud p3 c3 * ud p4 c4) := by rw [← heq]
          _ = a * (S * (ud p1 c1 * ud p2 c2 * ud p3 c3 * ud p4 c4)) := by ring
          _ = a * (un p1 c1 * un p2 c2 * un p3 c3 * un p4 c4 * P) := by rw [hU]
          _ = (a * (un p1 c1 * un p2 c2 * un p3 c3 * un p4 c4)) * P := by ring
      exact hup (Nat.mul_right_cancel hP heqU).symm

private lemma prod_of_sort4 {s : Finset ℕ} {p1 p2 p3 p4 : ℕ}
    (hs : s.sort = [p1, p2, p3, p4]) (f : ℕ → ℕ) :
    ∏ p ∈ s, f p = f p1 * f p2 * f p3 * f p4 := by
  rw [Finset.prod_eq_multiset_prod, ← s.sort_eq (· ≤ ·), hs]
  simp [mul_assoc]

private lemma elimSupport_sound {u p1 p2 p3 p4 : ℕ}
    (hu : u ≠ 0)
    (hsort : u.primeFactors.sort = [p1, p2, p3, p4])
    (hsq : IsSquare u)
    (hel : elimSupport p1 p2 p3 p4 = true) :
    sigma 1 u ≠ u + u.totient := by
  intro heq
  have mem_pf : ∀ p, p ∈ [p1, p2, p3, p4] → p ∈ u.primeFactors := by
    intro p hmem
    exact (u.primeFactors.mem_sort (· ≤ ·)).mp (by rw [hsort]; exact hmem)
  have hp1 : p1.Prime := Nat.prime_of_mem_primeFactors (mem_pf p1 (by simp))
  have hp2 : p2.Prime := Nat.prime_of_mem_primeFactors (mem_pf p2 (by simp))
  have hp3 : p3.Prime := Nat.prime_of_mem_primeFactors (mem_pf p3 (by simp))
  have hp4 : p4.Prime := Nat.prime_of_mem_primeFactors (mem_pf p4 (by simp))
  have hupow : u = p1 ^ u.factorization p1 * p2 ^ u.factorization p2 *
      p3 ^ u.factorization p3 * p4 ^ u.factorization p4 := by
    have hpf := Nat.prod_primeFactors_pow_factorization hu
    rw [prod_of_sort4 hsort (fun p => p ^ u.factorization p)] at hpf
    exact hpf
  have hsprod : sigma 1 u = sigma 1 (p1 ^ u.factorization p1) *
      sigma 1 (p2 ^ u.factorization p2) * sigma 1 (p3 ^ u.factorization p3) *
      sigma 1 (p4 ^ u.factorization p4) := by
    have hs := isMultiplicative_sigma.multiplicative_factorization (sigma 1) hu
    change sigma 1 u = ∏ p ∈ u.primeFactors, sigma 1 (p ^ u.factorization p) at hs
    rw [hs, prod_of_sort4 hsort (fun p => sigma 1 (p ^ u.factorization p))]
  have htot : u.totient * (p1 * p2 * p3 * p4) =
      u * ((p1 - 1) * (p2 - 1) * (p3 - 1) * (p4 - 1)) := by
    have ht := Nat.totient_mul_prod_primeFactors u
    rw [prod_of_sort4 hsort (fun p => p), prod_of_sort4 hsort (fun p => p - 1)] at ht
    exact ht
  have heq_norm : (p1 * p2 * p3 * p4) *
      (sigma 1 (p1 ^ u.factorization p1) * sigma 1 (p2 ^ u.factorization p2) *
        sigma 1 (p3 ^ u.factorization p3) * sigma 1 (p4 ^ u.factorization p4)) =
      (p1 * p2 * p3 * p4 + (p1 - 1) * (p2 - 1) * (p3 - 1) * (p4 - 1)) *
        (p1 ^ u.factorization p1 * p2 ^ u.factorization p2 *
          p3 ^ u.factorization p3 * p4 ^ u.factorization p4) := by
    rw [← hsprod, ← hupow]
    calc (p1 * p2 * p3 * p4) * sigma 1 u
        = sigma 1 u * (p1 * p2 * p3 * p4) := by ring
      _ = (u + u.totient) * (p1 * p2 * p3 * p4) := by rw [heq]
      _ = u * (p1 * p2 * p3 * p4) + u.totient * (p1 * p2 * p3 * p4) := by ring
      _ = u * (p1 * p2 * p3 * p4) + u * ((p1 - 1) * (p2 - 1) * (p3 - 1) * (p4 - 1)) := by rw [htot]
      _ = (p1 * p2 * p3 * p4 + (p1 - 1) * (p2 - 1) * (p3 - 1) * (p4 - 1)) * u := by ring
  have exp_shape : ∀ {p : ℕ}, p ∈ u.primeFactors → u.factorization p = 2 ∨ 4 ≤ u.factorization p := by
    intro p hp
    have hpr := Nat.prime_of_mem_primeFactors hp
    have hdvd := Nat.dvd_of_mem_primeFactors hp
    have h2 : p * p ∣ u := OMA.R_mo_342609_R1_H1_R1.sq_dvd hpr hsq hdvd
    have hge2 : 2 ≤ u.factorization p := by
      rw [← pow_two] at h2
      exact (hpr.pow_dvd_iff_le_factorization hu).mp h2
    obtain ⟨k, rfl⟩ := hsq
    have hfac : (k * k).factorization p = 2 * k.factorization p := by
      rw [← pow_two, Nat.factorization_pow]
      simp
    omega
  have he1 := exp_shape (mem_pf p1 (by simp))
  have he2 := exp_shape (mem_pf p2 (by simp))
  have he3 := exp_shape (mem_pf p3 (by simp))
  have he4 := exp_shape (mem_pf p4 (by simp))
  simp only [elimSupport, List.all_eq_true, List.mem_cons, List.not_mem_nil, or_false] at hel
  have hm := hel (decide (4 ≤ u.factorization p1)) (Bool.dichotomy _)
    (decide (4 ≤ u.factorization p2)) (Bool.dichotomy _)
    (decide (4 ≤ u.factorization p3)) (Bool.dichotomy _)
    (decide (4 ≤ u.factorization p4)) (Bool.dichotomy _)
  exact maskElim_contra hp1 hp2 hp3 hp4 he1 he2 he3 he4 heq_norm hm

private lemma ratio_step {q p : ℕ} (hq : 1 ≤ q) (hqp : q ≤ p) :
    (q - 1) * p ≤ q * (p - 1) := by
  obtain ⟨r, rfl⟩ : ∃ r, q = r + 1 := ⟨q - 1, by omega⟩
  obtain ⟨s, rfl⟩ : ∃ s, p = r + s + 1 := ⟨p - (r + 1), by omega⟩
  simp only [Nat.add_sub_cancel]
  nlinarith

private lemma ratio_contra {p1 p2 p3 p4 q1 q2 q3 q4 : ℕ}
    (hq1 : 1 ≤ q1) (hq2 : 1 ≤ q2) (hq3 : 1 ≤ q3) (hq4 : 1 ≤ q4)
    (hp1 : q1 ≤ p1) (hp2 : q2 ≤ p2) (hp3 : q3 ≤ p3) (hp4 : q4 ≤ p4)
    (hc : 13 * (q1 * q2 * q3 * q4) ≤ 21 * ((q1 - 1) * (q2 - 1) * (q3 - 1) * (q4 - 1)))
    (hup : ((p1 - 1) * (p2 - 1) * (p3 - 1) * (p4 - 1)) *
        (p1 * p2 * p3 * p4 + (p1 - 1) * (p2 - 1) * (p3 - 1) * (p4 - 1)) <
      (p1 * p2 * p3 * p4) * (p1 * p2 * p3 * p4)) : False := by
  set a := p1 * p2 * p3 * p4
  set b := (p1 - 1) * (p2 - 1) * (p3 - 1) * (p4 - 1)
  set Q := q1 * q2 * q3 * q4
  set R := (q1 - 1) * (q2 - 1) * (q3 - 1) * (q4 - 1)
  have hQ : 0 < Q := by positivity
  have hm := mul4_le (ratio_step hq1 hp1) (ratio_step hq2 hp2)
    (ratio_step hq3 hp3) (ratio_step hq4 hp4)
  have hRa : R * a ≤ Q * b := by
    calc R * a = ((q1 - 1) * p1) * ((q2 - 1) * p2) * ((q3 - 1) * p3) * ((q4 - 1) * p4) := by ring
      _ ≤ (q1 * (p1 - 1)) * (q2 * (p2 - 1)) * (q3 * (p3 - 1)) * (q4 * (p4 - 1)) := hm
      _ = Q * b := by ring
  have h13 : 13 * Q * a ≤ 21 * Q * b := by
    calc 13 * Q * a = (13 * Q) * a := by ring
      _ ≤ (21 * R) * a := Nat.mul_le_mul_right a hc
      _ = 21 * (R * a) := by ring
      _ ≤ 21 * (Q * b) := Nat.mul_le_mul_left 21 hRa
      _ = 21 * Q * b := by ring
  have h13' : 13 * a ≤ 21 * b := by
    have : Q * (13 * a) ≤ Q * (21 * b) := by linarith
    exact Nat.le_of_mul_le_mul_left this hQ
  nlinarith

end OMA.P_mo_342609_R1_H1_R1_H1_R2_H1

theorem OMA.solution : OMA.R_mo_342609_R1_H1_R1_H1_R2.H1 := by
  intro u hodd hsq h3 hcard hup hlow
  have hu0 : u ≠ 0 := by rintro rfl; simp at hodd
  have hlen : u.primeFactors.sort.length = 4 := by rw [Finset.length_sort, hcard]
  match hsort : u.primeFactors.sort with
  | [p1, p2, p3, p4] =>
    have hlt : p1 < p2 ∧ p2 < p3 ∧ p3 < p4 := by
      have hp := u.primeFactors.pairwise_sort (· ≤ ·)
      have hnd := u.primeFactors.sort_nodup (· ≤ ·)
      rw [hsort] at hp hnd
      simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, List.nodup_cons] at hp hnd
      omega
    rcases hlt with ⟨_, h23, h34⟩
    have mem_pf : ∀ p, p ∈ [p1, p2, p3, p4] → p ∈ u.primeFactors := by
      intro p hmem
      exact (u.primeFactors.mem_sort (· ≤ ·)).mp (by rw [hsort]; exact hmem)
    have hp1 : p1.Prime := Nat.prime_of_mem_primeFactors (mem_pf p1 (by simp))
    have hp2 : p2.Prime := Nat.prime_of_mem_primeFactors (mem_pf p2 (by simp))
    have hp3 : p3.Prime := Nat.prime_of_mem_primeFactors (mem_pf p3 (by simp))
    have hp4 : p4.Prime := Nat.prime_of_mem_primeFactors (mem_pf p4 (by simp))
    have hd1 := Nat.dvd_of_mem_primeFactors (mem_pf p1 (by simp))
    have h5le : 5 ≤ p1 := OMA.R_mo_342609_R1_H1_R1_H1_R2.five_le hp1 hodd h3 hd1
    rw [OMA.P_mo_342609_R1_H1_R1_H1_R2_H1.prod_of_sort4 hsort (fun p => p - 1),
      OMA.P_mo_342609_R1_H1_R1_H1_R2_H1.prod_of_sort4 hsort (fun p => p)] at hup hlow
    rw [OMA.P_mo_342609_R1_H1_R1_H1_R2_H1.prod_of_sort4 hsort (fun p => p * p + p + 1)] at hlow
    have hp1_eq : p1 = 5 := by
      by_contra hne
      have hp1_7 : 7 ≤ p1 := by
        have : p1 ≠ 6 := by rintro rfl; exact absurd hp1 (by norm_num)
        omega
      have hp2_11 : 11 ≤ p2 := by
        have : p2 ≠ 8 := by rintro rfl; exact absurd hp2 (by norm_num)
        have : p2 ≠ 9 := by rintro rfl; exact absurd hp2 (by norm_num)
        have : p2 ≠ 10 := by rintro rfl; exact absurd hp2 (by norm_num)
        omega
      have hp3_13 : 13 ≤ p3 := by
        have : p3 ≠ 12 := by rintro rfl; exact absurd hp3 (by norm_num)
        omega
      have hp4_17 : 17 ≤ p4 := by
        have : p4 ≠ 14 := by rintro rfl; exact absurd hp4 (by norm_num)
        have : p4 ≠ 15 := by rintro rfl; exact absurd hp4 (by norm_num)
        have : p4 ≠ 16 := by rintro rfl; exact absurd hp4 (by norm_num)
        omega
      exact OMA.P_mo_342609_R1_H1_R1_H1_R2_H1.ratio_contra
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hp1_7 hp2_11 hp3_13 hp4_17 (by norm_num) hup
    subst hp1_eq
    have hp2_eq : p2 = 7 := by
      by_contra hne
      have hp2_11 : 11 ≤ p2 := by
        have : p2 ≠ 6 := by rintro rfl; exact absurd hp2 (by norm_num)
        have : p2 ≠ 8 := by rintro rfl; exact absurd hp2 (by norm_num)
        have : p2 ≠ 9 := by rintro rfl; exact absurd hp2 (by norm_num)
        have : p2 ≠ 10 := by rintro rfl; exact absurd hp2 (by norm_num)
        omega
      have hp3_13 : 13 ≤ p3 := by
        have : p3 ≠ 12 := by rintro rfl; exact absurd hp3 (by norm_num)
        omega
      have hp4_17 : 17 ≤ p4 := by
        have : p4 ≠ 14 := by rintro rfl; exact absurd hp4 (by norm_num)
        have : p4 ≠ 15 := by rintro rfl; exact absurd hp4 (by norm_num)
        have : p4 ≠ 16 := by rintro rfl; exact absurd hp4 (by norm_num)
        omega
      exact OMA.P_mo_342609_R1_H1_R1_H1_R2_H1.ratio_contra
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (le_refl 5) hp2_11 hp3_13 hp4_17 (by norm_num) hup
    subst hp2_eq
    have hp3_cases : p3 = 11 ∨ p3 = 13 ∨ p3 = 17 := by
      by_contra hnot
      have hp3_19 : 19 ≤ p3 := by
        have : p3 ≠ 8 := by rintro rfl; exact absurd hp3 (by norm_num)
        have : p3 ≠ 9 := by rintro rfl; exact absurd hp3 (by norm_num)
        have : p3 ≠ 10 := by rintro rfl; exact absurd hp3 (by norm_num)
        have : p3 ≠ 12 := by rintro rfl; exact absurd hp3 (by norm_num)
        have : p3 ≠ 14 := by rintro rfl; exact absurd hp3 (by norm_num)
        have : p3 ≠ 15 := by rintro rfl; exact absurd hp3 (by norm_num)
        have : p3 ≠ 16 := by rintro rfl; exact absurd hp3 (by norm_num)
        have : p3 ≠ 18 := by rintro rfl; exact absurd hp3 (by norm_num)
        omega
      have hp4_23 : 23 ≤ p4 := by
        have : p4 ≠ 20 := by rintro rfl; exact absurd hp4 (by norm_num)
        have : p4 ≠ 21 := by rintro rfl; exact absurd hp4 (by norm_num)
        have : p4 ≠ 22 := by rintro rfl; exact absurd hp4 (by norm_num)
        omega
      exact OMA.P_mo_342609_R1_H1_R1_H1_R2_H1.ratio_contra
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (le_refl 5) (le_refl 7) hp3_19 hp4_23 (by norm_num) hup
    have hbound : p3 = 11 ∧ p4 ≤ 116 ∨ p3 = 13 ∧ p4 ≤ 42 ∨ p3 = 17 ∧ p4 ≤ 23 := by
      obtain ⟨k, hk⟩ : ∃ k, p4 = k + 1 := ⟨p4 - 1, by omega⟩
      rcases hp3_cases with rfl | rfl | rfl
      · left; refine ⟨rfl, ?_⟩
        by_contra hbig
        rw [hk] at hup
        simp only [Nat.add_sub_cancel] at hup
        norm_num at hup
        nlinarith
      · right; left; refine ⟨rfl, ?_⟩
        by_contra hbig
        rw [hk] at hup
        simp only [Nat.add_sub_cancel] at hup
        norm_num at hup
        nlinarith
      · right; right; refine ⟨rfl, ?_⟩
        by_contra hbig
        rw [hk] at hup
        simp only [Nat.add_sub_cancel] at hup
        norm_num at hup
        nlinarith
    have hcq := OMA.P_mo_342609_R1_H1_R1_H1_R2_H1.checkQuad_of_le p3 p4 hbound h34
    have helim : OMA.P_mo_342609_R1_H1_R1_H1_R2_H1.elimSupport 5 7 p3 p4 = true := by
      have hp4_2 : p4 % 2 ≠ 0 := by
        intro hm
        have := Nat.dvd_of_mod_eq_zero hm
        have : 2 = p4 := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp4).mp this
        omega
      have hp4_3 : p4 % 3 ≠ 0 := by
        intro hm
        have := Nat.dvd_of_mod_eq_zero hm
        have : 3 = p4 := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp4).mp this
        omega
      have hp4_5 : p4 % 5 ≠ 0 := by
        intro hm
        have := Nat.dvd_of_mod_eq_zero hm
        have : 5 = p4 := (Nat.prime_dvd_prime_iff_eq (by norm_num) hp4).mp this
        omega
      have hskip : (p4 ≤ p3 || p4 % 2 == 0 || p4 % 3 == 0 || p4 % 5 == 0) = false := by
        simp [Bool.or_eq_false_iff, Nat.not_le_of_gt h34, hp4_2, hp4_3, hp4_5]
      dsimp only [OMA.P_mo_342609_R1_H1_R1_H1_R2_H1.checkQuad] at hcq
      rw [hskip] at hcq
      simp only [Bool.false_eq_true, ↓reduceIte] at hcq
      have hcond : (4 * 6 * (p3 - 1) * (p4 - 1) *
          (5 * 7 * p3 * p4 + 4 * 6 * (p3 - 1) * (p4 - 1)) < 5 * 7 * p3 * p4 * (5 * 7 * p3 * p4) &&
          31 * 57 * (p3 * p3 + p3 + 1) * (p4 * p4 + p4 + 1) ≤
          5 * 7 * p3 * p4 * (5 * 7 * p3 * p4 + 4 * 6 * (p3 - 1) * (p4 - 1))) = true := by
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        norm_num at hup hlow
        constructor
        · convert hup using 1
        · convert hlow using 1
      simpa [hcond] using hcq
    exact OMA.P_mo_342609_R1_H1_R1_H1_R2_H1.elimSupport_sound hu0 hsort hsq helim
  | [] => rw [hsort] at hlen; simp at hlen
  | [_] => rw [hsort] at hlen; simp at hlen
  | [_, _] => rw [hsort] at hlen; simp at hlen
  | [_, _, _] => rw [hsort] at hlen; simp at hlen
  | _ :: _ :: _ :: _ :: _ :: _ => rw [hsort] at hlen; simp at hlen
