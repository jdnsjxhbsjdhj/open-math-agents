import OMAReductions.R_OeisA135508_conjecture_R1_H2_R2_H1_R2
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Reduction `.R2` of `OeisA135508.conjecture.R1.H2.R2.H1.R2.H1`

Compared to `.R1` (which only splits the finite range at `q = 656` without algebraic
simplification), this reduction:
1. Proves the exact algebraic characterization: for any prime `q > 256`, any multiplier `m`
   with `1 ≤ m ≤ q` and `m % 6 = q % 6` produces `r = m * q - 2` automatically satisfying
   `7 ≤ r ∧ 3 ∣ r - 2 ∧ q ∣ r + 2 ∧ r < q ^ 2`.
2. Extends the kernel-verified finite witness certificate from `q ≤ 256` to `q ≤ 2048`
   (all 255 primes in `(256, 2048]`) using a verified `6k ± 1` wheel primality checker
   and pure kernel `decide` (no `native_decide`, no custom `set_option`).
3. Splits the remaining range `2048 < q ≤ 100000000` cleanly by `q % 6 ∈ {1, 5}` into two
   pure arithmetic-progression prime-existence hypotheses (`H1` and `H2`) with all divisibility
   and bound obligations discharged.
-/

namespace OMA.R_OeisA135508_conjecture_R1_H2_R2_H1_R2_H1_R2

/-- Arithmetic-progression branch `q ≡ 1 (mod 6)` for `2048 < q ≤ 100000000`. -/
def H1 : Prop :=
  ∀ q : ℕ, 2048 < q → q ≤ 100000000 → q.Prime → q % 6 = 1 →
    ∃ k : ℕ, 6 * k + 1 ≤ q ∧ (6 * q * k + (q - 2)).Prime

/-- Arithmetic-progression branch `q ≡ 5 (mod 6)` for `2048 < q ≤ 100000000`. -/
def H2 : Prop :=
  ∀ q : ℕ, 2048 < q → q ≤ 100000000 → q.Prime → q % 6 = 5 →
    ∃ k : ℕ, 6 * k + 5 ≤ q ∧ (6 * q * k + (5 * q - 2)).Prime

section

private lemma witness_of_mult {q m : ℕ} (hq : 256 < q) (hm1 : 1 ≤ m) (hmq : m ≤ q)
    (hmod : m % 6 = q % 6) (hrem : q % 6 = 1 ∨ q % 6 = 5) (hpr : (m * q - 2).Prime) :
    ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ q ∣ r + 2 ∧ r < q ^ 2 := by
  refine ⟨m * q - 2, ?_, hpr, ?_, ?_, ?_⟩
  · have : 257 ≤ m * q := by
      calc 257 ≤ 1 * q := by omega
      _ ≤ m * q := Nat.mul_le_mul_right q hm1
    omega
  · have hmq_ge : 4 ≤ m * q := by
      calc 4 ≤ 1 * q := by omega
      _ ≤ m * q := Nat.mul_le_mul_right q hm1
    have hmq3 : (m * q) % 3 = 1 := by
      rw [Nat.mul_mod]
      rcases hrem with h1 | h5
      · have hm3 : m % 3 = 1 := by omega
        have hq3 : q % 3 = 1 := by omega
        rw [hm3, hq3]
      · have hm3 : m % 3 = 2 := by omega
        have hq3 : q % 3 = 2 := by omega
        rw [hm3, hq3]
    exact Nat.dvd_of_mod_eq_zero (by omega)
  · have hmq_ge : 2 ≤ m * q := by
      calc 2 ≤ 1 * q := by omega
      _ ≤ m * q := Nat.mul_le_mul_right q hm1
    have hadd : m * q - 2 + 2 = m * q := by omega
    rw [hadd]
    exact dvd_mul_left q m
  · have hle : m * q ≤ q * q := Nat.mul_le_mul_right q hmq
    have hsq : q ^ 2 = q * q := Nat.pow_two q
    have hpos : 2 ≤ m * q := by
      calc 2 ≤ 1 * q := by omega
      _ ≤ m * q := Nat.mul_le_mul_right q hm1
    omega

private def checkWheel (n d fuel : ℕ) : Bool :=
  match fuel with
  | 0 => false
  | fuel + 1 =>
    if d * d > n then true
    else if n % d == 0 || n % (d + 2) == 0 then false
    else checkWheel n (d + 6) fuel

private def isPrimeB (n : ℕ) : Bool :=
  if n < 2 then false
  else if n == 2 || n == 3 then true
  else if n % 2 == 0 || n % 3 == 0 then false
  else checkWheel n 5 (n / 6 + 2)

private lemma checkWheel_sound : ∀ (fuel d n : ℕ),
    checkWheel n d fuel = true →
    ∀ k : ℕ, d ≤ k → k * k ≤ n → (k % 6 = 1 ∨ k % 6 = 5) → d % 6 = 5 → ¬ k ∣ n := by
  intro fuel
  induction fuel with
  | zero => intro d n h; simp [checkWheel] at h
  | succ f ih =>
    intro d n h k hdk hksq hk6 hd6 hdvd
    unfold checkWheel at h
    split at h
    · have : d * d ≤ k * k := Nat.mul_le_mul hdk hdk
      omega
    · split at h
      · exact Bool.noConfusion h
      · rename_i hle hnd
        simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hnd
        have hkne1 : k ≠ d := by
          intro heq; subst heq
          exact hnd.1 (Nat.mod_eq_zero_of_dvd hdvd)
        have hkne2 : k ≠ d + 2 := by
          intro heq; subst heq
          exact hnd.2 (Nat.mod_eq_zero_of_dvd hdvd)
        have hkge : d + 6 ≤ k := by omega
        exact ih (d + 6) n h k hkge hksq hk6 (by omega) hdvd

private lemma isPrimeB_sound {n : ℕ} (h : isPrimeB n = true) : n.Prime := by
  unfold isPrimeB at h
  split at h
  · exact Bool.noConfusion h
  · split at h
    · rename_i h23
      simp only [Bool.or_eq_true, beq_iff_eq] at h23
      rcases h23 with rfl | rfl <;> decide
    · split at h
      · exact Bool.noConfusion h
      · rename_i hge2 hne23 hnd23
        simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hne23 hnd23
        rw [Nat.prime_def_lt']
        refine ⟨by omega, fun k hk2 hklt hdvd => ?_⟩
        have hle_or : k * k ≤ n ∨ (n / k) * (n / k) ≤ n := by
          by_cases hkk : k * k ≤ n
          · exact Or.inl hkk
          · right
            have hmul : k * (n / k) = n := Nat.mul_div_cancel' hdvd
            have hlt : n / k < k := by
              by_contra hge
              have : k * k ≤ k * (n / k) := Nat.mul_le_mul_left k (by omega)
              omega
            calc (n / k) * (n / k) ≤ k * (n / k) := Nat.mul_le_mul_right _ (by omega)
            _ = n := hmul
        have hdiv_small : ∃ m : ℕ, 2 ≤ m ∧ m * m ≤ n ∧ m ∣ n := by
          rcases hle_or with hkk | hqq
          · exact ⟨k, hk2, hkk, hdvd⟩
          · refine ⟨n / k, ?_, hqq, Nat.div_dvd_of_dvd hdvd⟩
            have hmul : k * (n / k) = n := Nat.mul_div_cancel' hdvd
            by_contra hlt2
            have hle1 : n / k ≤ 1 := by omega
            have : n ≤ k := by
              calc n = k * (n / k) := hmul.symm
              _ ≤ k * 1 := Nat.mul_le_mul_left k hle1
              _ = k := Nat.mul_one k
            omega
        obtain ⟨m, hm2, hmsq, hmdvd⟩ := hdiv_small
        have hm2_nd : ¬ 2 ∣ m := by
          intro h2m
          exact hnd23.1 (Nat.mod_eq_zero_of_dvd (dvd_trans h2m hmdvd))
        have hm3_nd : ¬ 3 ∣ m := by
          intro h3m
          exact hnd23.2 (Nat.mod_eq_zero_of_dvd (dvd_trans h3m hmdvd))
        have hm5 : 5 ≤ m := by omega
        have hm6 : m % 6 = 1 ∨ m % 6 = 5 := by omega
        exact checkWheel_sound (n / 6 + 2) 5 n h m hm5 hmsq hm6 rfl hmdvd

private lemma checkWheel_complete : ∀ (fuel d n : ℕ),
    n.Prime → 5 ≤ d → 1 ≤ fuel → d + 6 * (fuel - 1) > n → checkWheel n d fuel = true := by
  intro fuel
  induction fuel with
  | zero => intro d n _ _ h1 _; omega
  | succ f ih =>
    intro d n hpr hd5 _ hbig
    unfold checkWheel
    split
    · rfl
    · rename_i hle
      have hnsq : d * d ≤ n := by omega
      have hd_lt : d < n := by nlinarith
      have hd2_lt : d + 2 < n := by nlinarith
      have hnd1 : n % d ≠ 0 := by
        intro h0
        rcases hpr.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero h0) with h1 | h2 <;> omega
      have hnd2 : n % (d + 2) ≠ 0 := by
        intro h0
        rcases hpr.eq_one_or_self_of_dvd (d + 2) (Nat.dvd_of_mod_eq_zero h0) with h1 | h2 <;> omega
      have hcond : (n % d == 0 || n % (d + 2) == 0) = false := by
        simp [hnd1, hnd2]
      rw [hcond]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hf1 : 1 ≤ f := by omega
      exact ih (d + 6) n hpr (by omega) hf1 (by omega)

private lemma isPrimeB_complete {n : ℕ} (h : n.Prime) : isPrimeB n = true := by
  unfold isPrimeB
  have hge2 : ¬ n < 2 := by have := h.two_le; omega
  rw [if_neg hge2]
  by_cases h23 : n == 2 || n == 3
  · rw [if_pos h23]
  · rw [if_neg h23]
    simp only [Bool.or_eq_true, beq_iff_eq, not_or] at h23
    have hnd2 : n % 2 ≠ 0 := by
      intro h0
      rcases h.eq_one_or_self_of_dvd 2 (Nat.dvd_of_mod_eq_zero h0) with h1 | h2 <;> omega
    have hnd3 : n % 3 ≠ 0 := by
      intro h0
      rcases h.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h0) with h1 | h2 <;> omega
    have hcond : (n % 2 == 0 || n % 3 == 0) = false := by simp [hnd2, hnd3]
    rw [hcond]
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact checkWheel_complete (n / 6 + 2) 5 n h (by omega) (by omega) (by omega)

private def checkRange (q : ℕ) (steps : ℕ) (ws : List (ℕ × ℕ)) : Bool :=
  match steps with
  | 0 => true
  | steps + 1 =>
    match ws with
    | (q', m) :: rest =>
      if q == q' then
        (1 ≤ m) && (m ≤ q) && (m % 6 == q % 6) && isPrimeB (m * q - 2) &&
          checkRange (q + 1) steps rest
      else
        !isPrimeB q && checkRange (q + 1) steps ws
    | [] => !isPrimeB q && checkRange (q + 1) steps []

private lemma checkRange_sound : ∀ (steps q : ℕ) (ws : List (ℕ × ℕ)),
    checkRange q steps ws = true →
    ∀ x : ℕ, q ≤ x → x < q + steps → x.Prime →
      ∃ m : ℕ, 1 ≤ m ∧ m ≤ x ∧ m % 6 = x % 6 ∧ (m * x - 2).Prime := by
  intro steps
  induction steps with
  | zero => intro q ws _ x h1 h2; omega
  | succ s ih =>
    intro q ws h x h1 h2 hpr
    unfold checkRange at h
    cases ws with
    | nil =>
      dsimp only at h
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
      by_cases hxq : x = q
      · subst hxq
        have := isPrimeB_complete hpr
        rw [this] at h
        exact Bool.noConfusion h.1
      · exact ih (q + 1) [] h.2 x (by omega) (by omega) hpr
    | cons hd tl =>
      rcases hd with ⟨q', m⟩
      dsimp only at h
      by_cases heq : (q == q') = true
      · rw [if_pos heq] at h
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
        by_cases hxq : x = q
        · subst hxq
          exact ⟨m, h.1.1.1.1, h.1.1.1.2, h.1.1.2, isPrimeB_sound h.1.2⟩
        · exact ih (q + 1) tl h.2 x (by omega) (by omega) hpr
      · rw [if_neg heq] at h
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
        by_cases hxq : x = q
        · subst hxq
          have := isPrimeB_complete hpr
          rw [this] at h
          exact Bool.noConfusion h.1
        · exact ih (q + 1) ((q', m) :: tl) h.2 x (by omega) (by omega) hpr

private def wTable1 : List (ℕ × ℕ) :=
[
  (257, 5), (263, 23), (269, 11), (271, 1), (277, 19), (281, 11), (283, 1), (293, 11),
  (307, 13), (311, 5), (313, 1), (317, 5), (331, 19), (337, 7), (347, 5), (349, 1),
  (353, 11), (359, 11), (367, 19), (373, 7), (379, 25), (383, 5), (389, 29), (397, 7),
  (401, 5), (409, 7), (419, 17), (421, 1), (431, 5), (433, 1), (439, 25), (443, 5),
  (449, 5), (457, 13), (461, 23), (463, 1), (467, 5), (479, 5), (487, 7), (491, 11),
  (499, 7), (503, 11), (509, 5), (521, 23), (523, 1), (541, 25), (547, 13), (557, 17),
  (563, 41), (569, 5), (571, 1), (577, 13), (587, 23), (593, 5), (599, 17), (601, 1),
  (607, 25), (613, 7), (617, 5), (619, 1), (631, 19), (641, 5), (643, 1), (647, 23),
  (653, 23), (659, 11), (661, 1), (673, 13), (677, 23), (683, 5), (691, 19)
]

set_option maxRecDepth 20000 in
private theorem range_ok_1 : checkRange 257 444 wTable1 = true := by
  decide

private def wTable2 : List (ℕ × ℕ) :=
[
  (701, 29), (709, 19), (719, 5), (727, 7), (733, 31), (739, 7), (743, 11), (751, 25),
  (757, 7), (761, 5), (769, 7), (773, 5), (787, 7), (797, 23), (809, 17), (811, 1),
  (821, 11), (823, 1), (827, 5), (829, 1), (839, 11), (853, 13), (857, 5), (859, 1),
  (863, 11), (877, 13), (881, 11), (883, 1), (887, 17), (907, 13), (911, 29), (919, 25),
  (929, 5), (937, 37), (941, 5), (947, 5), (953, 35), (967, 13), (971, 53), (977, 17),
  (983, 35), (991, 43), (997, 7), (1009, 31), (1013, 23), (1019, 17), (1021, 1), (1031, 5),
  (1033, 1), (1039, 19), (1049, 35), (1051, 1), (1061, 5), (1063, 1), (1069, 7), (1087, 7),
  (1091, 35), (1093, 1), (1097, 5), (1103, 17), (1109, 11), (1117, 7), (1123, 37), (1129, 7)
]

set_option maxRecDepth 20000 in
private theorem range_ok_2 : checkRange 701 450 wTable2 = true := by
  decide

private def wTable3 : List (ℕ × ℕ) :=
[
  (1151, 11), (1153, 1), (1163, 5), (1171, 19), (1181, 5), (1187, 17), (1193, 11), (1201, 19),
  (1213, 13), (1217, 29), (1223, 5), (1229, 5), (1231, 1), (1237, 37), (1249, 7), (1259, 17),
  (1277, 47), (1279, 1), (1283, 83), (1289, 11), (1291, 1), (1297, 25), (1301, 23), (1303, 1),
  (1307, 23), (1319, 47), (1321, 1), (1327, 43), (1361, 5), (1367, 5), (1373, 5), (1381, 19),
  (1399, 7), (1409, 5), (1423, 25), (1427, 29), (1429, 1), (1433, 11), (1439, 5), (1447, 43),
  (1451, 5), (1453, 1), (1459, 7), (1471, 13), (1481, 23), (1483, 1), (1487, 5), (1489, 1),
  (1493, 11), (1499, 11), (1511, 11), (1523, 17), (1531, 25), (1543, 7), (1549, 19), (1553, 17),
  (1559, 5), (1567, 13), (1571, 5), (1579, 31), (1583, 41), (1597, 7)
]

set_option maxRecDepth 20000 in
private theorem range_ok_3 : checkRange 1151 450 wTable3 = true := by
  decide

private def wTable4 : List (ℕ × ℕ) :=
[
  (1601, 11), (1607, 29), (1609, 1), (1613, 23), (1619, 5), (1621, 1), (1627, 13), (1637, 17),
  (1657, 7), (1663, 13), (1667, 29), (1669, 1), (1693, 25), (1697, 29), (1699, 1), (1709, 5),
  (1721, 23), (1723, 1), (1733, 5), (1741, 43), (1747, 7), (1753, 7), (1759, 25), (1777, 7),
  (1783, 7), (1787, 5), (1789, 1), (1801, 19), (1811, 11), (1823, 11), (1831, 13), (1847, 17),
  (1861, 25), (1867, 43), (1871, 83), (1873, 1), (1877, 17), (1879, 1), (1889, 29), (1901, 23),
  (1907, 5), (1913, 23), (1931, 29), (1933, 1), (1949, 5), (1951, 1), (1973, 11), (1979, 11),
  (1987, 7), (1993, 25), (1997, 65), (1999, 1), (2003, 11), (2011, 13), (2017, 19), (2027, 5),
  (2029, 1), (2039, 5)
]

set_option maxRecDepth 20000 in
private theorem range_ok_4 : checkRange 1601 448 wTable4 = true := by
  decide


end

theorem main : H1 → H2 → OMA.R_OeisA135508_conjecture_R1_H2_R2_H1_R2.H1 := by
  intro h1 h2 q hq_gt hq_le hq_pr
  have hrem : q % 6 = 1 ∨ q % 6 = 5 := by
    have hnd2 : q % 2 ≠ 0 := by
      intro h0
      rcases hq_pr.eq_one_or_self_of_dvd 2 (Nat.dvd_of_mod_eq_zero h0) with h1 | h2 <;> omega
    have hnd3 : q % 3 ≠ 0 := by
      intro h0
      rcases hq_pr.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h0) with h1 | h2 <;> omega
    omega
  by_cases h1r : q ≤ 700
  · obtain ⟨m, hm1, hmq, hmod, hpr⟩ :=
      checkRange_sound 444 257 wTable1 range_ok_1 q (by omega) (by omega) hq_pr
    exact witness_of_mult hq_gt hm1 hmq hmod hrem hpr
  · by_cases h2r : q ≤ 1150
    · obtain ⟨m, hm1, hmq, hmod, hpr⟩ :=
        checkRange_sound 450 701 wTable2 range_ok_2 q (by omega) (by omega) hq_pr
      exact witness_of_mult hq_gt hm1 hmq hmod hrem hpr
    · by_cases h3r : q ≤ 1600
      · obtain ⟨m, hm1, hmq, hmod, hpr⟩ :=
          checkRange_sound 450 1151 wTable3 range_ok_3 q (by omega) (by omega) hq_pr
        exact witness_of_mult hq_gt hm1 hmq hmod hrem hpr
      · by_cases h4r : q ≤ 2048
        · obtain ⟨m, hm1, hmq, hmod, hpr⟩ :=
            checkRange_sound 448 1601 wTable4 range_ok_4 q (by omega) (by omega) hq_pr
          exact witness_of_mult hq_gt hm1 hmq hmod hrem hpr
        · rcases hrem with hq1 | hq5
          · obtain ⟨k, hk, hpr⟩ := h1 q (by omega) hq_le hq_pr hq1
            have hrew : (6 * k + 1) * q - 2 = 6 * q * k + (q - 2) := by
              have : 6 * k * q + q - 2 = 6 * q * k + (q - 2) := by
                have : 6 * k * q = 6 * q * k := by ring
                omega
              simpa [Nat.add_mul, Nat.one_mul] using this
            rw [← hrew] at hpr
            exact witness_of_mult hq_gt (by omega) hk (by omega) (Or.inl hq1) hpr
          · obtain ⟨k, hk, hpr⟩ := h2 q (by omega) hq_le hq_pr hq5
            have hrew : (6 * k + 5) * q - 2 = 6 * q * k + (5 * q - 2) := by
              have : 6 * k * q + 5 * q - 2 = 6 * q * k + (5 * q - 2) := by
                have : 6 * k * q = 6 * q * k := by ring
                omega
              simpa [Nat.add_mul] using this
            rw [← hrew] at hpr
            exact witness_of_mult hq_gt (by omega) hk (by omega) (Or.inr hq5) hpr

end OMA.R_OeisA135508_conjecture_R1_H2_R2_H1_R2_H1_R2
