import OMAReductions.R_mo_509519_R2_H2_R1

-- Step mo-509519.R2.H2.R1.H1: hypothesis H1 of reduction mo-509519.R2.H2.R1
-- Credit: @survexman
-- H1 := ∀ i : ℕ, i ≤ 300 → 1000 < Nat.nth Nat.Prime i → IsRecord i → gap (i + 1) ≤ gap i
-- Proof: table of the primes p_153 = 887, ..., p_303 = 2003 checked in the kernel (fast trial division
-- isP and a structural prime counter cnt, Nat.nth_count). Above 1000 the only record gaps with i ≤ 300
-- are at 1129 (gap 22, next gap 2) and 1327 (gap 34, next gap 6); every other i has an earlier j with
-- gap j ≥ gap i.

namespace MO509519L

def noDiv (n : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | f+1, d => if n < d * d then true else if n % d = 0 then false else noDiv n f (d + 1)

def isP (n : ℕ) : Bool := decide (2 ≤ n) && noDiv n n 2

theorem noDiv_true {n : ℕ} : ∀ f d, noDiv n f d = true → n < (d + f) * (d + f) →
    ∀ m, d ≤ m → m * m ≤ n → ¬ m ∣ n := by
  intro f
  induction f with
  | zero =>
    intro d _ hlt m hdm hmm
    simp at hlt
    exfalso; have := Nat.mul_le_mul hdm hdm; omega
  | succ f ih =>
    intro d h hlt m hdm hmm
    simp only [noDiv] at h
    by_cases h1 : n < d * d
    · exfalso; have := Nat.mul_le_mul hdm hdm; omega
    · rw [if_neg h1] at h
      by_cases h2 : n % d = 0
      · rw [if_pos h2] at h; exact absurd h (by simp)
      · rw [if_neg h2] at h
        rcases Nat.eq_or_lt_of_le hdm with rfl | hlt'
        · intro hd; exact h2 (Nat.mod_eq_zero_of_dvd hd)
        · exact ih (d + 1) h (by rw [show d + 1 + f = d + (f + 1) by omega]; exact hlt) m hlt' hmm

theorem noDiv_false {n : ℕ} : ∀ f d, 1 ≤ d → noDiv n f d = false →
    ∃ m, d ≤ m ∧ m * m ≤ n ∧ m ∣ n := by
  intro f
  induction f with
  | zero => intro d _ h; simp [noDiv] at h
  | succ f ih =>
    intro d hd h
    simp only [noDiv] at h
    by_cases h1 : n < d * d
    · rw [if_pos h1] at h; exact absurd h (by simp)
    · rw [if_neg h1] at h
      by_cases h2 : n % d = 0
      · exact ⟨d, le_rfl, by omega, Nat.dvd_of_mod_eq_zero h2⟩
      · rw [if_neg h2] at h
        obtain ⟨m, hm1, hm2, hm3⟩ := ih (d + 1) (by omega) h
        exact ⟨m, by omega, hm2, hm3⟩

theorem isP_iff (n : ℕ) : isP n = true ↔ n.Prime := by
  rw [Nat.prime_def_le_sqrt]
  constructor
  · intro h
    simp only [isP, Bool.and_eq_true, decide_eq_true_eq] at h
    refine ⟨h.1, fun m hm2 hms => ?_⟩
    have hmm : m * m ≤ n := Nat.le_sqrt.mp hms
    exact noDiv_true n 2 h.2 (by nlinarith) m hm2 hmm
  · rintro ⟨h2, h⟩
    simp only [isP, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨h2, ?_⟩
    cases hb : noDiv n n 2
    · obtain ⟨m, hm1, hm2, hm3⟩ := noDiv_false n 2 (by omega) hb
      exact absurd hm3 (h m hm1 (Nat.le_sqrt.mpr hm2))
    · rfl

def cnt : ℕ → ℕ
  | 0 => 0
  | n+1 => cnt n + if isP n then 1 else 0

theorem cnt_eq : ∀ n, cnt n = Nat.count Nat.Prime n := by
  intro n
  induction n with
  | zero => simp [cnt]
  | succ n ih =>
    rw [cnt, ih, Nat.count_succ]
    congr 1
    by_cases h : n.Prime
    · rw [if_pos ((isP_iff n).mpr h), if_pos h]
    · rw [if_neg (fun h' => h ((isP_iff n).mp h')), if_neg h]

def P : List ℕ := [887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879, 1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987, 1993, 1997, 1999, 2003]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tab : ∀ k < 151, isP (P.getD k 0) = true ∧ cnt (P.getD k 0) = 153 + k := by
  decide +kernel

theorem nth_tab (k : ℕ) (hk : k < 151) : Nat.nth Nat.Prime (153 + k) = P.getD k 0 := by
  obtain ⟨h1, h2⟩ := tab k hk
  rw [← h2, cnt_eq]
  exact Nat.nth_count ((isP_iff _).mp h1)

def g (i : ℕ) : ℕ := P.getD (i + 1 - 153) 0 - P.getD (i - 153) 0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem dec : ∀ i < 301, 168 ≤ i →
    (∃ j < i, 153 ≤ j ∧ g i ≤ g j) ∨ g (i + 1) ≤ g i := by
  decide +kernel

theorem gap_eq (i : ℕ) (h1 : 153 ≤ i) (h2 : i ≤ 302) : OMA.S_mo_509519.gap i = g i := by
  have a := nth_tab (i - 153) (by omega)
  have b := nth_tab (i + 1 - 153) (by omega)
  rw [show 153 + (i - 153) = i by omega] at a
  rw [show 153 + (i + 1 - 153) = i + 1 by omega] at b
  rw [OMA.S_mo_509519.gap, g, a, b]

end MO509519L

open MO509519L in
theorem OMA.solution : OMA.R_mo_509519_R2_H2_R1.H1 := by
  intro i hi hbig hrec
  by_cases hlo : i < 168
  · exfalso
    have hm : Nat.nth Nat.Prime i ≤ Nat.nth Nat.Prime (153 + 14) :=
      (Nat.nth_strictMono Nat.infinite_setOf_prime).monotone (show i ≤ 153 + 14 by omega)
    rw [nth_tab 14 (by norm_num)] at hm
    have : P.getD 14 0 = 997 := by decide
    omega
  · rcases dec i (by omega) (by omega) with ⟨j, hj, hj153, hgj⟩ | hg
    · exfalso
      have := hrec j hj
      rw [gap_eq i (by omega) (by omega), gap_eq j hj153 (by omega)] at this
      omega
    · rw [gap_eq i (by omega) (by omega), gap_eq (i + 1) (by omega) (by omega)]
      exact hg
