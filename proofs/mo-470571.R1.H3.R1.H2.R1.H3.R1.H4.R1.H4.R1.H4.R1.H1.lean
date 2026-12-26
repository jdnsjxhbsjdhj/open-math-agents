import OMAReductions.R_mo_470571_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1

-- Step mo-470571.R1.H3.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H1: finite check, primality not needed. Every odd m in the window is 100001 + 2 i with
-- i < 10000; for each one the kernel evaluates 2 ^ (4 m ^ 4) mod ((2 m) ^ 4 + 1) ^ 2 by binary
-- exponentiation (pm, proved equal to b ^ e % m) and finds it is not ((2 m) ^ 4 + 1) ^ 2 - 1.

namespace OMA.MO470571Cert4

def pm (m : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1 % m
  | fuel + 1, b, e =>
    if e = 0 then 1 % m
    else if e % 2 = 1 then pm m fuel (b ^ 2 % m) (e / 2) * b % m
    else pm m fuel (b ^ 2 % m) (e / 2)

theorem pm_eq (m : ℕ) : ∀ fuel b e, e < 2 ^ fuel → pm m fuel b e = b ^ e % m
  | 0, b, e, h => by
    have he : e = 0 := by simpa using h
    subst he
    simp [pm]
  | fuel + 1, b, e, h => by
    have h2 : e / 2 < 2 ^ fuel := by
      rw [pow_succ] at h
      omega
    have ih := pm_eq m fuel (b ^ 2 % m) (e / 2) h2
    unfold pm
    split_ifs with h0 h1
    · subst h0
      simp
    · rw [ih, ← Nat.pow_mod, Nat.mod_mul_mod]
      have hb : b ^ e = (b ^ 2) ^ (e / 2) * b := by
        rw [← pow_mul, ← pow_succ]
        congr 1
        omega
      rw [hb]
    · rw [ih, ← Nat.pow_mod]
      have hb : b ^ e = (b ^ 2) ^ (e / 2) := by
        rw [← pow_mul]
        congr 1
        omega
      rw [hb]

def okm (m : ℕ) : Bool :=
  (pm (((2 * m) ^ 4 + 1) ^ 2) 70 2 (4 * m ^ 4) + 1) % ((2 * m) ^ 4 + 1) ^ 2 != 0

def chk (s : ℕ) : ℕ → Bool
  | 0 => true
  | n + 1 => okm (s + 2 * n) && chk s n

theorem chk_spec (s : ℕ) : ∀ n, chk s n = true → ∀ i < n, okm (s + 2 * i) = true
  | 0, _, i, hi => absurd hi (Nat.not_lt_zero _)
  | n + 1, h, i, hi => by
    simp only [chk, Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
    · exact chk_spec s n h.2 i hlt
    · subst heq
      exact h.1

theorem c0 : chk 100001 1700 = true := by
  decide +kernel

theorem c1 : chk 103401 1700 = true := by
  decide +kernel

theorem c2 : chk 106801 1700 = true := by
  decide +kernel

theorem c3 : chk 110201 1700 = true := by
  decide +kernel

theorem c4 : chk 113601 1700 = true := by
  decide +kernel

theorem c5 : chk 117001 1500 = true := by
  decide +kernel

theorem key (s n : ℕ) (h : chk s n = true) (i : ℕ) (h1 : s ≤ 100001 + 2 * i)
    (h2 : 100001 + 2 * i < s + 2 * n) (h3 : (100001 + 2 * i - s) % 2 = 0) :
    okm (100001 + 2 * i) = true := by
  have hk := chk_spec s n h ((100001 + 2 * i - s) / 2) (by omega)
  have e : s + 2 * ((100001 + 2 * i - s) / 2) = 100001 + 2 * i := by omega
  rwa [e] at hk

theorem all_ok (i : ℕ) (hi : i < 10000) : okm (100001 + 2 * i) = true := by
  by_cases h0 : i < 1700
  · exact key 100001 1700 c0 i (by omega) (by omega) (by omega)
  by_cases h1 : i < 3400
  · exact key 103401 1700 c1 i (by omega) (by omega) (by omega)
  by_cases h2 : i < 5100
  · exact key 106801 1700 c2 i (by omega) (by omega) (by omega)
  by_cases h3 : i < 6800
  · exact key 110201 1700 c3 i (by omega) (by omega) (by omega)
  by_cases h4 : i < 8500
  · exact key 113601 1700 c4 i (by omega) (by omega) (by omega)
  exact key 117001 1500 c5 i (by omega) (by omega) (by omega)

end OMA.MO470571Cert4

open OMA.MO470571Cert4 in
theorem OMA.solution : OMA.R_mo_470571_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1.H1 := by
  intro m h1 h2 hodd hd0
  have hd : ((2 * m) ^ 4 + 1) ^ 2 ∣ 2 ^ (4 * m ^ 4) + 1 := hd0
  have hm2 : m % 2 = 1 := Nat.odd_iff.mp hodd
  obtain ⟨i, hi, rfl⟩ : ∃ i, i < 10000 ∧ m = 100001 + 2 * i :=
    ⟨(m - 100001) / 2, by omega, by omega⟩
  have hok := all_ok i hi
  have hb : 4 * (100001 + 2 * i) ^ 4 < 2 ^ 70 := by
    have hle : (100001 + 2 * i) ^ 4 ≤ 120000 ^ 4 := Nat.pow_le_pow_left (by omega) 4
    have : 4 * 120000 ^ 4 < 2 ^ 70 := by norm_num
    omega
  unfold okm at hok
  rw [pm_eq _ 70 2 _ hb, Nat.mod_add_mod] at hok
  rw [Nat.dvd_iff_mod_eq_zero] at hd
  rw [hd] at hok
  exact absurd hok (by decide)
