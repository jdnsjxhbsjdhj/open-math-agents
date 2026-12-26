import OMAReductions.R_oeis_a240697_R1_H2_R1
import Mathlib

namespace OMA.P_oeis_a240697_R1_H2_R1_H1

open OMA.S_oeis_a240697

private def noDivBelow (n : ℕ) : ℕ → Bool
  | 0 => true
  | 1 => true
  | d + 2 => (n % (d + 2) != 0 || d + 2 == n) && noDivBelow n (d + 1)

private theorem noDivBelow_spec {n k d : ℕ} (h : noDivBelow n k = true)
    (hd2 : 2 ≤ d) (hdk : d ≤ k) (hdn : d ∣ n) : d = n := by
  induction k with
  | zero => omega
  | succ k ih =>
    match k with
    | 0 => omega
    | m + 1 =>
      simp only [noDivBelow, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, beq_iff_eq] at h
      rcases eq_or_lt_of_le hdk with rfl | hlt
      · rcases h.1 with hne | heq
        · exact absurd (Nat.mod_eq_zero_of_dvd hdn) hne
        · exact heq
      · exact ih h.2 (by omega)

private def isPrimeLt625 (n : ℕ) : Bool :=
  decide (2 ≤ n) && noDivBelow n 25

private theorem prime_of_isPrimeLt625 {n : ℕ} (h : isPrimeLt625 n = true) (hb : n < 625) :
    n.Prime := by
  simp only [isPrimeLt625, Bool.and_eq_true, decide_eq_true_eq] at h
  rw [Nat.prime_def_minFac]
  refine ⟨h.1, ?_⟩
  by_contra hne
  have hnp : ¬ n.Prime := fun hp => hne hp.minFac_eq
  have hsq : n.minFac ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hnp
  have hle : n.minFac ≤ 25 := by
    by_contra hc
    have hge : 26 ≤ n.minFac := by omega
    nlinarith
  have h2 : 2 ≤ n.minFac := (Nat.minFac_prime (by omega)).two_le
  exact hne (noDivBelow_spec h.2 h2 hle (Nat.minFac_dvd n))

private def listedSmall : List ℕ :=
  [1, 2, 3, 4, 6, 16, 19, 31, 34, 44, 64, 76, 79, 86, 124, 139, 181, 229, 259, 269, 274]

private def extraSmall : List ℕ :=
  [5, 7, 8, 9, 10]

private theorem mem_listed_of_mem_listedSmall {n : ℕ} (h : n ∈ listedSmall) :
    n ∈ listed := by
  simp only [listedSmall, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem mem_extra_of_mem_extraSmall {n : ℕ} (h : n ∈ extraSmall) :
    n ∈ ({5, 7, 8, 9, 10, 716} : Finset ℕ) := by
  simp only [extraSmall, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> decide

private def wits : Array ℕ := #[
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 7, 5, 0, 0, 5, 0, 0,
  11, 0, 7, 17, 0, 7, 5, 0, 13, 5, 0, 0, 5, 0, 0, 11, 0, 7, 17, 0,
  7, 23, 0, 7, 0, 0, 13, 5, 0, 31, 11, 0, 31, 17, 0, 7, 5, 0, 7, 5,
  0, 13, 11, 0, 0, 17, 0, 31, 23, 0, 31, 5, 0, 37, 11, 0, 0, 17, 0, 0,
  23, 0, 7, 53, 0, 7, 0, 0, 13, 5, 0, 73, 5, 0, 31, 11, 0, 31, 17, 0,
  37, 5, 0, 7, 11, 0, 13, 17, 0, 61, 23, 0, 61, 47, 0, 31, 53, 0, 7, 5,
  0, 13, 5, 0, 0, 11, 0, 97, 17, 0, 31, 5, 0, 37, 5, 0, 73, 5, 0, 0,
  11, 0, 7, 17, 0, 7, 23, 0, 13, 41, 0, 73, 41, 0, 31, 41, 0, 31, 47, 0,
  7, 5, 0, 13, 11, 0, 103, 17, 0, 61, 23, 0, 7, 83, 0, 13, 83, 0, 73, 5,
  0, 0, 5, 0, 31, 11, 0, 37, 17, 0, 7, 23, 0, 7, 131, 0, 13, 5, 0, 61,
  11, 0, 31, 17, 0, 31, 23, 0, 37, 101, 0, 193, 107, 0, 151, 41, 0, 61, 47, 0,
  61, 53, 0, 7, 131, 0, 13, 5, 0, 0, 11, 0, 151, 17, 0, 7, 5, 0, 13, 11,
  0, 103, 17, 0, 151, 23, 0, 31, 47, 0, 37, 53, 0, 67, 41, 0, 73, 5, 0, 0,
  11, 0, 61, 17, 0, 67, 23, 0, 73, 0, 0, 103, 191, 0, 0, 41, 0, 7, 47, 0,
  13, 53, 0, 103, 5, 0, 193, 5, 0, 31, 11, 0, 7, 17, 0, 13, 23, 0, 157, 5,
  0, 223
]

private def checkOne (n : ℕ) : Bool :=
  if n == 0 then true
  else
    let p := wits.getD n 0
    if p == 0 then
      (n % 3 == 0) || listedSmall.elem n || extraSmall.elem n
    else
      let q := 2 * n - 6 - p
      (p % 3 == n % 3) && (q % 3 == n % 3) &&
      isPrimeLt625 p && isPrimeLt625 (p + 6) &&
      isPrimeLt625 q && isPrimeLt625 (q + 6) &&
      decide (p + 6 ≤ q) && decide (p + q + 6 = 2 * n)

private def checkAll : ℕ → Bool
  | 0 => true
  | k + 1 => checkOne k && checkAll k

private theorem checkAll_302 : checkAll 302 = true := by
  decide +kernel

private theorem checkOne_of_checkAll {k n : ℕ} (h : checkAll k = true) (hn : n < k) :
    checkOne n = true := by
  induction k with
  | zero => omega
  | succ k ih =>
    simp only [checkAll, Bool.and_eq_true] at h
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ hn) with rfl | hlt
    · exact h.1
    · exact ih h.2 hlt

end OMA.P_oeis_a240697_R1_H2_R1_H1

open OMA.S_oeis_a240697 OMA.P_oeis_a240697_R1_H2_R1_H1 in
theorem OMA.solution : OMA.R_oeis_a240697_R1_H2_R1.H1 := by
  intro n h1 h301 hnlisted hnextra hn3
  have hc : checkOne n = true := checkOne_of_checkAll checkAll_302 (by omega)
  unfold checkOne at hc
  have hn0 : (n == 0) = false := by simp; omega
  rw [hn0] at hc
  simp only [Bool.false_eq_true, ↓reduceIte] at hc
  set p := wits.getD n 0
  by_cases hp0 : p = 0
  · simp only [hp0, beq_self_eq_true, ↓reduceIte, Bool.or_eq_true, beq_iff_eq,
      List.elem_eq_mem, decide_eq_true_eq] at hc
    rcases hc with (h3 | hl) | he
    · exact absurd h3 hn3
    · exact absurd (mem_listed_of_mem_listedSmall hl) hnlisted
    · exact absurd (mem_extra_of_mem_extraSmall he) hnextra
  · have hp0' : (p == 0) = false := beq_false_of_ne hp0
    rw [hp0'] at hc
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq,
      decide_eq_true_eq] at hc
    set q := 2 * n - 6 - p
    rcases hc with ⟨⟨⟨⟨⟨⟨⟨hp3, hq3⟩, hpP⟩, hp6P⟩, hqP⟩, hq6P⟩, hle⟩, hsum⟩
    refine ⟨p, q, hp3, hq3,
      prime_of_isPrimeLt625 hpP (by omega),
      prime_of_isPrimeLt625 hp6P (by omega),
      prime_of_isPrimeLt625 hqP (by omega),
      prime_of_isPrimeLt625 hq6P (by omega),
      hle, hsum⟩
