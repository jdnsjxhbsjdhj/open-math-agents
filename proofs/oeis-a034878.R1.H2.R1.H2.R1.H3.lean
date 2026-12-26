import OMAReductions.R_oeis_a034878_R1_H2_R1_H2_R1
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Algebra.BigOperators.Group.List.Lemmas
import Mathlib.Data.Nat.Multiplicity

namespace A034878Obstruction

abbrev InSequence := OMA.S_oeis_a034878.InA034878
abbrev IsJordanPolya := OMA.S_oeis_a034878.IsJordanPolya

private theorem splitAtPrime {p : ℕ} (hp : p.Prime) (l : List ℕ)
    (hd : p ∣ (l.map Nat.factorial).prod) :
    ∃ m ∈ l, p ≤ m ∧ ∃ rest : List ℕ,
      (l.map Nat.factorial).prod = m.factorial * (rest.map Nat.factorial).prod := by
  induction l with
  | nil => exact (hp.not_dvd_one (by simpa using hd)).elim
  | cons a l ih =>
    rw [List.map_cons, List.prod_cons] at hd
    rcases hp.dvd_mul.mp hd with ha | ht
    · exact ⟨a, by simp, hp.dvd_factorial.mp ha, l, rfl⟩
    · obtain ⟨m, hm, hpm, rest, hrest⟩ := ih ht
      refine ⟨m, List.mem_cons_of_mem _ hm, hpm, a :: rest, ?_⟩
      simp only [List.map_cons, List.prod_cons]
      rw [hrest, Nat.mul_left_comm a.factorial]

private theorem desc_dvd (k : ℕ) {d e : ℕ} (hle : d ≤ e) :
    k.descFactorial d ∣ k.descFactorial e := by
  induction e with
  | zero =>
    rw [show d = 0 by omega]
  | succ e ih =>
    rcases lt_or_eq_of_le hle with hlt | rfl
    · exact (ih (by omega)).trans (by rw [Nat.descFactorial_succ]; exact dvd_mul_left _ _)
    · exact dvd_refl _

private theorem odd_product {l : List ℕ} (h : ¬ 2 ∣ (l.map Nat.factorial).prod) :
    (l.map Nat.factorial).prod = 1 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map_cons,List.prod_cons] at h ⊢
    have ha : a < 2 := by
      by_contra! hge
      exact h (dvd_mul_of_dvd_left (Nat.dvd_factorial (by decide : 0 < 2) hge) _)
    have htail := ih fun hd => h (dvd_mul_of_dvd_right hd _)
    have hunit : a.factorial = 1 := by
      rcases (show a = 0 ∨ a = 1 by omega) with rfl | rfl <;> decide
    rw [hunit,htail,Nat.mul_one]

/-- Every prime divisor of a Jordan–Pólya number forces its factorial to divide it. -/
theorem factorial_dvd_of_prime_dvd {m q : ℕ} (hm : IsJordanPolya m) (hq : q.Prime)
    (hd : q ∣ m) : q.factorial ∣ m := by
  obtain ⟨l,rfl⟩ := hm
  obtain ⟨s,_,hqs,rest,hs⟩ := splitAtPrime hq l hd
  rw [hs]
  exact (Nat.factorial_dvd_factorial hqs).trans (dvd_mul_right _ _)

/-- Cancelling one smaller factorial leaves a short Jordan–Pólya tail. -/
theorem extract_tail {k p : ℕ} (hp : p.Prime) (hpk : p ≤ k)
    (hs : InSequence k) : ∃ d, 0 < d ∧ d ≤ k-p ∧ IsJordanPolya (k.descFactorial d) := by
  obtain ⟨l,hlt,hprod⟩ := hs
  have hd : p ∣ (l.map Nat.factorial).prod := by
    rw [hprod]
    exact Nat.dvd_factorial hp.pos hpk
  obtain ⟨m,hm,hpm,rest,hrest⟩ := splitAtPrime hp l hd
  have hl := hlt m hm
  let d := k-m
  have hdf : d ≤ k := by dsimp [d]; omega
  have hfac := Nat.factorial_mul_descFactorial hdf
  rw [show k-d=m by dsimp [d]; omega] at hfac
  rw [hprod,← hfac] at hrest
  have hrestValue := Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos m) hrest
  exact ⟨d, by dsimp [d]; omega, by dsimp [d]; omega, rest, hrestValue.symm⟩

/-- A factorial divisibility obstruction on each short tail excludes k. -/
theorem exclude_of_tail_tests {k p : ℕ} (hp : p.Prime) (hpk : p ≤ k)
    (tests : ∀ d, 0 < d → d ≤ k-p →
      ∃ q, q.Prime ∧ q ∣ k.descFactorial d ∧ ¬ q.factorial ∣ k.descFactorial d) :
    ¬ InSequence k := by
  intro hs
  obtain ⟨d,hd,hbound,hJP⟩ := extract_tail hp hpk hs
  obtain ⟨q,hq,hdiv,hn⟩ := tests d hd hbound
  exact hn (factorial_dvd_of_prime_dvd hJP hq hdiv)

/-- A short interval after any prime already supplies a necessary divisibility
test for an odd k to have k! decomposable into smaller factorials. -/
theorem prime_tail_condition {k p q : ℕ} (hk : 3 ≤ k) (hodd : ¬ 2 ∣ k)
    (hp : p.Prime) (hpk : p ≤ k) (hq : q.Prime) (hdiv : q ∣ k*(k-1))
    (hs : InSequence k) : q.factorial ∣ k.descFactorial (k-p) := by
  obtain ⟨d,hd,hbound,hJP⟩ := extract_tail hp hpk hs
  have htwo : 2 ≤ d := by
    by_contra! hh
    have hd1 : d=1 := by omega
    obtain ⟨rest,hrest⟩ := hJP
    have hrestValue := hrest.symm
    have he : k=(rest.map Nat.factorial).prod := by simpa [hd1,Nat.descFactorial] using hrestValue
    rw [he] at hodd
    have ht := odd_product hodd
    omega
  have hstart : k*(k-1) = k.descFactorial 2 := by simp [Nat.descFactorial,Nat.mul_comm]
  obtain hqTail := hdiv.trans (hstart ▸ desc_dvd k htwo)
  exact (factorial_dvd_of_prime_dvd hJP hq hqTail).trans (desc_dvd k hbound)

end A034878Obstruction

namespace A034878Obstruction

private theorem numeric_prime_3 : Nat.Prime 3 := by norm_num
private theorem numeric_prime_5 : Nat.Prime 5 := by norm_num
private theorem numeric_prime_7 : Nat.Prime 7 := by norm_num
private theorem numeric_prime_11 : Nat.Prime 11 := by norm_num
private theorem numeric_prime_13 : Nat.Prime 13 := by norm_num
private theorem numeric_prime_17 : Nat.Prime 17 := by norm_num
private theorem numeric_prime_19 : Nat.Prime 19 := by norm_num
private theorem numeric_prime_23 : Nat.Prime 23 := by norm_num
private theorem numeric_prime_29 : Nat.Prime 29 := by norm_num
private theorem numeric_prime_31 : Nat.Prime 31 := by norm_num
private theorem numeric_prime_37 : Nat.Prime 37 := by norm_num
private theorem numeric_prime_41 : Nat.Prime 41 := by norm_num
private theorem numeric_prime_43 : Nat.Prime 43 := by norm_num
private theorem numeric_prime_47 : Nat.Prime 47 := by norm_num
private theorem numeric_prime_53 : Nat.Prime 53 := by norm_num
private theorem numeric_prime_59 : Nat.Prime 59 := by norm_num
private theorem numeric_prime_61 : Nat.Prime 61 := by norm_num
private theorem numeric_prime_67 : Nat.Prime 67 := by norm_num
private theorem numeric_prime_71 : Nat.Prime 71 := by norm_num
private theorem numeric_prime_73 : Nat.Prime 73 := by norm_num
private theorem numeric_prime_30593 : Nat.Prime 30593 := by norm_num
private theorem numeric_prime_31397 : Nat.Prime 31397 := by norm_num
private theorem numeric_prime_35677 : Nat.Prime 35677 := by norm_num
private theorem numeric_prime_83497 : Nat.Prime 83497 := by norm_num
private theorem numeric_prime_162143 : Nat.Prime 162143 := by norm_num
private theorem numeric_prime_165617 : Nat.Prime 165617 := by norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem exclude_30625 : ¬ InSequence 30625 := by
  apply exclude_of_tail_tests (p:=30593) numeric_prime_30593 (by decide)
  intro d hpos hle
  norm_num at hle
  interval_cases d
  · refine ⟨5, numeric_prime_5, by decide +kernel, ?_⟩
    intro h
    have bad : ¬ Nat.factorial 2 ∣ Nat.descFactorial 30625 1 := by decide +kernel
    exact bad ((Nat.factorial_dvd_factorial (by decide : 2 ≤ 5)).trans h)
  · refine ⟨7, numeric_prime_7, by decide +kernel, ?_⟩
    intro h
    have bad : ¬ Nat.factorial 6 ∣ Nat.descFactorial 30625 2 := by decide +kernel
    exact bad ((Nat.factorial_dvd_factorial (by decide : 6 ≤ 7)).trans h)
  · refine ⟨7, numeric_prime_7, by decide +kernel, ?_⟩
    intro h
    have bad : ¬ Nat.factorial 6 ∣ Nat.descFactorial 30625 3 := by decide +kernel
    exact bad ((Nat.factorial_dvd_factorial (by decide : 6 ≤ 7)).trans h)
  · refine ⟨7, numeric_prime_7, by decide +kernel, ?_⟩
    intro h
    have bad : ¬ Nat.factorial 6 ∣ Nat.descFactorial 30625 4 := by decide +kernel
    exact bad ((Nat.factorial_dvd_factorial (by decide : 6 ≤ 7)).trans h)
  · refine ⟨11, numeric_prime_11, by decide +kernel, ?_⟩
    intro h
    have bad : ¬ Nat.factorial 8 ∣ Nat.descFactorial 30625 5 := by decide +kernel
    exact bad ((Nat.factorial_dvd_factorial (by decide : 8 ≤ 11)).trans h)
  · refine ⟨11, numeric_prime_11, by decide +kernel, ?_⟩
    intro h
    have bad : ¬ Nat.factorial 9 ∣ Nat.descFactorial 30625 6 := by decide +kernel
    exact bad ((Nat.factorial_dvd_factorial (by decide : 9 ≤ 11)).trans h)
  · refine ⟨11, numeric_prime_11, by decide +kernel, ?_⟩
    intro h
    have bad : ¬ Nat.factorial 9 ∣ Nat.descFactorial 30625 7 := by decide +kernel
    exact bad ((Nat.factorial_dvd_factorial (by decide : 9 ≤ 11)).trans h)
  · refine ⟨29, numeric_prime_29, by decide +kernel, ?_⟩
    intro h
    have bad : ¬ Nat.factorial 12 ∣ Nat.descFactorial 30625 8 := by decide +kernel
    exact bad ((Nat.factorial_dvd_factorial (by decide : 12 ≤ 29)).trans h)
  · refine ⟨17, numeric_prime_17, by decide +kernel, ?_⟩
    intro h
    have bad : ¬ Nat.factorial 12 ∣ Nat.descFactorial 30625 9 := by decide +kernel
    exact bad ((Nat.factorial_dvd_factorial (by decide : 12 ≤ 17)).trans h)
  · refine ⟨17, numeric_prime_17, by decide +kernel, ?_⟩
    intro h
    have bad : ¬ Nat.factorial 13 ∣ Nat.descFactorial 30625 10 := by decide +kernel
    exact bad ((Nat.factorial_dvd_factorial (by decide : 13 ≤ 17)).trans h)
  · refine ⟨17, numeric_prime_17, by decide +kernel, ?_⟩
    intro h
    have bad : ¬ Nat.factorial 16 ∣ Nat.descFactorial 30625 11 := by decide +kernel
    exact bad ((Nat.factorial_dvd_factorial (by decide : 16 ≤ 17)).trans h)
  · refine ⟨17, numeric_prime_17, by decide +kernel, ?_⟩
    intro h
    have bad : ¬ Nat.factorial 16 ∣ Nat.descFactorial 30625 12 := by decide +kernel
    exact bad ((Nat.factorial_dvd_factorial (by decide : 16 ≤ 17)).trans h)
  · refine ⟨17, numeric_prime_17, by decide +kernel, ?_⟩
    intro h
    have bad : ¬ Nat.factorial 16 ∣ Nat.descFactorial 30625 13 := by decide +kernel
    exact bad ((Nat.factorial_dvd_factorial (by decide : 16 ≤ 17)).trans h)
  · refine ⟨23, numeric_prime_23, by decide +kernel, ?_⟩
    intro h
    have bad : ¬ Nat.factorial 18 ∣ Nat.descFactorial 30625 14 := by decide +kernel
    exact bad ((Nat.factorial_dvd_factorial (by decide : 18 ≤ 23)).trans h)
  · refine ⟨23, numeric_prime_23, by decide +kernel, ?_⟩
    intro h
    have bad : ¬ Nat.factorial 18 ∣ Nat.descFactorial 30625 15 := by decide +kernel
    exact bad ((Nat.factorial_dvd_factorial (by decide : 18 ≤ 23)).trans h)
  · refine ⟨23, numeric_prime_23, by decide +kernel, ?_⟩
    intro h
    have bad : ¬ Nat.factorial 19 ∣ Nat.descFactorial 30625 16 := by decide +kernel
    exact bad ((Nat.factorial_dvd_factorial (by decide : 19 ≤ 23)).trans h)
  · refine ⟨23, numeric_prime_23, by decide +kernel, ?_⟩
    intro h
    have bad : ¬ Nat.factorial 20 ∣ Nat.descFactorial 30625 17 := by decide +kernel
    exact bad ((Nat.factorial_dvd_factorial (by decide : 20 ≤ 23)).trans h)
  · refine ⟨29, numeric_prime_29, by decide +kernel, ?_⟩
    intro h
    have bad : ¬ Nat.factorial 24 ∣ Nat.descFactorial 30625 18 := by decide +kernel
    exact bad ((Nat.factorial_dvd_factorial (by decide : 24 ≤ 29)).trans h)
  · refine ⟨29, numeric_prime_29, by decide +kernel, ?_⟩
    intro h
    have bad : ¬ Nat.factorial 24 ∣ Nat.descFactorial 30625 19 := by decide +kernel
    exact bad ((Nat.factorial_dvd_factorial (by decide : 24 ≤ 29)).trans h)
  · refine ⟨29, numeric_prime_29, by decide +kernel, ?_⟩
    intro h
    have bad : ¬ Nat.factorial 24 ∣ Nat.descFactorial 30625 20 := by decide +kernel
    exact bad ((Nat.factorial_dvd_factorial (by decide : 24 ≤ 29)).trans h)
  · refine ⟨29, numeric_prime_29, by decide +kernel, ?_⟩
    intro h
    have bad : ¬ Nat.factorial 24 ∣ Nat.descFactorial 30625 21 := by decide +kernel
    exact bad ((Nat.factorial_dvd_factorial (by decide : 24 ≤ 29)).trans h)
  · refine ⟨29, numeric_prime_29, by decide +kernel, ?_⟩
    intro h
    have bad : ¬ Nat.factorial 26 ∣ Nat.descFactorial 30625 22 := by decide +kernel
    exact bad ((Nat.factorial_dvd_factorial (by decide : 26 ≤ 29)).trans h)
  · refine ⟨29, numeric_prime_29, by decide +kernel, ?_⟩
    intro h
    have bad : ¬ Nat.factorial 26 ∣ Nat.descFactorial 30625 23 := by decide +kernel
    exact bad ((Nat.factorial_dvd_factorial (by decide : 26 ≤ 29)).trans h)
  · refine ⟨29, numeric_prime_29, by decide +kernel, ?_⟩
    intro h
    have bad : ¬ Nat.factorial 28 ∣ Nat.descFactorial 30625 24 := by decide +kernel
    exact bad ((Nat.factorial_dvd_factorial (by decide : 28 ≤ 29)).trans h)
  · refine ⟨29, numeric_prime_29, by decide +kernel, ?_⟩
    intro h
    have bad : ¬ Nat.factorial 28 ∣ Nat.descFactorial 30625 25 := by decide +kernel
    exact bad ((Nat.factorial_dvd_factorial (by decide : 28 ≤ 29)).trans h)
  · refine ⟨43, numeric_prime_43, by decide +kernel, ?_⟩
    intro h
    have bad : ¬ Nat.factorial 31 ∣ Nat.descFactorial 30625 26 := by decide +kernel
    exact bad ((Nat.factorial_dvd_factorial (by decide : 31 ≤ 43)).trans h)
  · refine ⟨37, numeric_prime_37, by decide +kernel, ?_⟩
    intro h
    have bad : ¬ Nat.factorial 31 ∣ Nat.descFactorial 30625 27 := by decide +kernel
    exact bad ((Nat.factorial_dvd_factorial (by decide : 31 ≤ 37)).trans h)
  · refine ⟨37, numeric_prime_37, by decide +kernel, ?_⟩
    intro h
    have bad : ¬ Nat.factorial 31 ∣ Nat.descFactorial 30625 28 := by decide +kernel
    exact bad ((Nat.factorial_dvd_factorial (by decide : 31 ≤ 37)).trans h)
  · refine ⟨37, numeric_prime_37, by decide +kernel, ?_⟩
    intro h
    have bad : ¬ Nat.factorial 32 ∣ Nat.descFactorial 30625 29 := by decide +kernel
    exact bad ((Nat.factorial_dvd_factorial (by decide : 32 ≤ 37)).trans h)
  · refine ⟨37, numeric_prime_37, by decide +kernel, ?_⟩
    intro h
    have bad : ¬ Nat.factorial 32 ∣ Nat.descFactorial 30625 30 := by decide +kernel
    exact bad ((Nat.factorial_dvd_factorial (by decide : 32 ≤ 37)).trans h)
  · refine ⟨37, numeric_prime_37, by decide +kernel, ?_⟩
    intro h
    have bad : ¬ Nat.factorial 32 ∣ Nat.descFactorial 30625 31 := by decide +kernel
    exact bad ((Nat.factorial_dvd_factorial (by decide : 32 ≤ 37)).trans h)
  · refine ⟨37, numeric_prime_37, by decide +kernel, ?_⟩
    intro h
    have bad : ¬ Nat.factorial 34 ∣ Nat.descFactorial 30625 32 := by decide +kernel
    exact bad ((Nat.factorial_dvd_factorial (by decide : 34 ≤ 37)).trans h)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem exclude_31465 : ¬ InSequence 31465 := by
  apply exclude_of_tail_tests (p:=31397) numeric_prime_31397 (by decide)
  intro d hpos hle
  norm_num at hle
  interval_cases d
  · refine ⟨5, numeric_prime_5, by decide +kernel, ?_⟩
    intro h
    have bad : ¬ Nat.factorial 2 ∣ Nat.descFactorial 31465 1 := by decide +kernel
    exact bad ((Nat.factorial_dvd_factorial (by decide : 2 ≤ 5)).trans h)
  · refine ⟨7, numeric_prime_7, by decide +kernel, ?_⟩
    intro h
    have bad : ¬ Nat.factorial 6 ∣ Nat.descFactorial 31465 2 := by decide +kernel
    exact bad ((Nat.factorial_dvd_factorial (by decide : 6 ≤ 7)).trans h)
  · refine ⟨7, numeric_prime_7, by decide +kernel, ?_⟩
    intro h
    have bad : ¬ Nat.factorial 6 ∣ Nat.descFactorial 31465 3 := by decide +kernel
    exact bad ((Nat.factorial_dvd_factorial (by decide : 6 ≤ 7)).trans h)
  · refine ⟨19, numeric_prime_19, by decide +kernel, ?_⟩
    intro h
    have bad : ¬ Nat.factorial 8 ∣ Nat.descFactorial 31465 4 := by decide +kernel
    exact bad ((Nat.factorial_dvd_factorial (by decide : 8 ≤ 19)).trans h)
  · refine ⟨19, numeric_prime_19, by decide +kernel, ?_⟩
    intro h
    have bad : ¬ Nat.factorial 8 ∣ Nat.descFactorial 31465 5 := by decide +kernel
    exact bad ((Nat.factorial_dvd_factorial (by decide : 8 ≤ 19)).trans h)
  · refine ⟨11, numeric_prime_11, by decide +kernel, ?_⟩
    intro h
    have bad : ¬ Nat.factorial 8 ∣ Nat.descFactorial 31465 6 := by decide +kernel
    exact bad ((Nat.factorial_dvd_factorial (by decide : 8 ≤ 11)).trans h)
  · refine ⟨11, numeric_prime_11, by decide +kernel, ?_⟩
    intro h
    have bad : ¬ Nat.factorial 8 ∣ Nat.descFactorial 31465 7 := by decide +kernel
    exact bad ((Nat.factorial_dvd_factorial (by decide : 8 ≤ 11)).trans h)
  · refine ⟨11, numeric_prime_11, by decide +kernel, ?_⟩
    intro h
    have bad : ¬ Nat.factorial 10 ∣ Nat.descFactorial 31465 8 := by decide +kernel
    exact bad ((Nat.factorial_dvd_factorial (by decide : 10 ≤ 11)).trans h)
  · refine ⟨11, numeric_prime_11, by decide +kernel, ?_⟩
    intro h
    have bad : ¬ Nat.factorial 10 ∣ Nat.descFactorial 31465 9 := by decide +kernel
    exact bad ((Nat.factorial_dvd_factorial (by decide : 10 ≤ 11)).trans h)
  · refine ⟨13, numeric_prime_13, by decide +kernel, ?_⟩
    intro h
    have bad : ¬ Nat.factorial 12 ∣ Nat.descFactorial 31465 10 := by decide +kernel
    exact bad ((Nat.factorial_dvd_factorial (by decide : 12 ≤ 13)).trans h)
  · refine ⟨19, numeric_prime_19, by decide +kernel, ?_⟩
    intro h
    have bad : ¬ Nat.factorial 16 ∣ Nat.descFactorial 31465 11 := by decide +kernel
    exact bad ((Nat.factorial_dvd_factorial (by decide : 16 ≤ 19)).trans h)
  · refine ⟨19, numeric_prime_19, by decide +kernel, ?_⟩
    intro h
    have bad : ¬ Nat.factorial 16 ∣ Nat.descFactorial 31465 12 := by decide +kernel
    exact bad ((Nat.factorial_dvd_factorial (by decide : 16 ≤ 19)).trans h)
  · refine ⟨19, numeric_prime_19, by decide +kernel, ?_⟩
    intro h
    have bad : ¬ Nat.factorial 16 ∣ Nat.descFactorial 31465 13 := by decide +kernel
    exact bad ((Nat.factorial_dvd_factorial (by decide : 16 ≤ 19)).trans h)
  · refine ⟨19, numeric_prime_19, by decide +kernel, ?_⟩
    intro h
    have bad : ¬ Nat.factorial 17 ∣ Nat.descFactorial 31465 14 := by decide +kernel
    exact bad ((Nat.factorial_dvd_factorial (by decide : 17 ≤ 19)).trans h)
  · refine ⟨19, numeric_prime_19, by decide +kernel, ?_⟩
    intro h
    have bad : ¬ Nat.factorial 17 ∣ Nat.descFactorial 31465 15 := by decide +kernel
    exact bad ((Nat.factorial_dvd_factorial (by decide : 17 ≤ 19)).trans h)
  · refine ⟨23, numeric_prime_23, by decide +kernel, ?_⟩
    intro h
    have bad : ¬ Nat.factorial 20 ∣ Nat.descFactorial 31465 16 := by decide +kernel
    exact bad ((Nat.factorial_dvd_factorial (by decide : 20 ≤ 23)).trans h)
  · refine ⟨23, numeric_prime_23, by decide +kernel, ?_⟩
    intro h
    have bad : ¬ Nat.factorial 20 ∣ Nat.descFactorial 31465 17 := by decide +kernel
    exact bad ((Nat.factorial_dvd_factorial (by decide : 20 ≤ 23)).trans h)
  · refine ⟨29, numeric_prime_29, by decide +kernel, ?_⟩
    intro h
    have bad : ¬ Nat.factorial 24 ∣ Nat.descFactorial 31465 18 := by decide +kernel
    exact bad ((Nat.factorial_dvd_factorial (by decide : 24 ≤ 29)).trans h)
  · refine ⟨29, numeric_prime_29, by decide +kernel, ?_⟩
    intro h
    have bad : ¬ Nat.factorial 24 ∣ Nat.descFactorial 31465 19 := by decide +kernel
    exact bad ((Nat.factorial_dvd_factorial (by decide : 24 ≤ 29)).trans h)
  · refine ⟨29, numeric_prime_29, by decide +kernel, ?_⟩
    intro h
    have bad : ¬ Nat.factorial 24 ∣ Nat.descFactorial 31465 20 := by decide +kernel
    exact bad ((Nat.factorial_dvd_factorial (by decide : 24 ≤ 29)).trans h)
  · refine ⟨29, numeric_prime_29, by decide +kernel, ?_⟩
    intro h
    have bad : ¬ Nat.factorial 24 ∣ Nat.descFactorial 31465 21 := by decide +kernel
    exact bad ((Nat.factorial_dvd_factorial (by decide : 24 ≤ 29)).trans h)
  · refine ⟨29, numeric_prime_29, by decide +kernel, ?_⟩
    intro h
    have bad : ¬ Nat.factorial 26 ∣ Nat.descFactorial 31465 22 := by decide +kernel
    exact bad ((Nat.factorial_dvd_factorial (by decide : 26 ≤ 29)).trans h)
  · refine ⟨29, numeric_prime_29, by decide +kernel, ?_⟩
    intro h
    have bad : ¬ Nat.factorial 26 ∣ Nat.descFactorial 31465 23 := by decide +kernel
    exact bad ((Nat.factorial_dvd_factorial (by decide : 26 ≤ 29)).trans h)
  · refine ⟨29, numeric_prime_29, by decide +kernel, ?_⟩
    intro h
    have bad : ¬ Nat.factorial 27 ∣ Nat.descFactorial 31465 24 := by decide +kernel
    exact bad ((Nat.factorial_dvd_factorial (by decide : 27 ≤ 29)).trans h)
  · refine ⟨29, numeric_prime_29, by decide +kernel, ?_⟩
    intro h
    have bad : ¬ Nat.factorial 27 ∣ Nat.descFactorial 31465 25 := by decide +kernel
    exact bad ((Nat.factorial_dvd_factorial (by decide : 27 ≤ 29)).trans h)
  · refine ⟨31, numeric_prime_31, by decide +kernel, ?_⟩
    intro h
    have bad : ¬ Nat.factorial 30 ∣ Nat.descFactorial 31465 26 := by decide +kernel
    exact bad ((Nat.factorial_dvd_factorial (by decide : 30 ≤ 31)).trans h)
  · refine ⟨31, numeric_prime_31, by decide +kernel, ?_⟩
    intro h
    have bad : ¬ Nat.factorial 30 ∣ Nat.descFactorial 31465 27 := by decide +kernel
    exact bad ((Nat.factorial_dvd_factorial (by decide : 30 ≤ 31)).trans h)
  · refine ⟨31, numeric_prime_31, by decide +kernel, ?_⟩
    intro h
    have bad : ¬ Nat.factorial 30 ∣ Nat.descFactorial 31465 28 := by decide +kernel
    exact bad ((Nat.factorial_dvd_factorial (by decide : 30 ≤ 31)).trans h)
  · refine ⟨37, numeric_prime_37, by decide +kernel, ?_⟩
    intro h
    have bad : ¬ Nat.factorial 32 ∣ Nat.descFactorial 31465 29 := by decide +kernel
    exact bad ((Nat.factorial_dvd_factorial (by decide : 32 ≤ 37)).trans h)
  · refine ⟨37, numeric_prime_37, by decide +kernel, ?_⟩
    intro h
    have bad : ¬ Nat.factorial 32 ∣ Nat.descFactorial 31465 30 := by decide +kernel
    exact bad ((Nat.factorial_dvd_factorial (by decide : 32 ≤ 37)).trans h)
  · refine ⟨37, numeric_prime_37, by decide +kernel, ?_⟩
    intro h
    have bad : ¬ Nat.factorial 32 ∣ Nat.descFactorial 31465 31 := by decide +kernel
    exact bad ((Nat.factorial_dvd_factorial (by decide : 32 ≤ 37)).trans h)
  · refine ⟨37, numeric_prime_37, by decide +kernel, ?_⟩
    intro h
    have bad : ¬ Nat.factorial 34 ∣ Nat.descFactorial 31465 32 := by decide +kernel
    exact bad ((Nat.factorial_dvd_factorial (by decide : 34 ≤ 37)).trans h)
  · refine ⟨37, numeric_prime_37, by decide +kernel, ?_⟩
    intro h
    have bad : ¬ Nat.factorial 34 ∣ Nat.descFactorial 31465 33 := by decide +kernel
    exact bad ((Nat.factorial_dvd_factorial (by decide : 34 ≤ 37)).trans h)
  · refine ⟨37, numeric_prime_37, by decide +kernel, ?_⟩
    intro h
    have bad : ¬ Nat.factorial 36 ∣ Nat.descFactorial 31465 34 := by decide +kernel
    exact bad ((Nat.factorial_dvd_factorial (by decide : 36 ≤ 37)).trans h)
  · refine ⟨41, numeric_prime_41, by decide +kernel, ?_⟩
    intro h
    have bad : ¬ Nat.factorial 38 ∣ Nat.descFactorial 31465 35 := by decide +kernel
    exact bad ((Nat.factorial_dvd_factorial (by decide : 38 ≤ 41)).trans h)
  · refine ⟨41, numeric_prime_41, by decide +kernel, ?_⟩
    intro h
    have bad : ¬ Nat.factorial 39 ∣ Nat.descFactorial 31465 36 := by decide +kernel
    exact bad ((Nat.factorial_dvd_factorial (by decide : 39 ≤ 41)).trans h)
  · refine ⟨41, numeric_prime_41, by decide +kernel, ?_⟩
    intro h
    have bad : ¬ Nat.factorial 39 ∣ Nat.descFactorial 31465 37 := by decide +kernel
    exact bad ((Nat.factorial_dvd_factorial (by decide : 39 ≤ 41)).trans h)
  · refine ⟨41, numeric_prime_41, by decide +kernel, ?_⟩
    intro h
    have bad : ¬ Nat.factorial 40 ∣ Nat.descFactorial 31465 38 := by decide +kernel
    exact bad ((Nat.factorial_dvd_factorial (by decide : 40 ≤ 41)).trans h)
  · refine ⟨41, numeric_prime_41, by decide +kernel, ?_⟩
    intro h
    have bad : ¬ Nat.factorial 40 ∣ Nat.descFactorial 31465 39 := by decide +kernel
    exact bad ((Nat.factorial_dvd_factorial (by decide : 40 ≤ 41)).trans h)
  · refine ⟨43, numeric_prime_43, by decide +kernel, ?_⟩
    intro h
    have bad : ¬ Nat.factorial 42 ∣ Nat.descFactorial 31465 40 := by decide +kernel
    exact bad ((Nat.factorial_dvd_factorial (by decide : 42 ≤ 43)).trans h)
  · refine ⟨43, numeric_prime_43, by decide +kernel, ?_⟩
    intro h
    have bad : ¬ Nat.factorial 42 ∣ Nat.descFactorial 31465 41 := by decide +kernel
    exact bad ((Nat.factorial_dvd_factorial (by decide : 42 ≤ 43)).trans h)
  · refine ⟨53, numeric_prime_53, by decide +kernel, ?_⟩
    intro h
    have bad : ¬ Nat.factorial 48 ∣ Nat.descFactorial 31465 42 := by decide +kernel
    exact bad ((Nat.factorial_dvd_factorial (by decide : 48 ≤ 53)).trans h)
  · refine ⟨53, numeric_prime_53, by decide +kernel, ?_⟩
    intro h
    have bad : ¬ Nat.factorial 48 ∣ Nat.descFactorial 31465 43 := by decide +kernel
    exact bad ((Nat.factorial_dvd_factorial (by decide : 48 ≤ 53)).trans h)
  · refine ⟨53, numeric_prime_53, by decide +kernel, ?_⟩
    intro h
    have bad : ¬ Nat.factorial 48 ∣ Nat.descFactorial 31465 44 := by decide +kernel
    exact bad ((Nat.factorial_dvd_factorial (by decide : 48 ≤ 53)).trans h)
  · refine ⟨53, numeric_prime_53, by decide +kernel, ?_⟩
    intro h
    have bad : ¬ Nat.factorial 48 ∣ Nat.descFactorial 31465 45 := by decide +kernel
    exact bad ((Nat.factorial_dvd_factorial (by decide : 48 ≤ 53)).trans h)
  · refine ⟨53, numeric_prime_53, by decide +kernel, ?_⟩
    intro h
    have bad : ¬ Nat.factorial 51 ∣ Nat.descFactorial 31465 46 := by decide +kernel
    exact bad ((Nat.factorial_dvd_factorial (by decide : 51 ≤ 53)).trans h)
  · refine ⟨53, numeric_prime_53, by decide +kernel, ?_⟩
    intro h
    have bad : ¬ Nat.factorial 51 ∣ Nat.descFactorial 31465 47 := by decide +kernel
    exact bad ((Nat.factorial_dvd_factorial (by decide : 51 ≤ 53)).trans h)
  · refine ⟨53, numeric_prime_53, by decide +kernel, ?_⟩
    intro h
    have bad : ¬ Nat.factorial 51 ∣ Nat.descFactorial 31465 48 := by decide +kernel
    exact bad ((Nat.factorial_dvd_factorial (by decide : 51 ≤ 53)).trans h)
  · refine ⟨53, numeric_prime_53, by decide +kernel, ?_⟩
    intro h
    have bad : ¬ Nat.factorial 51 ∣ Nat.descFactorial 31465 49 := by decide +kernel
    exact bad ((Nat.factorial_dvd_factorial (by decide : 51 ≤ 53)).trans h)
  · refine ⟨59, numeric_prime_59, by decide +kernel, ?_⟩
    intro h
    have bad : ¬ Nat.factorial 55 ∣ Nat.descFactorial 31465 50 := by decide +kernel
    exact bad ((Nat.factorial_dvd_factorial (by decide : 55 ≤ 59)).trans h)
  · refine ⟨59, numeric_prime_59, by decide +kernel, ?_⟩
    intro h
    have bad : ¬ Nat.factorial 56 ∣ Nat.descFactorial 31465 51 := by decide +kernel
    exact bad ((Nat.factorial_dvd_factorial (by decide : 56 ≤ 59)).trans h)
  · refine ⟨59, numeric_prime_59, by decide +kernel, ?_⟩
    intro h
    have bad : ¬ Nat.factorial 56 ∣ Nat.descFactorial 31465 52 := by decide +kernel
    exact bad ((Nat.factorial_dvd_factorial (by decide : 56 ≤ 59)).trans h)
  · refine ⟨59, numeric_prime_59, by decide +kernel, ?_⟩
    intro h
    have bad : ¬ Nat.factorial 56 ∣ Nat.descFactorial 31465 53 := by decide +kernel
    exact bad ((Nat.factorial_dvd_factorial (by decide : 56 ≤ 59)).trans h)
  · refine ⟨61, numeric_prime_61, by decide +kernel, ?_⟩
    intro h
    have bad : ¬ Nat.factorial 60 ∣ Nat.descFactorial 31465 54 := by decide +kernel
    exact bad ((Nat.factorial_dvd_factorial (by decide : 60 ≤ 61)).trans h)
  · refine ⟨61, numeric_prime_61, by decide +kernel, ?_⟩
    intro h
    have bad : ¬ Nat.factorial 60 ∣ Nat.descFactorial 31465 55 := by decide +kernel
    exact bad ((Nat.factorial_dvd_factorial (by decide : 60 ≤ 61)).trans h)
  · refine ⟨61, numeric_prime_61, by decide +kernel, ?_⟩
    intro h
    have bad : ¬ Nat.factorial 60 ∣ Nat.descFactorial 31465 56 := by decide +kernel
    exact bad ((Nat.factorial_dvd_factorial (by decide : 60 ≤ 61)).trans h)
  · refine ⟨61, numeric_prime_61, by decide +kernel, ?_⟩
    intro h
    have bad : ¬ Nat.factorial 60 ∣ Nat.descFactorial 31465 57 := by decide +kernel
    exact bad ((Nat.factorial_dvd_factorial (by decide : 60 ≤ 61)).trans h)
  · refine ⟨67, numeric_prime_67, by decide +kernel, ?_⟩
    intro h
    have bad : ¬ Nat.factorial 63 ∣ Nat.descFactorial 31465 58 := by decide +kernel
    exact bad ((Nat.factorial_dvd_factorial (by decide : 63 ≤ 67)).trans h)
  · refine ⟨67, numeric_prime_67, by decide +kernel, ?_⟩
    intro h
    have bad : ¬ Nat.factorial 64 ∣ Nat.descFactorial 31465 59 := by decide +kernel
    exact bad ((Nat.factorial_dvd_factorial (by decide : 64 ≤ 67)).trans h)
  · refine ⟨67, numeric_prime_67, by decide +kernel, ?_⟩
    intro h
    have bad : ¬ Nat.factorial 64 ∣ Nat.descFactorial 31465 60 := by decide +kernel
    exact bad ((Nat.factorial_dvd_factorial (by decide : 64 ≤ 67)).trans h)
  · refine ⟨67, numeric_prime_67, by decide +kernel, ?_⟩
    intro h
    have bad : ¬ Nat.factorial 64 ∣ Nat.descFactorial 31465 61 := by decide +kernel
    exact bad ((Nat.factorial_dvd_factorial (by decide : 64 ≤ 67)).trans h)
  · refine ⟨67, numeric_prime_67, by decide +kernel, ?_⟩
    intro h
    have bad : ¬ Nat.factorial 64 ∣ Nat.descFactorial 31465 62 := by decide +kernel
    exact bad ((Nat.factorial_dvd_factorial (by decide : 64 ≤ 67)).trans h)
  · refine ⟨67, numeric_prime_67, by decide +kernel, ?_⟩
    intro h
    have bad : ¬ Nat.factorial 64 ∣ Nat.descFactorial 31465 63 := by decide +kernel
    exact bad ((Nat.factorial_dvd_factorial (by decide : 64 ≤ 67)).trans h)
  · refine ⟨67, numeric_prime_67, by decide +kernel, ?_⟩
    intro h
    have bad : ¬ Nat.factorial 66 ∣ Nat.descFactorial 31465 64 := by decide +kernel
    exact bad ((Nat.factorial_dvd_factorial (by decide : 66 ≤ 67)).trans h)
  · refine ⟨67, numeric_prime_67, by decide +kernel, ?_⟩
    intro h
    have bad : ¬ Nat.factorial 66 ∣ Nat.descFactorial 31465 65 := by decide +kernel
    exact bad ((Nat.factorial_dvd_factorial (by decide : 66 ≤ 67)).trans h)
  · refine ⟨71, numeric_prime_71, by decide +kernel, ?_⟩
    intro h
    have bad : ¬ Nat.factorial 68 ∣ Nat.descFactorial 31465 66 := by decide +kernel
    exact bad ((Nat.factorial_dvd_factorial (by decide : 68 ≤ 71)).trans h)
  · refine ⟨71, numeric_prime_71, by decide +kernel, ?_⟩
    intro h
    have bad : ¬ Nat.factorial 70 ∣ Nat.descFactorial 31465 67 := by decide +kernel
    exact bad ((Nat.factorial_dvd_factorial (by decide : 70 ≤ 71)).trans h)
  · refine ⟨73, numeric_prime_73, by decide +kernel, ?_⟩
    intro h
    have bad : ¬ Nat.factorial 72 ∣ Nat.descFactorial 31465 68 := by decide +kernel
    exact bad ((Nat.factorial_dvd_factorial (by decide : 72 ≤ 73)).trans h)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem exclude_35721 : ¬ InSequence 35721 := by
  apply exclude_of_tail_tests (p:=35677) numeric_prime_35677 (by decide)
  intro d hpos hle
  norm_num at hle
  interval_cases d
  · refine ⟨3, numeric_prime_3, by decide +kernel, ?_⟩
    intro h
    have bad : ¬ Nat.factorial 2 ∣ Nat.descFactorial 35721 1 := by decide +kernel
    exact bad ((Nat.factorial_dvd_factorial (by decide : 2 ≤ 3)).trans h)
  · refine ⟨7, numeric_prime_7, by decide +kernel, ?_⟩
    intro h
    have bad : ¬ Nat.factorial 6 ∣ Nat.descFactorial 35721 2 := by decide +kernel
    exact bad ((Nat.factorial_dvd_factorial (by decide : 6 ≤ 7)).trans h)
  · refine ⟨7, numeric_prime_7, by decide +kernel, ?_⟩
    intro h
    have bad : ¬ Nat.factorial 6 ∣ Nat.descFactorial 35721 3 := by decide +kernel
    exact bad ((Nat.factorial_dvd_factorial (by decide : 6 ≤ 7)).trans h)
  · refine ⟨19, numeric_prime_19, by decide +kernel, ?_⟩
    intro h
    have bad : ¬ Nat.factorial 8 ∣ Nat.descFactorial 35721 4 := by decide +kernel
    exact bad ((Nat.factorial_dvd_factorial (by decide : 8 ≤ 19)).trans h)
  · refine ⟨11, numeric_prime_11, by decide +kernel, ?_⟩
    intro h
    have bad : ¬ Nat.factorial 8 ∣ Nat.descFactorial 35721 5 := by decide +kernel
    exact bad ((Nat.factorial_dvd_factorial (by decide : 8 ≤ 11)).trans h)
  · refine ⟨11, numeric_prime_11, by decide +kernel, ?_⟩
    intro h
    have bad : ¬ Nat.factorial 8 ∣ Nat.descFactorial 35721 6 := by decide +kernel
    exact bad ((Nat.factorial_dvd_factorial (by decide : 8 ≤ 11)).trans h)
  · refine ⟨11, numeric_prime_11, by decide +kernel, ?_⟩
    intro h
    have bad : ¬ Nat.factorial 8 ∣ Nat.descFactorial 35721 7 := by decide +kernel
    exact bad ((Nat.factorial_dvd_factorial (by decide : 8 ≤ 11)).trans h)
  · refine ⟨11, numeric_prime_11, by decide +kernel, ?_⟩
    intro h
    have bad : ¬ Nat.factorial 10 ∣ Nat.descFactorial 35721 8 := by decide +kernel
    exact bad ((Nat.factorial_dvd_factorial (by decide : 10 ≤ 11)).trans h)
  · refine ⟨11, numeric_prime_11, by decide +kernel, ?_⟩
    intro h
    have bad : ¬ Nat.factorial 10 ∣ Nat.descFactorial 35721 9 := by decide +kernel
    exact bad ((Nat.factorial_dvd_factorial (by decide : 10 ≤ 11)).trans h)
  · refine ⟨17, numeric_prime_17, by decide +kernel, ?_⟩
    intro h
    have bad : ¬ Nat.factorial 13 ∣ Nat.descFactorial 35721 10 := by decide +kernel
    exact bad ((Nat.factorial_dvd_factorial (by decide : 13 ≤ 17)).trans h)
  · refine ⟨17, numeric_prime_17, by decide +kernel, ?_⟩
    intro h
    have bad : ¬ Nat.factorial 15 ∣ Nat.descFactorial 35721 11 := by decide +kernel
    exact bad ((Nat.factorial_dvd_factorial (by decide : 15 ≤ 17)).trans h)
  · refine ⟨19, numeric_prime_19, by decide +kernel, ?_⟩
    intro h
    have bad : ¬ Nat.factorial 18 ∣ Nat.descFactorial 35721 12 := by decide +kernel
    exact bad ((Nat.factorial_dvd_factorial (by decide : 18 ≤ 19)).trans h)
  · refine ⟨19, numeric_prime_19, by decide +kernel, ?_⟩
    intro h
    have bad : ¬ Nat.factorial 18 ∣ Nat.descFactorial 35721 13 := by decide +kernel
    exact bad ((Nat.factorial_dvd_factorial (by decide : 18 ≤ 19)).trans h)
  · refine ⟨23, numeric_prime_23, by decide +kernel, ?_⟩
    intro h
    have bad : ¬ Nat.factorial 20 ∣ Nat.descFactorial 35721 14 := by decide +kernel
    exact bad ((Nat.factorial_dvd_factorial (by decide : 20 ≤ 23)).trans h)
  · refine ⟨23, numeric_prime_23, by decide +kernel, ?_⟩
    intro h
    have bad : ¬ Nat.factorial 20 ∣ Nat.descFactorial 35721 15 := by decide +kernel
    exact bad ((Nat.factorial_dvd_factorial (by decide : 20 ≤ 23)).trans h)
  · refine ⟨23, numeric_prime_23, by decide +kernel, ?_⟩
    intro h
    have bad : ¬ Nat.factorial 20 ∣ Nat.descFactorial 35721 16 := by decide +kernel
    exact bad ((Nat.factorial_dvd_factorial (by decide : 20 ≤ 23)).trans h)
  · refine ⟨23, numeric_prime_23, by decide +kernel, ?_⟩
    intro h
    have bad : ¬ Nat.factorial 22 ∣ Nat.descFactorial 35721 17 := by decide +kernel
    exact bad ((Nat.factorial_dvd_factorial (by decide : 22 ≤ 23)).trans h)
  · refine ⟨31, numeric_prime_31, by decide +kernel, ?_⟩
    intro h
    have bad : ¬ Nat.factorial 24 ∣ Nat.descFactorial 35721 18 := by decide +kernel
    exact bad ((Nat.factorial_dvd_factorial (by decide : 24 ≤ 31)).trans h)
  · refine ⟨31, numeric_prime_31, by decide +kernel, ?_⟩
    intro h
    have bad : ¬ Nat.factorial 24 ∣ Nat.descFactorial 35721 19 := by decide +kernel
    exact bad ((Nat.factorial_dvd_factorial (by decide : 24 ≤ 31)).trans h)
  · refine ⟨31, numeric_prime_31, by decide +kernel, ?_⟩
    intro h
    have bad : ¬ Nat.factorial 25 ∣ Nat.descFactorial 35721 20 := by decide +kernel
    exact bad ((Nat.factorial_dvd_factorial (by decide : 25 ≤ 31)).trans h)
  · refine ⟨31, numeric_prime_31, by decide +kernel, ?_⟩
    intro h
    have bad : ¬ Nat.factorial 25 ∣ Nat.descFactorial 35721 21 := by decide +kernel
    exact bad ((Nat.factorial_dvd_factorial (by decide : 25 ≤ 31)).trans h)
  · refine ⟨31, numeric_prime_31, by decide +kernel, ?_⟩
    intro h
    have bad : ¬ Nat.factorial 26 ∣ Nat.descFactorial 35721 22 := by decide +kernel
    exact bad ((Nat.factorial_dvd_factorial (by decide : 26 ≤ 31)).trans h)
  · refine ⟨29, numeric_prime_29, by decide +kernel, ?_⟩
    intro h
    have bad : ¬ Nat.factorial 26 ∣ Nat.descFactorial 35721 23 := by decide +kernel
    exact bad ((Nat.factorial_dvd_factorial (by decide : 26 ≤ 29)).trans h)
  · refine ⟨31, numeric_prime_31, by decide +kernel, ?_⟩
    intro h
    have bad : ¬ Nat.factorial 30 ∣ Nat.descFactorial 35721 24 := by decide +kernel
    exact bad ((Nat.factorial_dvd_factorial (by decide : 30 ≤ 31)).trans h)
  · refine ⟨31, numeric_prime_31, by decide +kernel, ?_⟩
    intro h
    have bad : ¬ Nat.factorial 30 ∣ Nat.descFactorial 35721 25 := by decide +kernel
    exact bad ((Nat.factorial_dvd_factorial (by decide : 30 ≤ 31)).trans h)
  · refine ⟨31, numeric_prime_31, by decide +kernel, ?_⟩
    intro h
    have bad : ¬ Nat.factorial 30 ∣ Nat.descFactorial 35721 26 := by decide +kernel
    exact bad ((Nat.factorial_dvd_factorial (by decide : 30 ≤ 31)).trans h)
  · refine ⟨37, numeric_prime_37, by decide +kernel, ?_⟩
    intro h
    have bad : ¬ Nat.factorial 32 ∣ Nat.descFactorial 35721 27 := by decide +kernel
    exact bad ((Nat.factorial_dvd_factorial (by decide : 32 ≤ 37)).trans h)
  · refine ⟨37, numeric_prime_37, by decide +kernel, ?_⟩
    intro h
    have bad : ¬ Nat.factorial 32 ∣ Nat.descFactorial 35721 28 := by decide +kernel
    exact bad ((Nat.factorial_dvd_factorial (by decide : 32 ≤ 37)).trans h)
  · refine ⟨37, numeric_prime_37, by decide +kernel, ?_⟩
    intro h
    have bad : ¬ Nat.factorial 32 ∣ Nat.descFactorial 35721 29 := by decide +kernel
    exact bad ((Nat.factorial_dvd_factorial (by decide : 32 ≤ 37)).trans h)
  · refine ⟨37, numeric_prime_37, by decide +kernel, ?_⟩
    intro h
    have bad : ¬ Nat.factorial 35 ∣ Nat.descFactorial 35721 30 := by decide +kernel
    exact bad ((Nat.factorial_dvd_factorial (by decide : 35 ≤ 37)).trans h)
  · refine ⟨37, numeric_prime_37, by decide +kernel, ?_⟩
    intro h
    have bad : ¬ Nat.factorial 35 ∣ Nat.descFactorial 35721 31 := by decide +kernel
    exact bad ((Nat.factorial_dvd_factorial (by decide : 35 ≤ 37)).trans h)
  · refine ⟨37, numeric_prime_37, by decide +kernel, ?_⟩
    intro h
    have bad : ¬ Nat.factorial 36 ∣ Nat.descFactorial 35721 32 := by decide +kernel
    exact bad ((Nat.factorial_dvd_factorial (by decide : 36 ≤ 37)).trans h)
  · refine ⟨37, numeric_prime_37, by decide +kernel, ?_⟩
    intro h
    have bad : ¬ Nat.factorial 36 ∣ Nat.descFactorial 35721 33 := by decide +kernel
    exact bad ((Nat.factorial_dvd_factorial (by decide : 36 ≤ 37)).trans h)
  · refine ⟨41, numeric_prime_41, by decide +kernel, ?_⟩
    intro h
    have bad : ¬ Nat.factorial 39 ∣ Nat.descFactorial 35721 34 := by decide +kernel
    exact bad ((Nat.factorial_dvd_factorial (by decide : 39 ≤ 41)).trans h)
  · refine ⟨41, numeric_prime_41, by decide +kernel, ?_⟩
    intro h
    have bad : ¬ Nat.factorial 39 ∣ Nat.descFactorial 35721 35 := by decide +kernel
    exact bad ((Nat.factorial_dvd_factorial (by decide : 39 ≤ 41)).trans h)
  · refine ⟨41, numeric_prime_41, by decide +kernel, ?_⟩
    intro h
    have bad : ¬ Nat.factorial 39 ∣ Nat.descFactorial 35721 36 := by decide +kernel
    exact bad ((Nat.factorial_dvd_factorial (by decide : 39 ≤ 41)).trans h)
  · refine ⟨41, numeric_prime_41, by decide +kernel, ?_⟩
    intro h
    have bad : ¬ Nat.factorial 40 ∣ Nat.descFactorial 35721 37 := by decide +kernel
    exact bad ((Nat.factorial_dvd_factorial (by decide : 40 ≤ 41)).trans h)
  · refine ⟨47, numeric_prime_47, by decide +kernel, ?_⟩
    intro h
    have bad : ¬ Nat.factorial 44 ∣ Nat.descFactorial 35721 38 := by decide +kernel
    exact bad ((Nat.factorial_dvd_factorial (by decide : 44 ≤ 47)).trans h)
  · refine ⟨47, numeric_prime_47, by decide +kernel, ?_⟩
    intro h
    have bad : ¬ Nat.factorial 44 ∣ Nat.descFactorial 35721 39 := by decide +kernel
    exact bad ((Nat.factorial_dvd_factorial (by decide : 44 ≤ 47)).trans h)
  · refine ⟨47, numeric_prime_47, by decide +kernel, ?_⟩
    intro h
    have bad : ¬ Nat.factorial 44 ∣ Nat.descFactorial 35721 40 := by decide +kernel
    exact bad ((Nat.factorial_dvd_factorial (by decide : 44 ≤ 47)).trans h)
  · refine ⟨47, numeric_prime_47, by decide +kernel, ?_⟩
    intro h
    have bad : ¬ Nat.factorial 44 ∣ Nat.descFactorial 35721 41 := by decide +kernel
    exact bad ((Nat.factorial_dvd_factorial (by decide : 44 ≤ 47)).trans h)
  · refine ⟨59, numeric_prime_59, by decide +kernel, ?_⟩
    intro h
    have bad : ¬ Nat.factorial 48 ∣ Nat.descFactorial 35721 42 := by decide +kernel
    exact bad ((Nat.factorial_dvd_factorial (by decide : 48 ≤ 59)).trans h)
  · refine ⟨59, numeric_prime_59, by decide +kernel, ?_⟩
    intro h
    have bad : ¬ Nat.factorial 48 ∣ Nat.descFactorial 35721 43 := by decide +kernel
    exact bad ((Nat.factorial_dvd_factorial (by decide : 48 ≤ 59)).trans h)
  · refine ⟨59, numeric_prime_59, by decide +kernel, ?_⟩
    intro h
    have bad : ¬ Nat.factorial 50 ∣ Nat.descFactorial 35721 44 := by decide +kernel
    exact bad ((Nat.factorial_dvd_factorial (by decide : 50 ≤ 59)).trans h)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem exclude_83521 : ¬ InSequence 83521 := by
  apply exclude_of_tail_tests (p:=83497) numeric_prime_83497 (by decide)
  intro d hpos hle
  norm_num at hle
  interval_cases d
  · refine ⟨17, numeric_prime_17, by decide +kernel, ?_⟩
    intro h
    have bad : ¬ Nat.factorial 2 ∣ Nat.descFactorial 83521 1 := by decide +kernel
    exact bad ((Nat.factorial_dvd_factorial (by decide : 2 ≤ 17)).trans h)
  · refine ⟨17, numeric_prime_17, by decide +kernel, ?_⟩
    intro h
    have bad : ¬ Nat.factorial 7 ∣ Nat.descFactorial 83521 2 := by decide +kernel
    exact bad ((Nat.factorial_dvd_factorial (by decide : 7 ≤ 17)).trans h)
  · refine ⟨17, numeric_prime_17, by decide +kernel, ?_⟩
    intro h
    have bad : ¬ Nat.factorial 7 ∣ Nat.descFactorial 83521 3 := by decide +kernel
    exact bad ((Nat.factorial_dvd_factorial (by decide : 7 ≤ 17)).trans h)
  · refine ⟨17, numeric_prime_17, by decide +kernel, ?_⟩
    intro h
    have bad : ¬ Nat.factorial 7 ∣ Nat.descFactorial 83521 4 := by decide +kernel
    exact bad ((Nat.factorial_dvd_factorial (by decide : 7 ≤ 17)).trans h)
  · refine ⟨17, numeric_prime_17, by decide +kernel, ?_⟩
    intro h
    have bad : ¬ Nat.factorial 9 ∣ Nat.descFactorial 83521 5 := by decide +kernel
    exact bad ((Nat.factorial_dvd_factorial (by decide : 9 ≤ 17)).trans h)
  · refine ⟨17, numeric_prime_17, by decide +kernel, ?_⟩
    intro h
    have bad : ¬ Nat.factorial 9 ∣ Nat.descFactorial 83521 6 := by decide +kernel
    exact bad ((Nat.factorial_dvd_factorial (by decide : 9 ≤ 17)).trans h)
  · refine ⟨17, numeric_prime_17, by decide +kernel, ?_⟩
    intro h
    have bad : ¬ Nat.factorial 9 ∣ Nat.descFactorial 83521 7 := by decide +kernel
    exact bad ((Nat.factorial_dvd_factorial (by decide : 9 ≤ 17)).trans h)
  · refine ⟨17, numeric_prime_17, by decide +kernel, ?_⟩
    intro h
    have bad : ¬ Nat.factorial 11 ∣ Nat.descFactorial 83521 8 := by decide +kernel
    exact bad ((Nat.factorial_dvd_factorial (by decide : 11 ≤ 17)).trans h)
  · refine ⟨17, numeric_prime_17, by decide +kernel, ?_⟩
    intro h
    have bad : ¬ Nat.factorial 11 ∣ Nat.descFactorial 83521 9 := by decide +kernel
    exact bad ((Nat.factorial_dvd_factorial (by decide : 11 ≤ 17)).trans h)
  · refine ⟨13, numeric_prime_13, by decide +kernel, ?_⟩
    intro h
    have bad : ¬ Nat.factorial 12 ∣ Nat.descFactorial 83521 10 := by decide +kernel
    exact bad ((Nat.factorial_dvd_factorial (by decide : 12 ≤ 13)).trans h)
  · refine ⟨17, numeric_prime_17, by decide +kernel, ?_⟩
    intro h
    have bad : ¬ Nat.factorial 14 ∣ Nat.descFactorial 83521 11 := by decide +kernel
    exact bad ((Nat.factorial_dvd_factorial (by decide : 14 ≤ 17)).trans h)
  · refine ⟨17, numeric_prime_17, by decide +kernel, ?_⟩
    intro h
    have bad : ¬ Nat.factorial 16 ∣ Nat.descFactorial 83521 12 := by decide +kernel
    exact bad ((Nat.factorial_dvd_factorial (by decide : 16 ≤ 17)).trans h)
  · refine ⟨17, numeric_prime_17, by decide +kernel, ?_⟩
    intro h
    have bad : ¬ Nat.factorial 16 ∣ Nat.descFactorial 83521 13 := by decide +kernel
    exact bad ((Nat.factorial_dvd_factorial (by decide : 16 ≤ 17)).trans h)
  · refine ⟨23, numeric_prime_23, by decide +kernel, ?_⟩
    intro h
    have bad : ¬ Nat.factorial 19 ∣ Nat.descFactorial 83521 14 := by decide +kernel
    exact bad ((Nat.factorial_dvd_factorial (by decide : 19 ≤ 23)).trans h)
  · refine ⟨23, numeric_prime_23, by decide +kernel, ?_⟩
    intro h
    have bad : ¬ Nat.factorial 19 ∣ Nat.descFactorial 83521 15 := by decide +kernel
    exact bad ((Nat.factorial_dvd_factorial (by decide : 19 ≤ 23)).trans h)
  · refine ⟨23, numeric_prime_23, by decide +kernel, ?_⟩
    intro h
    have bad : ¬ Nat.factorial 19 ∣ Nat.descFactorial 83521 16 := by decide +kernel
    exact bad ((Nat.factorial_dvd_factorial (by decide : 19 ≤ 23)).trans h)
  · refine ⟨23, numeric_prime_23, by decide +kernel, ?_⟩
    intro h
    have bad : ¬ Nat.factorial 20 ∣ Nat.descFactorial 83521 17 := by decide +kernel
    exact bad ((Nat.factorial_dvd_factorial (by decide : 20 ≤ 23)).trans h)
  · refine ⟨23, numeric_prime_23, by decide +kernel, ?_⟩
    intro h
    have bad : ¬ Nat.factorial 21 ∣ Nat.descFactorial 83521 18 := by decide +kernel
    exact bad ((Nat.factorial_dvd_factorial (by decide : 21 ≤ 23)).trans h)
  · refine ⟨23, numeric_prime_23, by decide +kernel, ?_⟩
    intro h
    have bad : ¬ Nat.factorial 22 ∣ Nat.descFactorial 83521 19 := by decide +kernel
    exact bad ((Nat.factorial_dvd_factorial (by decide : 22 ≤ 23)).trans h)
  · refine ⟨23, numeric_prime_23, by decide +kernel, ?_⟩
    intro h
    have bad : ¬ Nat.factorial 22 ∣ Nat.descFactorial 83521 20 := by decide +kernel
    exact bad ((Nat.factorial_dvd_factorial (by decide : 22 ≤ 23)).trans h)
  · refine ⟨29, numeric_prime_29, by decide +kernel, ?_⟩
    intro h
    have bad : ¬ Nat.factorial 25 ∣ Nat.descFactorial 83521 21 := by decide +kernel
    exact bad ((Nat.factorial_dvd_factorial (by decide : 25 ≤ 29)).trans h)
  · refine ⟨29, numeric_prime_29, by decide +kernel, ?_⟩
    intro h
    have bad : ¬ Nat.factorial 26 ∣ Nat.descFactorial 83521 22 := by decide +kernel
    exact bad ((Nat.factorial_dvd_factorial (by decide : 26 ≤ 29)).trans h)
  · refine ⟨29, numeric_prime_29, by decide +kernel, ?_⟩
    intro h
    have bad : ¬ Nat.factorial 28 ∣ Nat.descFactorial 83521 23 := by decide +kernel
    exact bad ((Nat.factorial_dvd_factorial (by decide : 28 ≤ 29)).trans h)
  · refine ⟨29, numeric_prime_29, by decide +kernel, ?_⟩
    intro h
    have bad : ¬ Nat.factorial 28 ∣ Nat.descFactorial 83521 24 := by decide +kernel
    exact bad ((Nat.factorial_dvd_factorial (by decide : 28 ≤ 29)).trans h)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem exclude_162197 : ¬ InSequence 162197 := by
  apply exclude_of_tail_tests (p:=162143) numeric_prime_162143 (by decide)
  intro d hpos hle
  norm_num at hle
  interval_cases d
  · refine ⟨7, numeric_prime_7, by decide +kernel, ?_⟩
    intro h
    have bad : ¬ Nat.factorial 2 ∣ Nat.descFactorial 162197 1 := by decide +kernel
    exact bad ((Nat.factorial_dvd_factorial (by decide : 2 ≤ 7)).trans h)
  · refine ⟨7, numeric_prime_7, by decide +kernel, ?_⟩
    intro h
    have bad : ¬ Nat.factorial 3 ∣ Nat.descFactorial 162197 2 := by decide +kernel
    exact bad ((Nat.factorial_dvd_factorial (by decide : 3 ≤ 7)).trans h)
  · refine ⟨5, numeric_prime_5, by decide +kernel, ?_⟩
    intro h
    have bad : ¬ Nat.factorial 4 ∣ Nat.descFactorial 162197 3 := by decide +kernel
    exact bad ((Nat.factorial_dvd_factorial (by decide : 4 ≤ 5)).trans h)
  · refine ⟨7, numeric_prime_7, by decide +kernel, ?_⟩
    intro h
    have bad : ¬ Nat.factorial 6 ∣ Nat.descFactorial 162197 4 := by decide +kernel
    exact bad ((Nat.factorial_dvd_factorial (by decide : 6 ≤ 7)).trans h)
  · refine ⟨7, numeric_prime_7, by decide +kernel, ?_⟩
    intro h
    have bad : ¬ Nat.factorial 6 ∣ Nat.descFactorial 162197 5 := by decide +kernel
    exact bad ((Nat.factorial_dvd_factorial (by decide : 6 ≤ 7)).trans h)
  · refine ⟨11, numeric_prime_11, by decide +kernel, ?_⟩
    intro h
    have bad : ¬ Nat.factorial 9 ∣ Nat.descFactorial 162197 6 := by decide +kernel
    exact bad ((Nat.factorial_dvd_factorial (by decide : 9 ≤ 11)).trans h)
  · refine ⟨11, numeric_prime_11, by decide +kernel, ?_⟩
    intro h
    have bad : ¬ Nat.factorial 9 ∣ Nat.descFactorial 162197 7 := by decide +kernel
    exact bad ((Nat.factorial_dvd_factorial (by decide : 9 ≤ 11)).trans h)
  · refine ⟨11, numeric_prime_11, by decide +kernel, ?_⟩
    intro h
    have bad : ¬ Nat.factorial 9 ∣ Nat.descFactorial 162197 8 := by decide +kernel
    exact bad ((Nat.factorial_dvd_factorial (by decide : 9 ≤ 11)).trans h)
  · refine ⟨17, numeric_prime_17, by decide +kernel, ?_⟩
    intro h
    have bad : ¬ Nat.factorial 12 ∣ Nat.descFactorial 162197 9 := by decide +kernel
    exact bad ((Nat.factorial_dvd_factorial (by decide : 12 ≤ 17)).trans h)
  · refine ⟨17, numeric_prime_17, by decide +kernel, ?_⟩
    intro h
    have bad : ¬ Nat.factorial 14 ∣ Nat.descFactorial 162197 10 := by decide +kernel
    exact bad ((Nat.factorial_dvd_factorial (by decide : 14 ≤ 17)).trans h)
  · refine ⟨17, numeric_prime_17, by decide +kernel, ?_⟩
    intro h
    have bad : ¬ Nat.factorial 14 ∣ Nat.descFactorial 162197 11 := by decide +kernel
    exact bad ((Nat.factorial_dvd_factorial (by decide : 14 ≤ 17)).trans h)
  · refine ⟨17, numeric_prime_17, by decide +kernel, ?_⟩
    intro h
    have bad : ¬ Nat.factorial 15 ∣ Nat.descFactorial 162197 12 := by decide +kernel
    exact bad ((Nat.factorial_dvd_factorial (by decide : 15 ≤ 17)).trans h)
  · refine ⟨17, numeric_prime_17, by decide +kernel, ?_⟩
    intro h
    have bad : ¬ Nat.factorial 16 ∣ Nat.descFactorial 162197 13 := by decide +kernel
    exact bad ((Nat.factorial_dvd_factorial (by decide : 16 ≤ 17)).trans h)
  · refine ⟨17, numeric_prime_17, by decide +kernel, ?_⟩
    intro h
    have bad : ¬ Nat.factorial 16 ∣ Nat.descFactorial 162197 14 := by decide +kernel
    exact bad ((Nat.factorial_dvd_factorial (by decide : 16 ≤ 17)).trans h)
  · refine ⟨17, numeric_prime_17, by decide +kernel, ?_⟩
    intro h
    have bad : ¬ Nat.factorial 16 ∣ Nat.descFactorial 162197 15 := by decide +kernel
    exact bad ((Nat.factorial_dvd_factorial (by decide : 16 ≤ 17)).trans h)
  · refine ⟨19, numeric_prime_19, by decide +kernel, ?_⟩
    intro h
    have bad : ¬ Nat.factorial 18 ∣ Nat.descFactorial 162197 16 := by decide +kernel
    exact bad ((Nat.factorial_dvd_factorial (by decide : 18 ≤ 19)).trans h)
  · refine ⟨19, numeric_prime_19, by decide +kernel, ?_⟩
    intro h
    have bad : ¬ Nat.factorial 18 ∣ Nat.descFactorial 162197 17 := by decide +kernel
    exact bad ((Nat.factorial_dvd_factorial (by decide : 18 ≤ 19)).trans h)
  · refine ⟨23, numeric_prime_23, by decide +kernel, ?_⟩
    intro h
    have bad : ¬ Nat.factorial 20 ∣ Nat.descFactorial 162197 18 := by decide +kernel
    exact bad ((Nat.factorial_dvd_factorial (by decide : 20 ≤ 23)).trans h)
  · refine ⟨23, numeric_prime_23, by decide +kernel, ?_⟩
    intro h
    have bad : ¬ Nat.factorial 20 ∣ Nat.descFactorial 162197 19 := by decide +kernel
    exact bad ((Nat.factorial_dvd_factorial (by decide : 20 ≤ 23)).trans h)
  · refine ⟨23, numeric_prime_23, by decide +kernel, ?_⟩
    intro h
    have bad : ¬ Nat.factorial 22 ∣ Nat.descFactorial 162197 20 := by decide +kernel
    exact bad ((Nat.factorial_dvd_factorial (by decide : 22 ≤ 23)).trans h)
  · refine ⟨23, numeric_prime_23, by decide +kernel, ?_⟩
    intro h
    have bad : ¬ Nat.factorial 22 ∣ Nat.descFactorial 162197 21 := by decide +kernel
    exact bad ((Nat.factorial_dvd_factorial (by decide : 22 ≤ 23)).trans h)
  · refine ⟨29, numeric_prime_29, by decide +kernel, ?_⟩
    intro h
    have bad : ¬ Nat.factorial 25 ∣ Nat.descFactorial 162197 22 := by decide +kernel
    exact bad ((Nat.factorial_dvd_factorial (by decide : 25 ≤ 29)).trans h)
  · refine ⟨29, numeric_prime_29, by decide +kernel, ?_⟩
    intro h
    have bad : ¬ Nat.factorial 27 ∣ Nat.descFactorial 162197 23 := by decide +kernel
    exact bad ((Nat.factorial_dvd_factorial (by decide : 27 ≤ 29)).trans h)
  · refine ⟨29, numeric_prime_29, by decide +kernel, ?_⟩
    intro h
    have bad : ¬ Nat.factorial 27 ∣ Nat.descFactorial 162197 24 := by decide +kernel
    exact bad ((Nat.factorial_dvd_factorial (by decide : 27 ≤ 29)).trans h)
  · refine ⟨29, numeric_prime_29, by decide +kernel, ?_⟩
    intro h
    have bad : ¬ Nat.factorial 27 ∣ Nat.descFactorial 162197 25 := by decide +kernel
    exact bad ((Nat.factorial_dvd_factorial (by decide : 27 ≤ 29)).trans h)
  · refine ⟨29, numeric_prime_29, by decide +kernel, ?_⟩
    intro h
    have bad : ¬ Nat.factorial 27 ∣ Nat.descFactorial 162197 26 := by decide +kernel
    exact bad ((Nat.factorial_dvd_factorial (by decide : 27 ≤ 29)).trans h)
  · refine ⟨31, numeric_prime_31, by decide +kernel, ?_⟩
    intro h
    have bad : ¬ Nat.factorial 30 ∣ Nat.descFactorial 162197 27 := by decide +kernel
    exact bad ((Nat.factorial_dvd_factorial (by decide : 30 ≤ 31)).trans h)
  · refine ⟨31, numeric_prime_31, by decide +kernel, ?_⟩
    intro h
    have bad : ¬ Nat.factorial 30 ∣ Nat.descFactorial 162197 28 := by decide +kernel
    exact bad ((Nat.factorial_dvd_factorial (by decide : 30 ≤ 31)).trans h)
  · refine ⟨31, numeric_prime_31, by decide +kernel, ?_⟩
    intro h
    have bad : ¬ Nat.factorial 30 ∣ Nat.descFactorial 162197 29 := by decide +kernel
    exact bad ((Nat.factorial_dvd_factorial (by decide : 30 ≤ 31)).trans h)
  · refine ⟨37, numeric_prime_37, by decide +kernel, ?_⟩
    intro h
    have bad : ¬ Nat.factorial 33 ∣ Nat.descFactorial 162197 30 := by decide +kernel
    exact bad ((Nat.factorial_dvd_factorial (by decide : 33 ≤ 37)).trans h)
  · refine ⟨37, numeric_prime_37, by decide +kernel, ?_⟩
    intro h
    have bad : ¬ Nat.factorial 33 ∣ Nat.descFactorial 162197 31 := by decide +kernel
    exact bad ((Nat.factorial_dvd_factorial (by decide : 33 ≤ 37)).trans h)
  · refine ⟨37, numeric_prime_37, by decide +kernel, ?_⟩
    intro h
    have bad : ¬ Nat.factorial 33 ∣ Nat.descFactorial 162197 32 := by decide +kernel
    exact bad ((Nat.factorial_dvd_factorial (by decide : 33 ≤ 37)).trans h)
  · refine ⟨37, numeric_prime_37, by decide +kernel, ?_⟩
    intro h
    have bad : ¬ Nat.factorial 36 ∣ Nat.descFactorial 162197 33 := by decide +kernel
    exact bad ((Nat.factorial_dvd_factorial (by decide : 36 ≤ 37)).trans h)
  · refine ⟨37, numeric_prime_37, by decide +kernel, ?_⟩
    intro h
    have bad : ¬ Nat.factorial 36 ∣ Nat.descFactorial 162197 34 := by decide +kernel
    exact bad ((Nat.factorial_dvd_factorial (by decide : 36 ≤ 37)).trans h)
  · refine ⟨37, numeric_prime_37, by decide +kernel, ?_⟩
    intro h
    have bad : ¬ Nat.factorial 36 ∣ Nat.descFactorial 162197 35 := by decide +kernel
    exact bad ((Nat.factorial_dvd_factorial (by decide : 36 ≤ 37)).trans h)
  · refine ⟨41, numeric_prime_41, by decide +kernel, ?_⟩
    intro h
    have bad : ¬ Nat.factorial 40 ∣ Nat.descFactorial 162197 36 := by decide +kernel
    exact bad ((Nat.factorial_dvd_factorial (by decide : 40 ≤ 41)).trans h)
  · refine ⟨41, numeric_prime_41, by decide +kernel, ?_⟩
    intro h
    have bad : ¬ Nat.factorial 40 ∣ Nat.descFactorial 162197 37 := by decide +kernel
    exact bad ((Nat.factorial_dvd_factorial (by decide : 40 ≤ 41)).trans h)
  · refine ⟨47, numeric_prime_47, by decide +kernel, ?_⟩
    intro h
    have bad : ¬ Nat.factorial 44 ∣ Nat.descFactorial 162197 38 := by decide +kernel
    exact bad ((Nat.factorial_dvd_factorial (by decide : 44 ≤ 47)).trans h)
  · refine ⟨47, numeric_prime_47, by decide +kernel, ?_⟩
    intro h
    have bad : ¬ Nat.factorial 44 ∣ Nat.descFactorial 162197 39 := by decide +kernel
    exact bad ((Nat.factorial_dvd_factorial (by decide : 44 ≤ 47)).trans h)
  · refine ⟨47, numeric_prime_47, by decide +kernel, ?_⟩
    intro h
    have bad : ¬ Nat.factorial 45 ∣ Nat.descFactorial 162197 40 := by decide +kernel
    exact bad ((Nat.factorial_dvd_factorial (by decide : 45 ≤ 47)).trans h)
  · refine ⟨47, numeric_prime_47, by decide +kernel, ?_⟩
    intro h
    have bad : ¬ Nat.factorial 45 ∣ Nat.descFactorial 162197 41 := by decide +kernel
    exact bad ((Nat.factorial_dvd_factorial (by decide : 45 ≤ 47)).trans h)
  · refine ⟨47, numeric_prime_47, by decide +kernel, ?_⟩
    intro h
    have bad : ¬ Nat.factorial 45 ∣ Nat.descFactorial 162197 42 := by decide +kernel
    exact bad ((Nat.factorial_dvd_factorial (by decide : 45 ≤ 47)).trans h)
  · refine ⟨53, numeric_prime_53, by decide +kernel, ?_⟩
    intro h
    have bad : ¬ Nat.factorial 48 ∣ Nat.descFactorial 162197 43 := by decide +kernel
    exact bad ((Nat.factorial_dvd_factorial (by decide : 48 ≤ 53)).trans h)
  · refine ⟨53, numeric_prime_53, by decide +kernel, ?_⟩
    intro h
    have bad : ¬ Nat.factorial 48 ∣ Nat.descFactorial 162197 44 := by decide +kernel
    exact bad ((Nat.factorial_dvd_factorial (by decide : 48 ≤ 53)).trans h)
  · refine ⟨53, numeric_prime_53, by decide +kernel, ?_⟩
    intro h
    have bad : ¬ Nat.factorial 48 ∣ Nat.descFactorial 162197 45 := by decide +kernel
    exact bad ((Nat.factorial_dvd_factorial (by decide : 48 ≤ 53)).trans h)
  · refine ⟨53, numeric_prime_53, by decide +kernel, ?_⟩
    intro h
    have bad : ¬ Nat.factorial 50 ∣ Nat.descFactorial 162197 46 := by decide +kernel
    exact bad ((Nat.factorial_dvd_factorial (by decide : 50 ≤ 53)).trans h)
  · refine ⟨53, numeric_prime_53, by decide +kernel, ?_⟩
    intro h
    have bad : ¬ Nat.factorial 50 ∣ Nat.descFactorial 162197 47 := by decide +kernel
    exact bad ((Nat.factorial_dvd_factorial (by decide : 50 ≤ 53)).trans h)
  · refine ⟨53, numeric_prime_53, by decide +kernel, ?_⟩
    intro h
    have bad : ¬ Nat.factorial 52 ∣ Nat.descFactorial 162197 48 := by decide +kernel
    exact bad ((Nat.factorial_dvd_factorial (by decide : 52 ≤ 53)).trans h)
  · refine ⟨53, numeric_prime_53, by decide +kernel, ?_⟩
    intro h
    have bad : ¬ Nat.factorial 52 ∣ Nat.descFactorial 162197 49 := by decide +kernel
    exact bad ((Nat.factorial_dvd_factorial (by decide : 52 ≤ 53)).trans h)
  · refine ⟨59, numeric_prime_59, by decide +kernel, ?_⟩
    intro h
    have bad : ¬ Nat.factorial 54 ∣ Nat.descFactorial 162197 50 := by decide +kernel
    exact bad ((Nat.factorial_dvd_factorial (by decide : 54 ≤ 59)).trans h)
  · refine ⟨59, numeric_prime_59, by decide +kernel, ?_⟩
    intro h
    have bad : ¬ Nat.factorial 54 ∣ Nat.descFactorial 162197 51 := by decide +kernel
    exact bad ((Nat.factorial_dvd_factorial (by decide : 54 ≤ 59)).trans h)
  · refine ⟨59, numeric_prime_59, by decide +kernel, ?_⟩
    intro h
    have bad : ¬ Nat.factorial 54 ∣ Nat.descFactorial 162197 52 := by decide +kernel
    exact bad ((Nat.factorial_dvd_factorial (by decide : 54 ≤ 59)).trans h)
  · refine ⟨59, numeric_prime_59, by decide +kernel, ?_⟩
    intro h
    have bad : ¬ Nat.factorial 54 ∣ Nat.descFactorial 162197 53 := by decide +kernel
    exact bad ((Nat.factorial_dvd_factorial (by decide : 54 ≤ 59)).trans h)
  · refine ⟨71, numeric_prime_71, by decide +kernel, ?_⟩
    intro h
    have bad : ¬ Nat.factorial 60 ∣ Nat.descFactorial 162197 54 := by decide +kernel
    exact bad ((Nat.factorial_dvd_factorial (by decide : 60 ≤ 71)).trans h)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem exclude_165649 : ¬ InSequence 165649 := by
  apply exclude_of_tail_tests (p:=165617) numeric_prime_165617 (by decide)
  intro d hpos hle
  norm_num at hle
  interval_cases d
  · refine ⟨11, numeric_prime_11, by decide +kernel, ?_⟩
    intro h
    have bad : ¬ Nat.factorial 2 ∣ Nat.descFactorial 165649 1 := by decide +kernel
    exact bad ((Nat.factorial_dvd_factorial (by decide : 2 ≤ 11)).trans h)
  · refine ⟨7, numeric_prime_7, by decide +kernel, ?_⟩
    intro h
    have bad : ¬ Nat.factorial 5 ∣ Nat.descFactorial 165649 2 := by decide +kernel
    exact bad ((Nat.factorial_dvd_factorial (by decide : 5 ≤ 7)).trans h)
  · refine ⟨7, numeric_prime_7, by decide +kernel, ?_⟩
    intro h
    have bad : ¬ Nat.factorial 5 ∣ Nat.descFactorial 165649 3 := by decide +kernel
    exact bad ((Nat.factorial_dvd_factorial (by decide : 5 ≤ 7)).trans h)
  · refine ⟨7, numeric_prime_7, by decide +kernel, ?_⟩
    intro h
    have bad : ¬ Nat.factorial 5 ∣ Nat.descFactorial 165649 4 := by decide +kernel
    exact bad ((Nat.factorial_dvd_factorial (by decide : 5 ≤ 7)).trans h)
  · refine ⟨11, numeric_prime_11, by decide +kernel, ?_⟩
    intro h
    have bad : ¬ Nat.factorial 8 ∣ Nat.descFactorial 165649 5 := by decide +kernel
    exact bad ((Nat.factorial_dvd_factorial (by decide : 8 ≤ 11)).trans h)
  · refine ⟨11, numeric_prime_11, by decide +kernel, ?_⟩
    intro h
    have bad : ¬ Nat.factorial 10 ∣ Nat.descFactorial 165649 6 := by decide +kernel
    exact bad ((Nat.factorial_dvd_factorial (by decide : 10 ≤ 11)).trans h)
  · refine ⟨11, numeric_prime_11, by decide +kernel, ?_⟩
    intro h
    have bad : ¬ Nat.factorial 10 ∣ Nat.descFactorial 165649 7 := by decide +kernel
    exact bad ((Nat.factorial_dvd_factorial (by decide : 10 ≤ 11)).trans h)
  · refine ⟨11, numeric_prime_11, by decide +kernel, ?_⟩
    intro h
    have bad : ¬ Nat.factorial 10 ∣ Nat.descFactorial 165649 8 := by decide +kernel
    exact bad ((Nat.factorial_dvd_factorial (by decide : 10 ≤ 11)).trans h)
  · refine ⟨11, numeric_prime_11, by decide +kernel, ?_⟩
    intro h
    have bad : ¬ Nat.factorial 10 ∣ Nat.descFactorial 165649 9 := by decide +kernel
    exact bad ((Nat.factorial_dvd_factorial (by decide : 10 ≤ 11)).trans h)
  · refine ⟨17, numeric_prime_17, by decide +kernel, ?_⟩
    intro h
    have bad : ¬ Nat.factorial 15 ∣ Nat.descFactorial 165649 10 := by decide +kernel
    exact bad ((Nat.factorial_dvd_factorial (by decide : 15 ≤ 17)).trans h)
  · refine ⟨17, numeric_prime_17, by decide +kernel, ?_⟩
    intro h
    have bad : ¬ Nat.factorial 15 ∣ Nat.descFactorial 165649 11 := by decide +kernel
    exact bad ((Nat.factorial_dvd_factorial (by decide : 15 ≤ 17)).trans h)
  · refine ⟨17, numeric_prime_17, by decide +kernel, ?_⟩
    intro h
    have bad : ¬ Nat.factorial 15 ∣ Nat.descFactorial 165649 12 := by decide +kernel
    exact bad ((Nat.factorial_dvd_factorial (by decide : 15 ≤ 17)).trans h)
  · refine ⟨17, numeric_prime_17, by decide +kernel, ?_⟩
    intro h
    have bad : ¬ Nat.factorial 15 ∣ Nat.descFactorial 165649 13 := by decide +kernel
    exact bad ((Nat.factorial_dvd_factorial (by decide : 15 ≤ 17)).trans h)
  · refine ⟨17, numeric_prime_17, by decide +kernel, ?_⟩
    intro h
    have bad : ¬ Nat.factorial 15 ∣ Nat.descFactorial 165649 14 := by decide +kernel
    exact bad ((Nat.factorial_dvd_factorial (by decide : 15 ≤ 17)).trans h)
  · refine ⟨17, numeric_prime_17, by decide +kernel, ?_⟩
    intro h
    have bad : ¬ Nat.factorial 16 ∣ Nat.descFactorial 165649 15 := by decide +kernel
    exact bad ((Nat.factorial_dvd_factorial (by decide : 16 ≤ 17)).trans h)
  · refine ⟨19, numeric_prime_19, by decide +kernel, ?_⟩
    intro h
    have bad : ¬ Nat.factorial 18 ∣ Nat.descFactorial 165649 16 := by decide +kernel
    exact bad ((Nat.factorial_dvd_factorial (by decide : 18 ≤ 19)).trans h)
  · refine ⟨19, numeric_prime_19, by decide +kernel, ?_⟩
    intro h
    have bad : ¬ Nat.factorial 18 ∣ Nat.descFactorial 165649 17 := by decide +kernel
    exact bad ((Nat.factorial_dvd_factorial (by decide : 18 ≤ 19)).trans h)
  · refine ⟨23, numeric_prime_23, by decide +kernel, ?_⟩
    intro h
    have bad : ¬ Nat.factorial 20 ∣ Nat.descFactorial 165649 18 := by decide +kernel
    exact bad ((Nat.factorial_dvd_factorial (by decide : 20 ≤ 23)).trans h)
  · refine ⟨23, numeric_prime_23, by decide +kernel, ?_⟩
    intro h
    have bad : ¬ Nat.factorial 20 ∣ Nat.descFactorial 165649 19 := by decide +kernel
    exact bad ((Nat.factorial_dvd_factorial (by decide : 20 ≤ 23)).trans h)
  · refine ⟨29, numeric_prime_29, by decide +kernel, ?_⟩
    intro h
    have bad : ¬ Nat.factorial 25 ∣ Nat.descFactorial 165649 20 := by decide +kernel
    exact bad ((Nat.factorial_dvd_factorial (by decide : 25 ≤ 29)).trans h)
  · refine ⟨29, numeric_prime_29, by decide +kernel, ?_⟩
    intro h
    have bad : ¬ Nat.factorial 25 ∣ Nat.descFactorial 165649 21 := by decide +kernel
    exact bad ((Nat.factorial_dvd_factorial (by decide : 25 ≤ 29)).trans h)
  · refine ⟨29, numeric_prime_29, by decide +kernel, ?_⟩
    intro h
    have bad : ¬ Nat.factorial 25 ∣ Nat.descFactorial 165649 22 := by decide +kernel
    exact bad ((Nat.factorial_dvd_factorial (by decide : 25 ≤ 29)).trans h)
  · refine ⟨29, numeric_prime_29, by decide +kernel, ?_⟩
    intro h
    have bad : ¬ Nat.factorial 25 ∣ Nat.descFactorial 165649 23 := by decide +kernel
    exact bad ((Nat.factorial_dvd_factorial (by decide : 25 ≤ 29)).trans h)
  · refine ⟨29, numeric_prime_29, by decide +kernel, ?_⟩
    intro h
    have bad : ¬ Nat.factorial 25 ∣ Nat.descFactorial 165649 24 := by decide +kernel
    exact bad ((Nat.factorial_dvd_factorial (by decide : 25 ≤ 29)).trans h)
  · refine ⟨31, numeric_prime_31, by decide +kernel, ?_⟩
    intro h
    have bad : ¬ Nat.factorial 30 ∣ Nat.descFactorial 165649 25 := by decide +kernel
    exact bad ((Nat.factorial_dvd_factorial (by decide : 30 ≤ 31)).trans h)
  · refine ⟨37, numeric_prime_37, by decide +kernel, ?_⟩
    intro h
    have bad : ¬ Nat.factorial 32 ∣ Nat.descFactorial 165649 26 := by decide +kernel
    exact bad ((Nat.factorial_dvd_factorial (by decide : 32 ≤ 37)).trans h)
  · refine ⟨37, numeric_prime_37, by decide +kernel, ?_⟩
    intro h
    have bad : ¬ Nat.factorial 32 ∣ Nat.descFactorial 165649 27 := by decide +kernel
    exact bad ((Nat.factorial_dvd_factorial (by decide : 32 ≤ 37)).trans h)
  · refine ⟨37, numeric_prime_37, by decide +kernel, ?_⟩
    intro h
    have bad : ¬ Nat.factorial 33 ∣ Nat.descFactorial 165649 28 := by decide +kernel
    exact bad ((Nat.factorial_dvd_factorial (by decide : 33 ≤ 37)).trans h)
  · refine ⟨37, numeric_prime_37, by decide +kernel, ?_⟩
    intro h
    have bad : ¬ Nat.factorial 34 ∣ Nat.descFactorial 165649 29 := by decide +kernel
    exact bad ((Nat.factorial_dvd_factorial (by decide : 34 ≤ 37)).trans h)
  · refine ⟨37, numeric_prime_37, by decide +kernel, ?_⟩
    intro h
    have bad : ¬ Nat.factorial 36 ∣ Nat.descFactorial 165649 30 := by decide +kernel
    exact bad ((Nat.factorial_dvd_factorial (by decide : 36 ≤ 37)).trans h)
  · refine ⟨37, numeric_prime_37, by decide +kernel, ?_⟩
    intro h
    have bad : ¬ Nat.factorial 36 ∣ Nat.descFactorial 165649 31 := by decide +kernel
    exact bad ((Nat.factorial_dvd_factorial (by decide : 36 ≤ 37)).trans h)
  · refine ⟨41, numeric_prime_41, by decide +kernel, ?_⟩
    intro h
    have bad : ¬ Nat.factorial 38 ∣ Nat.descFactorial 165649 32 := by decide +kernel
    exact bad ((Nat.factorial_dvd_factorial (by decide : 38 ≤ 41)).trans h)
end A034878Obstruction

theorem OMA.solution : OMA.R_oeis_a034878_R1_H2_R1_H2_R1.H3 := by
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact A034878Obstruction.exclude_30625
  · exact A034878Obstruction.exclude_31465
  · exact A034878Obstruction.exclude_35721
  · exact A034878Obstruction.exclude_83521
  · exact A034878Obstruction.exclude_162197
  · exact A034878Obstruction.exclude_165649
