import OMAReductions.R_oeis_a034878_R1_H2_R1_H2_R1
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

theorem OMA.solution : OMA.R_oeis_a034878_R1_H2_R1_H2_R1.H1 := by
  intro k p q hk hodd hp hpk hq hdiv hseq
  exact A034878Obstruction.prime_tail_condition hk hodd hp hpk hq hdiv hseq
