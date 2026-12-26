import OMAReductions.R_oeis_a294925_R1_H2_R1
import Mathlib

namespace OMA.R_oeis_a294925_R1_H2_R1_H2_R1

private lemma prime_dvd_two_mul {p r : ℕ} (hp : p.Prime) (hpr : r.Prime) (hd : p ∣ 2 * r) :
    p = 2 ∨ p = r := by
  rcases hp.dvd_mul.mp hd with h2 | hr
  · exact Or.inl (((Nat.dvd_prime Nat.prime_two).mp h2).resolve_left hp.ne_one)
  · exact Or.inr (((Nat.dvd_prime hpr).mp hr).resolve_left hp.ne_one)

private lemma check_two_prime {r q : ℕ} (hr : r.Prime) (hq : q.Prime) (hqB : (q + 2 * r).Prime)
    (h2 : (2 + (2 * r / 2) * q).Prime) (hrq : (r + (2 * r / r) * q).Prime) :
    ∃ q' : ℕ, q'.Prime ∧ (q' + 2 * r).Prime ∧
      ∀ p : ℕ, p.Prime → p ∣ 2 * r → (p + (2 * r / p) * q').Prime := by
  refine ⟨q, hq, hqB, fun p hp hpd => ?_⟩
  rcases prime_dvd_two_mul hp hr hpd with rfl | rfl
  · exact h2
  · exact hrq

def H1 : Prop :=
  ∀ B : ℕ, 34 < B → B ≤ 46 → 2 ∣ B → Squarefree B →
    (∀ l : ℕ, l.Prime → ∃ t : ZMod l, t ≠ 0 ∧ t + B ≠ 0 ∧
      ∀ p : ℕ, p.Prime → p ∣ B → (p : ZMod l) + ((B / p : ℕ) : ZMod l) * t ≠ 0) →
    ∃ q : ℕ, q.Prime ∧ (q + B).Prime ∧ ∀ p : ℕ, p.Prime → p ∣ B → (p + (B / p) * q).Prime

def H2 : Prop :=
  ∀ B : ℕ, 46 < B → 2 ∣ B → Squarefree B →
    (∀ l : ℕ, l.Prime → ∃ t : ZMod l, t ≠ 0 ∧ t + B ≠ 0 ∧
      ∀ p : ℕ, p.Prime → p ∣ B → (p : ZMod l) + ((B / p : ℕ) : ZMod l) * t ≠ 0) →
    ∃ q : ℕ, q.Prime ∧ (q + B).Prime ∧ ∀ p : ℕ, p.Prime → p ∣ B → (p + (B / p) * q).Prime

theorem H1_holds : H1 := by
  intro B hlo hhi evenB hsf _
  have not_sqf (d : ℕ) (hd : d * d ∣ B) (hd1 : 1 < d) : False := by
    have := Nat.isUnit_iff.mp (hsf d hd)
    omega
  interval_cases B
  · exact absurd evenB (by decide)
  · exact False.elim (not_sqf 6 (by decide) (by decide))
  · exact absurd evenB (by decide)
  · exact check_two_prime (r := 19) (q := 5) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact absurd evenB (by decide)
  · exact False.elim (not_sqf 2 (by decide) (by decide))
  · exact absurd evenB (by decide)
  · refine ⟨5, by norm_num, by norm_num, fun p hp hpd => ?_⟩
    have hle : p ≤ 42 := Nat.le_of_dvd (by decide) hpd
    have hp2 := hp.two_le
    interval_cases p <;> simp_all +decide
  · exact absurd evenB (by decide)
  · exact False.elim (not_sqf 2 (by decide) (by decide))
  · exact absurd evenB (by decide)
  · exact check_two_prime (r := 23) (q := 7) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem main : H1 → H2 → OMA.R_oeis_a294925_R1_H2_R1.H2 := by
  intro h1 h2 B hB evenB sf hadm
  by_cases hle : B ≤ 46
  · exact h1 B hB hle evenB sf hadm
  · exact h2 B (by omega) evenB sf hadm

end OMA.R_oeis_a294925_R1_H2_R1_H2_R1
