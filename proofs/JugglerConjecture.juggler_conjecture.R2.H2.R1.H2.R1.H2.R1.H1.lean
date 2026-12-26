import OMAReductions.R_JugglerConjecture_juggler_conjecture_R2_H2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @remuonageru
namespace JugglerNoReturn

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a9d43f3c4508fc0ba564b18dc12dba7e2f2249ba/proofs/JugglerConjecture.juggler_conjecture.R1.H1.lean (via LTS Wiki)
-- The integer square-root certificate through theorem reach is from that proof.
open JugglerConjecture

/-- Newton iteration for the integer square root, with fuel. -/
def w (x : ℕ) : ℕ → ℕ → ℕ
  | 0, g => g
  | f + 1, g => if (g + x / g) / 2 < g then w x f ((g + x / g) / 2) else g

/-- A candidate integer square root. -/
def q (y : ℕ) : ℕ := w y 100 (1 <<< (Nat.log2 y / 2 + 1))

/-- The radicand of the juggler step: `x` if `x` is even, `x ^ 3` if `x` is odd. -/
def rad (x : ℕ) : ℕ := if x % 2 = 0 then x else x ^ 3

/-- The candidate square root of the radicand is exact. -/
def b (x : ℕ) : Bool :=
  decide (q (rad x) * q (rad x) ≤ rad x) && decide (rad x < (q (rad x) + 1) * (q (rad x) + 1))

theorem F (x : ℕ) : ⌊(x : ℝ) ^ (1 / 2 : ℝ)⌋₊ = Nat.sqrt x := by
  rw [← Real.sqrt_eq_rpow, Real.nat_floor_real_sqrt_eq_nat_sqrt]

theorem G (x : ℕ) : ⌊(x : ℝ) ^ (3 / 2 : ℝ)⌋₊ = Nat.sqrt (x ^ 3) := by
  have h : (x : ℝ) ^ (3 / 2 : ℝ) = (((x ^ 3 : ℕ) : ℝ)) ^ (1 / 2 : ℝ) := by
    rw [show (3 / 2 : ℝ) = (3 : ℕ) * (1 / 2 : ℝ) by norm_num,
      Real.rpow_mul (Nat.cast_nonneg x), Real.rpow_natCast]
    push_cast
    rfl
  rw [h, F]

theorem J (x : ℕ) : jugglerStep x = Nat.sqrt (rad x) := by
  unfold jugglerStep rad
  by_cases h : x % 2 = 0
  · rw [if_pos (Nat.even_iff.mpr h), if_pos h, F]
  · rw [if_neg (fun he => h (Nat.even_iff.mp he)), if_neg h, G]

theorem K {x : ℕ} (h : b x = true) : jugglerStep x = q (rad x) := by
  simp only [b, Bool.and_eq_true, decide_eq_true_eq] at h
  rw [J]
  exact (Nat.eq_sqrt.mpr h).symm

/-- `x` reaches `1` within `fuel` checked juggler steps. -/
def R : ℕ → ℕ → Bool
  | 0, x => x == 1
  | f + 1, x => x == 1 || (b x && R f (q (rad x)))

theorem reachB_spec : ∀ f x : ℕ, R f x = true → ∃ m : ℕ, jugglerStep^[m] x = 1 := by
  intro f
  induction f with
  | zero => intro x h; exact ⟨0, by simpa [R] using h⟩
  | succ f ih =>
    intro x h
    simp only [R, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with h | ⟨h1, h2⟩
    · exact ⟨0, h⟩
    · obtain ⟨m, hm⟩ := ih _ h2
      exact ⟨m + 1, by rw [Function.iterate_succ_apply, K h1]; exact hm⟩

/-- `test x` holds for every `x` in `[s, s + c)`. -/
def checkFrom (test : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, _ => true
  | c + 1, s => test s && checkFrom test c (s + 1)

theorem checkFrom_spec (test : ℕ → Bool) : ∀ c s : ℕ, checkFrom test c s = true →
    ∀ n : ℕ, s ≤ n → n < s + c → test n = true := by
  intro c
  induction c with
  | zero => intro s _ n h1 h2; omega
  | succ c ih =>
    intro s h n h1 h2
    simp only [checkFrom, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le h1 with rfl | hlt
    · exact h.1
    · exact ih (s + 1) h.2 n hlt (by omega)

theorem check_all : checkFrom (R 100) 1000 1 = true := by decide +kernel

theorem reach (n : ℕ) (h0 : n > 0) (h : n ≤ 1000) : ∃ m, jugglerStep^[m] n = 1 :=
  reachB_spec 100 n (checkFrom_spec (R 100) 1000 1 check_all n h0 (by omega))

/-- On the set of points of period k, every iterate is injective. Thus a point
that reaches a distinct fixed point can never return, even after a long time. -/
lemma no_return_of_reaches {α : Type} {f : α → α} {x y : α} {k : ℕ}
    (hk : 0 < k) (hfix : Function.IsFixedPt f y) (hxy : x ≠ y)
    (hreach : ∃ m : ℕ, f^[m] x = y) : f^[k] x ≠ x := by
  obtain ⟨m, hm⟩ := hreach
  intro hret
  have hp : Function.IsPeriodicPt f k x := hret
  exact hxy ((hp.iterate m).eq_of_apply_eq_same ((hfix.iterate m).iterate k) hk
    (hm.trans (hfix.iterate m).eq.symm))

/-- The starting bound is the only finite cutoff. The period is arbitrary. -/
lemma bounded_no_return {n k : ℕ} (hn : 1 < n) (hi : n ≤ 1000) (hk : 0 < k) :
    jugglerStep^[k] n ≠ n := by
  have hfix : Function.IsFixedPt jugglerStep 1 := by
    change jugglerStep 1 = 1
    rw [J]
    decide
  exact no_return_of_reaches hk hfix hn.ne' (reach n (by omega) hi)

end JugglerNoReturn

theorem OMA.solution : OMA.R_JugglerConjecture_juggler_conjecture_R2_H2_R1_H2_R1_H2_R1.H1 := by
  intro n k h300 hn _ hk _
  exact JugglerNoReturn.bounded_no_return hn (by omega) (by omega)
