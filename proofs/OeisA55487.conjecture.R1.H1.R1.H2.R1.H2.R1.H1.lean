import OMAReductions.R_OeisA55487_conjecture_R1_H1_R1_H2_R1_H2_R1
import Mathlib

-- Step OeisA55487.conjecture.R1.H1.R1.H2.R1.H2.R1.H1: for 241 <= n <= 260 an explicit a with
-- 2a | n!, 4a^2 <= n!, and both 2a + 1 and n!/(2a) + 1 prime.
-- The large prime is certified by Mathlib's lucas_primality with an explicit primitive root.
-- The helpers pm, isP, luc are adapted from the merged proof of step R1.H1.R1.H1 by @JamesSlash
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/OeisA55487.conjecture.R1.H1.R1.H1.lean

namespace A55487Tail


abbrev fac (n : ℕ) : ℕ := Nat.factorial n

/-- Square-and-multiply modular power with fuel. -/
def pm (m : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1 % m
  | f + 1, b, e =>
    if e = 0 then 1 % m
    else if e % 2 = 1 then b * pm m f (b * b % m) (e / 2) % m
    else pm m f (b * b % m) (e / 2)

theorem pm_spec (m : ℕ) : ∀ f b e : ℕ, e < 2 ^ f → pm m f b e = b ^ e % m
  | 0, b, e, h => by
    have he : e = 0 := by simpa using h
    subst he
    simp [pm]
  | f + 1, b, e, h => by
    rw [pm]
    by_cases he : e = 0
    · subst he
      simp
    · have hp := pow_succ 2 f
      have h2 : e / 2 < 2 ^ f := by omega
      have key : (b * b % m) ^ (e / 2) % m = (b * b) ^ (e / 2) % m := (Nat.pow_mod _ _ _).symm
      rw [if_neg he, pm_spec m f _ _ h2, key]
      by_cases ho : e % 2 = 1
      · rw [if_pos ho]
        have hb : b ^ e = b * (b * b) ^ (e / 2) := by
          have h3 : e = 2 * (e / 2) + 1 := by omega
          conv_lhs => rw [h3]
          rw [pow_succ, pow_mul, sq, mul_comm]
        rw [hb, Nat.mul_mod_mod]
      · rw [if_neg ho]
        have hb : b ^ e = (b * b) ^ (e / 2) := by
          have h3 : e = 2 * (e / 2) := by omega
          conv_lhs => rw [h3]
          rw [pow_mul, sq]
        rw [hb]

/-- A Boolean test passed by every prime. -/
def isP (q : ℕ) : Bool :=
  decide (2 ≤ q) && (List.range q).all (fun d => decide (d < 2) || decide (q % d ≠ 0))

theorem isP_of_prime {q : ℕ} (hq : q.Prime) : isP q = true := by
  rw [isP, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨hq.two_le, ?_⟩
  intro d hd
  rw [List.mem_range] at hd
  by_cases h2 : d < 2
  · simp [h2]
  · have hnd : ¬ d ∣ q := by
      intro hdvd
      rcases (Nat.dvd_prime hq).1 hdvd with h | h <;> omega
    have : q % d ≠ 0 := fun h => hnd (Nat.dvd_of_mod_eq_zero h)
    simp [this]

/-- Lucas certificate for `x + 1`, where every prime factor of `x` is at most `n`. -/
def luc (n x a : ℕ) : Bool :=
  decide (pm (x + 1) 1800 a x = 1) &&
  (List.range (n + 1)).all (fun q =>
    decide (x % q ≠ 0) || !(isP q) || decide (pm (x + 1) 1800 a (x / q) ≠ 1))

theorem luc_sound (n x a : ℕ) (hx : x ∣ n.factorial) (h0 : 0 < x) (hlt : x < 2 ^ 1800)
    (h : luc n x a = true) : (x + 1).Prime := by
  rw [luc, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  have e1 : 1 % (x + 1) = 1 := Nat.mod_eq_of_lt (by omega)
  apply lucas_primality (x + 1) (a : ZMod (x + 1))
  · rw [Nat.add_sub_cancel]
    rw [pm_spec _ _ _ _ hlt] at h1
    have h3 := (ZMod.natCast_eq_natCast_iff' (a ^ x) 1 (x + 1)).2 (by rw [h1, e1])
    simpa using h3
  · intro q hq hdvd
    rw [Nat.add_sub_cancel] at hdvd ⊢
    have hqn : q ≤ n := (hq.dvd_factorial).1 (hdvd.trans hx)
    have h4 := h2 q (List.mem_range.2 (by omega))
    have h5 : x % q = 0 := Nat.mod_eq_zero_of_dvd hdvd
    have h6 : x / q < 2 ^ 1800 := lt_of_le_of_lt (Nat.div_le_self _ _) hlt
    simp only [h5, isP_of_prime hq, ne_eq, not_true_eq_false, decide_false, Bool.not_true,
      Bool.or_self, Bool.false_or, decide_eq_true_eq] at h4
    rw [pm_spec _ _ _ _ h6] at h4
    intro hc
    apply h4
    have h7 := (ZMod.natCast_eq_natCast_iff' (a ^ (x / q)) 1 (x + 1)).1 (by simpa using hc)
    rw [h7, e1]

/-- The whole certificate for one `n`. -/
def chk (n a g : ℕ) : Bool :=
  decide (0 < a) && decide (2 * a ∣ n.factorial) && decide (4 * a ^ 2 ≤ n.factorial) &&
  decide (0 < n.factorial / (2 * a)) && decide (n.factorial / (2 * a) < 2 ^ 1800) &&
  luc n (n.factorial / (2 * a)) g

theorem chk_sound (n a g : ℕ) (hp : (2 * a + 1).Prime) (h : chk n a g = true) :
    ∃ a : ℕ, 1 ≤ a ∧ 2 * a ∣ n.factorial ∧ 4 * a ^ 2 ≤ n.factorial ∧ (2 * a + 1).Prime ∧
      (n.factorial / (2 * a) + 1).Prime := by
  simp only [chk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨ha, hd⟩, hs⟩, h0⟩, hl⟩, hc⟩ := h
  exact ⟨a, ha, hd, hs, hp, luc_sound n _ g (Nat.div_dvd_of_dvd hd) h0 hl hc⟩

end A55487Tail

set_option maxHeartbeats 0 in
open A55487Tail in
theorem OMA.solution : OMA.R_OeisA55487_conjecture_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro n h1 h2 _
  interval_cases n
  · exact chk_sound 241 516 271 (by norm_num) (by decide +kernel)
  · exact chk_sound 242 54 269 (by norm_num) (by decide +kernel)
  · exact chk_sound 243 116 307 (by norm_num) (by decide +kernel)
  · exact chk_sound 244 141 349 (by norm_num) (by decide +kernel)
  · exact chk_sound 245 806 277 (by norm_num) (by decide +kernel)
  · exact chk_sound 246 306 311 (by norm_num) (by decide +kernel)
  · exact chk_sound 247 326 283 (by norm_num) (by decide +kernel)
  · exact chk_sound 248 5 349 (by norm_num) (by decide +kernel)
  · exact chk_sound 249 26 269 (by norm_num) (by decide +kernel)
  · exact chk_sound 250 650 383 (by norm_num) (by decide +kernel)
  · exact chk_sound 251 89 263 (by norm_num) (by decide +kernel)
  · exact chk_sound 252 384 337 (by norm_num) (by decide +kernel)
  · exact chk_sound 253 174 277 (by norm_num) (by decide +kernel)
  · exact chk_sound 254 596 257 (by norm_num) (by decide +kernel)
  · exact chk_sound 255 414 311 (by norm_num) (by decide +kernel)
  · exact chk_sound 256 326 397 (by norm_num) (by decide +kernel)
  · exact chk_sound 257 29 293 (by norm_num) (by decide +kernel)
  · exact chk_sound 258 860 271 (by norm_num) (by decide +kernel)
  · exact chk_sound 259 726 337 (by norm_num) (by decide +kernel)
  · exact chk_sound 260 26 373 (by norm_num) (by decide +kernel)
