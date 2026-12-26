import OMAReductions.R_oeis_a208884_R1_H2_R2_H3_R1
import Mathlib

/-! Finite range: explicit witnesses `j, k`. The values `a (2j-1)` are computed by a
fuel-bounded evaluator `run`, proved equal to `a`, and evaluated in the kernel in short segments. -/

namespace Leaf208884

open OMA.S_oeis_a208884

def od : ℕ → ℕ → ℕ
  | 0, x => x
  | f + 1, x => if x % 2 = 0 then od f (x / 2) else x

def run (T : ℕ) : ℕ → ℕ → ℕ
  | 0, x => x
  | f + 1, x =>
    match od 40 (x + (T - f)) with
    | 0 => 0
    | y + 1 => if y % 2 = 0 then run T f (y + 1) else 0

theorem oddPart_odd (x : ℕ) (h : x % 2 = 1) : oddPart x = x := by
  have : padicValNat 2 x = 0 := padicValNat.eq_zero_of_not_dvd (by omega)
  simp [oddPart, this]

theorem oddPart_two_mul (y : ℕ) (hy : y ≠ 0) : oddPart (2 * y) = oddPart y := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h : padicValNat 2 (2 * y) = padicValNat 2 y + 1 := by
    rw [padicValNat.mul (by norm_num) hy, padicValNat_self]; omega
  unfold oddPart
  rw [h, pow_succ, mul_comm (2 ^ padicValNat 2 y) 2]
  exact Nat.mul_div_mul_left _ _ (by norm_num)

theorem od_spec : ∀ (f x : ℕ), x ≠ 0 → od f x % 2 = 1 → oddPart x = od f x := by
  intro f
  induction f with
  | zero => intro x _ h; simp only [od] at h ⊢; exact oddPart_odd x h
  | succ f ih =>
    intro x hx h
    by_cases he : x % 2 = 0
    · simp only [od, he, if_true] at h ⊢
      have hx2 : x = 2 * (x / 2) := by omega
      rw [← ih (x / 2) (by omega) h]
      conv_lhs => rw [hx2]
      exact oddPart_two_mul _ (by omega)
    · simp only [od, he, if_false] at h ⊢
      exact oddPart_odd x h

theorem a_succ (n : ℕ) (hn : 1 ≤ n) : a (n + 1) = oddPart (a n + (n + 1)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rfl

theorem run_spec (T : ℕ) : ∀ (f x : ℕ), f < T → a (T - f) = x → run T f x ≠ 0 →
    a T = run T f x := by
  intro f
  induction f with
  | zero => intro x _ h _; simpa [run] using h
  | succ f ih =>
    intro x hf h hr
    have h1 : a (T - f) = oddPart (x + (T - f)) := by
      have := a_succ (T - (f + 1)) (by omega)
      rw [h] at this
      rwa [show T - (f + 1) + 1 = T - f by omega] at this
    unfold run at hr ⊢
    cases hod : od 40 (x + (T - f)) with
    | zero => simp [hod] at hr
    | succ y =>
      simp only [hod] at hr ⊢
      by_cases hy : y % 2 = 0
      · simp only [hy, if_true] at hr ⊢
        have h2 : oddPart (x + (T - f)) = y + 1 := by
          rw [od_spec 40 (x + (T - f)) (by omega) (by rw [hod]; omega), hod]
        exact ih (y + 1) (by omega) (by rw [h1, h2]) hr
      · simp [hy] at hr

theorem chain (S T f x v : ℕ) (hS : S + f = T) (h1 : 1 ≤ S) (h : a S = x)
    (hr : run T f x = v) (hv : v ≠ 0) : a T = v := by
  subst hS
  rw [← hr]
  exact run_spec (S + f) f x (by omega) (by simpa using h) (by rw [hr]; exact hv)

theorem c1 : a 1 = 1 := rfl

theorem c169 : a 169 = 329 :=
  chain 1 169 168 1 329 (by norm_num) (by norm_num) c1 (by decide +kernel) (by norm_num)
theorem c255 : a 255 = 165 :=
  chain 169 255 86 329 165 (by norm_num) (by norm_num) c169 (by decide +kernel) (by norm_num)
theorem c263 : a 263 = 341 :=
  chain 255 263 8 165 341 (by norm_num) (by norm_num) c255 (by decide +kernel) (by norm_num)
theorem c275 : a 275 = 397 :=
  chain 263 275 12 341 397 (by norm_num) (by norm_num) c263 (by decide +kernel) (by norm_num)
theorem c281 : a 281 = 345 :=
  chain 275 281 6 397 345 (by norm_num) (by norm_num) c275 (by decide +kernel) (by norm_num)
theorem c307 : a 307 = 461 :=
  chain 281 307 26 345 461 (by norm_num) (by norm_num) c281 (by decide +kernel) (by norm_num)
theorem c313 : a 313 = 385 :=
  chain 307 313 6 461 385 (by norm_num) (by norm_num) c307 (by decide +kernel) (by norm_num)
theorem c319 : a 319 = 461 :=
  chain 313 319 6 385 461 (by norm_num) (by norm_num) c313 (by decide +kernel) (by norm_num)
theorem c333 : a 333 = 121 :=
  chain 319 333 14 461 121 (by norm_num) (by norm_num) c319 (by decide +kernel) (by norm_num)
theorem c359 : a 359 = 221 :=
  chain 333 359 26 121 221 (by norm_num) (by norm_num) c333 (by decide +kernel) (by norm_num)
theorem c365 : a 365 = 257 :=
  chain 359 365 6 221 257 (by norm_num) (by norm_num) c359 (by decide +kernel) (by norm_num)
theorem c411 : a 411 = 213 :=
  chain 365 411 46 257 213 (by norm_num) (by norm_num) c365 (by decide +kernel) (by norm_num)
theorem c447 : a 447 = 507 :=
  chain 411 447 36 213 507 (by norm_num) (by norm_num) c411 (by decide +kernel) (by norm_num)
theorem c459 : a 459 = 563 :=
  chain 447 459 12 507 563 (by norm_num) (by norm_num) c447 (by decide +kernel) (by norm_num)
theorem c495 : a 495 = 843 :=
  chain 459 495 36 563 843 (by norm_num) (by norm_num) c459 (by decide +kernel) (by norm_num)
theorem c589 : a 589 = 943 :=
  chain 495 589 94 843 943 (by norm_num) (by norm_num) c495 (by decide +kernel) (by norm_num)
theorem c599 : a 599 = 1099 :=
  chain 589 599 10 943 1099 (by norm_num) (by norm_num) c589 (by decide +kernel) (by norm_num)
theorem c749 : a 749 = 831 :=
  chain 599 749 150 1099 831 (by norm_num) (by norm_num) c599 (by decide +kernel) (by norm_num)
theorem c817 : a 817 = 1203 :=
  chain 749 817 68 831 1203 (by norm_num) (by norm_num) c749 (by decide +kernel) (by norm_num)
theorem c1017 : a 1017 = 183 :=
  chain 817 1017 200 1203 183 (by norm_num) (by norm_num) c817 (by decide +kernel) (by norm_num)
theorem c1115 : a 1115 = 1151 :=
  chain 1017 1115 98 183 1151 (by norm_num) (by norm_num) c1017 (by decide +kernel) (by norm_num)
theorem c1351 : a 1351 = 2463 :=
  chain 1115 1351 236 1151 2463 (by norm_num) (by norm_num) c1115 (by decide +kernel) (by norm_num)
theorem c1383 : a 1383 = 2719 :=
  chain 1351 1383 32 2463 2719 (by norm_num) (by norm_num) c1351 (by decide +kernel) (by norm_num)
theorem c1437 : a 1437 = 1243 :=
  chain 1383 1437 54 2719 1243 (by norm_num) (by norm_num) c1383 (by decide +kernel) (by norm_num)
theorem c1681 : a 1681 = 2827 :=
  chain 1437 1681 244 1243 2827 (by norm_num) (by norm_num) c1437 (by decide +kernel) (by norm_num)
theorem c1773 : a 1773 = 59 :=
  chain 1681 1773 92 2827 59 (by norm_num) (by norm_num) c1681 (by decide +kernel) (by norm_num)
theorem c1861 : a 1861 = 1379 :=
  chain 1773 1861 88 59 1379 (by norm_num) (by norm_num) c1773 (by decide +kernel) (by norm_num)
theorem c2003 : a 2003 = 719 :=
  chain 1861 2003 142 1379 719 (by norm_num) (by norm_num) c1861 (by decide +kernel) (by norm_num)
theorem c2009 : a 2009 = 323 :=
  chain 2003 2009 6 719 323 (by norm_num) (by norm_num) c2003 (by decide +kernel) (by norm_num)
theorem c2227 : a 2227 = 583 :=
  chain 2009 2227 218 323 583 (by norm_num) (by norm_num) c2009 (by decide +kernel) (by norm_num)
theorem c3823 : a 3823 = 4351 :=
  chain 2227 3823 1596 583 4351 (by norm_num) (by norm_num) c2227 (by decide +kernel) (by norm_num)
theorem c4267 : a 4267 = 1927 :=
  chain 3823 4267 444 4351 1927 (by norm_num) (by norm_num) c3823 (by decide +kernel) (by norm_num)
theorem c4723 : a 4723 = 3703 :=
  chain 4267 4723 456 1927 3703 (by norm_num) (by norm_num) c4267 (by decide +kernel) (by norm_num)
theorem c4751 : a 4751 = 8639 :=
  chain 4723 4751 28 3703 8639 (by norm_num) (by norm_num) c4723 (by decide +kernel) (by norm_num)
theorem c4845 : a 4845 = 9347 :=
  chain 4751 4845 94 8639 9347 (by norm_num) (by norm_num) c4751 (by decide +kernel) (by norm_num)
theorem c4855 : a 4855 = 8815 :=
  chain 4845 4855 10 9347 8815 (by norm_num) (by norm_num) c4845 (by decide +kernel) (by norm_num)
theorem c5091 : a 5091 = 3479 :=
  chain 4855 5091 236 8815 3479 (by norm_num) (by norm_num) c4855 (by decide +kernel) (by norm_num)
theorem c6875 : a 6875 = 11271 :=
  chain 5091 6875 1784 3479 11271 (by norm_num) (by norm_num) c5091 (by decide +kernel) (by norm_num)
theorem c7325 : a 7325 = 2467 :=
  chain 6875 7325 450 11271 2467 (by norm_num) (by norm_num) c6875 (by decide +kernel) (by norm_num)
theorem c9139 : a 9139 = 10327 :=
  chain 7325 9139 1814 2467 10327 (by norm_num) (by norm_num) c7325 (by decide +kernel) (by norm_num)
theorem c9509 : a 9509 = 11891 :=
  chain 9139 9509 370 10327 11891 (by norm_num) (by norm_num) c9139 (by decide +kernel) (by norm_num)
theorem c10459 : a 10459 = 17671 :=
  chain 9509 10459 950 11891 17671 (by norm_num) (by norm_num) c9509 (by decide +kernel) (by norm_num)
theorem c12055 : a 12055 = 9615 :=
  chain 10459 12055 1596 17671 9615 (by norm_num) (by norm_num) c10459 (by decide +kernel) (by norm_num)
theorem c14055 : a 14055 = 6187 :=
  chain 12055 14055 2000 9615 6187 (by norm_num) (by norm_num) c12055 (by decide +kernel) (by norm_num)
theorem c15249 : a 15249 = 21083 :=
  chain 14055 15249 1194 6187 21083 (by norm_num) (by norm_num) c14055 (by decide +kernel) (by norm_num)
theorem c15329 : a 15329 = 5115 :=
  chain 15249 15329 80 21083 5115 (by norm_num) (by norm_num) c15249 (by decide +kernel) (by norm_num)
theorem c16441 : a 16441 = 20235 :=
  chain 15329 16441 1112 5115 20235 (by norm_num) (by norm_num) c15329 (by decide +kernel) (by norm_num)
theorem c18441 : a 18441 = 24797 :=
  chain 16441 18441 2000 20235 24797 (by norm_num) (by norm_num) c16441 (by decide +kernel) (by norm_num)
theorem c20253 : a 20253 = 11587 :=
  chain 18441 20253 1812 24797 11587 (by norm_num) (by norm_num) c18441 (by decide +kernel) (by norm_num)
theorem c22253 : a 22253 = 6989 :=
  chain 20253 22253 2000 11587 6989 (by norm_num) (by norm_num) c20253 (by decide +kernel) (by norm_num)
theorem c24253 : a 24253 = 31711 :=
  chain 22253 24253 2000 6989 31711 (by norm_num) (by norm_num) c22253 (by decide +kernel) (by norm_num)
theorem c26253 : a 26253 = 12601 :=
  chain 24253 26253 2000 31711 12601 (by norm_num) (by norm_num) c24253 (by decide +kernel) (by norm_num)
theorem c28253 : a 28253 = 6685 :=
  chain 26253 28253 2000 12601 6685 (by norm_num) (by norm_num) c26253 (by decide +kernel) (by norm_num)
theorem c30253 : a 30253 = 34153 :=
  chain 28253 30253 2000 6685 34153 (by norm_num) (by norm_num) c28253 (by decide +kernel) (by norm_num)
theorem c32253 : a 32253 = 60213 :=
  chain 30253 32253 2000 34153 60213 (by norm_num) (by norm_num) c30253 (by decide +kernel) (by norm_num)
theorem c34253 : a 34253 = 8451 :=
  chain 32253 34253 2000 60213 8451 (by norm_num) (by norm_num) c32253 (by decide +kernel) (by norm_num)
theorem c36253 : a 36253 = 50229 :=
  chain 34253 36253 2000 8451 50229 (by norm_num) (by norm_num) c34253 (by decide +kernel) (by norm_num)
theorem c38253 : a 38253 = 44111 :=
  chain 36253 38253 2000 50229 44111 (by norm_num) (by norm_num) c36253 (by decide +kernel) (by norm_num)
theorem c40253 : a 40253 = 71211 :=
  chain 38253 40253 2000 44111 71211 (by norm_num) (by norm_num) c38253 (by decide +kernel) (by norm_num)
theorem c42253 : a 42253 = 705 :=
  chain 40253 42253 2000 71211 705 (by norm_num) (by norm_num) c40253 (by decide +kernel) (by norm_num)
theorem c44253 : a 44253 = 80639 :=
  chain 42253 44253 2000 705 80639 (by norm_num) (by norm_num) c42253 (by decide +kernel) (by norm_num)
theorem c46253 : a 46253 = 45943 :=
  chain 44253 46253 2000 80639 45943 (by norm_num) (by norm_num) c44253 (by decide +kernel) (by norm_num)
theorem c48253 : a 48253 = 69501 :=
  chain 46253 48253 2000 45943 69501 (by norm_num) (by norm_num) c46253 (by decide +kernel) (by norm_num)
theorem c50253 : a 50253 = 91353 :=
  chain 48253 50253 2000 69501 91353 (by norm_num) (by norm_num) c48253 (by decide +kernel) (by norm_num)
theorem c52253 : a 52253 = 77527 :=
  chain 50253 52253 2000 91353 77527 (by norm_num) (by norm_num) c50253 (by decide +kernel) (by norm_num)
theorem c54253 : a 54253 = 38243 :=
  chain 52253 54253 2000 77527 38243 (by norm_num) (by norm_num) c52253 (by decide +kernel) (by norm_num)
theorem c56253 : a 56253 = 91203 :=
  chain 54253 56253 2000 38243 91203 (by norm_num) (by norm_num) c54253 (by decide +kernel) (by norm_num)
theorem c58253 : a 58253 = 1567 :=
  chain 56253 58253 2000 91203 1567 (by norm_num) (by norm_num) c56253 (by decide +kernel) (by norm_num)
theorem c60253 : a 60253 = 81569 :=
  chain 58253 60253 2000 1567 81569 (by norm_num) (by norm_num) c58253 (by decide +kernel) (by norm_num)
theorem c62253 : a 62253 = 61723 :=
  chain 60253 62253 2000 81569 61723 (by norm_num) (by norm_num) c60253 (by decide +kernel) (by norm_num)
theorem c64253 : a 64253 = 67727 :=
  chain 62253 64253 2000 61723 67727 (by norm_num) (by norm_num) c62253 (by decide +kernel) (by norm_num)
theorem c66253 : a 66253 = 4503 :=
  chain 64253 66253 2000 67727 4503 (by norm_num) (by norm_num) c64253 (by decide +kernel) (by norm_num)
theorem c68253 : a 68253 = 130965 :=
  chain 66253 68253 2000 4503 130965 (by norm_num) (by norm_num) c66253 (by decide +kernel) (by norm_num)
theorem c70253 : a 70253 = 6149 :=
  chain 68253 70253 2000 130965 6149 (by norm_num) (by norm_num) c68253 (by decide +kernel) (by norm_num)
theorem c72253 : a 72253 = 36741 :=
  chain 70253 72253 2000 6149 36741 (by norm_num) (by norm_num) c70253 (by decide +kernel) (by norm_num)
theorem c74253 : a 74253 = 22247 :=
  chain 72253 74253 2000 36741 22247 (by norm_num) (by norm_num) c72253 (by decide +kernel) (by norm_num)
theorem c76253 : a 76253 = 101921 :=
  chain 74253 76253 2000 22247 101921 (by norm_num) (by norm_num) c74253 (by decide +kernel) (by norm_num)
theorem c78253 : a 78253 = 135457 :=
  chain 76253 78253 2000 101921 135457 (by norm_num) (by norm_num) c76253 (by decide +kernel) (by norm_num)
theorem c80253 : a 80253 = 73815 :=
  chain 78253 80253 2000 135457 73815 (by norm_num) (by norm_num) c78253 (by decide +kernel) (by norm_num)
theorem c82253 : a 82253 = 38253 :=
  chain 80253 82253 2000 73815 38253 (by norm_num) (by norm_num) c80253 (by decide +kernel) (by norm_num)
theorem c84253 : a 84253 = 50335 :=
  chain 82253 84253 2000 38253 50335 (by norm_num) (by norm_num) c82253 (by decide +kernel) (by norm_num)
theorem c86253 : a 86253 = 130403 :=
  chain 84253 86253 2000 50335 130403 (by norm_num) (by norm_num) c84253 (by decide +kernel) (by norm_num)
theorem c88253 : a 88253 = 138903 :=
  chain 86253 88253 2000 130403 138903 (by norm_num) (by norm_num) c86253 (by decide +kernel) (by norm_num)
theorem c90253 : a 90253 = 172927 :=
  chain 88253 90253 2000 138903 172927 (by norm_num) (by norm_num) c88253 (by decide +kernel) (by norm_num)
theorem c92253 : a 92253 = 83045 :=
  chain 90253 92253 2000 172927 83045 (by norm_num) (by norm_num) c90253 (by decide +kernel) (by norm_num)
theorem c94253 : a 94253 = 22373 :=
  chain 92253 94253 2000 83045 22373 (by norm_num) (by norm_num) c92253 (by decide +kernel) (by norm_num)
theorem c96253 : a 96253 = 121125 :=
  chain 94253 96253 2000 22373 121125 (by norm_num) (by norm_num) c94253 (by decide +kernel) (by norm_num)
theorem c98253 : a 98253 = 171545 :=
  chain 96253 98253 2000 121125 171545 (by norm_num) (by norm_num) c96253 (by decide +kernel) (by norm_num)
theorem c100253 : a 100253 = 152127 :=
  chain 98253 100253 2000 171545 152127 (by norm_num) (by norm_num) c98253 (by decide +kernel) (by norm_num)
theorem c102253 : a 102253 = 25111 :=
  chain 100253 102253 2000 152127 25111 (by norm_num) (by norm_num) c100253 (by decide +kernel) (by norm_num)
theorem c104253 : a 104253 = 32381 :=
  chain 102253 104253 2000 25111 32381 (by norm_num) (by norm_num) c102253 (by decide +kernel) (by norm_num)
theorem c106253 : a 106253 = 60971 :=
  chain 104253 106253 2000 32381 60971 (by norm_num) (by norm_num) c104253 (by decide +kernel) (by norm_num)
theorem c108253 : a 108253 = 25933 :=
  chain 106253 108253 2000 60971 25933 (by norm_num) (by norm_num) c106253 (by decide +kernel) (by norm_num)
theorem c110253 : a 110253 = 127137 :=
  chain 108253 110253 2000 25933 127137 (by norm_num) (by norm_num) c108253 (by decide +kernel) (by norm_num)
theorem c112253 : a 112253 = 202565 :=
  chain 110253 112253 2000 127137 202565 (by norm_num) (by norm_num) c110253 (by decide +kernel) (by norm_num)
theorem c114253 : a 114253 = 218245 :=
  chain 112253 114253 2000 202565 218245 (by norm_num) (by norm_num) c112253 (by decide +kernel) (by norm_num)
theorem c116253 : a 116253 = 159479 :=
  chain 114253 116253 2000 218245 159479 (by norm_num) (by norm_num) c114253 (by decide +kernel) (by norm_num)
theorem c118253 : a 118253 = 80945 :=
  chain 116253 118253 2000 159479 80945 (by norm_num) (by norm_num) c116253 (by decide +kernel) (by norm_num)
theorem c120253 : a 120253 = 208871 :=
  chain 118253 120253 2000 80945 208871 (by norm_num) (by norm_num) c118253 (by decide +kernel) (by norm_num)
theorem c122253 : a 122253 = 183329 :=
  chain 120253 122253 2000 208871 183329 (by norm_num) (by norm_num) c120253 (by decide +kernel) (by norm_num)
theorem c124253 : a 124253 = 150163 :=
  chain 122253 124253 2000 183329 150163 (by norm_num) (by norm_num) c122253 (by decide +kernel) (by norm_num)
theorem c126253 : a 126253 = 220063 :=
  chain 124253 126253 2000 150163 220063 (by norm_num) (by norm_num) c124253 (by decide +kernel) (by norm_num)
theorem c128253 : a 128253 = 12247 :=
  chain 126253 128253 2000 220063 12247 (by norm_num) (by norm_num) c126253 (by decide +kernel) (by norm_num)
theorem c130253 : a 130253 = 231791 :=
  chain 128253 130253 2000 12247 231791 (by norm_num) (by norm_num) c128253 (by decide +kernel) (by norm_num)
theorem c132253 : a 132253 = 39661 :=
  chain 130253 132253 2000 231791 39661 (by norm_num) (by norm_num) c130253 (by decide +kernel) (by norm_num)
theorem c134253 : a 134253 = 109397 :=
  chain 132253 134253 2000 39661 109397 (by norm_num) (by norm_num) c132253 (by decide +kernel) (by norm_num)
theorem c136253 : a 136253 = 61655 :=
  chain 134253 136253 2000 109397 61655 (by norm_num) (by norm_num) c134253 (by decide +kernel) (by norm_num)
theorem c138253 : a 138253 = 265243 :=
  chain 136253 138253 2000 61655 265243 (by norm_num) (by norm_num) c136253 (by decide +kernel) (by norm_num)
theorem c140253 : a 140253 = 221169 :=
  chain 138253 140253 2000 265243 221169 (by norm_num) (by norm_num) c138253 (by decide +kernel) (by norm_num)
theorem c142253 : a 142253 = 54995 :=
  chain 140253 142253 2000 221169 54995 (by norm_num) (by norm_num) c140253 (by decide +kernel) (by norm_num)
theorem c144253 : a 144253 = 53819 :=
  chain 142253 144253 2000 54995 53819 (by norm_num) (by norm_num) c142253 (by decide +kernel) (by norm_num)
theorem c146253 : a 146253 = 265197 :=
  chain 144253 146253 2000 53819 265197 (by norm_num) (by norm_num) c144253 (by decide +kernel) (by norm_num)
theorem c148253 : a 148253 = 199071 :=
  chain 146253 148253 2000 265197 199071 (by norm_num) (by norm_num) c146253 (by decide +kernel) (by norm_num)
theorem c150253 : a 150253 = 277323 :=
  chain 148253 150253 2000 199071 277323 (by norm_num) (by norm_num) c148253 (by decide +kernel) (by norm_num)
theorem c152253 : a 152253 = 260401 :=
  chain 150253 152253 2000 277323 260401 (by norm_num) (by norm_num) c150253 (by decide +kernel) (by norm_num)
theorem c153957 : a 153957 = 215347 :=
  chain 152253 153957 1704 260401 215347 (by norm_num) (by norm_num) c152253 (by decide +kernel) (by norm_num)
theorem c155957 : a 155957 = 4633 :=
  chain 153957 155957 2000 215347 4633 (by norm_num) (by norm_num) c153957 (by decide +kernel) (by norm_num)
theorem c157957 : a 157957 = 284379 :=
  chain 155957 157957 2000 4633 284379 (by norm_num) (by norm_num) c155957 (by decide +kernel) (by norm_num)
theorem c159957 : a 159957 = 259867 :=
  chain 157957 159957 2000 284379 259867 (by norm_num) (by norm_num) c157957 (by decide +kernel) (by norm_num)
theorem c161957 : a 161957 = 178121 :=
  chain 159957 161957 2000 259867 178121 (by norm_num) (by norm_num) c159957 (by decide +kernel) (by norm_num)
theorem c163957 : a 163957 = 280431 :=
  chain 161957 163957 2000 178121 280431 (by norm_num) (by norm_num) c161957 (by decide +kernel) (by norm_num)
theorem c165957 : a 165957 = 66371 :=
  chain 163957 165957 2000 280431 66371 (by norm_num) (by norm_num) c163957 (by decide +kernel) (by norm_num)
theorem c167957 : a 167957 = 157949 :=
  chain 165957 167957 2000 66371 157949 (by norm_num) (by norm_num) c165957 (by decide +kernel) (by norm_num)
theorem c169957 : a 169957 = 333849 :=
  chain 167957 169957 2000 157949 333849 (by norm_num) (by norm_num) c167957 (by decide +kernel) (by norm_num)
theorem c171957 : a 171957 = 245393 :=
  chain 169957 171957 2000 333849 245393 (by norm_num) (by norm_num) c169957 (by decide +kernel) (by norm_num)
theorem c173957 : a 173957 = 203655 :=
  chain 171957 173957 2000 245393 203655 (by norm_num) (by norm_num) c171957 (by decide +kernel) (by norm_num)
theorem c175957 : a 175957 = 26279 :=
  chain 173957 175957 2000 203655 26279 (by norm_num) (by norm_num) c173957 (by decide +kernel) (by norm_num)
theorem c177957 : a 177957 = 284471 :=
  chain 175957 177957 2000 26279 284471 (by norm_num) (by norm_num) c175957 (by decide +kernel) (by norm_num)
theorem c179957 : a 179957 = 336845 :=
  chain 177957 179957 2000 284471 336845 (by norm_num) (by norm_num) c177957 (by decide +kernel) (by norm_num)
theorem c181957 : a 181957 = 56741 :=
  chain 179957 181957 2000 336845 56741 (by norm_num) (by norm_num) c179957 (by decide +kernel) (by norm_num)
theorem c183957 : a 183957 = 85543 :=
  chain 181957 183957 2000 56741 85543 (by norm_num) (by norm_num) c181957 (by decide +kernel) (by norm_num)
theorem c185957 : a 185957 = 364645 :=
  chain 183957 185957 2000 85543 364645 (by norm_num) (by norm_num) c183957 (by decide +kernel) (by norm_num)
theorem c187957 : a 187957 = 239783 :=
  chain 185957 187957 2000 364645 239783 (by norm_num) (by norm_num) c185957 (by decide +kernel) (by norm_num)
theorem c189957 : a 189957 = 191703 :=
  chain 187957 189957 2000 239783 191703 (by norm_num) (by norm_num) c187957 (by decide +kernel) (by norm_num)
theorem c191957 : a 191957 = 355553 :=
  chain 189957 191957 2000 191703 355553 (by norm_num) (by norm_num) c189957 (by decide +kernel) (by norm_num)
theorem c193957 : a 193957 = 218763 :=
  chain 191957 193957 2000 355553 218763 (by norm_num) (by norm_num) c191957 (by decide +kernel) (by norm_num)
theorem c195957 : a 195957 = 9491 :=
  chain 193957 195957 2000 218763 9491 (by norm_num) (by norm_num) c193957 (by decide +kernel) (by norm_num)
theorem c197957 : a 197957 = 6693 :=
  chain 195957 197957 2000 9491 6693 (by norm_num) (by norm_num) c195957 (by decide +kernel) (by norm_num)
theorem c199957 : a 199957 = 231547 :=
  chain 197957 199957 2000 6693 231547 (by norm_num) (by norm_num) c197957 (by decide +kernel) (by norm_num)
theorem c201957 : a 201957 = 362717 :=
  chain 199957 201957 2000 231547 362717 (by norm_num) (by norm_num) c199957 (by decide +kernel) (by norm_num)
theorem c203957 : a 203957 = 273313 :=
  chain 201957 203957 2000 362717 273313 (by norm_num) (by norm_num) c201957 (by decide +kernel) (by norm_num)
theorem c205957 : a 205957 = 35419 :=
  chain 203957 205957 2000 273313 35419 (by norm_num) (by norm_num) c203957 (by decide +kernel) (by norm_num)
theorem c207957 : a 207957 = 288043 :=
  chain 205957 207957 2000 35419 288043 (by norm_num) (by norm_num) c205957 (by decide +kernel) (by norm_num)
theorem c209957 : a 209957 = 235955 :=
  chain 207957 209957 2000 288043 235955 (by norm_num) (by norm_num) c207957 (by decide +kernel) (by norm_num)
theorem c211957 : a 211957 = 350815 :=
  chain 209957 211957 2000 235955 350815 (by norm_num) (by norm_num) c209957 (by decide +kernel) (by norm_num)
theorem c213957 : a 213957 = 65297 :=
  chain 211957 213957 2000 350815 65297 (by norm_num) (by norm_num) c211957 (by decide +kernel) (by norm_num)
theorem c215957 : a 215957 = 34461 :=
  chain 213957 215957 2000 65297 34461 (by norm_num) (by norm_num) c213957 (by decide +kernel) (by norm_num)
theorem c217957 : a 217957 = 305715 :=
  chain 215957 217957 2000 34461 305715 (by norm_num) (by norm_num) c215957 (by decide +kernel) (by norm_num)
theorem c219957 : a 219957 = 212385 :=
  chain 217957 219957 2000 305715 212385 (by norm_num) (by norm_num) c217957 (by decide +kernel) (by norm_num)
theorem c221957 : a 221957 = 361331 :=
  chain 219957 221957 2000 212385 361331 (by norm_num) (by norm_num) c219957 (by decide +kernel) (by norm_num)
theorem c223957 : a 223957 = 181097 :=
  chain 221957 223957 2000 361331 181097 (by norm_num) (by norm_num) c221957 (by decide +kernel) (by norm_num)
theorem c225957 : a 225957 = 383649 :=
  chain 223957 225957 2000 181097 383649 (by norm_num) (by norm_num) c223957 (by decide +kernel) (by norm_num)
theorem c227957 : a 227957 = 130579 :=
  chain 225957 227957 2000 383649 130579 (by norm_num) (by norm_num) c225957 (by decide +kernel) (by norm_num)
theorem c229957 : a 229957 = 33419 :=
  chain 227957 229957 2000 130579 33419 (by norm_num) (by norm_num) c227957 (by decide +kernel) (by norm_num)
theorem c231957 : a 231957 = 148369 :=
  chain 229957 231957 2000 33419 148369 (by norm_num) (by norm_num) c229957 (by decide +kernel) (by norm_num)
theorem c233957 : a 233957 = 355479 :=
  chain 231957 233957 2000 148369 355479 (by norm_num) (by norm_num) c231957 (by decide +kernel) (by norm_num)
theorem c235957 : a 235957 = 62339 :=
  chain 233957 235957 2000 355479 62339 (by norm_num) (by norm_num) c233957 (by decide +kernel) (by norm_num)
theorem c237957 : a 237957 = 401519 :=
  chain 235957 237957 2000 62339 401519 (by norm_num) (by norm_num) c235957 (by decide +kernel) (by norm_num)
theorem c239957 : a 239957 = 212883 :=
  chain 237957 239957 2000 401519 212883 (by norm_num) (by norm_num) c237957 (by decide +kernel) (by norm_num)
theorem c241957 : a 241957 = 343193 :=
  chain 239957 241957 2000 212883 343193 (by norm_num) (by norm_num) c239957 (by decide +kernel) (by norm_num)
theorem c243957 : a 243957 = 389397 :=
  chain 241957 243957 2000 343193 389397 (by norm_num) (by norm_num) c241957 (by decide +kernel) (by norm_num)
theorem c245957 : a 245957 = 422329 :=
  chain 243957 245957 2000 389397 422329 (by norm_num) (by norm_num) c243957 (by decide +kernel) (by norm_num)
theorem c247957 : a 247957 = 76521 :=
  chain 245957 247957 2000 422329 76521 (by norm_num) (by norm_num) c245957 (by decide +kernel) (by norm_num)
theorem c249957 : a 249957 = 359001 :=
  chain 247957 249957 2000 76521 359001 (by norm_num) (by norm_num) c247957 (by decide +kernel) (by norm_num)
theorem c251957 : a 251957 = 305059 :=
  chain 249957 251957 2000 359001 305059 (by norm_num) (by norm_num) c249957 (by decide +kernel) (by norm_num)
theorem c253957 : a 253957 = 249849 :=
  chain 251957 253957 2000 305059 249849 (by norm_num) (by norm_num) c251957 (by decide +kernel) (by norm_num)
theorem c255957 : a 255957 = 99159 :=
  chain 253957 255957 2000 249849 99159 (by norm_num) (by norm_num) c253957 (by decide +kernel) (by norm_num)
theorem c257957 : a 257957 = 194011 :=
  chain 255957 257957 2000 99159 194011 (by norm_num) (by norm_num) c255957 (by decide +kernel) (by norm_num)
theorem c259957 : a 259957 = 50127 :=
  chain 257957 259957 2000 194011 50127 (by norm_num) (by norm_num) c257957 (by decide +kernel) (by norm_num)
theorem c261957 : a 261957 = 191287 :=
  chain 259957 261957 2000 50127 191287 (by norm_num) (by norm_num) c259957 (by decide +kernel) (by norm_num)
theorem c263957 : a 263957 = 241071 :=
  chain 261957 263957 2000 191287 241071 (by norm_num) (by norm_num) c261957 (by decide +kernel) (by norm_num)
theorem c265957 : a 265957 = 153465 :=
  chain 263957 265957 2000 241071 153465 (by norm_num) (by norm_num) c263957 (by decide +kernel) (by norm_num)
theorem c267957 : a 267957 = 34281 :=
  chain 265957 267957 2000 153465 34281 (by norm_num) (by norm_num) c265957 (by decide +kernel) (by norm_num)
theorem c269957 : a 269957 = 120669 :=
  chain 267957 269957 2000 34281 120669 (by norm_num) (by norm_num) c267957 (by decide +kernel) (by norm_num)
theorem c271957 : a 271957 = 212587 :=
  chain 269957 271957 2000 120669 212587 (by norm_num) (by norm_num) c269957 (by decide +kernel) (by norm_num)
theorem c273957 : a 273957 = 421469 :=
  chain 271957 273957 2000 212587 421469 (by norm_num) (by norm_num) c271957 (by decide +kernel) (by norm_num)
theorem c275957 : a 275957 = 216965 :=
  chain 273957 275957 2000 421469 216965 (by norm_num) (by norm_num) c273957 (by decide +kernel) (by norm_num)
theorem c277957 : a 277957 = 55613 :=
  chain 275957 277957 2000 216965 55613 (by norm_num) (by norm_num) c275957 (by decide +kernel) (by norm_num)
theorem c279957 : a 279957 = 126265 :=
  chain 277957 279957 2000 55613 126265 (by norm_num) (by norm_num) c277957 (by decide +kernel) (by norm_num)
theorem c281957 : a 281957 = 323337 :=
  chain 279957 281957 2000 126265 323337 (by norm_num) (by norm_num) c279957 (by decide +kernel) (by norm_num)
theorem c283957 : a 283957 = 403669 :=
  chain 281957 283957 2000 323337 403669 (by norm_num) (by norm_num) c281957 (by decide +kernel) (by norm_num)
theorem c285957 : a 285957 = 201471 :=
  chain 283957 285957 2000 403669 201471 (by norm_num) (by norm_num) c283957 (by decide +kernel) (by norm_num)
theorem c287957 : a 287957 = 161503 :=
  chain 285957 287957 2000 201471 161503 (by norm_num) (by norm_num) c285957 (by decide +kernel) (by norm_num)
theorem c289957 : a 289957 = 491585 :=
  chain 287957 289957 2000 161503 491585 (by norm_num) (by norm_num) c287957 (by decide +kernel) (by norm_num)
theorem c291957 : a 291957 = 256401 :=
  chain 289957 291957 2000 491585 256401 (by norm_num) (by norm_num) c289957 (by decide +kernel) (by norm_num)
theorem c293957 : a 293957 = 240563 :=
  chain 291957 293957 2000 256401 240563 (by norm_num) (by norm_num) c291957 (by decide +kernel) (by norm_num)
theorem c295957 : a 295957 = 35373 :=
  chain 293957 295957 2000 240563 35373 (by norm_num) (by norm_num) c293957 (by decide +kernel) (by norm_num)
theorem c297957 : a 297957 = 453317 :=
  chain 295957 297957 2000 35373 453317 (by norm_num) (by norm_num) c295957 (by decide +kernel) (by norm_num)
theorem c299185 : a 299185 = 218779 :=
  chain 297957 299185 1228 453317 218779 (by norm_num) (by norm_num) c297957 (by decide +kernel) (by norm_num)
theorem c301185 : a 301185 = 486059 :=
  chain 299185 301185 2000 218779 486059 (by norm_num) (by norm_num) c299185 (by decide +kernel) (by norm_num)
theorem c303185 : a 303185 = 552379 :=
  chain 301185 303185 2000 486059 552379 (by norm_num) (by norm_num) c301185 (by decide +kernel) (by norm_num)
theorem c305185 : a 305185 = 548175 :=
  chain 303185 305185 2000 552379 548175 (by norm_num) (by norm_num) c303185 (by decide +kernel) (by norm_num)
theorem c307185 : a 307185 = 159959 :=
  chain 305185 307185 2000 548175 159959 (by norm_num) (by norm_num) c305185 (by decide +kernel) (by norm_num)
theorem c309185 : a 309185 = 353607 :=
  chain 307185 309185 2000 159959 353607 (by norm_num) (by norm_num) c307185 (by decide +kernel) (by norm_num)
theorem c311185 : a 311185 = 542367 :=
  chain 309185 311185 2000 353607 542367 (by norm_num) (by norm_num) c309185 (by decide +kernel) (by norm_num)
theorem c313185 : a 313185 = 39479 :=
  chain 311185 313185 2000 542367 39479 (by norm_num) (by norm_num) c311185 (by decide +kernel) (by norm_num)
theorem c315185 : a 315185 = 440397 :=
  chain 313185 315185 2000 39479 440397 (by norm_num) (by norm_num) c313185 (by decide +kernel) (by norm_num)
theorem c317185 : a 317185 = 629169 :=
  chain 315185 317185 2000 440397 629169 (by norm_num) (by norm_num) c315185 (by decide +kernel) (by norm_num)
theorem c319185 : a 319185 = 47289 :=
  chain 317185 319185 2000 629169 47289 (by norm_num) (by norm_num) c317185 (by decide +kernel) (by norm_num)
theorem c321185 : a 321185 = 332993 :=
  chain 319185 321185 2000 47289 332993 (by norm_num) (by norm_num) c319185 (by decide +kernel) (by norm_num)
theorem c323185 : a 323185 = 624099 :=
  chain 321185 323185 2000 332993 624099 (by norm_num) (by norm_num) c321185 (by decide +kernel) (by norm_num)
theorem c324057 : a 324057 = 95307 :=
  chain 323185 324057 872 624099 95307 (by norm_num) (by norm_num) c323185 (by decide +kernel) (by norm_num)

end Leaf208884

open Leaf208884 in
theorem OMA.solution : OMA.R_oeis_a208884_R1_H2_R2_H3_R1.H1 := by
  intro p h1 h2 hp h4
  interval_cases p
  · omega
  · omega
  · omega
  · exact absurd (by norm_num : Nat.Prime 307) hp
  · omega
  · omega
  · omega
  · exact absurd (by norm_num : Nat.Prime 311) hp
  · omega
  · omega
  · omega
  · exact ⟨1114, 4, by norm_num, by norm_num, by rw [show (2 * 1114 - 1 : ℕ) = 2227 by norm_num, c2227]; norm_num⟩
  · omega
  · omega
  · omega
  · exact ⟨931, 4, by norm_num, by norm_num, by rw [show (2 * 931 - 1 : ℕ) = 1861 by norm_num, c1861]; norm_num⟩
  · omega
  · omega
  · omega
  · exact ⟨676, 4, by norm_num, by norm_num, by rw [show (2 * 676 - 1 : ℕ) = 1351 by norm_num, c1351]; norm_num⟩
  · omega
  · omega
  · omega
  · exact ⟨2134, 5, by norm_num, by norm_num, by rw [show (2 * 2134 - 1 : ℕ) = 4267 by norm_num, c4267]; norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd (by norm_num : Nat.Prime 331) hp
  · omega
  · omega
  · omega
  · exact ⟨85, 1, by norm_num, by norm_num, by rw [show (2 * 85 - 1 : ℕ) = 169 by norm_num, c169]; norm_num⟩
  · omega
  · omega
  · omega
  · exact ⟨128, 1, by norm_num, by norm_num, by rw [show (2 * 128 - 1 : ℕ) = 255 by norm_num, c255]; norm_num⟩
  · omega
  · omega
  · omega
  · exact ⟨692, 4, by norm_num, by norm_num, by rw [show (2 * 692 - 1 : ℕ) = 1383 by norm_num, c1383]; norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd (by norm_num : Nat.Prime 347) hp
  · omega
  · omega
  · omega
  · exact ⟨224, 2, by norm_num, by norm_num, by rw [show (2 * 224 - 1 : ℕ) = 447 by norm_num, c447]; norm_num⟩
  · omega
  · omega
  · omega
  · exact ⟨409, 3, by norm_num, by norm_num, by rw [show (2 * 409 - 1 : ℕ) = 817 by norm_num, c817]; norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd (by norm_num : Nat.Prime 359) hp
  · omega
  · omega
  · omega
  · exact ⟨162029, 11, by norm_num, by norm_num, by rw [show (2 * 162029 - 1 : ℕ) = 324057 by norm_num, c324057]; norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd (by norm_num : Nat.Prime 367) hp
  · omega
  · omega
  · omega
  · exact ⟨230, 2, by norm_num, by norm_num, by rw [show (2 * 230 - 1 : ℕ) = 459 by norm_num, c459]; norm_num⟩
  · omega
  · omega
  · omega
  · exact ⟨1912, 5, by norm_num, by norm_num, by rw [show (2 * 1912 - 1 : ℕ) = 3823 by norm_num, c3823]; norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd (by norm_num : Nat.Prime 379) hp
  · omega
  · omega
  · omega
  · exact absurd (by norm_num : Nat.Prime 383) hp
  · omega
  · omega
  · omega
  · exact ⟨841, 4, by norm_num, by norm_num, by rw [show (2 * 841 - 1 : ℕ) = 1681 by norm_num, c1681]; norm_num⟩
  · omega
  · omega
  · omega
  · exact ⟨3438, 6, by norm_num, by norm_num, by rw [show (2 * 3438 - 1 : ℕ) = 6875 by norm_num, c6875]; norm_num⟩
  · omega
  · omega
  · omega
  · exact ⟨167, 1, by norm_num, by norm_num, by rw [show (2 * 167 - 1 : ℕ) = 333 by norm_num, c333]; norm_num⟩
  · omega
  · omega
  · omega
  · exact ⟨149593, 11, by norm_num, by norm_num, by rw [show (2 * 149593 - 1 : ℕ) = 299185 by norm_num, c299185]; norm_num⟩
  · omega
  · omega
  · omega
  · exact ⟨7625, 7, by norm_num, by norm_num, by rw [show (2 * 7625 - 1 : ℕ) = 15249 by norm_num, c15249]; norm_num⟩
  · omega
  · omega
  · omega
  · exact ⟨10127, 7, by norm_num, by norm_num, by rw [show (2 * 10127 - 1 : ℕ) = 20253 by norm_num, c20253]; norm_num⟩
  · omega
  · omega
  · omega
  · exact ⟨2362, 5, by norm_num, by norm_num, by rw [show (2 * 2362 - 1 : ℕ) = 4723 by norm_num, c4723]; norm_num⟩
  · omega
  · omega
  · omega
  · exact ⟨8221, 7, by norm_num, by norm_num, by rw [show (2 * 8221 - 1 : ℕ) = 16441 by norm_num, c16441]; norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd (by norm_num : Nat.Prime 419) hp
  · omega
  · omega
  · omega
  · exact ⟨558, 3, by norm_num, by norm_num, by rw [show (2 * 558 - 1 : ℕ) = 1115 by norm_num, c1115]; norm_num⟩
  · omega
  · omega
  · omega
  · exact ⟨2546, 5, by norm_num, by norm_num, by rw [show (2 * 2546 - 1 : ℕ) = 5091 by norm_num, c5091]; norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd (by norm_num : Nat.Prime 431) hp
  · omega
  · omega
  · omega
  · exact ⟨132, 1, by norm_num, by norm_num, by rw [show (2 * 132 - 1 : ℕ) = 263 by norm_num, c263]; norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd (by norm_num : Nat.Prime 439) hp
  · omega
  · omega
  · omega
  · exact absurd (by norm_num : Nat.Prime 443) hp
  · omega
  · omega
  · omega
  · exact ⟨4570, 6, by norm_num, by norm_num, by rw [show (2 * 4570 - 1 : ℕ) = 9139 by norm_num, c9139]; norm_num⟩
  · omega
  · omega
  · omega
  · exact ⟨887, 3, by norm_num, by norm_num, by rw [show (2 * 887 - 1 : ℕ) = 1773 by norm_num, c1773]; norm_num⟩
  · omega
  · omega
  · omega
  · exact ⟨141, 1, by norm_num, by norm_num, by rw [show (2 * 141 - 1 : ℕ) = 281 by norm_num, c281]; norm_num⟩
  · omega
  · omega
  · omega
  · exact ⟨248, 2, by norm_num, by norm_num, by rw [show (2 * 248 - 1 : ℕ) = 495 by norm_num, c495]; norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd (by norm_num : Nat.Prime 463) hp
  · omega
  · omega
  · omega
  · exact absurd (by norm_num : Nat.Prime 467) hp
  · omega
  · omega
  · omega
  · exact ⟨180, 1, by norm_num, by norm_num, by rw [show (2 * 180 - 1 : ℕ) = 359 by norm_num, c359]; norm_num⟩
  · omega
  · omega
  · omega
  · exact ⟨138, 1, by norm_num, by norm_num, by rw [show (2 * 138 - 1 : ℕ) = 275 by norm_num, c275]; norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd (by norm_num : Nat.Prime 479) hp
  · omega
  · omega
  · omega
  · exact ⟨4755, 6, by norm_num, by norm_num, by rw [show (2 * 4755 - 1 : ℕ) = 9509 by norm_num, c9509]; norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd (by norm_num : Nat.Prime 487) hp
  · omega
  · omega
  · omega
  · exact absurd (by norm_num : Nat.Prime 491) hp
  · omega
  · omega
  · omega
  · exact ⟨183, 1, by norm_num, by norm_num, by rw [show (2 * 183 - 1 : ℕ) = 365 by norm_num, c365]; norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd (by norm_num : Nat.Prime 499) hp
  · omega
  · omega
  · omega
  · exact absurd (by norm_num : Nat.Prime 503) hp
  · omega
  · omega
  · omega
  · exact ⟨157, 1, by norm_num, by norm_num, by rw [show (2 * 157 - 1 : ℕ) = 313 by norm_num, c313]; norm_num⟩
  · omega
  · omega
  · omega
  · exact ⟨76979, 10, by norm_num, by norm_num, by rw [show (2 * 76979 - 1 : ℕ) = 153957 by norm_num, c153957]; norm_num⟩
  · omega
  · omega
  · omega
  · exact ⟨719, 3, by norm_num, by norm_num, by rw [show (2 * 719 - 1 : ℕ) = 1437 by norm_num, c1437]; norm_num⟩
  · omega
  · omega
  · omega
  · exact ⟨206, 1, by norm_num, by norm_num, by rw [show (2 * 206 - 1 : ℕ) = 411 by norm_num, c411]; norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd (by norm_num : Nat.Prime 523) hp
  · omega
  · omega
  · omega
  · exact ⟨6028, 6, by norm_num, by norm_num, by rw [show (2 * 6028 - 1 : ℕ) = 12055 by norm_num, c12055]; norm_num⟩
  · omega
  · omega
  · omega
  · exact ⟨295, 2, by norm_num, by norm_num, by rw [show (2 * 295 - 1 : ℕ) = 589 by norm_num, c589]; norm_num⟩
  · omega
  · omega
  · omega
  · exact ⟨3663, 5, by norm_num, by norm_num, by rw [show (2 * 3663 - 1 : ℕ) = 7325 by norm_num, c7325]; norm_num⟩
  · omega
  · omega
  · omega
  · exact ⟨154, 1, by norm_num, by norm_num, by rw [show (2 * 154 - 1 : ℕ) = 307 by norm_num, c307]; norm_num⟩
  · omega
  · omega
  · omega
  · exact ⟨1005, 3, by norm_num, by norm_num, by rw [show (2 * 1005 - 1 : ℕ) = 2009 by norm_num, c2009]; norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd (by norm_num : Nat.Prime 547) hp
  · omega
  · omega
  · omega
  · exact ⟨160, 1, by norm_num, by norm_num, by rw [show (2 * 160 - 1 : ℕ) = 319 by norm_num, c319]; norm_num⟩
  · omega
  · omega
  · omega
  · exact ⟨509, 2, by norm_num, by norm_num, by rw [show (2 * 509 - 1 : ℕ) = 1017 by norm_num, c1017]; norm_num⟩
  · omega
  · omega
  · omega
  · exact ⟨7665, 6, by norm_num, by norm_num, by rw [show (2 * 7665 - 1 : ℕ) = 15329 by norm_num, c15329]; norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd (by norm_num : Nat.Prime 563) hp
  · omega
  · omega
  · omega
  · exact ⟨2376, 5, by norm_num, by norm_num, by rw [show (2 * 2376 - 1 : ℕ) = 4751 by norm_num, c4751]; norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd (by norm_num : Nat.Prime 571) hp
  · omega
  · omega
  · omega
  · exact ⟨300, 2, by norm_num, by norm_num, by rw [show (2 * 300 - 1 : ℕ) = 599 by norm_num, c599]; norm_num⟩
  · omega
  · omega
  · omega
  · exact ⟨2428, 5, by norm_num, by norm_num, by rw [show (2 * 2428 - 1 : ℕ) = 4855 by norm_num, c4855]; norm_num⟩
  · omega
  · omega
  · omega
  · exact ⟨375, 2, by norm_num, by norm_num, by rw [show (2 * 375 - 1 : ℕ) = 749 by norm_num, c749]; norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd (by norm_num : Nat.Prime 587) hp
  · omega
  · omega
  · omega
  · exact ⟨1002, 3, by norm_num, by norm_num, by rw [show (2 * 1002 - 1 : ℕ) = 2003 by norm_num, c2003]; norm_num⟩
  · omega
  · omega
  · omega
  · exact ⟨2423, 5, by norm_num, by norm_num, by rw [show (2 * 2423 - 1 : ℕ) = 4845 by norm_num, c4845]; norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd (by norm_num : Nat.Prime 599) hp
  · omega
  · omega
  · omega
  · exact ⟨5230, 6, by norm_num, by norm_num, by rw [show (2 * 5230 - 1 : ℕ) = 10459 by norm_num, c10459]; norm_num⟩
