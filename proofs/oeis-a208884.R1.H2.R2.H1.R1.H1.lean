import OMAReductions.R_oeis_a208884_R1_H2_R2_H1_R1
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

theorem c181 : a 181 = 341 :=
  chain 1 181 180 1 341 (by norm_num) (by norm_num) c1 (by decide +kernel) (by norm_num)
theorem c185 : a 185 = 361 :=
  chain 181 185 4 341 361 (by norm_num) (by norm_num) c181 (by decide +kernel) (by norm_num)
theorem c191 : a 191 = 237 :=
  chain 185 191 6 361 237 (by norm_num) (by norm_num) c185 (by decide +kernel) (by norm_num)
theorem c217 : a 217 = 281 :=
  chain 191 217 26 237 281 (by norm_num) (by norm_num) c191 (by decide +kernel) (by norm_num)
theorem c273 : a 273 = 245 :=
  chain 217 273 56 281 245 (by norm_num) (by norm_num) c217 (by decide +kernel) (by norm_num)
theorem c295 : a 295 = 185 :=
  chain 273 295 22 245 185 (by norm_num) (by norm_num) c273 (by decide +kernel) (by norm_num)
theorem c299 : a 299 = 493 :=
  chain 295 299 4 185 493 (by norm_num) (by norm_num) c295 (by decide +kernel) (by norm_num)
theorem c305 : a 305 = 309 :=
  chain 299 305 6 493 309 (by norm_num) (by norm_num) c299 (by decide +kernel) (by norm_num)
theorem c345 : a 345 = 281 :=
  chain 305 345 40 309 281 (by norm_num) (by norm_num) c305 (by decide +kernel) (by norm_num)
theorem c369 : a 369 = 77 :=
  chain 345 369 24 281 77 (by norm_num) (by norm_num) c345 (by decide +kernel) (by norm_num)
theorem c371 : a 371 = 409 :=
  chain 369 371 2 77 409 (by norm_num) (by norm_num) c369 (by decide +kernel) (by norm_num)
theorem c377 : a 377 = 177 :=
  chain 371 377 6 409 177 (by norm_num) (by norm_num) c371 (by decide +kernel) (by norm_num)
theorem c379 : a 379 = 467 :=
  chain 377 379 2 177 467 (by norm_num) (by norm_num) c377 (by decide +kernel) (by norm_num)
theorem c385 : a 385 = 209 :=
  chain 379 385 6 467 209 (by norm_num) (by norm_num) c379 (by decide +kernel) (by norm_num)
theorem c387 : a 387 = 491 :=
  chain 385 387 2 209 491 (by norm_num) (by norm_num) c385 (by decide +kernel) (by norm_num)
theorem c397 : a 397 = 221 :=
  chain 387 397 10 491 221 (by norm_num) (by norm_num) c387 (by decide +kernel) (by norm_num)
theorem c403 : a 403 = 365 :=
  chain 397 403 6 221 365 (by norm_num) (by norm_num) c397 (by decide +kernel) (by norm_num)
theorem c413 : a 413 = 519 :=
  chain 403 413 10 365 519 (by norm_num) (by norm_num) c403 (by decide +kernel) (by norm_num)
theorem c439 : a 439 = 635 :=
  chain 413 439 26 519 635 (by norm_num) (by norm_num) c413 (by decide +kernel) (by norm_num)
theorem c449 : a 449 = 351 :=
  chain 439 449 10 635 351 (by norm_num) (by norm_num) c439 (by decide +kernel) (by norm_num)
theorem c457 : a 457 = 209 :=
  chain 449 457 8 351 209 (by norm_num) (by norm_num) c449 (by decide +kernel) (by norm_num)
theorem c535 : a 535 = 779 :=
  chain 457 535 78 209 779 (by norm_num) (by norm_num) c457 (by decide +kernel) (by norm_num)
theorem c545 : a 545 = 999 :=
  chain 535 545 10 779 999 (by norm_num) (by norm_num) c535 (by decide +kernel) (by norm_num)
theorem c625 : a 625 = 575 :=
  chain 545 625 80 999 575 (by norm_num) (by norm_num) c545 (by decide +kernel) (by norm_num)
theorem c647 : a 647 = 307 :=
  chain 625 647 22 575 307 (by norm_num) (by norm_num) c625 (by decide +kernel) (by norm_num)
theorem c665 : a 665 = 895 :=
  chain 647 665 18 307 895 (by norm_num) (by norm_num) c647 (by decide +kernel) (by norm_num)
theorem c735 : a 735 = 923 :=
  chain 665 735 70 895 923 (by norm_num) (by norm_num) c665 (by decide +kernel) (by norm_num)
theorem c819 : a 819 = 355 :=
  chain 735 819 84 923 355 (by norm_num) (by norm_num) c735 (by decide +kernel) (by norm_num)
theorem c903 : a 903 = 1639 :=
  chain 819 903 84 355 1639 (by norm_num) (by norm_num) c819 (by decide +kernel) (by norm_num)
theorem c1175 : a 1175 = 711 :=
  chain 903 1175 272 1639 711 (by norm_num) (by norm_num) c903 (by decide +kernel) (by norm_num)
theorem c1325 : a 1325 = 939 :=
  chain 1175 1325 150 711 939 (by norm_num) (by norm_num) c1175 (by decide +kernel) (by norm_num)
theorem c1581 : a 1581 = 379 :=
  chain 1325 1581 256 939 379 (by norm_num) (by norm_num) c1325 (by decide +kernel) (by norm_num)
theorem c1959 : a 1959 = 1631 :=
  chain 1581 1959 378 379 1631 (by norm_num) (by norm_num) c1581 (by decide +kernel) (by norm_num)
theorem c2011 : a 2011 = 543 :=
  chain 1959 2011 52 1631 543 (by norm_num) (by norm_num) c1959 (by decide +kernel) (by norm_num)
theorem c2255 : a 2255 = 2511 :=
  chain 2011 2255 244 543 2511 (by norm_num) (by norm_num) c2011 (by decide +kernel) (by norm_num)
theorem c2315 : a 2315 = 1335 :=
  chain 2255 2315 60 2511 1335 (by norm_num) (by norm_num) c2255 (by decide +kernel) (by norm_num)
theorem c3517 : a 3517 = 6435 :=
  chain 2315 3517 1202 1335 6435 (by norm_num) (by norm_num) c2315 (by decide +kernel) (by norm_num)
theorem c3683 : a 3683 = 6487 :=
  chain 3517 3683 166 6435 6487 (by norm_num) (by norm_num) c3517 (by decide +kernel) (by norm_num)
theorem c4785 : a 4785 = 1595 :=
  chain 3683 4785 1102 6487 1595 (by norm_num) (by norm_num) c3683 (by decide +kernel) (by norm_num)
theorem c6785 : a 6785 = 5459 :=
  chain 4785 6785 2000 1595 5459 (by norm_num) (by norm_num) c4785 (by decide +kernel) (by norm_num)
theorem c7227 : a 7227 = 871 :=
  chain 6785 7227 442 5459 871 (by norm_num) (by norm_num) c6785 (by decide +kernel) (by norm_num)
theorem c8627 : a 8627 = 16087 :=
  chain 7227 8627 1400 871 16087 (by norm_num) (by norm_num) c7227 (by decide +kernel) (by norm_num)
theorem c8769 : a 8769 = 3643 :=
  chain 8627 8769 142 16087 3643 (by norm_num) (by norm_num) c8627 (by decide +kernel) (by norm_num)
theorem c9813 : a 9813 = 18835 :=
  chain 8769 9813 1044 3643 18835 (by norm_num) (by norm_num) c8769 (by decide +kernel) (by norm_num)
theorem c11813 : a 11813 = 19625 :=
  chain 9813 11813 2000 18835 19625 (by norm_num) (by norm_num) c9813 (by decide +kernel) (by norm_num)
theorem c13813 : a 13813 = 2391 :=
  chain 11813 13813 2000 19625 2391 (by norm_num) (by norm_num) c11813 (by decide +kernel) (by norm_num)
theorem c15813 : a 15813 = 4057 :=
  chain 13813 15813 2000 2391 4057 (by norm_num) (by norm_num) c13813 (by decide +kernel) (by norm_num)
theorem c17813 : a 17813 = 23607 :=
  chain 15813 17813 2000 4057 23607 (by norm_num) (by norm_num) c15813 (by decide +kernel) (by norm_num)
theorem c19813 : a 19813 = 14683 :=
  chain 17813 19813 2000 23607 14683 (by norm_num) (by norm_num) c17813 (by decide +kernel) (by norm_num)
theorem c21813 : a 21813 = 22521 :=
  chain 19813 21813 2000 14683 22521 (by norm_num) (by norm_num) c19813 (by decide +kernel) (by norm_num)
theorem c23813 : a 23813 = 23573 :=
  chain 21813 23813 2000 22521 23573 (by norm_num) (by norm_num) c21813 (by decide +kernel) (by norm_num)
theorem c25813 : a 25813 = 18623 :=
  chain 23813 25813 2000 23573 18623 (by norm_num) (by norm_num) c23813 (by decide +kernel) (by norm_num)
theorem c27813 : a 27813 = 16959 :=
  chain 25813 27813 2000 18623 16959 (by norm_num) (by norm_num) c25813 (by decide +kernel) (by norm_num)
theorem c29813 : a 29813 = 25663 :=
  chain 27813 29813 2000 16959 25663 (by norm_num) (by norm_num) c27813 (by decide +kernel) (by norm_num)
theorem c31479 : a 31479 = 6287 :=
  chain 29813 31479 1666 25663 6287 (by norm_num) (by norm_num) c29813 (by decide +kernel) (by norm_num)
theorem c33479 : a 33479 = 2341 :=
  chain 31479 33479 2000 6287 2341 (by norm_num) (by norm_num) c31479 (by decide +kernel) (by norm_num)
theorem c35479 : a 35479 = 52413 :=
  chain 33479 35479 2000 2341 52413 (by norm_num) (by norm_num) c33479 (by decide +kernel) (by norm_num)
theorem c37479 : a 37479 = 16359 :=
  chain 35479 37479 2000 52413 16359 (by norm_num) (by norm_num) c35479 (by decide +kernel) (by norm_num)
theorem c39479 : a 39479 = 12513 :=
  chain 37479 39479 2000 16359 12513 (by norm_num) (by norm_num) c37479 (by decide +kernel) (by norm_num)
theorem c41201 : a 41201 = 46363 :=
  chain 39479 41201 1722 12513 46363 (by norm_num) (by norm_num) c39479 (by decide +kernel) (by norm_num)
theorem c43201 : a 43201 = 2027 :=
  chain 41201 43201 2000 46363 2027 (by norm_num) (by norm_num) c41201 (by decide +kernel) (by norm_num)
theorem c45201 : a 45201 = 58333 :=
  chain 43201 45201 2000 2027 58333 (by norm_num) (by norm_num) c43201 (by decide +kernel) (by norm_num)
theorem c47201 : a 47201 = 70643 :=
  chain 45201 47201 2000 58333 70643 (by norm_num) (by norm_num) c45201 (by decide +kernel) (by norm_num)
theorem c49201 : a 49201 = 67533 :=
  chain 47201 49201 2000 70643 67533 (by norm_num) (by norm_num) c47201 (by decide +kernel) (by norm_num)
theorem c51201 : a 51201 = 49021 :=
  chain 49201 51201 2000 67533 49021 (by norm_num) (by norm_num) c49201 (by decide +kernel) (by norm_num)
theorem c53201 : a 53201 = 90317 :=
  chain 51201 53201 2000 49021 90317 (by norm_num) (by norm_num) c51201 (by decide +kernel) (by norm_num)
theorem c55201 : a 55201 = 40971 :=
  chain 53201 55201 2000 90317 40971 (by norm_num) (by norm_num) c53201 (by decide +kernel) (by norm_num)
theorem c57201 : a 57201 = 87923 :=
  chain 55201 57201 2000 40971 87923 (by norm_num) (by norm_num) c55201 (by decide +kernel) (by norm_num)
theorem c59201 : a 59201 = 83601 :=
  chain 57201 59201 2000 87923 83601 (by norm_num) (by norm_num) c57201 (by decide +kernel) (by norm_num)
theorem c61201 : a 61201 = 115323 :=
  chain 59201 61201 2000 83601 115323 (by norm_num) (by norm_num) c59201 (by decide +kernel) (by norm_num)
theorem c63201 : a 63201 = 106517 :=
  chain 61201 63201 2000 115323 106517 (by norm_num) (by norm_num) c61201 (by decide +kernel) (by norm_num)
theorem c65201 : a 65201 = 13133 :=
  chain 63201 65201 2000 106517 13133 (by norm_num) (by norm_num) c63201 (by decide +kernel) (by norm_num)
theorem c67201 : a 67201 = 44487 :=
  chain 65201 67201 2000 13133 44487 (by norm_num) (by norm_num) c65201 (by decide +kernel) (by norm_num)
theorem c69201 : a 69201 = 21391 :=
  chain 67201 69201 2000 44487 21391 (by norm_num) (by norm_num) c67201 (by decide +kernel) (by norm_num)
theorem c69609 : a 69609 = 6443 :=
  chain 69201 69609 408 21391 6443 (by norm_num) (by norm_num) c69201 (by decide +kernel) (by norm_num)
theorem c71609 : a 71609 = 5045 :=
  chain 69609 71609 2000 6443 5045 (by norm_num) (by norm_num) c69609 (by decide +kernel) (by norm_num)
theorem c73609 : a 73609 = 66639 :=
  chain 71609 73609 2000 5045 66639 (by norm_num) (by norm_num) c71609 (by decide +kernel) (by norm_num)
theorem c75609 : a 75609 = 55943 :=
  chain 73609 75609 2000 66639 55943 (by norm_num) (by norm_num) c73609 (by decide +kernel) (by norm_num)
theorem c77609 : a 77609 = 130387 :=
  chain 75609 77609 2000 55943 130387 (by norm_num) (by norm_num) c75609 (by decide +kernel) (by norm_num)
theorem c79609 : a 79609 = 51249 :=
  chain 77609 79609 2000 130387 51249 (by norm_num) (by norm_num) c77609 (by decide +kernel) (by norm_num)
theorem c81609 : a 81609 = 115989 :=
  chain 79609 81609 2000 51249 115989 (by norm_num) (by norm_num) c79609 (by decide +kernel) (by norm_num)
theorem c83609 : a 83609 = 47399 :=
  chain 81609 83609 2000 115989 47399 (by norm_num) (by norm_num) c81609 (by decide +kernel) (by norm_num)
theorem c85609 : a 85609 = 52599 :=
  chain 83609 85609 2000 47399 52599 (by norm_num) (by norm_num) c83609 (by decide +kernel) (by norm_num)
theorem c87609 : a 87609 = 139811 :=
  chain 85609 87609 2000 52599 139811 (by norm_num) (by norm_num) c85609 (by decide +kernel) (by norm_num)
theorem c89609 : a 89609 = 59391 :=
  chain 87609 89609 2000 139811 59391 (by norm_num) (by norm_num) c87609 (by decide +kernel) (by norm_num)
theorem c91609 : a 91609 = 32231 :=
  chain 89609 91609 2000 59391 32231 (by norm_num) (by norm_num) c89609 (by decide +kernel) (by norm_num)
theorem c93609 : a 93609 = 127921 :=
  chain 91609 93609 2000 32231 127921 (by norm_num) (by norm_num) c91609 (by decide +kernel) (by norm_num)
theorem c95609 : a 95609 = 129061 :=
  chain 93609 95609 2000 127921 129061 (by norm_num) (by norm_num) c93609 (by decide +kernel) (by norm_num)
theorem c97609 : a 97609 = 143763 :=
  chain 95609 97609 2000 129061 143763 (by norm_num) (by norm_num) c95609 (by decide +kernel) (by norm_num)
theorem c99609 : a 99609 = 151617 :=
  chain 97609 99609 2000 143763 151617 (by norm_num) (by norm_num) c97609 (by decide +kernel) (by norm_num)
theorem c101609 : a 101609 = 171147 :=
  chain 99609 101609 2000 151617 171147 (by norm_num) (by norm_num) c99609 (by decide +kernel) (by norm_num)
theorem c103609 : a 103609 = 29497 :=
  chain 101609 103609 2000 171147 29497 (by norm_num) (by norm_num) c101609 (by decide +kernel) (by norm_num)
theorem c105609 : a 105609 = 126617 :=
  chain 103609 105609 2000 29497 126617 (by norm_num) (by norm_num) c103609 (by decide +kernel) (by norm_num)
theorem c107609 : a 107609 = 182835 :=
  chain 105609 107609 2000 126617 182835 (by norm_num) (by norm_num) c105609 (by decide +kernel) (by norm_num)
theorem c109609 : a 109609 = 210271 :=
  chain 107609 109609 2000 182835 210271 (by norm_num) (by norm_num) c107609 (by decide +kernel) (by norm_num)
theorem c111609 : a 111609 = 83695 :=
  chain 109609 111609 2000 210271 83695 (by norm_num) (by norm_num) c109609 (by decide +kernel) (by norm_num)
theorem c113609 : a 113609 = 22743 :=
  chain 111609 113609 2000 83695 22743 (by norm_num) (by norm_num) c111609 (by decide +kernel) (by norm_num)
theorem c115609 : a 115609 = 197545 :=
  chain 113609 115609 2000 22743 197545 (by norm_num) (by norm_num) c113609 (by decide +kernel) (by norm_num)
theorem c117609 : a 117609 = 120519 :=
  chain 115609 117609 2000 197545 120519 (by norm_num) (by norm_num) c115609 (by decide +kernel) (by norm_num)
theorem c119609 : a 119609 = 215861 :=
  chain 117609 119609 2000 120519 215861 (by norm_num) (by norm_num) c117609 (by decide +kernel) (by norm_num)
theorem c121609 : a 121609 = 3935 :=
  chain 119609 121609 2000 215861 3935 (by norm_num) (by norm_num) c119609 (by decide +kernel) (by norm_num)
theorem c123609 : a 123609 = 37911 :=
  chain 121609 123609 2000 3935 37911 (by norm_num) (by norm_num) c121609 (by decide +kernel) (by norm_num)
theorem c125609 : a 125609 = 179163 :=
  chain 123609 125609 2000 37911 179163 (by norm_num) (by norm_num) c123609 (by decide +kernel) (by norm_num)
theorem c127609 : a 127609 = 2491 :=
  chain 125609 127609 2000 179163 2491 (by norm_num) (by norm_num) c125609 (by decide +kernel) (by norm_num)
theorem c129609 : a 129609 = 236859 :=
  chain 127609 129609 2000 2491 236859 (by norm_num) (by norm_num) c127609 (by decide +kernel) (by norm_num)
theorem c131609 : a 131609 = 204287 :=
  chain 129609 131609 2000 236859 204287 (by norm_num) (by norm_num) c129609 (by decide +kernel) (by norm_num)
theorem c133609 : a 133609 = 155869 :=
  chain 131609 133609 2000 204287 155869 (by norm_num) (by norm_num) c131609 (by decide +kernel) (by norm_num)
theorem c135609 : a 135609 = 141681 :=
  chain 133609 135609 2000 155869 141681 (by norm_num) (by norm_num) c133609 (by decide +kernel) (by norm_num)
theorem c137609 : a 137609 = 55959 :=
  chain 135609 137609 2000 141681 55959 (by norm_num) (by norm_num) c135609 (by decide +kernel) (by norm_num)
theorem c139609 : a 139609 = 95647 :=
  chain 137609 139609 2000 55959 95647 (by norm_num) (by norm_num) c137609 (by decide +kernel) (by norm_num)
theorem c141609 : a 141609 = 237245 :=
  chain 139609 141609 2000 95647 237245 (by norm_num) (by norm_num) c139609 (by decide +kernel) (by norm_num)
theorem c143609 : a 143609 = 264145 :=
  chain 141609 143609 2000 237245 264145 (by norm_num) (by norm_num) c141609 (by decide +kernel) (by norm_num)
theorem c145609 : a 145609 = 125741 :=
  chain 143609 145609 2000 264145 125741 (by norm_num) (by norm_num) c143609 (by decide +kernel) (by norm_num)
theorem c147609 : a 147609 = 46123 :=
  chain 145609 147609 2000 125741 46123 (by norm_num) (by norm_num) c145609 (by decide +kernel) (by norm_num)
theorem c149609 : a 149609 = 290277 :=
  chain 147609 149609 2000 46123 290277 (by norm_num) (by norm_num) c147609 (by decide +kernel) (by norm_num)
theorem c151609 : a 151609 = 75493 :=
  chain 149609 151609 2000 290277 75493 (by norm_num) (by norm_num) c149609 (by decide +kernel) (by norm_num)
theorem c153609 : a 153609 = 126461 :=
  chain 151609 153609 2000 75493 126461 (by norm_num) (by norm_num) c151609 (by decide +kernel) (by norm_num)
theorem c155609 : a 155609 = 66041 :=
  chain 153609 155609 2000 126461 66041 (by norm_num) (by norm_num) c153609 (by decide +kernel) (by norm_num)
theorem c157609 : a 157609 = 165957 :=
  chain 155609 157609 2000 66041 165957 (by norm_num) (by norm_num) c155609 (by decide +kernel) (by norm_num)
theorem c159609 : a 159609 = 15069 :=
  chain 157609 159609 2000 165957 15069 (by norm_num) (by norm_num) c157609 (by decide +kernel) (by norm_num)
theorem c161609 : a 161609 = 293351 :=
  chain 159609 161609 2000 15069 293351 (by norm_num) (by norm_num) c159609 (by decide +kernel) (by norm_num)
theorem c163609 : a 163609 = 294865 :=
  chain 161609 163609 2000 293351 294865 (by norm_num) (by norm_num) c161609 (by decide +kernel) (by norm_num)
theorem c165609 : a 165609 = 168127 :=
  chain 163609 165609 2000 294865 168127 (by norm_num) (by norm_num) c163609 (by decide +kernel) (by norm_num)
theorem c167609 : a 167609 = 190221 :=
  chain 165609 167609 2000 168127 190221 (by norm_num) (by norm_num) c165609 (by decide +kernel) (by norm_num)
theorem c169609 : a 169609 = 198749 :=
  chain 167609 169609 2000 190221 198749 (by norm_num) (by norm_num) c167609 (by decide +kernel) (by norm_num)
theorem c171609 : a 171609 = 230567 :=
  chain 169609 171609 2000 198749 230567 (by norm_num) (by norm_num) c169609 (by decide +kernel) (by norm_num)
theorem c173609 : a 173609 = 257541 :=
  chain 171609 173609 2000 230567 257541 (by norm_num) (by norm_num) c171609 (by decide +kernel) (by norm_num)
theorem c175609 : a 175609 = 209157 :=
  chain 173609 175609 2000 257541 209157 (by norm_num) (by norm_num) c173609 (by decide +kernel) (by norm_num)
theorem c177609 : a 177609 = 181303 :=
  chain 175609 177609 2000 209157 181303 (by norm_num) (by norm_num) c175609 (by decide +kernel) (by norm_num)
theorem c179609 : a 179609 = 47501 :=
  chain 177609 179609 2000 181303 47501 (by norm_num) (by norm_num) c177609 (by decide +kernel) (by norm_num)
theorem c181609 : a 181609 = 259369 :=
  chain 179609 181609 2000 47501 259369 (by norm_num) (by norm_num) c179609 (by decide +kernel) (by norm_num)
theorem c183609 : a 183609 = 99753 :=
  chain 181609 183609 2000 259369 99753 (by norm_num) (by norm_num) c181609 (by decide +kernel) (by norm_num)
theorem c185609 : a 185609 = 301345 :=
  chain 183609 185609 2000 99753 301345 (by norm_num) (by norm_num) c183609 (by decide +kernel) (by norm_num)
theorem c187609 : a 187609 = 198875 :=
  chain 185609 187609 2000 301345 198875 (by norm_num) (by norm_num) c185609 (by decide +kernel) (by norm_num)
theorem c189609 : a 189609 = 326835 :=
  chain 187609 189609 2000 198875 326835 (by norm_num) (by norm_num) c187609 (by decide +kernel) (by norm_num)
theorem c191609 : a 191609 = 779 :=
  chain 189609 191609 2000 326835 779 (by norm_num) (by norm_num) c189609 (by decide +kernel) (by norm_num)
theorem c193609 : a 193609 = 286815 :=
  chain 191609 193609 2000 779 286815 (by norm_num) (by norm_num) c191609 (by decide +kernel) (by norm_num)
theorem c195609 : a 195609 = 156435 :=
  chain 193609 195609 2000 286815 156435 (by norm_num) (by norm_num) c193609 (by decide +kernel) (by norm_num)
theorem c197609 : a 197609 = 163243 :=
  chain 195609 197609 2000 156435 163243 (by norm_num) (by norm_num) c195609 (by decide +kernel) (by norm_num)
theorem c199609 : a 199609 = 39387 :=
  chain 197609 199609 2000 163243 39387 (by norm_num) (by norm_num) c197609 (by decide +kernel) (by norm_num)
theorem c201609 : a 201609 = 40195 :=
  chain 199609 201609 2000 39387 40195 (by norm_num) (by norm_num) c199609 (by decide +kernel) (by norm_num)
theorem c203609 : a 203609 = 212851 :=
  chain 201609 203609 2000 40195 212851 (by norm_num) (by norm_num) c201609 (by decide +kernel) (by norm_num)
theorem c205609 : a 205609 = 353039 :=
  chain 203609 205609 2000 212851 353039 (by norm_num) (by norm_num) c203609 (by decide +kernel) (by norm_num)
theorem c207609 : a 207609 = 82153 :=
  chain 205609 207609 2000 353039 82153 (by norm_num) (by norm_num) c205609 (by decide +kernel) (by norm_num)
theorem c209609 : a 209609 = 153961 :=
  chain 207609 209609 2000 82153 153961 (by norm_num) (by norm_num) c207609 (by decide +kernel) (by norm_num)
theorem c211609 : a 211609 = 333437 :=
  chain 209609 211609 2000 153961 333437 (by norm_num) (by norm_num) c209609 (by decide +kernel) (by norm_num)
theorem c213609 : a 213609 = 152999 :=
  chain 211609 213609 2000 333437 152999 (by norm_num) (by norm_num) c211609 (by decide +kernel) (by norm_num)
theorem c215609 : a 215609 = 108647 :=
  chain 213609 215609 2000 152999 108647 (by norm_num) (by norm_num) c213609 (by decide +kernel) (by norm_num)
theorem c217609 : a 217609 = 23797 :=
  chain 215609 217609 2000 108647 23797 (by norm_num) (by norm_num) c215609 (by decide +kernel) (by norm_num)
theorem c219609 : a 219609 = 57799 :=
  chain 217609 219609 2000 23797 57799 (by norm_num) (by norm_num) c217609 (by decide +kernel) (by norm_num)
theorem c221609 : a 221609 = 73501 :=
  chain 219609 221609 2000 57799 73501 (by norm_num) (by norm_num) c219609 (by decide +kernel) (by norm_num)
theorem c223609 : a 223609 = 147527 :=
  chain 221609 223609 2000 73501 147527 (by norm_num) (by norm_num) c221609 (by decide +kernel) (by norm_num)
theorem c225609 : a 225609 = 430101 :=
  chain 223609 225609 2000 147527 430101 (by norm_num) (by norm_num) c223609 (by decide +kernel) (by norm_num)
theorem c227609 : a 227609 = 144301 :=
  chain 225609 227609 2000 430101 144301 (by norm_num) (by norm_num) c225609 (by decide +kernel) (by norm_num)
theorem c229609 : a 229609 = 410671 :=
  chain 227609 229609 2000 144301 410671 (by norm_num) (by norm_num) c227609 (by decide +kernel) (by norm_num)
theorem c231609 : a 231609 = 65869 :=
  chain 229609 231609 2000 410671 65869 (by norm_num) (by norm_num) c229609 (by decide +kernel) (by norm_num)
theorem c233609 : a 233609 = 115899 :=
  chain 231609 233609 2000 65869 115899 (by norm_num) (by norm_num) c231609 (by decide +kernel) (by norm_num)
theorem c235609 : a 235609 = 258799 :=
  chain 233609 235609 2000 115899 258799 (by norm_num) (by norm_num) c233609 (by decide +kernel) (by norm_num)
theorem c237609 : a 237609 = 113099 :=
  chain 235609 237609 2000 258799 113099 (by norm_num) (by norm_num) c235609 (by decide +kernel) (by norm_num)
theorem c239609 : a 239609 = 289733 :=
  chain 237609 239609 2000 113099 289733 (by norm_num) (by norm_num) c237609 (by decide +kernel) (by norm_num)
theorem c241609 : a 241609 = 223051 :=
  chain 239609 241609 2000 289733 223051 (by norm_num) (by norm_num) c239609 (by decide +kernel) (by norm_num)
theorem c243609 : a 243609 = 254013 :=
  chain 241609 243609 2000 223051 254013 (by norm_num) (by norm_num) c241609 (by decide +kernel) (by norm_num)
theorem c245609 : a 245609 = 422079 :=
  chain 243609 245609 2000 254013 422079 (by norm_num) (by norm_num) c243609 (by decide +kernel) (by norm_num)
theorem c247609 : a 247609 = 134727 :=
  chain 245609 247609 2000 422079 134727 (by norm_num) (by norm_num) c245609 (by decide +kernel) (by norm_num)
theorem c249609 : a 249609 = 103843 :=
  chain 247609 249609 2000 134727 103843 (by norm_num) (by norm_num) c247609 (by decide +kernel) (by norm_num)
theorem c251609 : a 251609 = 145151 :=
  chain 249609 251609 2000 103843 145151 (by norm_num) (by norm_num) c249609 (by decide +kernel) (by norm_num)
theorem c253609 : a 253609 = 143141 :=
  chain 251609 253609 2000 145151 143141 (by norm_num) (by norm_num) c251609 (by decide +kernel) (by norm_num)
theorem c255609 : a 255609 = 198481 :=
  chain 253609 255609 2000 143141 198481 (by norm_num) (by norm_num) c253609 (by decide +kernel) (by norm_num)
theorem c257609 : a 257609 = 322605 :=
  chain 255609 257609 2000 198481 322605 (by norm_num) (by norm_num) c255609 (by decide +kernel) (by norm_num)
theorem c259609 : a 259609 = 25833 :=
  chain 257609 259609 2000 322605 25833 (by norm_num) (by norm_num) c257609 (by decide +kernel) (by norm_num)
theorem c261609 : a 261609 = 249477 :=
  chain 259609 261609 2000 25833 249477 (by norm_num) (by norm_num) c259609 (by decide +kernel) (by norm_num)
theorem c263609 : a 263609 = 62945 :=
  chain 261609 263609 2000 249477 62945 (by norm_num) (by norm_num) c261609 (by decide +kernel) (by norm_num)
theorem c265609 : a 265609 = 212549 :=
  chain 263609 265609 2000 62945 212549 (by norm_num) (by norm_num) c263609 (by decide +kernel) (by norm_num)
theorem c267609 : a 267609 = 305679 :=
  chain 265609 267609 2000 212549 305679 (by norm_num) (by norm_num) c265609 (by decide +kernel) (by norm_num)
theorem c269609 : a 269609 = 332903 :=
  chain 267609 269609 2000 305679 332903 (by norm_num) (by norm_num) c267609 (by decide +kernel) (by norm_num)
theorem c271609 : a 271609 = 192277 :=
  chain 269609 271609 2000 332903 192277 (by norm_num) (by norm_num) c269609 (by decide +kernel) (by norm_num)
theorem c273609 : a 273609 = 380885 :=
  chain 271609 273609 2000 192277 380885 (by norm_num) (by norm_num) c271609 (by decide +kernel) (by norm_num)
theorem c275609 : a 275609 = 154165 :=
  chain 273609 275609 2000 380885 154165 (by norm_num) (by norm_num) c273609 (by decide +kernel) (by norm_num)
theorem c277609 : a 277609 = 152157 :=
  chain 275609 277609 2000 154165 152157 (by norm_num) (by norm_num) c275609 (by decide +kernel) (by norm_num)
theorem c279609 : a 279609 = 307731 :=
  chain 277609 279609 2000 152157 307731 (by norm_num) (by norm_num) c277609 (by decide +kernel) (by norm_num)
theorem c281609 : a 281609 = 133859 :=
  chain 279609 281609 2000 307731 133859 (by norm_num) (by norm_num) c279609 (by decide +kernel) (by norm_num)
theorem c283609 : a 283609 = 154963 :=
  chain 281609 283609 2000 133859 154963 (by norm_num) (by norm_num) c281609 (by decide +kernel) (by norm_num)
theorem c285609 : a 285609 = 15507 :=
  chain 283609 285609 2000 154963 15507 (by norm_num) (by norm_num) c283609 (by decide +kernel) (by norm_num)
theorem c287609 : a 287609 = 164113 :=
  chain 285609 287609 2000 15507 164113 (by norm_num) (by norm_num) c285609 (by decide +kernel) (by norm_num)
theorem c289609 : a 289609 = 344509 :=
  chain 287609 289609 2000 164113 344509 (by norm_num) (by norm_num) c287609 (by decide +kernel) (by norm_num)
theorem c291609 : a 291609 = 170651 :=
  chain 289609 291609 2000 344509 170651 (by norm_num) (by norm_num) c289609 (by decide +kernel) (by norm_num)
theorem c293609 : a 293609 = 91213 :=
  chain 291609 293609 2000 170651 91213 (by norm_num) (by norm_num) c291609 (by decide +kernel) (by norm_num)
theorem c295609 : a 295609 = 203233 :=
  chain 293609 295609 2000 91213 203233 (by norm_num) (by norm_num) c293609 (by decide +kernel) (by norm_num)
theorem c297609 : a 297609 = 470051 :=
  chain 295609 297609 2000 203233 470051 (by norm_num) (by norm_num) c295609 (by decide +kernel) (by norm_num)
theorem c299609 : a 299609 = 138363 :=
  chain 297609 299609 2000 470051 138363 (by norm_num) (by norm_num) c297609 (by decide +kernel) (by norm_num)
theorem c301609 : a 301609 = 406495 :=
  chain 299609 301609 2000 138363 406495 (by norm_num) (by norm_num) c299609 (by decide +kernel) (by norm_num)
theorem c303609 : a 303609 = 65183 :=
  chain 301609 303609 2000 406495 65183 (by norm_num) (by norm_num) c301609 (by decide +kernel) (by norm_num)
theorem c305609 : a 305609 = 174887 :=
  chain 303609 305609 2000 65183 174887 (by norm_num) (by norm_num) c303609 (by decide +kernel) (by norm_num)
theorem c307609 : a 307609 = 212841 :=
  chain 305609 307609 2000 174887 212841 (by norm_num) (by norm_num) c305609 (by decide +kernel) (by norm_num)
theorem c309609 : a 309609 = 584789 :=
  chain 307609 309609 2000 212841 584789 (by norm_num) (by norm_num) c307609 (by decide +kernel) (by norm_num)
theorem c311609 : a 311609 = 408973 :=
  chain 309609 311609 2000 584789 408973 (by norm_num) (by norm_num) c309609 (by decide +kernel) (by norm_num)
theorem c313609 : a 313609 = 319479 :=
  chain 311609 313609 2000 408973 319479 (by norm_num) (by norm_num) c311609 (by decide +kernel) (by norm_num)
theorem c315609 : a 315609 = 72653 :=
  chain 313609 315609 2000 319479 72653 (by norm_num) (by norm_num) c313609 (by decide +kernel) (by norm_num)
theorem c317609 : a 317609 = 613681 :=
  chain 315609 317609 2000 72653 613681 (by norm_num) (by norm_num) c315609 (by decide +kernel) (by norm_num)
theorem c319609 : a 319609 = 544165 :=
  chain 317609 319609 2000 613681 544165 (by norm_num) (by norm_num) c317609 (by decide +kernel) (by norm_num)
theorem c321609 : a 321609 = 356279 :=
  chain 319609 321609 2000 544165 356279 (by norm_num) (by norm_num) c319609 (by decide +kernel) (by norm_num)
theorem c323609 : a 323609 = 471047 :=
  chain 321609 323609 2000 356279 471047 (by norm_num) (by norm_num) c321609 (by decide +kernel) (by norm_num)
theorem c324355 : a 324355 = 209399 :=
  chain 323609 324355 746 471047 209399 (by norm_num) (by norm_num) c323609 (by decide +kernel) (by norm_num)
theorem c326355 : a 326355 = 622667 :=
  chain 324355 326355 2000 209399 622667 (by norm_num) (by norm_num) c324355 (by decide +kernel) (by norm_num)
theorem c328355 : a 328355 = 363355 :=
  chain 326355 328355 2000 622667 363355 (by norm_num) (by norm_num) c326355 (by decide +kernel) (by norm_num)
theorem c330355 : a 330355 = 155489 :=
  chain 328355 330355 2000 363355 155489 (by norm_num) (by norm_num) c328355 (by decide +kernel) (by norm_num)
theorem c332355 : a 332355 = 254263 :=
  chain 330355 332355 2000 155489 254263 (by norm_num) (by norm_num) c330355 (by decide +kernel) (by norm_num)
theorem c334355 : a 334355 = 641143 :=
  chain 332355 334355 2000 254263 641143 (by norm_num) (by norm_num) c332355 (by decide +kernel) (by norm_num)
theorem c336355 : a 336355 = 445195 :=
  chain 334355 336355 2000 641143 445195 (by norm_num) (by norm_num) c334355 (by decide +kernel) (by norm_num)
theorem c338355 : a 338355 = 517249 :=
  chain 336355 338355 2000 445195 517249 (by norm_num) (by norm_num) c336355 (by decide +kernel) (by norm_num)
theorem c340355 : a 340355 = 86071 :=
  chain 338355 340355 2000 517249 86071 (by norm_num) (by norm_num) c338355 (by decide +kernel) (by norm_num)
theorem c342355 : a 342355 = 133843 :=
  chain 340355 342355 2000 86071 133843 (by norm_num) (by norm_num) c340355 (by decide +kernel) (by norm_num)
theorem c344355 : a 344355 = 48421 :=
  chain 342355 344355 2000 133843 48421 (by norm_num) (by norm_num) c342355 (by decide +kernel) (by norm_num)
theorem c346355 : a 346355 = 14799 :=
  chain 344355 346355 2000 48421 14799 (by norm_num) (by norm_num) c344355 (by decide +kernel) (by norm_num)
theorem c348355 : a 348355 = 41139 :=
  chain 346355 348355 2000 14799 41139 (by norm_num) (by norm_num) c346355 (by decide +kernel) (by norm_num)
theorem c350355 : a 350355 = 124571 :=
  chain 348355 350355 2000 41139 124571 (by norm_num) (by norm_num) c348355 (by decide +kernel) (by norm_num)
theorem c352355 : a 352355 = 290689 :=
  chain 350355 352355 2000 124571 290689 (by norm_num) (by norm_num) c350355 (by decide +kernel) (by norm_num)
theorem c354355 : a 354355 = 594139 :=
  chain 352355 354355 2000 290689 594139 (by norm_num) (by norm_num) c352355 (by decide +kernel) (by norm_num)
theorem c356355 : a 356355 = 696295 :=
  chain 354355 356355 2000 594139 696295 (by norm_num) (by norm_num) c354355 (by decide +kernel) (by norm_num)
theorem c358355 : a 358355 = 279767 :=
  chain 356355 358355 2000 696295 279767 (by norm_num) (by norm_num) c356355 (by decide +kernel) (by norm_num)
theorem c360355 : a 360355 = 264735 :=
  chain 358355 360355 2000 279767 264735 (by norm_num) (by norm_num) c358355 (by decide +kernel) (by norm_num)
theorem c362355 : a 362355 = 500067 :=
  chain 360355 362355 2000 264735 500067 (by norm_num) (by norm_num) c360355 (by decide +kernel) (by norm_num)
theorem c364355 : a 364355 = 91327 :=
  chain 362355 364355 2000 500067 91327 (by norm_num) (by norm_num) c362355 (by decide +kernel) (by norm_num)
theorem c366355 : a 366355 = 31973 :=
  chain 364355 366355 2000 91327 31973 (by norm_num) (by norm_num) c364355 (by decide +kernel) (by norm_num)
theorem c368355 : a 368355 = 469301 :=
  chain 366355 368355 2000 31973 469301 (by norm_num) (by norm_num) c366355 (by decide +kernel) (by norm_num)
theorem c370355 : a 370355 = 92825 :=
  chain 368355 370355 2000 469301 92825 (by norm_num) (by norm_num) c368355 (by decide +kernel) (by norm_num)
theorem c372355 : a 372355 = 557809 :=
  chain 370355 372355 2000 92825 557809 (by norm_num) (by norm_num) c370355 (by decide +kernel) (by norm_num)
theorem c374355 : a 374355 = 691907 :=
  chain 372355 374355 2000 557809 691907 (by norm_num) (by norm_num) c372355 (by decide +kernel) (by norm_num)
theorem c376355 : a 376355 = 612395 :=
  chain 374355 376355 2000 691907 612395 (by norm_num) (by norm_num) c374355 (by decide +kernel) (by norm_num)
theorem c378355 : a 378355 = 141159 :=
  chain 376355 378355 2000 612395 141159 (by norm_num) (by norm_num) c376355 (by decide +kernel) (by norm_num)
theorem c380355 : a 380355 = 140655 :=
  chain 378355 380355 2000 141159 140655 (by norm_num) (by norm_num) c378355 (by decide +kernel) (by norm_num)
theorem c382355 : a 382355 = 322689 :=
  chain 380355 382355 2000 140655 322689 (by norm_num) (by norm_num) c380355 (by decide +kernel) (by norm_num)
theorem c384355 : a 384355 = 301139 :=
  chain 382355 384355 2000 322689 301139 (by norm_num) (by norm_num) c382355 (by decide +kernel) (by norm_num)
theorem c386355 : a 386355 = 354101 :=
  chain 384355 386355 2000 301139 354101 (by norm_num) (by norm_num) c384355 (by decide +kernel) (by norm_num)
theorem c388355 : a 388355 = 732733 :=
  chain 386355 388355 2000 354101 732733 (by norm_num) (by norm_num) c386355 (by decide +kernel) (by norm_num)
theorem c390355 : a 390355 = 132371 :=
  chain 388355 390355 2000 732733 132371 (by norm_num) (by norm_num) c388355 (by decide +kernel) (by norm_num)
theorem c392355 : a 392355 = 719239 :=
  chain 390355 392355 2000 132371 719239 (by norm_num) (by norm_num) c390355 (by decide +kernel) (by norm_num)
theorem c394355 : a 394355 = 671763 :=
  chain 392355 394355 2000 719239 671763 (by norm_num) (by norm_num) c392355 (by decide +kernel) (by norm_num)
theorem c394467 : a 394467 = 425527 :=
  chain 394355 394467 112 671763 425527 (by norm_num) (by norm_num) c394355 (by decide +kernel) (by norm_num)

end Leaf208884

open Leaf208884 in
theorem OMA.solution : OMA.R_oeis_a208884_R1_H2_R2_H1_R1.H1 := by
  intro p h1 h2 hp
  interval_cases p
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨190, 2, by norm_num, by norm_num, by rw [show (2 * 190 - 1 : ℕ) = 379 by norm_num, c379]; norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨96, 1, by norm_num, by norm_num, by rw [show (2 * 96 - 1 : ℕ) = 191 by norm_num, c191]; norm_num⟩
  · exact absurd hp (by norm_num)
  · exact ⟨225, 2, by norm_num, by norm_num, by rw [show (2 * 225 - 1 : ℕ) = 449 by norm_num, c449]; norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨194, 2, by norm_num, by norm_num, by rw [show (2 * 194 - 1 : ℕ) = 387 by norm_num, c387]; norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨4385, 6, by norm_num, by norm_num, by rw [show (2 * 4385 - 1 : ℕ) = 8769 by norm_num, c8769]; norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨207, 2, by norm_num, by norm_num, by rw [show (2 * 207 - 1 : ℕ) = 413 by norm_num, c413]; norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨980, 4, by norm_num, by norm_num, by rw [show (2 * 980 - 1 : ℕ) = 1959 by norm_num, c1959]; norm_num⟩
  · exact absurd hp (by norm_num)
  · exact ⟨2393, 5, by norm_num, by norm_num, by rw [show (2 * 2393 - 1 : ℕ) = 4785 by norm_num, c4785]; norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨91, 1, by norm_num, by norm_num, by rw [show (2 * 91 - 1 : ℕ) = 181 by norm_num, c181]; norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨109, 1, by norm_num, by norm_num, by rw [show (2 * 109 - 1 : ℕ) = 217 by norm_num, c217]; norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨93, 1, by norm_num, by norm_num, by rw [show (2 * 93 - 1 : ℕ) = 185 by norm_num, c185]; norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨1158, 4, by norm_num, by norm_num, by rw [show (2 * 1158 - 1 : ℕ) = 2315 by norm_num, c2315]; norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨220, 2, by norm_num, by norm_num, by rw [show (2 * 220 - 1 : ℕ) = 439 by norm_num, c439]; norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨588, 3, by norm_num, by norm_num, by rw [show (2 * 588 - 1 : ℕ) = 1175 by norm_num, c1175]; norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨148, 1, by norm_num, by norm_num, by rw [show (2 * 148 - 1 : ℕ) = 295 by norm_num, c295]; norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨137, 1, by norm_num, by norm_num, by rw [show (2 * 137 - 1 : ℕ) = 273 by norm_num, c273]; norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨324, 2, by norm_num, by norm_num, by rw [show (2 * 324 - 1 : ℕ) = 647 by norm_num, c647]; norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨185, 1, by norm_num, by norm_num, by rw [show (2 * 185 - 1 : ℕ) = 369 by norm_num, c369]; norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨162178, 11, by norm_num, by norm_num, by rw [show (2 * 162178 - 1 : ℕ) = 324355 by norm_num, c324355]; norm_num⟩
  · exact absurd hp (by norm_num)
  · exact ⟨1759, 5, by norm_num, by norm_num, by rw [show (2 * 1759 - 1 : ℕ) = 3517 by norm_num, c3517]; norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨452, 3, by norm_num, by norm_num, by rw [show (2 * 452 - 1 : ℕ) = 903 by norm_num, c903]; norm_num⟩
  · exact absurd hp (by norm_num)
  · exact ⟨1842, 5, by norm_num, by norm_num, by rw [show (2 * 1842 - 1 : ℕ) = 3683 by norm_num, c3683]; norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨1128, 4, by norm_num, by norm_num, by rw [show (2 * 1128 - 1 : ℕ) = 2255 by norm_num, c2255]; norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨791, 3, by norm_num, by norm_num, by rw [show (2 * 791 - 1 : ℕ) = 1581 by norm_num, c1581]; norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨663, 3, by norm_num, by norm_num, by rw [show (2 * 663 - 1 : ℕ) = 1325 by norm_num, c1325]; norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨313, 2, by norm_num, by norm_num, by rw [show (2 * 313 - 1 : ℕ) = 625 by norm_num, c625]; norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨153, 1, by norm_num, by norm_num, by rw [show (2 * 153 - 1 : ℕ) = 305 by norm_num, c305]; norm_num⟩
  · exact absurd hp (by norm_num)
  · exact ⟨268, 2, by norm_num, by norm_num, by rw [show (2 * 268 - 1 : ℕ) = 535 by norm_num, c535]; norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨189, 1, by norm_num, by norm_num, by rw [show (2 * 189 - 1 : ℕ) = 377 by norm_num, c377]; norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨3614, 5, by norm_num, by norm_num, by rw [show (2 * 3614 - 1 : ℕ) = 7227 by norm_num, c7227]; norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨173, 1, by norm_num, by norm_num, by rw [show (2 * 173 - 1 : ℕ) = 345 by norm_num, c345]; norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨193, 1, by norm_num, by norm_num, by rw [show (2 * 193 - 1 : ℕ) = 385 by norm_num, c385]; norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨410, 2, by norm_num, by norm_num, by rw [show (2 * 410 - 1 : ℕ) = 819 by norm_num, c819]; norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨20601, 8, by norm_num, by norm_num, by rw [show (2 * 20601 - 1 : ℕ) = 41201 by norm_num, c41201]; norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨199, 1, by norm_num, by norm_num, by rw [show (2 * 199 - 1 : ℕ) = 397 by norm_num, c397]; norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨4314, 6, by norm_num, by norm_num, by rw [show (2 * 4314 - 1 : ℕ) = 8627 by norm_num, c8627]; norm_num⟩
  · exact absurd hp (by norm_num)
  · exact ⟨273, 2, by norm_num, by norm_num, by rw [show (2 * 273 - 1 : ℕ) = 545 by norm_num, c545]; norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨15740, 7, by norm_num, by norm_num, by rw [show (2 * 15740 - 1 : ℕ) = 31479 by norm_num, c31479]; norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨150, 1, by norm_num, by norm_num, by rw [show (2 * 150 - 1 : ℕ) = 299 by norm_num, c299]; norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨333, 2, by norm_num, by norm_num, by rw [show (2 * 333 - 1 : ℕ) = 665 by norm_num, c665]; norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨229, 1, by norm_num, by norm_num, by rw [show (2 * 229 - 1 : ℕ) = 457 by norm_num, c457]; norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨34805, 8, by norm_num, by norm_num, by rw [show (2 * 34805 - 1 : ℕ) = 69609 by norm_num, c69609]; norm_num⟩
  · exact absurd hp (by norm_num)
  · exact ⟨1006, 3, by norm_num, by norm_num, by rw [show (2 * 1006 - 1 : ℕ) = 2011 by norm_num, c2011]; norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨186, 1, by norm_num, by norm_num, by rw [show (2 * 186 - 1 : ℕ) = 371 by norm_num, c371]; norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨202, 1, by norm_num, by norm_num, by rw [show (2 * 202 - 1 : ℕ) = 403 by norm_num, c403]; norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨197234, 11, by norm_num, by norm_num, by rw [show (2 * 197234 - 1 : ℕ) = 394467 by norm_num, c394467]; norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨368, 2, by norm_num, by norm_num, by rw [show (2 * 368 - 1 : ℕ) = 735 by norm_num, c735]; norm_num⟩
  · exact absurd hp (by norm_num)
  · exact ⟨4907, 6, by norm_num, by norm_num, by rw [show (2 * 4907 - 1 : ℕ) = 9813 by norm_num, c9813]; norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
