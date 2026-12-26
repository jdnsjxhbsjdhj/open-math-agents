import OMAReductions.R_oeis_a230030_R1_H2_R1_H2_R1
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Tactic.Ring

private def poly (r : ℕ) : ℕ := 25*r^2 + 48*r + 23

private theorem digit_bound (n : ℕ) (h : ∀ d ∈ Nat.digits 5 n, d ≤ 1) (j : ℕ) :
    n / 5 ^ j % 5 ≤ 1 := by
  induction j generalizing n with
  | zero =>
    by_cases hn : n = 0
    · simp [hn]
    · have hh : n % 5 ∈ Nat.digits 5 n := by
        rw [Nat.digits_eq_cons_digits_div (by decide : 1 < 5) hn]
        exact List.mem_cons_self
      simpa using h _ hh
  | succ j ih =>
    by_cases hn : n = 0
    · simp [hn]
    · rw [pow_succ', ← Nat.div_div_eq_div_mul]
      apply ih
      intro d hd
      apply h d
      rw [Nat.digits_eq_cons_digits_div (by decide : 1 < 5) hn]
      exact List.mem_cons_of_mem _ hd

private theorem poly_digit_shift (r m q : ℕ) (hm : 0 < m) :
    poly (r + (m * 5) * q) / m % 5 = poly r / m % 5 := by
  have he : poly (r + (m * 5) * q) =
      poly r + (5 * (q * (50*r + 25*(m*5)*q + 48))) * m := by
    unfold poly
    ring
  rw [he, Nat.add_mul_div_right _ _ hm]
  omega

private def sift (terminal : ℕ → Bool) : ℕ → ℕ → ℕ → Bool
  | 0, r, _ => terminal r
  | steps + 1, r, m =>
      (List.range 5).all (fun d =>
        let x := r + m*d
        decide (1 < poly x / m % 5) || sift terminal steps x (m*5))

private theorem sift_sound (terminal : ℕ → Bool) (steps lev r q : ℕ)
    (hg : ∀ d ∈ Nat.digits 5 (poly (r + 5 ^ lev * q)), d ≤ 1)
    (hs : sift terminal steps r (5 ^ lev) = true) :
    ∃ y u : ℕ, r + 5 ^ lev * q = y + 5 ^ (lev + steps) * u ∧ terminal y = true := by
  induction steps generalizing lev r q with
  | zero => exact ⟨r, q, by simp, hs⟩
  | succ steps ih =>
    let d := q % 5
    let x := r + 5 ^ lev * d
    have hd : d < 5 := Nat.mod_lt _ (by decide)
    have hk : r + 5 ^ lev * q = x + (5 ^ lev * 5) * (q / 5) := by
      calc
        _ = r + 5 ^ lev * (q % 5 + 5 * (q / 5)) := by rw [Nat.mod_add_div]
        _ = _ := by dsimp [x, d]; ring
    have hbound := digit_bound _ hg lev
    rw [hk, poly_digit_shift _ _ _ (by positivity)] at hbound
    rw [sift] at hs
    have hc := (List.all_eq_true.mp hs) d (List.mem_range.mpr hd)
    change (decide (1 < poly x / 5 ^ lev % 5) ||
      sift terminal steps x (5 ^ lev * 5)) = true at hc
    rcases Bool.or_eq_true_iff.mp hc with hbad | hnext
    · exact (Nat.not_lt_of_ge hbound (of_decide_eq_true hbad)).elim
    · rw [← pow_succ 5 lev] at hnext
      have hgood : ∀ d ∈ Nat.digits 5 (poly (x + 5 ^ (lev+1) * (q/5))), d ≤ 1 := by
        rw [pow_succ, ← hk]
        exact hg
      obtain ⟨y, u, hy, ht⟩ := ih (lev+1) x (q/5) hgood hnext
      refine ⟨y, u, ?_, ht⟩
      rw [hk, ← pow_succ 5 lev, hy, show lev + (steps + 1) = lev + 1 + steps by omega]

private def badDigits (r : ℕ) : Bool :=
  (Nat.digits 5 (poly r)).any (fun d => decide (1 < d))

private def permitted (r : ℕ) : Bool :=
  decide (r = 38911 ∨ r = 122050934) || badDigits r

private def starts : List ℕ := [1411, 2661, 1161, 3036, 236, 2111, 486, 1736, 671, 2546, 1046, 2296, 96, 1971, 346, 1596, 934, 2809, 1184, 2434, 859, 2734, 1234, 2484, 1549, 2799, 1174, 3049, 1499, 2749, 1249, 3124]

private theorem starts_checked : sift (fun r => decide (r ∈ starts)) 5 0 1 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem block0 : sift permitted 7 1411 3125 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem block1 : sift permitted 7 2661 3125 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem block2 : sift permitted 7 1161 3125 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem block3 : sift permitted 7 3036 3125 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem block4 : sift permitted 7 236 3125 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem block5 : sift permitted 7 2111 3125 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem block6 : sift permitted 7 486 3125 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem block7 : sift permitted 7 1736 3125 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem block8 : sift permitted 7 671 3125 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem block9 : sift permitted 7 2546 3125 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem block10 : sift permitted 7 1046 3125 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem block11 : sift permitted 7 2296 3125 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem block12 : sift permitted 7 96 3125 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem block13 : sift permitted 7 1971 3125 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem block14 : sift permitted 7 346 3125 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem block15 : sift permitted 7 1596 3125 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem block16 : sift permitted 7 934 3125 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem block17 : sift permitted 7 2809 3125 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem block18 : sift permitted 7 1184 3125 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem block19 : sift permitted 7 2434 3125 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem block20 : sift permitted 7 859 3125 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem block21 : sift permitted 7 2734 3125 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem block22 : sift permitted 7 1234 3125 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem block23 : sift permitted 7 2484 3125 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem block24 : sift permitted 7 1549 3125 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem block25 : sift permitted 7 2799 3125 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem block26 : sift permitted 7 1174 3125 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem block27 : sift permitted 7 3049 3125 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem block28 : sift permitted 7 1499 3125 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem block29 : sift permitted 7 2749 3125 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem block30 : sift permitted 7 1249 3125 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem block31 : sift permitted 7 3124 3125 = true := by
  decide +kernel

private theorem checked (r : ℕ) (hr : r ∈ starts) :
    sift permitted 7 r (5 ^ 5) = true := by
  simp only [starts, List.mem_cons, List.mem_nil_iff, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block0
  · exact block1
  · exact block2
  · exact block3
  · exact block4
  · exact block5
  · exact block6
  · exact block7
  · exact block8
  · exact block9
  · exact block10
  · exact block11
  · exact block12
  · exact block13
  · exact block14
  · exact block15
  · exact block16
  · exact block17
  · exact block18
  · exact block19
  · exact block20
  · exact block21
  · exact block22
  · exact block23
  · exact block24
  · exact block25
  · exact block26
  · exact block27
  · exact block28
  · exact block29
  · exact block30
  · exact block31

private theorem first_exception :
    ∀ d ∈ Nat.digits 5 (poly 38911), d ≤ 1 := by
  intro d hd
  have hc : (Nat.digits 5 (poly 38911)).all (fun t => decide (t ≤ 1)) = true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp hc d hd)

private theorem second_exception :
    ∀ d ∈ Nat.digits 5 (poly 122050934), d ≤ 1 := by
  intro d hd
  have hc : (Nat.digits 5 (poly 122050934)).all (fun t => decide (t ≤ 1)) = true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp hc d hd)

theorem OMA.solution : OMA.R_oeis_a230030_R1_H2_R1_H2_R1.H1 := by
  intro k hk
  constructor
  · intro hg
    have hgood : ∀ d ∈ Nat.digits 5 (poly (0 + 5 ^ 0 * k)), d ≤ 1 := by
      simpa [poly] using hg
    obtain ⟨r, q, hr, hstart⟩ := sift_sound (fun r => decide (r ∈ starts)) 5 0 0 k
      hgood starts_checked
    have hre : k = r + 5 ^ 5 * q := by simpa using hr
    have hcert := checked r (of_decide_eq_true hstart)
    have hg' : ∀ d ∈ Nat.digits 5 (poly (r + 5 ^ 5 * q)), d ≤ 1 := by
      rw [← hre]
      exact hg
    obtain ⟨y, u, hy, hb⟩ := sift_sound permitted 7 5 r q hg' hcert
    have he : k = y + 244140625 * u := hre.trans hy
    change k < 244140625 at hk
    have hu : u = 0 := by omega
    have he' : k = y := by simpa [hu] using he
    rw [← he'] at hb
    unfold permitted at hb
    rcases Bool.or_eq_true_iff.mp hb with ha | hb
    · exact of_decide_eq_true ha
    · obtain ⟨d, hd, hn⟩ := List.any_eq_true.mp hb
      exact (Nat.not_lt_of_ge (hg d hd) (of_decide_eq_true hn)).elim
  · rintro (rfl | rfl)
    · exact first_exception
    · exact second_exception
