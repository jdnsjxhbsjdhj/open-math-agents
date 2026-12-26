import OMAReductions.R_mo_369969_R1

-- Credit: @mjkang-estrella

/- Credit: @bigdegenenergy. -/

open OMA.S_mo_369969 (T)

private def divisorMultiple : ℕ := Nat.factorial 4292

private theorem prime_of_check {p : ℕ} (h₂ : 2 ≤ p) (hU : p < 18413347)
    (hc : p.gcd divisorMultiple = 1) : p.Prime := by
  refine Nat.prime_def_le_sqrt.mpr ⟨h₂, fun d hd hs hdvd => ?_⟩
  have hu : p.sqrt ≤ 4292 := by
    apply Nat.le_of_lt_succ
    rw [Nat.sqrt_lt]
    omega
  have hM : d ∣ divisorMultiple := Nat.dvd_factorial (by omega) (hs.trans hu)
  have hone := Nat.dvd_gcd hdvd hM
  rw [hc] at hone
  have := Nat.dvd_one.mp hone
  omega

private def search (b : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | k + 1, p =>
      if p + 2 < b then
        if 2 ≤ p && Nat.gcd (p * (p + 2)) divisorMultiple == 1 then true
        else search b k (p + 6)
      else false

private theorem search_sound {a b : ℕ} (hb : b ≤ 18413347) {k p : ℕ}
    (ha : a < p) (h : search b k p = true) :
    ∃ q : ℕ, q.Prime ∧ (q + 2).Prime ∧ a < q ∧ q + 2 < b := by
  induction k generalizing p with
  | zero => simp [search] at h
  | succ k ih =>
    by_cases hp : p + 2 < b
    · simp only [search, if_pos hp] at h
      split at h
      · rename_i hc
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
        have cop (q : ℕ) (hq : q ∣ p * (p + 2)) : q.gcd divisorMultiple = 1 := by
          have hh := Nat.dvd_gcd ((Nat.gcd_dvd_left q divisorMultiple).trans hq)
            (Nat.gcd_dvd_right q divisorMultiple)
          rw [hc.2] at hh
          exact Nat.dvd_one.mp hh
        exact ⟨p, prime_of_check hc.1 (by omega) (cop p (dvd_mul_right _ _)),
          prime_of_check (by omega) (by omega) (cop (p + 2) (dvd_mul_left _ _)), ha, hp⟩
      · exact ih (by omega) h
    · simp [search, hp] at h

private def test (n : ℕ) : Bool :=
  let a := T n
  let p := 6 * (a / 6) + 5 + (if a % 6 = 5 then 6 else 0)
  search (min (T (n + 1)) 18413347) (n + 1) p

private theorem test_sound {n : ℕ} (h : test n = true) :
    ∃ p : ℕ, p.Prime ∧ (p + 2).Prime ∧ T n < p ∧ p + 2 < T (n + 1) := by
  unfold test at h
  have ha : T n < 6 * (T n / 6) + 5 + (if T n % 6 = 5 then 6 else 0) := by
    split <;> omega
  obtain ⟨p, h₁, h₂, h₃, h₄⟩ := search_sound (min_le_right _ _) ha h
  exact ⟨p, h₁, h₂, h₃, h₄.trans_le (min_le_left _ _)⟩

private def block : ℕ → ℕ → Bool
  | 0, a => if a ≤ 6067 then test a else true
  | k + 1, a => block k a && block k (a + 2 ^ k)

private theorem block_sound {k a n : ℕ} (h : block k a = true)
    (ha : a ≤ n) (hn : n < a + 2 ^ k) (hmax : n ≤ 6067) : test n = true := by
  induction k generalizing a with
  | zero =>
    have he : a = n := by simp at hn; omega
    subst a
    simpa [block, hmax] using h
  | succ k ih =>
    have h' : block k a = true ∧ block k (a + 2 ^ k) = true := by
      simpa only [block, Bool.and_eq_true] using h
    by_cases hm : n < a + 2 ^ k
    · exact ih h'.1 ha hm
    · exact ih h'.2 (by omega) (by rw [pow_succ] at hn; omega)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem allChecked : block 13 614 = true := by rfl

theorem OMA.solution : OMA.R_mo_369969_R1.H1 := by
  intro n hn hmax
  apply test_sound
  exact block_sound allChecked hn (by omega) hmax
