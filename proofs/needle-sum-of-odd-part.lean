import OMAStatements.S_needle_sum_of_odd_part

open OMA.S_needle_sum_of_odd_part

namespace Needle

theorem v2_odd (m : ℕ) (hm : m % 2 = 1) : v2 m = 0 := by
  rw [v2, dif_pos (Or.inr hm)]

theorem v2_pow (p m : ℕ) (hm : m % 2 = 1) : v2 (2 ^ p * m) = p := by
  induction p with
  | zero => rw [pow_zero, one_mul]; exact v2_odd m hm
  | succ p ih =>
    have h1 : 2 ^ (p + 1) * m = 2 * (2 ^ p * m) := by ring
    have h2 : 0 < 2 ^ p * m := Nat.mul_pos (by positivity) (by omega)
    rw [v2, dif_neg (by omega), h1, Nat.mul_div_cancel_left _ (by norm_num), ih]

theorem step (p m : ℕ) (hm : m % 2 = 1) : needle3 (2 ^ p * m) =
    if m = 1 then none else some (2 ^ p * m + p + (m + 3) / 2) := by
  have h : 2 ^ p * m / 2 ^ p = m := Nat.mul_div_cancel_left _ (by positivity)
  simp only [needle3, v2_pow p m hm, h]

theorem split (x : ℕ) (hx : 0 < x) : ∃ p m, m % 2 = 1 ∧ x = 2 ^ p * m := by
  obtain ⟨p, m, h1, h2⟩ := Nat.exists_eq_two_pow_mul_odd hx.ne'
  exact ⟨p, m, Nat.odd_iff.1 h1, h2⟩

/-- Powers of two modulo `2^q + 1`. -/
theorem mod_key (q K m : ℕ) (hq : 1 ≤ q) (h : 2 ^ K = m * (2 ^ q + 1) + 2 * q + 1) :
    (q = 3 ∧ ∃ a, K = 6 * a + 4) ∨ (q = 4 ∧ ∃ a, K = 8 * a + 7) := by
  obtain ⟨s, i, hi, hK⟩ : ∃ s i, i < q ∧ K = q * s + i :=
    ⟨K / q, K % q, Nat.mod_lt _ hq, (Nat.div_add_mod K q).symm⟩
  have hpow : ((2 : ℤ) ^ q) ^ s * 2 ^ i = m * (2 ^ q + 1) + 2 * q + 1 := by
    have h1 : (2 : ℤ) ^ K = m * (2 ^ q + 1) + 2 * q + 1 := by exact_mod_cast h
    rw [← h1, hK, pow_add, pow_mul]
  have hd : ((2 : ℤ) ^ q + 1) ∣ ((2 : ℤ) ^ q) ^ s - (-1) ^ s := by
    have := sub_dvd_pow_sub_pow ((2 : ℤ) ^ q) (-1) s
    rwa [sub_neg_eq_add] at this
  have h2i : 2 * 2 ^ i ≤ 2 ^ q := by
    rw [← pow_succ']; exact Nat.pow_le_pow_right (by norm_num) hi
  have h2iz : 2 * (2 : ℤ) ^ i ≤ 2 ^ q := by exact_mod_cast h2i
  have hipos : (1 : ℤ) ≤ 2 ^ i := by exact_mod_cast Nat.one_le_two_pow
  have hd2 : ((2 : ℤ) ^ q + 1) ∣ (-1) ^ s * 2 ^ i - (2 * q + 1) := by
    obtain ⟨u, hu⟩ := hd
    refine ⟨m - u * 2 ^ i, ?_⟩
    linear_combination hpow - 2 ^ i * hu
  rcases Nat.even_or_odd s with hs | hs
  · exfalso
    rw [hs.neg_one_pow, one_mul] at hd2
    obtain ⟨u, hu⟩ := hd2
    have hcase : q = 1 ∨ q = 2 ∨ 3 ≤ q := by omega
    rcases hcase with h1 | h1 | h1
    · subst h1
      have : i = 0 := by omega
      subst this
      norm_num at hu; omega
    · subst h1
      have : i = 0 ∨ i = 1 := by omega
      rcases this with h2 | h2 <;> subst h2 <;> norm_num at hu <;> omega
    · have h3 : 2 * q + 1 ≤ 2 ^ q := by
        clear hu hpow hd h hK h2i h2iz hi
        induction q, h1 using Nat.le_induction with
        | base => norm_num
        | succ n hn ih =>
          have := ih (by omega)
          rw [pow_succ]; omega
      have h3z : 2 * (q : ℤ) + 1 ≤ 2 ^ q := by exact_mod_cast h3
      have hu0 : u = 0 := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with h4 | h4
        · have : ((2 : ℤ) ^ q + 1) * u ≤ -((2 : ℤ) ^ q + 1) := by nlinarith
          linarith
        · have : ((2 : ℤ) ^ q + 1) ≤ ((2 : ℤ) ^ q + 1) * u := by nlinarith
          linarith
      rw [hu0, mul_zero] at hu
      have h5 : 2 ^ i = 2 * q + 1 := by
        have : (2 : ℤ) ^ i = 2 * q + 1 := by linarith
        exact_mod_cast this
      cases i with
      | zero => rw [pow_zero] at h5; omega
      | succ i => rw [pow_succ] at h5; omega
  · rw [hs.neg_one_pow] at hd2
    obtain ⟨u, hu⟩ := hd2
    have hsmall : ∀ q : ℕ, 5 ≤ q → 4 * q < 2 ^ q := by
      intro q hq5
      induction q, hq5 using Nat.le_induction with
      | base => norm_num
      | succ n hn ih => rw [pow_succ]; omega
    have hcase : q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ 5 ≤ q := by omega
    obtain ⟨a, ha⟩ := hs
    rcases hcase with h1 | h1 | h1 | h1 | h1
    · exfalso
      subst h1
      have : i = 0 := by omega
      subst this
      norm_num at hu; omega
    · exfalso
      subst h1
      have : i = 0 ∨ i = 1 := by omega
      rcases this with h2 | h2 <;> subst h2 <;> norm_num at hu <;> omega
    · left
      refine ⟨h1, a, ?_⟩
      subst h1
      have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases this with h2 | h2 | h2 <;> subst h2 <;> norm_num at hu <;> omega
    · right
      refine ⟨h1, a, ?_⟩
      subst h1
      have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
      rcases this with h2 | h2 | h2 | h2 <;> subst h2 <;> norm_num at hu <;> omega
    · exfalso
      have h3 : 4 * (q : ℤ) < 2 ^ q := by exact_mod_cast hsmall q h1
      have h4 : (0 : ℤ) ≤ q := Int.natCast_nonneg q
      have hu1 : u < 0 := by
        by_contra hne
        rw [not_lt] at hne
        have : 0 ≤ ((2 : ℤ) ^ q + 1) * u := mul_nonneg (by linarith) hne
        linarith
      have : ((2 : ℤ) ^ q + 1) * u ≤ -((2 : ℤ) ^ q + 1) := by nlinarith
      linarith

/-- The states from which one step leads to a power of two. -/
theorem before (x k : ℕ) (hx : 0 < x) (h : needle3 x = some (2 ^ k)) :
    (∃ i : ℕ, 1 ≤ i ∧ 9 * x + 28 = 2 ^ (6 * i + 6)) ∨ (∃ i : ℕ, 17 * x + 72 = 2 ^ (8 * i + 10)) := by
  obtain ⟨p, m, hm, rfl⟩ := split x hx
  rw [step p m hm] at h
  split_ifs at h with h1
  have h2 := Option.some.inj h
  have h3 : 2 ^ (k + 1) = m * (2 ^ (p + 1) + 1) + 2 * (p + 1) + 1 := by
    have h4 : 2 * ((m + 3) / 2) = m + 3 := by omega
    have h5 : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
    rw [h5, ← h2]
    have h6 : m * (2 ^ (p + 1) + 1) = 2 * (2 ^ p * m) + m := by ring
    rw [h6]
    omega
  rcases mod_key (p + 1) (k + 1) m (by omega) h3 with ⟨h4, a, ha⟩ | ⟨h4, a, ha⟩
  · left
    have hp : p = 2 := by omega
    subst hp
    rw [ha] at h3
    refine ⟨a, ?_, ?_⟩
    · by_contra h5
      have : a = 0 := by omega
      subst this
      norm_num at h3
      omega
    · have h6 : 2 ^ (6 * a + 6) = 4 * 2 ^ (6 * a + 4) := by ring
      rw [h6, h3]; ring
  · right
    have hp : p = 3 := by omega
    subst hp
    rw [ha] at h3
    refine ⟨a, ?_⟩
    have h6 : 2 ^ (8 * a + 10) = 8 * 2 ^ (8 * a + 7) := by ring
    rw [h6, h3]; ring

theorem stop_pow (k : ℕ) : needle3 (2 ^ k) = none := by
  have := step k 1 (by norm_num)
  rwa [mul_one, if_pos rfl] at this

theorem after9 (x i : ℕ) (hi : 1 ≤ i) (h : 9 * x + 28 = 2 ^ (6 * i + 6)) :
    needle3 x = some (2 ^ (6 * i + 3)) := by
  have e1 : 2 ^ (6 * i + 6) = 8 * 2 ^ (6 * i + 3) := by ring
  have e2 : 2 ^ (6 * i + 3) = 2 * 2 ^ (6 * i + 2) := by ring
  have e3 : 2 ^ (9 : ℕ) ≤ 2 ^ (6 * i + 3) := Nat.pow_le_pow_right (by norm_num) (by omega)
  norm_num at e3
  obtain ⟨m, rfl⟩ : ∃ m, x = 2 ^ 2 * m := ⟨x / 4, by omega⟩
  rw [step 2 m (by omega), if_neg (by omega)]
  congr 1
  omega

theorem after17 (x i : ℕ) (h : 17 * x + 72 = 2 ^ (8 * i + 10)) :
    needle3 x = some (2 ^ (8 * i + 6)) := by
  have e1 : 2 ^ (8 * i + 10) = 16 * 2 ^ (8 * i + 6) := by ring
  have e2 : 2 ^ (8 * i + 6) = 2 * 2 ^ (8 * i + 5) := by ring
  have e3 : 2 ^ (6 : ℕ) ≤ 2 ^ (8 * i + 6) := Nat.pow_le_pow_right (by norm_num) (by omega)
  norm_num at e3
  obtain ⟨m, rfl⟩ : ∃ m, x = 2 ^ 3 * m := ⟨x / 8, by omega⟩
  rw [step 3 m (by omega), if_neg (by omega)]
  congr 1
  omega

theorem term_succ (n : ℕ) : term (n + 1) = (term n).bind needle3 := rfl

theorem term_pos (n x : ℕ) (h : term n = some x) : 3 ≤ x := by
  induction n generalizing x with
  | zero => exact (Option.some.inj h).le
  | succ n ih =>
    rw [term_succ] at h
    obtain ⟨y, h1, h2⟩ := Option.bind_eq_some_iff.1 h
    have h3 := ih y h1
    unfold needle3 at h2
    simp only at h2
    split_ifs at h2
    have := Option.some.inj h2
    rw [← this, add_assoc]
    exact le_trans h3 (Nat.le_add_right _ _)

theorem halts_iff : Halts needle3 3 ↔ ∃ n x : ℕ, term n = some x ∧
    ((∃ i : ℕ, 1 ≤ i ∧ 9 * x + 28 = 2 ^ (6 * i + 6)) ∨
      (∃ i : ℕ, 17 * x + 72 = 2 ^ (8 * i + 10))) := by
  constructor
  · rintro ⟨n, hn⟩
    have hn1 : ∃ n, term n = none := ⟨n, hn⟩
    classical
    have h1 := Nat.find_spec hn1
    have hmin := fun j hj => Nat.find_min hn1 (m := j) hj
    generalize Nat.find hn1 = N at h1 hmin
    cases N with
    | zero => exact absurd h1 (by simp [term])
    | succ N =>
      obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 (hmin N (by omega))
      rw [term_succ, hy] at h1
      have h2 : needle3 y = none := h1
      have hy3 := term_pos N y hy
      obtain ⟨p, m, hm, hpm⟩ := split y (by omega)
      rw [hpm, step p m hm] at h2
      split_ifs at h2 with h3
      rw [h3, mul_one] at hpm
      cases N with
      | zero =>
        exfalso
        have h4 : 3 = y := Option.some.inj hy
        rw [← h4] at hpm
        cases p with
        | zero => norm_num at hpm
        | succ p => rw [pow_succ] at hpm; omega
      | succ N =>
        rw [term_succ] at hy
        obtain ⟨x, hx, hxy⟩ := Option.bind_eq_some_iff.1 hy
        rw [hpm] at hxy
        exact ⟨N, x, hx, before x p (by have := term_pos N x hx; omega) hxy⟩
  · rintro ⟨n, x, hx, h⟩
    have hnx : ∃ k, needle3 x = some (2 ^ k) := by
      rcases h with ⟨i, hi, h⟩ | ⟨i, h⟩
      · exact ⟨_, after9 x i hi h⟩
      · exact ⟨_, after17 x i h⟩
    obtain ⟨k, hk⟩ := hnx
    refine ⟨n + 2, ?_⟩
    change term (n + 2) = none
    rw [term_succ, term_succ, hx]
    change (needle3 x).bind needle3 = none
    rw [hk]
    exact stop_pow k

/-- `ps` lists the exponents of two along the run from `x`; the check fails at a power of two. -/
def chk : List ℕ → ℕ → Bool
  | [], _ => true
  | p :: l, x =>
      Nat.beq (Nat.mod x (Nat.pow 2 (Nat.succ p))) (Nat.pow 2 p) &&
        (Nat.ble 3 (Nat.div x (Nat.pow 2 p)) &&
          chk l (Nat.add (Nat.add x p) (Nat.div (Nat.add (Nat.div x (Nat.pow 2 p)) 3) 2)))

theorem chk_step (p x : ℕ) (h1 : x % 2 ^ (p + 1) = 2 ^ p) (h2 : 3 ≤ x / 2 ^ p) :
    needle3 x = some (x + p + (x / 2 ^ p + 3) / 2) := by
  have h3 := Nat.div_add_mod x (2 ^ (p + 1))
  have h4 : x = 2 ^ p * (2 * (x / 2 ^ (p + 1)) + 1) := by
    rw [h1] at h3
    calc x = 2 ^ (p + 1) * (x / 2 ^ (p + 1)) + 2 ^ p := h3.symm
      _ = _ := by ring
  have h5 : x / 2 ^ p = 2 * (x / 2 ^ (p + 1)) + 1 := by
    conv_lhs => rw [h4]
    exact Nat.mul_div_cancel_left _ (by positivity)
  have h6 := step p (x / 2 ^ p) (by omega)
  rw [if_neg (by omega)] at h6
  have h7 : 2 ^ p * (x / 2 ^ p) = x := by rw [h5]; exact h4.symm
  rwa [h7] at h6

theorem chk_run : ∀ (ps : List ℕ) (n x : ℕ), term n = some x → chk ps x = true →
    ∀ j ≤ ps.length, term (n + j) ≠ none := by
  intro ps
  induction ps with
  | nil =>
    intro n x hx _ j hj
    have : j = 0 := by simpa using hj
    subst this
    rw [Nat.add_zero, hx]; simp
  | cons p l ih =>
    intro n x hx hc j hj
    simp only [chk, Bool.and_eq_true] at hc
    obtain ⟨h1, h2, h3⟩ := hc
    have h4 := chk_step p x (Nat.eq_of_beq_eq_true h1) (Nat.le_of_ble_eq_true h2)
    cases j with
    | zero => rw [Nat.add_zero, hx]; simp
    | succ j =>
      have h5 : term (n + 1) = some (x + p + (x / 2 ^ p + 3) / 2) := by
        rw [term_succ, hx]; exact h4
      have h6 := ih (n + 1) _ h5 h3 j (by simpa using hj)
      rwa [show n + 1 + j = n + (j + 1) by omega] at h6

def exps : List ℕ :=
   [0, 1, 1, 0, 3, 1, 3, 0, 3, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 2, 1, 0, 5, 0,
    0, 0, 2, 0, 3, 0, 0, 1, 0, 0, 0, 0, 3, 1, 0, 0, 0, 0, 2, 0, 0, 1, 6, 2, 1, 1, 1, 3, 1, 0,
    2, 1, 1, 2, 0, 3, 2, 2, 1, 1, 1, 0, 0, 0, 0, 2, 3, 3, 1, 0, 0, 1, 0, 5, 0, 0, 2, 0, 5, 1,
    0, 0, 2, 2, 2, 4, 0, 1, 0, 0, 0, 0, 0, 2, 4, 0, 2, 0, 0, 0, 0, 0, 5, 0, 5, 0, 3, 2, 1, 1,
    0, 0, 0, 0, 4, 0, 2, 0, 1, 0, 2, 2, 2, 2, 2, 4, 1, 0, 0, 2, 2, 0, 1, 0, 0, 4, 2, 1, 1, 0,
    1, 0, 1, 2, 0, 0, 0, 0, 1, 0, 0, 6, 0, 1, 2, 0, 2, 2, 1, 1, 0, 0, 0, 0, 2, 0, 1, 0, 0, 0,
    1, 0, 0, 2, 0, 2, 2, 0, 1, 0, 0, 0, 0, 2, 3, 2, 0, 3, 0, 1, 0, 0, 2, 0, 2, 1, 0, 0, 0, 0,
    0, 1, 1, 1, 0, 3, 2, 1, 0, 0, 1, 1, 3, 3, 0, 0, 1, 2, 2, 0, 1, 2, 1, 0, 2, 0, 1, 0, 5, 0,
    0, 0, 0, 2, 1, 0, 0, 0, 3, 0, 1, 2, 0, 0, 0, 0, 0, 1, 1, 0, 0, 2, 0, 3, 4, 0, 0, 1, 2, 1,
    0, 0, 5, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 1, 1, 0, 2, 0, 1, 0, 2, 1, 0, 0, 1, 0, 0, 0, 0,
    2, 0, 0, 3, 0, 4, 4, 1, 0, 2, 0, 0, 0, 3, 0, 1, 0, 0, 0, 1, 3, 3, 0, 1, 1, 3, 2, 0, 0, 2,
    0, 0, 7, 1, 2, 0, 0, 0, 7, 1, 0, 2, 0, 0, 2, 3, 3, 0, 1, 0, 4, 0, 0, 3, 1, 0, 3, 0, 1, 1,
    0, 0, 1, 0, 0, 2, 0, 0, 0, 1, 0, 0, 0, 1, 0, 1, 1, 0, 1, 0, 1, 1, 0, 1, 0, 0, 2, 1, 0, 2,
    1, 2, 0, 0, 0, 1, 0, 2, 1, 0, 0, 4, 0, 3, 4, 0, 3, 0, 0, 0, 0, 4, 0, 5, 1, 1, 2, 2, 0, 1,
    1, 0, 1, 3, 2, 1, 0, 1, 1, 1, 3, 1, 0, 0, 0, 0, 0, 0, 1, 2, 0, 0, 4, 0, 0, 3, 3, 1, 4, 2,
    1, 5, 3, 0, 0, 1, 0, 0, 1, 3, 0, 0, 1, 0, 1, 0, 1, 6, 3, 2, 0, 0, 2, 0, 0, 0, 1, 2, 1, 1,
    1, 0, 1, 1, 3, 3, 0, 0, 0, 3, 1, 0, 1, 0, 0, 1, 0, 0, 1, 2, 2, 1, 0, 0, 2, 1, 0, 0, 3, 0,
    4, 0, 2, 4, 0, 3, 2, 2, 2, 1, 0, 1, 1, 1, 2, 0, 1, 0, 2, 1, 2, 0, 0, 0, 2, 0, 1, 1, 1, 1,
    0, 0, 0, 2, 0, 0, 2, 1, 0, 7, 7, 0, 0, 0, 2, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 2, 1, 1, 1, 1,
    1, 2, 0, 3, 1, 0, 5, 0, 0, 2, 1, 0, 0, 0, 2, 0, 0, 4, 1, 0, 0, 3, 0, 0, 0, 0, 0, 0, 1, 0,
    0, 4, 1, 0, 0, 0, 1, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 1, 3, 0, 1, 1, 1, 1, 1, 0,
    2, 1, 1, 1, 1, 0, 1, 2, 1, 0, 1, 0, 0, 1, 0, 3, 2, 0, 2, 2, 1, 1, 3, 2, 0, 0, 0, 2, 3, 2,
    1, 0, 1, 5, 0, 3, 0, 1, 2, 1, 1, 3, 0, 0, 0, 0, 2, 0, 0, 0, 5, 2, 0, 0, 0, 0, 0, 2, 1, 1,
    1, 0, 2, 0, 0, 1, 0, 0, 0, 3, 0, 0, 1, 0, 0, 1, 2, 0, 0, 2, 0, 0, 1, 2, 0, 2, 0, 1, 2, 1,
    3, 1, 4, 0, 4, 0, 2, 1, 0, 0, 0, 0, 1, 2, 0, 0, 0, 0, 0, 5, 3, 3, 3, 1, 0, 1, 2, 0, 1, 0,
    0, 0, 3, 3, 1, 0, 0, 1, 0, 2, 0, 0, 1, 1, 0, 4, 1, 0, 1, 1, 1, 0, 4, 0, 1, 2, 1, 0, 0, 1,
    0, 4, 1, 1, 0, 0, 0, 0, 0, 3, 0, 2, 0, 2, 0, 0, 2, 1, 2, 2, 0, 3, 1, 1, 1, 0, 0, 2, 0, 0,
    0, 3, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 1, 1, 1, 0, 1, 0, 4, 1, 3, 1, 0, 1, 2, 2, 0,
    0, 1, 1, 0, 2, 3, 1, 0, 0, 0, 0, 1, 0, 1, 1, 0, 1, 1, 1, 0, 1, 1, 1, 0, 0, 0, 0, 2, 0, 0,
    1, 0, 1, 0, 2, 1, 0, 3, 0, 0, 0, 0, 0, 6, 0, 0, 2, 1, 5, 0, 9, 0, 2, 3, 0, 1, 0, 2, 1, 0,
    2, 2, 0, 0, 0, 3, 0, 0, 0, 1, 0, 1, 0, 0, 4, 1, 0, 0, 2, 1, 5, 0, 1, 2, 1, 0, 1, 0, 0, 3,
    0, 2, 0, 0, 1, 3, 3, 0, 0, 0, 0, 3, 0, 0, 1, 2, 2, 1, 0, 0, 0, 0, 1, 0, 0, 1, 0, 7, 0, 4,
    4, 1, 2, 0, 1, 0, 3, 0, 2, 0, 1, 0, 0, 0, 1, 1, 0, 0, 1, 5, 1, 2, 1, 1, 0, 1, 0, 1, 0, 4,
    0, 0, 0, 4, 2, 2, 2, 0, 1, 0, 0, 6, 1, 0, 3, 0, 0, 1, 0, 0, 3, 1, 0, 1, 0, 0, 0, 0, 0, 0,
    3, 0, 0, 0, 1, 0, 0, 3, 0, 0, 0, 1, 4, 0, 0, 0, 5, 0, 0, 3, 1, 1, 0, 1, 0, 1, 0, 1, 1, 0,
    2, 1, 1, 0, 0, 6, 1, 1, 1, 2, 1, 0, 3, 0, 0, 1, 2, 0, 0, 1, 0, 1, 0, 4, 0, 0, 1, 0, 1, 1,
    0, 2, 2, 1, 0, 5, 0, 0, 4, 0, 3, 5, 0, 1, 1, 0, 0, 0, 2, 0, 5, 0, 2, 1, 2, 0, 0, 0, 4, 0,
    0, 0, 0, 1, 2, 2, 1, 3, 1, 0, 2, 1, 1, 0, 1, 2, 1, 0, 1, 0, 1, 0, 2, 0, 1, 0, 0, 1, 0, 0,
    0, 1, 2, 3, 0, 1, 3, 1, 1, 2, 0, 1, 0, 0, 0, 0, 2, 0, 0, 0, 0, 2, 0, 0, 2, 1, 0, 4, 0, 2,
    7, 0, 0, 1, 0, 2, 2, 6, 1, 0, 8, 0, 0, 2, 5, 1, 0, 1, 0, 0, 0, 1, 0, 2, 0, 1, 3, 1, 0, 2,
    1, 0, 0, 0, 0, 2, 3, 0, 0, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0, 4, 1, 0, 2, 1, 1, 0, 0, 1, 0, 0,
    1, 1, 1, 0, 0, 3, 0, 1, 1, 1, 0, 2, 0, 4, 0, 0, 0, 0, 0, 1, 2, 0, 1, 0, 1, 3, 1, 0, 0, 0,
    3, 0, 3, 1, 0, 0, 0, 0, 1, 1, 1, 0, 0, 2, 1, 0, 0, 1, 0, 1, 2, 2, 0, 0, 6, 0, 1, 2, 1, 2,
    1, 0, 0, 0, 0, 2, 2, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 3, 0, 0, 1, 0, 1, 0, 0, 0, 0, 2, 0,
    0, 0, 1, 3, 2, 0, 1, 1, 1, 0, 0, 0, 1, 2, 0, 4, 3, 2, 1, 0, 0, 0, 0, 1, 1, 4, 2, 1, 1, 0,
    2, 1, 0, 1, 2, 1, 1, 0, 2, 5, 4, 3, 0, 1, 1, 0, 0, 0, 0, 0, 1, 0, 0, 1, 4, 1, 0, 1, 2, 0,
    1, 1, 0, 1, 2, 0, 0, 2, 1, 1, 1, 0, 3, 4, 2, 5, 1, 0, 3, 0, 0, 2, 1, 1, 1, 0, 1, 1, 2, 0,
    0, 2, 1, 0, 0, 4, 1, 0, 1, 0, 0, 3, 1, 1, 0, 0, 7, 1, 4, 0, 0, 7, 0, 0, 7, 2, 1, 4, 1, 0,
    1, 0, 3, 1, 1, 1, 5, 2, 2, 2, 0, 1, 2, 1, 0, 0, 1, 0, 1, 0, 0, 1, 1, 0, 2, 0, 1, 2, 1, 0,
    2, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 4, 0, 1, 1, 4, 2, 1, 1, 0, 2, 0, 0, 0, 3, 1, 0, 0, 2, 0,
    2, 0, 0, 2, 2, 1, 0, 2, 0, 2, 0, 0, 2, 2, 1, 0, 1, 0, 0, 0, 5, 2, 0, 0, 1, 1, 0, 1, 1, 3,
    2, 0, 0, 0, 2, 0, 0, 0, 0, 1, 2, 1, 1, 0, 0, 0, 3, 0, 1, 2, 2, 1, 0, 3, 0, 0, 0, 0, 1, 0,
    2, 1, 2, 0, 0, 5, 0, 2, 0, 1, 1, 4, 4, 0, 1, 2, 1, 0, 3, 4, 1, 0, 0, 1, 1, 0, 0, 0, 6, 0,
    0, 2, 1, 3, 0, 0, 0, 0, 1, 0, 2, 0, 0, 4, 0, 1, 2, 0, 2, 1, 0, 0, 1, 1, 0, 4, 0, 1, 1, 4,
    3, 0, 1, 0, 0, 0, 0, 4, 2, 0, 3, 0, 1, 1, 0, 0, 0, 0, 2, 3, 3, 3, 1, 2, 4, 1, 0, 1, 0, 1,
    1, 4, 0, 1, 0, 0, 0, 0, 0, 1, 6, 0, 1, 2, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 3, 1, 0, 0, 0,
    1, 0, 4, 1, 2, 0, 0, 0, 0, 0, 3, 1, 0, 1, 1, 0, 0, 2, 1, 0, 4, 3, 0, 0, 2, 1, 0, 1, 3, 0,
    0, 1, 0, 1, 0, 0, 0, 0, 1, 1, 1, 0, 1, 4, 0, 5, 0, 1, 1, 0, 4, 1, 0, 3, 2, 3, 0, 0, 2, 1,
    1, 0, 0, 0, 1, 1, 0, 7, 0, 1, 1, 0, 4, 0, 1, 1, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 3, 1, 1, 2,
    2, 0, 0, 0, 0, 0, 6, 1, 0, 0, 0, 0, 0, 2, 3, 0, 1, 0, 0, 0, 1, 0, 0, 0, 2, 1, 0, 1, 0, 1,
    0, 0, 1, 2, 1, 1, 1, 0, 2, 2, 0, 0, 1, 0, 1, 0, 0, 1, 0, 0, 0, 3, 1, 2, 0, 0, 3, 0, 0, 0,
    1, 0, 2, 1, 2, 1, 1, 3, 0, 0, 0, 0, 0, 3, 1, 1, 0, 2, 0, 0, 1, 2, 0, 6, 4, 0, 2, 0, 0, 0,
    1, 2, 0, 1, 0, 0, 0, 4, 1, 0, 2, 1, 0, 3, 1, 0, 1, 0, 0, 0, 0, 1, 0, 1, 0, 1, 1, 1, 2, 0,
    1, 2, 1, 1, 1, 1, 0, 4, 2, 3, 1, 0, 1, 2, 0, 0, 0, 2, 0, 2, 0, 1, 0, 1, 0, 0, 1, 0, 2, 0,
    0, 2, 3, 0, 1, 1, 0, 0, 0, 1, 0, 2, 2, 1, 1, 0, 0, 0, 0, 2, 2, 0, 1, 0, 1, 3, 2, 0, 0, 0,
    1, 3, 0, 3, 1, 0, 0, 0, 0, 0, 1, 0, 2, 1, 8, 0, 3, 0, 3, 0, 0, 0, 0, 0, 2, 1, 1, 0, 0, 0,
    1, 0, 0, 2, 0, 4, 0, 0, 0, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 2, 1, 1, 4, 6, 0, 0, 1, 0, 0,
    1, 2, 2, 1, 3, 3, 3, 11, 1, 1, 1, 1, 0, 0, 0, 4, 0, 1, 3, 0, 3, 1, 1, 0, 1, 2, 0, 0, 0, 1,
    3, 0, 0, 2, 2, 2, 0, 0, 1, 1, 2, 1, 2, 0, 0, 0, 0, 3, 0, 1, 0, 1, 0, 0, 0, 0, 1, 0, 6, 0,
    1, 0, 0, 4, 0, 3, 3, 0, 1, 0, 0, 2, 1, 1, 0, 3, 1, 1, 5, 1, 0, 0, 0, 0, 0, 2, 0, 2, 0, 1,
    0, 0, 0, 0, 0, 1, 0, 3, 2, 0, 0, 0, 1, 2, 0, 1, 0, 0, 1, 0, 0, 3, 1, 0, 0, 0, 0, 2, 1, 1,
    4, 1, 4, 2, 0, 0, 1, 1, 1, 2, 0, 0, 2, 0, 1, 0, 0, 4, 1, 0, 0, 2, 0, 1, 0, 0, 3, 1, 0, 0,
    3, 8, 0, 0, 1, 1, 5, 0, 8, 1, 2, 2, 0, 0, 5, 3, 0, 1, 0, 0, 0, 2, 0, 5, 1, 0, 0, 0, 2, 4,
    0, 0, 2, 0, 0, 0, 1, 1, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 2, 1, 1, 2, 0, 0, 0, 0, 0, 3, 4, 0,
    0, 0, 0, 0, 0, 1, 0, 3, 0, 1, 1, 1, 0, 1, 1, 0, 0, 1, 1, 1, 2, 1, 2, 0, 1, 0, 5, 4, 4, 0,
    5, 0, 1, 1, 3, 5, 2, 0, 0, 1, 2, 3, 0, 0, 0, 0, 2, 1, 0, 0, 3, 2, 1, 9, 0, 0, 7, 1, 0, 0,
    0, 2, 0, 0, 0, 2, 5, 0, 2, 2, 0, 1, 3, 1, 1, 1, 1, 1, 3, 0, 3, 4, 2, 2, 0, 0, 1, 0, 2, 1,
    2, 0, 1, 0, 0, 2, 5, 1, 1, 0, 1, 0, 1, 4, 0, 2, 0, 1, 2, 0, 2, 1, 1, 0, 1, 0, 3, 0, 0, 1,
    1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 2, 0, 0, 0, 1, 2, 0, 0, 3, 2, 1, 0, 0, 3, 2, 1,
    0, 0, 0, 0, 0, 0, 0, 3, 1, 0, 0, 0, 0, 1, 8, 1, 1, 3, 1, 0, 1, 1, 1, 1, 1, 0, 0, 2, 2, 3,
    2, 1, 2, 2, 1, 0, 0, 0, 0, 1, 1, 6, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0,
    3, 1, 2, 2, 0, 1, 7, 0, 0, 2, 1, 0, 0, 0, 0, 0, 0, 0, 1, 2, 1, 0, 2, 5, 0, 0, 0, 2, 1, 0,
    1, 0, 1, 1, 1, 1, 0, 3, 0, 0, 1, 2, 4, 4, 3, 1, 0, 1, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 1,
    0, 0, 3, 1, 1, 0, 0, 0, 1, 2, 0, 1, 5, 0, 0, 0, 0, 1, 0, 5, 1, 0, 1, 0, 2, 1, 4, 0, 0, 1,
    2, 1, 2, 2, 0, 0, 2, 4, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 2, 0, 3, 0, 3, 0, 2, 0, 0, 6, 0,
    0, 4, 1, 2, 0, 6, 0, 0, 2, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 1, 2, 1, 1, 1, 1, 0, 4, 2, 1,
    0, 2, 1, 0, 4, 1, 1, 1, 3, 0, 1, 2, 1, 0, 1, 0, 0, 1, 0, 0, 0, 2, 0, 1, 0, 1, 1, 1, 1, 2,
    2, 1, 1, 0, 1, 1, 0, 0, 0, 0, 0, 1, 1, 3, 0, 0, 0, 0, 0, 0, 1, 5, 0, 0, 5, 2, 0, 0, 1, 0,
    2, 5, 0, 0, 8, 0, 3, 0, 0, 0, 2, 0, 1, 0, 3, 0, 1, 0, 0, 1, 5, 2, 1, 1, 0, 1, 0, 1, 0, 4,
    0, 0, 1, 2, 1, 2, 8, 0, 1, 0, 2, 2, 4, 3, 0, 6, 0, 1, 1, 0, 5, 2, 2, 1, 0, 0, 0, 0, 0, 0,
    3, 1, 0, 1, 0, 2, 2, 1, 0, 0, 2, 1, 1, 3, 1, 0, 4, 0, 0, 2, 1, 1, 0, 0, 2, 1, 0, 2, 0, 2,
    0, 1, 1, 0, 0, 1, 3, 1, 0, 0, 1, 0, 2, 1, 4, 2, 3, 2, 0, 1, 3, 0, 6, 0, 2, 4, 4, 0, 0, 0,
    2, 0, 0, 4, 0, 1, 0, 1, 0, 0, 2, 3, 0, 0, 1, 2, 0, 2, 0, 1, 0, 0, 0, 1, 0, 1, 1, 1, 2, 0,
    0, 4, 1, 1, 0, 0, 2, 0, 2, 4, 0, 1, 0, 2, 0, 0, 1, 2, 0, 3, 0, 0, 7, 0, 1, 1, 0, 3, 0, 0,
    0, 0, 1, 0, 0, 2, 0, 2, 0, 2, 0, 1, 0, 0, 3, 2, 0, 1, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 2, 0,
    1, 0, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 2, 1, 1, 3, 0, 1, 0, 0, 1, 3, 0, 0, 2, 0, 3, 1, 0, 0,
    2, 0, 1, 1, 1, 1, 2, 0, 4, 3, 0, 4, 0, 0, 1, 3, 1, 4, 0, 0, 1, 1, 0, 0, 0, 0, 1, 0, 0, 0,
    0, 0, 0, 1, 1, 0, 1, 0, 3, 1, 1, 1, 0, 1, 0, 3, 0, 3, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 8,
    0, 1, 0, 4, 0, 5, 2, 0, 0, 1, 0, 5, 0, 0, 0, 0, 0, 2, 0, 0, 0, 3, 1, 2, 0, 0, 0, 0, 0, 0,
    1, 0, 0, 2, 0, 0, 0, 0, 0, 1, 0, 0, 0, 2, 2, 0, 1, 0, 0, 0, 0, 0, 2, 2, 1, 1, 0, 0, 1, 1]

set_option maxRecDepth 100000 in
theorem exps_ok : chk exps 3 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem exps_len : exps.length = 3000 := by decide +kernel

end Needle

theorem OMA.solution : type_of% @OMA.S_needle_sum_of_odd_part.main := by
  refine ⟨Needle.halts_iff, ?_⟩
  intro n hn
  have h := Needle.chk_run Needle.exps 0 3 rfl Needle.exps_ok n (by rw [Needle.exps_len]; exact hn)
  rwa [Nat.zero_add] at h
