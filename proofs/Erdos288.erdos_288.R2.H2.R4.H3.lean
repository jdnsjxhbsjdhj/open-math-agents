import OMAReductions.R_Erdos288_erdos_288_R2_H2_R4

open Finset Real
open scoped ArithmeticFunction

namespace E288Gap

noncomputable def T (x : ℕ) := ∑ i ∈ range x, log (↑(i + 1 : ℕ))
noncomputable def P (x : ℕ) := ∑ i ∈ range (x + 1), Λ i

lemma expandT (x N : ℕ) (h : x ≤ N) :
    T x = ∑ m ∈ range (N + 1), (↑(x / m) : ℝ) * Λ m := by
  unfold T
  simp_rw [← ArithmeticFunction.vonMangoldt_sum]
  have e (i : ℕ) (hi : i ∈ range x) :
      (i + 1).divisors = (range (N + 1)).filter (fun m => m ∣ i + 1) := by
    ext m
    simp only [Nat.mem_divisors, mem_filter, mem_range, ne_eq, Nat.add_one_ne_zero,
      not_false_eq_true, and_true]
    exact ⟨fun hm => ⟨by have := Nat.le_of_dvd (Nat.succ_pos i) hm
                         have := mem_range.mp hi
                         omega, hm⟩, And.right⟩
  rw [sum_congr rfl (fun i hi => by rw [e i hi, sum_filter] :
    ∀ i ∈ range x, ∑ m ∈ (i + 1).divisors, Λ m =
      ∑ m ∈ range (N + 1), if m ∣ i + 1 then Λ m else 0), sum_comm]
  exact sum_congr rfl fun m _ => by
    rw [← sum_filter, sum_const, Nat.card_multiples, nsmul_eq_mul]

def w (q : ℕ) : ℤ :=
  (q : ℤ) - ↑(q / 2) - ↑(q / 3) - ↑(q / 5) + ↑(q / 30)

lemma weight (q : ℕ) : 0 ≤ w q ∧ w q ≤ 1 ∧ (1 ≤ q → q < 6 → w q = 1) := by
  have small : ∀ i : Fin 30, 0 ≤ w i ∧ w i ≤ 1 ∧ (1 ≤ i.val → i.val < 6 → w i = 1) := by
    decide
  induction q using Nat.strong_induction_on with
  | h q ih =>
    by_cases hq : q < 30
    · exact small ⟨q, hq⟩
    have e : w q = w (q - 30) := by
      have aux (n : ℕ) : w (n + 30) = w n := by
        unfold w
        rw [show (n+30)/2 = n/2+15 by omega, show (n+30)/3 = n/3+10 by omega,
          show (n+30)/5 = n/5+6 by omega, show (n+30)/30 = n/30+1 by omega]
        omega
      simpa [Nat.sub_add_cancel (show 30 ≤ q by omega)] using aux (q - 30)
    rw [e]
    exact ⟨(ih (q - 30) (by omega)).1, (ih (q - 30) (by omega)).2.1, by omega⟩

noncomputable def F (t : ℕ) :=
  T (30*t) - T (15*t) - T (10*t) - T (6*t) + T t

lemma expandF (t : ℕ) :
    F t = ∑ m ∈ range (30*t + 1), (w (30*t / m) : ℝ) * Λ m := by
  unfold F
  rw [expandT _ (30*t) le_rfl, expandT (15*t) (30*t) (by omega),
    expandT (10*t) (30*t) (by omega), expandT (6*t) (30*t) (by omega),
    expandT t (30*t) (by omega), ← sum_sub_distrib, ← sum_sub_distrib,
    ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun m _ => ?_
  have e (k : ℕ) : 30*t / m / k = 30*t / k / m := by
    rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, mul_comm m]
  unfold w
  rw [e 2, e 3, e 5, e 30, show 30*t / 2 = 15*t by omega,
    show 30*t / 3 = 10*t by omega, show 30*t / 5 = 6*t by omega,
    show 30*t / 30 = t by omega]
  simp only [Int.cast_add, Int.cast_sub, Int.cast_natCast]
  ring

lemma monoP : Monotone P := by
  intro x y h
  exact sum_le_sum_of_subset_of_nonneg (range_mono (Nat.succ_le_succ h))
    fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg

lemma sandwich (t : ℕ) : F t ≤ P (30*t) ∧ P (30*t) ≤ F t + P (5*t) := by
  rw [expandF]
  unfold P
  have e : range (5*t+1) = (range (30*t+1)).filter (fun i => i ≤ 5*t) := by
    ext i
    simp only [mem_filter, mem_range]
    omega
  rw [e, sum_filter, ← sum_add_distrib]
  constructor
  · refine sum_le_sum fun m _ => ?_
    exact mul_le_of_le_one_left ArithmeticFunction.vonMangoldt_nonneg
      (by exact_mod_cast (weight (30*t/m)).2.1)
  · refine sum_le_sum fun m hm => ?_
    split_ifs with h
    · exact le_add_of_nonneg_left (mul_nonneg (by exact_mod_cast (weight (30*t/m)).1)
        ArithmeticFunction.vonMangoldt_nonneg)
    · have hp : 0 < m := by omega
      have lo : 1 ≤ 30*t/m := (Nat.le_div_iff_mul_le hp).mpr (by
        rw [one_mul]; exact Nat.le_of_lt_succ (mem_range.mp hm))
      have hi : 30*t/m < 6 := (Nat.div_lt_iff_lt_mul hp).mpr (by omega)
      simp [(weight (30*t/m)).2.2 lo hi]

lemma flat {c d : ℕ} (hcd : c < d) (hd : d < 2*c)
    (hpp : ∀ p k : ℕ, p.Prime → 0 < k → c ≤ p ^ k → p ^ k ≤ d → 2 * p ^ k ≤ d) :
    P c = P d := by
  refine sum_subset (range_mono (Nat.succ_le_succ hcd.le)) fun m hm hn => ?_
  simp only [mem_range] at hm hn
  apply ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr
  intro h
  obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff m).mp h
  have := hpp p k hp hk (by omega) (by omega)
  omega

lemma tangent {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    x * (log y - log x) ≤ y - x := by
  rw [← log_div hy.ne' hx.ne']
  calc
    _ ≤ x * (y / x - 1) := mul_le_mul_of_nonneg_left
      (log_le_sub_one_of_pos (by positivity)) hx.le
    _ = _ := by field_simp

lemma bounds (n : ℕ) (hn : 1 ≤ n) :
    n * log n - n + 1 ≤ T n ∧ T n ≤ n * log n - n + 1 + log n := by
  induction n, hn using Nat.le_induction with
  | base => simp [T]
  | succ n hn ih =>
    have h : 0 < (n : ℝ) := by positivity
    have e : T (n+1) = T n + log (↑(n+1 : ℕ)) := sum_range_succ _ _
    rw [e, Nat.cast_add, Nat.cast_one]
    constructor
    · linarith only [ih.1, tangent h (show 0 < (n : ℝ) + 1 by positivity)]
    · linarith only [ih.2, tangent (show 0 < (n : ℝ) + 1 by positivity) h]

noncomputable def L := 14 * log 2 + 9 * log 3 + 5 * log 5

lemma Lpos : 9 ≤ L := by
  unfold L
  linarith [log_two_gt_d9, log_nonneg (show (1 : ℝ) ≤ 3 by norm_num),
    log_nonneg (show (1 : ℝ) ≤ 5 by norm_num)]

lemma approx (t : ℕ) (ht : 1 ≤ t) :
    L*t - 3 * log (30*t : ℝ) - 1 ≤ F t ∧
    F t ≤ L*t + 2 * log (30*t : ℝ) := by
  have b (k : ℕ) (hk : 1 ≤ k) (hle : k ≤ 30) :
      k*t * (log k + log t) - (k:ℝ)*t + 1 ≤ T (k*t) ∧
      T (k*t) ≤ k*t * (log k + log t) - (k:ℝ)*t + 1 + log (30*t : ℝ) := by
    have h := bounds (k*t) (by exact Nat.mul_pos hk ht)
    rw [Nat.cast_mul] at h
    have g := log_le_log (show (0:ℝ) < k*t by positivity)
      (mul_le_mul_of_nonneg_right (show (k:ℝ) ≤ 30 by exact_mod_cast hle)
        (Nat.cast_nonneg t))
    rw [log_mul (by positivity) (by positivity)] at h g
    exact ⟨h.1, h.2.trans (by linarith only [g])⟩
  have a := b 30 (by decide) le_rfl
  have c := b 15 (by decide) (by decide)
  have d := b 10 (by decide) (by decide)
  have e := b 6 (by decide) (by decide)
  have f := b 1 le_rfl (by decide)
  have l6 : log 6 = log 2 + log 3 := by rw [← log_mul (by norm_num) (by norm_num)]; norm_num
  have l10 : log 10 = log 2 + log 5 := by rw [← log_mul (by norm_num) (by norm_num)]; norm_num
  have l15 : log 15 = log 3 + log 5 := by rw [← log_mul (by norm_num) (by norm_num)]; norm_num
  have l30 : log 30 = log 6 + log 5 := by rw [← log_mul (by norm_num) (by norm_num)]; norm_num
  norm_num [l30, l15, l10, l6] at a c d e f
  unfold F L
  constructor
  · linarith only [a.1, c.2, d.2, e.2, f.1]
  · linarith only [a.2, c.1, d.1, e.1, f.2]

lemma linear : ∃ N : ℕ, 200 ≤ N ∧ ∀ t : ℕ, N ≤ t →
    99/100 * L*t ≤ F t ∧ F t ≤ 101/100 * L*t := by
  obtain ⟨N, hN⟩ := exists_nat_gt (1000 * log 30000)
  refine ⟨N + 200, by omega, ?_⟩
  intro t ht
  have ht' : 200 ≤ (t:ℝ) := by exact_mod_cast (show 200 ≤ t by omega)
  have h : (N:ℝ) ≤ t := by exact_mod_cast (show N ≤ t by omega)
  have g := tangent (show (0:ℝ) < 30000 by norm_num) (show (0:ℝ) < 30*t by positivity)
  have l := mul_le_mul_of_nonneg_right Lpos (Nat.cast_nonneg (α := ℝ) t)
  obtain ⟨lo, hi⟩ := approx t (by omega)
  constructor <;> linarith

lemma upper (N : ℕ) (hN : 200 ≤ N)
    (hu : ∀ t : ℕ, N ≤ t → F t ≤ 101/100 * L*t) (t : ℕ) :
    P (30*t) ≤ 122/100 * L*t + P (30*N) := by
  have hl : 0 ≤ L := by linarith [Lpos]
  induction t using Nat.strong_induction_on with
  | h t ih =>
    by_cases h : N ≤ t
    · let u := t/6 + 1
      have hut : u < t := by unfold u; omega
      have hu' : 600 * (u : ℝ) ≤ 103 * t := by
        exact_mod_cast (show 600 * u ≤ 103 * t by unfold u; omega)
      have hh := mul_le_mul_of_nonneg_left hu' hl
      have hp := monoP (show 5*t ≤ 30*u by unfold u; omega)
      linarith only [(sandwich t).2, hu t h, hp, ih u hut, hh,
        mul_nonneg hl (Nat.cast_nonneg (α := ℝ) t)]
    · exact (monoP (show 30*t ≤ 30*N by omega)).trans (le_add_of_nonneg_left (by positivity))

lemma gap : ∃ B : ℕ, ∀ c d : ℕ, B ≤ c → c < d → P c = P d → 4*d < 5*c := by
  obtain ⟨N, hN, hf⟩ := linear
  obtain ⟨M, hM⟩ := exists_nat_gt (100 * (P (30*N) + 4*L))
  refine ⟨30 * (N + M), ?_⟩
  intro c d hc hcd he
  by_contra! h
  let t := d/30
  let u := c/30 + 1
  have hl : 0 ≤ L := by linarith [Lpos]
  have low := (hf t (by unfold t; omega)).1.trans (sandwich t).1
  have high := upper N hN (fun i hi => (hf i hi).2) u
  have h1 := monoP (show 30*t ≤ d by unfold t; omega)
  have h2 := monoP (show c ≤ 30*u by unfold u; omega)
  have h3 : 5 * (u : ℝ) ≤ 4 * t + 9 := by
    exact_mod_cast (show 5*u ≤ 4*t + 9 by unfold u t; omega)
  have h4 : (M : ℝ) ≤ t := by exact_mod_cast (show M ≤ t by unfold t; omega)
  linarith only [low, high, he, h1, h2, mul_le_mul_of_nonneg_left h3 hl,
    mul_le_mul_of_nonneg_right Lpos (Nat.cast_nonneg (α := ℝ) t), h4, hM, hl]

lemma harmonic (a b : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) :
    (∑ i ∈ Icc a b, (i : ℝ)⁻¹) ≤ (a:ℝ)⁻¹ + log ((b:ℝ)/a) := by
  have ha' : 0 < (a:ℝ) := by positivity
  rw [log_div (ne_of_gt (show 0 < (b:ℝ) by exact_mod_cast ha.trans hab)) ha'.ne']
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hb ih =>
    rw [sum_Icc_succ_top (by omega), Nat.cast_add, Nat.cast_one]
    have h : 0 < (b:ℝ) := by exact_mod_cast ha.trans hb
    have h' : 0 < (b:ℝ) + 1 := by positivity
    have g : ((b:ℝ)+1)⁻¹ ≤ log ((b:ℝ)+1) - log b := by
      rw [inv_eq_one_div, div_le_iff₀ h']
      linarith only [tangent h' h]
    linarith only [ih, g]

end E288Gap

open E288Gap

theorem OMA.solution : OMA.R_Erdos288_erdos_288_R2_H2_R4.H3 := by
  obtain ⟨B, hB⟩ := gap
  refine ⟨B + 100, ?_⟩
  intro a b c d n ha hab hb hbc hcd hd hpp _ _ _ hs
  by_contra! h
  have hgap := hB c d (by omega) hcd (flat hcd hd hpp)
  have he : (∑ i ∈ Icc a b, (i:ℝ)⁻¹) + (∑ i ∈ Icc c d, (i:ℝ)⁻¹) = (n:ℝ) := by
    have e := congrArg (fun q : ℚ => (q:ℝ)) hs
    push_cast at e
    exact e
  have hn : 0 < (n:ℝ) := by
    rw [← he]
    apply add_pos_of_pos_of_nonneg
    · refine sum_pos (fun i hi => ?_) ⟨a, mem_Icc.mpr ⟨le_rfl, hab⟩⟩
      have := ha.trans (mem_Icc.mp hi).1
      positivity
    · exact sum_nonneg fun _ _ => by positivity
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n from Nat.cast_pos.mp hn)
  have ha' : 50 ≤ (a:ℝ) := by exact_mod_cast (show 50 ≤ a by omega)
  have hc' : 50 ≤ (c:ℝ) := by exact_mod_cast (show 50 ≤ c by omega)
  have ia : (a:ℝ)⁻¹ ≤ 1/50 := by
    rw [inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) ha'
  have ic : (c:ℝ)⁻¹ ≤ 1/50 := by
    rw [inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) hc'
  have pb : 0 < b := by omega
  have pc : 0 < c := by omega
  have pd : 0 < d := by omega
  have lab : log ((b:ℝ)/a) ≤ log 2 := by
    apply log_le_log (by positivity)
    rw [div_le_iff₀ (by positivity)]
    exact_mod_cast hb.le
  have lcd : log ((d:ℝ)/c) ≤ 1/4 := by
    apply (log_le_sub_one_of_pos (by positivity)).trans
    have g : 4 * (d:ℝ) < 5*c := by exact_mod_cast hgap
    rw [sub_le_iff_le_add, div_le_iff₀ (by positivity)]
    linarith
  linarith only [he, hn', harmonic a b ha hab, harmonic c d (by omega) hcd.le,
    ia, ic, lab, lcd, log_two_lt_d9]
