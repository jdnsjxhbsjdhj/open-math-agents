import OMAStatements.S_mo_464377
import Mathlib

namespace OMA_H_O
open Complex Filter ArithmeticFunction OMA.S_mo_464377
open scoped Topology ArithmeticFunction.zeta

lemma dv (n : ℕ) : divSq n = ((n.divisors.card ^ 2 : ℕ) : ℂ) := by
  by_cases h : n = 0 <;> simp [divSq, h]

lemma z1 (n : ℕ) (h : ∃ k : ℕ, 1 ≤ k ∧ n = k * k) : zetaSq n = 1 := by
  classical exact if_pos h

lemma z0 (n : ℕ) (h : ¬ ∃ k : ℕ, 1 ≤ k ∧ n = k * k) : zetaSq n = 0 := by
  classical exact if_neg h

lemma dm : divSq.IsMultiplicative :=
  ⟨by simp [dv], fun h => by rw [dv, dv, dv, h.card_divisors_mul]; push_cast; ring⟩

lemma sqf (m n k : ℕ) (h : m.Coprime n) (hk : 1 ≤ k) (e : m * n = k * k) :
    ∃ d : ℕ, 1 ≤ d ∧ m = d * d := by
  obtain ⟨d, hd⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.2 h : IsUnit (gcd m n))
    (e.trans (sq k).symm)
  refine ⟨d, Nat.pos_of_ne_zero ?_, hd.trans (sq d)⟩
  rintro rfl
  simp [hd] at e
  omega

lemma zm : zetaSq.IsMultiplicative := by
  refine ⟨z1 1 ⟨1, le_rfl, rfl⟩, fun {m n} h => ?_⟩
  by_cases h1 : ∃ k : ℕ, 1 ≤ k ∧ m = k * k
  · by_cases h2 : ∃ k : ℕ, 1 ≤ k ∧ n = k * k
    · rw [z1 m h1, z1 n h2]
      obtain ⟨a, ha, rfl⟩ := h1
      obtain ⟨b, hb, rfl⟩ := h2
      rw [z1 _ ⟨a * b, Nat.mul_pos ha hb, by ring⟩, one_mul]
    · rw [z0 n h2, mul_zero,
        z0 (m * n) fun ⟨k, hk, e⟩ => h2 (sqf n m k h.symm hk ((mul_comm n m).trans e))]
  · rw [z0 m h1, zero_mul, z0 (m * n) fun ⟨k, hk, e⟩ => h1 (sqf m n k h hk e)]

lemma zpow (p : ℕ) (hp : p.Prime) (m : ℕ) : ∀ k : ℕ,
    ((ζ : ArithmeticFunction ℂ) ^ (m+1)) (p ^ k) = ((k + m).choose m : ℂ) := by
  induction m with
  | zero => simp [natCoe_apply, zeta_apply, hp.ne_zero]
  | succ m ih =>
    intro k
    rw [pow_succ, coe_mul_zeta_apply, Nat.sum_divisors_prime_pow hp]
    simp only [ih]
    rw [← Nat.cast_sum, Nat.sum_range_add_choose]
    rfl

lemma dp (p k : ℕ) (hp : p.Prime) : divSq (p ^ k) = (((k + 1) ^ 2 : ℕ) : ℂ) := by
  rw [dv, Nat.divisors_prime_pow hp]
  simp

lemma ch (k : ℕ) : Nat.choose (k + 5) 3 = Nat.choose (k + 3) 3 + (k + 3) ^ 2 := by
  have a := Nat.choose_succ_succ' (k + 4) 2
  have b := Nat.choose_succ_succ' (k + 3) 2
  have c : ((k + 4).choose 2 + (k + 3).choose 2 : ℚ) = (k + 3) ^ 2 := by
    push_cast [Nat.cast_choose_two]
    ring
  norm_num [add_assoc] at a b
  norm_cast at c
  omega

lemma zp (p j : ℕ) (hp : p.Prime) : zetaSq (p ^ j) = if Even j then 1 else 0 := by
  split_ifs with h
  · obtain ⟨i, rfl⟩ := h
    exact z1 _ ⟨p ^ i, pow_pos hp.pos _, by rw [pow_add]⟩
  · apply z0
    rintro ⟨k, -, e⟩
    obtain ⟨i, -, rfl⟩ := (Nat.dvd_prime_pow hp).1 (Dvd.intro _ e.symm)
    rw [← pow_add] at e
    exact h ⟨i, Nat.pow_right_injective hp.two_le e⟩

lemma S (k : ℕ) : ∑ j ∈ Finset.range (k+1), (if Even j then (1:ℂ) else 0) * (((k - j + 1) ^ 2 : ℕ) : ℂ)
    = ((k+3).choose 3 : ℂ) := by
  induction k using Nat.twoStepInduction with
  | zero => rw [Finset.sum_range_one]; simp
  | one => simp [Finset.sum_range_succ, Nat.choose]; norm_num
  | more k ih _ =>
    rw [Finset.sum_range_succ', Finset.sum_range_succ']
    have e : ∀ j, k + 2 - (j + 1 + 1) = k - j := fun j => by omega
    simp only [e, Nat.even_add_one, not_not, ih]
    rw [show k + 2 + 3 = k + 5 from rfl, ch k]
    simp
    ring

lemma conv : zetaSq * divSq = (ζ : ArithmeticFunction ℂ) ^ 4 := by
  refine ((zm.mul dm).eq_iff_eq_on_prime_powers _ _ isMultiplicative_zeta.natCast.pow).2
    fun p k hp => ?_
  rw [zpow p hp 3 k, ← S k, mul_apply, Nat.sum_divisorsAntidiagonal (fun a b => zetaSq a * divSq b),
    Nat.sum_divisors_prime_pow hp]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Nat.pow_div (Finset.mem_range_succ_iff.1 hj) hp.pos, zp p j hp, dp p _ hp]

lemma l4 (s : ℂ) (hs : 1 < s.re) :
    LSeriesHasSum ⇑((ζ : ArithmeticFunction ℂ) ^ 4) s (riemannZeta s ^ 4) := by
  have h : LSeriesHasSum (ζ : ArithmeticFunction ℂ) s _ := LSeriesHasSum_zeta hs
  simp only [pow_succ, pow_zero, one_mul]
  exact LSeriesHasSum_mul (LSeriesHasSum_mul (LSeriesHasSum_mul h h) h) h

lemma sd (s : ℂ) (hs : 1 < s.re) : LSeriesSummable (fun n => divSq n) s := by
  refine Summable.of_norm_bounded (l4 s hs).summable.norm fun n => LSeries.norm_term_le s ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  have ha : ∀ n, ∃ a : ℕ, zetaSq n = a := fun n => by
    by_cases h : ∃ k : ℕ, 1 ≤ k ∧ n = k * k
    · exact ⟨1, by simp [z1 n h]⟩
    · exact ⟨0, by simp [z0 n h]⟩
  choose a ha using ha
  rw [← conv, mul_apply]
  simp only [ha, dv, ← Nat.cast_mul, ← Nat.cast_sum, Complex.norm_natCast, Nat.cast_le]
  exact le_trans (by simp [Nat.cast_eq_one.1 ((ha 1).symm.trans (z1 1 ⟨1, le_rfl, rfl⟩))])
    (Finset.single_le_sum (by simp) (show (1, n) ∈ _ by simp [hn]))

lemma re2 (s : ℂ) (hs : 1 < s.re) : 1 < (2 * s).re := by
  simp; linarith

lemma ls (s : ℂ) (hs : 1 < s.re) : LSeriesHasSum (fun n => zetaSq n) s (riemannZeta (2 * s)) :=
  (Function.Injective.hasSum_iff (g := fun n : ℕ => n * n) (fun a b h => Nat.mul_self_inj.1 h)
    fun n hn => by simp [LSeries.term, z0 n fun ⟨k, _, e⟩ => hn ⟨k, e.symm⟩]).1
    ((LSeriesHasSum_one (re2 s hs)).congr_fun fun n => by
      rcases eq_or_ne n 0 with rfl | hn
      · simp
      · simp [hn, z1 _ ⟨n, Nat.pos_of_ne_zero hn, rfl⟩, cpow_ofNat_mul, natCast_mul_natCast_cpow,
          sq])

lemma nz (s : ℂ) (hs : 1 < s.re) : riemannZeta (2 * s) ≠ 0 :=
  riemannZeta_ne_zero_of_one_lt_re (re2 s hs)

lemma ram (s : ℂ) (hs : 1 < s.re) :
    LSeries (fun n ↦ divSq n) s = riemannZeta s ^ 4 / riemannZeta (2 * s) := by
  rw [eq_div_iff (nz s hs), ← (l4 s hs).LSeries_eq, ← conv,
    LSeries_mul' (ls s hs).LSeriesSummable (sd s hs), (ls s hs).LSeries_eq, mul_comm]

lemma pole : Tendsto (fun s : ℂ ↦ (s - 1) ^ 4 * (riemannZeta s ^ 4 / riemannZeta (2 * s)))
      (𝓝[≠] (1 : ℂ)) (𝓝 (6 / (Real.pi : ℂ) ^ 2)) := by
  have c : ContinuousAt (fun s : ℂ => riemannZeta (2 * s)) 1 :=
    (differentiableAt_riemannZeta (by norm_num)).continuousAt.comp (f := (2 * ·)) (by fun_prop)
  convert (riemannZeta_residue_one.pow 4).mul ((c.tendsto.mono_left nhdsWithin_le_nhds).inv₀
    (by simp [riemannZeta_two, Real.pi_ne_zero])) using 1
  · ext
    ring
  · simp [riemannZeta_two]

lemma gen (x : ℝ) (hx : |x| < 1) :
      HasSum (fun k : ℕ ↦ ((k + 1 : ℝ) ^ 2) * x ^ k) ((1 + x) / (1 - x) ^ 3) := by
  have h0 : 1 - x ≠ 0 := by linarith [(abs_lt.1 hx).2]
  convert ((hasSum_choose_mul_geometric_of_norm_lt_one (r := x) 2 hx).mul_left 2).sub
    (hasSum_choose_mul_geometric_of_norm_lt_one (r := x) 1 hx) using 1
  · rfl
  · ext k
    rw [Nat.cast_choose_two, Nat.choose_one_right]
    push_cast
    ring
  · field_simp
    ring

end OMA_H_O

theorem OMA.solution : type_of% @OMA.S_mo_464377.main :=
  ⟨⟨OMA_H_O.dm, OMA_H_O.zm, fun p k hp => ⟨OMA_H_O.zpow p hp 3 k, OMA_H_O.dp p k hp⟩,
    OMA_H_O.ch, OMA_H_O.conv⟩,
    fun s hs => ⟨OMA_H_O.sd s hs, (OMA_H_O.ls s hs).LSeries_eq, OMA_H_O.nz s hs⟩,
    OMA_H_O.ram, OMA_H_O.pole, OMA_H_O.gen⟩
