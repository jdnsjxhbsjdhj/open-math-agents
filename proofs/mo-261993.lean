import OMAStatements.S_mo_261993
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_261993 Finset

section gen
variable {Ω : Type} [Fintype Ω] [DecidableEq Ω] {P : Matrix Ω Ω ℝ}

lemma pow_stoch (h : IsStochastic P) (T : ℕ) : IsStochastic (P ^ T) := by
  induction T with
  | zero =>
    refine ⟨fun x y => ?_, fun x => ?_⟩
    · rw [pow_zero, Matrix.one_apply]; split_ifs <;> norm_num
    · simp [Matrix.one_apply]
  | succ T ih =>
    refine ⟨fun x y => ?_, fun x => ?_⟩
    · rw [pow_succ, Matrix.mul_apply]
      exact sum_nonneg fun z _ => mul_nonneg (ih.1 _ _) (h.1 _ _)
    · simp only [pow_succ, Matrix.mul_apply]
      rw [sum_comm]
      simp only [← mul_sum, h.2, mul_one, ih.2]

lemma reach_add (a b : ℕ) (A : Ω) (L : Finset Ω) :
    reach P (a + b) A L = ∑ y, (P ^ a) A y * reach P b y L := by
  simp only [reach, pow_add, Matrix.mul_apply, mul_sum]
  rw [sum_comm]

lemma reach_one (A : Ω) (L : Finset Ω) : reach P 1 A L = ∑ y ∈ L, P A y := by
  simp [reach]

lemma reach_nonneg (h : IsStochastic P) (T : ℕ) (A : Ω) (L : Finset Ω) : 0 ≤ reach P T A L :=
  sum_nonneg fun y _ => (pow_stoch h T).1 _ _

lemma reach_le_one (h : IsStochastic P) (T : ℕ) (A : Ω) (L : Finset Ω) : reach P T A L ≤ 1 := by
  rw [← (pow_stoch h T).2 A]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun y _ _ => (pow_stoch h T).1 _ _

lemma sum_ite_reach (T : ℕ) (A : Ω) (L : Finset Ω) (c : ℝ) :
    ∑ y, (P ^ T) A y * (if y ∈ L then c else 0) = c * reach P T A L := by
  simp only [reach, mul_ite, mul_zero, sum_ite_mem, univ_inter, mul_sum]
  exact sum_congr rfl fun _ _ => mul_comm _ _

lemma stage (h : IsStochastic P) {U V : Finset Ω} {p e : ℝ} (hp1 : p ≤ 1) (hp : 0 ≤ p)
    (he : 0 ≤ e) (hUV : U ⊆ V)
    (adv : ∀ x ∈ V, p ≤ ∑ y ∈ U, P x y) (lV : ∀ x ∈ V, 1 - e ≤ ∑ y ∈ V, P x y)
    (lU : ∀ x ∈ U, 1 - e ≤ ∑ y ∈ U, P x y) (x : Ω) (hx : x ∈ V) (m : ℕ) :
    1 - m * e ≤ reach P m x V ∧ 1 - (1 - p) ^ m - m * e ≤ reach P m x U := by
  induction m with
  | zero =>
    refine ⟨?_, ?_⟩
    · simp [reach, Matrix.one_apply, hx]
    · simpa using reach_nonneg h 0 x U
  | succ m ih =>
    obtain ⟨h1, h2⟩ := ih
    have a1 := reach_le_one h m x U
    have b1 := reach_le_one h m x V
    refine ⟨?_, ?_⟩
    · have : (1 - e) * reach P m x V ≤ reach P (m + 1) x V := by
        rw [reach_add, ← sum_ite_reach]
        refine sum_le_sum fun y _ => mul_le_mul_of_nonneg_left ?_ ((pow_stoch h m).1 _ _)
        split_ifs with hy
        · rw [reach_one]; exact lV y hy
        · exact reach_nonneg h _ _ _
      push_cast
      nlinarith
    · have : (1 - e - p) * reach P m x U + p * reach P m x V ≤ reach P (m + 1) x U := by
        rw [reach_add, ← sum_ite_reach, ← sum_ite_reach, ← sum_add_distrib]
        refine sum_le_sum fun y _ => ?_
        rw [← mul_add]
        refine mul_le_mul_of_nonneg_left ?_ ((pow_stoch h m).1 _ _)
        by_cases hy : y ∈ U
        · rw [if_pos hy, if_pos (hUV hy), reach_one]; linarith [lU y hy]
        · by_cases hy' : y ∈ V
          · rw [if_neg hy, if_pos hy', reach_one]; linarith [adv y hy']
          · rw [if_neg hy, if_neg hy', add_zero]; exact reach_nonneg h _ _ _
      have k1 := mul_le_mul_of_nonneg_left h2 (sub_nonneg.2 hp1)
      have k2 := mul_le_mul_of_nonneg_left h1 hp
      have k3 := mul_le_mul_of_nonneg_left a1 he
      push_cast
      rw [pow_succ]
      nlinarith

lemma ladder (h : IsStochastic P) (n : ℕ) (S : ℕ → Finset Ω) (p e : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (he : 0 ≤ e) (H : IsLadder P n S p e) (m : ℕ) (A : Ω) (hA : A ∈ S 0) :
    (1 - (1 - p) ^ m) ^ n - (n * m : ℕ) * e ≤ reach P (n * m) A (S n) := by
  have r0 : 0 ≤ 1 - (1 - p) ^ m := sub_nonneg.2 (pow_le_one₀ (by linarith) (by linarith))
  have r1 : 1 - (1 - p) ^ m ≤ 1 := by
    have : 0 ≤ (1 - p) ^ m := pow_nonneg (by linarith) _
    linarith
  suffices ∀ k ≤ n, (1 - (1 - p) ^ m) ^ k - (k * m : ℕ) * e ≤ reach P (k * m) A (S k) from
    this n le_rfl
  intro k
  induction k with
  | zero => intro _; simp [reach, Matrix.one_apply, hA]
  | succ k ih =>
    intro hk
    have ih := ih (by omega)
    have key : (1 - (1 - p) ^ m - m * e) * reach P (k * m) A (S k)
        ≤ reach P ((k + 1) * m) A (S (k + 1)) := by
      rw [Nat.succ_mul, reach_add, ← sum_ite_reach]
      refine sum_le_sum fun y _ => mul_le_mul_of_nonneg_left ?_ ((pow_stoch h _).1 _ _)
      split_ifs with hy
      · exact (stage h hp1 hp he (H.decreasing k hk) (H.advance k hk) (H.longevity k (by omega))
          (H.longevity (k + 1) hk) y hy m).2
      · exact reach_nonneg h _ _ _
    have c1 := reach_le_one h (k * m) A (S k)
    have me : 0 ≤ (m : ℝ) * e := by positivity
    have kme : 0 ≤ (k : ℝ) * m * e := by positivity
    have k1 := mul_le_mul_of_nonneg_left ih r0
    have k2 := mul_le_mul_of_nonneg_left c1 me
    have k3 := mul_le_mul_of_nonneg_right r1 kme
    push_cast at *
    rw [pow_succ]
    nlinarith

lemma direct (h : IsStochastic P) (L : Finset Ω) (q : ℝ) (hq : 0 ≤ q)
    (H : ∀ x ∉ L, ∑ y ∈ L, P x y ≤ q) (T : ℕ) (A : Ω) (hA : A ∉ L) :
    reach P T A L ≤ T * q := by
  induction T with
  | zero =>
    simp only [reach, pow_zero, Matrix.one_apply]
    simp [hA]
  | succ T ih =>
    have : reach P (T + 1) A L ≤ 1 * reach P T A L + q := by
      rw [reach_add, ← sum_ite_reach]
      have e1 : q = ∑ y, (P ^ T) A y * q := by rw [← sum_mul, (pow_stoch h T).2, one_mul]
      conv_rhs => rw [e1]
      rw [← sum_add_distrib]
      refine sum_le_sum fun y _ => ?_
      rw [← mul_add]
      refine mul_le_mul_of_nonneg_left ?_ ((pow_stoch h _).1 _ _)
      split_ifs with hy
      · linarith [reach_le_one h 1 y L]
      · rw [reach_one]; linarith [H y hy]
    push_cast
    linarith
end gen

section parts
variable {n : ℕ} {p : ℝ}

lemma parts_sum (keep : Prop) [Decidable keep] (X : Finset (Fin n)) (L : Finset (Finset (Fin n))) :
    ∑ Y ∈ L, parts n p keep X Y = ∑ R : Finset (Fin n), p ^ R.card * (1 - p) ^ (n - R.card) *
      (if (if X = Finset.univ ∨ keep then X ∪ R else R) ∈ L then 1 else 0) := by
  simp only [parts]
  rw [sum_comm]
  refine sum_congr rfl fun R _ => ?_
  rw [← mul_sum, sum_ite_eq]

lemma w_sum : ∑ R : Finset (Fin n), p ^ R.card * (1 - p) ^ (n - R.card) = 1 := by
  have := Fintype.sum_pow_mul_eq_add_pow (Fin n) p (1 - p)
  simpa using this

lemma w_nonneg (hp : 0 ≤ p) (hp1 : p ≤ 1) (R : Finset (Fin n)) :
    0 ≤ p ^ R.card * (1 - p) ^ (n - R.card) :=
  mul_nonneg (pow_nonneg hp _) (pow_nonneg (by linarith) _)

lemma w_mem (i : Fin n) :
    ∑ R : Finset (Fin n), p ^ R.card * (1 - p) ^ (n - R.card) * (if i ∈ R then 1 else 0) = p := by
  have h1 : ∑ R ∈ (univ.erase i).powerset, p ^ R.card * (1 - p) ^ (n - R.card) = 1 - p := by
    have h2 := Finset.sum_pow_mul_eq_add_pow p (1 - p) (univ.erase i)
    have hc : (univ.erase i).card = n - 1 := by simp
    have hn := i.pos
    rw [hc, add_sub_cancel, one_pow] at h2
    have h2' := congrArg (fun t => (1 - p) * t) h2
    simp only [mul_one, mul_sum] at h2'
    refine Eq.trans ?_ h2'
    refine sum_congr rfl fun R hR => ?_
    have := card_le_card (mem_powerset.1 hR)
    rw [hc] at this
    rw [show n - R.card = (n - 1 - R.card) + 1 by omega, pow_succ]
    ring
  have h3 : ∑ R : Finset (Fin n), p ^ R.card * (1 - p) ^ (n - R.card) * (if i ∈ R then 0 else 1)
      = 1 - p := by
    refine Eq.trans ?_ h1
    simp only [mul_ite, mul_zero, mul_one]
    rw [sum_ite, sum_const_zero, zero_add]
    refine sum_congr ?_ fun _ _ => rfl
    ext R
    simp [subset_erase]
  have h4 := w_sum (n := n) (p := p)
  have h5 : ∑ R : Finset (Fin n), p ^ R.card * (1 - p) ^ (n - R.card) * (if i ∈ R then 1 else 0)
    + ∑ R : Finset (Fin n), p ^ R.card * (1 - p) ^ (n - R.card) * (if i ∈ R then 0 else 1)
      = 1 := by
    refine Eq.trans ?_ h4
    rw [← sum_add_distrib]
    refine sum_congr rfl fun R _ => ?_
    split_ifs <;> ring
  linarith

lemma parts_stoch (keep : Prop) [Decidable keep] (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    IsStochastic (parts n p keep) := by
  refine ⟨fun X Y => sum_nonneg fun R _ => mul_nonneg (w_nonneg hp hp1 R) ?_, fun X => ?_⟩
  · split_ifs <;> norm_num
  · rw [parts_sum]; simpa using w_sum

lemma parts_ladder (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    IsLadder (parts n p True) n (fun k => univ.filter fun X => k ≤ X.card) p 0 := by
  refine ⟨fun k _ X hX => ?_, fun k hk X hX => ?_, fun k _ X hX => ?_⟩
  · simp only [mem_filter, mem_univ, true_and] at *; omega
  · simp only [mem_filter, mem_univ, true_and] at hX
    have : ∃ i, ∀ R : Finset (Fin n), i ∈ R → k + 1 ≤ (X ∪ R).card := by
      by_cases hu : X = univ
      · refine ⟨⟨k, hk⟩, fun R _ => ?_⟩
        have := card_le_card (subset_union_left (s₁ := X) (s₂ := R))
        rw [hu, card_univ, Fintype.card_fin] at this
        rw [hu]
        omega
      · obtain ⟨i, hi⟩ : ∃ i, i ∉ X := by
          by_contra hc; push Not at hc; exact hu (eq_univ_iff_forall.2 hc)
        refine ⟨i, fun R hR => ?_⟩
        have := card_le_card (show insert i X ⊆ X ∪ R from
          insert_subset (mem_union_right _ hR) subset_union_left)
        rw [card_insert_of_notMem hi] at this
        omega
    obtain ⟨i, hi⟩ := this
    rw [parts_sum]
    conv_lhs => rw [← w_mem (p := p) i]
    refine sum_le_sum fun R _ => mul_le_mul_of_nonneg_left ?_ (w_nonneg hp hp1 R)
    by_cases hR : i ∈ R
    · have := hi R hR
      rw [if_pos hR, if_pos (Or.inr trivial), if_pos (by simpa using this)]
    · rw [if_neg hR]; split_ifs <;> norm_num
  · simp only [mem_filter, mem_univ, true_and] at hX
    rw [parts_sum, sub_zero]
    conv_lhs => rw [← w_sum (n := n) (p := p)]
    refine sum_le_sum fun R _ => ?_
    have : k ≤ (X ∪ R).card := hX.trans (card_le_card subset_union_left)
    simp [this]

lemma parts_direct (X : Finset (Fin n)) (hX : X ∉ ({univ} : Finset (Finset (Fin n)))) :
    ∑ Y ∈ {univ}, parts n p False X Y ≤ p ^ n := by
  rw [parts_sum]
  have : X ≠ univ := by simpa using hX
  simp [this]

end parts
end OMA_Helpers

open OMA_Helpers OMA.S_mo_261993 in
theorem OMA.solution : type_of% @OMA.S_mo_261993.main := by
  refine ⟨fun Ω _ _ P h n S p e hp hp1 he H m A hA => ladder h n S p e hp hp1 he H m A hA,
    fun Ω _ _ P h L q hq H T A hA => direct h L q hq H T A hA, fun n hn d hd => ?_⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  obtain ⟨K, hK⟩ : ∃ K : ℕ, Real.exp (-1) ^ K < d / n :=
    exists_pow_lt_of_lt_one (by positivity) (by simp)
  obtain ⟨M, hM⟩ := exists_nat_gt ((n * K : ℝ) / d)
  have hM0 : (0 : ℝ) < M := lt_of_le_of_lt (by positivity) hM
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast (by exact_mod_cast hM0 : 0 < M)
  have hp : (0 : ℝ) < 1 / M := by positivity
  have hp1 : (1 : ℝ) / M ≤ 1 := by rw [div_le_one hM0]; exact hM1
  refine ⟨1 / M, hp, hp1, parts_stoch _ hp.le hp1, parts_stoch _ hp.le hp1, n * (M * K), ?_, ?_⟩
  · have h1 := ladder (parts_stoch True hp.le hp1) n _ _ 0 hp.le hp1 le_rfl
      (parts_ladder (n := n) hp.le hp1) (M * K) ∅ (by simp)
    have h2 : (Finset.univ.filter fun X : Finset (Fin n) => n ≤ X.card) = {Finset.univ} := by
      ext X
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      rw [← Finset.card_eq_iff_eq_univ, Fintype.card_fin]
      have := Finset.card_le_univ X
      rw [Fintype.card_fin] at this
      omega
    simp only [h2, mul_zero, sub_zero] at h1
    refine le_trans ?_ h1
    have h3 : (1 - 1 / (M : ℝ)) ^ (M * K) ≤ Real.exp (-1) ^ K := by
      rw [pow_mul]
      refine pow_le_pow_left₀ (pow_nonneg (by linarith) _) ?_ _
      have := pow_le_pow_left₀ (by linarith) (Real.one_sub_le_exp_neg (1 / (M : ℝ))) M
      refine this.trans (le_of_eq ?_)
      rw [← Real.exp_nat_mul]
      congr 1
      field_simp
    have h0 : 0 ≤ (1 - 1 / (M : ℝ)) ^ (M * K) := pow_nonneg (by linarith) _
    have h5 : (1 - 1 / (M : ℝ)) ^ (M * K) ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    have h4 := one_add_mul_le_pow (a := -(1 - 1 / (M : ℝ)) ^ (M * K)) (by linarith) n
    rw [← sub_eq_add_neg] at h4
    refine le_trans ?_ h4
    have h6 := (h3.trans hK.le)
    rw [le_div_iff₀ hn0] at h6
    linarith
  · refine (direct (parts_stoch False hp.le hp1) _ ((1 / (M : ℝ)) ^ n) (by positivity)
      (parts_direct (n := n)) _ ∅ ?_).trans ?_
    · have : NeZero n := ⟨by omega⟩
      simpa using (Finset.univ_nonempty (α := Fin n)).ne_empty.symm
    · have h1 : (1 / (M : ℝ)) ^ n ≤ (1 / (M : ℝ)) ^ 2 := pow_le_pow_of_le_one hp.le hp1 hn
      rw [div_lt_iff₀ hd] at hM
      calc ((n * (M * K) : ℕ) : ℝ) * (1 / (M : ℝ)) ^ n
          ≤ ((n * (M * K) : ℕ) : ℝ) * (1 / (M : ℝ)) ^ 2 :=
            mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
        _ = n * K / M := by push_cast; field_simp
        _ ≤ d := by rw [div_le_iff₀ hM0]; linarith
