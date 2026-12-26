import OMAReductions.R_Erdos287_erdos_287_variants_prime_conjecture_R2_H3_R1_H2_R1

/-! Bound the weighted prime sum by splitting the logarithmic band into twenty
intervals of width D = log (2N) / 120. The factorial identity and Chebyshev's
bound give a uniform error of at most 9 for the sum of Λ(r)/r on each interval. -/

open Finset Real
open scoped ArithmeticFunction

namespace BandEstimate
noncomputable section

def S (n : ℕ) := ∑ d ∈ Ioc 0 n, Λ d / (d : ℝ)

lemma identity (n : ℕ) :
    log (n.factorial : ℝ) = ∑ d ∈ Ioc 0 n, (↑(n / d) : ℝ) * Λ d := by
  have h (k : ℕ) : log (k.factorial : ℝ) = ∑ i ∈ range k, log ((i+1 : ℕ) : ℝ) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.factorial_succ, Nat.cast_mul, log_mul (by positivity) (by positivity),
        ih, sum_range_succ, add_comm]
  rw [h]
  calc
    _ = ∑ i ∈ range n, ∑ d ∈ Ioc 0 n, if d ∣ i+1 then Λ d else 0 := by
      refine sum_congr rfl fun i hi => ?_
      rw [← sum_filter, ← ArithmeticFunction.vonMangoldt_sum]
      congr 1
      ext d
      simp only [Nat.mem_divisors, mem_filter, mem_Ioc]
      have hn := mem_range.mp hi
      constructor
      · rintro ⟨hd, _⟩
        exact ⟨⟨Nat.pos_of_dvd_of_pos hd (by omega), (Nat.le_of_dvd (by omega) hd).trans hn⟩, hd⟩
      · exact fun hd => ⟨hd.2, by omega⟩
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun d _ => ?_
      rw [← sum_filter, sum_const, Nat.card_multiples, nsmul_eq_mul]

lemma bounds (x : ℝ) (hx : 1 ≤ x) :
    log x - 2 ≤ S ⌊x⌋₊ ∧ S ⌊x⌋₊ ≤ log x + 7 := by
  let n := ⌊x⌋₊
  have hn : 1 ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ ⌊x⌋₊ from (Nat.le_floor_iff (by linarith : 0 ≤ x)).mpr (by simpa))
  have hp : 0 < (n : ℝ) := by linarith
  have hle : (n : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hf : 0 < (n.factorial : ℝ) := by positivity
  have h₁ : log (n.factorial : ℝ) ≤ n * S n := by
    rw [identity, S, mul_sum]
    refine sum_le_sum fun d _ => ?_
    rw [← mul_div_assoc, mul_comm (n : ℝ), mul_div_assoc, mul_comm]
    exact mul_le_mul_of_nonneg_left Nat.cast_div_le ArithmeticFunction.vonMangoldt_nonneg
  have h₂ : n * S n ≤ log (n.factorial : ℝ) + (log 4 + 4) * n := by
    apply le_trans _ (add_le_add le_rfl (Chebyshev.psi_le_const_mul_self hp.le))
    rw [identity, Chebyshev.psi, Nat.floor_natCast, S, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun d hd => ?_
    have hd' := (mem_Ioc.mp hd).1
    have he : (n : ℝ) / d ≤ (↑(n / d) : ℝ) + 1 := by
      apply (div_le_iff₀ (by positivity : (0:ℝ) < d)).mpr
      norm_cast
      rw [add_mul, mul_comm (n/d), one_mul]
      have := Nat.mod_lt n hd'
      have := Nat.div_add_mod n d
      omega
    convert mul_le_mul_of_nonneg_right he (@ArithmeticFunction.vonMangoldt_nonneg d) using 1 <;> ring
  have h₃ := log_le_log (div_pos (pow_pos hp n) hf) (pow_div_factorial_le_exp n hp.le n)
  rw [log_div (by positivity) hf.ne', log_pow, log_exp] at h₃
  have h₄ := log_le_log hf (show (n.factorial : ℝ) ≤ (n : ℝ)^n by
    exact_mod_cast Nat.factorial_le_pow n)
  rw [log_pow] at h₄
  have h₅ := log_le_log (show 0 < x by linarith) (show x ≤ 2*n by
    have : x < (n : ℝ) + 1 := Nat.lt_floor_add_one x
    linarith)
  rw [log_mul (by norm_num) hp.ne'] at h₅
  change log x - 2 ≤ S n ∧ S n ≤ log x + 7
  constructor
  · apply le_of_mul_le_mul_left _ hp
    nlinarith [log_two_lt_d9]
  · apply le_of_mul_le_mul_left _ hp
    nlinarith [log_le_log hp hle, log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)]

lemma numeric :
    (∑ i ∈ range 20, (120 : ℝ) / ((40+i)*(80-i))) ≤ 6953/10000 := by
  norm_num [sum_range_succ]


def cut (D : ℝ) (i : ℕ) := ⌊exp ((40+i)*D)⌋₊
def c (i : ℕ) : ℝ := 120 / ((40+i)*(80-i))

lemma interval (D : ℝ) (hD : 100000 ≤ D) (i : ℕ) :
    (∑ r ∈ Ioc (cut D i) (cut D (i+1)), Λ r / (r : ℝ)) ≤ D + 9 := by
  have h (k : ℕ) := bounds (exp ((40+k)*D)) (one_le_exp_iff.mpr
    (mul_nonneg (by positivity) (by linarith)))
  simp only [log_exp] at h
  have hle : cut D i ≤ cut D (i+1) := by
    unfold cut
    have : 0 ≤ D := by linarith
    gcongr; omega
  have he : S (cut D i) + (∑ r ∈ Ioc (cut D i) (cut D (i+1)), Λ r / (r : ℝ)) =
      S (cut D (i+1)) := by
    unfold S
    rw [← sum_union (by
      rw [Finset.disjoint_left]
      simp only [mem_Ioc]
      omega)]
    congr 1
    ext r
    simp only [mem_union, mem_Ioc]
    omega
  have ha : (40+(i:ℝ))*D - 2 ≤ S (cut D i) := (h i).1
  have hb : S (cut D (i+1)) ≤ (40+((i+1:ℕ):ℝ))*D + 7 := (h (i+1)).2
  push_cast at hb
  linarith

lemma point (i : ℕ) (hi : i < 20) (D L t r : ℝ) (hD : 100000 ≤ D)
    (hl : 120*D-1 ≤ L) (hu : L ≤ 120*D) (hr : 0 < r)
    (ht : (40+i)*D ≤ t) (ht' : t ≤ 60*D) :
    L / (r*(L-t)) ≤ (c i * (10001/10000) / D) * (t/r) := by
  have hi' : (i:ℝ) < 20 := by exact_mod_cast hi
  have hd : 0 < D := by linarith
  have ht0 : 0 < t := lt_of_lt_of_le (by positivity) ht
  have hb : 0 < 80-(i:ℝ) := by linarith
  have he : (40+i)*(80-i)*D^2 ≤ t*(120*D-t) := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr ht)
      (show 0 ≤ 120*D-t-(40+i)*D by linarith)]
  have hf : 10000*(120*D-t) ≤ 10001*(L-t) := by linarith
  have hg := mul_le_mul_of_nonneg_left hf ht0.le
  have hk := mul_le_mul_of_nonneg_right hu
    (show 0 ≤ (40+i)*(80-i)*D by positivity)
  have : 0 < L-t := by linarith
  unfold c
  field_simp
  linarith only [hk, he, hg]

end
end BandEstimate


open BandEstimate

theorem OMA.solution : OMA.R_Erdos287_erdos_287_variants_prime_conjecture_R2_H3_R1_H2_R1.H2 := by
  obtain ⟨B, hB⟩ := exists_nat_gt (exp 12000000)
  refine ⟨B, fun N hN => ?_⟩
  have hn := hB.trans_le (Nat.cast_le.mpr hN)
  have hp := (exp_pos _).trans hn
  have hl := log_lt_log (exp_pos _) hn
  rw [log_exp] at hl
  let D := log (2*(N:ℝ))/120
  have he : 120*D = log (2*(N:ℝ)) := by unfold D; ring
  have hlog := log_mul (by norm_num : (2:ℝ) ≠ 0) hp.ne'
  have hD : 100000 ≤ D := by linarith [log_nonneg (by norm_num : (1:ℝ) ≤ 2)]
  have hd : 0 < D := by linarith
  let s := (range (2*N+1)).filter fun r => Nat.Prime r ∧ 2*N < r^3 ∧ r^2 ≤ 2*N
  let w := fun r : ℕ => log N / ((r:ℝ)*log ((N:ℝ)/r))
  have mem (r i : ℕ) (hr : 0 < (r:ℝ)) :
      r ≤ cut D i ↔ log r ≤ (40+i)*D := by
    rw [cut, Nat.le_floor_iff (exp_pos _).le, log_le_iff_le_exp hr]
  have info (r : ℕ) (hr : r ∈ s) :
      Nat.Prime r ∧ cut D 0 < r ∧ r ≤ cut D 20 ∧ log r ≤ 60*D := by
    obtain ⟨_, pr, h₁, h₂⟩ := mem_filter.mp hr
    have rp : 0 < (r:ℝ) := by exact_mod_cast pr.pos
    have a := log_lt_log (by positivity : 0 < 2*(N:ℝ))
      (show 2*(N:ℝ) < (r:ℝ)^3 by exact_mod_cast h₁)
    have b := log_le_log (by positivity : 0 < (r:ℝ)^2)
      (show (r:ℝ)^2 ≤ 2*(N:ℝ) by exact_mod_cast h₂)
    rw [log_pow] at a b
    rw [← not_le, mem r 0 rp, mem r 20 rp]
    push_cast at *
    exact ⟨pr, by linarith, by linarith, by linarith⟩
  let F := fun i => s.filter fun r => r ≤ cut D i
  have pref (k : ℕ) (hk : k ≤ 20) :
      (∑ r ∈ F k, w r) ≤ (∑ i ∈ range k, c i) * (10003/10000) := by
    induction k with
    | zero =>
      have hz : F 0 = ∅ := by
        apply eq_empty_of_forall_notMem
        intro r hr
        obtain ⟨hs, hu⟩ := mem_filter.mp hr
        exact (info r hs).2.1.not_ge hu
      simp [hz]
    | succ i ih =>
      have hi : i < 20 := hk
      have hi' : (i:ℝ) < 20 := by exact_mod_cast hi
      have hc : 0 ≤ c i := by
        unfold c
        have : 0 < 80-(i:ℝ) := by linarith
        positivity
      have sub : F i ⊆ F (i+1) := by
        intro r hr
        obtain ⟨hs, hu⟩ := mem_filter.mp hr
        refine mem_filter.mpr ⟨hs, hu.trans ?_⟩
        unfold cut
        gcongr; omega
      rw [← sum_sdiff sub, sum_range_succ, add_mul, add_comm (∑ r ∈ F (i+1) \ F i, w r)]
      apply add_le_add (ih (by omega))
      let A := c i * (10001/10000) / D
      have ha : 0 ≤ A := by unfold A; positivity
      calc
        _ ≤ ∑ r ∈ F (i+1) \ F i, A * (Λ r / (r:ℝ)) := by
          refine sum_le_sum fun r hr => ?_
          obtain ⟨hs, hn'⟩ := mem_sdiff.mp hr
          obtain ⟨hs, _⟩ := mem_filter.mp hs
          obtain ⟨pr, _, _, hu⟩ := info r hs
          have rp : 0 < (r:ℝ) := by exact_mod_cast pr.pos
          have hlow : ¬ r ≤ cut D i := fun h => hn' (mem_filter.mpr ⟨hs,h⟩)
          rw [mem r i rp] at hlow
          unfold w
          rw [log_div hp.ne' rp.ne', ArithmeticFunction.vonMangoldt_apply_prime pr]
          exact point i hi D (log N) (log r) r hD (by linarith [log_two_lt_d9])
            (by linarith [log_nonneg (by norm_num : (1:ℝ) ≤ 2)]) rp (le_of_not_ge hlow) hu
        _ ≤ ∑ r ∈ Ioc (cut D i) (cut D (i+1)), A * (Λ r / (r:ℝ)) := by
          apply sum_le_sum_of_subset_of_nonneg
          · intro r hr
            obtain ⟨hs, hn'⟩ := mem_sdiff.mp hr
            obtain ⟨hs, hu⟩ := mem_filter.mp hs
            exact mem_Ioc.mpr ⟨lt_of_not_ge fun h => hn' (mem_filter.mpr ⟨hs,h⟩), hu⟩
          · exact fun r _ _ => mul_nonneg ha (div_nonneg ArithmeticFunction.vonMangoldt_nonneg
              (by positivity))
        _ ≤ A * (D+9) := by
          rw [← mul_sum]
          exact mul_le_mul_of_nonneg_left (BandEstimate.interval D hD i) ha
        _ ≤ c i * (10003/10000) := by
          unfold A
          field_simp
          nlinarith
  have hall : F 20 = s := filter_true_of_mem fun r hr => (info r hr).2.2.1
  have h := pref 20 le_rfl
  rw [hall] at h
  change (∑ r ∈ s, w r) ≤ _
  have num : (∑ i ∈ range 20, c i) ≤ 6953/10000 := BandEstimate.numeric
  linarith

