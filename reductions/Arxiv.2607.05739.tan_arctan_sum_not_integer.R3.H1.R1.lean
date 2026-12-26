import OMAReductions.R_Arxiv_2607_05739_tan_arctan_sum_not_integer_R3
import Mathlib

/-! The bounded range and a rational separation test for the remaining even phases. -/

-- Credit: @bigdegenenergy

namespace OMA.R_Arxiv_2607_05739_tan_arctan_sum_not_integer_R3_H1_R1

open Finset

private def arctanSum (M : ℕ) (x : ℚ) : ℚ :=
  ∑ i ∈ range M, (-1)^i * x^(2*i+1) / (2*(i:ℚ)+1)

private theorem approx {x : ℚ} (hx : |(x:ℝ)| ≤ 1/2) (M : ℕ) :
    |(arctanSum M x : ℝ) - Real.arctan (x:ℝ)| ≤ 2*(1/2:ℝ)^M := by
  let a (i : ℕ) : ℝ := (-1)^i * (x:ℝ)^(2*i+1) / (2*(i:ℝ)+1)
  have hs : HasSum a (Real.arctan (x:ℝ)) :=
    by simpa only [a, Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat] using
      (Real.hasSum_arctan (x := (x:ℝ)) (by rw [Real.norm_eq_abs]; linarith))
  have ha : ∀ i : ℕ, |a i| ≤ (1/2:ℝ)^i := by
    intro i
    dsimp only [a]
    rw [abs_div, abs_mul, abs_pow, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    rw [abs_of_pos (by positivity : (0:ℝ) < 2*(i:ℝ)+1)]
    calc
      _ ≤ |(x:ℝ)|^(2*i+1) := div_le_self (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) i])
      _ ≤ (1/2:ℝ)^(2*i+1) := pow_le_pow_left₀ (abs_nonneg _) hx _
      _ ≤ (1/2:ℝ)^i := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  let b (i : ℕ) : ℝ := (1/2:ℝ)^(M+i)
  have hb : Summable b := by
    simp only [b, pow_add]
    exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _

  have ht_abs : Summable (fun i : ℕ => |a (M+i)|) :=
    hb.of_nonneg_of_le (fun _ => abs_nonneg _) (fun i => ha (M+i))
  have split : (∑ i ∈ range M, a i) + (∑' i, a (M+i)) = ∑' i, a i := by
    simpa only [Nat.add_comm M] using hs.summable.sum_add_tsum_nat_add M
  have cast_sum : (arctanSum M x : ℝ) = ∑ i ∈ range M, a i := by
    unfold arctanSum
    push_cast
    try rfl
  rw [cast_sum, abs_sub_comm, ← hs.tsum_eq, ← split, add_sub_cancel_left]
  calc
    _ ≤ ∑' i : ℕ, |a (M+i)| := by
      simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm
        (f := fun i : ℕ => a (M+i)) (by simpa only [Real.norm_eq_abs] using ht_abs)
    _ ≤ ∑' i, b i := ht_abs.tsum_le_tsum (fun i => ha (M+i)) hb
    _ = _ := by
      simp only [b, pow_add, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
        (by norm_num : (1/2:ℝ) < 1)]
      ring

private theorem quarter_pi :
    Real.arctan (1/2) + Real.arctan (1/3) = Real.pi/4 := by
  rw [Real.arctan_add (by norm_num), ← Real.arctan_one]
  congr 1
  norm_num

private def rationalGap (n M : ℕ) (k : ℤ) : ℚ :=
  (1-4*(k:ℚ)) * (arctanSum M (1/2) + arctanSum M (1/3)) +
    ∑ i ∈ Icc 2 n, arctanSum M (1/(i:ℚ))

private def rationalError (n M : ℕ) (k : ℤ) : ℚ :=
  (2*|(1:ℚ)-4*(k:ℚ)|+(n:ℚ)) * (2*(1/2:ℚ)^M)

private theorem gap_error {n : ℕ} (hn : 1 ≤ n) (M : ℕ) (k : ℤ) :
    |(rationalGap n M k : ℝ) -
      ((∑ i ∈ Icc 1 n, Real.arctan (1/(i:ℝ))) - (k:ℝ)*Real.pi)| ≤
      (rationalError n M k : ℝ) := by
  let C : ℝ := 1-4*(k:ℝ)
  let q : ℝ := 2*(1/2:ℝ)^M
  let S := Icc 2 n
  let err (i : ℕ) : ℝ := (arctanSum M (1/(i:ℚ)) : ℝ) - Real.arctan (1/(i:ℝ))
  have hmem : 1 ∉ S := by simp [S]
  have hinsert : insert 1 S = Icc 1 n := by
    ext i
    simp only [S, mem_insert, mem_Icc]
    omega
  have herr : ∀ i ∈ S, |err i| ≤ q := by
    intro i hi
    have ht : (2:ℝ) ≤ i := by exact_mod_cast (mem_Icc.mp hi).1
    have hrecip : (1:ℝ)/(i:ℝ) ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) ht
    simpa [err, q] using approx (x := 1/(i:ℚ))
      (by push_cast; rw [abs_of_nonneg (by positivity)]; exact hrecip) M
  have h₁ := approx (x := 1/2) (by norm_num) M
  have h₂ := approx (x := 1/3) (by norm_num) M
  have hc : S.card ≤ n := by simp [S, Nat.card_Icc]
  have hcast : (S.card:ℝ) ≤ n := by exact_mod_cast hc
  let u := (arctanSum M (1/2) : ℝ) - Real.arctan (1/2)
  let v := (arctanSum M (1/3) : ℝ) - Real.arctan (1/3)
  have he :
      (rationalGap n M k : ℝ) -
        ((∑ i ∈ Icc 1 n, Real.arctan (1/(i:ℝ))) - (k:ℝ)*Real.pi) =
        C*(u+v) + ∑ i ∈ S, err i := by
    rw [← hinsert, sum_insert hmem]
    unfold rationalGap
    push_cast
    simp only [div_one, Real.arctan_one]
    simp only [Rat.cast_div, Rat.cast_one] at *
    dsimp only [C, u, v, err]
    simp only [sum_sub_distrib]
    rw [show (arctanSum M (1/2) : ℝ) - Real.arctan (1/2) +
        ((arctanSum M (1/3) : ℝ) - Real.arctan (1/3)) =
        (arctanSum M (1/2) : ℝ)+(arctanSum M (1/3) : ℝ)-Real.pi/4 by
      linarith only [quarter_pi]]
    dsimp only [S]
    ring
  rw [he]
  calc
    _ ≤ |C*(u+v)| + |∑ i ∈ S, err i| := abs_add_le ..
    _ ≤ |C| * (q+q)+(n:ℝ)*q := by
      rw [abs_mul]
      apply add_le_add
      · exact mul_le_mul_of_nonneg_left ((abs_add_le u v).trans (add_le_add (by simpa only [u, q, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using h₁)
          (by simpa only [v, q, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using h₂))) (abs_nonneg _)
      · calc
          _ ≤ ∑ i ∈ S, |err i| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _i ∈ S, q := sum_le_sum herr
          _ = (S.card:ℝ)*q := by simp
          _ ≤ _ := mul_le_mul_of_nonneg_right hcast (by dsimp [q]; positivity)
    _ = _ := by
      unfold rationalError
      push_cast
      dsimp only [C, q]
      ring

open Arxiv.«2607.05739»
private theorem phaseRange {n : ℕ} (hn : 0<n) (k : ℤ)
    (hphase : |angleSum n-(k:ℝ)*Real.pi| ≤ 1) :
    0 ≤ k ∧ 3*k ≤ (n.log2:ℤ)+3 := by
  have nonnegative : 0 ≤ angleSum n :=
    sum_nonneg fun i _ => Real.arctan_nonneg.mpr (by positivity)
  have harmonic_bound (a : ℕ) : angleSum a ≤ (harmonic a : ℝ) := by
    induction a with
    | zero => simp [angleSum]
    | succ a ih =>
      unfold angleSum at ih ⊢
      rw [sum_Icc_succ_top (by omega : 1≤a+1), harmonic_succ, Rat.cast_add]
      apply add_le_add ih
      rw [Rat.cast_inv, Rat.cast_natCast, ← one_div]
      simpa only [Real.tan_arctan] using Real.le_tan
        (Real.arctan_nonneg.mpr (by positivity : (0:ℝ)≤1/((a+1:ℕ):ℝ)))
        (Real.arctan_lt_pi_div_two _)
  have hk : 0≤k := by
    by_contra! h
    have hk' : (k:ℝ) ≤ -1 := by exact_mod_cast (show k≤-1 by omega)
    have hπ := Real.pi_gt_three
    have hb := (abs_le.mp hphase).2
    nlinarith only [mul_le_mul_of_nonneg_right hk' Real.pi_pos.le, nonnegative, hπ, hb]
  have upper : n < 2^(n.log2+1) := by
    by_contra! h
    have hh := (Nat.le_log2 hn.ne').mpr h
    omega
  have log_bound : Real.log (n:ℝ) ≤ ((n.log2:ℕ):ℝ)+1 := by
    have hupper : (n:ℝ) < (2:ℝ)^(n.log2+1) := by exact_mod_cast upper
    have hlog := Real.log_lt_log (by positivity : 0<(n:ℝ)) hupper
    rw [Real.log_pow, Nat.cast_add, Nat.cast_one] at hlog
    exact hlog.le.trans (mul_le_of_le_one_right (by positivity) (by linarith [Real.log_two_lt_d9]))
  have hreal : (3:ℝ)*k ≤ (n.log2:ℝ)+3 := by
    have hlow := (abs_le.mp hphase).1
    have hs := harmonic_le_one_add_log n
    have hk' : (0:ℝ) ≤ k := by exact_mod_cast hk
    have hm := mul_le_mul_of_nonneg_right Real.pi_gt_three.le hk'
    linarith only [hlow, harmonic_bound n, hs, log_bound, hm]
  exact ⟨hk, by exact_mod_cast hreal⟩


def H1 : Prop := ∀ n : ℕ, 64 ≤ n → n < 2^96 → ¬ IsIntegerValue n

/-- A rational separation test with the approximation error included in the threshold. -/
def H2 : Prop :=
  ∀ (n : ℕ) (k : ℤ), 2^96 ≤ n → Odd (n:ℤ) →
    (0 ≤ k ∧ 3*k ≤ (n.log2:ℤ)+3) →
    (∀ p : ℕ, p.Prime → p%4=3 → ¬ (p:ℤ) ∣ A (n%p)) →
    ∃ M : ℕ, 1/(2:ℚ)^(min M (n/8)) + rationalError n M k < |rationalGap n M k|

theorem main : H1 → H2 → OMA.R_Arxiv_2607_05739_tan_arctan_sum_not_integer_R3.H1 := by
  intro bounded separated
  unfold OMA.R_Arxiv_2607_05739_tan_arctan_sum_not_integer_R3.H1
  intro d c k j t n hn hodd _ _ _ hsieve hd
  by_cases hsmall : n < 2^96
  · exact bounded _ hn hsmall hd
  obtain ⟨m, hm⟩ := hd
  have hlarge : 2^96 ≤ n := by omega
  have hmagnitude := ArctanGlobal.quotient_exponential (by omega : 2^64 ≤ n) hm
  have hm₀ : m ≠ 0 := by
    intro e
    subst m
    change (2:ℕ)^(n/8) ≤ 0 at hmagnitude
    exact (not_le.mpr (by positivity : 0 < (2:ℕ)^(n/8))) hmagnitude
  obtain ⟨r, hj, _, hphase⟩ := ArctanPhase.signed_grid hm hm₀
  have hnodd : Odd (n:ℤ) := by
    obtain ⟨a, ha⟩ := hodd
    refine ⟨a+k, ?_⟩
    omega
  have hjeven : r = 2*(r/2) := by
    obtain ⟨a, ha⟩ := hj
    obtain ⟨b, hb⟩ := hnodd
    omega
  let l := r/2
  have hgrid : (r:ℝ)*(Real.pi/2) = (l:ℝ)*Real.pi := by
    rw [hjeven]
    change ((2*(r/2):ℤ):ℝ)*(Real.pi/2) = ((r/2:ℤ):ℝ)*Real.pi
    push_cast
    ring
  have hmag : (2:ℝ)^(n/8) ≤ |(m:ℝ)| := by
    rw [← Int.cast_abs, ← Int.natCast_natAbs]
    exact_mod_cast hmagnitude
  have hclose : |angleSum n-(l:ℝ)*Real.pi| ≤ 1/(2:ℝ)^(n/8) := by
    rw [← hgrid]
    exact hphase.trans (one_div_le_one_div_of_le (by positivity) hmag)
  have hlbound : 1/(2:ℝ)^(n/8) ≤ 1 := by
    rw [div_le_iff₀ (by positivity)]
    simpa using (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) : (1:ℝ) ≤ 2^(n/8))
  have hlrange := phaseRange (by omega : 0 < n) l (hclose.trans hlbound)
  obtain ⟨M, strict⟩ := separated n l hlarge hnodd hlrange hsieve
  have hpow : (2:ℝ)^(min M (n/8)) ≤ (2:ℝ)^(n/8) :=
    pow_le_pow_right₀ (by norm_num) (min_le_right _ _)
  have hclose' := hclose.trans (one_div_le_one_div_of_le (by positivity) hpow)
  have herr := gap_error (by omega : 1 ≤ n) M l
  change |(rationalGap n M l : ℝ) - (angleSum n-(l:ℝ)*Real.pi)| ≤
    (rationalError n M l : ℝ) at herr
  have bound : |(rationalGap n M l : ℝ)| ≤
      1/(2:ℝ)^(min M (n/8)) + (rationalError n M l : ℝ) := by
    calc
      _ ≤ |angleSum n-(l:ℝ)*Real.pi| +
          |(rationalGap n M l : ℝ) - (angleSum n-(l:ℝ)*Real.pi)| :=
        by
          have e : (rationalGap n M l : ℝ) = (angleSum n-(l:ℝ)*Real.pi) +
              ((rationalGap n M l : ℝ) - (angleSum n-(l:ℝ)*Real.pi)) := by ring
          conv_lhs => rw [e]
          exact abs_add_le ..
      _ ≤ _ := add_le_add hclose' herr
  apply not_lt_of_ge bound
  simpa only [Rat.cast_add, Rat.cast_div, Rat.cast_pow, Rat.cast_one, Rat.cast_ofNat, Rat.cast_abs] using
    (Rat.cast_lt (K := ℝ)).mpr strict

end OMA.R_Arxiv_2607_05739_tan_arctan_sum_not_integer_R3_H1_R1
