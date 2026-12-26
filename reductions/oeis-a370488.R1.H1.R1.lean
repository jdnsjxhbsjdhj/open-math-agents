import OMAReductions.R_oeis_a370488_R1
import Mathlib

/-!
# A Cesaro test on the least admissible gaps

Credit: @Zihanbubu. OEIS A370488, statement by @max-otc.
The denominator is the second forward difference of n^4.
A signed first-moment estimate on the successive gaps suffices.
No convergence of individual normalized gaps, or even boundedness of
these terms, is required. The Cesaro estimate itself is conjectural.
-/

namespace OMA.R_oeis_a370488_R1_H1_R1
open Filter Finset OMA.S_oeis_a370488
open scoped Topology
noncomputable section


def H1 : Prop :=
  ∀ (f : ℕ → ℝ) (d : ℝ), Tendsto (fun n : ℕ =>
    (∑ i ∈ range n, (f (i+1)-f i)/(12*((i:ℝ)+1)^2+2)) / (n:ℝ)) atTop (𝓝 d) →
    Tendsto (fun n : ℕ => (∑ i ∈ range n, f i) / (n:ℝ)^4) atTop (𝓝 d)

def H2 : Prop :=
  ∃ d : ℝ, 1/50 < d ∧ d < 1/40 ∧ Tendsto (fun n : ℕ =>
    (∑ i ∈ range n, ((a (i+2):ℝ)-a (i+1))/(12*((i:ℝ)+1)^2+2)) / (n:ℝ)) atTop (𝓝 d)

set_option maxHeartbeats 1600000 in
theorem gaps : H1 := by
  intro f d h
  let w (i : ℕ) : ℝ := 12*((i:ℝ)+1)^2+2
  change Tendsto (fun n : ℕ => (∑ i ∈ range n, (f (i+1)-f i)/w i) / n) atTop (𝓝 d) at h
  let E (i : ℕ) := f i - d*(((i:ℝ)+1)^4-(i:ℝ)^4)
  let Z (k : ℕ) := (∑ i ∈ range k, (f (i+1)-f i)/w i) - (k:ℝ)*d
  have wp (i : ℕ) : 0 < w i := by unfold w; positivity
  have step (i : ℕ) : E (i+1) - E i = w i * (Z (i+1)-Z i) := by
    unfold E Z
    rw [sum_range_succ,Nat.cast_succ]
    have aux : w i * ((f (i+1)-f i)/w i) = f (i+1)-f i := by
      field_simp [(wp i).ne']
    unfold w at aux ⊢
    linear_combination -aux
  have total (n : ℕ) : ∑ i ∈ range n, E i =
      (∑ i ∈ range n, f i) - d*(n:ℝ)^4 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ,sum_range_succ,ih,Nat.cast_succ]
      unfold E
      ring
  apply Metric.tendsto_nhds.mpr
  intro ε he
  let t := ε/110
  have ht : 0 < t := by unfold t; positivity
  obtain ⟨K,hK⟩ := eventually_atTop.1 (Metric.tendsto_nhds.mp h t ht)
  let B := |E 0| + ∑ i ∈ range K, |Z i|
  have large : ∀ᶠ n : ℕ in atTop, B/t ≤ (n:ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
  filter_upwards [large,eventually_ge_atTop 1] with n hn hn'
  have nn : (1:ℝ) ≤ n := by exact_mod_cast hn'
  have np : (0:ℝ) < n := by linarith
  have b : B ≤ t*n := by rw [mul_comm]; exact (div_le_iff₀ ht).mp hn
  have ini : |E 0| ≤ t*n :=
    le_trans (le_add_of_nonneg_right (by positivity : 0 ≤ ∑ i ∈ range K, |Z i|)) b
  have bound (i : ℕ) (hi : i ≤ n) : |Z i| ≤ t*n := by
    by_cases hi0 : i = 0
    · simp [hi0,Z]; positivity
    by_cases hiK : i < K
    · have a := single_le_sum (s := range K) (f := fun j => |Z j|)
        (by intros; positivity) (mem_range.mpr hiK)
      exact a.trans ((le_add_of_nonneg_left (abs_nonneg (E 0))).trans b)
    have ip : (0:ℝ) < i := by positivity
    have a := hK i (by omega)
    have eq : (∑ j ∈ range i, (f (j+1)-f j)/w j) / (i:ℝ) - d = Z i / (i:ℝ) := by
      unfold Z
      rw [sub_div,mul_div_cancel_left₀ _ ip.ne']
    rw [Real.dist_eq,eq,abs_div,abs_of_pos ip] at a
    exact ((div_lt_iff₀ ip).mp a).le.trans
      (mul_le_mul_of_nonneg_left (by exact_mod_cast hi) ht.le)
  have abelBound (i : ℕ) (hi : i ≤ n) :
      |E i - w i * Z i| ≤ |E 0| + w i * (t*n) := by
    induction i with
    | zero =>
      have z : Z 0 = 0 := by simp [Z]
      rw [z,mul_zero,sub_zero]
      exact le_add_of_nonneg_right (mul_nonneg (wp _).le (by positivity))
    | succ i ih =>
      have pos : 0 ≤ w (i+1)-w i := by unfold w; push_cast; nlinarith [Nat.cast_nonneg (α:=ℝ) i]
      have rel : E (i+1)-w (i+1)*Z (i+1) =
          E i-w i * Z i - (w (i+1)-w i)*Z (i+1) := by linear_combination step i
      rw [rel]
      refine (abs_sub _ _).trans ?_
      rw [abs_mul,abs_of_nonneg pos]
      linarith only [ih (by omega), mul_le_mul_of_nonneg_left (bound (i+1) hi) pos]
  have point (i : ℕ) (hi : i < n) : |E i| ≤ 29*t*(n:ℝ)^3 := by
    have cap : w i ≤ 14*(n:ℝ)^2 := by
      have a : (i:ℝ)+1 ≤ n := by exact_mod_cast hi
      unfold w
      nlinarith
    have aux : t*(n:ℝ) ≤ t*(n:ℝ)^3 := by
      apply mul_le_mul_of_nonneg_left _ ht.le
      simpa using pow_le_pow_right₀ nn (show 1 ≤ 3 by decide)
    have m := abs_add_le (E i - w i * Z i) (w i * Z i)
    rw [sub_add_cancel,abs_mul,abs_of_pos (wp i)] at m
    linarith only [m,abelBound i hi.le,ini,aux,
      mul_le_mul_of_nonneg_left (bound i hi.le) (wp i).le,
      mul_le_mul_of_nonneg_right cap (by positivity : (0:ℝ) ≤ t*n)]
  have eq : (∑ i ∈ range n, f i) / (n:ℝ)^4 - d =
      (∑ i ∈ range n, E i) / (n:ℝ)^4 := by
    rw [total,sub_div,mul_div_cancel_right₀ _ (by positivity)]
  rw [Real.dist_eq,eq,abs_div,abs_of_pos (by positivity : (0:ℝ)<(n:ℝ)^4)]
  apply (div_lt_iff₀ (by positivity)).mpr
  refine lt_of_le_of_lt (abs_sum_le_sum_abs _ _) ?_
  calc
    _ ≤ ∑ _i ∈ range n, 29*t*(n:ℝ)^3 := sum_le_sum fun i hi => point i (mem_range.mp hi)
    _ = 29*t*(n:ℝ)^4 := by simp; ring
    _ < _ := mul_lt_mul_of_pos_right (by unfold t; linarith) (by positivity)

theorem main : H1 → H2 → OMA.R_oeis_a370488_R1.H1 := by
  rintro hh ⟨d,h1,h2,h⟩
  exact ⟨d,h1,h2,hh (fun i => (a (i+1):ℝ)) d h⟩

end
end OMA.R_oeis_a370488_R1_H1_R1
