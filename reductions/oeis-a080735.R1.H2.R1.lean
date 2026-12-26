import OMAReductions.R_oeis_a080735_R1
import Mathlib

/-!
# Invert the prime-hit clock at square ranks

Credit: @Zihanbubu. B. Cloitre, https://oeis.org/A080735.
The coprime branch cannot stop hitting primes: a terminal progression
would violate Dirichlet's theorem. The remaining condition samples
hitting times only at zero-based ranks 1, 4, 9, ... . The ratio of
consecutive sample ranks tends to one, enough to recover the full
time average. No claim of a proof of the sampled asymptotic.
-/

namespace OMA.R_oeis_a080735_R1_H2_R1
open OMA.S_oeis_a080735 Filter Finset
open scoped Topology

def H1 : Prop :=
  ∀ x y : ℕ, 2 ≤ x → 2 ≤ y → x.Coprime y →
    {i : ℕ | (a x y i).Prime}.Infinite

def H2 : Prop :=
  ∀ x y : ℕ, 2 ≤ x → 2 ≤ y → x.Coprime y →
    ∃ L : ℝ, 0 < L ∧ Tendsto (fun k : ℕ =>
      Real.sqrt (Nat.nth (fun i => (a x y i).Prime) (k^2) : ℝ) / (k:ℝ)^2)
      atTop (𝓝 L)

theorem clock : H1 := by
  intro x y _ hy h
  have cop (m : ℕ) : (a x y (m+1)).Coprime y := by
    induction m with
    | zero => simp [a]
    | succ m ih =>
      rw [a]
      split
      · exact h.mul_left ih
      · exact (Nat.coprime_add_self_right.mpr ih.symm).symm
  apply Set.infinite_iff_exists_gt.mpr
  intro b
  by_contra! stop
  have lin (j : ℕ) : a x y (b+1+j) = a x y (b+1) + y*j := by
    induction j with
    | zero => simp
    | succ j ih =>
      have bad : ¬(a x y (b+1+j)).Prime := fun hp => by
        have := stop (b+1+j) hp
        omega
      have step (k : ℕ) : a x y (k+2) =
          if (a x y (k+1)).Prime then x * a x y (k+1) else a x y (k+1) + y := by
        rw [a]
      rw [show b+1+j.succ = (b+j)+2 by omega, step,
        show b+j+1=b+1+j by omega, if_neg bad, ih, Nat.mul_succ, add_assoc]
  obtain ⟨p,hp,prime,he⟩ :=
    Nat.forall_exists_prime_gt_and_modEq (a x y (b+1)) (by omega : y ≠ 0) (cop b)
  obtain ⟨j,hj⟩ := (Nat.modEq_iff_dvd' hp.le).mp he.symm
  have hit : (a x y (b+1+j)).Prime := by
    rw [lin, ← hj, Nat.add_sub_of_le hp.le]
    exact prime
  have := stop (b+1+j) hit
  omega

theorem main : H1 → H2 → OMA.R_oeis_a080735_R1.H2 := by
  intro many sample x y hx hy hc
  let P (i : ℕ) := (a x y i).Prime
  have hi : (Set.ofPred P).Infinite := many x y hx hy hc
  obtain ⟨L,hL,hs⟩ := sample x y hx hy hc
  let c (n : ℕ) := Nat.count P n
  let k (n : ℕ) := Nat.sqrt (c n - 1)
  let T (j : ℕ) := Real.sqrt (Nat.nth P (j^2) : ℝ)
  have top : Tendsto c atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [eventually_ge_atTop (Nat.nth P b)] with n hn
    exact (Nat.count_nth_of_infinite hi b).ge.trans (Nat.count_monotone P hn)
  have kt : Tendsto k atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [(tendsto_atTop.1 top) (b^2+1)] with n hn
    exact Nat.le_sqrt.mpr (by rw [← sq]; omega)
  have ratio : Tendsto (fun j : ℕ => ((j+1:ℕ):ℝ)^2 / (j:ℝ)^2) atTop (𝓝 1) := by
    have a1 : Tendsto (fun j : ℕ => (1:ℝ) / j) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have a2 := (a1.const_add 1).pow 2
    rw [add_zero, one_pow] at a2
    apply a2.congr'
    filter_upwards [eventually_gt_atTop 0] with j hj
    push_cast
    field_simp
  have base : Tendsto (fun j : ℕ => T j / (j:ℝ)^2) atTop (𝓝 L) := hs
  have lo := (base.div ratio one_ne_zero).comp kt
  rw [div_one] at lo
  have up := ((base.comp (tendsto_add_atTop_nat 1)).mul ratio).comp kt
  rw [mul_one] at up
  have inv : Tendsto (fun n : ℕ => Real.sqrt (n:ℝ) / c n) atTop (𝓝 L) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lo up
    all_goals
      filter_upwards [(tendsto_atTop.1 kt) 1] with n hn
      have low : k n ^ 2 < c n := by
        have a₁ : k n ^ 2 ≤ c n - 1 := Nat.sqrt_le' _
        have : 0 < k n ^ 2 := by positivity
        omega
      have high : c n ≤ (k n + 1)^2 := by
        have h : c n - 1 < (k n + 1)^2 := Nat.lt_succ_sqrt' _
        omega
      have pk : (0:ℝ) < k n := by exact_mod_cast hn
      have pc : (0:ℝ) < c n := by exact_mod_cast (show 0 < c n by omega)
    · have h : T (k n) ≤ Real.sqrt (n:ℝ) :=
        Real.sqrt_le_sqrt (by exact_mod_cast (Nat.nth_lt_of_lt_count (p := P) low).le)
      calc
        _ = T (k n) / ((k n + 1:ℕ):ℝ)^2 := by
          simp only [Function.comp_apply, Pi.div_apply, Pi.mul_apply]
          field_simp
        _ ≤ _ := div_le_div₀ (by positivity) h pc (by exact_mod_cast high)
    · have h : Real.sqrt (n:ℝ) ≤ T (k n + 1) :=
        Real.sqrt_le_sqrt (by exact_mod_cast (Nat.count_le_iff_le_nth hi).mp high)
      calc
        _ ≤ T (k n + 1) / (k n:ℝ)^2 :=
          div_le_div₀ (by unfold T; positivity) h (by positivity) (by exact_mod_cast low.le)
        _ = _ := by
          simp only [Function.comp_apply, Pi.div_apply, Pi.mul_apply]
          field_simp
  refine ⟨L⁻¹,(inv.inv₀ hL.ne').congr' ?_⟩
  filter_upwards with n
  rw [inv_div]
  have idx : (Ico 1 n).filter P = (range n).filter P := by
    ext i
    simp only [mem_filter,mem_range,mem_Ico]
    by_cases h : i = 0
    · subst i
      simp [P,a,Nat.not_prime_zero]
    · simp [show 1 ≤ i by omega]
  rw [show c n = _ from Nat.count_eq_card_filter_range P n, ← idx]

end OMA.R_oeis_a080735_R1_H2_R1
