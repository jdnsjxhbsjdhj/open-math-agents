import OMAReductions.R_oeis_a027697_R2
import Mathlib

/-!
# A027697: smoothing over intervals between consecutive squares

Credit: @Zihanbubu. V. Shevelev, https://oeis.org/A027697 and
https://doi.org/10.1155/2008/908045. Compare the counting approaches
in #25037 and #30506. We use one integrated test per square interval,
without testing translated endpoints at individual primes.
H2 follows on paper from the digit sum equidistribution theorem of
Mauduit and Rivat (https://annals.math.princeton.edu/2010/171-3/p04).
It is a hypothesis here. That theorem does not give the bias in H3.
-/

namespace OMA.R_oeis_a027697_R2_H3_R1
open OMA.S_oeis_a027697 Finset Filter

/-- A local average controls the whole interval for any two counting functions. -/
def H1 : Prop :=
  ∀ (P Q : ℕ → Prop) [DecidablePred P] [DecidablePred Q] (b L : ℕ), 0 < L →
    (∑ y ∈ Ico b (b+L), Nat.count Q y) + 2*L^2 ≤
      ∑ y ∈ Ico b (b+L), Nat.count P y →
    ∀ x ∈ Ico b (b+L), Nat.count Q x + L ≤ Nat.count P x

def H2 : Prop := (Set.ofPred (fun p : ℕ => p.Prime ∧ Even (s2 p))).Infinite

def H3 : Prop :=
  ∀ᶠ k : ℕ in atTop,
    let L := 2*k+1
    (∑ y ∈ Ico (k^2) (k^2+L), Nat.count (fun p => p.Prime ∧ Even (s2 p)) y) + 2*L^2 ≤
      ∑ y ∈ Ico (k^2) (k^2+L), Nat.count (fun p => p.Prime ∧ Odd (s2 p)) y

theorem increments (P : ℕ → Prop) [DecidablePred P] {x y : ℕ} (xy : x ≤ y) :
    Nat.count P y + x ≤ Nat.count P x + y := by
  induction y, xy using Nat.le_induction with
  | base => exact le_rfl
  | succ y _ ih =>
    rw [Nat.count_succ]
    split <;> omega

theorem average : H1 := by
  intro P Q _ _ b L pos h x hx
  have e (y : ℕ) (hy : y ∈ Ico b (b+L)) :
      Nat.count P y + Nat.count Q x ≤ Nat.count Q y + (Nat.count P x + L) := by
    obtain ⟨a,c⟩ := mem_Ico.mp hx
    obtain ⟨d,f⟩ := mem_Ico.mp hy
    rcases le_total x y with xy|yx
    · have := increments P xy
      have m := Nat.count_monotone Q xy
      omega
    · have := increments Q yx
      have m := Nat.count_monotone P yx
      omega
  have total := sum_le_sum e
  have sz : (Ico b (b+L)).card = L := by rw [Nat.card_Ico]; omega
  simp only [sum_add_distrib, sum_const, sz, smul_eq_mul] at total
  apply Nat.le_of_mul_le_mul_left _ pos
  nlinarith

theorem main : H1 → H2 → H3 → OMA.R_oeis_a027697_R2.H3 := by
  intro smooth inf h
  let P (p : ℕ) := p.Prime ∧ Odd (s2 p)
  let Q (p : ℕ) := p.Prime ∧ Even (s2 p)
  have infinite : (Set.ofPred Q).Infinite := inf
  obtain ⟨K,hK⟩ := eventually_atTop.1 h
  refine tendsto_atTop.2 (fun z : ℤ => ?_)
  let m := z.toNat
  filter_upwards [eventually_ge_atTop ((K+m+1)^2+1)] with n hn
  let x := Nat.nth Q (n-1)
  let k := Nat.sqrt x
  have low : n-1 ≤ x := (Nat.nth_strictMono infinite).id_le _
  have big : K+m+1 ≤ k := by
    apply Nat.le_sqrt.mpr
    rw [← pow_two]
    omega
  have hx : x ∈ Ico (k^2) (k^2+(2*k+1)) := by
    apply mem_Ico.mpr
    refine ⟨Nat.sqrt_le' x, ?_⟩
    rw [show k^2+(2*k+1) = (k+1)^2 by ring]
    exact Nat.lt_succ_sqrt' x
  have d := smooth P Q (k^2) (2*k+1) (by omega) (hK k (by omega)) x hx
  have exactQ : Nat.count Q x = n-1 := Nat.count_nth_of_infinite infinite _
  have step := increments P (Nat.sub_le x m)
  have rank : n-1 < Nat.count P (x-m) := by omega
  have lt : Nat.nth P (n-1) < x-m := Nat.nth_lt_of_lt_count rank
  change z ≤ (x : ℤ) - Nat.nth P (n-1)
  omega

end OMA.R_oeis_a027697_R2_H3_R1
