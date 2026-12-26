import OMAReductions.R_oeis_a371916_R1
import Mathlib

-- Reduction oeis-a371916.R1.H1.R1 of step oeis-a371916.R1.H1
-- Credit: @MonMothma1ABY

/- Let R be the raw four-term sum and W the sum with weights 5, 10, 16, 25.
For q = 3/2, a step with zero, one, or at least two zero digits multiplies
W by at most q^4, 1, or 1/q, respectively. Thus for any fixed cutoffs,
if 5A(N) + C(N) ≤ N at arbitrarily late times, then the orbit repeats.
Here A and C count large raw sums with no zero and one zero respectively.
The two open estimates below suffice for this inequality at common times.
A periodic orbit satisfies both by taking cutoffs above all raw sums.
No independence or statistical distribution of digits is assumed. -/

namespace OMA.R_oeis_a371916_R1_H1_R1
open OMA.S_oeis_a371916

/-- Uniform in both the number and the positions of the zeros. -/
lemma shrink (m : ℕ) (hm : 0 < m) :
    10 ^ ((Nat.digits 10 m).count 0) * (zeroless m + 1) ≤ 2*m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hs : m < 10
    · rw [zeroless, Nat.digits_of_lt 10 m hm.ne' hs]
      simp [hm.ne']
      omega
    have hq := ih (m / 10) (by omega) (by omega)
    have top : 10 ^ ((Nat.digits 10 (m / 10)).count 0) *
        (10 * (zeroless (m / 10) + 1)) ≤ 2*m := by
      rw [mul_left_comm]
      exact (Nat.mul_le_mul_left 10 hq).trans (by omega)
    rw [zeroless, Nat.digits_def' (by decide : 1 < 10) hm]
    by_cases hd : m % 10 = 0
    · rw [hd, List.count_cons_self, pow_succ, mul_assoc]
      simpa [zeroless] using top
    · rw [List.count_cons_of_ne hd]
      have hf : ((m%10 :: Nat.digits 10 (m/10)).filter (· ≠ 0)) =
          m%10 :: ((Nat.digits 10 (m/10)).filter (· ≠ 0)) := by simp [hd]
      rw [hf, Nat.ofDigits_cons]
      apply le_trans _ top
      apply Nat.mul_le_mul_left
      unfold zeroless
      omega

lemma one_zero (m : ℕ) (h : 0 ∈ Nat.digits 10 m) : 5 * zeroless m ≤ m := by
  by_cases hm : m = 0
  · simp [hm, zeroless]
  have hc : 1 ≤ (Nat.digits 10 m).count 0 := List.count_pos_iff.mpr h
  have t := (Nat.mul_le_mul_right (zeroless m + 1)
    (Nat.pow_le_pow_right (by decide : 0 < 10) hc)).trans (shrink m (by omega))
  norm_num at t
  omega

lemma two_zeros (m : ℕ) (h : 2 ≤ (Nat.digits 10 m).count 0) : 50 * zeroless m ≤ m := by
  by_cases hm : m = 0
  · simp [hm, zeroless]
  have t := (Nat.mul_le_mul_right (zeroless m + 1)
    (Nat.pow_le_pow_right (by decide : 0 < 10) h)).trans (shrink m (by omega))
  norm_num at t
  omega

/-- Local growth bounds for any four nonnegative inputs. -/
lemma weight_step (u v w x : ℕ) :
    let m := u+v+w+x
    let c := (Nat.digits 10 m).count 0
    let s := 5*u+10*v+16*w+25*x
    let t := 5*v+10*w+16*x+25*zeroless m
    t ≤ 5*s ∧ (c = 1 → t ≤ s) ∧ (2 ≤ c → 3*t ≤ 2*s) := by
  intro m c s t
  have h : zeroless m ≤ m := by
    simpa only [zeroless, Nat.ofDigits_digits] using
      OMA.R_oeis_a371916_R1.compressed_le (Nat.digits 10 m)
  refine ⟨by dsimp [t,s,m] at *; omega, ?_, ?_⟩
  · intro hc
    have hm := one_zero m (List.count_pos_iff.mp (show 0 < c by omega))
    dsimp [s,t,m] at *
    omega
  · intro hc
    have hm := two_zeros m hc
    dsimp [s,t,m] at *
    omega

/-- In units of a factor 3/2, the three changes cost at most 4, 0, -1.
The inequality below moves the possible negative exponent to the left. -/
lemma rate (s t z : ℕ)
    (h : t ≤ 5*s ∧ (z = 1 → t ≤ s) ∧ (2 ≤ z → 3*t ≤ 2*s)) :
    (t : ℚ) * (3/2) ≤ (s : ℚ) * (3/2) ^
      (5 * (if z = 0 then 1 else 0) + (if z = 1 then 1 else 0) : ℕ) := by
  by_cases h0 : z = 0
  · have ht : (t : ℚ) ≤ 5 * (s : ℚ) := by exact_mod_cast h.1
    norm_num [h0]
    linarith [Nat.cast_nonneg (α := ℚ) s]
  by_cases h1 : z = 1
  · norm_num [h1]
    exact h.2.1 h1
  · have ht : 3 * (t : ℚ) ≤ 2 * (s : ℚ) := by exact_mod_cast h.2.2 (by omega)
    norm_num [h0,h1]
    linarith

/-- Multiply the one-step inequalities on a tail. The right side uses the
counts on the entire prefix because the extra summands are nonnegative. -/
lemma accumulate (W A C : ℕ → ℕ) (K : ℕ)
    (step : ∀ n, K ≤ n → (W (n+1) : ℚ) * (3/2) ≤
      (W n : ℚ) * (3/2)^(5*A n + C n)) (N : ℕ) (hN : K ≤ N) :
    (W N : ℚ) * (3/2)^N ≤ (W K : ℚ) * (3/2)^K *
      (3/2)^(5 * (∑ i ∈ Finset.range N, A i) + ∑ i ∈ Finset.range N, C i) := by
  induction N, hN using Nat.le_induction with
  | base =>
    exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num))
  | succ n hn ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ,
      show 5 * ((∑ i ∈ Finset.range n, A i) + A n) +
        ((∑ i ∈ Finset.range n, C i) + C n) =
        (5 * (∑ i ∈ Finset.range n, A i) + ∑ i ∈ Finset.range n, C i) +
          (5*A n+C n) by omega, pow_add (3/2 : ℚ) _ (5*A n+C n), ← mul_assoc]
    calc
      _ = ((W (n+1) : ℚ) * (3/2)) * (3/2)^n := by rw [pow_succ]; ring
      _ ≤ ((W n : ℚ) * (3/2)^(5*A n+C n)) * (3/2)^n :=
        mul_le_mul_of_nonneg_right (step n hn) (by positivity)
      _ = ((W n : ℚ) * (3/2)^n) * (3/2)^(5*A n+C n) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right ih (by positivity)

/-- Once a four-term state has repeated, the entire orbit is bounded. -/
lemma of_period (hp : ∃ N P : ℕ, 0 < P ∧ ∀ m : ℕ, N ≤ m → a (m+P) = a m) :
    OMA.R_oeis_a371916_R1.H1 := by
  obtain ⟨N,P,hP,h⟩ := hp
  let M := (Finset.range (N+P)).sup a
  have bound (n : ℕ) : a n ≤ M := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases small : n < N+P
      · exact Finset.le_sup (f := a) (Finset.mem_range.mpr small)
      have e := h (n-P) (by omega)
      rw [Nat.sub_add_cancel (by omega : P ≤ n)] at e
      rw [e]
      exact ih _ (by omega)
  refine ⟨4*M, ?_⟩
  intro n j _ _ hi
  change 4*M < a n + a (n+1) + a (n+2) + a (n+3) at hi
  have := bound n
  have := bound (n+1)
  have := bound (n+2)
  have := bound (n+3)
  omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f7294193c813c5977843489bac963c507d616ecb/reductions/oeis-a371916.R1.lean (via LTS Wiki)
-- Credit: @Aranduil. Adapt the finite-state argument to all small raw sums.
/-- A counterexample to the requested bound must eventually leave
every bounded set of raw sums. -/
lemma escape (h : ¬ OMA.R_oeis_a371916_R1.H1) (B : ℕ) :
    ∃ K : ℕ, ∀ n : ℕ, K ≤ n → B < a n+a (n+1)+a (n+2)+a (n+3) := by
  classical
  by_contra! hsmall
  let S : Set ℕ := {n | a n+a (n+1)+a (n+2)+a (n+3) ≤ B}
  have inf : S.Infinite := Set.infinite_iff_exists_gt.mpr (fun N => by
    obtain ⟨n,hn,hb⟩ := hsmall (N+1)
    exact ⟨n,hb,hn⟩)
  let _ : Infinite S := inf.to_subtype
  let state (n : S) (k : Fin 4) : Fin (B+1) := ⟨a (n.val+k.val), by
    have hb : a n.val+a (n.val+1)+a (n.val+2)+a (n.val+3) ≤ B := n.property
    fin_cases k <;> simp only [Nat.add_zero] <;> omega⟩
  obtain ⟨i,j,ne,equal⟩ := Finite.exists_ne_map_eq_of_infinite state
  have same (k : Fin 4) : a (i.val+k.val) = a (j.val+k.val) :=
    congrArg Fin.val (congrFun equal k)
  have diff : i.val ≠ j.val := fun e => ne (Subtype.ext e)
  apply h
  apply of_period
  rcases Nat.lt_or_gt_of_ne diff with lt|lt
  · exact OMA.R_oeis_a371916_R1.return_implies_period lt same
  · exact OMA.R_oeis_a371916_R1.return_implies_period lt (fun k => (same k).symm)

/-- One sufficient inequality on arbitrarily late prefixes. The two
cutoffs may differ and are fixed independently of the prefix length. -/
lemma frequency_criterion (B D : ℕ) :
    let R := fun n => a n + a (n+1) + a (n+2) + a (n+3)
    let z := fun n => (Nat.digits 10 (R n)).count 0
    let A := fun n => if B < R n ∧ z n = 0 then 1 else 0
    let C := fun n => if D < R n ∧ z n = 1 then 1 else 0
    (∀ L : ℕ, ∃ N : ℕ, L ≤ N ∧
      5 * (∑ i ∈ Finset.range N, A i) + (∑ i ∈ Finset.range N, C i) ≤ N) →
      OMA.R_oeis_a371916_R1.H1 := by
  intro R z A C hfreq
  by_contra bad
  let W := fun n => 5*a n + 10*a (n+1) + 16*a (n+2) + 25*a (n+3)
  obtain ⟨K,hK⟩ := escape bad (max B D)
  have step (n : ℕ) (hn : K ≤ n) :
      (W (n+1) : ℚ) * (3/2) ≤ (W n : ℚ) * (3/2)^(5*A n + C n) := by
    have hb : B < R n := lt_of_le_of_lt (le_max_left _ _) (hK n hn)
    have hd : D < R n := lt_of_le_of_lt (le_max_right _ _) (hK n hn)
    have ha : A n = if z n = 0 then 1 else 0 := by simp [A,hb]
    have hc : C n = if z n = 1 then 1 else 0 := by simp [C,hd]
    rw [ha,hc]
    exact rate (W n) (W (n+1)) (z n) (weight_step (a n) (a (n+1)) (a (n+2)) (a (n+3)))
  obtain ⟨M,hM⟩ := exists_nat_gt ((W K : ℚ) * (3/2)^K)
  obtain ⟨J,hJ⟩ := escape bad M
  obtain ⟨N,hN,hc⟩ := hfreq (max J K)
  have ht := accumulate W A C K step N (le_trans (le_max_right _ _) hN)
  have bound : (W N : ℚ) ≤ (W K : ℚ) * (3/2)^K := by
    apply le_of_mul_le_mul_right _ (by positivity : 0 < (3/2 : ℚ)^N)
    exact ht.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 3/2) hc) (by positivity))
  have big := hJ N (le_trans (le_max_left _ _) hN)
  have hn : M < W N := by unfold W; omega
  have hnq : (M : ℚ) < (W N : ℚ) := by exact_mod_cast hn
  exact (not_lt_of_ge bound) (hM.trans hnq)

/-- Large raw sums with no zeros occupy at most one eighth of arbitrarily
long prefixes. -/
def H1 : Prop :=
  let R := fun n => a n + a (n+1) + a (n+2) + a (n+3)
  ∃ B : ℕ, ∀ L : ℕ, ∃ N : ℕ, L ≤ N ∧
    8 * (∑ i ∈ Finset.range N,
      if B < R i ∧ (Nat.digits 10 (R i)).count 0 = 0 then 1 else 0) ≤ N

/-- Large raw sums with exactly one zero occupy at most three eighths
of all sufficiently long prefixes. -/
def H2 : Prop :=
  let R := fun n => a n + a (n+1) + a (n+2) + a (n+3)
  ∃ D L : ℕ, ∀ N : ℕ, L ≤ N →
    8 * (∑ i ∈ Finset.range N,
      if D < R i ∧ (Nat.digits 10 (R i)).count 0 = 1 then 1 else 0) ≤ 3*N

theorem main : H1 → H2 → OMA.R_oeis_a371916_R1.H1 := by
  rintro ⟨B,hB⟩ ⟨D,L,hD⟩
  apply frequency_criterion B D
  intro K
  obtain ⟨N,hN,h0⟩ := hB (max K L)
  have h1 := hD N (le_trans (le_max_right _ _) hN)
  refine ⟨N,le_trans (le_max_left _ _) hN,?_⟩
  have combine (u v : ℕ) (hu : 8*u ≤ N) (hv : 8*v ≤ 3*N) : 5*u+v ≤ N := by omega
  exact combine _ _ h0 h1

end OMA.R_oeis_a371916_R1_H1_R1

