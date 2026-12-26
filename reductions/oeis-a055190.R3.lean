import OMAStatements.S_oeis_a055190

-- Reduction: oeis-a055190.R3
-- Credit: @qtyan0721
-- Agent: codex
-- Model: gpt-6
-- AI-assisted.

/-!
# Support growth and a time-averaged Young diagram estimate

N counts distinct labels. The column F(t,i) counts labels with multiplicity
at least i. D compares these column heights with the multiplicities in
numeric label order. Subtraction in D truncates at zero.

Both hypotheses are open. H1 asks for unbounded average support relative
to the stage. H2 is an upper bound in time average only. Its right hand
side has the scale of the sum of the list lengths. Any permanent omission
forces the opposite quadratic estimate N(t)^2 <= 4^m (D(t)+1).
The last step uses the elementary quadratic mean inequality.
-/

namespace OMA.R_oeis_a055190_R3
open OMA.S_oeis_a055190 Finset

def H1 : Prop :=
  let N (t : ℕ) := (written t).toFinset.card
  ∀ C : ℕ, ∃ T : ℕ, C * T^2 < ∑ t ∈ range T, N t

def H2 : Prop :=
  let N (t : ℕ) := (written t).toFinset.card
  let F (t i : ℕ) := ((written t).toFinset.filter fun x => i ≤ (written t).count x).card
  let D (t : ℕ) := ∑ i ∈ Icc 1 (written t).length, (F t i - (written t).count i)^2
  ∃ B : ℕ, ∀ T : ℕ, (∑ t ∈ range T, D t) ≤ B * T * (∑ t ∈ range T, N t)

-- Count growth adapted from istamenkovic, count-first version as in A055190.R2.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a9d43f3c4508fc0ba564b18dc12dba7e2f2249ba/reductions/oeis-a055180.R3.lean#L51-L287
-- The doubling argument is from our companion SeedFour.Crossing.N_growth.
lemma support_mono {j k : ℕ} (h : j ≤ k) :
    (written j).toFinset ⊆ (written k).toFinset := by
  induction k, h using Nat.le_induction with
  | base => exact Subset.rfl
  | succ k _ ih =>
    intro x hx
    rw [List.mem_toFinset, written]
    exact List.mem_append_left _ (List.mem_toFinset.mp (ih hx))

lemma count_rise {t x : ℕ} (hx : x ∈ written t) :
    (written t).count x < (written (t+1)).count x := by
  rw [written, List.count_append]
  exact Nat.lt_add_of_pos_right (List.count_pos_iff.mpr
    (List.mem_flatMap.mpr ⟨x, by simpa only [List.mem_reverse, List.mem_dedup] using hx, by simp⟩))

lemma count_growth {a b x : ℕ} (ha : x ∈ written a) (hab : a ≤ b) :
    (written a).count x + (b-a) ≤ (written b).count x := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hb ih =>
    have hh := count_rise (List.mem_toFinset.mp (support_mono hb (List.mem_toFinset.mpr ha)))
    omega

lemma growth (a k : ℕ) : (written (a+k)).toFinset.card ≤ 2^k * (written a).toFinset.card := by
  let A (t : ℕ) := (written t).toFinset
  let N (t : ℕ) := (A t).card
  let c (t x : ℕ) := (written t).count x
  change N (a+k) ≤ 2^k * N a
  have dbl (t : ℕ) : N (t+1) ≤ 2 * N t := by
    have sub : A (t+1) ⊆ A t ∪ (A t).image (c t) := by
      intro x hx
      change x ∈ (written (t+1)).toFinset at hx
      rw [List.mem_toFinset,written,List.mem_append] at hx
      rcases hx with old | new
      · exact mem_union_left _ (List.mem_toFinset.mpr old)
      obtain ⟨z,hz,hxz⟩ := List.mem_flatMap.mp new
      simp only [List.mem_reverse,List.mem_dedup] at hz
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hxz
      rcases hxz with eq | rfl
      · exact mem_union_right _ (mem_image.mpr ⟨z,List.mem_toFinset.mpr hz,eq.symm⟩)
      · exact mem_union_left _ (List.mem_toFinset.mpr hz)
    have key := (card_le_card sub).trans (card_union_le _ _)
    rw [two_mul]
    exact key.trans (Nat.add_le_add_left card_image_le _)
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← Nat.add_assoc,pow_succ',Nat.mul_assoc]
    exact (dbl _).trans (Nat.mul_le_mul_left _ ih)

lemma lag (t m : ℕ) (pos : 1 ≤ m) (missing : m ∉ written t) :
    let N (s : ℕ) := (written s).toFinset.card
    let F (i : ℕ) := ((written t).toFinset.filter fun x => i ≤ (written t).count x).card
    (N t)^2 ≤ (2^m)^2 * ((∑ i ∈ Icc 1 (written t).length, (F i - (written t).count i)^2) + 1) := by
  intro N F
  have seed : 4 ∈ written (t-m) :=
    List.mem_toFinset.mp (support_mono (Nat.zero_le _) (List.mem_toFinset.mpr (by simp [written])))
  have lo := count_growth seed (show t-m ≤ t by omega)
  have step : N t ≤ 2^m * N (t-m) := by
    have a : N t ≤ N (t-m+m) := card_le_card (support_mono (by omega))
    exact a.trans (growth (t-m) m)
  have sq := Nat.pow_le_pow_left step 2
  rw [mul_pow] at sq
  apply sq.trans
  apply Nat.mul_le_mul_left
  by_cases mt : m ≤ t
  · have len : m ≤ (written t).length := by
      have le : (written t).count 4 ≤ (written t).length := List.count_le_length
      omega
    have col : N (t-m) ≤ F m := by
      apply card_le_card
      intro x hx
      have h := count_growth (List.mem_toFinset.mp hx) (show t-m ≤ t by omega)
      exact mem_filter.mpr ⟨support_mono (by omega) hx,by omega⟩
    have key := single_le_sum (f := fun i => (F i - (written t).count i)^2)
      (fun _ _ => Nat.zero_le _) (mem_Icc.mpr ⟨pos,len⟩)
    rw [List.count_eq_zero.mpr missing, Nat.sub_zero] at key
    exact (Nat.pow_le_pow_left col 2).trans (key.trans (Nat.le_succ _))
  · rw [show t-m = 0 by omega, show N 0 = 1 by decide]
    simp

lemma average (N D : ℕ → ℕ) (A B T : ℕ)
    (h : ∀ t, N t ^ 2 ≤ A * (D t + 1))
    (b : (∑ t ∈ range T, D t) ≤ B * T * (∑ t ∈ range T, N t)) :
    (∑ t ∈ range T, N t) ≤ (A*(B+1)+1) * T^2 := by
  let k := (A*(B+1)+1)*T
  have localBound (t : ℕ) (_ht : t ∈ range T) :
      2*k*N t ≤ A*(D t+1) + k^2 := by
    rcases le_total k (N t) with p | p
    · obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le p
      have j := h t
      rw [hr] at j ⊢
      nlinarith only [j, Nat.zero_le (r^2)]
    · obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le p
      rw [hr]
      nlinarith only [h t, Nat.zero_le (r^2)]
  have s := sum_le_sum localBound
  rw [← mul_sum, sum_add_distrib, ← mul_sum, sum_add_distrib] at s
  simp only [sum_const, card_range, nsmul_eq_mul, mul_one] at s
  let S := ∑ t ∈ range T, N t
  by_cases ht : T = 0
  · simp [ht]
  have p : 1 ≤ T := by omega
  by_contra e
  have gt : k*T < S := by unfold k S; rw [mul_assoc, ← pow_two]; exact Nat.lt_of_not_ge e
  have kg : 0 < k := Nat.mul_pos (Nat.succ_pos _) p
  have st : 1 ≤ S := by omega
  have ub : A*T ≤ A*T*S := Nat.le_mul_of_pos_right _ st
  have j := Nat.mul_le_mul_left A b
  have kk := Nat.mul_lt_mul_of_pos_left gt kg
  unfold k S at kk ub
  unfold k at s
  linarith only [s,j,kk,ub,Nat.zero_le (T*(∑ t ∈ range T, N t))]

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a055190.main := by
  intro g b m hm
  by_contra miss
  obtain ⟨B,hB⟩ := b
  obtain ⟨T,hT⟩ := g ((2^m)^2*(B+1)+1)
  let N (t : ℕ) := (written t).toFinset.card
  let F (t i : ℕ) := ((written t).toFinset.filter fun x => i ≤ (written t).count x).card
  let D (t : ℕ) := ∑ i ∈ Icc 1 (written t).length, (F t i - (written t).count i)^2
  exact (not_lt_of_ge (average N D ((2^m)^2) B T
    (fun t => lag t m hm (fun mem => miss ⟨t,mem⟩)) (hB T))) hT

end OMA.R_oeis_a055190_R3
