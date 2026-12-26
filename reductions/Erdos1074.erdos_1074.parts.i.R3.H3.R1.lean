import OMAReductions.R_Erdos1074_erdos_1074_parts_i_R3

/-!
Toggle one representative of each residue in a returning subset.
The resulting product is either that residue or its inverse, giving
at most two incoming edges per subset. Thus it suffices that the number
of distinct prime residues grows in density at the single cutoff k = 1.
This stronger arithmetic conjecture would give limit one for every k > 0.
-/

namespace OMA.R_Erdos1074_erdos_1074_parts_i_R3_H3_R1

open Nat Finset Filter
open scoped BigOperators Nat Topology Classical

def H1 : Prop :=
  ∀ (m : ℕ) (P : Finset ℕ),
    (P.image (fun p => p % m)).card *
      (P.powerset.filter (fun A => (∏ p ∈ A, p) ≡ 1 [MOD m])).card ≤
      2 * P.powerset.card

def H2 : Prop :=
  ∀ d : ℕ, Tendsto (fun N : ℕ =>
    (((range N).filter (fun m =>
      ((((m ! + 1).primeFactors.filter (fun p =>
        p^2 ≤ m ! + 1 ∧ m < (p - 1 - m)^2)).image (fun p => p % m)).card < d))).card : ℝ)
      / N) atTop (𝓝 0)

theorem toggle_bound : H1 := by
  intro m P
  let D := P.image (fun p => p % m)
  let f := fun A : Finset ℕ => ∏ p ∈ A, p
  let g := fun r x : ℕ => (if x % m = r then 1 else 0 : ℕ) +
    (if r * x ≡ 1 [MOD m] then 1 else 0 : ℕ)
  let b := fun A : Finset ℕ => (if f A ≡ 1 [MOD m] then 1 else 0 : ℕ)
  have edge (r : ℕ) (hr : r ∈ D) :
      ∑ A ∈ P.powerset, b A ≤ ∑ A ∈ P.powerset, g r (f A) := by
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hr
    let S := P.erase p
    have hs : p ∉ S := notMem_erase _ _
    rw [show P = insert p S from (insert_erase hp).symm,
      sum_powerset_insert hs, sum_powerset_insert hs, ← sum_add_distrib, ← sum_add_distrib]
    apply sum_le_sum
    intro A hA
    have e : f (insert p A) = p * f A := prod_insert (fun h => hs (mem_powerset.mp hA h))
    have h₁ (h : f A ≡ 1 [MOD m]) : (p * f A) % m = p % m := by
      simpa [Nat.ModEq] using h.mul_left p
    have h₂ (h : p * f A ≡ 1 [MOD m]) : p % m * f A ≡ 1 [MOD m] :=
      (show p % m ≡ p [MOD m] from Nat.mod_mod p m).mul_right (f A) |>.trans h
    dsimp only [b,g]
    rw [e]
    split_ifs <;> grind
  have cap (x : ℕ) : ∑ r ∈ D, g r x ≤ 2 := by
    dsimp only [g]
    rw [sum_add_distrib, ← card_filter, ← card_filter]
    apply Nat.add_le_add (b := 1) (d := 1)
    · apply card_le_one.mpr
      intro a ha b' hb
      exact (mem_filter.mp ha).2.symm.trans (mem_filter.mp hb).2
    · apply card_le_one.mpr
      intro a ha b' hb
      obtain ⟨ha,ea⟩ := mem_filter.mp ha
      obtain ⟨hb,eb⟩ := mem_filter.mp hb
      have h : a ≡ b' [MOD m] := by
        calc
          a ≡ a * (b' * x) [MOD m] := by simpa using eb.symm.mul_left a
          _ = b' * (a * x) := by ring
          _ ≡ b' [MOD m] := by simpa using ea.mul_left b'
      obtain ⟨u,_,rfl⟩ := mem_image.mp ha
      obtain ⟨v,_,rfl⟩ := mem_image.mp hb
      simpa [Nat.ModEq] using h
  have h := sum_le_sum edge
  rw [sum_const, smul_eq_mul, sum_comm] at h
  rw [card_filter]
  exact h.trans (by simpa [mul_comm] using
    (sum_le_sum (s := P.powerset) (fun A _ => cap (f A))))

theorem main : H1 → H2 → OMA.R_Erdos1074_erdos_1074_parts_i_R3.H3 := by
  intro gap sparse L
  refine ⟨L+1, by omega, 1, ?_⟩
  let P := fun k m : ℕ => (m ! + 1).primeFactors.filter (fun p =>
    p^2 ≤ m ! + 1 ∧ m < k * (p - 1 - m)^2)
  let D := fun k m : ℕ => ((P k m).image (fun p => p % m)).card
  let S := fun m : ℕ => (P (L+1) m).powerset
  let T := fun m : ℕ => (S m).filter (fun A => (∏ p ∈ A, p) ≡ 1 [MOD m])
  let R := fun m : ℕ => ((T m).card : ℝ) / (S m).card
  change Tendsto (fun N : ℕ => (∑ m ∈ range N, (1 - R m ^ (L+1))) / N) _ _
  rw [Metric.tendsto_nhds]
  intro ε he
  obtain ⟨d,hd⟩ := exists_nat_gt (4 / ε)
  rw [div_lt_iff₀ he] at hd
  let B := fun m : ℕ => D 1 m < d
  have lim : Tendsto (fun N : ℕ => (((range N).filter B).card : ℝ) / N) atTop (𝓝 0) := by
    simpa only [B,D,P,one_mul] using sparse d
  have rn (m : ℕ) : 0 ≤ R m := by unfold R; positivity
  have bound (m : ℕ) : R m ^ (L+1) ≤ (if B m then (1 : ℝ) else 0) + ε/2 := by
    have sp : (0 : ℝ) < (S m).card := by simp [S, card_powerset]
    have ru : R m ≤ 1 := by
      unfold R
      rw [div_le_iff₀ sp, one_mul]
      exact_mod_cast card_filter_le (S m) _
    refine (pow_le_of_le_one (rn m) ru (Nat.succ_ne_zero L)).trans ?_
    split_ifs with h
    · linarith
    have sub : P 1 m ⊆ P (L+1) m := by
      intro p hp
      obtain ⟨a,b,c⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨a,b,c.trans_le (Nat.mul_le_mul_right _ (by omega))⟩
    have dd : d ≤ D (L+1) m := (le_of_not_gt h).trans
      (card_le_card (image_subset_image sub))
    have gg : (d : ℝ) * (T m).card ≤ 2 * (S m).card := by
      exact_mod_cast (Nat.mul_le_mul_right (T m).card dd).trans (gap m (P (L+1) m))
    have gr : (d : ℝ) * R m ≤ 2 := by
      unfold R
      rw [← mul_div_assoc, div_le_iff₀ sp]
      exact gg
    apply le_of_mul_le_mul_left _ (show (0 : ℝ) < d by nlinarith)
    linarith
  filter_upwards [lim.eventually (gt_mem_nhds (show (0 : ℝ) < ε/2 by positivity)),
    eventually_gt_atTop (0 : ℕ)] with N hn hn'
  change (((range N).filter B).card : ℝ) / N < ε / 2 at hn
  have np : (0 : ℝ) < N := by positivity
  have cnt (A : ℕ → Prop) [DecidablePred A] :
      (((range N).filter A).card : ℝ) = ∑ m ∈ range N, if A m then (1 : ℝ) else 0 := by
    rw [Finset.card_filter, Nat.cast_sum]
    simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  have hh := sum_le_sum (s := range N) (fun m _ => bound m)
  rw [sum_add_distrib, ← cnt, sum_const, card_range, nsmul_eq_mul] at hh
  rw [Real.dist_eq, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, mul_one,
    sub_div, div_self np.ne', sub_right_comm, sub_self, zero_sub, abs_neg,
    abs_of_nonneg (div_nonneg (sum_nonneg (fun m _ => pow_nonneg (rn m) _)) np.le),
    div_lt_iff₀ np]
  rw [div_lt_iff₀ np] at hn
  linarith

end OMA.R_Erdos1074_erdos_1074_parts_i_R3_H3_R1
