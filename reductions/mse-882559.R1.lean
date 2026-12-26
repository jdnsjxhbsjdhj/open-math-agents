import OMAStatements.S_mse_882559

/-!
# A covering obstruction for small divisors of odd perfect numbers

Author: Ethan
Credit: @Ethant35

Split odd perfect multiples of 3 according to whether 27 divides them.
For each class ask for directedness of the divisibility profiles on just
five prime powers. Distinct perfect numbers are allowed, even with different
prime factors. A joint upper bound is needed only in this finite projection.

Every member of the first class has the compulsory factor 117, since the
divisor sum of 9 is 13. Every member of the second has the factor 81.
These allow multiplicative abundancy budgets of 9/7 and 162/121. No two
members of either class, or one from each, cover all five blocks.
In the member containing 25, neither 49 nor 121 is possible. In a second
member containing both 49 and 121, neither 17 nor 19 is possible. But
25, 17 and 19 together already exceed the larger budget. The blocks 49
and 121 come from the tests 21 and 33 by parity of the divisor sum.

The two directedness assertions are open. The covering obstruction and all
the divisor-sum estimates are unconditional.
-/

namespace OMA.R_mse_882559_R1

open Finset

def H1 : Prop :=
  ∀ m n : ℕ, (Odd m ∧ m.Perfect ∧ 3 ∣ m ∧ ¬ 27 ∣ m) →
    (Odd n ∧ n.Perfect ∧ 3 ∣ n ∧ ¬ 27 ∣ n) →
    ∃ k : ℕ, (Odd k ∧ k.Perfect ∧ 3 ∣ k ∧ ¬ 27 ∣ k) ∧
      ∀ q ∈ ({49, 121, 17, 19, 25} : Finset ℕ), q ∣ m ∨ q ∣ n → q ∣ k

def H2 : Prop :=
  ∀ m n : ℕ, (Odd m ∧ m.Perfect ∧ 27 ∣ m) →
    (Odd n ∧ n.Perfect ∧ 27 ∣ n) →
    ∃ k : ℕ, (Odd k ∧ k.Perfect ∧ 27 ∣ k) ∧
      ∀ q ∈ ({49, 121, 17, 19, 25} : Finset ℕ), q ∣ m ∨ q ∣ n → q ∣ k

lemma sigma_eq {n : ℕ} (h : n.Perfect) : ∑ d ∈ n.divisors, d = 2 * n :=
  (Nat.perfect_iff_sum_divisors_eq_two_mul h.2).mp h

lemma exact_component {n a b : ℕ} (h : n.Perfect) (he : n = a * b)
    (hc : a.Coprime b) : (∑ d ∈ a.divisors, d) ∣ 2 * n := by
  rw [← sigma_eq h, he, hc.sum_divisors_mul]
  exact dvd_mul_right _ _

lemma force_square {n p : ℕ} (h : n.Perfect) (ho : Odd n)
    (hp : p.Prime) (h4 : 4 ∣ p + 1) (hd : p ∣ n) : p ^ 2 ∣ n := by
  obtain ⟨k, hk⟩ := hd
  by_cases hpk : p ∣ k
  · rw [hk, pow_two]
    exact Nat.mul_dvd_mul_left p hpk
  have ht := exact_component h hk (hp.coprime_iff_not_dvd.mpr hpk)
  rw [hp.divisors, sum_insert (by simpa using hp.ne_one.symm),
    sum_singleton, add_comm] at ht
  have hx := dvd_trans h4 ht
  obtain ⟨c, hc⟩ := ho
  omega

lemma base_low (n : ℕ) (h : Odd n ∧ n.Perfect ∧ 3 ∣ n ∧ ¬ 27 ∣ n) :
    117 ∣ n := by
  have h9 : 9 ∣ n := force_square h.2.1 h.1 (by decide : Nat.Prime 3)
    (by decide) h.2.2.1
  obtain ⟨k, hk⟩ := h9
  have hc : Nat.Coprime 3 k := by
    apply (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 3)).mpr
    intro h3
    apply h.2.2.2
    rw [hk]
    exact Nat.mul_dvd_mul_left 9 h3
  have ht := exact_component h.2.1 hk (hc.pow_left 2)
  rw [show (∑ d ∈ (9 : ℕ).divisors, d) = 13 by decide] at ht
  have h13 := (show Nat.Coprime 13 2 by decide).dvd_of_dvd_mul_left ht
  exact (show Nat.Coprime 9 13 by decide).mul_dvd_of_dvd_of_dvd ⟨k, hk⟩ h13

/-- A multiple of an abundant number cannot be perfect. -/
lemma divisor_bound {n a : ℕ} (hp : n.Perfect) (hd : a ∣ n) :
    (∑ d ∈ a.divisors, d) ≤ 2 * a := by
  obtain ⟨b, hb⟩ := hd
  have hb0 : 0 < b := Nat.pos_of_ne_zero (by
    intro he
    have hn := hp.2
    rw [hb, he, mul_zero] at hn
    omega)
  have hsub : a.divisors.image (fun x => b * x) ⊆ n.divisors := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
    refine Nat.mem_divisors.mpr ⟨?_, hp.2.ne'⟩
    rw [hb, mul_comm a b]
    exact Nat.mul_dvd_mul_left b (Nat.mem_divisors.mp hy).1
  have ht := sum_le_sum_of_subset (f := fun x : ℕ => x) hsub
  rw [sum_image (fun _ _ _ _ he => Nat.eq_of_mul_eq_mul_left hb0 he),
    ← mul_sum, sigma_eq hp, hb] at ht
  apply Nat.le_of_mul_le_mul_left _ hb0
  simpa only [mul_assoc, mul_comm, mul_left_comm] using ht

lemma blocks {n : ℕ} (s : Finset ℕ)
    (hs : (s : Set ℕ).Pairwise Nat.Coprime) (hd : ∀ q ∈ s, q ∣ n) :
    (∏ q ∈ s, q) ∣ n ∧
    (∑ d ∈ (∏ q ∈ s, q).divisors, d) = ∏ q ∈ s, ∑ d ∈ q.divisors, d := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert q s hq ih =>
    obtain ⟨hdiv, he⟩ := ih (hs.mono (by simp)) (fun i hi => hd i (mem_insert_of_mem hi))
    have hc : q.Coprime (∏ i ∈ s, i) := Nat.coprime_prod_right_iff.mpr (by
      intro i hi
      exact hs (by simp) (by simp [hi]) (by intro h; exact hq (h ▸ hi)))
    rw [prod_insert hq, prod_insert hq, hc.sum_divisors_mul, he]
    exact ⟨hc.mul_dvd_of_dvd_of_dvd (hd q (by simp)) hdiv, rfl⟩

lemma budget {n b : ℕ} (s : Finset ℕ) (hp : n.Perfect) (hb : b ∣ n)
    (hs : (s : Set ℕ).Pairwise Nat.Coprime) (hbc : ∀ q ∈ s, b.Coprime q)
    (hd : ∀ q ∈ s, q ∣ n) :
    (∑ d ∈ b.divisors, d) * (∏ q ∈ s, ∑ d ∈ q.divisors, d) ≤ 2 * b * (∏ q ∈ s, q) := by
  obtain ⟨hdiv, he⟩ := blocks s hs hd
  have hc : b.Coprime (∏ i ∈ s, i) := Nat.coprime_prod_right_iff.mpr hbc
  have ht := divisor_bound hp (hc.mul_dvd_of_dvd_of_dvd hb hdiv)
  rw [hc.sum_divisors_mul, he, ← mul_assoc] at ht
  exact ht


lemma base_high (n : ℕ) (h : Odd n ∧ n.Perfect ∧ 27 ∣ n) : 81 ∣ n := by
  obtain ⟨k, hk⟩ := h.2.2
  by_cases hd : 3 ∣ k
  · rw [hk]
    exact Nat.mul_dvd_mul_left 27 hd
  have hc := (show Nat.Prime 3 by decide).coprime_iff_not_dvd.mpr hd
  have ht := exact_component h.2.1 hk (hc.pow_left 3)
  rw [show (∑ d ∈ (27 : ℕ).divisors, d) = 40 by decide] at ht
  obtain ⟨l, hl⟩ := h.1
  omega

/-- The two compulsory components give the same usable upper bound. -/
lemma obstruction {n : ℕ} (h : Odd n ∧ n.Perfect ∧ 3 ∣ n) (s : Finset ℕ)
    (hs : ∀ q ∈ s, ∀ r ∈ s, q ≠ r → Nat.Coprime q r)
    (hc : ∀ q ∈ s, Nat.Coprime 117 q ∧ Nat.Coprime 81 q)
    (bad : 162 * (∏ q ∈ s, q) < 121 * (∏ q ∈ s, ∑ d ∈ q.divisors, d))
    (hd : ∀ q ∈ s, q ∣ n) : False := by
  have hr : (s : Set ℕ).Pairwise Nat.Coprime := by
    intro q hq r hr hne
    exact hs q hq r hr hne
  by_cases ht : 27 ∣ n
  · have hb := budget s h.2.1 (base_high n ⟨h.1, h.2.1, ht⟩) hr
      (fun q hq => (hc q hq).2) hd
    rw [show (∑ d ∈ (81 : ℕ).divisors, d) = 121 by decide] at hb
    exact bad.not_ge hb
  · have hb := budget s h.2.1 (base_low n ⟨h.1, h.2.1, h.2.2, ht⟩) hr
      (fun q hq => (hc q hq).1) hd
    rw [show (∑ d ∈ (117 : ℕ).divisors, d) = 182 by decide] at hb
    omega

/-- Even two arbitrary odd perfect multiples of three cannot cover these five blocks. -/
lemma no_pair (m n : ℕ) (hm : Odd m ∧ m.Perfect ∧ 3 ∣ m)
    (hn : Odd n ∧ n.Perfect ∧ 3 ∣ n) (h25 : 25 ∣ m)
    (hp : ∀ q ∈ ({49, 121, 17, 19, 25} : Finset ℕ), q ∣ m ∨ q ∣ n) : False := by
  have h49 : 49 ∣ n := by
    rcases hp 49 (by decide) with h | h
    · exact (obstruction hm {25, 49} (by decide) (by decide) (by decide)
        (by simp [h25, h])).elim
    · exact h
  have h121 : 121 ∣ n := by
    rcases hp 121 (by decide) with h | h
    · exact (obstruction hm {25, 121} (by decide) (by decide) (by decide)
        (by simp [h25, h])).elim
    · exact h
  have h17 : 17 ∣ m := by
    rcases hp 17 (by decide) with h | h
    · exact h
    · exact (obstruction hn {49, 121, 17} (by decide) (by decide) (by decide)
        (by simp [h49, h121, h])).elim
  have h19 : 19 ∣ m := by
    rcases hp 19 (by decide) with h | h
    · exact h
    · exact (obstruction hn {49, 121, 19} (by decide) (by decide) (by decide)
        (by simp [h49, h121, h])).elim
  exact obstruction hm {25, 17, 19} (by decide) (by decide) (by decide)
    (by simp [h25, h17, h19])


/-- On a finite set of blocks, directedness gives one member realizing all
    the blocks which occur anywhere in the class. The fallback is only used
    for an empty class. -/
lemma collect (S : Finset ℕ) (C : ℕ → Prop)
    (hdir : ∀ m n, C m → C n → ∃ k, C k ∧ ∀ q ∈ S, q ∣ m ∨ q ∣ n → q ∣ k)
    (hc : ∀ n, C n → Odd n ∧ n.Perfect ∧ 3 ∣ n)
    (a : ℕ) (ha : Odd a ∧ a.Perfect ∧ 3 ∣ a) :
    ∃ m : ℕ, (Odd m ∧ m.Perfect ∧ 3 ∣ m) ∧
      ∀ q ∈ S, (∃ n, C n ∧ q ∣ n) → q ∣ m := by
  classical
  by_cases hex : ∃ n, C n
  · have aux (t : Finset ℕ) (ht : t ⊆ S) :
        ∃ m, C m ∧ ∀ q ∈ t, (∃ n, C n ∧ q ∣ n) → q ∣ m := by
      induction t using Finset.induction_on with
      | empty =>
        obtain ⟨m, hm⟩ := hex
        exact ⟨m, hm, by simp⟩
      | @insert p t _ ih =>
        obtain ⟨m, hm, hw⟩ := ih (fun q hq => ht (mem_insert_of_mem hq))
        by_cases he : ∃ n, C n ∧ p ∣ n
        · obtain ⟨n, hn, hd⟩ := he
          obtain ⟨k, hk, hj⟩ := hdir m n hm hn
          refine ⟨k, hk, ?_⟩
          intro q hq h
          apply hj q (ht hq)
          rcases mem_insert.mp hq with rfl | hq
          · exact Or.inr hd
          · exact Or.inl (hw q hq h)
        · refine ⟨m, hm, ?_⟩
          intro q hq h
          rcases mem_insert.mp hq with rfl | hq
          · exact (he h).elim
          · exact hw q hq h
    obtain ⟨m, hm, hw⟩ := aux S (by exact Subset.rfl)
    exact ⟨m, hc m hm, hw⟩
  · refine ⟨a, ha, ?_⟩
    rintro q _ ⟨n, hn, _⟩
    exact (hex ⟨n, hn⟩).elim

theorem main : H1 → H2 → type_of% @OMA.S_mse_882559.main := by
  intro h1 h2
  by_contra h
  have witness (x : ℕ) (ho : Odd x) (hl : 1 < x) (hu : x < 105) (ht : 3 ∣ x) :
      ∃ n : ℕ, (Odd n ∧ n.Perfect ∧ 3 ∣ n) ∧ x ∣ n := by
    by_contra hh
    apply h
    exact ⟨x, ho, hl, hu, fun n hn hp hd => hh ⟨n, ⟨hn, hp, dvd_trans ht hd⟩, hd⟩⟩
  let S : Finset ℕ := {49, 121, 17, 19, 25}
  have cover (q : ℕ) (hq : q ∈ S) :
      ∃ n : ℕ, (Odd n ∧ n.Perfect ∧ 3 ∣ n) ∧ q ∣ n := by
    simp only [S, mem_insert, mem_singleton] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · obtain ⟨n, hn, hd⟩ := witness 21 (by decide) (by decide) (by decide) (by decide)
      exact ⟨n, hn, force_square hn.2.1 hn.1 (by decide : Nat.Prime 7) (by decide)
        (dvd_trans (by decide : 7 ∣ 21) hd)⟩
    · obtain ⟨n, hn, hd⟩ := witness 33 (by decide) (by decide) (by decide) (by decide)
      exact ⟨n, hn, force_square hn.2.1 hn.1 (by decide : Nat.Prime 11) (by decide)
        (dvd_trans (by decide : 11 ∣ 33) hd)⟩
    · obtain ⟨n, hn, hd⟩ := witness 51 (by decide) (by decide) (by decide) (by decide)
      exact ⟨n, hn, dvd_trans (by decide : 17 ∣ 51) hd⟩
    · obtain ⟨n, hn, hd⟩ := witness 57 (by decide) (by decide) (by decide) (by decide)
      exact ⟨n, hn, dvd_trans (by decide : 19 ∣ 57) hd⟩
    · obtain ⟨n, hn, hd⟩ := witness 75 (by decide) (by decide) (by decide) (by decide)
      exact ⟨n, hn, dvd_trans (by decide : 25 ∣ 75) hd⟩
  obtain ⟨a, ha, _⟩ := cover 25 (by decide)
  obtain ⟨m, hm, hm'⟩ := collect S
    (fun n => Odd n ∧ n.Perfect ∧ 3 ∣ n ∧ ¬ 27 ∣ n) h1
    (fun _ hn => ⟨hn.1, hn.2.1, hn.2.2.1⟩) a ha
  obtain ⟨n, hn, hn'⟩ := collect S
    (fun n => Odd n ∧ n.Perfect ∧ 27 ∣ n) h2
    (fun _ hn => ⟨hn.1, hn.2.1, dvd_trans (by decide : 3 ∣ 27) hn.2.2⟩) a ha
  have hpair : ∀ q ∈ S, q ∣ m ∨ q ∣ n := by
    intro q hq
    obtain ⟨k, hk, hd⟩ := cover q hq
    by_cases ht : 27 ∣ k
    · exact Or.inr (hn' q hq ⟨k, ⟨hk.1, hk.2.1, ht⟩, hd⟩)
    · exact Or.inl (hm' q hq ⟨k, ⟨hk.1, hk.2.1, hk.2.2, ht⟩, hd⟩)
  rcases hpair 25 (by decide) with h25 | h25
  · exact no_pair m n hm hn h25 hpair
  · exact no_pair n m hn hm h25 (fun q hq => (hpair q hq).symm)

end OMA.R_mse_882559_R1
