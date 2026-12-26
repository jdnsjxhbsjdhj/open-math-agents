import OMAReductions.R_Erdos1052_erdos_1052_R7_H2_R1

namespace OMA.R_Erdos1052_erdos_1052_R7_H2_R1_H2_R1

open Finset OMA.R_Erdos1052_erdos_1052_R7_H2_R1

/-- A nonempty product with prescribed rational excess has a small denominator. -/
def H1 : Prop :=
  ∀ (s : Finset ℕ) (a b : ℕ), 0 < a → s.Nonempty → (∀ x ∈ s, 0 < x) →
    a * (∏ x ∈ s, (1 + x)) = b * (∏ x ∈ s, x) →
    ∃ x ∈ s, x ≤ (a + 1) * s.card

/-- The remaining uniformity problem concerns just the exponent at two. -/
def H2 : Prop :=
  ∃ C : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 5 ≤ n.primeFactors.card →
    3 ∣ n → padicValNat 2 n ≤ C

lemma ratio_bound (s : Finset ℕ) (m : ℕ) (h : ∀ x ∈ s, m + s.card ≤ x) :
    m * (∏ x ∈ s, (1 + x)) ≤ (m + s.card) * (∏ x ∈ s, x) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [card_insert_of_notMem hx] at h
    have hx' := h x (mem_insert_self _ _)
    have hi := ih (fun y hy => by have := h y (mem_insert_of_mem hy); omega)
    rw [card_insert_of_notMem hx, prod_insert hx, prod_insert hx]
    calc
      _ = (1 + x) * (m * (∏ y ∈ s, (1 + y))) := by ring
      _ ≤ (1 + x) * ((m + s.card) * (∏ y ∈ s, y)) := Nat.mul_le_mul_left _ hi
      _ = ((1 + x) * (m + s.card)) * (∏ y ∈ s, y) := by ring
      _ ≤ ((m + (s.card + 1)) * x) * (∏ y ∈ s, y) :=
        Nat.mul_le_mul_right _ (by nlinarith)
      _ = _ := by ring

theorem small_factor : H1 := by
  intro s a b ha hs hp he
  have hprod : 0 < ∏ x ∈ s, x := prod_pos hp
  have hlt : (∏ x ∈ s, x) < ∏ x ∈ s, (1 + x) :=
    Finset.prod_lt_prod_of_nonempty hp (fun x _ => by omega) hs
  have hab : a < b := by
    apply lt_of_mul_lt_mul_right _ (Nat.zero_le (∏ x ∈ s, x))
    rw [← he]
    exact Nat.mul_lt_mul_of_pos_left hlt ha
  by_contra! hn
  let m := a * s.card + 1
  have hr := ratio_bound s m (fun x hx => by
    have := hn x hx
    unfold m
    nlinarith)
  have hmb : a * (m + s.card) < m * b := by
    unfold m
    nlinarith [Nat.mul_le_mul_left (a * s.card + 1) (show a + 1 ≤ b by omega)]
  have hc := Nat.mul_lt_mul_of_pos_right hmb hprod
  rw [mul_assoc, mul_assoc m, ← he, mul_left_comm m] at hc
  exact (not_lt_of_ge (Nat.mul_le_mul_left a hr)) hc

lemma finite_solutions (h : H1) (k a b : ℕ) (ha : 0 < a) :
    ({s : Finset ℕ | s.card ≤ k ∧ (∀ x ∈ s, 0 < x) ∧
    a * (∏ x ∈ s, (1 + x)) = b * (∏ x ∈ s, x)}).Finite := by
  induction k generalizing a b with
  | zero =>
    apply (Set.finite_singleton (∅ : Finset ℕ)).subset
    intro s hs
    exact card_eq_zero.mp (Nat.eq_zero_of_le_zero hs.1)
  | succ k ih =>
    have hf := (Set.finite_Iic ((a + 1) * (k + 1))).biUnion
      (fun x _ => (ih (a * (1 + x)) (b * x) (by positivity)).image
        (fun t : Finset ℕ => insert x t))
    apply (hf.insert ∅).subset
    intro s hs
    obtain ⟨hc, hp, he⟩ := hs
    rcases s.eq_empty_or_nonempty with rfl | hn
    · exact Set.mem_insert _ _
    obtain ⟨x, hx, hle⟩ := h s a b ha hn hp he
    right
    refine Set.mem_iUnion₂.mpr ⟨x, hle.trans (Nat.mul_le_mul_left _ hc),
      s.erase x, ?_, insert_erase hx⟩
    refine ⟨by rw [card_erase_of_mem hx]; omega, fun y hy => hp y (mem_of_mem_erase hy), ?_⟩
    rw [← mul_prod_erase s _ hx, ← mul_prod_erase s (fun y => y) hx] at he
    simpa only [mul_assoc] using he

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R7_H2_R1.H2 := by
  intro h1 h2
  obtain ⟨C, hC⟩ := h2
  apply ((finite_solutions h1 (C + 2) 1 2 (by decide)).image
    (fun s : Finset ℕ => ∏ x ∈ s, x)).subset
  rintro n ⟨hn, hw, h3, hv, _⟩
  have hc := card_odd_primeFactors_le hn (by omega)
  rw [card_erase_of_mem (two_mem_primeFactors_of_omega_ge_five hn hw)] at hc
  have hb := hC n hn hw h3
  have hi := prime_pow_injOn (n := n) (S := n.primeFactors) (by exact Subset.rfl)
  let s := n.primeFactors.image (fun p => p ^ n.factorization p)
  have he : (∏ x ∈ s, x) = n := by
    unfold s
    rw [prod_image hi]
    exact prod_primeFactors_pow_self hn.2.ne'
  refine ⟨s, ⟨?_, ?_, ?_⟩, he⟩
  · exact card_image_le.trans (by omega)
  · intro x hx
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hx
    exact pow_pos (Nat.prime_of_mem_primeFactors hp).pos _
  · rw [one_mul, he]
    unfold s
    rw [prod_image hi]
    exact prod_eq_two_mul hn

end OMA.R_Erdos1052_erdos_1052_R7_H2_R1_H2_R1
