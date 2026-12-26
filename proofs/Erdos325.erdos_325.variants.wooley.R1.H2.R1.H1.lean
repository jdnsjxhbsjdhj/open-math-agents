import OMAReductions.R_Erdos325_erdos_325_variants_wooley_R1_H2_R1

/-! A uniform bound for shifted sums of two cubes. -/
open Finset Filter

private theorem divisorBound (k : ℕ) (hk0 : k ≠ 0) : ∃ C : ℕ, 1 ≤ C ∧ ∀ n : ℕ, n ≠ 0 →
    n.divisors.card ^ k ≤ C * n := by
  obtain ⟨N,hN⟩ := eventually_atTop.1
    ((isLittleO_pow_const_const_pow_of_one_lt (R := ℝ) k
      (show (1 : ℝ) < 2 by norm_num)).bound (show (0 : ℝ) < 1 by norm_num))
  let K := (N+2)^k
  have hk : 2 ≤ K := by
    exact le_trans (by omega : 2 ≤ N+2) (Nat.le_self_pow hk0 _)
  obtain ⟨L,hL⟩ : ∃ L : ℕ, 2^k ≤ L := ⟨_, le_rfl⟩
  refine ⟨K^L, Nat.one_le_pow _ _ (by omega), fun n hn => ?_⟩
  rw [Nat.card_divisors hn, ← prod_pow]
  let s := n.primeFactors
  calc
    _ ≤ ∏ p ∈ s, (if p < L then K else 1) * p ^ n.factorization p := by
      apply prod_le_prod (fun _ _ => Nat.zero_le _)
      intro p hp
      let a := n.factorization p
      have h := (Nat.prime_of_mem_primeFactors hp).two_le
      split
      · by_cases ha : N ≤ a+1
        · have he := hN (a+1) ha
          simp only [Real.norm_of_nonneg (by positivity : 0 ≤ ((a+1 : ℕ) : ℝ)^k),
            Real.norm_of_nonneg (by positivity : 0 ≤ (2 : ℝ)^(a+1)), one_mul] at he
          have he' : (a+1)^k ≤ 2^(a+1) := by exact_mod_cast he
          rw [pow_succ 2 a, mul_comm (2^a)] at he'
          exact he'.trans (Nat.mul_le_mul hk (Nat.pow_le_pow_left h a))
        · exact (Nat.pow_le_pow_left (by omega : a+1 ≤ N+2) k).trans
            (Nat.le_mul_of_pos_right _ (by positivity))
      · rename_i hlarge
        rw [one_mul]
        have hu := Nat.pow_le_pow_left (show a+1 ≤ 2^a from Nat.lt_two_pow_self) k
        rw [← pow_mul, mul_comm, pow_mul] at hu
        exact hu.trans (Nat.pow_le_pow_left (hL.trans (le_of_not_gt hlarge)) a)
    _ ≤ _ := by
      rw [prod_mul_distrib, ← prod_filter, prod_const]
      have hs : (s.filter (· < L)).card ≤ L := by
        simpa using card_le_card (show s.filter (· < L) ⊆ range L from
          fun p hp => mem_range.mpr (mem_filter.mp hp).2)
      exact Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) hs)
        (Nat.prod_primeFactors_pow_factorization hn).symm.le

private theorem uniquePair (a b c d : ℕ) (hs : a+b = c+d)
    (he : a^3+b^3 = c^3+d^3) (ho : decide (a ≤ b) = decide (c ≤ d)) :
    a = c ∧ b = d := by
  have hs' : (a:ℤ)+b = c+d := by exact_mod_cast hs
  have he' : (a:ℤ)^3+b^3 = c^3+d^3 := by exact_mod_cast he
  have hb : (b:ℤ) = c+d-a := by omega
  rw [hb] at he'
  have hz : 3*((a:ℤ)-c)*(a-d)*(c+d) = 0 := by
    linear_combination he'
  simp only [mul_eq_zero, sub_eq_zero, show (3:ℤ) ≠ 0 by decide, false_or] at hz
  simp only [decide_eq_decide] at ho
  omega

private abbrev Q := (ℕ × ℕ) × (ℕ × ℕ)

private theorem fiberBound (s : Finset Q) (P n C : ℕ)
    (hc : 1 ≤ C) (hd : ∀ m : ℕ, m ≠ 0 → m.divisors.card ^ 64 ≤ C*m)
    (hp : 1 ≤ P) (h : ∀ q ∈ s, q.1.1^3 + q.1.2^3 = n ∧
      q.1.1 ≤ P ∧ q.1.2 ≤ P) (hy : ∀ q ∈ s, ∀ r ∈ s, q.2 = r.2) :
    s.card ≤ ⌊(2*C : ℝ) * (P:ℝ)^(0.04871567:ℝ)⌋₊ * 2 := by
  rcases s.eq_empty_or_nonempty with hs | ⟨q,hq⟩
  · simp [hs]
  obtain ⟨he,ha,hb⟩ := h q hq
  have hn : n ≤ 2*P^3 := by rw [← he, two_mul]; gcongr
  let t := if n = 0 then ({0} : Finset ℕ) else n.divisors
  have ht : t.card^64 ≤ 2*C*P^3 := by
    unfold t
    split
    · simp only [card_singleton, one_pow]; exact Nat.one_le_iff_ne_zero.mpr (by positivity)
    · rename_i hne
      exact (hd n hne).trans ((Nat.mul_le_mul_left C hn).trans_eq (by ring))
  have ht' : t.card ≤ ⌊(2*C : ℝ) * (P:ℝ)^(0.04871567:ℝ)⌋₊ := by
    apply Nat.le_floor
    apply le_of_pow_le_pow_left₀ (by decide : 64 ≠ 0) (by positivity)
    rw [mul_pow, ← Real.rpow_mul_natCast (by positivity)]
    calc
      _ ≤ (2*C : ℝ)*(P:ℝ)^3 := by exact_mod_cast ht
      _ ≤ _ := by
        apply mul_le_mul _ _ (by positivity) (by positivity)
        · exact le_self_pow₀ (by have : (1:ℝ) ≤ C := by exact_mod_cast hc
                                 linarith) (by decide)
        · rw [← Real.rpow_natCast]
          exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hp) (by norm_num)
  suffices s.card ≤ (t ×ˢ (univ : Finset Bool)).card by
    simpa using this.trans (by rw [card_product]; exact Nat.mul_le_mul_right _ ht')
  apply card_le_card_of_injOn (fun r => (r.1.1+r.1.2, decide (r.1.1 ≤ r.1.2)))
  · intro r hr
    have e := (h r hr).1
    refine mem_product.mpr ⟨?_, mem_univ _⟩
    unfold t
    split
    · rename_i hz
      rw [hz] at e
      simp at e
      simp [e]
    · rename_i hz
      exact Nat.mem_divisors.mpr ⟨e ▸ (by decide : Odd 3).nat_add_dvd_pow_add_pow
        r.1.1 r.1.2, hz⟩
  · intro r hr u hu eq
    obtain ⟨hs,ho⟩ := Prod.mk.inj eq
    obtain ⟨h₁,h₂⟩ := uniquePair _ _ _ _ hs ((h r hr).1.trans (h u hu).1.symm) ho
    exact Prod.ext (Prod.ext h₁ h₂) (hy r hr u hu)

theorem OMA.solution : OMA.R_Erdos325_erdos_325_variants_wooley_R1_H2_R1.H1 := by
  obtain ⟨C,hc,hd⟩ := divisorBound 64 (by decide)
  refine ⟨16*C, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop 1] with P hp
  intro d
  let u := Icc 0 P ×ˢ Icc 0 P
  let s := (u ×ˢ u).filter (fun q : Q =>
    q.1.1^3 + q.1.2^3 = q.2.1^3 + q.2.2^3 + d)
  let B := (2*C : ℝ) * (P:ℝ)^(0.04871567:ℝ)
  have hs : s.card ≤ (⌊B⌋₊ * 2) * u.card := by
    apply card_le_mul_card_image_of_maps_to (f := Prod.snd)
      (fun a ha => (mem_product.mp (mem_filter.mp ha).1).2)
    intro b _
    apply fiberBound _ P (b.1^3+b.2^3+d) C hc hd hp
    · intro q hq
      obtain ⟨hq,eq⟩ := mem_filter.mp hq
      obtain ⟨hm,he⟩ := mem_filter.mp hq
      obtain ⟨ha,hb⟩ := mem_product.mp (mem_product.mp hm).1
      exact ⟨by rw [← eq]; exact he, (mem_Icc.mp ha).2, (mem_Icc.mp hb).2⟩
    · intro q hq r hr
      exact (mem_filter.mp hq).2.trans (mem_filter.mp hr).2.symm
  have hu : u.card ≤ (2*P)^2 := by
    simp only [u, card_product, Nat.card_Icc, Nat.sub_zero, sq]
    exact Nat.mul_le_mul (by omega) (by omega)
  change (s.card : ℝ) ≤ _
  calc
    _ ≤ (⌊B⌋₊ : ℝ) * 2 * (2*(P:ℝ))^2 := by
      exact_mod_cast hs.trans (Nat.mul_le_mul_left _ hu)
    _ ≤ B * 2 * (2*(P:ℝ))^2 := by
      gcongr
      exact Nat.floor_le (by unfold B; positivity)
    _ = _ := by
      rw [show (2.04871567:ℝ) = 0.04871567 + (2:ℕ) by norm_num,
        Real.rpow_add (by positivity : (0:ℝ) < P), Real.rpow_natCast]
      unfold B
      ring
