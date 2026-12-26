import OMAReductions.R_mse_2615963_R3_H2_R2_H2_R1_H2_R1

-- Credit: @bigdegenenergy

namespace OMA.P_mse_2615963_R3_H2_R2_H2_R1_H2_R1_H2

open Finset OMA.R_mse_2615963_R3_H2_R2_H2_R1_H2_R1

private def Good (n p : ℕ) : Prop :=
  ((p - 1) ∣ (n - 1) ∧ ¬ ((p + 1) ∣ (n - 1)) ∧
    Int.ModEq (p : ℤ) ((n / p : ℕ) : ℤ) 1) ∨
  ((p + 1) ∣ (n - 1) ∧ ¬ ((p - 1) ∣ (n - 1)) ∧
    Int.ModEq (p : ℤ) ((n / p : ℕ) : ℤ) (-1))

private theorem odd_of_odd_dvd {n p : ℕ} (ho : Odd n) (hp : p ∣ n) : Odd p := by
  rw [Nat.odd_iff] at ho ⊢
  by_contra h
  have ht : 2 ∣ p := by omega
  have := ht.trans hp
  omega

private def classWeight (p : ℕ) : ℕ :=
  if p < 769 ∧ p.Prime then 769000000 / p + 1 - 1000000 else 0

private theorem weight_bound {p : ℕ} (hp : p.Prime) :
    769000000 ≤ p * (1000000 + classWeight p) := by
  by_cases hs : p < 769
  · have h := Nat.div_add_mod 769000000 p
    have hh := Nat.mod_lt 769000000 hp.pos
    have he : 769000000 ≤ p*(769000000/p+1) := by
      rw [Nat.mul_add, mul_one]
      omega
    have hf : 1000000 ≤ 769000000/p+1 := by
      have h' := (Nat.le_div_iff_mul_le hp.pos).mpr
        (show 1000000*p ≤ 769000000 by omega)
      omega
    rw [classWeight, if_pos ⟨hs,hp⟩, Nat.add_sub_of_le hf]
    exact he
  · rw [classWeight, if_neg (fun h => hs h.1), add_zero]
    omega

private theorem class_sum_bound {a n bound : ℕ} {s : Finset ℕ}
    (ha : a = 1 ∨ a = 11)
    (hclass : ∀ p ∈ s, p.Prime ∧ p % 12 = a ∧ p ∣ n)
    (hcard : s.card ≤ 100)
    (htable : ∑ i ∈ range 64, classWeight (12*i+a) = bound) :
    769000000 * (∑ p ∈ s, n/p) ≤ n * (100000000 + bound) := by
  have hsum : ∑ p ∈ s, classWeight p ≤ bound := by
    have eq : ∑ p ∈ s.filter (fun p => p < 769), classWeight p =
        ∑ p ∈ s, classWeight p := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro p hp
      by_cases hh : p < 769
      · simp [hh]
      · simp [hh,classWeight]
    have hsub : s.filter (fun p => p < 769) ⊆ (range 64).image (fun i => 12*i+a) := by
      intro p hp
      obtain ⟨pm,ps⟩ := mem_filter.mp hp
      have hr := (hclass p pm).2.1
      apply mem_image.mpr
      refine ⟨p/12, mem_range.mpr ?_, ?_⟩
      · rcases ha with rfl|rfl <;> omega
      · omega
    rw [← eq, ← htable, ← Finset.sum_image (f := classWeight)
      (s := range 64) (g := fun i => 12*i+a) (by intro x _ y _ he; change 12*x+a = 12*y+a at he; omega)]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
  have hpt : ∀ p ∈ s, 769000000*(n/p) ≤ n*(1000000+classWeight p) := by
    intro p hp
    have ⟨prime,_,dvd⟩ := hclass p hp
    calc
      769000000*(n/p) ≤ (p*(1000000+classWeight p))*(n/p) :=
        Nat.mul_le_mul_right _ (weight_bound prime)
      _ = (p*(n/p))*(1000000+classWeight p) := by ring
      _ = n*(1000000+classWeight p) := by rw [Nat.mul_div_cancel' dvd]
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ p ∈ s, n*(1000000+classWeight p) := Finset.sum_le_sum hpt
    _ = n*(s.card*1000000+ ∑ p ∈ s, classWeight p) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib]
      simp
    _ ≤ n*(100000000+bound) := Nat.mul_le_mul_left _ (by omega)

private theorem signed_classes_of_three {n : ℕ} (hn : 0 < n) (ho : Odd n)
    (h3 : 3 ∈ n.primeFactors) (h : ∀ p ∈ n.primeFactors, Good n p) :
    (2 ∣ n-1) ∧
    (∀ p ∈ n.primeFactors, (p-1) ∣ n-1 → p = 3 ∨ p%12=11) ∧
    (∀ p ∈ n.primeFactors, ¬ ((p-1) ∣ n-1) → p%12=1) := by
  have oddN := Nat.odd_iff.mp ho
  have h2 : 2 ∣ n-1 := by omega
  have h4 : ¬ 4 ∣ n-1 := by
    rcases h 3 h3 with ⟨_, hp, _⟩ | ⟨_, hm, _⟩
    · exact hp
    · exact (hm h2).elim
  have three := Nat.dvd_of_mem_primeFactors h3
  have hf : ¬ 3 ∣ n-1 := by omega
  refine ⟨h2, ?_, ?_⟩
  · intro p hp per
    by_cases eq : p = 3
    · exact Or.inl eq
    have not3 : ¬ 3 ∣ p := fun dv =>
      eq ((Nat.prime_dvd_prime_iff_eq (by decide) (Nat.prime_of_mem_primeFactors hp)).mp dv).symm
    have hpos := Nat.pos_of_mem_primeFactors hp
    have po := Nat.odd_iff.mp (odd_of_odd_dvd ho (Nat.dvd_of_mem_primeFactors hp))
    have hf3 : ¬ 3 ∣ p-1 := fun dv => hf (dv.trans per)
    have hf4 : ¬ 4 ∣ p-1 := fun dv => h4 (dv.trans per)
    have r3 : p%3 = 2 := by omega
    have r4 : p%4 = 3 := by omega
    have r3' : (p%12)%3 = 2 := by rwa [Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 12)]
    have r4' : (p%12)%4 = 3 := by rwa [Nat.mod_mod_of_dvd _ (by decide : 4 ∣ 12)]
    exact Or.inr (by omega)
  · intro p hp per
    have ne : p ≠ 3 := by rintro rfl; exact per h2
    have not3 : ¬ 3 ∣ p := fun dv =>
      ne ((Nat.prime_dvd_prime_iff_eq (by decide) (Nat.prime_of_mem_primeFactors hp)).mp dv).symm
    have po := Nat.odd_iff.mp (odd_of_odd_dvd ho (Nat.dvd_of_mem_primeFactors hp))
    have per' : (p+1) ∣ n-1 := by
      rcases h p hp with ⟨yes,_,_⟩ | ⟨yes,_,_⟩
      · exact (per yes).elim
      · exact yes
    have hf3 : ¬ 3 ∣ p+1 := fun dv => hf (dv.trans per')
    have hf4 : ¬ 4 ∣ p+1 := fun dv => h4 (dv.trans per')
    have r3 : p%3 = 1 := by omega
    have r4 : p%4 = 1 := by omega
    have r3' : (p%12)%3 = 1 := by rwa [Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 12)]
    have r4' : (p%12)%4 = 1 := by rwa [Nat.mod_mod_of_dvd _ (by decide : 4 ∣ 12)]
    omega

private theorem many_of_three {n : ℕ} (hn : 100 ≤ n) (hsq : Squarefree n)
    (ho : Odd n) (h3 : 3 ∈ n.primeFactors)
    (h : ∀ p ∈ n.primeFactors, Good n p) :
    101 ≤ n.primeFactors.card := by
  by_contra! small
  let primes := n.primeFactors
  let pos := (primes.erase 3).filter (fun p => (p-1) ∣ n-1)
  let neg := (primes.erase 3).filter (fun p => ¬ ((p-1) ∣ n-1))
  let sign (p : ℕ) : ℤ := if (p-1) ∣ n-1 then 1 else -1
  let total : ℤ := ∑ p ∈ primes, sign p * ((n/p : ℕ) : ℤ)
  have ⟨atThree, plusClass, minusClass⟩ := signed_classes_of_three (by omega) ho h3 h
  have hsign : ∀ p ∈ primes, sign p = 1 ∨ sign p = -1 := by
    intro p _
    dsimp [sign]
    split_ifs <;> simp
  have hd : (n : ℤ) ∣ total - 1 := by
    apply OMA.R_mse_2615963_R3_H2_R2.signed_cofactor_sum hsq sign hsign
    intro p hp
    rcases h p hp with ⟨hper,_,hmod⟩ | ⟨_,hper,hmod⟩
    · simpa only [sign,if_pos hper] using hmod.symm.dvd
    · simpa only [sign,if_neg hper] using hmod.symm.dvd
  have hpos (p : ℕ) (hp : p ∈ pos) : p.Prime ∧ p % 12 = 11 ∧ p ∣ n := by
    have ⟨⟨ne,mem⟩,per⟩ := mem_filter.mp hp |>.imp mem_erase.mp id
    exact ⟨Nat.prime_of_mem_primeFactors mem, (plusClass p mem per).resolve_left ne,
      Nat.dvd_of_mem_primeFactors mem⟩
  have hneg (p : ℕ) (hp : p ∈ neg) : p.Prime ∧ p % 12 = 1 ∧ p ∣ n := by
    have ⟨mem,per⟩ := mem_filter.mp hp
    have hm := (mem_erase.mp mem).2
    exact ⟨Nat.prime_of_mem_primeFactors hm, minusClass p hm per, Nat.dvd_of_mem_primeFactors hm⟩
  have hcard : primes.card ≤ 100 := by dsimp [primes]; omega
  have hposcard : pos.card ≤ 100 :=
    (card_le_card (filter_subset _ _)).trans (card_erase_le.trans hcard)
  have hnegcard : neg.card ≤ 100 :=
    (card_le_card (filter_subset _ _)).trans (card_erase_le.trans hcard)
  have htableP : ∑ i ∈ range 64, classWeight (12*i+11) = 187499631 := by decide +kernel
  have htableN : ∑ i ∈ range 64, classWeight (12*i+1) = 139367852 := by decide +kernel
  have posBd := class_sum_bound (Or.inr rfl) hpos hposcard htableP
  have negBd := class_sum_bound (Or.inl rfl) hneg hnegcard htableN
  have hsplit : total = ((n / 3 : ℕ) : ℤ) +
      ((∑ p ∈ pos, n/p : ℕ) : ℤ) - ((∑ p ∈ neg, n/p : ℕ) : ℤ) := by
    dsimp only [total]
    rw [← Finset.sum_erase_add primes (fun p => sign p * ((n/p : ℕ) : ℤ)) h3]
    rw [show sign 3 = 1 from if_pos atThree, one_mul]
    simp only [Nat.cast_sum]
    dsimp only [pos, neg]
    rw [Finset.sum_filter, Finset.sum_filter]
    have hh : (∑ p ∈ primes.erase 3, sign p * ((n/p : ℕ) : ℤ)) =
        (∑ p ∈ primes.erase 3, if (p-1) ∣ n-1 then ((n/p : ℕ) : ℤ) else 0) -
        (∑ p ∈ primes.erase 3, if ¬ ((p-1) ∣ n-1) then ((n/p : ℕ) : ℤ) else 0) := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro p _
      by_cases per : (p-1) ∣ n-1 <;> simp [sign,per]
    rw [hh]
    ring
  have hco : (3 : ℤ) * ((n/3 : ℕ) : ℤ) = n := by
    exact_mod_cast Nat.mul_div_cancel' (Nat.dvd_of_mem_primeFactors h3)
  have hpz : 769000000 * ((∑ p ∈ pos, n/p : ℕ) : ℤ) ≤ (n : ℤ)*287499631 := by
    simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, show (100000000 : ℤ) + 187499631 = 287499631 by decide]
      using (Nat.cast_le (α := ℤ)).mpr posBd
  have hnz : 769000000 * ((∑ p ∈ neg, n/p : ℕ) : ℤ) ≤ (n : ℤ)*239367852 := by
    simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, show (100000000 : ℤ) + 139367852 = 239367852 by decide]
      using (Nat.cast_le (α := ℤ)).mpr negBd
  have hp0 : (0 : ℤ) ≤ ((∑ p ∈ pos, n/p : ℕ) : ℤ) := Int.natCast_nonneg _
  have hn0 : (0 : ℤ) ≤ ((∑ p ∈ neg, n/p : ℕ) : ℤ) := Int.natCast_nonneg _
  have hn' : (100 : ℤ) ≤ n := by exact_mod_cast hn
  have hlow : 0 < total - 1 := by linarith only [hsplit,hco,hnz,hp0,hn']
  have hupp : total - 1 < (n : ℤ) := by linarith only [hsplit,hco,hpz,hn0,hn']
  exact (not_lt_of_ge (Int.le_of_dvd hlow hd)) hupp

end OMA.P_mse_2615963_R3_H2_R2_H2_R1_H2_R1_H2

theorem OMA.solution : OMA.R_mse_2615963_R3_H2_R2_H2_R1_H2_R1.H2 := by
  intro n hn sq odd h3 good
  open OMA.P_mse_2615963_R3_H2_R2_H2_R1_H2_R1_H2 in
  exact ⟨many_of_three hn sq odd h3 good,
    (signed_classes_of_three (by omega) odd h3 good).2⟩
