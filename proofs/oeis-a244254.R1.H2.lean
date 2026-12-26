import OMAReductions.R_oeis_a244254_R1

-- Step oeis-a244254.R1.H2: hypothesis H2 of reduction oeis-a244254.R1

theorem OMA.solution : OMA.R_oeis_a244254_R1.H2 := by
  classical
  intro m hm
  set N := (m + 1).factorial
  set d := N * (2 * N + 1) with hd
  have dp : 0 < d := by positivity
  let pr : ℕ → ℕ := fun j => Nat.nth Nat.Prime (m * d + 1 + j)
  have pp : ∀ j, (pr j).Prime := fun j => Nat.prime_nth_prime _
  have pb : ∀ j, m * d + 1 + j + 2 ≤ pr j := fun j => Nat.add_two_le_nth_prime _
  have inj : Function.Injective pr := by
    intro a b h
    have := (Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective h
    omega
  let J := (Finset.range (m * d + 1)).filter (fun j => ¬ d ∣ j)
  have hs : ∀ j ∈ J, pr j ≠ 0 := fun j _ => (pp j).ne_zero
  have pair : Set.Pairwise (J : Set ℕ) (Function.onFun Nat.Coprime pr) := by
    intro a _ b _ h
    exact (Nat.coprime_primes (pp a) (pp b)).mpr (fun e => h (inj e))
  let r0 := Nat.chineseRemainderOfFinset (fun j => pr j - j) pr J hs pair
  set r := r0.val
  have rm : ∀ j ∈ J, r ≡ pr j - j [MOD pr j] := r0.property
  set Q := ∏ j ∈ J, pr j
  have q : 0 < Q := Finset.prod_pos (fun j _ => (pp j).pos)
  have c : ∀ j ∈ J, pr j ∣ r + j := by
    intro j hj
    have a := (rm j hj).add_right j
    have h : j < pr j := by have := pb j; omega
    rw [Nat.sub_add_cancel h.le] at a
    exact (Nat.modEq_zero_iff_dvd).mp (a.trans (Nat.modEq_zero_iff_dvd.mpr dvd_rfl))
  refine ⟨d, 2 * N, Q, r, dp, ?_, q, rfl, ?_, ?_⟩
  · rw [show 2 * N * (2 * N + 1) = 2 * d by rw [hd]; ring]
    omega
  · intro p hp
    by_cases hQ : p ∣ Q
    · obtain ⟨j, hj, hpj⟩ := (Prime.dvd_finsetProd_iff hp.prime _).mp hQ
      have pe : p = pr j := (Nat.prime_dvd_prime_iff_eq hp (pp j)).mp hpj
      have jm := Finset.mem_filter.mp hj
      have jl : j ≤ m * d := by have := Finset.mem_range.mp jm.1; omega
      refine ⟨0, fun i hi hdiv => ?_⟩
      rw [mul_zero, zero_add] at hdiv
      have a : r + i * d ≡ r + j [MOD p] :=
        (Nat.modEq_zero_iff_dvd.mpr hdiv).trans
          (Nat.modEq_zero_iff_dvd.mpr (pe ▸ c j hj)).symm
      have b := Nat.ModEq.add_left_cancel' r a
      have pbj := pb j
      have id := Nat.mul_le_mul_right d hi
      have e := Nat.ModEq.eq_of_lt_of_lt b (by omega) (by omega)
      exact jm.2 ⟨i, by rw [e.symm, mul_comm]⟩
    · by_cases hdv : p ∣ d
      · by_cases hr : p ∣ r
        · refine ⟨1, fun i _ hdiv => hQ ?_⟩
          rw [mul_one, add_assoc] at hdiv
          exact (Nat.dvd_add_left (dvd_add hr (dvd_mul_of_dvd_right hdv i))).mp hdiv
        · refine ⟨0, fun i _ hdiv => hr ?_⟩
          rw [mul_zero, zero_add] at hdiv
          exact (Nat.dvd_add_left (dvd_mul_of_dvd_right hdv i)).mp hdiv
      · have big : m + 1 < p := by
          by_contra h
          exact hdv (dvd_mul_of_dvd_left (Nat.dvd_factorial hp.pos (by omega)) _)
        by_contra h
        push Not at h
        choose f hf using h
        obtain ⟨a, ha, b, hb, ne, eq⟩ :=
          Finset.exists_ne_map_eq_of_card_lt_of_maps_to (s := Finset.range (m + 2))
            (t := Finset.range (m + 1)) (by simp) (f := f)
            (fun t _ => Finset.mem_coe.mpr (Finset.mem_range.mpr (by have := (hf t).1; omega)))
        have e1 := (hf a).2
        have e2 := (hf b).2
        rw [eq] at e1
        have x : Q * a + r + f b * d ≡ Q * b + r + f b * d [MOD p] :=
          (Nat.modEq_zero_iff_dvd.mpr e1).trans (Nat.modEq_zero_iff_dvd.mpr e2).symm
        have y : Q * a ≡ Q * b [MOD p] :=
          Nat.ModEq.add_right_cancel' r (Nat.ModEq.add_right_cancel' _ x)
        have cop : Nat.gcd p Q = 1 :=
          (Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd hp).mpr hQ).symm)
        have z := Nat.ModEq.cancel_left_of_coprime cop y
        have := Nat.ModEq.eq_of_lt_of_lt z
          (by have := Finset.mem_range.mp ha; omega)
          (by have := Finset.mem_range.mp hb; omega)
        exact ne this
  · intro j hj hdj
    have hjJ : j ∈ J := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hdj⟩
    exact ⟨pr j, pp j, Finset.dvd_prod_of_mem _ hjJ, c j hjJ⟩
