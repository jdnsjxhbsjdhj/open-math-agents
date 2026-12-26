import OMAStatements.S_mo_466861
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_466861.main := by
  intro ℓ n hℓ
  have hp : ℓ.Prime := hℓ.out
  let φ := Matrix.GeneralLinearGroup.map (n := Fin n) (Int.castRingHom (ZMod ℓ))
  refine ⟨MonoidHom.normal_ker φ, ?_, ?_, ?_⟩
  · intro hℓ3 A m hm hker hAm
    by_contra hAne
    let d := orderOf A
    have hd_dvd : d ∣ m := orderOf_dvd_of_pow_eq_one hAm
    have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd (by omega)
    have hd_gt1 : 1 < d := by
      have : d ≠ 1 := fun h1 ↦ hAne (orderOf_eq_one_iff.mp h1)
      omega
    let q := d.minFac
    have hq_prime : q.Prime := Nat.minFac_prime (by omega)
    have hq_dvd : q ∣ d := Nat.minFac_dvd d
    let B0 : Matrix.GeneralLinearGroup (Fin n) ℤ := A ^ (d / q)
    have hB0_pow : B0 ^ q = 1 := by
      change (A ^ (d / q)) ^ q = 1
      rw [← pow_mul, Nat.div_mul_cancel hq_dvd]
      exact pow_orderOf_eq_one A
    have hB0_ne : B0 ≠ 1 := by
      intro h1
      have hd_le : d ≤ d / q := orderOf_le_of_pow_eq_one (Nat.div_pos (Nat.le_of_dvd hd_pos hq_dvd) hq_prime.pos) h1
      have hlt : d / q < d := Nat.div_lt_self hd_pos hq_prime.one_lt
      omega
    have hB0_ker : B0 ∈ MonoidHom.ker φ := Submonoid.pow_mem _ hker (d / q)
    let M : Matrix (Fin n) (Fin n) ℤ := B0.val
    have hM_pow : M ^ q = 1 := by
      have := congrArg Units.val hB0_pow
      simpa [M] using this
    have hM_ne : M ≠ 1 := fun h ↦ hB0_ne (Units.ext h)
    have hM_dvd : ∀ i j : Fin n, (ℓ : ℤ) ∣ (M - 1) i j := by
      intro i j
      have hmap : M.map (Int.castRingHom (ZMod ℓ)) = 1 := by
        have := congrArg Units.val hB0_ker
        simpa [φ, M] using this
      have hij := congrFun (congrFun hmap i) j
      simp only [Matrix.map_apply, Matrix.one_apply, Int.coe_castRingHom] at hij
      have hsub : ((M - 1) i j : ZMod ℓ) = 0 := by
        simp [Matrix.sub_apply, Matrix.one_apply, hij]
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ ℓ).mp hsub
    have hM_sub_ne : M - 1 ≠ 0 := sub_ne_zero.mpr hM_ne
    have hex_max : ∃ (k : ℕ) (C : Matrix (Fin n) (Fin n) ℤ),
        1 ≤ k ∧ M - 1 = ((ℓ : ℤ) ^ k) • C ∧ ¬ ∀ i j : Fin n, (ℓ : ℤ) ∣ C i j := by
      let S : ℕ := ∑ i : Fin n, ∑ j : Fin n, ((M - 1) i j).natAbs
      have hex_bound : ∀ k : ℕ, (∀ i j : Fin n, (ℓ : ℤ) ^ k ∣ (M - 1) i j) → k ≤ S := by
        intro k hk
        have hex_nz : ∃ i j : Fin n, (M - 1) i j ≠ 0 := by
          by_contra hall; push Not at hall
          exact hM_sub_ne (Matrix.ext hall)
        obtain ⟨i0, j0, hnz⟩ := hex_nz
        have hpos : 0 < ((M - 1) i0 j0).natAbs := Int.natAbs_pos.mpr hnz
        have hle_abs : ℓ ^ k ≤ ((M - 1) i0 j0).natAbs := by
          have hdvd := hk i0 j0
          have hna : ((ℓ : ℤ) ^ k).natAbs ∣ ((M - 1) i0 j0).natAbs := Int.natAbs_dvd_natAbs.mpr hdvd
          have h1 : ℓ ^ k ∣ ((M - 1) i0 j0).natAbs := by simpa using hna
          exact Nat.le_of_dvd hpos h1
        have hk_lt : k < ℓ ^ k := by
          calc k < 2 ^ k := Nat.lt_two_pow_self
            _ ≤ ℓ ^ k := Nat.pow_le_pow_left (by omega) k
        have hle_S : ((M - 1) i0 j0).natAbs ≤ S := by
          calc ((M - 1) i0 j0).natAbs
              ≤ ∑ j : Fin n, ((M - 1) i0 j).natAbs :=
                Finset.single_le_sum (f := fun j ↦ ((M - 1) i0 j).natAbs) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j0)
            _ ≤ S :=
                Finset.single_le_sum (f := fun i ↦ ∑ j : Fin n, ((M - 1) i j).natAbs) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i0)
        omega
      classical
      let P : ℕ → Prop := fun k ↦ ∀ i j : Fin n, (ℓ : ℤ) ^ k ∣ (M - 1) i j
      let k := Nat.findGreatest P S
      have hP1 : P 1 := fun i j ↦ by simpa using hM_dvd i j
      have h1_le_S : 1 ≤ S := hex_bound 1 hP1
      have hk_ge1 : 1 ≤ k := Nat.le_findGreatest h1_le_S hP1
      have hPk : P k := Nat.findGreatest_spec (m := 1) h1_le_S hP1
      have hnot_succ : ¬ P (k + 1) := by
        intro hs
        have hle := hex_bound (k + 1) hs
        have := Nat.le_findGreatest hle hs
        omega
      let C : Matrix (Fin n) (Fin n) ℤ := fun i j ↦ (M - 1) i j / (ℓ : ℤ) ^ k
      refine ⟨k, C, hk_ge1, ?_, ?_⟩
      · ext i j
        simp only [C]
        exact (Int.mul_ediv_cancel' (hPk i j)).symm
      · intro hall
        apply hnot_succ
        intro i j
        obtain ⟨u, hu⟩ := hall i j
        refine ⟨u, ?_⟩
        have hmul := (Int.mul_ediv_cancel' (hPk i j)).symm
        change (M - 1) i j = (ℓ : ℤ) ^ k * C i j at hmul
        rw [hmul, hu, pow_succ]; ring
    obtain ⟨k, C, hk1, hMC, hC_ndvd⟩ := hex_max
    have hM_eq : M = 1 + ((ℓ : ℤ) ^ k) • C := by
      rw [← hMC]; abel
    have hexp : M ^ q = 1 + ((q : ℤ) * (ℓ : ℤ) ^ k) • C +
        ∑ r ∈ Finset.Icc 2 q, (q.choose r : ℤ) • (((ℓ : ℤ) ^ k • C) ^ r) := by
      rw [hM_eq]
      have hcomm : Commute (((ℓ : ℤ) ^ k) • C) (1 : Matrix (Fin n) (Fin n) ℤ) := Commute.one_right _
      rw [add_comm, hcomm.add_pow]
      have hq2 : 2 ≤ q := hq_prime.two_le
      have hsplit : Finset.range (q + 1) = insert 0 (insert 1 (Finset.Icc 2 q)) := by
        ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
      have h0n : (0 : ℕ) ∉ insert 1 (Finset.Icc 2 q) := by simp
      have h1n : (1 : ℕ) ∉ Finset.Icc 2 q := by simp
      rw [hsplit, Finset.sum_insert h0n, Finset.sum_insert h1n]
      simp only [pow_zero, one_pow, mul_one, one_mul, Nat.choose_zero_right, Nat.choose_one_right,
        pow_one, add_assoc]
      rw [Nat.cast_one]
      refine congrArg (1 + ·) (congrArg₂ (· + ·) ?_ ?_)
      · ext i j
        rw [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply]
        simp [Matrix.natCast_apply, mul_comm, mul_assoc]
      · refine Finset.sum_congr rfl fun r _ ↦ ?_
        ext i j
        rw [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply]
        simp [Matrix.natCast_apply, mul_comm]
    have hzero : ((q : ℤ) * (ℓ : ℤ) ^ k) • C +
        ∑ r ∈ Finset.Icc 2 q, (q.choose r : ℤ) • (((ℓ : ℤ) ^ k • C) ^ r) = 0 := by
      have h1 : 1 + (((q : ℤ) * (ℓ : ℤ) ^ k) • C +
          ∑ r ∈ Finset.Icc 2 q, (q.choose r : ℤ) • (((ℓ : ℤ) ^ k • C) ^ r)) = 1 := by
        rw [← add_assoc, ← hexp, hM_pow]
      exact add_left_cancel (h1.trans (add_zero 1).symm)
    have hℓ_ne : (ℓ : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
    by_cases hql : q = ℓ
    · rw [hql] at hzero
      have hdvd_sum : ∀ i j : Fin n, (ℓ : ℤ) ^ (k + 2) ∣
          (∑ r ∈ Finset.Icc 2 ℓ, (ℓ.choose r : ℤ) • (((ℓ : ℤ) ^ k • C) ^ r)) i j := by
        intro i j
        rw [Matrix.sum_apply]
        refine Finset.dvd_sum fun r hr ↦ ?_
        have hr2 : 2 ≤ r := (Finset.mem_Icc.mp hr).1
        have hrl : r ≤ ℓ := (Finset.mem_Icc.mp hr).2
        rw [smul_pow, smul_smul, Matrix.smul_apply, smul_eq_mul, ← pow_mul]
        by_cases hreq : r = ℓ
        · rw [hreq]
          have hpow : k + 2 ≤ k * ℓ := by nlinarith
          have hd : (ℓ : ℤ) ^ (k + 2) ∣ (ℓ : ℤ) ^ (k * ℓ) := pow_dvd_pow _ hpow
          exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd _) _
        · have hrlt : r < ℓ := lt_of_le_of_ne hrl hreq
          have hch : (ℓ : ℤ) ∣ (ℓ.choose r : ℤ) := by
            exact_mod_cast hp.dvd_choose_self (by omega) hrlt
          have hpow : k + 1 ≤ k * r := by nlinarith
          have hd : (ℓ : ℤ) ^ (k + 1) ∣ (ℓ : ℤ) ^ (k * r) := pow_dvd_pow _ hpow
          have hprod : (ℓ : ℤ) ^ (k + 2) ∣ (ℓ.choose r : ℤ) * (ℓ : ℤ) ^ (k * r) := by
            rw [show k + 2 = 1 + (k + 1) by omega, pow_add, pow_one]
            exact mul_dvd_mul hch hd
          exact dvd_mul_of_dvd_left hprod _
      apply hC_ndvd
      intro i j
      have hij := congrFun (congrFun hzero i) j
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply] at hij
      have heq : (ℓ : ℤ) ^ (k + 1) * C i j =
          -(∑ r ∈ Finset.Icc 2 ℓ, (ℓ.choose r : ℤ) • (((ℓ : ℤ) ^ k • C) ^ r)) i j := by
        rw [pow_succ'] at *
        linarith
      have hdv : (ℓ : ℤ) ^ (k + 2) ∣ (ℓ : ℤ) ^ (k + 1) * C i j := by
        rw [heq]; exact dvd_neg.mpr (hdvd_sum i j)
      rw [show k + 2 = (k + 1) + 1 by omega, pow_succ] at hdv
      exact (mul_dvd_mul_iff_left (pow_ne_zero (k + 1) hℓ_ne)).mp hdv
    · have hdvd_sum : ∀ i j : Fin n, (ℓ : ℤ) ^ (k + 1) ∣
          (∑ r ∈ Finset.Icc 2 q, (q.choose r : ℤ) • (((ℓ : ℤ) ^ k • C) ^ r)) i j := by
        intro i j
        rw [Matrix.sum_apply]
        refine Finset.dvd_sum fun r hr ↦ ?_
        have hr2 : 2 ≤ r := (Finset.mem_Icc.mp hr).1
        rw [smul_pow, smul_smul, Matrix.smul_apply, smul_eq_mul, ← pow_mul]
        have hpow : k + 1 ≤ k * r := by nlinarith
        have hd : (ℓ : ℤ) ^ (k + 1) ∣ (ℓ : ℤ) ^ (k * r) := pow_dvd_pow _ hpow
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd _) _
      apply hC_ndvd
      intro i j
      have hij := congrFun (congrFun hzero i) j
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply] at hij
      have heq : (ℓ : ℤ) ^ k * ((q : ℤ) * C i j) =
          -(∑ r ∈ Finset.Icc 2 q, (q.choose r : ℤ) • (((ℓ : ℤ) ^ k • C) ^ r)) i j := by
        linarith
      have hdv : (ℓ : ℤ) ^ (k + 1) ∣ (ℓ : ℤ) ^ k * ((q : ℤ) * C i j) := by
        rw [heq]; exact dvd_neg.mpr (hdvd_sum i j)
      rw [pow_succ] at hdv
      have hqC : (ℓ : ℤ) ∣ (q : ℤ) * C i j :=
        (mul_dvd_mul_iff_left (pow_ne_zero k hℓ_ne)).mp hdv
      have hnd : ¬ (ℓ : ℤ) ∣ (q : ℤ) := by
        intro h
        have hn : ℓ ∣ q := by exact_mod_cast h
        exact hql ((Nat.prime_dvd_prime_iff_eq hp hq_prime).mp hn).symm
      exact (Int.prime_iff_natAbs_prime.mpr (by simpa using hp)).dvd_or_dvd hqC |>.resolve_left hnd
  · intro hℓ2 hn1
    subst hℓ2
    let negI : Matrix.GeneralLinearGroup (Fin n) ℤ := ⟨-1, -1, by change (-1 : Matrix (Fin n) (Fin n) ℤ) * (-1) = 1; simp, by change (-1 : Matrix (Fin n) (Fin n) ℤ) * (-1) = 1; simp⟩
    refine ⟨negI, ?_, ?_, ?_⟩
    · intro h
      have h00 := congrFun (congrFun (congrArg (fun u : Matrix.GeneralLinearGroup (Fin n) ℤ ↦ u.val) h) ⟨0, hn1⟩) ⟨0, hn1⟩
      simp [negI] at h00
    · exact Units.ext (by rw [sq]; change (-1 : Matrix (Fin n) (Fin n) ℤ) * (-1) = 1; simp)
    · rw [MonoidHom.mem_ker]; apply Units.ext; change negI.val.map (Int.castRingHom (ZMod 2)) = 1
      ext i j
      simp only [negI, Matrix.map_apply, Matrix.neg_apply, Matrix.one_apply, Int.coe_castRingHom]
      by_cases h : i = j <;> simp [h] <;> decide
  · intro N hN2
    constructor
    · intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [pow_succ, ih]
        calc (1 + (m : ℤ) • N) * (1 + N)
            = 1 + (m : ℤ) • N + N + (m : ℤ) • (N * N) := by
              noncomm_ring [Matrix.mul_smul, Matrix.smul_mul]
          _ = 1 + ((m + 1 : ℕ) : ℤ) • N := by
              have hNN : N * N = 0 := by simpa [sq] using hN2
              rw [hNN, smul_zero, add_zero, Nat.cast_succ, add_smul, one_smul, add_assoc]
    · constructor
      · intro h i j
        have hij := congrFun (congrFun h i) j
        simp only [Matrix.map_apply, Matrix.add_apply, Matrix.one_apply, Int.coe_castRingHom] at hij
        have h0 : (N i j : ZMod ℓ) = 0 := by
          split_ifs at hij <;> simpa using hij
        exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ ℓ).mp h0
      · intro hdvd
        ext i j
        simp only [Matrix.map_apply, Matrix.add_apply, Matrix.one_apply, Int.coe_castRingHom]
        have h0 : (N i j : ZMod ℓ) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ ℓ).mpr (hdvd i j)
        simp [h0]
