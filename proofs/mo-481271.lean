import OMAStatements.S_mo_481271

open OMA.S_mo_481271

theorem OMA.solution : type_of% @OMA.S_mo_481271.main := by
  intro l p hl hp hne
  refine ⟨?_, ?_, ?_⟩
  · -- Part 1: no ring homomorphism Z_[l] -> Z_[p] for distinct primes l != p
    refine ⟨fun f => ?_⟩
    have hunit_l : IsUnit (p : ℤ_[l]) := by
      have hndvd : ¬ l ∣ p := by
        intro hdvd
        exact hne ((Nat.prime_dvd_prime_iff_eq hl.out hp.out).mp hdvd)
      exact (PadicInt.isUnit_iff).mpr (by
        rw [PadicInt.norm_natCast_eq_one_iff]
        exact hl.out.coprime_iff_not_dvd.mpr hndvd)
    have hunit_p : IsUnit (p : ℤ_[p]) := by
      simpa [map_natCast] using hunit_l.map f
    have hnorm : ‖(p : ℤ_[p])‖ = 1 := PadicInt.isUnit_iff.mp hunit_p
    have hlt : ‖(p : ℤ_[p])‖ < 1 := by
      rw [PadicInt.norm_eq_zpow_neg_valuation (Nat.cast_ne_zero.mpr hp.out.ne_zero)]
      have hval : (p : ℤ_[p]).valuation = 1 := PadicInt.valuation_p
      rw [hval]
      have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.one_lt
      exact zpow_lt_one_of_neg₀ hp1 (by norm_num)
    linarith
  · -- Part 2: no ring homomorphism Q_[l] -> Q (uncountable vs countable)
    refine ⟨fun f => ?_⟩
    have hinj : Function.Injective f := f.injective
    have hcount : Countable ℚ_[l] := Function.Injective.countable hinj
    have hunc : ¬ Countable ℚ_[l] := by
      intro hc
      have hcard : Cardinal.mk ℚ_[l] ≤ Cardinal.aleph0 := Cardinal.mk_le_aleph0_iff.mpr hc
      have hsub : Function.Injective (fun x : ℤ_[l] => (x : ℚ_[l])) := Subtype.val_injective
      have hcZ : Countable ℤ_[l] := Function.Injective.countable hsub
      have hbig : Cardinal.continuum ≤ Cardinal.mk ℤ_[l] := by
        have hinj_seq : Function.Injective (fun s : ℕ → Bool =>
            ∑' n : ℕ, (if s n then (l : ℤ_[l]) ^ n else 0)) := by
          intro s t hst
          by_contra hne_st
          have hex : ∃ n : ℕ, s n ≠ t n := Function.ne_iff.mp hne_st
          let m := Nat.find hex
          have hm : s m ≠ t m := Nat.find_spec hex
          have hlt : ∀ k < m, s k = t k := fun k hk => not_not.mp (Nat.find_min hex hk)
          have hgeom : Summable (fun n : ℕ => ((l : ℝ)⁻¹) ^ n) :=
            summable_geometric_of_lt_one (by positivity)
              (inv_lt_one_of_one_lt₀ (by exact_mod_cast hl.out.one_lt))
          have hsum_s : Summable (fun n : ℕ => (if s n then (l : ℤ_[l]) ^ n else 0)) := by
            refine Summable.of_norm_bounded hgeom (fun n => ?_)
            split_ifs
            · rw [norm_pow, PadicInt.norm_p]
            · simp
          have hsum_t : Summable (fun n : ℕ => (if t n then (l : ℤ_[l]) ^ n else 0)) := by
            refine Summable.of_norm_bounded hgeom (fun n => ?_)
            split_ifs
            · rw [norm_pow, PadicInt.norm_p]
            · simp
          have hdiff : ∑' n : ℕ, ((if s n then (l : ℤ_[l]) ^ n else 0) -
              (if t n then (l : ℤ_[l]) ^ n else 0)) = 0 := by
            rw [hsum_s.tsum_sub hsum_t]
            exact sub_eq_zero.mpr hst
          have hshift : (l : ℤ_[l]) ^ (m + 1) ∣
              ∑' n : ℕ, ((if s (n + (m + 1)) then (l : ℤ_[l]) ^ (n + (m + 1)) else 0) -
                (if t (n + (m + 1)) then (l : ℤ_[l]) ^ (n + (m + 1)) else 0)) := by
            have hfac : ∀ n : ℕ,
                (if s (n + (m + 1)) then (l : ℤ_[l]) ^ (n + (m + 1)) else 0) -
                (if t (n + (m + 1)) then (l : ℤ_[l]) ^ (n + (m + 1)) else 0) =
                (l : ℤ_[l]) ^ (m + 1) *
                ((if s (n + (m + 1)) then (l : ℤ_[l]) ^ n else 0) -
                  (if t (n + (m + 1)) then (l : ℤ_[l]) ^ n else 0)) := by
              intro n; split_ifs <;> ring
            simp_rw [hfac]
            have htail_sum : Summable (fun n : ℕ =>
                (if s (n + (m + 1)) then (l : ℤ_[l]) ^ n else 0) -
                (if t (n + (m + 1)) then (l : ℤ_[l]) ^ n else 0)) := by
              refine Summable.of_norm_bounded (hgeom.mul_left 2) (fun n => ?_)
              have hle_b : ∀ b : Bool, ‖(if b then (l : ℤ_[l]) ^ n else 0)‖ ≤ ((l : ℝ)⁻¹) ^ n := by
                intro b; split_ifs
                · rw [norm_pow, PadicInt.norm_p]
                · simp
              calc
                ‖(if s (n + (m + 1)) then (l : ℤ_[l]) ^ n else 0) -
                    (if t (n + (m + 1)) then (l : ℤ_[l]) ^ n else 0)‖
                    ≤ ‖(if s (n + (m + 1)) then (l : ℤ_[l]) ^ n else 0)‖ +
                      ‖(if t (n + (m + 1)) then (l : ℤ_[l]) ^ n else 0)‖ :=
                      norm_sub_le _ _
                _ ≤ ((l : ℝ)⁻¹) ^ n + ((l : ℝ)⁻¹) ^ n := add_le_add (hle_b _) (hle_b _)
                _ = 2 * ((l : ℝ)⁻¹) ^ n := by ring
            have hmul_eq : ∑' n : ℕ, (l : ℤ_[l]) ^ (m + 1) *
                ((if s (n + (m + 1)) then (l : ℤ_[l]) ^ n else 0) -
                  (if t (n + (m + 1)) then (l : ℤ_[l]) ^ n else 0)) =
                (l : ℤ_[l]) ^ (m + 1) * ∑' n : ℕ,
                ((if s (n + (m + 1)) then (l : ℤ_[l]) ^ n else 0) -
                  (if t (n + (m + 1)) then (l : ℤ_[l]) ^ n else 0)) :=
              (htail_sum.hasSum.mul_left ((l : ℤ_[l]) ^ (m + 1))).tsum_eq
            rw [hmul_eq]
            exact dvd_mul_right _ _
          have hsplit := (hsum_s.sub hsum_t).sum_add_tsum_nat_add (m + 1)
          rw [hdiff] at hsplit
          rw [Finset.sum_range_succ] at hsplit
          have hzero : ∑ k ∈ Finset.range m,
              ((if s k then (l : ℤ_[l]) ^ k else 0) - (if t k then (l : ℤ_[l]) ^ k else 0)) = 0 := by
            apply Finset.sum_eq_zero
            intro k hk
            rw [hlt k (Finset.mem_range.mp hk), sub_self]
          rw [hzero, zero_add] at hsplit
          have hdvd_m : (l : ℤ_[l]) ^ (m + 1) ∣
              ((if s m then (l : ℤ_[l]) ^ m else 0) - (if t m then (l : ℤ_[l]) ^ m else 0)) := by
            have : (if s m then (l : ℤ_[l]) ^ m else 0) - (if t m then (l : ℤ_[l]) ^ m else 0) =
                -(∑' n : ℕ, ((if s (n + (m + 1)) then (l : ℤ_[l]) ^ (n + (m + 1)) else 0) -
                  (if t (n + (m + 1)) then (l : ℤ_[l]) ^ (n + (m + 1)) else 0))) :=
              eq_neg_of_add_eq_zero_left hsplit
            rw [this]
            exact hshift.neg_right
          have hpm : (if s m then (l : ℤ_[l]) ^ m else 0) - (if t m then (l : ℤ_[l]) ^ m else 0) =
              (l : ℤ_[l]) ^ m ∨
              (if s m then (l : ℤ_[l]) ^ m else 0) - (if t m then (l : ℤ_[l]) ^ m else 0) =
              -((l : ℤ_[l]) ^ m) := by
            cases hsm : s m <;> cases htm : t m
            · exfalso; exact hm (hsm.trans htm.symm)
            · right; simp
            · left; simp
            · exfalso; exact hm (hsm.trans htm.symm)
          have hdvd_pow : (l : ℤ_[l]) ^ (m + 1) ∣ (l : ℤ_[l]) ^ m := by
            rcases hpm with h | h <;> rw [h] at hdvd_m
            · exact hdvd_m
            · exact (dvd_neg.mp hdvd_m)
          have hunit_l : (l : ℤ_[l]) ∣ (1 : ℤ_[l]) := by
            rcases hdvd_pow with ⟨q, hq⟩
            refine ⟨q, ?_⟩
            have hne_pow : (l : ℤ_[l]) ^ m ≠ 0 :=
              pow_ne_zero m (Nat.cast_ne_zero.mpr hl.out.ne_zero)
            apply mul_left_cancel₀ hne_pow
            calc
              (l : ℤ_[l]) ^ m * 1 = (l : ℤ_[l]) ^ m := mul_one _
              _ = (l : ℤ_[l]) ^ (m + 1) * q := hq
              _ = (l : ℤ_[l]) ^ m * ((l : ℤ_[l]) * q) := by ring
          have hnorm1 : ‖(l : ℤ_[l])‖ = 1 := PadicInt.isUnit_iff.mp (isUnit_of_dvd_one hunit_l)
          have hnormlt : ‖(l : ℤ_[l])‖ < 1 := by
            rw [PadicInt.norm_p]
            have hl1 : (1 : ℝ) < (l : ℝ) := by exact_mod_cast hl.out.one_lt
            exact inv_lt_one_of_one_lt₀ hl1
          linarith
        have hle := Cardinal.mk_le_of_injective hinj_seq
        have hcont : Cardinal.mk (ℕ → Bool) = Cardinal.continuum := by
          simp [Cardinal.mk_arrow, Cardinal.mk_bool, Cardinal.mk_nat, Cardinal.two_power_aleph0]
        rwa [hcont] at hle
      have hle_aleph : Cardinal.mk ℤ_[l] ≤ Cardinal.aleph0 := Cardinal.mk_le_aleph0_iff.mpr hcZ
      exact (not_lt_of_ge (le_trans hbig hle_aleph)) Cardinal.aleph0_lt_continuum
    exact hunc hcount
  · -- Part 3: multiplication by l on G_a(K) is bijective when char K = p != l
    intro K _ _
    have hne_K : (l : K) ≠ 0 := by
      intro h0
      have hdvd : p ∣ l := (CharP.cast_eq_zero_iff K p l).mp h0
      exact hne ((Nat.prime_dvd_prime_iff_eq hp.out hl.out).mp hdvd).symm
    exact ⟨fun _ _ h => mul_left_cancel₀ hne_K h, fun y => ⟨(l : K)⁻¹ * y, by field_simp⟩⟩
