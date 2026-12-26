import OMAReductions.R_WolstenholmePrime_wolstenholme_prime_infinite_R2

/-!
Step `WolstenholmePrime.wolstenholme_prime_infinite.R2.H1`:
for any prime `p > 7` with `p ∣ num(bernoulli' (p - 3))`,
`p^2 ∣ 2 * S_{p-3} - S_{2p-4}` via Faulhaber, von Staudt-Clausen,
and the `a = 2` Voronoi congruence modulo `p^2`.
-/

-- Step WolstenholmePrime.wolstenholme_prime_infinite.R2.H1: hypothesis H1 of reduction WolstenholmePrime.wolstenholme_prime_infinite.R2
-- Credit: @vidyakin
-- H1 := ∀ p : ℕ, p > 7 → p.Prime → (p : ℤ) ∣ (bernoulli' (p - 3)).num →
--     ((p ^ 2 : ℕ) : ℤ) ∣
--       (2 * ∑ k ∈ Finset.Ico 1 p, (k : ℤ) ^ (p - 3) -
--         ∑ k ∈ Finset.Ico 1 p, (k : ℤ) ^ (2 * p - 4))

private lemma cancel_unit_zmod {n : ℕ} {u x y : ZMod n} (hu : IsUnit u) (h : u * x = u * y) :
    x = y := by
  obtain ⟨v, rfl⟩ := hu
  have h1 := congrArg (fun t => ((v⁻¹ : (ZMod n)ˣ) : ZMod n) * t) h
  simpa [← mul_assoc] using h1

private lemma zmod_p_mul_eq_zero_of_cast_eq_zero {p : ℕ} (hp : p.Prime)
    (x : ZMod (p ^ 2))
    (hx : ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p) x = 0) :
    (p : ZMod (p ^ 2)) * x = 0 := by
  have : NeZero (p ^ 2) := ⟨(pow_pos hp.pos 2).ne'⟩
  have hval : (x.val : ZMod p) = 0 := by
    have h1 : ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p) (x.val : ZMod (p ^ 2)) =
        (x.val : ZMod p) := by simp
    rw [ZMod.natCast_zmod_val] at h1
    exact h1.symm.trans hx
  have hdvd : p ∣ x.val := (ZMod.natCast_eq_zero_iff x.val p).mp hval
  have hmul_dvd : p ^ 2 ∣ p * x.val := by
    obtain ⟨k, hk⟩ := hdvd
    exact ⟨k, by rw [hk, pow_two, mul_assoc]⟩
  have h0 : ((p * x.val : ℕ) : ZMod (p ^ 2)) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hmul_dvd
  simpa [Nat.cast_mul, ZMod.natCast_zmod_val] using h0

private lemma cast_eq_zero_of_zmod_p_mul_eq_zero {p : ℕ} (hp : p.Prime)
    (x : ZMod (p ^ 2)) (h : (p : ZMod (p ^ 2)) * x = 0) :
    ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p) x = 0 := by
  have : NeZero (p ^ 2) := ⟨(pow_pos hp.pos 2).ne'⟩
  have h0 : ((p * x.val : ℕ) : ZMod (p ^ 2)) = 0 := by
    simpa [Nat.cast_mul, ZMod.natCast_zmod_val] using h
  have hdvd : p * p ∣ p * x.val := by
    rw [← pow_two]
    exact (ZMod.natCast_eq_zero_iff _ _).mp h0
  have hp_dvd : p ∣ x.val := (Nat.mul_dvd_mul_iff_left hp.pos).mp hdvd
  have hv : (x.val : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff x.val p).mpr hp_dvd
  have h1 : ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p) (x.val : ZMod (p ^ 2)) =
      (x.val : ZMod p) := by simp
  rw [ZMod.natCast_zmod_val] at h1
  exact h1.trans hv

private lemma not_dvd_bernoulli_den_of_lt {p : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (j : ℕ) (hj : j + 1 < p - 1) : ¬ p ∣ (bernoulli j).den := by
  by_cases hj0 : j = 0
  · subst hj0; simp [hp.not_dvd_one]
  by_cases hj1 : j = 1
  · subst hj1
    rw [bernoulli_one, show (-1 / 2 : ℚ) = -((1 : ℚ) / (2 : ℕ)) by norm_num,
        Rat.den_neg_eq_den, show ((1 : ℚ) / (2 : ℕ)).den = 2 by simp]
    intro hdvd
    have := Nat.le_of_dvd (by decide) hdvd
    omega
  rcases Nat.even_or_odd j with ⟨r, hr⟩ | hodd
  · have hj_eq : j = 2 * r := by omega
    rw [hj_eq]
    obtain ⟨z, hz⟩ := Bernoulli.vonStaudt_clausen r
    have hBeq : bernoulli (2 * r) =
        (z : ℚ) - ∑ q ∈ Finset.range (2 * r + 2) with q.Prime ∧ (q - 1) ∣ 2 * r,
          (1 : ℚ) / q := eq_sub_of_add_eq hz.symm
    rw [hBeq, Rat.intCast_sub_den]
    set S := (Finset.range (2 * r + 2)).filter (fun q => q.Prime ∧ (q - 1) ∣ 2 * r)
    set Q : ℕ := ∏ q ∈ S, q
    have hcop_Q : Q.Coprime p := Nat.Coprime.prod_left fun q hq => by
      simp only [S, Finset.mem_filter, Finset.mem_range] at hq
      exact (Nat.coprime_primes hq.2.1 hp).mpr (by omega)
    set x : ℚ := ∑ q ∈ S, (1 : ℚ) / q
    have hmul_int : x * (Q : ℚ) = ((∑ q ∈ S, Q / q : ℕ) : ℚ) := by
      dsimp only [x]
      rw [Finset.sum_mul, Nat.cast_sum]
      refine Finset.sum_congr rfl fun q hq => ?_
      have hdvd : q ∣ Q := Finset.dvd_prod_of_mem _ hq
      have hq_ne : (q : ℚ) ≠ 0 := by
        have := (Finset.mem_filter.mp hq).2.1.ne_zero
        exact_mod_cast this
      have hQ : (Q : ℚ) = ((Q / q : ℕ) : ℚ) * (q : ℚ) := by
        exact_mod_cast (Nat.div_mul_cancel hdvd).symm
      rw [hQ]
      field_simp [hq_ne]
    have hdvdQ : x.den ∣ Q := by
      have hx := Rat.mul_den_eq_num x
      have heq : x.num * (Q : ℤ) = ((∑ q ∈ S, Q / q : ℕ) : ℤ) * (x.den : ℤ) := by
        have hq : (x.num : ℚ) * (Q : ℚ) = ((∑ q ∈ S, Q / q : ℕ) : ℚ) * (x.den : ℚ) := by
          calc (x.num : ℚ) * (Q : ℚ) = (x * (x.den : ℚ)) * (Q : ℚ) := by rw [hx]
            _ = (x * (Q : ℚ)) * (x.den : ℚ) := by ring
            _ = ((∑ q ∈ S, Q / q : ℕ) : ℚ) * (x.den : ℚ) := by rw [hmul_int]
        have hq' : ((x.num * (Q : ℤ) : ℤ) : ℚ) =
            ((((∑ q ∈ S, Q / q : ℕ) : ℤ) * (x.den : ℤ) : ℤ) : ℚ) := by
          rw [Int.cast_mul, Int.cast_natCast, Int.cast_mul, Int.cast_natCast, Int.cast_natCast]
          exact hq
        exact Int.cast_injective hq'
      have hd : (x.den : ℤ) ∣ x.num * (Q : ℤ) := ⟨(∑ q ∈ S, Q / q : ℕ), by linarith⟩
      have hd' : x.den ∣ x.num.natAbs * Q := by
        have := Int.natAbs_dvd_natAbs.mpr hd
        simpa [Int.natAbs_mul] using this
      exact x.reduced.symm.dvd_of_dvd_mul_left hd'
    exact hp.coprime_iff_not_dvd.mp (Nat.Coprime.of_dvd_left hdvdQ hcop_Q).symm
  · rw [bernoulli_eq_zero_of_odd hodd (by omega)]
    simp [hp.not_dvd_one]

private lemma p2_dvd_sum_pow_sub_three {p : ℕ} (hp7 : p > 7) (hp : p.Prime)
    (hnum : (p : ℤ) ∣ (bernoulli' (p - 3)).num) :
    ((p ^ 2 : ℕ) : ℤ) ∣ ∑ k ∈ Finset.Ico 1 p, (k : ℤ) ^ (p - 3) := by
  set m : ℕ := p - 3
  have hm_ne1 : m ≠ 1 := by omega
  have hm_ne0 : m ≠ 0 := by omega
  have hB_eq : bernoulli m = bernoulli' m := bernoulli_eq_bernoulli'_of_ne_one hm_ne1
  have hnum' : (p : ℤ) ∣ (bernoulli m).num := by rwa [hB_eq]
  have hIco_eq : (∑ k ∈ Finset.Ico 1 p, (k : ℚ) ^ m) = ∑ k ∈ Finset.range p, (k : ℚ) ^ m := by
    have hsub : Finset.Ico 1 p ⊆ Finset.range p := by
      intro k hk; simp only [Finset.mem_Ico, Finset.mem_range] at hk ⊢; omega
    refine Finset.sum_subset hsub fun k hk hnot => ?_
    simp only [Finset.mem_range, Finset.mem_Ico] at hk hnot
    have hk0 : k = 0 := by omega
    simp [hk0, zero_pow hm_ne0]
  have hfaul := sum_range_pow p m
  have hmul_m : ((m + 1 : ℕ) : ℚ) * (∑ k ∈ Finset.Ico 1 p, (k : ℚ) ^ m) =
      ∑ i ∈ Finset.range (m + 1),
        bernoulli i * ((m + 1).choose i : ℚ) * (p : ℚ) ^ (m + 1 - i) := by
    have hne : ((m + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    rw [hIco_eq, hfaul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    push_cast at hne ⊢
    field_simp [hne]
  set D : ℕ := ∏ i ∈ Finset.range (m + 1), (bernoulli i).den
  have hD_cop : Nat.Coprime D p :=
    Nat.Coprime.prod_left fun i hi => by
      have hi_lt : i + 1 < p - 1 := by
        rw [Finset.mem_range] at hi; omega
      exact (hp.coprime_iff_not_dvd.mpr
        (not_dvd_bernoulli_den_of_lt hp (by omega) i hi_lt)).symm
  have hD_mul_B : ∀ i ∈ Finset.range (m + 1),
      (D : ℚ) * bernoulli i = ((((D / (bernoulli i).den : ℕ) : ℤ) * (bernoulli i).num : ℤ) : ℚ) := by
    intro i hi
    have hdvd_i : (bernoulli i).den ∣ D := Finset.dvd_prod_of_mem _ hi
    have hmul_eq : (D : ℚ) = ((D / (bernoulli i).den : ℕ) : ℚ) * ((bernoulli i).den : ℚ) := by
      exact_mod_cast (Nat.div_mul_cancel hdvd_i).symm
    calc (D : ℚ) * bernoulli i
        = ((D / (bernoulli i).den : ℕ) : ℚ) * (bernoulli i * ((bernoulli i).den : ℚ)) := by
          rw [hmul_eq]; ring
      _ = ((D / (bernoulli i).den : ℕ) : ℚ) * ((bernoulli i).num : ℚ) := by
          rw [Rat.mul_den_eq_num]
      _ = ((((D / (bernoulli i).den : ℕ) : ℤ) * (bernoulli i).num : ℤ) : ℚ) := by
          rw [Int.cast_mul, Int.cast_natCast]
  have hmul_D : ((m + 1 : ℕ) : ℚ) * (D : ℚ) * (∑ k ∈ Finset.Ico 1 p, (k : ℚ) ^ m) =
      ∑ i ∈ Finset.range (m + 1),
        ((((D / (bernoulli i).den : ℕ) : ℤ) * (bernoulli i).num *
          ((m + 1).choose i : ℤ) * (p : ℤ) ^ (m + 1 - i) : ℤ) : ℚ) := by
    calc ((m + 1 : ℕ) : ℚ) * (D : ℚ) * (∑ k ∈ Finset.Ico 1 p, (k : ℚ) ^ m)
        = (D : ℚ) * (((m + 1 : ℕ) : ℚ) * (∑ k ∈ Finset.Ico 1 p, (k : ℚ) ^ m)) := by ring
      _ = ∑ i ∈ Finset.range (m + 1),
            ((D : ℚ) * bernoulli i) * ((m + 1).choose i : ℚ) * (p : ℚ) ^ (m + 1 - i) := by
          rw [hmul_m, Finset.mul_sum]
          refine Finset.sum_congr rfl fun _ _ => by ring
      _ = _ := by
          refine Finset.sum_congr rfl fun i hi => ?_
          rw [hD_mul_B i hi]
          push_cast
          ring
  have hint : ((m + 1 : ℕ) : ℤ) * (D : ℤ) * (∑ k ∈ Finset.Ico 1 p, (k : ℤ) ^ m) =
      ∑ i ∈ Finset.range (m + 1),
        ((D / (bernoulli i).den : ℕ) : ℤ) * (bernoulli i).num *
          ((m + 1).choose i : ℤ) * (p : ℤ) ^ (m + 1 - i) := by
    apply Rat.intCast_inj.mp
    simpa [Int.cast_mul, Int.cast_sum, Int.cast_pow, Int.cast_natCast] using hmul_D
  have hprod_dvd : ((p ^ 2 : ℕ) : ℤ) ∣
      (((m + 1) * D : ℕ) : ℤ) * (∑ k ∈ Finset.Ico 1 p, (k : ℤ) ^ m) := by
    have heq : (((m + 1) * D : ℕ) : ℤ) * (∑ k ∈ Finset.Ico 1 p, (k : ℤ) ^ m) =
        ((m + 1 : ℕ) : ℤ) * (D : ℤ) * (∑ k ∈ Finset.Ico 1 p, (k : ℤ) ^ m) := by
      push_cast; ring
    rw [heq, hint]
    refine Finset.dvd_sum fun i hi => ?_
    rw [Finset.mem_range] at hi
    by_cases him : i = m
    · rw [him]
      obtain ⟨c, hc⟩ := hnum'
      rw [hc, show m + 1 - m = 1 by omega, pow_one]
      refine ⟨((D / (bernoulli m).den : ℕ) : ℤ) * c * ((m + 1).choose m : ℤ), ?_⟩
      push_cast; ring
    · have hpd : ((p ^ 2 : ℕ) : ℤ) ∣ (p : ℤ) ^ (m + 1 - i) := by
        rw [Nat.cast_pow]
        exact pow_dvd_pow (p : ℤ) (by omega)
      exact dvd_mul_of_dvd_right hpd _
  have hm_cop : Nat.Coprime (m + 1) p :=
    (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))).symm
  have hcop_n : Nat.Coprime ((m + 1) * D) (p ^ 2) := (hm_cop.mul_left hD_cop).pow_right 2
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  have h0 : (((m + 1) * D : ℕ) : ZMod (p ^ 2)) *
      ((∑ k ∈ Finset.Ico 1 p, (k : ℤ) ^ m : ℤ) : ZMod (p ^ 2)) = 0 := by
    have h := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hprod_dvd
    simpa [Int.cast_mul, Int.cast_natCast] using h
  have hu : IsUnit ((((m + 1) * D : ℕ) : ZMod (p ^ 2))) :=
    (ZMod.isUnit_iff_coprime _ _).mpr hcop_n
  exact cancel_unit_zmod hu (by simpa using h0)

private lemma sub_mul_pow_of_sq_zero {R : Type*} [CommRing R] {π : R} (hπ : π ^ 2 = 0)
    (a b : R) (n : ℕ) :
    (a - π * b) ^ n = a ^ n - (n : R) * π * b * a ^ (n - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    cases n with
    | zero => simp
    | succ m =>
      rw [pow_succ, ih, show m + 1 + 1 - 1 = m + 1 by omega, show m + 1 - 1 = m by omega]
      calc (a ^ (m + 1) - ((m + 1 : ℕ) : R) * π * b * a ^ m) * (a - π * b)
          = a ^ (m + 2) - ((m + 1 + 1 : ℕ) : R) * π * b * a ^ (m + 1) +
            ((m + 1 : ℕ) : R) * π ^ 2 * (b ^ 2 * a ^ m) := by push_cast; ring
        _ = a ^ (m + 2) - ((m + 1 + 1 : ℕ) : R) * π * b * a ^ (m + 1) := by
            rw [hπ]; ring

private lemma voronoi_two_mod_p2 {p : ℕ} (hp : p.Prime) (hp2 : 2 < p) (n : ℕ) :
    ((2 : ZMod (p ^ 2)) ^ n - 1) * (∑ k ∈ Finset.Ico 1 p, (k : ZMod (p ^ 2)) ^ n) =
      (n : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) * (2 : ZMod (p ^ 2)) ^ (n - 1) *
        (∑ k ∈ Finset.Ico ((p + 1) / 2) p, (k : ZMod (p ^ 2)) ^ (n - 1)) := by
  have hodd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with rfl | h
    · omega
    · exact h
  let r : ℕ → ℕ := fun k => (2 * k) % p
  let q : ℕ → ℕ := fun k => (2 * k) / p
  have hr_mem : ∀ k ∈ Finset.Ico 1 p, r k ∈ Finset.Ico 1 p := by
    intro k hk
    rw [Finset.mem_Ico] at hk ⊢
    refine ⟨?_, Nat.mod_lt _ hp.pos⟩
    by_contra h0
    have hmod0 : (2 * k) % p = 0 := by
      dsimp only [r] at h0
      omega
    have hdvd : p ∣ 2 * k := Nat.dvd_of_mod_eq_zero hmod0
    rcases hp.dvd_mul.mp hdvd with h2 | hk_dvd
    · have := Nat.le_of_dvd (by decide) h2; omega
    · exact Nat.not_dvd_of_pos_of_lt hk.1 hk.2 hk_dvd
  have hsum_bij : ∑ k ∈ Finset.Ico 1 p, (r k : ZMod (p ^ 2)) ^ n =
      ∑ k ∈ Finset.Ico 1 p, (k : ZMod (p ^ 2)) ^ n := by
    refine Finset.sum_bij (fun k _ => r k) hr_mem ?_ ?_ (fun _ _ => rfl)
    · intro k₁ hk₁ k₂ hk₂ heq
      rw [Finset.mem_Ico] at hk₁ hk₂
      have hm : (2 * k₁) % p = (2 * k₂) % p := heq
      have hmod : 2 * k₁ ≡ 2 * k₂ [MOD p] := hm
      have hcop : Nat.Coprime p 2 :=
        hp.coprime_iff_not_dvd.mpr fun hdvd => by
          have := Nat.le_of_dvd (by decide) hdvd; omega
      have hmod_k : k₁ ≡ k₂ [MOD p] := Nat.ModEq.cancel_left_of_coprime hcop hmod
      simpa [Nat.ModEq, Nat.mod_eq_of_lt hk₁.2, Nat.mod_eq_of_lt hk₂.2] using hmod_k
    · intro j hj
      rw [Finset.mem_Ico] at hj
      let k := ((p + 1) / 2 * j) % p
      have hk_eq : r k = j := by
        have h2half : 2 * ((p + 1) / 2) = p + 1 := by omega
        calc (2 * (((p + 1) / 2 * j) % p)) % p
            = (2 * ((p + 1) / 2 * j)) % p := by
              rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
          _ = ((p + 1) * j) % p := by rw [← mul_assoc, h2half]
          _ = (j + p * j) % p := by rw [add_mul, one_mul, add_comm]
          _ = j % p := Nat.add_mul_mod_self_left j p j
          _ = j := Nat.mod_eq_of_lt hj.2
      have hk_pos : 1 ≤ k := by
        by_contra h0
        have hk0 : k = 0 := by omega
        rw [hk0] at hk_eq
        simp [r] at hk_eq
        omega
      exact ⟨k, Finset.mem_Ico.mpr ⟨hk_pos, Nat.mod_lt _ hp.pos⟩, hk_eq⟩
  have hp2_zero : (p : ZMod (p ^ 2)) ^ 2 = 0 := by
    rw [← Nat.cast_pow, ZMod.natCast_self]
  have hr_cast : ∀ k, (r k : ZMod (p ^ 2)) =
      2 * (k : ZMod (p ^ 2)) - (p : ZMod (p ^ 2)) * (q k : ZMod (p ^ 2)) := by
    intro k
    have hdiv : p * q k + r k = 2 * k := Nat.div_add_mod (2 * k) p
    have hcast := congrArg (fun m : ℕ => (m : ZMod (p ^ 2))) hdiv
    push_cast at hcast
    linear_combination hcast
  have hexp : ∑ k ∈ Finset.Ico 1 p, (r k : ZMod (p ^ 2)) ^ n =
      (2 : ZMod (p ^ 2)) ^ n * (∑ k ∈ Finset.Ico 1 p, (k : ZMod (p ^ 2)) ^ n) -
        (n : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) * (2 : ZMod (p ^ 2)) ^ (n - 1) *
          (∑ k ∈ Finset.Ico 1 p, (q k : ZMod (p ^ 2)) * (k : ZMod (p ^ 2)) ^ (n - 1)) := by
    calc ∑ k ∈ Finset.Ico 1 p, (r k : ZMod (p ^ 2)) ^ n
        = ∑ k ∈ Finset.Ico 1 p,
            ((2 : ZMod (p ^ 2)) ^ n * (k : ZMod (p ^ 2)) ^ n -
              (n : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) * (2 : ZMod (p ^ 2)) ^ (n - 1) *
                ((q k : ZMod (p ^ 2)) * (k : ZMod (p ^ 2)) ^ (n - 1))) := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [hr_cast k, sub_mul_pow_of_sq_zero hp2_zero, mul_pow, mul_pow]
            ring
      _ = _ := by
            rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hsum_q : ∑ k ∈ Finset.Ico 1 p, (q k : ZMod (p ^ 2)) * (k : ZMod (p ^ 2)) ^ (n - 1) =
      ∑ k ∈ Finset.Ico ((p + 1) / 2) p, (k : ZMod (p ^ 2)) ^ (n - 1) := by
    have hlo : 1 ≤ (p + 1) / 2 := by omega
    have hsub := Finset.sum_subset
      (s₁ := Finset.Ico ((p + 1) / 2) p)
      (s₂ := Finset.Ico 1 p)
      (f := fun k => (q k : ZMod (p ^ 2)) * (k : ZMod (p ^ 2)) ^ (n - 1))
      (Finset.Ico_subset_Ico hlo (le_refl p)) fun k hk hnot => by
        rw [Finset.mem_Ico] at hk hnot
        have hq0 : (2 * k) / p = 0 := Nat.div_eq_of_lt (by omega)
        simp [q, hq0]
    rw [← hsub]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_Ico] at hk
    have hq1 : (2 * k) / p = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
    simp [q, hq1]
  rw [hsum_bij, hsum_q] at hexp
  linear_combination -hexp

theorem OMA.solution : OMA.R_WolstenholmePrime_wolstenholme_prime_infinite_R2.H1 := by
  intro p hp7 hp hnum
  have : Fact p.Prime := ⟨hp⟩
  have hS1_dvd := p2_dvd_sum_pow_sub_three hp7 hp hnum
  have hS1_zero : ∑ k ∈ Finset.Ico 1 p, (k : ZMod (p ^ 2)) ^ (p - 3) = 0 := by
    have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hS1_dvd
    simpa [Int.cast_sum, Int.cast_pow, Int.cast_natCast] using h0
  have hV1 := voronoi_two_mod_p2 hp (by omega) (p - 3)
  rw [hS1_zero, mul_zero, show p - 3 - 1 = p - 4 by omega] at hV1
  have hcop_pm3 : Nat.Coprime (p - 3) (p ^ 2) :=
    ((hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))).symm).pow_right 2
  have hcop_2 : Nat.Coprime 2 (p ^ 2) :=
    ((hp.coprime_iff_not_dvd.mpr fun hdvd => by
      have := Nat.le_of_dvd (by decide) hdvd; omega).symm).pow_right 2
  have hu_factor : IsUnit (((p - 3 : ℕ) : ZMod (p ^ 2)) * (2 : ZMod (p ^ 2)) ^ (p - 4)) :=
    ((ZMod.isUnit_iff_coprime _ _).mpr hcop_pm3).mul
      (((ZMod.isUnit_iff_coprime _ _).mpr hcop_2).pow (p - 4))
  have hp_T1 : (p : ZMod (p ^ 2)) *
      (∑ k ∈ Finset.Ico ((p + 1) / 2) p, (k : ZMod (p ^ 2)) ^ (p - 4)) = 0 := by
    apply cancel_unit_zmod hu_factor
    rw [mul_zero]
    linear_combination -hV1
  have hT1_mod_p : ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p)
      (∑ k ∈ Finset.Ico ((p + 1) / 2) p, (k : ZMod (p ^ 2)) ^ (p - 4)) = 0 :=
    cast_eq_zero_of_zmod_p_mul_eq_zero hp _ hp_T1
  have hT2_mod_p : ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p)
      (∑ k ∈ Finset.Ico ((p + 1) / 2) p, (k : ZMod (p ^ 2)) ^ (2 * p - 5)) = 0 := by
    rw [← hT1_mod_p, map_sum, map_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_Ico] at hk
    have hne : (k : ZMod p) ≠ 0 := by
      intro h0
      exact Nat.not_dvd_of_pos_of_lt (by omega) hk.2 ((ZMod.natCast_eq_zero_iff k p).mp h0)
    have hflt : (k : ZMod p) ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hne
    rw [map_pow, map_pow, map_natCast,
        show 2 * p - 5 = (p - 4) + (p - 1) by omega, pow_add, hflt, mul_one]
  have hp_T2 : (p : ZMod (p ^ 2)) *
      (∑ k ∈ Finset.Ico ((p + 1) / 2) p, (k : ZMod (p ^ 2)) ^ (2 * p - 5)) = 0 :=
    zmod_p_mul_eq_zero_of_cast_eq_zero hp _ hT2_mod_p
  have hV2 := voronoi_two_mod_p2 hp (by omega) (2 * p - 4)
  rw [show 2 * p - 4 - 1 = 2 * p - 5 by omega] at hV2
  have hV2_zero : ((2 : ZMod (p ^ 2)) ^ (2 * p - 4) - 1) *
      (∑ k ∈ Finset.Ico 1 p, (k : ZMod (p ^ 2)) ^ (2 * p - 4)) = 0 := by
    rw [hV2]
    linear_combination ((2 * p - 4 : ℕ) : ZMod (p ^ 2)) * (2 : ZMod (p ^ 2)) ^ (2 * p - 5) * hp_T2
  have hndvd_2pow : ¬ p ∣ 2 ^ (2 * p - 4) - 1 := by
    intro hdvd
    have h1 : 1 ≤ 2 ^ (2 * p - 4) := Nat.one_le_pow _ _ (by decide)
    have hmod : (2 : ZMod p) ^ (2 * p - 4) = 1 := by
      have h0 : ((2 ^ (2 * p - 4) - 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
      rw [Nat.cast_sub h1, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, sub_eq_zero] at h0
      exact h0
    have h2ne : (2 : ZMod p) ≠ 0 := by
      intro h0
      have := Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 p).mp h0)
      omega
    have hflt2 : (2 : ZMod p) ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one h2ne
    have h4eq1 : (4 : ZMod p) = 1 := by
      calc (4 : ZMod p)
          = (2 : ZMod p) ^ 2 * 1 := by norm_num
        _ = (2 : ZMod p) ^ 2 * (2 : ZMod p) ^ (2 * p - 4) := by rw [hmod]
        _ = (2 : ZMod p) ^ (2 * p - 2) := by rw [← pow_add, show 2 + (2 * p - 4) = 2 * p - 2 by omega]
        _ = ((2 : ZMod p) ^ (p - 1)) ^ 2 := by rw [← pow_mul, show (p - 1) * 2 = 2 * p - 2 by omega]
        _ = 1 := by rw [hflt2, one_pow]
    have h3zero : (3 : ZMod p) = 0 := by linear_combination h4eq1
    have h3dvd : p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).mp h3zero
    have := Nat.le_of_dvd (by decide) h3dvd
    omega
  have hcop_2pow : Nat.Coprime (2 ^ (2 * p - 4) - 1) (p ^ 2) :=
    ((hp.coprime_iff_not_dvd.mpr hndvd_2pow).symm).pow_right 2
  have hu_2pow : IsUnit ((2 : ZMod (p ^ 2)) ^ (2 * p - 4) - 1) := by
    have h1 : 1 ≤ 2 ^ (2 * p - 4) := Nat.one_le_pow _ _ (by decide)
    have hcast : ((2 ^ (2 * p - 4) - 1 : ℕ) : ZMod (p ^ 2)) =
        (2 : ZMod (p ^ 2)) ^ (2 * p - 4) - 1 := by
      rw [Nat.cast_sub h1, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
    rw [← hcast]
    exact (ZMod.isUnit_iff_coprime _ _).mpr hcop_2pow
  have hS2_zero : ∑ k ∈ Finset.Ico 1 p, (k : ZMod (p ^ 2)) ^ (2 * p - 4) = 0 :=
    cancel_unit_zmod hu_2pow (by simpa using hV2_zero)
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rw [hS1_zero, hS2_zero]
  ring
