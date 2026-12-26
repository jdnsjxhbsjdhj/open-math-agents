import OMAReductions.R_Erdos141_erdos_141_variants_infinite_general_case_R2

-- Credit: @PythonProgrammer77

/-- Enlarge a modulus one fresh prime at a time. Each unwanted offset is
assigned a prime divisor. Every allowed offset stays coprime to the modulus. -/
private theorem cover_finite (D R : ℕ) (hD : 0 < D) (good bad : Finset ℕ)
    (hgood : ∀ h ∈ good, (R+h).Coprime D)
    (hdis : Disjoint good bad) :
    ∃ M r : ℕ, 0 < M ∧ D ∣ M ∧ (∀ h ∈ good, (r+h).Coprime M) ∧
      ∀ j ∈ bad, ∃ p : ℕ, p.Prime ∧ p ∣ M ∧ p ∣ r+j := by
  classical
  induction bad using Finset.induction_on with
  | empty => exact ⟨D, R, hD, dvd_rfl, hgood, by simp⟩
  | @insert j bad hj ih =>
    have hjgood : j ∉ good := fun hjg => Finset.disjoint_left.mp hdis hjg (Finset.mem_insert_self _ _)
    obtain ⟨m, s, hm, hDm, hallow, hblock⟩ :=
      ih (hdis.mono_right (Finset.subset_insert j bad))
    obtain ⟨p, hpBig, hp⟩ := Nat.exists_infinite_primes (max (max m j) (good.sup id) + 1)
    have hmp : m < p := by omega
    have hjp : j < p := by omega
    have hco : m.Coprime p := (hp.coprime_iff_not_dvd.mpr
      (fun h => (Nat.le_of_dvd hm h).not_gt hmp)).symm
    obtain ⟨r, hrm, hrp⟩ := Nat.chineseRemainder hco s (p-j)
    have hpj : p ∣ r+j := by
      apply Nat.modEq_zero_iff_dvd.mp
      have hjmod := hrp.add_right j
      rw [Nat.sub_add_cancel hjp.le] at hjmod
      exact hjmod.trans (dvd_refl p).modEq_zero_nat
    refine ⟨m*p, r, Nat.mul_pos hm hp.pos, hDm.trans (dvd_mul_right _ _), ?_, ?_⟩
    · intro h hg
      have hpm : (r+h).Coprime m := by
        change (r+h).gcd m = 1
        rw [(hrm.add_right h).gcd_eq]
        exact hallow h hg
      refine hpm.mul_right (hp.coprime_iff_not_dvd.mpr ?_).symm
      intro hf
      have he := Nat.ModEq.add_left_cancel' r (hf.modEq_zero_nat.trans hpj.modEq_zero_nat.symm)
      have hhp : h < p := by
        have hh : h ≤ good.sup id := Finset.le_sup (f := id) hg
        omega
      exact hjgood (he.eq_of_lt_of_lt hhp hjp ▸ hg)
    · intro t ht
      rcases Finset.mem_insert.mp ht with rfl | ht
      · exact ⟨p, hp, dvd_mul_left _ _, hpj⟩
      · obtain ⟨q, hq, hqm, hqs⟩ := hblock t ht
        exact ⟨q, hq, hqm.trans (dvd_mul_right _ _), ((hrm.add_right t).dvd_iff hqm).mpr hqs⟩

/-- The local residue count generalizes the eleven-term calculation in
@BulletproofXXII's reduction Erdos141.erdos_141.variants.eleven.R2. -/
private theorem admissible (k D M R : ℕ) (small : ∀ q : ℕ, q.Prime → q ≤ k → q ∣ M)
    (hcop : ∀ i < k, (R+i*D).Coprime M) :
    ∀ q : ℕ, q.Prime → ∃ t : ℕ, ∀ i < k, ¬ q ∣ M*t+R+i*D := by
  classical
  intro q hq
  by_cases hqm : q ∣ M
  · refine ⟨0, ?_⟩
    intro i hi hdiv
    have hj : q ∣ R+i*D := by simpa using hdiv
    exact hq.not_dvd_one ((hcop i hi : (R+i*D).gcd M = 1) ▸ Nat.dvd_gcd hj hqm)
  · have hkq : k < q := lt_of_not_ge fun h => hqm (small q hq h)
    let _ : Fact q.Prime := ⟨hq⟩
    have hM : (M : ZMod q) ≠ 0 := fun h => hqm ((ZMod.natCast_eq_zero_iff _ _).1 h)
    let bad : Finset (ZMod q) := (Finset.range k).image fun i =>
      -((R+i*D : ℕ) : ZMod q)/(M : ZMod q)
    have hb : bad.card ≤ k := Finset.card_image_le.trans_eq (Finset.card_range k)
    have hcard : bad.card < (Finset.univ : Finset (ZMod q)).card := by
      simpa only [Finset.card_univ, ZMod.card] using hb.trans_lt hkq
    obtain ⟨w, _, hw⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
    refine ⟨w.val, ?_⟩
    intro i hi hdiv
    have hz := (ZMod.natCast_eq_zero_iff _ _).2 hdiv
    have hzero : (M : ZMod q)*w + ((R+i*D : ℕ) : ZMod q) = 0 := by
      simpa only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val, add_assoc] using hz
    have heq : w = -((R+i*D : ℕ) : ZMod q)/(M : ZMod q) := by
      apply (eq_div_iff hM).2
      linear_combination hzero
    exact hw (Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, heq.symm⟩)

/-- The cover works uniformly in the number of terms and spacing, provided
all primes up to the number of terms divide the spacing. -/
private theorem arithmetic_cover (k D : ℕ) (hD : 0 < D)
    (small : ∀ q : ℕ, q.Prime → q ≤ k → q ∣ D) :
    ∃ M R : ℕ, 0 < M ∧
      (∀ q : ℕ, q.Prime → ∃ t : ℕ, ∀ i < k, ¬ q ∣ M*t+R+i*D) ∧
      ∀ t : ℕ, 2 ≤ t → ∀ i < k-1, ∀ n : ℕ,
        M*t+R+i*D < n → n < M*t+R+(i+1)*D → ¬ n.Prime := by
  classical
  let good := (Finset.range k).image (fun i => i*D)
  let bad := (Finset.Iic ((k-1)*D)).filter (fun j => ¬ D ∣ j)
  have hallow : ∀ h ∈ good, (1+h).Coprime D := by
    intro h hh
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hh
    simp [Nat.Coprime]
  have hdis : Disjoint good bad := by
    refine Finset.disjoint_left.mpr ?_
    intro h hg hb
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hg
    exact (Finset.mem_filter.mp hb).2 (dvd_mul_left _ _)
  obtain ⟨M, R, hM, hDM, hkeep, hblock⟩ := cover_finite D 1 hD good bad hallow hdis
  have hcop (i : ℕ) (hi : i < k) : (R+i*D).Coprime M :=
    hkeep _ (Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, rfl⟩)
  refine ⟨M, R, hM, admissible k D M R (fun q hq h => (small q hq h).trans hDM) hcop, ?_⟩
  intro t ht i hi n hl hr hn
  let j := n - (M*t+R)
  have hjL : i*D < j := by dsimp [j]; omega
  have hjR : j < (i+1)*D := by dsimp [j]; omega
  have hjlim := hjR.le.trans (Nat.mul_le_mul_right D (show i+1 ≤ k-1 by omega))
  have hjnd : ¬ D ∣ j := by
    rintro ⟨v, hv⟩
    rw [hv, mul_comm D v] at hjL hjR
    have := Nat.lt_of_mul_lt_mul_right hjL
    have := Nat.lt_of_mul_lt_mul_right hjR
    omega
  obtain ⟨q, hq, hqm, hqr⟩ := hblock j (Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr hjlim, hjnd⟩)
  have hnform : n = M*t+(R+j) := by dsimp [j]; omega
  have hqn : q ∣ n := hnform ▸ dvd_add (dvd_mul_of_dvd_left hqm t) hqr
  have hqM := Nat.le_of_dvd hM hqm
  have hMt := Nat.mul_le_mul_left M ht
  have hqne : q ≠ n := by omega
  exact (hn.eq_one_or_self_of_dvd q hqn).elim hq.ne_one hqne

theorem OMA.solution : OMA.R_Erdos141_erdos_141_variants_infinite_general_case_R2.H1 := by
  intro k _
  let D := ∏ q ∈ (Finset.Icc 1 k).filter Nat.Prime, q
  have hd : 0 < D := Finset.prod_pos fun q hq => (Finset.mem_filter.mp hq).2.pos
  apply arithmetic_cover k D hd
  intro q hq hle
  exact Finset.dvd_prod_of_mem (f := id)
    (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hq.pos, hle⟩, hq⟩)
