import OMAStatements.S_mo_143976

namespace OMA.S_mo_143976

section Proof

open scoped Classical

/-! ### Section 1: Projective Coordinates, Homogeneous Binary Forms, and `homogOrd` -/

lemma mk_rep_eq_smul {n : ℕ} (v : Fin (n + 1) → ℂ) (hv : v ≠ 0) :
    ∃ a : ℂˣ, (Projectivization.mk ℂ v hv).rep = (a : ℂ) • v := by
  have h := Projectivization.mk_rep (Projectivization.mk ℂ v hv)
  rw [Projectivization.mk_eq_mk_iff] at h
  rcases h with ⟨a, ha⟩
  exact ⟨a, ha.symm⟩

lemma inChart_mk {n : ℕ} (i : Fin (n + 1)) (v : Fin (n + 1) → ℂ) (hv : v ≠ 0) :
    InChart i (Projectivization.mk ℂ v hv) ↔ v i ≠ 0 := by
  rcases mk_rep_eq_smul v hv with ⟨a, ha⟩
  simp [InChart, ha, a.ne_zero]

lemma chartCoord_mk {n : ℕ} (i : Fin (n + 1)) (v : Fin (n + 1) → ℂ) (hv : v ≠ 0)
    (k : Fin (n + 1)) :
    chartCoord i (Projectivization.mk ℂ v hv) k = v k / v i := by
  rcases mk_rep_eq_smul v hv with ⟨a, ha⟩
  simp only [chartCoord, ha, Pi.smul_apply, smul_eq_mul]
  exact mul_div_mul_left (v k) (v i) a.ne_zero

lemma weight_one_eq_sum {σ : Type*} [Fintype σ] (s : σ →₀ ℕ) :
    (Finsupp.weight (1 : σ → ℕ)) s = ∑ i : σ, s i := by
  simp [Finsupp.weight_apply, Finsupp.sum_fintype]

lemma eval_smul_homog {σ : Type*} [Fintype σ] {d : ℕ} {f : MvPolynomial σ ℂ}
    (hf : f.IsHomogeneous d) (c : ℂ) (v : σ → ℂ) :
    MvPolynomial.eval (c • v) f = c ^ d * MvPolynomial.eval v f := by
  rw [MvPolynomial.eval_eq', MvPolynomial.eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hsd : ∑ i : σ, s i = d := by
    rw [← weight_one_eq_sum]
    exact hf (MvPolynomial.mem_support_iff.mp hs)
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, hsd]
  ring

lemma homog_zero_eq_C {σ : Type*} [Fintype σ] {f : MvPolynomial σ ℂ} (hf : f.IsHomogeneous 0) :
    f = MvPolynomial.C (f.coeff 0) := by
  ext s
  by_cases hs : s = 0
  · subst hs; simp
  · rw [MvPolynomial.coeff_C, if_neg (Ne.symm hs)]
    by_contra hne
    have h0 : ∑ i : σ, s i = 0 := by
      rw [← weight_one_eq_sum]
      exact hf hne
    apply hs
    ext i
    have hle : s i ≤ ∑ x : σ, s x :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    change s i = 0
    omega

lemma fin2_finsupp_eq (s : Fin 2 →₀ ℕ) :
    s = Finsupp.single 0 (s 0) + Finsupp.single 1 (s 1) := by
  ext i
  fin_cases i <;> simp

lemma fin2_weight_one (s : Fin 2 →₀ ℕ) :
    (Finsupp.weight (1 : Fin 2 → ℕ)) s = s 0 + s 1 := by
  rw [weight_one_eq_sum, Fin.sum_univ_two]

lemma aff0_eval (f : MvPolynomial (Fin 2) ℂ) (t : ℂ) :
    (aff0 f).eval t = MvPolynomial.eval ![1, t] f := by
  unfold aff0
  induction f using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, Polynomial.eval_mul, hp, MvPolynomial.aeval_X, MvPolynomial.eval_X]
    fin_cases i <;> simp

lemma aff1_eval (f : MvPolynomial (Fin 2) ℂ) (s : ℂ) :
    (aff1 f).eval s = MvPolynomial.eval ![s, 1] f := by
  unfold aff1
  induction f using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, Polynomial.eval_mul, hp, MvPolynomial.aeval_X, MvPolynomial.eval_X]
    fin_cases i <;> simp

lemma aff0_mul (f g : MvPolynomial (Fin 2) ℂ) : aff0 (f * g) = aff0 f * aff0 g :=
  map_mul _ f g

lemma aff1_mul (f g : MvPolynomial (Fin 2) ℂ) : aff1 (f * g) = aff1 f * aff1 g :=
  map_mul _ f g

lemma aff0_coeff_of_homog {e : ℕ} {f : MvPolynomial (Fin 2) ℂ}
    (hf : f.IsHomogeneous e) (k : ℕ) :
    (aff0 f).coeff k =
      if k ≤ e then f.coeff (Finsupp.single 0 (e - k) + Finsupp.single 1 k) else 0 := by
  have hexp : aff0 f = ∑ s ∈ f.support,
      Polynomial.C (f.coeff s) * Polynomial.X ^ (s 1) := by
    unfold aff0
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Fin.prod_univ_two]
    simp [Polynomial.algebraMap_eq]
  rw [hexp, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  by_cases hke : k ≤ e
  · rw [if_pos hke]
    set s₀ : Fin 2 →₀ ℕ := Finsupp.single 0 (e - k) + Finsupp.single 1 k
    by_cases hs₀ : s₀ ∈ f.support
    · rw [Finset.sum_eq_single s₀]
      · simp [s₀]
      · intro s hs hne
        have hsum : s 0 + s 1 = e := by
          rw [← fin2_weight_one]; exact hf (MvPolynomial.mem_support_iff.mp hs)
        have h1 : k ≠ s 1 := by
          intro hk
          apply hne
          rw [fin2_finsupp_eq s, ← hk]
          have h0 : s 0 = e - k := by omega
          rw [h0]
        simp [h1]
      · intro h; exact absurd hs₀ h
    · have hc0 : f.coeff s₀ = 0 := MvPolynomial.notMem_support_iff.mp hs₀
      rw [hc0]
      refine Finset.sum_eq_zero fun s hs => ?_
      have hsum : s 0 + s 1 = e := by
        rw [← fin2_weight_one]; exact hf (MvPolynomial.mem_support_iff.mp hs)
      have h1 : k ≠ s 1 := by
        intro hk
        apply hs₀
        have heq : s = s₀ := by
          rw [fin2_finsupp_eq s, ← hk]
          have h0 : s 0 = e - k := by omega
          rw [h0]
        rwa [← heq]
      simp [h1]
  · rw [if_neg hke]
    refine Finset.sum_eq_zero fun s hs => ?_
    have hsum : s 0 + s 1 = e := by
      rw [← fin2_weight_one]; exact hf (MvPolynomial.mem_support_iff.mp hs)
    have h1 : k ≠ s 1 := by omega
    simp [h1]

lemma aff1_coeff_of_homog {e : ℕ} {f : MvPolynomial (Fin 2) ℂ}
    (hf : f.IsHomogeneous e) (j : ℕ) :
    (aff1 f).coeff j = if j ≤ e then (aff0 f).coeff (e - j) else 0 := by
  have hexp : aff1 f = ∑ s ∈ f.support,
      Polynomial.C (f.coeff s) * Polynomial.X ^ (s 0) := by
    unfold aff1
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Fin.prod_univ_two]
    simp [Polynomial.algebraMap_eq]
  rw [hexp, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  by_cases hje : j ≤ e
  · rw [if_pos hje, aff0_coeff_of_homog hf (e - j), if_pos (Nat.sub_le e j)]
    have hsub : e - (e - j) = j := Nat.sub_sub_self hje
    rw [hsub]
    set s₀ : Fin 2 →₀ ℕ := Finsupp.single 0 j + Finsupp.single 1 (e - j)
    by_cases hs₀ : s₀ ∈ f.support
    · rw [Finset.sum_eq_single s₀]
      · simp [s₀]
      · intro s hs hne
        have hsum : s 0 + s 1 = e := by
          rw [← fin2_weight_one]; exact hf (MvPolynomial.mem_support_iff.mp hs)
        have h0 : j ≠ s 0 := by
          intro hj
          apply hne
          rw [fin2_finsupp_eq s, ← hj]
          have h1 : s 1 = e - j := by omega
          rw [h1]
        simp [h0]
      · intro h; exact absurd hs₀ h
    · have hc0 : f.coeff s₀ = 0 := MvPolynomial.notMem_support_iff.mp hs₀
      rw [hc0]
      refine Finset.sum_eq_zero fun s hs => ?_
      have hsum : s 0 + s 1 = e := by
        rw [← fin2_weight_one]; exact hf (MvPolynomial.mem_support_iff.mp hs)
      have h0 : j ≠ s 0 := by
        intro hj
        apply hs₀
        have heq : s = s₀ := by
          rw [fin2_finsupp_eq s, ← hj]
          have h1 : s 1 = e - j := by omega
          rw [h1]
        rwa [← heq]
      simp [h0]
  · rw [if_neg hje]
    refine Finset.sum_eq_zero fun s hs => ?_
    have hsum : s 0 + s 1 = e := by
      rw [← fin2_weight_one]; exact hf (MvPolynomial.mem_support_iff.mp hs)
    have h0 : j ≠ s 0 := by omega
    simp [h0]

lemma aff0_natDegree_le {e : ℕ} {f : MvPolynomial (Fin 2) ℂ} (hf : f.IsHomogeneous e) :
    (aff0 f).natDegree ≤ e := by
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_
  rw [aff0_coeff_of_homog hf k, if_neg (by omega)]

lemma aff0_eq_zero_iff {e : ℕ} {f : MvPolynomial (Fin 2) ℂ} (hf : f.IsHomogeneous e) :
    aff0 f = 0 ↔ f = 0 := by
  constructor
  · intro h0
    ext s
    rw [MvPolynomial.coeff_zero]
    by_cases hsum : s 0 + s 1 = e
    · have h1 : s 1 ≤ e := by omega
      have h2 : s 0 = e - s 1 := by omega
      have hc := congrArg (fun p : Polynomial ℂ => p.coeff (s 1)) h0
      rw [aff0_coeff_of_homog hf (s 1), if_pos h1, Polynomial.coeff_zero] at hc
      rw [fin2_finsupp_eq s, h2]
      exact hc
    · by_contra hne
      apply hsum
      rw [← fin2_weight_one]
      exact hf hne
  · intro h0; subst h0; simp [aff0]

lemma aff1_eq_zero_iff {e : ℕ} {f : MvPolynomial (Fin 2) ℂ} (hf : f.IsHomogeneous e) :
    aff1 f = 0 ↔ f = 0 := by
  constructor
  · intro h1
    rw [← aff0_eq_zero_iff hf]
    ext k
    rw [Polynomial.coeff_zero]
    by_cases hke : k ≤ e
    · have hc := congrArg (fun p : Polynomial ℂ => p.coeff (e - k)) h1
      rw [aff1_coeff_of_homog hf (e - k), if_pos (Nat.sub_le e k),
        Nat.sub_sub_self hke, Polynomial.coeff_zero] at hc
      exact hc
    · rw [aff0_coeff_of_homog hf k, if_neg hke]
  · intro h0; subst h0; simp [aff1]

lemma aff1_rootMultiplicity_zero {e : ℕ} {f : MvPolynomial (Fin 2) ℂ}
    (hf : f.IsHomogeneous e) (hne : f ≠ 0) :
    (aff1 f).rootMultiplicity 0 = e - (aff0 f).natDegree := by
  have ha0 : aff0 f ≠ 0 := (aff0_eq_zero_iff hf).not.mpr hne
  have ha1 : aff1 f ≠ 0 := (aff1_eq_zero_iff hf).not.mpr hne
  have hdeg : (aff0 f).natDegree ≤ e := aff0_natDegree_le hf
  have hle : e - (aff0 f).natDegree ≤ (aff1 f).rootMultiplicity 0 := by
    rw [Polynomial.le_rootMultiplicity_iff ha1, map_zero, sub_zero, Polynomial.X_pow_dvd_iff]
    intro j hj
    rw [aff1_coeff_of_homog hf j, if_pos (by omega)]
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  have hlt : ¬ (e - (aff0 f).natDegree + 1 ≤ (aff1 f).rootMultiplicity 0) := by
    rw [Polynomial.le_rootMultiplicity_iff ha1, map_zero, sub_zero, Polynomial.X_pow_dvd_iff]
    intro hall
    have hc := hall (e - (aff0 f).natDegree) (Nat.lt_succ_self _)
    rw [aff1_coeff_of_homog hf (e - (aff0 f).natDegree), if_pos (Nat.sub_le e _),
      Nat.sub_sub_self hdeg] at hc
    exact Polynomial.leadingCoeff_ne_zero.mpr ha0 hc
  omega

/-- Forward map of the canonical equivalence `Option ℂ ≃ ℙ¹(ℂ)`. -/
noncomputable def eP1ToFun : Option ℂ → ProjSpace 1
  | none => Projectivization.mk ℂ ![0, 1] (fun h => one_ne_zero (congrFun h 1))
  | some t => Projectivization.mk ℂ ![1, t] (fun h => one_ne_zero (congrFun h 0))

/-- Inverse map of the canonical equivalence `Option ℂ ≃ ℙ¹(ℂ)`. -/
noncomputable def eP1InvFun (p : ProjSpace 1) : Option ℂ :=
  if p.rep 0 ≠ 0 then some (p.rep 1 / p.rep 0) else none

lemma eP1_left_inv : Function.LeftInverse eP1InvFun eP1ToFun := by
  intro x
  cases x with
  | none =>
    simp only [eP1ToFun, eP1InvFun]
    rcases mk_rep_eq_smul ![0, (1 : ℂ)] (fun h => one_ne_zero (congrFun h 1)) with ⟨a, ha⟩
    simp [ha]
  | some t =>
    simp only [eP1ToFun, eP1InvFun]
    rcases mk_rep_eq_smul ![1, t] (fun h => one_ne_zero (congrFun h 0)) with ⟨a, ha⟩
    simp [ha]

lemma eP1_right_inv : Function.RightInverse eP1InvFun eP1ToFun := by
  intro p
  simp only [eP1InvFun]
  by_cases h0 : p.rep 0 ≠ 0
  · rw [if_pos h0]
    simp only [eP1ToFun]
    rw [← Projectivization.mk_rep p, Projectivization.mk_eq_mk_iff']
    refine ⟨(p.rep 0)⁻¹, ?_⟩
    ext i
    fin_cases i
    · simp [h0]
    · simp [div_eq_inv_mul]
  · rw [if_neg h0]
    simp only [eP1ToFun]
    have h0' : p.rep 0 = 0 := not_ne_iff.mp h0
    have h1 : p.rep 1 ≠ 0 := by
      intro h1'
      apply Projectivization.rep_nonzero p
      ext i; fin_cases i <;> simp [h0', h1']
    rw [← Projectivization.mk_rep p, Projectivization.mk_eq_mk_iff']
    refine ⟨(p.rep 1)⁻¹, ?_⟩
    ext i
    fin_cases i
    · simp [h0']
    · simp [h1]

/-- Canonical equivalence `Option ℂ ≃ ℙ¹(ℂ)`. -/
noncomputable def eP1 : Option ℂ ≃ ProjSpace 1 :=
  ⟨eP1ToFun, eP1InvFun, eP1_left_inv, eP1_right_inv⟩

lemma homogOrd_eP1_none (f : MvPolynomial (Fin 2) ℂ) :
    homogOrd f (eP1 none) = (aff1 f).rootMultiplicity 0 := by
  unfold homogOrd
  dsimp only [eP1, Equiv.coe_fn_mk, eP1ToFun]
  rcases mk_rep_eq_smul ![0, (1 : ℂ)] (fun h => one_ne_zero (congrFun h 1)) with ⟨a, ha⟩
  simp [ha]

lemma homogOrd_eP1_some (f : MvPolynomial (Fin 2) ℂ) (t : ℂ) :
    homogOrd f (eP1 (some t)) = (aff0 f).rootMultiplicity t := by
  unfold homogOrd
  rcases mk_rep_eq_smul ![1, t] (fun h => one_ne_zero (congrFun h 0)) with ⟨a, ha⟩
  have hrep : (eP1 (some t)).rep = (a : ℂ) • ![1, t] := ha
  simp [hrep]

lemma homogOrd_mul {e₁ e₂ : ℕ} {f₁ f₂ : MvPolynomial (Fin 2) ℂ}
    (hf₁ : f₁.IsHomogeneous e₁) (hf₂ : f₂.IsHomogeneous e₂)
    (h₁ : f₁ ≠ 0) (h₂ : f₂ ≠ 0) (p : ProjSpace 1) :
    homogOrd (f₁ * f₂) p = homogOrd f₁ p + homogOrd f₂ p := by
  unfold homogOrd
  by_cases h0 : p.rep 0 ≠ 0
  · rw [if_pos h0, if_pos h0, if_pos h0, aff0_mul]
    exact Polynomial.rootMultiplicity_mul
      (mul_ne_zero ((aff0_eq_zero_iff hf₁).not.mpr h₁) ((aff0_eq_zero_iff hf₂).not.mpr h₂))
  · rw [if_neg h0, if_neg h0, if_neg h0, aff1_mul]
    exact Polynomial.rootMultiplicity_mul
      (mul_ne_zero ((aff1_eq_zero_iff hf₁).not.mpr h₁) ((aff1_eq_zero_iff hf₂).not.mpr h₂))

lemma homogOrd_pow {e : ℕ} {f : MvPolynomial (Fin 2) ℂ}
    (hf : f.IsHomogeneous e) (h : f ≠ 0) (d : ℕ) (p : ProjSpace 1) :
    homogOrd (f ^ d) p = d * homogOrd f p := by
  induction d with
  | zero =>
    simp only [pow_zero, zero_mul]
    unfold homogOrd
    have ha0 : aff0 1 = 1 := map_one _
    have ha1 : aff1 1 = 1 := map_one _
    split_ifs <;> simp [ha0, ha1]
  | succ k ih =>
    rw [pow_succ, homogOrd_mul (hf.pow k) hf (pow_ne_zero k h) h, ih, Nat.succ_mul]

lemma homogOrd_eq_zero_iff {e : ℕ} {f : MvPolynomial (Fin 2) ℂ}
    (hf : f.IsHomogeneous e) (h : f ≠ 0) (p : ProjSpace 1) :
    homogOrd f p = 0 ↔ MvPolynomial.eval p.rep f ≠ 0 := by
  unfold homogOrd
  by_cases h0 : p.rep 0 ≠ 0
  · rw [if_pos h0]
    have ha0 : aff0 f ≠ 0 := (aff0_eq_zero_iff hf).not.mpr h
    have hrep : p.rep = p.rep 0 • ![1, p.rep 1 / p.rep 0] := by
      ext i; fin_cases i
      · simp
      · simp [mul_div_cancel₀ _ h0]
    have hev : MvPolynomial.eval p.rep f = (p.rep 0) ^ e * (aff0 f).eval (p.rep 1 / p.rep 0) := by
      conv_lhs => rw [hrep]
      rw [eval_smul_homog hf, ← aff0_eval]
    rw [hev]
    have hpow : (p.rep 0) ^ e ≠ 0 := pow_ne_zero e h0
    rw [mul_ne_zero_iff, and_iff_right hpow]
    constructor
    · intro hrm hev0
      have hpos := (Polynomial.rootMultiplicity_pos ha0).mpr hev0
      omega
    · intro hne
      exact Polynomial.rootMultiplicity_eq_zero hne
  · rw [if_neg h0]
    have h0' : p.rep 0 = 0 := not_ne_iff.mp h0
    have h1 : p.rep 1 ≠ 0 := by
      intro h1'
      apply Projectivization.rep_nonzero p
      ext i; fin_cases i <;> simp [h0', h1']
    have ha1 : aff1 f ≠ 0 := (aff1_eq_zero_iff hf).not.mpr h
    have hrep : p.rep = p.rep 1 • ![0, 1] := by
      ext i; fin_cases i <;> simp [h0']
    have hev : MvPolynomial.eval p.rep f = (p.rep 1) ^ e * (aff1 f).eval 0 := by
      conv_lhs => rw [hrep]
      rw [eval_smul_homog hf, ← aff1_eval]
    rw [hev]
    have hpow : (p.rep 1) ^ e ≠ 0 := pow_ne_zero e h1
    rw [mul_ne_zero_iff, and_iff_right hpow]
    constructor
    · intro hrm hev0
      have hpos := (Polynomial.rootMultiplicity_pos ha1).mpr hev0
      omega
    · intro hne
      exact Polynomial.rootMultiplicity_eq_zero hne

lemma finite_support_homogOrd {e : ℕ} {f : MvPolynomial (Fin 2) ℂ}
    (hf : f.IsHomogeneous e) (h : f ≠ 0) :
    (Function.support (fun p : ProjSpace 1 => homogOrd f p)).Finite := by
  have ha0 : aff0 f ≠ 0 := (aff0_eq_zero_iff hf).not.mpr h
  refine (Set.Finite.image eP1
    ((Set.finite_singleton (none : Option ℂ)).union
      ((aff0 f).roots.toFinset.finite_toSet.image some))).subset ?_
  intro p hp
  simp only [Function.mem_support, ne_eq] at hp
  refine ⟨eP1.symm p, ?_, eP1.apply_symm_apply p⟩
  cases hq : eP1.symm p with
  | none => left; rfl
  | some t =>
    right
    refine ⟨t, ?_, rfl⟩
    have hp' : p = eP1 (some t) := by rw [← hq, eP1.apply_symm_apply]
    rw [hp', homogOrd_eP1_some] at hp
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots ha0]
    exact (Polynomial.rootMultiplicity_pos ha0).mp (Nat.pos_of_ne_zero hp)

lemma finite_support_homogOrd_int {e : ℕ} {f : MvPolynomial (Fin 2) ℂ}
    (hf : f.IsHomogeneous e) (h : f ≠ 0) :
    (Function.support (fun p : ProjSpace 1 => (homogOrd f p : ℤ))).Finite := by
  have hsub : Function.support (fun p : ProjSpace 1 => (homogOrd f p : ℤ)) =
      Function.support (fun p : ProjSpace 1 => homogOrd f p) := by
    ext p; simp
  rw [hsub]
  exact finite_support_homogOrd hf h

lemma finsum_homogOrd_nat {e : ℕ} {f : MvPolynomial (Fin 2) ℂ}
    (hf : f.IsHomogeneous e) (h : f ≠ 0) :
    ∑ᶠ p : ProjSpace 1, homogOrd f p = e := by
  have ha0 : aff0 f ≠ 0 := (aff0_eq_zero_iff hf).not.mpr h
  set S : Finset (ProjSpace 1) :=
    insert (eP1 none) ((aff0 f).roots.toFinset.image (fun t => eP1 (some t)))
  have hsupp : Function.support (fun p : ProjSpace 1 => homogOrd f p) ⊆
      (S : Set (ProjSpace 1)) := by
    intro p hp
    simp only [Function.mem_support, ne_eq] at hp
    have hback : eP1 (eP1.symm p) = p := eP1.apply_symm_apply p
    cases hq : eP1.symm p with
    | none =>
      rw [hq] at hback
      rw [← hback]
      exact Finset.mem_coe.mpr (Finset.mem_insert_self _ _)
    | some t =>
      rw [hq] at hback
      rw [← hback] at hp ⊢
      rw [homogOrd_eP1_some] at hp
      refine Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨t, ?_, rfl⟩))
      rw [Multiset.mem_toFinset, Polynomial.mem_roots ha0]
      exact (Polynomial.rootMultiplicity_pos ha0).mp (Nat.pos_of_ne_zero hp)
  have hnotmem : eP1 none ∉ (aff0 f).roots.toFinset.image (fun t => eP1 (some t)) := by
    simp only [Finset.mem_image, not_exists, not_and]
    intro t _ heq
    have h' := eP1.injective heq
    cases h'
  rw [finsum_eq_sum_of_support_subset _ hsupp, Finset.sum_insert hnotmem]
  rw [Finset.sum_image (fun _ _ _ _ h' => Option.some.inj (eP1.injective h'))]
  simp only [homogOrd_eP1_none, homogOrd_eP1_some]
  rw [aff1_rootMultiplicity_zero hf h]
  have hsum : ∑ t ∈ (aff0 f).roots.toFinset, (aff0 f).rootMultiplicity t = (aff0 f).natDegree := by
    have hcnt : ∀ t ∈ (aff0 f).roots.toFinset,
        (aff0 f).rootMultiplicity t = (aff0 f).roots.count t :=
      fun t _ => (Polynomial.count_roots (aff0 f)).symm
    rw [Finset.sum_congr rfl hcnt, Multiset.toFinset_sum_count_eq,
      IsAlgClosed.card_roots_eq_natDegree]
  rw [hsum]
  exact Nat.sub_add_cancel (aff0_natDegree_le hf)

lemma finsum_homogOrd_int {e : ℕ} {f : MvPolynomial (Fin 2) ℂ}
    (hf : f.IsHomogeneous e) (h : f ≠ 0) :
    ∑ᶠ p : ProjSpace 1, (homogOrd f p : ℤ) = (e : ℤ) := by
  have hfin := finite_support_homogOrd hf h
  have hfinZ := finite_support_homogOrd_int hf h
  rw [finsum_eq_sum _ hfinZ]
  have hnat := finsum_homogOrd_nat hf h
  rw [finsum_eq_sum _ hfin] at hnat
  have hset : hfinZ.toFinset = hfin.toFinset := by
    ext p; simp
  rw [hset, ← Nat.cast_sum, hnat]

lemma homog_fin2_has_root {e : ℕ} {f : MvPolynomial (Fin 2) ℂ}
    (hf : f.IsHomogeneous e) (he : 1 ≤ e) :
    ∃ p : ProjSpace 1, MvPolynomial.eval p.rep f = 0 := by
  by_cases h0 : f = 0
  · exact ⟨eP1 none, by simp [h0]⟩
  · have hsum := finsum_homogOrd_nat hf h0
    by_contra hall
    push Not at hall
    have hzero : ∀ p : ProjSpace 1, homogOrd f p = 0 :=
      fun p => (homogOrd_eq_zero_iff hf h0 p).mpr (hall p)
    simp only [hzero, finsum_zero] at hsum
    omega

/-! ### Section 2: Clauses (2) and (3) — Cartier Intersection Formula and Contracted Curves -/

lemma nonempty_rationalSection {n m d : ℕ} (γ : Proj1Morphism n m) :
    Nonempty (RationalSection γ d) := by
  set u : MvPolynomial (Fin 2) ℂ := MvPolynomial.X 0
  have hu_hom : u.IsHomogeneous 1 := MvPolynomial.isHomogeneous_X ℂ 0
  have hu_ne : u ≠ 0 := MvPolynomial.X_ne_zero 0
  by_cases hle : γ.deg2 ≤ d * γ.deg1
  · refine ⟨{
      degS := fun _ _ => d * γ.deg1
      num := fun _ j => u ^ (d * γ.deg1 - γ.deg2) * γ.Q j
      den := fun i _ => (γ.P i) ^ d
      hnum_hom := fun _ j => by
        have h := (hu_hom.pow (d * γ.deg1 - γ.deg2)).mul (γ.hQ_hom j)
        rwa [one_mul, Nat.sub_add_cancel hle] at h
      hden_hom := fun i _ => by
        have h := (γ.hP_hom i).pow d
        rwa [mul_comm] at h
      hnum_ne := fun _ j _ hQj => mul_ne_zero (pow_ne_zero _ hu_ne) hQj
      hden_ne := fun i _ hPi _ => pow_ne_zero d hPi
      htrans := fun i j i' j' _ _ _ _ => by ring
    }⟩
  · have hlt : d * γ.deg1 ≤ γ.deg2 := by omega
    refine ⟨{
      degS := fun _ _ => γ.deg2
      num := fun _ j => γ.Q j
      den := fun i _ => u ^ (γ.deg2 - d * γ.deg1) * (γ.P i) ^ d
      hnum_hom := fun _ j => γ.hQ_hom j
      hden_hom := fun i _ => by
        have h := (hu_hom.pow (γ.deg2 - d * γ.deg1)).mul ((γ.hP_hom i).pow d)
        rwa [one_mul, mul_comm γ.deg1 d, Nat.sub_add_cancel hlt] at h
      hnum_ne := fun _ j _ hQj => hQj
      hden_ne := fun i _ hPi _ => mul_ne_zero (pow_ne_zero _ hu_ne) (pow_ne_zero d hPi)
      htrans := fun i j i' j' _ _ _ _ => by ring
    }⟩

lemma eval_ne_zero_imp_ne_zero {f : MvPolynomial (Fin 2) ℂ} {p : ProjSpace 1}
    (h : MvPolynomial.eval p.rep f ≠ 0) : f ≠ 0 := by
  intro h0; exact h (by simp [h0])

lemma intersection_formula_and_well_defined :
    ∀ (n m d : ℕ) (γ : Proj1Morphism n m),
      1 ≤ d → 1 ≤ m →
      HasIntersectionNumber γ d ((d : ℤ) * (γ.deg1 : ℤ) - (γ.deg2 : ℤ)) := by
  intro n m d γ _ _
  refine ⟨nonempty_rationalSection γ, fun s => ?_⟩
  rcases γ.hP_nw (eP1 none) with ⟨i₀, hi₀_ev⟩
  rcases γ.hQ_nw (eP1 none) with ⟨j₀, hj₀_ev⟩
  have hPi₀ : γ.P i₀ ≠ 0 := eval_ne_zero_imp_ne_zero hi₀_ev
  have hQj₀ : γ.Q j₀ ≠ 0 := eval_ne_zero_imp_ne_zero hj₀_ev
  have hnum₀ : s.num i₀ j₀ ≠ 0 := s.hnum_ne i₀ j₀ hPi₀ hQj₀
  have hden₀ : s.den i₀ j₀ ≠ 0 := s.hden_ne i₀ j₀ hPi₀ hQj₀
  have hpt : ∀ p : ProjSpace 1,
      sectionOrd γ d s p =
        ((homogOrd (s.num i₀ j₀) p : ℤ) - (homogOrd (s.den i₀ j₀) p : ℤ)) +
        ((d : ℤ) * (homogOrd (γ.P i₀) p : ℤ) - (homogOrd (γ.Q j₀) p : ℤ)) := by
    intro p
    dsimp only [sectionOrd]
    set i := Classical.choose (γ.hP_nw p)
    set j := Classical.choose (γ.hQ_nw p)
    have hi_ev : MvPolynomial.eval p.rep (γ.P i) ≠ 0 := Classical.choose_spec (γ.hP_nw p)
    have hj_ev : MvPolynomial.eval p.rep (γ.Q j) ≠ 0 := Classical.choose_spec (γ.hQ_nw p)
    have hPi : γ.P i ≠ 0 := eval_ne_zero_imp_ne_zero hi_ev
    have hQj : γ.Q j ≠ 0 := eval_ne_zero_imp_ne_zero hj_ev
    have hnum : s.num i j ≠ 0 := s.hnum_ne i j hPi hQj
    have hden : s.den i j ≠ 0 := s.hden_ne i j hPi hQj
    have hordPi : homogOrd (γ.P i) p = 0 := (homogOrd_eq_zero_iff (γ.hP_hom i) hPi p).mpr hi_ev
    have hordQj : homogOrd (γ.Q j) p = 0 := (homogOrd_eq_zero_iff (γ.hQ_hom j) hQj p).mpr hj_ev
    have htr := congrArg (fun f => homogOrd f p) (s.htrans i j i₀ j₀ hPi hQj hPi₀ hQj₀)
    have hL : homogOrd (s.num i j * s.den i₀ j₀ * (γ.P i) ^ d * γ.Q j₀) p =
        homogOrd (s.num i j) p + homogOrd (s.den i₀ j₀) p +
        d * homogOrd (γ.P i) p + homogOrd (γ.Q j₀) p := by
      rw [homogOrd_mul
            (((s.hnum_hom i j).mul (s.hden_hom i₀ j₀)).mul ((γ.hP_hom i).pow d))
            (γ.hQ_hom j₀)
            (mul_ne_zero (mul_ne_zero hnum hden₀) (pow_ne_zero d hPi)) hQj₀,
          homogOrd_mul
            ((s.hnum_hom i j).mul (s.hden_hom i₀ j₀)) ((γ.hP_hom i).pow d)
            (mul_ne_zero hnum hden₀) (pow_ne_zero d hPi),
          homogOrd_mul (s.hnum_hom i j) (s.hden_hom i₀ j₀) hnum hden₀,
          homogOrd_pow (γ.hP_hom i) hPi d]
    have hR : homogOrd (s.num i₀ j₀ * s.den i j * (γ.P i₀) ^ d * γ.Q j) p =
        homogOrd (s.num i₀ j₀) p + homogOrd (s.den i j) p +
        d * homogOrd (γ.P i₀) p + homogOrd (γ.Q j) p := by
      rw [homogOrd_mul
            (((s.hnum_hom i₀ j₀).mul (s.hden_hom i j)).mul ((γ.hP_hom i₀).pow d))
            (γ.hQ_hom j)
            (mul_ne_zero (mul_ne_zero hnum₀ hden) (pow_ne_zero d hPi₀)) hQj,
          homogOrd_mul
            ((s.hnum_hom i₀ j₀).mul (s.hden_hom i j)) ((γ.hP_hom i₀).pow d)
            (mul_ne_zero hnum₀ hden) (pow_ne_zero d hPi₀),
          homogOrd_mul (s.hnum_hom i₀ j₀) (s.hden_hom i j) hnum₀ hden,
          homogOrd_pow (γ.hP_hom i₀) hPi₀ d]
    rw [hL, hR, hordPi, hordQj, mul_zero, add_zero, add_zero] at htr
    have htrZ : (homogOrd (s.num i j) p : ℤ) + (homogOrd (s.den i₀ j₀) p : ℤ) +
        (homogOrd (γ.Q j₀) p : ℤ) =
        (homogOrd (s.num i₀ j₀) p : ℤ) + (homogOrd (s.den i j) p : ℤ) +
        (d : ℤ) * (homogOrd (γ.P i₀) p : ℤ) := by
      exact_mod_cast htr
    linarith
  simp_rw [hpt]
  have hf1 := finite_support_homogOrd_int (s.hnum_hom i₀ j₀) hnum₀
  have hf2 := finite_support_homogOrd_int (s.hden_hom i₀ j₀) hden₀
  have hf3 := finite_support_homogOrd_int (γ.hP_hom i₀) hPi₀
  have hf4 := finite_support_homogOrd_int (γ.hQ_hom j₀) hQj₀
  have hf3' :
      (Function.support (fun p : ProjSpace 1 => (d : ℤ) * (homogOrd (γ.P i₀) p : ℤ))).Finite :=
    hf3.subset fun p hp => by
      simp only [Function.mem_support, ne_eq, mul_eq_zero, not_or] at hp ⊢
      exact hp.2
  have hf12 : (Function.support (fun p : ProjSpace 1 =>
      (homogOrd (s.num i₀ j₀) p : ℤ) - (homogOrd (s.den i₀ j₀) p : ℤ))).Finite :=
    (hf1.union hf2).subset fun p hp => by
      simp only [Function.mem_support, ne_eq, Set.mem_union] at hp ⊢
      by_contra h
      push Not at h
      exact hp (by rw [h.1, h.2, sub_self])
  have hf34 : (Function.support (fun p : ProjSpace 1 =>
      (d : ℤ) * (homogOrd (γ.P i₀) p : ℤ) - (homogOrd (γ.Q j₀) p : ℤ))).Finite :=
    (hf3'.union hf4).subset fun p hp => by
      simp only [Function.mem_support, ne_eq, Set.mem_union] at hp ⊢
      by_contra h
      push Not at h
      exact hp (by rw [h.1, h.2, sub_self])
  rw [finsum_add_distrib hf12 hf34,
      finsum_sub_distrib hf1 hf2,
      finsum_sub_distrib hf3' hf4,
      ← mul_finsum,
      finsum_homogOrd_int (s.hnum_hom i₀ j₀) hnum₀,
      finsum_homogOrd_int (s.hden_hom i₀ j₀) hden₀,
      finsum_homogOrd_int (γ.hP_hom i₀) hPi₀,
      finsum_homogOrd_int (γ.hQ_hom j₀) hQj₀]
  ring

lemma contracted_curve_neg_intersection :
    ∀ (n m d : ℕ) (γ : Proj1Morphism n m),
      1 ≤ d → 1 ≤ m →
      (∀ p₁ p₂ : ProjSpace 1, (γ.eval p₁).1 = (γ.eval p₂).1) →
      (∃ p₁ p₂ : ProjSpace 1, γ.eval p₁ ≠ γ.eval p₂) →
      ∃ k : ℤ, k < 0 ∧ HasIntersectionNumber γ d k := by
  intro n m d γ hd hm hconst hnonconst
  have hdeg1 : γ.deg1 = 0 := by
    by_contra hne
    have hge : 1 ≤ γ.deg1 := Nat.pos_of_ne_zero hne
    rcases γ.hP_nw (eP1 none) with ⟨i₀, hi₀⟩
    rcases homog_fin2_has_root (γ.hP_hom i₀) hge with ⟨p₁, hp₁⟩
    have heq := hconst (eP1 none) p₁
    simp only [Proj1Morphism.eval] at heq
    rw [Projectivization.mk_eq_mk_iff'] at heq
    rcases heq with ⟨c, hc⟩
    have hci := congrFun hc i₀
    simp only [Pi.smul_apply, smul_eq_mul, hp₁, mul_zero] at hci
    exact hi₀ hci.symm
  have hdeg2 : 1 ≤ γ.deg2 := by
    by_contra hlt
    have hz : γ.deg2 = 0 := by omega
    rcases hnonconst with ⟨p₁, p₂, hne⟩
    apply hne
    refine Prod.ext (hconst p₁ p₂) ?_
    simp only [Proj1Morphism.eval]
    have hQeq : (fun j => MvPolynomial.eval p₁.rep (γ.Q j)) =
        (fun j => MvPolynomial.eval p₂.rep (γ.Q j)) := by
      ext j
      have hj := homog_zero_eq_C (hz ▸ γ.hQ_hom j)
      rw [hj, MvPolynomial.eval_C, MvPolynomial.eval_C]
    simp only [hQeq]
  refine ⟨(d : ℤ) * (γ.deg1 : ℤ) - (γ.deg2 : ℤ), ?_,
    intersection_formula_and_well_defined n m d γ hd hm⟩
  rw [hdeg1]
  omega

/-! ### Section 3: Clause (4) — Sharp Normal-Bundle Characterization -/

lemma normal_bundle_lift_iff :
    ∀ (m : ℕ) (hm : 1 ≤ m) (a : Fin (m + 1) → ℤ), Antitone a →
      ∀ (df : ℕ), 1 ≤ df → ∀ k : ℤ,
        HasNormalBundleLift m a df k ↔
          (k = (df : ℤ) * a 0 ∨ k ≤ (df : ℤ) * a ⟨1, Nat.succ_lt_succ hm⟩) := by
  intro m hm a ha df hdf k
  set i1 : Fin (m + 1) := ⟨1, Nat.succ_lt_succ hm⟩
  have hne10 : i1 ≠ 0 := Fin.ne_of_val_ne (by decide : (1 : ℕ) ≠ 0)
  constructor
  · rintro ⟨h, hhom, hnw⟩
    have hk0 : k ≤ (df : ℤ) * a 0 := by
      by_contra hgt
      push Not at hgt
      rcases hnw (eP1 none) with ⟨j, hj⟩
      have hle : (df : ℤ) * a j ≤ (df : ℤ) * a 0 :=
        mul_le_mul_of_nonneg_left (ha (Fin.zero_le j)) (Int.natCast_nonneg df)
      have hnot : ¬ (k ≤ (df : ℤ) * a j) := by omega
      have hj0 := hhom j
      rw [if_neg hnot] at hj0
      exact hj (by simp [hj0])
    by_cases heq : k = (df : ℤ) * a 0
    · exact Or.inl heq
    · right
      by_contra hgt1
      push Not at hgt1
      have hdeg_pos : 1 ≤ ((df : ℤ) * a 0 - k).toNat := by omega
      have hh0 := hhom 0
      rw [if_pos hk0] at hh0
      rcases homog_fin2_has_root hh0 hdeg_pos with ⟨p, hp⟩
      rcases hnw p with ⟨j, hj⟩
      by_cases hj0 : j = 0
      · subst hj0; exact hj hp
      · have h1j : i1 ≤ j := by
          change (1 : ℕ) ≤ j.1
          have : j.1 ≠ 0 := fun h' => hj0 (Fin.ext h')
          omega
        have hle : (df : ℤ) * a j ≤ (df : ℤ) * a i1 :=
          mul_le_mul_of_nonneg_left (ha h1j) (Int.natCast_nonneg df)
        have hnot : ¬ (k ≤ (df : ℤ) * a j) := by omega
        have hhj := hhom j
        rw [if_neg hnot] at hhj
        exact hj (by simp [hhj])
  · rintro (rfl | hk1)
    · refine ⟨fun j => if j = 0 then 1 else 0, ?_, ?_⟩
      · intro j
        by_cases hj : j = 0
        · subst hj
          simp only [↓reduceIte, le_refl, sub_self, Int.toNat_zero]
          exact MvPolynomial.isHomogeneous_one (Fin 2) ℂ
        · simp only [hj, ↓reduceIte]
          split_ifs
          exact MvPolynomial.isHomogeneous_zero (Fin 2) ℂ _
      · intro p
        exact ⟨0, by simp⟩
    · have hk0 : k ≤ (df : ℤ) * a 0 :=
        le_trans hk1 (mul_le_mul_of_nonneg_left (ha (Fin.zero_le i1)) (Int.natCast_nonneg df))
      refine ⟨fun j =>
          if j = 0 then (MvPolynomial.X 0) ^ (((df : ℤ) * a 0 - k).toNat)
          else if j = i1 then (MvPolynomial.X 1) ^ (((df : ℤ) * a i1 - k).toNat)
          else 0, ?_, ?_⟩
      · intro j
        by_cases hj0 : j = 0
        · subst hj0
          simp only [↓reduceIte, hk0]
          have h := (MvPolynomial.isHomogeneous_X ℂ (0 : Fin 2)).pow (((df : ℤ) * a 0 - k).toNat)
          rwa [one_mul] at h
        · by_cases hj1 : j = i1
          · subst hj1
            simp only [hne10, ↓reduceIte, hk1]
            have h :=
              (MvPolynomial.isHomogeneous_X ℂ (1 : Fin 2)).pow (((df : ℤ) * a i1 - k).toNat)
            rwa [one_mul] at h
          · simp only [hj0, hj1, ↓reduceIte]
            split_ifs
            exact MvPolynomial.isHomogeneous_zero (Fin 2) ℂ _
      · intro p
        by_cases hp0 : p.rep 0 ≠ 0
        · exact ⟨0, by simp [pow_ne_zero _ hp0]⟩
        · have hp1 : p.rep 1 ≠ 0 := by
            intro h1
            apply Projectivization.rep_nonzero p
            ext r; fin_cases r
            · exact not_ne_iff.mp hp0
            · exact h1
          exact ⟨i1, by simp [hne10, pow_ne_zero _ hp1]⟩

/-! ### Section 4: Clause (1) — Smooth Blow-up `Bl_Y ℙ³_ℂ` and Embedded Curves `C_{a,b}` -/

/-- Empty defining system for `X = ℙ³(ℂ)`. -/
def FX_P3 : Fin 0 → MvPolynomial (Fin 4) ℂ := Fin.elim0

/-- Defining equations for the line `Y = {x₀ = 0, x₁ = 0} ⊂ ℙ³(ℂ)`. -/
noncomputable def FY_line : Fin 2 → MvPolynomial (Fin 4) ℂ :=
  ![MvPolynomial.X 0, MvPolynomial.X 1]

lemma isSmooth_P3 : IsSmoothProjVariety 3 FX_P3 := by
  refine ⟨fun r => Fin.elim0 r, le_refl 3, fun x _ i _ => ?_⟩
  simp only [Nat.sub_self]
  have hr : (projJacobian i FX_P3 x).mulVecLin = 0 := by
    ext v r; exact Fin.elim0 r
  rw [Matrix.rank, hr, LinearMap.range_zero, finrank_bot]

lemma matrix_rank_eq_one_of_row_smul {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    (M : Matrix α β ℂ) (c : α → ℂ) (v : β → ℂ)
    (hM : ∀ r b, M r b = c r * v b)
    (hc : ∃ r₀, c r₀ ≠ 0) (hv : ∃ b₀, v b₀ ≠ 0) :
    M.rank = 1 := by
  have hc_ne : c ≠ 0 := by
    rcases hc with ⟨r₀, hr₀⟩
    exact fun h => hr₀ (congrFun h r₀)
  have hle : M.rank ≤ 1 := by
    rw [Matrix.rank]
    have hsub : LinearMap.range M.mulVecLin ≤ Submodule.span ℂ ({c} : Set (α → ℂ)) := by
      rintro y ⟨w, rfl⟩
      rw [Submodule.mem_span_singleton]
      refine ⟨∑ b : β, v b * w b, ?_⟩
      ext r
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, hM,
        Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun b _ => ?_
      ring
    calc Module.finrank ℂ (LinearMap.range M.mulVecLin)
        ≤ Module.finrank ℂ (Submodule.span ℂ ({c} : Set (α → ℂ))) := Submodule.finrank_mono hsub
      _ = 1 := finrank_span_singleton hc_ne
  have hpos : 0 < M.rank := by
    rcases hc with ⟨r₀, hr₀⟩
    rcases hv with ⟨b₀, hb₀⟩
    rw [Matrix.rank]
    have hne : LinearMap.range M.mulVecLin ≠ ⊥ := by
      intro hbot
      have hmem : M.mulVecLin (Pi.single b₀ (1 : ℂ)) ∈ (⊥ : Submodule ℂ (α → ℂ)) := by
        rw [← hbot]; exact ⟨Pi.single b₀ (1 : ℂ), rfl⟩
      rw [Submodule.mem_bot] at hmem
      have hr := congrFun hmem r₀
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, hM,
        Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte, Pi.zero_apply] at hr
      exact mul_ne_zero hr₀ hb₀ hr
    exact Module.finrank_pos_iff.mpr (Submodule.nontrivial_iff_ne_bot.mpr hne)
  omega

lemma dehomog_X_same {n : ℕ} (i : Fin (n + 1)) :
    dehomog i (MvPolynomial.X i) = 1 := by
  simp [dehomog]

lemma dehomog_X_succAbove {n : ℕ} (i : Fin (n + 1)) (k : Fin n) :
    dehomog i (MvPolynomial.X (i.succAbove k)) = MvPolynomial.X k := by
  simp [dehomog]

lemma biprojDehomog_zero {n m : ℕ} (i : Fin (n + 1)) (j : Fin (m + 1)) :
    biprojDehomog i j 0 = 0 := map_zero _

lemma biprojDehomog_neg {n m : ℕ} (i : Fin (n + 1)) (j : Fin (m + 1))
    (f : MvPolynomial (Fin (n + 1) ⊕ Fin (m + 1)) ℂ) :
    biprojDehomog i j (-f) = -biprojDehomog i j f := map_neg _ f

lemma biprojDehomog_sub {n m : ℕ} (i : Fin (n + 1)) (j : Fin (m + 1))
    (f g : MvPolynomial (Fin (n + 1) ⊕ Fin (m + 1)) ℂ) :
    biprojDehomog i j (f - g) = biprojDehomog i j f - biprojDehomog i j g := map_sub _ f g

lemma biprojDehomog_mul {n m : ℕ} (i : Fin (n + 1)) (j : Fin (m + 1))
    (f g : MvPolynomial (Fin (n + 1) ⊕ Fin (m + 1)) ℂ) :
    biprojDehomog i j (f * g) = biprojDehomog i j f * biprojDehomog i j g := map_mul _ f g

lemma biprojDehomog_inl_X_same {n m : ℕ} (i : Fin (n + 1)) (j : Fin (m + 1)) :
    biprojDehomog i j (MvPolynomial.rename Sum.inl (MvPolynomial.X i)) = 1 := by
  simp [biprojDehomog]

lemma biprojDehomog_inl_X_succAbove {n m : ℕ} (i : Fin (n + 1)) (j : Fin (m + 1)) (k : Fin n) :
    biprojDehomog i j (MvPolynomial.rename Sum.inl (MvPolynomial.X (i.succAbove k))) =
      MvPolynomial.X (Sum.inl k) := by
  simp [biprojDehomog]

lemma biprojDehomog_inr_X_same {n m : ℕ} (i : Fin (n + 1)) (j : Fin (m + 1)) :
    biprojDehomog i j (MvPolynomial.X (Sum.inr j)) = 1 := by
  simp [biprojDehomog]

lemma biprojDehomog_inr_X_succAbove {n m : ℕ} (i : Fin (n + 1)) (j : Fin (m + 1)) (l : Fin m) :
    biprojDehomog i j (MvPolynomial.X (Sum.inr (j.succAbove l))) =
      MvPolynomial.X (Sum.inr l) := by
  simp [biprojDehomog]

lemma isSmooth_line : IsSmoothProjVariety 1 FY_line := by
  refine ⟨?_, by omega, fun x hx i hi => ?_⟩
  · intro r
    fin_cases r
    · exact ⟨1, MvPolynomial.isHomogeneous_X ℂ 0⟩
    · exact ⟨1, MvPolynomial.isHomogeneous_X ℂ 1⟩
  · have hx0 : x.rep 0 = 0 := by simpa [ProjZeroSet, FY_line] using hx 0
    have hx1 : x.rep 1 = 0 := by simpa [ProjZeroSet, FY_line] using hx 1
    have hi0 : i ≠ 0 := fun h => hi (h ▸ hx0)
    have hi1 : i ≠ 1 := fun h => hi (h ▸ hx1)
    have hdehom0 : dehomog i (FY_line 0) = MvPolynomial.X 0 := by
      have h0 : (0 : Fin 4) = i.succAbove 0 := by
        fin_cases i
        · exact absurd rfl hi0
        · exact absurd rfl hi1
        · rfl
        · rfl
      change dehomog i (MvPolynomial.X 0) = MvPolynomial.X 0
      rw [h0, dehomog_X_succAbove]
    have hdehom1 : dehomog i (FY_line 1) = MvPolynomial.X 1 := by
      have h1 : (1 : Fin 4) = i.succAbove 1 := by
        fin_cases i
        · exact absurd rfl hi0
        · exact absurd rfl hi1
        · rfl
        · rfl
      change dehomog i (MvPolynomial.X 1) = MvPolynomial.X 1
      rw [h1, dehomog_X_succAbove]
    have hJ : projJacobian i FY_line x = Matrix.of ![![1, 0, 0], ![0, 1, 0]] := by
      ext r c
      fin_cases r
      · change MvPolynomial.eval (affineCoords i x)
            (MvPolynomial.pderiv c (dehomog i (FY_line 0))) = _
        rw [hdehom0, MvPolynomial.pderiv_X]
        fin_cases c <;> simp
      · change MvPolynomial.eval (affineCoords i x)
            (MvPolynomial.pderiv c (dehomog i (FY_line 1))) = _
        rw [hdehom1, MvPolynomial.pderiv_X]
        fin_cases c <;> simp
    rw [hJ, Matrix.rank]
    have hsurj : LinearMap.range (Matrix.of ![![(1 : ℂ), 0, 0], ![0, 1, 0]]).mulVecLin = ⊤ := by
      rw [eq_top_iff]
      intro y _
      refine ⟨![y 0, y 1, 0], ?_⟩
      ext r; fin_cases r <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    rw [hsurj, finrank_top, Module.finrank_pi_fintype]
    simp

lemma blLineP3_jacobian_rank (p : ProjSpace 3 × ProjSpace 1)
    (hp : p ∈ BlowupSet FX_P3 FY_line)
    (i : Fin 4) (j : Fin 2) (hi : InChart i p.1) (hj : InChart j p.2) :
    (blowupJacobian i j FX_P3 FY_line p).rank = 1 := by
  have hinc : p.1.rep 0 * p.2.rep 1 = p.1.rep 1 * p.2.rep 0 := by
    simpa [BlowupSet, FY_line] using hp.2 0 1
  set c : Fin 0 ⊕ (Fin 2 × Fin 2) → ℂ :=
    Sum.elim Fin.elim0 (fun jj =>
      if jj = (0, 1) then 1 else if jj = (1, 0) then -1 else 0)
  set v : Fin 3 ⊕ Fin 1 → ℂ := fun col =>
    blowupJacobian i j FX_P3 FY_line p (Sum.inr (0, 1)) col
  have hM : ∀ r col, blowupJacobian i j FX_P3 FY_line p r col = c r * v col := by
    intro r col
    cases r with
    | inl r0 => exact Fin.elim0 r0
    | inr jj =>
      rcases jj with ⟨j1, j2⟩
      fin_cases j1 <;> fin_cases j2
      · change MvPolynomial.eval _ (MvPolynomial.pderiv col
            (biprojDehomog i j (blowupEqs FX_P3 FY_line (Sum.inr (0, 0))))) = _
        have hz : blowupEqs FX_P3 FY_line (Sum.inr (0, 0)) = 0 := by
          simp [blowupEqs]
        rw [hz, biprojDehomog_zero, map_zero, map_zero]
        simp [c]
      · simp [c, v]
      · change MvPolynomial.eval _ (MvPolynomial.pderiv col
            (biprojDehomog i j (blowupEqs FX_P3 FY_line (Sum.inr (1, 0))))) = _
        have hneg : blowupEqs FX_P3 FY_line (Sum.inr (1, 0)) =
            -blowupEqs FX_P3 FY_line (Sum.inr (0, 1)) := by
          simp [blowupEqs, sub_eq_add_neg]
        rw [hneg, biprojDehomog_neg, map_neg, map_neg]
        simp [c, v, blowupJacobian]
      · change MvPolynomial.eval _ (MvPolynomial.pderiv col
            (biprojDehomog i j (blowupEqs FX_P3 FY_line (Sum.inr (1, 1))))) = _
        have hz : blowupEqs FX_P3 FY_line (Sum.inr (1, 1)) = 0 := by
          simp [blowupEqs]
        rw [hz, biprojDehomog_zero, map_zero, map_zero]
        simp [c]
  have hc : ∃ r₀, c r₀ ≠ 0 := ⟨Sum.inr (0, 1), by simp [c]⟩
  have hEq : blowupEqs FX_P3 FY_line (Sum.inr (0, 1)) =
      MvPolynomial.rename Sum.inl (MvPolynomial.X 0) * MvPolynomial.X (Sum.inr 1) -
      MvPolynomial.rename Sum.inl (MvPolynomial.X 1) * MvPolynomial.X (Sum.inr 0) := rfl
  have hv : ∃ col₀, v col₀ ≠ 0 := by
    fin_cases i <;> fin_cases j
    · -- i = 0, j = 0: dehomog = 1 * Y 0 - X 0 * 1
      refine ⟨Sum.inl 0, ?_⟩
      have hd : biprojDehomog (0 : Fin 4) (0 : Fin 2) (blowupEqs FX_P3 FY_line (Sum.inr (0, 1))) =
          MvPolynomial.X (Sum.inr 0) - MvPolynomial.X (Sum.inl 0) := by
        rw [hEq, biprojDehomog_sub, biprojDehomog_mul, biprojDehomog_mul,
          biprojDehomog_inl_X_same 0 0,
          show (1 : Fin 2) = (0 : Fin 2).succAbove 0 from rfl,
          biprojDehomog_inr_X_succAbove 0 0 0,
          show (1 : Fin 4) = (0 : Fin 4).succAbove 0 from rfl,
          biprojDehomog_inl_X_succAbove 0 0 0,
          biprojDehomog_inr_X_same 0 0]
        ring
      change MvPolynomial.eval _ (MvPolynomial.pderiv (Sum.inl 0)
        (biprojDehomog (0 : Fin 4) (0 : Fin 2) (blowupEqs FX_P3 FY_line (Sum.inr (0, 1))))) ≠ 0
      rw [hd, map_sub, MvPolynomial.pderiv_X, MvPolynomial.pderiv_X]
      simp
    · -- i = 0, j = 1: dehomog = 1 * 1 - X 0 * Y 0
      refine ⟨Sum.inr 0, ?_⟩
      have hd : biprojDehomog (0 : Fin 4) (1 : Fin 2) (blowupEqs FX_P3 FY_line (Sum.inr (0, 1))) =
          1 - MvPolynomial.X (Sum.inl 0) * MvPolynomial.X (Sum.inr 0) := by
        rw [hEq, biprojDehomog_sub, biprojDehomog_mul, biprojDehomog_mul,
          biprojDehomog_inl_X_same 0 1,
          biprojDehomog_inr_X_same 0 1,
          show (1 : Fin 4) = (0 : Fin 4).succAbove 0 from rfl,
          biprojDehomog_inl_X_succAbove 0 1 0,
          show (0 : Fin 2) = (1 : Fin 2).succAbove 0 from rfl,
          biprojDehomog_inr_X_succAbove 0 1 0]
        ring
      have hx1 : p.1.rep 1 ≠ 0 := by
        intro hx1'
        have : p.1.rep 0 * p.2.rep 1 = 0 := by rw [hinc, hx1', zero_mul]
        exact (mul_ne_zero hi hj) this
      change MvPolynomial.eval _ (MvPolynomial.pderiv (Sum.inr 0)
        (biprojDehomog (0 : Fin 4) (1 : Fin 2) (blowupEqs FX_P3 FY_line (Sum.inr (0, 1))))) ≠ 0
      rw [hd, map_sub, MvPolynomial.pderiv_one, MvPolynomial.pderiv_mul,
        MvPolynomial.pderiv_X, MvPolynomial.pderiv_X]
      simp [affineCoords, chartCoord, hx1]
      exact hi
    · -- i = 1, j = 0: dehomog = X 0 * Y 0 - 1
      refine ⟨Sum.inr 0, ?_⟩
      have hd : biprojDehomog (1 : Fin 4) (0 : Fin 2) (blowupEqs FX_P3 FY_line (Sum.inr (0, 1))) =
          MvPolynomial.X (Sum.inl 0) * MvPolynomial.X (Sum.inr 0) - 1 := by
        rw [hEq, biprojDehomog_sub, biprojDehomog_mul, biprojDehomog_mul,
          show (0 : Fin 4) = (1 : Fin 4).succAbove 0 from rfl,
          biprojDehomog_inl_X_succAbove 1 0 0,
          show (1 : Fin 2) = (0 : Fin 2).succAbove 0 from rfl,
          biprojDehomog_inr_X_succAbove 1 0 0,
          biprojDehomog_inl_X_same 1 0,
          biprojDehomog_inr_X_same 1 0]
        ring
      have hx0 : p.1.rep 0 ≠ 0 := by
        intro hx0'
        have : p.1.rep 1 * p.2.rep 0 = 0 := by rw [← hinc, hx0', zero_mul]
        exact (mul_ne_zero hi hj) this
      change MvPolynomial.eval _ (MvPolynomial.pderiv (Sum.inr 0)
        (biprojDehomog (1 : Fin 4) (0 : Fin 2) (blowupEqs FX_P3 FY_line (Sum.inr (0, 1))))) ≠ 0
      rw [hd, map_sub, MvPolynomial.pderiv_one, MvPolynomial.pderiv_mul,
        MvPolynomial.pderiv_X, MvPolynomial.pderiv_X]
      simp [affineCoords, chartCoord, hx0]
      exact hi
    · -- i = 1, j = 1: dehomog = X 0 * 1 - 1 * Y 0
      refine ⟨Sum.inl 0, ?_⟩
      have hd : biprojDehomog (1 : Fin 4) (1 : Fin 2) (blowupEqs FX_P3 FY_line (Sum.inr (0, 1))) =
          MvPolynomial.X (Sum.inl 0) - MvPolynomial.X (Sum.inr 0) := by
        rw [hEq, biprojDehomog_sub, biprojDehomog_mul, biprojDehomog_mul,
          show (0 : Fin 4) = (1 : Fin 4).succAbove 0 from rfl,
          biprojDehomog_inl_X_succAbove 1 1 0,
          biprojDehomog_inr_X_same 1 1,
          biprojDehomog_inl_X_same 1 1,
          show (0 : Fin 2) = (1 : Fin 2).succAbove 0 from rfl,
          biprojDehomog_inr_X_succAbove 1 1 0]
        ring
      change MvPolynomial.eval _ (MvPolynomial.pderiv (Sum.inl 0)
        (biprojDehomog (1 : Fin 4) (1 : Fin 2) (blowupEqs FX_P3 FY_line (Sum.inr (0, 1))))) ≠ 0
      rw [hd, map_sub, MvPolynomial.pderiv_X, MvPolynomial.pderiv_X]
      simp
    · -- i = 2, j = 0: dehomog = X 0 * Y 0 - X 1 * 1
      refine ⟨Sum.inl 1, ?_⟩
      have hd : biprojDehomog (2 : Fin 4) (0 : Fin 2) (blowupEqs FX_P3 FY_line (Sum.inr (0, 1))) =
          MvPolynomial.X (Sum.inl 0) * MvPolynomial.X (Sum.inr 0) - MvPolynomial.X (Sum.inl 1) := by
        rw [hEq, biprojDehomog_sub, biprojDehomog_mul, biprojDehomog_mul,
          show (0 : Fin 4) = (2 : Fin 4).succAbove 0 from rfl,
          biprojDehomog_inl_X_succAbove 2 0 0,
          show (1 : Fin 2) = (0 : Fin 2).succAbove 0 from rfl,
          biprojDehomog_inr_X_succAbove 2 0 0,
          show (1 : Fin 4) = (2 : Fin 4).succAbove 1 from rfl,
          biprojDehomog_inl_X_succAbove 2 0 1,
          biprojDehomog_inr_X_same 2 0]
        ring
      change MvPolynomial.eval _ (MvPolynomial.pderiv (Sum.inl 1)
        (biprojDehomog (2 : Fin 4) (0 : Fin 2) (blowupEqs FX_P3 FY_line (Sum.inr (0, 1))))) ≠ 0
      rw [hd, map_sub, MvPolynomial.pderiv_mul,
        MvPolynomial.pderiv_X, MvPolynomial.pderiv_X, MvPolynomial.pderiv_X]
      simp
    · -- i = 2, j = 1: dehomog = X 0 * 1 - X 1 * Y 0
      refine ⟨Sum.inl 0, ?_⟩
      have hd : biprojDehomog (2 : Fin 4) (1 : Fin 2) (blowupEqs FX_P3 FY_line (Sum.inr (0, 1))) =
          MvPolynomial.X (Sum.inl 0) - MvPolynomial.X (Sum.inl 1) * MvPolynomial.X (Sum.inr 0) := by
        rw [hEq, biprojDehomog_sub, biprojDehomog_mul, biprojDehomog_mul,
          show (0 : Fin 4) = (2 : Fin 4).succAbove 0 from rfl,
          biprojDehomog_inl_X_succAbove 2 1 0,
          biprojDehomog_inr_X_same 2 1,
          show (1 : Fin 4) = (2 : Fin 4).succAbove 1 from rfl,
          biprojDehomog_inl_X_succAbove 2 1 1,
          show (0 : Fin 2) = (1 : Fin 2).succAbove 0 from rfl,
          biprojDehomog_inr_X_succAbove 2 1 0]
        ring
      change MvPolynomial.eval _ (MvPolynomial.pderiv (Sum.inl 0)
        (biprojDehomog (2 : Fin 4) (1 : Fin 2) (blowupEqs FX_P3 FY_line (Sum.inr (0, 1))))) ≠ 0
      rw [hd, map_sub, MvPolynomial.pderiv_mul,
        MvPolynomial.pderiv_X, MvPolynomial.pderiv_X, MvPolynomial.pderiv_X]
      simp
    · -- i = 3, j = 0: dehomog = X 0 * Y 0 - X 1 * 1
      refine ⟨Sum.inl 1, ?_⟩
      have hd : biprojDehomog (3 : Fin 4) (0 : Fin 2) (blowupEqs FX_P3 FY_line (Sum.inr (0, 1))) =
          MvPolynomial.X (Sum.inl 0) * MvPolynomial.X (Sum.inr 0) - MvPolynomial.X (Sum.inl 1) := by
        rw [hEq, biprojDehomog_sub, biprojDehomog_mul, biprojDehomog_mul,
          show (0 : Fin 4) = (3 : Fin 4).succAbove 0 from rfl,
          biprojDehomog_inl_X_succAbove 3 0 0,
          show (1 : Fin 2) = (0 : Fin 2).succAbove 0 from rfl,
          biprojDehomog_inr_X_succAbove 3 0 0,
          show (1 : Fin 4) = (3 : Fin 4).succAbove 1 from rfl,
          biprojDehomog_inl_X_succAbove 3 0 1,
          biprojDehomog_inr_X_same 3 0]
        ring
      change MvPolynomial.eval _ (MvPolynomial.pderiv (Sum.inl 1)
        (biprojDehomog (3 : Fin 4) (0 : Fin 2) (blowupEqs FX_P3 FY_line (Sum.inr (0, 1))))) ≠ 0
      rw [hd, map_sub, MvPolynomial.pderiv_mul,
        MvPolynomial.pderiv_X, MvPolynomial.pderiv_X, MvPolynomial.pderiv_X]
      simp
    · -- i = 3, j = 1: dehomog = X 0 * 1 - X 1 * Y 0
      refine ⟨Sum.inl 0, ?_⟩
      have hd : biprojDehomog (3 : Fin 4) (1 : Fin 2) (blowupEqs FX_P3 FY_line (Sum.inr (0, 1))) =
          MvPolynomial.X (Sum.inl 0) - MvPolynomial.X (Sum.inl 1) * MvPolynomial.X (Sum.inr 0) := by
        rw [hEq, biprojDehomog_sub, biprojDehomog_mul, biprojDehomog_mul,
          show (0 : Fin 4) = (3 : Fin 4).succAbove 0 from rfl,
          biprojDehomog_inl_X_succAbove 3 1 0,
          biprojDehomog_inr_X_same 3 1,
          show (1 : Fin 4) = (3 : Fin 4).succAbove 1 from rfl,
          biprojDehomog_inl_X_succAbove 3 1 1,
          show (0 : Fin 2) = (1 : Fin 2).succAbove 0 from rfl,
          biprojDehomog_inr_X_succAbove 3 1 0]
        ring
      change MvPolynomial.eval _ (MvPolynomial.pderiv (Sum.inl 0)
        (biprojDehomog (3 : Fin 4) (1 : Fin 2) (blowupEqs FX_P3 FY_line (Sum.inr (0, 1))))) ≠ 0
      rw [hd, map_sub, MvPolynomial.pderiv_mul,
        MvPolynomial.pderiv_X, MvPolynomial.pderiv_X, MvPolynomial.pderiv_X]
      simp
  exact matrix_rank_eq_one_of_row_smul _ c v hM hc hv

lemma isSmoothBlowup_BlLineP3 : IsSmoothBlowup 3 1 FX_P3 FY_line := by
  refine ⟨le_refl 1, le_refl 1, ?_, by omega, ?_, ?_, ?_⟩
  · intro j; fin_cases j
    · exact MvPolynomial.isHomogeneous_X ℂ 0
    · exact MvPolynomial.isHomogeneous_X ℂ 1
  · intro p hp i j hi hj
    exact blLineP3_jacobian_rank p hp i j hi hj
  · intro x hx hnot
    have hne : ![x.rep 0, x.rep 1] ≠ (0 : Fin 2 → ℂ) := by
      intro hz
      apply hnot
      refine ⟨hx, fun j => ?_⟩
      fin_cases j
      · simpa [FY_line] using congrFun hz 0
      · simpa [FY_line] using congrFun hz 1
    refine ⟨Projectivization.mk ℂ ![x.rep 0, x.rep 1] hne, ?_, ?_⟩
    · refine ⟨hx, fun j₁ j₂ => ?_⟩
      rcases mk_rep_eq_smul ![x.rep 0, x.rep 1] hne with ⟨a, ha⟩
      fin_cases j₁ <;> fin_cases j₂ <;> simp [FY_line, ha] <;> ring
    · intro y hy
      have hinc : x.rep 0 * y.rep 1 = x.rep 1 * y.rep 0 := by
        simpa [BlowupSet, FY_line] using hy.2 0 1
      rw [← Projectivization.mk_rep y, Projectivization.mk_eq_mk_iff']
      by_cases h0 : x.rep 0 ≠ 0
      · refine ⟨y.rep 0 / x.rep 0, ?_⟩
        ext j; fin_cases j
        · simp [div_mul_cancel₀ _ h0]
        · change (y.rep 0 / x.rep 0) * x.rep 1 = y.rep 1
          field_simp [h0]
          rw [mul_comm (y.rep 0), ← hinc, mul_comm]
      · have h0' : x.rep 0 = 0 := not_ne_iff.mp h0
        have h1 : x.rep 1 ≠ 0 := by
          intro h1'; apply hne; ext j; fin_cases j <;> simp [h0', h1']
        refine ⟨y.rep 1 / x.rep 1, ?_⟩
        ext j; fin_cases j
        · change (y.rep 1 / x.rep 1) * x.rep 0 = y.rep 0
          rw [h0', mul_zero]
          have : x.rep 1 * y.rep 0 = 0 := by rw [← hinc, h0', zero_mul]
          exact ((mul_eq_zero.mp this).resolve_left h1).symm
        · simp [div_mul_cancel₀ _ h1]
  · intro p hp
    have hx0 : p.1.rep 0 = 0 := by simpa [ExceptionalSet, CenterSet, FY_line] using hp.2.2 0
    have hx1 : p.1.rep 1 = 0 := by simpa [ExceptionalSet, CenterSet, FY_line] using hp.2.2 1
    have h23 : p.1.rep 2 ≠ 0 ∨ p.1.rep 3 ≠ 0 := by
      by_contra h
      push Not at h
      apply Projectivization.rep_nonzero p.1
      ext r; fin_cases r <;> simp [hx0, hx1, h.1, h.2]
    have hvne : ∀ t : ℂ, ![t * p.2.rep 0, t * p.2.rep 1, p.1.rep 2, p.1.rep 3] ≠ 0 := by
      intro t hz
      rcases h23 with h2 | h3
      · exact h2 (congrFun hz 2)
      · exact h3 (congrFun hz 3)
    let γ : ℂ → ProjSpace 3 × ProjSpace 1 := fun t =>
      (Projectivization.mk ℂ ![t * p.2.rep 0, t * p.2.rep 1, p.1.rep 2, p.1.rep 3] (hvne t), p.2)
    refine ⟨γ, ?_, ?_, ?_⟩
    · intro t ht
      refine ⟨⟨fun r => Fin.elim0 r, fun j₁ j₂ => ?_⟩, ?_⟩
      · rcases mk_rep_eq_smul _ (hvne t) with ⟨a, ha⟩
        fin_cases j₁ <;> fin_cases j₂ <;> simp [γ, FY_line, ha] <;> ring
      · intro hE
        rcases mk_rep_eq_smul _ (hvne t) with ⟨a, ha⟩
        have hz0 : (a : ℂ) * (t * p.2.rep 0) = 0 := by
          simpa [γ, ExceptionalSet, CenterSet, FY_line, ha] using hE.2.2 0
        have hz1 : (a : ℂ) * (t * p.2.rep 1) = 0 := by
          simpa [γ, ExceptionalSet, CenterSet, FY_line, ha] using hE.2.2 1
        have hpy0 : p.2.rep 0 = 0 :=
          (mul_eq_zero.mp ((mul_eq_zero.mp hz0).resolve_left a.ne_zero)).resolve_left ht
        have hpy1 : p.2.rep 1 = 0 :=
          (mul_eq_zero.mp ((mul_eq_zero.mp hz1).resolve_left a.ne_zero)).resolve_left ht
        apply Projectivization.rep_nonzero p.2
        ext s; fin_cases s <;> simp [hpy0, hpy1]
    · refine Prod.ext ?_ rfl
      dsimp only [γ]
      conv_rhs => rw [← Projectivization.mk_rep p.1]
      rw [Projectivization.mk_eq_mk_iff']
      refine ⟨1, ?_⟩
      ext r; fin_cases r <;> simp [hx0, hx1]
    · intro i j hi _
      refine ⟨fun r => ?_, fun _ => continuousAt_const⟩
      have hi0 : i ≠ 0 := fun h => hi (h ▸ hx0)
      have hi1 : i ≠ 1 := fun h => hi (h ▸ hx1)
      have hfun : (fun t => chartCoord i (γ t).1 r) =
          fun t => (![t * p.2.rep 0, t * p.2.rep 1, p.1.rep 2, p.1.rep 3] r) / p.1.rep i := by
        ext t
        simp only [γ, chartCoord_mk]
        fin_cases i
        · exact absurd rfl hi0
        · exact absurd rfl hi1
        · rfl
        · rfl
      rw [hfun]
      fin_cases r
      · exact ((continuous_id.mul continuous_const).div_const _).continuousAt
      · exact ((continuous_id.mul continuous_const).div_const _).continuousAt
      · exact continuousAt_const
      · exact continuousAt_const

lemma curveAB_P_hom (a : ℕ) :
    ∀ i : Fin 4, (![0, 0, (MvPolynomial.X 0) ^ a, (MvPolynomial.X 1) ^ a] i :
      MvPolynomial (Fin 2) ℂ).IsHomogeneous a := by
  intro i
  fin_cases i
  · exact MvPolynomial.isHomogeneous_zero (Fin 2) ℂ a
  · exact MvPolynomial.isHomogeneous_zero (Fin 2) ℂ a
  · have h := (MvPolynomial.isHomogeneous_X ℂ (0 : Fin 2)).pow a; rwa [one_mul] at h
  · have h := (MvPolynomial.isHomogeneous_X ℂ (1 : Fin 2)).pow a; rwa [one_mul] at h

lemma curveAB_Q_hom (b : ℕ) :
    ∀ j : Fin 2, (![(MvPolynomial.X 0) ^ b, (MvPolynomial.X 1) ^ b] j :
      MvPolynomial (Fin 2) ℂ).IsHomogeneous b := by
  intro j
  fin_cases j
  · have h := (MvPolynomial.isHomogeneous_X ℂ (0 : Fin 2)).pow b; rwa [one_mul] at h
  · have h := (MvPolynomial.isHomogeneous_X ℂ (1 : Fin 2)).pow b; rwa [one_mul] at h

lemma curveAB_P_nw (a : ℕ) (p : ProjSpace 1) :
    ∃ i : Fin 4, MvPolynomial.eval p.rep
      (![0, 0, (MvPolynomial.X 0) ^ a, (MvPolynomial.X 1) ^ a] i) ≠ 0 := by
  by_cases h0 : p.rep 0 ≠ 0
  · exact ⟨2, by simp [pow_ne_zero a h0]⟩
  · have h1 : p.rep 1 ≠ 0 := by
      intro h1'
      apply Projectivization.rep_nonzero p
      ext r; fin_cases r
      · exact not_ne_iff.mp h0
      · exact h1'
    exact ⟨3, by simp [pow_ne_zero a h1]⟩

lemma curveAB_Q_nw (b : ℕ) (p : ProjSpace 1) :
    ∃ j : Fin 2, MvPolynomial.eval p.rep
      (![(MvPolynomial.X 0) ^ b, (MvPolynomial.X 1) ^ b] j) ≠ 0 := by
  by_cases h0 : p.rep 0 ≠ 0
  · exact ⟨0, by simp [pow_ne_zero b h0]⟩
  · have h1 : p.rep 1 ≠ 0 := by
      intro h1'
      apply Projectivization.rep_nonzero p
      ext r; fin_cases r
      · exact not_ne_iff.mp h0
      · exact h1'
    exact ⟨1, by simp [pow_ne_zero b h1]⟩

/-- The rational curve `C_{a,b} : [u : v] ↦ ([0 : 0 : u^a : v^a], [u^b : v^b])` inside `E`. -/
noncomputable def curveAB (a b : ℕ) : Proj1Morphism 3 1 :=
  { deg1 := a
    deg2 := b
    P := ![0, 0, (MvPolynomial.X 0) ^ a, (MvPolynomial.X 1) ^ a]
    Q := ![(MvPolynomial.X 0) ^ b, (MvPolynomial.X 1) ^ b]
    hP_hom := curveAB_P_hom a
    hQ_hom := curveAB_Q_hom b
    hP_nw := curveAB_P_nw a
    hQ_nw := curveAB_Q_nw b }

lemma curveAB_mem_exceptional (a b : ℕ) (p : ProjSpace 1) :
    (curveAB a b).eval p ∈ ExceptionalSet FX_P3 FY_line := by
  simp only [ExceptionalSet, BlowupSet, CenterSet, ProjZeroSet, Set.mem_ofPred_eq,
    Proj1Morphism.eval, curveAB, FY_line]
  rcases mk_rep_eq_smul (fun i => MvPolynomial.eval p.rep
      (![0, 0, (MvPolynomial.X 0) ^ a, (MvPolynomial.X 1) ^ a] i))
      (fun h => let ⟨i, hi⟩ := curveAB_P_nw a p; hi (congrFun h i)) with ⟨c, hc⟩
  refine ⟨⟨fun r => Fin.elim0 r, fun j₁ j₂ => ?_⟩, fun r => Fin.elim0 r, fun j => ?_⟩
  · fin_cases j₁ <;> fin_cases j₂ <;> simp [hc]
  · fin_cases j <;> simp [hc]

lemma curveAB_eval_P2 (a b : ℕ) (p : ProjSpace 1) :
    MvPolynomial.eval p.rep ((curveAB a b).P 2) = (p.rep 0) ^ a := by
  change MvPolynomial.eval p.rep ((MvPolynomial.X 0) ^ a) = (p.rep 0) ^ a
  simp

lemma curveAB_eval_P3 (a b : ℕ) (p : ProjSpace 1) :
    MvPolynomial.eval p.rep ((curveAB a b).P 3) = (p.rep 1) ^ a := by
  change MvPolynomial.eval p.rep ((MvPolynomial.X 1) ^ a) = (p.rep 1) ^ a
  simp

lemma curveAB_eval_Q0 (a b : ℕ) (p : ProjSpace 1) :
    MvPolynomial.eval p.rep ((curveAB a b).Q 0) = (p.rep 0) ^ b := by
  change MvPolynomial.eval p.rep ((MvPolynomial.X 0) ^ b) = (p.rep 0) ^ b
  simp

lemma curveAB_eval_Q1 (a b : ℕ) (p : ProjSpace 1) :
    MvPolynomial.eval p.rep ((curveAB a b).Q 1) = (p.rep 1) ^ b := by
  change MvPolynomial.eval p.rep ((MvPolynomial.X 1) ^ b) = (p.rep 1) ^ b
  simp

lemma curveAB_range_eq_center (a b : ℕ) (ha : 1 ≤ a) :
    Set.range (fun p => ((curveAB a b).eval p).1) = CenterSet FX_P3 FY_line := by
  ext x
  constructor
  · rintro ⟨p, rfl⟩
    exact (curveAB_mem_exceptional a b p).2
  · intro hx
    have hx0 : x.rep 0 = 0 := by simpa [CenterSet, FY_line] using hx.2 0
    have hx1 : x.rep 1 = 0 := by simpa [CenterSet, FY_line] using hx.2 1
    by_cases h2 : x.rep 2 = 0
    · have h3 : x.rep 3 ≠ 0 := by
        intro h3'
        apply Projectivization.rep_nonzero x
        ext r; fin_cases r <;> simp [hx0, hx1, h2, h3']
      refine ⟨eP1 none, ?_⟩
      simp only [Proj1Morphism.eval]
      conv_rhs => rw [← Projectivization.mk_rep x]
      rw [Projectivization.mk_eq_mk_iff']
      rcases mk_rep_eq_smul ![0, (1 : ℂ)] (fun h => one_ne_zero (congrFun h 1)) with ⟨c, hc⟩
      have hrep : (eP1 none).rep = (c : ℂ) • ![0, (1 : ℂ)] := hc
      have h0a : (0 : ℂ) ^ a = 0 := zero_pow (by omega)
      refine ⟨(c : ℂ) ^ a / x.rep 3, ?_⟩
      ext r; fin_cases r
      · change ((c : ℂ) ^ a / x.rep 3) * x.rep 0 = MvPolynomial.eval _ 0
        simp [hx0]
      · change ((c : ℂ) ^ a / x.rep 3) * x.rep 1 = MvPolynomial.eval _ 0
        simp [hx1]
      · change ((c : ℂ) ^ a / x.rep 3) * x.rep 2 = MvPolynomial.eval _ ((curveAB a b).P 2)
        rw [curveAB_eval_P2, hrep]; simp [h2, h0a]
      · change ((c : ℂ) ^ a / x.rep 3) * x.rep 3 = MvPolynomial.eval _ ((curveAB a b).P 3)
        rw [curveAB_eval_P3, hrep]; simp [div_mul_cancel₀ _ h3]
    · set z : ℂ := x.rep 3 / x.rep 2
      have hdeg : (Polynomial.X ^ a - Polynomial.C z).degree ≠ 0 := by
        rw [Polynomial.degree_X_pow_sub_C (by omega : 0 < a)]
        exact Nat.cast_ne_zero.mpr (by omega)
      rcases IsAlgClosed.exists_root _ hdeg with ⟨w, hw⟩
      have hwa : w ^ a = z := by
        have h := Polynomial.IsRoot.def.mp hw
        simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
          Polynomial.eval_C, sub_eq_zero] at h
        exact h
      refine ⟨eP1 (some w), ?_⟩
      simp only [Proj1Morphism.eval]
      conv_rhs => rw [← Projectivization.mk_rep x]
      rw [Projectivization.mk_eq_mk_iff']
      rcases mk_rep_eq_smul ![1, w] (fun h => one_ne_zero (congrFun h 0)) with ⟨c, hc⟩
      have hrep : (eP1 (some w)).rep = (c : ℂ) • ![1, w] := hc
      refine ⟨(c : ℂ) ^ a / x.rep 2, ?_⟩
      ext r; fin_cases r
      · change ((c : ℂ) ^ a / x.rep 2) * x.rep 0 = MvPolynomial.eval _ 0
        simp [hx0]
      · change ((c : ℂ) ^ a / x.rep 2) * x.rep 1 = MvPolynomial.eval _ 0
        simp [hx1]
      · change ((c : ℂ) ^ a / x.rep 2) * x.rep 2 = MvPolynomial.eval _ ((curveAB a b).P 2)
        rw [curveAB_eval_P2, hrep]; simp [div_mul_cancel₀ _ h2]
      · change ((c : ℂ) ^ a / x.rep 2) * x.rep 3 = MvPolynomial.eval _ ((curveAB a b).P 3)
        rw [curveAB_eval_P3, hrep]
        simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_one, Matrix.cons_val_zero,
          mul_pow, hwa, z]
        field_simp [h2]

lemma curveAB_not_contracted (a b : ℕ) (ha : 1 ≤ a) :
    ∃ p₁ p₂ : ProjSpace 1, ((curveAB a b).eval p₁).1 ≠ ((curveAB a b).eval p₂).1 := by
  refine ⟨eP1 none, eP1 (some 0), fun heq => ?_⟩
  simp only [Proj1Morphism.eval] at heq
  rw [Projectivization.mk_eq_mk_iff'] at heq
  rcases heq with ⟨c, hc⟩
  rcases mk_rep_eq_smul ![0, (1 : ℂ)] (fun h => one_ne_zero (congrFun h 1)) with ⟨c1, hc1⟩
  rcases mk_rep_eq_smul ![1, (0 : ℂ)] (fun h => one_ne_zero (congrFun h 0)) with ⟨c2, hc2⟩
  have hrep1 : (eP1 none).rep = (c1 : ℂ) • ![0, (1 : ℂ)] := hc1
  have hrep2 : (eP1 (some 0)).rep = (c2 : ℂ) • ![1, (0 : ℂ)] := hc2
  have h3 := congrFun hc 3
  have h0a : (0 : ℂ) ^ a = 0 := zero_pow (by omega)
  dsimp only [Pi.smul_apply, smul_eq_mul] at h3
  rw [curveAB_eval_P3, curveAB_eval_P3, hrep1, hrep2] at h3
  simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_one, Matrix.cons_val_zero,
    mul_zero, mul_one, h0a] at h3
  exact pow_ne_zero a c1.ne_zero h3.symm

lemma curveAB_smooth_embedding_of_one (a b : ℕ) (h1 : a = 1 ∨ b = 1) :
    (curveAB a b).IsSmoothEmbedding := by
  constructor
  · intro p₁ p₂ heq
    rcases h1 with rfl | rfl
    · have hfst := congrArg Prod.fst heq
      simp only [Proj1Morphism.eval] at hfst
      rw [Projectivization.mk_eq_mk_iff'] at hfst
      rcases hfst with ⟨c, hc⟩
      have hc0 := congrFun hc 2
      have hc1 := congrFun hc 3
      simp only [Pi.smul_apply, smul_eq_mul, curveAB_eval_P2, curveAB_eval_P3,
        pow_one] at hc0 hc1
      rw [← Projectivization.mk_rep p₁, ← Projectivization.mk_rep p₂,
        Projectivization.mk_eq_mk_iff']
      refine ⟨c, ?_⟩
      ext r; fin_cases r
      · exact hc0
      · exact hc1
    · have hsnd := congrArg Prod.snd heq
      simp only [Proj1Morphism.eval] at hsnd
      rw [Projectivization.mk_eq_mk_iff'] at hsnd
      rcases hsnd with ⟨c, hc⟩
      have hc0 := congrFun hc 0
      have hc1 := congrFun hc 1
      simp only [Pi.smul_apply, smul_eq_mul, curveAB_eval_Q0, curveAB_eval_Q1,
        pow_one] at hc0 hc1
      rw [← Projectivization.mk_rep p₁, ← Projectivization.mk_rep p₂,
        Projectivization.mk_eq_mk_iff']
      refine ⟨c, ?_⟩
      ext r; fin_cases r
      · exact hc0
      · exact hc1
  · rcases h1 with rfl | rfl
    · constructor
      · intro t i j hi _
        left
        fin_cases i
        · simp [curveAB, aff0] at hi
        · simp [curveAB, aff0] at hi
        · exact ⟨3, by simp [curveAB, aff0]⟩
        · exact ⟨2, by simp [curveAB, aff0]⟩
      · intro i j hi _
        left
        fin_cases i
        · simp [curveAB, aff1] at hi
        · simp [curveAB, aff1] at hi
        · simp [curveAB, aff1] at hi
        · exact ⟨2, by simp [curveAB, aff1]⟩
    · constructor
      · intro t i j _ hj
        right
        fin_cases j
        · exact ⟨1, by simp [curveAB, aff0]⟩
        · exact ⟨0, by simp [curveAB, aff0]⟩
      · intro i j _ hj
        right
        fin_cases j
        · simp [curveAB, aff1] at hj
        · exact ⟨0, by simp [curveAB, aff1]⟩

lemma exists_every_int_intersection :
    ∃ (n kX kY m dimX dimY d : ℕ)
      (FX : Fin kX → MvPolynomial (Fin (n + 1)) ℂ)
      (FY : Fin kY → MvPolynomial (Fin (n + 1)) ℂ)
      (g : Fin (m + 1) → MvPolynomial (Fin (n + 1)) ℂ),
      IsSmoothProjVariety dimX FX ∧
      IsSmoothProjVariety dimY FY ∧
      CenterSet FX g = ProjZeroSet FY ∧
      dimY + 2 ≤ dimX ∧
      IsSmoothBlowup dimX d FX g ∧
      ∀ k : ℤ, ∃ γ : Proj1Morphism n m,
        (∀ p, γ.eval p ∈ ExceptionalSet FX g) ∧
        γ.IsSmoothEmbedding ∧
        Set.range (fun p => (γ.eval p).1) = CenterSet FX g ∧
        (∃ p₁ p₂ : ProjSpace 1, (γ.eval p₁).1 ≠ (γ.eval p₂).1) ∧
        HasIntersectionNumber γ d k := by
  refine ⟨3, 0, 2, 1, 3, 1, 1, FX_P3, FY_line, FY_line,
    isSmooth_P3, isSmooth_line, ?_, by omega, isSmoothBlowup_BlLineP3, ?_⟩
  · ext x
    simp [CenterSet, ProjZeroSet, FX_P3]
  · intro k
    by_cases hk : k ≤ 1
    · set b : ℕ := (1 - k).toNat
      refine ⟨curveAB 1 b,
        curveAB_mem_exceptional 1 b,
        curveAB_smooth_embedding_of_one 1 b (Or.inl rfl),
        curveAB_range_eq_center 1 b (le_refl 1),
        curveAB_not_contracted 1 b (le_refl 1), ?_⟩
      have hform :=
        intersection_formula_and_well_defined 3 1 1 (curveAB 1 b) (le_refl 1) (le_refl 1)
      have hkeq : ((1 : ℕ) : ℤ) * ((curveAB 1 b).deg1 : ℤ) - ((curveAB 1 b).deg2 : ℤ) = k := by
        simp only [curveAB]
        omega
      rwa [hkeq] at hform
    · set a : ℕ := (k + 1).toNat
      have ha : 1 ≤ a := by omega
      refine ⟨curveAB a 1,
        curveAB_mem_exceptional a 1,
        curveAB_smooth_embedding_of_one a 1 (Or.inr rfl),
        curveAB_range_eq_center a 1 ha,
        curveAB_not_contracted a 1 ha, ?_⟩
      have hform :=
        intersection_formula_and_well_defined 3 1 1 (curveAB a 1) (le_refl 1) (le_refl 1)
      have hkeq : ((1 : ℕ) : ℤ) * ((curveAB a 1).deg1 : ℤ) - ((curveAB a 1).deg2 : ℤ) = k := by
        simp only [curveAB]
        omega
      rwa [hkeq] at hform

end Proof

end OMA.S_mo_143976

theorem OMA.solution : type_of% @OMA.S_mo_143976.main :=
  ⟨OMA.S_mo_143976.exists_every_int_intersection,
   OMA.S_mo_143976.intersection_formula_and_well_defined,
   OMA.S_mo_143976.contracted_curve_neg_intersection,
   OMA.S_mo_143976.normal_bundle_lift_iff⟩
