import OMAStatements.S_mo_396196

open MeasureTheory Filter Topology
open scoped NNReal ENNReal

namespace Mo396196Proof

open OMA.S_mo_396196

/-! ### Section 1: Homogeneity, dilations, and polynomiality -/

private def dilCLM {n : ℕ} (α : Fin n → ℕ) (t : ℝ) : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) :=
  ContinuousLinearMap.pi fun i => (t ^ α i) • ContinuousLinearMap.proj (R := ℝ) i

private lemma dilCLM_apply {n : ℕ} (α : Fin n → ℕ) (t : ℝ) (x : Fin n → ℝ) :
    dilCLM α t x = dilation α t x := by
  ext i
  simp [dilCLM, dilation]

private lemma hasFDerivAt_dilation {n : ℕ} (α : Fin n → ℕ) (t : ℝ) (x : Fin n → ℝ) :
    HasFDerivAt (dilation α t) (dilCLM α t) x := by
  have h : dilation α t = dilCLM α t := funext (fun y => (dilCLM_apply α t y).symm)
  rw [h]
  exact (dilCLM α t).hasFDerivAt

private lemma tendsto_dilation_zero {n : ℕ} {α : Fin n → ℕ} (hα : ∀ i, 1 ≤ α i) (x : Fin n → ℝ) :
    Tendsto (fun t : ℝ => dilation α t x) (𝓝[>] 0) (𝓝 0) := by
  rw [tendsto_pi_nhds]
  intro i
  have hne : α i ≠ 0 := by have := hα i; omega
  have hpow : Tendsto (fun t : ℝ => t ^ α i) (𝓝[>] 0) (𝓝 (0 ^ α i)) :=
    (continuous_pow (α i)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  rw [zero_pow hne] at hpow
  simpa [dilation] using hpow.mul_const (x i)

private def IsHomogFn {n : ℕ} (α : Fin n → ℕ) (k : ℕ) (g : (Fin n → ℝ) → ℝ) : Prop :=
  ∀ t : ℝ, 0 < t → ∀ x, g (dilation α t x) = t ^ k * g x

private lemma isHomogFn_const_of_zero {n : ℕ} {α : Fin n → ℕ} {g : (Fin n → ℝ) → ℝ}
    (hα : ∀ i, 1 ≤ α i) (hg : Continuous g) (hh : IsHomogFn α 0 g) (x : Fin n → ℝ) :
    g x = g 0 := by
  have h1 : Tendsto (fun t : ℝ => g (dilation α t x)) (𝓝[>] 0) (𝓝 (g 0)) :=
    hg.continuousAt.tendsto.comp (tendsto_dilation_zero hα x)
  have h2 : Tendsto (fun _ : ℝ => g x) (𝓝[>] 0) (𝓝 (g x)) := tendsto_const_nhds
  have heq : (fun t : ℝ => g (dilation α t x)) =ᶠ[𝓝[>] 0] (fun _ : ℝ => g x) := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    simpa using hh t ht x
  exact tendsto_nhds_unique (h2.congr' heq.symm) h1

private lemma isHomogFn_fderiv {n : ℕ} {α : Fin n → ℕ} {k : ℕ} {g : (Fin n → ℝ) → ℝ}
    (hg : Differentiable ℝ g) (hh : IsHomogFn α k g) {t : ℝ} (ht : 0 < t)
    (x : Fin n → ℝ) (l : Fin n) :
    t ^ α l * fderiv ℝ g (dilation α t x) (Pi.single l 1) =
      t ^ k * fderiv ℝ g x (Pi.single l 1) := by
  have hfun : (fun y => g (dilation α t y)) = (fun y => t ^ k * g y) := funext (hh t ht)
  have hL : HasFDerivAt (fun y => g (dilation α t y))
      ((fderiv ℝ g (dilation α t x)).comp (dilCLM α t)) x :=
    (hg (dilation α t x)).hasFDerivAt.comp x (hasFDerivAt_dilation α t x)
  have hR : HasFDerivAt (fun y => t ^ k * g y) (t ^ k • fderiv ℝ g x) x :=
    (hg x).hasFDerivAt.const_mul (t ^ k)
  rw [hfun] at hL
  have heq := congrArg (fun L => L (Pi.single l 1)) (hL.unique hR)
  have hsingle : dilCLM α t (Pi.single l 1) = (t ^ α l) • Pi.single l 1 := by
    ext i
    by_cases hi : i = l
    · subst hi; simp [dilCLM]
    · simp [dilCLM, Pi.single_eq_of_ne hi]
  simpa [ContinuousLinearMap.comp_apply, hsingle, map_smul, smul_eq_mul] using heq

private lemma isHomogFn_pderiv_zero_of_lt {n : ℕ} {α : Fin n → ℕ} {k : ℕ} {g : (Fin n → ℝ) → ℝ}
    (hα : ∀ i, 1 ≤ α i) (hg : ContDiff ℝ (⊤ : ℕ∞) g) (hh : IsHomogFn α k g) {l : Fin n}
    (hl : k < α l) (x : Fin n → ℝ) :
    fderiv ℝ g x (Pi.single l 1) = 0 := by
  have hcont : Continuous (fun y => fderiv ℝ g y (Pi.single l 1)) :=
    (hg.continuous_fderiv (by simp)).clm_apply continuous_const
  have h1 : Tendsto (fun t : ℝ => t ^ (α l - k) * fderiv ℝ g (dilation α t x) (Pi.single l 1))
      (𝓝[>] 0) (𝓝 (0 * fderiv ℝ g 0 (Pi.single l 1))) := by
    have hpow : Tendsto (fun t : ℝ => t ^ (α l - k)) (𝓝[>] 0) (𝓝 (0 ^ (α l - k))) :=
      (continuous_pow (α l - k)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    rw [zero_pow (by omega)] at hpow
    exact hpow.mul (hcont.continuousAt.tendsto.comp (tendsto_dilation_zero hα x))
  rw [zero_mul] at h1
  have heq : (fun t : ℝ => t ^ (α l - k) * fderiv ℝ g (dilation α t x) (Pi.single l 1)) =ᶠ[𝓝[>] 0]
      (fun _ : ℝ => fderiv ℝ g x (Pi.single l 1)) := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hfd := isHomogFn_fderiv (hg.differentiable (by simp)) hh ht x l
    have htp : (0 : ℝ) < t ^ k := pow_pos ht k
    have hsplit : t ^ α l = t ^ k * t ^ (α l - k) := by rw [← pow_add, Nat.add_sub_of_le hl.le]
    rw [hsplit, mul_assoc] at hfd
    exact mul_left_cancel₀ htp.ne' hfd
  exact tendsto_nhds_unique (tendsto_const_nhds.congr' heq.symm) h1

private lemma isHomogFn_pderiv_homog {n : ℕ} {α : Fin n → ℕ} {k : ℕ} {g : (Fin n → ℝ) → ℝ}
    (hg : Differentiable ℝ g) (hh : IsHomogFn α k g) {l : Fin n} (hl : α l ≤ k) :
    IsHomogFn α (k - α l) (fun x => fderiv ℝ g x (Pi.single l 1)) := by
  intro t ht x
  have hfd := isHomogFn_fderiv hg hh ht x l
  have htp : (0 : ℝ) < t ^ α l := pow_pos ht (α l)
  have hsplit : t ^ k = t ^ α l * t ^ (k - α l) := by rw [← pow_add, Nat.add_sub_of_le hl]
  rw [hsplit, mul_assoc] at hfd
  exact mul_left_cancel₀ htp.ne' hfd

private lemma isHomogFn_euler {n : ℕ} {α : Fin n → ℕ} {k : ℕ} {g : (Fin n → ℝ) → ℝ}
    (hg : Differentiable ℝ g) (hh : IsHomogFn α k g) (x : Fin n → ℝ) :
    (k : ℝ) * g x = ∑ l : Fin n, (α l : ℝ) * x l * fderiv ℝ g x (Pi.single l 1) := by
  have hdil : HasDerivAt (fun t : ℝ => dilation α t x) (fun l => (α l : ℝ) * x l) 1 := by
    rw [hasDerivAt_pi]
    intro l
    have h1 := (hasDerivAt_pow (α l) (1 : ℝ)).mul_const (x l)
    simpa [dilation, one_pow] using h1
  have hdil1 : dilation α 1 x = x := by ext i; simp [dilation]
  have hL : HasDerivAt (fun t : ℝ => g (dilation α t x))
      (fderiv ℝ g x (fun l => (α l : ℝ) * x l)) 1 := by
    have h1 := (hg (dilation α 1 x)).hasFDerivAt.comp_hasDerivAt 1 hdil
    rw [hdil1] at h1
    exact h1
  have hR : HasDerivAt (fun t : ℝ => t ^ k * g x) ((k : ℝ) * g x) 1 := by
    simpa [one_pow] using (hasDerivAt_pow k (1 : ℝ)).mul_const (g x)
  have hev : (fun t : ℝ => g (dilation α t x)) =ᶠ[𝓝 (1 : ℝ)] (fun t : ℝ => t ^ k * g x) := by
    filter_upwards [Ioi_mem_nhds zero_lt_one] with t ht
    exact hh t ht x
  have heq : (k : ℝ) * g x = fderiv ℝ g x (fun l => (α l : ℝ) * x l) :=
    hR.unique (hL.congr_of_eventuallyEq hev.symm)
  rw [heq]
  have hv : (fun l => (α l : ℝ) * x l) = ∑ l : Fin n, ((α l : ℝ) * x l) • Pi.single l (1 : ℝ) := by
    ext i
    simp [Finset.sum_apply, Pi.single_apply]
  rw [hv, map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [map_smul, smul_eq_mul]

private lemma exists_mvPolynomial_of_isHomogFn {n : ℕ} {α : Fin n → ℕ} (hα : ∀ i, 1 ≤ α i) :
    ∀ (k : ℕ) (g : (Fin n → ℝ) → ℝ), ContDiff ℝ (⊤ : ℕ∞) g → IsHomogFn α k g →
      ∃ p : MvPolynomial (Fin n) ℝ,
        (∀ x, MvPolynomial.eval x p = g x) ∧ ∀ l ∈ p.vars, α l ≤ k := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro g hg hh
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · refine ⟨MvPolynomial.C (g 0), fun x => ?_, by simp⟩
      simpa using (isHomogFn_const_of_zero hα hg.continuous hh x).symm
    · have hex : ∀ l : Fin n, ∃ p : MvPolynomial (Fin n) ℝ,
          (∀ x, MvPolynomial.eval x p = fderiv ℝ g x (Pi.single l 1)) ∧
          ∀ j ∈ p.vars, α j ≤ k := by
        intro l
        by_cases hl : α l ≤ k
        · have hgl : ContDiff ℝ (⊤ : ℕ∞) (fun x => fderiv ℝ g x (Pi.single l 1)) :=
            (hg.fderiv_right (by simp)).clm_apply contDiff_const
          have hhl := isHomogFn_pderiv_homog (hg.differentiable (by simp)) hh hl
          have hlt : k - α l < k := Nat.sub_lt hk (hα l)
          obtain ⟨p, hp1, hp2⟩ := ih (k - α l) hlt _ hgl hhl
          exact ⟨p, hp1, fun j hj => le_trans (hp2 j hj) (Nat.sub_le k (α l))⟩
        · refine ⟨0, fun x => ?_, by simp⟩
          simpa using (isHomogFn_pderiv_zero_of_lt hα hg hh (not_le.mp hl) x).symm
      choose pl hpl_eval hpl_vars using hex
      let p : MvPolynomial (Fin n) ℝ :=
        MvPolynomial.C ((k : ℝ)⁻¹) *
          ∑ l ∈ Finset.univ.filter (fun l => α l ≤ k),
            MvPolynomial.C (α l : ℝ) * MvPolynomial.X l * pl l
      refine ⟨p, fun x => ?_, fun j hj => ?_⟩
      · have heul := isHomogFn_euler (hg.differentiable (by simp)) hh x
        have hsum : ∑ l : Fin n, (α l : ℝ) * x l * fderiv ℝ g x (Pi.single l 1) =
            ∑ l ∈ Finset.univ.filter (fun l => α l ≤ k),
              (α l : ℝ) * x l * fderiv ℝ g x (Pi.single l 1) := by
          symm
          apply Finset.sum_subset (Finset.filter_subset _ _)
          intro l _ hnot
          have hlt : k < α l := by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnot
            exact hnot
          rw [isHomogFn_pderiv_zero_of_lt hα hg hh hlt x, mul_zero]
        have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
        simp only [p, map_mul, MvPolynomial.eval_C, map_sum, MvPolynomial.eval_X, hpl_eval]
        rw [← hsum, ← heul, inv_mul_cancel_left₀ hk0]
      · have h1 := MvPolynomial.vars_mul _ _ hj
        simp only [MvPolynomial.vars_C, Finset.empty_union] at h1
        have h2 := MvPolynomial.vars_sum_subset _ _ h1
        simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and] at h2
        obtain ⟨l, hlk, hjl⟩ := h2
        have h3 := MvPolynomial.vars_mul _ _ hjl
        simp only [Finset.mem_union] at h3
        rcases h3 with h3a | h3b
        · have h4 := MvPolynomial.vars_mul _ _ h3a
          simp only [MvPolynomial.vars_C, Finset.empty_union, MvPolynomial.vars_X,
            Finset.mem_singleton] at h4
          subst h4; exact hlk
        · exact hpl_vars l j h3b

/-! ### Section 2: Homogeneous vector fields, `BracketTree`, and `lieAlgebra` -/

private def IsHomogVF {n : ℕ} (α : Fin n → ℕ) (d : ℕ) (Y : (Fin n → ℝ) → Fin n → ℝ) : Prop :=
  ∀ t : ℝ, 0 < t → ∀ (x : Fin n → ℝ) (i : Fin n),
    t ^ d * Y (dilation α t x) i = t ^ α i * Y x i

private lemma isHomogVF_X {n m : ℕ} {X : Fin m → (Fin n → ℝ) → Fin n → ℝ} {α : Fin n → ℕ}
    (hHom : Homogeneous X α) (j : Fin m) : IsHomogVF α 1 (X j) := by
  intro t ht x i
  have h := hHom.2.2 t (fun y => y i) ht (contDiff_apply ℝ ℝ i) j x
  have hL : fderiv ℝ ((fun y : Fin n → ℝ => y i) ∘ dilation α t) x =
      (t ^ α i) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i := by
    let L : (Fin n → ℝ) →L[ℝ] ℝ :=
      (t ^ α i) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i
    have hfun : ((fun y : Fin n → ℝ => y i) ∘ dilation α t) = L := by
      ext y; simp [L, dilation]
    rw [hfun]
    exact L.hasFDerivAt.fderiv
  have hR : fderiv ℝ (fun y : Fin n → ℝ => y i) (dilation α t x) =
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).hasFDerivAt.fderiv
  rw [hL, hR] at h
  simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.proj_apply,
    smul_eq_mul, pow_one] at h ⊢
  exact h.symm

private lemma isHomogVF_zero {n : ℕ} (α : Fin n → ℕ) (d : ℕ) :
    IsHomogVF α d (0 : (Fin n → ℝ) → Fin n → ℝ) := by
  intro t _ x i; simp

private lemma isHomogVF_add {n : ℕ} {α : Fin n → ℕ} {d : ℕ} {Y Z : (Fin n → ℝ) → Fin n → ℝ}
    (hY : IsHomogVF α d Y) (hZ : IsHomogVF α d Z) : IsHomogVF α d (Y + Z) := by
  intro t ht x i
  simp only [Pi.add_apply, mul_add]
  rw [hY t ht x i, hZ t ht x i]

private lemma isHomogVF_smul {n : ℕ} {α : Fin n → ℕ} {d : ℕ} {Y : (Fin n → ℝ) → Fin n → ℝ}
    (c : ℝ) (hY : IsHomogVF α d Y) : IsHomogVF α d (c • Y) := by
  intro t ht x i
  simp only [Pi.smul_apply, smul_eq_mul]
  calc t ^ d * (c * Y (dilation α t x) i)
      = c * (t ^ d * Y (dilation α t x) i) := by ring
    _ = c * (t ^ α i * Y x i) := by rw [hY t ht x i]
    _ = t ^ α i * (c * Y x i) := by ring

private lemma isHomogVF_bracket {n : ℕ} {α : Fin n → ℕ} {d₁ d₂ : ℕ}
    {Y Z : (Fin n → ℝ) → Fin n → ℝ}
    (hYd : Differentiable ℝ Y) (hZd : Differentiable ℝ Z)
    (hY : IsHomogVF α d₁ Y) (hZ : IsHomogVF α d₂ Z) :
    IsHomogVF α (d₁ + d₂) (bracket Y Z) := by
  intro t ht x i
  have haux : ∀ {a b : ℕ} {U V : (Fin n → ℝ) → Fin n → ℝ},
      Differentiable ℝ V → IsHomogVF α a U → IsHomogVF α b V →
      t ^ (a + b) * fderiv ℝ V (dilation α t x) (U (dilation α t x)) i =
        t ^ α i * fderiv ℝ V x (U x) i := by
    intro a b U V hVd hU hV
    have hfun : (fun y => t ^ b • V (dilation α t y)) = (fun y => dilCLM α t (V y)) := by
      ext y j
      simpa [dilCLM, dilation, smul_eq_mul] using hV t ht y j
    have hL : HasFDerivAt (fun y => t ^ b • V (dilation α t y))
        (t ^ b • ((fderiv ℝ V (dilation α t x)).comp (dilCLM α t))) x :=
      ((hVd (dilation α t x)).hasFDerivAt.comp x (hasFDerivAt_dilation α t x)).const_smul (t ^ b)
    have hR : HasFDerivAt (fun y => dilCLM α t (V y))
        ((dilCLM α t).comp (fderiv ℝ V x)) x :=
      (dilCLM α t).hasFDerivAt.comp x (hVd x).hasFDerivAt
    rw [hfun] at hL
    have heq := congrArg (fun L => L (U x) i) (hL.unique hR)
    have hUx : dilCLM α t (U x) = t ^ a • U (dilation α t x) := by
      ext j
      simpa [dilCLM, dilation, smul_eq_mul] using (hU t ht x j).symm
    simp only [smul_apply, ContinuousLinearMap.comp_apply, Pi.smul_apply,
      smul_eq_mul, hUx, map_smul, dilCLM_apply, dilation] at heq
    calc t ^ (a + b) * fderiv ℝ V (dilation α t x) (U (dilation α t x)) i
        = t ^ b * (t ^ a * fderiv ℝ V (dilation α t x) (U (dilation α t x)) i) := by
            rw [pow_add]; ring
      _ = t ^ α i * fderiv ℝ V x (U x) i := heq
  simp only [bracket, Pi.sub_apply, mul_sub]
  rw [haux hZd hY hZ, add_comm d₁ d₂, haux hYd hZ hY]

private lemma isHomogVF_eq_zero_of_lt {n : ℕ} {α : Fin n → ℕ} {d : ℕ}
    {Y : (Fin n → ℝ) → Fin n → ℝ} (hα : ∀ i, 1 ≤ α i) (hYc : Continuous Y)
    (hY : IsHomogVF α d Y) {i : Fin n} (hi : α i < d) (x : Fin n → ℝ) : Y x i = 0 := by
  have hcont : Continuous (fun y => Y y i) := (continuous_apply i).comp hYc
  have h1 : Tendsto (fun t : ℝ => t ^ (d - α i) * Y (dilation α t x) i)
      (𝓝[>] 0) (𝓝 (0 * Y 0 i)) := by
    have hpow : Tendsto (fun t : ℝ => t ^ (d - α i)) (𝓝[>] 0) (𝓝 (0 ^ (d - α i))) :=
      (continuous_pow (d - α i)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    rw [zero_pow (by omega)] at hpow
    exact hpow.mul (hcont.continuousAt.tendsto.comp (tendsto_dilation_zero hα x))
  rw [zero_mul] at h1
  have heq : (fun t : ℝ => t ^ (d - α i) * Y (dilation α t x) i) =ᶠ[𝓝[>] 0] (fun _ => Y x i) := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have h := hY t ht x i
    have htp : (0 : ℝ) < t ^ α i := pow_pos ht (α i)
    have hsplit : t ^ d = t ^ α i * t ^ (d - α i) := by rw [← pow_add, Nat.add_sub_of_le hi.le]
    rw [hsplit, mul_assoc] at h
    exact mul_left_cancel₀ htp.ne' h
  exact tendsto_nhds_unique (tendsto_const_nhds.congr' heq.symm) h1

private lemma isHomogVF_const_of_eq {n : ℕ} {α : Fin n → ℕ} {d : ℕ}
    {Y : (Fin n → ℝ) → Fin n → ℝ} (hα : ∀ i, 1 ≤ α i) (hYc : Continuous Y)
    (hY : IsHomogVF α d Y) {i : Fin n} (hi : α i = d) (x : Fin n → ℝ) : Y x i = Y 0 i := by
  have hcont : Continuous (fun y => Y y i) := (continuous_apply i).comp hYc
  have h1 : Tendsto (fun t : ℝ => Y (dilation α t x) i) (𝓝[>] 0) (𝓝 (Y 0 i)) :=
    hcont.continuousAt.tendsto.comp (tendsto_dilation_zero hα x)
  have heq : (fun t : ℝ => Y (dilation α t x) i) =ᶠ[𝓝[>] 0] (fun _ => Y x i) := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have h := hY t ht x i
    rw [hi] at h
    exact mul_left_cancel₀ (pow_pos ht d).ne' h
  exact tendsto_nhds_unique (tendsto_const_nhds.congr' heq.symm) h1

private lemma isHomogVF_zero_at_zero_of_ne {n : ℕ} {α : Fin n → ℕ} {d : ℕ}
    {Y : (Fin n → ℝ) → Fin n → ℝ} (hY : IsHomogVF α d Y) {i : Fin n} (hi : α i ≠ d) :
    Y 0 i = 0 := by
  have h := hY 2 (by norm_num) 0 i
  have hdil0 : dilation α 2 0 = 0 := by ext j; simp [dilation]
  rw [hdil0] at h
  have hpow : (2 : ℝ) ^ d ≠ (2 : ℝ) ^ α i :=
    (pow_right_injective₀ (by norm_num : (0 : ℝ) < 2) (by norm_num)).ne hi.symm
  have hsub : ((2 : ℝ) ^ d - (2 : ℝ) ^ α i) * Y 0 i = 0 := by linarith
  exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hpow)

private lemma contDiff_bracket {n : ℕ} {Y Z : (Fin n → ℝ) → Fin n → ℝ}
    (hY : ContDiff ℝ (⊤ : ℕ∞) Y) (hZ : ContDiff ℝ (⊤ : ℕ∞) Z) :
    ContDiff ℝ (⊤ : ℕ∞) (bracket Y Z) := by
  unfold bracket
  exact ((hZ.fderiv_right (by simp)).clm_apply hY).sub ((hY.fderiv_right (by simp)).clm_apply hZ)

private inductive BracketTree (m : ℕ) : Type
  | leaf (j : Fin m) : BracketTree m
  | node (t₁ t₂ : BracketTree m) : BracketTree m

private def BracketTree.weight {m : ℕ} : BracketTree m → ℕ
  | .leaf _ => 1
  | .node t₁ t₂ => t₁.weight + t₂.weight

private lemma BracketTree.weight_pos {m : ℕ} (t : BracketTree m) : 1 ≤ t.weight := by
  induction t with
  | leaf _ => exact le_rfl
  | node t₁ t₂ ih₁ _ => simp only [weight]; omega

private noncomputable def BracketTree.eval {n m : ℕ}
    (X : Fin m → (Fin n → ℝ) → Fin n → ℝ) : BracketTree m → (Fin n → ℝ) → Fin n → ℝ
  | .leaf j => X j
  | .node t₁ t₂ => bracket (t₁.eval X) (t₂.eval X)

private lemma BracketTree.contDiff_eval {n m : ℕ} {X : Fin m → (Fin n → ℝ) → Fin n → ℝ}
    (hS : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (X j)) (t : BracketTree m) :
    ContDiff ℝ (⊤ : ℕ∞) (t.eval X) := by
  induction t with
  | leaf j => exact hS j
  | node t₁ t₂ ih₁ ih₂ => exact contDiff_bracket ih₁ ih₂

private lemma BracketTree.isHomogVF_eval {n m : ℕ} {X : Fin m → (Fin n → ℝ) → Fin n → ℝ}
    {α : Fin n → ℕ} (hS : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (X j)) (hHom : Homogeneous X α)
    (t : BracketTree m) : IsHomogVF α t.weight (t.eval X) := by
  induction t with
  | leaf j => exact isHomogVF_X hHom j
  | node t₁ t₂ ih₁ ih₂ =>
    exact isHomogVF_bracket ((t₁.contDiff_eval hS).differentiable (by simp))
      ((t₂.contDiff_eval hS).differentiable (by simp)) ih₁ ih₂

private lemma BracketTree.eval_mem_lieAlgebra {n m : ℕ} {X : Fin m → (Fin n → ℝ) → Fin n → ℝ}
    (t : BracketTree m) : t.eval X ∈ lieAlgebra X := by
  induction t with
  | leaf j =>
    exact Submodule.mem_sInf.mpr fun L hL => hL.1 j
  | node t₁ t₂ ih₁ ih₂ =>
    exact Submodule.mem_sInf.mpr fun L hL =>
      hL.2 _ (Submodule.mem_sInf.mp ih₁ L hL) _ (Submodule.mem_sInf.mp ih₂ L hL)

private lemma finite_trees_of_weight (m : ℕ) :
    ∀ d : ℕ, Set.Finite {t : BracketTree m | t.weight = d} := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    rcases d with _ | _ | d'
    · convert Set.finite_empty
      ext t; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      have := t.weight_pos; omega
    · refine (Set.finite_range BracketTree.leaf).subset ?_
      intro t ht
      cases t with
      | leaf j => exact ⟨j, rfl⟩
      | node t₁ t₂ =>
        simp only [Set.mem_ofPred_eq, BracketTree.weight] at ht
        have := t₁.weight_pos; have := t₂.weight_pos; omega
    · let S := ⋃ a ∈ Finset.Ioo 0 (d' + 2),
        (fun p : BracketTree m × BracketTree m => BracketTree.node p.1 p.2) ''
          ({t : BracketTree m | t.weight = a} ×ˢ {t : BracketTree m | t.weight = d' + 2 - a})
      have hS : S.Finite := by
        refine Set.Finite.biUnion (Finset.finite_toSet _) fun a ha => ?_
        simp only [Finset.mem_coe, Finset.mem_Ioo] at ha
        exact ((ih a ha.2).prod (ih (d' + 2 - a) (by omega))).image _
      refine hS.subset fun t ht => ?_
      cases t with
      | leaf j => simp [BracketTree.weight] at ht
      | node t₁ t₂ =>
        simp only [Set.mem_ofPred_eq, BracketTree.weight] at ht
        have h1 := t₁.weight_pos; have h2 := t₂.weight_pos
        simp only [S, Set.mem_iUnion, Finset.mem_Ioo, Set.mem_image,
          Set.mem_prod, Set.mem_ofPred_eq, Prod.exists]
        exact ⟨t₁.weight, ⟨by omega, by omega⟩, t₁, t₂, ⟨rfl, by omega⟩, rfl⟩

private lemma bracket_add_left {n : ℕ} {Y₁ Y₂ Z : (Fin n → ℝ) → Fin n → ℝ}
    (hY₁ : Differentiable ℝ Y₁) (hY₂ : Differentiable ℝ Y₂) :
    bracket (Y₁ + Y₂) Z = bracket Y₁ Z + bracket Y₂ Z := by
  ext x i
  simp only [bracket, Pi.add_apply, Pi.sub_apply, map_add,
    fderiv_add (hY₁ x) (hY₂ x), add_apply]
  ring

private lemma bracket_add_right {n : ℕ} {Y Z₁ Z₂ : (Fin n → ℝ) → Fin n → ℝ}
    (hZ₁ : Differentiable ℝ Z₁) (hZ₂ : Differentiable ℝ Z₂) :
    bracket Y (Z₁ + Z₂) = bracket Y Z₁ + bracket Y Z₂ := by
  ext x i
  simp only [bracket, Pi.add_apply, Pi.sub_apply, map_add,
    fderiv_add (hZ₁ x) (hZ₂ x), add_apply]
  ring

private lemma bracket_smul_left {n : ℕ} (c : ℝ) {Y Z : (Fin n → ℝ) → Fin n → ℝ}
    (hY : Differentiable ℝ Y) : bracket (c • Y) Z = c • bracket Y Z := by
  ext x i
  simp only [bracket, Pi.smul_apply, Pi.sub_apply, map_smul,
    fderiv_const_smul (hY x), smul_apply, smul_eq_mul]
  ring

private lemma bracket_smul_right {n : ℕ} (c : ℝ) {Y Z : (Fin n → ℝ) → Fin n → ℝ}
    (hZ : Differentiable ℝ Z) : bracket Y (c • Z) = c • bracket Y Z := by
  ext x i
  simp only [bracket, Pi.smul_apply, Pi.sub_apply, map_smul,
    fderiv_const_smul (hZ x), smul_apply, smul_eq_mul]
  ring

private lemma bracket_zero_left {n : ℕ} (Z : (Fin n → ℝ) → Fin n → ℝ) :
    bracket 0 Z = 0 := by
  ext x i; simp [bracket]

private lemma bracket_zero_right {n : ℕ} (Y : (Fin n → ℝ) → Fin n → ℝ) :
    bracket Y 0 = 0 := by
  ext x i; simp [bracket]

private lemma lieAlgebra_eq_span_range {n m : ℕ} {X : Fin m → (Fin n → ℝ) → Fin n → ℝ}
    (hS : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (X j)) :
    lieAlgebra X = Submodule.span ℝ (Set.range (BracketTree.eval X)) := by
  let L := Submodule.span ℝ (Set.range (BracketTree.eval X))
  have hsmooth : ∀ Y ∈ L, ContDiff ℝ (⊤ : ℕ∞) Y := by
    intro Y hY
    refine Submodule.span_induction ?_ contDiff_const (fun _ _ _ _ h1 h2 => h1.add h2)
      (fun c _ _ h1 => contDiff_const.smul h1) hY
    rintro _ ⟨t, rfl⟩
    exact t.contDiff_eval hS
  refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
  · apply sInf_le
    refine ⟨fun j => Submodule.subset_span ⟨.leaf j, rfl⟩, fun Y hY Z hZ => ?_⟩
    revert Z
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hY
    · rintro _ ⟨t₁, rfl⟩ Z hZ
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hZ
      · rintro _ ⟨t₂, rfl⟩
        exact Submodule.subset_span ⟨.node t₁ t₂, rfl⟩
      · rw [bracket_zero_right]; exact L.zero_mem
      · intro z₁ z₂ hz₁ hz₂ ih₁ ih₂
        rw [bracket_add_right ((hsmooth z₁ hz₁).differentiable (by simp))
          ((hsmooth z₂ hz₂).differentiable (by simp))]
        exact L.add_mem ih₁ ih₂
      · intro c z hz ih
        rw [bracket_smul_right c ((hsmooth z hz).differentiable (by simp))]
        exact L.smul_mem c ih
    · intro Z _; rw [bracket_zero_left]; exact L.zero_mem
    · intro y₁ y₂ hy₁ hy₂ ih₁ ih₂ Z hZ
      rw [bracket_add_left ((hsmooth y₁ hy₁).differentiable (by simp))
        ((hsmooth y₂ hy₂).differentiable (by simp))]
      exact L.add_mem (ih₁ Z hZ) (ih₂ Z hZ)
    · intro c y hy ih Z hZ
      rw [bracket_smul_left c ((hsmooth y hy).differentiable (by simp))]
      exact L.smul_mem c (ih Z hZ)
  · rintro _ ⟨t, rfl⟩
    exact t.eval_mem_lieAlgebra

private lemma exists_trees_det_ne_zero {n m : ℕ} {X : Fin m → (Fin n → ℝ) → Fin n → ℝ}
    {α : Fin n → ℕ} (hn : 1 ≤ n) (hS : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (X j))
    (hHom : Homogeneous X α) (hRank : RankConditionAtZero X)
    (hne : Module.finrank ℝ (lieAlgebra X) ≠ n) :
    ∃ (x₀ : Fin n → ℝ) (T : Fin n → BracketTree m),
      (∑ j : Fin n, (T j).weight) < (∑ i : Fin n, α i) ∧
      (Matrix.of fun i j => (T j).eval X x₀ i).det ≠ 0 := by
  classical
  have hα1 : ∀ i : Fin n, 1 ≤ α i := by
    intro i
    have h0 : α ⟨0, hn⟩ = 1 := hHom.2.1 ⟨0, hn⟩ rfl
    have hle : α ⟨0, hn⟩ ≤ α i := hHom.1 (Nat.zero_le i.val)
    omega
  let Dmax : ℕ := α ⟨n - 1, by omega⟩
  have hαle : ∀ i : Fin n, α i ≤ Dmax := fun i => hHom.1 (Nat.le_sub_one_of_lt i.isLt)
  let V : ℕ → Submodule ℝ ((Fin n → ℝ) → Fin n → ℝ) := fun d =>
    Submodule.span ℝ ((BracketTree.eval X) '' {t : BracketTree m | t.weight = d})
  have hV_smooth : ∀ d, ∀ Y ∈ V d, ContDiff ℝ (⊤ : ℕ∞) Y := by
    intro d Y hY
    refine Submodule.span_induction ?_ contDiff_const (fun _ _ _ _ h1 h2 => h1.add h2)
      (fun c _ _ h1 => contDiff_const.smul h1) hY
    rintro _ ⟨t, _, rfl⟩
    exact t.contDiff_eval hS
  have hV_hom : ∀ d, ∀ Y ∈ V d, IsHomogVF α d Y := by
    intro d Y hY
    refine Submodule.span_induction ?_ (isHomogVF_zero α d) (fun _ _ _ _ h1 h2 => isHomogVF_add h1 h2)
      (fun c _ _ h1 => isHomogVF_smul c h1) hY
    rintro _ ⟨t, ht, rfl⟩
    rw [← ht]
    exact t.isHomogVF_eval hS hHom
  have hV_top : ∀ d, Dmax < d → V d = ⊥ := by
    intro d hd
    rw [Submodule.eq_bot_iff]
    intro Y hY
    ext x i
    exact isHomogVF_eq_zero_of_lt hα1 (hV_smooth d Y hY).continuous (hV_hom d Y hY)
      (lt_of_le_of_lt (hαle i) hd) x
  have hlie_iSup : lieAlgebra X = ⨆ d ∈ Finset.Icc 1 Dmax, V d := by
    rw [lieAlgebra_eq_span_range hS]
    refine le_antisymm ?_ ?_
    · rw [Submodule.span_le]
      rintro _ ⟨t, rfl⟩
      by_cases htd : t.weight ≤ Dmax
      · exact Submodule.mem_iSup_of_mem t.weight
          (Submodule.mem_iSup_of_mem (Finset.mem_Icc.mpr ⟨t.weight_pos, htd⟩)
            (Submodule.subset_span ⟨t, rfl, rfl⟩))
      · have h0 : t.eval X = 0 := by
          have : t.eval X ∈ V t.weight := Submodule.subset_span ⟨t, rfl, rfl⟩
          rw [hV_top t.weight (not_le.mp htd)] at this
          exact this
        rw [h0]; exact Submodule.zero_mem _
    · refine iSup₂_le fun d _ => Submodule.span_le.mpr ?_
      rintro _ ⟨t, _, rfl⟩
      exact Submodule.subset_span ⟨t, rfl⟩
  have hV_fd : ∀ d, FiniteDimensional ℝ (V d) := fun d =>
    FiniteDimensional.span_of_finite ℝ ((finite_trees_of_weight m d).image _)
  have hlie_fd : FiniteDimensional ℝ (lieAlgebra X) := by
    rw [hlie_iSup]
    suffices ∀ s : Finset ℕ, FiniteDimensional ℝ (⨆ d ∈ s, V d : Submodule ℝ _) from this _
    intro s
    induction s using Finset.induction_on with
    | empty =>
      have hemp : (⨆ d ∈ (∅ : Finset ℕ), V d) = ⊥ := by simp
      rw [hemp]
      infer_instance
    | insert a s ha ih =>
      have hins : (⨆ d ∈ insert a s, V d) = V a ⊔ (⨆ d ∈ s, V d) := by
        refine le_antisymm ?_ ?_
        · refine iSup₂_le fun d hd => ?_
          rcases Finset.mem_insert.mp hd with rfl | hds
          · exact le_sup_left
          · exact le_sup_of_le_right (le_iSup₂ (f := fun d _ => V d) d hds)
        · refine sup_le (le_iSup₂ (f := fun d _ => V d) a (Finset.mem_insert_self a s)) ?_
          exact iSup₂_le fun d hd => le_iSup₂ (f := fun d _ => V d) d (Finset.mem_insert_of_mem hd)
      rw [hins]
      have : FiniteDimensional ℝ (V a) := hV_fd a
      have : FiniteDimensional ℝ (⨆ d ∈ s, V d : Submodule ℝ _) := ih
      infer_instance
  -- Evaluation at 0 is surjective onto Fin n → ℝ
  let ev0 : lieAlgebra X →ₗ[ℝ] (Fin n → ℝ) :=
    { toFun := fun Y => Y.1 0
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hrange : LinearMap.range ev0 = ⊤ := by
    rw [eq_top_iff, ← hRank, Submodule.span_le]
    rintro v ⟨Y, hY, rfl⟩
    exact ⟨⟨Y, hY⟩, rfl⟩
  have hker_ne : Module.finrank ℝ (LinearMap.ker ev0) ≠ 0 := by
    have hrk := LinearMap.finrank_range_add_finrank_ker ev0
    rw [hrange, finrank_top, Module.finrank_pi, Fintype.card_fin] at hrk
    omega
  obtain ⟨⟨Z, hZ_mem⟩, hZ0, hZne⟩ : ∃ Y : lieAlgebra X, ev0 Y = 0 ∧ Y ≠ 0 := by
    by_contra hall
    push Not at hall
    have hbot : LinearMap.ker ev0 = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro Y hY
      by_contra hYn
      exact hYn (hall Y hY)
    rw [hbot, finrank_bot] at hker_ne
    exact hker_ne rfl
  have hZ_ne0 : Z ≠ 0 := fun h => hZne (Subtype.ext h)
  have hZ_at0 : Z 0 = 0 := hZ0
  -- Decompose Z into homogeneous components
  rw [hlie_iSup, Submodule.mem_iSup_finset_iff_exists_sum] at hZ_mem
  obtain ⟨Zf_sub, hZf_sum⟩ := hZ_mem
  let Zf : ℕ → (Fin n → ℝ) → Fin n → ℝ := fun d => (Zf_sub d).1
  have hZf_mem : ∀ d, Zf d ∈ V d := fun d => (Zf_sub d).2
  have hZf_at0 : ∀ d ∈ Finset.Icc 1 Dmax, Zf d 0 = 0 := by
    intro d hd
    ext i
    by_cases hdi : α i = d
    · have hsum0 : (∑ d' ∈ Finset.Icc 1 Dmax, Zf d' 0 i) = 0 := by
        have h0 := congrArg (fun f : (Fin n → ℝ) → Fin n → ℝ => f 0 i) hZf_sum
        simpa [Zf, Finset.sum_apply, hZ_at0] using h0
      have hsingle : (∑ d' ∈ Finset.Icc 1 Dmax, Zf d' 0 i) = Zf d 0 i := by
        rw [Finset.sum_eq_single d]
        · intro d' _ hd'ne
          exact isHomogVF_zero_at_zero_of_ne (hV_hom d' (Zf d') (hZf_mem d')) (by omega)
        · intro hnot; exact absurd hd hnot
      rw [← hsingle, hsum0]; rfl
    · exact isHomogVF_zero_at_zero_of_ne (hV_hom d (Zf d) (hZf_mem d)) hdi
  obtain ⟨d, hd_mem, hZd_ne⟩ : ∃ d ∈ Finset.Icc 1 Dmax, Zf d ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hZ_ne0
    rw [← hZf_sum]
    exact Finset.sum_eq_zero hall
  -- Pick coordinate k minimizing α k among coordinates where Zf d is not identically zero
  let S_nz : Finset (Fin n) := Finset.univ.filter (fun i => ∃ x, Zf d x i ≠ 0)
  have hSnz_ne : S_nz.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    apply hZd_ne
    ext x i
    by_contra hxi
    have hi : i ∈ S_nz := Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, hxi⟩
    rw [hemp] at hi
    exact Finset.notMem_empty i hi
  obtain ⟨k, hk_mem, hk_min⟩ := Finset.exists_min_image S_nz α hSnz_ne
  obtain ⟨x₀, hx₀⟩ : ∃ x, Zf d x k ≠ 0 := (Finset.mem_filter.mp hk_mem).2
  have hk_zero_lt : ∀ i : Fin n, α i < α k → Zf d x₀ i = 0 := by
    intro i hi
    by_contra hne_i
    have hi_mem : i ∈ S_nz := Finset.mem_filter.mpr ⟨Finset.mem_univ _, x₀, hne_i⟩
    have := hk_min i hi_mem
    omega
  have hd_lt_k : d < α k := by
    by_contra hle
    push Not at hle
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact hx₀ (isHomogVF_eq_zero_of_lt hα1 (hV_smooth d (Zf d) (hZf_mem d)).continuous
        (hV_hom d (Zf d) (hZf_mem d)) hlt x₀)
    · have hconst := isHomogVF_const_of_eq hα1 (hV_smooth d (Zf d) (hZf_mem d)).continuous
        (hV_hom d (Zf d) (hZf_mem d)) heq x₀
      have h0 := congrFun (hZf_at0 d hd_mem) k
      exact hx₀ (hconst.trans h0)
  -- For each j : Fin n, construct E j ∈ V (α j) with E j 0 = Pi.single j 1
  have hE_ex : ∀ j : Fin n, ∃ E : (Fin n → ℝ) → Fin n → ℝ,
      E ∈ V (α j) ∧ E 0 = Pi.single j (1 : ℝ) := by
    intro j
    have hmem : Pi.single j (1 : ℝ) ∈ LinearMap.range ev0 := by rw [hrange]; trivial
    obtain ⟨⟨Y, hY_mem⟩, hY0⟩ := hmem
    rw [hlie_iSup, Submodule.mem_iSup_finset_iff_exists_sum] at hY_mem
    obtain ⟨Yf_sub, hYf_sum⟩ := hY_mem
    let Yf : ℕ → (Fin n → ℝ) → Fin n → ℝ := fun d => (Yf_sub d).1
    have hYf_mem : ∀ d, Yf d ∈ V d := fun d => (Yf_sub d).2
    refine ⟨Yf (α j), hYf_mem (α j), ?_⟩
    ext i
    by_cases hij : α i = α j
    · have hsum0 : (∑ d' ∈ Finset.Icc 1 Dmax, Yf d' 0 i) =
          Pi.single (M := fun _ : Fin n => ℝ) j (1 : ℝ) i := by
        have h0 := congrArg (fun f : (Fin n → ℝ) → Fin n → ℝ => f 0 i) hYf_sum
        have hY0i : Y 0 i = Pi.single (M := fun _ : Fin n => ℝ) j (1 : ℝ) i := congrFun hY0 i
        rw [← hY0i]
        simpa [Yf, Finset.sum_apply] using h0
      have hsingle : (∑ d' ∈ Finset.Icc 1 Dmax, Yf d' 0 i) = Yf (α j) 0 i := by
        rw [Finset.sum_eq_single (α j)]
        · intro d' _ hd'ne
          exact isHomogVF_zero_at_zero_of_ne (hV_hom d' (Yf d') (hYf_mem d')) (by omega)
        · intro hnot
          exact absurd (Finset.mem_Icc.mpr ⟨hα1 j, hαle j⟩) hnot
      rw [← hsingle, hsum0]
    · have hne_ij : i ≠ j := fun h => hij (by rw [h])
      rw [Pi.single_eq_of_ne hne_ij]
      exact isHomogVF_zero_at_zero_of_ne (hV_hom (α j) (Yf (α j)) (hYf_mem (α j))) hij
  choose E hE_mem hE_at0 using hE_ex
  -- Build columns W j and degrees deg j
  let W : Fin n → (Fin n → ℝ) → Fin n → ℝ := fun j => if j = k then Zf d else E j
  let deg : Fin n → ℕ := fun j => if j = k then d else α j
  have hW_mem : ∀ j, W j ∈ V (deg j) := by
    intro j; by_cases hjk : j = k
    · subst hjk; simpa [W, deg] using hZf_mem d
    · simpa [W, deg, hjk] using hE_mem j
  have hdeg_sum : (∑ j : Fin n, deg j) < ∑ i : Fin n, α i := by
    apply Finset.sum_lt_sum
    · intro j _
      by_cases hjk : j = k
      · subst hjk; simp [deg, hd_lt_k.le]
      · simp [deg, hjk]
    · exact ⟨k, Finset.mem_univ k, by simp [deg, hd_lt_k]⟩
  -- Compute det (Matrix.of fun i j => W j x₀ i) = Zf d x₀ k ≠ 0
  have hdetW : (Matrix.of fun i j => W j x₀ i).det = Zf d x₀ k := by
    rw [Matrix.det_apply]
    rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin n))]
    · simp only [Equiv.Perm.sign_one, one_smul, Equiv.Perm.coe_one, id_eq, Matrix.of_apply]
      rw [Finset.prod_eq_single k]
      · simp [W]
      · intro j _ hjk
        have hconst := isHomogVF_const_of_eq hα1 (hV_smooth (α j) (E j) (hE_mem j)).continuous
          (hV_hom (α j) (E j) (hE_mem j)) rfl x₀
        have h0 := congrFun (hE_at0 j) j
        simp [W, hjk, hconst, h0]
      · intro hnot; exact absurd (Finset.mem_univ k) hnot
    · intro σ _ hσne
      suffices hprod : (∏ j : Fin n, W j x₀ (σ j)) = 0 by
        simp [hprod]
      by_contra hprod_ne
      rw [← ne_eq, Finset.prod_ne_zero_iff] at hprod_ne
      have hα_ge : ∀ j : Fin n, α j ≤ α (σ j) := by
        intro j
        by_contra hlt
        push Not at hlt
        have hnz := hprod_ne j (Finset.mem_univ j)
        by_cases hjk : j = k
        · subst hjk
          simp only [W, ↓reduceIte] at hnz
          exact hnz (hk_zero_lt (σ j) hlt)
        · simp only [W, hjk, ↓reduceIte] at hnz
          exact hnz (isHomogVF_eq_zero_of_lt hα1 (hV_smooth (α j) (E j) (hE_mem j)).continuous
            (hV_hom (α j) (E j) (hE_mem j)) hlt x₀)
      have hα_eq : ∀ j : Fin n, α (σ j) = α j := by
        have hsum_eq : ∑ j : Fin n, α (σ j) = ∑ j : Fin n, α j :=
          Equiv.sum_comp σ α
        by_contra hall
        push Not at hall
        obtain ⟨j₀, hj₀⟩ := hall
        have hlt_sum : ∑ j : Fin n, α j < ∑ j : Fin n, α (σ j) :=
          Finset.sum_lt_sum (fun j _ => hα_ge j)
            ⟨j₀, Finset.mem_univ j₀, lt_of_le_of_ne (hα_ge j₀) hj₀.symm⟩
        omega
      have hfix_ne : ∀ j : Fin n, j ≠ k → σ j = j := by
        intro j hjk
        have hnz := hprod_ne j (Finset.mem_univ j)
        simp only [W, hjk, ↓reduceIte] at hnz
        have hconst := isHomogVF_const_of_eq hα1 (hV_smooth (α j) (E j) (hE_mem j)).continuous
          (hV_hom (α j) (E j) (hE_mem j)) (hα_eq j) x₀
        have h0 := congrFun (hE_at0 j) (σ j)
        rw [hconst, h0] at hnz
        by_contra hne_s
        exact hnz (Pi.single_eq_of_ne hne_s 1)
      have hσ1 : σ = 1 := by
        apply Equiv.Perm.ext
        intro j
        by_cases hjk : j = k
        · subst hjk
          by_contra hne_k
          have hfix := hfix_ne (σ j) hne_k
          exact hne_k (σ.injective hfix)
        · exact hfix_ne j hjk
      exact hσne hσ1
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  have hdetW_ne : (Matrix.of fun i j => W j x₀ i).det ≠ 0 := by rw [hdetW]; exact hx₀
  -- Replace each W j ∈ V (deg j) by an actual BracketTree of weight deg j using multilinearity
  suffices hstep : ∀ r : ℕ, r ≤ n →
      ∃ F : Fin n → (Fin n → ℝ) → Fin n → ℝ,
        (∀ j : Fin n, j.val < r → ∃ t : BracketTree m, t.weight = deg j ∧ F j = t.eval X) ∧
        (∀ j : Fin n, r ≤ j.val → F j = W j) ∧
        (Matrix.of fun i j => F j x₀ i).det ≠ 0 by
    obtain ⟨F, hF_tree, _, hF_det⟩ := hstep n le_rfl
    choose T hT_w hT_eq using fun j : Fin n => hF_tree j j.isLt
    refine ⟨x₀, T, ?_, ?_⟩
    · simpa [hT_w] using hdeg_sum
    · have hM : (Matrix.of fun i j => (T j).eval X x₀ i) = Matrix.of fun i j => F j x₀ i := by
        ext i j; simp [hT_eq j]
      rw [hM]; exact hF_det
  intro r
  induction r with
  | zero =>
    intro _
    exact ⟨W, fun j hj => absurd hj (Nat.not_lt_zero _), fun _ _ => rfl, hdetW_ne⟩
  | succ r ih =>
    intro hr
    obtain ⟨F, hF_lt, hF_ge, hF_det⟩ := ih (Nat.le_of_succ_le hr)
    let j₀ : Fin n := ⟨r, hr⟩
    have hFj₀ : F j₀ = W j₀ := hF_ge j₀ le_rfl
    -- Consider the linear functional v ↦ det (replace column j₀ of F with v)
    let detFun : ((Fin n → ℝ) → Fin n → ℝ) → ℝ := fun v =>
      (Matrix.of fun i j => (Function.update F j₀ v j) x₀ i).det
    have hdet_lin : ∀ (v₁ v₂ : (Fin n → ℝ) → Fin n → ℝ),
        detFun (v₁ + v₂) = detFun v₁ + detFun v₂ := by
      intro v₁ v₂
      let M0 : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => F j x₀ i
      have hupd : ∀ v, (Matrix.of fun i j => (Function.update F j₀ v j) x₀ i) =
          (Matrix.updateRow M0.transpose j₀ (v x₀)).transpose := by
        intro v; ext i j
        by_cases hjj : j = j₀
        · subst hjj; simp [M0]
        · simp [M0, hjj]
      simp only [detFun, hupd, Matrix.det_transpose]
      exact Matrix.det_updateRow_add M0.transpose j₀ (v₁ x₀) (v₂ x₀)
    have hdet_smul : ∀ (c : ℝ) (v : (Fin n → ℝ) → Fin n → ℝ),
        detFun (c • v) = c * detFun v := by
      intro c v
      let M0 : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => F j x₀ i
      have hupd : ∀ v, (Matrix.of fun i j => (Function.update F j₀ v j) x₀ i) =
          (Matrix.updateRow M0.transpose j₀ (v x₀)).transpose := by
        intro v; ext i j
        by_cases hjj : j = j₀
        · subst hjj; simp [M0]
        · simp [M0, hjj]
      simp only [detFun, hupd, Matrix.det_transpose]
      exact Matrix.det_updateRow_smul M0.transpose j₀ c (v x₀)
    have hdet_zero : detFun 0 = 0 := by
      have := hdet_smul 0 0; simpa using this
    have hdet_Fj₀ : detFun (W j₀) ≠ 0 := by
      have : Function.update F j₀ (W j₀) = F := by
        ext j x i; by_cases h : j = j₀
        · subst h; rw [Function.update_self, hFj₀]
        · rw [Function.update_of_ne h]
      simpa [detFun, this] using hF_det
    obtain ⟨t, ht_w, ht_det⟩ : ∃ t : BracketTree m, t.weight = deg j₀ ∧ detFun (t.eval X) ≠ 0 := by
      by_contra hall
      push Not at hall
      have hvan : ∀ v ∈ V (deg j₀), detFun v = 0 := by
        intro v hv
        refine Submodule.span_induction ?_ hdet_zero
          (fun _ _ _ _ h1 h2 => by rw [hdet_lin, h1, h2, add_zero])
          (fun c _ _ h1 => by rw [hdet_smul, h1, mul_zero]) hv
        rintro _ ⟨t, ht, rfl⟩
        exact hall t ht
      exact hdet_Fj₀ (hvan (W j₀) (hW_mem j₀))
    refine ⟨Function.update F j₀ (t.eval X), ?_, ?_, ht_det⟩
    · intro j hj
      by_cases hjj : j = j₀
      · subst hjj; exact ⟨t, ht_w, Function.update_self _ _ _⟩
      · have hlt : j.val < r := by
          have : j.val ≠ r := fun h => hjj (Fin.ext h)
          omega
        obtain ⟨t', ht'w, ht'eq⟩ := hF_lt j hlt
        exact ⟨t', ht'w, by rw [Function.update_of_ne hjj, ht'eq]⟩
    · intro j hj
      have hne_j : j ≠ j₀ := fun h => by subst h; simp [j₀] at hj
      rw [Function.update_of_ne hne_j]
      exact hF_ge j (Nat.le_of_succ_le hj)

/-! ### Section 3: Polynomial flows and algebraic commutator expansion -/

private abbrev PolyFlow (n : ℕ) := Fin n → Polynomial (MvPolynomial (Fin n) ℝ)

private noncomputable def evalTX {n : ℕ} (t : ℝ) (x : Fin n → ℝ)
    (p : Polynomial (MvPolynomial (Fin n) ℝ)) : ℝ :=
  p.eval₂ (MvPolynomial.eval x) t

private noncomputable def evalFlow {n : ℕ} (F : PolyFlow n) (t : ℝ) (x : Fin n → ℝ) : Fin n → ℝ :=
  fun i => evalTX t x (F i)

private noncomputable def idFlow (n : ℕ) : PolyFlow n :=
  fun i => Polynomial.C (MvPolynomial.X i)

private noncomputable def substPoly {n : ℕ} (G : PolyFlow n)
    (p : Polynomial (MvPolynomial (Fin n) ℝ)) : Polynomial (MvPolynomial (Fin n) ℝ) :=
  p.eval₂ (MvPolynomial.aeval G).toRingHom Polynomial.X

private noncomputable def compFlow {n : ℕ} (F G : PolyFlow n) : PolyFlow n :=
  fun i => substPoly G (F i)

private noncomputable def negFlow {n : ℕ} (F : PolyFlow n) : PolyFlow n :=
  fun i => (F i).comp (-Polynomial.X)

private noncomputable def polyInt {n : ℕ} (p : Polynomial (MvPolynomial (Fin n) ℝ)) :
    Polynomial (MvPolynomial (Fin n) ℝ) :=
  ∑ k ∈ p.support, Polynomial.monomial (k + 1) (MvPolynomial.C (((k + 1 : ℕ) : ℝ)⁻¹) * p.coeff k)

private lemma evalTX_C {n : ℕ} (t : ℝ) (x : Fin n → ℝ) (f : MvPolynomial (Fin n) ℝ) :
    evalTX t x (Polynomial.C f) = MvPolynomial.eval x f := by
  simp [evalTX]

private lemma evalTX_X {n : ℕ} (t : ℝ) (x : Fin n → ℝ) :
    evalTX t x Polynomial.X = t := by
  simp [evalTX]

private lemma evalTX_add {n : ℕ} (t : ℝ) (x : Fin n → ℝ) (p q : Polynomial (MvPolynomial (Fin n) ℝ)) :
    evalTX t x (p + q) = evalTX t x p + evalTX t x q := by
  simp [evalTX, Polynomial.eval₂_add]

private lemma evalTX_sub {n : ℕ} (t : ℝ) (x : Fin n → ℝ) (p q : Polynomial (MvPolynomial (Fin n) ℝ)) :
    evalTX t x (p - q) = evalTX t x p - evalTX t x q := by
  simp [evalTX, Polynomial.eval₂_sub]

private lemma evalTX_mul {n : ℕ} (t : ℝ) (x : Fin n → ℝ) (p q : Polynomial (MvPolynomial (Fin n) ℝ)) :
    evalTX t x (p * q) = evalTX t x p * evalTX t x q := by
  simp [evalTX, Polynomial.eval₂_mul]

private lemma evalTX_pow {n : ℕ} (t : ℝ) (x : Fin n → ℝ)
    (p : Polynomial (MvPolynomial (Fin n) ℝ)) (k : ℕ) :
    evalTX t x (p ^ k) = (evalTX t x p) ^ k := by
  simp [evalTX, Polynomial.eval₂_pow]

private lemma evalTX_zero_t {n : ℕ} (x : Fin n → ℝ) (p : Polynomial (MvPolynomial (Fin n) ℝ)) :
    evalTX 0 x p = MvPolynomial.eval x (p.coeff 0) := by
  simp [evalTX, Polynomial.eval₂_at_zero]

private lemma evalTX_neg_X {n : ℕ} (t : ℝ) (x : Fin n → ℝ)
    (p : Polynomial (MvPolynomial (Fin n) ℝ)) :
    evalTX t x (p.comp (-Polynomial.X)) = evalTX (-t) x p := by
  simp [evalTX, Polynomial.eval₂_comp]

private lemma evalTX_aeval {n : ℕ} (t : ℝ) (x : Fin n → ℝ) (G : PolyFlow n)
    (f : MvPolynomial (Fin n) ℝ) :
    evalTX t x (MvPolynomial.aeval G f) = MvPolynomial.eval (evalFlow G t x) f := by
  induction f using MvPolynomial.induction_on with
  | C r =>
    simp [evalTX]
  | add p q ihp ihq =>
    simp [map_add, evalTX_add, ihp, ihq]
  | mul_X p i ih =>
    simp [map_mul, evalTX_mul, ih, evalFlow]

private lemma substPoly_add {n : ℕ} (G : PolyFlow n) (p q : Polynomial (MvPolynomial (Fin n) ℝ)) :
    substPoly G (p + q) = substPoly G p + substPoly G q := by
  simp [substPoly, Polynomial.eval₂_add]

private lemma substPoly_mul {n : ℕ} (G : PolyFlow n) (p q : Polynomial (MvPolynomial (Fin n) ℝ)) :
    substPoly G (p * q) = substPoly G p * substPoly G q := by
  simp [substPoly, Polynomial.eval₂_mul]

private lemma substPoly_pow {n : ℕ} (G : PolyFlow n) (p : Polynomial (MvPolynomial (Fin n) ℝ))
    (k : ℕ) : substPoly G (p ^ k) = substPoly G p ^ k := by
  simp [substPoly, Polynomial.eval₂_pow]

private lemma substPoly_C {n : ℕ} (G : PolyFlow n) (f : MvPolynomial (Fin n) ℝ) :
    substPoly G (Polynomial.C f) = MvPolynomial.aeval G f := by
  simp [substPoly]

private lemma substPoly_X {n : ℕ} (G : PolyFlow n) :
    substPoly G Polynomial.X = Polynomial.X := by
  simp [substPoly]

private lemma substPoly_monomial {n : ℕ} (G : PolyFlow n) (k : ℕ) (f : MvPolynomial (Fin n) ℝ) :
    substPoly G (Polynomial.monomial k f) = MvPolynomial.aeval G f * Polynomial.X ^ k := by
  simp [substPoly, Polynomial.eval₂_monomial]

private lemma evalTX_substPoly {n : ℕ} (t : ℝ) (x : Fin n → ℝ) (G : PolyFlow n)
    (p : Polynomial (MvPolynomial (Fin n) ℝ)) :
    evalTX t x (substPoly G p) = evalTX t (evalFlow G t x) p := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq =>
    rw [substPoly_add, evalTX_add, evalTX_add, ihp, ihq]
  | monomial k f =>
    rw [substPoly_monomial, evalTX_mul, evalTX_aeval, evalTX_pow, evalTX_X]
    simp [evalTX]

private lemma evalFlow_compFlow {n : ℕ} (F G : PolyFlow n) (t : ℝ) (x : Fin n → ℝ) :
    evalFlow (compFlow F G) t x = evalFlow F t (evalFlow G t x) := by
  ext i
  exact evalTX_substPoly t x G (F i)

private lemma evalFlow_negFlow {n : ℕ} (F : PolyFlow n) (t : ℝ) (x : Fin n → ℝ) :
    evalFlow (negFlow F) t x = evalFlow F (-t) x := by
  ext i
  exact evalTX_neg_X t x (F i)

private lemma evalFlow_idFlow {n : ℕ} (t : ℝ) (x : Fin n → ℝ) :
    evalFlow (idFlow n) t x = x := by
  ext i; simp [evalFlow, idFlow, evalTX_C]

private lemma poly_eq_of_evalTX_eq {n : ℕ} {p q : Polynomial (MvPolynomial (Fin n) ℝ)}
    (h : ∀ t x, evalTX t x p = evalTX t x q) : p = q := by
  apply Polynomial.ext
  intro k
  refine MvPolynomial.funext fun x => ?_
  have h1 : p.map (MvPolynomial.eval x) = q.map (MvPolynomial.eval x) := by
    refine Polynomial.funext fun t => ?_
    simpa [evalTX, Polynomial.eval_map] using h t x
  simpa [Polynomial.coeff_map] using congrArg (fun r => r.coeff k) h1

private lemma polyFlow_eq_of_evalFlow_eq {n : ℕ} {F G : PolyFlow n}
    (h : ∀ t x, evalFlow F t x = evalFlow G t x) : F = G := by
  funext i
  exact poly_eq_of_evalTX_eq fun t x => congrFun (h t x) i

private lemma contDiff_mvPoly_eval {n : ℕ} (f : MvPolynomial (Fin n) ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x : Fin n → ℝ => MvPolynomial.eval x f) := by
  induction f using MvPolynomial.induction_on with
  | C r => simpa using contDiff_const
  | add p q ihp ihq => simpa using ihp.add ihq
  | mul_X p i ih => simpa using ih.mul (contDiff_apply ℝ ℝ i)

private lemma contDiff_evalTX {n : ℕ} (p : Polynomial (MvPolynomial (Fin n) ℝ)) :
    ContDiff ℝ (⊤ : ℕ∞) (fun tx : ℝ × (Fin n → ℝ) => evalTX tx.1 tx.2 p) := by
  have h : (fun tx : ℝ × (Fin n → ℝ) => evalTX tx.1 tx.2 p) =
      fun tx => ∑ k ∈ p.support, MvPolynomial.eval tx.2 (p.coeff k) * tx.1 ^ k := by
    ext ⟨t, x⟩
    simp [evalTX, Polynomial.eval₂_eq_sum, Polynomial.sum_def]
  rw [h]
  refine ContDiff.sum fun k _ => ?_
  exact ((contDiff_mvPoly_eval (p.coeff k)).comp contDiff_snd).mul (contDiff_fst.pow k)

private lemma contDiff_evalFlow {n : ℕ} (F : PolyFlow n) :
    ContDiff ℝ (⊤ : ℕ∞) (fun tx : ℝ × (Fin n → ℝ) => evalFlow F tx.1 tx.2) :=
  contDiff_pi.mpr fun i => contDiff_evalTX (F i)

private lemma hasDerivAt_evalTX {n : ℕ} (p : Polynomial (MvPolynomial (Fin n) ℝ))
    (x : Fin n → ℝ) (t : ℝ) :
    HasDerivAt (fun s => evalTX s x p) (evalTX t x p.derivative) t := by
  have h1 : (fun s => evalTX s x p) = fun s => Polynomial.eval s (p.map (MvPolynomial.eval x)) := by
    ext s; simp [evalTX, Polynomial.eval_map]
  have h2 : evalTX t x p.derivative =
      Polynomial.eval t (p.map (MvPolynomial.eval x)).derivative := by
    simp [evalTX, Polynomial.eval_map, Polynomial.derivative_map]
  rw [h1, h2]
  exact Polynomial.hasDerivAt _ t

private lemma polyInt_coeff_zero {n : ℕ} (p : Polynomial (MvPolynomial (Fin n) ℝ)) :
    (polyInt p).coeff 0 = 0 := by
  simp [polyInt]

private lemma polyInt_coeff_one {n : ℕ} (p : Polynomial (MvPolynomial (Fin n) ℝ)) :
    (polyInt p).coeff 1 = p.coeff 0 := by
  simp only [polyInt, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
  by_cases h0 : 0 ∈ p.support
  · rw [Finset.sum_eq_single 0]
    · simp
    · intro k _ hk; rw [if_neg (by omega)]
    · intro hnot; exact absurd h0 hnot
  · have hc0 : p.coeff 0 = 0 := by simpa [Polynomial.mem_support_iff] using h0
    rw [hc0]
    apply Finset.sum_eq_zero
    intro k hk
    have hk0 : k ≠ 0 := fun h => h0 (h ▸ hk)
    rw [if_neg (by omega)]

private lemma derivative_polyInt {n : ℕ} (p : Polynomial (MvPolynomial (Fin n) ℝ)) :
    (polyInt p).derivative = p := by
  apply Polynomial.ext
  intro m
  simp only [polyInt, map_sum, Polynomial.finsetSum_coeff, Polynomial.derivative_monomial,
    Polynomial.coeff_monomial, Nat.add_sub_cancel]
  by_cases hm : m ∈ p.support
  · rw [Finset.sum_eq_single m]
    · simp only [↓reduceIte]
      have hne : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
      have hc : (MvPolynomial.C (((m + 1 : ℕ) : ℝ)⁻¹) : MvPolynomial (Fin n) ℝ) *
          ((m + 1 : ℕ) : MvPolynomial (Fin n) ℝ) = 1 := by
        rw [← map_natCast MvPolynomial.C, ← map_mul, inv_mul_cancel₀ hne, map_one]
      calc MvPolynomial.C (((m + 1 : ℕ) : ℝ)⁻¹) * p.coeff m * ((m + 1 : ℕ) : MvPolynomial (Fin n) ℝ)
          = (MvPolynomial.C (((m + 1 : ℕ) : ℝ)⁻¹) * ((m + 1 : ℕ) : MvPolynomial (Fin n) ℝ)) *
              p.coeff m := by ring
        _ = p.coeff m := by rw [hc, one_mul]
    · intro k _ hkm; rw [if_neg hkm]
    · intro hnot; exact absurd hm hnot
  · have hcm : p.coeff m = 0 := by simpa [Polynomial.mem_support_iff] using hm
    rw [hcm]
    apply Finset.sum_eq_zero
    intro k hk
    have hkm : k ≠ m := fun h => hm (h ▸ hk)
    rw [if_neg hkm]

private lemma mvPoly_eval_eq_of_eq_on_vars {n : ℕ} {f : MvPolynomial (Fin n) ℝ}
    {x y : Fin n → ℝ} (h : ∀ l ∈ f.vars, x l = y l) :
    MvPolynomial.eval x f = MvPolynomial.eval y f := by
  simp only [MvPolynomial.eval_eq']
  refine Finset.sum_congr rfl fun d hd => ?_
  congr 1
  refine Finset.prod_congr rfl fun l _ => ?_
  by_cases hdl : d l = 0
  · simp [hdl]
  · have hl : l ∈ f.vars := by
      rw [MvPolynomial.mem_vars_iff_mem_support]
      exact ⟨d, hd, Finsupp.mem_support_iff.mpr hdl⟩
    rw [h l hl]

private lemma fderiv_mvPoly_eval {n : ℕ} (f : MvPolynomial (Fin n) ℝ) (x v : Fin n → ℝ) :
    fderiv ℝ (fun y : Fin n → ℝ => MvPolynomial.eval y f) x v =
      ∑ l : Fin n, MvPolynomial.eval x (MvPolynomial.pderiv l f) * v l := by
  have hhas : HasFDerivAt (fun y : Fin n → ℝ => MvPolynomial.eval y f)
      (∑ l : Fin n, MvPolynomial.eval x (MvPolynomial.pderiv l f) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) l) x := by
    induction f using MvPolynomial.induction_on with
    | C r =>
      simpa [MvPolynomial.pderiv_C] using hasFDerivAt_const r x
    | add p q ihp ihq =>
      have hfun : (fun y : Fin n → ℝ => MvPolynomial.eval y (p + q)) =
          fun y => MvPolynomial.eval y p + MvPolynomial.eval y q := funext fun y => map_add _ _ _
      have hder : (∑ l : Fin n, MvPolynomial.eval x (MvPolynomial.pderiv l (p + q)) •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) l) =
          (∑ l : Fin n, MvPolynomial.eval x (MvPolynomial.pderiv l p) •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) l) +
          (∑ l : Fin n, MvPolynomial.eval x (MvPolynomial.pderiv l q) •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) l) := by
        ext w
        simp [map_add, add_mul, Finset.sum_add_distrib]
      rw [hfun, hder]
      exact ihp.add ihq
    | mul_X p i ih =>
      have hX : HasFDerivAt (fun y : Fin n → ℝ => y i)
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i) x :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).hasFDerivAt
      have hfun : (fun y : Fin n → ℝ => MvPolynomial.eval y (p * MvPolynomial.X i)) =
          fun y => MvPolynomial.eval y p * y i := funext fun y => by simp
      have hder : (∑ l : Fin n, MvPolynomial.eval x (MvPolynomial.pderiv l (p * MvPolynomial.X i)) •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) l) =
          MvPolynomial.eval x p • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i +
          x i • (∑ l : Fin n, MvPolynomial.eval x (MvPolynomial.pderiv l p) •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) l) := by
        ext w
        simp only [add_apply, smul_apply, sum_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
          MvPolynomial.pderiv_mul, map_add, map_mul, MvPolynomial.eval_X, Finset.mul_sum]
        have hterm : ∀ l : Fin n,
            (MvPolynomial.eval x (MvPolynomial.pderiv l p) * x i +
              MvPolynomial.eval x p * MvPolynomial.eval x (MvPolynomial.pderiv l (MvPolynomial.X i))) * w l =
            x i * (MvPolynomial.eval x (MvPolynomial.pderiv l p) * w l) +
              (if l = i then MvPolynomial.eval x p * w l else 0) := by
          intro l
          by_cases hli : l = i
          · subst hli; simp; ring
          · rw [MvPolynomial.pderiv_X_of_ne (Ne.symm hli)]; simp [hli]; ring
        simp_rw [hterm]
        simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        ring
      rw [hfun, hder]
      exact ih.mul hX
  simpa [sum_apply, smul_apply, smul_eq_mul] using
    congrArg (fun L => L v) hhas.fderiv

/-! #### Algebraic Taylor expansion in `Polynomial (MvPolynomial (Fin n) ℝ)` -/

private lemma aeval_add_dvd {n : ℕ} (f : MvPolynomial (Fin n) ℝ)
    (U H : PolyFlow n) (k : ℕ) (hH : ∀ l, Polynomial.X ^ k ∣ H l) :
    Polynomial.X ^ k ∣ (MvPolynomial.aeval (fun l => U l + H l) f - MvPolynomial.aeval U f) := by
  induction f using MvPolynomial.induction_on with
  | C r => simp
  | add p q ihp ihq =>
    have : MvPolynomial.aeval (fun l => U l + H l) (p + q) - MvPolynomial.aeval U (p + q) =
        (MvPolynomial.aeval (fun l => U l + H l) p - MvPolynomial.aeval U p) +
        (MvPolynomial.aeval (fun l => U l + H l) q - MvPolynomial.aeval U q) := by
      simp only [map_add]; ring
    rw [this]; exact dvd_add ihp ihq
  | mul_X p i ih =>
    have : MvPolynomial.aeval (fun l => U l + H l) (p * MvPolynomial.X i) -
        MvPolynomial.aeval U (p * MvPolynomial.X i) =
        (MvPolynomial.aeval (fun l => U l + H l) p - MvPolynomial.aeval U p) * (U i + H i) +
        MvPolynomial.aeval U p * H i := by
      simp only [map_mul, MvPolynomial.aeval_X]; ring
    rw [this]
    exact dvd_add (dvd_mul_of_dvd_left ih _) (dvd_mul_of_dvd_right (hH i) _)

private lemma aeval_taylor_first {n : ℕ} (f : MvPolynomial (Fin n) ℝ)
    (H : PolyFlow n) (k : ℕ) (hH : ∀ l, Polynomial.X ^ k ∣ H l) :
    Polynomial.X ^ (2 * k) ∣
      (MvPolynomial.aeval (fun l => Polynomial.C (MvPolynomial.X l) + H l) f -
        Polynomial.C f -
        ∑ l : Fin n, Polynomial.C (MvPolynomial.pderiv l f) * H l) := by
  induction f using MvPolynomial.induction_on with
  | C r =>
    simp
  | add p q ihp ihq =>
    have : MvPolynomial.aeval (fun l => Polynomial.C (MvPolynomial.X l) + H l) (p + q) -
        Polynomial.C (p + q) - ∑ l, Polynomial.C (MvPolynomial.pderiv l (p + q)) * H l =
        (MvPolynomial.aeval (fun l => Polynomial.C (MvPolynomial.X l) + H l) p -
          Polynomial.C p - ∑ l, Polynomial.C (MvPolynomial.pderiv l p) * H l) +
        (MvPolynomial.aeval (fun l => Polynomial.C (MvPolynomial.X l) + H l) q -
          Polynomial.C q - ∑ l, Polynomial.C (MvPolynomial.pderiv l q) * H l) := by
      simp only [map_add, add_mul, Finset.sum_add_distrib]; ring
    rw [this]; exact dvd_add ihp ihq
  | mul_X p i ih =>
    have hp_diff : Polynomial.X ^ k ∣
        (MvPolynomial.aeval (fun l => Polynomial.C (MvPolynomial.X l) + H l) p - Polynomial.C p) := by
      have hid : MvPolynomial.aeval (idFlow n) p = Polynomial.C p := by
        refine poly_eq_of_evalTX_eq fun t x => ?_
        rw [evalTX_aeval, evalFlow_idFlow, evalTX_C]
      simpa [idFlow, hid] using aeval_add_dvd p (idFlow n) H k hH
    have hmul : Polynomial.X ^ (2 * k) ∣
        (MvPolynomial.aeval (fun l => Polynomial.C (MvPolynomial.X l) + H l) p - Polynomial.C p) *
          H i := by
      rw [two_mul, pow_add]
      exact mul_dvd_mul hp_diff (hH i)
    have hsum : ∑ l : Fin n, Polynomial.C (MvPolynomial.pderiv l (p * MvPolynomial.X i)) * H l =
        (∑ l : Fin n, Polynomial.C (MvPolynomial.pderiv l p) * H l) *
          Polynomial.C (MvPolynomial.X i) +
        Polynomial.C p * H i := by
      have hterm : ∀ l : Fin n,
          Polynomial.C (MvPolynomial.pderiv l (p * MvPolynomial.X i)) * H l =
          Polynomial.C (MvPolynomial.pderiv l p) * H l * Polynomial.C (MvPolynomial.X i) +
            (if l = i then Polynomial.C p * H l else 0) := by
        intro l
        rw [MvPolynomial.pderiv_mul]
        by_cases hli : l = i
        · subst hli
          rw [MvPolynomial.pderiv_X_self, mul_one, map_add, map_mul, add_mul, if_pos rfl,
            mul_assoc, mul_comm (Polynomial.C (MvPolynomial.X l)) (H l), ← mul_assoc]
        · rw [MvPolynomial.pderiv_X_of_ne (Ne.symm hli), mul_zero, add_zero, map_mul, if_neg hli,
            add_zero, mul_assoc, mul_comm (Polynomial.C (MvPolynomial.X i)) (H l), ← mul_assoc]
      simp_rw [hterm]
      simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
        Finset.sum_mul]
    have halg : MvPolynomial.aeval (fun l => Polynomial.C (MvPolynomial.X l) + H l)
          (p * MvPolynomial.X i) -
        Polynomial.C (p * MvPolynomial.X i) -
        ∑ l : Fin n, Polynomial.C (MvPolynomial.pderiv l (p * MvPolynomial.X i)) * H l =
        (MvPolynomial.aeval (fun l => Polynomial.C (MvPolynomial.X l) + H l) p -
          Polynomial.C p - ∑ l, Polynomial.C (MvPolynomial.pderiv l p) * H l) *
          Polynomial.C (MvPolynomial.X i) +
        (MvPolynomial.aeval (fun l => Polynomial.C (MvPolynomial.X l) + H l) p -
          Polynomial.C p) * H i := by
      rw [hsum, map_mul, map_mul, MvPolynomial.aeval_X]
      generalize MvPolynomial.aeval (fun l => Polynomial.C (MvPolynomial.X l) + H l) p = A
      generalize (Polynomial.C p : Polynomial (MvPolynomial (Fin n) ℝ)) = B
      generalize (Polynomial.C (MvPolynomial.X i) : Polynomial (MvPolynomial (Fin n) ℝ)) = C0
      generalize (∑ l : Fin n, Polynomial.C (MvPolynomial.pderiv l p) * H l) = D
      generalize H i = E
      ring
    rw [halg]
    exact dvd_add (dvd_mul_of_dvd_left ih _) hmul

private lemma substPoly_add_dvd {n : ℕ} (p : Polynomial (MvPolynomial (Fin n) ℝ))
    (U H : PolyFlow n) (k : ℕ) (hH : ∀ l, Polynomial.X ^ k ∣ H l) :
    Polynomial.X ^ k ∣ (substPoly (fun l => U l + H l) p - substPoly U p) := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq =>
    have : substPoly (fun l => U l + H l) (p + q) - substPoly U (p + q) =
        (substPoly (fun l => U l + H l) p - substPoly U p) +
        (substPoly (fun l => U l + H l) q - substPoly U q) := by
      simp only [substPoly, Polynomial.eval₂_add]; ring
    rw [this]; exact dvd_add ihp ihq
  | monomial r f =>
    have : substPoly (fun l => U l + H l) (Polynomial.monomial r f) -
        substPoly U (Polynomial.monomial r f) =
        (MvPolynomial.aeval (fun l => U l + H l) f - MvPolynomial.aeval U f) * Polynomial.X ^ r := by
      rw [substPoly_monomial, substPoly_monomial]; ring
    rw [this]
    exact dvd_mul_of_dvd_left (aeval_add_dvd f U H k hH) _

private lemma substPoly_compFlow_eq {n : ℕ} (F G : PolyFlow n)
    (p : Polynomial (MvPolynomial (Fin n) ℝ)) :
    substPoly (compFlow F G) p = substPoly G (substPoly F p) := by
  refine poly_eq_of_evalTX_eq fun t x => ?_
  simp only [evalTX_substPoly, evalFlow_compFlow]

private lemma compFlow_assoc {n : ℕ} (F G H : PolyFlow n) :
    compFlow F (compFlow G H) = compFlow (compFlow F G) H := by
  funext i
  exact substPoly_compFlow_eq G H (F i)

private lemma compFlow_idFlow_right {n : ℕ} (F : PolyFlow n) : compFlow F (idFlow n) = F :=
  polyFlow_eq_of_evalFlow_eq fun t x => by simp [evalFlow_compFlow, evalFlow_idFlow]

private lemma compFlow_idFlow_left {n : ℕ} (F : PolyFlow n) : compFlow (idFlow n) F = F :=
  polyFlow_eq_of_evalFlow_eq fun t x => by simp [evalFlow_compFlow, evalFlow_idFlow]

private lemma commutator_poly_expansion {n : ℕ} {d₁ d₂ : ℕ} (hd₁ : 1 ≤ d₁) (hd₂ : 1 ≤ d₂)
    {P Pinv Q Qinv : PolyFlow n} {Y Z : Fin n → MvPolynomial (Fin n) ℝ}
    (hPinv : compFlow Pinv P = idFlow n) (hQinv : compFlow Qinv Q = idFlow n)
    (hPinv0 : ∀ i, Polynomial.X ∣ (Pinv i - Polynomial.C (MvPolynomial.X i)))
    (hQinv0 : ∀ i, Polynomial.X ∣ (Qinv i - Polynomial.C (MvPolynomial.X i)))
    (hP : ∀ i, Polynomial.X ^ (d₁ + 1) ∣
      (P i - Polynomial.C (MvPolynomial.X i) - Polynomial.X ^ d₁ * Polynomial.C (Y i)))
    (hQ : ∀ i, Polynomial.X ^ (d₂ + 1) ∣
      (Q i - Polynomial.C (MvPolynomial.X i) - Polynomial.X ^ d₂ * Polynomial.C (Z i))) :
    ∀ i, Polynomial.X ^ (d₁ + d₂ + 1) ∣
      (compFlow Qinv (compFlow Pinv (compFlow Q P)) i -
        Polynomial.C (MvPolynomial.X i) -
        Polynomial.X ^ (d₁ + d₂) *
          Polynomial.C (∑ l : Fin n, (MvPolynomial.pderiv l (Z i) * Y l -
            MvPolynomial.pderiv l (Y i) * Z l))) := by
  -- Write P i = C (X i) + X^d₁ * C (Y i) + X^(d₁+1) * RP i, and similarly for Q
  choose RP hRP using hP
  choose RQ hRQ using hQ
  have hPeq : ∀ i, P i = Polynomial.C (MvPolynomial.X i) +
      Polynomial.X ^ d₁ * Polynomial.C (Y i) + Polynomial.X ^ (d₁ + 1) * RP i := by
    intro i; linear_combination hRP i
  have hQeq : ∀ i, Q i = Polynomial.C (MvPolynomial.X i) +
      Polynomial.X ^ d₂ * Polynomial.C (Z i) + Polynomial.X ^ (d₂ + 1) * RQ i := by
    intro i; linear_combination hRQ i
  -- Key expansion of compFlow A B modulo X^(a + b + 1)
  have hexp : ∀ {a b : ℕ} (_ : 1 ≤ a) (_ : 1 ≤ b)
      (A B RA RB : PolyFlow n) (U V : Fin n → MvPolynomial (Fin n) ℝ),
      (∀ i, A i = Polynomial.C (MvPolynomial.X i) +
        Polynomial.X ^ a * Polynomial.C (U i) + Polynomial.X ^ (a + 1) * RA i) →
      (∀ i, B i = Polynomial.C (MvPolynomial.X i) +
        Polynomial.X ^ b * Polynomial.C (V i) + Polynomial.X ^ (b + 1) * RB i) →
      ∀ i, Polynomial.X ^ (a + b + 1) ∣
        (compFlow A B i -
          (Polynomial.C (MvPolynomial.X i) +
            Polynomial.X ^ b * Polynomial.C (V i) + Polynomial.X ^ (b + 1) * RB i +
            Polynomial.X ^ a * Polynomial.C (U i) + Polynomial.X ^ (a + 1) * RA i +
            Polynomial.X ^ (a + b) *
              Polynomial.C (∑ l : Fin n, MvPolynomial.pderiv l (U i) * V l))) := by
    intro a b ha hb A B RA RB U V hAeq hBeq i
    let H : PolyFlow n := fun l =>
      Polynomial.X ^ b * Polynomial.C (V l) + Polynomial.X ^ (b + 1) * RB l
    have hB_H : B = fun l => Polynomial.C (MvPolynomial.X l) + H l := by
      ext l; simp only [H, hBeq l]; ring
    have hH_dvd : ∀ l, Polynomial.X ^ b ∣ H l := fun l =>
      dvd_add (dvd_mul_right _ _) (dvd_mul_of_dvd_left (pow_dvd_pow _ (Nat.le_succ b)) _)
    have hcomp : compFlow A B i = B i +
        Polynomial.X ^ a * MvPolynomial.aeval B (U i) +
        Polynomial.X ^ (a + 1) * substPoly B (RA i) := by
      simp only [compFlow, hAeq i, substPoly_add, substPoly_mul, substPoly_pow, substPoly_X,
        substPoly_C, MvPolynomial.aeval_X]
    -- Term 1: X^a * (aeval B (U i) - C (U i) - X^b * C (∑ pderiv l (U i) * V l))
    have ht1 : Polynomial.X ^ (a + b + 1) ∣
        (Polynomial.X ^ a * MvPolynomial.aeval B (U i) -
          Polynomial.X ^ a * Polynomial.C (U i) -
          Polynomial.X ^ (a + b) * Polynomial.C (∑ l, MvPolynomial.pderiv l (U i) * V l)) := by
      have htay := aeval_taylor_first (U i) H b hH_dvd
      rw [← hB_H] at htay
      have hdiv_sum : Polynomial.X ^ (b + 1) ∣
          (∑ l : Fin n, Polynomial.C (MvPolynomial.pderiv l (U i)) * H l -
            Polynomial.X ^ b * Polynomial.C (∑ l : Fin n, MvPolynomial.pderiv l (U i) * V l)) := by
        have hrew : ∑ l : Fin n, Polynomial.C (MvPolynomial.pderiv l (U i)) * H l -
            Polynomial.X ^ b * Polynomial.C (∑ l : Fin n, MvPolynomial.pderiv l (U i) * V l) =
            ∑ l : Fin n, Polynomial.C (MvPolynomial.pderiv l (U i)) *
              (Polynomial.X ^ (b + 1) * RB l) := by
          simp only [H, map_sum, map_mul, Finset.mul_sum, mul_add, Finset.sum_add_distrib]
          have hswap : (∑ l : Fin n, Polynomial.C (MvPolynomial.pderiv l (U i)) *
              (Polynomial.X ^ b * Polynomial.C (V l))) =
              ∑ l : Fin n, Polynomial.X ^ b *
                (Polynomial.C (MvPolynomial.pderiv l (U i)) * Polynomial.C (V l)) :=
            Finset.sum_congr rfl fun l _ => by ring
          rw [hswap, add_sub_cancel_left]
        rw [hrew]
        refine Finset.dvd_sum fun l _ => ?_
        exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
      have hdiv_b1 : Polynomial.X ^ (b + 1) ∣
          (MvPolynomial.aeval B (U i) - Polynomial.C (U i) -
            Polynomial.X ^ b * Polynomial.C (∑ l : Fin n, MvPolynomial.pderiv l (U i) * V l)) := by
        have h2b : b + 1 ≤ 2 * b := by omega
        have htay' := dvd_trans (pow_dvd_pow Polynomial.X h2b) htay
        have hadd := dvd_add htay' hdiv_sum
        convert hadd using 1; ring
      have hmul := mul_dvd_mul_left (Polynomial.X ^ a) hdiv_b1
      rw [← pow_add, ← add_assoc] at hmul
      convert hmul using 1
      rw [pow_add]; ring
    -- Term 2: X^(a+1) * (substPoly B (RA i) - RA i)
    have ht2 : Polynomial.X ^ (a + b + 1) ∣
        (Polynomial.X ^ (a + 1) * substPoly B (RA i) - Polynomial.X ^ (a + 1) * RA i) := by
      have hd := substPoly_add_dvd (RA i) (idFlow n) H b hH_dvd
      have hsub_id : substPoly (idFlow n) (RA i) = RA i := by
        refine poly_eq_of_evalTX_eq fun t x => ?_
        rw [evalTX_substPoly, evalFlow_idFlow]
      have hB_id : (fun l => idFlow n l + H l) = B := hB_H.symm
      rw [hB_id, hsub_id] at hd
      have hmul := mul_dvd_mul_left (Polynomial.X ^ (a + 1)) hd
      rw [← pow_add, show a + 1 + b = a + b + 1 by omega] at hmul
      convert hmul using 1; ring
    have htotal : compFlow A B i -
        (Polynomial.C (MvPolynomial.X i) +
          Polynomial.X ^ b * Polynomial.C (V i) + Polynomial.X ^ (b + 1) * RB i +
          Polynomial.X ^ a * Polynomial.C (U i) + Polynomial.X ^ (a + 1) * RA i +
          Polynomial.X ^ (a + b) *
            Polynomial.C (∑ l : Fin n, MvPolynomial.pderiv l (U i) * V l)) =
        (Polynomial.X ^ a * MvPolynomial.aeval B (U i) -
          Polynomial.X ^ a * Polynomial.C (U i) -
          Polynomial.X ^ (a + b) * Polynomial.C (∑ l, MvPolynomial.pderiv l (U i) * V l)) +
        (Polynomial.X ^ (a + 1) * substPoly B (RA i) - Polynomial.X ^ (a + 1) * RA i) := by
      rw [hcomp, hBeq i]; ring
    rw [htotal]
    exact dvd_add ht1 ht2
  -- Subtract Q∘P and P∘Q
  have hdiff : ∀ i, Polynomial.X ^ (d₁ + d₂ + 1) ∣
      (compFlow Q P i - compFlow P Q i -
        Polynomial.X ^ (d₁ + d₂) *
          Polynomial.C (∑ l : Fin n, (MvPolynomial.pderiv l (Z i) * Y l -
            MvPolynomial.pderiv l (Y i) * Z l))) := by
    intro i
    have hQP := hexp hd₂ hd₁ Q P RQ RP Z Y hQeq hPeq i
    have hPQ := hexp hd₁ hd₂ P Q RP RQ Y Z hPeq hQeq i
    rw [add_comm d₂ d₁] at hQP
    have hsub := dvd_sub hQP hPQ
    convert hsub using 1
    simp only [Finset.sum_sub_distrib, map_sub]
    ring
  -- Now apply Hinv = Qinv ∘ Pinv
  let Hinv : PolyFlow n := compFlow Qinv Pinv
  have hHinv_PQ : compFlow Hinv (compFlow P Q) = idFlow n := by
    simp only [Hinv, compFlow_assoc]
    rw [← compFlow_assoc Qinv Pinv P, hPinv, compFlow_idFlow_right, hQinv]
  have hHinv0 : ∀ i, Polynomial.X ∣ (Hinv i - Polynomial.C (MvPolynomial.X i)) := by
    intro i
    obtain ⟨SQ, hSQ⟩ := hQinv0 i
    have hQinv_eq : Qinv i = Polynomial.C (MvPolynomial.X i) + Polynomial.X * SQ := by
      linear_combination hSQ
    have hstep : Hinv i = Pinv i + Polynomial.X * substPoly Pinv SQ := by
      simp only [Hinv, compFlow, hQinv_eq, substPoly_add, substPoly_mul, substPoly_X,
        substPoly_C, MvPolynomial.aeval_X]
    rw [hstep, show Pinv i + Polynomial.X * substPoly Pinv SQ - Polynomial.C (MvPolynomial.X i) =
      (Pinv i - Polynomial.C (MvPolynomial.X i)) + Polynomial.X * substPoly Pinv SQ by ring]
    exact dvd_add (hPinv0 i) (dvd_mul_right _ _)
  -- Write Δ = Q∘P - P∘Q, so X^(d₁+d₂) ∣ Δ
  let Δ : PolyFlow n := fun l => compFlow Q P l - compFlow P Q l
  have hΔ_dvd : ∀ l, Polynomial.X ^ (d₁ + d₂) ∣ Δ l := by
    intro l
    have h1 := dvd_trans (pow_dvd_pow Polynomial.X (Nat.le_succ (d₁ + d₂))) (hdiff l)
    have h2 : Polynomial.X ^ (d₁ + d₂) ∣
        (Polynomial.X ^ (d₁ + d₂) *
          Polynomial.C (∑ j : Fin n, (MvPolynomial.pderiv j (Z l) * Y j -
            MvPolynomial.pderiv j (Y l) * Z j))) := dvd_mul_right _ _
    simpa [Δ] using dvd_add h1 h2
  intro i
  obtain ⟨S, hS⟩ := hHinv0 i
  have hHinv_eq : Hinv i = Polynomial.C (MvPolynomial.X i) + Polynomial.X * S := by
    linear_combination hS
  have hQP_eq : compFlow Q P = fun l => compFlow P Q l + Δ l := by
    ext l; simp [Δ]
  have hcomp_H : compFlow Qinv (compFlow Pinv (compFlow Q P)) i = compFlow Hinv (compFlow Q P) i := by
    rw [compFlow_assoc]
  rw [hcomp_H]
  have hsub_H : compFlow Hinv (compFlow Q P) i - compFlow Hinv (compFlow P Q) i =
      Δ i + Polynomial.X * (substPoly (compFlow Q P) S - substPoly (compFlow P Q) S) := by
    simp only [compFlow, hHinv_eq, substPoly_add, substPoly_mul, substPoly_X, substPoly_C,
      MvPolynomial.aeval_X, Δ]
    ring
  have hH_id : compFlow Hinv (compFlow P Q) i = Polynomial.C (MvPolynomial.X i) := by
    rw [hHinv_PQ]; rfl
  rw [hH_id] at hsub_H
  have hS_dvd : Polynomial.X ^ (d₁ + d₂ + 1) ∣
      (Polynomial.X * (substPoly (compFlow Q P) S - substPoly (compFlow P Q) S)) := by
    have hd := substPoly_add_dvd S (compFlow P Q) Δ (d₁ + d₂) hΔ_dvd
    rw [← hQP_eq] at hd
    have hmul := mul_dvd_mul_left Polynomial.X hd
    rw [← pow_succ'] at hmul
    exact hmul
  have hgoal : compFlow Hinv (compFlow Q P) i - Polynomial.C (MvPolynomial.X i) -
      Polynomial.X ^ (d₁ + d₂) *
        Polynomial.C (∑ l : Fin n, (MvPolynomial.pderiv l (Z i) * Y l -
          MvPolynomial.pderiv l (Y i) * Z l)) =
      (Δ i - Polynomial.X ^ (d₁ + d₂) *
        Polynomial.C (∑ l : Fin n, (MvPolynomial.pderiv l (Z i) * Y l -
          MvPolynomial.pderiv l (Y i) * Z l))) +
      Polynomial.X * (substPoly (compFlow Q P) S - substPoly (compFlow P Q) S) := by
    rw [hsub_H]; ring
  rw [hgoal]
  exact dvd_add (hdiff i) hS_dvd

/-! #### Elementary flows of `X j` and reachability -/

private noncomputable def elemFlowAux {n : ℕ} (PX : Fin n → MvPolynomial (Fin n) ℝ) :
    (k : ℕ) → k < n → Polynomial (MvPolynomial (Fin n) ℝ)
  | k, hk =>
    let prev : Fin n → Polynomial (MvPolynomial (Fin n) ℝ) :=
      fun l => if h : l.val < k then elemFlowAux PX l.val (lt_trans h hk) else 0
    Polynomial.C (MvPolynomial.X ⟨k, hk⟩) + polyInt (MvPolynomial.aeval prev (PX ⟨k, hk⟩))

private noncomputable def elemFlow {n : ℕ} (PX : Fin n → MvPolynomial (Fin n) ℝ) : PolyFlow n :=
  fun i => elemFlowAux PX i.val i.isLt

private lemma elemFlow_coeff_zero {n : ℕ} (PX : Fin n → MvPolynomial (Fin n) ℝ) (i : Fin n) :
    (elemFlow PX i).coeff 0 = MvPolynomial.X i := by
  rw [elemFlow, elemFlowAux]
  simp [polyInt_coeff_zero]

private lemma evalFlow_elemFlow_zero {n : ℕ} (PX : Fin n → MvPolynomial (Fin n) ℝ)
    (x : Fin n → ℝ) : evalFlow (elemFlow PX) 0 x = x := by
  ext i
  simp [evalFlow, evalTX_zero_t, elemFlow_coeff_zero]

private lemma hasDerivAt_evalFlow_elemFlow {n : ℕ}
    {PX : Fin n → MvPolynomial (Fin n) ℝ} {Xv : (Fin n → ℝ) → Fin n → ℝ}
    (hPX_eval : ∀ i x, MvPolynomial.eval x (PX i) = Xv x i)
    (hPX_lt : ∀ i, ∀ l ∈ (PX i).vars, l < i)
    (x : Fin n → ℝ) (t : ℝ) :
    HasDerivAt (fun s => evalFlow (elemFlow PX) s x)
      (Xv (evalFlow (elemFlow PX) t x)) t := by
  rw [hasDerivAt_pi]
  intro i
  have hder := hasDerivAt_evalTX (elemFlow PX i) x t
  have hval : evalTX t x (elemFlow PX i).derivative = Xv (evalFlow (elemFlow PX) t x) i := by
    conv_lhs => rw [elemFlow, elemFlowAux]
    simp only [Polynomial.derivative_add, Polynomial.derivative_C, zero_add,
      derivative_polyInt, evalTX_aeval]
    rw [← hPX_eval i]
    apply mvPoly_eval_eq_of_eq_on_vars
    intro l hl
    have hlt : l.val < i.val := hPX_lt i l hl
    simp only [evalFlow, dif_pos hlt, elemFlow]
  rw [hval] at hder
  exact hder

private lemma elemFlow_coeff_one {n : ℕ} {PX : Fin n → MvPolynomial (Fin n) ℝ}
    (hPX_lt : ∀ i, ∀ l ∈ (PX i).vars, l < i) (i : Fin n) :
    (elemFlow PX i).coeff 1 = PX i := by
  rw [elemFlow, elemFlowAux]
  simp only [Polynomial.coeff_add, Polynomial.coeff_C_succ, zero_add, polyInt_coeff_one]
  refine MvPolynomial.funext fun x => ?_
  have h0 : MvPolynomial.eval x
      ((MvPolynomial.aeval (fun l : Fin n => if h : l.val < i.val then
        elemFlowAux PX l.val (lt_trans h i.isLt) else 0) (PX i)).coeff 0) =
      evalTX 0 x (MvPolynomial.aeval (fun l : Fin n => if h : l.val < i.val then
        elemFlowAux PX l.val (lt_trans h i.isLt) else 0) (PX i)) := (evalTX_zero_t x _).symm
  rw [h0, evalTX_aeval]
  apply mvPoly_eval_eq_of_eq_on_vars
  intro l hl
  have hlt : l.val < i.val := hPX_lt i l hl
  simp only [evalFlow, dif_pos hlt]
  exact congrFun (evalFlow_elemFlow_zero PX x) l

private lemma elemFlow_taylor {n : ℕ} {PX : Fin n → MvPolynomial (Fin n) ℝ}
    (hPX_lt : ∀ i, ∀ l ∈ (PX i).vars, l < i) (i : Fin n) :
    Polynomial.X ^ 2 ∣
      (elemFlow PX i - Polynomial.C (MvPolynomial.X i) - Polynomial.X ^ 1 * Polynomial.C (PX i)) := by
  rw [Polynomial.X_pow_dvd_iff]
  intro k hk
  interval_cases k
  · simp [elemFlow_coeff_zero]
  · simp [elemFlow_coeff_one hPX_lt]

private lemma elemFlow_add {n : ℕ}
    {PX : Fin n → MvPolynomial (Fin n) ℝ} {Xv : (Fin n → ℝ) → Fin n → ℝ}
    (hPX_eval : ∀ i x, MvPolynomial.eval x (PX i) = Xv x i)
    (hPX_lt : ∀ i, ∀ l ∈ (PX i).vars, l < i)
    (t₁ t₂ : ℝ) (x : Fin n → ℝ) :
    evalFlow (elemFlow PX) t₁ (evalFlow (elemFlow PX) t₂ x) =
      evalFlow (elemFlow PX) (t₁ + t₂) x := by
  have hind : ∀ (k : ℕ) (hk : k < n) (t : ℝ),
      evalFlow (elemFlow PX) t (evalFlow (elemFlow PX) t₂ x) ⟨k, hk⟩ =
      evalFlow (elemFlow PX) (t + t₂) x ⟨k, hk⟩ := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro hk t
      let f : ℝ → ℝ := fun s =>
        evalFlow (elemFlow PX) s (evalFlow (elemFlow PX) t₂ x) ⟨k, hk⟩ -
        evalFlow (elemFlow PX) (s + t₂) x ⟨k, hk⟩
      have hf_deriv : ∀ s, HasDerivAt f 0 s := by
        intro s
        have h1 := (hasDerivAt_pi.mp
          (hasDerivAt_evalFlow_elemFlow hPX_eval hPX_lt (evalFlow (elemFlow PX) t₂ x) s)) ⟨k, hk⟩
        have h2 := ((hasDerivAt_pi.mp
          (hasDerivAt_evalFlow_elemFlow hPX_eval hPX_lt x (s + t₂))) ⟨k, hk⟩).comp s
            ((hasDerivAt_id s).add_const t₂)
        have hsub := h1.sub h2
        have hzero : Xv (evalFlow (elemFlow PX) s (evalFlow (elemFlow PX) t₂ x)) ⟨k, hk⟩ -
            Xv (evalFlow (elemFlow PX) (s + t₂) x) ⟨k, hk⟩ * 1 = 0 := by
          rw [mul_one, ← hPX_eval, ← hPX_eval, sub_eq_zero]
          apply mvPoly_eval_eq_of_eq_on_vars
          intro l hl
          exact ih l.val (hPX_lt ⟨k, hk⟩ l hl) l.isLt s
        rw [hzero] at hsub
        exact hsub
      have hconst := is_const_of_deriv_eq_zero (fun s => (hf_deriv s).differentiableAt)
        (fun s => (hf_deriv s).deriv) t 0
      have hf0 : f 0 = 0 := by
        simp [f, evalFlow_elemFlow_zero]
      exact sub_eq_zero.mp (hconst.trans hf0)
  ext i
  exact hind i.val i.isLt t₁

private lemma reaches_trans {n m : ℕ} {X : Fin m → (Fin n → ℝ) → Fin n → ℝ}
    (hS : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (X j))
    {x y z : Fin n → ℝ} {T₁ T₂ : ℝ}
    (h1 : Reaches X x y T₁) (h2 : Reaches X y z T₂) :
    Reaches X x z (T₁ + T₂) := by
  obtain ⟨hT1, γ₁, u₁, hγ1c, hu1m, hu1b, hγ1e, hγ1int⟩ := h1
  obtain ⟨hT2, γ₂, u₂, hγ2c, hu2m, hu2b, hγ2e, hγ2int⟩ := h2
  have hγ2_0 : γ₂ 0 = y := by
    have := hγ2int 0 ⟨le_rfl, hT2⟩
    simpa using this
  let γ : ℝ → Fin n → ℝ := fun t => if t ≤ T₁ then γ₁ t else γ₂ (t - T₁)
  let u : ℝ → Fin m → ℝ := fun s => if s ≤ T₁ then u₁ s else u₂ (s - T₁)
  have hγc : Continuous γ := by
    refine Continuous.if_le hγ1c (hγ2c.comp (continuous_id.sub continuous_const))
      continuous_id continuous_const fun t ht => ?_
    simp [ht, hγ1e, hγ2_0]
  have hum : Measurable u :=
    Measurable.ite measurableSet_Iic hu1m (hu2m.comp (measurable_id.sub measurable_const))
  have hub : ∀ s, ∑ j, u s j ^ 2 ≤ 1 := by
    intro s; simp only [u]; split_ifs
    · exact hu1b s
    · exact hu2b (s - T₁)
  have hint_fn : ∀ (γ' : ℝ → Fin n → ℝ) (u' : ℝ → Fin m → ℝ),
      Continuous γ' → Measurable u' → (∀ s, ∑ j, u' s j ^ 2 ≤ 1) →
      ∀ a b : ℝ, IntervalIntegrable (fun s => ∑ j, u' s j • X j (γ' s)) volume a b := by
    intro γ' u' hγ'c hu'm hu'b a b
    have hsum_int : IntervalIntegrable (∑ j : Fin m, fun s => u' s j • X j (γ' s)) volume a b := by
      refine IntervalIntegrable.sum (Finset.univ : Finset (Fin m))
        (f := fun j s => u' s j • X j (γ' s)) fun j _ => ?_
      have hXcont : Continuous (fun s => X j (γ' s)) := (hS j).continuous.comp hγ'c
      have hmeas : AEStronglyMeasurable (fun s => u' s j • X j (γ' s)) (volume.restrict (Set.uIoc a b)) :=
        (((continuous_apply j).measurable.comp hu'm).aestronglyMeasurable).smul
          hXcont.aestronglyMeasurable
      obtain ⟨M, hM⟩ := (isCompact_uIcc (a := a) (b := b)).exists_bound_of_continuousOn hXcont.continuousOn
      refine (intervalIntegrable_const (c := M)).mono_fun' hmeas ?_
      filter_upwards [ae_restrict_mem measurableSet_uIoc] with s hs
      have hu_le : |u' s j| ≤ 1 := by
        have hsq : u' s j ^ 2 ≤ 1 := le_trans
          (Finset.single_le_sum (fun k _ => sq_nonneg (u' s k)) (Finset.mem_univ j)) (hu'b s)
        nlinarith [abs_nonneg (u' s j), sq_abs (u' s j)]
      calc ‖u' s j • X j (γ' s)‖ = |u' s j| * ‖X j (γ' s)‖ := by rw [norm_smul, Real.norm_eq_abs]
        _ ≤ 1 * M := mul_le_mul hu_le (hM s (Set.uIoc_subset_uIcc hs)) (norm_nonneg _) zero_le_one
        _ = M := one_mul M
    have hfun_eq : (∑ j : Fin m, fun s => u' s j • X j (γ' s)) =
        fun s => ∑ j : Fin m, u' s j • X j (γ' s) := by
      ext s i; simp [Finset.sum_apply]
    rwa [hfun_eq] at hsum_int
  refine ⟨add_nonneg hT1 hT2, γ, u, hγc, hum, hub, ?_, ?_⟩
  · simp only [γ]
    split_ifs with h
    · have hT20 : T₂ = 0 := by linarith
      rw [hT20, add_zero, hγ1e, ← hγ2_0, ← hT20, hγ2e]
    · simp [hγ2e]
  · intro t ⟨ht0, ht12⟩
    by_cases ht1 : t ≤ T₁
    · simp only [γ, if_pos ht1]
      rw [hγ1int t ⟨ht0, ht1⟩]
      congr 1
      apply intervalIntegral.integral_congr_ae
      filter_upwards with s hs
      rw [Set.uIoc_of_le ht0] at hs
      have hs1 : s ≤ T₁ := le_trans hs.2 ht1
      simp [u, hs1]
    · push Not at ht1
      simp only [γ, if_neg (not_le.mpr ht1)]
      have hsplit := intervalIntegral.integral_add_adjacent_intervals
        (hint_fn γ u hγc hum hub 0 T₁) (hint_fn γ u hγc hum hub T₁ t)
      rw [← hsplit]
      have hI1 : (∫ s in (0 : ℝ)..T₁, ∑ j, u s j • X j (γ s)) =
          ∫ s in (0 : ℝ)..T₁, ∑ j, u₁ s j • X j (γ₁ s) := by
        apply intervalIntegral.integral_congr_ae
        filter_upwards with s hs
        rw [Set.uIoc_of_le hT1] at hs
        simp [u, γ, hs.2]
      have hI2 : (∫ s in T₁..t, ∑ j, u s j • X j (γ s)) =
          ∫ s in (0 : ℝ)..(t - T₁), ∑ j, u₂ s j • X j (γ₂ s) := by
        have hcongr : (∫ s in T₁..t, ∑ j, u s j • X j (γ s)) =
            ∫ s in T₁..t, ∑ j, u₂ (s - T₁) j • X j (γ₂ (s - T₁)) := by
          apply intervalIntegral.integral_congr_ae
          filter_upwards with s hs
          rw [Set.uIoc_of_le ht1.le] at hs
          simp [u, γ, not_le.mpr hs.1]
        rw [hcongr]
        simpa [sub_self] using intervalIntegral.integral_comp_sub_right
          (fun s => ∑ j, u₂ s j • X j (γ₂ s)) T₁ (a := T₁) (b := t)
      rw [hI1, hI2]
      have hy := hγ1int T₁ ⟨hT1, le_rfl⟩
      rw [hγ1e] at hy
      have hz := hγ2int (t - T₁) ⟨by linarith, by linarith⟩
      rw [← add_assoc, ← hy, ← hz]

private lemma reaches_elemFlow {n m : ℕ} {X : Fin m → (Fin n → ℝ) → Fin n → ℝ}
    {PX : Fin m → Fin n → MvPolynomial (Fin n) ℝ}
    (hPX_eval : ∀ j i x, MvPolynomial.eval x (PX j i) = X j x i)
    (hPX_lt : ∀ j i, ∀ l ∈ (PX j i).vars, l < i)
    (j : Fin m) (t : ℝ) (x : Fin n → ℝ) :
    Reaches X x (evalFlow (elemFlow (PX j)) t x) |t| := by
  by_cases ht : 0 ≤ t
  · rw [abs_of_nonneg ht]
    refine ⟨ht, fun s => evalFlow (elemFlow (PX j)) s x, fun _ => Pi.single j (1 : ℝ),
      (contDiff_evalFlow _).continuous.comp (continuous_id.prodMk continuous_const),
      measurable_const, ?_, rfl, ?_⟩
    · intro _
      rw [Finset.sum_eq_single j]
      · simp
      · intro k _ hk; simp [Pi.single_eq_of_ne hk]
      · intro hnot; exact absurd (Finset.mem_univ j) hnot
    · intro s _
      have hderiv : ∀ r ∈ Set.uIcc 0 s,
          HasDerivAt (fun r => evalFlow (elemFlow (PX j)) r x)
            (∑ k : Fin m, (Pi.single (M := fun _ : Fin m => ℝ) j (1 : ℝ) k) •
              X k (evalFlow (elemFlow (PX j)) r x)) r := by
        intro r _
        convert hasDerivAt_evalFlow_elemFlow (hPX_eval j) (hPX_lt j) x r using 1
        rw [Finset.sum_eq_single j]
        · simp
        · intro k _ hkj; simp [Pi.single_eq_of_ne hkj]
        · intro hnot; exact absurd (Finset.mem_univ j) hnot
      have hint : IntervalIntegrable
          (fun r => ∑ k : Fin m, (Pi.single (M := fun _ : Fin m => ℝ) j (1 : ℝ) k) •
            X k (evalFlow (elemFlow (PX j)) r x))
          volume 0 s := by
        have hcont : Continuous (fun r =>
            ∑ k : Fin m, (Pi.single (M := fun _ : Fin m => ℝ) j (1 : ℝ) k) •
              X k (evalFlow (elemFlow (PX j)) r x)) := by
          refine continuous_finsetSum _ fun k _ => ?_
          have hXk : Continuous (X k) := continuous_pi fun i => by
            simpa [hPX_eval k i] using (contDiff_mvPoly_eval (PX k i)).continuous
          exact (hXk.comp ((contDiff_evalFlow _).continuous.comp
            (continuous_id.prodMk continuous_const))).const_smul
              (Pi.single (M := fun _ : Fin m => ℝ) j (1 : ℝ) k)
        exact hcont.intervalIntegrable 0 s
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
      rw [hftc, evalFlow_elemFlow_zero]
      abel
  · push Not at ht
    rw [abs_of_neg ht]
    refine ⟨by linarith, fun s => evalFlow (elemFlow (PX j)) (-s) x, fun _ => -(Pi.single j (1 : ℝ)),
      (contDiff_evalFlow _).continuous.comp (continuous_neg.prodMk continuous_const),
      measurable_const, ?_, by simp, ?_⟩
    · intro _
      rw [Finset.sum_eq_single j]
      · simp
      · intro k _ hk; simp [Pi.single_eq_of_ne hk]
      · intro hnot; exact absurd (Finset.mem_univ j) hnot
    · intro s _
      have hderiv : ∀ r ∈ Set.uIcc 0 s,
          HasDerivAt (fun r => evalFlow (elemFlow (PX j)) (-r) x)
            (∑ k : Fin m, (-(Pi.single (M := fun _ : Fin m => ℝ) j (1 : ℝ))) k •
              X k (evalFlow (elemFlow (PX j)) (-r) x)) r := by
        intro r _
        have h1 : HasDerivAt (fun r => evalFlow (elemFlow (PX j)) (-r) x)
            (-(X j (evalFlow (elemFlow (PX j)) (-r) x))) r := by
          have hcomp := (hasDerivAt_evalFlow_elemFlow (hPX_eval j) (hPX_lt j) x (-r)).scomp r
            (hasDerivAt_neg r)
          rw [neg_one_smul] at hcomp
          exact hcomp
        have hsum : (∑ k : Fin m, (-(Pi.single (M := fun _ : Fin m => ℝ) j (1 : ℝ))) k •
            X k (evalFlow (elemFlow (PX j)) (-r) x)) =
            -(X j (evalFlow (elemFlow (PX j)) (-r) x)) := by
          rw [Finset.sum_eq_single j]
          · simp
          · intro k _ hkj; simp [Pi.single_eq_of_ne hkj]
          · intro hnot; exact absurd (Finset.mem_univ j) hnot
        rw [hsum]
        exact h1
      have hint : IntervalIntegrable
          (fun r => ∑ k : Fin m, (-(Pi.single (M := fun _ : Fin m => ℝ) j (1 : ℝ))) k •
            X k (evalFlow (elemFlow (PX j)) (-r) x)) volume 0 s := by
        have hcont : Continuous (fun r =>
            ∑ k : Fin m, (-(Pi.single (M := fun _ : Fin m => ℝ) j (1 : ℝ))) k •
              X k (evalFlow (elemFlow (PX j)) (-r) x)) := by
          refine continuous_finsetSum _ fun k _ => ?_
          have hXk : Continuous (X k) := continuous_pi fun i => by
            simpa [hPX_eval k i] using (contDiff_mvPoly_eval (PX k i)).continuous
          exact (hXk.comp ((contDiff_evalFlow _).continuous.comp
            (continuous_neg.prodMk continuous_const))).const_smul
              ((-(Pi.single (M := fun _ : Fin m => ℝ) j (1 : ℝ))) k)
        exact hcont.intervalIntegrable 0 s
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
      rw [hftc, neg_zero, evalFlow_elemFlow_zero]
      abel

/-! #### Commutator flows for arbitrary `BracketTree` -/

private noncomputable def treePoly {n m : ℕ} (PX : Fin m → Fin n → MvPolynomial (Fin n) ℝ) :
    BracketTree m → Fin n → MvPolynomial (Fin n) ℝ
  | .leaf j => PX j
  | .node t₁ t₂ => fun i =>
      ∑ l : Fin n, (MvPolynomial.pderiv l (treePoly PX t₂ i) * treePoly PX t₁ l -
        MvPolynomial.pderiv l (treePoly PX t₁ i) * treePoly PX t₂ l)

private lemma eval_treePoly {n m : ℕ} {X : Fin m → (Fin n → ℝ) → Fin n → ℝ}
    {PX : Fin m → Fin n → MvPolynomial (Fin n) ℝ}
    (hPX_eval : ∀ j i x, MvPolynomial.eval x (PX j i) = X j x i)
    (t : BracketTree m) (x : Fin n → ℝ) (i : Fin n) :
    MvPolynomial.eval x (treePoly PX t i) = t.eval X x i := by
  induction t generalizing x i with
  | leaf j => exact hPX_eval j i x
  | node t₁ t₂ ih₁ ih₂ =>
    have hfd : ∀ (F : (Fin n → ℝ) → Fin n → ℝ) (P : Fin n → MvPolynomial (Fin n) ℝ),
        (∀ y k, MvPolynomial.eval y (P k) = F y k) →
        ∀ v : Fin n → ℝ, fderiv ℝ F x v i =
          ∑ l : Fin n, MvPolynomial.eval x (MvPolynomial.pderiv l (P i)) * v l := by
      intro F P hFP v
      have hdiff : DifferentiableAt ℝ F x :=
        differentiableAt_pi.mpr fun k => by
          have : (fun y => F y k) = fun y => MvPolynomial.eval y (P k) :=
            funext fun y => (hFP y k).symm
          rw [this]
          exact ((contDiff_mvPoly_eval (P k)).differentiable (by simp)) x
      have hproj : HasFDerivAt (fun y : Fin n → ℝ => F y i)
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).comp
            (fderiv ℝ F x)) x :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).hasFDerivAt.comp x
          hdiff.hasFDerivAt
      have heq : fderiv ℝ (fun y : Fin n → ℝ => F y i) x v = fderiv ℝ F x v i := by
        simpa using congrArg (fun L => L v) hproj.fderiv
      rw [← heq]
      have hfun : (fun y : Fin n → ℝ => F y i) = fun y => MvPolynomial.eval y (P i) :=
        funext fun y => (hFP y i).symm
      rw [hfun]
      exact fderiv_mvPoly_eval (P i) x v
    simp only [treePoly, BracketTree.eval, bracket, Pi.sub_apply, map_sum, map_sub, map_mul,
      Finset.sum_sub_distrib]
    rw [hfd (t₂.eval X) (treePoly PX t₂) (fun y k => ih₂ y k) (t₁.eval X x),
      hfd (t₁.eval X) (treePoly PX t₁) (fun y k => ih₁ y k) (t₂.eval X x)]
    congr 1
    · refine Finset.sum_congr rfl fun l _ => by rw [ih₁ x l]
    · refine Finset.sum_congr rfl fun l _ => by rw [ih₂ x l]

private noncomputable def treeFlowPair {n m : ℕ} (PX : Fin m → Fin n → MvPolynomial (Fin n) ℝ) :
    BracketTree m → PolyFlow n × PolyFlow n
  | .leaf j => (elemFlow (PX j), negFlow (elemFlow (PX j)))
  | .node t₁ t₂ =>
      let p₁ := treeFlowPair PX t₁
      let p₂ := treeFlowPair PX t₂
      (compFlow p₂.2 (compFlow p₁.2 (compFlow p₂.1 p₁.1)),
       compFlow p₁.2 (compFlow p₂.2 (compFlow p₁.1 p₂.1)))

private noncomputable def treeFlowPos {n m : ℕ} (PX : Fin m → Fin n → MvPolynomial (Fin n) ℝ)
    (t : BracketTree m) : PolyFlow n := (treeFlowPair PX t).1

private noncomputable def treeFlowNeg {n m : ℕ} (PX : Fin m → Fin n → MvPolynomial (Fin n) ℝ)
    (t : BracketTree m) : PolyFlow n := (treeFlowPair PX t).2

private def treeSteps {m : ℕ} : BracketTree m → ℕ
  | .leaf _ => 1
  | .node t₁ t₂ => 2 * treeSteps t₁ + 2 * treeSteps t₂

private lemma treeSteps_pos {m : ℕ} (t : BracketTree m) : 1 ≤ treeSteps t := by
  induction t with
  | leaf _ => exact le_rfl
  | node t₁ t₂ ih₁ _ => simp only [treeSteps]; omega

private lemma treeFlow_invariants {n m : ℕ} {X : Fin m → (Fin n → ℝ) → Fin n → ℝ}
    {PX : Fin m → Fin n → MvPolynomial (Fin n) ℝ}
    (hS : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (X j))
    (hPX_eval : ∀ j i x, MvPolynomial.eval x (PX j i) = X j x i)
    (hPX_lt : ∀ j i, ∀ l ∈ (PX j i).vars, l < i)
    (t : BracketTree m) :
    compFlow (treeFlowNeg PX t) (treeFlowPos PX t) = idFlow n ∧
    compFlow (treeFlowPos PX t) (treeFlowNeg PX t) = idFlow n ∧
    (∀ i, Polynomial.X ∣ (treeFlowPos PX t i - Polynomial.C (MvPolynomial.X i))) ∧
    (∀ i, Polynomial.X ∣ (treeFlowNeg PX t i - Polynomial.C (MvPolynomial.X i))) ∧
    (∀ (s : ℝ) (x : Fin n → ℝ),
      Reaches X x (evalFlow (treeFlowPos PX t) s x) ((treeSteps t : ℝ) * |s|)) ∧
    (∀ (s : ℝ) (x : Fin n → ℝ),
      Reaches X x (evalFlow (treeFlowNeg PX t) s x) ((treeSteps t : ℝ) * |s|)) ∧
    (∀ i, Polynomial.X ^ (t.weight + 1) ∣
      (treeFlowPos PX t i - Polynomial.C (MvPolynomial.X i) -
        Polynomial.X ^ t.weight * Polynomial.C (treePoly PX t i))) := by
  have hcomp_dvd : ∀ {F G : PolyFlow n},
      (∀ i, Polynomial.X ∣ (F i - Polynomial.C (MvPolynomial.X i))) →
      (∀ i, Polynomial.X ∣ (G i - Polynomial.C (MvPolynomial.X i))) →
      ∀ i, Polynomial.X ∣ (compFlow F G i - Polynomial.C (MvPolynomial.X i)) := by
    intro F G hF hG i
    obtain ⟨S, hSF⟩ := hF i
    have hFeq : F i = Polynomial.C (MvPolynomial.X i) + Polynomial.X * S := by linear_combination hSF
    have hstep : compFlow F G i = G i + Polynomial.X * substPoly G S := by
      simp only [compFlow, hFeq, substPoly_add, substPoly_mul, substPoly_X, substPoly_C,
        MvPolynomial.aeval_X]
    rw [hstep, show G i + Polynomial.X * substPoly G S - Polynomial.C (MvPolynomial.X i) =
      (G i - Polynomial.C (MvPolynomial.X i)) + Polynomial.X * substPoly G S by ring]
    exact dvd_add (hG i) (dvd_mul_right _ _)
  induction t with
  | leaf j =>
    have hnp : compFlow (negFlow (elemFlow (PX j))) (elemFlow (PX j)) = idFlow n := by
      refine polyFlow_eq_of_evalFlow_eq fun s x => ?_
      rw [evalFlow_compFlow, evalFlow_negFlow, elemFlow_add (hPX_eval j) (hPX_lt j),
        neg_add_cancel, evalFlow_elemFlow_zero, evalFlow_idFlow]
    have hpn : compFlow (elemFlow (PX j)) (negFlow (elemFlow (PX j))) = idFlow n := by
      refine polyFlow_eq_of_evalFlow_eq fun s x => ?_
      rw [evalFlow_compFlow, evalFlow_negFlow, elemFlow_add (hPX_eval j) (hPX_lt j),
        add_neg_cancel, evalFlow_elemFlow_zero, evalFlow_idFlow]
    have hpos0 : ∀ i, Polynomial.X ∣ (elemFlow (PX j) i - Polynomial.C (MvPolynomial.X i)) := by
      intro i
      rw [← pow_one Polynomial.X, Polynomial.X_pow_dvd_iff]
      intro k hk
      interval_cases k
      simp [elemFlow_coeff_zero]
    have hneg0 : ∀ i, Polynomial.X ∣
        (negFlow (elemFlow (PX j)) i - Polynomial.C (MvPolynomial.X i)) := by
      intro i
      rw [← pow_one Polynomial.X, Polynomial.X_pow_dvd_iff]
      intro k hk
      interval_cases k
      simp only [Polynomial.coeff_sub, Polynomial.coeff_C_zero, sub_eq_zero]
      refine MvPolynomial.funext fun x => ?_
      rw [← evalTX_zero_t, negFlow, evalTX_neg_X, neg_zero, evalTX_zero_t, elemFlow_coeff_zero]
    refine ⟨hnp, hpn, hpos0, hneg0, ?_, ?_, elemFlow_taylor (hPX_lt j)⟩
    · intro s x
      simpa [treeFlowPos, treeFlowPair, treeSteps] using reaches_elemFlow hPX_eval hPX_lt j s x
    · intro s x
      simpa [treeFlowNeg, treeFlowPair, treeSteps, evalFlow_negFlow, abs_neg] using
        reaches_elemFlow hPX_eval hPX_lt j (-s) x
  | node t₁ t₂ ih₁ ih₂ =>
    obtain ⟨hnp1, hpn1, hp01, hn01, hpr1, hnr1, htay1⟩ := ih₁
    obtain ⟨hnp2, hpn2, hp02, hn02, hpr2, hnr2, htay2⟩ := ih₂
    have hpos_def : treeFlowPos PX (.node t₁ t₂) =
        compFlow (treeFlowNeg PX t₂)
          (compFlow (treeFlowNeg PX t₁) (compFlow (treeFlowPos PX t₂) (treeFlowPos PX t₁))) := rfl
    have hneg_def : treeFlowNeg PX (.node t₁ t₂) =
        compFlow (treeFlowNeg PX t₁)
          (compFlow (treeFlowNeg PX t₂) (compFlow (treeFlowPos PX t₁) (treeFlowPos PX t₂))) := rfl
    have hnp : compFlow (treeFlowNeg PX (.node t₁ t₂)) (treeFlowPos PX (.node t₁ t₂)) = idFlow n := by
      refine polyFlow_eq_of_evalFlow_eq fun s x => ?_
      have h1 : ∀ y, evalFlow (treeFlowNeg PX t₁) s (evalFlow (treeFlowPos PX t₁) s y) = y := fun y => by
        rw [← evalFlow_compFlow, hnp1, evalFlow_idFlow]
      have h2 : ∀ y, evalFlow (treeFlowPos PX t₁) s (evalFlow (treeFlowNeg PX t₁) s y) = y := fun y => by
        rw [← evalFlow_compFlow, hpn1, evalFlow_idFlow]
      have h3 : ∀ y, evalFlow (treeFlowNeg PX t₂) s (evalFlow (treeFlowPos PX t₂) s y) = y := fun y => by
        rw [← evalFlow_compFlow, hnp2, evalFlow_idFlow]
      have h4 : ∀ y, evalFlow (treeFlowPos PX t₂) s (evalFlow (treeFlowNeg PX t₂) s y) = y := fun y => by
        rw [← evalFlow_compFlow, hpn2, evalFlow_idFlow]
      rw [hpos_def, hneg_def]
      simp only [evalFlow_compFlow, evalFlow_idFlow, h4, h2, h3, h1]
    have hpn : compFlow (treeFlowPos PX (.node t₁ t₂)) (treeFlowNeg PX (.node t₁ t₂)) = idFlow n := by
      refine polyFlow_eq_of_evalFlow_eq fun s x => ?_
      have h1 : ∀ y, evalFlow (treeFlowNeg PX t₁) s (evalFlow (treeFlowPos PX t₁) s y) = y := fun y => by
        rw [← evalFlow_compFlow, hnp1, evalFlow_idFlow]
      have h2 : ∀ y, evalFlow (treeFlowPos PX t₁) s (evalFlow (treeFlowNeg PX t₁) s y) = y := fun y => by
        rw [← evalFlow_compFlow, hpn1, evalFlow_idFlow]
      have h3 : ∀ y, evalFlow (treeFlowNeg PX t₂) s (evalFlow (treeFlowPos PX t₂) s y) = y := fun y => by
        rw [← evalFlow_compFlow, hnp2, evalFlow_idFlow]
      have h4 : ∀ y, evalFlow (treeFlowPos PX t₂) s (evalFlow (treeFlowNeg PX t₂) s y) = y := fun y => by
        rw [← evalFlow_compFlow, hpn2, evalFlow_idFlow]
      rw [hpos_def, hneg_def]
      simp only [evalFlow_compFlow, evalFlow_idFlow, h4, h2, h3, h1]
    have hp0 : ∀ i, Polynomial.X ∣
        (treeFlowPos PX (.node t₁ t₂) i - Polynomial.C (MvPolynomial.X i)) :=
      hcomp_dvd hn02 (hcomp_dvd hn01 (hcomp_dvd hp02 hp01))
    have hn0 : ∀ i, Polynomial.X ∣
        (treeFlowNeg PX (.node t₁ t₂) i - Polynomial.C (MvPolynomial.X i)) :=
      hcomp_dvd hn01 (hcomp_dvd hn02 (hcomp_dvd hp01 hp02))
    have hpr : ∀ s x, Reaches X x (evalFlow (treeFlowPos PX (.node t₁ t₂)) s x)
        ((treeSteps (.node t₁ t₂) : ℝ) * |s|) := by
      intro s x
      have h1 := hpr1 s x
      have h2 := hpr2 s (evalFlow (treeFlowPos PX t₁) s x)
      have h3 := hnr1 s (evalFlow (treeFlowPos PX t₂) s (evalFlow (treeFlowPos PX t₁) s x))
      have h4 := hnr2 s (evalFlow (treeFlowNeg PX t₁) s
        (evalFlow (treeFlowPos PX t₂) s (evalFlow (treeFlowPos PX t₁) s x)))
      have htot := reaches_trans hS (reaches_trans hS (reaches_trans hS h1 h2) h3) h4
      convert htot using 1
      · rw [hpos_def]; simp only [evalFlow_compFlow]
      · simp only [treeSteps, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]; ring
    have hnr : ∀ s x, Reaches X x (evalFlow (treeFlowNeg PX (.node t₁ t₂)) s x)
        ((treeSteps (.node t₁ t₂) : ℝ) * |s|) := by
      intro s x
      have h1 := hpr2 s x
      have h2 := hpr1 s (evalFlow (treeFlowPos PX t₂) s x)
      have h3 := hnr2 s (evalFlow (treeFlowPos PX t₁) s (evalFlow (treeFlowPos PX t₂) s x))
      have h4 := hnr1 s (evalFlow (treeFlowNeg PX t₂) s
        (evalFlow (treeFlowPos PX t₁) s (evalFlow (treeFlowPos PX t₂) s x)))
      have htot := reaches_trans hS (reaches_trans hS (reaches_trans hS h1 h2) h3) h4
      convert htot using 1
      · rw [hneg_def]; simp only [evalFlow_compFlow]
      · simp only [treeSteps, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]; ring
    have htay := commutator_poly_expansion t₁.weight_pos t₂.weight_pos hnp1 hnp2 hn01 hn02 htay1 htay2
    exact ⟨hnp, hpn, hp0, hn0, hpr, hnr, htay⟩

/-! ### Section 4: Composed map `G̃`, Jacobian approximation, and volume lower bound -/

private lemma partial_t_treeFlow {n : ℕ} {d : ℕ} (hd : 1 ≤ d)
    {Ψ R : ℝ → (Fin n → ℝ) → (Fin n → ℝ)} {Y : (Fin n → ℝ) → Fin n → ℝ}
    (hY : Continuous Y)
    (hR : ContDiff ℝ (⊤ : ℕ∞) (fun tx : ℝ × (Fin n → ℝ) => R tx.1 tx.2))
    (hΨ : ∀ t x, Ψ t x = x + t ^ d • Y x + t ^ (d + 1) • R t x) :
    ∃ W : ℝ → (Fin n → ℝ) → Fin n → ℝ,
      Continuous (fun tx : ℝ × (Fin n → ℝ) => W tx.1 tx.2) ∧
      (∀ x, W 0 x = Y x) ∧
      ∀ t x, HasDerivAt (fun s => Ψ s x) (((d : ℝ) * t ^ (d - 1)) • W t x) t := by
  let dR : ℝ → (Fin n → ℝ) → Fin n → ℝ := fun t x =>
    fderiv ℝ (fun tx : ℝ × (Fin n → ℝ) => R tx.1 tx.2) (t, x) (1, 0)
  have hdR_cont : Continuous (fun tx : ℝ × (Fin n → ℝ) => dR tx.1 tx.2) :=
    (hR.continuous_fderiv (by simp)).clm_apply continuous_const
  let W : ℝ → (Fin n → ℝ) → Fin n → ℝ := fun t x =>
    Y x + t • ((((d + 1 : ℕ) : ℝ) / (d : ℝ)) • R t x + (t / (d : ℝ)) • dR t x)
  have hW_cont : Continuous (fun tx : ℝ × (Fin n → ℝ) => W tx.1 tx.2) := by
    refine (hY.comp continuous_snd).add (continuous_fst.smul ?_)
    have hc1 : Continuous (fun _ : ℝ × (Fin n → ℝ) => (((d + 1 : ℕ) : ℝ) / (d : ℝ))) :=
      continuous_const
    exact (hc1.smul hR.continuous).add ((continuous_fst.div_const (d : ℝ)).smul hdR_cont)
  refine ⟨W, hW_cont, fun x => by simp [W], fun t x => ?_⟩
  have hR_deriv : HasDerivAt (fun s => R s x) (dR t x) t := by
    have h1 : HasDerivAt (fun s : ℝ => (s, x)) (1, (0 : Fin n → ℝ)) t :=
      (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
    exact ((hR.differentiable (by simp)) (t, x)).hasFDerivAt.comp_hasDerivAt t h1
  have h1 : HasDerivAt (fun s : ℝ => x + s ^ d • Y x) (((d : ℝ) * t ^ (d - 1)) • Y x) t := by
    exact ((hasDerivAt_pow d t).smul_const (Y x)).const_add x
  have h2 : HasDerivAt (fun s : ℝ => s ^ (d + 1) • R s x)
      ((((d + 1 : ℕ) : ℝ) * t ^ d) • R t x + t ^ (d + 1) • dR t x) t := by
    have hsm := (hasDerivAt_pow (d + 1) t).smul hR_deriv
    rw [show ((((d + 1 : ℕ) : ℝ) * t ^ d) • R t x + t ^ (d + 1) • dR t x) =
        t ^ (d + 1) • dR t x + ((↑(d + 1) : ℝ) * t ^ (d + 1 - 1)) • R t x by
      simp only [Nat.add_sub_cancel]; abel]
    exact hsm
  have htot : HasDerivAt (fun s => Ψ s x)
      (((d : ℝ) * t ^ (d - 1)) • Y x +
        ((((d + 1 : ℕ) : ℝ) * t ^ d) • R t x + t ^ (d + 1) • dR t x)) t := by
    have hfun : (fun s => Ψ s x) = fun s => (x + s ^ d • Y x) + s ^ (d + 1) • R s x :=
      funext fun s => hΨ s x
    rw [hfun]
    exact h1.add h2
  convert htot using 1
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpow1 : t ^ (d - 1) * t = t ^ d := by
    rw [← pow_succ, Nat.sub_add_cancel hd]
  ext i
  simp only [W, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  calc (d : ℝ) * t ^ (d - 1) * (Y x i + t * (((d + 1 : ℕ) : ℝ) / (d : ℝ) * R t x i +
          t / (d : ℝ) * dR t x i))
      = (d : ℝ) * t ^ (d - 1) * Y x i +
        ((d : ℝ) * (((d + 1 : ℕ) : ℝ) / (d : ℝ))) * (t ^ (d - 1) * t) * R t x i +
        ((d : ℝ) * (1 / (d : ℝ))) * ((t ^ (d - 1) * t) * t) * dR t x i := by ring
    _ = (d : ℝ) * t ^ (d - 1) * Y x i +
        (((d + 1 : ℕ) : ℝ) * t ^ d * R t x i + t ^ (d + 1) * dR t x i) := by
          rw [mul_div_cancel₀ _ hd0, mul_one_div_cancel hd0, one_mul, hpow1, ← pow_succ]; ring

private def composePref {n : ℕ} (Ψ : Fin n → ℝ → (Fin n → ℝ) → Fin n → ℝ)
    (x₀ : Fin n → ℝ) : (k : ℕ) → k ≤ n → (Fin n → ℝ) → Fin n → ℝ
  | 0, _, _ => x₀
  | k + 1, hk, s => Ψ ⟨k, hk⟩ (s ⟨k, hk⟩) (composePref Ψ x₀ k (Nat.le_of_succ_le hk) s)

private lemma composePref_zero {n : ℕ} {Ψ : Fin n → ℝ → (Fin n → ℝ) → Fin n → ℝ}
    (hΨ_zero : ∀ j x, Ψ j 0 x = x) (x₀ : Fin n → ℝ) :
    ∀ k (hk : k ≤ n), composePref Ψ x₀ k hk 0 = x₀
  | 0, _ => rfl
  | k + 1, hk => by
    simp only [composePref, Pi.zero_apply]
    rw [composePref_zero hΨ_zero x₀ k (Nat.le_of_succ_le hk), hΨ_zero]

private lemma composePref_contDiff {n : ℕ} {Ψ : Fin n → ℝ → (Fin n → ℝ) → Fin n → ℝ}
    (hΨ_cd : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (fun tx : ℝ × (Fin n → ℝ) => Ψ j tx.1 tx.2))
    (x₀ : Fin n → ℝ) :
    ∀ k (hk : k ≤ n), ContDiff ℝ (⊤ : ℕ∞) (composePref Ψ x₀ k hk)
  | 0, _ => contDiff_const
  | k + 1, hk =>
    (hΨ_cd ⟨k, hk⟩).comp
      ((contDiff_apply ℝ ℝ (⟨k, hk⟩ : Fin n)).prodMk
        (composePref_contDiff hΨ_cd x₀ k (Nat.le_of_succ_le hk)))

private lemma composePref_indep {n : ℕ} {Ψ : Fin n → ℝ → (Fin n → ℝ) → Fin n → ℝ}
    (x₀ : Fin n → ℝ) :
    ∀ k (hk : k ≤ n) (s : Fin n → ℝ) (j : Fin n),
      k ≤ j.val → ∀ a : ℝ, composePref Ψ x₀ k hk (Function.update s j a) = composePref Ψ x₀ k hk s
  | 0, _, _, _, _, _ => rfl
  | k + 1, hk, s, j, hkj, a => by
    have hne : (⟨k, hk⟩ : Fin n) ≠ j := fun h => by
      have hval := congrArg Fin.val h
      simp only at hval
      omega
    simp only [composePref, Function.update_of_ne hne]
    rw [composePref_indep x₀ k (Nat.le_of_succ_le hk) s j (by omega) a]

private lemma composePref_deriv {n : ℕ} {Ψ W : Fin n → ℝ → (Fin n → ℝ) → Fin n → ℝ}
    {Y : Fin n → (Fin n → ℝ) → Fin n → ℝ} {d : Fin n → ℕ}
    (hΨ_cd : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (fun tx : ℝ × (Fin n → ℝ) => Ψ j tx.1 tx.2))
    (hΨ_zero : ∀ j x, Ψ j 0 x = x)
    (hW_cont : ∀ j, Continuous (fun tx : ℝ × (Fin n → ℝ) => W j tx.1 tx.2))
    (hW_zero : ∀ j x, W j 0 x = Y j x)
    (hW_deriv : ∀ j t x, HasDerivAt (fun s => Ψ j s x) (((d j : ℝ) * t ^ (d j - 1)) • W j t x) t)
    (x₀ : Fin n → ℝ) (j : Fin n) :
    ∀ (k : ℕ) (hk : k ≤ n), j.val < k →
      ∃ V : (Fin n → ℝ) → Fin n → ℝ,
        Continuous V ∧ V 0 = Y j x₀ ∧
        ∀ s : Fin n → ℝ, fderiv ℝ (composePref Ψ x₀ k hk) s (Pi.single j 1) =
          ((d j : ℝ) * s j ^ (d j - 1)) • V s
  | 0, _, hj => absurd hj (Nat.not_lt_zero _)
  | k + 1, hk, hjk => by
    by_cases heq : j.val = k
    · have hjeq : j = ⟨k, hk⟩ := Fin.ext heq
      subst hjeq
      let V : (Fin n → ℝ) → Fin n → ℝ :=
        fun s => W ⟨k, hk⟩ (s ⟨k, hk⟩) (composePref Ψ x₀ k (Nat.le_of_succ_le hk) s)
      have hV_cont : Continuous V :=
        (hW_cont ⟨k, hk⟩).comp
          ((continuous_apply (⟨k, hk⟩ : Fin n)).prodMk
            (composePref_contDiff hΨ_cd x₀ k (Nat.le_of_succ_le hk)).continuous)
      refine ⟨V, hV_cont, by simp [V, composePref_zero hΨ_zero, hW_zero], fun s => ?_⟩
      have hcurve : (fun t : ℝ => composePref Ψ x₀ (k + 1) hk (s + t • Pi.single ⟨k, hk⟩ (1 : ℝ))) =
          fun t => Ψ ⟨k, hk⟩ (s ⟨k, hk⟩ + t) (composePref Ψ x₀ k (Nat.le_of_succ_le hk) s) := by
        ext t i
        have hupd : s + t • Pi.single ⟨k, hk⟩ (1 : ℝ) =
            Function.update s ⟨k, hk⟩ (s ⟨k, hk⟩ + t) := by
          ext l; by_cases hl : l = ⟨k, hk⟩
          · subst hl; simp
          · simp [hl]
        rw [hupd]
        simp only [composePref, Function.update_self,
          composePref_indep x₀ k (Nat.le_of_succ_le hk) s ⟨k, hk⟩ le_rfl]
      have hline : HasDerivAt (fun t : ℝ => s + t • Pi.single ⟨k, hk⟩ (1 : ℝ))
          (Pi.single ⟨k, hk⟩ (1 : ℝ)) 0 := by
        have := ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single ⟨k, hk⟩ (1 : ℝ))).const_add s
        simpa using this
      have h0 : s + (0 : ℝ) • Pi.single ⟨k, hk⟩ (1 : ℝ) = s := by simp
      have hL : HasDerivAt (fun t : ℝ => composePref Ψ x₀ (k + 1) hk (s + t • Pi.single ⟨k, hk⟩ (1 : ℝ)))
          (fderiv ℝ (composePref Ψ x₀ (k + 1) hk) s (Pi.single ⟨k, hk⟩ (1 : ℝ))) 0 := by
        have hfd := ((composePref_contDiff hΨ_cd x₀ (k + 1) hk).differentiable (by simp) s).hasFDerivAt
        rw [← h0] at hfd
        have hcomp := hfd.comp_hasDerivAt (0 : ℝ) hline
        rw [h0] at hcomp
        exact hcomp
      have hR : HasDerivAt (fun t : ℝ => Ψ ⟨k, hk⟩ (s ⟨k, hk⟩ + t)
          (composePref Ψ x₀ k (Nat.le_of_succ_le hk) s))
          (((d ⟨k, hk⟩ : ℝ) * s ⟨k, hk⟩ ^ (d ⟨k, hk⟩ - 1)) • V s) 0 := by
        have hadd : HasDerivAt (fun t : ℝ => s ⟨k, hk⟩ + t) 1 0 :=
          (hasDerivAt_id (0 : ℝ)).const_add (s ⟨k, hk⟩)
        have hw := hW_deriv ⟨k, hk⟩ (s ⟨k, hk⟩) (composePref Ψ x₀ k (Nat.le_of_succ_le hk) s)
        have h0' : s ⟨k, hk⟩ + (0 : ℝ) = s ⟨k, hk⟩ := add_zero _
        rw [← h0'] at hw
        have hcomp := hw.scomp (0 : ℝ) hadd
        rw [h0', one_smul] at hcomp
        exact hcomp
      rw [hcurve] at hL
      exact hL.unique hR
    · have hlt : j.val < k := by omega
      obtain ⟨Vprev, hVp_cont, hVp_zero, hVp_deriv⟩ :=
        composePref_deriv hΨ_cd hΨ_zero hW_cont hW_zero hW_deriv x₀ j k (Nat.le_of_succ_le hk) hlt
      let inrMap : (Fin n → ℝ) →L[ℝ] (ℝ × (Fin n → ℝ)) :=
        ContinuousLinearMap.prod 0 (ContinuousLinearMap.id ℝ (Fin n → ℝ))
      let DxΨ : ℝ → (Fin n → ℝ) → (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) := fun t x =>
        (fderiv ℝ (fun tx : ℝ × (Fin n → ℝ) => Ψ ⟨k, hk⟩ tx.1 tx.2) (t, x)).comp inrMap
      have hDx_cont : Continuous (fun tx : ℝ × (Fin n → ℝ) => DxΨ tx.1 tx.2) :=
        ((ContinuousLinearMap.compL ℝ (Fin n → ℝ) (ℝ × (Fin n → ℝ)) (Fin n → ℝ)).flip
          inrMap).continuous.comp
          ((hΨ_cd ⟨k, hk⟩).continuous_fderiv (by simp))
      have hDx_zero : ∀ x, DxΨ 0 x = ContinuousLinearMap.id ℝ (Fin n → ℝ) := by
        intro x
        have h1 : HasFDerivAt (fun y : Fin n → ℝ => Ψ ⟨k, hk⟩ 0 y) (DxΨ 0 x) x := by
          have hinr : HasFDerivAt (fun y : Fin n → ℝ => ((0 : ℝ), y)) inrMap x :=
            (hasFDerivAt_const (0 : ℝ) x).prodMk (hasFDerivAt_id x)
          exact ((hΨ_cd ⟨k, hk⟩).differentiable (by simp) (0, x)).hasFDerivAt.comp x hinr
        have h2 : HasFDerivAt (fun y : Fin n → ℝ => Ψ ⟨k, hk⟩ 0 y)
            (ContinuousLinearMap.id ℝ (Fin n → ℝ)) x := by
          have : (fun y : Fin n → ℝ => Ψ ⟨k, hk⟩ 0 y) = id := funext (hΨ_zero ⟨k, hk⟩)
          rw [this]; exact hasFDerivAt_id x
        exact h1.unique h2
      let V : (Fin n → ℝ) → Fin n → ℝ := fun s =>
        DxΨ (s ⟨k, hk⟩) (composePref Ψ x₀ k (Nat.le_of_succ_le hk) s) (Vprev s)
      have hV_cont : Continuous V :=
        (hDx_cont.comp ((continuous_apply (⟨k, hk⟩ : Fin n)).prodMk
          (composePref_contDiff hΨ_cd x₀ k (Nat.le_of_succ_le hk)).continuous)).clm_apply hVp_cont
      have hV_zero : V 0 = Y j x₀ := by
        simp [V, composePref_zero hΨ_zero, hDx_zero, hVp_zero]
      refine ⟨V, hV_cont, hV_zero, fun s => ?_⟩
      have hne : (⟨k, hk⟩ : Fin n) ≠ j := fun h => heq (congrArg Fin.val h).symm
      have hcurve : (fun t : ℝ => composePref Ψ x₀ (k + 1) hk (s + t • Pi.single j (1 : ℝ))) =
          fun t => Ψ ⟨k, hk⟩ (s ⟨k, hk⟩)
            (composePref Ψ x₀ k (Nat.le_of_succ_le hk) (s + t • Pi.single j (1 : ℝ))) := by
        ext t i
        simp only [composePref, Pi.add_apply, Pi.smul_apply, Pi.single_eq_of_ne hne, smul_zero,
          add_zero]
      have hline : HasDerivAt (fun t : ℝ => s + t • Pi.single j (1 : ℝ))
          (Pi.single j (1 : ℝ)) 0 := by
        have := ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single j (1 : ℝ))).const_add s
        simpa using this
      have h0s : s + (0 : ℝ) • Pi.single j (1 : ℝ) = s := by simp
      have hL : HasDerivAt (fun t : ℝ => composePref Ψ x₀ (k + 1) hk (s + t • Pi.single j (1 : ℝ)))
          (fderiv ℝ (composePref Ψ x₀ (k + 1) hk) s (Pi.single j (1 : ℝ))) 0 := by
        have hfd := ((composePref_contDiff hΨ_cd x₀ (k + 1) hk).differentiable (by simp) s).hasFDerivAt
        rw [← h0s] at hfd
        have hcomp := hfd.comp_hasDerivAt (0 : ℝ) hline
        rw [h0s] at hcomp
        exact hcomp
      have hinner : HasDerivAt
          (fun t : ℝ => composePref Ψ x₀ k (Nat.le_of_succ_le hk) (s + t • Pi.single j (1 : ℝ)))
          (fderiv ℝ (composePref Ψ x₀ k (Nat.le_of_succ_le hk)) s (Pi.single j (1 : ℝ))) 0 := by
        have hfd := ((composePref_contDiff hΨ_cd x₀ k (Nat.le_of_succ_le hk)).differentiable
          (by simp) s).hasFDerivAt
        rw [← h0s] at hfd
        have hcomp := hfd.comp_hasDerivAt (0 : ℝ) hline
        rw [h0s] at hcomp
        exact hcomp
      have houter : HasFDerivAt (fun y : Fin n → ℝ => Ψ ⟨k, hk⟩ (s ⟨k, hk⟩) y)
          (DxΨ (s ⟨k, hk⟩) (composePref Ψ x₀ k (Nat.le_of_succ_le hk) s))
          (composePref Ψ x₀ k (Nat.le_of_succ_le hk) s) := by
        have hinr : HasFDerivAt (fun y : Fin n → ℝ => (s ⟨k, hk⟩, y))
            inrMap (composePref Ψ x₀ k (Nat.le_of_succ_le hk) s) :=
          (hasFDerivAt_const (s ⟨k, hk⟩) _).prodMk (hasFDerivAt_id _)
        exact ((hΨ_cd ⟨k, hk⟩).differentiable (by simp) _).hasFDerivAt.comp _ hinr
      have hR : HasDerivAt (fun t : ℝ => Ψ ⟨k, hk⟩ (s ⟨k, hk⟩)
            (composePref Ψ x₀ k (Nat.le_of_succ_le hk) (s + t • Pi.single j (1 : ℝ))))
          (((d j : ℝ) * s j ^ (d j - 1)) • V s) 0 := by
        have houter' := houter
        rw [← h0s] at houter'
        have hcomp := houter'.comp_hasDerivAt (0 : ℝ) hinner
        rw [h0s, hVp_deriv s, map_smul] at hcomp
        exact hcomp
      rw [hcurve] at hL
      exact hL.unique hR

private lemma volume_lower_bound_of_trees {n m : ℕ} {X : Fin m → (Fin n → ℝ) → Fin n → ℝ}
    {α : Fin n → ℕ} (hn : 1 ≤ n) (hS : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (X j))
    (hHom : Homogeneous X α)
    (x₀ : Fin n → ℝ) (T : Fin n → BracketTree m)
    (hdet : (Matrix.of fun i j => (T j).eval X x₀ i).det ≠ 0) :
    ∃ (c : ℝ) (r₀ : ℝ), 0 < c ∧ 0 < r₀ ∧
      ∀ r : ℝ, 0 < r → r ≤ r₀ →
        ENNReal.ofReal (c * r ^ (∑ j : Fin n, (T j).weight)) ≤ volume (ball X x₀ r) := by
  classical
  have hα1 : ∀ i : Fin n, 1 ≤ α i := by
    intro i
    have h0 : α ⟨0, hn⟩ = 1 := hHom.2.1 ⟨0, hn⟩ rfl
    have hle : α ⟨0, hn⟩ ≤ α i := hHom.1 (Nat.zero_le i.val)
    omega
  -- Express each X j i as a polynomial in variables l < i
  have hPX_ex : ∀ (j : Fin m) (i : Fin n), ∃ p : MvPolynomial (Fin n) ℝ,
      (∀ x, MvPolynomial.eval x p = X j x i) ∧ ∀ l ∈ p.vars, l < i := by
    intro j i
    have hhom_fn : IsHomogFn α (α i - 1) (fun x => X j x i) := by
      intro t ht x
      have h := isHomogVF_X hHom j t ht x i
      have hsplit : t ^ α i = t * t ^ (α i - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel (hα1 i)]
      rw [pow_one, hsplit, mul_assoc] at h
      exact mul_left_cancel₀ ht.ne' h
    have hcd : ContDiff ℝ (⊤ : ℕ∞) (fun x => X j x i) := (contDiff_apply ℝ ℝ i).comp (hS j)
    obtain ⟨p, hp1, hp2⟩ := exists_mvPolynomial_of_isHomogFn hα1 (α i - 1) _ hcd hhom_fn
    refine ⟨p, hp1, fun l hl => ?_⟩
    have hle : α l ≤ α i - 1 := hp2 l hl
    have hlt : α l < α i := by have := hα1 i; omega
    by_contra hnot
    have hil : i ≤ l := le_of_not_gt hnot
    exact not_lt_of_ge (hHom.1 hil) hlt
  choose PX hPX_eval hPX_lt using hPX_ex
  -- Extract tree flows, remainders, and partial-t derivative factorizations
  let d : Fin n → ℕ := fun j => (T j).weight
  let Y : Fin n → (Fin n → ℝ) → Fin n → ℝ := fun j => (T j).eval X
  let L : Fin n → ℕ := fun j => treeSteps (T j)
  let Ψ : Fin n → ℝ → (Fin n → ℝ) → Fin n → ℝ := fun j => evalFlow (treeFlowPos PX (T j))
  have hΨ_cd : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (fun tx : ℝ × (Fin n → ℝ) => Ψ j tx.1 tx.2) :=
    fun j => contDiff_evalFlow _
  have hΨ_inv := fun j => treeFlow_invariants hS hPX_eval hPX_lt (T j)
  have hΨ_zero : ∀ j x, Ψ j 0 x = x := by
    intro j x
    ext i
    obtain ⟨Q, hQ⟩ := (hΨ_inv j).2.2.1 i
    have h0 := congrArg (fun p => evalTX 0 x p) hQ
    simp only [evalTX_sub, evalTX_C, evalTX_mul, evalTX_X, zero_mul, MvPolynomial.eval_X] at h0
    exact sub_eq_zero.mp h0
  have hΨ_reaches : ∀ j (s : ℝ) (x : Fin n → ℝ), Reaches X x (Ψ j s x) ((L j : ℝ) * |s|) :=
    fun j => (hΨ_inv j).2.2.2.2.1
  have hW_ex : ∀ j : Fin n, ∃ W : ℝ → (Fin n → ℝ) → Fin n → ℝ,
      Continuous (fun tx : ℝ × (Fin n → ℝ) => W tx.1 tx.2) ∧
      (∀ x, W 0 x = Y j x) ∧
      ∀ t x, HasDerivAt (fun s => Ψ j s x) (((d j : ℝ) * t ^ (d j - 1)) • W t x) t := by
    intro j
    have hdiv := (hΨ_inv j).2.2.2.2.2.2
    choose Rpoly hRpoly using hdiv
    let R : ℝ → (Fin n → ℝ) → Fin n → ℝ := evalFlow Rpoly
    have hR_cd : ContDiff ℝ (⊤ : ℕ∞) (fun tx : ℝ × (Fin n → ℝ) => R tx.1 tx.2) :=
      contDiff_evalFlow Rpoly
    have hΨ_eq : ∀ t x, Ψ j t x = x + t ^ (d j) • Y j x + t ^ (d j + 1) • R t x := by
      intro t x
      ext i
      have h1 := congrArg (fun p => evalTX t x p) (hRpoly i)
      simp only [evalTX_sub, evalTX_C, evalTX_mul, evalTX_pow, evalTX_X, MvPolynomial.eval_X,
        eval_treePoly hPX_eval] at h1
      simp only [Ψ, R, evalFlow, Y, d, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linarith
    exact partial_t_treeFlow (T j).weight_pos ((T j).contDiff_eval hS).continuous hR_cd hΨ_eq
  choose W hW_cont hW_zero hW_deriv using hW_ex
  let G : (Fin n → ℝ) → Fin n → ℝ := composePref Ψ x₀ n le_rfl
  have hGpref_cd : ∀ k (hk : k ≤ n), ContDiff ℝ (⊤ : ℕ∞) (composePref Ψ x₀ k hk) :=
    composePref_contDiff hΨ_cd x₀
  -- Reachability of G s
  have hGpref_reaches : ∀ k (hk : k ≤ n) (s : Fin n → ℝ),
      (∀ j, 0 ≤ s j) →
      Reaches X x₀ (composePref Ψ x₀ k hk s)
        (∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val < k), (L j : ℝ) * s j) := by
    intro k
    induction k with
    | zero =>
      intro _ s _
      have hemp : Finset.univ.filter (fun j : Fin n => j.val < 0) = ∅ := by
        ext j; simp
      rw [hemp, Finset.sum_empty]
      exact ⟨le_rfl, fun _ => x₀, fun _ => 0, continuous_const, measurable_const,
        fun _ => by simp, rfl, fun t ⟨ht0, ht1⟩ => by
          have : t = 0 := le_antisymm ht1 ht0
          subst this; simp⟩
    | succ k ih =>
      intro hk s hs
      have hprev := ih (Nat.le_of_succ_le hk) s hs
      have hstep := hΨ_reaches ⟨k, hk⟩ (s ⟨k, hk⟩) (composePref Ψ x₀ k (Nat.le_of_succ_le hk) s)
      rw [abs_of_nonneg (hs ⟨k, hk⟩)] at hstep
      have htot := reaches_trans hS hprev hstep
      convert htot using 1
      · rfl
      · have hset : Finset.univ.filter (fun j : Fin n => j.val < k + 1) =
            insert ⟨k, hk⟩ (Finset.univ.filter (fun j : Fin n => j.val < k)) := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff]; omega
        rw [hset, Finset.sum_insert]
        · ring
        · simp
  choose V hV_cont hV_zero hV_deriv using fun j : Fin n =>
    composePref_deriv hΨ_cd hΨ_zero hW_cont hW_zero hW_deriv x₀ j n le_rfl j.isLt
  -- Define the invertible linear map A : v ↦ ∑ j, v j • Y j x₀ and apply mul_le_addHaar_image_of_lt_det
  let A : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) :=
    ∑ j : Fin n, (ContinuousLinearMap.proj (R := ℝ) j).smulRight (Y j x₀)
  have hA_single : ∀ j : Fin n, A (Pi.single j (1 : ℝ)) = Y j x₀ := by
    intro j
    ext i
    simp only [A, FunLike.coe_sum, Finset.sum_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply, Pi.smul_apply,
      smul_eq_mul]
    rw [Finset.sum_eq_single j]
    · simp
    · intro l _ hlj; simp [Pi.single_eq_of_ne hlj]
    · intro hnot; exact absurd (Finset.mem_univ j) hnot
  have hA_det : A.det = (Matrix.of fun i j => Y j x₀ i).det := by
    rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix (Pi.basisFun ℝ (Fin n))]
    congr 1
    ext i j
    simp [hA_single]
  have hAdet_pos : 0 < |A.det| := abs_pos.mpr (by rw [hA_det]; exact hdet)
  let mvol : ℝ≥0 := ⟨|A.det| / 2, by positivity⟩
  have hmvol_pos : (0 : ℝ) < (mvol : ℝ) := by change 0 < |A.det| / 2; linarith
  have hmvol_lt : (mvol : ℝ≥0∞) < ENNReal.ofReal |A.det| := by
    rw [← ENNReal.ofReal_coe_nnreal]
    exact (ENNReal.ofReal_lt_ofReal_iff hAdet_pos).mpr (by change |A.det| / 2 < |A.det|; linarith)
  have hhaar := MeasureTheory.mul_le_addHaar_image_of_lt_det (μ := volume) A hmvol_lt
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hhaar
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := hhaar
  let δ : ℝ≥0 := ⟨δ₀ / 2, by positivity⟩
  have hδ_pos : (0 : ℝ) < (δ : ℝ) := by change 0 < δ₀ / 2; linarith
  have hvol_est := hδ₀ (y := δ) (by
    rw [NNReal.dist_eq, NNReal.coe_zero, sub_zero, abs_of_pos hδ_pos]
    change δ₀ / 2 < δ₀; linarith) (by exact_mod_cast hδ_pos)
  -- Choose ρ₀ > 0 so that for ‖s‖ ≤ ρ₀, ‖V j s - Y j x₀‖ ≤ δ / n for all j
  have hρ₀_ex : ∀ j : Fin n, ∃ ρj : ℝ, 0 < ρj ∧
      ∀ s : Fin n → ℝ, ‖s‖ ≤ ρj → ‖V j s - Y j x₀‖ ≤ (δ : ℝ) / (n : ℝ) := by
    intro j
    have hε : 0 < (δ : ℝ) / (n : ℝ) := div_pos hδ_pos (Nat.cast_pos.mpr (by omega))
    have hcont0 := Metric.continuousAt_iff.mp ((hV_cont j).continuousAt (x := 0)) ((δ : ℝ) / (n : ℝ)) hε
    obtain ⟨ρj, hρj_pos, hρj⟩ := hcont0
    refine ⟨ρj / 2, by linarith, fun s hs => ?_⟩
    have hdist : dist s 0 < ρj := by rw [dist_zero_right]; linarith
    have := hρj hdist
    rw [hV_zero j, dist_eq_norm] at this
    exact this.le
  choose ρj hρj_pos hρj_bound using hρ₀_ex
  let ρ₀ : ℝ := Finset.univ.inf' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ ρj
  have hρ₀_pos : 0 < ρ₀ := (Finset.lt_inf'_iff _).mpr fun j _ => hρj_pos j
  have hρ₀_bound : ∀ s : Fin n → ℝ, ‖s‖ ≤ ρ₀ → ∀ j : Fin n,
      ‖V j s - Y j x₀‖ ≤ (δ : ℝ) / (n : ℝ) := fun s hs j =>
    hρj_bound j s (le_trans hs (Finset.inf'_le ρj (Finset.mem_univ j)))
  -- Define σ(w)_j = (w_j)^(1/d_j) and Gtilde = G ∘ σ
  let σ : (Fin n → ℝ) → Fin n → ℝ := fun w j => (w j) ^ ((d j : ℝ)⁻¹)
  let Gtilde : (Fin n → ℝ) → Fin n → ℝ := G ∘ σ
  -- Compute fderiv of Gtilde on the positive orthant
  have hGtilde_deriv : ∀ w : Fin n → ℝ, (∀ j, 0 < w j) →
      DifferentiableAt ℝ Gtilde w ∧
      ∀ j : Fin n, fderiv ℝ Gtilde w (Pi.single j (1 : ℝ)) = V j (σ w) := by
    intro w hw
    have hσ_fderiv : HasFDerivAt σ
        (ContinuousLinearMap.pi fun j : Fin n =>
          (((d j : ℝ)⁻¹) * (w j) ^ (((d j : ℝ)⁻¹) - 1)) •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) j) w := by
      rw [hasFDerivAt_pi]
      intro j
      have hrp : HasDerivAt (fun u : ℝ => u ^ ((d j : ℝ)⁻¹))
          (((d j : ℝ)⁻¹) * (w j) ^ (((d j : ℝ)⁻¹) - 1)) (w j) :=
        Real.hasDerivAt_rpow_const (Or.inl (hw j).ne')
      exact hrp.comp_hasFDerivAt w
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) j).hasFDerivAt
    have hG_diff : DifferentiableAt ℝ G (σ w) := (hGpref_cd n le_rfl).differentiable (by simp) (σ w)
    have hcomp := hG_diff.hasFDerivAt.comp w hσ_fderiv
    refine ⟨hcomp.differentiableAt, fun j => ?_⟩
    rw [hcomp.fderiv, ContinuousLinearMap.comp_apply]
    have hpi : (ContinuousLinearMap.pi fun l : Fin n =>
        (((d l : ℝ)⁻¹) * (w l) ^ (((d l : ℝ)⁻¹) - 1)) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) l) (Pi.single j (1 : ℝ)) =
        (((d j : ℝ)⁻¹) * (w j) ^ (((d j : ℝ)⁻¹) - 1)) • Pi.single j (1 : ℝ) := by
      ext l
      by_cases hlj : l = j
      · subst hlj; simp
      · simp [Pi.single_eq_of_ne hlj]
    rw [hpi, map_smul, hV_deriv j (σ w), smul_smul]
    have hcancel : ((d j : ℝ)⁻¹ * w j ^ ((d j : ℝ)⁻¹ - 1)) *
        ((d j : ℝ) * (σ w j) ^ (d j - 1)) = 1 := by
      have hd1 : 1 ≤ d j := (T j).weight_pos
      have hd0 : (d j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hwpos : 0 < w j := hw j
      have hpow : (σ w j) ^ (d j - 1) = w j ^ (((d j - 1 : ℕ) : ℝ) * (d j : ℝ)⁻¹) := by
        simp only [σ]
        rw [← Real.rpow_natCast, ← Real.rpow_mul hwpos.le, mul_comm]
      rw [hpow]
      have hexp : ((d j : ℝ)⁻¹ - 1) + ((d j - 1 : ℕ) : ℝ) * (d j : ℝ)⁻¹ = 0 := by
        rw [Nat.cast_sub hd1, Nat.cast_one]
        field_simp [hd0]
        ring
      calc ((d j : ℝ)⁻¹ * w j ^ ((d j : ℝ)⁻¹ - 1)) *
            ((d j : ℝ) * w j ^ (((d j - 1 : ℕ) : ℝ) * (d j : ℝ)⁻¹))
          = ((d j : ℝ)⁻¹ * (d j : ℝ)) *
            (w j ^ ((d j : ℝ)⁻¹ - 1) * w j ^ (((d j - 1 : ℕ) : ℝ) * (d j : ℝ)⁻¹)) := by ring
        _ = 1 * w j ^ (((d j : ℝ)⁻¹ - 1) + ((d j - 1 : ℕ) : ℝ) * (d j : ℝ)⁻¹) := by
            rw [inv_mul_cancel₀ hd0, ← Real.rpow_add hwpos]
        _ = 1 := by rw [hexp, Real.rpow_zero, mul_one]
    rw [hcancel, one_smul]
  -- Assemble the volume bound for small r
  let Ltot : ℕ := ∑ j : Fin n, L j
  have hLtot_pos : (0 : ℝ) < (Ltot : ℝ) := by
    have hge : 1 ≤ Ltot := by
      calc 1 ≤ L ⟨0, hn⟩ := treeSteps_pos _
        _ ≤ ∑ j : Fin n, L j := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
    exact Nat.cast_pos.mpr (by omega)
  let cbox : ℝ := ∏ j : Fin n, (1 - (1 / 2 : ℝ) ^ d j)
  have hcbox_pos : 0 < cbox := by
    refine Finset.prod_pos fun j _ => ?_
    have hd1 : 1 ≤ d j := (T j).weight_pos
    have hlt : (1 / 2 : ℝ) ^ d j ≤ (1 / 2 : ℝ) ^ 1 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hd1
    linarith
  let c : ℝ := (mvol : ℝ) * cbox / (2 * (Ltot : ℝ)) ^ (∑ j : Fin n, d j)
  have hc_pos : 0 < c := div_pos (mul_pos hmvol_pos hcbox_pos) (pow_pos (by linarith) _)
  refine ⟨c, 2 * (Ltot : ℝ) * ρ₀, hc_pos, by positivity, fun r hr hrr0 => ?_⟩
  let ρ : ℝ := r / (2 * (Ltot : ℝ))
  have hρ_pos : 0 < ρ := div_pos hr (by linarith)
  have hρ_le : ρ ≤ ρ₀ := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  let B : Set (Fin n → ℝ) := Set.pi Set.univ fun j => Set.Icc ((ρ / 2) ^ d j) (ρ ^ d j)
  have hB_convex : Convex ℝ B := convex_pi fun j _ => convex_Icc _ _
  -- Check ApproximatesLinearOn Gtilde A B δ
  have happrox : ApproximatesLinearOn Gtilde A B δ := by
    intro w₁ hw₁ w₂ hw₂
    have hlip : ‖(Gtilde w₁ - A w₁) - (Gtilde w₂ - A w₂)‖ ≤ (δ : ℝ) * ‖w₁ - w₂‖ := by
      refine hB_convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := fun w => Gtilde w - A w)
        (fun w hw => ?_) (fun w hw => ?_) hw₂ hw₁
      · have hwpos : ∀ j, 0 < w j := fun j =>
          lt_of_lt_of_le (pow_pos (by linarith) _) (hw j (Set.mem_univ j)).1
        exact (hGtilde_deriv w hwpos).1.sub A.differentiableAt
      · have hwpos : ∀ j, 0 < w j := fun j =>
          lt_of_lt_of_le (pow_pos (by linarith) _) (hw j (Set.mem_univ j)).1
        have hσ_le : ‖σ w‖ ≤ ρ₀ := by
          rw [pi_norm_le_iff_of_nonneg hρ₀_pos.le]
          intro j
          have h2 : w j ≤ ρ ^ d j := (hw j (Set.mem_univ j)).2
          have hσ_nn : 0 ≤ σ w j := Real.rpow_nonneg (hwpos j).le _
          rw [Real.norm_eq_abs, abs_of_nonneg hσ_nn]
          have hd1 : 1 ≤ d j := (T j).weight_pos
          have hd0 : (d j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          have hle_ρ : σ w j ≤ ρ := by
            calc σ w j = (w j) ^ ((d j : ℝ)⁻¹) := rfl
              _ ≤ (ρ ^ d j) ^ ((d j : ℝ)⁻¹) :=
                  Real.rpow_le_rpow (hwpos j).le h2 (by positivity)
              _ = ρ := by
                  rw [← Real.rpow_natCast, ← Real.rpow_mul hρ_pos.le, mul_inv_cancel₀ hd0,
                    Real.rpow_one]
          exact le_trans hle_ρ hρ_le
        have hdiff_sub : fderiv ℝ (fun w => Gtilde w - A w) w = fderiv ℝ Gtilde w - A :=
          ((hGtilde_deriv w hwpos).1.hasFDerivAt.sub A.hasFDerivAt).fderiv
        rw [hdiff_sub]
        refine ContinuousLinearMap.opNorm_le_bound _ (NNReal.coe_nonneg δ) fun v => ?_
        have hv_exp : v = ∑ j : Fin n, v j • Pi.single j (1 : ℝ) := by
          ext i; simp [Finset.sum_apply, Pi.single_apply]
        have happly : (fderiv ℝ Gtilde w - A) v = ∑ j : Fin n, v j • (V j (σ w) - Y j x₀) := by
          conv_lhs => rw [hv_exp]
          rw [map_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [map_smul, sub_apply, (hGtilde_deriv w hwpos).2 j, hA_single j]
        rw [happly]
        calc ‖∑ j : Fin n, v j • (V j (σ w) - Y j x₀)‖
            ≤ ∑ j : Fin n, ‖v j • (V j (σ w) - Y j x₀)‖ := norm_sum_le _ _
          _ ≤ ∑ _j : Fin n, ‖v‖ * ((δ : ℝ) / (n : ℝ)) := by
              refine Finset.sum_le_sum fun j _ => ?_
              rw [norm_smul, Real.norm_eq_abs]
              exact mul_le_mul (by simpa [Real.norm_eq_abs] using norm_le_pi_norm v j)
                (hρ₀_bound (σ w) hσ_le j) (norm_nonneg _) (norm_nonneg _)
          _ = (δ : ℝ) * ‖v‖ := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
              field_simp [hn0]
    have hrew : Gtilde w₁ - Gtilde w₂ - A (w₁ - w₂) = (Gtilde w₁ - A w₁) - (Gtilde w₂ - A w₂) := by
      rw [map_sub]; abel
    rw [hrew]
    exact hlip
  -- Image Gtilde '' B is contained in ball X x₀ r
  have himg_sub : Gtilde '' B ⊆ ball X x₀ r := by
    rintro y ⟨w, hw, rfl⟩
    have hwpos : ∀ j, 0 < w j := fun j =>
      lt_of_lt_of_le (pow_pos (by linarith) _) (hw j (Set.mem_univ j)).1
    have hσ_nn : ∀ j, 0 ≤ σ w j := fun j => Real.rpow_nonneg (hwpos j).le _
    have hσ_le : ∀ j, σ w j ≤ ρ := fun j => by
      have hd1 : 1 ≤ d j := (T j).weight_pos
      have hd0 : (d j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      calc σ w j = (w j) ^ ((d j : ℝ)⁻¹) := rfl
        _ ≤ (ρ ^ d j) ^ ((d j : ℝ)⁻¹) :=
            Real.rpow_le_rpow (hwpos j).le (hw j (Set.mem_univ j)).2 (by positivity)
        _ = ρ := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hρ_pos.le, mul_inv_cancel₀ hd0, Real.rpow_one]
    have hreach := hGpref_reaches n le_rfl (σ w) hσ_nn
    have hfilt : Finset.univ.filter (fun j : Fin n => j.val < n) = Finset.univ := by
      ext j; simp
    rw [hfilt] at hreach
    refine ⟨∑ j : Fin n, (L j : ℝ) * σ w j, ?_, hreach⟩
    calc ∑ j : Fin n, (L j : ℝ) * σ w j
        ≤ ∑ j : Fin n, (L j : ℝ) * ρ :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hσ_le j) (Nat.cast_nonneg _)
      _ = (Ltot : ℝ) * ρ := by rw [← Finset.sum_mul, Nat.cast_sum]
      _ = r / 2 := by
          simp only [ρ]
          have hL0 : (Ltot : ℝ) ≠ 0 := hLtot_pos.ne'
          field_simp [hL0]
      _ < r := by linarith
  -- Compute volume B
  have hvolB : volume B = ENNReal.ofReal (cbox * ρ ^ (∑ j : Fin n, d j)) := by
    have hpi : volume B = ∏ j : Fin n, volume (Set.Icc ((ρ / 2) ^ d j) (ρ ^ d j)) := by
      change MeasureTheory.Measure.pi (fun _ : Fin n => (volume : Measure ℝ)) B = _
      simpa [B] using MeasureTheory.Measure.pi_pi (fun _ : Fin n => (volume : Measure ℝ))
        (fun j => Set.Icc ((ρ / 2) ^ d j) (ρ ^ d j))
    rw [hpi]
    have hterm : ∀ j : Fin n, volume (Set.Icc ((ρ / 2) ^ d j) (ρ ^ d j)) =
        ENNReal.ofReal ((1 - (1 / 2 : ℝ) ^ d j) * ρ ^ d j) := by
      intro j
      rw [Real.volume_Icc]
      congr 1
      rw [div_eq_mul_inv, mul_pow, show (2 : ℝ)⁻¹ = 1 / 2 by norm_num]
      ring
    simp_rw [hterm]
    rw [← ENNReal.ofReal_prod_of_nonneg (fun j _ => by
      have hd1 : 1 ≤ d j := (T j).weight_pos
      have hlt : (1 / 2 : ℝ) ^ d j ≤ (1 / 2 : ℝ) ^ 1 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hd1
      exact mul_nonneg (by linarith) (pow_nonneg hρ_pos.le _))]
    congr 1
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  -- Combine everything
  have hfinal : (mvol : ℝ≥0∞) * volume B ≤ volume (ball X x₀ r) :=
    le_trans (hvol_est B Gtilde happrox) (measure_mono himg_sub)
  rw [hvolB, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg mvol)] at hfinal
  convert hfinal using 2
  have hL0 : (2 * (Ltot : ℝ)) ≠ 0 := by linarith
  simp only [c, ρ, div_pow, d]
  field_simp [hL0]

end Mo396196Proof

theorem OMA.solution : type_of% @OMA.S_mo_396196.main := by
  intro n m X α hn hSmooth hHom hRank hVol
  by_contra hne
  obtain ⟨x₀, T, hdeg_lt, hdet⟩ :=
    Mo396196Proof.exists_trees_det_ne_zero hn hSmooth hHom hRank hne
  obtain ⟨c, r₀, hc_pos, hr₀_pos, hlb⟩ :=
    Mo396196Proof.volume_lower_bound_of_trees hn hSmooth hHom x₀ T hdet
  obtain ⟨C, hC⟩ := hVol
  let D : ℕ := ∑ j : Fin n, (T j).weight
  let Q : ℕ := ∑ i : Fin n, α i
  have hDQ : D < Q := hdeg_lt
  let r : ℝ := min r₀ (min 1 (c / (2 * (|C| + 1))))
  have hr_pos : 0 < r := lt_min hr₀_pos (lt_min one_pos (div_pos hc_pos (by positivity)))
  have hr_le_r₀ : r ≤ r₀ := min_le_left _ _
  have hr_le_1 : r ≤ 1 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hr_le_c : r ≤ c / (2 * (|C| + 1)) := le_trans (min_le_right _ _) (min_le_right _ _)
  have h1 := hlb r hr_pos hr_le_r₀
  rw [hC x₀ r hr_pos] at h1
  have hlhs_pos : 0 < c * r ^ D := mul_pos hc_pos (pow_pos hr_pos D)
  have hreal : c * r ^ D ≤ C * r ^ Q := by
    by_contra hlt
    push Not at hlt
    have hlt_enn : ENNReal.ofReal (C * r ^ Q) < ENNReal.ofReal (c * r ^ D) :=
      (ENNReal.ofReal_lt_ofReal_iff hlhs_pos).mpr hlt
    exact not_lt_of_ge h1 hlt_enn
  have hpow_split : r ^ Q = r ^ D * r ^ (Q - D) := by
    rw [← pow_add, Nat.add_sub_of_le hDQ.le]
  rw [hpow_split] at hreal
  have hdiv : c ≤ C * r ^ (Q - D) := by
    have hpos : 0 < r ^ D := pow_pos hr_pos D
    nlinarith
  have hpow_le : r ^ (Q - D) ≤ r := by
    calc r ^ (Q - D) ≤ r ^ 1 := pow_le_pow_of_le_one hr_pos.le hr_le_1 (by omega)
      _ = r := pow_one r
  have habs : C * r ^ (Q - D) ≤ (|C| + 1) * r := by
    calc C * r ^ (Q - D) ≤ |C| * r ^ (Q - D) :=
          mul_le_mul_of_nonneg_right (le_abs_self C) (pow_nonneg hr_pos.le _)
      _ ≤ (|C| + 1) * r :=
          mul_le_mul (by linarith) hpow_le (pow_nonneg hr_pos.le _) (by positivity)
  have hbound : (|C| + 1) * r ≤ c / 2 := by
    have h2 : 0 < 2 * (|C| + 1) := by positivity
    have := (le_div_iff₀ h2).mp hr_le_c
    linarith
  linarith


