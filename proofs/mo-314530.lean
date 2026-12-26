import OMAStatements.S_mo_314530

namespace OMA.P_mo_314530

open OMA.S_mo_314530 Matrix

section Units

variable {k : Type} [Field k] {n : ℕ} {H : Subgroup (SpecialLinearGroup (Fin n) k)}

lemma along_line {u : k → H} (hu : IsLine H u) (h : H) {f : H → k} (hf : f ∈ regular H) :
    ∃ p : Polynomial k, ∀ t, f (h * u t) = p.eval t := by
  obtain ⟨-, P, hP⟩ := hu
  unfold regular at hf
  induction hf using Algebra.adjoin_induction with
  | mem f hf =>
    obtain ⟨⟨i, j⟩, rfl⟩ := hf
    refine ⟨∑ l, Polynomial.C ((h.1 : Matrix (Fin n) (Fin n) k) i l) * P l j, fun t => ?_⟩
    rw [Polynomial.eval_finset_sum]
    show ((h.1 : Matrix (Fin n) (Fin n) k) * ((u t).1 : Matrix (Fin n) (Fin n) k)) i j = _
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Polynomial.eval_mul, Polynomial.eval_C, hP]
  | algebraMap r => exact ⟨Polynomial.C r, fun t => by rw [Polynomial.eval_C]; rfl⟩
  | add f g _ _ hf hg =>
    obtain ⟨p, hp⟩ := hf
    obtain ⟨q, hq⟩ := hg
    exact ⟨p + q, fun t => by rw [Polynomial.eval_add, ← hp, ← hq]; rfl⟩
  | mul f g _ _ hf hg =>
    obtain ⟨p, hp⟩ := hf
    obtain ⟨q, hq⟩ := hg
    exact ⟨p * q, fun t => by rw [Polynomial.eval_mul, ← hp, ← hq]; rfl⟩

lemma unit_const [Infinite k] (hH : GeneratedByLines H) (f : regular H) (hf : IsUnit f) :
    ∃ c : k, ∀ h, f.1 h = c := by
  obtain ⟨g, hg⟩ := hf.exists_right_inv
  have hg' : ∀ h, f.1 h * g.1 h = 1 := fun h => congrFun (congrArg Subtype.val hg) h
  have hline : ∀ (u : k → H), IsLine H u → ∀ (h : H) (t : k), f.1 (h * u t) = f.1 h := by
    intro u hu h t
    obtain ⟨p, hp⟩ := along_line hu h f.2
    obtain ⟨q, hq⟩ := along_line hu h g.2
    have hpq : p * q = 1 := by
      refine Polynomial.funext fun s => ?_
      rw [Polynomial.eval_mul, ← hp, ← hq, hg', Polynomial.eval_one]
    obtain ⟨c, -, hc⟩ := Polynomial.isUnit_iff.1 (IsUnit.of_mul_eq_one q hpq)
    have h0 := hp 0
    rw [hu.1, mul_one] at h0
    rw [hp, h0, ← hc, Polynomial.eval_C, Polynomial.eval_C]
  have hall : ∀ x : H, ∀ h : H, f.1 (h * x) = f.1 h := by
    intro x
    have hx : x ∈ Subgroup.closure {h : H | ∃ u : k → H, IsLine H u ∧ h ∈ Set.range u} := by
      have : Subgroup.closure {h : H | ∃ u : k → H, IsLine H u ∧ h ∈ Set.range u} = ⊤ := hH
      rw [this]; trivial
    induction hx using Subgroup.closure_induction with
    | mem x hx =>
      obtain ⟨u, hu, t, rfl⟩ := hx
      exact fun h => hline u hu h t
    | one => intro h; rw [mul_one]
    | mul x y _ _ hx hy => intro h; rw [← mul_assoc, hy, hx]
    | inv x _ hx =>
      intro h
      have := hx (h * x⁻¹)
      rw [inv_mul_cancel_right] at this
      exact this.symm
  exact ⟨f.1 1, fun h => by have := hall h 1; rwa [one_mul] at this⟩

lemma no_group_ring [Infinite k] (hH : GeneratedByLines H) (hne : H ≠ ⊥) (Γ : Type) [Group Γ] :
    IsEmpty (MonoidAlgebra k Γ ≃ₐ[k] regular H) := by
  refine ⟨fun e => hne ?_⟩
  have htriv : ∀ γ : Γ, γ = 1 := by
    intro γ
    have hu : IsUnit (MonoidAlgebra.of k Γ γ) := (Group.isUnit γ).map (MonoidAlgebra.of k Γ)
    obtain ⟨c, hc⟩ := unit_const hH _ (hu.map e)
    have h1 : e (MonoidAlgebra.of k Γ γ) = algebraMap k (regular H) c := Subtype.ext (funext hc)
    have h2 : MonoidAlgebra.of k Γ γ = algebraMap k (MonoidAlgebra k Γ) c := by
      apply e.injective
      rw [h1, e.commutes]
    by_contra hγ
    have h3 := congrArg (fun x : MonoidAlgebra k Γ => x.coeff γ) h2
    have hγ' : (1 : Γ) ≠ γ := fun h => hγ h.symm
    simp [MonoidAlgebra.of_apply, MonoidAlgebra.coe_algebraMap, MonoidAlgebra.coeff_single, Finsupp.single_apply, hγ'] at h3
  have hconst : ∀ f : regular H, ∃ c : k, f = algebraMap k (regular H) c := by
    intro f
    refine ⟨(e.symm f).coeff 1, ?_⟩
    apply e.symm.injective
    rw [e.symm.commutes]
    ext γ
    rw [htriv γ]
    simp [MonoidAlgebra.coe_algebraMap, MonoidAlgebra.coeff_single]
  rw [Subgroup.eq_bot_iff_forall]
  intro x hx
  refine Subtype.ext (Matrix.ext fun i j => ?_)
  obtain ⟨c, hc⟩ := hconst ⟨_, Algebra.subset_adjoin ⟨(i, j), rfl⟩⟩
  have hc' := congrArg Subtype.val hc
  exact (congrFun hc' ⟨x, hx⟩).trans (congrFun hc' 1).symm

end Units

section SL

variable {k : Type} [Field k] {n : ℕ}

lemma diag_decomp {i j : Fin n} (hij : i ≠ j) (c : k) (hc : c ≠ 0) :
    SpecialLinearGroup.diag2n hij c hc =
      SpecialLinearGroup.transvection hij c * (SpecialLinearGroup.transvection hij.symm (-c⁻¹) *
        (SpecialLinearGroup.transvection hij c * (SpecialLinearGroup.transvection hij (-1) *
          (SpecialLinearGroup.transvection hij.symm 1 * SpecialLinearGroup.transvection hij (-1))))) := by
  refine Subtype.ext (Matrix.ext fun a b => ?_)
  simp only [SpecialLinearGroup.coe_mul, SpecialLinearGroup.diag2n_coe]
  show diagonal _ a b = (transvection i j c * (transvection j i (-c⁻¹) * (transvection i j c * (transvection i j (-1) *
    (transvection j i 1 * transvection i j (-1))))) : Matrix (Fin n) (Fin n) k) a b
  rw [show (transvection j i 1 * transvection i j (-1) : Matrix (Fin n) (Fin n) k) =
    transvection j i 1 * (transvection i j (-1) * 1) by rw [Matrix.mul_one]]
  by_cases hai : a = i
  · subst hai
    by_cases hba : a = b
    · subst hba
      simp [transvection_mul_apply_same, transvection_mul_apply_of_ne, hij, hij.symm, Matrix.one_apply, -_root_.mul_one, -Matrix.mul_one]
      try field_simp
      try ring
    · by_cases hbj : j = b
      · subst hbj
        simp [transvection_mul_apply_same, transvection_mul_apply_of_ne, hij, hij.symm, Matrix.one_apply, -_root_.mul_one, -Matrix.mul_one]
        try field_simp
        try ring
      · simp [transvection_mul_apply_same, transvection_mul_apply_of_ne, hij, hij.symm, hba, hbj, Matrix.one_apply, -_root_.mul_one, -Matrix.mul_one]
  · by_cases haj : a = j
    · subst haj
      by_cases hba : a = b
      · subst hba
        simp [transvection_mul_apply_same, transvection_mul_apply_of_ne, hij, hij.symm, Matrix.one_apply, -_root_.mul_one, -Matrix.mul_one]
        try field_simp
        try ring
      · by_cases hbj : i = b
        · subst hbj
          simp [transvection_mul_apply_same, transvection_mul_apply_of_ne, hij, hij.symm, Matrix.one_apply, -_root_.mul_one, -Matrix.mul_one]
          try field_simp
          try ring
        · simp [transvection_mul_apply_same, transvection_mul_apply_of_ne, hij, hij.symm, hba, hbj, Matrix.one_apply, -_root_.mul_one, -Matrix.mul_one]
    · simp [transvection_mul_apply_of_ne, hai, haj, diagonal_apply, Matrix.one_apply, -_root_.mul_one, -Matrix.mul_one]

lemma sl_lines (hn : 2 ≤ n) : GeneratedByLines (⊤ : Subgroup (SpecialLinearGroup (Fin n) k)) := by
  haveI : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.2 hn
  have htr : ∀ (i j : Fin n) (hij : i ≠ j) (a : k),
      (⟨SpecialLinearGroup.transvection hij a, trivial⟩ : (⊤ : Subgroup (SpecialLinearGroup (Fin n) k))) ∈
        Subgroup.closure {h : (⊤ : Subgroup (SpecialLinearGroup (Fin n) k)) | ∃ u, IsLine ⊤ u ∧ h ∈ Set.range u} := by
    intro i j hij a
    refine Subgroup.subset_closure ⟨fun t => ⟨SpecialLinearGroup.transvection hij t, trivial⟩, ⟨?_, ?_⟩, a, rfl⟩
    · exact Subtype.ext (SpecialLinearGroup.transvection_coeff_zero hij)
    · refine ⟨fun a b => Polynomial.C ((1 : Matrix (Fin n) (Fin n) k) a b) +
        Polynomial.C (Matrix.single i j (1 : k) a b) * Polynomial.X, fun t a b => ?_⟩
      show (1 + Matrix.single i j t : Matrix (Fin n) (Fin n) k) a b = _
      rw [Matrix.add_apply]
      simp [Matrix.single_apply]
      split_ifs <;> simp
  refine (Subgroup.eq_top_iff' _).2 ?_
  rintro ⟨M, hM⟩
  refine SpecialLinearGroup.diagonal_transvection_induction' (P := fun M =>
    (⟨M, trivial⟩ : (⊤ : Subgroup (SpecialLinearGroup (Fin n) k))) ∈
        Subgroup.closure {h : (⊤ : Subgroup (SpecialLinearGroup (Fin n) k)) | ∃ u, IsLine ⊤ u ∧ h ∈ Set.range u})
    M ?_ htr (fun A B hA hB => mul_mem hA hB)
  intro i j hij c hc
  have h := mul_mem (htr i j hij c) (mul_mem (htr j i hij.symm (-c⁻¹)) (mul_mem (htr i j hij c)
    (mul_mem (htr i j hij (-1)) (mul_mem (htr j i hij.symm 1) (htr i j hij (-1))))))
  have key : ∀ (S : Subgroup (⊤ : Subgroup (SpecialLinearGroup (Fin n) k)))
      (y : (⊤ : Subgroup (SpecialLinearGroup (Fin n) k))) (M : SpecialLinearGroup (Fin n) k), y ∈ S → y.1 = M →
      (⟨M, trivial⟩ : (⊤ : Subgroup (SpecialLinearGroup (Fin n) k))) ∈ S := by
    rintro S ⟨y, _⟩ M hy rfl
    exact hy
  exact key _ _ _ h (diag_decomp hij c hc).symm

lemma sl_ne (hn : 2 ≤ n) : (⊤ : Subgroup (SpecialLinearGroup (Fin n) k)) ≠ ⊥ := by
  intro h
  have hij : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
  have h1 : SpecialLinearGroup.transvection hij (1 : k) ∈ (⊥ : Subgroup (SpecialLinearGroup (Fin n) k)) := h ▸ trivial
  have h2 := Subgroup.mem_bot.1 h1
  have h3 := congrArg (fun M : SpecialLinearGroup (Fin n) k =>
    (M : Matrix (Fin n) (Fin n) k) ⟨0, by omega⟩ ⟨1, by omega⟩) h2
  simp [SpecialLinearGroup.transvection_coe, Matrix.one_apply, Fin.ext_iff] at h3

end SL

section Torus

variable (k : Type) [Field k] (n : ℕ)

/-- The character of the torus with the given exponents. -/
def chr : Multiplicative (Fin n → ℤ) →* ((Fin n → kˣ) →* k) where
  toFun a := (Units.coeHom k).comp
    { toFun := fun t => ∏ i, (t i) ^ (a.toAdd i)
      map_one' := by simp
      map_mul' := fun s t => by simp [mul_zpow, Finset.prod_mul_distrib] }
  map_one' := by ext t; simp
  map_mul' a b := MonoidHom.ext fun t => congrArg Units.val
    (show (∏ i, t i ^ (a.toAdd i + b.toAdd i) : kˣ) = (∏ i, t i ^ a.toAdd i) * ∏ i, t i ^ b.toAdd i by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ => _root_.zpow_add _ _ _)

lemma chr_apply (a : Multiplicative (Fin n → ℤ)) (t : Fin n → kˣ) :
    chr k n a t = ((∏ i, (t i) ^ (a.toAdd i) : kˣ) : k) := rfl

lemma exists_zpow_ne [Infinite k] {m : ℤ} (hm : m ≠ 0) : ∃ x : kˣ, x ^ m ≠ 1 := by
  by_contra hcon
  push_neg at hcon
  have hN : m.natAbs ≠ 0 := Int.natAbs_ne_zero.2 hm
  have hx : ∀ x : kˣ, x ^ m.natAbs = 1 := by
    intro x
    rcases Int.natAbs_eq m with h | h
    · have := hcon x
      rw [h, zpow_natCast] at this
      exact this
    · have := hcon x
      rw [h, _root_.zpow_neg, zpow_natCast, inv_eq_one] at this
      exact this
  have hpoly : (Polynomial.X ^ (m.natAbs + 1) - Polynomial.X : Polynomial k) = 0 := by
    refine Polynomial.funext fun x => ?_
    rw [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_zero, pow_succ]
    by_cases hx0 : x = 0
    · subst hx0; simp
    · have := congrArg Units.val (hx (Units.mk0 x hx0))
      rw [Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_one] at this
      rw [this, one_mul, sub_self]
  have h1 := congrArg (fun p => Polynomial.coeff p 1) hpoly
  have h2 : (1 : ℕ) ≠ m.natAbs + 1 := by omega
  simp [Polynomial.coeff_X_pow, h2, hm] at h1

lemma chr_inj [Infinite k] : Function.Injective (chr k n) := by
  rw [injective_iff_map_eq_one]
  intro a ha
  refine Multiplicative.toAdd.injective (funext fun i => ?_)
  by_contra hi
  obtain ⟨x, hx⟩ := exists_zpow_ne k (m := a.toAdd i) hi
  apply hx
  have h := DFunLike.congr_fun ha (Pi.mulSingle i x)
  rw [chr_apply] at h
  have h2 : ∏ j, (Pi.mulSingle i x : Fin n → kˣ) j ^ (a.toAdd j) = x ^ (a.toAdd i) := by
    rw [Finset.prod_eq_single i]
    · rw [Pi.mulSingle_eq_same]
    · intro j _ hj
      rw [Pi.mulSingle_eq_of_ne hj, _root_.one_zpow]
    · intro h; exact absurd (Finset.mem_univ i) h
  rw [h2] at h
  exact Units.ext h

/-- Characters as functions. -/
def chrFun : Multiplicative (Fin n → ℤ) →* ((Fin n → kˣ) → k) where
  toFun a := fun t => chr k n a t
  map_one' := by funext t; rw [map_one]; rfl
  map_mul' a b := by funext t; rw [map_mul]; rfl

lemma lift_inj [Infinite k] : Function.Injective (MonoidAlgebra.lift k ((Fin n → kˣ) → k) _ (chrFun k n)) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  have hli := (linearIndependent_monoidHom (Fin n → kˣ) k).comp (chr k n) (chr_inj k n)
  have h0 := linearIndependent_iff.1 hli x.coeff (by
    rw [Finsupp.linearCombination_apply]
    rw [MonoidAlgebra.lift_apply] at hx
    exact hx)
  exact MonoidAlgebra.coeff_eq_zero.1 h0

lemma lift_range : (MonoidAlgebra.lift k ((Fin n → kˣ) → k) _ (chrFun k n)).range = regularTorus k n := by
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    show MonoidAlgebra.lift k ((Fin n → kˣ) → k) _ (chrFun k n) x ∈ regularTorus k n
    induction x using MonoidAlgebra.induction_on with
    | of a =>
      rw [MonoidAlgebra.lift_of]
      have : chrFun k n a = ∏ i, (fun t : Fin n → kˣ => ((t i ^ (a.toAdd i) : kˣ) : k)) := by
        funext t
        rw [Finset.prod_apply]
        show ((∏ i, (t i) ^ (a.toAdd i) : kˣ) : k) = _
        rw [Units.coe_prod]
      rw [this]
      refine Subalgebra.prod_mem _ fun i _ => ?_
      rcases Int.eq_nat_or_neg (a.toAdd i) with ⟨m, hm | hm⟩
      · have h1 := pow_mem (Algebra.subset_adjoin (R := k) (Or.inl ⟨i, rfl⟩) :
          (fun t : Fin n → kˣ => (t i : k)) ∈ regularTorus k n) m
        have e : (fun t : Fin n → kˣ => ((t i ^ (a.toAdd i) : kˣ) : k)) = (fun t => (t i : k)) ^ m := by
          funext t
          rw [hm]; simp
        rw [e]; exact h1
      · have h1 := pow_mem (Algebra.subset_adjoin (R := k) (Or.inr ⟨i, rfl⟩) :
          (fun t : Fin n → kˣ => (((t i)⁻¹ : kˣ) : k)) ∈ regularTorus k n) m
        have e : (fun t : Fin n → kˣ => ((t i ^ (a.toAdd i) : kˣ) : k)) = (fun t => (((t i)⁻¹ : kˣ) : k)) ^ m := by
          funext t
          rw [hm]; simp
        rw [e]; exact h1
    | add x y hx hy => rw [map_add]; exact add_mem hx hy
    | smul r x hx => rw [map_smul]; exact Subalgebra.smul_mem _ hx r
  · have key : ∀ (i : Fin n) (e : ℤ) (t : Fin n → kˣ),
        chr k n (Multiplicative.ofAdd (Pi.single i e)) t = ((t i ^ e : kˣ) : k) := by
      intro i e t
      rw [chr_apply]
      congr 1
      rw [Finset.prod_eq_single i]
      · rw [toAdd_ofAdd, Pi.single_eq_same]
      · intro j _ hj
        rw [toAdd_ofAdd, Pi.single_eq_of_ne hj, zpow_zero]
      · intro h; exact absurd (Finset.mem_univ i) h
    refine Algebra.adjoin_le ?_
    rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · refine ⟨MonoidAlgebra.of k _ (Multiplicative.ofAdd (Pi.single i 1)), ?_⟩
      refine (MonoidAlgebra.lift_of _ _).trans (funext fun t => ?_)
      refine (key i 1 t).trans ?_
      rw [zpow_one]
    · refine ⟨MonoidAlgebra.of k _ (Multiplicative.ofAdd (Pi.single i (-1))), ?_⟩
      refine (MonoidAlgebra.lift_of _ _).trans (funext fun t => ?_)
      refine (key i (-1) t).trans ?_
      rw [_root_.zpow_neg_one]

lemma torus_iso [Infinite k] : Nonempty (regularTorus k n ≃ₐ[k] MonoidAlgebra k (Multiplicative (Fin n → ℤ))) :=
  ⟨((AlgEquiv.ofInjective _ (lift_inj k n)).trans (Subalgebra.equivOfEq _ _ (lift_range k n))).symm⟩

end Torus

end OMA.P_mo_314530

open OMA.S_mo_314530 OMA.P_mo_314530 in
theorem OMA.solution : type_of% @OMA.S_mo_314530.main := by
  intro k _ _
  exact ⟨fun n => torus_iso k n, fun n H hH => ⟨unit_const hH, fun hne Γ _ => no_group_ring hH hne Γ⟩,
    fun n hn => ⟨sl_lines hn, sl_ne hn⟩⟩
