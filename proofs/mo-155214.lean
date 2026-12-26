import OMAStatements.S_mo_155214

open OMA.S_mo_155214 TensorProduct in
theorem OMA.solution : type_of% @OMA.S_mo_155214.main := by
  intro k _ p hp hchar
  let I : Ideal (Polynomial k) := Ideal.span ({Polynomial.X ^ p} : Set (Polynomial k))
  let t : alphaP k p := alphaPGen k p
  have ht_pow : t ^ p = 0 := by
    change (Ideal.Quotient.mk I Polynomial.X) ^ p = 0
    rw [← map_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  haveI : CharP (alphaP k p) p := by
    exact charP_of_injective_algebraMap (R := k) (A := alphaP k p) (by
      intro a b hab
      have := congrArg (alphaPCounit k p) hab
      simpa using this) p
  haveI : CharP (alphaP k p ⊗[k] alphaP k p) p := by
    exact charP_of_injective_algebraMap (R := k) (A := alphaP k p ⊗[k] alphaP k p) (by
      intro a b hab
      have h1 := congrArg ((Algebra.TensorProduct.lid k k).toAlgHom.comp
          (Algebra.TensorProduct.map (alphaPCounit k p) (alphaPCounit k p))) hab
      simpa [Algebra.algebraMap_eq_smul_one] using h1) p
  have hΔ_kill : ∀ q ∈ I,
      Polynomial.aeval (t ⊗ₜ[k] (1 : alphaP k p) + (1 : alphaP k p) ⊗ₜ[k] t) q = 0 := by
    intro q hq
    rw [Ideal.mem_span_singleton] at hq
    obtain ⟨r, rfl⟩ := hq
    rw [Polynomial.aeval_mul, Polynomial.aeval_X_pow]
    have hadd : (t ⊗ₜ[k] (1 : alphaP k p) + (1 : alphaP k p) ⊗ₜ[k] t) ^ p =
        (t ⊗ₜ[k] (1 : alphaP k p)) ^ p + ((1 : alphaP k p) ⊗ₜ[k] t) ^ p :=
      add_pow_char (R := alphaP k p ⊗[k] alphaP k p) _ _ p
    have h1 : (t ⊗ₜ[k] (1 : alphaP k p)) ^ p = 0 := by
      rw [Algebra.TensorProduct.tmul_pow, ht_pow, one_pow, TensorProduct.zero_tmul]
    have h2 : ((1 : alphaP k p) ⊗ₜ[k] t) ^ p = 0 := by
      rw [Algebra.TensorProduct.tmul_pow, one_pow, ht_pow, TensorProduct.tmul_zero]
    rw [hadd, h1, h2, add_zero]
    exact @zero_mul (alphaP k p ⊗[k] alphaP k p) _ _
  let Δ : alphaP k p →ₐ[k] alphaP k p ⊗[k] alphaP k p :=
    Ideal.Quotient.liftₐ I
      (Polynomial.aeval (t ⊗ₜ[k] (1 : alphaP k p) + (1 : alphaP k p) ⊗ₜ[k] t))
      hΔ_kill
  have hΔt : Δ t = t ⊗ₜ[k] 1 + 1 ⊗ₜ[k] t := by
    change Polynomial.aeval _ Polynomial.X = _
    simp
  have hS_kill : ∀ q ∈ I, Polynomial.aeval (-t) q = 0 := by
    intro q hq
    rw [Ideal.mem_span_singleton] at hq
    obtain ⟨r, rfl⟩ := hq
    rw [map_mul, map_pow, Polynomial.aeval_X]
    have hneg : (-t) ^ p = (-1 : alphaP k p) ^ p * t ^ p := by
      rw [← mul_pow]; congr 1; ring
    rw [hneg, ht_pow, mul_zero, zero_mul]
  let S : alphaP k p →ₐ[k] alphaP k p :=
    Ideal.Quotient.liftₐ I (Polynomial.aeval (-t)) hS_kill
  have hSt : S t = -t := by
    change Polynomial.aeval _ Polynomial.X = _
    simp
  have hεt : alphaPCounit k p t = 0 := by
    change Polynomial.aeval (0 : k) Polynomial.X = 0
    simp
  have hnilp : ∀ x : alphaP k p, alphaPCounit k p x = 0 → x ^ p = 0 := by
    intro x hx
    obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective x
    have hq0 : q.eval 0 = 0 := by
      simpa [alphaPCounit, Polynomial.aeval_def] using hx
    have hX_dvd : Polynomial.X ∣ q := by
      rw [Polynomial.X_dvd_iff, Polynomial.coeff_zero_eq_eval_zero]
      exact hq0
    obtain ⟨r, rfl⟩ := hX_dvd
    rw [map_mul, mul_pow, show (Ideal.Quotient.mk I Polynomial.X) ^ p = 0 from ht_pow, zero_mul]
  have ht_ne : t ≠ 0 := by
    intro h0
    have hmem : Polynomial.X ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp h0
    rw [Ideal.mem_span_singleton] at hmem
    obtain ⟨r, hr⟩ := hmem
    by_cases hr0 : r = 0
    · simp [hr0] at hr
    · have hdeg : (Polynomial.X : Polynomial k).natDegree = (Polynomial.X ^ p * r).natDegree :=
        congrArg Polynomial.natDegree hr
      rw [Polynomial.natDegree_X, Polynomial.natDegree_mul (pow_ne_zero p Polynomial.X_ne_zero) hr0,
          Polynomial.natDegree_X_pow] at hdeg
      have hp2 : 2 ≤ p := hp.out.two_le
      omega
  have hrank : Module.finrank k (alphaP k p) = p := by
    let e : alphaP k p ≃ₐ[k] AdjoinRoot (Polynomial.X ^ p : Polynomial k) := AlgEquiv.refl
    have hne : (Polynomial.X ^ p : Polynomial k) ≠ 0 := pow_ne_zero p Polynomial.X_ne_zero
    let hpb := AdjoinRoot.powerBasis hne
    rw [e.toLinearEquiv.finrank_eq, hpb.finrank, AdjoinRoot.powerBasis_dim hne,
        Polynomial.natDegree_X_pow]
  have hidem : ∀ e : alphaP k p, e * e = e → e = 0 ∨ e = 1 := by
    intro e he
    have hc_idem : alphaPCounit k p e * alphaPCounit k p e = alphaPCounit k p e := by
      rw [← map_mul, he]
    have hc : alphaPCounit k p e = 0 ∨ alphaPCounit k p e = 1 := by
      have : alphaPCounit k p e * (alphaPCounit k p e - 1) = 0 := by
        linear_combination hc_idem
      exact (mul_eq_zero.mp this).imp id sub_eq_zero.mp
    rcases hc with h0 | h1
    · left
      have hp0 : e ^ p = 0 := hnilp e h0
      have hpow : ∀ n : ℕ, 1 ≤ n → e ^ n = e := by
        intro n hn
        induction n with
        | zero => omega
        | succ m ih =>
          by_cases hm : m = 0
          · simp [hm]
          · rw [pow_succ, ih (Nat.pos_of_ne_zero hm), he]
      rw [← hpow p hp.out.one_le, hp0]
    · right
      have hsub_ε : alphaPCounit k p (1 - e) = 0 := by simp [h1]
      have hsub_idem : (1 - e) * (1 - e) = 1 - e := by
        linear_combination he
      have hp0 : (1 - e) ^ p = 0 := hnilp (1 - e) hsub_ε
      have hpow : ∀ n : ℕ, 1 ≤ n → (1 - e) ^ n = 1 - e := by
        intro n hn
        induction n with
        | zero => omega
        | succ m ih =>
          by_cases hm : m = 0
          · simp [hm]
          · rw [pow_succ, ih (Nat.pos_of_ne_zero hm), hsub_idem]
      have : 1 - e = 0 := by rw [← hpow p hp.out.one_le, hp0]
      exact (sub_eq_zero.mp this).symm
  have hred : ∀ R : Subalgebra k (alphaP k p), IsReduced R → R = ⊥ := by
    intro R hR
    ext x
    constructor
    · intro hx
      let y : alphaP k p := x - algebraMap k (alphaP k p) (alphaPCounit k p x)
      have hy_mem : y ∈ R := R.sub_mem hx (R.algebraMap_mem _)
      have hy_ε : alphaPCounit k p y = 0 := by simp [y]
      have hy_pow : (⟨y, hy_mem⟩ : R) ^ p = 0 := by
        apply Subtype.ext
        simpa using hnilp y hy_ε
      have hy_zero : (⟨y, hy_mem⟩ : R) = 0 :=
        IsNilpotent.eq_zero ⟨p, hy_pow⟩
      have hx_eq : x = algebraMap k (alphaP k p) (alphaPCounit k p x) :=
        sub_eq_zero.mp (congrArg Subtype.val hy_zero)
      rw [hx_eq]
      exact Algebra.mem_bot.mpr ⟨alphaPCounit k p x, rfl⟩
    · intro hx
      exact (bot_le : (⊥ : Subalgebra k (alphaP k p)) ≤ R) hx
  have hmkX : Ideal.Quotient.mkₐ k I Polynomial.X = t := rfl
  refine ⟨Δ, S, hΔt, hSt, ?_, ?_, ?_, ?_, ?_, ht_ne, hrank, hnilp, hidem, hred⟩
  · ext x
    obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective x
    have h := Polynomial.algHom_ext (R := k)
      (f := ((Algebra.TensorProduct.assoc k k k (alphaP k p) (alphaP k p) (alphaP k p)).toAlgHom.comp
        ((Algebra.TensorProduct.map Δ (AlgHom.id k (alphaP k p))).comp Δ)).comp (Ideal.Quotient.mkₐ k I))
      (g := ((Algebra.TensorProduct.map (AlgHom.id k (alphaP k p)) Δ).comp Δ).comp (Ideal.Quotient.mkₐ k I))
      (by
        have hΔ1 : Δ 1 = (1 : alphaP k p) ⊗ₜ[k] (1 : alphaP k p) := Δ.map_one
        simp [AlgHom.comp_apply, hmkX, hΔt, hΔ1,
          Algebra.TensorProduct.assoc_tmul, TensorProduct.tmul_add,
          TensorProduct.add_tmul, add_assoc])
    exact DFunLike.congr_fun h q
  · ext x
    obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective x
    have h := Polynomial.algHom_ext (R := k)
      (f := ((Algebra.TensorProduct.lid k (alphaP k p)).toAlgHom.comp
        ((Algebra.TensorProduct.map (alphaPCounit k p) (AlgHom.id k (alphaP k p))).comp Δ)).comp (Ideal.Quotient.mkₐ k I))
      (g := (AlgHom.id k (alphaP k p)).comp (Ideal.Quotient.mkₐ k I))
      (by
        simp [AlgHom.comp_apply, hmkX, hΔt, hεt, Algebra.TensorProduct.lid_tmul])
    exact DFunLike.congr_fun h q
  · ext x
    obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective x
    have h := Polynomial.algHom_ext (R := k)
      (f := ((Algebra.TensorProduct.rid k k (alphaP k p)).toAlgHom.comp
        ((Algebra.TensorProduct.map (AlgHom.id k (alphaP k p)) (alphaPCounit k p)).comp Δ)).comp (Ideal.Quotient.mkₐ k I))
      (g := (AlgHom.id k (alphaP k p)).comp (Ideal.Quotient.mkₐ k I))
      (by
        simp [AlgHom.comp_apply, hmkX, hΔt, hεt, Algebra.TensorProduct.rid_tmul])
    exact DFunLike.congr_fun h q
  · ext x
    obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective x
    have h := Polynomial.algHom_ext (R := k)
      (f := ((Algebra.TensorProduct.lmul' k (S := alphaP k p)).comp
        ((Algebra.TensorProduct.map S (AlgHom.id k (alphaP k p))).comp Δ)).comp (Ideal.Quotient.mkₐ k I))
      (g := ((Algebra.ofId k (alphaP k p)).comp (alphaPCounit k p)).comp (Ideal.Quotient.mkₐ k I))
      (by
        simp only [AlgHom.comp_apply, hmkX, hΔt, map_add, map_one,
          Algebra.TensorProduct.map_tmul, AlgHom.id_apply, hSt, hεt,
          Algebra.TensorProduct.lmul'_apply_tmul, mul_one, one_mul,
          neg_add_cancel, map_zero])
    exact DFunLike.congr_fun h q
  · ext x
    obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective x
    have h := Polynomial.algHom_ext (R := k)
      (f := ((Algebra.TensorProduct.lmul' k (S := alphaP k p)).comp
        ((Algebra.TensorProduct.map (AlgHom.id k (alphaP k p)) S).comp Δ)).comp (Ideal.Quotient.mkₐ k I))
      (g := ((Algebra.ofId k (alphaP k p)).comp (alphaPCounit k p)).comp (Ideal.Quotient.mkₐ k I))
      (by
        simp only [AlgHom.comp_apply, hmkX, hΔt, map_add, map_one,
          Algebra.TensorProduct.map_tmul, AlgHom.id_apply, hSt, hεt,
          Algebra.TensorProduct.lmul'_apply_tmul, mul_one, one_mul,
          add_neg_cancel, map_zero])
    exact DFunLike.congr_fun h q
