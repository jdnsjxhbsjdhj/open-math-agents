import OMAStatements.S_mo_488502

open Polynomial OMA.S_mo_488502

namespace OMA.P488502

variable {K : Type} [Field K]

theorem sum_mulVec {n : ℕ} {ι : Type} (s : Finset ι) (M : ι → Matrix (Fin n) (Fin n) K)
    (v : Fin n → K) : (∑ i ∈ s, M i).mulVec v = ∑ i ∈ s, (M i).mulVec v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih => rw [Finset.sum_insert hj, Finset.sum_insert hj, Matrix.add_mulVec, ih]

theorem pow_succ_mulVec {n : ℕ} (g : Matrix (Fin n) (Fin n) K) (i : ℕ) (v : Fin n → K) :
    (g ^ (i + 1)).mulVec v = g.mulVec ((g ^ i).mulVec v) := by
  rw [pow_succ', Matrix.mulVec_mulVec]

theorem pow_mem {n : ℕ} (g : Matrix (Fin n) (Fin n) K) (W : Submodule K (Fin n → K))
    (hW : ∀ v ∈ W, g.mulVec v ∈ W) (v : Fin n → K) (hv : v ∈ W) (i : ℕ) :
    (g ^ i).mulVec v ∈ W := by
  induction i with
  | zero => simpa using hv
  | succ i ih => rw [pow_succ_mulVec]; exact hW _ ih

theorem indep (p : ℕ) [hp : Fact p.Prime] {n : ℕ} (g : Matrix (Fin n) (Fin n) K) (a : K)
    (hga : g ^ p = a • (1 : Matrix (Fin n) (Fin n) K)) (ha : ∀ b : K, b ^ p ≠ a)
    (v : Fin n → K) (hv : v ≠ 0) :
    LinearIndependent K (fun i : Fin p => (g ^ (i : ℕ)).mulVec v) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  by_contra hne
  push Not at hne
  obtain ⟨i, hi⟩ := hne
  set f : K[X] := ∑ j : Fin p, C (c j) * X ^ (j : ℕ) with hfdef
  have hf0 : f ≠ 0 := by
    intro h
    apply hi
    have := congrArg (fun q : K[X] => q.coeff (i : ℕ)) h
    simpa [hfdef, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, Fin.val_inj] using this
  have hdeg : f.degree < p := Polynomial.degree_sum_fin_lt c
  have hirr : Irreducible (X ^ p - C a) := X_pow_sub_C_irreducible_of_prime hp.out ha
  have hnd : ¬ (X ^ p - C a) ∣ f := by
    intro h
    have h1 := Polynomial.degree_le_of_dvd h hf0
    rw [Polynomial.degree_X_pow_sub_C hp.out.pos] at h1
    exact absurd (lt_of_le_of_lt h1 hdeg) (lt_irrefl _)
  obtain ⟨u, w, huw⟩ := (Irreducible.coprime_iff_not_dvd hirr).2 hnd
  have hfv : (aeval g f).mulVec v = 0 := by
    rw [hfdef, map_sum, sum_mulVec]
    rw [← hc]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [map_mul, aeval_C, map_pow, aeval_X, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
      one_mul, Matrix.smul_mulVec]
  have hpv : (aeval g (X ^ p - C a)).mulVec v = 0 := by
    rw [map_sub, map_pow, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one, hga, sub_self,
      Matrix.zero_mulVec]
  have := congrArg (fun q : K[X] => (aeval g q).mulVec v) huw
  simp only [map_add, map_mul, map_one, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, hfv, hpv,
    Matrix.mulVec_zero, add_zero, Matrix.one_mulVec] at this
  exact hv this.symm

theorem scalar_of_pth (p : ℕ) [hp : Fact p.Prime] [CharP K p] {n : ℕ} (hn : 0 < n)
    (g : Matrix (Fin n) (Fin n) K) (a : K)
    (hga : g ^ p = a • (1 : Matrix (Fin n) (Fin n) K)) (hani : Anisotropic g) (b : K)
    (hb : b ^ p = a) : g = b • (1 : Matrix (Fin n) (Fin n) K) := by
  have hX : (X - C b : K[X]) ^ p = X ^ p - C a := by
    rw [sub_pow_char, ← C_pow, hb]
  set N := g - b • (1 : Matrix (Fin n) (Fin n) K) with hNdef
  have hN : N ^ p = 0 := by
    have := congrArg (aeval g) hX
    rw [map_pow, map_sub, aeval_X, aeval_C, map_sub, map_pow, aeval_X, aeval_C,
      Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, hga, sub_self] at this
    exact this
  have hdet : N.det = 0 := by
    haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    have : N.det ^ p = 0 := by rw [← Matrix.det_pow, hN, Matrix.det_zero]
    exact (pow_eq_zero_iff hp.out.ne_zero).1 this
  obtain ⟨v, hv0, hNv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
  have hcomm : N * g = g * N := by
    rw [hNdef, sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one]
  have hinv : ∀ x ∈ LinearMap.ker (Matrix.toLin' N), g.mulVec x ∈ LinearMap.ker (Matrix.toLin' N) := by
    intro x hx
    rw [LinearMap.mem_ker, Matrix.toLin'_apply] at hx ⊢
    rw [Matrix.mulVec_mulVec, hcomm, ← Matrix.mulVec_mulVec, hx, Matrix.mulVec_zero]
  rcases hani _ hinv with h | h
  · exfalso
    have hvk : v ∈ LinearMap.ker (Matrix.toLin' N) := by
      rw [LinearMap.mem_ker, Matrix.toLin'_apply]; exact hNv
    rw [h] at hvk
    exact hv0 ((Submodule.mem_bot K).1 hvk)
  · have h1 : Matrix.toLin' N = 0 := LinearMap.ker_eq_top.1 h
    have h2 : N = 0 := Matrix.toLin'.injective (by rw [h1, map_zero])
    exact sub_eq_zero.1 h2

theorem mono (p : ℕ) [hp : Fact p.Prime] (g : Matrix (Fin p) (Fin p) K) (a : K)
    (hga : g ^ p = a • (1 : Matrix (Fin p) (Fin p) K)) (v : Fin p → K)
    (hli : LinearIndependent K (fun i : Fin p => (g ^ (i : ℕ)).mulVec v))
    (hsp : ⊤ ≤ Submodule.span K (Set.range (fun i : Fin p => (g ^ (i : ℕ)).mulVec v))) :
    ∃ (B : Module.Basis (Fin p) K (Fin p → K)) (σ : Equiv.Perm (Fin p)) (c : Fin p → K),
      ∀ i, g.mulVec (B i) = c i • B (σ i) := by
  obtain ⟨m, hm⟩ : ∃ m, p = m + 1 := ⟨p - 1, by have := hp.out.pos; omega⟩
  subst hm
  refine ⟨Module.Basis.mk hli hsp, finRotate (m + 1),
    fun i => if i = Fin.last m then a else 1, fun i => ?_⟩
  rw [Module.Basis.mk_apply, Module.Basis.mk_apply, finRotate_succ_apply, ← pow_succ_mulVec]
  beta_reduce
  by_cases hi : i = Fin.last m
  · subst hi
    rw [if_pos rfl, Fin.last_add_one, Fin.val_last, Fin.val_zero, pow_zero, Matrix.one_mulVec, hga,
      Matrix.smul_mulVec, Matrix.one_mulVec]
  · rw [if_neg hi, one_smul, Fin.val_add_one_of_lt (Fin.lt_last_iff_ne_last.2 hi)]

end OMA.P488502

open OMA.P488502 in
theorem OMA.solution : type_of% @OMA.S_mo_488502.main := by
  refine ⟨?_, ?_⟩
  · intro K _ p hp _ n g a hga hns hani
    have hn : 0 < n := by
      rcases Nat.eq_zero_or_pos n with h | h
      · subst h
        exact absurd (Matrix.ext (fun i _ => i.elim0)) (hns 0)
      · exact h
    have ha : ∀ b : K, b ^ p ≠ a := fun b hb => hns b (scalar_of_pth p hn g a hga hani b hb)
    set v : Fin n → K := Pi.single ⟨0, hn⟩ 1 with hvdef
    have hv : v ≠ 0 := by
      intro h
      have := congrFun h ⟨0, hn⟩
      simp [hvdef] at this
    have hli := indep p g a hga ha v hv
    set W := Submodule.span K (Set.range (fun i : Fin p => (g ^ (i : ℕ)).mulVec v)) with hWdef
    have hv0 : v ∈ W := Submodule.subset_span ⟨⟨0, hp.out.pos⟩, by simp⟩
    have hle : W ≤ W.comap (Matrix.toLin' g) := by
      rw [hWdef, Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      simp only [SetLike.mem_coe, Submodule.mem_comap, Matrix.toLin'_apply]
      rw [← pow_succ_mulVec]
      by_cases hi : (i : ℕ) + 1 < p
      · exact Submodule.subset_span ⟨⟨(i : ℕ) + 1, hi⟩, rfl⟩
      · have : (i : ℕ) + 1 = p := by omega
        rw [this, hga, Matrix.smul_mulVec, Matrix.one_mulVec]
        exact W.smul_mem a hv0
    have hinv : ∀ x ∈ W, g.mulVec x ∈ W := by
      intro x hx
      have := hle hx
      simpa [Submodule.mem_comap, Matrix.toLin'_apply] using this
    have hWtop : W = ⊤ := by
      rcases hani W hinv with h | h
      · exfalso
        rw [h] at hv0
        exact hv ((Submodule.mem_bot K).1 hv0)
      · exact h
    have hsp : ⊤ ≤ Submodule.span K (Set.range (fun i : Fin p => (g ^ (i : ℕ)).mulVec v)) := by
      rw [← hWdef, hWtop]
    have hnp : n = p := by
      have h1 := Module.finrank_eq_card_basis (Module.Basis.mk hli hsp)
      rw [Module.finrank_fin_fun, Fintype.card_fin] at h1
      exact h1
    refine ⟨hnp, ha, ?_⟩
    subst hnp
    exact mono _ g a hga v hli hsp
  · intro K _ p hp _ a ha
    have hmon : (X ^ p - C a : K[X]).Monic := monic_X_pow_sub_C a hp.out.ne_zero
    let pb := AdjoinRoot.powerBasis' hmon
    have hdim : pb.dim = p := by
      rw [AdjoinRoot.powerBasis'_dim, natDegree_X_pow_sub_C]
    let b := pb.basis.reindex (finCongr hdim)
    let g := LinearMap.toMatrixAlgEquiv b
      (Algebra.lmul K (AdjoinRoot (X ^ p - C a)) (AdjoinRoot.root (X ^ p - C a)))
    have hroot : (AdjoinRoot.root (X ^ p - C a)) ^ p =
        algebraMap K (AdjoinRoot (X ^ p - C a)) a := by
      have := AdjoinRoot.eval₂_root (X ^ p - C a)
      simp only [eval₂_sub, eval₂_X_pow, eval₂_C] at this
      rw [AdjoinRoot.algebraMap_eq]
      exact sub_eq_zero.1 this
    have hga : g ^ p = a • (1 : Matrix (Fin p) (Fin p) K) := by
      simp only [g]
      rw [← map_pow, ← map_pow, hroot, AlgHom.commutes, AlgEquiv.commutes,
        Algebra.algebraMap_eq_smul_one]
    refine ⟨g, hga, ?_, ?_⟩
    · intro c hc
      have h1 := hga
      rw [hc, _root_.smul_pow, one_pow] at h1
      have h2 := congrFun (congrFun h1 ⟨0, hp.out.pos⟩) ⟨0, hp.out.pos⟩
      simp at h2
      exact ha c h2
    · intro W hW
      by_cases hW0 : W = ⊥
      · exact Or.inl hW0
      · right
        obtain ⟨v, hvW, hv⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW0
        have hli := indep p g a hga ha v hv
        have hsp := hli.span_eq_top_of_card_eq_finrank (by simp)
        rw [eq_top_iff, ← hsp, Submodule.span_le]
        rintro _ ⟨i, rfl⟩
        exact pow_mem g W hW v hvW _
