import OMAStatements.S_mo_289886

open AlgebraicGeometry CategoryTheory TensorProduct Quaternion

namespace OMA.S_mo_289886

lemma basePt_injective (k K : Type) [Field k] [Field K] [Algebra k K] (Y : Scheme.{0})
    (s : Y ⟶ Spec (CommRingCat.of k)) : Function.Injective (basePt k K Y s) := by
  intro g₁ g₂ h
  have h' : Spec.map (CommRingCat.ofHom (algebraMap k K)) ≫ g₁.1 =
      Spec.map (CommRingCat.ofHom (algebraMap k K)) ≫ g₂.1 := congrArg Subtype.val h
  have : Flat (Spec.map (CommRingCat.ofHom (algebraMap k K))) := by
    rw [Flat.SpecMap_iff]
    exact (RingHom.flat_algebraMap_iff).2 inferInstance
  have : Surjective (Spec.map (CommRingCat.ofHom (algebraMap k K))) := by
    refine ⟨fun y => ⟨(⊥ : PrimeSpectrum K), ?_⟩⟩
    exact Subsingleton.elim (α := PrimeSpectrum k) _ _
  have := Flat.epi_of_flat_of_surjective (Spec.map (CommRingCat.ofHom (algebraMap k K)))
  exact Subtype.ext ((cancel_epi _).1 h')

section quat
variable (k : Type) [Field k] [LinearOrder k] [IsStrictOrderedRing k]

/-- The quaternion unit i. -/
def qi : ℍ[k] := QuaternionAlgebra.mk 0 1 0 0
/-- The quaternion unit j. -/
def qj : ℍ[k] := QuaternionAlgebra.mk 0 0 1 0
/-- The quaternion unit k. -/
def qk : ℍ[k] := QuaternionAlgebra.mk 0 0 0 1

lemma quat_central : Algebra.IsCentral k ℍ[k] := by
  refine ⟨fun q hq => ?_⟩
  rw [Subalgebra.mem_center_iff] at hq
  have h1 := hq (qi k)
  have h2 := hq (qj k)
  rw [Algebra.mem_bot]
  refine ⟨q.re, ?_⟩
  have a1 : (qi k).re * q.imJ - (qi k).imI * q.imK + (qi k).imJ * q.re + (qi k).imK * q.imI =
      q.re * (qi k).imJ - q.imI * (qi k).imK + q.imJ * (qi k).re + q.imK * (qi k).imI :=
    (Quaternion.imJ_mul _ _).symm.trans
      ((congrArg (fun x : ℍ[k] => x.imJ) h1).trans (Quaternion.imJ_mul _ _))
  have a2 : (qi k).re * q.imK + (qi k).imI * q.imJ - (qi k).imJ * q.imI + (qi k).imK * q.re =
      q.re * (qi k).imK + q.imI * (qi k).imJ - q.imJ * (qi k).imI + q.imK * (qi k).re :=
    (Quaternion.imK_mul _ _).symm.trans
      ((congrArg (fun x : ℍ[k] => x.imK) h1).trans (Quaternion.imK_mul _ _))
  have a3 : (qj k).re * q.imK + (qj k).imI * q.imJ - (qj k).imJ * q.imI + (qj k).imK * q.re =
      q.re * (qj k).imK + q.imI * (qj k).imJ - q.imJ * (qj k).imI + q.imK * (qj k).re :=
    (Quaternion.imK_mul _ _).symm.trans
      ((congrArg (fun x : ℍ[k] => x.imK) h2).trans (Quaternion.imK_mul _ _))
  have i1 : (qi k).re = 0 := rfl
  have i2 : (qi k).imI = 1 := rfl
  have i3 : (qi k).imJ = 0 := rfl
  have i4 : (qi k).imK = 0 := rfl
  have j1 : (qj k).re = 0 := rfl
  have j2 : (qj k).imI = 0 := rfl
  have j3 : (qj k).imJ = 1 := rfl
  have j4 : (qj k).imK = 0 := rfl
  rw [i1, i2, i3, i4] at a1 a2
  rw [j1, j2, j3, j4] at a3
  have b1 : q.imI = 0 := by linarith
  have b2 : q.imJ = 0 := by linarith
  have b3 : q.imK = 0 := by linarith
  change ((q.re : k) : ℍ[k]) = q
  exact QuaternionAlgebra.ext rfl b1.symm b2.symm b3.symm

/-- Hamilton quaternions over k as a central simple algebra. -/
noncomputable def quatCSA : CSA.{0, 0} k :=
  letI := quat_central k
  { AlgCat.of k ℍ[k] with
    isCentral := quat_central k
    isSimple := (inferInstance : IsSimpleRing ℍ[k])
    fin_dim := (inferInstance : Module.Finite k ℍ[k]) }

end quat

/-- The base field as a central simple algebra. -/
noncomputable def oneCSA (k : Type) [Field k] : CSA.{0, 0} k :=
  { AlgCat.of k k with
    isCentral := (inferInstance : Algebra.IsCentral k k)
    isSimple := (inferInstance : IsSimpleRing k)
    fin_dim := (inferInstance : Module.Finite k k) }

/-- A matrix block with a single nonzero column. -/
def colMat {D : Type} [Zero D] {n : ℕ} (i : Fin n) (v : Fin n → D) : Matrix (Fin n) (Fin n) D :=
  fun a b => if b = i then v a else 0

lemma quat_not_split (k : Type) [Field k] [LinearOrder k] [IsStrictOrderedRing k] (n m : ℕ)
    (hn : n ≠ 0) (hm : m ≠ 0)
    (e : Matrix (Fin n) (Fin n) ℍ[k] ≃ₐ[k] Matrix (Fin m) (Fin m) k) : False := by
  have hd : n * n * 4 = m * m := by
    have h := e.toLinearEquiv.finrank_eq
    simpa [Module.finrank_matrix, Quaternion.finrank_eq_four] using h
  have : NeZero m := ⟨hm⟩
  set E : Matrix (Fin m) (Fin m) k := Matrix.single 0 0 1 with hE
  have hE0 : E ≠ 0 := by
    intro h
    have := congrFun (congrFun h 0) 0
    simp [hE] at this
  have hx : e.symm E ≠ 0 := by simpa using hE0
  obtain ⟨i, l, hil⟩ : ∃ i l, e.symm E i l ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hx (Matrix.ext fun a b => hcon a b)
  let T : (Fin n → ℍ[k]) →ₗ[k] (Fin m → k) :=
    { toFun := fun v a => e (colMat i v) a 0
      map_add' := by
        intro v w
        have : colMat i (v + w) = colMat i v + colMat i w := by
          refine Matrix.ext fun a b => ?_
          by_cases h : b = i <;> simp [colMat, h]
        ext a; simp [this]
      map_smul' := by
        intro c v
        have : colMat i (c • v) = c • colMat i v := by
          refine Matrix.ext fun a b => ?_
          by_cases h : b = i <;> simp [colMat, h]
        ext a; simp [this] }
  have hT : Function.Injective T := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    have h1 : e (colMat i v) * E = 0 := by
      ext a b
      have hva : e (colMat i v) a 0 = 0 := congrFun hv a
      by_cases hb : b = 0
      · subst hb; simp [hE, hva]
      · simp [hE, Matrix.mul_single_apply_of_ne _ _ _ _ _ hb]
    have h2 : colMat i v * e.symm E = 0 := by
      apply e.injective
      rw [map_mul, AlgEquiv.apply_symm_apply, h1, map_zero]
    funext a
    have h3 := congrFun (congrFun h2 a) l
    rw [Matrix.mul_apply, Finset.sum_eq_single i] at h3
    · simp only [colMat, if_true, Matrix.zero_apply] at h3
      exact (mul_eq_zero.1 h3).resolve_right hil
    · intro b _ hb; simp [colMat, hb]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hle := LinearMap.finrank_le_finrank_of_injective hT
  have : n * 4 ≤ m := by
    simpa [Module.finrank_pi_fintype, Quaternion.finrank_eq_four] using hle
  have hn' : 0 < n := Nat.pos_of_ne_zero hn
  nlinarith

section split
variable (k : Type) [Field k] [LinearOrder k] [IsStrictOrderedRing k] [Algebra k ℂ]

/-- The Pauli-type matrices realizing the quaternion relations over C. -/
noncomputable def pauli : QuaternionAlgebra.Basis (R := k) (Matrix (Fin 2) (Fin 2) ℂ) (-1) 0 (-1) where
  i := !![Complex.I, 0; 0, -Complex.I]
  i_mul_i := by
    ext a b; fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  j := !![0, 1; -1, 0]
  j_mul_j := by
    ext a b; fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  k := !![0, Complex.I; Complex.I, 0]
  i_mul_j := by
    ext a b; fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  j_mul_i := by
    ext a b; fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

noncomputable def quatToMat : ℍ[k] →ₐ[k] Matrix (Fin 2) (Fin 2) ℂ := (pauli k).liftHom

noncomputable def splitHom : (ℂ ⊗[k] ℍ[k]) →ₐ[ℂ] Matrix (Fin 2) (Fin 2) ℂ :=
  Algebra.TensorProduct.lift (Algebra.ofId ℂ _) (quatToMat k)
    (fun x _ => Algebra.commutes x _)

lemma splitHom_tmul (z : ℂ) (q : ℍ[k]) : splitHom k (z ⊗ₜ q) = z • quatToMat k q := by
  refine (Algebra.TensorProduct.lift_tmul _ _ _ z q).trans ?_
  rw [Algebra.ofId_apply, Algebra.smul_def]

lemma quatToMat_qi : quatToMat k (qi k) = !![Complex.I, 0; 0, -Complex.I] := by
  change (pauli k).lift (QuaternionAlgebra.mk 0 1 0 0) = _
  simp [QuaternionAlgebra.Basis.lift, pauli]

lemma quatToMat_qj : quatToMat k (qj k) = !![0, 1; -1, 0] := by
  change (pauli k).lift (QuaternionAlgebra.mk 0 0 1 0) = _
  simp [QuaternionAlgebra.Basis.lift, pauli]

lemma quatToMat_qk : quatToMat k (qk k) = !![0, Complex.I; Complex.I, 0] := by
  change (pauli k).lift (QuaternionAlgebra.mk 0 0 0 1) = _
  simp [QuaternionAlgebra.Basis.lift, pauli]

lemma splitHom_surjective : Function.Surjective (splitHom k) := by
  intro M
  refine ⟨((M 0 0 + M 1 1) / 2) ⊗ₜ (1 : ℍ[k])
    + ((M 0 0 - M 1 1) / (2 * Complex.I)) ⊗ₜ qi k
    + ((M 0 1 - M 1 0) / 2) ⊗ₜ qj k
    + ((M 0 1 + M 1 0) / (2 * Complex.I)) ⊗ₜ qk k, ?_⟩
  simp only [map_add, splitHom_tmul, quatToMat_qi, quatToMat_qj, quatToMat_qk, map_one]
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  ext a b
  fin_cases a <;> fin_cases b <;> simp <;> field_simp <;> ring

lemma split_equiv : Nonempty ((ℂ ⊗[k] ℍ[k]) ≃ₐ[ℂ] Matrix (Fin 2) (Fin 2) ℂ) := by
  have hf : Module.finrank ℂ (ℂ ⊗[k] ℍ[k]) = Module.finrank ℂ (Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [Module.finrank_baseChange, Quaternion.finrank_eq_four]
    simp [Module.finrank_matrix]
  have hinj : Function.Injective (splitHom k).toLinearMap :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hf).2 (splitHom_surjective k)
  exact ⟨AlgEquiv.ofBijective (splitHom k) ⟨hinj, splitHom_surjective k⟩⟩

end split

/-- Two by two complex matrices as a central simple algebra. -/
noncomputable def matCSA : CSA.{0, 0} ℂ :=
  { AlgCat.of ℂ (Matrix (Fin 2) (Fin 2) ℂ) with
    isCentral := (inferInstance : Algebra.IsCentral ℂ (Matrix (Fin 2) (Fin 2) ℂ))
    isSimple := (inferInstance : IsSimpleRing (Matrix (Fin 2) (Fin 2) ℂ))
    fin_dim := (inferInstance : Module.Finite ℂ (Matrix (Fin 2) (Fin 2) ℂ)) }

lemma mat_eq_one : cls matCSA = cls (oneCSA ℂ) := by
  refine Quotient.sound ⟨1, 2, one_ne_zero, two_ne_zero, ⟨?_⟩⟩
  exact (Matrix.compAlgEquiv (Fin 1) (Fin 2) ℂ ℂ).trans
    (Matrix.reindexAlgEquiv ℂ ℂ (Equiv.uniqueProd (Fin 2) (Fin 1)))

end OMA.S_mo_289886

open OMA.S_mo_289886 in
theorem OMA.solution : type_of% @OMA.S_mo_289886.main := by
  refine ⟨basePt_injective, ?_, ?_⟩
  · intro k K _ _ _ H₀ H res hres ⟨Y, s, e₀, e, he⟩
    apply hres
    intro a b hab
    have : e (basePt k K Y s (e₀.symm a)) = e (basePt k K Y s (e₀.symm b)) := by
      rw [he, he, Equiv.apply_symm_apply, Equiv.apply_symm_apply, hab]
    exact e₀.symm.injective (basePt_injective k K Y s (e.injective this))
  · intro k _ _ _ _ ⟨Y, s, e₀, e, he⟩
    have h1 := he (e₀.symm (cls (quatCSA k))) (quatCSA k) matCSA (by simp) (split_equiv k)
    have h2 := he (e₀.symm (cls (oneCSA k))) (oneCSA k) (oneCSA ℂ) (by simp)
      ⟨Algebra.TensorProduct.rid k ℂ ℂ⟩
    rw [mat_eq_one, ← h2] at h1
    have h3 := e₀.symm.injective (basePt_injective k ℂ Y s (e.injective h1))
    obtain ⟨n, m, hn, hm, ⟨f⟩⟩ := Quotient.exact h3
    exact quat_not_split k n m hn hm f
