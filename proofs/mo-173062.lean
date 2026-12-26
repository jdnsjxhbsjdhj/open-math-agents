import OMAStatements.S_mo_173062

open OMA.S_mo_173062

namespace OMA.Aux173062

open MvPolynomial

universe u

variable {K : Type u} [CommRing K] {n d : ℕ}

lemma alternant_mem (f : Fin n → MvPolynomial (Fin d) K) (a b : Fin n) (hab : a < b) :
    alternant K n d f ∈ diagonalIdeal K n d a b := by
  rw [← Ideal.Quotient.eq_zero_iff_mem, alternant, RingHom.map_det]
  refine Matrix.det_zero_of_row_eq hab.ne ?_
  funext c
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, atPoint]
  have h : ((Ideal.Quotient.mkₐ K (diagonalIdeal K n d a b)).comp (rename fun i => (a, i))) =
      ((Ideal.Quotient.mkₐ K (diagonalIdeal K n d a b)).comp (rename fun i => (b, i))) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [AlgHom.comp_apply, rename_X, Ideal.Quotient.mkₐ_eq_mk]
    exact Ideal.Quotient.eq.2 (Ideal.subset_span ⟨i, rfl⟩)
  exact DFunLike.congr_fun h (f c)

lemma alternantIdeal_le : alternantIdeal K n d ≤ diagonalUnionIdeal K n d := by
  refine Ideal.span_le.2 ?_
  rintro _ ⟨f, rfl⟩
  simp only [diagonalUnionIdeal, SetLike.mem_coe, Ideal.mem_iInf]
  exact fun a b hab => alternant_mem f a b hab

lemma alt_mem (f : Fin n → MvPolynomial (Fin d) K) : alternant K n d f ∈ alternantIdeal K n d :=
  Ideal.subset_span ⟨f, rfl⟩

/-- first difference -/
noncomputable def du (i : Fin d) : Coord K 3 d := X (0, i) - X (2, i)
/-- second difference -/
noncomputable def dv (i : Fin d) : Coord K 3 d := X (1, i) - X (2, i)

lemma minor_mem (i j : Fin d) :
    (du i * dv j - du j * dv i : Coord K 3 d) ∈ alternantIdeal K 3 d := by
  have h := alt_mem (K := K) (n := 3) (d := d) ![1, X i, X j]
  convert h using 1
  simp [alternant, Matrix.det_fin_three, atPoint, du, dv]
  ring

lemma cubic_mem (i j k : Fin d) :
    (du i * dv j * (X (0, k) - X (1, k)) : Coord K 3 d) ∈ alternantIdeal K 3 d := by
  have h := alt_mem (K := K) (n := 3) (d := d) ![1, X i, X j * X k]
  have h1 := Ideal.mul_mem_left _ (X (2, j)) (minor_mem (K := K) i k)
  have h2 := Ideal.mul_mem_left _ (X (2, k)) (minor_mem (K := K) i j)
  have h3 := Ideal.mul_mem_left _ (du k) (minor_mem (K := K) i j)
  have h4 := Ideal.add_mem _ (Ideal.sub_mem _ (Ideal.add_mem _ h1 h2) h) h3
  convert h4 using 1
  simp [alternant, Matrix.det_fin_three, atPoint, du, dv]
  ring

/-- translation making the third point the origin -/
noncomputable def th : Coord K 3 d →ₐ[K] Coord K 3 d :=
  aeval fun q => if q.1 = 2 then X q else X q + X (2, q.2)
/-- its inverse -/
noncomputable def et : Coord K 3 d →ₐ[K] Coord K 3 d :=
  aeval fun q => if q.1 = 2 then X q else X q - X (2, q.2)
/-- replace the first point by the second -/
noncomputable def sb : Coord K 3 d →ₐ[K] Coord K 3 d :=
  aeval fun q => if q.1 = 0 then X (1, q.2) else X q

lemma et_th (p : Coord K 3 d) : et (th p) = p := by
  have h : (et.comp th : Coord K 3 d →ₐ[K] Coord K 3 d) = AlgHom.id K _ := by
    apply MvPolynomial.algHom_ext
    rintro ⟨a, i⟩
    by_cases h : a = 2 <;> simp [et, th, h]
  exact DFunLike.congr_fun h p

/-- translation followed by reduction modulo alternants -/
noncomputable def pe : Coord K 3 d →ₐ[K] (Coord K 3 d ⧸ alternantIdeal K 3 d) :=
  (Ideal.Quotient.mkₐ K _).comp et

lemma pe_eq_zero {p : Coord K 3 d} : pe p = 0 ↔ et p ∈ alternantIdeal K 3 d := by
  simp [pe, Ideal.Quotient.eq_zero_iff_mem]

lemma pe_swap (i j : Fin d) (g : Coord K 3 d) :
    pe (X (0, i) * (X (1, j) * g)) = pe (X (0, j) * (X (1, i) * g)) := by
  rw [← sub_eq_zero, ← map_sub, pe_eq_zero]
  convert Ideal.mul_mem_left _ (et g) (minor_mem (K := K) i j) using 1
  simp [et, du, dv]
  ring

lemma pe_cubic (i j k : Fin d) (g : Coord K 3 d) :
    pe (X (0, i) * (X (1, j) * (g * (X (0, k) - X (1, k))))) = 0 := by
  rw [pe_eq_zero]
  convert Ideal.mul_mem_left _ (et g) (cubic_mem (K := K) i j k) using 1
  simp [et, du, dv]
  ring

lemma sub_sb_mem (g : Coord K 3 d) : g - sb g ∈ diagonalIdeal K 3 d 0 1 := by
  rw [← Ideal.Quotient.eq]
  have h : (Ideal.Quotient.mkₐ K (diagonalIdeal K 3 d 0 1)) =
      (Ideal.Quotient.mkₐ K (diagonalIdeal K 3 d 0 1)).comp sb := by
    apply MvPolynomial.algHom_ext
    rintro ⟨a, i⟩
    by_cases h : a = 0
    · subst h
      simp only [AlgHom.comp_apply, sb, aeval_X, if_true, Ideal.Quotient.mkₐ_eq_mk]
      exact Ideal.Quotient.eq.2 (Ideal.subset_span ⟨i, rfl⟩)
    · simp [sb, h]
  exact DFunLike.congr_fun h g

lemma pe_diag (i j : Fin d) (g : Coord K 3 d) (hg : g ∈ diagonalIdeal K 3 d 0 1) :
    pe (X (0, i) * (X (1, j) * g)) = 0 := by
  induction hg using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨k, rfl⟩ := hx
    simpa using pe_cubic (K := K) i j k 1
  | zero => simp
  | add x y _ _ hx hy => rw [mul_add, mul_add, map_add, hx, hy, add_zero]
  | smul a x _ hx =>
    have e : (X (0, i) * (X (1, j) * (a • x)) : Coord K 3 d) =
        a * (X (0, i) * (X (1, j) * x)) := by
      rw [smul_eq_mul]; ring
    rw [e, map_mul, hx, mul_zero]

open Classical in
/-- value of the polarisation map on monomials -/
noncomputable def phiM (m : Fin 3 × Fin d →₀ ℕ) : Coord K 3 d ⧸ alternantIdeal K 3 d :=
  if h : ∃ i, m (1, i) ≠ 0 then
    pe (X (0, h.choose) * monomial (m - Finsupp.single (1, h.choose) 1) 1) else 0

lemma X_mul_mon (q : Fin 3 × Fin d) (m : Fin 3 × Fin d →₀ ℕ) (h : m q ≠ 0) :
    (X q * monomial (m - Finsupp.single q 1) 1 : Coord K 3 d) = monomial m 1 := by
  rw [X, monomial_mul, one_mul, add_tsub_cancel_of_le]
  rw [Finsupp.single_le_iff]
  omega

lemma phiM_eq (m : Fin 3 × Fin d →₀ ℕ) (i : Fin d) (hi : m (1, i) ≠ 0) :
    phiM (K := K) m = pe (X (0, i) * monomial (m - Finsupp.single (1, i) 1) 1) := by
  have h : ∃ i, m (1, i) ≠ 0 := ⟨i, hi⟩
  rw [phiM, dif_pos h]
  have hj := h.choose_spec
  set j := h.choose
  by_cases hij : j = i
  · rw [hij]
  have hne : ((1 : Fin 3), j) ≠ (1, i) := fun e => hij (Prod.ext_iff.1 e).2
  have e1 : (m - Finsupp.single (1, j) 1 : Fin 3 × Fin d →₀ ℕ) (1, i) ≠ 0 := by
    simpa [Finsupp.single_apply, hij] using hi
  have e2 : (m - Finsupp.single (1, i) 1 : Fin 3 × Fin d →₀ ℕ) (1, j) ≠ 0 := by
    simpa [Finsupp.single_apply, Ne.symm hij] using hj
  rw [← X_mul_mon _ _ e1, ← X_mul_mon _ _ e2, tsub_right_comm, pe_swap]

/-- the polarisation map: a second-point variable is turned into the first-point one -/
noncomputable def phi : Coord K 3 d →ₗ[K] (Coord K 3 d ⧸ alternantIdeal K 3 d) :=
  (MvPolynomial.basisMonomials _ K).constr K phiM

lemma phi_mon (m : Fin 3 × Fin d →₀ ℕ) : phi (monomial m (1 : K)) = phiM m := by
  have := (MvPolynomial.basisMonomials (Fin 3 × Fin d) K).constr_basis K (phiM (K := K)) m
  rwa [MvPolynomial.coe_basisMonomials] at this

lemma phi_X (i : Fin d) (g : Coord K 3 d) : phi (X (1, i) * g) = pe (X (0, i) * g) := by
  have h : phi ∘ₗ LinearMap.mulLeft K (X (1, i)) =
      (pe (K := K) (d := d)).toLinearMap ∘ₗ LinearMap.mulLeft K (X (0, i)) := by
    refine (MvPolynomial.basisMonomials (Fin 3 × Fin d) K).ext fun m => ?_
    rw [MvPolynomial.coe_basisMonomials]
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, AlgHom.toLinearMap_apply]
    have e : (X (1, i) * monomial m 1 : Coord K 3 d) =
        monomial (Finsupp.single (1, i) 1 + m) 1 := by
      rw [X, monomial_mul, one_mul]
    rw [e, phi_mon, phiM_eq _ i (by simp), add_tsub_cancel_left]
  exact LinearMap.congr_fun h g

lemma key_mon (i j : Fin d) (g : Coord K 3 d) :
    pe (X (0, i) * (X (1, j) * g)) = phi (sb (X (0, i) * (X (1, j) * g))) := by
  have e : (sb (X (0, i) * (X (1, j) * g)) : Coord K 3 d) =
      X (1, i) * (X (1, j) * sb g) := by
    simp [sb]
  rw [e, phi_X, ← sub_eq_zero, ← map_sub, ← mul_sub, ← mul_sub]
  exact pe_diag i j _ (sub_sb_mem g)

lemma key (q : Coord K 3 d) (h0 : ∀ m ∈ q.support, ∃ i, m (0, i) ≠ 0)
    (h1 : ∀ m ∈ q.support, ∃ i, m (1, i) ≠ 0) : pe q = phi (sb q) := by
  rw [q.as_sum]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  obtain ⟨i, hi⟩ := h0 m hm
  obtain ⟨j, hj⟩ := h1 m hm
  have e1 : (m - Finsupp.single (0, i) 1 : Fin 3 × Fin d →₀ ℕ) (1, j) ≠ 0 := by
    simpa [Finsupp.single_apply] using hj
  have e : (monomial m (coeff m q) : Coord K 3 d) = coeff m q •
      (X (0, i) * (X (1, j) *
        monomial (m - Finsupp.single (0, i) 1 - Finsupp.single (1, j) 1) 1)) := by
    rw [X_mul_mon _ _ e1, X_mul_mon _ _ hi, smul_monomial, smul_eq_mul, mul_one]
  rw [e, map_smul, map_smul, map_smul, key_mon]

lemma th_support (a : Fin 3) (ha : a ≠ 2) (p : Coord K 3 d) (hp : p ∈ diagonalIdeal K 3 d a 2) :
    ∀ m ∈ (th p).support, ∃ i, m (a, i) ≠ 0 := by
  have h : th p ∈ Ideal.span ((X : _ → Coord K 3 d) '' Set.range fun i : Fin d => (a, i)) := by
    have h2 : diagonalIdeal K 3 d a 2 ≤ (Ideal.span ((X : _ → Coord K 3 d) ''
        Set.range fun i : Fin d => (a, i))).comap th := by
      refine Ideal.span_le.2 ?_
      rintro _ ⟨i, rfl⟩
      simp only [SetLike.mem_coe, Ideal.mem_comap]
      refine Ideal.subset_span ⟨(a, i), ⟨i, rfl⟩, ?_⟩
      simp [th, ha]
    exact h2 hp
  rw [mem_ideal_span_X_image] at h
  intro m hm
  obtain ⟨_, ⟨i, rfl⟩, hi⟩ := h m hm
  exact ⟨i, hi⟩

lemma sb_th (p : Coord K 3 d) (hp : p ∈ diagonalIdeal K 3 d 0 1) : sb (th p) = 0 := by
  have h2 : diagonalIdeal K 3 d 0 1 ≤ RingHom.ker (sb.comp (th (K := K) (d := d))) := by
    refine Ideal.span_le.2 ?_
    rintro _ ⟨i, rfl⟩
    simp [th, sb, RingHom.mem_ker]
  exact h2 hp

lemma three : diagonalUnionIdeal K 3 d ≤ alternantIdeal K 3 d := by
  intro p hp
  simp only [diagonalUnionIdeal, Ideal.mem_iInf] at hp
  have h := key (th p) (th_support 0 (by decide) p (hp 0 2 (by decide)))
    (th_support 1 (by decide) p (hp 1 2 (by decide)))
  rw [sb_th p (hp 0 1 (by decide)), map_zero, pe_eq_zero, et_th] at h
  exact h

lemma two : diagonalUnionIdeal K 2 d ≤ alternantIdeal K 2 d := by
  intro p hp
  simp only [diagonalUnionIdeal, Ideal.mem_iInf] at hp
  refine (Ideal.span_le.2 ?_ : diagonalIdeal K 2 d 0 1 ≤ _) (hp 0 1 (by decide))
  rintro _ ⟨i, rfl⟩
  have h := neg_mem (alt_mem (K := K) (n := 2) (d := d) ![1, X i])
  convert h using 1
  simp [alternant, Matrix.det_fin_two, atPoint]

lemma one_or_zero (hn : n ≤ 1) : diagonalUnionIdeal K n d ≤ alternantIdeal K n d := by
  have h := alt_mem (K := K) (n := n) (d := d) fun _ => 1
  have e : alternant K n d (fun _ => 1) = 1 := by
    interval_cases n <;> simp [alternant, atPoint]
  rw [e] at h
  rw [(Ideal.eq_top_iff_one _).2 h]
  exact le_top

end OMA.Aux173062

theorem OMA.solution : type_of% @OMA.S_mo_173062.main := by
  intro K _ d
  refine ⟨fun n => OMA.Aux173062.alternantIdeal_le, fun n hn => ?_⟩
  refine le_antisymm OMA.Aux173062.alternantIdeal_le ?_
  rcases Nat.lt_or_ge 1 n with h | h
  · interval_cases n
    · exact OMA.Aux173062.two
    · exact OMA.Aux173062.three
  · exact OMA.Aux173062.one_or_zero h
