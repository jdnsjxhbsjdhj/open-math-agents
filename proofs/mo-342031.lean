import OMAStatements.S_mo_342031

namespace OMA.P_mo_342031

open OMA.S_mo_342031 Matrix ComplexConjugate

abbrev M2 := Matrix (Fin 2) (Fin 2) ℂ

/-! ### Matrices in SU(2) -/

def mk (a b : ℂ) : M2 := !![a, b; -conj b, conj a]

lemma mk_mem {a b : ℂ} (h : a * conj a + b * conj b = 1) : mk a b ∈ SU2 := by
  rw [mem_specialUnitaryGroup_iff, mem_unitaryGroup_iff]
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [mk, Matrix.mul_apply, Fin.sum_univ_two, star_eq_conjTranspose, conjTranspose_apply] <;>
      first | linear_combination h | ring
  · simp only [mk, det_fin_two_of]; linear_combination h

lemma form (A : SU2) : ∃ a b : ℂ, A.1 = mk a b ∧ a * conj a + b * conj b = 1 := by
  obtain ⟨A, hA⟩ := A
  obtain ⟨h1, h2⟩ := mem_specialUnitaryGroup_iff.1 hA
  have h3 : star A = adjugate A := by
    have h4 := mem_unitaryGroup_iff'.1 h1
    calc star A = star A * (A * adjugate A) := by rw [mul_adjugate, h2, one_smul, mul_one]
      _ = adjugate A := by rw [← mul_assoc, h4, one_mul]
  have e1 : conj (A 0 0) = A 1 1 := by
    have := congrFun (congrFun h3 0) 0
    simpa [adjugate_fin_two, star_eq_conjTranspose, conjTranspose_apply] using this
  have e2 : conj (A 0 1) = - A 1 0 := by
    have := congrFun (congrFun h3 1) 0
    simpa [adjugate_fin_two, star_eq_conjTranspose, conjTranspose_apply] using this
  refine ⟨A 0 0, A 0 1, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [mk, e1, e2]
  · rw [e1, e2, ← h2, det_fin_two]; ring

lemma trace_mk (a b : ℂ) : (mk a b).trace = a + conj a := by simp [mk, trace_fin_two]

/-- Cayley and Hamilton. -/
lemma ch (A : SU2) : A.1 * A.1 = A.1.trace • A.1 - 1 := by
  obtain ⟨a, b, h, h1⟩ := form A
  rw [h, trace_mk]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mk, Matrix.mul_apply, Fin.sum_univ_two] <;> first | linear_combination -h1 | ring

lemma trace_inv (A : SU2) : (A⁻¹).1.trace = A.1.trace := by
  obtain ⟨a, b, h, h1⟩ := form A
  have : (A⁻¹).1 = star A.1 := rfl
  rw [this, h, star_eq_conjTranspose, trace_conjTranspose, trace_mk]
  simp [add_comm]

lemma neg_mem (A : SU2) : -A.1 ∈ SU2 := by
  obtain ⟨a, b, h, h1⟩ := form A
  have : -A.1 = mk (-a) (-b) := by rw [h]; ext i j; fin_cases i <;> fin_cases j <;> simp [mk]
  rw [this]; exact mk_mem (by simpa using h1)

/-! ### Reducible and irreducible homomorphisms -/

/-- Two commuting matrices have a common eigenvector. -/
lemma common (X Y : M2) (h : X * Y = Y * X) : ∃ v : Fin 2 → ℂ, v ≠ 0 ∧ (∃ c : ℂ, X.mulVec v = c • v) ∧ ∃ c : ℂ, Y.mulVec v = c • v := by
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue (Matrix.toLin' X)
  let W := Module.End.eigenspace (Matrix.toLin' X) c
  have hW : ∀ w ∈ W, Matrix.toLin' Y w ∈ W := by
    intro w hw
    rw [Module.End.mem_eigenspace_iff] at hw ⊢
    rw [toLin'_apply] at hw
    rw [toLin'_apply, toLin'_apply, mulVec_mulVec, h, ← mulVec_mulVec, hw, mulVec_smul]
  have : Nontrivial W := (Submodule.nontrivial_iff_ne_bot).2 hc
  obtain ⟨d, hd⟩ := Module.End.exists_eigenvalue ((Matrix.toLin' Y).restrict hW)
  obtain ⟨w, hw⟩ := hd.exists_hasEigenvector
  refine ⟨w.1, fun h0 => hw.2 (Subtype.ext h0), ⟨c, ?_⟩, d, ?_⟩
  · have := Module.End.mem_eigenspace_iff.1 w.2
    rwa [toLin'_apply] at this
  · have := congrArg Subtype.val hw.apply_eq_smul
    simpa [LinearMap.restrict_apply, toLin'_apply] using this

variable {G : Type} [Group G]

/-- The elements which have v as an eigenvector. -/
def stab (ρ : G →* SU2) (v : Fin 2 → ℂ) : Subgroup G where
  carrier := {g | ∃ c : ℂ, (ρ g).1.mulVec v = c • v}
  one_mem' := ⟨1, by simp⟩
  mul_mem' := by
    rintro g h ⟨c, hc⟩ ⟨d, hd⟩
    refine ⟨d * c, ?_⟩
    have : (ρ (g * h)).1 = (ρ g).1 * (ρ h).1 := by rw [map_mul]; rfl
    rw [this, ← mulVec_mulVec, hd, mulVec_smul, hc, smul_smul]
  inv_mem' := by
    rintro g ⟨c, hc⟩
    have h1 : (ρ g⁻¹).1 * (ρ g).1 = 1 := by
      have : ρ g⁻¹ * ρ g = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
      exact congrArg Subtype.val this
    have h2 : c • (ρ g⁻¹).1.mulVec v = v := by
      rw [← mulVec_smul, ← hc, mulVec_mulVec, h1, one_mulVec]
    by_cases h0 : c = 0
    · rw [h0, zero_smul] at h2
      exact ⟨0, by rw [← h2]; simp⟩
    · exact ⟨c⁻¹, by nth_rewrite 2 [← h2]; rw [smul_smul, inv_mul_cancel₀ h0, one_smul]⟩

lemma gauge_equiv (G : Type) [Group G] : Equivalence (GaugeEquivalent (G := G)) where
  refl ρ := ⟨1, by simp⟩
  symm := by
    rintro ρ σ ⟨u, h⟩
    exact ⟨u⁻¹, fun g => by rw [h]; group⟩
  trans := by
    rintro ρ σ τ ⟨u, h⟩ ⟨w, h'⟩
    exact ⟨w * u, fun g => by rw [h', h]; group⟩

/-! ### The Poincare group -/

abbrev gx : PoincareGroup := PresentedGroup.of 0
abbrev gy : PoincareGroup := PresentedGroup.of 1
abbrev gz : PoincareGroup := PresentedGroup.of 2

lemma relx : gx ^ 2 = gx * gy * gz := by
  have : (PresentedGroup.mk poincareRelations) (FreeGroup.of 0 ^ 2 * (FreeGroup.of 0 * FreeGroup.of 1 * FreeGroup.of 2)⁻¹) = 1 :=
    PresentedGroup.one_of_mem (by simp [poincareRelations])
  rw [map_mul, map_inv, mul_inv_eq_one, map_pow, map_mul, map_mul] at this
  exact this
lemma rely : gy ^ 3 = gx * gy * gz := by
  have : (PresentedGroup.mk poincareRelations) (FreeGroup.of 1 ^ 3 * (FreeGroup.of 0 * FreeGroup.of 1 * FreeGroup.of 2)⁻¹) = 1 :=
    PresentedGroup.one_of_mem (by simp [poincareRelations])
  rw [map_mul, map_inv, mul_inv_eq_one, map_pow, map_mul, map_mul] at this
  exact this
lemma relz : gz ^ 5 = gx * gy * gz := by
  have : (PresentedGroup.mk poincareRelations) (FreeGroup.of 2 ^ 5 * (FreeGroup.of 0 * FreeGroup.of 1 * FreeGroup.of 2)⁻¹) = 1 :=
    PresentedGroup.one_of_mem (by simp [poincareRelations])
  rw [map_mul, map_inv, mul_inv_eq_one, map_pow, map_mul, map_mul] at this
  exact this

lemma top_of (H : Subgroup PoincareGroup) (hx : gx ∈ H) (hy : gy ∈ H) (hz : gz ∈ H) (g : PoincareGroup) : g ∈ H := by
  have h : (⊤ : Subgroup PoincareGroup) ≤ H := by
    rw [← PresentedGroup.closure_range_of, Subgroup.closure_le]
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact hx
    · exact hy
    · exact hz
  exact h (Subgroup.mem_top g)

lemma perfect : Subsingleton (Abelianization PoincareGroup) := by
  have key : ∀ {A : Type} [CommGroup A] (x y z : A), x ^ 2 = x * y * z → y ^ 3 = x * y * z → z ^ 5 = x * y * z →
      x = 1 ∧ y = 1 ∧ z = 1 := by
    intro A _ x y z h1 h2 h3
    have e1 : x = y * z := by rw [pow_two, mul_assoc] at h1; exact mul_left_cancel h1
    subst e1
    have e2 : y = z ^ 2 := by
      have : y ^ 2 * y = y ^ 2 * z ^ 2 := by
        calc y ^ 2 * y = y ^ 3 := by rw [← pow_succ]
          _ = y * z * y * z := h2
          _ = y ^ 2 * z ^ 2 := by rw [pow_two, pow_two]; ac_rfl
      exact mul_left_cancel this
    subst e2
    have e3 : z = 1 := by
      have : z ^ 5 * z = z ^ 5 * 1 := by
        rw [mul_one]
        calc z ^ 5 * z = z ^ 2 * z * z ^ 2 * z := by group
          _ = z ^ 5 := h3.symm
      exact mul_left_cancel this
    subst e3; simp
  have h := key (Abelianization.of gx) (Abelianization.of gy) (Abelianization.of gz)
    (by rw [← map_pow, relx, map_mul, map_mul]) (by rw [← map_pow, rely, map_mul, map_mul])
    (by rw [← map_pow, relz, map_mul, map_mul])
  have h2 : ∀ g : PoincareGroup, g ∈ (Abelianization.of (G := PoincareGroup)).ker :=
    top_of _ h.1 h.2.1 h.2.2
  refine ⟨fun a b => ?_⟩
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective a
  obtain ⟨k, rfl⟩ := QuotientGroup.mk_surjective b
  exact (h2 g).trans (h2 k).symm

/-! ### The traces of an irreducible homomorphism -/

lemma not_comm (ρ : PoincareGroup →* SU2) (hρ : IsIrreducible ρ) : (ρ gx).1 * (ρ gy).1 ≠ (ρ gy).1 * (ρ gx).1 := by
  intro h
  obtain ⟨v, hv, hx, hy⟩ := common _ _ h
  obtain ⟨g, hg⟩ := hρ v hv
  have h1 : gx ∈ stab ρ v := hx
  have h2 : gy ∈ stab ρ v := hy
  have h3 : gz ∈ stab ρ v := by
    have : gz = (gx * gy)⁻¹ * gx ^ 2 := by rw [relx]; group
    rw [this]
    exact mul_mem (inv_mem (mul_mem h1 h2)) (pow_mem h1 2)
  obtain ⟨c, hc⟩ := top_of _ h1 h2 h3 g
  exact hg c hc

lemma scalar_of {A : M2} {p q : ℂ} (hp : p ≠ 0) (h : p • A = q • (1 : M2)) : A = (p⁻¹ * q) • (1 : M2) := by
  rw [mul_smul, ← h, smul_smul, inv_mul_cancel₀ hp, one_smul]

lemma traces (ρ : PoincareGroup →* SU2) (hρ : IsIrreducible ρ) :
    (ρ gx).1.trace = 0 ∧ (ρ gy).1.trace = 1 ∧ (ρ gz).1.trace ^ 2 = (ρ gz).1.trace + 1 ∧
      ((ρ gx).1 * (ρ gy).1).trace = - (ρ gz).1.trace := by
  have nc := not_comm ρ hρ
  have r1 : (ρ gx).1 * (ρ gx).1 = (ρ gx).1 * (ρ gy).1 * (ρ gz).1 := by
    have := congrArg (fun g => (ρ g).1) relx
    simpa [pow_two] using this
  have r2 : (ρ gy).1 * (ρ gy).1 * (ρ gy).1 = (ρ gx).1 * (ρ gy).1 * (ρ gz).1 := by
    have := congrArg (fun g => (ρ g).1) rely
    simpa [pow_succ] using this
  have r3 : (ρ gz).1 * (ρ gz).1 * (ρ gz).1 * (ρ gz).1 * (ρ gz).1 = (ρ gx).1 * (ρ gy).1 * (ρ gz).1 := by
    have := congrArg (fun g => (ρ g).1) relz
    simpa [pow_succ] using this
  have cx := ch (ρ gx)
  have cy := ch (ρ gy)
  have cz := ch (ρ gz)
  have zi : (ρ gz).1 * ((ρ gz)⁻¹).1 = 1 := congrArg Subtype.val (mul_inv_cancel (ρ gz))
  have zt := trace_inv (ρ gz)
  generalize (ρ gx).1 = X at *
  generalize (ρ gy).1 = Y at *
  generalize ((ρ gz)⁻¹).1 = Zi at *
  generalize (ρ gz).1 = Z at *
  -- the trace of X vanishes
  have tx : X.trace = 0 := by
    by_contra h0
    apply nc
    have e : X.trace • X = X * Y * Z + 1 := by rw [← r1, cx]; abel
    have hc : (X * Y * Z) * Y = Y * (X * Y * Z) := by rw [← r2]; simp only [mul_assoc]
    have e2 : X.trace • (X * Y) = X.trace • (Y * X) := by
      rw [← smul_mul_assoc, ← mul_smul_comm, e, add_mul, mul_add, hc, one_mul, mul_one]
    exact smul_right_injective _ h0 e2
  have hH : X * Y * Z = -1 := by rw [← r1, cx, tx, zero_smul, zero_sub]
  rw [hH] at r2 r3
  have hXY : X * Y = -Zi := by
    calc X * Y = X * Y * (Z * Zi) := by rw [zi, mul_one]
      _ = (X * Y * Z) * Zi := by simp only [mul_assoc]
      _ = -Zi := by rw [hH, neg_one_mul]
  have scal : ∀ c : ℂ, Y ≠ c • (1 : M2) := by
    rintro c rfl
    exact nc (by simp)
  have scalz : ∀ c : ℂ, Z ≠ c • (1 : M2) := by
    intro c hc
    rw [hc, mul_smul_comm, mul_one] at hH
    have hc0 : c ≠ 0 := by
      rintro rfl
      rw [zero_smul] at hH
      have := congrFun (congrFun hH 0) 0
      simp at this
    have h1 : X * Y = (c⁻¹ * (-1)) • (1 : M2) := scalar_of hc0 (by rw [hH, neg_smul, one_smul])
    have h2 : X * X = -1 := by rw [cx, tx, zero_smul, zero_sub]
    have h3 : Y = (c⁻¹) • X := by
      calc Y = -((X * X) * Y) := by rw [h2]; simp
        _ = -(X * (X * Y)) := by rw [mul_assoc]
        _ = c⁻¹ • X := by rw [h1]; simp
    exact nc (by rw [h3]; simp)
  have ty : Y.trace = 1 := by
    generalize Y.trace = s at *
    have h3 : (s ^ 2 - 1) • Y = (s - 1) • (1 : M2) := by
      have : (s ^ 2 - 1) • Y - s • (1 : M2) = -1 := by
        rw [← r2, cy, sub_mul, smul_mul_assoc, cy, one_mul]
        module
      have h4 := eq_add_of_sub_eq this
      rw [h4]; module
    by_cases h0 : s ^ 2 - 1 = 0
    · rw [h0, zero_smul] at h3
      have := congrFun (congrFun h3 0) 0
      simp at this
      linear_combination -this
    · exact absurd (scalar_of h0 h3) (scal _)
  refine ⟨tx, ty, ?_, by rw [hXY, trace_neg, zt]⟩
  generalize Z.trace = t at *
  have h3 : (t ^ 4 - 3 * t ^ 2 + 1) • Z = (t ^ 3 - 2 * t - 1) • (1 : M2) := by
    have e3 : Z * Z * Z = (t ^ 2 - 1) • Z - t • (1 : M2) := by
      rw [cz, sub_mul, smul_mul_assoc, cz, one_mul]; module
    have e4 : Z * Z * Z * Z = (t ^ 3 - 2 * t) • Z - (t ^ 2 - 1) • (1 : M2) := by
      rw [e3, sub_mul, smul_mul_assoc, cz, smul_mul_assoc, one_mul]; module
    have : (t ^ 4 - 3 * t ^ 2 + 1) • Z - (t ^ 3 - 2 * t) • (1 : M2) = -1 := by
      rw [← r3, e4, sub_mul, smul_mul_assoc, cz, smul_mul_assoc, one_mul]; module
    have h4 := eq_add_of_sub_eq this
    rw [h4]; module
  by_cases h0 : t ^ 4 - 3 * t ^ 2 + 1 = 0
  · rw [h0, zero_smul] at h3
    have h5 := congrFun (congrFun h3 0) 0
    simp at h5
    linear_combination -h0 - t * h5
  · exact absurd (scalar_of h0 h3) (scalz _)

/-! ### Uniqueness up to conjugation -/

/-- The diagonal matrix with entries i, -i. -/
def K : M2 := mk Complex.I 0

lemma norm_mem {a b : ℂ} (h : mk a b ≠ 0) :
    ∃ r : ℝ, r ≠ 0 ∧ (r : ℂ) • mk a b ∈ SU2 := by
  have h1 : 0 < Complex.normSq a + Complex.normSq b := by
    by_contra h0
    have h2 := Complex.normSq_nonneg a
    have h3 := Complex.normSq_nonneg b
    have h4 : a = 0 := Complex.normSq_eq_zero.1 (by linarith)
    have h5 : b = 0 := Complex.normSq_eq_zero.1 (by linarith)
    apply h
    rw [h4, h5]; ext i j; fin_cases i <;> fin_cases j <;> simp [mk]
  set N := Complex.normSq a + Complex.normSq b with hN
  refine ⟨(Real.sqrt N)⁻¹, inv_ne_zero (Real.sqrt_pos.2 h1).ne', ?_⟩
  have h2 : (((Real.sqrt N)⁻¹ : ℝ) : ℂ) • mk a b = mk ((((Real.sqrt N)⁻¹ : ℝ) : ℂ) * a) ((((Real.sqrt N)⁻¹ : ℝ) : ℂ) * b) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [mk]
  rw [h2]
  apply mk_mem
  have h3 : ((Real.sqrt N)⁻¹) ^ 2 * N = 1 := by
    rw [inv_pow, Real.sq_sqrt h1.le, inv_mul_cancel₀ h1.ne']
  have h4 : (((Real.sqrt N)⁻¹ : ℝ) : ℂ) ^ 2 * (a * conj a + b * conj b) = 1 := by
    rw [Complex.mul_conj, Complex.mul_conj, ← Complex.ofReal_add, ← hN]; exact_mod_cast h3
  simp only [map_mul, Complex.conj_ofReal]
  linear_combination h4

/-- An element of trace zero is conjugate to K. -/
lemma diagonalize (X : SU2) (h : X.1.trace = 0) : ∃ u : SU2, u.1 * X.1 = K * u.1 := by
  obtain ⟨a, b, hX, h1⟩ := form X
  rw [hX, trace_mk] at h
  rw [hX]
  have ha : conj a = -a := by linear_combination h
  by_cases h0 : mk (1 - Complex.I * a) (-Complex.I * b) = 0
  · have e1 := congrFun (congrFun h0 0) 0
    have e2 := congrFun (congrFun h0 0) 1
    simp [mk] at e1 e2
    refine ⟨⟨mk 0 1, mk_mem (by simp)⟩, ?_⟩
    have e3 : a = -Complex.I := by linear_combination Complex.I * e1 + a * Complex.I_sq
    rw [e2, e3]
    ext i j; fin_cases i <;> fin_cases j <;> simp [mk, K, Matrix.mul_apply, Fin.sum_univ_two]
  · obtain ⟨r, hr, hm⟩ := norm_mem h0
    refine ⟨⟨_, hm⟩, ?_⟩
    simp only [smul_mul_assoc, mul_smul_comm]
    congr 1
    rw [ha] at h1
    ext i j
    fin_cases i <;> fin_cases j <;> simp [mk, K, Matrix.mul_apply, Fin.sum_univ_two, ha]
    · linear_combination Complex.I * h1 + a * Complex.I_sq
    · linear_combination b * Complex.I_sq
    · linear_combination (-conj b) * Complex.I_sq
    · linear_combination (-Complex.I) * h1 - a * Complex.I_sq

/-- The normal form of the second matrix. -/
noncomputable def L (t : ℂ) (r : ℝ) : M2 := mk (1 / 2 + t / 2 * Complex.I) r

/-- A pair with the traces of an irreducible homomorphism has a normal form. -/
lemma normal_form (X Y : SU2) (t : ℝ) (hx : X.1.trace = 0) (hy : Y.1.trace = 1) (hxy : (X.1 * Y.1).trace = -t) :
    ∃ u : SU2, u.1 * X.1 = K * u.1 ∧ u.1 * Y.1 = L t (Real.sqrt ((3 - t ^ 2) / 4)) * u.1 := by
  obtain ⟨u, hu⟩ := diagonalize X hx
  have uu : (u⁻¹).1 * u.1 = 1 := congrArg Subtype.val (inv_mul_cancel u)
  have uu' : u.1 * (u⁻¹).1 = 1 := congrArg Subtype.val (mul_inv_cancel u)
  obtain ⟨a, b, hY, h1⟩ := form (u * Y * u⁻¹)
  have hY' : u.1 * Y.1 * (u⁻¹).1 = mk a b := hY
  have t1 : a + conj a = 1 := by
    rw [← trace_mk a b, ← hY', trace_mul_comm, ← mul_assoc, uu, one_mul, hy]
  have t2 : Complex.I * a - Complex.I * conj a = -t := by
    have : (K * mk a b).trace = -t := by
      rw [← hY', ← hxy, trace_mul_comm X.1 Y.1]
      calc (K * (u.1 * Y.1 * (u⁻¹).1)).trace = (K * u.1 * (Y.1 * (u⁻¹).1)).trace := by simp only [mul_assoc]
        _ = (u.1 * (X.1 * (Y.1 * (u⁻¹).1))).trace := by rw [← hu, mul_assoc]
        _ = (X.1 * (Y.1 * (u⁻¹).1) * u.1).trace := trace_mul_comm _ _
        _ = (X.1 * Y.1 * ((u⁻¹).1 * u.1)).trace := by simp only [mul_assoc]
        _ = (Y.1 * X.1).trace := by rw [uu, mul_one, trace_mul_comm]
    rw [← this]
    simp [K, mk, trace_fin_two]; ring
  have ha : a = 1 / 2 + t / 2 * Complex.I := by
    linear_combination t1 / 2 - Complex.I / 2 * t2 + (a - conj a) / 2 * Complex.I_sq
  have hb : Complex.normSq b = (3 - t ^ 2) / 4 := by
    have : (Complex.normSq b : ℂ) = (((3 - t ^ 2) / 4 : ℝ) : ℂ) := by
      rw [← Complex.mul_conj]
      have h2 : conj a = 1 / 2 - t / 2 * Complex.I := by linear_combination t1 - ha
      rw [h2, ha] at h1
      push_cast
      linear_combination h1 + t ^ 2 / 4 * Complex.I_sq
    exact_mod_cast this
  -- a diagonal matrix makes b real
  obtain ⟨w, hw1, hw2⟩ : ∃ w : ℂ, w * conj w = 1 ∧ w * b = (Real.sqrt ((3 - t ^ 2) / 4) : ℂ) * conj w := by
    have hs : (Real.sqrt ((3 - t ^ 2) / 4)) = ‖b‖ := by rw [← hb, Complex.normSq_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
    rw [hs]
    refine ⟨Complex.exp (-(b.arg / 2 : ℝ) * Complex.I), ?_, ?_⟩
    · rw [← Complex.exp_conj, ← Complex.exp_add]
      simp only [map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I]
      rw [show ∀ z : ℂ, -z * Complex.I + -z * -Complex.I = 0 from fun z => by ring, Complex.exp_zero]
    · rw [← Complex.exp_conj]
      nth_rewrite 2 [← Complex.norm_mul_exp_arg_mul_I b]
      rw [mul_left_comm, ← Complex.exp_add]
      congr 2
      simp only [map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I]
      push_cast; ring
  let d : SU2 := ⟨mk w 0, mk_mem (by simpa using hw1)⟩
  have hd : d.1 = mk w 0 := rfl
  refine ⟨d * u, ?_, ?_⟩
  · change d.1 * u.1 * X.1 = K * (d.1 * u.1)
    rw [mul_assoc, hu, ← mul_assoc, ← mul_assoc]
    congr 1
    rw [hd]
    ext i j; fin_cases i <;> fin_cases j <;> simp [mk, K, Matrix.mul_apply, Fin.sum_univ_two, mul_comm]
  · change d.1 * u.1 * Y.1 = _ * (d.1 * u.1)
    have e1 : u.1 * Y.1 = mk a b * u.1 := by rw [← hY', mul_assoc, uu, mul_one]
    rw [mul_assoc, e1, ← mul_assoc, ← mul_assoc]
    congr 1
    rw [hd, L, ← ha]
    have hw3 := congrArg conj hw2
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_conj] at hw3
    generalize Real.sqrt ((3 - t ^ 2) / 4) = r at *
    ext i j; fin_cases i <;> fin_cases j <;> simp [mk, Matrix.mul_apply, Fin.sum_univ_two]
    · ring
    · exact hw2
    · exact hw3
    · ring

lemma unique (ρ σ : {ρ : PoincareGroup →* SU2 // IsIrreducible ρ}) (h : (ρ.1 gz).1.trace = (σ.1 gz).1.trace) :
    GaugeEquivalent ρ σ := by
  obtain ⟨a1, a2, a3, a4⟩ := traces ρ.1 ρ.2
  obtain ⟨b1, b2, b3, b4⟩ := traces σ.1 σ.2
  obtain ⟨t, ht⟩ : ∃ t : ℝ, (ρ.1 gz).1.trace = t := by
    obtain ⟨a, b, h1, _⟩ := form (ρ.1 gz)
    exact ⟨2 * a.re, by rw [h1, trace_mk, Complex.add_conj]⟩
  rw [ht] at a4
  rw [← h, ht] at b4
  obtain ⟨u, u1, u2⟩ := normal_form _ _ t a1 a2 a4
  obtain ⟨w, w1, w2⟩ := normal_form _ _ t b1 b2 b4
  have key : ∀ g, u.1 * (ρ.1 g).1 * (u⁻¹).1 = w.1 * (σ.1 g).1 * (w⁻¹).1 → σ.1 g = (w⁻¹ * u) * ρ.1 g * (w⁻¹ * u)⁻¹ := by
    intro g hg
    have hg' : u * ρ.1 g * u⁻¹ = w * σ.1 g * w⁻¹ := Subtype.ext hg
    calc σ.1 g = w⁻¹ * (w * σ.1 g * w⁻¹) * w := by group
      _ = _ := by rw [← hg']; group
  have uu' : u.1 * (u⁻¹).1 = 1 := congrArg Subtype.val (mul_inv_cancel u)
  have ww' : w.1 * (w⁻¹).1 = 1 := congrArg Subtype.val (mul_inv_cancel w)
  have hx := key gx (by rw [u1, w1, mul_assoc, mul_assoc, uu', ww'])
  have hy := key gy (by rw [u2, w2, mul_assoc, mul_assoc, uu', ww'])
  refine ⟨w⁻¹ * u, fun g => ?_⟩
  let τ : PoincareGroup →* SU2 := (MulAut.conj (w⁻¹ * u)).toMonoidHom.comp ρ.1
  have hx' : gx ∈ MonoidHom.eqLocus σ.1 τ := hx
  have hy' : gy ∈ MonoidHom.eqLocus σ.1 τ := hy
  have hz' : gz ∈ MonoidHom.eqLocus σ.1 τ := by
    have : gz = (gx * gy)⁻¹ * gx ^ 2 := by rw [relx]; group
    rw [this]
    exact mul_mem (inv_mem (mul_mem hx' hy')) (pow_mem hx' 2)
  exact top_of _ hx' hy' hz' g

/-! ### Existence -/

lemma exist (t : ℝ) (ht : t ^ 2 = t + 1) (ht2 : t < 2) :
    ∃ ρ : {ρ : PoincareGroup →* SU2 // IsIrreducible ρ}, (ρ.1 gz).1.trace = t := by
  set r := Real.sqrt ((3 - t ^ 2) / 4) with hr
  have hpos : 0 < (3 - t ^ 2) / 4 := by rw [ht]; linarith
  have hr0 : r ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
  have hr2 : (r : ℂ) * r = (3 - t ^ 2) / 4 := by
    have : r * r = (3 - t ^ 2) / 4 := Real.mul_self_sqrt hpos.le
    exact_mod_cast this
  let X : SU2 := ⟨K, mk_mem (by simp)⟩
  let Y : SU2 := ⟨L t r, mk_mem (by
    simp only [map_add, map_mul, map_div₀, map_one, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
    linear_combination hr2 - t ^ 2 / 4 * Complex.I_sq)⟩
  let N : SU2 := ⟨-(1 : SU2).1, neg_mem 1⟩
  have hN : N.1 = -1 := rfl
  let Z : SU2 := (X * Y)⁻¹ * N
  have tX : X.1.trace = 0 := by change (mk _ _).trace = 0; rw [trace_mk]; simp
  have tY : Y.1.trace = 1 := by
    change (mk _ _).trace = 1; rw [trace_mk]
    simp only [map_add, map_mul, map_div₀, map_one, map_ofNat, Complex.conj_ofReal, Complex.conj_I]; ring
  have tXY : (X * Y).1.trace = -t := by
    change (K * L t r).trace = -t
    have h2 : conj (2 : ℂ) = 2 := Complex.conj_ofNat 2
    simp [K, L, mk, trace_fin_two, h2]
    linear_combination (t : ℂ) * Complex.I_sq
  have tZ : Z.1.trace = t := by
    have : Z.1 = -((X * Y)⁻¹).1 := by change ((X * Y)⁻¹).1 * -1 = _; rw [mul_neg, mul_one]
    rw [this, trace_neg, trace_inv, tXY, neg_neg]
  have tc : (t : ℂ) ^ 2 = t + 1 := by exact_mod_cast ht
  have hXYZ : X * Y * Z = N := by simp only [Z]; group
  have hX : X ^ 2 = N := by
    apply Subtype.ext
    have := ch X
    rw [tX, zero_smul, zero_sub] at this
    rw [pow_two]; exact this
  have hY : Y ^ 3 = N := by
    apply Subtype.ext
    have h := ch Y
    rw [tY, one_smul] at h
    have : (Y ^ 3).1 = Y.1 * Y.1 * Y.1 := by rw [pow_succ, pow_two]; rfl
    rw [this, h, sub_mul, h, one_mul, hN]; abel
  have hZ : Z ^ 5 = N := by
    apply Subtype.ext
    have h := ch Z
    rw [tZ] at h
    have e : (Z ^ 5).1 = Z.1 * Z.1 * Z.1 * Z.1 * Z.1 := by simp only [pow_succ, pow_zero, one_mul]; rfl
    rw [e, hN]
    generalize Z.1 = W at h
    have e3 : W * W * W = (t : ℂ) • W - (t : ℂ) • (1 : M2) := by
      rw [h, sub_mul, smul_mul_assoc, h, one_mul]
      have : (t : ℂ) • ((t : ℂ) • W - 1) - W = ((t : ℂ) ^ 2 - 1) • W - (t : ℂ) • (1 : M2) := by module
      rw [this, tc]; module
    have e4 : W * W * W * W = W - (t : ℂ) • (1 : M2) := by
      rw [e3, sub_mul, smul_mul_assoc, h, smul_mul_assoc, one_mul]
      have : (t : ℂ) • ((t : ℂ) • W - 1) - (t : ℂ) • W = ((t : ℂ) ^ 2 - t) • W - (t : ℂ) • (1 : M2) := by module
      rw [this, tc]; module
    rw [e4, sub_mul, h, smul_mul_assoc, one_mul]; abel
  let f : Fin 3 → SU2 := ![X, Y, Z]
  have hf : ∀ s ∈ poincareRelations, FreeGroup.lift f s = 1 := by
    intro s hs
    simp only [poincareRelations, Set.mem_insert_iff, Set.mem_singleton_iff] at hs
    rcases hs with rfl | rfl | rfl <;>
      simp only [map_mul, map_inv, map_pow, FreeGroup.lift_apply_of, mul_inv_eq_one]
    · exact hX.trans hXYZ.symm
    · exact hY.trans hXYZ.symm
    · exact hZ.trans hXYZ.symm
  let ρ : PoincareGroup →* SU2 := PresentedGroup.toGroup hf
  have ρx : ρ gx = X := PresentedGroup.toGroup.of hf
  have ρy : ρ gy = Y := PresentedGroup.toGroup.of hf
  have ρz : ρ gz = Z := PresentedGroup.toGroup.of hf
  refine ⟨⟨ρ, ?_⟩, by change (ρ gz).1.trace = t; rw [ρz, tZ]⟩
  intro v hv
  by_contra hcon
  push Not at hcon
  obtain ⟨c, hc⟩ := hcon gx
  obtain ⟨d, hd⟩ := hcon gy
  rw [ρx] at hc
  rw [ρy] at hd
  have c0 := congrFun hc 0
  have c1 := congrFun hc 1
  have d0 := congrFun hd 0
  have d1 := congrFun hd 1
  simp [X, Y, K, L, mk, mulVec, dotProduct, Fin.sum_univ_two] at c0 c1 d0 d1
  have rc : (r : ℂ) ≠ 0 := by exact_mod_cast hr0
  have hI := Complex.I_ne_zero
  have zero : v 0 = 0 ∨ v 1 = 0 := by
    by_contra h
    push Not at h
    have h1 : Complex.I = c := by
      rcases c0 with h' | h'
      · exact h'
      · exact absurd h' h.1
    have h2 : -(Complex.I * v 1) = Complex.I * v 1 := by rw [c1, ← h1]
    have h3 : Complex.I * v 1 = 0 := by linear_combination (-1 / 2 : ℂ) * h2
    exact (mul_ne_zero hI h.2) h3
  apply hv
  rcases zero with h | h
  · rw [h] at d0
    have : v 1 = 0 := by simpa [rc] using d0
    funext i; fin_cases i
    · exact h
    · exact this
  · rw [h] at d1
    have : v 0 = 0 := by simpa [rc] using d1
    funext i; fin_cases i
    · exact this
    · exact h

/-! ### The count -/

lemma count : Nat.card (FloerGenerators PoincareGroup) = 2 := by
  let p : ℝ := (1 + Real.sqrt 5) / 2
  let q : ℝ := (1 - Real.sqrt 5) / 2
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h0 : 0 < Real.sqrt 5 := Real.sqrt_pos.2 (by norm_num)
  have h3 : Real.sqrt 5 < 3 := by nlinarith
  have hp : p ^ 2 = p + 1 := by simp only [p]; nlinarith
  have hq : q ^ 2 = q + 1 := by simp only [q]; nlinarith
  have hpq : p ≠ q := by simp only [p, q]; intro h; linarith
  obtain ⟨ρ, hρ⟩ := exist p hp (by simp only [p]; linarith)
  obtain ⟨σ, hσ⟩ := exist q hq (by simp only [q]; linarith)
  have inv : ∀ a b : {ρ : PoincareGroup →* SU2 // IsIrreducible ρ}, GaugeEquivalent a b →
      (a.1 gz).1.trace = (b.1 gz).1.trace := by
    rintro a b ⟨u, hu⟩
    rw [hu]
    change _ = (u.1 * (a.1 gz).1 * (u⁻¹).1).trace
    have uu : (u⁻¹).1 * u.1 = 1 := congrArg Subtype.val (inv_mul_cancel u)
    rw [trace_mul_comm, ← mul_assoc, uu, one_mul]
  let T : FloerGenerators PoincareGroup → ℂ := Quot.lift (fun a => (a.1 gz).1.trace) inv
  have ne : (Quot.mk _ ρ : FloerGenerators PoincareGroup) ≠ Quot.mk _ σ := by
    intro h
    have : (ρ.1 gz).1.trace = (σ.1 gz).1.trace := congrArg T h
    rw [hρ, hσ] at this
    exact hpq (by exact_mod_cast this)
  have all : ∀ c : FloerGenerators PoincareGroup, c = Quot.mk _ ρ ∨ c = Quot.mk _ σ := by
    intro c
    obtain ⟨a, rfl⟩ := Quot.exists_rep c
    obtain ⟨-, -, h, -⟩ := traces a.1 a.2
    have pq1 : (p : ℂ) + q = 1 := by simp only [p, q]; push_cast; ring
    have hpc : (p : ℂ) ^ 2 = p + 1 := by exact_mod_cast hp
    have : ((a.1 gz).1.trace - p) * ((a.1 gz).1.trace - q) = 0 := by
      linear_combination h - (a.1 gz).1.trace * pq1 - hpc + (p : ℂ) * pq1
    rcases mul_eq_zero.1 this with h | h
    · left; exact Quot.sound (unique _ _ (by rw [hρ]; exact sub_eq_zero.1 h))
    · right; exact Quot.sound (unique _ _ (by rw [hσ]; exact sub_eq_zero.1 h))
  rw [Nat.card_eq_two_iff]
  refine ⟨_, _, ne, ?_⟩
  refine Set.eq_univ_of_forall fun c => ?_
  rcases all c with h | h
  · exact Or.inl h
  · exact Or.inr h

lemma trivial_case (G : Type) [Group G] [Subsingleton G] : IsEmpty (FloerGenerators G) := by
  refine ⟨fun c => ?_⟩
  obtain ⟨ρ, -⟩ := Quot.exists_rep c
  obtain ⟨g, hg⟩ := ρ.2 ![1, 0] (by intro h; have := congrFun h 0; simp at this)
  apply hg 1
  rw [Subsingleton.elim g 1, map_one]
  simp

lemma no_function : ¬ ∃ F : (A : Type) → [CommGroup A] → ℕ,
        (∀ (A B : Type) [CommGroup A] [CommGroup B], Nonempty (A ≃* B) → F A = F B) ∧
        ∀ (G : Type) [Group G], F (Abelianization G) = Nat.card (FloerGenerators G) := by
  rintro ⟨F, h1, h2⟩
  have s1 := perfect
  have s2 : Subsingleton (Abelianization Unit) := by
    refine ⟨fun a b => ?_⟩
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective a
    obtain ⟨k, rfl⟩ := QuotientGroup.mk_surjective b
    rfl
  have e := h1 (Abelianization PoincareGroup) (Abelianization Unit)
    ⟨{ toFun := fun _ => 1, invFun := fun _ => 1, left_inv := fun _ => Subsingleton.elim _ _,
       right_inv := fun _ => Subsingleton.elim _ _, map_mul' := fun _ _ => Subsingleton.elim _ _ }⟩
  rw [h2, h2, count] at e
  have := trivial_case Unit
  rw [Nat.card_of_isEmpty] at e
  omega

end OMA.P_mo_342031

theorem OMA.solution : type_of% @OMA.S_mo_342031.main := by
  exact ⟨OMA.P_mo_342031.perfect, fun G => OMA.P_mo_342031.gauge_equiv G, OMA.P_mo_342031.count,
    fun G => OMA.P_mo_342031.trivial_case G, OMA.P_mo_342031.no_function⟩
