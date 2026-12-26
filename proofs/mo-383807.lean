import OMAStatements.S_mo_383807
import Mathlib

open Matrix OMA.S_mo_383807

namespace Aux383807

/-- evaluated determinant identity -/
lemma ev {R : Type} [CommRing R] {a b : R} (M : DetRep R a b) (x y z : R) :
    (x • M.A + y • M.B + z • M.C).det = M.c * (a * x ^ 2 + b * y ^ 2 - z ^ 2) := by
  have h := congrArg (MvPolynomial.eval ![x, y, z]) M.det_eq
  rw [RingHom.map_det] at h
  simp only [map_mul, map_sub, map_add, map_pow, MvPolynomial.eval_C, MvPolynomial.eval_X] at h
  simp only [cons_val_zero, cons_val_one, cons_val] at h
  rw [← h]
  congr 1
  ext i j
  simp

/-- constructor from anticommuting matrices -/
def mk' {R : Type} [CommRing R] (a b : R) (p r : R) (h : p ^ 2 - a * r ^ 2 = b) : DetRep R a b where
  A := !![0, a; 1, 0]
  B := !![p, -(a * r); r, -p]
  C := 1
  c := -1
  det_eq := by
    subst h
    simp [det_fin_two]
    ring

lemma isotropic {F : Type} [Field F] {a b : F} (M : DetRep F a b) :
    ∃ x y z : F, (x, y, z) ≠ (0, 0, 0) ∧ a * x ^ 2 + b * y ^ 2 = z ^ 2 := by
  -- the first row vanishes on a nonzero vector
  let T : (Fin 3 → F) →ₗ[F] (Fin 2 → F) := Matrix.toLin' !![M.A 0 0, M.B 0 0, M.C 0 0; M.A 0 1, M.B 0 1, M.C 0 1]
  have hT : LinearMap.ker T ≠ ⊥ := by
    apply LinearMap.ker_ne_bot_of_finrank_lt; simp
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hT
  have h0 : M.A 0 0 * v 0 + M.B 0 0 * v 1 + M.C 0 0 * v 2 = 0 := by
    have := congrFun (LinearMap.mem_ker.1 hv) 0
    simpa [T, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using this
  have h1 : M.A 0 1 * v 0 + M.B 0 1 * v 1 + M.C 0 1 * v 2 = 0 := by
    have := congrFun (LinearMap.mem_ker.1 hv) 1
    simpa [T, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using this
  refine ⟨v 0, v 1, v 2, ?_, ?_⟩
  · intro h
    simp only [Prod.mk.injEq] at h
    apply hv0; ext i; fin_cases i
    exacts [h.1, h.2.1, h.2.2]
  · have h := ev M (v 0) (v 1) (v 2)
    rw [det_fin_two] at h
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at h
    have e0 : v 0 * M.A 0 0 + v 1 * M.B 0 0 + v 2 * M.C 0 0 = 0 := by linear_combination h0
    have e1 : v 0 * M.A 0 1 + v 1 * M.B 0 1 + v 2 * M.C 0 1 = 0 := by linear_combination h1
    rw [e0, e1, zero_mul, zero_mul, sub_zero] at h
    have := (mul_eq_zero.1 h.symm).resolve_left M.c.ne_zero
    linear_combination this

lemma of_isotropic {F : Type} [Field F] {a b : F} (h2 : (2 : F) ≠ 0) (ha : a ≠ 0)
    (h : ∃ x y z : F, (x, y, z) ≠ (0, 0, 0) ∧ a * x ^ 2 + b * y ^ 2 = z ^ 2) : Nonempty (DetRep F a b) := by
  obtain ⟨x, y, z, h0, h⟩ := h
  by_cases hy : y = 0
  · subst hy
    have hx : x ≠ 0 := by
      rintro rfl
      apply h0
      have : z = 0 := by simpa using h.symm
      simp [this]
    -- a = (z/x)^2
    have hz : z ≠ 0 := by
      rintro rfl
      apply mul_ne_zero ha (pow_ne_zero 2 hx); linear_combination h
    refine ⟨mk' a b ((b + 1) / 2) ((b - 1) / 2 * (x / z)) ?_⟩
    field_simp
    have h' : a * x ^ 2 = z ^ 2 := by linear_combination h
    linear_combination (-(b - 1) ^ 2) * h'
  · refine ⟨mk' a b (z / y) (x / y) ?_⟩
    field_simp
    linear_combination -h

end Aux383807

open Matrix OMA.S_mo_383807

namespace Aux383807

/-- normal form over the complex numbers -/
lemma normal (a b : ℂ) (ha : a ≠ 0) (hb : b ≠ 0) (α β : ℂ) (hα : α ^ 2 = a) (hβ : β ^ 2 = b) (M : DetRep ℂ a b) :
    ∃ P Q : (Matrix (Fin 2) (Fin 2) ℂ)ˣ, P.1 * M.A * Q.1 = !![α, 0; 0, -α] ∧ P.1 * M.B * Q.1 = !![0, β; β, 0] ∧ P.1 * M.C * Q.1 = 1 := by
  have hα0 : α ≠ 0 := by rintro rfl; simp at hα; exact ha hα.symm
  have hβ0 : β ≠ 0 := by rintro rfl; simp at hβ; exact hb hβ.symm
  have hC : M.C.det = -M.c := by have := ev M 0 0 1; simpa using this
  have hCu : IsUnit M.C.det := by rw [hC]; exact M.c.isUnit.neg
  -- X = C⁻¹ A, Y = C⁻¹ B
  set X := M.C⁻¹ * M.A with hX
  set Y := M.C⁻¹ * M.B with hY
  have hCX : M.C * X = M.A := by rw [hX, ← mul_assoc, Matrix.mul_nonsing_inv _ hCu, one_mul]
  have hCY : M.C * Y = M.B := by rw [hY, ← mul_assoc, Matrix.mul_nonsing_inv _ hCu, one_mul]
  have hc : (M.c : ℂ) ≠ 0 := M.c.ne_zero
  have hdet : ∀ x y z : ℂ, (x • X + y • Y + z • (1 : Matrix (Fin 2) (Fin 2) ℂ)).det = z ^ 2 - a * x ^ 2 - b * y ^ 2 := by
    intro x y z
    have h := ev M x y z
    rw [← hCX, ← hCY] at h
    have e : x • (M.C * X) + y • (M.C * Y) + z • M.C = M.C * (x • X + y • Y + z • 1) := by
      simp [mul_add]
    rw [e, det_mul, hC] at h
    apply mul_left_cancel₀ (neg_ne_zero.2 hc)
    rw [h]; ring
  have d1 := hdet 1 0 0
  have d2 := hdet 0 1 0
  have d3 := hdet 1 0 1
  have d4 := hdet 0 1 1
  have d5 := hdet 1 1 0
  simp only [det_fin_two, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, one_apply_eq, ne_eq, Fin.isValue, zero_ne_one, one_ne_zero,
    not_false_eq_true, one_apply_ne] at d1 d2 d3 d4 d5
  have tX : X 1 1 = -X 0 0 := by linear_combination d3 - d1
  have tY : Y 1 1 = -Y 0 0 := by linear_combination d4 - d2
  rw [tX] at d1 d5
  rw [tY] at d2 d5
  have x2 : X 0 0 ^ 2 + X 0 1 * X 1 0 = α ^ 2 := by rw [hα]; linear_combination -d1
  have y2 : Y 0 0 ^ 2 + Y 0 1 * Y 1 0 = β ^ 2 := by rw [hβ]; linear_combination -d2
  have xy : 2 * X 0 0 * Y 0 0 + X 0 1 * Y 1 0 + X 1 0 * Y 0 1 = 0 := by linear_combination d1 + d2 - d5
  -- eigenvector of X for α
  obtain ⟨u, hu0, hu⟩ : ∃ u : Fin 2 → ℂ, u ≠ 0 ∧ X *ᵥ u = α • u := by
    have : (X - α • 1).det = 0 := by
      rw [det_fin_two]
      simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, one_apply_eq, ne_eq, Fin.isValue, zero_ne_one, one_ne_zero,
        not_false_eq_true, one_apply_ne]
      rw [tX]; linear_combination -x2
    obtain ⟨u, hu0, hu⟩ := Matrix.exists_mulVec_eq_zero_iff.2 this
    refine ⟨u, hu0, ?_⟩
    rw [sub_mulVec, smul_mulVec, one_mulVec] at hu
    exact sub_eq_zero.1 hu
  have u0 := congrFun hu 0
  have u1 := congrFun hu 1
  simp only [mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul, tX] at u0 u1
  -- second basis vector w = β⁻¹ Y u
  let w0 := β⁻¹ * (Y 0 0 * u 0 + Y 0 1 * u 1)
  let w1 := β⁻¹ * (Y 1 0 * u 0 - Y 0 0 * u 1)
  have hw0 : β * w0 = Y 0 0 * u 0 + Y 0 1 * u 1 := by simp only [w0]; field_simp
  have hw1 : β * w1 = Y 1 0 * u 0 - Y 0 0 * u 1 := by simp only [w1]; field_simp
  have xw0 : X 0 0 * w0 + X 0 1 * w1 = -α * w0 := by
    apply mul_left_cancel₀ hβ0
    linear_combination (X 0 0 + α) * hw0 + X 0 1 * hw1 + u 0 * xy - (Y 0 0) * u0 - (Y 0 1) * u1
  have xw1 : X 1 0 * w0 - X 0 0 * w1 = -α * w1 := by
    apply mul_left_cancel₀ hβ0
    linear_combination X 1 0 * hw0 + (-X 0 0 + α) * hw1 + u 1 * xy - (Y 1 0) * u0 + (Y 0 0) * u1
  have yw0 : Y 0 0 * w0 + Y 0 1 * w1 = β * u 0 := by
    apply mul_left_cancel₀ hβ0
    linear_combination Y 0 0 * hw0 + Y 0 1 * hw1 + u 0 * y2
  have yw1 : Y 1 0 * w0 - Y 0 0 * w1 = β * u 1 := by
    apply mul_left_cancel₀ hβ0
    linear_combination Y 1 0 * hw0 - Y 0 0 * hw1 + u 1 * y2
  have hD : u 0 * w1 - w0 * u 1 ≠ 0 := by
    intro hD
    have e0 : w0 * u 0 = 0 := by
      have : (2 * α) * (w0 * u 0) = 0 := by linear_combination u 0 * xw0 - w0 * u0 - X 0 1 * hD
      exact (mul_eq_zero.1 this).resolve_left (mul_ne_zero two_ne_zero hα0)
    have e1 : w1 * u 1 = 0 := by
      have : (2 * α) * (w1 * u 1) = 0 := by linear_combination u 1 * xw1 - w1 * u1 + X 1 0 * hD
      exact (mul_eq_zero.1 this).resolve_left (mul_ne_zero two_ne_zero hα0)
    have hw : w0 = 0 ∧ w1 = 0 := by
      by_cases h0 : u 0 = 0
      · have h1 : u 1 ≠ 0 := fun h1 => hu0 (by ext i; fin_cases i <;> assumption)
        have : w1 = 0 := (mul_eq_zero.1 e1).resolve_right h1
        rw [this, mul_zero, zero_sub, neg_eq_zero] at hD
        exact ⟨(mul_eq_zero.1 hD).resolve_right h1, this⟩
      · have : w0 = 0 := (mul_eq_zero.1 e0).resolve_right h0
        rw [this, zero_mul, sub_zero] at hD
        exact ⟨this, (mul_eq_zero.1 hD).resolve_left h0⟩
    rw [hw.1, hw.2, mul_zero, mul_zero, add_zero] at yw0
    rw [hw.1, hw.2, mul_zero, mul_zero, sub_zero] at yw1
    apply hu0
    ext i; fin_cases i
    · exact (mul_eq_zero.1 yw0.symm).resolve_left hβ0
    · exact (mul_eq_zero.1 yw1.symm).resolve_left hβ0
  let Q : Matrix (Fin 2) (Fin 2) ℂ := !![u 0, w0; u 1, w1]
  have hQ : IsUnit Q.det := by rw [isUnit_iff_ne_zero, det_fin_two]; simpa [Q] using hD
  have hQX : X * Q = Q * !![α, 0; 0, -α] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Q, Matrix.mul_apply, Fin.sum_univ_two, tX]
    · linear_combination u0
    · linear_combination xw0
    · linear_combination u1
    · linear_combination xw1
  have hQY : Y * Q = Q * !![0, β; β, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Q, Matrix.mul_apply, Fin.sum_univ_two, tY]
    · linear_combination -hw0
    · linear_combination yw0
    · linear_combination -hw1
    · linear_combination yw1
  refine ⟨((Matrix.isUnit_iff_isUnit_det _).2 hQ).unit⁻¹ * ((Matrix.isUnit_iff_isUnit_det _).2 hCu).unit⁻¹, ((Matrix.isUnit_iff_isUnit_det _).2 hQ).unit, ?_, ?_, ?_⟩
  · rw [Units.val_mul, ← hCX]
    simp only [IsUnit.unit_spec, mul_assoc, Units.inv_mul_eq_iff_eq_mul]
    rw [hQX]
  · rw [Units.val_mul, ← hCY]
    simp only [IsUnit.unit_spec, mul_assoc, Units.inv_mul_eq_iff_eq_mul]
    rw [hQY]
  · rw [Units.val_mul]
    simp only [IsUnit.unit_spec, mul_assoc, Units.inv_mul_eq_iff_eq_mul, mul_one]

lemma uniq (a b : ℂ) (ha : a ≠ 0) (hb : b ≠ 0) (M N : DetRep ℂ a b) : Equivalent M N := by
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_pow_nat_eq a (n := 2) two_pos
  obtain ⟨β, hβ⟩ := IsAlgClosed.exists_pow_nat_eq b (n := 2) two_pos
  obtain ⟨P, Q, h1, h2, h3⟩ := normal a b ha hb α β hα hβ M
  obtain ⟨P', Q', h1', h2', h3'⟩ := normal a b ha hb α β hα hβ N
  have key : ∀ U V : Matrix (Fin 2) (Fin 2) ℂ, P.1 * U * Q.1 = P'.1 * V * Q'.1 → V = (P'⁻¹ * P).1 * U * (Q * Q'⁻¹).1 := by
    intro U V h
    have : V = P'⁻¹.1 * (P'.1 * V * Q'.1) * Q'⁻¹.1 := by
      simp [mul_assoc]
    rw [this, ← h]
    simp [mul_assoc]
  exact ⟨P'⁻¹ * P, Q * Q'⁻¹, key _ _ (h1.trans h1'.symm), key _ _ (h2.trans h2'.symm), key _ _ (h3.trans h3'.symm)⟩

end Aux383807

open Matrix OMA.S_mo_383807

namespace Aux383807

/-- eigenbasis of the quasi-universal family -/
noncomputable def Q4 (α β : ℂ) : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ :=
  fromBlocks !![-α, 0; 1, 0] !![0, β * α; 0, β] !![0, α / β; 0, 1 / β] !![-α, 0; 1, 0]

noncomputable def R4 (α β : ℂ) : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ :=
  fromBlocks !![-1 / (2 * α), 1 / 2; 0, 0] !![0, 0; β / (2 * α), β / 2] !![0, 0; 1 / (2 * α * β), 1 / (2 * β)] !![-1 / (2 * α), 1 / 2; 0, 0]

lemma QR (α β : ℂ) (hα : α ≠ 0) (hβ : β ≠ 0) : Q4 α β * R4 α β = 1 := by
  rw [Q4, R4, fromBlocks_multiply, ← fromBlocks_one, fromBlocks_inj]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp <;> field_simp <;> norm_num

noncomputable def U4 (α β : ℂ) (hα : α ≠ 0) (hβ : β ≠ 0) : (Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ)ˣ :=
  ⟨Q4 α β, R4 α β, QR α β hα hβ, mul_eq_one_comm.1 (QR α β hα hβ)⟩

def dbl (P : (Matrix (Fin 2) (Fin 2) ℂ)ˣ) : (Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ)ˣ :=
  ⟨fromBlocks P.1 0 0 P.1, fromBlocks P⁻¹.1 0 0 P⁻¹.1, by simp [fromBlocks_multiply], by simp [fromBlocks_multiply]⟩

lemma four (a b α β x y z : ℂ) (hα : α ^ 2 = a) (hβ : β ^ 2 = b) (hα0 : α ≠ 0) (hβ0 : β ≠ 0) :
    (x • A4 a + y • B4 b - z • 1).submatrix finSumFinEquiv finSumFinEquiv * Q4 α β =
      -(Q4 α β * fromBlocks (x • !![α, 0; 0, -α] + y • !![0, β; β, 0] + z • 1) 0 0 (x • !![α, 0; 0, -α] + y • !![0, β; β, 0] + z • 1)) := by
  subst hα hβ
  have eA : (x • A4 (α ^ 2) + y • B4 (β ^ 2) - z • 1).submatrix finSumFinEquiv finSumFinEquiv =
      fromBlocks !![-z, x * α ^ 2; x, -z] !![y * β ^ 2, 0; 0, -(y * β ^ 2)] !![y, 0; 0, -y] !![-z, x * α ^ 2; x, -z] := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
      simp [A4, B4, finSumFinEquiv, Matrix.one_apply, Fin.ext_iff]
  have eN : x • !![α, 0; 0, -α] + y • !![0, β; β, 0] + z • 1 = !![x * α + z, y * β; y * β, -(x * α) + z] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  rw [eA, eN, Q4, fromBlocks_multiply, fromBlocks_multiply, fromBlocks_neg, fromBlocks_inj]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp <;> field_simp <;> ring

lemma quasi (a b : ℂ) (ha : a ≠ 0) (hb : b ≠ 0) (M : DetRep ℂ a b) : ∃ P Q : (Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ)ˣ,
      ∀ x y z : ℂ, (x • A4 a + y • B4 b - z • 1).submatrix finSumFinEquiv finSumFinEquiv =
        P.1 * fromBlocks (x • M.A + y • M.B + z • M.C) 0 0 (x • M.A + y • M.B + z • M.C) * Q.1 := by
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_pow_nat_eq a (n := 2) two_pos
  obtain ⟨β, hβ⟩ := IsAlgClosed.exists_pow_nat_eq b (n := 2) two_pos
  have hα0 : α ≠ 0 := by rintro rfl; simp at hα; exact ha hα.symm
  have hβ0 : β ≠ 0 := by rintro rfl; simp at hβ; exact hb hβ.symm
  obtain ⟨P, Q, h1, h2, h3⟩ := normal a b ha hb α β hα hβ M
  refine ⟨-(U4 α β hα0 hβ0 * dbl P), dbl Q * (U4 α β hα0 hβ0)⁻¹, fun x y z => ?_⟩
  have h := four a b α β x y z hα hβ hα0 hβ0
  rw [Units.val_mul, ← mul_assoc, Units.eq_mul_inv_iff_mul_eq]
  show _ * Q4 α β = _
  rw [h, ← h1, ← h2, ← h3]
  have e : ∀ W : Matrix (Fin 2) (Fin 2) ℂ, (dbl P).1 * fromBlocks W 0 0 W * (dbl Q).1 = fromBlocks (P.1 * W * Q.1) 0 0 (P.1 * W * Q.1) := by
    intro W; simp [dbl, fromBlocks_multiply]
  rw [Units.val_neg, Units.val_mul, neg_mul, neg_mul, mul_assoc (U4 α β hα0 hβ0).1, mul_assoc (U4 α β hα0 hβ0).1, e]
  congr 3 <;> simp [mul_add, add_mul]

end Aux383807

open Matrix OMA.S_mo_383807

namespace Aux383807

lemma nsqX (u w : RatFunc ℂ) (huw : (RatFunc.X : RatFunc ℂ) * u ^ 2 = w ^ 2) : u = 0 := by
  by_contra hu
  have hw : w ≠ 0 := by
    rintro rfl
    simp [hu, RatFunc.X_ne_zero] at huw
  have := congrArg RatFunc.intDegree huw
  rw [RatFunc.intDegree_mul RatFunc.X_ne_zero (pow_ne_zero 2 hu), pow_two, pow_two, RatFunc.intDegree_mul hu hu,
    RatFunc.intDegree_mul hw hw, RatFunc.intDegree_X] at this
  omega

open Classical in
/-- s is not a square in k and t has odd degree in k(t) -/
lemma generic {k₀ : Type} [Field k₀] (s : k₀) (nsq : ∀ u w : k₀, s * u ^ 2 = w ^ 2 → u = 0)
    (x y z : RatFunc k₀) (h : RatFunc.C s * x ^ 2 + RatFunc.X * y ^ 2 = z ^ 2) :
    (x, y, z) = (0, 0, 0) := by
  -- polynomial version
  have poly : ∀ f g k : Polynomial (k₀), Polynomial.C s * f ^ 2 + Polynomial.X * g ^ 2 = k ^ 2 → f = 0 ∧ g = 0 := by
    intro f g k e
    by_contra hne
    -- N = max of degrees of f and k
    have key : ∀ N : ℕ, f.natDegree ≤ N → k.natDegree ≤ N → f.coeff N = 0 ∧ k.coeff N = 0 := by
      intro N hf hk
      have hXg : (Polynomial.X * g ^ 2).coeff (N + N) = 0 := by
        by_contra hc
        have hg0 : g ≠ 0 := by rintro rfl; simp at hc
        have hdeg : (Polynomial.X * g ^ 2).natDegree = 2 * g.natDegree + 1 := by
          rw [Polynomial.natDegree_X_mul (pow_ne_zero 2 hg0), Polynomial.natDegree_pow]
        have h1 : (Polynomial.X * g ^ 2).natDegree ≤ 2 * N := by
          have : Polynomial.X * g ^ 2 = k ^ 2 - Polynomial.C s * f ^ 2 := by linear_combination e
          rw [this]
          refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
          · rw [Polynomial.natDegree_pow]; omega
          · refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
            rw [Polynomial.natDegree_pow]; omega
        have h2 := Polynomial.le_natDegree_of_ne_zero hc
        omega
      have := congrArg (fun q => Polynomial.coeff q (N + N)) e
      simp only [Polynomial.coeff_add, hXg, add_zero, Polynomial.coeff_C_mul] at this
      simp only [pow_two,
        Polynomial.coeff_mul_add_eq_of_natDegree_le hf hf, Polynomial.coeff_mul_add_eq_of_natDegree_le hk hk] at this
      have hf0 := nsq (f.coeff N) (k.coeff N) (by rw [pow_two, pow_two]; exact this)
      rw [hf0] at this
      refine ⟨hf0, ?_⟩
      simpa using this.symm
    have fk : f = 0 ∧ k = 0 := by
      have h1 := key (max f.natDegree k.natDegree) (le_max_left _ _) (le_max_right _ _)
      rcases le_total f.natDegree k.natDegree with hle | hle
      · rw [max_eq_right hle] at h1
        have hk0 : k = 0 := Polynomial.leadingCoeff_eq_zero.1 h1.2
        subst hk0
        have : f.natDegree = 0 := by simpa using hle
        refine ⟨?_, rfl⟩
        rw [Polynomial.eq_C_of_natDegree_eq_zero this]
        simpa using h1.1
      · rw [max_eq_left hle] at h1
        have hf0 : f = 0 := Polynomial.leadingCoeff_eq_zero.1 h1.1
        subst hf0
        have : k.natDegree = 0 := by simpa using hle
        refine ⟨rfl, ?_⟩
        rw [Polynomial.eq_C_of_natDegree_eq_zero this]
        simpa using h1.2
    rw [fk.1, fk.2] at e
    apply hne
    refine ⟨fk.1, ?_⟩
    simpa [Polynomial.X_ne_zero] using e
  -- clear denominators
  obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples_of_finset (nonZeroDivisors (Polynomial (k₀))) ({x, y, z} : Finset (RatFunc k₀))
  obtain ⟨f, hf⟩ := hd x (by simp)
  obtain ⟨g, hg⟩ := hd y (by simp)
  obtain ⟨k, hk⟩ := hd z (by simp)
  have hd0 : algebraMap (Polynomial (k₀)) (RatFunc k₀) d ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 (nonZeroDivisors.ne_zero d.2)
  rw [Algebra.smul_def] at hf hg hk
  have e : Polynomial.C s * f ^ 2 + Polynomial.X * g ^ 2 = k ^ 2 := by
    apply IsFractionRing.injective (Polynomial (k₀)) (RatFunc k₀)
    rw [map_add, map_mul, map_mul, map_pow, map_pow, map_pow, hf, hg, hk, RatFunc.algebraMap_C, RatFunc.algebraMap_X]
    linear_combination (algebraMap (Polynomial (k₀)) (RatFunc k₀) d) ^ 2 * h
  obtain ⟨hf0, hg0⟩ := poly f g k e
  have hx : x = 0 := by
    rw [hf0, map_zero] at hf
    exact (mul_eq_zero.1 hf.symm).resolve_left hd0
  have hy : y = 0 := by
    rw [hg0, map_zero] at hg
    exact (mul_eq_zero.1 hg.symm).resolve_left hd0
  subst hx hy
  have : z = 0 := by simpa using h.symm
  simp [this]

end Aux383807

theorem OMA.solution : type_of% @OMA.S_mo_383807.main := by
  refine ⟨fun a b ha hb => ⟨?_, Aux383807.uniq a b ha hb⟩, ⟨fun M => ?_⟩, ?_, fun a b ha hb M => Aux383807.quasi a b ha hb M, ?_⟩
  · obtain ⟨α, hα⟩ := IsAlgClosed.exists_pow_nat_eq a (n := 2) two_pos
    exact Aux383807.of_isotropic two_ne_zero ha ⟨1, 0, α, by simp, by rw [hα]; ring⟩
  · obtain ⟨x, y, z, h0, h⟩ := @Aux383807.isotropic (RatFunc (RatFunc ℂ)) _ (RatFunc.C RatFunc.X) RatFunc.X M
    exact h0 (Aux383807.generic RatFunc.X Aux383807.nsqX x y z h)
  · intro R _ a b x y z
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A4, B4, Matrix.mul_apply, Fin.sum_univ_four] <;> ring
  · intro F _ a b h2 ha hb
    exact ⟨fun ⟨M⟩ => Aux383807.isotropic M, Aux383807.of_isotropic h2 ha⟩
