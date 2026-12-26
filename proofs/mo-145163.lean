import OMAStatements.S_mo_145163
import Mathlib

namespace OMA_Helpers

lemma aux (a b c d a1 a2 a3 a4 b1 b2 b3 b4 : ℂ)
    (h1 : b * a3 = c * a2) (h2 : b * (a1 - a4) = a2 * (a - d)) (h3 : c * (a1 - a4) = a3 * (a - d))
    (k1 : b * b3 = c * b2) (k2 : b * (b1 - b4) = b2 * (a - d)) (k3 : c * (b1 - b4) = b3 * (a - d))
    (h : ¬ (b = 0 ∧ c = 0 ∧ a - d = 0)) :
    a2 * b3 = b2 * a3 ∧ a2 * (b1 - b4) = b2 * (a1 - a4) ∧ a3 * (b1 - b4) = b3 * (a1 - a4) := by
  by_cases hb : b = 0
  · by_cases hc : c = 0
    · have hd : a - d ≠ 0 := fun hd => h ⟨hb, hc, hd⟩
      refine ⟨?_, ?_, ?_⟩ <;> apply mul_left_cancel₀ hd <;> grind
    · refine ⟨?_, ?_, ?_⟩ <;> apply mul_left_cancel₀ hc <;> grind
  · refine ⟨?_, ?_, ?_⟩ <;> apply mul_left_cancel₀ hb <;> grind

lemma sq_one (C A B : Matrix (Fin 2) (Fin 2) ℂ) (hA : C * A = A * C) (hB : C * B = B * C)
    (hAB : A * B ≠ B * A) (hd : C.det = 1) : C * C = 1 := by
  by_cases h : C 0 1 = 0 ∧ C 1 0 = 0 ∧ C 0 0 - C 1 1 = 0
  · obtain ⟨h1, h2, h3⟩ := h
    rw [Matrix.det_fin_two] at hd
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, h1, h2] <;> grind
  · exfalso
    apply hAB
    have e := fun i j => congrFun (congrFun hA i) j
    have f := fun i j => congrFun (congrFun hB i) j
    simp only [Matrix.mul_apply, Fin.sum_univ_two] at e f
    obtain ⟨g1, g2, g3⟩ := aux (C 0 0) (C 0 1) (C 1 0) (C 1 1) (A 0 0) (A 0 1) (A 1 0) (A 1 1)
      (B 0 0) (B 0 1) (B 1 0) (B 1 1)
      (by linear_combination e 0 0) (by linear_combination -e 0 1) (by linear_combination e 1 0)
      (by linear_combination f 0 0) (by linear_combination -f 0 1) (by linear_combination f 1 0) h
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    · linear_combination g1
    · linear_combination -g2
    · linear_combination g3
    · linear_combination -g1

lemma comm (H : Subgroup (Matrix (Fin 2) (Fin 2) ℂ)ˣ) [Finite H] (p : ℕ) [Fact p.Prime]
    (hp : p ≠ 2) (hH : IsPGroup p H) (x y : H) : x * y = y * x := by
  by_cases hQ : Nontrivial (H ⧸ Subgroup.center H)
  · exfalso
    have hc := (hH.to_quotient (Subgroup.center H)).center_nontrivial
    obtain ⟨⟨q, hq⟩, hq1⟩ := exists_ne (1 : Subgroup.center (H ⧸ Subgroup.center H))
    obtain ⟨z, rfl⟩ := QuotientGroup.mk_surjective q
    have hz : z ∉ Subgroup.center H := fun hz =>
      hq1 (Subtype.ext ((QuotientGroup.eq_one_iff z).2 hz))
    rw [Subgroup.mem_center_iff] at hz
    push Not at hz
    obtain ⟨w, hw⟩ := hz
    have hcz : w * z * w⁻¹ * z⁻¹ ∈ Subgroup.center H := by
      rw [← QuotientGroup.eq_one_iff]
      have := Subgroup.mem_center_iff.1 hq (w : H ⧸ Subgroup.center H)
      change (w : H ⧸ Subgroup.center H) * (z : H ⧸ Subgroup.center H) *
        (w : H ⧸ Subgroup.center H)⁻¹ * (z : H ⧸ Subgroup.center H)⁻¹ = 1
      rw [this]
      group
    obtain ⟨c, hcd⟩ : ∃ c, c = w * z * w⁻¹ * z⁻¹ := ⟨_, rfl⟩
    rw [← hcd, Subgroup.mem_center_iff] at hcz
    have toM : ∀ a b : H, a = b → a.1.1 = b.1.1 := fun a b h => by rw [h]
    have key : c.1.1 * c.1.1 = 1 := by
      apply sq_one _ w.1.1 z.1.1
      · exact toM _ _ (hcz w).symm
      · exact toM _ _ (hcz z).symm
      · exact fun h => hw (Subtype.ext (Units.ext h))
      · have h1 : c * (z * w) = w * z := by rw [hcd]; group
        have h2 : c.1.1 * (z.1.1 * w.1.1) = w.1.1 * z.1.1 := toM _ _ h1
        have h3 := congrArg Matrix.det h2
        simp only [Matrix.det_mul] at h3
        have hz0 := ((Matrix.isUnit_iff_isUnit_det _).1 z.1.isUnit).ne_zero
        have hw0 := ((Matrix.isUnit_iff_isUnit_det _).1 w.1.isUnit).ne_zero
        apply mul_right_cancel₀ (mul_ne_zero hz0 hw0)
        linear_combination h3
    have hc2 : c ^ 2 = 1 := by
      rw [pow_two]
      exact Subtype.ext (Units.ext key)
    obtain ⟨k, hk⟩ := hH c
    have hco : Nat.Coprime (p ^ k) 2 :=
      Nat.Coprime.pow_left k ((Nat.coprime_primes Fact.out Nat.prime_two).2 hp)
    have hc1 : c = 1 := by
      rw [← orderOf_eq_one_iff]
      exact Nat.eq_one_of_dvd_coprimes hco (orderOf_dvd_of_pow_eq_one hk)
        (orderOf_dvd_of_pow_eq_one hc2)
    apply hw
    rw [hc1] at hcd
    have := mul_inv_eq_one.1 hcd.symm
    exact mul_inv_eq_iff_eq_mul.1 this
  · have hs := not_nontrivial_iff_subsingleton.1 hQ
    have hy : y ∈ Subgroup.center H :=
      (QuotientGroup.eq_one_iff y).1 (Subsingleton.elim _ _)
    exact Subgroup.mem_center_iff.1 hy x

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_145163.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro G _ P _ p _ hp hP rho x hx y hy
    let f : P →* (Matrix (Fin 2) (Fin 2) ℂ)ˣ := rho.toHomUnits.comp P.subtype
    have hf : IsPGroup p f.range := hP.of_surjective f.rangeRestrict f.rangeRestrict_surjective
    have : Finite f.range := Finite.of_surjective f.rangeRestrict f.rangeRestrict_surjective
    have h := OMA_Helpers.comm f.range p hp hf (f.rangeRestrict ⟨x, hx⟩) (f.rangeRestrict ⟨y, hy⟩)
    exact congrArg (fun u : f.range => ((u : (Matrix (Fin 2) (Fin 2) ℂ)ˣ) : Matrix (Fin 2) (Fin 2) ℂ)) h
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [OMA.S_mo_145163.qA, pow_succ, Matrix.mul_apply]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [OMA.S_mo_145163.qA, OMA.S_mo_145163.qB, pow_succ, Matrix.mul_apply]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [OMA.S_mo_145163.qA, OMA.S_mo_145163.qB, pow_succ, Matrix.mul_apply]
  · intro h
    have h1 := congrFun (congrFun h 0) 1
    simp [OMA.S_mo_145163.qA, OMA.S_mo_145163.qB, Matrix.mul_apply] at h1
    have := congrArg Complex.im h1
    norm_num at this
  · rintro v hv ⟨α, β, h1, h2⟩
    have a0 := congrFun h1 0
    have a1 := congrFun h1 1
    have b0 := congrFun h2 0
    have b1 := congrFun h2 1
    simp [OMA.S_mo_145163.qA, OMA.S_mo_145163.qB, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two] at a0 a1 b0 b1
    have hI := Complex.I_ne_zero
    have h01 : v 0 * v 1 = 0 := by
      have : (2 * Complex.I) * (v 0 * v 1) = 0 := by grind
      simpa using this
    apply hv
    ext i
    fin_cases i <;> simp <;> grind
