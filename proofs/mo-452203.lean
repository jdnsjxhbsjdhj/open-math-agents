import OMAStatements.S_mo_452203
import Mathlib

namespace OMA.P_mo_452203

open OMA.S_mo_452203

private lemma idealLinC_eq {k : Type*} [Field k] [CharZero k] (L : Fin 9 → k) :
    L ∈ idealLinC k ↔ L 0 = 0 ∧ L 1 = 0 ∧ L 2 = 0 ∧ L 3 = 0 := by
  have hsum : ∀ s t : k, (∑ i : Fin 9, L i * embedP3P8 (twistedCubic s t) i) =
      L 0 * s ^ 3 + L 1 * (s ^ 2 * t) + L 2 * (s * t ^ 2) + L 3 * t ^ 3 := by
    intro s t
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
        Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
        Fin.sum_univ_one]
    simp only [embedP3P8, twistedCubic, Fin.val_zero, Fin.val_succ,
      show (0 : ℕ) < 4 by norm_num, show (1 : ℕ) < 4 by norm_num,
      show (2 : ℕ) < 4 by norm_num, show (3 : ℕ) < 4 by norm_num,
      show ¬(4 < 4) by norm_num, show ¬(5 < 4) by norm_num,
      show ¬(6 < 4) by norm_num, show ¬(7 < 4) by norm_num,
      show ¬(8 < 4) by norm_num, ↓reduceDIte, mul_zero, add_zero]
    change L 0 * s ^ 3 + (L 1 * (s ^ 2 * t) + (L 2 * (s * t ^ 2) + L 3 * t ^ 3)) = _
    ring
  constructor
  · intro h
    have hpoly : ∀ t : k, L 0 + L 1 * t + L 2 * t ^ 2 + L 3 * t ^ 3 = 0 := fun t => by
      have ht := h 1 t; rw [hsum] at ht; linear_combination ht
    have h0 := hpoly 0
    have h1 := hpoly 1
    have hm1 := hpoly (-1)
    have h2 := hpoly 2
    have hL0 : L 0 = 0 := by linear_combination h0
    have hL2 : L 2 = 0 := by
      have : 2 * L 2 = 0 := by linear_combination h1 + hm1 - 2 * h0
      exact (mul_eq_zero.mp this).resolve_left (by norm_num)
    have hL3 : L 3 = 0 := by
      have : 6 * L 3 = 0 := by linear_combination h2 - 2 * h1 + h0 - 2 * hL2
      exact (mul_eq_zero.mp this).resolve_left (by norm_num)
    have hL1 : L 1 = 0 := by linear_combination h1 - hL0 - hL2 - hL3
    exact ⟨hL0, hL1, hL2, hL3⟩
  · rintro ⟨h0, h1, h2, h3⟩ s t
    rw [hsum, h0, h1, h2, h3]; ring

private lemma finrank_idealLinC {k : Type*} [Field k] [CharZero k] :
    Module.finrank k (idealLinC k) = 5 := by
  let e : idealLinC k ≃ₗ[k] (Fin 5 → k) :=
    { toFun := fun L j => L.1 ⟨j.1 + 4, by omega⟩
      invFun := fun g => ⟨fun i => if h : 4 ≤ i.1 then g ⟨i.1 - 4, by omega⟩ else 0, by
        rw [idealLinC_eq]
        refine ⟨?_, ?_, ?_, ?_⟩ <;> simp⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun ⟨L, hL⟩ => Subtype.ext (funext fun i => by
        rw [idealLinC_eq] at hL
        by_cases h : 4 ≤ i.1
        · simp only [h, ↓reduceDIte]
          congr 1; exact Fin.ext (by dsimp only; omega)
        · simp only [h, ↓reduceDIte]
          have hlt : i.1 < 4 := by omega
          interval_cases hv : i.1
          · have : i = 0 := Fin.ext hv; rw [this, hL.1]
          · have : i = 1 := Fin.ext hv; rw [this, hL.2.1]
          · have : i = 2 := Fin.ext hv; rw [this, hL.2.2.1]
          · have : i = 3 := Fin.ext hv; rw [this, hL.2.2.2])
      right_inv := fun g => funext fun j => by
        simp only [show 4 ≤ j.1 + 4 by omega, ↓reduceDIte]
        congr 1 }
  rw [e.finrank_eq, Module.finrank_pi, Fintype.card_fin]

private lemma twisted_cubic_locus {k : Type*} [Field k] (z : Fin 4 → k) (hz : z ≠ 0) :
    (z 0 * z 2 - z 1 ^ 2 = 0 ∧ z 0 * z 3 - z 1 * z 2 = 0 ∧ z 1 * z 3 - z 2 ^ 2 = 0) ↔
      ∃ s t c : k, (s ≠ 0 ∨ t ≠ 0) ∧ c ≠ 0 ∧ z = c • twistedCubic s t := by
  constructor
  · rintro ⟨q0, q1, q2⟩
    by_cases h0 : z 0 ≠ 0
    · refine ⟨1, z 1 / z 0, z 0, Or.inl one_ne_zero, h0, ?_⟩
      funext i; fin_cases i
      · simp [twistedCubic]
      · simp [twistedCubic]
        field_simp [h0]
      · simp [twistedCubic]
        field_simp [h0]; linear_combination q0
      · simp [twistedCubic]
        have hz2 : z 2 = z 1 ^ 2 / z 0 := by field_simp [h0]; linear_combination q0
        rw [hz2] at q1
        field_simp [h0] at q1 ⊢
        linear_combination q1
    · push Not at h0
      have h1 : z 1 = 0 := by
        rw [h0, zero_mul, zero_sub, neg_eq_zero] at q0; exact eq_zero_of_pow_eq_zero q0
      have h2 : z 2 = 0 := by
        rw [h1, zero_mul, zero_sub, neg_eq_zero] at q2; exact eq_zero_of_pow_eq_zero q2
      have h3 : z 3 ≠ 0 := by
        intro h3z; apply hz; funext i; fin_cases i <;> simp [h0, h1, h2, h3z]
      refine ⟨0, 1, z 3, Or.inr one_ne_zero, h3, ?_⟩
      funext i; fin_cases i <;> simp [twistedCubic, h0, h1, h2]
  · rintro ⟨s, t, c, _, _, rfl⟩
    simp only [Pi.smul_apply, smul_eq_mul, twistedCubic, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons]
    refine ⟨by ring, by ring, by ring⟩

end OMA.P_mo_452203

open OMA.P_mo_452203 OMA.S_mo_452203 in
theorem OMA.solution : type_of% @OMA.S_mo_452203.main := by
  intro k _ _
  refine ⟨?_, ?_, ⟨finrank_idealLinC, twisted_cubic_locus, ?_⟩, ?_⟩
  · intro L _ _ χ e₁ e₂ e₃ e₄ h11 h22 h33 h44 h21 h31 h32 h41 h42 h43
    have hL_eval : ∀ x : L,
        χ e₃ (kuProj χ e₁ e₂ e₃ e₄ x) = 0 ∧
        χ e₄ (kuProj χ e₁ e₂ e₃ e₄ x) = 0 ∧
        χ (kuProj χ e₁ e₂ e₃ e₄ x) e₁ = 0 ∧
        χ (kuProj χ e₁ e₂ e₃ e₄ x) e₂ = 0 := by
      intro x
      set y1 := leftMut χ e₄ x
      set y2 := leftMut χ e₃ y1
      set y3 := rightMut χ e₁ y2
      set y4 := rightMut χ e₂ y3
      have hy1_4 : χ e₄ y1 = 0 := by
        simp [y1, leftMut, map_sub, map_smul, h44]
      have hy2_3 : χ e₃ y2 = 0 := by
        simp [y2, leftMut, map_sub, map_smul, h33]
      have hy2_4 : χ e₄ y2 = 0 := by
        simp [y2, leftMut, map_sub, map_smul, hy1_4, h43]
      have hy3_1 : χ y3 e₁ = 0 := by
        simp [y3, rightMut, map_sub, map_smul, h11]
      have hy3_3 : χ e₃ y3 = 0 := by
        simp [y3, rightMut, map_sub, map_smul, hy2_3, h31]
      have hy3_4 : χ e₄ y3 = 0 := by
        simp [y3, rightMut, map_sub, map_smul, hy2_4, h41]
      have hy4_2 : χ y4 e₂ = 0 := by
        simp [y4, rightMut, map_sub, map_smul, h22]
      have hy4_1 : χ y4 e₁ = 0 := by
        simp [y4, rightMut, map_sub, map_smul, hy3_1, h21]
      have hy4_3 : χ e₃ y4 = 0 := by
        simp [y4, rightMut, map_sub, map_smul, hy3_3, h32]
      have hy4_4 : χ e₄ y4 = 0 := by
        simp [y4, rightMut, map_sub, map_smul, hy3_4, h42]
      exact ⟨hy4_3, hy4_4, hy4_1, hy4_2⟩
    have hfix : ∀ y : L, χ e₃ y = 0 → χ e₄ y = 0 → χ y e₁ = 0 → χ y e₂ = 0 →
        kuProj χ e₁ e₂ e₃ e₄ y = y := by
      intro y h3 h4 h1 h2
      simp [kuProj, leftMut, rightMut, h1, h2, h3, h4]
    refine ⟨hL_eval, hfix, ?_, ?_, ?_, ?_, ?_⟩
    · intro x
      obtain ⟨h3, h4, h1, h2⟩ := hL_eval x
      exact hfix _ h3 h4 h1 h2
    · simp [kuProj, leftMut, rightMut, h11, h31, h41]
    · simp [kuProj, leftMut, rightMut, h22, h21, h32, h42]
    · simp [kuProj, leftMut, rightMut, h33, h43]
    · simp [kuProj, leftMut, rightMut, h44]
  · intro L _ _ χ e f x hee _ hfe
    simp only [leftMut, LinearMap.coe_mk, AddHom.coe_mk, map_sub, map_smul,
      LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, hee, hfe,
      mul_one, smul_sub, sub_smul, zero_smul, sub_zero, mul_smul]
    module
  · intro a b c h
    have ha : a = 0 := by simpa using h ![0, 1, 0, 0]
    have hb : b = 0 := by simpa using h ![1, 0, 0, 1]
    have hc : c = 0 := by simpa using h ![0, 0, 1, 0]
    exact ⟨ha, hb, hc⟩
  · intro v w
    refine ⟨by simp [pfaff4, wedgeMat]; ring,
      by simp [pfaff4, wedgeMat]; ring,
      by simp [pfaff4, wedgeMat]; ring,
      by simp [pfaff4, wedgeMat]; ring,
      by simp [pfaff4, wedgeMat]; ring⟩
