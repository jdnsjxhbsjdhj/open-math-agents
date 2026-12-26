import OMAStatements.S_mo_301573

/-!
# Fibrations between B^2 Z/2 and BSO(2), BO(2): proofs
-/

open OMA.S_mo_301573

namespace O278S

open MvPolynomial

noncomputable def e1 : Fin 2 →₀ ℕ := Finsupp.single 0 3
noncomputable def e2 : Fin 2 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 1

lemma e1_ne_e2 : e1 ≠ e2 := fun h => by
  have := congrArg (fun d : Fin 2 →₀ ℕ => d 0) h
  simp [e1, e2] at this

lemma cls_eq (a b : ZMod 2) : cls a b = monomial e1 a + monomial e2 b := by
  have hX : ∀ i : Fin 2, (X i : MvPolynomial (Fin 2) (ZMod 2)) = monomial (Finsupp.single i 1) 1 :=
    fun i => rfl
  rw [cls, C_mul_X_pow_eq_monomial, hX 0, hX 1, monomial_mul, C_mul_monomial, one_mul, mul_one]
  rfl

lemma weight2 (d : Fin 2 →₀ ℕ) : Finsupp.weight wO2 d = d 0 + 2 * d 1 := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
  simp [Fin.sum_univ_two, wO2]
  ring

lemma weight1 (d : Fin 1 →₀ ℕ) : Finsupp.weight wSO2 d = 2 * d 0 := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
  simp [wSO2]
  ring

lemma weight_three {d : Fin 2 →₀ ℕ} (h : Finsupp.weight wO2 d = 3) : d = e1 ∨ d = e2 := by
  rw [weight2] at h
  have h0 : d 0 = 3 ∧ d 1 = 0 ∨ d 0 = 1 ∧ d 1 = 1 := by omega
  rcases h0 with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · left
    ext i
    fin_cases i <;> simp [e1, h0, h1]
  · right
    ext i
    fin_cases i <;> simp [e2, h0, h1]

lemma coeff_cls1 (a b : ZMod 2) : coeff e1 (cls a b) = a := by
  rw [cls_eq, coeff_add, coeff_monomial, coeff_monomial, if_pos rfl,
    if_neg (fun h => e1_ne_e2 h.symm), add_zero]

lemma coeff_cls2 (a b : ZMod 2) : coeff e2 (cls a b) = b := by
  rw [cls_eq, coeff_add, coeff_monomial, coeff_monomial, if_pos rfl, if_neg e1_ne_e2, zero_add]

theorem partA :
    (∀ p : MvPolynomial (Fin 2) (ZMod 2),
        p.IsWeightedHomogeneous wO2 3 ↔ ∃ a b : ZMod 2, p = cls a b) ∧
      (∀ a b a' b' : ZMod 2, cls a b = cls a' b' → a = a' ∧ b = b') ∧
      (∀ p : MvPolynomial (Fin 1) (ZMod 2), p.IsWeightedHomogeneous wSO2 3 ↔ p = 0) := by
  refine ⟨fun p => ⟨fun hp => ?_, ?_⟩, fun a b a' b' h => ?_, fun p => ⟨fun hp => ?_, ?_⟩⟩
  · refine ⟨coeff e1 p, coeff e2 p, ?_⟩
    ext d
    rw [cls_eq, coeff_add, coeff_monomial, coeff_monomial]
    by_cases h1 : e1 = d
    · subst h1
      rw [if_pos rfl, if_neg (fun h => e1_ne_e2 h.symm), add_zero]
    by_cases h2 : e2 = d
    · subst h2
      rw [if_neg h1, if_pos rfl, zero_add]
    rw [if_neg h1, if_neg h2, add_zero]
    by_contra hne
    rcases weight_three (hp hne) with h | h
    · exact h1 h.symm
    · exact h2 h.symm
  · rintro ⟨a, b, rfl⟩ d hd
    rw [cls_eq, coeff_add, coeff_monomial, coeff_monomial] at hd
    by_cases h1 : e1 = d
    · subst h1
      rw [weight2]
      simp [e1]
    by_cases h2 : e2 = d
    · subst h2
      rw [weight2]
      simp [e2]
    rw [if_neg h1, if_neg h2, add_zero] at hd
    exact absurd rfl hd
  · exact ⟨by rw [← coeff_cls1 a b, h, coeff_cls1], by rw [← coeff_cls2 a b, h, coeff_cls2]⟩
  · ext d
    rw [coeff_zero]
    by_contra hne
    have := hp hne
    rw [weight1] at this
    omega
  · rintro rfl d hd
    exact absurd (coeff_zero d) hd

lemma z2 (t : ZMod 2) : t = 0 ∨ t = 1 := by
  revert t
  decide

lemma zmod2_cases (t : ZMod 2) (h : t ≠ 0) : t = 1 := by
  revert t
  decide

theorem partB (E : Type) [AddCommGroup E] (f : ℤ →+ E) (g : E →+ ZMod 2)
    (hf : Function.Injective f) (hg : Function.Surjective g)
    (hex : ∀ x, g x = 0 ↔ ∃ n, f n = x) :
    (∃ e : E ≃+ ℤ, (∀ n, e (f n) = 2 * n) ∧ ∀ x, g x = ((e x : ℤ) : ZMod 2)) ∨
      (∃ e : E ≃+ ℤ × ZMod 2, (∀ n, e (f n) = (n, 0)) ∧ ∀ x, g x = (e x).2) := by
  obtain ⟨x0, hx0⟩ := hg 1
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  have hgf : ∀ n, g (f n) = 0 := fun n => (hex _).2 ⟨n, rfl⟩
  have hfz : ∀ n, f n = 0 → n = 0 := fun n h => hf (by rw [h, map_zero])
  obtain ⟨a, ha⟩ := (hex (x0 + x0)).1 (by rw [map_add, hx0]; decide)
  obtain ⟨b, hb | hb⟩ := Int.even_or_odd' a
  · -- split case
    right
    set y := x0 - f b with hy
    have hyy : y + y = 0 := by
      have : f a - f b - f b = 0 := by
        rw [← map_sub, ← map_sub, hb, show 2 * b - b - b = 0 by ring, map_zero]
      rw [hy, ← this, ha]
      abel
    have hgy : g y = 1 := by rw [hy, map_sub, hx0, hgf, sub_zero]
    let ψ : ℤ × ZMod 2 →+ E := AddMonoidHom.mk' (fun p => f p.1 + (if p.2 = 0 then 0 else y))
      (by
        rintro ⟨n, ε⟩ ⟨m, δ⟩
        simp only [Prod.mk_add_mk, map_add]
        rcases z2 ε with rfl | rfl <;> rcases z2 δ with rfl | rfl <;>
          simp only [add_zero, zero_add, h11, h10, ↓reduceIte] <;>
          first
          | abel1
          | (rw [show f n + y + (f m + y) = f n + f m + (y + y) by abel1, hyy]; abel1))
    have hψ : ∀ p : ℤ × ZMod 2, ψ p = f p.1 + (if p.2 = 0 then 0 else y) := fun p => rfl
    have hgψ : ∀ p, g (ψ p) = p.2 := by
      rintro ⟨n, ε⟩
      rw [hψ, map_add, hgf, zero_add]
      rcases z2 ε with rfl | rfl
      · rw [if_pos rfl, map_zero]
      · rw [if_neg h10, hgy]
    have hinj : Function.Injective ψ := by
      rw [injective_iff_map_eq_zero]
      rintro ⟨n, ε⟩ h
      have hε : ε = 0 := by have := hgψ (n, ε); rw [h, map_zero] at this; exact this.symm
      subst hε
      rw [hψ, if_pos rfl, add_zero] at h
      rw [hfz n h]
      rfl
    have hsurj : Function.Surjective ψ := by
      intro x
      by_cases hgx : g x = 0
      · obtain ⟨m, hm⟩ := (hex x).1 hgx
        exact ⟨(m, 0), by rw [hψ, if_pos rfl, add_zero, hm]⟩
      · have h1 := zmod2_cases _ hgx
        obtain ⟨m, hm⟩ := (hex (x - y)).1 (by rw [map_sub, h1, hgy, sub_self])
        refine ⟨(m, 1), ?_⟩
        rw [hψ, if_neg h10, hm]
        abel
    let Φ := AddEquiv.ofBijective ψ ⟨hinj, hsurj⟩
    refine ⟨Φ.symm, fun n => ?_, fun x => ?_⟩
    · rw [AddEquiv.symm_apply_eq]
      show f n = ψ (n, 0)
      rw [hψ, if_pos rfl, add_zero]
    · obtain ⟨p, rfl⟩ := hsurj x
      have : Φ.symm (ψ p) = p := Φ.symm_apply_apply p
      rw [this, hgψ]
  · -- non split case: pi_2 E = Z
    left
    set y := x0 - f b with hy
    have h2y : y + y = f 1 := by
      have : f 1 = f a - f b - f b := by rw [← map_sub, ← map_sub, hb]; congr 1; ring
      rw [this, ha, hy]
      abel
    have hgy : g y = 1 := by rw [hy, map_sub, hx0, hgf, sub_zero]
    let φ : ℤ →+ E := zmultiplesHom E y
    have hφ : ∀ n, φ n = n • y := fun n => rfl
    have key : ∀ n, f n = φ n + φ n := by
      intro n
      rw [hφ, ← zsmul_add, h2y, ← map_zsmul, smul_eq_mul, mul_one]
    have hinj : Function.Injective φ := by
      rw [injective_iff_map_eq_zero]
      intro n h
      apply hfz
      rw [key, h, add_zero]
    have hsurj : Function.Surjective φ := by
      intro x
      by_cases hgx : g x = 0
      · obtain ⟨m, hm⟩ := (hex x).1 hgx
        exact ⟨m + m, by rw [map_add, ← key, hm]⟩
      · have h1 := zmod2_cases _ hgx
        obtain ⟨m, hm⟩ := (hex (x - y)).1 (by rw [map_sub, h1, hgy, sub_self])
        refine ⟨m + m + 1, ?_⟩
        rw [map_add, map_add, ← key, hm, hφ 1, one_zsmul]
        abel
    let Φ := AddEquiv.ofBijective φ ⟨hinj, hsurj⟩
    refine ⟨Φ.symm, fun n => ?_, fun x => ?_⟩
    · rw [AddEquiv.symm_apply_eq]
      show f n = φ (2 * n)
      rw [two_mul, map_add, key]
    · obtain ⟨n, rfl⟩ := hsurj x
      have : Φ.symm (φ n) = n := Φ.symm_apply_apply n
      rw [this, hφ, map_zsmul, hgy, zsmul_eq_mul, mul_one]

theorem partC : IsEmpty (ℤ ≃+ ℤ × ZMod 2) := by
  refine ⟨fun e => ?_⟩
  have h : e.symm ((0 : ℤ), (1 : ZMod 2)) + e.symm ((0 : ℤ), (1 : ZMod 2)) = 0 := by
    rw [← map_add]
    have : ((0 : ℤ), (1 : ZMod 2)) + ((0 : ℤ), (1 : ZMod 2)) = 0 := Prod.ext rfl (by decide)
    rw [this, map_zero]
  have hm : e.symm ((0 : ℤ), (1 : ZMod 2)) = 0 := by omega
  have h2 : ((0 : ℤ), (1 : ZMod 2)) = 0 := by
    rw [← e.apply_symm_apply ((0 : ℤ), (1 : ZMod 2)), hm, map_zero]
  have := congrArg Prod.snd h2
  exact absurd this (by decide)

end O278S

theorem OMA.solution : type_of% @OMA.S_mo_301573.main :=
  ⟨O278S.partA, fun E _ f g hf hg hex => O278S.partB E f g hf hg hex, O278S.partC⟩
