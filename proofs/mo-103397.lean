import OMAStatements.S_mo_103397
import Mathlib

open CategoryTheory Limits Pretriangulated

namespace OMA_H_S
open OMA.S_mo_103397

noncomputable def w : Cross → Bool → R
  | .pos, b => wt true b
  | .neg, b => wt false b
  | .dbl, b => wt true b - wt false b

noncomputable def J {N : ℕ} (loops : (Fin N → Bool) → ℕ) (σ : Fin N → Cross) : R :=
  ∑ s : Fin N → Bool, (∏ i, w (σ i) (s i)) * δ ^ loops s

lemma J_split {N : ℕ} (loops : (Fin N → Bool) → ℕ) (σ : Fin N → Cross) (i : Fin N) (h : σ i = .dbl) :
    J loops (Function.update σ i .pos) = J loops (Function.update σ i .neg) + J loops σ := by
  unfold J
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← add_mul]
  congr 1
  have key : ∀ τ : Fin N → Cross, (∀ j, j ≠ i → τ j = σ j) →
      ∏ j, w (τ j) (s j) = w (τ i) (s i) * ∏ j ∈ Finset.univ.erase i, w (σ j) (s j) := by
    intro τ hτ
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    congr 1
    refine Finset.prod_congr rfl fun j hj => ?_
    rw [hτ j (Finset.ne_of_mem_erase hj)]
  rw [key _ (fun j hj => Function.update_of_ne hj _ _), key _ (fun j hj => Function.update_of_ne hj _ _),
    key σ (fun _ _ => rfl)]
  simp only [Function.update_self, h, w]
  ring

lemma chi_eq (C : Type) [Category C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] (χ : C → R)
    (hχ : ∀ T ∈ distTriang C, χ T.obj₂ = χ T.obj₁ + χ T.obj₃)
    {N : ℕ} (loops : (Fin N → Bool) → ℕ) (Q : Categorification C χ loops) :
    ∀ (n : ℕ) (σ : Fin N → Cross), (Finset.univ.filter fun i => σ i = .dbl).card = n →
      χ (Q.K σ) = J loops σ := by
  intro n
  induction n with
  | zero =>
    intro σ hσ
    have h0 : ∀ i, σ i ≠ .dbl := by
      intro i hi
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hσ
      exact hσ (Finset.mem_univ i) hi
    let sgn : Fin N → Bool := fun i => decide (σ i = .pos)
    have e : (fun i => Cross.ofSign (sgn i)) = σ := by
      funext i
      have := h0 i
      cases h : σ i <;> simp_all [sgn, Cross.ofSign]
    have := Q.euler sgn
    rw [e] at this
    rw [this]
    unfold jones J
    refine Finset.sum_congr rfl fun s _ => ?_
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    have := h0 i
    cases h : σ i <;> simp_all [sgn, w]
  | succ n ih =>
    intro σ hσ
    obtain ⟨i, hi⟩ : (Finset.univ.filter fun i => σ i = .dbl).Nonempty := by
      rw [← Finset.card_pos]; omega
    have hi' : σ i = .dbl := (Finset.mem_filter.1 hi).2
    have card : ∀ c : Cross, c ≠ .dbl →
        (Finset.univ.filter fun j => Function.update σ i c j = .dbl).card = n := by
      intro c hc
      have : (Finset.univ.filter fun j => Function.update σ i c j = .dbl)
          = (Finset.univ.filter fun j => σ j = .dbl).erase i := by
        ext j
        by_cases hj : j = i
        · subst hj; simp [hc]
        · simp [hj, Function.update_of_ne hj]
      rw [this, Finset.card_erase_of_mem hi, hσ]; omega
    obtain ⟨f, g, h, hT⟩ := Q.cone σ i hi'
    have h1 := hχ _ hT
    simp only [Triangle.mk_obj₁, Triangle.mk_obj₂, Triangle.mk_obj₃] at h1
    rw [ih _ (card .pos (by decide)), ih _ (card .neg (by decide)), J_split loops σ i hi'] at h1
    exact (add_left_cancel h1).symm

end OMA_H_S

theorem OMA.solution : type_of% @OMA.S_mo_103397.main := by
  intro C _ _ _ _ _ _ χ hχ
  open OMA.S_mo_103397 OMA_H_S in
  refine ⟨?_, ?_⟩
  · intro N loops Q σ
    rw [OMA_H_S.chi_eq C χ hχ loops Q _ σ rfl]
    unfold OMA_H_S.J
    refine Finset.dvd_sum fun s _ => Dvd.dvd.mul_right ?_ _
    rw [← Finset.prod_const, Finset.prod_filter]
    refine Finset.prod_dvd_prod_of_dvd _ _ fun i _ => ?_
    split_ifs with h
    · rw [h]
      cases s i
      · refine ⟨OMA.S_mo_103397.A (-2), ?_⟩
        simp only [OMA_H_S.w, OMA.S_mo_103397.wt, sub_mul, mul_sub, neg_mul, one_mul,
          ← LaurentPolynomial.T_add]
        norm_num
        ring
      · refine ⟨OMA.S_mo_103397.A (-4) * (OMA.S_mo_103397.A 4 + 1), ?_⟩
        have e : (OMA.S_mo_103397.A 4 - 1) * (OMA.S_mo_103397.A (-4) * (OMA.S_mo_103397.A 4 + 1))
            = OMA.S_mo_103397.A 4 - OMA.S_mo_103397.A (-4) := by
          have a : OMA.S_mo_103397.A 4 * OMA.S_mo_103397.A (-4) = 1 := by
            rw [← LaurentPolynomial.T_add]; simp
          linear_combination (OMA.S_mo_103397.A 4) * a + (0 : OMA.S_mo_103397.R) * a
        rw [e]
        simp only [OMA_H_S.w, OMA.S_mo_103397.wt, neg_mul, ← LaurentPolynomial.T_add]
        norm_num
        ring
    · exact one_dvd _
  · intro m
    have hcard : (Finset.univ.filter fun i => OMA.S_mo_103397.singularKnot m i = .dbl).card = m := by
      have : (Finset.univ.filter fun i => OMA.S_mo_103397.singularKnot m i = .dbl)
          = Finset.univ.filter fun i : Fin (2 * m + 1) => i.1 < m := by
        refine Finset.filter_congr fun i _ => ?_
        unfold OMA.S_mo_103397.singularKnot
        split_ifs <;> simp_all
      rw [this, Fin.card_filter_val_lt]; omega
    refine ⟨hcard, fun Q => ?_⟩
    have hne : χ (Q.K (OMA.S_mo_103397.singularKnot m)) ≠ 0 := by
      rw [OMA_H_S.chi_eq C χ hχ _ Q _ _ rfl]
      intro h0
      let φ : OMA.S_mo_103397.R →+* ℚ :=
        LaurentPolynomial.eval₂ (Int.castRingHom ℚ) (Units.mk0 2 two_ne_zero)
      have hA : ∀ n : ℤ, φ (OMA.S_mo_103397.A n) = (2 : ℚ) ^ n := by
        intro n
        simp [φ, LaurentPolynomial.eval₂_T]
      have split : OMA_H_S.J (OMA.S_mo_103397.braidLoops (2 * m + 1)) (OMA.S_mo_103397.singularKnot m)
          = (∏ i, (OMA_H_S.w (OMA.S_mo_103397.singularKnot m i) false
                + OMA_H_S.w (OMA.S_mo_103397.singularKnot m i) true * OMA.S_mo_103397.δ))
            + (OMA.S_mo_103397.δ ^ 2 - 1)
              * ∏ i, OMA_H_S.w (OMA.S_mo_103397.singularKnot m i) false := by
        have e1 : (∏ i, (OMA_H_S.w (OMA.S_mo_103397.singularKnot m i) false
                + OMA_H_S.w (OMA.S_mo_103397.singularKnot m i) true * OMA.S_mo_103397.δ))
            = ∑ s : Fin (2 * m + 1) → Bool,
              (∏ i, OMA_H_S.w (OMA.S_mo_103397.singularKnot m i) (s i))
                * OMA.S_mo_103397.δ ^ (Finset.univ.filter fun i => s i = true).card := by
          have : ∀ i, (OMA_H_S.w (OMA.S_mo_103397.singularKnot m i) false
                + OMA_H_S.w (OMA.S_mo_103397.singularKnot m i) true * OMA.S_mo_103397.δ)
              = ∑ b : Bool, OMA_H_S.w (OMA.S_mo_103397.singularKnot m i) b
                  * (if b = true then OMA.S_mo_103397.δ else 1) := by
            intro i; simp [add_comm]
          rw [Finset.prod_congr rfl fun i _ => this i, Fintype.prod_sum]
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [Finset.prod_mul_distrib, ← Finset.prod_filter, Finset.prod_const]
        rw [e1]
        unfold OMA_H_S.J
        have e2 : (OMA.S_mo_103397.δ ^ 2 - 1)
              * ∏ i, OMA_H_S.w (OMA.S_mo_103397.singularKnot m i) false
            = ∑ s : Fin (2 * m + 1) → Bool, if s = (fun _ => false) then
                (OMA.S_mo_103397.δ ^ 2 - 1)
                  * ∏ i, OMA_H_S.w (OMA.S_mo_103397.singularKnot m i) false else 0 := by
          rw [Finset.sum_ite_eq' Finset.univ]; simp
        rw [e2, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun s _ => ?_
        unfold OMA.S_mo_103397.braidLoops
        by_cases hs : s = fun _ => false
        · subst hs; simp; ring
        · have : ¬ ∀ i, s i = false := fun h => hs (funext h)
          rw [if_neg this, if_neg hs, add_zero]
      rw [split] at h0
      have h1 := congrArg φ h0
      rw [map_add, map_mul, map_prod, map_prod, map_zero] at h1
      have prodK : ∀ (a b : ℚ) (F : Fin (2 * m + 1) → ℚ),
          (∀ i : Fin (2 * m + 1), F i = if i.1 < m then a else b) → ∏ i, F i = a ^ m * b ^ (m + 1) := by
        intro a b F hF
        rw [Finset.prod_congr rfl fun i _ => hF i, Finset.prod_ite, Finset.prod_const,
          Finset.prod_const, Finset.filter_not, Finset.card_sdiff_of_subset (Finset.filter_subset _ _),
          Fin.card_filter_val_lt, Finset.card_univ, Fintype.card_fin]
        congr 2 <;> omega
      have hd : φ OMA.S_mo_103397.δ = -17/4 := by
        simp only [OMA.S_mo_103397.δ, map_sub, map_neg, hA]; norm_num
      rw [prodK (1/64 - 64) (1/64), prodK (4 - 1/4) (-1/4), map_sub, map_pow, hd, map_one] at h1
      · have h2 : ((-1 : ℚ)) ^ m * ((4095/4096) ^ m - 273 * (15/16) ^ m) / 64 = 0 := by
          rw [← h1]
          have x : ((1/64 - 64 : ℚ)) ^ m * (1/64) ^ (m+1) = (-1) ^ m * (4095/4096) ^ m / 64 := by
            rw [pow_succ, ← mul_assoc, ← mul_pow, ← mul_pow]; norm_num; ring
          have y : ((4 - 1/4 : ℚ)) ^ m * (-1/4) ^ (m+1) = (-1) ^ m * (15/16) ^ m * (-1/4) := by
            rw [pow_succ, ← mul_assoc, ← mul_pow, ← mul_pow]; norm_num
          rw [x, y]; ring
        have h3 : (4095/4096 : ℚ) ^ m = 273 * (15/16) ^ m := by
          have : ((-1 : ℚ)) ^ m ≠ 0 := pow_ne_zero _ (by norm_num)
          rw [div_eq_zero_iff] at h2
          rcases h2 with h2 | h2
          · exact sub_eq_zero.1 ((mul_eq_zero.1 h2).resolve_left this)
          · norm_num at h2
        have h4 : (273 : ℚ) ^ m = 273 * 256 ^ m := by
          have e : (4095/4096 : ℚ) = 273/256 * (15/16) := by norm_num
          rw [e, mul_pow] at h3
          have := mul_right_cancel₀ (pow_ne_zero m (by norm_num : (15/16 : ℚ) ≠ 0)) h3
          rw [div_pow, div_eq_iff (pow_ne_zero m (by norm_num : (256 : ℚ) ≠ 0))] at this
          exact this
        have h5 : 273 ^ m = 273 * 256 ^ m := by exact_mod_cast h4
        rcases Nat.eq_zero_or_pos m with hm | hm
        · subst hm; simp at h5
        · have a : Odd (273 ^ m) := Odd.pow (by decide)
          have b : Even (273 * 256 ^ m) := Even.mul_left (Nat.even_pow.2 ⟨by decide, by omega⟩) _
          rw [h5] at a
          exact (Nat.not_odd_iff_even.2 b) a
      · intro i
        unfold OMA.S_mo_103397.singularKnot
        split_ifs <;>
          simp only [OMA_H_S.w, OMA.S_mo_103397.wt, map_sub, map_neg, map_mul, hA] <;> norm_num
      · intro i
        unfold OMA.S_mo_103397.singularKnot
        split_ifs <;>
          simp only [OMA_H_S.w, OMA.S_mo_103397.wt, map_add, map_sub, map_neg, map_mul, hA, hd] <;> norm_num
    refine ⟨hne, fun hz => hne ?_⟩
    have hT : Triangle.mk (0 : Q.K (OMA.S_mo_103397.singularKnot m) ⟶ Q.K (OMA.S_mo_103397.singularKnot m))
        (0 : Q.K (OMA.S_mo_103397.singularKnot m) ⟶ Q.K (OMA.S_mo_103397.singularKnot m)) 0 ∈ distTriang C := by
      refine isomorphic_distinguished _ (contractible_distinguished (Q.K (OMA.S_mo_103397.singularKnot m))) _ ?_
      refine Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) (hz.iso (isZero_zero C)) ?_ ?_ ?_
      · exact hz.eq_of_src _ _
      · exact hz.eq_of_src _ _
      · exact hz.eq_of_src _ _
    have := hχ _ hT
    simp only [Triangle.mk_obj₁, Triangle.mk_obj₂, Triangle.mk_obj₃] at this
    exact left_eq_add.1 this
