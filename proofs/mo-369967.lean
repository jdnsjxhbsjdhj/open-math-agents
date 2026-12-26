import OMAStatements.S_mo_369967
import Mathlib

open Polynomial OMA.S_mo_369967

namespace Aux369967

noncomputable local instance : DecidableEq ℂ := Classical.decEq ℂ

theorem cross {h : RatFunc ℂ} {p q : ℂ[X]} (hq : q ≠ 0) (hh : h = algebraMap ℂ[X] (RatFunc ℂ) p / algebraMap ℂ[X] (RatFunc ℂ) q) :
    h.num * q = p * h.denom := by
  have hq' : algebraMap ℂ[X] (RatFunc ℂ) q ≠ 0 := by simpa using hq
  have hd' : algebraMap ℂ[X] (RatFunc ℂ) h.denom ≠ 0 := by simpa using h.denom_ne_zero
  apply IsFractionRing.injective ℂ[X] (RatFunc ℂ)
  rw [map_mul, map_mul]
  have := h.num_div_denom.trans hh
  rw [div_eq_div_iff hd' hq'] at this
  exact this

theorem ordAt_div {h : RatFunc ℂ} {p q : ℂ[X]} (hp : p ≠ 0) (hq : q ≠ 0)
    (hh : h = algebraMap ℂ[X] (RatFunc ℂ) p / algebraMap ℂ[X] (RatFunc ℂ) q) (c : ℂ) :
    ordAt c h = (p.rootMultiplicity c : ℤ) - q.rootMultiplicity c := by
  have h1 := cross hq hh
  have hn : h.num ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at h1
    exact mul_ne_zero hp h.denom_ne_zero h1.symm
  have h2 := congrArg (rootMultiplicity c) h1
  rw [rootMultiplicity_mul (mul_ne_zero hn hq), rootMultiplicity_mul (mul_ne_zero hp h.denom_ne_zero)] at h2
  unfold ordAt
  omega

theorem ordInfty_div {h : RatFunc ℂ} {p q : ℂ[X]} (hp : p ≠ 0) (hq : q ≠ 0)
    (hh : h = algebraMap ℂ[X] (RatFunc ℂ) p / algebraMap ℂ[X] (RatFunc ℂ) q) :
    ordInfty h = (q.natDegree : ℤ) - p.natDegree := by
  have h1 := cross hq hh
  have hn : h.num ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at h1
    exact mul_ne_zero hp h.denom_ne_zero h1.symm
  have h2 := congrArg natDegree h1
  rw [natDegree_mul hn hq, natDegree_mul hp h.denom_ne_zero] at h2
  unfold ordInfty
  omega

theorem ordAt_mul {x y : RatFunc ℂ} (hx : x ≠ 0) (hy : y ≠ 0) (c : ℂ) : ordAt c (x * y) = ordAt c x + ordAt c y := by
  rw [ordAt_div (p := x.num * y.num) (q := x.denom * y.denom)
    (mul_ne_zero (by simpa using hx) (by simpa using hy)) (mul_ne_zero x.denom_ne_zero y.denom_ne_zero) ?_ c]
  · rw [rootMultiplicity_mul (mul_ne_zero (by simpa using hx) (by simpa using hy)),
      rootMultiplicity_mul (mul_ne_zero x.denom_ne_zero y.denom_ne_zero)]
    unfold ordAt
    push_cast
    ring
  · rw [map_mul, map_mul, mul_div_mul_comm, x.num_div_denom, y.num_div_denom]

/-- at a root of the denominator the order is minus the multiplicity -/
theorem ord_pole (h : RatFunc ℂ) (c : ℂ) (hc : h.denom.IsRoot c) : ordAt c h = - (h.denom.rootMultiplicity c : ℤ) := by
  have h1 : ¬ h.num.IsRoot c := by
    intro h2
    obtain ⟨u, v, huv⟩ := h.isCoprime_num_denom
    have := congrArg (eval c) huv
    rw [eval_add, eval_mul, eval_mul, h2.eq_zero, hc.eq_zero] at this
    simp at this
  unfold ordAt
  rw [rootMultiplicity_eq_zero h1]
  simp

theorem coarse_zero (m : ℕ) (h : RatFunc ℂ) (hm : 1 ≤ m) (H : CoarseCanonical m h) : h = 0 := by
  rcases H with H | ⟨H1, H2⟩
  · exact H
  exfalso
  have hd : h.denom.natDegree = 0 := by
    by_contra h0
    obtain ⟨c, hc⟩ := IsAlgClosed.exists_root h.denom (fun h1 => h0 (natDegree_eq_of_degree_eq_some h1))
    have h2 := H1 c
    rw [ord_pole h c hc] at h2
    have h3 := (rootMultiplicity_pos h.denom_ne_zero).2 hc
    omega
  unfold ordInfty at H2
  omega

section curve

variable {r : ℕ} (a : Fin r → ℂ)

noncomputable def F : ℂ[X] := ∏ i, (X - C (a i))

theorem F_ne : F a ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => X_sub_C_ne_zero _

theorem F_deg : (F a).natDegree = r := by
  unfold F
  rw [natDegree_prod _ _ fun i _ => X_sub_C_ne_zero _]
  simp

theorem F_mult_out {c : ℂ} (hc : c ∉ Set.range a) : (F a).rootMultiplicity c = 0 := by
  apply rootMultiplicity_eq_zero
  intro h
  unfold F at h
  rw [IsRoot.def, eval_prod, Finset.prod_eq_zero_iff] at h
  obtain ⟨i, _, hi⟩ := h
  rw [eval_sub, eval_X, eval_C, sub_eq_zero] at hi
  exact hc ⟨i, hi.symm⟩

variable {a} (ha : Function.Injective a)

include ha in
theorem F_mult (i : Fin r) : (F a).rootMultiplicity (a i) = 1 := by
  have hs : (F a).Separable := by
    unfold F
    exact separable_prod_X_sub_C_iff.2 ha
  apply le_antisymm (rootMultiplicity_le_one_of_separable hs _)
  apply (rootMultiplicity_pos (F_ne a)).2
  unfold F
  rw [IsRoot.def, eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)

theorem mult_pow (n : ℕ) {p : ℂ[X]} (hp : p ≠ 0) (c : ℂ) : (p ^ n).rootMultiplicity c = n * p.rootMultiplicity c := by
  rw [← count_roots, ← count_roots, roots_pow, Multiset.count_nsmul]

include ha in
theorem stack_iff (n s : ℕ) (hr : r = s + 4) (h : RatFunc ℂ) : StackCanonical a (2 * n) h ↔
    ∃ p : ℂ[X], p.natDegree ≤ n * s ∧ h = algebraMap ℂ[X] (RatFunc ℂ) p / algebraMap ℂ[X] (RatFunc ℂ) (F a ^ n) := by
  have hFn := pow_ne_zero n (F_ne a)
  have hdeg : (F a ^ n).natDegree = n * r := by rw [natDegree_pow, F_deg]
  constructor
  · rintro (rfl | ⟨H1, H2, H3⟩)
    · exact ⟨0, by simp, by simp⟩
    · by_cases h0 : h = 0
      · exact ⟨0, by simp, by simp [h0]⟩
      have hdvd : h.denom ∣ F a ^ n := by
        rw [(IsAlgClosed.splits h.denom).dvd_iff_roots_le_roots h.denom_ne_zero hFn, Multiset.le_iff_count]
        intro c
        rw [count_roots, count_roots, mult_pow n (F_ne a)]
        by_cases hc : h.denom.IsRoot c
        · by_cases hca : c ∈ Set.range a
          · obtain ⟨i, rfl⟩ := hca
            have h1 := H1 i
            rw [ord_pole h _ hc] at h1
            rw [F_mult ha]
            push_cast at h1
            omega
          · have h1 := H2 c hca
            rw [ord_pole h _ hc] at h1
            omega
        · rw [rootMultiplicity_eq_zero hc]
          exact Nat.zero_le _
      obtain ⟨e, he⟩ := hdvd
      have he0 : e ≠ 0 := by
        rintro rfl
        exact hFn (by rw [he, mul_zero])
      have hn0 : h.num ≠ 0 := by simpa using h0
      have heq : h = algebraMap ℂ[X] (RatFunc ℂ) (h.num * e) / algebraMap ℂ[X] (RatFunc ℂ) (F a ^ n) := by
        rw [he, map_mul, map_mul, mul_div_mul_right _ _ (by simpa using he0), h.num_div_denom]
      refine ⟨h.num * e, ?_, heq⟩
      rw [ordInfty_div (mul_ne_zero hn0 he0) hFn heq, hdeg] at H3
      subst hr
      push_cast at H3
      zify
      linarith
  · rintro ⟨p, hp, hh⟩
    by_cases h0 : p = 0
    · left
      rw [hh, h0]
      simp
    right
    refine ⟨fun i => ?_, fun c hc => ?_, ?_⟩
    · rw [ordAt_div h0 hFn hh, mult_pow n (F_ne a), F_mult ha]
      push_cast
      omega
    · rw [ordAt_div h0 hFn hh, mult_pow n (F_ne a), F_mult_out a hc]
      omega
    · rw [ordInfty_div h0 hFn hh, hdeg]
      subst hr
      zify at hp
      push_cast
      linarith

noncomputable def toForms (a : Fin r → ℂ) (n d : ℕ) : degreeLT ℂ d →ₗ[ℂ] RatFunc ℂ :=
  ((LinearMap.mulRight ℂ (algebraMap ℂ[X] (RatFunc ℂ) (F a ^ n))⁻¹).comp
    (IsScalarTower.toAlgHom ℂ ℂ[X] (RatFunc ℂ)).toLinearMap).comp (degreeLT ℂ d).subtype

theorem toForms_apply (n d : ℕ) (p : degreeLT ℂ d) : toForms a n d p =
    algebraMap ℂ[X] (RatFunc ℂ) p.1 / algebraMap ℂ[X] (RatFunc ℂ) (F a ^ n) := by
  rw [div_eq_mul_inv]
  rfl

theorem toForms_inj (n d : ℕ) : Function.Injective (toForms a n d) := by
  intro p q h
  rw [toForms_apply, toForms_apply] at h
  have hF : algebraMap ℂ[X] (RatFunc ℂ) (F a ^ n) ≠ 0 := by simpa using fun h => absurd h (F_ne a)
  rw [div_left_inj' hF] at h
  exact Subtype.ext (IsFractionRing.injective ℂ[X] (RatFunc ℂ) h)

/-! Rational curves. -/

theorem wronski {p q : ℂ[X]} (t c : ℂ) (k : ℕ) (h : (X - C c) ^ k ∣ p - C t * q) :
    (X - C c) ^ (k - 1) ∣ derivative p * q - p * derivative q := by
  have h1 := pow_sub_one_dvd_derivative_of_pow_dvd h
  have h2 : derivative p * q - p * derivative q = derivative (p - C t * q) * q - (p - C t * q) * derivative q := by
    rw [derivative_sub, derivative_C_mul]
    ring
  rw [h2]
  exact dvd_sub (h1.mul_right _) (((pow_dvd_pow _ (Nat.sub_le _ _)).trans h).mul_right _)

theorem const_of_wronski {p q : ℂ[X]} (hc : IsCoprime p q) (h : derivative p * q - p * derivative q = 0) :
    p.natDegree = 0 ∧ q.natDegree = 0 := by
  have h1 : derivative p * q = p * derivative q := sub_eq_zero.1 h
  have key : ∀ {u v : ℂ[X]}, IsCoprime u v → derivative u * v = u * derivative v → v.natDegree = 0 := by
    intro u v huv h2
    have h3 : v ∣ derivative v := huv.symm.dvd_of_dvd_mul_left (h2 ▸ dvd_mul_left v _)
    by_contra h4
    have h5 : derivative v = 0 := by
      apply eq_zero_of_dvd_of_natDegree_lt h3
      exact natDegree_derivative_lt h4
    exact h4 (natDegree_eq_zero_of_derivative_eq_zero h5)
  refine ⟨key hc.symm ?_, key hc h1⟩
  rw [mul_comm, ← h1, mul_comm]

include ha in
theorem no_curve (hr : 6 ≤ r) {p q : ℂ[X]} (hc : IsCoprime p q)
    (hne : ∀ i, p - C (a i) * q ≠ 0)
    (heven : ∀ c, Even ((∏ i, (p - C (a i) * q)).rootMultiplicity c)) : p.natDegree = 0 ∧ q.natDegree = 0 := by
  classical
  set W := derivative p * q - p * derivative q with hW
  by_contra hcon
  have hW0 : W ≠ 0 := fun h => hcon (const_of_wronski hc h)
  set P := ∏ i, (p - C (a i) * q) with hP
  have hP0 : P ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => hne i
  have hroot : ∀ c i j, (p - C (a i) * q).IsRoot c → (p - C (a j) * q).IsRoot c → i = j := by
    intro c i j hi hj
    by_contra hij
    rw [IsRoot.def, eval_sub, eval_mul, eval_C] at hi hj
    have h1 : (a j - a i) * eval c q = 0 := by linear_combination hi - hj
    have h2 : eval c q = 0 := (mul_eq_zero.1 h1).resolve_left (sub_ne_zero.2 fun h => hij (ha h.symm))
    have h3 : eval c p = 0 := by
      rw [h2] at hi
      simpa using hi
    obtain ⟨u, v, huv⟩ := hc
    have := congrArg (eval c) huv
    rw [eval_add, eval_mul, eval_mul, h2, h3] at this
    simp at this
  have hdvd : P ∣ W ^ 2 := by
    rw [(IsAlgClosed.splits P).dvd_iff_roots_le_roots hP0 (pow_ne_zero 2 hW0), Multiset.le_iff_count]
    intro c
    rw [count_roots, count_roots, mult_pow 2 hW0]
    by_cases hx : P.IsRoot c
    · rw [IsRoot.def, hP, eval_prod, Finset.prod_eq_zero_iff] at hx
      obtain ⟨i, _, hi⟩ := hx
      have h1 : P.rootMultiplicity c = (p - C (a i) * q).rootMultiplicity c := by
        have h2 : P = (p - C (a i) * q) * ∏ j ∈ Finset.univ.erase i, (p - C (a j) * q) :=
          (Finset.mul_prod_erase _ _ (Finset.mem_univ i)).symm
        have h3 : rootMultiplicity c (∏ j ∈ Finset.univ.erase i, (p - C (a j) * q)) = 0 := by
          apply rootMultiplicity_eq_zero
          intro h
          rw [IsRoot.def, eval_prod, Finset.prod_eq_zero_iff] at h
          obtain ⟨j, hj, hj'⟩ := h
          exact (Finset.mem_erase.1 hj).1 (hroot c j i hj' hi)
        rw [h2, rootMultiplicity_mul (h2 ▸ hP0), h3, add_zero]
      have h2 := heven c
      have h3 : 0 < P.rootMultiplicity c := by
        rw [h1]
        exact (rootMultiplicity_pos (hne i)).2 hi
      have h4 := (le_rootMultiplicity_iff hW0).2 (wronski (a i) c _ (pow_rootMultiplicity_dvd (p - C (a i) * q) c))
      rw [← h1] at h4
      obtain ⟨k, hk⟩ := h2
      omega
    · rw [rootMultiplicity_eq_zero hx]
      exact Nat.zero_le _
  have hd1 := natDegree_le_of_dvd hdvd (pow_ne_zero 2 hW0)
  rw [natDegree_pow] at hd1
  let d := max p.natDegree q.natDegree
  have hd0 : 0 < d := by
    rw [Nat.pos_iff_ne_zero]
    intro h
    apply hcon
    have h1 : p.natDegree ≤ d := le_max_left _ _
    have h2 : q.natDegree ≤ d := le_max_right _ _
    omega
  have hWd : W.natDegree + 1 ≤ 2 * d := by
    have h1 : p.natDegree ≤ d := le_max_left _ _
    have h2 : q.natDegree ≤ d := le_max_right _ _
    have h3 : (derivative p * q).natDegree ≤ 2 * d - 1 := by
      by_cases hz : p.natDegree = 0
      · have : derivative p = 0 := by
          rw [eq_C_of_natDegree_eq_zero hz, derivative_C]
        rw [this, zero_mul, natDegree_zero]
        exact Nat.zero_le _
      · have := natDegree_derivative_lt hz
        exact natDegree_mul_le.trans (by omega)
    have h4 : (p * derivative q).natDegree ≤ 2 * d - 1 := by
      by_cases hz : q.natDegree = 0
      · have : derivative q = 0 := by
          rw [eq_C_of_natDegree_eq_zero hz, derivative_C]
        rw [this, mul_zero, natDegree_zero]
        exact Nat.zero_le _
      · have := natDegree_derivative_lt hz
        exact natDegree_mul_le.trans (by omega)
    have h5 : W.natDegree ≤ 2 * d - 1 := (natDegree_sub_le (derivative p * q) (p * derivative q)).trans (max_le h3 h4)
    omega
  -- all but one of the factors have degree d
  let B : Finset (Fin r) := Finset.univ.filter fun i => (p - C (a i) * q).natDegree < d
  have hB : B.card ≤ 1 := by
    rw [Finset.card_le_one]
    intro i hi j hj
    by_contra hij
    have hi' := (Finset.mem_filter.1 hi).2
    have hj' := (Finset.mem_filter.1 hj).2
    have hne' : a j - a i ≠ 0 := sub_ne_zero.2 fun h => hij (ha h.symm)
    have h1 : C (a j - a i) * q = (p - C (a i) * q) - (p - C (a j) * q) := by
      rw [C_sub]
      ring
    have h2 : q.natDegree < d := by
      rw [← natDegree_C_mul hne', h1]
      exact (natDegree_sub_le _ _).trans_lt (max_lt hi' hj')
    have h3 : p.natDegree < d := by
      have : p = (p - C (a i) * q) + C (a i) * q := by ring
      rw [this]
      exact (natDegree_add_le _ _).trans_lt (max_lt hi' ((natDegree_C_mul_le _ _).trans_lt h2))
    exact absurd (max_lt h3 h2) (lt_irrefl _)
  have hPd : (r - 1) * d ≤ P.natDegree := by
    rw [hP, natDegree_prod _ _ fun i _ => hne i]
    have h1 : ∑ i ∈ Bᶜ, d ≤ ∑ i ∈ Bᶜ, (p - C (a i) * q).natDegree := by
      apply Finset.sum_le_sum
      intro i hi
      by_contra h
      exact Finset.mem_compl.1 hi (Finset.mem_filter.2 ⟨Finset.mem_univ _, not_le.1 h⟩)
    rw [Finset.sum_const, smul_eq_mul, Finset.card_compl, Fintype.card_fin] at h1
    calc (r - 1) * d ≤ (r - B.card) * d := Nat.mul_le_mul_right _ (by omega)
      _ ≤ _ := h1
      _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  have h5 : 5 * d ≤ (r - 1) * d := Nat.mul_le_mul_right _ (by omega)
  omega

include ha in
theorem lifts_const (hr : 6 ≤ r) (hr2 : Even r) (x : RatFunc ℂ) (hx : LiftsToStack a x) : ∃ c, x = RatFunc.C c := by
  obtain ⟨d, Y, hd, he, _, hY⟩ := hx
  by_cases h0 : ∃ i, x = RatFunc.C (a i)
  · obtain ⟨i, hi⟩ := h0
    exact ⟨_, hi⟩
  push Not at h0
  have hq : algebraMap ℂ[X] (RatFunc ℂ) x.denom ≠ 0 := by simpa using x.denom_ne_zero
  have hfac : ∀ i, x - RatFunc.C (a i) =
      algebraMap ℂ[X] (RatFunc ℂ) (x.num - C (a i) * x.denom) / algebraMap ℂ[X] (RatFunc ℂ) x.denom := by
    intro i
    rw [map_sub, map_mul, sub_div, x.num_div_denom, mul_div_assoc, div_self hq, mul_one, RatFunc.algebraMap_C]
  have hne : ∀ i, x.num - C (a i) * x.denom ≠ 0 := by
    intro i h
    apply h0 i
    rw [← sub_eq_zero, hfac, h]
    simp
  have hprod : d * Y ^ 2 = algebraMap ℂ[X] (RatFunc ℂ) (∏ i, (x.num - C (a i) * x.denom)) /
      algebraMap ℂ[X] (RatFunc ℂ) (x.denom ^ r) := by
    rw [hY, Finset.prod_congr rfl fun i _ => hfac i, Finset.prod_div_distrib, map_prod, Finset.prod_const, map_pow]
    simp
  have hP0 : ∏ i, (x.num - C (a i) * x.denom) ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => hne i
  have hY0 : Y ≠ 0 := by
    rintro rfl
    rw [zero_pow two_ne_zero, mul_zero, eq_comm, div_eq_zero_iff] at hprod
    rcases hprod with h | h
    · exact hP0 ((map_eq_zero_iff _ (IsFractionRing.injective ℂ[X] (RatFunc ℂ))).1 h)
    · exact pow_ne_zero r x.denom_ne_zero ((map_eq_zero_iff _ (IsFractionRing.injective ℂ[X] (RatFunc ℂ))).1 h)
  have hev : ∀ c, Even ((∏ i, (x.num - C (a i) * x.denom)).rootMultiplicity c) := by
    intro c
    have h1 := ordAt_div hP0 (pow_ne_zero r x.denom_ne_zero) hprod c
    rw [ordAt_mul hd (pow_ne_zero 2 hY0), pow_two, ordAt_mul hY0 hY0, mult_pow r x.denom_ne_zero] at h1
    obtain ⟨k, hk⟩ := he c
    obtain ⟨l, hl⟩ := hr2
    have hl' : (r : ℤ) = l + l := by exact_mod_cast hl
    rw [hk, Nat.cast_mul] at h1
    rw [← Int.even_coe_nat]
    refine ⟨k + ordAt c Y + l * (x.denom.rootMultiplicity c : ℤ), ?_⟩
    linear_combination -h1 + (x.denom.rootMultiplicity c : ℤ) * hl'
  obtain ⟨h1, h2⟩ := no_curve ha hr x.isCoprime_num_denom hne hev
  refine ⟨x.num.coeff 0 / x.denom.coeff 0, ?_⟩
  conv_lhs => rw [← x.num_div_denom, eq_C_of_natDegree_eq_zero h1, eq_C_of_natDegree_eq_zero h2]
  rw [RatFunc.algebraMap_C, RatFunc.algebraMap_C, map_div₀]

end curve

end Aux369967

open Aux369967 in
theorem OMA.solution : type_of% @OMA.S_mo_369967.main := by
  intro g a hg ha
  refine ⟨coarse_zero, fun n => ⟨toForms a n _, toForms_inj n _, ?_⟩, fun x hx => lifts_const ha (by omega) ⟨g + 1, by ring⟩ x hx⟩
  ext h
  rw [Set.mem_setOf_eq, stack_iff ha n (2 * g - 2) (by omega) h]
  constructor
  · rintro ⟨p, rfl⟩
    refine ⟨p.1, ?_, toForms_apply n _ p⟩
    have h1 := mem_degreeLT.1 p.2
    by_cases h0 : p.1 = 0
    · rw [h0]
      simp
    · rw [← natDegree_lt_iff_degree_lt h0] at h1
      omega
  · rintro ⟨p, hp, rfl⟩
    refine ⟨⟨p, mem_degreeLT.2 ?_⟩, toForms_apply n _ _⟩
    exact degree_le_natDegree.trans_lt (by exact_mod_cast Nat.lt_succ_of_le hp)
