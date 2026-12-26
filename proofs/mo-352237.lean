import OMAStatements.S_mo_352237

open OMA.S_mo_352237

namespace Aux352237

open QuadraticAlgebra

variable {F : Type} [Field F] {d : F}

lemma normone (u : QuadraticAlgebra F d 0) (hu : u * star u = 1) :
    u.re * u.re - d * u.im * u.im = 1 := by
  have h := congrArg QuadraticAlgebra.re hu
  simp only [re_mul, re_star, im_star] at h
  have h1 : (1 : QuadraticAlgebra F d 0).re = 1 := rfl
  rw [h1] at h
  linear_combination h

lemma star_X1 (u : QuadraticAlgebra F d 0) (hu : u * star u = 1) :
    star (1 + star u) = u * (1 + star u) := by
  rw [star_add, star_one, star_star, mul_add, mul_one, hu, add_comm]

lemma norm_X1 (u : QuadraticAlgebra F d 0) (hu : u * star u = 1) :
    (1 + star u).norm = 2 * (1 + u.re) := by
  have hn := normone u hu
  rw [norm_def]
  simp only [re_add, im_add, re_star, im_star, re_one, im_one]
  linear_combination hn

lemma star_X2 (u : QuadraticAlgebra F d 0) (hu : u * star u = 1) :
    star (⟨d * u.im, 1 - u.re⟩ : QuadraticAlgebra F d 0) = u * ⟨d * u.im, 1 - u.re⟩ := by
  have hn := normone u hu
  refine QuadraticAlgebra.ext ?_ ?_
  · simp only [re_star, re_mul]
    ring
  · simp only [im_star, im_mul]
    linear_combination hn

lemma norm_X2 (u : QuadraticAlgebra F d 0) (hu : u * star u = 1) :
    (⟨d * u.im, 1 - u.re⟩ : QuadraticAlgebra F d 0).norm = -2 * d * (1 - u.re) := by
  have hn := normone u hu
  rw [norm_def]
  simp only
  linear_combination (-d) * hn

lemma cof_int (z : ℤ) (hz : z ≠ 0) :
    ∀ᶠ p : Nat.Primes in Filter.cofinite, ‖(z : ℚ_[p])‖ = 1 := by
  rw [Filter.eventually_cofinite]
  have hfin : {p : Nat.Primes | (p : ℕ) ∣ z.natAbs}.Finite := by
    have hsub : {p : Nat.Primes | (p : ℕ) ∣ z.natAbs} ⊆
        (fun p : Nat.Primes => (p : ℕ)) ⁻¹' (↑(Nat.divisors z.natAbs) : Set ℕ) := by
      intro p hp
      simp only [Set.mem_preimage, Finset.mem_coe, Nat.mem_divisors]
      exact ⟨hp, Int.natAbs_ne_zero.mpr hz⟩
    exact ((Nat.divisors z.natAbs).finite_toSet.preimage
      (Subtype.val_injective.injOn)).subset hsub
  refine hfin.subset ?_
  intro p hp
  simp only [Set.mem_setOf_eq] at hp ⊢
  by_contra hnd
  apply hp
  have hle := Padic.norm_int_le_one (p := (p : ℕ)) z
  have hnlt : ¬ ‖(z : ℚ_[p])‖ < 1 := by
    rw [Padic.norm_intCast_lt_one_iff]
    intro hdvd
    exact hnd (Int.natCast_dvd.mp hdvd)
  exact le_antisymm hle (not_lt.mp hnlt)

lemma cof_rat (q : ℚ) (hq : q ≠ 0) :
    ∀ᶠ p : Nat.Primes in Filter.cofinite, ‖(q : ℚ_[p])‖ = 1 := by
  have h1 := cof_int q.num (Rat.num_ne_zero.mpr hq)
  have h2 := cof_int (q.den : ℤ) (by exact_mod_cast q.den_ne_zero)
  filter_upwards [h1, h2] with p hp1 hp2
  have e : (q : ℚ_[p]) = (q.num : ℚ_[p]) / ((q.den : ℤ) : ℚ_[p]) := by
    rw [Rat.cast_def]
    push_cast
    rfl
  rw [e, norm_div, hp1, hp2, div_one]

lemma emb_star (D : ℤ) (p : Nat.Primes) (c : Kglob D) :
    emb D p (star c) = star (emb D p c) := by
  refine QuadraticAlgebra.ext ?_ ?_
  · simp only [emb, re_star]
    push_cast
    ring
  · simp only [emb, im_star]
    push_cast
    ring

lemma two_units (D : ℤ) (p : Nat.Primes) (h : ‖((2 * D : ℤ) : ℚ_[p])‖ = 1) :
    ‖(2 : ℚ_[p])‖ = 1 ∧ ‖(D : ℚ_[p])‖ = 1 := by
  have a2 := Padic.norm_int_le_one (p := (p : ℕ)) 2
  have aD := Padic.norm_int_le_one (p := (p : ℕ)) D
  have e : ‖((2 : ℤ) : ℚ_[p])‖ * ‖(D : ℚ_[p])‖ = 1 := by
    rw [← norm_mul]
    exact_mod_cast h
  have n2 : ‖((2 : ℤ) : ℚ_[p])‖ = 1 :=
    le_antisymm a2 (by nlinarith [mul_nonneg (norm_nonneg ((2 : ℤ) : ℚ_[p])) (sub_nonneg.mpr aD)])
  have nD : ‖(D : ℚ_[p])‖ = 1 := by rw [n2, one_mul] at e; exact e
  exact ⟨by exact_mod_cast n2, nD⟩

end Aux352237

open Aux352237 QuadraticAlgebra

theorem idele_part1 (D : ℤ) (hD : D ≠ 0) (u : ∀ p : Nat.Primes, Kloc D p)
    (hu : IsNormOneAdele D u) :
    ∃ x : ∀ p : Nat.Primes, Kloc D p, IsIdele D x ∧ ∀ p, star (x p) = u p * x p := by
  classical
  obtain ⟨hu1, hu2⟩ := hu
  let X1 : ∀ p : Nat.Primes, Kloc D p := fun p => 1 + star (u p)
  let X2 : ∀ p : Nat.Primes, Kloc D p := fun p => ⟨(D : ℚ_[p]) * (u p).im, 1 - (u p).re⟩
  let x : ∀ p : Nat.Primes, Kloc D p := fun p =>
    if ‖1 + (u p).re‖ = 1 ∨ (u p).re = 1 then X1 p else X2 p
  have hDp : ∀ p : Nat.Primes, (D : ℚ_[p]) ≠ 0 := fun p => Int.cast_ne_zero.mpr hD
  refine ⟨x, ⟨?_, ?_⟩, ?_⟩
  · intro p
    rw [isUnit_iff_norm_isUnit, isUnit_iff_ne_zero]
    by_cases h : ‖1 + (u p).re‖ = 1 ∨ (u p).re = 1
    · have hx : x p = X1 p := if_pos h
      rw [hx, norm_X1 _ (hu1 p)]
      refine mul_ne_zero two_ne_zero ?_
      rcases h with h | h
      · intro h0
        rw [h0, _root_.norm_zero] at h
        exact zero_ne_one h
      · rw [h]
        norm_num
    · have hx : x p = X2 p := if_neg h
      rw [hx, norm_X2 _ (hu1 p)]
      rw [not_or] at h
      have h1 : (1 : ℚ_[p]) - (u p).re ≠ 0 := sub_ne_zero.mpr (Ne.symm h.2)
      exact mul_ne_zero (mul_ne_zero (by norm_num) (hDp p)) h1
  · have hbad := cof_int (2 * D) (mul_ne_zero two_ne_zero hD)
    filter_upwards [hu2, hbad] with p hp h2D
    obtain ⟨n2, nD⟩ := two_units D p h2D
    obtain ⟨ha, hb⟩ := hp
    have hplus : ‖1 + (u p).re‖ ≤ 1 :=
      (Padic.nonarchimedean _ _).trans (max_le (by rw [NormOneClass.norm_one]) ha)
    have hminus : ‖1 - (u p).re‖ ≤ 1 := by
      rw [sub_eq_add_neg]
      exact (Padic.nonarchimedean _ _).trans (max_le (by rw [NormOneClass.norm_one]) (by rw [_root_.norm_neg]; exact ha))
    by_cases h : ‖1 + (u p).re‖ = 1 ∨ (u p).re = 1
    · have hx : x p = X1 p := if_pos h
      have h1 : ‖1 + (u p).re‖ = 1 := by
        rcases h with h | h
        · exact h
        · rw [h]
          norm_num
          exact n2
      rw [hx]
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · simp only [X1, re_add, re_star, re_one]
        simpa using hplus
      · simp only [X1, im_add, im_star, im_one]
        simpa using hb
      · rw [norm_X1 _ (hu1 p), norm_mul, n2, h1, one_mul]
    · have hx : x p = X2 p := if_neg h
      rw [not_or] at h
      have hlt : ‖1 + (u p).re‖ < 1 := lt_of_le_of_ne hplus h.1
      have h1 : ‖1 - (u p).re‖ = 1 := by
        by_contra hne
        have hlt2 : ‖1 - (u p).re‖ < 1 := lt_of_le_of_ne hminus hne
        have h2 : ‖(2 : ℚ_[p])‖ < 1 := by
          have e : (2 : ℚ_[p]) = (1 + (u p).re) + (1 - (u p).re) := by ring
          rw [e]
          exact (Padic.nonarchimedean _ _).trans_lt (max_lt hlt hlt2)
        rw [n2] at h2
        exact lt_irrefl _ h2
      rw [hx]
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · simp only [X2]
        rw [norm_mul, nD, one_mul]
        exact hb
      · simp only [X2]
        exact hminus
      · rw [norm_X2 _ (hu1 p), norm_mul, norm_mul, _root_.norm_neg, n2, nD, h1]
        norm_num
  · intro p
    by_cases h : ‖1 + (u p).re‖ = 1 ∨ (u p).re = 1
    · rw [show x p = X1 p from if_pos h]
      exact star_X1 _ (hu1 p)
    · rw [show x p = X2 p from if_neg h]
      exact star_X2 _ (hu1 p)

theorem idele_part2 (D : ℤ) (hD : D ≠ 0) (u : Kglob D) (hu : u * star u = 1) :
    ∃ x : Kglob D, IsUnit x ∧ star x = u * x := by
  have hDq : (D : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hD
  by_cases h : 1 + u.re = 0
  · refine ⟨⟨(D : ℚ) * u.im, 1 - u.re⟩, ?_, star_X2 u hu⟩
    rw [isUnit_iff_norm_isUnit, isUnit_iff_ne_zero, norm_X2 u hu]
    have h1 : (1 : ℚ) - u.re ≠ 0 := by
      intro h0
      have : (2 : ℚ) = 0 := by linear_combination h + h0
      norm_num at this
    exact mul_ne_zero (mul_ne_zero (by norm_num) hDq) h1
  · refine ⟨1 + star u, ?_, star_X1 u hu⟩
    rw [isUnit_iff_norm_isUnit, isUnit_iff_ne_zero, norm_X1 u hu]
    exact mul_ne_zero two_ne_zero h

theorem idele_part3 (D : ℤ) (x : ∀ p : Nat.Primes, Kloc D p) (hx : IsIdele D x)
    (c : Kglob D) (hc : IsUnit c) :
    ((∀ p, star (x p) * emb D p c = x p * emb D p (star c)) ↔
      ∃ t : ∀ p : Nat.Primes, ℚ_[p], (∀ p, t p ≠ 0) ∧
        (∀ᶠ p in Filter.cofinite, ‖t p‖ = 1) ∧ ∀ p, x p = t p • emb D p c) := by
  classical
  have hcn : QuadraticAlgebra.norm c ≠ 0 := by
    rw [isUnit_iff_norm_isUnit, isUnit_iff_ne_zero] at hc
    exact hc
  have hnorm_emb : ∀ p : Nat.Primes,
      QuadraticAlgebra.norm (emb D p c) = ((QuadraticAlgebra.norm c : ℚ) : ℚ_[p]) := by
    intro p
    rw [norm_def, norm_def]
    simp only [emb]
    push_cast
    ring
  have hne : ∀ p : Nat.Primes, ¬ ((emb D p c).re = 0 ∧ (emb D p c).im = 0) := by
    rintro p ⟨h1, h2⟩
    have h3 := hnorm_emb p
    rw [norm_def, h1, h2] at h3
    have h0 : ((QuadraticAlgebra.norm c : ℚ) : ℚ_[p]) = 0 := by
      rw [← h3]
      ring
    exact hcn (Rat.cast_eq_zero.mp h0)
  constructor
  · intro h
    have key : ∀ p, (x p).re * (emb D p c).im = (x p).im * (emb D p c).re := by
      intro p
      have h1 := congrArg QuadraticAlgebra.im (h p)
      rw [emb_star] at h1
      simp only [im_mul, re_star, im_star] at h1
      have h2 : (2 : ℚ_[p]) * ((x p).re * (emb D p c).im - (x p).im * (emb D p c).re) = 0 := by
        linear_combination h1
      have h3 := (mul_eq_zero.mp h2).resolve_left two_ne_zero
      exact sub_eq_zero.mp h3
    let t : ∀ p : Nat.Primes, ℚ_[p] := fun p =>
      if (emb D p c).re = 0 then (x p).im / (emb D p c).im else (x p).re / (emb D p c).re
    have hxt : ∀ p, x p = t p • emb D p c := by
      intro p
      by_cases h0 : (emb D p c).re = 0
      · have him : (emb D p c).im ≠ 0 := fun h2 => hne p ⟨h0, h2⟩
        have ht : t p = (x p).im / (emb D p c).im := if_pos h0
        have k := key p
        rw [h0, mul_zero] at k
        have hre : (x p).re = 0 := (mul_eq_zero.mp k).resolve_right him
        refine QuadraticAlgebra.ext ?_ ?_
        · rw [re_smul, smul_eq_mul, h0, mul_zero, hre]
        · rw [im_smul, smul_eq_mul, ht, div_mul_cancel₀ _ him]
      · have ht : t p = (x p).re / (emb D p c).re := if_neg h0
        refine QuadraticAlgebra.ext ?_ ?_
        · rw [re_smul, smul_eq_mul, ht, div_mul_cancel₀ _ h0]
        · rw [im_smul, smul_eq_mul, ht, div_mul_eq_mul_div, eq_div_iff h0]
          exact (key p).symm
    have hnx : ∀ p, QuadraticAlgebra.norm (x p) =
        t p * t p * ((QuadraticAlgebra.norm c : ℚ) : ℚ_[p]) := by
      intro p
      rw [← hnorm_emb p]
      conv_lhs => rw [hxt p]
      rw [norm_def, norm_def]
      simp only [re_smul, im_smul, smul_eq_mul]
      ring
    refine ⟨t, ?_, ?_, hxt⟩
    · intro p h0
      have hu := hx.1 p
      rw [isUnit_iff_norm_isUnit, isUnit_iff_ne_zero, hnx p, h0] at hu
      exact hu (by ring)
    · filter_upwards [hx.2, cof_rat _ hcn] with p hp hq
      have e := hp.2
      rw [hnx p, norm_mul, norm_mul, hq, mul_one] at e
      have e2 : ‖t p‖ ^ 2 = 1 := by
        rw [sq]
        exact e
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp e2
  · rintro ⟨t, _, _, ht⟩ p
    rw [ht p, emb_star]
    refine QuadraticAlgebra.ext ?_ ?_
    · simp only [re_mul, re_star, im_star, re_smul, im_smul, smul_eq_mul]
      ring
    · simp only [im_mul, re_star, im_star, re_smul, im_smul, smul_eq_mul]
      ring

theorem OMA.solution : type_of% @OMA.S_mo_352237.main := by
  intro D hD
  exact ⟨idele_part1 D hD, idele_part2 D hD, fun x hx c hc => idele_part3 D x hx c hc⟩
