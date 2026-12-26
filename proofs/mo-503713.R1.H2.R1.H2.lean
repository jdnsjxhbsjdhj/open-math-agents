-- Credit: @bigdegenenergy
import OMAReductions.R_mo_503713_R1_H2_R1
import Mathlib

-- Proof of mo-503713.R1.H2.R1.H2
-- Credit: @longvvy

/-!
Proof of `mo-503713.R1.H2.R1.H2`: 8-adic Gauss lifting from rational triangular interpolation
to an integer polynomial `Q` solving the pretzel square identity.

Given `R ∈ ℚ[X]` with `deg R ≤ n` interpolating `(2*y_i + 1) * t_i^n` at the `2n+1` distinct
triangular nodes `t_i = y_i*(y_i+1)/2`, set `Q_ℚ(X) = 8^n * R((X - 1)/8)`. Since
`8 * t_i + 1 = (2*y_i + 1)^2`, `Q_ℚ` has degree at most `n` and satisfies
`Q_ℚ(b_i^2)^2 = b_i^2 * (b_i^2 - 1)^(2n)` at the `2n+1` distinct points `b_i^2 = (2*y_i + 1)^2`.
Comparing the degree `2n+1` leading coefficients shows
`Q_ℚ^2 - X * (X - 1)^(2n) = ∏_i (C (b_i^2) - X)` identically in `ℚ[X]`.
Finally, clearing denominators and reducing modulo each prime dividing the denominator proves
that any rational polynomial whose square lies in `ℤ[X]` already lies in `ℤ[X]`.
-/

open Polynomial Finset

private lemma int_poly_of_sq_mem_int (q : Polynomial ℚ) (F : Polynomial ℤ)
    (hsq : q ^ 2 = F.map (Int.castRingHom ℚ)) :
    ∃ Q : Polynomial ℤ, Q.map (Int.castRingHom ℚ) = q := by
  have hex : ∃ (d : ℕ) (P : Polynomial ℤ), 0 < d ∧
      P.map (Int.castRingHom ℚ) = C (d : ℚ) * q := by
    let d : ℕ := ∏ k ∈ q.support, (q.coeff k).den
    have hd_pos : 0 < d := Finset.prod_pos fun k _ => (q.coeff k).pos
    have hdvd : ∀ k : ℕ, (q.coeff k).den ∣ d := by
      intro k
      by_cases hk : k ∈ q.support
      · exact Finset.dvd_prod_of_mem _ hk
      · have h0 : q.coeff k = 0 := Polynomial.notMem_support_iff.mp hk
        rw [h0]
        exact one_dvd d
    let P : Polynomial ℤ :=
      ∑ k ∈ q.support, Polynomial.monomial k ((q.coeff k).num * ((d / (q.coeff k).den : ℕ) : ℤ))
    refine ⟨d, P, hd_pos, ?_⟩
    ext k
    rw [Polynomial.coeff_map, Polynomial.coeff_C_mul]
    simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
    by_cases hk : k ∈ q.support
    · rw [Finset.sum_eq_single k]
      · simp only [↓reduceIte, Int.coe_castRingHom, Int.cast_mul, Int.cast_natCast]
        have hmul : (d : ℚ) = ((d / (q.coeff k).den : ℕ) : ℚ) * ((q.coeff k).den : ℚ) := by
          exact_mod_cast (Nat.div_mul_cancel (hdvd k)).symm
        rw [hmul, mul_assoc, mul_comm ((q.coeff k).den : ℚ), Rat.mul_den_eq_num]
        ring
      · intro b _ hbk; simp [hbk]
      · intro hnot; exact (hnot hk).elim
    · have h0 : q.coeff k = 0 := Polynomial.notMem_support_iff.mp hk
      rw [h0, mul_zero]
      rw [Finset.sum_eq_zero]
      · simp
      · intro b hb
        have hbk : b ≠ k := fun h => hk (h ▸ hb)
        simp [hbk]
  obtain ⟨d, P, hd_pos, hP⟩ := hex
  induction d using Nat.strong_induction_on generalizing P with
  | h d ih =>
    by_cases hd1 : d = 1
    · subst hd1
      refine ⟨P, ?_⟩
      simpa using hP
    · have hd_gt1 : 1 < d := by omega
      let p : ℕ := d.minFac
      have hp : p.Prime := Nat.minFac_prime (by omega)
      have hpd : p ∣ d := Nat.minFac_dvd d
      have : Fact p.Prime := ⟨hp⟩
      have hPsq_rat : (P ^ 2).map (Int.castRingHom ℚ) =
          (C ((d : ℤ) ^ 2) * F).map (Int.castRingHom ℚ) := by
        rw [Polynomial.map_pow, hP, mul_pow, ← map_pow, hsq, Polynomial.map_mul, Polynomial.map_C]
        simp [Int.coe_castRingHom]
      have hPsq : P ^ 2 = C ((d : ℤ) ^ 2) * F :=
        Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective hPsq_rat
      have hPmod_sq : (P.map (Int.castRingHom (ZMod p))) ^ 2 = 0 := by
        rw [← Polynomial.map_pow, hPsq, Polynomial.map_mul, Polynomial.map_C]
        have hd0 : ((d : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff d p).mpr hpd
        simp [Int.coe_castRingHom, hd0]
      have hPmod : P.map (Int.castRingHom (ZMod p)) = 0 := sq_eq_zero_iff.mp hPmod_sq
      have hp_dvd_coeff : ∀ k : ℕ, (p : ℤ) ∣ P.coeff k := by
        intro k
        have hk := congrArg (fun f => f.coeff k) hPmod
        rw [Polynomial.coeff_map, Polynomial.coeff_zero] at hk
        exact (ZMod.intCast_zmod_eq_zero_iff_dvd (P.coeff k) p).mp hk
      let P' : Polynomial ℤ := ∑ k ∈ P.support, Polynomial.monomial k (P.coeff k / (p : ℤ))
      have hPP' : P = C (p : ℤ) * P' := by
        ext k
        rw [Polynomial.coeff_C_mul]
        simp only [P', Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
        by_cases hk : k ∈ P.support
        · rw [Finset.sum_eq_single k]
          · simp only [↓reduceIte]
            exact (Int.mul_ediv_cancel' (hp_dvd_coeff k)).symm
          · intro b _ hbk; simp [hbk]
          · intro hnot; exact (hnot hk).elim
        · have h0 : P.coeff k = 0 := Polynomial.notMem_support_iff.mp hk
          rw [Finset.sum_eq_zero]
          · simp [h0]
          · intro b hb
            have hbk : b ≠ k := fun h => hk (h ▸ hb)
            simp [hbk]
      have hdp_pos : 0 < d / p := Nat.div_pos (Nat.le_of_dvd hd_pos hpd) hp.pos
      have hdp_lt : d / p < d := Nat.div_lt_self hd_pos hp.one_lt
      have hP'_rat : P'.map (Int.castRingHom ℚ) = C ((d / p : ℕ) : ℚ) * q := by
        have hp_ne : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
        have hmul : C (p : ℚ) * P'.map (Int.castRingHom ℚ) =
            C (p : ℚ) * (C ((d / p : ℕ) : ℚ) * q) := by
          have h1 : C (p : ℚ) * P'.map (Int.castRingHom ℚ) = P.map (Int.castRingHom ℚ) := by
            rw [hPP', Polynomial.map_mul, Polynomial.map_C]
            simp
          rw [h1, hP, ← mul_assoc, ← map_mul]
          congr 2
          exact_mod_cast (Nat.mul_div_cancel' hpd).symm
        have hC_ne : (C (p : ℚ) : Polynomial ℚ) ≠ 0 := Polynomial.C_ne_zero.mpr hp_ne
        exact mul_left_cancel₀ hC_ne hmul
      exact ih (d / p) hdp_lt P' hdp_pos hP'_rat

theorem OMA.solution : OMA.R_mo_503713_R1_H2_R1.H2 := by
  intro n y hy htinj ⟨R, hRdeg, hReval⟩
  let t : Fin (2 * n + 1) → ℤ := fun i => y i * (y i + 1) / 2
  let b : Fin (2 * n + 1) → ℤ := fun i => 2 * y i + 1
  let x : Fin (2 * n + 1) → ℚ := fun i => ((b i ^ 2 : ℤ) : ℚ)
  have hx_eq : ∀ i, x i = 8 * (t i : ℚ) + 1 := by
    intro i
    have h8 := PretzelTriangular.eight_mul_tri_add_one (y i)
    have h8q : (8 : ℚ) * (t i : ℚ) + 1 = ((b i ^ 2 : ℤ) : ℚ) := by exact_mod_cast h8
    exact h8q.symm
  have hx_inj : Function.Injective x := by
    intro i j hij
    rw [hx_eq i, hx_eq j] at hij
    have htq : (t i : ℚ) = (t j : ℚ) := by linarith
    exact htinj (Int.cast_injective htq)
  let q : Polynomial ℚ := C ((8 : ℚ) ^ n) * R.comp (C (1 / 8 : ℚ) * (X - 1))
  have hlin_deg : (C (1 / 8 : ℚ) * (X - 1)).natDegree = 1 := by
    rw [Polynomial.natDegree_C_mul (by norm_num : (1 / 8 : ℚ) ≠ 0)]
    exact Polynomial.natDegree_X_sub_C 1
  have hq_deg : q.natDegree ≤ n := by
    calc
      q.natDegree ≤ (R.comp (C (1 / 8 : ℚ) * (X - 1))).natDegree :=
        Polynomial.natDegree_C_mul_le _ _
      _ ≤ R.natDegree * (C (1 / 8 : ℚ) * (X - 1)).natDegree := Polynomial.natDegree_comp_le
      _ = R.natDegree := by rw [hlin_deg, mul_one]
      _ ≤ n := hRdeg
  have hq_eval : ∀ i, q.eval (x i) = (b i : ℚ) * (x i - 1) ^ n := by
    intro i
    have hsub : (1 / 8 : ℚ) * (x i - 1) = (t i : ℚ) := by
      rw [hx_eq i]; ring
    have h8t : x i - 1 = 8 * (t i : ℚ) := by rw [hx_eq i]; ring
    simp only [q, eval_mul, eval_C, eval_comp, eval_sub, eval_X, eval_one, hsub]
    have hR : R.eval (t i : ℚ) = ((b i * t i ^ n : ℤ) : ℚ) := hReval i
    rw [hR, Int.cast_mul, Int.cast_pow, h8t, mul_pow]
    ring
  let L : Polynomial ℚ := X * (X - 1) ^ (2 * n)
  let Pprod : Polynomial ℚ := ∏ i : Fin (2 * n + 1), (C (x i) - X)
  let D : Polynomial ℚ := q ^ 2 - L - Pprod
  have hL_monic : L.Monic :=
    Polynomial.monic_X.mul ((Polynomial.monic_X_sub_C 1).pow (2 * n))
  have hL_deg : L.natDegree = 2 * n + 1 := by
    have hL' : L = X * (X - C (1 : ℚ)) ^ (2 * n) := by simp [L]
    rw [hL', Polynomial.natDegree_mul Polynomial.X_ne_zero
      (((Polynomial.monic_X_sub_C (1 : ℚ)).pow (2 * n)).ne_zero),
      Polynomial.natDegree_X, Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
    omega
  have hPprod_eq : Pprod = - ∏ i : Fin (2 * n + 1), (X - C (x i)) := by
    have h1 : Pprod = ∏ i : Fin (2 * n + 1), (-(X - C (x i))) := by
      refine Finset.prod_congr rfl fun i _ => ?_
      ring
    rw [h1, Finset.prod_neg]
    simp [Finset.card_univ, Fintype.card_fin, pow_add, pow_mul]
  let M : Polynomial ℚ := ∏ i : Fin (2 * n + 1), (X - C (x i))
  have hM_monic : M.Monic := Polynomial.monic_prod_of_monic _ _ fun i _ =>
    Polynomial.monic_X_sub_C (x i)
  have hM_deg : M.natDegree = 2 * n + 1 := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun i _ => Polynomial.monic_X_sub_C (x i)]
    simp
  have hML_deg : (M - L).natDegree ≤ 2 * n := by
    refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun m hm => ?_
    rw [Polynomial.coeff_sub]
    by_cases hmeq : m = 2 * n + 1
    · subst hmeq
      have h1 : M.coeff (2 * n + 1) = 1 := by rw [← hM_deg]; exact hM_monic.leadingCoeff
      have h2 : L.coeff (2 * n + 1) = 1 := by rw [← hL_deg]; exact hL_monic.leadingCoeff
      rw [h1, h2, sub_self]
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),
        Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), sub_self]
  have hD_eq : D = q ^ 2 + (M - L) := by
    change q ^ 2 - L - Pprod = q ^ 2 + (M - L)
    rw [hPprod_eq]
    ring
  have hD_deg : D.natDegree ≤ 2 * n := by
    rw [hD_eq]
    refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ hML_deg)
    exact le_trans (Polynomial.natDegree_pow_le) (by omega)
  have hD_eval : ∀ i : Fin (2 * n + 1), D.eval (x i) = 0 := by
    intro i
    simp only [D, L, Pprod, eval_sub, eval_pow, eval_mul, eval_X, eval_one, eval_prod, eval_C]
    rw [hq_eval i]
    have hprod0 : ∏ j : Fin (2 * n + 1), (x j - x i) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (sub_self (x i))
    rw [hprod0, sub_zero, mul_pow, ← pow_mul]
    have hbx : (b i : ℚ) ^ 2 = x i := by simp [x]
    rw [hbx]
    ring
  have hD_zero : D = 0 := by
    by_contra hne
    have hsub : (Finset.univ.image x).val ⊆ D.roots := by
      intro a ha
      rw [Finset.mem_val, Finset.mem_image] at ha
      obtain ⟨i, _, rfl⟩ := ha
      exact (Polynomial.mem_roots hne).mpr (hD_eval i)
    have hle_mset : (Finset.univ.image x).val ≤ D.roots :=
      (Multiset.le_iff_subset (Finset.nodup _)).mpr hsub
    have hcard_le := Multiset.card_le_card hle_mset
    have hroots_le := Polynomial.card_roots' D
    have himg : (Finset.univ.image x).card = 2 * n + 1 := by
      rw [Finset.card_image_of_injective _ hx_inj]
      simp
    have hval : (Finset.univ.image x).val.card = 2 * n + 1 := himg
    omega
  have hq_id : q ^ 2 - L = Pprod := sub_eq_zero.mp hD_zero
  let F : Polynomial ℤ := X * (X - 1) ^ (2 * n) + ∏ i : Fin (2 * n + 1), (C (b i ^ 2) - X)
  have hq_sq : q ^ 2 = F.map (Int.castRingHom ℚ) := by
    have h1 : q ^ 2 = L + Pprod := by linear_combination hq_id
    rw [h1]
    simp only [F, L, Pprod, x, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_sub, Polynomial.map_X, Polynomial.map_one, Polynomial.map_prod,
      Polynomial.map_C, Int.coe_castRingHom]
  obtain ⟨Q, hQmap⟩ := int_poly_of_sq_mem_int q F hq_sq
  refine ⟨Q, ?_, ?_⟩
  · have hdeg_eq : Q.natDegree = q.natDegree := by
      rw [← hQmap]
      exact (Polynomial.natDegree_map_eq_of_injective Int.cast_injective Q).symm
    omega
  · apply Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
    simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_mul, Polynomial.map_X,
      Polynomial.map_one, Polynomial.map_prod, Polynomial.map_C, Int.coe_castRingHom, hQmap]
    exact hq_id
