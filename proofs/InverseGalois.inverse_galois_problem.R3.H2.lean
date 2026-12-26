-- Credit: @longvvy
import OMAReductions.R_InverseGalois_inverse_galois_problem_R3

/-!
# Hilbert's Irreducibility Specialization for the Inverse Galois Problem (`R3.H2`)

Proves `OMA.R_InverseGalois_inverse_galois_problem_R3.H2`: every finite Galois extension
`L / RatFunc ℚ` with Galois group `G` descends via an explicit Hilbert irreducibility
specialization `t₀ ∈ ℤ` (proved via 1D real implicit branches, monotone-derivative MVT
decay, Rolle divided differences, and the Dörge power-block sieve) to a finite Galois
extension `K₀ / ℚ` with `G ≃* (K₀ ≃ₐ[ℚ] K₀)`.
-/

namespace HilbertIrredProof

open Polynomial

/-- Canonical ring homomorphism `ℤ[T] →+* ℚ[T]`. -/
noncomputable def iZQ : Polynomial ℤ →+* Polynomial ℚ :=
  Polynomial.mapRingHom (Int.castRingHom ℚ)

/-- Canonical ring homomorphism `ℚ[T] →+* RatFunc ℚ`. -/
noncomputable def iQK : Polynomial ℚ →+* RatFunc ℚ :=
  algebraMap (Polynomial ℚ) (RatFunc ℚ)

/-- Canonical ring homomorphism `ℤ[T] →+* RatFunc ℚ`. -/
noncomputable def iZK : Polynomial ℤ →+* RatFunc ℚ :=
  iQK.comp iZQ

lemma iZQ_injective : Function.Injective iZQ :=
  Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective

lemma iQK_injective : Function.Injective iQK :=
  RatFunc.algebraMap_injective ℚ

lemma iZK_injective : Function.Injective iZK :=
  iQK_injective.comp iZQ_injective

lemma coeff_sum_monomial {R : Type*} [Semiring R] (N : ℕ) (f : ℕ → R) (k : ℕ) :
    (∑ i ∈ Finset.range N, Polynomial.monomial i (f i)).coeff k =
      if k < N then f k else 0 := by
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_monomial]
  by_cases hk : k < N
  · rw [if_pos hk]
    rw [Finset.sum_eq_single k]
    · exact if_pos rfl
    · intro b _ hbk
      exact if_neg hbk
    · intro hnot
      exact absurd (Finset.mem_range.mpr hk) hnot
  · rw [if_neg hk]
    refine Finset.sum_eq_zero fun b hb => ?_
    have hbk : b ≠ k := by
      have := Finset.mem_range.mp hb
      omega
    exact if_neg hbk

/-- Clear integer denominators of a single polynomial `p ∈ ℚ[T]`: multiply by a positive natural
number `m` to land inside the image of `iZQ : ℤ[T] →+* ℚ[T]`. -/
lemma clear_den_polyQ (p : Polynomial ℚ) :
    ∃ (m : ℕ) (pZ : Polynomial ℤ), 0 < m ∧ (m : Polynomial ℚ) * p = iZQ pZ := by
  classical
  let N := p.natDegree + 1
  let m : ℕ := ∏ i ∈ Finset.range N, (p.coeff i).den
  have hm_pos : 0 < m := Finset.prod_pos fun i _ => (p.coeff i).pos
  have hdiv : ∀ i ∈ Finset.range N, (p.coeff i).den ∣ m :=
    fun i hi => Finset.dvd_prod_of_mem _ hi
  let cZ : ℕ → ℤ := fun i => ((m / (p.coeff i).den : ℕ) : ℤ) * (p.coeff i).num
  let pZ : Polynomial ℤ := ∑ i ∈ Finset.range N, Polynomial.monomial i (cZ i)
  refine ⟨m, pZ, hm_pos, ?_⟩
  ext k
  have hm_eq : ((m : Polynomial ℚ) * p).coeff k = (m : ℚ) * p.coeff k := by
    rw [show (m : Polynomial ℚ) = Polynomial.C (m : ℚ) from rfl, Polynomial.coeff_C_mul]
  rw [hm_eq]
  change (m : ℚ) * p.coeff k = (pZ.map (Int.castRingHom ℚ)).coeff k
  rw [Polynomial.coeff_map, coeff_sum_monomial N cZ k]
  by_cases hk : k < N
  · rw [if_pos hk]
    have hdvd : (p.coeff k).den ∣ m := hdiv k (Finset.mem_range.mpr hk)
    have hden_ne : ((p.coeff k).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (p.coeff k).den_nz
    have hm_split : (m : ℚ) = ((m / (p.coeff k).den : ℕ) : ℚ) * ((p.coeff k).den : ℚ) := by
      exact_mod_cast (Nat.div_mul_cancel hdvd).symm
    have hcast : ((Int.castRingHom ℚ) (cZ k)) =
        ((m / (p.coeff k).den : ℕ) : ℚ) * ((p.coeff k).num : ℚ) := by
      change ((cZ k : ℤ) : ℚ) = _
      dsimp only [cZ]
      rw [Int.cast_mul, Int.cast_natCast]
    rw [hcast]
    calc (m : ℚ) * p.coeff k
        = (((m / (p.coeff k).den : ℕ) : ℚ) * ((p.coeff k).den : ℚ)) *
            (((p.coeff k).num : ℚ) / ((p.coeff k).den : ℚ)) := by
              rw [← hm_split, Rat.num_div_den (p.coeff k)]
      _ = ((m / (p.coeff k).den : ℕ) : ℚ) * ((p.coeff k).num : ℚ) := by
              field_simp [hden_ne]
  · rw [if_neg hk, RingHom.map_zero]
    have hk_gt : p.natDegree < k := by dsimp [N] at hk; omega
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hk_gt, mul_zero]

/-- Write any `x : RatFunc ℚ` as a ratio `iZK a / iZK b` with `b ≠ 0` in `ℤ[T]`. -/
lemma ratFunc_eq_div_iZK (x : RatFunc ℚ) :
    ∃ (a b : Polynomial ℤ), b ≠ 0 ∧ x * iZK b = iZK a := by
  obtain ⟨⟨numQ, denQ⟩, hsurj⟩ := IsLocalization.surj (nonZeroDivisors (Polynomial ℚ)) x
  dsimp only at hsurj
  have hdenQ_ne : (denQ : Polynomial ℚ) ≠ 0 := nonZeroDivisors.ne_zero denQ.2
  obtain ⟨m1, a1, hm1_pos, ha1⟩ := clear_den_polyQ numQ
  obtain ⟨m2, b1, hm2_pos, hb1⟩ := clear_den_polyQ (denQ : Polynomial ℚ)
  let a : Polynomial ℤ := (m2 : Polynomial ℤ) * a1
  let b : Polynomial ℤ := (m1 : Polynomial ℤ) * b1
  have hb_iZQ : iZQ b = ((m1 * m2 : ℕ) : Polynomial ℚ) * (denQ : Polynomial ℚ) := by
    have h1 : iZQ b = (m1 : Polynomial ℚ) * iZQ b1 := by
      dsimp [b, iZQ]
      simp
    rw [h1, ← hb1]
    push_cast
    ring
  have ha_iZQ : iZQ a = ((m1 * m2 : ℕ) : Polynomial ℚ) * numQ := by
    have h1 : iZQ a = (m2 : Polynomial ℚ) * iZQ a1 := by
      dsimp [a, iZQ]
      simp
    rw [h1, ← ha1]
    push_cast
    ring
  have hb_ne : b ≠ 0 := by
    intro hb0
    have h0 : iZQ b = 0 := by rw [hb0, map_zero]
    rw [hb_iZQ] at h0
    have hm12_pos : 0 < m1 * m2 := Nat.mul_pos hm1_pos hm2_pos
    have hm12_ne : ((m1 * m2 : ℕ) : Polynomial ℚ) ≠ 0 := by
      intro hm0
      have hc := congrArg (fun q : Polynomial ℚ => q.coeff 0) hm0
      simp only [Polynomial.coeff_natCast_ite, if_true, Polynomial.coeff_zero,
        Nat.cast_eq_zero] at hc
      omega
    exact mul_ne_zero hm12_ne hdenQ_ne h0
  refine ⟨a, b, hb_ne, ?_⟩
  change x * iQK (iZQ b) = iQK (iZQ a)
  rw [hb_iZQ, ha_iZQ, map_mul, map_mul]
  have hsurj' : x * iQK (denQ : Polynomial ℚ) = iQK numQ := hsurj
  calc x * (iQK ((m1 * m2 : ℕ) : Polynomial ℚ) * iQK (denQ : Polynomial ℚ))
      = iQK ((m1 * m2 : ℕ) : Polynomial ℚ) * (x * iQK (denQ : Polynomial ℚ)) := by ring
    _ = iQK ((m1 * m2 : ℕ) : Polynomial ℚ) * iQK numQ := by rw [hsurj']

/-- Clear denominators of any polynomial `u ∈ (RatFunc ℚ)[Y]`. -/
lemma clear_den_polyRatFunc (u : Polynomial (RatFunc ℚ)) :
    ∃ (D : Polynomial ℤ) (U : Polynomial (Polynomial ℤ)),
      D ≠ 0 ∧ Polynomial.C (iZK D) * u = U.map iZK := by
  classical
  let N := u.natDegree + 1
  choose aFn bFn hb_ne h_eq using fun (i : ℕ) => ratFunc_eq_div_iZK (u.coeff i)
  let D : Polynomial ℤ := ∏ i ∈ Finset.range N, bFn i
  have hD_ne : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hb_ne i
  let cU : ℕ → Polynomial ℤ := fun i =>
    aFn i * ∏ j ∈ (Finset.range N).erase i, bFn j
  let U : Polynomial (Polynomial ℤ) :=
    ∑ i ∈ Finset.range N, Polynomial.monomial i (cU i)
  refine ⟨D, U, hD_ne, ?_⟩
  ext k
  rw [Polynomial.coeff_C_mul, Polynomial.coeff_map, coeff_sum_monomial N cU k]
  by_cases hk : k < N
  · rw [if_pos hk]
    dsimp [cU]
    rw [map_mul]
    have hk_mem : k ∈ Finset.range N := Finset.mem_range.mpr hk
    have hD_split : D = bFn k * ∏ j ∈ (Finset.range N).erase k, bFn j :=
      (Finset.mul_prod_erase (Finset.range N) bFn hk_mem).symm
    rw [hD_split, map_mul]
    calc iZK (bFn k) * iZK (∏ j ∈ (Finset.range N).erase k, bFn j) * u.coeff k
        = (u.coeff k * iZK (bFn k)) * iZK (∏ j ∈ (Finset.range N).erase k, bFn j) := by ring
      _ = iZK (aFn k) * iZK (∏ j ∈ (Finset.range N).erase k, bFn j) := by rw [h_eq k]
  · rw [if_neg hk, map_zero]
    have hk_gt : u.natDegree < k := by dsimp [N] at hk; omega
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hk_gt, mul_zero]

/-- Clear denominators of a Bézout coprimality relation in `(RatFunc ℚ)[Y]` to obtain an identity
`U * P + V * A = C Δ` in `ℤ[T][Y]` with `0 ≠ Δ ∈ ℤ[T]`. -/
lemma clear_bezout_intPoly (P A : Polynomial (Polynomial ℤ))
    (hcop : IsCoprime (P.map iZK) (A.map iZK)) :
    ∃ (U V : Polynomial (Polynomial ℤ)) (Δ : Polynomial ℤ),
      Δ ≠ 0 ∧ U * P + V * A = Polynomial.C Δ := by
  rcases hcop with ⟨u, v, huv⟩
  obtain ⟨Du, U0, hDu, hU0⟩ := clear_den_polyRatFunc u
  obtain ⟨Dv, V0, hDv, hV0⟩ := clear_den_polyRatFunc v
  let Δ : Polynomial ℤ := Du * Dv
  let U : Polynomial (Polynomial ℤ) := Polynomial.C Dv * U0
  let V : Polynomial (Polynomial ℤ) := Polynomial.C Du * V0
  refine ⟨U, V, Δ, mul_ne_zero hDu hDv, ?_⟩
  apply Polynomial.map_injective iZK iZK_injective
  have hU_map : U.map iZK = Polynomial.C (iZK Δ) * u := by
    dsimp only [U, Δ]
    rw [Polynomial.map_mul, Polynomial.map_C, ← hU0, map_mul, Polynomial.C_mul]
    ring
  have hV_map : V.map iZK = Polynomial.C (iZK Δ) * v := by
    dsimp only [V, Δ]
    rw [Polynomial.map_mul, Polynomial.map_C, ← hV0, map_mul, Polynomial.C_mul]
    ring
  calc (U * P + V * A).map iZK
      = U.map iZK * P.map iZK + V.map iZK * A.map iZK := by
          rw [Polynomial.map_add, ← Polynomial.coe_mapRingHom iZK]
          simp only [map_mul, Polynomial.coe_mapRingHom]
    _ = Polynomial.C (iZK Δ) * (u * P.map iZK + v * A.map iZK) := by
          rw [hU_map, hV_map]; ring
    _ = (Polynomial.C Δ).map iZK := by
          rw [huv, mul_one, Polynomial.map_C]

/- ### Bivariate Evaluation and Partial Derivatives on `ℝ` -/

/-- Specialize the `T`-variable of `Q ∈ ℤ[T][Y]` at `t : ℝ`, producing a polynomial in `ℝ[Y]`. -/
noncomputable def specReal (Q : Polynomial (Polynomial ℤ)) (t : ℝ) : Polynomial ℝ :=
  Q.map (Polynomial.aeval t).toRingHom

/-- Evaluate `Q(T, Y) ∈ ℤ[T][Y]` at `(t, y) ∈ ℝ × ℝ`. -/
noncomputable def evalBiv (Q : Polynomial (Polynomial ℤ)) (t y : ℝ) : ℝ :=
  (specReal Q t).eval y

/-- Formal `Y`-partial derivative `∂_Y Q ∈ ℤ[T][Y]`. -/
noncomputable def pderivY (Q : Polynomial (Polynomial ℤ)) : Polynomial (Polynomial ℤ) :=
  Polynomial.derivative Q

/-- Formal `T`-partial derivative `∂_T Q ∈ ℤ[T][Y]`. -/
noncomputable def pderivT (Q : Polynomial (Polynomial ℤ)) : Polynomial (Polynomial ℤ) :=
  ∑ i ∈ Finset.range (Q.natDegree + 1),
    Polynomial.monomial i (Polynomial.derivative (Q.coeff i))

lemma evalBiv_C (p : Polynomial ℤ) (t y : ℝ) :
    evalBiv (Polynomial.C p) t y = Polynomial.aeval t p := by
  simp [evalBiv, specReal]

lemma evalBiv_X (t y : ℝ) :
    evalBiv Polynomial.X t y = y := by
  simp [evalBiv, specReal]

lemma evalBiv_add (P Q : Polynomial (Polynomial ℤ)) (t y : ℝ) :
    evalBiv (P + Q) t y = evalBiv P t y + evalBiv Q t y := by
  simp [evalBiv, specReal, Polynomial.map_add, Polynomial.eval_add]

lemma evalBiv_sub (P Q : Polynomial (Polynomial ℤ)) (t y : ℝ) :
    evalBiv (P - Q) t y = evalBiv P t y - evalBiv Q t y := by
  simp [evalBiv, specReal, Polynomial.map_sub, Polynomial.eval_sub]

lemma evalBiv_mul (P Q : Polynomial (Polynomial ℤ)) (t y : ℝ) :
    evalBiv (P * Q) t y = evalBiv P t y * evalBiv Q t y := by
  simp [evalBiv, specReal, Polynomial.map_mul, Polynomial.eval_mul]

lemma specReal_pderivY (Q : Polynomial (Polynomial ℤ)) (t : ℝ) :
    specReal (pderivY Q) t = Polynomial.derivative (specReal Q t) := by
  simp [specReal, pderivY, Polynomial.derivative_map]

lemma evalBiv_pderivY_eq (Q : Polynomial (Polynomial ℤ)) (t y : ℝ) :
    evalBiv (pderivY Q) t y = (Polynomial.derivative (specReal Q t)).eval y := by
  unfold evalBiv
  rw [specReal_pderivY]

lemma specReal_monic {Q : Polynomial (Polynomial ℤ)} (hQ : Q.Monic) (t : ℝ) :
    (specReal Q t).Monic :=
  hQ.map _

lemma specReal_natDegree {Q : Polynomial (Polynomial ℤ)} (hQ : Q.Monic) (t : ℝ) :
    (specReal Q t).natDegree = Q.natDegree :=
  hQ.natDegree_map _

lemma evalBiv_eq_sum (Q : Polynomial (Polynomial ℤ)) (t y : ℝ) :
    evalBiv Q t y =
      ∑ i ∈ Finset.range (Q.natDegree + 1), Polynomial.aeval t (Q.coeff i) * y ^ i := by
  unfold evalBiv specReal
  rw [Polynomial.eval_map, Polynomial.eval₂_eq_sum_range]
  rfl

lemma evalBiv_pderivT_eq_sum (Q : Polynomial (Polynomial ℤ)) (t y : ℝ) :
    evalBiv (pderivT Q) t y =
      ∑ i ∈ Finset.range (Q.natDegree + 1),
        Polynomial.aeval t (Polynomial.derivative (Q.coeff i)) * y ^ i := by
  have hdeg : (pderivT Q).natDegree < Q.natDegree + 1 := by
    unfold pderivT
    refine Nat.lt_succ_of_le (Polynomial.natDegree_sum_le_of_forall_le _ _ fun i hi => ?_)
    exact le_trans (Polynomial.natDegree_monomial_le (Polynomial.derivative (Q.coeff i)))
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
  unfold evalBiv specReal
  rw [Polynomial.eval_map, Polynomial.eval₂_eq_sum_range' (hn := hdeg)]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi_lt : i < Q.natDegree + 1 := Finset.mem_range.mp hi
  unfold pderivT
  rw [coeff_sum_monomial (Q.natDegree + 1) _ i, if_pos hi_lt]
  rfl

lemma evalBiv_int_eq (Q : Polynomial (Polynomial ℤ)) (t y : ℤ) :
    evalBiv Q (t : ℝ) (y : ℝ) = (((Q.map (Polynomial.evalRingHom t)).eval y : ℤ) : ℝ) := by
  rw [evalBiv_eq_sum]
  have hZ : (Q.map (Polynomial.evalRingHom t)).eval y =
      ∑ i ∈ Finset.range (Q.natDegree + 1), (Q.coeff i).eval t * y ^ i := by
    rw [Polynomial.eval_map, Polynomial.eval₂_eq_sum_range]
    rfl
  rw [hZ, Int.cast_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Int.cast_mul, Int.cast_pow]
  congr 1
  rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range, Polynomial.eval_eq_sum_range,
    Int.cast_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp

/-- Derivative of `t ↦ aeval t p` for `p ∈ ℤ[T]`. -/
lemma hasDerivAt_aeval_polyZ (p : Polynomial ℤ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => Polynomial.aeval s p)
      (Polynomial.aeval t (Polynomial.derivative p)) t := by
  let pR : Polynomial ℝ := p.map (Int.castRingHom ℝ)
  have heq : (fun s : ℝ => Polynomial.aeval s p) = fun s : ℝ => pR.eval s := by
    ext s
    simp [pR, Polynomial.aeval_def, Polynomial.eval_map]
  have hder : Polynomial.aeval t (Polynomial.derivative p) = (Polynomial.derivative pR).eval t := by
    simp [pR, Polynomial.derivative_map, Polynomial.aeval_def, Polynomial.eval_map]
  rw [heq, hder]
  exact pR.hasDerivAt t

/-- Partial derivative with respect to `t` of `t ↦ evalBiv Q t y₀` (`y₀` fixed). -/
lemma hasDerivAt_evalBiv_fst (Q : Polynomial (Polynomial ℤ)) (t₀ y₀ : ℝ) :
    HasDerivAt (fun t : ℝ => evalBiv Q t y₀) (evalBiv (pderivT Q) t₀ y₀) t₀ := by
  have hfun : (fun t : ℝ => evalBiv Q t y₀) =
      fun t : ℝ => ∑ i ∈ Finset.range (Q.natDegree + 1),
        Polynomial.aeval t (Q.coeff i) * y₀ ^ i := by
    ext t; exact evalBiv_eq_sum Q t y₀
  rw [hfun, evalBiv_pderivT_eq_sum]
  exact HasDerivAt.fun_sum fun i _ =>
    (hasDerivAt_aeval_polyZ (Q.coeff i) t₀).mul_const (y₀ ^ i)

/-- Bivariate chain rule for `t ↦ evalBiv Q t (y t)`. -/
lemma hasDerivAt_evalBiv (Q : Polynomial (Polynomial ℤ)) {y : ℝ → ℝ} {t₀ y' : ℝ}
    (hy : HasDerivAt y y' t₀) :
    HasDerivAt (fun t : ℝ => evalBiv Q t (y t))
      (evalBiv (pderivT Q) t₀ (y t₀) + evalBiv (pderivY Q) t₀ (y t₀) * y') t₀ := by
  have hfun : (fun t : ℝ => evalBiv Q t (y t)) =
      fun t : ℝ => ∑ i ∈ Finset.range (Q.natDegree + 1),
        Polynomial.aeval t (Q.coeff i) * (y t) ^ i := by
    ext t; exact evalBiv_eq_sum Q t (y t)
  have hY : evalBiv (pderivY Q) t₀ (y t₀) =
      ∑ i ∈ Finset.range (Q.natDegree + 1),
        Polynomial.aeval t₀ (Q.coeff i) * ((i : ℝ) * (y t₀) ^ (i - 1)) := by
    rw [evalBiv_pderivY_eq]
    have hp : (fun z : ℝ => (specReal Q t₀).eval z) =
        fun z : ℝ => ∑ i ∈ Finset.range (Q.natDegree + 1),
          Polynomial.aeval t₀ (Q.coeff i) * z ^ i := by
      ext z; exact evalBiv_eq_sum Q t₀ z
    have hd1 : HasDerivAt (fun z : ℝ => (specReal Q t₀).eval z)
        ((Polynomial.derivative (specReal Q t₀)).eval (y t₀)) (y t₀) :=
      (specReal Q t₀).hasDerivAt (y t₀)
    rw [hp] at hd1
    have hd2 : HasDerivAt
        (fun z : ℝ => ∑ i ∈ Finset.range (Q.natDegree + 1),
          Polynomial.aeval t₀ (Q.coeff i) * z ^ i)
        (∑ i ∈ Finset.range (Q.natDegree + 1),
          Polynomial.aeval t₀ (Q.coeff i) * ((i : ℝ) * (y t₀) ^ (i - 1))) (y t₀) := by
      refine HasDerivAt.fun_sum fun i _ => ?_
      simpa [mul_one] using ((hasDerivAt_id (y t₀)).pow i).const_mul
        (Polynomial.aeval t₀ (Q.coeff i))
    exact hd1.unique hd2
  rw [hfun, evalBiv_pderivT_eq_sum, hY, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine HasDerivAt.fun_sum fun i _ => ?_
  have h1 := hasDerivAt_aeval_polyZ (Q.coeff i) t₀
  have h2 : HasDerivAt (fun t : ℝ => (y t) ^ i) ((i : ℝ) * (y t₀) ^ (i - 1) * y') t₀ :=
    hy.pow i
  exact (h1.mul h2).congr_deriv (by ring)

lemma continuous_evalBiv_uncurry (Q : Polynomial (Polynomial ℤ)) :
    Continuous (fun p : ℝ × ℝ => evalBiv Q p.1 p.2) := by
  have hEq : (fun p : ℝ × ℝ => evalBiv Q p.1 p.2) =
      fun p : ℝ × ℝ => ∑ i ∈ Finset.range (Q.natDegree + 1),
        Polynomial.aeval p.1 (Q.coeff i) * p.2 ^ i := by
    ext p; exact evalBiv_eq_sum Q p.1 p.2
  rw [hEq]
  refine continuous_finsetSum _ fun i _ => ?_
  have hc1 : Continuous (fun t : ℝ => Polynomial.aeval t (Q.coeff i)) := by
    have : (fun t : ℝ => Polynomial.aeval t (Q.coeff i)) =
        fun t : ℝ => ((Q.coeff i).map (Int.castRingHom ℝ)).eval t := by
      ext t; simp [Polynomial.aeval_def, Polynomial.eval_map]
    rw [this]
    exact ((Q.coeff i).map (Int.castRingHom ℝ)).continuous
  exact (hc1.comp continuous_fst).mul (continuous_snd.pow i)

/- ### Cauchy Root Bounds for `ℤ[T]` and Monic `ℤ[T][Y]` -/

/-- A nonzero `p ∈ ℤ[T]` has no real roots beyond an explicit threshold `T_p ≥ 1`. -/
lemma polyZ_eventually_ne_zero {p : Polynomial ℤ} (hp : p ≠ 0) :
    ∃ T_p : ℝ, 1 ≤ T_p ∧ ∀ t : ℝ, T_p ≤ t → Polynomial.aeval t p ≠ 0 := by
  classical
  let pR : Polynomial ℝ := p.map (Int.castRingHom ℝ)
  have hpR_ne : pR ≠ 0 := fun h => hp (Polynomial.map_injective _ Int.cast_injective
    (by simpa [pR] using h))
  let S : Finset ℝ := pR.roots.toFinset
  let B : ℝ := Finset.sup' (insert (1 : ℝ) S) (Finset.insert_nonempty 1 S) id
  refine ⟨B + 1, ?_, ?_⟩
  · have h1 : (1 : ℝ) ≤ B := Finset.le_sup' id (Finset.mem_insert_self 1 S)
    linarith
  · intro t ht hzero
    have heval : pR.eval t = 0 := by
      simpa [pR, Polynomial.aeval_def, Polynomial.eval_map] using hzero
    have hmem : t ∈ S := by
      simp only [S, Multiset.mem_toFinset, Polynomial.mem_roots hpR_ne, Polynomial.IsRoot]
      exact heval
    have hle : t ≤ B := Finset.le_sup' id (Finset.mem_insert_of_mem hmem)
    linarith

/-- Polynomial growth bound `|aeval t p| ≤ C * t ^ p.natDegree` for `t ≥ 1`. -/
lemma polyZ_abs_le_pow (p : Polynomial ℤ) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 1 ≤ t → |Polynomial.aeval t p| ≤ C * t ^ p.natDegree := by
  let C : ℝ := 1 + ∑ i ∈ Finset.range (p.natDegree + 1), |(p.coeff i : ℝ)|
  have hC_pos : 0 < C := by
    have hnn : 0 ≤ ∑ i ∈ Finset.range (p.natDegree + 1), |(p.coeff i : ℝ)| :=
      Finset.sum_nonneg fun _ _ => abs_nonneg _
    linarith
  refine ⟨C, hC_pos, fun t ht => ?_⟩
  have ht_nn : (0 : ℝ) ≤ t := le_trans zero_le_one ht
  have heq : Polynomial.aeval t p =
      ∑ i ∈ Finset.range (p.natDegree + 1), (p.coeff i : ℝ) * t ^ i := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range]
    rfl
  rw [heq]
  calc |∑ i ∈ Finset.range (p.natDegree + 1), (p.coeff i : ℝ) * t ^ i|
      ≤ ∑ i ∈ Finset.range (p.natDegree + 1), |(p.coeff i : ℝ) * t ^ i| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i ∈ Finset.range (p.natDegree + 1), |(p.coeff i : ℝ)| * t ^ i := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [abs_mul, abs_of_nonneg (pow_nonneg ht_nn i)]
    _ ≤ ∑ i ∈ Finset.range (p.natDegree + 1), |(p.coeff i : ℝ)| * t ^ p.natDegree := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hi_le : i ≤ p.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht hi_le) (abs_nonneg _)
    _ = (∑ i ∈ Finset.range (p.natDegree + 1), |(p.coeff i : ℝ)|) * t ^ p.natDegree := by
        rw [← Finset.sum_mul]
    _ ≤ C * t ^ p.natDegree := by
        refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg ht_nn _)
        dsimp [C]; linarith

/-- Uniform polynomial root bound `|y| ≤ C₀ * t ^ M` for real roots `evalBiv Q t y = 0` (`t ≥ 1`)
of a monic polynomial `Q ∈ ℤ[T][Y]`. -/
lemma evalBiv_root_bound {Q : Polynomial (Polynomial ℤ)} (hQ_monic : Q.Monic) :
    ∃ (M : ℕ) (C₀ : ℝ), 0 < C₀ ∧
      ∀ t : ℝ, 1 ≤ t → ∀ y : ℝ, evalBiv Q t y = 0 → |y| ≤ C₀ * t ^ M := by
  classical
  let d := Q.natDegree
  let M : ℕ := (Finset.range d).sup fun i => (Q.coeff i).natDegree
  choose Cf hCf_pos hCf using fun (i : ℕ) => polyZ_abs_le_pow (Q.coeff i)
  let C₀ : ℝ := 1 + ∑ i ∈ Finset.range d, Cf i
  have hC₀_ge1 : 1 ≤ C₀ := by
    have : 0 ≤ ∑ i ∈ Finset.range d, Cf i :=
      Finset.sum_nonneg fun i _ => le_of_lt (hCf_pos i)
    dsimp [C₀]; linarith
  refine ⟨M, C₀, by linarith, fun t ht y hy => ?_⟩
  by_contra h_gt
  push Not at h_gt
  have ht_pow_ge1 : 1 ≤ t ^ M := one_le_pow₀ ht
  have hy_ge1 : 1 ≤ |y| := by
    calc (1 : ℝ) = 1 * 1 := by ring
      _ ≤ C₀ * t ^ M := mul_le_mul hC₀_ge1 ht_pow_ge1 zero_le_one (by linarith)
      _ ≤ |y| := le_of_lt h_gt
  have hy_pos : 0 < |y| := by linarith
  have hsplit : y ^ d = - ∑ i ∈ Finset.range d, Polynomial.aeval t (Q.coeff i) * y ^ i := by
    have hsum := evalBiv_eq_sum Q t y
    rw [hy, Finset.sum_range_succ] at hsum
    have hlead : Polynomial.aeval t (Q.coeff d) = 1 := by
      have : Q.coeff d = 1 := hQ_monic.coeff_natDegree
      rw [this, map_one]
    rw [hlead, one_mul] at hsum
    linarith
  rcases (by omega : d = 0 ∨ 1 ≤ d) with hd0 | hd1
  · rw [hd0] at hsplit; simp at hsplit
  · have habs_yd : |y| ^ d ≤ (∑ i ∈ Finset.range d, Cf i * t ^ M) * |y| ^ (d - 1) := by
      have h1 : |y| ^ d = |y ^ d| := (abs_pow y d).symm
      rw [h1, hsplit, abs_neg]
      calc |∑ i ∈ Finset.range d, Polynomial.aeval t (Q.coeff i) * y ^ i|
          ≤ ∑ i ∈ Finset.range d, |Polynomial.aeval t (Q.coeff i) * y ^ i| :=
            Finset.abs_sum_le_sum_abs _ _
        _ = ∑ i ∈ Finset.range d, |Polynomial.aeval t (Q.coeff i)| * |y| ^ i := by
            refine Finset.sum_congr rfl fun i _ => by rw [abs_mul, abs_pow]
        _ ≤ ∑ i ∈ Finset.range d, (Cf i * t ^ M) * |y| ^ (d - 1) := by
            refine Finset.sum_le_sum fun i hi => ?_
            have hdeg_le : (Q.coeff i).natDegree ≤ M :=
              Finset.le_sup (f := fun j => (Q.coeff j).natDegree) hi
            have hcoeff : |Polynomial.aeval t (Q.coeff i)| ≤ Cf i * t ^ M :=
              le_trans (hCf i t ht)
                (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht hdeg_le) (le_of_lt (hCf_pos i)))
            have hi_lt : i < d := Finset.mem_range.mp hi
            have hypow : |y| ^ i ≤ |y| ^ (d - 1) :=
              pow_le_pow_right₀ hy_ge1 (by omega)
            exact mul_le_mul hcoeff hypow (pow_nonneg (abs_nonneg y) i)
              (mul_nonneg (le_of_lt (hCf_pos i)) (pow_nonneg (le_trans zero_le_one ht) M))
        _ = (∑ i ∈ Finset.range d, Cf i * t ^ M) * |y| ^ (d - 1) := by
            rw [← Finset.sum_mul]
    have hpow_split : |y| ^ d = |y| * |y| ^ (d - 1) := by
      conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ']
    rw [hpow_split] at habs_yd
    have hyd1_pos : 0 < |y| ^ (d - 1) := pow_pos hy_pos _
    have hy_le : |y| ≤ ∑ i ∈ Finset.range d, Cf i * t ^ M :=
      le_of_mul_le_mul_right habs_yd hyd1_pos
    rw [← Finset.sum_mul] at hy_le
    have hlt : (∑ i ∈ Finset.range d, Cf i) * t ^ M < C₀ * t ^ M := by
      refine mul_lt_mul_of_pos_right ?_ (by positivity)
      dsimp [C₀]; linarith
    linarith

/- ### 1D Real Implicit Function Theorem and Global Sorted Root Branches -/

/-- Elementary 1D Real Implicit Function Theorem for a bivariate polynomial `Q(t, y) = 0` at a
simple real root `(t₀, y₀)` (`evalBiv (pderivY Q) t₀ y₀ ≠ 0`). -/
lemma local_implicit_root (Q : Polynomial (Polynomial ℤ)) (t₀ y₀ : ℝ)
    (hroot : evalBiv Q t₀ y₀ = 0) (hsep : evalBiv (pderivY Q) t₀ y₀ ≠ 0) :
    ∀ ε_max : ℝ, 0 < ε_max →
      ∃ (δ ε : ℝ) (η : ℝ → ℝ), 0 < δ ∧ 0 < ε ∧ ε ≤ ε_max ∧
        η t₀ = y₀ ∧
        (∀ t, |t - t₀| < δ → η t ∈ Set.Icc (y₀ - ε) (y₀ + ε) ∧ evalBiv Q t (η t) = 0) ∧
        (∀ t, |t - t₀| < δ → ∀ y ∈ Set.Icc (y₀ - ε) (y₀ + ε), evalBiv Q t y = 0 → y = η t) ∧
        HasDerivAt η (- evalBiv (pderivT Q) t₀ y₀ / evalBiv (pderivY Q) t₀ y₀) t₀ := by
  intro ε_max hε_max
  let m0 : ℝ := |evalBiv (pderivY Q) t₀ y₀| / 2
  have hm0_pos : 0 < m0 := div_pos (abs_pos.mpr hsep) two_pos
  have hcontY : ContinuousAt (fun p : ℝ × ℝ => evalBiv (pderivY Q) p.1 p.2) (t₀, y₀) :=
    (continuous_evalBiv_uncurry (pderivY Q)).continuousAt
  rw [Metric.continuousAt_iff] at hcontY
  obtain ⟨r1, hr1_pos, hr1⟩ := hcontY m0 hm0_pos
  let ε : ℝ := min ε_max (r1 / 2)
  have hε_pos : 0 < ε := lt_min hε_max (half_pos hr1_pos)
  have hε_le_max : ε ≤ ε_max := min_le_left _ _
  have hε_lt_r1 : ε < r1 := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hr1_pos)
  have hbox_QY : ∀ t y : ℝ, |t - t₀| ≤ ε → y ∈ Set.Icc (y₀ - ε) (y₀ + ε) →
      |evalBiv (pderivY Q) t y - evalBiv (pderivY Q) t₀ y₀| < m0 := by
    intro t y ht hy
    have hdist : dist (t, y) (t₀, y₀) < r1 := by
      rw [Prod.dist_eq, max_lt_iff]
      have hy_abs : |y - y₀| ≤ ε := abs_sub_le_iff.mpr ⟨by linarith [hy.2], by linarith [hy.1]⟩
      exact ⟨lt_of_le_of_lt ht hε_lt_r1, lt_of_le_of_lt hy_abs hε_lt_r1⟩
    exact hr1 hdist
  have hderiv_y : ∀ (t z : ℝ),
      HasDerivAt (fun y => evalBiv Q t y) (evalBiv (pderivY Q) t z) z := by
    intro t z
    rw [evalBiv_pderivY_eq]
    exact (specReal Q t).hasDerivAt z
  have hLip_lower : ∀ t : ℝ, |t - t₀| ≤ ε →
      ∀ y₁ ∈ Set.Icc (y₀ - ε) (y₀ + ε), ∀ y₂ ∈ Set.Icc (y₀ - ε) (y₀ + ε),
        m0 * |y₂ - y₁| ≤ |evalBiv Q t y₂ - evalBiv Q t y₁| := by
    intro t ht y₁ hy₁ y₂ hy₂
    wlog hle : y₁ ≤ y₂ generalizing y₁ y₂
    · rw [abs_sub_comm y₂ y₁, abs_sub_comm (evalBiv Q t y₂)]
      exact this y₂ hy₂ y₁ hy₁ (le_of_not_ge hle)
    rcases eq_or_lt_of_le hle with rfl | hlt
    · simp
    · have hcont : ContinuousOn (fun y => evalBiv Q t y) (Set.Icc y₁ y₂) :=
        (specReal Q t).continuous.continuousOn
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope _ _ hlt hcont
        (fun z _ => hderiv_y t z)
      have hc_box : c ∈ Set.Icc (y₀ - ε) (y₀ + ε) :=
        ⟨le_trans hy₁.1 (le_of_lt hc.1), le_trans (le_of_lt hc.2) hy₂.2⟩
      have hc_QY := hbox_QY t c ht hc_box
      have hc_abs : m0 ≤ |evalBiv (pderivY Q) t c| := by
        have htri := abs_sub_abs_le_abs_sub (evalBiv (pderivY Q) t₀ y₀) (evalBiv (pderivY Q) t c)
        rw [abs_sub_comm] at htri
        have hm0_def : m0 = |evalBiv (pderivY Q) t₀ y₀| / 2 := rfl
        linarith
      have hdiff_pos : 0 < y₂ - y₁ := sub_pos.mpr hlt
      have heq_mul : evalBiv Q t y₂ - evalBiv Q t y₁ = evalBiv (pderivY Q) t c * (y₂ - y₁) :=
        ((eq_div_iff (ne_of_gt hdiff_pos)).mp hslope).symm
      rw [heq_mul, abs_mul, abs_of_pos hdiff_pos]
      exact mul_le_mul_of_nonneg_right hc_abs (le_of_lt hdiff_pos)
  have h_end_opp : evalBiv Q t₀ (y₀ - ε) * evalBiv Q t₀ (y₀ + ε) < 0 := by
    obtain ⟨c1, hc1, hs1⟩ := exists_hasDerivAt_eq_slope (fun y => evalBiv Q t₀ y)
      (fun y => evalBiv (pderivY Q) t₀ y) (by linarith : y₀ - ε < y₀)
      (specReal Q t₀).continuous.continuousOn (fun z _ => hderiv_y t₀ z)
    obtain ⟨c2, hc2, hs2⟩ := exists_hasDerivAt_eq_slope (fun y => evalBiv Q t₀ y)
      (fun y => evalBiv (pderivY Q) t₀ y) (by linarith : y₀ < y₀ + ε)
      (specReal Q t₀).continuous.continuousOn (fun z _ => hderiv_y t₀ z)
    have hc1_QY := hbox_QY t₀ c1 (by simp [le_of_lt hε_pos]) ⟨le_of_lt hc1.1, by linarith [hc1.2]⟩
    have hc2_QY := hbox_QY t₀ c2 (by simp [le_of_lt hε_pos]) ⟨by linarith [hc2.1], le_of_lt hc2.2⟩
    have he1 : evalBiv Q t₀ (y₀ - ε) = - (evalBiv (pderivY Q) t₀ c1 * ε) := by
      have hmul := (eq_div_iff (by linarith : y₀ - (y₀ - ε) ≠ 0)).mp hs1
      linarith [hroot]
    have he2 : evalBiv Q t₀ (y₀ + ε) = evalBiv (pderivY Q) t₀ c2 * ε := by
      have hmul := (eq_div_iff (by linarith : y₀ + ε - y₀ ≠ 0)).mp hs2
      linarith [hroot]
    rw [he1, he2]
    rcases lt_or_gt_of_ne hsep with hneg | hpos
    · have h0_eq : m0 = - evalBiv (pderivY Q) t₀ y₀ / 2 := by
        show |evalBiv (pderivY Q) t₀ y₀| / 2 = _
        rw [abs_of_neg hneg]
      have hc1_neg : evalBiv (pderivY Q) t₀ c1 < 0 := by rw [abs_lt] at hc1_QY; linarith
      have hc2_neg : evalBiv (pderivY Q) t₀ c2 < 0 := by rw [abs_lt] at hc2_QY; linarith
      exact mul_neg_of_pos_of_neg (by nlinarith) (by nlinarith)
    · have h0_eq : m0 = evalBiv (pderivY Q) t₀ y₀ / 2 := by
        show |evalBiv (pderivY Q) t₀ y₀| / 2 = _
        rw [abs_of_pos hpos]
      have hc1_pos : 0 < evalBiv (pderivY Q) t₀ c1 := by rw [abs_lt] at hc1_QY; linarith
      have hc2_pos : 0 < evalBiv (pderivY Q) t₀ c2 := by rw [abs_lt] at hc2_QY; linarith
      exact mul_neg_of_neg_of_pos (by nlinarith) (by nlinarith)
  have hcont_prod : ContinuousAt
      (fun t : ℝ => evalBiv Q t (y₀ - ε) * evalBiv Q t (y₀ + ε)) t₀ := by
    have hcL : Continuous (fun t : ℝ => evalBiv Q t (y₀ - ε)) :=
      (continuous_evalBiv_uncurry Q).comp (continuous_id.prodMk continuous_const)
    have hcR : Continuous (fun t : ℝ => evalBiv Q t (y₀ + ε)) :=
      (continuous_evalBiv_uncurry Q).comp (continuous_id.prodMk continuous_const)
    exact (hcL.mul hcR).continuousAt
  rw [Metric.continuousAt_iff] at hcont_prod
  let gap : ℝ := - (evalBiv Q t₀ (y₀ - ε) * evalBiv Q t₀ (y₀ + ε)) / 2
  have hgap_pos : 0 < gap := by show 0 < - _ / 2; linarith
  obtain ⟨δ1, hδ1_pos, hδ1⟩ := hcont_prod gap hgap_pos
  let δ : ℝ := min ε δ1
  have hδ_pos : 0 < δ := lt_min hε_pos hδ1_pos
  have hexists_root : ∀ t : ℝ, |t - t₀| < δ →
      ∃ y ∈ Set.Icc (y₀ - ε) (y₀ + ε), evalBiv Q t y = 0 := by
    intro t ht
    have ht_δ1 : dist t t₀ < δ1 := lt_of_lt_of_le ht (min_le_right _ _)
    have hclose := hδ1 ht_δ1
    rw [Real.dist_eq, abs_lt] at hclose
    have hgap_def : gap = - (evalBiv Q t₀ (y₀ - ε) * evalBiv Q t₀ (y₀ + ε)) / 2 := rfl
    have hprod_neg : evalBiv Q t (y₀ - ε) * evalBiv Q t (y₀ + ε) < 0 := by linarith
    have hab : y₀ - ε ≤ y₀ + ε := by linarith
    have hcont_y : ContinuousOn (fun y => evalBiv Q t y) (Set.Icc (y₀ - ε) (y₀ + ε)) :=
      (specReal Q t).continuous.continuousOn
    have hL_ne : evalBiv Q t (y₀ - ε) ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at hprod_neg
      exact lt_irrefl 0 hprod_neg
    rcases lt_or_gt_of_ne hL_ne with hL_neg | hL_pos
    · have hR_pos : 0 < evalBiv Q t (y₀ + ε) :=
        pos_of_mul_neg_right hprod_neg (le_of_lt hL_neg)
      obtain ⟨y, hy_mem, hy_eq⟩ := intermediate_value_Icc hab hcont_y
        ⟨le_of_lt hL_neg, le_of_lt hR_pos⟩
      exact ⟨y, hy_mem, hy_eq⟩
    · have hR_neg : evalBiv Q t (y₀ + ε) < 0 :=
        neg_of_mul_neg_right hprod_neg (le_of_lt hL_pos)
      obtain ⟨y, hy_mem, hy_eq⟩ := intermediate_value_Icc' hab hcont_y
        ⟨le_of_lt hR_neg, le_of_lt hL_pos⟩
      exact ⟨y, hy_mem, hy_eq⟩
  -- Opaquify `η` via existential elimination so unification never unfolds `Classical.choose`!
  obtain ⟨η, hη_spec⟩ : ∃ η : ℝ → ℝ,
      ∀ t, |t - t₀| < δ → η t ∈ Set.Icc (y₀ - ε) (y₀ + ε) ∧ evalBiv Q t (η t) = 0 := by
    classical
    refine ⟨fun t => if ht : |t - t₀| < δ then (hexists_root t ht).choose else y₀, ?_⟩
    intro t ht
    dsimp only
    rw [dif_pos ht]
    exact (hexists_root t ht).choose_spec
  have hη_uniq : ∀ t, |t - t₀| < δ →
      ∀ y ∈ Set.Icc (y₀ - ε) (y₀ + ε), evalBiv Q t y = 0 → y = η t := by
    intro t ht y hy hy_zero
    have ht_ε : |t - t₀| ≤ ε := le_of_lt (lt_of_lt_of_le ht (min_le_left _ _))
    obtain ⟨hη_mem, hη_zero⟩ := hη_spec t ht
    have hlip := hLip_lower t ht_ε (η t) hη_mem y hy
    rw [hy_zero, hη_zero, sub_self, abs_zero] at hlip
    have h0 : |y - η t| ≤ 0 := nonpos_of_mul_nonpos_right hlip hm0_pos
    exact sub_eq_zero.mp (abs_nonpos_iff.mp h0)
  have hη_t₀ : η t₀ = y₀ := by
    have ht0 : |t₀ - t₀| < δ := by simpa using hδ_pos
    exact (hη_uniq t₀ ht0 y₀ ⟨by linarith, by linarith⟩ hroot).symm
  have hLip_t : ∃ K_T : ℝ, 0 < K_T ∧ ∀ t, |t - t₀| < δ → |η t - y₀| ≤ K_T * |t - t₀| := by
    have hcontT : ContinuousOn (fun s : ℝ => |evalBiv (pderivT Q) s y₀|)
        (Set.Icc (t₀ - δ) (t₀ + δ)) :=
      ((continuous_evalBiv_uncurry (pderivT Q)).comp
        (continuous_id.prodMk continuous_const)).abs.continuousOn
    obtain ⟨s_max, _, hs_max⟩ := isCompact_Icc.exists_isMaxOn
      (Set.nonempty_Icc.mpr (by linarith : t₀ - δ ≤ t₀ + δ)) hcontT
    let M_T : ℝ := |evalBiv (pderivT Q) s_max y₀| + 1
    have hMT_pos : 0 < M_T := by
      have : 0 ≤ |evalBiv (pderivT Q) s_max y₀| := abs_nonneg _
      show 0 < |evalBiv (pderivT Q) s_max y₀| + 1; linarith
    refine ⟨M_T / m0, div_pos hMT_pos hm0_pos, fun t ht => ?_⟩
    have ht_ε : |t - t₀| ≤ ε := le_of_lt (lt_of_lt_of_le ht (min_le_left _ _))
    obtain ⟨hη_mem, hη_zero⟩ := hη_spec t ht
    have hy0_mem : y₀ ∈ Set.Icc (y₀ - ε) (y₀ + ε) := ⟨by linarith, by linarith⟩
    have hlower := hLip_lower t ht_ε y₀ hy0_mem (η t) hη_mem
    rw [hη_zero, zero_sub, abs_neg] at hlower
    have hupper : |evalBiv Q t y₀| ≤ M_T * |t - t₀| := by
      rcases eq_or_ne t t₀ with rfl | hne
      · simp [hroot]
      · rcases lt_or_gt_of_ne hne with hlt | hgt
        · obtain ⟨s, hs, hsl⟩ := exists_hasDerivAt_eq_slope (fun u => evalBiv Q u y₀)
            (fun u => evalBiv (pderivT Q) u y₀) hlt
            ((continuous_evalBiv_uncurry Q).comp
              (continuous_id.prodMk continuous_const)).continuousOn
            (fun u _ => hasDerivAt_evalBiv_fst Q u y₀)
          have hs_mem : s ∈ Set.Icc (t₀ - δ) (t₀ + δ) := by
            rw [abs_lt] at ht
            exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
          have hs_le : |evalBiv (pderivT Q) s y₀| ≤ M_T := by
            have h1 : |evalBiv (pderivT Q) s y₀| ≤ |evalBiv (pderivT Q) s_max y₀| :=
              isMaxOn_iff.mp hs_max s hs_mem
            show _ ≤ |evalBiv (pderivT Q) s_max y₀| + 1; linarith
          have heq : evalBiv Q t y₀ = - (evalBiv (pderivT Q) s y₀ * (t₀ - t)) := by
            have hmul := (eq_div_iff (sub_ne_zero.mpr (ne_of_gt hlt))).mp hsl
            linarith [hroot]
          have habs_t : |t - t₀| = t₀ - t := by
            rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hlt)]
          rw [heq, habs_t, abs_neg, abs_mul, abs_of_pos (sub_pos.mpr hlt)]
          exact mul_le_mul_of_nonneg_right hs_le (le_of_lt (sub_pos.mpr hlt))
        · obtain ⟨s, hs, hsl⟩ := exists_hasDerivAt_eq_slope (fun u => evalBiv Q u y₀)
            (fun u => evalBiv (pderivT Q) u y₀) hgt
            ((continuous_evalBiv_uncurry Q).comp
              (continuous_id.prodMk continuous_const)).continuousOn
            (fun u _ => hasDerivAt_evalBiv_fst Q u y₀)
          have hs_mem : s ∈ Set.Icc (t₀ - δ) (t₀ + δ) := by
            rw [abs_lt] at ht
            exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
          have hs_le : |evalBiv (pderivT Q) s y₀| ≤ M_T := by
            have h1 : |evalBiv (pderivT Q) s y₀| ≤ |evalBiv (pderivT Q) s_max y₀| :=
              isMaxOn_iff.mp hs_max s hs_mem
            show _ ≤ |evalBiv (pderivT Q) s_max y₀| + 1; linarith
          have heq : evalBiv Q t y₀ = evalBiv (pderivT Q) s y₀ * (t - t₀) := by
            have hmul := (eq_div_iff (sub_ne_zero.mpr (ne_of_gt hgt))).mp hsl
            linarith [hroot]
          rw [heq, abs_mul, abs_of_pos (sub_pos.mpr hgt)]
          exact mul_le_mul_of_nonneg_right hs_le (le_of_lt (sub_pos.mpr hgt))
    have hcomb : m0 * |η t - y₀| ≤ M_T * |t - t₀| := le_trans hlower hupper
    rw [div_mul_eq_mul_div, le_div_iff₀ hm0_pos, mul_comm]
    exact hcomb
  have hη_deriv : HasDerivAt η (- evalBiv (pderivT Q) t₀ y₀ / evalBiv (pderivY Q) t₀ y₀) t₀ := by
    rw [hasDerivAt_iff_tendsto_slope]
    obtain ⟨K_T, hKT_pos, hKT⟩ := hLip_t
    have hMVT_pair : ∀ t : ℝ, |t - t₀| < δ → t ≠ t₀ →
        ∃ (ξt ξy : ℝ), |ξt - t₀| ≤ |t - t₀| ∧ |ξy - y₀| ≤ |η t - y₀| ∧
          evalBiv (pderivY Q) t ξy ≠ 0 ∧
          slope η t₀ t = - evalBiv (pderivT Q) ξt y₀ / evalBiv (pderivY Q) t ξy := by
      intro t ht hne
      obtain ⟨hη_mem, hη_zero⟩ := hη_spec t ht
      have ht_ε : |t - t₀| ≤ ε := le_of_lt (lt_of_lt_of_le ht (min_le_left _ _))
      have hex_t : ∃ ξt, |ξt - t₀| ≤ |t - t₀| ∧
          evalBiv Q t y₀ - evalBiv Q t₀ y₀ = evalBiv (pderivT Q) ξt y₀ * (t - t₀) := by
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · obtain ⟨s, hs, hsl⟩ := exists_hasDerivAt_eq_slope (fun u => evalBiv Q u y₀)
            (fun u => evalBiv (pderivT Q) u y₀) hlt
            ((continuous_evalBiv_uncurry Q).comp
              (continuous_id.prodMk continuous_const)).continuousOn
            (fun u _ => hasDerivAt_evalBiv_fst Q u y₀)
          refine ⟨s, ?_, ?_⟩
          · rw [abs_of_neg (sub_neg.mpr hs.2), abs_of_neg (sub_neg.mpr hlt)]
            linarith [hs.1]
          · have hmul := (eq_div_iff (sub_ne_zero.mpr (ne_of_gt hlt))).mp hsl
            linarith
        · obtain ⟨s, hs, hsl⟩ := exists_hasDerivAt_eq_slope (fun u => evalBiv Q u y₀)
            (fun u => evalBiv (pderivT Q) u y₀) hgt
            ((continuous_evalBiv_uncurry Q).comp
              (continuous_id.prodMk continuous_const)).continuousOn
            (fun u _ => hasDerivAt_evalBiv_fst Q u y₀)
          refine ⟨s, ?_, ?_⟩
          · rw [abs_of_pos (sub_pos.mpr hs.1), abs_of_pos (sub_pos.mpr hgt)]
            linarith [hs.2]
          · exact ((eq_div_iff (sub_ne_zero.mpr (ne_of_gt hgt))).mp hsl).symm
      have hex_y : ∃ ξy, |ξy - y₀| ≤ |η t - y₀| ∧
          ξy ∈ Set.Icc (y₀ - ε) (y₀ + ε) ∧
          evalBiv Q t (η t) - evalBiv Q t y₀ = evalBiv (pderivY Q) t ξy * (η t - y₀) := by
        rcases eq_or_ne (η t) y₀ with hEqY | hneY
        · refine ⟨y₀, by simp, ⟨by linarith, by linarith⟩, by simp [hEqY]⟩
        · rcases lt_or_gt_of_ne hneY with hltY | hgtY
          · obtain ⟨c, hc, hsl⟩ := exists_hasDerivAt_eq_slope (fun y => evalBiv Q t y)
              (fun y => evalBiv (pderivY Q) t y) hltY (specReal Q t).continuous.continuousOn
              (fun z _ => hderiv_y t z)
            refine ⟨c, ?_, ⟨le_trans hη_mem.1 (le_of_lt hc.1), by linarith [hc.2]⟩, ?_⟩
            · rw [abs_of_neg (sub_neg.mpr hc.2), abs_of_neg (sub_neg.mpr hltY)]
              linarith [hc.1]
            · have hmul := (eq_div_iff (sub_ne_zero.mpr (ne_of_gt hltY))).mp hsl
              linarith
          · obtain ⟨c, hc, hsl⟩ := exists_hasDerivAt_eq_slope (fun y => evalBiv Q t y)
              (fun y => evalBiv (pderivY Q) t y) hgtY (specReal Q t).continuous.continuousOn
              (fun z _ => hderiv_y t z)
            refine ⟨c, ?_, ⟨by linarith [hc.1], le_trans (le_of_lt hc.2) hη_mem.2⟩, ?_⟩
            · rw [abs_of_pos (sub_pos.mpr hc.1), abs_of_pos (sub_pos.mpr hgtY)]
              linarith [hc.2]
            · exact ((eq_div_iff (sub_ne_zero.mpr (ne_of_gt hgtY))).mp hsl).symm
      obtain ⟨ξt, hξt, heqt⟩ := hex_t
      obtain ⟨ξy, hξy, hξy_box, heqy⟩ := hex_y
      have hQY_ne : evalBiv (pderivY Q) t ξy ≠ 0 := by
        intro h0
        have hclose := hbox_QY t ξy ht_ε hξy_box
        rw [h0, zero_sub, abs_neg] at hclose
        have hm0_def : m0 = |evalBiv (pderivY Q) t₀ y₀| / 2 := rfl
        linarith [abs_pos.mpr hsep]
      refine ⟨ξt, ξy, hξt, hξy, hQY_ne, ?_⟩
      have hsum : evalBiv (pderivY Q) t ξy * (η t - y₀) +
          evalBiv (pderivT Q) ξt y₀ * (t - t₀) = 0 := by
        linarith [heqt, heqy, hroot, hη_zero]
      rw [slope_def_field, hη_t₀]
      have hne_t : t - t₀ ≠ 0 := sub_ne_zero.mpr hne
      field_simp [hne_t, hQY_ne]
      linarith
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε_lim hε_lim
    let F_lim : ℝ × ℝ × ℝ → ℝ :=
      fun p => - evalBiv (pderivT Q) p.1 y₀ / evalBiv (pderivY Q) p.2.1 p.2.2
    have hF_cont : ContinuousAt F_lim (t₀, t₀, y₀) := by
      have hc1 : ContinuousAt (fun p : ℝ × ℝ × ℝ => - evalBiv (pderivT Q) p.1 y₀) (t₀, t₀, y₀) :=
        (((continuous_evalBiv_uncurry (pderivT Q)).comp
          (continuous_fst.prodMk continuous_const)).neg).continuousAt
      have hc2 : ContinuousAt (fun p : ℝ × ℝ × ℝ => evalBiv (pderivY Q) p.2.1 p.2.2)
          (t₀, t₀, y₀) :=
        ((continuous_evalBiv_uncurry (pderivY Q)).comp continuous_snd).continuousAt
      exact hc1.div hc2 hsep
    rw [Metric.continuousAt_iff] at hF_cont
    obtain ⟨rF, hrF_pos, hrF⟩ := hF_cont ε_lim hε_lim
    let δ_lim : ℝ := min δ (min (rF / 2) ((rF / 2) / K_T))
    have hδ_lim_pos : 0 < δ_lim :=
      lt_min hδ_pos (lt_min (half_pos hrF_pos) (div_pos (half_pos hrF_pos) hKT_pos))
    refine ⟨δ_lim, hδ_lim_pos, fun t ht_ne ht_dist => ?_⟩
    have hne : t ≠ t₀ := Set.mem_compl_singleton_iff.mp ht_ne
    rw [Real.dist_eq] at ht_dist
    have ht_δ : |t - t₀| < δ := lt_of_lt_of_le ht_dist (min_le_left _ _)
    have ht_rF : |t - t₀| < rF / 2 :=
      lt_of_lt_of_le ht_dist (le_trans (min_le_right _ _) (min_le_left _ _))
    have ht_KT : |t - t₀| < (rF / 2) / K_T :=
      lt_of_lt_of_le ht_dist (le_trans (min_le_right _ _) (min_le_right _ _))
    obtain ⟨ξt, ξy, hξt, hξy, _, hslope_eq⟩ := hMVT_pair t ht_δ hne
    rw [hslope_eq]
    have hdist_triple : dist (ξt, t, ξy) (t₀, t₀, y₀) < rF := by
      rw [Prod.dist_eq, max_lt_iff, Prod.dist_eq, max_lt_iff]
      refine ⟨?_, ?_, ?_⟩
      · rw [Real.dist_eq]; exact lt_of_le_of_lt hξt (lt_trans ht_rF (half_lt_self hrF_pos))
      · rw [Real.dist_eq]; exact lt_trans ht_rF (half_lt_self hrF_pos)
      · rw [Real.dist_eq]
        have h1 : |η t - y₀| < rF / 2 := by
          calc |η t - y₀| ≤ K_T * |t - t₀| := hKT t ht_δ
            _ < K_T * ((rF / 2) / K_T) := mul_lt_mul_of_pos_left ht_KT hKT_pos
            _ = rF / 2 := mul_div_cancel₀ _ (ne_of_gt hKT_pos)
        exact lt_trans (lt_of_le_of_lt hξy h1) (half_lt_self hrF_pos)
    have hgoal_eq := @hrF (ξt, t, ξy) hdist_triple
    exact hgoal_eq
  exact ⟨δ, ε, η, hδ_pos, hε_pos, hε_le_max, hη_t₀, hη_spec, hη_uniq, hη_deriv⟩

/-- Real root finset of `Q(t, ·)` for a monic polynomial `Q ∈ ℤ[T][Y]`. -/
noncomputable def realRootFinset (Q : Polynomial (Polynomial ℤ)) (t : ℝ) : Finset ℝ :=
  (specReal Q t).roots.toFinset

lemma mem_realRootFinset_iff {Q : Polynomial (Polynomial ℤ)} (hQ_monic : Q.Monic)
    (t y : ℝ) : y ∈ realRootFinset Q t ↔ evalBiv Q t y = 0 := by
  have hne : specReal Q t ≠ 0 := (specReal_monic hQ_monic t).ne_zero
  simp [realRootFinset, Polynomial.mem_roots hne, Polynomial.IsRoot, evalBiv]

lemma card_realRootFinset_le {Q : Polynomial (Polynomial ℤ)} (hQ_monic : Q.Monic) (t : ℝ) :
    (realRootFinset Q t).card ≤ Q.natDegree := by
  calc (realRootFinset Q t).card
      ≤ (specReal Q t).roots.card := Multiset.toFinset_card_le _
    _ ≤ (specReal Q t).natDegree := Polynomial.card_roots' _
    _ = Q.natDegree := specReal_natDegree hQ_monic t

/-- Local constancy of the real root count and local `C¹` identification of the sorted branches
around any point `t₀` where all real roots of `Q(t₀, ·)` are simple. -/
lemma local_roots_card_and_branches {Q : Polynomial (Polynomial ℤ)} (hQ_monic : Q.Monic)
    (t₀ : ℝ)
    (hsep : ∀ y : ℝ, evalBiv Q t₀ y = 0 → evalBiv (pderivY Q) t₀ y ≠ 0) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ ≤ 1 ∧
      (∀ t : ℝ, |t - t₀| < δ₀ → (realRootFinset Q t).card = (realRootFinset Q t₀).card) ∧
      ∀ (r : ℕ) (_ : (realRootFinset Q t₀).card = r) (i : Fin r)
        (branch : ℝ → ℝ),
        (∀ t : ℝ, |t - t₀| < δ₀ →
          ∃ hr : (realRootFinset Q t).card = r,
            branch t = (realRootFinset Q t).orderEmbOfFin hr i) →
        HasDerivAt branch
          (- evalBiv (pderivT Q) t₀ (branch t₀) / evalBiv (pderivY Q) t₀ (branch t₀)) t₀ := by
  classical
  let S₀ : Finset ℝ := realRootFinset Q t₀
  let r₀ : ℕ := S₀.card
  let y₀ : Fin r₀ → ℝ := fun i => S₀.orderEmbOfFin rfl i
  let PairSet : Finset (Fin r₀ × Fin r₀) :=
    Finset.univ.filter fun p : Fin r₀ × Fin r₀ => p.1 < p.2
  let ε_sep : ℝ :=
    if hP : PairSet.Nonempty then
      (PairSet.inf' hP fun p => y₀ p.2 - y₀ p.1) / 3
    else 1
  have hε_sep_pos : 0 < ε_sep := by
    dsimp only [ε_sep]
    split_ifs with hP
    · refine div_pos ?_ (by norm_num)
      rw [Finset.lt_inf'_iff]
      intro p hp
      have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
      exact sub_pos.mpr ((S₀.orderEmbOfFin rfl).strictMono hlt)
    · exact zero_lt_one
  have hy₀_root : ∀ i : Fin r₀, evalBiv Q t₀ (y₀ i) = 0 := fun i =>
    (mem_realRootFinset_iff hQ_monic t₀ (y₀ i)).mp (S₀.orderEmbOfFin_mem rfl i)
  choose δFn εFn ηFn hδ_pos hε_pos hε_le hη_t₀ hη_spec hη_uniq hη_deriv using
    fun (i : Fin r₀) => local_implicit_root Q t₀ (y₀ i) (hy₀_root i)
      (hsep (y₀ i) (hy₀_root i)) ε_sep hε_sep_pos
  -- Uniform root bound `|y| ≤ B` on `[t₀ - 1, t₀ + 1]` via `polyZ_abs_le_pow`:
  choose Cf hCf_pos hCf using fun (k : ℕ) => polyZ_abs_le_pow (Q.coeff k)
  let T_loc : ℝ := max 1 (|t₀| + 1)
  have hT_loc_ge1 : 1 ≤ T_loc := le_max_left _ _
  have hT_loc_nn : 0 ≤ T_loc := le_trans zero_le_one hT_loc_ge1
  let coeffBound : ℕ → ℝ := fun k =>
    (∑ j ∈ Finset.range ((Q.coeff k).natDegree + 1), |((Q.coeff k).coeff j : ℝ)|) *
      T_loc ^ (Q.coeff k).natDegree
  let B : ℝ := 1 + ∑ k ∈ Finset.range Q.natDegree, coeffBound k
  have hcb_nn : ∀ k : ℕ, 0 ≤ coeffBound k := fun k =>
    mul_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) (pow_nonneg hT_loc_nn _)
  have hB_ge1 : 1 ≤ B := by
    have hnn : 0 ≤ ∑ k ∈ Finset.range Q.natDegree, coeffBound k :=
      Finset.sum_nonneg fun k _ => hcb_nn k
    show 1 ≤ 1 + _; linarith
  have hcoeff_le : ∀ (k : ℕ) (t : ℝ), |t - t₀| ≤ 1 →
      |Polynomial.aeval t (Q.coeff k)| ≤ coeffBound k := by
    intro k t ht
    have habs_t_le : |t| ≤ T_loc := by
      have h1 : |t| - |t₀| ≤ |t - t₀| := abs_sub_abs_le_abs_sub t t₀
      have h2 : |t₀| + 1 ≤ T_loc := le_max_right _ _
      linarith
    have heq : Polynomial.aeval t (Q.coeff k) =
        ∑ j ∈ Finset.range ((Q.coeff k).natDegree + 1), ((Q.coeff k).coeff j : ℝ) * t ^ j := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range]
      rfl
    rw [heq]
    calc |∑ j ∈ Finset.range ((Q.coeff k).natDegree + 1), ((Q.coeff k).coeff j : ℝ) * t ^ j|
        ≤ ∑ j ∈ Finset.range ((Q.coeff k).natDegree + 1),
            |((Q.coeff k).coeff j : ℝ) * t ^ j| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j ∈ Finset.range ((Q.coeff k).natDegree + 1),
            |((Q.coeff k).coeff j : ℝ)| * |t| ^ j :=
          Finset.sum_congr rfl fun j _ => by rw [abs_mul, abs_pow]
      _ ≤ ∑ j ∈ Finset.range ((Q.coeff k).natDegree + 1),
            |((Q.coeff k).coeff j : ℝ)| * T_loc ^ (Q.coeff k).natDegree := by
          refine Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          have hj_le : j ≤ (Q.coeff k).natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          calc |t| ^ j ≤ T_loc ^ j := pow_le_pow_left₀ (abs_nonneg t) habs_t_le j
            _ ≤ T_loc ^ (Q.coeff k).natDegree := pow_le_pow_right₀ hT_loc_ge1 hj_le
      _ = coeffBound k := by rw [← Finset.sum_mul]
  have hroot_in_Icc : ∀ t : ℝ, |t - t₀| ≤ 1 →
      ∀ y : ℝ, evalBiv Q t y = 0 → y ∈ Set.Icc (-B) B := by
    intro t ht y hy
    have habs_le : |y| ≤ B := by
      by_contra h_gt
      push Not at h_gt
      have hy_ge1 : 1 ≤ |y| := le_trans hB_ge1 (le_of_lt h_gt)
      have hy_pos : 0 < |y| := lt_of_lt_of_le zero_lt_one hy_ge1
      let d := Q.natDegree
      have hsplit : y ^ d = - ∑ k ∈ Finset.range d, Polynomial.aeval t (Q.coeff k) * y ^ k := by
        have hsum := evalBiv_eq_sum Q t y
        rw [hy, Finset.sum_range_succ] at hsum
        have hlead : Polynomial.aeval t (Q.coeff d) = 1 := by
          have : Q.coeff d = 1 := hQ_monic.coeff_natDegree
          rw [this, map_one]
        rw [hlead, one_mul] at hsum
        linarith
      rcases (by omega : d = 0 ∨ 1 ≤ d) with hd0 | hd1
      · rw [hd0] at hsplit; simp at hsplit
      · have habs_yd : |y| ^ d ≤ (∑ k ∈ Finset.range d, coeffBound k) * |y| ^ (d - 1) := by
          rw [show |y| ^ d = |y ^ d| from (abs_pow y d).symm, hsplit, abs_neg]
          calc |∑ k ∈ Finset.range d, Polynomial.aeval t (Q.coeff k) * y ^ k|
              ≤ ∑ k ∈ Finset.range d, |Polynomial.aeval t (Q.coeff k) * y ^ k| :=
                Finset.abs_sum_le_sum_abs _ _
            _ = ∑ k ∈ Finset.range d, |Polynomial.aeval t (Q.coeff k)| * |y| ^ k :=
                Finset.sum_congr rfl fun k _ => by rw [abs_mul, abs_pow]
            _ ≤ ∑ k ∈ Finset.range d, coeffBound k * |y| ^ (d - 1) := by
                refine Finset.sum_le_sum fun k hk => ?_
                have hk_lt : k < d := Finset.mem_range.mp hk
                exact mul_le_mul (hcoeff_le k t ht) (pow_le_pow_right₀ hy_ge1 (by omega))
                  (by positivity) (hcb_nn k)
            _ = (∑ k ∈ Finset.range d, coeffBound k) * |y| ^ (d - 1) := by
                rw [← Finset.sum_mul]
        have hpow_split : |y| ^ d = |y| * |y| ^ (d - 1) := by
          conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ']
        rw [hpow_split] at habs_yd
        have hy_le : |y| ≤ ∑ k ∈ Finset.range d, coeffBound k :=
          le_of_mul_le_mul_right habs_yd (pow_pos hy_pos _)
        have hB_def : B = 1 + ∑ k ∈ Finset.range d, coeffBound k := rfl
        linarith
    exact abs_le.mp habs_le
  let U_open : Set ℝ := ⋃ i : Fin r₀, Set.Ioo (y₀ i - εFn i) (y₀ i + εFn i)
  let K_comp : Set ℝ := Set.Icc (-B) B \ U_open
  have hK_compact : IsCompact K_comp :=
    isCompact_Icc.diff (isOpen_iUnion fun i => isOpen_Ioo)
  have hno_root_K : ∀ y ∈ K_comp, evalBiv Q t₀ y ≠ 0 := by
    intro y ⟨_, hy_not_U⟩ hzero
    have hy_mem : y ∈ S₀ := (mem_realRootFinset_iff hQ_monic t₀ y).mpr hzero
    have hy_range : y ∈ Set.range (S₀.orderEmbOfFin rfl) := by
      rw [Finset.range_orderEmbOfFin]
      exact hy_mem
    rcases hy_range with ⟨i, hi_eq⟩
    apply hy_not_U
    refine Set.mem_iUnion.mpr ⟨i, ?_⟩
    rw [← hi_eq]
    have hεi := hε_pos i
    exact ⟨by linarith, by linarith⟩
  have hex_δ_out : ∃ δ_out : ℝ, 0 < δ_out ∧ δ_out ≤ 1 ∧
      ∀ t : ℝ, |t - t₀| < δ_out → ∀ y : ℝ, evalBiv Q t y = 0 → y ∈ U_open := by
    rcases Set.eq_empty_or_nonempty K_comp with hK_emp | hK_ne
    · refine ⟨1, zero_lt_one, le_rfl, fun t ht y hy => ?_⟩
      have hyB := hroot_in_Icc t (le_of_lt ht) y hy
      by_contra hnotU
      have : y ∈ K_comp := ⟨hyB, hnotU⟩
      rw [hK_emp] at this
      exact this
    · obtain ⟨y_min, hy_min_mem, hy_min⟩ := hK_compact.exists_isMinOn hK_ne
        ((specReal Q t₀).continuous.abs.continuousOn)
      let μ_min : ℝ := |evalBiv Q t₀ y_min|
      have hμ_pos : 0 < μ_min := abs_pos.mpr (hno_root_K y_min hy_min_mem)
      let Box2D : Set (ℝ × ℝ) := Set.Icc (t₀ - 1) (t₀ + 1) ×ˢ Set.Icc (-B) B
      have hBox_comp : IsCompact Box2D := isCompact_Icc.prod isCompact_Icc
      have hBox_ne : Box2D.Nonempty :=
        ⟨(t₀, 0), ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
      obtain ⟨p_max, _, hp_max⟩ := hBox_comp.exists_isMaxOn hBox_ne
        (continuous_evalBiv_uncurry (pderivT Q)).abs.continuousOn
      let L_K : ℝ := |evalBiv (pderivT Q) p_max.1 p_max.2| + 1
      have hLK_pos : 0 < L_K := by
        have : 0 ≤ |evalBiv (pderivT Q) p_max.1 p_max.2| := abs_nonneg _
        show 0 < _ + 1; linarith
      let δ_out : ℝ := min 1 (μ_min / (2 * L_K))
      have hδ_out_pos : 0 < δ_out := lt_min zero_lt_one (div_pos hμ_pos (by positivity))
      refine ⟨δ_out, hδ_out_pos, min_le_left _ _, fun t ht y hy => ?_⟩
      have ht1 : |t - t₀| ≤ 1 := le_of_lt (lt_of_lt_of_le ht (min_le_left _ _))
      have hyB : y ∈ Set.Icc (-B) B := hroot_in_Icc t ht1 y hy
      by_contra hnotU
      have hyK : y ∈ K_comp := ⟨hyB, hnotU⟩
      have hlow : μ_min ≤ |evalBiv Q t₀ y| := isMinOn_iff.mp hy_min y hyK
      have hdiff_le : |evalBiv Q t y - evalBiv Q t₀ y| ≤ L_K * |t - t₀| := by
        rcases eq_or_ne t t₀ with rfl | hne
        · simp
        · rcases lt_or_gt_of_ne hne with hlt | hgt
          · obtain ⟨s, hs, hsl⟩ := exists_hasDerivAt_eq_slope (fun u => evalBiv Q u y)
              (fun u => evalBiv (pderivT Q) u y) hlt
              ((continuous_evalBiv_uncurry Q).comp
                (continuous_id.prodMk continuous_const)).continuousOn
              (fun u _ => hasDerivAt_evalBiv_fst Q u y)
            have hs_box : (s, y) ∈ Box2D := by
              rw [abs_le] at ht1
              exact ⟨⟨by linarith [hs.1], by linarith [hs.2]⟩, hyB⟩
            have hs_le : |evalBiv (pderivT Q) s y| ≤ L_K := by
              have h1 : |evalBiv (pderivT Q) s y| ≤ |evalBiv (pderivT Q) p_max.1 p_max.2| :=
                isMaxOn_iff.mp hp_max (s, y) hs_box
              show _ ≤ _ + 1; linarith
            have heq : evalBiv Q t y - evalBiv Q t₀ y =
                - (evalBiv (pderivT Q) s y * (t₀ - t)) := by
              have hmul := (eq_div_iff (sub_ne_zero.mpr (ne_of_gt hlt))).mp hsl
              linarith
            have habs_t : |t - t₀| = t₀ - t := by
              rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hlt)]
            rw [heq, habs_t, abs_neg, abs_mul, abs_of_pos (sub_pos.mpr hlt)]
            exact mul_le_mul_of_nonneg_right hs_le (le_of_lt (sub_pos.mpr hlt))
          · obtain ⟨s, hs, hsl⟩ := exists_hasDerivAt_eq_slope (fun u => evalBiv Q u y)
              (fun u => evalBiv (pderivT Q) u y) hgt
              ((continuous_evalBiv_uncurry Q).comp
                (continuous_id.prodMk continuous_const)).continuousOn
              (fun u _ => hasDerivAt_evalBiv_fst Q u y)
            have hs_box : (s, y) ∈ Box2D := by
              rw [abs_le] at ht1
              exact ⟨⟨by linarith [hs.1], by linarith [hs.2]⟩, hyB⟩
            have hs_le : |evalBiv (pderivT Q) s y| ≤ L_K := by
              have h1 : |evalBiv (pderivT Q) s y| ≤ |evalBiv (pderivT Q) p_max.1 p_max.2| :=
                isMaxOn_iff.mp hp_max (s, y) hs_box
              show _ ≤ _ + 1; linarith
            have heq : evalBiv Q t y - evalBiv Q t₀ y =
                evalBiv (pderivT Q) s y * (t - t₀) :=
              ((eq_div_iff (sub_ne_zero.mpr (ne_of_gt hgt))).mp hsl).symm
            rw [heq, abs_mul, abs_of_pos (sub_pos.mpr hgt)]
            exact mul_le_mul_of_nonneg_right hs_le (le_of_lt (sub_pos.mpr hgt))
      rw [hy, zero_sub, abs_neg] at hdiff_le
      have ht_half : |t - t₀| < μ_min / (2 * L_K) :=
        lt_of_lt_of_le ht (min_le_right _ _)
      have hlt_half : L_K * |t - t₀| < μ_min / 2 := by
        calc L_K * |t - t₀| < L_K * (μ_min / (2 * L_K)) :=
              mul_lt_mul_of_pos_left ht_half hLK_pos
          _ = μ_min / 2 := by field_simp [ne_of_gt hLK_pos]
      linarith
  obtain ⟨δ_out, hδ_out_pos, hδ_out_le1, hδ_out⟩ := hex_δ_out
  let δ₀ : ℝ :=
    if hF : (Finset.univ : Finset (Fin r₀)).Nonempty then
      min δ_out (Finset.univ.inf' hF δFn)
    else δ_out
  have hδ₀_pos : 0 < δ₀ := by
    dsimp only [δ₀]
    split_ifs with hF
    · exact lt_min hδ_out_pos ((Finset.lt_inf'_iff _).mpr fun i _ => hδ_pos i)
    · exact hδ_out_pos
  have hδ₀_le_out : δ₀ ≤ δ_out := by
    dsimp only [δ₀]; split_ifs <;> [exact min_le_left _ _; exact le_rfl]
  have hδ₀_le1 : δ₀ ≤ 1 := le_trans hδ₀_le_out hδ_out_le1
  have hδ₀_le_i : ∀ i : Fin r₀, δ₀ ≤ δFn i := by
    intro i
    have hF : (Finset.univ : Finset (Fin r₀)).Nonempty := ⟨i, Finset.mem_univ i⟩
    dsimp only [δ₀]
    rw [dif_pos hF]
    exact le_trans (min_le_right _ _) (Finset.inf'_le _ (Finset.mem_univ i))
  have hη_strictMono : ∀ t : ℝ, |t - t₀| < δ₀ → StrictMono (fun i : Fin r₀ => ηFn i t) := by
    intro t ht i₁ i₂ hi_lt
    have hm1 := (hη_spec i₁ t (lt_of_lt_of_le ht (hδ₀_le_i i₁))).1
    have hm2 := (hη_spec i₂ t (lt_of_lt_of_le ht (hδ₀_le_i i₂))).1
    have hp_mem : (i₁, i₂) ∈ PairSet := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi_lt⟩
    have hP_ne : PairSet.Nonempty := ⟨(i₁, i₂), hp_mem⟩
    have hε_eq : ε_sep = (PairSet.inf' hP_ne fun p => y₀ p.2 - y₀ p.1) / 3 := dif_pos hP_ne
    have hgap : 3 * ε_sep ≤ y₀ i₂ - y₀ i₁ := by
      have := Finset.inf'_le (fun p : Fin r₀ × Fin r₀ => y₀ p.2 - y₀ p.1) hp_mem
      linarith
    have hε1 := hε_le i₁
    have hε2 := hε_le i₂
    linarith [hm1.2, hm2.1, hε_sep_pos]
  have hS_eq : ∀ t : ℝ, |t - t₀| < δ₀ →
      realRootFinset Q t = Finset.univ.image (fun i : Fin r₀ => ηFn i t) := by
    intro t ht
    ext y
    rw [mem_realRootFinset_iff hQ_monic, Finset.mem_image]
    constructor
    · intro hy
      have hyU := hδ_out t (lt_of_lt_of_le ht hδ₀_le_out) y hy
      rcases Set.mem_iUnion.mp hyU with ⟨i, hi_Ioo⟩
      have hi_Icc : y ∈ Set.Icc (y₀ i - εFn i) (y₀ i + εFn i) :=
        ⟨le_of_lt hi_Ioo.1, le_of_lt hi_Ioo.2⟩
      have hy_eq := hη_uniq i t (lt_of_lt_of_le ht (hδ₀_le_i i)) y hi_Icc hy
      exact ⟨i, Finset.mem_univ i, hy_eq.symm⟩
    · rintro ⟨i, _, rfl⟩
      exact (hη_spec i t (lt_of_lt_of_le ht (hδ₀_le_i i))).2
  have hcard_eq : ∀ t : ℝ, |t - t₀| < δ₀ → (realRootFinset Q t).card = r₀ := by
    intro t ht
    rw [hS_eq t ht, Finset.card_image_of_injective _ (hη_strictMono t ht).injective,
      Finset.card_fin]
  refine ⟨δ₀, hδ₀_pos, hδ₀_le1, hcard_eq, ?_⟩
  intro r hr₀ i branch hbranch
  subst hr₀
  have hbranch_eq_η : ∀ t : ℝ, |t - t₀| < δ₀ → branch t = ηFn i t := by
    intro t ht
    obtain ⟨hr, hbr⟩ := hbranch t ht
    rw [hbr]
    have hmem_η : ∀ j : Fin r₀, ηFn j t ∈ realRootFinset Q t := by
      intro j
      rw [hS_eq t ht]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ j)
    have hemb_eq := (realRootFinset Q t).orderEmbOfFin_unique hr hmem_η (hη_strictMono t ht)
    exact congrArg (fun f : Fin r₀ → ℝ => f i) hemb_eq.symm
  have hbt₀ : branch t₀ = y₀ i := by
    rw [hbranch_eq_η t₀ (by simpa using hδ₀_pos), hη_t₀ i]
  rw [hbt₀]
  refine (hη_deriv i).congr_of_eventuallyEq ?_
  filter_upwards [Metric.ball_mem_nhds t₀ hδ₀_pos] with t ht
  rw [Metric.mem_ball, Real.dist_eq] at ht
  exact hbranch_eq_η t ht

/-- Global sorted `C¹` real root branches `branch : Fin r → ℝ → ℝ` on `[T₀ + 1, ∞)` for a monic
polynomial `Q ∈ ℤ[T][Y]` that has no multiple real roots on `[T₀, ∞)`. -/
theorem global_branches_on_Ici {Q : Polynomial (Polynomial ℤ)} (hQ_monic : Q.Monic)
    {T₀ : ℝ} (_hT₀ : 1 ≤ T₀)
    (hsep : ∀ t : ℝ, T₀ ≤ t → ∀ y : ℝ, evalBiv Q t y = 0 → evalBiv (pderivY Q) t y ≠ 0) :
    ∃ (r : ℕ) (branch : Fin r → ℝ → ℝ),
      r ≤ Q.natDegree ∧
      (∀ t : ℝ, T₀ + 1 ≤ t → ∀ y : ℝ, evalBiv Q t y = 0 ↔ ∃ i : Fin r, y = branch i t) ∧
      (∀ i : Fin r, ∀ t : ℝ, T₀ + 1 ≤ t → evalBiv Q t (branch i t) = 0) ∧
      (∀ i : Fin r, ∀ t : ℝ, T₀ + 1 ≤ t →
        HasDerivAt (branch i)
          (- evalBiv (pderivT Q) t (branch i t) / evalBiv (pderivY Q) t (branch i t)) t) := by
  classical
  let r : ℕ := (realRootFinset Q (T₀ + 1)).card
  have hr_le : r ≤ Q.natDegree := card_realRootFinset_le hQ_monic (T₀ + 1)
  have hcard_cont : ContinuousOn (fun t : ℝ => (realRootFinset Q t).card) (Set.Ici T₀) := by
    rw [ContinuousOn]
    intro t₀ ht₀
    obtain ⟨δ₀, hδ₀_pos, _, hcard_loc, _⟩ :=
      local_roots_card_and_branches hQ_monic t₀ (hsep t₀ ht₀)
    rw [ContinuousWithinAt]
    refine Filter.tendsto_pure.mpr ?_ |> fun h => h.mono_right (pure_le_nhds _)
    filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds t₀ hδ₀_pos)] with t ht
    rw [Metric.mem_ball, Real.dist_eq] at ht
    exact hcard_loc t ht
  have hcard_const : ∀ t : ℝ, T₀ ≤ t → (realRootFinset Q t).card = r := by
    intro t ht
    have hT₁_mem : T₀ + 1 ∈ Set.Ici T₀ := by change T₀ ≤ T₀ + 1; linarith
    exact IsPreconnected.constant isPreconnected_Ici hcard_cont ht hT₁_mem
  let branch : Fin r → ℝ → ℝ := fun i t =>
    if ht : T₀ ≤ t then
      (realRootFinset Q t).orderEmbOfFin (hcard_const t ht) i
    else 0
  refine ⟨r, branch, hr_le, ?_, ?_, ?_⟩
  · intro t ht y
    have ht₀ : T₀ ≤ t := by linarith
    rw [← mem_realRootFinset_iff hQ_monic t y]
    constructor
    · intro hy
      have hrange : y ∈ Set.range ((realRootFinset Q t).orderEmbOfFin (hcard_const t ht₀)) := by
        rw [Finset.range_orderEmbOfFin]; exact hy
      rcases hrange with ⟨i, hi⟩
      exact ⟨i, by simp [branch, dif_pos ht₀, hi]⟩
    · rintro ⟨i, rfl⟩
      simp only [branch, dif_pos ht₀]
      exact (realRootFinset Q t).orderEmbOfFin_mem (hcard_const t ht₀) i
  · intro i t ht
    have ht₀ : T₀ ≤ t := by linarith
    rw [← mem_realRootFinset_iff hQ_monic t]
    simp only [branch, dif_pos ht₀]
    exact (realRootFinset Q t).orderEmbOfFin_mem (hcard_const t ht₀) i
  · intro i t₁ ht₁
    have ht₁_ge0 : T₀ ≤ t₁ := by linarith
    obtain ⟨δ₀, hδ₀_pos, hδ₀_le1, _, hderiv_loc⟩ :=
      local_roots_card_and_branches hQ_monic t₁ (hsep t₁ ht₁_ge0)
    refine hderiv_loc r (hcard_const t₁ ht₁_ge0) i (branch i) fun t ht => ?_
    have ht_ge0 : T₀ ≤ t := by
      rw [abs_lt] at ht
      linarith
    exact ⟨hcard_const t ht_ge0, dif_pos ht_ge0⟩

end HilbertIrredProof

namespace HilbertIrredProof

open Polynomial

/- ### Recursive Rational Derivative Numerators `R_seq` and Functions `g_seq` -/

/-- Formal numerator polynomials `R_seq Q j ∈ ℤ[T][Y]` such that along any `C¹` root branch
`Q(t, y(t)) = 0` with `y' = -Q_T / Q_Y`, the `j`-th derivative of `y` equals
`R_seq Q j (t, y(t)) / Q_Y(t, y(t)) ^ (2 * j)`. -/
noncomputable def R_seq (Q : Polynomial (Polynomial ℤ)) : ℕ → Polynomial (Polynomial ℤ)
  | 0 => Polynomial.X
  | j + 1 =>
      (pderivT (R_seq Q j) * pderivY Q - pderivY (R_seq Q j) * pderivT Q) * pderivY Q -
        ((2 * j : ℕ) : Polynomial (Polynomial ℤ)) *
          (R_seq Q j *
            (pderivT (pderivY Q) * pderivY Q - pderivY (pderivY Q) * pderivT Q))

lemma evalBiv_natCast (n : ℕ) (t y : ℝ) :
    evalBiv (n : Polynomial (Polynomial ℤ)) t y = (n : ℝ) := by
  simp [evalBiv, specReal]

/-- The `j`-th derivative expression along a branch `y : ℝ → ℝ`. -/
noncomputable def g_seq (Q : Polynomial (Polynomial ℤ)) (y : ℝ → ℝ) (j : ℕ) (t : ℝ) : ℝ :=
  evalBiv (R_seq Q j) t (y t) / (evalBiv (pderivY Q) t (y t)) ^ (2 * j)

lemma g_seq_zero (Q : Polynomial (Polynomial ℤ)) (y : ℝ → ℝ) (t : ℝ) :
    g_seq Q y 0 t = y t := by
  simp [g_seq, R_seq, evalBiv_X]

lemma hasDerivAt_g_seq (Q : Polynomial (Polynomial ℤ)) {y : ℝ → ℝ} {t₀ : ℝ}
    (hsep : evalBiv (pderivY Q) t₀ (y t₀) ≠ 0)
    (hy : HasDerivAt y (- evalBiv (pderivT Q) t₀ (y t₀) / evalBiv (pderivY Q) t₀ (y t₀)) t₀)
    (j : ℕ) :
    HasDerivAt (g_seq Q y j) (g_seq Q y (j + 1) t₀) t₀ := by
  let A := R_seq Q j
  let B := pderivY Q
  have hA := hasDerivAt_evalBiv A hy
  have hB := hasDerivAt_evalBiv B hy
  have hpow : HasDerivAt (fun t => (evalBiv B t (y t)) ^ (2 * j))
      (((2 * j : ℕ) : ℝ) * (evalBiv B t₀ (y t₀)) ^ (2 * j - 1) *
        (evalBiv (pderivT B) t₀ (y t₀) +
          evalBiv (pderivY B) t₀ (y t₀) *
            (- evalBiv (pderivT Q) t₀ (y t₀) / evalBiv B t₀ (y t₀)))) t₀ :=
    hB.pow (2 * j)
  have hBpow_ne : (evalBiv B t₀ (y t₀)) ^ (2 * j) ≠ 0 := pow_ne_zero _ hsep
  have hquot := hA.div hpow hBpow_ne
  refine hquot.congr_deriv ?_
  dsimp only [g_seq, R_seq, A, B]
  simp only [evalBiv_sub, evalBiv_mul, evalBiv_natCast]
  rcases j with _ | j
  · simp only [Nat.mul_zero, pow_zero, Nat.cast_zero, zero_mul, one_pow]
    field_simp [hsep]
    ring
  · have hm1 : 2 * (j + 1) - 1 = 2 * j + 1 := by omega
    have hm2 : 2 * (j + 1) = (2 * j + 1) + 1 := by omega
    have hm3 : 2 * (j + 1 + 1) = (2 * j + 1) + 3 := by omega
    rw [hm1, hm2, hm3]
    field_simp [hsep]
    ring

/- ### Monotone/Antitone Derivative MVT Decay Induction -/

/-- If `g'` has a continuous derivative `g''` on `[A, ∞)` that either vanishes identically or never
vanishes on `[A, ∞)`, then `g'` is either `MonotoneOn` or `AntitoneOn` on `[A, ∞)`. -/
lemma mono_or_anti_of_deriv_dichotomy {g' g'' : ℝ → ℝ} {A : ℝ}
    (hderiv : ∀ t : ℝ, A ≤ t → HasDerivAt g' (g'' t) t)
    (hcont2 : ContinuousOn g'' (Set.Ici A))
    (hdich : (∀ t : ℝ, A ≤ t → g'' t = 0) ∨ (∀ t : ℝ, A ≤ t → g'' t ≠ 0)) :
    MonotoneOn g' (Set.Ici A) ∨ AntitoneOn g' (Set.Ici A) := by
  have hcont1 : ContinuousOn g' (Set.Ici A) := fun t ht =>
    (hderiv t ht).continuousAt.continuousWithinAt
  rcases hdich with hzero | hnonzero
  · left
    intro x hx y hy hxy
    rcases eq_or_lt_of_le hxy with rfl | hlt
    · exact le_rfl
    · obtain ⟨c, hc, hsl⟩ := exists_hasDerivAt_eq_slope g' g'' hlt
        (hcont1.mono (fun z hz => le_trans hx hz.1))
        (fun z hz => hderiv z (le_trans hx (le_of_lt hz.1)))
      rw [hzero c (le_trans hx (le_of_lt hc.1))] at hsl
      have hdiff : g' y - g' x = 0 := by
        have hmul := (eq_div_iff (ne_of_gt (sub_pos.mpr hlt))).mp hsl
        linarith
      linarith
  · have hA : g'' A ≠ 0 := hnonzero A le_rfl
    rcases lt_or_gt_of_ne hA with hneg | hpos
    · right
      have hall_neg : ∀ t : ℝ, A ≤ t → g'' t < 0 := by
        intro t ht
        by_contra hnot
        push Not at hnot
        rcases eq_or_lt_of_le hnot with h0 | hgt
        · exact hnonzero t ht h0.symm
        · have h0_mem : (0 : ℝ) ∈ Set.Icc (g'' A) (g'' t) := ⟨le_of_lt hneg, le_of_lt hgt⟩
          obtain ⟨s, hs, hs0⟩ := intermediate_value_Icc ht
            (hcont2.mono (fun z hz => hz.1)) h0_mem
          exact hnonzero s hs.1 hs0
      intro x hx y _hy hxy
      rcases eq_or_lt_of_le hxy with rfl | hlt
      · exact le_rfl
      · obtain ⟨c, hc, hsl⟩ := exists_hasDerivAt_eq_slope g' g'' hlt
          (hcont1.mono (fun z hz => le_trans hx hz.1))
          (fun z hz => hderiv z (le_trans hx (le_of_lt hz.1)))
        have hc_neg : g'' c < 0 := hall_neg c (le_trans hx (le_of_lt hc.1))
        have heq : g' y - g' x = g'' c * (y - x) :=
          ((eq_div_iff (ne_of_gt (sub_pos.mpr hlt))).mp hsl).symm
        have hprod_neg : g'' c * (y - x) < 0 := mul_neg_of_neg_of_pos hc_neg (sub_pos.mpr hlt)
        linarith
    · left
      have hall_pos : ∀ t : ℝ, A ≤ t → 0 < g'' t := by
        intro t ht
        by_contra hnot
        push Not at hnot
        rcases eq_or_lt_of_le hnot with h0 | hlt
        · exact hnonzero t ht h0
        · have h0_mem : (0 : ℝ) ∈ Set.Icc (g'' t) (g'' A) := ⟨le_of_lt hlt, le_of_lt hpos⟩
          obtain ⟨s, hs, hs0⟩ := intermediate_value_Icc' ht
            (hcont2.mono (fun z hz => hz.1)) h0_mem
          exact hnonzero s hs.1 hs0
      intro x hx y _hy hxy
      rcases eq_or_lt_of_le hxy with rfl | hlt
      · exact le_rfl
      · obtain ⟨c, hc, hsl⟩ := exists_hasDerivAt_eq_slope g' g'' hlt
          (hcont1.mono (fun z hz => le_trans hx hz.1))
          (fun z hz => hderiv z (le_trans hx (le_of_lt hz.1)))
        have hc_pos : 0 < g'' c := hall_pos c (le_trans hx (le_of_lt hc.1))
        have heq : g' y - g' x = g'' c * (y - x) :=
          ((eq_div_iff (ne_of_gt (sub_pos.mpr hlt))).mp hsl).symm
        have hprod_pos : 0 < g'' c * (y - x) := mul_pos hc_pos (sub_pos.mpr hlt)
        linarith

/-- One MVT decay step: if `t ^ j * |g t| ≤ C * t ^ M` on `[A, ∞)` (`A ≥ 1`) and `g'` is monotone
or antitone on `[A, ∞)`, then `t ^ (j + 1) * |g' t| ≤ C' * t ^ M` on `[2 * A, ∞)`. -/
lemma mvt_decay_step {g g' : ℝ → ℝ} {A C : ℝ} {j M : ℕ}
    (hA : 1 ≤ A) (hC : 0 < C)
    (hbound : ∀ t : ℝ, A ≤ t → t ^ j * |g t| ≤ C * t ^ M)
    (hderiv : ∀ t : ℝ, A ≤ t → HasDerivAt g (g' t) t)
    (hmono : MonotoneOn g' (Set.Ici A) ∨ AntitoneOn g' (Set.Ici A)) :
    ∃ C' : ℝ, 0 < C' ∧ ∀ t : ℝ, 2 * A ≤ t → t ^ (j + 1) * |g' t| ≤ C' * t ^ M := by
  let C' : ℝ := ((2 : ℝ) ^ (j + 2) + (2 : ℝ) ^ M + 1) * C
  have hC'_pos : 0 < C' := by positivity
  refine ⟨C', hC'_pos, fun t ht => ?_⟩
  have ht_pos : 0 < t := by linarith
  have hhalf_ge_A : A ≤ t / 2 := by linarith
  have ht_ge_A : A ≤ t := by linarith
  have hcont : ContinuousOn g (Set.Ici A) := fun s hs =>
    (hderiv s hs).continuousAt.continuousWithinAt
  -- Interval 1: `[t / 2, t]`
  obtain ⟨ξ₁, hξ₁, hsl₁⟩ := exists_hasDerivAt_eq_slope g g' (by linarith : t / 2 < t)
    (hcont.mono (fun z hz => le_trans hhalf_ge_A hz.1))
    (fun z hz => hderiv z (le_trans hhalf_ge_A (le_of_lt hz.1)))
  have hξ₁_bound : t ^ (j + 1) * |g' ξ₁| ≤ ((2 : ℝ) ^ (j + 2) * C) * t ^ M := by
    have heq₁ : (t / 2) * g' ξ₁ = g t - g (t / 2) := by
      have hlen : t - t / 2 = t / 2 := by ring
      rw [hlen] at hsl₁
      have := (eq_div_iff (ne_of_gt (half_pos ht_pos))).mp hsl₁
      linarith
    have hb_t : (t / 2) ^ j * |g t| ≤ C * t ^ M := by
      calc (t / 2) ^ j * |g t|
          ≤ t ^ j * |g t| := mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (by positivity) (by linarith) j) (abs_nonneg _)
        _ ≤ C * t ^ M := hbound t ht_ge_A
    have hb_half : (t / 2) ^ j * |g (t / 2)| ≤ C * t ^ M := by
      calc (t / 2) ^ j * |g (t / 2)|
          ≤ C * (t / 2) ^ M := hbound (t / 2) hhalf_ge_A
        _ ≤ C * t ^ M := mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (by positivity) (by linarith) M) (le_of_lt hC)
    have h1 : (t / 2) ^ (j + 1) * |g' ξ₁| ≤ 2 * C * t ^ M := by
      have hsplit : (t / 2) ^ (j + 1) * |g' ξ₁| = (t / 2) ^ j * |(t / 2) * g' ξ₁| := by
        rw [pow_succ, mul_assoc, abs_mul, abs_of_pos (half_pos ht_pos)]
      rw [hsplit, heq₁]
      calc (t / 2) ^ j * |g t - g (t / 2)|
          ≤ (t / 2) ^ j * (|g t| + |g (t / 2)|) :=
            mul_le_mul_of_nonneg_left (abs_sub _ _) (by positivity)
        _ = (t / 2) ^ j * |g t| + (t / 2) ^ j * |g (t / 2)| := mul_add _ _ _
        _ ≤ C * t ^ M + C * t ^ M := add_le_add hb_t hb_half
        _ = 2 * C * t ^ M := by ring
    have h2 : t ^ (j + 1) * |g' ξ₁| = (2 : ℝ) ^ (j + 1) * ((t / 2) ^ (j + 1) * |g' ξ₁|) := by
      rw [div_pow]
      field_simp
    rw [h2]
    calc (2 : ℝ) ^ (j + 1) * ((t / 2) ^ (j + 1) * |g' ξ₁|)
        ≤ (2 : ℝ) ^ (j + 1) * (2 * C * t ^ M) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = ((2 : ℝ) ^ (j + 2) * C) * t ^ M := by rw [pow_succ]; ring
  -- Interval 2: `[t, 2 * t]`
  obtain ⟨ξ₂, hξ₂, hsl₂⟩ := exists_hasDerivAt_eq_slope g g' (by linarith : t < 2 * t)
    (hcont.mono (fun z hz => le_trans ht_ge_A hz.1))
    (fun z hz => hderiv z (le_trans ht_ge_A (le_of_lt hz.1)))
  have hξ₂_bound : t ^ (j + 1) * |g' ξ₂| ≤ (((2 : ℝ) ^ M + 1) * C) * t ^ M := by
    have heq₂ : t * g' ξ₂ = g (2 * t) - g t := by
      have hlen : 2 * t - t = t := by ring
      rw [hlen] at hsl₂
      have := (eq_div_iff (ne_of_gt ht_pos)).mp hsl₂
      linarith
    have hb_2t : t ^ j * |g (2 * t)| ≤ ((2 : ℝ) ^ M * C) * t ^ M := by
      calc t ^ j * |g (2 * t)|
          ≤ (2 * t) ^ j * |g (2 * t)| := mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (by positivity) (by linarith) j) (abs_nonneg _)
        _ ≤ C * (2 * t) ^ M := hbound (2 * t) (by linarith)
        _ = ((2 : ℝ) ^ M * C) * t ^ M := by rw [mul_pow]; ring
    have hb_t : t ^ j * |g t| ≤ C * t ^ M := hbound t ht_ge_A
    have hsplit : t ^ (j + 1) * |g' ξ₂| = t ^ j * |t * g' ξ₂| := by
      rw [pow_succ, mul_assoc, abs_mul, abs_of_pos ht_pos]
    rw [hsplit, heq₂]
    calc t ^ j * |g (2 * t) - g t|
        ≤ t ^ j * (|g (2 * t)| + |g t|) :=
          mul_le_mul_of_nonneg_left (abs_sub _ _) (by positivity)
      _ = t ^ j * |g (2 * t)| + t ^ j * |g t| := mul_add _ _ _
      _ ≤ ((2 : ℝ) ^ M * C) * t ^ M + C * t ^ M := add_le_add hb_2t hb_t
      _ = (((2 : ℝ) ^ M + 1) * C) * t ^ M := by ring
  -- Compare `|g' t|` with `max |g' ξ₁| |g' ξ₂|` via monotonicity/antitonicity on `[A, ∞)`:
  have hξ₁_mem : ξ₁ ∈ Set.Ici A := le_trans hhalf_ge_A (le_of_lt hξ₁.1)
  have hξ₂_mem : ξ₂ ∈ Set.Ici A := le_trans ht_ge_A (le_of_lt hξ₂.1)
  have habs_le : |g' t| ≤ max (|g' ξ₁|) (|g' ξ₂|) := by
    rcases hmono with hinc | hdec
    · have h1 : g' ξ₁ ≤ g' t := hinc hξ₁_mem ht_ge_A (le_of_lt hξ₁.2)
      have h2 : g' t ≤ g' ξ₂ := hinc ht_ge_A hξ₂_mem (le_of_lt hξ₂.1)
      rw [abs_le]
      refine ⟨?_, ?_⟩
      · have := neg_abs_le (g' ξ₁)
        linarith [le_max_left (|g' ξ₁|) (|g' ξ₂|)]
      · have := le_abs_self (g' ξ₂)
        linarith [le_max_right (|g' ξ₁|) (|g' ξ₂|)]
    · have h1 : g' t ≤ g' ξ₁ := hdec hξ₁_mem ht_ge_A (le_of_lt hξ₁.2)
      have h2 : g' ξ₂ ≤ g' t := hdec ht_ge_A hξ₂_mem (le_of_lt hξ₂.1)
      rw [abs_le]
      refine ⟨?_, ?_⟩
      · have := neg_abs_le (g' ξ₂)
        linarith [le_max_right (|g' ξ₁|) (|g' ξ₂|)]
      · have := le_abs_self (g' ξ₁)
        linarith [le_max_left (|g' ξ₁|) (|g' ξ₂|)]
  rcases max_choice (|g' ξ₁|) (|g' ξ₂|) with hmax1 | hmax2
  · rw [hmax1] at habs_le
    calc t ^ (j + 1) * |g' t|
        ≤ t ^ (j + 1) * |g' ξ₁| := mul_le_mul_of_nonneg_left habs_le (by positivity)
      _ ≤ ((2 : ℝ) ^ (j + 2) * C) * t ^ M := hξ₁_bound
      _ ≤ C' * t ^ M := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          dsimp [C']
          have : 0 ≤ ((2 : ℝ) ^ M + 1) * C := by positivity
          linarith
  · rw [hmax2] at habs_le
    calc t ^ (j + 1) * |g' t|
        ≤ t ^ (j + 1) * |g' ξ₂| := mul_le_mul_of_nonneg_left habs_le (by positivity)
      _ ≤ (((2 : ℝ) ^ M + 1) * C) * t ^ M := hξ₂_bound
      _ ≤ C' * t ^ M := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          dsimp [C']
          have : 0 ≤ (2 : ℝ) ^ (j + 2) * C := by positivity
          linarith

/-- Iterated MVT decay: if `|g 0 t| ≤ C₀ * t ^ M` on `[A, ∞)` and each `g (j + 2)` (`j < k`)
either vanishes identically or never vanishes on `[A, ∞)`, then at `k = M + 2` we have
`t ^ 2 * |g (M + 2) t| ≤ C_k` for all `t ≥ 2 ^ (M + 2) * A`. -/
lemma iterated_mvt_inv_sq_bound {g : ℕ → ℝ → ℝ} {A C₀ : ℝ} {M : ℕ}
    (hA : 1 ≤ A) (hC₀ : 0 < C₀)
    (hbase : ∀ t : ℝ, A ≤ t → |g 0 t| ≤ C₀ * t ^ M)
    (hderiv : ∀ j : ℕ, ∀ t : ℝ, A ≤ t → HasDerivAt (g j) (g (j + 1) t) t)
    (hdich : ∀ j : ℕ, j < M + 2 →
      (∀ t : ℝ, A ≤ t → g (j + 2) t = 0) ∨ (∀ t : ℝ, A ≤ t → g (j + 2) t ≠ 0)) :
    ∃ C_k : ℝ, 0 < C_k ∧ ∀ t : ℝ, (2 : ℝ) ^ (M + 2) * A ≤ t →
      t ^ 2 * |g (M + 2) t| ≤ C_k := by
  have hind : ∀ j : ℕ, j ≤ M + 2 →
      ∃ C_j : ℝ, 0 < C_j ∧ ∀ t : ℝ, (2 : ℝ) ^ j * A ≤ t →
        t ^ j * |g j t| ≤ C_j * t ^ M := by
    intro j
    induction j with
    | zero =>
      intro _
      refine ⟨C₀, hC₀, fun t ht => ?_⟩
      simp only [pow_zero, one_mul] at ht ⊢
      exact hbase t ht
    | succ j ih =>
      intro hj_le
      obtain ⟨C_j, hCj_pos, hCj⟩ := ih (by omega)
      let A_j : ℝ := (2 : ℝ) ^ j * A
      have hAj_ge_A : A ≤ A_j := by
        have : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
        dsimp [A_j]; nlinarith
      have hAj_ge1 : 1 ≤ A_j := le_trans hA hAj_ge_A
      have hcont2 : ContinuousOn (g (j + 2)) (Set.Ici A_j) := fun t ht =>
        (hderiv (j + 2) t (le_trans hAj_ge_A ht)).continuousAt.continuousWithinAt
      have hdich_j : (∀ t : ℝ, A_j ≤ t → g (j + 2) t = 0) ∨
          (∀ t : ℝ, A_j ≤ t → g (j + 2) t ≠ 0) := by
        rcases hdich j (by omega) with h0 | hne
        · exact Or.inl fun t ht => h0 t (le_trans hAj_ge_A ht)
        · exact Or.inr fun t ht => hne t (le_trans hAj_ge_A ht)
      have hmono := mono_or_anti_of_deriv_dichotomy
        (fun t ht => hderiv (j + 1) t (le_trans hAj_ge_A ht)) hcont2 hdich_j
      obtain ⟨C', hC'_pos, hC'⟩ := mvt_decay_step hAj_ge1 hCj_pos hCj
        (fun t ht => hderiv j t (le_trans hAj_ge_A ht)) hmono
      refine ⟨C', hC'_pos, fun t ht => ?_⟩
      have h2Aj : 2 * A_j ≤ t := by
        dsimp [A_j]; rw [pow_succ'] at ht; linarith
      exact hC' t h2Aj
  obtain ⟨C_k, hCk_pos, hCk⟩ := hind (M + 2) le_rfl
  refine ⟨C_k, hCk_pos, fun t ht => ?_⟩
  have h1 := hCk t ht
  have ht_pos : 0 < t := by
    have : (1 : ℝ) ≤ (2 : ℝ) ^ (M + 2) := one_le_pow₀ (by norm_num)
    nlinarith
  have hpow : t ^ (M + 2) * |g (M + 2) t| = (t ^ 2 * |g (M + 2) t|) * t ^ M := by
    rw [pow_add]; ring
  rw [hpow] at h1
  exact le_of_mul_le_mul_right h1 (pow_pos ht_pos M)

/- ### Rolle Chain and Divided-Difference Mean Value Theorem -/

/-- Iterated Rolle's Theorem: if `h 0, h 1, ..., h k` satisfy `HasDerivAt (h j) (h (j + 1) t) t`
on `[a, b]` and `h 0` vanishes at `k + 1` strictly increasing points `u 0 < u 1 < ... < u k` in
`[a, b]`, then `h k` vanishes at some `ξ ∈ [a, b]`. -/
lemma rolle_chain :
    ∀ (k : ℕ) (h : ℕ → ℝ → ℝ) {a b : ℝ},
      (∀ j < k, ∀ t ∈ Set.Icc a b, HasDerivAt (h j) (h (j + 1) t) t) →
      ∀ (u : Fin (k + 1) → ℝ), StrictMono u →
        (∀ i : Fin (k + 1), u i ∈ Set.Icc a b) →
        (∀ i : Fin (k + 1), h 0 (u i) = 0) →
        ∃ ξ ∈ Set.Icc a b, h k ξ = 0
  | 0, h, a, b, _, u, _, hu_mem, hu_zero =>
      ⟨u 0, hu_mem 0, hu_zero 0⟩
  | k + 1, h, a, b, hderiv, u, hu_mono, hu_mem, hu_zero => by
      have hstep : ∀ i : Fin (k + 1),
          ∃ c ∈ Set.Ioo (u (Fin.castSucc i)) (u i.succ), h 1 c = 0 := by
        intro i
        have hlt : u (Fin.castSucc i) < u i.succ := hu_mono Fin.castSucc_lt_succ
        have hsub : Set.Icc (u (Fin.castSucc i)) (u i.succ) ⊆ Set.Icc a b := fun z hz =>
          ⟨le_trans (hu_mem (Fin.castSucc i)).1 hz.1, le_trans hz.2 (hu_mem i.succ).2⟩
        have hcont : ContinuousOn (h 0) (Set.Icc (u (Fin.castSucc i)) (u i.succ)) := fun z hz =>
          (hderiv 0 (Nat.zero_lt_succ k) z (hsub hz)).continuousAt.continuousWithinAt
        exact exists_hasDerivAt_eq_zero hlt hcont
          (by rw [hu_zero (Fin.castSucc i), hu_zero i.succ])
          (fun z hz => hderiv 0 (Nat.zero_lt_succ k) z (hsub ⟨le_of_lt hz.1, le_of_lt hz.2⟩))
      choose u' hu'_Ioo hu'_zero using hstep
      have hu'_mono : StrictMono u' := by
        refine Fin.strictMono_iff_lt_succ.mpr fun i => ?_
        have h1 := (hu'_Ioo (Fin.castSucc i)).2
        have h2 := (hu'_Ioo i.succ).1
        exact lt_trans h1 h2
      have hu'_mem : ∀ i : Fin (k + 1), u' i ∈ Set.Icc a b := fun i =>
        ⟨le_trans (hu_mem (Fin.castSucc i)).1 (le_of_lt (hu'_Ioo i).1),
         le_trans (le_of_lt (hu'_Ioo i).2) (hu_mem i.succ).2⟩
      exact rolle_chain k (fun j => h (j + 1))
        (fun j hj t ht => hderiv (j + 1) (Nat.succ_lt_succ hj) t ht)
        u' hu'_mono hu'_mem hu'_zero

/-- Iterated polynomial derivative `(Polynomial.derivative^[j] P).eval t` provides an exact
derivative chain starting from `P.eval`. -/
lemma hasDerivAt_iter_poly_deriv (P : Polynomial ℝ) (j : ℕ) (t : ℝ) :
    HasDerivAt (fun s => ((Polynomial.derivative^[j]) P).eval s)
      (((Polynomial.derivative^[j + 1]) P).eval t) t := by
  rw [Function.iterate_succ_apply']
  exact ((Polynomial.derivative^[j]) P).hasDerivAt t

/-- Taking `k` formal derivatives of a polynomial `P ∈ ℝ[X]` of degree `≤ k` yields the constant
polynomial `C (k! * P.coeff k)`. -/
lemma iterate_derivative_of_natDegree_le :
    ∀ (k : ℕ) (P : Polynomial ℝ), P.natDegree ≤ k →
      (Polynomial.derivative^[k]) P = Polynomial.C ((Nat.factorial k : ℝ) * P.coeff k)
  | 0, P, hdeg => by
      rw [Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hdeg)]
      simp
  | k + 1, P, hdeg => by
      rw [Function.iterate_succ_apply]
      by_cases hP0 : P.derivative = 0
      · rw [hP0]
        have hiter0 : ∀ m, (Polynomial.derivative^[m]) (0 : Polynomial ℝ) = 0 := by
          intro m; induction m with
          | zero => rfl
          | succ m ih => rw [Function.iterate_succ_apply', ih, Polynomial.derivative_zero]
        rw [hiter0 k]
        have hcoeff0 : P.coeff (k + 1) = 0 := by
          have := congrArg (fun q : Polynomial ℝ => q.coeff k) hP0
          simp only [Polynomial.coeff_derivative, Polynomial.coeff_zero] at this
          have hne : ((k : ℝ) + 1) ≠ 0 := by positivity
          exact (mul_eq_zero.mp this).resolve_right hne
        simp [hcoeff0]
      · have hP_deg_pos : 1 ≤ P.natDegree := by
          by_contra h0
          have hd0 : P.natDegree = 0 := by omega
          rw [Polynomial.eq_C_of_natDegree_eq_zero hd0, Polynomial.derivative_C] at hP0
          exact hP0 rfl
        have hdeg' : P.derivative.natDegree ≤ k :=
          le_trans (Polynomial.natDegree_derivative_le P) (by omega)
        rw [iterate_derivative_of_natDegree_le k P.derivative hdeg']
        congr 1
        rw [Polynomial.coeff_derivative, Nat.factorial_succ]
        push_cast
        ring

/-- Lagrange interpolating polynomial in `ℝ[X]` through `(u i, v i)` for strictly increasing
`u : Fin (k + 1) → ℝ`. -/
noncomputable def lagrangeInterpReal {k : ℕ} (u : Fin (k + 1) → ℝ) (v : Fin (k + 1) → ℝ) :
    Polynomial ℝ :=
  ∑ i : Fin (k + 1),
    Polynomial.C (v i / ∏ j ∈ Finset.univ.erase i, (u i - u j)) *
      ∏ j ∈ Finset.univ.erase i, (Polynomial.X - Polynomial.C (u j))

lemma lagrangeInterpReal_eval {k : ℕ} {u : Fin (k + 1) → ℝ} (hu : StrictMono u)
    (v : Fin (k + 1) → ℝ) (i₀ : Fin (k + 1)) :
    (lagrangeInterpReal u v).eval (u i₀) = v i₀ := by
  unfold lagrangeInterpReal
  rw [Polynomial.eval_finsetSum]
  rw [Finset.sum_eq_single i₀]
  · simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod,
      Polynomial.eval_sub, Polynomial.eval_X]
    have hprod_ne : (∏ j ∈ Finset.univ.erase i₀, (u i₀ - u j)) ≠ 0 := by
      refine Finset.prod_ne_zero_iff.mpr fun j hj => ?_
      have hne : j ≠ i₀ := Finset.ne_of_mem_erase hj
      exact sub_ne_zero.mpr (hu.injective.ne hne.symm)
    exact div_mul_cancel₀ (v i₀) hprod_ne
  · intro i _ hi_ne
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod,
      Polynomial.eval_sub, Polynomial.eval_X]
    have hmem : i₀ ∈ Finset.univ.erase i :=
      Finset.mem_erase.mpr ⟨hi_ne.symm, Finset.mem_univ i₀⟩
    have hzero : ∏ j ∈ Finset.univ.erase i, (u i₀ - u j) = 0 :=
      Finset.prod_eq_zero hmem (sub_self (u i₀))
    rw [hzero, mul_zero]
  · intro hnot
    exact absurd (Finset.mem_univ i₀) hnot

lemma lagrangeInterpReal_natDegree_le_and_coeff {k : ℕ} (u : Fin (k + 1) → ℝ)
    (v : Fin (k + 1) → ℝ) :
    (lagrangeInterpReal u v).natDegree ≤ k ∧
      (lagrangeInterpReal u v).coeff k =
        ∑ i : Fin (k + 1), v i / ∏ j ∈ Finset.univ.erase i, (u i - u j) := by
  let term : Fin (k + 1) → Polynomial ℝ := fun i =>
    ∏ j ∈ Finset.univ.erase i, (Polynomial.X - Polynomial.C (u j))
  have hterm_monic_deg : ∀ i : Fin (k + 1),
      (term i).Monic ∧ (term i).natDegree = k := by
    intro i
    have hm : (term i).Monic :=
      Polynomial.monic_prod_of_monic _ _ fun j _ => Polynomial.monic_X_sub_C (u j)
    have hd : (term i).natDegree = k := by
      dsimp [term]
      rw [Polynomial.natDegree_prod_of_monic _ _ fun j _ => Polynomial.monic_X_sub_C (u j)]
      simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one,
        Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]
      omega
    exact ⟨hm, hd⟩
  constructor
  · unfold lagrangeInterpReal
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ => ?_
    refine le_trans (Polynomial.natDegree_C_mul_le _ _) ?_
    exact le_of_eq (hterm_monic_deg i).2
  · unfold lagrangeInterpReal
    rw [Polynomial.finsetSum_coeff]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Polynomial.coeff_C_mul]
    obtain ⟨hm, hd⟩ := hterm_monic_deg i
    have hcoeff1 : (term i).coeff k = 1 := by
      rw [← hd]; exact hm.coeff_natDegree
    rw [hcoeff1, mul_one]

/-- Divided-Difference Mean Value Theorem: for any derivative chain `g 0, ..., g k` on `[A, ∞)` and
`k + 1` strictly increasing points `A ≤ u 0 < u 1 < ... < u k`, there exists `ξ ∈ [u 0, u k]` such
that `(k! : ℝ) * ∑ i, g 0 (u i) / ∏_{j ≠ i} (u i - u j) = g k ξ`. -/
lemma divided_diff_eq_g_seq {k : ℕ} {g : ℕ → ℝ → ℝ} {A : ℝ}
    (hderiv : ∀ j < k, ∀ t : ℝ, A ≤ t → HasDerivAt (g j) (g (j + 1) t) t)
    {u : Fin (k + 1) → ℝ} (hu_mono : StrictMono u) (hu0 : A ≤ u 0) :
    ∃ ξ ∈ Set.Icc (u 0) (u (Fin.last k)),
      (Nat.factorial k : ℝ) *
        (∑ i : Fin (k + 1), g 0 (u i) / ∏ j ∈ Finset.univ.erase i, (u i - u j)) = g k ξ := by
  let P : Polynomial ℝ := lagrangeInterpReal u (fun i => g 0 (u i))
  obtain ⟨hP_deg, hP_coeff⟩ := lagrangeInterpReal_natDegree_le_and_coeff u (fun i => g 0 (u i))
  let h : ℕ → ℝ → ℝ := fun j t => g j t - ((Polynomial.derivative^[j]) P).eval t
  have hu_mem : ∀ i : Fin (k + 1), u i ∈ Set.Icc (u 0) (u (Fin.last k)) := fun i =>
    ⟨hu_mono.monotone (Fin.zero_le i), hu_mono.monotone (Fin.le_last i)⟩
  have hh_deriv : ∀ j < k, ∀ t ∈ Set.Icc (u 0) (u (Fin.last k)),
      HasDerivAt (h j) (h (j + 1) t) t := by
    intro j hj t ht
    exact (hderiv j hj t (le_trans hu0 ht.1)).sub (hasDerivAt_iter_poly_deriv P j t)
  have hh_zero : ∀ i : Fin (k + 1), h 0 (u i) = 0 := by
    intro i
    dsimp [h, P]
    rw [lagrangeInterpReal_eval hu_mono (fun m => g 0 (u m)) i, sub_self]
  obtain ⟨ξ, hξ_mem, hξ_zero⟩ := rolle_chain k h hh_deriv u hu_mono hu_mem hh_zero
  refine ⟨ξ, hξ_mem, ?_⟩
  dsimp [h] at hξ_zero
  rw [iterate_derivative_of_natDegree_le k P hP_deg, Polynomial.eval_C, hP_coeff] at hξ_zero
  linarith

/- ### Proof of Dörge's Bound for a Single Irreducible Polynomial `Q ∈ ℤ[T][Y]` -/

/-- Separability of a monic `Q ∈ ℤ[T][Y]` (`2 ≤ Q.natDegree`) whose image in `(RatFunc ℚ)[Y]` is
irreducible: `IsCoprime (Q.map iZK) ((pderivY Q).map iZK)`. -/
lemma isCoprime_pderivY_of_irreducible {Q : Polynomial (Polynomial ℤ)}
    (hQ_monic : Q.Monic) (hQ_deg : 2 ≤ Q.natDegree)
    (hQ_irred : Irreducible (Q.map iZK)) :
    IsCoprime (Q.map iZK) ((pderivY Q).map iZK) := by
  have hmap_der : (pderivY Q).map iZK = Polynomial.derivative (Q.map iZK) := by
    simp [pderivY, Polynomial.derivative_map]
  rw [hmap_der, hQ_irred.coprime_iff_not_dvd]
  intro hdvd
  let FQ := Q.map iZK
  have hFQ_monic : FQ.Monic := hQ_monic.map iZK
  have hFQ_deg : FQ.natDegree = Q.natDegree := hQ_monic.natDegree_map iZK
  have hder_ne : Polynomial.derivative FQ ≠ 0 := by
    intro h0
    have hc := congrArg (fun p => p.coeff (Q.natDegree - 1)) h0
    simp only [Polynomial.coeff_derivative, Polynomial.coeff_zero] at hc
    rw [show Q.natDegree - 1 + 1 = Q.natDegree by omega, ← hFQ_deg,
      hFQ_monic.coeff_natDegree, one_mul] at hc
    exact Nat.cast_add_one_ne_zero (FQ.natDegree - 1) hc
  have hle : FQ.natDegree ≤ (Polynomial.derivative FQ).natDegree :=
    Polynomial.natDegree_le_of_dvd hdvd hder_ne
  have h1 := Polynomial.natDegree_derivative_le FQ
  have hFQ_ge2 : 2 ≤ FQ.natDegree := by rw [hFQ_deg]; exact hQ_deg
  omega

lemma natDegree_eq_of_associated {R : Type*} [CommRing R] [IsDomain R]
    {p q : Polynomial R} (h : Associated p q) : p.natDegree = q.natDegree := by
  rcases h with ⟨u, rfl⟩
  by_cases hp : p = 0
  · simp [hp]
  · rw [Polynomial.natDegree_mul hp u.isUnit.ne_zero,
      Polynomial.natDegree_eq_zero_of_isUnit u.isUnit, add_zero]

/-- Dichotomy on `[T_A, ∞)` for `R_seq Q j`: since `Q.map iZK` is irreducible in `(RatFunc ℚ)[Y]`,
for every `j` there is a threshold `T_R ≥ 1` beyond which `evalBiv (R_seq Q j) t y` either vanishes
on all solutions of `evalBiv Q t y = 0`, or never vanishes on any solution of `evalBiv Q t y = 0`. -/
lemma R_seq_dichotomy {Q : Polynomial (Polynomial ℤ)}
    (hQ_irred : Irreducible (Q.map iZK)) (j : ℕ) :
    (Q.map iZK ∣ (R_seq Q j).map iZK ∧
      ∃ T_R : ℝ, 1 ≤ T_R ∧ ∀ t : ℝ, T_R ≤ t →
        ∀ y : ℝ, evalBiv Q t y = 0 → evalBiv (R_seq Q j) t y = 0) ∨
    (¬ (Q.map iZK ∣ (R_seq Q j).map iZK) ∧
      ∃ T_R : ℝ, 1 ≤ T_R ∧ ∀ t : ℝ, T_R ≤ t →
        ∀ y : ℝ, evalBiv Q t y = 0 → evalBiv (R_seq Q j) t y ≠ 0) := by
  by_cases hdvd : Q.map iZK ∣ (R_seq Q j).map iZK
  · left
    refine ⟨hdvd, ?_⟩
    rcases hdvd with ⟨S_K, hSK⟩
    obtain ⟨D, S_Z, hD_ne, hSZ⟩ := clear_den_polyRatFunc S_K
    have hZ_eq : Polynomial.C D * R_seq Q j = Q * S_Z := by
      apply Polynomial.map_injective iZK iZK_injective
      rw [Polynomial.map_mul, Polynomial.map_C, hSK, Polynomial.map_mul, ← hSZ]
      ring
    obtain ⟨T_D, hTD_ge1, hTD⟩ := polyZ_eventually_ne_zero hD_ne
    refine ⟨T_D, hTD_ge1, fun t ht y hy => ?_⟩
    have hev := congrArg (fun P => evalBiv P t y) hZ_eq
    rw [evalBiv_mul, evalBiv_C, evalBiv_mul, hy, zero_mul] at hev
    exact (mul_eq_zero.mp hev).resolve_left (hTD t ht)
  · right
    refine ⟨hdvd, ?_⟩
    have hcop : IsCoprime (Q.map iZK) ((R_seq Q j).map iZK) :=
      hQ_irred.coprime_iff_not_dvd.mpr hdvd
    obtain ⟨U, V, Δ, hΔ_ne, hbez⟩ := clear_bezout_intPoly Q (R_seq Q j) hcop
    obtain ⟨T_Δ, hTΔ_ge1, hTΔ⟩ := polyZ_eventually_ne_zero hΔ_ne
    refine ⟨T_Δ, hTΔ_ge1, fun t ht y hy hR0 => ?_⟩
    have hev := congrArg (fun P => evalBiv P t y) hbez
    rw [evalBiv_add, evalBiv_mul, evalBiv_mul, evalBiv_C, hy, hR0, mul_zero, mul_zero,
      add_zero] at hev
    exact hTΔ t ht hev.symm

/-- Case A (polynomial branch): if `g k t = 0` for all `t ≥ A` along a branch `y = g 0` of
`evalBiv Q t (y t) = 0`, and `Q.map iZK` is irreducible of degree `≥ 2`, then `y` cannot take
integer values at `k` strictly increasing points `A ≤ u 0 < ... < u (k - 1)` in `ℤ`. -/
lemma branch_poly_case_at_most_k_sub_1 {Q : Polynomial (Polynomial ℤ)}
    (hQ_monic : Q.Monic) (hQ_deg : 2 ≤ Q.natDegree) (hQ_irred : Irreducible (Q.map iZK))
    {k : ℕ} (hk : 2 ≤ k) {g : ℕ → ℝ → ℝ} {A : ℝ}
    (hroot : ∀ t : ℝ, A ≤ t → evalBiv Q t (g 0 t) = 0)
    (hderiv : ∀ j < k, ∀ t : ℝ, A ≤ t → HasDerivAt (g j) (g (j + 1) t) t)
    (hgk_zero : ∀ t : ℝ, A ≤ t → g k t = 0)
    (tZ : Fin k → ℤ) (htZ_mono : StrictMono tZ) (htZ_ge : A ≤ (tZ ⟨0, by omega⟩ : ℝ))
    (yZ : Fin k → ℤ) (hyZ_eq : ∀ i : Fin k, g 0 (tZ i : ℝ) = (yZ i : ℝ)) : False := by
  have hk_pos : 0 < k := by omega
  let i_zero : Fin k := ⟨0, hk_pos⟩
  let i_last : Fin k := ⟨k - 1, by omega⟩
  -- Construct the rational Lagrange polynomial `P_Q ∈ ℚ[X]` through `(tZ i, yZ i)`:
  let P_Q : Polynomial ℚ :=
    ∑ i : Fin k,
      Polynomial.C ((yZ i : ℚ) / ∏ j ∈ Finset.univ.erase i, ((tZ i : ℚ) - (tZ j : ℚ))) *
        ∏ j ∈ Finset.univ.erase i, (Polynomial.X - Polynomial.C (tZ j : ℚ))
  -- For EVERY `t > (tZ i_last : ℝ)`, applying `divided_diff_eq_g_seq` to `(tZ 0, ..., tZ (k-1), t)`
  -- shows `g 0 t = (P_Q.map (Rat.castHom ℝ)).eval t`!
  have hy_eq_PQ : ∀ t : ℝ, (tZ i_last : ℝ) < t →
      g 0 t = (P_Q.map (Rat.castHom ℝ)).eval t := by
    intro t ht_gt
    let u : Fin (k + 1) → ℝ := Fin.snoc (fun i : Fin k => (tZ i : ℝ)) t
    have hu_mono : StrictMono u := by
      refine Fin.strictMono_iff_lt_succ.mpr fun i => ?_
      by_cases hi : i.val + 1 < k
      · have h1 : Fin.castSucc i = Fin.castSucc (⟨i.val, by omega⟩ : Fin k) := by ext; rfl
        have h2 : i.succ = Fin.castSucc (⟨i.val + 1, hi⟩ : Fin k) := by ext; rfl
        rw [h1, h2]
        dsimp only [u]
        rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
        exact Int.cast_lt.mpr (htZ_mono (by change i.val < i.val + 1; omega))
      · have hik : i.val = k - 1 := by omega
        have h1 : Fin.castSucc i = Fin.castSucc i_last := by ext; exact hik
        have h2 : i.succ = Fin.last k := by ext; dsimp; omega
        rw [h1, h2]
        dsimp only [u]
        rw [Fin.snoc_castSucc, Fin.snoc_last]
        exact ht_gt
    have hu0 : A ≤ u 0 := by
      have h0 : (0 : Fin (k + 1)) = Fin.castSucc i_zero := by ext; rfl
      rw [h0]; dsimp only [u]; rw [Fin.snoc_castSucc]; exact htZ_ge
    obtain ⟨ξ, hξ_mem, hdd⟩ := divided_diff_eq_g_seq hderiv hu_mono hu0
    rw [hgk_zero ξ (le_trans hu0 hξ_mem.1)] at hdd
    have hfac_ne : (Nat.factorial k : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hsum_zero : ∑ i : Fin (k + 1), g 0 (u i) /
        ∏ j ∈ Finset.univ.erase i, (u i - u j) = 0 :=
      (mul_eq_zero.mp hdd).resolve_left hfac_ne
    rw [Fin.sum_univ_castSucc] at hsum_zero
    have hlast_prod_ne : (∏ j : Fin k, (t - (tZ j : ℝ))) ≠ 0 := by
      refine Finset.prod_ne_zero_iff.mpr fun j _ => sub_ne_zero.mpr (ne_of_gt ?_)
      exact lt_of_le_of_lt
        (Int.cast_le.mpr (htZ_mono.monotone (by change j.val ≤ k - 1; omega))) ht_gt
    -- Simplify the last term `i = Fin.last k`:
    have hlast_term : g 0 (u (Fin.last k)) /
        (∏ j ∈ Finset.univ.erase (Fin.last k), (u (Fin.last k) - u j)) =
        g 0 t / ∏ j : Fin k, (t - (tZ j : ℝ)) := by
      have huL : u (Fin.last k) = t := by dsimp [u]; exact Fin.snoc_last _ _
      rw [huL]
      congr 1
      have herase : Finset.univ.erase (Fin.last k) =
          Finset.univ.image (Fin.castSucc : Fin k → Fin (k + 1)) := by
        ext m
        simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_image]
        constructor
        · intro hm
          exact ⟨m.castPred hm, trivial, Fin.castSucc_castPred m hm⟩
        · rintro ⟨j, _, rfl⟩
          exact Fin.castSucc_ne_last j
      rw [herase, Finset.prod_image (fun _ _ _ _ h => Fin.castSucc_inj.mp h)]
      refine Finset.prod_congr rfl fun j _ => ?_
      dsimp only [u]; rw [Fin.snoc_castSucc]
    -- Simplify each `i = Fin.castSucc i₀` (`i₀ : Fin k`) after multiplying by `∏ (t - tZ j)`:
    have hi_term : ∀ i₀ : Fin k,
        (∏ j : Fin k, (t - (tZ j : ℝ))) *
          (g 0 (u (Fin.castSucc i₀)) /
            ∏ m ∈ Finset.univ.erase (Fin.castSucc i₀), (u (Fin.castSucc i₀) - u m)) =
        - (((yZ i₀ : ℝ) / ∏ j ∈ Finset.univ.erase i₀, ((tZ i₀ : ℝ) - (tZ j : ℝ))) *
            ∏ j ∈ Finset.univ.erase i₀, (t - (tZ j : ℝ))) := by
      intro i₀
      have hui : u (Fin.castSucc i₀) = (tZ i₀ : ℝ) := by dsimp [u]; exact Fin.snoc_castSucc _ _ _
      rw [hui, hyZ_eq i₀]
      have herase_split : Finset.univ.erase (Fin.castSucc i₀) =
          insert (Fin.last k)
            ((Finset.univ.erase i₀).image (Fin.castSucc : Fin k → Fin (k + 1))) := by
        ext m
        simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_insert,
          Finset.mem_image]
        refine Fin.lastCases ?_ ?_ m
        · simp [(Fin.castSucc_ne_last i₀).symm]
        · intro j
          simp [Fin.castSucc_inj, Fin.castSucc_ne_last j]
      have hnot_mem : Fin.last k ∉
          (Finset.univ.erase i₀).image (Fin.castSucc : Fin k → Fin (k + 1)) := by
        simp [Fin.castSucc_ne_last]
      rw [herase_split, Finset.prod_insert hnot_mem,
        Finset.prod_image (fun _ _ _ _ h => Fin.castSucc_inj.mp h)]
      have huL : u (Fin.last k) = t := by dsimp only [u]; exact Fin.snoc_last _ _
      rw [huL]
      have hprod_eq : (∏ x ∈ Finset.univ.erase i₀, ((tZ i₀ : ℝ) - u (Fin.castSucc x))) =
          ∏ x ∈ Finset.univ.erase i₀, ((tZ i₀ : ℝ) - (tZ x : ℝ)) := by
        refine Finset.prod_congr rfl fun x _ => ?_
        dsimp only [u]; rw [Fin.snoc_castSucc]
      rw [hprod_eq]
      have htop_split : (∏ j : Fin k, (t - (tZ j : ℝ))) =
          (t - (tZ i₀ : ℝ)) * ∏ j ∈ Finset.univ.erase i₀, (t - (tZ j : ℝ)) :=
        (Finset.mul_prod_erase Finset.univ (fun j : Fin k => t - (tZ j : ℝ))
          (Finset.mem_univ i₀)).symm
      rw [htop_split]
      have h_ti_ne : (tZ i₀ : ℝ) - t ≠ 0 := by
        intro h0
        have : t = (tZ i₀ : ℝ) := by linarith
        have hle : (tZ i₀ : ℝ) ≤ (tZ i_last : ℝ) :=
          Int.cast_le.mpr (htZ_mono.monotone (by change i₀.val ≤ k - 1; omega))
        linarith
      have h_cancel : (t - (tZ i₀ : ℝ)) = - ((tZ i₀ : ℝ) - t) := by ring
      rw [h_cancel]
      field_simp [h_ti_ne]
    rw [hlast_term] at hsum_zero
    have hmul := congrArg (fun z => (∏ j : Fin k, (t - (tZ j : ℝ))) * z) hsum_zero
    simp only [mul_add, mul_zero, Finset.mul_sum] at hmul
    rw [Finset.sum_congr rfl (fun i₀ _ => hi_term i₀),
      mul_div_cancel₀ _ hlast_prod_ne, Finset.sum_neg_distrib] at hmul
    have hPQ_eval : (P_Q.map (Rat.castHom ℝ)).eval t =
        ∑ i₀ : Fin k,
          ((yZ i₀ : ℝ) / ∏ j ∈ Finset.univ.erase i₀, ((tZ i₀ : ℝ) - (tZ j : ℝ))) *
            ∏ j ∈ Finset.univ.erase i₀, (t - (tZ j : ℝ)) := by
      let evR : Polynomial ℚ →+* ℝ :=
        (Polynomial.evalRingHom t).comp (Polynomial.mapRingHom (Rat.castHom ℝ))
      change evR P_Q = _
      dsimp only [P_Q]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i₀ _ => ?_
      rw [map_mul, map_prod]
      congr 1
      · dsimp [evR]; simp
      · refine Finset.prod_congr rfl fun j _ => ?_
        dsimp [evR]; simp
    rw [← hPQ_eval] at hmul
    linarith
  -- Substitute `P_Q` into `Q` inside `ℚ[T]`:
  let Q_QT : Polynomial (Polynomial ℚ) := Q.map iZQ
  let H_Q : Polynomial ℚ := Q_QT.eval P_Q
  -- Show `(H_Q.map (Rat.castHom ℝ)).eval t = 0` for all `t > max A (tZ i_last)`!
  have hHQ_real : ∀ t : ℝ, max A (tZ i_last : ℝ) < t →
      (H_Q.map (Rat.castHom ℝ)).eval t = 0 := by
    intro t ht
    have ht_A : A ≤ t := le_of_lt (lt_of_le_of_lt (le_max_left _ _) ht)
    have ht_last : (tZ i_last : ℝ) < t := lt_of_le_of_lt (le_max_right _ _) ht
    have h0 := hroot t ht_A
    rw [hy_eq_PQ t ht_last] at h0
    have heq_ev : (H_Q.map (Rat.castHom ℝ)).eval t =
        evalBiv Q t ((P_Q.map (Rat.castHom ℝ)).eval t) := by
      dsimp only [H_Q, Q_QT]
      have hdeg_le : (Q.map iZQ).natDegree ≤ Q.natDegree := Polynomial.natDegree_map_le
      have hsum1 : (Q.map iZQ).eval P_Q =
          ∑ m ∈ Finset.range (Q.natDegree + 1), (Q.map iZQ).coeff m * P_Q ^ m :=
        Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg_le) P_Q
      rw [hsum1, Polynomial.eval_map, Polynomial.eval₂_finsetSum, evalBiv_eq_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.coeff_map]
      congr 1
      · dsimp [iZQ]
        rw [Polynomial.aeval_def, Polynomial.eval₂_map]
        rfl
      · rw [Polynomial.eval_map]
    rw [heq_ev, h0]
  -- A polynomial `H_Q ∈ ℚ[T]` whose real image vanishes on `(B_max, ∞)` must be `0`!
  have hHQ_zero : H_Q = 0 := by
    by_contra hne
    have hR_ne : H_Q.map (Rat.castHom ℝ) ≠ 0 := fun h =>
      hne (Polynomial.map_injective (Rat.castHom ℝ) Rat.cast_injective (by simpa using h))
    let B_nat : ℕ := ⌈max A (tZ i_last : ℝ)⌉₊ + 1
    let pts : Finset ℝ := (Finset.range (H_Q.natDegree + 1)).image fun n : ℕ => ((B_nat + n : ℕ) : ℝ)
    have hpts_sub : pts ⊆ (H_Q.map (Rat.castHom ℝ)).roots.toFinset := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨n, _, rfl⟩
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hR_ne, Polynomial.IsRoot]
      apply hHQ_real
      have hceil := Nat.le_ceil (max A (tZ i_last : ℝ))
      push_cast [B_nat]
      linarith
    have hcard_pts : pts.card = H_Q.natDegree + 1 := by
      rw [Finset.card_image_of_injective]
      · exact Finset.card_range _
      · intro n₁ n₂ hEq
        have : B_nat + n₁ = B_nat + n₂ := Nat.cast_injective hEq
        omega
    have hle1 : pts.card ≤ (H_Q.map (Rat.castHom ℝ)).roots.toFinset.card :=
      Finset.card_le_card hpts_sub
    have hle2 : (H_Q.map (Rat.castHom ℝ)).roots.toFinset.card ≤ H_Q.natDegree := by
      calc (H_Q.map (Rat.castHom ℝ)).roots.toFinset.card
          ≤ (H_Q.map (Rat.castHom ℝ)).roots.card := Multiset.toFinset_card_le _
        _ ≤ (H_Q.map (Rat.castHom ℝ)).natDegree := Polynomial.card_roots' _
        _ ≤ H_Q.natDegree := Polynomial.natDegree_map_le
    omega
  -- `H_Q = 0` means `iQK P_Q ∈ RatFunc ℚ` is a root of `Q.map iZK`, contradicting irreducibility!
  have hroot_K : (Q.map iZK).IsRoot (iQK P_Q) := by
    rw [Polynomial.IsRoot]
    have hmap : Q.map iZK = Q_QT.map iQK := by
      dsimp [Q_QT, iZK]; rw [Polynomial.map_map]
    rw [hmap, Polynomial.eval_map]
    have hev : Polynomial.eval₂ iQK (iQK P_Q) Q_QT = iQK (Q_QT.eval P_Q) := by
      calc Polynomial.eval₂ iQK (iQK P_Q) Q_QT
          = ∑ m ∈ Finset.range (Q_QT.natDegree + 1),
              iQK (Q_QT.coeff m) * (iQK P_Q) ^ m :=
            Polynomial.eval₂_eq_sum_range iQK (iQK P_Q)
        _ = ∑ m ∈ Finset.range (Q_QT.natDegree + 1),
              iQK (Q_QT.coeff m * P_Q ^ m) :=
            Finset.sum_congr rfl fun m _ => by rw [map_mul, map_pow]
        _ = iQK (Q_QT.eval P_Q) := by rw [Polynomial.eval_eq_sum_range, map_sum]
    rw [hev]
    change iQK H_Q = 0
    rw [hHQ_zero, map_zero]
  have hdvd_lin : (Polynomial.X - Polynomial.C (iQK P_Q)) ∣ Q.map iZK :=
    Polynomial.dvd_iff_isRoot.mpr hroot_K
  rcases hQ_irred.dvd_iff.mp hdvd_lin with hunit | hassoc
  · exact Polynomial.not_isUnit_X_sub_C _ hunit
  · have hdeg1 : (Polynomial.X - Polynomial.C (iQK P_Q)).natDegree = 1 :=
      Polynomial.natDegree_X_sub_C _
    have hdegQ : (Q.map iZK).natDegree =
        (Polynomial.X - Polynomial.C (iQK P_Q)).natDegree :=
      natDegree_eq_of_associated hassoc
    have hdeg_map : (Q.map iZK).natDegree = Q.natDegree := hQ_monic.natDegree_map iZK
    omega

/-- Case B (non-vanishing `k`-th derivative): if `∀ t ≥ A, g k t ≠ 0` and `t ^ 2 * |g k t| ≤ C_k`,
then for `m > C_k` (`m ≥ A`) and `L ^ (k * (k + 1)) ≤ m`, `g 0` takes integer values at at most `k`
integers in `[m, m + L)`. -/
lemma branch_nonpoly_case_at_most_k
    {k : ℕ} (_hk : 2 ≤ k) {g : ℕ → ℝ → ℝ} {A C_k : ℝ}
    (_hA : 1 ≤ A) (hCk : 0 < C_k)
    (hderiv : ∀ j < k, ∀ t : ℝ, A ≤ t → HasDerivAt (g j) (g (j + 1) t) t)
    (hgk_ne : ∀ t : ℝ, A ≤ t → g k t ≠ 0)
    (hgk_bound : ∀ t : ℝ, A ≤ t → t ^ 2 * |g k t| ≤ C_k)
    {m L : ℕ} (hm_A : A ≤ (m : ℝ)) (hm_Ck : C_k < (m : ℝ))
    (_hL_pos : 1 ≤ L) (hL_pow : L ^ (k * (k + 1)) ≤ m)
    (S_int : Finset ℕ) (hS_sub : S_int ⊆ Finset.Ico m (m + L))
    (hS_hit : ∀ t ∈ S_int, ∃ y : ℤ, g 0 (t : ℝ) = (y : ℝ)) :
    S_int.card ≤ k := by
  classical
  by_contra hgt
  push Not at hgt
  obtain ⟨Sub, hSub_sub, hSub_card⟩ := Finset.exists_subset_card_eq (by omega : k + 1 ≤ S_int.card)
  let emb : Fin (k + 1) ↪o ℕ := Sub.orderEmbOfFin hSub_card
  let u : Fin (k + 1) → ℝ := fun i => (emb i : ℝ)
  have hu_mono : StrictMono u := fun i₁ i₂ hlt => Nat.cast_lt.mpr (emb.strictMono hlt)
  have hu_in_S : ∀ i : Fin (k + 1), emb i ∈ S_int := fun i =>
    hSub_sub (Sub.orderEmbOfFin_mem hSub_card i)
  have hu_Ico : ∀ i : Fin (k + 1), m ≤ emb i ∧ emb i < m + L := fun i =>
    Finset.mem_Ico.mp (hS_sub (hu_in_S i))
  have hu0_ge_A : A ≤ u 0 := le_trans hm_A (Nat.cast_le.mpr (hu_Ico 0).1)
  choose yZ hyZ using fun (i : Fin (k + 1)) => hS_hit (emb i) (hu_in_S i)
  obtain ⟨ξ, hξ_mem, hdd⟩ := divided_diff_eq_g_seq hderiv hu_mono hu0_ge_A
  have hξ_ge_A : A ≤ ξ := le_trans hu0_ge_A hξ_mem.1
  have hξ_ge_m : (m : ℝ) ≤ ξ :=
    le_trans (Nat.cast_le.mpr (hu_Ico 0).1) hξ_mem.1
  have hm_pos : (0 : ℝ) < (m : ℝ) := lt_trans hCk hm_Ck
  let c_k : ℝ := ∑ i : Fin (k + 1), g 0 (u i) / ∏ j ∈ Finset.univ.erase i, (u i - u j)
  have hck_ne : c_k ≠ 0 := by
    intro h0
    have hdd_eq : (Nat.factorial k : ℝ) * c_k = g k ξ := hdd
    rw [h0, mul_zero] at hdd_eq
    exact hgk_ne ξ hξ_ge_A hdd_eq.symm
  have hck_upper : (m : ℝ) ^ 2 * |c_k| ≤ C_k := by
    have hfac_ge1 : (1 : ℝ) ≤ (Nat.factorial k : ℝ) := by
      exact_mod_cast Nat.factorial_pos k
    have habs_dd : (Nat.factorial k : ℝ) * |c_k| = |g k ξ| := by
      have := congrArg abs hdd
      rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (Nat.factorial k : ℝ))] at this
      exact this
    have hck_le_gk : |c_k| ≤ |g k ξ| := by
      calc |c_k| = 1 * |c_k| := (one_mul _).symm
        _ ≤ (Nat.factorial k : ℝ) * |c_k| := mul_le_mul_of_nonneg_right hfac_ge1 (abs_nonneg _)
        _ = |g k ξ| := habs_dd
    calc (m : ℝ) ^ 2 * |c_k|
        ≤ ξ ^ 2 * |c_k| := mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (le_of_lt hm_pos) hξ_ge_m 2) (abs_nonneg _)
      _ ≤ ξ ^ 2 * |g k ξ| := mul_le_mul_of_nonneg_left hck_le_gk (by positivity)
      _ ≤ C_k := hgk_bound ξ hξ_ge_A
  let D_i : Fin (k + 1) → ℤ := fun i =>
    ∏ j ∈ Finset.univ.erase i, ((emb i : ℤ) - (emb j : ℤ))
  let D_all : ℤ := ∏ i : Fin (k + 1), D_i i
  let N_int : ℤ := ∑ i : Fin (k + 1),
    yZ i * ∏ i' ∈ Finset.univ.erase i, D_i i'
  have hDi_cast : ∀ i : Fin (k + 1), (D_i i : ℝ) =
      ∏ j ∈ Finset.univ.erase i, (u i - u j) := by
    intro i; dsimp [D_i, u]; push_cast; rfl
  have hDi_ne_real : ∀ i : Fin (k + 1), (D_i i : ℝ) ≠ 0 := by
    intro i
    rw [hDi_cast]
    refine Finset.prod_ne_zero_iff.mpr fun j hj => ?_
    exact sub_ne_zero.mpr (hu_mono.injective.ne (Finset.ne_of_mem_erase hj).symm)
  have hDall_mul_ck : (D_all : ℝ) * c_k = (N_int : ℝ) := by
    dsimp [c_k, N_int]
    rw [Finset.mul_sum, Int.cast_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hyZ i, ← hDi_cast i]
    have hsplit : D_all = D_i i * ∏ i' ∈ Finset.univ.erase i, D_i i' :=
      (Finset.mul_prod_erase Finset.univ D_i (Finset.mem_univ i)).symm
    rw [hsplit, Int.cast_mul, Int.cast_mul]
    have hne := hDi_ne_real i
    field_simp [hne]
  have hN_ne : N_int ≠ 0 := by
    intro h0
    have hD_ne : (D_all : ℝ) ≠ 0 := by
      dsimp [D_all]; rw [Int.cast_prod]
      exact Finset.prod_ne_zero_iff.mpr fun i _ => hDi_ne_real i
    have : (D_all : ℝ) * c_k = 0 := by rw [hDall_mul_ck, h0, Int.cast_zero]
    exact mul_ne_zero hD_ne hck_ne this
  have hN_abs_ge1 : (1 : ℝ) ≤ |(N_int : ℝ)| := by
    have : (1 : ℤ) ≤ |N_int| := Int.one_le_abs hN_ne
    exact_mod_cast this
  have hDall_abs_le : |(D_all : ℝ)| ≤ (m : ℝ) := by
    have hDi_abs : ∀ i : Fin (k + 1), |(D_i i : ℝ)| ≤ (L : ℝ) ^ k := by
      intro i
      rw [hDi_cast, Finset.abs_prod]
      have hcard : (Finset.univ.erase i : Finset (Fin (k + 1))).card = k := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]; omega
      calc ∏ j ∈ Finset.univ.erase i, |u i - u j|
          ≤ ∏ _j ∈ Finset.univ.erase i, (L : ℝ) := by
            refine Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun j _ => ?_
            have hi := hu_Ico i
            have hj := hu_Ico j
            have h1 : (m : ℝ) ≤ u i ∧ u i < (m : ℝ) + (L : ℝ) := by
              dsimp [u]; exact ⟨by exact_mod_cast hi.1, by exact_mod_cast hi.2⟩
            have h2 : (m : ℝ) ≤ u j ∧ u j < (m : ℝ) + (L : ℝ) := by
              dsimp [u]; exact ⟨by exact_mod_cast hj.1, by exact_mod_cast hj.2⟩
            rw [abs_le]
            exact ⟨by linarith, by linarith⟩
        _ = (L : ℝ) ^ k := by rw [Finset.prod_const, hcard]
    have hDall_cast : |(D_all : ℝ)| = ∏ i : Fin (k + 1), |(D_i i : ℝ)| := by
      dsimp [D_all]; rw [Int.cast_prod, Finset.abs_prod]
    rw [hDall_cast]
    calc ∏ i : Fin (k + 1), |(D_i i : ℝ)|
        ≤ ∏ _i : Fin (k + 1), (L : ℝ) ^ k :=
          Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun i _ => hDi_abs i
      _ = ((L : ℝ) ^ k) ^ (k + 1) := by rw [Finset.prod_const, Finset.card_fin]
      _ = (L : ℝ) ^ (k * (k + 1)) := (pow_mul (L : ℝ) k (k + 1)).symm
      _ ≤ (m : ℝ) := by exact_mod_cast hL_pow
  -- Combine `(1 : ℝ) ≤ |N_int| = |D_all| * |c_k| ≤ m * |c_k|` with `m ^ 2 * |c_k| ≤ C_k`:
  have hm_mul_ck : (1 : ℝ) ≤ (m : ℝ) * |c_k| := by
    calc (1 : ℝ) ≤ |(N_int : ℝ)| := hN_abs_ge1
      _ = |(D_all : ℝ) * c_k| := by rw [hDall_mul_ck]
      _ = |(D_all : ℝ)| * |c_k| := abs_mul _ _
      _ ≤ (m : ℝ) * |c_k| := mul_le_mul_of_nonneg_right hDall_abs_le (abs_nonneg _)
  have hm_le_Ck : (m : ℝ) ≤ C_k := by
    calc (m : ℝ) = (m : ℝ) * 1 := (mul_one _).symm
      _ ≤ (m : ℝ) * ((m : ℝ) * |c_k|) := mul_le_mul_of_nonneg_left hm_mul_ck (le_of_lt hm_pos)
      _ = (m : ℝ) ^ 2 * |c_k| := by ring
      _ ≤ C_k := hck_upper
  linarith

/-- **Dörge's Single-Polynomial Bound**: for any monic `Q ∈ ℤ[T][Y]` of `Y`-degree `d ≥ 2` whose
image in `(RatFunc ℚ)[Y]` is irreducible, there exist `k ≥ 2` and `M_thresh ≥ 1` such that every
integer block `[m, m + L)` with `m ≥ M_thresh`, `1 ≤ L`, and `L ^ (k * (k + 1)) ≤ m` contains at
most `d * k` integers `t` for which `Q(t, Y) = 0` has an integer root `y ∈ ℤ`. -/
theorem dorge_single_poly_bound
    (Q : Polynomial (Polynomial ℤ))
    (hQ_monic : Q.Monic)
    (hQ_deg : 2 ≤ Q.natDegree)
    (hQ_irred : Irreducible (Q.map iZK)) :
    ∃ (k : ℕ) (M_thresh : ℕ), 2 ≤ k ∧ 1 ≤ M_thresh ∧
      ∀ (m L : ℕ), M_thresh ≤ m → 1 ≤ L → L ^ (k * (k + 1)) ≤ m →
        ∀ (Target : Finset ℕ), Target ⊆ Finset.Ico m (m + L) →
          (∀ t ∈ Target, ∃ y : ℤ, ((Q.map (Polynomial.evalRingHom (t : ℤ))).eval y) = 0) →
          Target.card ≤ Q.natDegree * k := by
  classical
  -- Step 1: Separability threshold `T_disc ≥ 1` from `IsCoprime (Q.map iZK) ((pderivY Q).map iZK)`:
  have hcop_disc := isCoprime_pderivY_of_irreducible hQ_monic hQ_deg hQ_irred
  obtain ⟨U_d, V_d, Δ_d, hΔ_d_ne, hbez_d⟩ := clear_bezout_intPoly Q (pderivY Q) hcop_disc
  obtain ⟨T_disc, hT_disc_ge1, hT_disc⟩ := polyZ_eventually_ne_zero hΔ_d_ne
  have hsep_on : ∀ t : ℝ, T_disc ≤ t → ∀ y : ℝ, evalBiv Q t y = 0 → evalBiv (pderivY Q) t y ≠ 0 := by
    intro t ht y hy hY0
    have hev := congrArg (fun P => evalBiv P t y) hbez_d
    rw [evalBiv_add, evalBiv_mul, evalBiv_mul, evalBiv_C, hy, hY0, mul_zero, mul_zero,
      add_zero] at hev
    exact hT_disc t ht hev.symm
  -- Step 2: Global sorted branches `branch : Fin r → ℝ → ℝ` on `[T_disc + 1, ∞)` (`r ≤ Q.natDegree`):
  obtain ⟨r, branch, hr_le, hbranch_iff, hbranch_root, hbranch_deriv⟩ :=
    global_branches_on_Ici hQ_monic hT_disc_ge1 hsep_on
  -- Step 3: Polynomial root growth `|y| ≤ C₀ * t ^ M` (`k := M + 2 ≥ 2`):
  obtain ⟨M, C₀, hC₀_pos, hroot_bound⟩ := evalBiv_root_bound hQ_monic
  let k : ℕ := M + 2
  have hk_ge2 : 2 ≤ k := by omega
  -- Step 4: Uniform threshold `A₀ ≥ T_disc + 1` beyond which EVERY `R_seq Q (j + 2)` (`j < k`)
  -- satisfies its constant-zero / non-vanishing dichotomy!
  have hex_TR : ∀ j : ℕ, ∃ T_R : ℝ, 1 ≤ T_R ∧
      ((Q.map iZK ∣ (R_seq Q j).map iZK ∧
          ∀ t : ℝ, T_R ≤ t → ∀ y : ℝ, evalBiv Q t y = 0 → evalBiv (R_seq Q j) t y = 0) ∨
       (¬ (Q.map iZK ∣ (R_seq Q j).map iZK) ∧
          ∀ t : ℝ, T_R ≤ t → ∀ y : ℝ, evalBiv Q t y = 0 → evalBiv (R_seq Q j) t y ≠ 0)) := by
    intro j
    rcases R_seq_dichotomy hQ_irred j with ⟨hd, T_R, h1, h2⟩ | ⟨hnd, T_R, h1, h2⟩
    · exact ⟨T_R, h1, Or.inl ⟨hd, h2⟩⟩
    · exact ⟨T_R, h1, Or.inr ⟨hnd, h2⟩⟩
  choose TR_fn hTR_ge1 hTR_dich using hex_TR
  let A₀ : ℝ := (T_disc + 1) + ∑ j ∈ Finset.range (k + 3), TR_fn j
  have hA₀_ge_T1 : T_disc + 1 ≤ A₀ := by
    have : 0 ≤ ∑ j ∈ Finset.range (k + 3), TR_fn j :=
      Finset.sum_nonneg fun j _ => le_trans zero_le_one (hTR_ge1 j)
    dsimp [A₀]; linarith
  have hA₀_ge1 : 1 ≤ A₀ := by linarith
  have hA₀_ge_TR : ∀ j < k + 3, TR_fn j ≤ A₀ := by
    intro j hj
    have hsub : TR_fn j ≤ ∑ m ∈ Finset.range (k + 3), TR_fn m :=
      Finset.single_le_sum (fun m _ => le_trans zero_le_one (hTR_ge1 m))
        (Finset.mem_range.mpr hj)
    dsimp [A₀]; linarith
  -- Step 5: For each branch `i : Fin r`, apply `iterated_mvt_inv_sq_bound` to `g_seq Q (branch i)`:
  let A₁ : ℝ := (2 : ℝ) ^ k * A₀
  have hA₁_ge_A₀ : A₀ ≤ A₁ := by
    have : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
    dsimp [A₁]; nlinarith
  have hA₁_ge1 : 1 ≤ A₁ := le_trans hA₀_ge1 hA₁_ge_A₀
  have hbranch_Ck : ∀ i : Fin r, ∃ C_k : ℝ, 0 < C_k ∧
      ∀ t : ℝ, A₁ ≤ t → t ^ 2 * |g_seq Q (branch i) k t| ≤ C_k := by
    intro i
    refine iterated_mvt_inv_sq_bound (g := g_seq Q (branch i)) hA₀_ge1 hC₀_pos ?_ ?_ ?_
    · intro t ht
      rw [g_seq_zero]
      exact hroot_bound t (le_trans hA₀_ge1 ht) (branch i t)
        (hbranch_root i t (le_trans hA₀_ge_T1 ht))
    · intro j t ht
      have ht1 : T_disc + 1 ≤ t := le_trans hA₀_ge_T1 ht
      have ht0 : T_disc ≤ t := by linarith
      exact hasDerivAt_g_seq Q (hsep_on t ht0 (branch i t) (hbranch_root i t ht1))
        (hbranch_deriv i t ht1) j
    · intro j hj
      have hj_lt : j + 2 < k + 3 := by omega
      rcases hTR_dich (j + 2) with ⟨_, hzero⟩ | ⟨_, hne⟩
      · left
        intro t ht
        unfold g_seq
        rw [hzero t (le_trans (hA₀_ge_TR (j + 2) hj_lt) ht) (branch i t)
          (hbranch_root i t (le_trans hA₀_ge_T1 ht)), zero_div]
      · right
        intro t ht
        unfold g_seq
        have ht1 : T_disc + 1 ≤ t := le_trans hA₀_ge_T1 ht
        have ht0 : T_disc ≤ t := by linarith
        have hnum := hne t (le_trans (hA₀_ge_TR (j + 2) hj_lt) ht) (branch i t)
          (hbranch_root i t ht1)
        have hden := pow_ne_zero (2 * (j + 2))
          (hsep_on t ht0 (branch i t) (hbranch_root i t ht1))
        exact div_ne_zero hnum hden
  choose Ck_fn hCk_pos hCk_bound using hbranch_Ck
  let C_max : ℝ := 1 + ∑ i : Fin r, Ck_fn i
  let M_thresh : ℕ := ⌈max A₁ C_max⌉₊ + 1
  have hM_ge1 : 1 ≤ M_thresh := by dsimp [M_thresh]; omega
  refine ⟨k, M_thresh, hk_ge2, hM_ge1, fun m L hm hL_pos hL_pow Target hT_Ico hT_hit => ?_⟩
  have hm_gt_max : max A₁ C_max < (m : ℝ) := by
    have h1 := Nat.le_ceil (max A₁ C_max)
    have h2 : (M_thresh : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm
    push_cast [M_thresh] at h2
    linarith
  have hm_ge_A₁ : A₁ ≤ (m : ℝ) := le_of_lt (lt_of_le_of_lt (le_max_left _ _) hm_gt_max)
  have hm_gt_Cmax : C_max < (m : ℝ) := lt_of_le_of_lt (le_max_right _ _) hm_gt_max
  let BrSet : Fin r → Finset ℕ := fun i =>
    (Finset.Ico m (m + L)).filter
      (fun t : ℕ => ∃ y : ℤ, g_seq Q (branch i) 0 (t : ℝ) = (y : ℝ))
  have hTarget_sub : Target ⊆ Finset.univ.biUnion BrSet := by
    intro t ht
    have ht_Ico := hT_Ico ht
    obtain ⟨y, hyZ⟩ := hT_hit t ht
    have ht_ge_T1 : T_disc + 1 ≤ (t : ℝ) := by
      have : (m : ℝ) ≤ (t : ℝ) := Nat.cast_le.mpr (Finset.mem_Ico.mp ht_Ico).1
      linarith
    have hev_real : evalBiv Q (t : ℝ) (y : ℝ) = 0 := by
      have := evalBiv_int_eq Q (t : ℤ) y
      simp only [Int.cast_natCast] at this
      rw [this, hyZ, Int.cast_zero]
    obtain ⟨i, hi_eq⟩ := (hbranch_iff (t : ℝ) ht_ge_T1 (y : ℝ)).mp hev_real
    refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_filter.mpr ⟨ht_Ico, y, ?_⟩⟩
    rw [g_seq_zero, hi_eq]
  -- Bound each `(BrSet i).card ≤ k` using Case A or Case B!
  have hBr_le : ∀ i : Fin r, (BrSet i).card ≤ k := by
    intro i
    have hderiv_i : ∀ j < k, ∀ t : ℝ, A₁ ≤ t →
        HasDerivAt (g_seq Q (branch i) j) (g_seq Q (branch i) (j + 1) t) t := by
      intro j _ t ht
      have ht1 : T_disc + 1 ≤ t := le_trans hA₀_ge_T1 (le_trans hA₁_ge_A₀ ht)
      have ht0 : T_disc ≤ t := by linarith
      exact hasDerivAt_g_seq Q (hsep_on t ht0 (branch i t) (hbranch_root i t ht1))
        (hbranch_deriv i t ht1) j
    have hk_lt : k < k + 3 := by omega
    rcases hTR_dich k with ⟨_, hzero_k⟩ | ⟨_, hne_k⟩
    · -- Case A: `g_seq Q (branch i) k t = 0` on `[A₁, ∞)` => `(BrSet i).card < k ≤ k`!
      by_contra hgt_k
      push Not at hgt_k
      obtain ⟨Sub, hSub_sub, hSub_card⟩ :=
        Finset.exists_subset_card_eq (by omega : k ≤ (BrSet i).card)
      let emb : Fin k ↪o ℕ := Sub.orderEmbOfFin hSub_card
      let tZ : Fin k → ℤ := fun idx => (emb idx : ℤ)
      have htZ_mono : StrictMono tZ := fun a b hab => Int.ofNat_lt.mpr (emb.strictMono hab)
      have hin_Br : ∀ idx : Fin k, emb idx ∈ BrSet i := fun idx =>
        hSub_sub (Sub.orderEmbOfFin_mem hSub_card idx)
      have htZ0_ge : A₁ ≤ (tZ ⟨0, by omega⟩ : ℝ) := by
        have hmem := (Finset.mem_Ico.mp (Finset.mem_filter.mp (hin_Br ⟨0, by omega⟩)).1).1
        have hcast : (m : ℝ) ≤ (tZ ⟨0, by omega⟩ : ℝ) := by
          dsimp [tZ]; exact_mod_cast hmem
        exact le_trans hm_ge_A₁ hcast
      choose yZ hyZ using fun (idx : Fin k) => (Finset.mem_filter.mp (hin_Br idx)).2
      exact branch_poly_case_at_most_k_sub_1 hQ_monic hQ_deg hQ_irred hk_ge2
        (A := A₁)
        (fun t ht => by
          rw [g_seq_zero]
          exact hbranch_root i t (le_trans hA₀_ge_T1 (le_trans hA₁_ge_A₀ ht)))
        hderiv_i
        (fun t ht => by
          unfold g_seq
          rw [hzero_k t (le_trans (hA₀_ge_TR k hk_lt) (le_trans hA₁_ge_A₀ ht)) (branch i t)
            (hbranch_root i t (le_trans hA₀_ge_T1 (le_trans hA₁_ge_A₀ ht))), zero_div])
        tZ htZ_mono htZ0_ge yZ
        (fun idx => by dsimp [tZ]; simpa using hyZ idx)
    · -- Case B: `g_seq Q (branch i) k t ≠ 0` on `[A₁, ∞)`:
      have hm_Ck : Ck_fn i < (m : ℝ) := by
        have hle : Ck_fn i ≤ ∑ j : Fin r, Ck_fn j :=
          Finset.single_le_sum (fun j _ => le_of_lt (hCk_pos j)) (Finset.mem_univ i)
        have hCmax_def : C_max = 1 + ∑ j : Fin r, Ck_fn j := rfl
        linarith
      exact branch_nonpoly_case_at_most_k hk_ge2 hA₁_ge1 (hCk_pos i) hderiv_i
        (fun t ht => by
          unfold g_seq
          have ht1 : T_disc + 1 ≤ t := le_trans hA₀_ge_T1 (le_trans hA₁_ge_A₀ ht)
          have ht0 : T_disc ≤ t := by linarith
          exact div_ne_zero
            (hne_k t (le_trans (hA₀_ge_TR k hk_lt) (le_trans hA₁_ge_A₀ ht)) (branch i t)
              (hbranch_root i t ht1))
            (pow_ne_zero (2 * k) (hsep_on t ht0 (branch i t) (hbranch_root i t ht1))))
        (hCk_bound i) hm_ge_A₁ hm_Ck hL_pos hL_pow
        (BrSet i) (Finset.filter_subset _ _) (fun t ht => (Finset.mem_filter.mp ht).2)
  calc Target.card
      ≤ (Finset.univ.biUnion BrSet).card := Finset.card_le_card hTarget_sub
    _ ≤ ∑ i : Fin r, (BrSet i).card := Finset.card_biUnion_le
    _ ≤ ∑ _i : Fin r, k := Finset.sum_le_sum fun i _ => hBr_le i
    _ = r * k := by rw [Finset.sum_const, Finset.card_fin, smul_eq_mul]
    _ ≤ Q.natDegree * k := Nat.mul_le_mul_right k hr_le

end HilbertIrredProof

namespace HilbertIrredProof

open Polynomial

/- ### Exact Power-Block Sieve Avoiding Integer Roots of Finitely Many `Q_i ∈ ℤ[T][Y]` -/

theorem hilbert_avoid_int_roots {ι : Type*} [Fintype ι]
    (Q : ι → Polynomial (Polynomial ℤ))
    (hQ_monic : ∀ i, (Q i).Monic)
    (hQ_deg : ∀ i, 2 ≤ (Q i).natDegree)
    (hQ_irred : ∀ i, Irreducible ((Q i).map iZK))
    (B_bad : Polynomial ℤ) (hB_ne : B_bad ≠ 0) :
    ∃ t₀ : ℤ, B_bad.eval t₀ ≠ 0 ∧
      ∀ (i : ι) (z : ℤ), ((Q i).map (Polynomial.evalRingHom t₀)).eval z ≠ 0 := by
  classical
  choose kFn MFn hk_ge2 hM_ge1 hdorge using fun (i : ι) =>
    dorge_single_poly_bound (Q i) (hQ_monic i) (hQ_deg i) (hQ_irred i)
  let pFn : ι → ℕ := fun i => kFn i * (kFn i + 1)
  have hp_ge6 : ∀ i : ι, 6 ≤ pFn i := by
    intro i
    have hk := hk_ge2 i
    dsimp [pFn]
    nlinarith
  let P : ℕ := ∏ i : ι, pFn i
  have hP_pos : 1 ≤ P :=
    Nat.succ_le_of_lt (Finset.prod_pos fun i _ => lt_of_lt_of_le (by norm_num : 0 < 6) (hp_ge6 i))
  let eFn : ι → ℕ := fun i => ∏ j ∈ Finset.univ.erase i, pFn j
  have he_pos : ∀ i : ι, 1 ≤ eFn i := fun i =>
    Nat.succ_le_of_lt (Finset.prod_pos fun j _ => lt_of_lt_of_le (by norm_num : 0 < 6) (hp_ge6 j))
  have hP_split : ∀ i : ι, pFn i * eFn i = P := fun i =>
    Finset.mul_prod_erase Finset.univ pFn (Finset.mem_univ i)
  let K_tot : ℕ := ∑ i : ι, (Q i).natDegree * kFn i
  let M_max : ℕ := 1 + ∑ i : ι, MFn i
  let W : ℕ := M_max + 2 * (K_tot + B_bad.natDegree + 2)
  have hW_pos : 1 ≤ W := by dsimp [W]; omega
  let N : ℕ := W ^ P
  have hW_le_N : W ≤ N := Nat.le_self_pow (by omega : P ≠ 0) W
  -- Bound roots of `B_bad` inside `Finset.Ico N (2 * N)`:
  let Bad_B : Finset ℕ :=
    (Finset.Ico N (2 * N)).filter (fun t : ℕ => B_bad.eval (t : ℤ) = 0)
  have hBad_B_le : Bad_B.card ≤ B_bad.natDegree := by
    have hinj : Function.Injective (fun t : ℕ => (t : ℤ)) := fun _ _ h => Int.ofNat.inj h
    have hsub : Bad_B.image (fun t : ℕ => (t : ℤ)) ⊆ B_bad.roots.toFinset := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨t, ht, rfl⟩
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hB_ne, Polynomial.IsRoot]
      exact (Finset.mem_filter.mp ht).2
    calc Bad_B.card
        = (Bad_B.image (fun t : ℕ => (t : ℤ))).card :=
          (Finset.card_image_of_injective Bad_B hinj).symm
      _ ≤ B_bad.roots.toFinset.card := Finset.card_le_card hsub
      _ ≤ B_bad.roots.card := Multiset.toFinset_card_le _
      _ ≤ B_bad.natDegree := Polynomial.card_roots' B_bad
  -- Bound integer-root hits of each `Q i` inside `Finset.Ico N (2 * N)`:
  let Bad : ι → Finset ℕ := fun i =>
    (Finset.Ico N (2 * N)).filter
      (fun t : ℕ => ∃ z : ℤ, ((Q i).map (Polynomial.evalRingHom (t : ℤ))).eval z = 0)
  have hBad_i_le : ∀ i : ι, W * (Bad i).card ≤ N * ((Q i).natDegree * kFn i) := by
    intro i
    let e := eFn i
    have he1 : 1 ≤ e := he_pos i
    have hp6 : 6 ≤ pFn i := hp_ge6 i
    have hpe : pFn i * e = P := hP_split i
    have he_lt_P : e < P := by nlinarith
    let L : ℕ := W ^ e
    let q : ℕ := W ^ (P - e)
    have hL_pos : 1 ≤ L := Nat.one_le_pow e W hW_pos
    have hqL_eq : q * L = N := by
      dsimp [q, L, N]
      rw [← pow_add, Nat.sub_add_cancel (le_of_lt he_lt_P)]
    have hL_pow : L ^ pFn i = N := by
      dsimp [L, N]
      rw [← pow_mul, mul_comm, hpe]
    have hWq_le_N : W * q ≤ N := by
      have hsub_le : 1 + (P - e) ≤ P := by omega
      calc W * q = W ^ 1 * W ^ (P - e) := by simp [q]
        _ = W ^ (1 + (P - e)) := (pow_add W 1 (P - e)).symm
        _ ≤ W ^ P := Nat.pow_le_pow_right hW_pos hsub_le
    -- Cover `Bad i` by `q` blocks `b ∈ Finset.range q` of length `L`:
    let BlockBad : ℕ → Finset ℕ := fun b =>
      (Finset.Ico (N + b * L) (N + b * L + L)).filter
        (fun t : ℕ => ∃ z : ℤ, ((Q i).map (Polynomial.evalRingHom (t : ℤ))).eval z = 0)
    have hcov : Bad i ⊆ (Finset.range q).biUnion BlockBad := by
      intro t ht
      obtain ⟨ht_Ico, hz⟩ := Finset.mem_filter.mp ht
      obtain ⟨ht_ge, ht_lt⟩ := Finset.mem_Ico.mp ht_Ico
      let b : ℕ := (t - N) / L
      have hb_lt_q : b < q := by
        have hlt_qL : t - N < q * L := by omega
        exact Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hlt_qL)
      have hdiv_mod : b * L + (t - N) % L = t - N := by
        dsimp [b]; rw [mul_comm, Nat.div_add_mod]
      have hmod_lt : (t - N) % L < L := Nat.mod_lt (t - N) (by omega)
      have ht_block : t ∈ Finset.Ico (N + b * L) (N + b * L + L) := by
        rw [Finset.mem_Ico]
        omega
      exact Finset.mem_biUnion.mpr
        ⟨b, Finset.mem_range.mpr hb_lt_q, Finset.mem_filter.mpr ⟨ht_block, hz⟩⟩
    have hMi_le_N : MFn i ≤ N := by
      have hle_sum : MFn i ≤ ∑ j : ι, MFn j :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      have hle_W : MFn i ≤ W := by dsimp [W, M_max]; omega
      exact le_trans hle_W hW_le_N
    have hcard_Bad : (Bad i).card ≤ q * ((Q i).natDegree * kFn i) := by
      calc (Bad i).card
          ≤ ((Finset.range q).biUnion BlockBad).card := Finset.card_le_card hcov
        _ ≤ ∑ b ∈ Finset.range q, (BlockBad b).card := Finset.card_biUnion_le
        _ ≤ ∑ _b ∈ Finset.range q, (Q i).natDegree * kFn i := by
            refine Finset.sum_le_sum fun b _ => ?_
            have hm_ge : MFn i ≤ N + b * L := le_trans hMi_le_N (Nat.le_add_right N _)
            have hLp_le : L ^ (kFn i * (kFn i + 1)) ≤ N + b * L := by
              change L ^ pFn i ≤ _
              rw [hL_pow]
              exact Nat.le_add_right N _
            exact hdorge i (N + b * L) L hm_ge hL_pos hLp_le
              (BlockBad b) (Finset.filter_subset _ _)
              (fun t ht => (Finset.mem_filter.mp ht).2)
        _ = q * ((Q i).natDegree * kFn i) := by
            rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
    calc W * (Bad i).card
        ≤ W * (q * ((Q i).natDegree * kFn i)) := Nat.mul_le_mul_left W hcard_Bad
      _ = (W * q) * ((Q i).natDegree * kFn i) := (mul_assoc _ _ _).symm
      _ ≤ N * ((Q i).natDegree * kFn i) := Nat.mul_le_mul_right _ hWq_le_N
  let AllBad : Finset ℕ := Bad_B ∪ Finset.univ.biUnion Bad
  have hW_AllBad : W * AllBad.card < W * N := by
    have hcard_union : AllBad.card ≤ Bad_B.card + ∑ i : ι, (Bad i).card :=
      le_trans (Finset.card_union_le _ _) (Nat.add_le_add_left Finset.card_biUnion_le _)
    have hsum_Bad : W * (∑ i : ι, (Bad i).card) ≤ N * K_tot := by
      rw [Finset.mul_sum]
      calc ∑ i : ι, W * (Bad i).card
          ≤ ∑ i : ι, N * ((Q i).natDegree * kFn i) :=
            Finset.sum_le_sum fun i _ => hBad_i_le i
        _ = N * K_tot := (Finset.mul_sum _ _ N).symm
    have h1 : W * AllBad.card ≤ W * B_bad.natDegree + N * K_tot := by
      calc W * AllBad.card
          ≤ W * (Bad_B.card + ∑ i : ι, (Bad i).card) := Nat.mul_le_mul_left W hcard_union
        _ = W * Bad_B.card + W * (∑ i : ι, (Bad i).card) := Nat.mul_add _ _ _
        _ ≤ W * B_bad.natDegree + N * K_tot :=
            Nat.add_le_add (Nat.mul_le_mul_left W hBad_B_le) hsum_Bad
    have hW_def : W = M_max + 2 * (K_tot + B_bad.natDegree + 2) := rfl
    have hM_pos : 1 ≤ M_max := by dsimp [M_max]; omega
    nlinarith
  have hAllBad_lt : AllBad.card < N := Nat.lt_of_mul_lt_mul_left hW_AllBad
  have hIco_card : (Finset.Ico N (2 * N)).card = N := by
    rw [Nat.card_Ico]; omega
  have hsub_Ico : AllBad ⊆ Finset.Ico N (2 * N) := by
    intro t ht
    rcases Finset.mem_union.mp ht with htB | htQ
    · exact (Finset.mem_filter.mp htB).1
    · rcases Finset.mem_biUnion.mp htQ with ⟨i, _, hti⟩
      exact (Finset.mem_filter.mp hti).1
  have hne_diff : (Finset.Ico N (2 * N) \ AllBad).Nonempty := by
    apply Finset.nonempty_of_ne_empty
    intro hemp
    have hsub2 : Finset.Ico N (2 * N) ⊆ AllBad := Finset.sdiff_eq_empty_iff_subset.mp hemp
    have := Finset.card_le_card hsub2
    omega
  obtain ⟨t_nat, ht_mem⟩ := hne_diff
  obtain ⟨_, ht_not_bad⟩ := Finset.mem_sdiff.mp ht_mem
  refine ⟨(t_nat : ℤ), ?_, ?_⟩
  · intro hB0
    apply ht_not_bad
    exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp ht_mem).1, hB0⟩)
  · intro i z hz0
    apply ht_not_bad
    refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, ?_⟩)
    exact Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp ht_mem).1, ⟨z, hz0⟩⟩

/- ### Rational Root of Monic `ℤ[Z]` Polynomial and `Z = M * Y` Denominator Scaling -/

/-- Any rational root `z ∈ ℚ` of a monic polynomial `p ∈ ℤ[X]` is an integer `z₀ ∈ ℤ`. -/
lemma int_of_rat_isRoot_monic_int {p : Polynomial ℤ} (hp : p.Monic) {z : ℚ}
    (hz : (p.map (Int.castRingHom ℚ)).eval z = 0) :
    ∃ z₀ : ℤ, (z₀ : ℚ) = z ∧ p.eval z₀ = 0 := by
  let a : ℤ := z.num
  let b : ℕ := z.den
  have hb_pos : 0 < b := z.pos
  have hb_ne_Q : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr z.den_nz
  have hz_eq : z = (a : ℚ) / (b : ℚ) := (Rat.num_div_den z).symm
  let d : ℕ := p.natDegree
  -- Multiply `(p.map _).eval (a / b) = 0` by `b ^ d` to clear denominators in `ℚ` and reflect to `ℤ`:
  have hsum_Q : (p.map (Int.castRingHom ℚ)).eval z =
      ∑ i ∈ Finset.range (d + 1), (p.coeff i : ℚ) * z ^ i := by
    rw [Polynomial.eval_map, Polynomial.eval₂_eq_sum_range]
    rfl
  have hZ_hom : a ^ d + ∑ i ∈ Finset.range d, p.coeff i * a ^ i * (b : ℤ) ^ (d - i) = 0 := by
    have hQ0 : ((a ^ d + ∑ i ∈ Finset.range d, p.coeff i * a ^ i * (b : ℤ) ^ (d - i) : ℤ) : ℚ) = 0 := by
      have hmul : (b : ℚ) ^ d * (p.map (Int.castRingHom ℚ)).eval z = 0 := by
        rw [hz, mul_zero]
      rw [hsum_Q, Finset.sum_range_succ, hp.coeff_natDegree, Int.cast_one, one_mul,
        mul_add, Finset.mul_sum] at hmul
      have hlead : (b : ℚ) ^ d * z ^ d = (a : ℚ) ^ d := by
        rw [hz_eq, div_pow, mul_div_cancel₀ _ (pow_ne_zero d hb_ne_Q)]
      have hrest : ∑ i ∈ Finset.range d, (b : ℚ) ^ d * ((p.coeff i : ℚ) * z ^ i) =
          ∑ i ∈ Finset.range d, (p.coeff i : ℚ) * (a : ℚ) ^ i * (b : ℚ) ^ (d - i) := by
        refine Finset.sum_congr rfl fun i hi => ?_
        have hi_lt : i < d := Finset.mem_range.mp hi
        have hbd : (b : ℚ) ^ d = (b : ℚ) ^ (d - i) * (b : ℚ) ^ i := by
          rw [← pow_add, Nat.sub_add_cancel (le_of_lt hi_lt)]
        rw [hbd, hz_eq, div_pow]
        have hbi_ne : (b : ℚ) ^ i ≠ 0 := pow_ne_zero i hb_ne_Q
        field_simp [hbi_ne]
      rw [hlead, hrest, add_comm] at hmul
      push_cast
      linarith
    exact Int.cast_eq_zero.mp hQ0
  -- Deduce `(b : ℤ) ∣ a ^ d`:
  have hb_dvd : (b : ℤ) ∣ a ^ d := by
    have hsum_dvd : (b : ℤ) ∣ ∑ i ∈ Finset.range d, p.coeff i * a ^ i * (b : ℤ) ^ (d - i) := by
      refine Finset.dvd_sum fun i hi => ?_
      have hi_lt : i < d := Finset.mem_range.mp hi
      have hpow : (b : ℤ) ^ (d - i) = (b : ℤ) * (b : ℤ) ^ (d - i - 1) := by
        conv_lhs => rw [show d - i = (d - i - 1) + 1 by omega, pow_succ']
      rw [hpow]
      exact ⟨p.coeff i * a ^ i * (b : ℤ) ^ (d - i - 1), by ring⟩
    rcases hsum_dvd with ⟨k, hk⟩
    refine ⟨-k, ?_⟩
    linarith
  have hcop : IsCoprime a (b : ℤ) := Int.isCoprime_iff_gcd_eq_one.mpr z.reduced
  have hcop_pow : IsCoprime (a ^ d) (b : ℤ) := hcop.pow_left
  have hb_dvd_one : (b : ℤ) ∣ 1 := hcop_pow.symm.dvd_of_dvd_mul_left (by simpa using hb_dvd)
  have hb_eq1 : b = 1 := by
    have h1 : (b : ℤ).natAbs ∣ (1 : ℤ).natAbs := Int.natAbs_dvd_natAbs.mpr hb_dvd_one
    simpa using Nat.eq_one_of_dvd_one h1
  have hz_int : (a : ℚ) = z := by
    rw [hz_eq, hb_eq1, Nat.cast_one, div_one]
  refine ⟨a, hz_int, ?_⟩
  rw [← hz_int] at hz
  have hev_cast : (p.map (Int.castRingHom ℚ)).eval (a : ℚ) = ((p.eval a : ℤ) : ℚ) := by
    calc (p.map (Int.castRingHom ℚ)).eval (a : ℚ)
        = ∑ i ∈ Finset.range (p.natDegree + 1), ((p.coeff i : ℤ) : ℚ) * (a : ℚ) ^ i := by
            rw [Polynomial.eval_map, Polynomial.eval₂_eq_sum_range]; rfl
      _ = ((∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i * a ^ i : ℤ) : ℚ) := by
            push_cast; rfl
      _ = ((p.eval a : ℤ) : ℚ) := by rw [← Polynomial.eval_eq_sum_range]
  rw [hev_cast] at hz
  exact Int.cast_eq_zero.mp hz

/-- Scale `Y` by an integer multiple `Z = M * Y` to convert any monic `Q_Q ∈ ℚ[T][Y]` of degree
`d ≥ 2` irreducible over `RatFunc ℚ` into a monic `Q_Z ∈ ℤ[T][Z]` of degree `d ≥ 2` irreducible
over `RatFunc ℚ`, such that every rational root of `Q_Q(t₀, ·)` (`t₀ ∈ ℤ`) yields an integer root
of `Q_Z(t₀, ·)`. -/
lemma scale_polyQ_to_monic_intPoly (Q_Q : Polynomial (Polynomial ℚ))
    (hmonic : Q_Q.Monic) (hdeg : 2 ≤ Q_Q.natDegree)
    (hirred : Irreducible (Q_Q.map iQK)) :
    ∃ Q_Z : Polynomial (Polynomial ℤ),
      Q_Z.Monic ∧ 2 ≤ Q_Z.natDegree ∧ Irreducible (Q_Z.map iZK) ∧
      ∀ (t₀ : ℤ) (y : ℚ),
        (Q_Q.map (Polynomial.evalRingHom (t₀ : ℚ))).eval y = 0 →
        ∃ z₀ : ℤ, (Q_Z.map (Polynomial.evalRingHom t₀)).eval z₀ = 0 := by
  classical
  let d : ℕ := Q_Q.natDegree
  have hd_ge2 : 2 ≤ d := hdeg
  choose mFn aZFn hm_pos haZ using fun (k : ℕ) => clear_den_polyQ (Q_Q.coeff k)
  let M : ℕ := ∏ k ∈ Finset.range d, mFn k
  have hM_pos : 0 < M := Finset.prod_pos fun k _ => hm_pos k
  let bZ : ℕ → Polynomial ℤ := fun k => ((M / mFn k : ℕ) : Polynomial ℤ) * aZFn k
  have hbZ_iZQ : ∀ k < d, iZQ (bZ k) = (M : Polynomial ℚ) * Q_Q.coeff k := by
    intro k hk
    have hdvd : mFn k ∣ M := Finset.dvd_prod_of_mem _ (Finset.mem_range.mpr hk)
    have hsplit : (M : Polynomial ℚ) =
        ((M / mFn k : ℕ) : Polynomial ℚ) * (mFn k : Polynomial ℚ) := by
      exact_mod_cast (Nat.div_mul_cancel hdvd).symm
    have h1 : iZQ (bZ k) = ((M / mFn k : ℕ) : Polynomial ℚ) * iZQ (aZFn k) := by
      dsimp [bZ, iZQ]; simp
    rw [h1, ← haZ k, hsplit, mul_assoc]
  let cQZ : ℕ → Polynomial ℤ := fun k => (M : Polynomial ℤ) ^ (d - k - 1) * bZ k
  let Q_Z : Polynomial (Polynomial ℤ) :=
    Polynomial.monomial d 1 + ∑ k ∈ Finset.range d, Polynomial.monomial k (cQZ k)
  have hQZ_coeff : ∀ k : ℕ, Q_Z.coeff k =
      if k = d then 1 else if k < d then cQZ k else 0 := by
    intro k
    dsimp [Q_Z]
    rw [Polynomial.coeff_add, Polynomial.coeff_monomial, coeff_sum_monomial d cQZ k]
    by_cases hkd : k = d
    · subst hkd
      simp
    · have hne : d ≠ k := Ne.symm hkd
      simp [hkd, hne]
  have hQZ_deg : Q_Z.natDegree = d := by
    apply le_antisymm
    · refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_
      rw [hQZ_coeff k, if_neg (by omega), if_neg (by omega)]
    · refine Polynomial.le_natDegree_of_ne_zero ?_
      rw [hQZ_coeff d, if_pos rfl]
      exact one_ne_zero
  have hQZ_monic : Q_Z.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hQZ_deg, hQZ_coeff d, if_pos rfl]
  -- Irreducibility of `Q_Z.map iZK` via linear scaling isomorphism `X ↦ C μ * X` in `(RatFunc ℚ)[X]`:
  have hQZ_irred : Irreducible (Q_Z.map iZK) := by
    let μ : RatFunc ℚ := (M : RatFunc ℚ)
    have hμ_ne : μ ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hM_pos)
    let scaleHom : Polynomial (RatFunc ℚ) →+* Polynomial (RatFunc ℚ) :=
      Polynomial.eval₂RingHom Polynomial.C (Polynomial.C μ * Polynomial.X)
    let invHom : Polynomial (RatFunc ℚ) →+* Polynomial (RatFunc ℚ) :=
      Polynomial.eval₂RingHom Polynomial.C (Polynomial.C μ⁻¹ * Polynomial.X)
    have hcomp_left : invHom.comp scaleHom = RingHom.id _ := by
      apply Polynomial.ringHom_ext'
      · ext x; simp [scaleHom, invHom]
      · dsimp [scaleHom, invHom]
        rw [Polynomial.eval₂_X, Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X,
          ← mul_assoc, ← Polynomial.C_mul, mul_inv_cancel₀ hμ_ne, map_one, one_mul]
    have hcomp_right : scaleHom.comp invHom = RingHom.id _ := by
      apply Polynomial.ringHom_ext'
      · ext x; simp [scaleHom, invHom]
      · dsimp [scaleHom, invHom]
        rw [Polynomial.eval₂_X, Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X,
          ← mul_assoc, ← Polynomial.C_mul, inv_mul_cancel₀ hμ_ne, map_one, one_mul]
    let scaleEquiv : Polynomial (RatFunc ℚ) ≃+* Polynomial (RatFunc ℚ) :=
      { scaleHom with
        toFun := scaleHom
        invFun := invHom
        left_inv := fun f => congrArg (fun φ : _ →+* _ => φ f) hcomp_left
        right_inv := fun g => congrArg (fun φ : _ →+* _ => φ g) hcomp_right }
    -- Compute `scaleEquiv (Q_Z.map iZK) = Polynomial.C (μ ^ d) * (Q_Q.map iQK)`:
    have hscale_coeff : ∀ (f : Polynomial (RatFunc ℚ)) (k : ℕ),
        (scaleEquiv f).coeff k = f.coeff k * μ ^ k := by
      intro f k
      change (Polynomial.eval₂ Polynomial.C (Polynomial.C μ * Polynomial.X) f).coeff k = _
      rw [Polynomial.eval₂_eq_sum_range, Polynomial.finsetSum_coeff]
      have hterm : ∀ i : ℕ,
          (Polynomial.C (f.coeff i) * (Polynomial.C μ * Polynomial.X) ^ i).coeff k =
            if k = i then f.coeff i * μ ^ i else 0 := by
        intro i
        rw [mul_pow, ← Polynomial.C_pow, ← mul_assoc, ← Polynomial.C_mul,
          Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        split_ifs with hki
        · exact mul_one _
        · exact mul_zero _
      simp only [hterm]
      by_cases hk : k < f.natDegree + 1
      · rw [Finset.sum_eq_single k
          (fun b _ hbk => if_neg (Ne.symm hbk))
          (fun hnot => absurd (Finset.mem_range.mpr hk) hnot), if_pos rfl]
      · rw [Finset.sum_eq_zero fun b hb => if_neg (by
          have := Finset.mem_range.mp hb; omega)]
        have hk_gt : f.natDegree < k := by omega
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt hk_gt, zero_mul]
    have hscale_eq : scaleEquiv (Q_Z.map iZK) = Polynomial.C (μ ^ d) * (Q_Q.map iQK) := by
      ext k
      rw [hscale_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_map, Polynomial.coeff_map,
        hQZ_coeff k]
      by_cases hkd : k = d
      · subst hkd
        have h1 : Q_Q.coeff d = 1 := hmonic.coeff_natDegree
        rw [if_pos rfl, h1, map_one, map_one, one_mul, mul_one]
      · rw [if_neg hkd]
        by_cases hkl : k < d
        · rw [if_pos hkl]
          change iQK (iZQ (cQZ k)) * μ ^ k = μ ^ d * iQK (Q_Q.coeff k)
          have hcQZ_iZQ : iZQ (cQZ k) =
              (M : Polynomial ℚ) ^ (d - k - 1) * ((M : Polynomial ℚ) * Q_Q.coeff k) := by
            have hmapM : iZQ ((M : Polynomial ℤ) ^ (d - k - 1)) =
                (M : Polynomial ℚ) ^ (d - k - 1) := by
              dsimp [iZQ]; simp
            change iZQ ((M : Polynomial ℤ) ^ (d - k - 1) * bZ k) = _
            rw [map_mul, hmapM, hbZ_iZQ k hkl]
          rw [hcQZ_iZQ, map_mul, map_mul, map_pow]
          have hiQK_M : iQK (M : Polynomial ℚ) = μ := map_natCast iQK M
          rw [hiQK_M]
          have hpow_d : μ ^ (d - k - 1) * μ * μ ^ k = μ ^ d := by
            calc μ ^ (d - k - 1) * μ * μ ^ k
                = μ ^ ((d - k - 1) + 1 + k) := by rw [← pow_succ, ← pow_add]
              _ = μ ^ d := by congr 1; omega
          calc μ ^ (d - k - 1) * (μ * iQK (Q_Q.coeff k)) * μ ^ k
              = (μ ^ (d - k - 1) * μ * μ ^ k) * iQK (Q_Q.coeff k) := by ring
            _ = μ ^ d * iQK (Q_Q.coeff k) := by rw [hpow_d]
        · rw [if_neg hkl, map_zero, zero_mul]
          have hk_gt : Q_Q.natDegree < k := by change d < k; omega
          rw [Polynomial.coeff_eq_zero_of_natDegree_lt hk_gt, map_zero, mul_zero]
    have hunit : IsUnit (Polynomial.C (μ ^ d)) :=
      Polynomial.isUnit_C.mpr (IsUnit.mk0 _ (pow_ne_zero d hμ_ne))
    have hassoc : Associated (Q_Q.map iQK) (scaleEquiv (Q_Z.map iZK)) := by
      rw [hscale_eq, mul_comm]
      exact associated_mul_unit_right (Q_Q.map iQK) _ hunit
    have hirred_scaled : Irreducible (scaleEquiv (Q_Z.map iZK)) := hassoc.irreducible hirred
    exact (MulEquiv.irreducible_iff scaleEquiv.toMulEquiv).mp hirred_scaled
  refine ⟨Q_Z, hQZ_monic, by rw [hQZ_deg]; exact hd_ge2, hQZ_irred, ?_⟩
  intro t₀ y hy0
  let p_Z : Polynomial ℤ := Q_Z.map (Polynomial.evalRingHom t₀)
  have hpZ_monic : p_Z.Monic := hQZ_monic.map _
  let z : ℚ := (M : ℚ) * y
  have hz_root : (p_Z.map (Int.castRingHom ℚ)).eval z = 0 := by
    have hsum1 : (p_Z.map (Int.castRingHom ℚ)).eval z =
        ∑ k ∈ Finset.range (d + 1),
          (((Q_Z.coeff k).eval t₀ : ℤ) : ℚ) * z ^ k := by
      rw [Polynomial.eval_map]
      have hdeg_le : p_Z.natDegree < d + 1 := by
        rw [hQZ_monic.natDegree_map, hQZ_deg]; omega
      rw [Polynomial.eval₂_eq_sum_range' (hn := hdeg_le)]
      refine Finset.sum_congr rfl fun k _ => ?_
      dsimp [p_Z]
      rw [Polynomial.coeff_map]
      rfl
    have hsum2 : (Q_Q.map (Polynomial.evalRingHom (t₀ : ℚ))).eval y =
        ∑ k ∈ Finset.range (d + 1),
          (Q_Q.coeff k).eval (t₀ : ℚ) * y ^ k := by
      have hdeg_le : (Q_Q.map (Polynomial.evalRingHom (t₀ : ℚ))).natDegree < d + 1 :=
        Nat.lt_succ_of_le Polynomial.natDegree_map_le
      rw [Polynomial.eval_eq_sum_range' hdeg_le]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Polynomial.coeff_map]
      rfl
    have hterm_eq : ∀ k ∈ Finset.range (d + 1),
        (((Q_Z.coeff k).eval t₀ : ℤ) : ℚ) * z ^ k =
          (M : ℚ) ^ d * ((Q_Q.coeff k).eval (t₀ : ℚ) * y ^ k) := by
      intro k hk
      have hk_le : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [hQZ_coeff k]
      rcases eq_or_lt_of_le hk_le with rfl | hkl
      · rw [if_pos rfl, hmonic.coeff_natDegree]
        dsimp [z]
        simp [mul_pow]
      · rw [if_neg (ne_of_lt hkl), if_pos hkl]
        -- Note `((cQZ k).eval t₀ : ℚ) = (iZQ (cQZ k)).eval (t₀ : ℚ)`!
        have hev_iZQ : (((cQZ k).eval t₀ : ℤ) : ℚ) = (iZQ (cQZ k)).eval (t₀ : ℚ) := by
          dsimp [iZQ]
          calc (((cQZ k).eval t₀ : ℤ) : ℚ)
              = ((∑ j ∈ Finset.range ((cQZ k).natDegree + 1),
                    (cQZ k).coeff j * t₀ ^ j : ℤ) : ℚ) := by
                  rw [Polynomial.eval_eq_sum_range]
            _ = ∑ j ∈ Finset.range ((cQZ k).natDegree + 1),
                  (((cQZ k).coeff j : ℤ) : ℚ) * (t₀ : ℚ) ^ j := by push_cast; rfl
            _ = (((cQZ k).map (Int.castRingHom ℚ)).eval (t₀ : ℚ)) := by
                  rw [Polynomial.eval_map, Polynomial.eval₂_eq_sum_range]; rfl
        rw [hev_iZQ]
        have hcQZ_iZQ : iZQ (cQZ k) =
            (M : Polynomial ℚ) ^ (d - k - 1) * ((M : Polynomial ℚ) * Q_Q.coeff k) := by
          have hmapM : iZQ ((M : Polynomial ℤ) ^ (d - k - 1)) =
              (M : Polynomial ℚ) ^ (d - k - 1) := by
            dsimp [iZQ]; simp
          change iZQ ((M : Polynomial ℤ) ^ (d - k - 1) * bZ k) = _
          rw [map_mul, hmapM, hbZ_iZQ k hkl]
        rw [hcQZ_iZQ]
        simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_natCast, z, mul_pow]
        have hpow_M : (M : ℚ) ^ (d - k - 1) * (M : ℚ) * (M : ℚ) ^ k = (M : ℚ) ^ d := by
          calc (M : ℚ) ^ (d - k - 1) * (M : ℚ) * (M : ℚ) ^ k
              = (M : ℚ) ^ ((d - k - 1) + 1 + k) := by rw [← pow_succ, ← pow_add]
            _ = (M : ℚ) ^ d := by congr 1; omega
        calc (M : ℚ) ^ (d - k - 1) * ((M : ℚ) * (Q_Q.coeff k).eval (t₀ : ℚ)) *
              ((M : ℚ) ^ k * y ^ k)
            = ((M : ℚ) ^ (d - k - 1) * (M : ℚ) * (M : ℚ) ^ k) *
                ((Q_Q.coeff k).eval (t₀ : ℚ) * y ^ k) := by ring
          _ = (M : ℚ) ^ d * ((Q_Q.coeff k).eval (t₀ : ℚ) * y ^ k) := by rw [hpow_M]
    rw [hsum1, Finset.sum_congr rfl hterm_eq, ← Finset.mul_sum, ← hsum2, hy0, mul_zero]
  obtain ⟨z₀, _, hz₀_eval⟩ := int_of_rat_isRoot_monic_int hpZ_monic hz_root
  exact ⟨z₀, hz₀_eval⟩

/- ### Splitting-Factor Reduction and Hilbert's Irreducibility Theorem -/

/-- Over any field `E`, every monic divisor of a product of linear factors `∏ j ∈ S, (X - C (a j))`
is a subproduct `∏ j ∈ I, (X - C (a j))` for some subset `I ⊆ S`. -/
lemma monic_dvd_prod_X_sub_C {E : Type*} [Field E] {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (a : ι → E) :
    ∀ (G : Polynomial E), G.Monic →
      (G ∣ ∏ j ∈ S, (Polynomial.X - Polynomial.C (a j))) →
      ∃ I ⊆ S, G = ∏ j ∈ I, (Polynomial.X - Polynomial.C (a j)) := by
  refine Finset.induction_on S ?_ ?_
  · intro G hG_monic hdvd
    rw [Finset.prod_empty] at hdvd
    have hunit : IsUnit G := isUnit_of_dvd_one hdvd
    have hdeg0 : G.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hunit
    refine ⟨∅, Finset.Subset.refl _, ?_⟩
    rw [Finset.prod_empty, Polynomial.eq_C_of_natDegree_eq_zero hdeg0]
    have : G.coeff 0 = 1 := by rw [← hdeg0]; exact hG_monic.coeff_natDegree
    rw [this, map_one]
  · intro j₀ S₀ hj₀_not ih G hG_monic hdvd
    rw [Finset.prod_insert hj₀_not] at hdvd
    let L₀ : Polynomial E := Polynomial.X - Polynomial.C (a j₀)
    have hL₀_monic : L₀.Monic := Polynomial.monic_X_sub_C (a j₀)
    have hL₀_irred : Irreducible L₀ := Polynomial.irreducible_X_sub_C (a j₀)
    by_cases hL_dvd : L₀ ∣ G
    · rcases hL_dvd with ⟨G₁, rfl⟩
      have hG₁_monic : G₁.Monic := hL₀_monic.of_mul_monic_left hG_monic
      have hdvd₁ : G₁ ∣ ∏ j ∈ S₀, (Polynomial.X - Polynomial.C (a j)) :=
        (mul_dvd_mul_iff_left hL₀_monic.ne_zero).mp hdvd
      obtain ⟨I₁, hI₁_sub, rfl⟩ := ih G₁ hG₁_monic hdvd₁
      have hj₀_not_I₁ : j₀ ∉ I₁ := fun h => hj₀_not (hI₁_sub h)
      refine ⟨insert j₀ I₁, Finset.insert_subset_insert j₀ hI₁_sub, ?_⟩
      rw [Finset.prod_insert hj₀_not_I₁]
    · have hcop : IsCoprime G L₀ := (hL₀_irred.coprime_iff_not_dvd.mpr hL_dvd).symm
      have hdvd₁ : G ∣ ∏ j ∈ S₀, (Polynomial.X - Polynomial.C (a j)) :=
        hcop.dvd_of_dvd_mul_left hdvd
      obtain ⟨I₁, hI₁_sub, rfl⟩ := ih G hG_monic hdvd₁
      exact ⟨I₁, Finset.Subset.trans hI₁_sub (Finset.subset_insert j₀ S₀), rfl⟩

/-- **Hilbert's Irreducibility Theorem (Splitting-Polynomial Form)**:
Let `F_Z ∈ ℤ[T][X]` be monic of degree `n ≥ 2`, irreducible over `RatFunc ℚ`, and suppose `F_Z`
splits completely into linear factors `∏ j : Fin n, (X - C (ρ j))` over an extension field
`L / RatFunc ℚ`. Then for any nonzero polynomial `B_bad ∈ ℤ[T]`, there exists an integer `t₀ ∈ ℤ`
such that `B_bad.eval t₀ ≠ 0` and `(F_Z(t₀, X) : ℚ[X])` is **irreducible over `ℚ`**. -/
theorem hilbert_irreducibility_splitting_poly
    {L : Type*} [Field L] [Algebra (RatFunc ℚ) L]
    [Algebra (Polynomial ℚ) L] [IsScalarTower (Polynomial ℚ) (RatFunc ℚ) L]
    (F_Z : Polynomial (Polynomial ℤ))
    (hF_monic : F_Z.Monic) (hF_deg : 2 ≤ F_Z.natDegree)
    (hF_irred : Irreducible (F_Z.map iZK))
    {n : ℕ} (hn_eq : F_Z.natDegree = n)
    (ρ : Fin n → L)
    (hF_splits : (F_Z.map iZK).map (algebraMap (RatFunc ℚ) L) =
      ∏ j : Fin n, (Polynomial.X - Polynomial.C (ρ j)))
    (B_bad : Polynomial ℤ) (hB_ne : B_bad ≠ 0) :
    ∃ t₀ : ℤ, B_bad.eval t₀ ≠ 0 ∧
      Irreducible ((F_Z.map (Polynomial.evalRingHom t₀)).map (Int.castRingHom ℚ)) := by
  classical
  let B_int : Subalgebra (Polynomial ℚ) L := integralClosure (Polynomial ℚ) L
  let F_QT : Polynomial (Polynomial ℚ) := F_Z.map iZQ
  have hF_QT_monic : F_QT.Monic := hF_monic.map iZQ
  have hF_L_eq : F_QT.map (algebraMap (Polynomial ℚ) L) =
      (F_Z.map iZK).map (algebraMap (RatFunc ℚ) L) := by
    dsimp [F_QT, iZK, iQK]
    rw [Polynomial.map_map, Polynomial.map_map, ← RingHom.comp_assoc,
      ← IsScalarTower.algebraMap_eq (Polynomial ℚ) (RatFunc ℚ) L]
  have hρ_int : ∀ j : Fin n, IsIntegral (Polynomial ℚ) (ρ j) := by
    intro j
    refine ⟨F_QT, hF_QT_monic, ?_⟩
    rw [← Polynomial.eval_map, hF_L_eq, hF_splits, Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp)
  let ρB : Fin n → B_int := fun j => ⟨ρ j, hρ_int j⟩
  -- Step 2: Index proper nonempty subsets `I ⊂ Fin n` (`1 ≤ I.card ∧ I.card < n`).
  let ProperSub : Finset (Finset (Fin n)) :=
    Finset.univ.filter fun I : Finset (Fin n) => 1 ≤ I.card ∧ I.card < n
  -- For each `I ∈ ProperSub`, `P_I := ∏ j ∈ I, (X - C (ρ j)) ∈ L[X]` cannot have all coefficients
  -- in `range (algebraMap (RatFunc ℚ) L)`!
  have hex_nonrat_coeff : ∀ I : ProperSub,
      ∃ k : ℕ, ((∏ j ∈ I.1, (Polynomial.X - Polynomial.C (ρ j))).coeff k) ∉
        Set.range (algebraMap (RatFunc ℚ) L) := by
    intro ⟨I, hI_mem⟩
    obtain ⟨hI_ge1, hI_lt_n⟩ := (Finset.mem_filter.mp hI_mem).2
    let P_I : Polynomial L := ∏ j ∈ I, (Polynomial.X - Polynomial.C (ρ j))
    by_contra hall_rat
    push Not at hall_rat
    choose cK hcK using hall_rat
    let p₀ : Polynomial (RatFunc ℚ) :=
      ∑ k ∈ Finset.range (P_I.natDegree + 1), Polynomial.monomial k (cK k)
    have hp₀_map : p₀.map (algebraMap (RatFunc ℚ) L) = P_I := by
      ext k
      rw [Polynomial.coeff_map, coeff_sum_monomial (P_I.natDegree + 1) cK k]
      by_cases hk : k < P_I.natDegree + 1
      · rw [if_pos hk, hcK k]
      · rw [if_neg hk, map_zero]
        have hk_gt : P_I.natDegree < k := by omega
        exact (Polynomial.coeff_eq_zero_of_natDegree_lt hk_gt).symm
    have hPI_monic : P_I.Monic :=
      Polynomial.monic_prod_of_monic _ _ fun j _ => Polynomial.monic_X_sub_C (ρ j)
    have hPI_deg : P_I.natDegree = I.card := by
      dsimp [P_I]
      rw [Polynomial.natDegree_prod_of_monic _ _ fun j _ => Polynomial.monic_X_sub_C (ρ j)]
      simp
    have hp₀_monic : p₀.Monic := by
      have hinj := (algebraMap (RatFunc ℚ) L).injective
      rw [Polynomial.Monic, Polynomial.leadingCoeff]
      have hdeg_eq : p₀.natDegree = P_I.natDegree := by
        rw [← hp₀_map, Polynomial.natDegree_map_eq_of_injective hinj]
      apply hinj
      rw [map_one, ← Polynomial.coeff_map, hp₀_map, hdeg_eq]
      exact hPI_monic.coeff_natDegree
    have hp₀_deg : p₀.natDegree = I.card := by
      rw [← hPI_deg, ← hp₀_map,
        Polynomial.natDegree_map_eq_of_injective (algebraMap (RatFunc ℚ) L).injective]
    -- `p₀` divides `F_Z.map iZK` in `(RatFunc ℚ)[X]`, because `P_I` divides `(F_Z.map iZK).map _` in `L[X]`!
    have hPI_dvd : P_I ∣ (F_Z.map iZK).map (algebraMap (RatFunc ℚ) L) := by
      rw [hF_splits]
      exact Finset.prod_dvd_prod_of_subset I Finset.univ _ (Finset.subset_univ I)
    have hp₀_dvd : p₀ ∣ F_Z.map iZK := by
      rw [← Polynomial.modByMonic_eq_zero_iff_dvd hp₀_monic]
      apply Polynomial.map_injective (algebraMap (RatFunc ℚ) L)
        (algebraMap (RatFunc ℚ) L).injective
      rw [Polynomial.map_zero, Polynomial.map_modByMonic _ hp₀_monic, hp₀_map]
      exact (Polynomial.modByMonic_eq_zero_iff_dvd hPI_monic).mpr hPI_dvd
    rcases hF_irred.dvd_iff.mp hp₀_dvd with hunit | hassoc
    · have := Polynomial.natDegree_eq_zero_of_isUnit hunit
      omega
    · have hdegF : (F_Z.map iZK).natDegree = n := by
        rw [hF_monic.natDegree_map iZK, hn_eq]
      have hdeg_eq : p₀.natDegree = (F_Z.map iZK).natDegree :=
        natDegree_eq_of_associated hassoc.symm
      omega
  choose kIdx hk_nonrat using hex_nonrat_coeff
  -- Step 3: For each `I : ProperSub`, `c_I := (∏ j ∈ I, (X - C (ρB j))).coeff (kIdx I) ∈ B_int` is
  -- integral over `Polynomial ℚ` and NOT in `RatFunc ℚ`, so `Q_Q_I := minpoly (Polynomial ℚ) c_I.1`
  -- is monic, irreducible over `RatFunc ℚ`, and of degree `≥ 2`!
  let PB_fn : ProperSub → Polynomial B_int := fun I =>
    ∏ j ∈ I.1, (Polynomial.X - Polynomial.C (ρB j))
  let cB_fn : ProperSub → B_int := fun I => (PB_fn I).coeff (kIdx I)
  have hcB_val : ∀ I : ProperSub,
      (cB_fn I : L) = (∏ j ∈ I.1, (Polynomial.X - Polynomial.C (ρ j))).coeff (kIdx I) := by
    intro I
    dsimp [cB_fn, PB_fn]
    have hmap : (∏ j ∈ I.1, (Polynomial.X - Polynomial.C (ρB j))).map B_int.val.toRingHom =
        ∏ j ∈ I.1, (Polynomial.X - Polynomial.C (ρ j)) := by
      rw [← Polynomial.coe_mapRingHom, map_prod]
      refine Finset.prod_congr rfl fun j _ => ?_
      simp only [Polynomial.coe_mapRingHom, Polynomial.map_sub, Polynomial.map_X,
        Polynomial.map_C]
      rfl
    rw [← hmap, Polynomial.coeff_map]
    rfl
  have hQ_Q_props : ∀ I : ProperSub,
      let Q_Q := minpoly (Polynomial ℚ) (cB_fn I : L)
      Q_Q.Monic ∧ 2 ≤ Q_Q.natDegree ∧ Irreducible (Q_Q.map iQK) := by
    intro I
    have hc_int : IsIntegral (Polynomial ℚ) (cB_fn I : L) := (cB_fn I).2
    have hmin_eq : minpoly (RatFunc ℚ) (cB_fn I : L) =
        (minpoly (Polynomial ℚ) (cB_fn I : L)).map iQK :=
      minpoly.isIntegrallyClosed_eq_field_fractions' (RatFunc ℚ) hc_int
    have hmonic : (minpoly (Polynomial ℚ) (cB_fn I : L)).Monic :=
      minpoly.monic hc_int
    have hc_int_K : IsIntegral (RatFunc ℚ) (cB_fn I : L) := hc_int.tower_top
    have hirred_K : Irreducible (minpoly (RatFunc ℚ) (cB_fn I : L)) :=
      minpoly.irreducible hc_int_K
    have hirred_map : Irreducible ((minpoly (Polynomial ℚ) (cB_fn I : L)).map iQK) := by
      rw [← hmin_eq]; exact hirred_K
    have hdeg_ge2 : 2 ≤ (minpoly (Polynomial ℚ) (cB_fn I : L)).natDegree := by
      have hdeg_eq : (minpoly (RatFunc ℚ) (cB_fn I : L)).natDegree =
          (minpoly (Polynomial ℚ) (cB_fn I : L)).natDegree := by
        rw [hmin_eq, hmonic.natDegree_map iQK]
      rw [← hdeg_eq]
      have hpos : 0 < (minpoly (RatFunc ℚ) (cB_fn I : L)).natDegree :=
        minpoly.natDegree_pos hc_int_K
      by_contra hlt2
      push Not at hlt2
      have hdeg1 : (minpoly (RatFunc ℚ) (cB_fn I : L)).natDegree = 1 := by omega
      let mK := minpoly (RatFunc ℚ) (cB_fn I : L)
      have hmK_monic : mK.Monic := minpoly.monic hc_int_K
      have hmK_deg1 : mK.natDegree = 1 := hdeg1
      have hmK_eq : mK = Polynomial.X + Polynomial.C (mK.coeff 0) := by
        ext r
        rcases r with _ | _ | r
        · simp
        · change mK.coeff 1 = (Polynomial.X + Polynomial.C (mK.coeff 0)).coeff 1
          rw [Polynomial.coeff_add, Polynomial.coeff_X_one,
            Polynomial.coeff_C_of_ne_zero one_ne_zero, add_zero, ← hmK_deg1,
            hmK_monic.coeff_natDegree]
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),
            Polynomial.coeff_add, Polynomial.coeff_X_of_ne_one (by omega),
            Polynomial.coeff_C_of_ne_zero (by omega), add_zero]
      have haev := minpoly.aeval (RatFunc ℚ) (cB_fn I : L)
      change Polynomial.aeval (cB_fn I : L) mK = 0 at haev
      rw [hmK_eq, map_add, Polynomial.aeval_X, Polynomial.aeval_C] at haev
      have hin_range : (cB_fn I : L) ∈ Set.range (algebraMap (RatFunc ℚ) L) :=
        ⟨- mK.coeff 0, by rw [map_neg]; exact eq_neg_of_add_eq_zero_left haev |>.symm⟩
      rw [hcB_val I] at hin_range
      exact hk_nonrat I hin_range
    exact ⟨hmonic, hdeg_ge2, hirred_map⟩
  -- Scale each `minpoly (Polynomial ℚ) (cB_fn I : L)` into a monic `Q_Z_I ∈ ℤ[T][Z]`:
  choose QZ_fn hQZ_monic hQZ_deg hQZ_irred hQZ_spec using fun (I : ProperSub) =>
    scale_polyQ_to_monic_intPoly (minpoly (Polynomial ℚ) (cB_fn I : L))
      (hQ_Q_props I).1 (hQ_Q_props I).2.1 (hQ_Q_props I).2.2
  -- Step 4: Apply `hilbert_avoid_int_roots` to `QZ_fn` and `B_bad`!
  obtain ⟨t₀, hB_t₀, havoid⟩ :=
    hilbert_avoid_int_roots QZ_fn hQZ_monic hQZ_deg hQZ_irred B_bad hB_ne
  refine ⟨t₀, hB_t₀, ?_⟩
  -- Step 5: Prove `f₀ := (F_Z.map (evalRingHom t₀)).map (Int.castRingHom ℚ) ∈ ℚ[X]` is irreducible!
  let f₀ : Polynomial ℚ := (F_Z.map (Polynomial.evalRingHom t₀)).map (Int.castRingHom ℚ)
  have hf₀_monic : f₀.Monic := (hF_monic.map _).map _
  have hf₀_deg : f₀.natDegree = n := by
    dsimp [f₀]
    rw [(hF_monic.map _).natDegree_map, hF_monic.natDegree_map, hn_eq]
  have hn_ge2 : 2 ≤ n := by rw [← hn_eq]; exact hF_deg
  -- Suppose for contradiction that `f₀` is NOT irreducible in `ℚ[X]`:
  by_contra hf₀_not_irred
  have hnot_unit : ¬ IsUnit f₀ := by
    intro hu
    have := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  rw [irreducible_iff] at hf₀_not_irred
  push Not at hf₀_not_irred
  obtain ⟨g₀, h₀, hf₀_fac, hg₀_not_u, hh₀_not_u⟩ := hf₀_not_irred hnot_unit
  change f₀ = g₀ * h₀ at hf₀_fac
  have hg₀_ne : g₀ ≠ 0 := fun h => by rw [h, zero_mul] at hf₀_fac; exact hf₀_monic.ne_zero hf₀_fac
  have hh₀_ne : h₀ ≠ 0 := fun h => by rw [h, mul_zero] at hf₀_fac; exact hf₀_monic.ne_zero hf₀_fac
  have hg₀_deg_pos : 1 ≤ g₀.natDegree := by
    by_contra h0
    have hd0 : g₀.natDegree = 0 := by omega
    rw [Polynomial.eq_C_of_natDegree_eq_zero hd0] at hg₀_not_u hg₀_ne
    have hc_ne : g₀.coeff 0 ≠ 0 := fun hc => hg₀_ne (by simp [hc])
    exact hg₀_not_u (Polynomial.isUnit_C.mpr (IsUnit.mk0 _ hc_ne))
  have hh₀_deg_pos : 1 ≤ h₀.natDegree := by
    by_contra h0
    have hd0 : h₀.natDegree = 0 := by omega
    rw [Polynomial.eq_C_of_natDegree_eq_zero hd0] at hh₀_not_u hh₀_ne
    have hc_ne : h₀.coeff 0 ≠ 0 := fun hc => hh₀_ne (by simp [hc])
    exact hh₀_not_u (Polynomial.isUnit_C.mpr (IsUnit.mk0 _ hc_ne))
  have hdeg_add : n = g₀.natDegree + h₀.natDegree := by
    rw [← hf₀_deg, hf₀_fac, Polynomial.natDegree_mul hg₀_ne hh₀_ne]
  let g : Polynomial ℚ := Polynomial.C (g₀.leadingCoeff)⁻¹ * g₀
  have hg_monic : g.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff, Polynomial.natDegree_C_mul
      (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hg₀_ne)),
      Polynomial.coeff_C_mul, ← Polynomial.leadingCoeff,
      inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hg₀_ne)]
  have hg_deg : g.natDegree = g₀.natDegree :=
    Polynomial.natDegree_C_mul (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hg₀_ne))
  have hg_dvd_f₀ : g ∣ f₀ :=
    ⟨Polynomial.C g₀.leadingCoeff * h₀, by
      dsimp [g]
      have h1 : Polynomial.C (g₀.leadingCoeff)⁻¹ * Polynomial.C g₀.leadingCoeff = 1 := by
        rw [← Polynomial.C_mul, inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hg₀_ne),
          map_one]
      calc f₀ = g₀ * h₀ := hf₀_fac
        _ = 1 * (g₀ * h₀) := (one_mul _).symm
        _ = (Polynomial.C (g₀.leadingCoeff)⁻¹ * Polynomial.C g₀.leadingCoeff) * (g₀ * h₀) := by
            rw [h1]
        _ = Polynomial.C (g₀.leadingCoeff)⁻¹ * g₀ * (Polynomial.C g₀.leadingCoeff * h₀) := by
            ring⟩
  -- Step 6: Pick a maximal ideal `𝔐` of `B_int` lying over `ker (evalRingHom (t₀ : ℚ))`!
  let evQ : Polynomial ℚ →+* ℚ := Polynomial.evalRingHom (t₀ : ℚ)
  have hevQ_surj : Function.Surjective evQ := fun q => ⟨Polynomial.C q, Polynomial.eval_C⟩
  let P_max : Ideal (Polynomial ℚ) := RingHom.ker evQ
  have hP_isMax : P_max.IsMaximal := RingHom.ker_isMaximal_of_surjective evQ hevQ_surj
  have hker_le : RingHom.ker (algebraMap (Polynomial ℚ) B_int) ≤ P_max := by
    intro p hp
    rw [RingHom.mem_ker] at hp
    have hpL : algebraMap (Polynomial ℚ) L p = 0 := congrArg Subtype.val hp
    have hinj_QL : Function.Injective (algebraMap (Polynomial ℚ) L) := by
      rw [IsScalarTower.algebraMap_eq (Polynomial ℚ) (RatFunc ℚ) L]
      exact (algebraMap (RatFunc ℚ) L).injective.comp iQK_injective
    have hp0 : p = 0 := hinj_QL (by rw [hpL, map_zero])
    rw [hp0]
    exact P_max.zero_mem
  obtain ⟨𝔐, h𝔐_max, h𝔐_comap⟩ :=
    @Ideal.exists_ideal_over_maximal_of_isIntegral (Polynomial ℚ) _ B_int _ _ _
      P_max hP_isMax hker_le
  -- Quotient field `E := B_int ⧸ 𝔐`:
  let E := B_int ⧸ 𝔐
  let instFieldE : Field E := @Ideal.Quotient.field B_int _ 𝔐 h𝔐_max
  let π : B_int →+* E := Ideal.Quotient.mk 𝔐
  -- Canonical injection `iQE : ℚ →+* E` via `q ↦ π (algebraMap (Polynomial ℚ) B_int (C q))`:
  let iQE : ℚ →+* E := π.comp ((algebraMap (Polynomial ℚ) B_int).comp Polynomial.C)
  have hiQE_inj : Function.Injective iQE := by
    intro q₁ q₂ hq
    by_contra hne
    have h0 : iQE (q₁ - q₂) = 0 := by rw [map_sub, hq, sub_self]
    have h1 : iQE (q₁ - q₂) * iQE (q₁ - q₂)⁻¹ = iQE 1 := by
      rw [← map_mul, mul_inv_cancel₀ (sub_ne_zero.mpr hne)]
    rw [h0, zero_mul, map_one] at h1
    have : Nontrivial E := instFieldE.toNontrivial
    exact zero_ne_one h1
  -- Crucial specialization property: for all `p : Polynomial ℚ`, `π (algebraMap _ B_int p) = iQE (p.eval (t₀ : ℚ))`!
  have hπ_alg : ∀ p : Polynomial ℚ,
      π (algebraMap (Polynomial ℚ) B_int p) = iQE (p.eval (t₀ : ℚ)) := by
    intro p
    have hmem_P : p - Polynomial.C (p.eval (t₀ : ℚ)) ∈ P_max := by
      change evQ (p - Polynomial.C (p.eval (t₀ : ℚ))) = 0
      dsimp [evQ]
      simp
    rw [← h𝔐_comap, Ideal.mem_comap] at hmem_P
    have hquot_zero : π (algebraMap (Polynomial ℚ) B_int (p - Polynomial.C (p.eval (t₀ : ℚ)))) = 0 :=
      (Ideal.Quotient.eq_zero_iff_mem).mpr hmem_P
    rw [map_sub, map_sub, sub_eq_zero] at hquot_zero
    exact hquot_zero
  -- Map the splitting identity `F_QT = ∏ j, (X - C (ρB j))` in `B_int[X]` via `π` to `E[X]`:
  have hFB_splits : F_QT.map (algebraMap (Polynomial ℚ) B_int) =
      ∏ j : Fin n, (Polynomial.X - Polynomial.C (ρB j)) := by
    apply Polynomial.map_injective B_int.val.toRingHom Subtype.val_injective
    rw [Polynomial.map_map]
    have hcomp_eq : B_int.val.toRingHom.comp (algebraMap (Polynomial ℚ) B_int) =
        algebraMap (Polynomial ℚ) L := rfl
    rw [hcomp_eq, hF_L_eq, hF_splits, ← Polynomial.coe_mapRingHom, map_prod]
    refine Finset.prod_congr rfl fun j _ => ?_
    simp only [Polynomial.coe_mapRingHom, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
    rfl
  have hf₀_map_E : f₀.map iQE =
      (F_QT.map (algebraMap (Polynomial ℚ) B_int)).map π := by
    ext r
    dsimp only [f₀]
    rw [Polynomial.coeff_map, Polynomial.coeff_map, Polynomial.coeff_map,
      Polynomial.coeff_map, Polynomial.coeff_map]
    rw [hπ_alg (F_QT.coeff r)]
    congr 1
    dsimp only [F_QT, iZQ]
    rw [Polynomial.coeff_map]
    change (((F_Z.coeff r).eval t₀ : ℤ) : ℚ) =
      ((F_Z.coeff r).map (Int.castRingHom ℚ)).eval (t₀ : ℚ)
    calc (((F_Z.coeff r).eval t₀ : ℤ) : ℚ)
        = ((∑ j ∈ Finset.range ((F_Z.coeff r).natDegree + 1),
              (F_Z.coeff r).coeff j * t₀ ^ j : ℤ) : ℚ) := by
            rw [Polynomial.eval_eq_sum_range]
      _ = ∑ j ∈ Finset.range ((F_Z.coeff r).natDegree + 1),
            (((F_Z.coeff r).coeff j : ℤ) : ℚ) * (t₀ : ℚ) ^ j := by push_cast; rfl
      _ = ((F_Z.coeff r).map (Int.castRingHom ℚ)).eval (t₀ : ℚ) := by
            rw [Polynomial.eval_map, Polynomial.eval₂_eq_sum_range]; rfl
  have hf₀_E_prod : f₀.map iQE = ∏ j : Fin n, (Polynomial.X - Polynomial.C (π (ρB j))) := by
    rw [hf₀_map_E, hFB_splits, ← Polynomial.coe_mapRingHom, map_prod]
    refine Finset.prod_congr rfl fun j _ => ?_
    simp [Polynomial.coe_mapRingHom]
  -- Since `g ∣ f₀` in `ℚ[X]`, `g.map iQE` is a monic divisor of `∏ j, (X - C (π (ρB j)))` in `E[X]`!
  have hgE_monic : (g.map iQE).Monic := hg_monic.map iQE
  have hgE_dvd : g.map iQE ∣ ∏ j : Fin n, (Polynomial.X - Polynomial.C (π (ρB j))) := by
    rw [← hf₀_E_prod]
    rcases hg_dvd_f₀ with ⟨q₀, hq₀⟩
    exact ⟨q₀.map iQE, by rw [hq₀, Polynomial.map_mul]⟩
  obtain ⟨I, _, hgE_eq⟩ :=
    @monic_dvd_prod_X_sub_C E instFieldE (Fin n) _ Finset.univ (fun j => π (ρB j))
      (g.map iQE) hgE_monic hgE_dvd
  -- Compute `I.card = g.natDegree`, so `1 ≤ I.card ∧ I.card < n`, i.e., `I ∈ ProperSub`!
  have hI_card : I.card = g.natDegree := by
    have h1 : (g.map iQE).natDegree = g.natDegree := hg_monic.natDegree_map iQE
    have h2 : (∏ j ∈ I, (Polynomial.X - Polynomial.C (π (ρB j)))).natDegree = I.card := by
      have : Nontrivial E := instFieldE.toNontrivial
      rw [Polynomial.natDegree_prod_of_monic I _
        (fun j _ => Polynomial.monic_X_sub_C (π (ρB j)))]
      simp
    rw [← h1, hgE_eq, h2]
  have hI_mem : I ∈ ProperSub := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ I, ?_, ?_⟩ <;> omega
  let I_sub : ProperSub := ⟨I, hI_mem⟩
  -- Compare coefficient `kIdx I_sub` in `E` to see `π (cB_fn I_sub) = iQE y` with `y = g.coeff (kIdx I_sub)`!
  let y : ℚ := g.coeff (kIdx I_sub)
  have hπ_cB : π (cB_fn I_sub) = iQE y := by
    have hmap_PB : (PB_fn I_sub).map π =
        ∏ j ∈ I, (Polynomial.X - Polynomial.C (π (ρB j))) := by
      dsimp [PB_fn, I_sub]
      rw [← Polynomial.coe_mapRingHom, map_prod]
      refine Finset.prod_congr rfl fun j _ => ?_
      simp only [Polynomial.coe_mapRingHom, Polynomial.map_sub, Polynomial.map_X,
        Polynomial.map_C]
    have hc := congrArg (fun P : Polynomial E => P.coeff (kIdx I_sub))
      (hgE_eq.trans hmap_PB.symm)
    rw [Polynomial.coeff_map, Polynomial.coeff_map] at hc
    exact hc.symm
  -- Apply `π` to `aeval (cB_fn I_sub) (minpoly (Polynomial ℚ) (cB_fn I_sub : L)) = 0` in `B_int`:
  let Q_Q_I : Polynomial (Polynomial ℚ) := minpoly (Polynomial ℚ) (cB_fn I_sub : L)
  have haev_B : Polynomial.aeval (cB_fn I_sub) Q_Q_I = 0 := by
    apply Subtype.ext
    have hval : (Polynomial.aeval (cB_fn I_sub) Q_Q_I : B_int).1 =
        Polynomial.aeval (cB_fn I_sub : L) Q_Q_I := by
      rw [Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range,
        Polynomial.eval₂_eq_sum_range, AddSubmonoidClass.coe_finsetSum]
      refine Finset.sum_congr rfl fun m _ => rfl
    rw [hval]
    exact minpoly.aeval (Polynomial ℚ) (cB_fn I_sub : L)
  have hQ_Q_root : (Q_Q_I.map (Polynomial.evalRingHom (t₀ : ℚ))).eval y = 0 := by
    apply hiQE_inj
    rw [map_zero]
    have hπ0 : π (Polynomial.aeval (cB_fn I_sub) Q_Q_I) = 0 := by rw [haev_B, map_zero]
    rw [← hπ0, Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range, map_sum]
    have hdeg_le : (Q_Q_I.map (Polynomial.evalRingHom (t₀ : ℚ))).natDegree <
        Q_Q_I.natDegree + 1 := Nat.lt_succ_of_le Polynomial.natDegree_map_le
    rw [Polynomial.eval_eq_sum_range' hdeg_le, map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Polynomial.coeff_map, map_mul, map_pow, map_mul, map_pow, hπ_alg (Q_Q_I.coeff m), hπ_cB]
    rfl
  obtain ⟨z₀, hz₀_root⟩ := hQZ_spec I_sub t₀ y hQ_Q_root
  exact havoid I_sub z₀ hz₀_root

end HilbertIrredProof

namespace HilbertIrredProof

open Polynomial

/- ### Linear Factor Splitting Criterion over a Field -/

/-- If `ρ : ι → E` is injective and `M ∈ E[X]` vanishes at `ρ j` for every `j ∈ S`, then
`∏ j ∈ S, (X - C (ρ j))` divides `M` in `E[X]`. -/
lemma prod_X_sub_C_dvd_of_roots {E : Type*} [Field E] {ι : Type*} [DecidableEq ι]
    (S : Finset ι) {ρ : ι → E} (hρ_inj : Function.Injective ρ) :
    ∀ (M : Polynomial E), (∀ j ∈ S, M.eval (ρ j) = 0) →
      (∏ j ∈ S, (Polynomial.X - Polynomial.C (ρ j))) ∣ M := by
  refine Finset.induction_on S ?_ ?_
  · intro M _
    rw [Finset.prod_empty]
    exact one_dvd M
  · intro j₀ S₀ hj₀_not ih M hroots
    rw [Finset.prod_insert hj₀_not]
    have hdvd₀ : (∏ j ∈ S₀, (Polynomial.X - Polynomial.C (ρ j))) ∣ M :=
      ih M fun j hj => hroots j (Finset.mem_insert_of_mem hj)
    rcases hdvd₀ with ⟨Q, rfl⟩
    have hev₀ : ((∏ j ∈ S₀, (Polynomial.X - Polynomial.C (ρ j))) * Q).eval (ρ j₀) = 0 :=
      hroots j₀ (Finset.mem_insert_self j₀ S₀)
    rw [Polynomial.eval_mul, Polynomial.eval_prod] at hev₀
    have hprod_ne : (∏ j ∈ S₀, (Polynomial.X - Polynomial.C (ρ j)).eval (ρ j₀)) ≠ 0 := by
      refine Finset.prod_ne_zero_iff.mpr fun j hj => ?_
      simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      exact sub_ne_zero.mpr (hρ_inj.ne fun hEq => hj₀_not (hEq ▸ hj))
    have hQ0 : Q.eval (ρ j₀) = 0 := (mul_eq_zero.mp hev₀).resolve_left hprod_ne
    have hlin_dvd : (Polynomial.X - Polynomial.C (ρ j₀)) ∣ Q :=
      Polynomial.dvd_iff_isRoot.mpr hQ0
    rcases hlin_dvd with ⟨R, rfl⟩
    exact ⟨R, by ring⟩

/-- A monic polynomial `M ∈ E[X]` of degree `|ι|` vanishing on `|ι|` distinct elements `ρ : ι → E`
equals `∏ j : ι, (X - C (ρ j))`. -/
lemma eq_prod_X_sub_C_of_monic_roots {E : Type*} [Field E] {ι : Type*} [Fintype ι]
    {ρ : ι → E} (hρ_inj : Function.Injective ρ)
    {M : Polynomial E} (hM_monic : M.Monic) (hM_deg : M.natDegree = Fintype.card ι)
    (hroots : ∀ j : ι, M.eval (ρ j) = 0) :
    M = ∏ j : ι, (Polynomial.X - Polynomial.C (ρ j)) := by
  classical
  let P : Polynomial E := ∏ j : ι, (Polynomial.X - Polynomial.C (ρ j))
  have hP_monic : P.Monic :=
    Polynomial.monic_prod_of_monic _ _ fun j _ => Polynomial.monic_X_sub_C (ρ j)
  have hP_deg : P.natDegree = Fintype.card ι := by
    dsimp [P]
    rw [Polynomial.natDegree_prod_of_monic _ _ fun j _ => Polynomial.monic_X_sub_C (ρ j)]
    simp
  have hdvd : P ∣ M := prod_X_sub_C_dvd_of_roots Finset.univ hρ_inj M fun j _ => hroots j
  rcases hdvd with ⟨Q, hMQ⟩
  have hQ_ne : Q ≠ 0 := fun h0 => by rw [h0, mul_zero] at hMQ; exact hM_monic.ne_zero hMQ
  have hdeg_sum : M.natDegree = P.natDegree + Q.natDegree := by
    rw [hMQ, Polynomial.natDegree_mul hP_monic.ne_zero hQ_ne]
  have hQ_deg0 : Q.natDegree = 0 := by omega
  rw [Polynomial.eq_C_of_natDegree_eq_zero hQ_deg0] at hMQ
  have hlead : M.leadingCoeff = (P * Polynomial.C (Q.coeff 0)).leadingCoeff :=
    congrArg Polynomial.leadingCoeff hMQ
  rw [hM_monic.leadingCoeff, Polynomial.leadingCoeff_mul, hP_monic.leadingCoeff, one_mul,
    Polynomial.leadingCoeff_C] at hlead
  rw [hMQ, ← hlead, map_one, mul_one]

lemma splits_prod_X_sub_C {E : Type*} [Field E] {ι : Type*} (S : Finset ι) (ρ : ι → E) :
    (∏ j ∈ S, (Polynomial.X - Polynomial.C (ρ j))).Splits := by
  classical
  refine Finset.induction_on S ?_ ?_
  · rw [Finset.prod_empty, ← Polynomial.C_1]
    exact Polynomial.Splits.C 1
  · intro j₀ S₀ hj₀_not ih
    rw [Finset.prod_insert hj₀_not]
    exact Polynomial.Splits.mul (Polynomial.Splits.X_sub_C (ρ j₀)) ih

/- ### Homogenized Polynomial Substitution in `ℤ[T][X]` and Specialization to `ℚ[X]` -/

/-- Homogenized substitution `H ^ d * P(R / H)` in `ℤ[T][X]`, where `d = P.natDegree`. -/
noncomputable def homEval (P : Polynomial (Polynomial ℤ)) (H : Polynomial ℤ)
    (R : Polynomial (Polynomial ℤ)) : Polynomial (Polynomial ℤ) :=
  ∑ i ∈ Finset.range (P.natDegree + 1),
    Polynomial.C (P.coeff i * H ^ (P.natDegree - i)) * R ^ i

/-- Specialize `A ∈ ℤ[T][X]` at `t₀ : ℤ` and cast coefficients to `ℚ[X]`. -/
noncomputable def specQ (A : Polynomial (Polynomial ℤ)) (t₀ : ℤ) : Polynomial ℚ :=
  (A.map (Polynomial.evalRingHom t₀)).map (Int.castRingHom ℚ)

lemma specQ_add (A B : Polynomial (Polynomial ℤ)) (t₀ : ℤ) :
    specQ (A + B) t₀ = specQ A t₀ + specQ B t₀ := by
  simp [specQ, Polynomial.map_add]

lemma specQ_sub (A B : Polynomial (Polynomial ℤ)) (t₀ : ℤ) :
    specQ (A - B) t₀ = specQ A t₀ - specQ B t₀ := by
  simp [specQ, Polynomial.map_sub]

lemma specQ_mul (A B : Polynomial (Polynomial ℤ)) (t₀ : ℤ) :
    specQ (A * B) t₀ = specQ A t₀ * specQ B t₀ := by
  simp [specQ, Polynomial.map_mul]

lemma specQ_pow (A : Polynomial (Polynomial ℤ)) (k : ℕ) (t₀ : ℤ) :
    specQ (A ^ k) t₀ = (specQ A t₀) ^ k := by
  induction k with
  | zero => simp [specQ]
  | succ k ih => rw [pow_succ, specQ_mul, ih, pow_succ]

lemma specQ_C (p : Polynomial ℤ) (t₀ : ℤ) :
    specQ (Polynomial.C p) t₀ = Polynomial.C ((p.eval t₀ : ℤ) : ℚ) := by
  simp [specQ]

lemma specQ_X (t₀ : ℤ) :
    specQ Polynomial.X t₀ = Polynomial.X := by
  simp [specQ]

lemma aeval_homEval_L {L : Type*} [Field L] [Algebra (RatFunc ℚ) L]
    (P : Polynomial (Polynomial ℤ)) (H : Polynomial ℤ) (R : Polynomial (Polynomial ℤ))
    (x y : L)
    (hxy : Polynomial.aeval x (R.map iZK) = algebraMap (RatFunc ℚ) L (iZK H) * y) :
    Polynomial.aeval x ((homEval P H R).map iZK) =
      (algebraMap (RatFunc ℚ) L (iZK H)) ^ P.natDegree *
        Polynomial.aeval y (P.map iZK) := by
  let hL : L := algebraMap (RatFunc ℚ) L (iZK H)
  unfold homEval
  rw [← Polynomial.coe_mapRingHom iZK, map_sum, Polynomial.coe_mapRingHom, map_sum]
  have hrhs : Polynomial.aeval y (P.map iZK) =
      ∑ i ∈ Finset.range (P.natDegree + 1),
        algebraMap (RatFunc ℚ) L (iZK (P.coeff i)) * y ^ i := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_map, Polynomial.eval₂_eq_sum_range'
      (hn := Nat.lt_succ_of_le le_rfl)]
    rfl
  rw [hrhs, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi_le : i ≤ P.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  let evx : Polynomial (RatFunc ℚ) →ₐ[RatFunc ℚ] L := Polynomial.aeval x
  rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
    map_mul evx, Polynomial.aeval_C, map_pow evx, hxy,
    map_mul iZK, map_pow iZK, map_mul (algebraMap (RatFunc ℚ) L),
    map_pow (algebraMap (RatFunc ℚ) L)]
  change (algebraMap (RatFunc ℚ) L (iZK (P.coeff i)) * hL ^ (P.natDegree - i)) * (hL * y) ^ i =
    hL ^ P.natDegree * (algebraMap (RatFunc ℚ) L (iZK (P.coeff i)) * y ^ i)
  rw [mul_pow]
  have hpow : hL ^ (P.natDegree - i) * hL ^ i = hL ^ P.natDegree := by
    rw [← pow_add, Nat.sub_add_cancel hi_le]
  calc (algebraMap (RatFunc ℚ) L (iZK (P.coeff i)) * hL ^ (P.natDegree - i)) * (hL ^ i * y ^ i)
      = (hL ^ (P.natDegree - i) * hL ^ i) *
          (algebraMap (RatFunc ℚ) L (iZK (P.coeff i)) * y ^ i) := by ring
    _ = hL ^ P.natDegree * (algebraMap (RatFunc ℚ) L (iZK (P.coeff i)) * y ^ i) := by rw [hpow]

lemma aeval_specQ_homEval {K₀ : Type*} [Field K₀] [Algebra ℚ K₀]
    (P : Polynomial (Polynomial ℤ)) (H : Polynomial ℤ) (R : Polynomial (Polynomial ℤ))
    (t₀ : ℤ) (x y : K₀)
    (hxy : Polynomial.aeval x (specQ R t₀) = algebraMap ℚ K₀ ((H.eval t₀ : ℤ) : ℚ) * y) :
    Polynomial.aeval x (specQ (homEval P H R) t₀) =
      (algebraMap ℚ K₀ ((H.eval t₀ : ℤ) : ℚ)) ^ P.natDegree *
        Polynomial.aeval y (specQ P t₀) := by
  let h0 : K₀ := algebraMap ℚ K₀ ((H.eval t₀ : ℤ) : ℚ)
  have hspec_sum : specQ (homEval P H R) t₀ =
      ∑ i ∈ Finset.range (P.natDegree + 1),
        Polynomial.C ((((P.coeff i).eval t₀ : ℤ) : ℚ) * ((H.eval t₀ : ℤ) : ℚ) ^ (P.natDegree - i)) *
          (specQ R t₀) ^ i := by
    unfold homEval specQ
    rw [← Polynomial.coe_mapRingHom (Int.castRingHom ℚ),
      ← Polynomial.coe_mapRingHom (Polynomial.evalRingHom t₀), map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [Polynomial.coe_mapRingHom, Polynomial.map_pow]
  rw [hspec_sum, map_sum]
  have hrhs : Polynomial.aeval y (specQ P t₀) =
      ∑ i ∈ Finset.range (P.natDegree + 1),
        algebraMap ℚ K₀ (((P.coeff i).eval t₀ : ℤ) : ℚ) * y ^ i := by
    have hdeg_le : (specQ P t₀).natDegree < P.natDegree + 1 :=
      Nat.lt_succ_of_le (le_trans Polynomial.natDegree_map_le Polynomial.natDegree_map_le)
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range' (hn := hdeg_le)]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp [specQ]
    rw [Polynomial.coeff_map, Polynomial.coeff_map]
    rfl
  rw [hrhs, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi_le : i ≤ P.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [map_mul, map_pow, Polynomial.aeval_C, map_mul, map_pow, hxy, mul_pow]
  change (algebraMap ℚ K₀ (((P.coeff i).eval t₀ : ℤ) : ℚ) * h0 ^ (P.natDegree - i)) *
      (h0 ^ i * y ^ i) =
    h0 ^ P.natDegree * (algebraMap ℚ K₀ (((P.coeff i).eval t₀ : ℤ) : ℚ) * y ^ i)
  have hpow : h0 ^ (P.natDegree - i) * h0 ^ i = h0 ^ P.natDegree := by
    rw [← pow_add, Nat.sub_add_cancel hi_le]
  calc (algebraMap ℚ K₀ (((P.coeff i).eval t₀ : ℤ) : ℚ) * h0 ^ (P.natDegree - i)) *
        (h0 ^ i * y ^ i)
      = (h0 ^ (P.natDegree - i) * h0 ^ i) *
          (algebraMap ℚ K₀ (((P.coeff i).eval t₀ : ℤ) : ℚ) * y ^ i) := by ring
    _ = h0 ^ P.natDegree *
          (algebraMap ℚ K₀ (((P.coeff i).eval t₀ : ℤ) : ℚ) * y ^ i) := by rw [hpow]

/- ### Constructing `GaloisRealization ℚ G` from an Irreducible Specialized `f₀ = specQ F_Z t₀` -/

section IrredSpecialization

/-- Core Galois specialization construction at an irreducible specialization `f₀ = specQ F_Z t₀`. -/
lemma galoisRealization_of_irred_spec
    {G : Type} [Group G]
    {AutL : Type*} [Group AutL] [Fintype AutL]
    (eG : G ≃* AutL)
    {n : ℕ} (hn_card : Fintype.card AutL = n) (hn_ge2 : 2 ≤ n)
    (F_Z : Polynomial (Polynomial ℤ)) (hF_monic : F_Z.Monic) (hF_deg : F_Z.natDegree = n)
    (H : Polynomial ℤ) (r : AutL → Polynomial (Polynomial ℤ))
    (hdvd_one : F_Z ∣ (r 1 - Polynomial.C H * Polynomial.X))
    (hdvd_root : ∀ σ : AutL, F_Z ∣ homEval F_Z H (r σ))
    (hdvd_comp : ∀ σ τ : AutL,
      F_Z ∣ (homEval (r τ) H (r σ) - Polynomial.C (H ^ (r τ).natDegree) * r (σ * τ)))
    (t₀ : ℤ) (hH_t₀ : H.eval t₀ ≠ 0)
    (hsep_t₀ : ∀ σ τ : AutL, σ ≠ τ →
      ∃ U V : Polynomial (Polynomial ℤ), ∃ B : Polynomial ℤ,
        B.eval t₀ ≠ 0 ∧ U * F_Z + V * (r σ - r τ) = Polynomial.C B)
    (f₀ : Polynomial ℚ) (hf₀_eq : f₀ = specQ F_Z t₀)
    [Fact (Irreducible f₀)] :
    InverseGalois.IsRealizable ℚ G := by
  classical
  have hf₀_monic : f₀.Monic := by
    rw [hf₀_eq]; exact (hF_monic.map _).map _
  have hf₀_deg : f₀.natDegree = n := by
    rw [hf₀_eq]; dsimp [specQ]
    rw [(hF_monic.map _).natDegree_map, hF_monic.natDegree_map, hF_deg]
  let K₀ : Type := AdjoinRoot f₀
  let α₀ : K₀ := AdjoinRoot.root f₀
  have hα₀_root : Polynomial.aeval α₀ f₀ = 0 := by
    rw [Polynomial.aeval_def]; exact AdjoinRoot.eval₂_root f₀
  have hf₀_dvd_zero : ∀ A : Polynomial (Polynomial ℤ), F_Z ∣ A →
      Polynomial.aeval α₀ (specQ A t₀) = 0 := by
    rintro A ⟨Q, rfl⟩
    rw [specQ_mul, map_mul, ← hf₀_eq, hα₀_root, zero_mul]
  let h_rat : ℚ := ((H.eval t₀ : ℤ) : ℚ)
  have hh_rat_ne : h_rat ≠ 0 := Int.cast_ne_zero.mpr hH_t₀
  let h_K₀ : K₀ := algebraMap ℚ K₀ h_rat
  have hh_K₀_ne : h_K₀ ≠ 0 :=
    fun h0 => hh_rat_ne ((algebraMap ℚ K₀).injective (by rw [map_zero]; exact h0))
  let γ : AutL → K₀ := fun σ => Polynomial.aeval α₀ (specQ (r σ) t₀) / h_K₀
  have hγ_mul : ∀ σ : AutL, Polynomial.aeval α₀ (specQ (r σ) t₀) = h_K₀ * γ σ := fun σ => by
    dsimp [γ]; rw [mul_div_cancel₀ _ hh_K₀_ne]
  -- 1. `γ 1 = α₀`:
  have hγ_one : γ 1 = α₀ := by
    have h0 := hf₀_dvd_zero _ hdvd_one
    rw [specQ_sub, specQ_mul, specQ_C, specQ_X, map_sub, map_mul,
      Polynomial.aeval_C, Polynomial.aeval_X, hγ_mul 1] at h0
    change h_K₀ * γ 1 - h_K₀ * α₀ = 0 at h0
    have hdiff : h_K₀ * (γ 1 - α₀) = 0 := by linear_combination h0
    exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hh_K₀_ne)
  -- 2. Every `γ σ` is a root of `f₀` in `K₀`:
  have hγ_is_root : ∀ σ : AutL, Polynomial.eval₂ (algebraMap ℚ K₀) (γ σ) f₀ = 0 := by
    intro σ
    have h0 := hf₀_dvd_zero _ (hdvd_root σ)
    rw [aeval_specQ_homEval F_Z H (r σ) t₀ α₀ (γ σ) (hγ_mul σ)] at h0
    have hspec : Polynomial.aeval (γ σ) (specQ F_Z t₀) = 0 :=
      (mul_eq_zero.mp h0).resolve_left (pow_ne_zero _ hh_K₀_ne)
    rw [← hf₀_eq, Polynomial.aeval_def] at hspec
    exact hspec
  -- 3. Define `ℚ`-algebra endomorphisms `ψ σ : K₀ →ₐ[ℚ] K₀` sending `α₀ ↦ γ σ`:
  have h_qhom_eq : ∀ φ₁ φ₂ : ℚ →+* K₀, φ₁ = φ₂ := RingHom.ext_rat
  have algHom_ext_K₀ : ∀ {g₁ g₂ : K₀ →ₐ[ℚ] K₀}, g₁ α₀ = g₂ α₀ → g₁ = g₂ := by
    intro g₁ g₂ hroot
    apply AlgHom.coe_ringHom_injective
    apply Ideal.Quotient.ringHom_ext
    apply Polynomial.ringHom_ext'
    · exact h_qhom_eq _ _
    · exact hroot
  let ψRing : AutL → (K₀ →+* K₀) := fun σ =>
    AdjoinRoot.lift (algebraMap ℚ K₀) (γ σ) (hγ_is_root σ)
  let ψ : AutL → (K₀ →ₐ[ℚ] K₀) := fun σ =>
    { ψRing σ with
      commutes' := fun q => by
        change ψRing σ (algebraMap ℚ K₀ q) = algebraMap ℚ K₀ q
        rw [eq_ratCast (algebraMap ℚ K₀) q, map_ratCast] }
  have hψ_root : ∀ σ : AutL, ψ σ α₀ = γ σ := fun σ =>
    AdjoinRoot.lift_root (hγ_is_root σ)
  have hψ_one : ψ 1 = AlgHom.id ℚ K₀ := by
    apply algHom_ext_K₀
    rw [hψ_root 1, hγ_one, AlgHom.id_apply]
  have hψ_mul : ∀ σ τ : AutL, ψ (σ * τ) = (ψ σ).comp (ψ τ) := by
    intro σ τ
    apply algHom_ext_K₀
    rw [hψ_root (σ * τ), AlgHom.comp_apply, hψ_root τ]
    -- Compute `ψ σ (γ τ) = aeval (γ σ) (specQ (r τ) t₀) / h_K₀`:
    have hψ_h : ψ σ h_K₀ = h_K₀ := (ψ σ).commutes h_rat
    have hψ_aeval : ψ σ (Polynomial.aeval α₀ (specQ (r τ) t₀)) =
        Polynomial.aeval (γ σ) (specQ (r τ) t₀) := by
      rw [← Polynomial.aeval_algHom_apply (ψ σ) α₀ (specQ (r τ) t₀), hψ_root σ]
    have hψ_γτ : ψ σ (γ τ) = Polynomial.aeval (γ σ) (specQ (r τ) t₀) / h_K₀ := by
      dsimp [γ]
      rw [map_div₀, hψ_aeval, hψ_h]
    rw [hψ_γτ]
    have h0 := hf₀_dvd_zero _ (hdvd_comp σ τ)
    rw [specQ_sub, specQ_mul, specQ_C, map_sub, map_mul, Polynomial.aeval_C,
      aeval_specQ_homEval (r τ) H (r σ) t₀ α₀ (γ σ) (hγ_mul σ), hγ_mul (σ * τ)] at h0
    have hpow_cast : algebraMap ℚ K₀ ((((H ^ (r τ).natDegree).eval t₀ : ℤ) : ℚ)) =
        h_K₀ ^ (r τ).natDegree := by
      rw [Polynomial.eval_pow, Int.cast_pow, map_pow]
    rw [hpow_cast] at h0
    change h_K₀ ^ (r τ).natDegree * Polynomial.aeval (γ σ) (specQ (r τ) t₀) -
      h_K₀ ^ (r τ).natDegree * (h_K₀ * γ (σ * τ)) = 0 at h0
    have hdiff : h_K₀ ^ (r τ).natDegree *
        (Polynomial.aeval (γ σ) (specQ (r τ) t₀) - h_K₀ * γ (σ * τ)) = 0 := by
      linear_combination h0
    have heq_num : Polynomial.aeval (γ σ) (specQ (r τ) t₀) = h_K₀ * γ (σ * τ) :=
      sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left (pow_ne_zero _ hh_K₀_ne))
    rw [heq_num, mul_div_cancel_left₀ _ hh_K₀_ne]
  -- 4. Upgrade `ψ σ` to `φ σ : K₀ ≃ₐ[ℚ] K₀` via explicit inverse `ψ σ⁻¹`:
  let φ : AutL → (K₀ ≃ₐ[ℚ] K₀) := fun σ =>
    AlgEquiv.ofAlgHom (ψ σ) (ψ σ⁻¹)
      (by rw [← hψ_mul, mul_inv_cancel, hψ_one])
      (by rw [← hψ_mul, inv_mul_cancel, hψ_one])
  let φHom : AutL →* (K₀ ≃ₐ[ℚ] K₀) :=
    { toFun := φ
      map_one' := by ext x; change ψ 1 x = x; rw [hψ_one]; rfl
      map_mul' := fun σ τ => by
        ext x
        change ψ (σ * τ) x = ψ σ (ψ τ x)
        rw [hψ_mul]
        rfl }
  -- 5. Distinctness of all `γ σ` (`γ` is injective, hence `φHom` is injective):
  have hγ_inj : Function.Injective γ := by
    intro σ τ hEq
    by_contra hne
    obtain ⟨U, V, B, hB_t₀, hbez⟩ := hsep_t₀ σ τ hne
    have hev := congrArg (fun P => Polynomial.aeval α₀ (specQ P t₀)) hbez
    rw [specQ_add, specQ_mul, specQ_mul, specQ_sub, specQ_C, map_add, map_mul, map_mul,
      map_sub, ← hf₀_eq, hα₀_root, mul_zero, zero_add, hγ_mul σ, hγ_mul τ, hEq, sub_self,
      mul_zero, Polynomial.aeval_C] at hev
    have hB_rat : ((B.eval t₀ : ℤ) : ℚ) = 0 :=
      (algebraMap ℚ K₀).injective (by rw [← hev, map_zero])
    exact hB_t₀ (Int.cast_eq_zero.mp hB_rat)
  have hφ_inj : Function.Injective φHom := by
    intro σ τ hEq
    have h1 : φHom σ α₀ = φHom τ α₀ := congrArg (fun e : K₀ ≃ₐ[ℚ] K₀ => e α₀) hEq
    change ψ σ α₀ = ψ τ α₀ at h1
    rw [hψ_root, hψ_root] at h1
    exact hγ_inj h1
  -- 6. `K₀` is the splitting field of `f₀` over `ℚ`, hence `Normal ℚ K₀` and `IsGalois ℚ K₀`:
  have hf₀_K₀_prod : f₀.map (algebraMap ℚ K₀) =
      ∏ σ : AutL, (Polynomial.X - Polynomial.C (γ σ)) := by
    refine eq_prod_X_sub_C_of_monic_roots hγ_inj (hf₀_monic.map _) ?_ ?_
    · rw [hf₀_monic.natDegree_map, hf₀_deg, hn_card]
    · intro σ
      rw [Polynomial.eval_map]
      exact hγ_is_root σ
  have hf₀_splits : (f₀.map (algebraMap ℚ K₀)).Splits := by
    rw [hf₀_K₀_prod]
    exact splits_prod_X_sub_C Finset.univ γ
  have hadjoin_roots : Algebra.adjoin ℚ (f₀.rootSet K₀) = ⊤ := by
    have hα₀_mem_roots : α₀ ∈ f₀.rootSet K₀ :=
      (Polynomial.mem_rootSet_of_ne hf₀_monic.ne_zero).mpr hα₀_root
    have hα₀_adjoin : α₀ ∈ Algebra.adjoin ℚ (f₀.rootSet K₀) :=
      Algebra.subset_adjoin hα₀_mem_roots
    have hmk_hom : (AdjoinRoot.mk f₀ : Polynomial ℚ →+* K₀) = (Polynomial.aeval α₀).toRingHom := by
      apply Polynomial.ringHom_ext'
      · exact h_qhom_eq _ _
      · change AdjoinRoot.mk f₀ Polynomial.X = Polynomial.aeval α₀ Polynomial.X
        rw [Polynomial.aeval_X]
        rfl
    rw [eq_top_iff]
    intro x _
    refine @AdjoinRoot.induction_on _ _ f₀ _ x fun p => ?_
    have hmk_eq : AdjoinRoot.mk f₀ p = Polynomial.aeval α₀ p :=
      congrArg (fun φ : Polynomial ℚ →+* K₀ => φ p) hmk_hom
    rw [hmk_eq, Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range]
    let S := Algebra.adjoin ℚ (f₀.rootSet K₀)
    exact S.sum_mem fun i _ => S.mul_mem (S.algebraMap_mem _) (S.pow_mem hα₀_adjoin i)
  have hSplitField : Polynomial.IsSplittingField ℚ K₀ f₀ :=
    Polynomial.IsSplittingField.mk hf₀_splits hadjoin_roots
  have hNormal : Normal ℚ K₀ := @Normal.of_isSplittingField ℚ _ K₀ _ _ f₀ hSplitField
  have hFinDim : FiniteDimensional ℚ K₀ :=
    PowerBasis.finite (AdjoinRoot.powerBasis hf₀_monic.ne_zero)
  have hfinrank : Module.finrank ℚ K₀ = n := by
    rw [PowerBasis.finrank (AdjoinRoot.powerBasis hf₀_monic.ne_zero),
      AdjoinRoot.powerBasis_dim, hf₀_deg]
  have hGalois : IsGalois ℚ K₀ := @IsGalois.mk ℚ _ K₀ _ _ inferInstance hNormal
  -- 7. Compare cardinalities `Nat.card AutL = n = Nat.card (K₀ ≃ₐ[ℚ] K₀)` to deduce bijectivity!
  have hcard_AutK₀ : Nat.card (K₀ ≃ₐ[ℚ] K₀) = n := by
    rw [@IsGalois.card_aut_eq_finrank ℚ _ K₀ _ _ hFinDim hGalois, hfinrank]
  have hfin_AutK₀ : Finite (K₀ ≃ₐ[ℚ] K₀) :=
    Nat.finite_of_card_ne_zero (by rw [hcard_AutK₀]; omega)
  let instFintypeAutK₀ : Fintype (K₀ ≃ₐ[ℚ] K₀) := @Fintype.ofFinite _ hfin_AutK₀
  have hcard_eq : Fintype.card AutL = @Fintype.card (K₀ ≃ₐ[ℚ] K₀) instFintypeAutK₀ := by
    rw [hn_card, ← @Nat.card_eq_fintype_card (K₀ ≃ₐ[ℚ] K₀) instFintypeAutK₀, hcard_AutK₀]
  have hφ_bij : Function.Bijective φHom :=
    (@Fintype.bijective_iff_injective_and_card AutL (K₀ ≃ₐ[ℚ] K₀) _ instFintypeAutK₀ φHom).mpr
      ⟨hφ_inj, hcard_eq⟩
  let isoAut : AutL ≃* (K₀ ≃ₐ[ℚ] K₀) := MulEquiv.ofBijective φHom hφ_bij
  exact ⟨⟨{ L := K₀
            to_field := inferInstance
            to_algebra := inferInstance
            to_isGalois := hGalois
            iso := eG.trans isoAut }⟩⟩

end IrredSpecialization

/- ### Primitive Generator Preparation and Main Reduction Proof -/

/-- Every element of a simple algebraic extension `K⟮β⟯ = ⊤` is a polynomial `aeval β P` (`P ∈ K[X]`). -/
lemma exists_aeval_eq_of_adjoin_eq_top {K L : Type*} [Field K] [Field L] [Algebra K L]
    {β : L} (hβ_int : IsIntegral K β)
    (hKβ : IntermediateField.adjoin K ({β} : Set L) = ⊤) (x : L) :
    ∃ P : Polynomial K, Polynomial.aeval β P = x := by
  -- Show that `Set.range (Polynomial.aeval β)` forms an `IntermediateField K L` containing `β`!
  let E_sub : IntermediateField K L :=
    { carrier := Set.range (Polynomial.aeval β : Polynomial K →ₐ[K] L)
      add_mem' := by
        rintro _ _ ⟨P, rfl⟩ ⟨Q, rfl⟩; exact ⟨P + Q, map_add _ P Q⟩
      mul_mem' := by
        rintro _ _ ⟨P, rfl⟩ ⟨Q, rfl⟩; exact ⟨P * Q, map_mul _ P Q⟩
      zero_mem' := ⟨0, map_zero _⟩
      one_mem' := ⟨1, map_one _⟩
      algebraMap_mem' := fun c => ⟨Polynomial.C c, Polynomial.aeval_C β c⟩
      inv_mem' := by
        rintro _ ⟨P, rfl⟩
        by_cases h0 : Polynomial.aeval β P = 0
        · rw [h0, inv_zero]; exact ⟨0, map_zero _⟩
        · have hm_irred : Irreducible (minpoly K β) := minpoly.irreducible hβ_int
          have hnot_dvd : ¬ (minpoly K β ∣ P) := by
            rintro ⟨Q, rfl⟩
            apply h0
            rw [map_mul, minpoly.aeval K β, zero_mul]
          have hcop : IsCoprime (minpoly K β) P :=
            hm_irred.coprime_iff_not_dvd.mpr hnot_dvd
          rcases hcop with ⟨u, v, huv⟩
          have hev := congrArg (Polynomial.aeval β) huv
          rw [map_add, map_mul, map_mul, minpoly.aeval K β, mul_zero, zero_add, map_one] at hev
          refine ⟨v, ?_⟩
          exact eq_inv_of_mul_eq_one_left hev }
  have hβ_mem : β ∈ E_sub := ⟨Polynomial.X, Polynomial.aeval_X β⟩
  have htop_le : (⊤ : IntermediateField K L) ≤ E_sub := by
    rw [← hKβ, IntermediateField.adjoin_le_iff]
    exact Set.singleton_subset_iff.mpr hβ_mem
  exact htop_le (IntermediateField.mem_top : x ∈ (⊤ : IntermediateField K L))

/-- Realizes any finite group `G` isomorphic to `Gal(L / RatFunc ℚ)` for a finite Galois extension
`L / RatFunc ℚ` as a Galois group over `ℚ`. -/
theorem realize_of_galois_ratFunc
    (G : Type) [Group G] [Finite G]
    (L : Type) [Field L] [Algebra (RatFunc ℚ) L]
    [FiniteDimensional (RatFunc ℚ) L] [IsGalois (RatFunc ℚ) L]
    (eG : G ≃* (L ≃ₐ[RatFunc ℚ] L)) :
    InverseGalois.IsRealizable ℚ G := by
  classical
  let K := RatFunc ℚ
  let AutL := (L ≃ₐ[K] L)
  let n : ℕ := Module.finrank K L
  have hn_pos : 0 < n := Module.finrank_pos
  have hcard_Aut : Nat.card AutL = n := IsGalois.card_aut_eq_finrank K L
  have hfin_Aut : Finite AutL := Finite.of_equiv G eG.toEquiv
  let instFintypeAutL : Fintype AutL := @Fintype.ofFinite AutL hfin_Aut
  have hn_fintype : @Fintype.card AutL instFintypeAutL = n := by
    rw [← @Nat.card_eq_fintype_card AutL instFintypeAutL, hcard_Aut]
  -- Case 1: `n = 1` (trivial group `G`, realized by `ℚ / ℚ` itself):
  by_cases hn1 : n ≤ 1
  · have hn_eq1 : n = 1 := by omega
    have hcardG : Nat.card G = 1 := by
      rw [Nat.card_congr eG.toEquiv, hcard_Aut, hn_eq1]
    let instFG : Fintype G := Fintype.ofFinite G
    have hsubG : Subsingleton G :=
      (@Fintype.card_le_one_iff_subsingleton G instFG).mp
        (by rw [← @Nat.card_eq_fintype_card G instFG, hcardG])
    have hsubAutQ : Subsingleton (ℚ ≃ₐ[ℚ] ℚ) :=
      ⟨fun f g => by
        ext q
        have hf : f (algebraMap ℚ ℚ q) = algebraMap ℚ ℚ q := f.commutes q
        have hg : g (algebraMap ℚ ℚ q) = algebraMap ℚ ℚ q := g.commutes q
        exact hf.trans hg.symm⟩
    let isoTriv : G ≃* (ℚ ≃ₐ[ℚ] ℚ) :=
      { toFun := fun _ => 1
        invFun := fun _ => 1
        left_inv := fun x => @Subsingleton.elim G hsubG _ x
        right_inv := fun y => @Subsingleton.elim (ℚ ≃ₐ[ℚ] ℚ) hsubAutQ _ y
        map_mul' := fun _ _ => @Subsingleton.elim (ℚ ≃ₐ[ℚ] ℚ) hsubAutQ _ _ }
    exact ⟨⟨{ L := ℚ
              to_field := inferInstance
              to_algebra := inferInstance
              to_isGalois := IsGalois.self ℚ
              iso := isoTriv }⟩⟩
  · -- Case 2: `2 ≤ n`
    have hn_ge2 : 2 ≤ n := by omega
    -- Step 1: Primitive element `α ∈ L` with `K⟮α⟯ = ⊤`!
    obtain ⟨α, hKα_top⟩ := Field.exists_primitive_element K L
    have hα_int : IsIntegral K α := Algebra.IsIntegral.isIntegral α
    let p_α : Polynomial K := minpoly K α
    have hpα_monic : p_α.Monic := minpoly.monic hα_int
    have hpα_deg : p_α.natDegree = n := by
      have h1 := IntermediateField.adjoin.finrank hα_int
      have h2 : Module.finrank K (IntermediateField.adjoin K ({α} : Set L)) = n := by
        rw [hKα_top]
        exact IntermediateField.topEquiv.toLinearEquiv.finrank_eq
      dsimp [p_α]
      omega
    -- Step 2: Clear denominators of `p_α` to obtain `β = d₀ * α` and monic `F_Z ∈ ℤ[T][X]`
    -- with `F_Z.map iZK = minpoly K β`!
    obtain ⟨D₀, P₀, hD₀_ne, hP₀_eq⟩ := clear_den_polyRatFunc p_α
    let d₀ : K := iZK D₀
    have hd₀_ne : d₀ ≠ 0 := fun h0 => hD₀_ne (iZK_injective (by rw [map_zero]; exact h0))
    let β : L := algebraMap K L d₀ * α
    have hKβ_top : IntermediateField.adjoin K ({β} : Set L) = ⊤ := by
      rw [eq_top_iff, ← hKα_top, IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
      have hβ_mem : β ∈ IntermediateField.adjoin K ({β} : Set L) :=
        IntermediateField.mem_adjoin_simple_self K β
      have hd₀_inv_mem : algebraMap K L d₀⁻¹ ∈ IntermediateField.adjoin K ({β} : Set L) :=
        (IntermediateField.adjoin K ({β} : Set L)).algebraMap_mem d₀⁻¹
      have hα_eq : α = algebraMap K L d₀⁻¹ * β := by
        dsimp [β]
        rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hd₀_ne, map_one, one_mul]
      rw [hα_eq]
      exact (IntermediateField.adjoin K ({β} : Set L)).mul_mem hd₀_inv_mem hβ_mem
    have hβ_int : IsIntegral K β := Algebra.IsIntegral.isIntegral β
    have hminβ_deg : (minpoly K β).natDegree = n := by
      have h1 := IntermediateField.adjoin.finrank hβ_int
      have h2 : Module.finrank K (IntermediateField.adjoin K ({β} : Set L)) = n := by
        rw [hKβ_top]
        exact IntermediateField.topEquiv.toLinearEquiv.finrank_eq
      omega
    let cFZ : ℕ → Polynomial ℤ := fun i => D₀ ^ (n - 1 - i) * P₀.coeff i
    let F_Z : Polynomial (Polynomial ℤ) :=
      Polynomial.monomial n 1 + ∑ i ∈ Finset.range n, Polynomial.monomial i (cFZ i)
    have hFZ_coeff : ∀ i : ℕ, F_Z.coeff i =
        if i = n then 1 else if i < n then cFZ i else 0 := by
      intro i
      dsimp [F_Z]
      rw [Polynomial.coeff_add, Polynomial.coeff_monomial, coeff_sum_monomial n cFZ i]
      by_cases hin : i = n
      · subst hin; simp
      · have hne : n ≠ i := Ne.symm hin
        simp [hin, hne]
    have hFZ_deg : F_Z.natDegree = n := by
      apply le_antisymm
      · refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_
        rw [hFZ_coeff k, if_neg (by omega), if_neg (by omega)]
      · refine Polynomial.le_natDegree_of_ne_zero ?_
        rw [hFZ_coeff n, if_pos rfl]; exact one_ne_zero
    have hFZ_monic : F_Z.Monic := by
      rw [Polynomial.Monic, Polynomial.leadingCoeff, hFZ_deg, hFZ_coeff n, if_pos rfl]
    have hFZ_aeval_β : Polynomial.aeval β (F_Z.map iZK) = 0 := by
      have hdeg_map : (F_Z.map iZK).natDegree = n := by
        rw [hFZ_monic.natDegree_map, hFZ_deg]
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range, hdeg_map, Finset.sum_range_succ]
      have hlead : algebraMap K L ((F_Z.map iZK).coeff n) * β ^ n =
          (algebraMap K L d₀) ^ n * α ^ n := by
        rw [Polynomial.coeff_map, hFZ_coeff n, if_pos rfl, map_one, map_one, one_mul]
        dsimp [β]; rw [mul_pow]
      have hrest : ∑ i ∈ Finset.range n, algebraMap K L ((F_Z.map iZK).coeff i) * β ^ i =
          (algebraMap K L d₀) ^ n *
            ∑ i ∈ Finset.range n, algebraMap K L (p_α.coeff i) * α ^ i := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hi_lt : i < n := Finset.mem_range.mp hi
        rw [Polynomial.coeff_map, hFZ_coeff i, if_neg (ne_of_lt hi_lt), if_pos hi_lt]
        have hP₀_i : iZK (P₀.coeff i) = d₀ * p_α.coeff i := by
          have hc := congrArg (fun q : Polynomial K => q.coeff i) hP₀_eq.symm
          rw [Polynomial.coeff_map, Polynomial.coeff_C_mul] at hc
          exact hc
        have hcFZ_i : iZK (cFZ i) = d₀ ^ (n - i) * p_α.coeff i := by
          dsimp [cFZ]
          rw [map_mul, map_pow, hP₀_i]
          change d₀ ^ (n - 1 - i) * (d₀ * p_α.coeff i) = _
          have hpow : d₀ ^ (n - 1 - i) * d₀ = d₀ ^ (n - i) := by
            rw [← pow_succ]; congr 1; omega
          rw [← mul_assoc, hpow]
        rw [hcFZ_i, map_mul, map_pow]
        dsimp [β]
        rw [mul_pow]
        have hpow_L : (algebraMap K L d₀) ^ (n - i) * (algebraMap K L d₀) ^ i =
            (algebraMap K L d₀) ^ n := by
          rw [← pow_add, Nat.sub_add_cancel (le_of_lt hi_lt)]
        calc ((algebraMap K L d₀) ^ (n - i) * algebraMap K L (p_α.coeff i)) *
              ((algebraMap K L d₀) ^ i * α ^ i)
            = ((algebraMap K L d₀) ^ (n - i) * (algebraMap K L d₀) ^ i) *
                (algebraMap K L (p_α.coeff i) * α ^ i) := by ring
          _ = (algebraMap K L d₀) ^ n * (algebraMap K L (p_α.coeff i) * α ^ i) := by rw [hpow_L]
      rw [hlead, hrest, ← mul_add]
      have hpα_zero : (∑ i ∈ Finset.range n, algebraMap K L (p_α.coeff i) * α ^ i) + α ^ n = 0 := by
        have h0 := minpoly.aeval K α
        change Polynomial.aeval α p_α = 0 at h0
        have hlead1 : p_α.coeff n = 1 := by
          rw [← hpα_deg]; exact hpα_monic.coeff_natDegree
        rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range, hpα_deg,
          Finset.sum_range_succ, hlead1, map_one, one_mul] at h0
        exact h0
      rw [hpα_zero, mul_zero]
    -- Deduce `F_Z.map iZK = minpoly K β` (monic of the same degree `n`!):
    have hFZ_eq_minpoly : F_Z.map iZK = minpoly K β := by
      have hdvd : minpoly K β ∣ F_Z.map iZK := minpoly.dvd K β hFZ_aeval_β
      rcases hdvd with ⟨Q, hQ⟩
      have hFK_monic : (F_Z.map iZK).Monic := hFZ_monic.map iZK
      have hQ_ne : Q ≠ 0 := fun h0 => by rw [h0, mul_zero] at hQ; exact hFK_monic.ne_zero hQ
      have hdeg_add : (F_Z.map iZK).natDegree = (minpoly K β).natDegree + Q.natDegree := by
        rw [hQ, Polynomial.natDegree_mul (minpoly.ne_zero hβ_int) hQ_ne]
      have hQ_deg0 : Q.natDegree = 0 := by
        rw [hFZ_monic.natDegree_map, hFZ_deg, hminβ_deg] at hdeg_add
        omega
      rw [Polynomial.eq_C_of_natDegree_eq_zero hQ_deg0] at hQ
      have hlead := congrArg Polynomial.leadingCoeff hQ
      rw [hFK_monic.leadingCoeff, Polynomial.leadingCoeff_mul,
        (minpoly.monic hβ_int).leadingCoeff, one_mul, Polynomial.leadingCoeff_C] at hlead
      rw [hQ, ← hlead, map_one, mul_one]
    have hFZ_irred : Irreducible (F_Z.map iZK) := by
      rw [hFZ_eq_minpoly]; exact minpoly.irreducible hβ_int
    -- Helper: any `A ∈ ℤ[T][X]` vanishing at `β` in `L` is divisible by `F_Z` in `ℤ[T][X]`!
    have hFZ_dvd_of_aeval_zero : ∀ A : Polynomial (Polynomial ℤ),
        Polynomial.aeval β (A.map iZK) = 0 → F_Z ∣ A := by
      intro A hA0
      have hdvd_K : F_Z.map iZK ∣ A.map iZK := by
        rw [hFZ_eq_minpoly]; exact minpoly.dvd K β hA0
      rw [← Polynomial.modByMonic_eq_zero_iff_dvd hFZ_monic]
      apply Polynomial.map_injective iZK iZK_injective
      rw [Polynomial.map_zero, Polynomial.map_modByMonic _ hFZ_monic]
      exact (Polynomial.modByMonic_eq_zero_iff_dvd (hFZ_monic.map iZK)).mpr hdvd_K
    -- Step 3: Express every Galois conjugate `σ β` (`σ : AutL`) as `aeval β (r σ) / H`!
    choose P_Aut hP_Aut using fun (σ : AutL) =>
      exists_aeval_eq_of_adjoin_eq_top hβ_int hKβ_top (σ β)
    choose H_Aut R0_Aut hH_Aut_ne hR0_Aut using fun (σ : AutL) =>
      clear_den_polyRatFunc (P_Aut σ)
    let H : Polynomial ℤ := ∏ σ : AutL, H_Aut σ
    have hH_ne : H ≠ 0 := Finset.prod_ne_zero_iff.mpr fun σ _ => hH_Aut_ne σ
    let r : AutL → Polynomial (Polynomial ℤ) := fun σ =>
      Polynomial.C (∏ τ ∈ (@Finset.univ AutL instFintypeAutL).erase σ, H_Aut τ) * R0_Aut σ
    let evβ : Polynomial K →ₐ[K] L := Polynomial.aeval β
    have hr_eval : ∀ σ : AutL,
        Polynomial.aeval β ((r σ).map iZK) = algebraMap K L (iZK H) * (σ β) := by
      intro σ
      dsimp only [r]
      rw [Polynomial.map_mul, Polynomial.map_C, ← hR0_Aut σ,
        map_mul evβ, map_mul evβ,
        Polynomial.aeval_C, Polynomial.aeval_C, hP_Aut σ]
      have hH_split : H = H_Aut σ *
          ∏ τ ∈ (@Finset.univ AutL instFintypeAutL).erase σ, H_Aut τ :=
        (Finset.mul_prod_erase (@Finset.univ AutL instFintypeAutL) H_Aut
          (@Finset.mem_univ AutL instFintypeAutL σ)).symm
      rw [hH_split, map_mul iZK, map_mul (algebraMap K L)]
      ring
    -- Verify the three divisibility laws modulo `F_Z` in `ℤ[T][X]`:
    have hdvd_one : F_Z ∣ (r 1 - Polynomial.C H * Polynomial.X) := by
      apply hFZ_dvd_of_aeval_zero
      rw [Polynomial.map_sub, map_sub evβ, hr_eval 1,
        Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X,
        map_mul evβ, Polynomial.aeval_C, Polynomial.aeval_X]
      have h1β : (1 : AutL) β = β := rfl
      rw [h1β, sub_self]
    have hσ_β_root : ∀ σ : AutL, Polynomial.aeval (σ β) (F_Z.map iZK) = 0 := by
      intro σ
      have h1 : Polynomial.aeval (σ β) (F_Z.map iZK) = σ (Polynomial.aeval β (F_Z.map iZK)) :=
        Polynomial.aeval_algHom_apply σ.toAlgHom β (F_Z.map iZK)
      rw [h1, hFZ_aeval_β, map_zero]
    have hdvd_root : ∀ σ : AutL, F_Z ∣ homEval F_Z H (r σ) := by
      intro σ
      apply hFZ_dvd_of_aeval_zero
      rw [aeval_homEval_L F_Z H (r σ) β (σ β) (hr_eval σ), hσ_β_root σ, mul_zero]
    have hdvd_comp : ∀ σ τ : AutL,
        F_Z ∣ (homEval (r τ) H (r σ) - Polynomial.C (H ^ (r τ).natDegree) * r (σ * τ)) := by
      intro σ τ
      apply hFZ_dvd_of_aeval_zero
      rw [Polynomial.map_sub, map_sub evβ,
        Polynomial.map_mul, Polynomial.map_C, map_mul evβ,
        Polynomial.aeval_C, aeval_homEval_L (r τ) H (r σ) β (σ β) (hr_eval σ),
        hr_eval (σ * τ), map_pow iZK, map_pow (algebraMap K L)]
      have hσ_rτ : Polynomial.aeval (σ β) ((r τ).map iZK) =
          algebraMap K L (iZK H) * ((σ * τ) β) := by
        calc Polynomial.aeval (σ β) ((r τ).map iZK)
            = σ (Polynomial.aeval β ((r τ).map iZK)) :=
              Polynomial.aeval_algHom_apply σ.toAlgHom β ((r τ).map iZK)
          _ = algebraMap K L (iZK H) * ((σ * τ) β) := by
              rw [hr_eval τ, map_mul, σ.commutes (iZK H)]
              rfl
      rw [hσ_rτ]
      ring
    -- Distinctness of `σ β` for `σ ≠ τ`, giving Bézout polynomials `B_{σ,τ} ≠ 0` AND splitting of `F_Z` in `L`!
    have hAut_β_inj : Function.Injective (fun σ : AutL => σ β) := by
      intro σ τ hEq
      -- The equalizer `{x : L | σ x = τ x}` is an `IntermediateField K L` containing `β`!
      let EqField : IntermediateField K L :=
        { carrier := {x : L | σ x = τ x}
          add_mem' := fun {a b} ha hb => by change σ (a + b) = τ (a + b); rw [map_add, map_add, ha, hb]
          mul_mem' := fun {a b} ha hb => by change σ (a * b) = τ (a * b); rw [map_mul, map_mul, ha, hb]
          zero_mem' := by change σ 0 = τ 0; simp
          one_mem' := by change σ 1 = τ 1; simp
          algebraMap_mem' := fun c => (σ.commutes c).trans (τ.commutes c).symm
          inv_mem' := fun {a} ha => by change σ a⁻¹ = τ a⁻¹; rw [map_inv₀, map_inv₀, ha] }
      have htop_le : (⊤ : IntermediateField K L) ≤ EqField := by
        rw [← hKβ_top, IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
        exact hEq
      ext x
      exact htop_le (IntermediateField.mem_top : x ∈ (⊤ : IntermediateField K L))
    -- Bézout separation for every unequal pair `p : {p : AutL × AutL // p.1 ≠ p.2}`:
    let NePairs := {p : AutL × AutL // p.1 ≠ p.2}
    have hex_bez_pair : ∀ p : NePairs,
        ∃ (U V : Polynomial (Polynomial ℤ)) (B : Polynomial ℤ),
          B ≠ 0 ∧ U * F_Z + V * (r p.1.1 - r p.1.2) = Polynomial.C B := by
      intro ⟨⟨σ, τ⟩, hne⟩
      have hnot_dvd : ¬ (F_Z.map iZK ∣ (r σ - r τ).map iZK) := by
        rintro ⟨Q, hQ⟩
        have hev := congrArg (Polynomial.aeval β) hQ
        rw [Polynomial.map_sub, map_sub evβ, hr_eval σ, hr_eval τ,
          map_mul evβ, hFZ_aeval_β, zero_mul] at hev
        have hdiff : algebraMap K L (iZK H) * (σ β - τ β) = 0 := by
          linear_combination hev
        have hH_L_ne : algebraMap K L (iZK H) ≠ 0 := by
          intro h0
          have h1 : iZK H = 0 := (algebraMap K L).injective (by rw [h0, map_zero])
          exact hH_ne (iZK_injective (by rw [h1, map_zero]))
        have hβ_eq : σ β = τ β :=
          sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hH_L_ne)
        exact hne (hAut_β_inj hβ_eq)
      have hcop : IsCoprime (F_Z.map iZK) ((r σ - r τ).map iZK) :=
        hFZ_irred.coprime_iff_not_dvd.mpr hnot_dvd
      exact clear_bezout_intPoly F_Z (r σ - r τ) hcop
    let instFintypePairs : Fintype NePairs :=
      @Subtype.fintype (AutL × AutL) (fun p => p.1 ≠ p.2) _
        (@instFintypeProd AutL AutL instFintypeAutL instFintypeAutL)
    choose U_pair V_pair B_pair hB_pair_ne hB_pair_eq using hex_bez_pair
    let B_bad : Polynomial ℤ :=
      H * @Finset.prod NePairs _ _ (@Finset.univ NePairs instFintypePairs) B_pair
    have hB_bad_ne : B_bad ≠ 0 :=
      mul_ne_zero hH_ne (Finset.prod_ne_zero_iff.mpr fun p _ => hB_pair_ne p)
    -- Step 4: Index the `n` distinct roots `{σ β : σ : AutL}` by `Fin n` and apply Hilbert Irreducibility!
    let eFin : Fin n ≃ AutL :=
      (@Fintype.equivFinOfCardEq AutL instFintypeAutL n hn_fintype).symm
    let ρ : Fin n → L := fun j => (eFin j) β
    have hρ_inj : Function.Injective ρ := hAut_β_inj.comp eFin.injective
    have hFZ_splits_L : (F_Z.map iZK).map (algebraMap K L) =
        ∏ j : Fin n, (Polynomial.X - Polynomial.C (ρ j)) := by
      refine eq_prod_X_sub_C_of_monic_roots hρ_inj ((hFZ_monic.map iZK).map _) ?_ ?_
      · rw [(hFZ_monic.map iZK).natDegree_map, hFZ_monic.natDegree_map, hFZ_deg, Fintype.card_fin]
      · intro j
        rw [Polynomial.eval_map, ← Polynomial.aeval_def]
        exact hσ_β_root (eFin j)
    let algPQL : Algebra (Polynomial ℚ) L :=
      ((algebraMap K L).comp (algebraMap (Polynomial ℚ) K)).toAlgebra
    have towPQL : @IsScalarTower (Polynomial ℚ) K L _ _ algPQL.toSMul :=
      @IsScalarTower.of_algebraMap_eq' (Polynomial ℚ) K L _ _ _ _ _ algPQL rfl
    obtain ⟨t₀, hB_bad_t₀, hf₀_irred⟩ :=
      @hilbert_irreducibility_splitting_poly L _ _ algPQL towPQL F_Z hFZ_monic
        (by rw [hFZ_deg]; exact hn_ge2) hFZ_irred n hFZ_deg ρ hFZ_splits_L B_bad hB_bad_ne
    have hH_t₀ : H.eval t₀ ≠ 0 := by
      intro h0
      apply hB_bad_t₀
      show (H * @Finset.prod NePairs _ _ (@Finset.univ NePairs instFintypePairs) B_pair).eval t₀ = 0
      rw [Polynomial.eval_mul, h0, zero_mul]
    have hsep_t₀ : ∀ σ τ : AutL, σ ≠ τ →
        ∃ U V : Polynomial (Polynomial ℤ), ∃ B : Polynomial ℤ,
          B.eval t₀ ≠ 0 ∧ U * F_Z + V * (r σ - r τ) = Polynomial.C B := by
      intro σ τ hne
      let p : NePairs := ⟨(σ, τ), hne⟩
      refine ⟨U_pair p, V_pair p, B_pair p, ?_, hB_pair_eq p⟩
      intro hBp0
      apply hB_bad_t₀
      have hprod0 :
          (@Finset.prod NePairs _ _ (@Finset.univ NePairs instFintypePairs) B_pair).eval t₀ = 0 := by
        change (Polynomial.evalRingHom t₀)
          (@Finset.prod NePairs _ _ (@Finset.univ NePairs instFintypePairs) B_pair) = 0
        rw [map_prod]
        exact Finset.prod_eq_zero (@Finset.mem_univ NePairs instFintypePairs p) hBp0
      show (H * @Finset.prod NePairs _ _ (@Finset.univ NePairs instFintypePairs) B_pair).eval t₀ = 0
      rw [Polynomial.eval_mul, hprod0, mul_zero]
    exact @galoisRealization_of_irred_spec G _ AutL _ instFintypeAutL eG n hn_fintype hn_ge2
      F_Z hFZ_monic hFZ_deg H r hdvd_one hdvd_root hdvd_comp t₀ hH_t₀ hsep_t₀
      (specQ F_Z t₀) rfl ⟨hf₀_irred⟩

end HilbertIrredProof

theorem OMA.solution : OMA.R_InverseGalois_inverse_galois_problem_R3.H2 := by
  intro G _ _ ⟨L, instFieldL, instAlgKL, _, _, instFinDimKL, instGaloisKL, ⟨eG⟩, _⟩
  exact @HilbertIrredProof.realize_of_galois_ratFunc G _ _ L
    instFieldL instAlgKL instFinDimKL instGaloisKL eG
