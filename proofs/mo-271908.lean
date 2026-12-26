import OMAStatements.S_mo_271908
import Mathlib

open MvPolynomial OMA.S_mo_271908

namespace Aux271908

section general

variable {R : Type} [CommRing R] {n : ℕ}

theorem unip_pow {M : Matrix (Fin n) (Fin n) R} (h : IsUnipotent M) (c : ℕ) : IsUnipotent (M ^ c) := by
  unfold IsUnipotent at h ⊢
  have h1 : M ^ c - 1 = (M - 1) * ∑ i ∈ Finset.range c, M ^ i := (mul_geom_sum M c).symm
  rw [h1]
  refine Commute.isNilpotent_mul_right ?_ h
  have h2 : Commute M (M - 1) := (Commute.refl M).sub_right (Commute.one_right M)
  exact (Commute.sum_right _ _ _ fun i _ => (h2.pow_left i).symm)

end general

/-! ### One unipotent matrix -/

/-- the binomial polynomial -/
noncomputable def binom (j : ℕ) : Polynomial ℂ := Polynomial.C ((j.factorial : ℂ)⁻¹) * descPochhammer ℂ j

theorem binom_nat (j k : ℕ) : (binom j).eval (k : ℂ) = (k.choose j : ℂ) := by
  unfold binom
  rw [Polynomial.eval_mul, Polynomial.eval_C, descPochhammer_eval_eq_descFactorial,
    Nat.descFactorial_eq_factorial_mul_choose]
  have : (j.factorial : ℂ) ≠ 0 := by exact_mod_cast j.factorial_ne_zero
  push_cast
  field_simp

theorem binom_zero (x : ℂ) : (binom 0).eval x = 1 := by simp [binom]

section one

variable {n : ℕ} (T : Matrix (Fin n) (Fin n) ℂ)

/-- T^x as a polynomial in x -/
noncomputable def U (N : ℕ) (x : ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  ∑ j ∈ Finset.range (N + 1), (binom j).eval x • (T - 1) ^ j

noncomputable def Up (N : ℕ) : Matrix (Fin n) (Fin n) (Polynomial ℂ) :=
  fun a b => ∑ j ∈ Finset.range (N + 1), binom j * Polynomial.C (((T - 1) ^ j) a b)

theorem Up_eval (N : ℕ) (x : ℂ) (a b : Fin n) : (Up T N a b).eval x = U T N x a b := by
  unfold Up U
  rw [Polynomial.eval_finset_sum, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Polynomial.eval_mul, Polynomial.eval_C, Matrix.smul_apply, smul_eq_mul]

variable {T}

theorem U_nat {N : ℕ} (hN : (T - 1) ^ N = 0) (k : ℕ) : U T N k = T ^ k := by
  have h1 : T ^ k = ∑ j ∈ Finset.range (k + 1), (k.choose j : ℂ) • (T - 1) ^ j := by
    have h2 : T = (T - 1) + 1 := by rw [sub_add_cancel]
    conv_lhs => rw [h2, (Commute.one_right (T - 1)).add_pow]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [one_pow, mul_one, ← nsmul_eq_mul', Nat.cast_smul_eq_nsmul]
  have h3 : ∀ j, N ≤ j → (T - 1) ^ j = 0 := fun j hj => pow_eq_zero_of_le hj hN
  have h4 : ∀ m ≤ k + N + 1, (∀ j, m ≤ j → (binom j).eval (k : ℂ) • (T - 1) ^ j = 0) →
      ∑ j ∈ Finset.range m, (binom j).eval (k : ℂ) • (T - 1) ^ j =
        ∑ j ∈ Finset.range (k + N + 1), (binom j).eval (k : ℂ) • (T - 1) ^ j := by
    intro m hmk hm
    apply Finset.sum_subset
    · intro x hx
      rw [Finset.mem_range] at hx ⊢
      omega
    · intro x _ hx
      rw [Finset.mem_range, not_lt] at hx
      exact hm x hx
  rw [h1]
  unfold U
  have h5 : ∑ j ∈ Finset.range (k + 1), (k.choose j : ℂ) • (T - 1) ^ j =
      ∑ j ∈ Finset.range (k + 1), (binom j).eval (k : ℂ) • (T - 1) ^ j :=
    Finset.sum_congr rfl fun j _ => by rw [binom_nat]
  rw [h5, h4 (N + 1) (by omega) (fun j hj => by rw [h3 j (by omega), smul_zero]),
    h4 (k + 1) (by omega) (fun j hj => by rw [binom_nat, Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_smul])]

theorem poly_ext {p q : Polynomial ℂ} (h : ∀ k : ℕ, p.eval (k : ℂ) = q.eval (k : ℂ)) : p = q := by
  apply Polynomial.eq_of_infinite_eval_eq
  apply (Set.infinite_range_of_injective (Nat.cast_injective (R := ℂ))).mono
  rintro _ ⟨k, rfl⟩
  exact h k

theorem U_succ {N : ℕ} (hN : (T - 1) ^ N = 0) (x : ℂ) : U T N (x + 1) = T * U T N x := by
  ext a b
  have h1 : (Up T N a b).comp (Polynomial.X + 1) = ∑ c, Polynomial.C (T a c) * Up T N c b := by
    apply poly_ext
    intro k
    rw [Polynomial.eval_comp, Polynomial.eval_finset_sum]
    simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C,
      Up_eval]
    rw [← Nat.cast_succ, U_nat hN, U_nat hN, pow_succ', Matrix.mul_apply]
  have h2 := congrArg (Polynomial.eval x) h1
  rw [Polynomial.eval_comp, Polynomial.eval_finset_sum] at h2
  simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C,
      Up_eval] at h2
  rw [h2, Matrix.mul_apply]

theorem U_comm {S : Matrix (Fin n) (Fin n) ℂ} (h : Commute T S) (N : ℕ) (x : ℂ) : Commute (U T N x) S := by
  unfold U
  apply Commute.sum_left
  intro j _
  apply Commute.smul_left
  exact (h.sub_left (Commute.one_left S)).pow_left j

theorem U_unit (hT : IsUnipotent T) (N : ℕ) (x : ℂ) : IsUnit (U T N x) := by
  have h1 : U T N x = (∑ j ∈ Finset.range N, (binom (j + 1)).eval x • (T - 1) ^ j) * (T - 1) + 1 := by
    unfold U
    rw [Finset.sum_range_succ', pow_zero, binom_zero, one_smul, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_mul_assoc, pow_succ]
  rw [h1]
  apply IsNilpotent.isUnit_add_one
  refine Commute.isNilpotent_mul_left ?_ hT
  apply Commute.sum_left
  intro j _
  exact ((Commute.refl (T - 1)).pow_left j).smul_left _

end one

/-! ### The frame -/

theorem valueAt_mul {r n : ℕ} (P Q : Matrix (Fin n) (Fin n) (MvPolynomial (Fin r) ℂ)) (z : Fin r → ℂ) :
    valueAt (P * Q) z = valueAt P z * valueAt Q z := by
  unfold valueAt
  exact Matrix.map_mul

theorem valueAt_one {r n : ℕ} (z : Fin r → ℂ) :
    valueAt (1 : Matrix (Fin n) (Fin n) (MvPolynomial (Fin r) ℂ)) z = 1 := by
  unfold valueAt
  exact Matrix.map_one _ (map_zero _) (map_one _)

theorem frame_exists (n : ℕ) : ∀ (r : ℕ) (T : Fin r → Matrix (Fin n) (Fin n) ℂ), (∀ i j, Commute (T i) (T j)) →
    (∀ i, IsUnipotent (T i)) → ∃ P, IsPolynomialFlatFrame T P := by
  intro r
  induction r with
  | zero =>
    intro T _ _
    exact ⟨1, valueAt_one _, fun z => by rw [valueAt_one]; exact isUnit_one, fun i => i.elim0⟩
  | succ r ih =>
    intro T hc hu
    obtain ⟨P', h0, h1, h2⟩ := ih (fun i => T i.succ) (fun i j => hc _ _) (fun i => hu _)
    obtain ⟨N, hN⟩ := hu 0
    let A : Matrix (Fin n) (Fin n) (MvPolynomial (Fin (r + 1)) ℂ) :=
      fun a b => Polynomial.aeval (X 0) (Up (T 0) N a b)
    let B : Matrix (Fin n) (Fin n) (MvPolynomial (Fin (r + 1)) ℂ) := P'.map (rename Fin.succ)
    have hA : ∀ z, valueAt A z = U (T 0) N (z 0) := by
      intro z
      ext a b
      rw [← Up_eval]
      change eval z (Polynomial.aeval (X 0) (Up (T 0) N a b)) = _
      have h3 : (aeval z : MvPolynomial (Fin (r + 1)) ℂ →ₐ[ℂ] ℂ) (Polynomial.aeval (X 0) (Up (T 0) N a b)) =
          Polynomial.aeval ((aeval z : MvPolynomial (Fin (r + 1)) ℂ →ₐ[ℂ] ℂ) (X 0)) (Up (T 0) N a b) :=
        (Polynomial.aeval_algHom_apply _ _ _).symm
      rw [aeval_X] at h3
      exact h3
    have hB : ∀ z, valueAt B z = valueAt P' (fun i => z i.succ) := by
      intro z
      ext a b
      change eval z (rename Fin.succ (P' a b)) = eval _ (P' a b)
      rw [eval_rename]
      rfl
    refine ⟨A * B, ?_, ?_, ?_⟩
    · rw [valueAt_mul, hA, hB]
      have h3 : U (T 0) N ((0 : Fin (r + 1) → ℂ) 0) = 1 := by
        have := U_nat hN 0
        rw [Nat.cast_zero, pow_zero] at this
        exact this
      rw [h3, one_mul]
      exact h0
    · intro z
      rw [valueAt_mul, hA, hB]
      exact (U_unit (hu 0) N _).mul (h1 _)
    · intro i z
      rw [valueAt_mul, valueAt_mul, hA, hA, hB, hB]
      refine Fin.cases ?_ (fun i => ?_) i
      · have e1 : (z + Pi.single 0 1 : Fin (r + 1) → ℂ) 0 = z 0 + 1 := by simp
        have e2 : (fun i : Fin r => (z + Pi.single (0 : Fin (r + 1)) 1 : Fin (r + 1) → ℂ) i.succ) = fun i => z i.succ := by
          funext j
          simp
        rw [e1, e2, U_succ hN, mul_assoc]
      · have e1 : (z + Pi.single i.succ 1 : Fin (r + 1) → ℂ) 0 = z 0 := by simp
        have e2 : (fun j : Fin r => (z + Pi.single i.succ 1 : Fin (r + 1) → ℂ) j.succ) = (fun j => z j.succ) + Pi.single i 1 := by
          funext j
          by_cases hj : j = i
          · subst hj; simp
          · simp [hj]
        rw [e1, e2, h2, ← mul_assoc, (U_comm (hc 0 i.succ) N (z 0)).eq, mul_assoc]

theorem frame_pow {r n : ℕ} {T : Fin r → Matrix (Fin n) (Fin n) ℂ} {P} (h : IsPolynomialFlatFrame T P) (i : Fin r)
    (k : ℕ) : valueAt P (Pi.single i (k : ℂ)) = T i ^ k := by
  induction k with
  | zero => rw [Nat.cast_zero, Pi.single_zero, h.1, pow_zero]
  | succ k ih => rw [Nat.cast_succ, Pi.single_add, h.2.2, ih, pow_succ']

theorem unip_of_poly {n : ℕ} {T : Matrix (Fin n) (Fin n) ℂ} (p : Fin n → Fin n → Polynomial ℂ)
    (h : ∀ (k : ℕ) a b, (p a b).eval (k : ℂ) = (T ^ k) a b) : IsUnipotent T := by
  let N := (Finset.univ.sup fun q : Fin n × Fin n => (p q.1 q.2).natDegree) + 1
  have hdeg : ∀ a b, (p a b).natDegree < N := fun a b =>
    Nat.lt_succ_of_le (Finset.le_sup (f := fun q : Fin n × Fin n => (p q.1 q.2).natDegree) (Finset.mem_univ (a, b)))
  refine ⟨N, ?_⟩
  ext a b
  have h1 := congrFun (Polynomial.fwdDiff_iter_eq_zero_of_degree_lt (hdeg a b)) 0
  rw [fwdDiff_iter_eq_sum_shift] at h1
  have h2 : (T - 1) ^ N = ∑ k ∈ Finset.range (N + 1), ((-1 : ℤ) ^ (N - k) * N.choose k) • T ^ k := by
    rw [sub_eq_add_neg, ((Commute.one_right T).neg_right).add_pow]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [zsmul_eq_mul]
    push_cast
    have : Commute (T ^ k) ((-1) ^ (N - k) * (N.choose k : Matrix (Fin n) (Fin n) ℂ)) :=
      ((Commute.one_right _).neg_right.pow_right _).mul_right (Nat.cast_commute _ _).symm
    rw [mul_assoc]
    exact this.eq
  rw [h2, Matrix.sum_apply, Matrix.zero_apply, ← Pi.zero_apply (M := fun _ : ℂ => ℂ) 0, ← h1]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.smul_apply, zero_add, nsmul_eq_mul, mul_one, h k a b]

theorem unip_of_frame {r n : ℕ} {T : Fin r → Matrix (Fin n) (Fin n) ℂ} {P} (h : IsPolynomialFlatFrame T P)
    (i : Fin r) : IsUnipotent (T i) := by
  classical
  apply unip_of_poly (fun a b => aeval (fun j => if j = i then Polynomial.X else 0) (P a b))
  intro k a b
  rw [← frame_pow h i k]
  change _ = eval _ (P a b)
  have h1 : (Polynomial.aeval (k : ℂ) : Polynomial ℂ →ₐ[ℂ] ℂ)
      (aeval (fun j => if j = i then Polynomial.X else 0) (P a b)) =
      aeval (fun j => (Polynomial.aeval (k : ℂ) : Polynomial ℂ →ₐ[ℂ] ℂ) (if j = i then Polynomial.X else 0)) (P a b) := by
    rw [← AlgHom.comp_apply, comp_aeval]
  have h2 : (fun j => (Polynomial.aeval (k : ℂ) : Polynomial ℂ →ₐ[ℂ] ℂ) (if j = i then Polynomial.X else 0)) =
      Pi.single i (k : ℂ) := by
    funext j
    by_cases hj : j = i
    · subst hj; simp
    · simp [hj]
  rw [h2] at h1
  exact h1

/-! ### Integral matrices -/

noncomputable abbrev toC {n : ℕ} (T : Matrix (Fin n) (Fin n) ℤ) : Matrix (Fin n) (Fin n) ℂ := T.map (Int.castRingHom ℂ)

theorem toC_eq {n : ℕ} (T : Matrix (Fin n) (Fin n) ℤ) : toC T = (Int.castRingHom ℂ).mapMatrix T := rfl

theorem toC_pow {n : ℕ} (T : Matrix (Fin n) (Fin n) ℤ) (k : ℕ) : toC (T ^ k) = toC T ^ k := by
  rw [toC_eq, map_pow]
  rfl

theorem toC_unip {n : ℕ} (T : Matrix (Fin n) (Fin n) ℤ) : IsUnipotent (toC T) ↔ IsUnipotent T := by
  have hinj : Function.Injective ((Int.castRingHom ℂ).mapMatrix : Matrix (Fin n) (Fin n) ℤ →+* _) := by
    intro A B h
    ext a b
    exact Int.cast_injective (α := ℂ) (congrFun (congrFun h a) b)
  unfold IsUnipotent
  have : toC T - 1 = (Int.castRingHom ℂ).mapMatrix (T - 1) := by rw [map_sub, map_one]; rfl
  rw [this]
  exact IsNilpotent.map_iff hinj

theorem root_norm {n : ℕ} {T : Matrix (Fin n) (Fin n) ℤ} (hT : ModerateGrowth T) {l : ℂ} {v : Fin n → ℂ} (hv : v ≠ 0)
    (hl : (toC T).mulVec v = l • v) : ‖l‖ ≤ 1 := by
  obtain ⟨C, d, hC⟩ := hT
  obtain ⟨a, ha⟩ := Function.ne_iff.1 hv
  have hpow : ∀ k : ℕ, (toC T ^ k).mulVec v = l ^ k • v := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, ← Matrix.mulVec_mulVec, hl, Matrix.mulVec_smul, ih, smul_smul, pow_succ']
  let S := ∑ b, ‖v b‖
  have hva : 0 < ‖v a‖ := norm_pos_iff.2 ha
  have hb : ∀ k : ℕ, ‖l‖ ^ k * ‖v a‖ ≤ (C * S) * ((k : ℝ) + 1) ^ d := by
    intro k
    have h1 := congrFun (hpow k) a
    rw [Pi.smul_apply, smul_eq_mul, ← toC_pow] at h1
    rw [← norm_pow, ← norm_mul, ← h1]
    calc ‖(toC (T ^ k)).mulVec v a‖ ≤ ∑ b, ‖toC (T ^ k) a b * v b‖ :=
        norm_sum_le Finset.univ (fun b => toC (T ^ k) a b * v b)
      _ ≤ ∑ b, (C * ((k : ℝ) + 1) ^ d) * ‖v b‖ := by
          apply Finset.sum_le_sum
          intro b _
          rw [norm_mul]
          apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
          have h2 : ‖toC (T ^ k) a b‖ = ((|(T ^ k) a b| : ℤ) : ℝ) := by
            change ‖(((T ^ k) a b : ℤ) : ℂ)‖ = _
            rw [Complex.norm_intCast, Int.cast_abs]
          rw [h2]
          exact_mod_cast hC k a b
      _ = _ := by rw [← Finset.mul_sum]; ring
  by_contra hcon
  push Not at hcon
  have hlim := tendsto_pow_const_div_const_pow_of_one_lt d hcon
  have hlim2 := hlim.comp (Filter.tendsto_add_atTop_nat 1)
  have hlim3 := hlim2.const_mul ((C * S) * ‖l‖)
  rw [mul_zero] at hlim3
  have hle : ‖v a‖ ≤ 0 := by
    apply ge_of_tendsto' hlim3
    intro k
    have hlp : 0 < ‖l‖ ^ (k + 1) := by positivity
    simp only [Function.comp]
    rw [mul_div_assoc', le_div_iff₀ hlp]
    have := hb k
    push_cast
    calc ‖v a‖ * ‖l‖ ^ (k + 1) = (‖l‖ ^ k * ‖v a‖) * ‖l‖ := by ring
      _ ≤ ((C * S) * ((k : ℝ) + 1) ^ d) * ‖l‖ := mul_le_mul_of_nonneg_right this (norm_nonneg _)
      _ = _ := by ring
  linarith

theorem eigen {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} {l : ℂ} (hl : A.charpoly.eval l = 0) :
    ∃ v : Fin n → ℂ, v ≠ 0 ∧ A.mulVec v = l • v := by
  rw [Matrix.eval_charpoly] at hl
  obtain ⟨v, hv, h⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hl
  refine ⟨v, hv, ?_⟩
  rw [Matrix.sub_mulVec, sub_eq_zero] at h
  rw [← h]
  simp [Matrix.scalar_apply]

theorem prod_dvd (q : Polynomial ℂ) (f : ℂ → Polynomial ℂ) (s : Multiset ℂ) :
    (∀ a ∈ s, f a ∣ q) → (s.map f).prod ∣ q ^ Multiset.card s := by
  induction s using Multiset.induction_on with
  | empty => intro _; simp
  | cons a s ih =>
    intro h
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, pow_succ']
    exact mul_dvd_mul (h a (Multiset.mem_cons_self a s)) (ih fun b hb => h b (Multiset.mem_cons_of_mem hb))

theorem quasi_one {n : ℕ} {T : Matrix (Fin n) (Fin n) ℤ} (hT : ModerateGrowth T) (hu : IsUnit T) :
    ∃ m : ℕ, 0 < m ∧ IsUnipotent (T ^ m) := by
  classical
  let p := T.charpoly
  have hp : p.map (Int.castRingHom ℂ) = (toC T).charpoly := (Matrix.charpoly_map T _).symm
  have hmon : (p.map (Int.castRingHom ℂ)).Monic := by rw [hp]; exact Matrix.charpoly_monic _
  have hle : ∀ a ∈ (p.map (Int.castRingHom ℂ)).roots, ‖a‖ ≤ 1 := by
    intro a ha
    have h1 := (Polynomial.mem_roots'.1 ha).2
    rw [hp] at h1
    obtain ⟨v, hv, h⟩ := eigen h1
    exact root_norm hT hv h
  have hne : ∀ a ∈ (p.map (Int.castRingHom ℂ)).roots, a ≠ 0 := by
    rintro a ha rfl
    have h1 := (Polynomial.mem_roots'.1 ha).2
    rw [hp] at h1
    obtain ⟨v, hv, h⟩ := eigen h1
    rw [zero_smul] at h
    have h2 : IsUnit (toC T) := hu.map (Int.castRingHom ℂ).mapMatrix
    obtain ⟨S, hS⟩ := h2.exists_left_inv
    apply hv
    calc v = (S * toC T).mulVec v := by rw [hS, Matrix.one_mulVec]
      _ = 0 := by rw [← Matrix.mulVec_mulVec, h, Matrix.mulVec_zero]
  have hmah : (p.map (Int.castRingHom ℂ)).mahlerMeasure = 1 := by
    rw [Polynomial.mahlerMeasure_eq_leadingCoeff_mul_prod_roots, hmon.leadingCoeff, norm_one, one_mul]
    apply Multiset.prod_eq_one
    intro x hx
    obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 hx
    exact max_eq_left (hle a ha)
  have hroot : ∀ a ∈ (p.map (Int.castRingHom ℂ)).roots, ∃ m : ℕ, 0 < m ∧ a ^ m = 1 := fun a ha =>
    Polynomial.pow_eq_one_of_mahlerMeasure_eq_one hmah (hne a ha) ha
  choose! e he1 he2 using hroot
  let F := (p.map (Int.castRingHom ℂ)).roots.toFinset
  let m := ∏ a ∈ F, e a
  have hm : 0 < m := Finset.prod_pos fun a ha => he1 a (Multiset.mem_toFinset.1 ha)
  refine ⟨m, hm, ?_⟩
  rw [← toC_unip, toC_pow]
  have hdvd : p.map (Int.castRingHom ℂ) ∣
      (Polynomial.X ^ m - 1) ^ Multiset.card (p.map (Int.castRingHom ℂ)).roots := by
    conv_lhs => rw [(IsAlgClosed.splits (p.map (Int.castRingHom ℂ))).eq_prod_roots_of_monic hmon]
    apply prod_dvd
    intro a ha
    rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_one, sub_eq_zero]
    obtain ⟨c, hc⟩ : e a ∣ m := Finset.dvd_prod_of_mem e (Multiset.mem_toFinset.2 ha)
    rw [hc, pow_mul, he2 a ha, one_pow]
  obtain ⟨q, hq⟩ := hdvd
  refine ⟨Multiset.card (p.map (Int.castRingHom ℂ)).roots, ?_⟩
  have h4 := congrArg (Polynomial.aeval (toC T)) hq
  rw [map_mul, hp, Matrix.aeval_self_charpoly, zero_mul, map_pow, map_sub, map_pow, Polynomial.aeval_X, map_one] at h4
  rw [← hp] at h4
  exact h4

theorem poly_bound (p : Polynomial ℂ) : ∃ C d : ℕ, ∀ k : ℕ, ‖p.eval (k : ℂ)‖ ≤ (C : ℝ) * ((k : ℝ) + 1) ^ d := by
  obtain ⟨C, hC⟩ := exists_nat_ge (∑ j ∈ Finset.range (p.natDegree + 1), ‖p.coeff j‖)
  refine ⟨C, p.natDegree, fun k => ?_⟩
  rw [Polynomial.eval_eq_sum_range]
  calc _ ≤ ∑ j ∈ Finset.range (p.natDegree + 1), ‖p.coeff j * (k : ℂ) ^ j‖ := norm_sum_le _ _
    _ ≤ ∑ j ∈ Finset.range (p.natDegree + 1), ‖p.coeff j‖ * ((k : ℝ) + 1) ^ p.natDegree := by
        apply Finset.sum_le_sum
        intro j hj
        rw [norm_mul, norm_pow, Complex.norm_natCast]
        apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
        have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
        calc (k : ℝ) ^ j ≤ ((k : ℝ) + 1) ^ j := pow_le_pow_left₀ hk (by linarith) j
          _ ≤ _ := pow_le_pow_right₀ (by linarith) (by rw [Finset.mem_range] at hj; omega)
    _ = (∑ j ∈ Finset.range (p.natDegree + 1), ‖p.coeff j‖) * ((k : ℝ) + 1) ^ p.natDegree := by rw [Finset.sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hC (by positivity)

theorem growth_of_quasi {n : ℕ} {T : Matrix (Fin n) (Fin n) ℤ} {m : ℕ} (hm : 0 < m) (hu : IsUnipotent (T ^ m)) :
    ModerateGrowth T := by
  classical
  rw [← toC_unip] at hu
  obtain ⟨N, hN⟩ := hu
  choose C d hCd using fun q : Fin n × Fin n => poly_bound (Up (toC (T ^ m)) N q.1 q.2)
  let C1 := ∑ q, C q
  let d1 := ∑ q, d q
  let S : ℕ := ∑ s ∈ Finset.range m, ∑ a, ∑ b, ((T ^ s) a b).natAbs
  have hb1 : ∀ (q : ℕ) (a b : Fin n), ((|((T ^ m) ^ q) a b| : ℤ) : ℝ) ≤ C1 * ((q : ℝ) + 1) ^ d1 := by
    intro q a b
    have h1 : ((|((T ^ m) ^ q) a b| : ℤ) : ℝ) = ‖(Up (toC (T ^ m)) N a b).eval (q : ℂ)‖ := by
      rw [Up_eval, U_nat hN, ← toC_pow]
      change _ = ‖((((T ^ m) ^ q) a b : ℤ) : ℂ)‖
      rw [Complex.norm_intCast, Int.cast_abs]
    rw [h1]
    refine (hCd (a, b) q).trans ?_
    have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg q
    have h2 : C (a, b) ≤ C1 := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ (a, b))
    have h3 : d (a, b) ≤ d1 := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ (a, b))
    apply mul_le_mul (by exact_mod_cast h2) (pow_le_pow_right₀ (by linarith) h3) (by positivity) (by positivity)
  have hb2 : ∀ s < m, ∀ a b, |(T ^ s) a b| ≤ (S : ℤ) := by
    intro s hs a b
    rw [Int.abs_eq_natAbs]
    have h1 : ((T ^ s) a b).natAbs ≤ S :=
      calc _ ≤ ∑ b, ((T ^ s) a b).natAbs :=
            Finset.single_le_sum (f := fun b => ((T ^ s) a b).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ b)
        _ ≤ ∑ a, ∑ b, ((T ^ s) a b).natAbs :=
            Finset.single_le_sum (f := fun a => ∑ b, ((T ^ s) a b).natAbs) (fun _ _ => Nat.zero_le _)
              (Finset.mem_univ a)
        _ ≤ S := Finset.single_le_sum (f := fun s => ∑ a, ∑ b, ((T ^ s) a b).natAbs) (fun _ _ => Nat.zero_le _)
              (Finset.mem_range.2 hs)
    exact_mod_cast h1
  refine ⟨n * (S * C1), d1, fun k a b => ?_⟩
  have hk : T ^ k = T ^ (k % m) * (T ^ m) ^ (k / m) := by
    rw [← pow_mul, ← pow_add, Nat.mod_add_div]
  have hb1' : ∀ a b, |((T ^ m) ^ (k / m)) a b| ≤ (C1 : ℤ) * ((k : ℤ) + 1) ^ d1 := by
    intro a b
    have h1 : ((|((T ^ m) ^ (k / m)) a b| : ℤ) : ℝ) ≤ C1 * ((k : ℝ) + 1) ^ d1 := by
      refine (hb1 (k / m) a b).trans ?_
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      apply pow_le_pow_left₀ (by positivity)
      have : ((k / m : ℕ) : ℝ) ≤ k := by exact_mod_cast Nat.div_le_self k m
      linarith
    exact_mod_cast h1
  rw [hk, Matrix.mul_apply]
  calc _ ≤ ∑ c, |(T ^ (k % m)) a c * ((T ^ m) ^ (k / m)) c b| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _c : Fin n, (S : ℤ) * ((C1 : ℤ) * ((k : ℤ) + 1) ^ d1) := by
        apply Finset.sum_le_sum
        intro c _
        rw [abs_mul]
        exact mul_le_mul (hb2 _ (Nat.mod_lt _ hm) a c) (hb1' c b) (abs_nonneg _) (Nat.cast_nonneg _)
    _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring

theorem quasi_iff {r n : ℕ} (T : Fin r → Matrix (Fin n) (Fin n) ℤ) (hu : ∀ i, IsUnit (T i)) :
    (∀ i, ModerateGrowth (T i)) ↔ ∃ m : ℕ, 0 < m ∧ ∀ i, IsUnipotent (T i ^ m) := by
  constructor
  · intro h
    choose e he1 he2 using fun i => quasi_one (h i) (hu i)
    refine ⟨∏ i, e i, Finset.prod_pos fun i _ => he1 i, fun i => ?_⟩
    obtain ⟨c, hc⟩ : e i ∣ ∏ i, e i := Finset.dvd_prod_of_mem e (Finset.mem_univ i)
    rw [hc, pow_mul]
    exact unip_pow (he2 i) c
  · rintro ⟨m, hm, h⟩ i
    exact growth_of_quasi hm (h i)

end Aux271908

open Aux271908 in
theorem OMA.solution : type_of% @OMA.S_mo_271908.main := by
  refine ⟨fun r n T hc => ⟨fun h => frame_exists n r T hc h, fun ⟨P, h⟩ i => unip_of_frame h i⟩, ?_⟩
  intro r n T hc hu
  refine ⟨quasi_iff T hu, (quasi_iff T hu).trans ?_⟩
  constructor
  · rintro ⟨m, hm, h⟩
    refine ⟨m, hm, frame_exists n r _ ?_ ?_⟩
    · intro i j
      exact ((hc i j).map (Int.castRingHom ℂ).mapMatrix).pow_pow m m
    · intro i
      have := (toC_unip (T i ^ m)).2 (h i)
      rwa [toC_pow] at this
  · rintro ⟨m, hm, P, h⟩
    refine ⟨m, hm, fun i => ?_⟩
    have := unip_of_frame h i
    rw [← toC_unip, toC_pow]
    exact this
