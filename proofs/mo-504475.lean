import OMAStatements.S_mo_504475

namespace OMA.S_mo_504475

open Polynomial

lemma pow_formula {R : Type} [CommRing R] [Algebra ℚ R] (B : Module.Basis ℕ ℚ R) (c : ℕ → ℕ → ℤ)
    (h : IsCellular B c) (m : ℤ) (k : ℕ) : ((m : ℚ) • B 1) ^ k =
        ((m ^ k * ∏ i ∈ Finset.Ico 1 k, c 1 i : ℤ) : ℚ) • B k := by
  induction k with
  | zero => simp [h.1]
  | succ k ih =>
    rw [pow_succ', ih, smul_mul_smul_comm, h.2 1 k, smul_smul, add_comm 1 k]
    congr 1
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · have h10 : ((c 1 0 : ℤ) : ℚ) = 1 := by
        have h1 := h.2 1 0
        rw [h.1, mul_one, add_zero] at h1
        have h2 := congrArg (fun y => B.repr y 1) h1
        simpa using h2.symm
      simp [h10]
    · rw [Finset.prod_Ico_succ_top hk]
      push_cast
      ring

lemma bij_iff {R : Type} [CommRing R] [Algebra ℚ R] (B : Module.Basis ℕ ℚ R) (a : ℕ → ℚ) (x : R)
    (hx : ∀ k, x ^ k = a k • B k) :
    Function.Bijective (aeval x : ℚ[X] →ₐ[ℚ] R) ↔ ∀ k, a k ≠ 0 := by
  have hco : ∀ (p : ℚ[X]) k, B.repr (aeval x p) k = p.coeff k * a k := by
    intro p k
    rw [aeval_eq_sum_range' (n := max p.natDegree k + 1) (by omega)]
    simp only [hx, map_sum, smul_smul, map_smul, Module.Basis.repr_self, Finsupp.coe_finset_sum,
      Finset.sum_apply, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul]
    rw [Finset.sum_eq_single k]
    · simp
    · intro b _ hb; simp [hb]
    · intro hk; exact absurd (Finset.mem_range.2 (by omega)) hk
  constructor
  · intro hb k hk
    obtain ⟨p, hp⟩ := hb.2 (B k)
    have := hco p k
    rw [hp, hk] at this
    simp at this
  · intro ha
    constructor
    · rw [injective_iff_map_eq_zero]
      intro p hp
      ext k
      have := hco p k
      rw [hp] at this
      simp only [map_zero, Finsupp.coe_zero, Pi.zero_apply] at this
      simpa [ha k] using this.symm
    · have : (⊤ : Submodule ℚ R) ≤ LinearMap.range (aeval x : ℚ[X] →ₐ[ℚ] R).toLinearMap := by
        rw [← B.span_eq, Submodule.span_le]
        rintro _ ⟨k, rfl⟩
        refine ⟨C (a k)⁻¹ * X ^ k, ?_⟩
        simp only [AlgHom.toLinearMap_apply, map_mul, aeval_C, map_pow, aeval_X, hx]
        rw [← Algebra.smul_def, smul_smul, inv_mul_cancel₀ (ha k), one_smul]
      intro y
      obtain ⟨p, hp⟩ := this (Submodule.mem_top (x := y))
      exact ⟨p, hp⟩

lemma even_two_pow (k a : ℕ) (h0 : 0 < a) (h1 : a < 2 ^ k) : (2 ^ k).choose a % 2 = 0 :=
  Nat.mod_eq_zero_of_dvd (Nat.prime_two.dvd_choose_pow (by omega) (by omega))

lemma odd_choose (k : ℕ) : ∀ a, a < 2 ^ k → (2 ^ k - 1).choose a % 2 = 1 := by
  intro a
  induction a with
  | zero => intro _; simp
  | succ a ih =>
    intro h
    have e := even_two_pow k (a + 1) (by omega) h
    have hp : (2 ^ k - 1) + 1 = 2 ^ k := by omega
    have e' := Nat.choose_succ_succ (2 ^ k - 1) a
    simp only [Nat.succ_eq_add_one] at e'
    rw [hp] at e'
    have := ih (by omega)
    omega

end OMA.S_mo_504475

open OMA.S_mo_504475 Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_504475.main := by
  refine ⟨?_, ⟨?_, ?_⟩, ?_⟩
  · intro R _ _ B c h m
    refine ⟨pow_formula B c h m, ?_⟩
    rw [bij_iff B _ _ (pow_formula B c h m)]
    constructor
    · intro ha
      refine ⟨fun hm => ha 1 (by simp [hm]), fun k hk hc => ha (k + 1) ?_⟩
      rw [Finset.prod_Ico_succ_top hk, hc]
      simp
    · rintro ⟨hm, hc⟩ k
      rw [Int.cast_ne_zero]
      refine mul_ne_zero (pow_ne_zero _ hm) (Finset.prod_ne_zero_iff.2 fun i hi => ?_)
      exact hc i (Finset.mem_Ico.1 hi).1
  · have hB : ∀ k, basisMonomials ℚ k = (X : ℚ[X]) ^ k := by
      intro k; simp [X_pow_eq_monomial]
    refine ⟨basisMonomials ℚ, ⟨by rw [hB]; simp, fun i j => ?_⟩, fun m k => ?_⟩
    · simp only [hB]; simp [pow_add]
    · simp only [hB]; rw [_root_.smul_pow, pow_one]
  · have hf : ∀ k : ℕ, IsUnit ((k.factorial : ℚ)⁻¹) := fun k =>
      isUnit_iff_ne_zero.2 (inv_ne_zero (by exact_mod_cast k.factorial_ne_zero))
    have hB : ∀ k, (basisMonomials ℚ).isUnitSMul hf k = (k.factorial : ℚ)⁻¹ • (X : ℚ[X]) ^ k := by
      intro k
      rw [Module.Basis.isUnitSMul_apply]
      simp [X_pow_eq_monomial]
    refine ⟨(basisMonomials ℚ).isUnitSMul hf, ⟨by rw [hB]; simp, fun i j => ?_⟩, fun m k => ?_⟩
    · simp only [hB]
      rw [smul_mul_smul_comm, ← pow_add, smul_smul]
      congr 1
      have h := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right i j)
      rw [Nat.add_sub_cancel_left] at h
      have h' : (((i + j).choose i : ℕ) : ℚ) * i.factorial * j.factorial = (i + j).factorial := by
        exact_mod_cast h
      have a1 : (i.factorial : ℚ) ≠ 0 := by exact_mod_cast i.factorial_ne_zero
      have a2 : (j.factorial : ℚ) ≠ 0 := by exact_mod_cast j.factorial_ne_zero
      have a3 : ((i + j).factorial : ℚ) ≠ 0 := by exact_mod_cast (i + j).factorial_ne_zero
      rw [Int.cast_natCast]
      field_simp
      linarith
    · simp only [hB]
      have a1 : (k.factorial : ℚ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
      rw [smul_smul, smul_smul, mul_assoc, mul_inv_cancel₀ a1, mul_one, _root_.smul_pow]
      simp
  · intro M _ _ H Sq N hdeg h0 hA hH hN hpow x hx
    let k := Nat.log 2 N
    have k1 : 2 ^ k ≤ N := Nat.pow_log_le_self 2 (by omega)
    have k2 : N < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by norm_num) N
    have hne : N ≠ 2 ^ k := fun h => hpow ⟨k, h⟩
    have kp : 0 < 2 ^ k := by positivity
    rw [pow_succ] at k2
    have ad := hA (N - 2 ^ k) (2 ^ k) (by omega) (by omega) x
    have zero_of : ∀ i, 0 < i → i < N → Sq i x = 0 := by
      intro i hi hi'
      have := hdeg i N x hx
      rw [hH (N + i) (by
        intro hd
        have := (Nat.dvd_add_right (dvd_refl N)).1 hd
        exact absurd (Nat.le_of_dvd hi this) (by omega))] at this
      exact (Submodule.mem_bot _).1 this
    rw [zero_of (2 ^ k) kp (by omega), map_zero, Finset.sum_range_succ'] at ad
    rw [Finset.sum_eq_zero (fun j hj => by
      rw [Finset.mem_range] at hj
      rw [zero_of (j + 1) (by omega) (by omega), map_zero, smul_zero])] at ad
    have ho := odd_choose k (N - 2 ^ k) (by omega)
    have hc : (((2 ^ k - 1).choose (N - 2 ^ k) : ℕ) : ZMod 2) = 1 := by
      rw [← ZMod.natCast_mod, ho]; rfl
    simp only [Nat.sub_zero, mul_zero, zero_add, h0, hc, one_smul] at ad
    rw [show N - 2 ^ k + 2 ^ k = N by omega] at ad
    exact ad.symm
