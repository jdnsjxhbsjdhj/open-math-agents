import OMAStatements.S_mo_442479

open Polynomial
open OMA.S_mo_442479

theorem aux_four {A : Type} [Ring A] (a : A) : 4 * a = a + a + (a + a) := by
  rw [← two_mul, ← two_mul, ← mul_assoc]; norm_num

theorem aux_two' {A : Type} [Ring A] (a : A) : 2 * a = a + a := two_mul a

theorem aux_c2 {k : Type} [Field k] : (C (2 : k) : k[X]) = 2 := map_ofNat C 2

theorem aux_charts {k A : Type} [Field k] [Ring A] [Algebra k A] (n : k) (x d : A)
    (h : d * x - x * d = 1) :
    Sl2WithCasimir (eZ n x d) (fZ d) (hZ n x d) (n ^ 2 - 2 * n) ∧
      Sl2WithCasimir (eW d) (fW n x d) (hW n x d) (n ^ 2 - 2 * n) := by
  have h1 : d * x = x * d + 1 := by rw [← h]; abel
  have h2 : ∀ a, d * (x * a) = x * (d * a) + a := by
    intro a; rw [← mul_assoc, h1, add_mul, one_mul, mul_assoc]
  have t2 : ∀ a : A, 2 * a = a + a := aux_two'
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩ <;>
  · try rw [aux_four]
    simp only [eZ, fZ, hZ, eW, fW, hW, Algebra.algebraMap_eq_smul_one, t2,
      mul_add, add_mul, mul_assoc, h1, h2, neg_mul, mul_neg, smul_mul_assoc, mul_smul_comm,
      one_mul, mul_one, smul_add, neg_add, neg_neg, smul_neg]
    module

theorem aux_glue {k A : Type} [Field k] [Ring A] [Algebra k A] (n : k) (z w d : A)
    (hzw : z * w = 1) (hwz : w * z = 1) (h : d * z - z * d = 1) :
    (-(z * z * d)) * w - w * (-(z * z * d)) = 1 ∧
    (d - algebraMap k A n * w) * z - z * (d - algebraMap k A n * w) = 1 ∧
      eW (-(z * z * d)) = eZ n z (d - algebraMap k A n * w) ∧
      fW n w (-(z * z * d)) = fZ (d - algebraMap k A n * w) ∧
      hW n w (-(z * z * d)) = hZ n z (d - algebraMap k A n * w) := by
  have h1 : d * z = z * d + 1 := by rw [← h]; abel
  have a1 : ∀ a, z * (w * a) = a := fun a => by rw [← mul_assoc, hzw, one_mul]
  have a2 : ∀ a, w * (z * a) = a := fun a => by rw [← mul_assoc, hwz, one_mul]
  have h3 : d * w = w * d - w * w := by
    have e : w * (d * z) * w = w * (z * d + 1) * w := by rw [h1]
    simp only [mul_add, add_mul, mul_assoc, hzw, a2, mul_one, one_mul] at e
    rw [e]; abel
  have t2 : ∀ a : A, 2 * a = a + a := aux_two'
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
  · simp only [eZ, fZ, hZ, eW, fW, hW, Algebra.algebraMap_eq_smul_one, t2,
      mul_add, add_mul, mul_sub, sub_mul, mul_assoc, h1, h3, a1, a2, hzw, hwz, neg_mul, mul_neg,
      smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_add, neg_add, neg_neg, smul_neg]
    module

theorem aux_zpow {A : Type} [Ring A] (z : Aˣ) (d : A) (h : d * z - z * d = 1) (m : ℤ) :
    d * ((z ^ m : Aˣ) : A) = ((z ^ m : Aˣ) : A) * d
      + (m : A) * (((z⁻¹ : Aˣ) : A) * ((z ^ m : Aˣ) : A)) := by
  have h1 : d * z = z * d + 1 := by rw [← h]; abel
  have h3 : d * ((z⁻¹ : Aˣ) : A) = ((z⁻¹ : Aˣ) : A) * d
      - ((z⁻¹ : Aˣ) : A) * ((z⁻¹ : Aˣ) : A) := by
    have e : ((z⁻¹ : Aˣ) : A) * (d * z) * ((z⁻¹ : Aˣ) : A)
        = ((z⁻¹ : Aˣ) : A) * (z * d + 1) * ((z⁻¹ : Aˣ) : A) := by rw [h1]
    simp only [mul_add, add_mul, mul_assoc, Units.mul_inv, Units.inv_mul_cancel_left, mul_one,
      one_mul] at e
    rw [e]; abel
  have hc : ∀ j : ℤ, ((z⁻¹ : Aˣ) : A) * ((z ^ j : Aˣ) : A)
      = ((z ^ j : Aˣ) : A) * ((z⁻¹ : Aˣ) : A) := by
    intro j
    rw [← Units.val_mul, ← Units.val_mul]
    congr 1
    exact ((Commute.refl z).inv_left.zpow_right j).eq
  induction m using Int.induction_on with
  | zero => simp
  | succ i ih =>
    have e : ((z ^ ((i : ℤ) + 1) : Aˣ) : A) = ((z ^ (i : ℤ) : Aˣ) : A) * z := by
      rw [zpow_add_one, Units.val_mul]
    rw [e, ← mul_assoc, ih, ← mul_assoc ((z⁻¹ : Aˣ) : A), hc]
    simp only [add_mul, mul_assoc, h1, mul_add, Units.inv_mul, mul_one, Int.cast_add,
      Int.cast_one, one_mul]
    abel
  | pred i ih =>
    have e : ((z ^ (-(i : ℤ) - 1) : Aˣ) : A)
        = ((z ^ (-(i : ℤ)) : Aˣ) : A) * ((z⁻¹ : Aˣ) : A) := by
      rw [zpow_sub_one, Units.val_mul]
    rw [e, ← mul_assoc, ih, ← mul_assoc ((z⁻¹ : Aˣ) : A), hc]
    simp only [add_mul, sub_mul, mul_assoc, h3, mul_sub, Int.cast_sub, Int.cast_one, one_mul]
    abel

theorem aux_open {k : Type} [Field k] (n : k) (j : ℕ) :
    hW n (mulX k) (der k) (X ^ j) = (-n - 2 * j) • X ^ j ∧
        eW (der k) (X ^ j) = (-(j : k)) • X ^ (j - 1) ∧
        fW n (mulX k) (der k) (X ^ j) = (n + j) • X ^ (j + 1) := by
  refine ⟨?_, ?_, ?_⟩ <;> rcases j with _ | j <;>
  · simp only [hW, eW, fW, two_mul, mulX, der, LinearMap.neg_apply, LinearMap.add_apply,
      Module.End.mul_apply, LinearMap.mulLeft_apply, Module.algebraMap_end_apply,
      derivative_X_pow, smul_eq_C_mul, pow_zero, derivative_one, map_neg, map_sub, map_add,
      map_mul, Nat.add_sub_cancel, Nat.cast_zero, map_zero]
    try simp only [aux_c2]
    ring

theorem aux_closed {k : Type} [Field k] (n : k) (j : ℕ) :
    hZ n (-der k) (mulX k) (X ^ j) = (n - 2 - 2 * j) • X ^ j ∧
        eZ n (-der k) (mulX k) (X ^ j) = ((j : k) * (j + 1 - n)) • X ^ (j - 1) ∧
        ((fZ (mulX k)) ^ j) (1 : k[X]) = ((-1 : k) ^ j) • X ^ j := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [hZ, two_mul, mulX, der, LinearMap.neg_apply, LinearMap.add_apply,
      Module.End.mul_apply, LinearMap.mulLeft_apply, Module.algebraMap_end_apply,
      ← pow_succ', derivative_X_pow, smul_eq_C_mul, map_sub, map_add, map_mul,
      Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, map_one]
    try simp only [aux_c2]
    ring
  · rcases j with _ | j
    · simp [eZ, mulX, der]
    · simp only [eZ, mulX, der, LinearMap.neg_apply, LinearMap.add_apply, map_neg, neg_neg,
        Module.End.mul_apply, LinearMap.mulLeft_apply, Module.algebraMap_end_apply,
        ← pow_succ', derivative_X_pow, smul_eq_C_mul, map_sub, map_add, map_mul,
        derivative_mul, derivative_add, derivative_C, derivative_one, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, map_one]
      ring
  · induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ', Module.End.mul_apply, ih]
      simp only [fZ, mulX, LinearMap.neg_apply, LinearMap.mulLeft_apply, smul_eq_C_mul, map_pow,
        map_neg, map_one]
      ring

theorem aux_socle {k : Type} [Field k] [CharZero k] (V : Submodule k k[X])
    (hV : ∀ p ∈ V, eW (der k) p ∈ V) : ∀ (N : ℕ) (p : k[X]), p.natDegree ≤ N → p ∈ V → p ≠ 0 →
      (1 : k[X]) ∈ V := by
  have hconst : ∀ p : k[X], p.natDegree = 0 → p ∈ V → p ≠ 0 → (1 : k[X]) ∈ V := by
    intro p hd hp h0
    rw [eq_C_of_natDegree_eq_zero hd] at hp h0
    have ha : p.coeff 0 ≠ 0 := fun h => h0 (by rw [h, map_zero])
    have := V.smul_mem (p.coeff 0)⁻¹ hp
    rwa [smul_eq_C_mul, ← C_mul, inv_mul_cancel₀ ha, C_1] at this
  intro N
  induction N with
  | zero => intro p hd; exact hconst p (Nat.le_zero.1 hd)
  | succ N ih =>
    intro p hd hp h0
    by_cases hz : p.natDegree = 0
    · exact hconst p hz hp h0
    · have h1 : derivative p ∈ V := by
        have := V.neg_mem (hV p hp)
        simpa [eW, der] using this
      refine ih (derivative p) ?_ h1 ?_
      · have := natDegree_derivative_lt hz; omega
      · intro h; exact hz (derivative_eq_zero.1 h)

theorem aux_fpow {k : Type} [Field k] (n : k) (j : ℕ) :
    ((fW n (mulX k) (der k)) ^ j) (1 : k[X])
      = (∏ i ∈ Finset.range j, (n + (i : k))) • X ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', Module.End.mul_apply, ih, map_smul, (aux_open n j).2.2, smul_smul,
      Finset.prod_range_succ]

theorem OMA.solution : type_of% @OMA.S_mo_442479.main := by
  intro k _ _ n
  refine ⟨fun A _ _ x d h => aux_charts n x d h, ?_, ⟨aux_open n, ?_, ?_⟩, ?_, aux_closed n⟩
  · intro A _ _ z d h
    obtain ⟨h1, h2, h3, h4, h5⟩ := aux_glue n (z : A) ((z⁻¹ : Aˣ) : A) d (by simp) (by simp) h
    refine ⟨h1, h2, h3, h4, h5, ?_⟩
    intro m hm
    show (d - algebraMap k A n * ((z⁻¹ : Aˣ) : A)) * _ = _
    rw [sub_mul, aux_zpow z d h m, hm, map_intCast, mul_assoc]
    abel
  · intro V hV he
    obtain ⟨p, hp, h0⟩ := V.ne_bot_iff.1 hV
    exact aux_socle V he _ p le_rfl hp h0
  · constructor
    · intro h m hm
      apply h (m + 1)
      rw [aux_fpow, Finset.prod_range_succ, hm]
      simp
    · intro h j
      rw [aux_fpow]
      refine smul_ne_zero ?_ (pow_ne_zero _ X_ne_zero)
      rw [Finset.prod_ne_zero_iff]
      intro i _ hi
      exact h i (eq_neg_of_add_eq_zero_left hi)
  · apply LinearMap.ext
    intro p
    simp only [mulX, der, LinearMap.sub_apply, Module.End.mul_apply, LinearMap.neg_apply,
      LinearMap.mulLeft_apply, derivative_mul, derivative_X, Module.End.one_apply]
    ring
