import OMAStatements.S_mo_426217

open Polynomial TensorProduct
open OMA.S_mo_426217

section span
variable {k A : Type} [Field k] [Ring A] [Algebra k A]

/-- Ordered monomials. -/
def aux_mono (e f : A) (u : Aˣ) (i : ℕ × ℤ × ℕ) : A :=
  f ^ i.1 * ((u ^ i.2.1 : Aˣ) : A) * e ^ i.2.2

theorem aux_kf' {q : k} (hq : q ≠ 0) {e f κ κ' : A} (h : Rels q e f κ κ') :
    κ' * f = q ^ 2 • (f * κ') ∧ e * κ' = q ^ 2 • (κ' * e) := by
  obtain ⟨h1, h2, h3, h4, -⟩ := h
  have hq2 : q ^ 2 * q⁻¹ ^ 2 = 1 := by field_simp
  constructor
  · have e1 : κ' * (κ * f) * κ' = κ' * (q⁻¹ ^ 2 • (f * κ)) * κ' := by rw [h4]
    have e2 : f * κ' = q⁻¹ ^ 2 • (κ' * f) := by
      calc f * κ' = κ' * (κ * f) * κ' := by rw [← mul_assoc κ', h2, one_mul]
        _ = _ := by rw [e1, mul_smul_comm, smul_mul_assoc, ← mul_assoc κ', mul_assoc, h1, mul_one]
    rw [e2, smul_smul, hq2, one_smul]
  · calc e * κ' = κ' * (κ * e) * κ' := by rw [← mul_assoc κ', h2, one_mul]
      _ = _ := by rw [h3, mul_smul_comm, smul_mul_assoc, ← mul_assoc κ', mul_assoc, h1, mul_one]

theorem aux_pow_comm (c : k) (a f : A) (h : a * f = c • (f * a)) (n : ℕ) :
    a * f ^ n = c ^ n • (f ^ n * a) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ← mul_assoc, ih, smul_mul_assoc, mul_assoc, h, mul_smul_comm, smul_smul,
      ← mul_assoc, ← pow_succ]

theorem aux_e_zpow (c d : k) (e : A) (u : Aˣ) (h : e * u = c • (u * e))
    (h' : e * ((u⁻¹ : Aˣ) : A) = d • (((u⁻¹ : Aˣ) : A) * e)) (b : ℤ) :
    ∃ s : k, e * ((u ^ b : Aˣ) : A) = s • (((u ^ b : Aˣ) : A) * e) := by
  induction b using Int.induction_on with
  | zero => exact ⟨1, by simp⟩
  | succ i ih =>
    obtain ⟨s, hs⟩ := ih
    refine ⟨s * c, ?_⟩
    rw [zpow_add_one, Units.val_mul, ← mul_assoc, hs, smul_mul_assoc, mul_assoc, h,
      mul_smul_comm, smul_smul, mul_assoc]
  | pred i ih =>
    obtain ⟨s, hs⟩ := ih
    refine ⟨s * d, ?_⟩
    rw [zpow_sub_one, Units.val_mul, ← mul_assoc, hs, smul_mul_assoc, mul_assoc, h',
      mul_smul_comm, smul_smul, mul_assoc]

theorem aux_span {q : k} (hq : q ≠ 0) {e f : A} {u : Aˣ}
    (h : Rels q e f (u : A) ((u⁻¹ : Aˣ) : A)) (x : A)
    (hx : x ∈ Algebra.adjoin k {e, f, (u : A), ((u⁻¹ : Aˣ) : A)}) :
    x ∈ Submodule.span k (Set.range (aux_mono e f u)) := by
  set W := Submodule.span k (Set.range (aux_mono e f u)) with hW
  obtain ⟨g1, g2⟩ := aux_kf' hq h
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have mem : ∀ (a : ℕ) (b : ℤ) (c : ℕ), f ^ a * ((u ^ b : Aˣ) : A) * e ^ c ∈ W := fun a b c =>
    Submodule.subset_span ⟨(a, b, c), rfl⟩
  have red : ∀ y : A, (∀ (a : ℕ) (b : ℤ) (c : ℕ), y * (f ^ a * ((u ^ b : Aˣ) : A) * e ^ c) ∈ W) →
      ∀ w ∈ W, y * w ∈ W := by
    intro y hy w hw
    induction hw using Submodule.span_induction with
    | mem w hw => obtain ⟨⟨a, b, c⟩, rfl⟩ := hw; exact hy a b c
    | zero => simp
    | add _ _ _ _ i1 i2 => rw [mul_add]; exact W.add_mem i1 i2
    | smul s _ _ i1 => rw [mul_smul_comm]; exact W.smul_mem s i1
  have cf : ∀ w ∈ W, f * w ∈ W := red f fun a b c => by
    rw [← mul_assoc, ← mul_assoc, ← pow_succ']; exact mem _ _ _
  have ck : ∀ w ∈ W, (u : A) * w ∈ W := red _ fun a b c => by
    rw [← mul_assoc, ← mul_assoc, aux_pow_comm _ _ _ h4, smul_mul_assoc, smul_mul_assoc,
      mul_assoc (f ^ a), ← Units.val_mul, ← zpow_one_add]
    exact W.smul_mem _ (mem _ _ _)
  have ck' : ∀ w ∈ W, ((u⁻¹ : Aˣ) : A) * w ∈ W := red _ fun a b c => by
    rw [← mul_assoc, ← mul_assoc, aux_pow_comm _ _ _ g1, smul_mul_assoc, smul_mul_assoc,
      mul_assoc (f ^ a), ← Units.val_mul, ← zpow_neg_one, ← zpow_add]
    exact W.smul_mem _ (mem _ _ _)
  have h3' : e * u = q⁻¹ ^ 2 • ((u : A) * e) := by
    rw [h3, smul_smul]
    have : q⁻¹ ^ 2 * q ^ 2 = 1 := by field_simp
    rw [this, one_smul]
  have ce : ∀ w ∈ W, e * w ∈ W := red e fun a b c => by
    induction a with
    | zero =>
      obtain ⟨s, hs⟩ := aux_e_zpow _ _ e u h3' g2 b
      rw [pow_zero, one_mul, ← mul_assoc, hs, smul_mul_assoc, mul_assoc, ← pow_succ']
      have := mem 0 b (c + 1)
      rw [pow_zero, one_mul] at this
      exact W.smul_mem _ this
    | succ a ih =>
      have e1 : e * f = f * e + (q - q⁻¹)⁻¹ • ((u : A) - ((u⁻¹ : Aˣ) : A)) := by
        rw [← h5]; abel
      have e2 : e * (f ^ (a + 1) * ((u ^ b : Aˣ) : A) * e ^ c)
          = f * (e * (f ^ a * ((u ^ b : Aˣ) : A) * e ^ c)) + (q - q⁻¹)⁻¹ •
            ((u : A) * (f ^ a * ((u ^ b : Aˣ) : A) * e ^ c)
              - ((u⁻¹ : Aˣ) : A) * (f ^ a * ((u ^ b : Aˣ) : A) * e ^ c)) := by
        rw [← sub_mul, ← smul_mul_assoc, ← mul_assoc f e, ← add_mul, ← e1, pow_succ']
        simp only [mul_assoc]
      rw [e2]
      exact W.add_mem (cf _ ih) (W.smul_mem _ (W.sub_mem (ck _ (mem _ _ _)) (ck' _ (mem _ _ _))))
  have all : ∀ w ∈ W, x * w ∈ W := by
    induction hx using Algebra.adjoin_induction with
    | mem y hy =>
      rcases hy with rfl | rfl | rfl | rfl
      · exact ce
      · exact cf
      · exact ck
      · exact ck'
    | algebraMap r =>
      intro w hw
      rw [← Algebra.smul_def]; exact W.smul_mem _ hw
    | add y z _ _ i1 i2 => intro w hw; rw [add_mul]; exact W.add_mem (i1 w hw) (i2 w hw)
    | mul y z _ _ i1 i2 => intro w hw; rw [mul_assoc]; exact i1 _ (i2 w hw)
  have := all _ (mem 0 0 0)
  simpa using this
end span

section rep
variable {k : Type} [Field k]

theorem aux_shift (s : ℕ → ℕ) (c : ℕ → RatFunc k) (n : ℕ) (r : RatFunc k) :
    shiftOp k s c (monomial n r) = monomial (s n) (r * c n) := by
  have h : (monomial n r : (RatFunc k)[X])
      = r • Polynomial.basisMonomials (RatFunc k) n := by
    rw [Polynomial.coe_basisMonomials, smul_monomial, smul_eq_mul, mul_one]
  rw [h, map_smul, shiftOp, Module.Basis.constr_basis, smul_monomial, smul_eq_mul]

theorem aux_ext {a b : Op k} (h : ∀ n, a (monomial n 1) = b (monomial n 1)) : a = b := by
  apply Polynomial.lhom_ext'
  intro n
  apply LinearMap.ext_ring
  exact h n

theorem aux_br_succ (q : k) (n : ℕ) : bracket k q (n + 1) = bracket k q n +
    (q - q⁻¹)⁻¹ • (q⁻¹ ^ (2 * n) • RatFunc.X
      - q ^ (2 * n) • RatFunc.X⁻¹) := by
  rw [bracket, Finset.sum_range_succ]; rfl

theorem aux_br_zero (q : k) : bracket k q 0 = 0 := by simp [bracket]

theorem aux_rels {q : k} (hq : q ≠ 0) : Rels q (opE k q) (opF k) (opK k q) (opK' k q) := by
  have hpow : ∀ n : ℕ, q ^ n * q⁻¹ ^ n = 1 := fun n => by
    rw [← mul_pow, mul_inv_cancel₀ hq, one_pow]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> refine aux_ext fun n => ?_ <;>
    simp only [Module.End.mul_apply, LinearMap.smul_apply, LinearMap.sub_apply, opE, opF, opK,
      opK', aux_shift, one_mul, mul_one, Module.End.one_apply, smul_monomial, smul_mul_assoc,
      mul_smul_comm, smul_smul]
  · rw [mul_comm (q⁻¹ ^ (2 * n)), hpow, one_smul, inv_mul_cancel₀ RatFunc.X_ne_zero]
  · rw [hpow, one_smul, mul_inv_cancel₀ RatFunc.X_ne_zero]
  · rcases n with _ | n
    · simp [aux_br_zero]
    · congr 1
      rw [mul_comm RatFunc.X]
      congr 1
      rw [Nat.add_sub_cancel, show 2 * (n + 1) = 2 + 2 * n by ring, pow_add, ← mul_assoc, hpow,
        one_mul]
  · congr 2
    rw [← pow_add]; congr 1; ring
  · rw [aux_br_succ]
    rcases n with _ | n <;>
      simp only [aux_br_zero, Nat.add_sub_cancel, map_add, map_sub, map_zero, ← smul_monomial,
        zero_add, sub_zero, smul_sub] <;>
      abel

/-- Integral powers of the variable are linearly independent. -/
theorem aux_laurent (s : Finset (ℕ × ℤ × ℕ)) (c : ℕ × ℤ × ℕ → k) (a0 N : ℕ)
    (h : ∑ i ∈ s, (if i.1 = a0 ∧ i.2.2 = N then c i • (RatFunc.X : RatFunc k) ^ i.2.1 else 0) = 0)
    (b0 : ℤ) (hb : (a0, b0, N) ∈ s) : c (a0, b0, N) = 0 := by
  obtain ⟨M, hM⟩ : ∃ M : ℕ, ∀ i ∈ s, 0 ≤ i.2.1 + (M : ℤ) := by
    refine ⟨∑ i ∈ s, i.2.1.natAbs, fun i hi => ?_⟩
    have := Finset.single_le_sum (f := fun i : ℕ × ℤ × ℕ => i.2.1.natAbs)
      (fun _ _ => Nat.zero_le _) hi
    omega
  have h1 : algebraMap k[X] (RatFunc k) (∑ i ∈ s, (if i.1 = a0 ∧ i.2.2 = N then
      monomial (i.2.1 + (M : ℤ)).toNat (c i) else 0)) = 0 := by
    rw [map_sum, ← zero_mul ((RatFunc.X : RatFunc k) ^ M), ← h, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi => ?_
    split_ifs
    · rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, RatFunc.algebraMap_X, RatFunc.algebraMap_C,
        smul_mul_assoc, RatFunc.smul_eq_C_mul]
      congr 1
      rw [← zpow_natCast, ← zpow_natCast, Int.toNat_of_nonneg (hM i hi),
        zpow_add₀ RatFunc.X_ne_zero]
    · simp
  have h2 := congrArg (fun p : k[X] => p.coeff (b0 + (M : ℤ)).toNat)
    ((map_eq_zero_iff _ (RatFunc.algebraMap_injective k)).1 h1)
  simp only [finset_sum_coeff, coeff_zero] at h2
  rw [Finset.sum_eq_single (a0, b0, N)] at h2
  · simpa using h2
  · rintro ⟨a, b, d⟩ hi hn
    split_ifs with h3
    · obtain ⟨rfl, rfl⟩ := h3
      have hb' : b ≠ b0 := fun h => hn (by rw [h])
      rw [coeff_monomial, if_neg]
      show ¬ (b + (M : ℤ)).toNat = (b0 + (M : ℤ)).toNat
      have e1 := hM _ hi
      have e2 := hM _ hb
      change 0 ≤ b + (M : ℤ) at e1
      change 0 ≤ b0 + (M : ℤ) at e2
      omega
    · simp
  · intro h; exact absurd hb h

theorem aux_br_ne {q : k} (hq : q ≠ 0) (hr : ∀ n : ℕ, 0 < n → q ^ n ≠ 1) (n : ℕ) :
    bracket k q (n + 1) ≠ 0 := by
  have hq2 : q ^ 2 ≠ 1 := hr 2 (by norm_num)
  have hs : (q - q⁻¹)⁻¹ ≠ 0 := by
    apply inv_ne_zero
    intro h
    apply hq2
    field_simp at h
    linear_combination h
  have hcoef : ∀ m, bracket k q m = (q - q⁻¹)⁻¹ •
      ((∑ j ∈ Finset.range m, (q⁻¹ ^ 2) ^ j) • (RatFunc.X : RatFunc k)
        - (∑ j ∈ Finset.range m, (q ^ 2) ^ j) • (RatFunc.X : RatFunc k)⁻¹) := by
    intro m
    simp only [bracket, ← pow_mul, Finset.sum_smul, ← Finset.sum_sub_distrib, Finset.smul_sum]
  intro h
  rw [hcoef, smul_eq_zero] at h
  have h1 := h.resolve_left hs
  have h2 : ∑ j ∈ Finset.range (n + 1), (q⁻¹ ^ 2) ^ j = 0 := by
    generalize ∑ j ∈ Finset.range (n + 1), (q⁻¹ ^ 2) ^ j = u at h1 ⊢
    generalize ∑ j ∈ Finset.range (n + 1), (q ^ 2) ^ j = v at h1
    have h5 : algebraMap k[X] (RatFunc k) (C u * X ^ 2 - C v) = 0 := by
      have hX : (RatFunc.X : RatFunc k) ≠ 0 := RatFunc.X_ne_zero
      have : (u • (RatFunc.X : RatFunc k) - v • (RatFunc.X : RatFunc k)⁻¹) * RatFunc.X = 0 := by
        rw [h1, zero_mul]
      rw [sub_mul, smul_mul_assoc, smul_mul_assoc, inv_mul_cancel₀ hX, RatFunc.smul_eq_C_mul,
        RatFunc.smul_eq_C_mul, mul_one] at this
      rw [map_sub, map_mul, map_pow, RatFunc.algebraMap_X, RatFunc.algebraMap_C,
        RatFunc.algebraMap_C, pow_two]
      exact this
    have h6 := congrArg (fun p : k[X] => p.coeff 2)
      ((map_eq_zero_iff _ (RatFunc.algebraMap_injective k)).1 h5)
    simpa [coeff_C] using h6
  have h3 := geom_sum_mul (q⁻¹ ^ 2) (n + 1)
  rw [h2, zero_mul, ← pow_mul, inv_pow] at h3
  apply hr (2 * (n + 1)) (by omega)
  have h4 : (q ^ (2 * (n + 1)))⁻¹ = 1 := (sub_eq_zero.1 h3.symm)
  exact inv_eq_one.1 h4

theorem aux_E_pow (q : k) (N : ℕ) : ∀ r : RatFunc k, ((opE k q) ^ N) (monomial N r)
    = monomial 0 (r * ∏ j ∈ Finset.range N, bracket k q (j + 1)) := by
  induction N with
  | zero => intro r; simp
  | succ N ih =>
    intro r
    rw [pow_succ, Module.End.mul_apply, opE, aux_shift, ← opE, Nat.add_sub_cancel, ih,
      Finset.prod_range_succ]
    congr 1
    ring

theorem aux_E_big (q : k) (N c : ℕ) (h : N < c) (r : RatFunc k) :
    ((opE k q) ^ c) (monomial N r) = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt h
  rw [show N + m + 1 = m + (1 + N) by ring, pow_add, pow_add, Module.End.mul_apply,
    Module.End.mul_apply, aux_E_pow, pow_one, opE, aux_shift, aux_br_zero]
  simp

theorem aux_F_pow (a : ℕ) (r : RatFunc k) :
    ((opF k) ^ a) (monomial 0 r) = monomial a r := by
  induction a with
  | zero => simp
  | succ a ih => rw [pow_succ', Module.End.mul_apply, ih, opF, aux_shift, mul_one]

theorem aux_K_zpow (q : k) (u : (Op k)ˣ) (hu : (u : Op k) = opK k q)
    (hu' : ((u⁻¹ : (Op k)ˣ) : Op k) = opK' k q) (b : ℤ) (r : RatFunc k) :
    ((u ^ b : (Op k)ˣ) : Op k) (monomial 0 r) = monomial 0 (r * RatFunc.X ^ b) := by
  induction b using Int.induction_on generalizing r with
  | zero => simp
  | succ i ih =>
    rw [zpow_add_one, Units.val_mul, Module.End.mul_apply, hu, opK, aux_shift, ih,
      zpow_add_one₀ RatFunc.X_ne_zero]
    congr 1
    simp only [mul_zero, pow_zero, one_smul]
    ring
  | pred i ih =>
    rw [zpow_sub_one, Units.val_mul, Module.End.mul_apply, hu', opK', aux_shift, ih,
      zpow_sub_one₀ RatFunc.X_ne_zero]
    congr 1
    simp only [mul_zero, pow_zero, one_smul]
    ring

theorem aux_indep {q : k} (hq : q ≠ 0) (hr : ∀ n : ℕ, 0 < n → q ^ n ≠ 1) (u : (Op k)ˣ)
    (hu : (u : Op k) = opK k q) (hu' : ((u⁻¹ : (Op k)ˣ) : Op k) = opK' k q)
    (l : (ℕ × ℤ × ℕ) →₀ k)
    (hl : l.sum (fun i s => s • aux_mono (opE k q) (opF k) u i) = 0) : l = 0 := by
  have main : ∀ N : ℕ, ∀ a b, l (a, b, N) = 0 := by
    intro N
    induction N using Nat.strong_induction_on with
    | _ N ih =>
      intro a0 b0
      set p : RatFunc k := ∏ j ∈ Finset.range N, bracket k q (j + 1) with hp
      have hp0 : p ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => aux_br_ne hq hr j
      have h1 : ∑ i ∈ l.support, l i • (aux_mono (opE k q) (opF k) u i (monomial N 1)).coeff a0
          = 0 := by
        have := congrArg (fun x : Op k => (x (monomial N 1)).coeff a0) hl
        simpa [Finsupp.sum, LinearMap.sum_apply, finset_sum_coeff] using this
      have h2 : ∀ i ∈ l.support,
          l i • (aux_mono (opE k q) (opF k) u i (monomial N 1)).coeff a0
          = p * (if i.1 = a0 ∧ i.2.2 = N then l i • RatFunc.X ^ i.2.1 else 0) := by
        rintro ⟨a, b, c⟩ hi
        rcases lt_trichotomy c N with hc | hc | hc
        · exact absurd (ih c hc a b) (Finsupp.mem_support_iff.1 hi)
        · subst hc
          simp only [aux_mono, Module.End.mul_apply, aux_E_pow, aux_K_zpow q u hu hu', aux_F_pow,
            one_mul, coeff_monomial, and_true]
          split_ifs with h
          · rw [mul_smul_comm]
          · simp
        · simp only [aux_mono, Module.End.mul_apply, aux_E_big q N c hc, map_zero, coeff_zero,
            smul_zero]
          rw [if_neg (by omega), mul_zero]
      rw [Finset.sum_congr rfl h2, ← Finset.mul_sum] at h1
      have h3 := (mul_eq_zero.1 h1).resolve_left hp0
      by_contra hne
      exact hne (aux_laurent _ _ a0 N h3 b0 (Finsupp.mem_support_iff.2 hne))
  ext ⟨a, b, c⟩
  exact main c a b
end rep

theorem aux_exists {k : Type} [Field k] {q : k} (hq : q ≠ 0) (hr : ∀ n : ℕ, 0 < n → q ^ n ≠ 1)
    (B : Type) [Ring B] [Algebra k B] (e f κ κ' : B) (h : Rels q e f κ κ') :
    ∃ φ : Uq k q →ₐ[k] B, φ (gE k q) = e ∧ φ (gF k q) = f ∧ φ (gK k q) = κ ∧
      φ (gK' k q) = κ' := by
  have hR := aux_rels (k := k) hq
  let u : (Op k)ˣ := ⟨opK k q, opK' k q, hR.1, hR.2.1⟩
  let v : (Op k × B)ˣ := ⟨(opK k q, κ), (opK' k q, κ'), Prod.ext hR.1 h.1, Prod.ext hR.2.1 h.2.1⟩
  let E : Op k × B := (opE k q, e)
  let F : Op k × B := (opF k, f)
  have hP : Rels q E F (v : Op k × B) ((v⁻¹ : (Op k × B)ˣ) : Op k × B) :=
    ⟨Prod.ext hR.1 h.1, Prod.ext hR.2.1 h.2.1, Prod.ext hR.2.2.1 h.2.2.1,
      Prod.ext hR.2.2.2.1 h.2.2.2.1, Prod.ext hR.2.2.2.2 h.2.2.2.2⟩
  let G : Subalgebra k (Op k × B) :=
    Algebra.adjoin k {E, F, (v : Op k × B), ((v⁻¹ : (Op k × B)ˣ) : Op k × B)}
  have hmono : ∀ i, (aux_mono E F v i).1 = aux_mono (opE k q) (opF k) u i := by
    intro i
    have hz : ∀ b : ℤ, ((v ^ b : (Op k × B)ˣ) : Op k × B).1 = ((u ^ b : (Op k)ˣ) : Op k) := by
      intro b
      have : Units.map (RingHom.fst (Op k) B : Op k × B →* Op k) v = u := Units.ext rfl
      rw [← this, ← map_zpow]; rfl
    simp only [aux_mono, Prod.fst_mul, Prod.pow_fst, hz]
    rfl
  let π : G →ₐ[k] Op k := (AlgHom.fst k (Op k) B).comp G.val
  have hinj : Function.Injective π := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨x, hx⟩ h0
    have h0' : x.1 = 0 := h0
    obtain ⟨l, hl⟩ := (Finsupp.mem_span_range_iff_exists_finsupp).1 (aux_span hq hP x hx)
    have : l = 0 := by
      apply aux_indep hq hr u rfl rfl l
      rw [← h0', ← hl]
      simp only [Finsupp.sum, Prod.fst_sum, Prod.smul_fst, hmono]
    apply Subtype.ext
    show x = 0
    rw [← hl, this]
    simp
  have hrange : π.range = Uq k q := by
    rw [AlgHom.range_comp, Subalgebra.range_val, AlgHom.map_adjoin]
    congr 1
    simp only [Set.image_insert_eq, Set.image_singleton]
    rfl
  let eqv : G ≃ₐ[k] π.range := AlgEquiv.ofInjective π hinj
  have hsym : ∀ (x : Uq k q) (y : G), π y = x → eqv.symm ⟨x, hrange.ge x.2⟩ = y := by
    intro x y hy
    rw [AlgEquiv.symm_apply_eq]
    apply Subtype.ext
    exact hy.symm
  let φ : Uq k q →ₐ[k] B := ((AlgHom.snd k (Op k) B).comp G.val).comp
    (eqv.symm.toAlgHom.comp (Subalgebra.inclusion hrange.ge))
  have hφ : ∀ (x : Uq k q) (y : G), π y = x → φ x = y.1.2 := by
    intro x y hy
    show (eqv.symm ⟨x, _⟩).1.2 = _
    rw [hsym x y hy]
  exact ⟨φ, hφ _ ⟨E, Algebra.subset_adjoin (by simp)⟩ rfl,
    hφ _ ⟨F, Algebra.subset_adjoin (by simp)⟩ rfl,
    hφ _ ⟨v, Algebra.subset_adjoin (by simp)⟩ rfl,
    hφ _ ⟨((v⁻¹ : (Op k × B)ˣ) : Op k × B), Algebra.subset_adjoin (by simp)⟩ rfl⟩

theorem aux_hom_ext {k : Type} [Field k] {q : k} {B : Type} [Ring B] [Algebra k B]
    {φ ψ : Uq k q →ₐ[k] B} (h1 : φ (gE k q) = ψ (gE k q)) (h2 : φ (gF k q) = ψ (gF k q))
    (h3 : φ (gK k q) = ψ (gK k q)) (h4 : φ (gK' k q) = ψ (gK' k q)) : φ = ψ := by
  apply AlgHom.adjoin_ext
  rintro x (rfl | rfl | rfl | rfl)
  exacts [h1, h2, h3, h4]

theorem aux_grels {k : Type} [Field k] {q : k} (hq : q ≠ 0) :
    Rels q (gE k q) (gF k q) (gK k q) (gK' k q) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := aux_rels (k := k) hq
  exact ⟨Subtype.ext h1, Subtype.ext h2, Subtype.ext h3, Subtype.ext h4, Subtype.ext h5⟩

theorem aux_delta {k A : Type} [Field k] [Ring A] [Algebra k A] {q : k} (hq : q ≠ 0)
    {e f κ κ' : A} (h : Rels q e f κ κ') :
    Rels q (e ⊗ₜ[k] κ + 1 ⊗ₜ e) (f ⊗ₜ[k] 1 + κ' ⊗ₜ f) (κ ⊗ₜ[k] κ) (κ' ⊗ₜ[k] κ') := by
  obtain ⟨g1, g2⟩ := aux_kf' hq h
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have hq2 : q ^ 2 * q⁻¹ ^ 2 = 1 := by field_simp
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [Algebra.TensorProduct.tmul_mul_tmul, h1]; rfl
  · rw [Algebra.TensorProduct.tmul_mul_tmul, h2]; rfl
  · simp only [mul_add, add_mul, Algebra.TensorProduct.tmul_mul_tmul, h3, mul_one, one_mul,
      smul_add, TensorProduct.smul_tmul', TensorProduct.tmul_smul]
  · simp only [mul_add, add_mul, Algebra.TensorProduct.tmul_mul_tmul, h4, mul_one, one_mul,
      smul_add, TensorProduct.smul_tmul', TensorProduct.tmul_smul, h1, h2]
  · have e1 : e * f = f * e + (q - q⁻¹)⁻¹ • (κ - κ') := by rw [← h5]; abel
    simp only [mul_add, add_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, e1, g2,
      h4, TensorProduct.tmul_smul, ← TensorProduct.smul_tmul', TensorProduct.add_tmul,
      TensorProduct.tmul_add, TensorProduct.sub_tmul, TensorProduct.tmul_sub, smul_smul,
      smul_sub]
    rw [mul_comm (q⁻¹ ^ 2), hq2]
    module

theorem aux_anti {k A : Type} [Field k] [Ring A] [Algebra k A] {q : k} (hq : q ≠ 0)
    {e f κ κ' : A} (h : Rels q e f κ κ') :
    Rels q (MulOpposite.op (-(e * κ'))) (MulOpposite.op (-(κ * f))) (MulOpposite.op κ')
      (MulOpposite.op κ) := by
  obtain ⟨g1, g2⟩ := aux_kf' hq h
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have hq2 : q ^ 2 * q⁻¹ ^ 2 = 1 := by field_simp
  have hq3 : q⁻¹ ^ 2 * q ^ 2 = 1 := by rw [mul_comm]; exact hq2
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> apply MulOpposite.unop_injective <;>
    simp only [MulOpposite.unop_mul, MulOpposite.unop_op, MulOpposite.unop_smul,
      MulOpposite.unop_sub, MulOpposite.unop_one]
  · exact h1
  · exact h2
  · simp only [neg_mul, mul_neg]
    rw [g2, smul_mul_assoc, mul_smul_comm, mul_assoc, smul_neg, g2, mul_smul_comm]
  · simp only [neg_mul, mul_neg]
    rw [← mul_assoc κ', h2, one_mul, h4, smul_mul_assoc, mul_assoc, h1, mul_one, smul_neg]
  · have e1 : e * f = f * e + (q - q⁻¹)⁻¹ • (κ - κ') := by rw [← h5]; abel
    have e2 : -(κ * f) * -(e * κ') = f * e := by
      rw [neg_mul_neg, h4, g2, smul_mul_assoc, mul_smul_comm, smul_smul, hq3, one_smul, mul_assoc,
        ← mul_assoc κ, h1, one_mul]
    have e3 : -(e * κ') * -(κ * f) = e * f := by
      rw [neg_mul_neg, mul_assoc, ← mul_assoc κ', h2, one_mul]
    rw [e2, e3, e1, smul_sub, smul_sub]
    abel

theorem aux_eps {k : Type} [Field k] (q : k) : Rels q (0 : k) 0 1 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp

/-- The two contractions with the antipode, as multiplicative statements. -/
theorem aux_left {k A : Type} [Field k] [Ring A] [Algebra k A] (S : A →ₐ[k] Aᵐᵒᵖ)
    (c : k) (t : A ⊗[k] A)
    (h : LinearMap.mul' k A (((MulOpposite.opLinearEquiv k).symm.toLinearMap ∘ₗ
      S.toLinearMap).rTensor A t) = c • 1) (r : A ⊗[k] A) :
    LinearMap.mul' k A (((MulOpposite.opLinearEquiv k).symm.toLinearMap ∘ₗ
      S.toLinearMap).rTensor A (t * r)) = c • LinearMap.mul' k A
        (((MulOpposite.opLinearEquiv k).symm.toLinearMap ∘ₗ S.toLinearMap).rTensor A r) := by
  induction r using TensorProduct.induction_on with
  | zero => simp
  | add r1 r2 i1 i2 => rw [mul_add, map_add, map_add, i1, i2, map_add, map_add, smul_add]
  | tmul y z =>
    have key : ∀ t : A ⊗[k] A, LinearMap.mul' k A (((MulOpposite.opLinearEquiv k).symm.toLinearMap
        ∘ₗ S.toLinearMap).rTensor A (t * y ⊗ₜ z)) = (S y).unop * LinearMap.mul' k A
        (((MulOpposite.opLinearEquiv k).symm.toLinearMap ∘ₗ S.toLinearMap).rTensor A t) * z := by
      intro t
      induction t using TensorProduct.induction_on with
      | zero => simp
      | add t1 t2 i1 i2 => rw [add_mul, map_add, map_add, i1, i2, map_add, map_add, mul_add, add_mul]
      | tmul a b => simp [Algebra.TensorProduct.tmul_mul_tmul, mul_assoc]
    rw [key, h]
    simp

theorem aux_right {k A : Type} [Field k] [Ring A] [Algebra k A] (S : A →ₐ[k] Aᵐᵒᵖ)
    (c : k) (r : A ⊗[k] A)
    (h : LinearMap.mul' k A (((MulOpposite.opLinearEquiv k).symm.toLinearMap ∘ₗ
      S.toLinearMap).lTensor A r) = c • 1) (t : A ⊗[k] A) :
    LinearMap.mul' k A (((MulOpposite.opLinearEquiv k).symm.toLinearMap ∘ₗ
      S.toLinearMap).lTensor A (t * r)) = c • LinearMap.mul' k A
        (((MulOpposite.opLinearEquiv k).symm.toLinearMap ∘ₗ S.toLinearMap).lTensor A t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add r1 r2 i1 i2 => rw [add_mul, map_add, map_add, i1, i2, map_add, map_add, smul_add]
  | tmul y z =>
    have key : ∀ t : A ⊗[k] A, LinearMap.mul' k A (((MulOpposite.opLinearEquiv k).symm.toLinearMap
        ∘ₗ S.toLinearMap).lTensor A (y ⊗ₜ z * t)) = y * LinearMap.mul' k A
        (((MulOpposite.opLinearEquiv k).symm.toLinearMap ∘ₗ S.toLinearMap).lTensor A t) *
          (S z).unop := by
      intro t
      induction t using TensorProduct.induction_on with
      | zero => simp
      | add t1 t2 i1 i2 => rw [mul_add, map_add, map_add, i1, i2, map_add, map_add, mul_add, add_mul]
      | tmul a b => simp [Algebra.TensorProduct.tmul_mul_tmul, mul_assoc]
    rw [key, h]
    simp

theorem aux_ind {k A : Type} [Field k] [Ring A] [Algebra k A] {e f κ κ' : A}
    (hgen : Algebra.adjoin k {e, f, κ, κ'} = ⊤) {P : A → Prop} (h1 : P e) (h2 : P f) (h3 : P κ)
    (h4 : P κ') (hs : ∀ c : k, P (algebraMap k _ c)) (ha : ∀ x y, P x → P y → P (x + y))
    (hm : ∀ x y, P x → P y → P (x * y)) (x : A) : P x := by
  have hx : x ∈ Algebra.adjoin k {e, f, κ, κ'} := by rw [hgen]; trivial
  induction hx using Algebra.adjoin_induction with
  | mem y hy =>
    rcases hy with rfl | rfl | rfl | rfl
    exacts [h1, h2, h3, h4]
  | algebraMap r => exact hs r
  | add y z hy hz i1 i2 => exact ha _ _ i1 i2
  | mul y z hy hz i1 i2 => exact hm _ _ i1 i2

theorem aux_ext' {k A B : Type} [Field k] [Ring A] [Algebra k A] [Ring B] [Algebra k B]
    {e f κ κ' : A} (hgen : Algebra.adjoin k {e, f, κ, κ'} = ⊤) {φ ψ : A →ₐ[k] B}
    (h1 : φ e = ψ e) (h2 : φ f = ψ f) (h3 : φ κ = ψ κ) (h4 : φ κ' = ψ κ') : φ = ψ := by
  apply AlgHom.ext_of_adjoin_eq_top hgen
  rintro x (rfl | rfl | rfl | rfl)
  exacts [h1, h2, h3, h4]

section gen
variable {k A : Type} [Field k] [Ring A] [Algebra k A]

/-- Values of the structure maps on generators, in a general algebra. -/
def GVals (e f κ κ' : A) (Δ : A →ₐ[k] A ⊗[k] A) (ε : A →ₐ[k] k) (S : A →ₐ[k] Aᵐᵒᵖ) : Prop :=
  (Δ e = e ⊗ₜ κ + 1 ⊗ₜ e ∧ Δ f = f ⊗ₜ 1 + κ' ⊗ₜ f ∧ Δ κ = κ ⊗ₜ κ ∧ Δ κ' = κ' ⊗ₜ κ') ∧
  (ε e = 0 ∧ ε f = 0 ∧ ε κ = 1 ∧ ε κ' = 1) ∧
  ((S e).unop = -(e * κ') ∧ (S f).unop = -(κ * f) ∧ (S κ).unop = κ' ∧ (S κ').unop = κ)

def Gant (S : A →ₐ[k] Aᵐᵒᵖ) : A →ₗ[k] A :=
  (MulOpposite.opLinearEquiv k).symm.toLinearMap ∘ₗ S.toLinearMap

theorem Gant_apply (S : A →ₐ[k] Aᵐᵒᵖ) (x : A) : Gant S x = (S x).unop := rfl

variable {e f κ κ' : A} {Δ : A →ₐ[k] A ⊗[k] A} {ε : A →ₐ[k] k} {S : A →ₐ[k] Aᵐᵒᵖ}

theorem aux_coassoc (hgen : Algebra.adjoin k {e, f, κ, κ'} = ⊤) (h : GVals e f κ κ' Δ ε S) (x : A) :
    TensorProduct.assoc k A A A (Δ.toLinearMap.rTensor A (Δ x)) =
      Δ.toLinearMap.lTensor A (Δ x) := by
  obtain ⟨⟨d1, d2, d3, d4⟩, -, -⟩ := h
  have t1 : Δ 1 = 1 ⊗ₜ 1 := map_one Δ
  have : ((Algebra.TensorProduct.assoc k k k A A A).toAlgHom.comp
      (Algebra.TensorProduct.map Δ (AlgHom.id k A))).comp Δ
      = (Algebra.TensorProduct.map (AlgHom.id k A) Δ).comp Δ := by
    apply aux_ext' hgen <;>
      simp [d1, d2, d3, d4, TensorProduct.add_tmul, TensorProduct.tmul_add, t1,
        Algebra.TensorProduct.one_def, add_assoc]
  exact DFunLike.congr_fun this x

theorem aux_counitl (hgen : Algebra.adjoin k {e, f, κ, κ'} = ⊤) (h : GVals e f κ κ' Δ ε S) (x : A) :
    ε.toLinearMap.rTensor A (Δ x) = 1 ⊗ₜ x := by
  obtain ⟨⟨d1, d2, d3, d4⟩, ⟨e1, e2, e3, e4⟩, -⟩ := h
  have : (Algebra.TensorProduct.map ε (AlgHom.id k A)).comp Δ
      = (Algebra.TensorProduct.includeRight : A →ₐ[k] k ⊗[k] A) := by
    apply aux_ext' hgen <;> simp [d1, d2, d3, d4, e1, e2, e3, e4]
  exact DFunLike.congr_fun this x

theorem aux_counitr (hgen : Algebra.adjoin k {e, f, κ, κ'} = ⊤) (h : GVals e f κ κ' Δ ε S) (x : A) :
    ε.toLinearMap.lTensor A (Δ x) = x ⊗ₜ 1 := by
  obtain ⟨⟨d1, d2, d3, d4⟩, ⟨e1, e2, e3, e4⟩, -⟩ := h
  have : (Algebra.TensorProduct.map (AlgHom.id k A) ε).comp Δ
      = (Algebra.TensorProduct.includeLeft : A →ₐ[k] A ⊗[k] k) := by
    apply aux_ext' hgen <;> simp [d1, d2, d3, d4, e1, e2, e3, e4]
  exact DFunLike.congr_fun this x

theorem aux_antl (hgen : Algebra.adjoin k {e, f, κ, κ'} = ⊤) (r1 : κ * κ' = 1) (r2 : κ' * κ = 1)
    (h : GVals e f κ κ' Δ ε S) (x : A) :
    LinearMap.mul' k A ((Gant S).rTensor A (Δ x)) = ε x • 1 := by
  obtain ⟨⟨d1, d2, d3, d4⟩, ⟨e1, e2, e3, e4⟩, ⟨s1, s2, s3, s4⟩⟩ := h
  revert x
  refine aux_ind hgen (P := fun x => LinearMap.mul' k A ((Gant S).rTensor A (Δ x)) = ε x • 1)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simp [Gant_apply, d1, e1, s1, neg_mul, mul_assoc, r2]
  · simp [Gant_apply, d2, e2, s2, s4]
  · simp [Gant_apply, d3, e3, s3, r2]
  · simp [Gant_apply, d4, e4, s4, r1]
  · intro c
    rw [AlgHom.commutes, AlgHom.commutes, Algebra.TensorProduct.algebraMap_apply]
    simp [Gant_apply, Algebra.algebraMap_eq_smul_one]
  · intro x y hx hy
    simp only [map_add, hx, hy, add_smul]
  · intro x y hx hy
    rw [map_mul]
    refine (aux_left S (ε x) (Δ x) hx (Δ y)).trans ?_
    refine (congrArg (fun z => ε x • z) hy).trans ?_
    rw [smul_smul, map_mul]

theorem aux_antr (hgen : Algebra.adjoin k {e, f, κ, κ'} = ⊤) (r1 : κ * κ' = 1) (r2 : κ' * κ = 1)
    (h : GVals e f κ κ' Δ ε S) (x : A) :
    LinearMap.mul' k A ((Gant S).lTensor A (Δ x)) = ε x • 1 := by
  obtain ⟨⟨d1, d2, d3, d4⟩, ⟨e1, e2, e3, e4⟩, ⟨s1, s2, s3, s4⟩⟩ := h
  revert x
  refine aux_ind hgen (P := fun x => LinearMap.mul' k A ((Gant S).lTensor A (Δ x)) = ε x • 1)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simp [Gant_apply, d1, e1, s1, s3]
  · simp [Gant_apply, d2, e2, s2, ← mul_assoc, r2]
  · simp [Gant_apply, d3, e3, s3, r1]
  · simp [Gant_apply, d4, e4, s4, r2]
  · intro c
    rw [AlgHom.commutes, AlgHom.commutes, Algebra.TensorProduct.algebraMap_apply]
    simp [Gant_apply, Algebra.algebraMap_eq_smul_one]
  · intro x y hx hy
    simp only [map_add, hx, hy, add_smul]
  · intro x y hx hy
    rw [map_mul]
    refine (aux_right S (ε y) (Δ y) hy (Δ x)).trans ?_
    refine (congrArg (fun z => ε y • z) hx).trans ?_
    rw [smul_smul, map_mul, mul_comm]

/-- Coassociativity, counit and antipode laws in a general algebra. -/
def GLaws (Δ : A →ₐ[k] A ⊗[k] A) (ε : A →ₐ[k] k) (S : A →ₐ[k] Aᵐᵒᵖ) : Prop :=
  (∀ x, TensorProduct.assoc k A A A (Δ.toLinearMap.rTensor A (Δ x)) =
      Δ.toLinearMap.lTensor A (Δ x)) ∧
  (∀ x, ε.toLinearMap.rTensor A (Δ x) = 1 ⊗ₜ x) ∧
  (∀ x, ε.toLinearMap.lTensor A (Δ x) = x ⊗ₜ 1) ∧
  (∀ x, LinearMap.mul' k A ((Gant S).rTensor A (Δ x)) = ε x • 1) ∧
  (∀ x, LinearMap.mul' k A ((Gant S).lTensor A (Δ x)) = ε x • 1)

theorem aux_gen {q : k} (hq : q ≠ 0) (hg : Rels q e f κ κ')
    (hgen : Algebra.adjoin k {e, f, κ, κ'} = ⊤)
    (ex : ∀ (B : Type) [Ring B] [Algebra k B] (e' f' c c' : B), Rels q e' f' c c' →
      ∃ φ : A →ₐ[k] B, φ e = e' ∧ φ f = f' ∧ φ κ = c ∧ φ κ' = c') :
    ∃! H : (A →ₐ[k] A ⊗[k] A) × (A →ₐ[k] k) × (A →ₐ[k] Aᵐᵒᵖ),
      GVals e f κ κ' H.1 H.2.1 H.2.2 ∧ GLaws H.1 H.2.1 H.2.2 := by
  obtain ⟨Δ, d⟩ := ex _ _ _ _ _ (aux_delta hq hg)
  obtain ⟨ε, c⟩ := ex _ _ _ _ _ (aux_eps q)
  obtain ⟨S, s1, s2, s3, s4⟩ := ex _ _ _ _ _ (aux_anti hq hg)
  have hU : GVals e f κ κ' Δ ε S :=
    ⟨d, c, by rw [s1]; rfl, by rw [s2]; rfl, by rw [s3]; rfl, by rw [s4]; rfl⟩
  refine ⟨(Δ, ε, S), ⟨hU, aux_coassoc hgen hU, aux_counitl hgen hU, aux_counitr hgen hU,
    aux_antl hgen hg.1 hg.2.1 hU, aux_antr hgen hg.1 hg.2.1 hU⟩, ?_⟩
  rintro ⟨Δ', ε', S'⟩ ⟨⟨⟨a1, a2, a3, a4⟩, ⟨b1, b2, b3, b4⟩, ⟨c1, c2, c3, c4⟩⟩, -⟩
  obtain ⟨d1, d2, d3, d4⟩ := d
  obtain ⟨e1, e2, e3, e4⟩ := c
  have r1 : Δ' = Δ := aux_ext' hgen (a1.trans d1.symm) (a2.trans d2.symm) (a3.trans d3.symm)
    (a4.trans d4.symm)
  have r2 : ε' = ε := aux_ext' hgen (b1.trans e1.symm) (b2.trans e2.symm) (b3.trans e3.symm)
    (b4.trans e4.symm)
  have r3 : S' = S := by
    apply aux_ext' hgen <;> apply MulOpposite.unop_injective
    · rw [s1]; exact c1
    · rw [s2]; exact c2
    · rw [s3]; exact c3
    · rw [s4]; exact c4
  rw [r1, r2, r3]
end gen

theorem aux_top (k : Type) [Field k] (q : k) :
    Algebra.adjoin k {gE k q, gF k q, gK k q, gK' k q} = ⊤ := by
  have h0 := Algebra.adjoin_adjoin_coe_preimage (R := k) (s := {opE k q, opF k, opK k q, opK' k q})
  refine top_le_iff.1 (h0.ge.trans ?_)
  apply Algebra.adjoin_mono
  rintro ⟨x, hx⟩ (h | h | h | h)
  · exact Or.inl (Subtype.ext h)
  · exact Or.inr (Or.inl (Subtype.ext h))
  · exact Or.inr (Or.inr (Or.inl (Subtype.ext h)))
  · exact Or.inr (Or.inr (Or.inr (Subtype.ext h)))

theorem aux_generic (n : ℕ) (hn : 0 < n) : (RatFunc.X : RatFunc ℂ) ^ n ≠ 1 := by
  intro h
  have h1 : algebraMap ℂ[X] (RatFunc ℂ) (X ^ n) = algebraMap ℂ[X] (RatFunc ℂ) 1 := by
    rw [map_pow, RatFunc.algebraMap_X, h, map_one]
  have h2 := RatFunc.algebraMap_injective ℂ h1
  have h3 := congrArg natDegree h2
  rw [natDegree_X_pow, natDegree_one] at h3
  omega

theorem OMA.solution : type_of% @OMA.S_mo_426217.main := by
  refine ⟨?_, RatFunc.X_ne_zero, aux_generic⟩
  intro k _ q hq hr
  have hg := aux_grels (k := k) hq
  refine ⟨hg, ?_, ?_⟩
  · intro B _ _ e f κ κ' h
    obtain ⟨φ, h1, h2, h3, h4⟩ := aux_exists hq hr B e f κ κ' h
    refine ⟨φ, ⟨h1, h2, h3, h4⟩, ?_⟩
    rintro ψ ⟨g1, g2, g3, g4⟩
    exact aux_hom_ext (g1.trans h1.symm) (g2.trans h2.symm) (g3.trans h3.symm) (g4.trans h4.symm)
  · exact aux_gen hq hg (aux_top k q) (aux_exists hq hr)
