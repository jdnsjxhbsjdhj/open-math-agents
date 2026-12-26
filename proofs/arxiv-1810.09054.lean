import OMAStatements.S_arxiv_1810_09054

namespace OMA.P_arxiv_1810_09054

open OMA.S_arxiv_1810_09054

/-! ### Reduction to generic q -/

lemma cont_gb (k n : ℕ) : Continuous fun z : ℂ => gb (Complex.exp z) k n := by
  induction k generalizing n with
  | zero => cases n <;> simp [gb, continuous_const]
  | succ k ih =>
    cases n with
    | zero => simp [gb, continuous_const]
    | succ n =>
      simp only [gb]
      have h : ∀ m : ℤ, Continuous fun z : ℂ => Complex.exp z ^ m := fun m =>
        Complex.continuous_exp.zpow₀ m fun a => Or.inl (Complex.exp_ne_zero a)
      exact ((h _).mul (ih _)).add ((h _).mul (ih _))

/-- Generic parameters. -/
def Gen (q : ℂ) : Prop := q ≠ 0 ∧ ∀ n : ℕ, 0 < n → q ^ n ≠ 1

lemma dense_gen : Dense {z : ℂ | Gen (Complex.exp z)} := by
  have h : ({z : ℂ | ∃ n : ℕ, ∃ m : ℤ, z = m * (2 * Real.pi * Complex.I) / n}).Countable := by
    have : {z : ℂ | ∃ n : ℕ, ∃ m : ℤ, z = m * (2 * Real.pi * Complex.I) / n}
        = Set.range fun p : ℕ × ℤ => (p.2 * (2 * Real.pi * Complex.I) / p.1 : ℂ) := by
      ext z
      constructor
      · rintro ⟨n, m, rfl⟩; exact ⟨(n, m), rfl⟩
      · rintro ⟨⟨n, m⟩, rfl⟩; exact ⟨n, m, rfl⟩
    rw [this]
    exact Set.countable_range _
  refine (h.dense_compl ℂ).mono ?_
  intro z hz
  refine ⟨Complex.exp_ne_zero z, fun n hn h1 => hz ?_⟩
  rw [← Complex.exp_nat_mul, Complex.exp_eq_one_iff] at h1
  obtain ⟨m, hm⟩ := h1
  refine ⟨n, m, ?_⟩
  have : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [← hm]
  field_simp

lemma generic {f g : ℂ → ℂ} (hf : Continuous fun z => f (Complex.exp z)) (hg : Continuous fun z => g (Complex.exp z))
    (h : ∀ q, Gen q → f q = g q) {q : ℂ} (hq : q ≠ 0) : f q = g q := by
  have h1 := Continuous.ext_on dense_gen hf hg fun z hz => h _ hz
  have h2 := congrFun h1 (Complex.log q)
  simpa [Complex.exp_log hq] using h2

/-- Unnormalized quantum integer. -/
noncomputable def br (q : ℂ) (n : ℤ) : ℂ := q ^ n - q ^ (-n)

lemma br_ne {q : ℂ} (h : Gen q) {n : ℕ} (hn : 0 < n) : br q n ≠ 0 := by
  intro h1
  have h2 : q ^ n ≠ 0 := pow_ne_zero _ h.1
  unfold br at h1
  rw [zpow_neg, zpow_natCast] at h1
  refine h.2 (n + n) (by omega) ?_
  rw [pow_add]
  have h3 : q ^ n = (q ^ n)⁻¹ := sub_eq_zero.1 h1
  calc q ^ n * q ^ n = q ^ n * (q ^ n)⁻¹ := by rw [← h3]
    _ = 1 := mul_inv_cancel₀ h2

noncomputable def fac (q : ℂ) (n : ℕ) : ℂ := ∏ j ∈ Finset.range n, br q ((j + 1 : ℕ) : ℤ)

lemma fac_succ (q : ℂ) (n : ℕ) : fac q (n + 1) = fac q n * br q ((n + 1 : ℕ) : ℤ) := Finset.prod_range_succ _ _

lemma fac_ne {q : ℂ} (h : Gen q) (n : ℕ) : fac q n ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun j _ => br_ne h (Nat.succ_pos j)

lemma gb_zero' (q : ℂ) (k : ℕ) : gb q k 0 = 1 := by cases k <;> rfl

lemma gb_lt (q : ℂ) : ∀ {k n : ℕ}, k < n → gb q k n = 0
  | 0, 0, h => absurd h (lt_irrefl _)
  | 0, n + 1, _ => rfl
  | k + 1, 0, h => absurd h (Nat.not_lt_zero _)
  | k + 1, n + 1, h => by
    simp only [gb]
    rw [gb_lt q (show k < n + 1 by omega), gb_lt q (show k < n by omega)]
    ring

lemma gb_self (q : ℂ) : ∀ k, gb q k k = 1
  | 0 => rfl
  | k + 1 => by
    simp only [gb]
    rw [gb_lt q (Nat.lt_succ_self k), gb_self q k]
    simp

lemma br_add {q : ℂ} (hq : q ≠ 0) (a b : ℤ) : q ^ b * br q a + q ^ (-a) * br q b = br q (a + b) := by
  unfold br
  rw [neg_add, zpow_add₀ hq, zpow_add₀ hq]
  ring

/-- The factorial formula. -/
lemma gb_fac {q : ℂ} (h : Gen q) : ∀ n m : ℕ, gb q (n + m) n * (fac q n * fac q m) = fac q (n + m) := by
  intro n m
  induction hs : n + m using Nat.strong_induction_on generalizing n m with
  | _ s ih =>
    subst hs
    cases n with
    | zero => rw [gb_zero']; simp [fac]
    | succ n =>
      cases m with
      | zero => rw [add_zero, gb_self]; simp [fac]
      | succ m =>
        have e : n + 1 + (m + 1) = (n + m + 1) + 1 := by omega
        have h1 := ih (n + 1 + m) (by omega) (n + 1) m rfl
        have h2 := ih (n + (m + 1)) (by omega) n (m + 1) rfl
        rw [show n + 1 + m = n + m + 1 by omega] at h1
        rw [show n + (m + 1) = n + m + 1 by omega] at h2
        have h0 : gb q (n + m + 1 + 1) (n + 1) = q ^ ((n : ℤ) + 1) * gb q (n + m + 1) (n + 1)
            + q ^ ((n : ℤ) - ((n + m + 1 : ℕ) : ℤ)) * gb q (n + m + 1) n := rfl
        rw [e, fac_succ q (n + m + 1), h0]
        have h3 := br_add h.1 ((m + 1 : ℕ) : ℤ) ((n + 1 : ℕ) : ℤ)
        have e1 : ((n : ℤ) + 1) = ((n + 1 : ℕ) : ℤ) := by push_cast; ring
        have e2 : ((n : ℤ) - ((n + m + 1 : ℕ) : ℤ)) = -((m + 1 : ℕ) : ℤ) := by push_cast; ring
        have e3 : (((m + 1 : ℕ) : ℤ) + ((n + 1 : ℕ) : ℤ)) = ((n + m + 1 + 1 : ℕ) : ℤ) := by push_cast; ring
        rw [e1, e2, ← e3, ← h3]
        rw [fac_succ q m] at h2 ⊢
        rw [fac_succ q n] at h1 ⊢
        linear_combination q ^ (((n + 1 : ℕ) : ℤ)) * br q ((m + 1 : ℕ) : ℤ) * h1 + q ^ (-((m + 1 : ℕ) : ℤ)) * br q ((n + 1 : ℕ) : ℤ) * h2

/-- The second Pascal rule. -/
lemma pascal2 {q : ℂ} (hq : q ≠ 0) (k n : ℕ) :
    gb q (k + 1) (n + 1) = q ^ (-((n : ℤ) + 1)) * gb q k (n + 1) + q ^ ((k : ℤ) - n) * gb q k n := by
  have hz : ∀ m : ℤ, Continuous fun z : ℂ => Complex.exp z ^ m := fun m =>
    Complex.continuous_exp.zpow₀ m fun a => Or.inl (Complex.exp_ne_zero a)
  refine generic (f := fun q => gb q (k + 1) (n + 1))
    (g := fun q => q ^ (-((n : ℤ) + 1)) * gb q k (n + 1) + q ^ ((k : ℤ) - n) * gb q k n) (cont_gb _ _)
    (((hz _).mul (cont_gb _ _)).add ((hz _).mul (cont_gb _ _))) ?_ hq
  intro q h
  try simp only []
  rcases lt_trichotomy k n with hk | hk | hk
  · rw [gb_lt q (show k + 1 < n + 1 by omega), gb_lt q (show k < n + 1 by omega), gb_lt q hk]; ring
  · subst hk
    rw [gb_self, gb_self, gb_lt q (Nat.lt_succ_self k)]; simp
  · obtain ⟨m, rfl⟩ : ∃ m, k = n + m + 1 := ⟨k - n - 1, by omega⟩
    have h1 := gb_fac h (n + 1) m
    have h2 := gb_fac h n (m + 1)
    have h3 := gb_fac h (n + 1) (m + 1)
    rw [show n + 1 + m = n + m + 1 by omega] at h1
    rw [show n + (m + 1) = n + m + 1 by omega] at h2
    rw [show n + 1 + (m + 1) = n + m + 1 + 1 by omega, fac_succ q (n + m + 1)] at h3
    have h4 := br_add h.1 ((n + 1 : ℕ) : ℤ) ((m + 1 : ℕ) : ℤ)
    have e1 : ((n : ℤ) + 1) = ((n + 1 : ℕ) : ℤ) := by push_cast; ring
    have e2 : (((n + m + 1 : ℕ) : ℤ) - (n : ℤ)) = ((m + 1 : ℕ) : ℤ) := by push_cast; ring
    have e3 : (((n + 1 : ℕ) : ℤ) + ((m + 1 : ℕ) : ℤ)) = ((n + m + 1 + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [e1, e2]
    rw [← e3, ← h4] at h3
    refine mul_right_cancel₀ (mul_ne_zero (fac_ne h (n + 1)) (fac_ne h (m + 1))) ?_
    rw [h3]
    rw [fac_succ q m] at h2 ⊢
    rw [fac_succ q n] at h1 ⊢
    linear_combination (-q ^ (-((n + 1 : ℕ) : ℤ)) * br q ((m + 1 : ℕ) : ℤ)) * h1 - q ^ (((m + 1 : ℕ) : ℤ)) * br q ((n + 1 : ℕ) : ℤ) * h2

/-- The trinomial identity. -/
lemma trin {q : ℂ} (hq : q ≠ 0) (a n m : ℕ) :
    gb q (a + n + m) m * gb q (a + n) n = gb q (n + m) n * gb q (a + n + m) (n + m) := by
  refine generic (f := fun q => gb q (a + n + m) m * gb q (a + n) n) (g := fun q => gb q (n + m) n * gb q (a + n + m) (n + m))
    ((cont_gb _ _).mul (cont_gb _ _)) ((cont_gb _ _).mul (cont_gb _ _)) ?_ hq
  intro q h
  try simp only []
  have h1 := gb_fac h m (a + n)
  have h2 := gb_fac h n a
  have h3 := gb_fac h n m
  have h4 := gb_fac h (n + m) a
  rw [show m + (a + n) = a + n + m by omega] at h1
  rw [show n + a = a + n by omega] at h2
  rw [show n + m + a = a + n + m by omega] at h4
  refine mul_right_cancel₀ (mul_ne_zero (mul_ne_zero (fac_ne h m) (fac_ne h n)) (fac_ne h a)) ?_
  calc gb q (a + n + m) m * gb q (a + n) n * (fac q m * fac q n * fac q a)
      = gb q (a + n + m) m * (fac q m * (gb q (a + n) n * (fac q n * fac q a))) := by ring
    _ = fac q (a + n + m) := by rw [h2, h1]
    _ = gb q (a + n + m) (n + m) * (gb q (n + m) n * (fac q n * fac q m) * fac q a) := by rw [h3, h4]
    _ = _ := by ring

/-- The absorption identity. -/
lemma absorb {q : ℂ} (hq : q ≠ 0) (k n : ℕ) :
    br q ((n + 1 : ℕ) : ℤ) * gb q (k + 1) (n + 1) = br q ((k + 1 : ℕ) : ℤ) * gb q k n := by
  have hz : ∀ m : ℤ, Continuous fun z : ℂ => Complex.exp z ^ m := fun m =>
    Complex.continuous_exp.zpow₀ m fun a => Or.inl (Complex.exp_ne_zero a)
  refine generic (f := fun q => br q ((n + 1 : ℕ) : ℤ) * gb q (k + 1) (n + 1)) (g := fun q => br q ((k + 1 : ℕ) : ℤ) * gb q k n)
    (((hz _).sub (hz _)).mul (cont_gb _ _)) (((hz _).sub (hz _)).mul (cont_gb _ _)) ?_ hq
  intro q h
  try simp only []
  rcases lt_or_ge k n with hk | hk
  · rw [gb_lt q (show k + 1 < n + 1 by omega), gb_lt q hk]; ring
  · obtain ⟨m, rfl⟩ : ∃ m, k = n + m := ⟨k - n, by omega⟩
    have h1 := gb_fac h (n + 1) m
    have h2 := gb_fac h n m
    rw [show n + 1 + m = n + m + 1 by omega, fac_succ, fac_succ, ← h2] at h1
    refine mul_right_cancel₀ (mul_ne_zero (fac_ne h n) (fac_ne h m)) ?_
    linear_combination h1

/-! ### Operators -/

lemma op_v (f : ℕ → M) (k : ℕ) : op f (v k) = f k := by
  simp [op, v]

lemma op_ext {A C : M →ₗ[ℂ] M} (h : ∀ k, A (v k) = C (v k)) : A = C := by
  refine Finsupp.lhom_ext' fun k => LinearMap.ext_ring ?_
  exact h k

section root
variable {q : ℂ} {l : ℕ}

lemma qn_eq (q : ℂ) (n : ℤ) : qn q n = br q n / (q - q⁻¹) := rfl

lemma den_ne (hq : q ≠ 0) (ho : orderOf (q ^ 2) = l) (hl : 2 ≤ l) : q - q⁻¹ ≠ 0 := by
  intro h
  have h1 : q ^ 2 = 1 := by
    have : q = q⁻¹ := sub_eq_zero.1 h
    calc q ^ 2 = q * q := by ring
      _ = q * q⁻¹ := by rw [← this]
      _ = 1 := mul_inv_cancel₀ hq
  rw [h1, orderOf_one] at ho
  omega

lemma ord_iff {x : ℂ} (hx : x ≠ 0) (n : ℤ) : (orderOf x : ℤ) ∣ n ↔ x ^ n = 1 := by
  have h1 : orderOf x = orderOf (Units.mk0 x hx) := by rw [← orderOf_units]; rfl
  rw [h1, orderOf_dvd_iff_zpow_eq_one, Units.ext_iff]
  simp

lemma br_zero_iff (hq : q ≠ 0) (ho : orderOf (q ^ 2) = l) (n : ℤ) : br q n = 0 ↔ (l : ℤ) ∣ n := by
  rw [← ho, ord_iff (pow_ne_zero 2 hq)]
  have h1 : q ^ n ≠ 0 := zpow_ne_zero _ hq
  have h2 : (q ^ 2) ^ n = q ^ n * q ^ n := by
    rw [← zpow_natCast q 2, ← zpow_mul, ← zpow_add₀ hq]
    congr 1
    push_cast
    ring
  rw [h2]
  unfold br
  rw [zpow_neg, sub_eq_zero]
  constructor
  · intro h
    calc q ^ n * q ^ n = q ^ n * (q ^ n)⁻¹ := by rw [← h]
      _ = 1 := mul_inv_cancel₀ h1
  · intro h
    exact eq_inv_of_mul_eq_one_left h

lemma qn_zero_iff (hq : q ≠ 0) (ho : orderOf (q ^ 2) = l) (hl : 2 ≤ l) (n : ℤ) : qn q n = 0 ↔ (l : ℤ) ∣ n := by
  rw [qn_eq, div_eq_zero_iff, br_zero_iff hq ho]
  exact or_iff_left (den_ne hq ho hl)

/-- A product over a string which meets a multiple of l is zero. -/
lemma prod_zero (hq : q ≠ 0) (ho : orderOf (q ^ 2) = l) (hl : 2 ≤ l) (a : ℤ) (n : ℕ) (m : ℤ) (h1 : (l : ℤ) ∣ m) (h2 : a < m)
    (h3 : m ≤ a + n) : ∏ j ∈ Finset.range n, qn q (a + n - j) = 0 := by
  refine Finset.prod_eq_zero (i := (a + n - m).toNat) (Finset.mem_range.2 (by omega)) ?_
  rw [qn_zero_iff hq ho hl]
  convert h1 using 1
  omega

lemma E_v (lam : ℤ) (n k : ℕ) : E q lam n (v k) = if n ≤ k then (gb q k n * ∏ j ∈ Finset.range n, qn q (lam - k + n - j)) • v (k - n)
    else 0 := op_v _ _

lemma F_v (k : ℕ) : F (v k) = v (k + 1) := op_v _ _

lemma E_v_zero {lam : ℤ} {n k : ℕ} (h : n ≤ k) :
    E q lam n (v k) = 0 ↔ gb q k n = 0 ∨ ∏ j ∈ Finset.range n, qn q (lam - k + n - j) = 0 := by
  rw [E_v, if_pos h, smul_eq_zero, mul_eq_zero]
  refine or_iff_left ?_
  simp [v]

lemma singular (hq : q ≠ 0) (ho : orderOf (q ^ 2) = l) (hl : 2 ≤ l) (lam : ℤ) (k : ℕ) :
    (∀ n, 1 ≤ n → E q lam n (v k) = 0) ↔ (l : ℤ) ∣ k ∨ (l : ℤ) ∣ lam + 1 - k := by
  constructor
  · intro h
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · left; simp
    · have h1 := (E_v_zero hk).1 (h 1 le_rfl)
      rcases h1 with h1 | h1
      · left
        obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
        have h2 := absorb hq m 0
        rw [h1, gb_zero', mul_zero, mul_one] at h2
        exact (br_zero_iff hq ho _).1 h2.symm
      · right
        rw [Finset.prod_range_one, qn_zero_iff hq ho hl] at h1
        convert h1 using 1
        push_cast
        ring
  · intro h n hn
    rcases lt_or_ge k n with hk | hk
    · rw [E_v, if_neg (by omega)]
    · rw [E_v_zero hk]
      rcases h with h | h
      · rcases lt_or_ge n l with hnl | hnl
        · left
          obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
          obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
          have h2 := absorb hq m n'
          rw [(br_zero_iff hq ho _).2 h, zero_mul] at h2
          refine (mul_eq_zero.1 h2).resolve_left fun h3 => ?_
          have h4 := (br_zero_iff hq ho _).1 h3
          have h5 := Nat.le_of_dvd (by omega) (Int.natCast_dvd_natCast.1 h4)
          omega
        · right
          have hl0 : (0 : ℤ) < l := by omega
          have e := Int.emod_add_mul_ediv (lam - k + n) l
          have e1 := Int.emod_nonneg (lam - k + n) hl0.ne'
          have e2 := Int.emod_lt_of_pos (lam - k + n) hl0
          exact prod_zero hq ho hl (lam - k) n (l * ((lam - k + n) / l)) (dvd_mul_right _ _) (by omega) (by omega)
      · right
        exact prod_zero hq ho hl (lam - k) n _ h (by omega) (by omega)

lemma rel_EE (hq : q ≠ 0) (lam : ℤ) (n m : ℕ) : E q lam n ∘ₗ E q lam m = gb q (n + m) n • E q lam (n + m) := by
  refine op_ext fun k => ?_
  rw [LinearMap.comp_apply, LinearMap.smul_apply, E_v, E_v]
  by_cases h : n + m ≤ k
  · obtain ⟨a, rfl⟩ : ∃ a, k = a + n + m := ⟨k - (n + m), by omega⟩
    rw [if_pos (by omega), if_pos h, map_smul, show a + n + m - m = a + n by omega, E_v, if_pos (by omega), smul_smul, smul_smul,
      show a + n + m - (n + m) = a by omega, show a + n - n = a by omega]
    congr 1
    have h1 := trin hq a n m
    have h2 : ∏ j ∈ Finset.range (n + m), qn q (lam - ((a + n + m : ℕ) : ℤ) + ((n + m : ℕ) : ℤ) - j)
        = (∏ j ∈ Finset.range n, qn q (lam - ((a + n : ℕ) : ℤ) + n - j))
          * ∏ j ∈ Finset.range m, qn q (lam - ((a + n + m : ℕ) : ℤ) + m - j) := by
      rw [Finset.prod_range_add]
      congr 1
      · refine Finset.prod_congr rfl fun j _ => ?_
        congr 1; push_cast; ring
      · refine Finset.prod_congr rfl fun j _ => ?_
        congr 1; push_cast; ring
    rw [h2]
    linear_combination (∏ j ∈ Finset.range n, qn q (lam - ((a + n : ℕ) : ℤ) + n - j))
          * (∏ j ∈ Finset.range m, qn q (lam - ((a + n + m : ℕ) : ℤ) + m - j)) * h1
  · rw [if_neg h, smul_zero]
    split_ifs with h1
    · rw [map_smul, E_v, if_neg (by omega), smul_zero]
    · rw [map_zero]

/-- The scalar form of the relation between E^(n + 1) and F. -/
lemma scal (hq : q ≠ 0) (k n : ℕ) (a : ℤ) :
    gb q (k + 1) (n + 1) * qn q a - gb q k (n + 1) * qn q (a + n + 1) = qn q (a - k + n) * gb q k n := by
  have h1 : gb q (k + 1) (n + 1) = q ^ ((n : ℤ) + 1) * gb q k (n + 1) + q ^ ((n : ℤ) - k) * gb q k n := by simp only [gb]
  have h2 := pascal2 hq k n
  have h3 : gb q (k + 1) (n + 1) * br q a - gb q k (n + 1) * br q (a + n + 1) = br q (a - k + n) * gb q k n := by
    have e : gb q (k + 1) (n + 1) * br q a = q ^ a * gb q (k + 1) (n + 1) - q ^ (-a) * gb q (k + 1) (n + 1) := by unfold br; ring
    rw [e]
    nth_rewrite 1 [h1]
    rw [h2]
    unfold br
    rw [show a + n + 1 = a + ((n : ℤ) + 1) by ring, show -(a + ((n : ℤ) + 1)) = -a + -((n : ℤ) + 1) by ring,
      show a - k + n = a + ((n : ℤ) - k) by ring, show -(a + ((n : ℤ) - k)) = -a + ((k : ℤ) - n) by ring,
      zpow_add₀ hq a ((n : ℤ) + 1), zpow_add₀ hq (-a) (-((n : ℤ) + 1)), zpow_add₀ hq a ((n : ℤ) - k), zpow_add₀ hq (-a) ((k : ℤ) - n)]
    ring
  simp only [qn_eq]
  linear_combination h3 / (q - q⁻¹)

lemma rel_EF (hq : q ≠ 0) (lam : ℤ) (n : ℕ) :
    E q lam (n + 1) ∘ₗ F - F ∘ₗ E q lam (n + 1) = E q lam n ∘ₗ B q lam n := by
  refine op_ext fun k => ?_
  rw [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, F_v, E_v, E_v]
  have hB : B q lam n (v k) = qn q (lam - 2 * k + n) • v k := op_v _ _
  rw [hB, map_smul, E_v]
  by_cases h : n ≤ k
  · rw [if_pos (by omega), if_pos h, show k + 1 - (n + 1) = k - n by omega]
    have e1 : ∏ j ∈ Finset.range (n + 1), qn q (lam - ((k + 1 : ℕ) : ℤ) + ((n + 1 : ℕ) : ℤ) - j)
        = (∏ j ∈ Finset.range n, qn q (lam - k + n - j)) * qn q (lam - k) := by
      rw [Finset.prod_range_succ]
      congr 1
      · refine Finset.prod_congr rfl fun j _ => ?_
        congr 1; push_cast; ring
      · congr 1; push_cast; ring
    have e2 : ∏ j ∈ Finset.range (n + 1), qn q (lam - (k : ℤ) + ((n + 1 : ℕ) : ℤ) - j)
        = (∏ j ∈ Finset.range n, qn q (lam - k + n - j)) * qn q (lam - k + n + 1) := by
      rw [Finset.prod_range_succ']
      congr 1
      · refine Finset.prod_congr rfl fun j _ => ?_
        congr 1; push_cast; ring
      · congr 1; push_cast; ring
    have e3 := scal hq k n (lam - k)
    rw [show lam - (k : ℤ) - k + n = lam - 2 * k + n by ring] at e3
    rw [e1, e2]
    split_ifs with h1
    · rw [map_smul, F_v, show k - (n + 1) + 1 = k - n by omega, ← sub_smul, smul_smul]
      congr 1
      linear_combination (∏ j ∈ Finset.range n, qn q (lam - k + n - j)) * e3
    · have h2 : gb q k (n + 1) = 0 := gb_lt q (by omega)
      rw [h2] at e3
      rw [map_zero, sub_zero, smul_smul]
      congr 1
      linear_combination (∏ j ∈ Finset.range n, qn q (lam - k + n - j)) * e3
  · rw [if_neg (by omega), if_neg (by omega), if_neg h, map_zero, smul_zero, sub_zero]

lemma v_pow (k : ℕ) : v k = (F ^ k) (v 0) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ', Module.End.mul_apply, ← ih, F_v]

lemma rel_KF (hq : q ≠ 0) (lam : ℤ) : K q lam ∘ₗ F = q ^ (-2 : ℤ) • (F ∘ₗ K q lam) := by
  refine op_ext fun k => ?_
  have hK : ∀ k, K q lam (v k) = q ^ (lam - 2 * (k : ℤ)) • v k := fun k => op_v _ _
  rw [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.comp_apply, F_v, hK, hK, map_smul, F_v, smul_smul, ← zpow_add₀ hq]
  congr 2
  push_cast
  ring

lemma rel_KE (hq : q ≠ 0) (lam : ℤ) (n : ℕ) : K q lam ∘ₗ E q lam n = q ^ (2 * n) • (E q lam n ∘ₗ K q lam) := by
  refine op_ext fun k => ?_
  have hK : ∀ k, K q lam (v k) = q ^ (lam - 2 * (k : ℤ)) • v k := fun k => op_v _ _
  rw [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.comp_apply, hK, map_smul, E_v]
  split_ifs with h
  · rw [map_smul, hK, smul_smul, smul_smul, smul_smul]
    congr 1
    have : q ^ (lam - 2 * ((k - n : ℕ) : ℤ)) = q ^ (2 * n) * q ^ (lam - 2 * (k : ℤ)) := by
      rw [← zpow_natCast q (2 * n), ← zpow_add₀ hq]
      congr 1
      push_cast [Nat.cast_sub h]
      ring
    rw [this]
    ring
  · simp

/-- The submodule of vectors with zero coordinates up to r. -/
def Nn (r : ℤ) : Submodule ℂ M where
  carrier := {x | ∀ k : ℕ, (k : ℤ) ≤ r → x k = 0}
  add_mem' := fun {x y} hx hy k hk => by rw [Finsupp.add_apply, hx k hk, hy k hk, add_zero]
  zero_mem' := fun k _ => rfl
  smul_mem' := fun c x hx k hk => by rw [Finsupp.smul_apply, hx k hk, smul_zero]

lemma op_mem (f : ℕ → M) (W : Submodule ℂ M) (x : M) (h : ∀ k, x k ≠ 0 → f k ∈ W) : op f x ∈ W := by
  simp only [op, Finsupp.lsum_apply, Finsupp.sum]
  refine Submodule.sum_mem _ fun k hk => ?_
  exact W.smul_mem _ (h k (Finsupp.mem_support_iff.1 hk))

lemma v_mem {r : ℤ} {k : ℕ} (h : r < k) : v k ∈ Nn r := by
  intro j hj
  unfold v
  rw [Finsupp.single_apply, if_neg]
  rintro rfl
  omega

lemma sub_N (hq : q ≠ 0) (ho : orderOf (q ^ 2) = l) (hl : 2 ≤ l) (lam : ℤ) : IsSub q lam (Nn (lam % l)) := by
  have hl0 : (0 : ℤ) < l := by omega
  have e := Int.emod_add_mul_ediv lam l
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    refine op_mem _ _ _ fun k hk => v_mem ?_
    by_contra h
    exact hk (hx k (by push_cast at h; omega))
  · intro n x hx
    refine op_mem _ _ _ fun k hk => ?_
    split_ifs with hnk
    · by_cases h : lam % l < ((k - n : ℕ) : ℤ)
      · exact Submodule.smul_mem _ _ (v_mem h)
      · have h1 : lam % l < k := by
          by_contra h1
          exact hk (hx k (by omega))
        push_cast [Nat.cast_sub hnk] at h
        rw [prod_zero hq ho hl (lam - k) n (l * (lam / l)) (dvd_mul_right _ _) (by omega) (by omega), mul_zero, zero_smul]
        exact Submodule.zero_mem _
    · exact Submodule.zero_mem _
  · intro x hx k j hj
    rw [Finsupp.single_apply]
    split_ifs with h
    · subst h; exact hx _ hj
    · rfl

lemma max_N (hq : q ≠ 0) (ho : orderOf (q ^ 2) = l) (hl : 2 ≤ l) (lam : ℤ) (W : Submodule ℂ M) (hW : IsSub q lam W) (ht : W ≠ ⊤) :
    W ≤ Nn (lam % l) := by
  intro x hx k hk
  by_contra hne
  apply ht
  have hl0 : (0 : ℤ) < l := by omega
  have e := Int.emod_add_mul_ediv lam l
  have e2 := Int.emod_lt_of_pos lam hl0
  have h1 : v k ∈ W := by
    have h2 := W.smul_mem (x k)⁻¹ (hW.2.2 x hx k)
    rwa [Finsupp.smul_single, smul_eq_mul, inv_mul_cancel₀ hne] at h2
  have h0 : v 0 ∈ W := by
    have h2 := hW.2.1 k _ h1
    rw [E_v, if_pos le_rfl, gb_self, one_mul, Nat.sub_self] at h2
    refine (W.smul_mem_iff ?_).1 h2
    refine Finset.prod_ne_zero_iff.2 fun j hj h3 => ?_
    rw [qn_zero_iff hq ho hl] at h3
    have hj' := Finset.mem_range.1 hj
    obtain ⟨c, hc⟩ := h3
    have h4 : lam % l - j = l * (c - lam / l) := by rw [mul_sub]; omega
    have h5 : 0 < c - lam / l := by
      by_contra h5
      have : (l : ℤ) * (c - lam / l) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hl0.le (by omega)
      omega
    have h6 : (l : ℤ) * 1 ≤ l * (c - lam / l) := mul_le_mul_of_nonneg_left (by omega) hl0.le
    omega
  have hall : ∀ j, v j ∈ W := by
    intro j
    induction j with
    | zero => exact h0
    | succ j ih => rw [← F_v]; exact hW.1 _ ih
  rw [eq_top_iff]
  intro y _
  rw [← Finsupp.sum_single y]
  refine Submodule.sum_mem _ fun j _ => ?_
  have h7 := W.smul_mem (y j) (hall j)
  rwa [v, Finsupp.smul_single, smul_eq_mul, mul_one] at h7

end root

end OMA.P_arxiv_1810_09054

open OMA.P_arxiv_1810_09054 OMA.S_arxiv_1810_09054

theorem OMA.solution : type_of% @OMA.S_arxiv_1810_09054.main := by
  intro q l hq ho hl lam
  refine ⟨⟨?_, v_pow, rel_KF hq lam, rel_KE hq lam, rel_EE hq lam, rel_EF hq lam⟩, singular hq ho hl lam,
    Nn (lam % l), fun x => Iff.rfl, sub_N hq ho hl lam, ?_, max_N hq ho hl lam⟩
  · refine op_ext fun k => ?_
    rw [E_v, if_pos (Nat.zero_le _), gb_zero', Finset.prod_range_zero, mul_one, one_smul, Nat.sub_zero]
    rfl
  · intro h
    have h1 : v 0 ∈ Nn (lam % l) := by rw [h]; exact Submodule.mem_top
    have h2 := h1 0 (by have := Int.emod_nonneg lam (show (l : ℤ) ≠ 0 by omega); simpa using this)
    simp [v] at h2
