import OMAStatements.S_mo_339212

open OMA.S_mo_339212
open MvPolynomial Finset

namespace OMA.P_mo_339212

variable {k : Type} [Field k] {n : ℕ}

abbrev R (k : Type) [Field k] (n : ℕ) := MvPolynomial (Fin n) k

theorem sgn_sq (i : Fin n) (S : Finset (Fin n)) : (sgn i S : R k n) * sgn i S = 1 := by
  rw [sgn, ← pow_add, ← two_mul, pow_mul]; simp

theorem sgn_erase_self (i : Fin n) (S : Finset (Fin n)) :
    (sgn i (S.erase i) : R k n) = sgn i S := by
  rw [sgn, sgn]; congr 2
  ext j; simp only [mem_filter, mem_erase]
  exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨h.2.ne, h.1⟩, h.2⟩⟩

theorem sgn_insert_self (i : Fin n) (S : Finset (Fin n)) :
    (sgn i (insert i S) : R k n) = sgn i S := by
  rw [sgn, sgn]; congr 2
  ext j; simp only [mem_filter, mem_insert]
  exact ⟨fun h => ⟨h.1.resolve_left h.2.ne, h.2⟩, fun h => ⟨Or.inr h.1, h.2⟩⟩

theorem sgn_insert (i j : Fin n) (S : Finset (Fin n)) (hj : j ∉ S) :
    (sgn i (insert j S) : R k n) = (if j < i then -1 else 1) * sgn i S := by
  rw [sgn, sgn, filter_insert]
  by_cases h : j < i
  · rw [if_pos h, if_pos h, card_insert_of_notMem (by simp [hj]), pow_succ, mul_comm]
  · rw [if_neg h, if_neg h, one_mul]

theorem sgn_erase (i j : Fin n) (S : Finset (Fin n)) (hj : j ∈ S) :
    (sgn i (S.erase j) : R k n) = (if j < i then -1 else 1) * sgn i S := by
  have h := sgn_insert (k := k) i j (S.erase j) (notMem_erase j S)
  rw [insert_erase hj] at h
  rw [h, ← mul_assoc]
  by_cases h : j < i <;> simp [h]

theorem swap_sign {i j : Fin n} (h : i ≠ j) :
    ((if j < i then -1 else 1 : R k n)) = - (if i < j then -1 else 1) := by
  rcases lt_or_gt_of_ne h with h | h
  · simp [h, h.le.not_gt]
  · simp [h, h.le.not_gt]

theorem wedge_apply (i : Fin n) (w : Form k n) (S : Finset (Fin n)) :
    wedge i w S = if i ∈ S then sgn i S * w (S.erase i) else 0 := rfl

theorem contr_apply (i : Fin n) (w : Form k n) (S : Finset (Fin n)) :
    contr i w S = if i ∈ S then 0 else sgn i S * w (insert i S) := rfl

theorem diff_apply (i : Fin n) (w : Form k n) (S : Finset (Fin n)) :
    diff i w S = pderiv i (w S) := rfl

theorem wedge_wedge (i j : Fin n) (w : Form k n) : wedge i (wedge j w) = - wedge j (wedge i w) := by
  funext S
  change _ = - wedge j (wedge i w) S
  by_cases hij : i = j
  · subst hij; simp [wedge_apply]
  simp only [wedge_apply, mem_erase]
  by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;> simp only [hi, hj, hij, Ne.symm hij, ne_eq,
    not_false_eq_true, and_self, and_true, and_false, if_true, if_false, mul_zero, neg_zero]
  rw [sgn_erase j i S hi, sgn_erase i j S hj, erase_right_comm, swap_sign hij]
  ring

theorem contr_wedge (i j : Fin n) (w : Form k n) :
    contr i (wedge j w) + wedge j (contr i w) = if i = j then w else 0 := by
  funext S
  change contr i (wedge j w) S + wedge j (contr i w) S = _
  simp only [contr_apply, wedge_apply]
  by_cases hij : i = j
  · subst hij
    by_cases hi : i ∈ S
    · have h1 : i ∉ S.erase i := notMem_erase i S
      simp only [hi, h1, if_true, if_false, zero_add, insert_erase hi, sgn_erase_self]
      rw [← mul_assoc, sgn_sq, one_mul]
    · have h1 : i ∈ insert i S := mem_insert_self i S
      simp only [hi, h1, if_true, if_false, add_zero, erase_insert hi, sgn_insert_self]
      rw [← mul_assoc, sgn_sq, one_mul]
  · have hji := Ne.symm hij
    rw [if_neg hij]
    by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;>
      simp only [hi, hj, hij, hji, mem_insert, mem_erase, ne_eq, not_false_eq_true, and_self, and_true,
        and_false, or_self, or_true, or_false, false_or, if_true, if_false, mul_zero, add_zero, Pi.zero_apply]
    rw [sgn_insert j i S hi, sgn_erase i j S hj, erase_insert_of_ne hij, swap_sign hij]
    ring

theorem diff_wedge (i j : Fin n) (w : Form k n) : diff i (wedge j w) = wedge j (diff i w) := by
  funext S
  simp only [diff_apply, wedge_apply]
  by_cases h : j ∈ S
  · simp only [h, if_true, sgn]
    rw [Derivation.leibniz, Derivation.leibniz_pow]
    simp
  · simp [h]

theorem diff_contr (i j : Fin n) (w : Form k n) : diff i (contr j w) = contr j (diff i w) := by
  funext S
  simp only [diff_apply, contr_apply]
  by_cases h : j ∈ S
  · simp [h]
  · simp only [h, if_false, sgn]
    rw [Derivation.leibniz, Derivation.leibniz_pow]
    simp

theorem diff_smul (i : Fin n) (f : R k n) (w : Form k n) :
    diff i (f • w) = f • diff i w + pderiv i f • w := by
  funext S
  simp only [diff_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  rw [Derivation.leibniz]; simp only [smul_eq_mul]; ring

theorem diff_diff (i j : Fin n) (w : Form k n) : diff i (diff j w) = diff j (diff i w) := by
  funext S
  change pderiv i (pderiv j (w S)) = pderiv j (pderiv i (w S))
  by_cases h : i = j
  · rw [h]
  ext m
  simp only [coeff_pderiv, Finsupp.add_apply, Finsupp.single_apply, h, Ne.symm h, if_false, add_zero]
  rw [add_right_comm]; ring

theorem d_apply (w : Form k n) : d w = ∑ i, wedge i (diff i w) := by
  simp [d, LinearMap.sum_apply]

theorem d_d [CharZero k] (w : Form k n) : d (d w) = 0 := by
  have h : d (d w) = ∑ i, ∑ j, wedge i (wedge j (diff i (diff j w))) := by
    rw [d_apply]
    refine sum_congr rfl fun i _ => ?_
    rw [d_apply, map_sum, map_sum]
    exact sum_congr rfl fun j _ => by rw [diff_wedge]
  have h2 : d (d w) = - d (d w) := by
    conv_lhs => rw [h, sum_comm]
    rw [h, ← sum_neg_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun j _ => by rw [wedge_wedge, diff_diff]
  funext S
  have h3 : d (d w) S = - d (d w) S := congrFun h2 S
  have h4 : (2 : R k n) * d (d w) S = 0 := by rw [two_mul]; nth_rewrite 1 [h3]; simp
  exact (mul_eq_zero.1 h4).resolve_left two_ne_zero

theorem lie_single (c : Fin n) (f : R k n) (w : Form k n) :
    lie (Pi.single c f) w = f • diff c w + ∑ j, pderiv j f • wedge j (contr c w) := by
  have hX : ∀ v : Form k n, contrX (Pi.single c f) v = f • contr c v := by
    intro v
    rw [contrX, LinearMap.sum_apply, sum_eq_single c]
    · simp
    · intro b _ hb; simp [hb]
    · simp
  have h1 : lie (Pi.single c f) w = d (f • contr c w) + f • contr c (d w) := by
    rw [← hX, ← hX]; rfl
  rw [h1, d_apply, d_apply, map_sum, smul_sum, ← sum_add_distrib]
  have h2 : ∀ j, wedge j (diff j (f • contr c w)) + f • contr c (wedge j (diff j w)) =
      f • (if c = j then diff j w else 0) + pderiv j f • wedge j (contr c w) := by
    intro j
    rw [diff_smul, map_add, map_smul, map_smul, diff_contr, ← contr_wedge c j (diff j w), smul_add]
    abel
  rw [sum_congr rfl fun j _ => h2 j, sum_add_distrib]
  congr 1
  rw [← smul_sum]; simp

theorem lie_d [CharZero k] (X : Fin n → R k n) (w : Form k n) : lie X (d w) = d (lie X w) := by
  change d (contrX X (d w)) + contrX X (d (d w)) = d (d (contrX X w) + contrX X (d w))
  rw [d_d, map_zero, add_zero, map_add, d_d, zero_add]

/-! ### Basis forms -/

/-- The form with coefficient x^m at S. -/
noncomputable def B (m : Fin n →₀ ℕ) (S : Finset (Fin n)) : Form k n :=
  Pi.single S (monomial m 1)

theorem B_apply (m : Fin n →₀ ℕ) (S T : Finset (Fin n)) :
    (B m S : Form k n) T = if T = S then monomial m 1 else 0 := by
  rw [B, Pi.single_apply]

theorem ext_B {T U : Form k n →ₗ[k] Form k n} (h : ∀ m S, T (B m S) = U (B m S)) : T = U := by
  refine LinearMap.pi_ext' fun S => ?_
  refine MvPolynomial.linearMap_ext fun m => LinearMap.ext_ring ?_
  exact h m S

theorem wedge_B (i : Fin n) (m : Fin n →₀ ℕ) (S : Finset (Fin n)) (h : i ∉ S) :
    wedge i (B m S : Form k n) = (sgn i S : R k n) • B m (insert i S) := by
  funext T
  rw [wedge_apply, Pi.smul_apply, B_apply, B_apply, smul_eq_mul]
  by_cases hT : T = insert i S
  · subst hT; simp [erase_insert h, sgn_insert_self]
  · rw [if_neg hT, mul_zero]
    by_cases hi : i ∈ T
    · have : T.erase i ≠ S := fun e => hT (by rw [← e, insert_erase hi])
      simp [this]
    · simp [hi]

theorem wedge_B' (i : Fin n) (m : Fin n →₀ ℕ) (S : Finset (Fin n)) (h : i ∈ S) :
    wedge i (B m S : Form k n) = 0 := by
  funext T
  rw [wedge_apply, B_apply]
  by_cases hi : i ∈ T
  · have : T.erase i ≠ S := fun e => notMem_erase i T (e ▸ h)
    simp [this]
  · simp [hi]

theorem contr_B (i : Fin n) (m : Fin n →₀ ℕ) (S : Finset (Fin n)) (h : i ∈ S) :
    contr i (B m S : Form k n) = (sgn i S : R k n) • B m (S.erase i) := by
  funext T
  rw [contr_apply, Pi.smul_apply, B_apply, B_apply, smul_eq_mul]
  by_cases hT : T = S.erase i
  · subst hT; simp [insert_erase h, sgn_erase_self]
  · rw [if_neg hT, mul_zero]
    by_cases hi : i ∈ T
    · simp [hi]
    · have : insert i T ≠ S := fun e => hT (by rw [← e, erase_insert hi])
      simp [this]

theorem contr_B' (i : Fin n) (m : Fin n →₀ ℕ) (S : Finset (Fin n)) (h : i ∉ S) :
    contr i (B m S : Form k n) = 0 := by
  funext T
  rw [contr_apply, B_apply]
  have : insert i T ≠ S := fun e => h (e ▸ mem_insert_self i T)
  simp [this]

theorem diff_B (i : Fin n) (m : Fin n →₀ ℕ) (S : Finset (Fin n)) :
    diff i (B m S : Form k n) = (m i : k) • B (m - Finsupp.single i 1) S := by
  funext T
  rw [diff_apply, Pi.smul_apply, B_apply, B_apply]
  by_cases h : T = S
  · simp [h, pderiv_monomial, smul_monomial]
  · simp [h]

theorem X_B (i : Fin n) (m : Fin n →₀ ℕ) (S : Finset (Fin n)) :
    (X i : R k n) • (B m S : Form k n) = B (m + Finsupp.single i 1) S := by
  funext T
  rw [Pi.smul_apply, B_apply, B_apply, smul_eq_mul]
  by_cases h : T = S
  · simp [h, X, monomial_mul, add_comm]
  · simp [h]

/-- The Lie derivative along x_a times the c-th coordinate field. -/
theorem lie_lin (a c : Fin n) (w : Form k n) :
    lie (Pi.single c (X a)) w = (X a : R k n) • diff c w + wedge a (contr c w) := by
  rw [lie_single]
  congr 1
  rw [sum_eq_single a]
  · simp
  · intro b _ hb; rw [pderiv_X_of_ne hb.symm, zero_smul]
  · simp

theorem lie_const (c : Fin n) (w : Form k n) : lie (Pi.single c 1) w = diff c w := by
  rw [lie_single]; simp

theorem affine_lin (a c : Fin n) : Affine (Pi.single c (X a) : Fin n → R k n) := by
  intro i
  by_cases h : i = c
  · subst h; simp [totalDegree_X]
  · simp [h]

theorem affine_const (c : Fin n) : Affine (Pi.single c 1 : Fin n → R k n) := by
  intro i
  by_cases h : i = c
  · subst h; simp
  · simp [h]

/-! ### Degrees -/

theorem proj_apply (r : ℕ) (w : Form k n) (S : Finset (Fin n)) :
    proj r w S = if S.card = r then w S else 0 := rfl

theorem proj_B (r : ℕ) (m : Fin n →₀ ℕ) (S : Finset (Fin n)) :
    proj r (B m S : Form k n) = if S.card = r then B m S else 0 := by
  funext T
  rw [proj_apply]
  by_cases h : S.card = r
  · rw [if_pos h, B_apply]
    by_cases hT : T = S
    · subst hT; simp [h]
    · simp [hT]
  · rw [if_neg h, B_apply]
    by_cases hT : T = S
    · subst hT; simp [h]
    · simp [hT]

theorem proj_wedge (r : ℕ) (i : Fin n) (w : Form k n) :
    proj (r + 1) (wedge i w) = wedge i (proj r w) := by
  funext S
  simp only [proj_apply, wedge_apply]
  by_cases h : i ∈ S
  · have h1 : (S.erase i).card = r ↔ S.card = r + 1 := by
      rw [← card_erase_add_one h]; omega
    simp only [h, if_true, h1]
    split_ifs <;> simp
  · simp [h]

theorem proj_contr (r : ℕ) (i : Fin n) (w : Form k n) :
    proj r (contr i w) = contr i (proj (r + 1) w) := by
  funext S
  simp only [proj_apply, contr_apply]
  by_cases h : i ∈ S
  · simp [h]
  · have h1 : (insert i S).card = r + 1 ↔ S.card = r := by
      rw [card_insert_of_notMem h]; omega
    simp only [h, if_false, h1]
    split_ifs <;> simp

theorem proj_diff (r : ℕ) (i : Fin n) (w : Form k n) : proj r (diff i w) = diff i (proj r w) := by
  funext S
  simp only [proj_apply, diff_apply]
  split_ifs <;> simp

theorem proj_d (r : ℕ) (w : Form k n) : proj (r + 1) (d w) = d (proj r w) := by
  rw [d_apply, d_apply, map_sum]
  exact sum_congr rfl fun i _ => by rw [proj_wedge, proj_diff]

theorem proj_smul (r : ℕ) (f : R k n) (w : Form k n) : proj r (f • w) = f • proj r w := by
  funext S
  simp only [proj_apply, Pi.smul_apply]
  split_ifs <;> simp

theorem proj_contrX (r : ℕ) (Y : Fin n → R k n) (w : Form k n) :
    proj r (contrX Y w) = contrX Y (proj (r + 1) w) := by
  simp only [contrX, LinearMap.sum_apply, LinearMap.smul_apply, map_sum]
  exact sum_congr rfl fun i _ => by rw [proj_smul, proj_contr]

theorem proj_zero_d (w : Form k n) : proj 0 (d w) = 0 := by
  rw [d_apply, map_sum]
  refine sum_eq_zero fun i _ => ?_
  funext S
  rw [proj_apply, wedge_apply]
  by_cases h : i ∈ S
  · have : S.card ≠ 0 := card_ne_zero_of_mem h
    simp [this]
  · simp [h]

theorem d_proj_n (w : Form k n) : d (proj n w) = 0 := by
  rw [← proj_d]
  funext S
  rw [proj_apply, if_neg]; · rfl
  have := card_le_univ S
  simp at this; omega

theorem proj_lie (r : ℕ) (Y : Fin n → R k n) (w : Form k n) :
    proj r (lie Y w) = lie Y (proj r w) := by
  change proj r (d (contrX Y w) + contrX Y (d w)) = d (contrX Y (proj r w)) + contrX Y (d (proj r w))
  rw [map_add, proj_contrX, proj_d]
  congr 1
  cases r with
  | zero =>
    rw [proj_zero_d]
    have : contrX Y (proj 0 w) = 0 := by
      simp only [contrX, LinearMap.sum_apply, LinearMap.smul_apply]
      refine sum_eq_zero fun i _ => ?_
      have : contr i (proj 0 w) = 0 := by
        funext S
        rw [contr_apply]
        split_ifs
        · rfl
        · rw [proj_apply, if_neg (card_ne_zero_of_mem (mem_insert_self i S)), mul_zero]; rfl
      rw [this, smul_zero]
    rw [this, map_zero]
  | succ r => rw [proj_d, proj_contrX]

theorem comb_apply (a b : ℕ → k) (w : Form k n) :
    comb a b w = ∑ r ∈ range (n + 1), (a r • proj r w + b r • d (proj r w)) := by
  simp [comb, LinearMap.sum_apply]

theorem comb_lie [CharZero k] (a b : ℕ → k) (Y : Fin n → R k n) (w : Form k n) :
    comb a b (lie Y w) = lie Y (comb a b w) := by
  rw [comb_apply, comb_apply, map_sum]
  refine sum_congr rfl fun r _ => ?_
  rw [map_add, map_smul, map_smul, lie_d, proj_lie]

theorem comb_B (a b : ℕ → k) (m : Fin n →₀ ℕ) (S : Finset (Fin n)) :
    comb a b (B m S : Form k n) = a S.card • B m S + b S.card • d (B m S) := by
  rw [comb_apply, sum_eq_single S.card]
  · rw [proj_B, if_pos rfl]
  · intro r _ hr; rw [proj_B, if_neg hr.symm]; simp
  · intro h
    have := card_le_univ S
    simp at this h; omega

/-! ### Weights -/

theorem const_of_pderiv [CharZero k] (p : R k n) (h : ∀ i, pderiv i p = 0) :
    p = monomial 0 (coeff 0 p) := by
  ext m
  rw [coeff_monomial]
  by_cases hm : 0 = m
  · rw [if_pos hm, ← hm]
  · rw [if_neg hm]
    obtain ⟨i, hi⟩ : ∃ i, m i ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact hm (Finsupp.ext fun i => (hcon i).symm)
    have h1 := congrArg (coeff (m - Finsupp.single i 1)) (h i)
    have h2 : m - Finsupp.single i 1 + Finsupp.single i 1 = m :=
      tsub_add_cancel_of_le (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hi))
    rw [coeff_pderiv, h2, coeff_zero] at h1
    refine (mul_eq_zero.1 h1).resolve_right ?_
    exact Nat.cast_add_one_ne_zero _

def ind (S : Finset (Fin n)) (a : Fin n) : ℕ := if a ∈ S then 1 else 0

theorem wedge_contr_self (a : Fin n) (w : Form k n) (T : Finset (Fin n)) :
    wedge a (contr a w) T = (ind T a : k) • w T := by
  rw [wedge_apply, contr_apply, ind]
  by_cases h : a ∈ T
  · simp only [h, notMem_erase, if_true, if_false, insert_erase h, sgn_erase_self]
    rw [← mul_assoc, sgn_sq]; simp
  · simp [h]

theorem lin_B (a : Fin n) (m : Fin n →₀ ℕ) (S : Finset (Fin n)) :
    (X a : R k n) • diff a (B m S : Form k n) + wedge a (contr a (B m S)) =
      ((m a + ind S a : ℕ) : k) • B m S := by
  have h1 : wedge a (contr a (B m S : Form k n)) = (ind S a : k) • B m S := by
    funext T
    rw [wedge_contr_self, Pi.smul_apply, B_apply]
    by_cases h : T = S
    · rw [h]
    · simp [h]
  rw [h1, diff_B, smul_comm, X_B, Nat.cast_add, add_smul]
  congr 1
  by_cases h : m a = 0
  · simp [h]
  · rw [tsub_add_cancel_of_le (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 h))]

/-- Commutation with affine vector fields, in terms of basic operators. -/
structure Comm (T : Form k n →ₗ[k] Form k n) : Prop where
  dif : ∀ c w, T (diff c w) = diff c (T w)
  lin : ∀ a c w, T ((X a : R k n) • diff c w + wedge a (contr c w)) =
    (X a : R k n) • diff c (T w) + wedge a (contr c (T w))

theorem comm_of (T : Form k n →ₗ[k] Form k n)
    (h : ∀ Y, Affine Y → T ∘ₗ lie Y = lie Y ∘ₗ T) : Comm T := by
  constructor
  · intro c w
    have := LinearMap.congr_fun (h _ (affine_const c)) w
    simpa only [LinearMap.comp_apply, lie_const] using this
  · intro a c w
    have := LinearMap.congr_fun (h _ (affine_lin a c)) w
    simpa only [LinearMap.comp_apply, lie_lin] using this

theorem Comm.sub_comb [CharZero k] {T : Form k n →ₗ[k] Form k n} (h : Comm T) (a b : ℕ → k) :
    Comm (T - comb a b) := by
  constructor
  · intro c w
    rw [LinearMap.sub_apply, LinearMap.sub_apply, h.dif, map_sub, ← lie_const c w, comb_lie, lie_const]
  · intro x c w
    rw [LinearMap.sub_apply, h.lin, ← lie_lin, ← lie_lin, comb_lie, ← map_sub, lie_lin,
      LinearMap.sub_apply]

theorem weight [CharZero k] {T : Form k n →ₗ[k] Form k n} (h : Comm T) (m : Fin n →₀ ℕ)
    (S : Finset (Fin n)) (hk : ∀ c, T (diff c (B m S)) = 0) :
    (∃ U, (∀ a, m a + ind S a = ind U a) ∧ ∃ c : k, T (B m S) = c • B 0 U) ∨ T (B m S) = 0 := by
  by_cases h0 : T (B m S) = 0
  · exact Or.inr h0
  left
  have hd : ∀ c, diff c (T (B m S)) = 0 := fun c => by rw [← h.dif]; exact hk c
  have hw : ∀ a U, ((m a + ind S a : ℕ) : k) • T (B m S) U = (ind U a : k) • T (B m S) U := by
    intro a U
    have h1 := h.lin a a (B m S)
    rw [lin_B, map_smul, hd, smul_zero, zero_add] at h1
    have h2 := congrFun h1 U
    rwa [wedge_contr_self] at h2
  have hw' : ∀ U, T (B m S) U ≠ 0 → ∀ a, m a + ind S a = ind U a := by
    intro U hU a
    have h1 := hw a U
    rw [← sub_eq_zero, ← sub_smul] at h1
    have h2 := (smul_eq_zero.1 h1).resolve_right hU
    exact_mod_cast sub_eq_zero.1 h2
  obtain ⟨U, hU⟩ : ∃ U, T (B m S) U ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact h0 (funext hcon)
  refine ⟨U, hw' U hU, coeff 0 (T (B m S) U), ?_⟩
  funext V
  rw [Pi.smul_apply, B_apply]
  by_cases hV : V = U
  · subst hV
    rw [if_pos rfl, smul_monomial, smul_eq_mul, mul_one]
    exact const_of_pderiv _ fun i => congrFun (hd i) V
  · rw [if_neg hV, smul_zero]
    by_contra hne
    apply hV
    ext a
    have h1 := (hw' V hne a).symm.trans (hw' U hU a)
    simp only [ind] at h1
    by_cases h2 : a ∈ V <;> by_cases h3 : a ∈ U <;> simp_all

theorem B_ne (m : Fin n →₀ ℕ) (S : Finset (Fin n)) : (B m S : Form k n) ≠ 0 := by
  intro h
  have := congrFun h S
  rw [B_apply, if_pos rfl] at this
  exact one_ne_zero (monomial_eq_zero.1 this)

theorem wedge_ne (j : Fin n) (S : Finset (Fin n)) (hj : j ∉ S) :
    wedge j (B 0 S : Form k n) ≠ 0 := by
  intro h
  rw [wedge_B j 0 S hj] at h
  have h1 := congrArg (fun w => (sgn j S : R k n) • w) h
  simp only [smul_smul, sgn_sq, one_smul, smul_zero] at h1
  exact B_ne _ _ h1

def sk (i : Fin n) (S : Finset (Fin n)) : k := (-1) ^ (S.filter (· < i)).card

theorem sk_sq (i : Fin n) (S : Finset (Fin n)) : (sk i S : k) * sk i S = 1 := by
  rw [sk, ← pow_add, ← two_mul, pow_mul]; simp

theorem sgn_smul (i : Fin n) (S : Finset (Fin n)) (w : Form k n) :
    (sgn i S : R k n) • w = (sk i S : k) • w := by
  have : (sgn i S : R k n) = algebraMap k _ (sk i S) := by simp [sgn, sk]
  rw [this, algebraMap_smul]

theorem exch (m : Fin n →₀ ℕ) (S : Finset (Fin n)) (i j : Fin n) (hi : i ∈ S) (hj : j ∉ S) :
    ∃ u : k, u ≠ 0 ∧ wedge j (contr i (B m S : Form k n)) = u • B m (insert j (S.erase i)) := by
  refine ⟨sk i S * sk j (S.erase i), ?_, ?_⟩
  · intro h
    rcases mul_eq_zero.1 h with h | h
    · have := sk_sq (k := k) i S; rw [h] at this; simp at this
    · have := sk_sq (k := k) j (S.erase i); rw [h] at this; simp at this
  · rw [contr_B i m S hi, map_smul, wedge_B j m _ (fun h => hj (mem_of_mem_erase h)), sgn_smul,
      sgn_smul, smul_smul]

theorem conn (f : Finset (Fin n) → k)
    (h : ∀ S i j, i ∈ S → j ∉ S → f S = f (insert j (S.erase i))) :
    ∀ (N : ℕ) (S U : Finset (Fin n)), (S \ U).card = N → S.card = U.card → f S = f U := by
  intro N
  induction N with
  | zero =>
    intro S U h0 hc
    rw [card_eq_zero, sdiff_eq_empty_iff_subset] at h0
    rw [eq_of_subset_of_card_le h0 hc.ge]
  | succ N ih =>
    intro S U hN hc
    obtain ⟨i, hi⟩ : (S \ U).Nonempty := card_pos.1 (by omega)
    obtain ⟨j, hj⟩ : (U \ S).Nonempty := by
      refine card_pos.1 ?_
      have := card_sdiff_add_card_inter S U
      have := card_sdiff_add_card_inter U S
      rw [inter_comm] at this
      omega
    rw [mem_sdiff] at hi hj
    rw [h S i j hi.1 hj.2]
    refine ih _ _ ?_ ?_
    · have : insert j (S.erase i) \ U = (S \ U).erase i := by
        ext x
        simp only [mem_sdiff, mem_insert, mem_erase]
        constructor
        · rintro ⟨rfl | h1, h2⟩
          · exact absurd hj.1 h2
          · exact ⟨h1.1, h1.2, h2⟩
        · rintro ⟨h1, h2, h3⟩
          exact ⟨Or.inr ⟨h1, h2⟩, h3⟩
      rw [this, card_erase_of_mem (mem_sdiff.2 hi), hN]; rfl
    · rw [card_insert_of_notMem (fun h => hj.2 (mem_of_mem_erase h)), card_erase_add_one hi.1, hc]

theorem by_card (f : Finset (Fin n) → k)
    (h : ∀ S i j, i ∈ S → j ∉ S → f S = f (insert j (S.erase i))) :
    ∃ a : ℕ → k, ∀ S : Finset (Fin n), a S.card = f S := by
  classical
  refine ⟨fun r => if h : ∃ S : Finset (Fin n), S.card = r then f h.choose else 0, fun S => ?_⟩
  have h1 : ∃ U : Finset (Fin n), U.card = S.card := ⟨S, rfl⟩
  simp only [dif_pos h1]
  exact conn f h _ _ _ rfl h1.choose_spec

theorem wedge_k (i : Fin n) (c : k) (w : Form k n) : wedge i (c • w) = c • wedge i w :=
  LinearMap.map_smul_of_tower _ c w

theorem contr_k (i : Fin n) (c : k) (w : Form k n) : contr i (c • w) = c • contr i w :=
  LinearMap.map_smul_of_tower _ c w

theorem diff_B0 (c : Fin n) (S : Finset (Fin n)) : diff c (B 0 S : Form k n) = 0 := by
  rw [diff_B]; simp

theorem d_B0 (S : Finset (Fin n)) : d (B 0 S : Form k n) = 0 := by
  rw [d_apply]; exact sum_eq_zero fun i _ => by rw [diff_B0, map_zero]

theorem diff_B1 (c j : Fin n) (S : Finset (Fin n)) :
    diff c (B (Finsupp.single j 1) S : Form k n) = if c = j then B 0 S else 0 := by
  rw [diff_B]
  by_cases h : c = j
  · subst h; simp
  · simp [h, Finsupp.single_apply, Ne.symm h]

theorem d_B1 (j : Fin n) (S : Finset (Fin n)) :
    d (B (Finsupp.single j 1) S : Form k n) = wedge j (B 0 S) := by
  rw [d_apply, sum_eq_single j]
  · rw [diff_B1, if_pos rfl]
  · intro i _ h; rw [diff_B1, if_neg h, map_zero]
  · simp

section classify
variable [CharZero k]

theorem step_a {T : Form k n →ₗ[k] Form k n} (h : Comm T) :
    ∃ a : ℕ → k, ∀ S, T (B 0 S) = a S.card • B 0 S := by
  have h1 : ∀ S, ∃ c : k, T (B 0 S) = c • B 0 S := by
    intro S
    rcases weight h 0 S fun c => by rw [diff_B0, map_zero] with ⟨U, hU, c, hc⟩ | h0
    · have : U = S := by
        ext a
        have := hU a
        simp only [ind, Finsupp.coe_zero, Pi.zero_apply, zero_add] at this
        by_cases h2 : a ∈ S <;> by_cases h3 : a ∈ U <;> simp_all
      exact ⟨c, by rw [hc, this]⟩
    · exact ⟨0, by rw [h0, zero_smul]⟩
  choose f hf using h1
  obtain ⟨a, ha⟩ := by_card f fun S i j hi hj => by
    obtain ⟨u, hu, hu'⟩ := exch (k := k) 0 S i j hi hj
    have h2 := h.lin j i (B 0 S)
    rw [diff_B0, smul_zero, zero_add, hu', map_smul, hf, hf, map_smul, diff_B0, smul_zero, smul_zero,
      zero_add, contr_k, wedge_k, hu', smul_smul, smul_smul, ← sub_eq_zero, ← sub_smul] at h2
    have h3 := (smul_eq_zero.1 h2).resolve_right (B_ne _ _)
    have h4 : u * (f (insert j (S.erase i)) - f S) = 0 := by rw [← h3]; ring
    exact (sub_eq_zero.1 ((mul_eq_zero.1 h4).resolve_left hu)).symm
  exact ⟨a, fun S => by rw [ha, hf]⟩

theorem step_b {T : Form k n →ₗ[k] Form k n} (h : Comm T) (h0 : ∀ S, T (B 0 S) = 0) :
    ∃ b : ℕ → k, ∀ j S, T (B (Finsupp.single j 1) S) = b S.card • wedge j (B 0 S) := by
  classical
  have hk : ∀ j S c, T (diff c (B (Finsupp.single j 1) S)) = 0 := by
    intro j S c
    rw [diff_B1]
    split_ifs
    · exact h0 S
    · exact map_zero T
  have hin : ∀ j S, j ∈ S → T (B (Finsupp.single j 1) S) = 0 := by
    intro j S hj
    rcases weight h _ S (hk j S) with ⟨U, hU, -⟩ | h1
    · have := hU j
      simp only [ind, hj, Finsupp.single_eq_same, if_true] at this
      split_ifs at this <;> omega
    · exact h1
  have h1 : ∀ j S, ∃ c : k, j ∉ S → T (B (Finsupp.single j 1) S) = c • wedge j (B 0 S) := by
    intro j S
    by_cases hj : j ∈ S
    · exact ⟨0, fun h => absurd hj h⟩
    rcases weight h _ S (hk j S) with ⟨U, hU, c, hc⟩ | h1
    · have : U = insert j S := by
        ext a
        have := hU a
        simp only [ind, Finsupp.single_apply] at this
        rw [mem_insert]
        by_cases h1 : j = a
        · subst h1
          simp only [hj, if_true, if_false] at this
          by_cases h3 : j ∈ U
          · simp [h3]
          · simp [h3] at this
        · by_cases h2 : a ∈ S <;> by_cases h3 : a ∈ U <;> simp_all [Ne.symm h1]
      refine ⟨c * sk j S, fun _ => ?_⟩
      rw [hc, this, wedge_B j 0 S hj, sgn_smul, smul_smul, mul_assoc, sk_sq, mul_one]
    · exact ⟨0, fun _ => by rw [h1, zero_smul]⟩
  choose β hβ using h1
  have hcw : ∀ j S, j ∉ S → contr j (wedge j (B 0 S : Form k n)) = B 0 S := by
    intro j S hj
    have := contr_wedge j j (B 0 S : Form k n)
    rwa [contr_B' j 0 S hj, map_zero, add_zero, if_pos rfl] at this
  have b1 : ∀ S j l, j ∉ S → l ∉ S → β j S = β l S := by
    intro S j l hj hl
    have h2 := h.lin l j (B (Finsupp.single j 1) S)
    rw [diff_B1, if_pos rfl, X_B, zero_add, contr_B' j _ S hj, map_zero, add_zero, hβ l S hl,
      ← h.dif, hk, smul_zero, zero_add, hβ j S hj, contr_k, wedge_k, hcw j S hj, ← sub_eq_zero,
      ← sub_smul] at h2
    exact (sub_eq_zero.1 ((smul_eq_zero.1 h2).resolve_right (wedge_ne l S hl))).symm
  have b2 : ∀ S i j, i ∈ S → j ∉ S → β j S = β i (insert j (S.erase i)) := by
    intro S i j hi hj
    have hij : i ≠ j := fun e => hj (e ▸ hi)
    have hi' : i ∉ insert j (S.erase i) := by simp [hij]
    obtain ⟨u, hu, hu'⟩ := exch (k := k) (Finsupp.single i 1) S i j hi hj
    have hu0 : wedge j (contr i (B 0 S : Form k n)) = u • B 0 (insert j (S.erase i)) := by
      have e1 := congrArg (diff i) hu'
      rwa [diff_wedge, diff_contr, map_smul, diff_B1, diff_B1, if_pos rfl, if_pos rfl] at e1
    have h2 := h.lin j i (B (Finsupp.single i 1) S)
    rw [diff_B1, if_pos rfl, X_B, zero_add, hu', hin i S hi, map_zero, map_zero, map_zero, smul_zero,
      add_zero, map_add, map_smul, hβ j S hj, hβ i _ hi', smul_comm, ← wedge_k i u,
      ← hu0, wedge_wedge] at h2
    have h3 : wedge i (contr i (B 0 S : Form k n)) = B 0 S := by
      have := contr_wedge i i (B 0 S : Form k n)
      rwa [wedge_B' i 0 S hi, map_zero, zero_add, if_pos rfl] at this
    rw [h3, smul_neg, ← sub_eq_add_neg, ← sub_smul] at h2
    exact sub_eq_zero.1 ((smul_eq_zero.1 h2).resolve_right (wedge_ne j S hj))
  let F : Finset (Fin n) → k := fun S => if h : ∃ j, j ∉ S then β h.choose S else 0
  have hF : ∀ S j, j ∉ S → F S = β j S := by
    intro S j hj
    have h1 : ∃ j, j ∉ S := ⟨j, hj⟩
    simp only [F, dif_pos h1]
    exact b1 S _ _ h1.choose_spec hj
  obtain ⟨b, hb⟩ := by_card F fun S i j hi hj => by
    have hij : i ≠ j := fun e => hj (e ▸ hi)
    rw [hF S j hj, hF _ i (by simp [hij])]
    exact b2 S i j hi hj
  refine ⟨b, fun j S => ?_⟩
  by_cases hj : j ∈ S
  · rw [hin j S hj, wedge_B' j 0 S hj, smul_zero]
  · rw [hb, hF S j hj, hβ j S hj]

theorem step_c {T : Form k n →ₗ[k] Form k n} (h : Comm T) (h0 : ∀ S, T (B 0 S) = 0)
    (h1 : ∀ j S, T (B (Finsupp.single j 1) S) = 0) :
    ∀ (N : ℕ) (m : Fin n →₀ ℕ) (S : Finset (Fin n)), m.degree = N → T (B m S) = 0 := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    have hk : ∀ (m : Fin n →₀ ℕ) (S : Finset (Fin n)), m.degree = N →
        ∀ c, T (diff c (B m S)) = 0 := by
      intro m S hm c
      rw [diff_B, map_smul]
      by_cases hc : m c = 0
      · simp [hc]
      · have h2 : m - Finsupp.single c 1 + Finsupp.single c 1 = m :=
          tsub_add_cancel_of_le (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hc))
        have h3 := congrArg Finsupp.degree h2
        rw [map_add, Finsupp.degree_single] at h3
        rw [ih _ (by omega) _ S rfl, smul_zero]
    intro m S hm
    by_cases hm0 : m = 0
    · rw [hm0]; exact h0 S
    obtain ⟨i, hi⟩ := Finsupp.ne_iff.1 hm0
    have hi : m i ≠ 0 := hi
    have hmi : m - Finsupp.single i 1 + Finsupp.single i 1 = m :=
      tsub_add_cancel_of_le (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hi))
    by_cases hm1 : m - Finsupp.single i 1 = 0
    · rw [hm1, zero_add] at hmi
      rw [← hmi]; exact h1 i S
    rcases weight h m S (hk m S hm) with ⟨U, hU, -⟩ | h2
    swap
    · exact h2
    have hle : ∀ a, m a + ind S a ≤ 1 := by
      intro a; rw [hU a, ind]; split_ifs <;> omega
    have hiS : i ∉ S := by
      intro hS
      have := hle i
      simp only [ind, hS, if_true] at this; omega
    have hm2 : m i = 1 := by have := hle i; omega
    obtain ⟨j, hj⟩ := Finsupp.ne_iff.1 hm1
    have hj : m j - (Finsupp.single i 1 : Fin n →₀ ℕ) j ≠ 0 := hj
    have hij : i ≠ j := by
      rintro rfl
      rw [Finsupp.single_eq_same, hm2] at hj; exact hj rfl
    have hj' : m j ≠ 0 := by omega
    have hmj : m - Finsupp.single j 1 + Finsupp.single j 1 = m :=
      tsub_add_cancel_of_le (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hj'))
    let m' := m - Finsupp.single j 1 + Finsupp.single i 1
    have hdeg : m'.degree = N := by
      have h3 := congrArg Finsupp.degree hmj
      rw [map_add, Finsupp.degree_single] at h3
      simp only [m', map_add, Finsupp.degree_single]; omega
    have hm'i : m' i = 2 := by
      simp [m', hm2, hij, Finsupp.single_apply, Ne.symm hij]
    have h3 : T (B m' S) = 0 := by
      rcases weight h m' S (hk m' S hdeg) with ⟨V, hV, -⟩ | h2
      · have := hV i
        rw [hm'i] at this
        simp only [ind] at this
        split_ifs at this <;> omega
      · exact h2
    have h4 := h.lin j i (B m' S)
    have h5 : m' - Finsupp.single i 1 + Finsupp.single j 1 = m := by
      simp only [m']; rw [add_tsub_cancel_right, hmj]
    rw [h3, map_zero, map_zero, map_zero, smul_zero, add_zero, contr_B' i _ S hiS, map_zero, add_zero,
      diff_B, smul_comm, X_B, h5, hm'i, map_smul] at h4
    exact (smul_eq_zero.1 h4).resolve_left (by norm_num)

theorem classify (T : Form k n →ₗ[k] Form k n)
    (hT : ∀ Y, Affine Y → T ∘ₗ lie Y = lie Y ∘ₗ T) : ∃ a b : ℕ → k, T = comb a b := by
  have h := comm_of T hT
  obtain ⟨a, ha⟩ := step_a h
  have h1 := h.sub_comb a 0
  obtain ⟨b, hb⟩ := step_b h1 fun S => by
    rw [LinearMap.sub_apply, ha, comb_B]; simp
  refine ⟨a, b, ?_⟩
  have h2 := h.sub_comb a b
  have h3 : T - comb a b = 0 := by
    refine ext_B fun m S => ?_
    refine step_c h2 (fun S => ?_) (fun j S => ?_) _ m S rfl
    · rw [LinearMap.sub_apply, ha, comb_B, d_B0]; simp
    · have h4 := hb j S
      rw [LinearMap.sub_apply, comb_B] at h4
      simp only [Pi.zero_apply, zero_smul, add_zero] at h4
      rw [LinearMap.sub_apply, comb_B, d_B1, ← h4]; abel
  exact sub_eq_zero.1 h3

theorem indep (a b : ℕ → k) : (comb a b : Form k n →ₗ[k] Form k n) = 0 ↔
    (∀ r ≤ n, a r = 0) ∧ ∀ r < n, b r = 0 := by
  constructor
  · intro h
    have ha : ∀ r ≤ n, a r = 0 := by
      intro r hr
      obtain ⟨S, -, hS⟩ := exists_subset_card_eq (s := (univ : Finset (Fin n))) (n := r) (by simpa)
      have h1 := LinearMap.congr_fun h (B 0 S)
      rw [comb_B, d_B0, smul_zero, add_zero, hS] at h1
      exact (smul_eq_zero.1 h1).resolve_right (B_ne _ _)
    refine ⟨ha, fun r hr => ?_⟩
    obtain ⟨S, -, hS⟩ := exists_subset_card_eq (s := (univ : Finset (Fin n))) (n := r)
      (by simpa using hr.le)
    obtain ⟨j, hj⟩ : ∃ j, j ∉ S := by
      by_contra hcon
      push Not at hcon
      have : S = univ := eq_univ_iff_forall.2 hcon
      rw [this] at hS; simp at hS; omega
    have h1 := LinearMap.congr_fun h (B (Finsupp.single j 1) S)
    rw [comb_B, d_B1, hS, ha r hr.le, zero_smul, zero_add] at h1
    exact (smul_eq_zero.1 h1).resolve_right (wedge_ne j S hj)
  · rintro ⟨ha, hb⟩
    refine LinearMap.ext fun w => ?_
    rw [comb_apply]
    refine sum_eq_zero fun r hr => ?_
    have hr : r ≤ n := Nat.lt_succ_iff.1 (mem_range.1 hr)
    rw [ha r hr, zero_smul, zero_add]
    rcases hr.eq_or_lt with rfl | hr
    · rw [d_proj_n, smul_zero]
    · rw [hb r hr, zero_smul]

end classify

end OMA.P_mo_339212

open OMA.P_mo_339212

theorem OMA.solution : type_of% @OMA.S_mo_339212.main := by
  intro k _ _ n
  refine ⟨fun T => ⟨⟨fun h => classify T fun Y _ => h Y, ?_⟩, classify T⟩,
    LinearMap.ext d_d, fun r => LinearMap.ext (proj_d r), LinearMap.ext proj_zero_d,
    LinearMap.ext d_proj_n, indep⟩
  rintro ⟨a, b, rfl⟩ Y
  exact LinearMap.ext (comb_lie a b Y)
