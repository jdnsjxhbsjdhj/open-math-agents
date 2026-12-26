import OMAStatements.S_mo_458213

open OMA.S_mo_458213 Polynomial

namespace OMA.P458213

noncomputable section

/-! ### Sections as polynomials of bounded degree -/

theorem poly_eq {p q : ℂ[X]} (h : ∀ z : ℂ, z ≠ 0 → p.eval z = q.eval z) : p = q := by
  refine eq_of_infinite_eval_eq p q ?_
  refine Set.Infinite.mono (s := ({0} : Set ℂ)ᶜ) (fun z hz => h z hz) ?_
  exact (Set.finite_singleton (0 : ℂ)).infinite_compl

theorem reflect_eval (N : ℕ) (g : ℂ[X]) (hg : g.natDegree ≤ N) (z : ℂ) (hz : z ≠ 0) :
    (reflect N g).eval z = z ^ N * g.eval z⁻¹ := by
  letI : Invertible z⁻¹ := invertibleOfNonzero (inv_ne_zero hz)
  have h := eval₂_reflect_mul_pow (RingHom.id ℂ) z⁻¹ N g hg
  rw [invOf_eq_inv, inv_inv, eval₂_id, eval₂_id] at h
  rw [← h, inv_pow]
  have : z ^ N ≠ 0 := pow_ne_zero N hz
  field_simp

theorem clear_eq (n : ℤ) (a b : ℕ) (hab : n = (b : ℤ) - a) (s : Sections n) :
    X ^ (s.1.2.natDegree + a) * s.1.1 = X ^ b * reflect s.1.2.natDegree s.1.2 := by
  refine poly_eq fun z hz => ?_
  have e : z ^ n = z ^ b / z ^ a := by rw [hab, zpow_sub₀ hz, zpow_natCast, zpow_natCast]
  rw [eval_mul, eval_mul, eval_pow, eval_pow, eval_X, reflect_eval _ _ le_rfl z hz, s.2 z hz, e,
    pow_add]
  have : z ^ a ≠ 0 := pow_ne_zero a hz
  field_simp

theorem deg_bound (n : ℤ) (a b : ℕ) (hab : n = (b : ℤ) - a) (s : Sections n) (h : s.1.1 ≠ 0) :
    s.1.1.natDegree + a ≤ b := by
  have h1 := congrArg natDegree (clear_eq n a b hab s)
  have hX : ∀ k : ℕ, (X ^ k : ℂ[X]) ≠ 0 := fun k => pow_ne_zero k X_ne_zero
  rw [natDegree_mul (hX _) h, natDegree_X_pow] at h1
  have h2 : (X ^ b * reflect s.1.2.natDegree s.1.2).natDegree ≤ b + s.1.2.natDegree := by
    refine natDegree_mul_le.trans ?_
    rw [natDegree_X_pow]
    have := natDegree_reflect_le (N := s.1.2.natDegree) (p := s.1.2)
    rw [max_self] at this
    omega
  omega

theorem fst_inj {n : ℤ} {s t : Sections n} (h : s.1.1 = t.1.1) : s = t := by
  refine Subtype.ext (Prod.ext h (poly_eq fun z hz => ?_))
  have h1 := s.2 z⁻¹ (inv_ne_zero hz)
  have h2 := t.2 z⁻¹ (inv_ne_zero hz)
  rw [inv_inv] at h1 h2
  rw [h, h2] at h1
  exact (mul_left_cancel₀ (zpow_ne_zero n (inv_ne_zero hz)) h1).symm

theorem sections_neg (n : ℤ) (hn : n < 0) : Sections n = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro s hs
  have h0 : s.1 = 0 := by
    by_contra h
    have := deg_bound n n.natAbs 0 (by omega) ⟨s, hs⟩ h
    omega
  exact congrArg Subtype.val (fst_inj (s := ⟨s, hs⟩) (t := (0 : Sections n)) h0)

theorem coeff_zero_of_gt {n : ℕ} (s : Sections (n : ℤ)) {k : ℕ} (hk : n < k) :
    s.1.1.coeff k = 0 := by
  rcases eq_or_ne s.1.1 0 with h | h
  · rw [h, coeff_zero]
  · have := deg_bound n 0 n (by simp) s h
    exact coeff_eq_zero_of_natDegree_lt (by omega)

def ofPoly (n : ℕ) (p : ℂ[X]) (hp : p.natDegree ≤ n) : Sections (n : ℤ) :=
  ⟨(p, reflect n p), fun z hz => by
    show p.eval z = z ^ (n : ℤ) * (reflect n p).eval z⁻¹
    rw [reflect_eval n p hp _ (inv_ne_zero hz), inv_inv, zpow_natCast, inv_pow]
    have : z ^ n ≠ 0 := pow_ne_zero n hz
    field_simp⟩

def coeffs (n : ℕ) : Sections (n : ℤ) →ₗ[ℂ] (Fin (n + 1) → ℂ) where
  toFun s i := s.1.1.coeff i
  map_add' s t := funext fun i => coeff_add s.1.1 t.1.1 i
  map_smul' c s := funext fun i => coeff_smul c s.1.1 i

theorem coeffs_bij (n : ℕ) : Function.Bijective (coeffs n) := by
  constructor
  · intro s t h
    refine fst_inj (Polynomial.ext fun k => ?_)
    rcases Nat.lt_or_ge n k with hk | hk
    · rw [coeff_zero_of_gt s hk, coeff_zero_of_gt t hk]
    · exact congrFun h ⟨k, Nat.lt_succ_of_le hk⟩
  · intro f
    let p : ℂ[X] := ∑ i : Fin (n + 1), monomial (i : ℕ) (f i)
    have hp : p.natDegree ≤ n := by
      refine natDegree_sum_le_of_forall_le _ _ fun i _ => ?_
      exact (natDegree_monomial_le _).trans (Nat.lt_succ_iff.1 i.2)
    refine ⟨ofPoly n p hp, funext fun j => ?_⟩
    show p.coeff j = f j
    rw [finsetSum_coeff, Finset.sum_eq_single j]
    · rw [coeff_monomial, if_pos rfl]
    · intro i _ hij
      rw [coeff_monomial, if_neg fun h => hij (Fin.ext h)]
    · intro h
      exact absurd (Finset.mem_univ j) h

def coeffsEquiv (n : ℕ) : Sections (n : ℤ) ≃ₗ[ℂ] (Fin (n + 1) → ℂ) :=
  LinearEquiv.ofBijective (coeffs n) (coeffs_bij n)

theorem coeffsEquiv_apply (n : ℕ) (s : Sections (n : ℤ)) (i : Fin (n + 1)) :
    coeffsEquiv n s i = s.1.1.coeff i := rfl

def bas (n : ℕ) : Module.Basis (Fin (n + 1)) ℂ (Sections (n : ℤ)) :=
  Module.Basis.ofEquivFun (coeffsEquiv n)

theorem bas_repr (n : ℕ) (s : Sections (n : ℤ)) (i : Fin (n + 1)) :
    (bas n).repr s i = s.1.1.coeff i := rfl

theorem bas_fst (n : ℕ) (j : Fin (n + 1)) : (bas n j).1.1 = X ^ (j : ℕ) := by
  refine Polynomial.ext fun k => ?_
  rw [coeff_X_pow]
  rcases Nat.lt_or_ge n k with hk | hk
  · rw [coeff_zero_of_gt _ hk, if_neg (by have := j.2; omega)]
  · have h := bas_repr n (bas n j) ⟨k, Nat.lt_succ_of_le hk⟩
    rw [Module.Basis.repr_self, Finsupp.single_apply] at h
    rw [← h]
    exact if_congr ⟨fun e => (congrArg Fin.val e).symm, fun e => Fin.ext e.symm⟩ rfl rfl

theorem finrank_sections (n : ℕ) : Module.finrank ℂ (Sections (n : ℤ)) = n + 1 := by
  rw [Module.finrank_eq_card_basis (bas n), Fintype.card_fin]

instance (n : ℕ) : FiniteDimensional ℂ (Sections (n : ℤ)) := (bas n).finiteDimensional_of_finite

/-! ### Irreducibility -/

theorem E_fst (n : ℤ) (s : Sections n) : ((sectionRep n).E s).1.1 =
    C (n : ℂ) * X * s.1.1 - X ^ 2 * derivative s.1.1 := rfl

theorem F_fst (n : ℤ) (s : Sections n) : ((sectionRep n).F s).1.1 = derivative s.1.1 := rfl

theorem H_fst (n : ℤ) (s : Sections n) : ((sectionRep n).H s).1.1 =
    C 2 * (X * derivative s.1.1) - C (n : ℂ) * s.1.1 := rfl

theorem E_pow (c : ℂ) (j : ℕ) : C c * X * X ^ j - X ^ 2 * derivative (X ^ j : ℂ[X]) =
    C (c - j) * X ^ (j + 1) := by
  rw [derivative_X_pow, C_sub]
  cases j with
  | zero => simp
  | succ i =>
    rw [Nat.add_sub_cancel]
    ring

theorem H_pow (c : ℂ) (j : ℕ) : C 2 * (X * derivative (X ^ j : ℂ[X])) - C c * X ^ j =
    C (2 * j - c) * X ^ j := by
  rw [derivative_X_pow, C_sub, C_mul]
  cases j with
  | zero => simp
  | succ i =>
    rw [Nat.add_sub_cancel]
    ring

theorem irred_sections (n : ℕ) : (sectionRep (n : ℤ)).IsIrred := by
  constructor
  · refine Module.nontrivial_of_finrank_pos (R := ℂ) ?_
    rw [finrank_sections]
    omega
  intro U hU
  rcases eq_or_ne U ⊥ with h | h
  · exact Or.inl h
  right
  obtain ⟨s, hs, hs0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  have h0 : ∀ d : ℕ, ∀ s ∈ U, s ≠ 0 → s.1.1.natDegree ≤ d → bas n 0 ∈ U := by
    have base : ∀ s ∈ U, s ≠ 0 → s.1.1.natDegree = 0 → bas n 0 ∈ U := by
      intro s hs hs0 hd
      obtain ⟨c, hc⟩ := natDegree_eq_zero.1 hd
      have hc0 : c ≠ 0 := by
        rintro rfl
        apply hs0
        refine fst_inj ?_
        rw [← hc, C_0]
        rfl
      have : bas n 0 = c⁻¹ • s := by
        refine fst_inj ?_
        rw [bas_fst]
        show X ^ 0 = c⁻¹ • s.1.1
        rw [← hc, smul_C, smul_eq_mul, inv_mul_cancel₀ hc0, pow_zero, C_1]
      rw [this]
      exact U.smul_mem _ hs
    intro d
    induction d with
    | zero => exact fun s hs hs0 hd => base s hs hs0 (Nat.le_zero.1 hd)
    | succ d ih =>
      intro s hs hs0 hd
      by_cases hz : s.1.1.natDegree = 0
      · exact base s hs hs0 hz
      · refine ih _ (hU s hs).2.1 ?_ ?_
        · intro h
          have h1 : derivative s.1.1 = 0 := by
            rw [← F_fst, h]
            rfl
          exact hz (natDegree_eq_zero_of_derivative_eq_zero h1)
        · rw [F_fst]
          have := natDegree_derivative_lt hz
          omega
  have h1 : ∀ k : ℕ, ∀ hk : k < n + 1, bas n ⟨k, hk⟩ ∈ U := by
    intro k
    induction k with
    | zero => exact fun _ => h0 _ s hs hs0 le_rfl
    | succ k ih =>
      intro hk
      have h2 := (hU _ (ih (by omega))).1
      have hc : (n : ℂ) - k ≠ 0 := by
        intro h
        have : (n : ℂ) = k := sub_eq_zero.1 h
        have : n = k := by exact_mod_cast this
        omega
      have h3 : bas n ⟨k + 1, hk⟩ =
          ((n : ℂ) - k)⁻¹ • (sectionRep (n : ℤ)).E (bas n ⟨k, by omega⟩) := by
        refine fst_inj ?_
        rw [bas_fst]
        show X ^ (k + 1) = ((n : ℂ) - k)⁻¹ • ((sectionRep (n : ℤ)).E (bas n ⟨k, by omega⟩)).1.1
        rw [E_fst, bas_fst, E_pow, Int.cast_natCast, smul_eq_C_mul, ← mul_assoc, ← C_mul,
          inv_mul_cancel₀ hc, C_1, one_mul]
      rw [h3]
      exact U.smul_mem _ h2
  rw [eq_top_iff, ← (bas n).span_eq, Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  exact h1 i.1 i.2

/-! ### Classification -/

section
variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

theorem seq_zero (H : Module.End ℂ V) (a c : ℂ) (hc : c ≠ 0) (x : ℕ → V)
    (hx : ∀ k : ℕ, H (x k) = (a + c * k) • x k) : ∃ k, x k = 0 := by
  by_contra hne
  have hne' : ∀ k, x k ≠ 0 := fun k hk => hne ⟨k, hk⟩
  have hinj : Function.Injective (fun k : ℕ => a + c * (k : ℂ)) := by
    intro i j hij
    have h1 : c * (i : ℂ) = c * j := add_left_cancel hij
    exact_mod_cast mul_left_cancel₀ hc h1
  have li := Module.End.eigenvectors_linearIndependent' H _ hinj x
    fun k => ⟨Module.End.mem_eigenspace_iff.2 (hx k), hne' k⟩
  have li2 := li.comp (fun i : Fin (Module.finrank ℂ V + 1) => (i : ℕ)) Fin.val_injective
  have := li2.fintype_card_le_finrank
  rw [Fintype.card_fin] at this
  omega

theorem highest (R : Sl2Rep V) [Nontrivial V] :
    ∃ (v : V) (μ : ℂ), v ≠ 0 ∧ R.E v = 0 ∧ R.H v = μ • v := by
  obtain ⟨a, ha⟩ := Module.End.exists_eigenvalue R.H
  obtain ⟨w, hw⟩ := ha.exists_hasEigenvector
  have hw1 : R.H w = a • w := Module.End.mem_eigenspace_iff.1 hw.1
  let x : ℕ → V := fun k => (R.E ^ k) w
  have xs : ∀ k, x (k + 1) = R.E (x k) := fun k => by
    show (R.E ^ (k + 1)) w = _
    rw [pow_succ']
    rfl
  have hx : ∀ k : ℕ, R.H (x k) = (a + 2 * k) • x k := by
    intro k
    induction k with
    | zero =>
      show R.H w = (a + 2 * ((0 : ℕ) : ℂ)) • w
      rw [Nat.cast_zero, mul_zero, add_zero, hw1]
    | succ k ih =>
      have h := R.lie_H_E (x k)
      rw [ih, map_smul, sub_eq_iff_eq_add, ← add_smul] at h
      rw [xs, h, Nat.cast_succ]
      congr 1
      ring
  have hex := seq_zero R.H a 2 two_ne_zero x hx
  classical
  have hmin : ∀ m, m < Nat.find hex → x m ≠ 0 := fun m h => Nat.find_min hex h
  have hsp := Nat.find_spec hex
  obtain ⟨m, hm⟩ : ∃ m, Nat.find hex = m + 1 := by
    refine Nat.exists_eq_succ_of_ne_zero fun h => ?_
    rw [h] at hsp
    exact hw.2 hsp
  refine ⟨x m, a + 2 * m, hmin _ (by omega), ?_, hx m⟩
  rw [← xs, ← hm]
  exact hsp

theorem exists_iso (R : Sl2Rep V) (hR : R.IsIrred) : ∃ n : ℕ, (sectionRep (n : ℤ)).Iso R := by
  haveI := hR.1
  obtain ⟨v, μ, hv, hE, hH⟩ := highest R
  let y : ℕ → V := fun k => (R.F ^ k) v
  have ys : ∀ k, R.F (y k) = y (k + 1) := fun k => by
    show _ = (R.F ^ (k + 1)) v
    rw [pow_succ']
    rfl
  have yH : ∀ k : ℕ, R.H (y k) = (μ + -2 * k) • y k := by
    intro k
    induction k with
    | zero =>
      show R.H v = (μ + -2 * ((0 : ℕ) : ℂ)) • v
      rw [Nat.cast_zero, mul_zero, add_zero, hH]
    | succ k ih =>
      have h := R.lie_H_F (y k)
      rw [ih, map_smul, sub_eq_iff_eq_add, ← neg_smul, ← add_smul] at h
      rw [← ys, h, Nat.cast_succ]
      congr 1
      ring
  have yE : ∀ k : ℕ, R.E (y (k + 1)) = (((k : ℂ) + 1) * (μ - k)) • y k := by
    intro k
    induction k with
    | zero =>
      have h := R.lie_E_F (y 0)
      have h0 : R.E (y 0) = 0 := hE
      rw [h0, map_zero, sub_zero, yH, ys] at h
      rw [h]
      congr 1
      push_cast
      ring
    | succ k ih =>
      have h := R.lie_E_F (y (k + 1))
      rw [ih, map_smul, ys, ys, yH, sub_eq_iff_eq_add, ← add_smul] at h
      rw [h]
      congr 1
      push_cast
      ring
  have hex := seq_zero R.H μ (-2) (by norm_num) y yH
  classical
  have hmin : ∀ m, m < Nat.find hex → y m ≠ 0 := fun m h => Nat.find_min hex h
  have hsp := Nat.find_spec hex
  obtain ⟨n, hn⟩ : ∃ m, Nat.find hex = m + 1 := by
    refine Nat.exists_eq_succ_of_ne_zero fun h => ?_
    rw [h] at hsp
    exact hv hsp
  have hyn : y n ≠ 0 := hmin _ (by omega)
  rw [hn] at hsp
  have hμ : μ = n := by
    have h := yE n
    rw [hsp, map_zero] at h
    rcases mul_eq_zero.1 ((smul_eq_zero.1 h.symm).resolve_right hyn) with h1 | h1
    · exact absurd h1 (Nat.cast_add_one_ne_zero n)
    · exact sub_eq_zero.1 h1
  refine ⟨n, ?_⟩
  let w : ℕ → V := fun j => if j ≤ n then (j.factorial : ℂ) • y (n - j) else 0
  have w1 : ∀ i j, n = j + i → w j = (j.factorial : ℂ) • y i := by
    intro i j h
    show (if j ≤ n then (j.factorial : ℂ) • y (n - j) else 0) = _
    rw [if_pos (by omega), show n - j = i by omega]
  let T0 : ℂ[X] →ₗ[ℂ] V := (basisMonomials ℂ).constr ℂ w
  have hT0 : ∀ j, T0 (X ^ j) = w j := by
    intro j
    have h : (X ^ j : ℂ[X]) = basisMonomials ℂ j := by rw [coe_basisMonomials, X_pow_eq_monomial]
    rw [h]
    exact Module.Basis.constr_basis _ _ _ _
  have hT0c : ∀ (c : ℂ) j, T0 (C c * X ^ j) = c • w j := by
    intro c j
    rw [← smul_eq_C_mul, map_smul, hT0]
  let T : Sections (n : ℤ) →ₗ[ℂ] V :=
    T0 ∘ₗ LinearMap.fst ℂ ℂ[X] ℂ[X] ∘ₗ (Sections (n : ℤ)).subtype
  have hT : ∀ s, T s = T0 s.1.1 := fun _ => rfl
  have tE : T ∘ₗ (sectionRep (n : ℤ)).E = R.E ∘ₗ T := by
    refine (bas n).ext fun j => ?_
    show T ((sectionRep (n : ℤ)).E (bas n j)) = R.E (T (bas n j))
    rw [hT, hT, E_fst, bas_fst, E_pow, hT0c, hT0, Int.cast_natCast]
    obtain ⟨i, hi⟩ := Nat.exists_eq_add_of_le (Nat.lt_succ_iff.1 j.2)
    rw [w1 i j hi, map_smul]
    cases i with
    | zero =>
      have h0 : R.E (y 0) = 0 := hE
      have h1 : (n : ℂ) - ((j : ℕ) : ℂ) = 0 := by
        rw [sub_eq_zero]
        exact_mod_cast hi
      rw [h0, h1, zero_smul, smul_zero]
    | succ i =>
      rw [w1 i (j + 1) (by omega), yE, smul_smul, smul_smul, hμ, Nat.factorial_succ]
      have h1 : (n : ℂ) = (j : ℕ) + (i + 1) := by exact_mod_cast hi
      rw [h1]
      congr 1
      push_cast
      ring
  have tF : T ∘ₗ (sectionRep (n : ℤ)).F = R.F ∘ₗ T := by
    refine (bas n).ext fun j => ?_
    show T ((sectionRep (n : ℤ)).F (bas n j)) = R.F (T (bas n j))
    rw [hT, hT, F_fst, bas_fst, derivative_X_pow, hT0c, hT0]
    obtain ⟨i, hi⟩ := Nat.exists_eq_add_of_le (Nat.lt_succ_iff.1 j.2)
    rw [w1 i j hi, map_smul, ys]
    rcases Nat.eq_zero_or_pos (j : ℕ) with h0 | h0
    · have : i = n := by omega
      rw [h0, this, hsp, Nat.cast_zero, zero_smul, smul_zero]
    · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero h0.ne'
      rw [hk, Nat.succ_eq_add_one, Nat.add_sub_cancel, w1 (i + 1) k (by omega), smul_smul,
        Nat.factorial_succ, Nat.cast_mul]
  have tH : T ∘ₗ (sectionRep (n : ℤ)).H = R.H ∘ₗ T := by
    refine (bas n).ext fun j => ?_
    show T ((sectionRep (n : ℤ)).H (bas n j)) = R.H (T (bas n j))
    rw [hT, hT, H_fst, bas_fst, H_pow, hT0c, hT0, Int.cast_natCast]
    obtain ⟨i, hi⟩ := Nat.exists_eq_add_of_le (Nat.lt_succ_iff.1 j.2)
    rw [w1 i j hi, map_smul, yH, smul_smul, smul_smul, hμ]
    have h1 : (n : ℂ) = (j : ℕ) + i := by exact_mod_cast hi
    rw [h1]
    congr 1
    ring
  have eE : ∀ s, T ((sectionRep (n : ℤ)).E s) = R.E (T s) := fun s => LinearMap.congr_fun tE s
  have eF : ∀ s, T ((sectionRep (n : ℤ)).F s) = R.F (T s) := fun s => LinearMap.congr_fun tF s
  have eH : ∀ s, T ((sectionRep (n : ℤ)).H s) = R.H (T s) := fun s => LinearMap.congr_fun tH s
  have hne : T (bas n ⟨n, Nat.lt_succ_self n⟩) ≠ 0 := by
    rw [hT, bas_fst, hT0, w1 0 n rfl]
    exact smul_ne_zero (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero n)) hv
  have hker : LinearMap.ker T = ⊥ := by
    refine ((irred_sections n).2 (LinearMap.ker T) fun u hu => ?_).resolve_right fun h => ?_
    · have hu' : T u = 0 := hu
      refine ⟨?_, ?_, ?_⟩
      · show T _ = 0
        rw [eE, hu', map_zero]
      · show T _ = 0
        rw [eF, hu', map_zero]
      · show T _ = 0
        rw [eH, hu', map_zero]
    · apply hne
      have : bas n ⟨n, Nat.lt_succ_self n⟩ ∈ LinearMap.ker T := by rw [h]; trivial
      exact this
  have hran : LinearMap.range T = ⊤ := by
    refine (hR.2 (LinearMap.range T) ?_).resolve_left fun h => ?_
    · rintro _ ⟨s, rfl⟩
      exact ⟨⟨_, eE s⟩, ⟨_, eF s⟩, ⟨_, eH s⟩⟩
    · apply hne
      have : T (bas n ⟨n, Nat.lt_succ_self n⟩) ∈ LinearMap.range T := ⟨_, rfl⟩
      rw [h] at this
      exact this
  exact ⟨LinearEquiv.ofBijective T ⟨LinearMap.ker_eq_bot.1 hker, LinearMap.range_eq_top.1 hran⟩,
    fun s => ⟨eE s, eF s, eH s⟩⟩

end

/-! ### The torus -/

theorem torus_coeff (n : ℕ) (t : ℂˣ) (s : Sections (n : ℤ)) (k : ℕ) :
    (torus (n : ℤ) t s).1.1.coeff k =
      ((t : ℂ) ^ n)⁻¹ * ((t : ℂ) ^ 2) ^ k * s.1.1.coeff k := by
  show (C ((t : ℂ) ^ (-(n : ℤ))) * s.1.1.comp (C ((t : ℂ) ^ 2) * X)).coeff k = _
  rw [coeff_C_mul, comp_C_mul_X_coeff, zpow_neg, zpow_natCast]
  ring

theorem H_coeff (n : ℕ) (s : Sections (n : ℤ)) (k : ℕ) :
    ((sectionRep (n : ℤ)).H s).1.1.coeff k = (2 * (k : ℂ) - n) * s.1.1.coeff k := by
  rw [H_fst, coeff_sub, coeff_C_mul, coeff_C_mul, Int.cast_natCast]
  cases k with
  | zero =>
    rw [coeff_X_mul_zero, Nat.cast_zero]
    ring
  | succ k =>
    rw [coeff_X_mul, coeff_derivative, Nat.cast_succ]
    ring

theorem torus_weight (n : ℕ) (t : ℂˣ) (m : ℤ) (s : Sections (n : ℤ))
    (h : (sectionRep (n : ℤ)).H s = (m : ℂ) • s) :
    torus (n : ℤ) t s = ((t : ℂ) ^ m) • s := by
  refine fst_inj (Polynomial.ext fun k => ?_)
  have h1 := H_coeff n s k
  rw [h] at h1
  have h2 : (m : ℂ) * s.1.1.coeff k = (2 * (k : ℂ) - n) * s.1.1.coeff k := h1
  rw [torus_coeff]
  show _ = (t : ℂ) ^ m * s.1.1.coeff k
  rcases eq_or_ne (s.1.1.coeff k) 0 with h0 | h0
  · rw [h0, mul_zero, mul_zero]
  · have h3 : (m : ℂ) = 2 * (k : ℂ) - n := mul_right_cancel₀ h0 h2
    have h4 : m = ((2 * k : ℕ) : ℤ) - (n : ℤ) := by
      have : (m : ℂ) = ((((2 * k : ℕ) : ℤ) - (n : ℤ) : ℤ) : ℂ) := by
        rw [h3]
        push_cast
        ring
      exact_mod_cast this
    rw [h4, zpow_sub₀ t.ne_zero, zpow_natCast, zpow_natCast, pow_mul]
    ring

theorem torus_trace (n : ℕ) (t : ℂˣ) (ht : (t : ℂ) ^ 2 ≠ 1) :
    LinearMap.trace ℂ (Sections (n : ℤ)) (torus (n : ℤ) t) =
      (t : ℂ) ^ n / (1 - ((t : ℂ) ^ 2)⁻¹) + ((t : ℂ) ^ n)⁻¹ / (1 - (t : ℂ) ^ 2) := by
  have h1 : LinearMap.trace ℂ (Sections (n : ℤ)) (torus (n : ℤ) t) =
      ∑ i : Fin (n + 1), ((t : ℂ) ^ n)⁻¹ * ((t : ℂ) ^ 2) ^ (i : ℕ) := by
    rw [LinearMap.trace_eq_matrix_trace ℂ (bas n)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.diag_apply, LinearMap.toMatrix_apply, bas_repr, torus_coeff, bas_fst, coeff_X_pow,
      if_pos rfl, mul_one]
  rw [h1, ← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun i => ((t : ℂ) ^ 2) ^ i) (n + 1),
    geom_sum_eq ht]
  have h0 : (t : ℂ) ≠ 0 := t.ne_zero
  have h2 : (t : ℂ) ^ 2 - 1 ≠ 0 := sub_ne_zero.2 ht
  have h3 : 1 - (t : ℂ) ^ 2 ≠ 0 := sub_ne_zero.2 ht.symm
  have h5 : (t : ℂ) ^ n ≠ 0 := pow_ne_zero n h0
  have h6 : 1 - ((t : ℂ) ^ 2)⁻¹ = ((t : ℂ) ^ 2 - 1) / (t : ℂ) ^ 2 := by
    field_simp
  have h7 : 1 - (t : ℂ) ^ 2 = -((t : ℂ) ^ 2 - 1) := by ring
  have h8 : ((t : ℂ) ^ 2) ^ (n + 1) = (t : ℂ) ^ n * (t : ℂ) ^ n * (t : ℂ) ^ 2 := by ring
  rw [h6, h7, h8]
  field_simp
  ring

end

end OMA.P458213

open OMA.P458213 in
theorem OMA.solution : type_of% @OMA.S_mo_458213.main := by
  refine ⟨sections_neg, fun n => ⟨finrank_sections n, irred_sections n⟩, ?_,
    fun n t => ⟨torus_weight n t, torus_trace n t⟩⟩
  intro V _ _ _ R hR
  obtain ⟨n, hn⟩ := exists_iso R hR
  refine ⟨n, hn, fun m hm => ?_⟩
  obtain ⟨e, -⟩ := hn
  obtain ⟨f, -⟩ := hm
  have h1 := e.finrank_eq
  have h2 := f.finrank_eq
  rw [finrank_sections] at h1 h2
  omega
