import OMAStatements.S_mo_408926
import Mathlib

open OMA.S_mo_408926

namespace OMAMo408926Proof

private lemma laurent_coeff_finset_sum {ι : Type*} (s : Finset ι) (f : ι → LaurentPolynomial ℤ) (k : ℤ) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, ih]

private lemma toLaurent_coeff_of_nat (p : Polynomial ℤ) (k : ℤ) :
    (toLaurent p).coeff k = if 0 ≤ k then p.coeff k.toNat else 0 := by
  unfold toLaurent
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, Polynomial.coeff_add, hp, hq]
    by_cases hk : 0 ≤ k <;> simp [hk]
  | monomial n a =>
    rw [Polynomial.toLaurent_C_mul_T]
    change (LaurentPolynomial.C a * LaurentPolynomial.T (n : ℤ)).coeff k = _
    rw [show LaurentPolynomial.C a * LaurentPolynomial.T (n : ℤ) =
        AddMonoidAlgebra.single (n : ℤ) a by
      rw [LaurentPolynomial.C, LaurentPolynomial.T,
        show (AddMonoidAlgebra.singleZeroRingHom a : LaurentPolynomial ℤ) =
          AddMonoidAlgebra.single 0 a from rfl,
        AddMonoidAlgebra.single_mul_single, zero_add, mul_one]]
    change (Finsupp.single (n : ℤ) a) k = _
    rw [Finsupp.single_apply, Polynomial.coeff_monomial]
    by_cases hk : 0 ≤ k
    · rw [if_pos hk]
      by_cases hkn : (n : ℤ) = k
      · rw [if_pos hkn, if_pos (by omega)]
      · rw [if_neg hkn, if_neg (by omega)]
    · rw [if_neg hk, if_neg (by omega)]

private lemma evalInv_coeff (p : Polynomial ℤ) (k : ℤ) :
    (evalInv p).coeff k = if k ≤ 0 then p.coeff (-k).toNat else 0 := by
  unfold evalInv
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [Polynomial.eval₂_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, Polynomial.coeff_add]
    change (Polynomial.eval₂ (Int.castRingHom (LaurentPolynomial ℤ)) (LaurentPolynomial.T (-1)) p).coeff k +
      (Polynomial.eval₂ (Int.castRingHom (LaurentPolynomial ℤ)) (LaurentPolynomial.T (-1)) q).coeff k = _
    rw [hp, hq]
    by_cases hk : k ≤ 0 <;> simp [hk]
  | monomial n a =>
    rw [Polynomial.eval₂_monomial]
    rw [show (Int.castRingHom (LaurentPolynomial ℤ)) a = (a : LaurentPolynomial ℤ) from rfl]
    have hT : ((LaurentPolynomial.T (-1 : ℤ) : LaurentPolynomial ℤ)) ^ n = LaurentPolynomial.T (-(n : ℤ)) := by
      induction n with
      | zero => simp
      | succ m ih => rw [pow_succ, ih, ← LaurentPolynomial.T_add]; congr 1; omega
    rw [hT, show (a : LaurentPolynomial ℤ) * LaurentPolynomial.T (-(n : ℤ)) =
        AddMonoidAlgebra.single (-(n : ℤ)) a by
      rw [show (a : LaurentPolynomial ℤ) = LaurentPolynomial.C a from
          (map_intCast (LaurentPolynomial.C (R := ℤ)) a).symm,
        LaurentPolynomial.C, LaurentPolynomial.T,
        show (AddMonoidAlgebra.singleZeroRingHom a : LaurentPolynomial ℤ) =
          AddMonoidAlgebra.single 0 a from rfl,
        AddMonoidAlgebra.single_mul_single, zero_add, mul_one]]
    change (Finsupp.single (-(n : ℤ)) a) k = _
    rw [Finsupp.single_apply, Polynomial.coeff_monomial]
    by_cases hk : k ≤ 0
    · rw [if_pos hk]
      by_cases hkn : -(n : ℤ) = k
      · rw [if_pos hkn, if_pos (by omega)]
      · rw [if_neg hkn, if_neg (by omega)]
    · rw [if_neg hk, if_neg (by omega)]

private lemma coeff_T_mul_eq (d : ℤ) (q : LaurentPolynomial ℤ) (k : ℤ) :
    (LaurentPolynomial.T d * q).coeff k = q.coeff (k - d) := by
  change (AddMonoidAlgebra.single d (1 : ℤ) * q).coeff k = q.coeff (k - d)
  rw [AddMonoidAlgebra.coeff_single_mul_eq_mul_coeff (k - d) (fun m' _ => by omega), one_mul]

private lemma T_mul_evalInv_coeff (d : ℤ) (p : Polynomial ℤ) (k : ℤ) :
    (LaurentPolynomial.T d * evalInv p).coeff k =
      if k ≤ d then p.coeff (d - k).toNat else 0 := by
  rw [coeff_T_mul_eq, evalInv_coeff]
  by_cases h : k ≤ d
  · rw [if_pos h, if_pos (by omega)]; congr 1; omega
  · rw [if_neg h, if_neg (by omega)]

private lemma kl_unique (α : Type) [Fintype α] [PartialOrder α]
    [DecidableRel (· ≤ · : α → α → Prop)]
    (ℓ : α → ℤ) (R P₁ P₂ : α → α → Polynomial ℤ)
    (hR1 : ∀ x, R x x = 1)
    (h1 : IsKLFamily ℓ R P₁) (h2 : IsKLFamily ℓ R P₂) : P₁ = P₂ := by
  funext x y
  by_cases hxy : x ≤ y
  · -- Strong induction on cardinality of interval [x, y]
    have hcard_ind : ∀ n : ℕ, ∀ x y : α, x ≤ y →
        (Finset.univ.filter (fun z : α => x ≤ z ∧ z ≤ y)).card = n → P₁ x y = P₂ x y := by
      intro n
      induction n using Nat.strong_induction_on with
      | h n ih =>
        intro x y hxy hcard
        by_cases heq : x = y
        · subst heq; rw [h1.1 x, h2.1 x]
        · have hlt : x < y := lt_of_le_of_ne hxy heq
          have hsum_eq : ∑ z ∈ Finset.univ.filter (fun z => x ≤ z ∧ z ≤ y),
                toLaurent (R x z) * toLaurent (P₁ z y) -
              ∑ z ∈ Finset.univ.filter (fun z => x ≤ z ∧ z ≤ y),
                toLaurent (R x z) * toLaurent (P₂ z y) =
              toLaurent (P₁ x y - P₂ x y) := by
            rw [← Finset.sum_sub_distrib]
            have hmem : x ∈ Finset.univ.filter (fun z => x ≤ z ∧ z ≤ y) :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_refl x, hxy⟩
            rw [Finset.sum_eq_single x]
            · rw [hR1 x, show toLaurent (1 : Polynomial ℤ) = 1 from map_one _, one_mul, one_mul]
              exact (map_sub Polynomial.toLaurent _ _).symm
            · intro z hz hzx
              have hxz : x < z := lt_of_le_of_ne (Finset.mem_filter.mp hz).2.1 hzx.symm
              have hzy : z ≤ y := (Finset.mem_filter.mp hz).2.2
              have hss : (Finset.univ.filter (fun w => z ≤ w ∧ w ≤ y)) ⊂
                  (Finset.univ.filter (fun w => x ≤ w ∧ w ≤ y)) := by
                refine Finset.ssubset_iff_subset_ne.mpr ⟨fun w hw => ?_, fun heqS => ?_⟩
                · rcases (Finset.mem_filter.mp hw).2 with ⟨hzw, hwy⟩
                  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_trans hxz.le hzw, hwy⟩
                · have hx_in : x ∈ Finset.univ.filter (fun w => z ≤ w ∧ w ≤ y) := heqS ▸ hmem
                  exact not_lt_of_ge (Finset.mem_filter.mp hx_in).2.1 hxz
              have hclt : (Finset.univ.filter (fun w => z ≤ w ∧ w ≤ y)).card < n := by
                rw [← hcard]; exact Finset.card_lt_card hss
              rw [ih _ hclt z y hzy rfl, sub_self]
            · intro h; exact absurd hmem h
          have hbar : LaurentPolynomial.T (ℓ y - ℓ x) * evalInv (P₁ x y - P₂ x y) =
              toLaurent (P₁ x y - P₂ x y) := by
            have e1 := h1.2.2.2 x y hxy
            have e2 := h2.2.2.2 x y hxy
            have hsub : evalInv (P₁ x y - P₂ x y) = evalInv (P₁ x y) - evalInv (P₂ x y) := by
              unfold evalInv; exact Polynomial.eval₂_sub _
            rw [hsub, mul_sub, e1, e2, hsum_eq]
          ext m
          have hcoeff := congr_arg (fun f : LaurentPolynomial ℤ => f.coeff (m : ℤ)) hbar
          rw [T_mul_evalInv_coeff, toLaurent_coeff_of_nat] at hcoeff
          simp only [Nat.cast_nonneg, ite_true, Int.toNat_natCast] at hcoeff
          by_cases hm : 2 * (m : ℤ) < ℓ y - ℓ x
          · have hgt : ℓ y - ℓ x - (m : ℤ) > (m : ℤ) := by omega
            have hdeg1 := h1.2.2.1 x y hlt
            have hdeg2 := h2.2.2.1 x y hlt
            have hd1 : (P₁ x y).natDegree < (ℓ y - ℓ x - (m : ℤ)).toNat := by omega
            have hd2 : (P₂ x y).natDegree < (ℓ y - ℓ x - (m : ℤ)).toNat := by omega
            rw [if_pos (by omega)] at hcoeff
            rw [Polynomial.coeff_sub, Polynomial.coeff_eq_zero_of_natDegree_lt hd1,
              Polynomial.coeff_eq_zero_of_natDegree_lt hd2, sub_self] at hcoeff
            exact sub_eq_zero.mp (by simpa [Polynomial.coeff_sub] using hcoeff.symm)
          · have hdeg1 := h1.2.2.1 x y hlt
            have hdeg2 := h2.2.2.1 x y hlt
            rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),
              Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
    exact hcard_ind _ x y hxy rfl
  · rw [h1.2.1 x y hxy, h2.2.1 x y hxy]

private lemma lusztigP_props (α : Type) [Fintype α] [PartialOrder α]
    [DecidableRel (· ≤ · : α → α → Prop)]
    (ℓ : α → ℤ) (R P : α → α → Polynomial ℤ) (h : IsKLFamily ℓ R P) :
    (∀ c, lusztigP ℓ P c c = 1) ∧
    (∀ c' c, ¬c' ≤ c → lusztigP ℓ P c' c = 0) ∧
    (∀ c' c, c' < c → ∀ k : ℤ, (lusztigP ℓ P c' c).coeff k ≠ 0 → 0 < k) := by
  refine ⟨?_, ?_, ?_⟩
  · intro c; unfold lusztigP; rw [sub_self, LaurentPolynomial.T_zero, one_mul, h.1 c, Polynomial.eval₂_one]
  · intro c' c hnc; unfold lusztigP; rw [h.2.1 c' c hnc, Polynomial.eval₂_zero, mul_zero]
  · intro c' c hlt k hk
    have hcoeff : ∀ (q : Polynomial ℤ) (j : ℤ),
        (q.eval₂ (Int.castRingHom (LaurentPolynomial ℤ)) (LaurentPolynomial.T (-2))).coeff j ≠ 0 →
        ∃ m : ℕ, j = -2 * (m : ℤ) ∧ m ≤ q.natDegree := by
      intro q j hj
      have hT : ∀ n : ℕ, ((LaurentPolynomial.T (-2 : ℤ) : LaurentPolynomial ℤ)) ^ n =
          LaurentPolynomial.T (-2 * (n : ℤ)) := by
        intro n; induction n with
        | zero => simp
        | succ m ih => rw [pow_succ, ih, ← LaurentPolynomial.T_add]; congr 1; omega
      have hsum : (q.eval₂ (Int.castRingHom (LaurentPolynomial ℤ)) (LaurentPolynomial.T (-2))).coeff j =
          ∑ m ∈ q.support, (q.coeff m) * (LaurentPolynomial.T (-2 * (m : ℤ))).coeff j := by
        conv_lhs => rw [q.as_sum_support_C_mul_X_pow]
        rw [Polynomial.eval₂_finsetSum, laurent_coeff_finset_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_pow, Polynomial.eval₂_X,
          show (Int.castRingHom (LaurentPolynomial ℤ)) (q.coeff m) = (q.coeff m : LaurentPolynomial ℤ) from rfl,
          hT m,
          show (q.coeff m : LaurentPolynomial ℤ) * LaurentPolynomial.T (-2 * (m : ℤ)) =
            AddMonoidAlgebra.single (-2 * (m : ℤ)) (q.coeff m) by
            rw [show (q.coeff m : LaurentPolynomial ℤ) = LaurentPolynomial.C (q.coeff m) from
                (map_intCast (LaurentPolynomial.C (R := ℤ)) (q.coeff m)).symm,
              LaurentPolynomial.C, LaurentPolynomial.T,
              show (AddMonoidAlgebra.singleZeroRingHom (q.coeff m) : LaurentPolynomial ℤ) =
                AddMonoidAlgebra.single 0 (q.coeff m) from rfl,
              AddMonoidAlgebra.single_mul_single, zero_add, mul_one],
          show (AddMonoidAlgebra.single (-2 * (m : ℤ)) (q.coeff m)).coeff j =
            (Finsupp.single (-2 * (m : ℤ)) (q.coeff m)) j from rfl,
          Finsupp.single_apply, LaurentPolynomial.T_apply]
        by_cases hjm : -2 * (m : ℤ) = j <;> simp [hjm]
      rw [hsum] at hj
      obtain ⟨m, hm_mem, hm_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hj
      rw [LaurentPolynomial.T_apply] at hm_ne
      by_cases hjm : -2 * (m : ℤ) = j
      · exact ⟨m, hjm.symm, Polynomial.le_natDegree_of_mem_supp m hm_mem⟩
      · rw [if_neg hjm, mul_zero] at hm_ne; exact absurd rfl hm_ne
    unfold lusztigP at hk
    rw [coeff_T_mul_eq] at hk
    obtain ⟨m, hkm, hm⟩ := hcoeff (P c' c) (k - (ℓ c - ℓ c')) hk
    have hdeg := h.2.2.1 c' c hlt
    omega

/-! ### 3. Concrete `S_4` Kazhdan-Lusztig verification for `w = 3412` -/

private def p5Zero : Fin 5 → ℤ := fun _ => 0

private def p5Add (a b : Fin 5 → ℤ) : Fin 5 → ℤ := fun i => a i + b i

/-- Compute `(X - 1) * a + X * b` on degree-`≤ 4` coefficient vectors (exact when `a 4 = b 4 = 0`). -/
private def p5Step (a b : Fin 5 → ℤ) : Fin 5 → ℤ :=
  fun i => match i.val with
    | 0 => -a 0
    | 1 => a 0 - a 1 + b 0
    | 2 => a 1 - a 2 + b 1
    | 3 => a 2 - a 3 + b 2
    | _ => a 3 - a 4 + b 3

private def p5OfPoly (p : Polynomial ℤ) : Fin 5 → ℤ := fun i => p.coeff i.val

private noncomputable def toPoly5 (a : Fin 5 → ℤ) : Polynomial ℤ :=
  ∑ i : Fin 5, Polynomial.C (a i) * Polynomial.X ^ i.val

private lemma toPoly5_coeff (a : Fin 5 → ℤ) (n : ℕ) :
    (toPoly5 a).coeff n = if h : n < 5 then a ⟨n, h⟩ else 0 := by
  unfold toPoly5
  rw [Polynomial.finsetSum_coeff]
  by_cases hn : n < 5
  · rw [dif_pos hn, Finset.sum_eq_single ⟨n, hn⟩]
    · simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    · intro b _ hb
      have : n ≠ b.val := fun h => hb (Fin.ext h.symm)
      simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, this]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [dif_neg hn]
    refine Finset.sum_eq_zero fun b _ => ?_
    have : n ≠ b.val := by omega
    simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, this]

private lemma toPoly5_step (a b : Fin 5 → ℤ) (ha4 : a 4 = 0) (hb4 : b 4 = 0) :
    toPoly5 (p5Step a b) = (Polynomial.X - 1) * toPoly5 a + Polynomial.X * toPoly5 b := by
  ext n
  rw [toPoly5_coeff, Polynomial.coeff_add, sub_mul, one_mul, Polynomial.coeff_sub]
  cases n with
  | zero => simp [p5Step, toPoly5_coeff]
  | succ m =>
    rw [Polynomial.coeff_X_mul, Polynomial.coeff_X_mul, toPoly5_coeff, toPoly5_coeff, toPoly5_coeff]
    match m with
    | 0 => simp [p5Step]
    | 1 => simp [p5Step]
    | 2 => simp [p5Step]
    | 3 => simp [p5Step, ha4]
    | 4 => simp [ha4, hb4]
    | j + 5 => simp [show ¬(j + 5 + 1 < 5) by omega]

private def rVecS4Fuel : ℕ → Equiv.Perm (Fin 4) → Equiv.Perm (Fin 4) → (Fin 5 → ℤ)
  | 0, u, w => if u = w then fun i => if i = 0 then 1 else 0 else p5Zero
  | n + 1, u, w =>
    if permLen w = 0 then
      if u = w then fun i => if i = 0 then 1 else 0 else p5Zero
    else
      let s : Equiv.Perm (Fin 4) :=
        if permLen (w * simpRefl 0) < permLen w then simpRefl 0
        else if permLen (w * simpRefl 1) < permLen w then simpRefl 1
        else simpRefl 2
      let v := w * s
      if permLen v < permLen w then
        if permLen (u * s) < permLen u then
          rVecS4Fuel n (u * s) v
        else
          p5Step (rVecS4Fuel n u v) (rVecS4Fuel n (u * s) v)
      else p5Zero

private def rVecS4 (u w : Equiv.Perm (Fin 4)) : Fin 5 → ℤ :=
  rVecS4Fuel (permLen w) u w

private lemma p5Step_zero (a b : Fin 5 → ℤ) (n : ℕ) (k : Fin 5)
    (ha : ∀ j : Fin 5, n < j.val → a j = 0)
    (hb : ∀ j : Fin 5, n < j.val → b j = 0)
    (hlt : n + 1 < k.val) : p5Step a b k = 0 := by
  match k, hlt with
  | ⟨2, _⟩, hlt => simp only [p5Step]; rw [ha 1 (by change n < 1; change n + 1 < 2 at hlt; omega), ha 2 (by change n < 2; change n + 1 < 2 at hlt; omega), hb 1 (by change n < 1; change n + 1 < 2 at hlt; omega)]; ring
  | ⟨3, _⟩, hlt => simp only [p5Step]; rw [ha 2 (by change n < 2; change n + 1 < 3 at hlt; omega), ha 3 (by change n < 3; change n + 1 < 3 at hlt; omega), hb 2 (by change n < 2; change n + 1 < 3 at hlt; omega)]; ring
  | ⟨4, _⟩, hlt => simp only [p5Step]; rw [ha 3 (by change n < 3; change n + 1 < 4 at hlt; omega), ha 4 (by change n < 4; change n + 1 < 4 at hlt; omega), hb 3 (by change n < 3; change n + 1 < 4 at hlt; omega)]; ring

private lemma toPoly5_zero : toPoly5 p5Zero = 0 := by
  ext m; rw [toPoly5_coeff]; split_ifs <;> simp [p5Zero]

private lemma rVecS4Fuel_deg_le (fuel : ℕ) (u w : Equiv.Perm (Fin 4)) (k : Fin 5) :
    fuel < k.val → rVecS4Fuel fuel u w k = 0 := by
  induction fuel generalizing u w k with
  | zero =>
    intro hlt
    unfold rVecS4Fuel
    split_ifs
    · have hk0 : k ≠ 0 := fun h => by rw [h] at hlt; simp at hlt
      simp [hk0]
    · rfl
  | succ n ih =>
    intro hlt
    unfold rVecS4Fuel
    by_cases h0 : permLen w = 0
    · rw [if_pos h0]
      split_ifs
      · have hk0 : k ≠ 0 := fun h => by rw [h] at hlt; simp at hlt
        simp [hk0]
      · rfl
    · rw [if_neg h0]
      split_ifs <;>
        first
        | exact ih _ _ k (by omega)
        | exact p5Step_zero _ _ n k (fun j hj => ih _ _ j hj) (fun j hj => ih _ _ j hj) hlt
        | rfl

private lemma rVecS4Fuel_eq_rPolyS4Fuel (fuel : ℕ) (u w : Equiv.Perm (Fin 4)) (hf : fuel ≤ 4) :
    toPoly5 (rVecS4Fuel fuel u w) = rPolyS4Fuel fuel u w := by
  induction fuel generalizing u w with
  | zero =>
    unfold rVecS4Fuel rPolyS4Fuel
    split_ifs
    · ext m; rw [toPoly5_coeff]; cases m <;> simp [Polynomial.coeff_one]
    · exact toPoly5_zero
  | succ n ih =>
    unfold rVecS4Fuel rPolyS4Fuel
    by_cases h0 : permLen w = 0
    · rw [if_pos h0, if_pos h0]
      split_ifs
      · ext m; rw [toPoly5_coeff]; cases m <;> simp [Polynomial.coeff_one]
      · exact toPoly5_zero
    · rw [if_neg h0, if_neg h0]
      let s : Equiv.Perm (Fin 4) :=
        if permLen (w * simpRefl 0) < permLen w then simpRefl 0
        else if permLen (w * simpRefl 1) < permLen w then simpRefl 1
        else simpRefl 2
      let v : Equiv.Perm (Fin 4) := w * s
      change toPoly5 (if permLen v < permLen w then
          if permLen (u * s) < permLen u then rVecS4Fuel n (u * s) v
          else p5Step (rVecS4Fuel n u v) (rVecS4Fuel n (u * s) v)
        else p5Zero) =
        (if permLen v < permLen w then
          if permLen (u * s) < permLen u then rPolyS4Fuel n (u * s) v
          else (Polynomial.X - 1) * rPolyS4Fuel n u v + Polynomial.X * rPolyS4Fuel n (u * s) v
        else 0)
      by_cases hv : permLen v < permLen w
      · rw [if_pos hv, if_pos hv]
        by_cases hu : permLen (u * s) < permLen u
        · rw [if_pos hu, if_pos hu]; exact ih (u * s) v (by omega)
        · rw [if_neg hu, if_neg hu]
          rw [toPoly5_step _ _ (rVecS4Fuel_deg_le n u v 4 (by omega))
            (rVecS4Fuel_deg_le n (u * s) v 4 (by omega)), ih u v (by omega), ih (u * s) v (by omega)]
      · rw [if_neg hv, if_neg hv]; exact toPoly5_zero

private lemma rVecS4_eq_rPolyS4 (u w : Equiv.Perm (Fin 4)) (hw : permLen w ≤ 4) :
    toPoly5 (rVecS4 u w) = rPolyS4 u w :=
  rVecS4Fuel_eq_rPolyS4Fuel (permLen w) u w hw

private def klVec3412 (u : Equiv.Perm (Fin 4)) : Fin 5 → ℤ :=
  if u = 1 ∨ u = simpRefl 1 then fun i => if i = 0 ∨ i = 1 then 1 else 0
  else if bruhatLE u w3412 then fun i => if i = 0 then 1 else 0
  else p5Zero

private lemma klVec3412_eq (u : Equiv.Perm (Fin 4)) :
    toPoly5 (klVec3412 u) = kl3412 u := by
  unfold klVec3412 kl3412
  split_ifs
  · ext m; rw [toPoly5_coeff]
    match m with | 0 | 1 | 2 | 3 | 4 | _ + 5 => simp [Polynomial.coeff_one, Polynomial.coeff_X]
  · ext m; rw [toPoly5_coeff]
    match m with | 0 | 1 | 2 | 3 | 4 | _ + 5 => simp [Polynomial.coeff_one]
  · ext m; rw [toPoly5_coeff]; simp [p5Zero]

private def p5MulCoeff (a b : Fin 5 → ℤ) (k : ℕ) : ℤ :=
  ∑ i : Fin 5, ∑ j : Fin 5, if i.val + j.val = k then a i * b j else 0

private lemma toPoly5_mul_coeff (a b : Fin 5 → ℤ) (k : ℕ) :
    (toPoly5 a * toPoly5 b).coeff k = p5MulCoeff a b k := by
  unfold toPoly5 p5MulCoeff
  rw [Finset.sum_mul]
  rw [Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [show Polynomial.C (a i) * Polynomial.X ^ i.val * (Polynomial.C (b j) * Polynomial.X ^ j.val) =
      Polynomial.C (a i * b j) * Polynomial.X ^ (i.val + j.val) by
    rw [map_mul, pow_add]; ring, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  by_cases h : i.val + j.val = k
  · simp [h]
  · simp [h, Ne.symm h]

private lemma s4_kl_3412 :
    permLen w3412 = 4 ∧
    (Finset.univ.filter (fun u : Equiv.Perm (Fin 4) => bruhatLE u w3412)).card = 14 ∧
    kl3412 1 = 1 + Polynomial.X ∧
    kl3412 (simpRefl 1) = 1 + Polynomial.X ∧
    (∀ u : Equiv.Perm (Fin 4), bruhatLE u w3412 → u ≠ 1 → u ≠ simpRefl 1 → kl3412 u = 1) ∧
    (∀ u : Equiv.Perm (Fin 4), bruhatLE u w3412 →
      LaurentPolynomial.T ((permLen w3412 : ℤ) - (permLen u : ℤ)) * evalInv (kl3412 u) =
        ∑ z ∈ Finset.univ.filter (fun z : Equiv.Perm (Fin 4) => bruhatLE u z ∧ bruhatLE z w3412),
          toLaurent (rPolyS4 u z) * toLaurent (kl3412 z)) := by
  have hlen : permLen w3412 = 4 := by decide
  have hcard : (Finset.univ.filter (fun u : Equiv.Perm (Fin 4) => bruhatLE u w3412)).card = 14 := by
    decide
  have h1 : kl3412 1 = 1 + Polynomial.X := by simp [kl3412]
  have hs1 : kl3412 (simpRefl 1) = 1 + Polynomial.X := by simp [kl3412]
  have hrest : ∀ u : Equiv.Perm (Fin 4), bruhatLE u w3412 → u ≠ 1 → u ≠ simpRefl 1 → kl3412 u = 1 :=
    fun u hu hne1 hnes => by simp [kl3412, hu, hne1, hnes]
  have hdec : ∀ u : Equiv.Perm (Fin 4), bruhatLE u w3412 →
      ∀ k : Fin 9,
        (let d : ℕ := 4 - permLen u;
         if k.val ≤ d then klVec3412 u ⟨d - k.val, by omega⟩ else 0) =
        ∑ z ∈ Finset.univ.filter (fun z : Equiv.Perm (Fin 4) => bruhatLE u z ∧ bruhatLE z w3412),
          p5MulCoeff (rVecS4 u z) (klVec3412 z) k.val := by
    set_option maxRecDepth 2000 in decide
  have hlen_le : ∀ z : Equiv.Perm (Fin 4), bruhatLE z w3412 → permLen z ≤ 4 := by decide
  refine ⟨hlen, hcard, h1, hs1, hrest, ?_⟩
  intro u hu
  ext k
  rw [T_mul_evalInv_coeff, hlen, Nat.cast_ofNat]
  have hRHS : (∑ z ∈ Finset.univ.filter (fun z : Equiv.Perm (Fin 4) => bruhatLE u z ∧ bruhatLE z w3412),
        toLaurent (rPolyS4 u z) * toLaurent (kl3412 z)).coeff k =
      if 0 ≤ k then
        ∑ z ∈ Finset.univ.filter (fun z : Equiv.Perm (Fin 4) => bruhatLE u z ∧ bruhatLE z w3412),
          p5MulCoeff (rVecS4 u z) (klVec3412 z) k.toNat
      else 0 := by
    rw [laurent_coeff_finset_sum]
    by_cases hk : 0 ≤ k
    · rw [if_pos hk]
      refine Finset.sum_congr rfl fun z hz => ?_
      have hz_le := hlen_le z (Finset.mem_filter.mp hz).2.2
      rw [show toLaurent (rPolyS4 u z) * toLaurent (kl3412 z) = toLaurent (rPolyS4 u z * kl3412 z) by
        unfold toLaurent; exact (map_mul _ _ _).symm,
        toLaurent_coeff_of_nat, if_pos hk, ← rVecS4_eq_rPolyS4 u z hz_le, ← klVec3412_eq z,
        toPoly5_mul_coeff]
    · rw [if_neg hk]
      refine Finset.sum_eq_zero fun z _ => ?_
      rw [show toLaurent (rPolyS4 u z) * toLaurent (kl3412 z) = toLaurent (rPolyS4 u z * kl3412 z) by
        unfold toLaurent; exact (map_mul _ _ _).symm,
        toLaurent_coeff_of_nat, if_neg hk]
  rw [hRHS]
  have hu_le : permLen u ≤ 4 := hlen_le u hu
  by_cases hk0 : 0 ≤ k
  · rw [if_pos hk0]
    by_cases hk9 : k.toNat < 9
    · have hdk := hdec u hu ⟨k.toNat, hk9⟩
      dsimp only at hdk
      rw [← klVec3412_eq u, toPoly5_coeff]
      by_cases hkd : k ≤ (4 : ℤ) - (permLen u : ℤ)
      · have hkd_nat : k.toNat ≤ 4 - permLen u := by omega
        rw [if_pos hkd, dif_pos (by omega)]
        rw [if_pos hkd_nat] at hdk
        simpa [show ((4 : ℤ) - (permLen u : ℤ) - k).toNat = 4 - permLen u - k.toNat by omega] using hdk
      · have hkd_nat : ¬(k.toNat ≤ 4 - permLen u) := by omega
        rw [if_neg hkd]
        rw [if_neg hkd_nat] at hdk
        exact hdk
    · rw [if_neg (by omega)]
      symm; refine Finset.sum_eq_zero fun z _ => ?_
      unfold p5MulCoeff; refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
      rw [if_neg (by omega)]
  · rw [if_neg hk0, if_pos (by omega)]
    rw [← klVec3412_eq u, toPoly5_coeff]
    split_ifs with hlt
    · unfold klVec3412
      by_cases hu1 : u = 1
      · subst hu1; have : permLen (1 : Equiv.Perm (Fin 4)) = 0 := by decide
        omega
      · by_cases hus1 : u = simpRefl 1
        · subst hus1; have : permLen (simpRefl 1) = 1 := by decide
          simp only [true_or, or_true, ite_true]
          rw [if_neg (by simp only [Fin.ext_iff, Fin.val_zero, Fin.val_one]; omega)]
        · simp only [hu1, hus1, or_self, ite_false]
          split_ifs
          · dsimp only; rw [if_neg (by simp only [Fin.ext_iff, Fin.val_zero]; omega)]
    · rfl

end OMAMo408926Proof

theorem OMA.solution : type_of% @OMA.S_mo_408926.main := by
  refine ⟨OMAMo408926Proof.kl_unique, OMAMo408926Proof.lusztigP_props,
    OMAMo408926Proof.s4_kl_3412, ?_, ?_, ?_⟩
  · decide
  · decide
  · rw [show (1 + Polynomial.X : Polynomial ℤ).natDegree = 1 by
      rw [add_comm, show (1 : Polynomial ℤ) = Polynomial.C 1 from (map_one _).symm,
        Polynomial.natDegree_X_add_C]]
    decide
