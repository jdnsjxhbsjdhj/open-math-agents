import OMAStatements.S_mo_339883

namespace OMA.P_mo_339883

open MvPolynomial Finset

variable {σ : Type} [DecidableEq σ]

/-- Q S l = prod over j in S, j != l, of (x_j - x_l). -/
noncomputable def Q (S : Finset σ) (l : σ) : MvPolynomial σ ℚ := ∏ j ∈ S.erase l, (X j - X l)

/-- The Dyson numerator on the variables in S. -/
noncomputable def G (S : Finset σ) (a : σ → ℕ) : MvPolynomial σ ℚ := ∏ l ∈ S, Q S l ^ a l

/-- The target exponent on the variables in S. -/
noncomputable def mono (S : Finset σ) (a : σ → ℕ) : σ →₀ ℕ := ∑ j ∈ S, Finsupp.single j ((∑ i ∈ S, a i) - a j)

/-- The exponent of prod over j in S, j != i, of x_j. -/
noncomputable def uu (S : Finset σ) (i : σ) : σ →₀ ℕ := ∑ j ∈ S.erase i, Finsupp.single j 1

lemma mono_apply (S : Finset σ) (a : σ → ℕ) (x : σ) :
    mono S a x = if x ∈ S then (∑ i ∈ S, a i) - a x else 0 := by
  simp only [mono, Finsupp.finsetSum_apply, Finsupp.single_apply, Finset.sum_ite_eq']

lemma uu_apply (S : Finset σ) (i x : σ) : uu S i x = if x ∈ S.erase i then 1 else 0 := by
  simp [uu, Finsupp.finsetSum_apply, Finsupp.single_apply]

/-- Lagrange interpolation of the constant 1 at the nodes x_j, evaluated at 0, with denominators cleared. -/
lemma lagrange (S : Finset σ) (hS : S.Nonempty) :
    ∑ i ∈ S, (∏ j ∈ S.erase i, (X j : MvPolynomial σ ℚ)) * ∏ l ∈ S.erase i, Q S l =
      ∏ l ∈ S, Q S l := by
  have hφ : Function.Injective (algebraMap (MvPolynomial σ ℚ) (FractionRing (MvPolynomial σ ℚ))) :=
    IsFractionRing.injective _ _
  have hv : Function.Injective
      (fun j : σ => algebraMap (MvPolynomial σ ℚ) (FractionRing (MvPolynomial σ ℚ)) (X j)) :=
    hφ.comp (X_injective)
  have h1 := Lagrange.sum_basis (s := S)
    (v := fun j : σ => algebraMap (MvPolynomial σ ℚ) (FractionRing (MvPolynomial σ ℚ)) (X j)) hv.injOn hS
  have h2 := congrArg (Polynomial.eval 0) h1
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_one, Lagrange.basis, Polynomial.eval_prod,
    Lagrange.basisDivisor, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X,
    zero_sub] at h2
  apply hφ
  simp only [map_sum, map_mul, map_prod, map_sub, Q]
  set v := fun j : σ => algebraMap (MvPolynomial σ ℚ) (FractionRing (MvPolynomial σ ℚ)) (X j) with hvdef
  have hvj : ∀ j, algebraMap (MvPolynomial σ ℚ) (FractionRing (MvPolynomial σ ℚ)) (X j) = v j :=
    fun j => rfl
  simp only [hvj] at h2 ⊢
  rw [← one_mul (∏ l ∈ S, ∏ j ∈ S.erase l, (v j - v l)), ← h2, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun i hi => ?_)
  rw [← Finset.mul_prod_erase S (fun l => ∏ j ∈ S.erase l, (v j - v l)) hi, ← mul_assoc]
  congr 1
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl (fun j hj => ?_)
  have hne : v i - v j ≠ 0 := sub_ne_zero.2 (hv.ne (Finset.ne_of_mem_erase hj).symm)
  field_simp
  ring

/-- p has no monomial involving x_i. -/
def Free (i : σ) (p : MvPolynomial σ ℚ) : Prop := ∀ m : σ →₀ ℕ, m i ≠ 0 → coeff m p = 0

lemma free_one (i : σ) : Free i (1 : MvPolynomial σ ℚ) := by
  intro m hm
  rw [coeff_one, if_neg]
  rintro rfl
  simp at hm

lemma free_mul {i : σ} {p q : MvPolynomial σ ℚ} (hp : Free i p) (hq : Free i q) : Free i (p * q) := by
  intro m hm
  rw [coeff_mul]
  refine Finset.sum_eq_zero (fun x hx => ?_)
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
  by_cases h : x.1 i = 0
  · have h2 : x.2 i ≠ 0 := by
      intro h2
      apply hm
      rw [← hx]
      simp [h, h2]
    rw [hq _ h2, mul_zero]
  · rw [hp _ h, zero_mul]

lemma free_pow {i : σ} {p : MvPolynomial σ ℚ} (hp : Free i p) (n : ℕ) : Free i (p ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact free_one i
  | succ n ih => rw [pow_succ]; exact free_mul ih hp

lemma free_XX {i j l : σ} (hj : j ≠ i) (hl : l ≠ i) : Free i (X j - X l : MvPolynomial σ ℚ) := by
  intro m hm
  rw [coeff_sub, coeff_X', coeff_X', if_neg, if_neg, sub_zero]
  · rintro rfl; apply hm; simp [Finsupp.single_apply, hl]
  · rintro rfl; apply hm; simp [Finsupp.single_apply, hj]

lemma free_G (i : σ) (T : Finset σ) (hiT : i ∉ T) (a : σ → ℕ) : Free i (G T a) := by
  refine Finset.prod_induction _ (Free i) (fun _ _ => free_mul) (free_one i) (fun l hl => ?_)
  refine free_pow ?_ _
  refine Finset.prod_induction _ (Free i) (fun _ _ => free_mul) (free_one i) (fun j hj => ?_)
  refine free_XX ?_ ?_
  · rintro rfl; exact hiT (Finset.mem_of_mem_erase hj)
  · rintro rfl; exact hiT hl

/-- p = x_i^d + (terms of x_i-degree < d). -/
def Top (i : σ) (d : ℕ) (p : MvPolynomial σ ℚ) : Prop :=
  ∀ m : σ →₀ ℕ, d ≤ m i → coeff m (p - monomial (Finsupp.single i d) 1) = 0

lemma top_one (i : σ) : Top i 0 (1 : MvPolynomial σ ℚ) := by
  intro m _
  simp [Finsupp.single_zero, ← C_apply]

lemma top_mul {i : σ} {d e : ℕ} {p q : MvPolynomial σ ℚ} (hp : Top i d p) (hq : Top i e q) :
    Top i (d + e) (p * q) := by
  intro m hm
  have hm2 : monomial (Finsupp.single i (d + e)) (1 : ℚ) =
      monomial (Finsupp.single i d) 1 * monomial (Finsupp.single i e) 1 := by
    rw [monomial_mul, Finsupp.single_add, one_mul]
  have hpq : p * q - monomial (Finsupp.single i (d + e)) 1 =
      monomial (Finsupp.single i d) 1 * (q - monomial (Finsupp.single i e) 1) +
        (p - monomial (Finsupp.single i d) 1) * monomial (Finsupp.single i e) 1 +
        (p - monomial (Finsupp.single i d) 1) * (q - monomial (Finsupp.single i e) 1) := by
    rw [hm2]; ring
  rw [hpq, coeff_add, coeff_add, coeff_monomial_mul', coeff_mul_monomial']
  have h3 : coeff m ((p - monomial (Finsupp.single i d) 1) * (q - monomial (Finsupp.single i e) 1)) = 0 := by
    rw [coeff_mul]
    refine Finset.sum_eq_zero (fun x hx => ?_)
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    have hxi : x.1 i + x.2 i = m i := by rw [← hx]; simp
    by_cases h : d ≤ x.1 i
    · rw [hp _ h, zero_mul]
    · rw [hq _ (by omega), mul_zero]
  rw [h3, add_zero]
  split_ifs with h1 h2 h2
  · rw [hq _ (by simp [Finsupp.tsub_apply]; omega), hp _ (by simp [Finsupp.tsub_apply]; omega)]; simp
  · rw [hq _ (by simp [Finsupp.tsub_apply]; omega)]; simp
  · rw [hp _ (by simp [Finsupp.tsub_apply]; omega)]; simp
  · simp

lemma top_X {i l : σ} (hl : l ≠ i) : Top i 1 (X i - X l : MvPolynomial σ ℚ) := by
  intro m hm
  have : (X i - X l : MvPolynomial σ ℚ) - monomial (Finsupp.single i 1) 1 = -X l := by
    rw [show (monomial (Finsupp.single i 1) 1 : MvPolynomial σ ℚ) = X i from rfl]; ring
  rw [this, coeff_neg, coeff_X', if_neg, neg_zero]
  rintro rfl
  simp [Finsupp.single_apply, hl] at hm

lemma top_pow {i : σ} {p : MvPolynomial σ ℚ} (hp : Top i 1 p) (n : ℕ) : Top i n (p ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact top_one i
  | succ n ih => rw [pow_succ]; exact top_mul ih hp

lemma top_prod (i : σ) (a : σ → ℕ) (T : Finset σ) (hiT : i ∉ T) :
    Top i (∑ l ∈ T, a l) (∏ l ∈ T, (X i - X l : MvPolynomial σ ℚ) ^ a l) := by
  induction T using Finset.induction_on with
  | empty => simpa using top_one i
  | insert l T hl ih =>
    rw [Finset.prod_insert hl, Finset.sum_insert hl]
    have hil : l ≠ i := by rintro rfl; exact hiT (Finset.mem_insert_self _ _)
    exact top_mul (top_pow (top_X hil) _) (ih (fun h => hiT (Finset.mem_insert_of_mem h)))

lemma coeff_top {i : σ} {P H : MvPolynomial σ ℚ} {A : ℕ} (hP : Free i P) (hH : Top i A H)
    (m : σ →₀ ℕ) (hm : m i = 0) :
    coeff (m + Finsupp.single i A) (P * H) = coeff m P := by
  have e : P * H = P * monomial (Finsupp.single i A) 1 + P * (H - monomial (Finsupp.single i A) 1) := by
    ring
  have h0 : coeff (m + Finsupp.single i A) (P * (H - monomial (Finsupp.single i A) 1)) = 0 := by
    rw [coeff_mul]
    refine Finset.sum_eq_zero (fun x hx => ?_)
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    have hxi : x.1 i + x.2 i = A := by
      have := congrArg (fun f => f i) hx
      simpa [hm] using this
    by_cases h : x.1 i = 0
    · rw [hH _ (by omega), mul_zero]
    · rw [hP _ h, zero_mul]
  rw [e, coeff_add, h0, add_zero, coeff_mul_monomial', if_pos le_add_self, add_tsub_cancel_right, mul_one]

lemma G_rec (S : Finset σ) (hS : S.Nonempty) (a : σ → ℕ) (ha : ∀ i ∈ S, 1 ≤ a i) :
    G S a = ∑ i ∈ S, monomial (uu S i) 1 * G S (Function.update a i (a i - 1)) := by
  have hX : ∀ i, (∏ j ∈ S.erase i, (X j : MvPolynomial σ ℚ)) = monomial (uu S i) 1 := by
    intro i
    rw [uu, monomial_sum_one]
    rfl
  have h1 : G S a = (∏ l ∈ S, Q S l ^ (a l - 1)) * ∏ l ∈ S, Q S l := by
    rw [G, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl (fun l hl => ?_)
    rw [← pow_succ, Nat.sub_add_cancel (ha l hl)]
  rw [h1, ← lagrange S hS, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i hi => ?_)
  rw [← hX i, G]
  have h2 : ∏ l ∈ S, Q S l ^ (Function.update a i (a i - 1) l) =
      Q S i ^ (a i - 1) * ∏ l ∈ S.erase i, Q S l ^ a l := by
    rw [← Finset.mul_prod_erase S (fun l => Q S l ^ (Function.update a i (a i - 1) l)) hi]
    simp only [Function.update_self]
    congr 1
    refine Finset.prod_congr rfl (fun l hl => ?_)
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hl)]
  have h3 : ∏ l ∈ S, Q S l ^ (a l - 1) = Q S i ^ (a i - 1) * ∏ l ∈ S.erase i, Q S l ^ (a l - 1) :=
    (Finset.mul_prod_erase S (fun l => Q S l ^ (a l - 1)) hi).symm
  have h4 : (∏ l ∈ S.erase i, Q S l ^ (a l - 1)) * ∏ l ∈ S.erase i, Q S l =
      ∏ l ∈ S.erase i, Q S l ^ a l := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl (fun l hl => ?_)
    rw [← pow_succ, Nat.sub_add_cancel (ha l (Finset.mem_of_mem_erase hl))]
  rw [h2, h3, ← h4]
  ring

lemma sum_update (S : Finset σ) (a : σ → ℕ) (i : σ) (hi : i ∈ S) (hai : 1 ≤ a i) :
    ∑ l ∈ S, Function.update a i (a i - 1) l = (∑ l ∈ S, a l) - 1 := by
  rw [← Finset.add_sum_erase S _ hi, ← Finset.add_sum_erase S a hi, Function.update_self]
  have : ∑ l ∈ S.erase i, Function.update a i (a i - 1) l = ∑ l ∈ S.erase i, a l :=
    Finset.sum_congr rfl (fun l hl => Function.update_of_ne (Finset.ne_of_mem_erase hl) _ _)
  rw [this]
  omega

lemma uu_le (S : Finset σ) (a : σ → ℕ) (i : σ) (hi : i ∈ S) (ha : ∀ j ∈ S, 1 ≤ a j) :
    uu S i ≤ mono S a := by
  intro x
  rw [uu_apply, mono_apply]
  split_ifs with h1 h2
  · have hx : x ∈ S := Finset.mem_of_mem_erase h1
    have hix : i ∈ S.erase x := Finset.mem_erase.2 ⟨(Finset.ne_of_mem_erase h1).symm, hi⟩
    have e := (Finset.add_sum_erase S a hx).symm
    have : a i ≤ ∑ l ∈ S.erase x, a l := Finset.single_le_sum (fun _ _ => Nat.zero_le _) hix
    have := ha i hi
    omega
  · exact absurd (Finset.mem_of_mem_erase h1) h2
  · exact Nat.zero_le _
  · exact le_refl _

lemma mono_sub (S : Finset σ) (a : σ → ℕ) (i : σ) (hi : i ∈ S) (ha : ∀ j ∈ S, 1 ≤ a j) :
    mono S a - uu S i = mono S (Function.update a i (a i - 1)) := by
  ext x
  rw [Finsupp.tsub_apply, mono_apply, mono_apply, uu_apply, sum_update S a i hi (ha i hi)]
  have e := (Finset.add_sum_erase S a hi).symm
  have hai := ha i hi
  by_cases hx : x = i
  · subst hx
    simp [hi, Function.update_self] <;> omega
  · have hmem : x ∈ S.erase i ↔ x ∈ S := by rw [Finset.mem_erase]; tauto
    rw [Function.update_of_ne hx]
    by_cases hxS : x ∈ S
    · have hxe : x ∈ S.erase i := hmem.2 hxS
      have : a x ≤ ∑ l ∈ S.erase i, a l := Finset.single_le_sum (fun _ _ => Nat.zero_le _) hxe
      rw [if_pos hxS, if_pos hxS, if_pos hxe]
      omega
    · rw [if_neg hxS, if_neg hxS, if_neg (fun h => hxS (hmem.1 h))]

theorem claim : ∀ N (S : Finset σ) (a : σ → ℕ), S.card + ∑ i ∈ S, a i = N →
    coeff (mono S a) (G S a) = ((∑ i ∈ S, a i).factorial : ℚ) / ∏ i ∈ S, ((a i).factorial : ℚ) := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro S a hN
  by_cases hc : S.card ≤ 1
  · obtain h | h : S.card = 0 ∨ S.card = 1 := by omega
    · rw [Finset.card_eq_zero] at h
      subst h
      simp [G, mono]
    · obtain ⟨x, rfl⟩ := Finset.card_eq_one.1 h
      simp [G, mono, Q]
      exact (div_self (by exact_mod_cast Nat.factorial_ne_zero _)).symm
  by_cases h0 : ∃ i ∈ S, a i = 0
  · obtain ⟨i, hi, hai⟩ := h0
    have hiT : i ∉ S.erase i := Finset.notMem_erase i S
    have hsum : ∑ l ∈ S, a l = ∑ l ∈ S.erase i, a l := by
      rw [← Finset.add_sum_erase S a hi, hai, zero_add]
    have hprod : ∏ l ∈ S, ((a l).factorial : ℚ) = ∏ l ∈ S.erase i, ((a l).factorial : ℚ) := by
      rw [← Finset.mul_prod_erase S _ hi, hai]
      simp
    have hG : G S a = G (S.erase i) a * ∏ l ∈ S.erase i, (X i - X l : MvPolynomial σ ℚ) ^ a l := by
      rw [G, ← Finset.mul_prod_erase S (fun l => Q S l ^ a l) hi]
      simp only [hai, pow_zero, one_mul]
      rw [G, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl (fun l hl => ?_)
      have hil : i ∈ S.erase l := Finset.mem_erase.2 ⟨fun h => (Finset.ne_of_mem_erase hl) h.symm, hi⟩
      rw [Q, Q, ← Finset.mul_prod_erase (S.erase l) (fun j => (X j - X l : MvPolynomial σ ℚ)) hil,
        Finset.erase_right_comm, mul_pow, mul_comm]
    have hmono : mono S a = mono (S.erase i) a + Finsupp.single i (∑ l ∈ S.erase i, a l) := by
      ext x
      rw [Finsupp.add_apply, mono_apply, mono_apply, Finsupp.single_apply, hsum]
      by_cases hx : x = i
      · subst hx
        simp [hi, hai]
      · have hmem : x ∈ S.erase i ↔ x ∈ S := by rw [Finset.mem_erase]; tauto
        rw [if_neg (Ne.symm hx), add_zero]
        by_cases hxS : x ∈ S
        · rw [if_pos hxS, if_pos (hmem.2 hxS)]
        · rw [if_neg hxS, if_neg (fun h => hxS (hmem.1 h))]
    have hm0 : mono (S.erase i) a i = 0 := by rw [mono_apply, if_neg hiT]
    rw [hmono, hG, coeff_top (free_G i _ hiT a) (top_prod i a _ hiT) _ hm0, hsum, hprod]
    have hcard := Finset.card_erase_of_mem hi
    exact ih _ (by omega) (S.erase i) a rfl
  · have ha : ∀ i ∈ S, 1 ≤ a i := fun i hi => Nat.one_le_iff_ne_zero.2 (fun h => h0 ⟨i, hi, h⟩)
    have hS : S.Nonempty := Finset.card_pos.1 (by omega)
    obtain ⟨i0, hi0⟩ := hS
    have hA : 1 ≤ ∑ l ∈ S, a l := le_trans (ha i0 hi0) (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hi0)
    rw [G_rec S ⟨i0, hi0⟩ a ha, coeff_sum]
    have hterm : ∀ i ∈ S, coeff (mono S a) (monomial (uu S i) 1 * G S (Function.update a i (a i - 1))) =
        ((∑ l ∈ S, a l - 1).factorial : ℚ) * (a i : ℚ) / ∏ l ∈ S, ((a l).factorial : ℚ) := by
      intro i hi
      rw [coeff_monomial_mul', if_pos (uu_le S a i hi ha), one_mul, mono_sub S a i hi ha,
        ih _ (by rw [sum_update S a i hi (ha i hi)]; omega) S _ rfl, sum_update S a i hi (ha i hi)]
      have hai := ha i hi
      have hp1 : ∏ l ∈ S, ((Function.update a i (a i - 1) l).factorial : ℚ) =
          ((a i - 1).factorial : ℚ) * ∏ l ∈ S.erase i, ((a l).factorial : ℚ) := by
        rw [← Finset.mul_prod_erase S (fun l => ((Function.update a i (a i - 1) l).factorial : ℚ)) hi]
        simp only [Function.update_self]
        congr 1
        refine Finset.prod_congr rfl (fun l hl => ?_)
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hl)]
      have hp2 : ∏ l ∈ S, ((a l).factorial : ℚ) =
          (a i : ℚ) * ((a i - 1).factorial : ℚ) * ∏ l ∈ S.erase i, ((a l).factorial : ℚ) := by
        rw [← Finset.mul_prod_erase S (fun l => ((a l).factorial : ℚ)) hi]
        have := Nat.mul_factorial_pred (show a i ≠ 0 by omega)
        have hc : ((a i).factorial : ℚ) = (a i : ℚ) * ((a i - 1).factorial : ℚ) := by
          exact_mod_cast this.symm
        rw [hc]
      have hne : (a i : ℚ) ≠ 0 := by exact_mod_cast (show a i ≠ 0 by omega)
      have hP : ∏ l ∈ S.erase i, ((a l).factorial : ℚ) ≠ 0 :=
        Finset.prod_ne_zero_iff.2 (fun l _ => by exact_mod_cast (Nat.factorial_ne_zero _))
      have hF : ((a i - 1).factorial : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_ne_zero _)
      rw [hp1, hp2]
      field_simp
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_div, ← Finset.mul_sum]
    congr 1
    rw [← Nat.cast_sum]
    have := Nat.mul_factorial_pred (show ∑ l ∈ S, a l ≠ 0 by omega)
    rw [← this]
    push_cast
    ring

end OMA.P_mo_339883

open OMA.S_mo_339883 OMA.P_mo_339883 in
theorem OMA.solution : type_of% @OMA.S_mo_339883.main := by
  have key : ∀ (n : ℕ) (a : Fin n → ℕ), MvPolynomial.coeff (dysonMono n a) (dysonNum n a) =
      ((∑ i, a i).factorial : ℚ) / ∏ i, ((a i).factorial : ℚ) := by
    intro n a
    have h1 : dysonNum n a = G Finset.univ a := by
      simp only [dysonNum, G, Q, Finset.prod_pow]
    have h2 : dysonMono n a = mono Finset.univ a := rfl
    rw [h1, h2]
    exact claim _ Finset.univ a rfl
  refine ⟨key, fun n k => ?_⟩
  rw [key]
  simp [Finset.sum_const, Finset.prod_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
