import OMAStatements.S_mo_395880

open OMA.S_mo_395880 MvPolynomial Nat

namespace OMA.P395880
variable {k : Type} [Field k] [CharZero k] {n : ℕ}

noncomputable def mom (k : Type) [Field k] {n : ℕ} (a : Fin (n+1) →₀ ℕ) : k :=
  if (∀ i, Even (a i)) then
    (∏ i, (((a i - 1)‼ : ℕ) : k)) / ∏ m ∈ Finset.range ((∑ i, a i) / 2), ((n : k) + 1 + 2 * m)
  else 0

noncomputable def L0 (k : Type) [Field k] (n : ℕ) : MvPolynomial (Fin (n+1)) k →ₗ[k] k :=
  (basisMonomials (Fin (n+1)) k).constr k (mom k)

lemma L0_mono (a : Fin (n+1) →₀ ℕ) (c : k) : L0 k n (monomial a c) = c * mom k a := by
  have h1 : L0 k n (monomial a 1) = mom k a := by
    have := (basisMonomials (Fin (n+1)) k).constr_basis k (mom k (n := n)) a
    simpa [L0] using this
  have : monomial a c = c • monomial a (1:k) := by rw [smul_monomial]; simp
  rw [this, map_smul, h1, smul_eq_mul]

lemma nz (m : ℕ) : ((n : k) + 1 + 2 * m) ≠ 0 := by
  have : ((n + 1 + 2 * m : ℕ) : k) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  simpa using this

lemma dfac (e : ℕ) (he : Even e) : (e + 2 - 1)‼ = (e+1) * (e - 1)‼ := by
  rcases e with _ | e
  · simp [Nat.doubleFactorial]
  · show (e+1+1)‼ = (e+1+1) * (e)‼
    exact Nat.doubleFactorial_add_two e

lemma sum_add2 (a : Fin (n+1) →₀ ℕ) (i : Fin (n+1)) :
    ∑ j, (a + Finsupp.single i 2 : Fin (n+1) →₀ ℕ) j = (∑ j, a j) + 2 := by
  simp [Finsupp.add_apply, Finset.sum_add_distrib, Finsupp.single_apply]

lemma even_add2 (a : Fin (n+1) →₀ ℕ) (i : Fin (n+1)) :
    (∀ j, Even ((a + Finsupp.single i 2 : Fin (n+1) →₀ ℕ) j)) ↔ ∀ j, Even (a j) := by
  refine forall_congr' fun j => ?_
  rw [Finsupp.add_apply, Finsupp.single_apply]
  split <;> simp [Nat.even_add]

lemma mom_add2 (a : Fin (n+1) →₀ ℕ) (i : Fin (n+1)) (h : ∀ j, Even (a j)) :
    mom k (a + Finsupp.single i 2) = ((a i : k) + 1) / ((n : k) + 1 + (∑ j, a j : ℕ)) * mom k a := by
  have he := (even_add2 a i).2 h
  unfold mom
  rw [if_pos he, if_pos h, sum_add2]
  have hS : Even (∑ j, a j) := Finset.even_sum _ (fun j _ => h j)
  obtain ⟨s, hs⟩ := hS
  have h1 : (∑ j, a j + 2) / 2 = s + 1 := by omega
  have h2 : (∑ j, a j) / 2 = s := by omega
  rw [h1, h2, Finset.prod_range_succ]
  have hc : ((∑ j, a j : ℕ) : k) = 2 * (s:k) := by rw [hs]; push_cast; ring
  rw [hc]
  have hp : (∏ j, ((((a + Finsupp.single i 2 : Fin (n+1) →₀ ℕ) j - 1)‼ : ℕ) : k))
      = ((a i : k) + 1) * ∏ j, (((a j - 1)‼ : ℕ) : k) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase Finset.univ (fun j => (((a j - 1)‼ : ℕ) : k)) (Finset.mem_univ i), ← mul_assoc]
    congr 1
    · rw [Finsupp.add_apply, Finsupp.single_eq_same, dfac _ (h i)]; push_cast; ring
    · refine Finset.prod_congr rfl fun j hj => ?_
      rw [Finsupp.add_apply, Finsupp.single_eq_of_ne (Finset.ne_of_mem_erase hj), add_zero]
  rw [hp]
  simp only [div_eq_mul_inv, mul_inv]
  ring

lemma sphere_mono (a : Fin (n+1) →₀ ℕ) :
    ∑ i, mom k (a + Finsupp.single i 2) = mom k a := by
  by_cases h : ∀ j, Even (a j)
  · rw [Finset.sum_congr rfl (fun i _ => mom_add2 a i h), ← Finset.sum_mul, ← Finset.sum_div]
    have : ∑ i, ((a i : k) + 1) = (n : k) + 1 + (∑ j, a j : ℕ) := by
      rw [Finset.sum_add_distrib]; push_cast; simp; ring
    rw [this, div_self, one_mul]
    have : ((n + 1 + ∑ j, a j : ℕ) : k) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    simpa using this
  · have : ∀ i, mom k (a + Finsupp.single i 2) = 0 := fun i => by
      unfold mom; rw [if_neg (mt (even_add2 a i).1 h)]
    simp only [this, Finset.sum_const_zero]
    unfold mom; rw [if_neg h]

lemma X2_mono (a : Fin (n+1) →₀ ℕ) (c : k) (i : Fin (n+1)) :
    X i ^ 2 * monomial a c = monomial (a + Finsupp.single i 2) c := by
  rw [X_pow_eq_monomial, monomial_mul, one_mul, add_comm (Finsupp.single i 2)]

lemma sphere (f : MvPolynomial (Fin (n+1)) k) : L0 k n (((∑ i : Fin (n+1), (X i : MvPolynomial (Fin (n+1)) k) ^ 2) - 1) * f) = 0 := by
  induction f using MvPolynomial.induction_on' with
  | monomial a c =>
    rw [sub_mul, one_mul, Finset.sum_mul, map_sub, map_sum]
    simp only [X2_mono, L0_mono]
    rw [← Finset.mul_sum, sphere_mono, sub_self]
  | add p q hp hq => rw [mul_add, map_add, hp, hq, add_zero]

lemma X_pderiv (a : Fin (n+1) →₀ ℕ) (c : k) (i j : Fin (n+1)) :
    X i * pderiv j (monomial a c) = monomial (a - Finsupp.single j 1 + Finsupp.single i 1) (c * a j) := by
  rw [pderiv_monomial, X, monomial_mul, one_mul, add_comm (Finsupp.single i 1)]

lemma rot (i j : Fin (n+1)) (hij : i ≠ j) (a : Fin (n+1) →₀ ℕ) :
    (a j : k) * mom k (a - Finsupp.single j 1 + Finsupp.single i 1)
      = (a i : k) * mom k (a - Finsupp.single i 1 + Finsupp.single j 1) := by
  by_cases hi : a i = 0
  · rcases Nat.eq_zero_or_pos (a j) with hj | hj
    · simp [hi, hj]
    · have : ¬ ∀ l, Even ((a - Finsupp.single j 1 + Finsupp.single i 1 : Fin (n+1) →₀ ℕ) l) := by
        intro h
        have := h i
        simp [Finsupp.tsub_apply, Finsupp.single_apply, hij.symm, hi] at this
      rw [show mom k (a - Finsupp.single j 1 + Finsupp.single i 1) = 0 from if_neg this, hi]; simp
  by_cases hj : a j = 0
  · have : ¬ ∀ l, Even ((a - Finsupp.single i 1 + Finsupp.single j 1 : Fin (n+1) →₀ ℕ) l) := by
      intro h
      have := h j
      simp [Finsupp.tsub_apply, Finsupp.single_apply, hij, hj] at this
    rw [show mom k (a - Finsupp.single i 1 + Finsupp.single j 1) = 0 from if_neg this, hj]; simp
  obtain ⟨b, rfl⟩ : ∃ b : Fin (n+1) →₀ ℕ, a = b + Finsupp.single i 1 + Finsupp.single j 1 := by
    refine ⟨a - Finsupp.single i 1 - Finsupp.single j 1, ?_⟩
    ext l
    simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
    by_cases h1 : i = l
    · subst h1; rw [if_pos rfl, if_neg hij.symm]; omega
    by_cases h2 : j = l
    · subst h2; rw [if_pos rfl, if_neg hij]; omega
    rw [if_neg h1, if_neg h2]; omega
  have e1 : b + Finsupp.single i 1 + Finsupp.single j 1 - Finsupp.single j 1 + Finsupp.single i 1
      = b + Finsupp.single i 2 := by
    rw [add_tsub_cancel_right, add_assoc, ← Finsupp.single_add]
  have e2 : b + Finsupp.single i 1 + Finsupp.single j 1 - Finsupp.single i 1 + Finsupp.single j 1
      = b + Finsupp.single j 2 := by
    rw [add_right_comm b, add_tsub_cancel_right, add_assoc, ← Finsupp.single_add]
  rw [e1, e2]
  have vj : (b + Finsupp.single i 1 + Finsupp.single j 1 : Fin (n+1) →₀ ℕ) j = b j + 1 := by
    simp [Finsupp.single_apply, hij]
  have vi : (b + Finsupp.single i 1 + Finsupp.single j 1 : Fin (n+1) →₀ ℕ) i = b i + 1 := by
    simp [Finsupp.single_apply, hij.symm]
  rw [vi, vj]
  by_cases h : ∀ l, Even (b l)
  · rw [mom_add2 _ _ h, mom_add2 _ _ h]; push_cast; ring
  · have : ∀ t, mom k (b + Finsupp.single t 2) = 0 := fun t => by
      unfold mom; rw [if_neg (mt (even_add2 b t).1 h)]
    rw [this, this, mul_zero, mul_zero]

lemma rotL (i j : Fin (n+1)) (f : MvPolynomial (Fin (n+1)) k) :
    L0 k n (X i * pderiv j f - X j * pderiv i f) = 0 := by
  rcases eq_or_ne i j with rfl | hij
  · simp
  induction f using MvPolynomial.induction_on' with
  | monomial a c =>
    rw [map_sub, X_pderiv, X_pderiv, L0_mono, L0_mono, mul_assoc, mul_assoc, ← mul_sub,
      rot i j hij, sub_self, mul_zero]
  | add p q hp hq =>
    have : X i * pderiv j (p+q) - X j * pderiv i (p+q)
        = (X i * pderiv j p - X j * pderiv i p) + (X i * pderiv j q - X j * pderiv i q) := by
      rw [map_add, map_add]; ring
    rw [this, map_add, hp, hq, add_zero]

lemma uniq (hn : 1 ≤ n) (L : MvPolynomial (Fin (n+1)) k →ₗ[k] k) (h1 : L 1 = 1)
    (hs : ∀ f, L (((∑ i : Fin (n+1), (X i : MvPolynomial (Fin (n+1)) k) ^ 2) - 1) * f) = 0)
    (hr : ∀ (i j : Fin (n+1)) (f : MvPolynomial (Fin (n+1)) k), L (X i * pderiv j f - X j * pderiv i f) = 0) :
    ∀ d (a : Fin (n+1) →₀ ℕ), ∑ i, a i = d → L (monomial a 1) = mom k a := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro a had
    have hsm : ∀ (b : Fin (n+1) →₀ ℕ) (c : k), L (monomial b c) = c * L (monomial b 1) := by
      intro b c
      have : monomial b c = c • monomial b (1:k) := by rw [smul_monomial]; simp
      rw [this, map_smul, smul_eq_mul]
    have hrm : ∀ (i j : Fin (n+1)) (b : Fin (n+1) →₀ ℕ),
        (b j : k) * L (monomial (b - Finsupp.single j 1 + Finsupp.single i 1) 1)
          = (b i : k) * L (monomial (b - Finsupp.single i 1 + Finsupp.single j 1) 1) := by
      intro i j b
      have := hr i j (monomial b 1)
      rw [map_sub, X_pderiv, X_pderiv, hsm, hsm (b - Finsupp.single i 1 + Finsupp.single j 1), one_mul, one_mul] at this
      exact sub_eq_zero.1 this
    by_cases hbig : ∃ i, 2 ≤ a i
    · obtain ⟨i, hi⟩ := hbig
      obtain ⟨g, rfl⟩ : ∃ g : Fin (n+1) →₀ ℕ, a = g + Finsupp.single i 2 :=
        ⟨a - Finsupp.single i 2, (tsub_add_cancel_of_le (Finsupp.single_le_iff.2 hi)).symm⟩
      have hg : ∑ j, g j < d := by rw [sum_add2] at had; omega
      have key : ∀ j, ((g i : k) + 1) * L (monomial (g + Finsupp.single j 2) 1)
          = ((g j : k) + 1) * L (monomial (g + Finsupp.single i 2) 1) := by
        intro j
        rcases eq_or_ne j i with rfl | hji
        · rfl
        have := hrm j i (g + Finsupp.single i 1 + Finsupp.single j 1)
        have e1 : g + Finsupp.single i 1 + Finsupp.single j 1 - Finsupp.single i 1 + Finsupp.single j 1
            = g + Finsupp.single j 2 := by
          rw [add_right_comm g, add_tsub_cancel_right, add_assoc, ← Finsupp.single_add]
        have e2 : g + Finsupp.single i 1 + Finsupp.single j 1 - Finsupp.single j 1 + Finsupp.single i 1
            = g + Finsupp.single i 2 := by
          rw [add_tsub_cancel_right, add_assoc, ← Finsupp.single_add]
        rw [e1, e2] at this
        have vi : (g + Finsupp.single i 1 + Finsupp.single j 1 : Fin (n+1) →₀ ℕ) i = g i + 1 := by
          simp [Finsupp.single_apply, hji]
        have vj : (g + Finsupp.single i 1 + Finsupp.single j 1 : Fin (n+1) →₀ ℕ) j = g j + 1 := by
          simp [Finsupp.single_apply, hji.symm]
        rw [vi, vj] at this
        push_cast at this
        exact this
      have hsum : ∑ j, L (monomial (g + Finsupp.single j 2) 1) = L (monomial g 1) := by
        have := hs (monomial g 1)
        rw [sub_mul, one_mul, Finset.sum_mul, map_sub, map_sum] at this
        simp only [X2_mono] at this
        exact sub_eq_zero.1 this
      have tot : ((g i : k) + 1) * L (monomial g 1)
          = ((n : k) + 1 + (∑ j, g j : ℕ)) * L (monomial (g + Finsupp.single i 2) 1) := by
        rw [← hsum, Finset.mul_sum, Finset.sum_congr rfl (fun j _ => key j), ← Finset.sum_mul]
        congr 1
        rw [Finset.sum_add_distrib]; push_cast; simp; ring
      have hN : ((n : k) + 1 + (∑ j, g j : ℕ)) ≠ 0 := by
        have : ((n + 1 + ∑ j, g j : ℕ) : k) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
        simpa using this
      have hgL := ih _ hg g rfl
      rw [hgL] at tot
      have hm : ((g i : k) + 1) * mom k g
          = ((n : k) + 1 + (∑ j, g j : ℕ)) * mom k (g + Finsupp.single i 2) := by
        by_cases h : ∀ j, Even (g j)
        · rw [mom_add2 _ _ h]; field_simp
        · have h2 : mom k (g + Finsupp.single i 2) = 0 := by
            unfold mom; rw [if_neg (mt (even_add2 g i).1 h)]
          have h3 : mom k g = 0 := by unfold mom; rw [if_neg h]
          rw [h2, h3, mul_zero, mul_zero]
      exact mul_left_cancel₀ hN (tot.symm.trans hm)
    · push_neg at hbig
      by_cases h0 : a = 0
      · subst h0
        have : mom k (0 : Fin (n+1) →₀ ℕ) = 1 := by simp [mom, Nat.doubleFactorial]
        rw [this]; exact h1
      obtain ⟨j, hj⟩ : ∃ j, a j ≠ 0 := by
        by_contra h; push_neg at h; exact h0 (Finsupp.ext h)
      have haj : a j = 1 := by have := hbig j; omega
      have hm : mom k a = 0 := by
        unfold mom; rw [if_neg]; intro h; have := h j; rw [haj] at this; simp at this
      rw [hm]
      have : Nontrivial (Fin (n+1)) := Fin.nontrivial_iff_two_le.2 (by omega)
      obtain ⟨i, hij⟩ := exists_ne j
      by_cases hi : a i = 0
      · have := hrm i j (a - Finsupp.single j 1 + Finsupp.single i 1)
        have vj : (a - Finsupp.single j 1 + Finsupp.single i 1 : Fin (n+1) →₀ ℕ) j = 0 := by
          simp [Finsupp.tsub_apply, Finsupp.single_apply, hij, haj]
        have vi : (a - Finsupp.single j 1 + Finsupp.single i 1 : Fin (n+1) →₀ ℕ) i = 1 := by
          simp [Finsupp.tsub_apply, Finsupp.single_apply, hij.symm, hi]
        have e : a - Finsupp.single j 1 + Finsupp.single i 1 - Finsupp.single i 1 + Finsupp.single j 1 = a := by
          rw [add_tsub_cancel_right]
          exact tsub_add_cancel_of_le (Finsupp.single_le_iff.2 (by omega))
        rw [vj, vi, e] at this
        simpa using this.symm
      · have hai : a i = 1 := by have := hbig i; omega
        have := hrm i j (a - Finsupp.single i 1 + Finsupp.single j 1)
        have vj : (a - Finsupp.single i 1 + Finsupp.single j 1 : Fin (n+1) →₀ ℕ) j = 2 := by
          simp [Finsupp.tsub_apply, Finsupp.single_apply, hij, haj]
        have vi : (a - Finsupp.single i 1 + Finsupp.single j 1 : Fin (n+1) →₀ ℕ) i = 0 := by
          simp [Finsupp.tsub_apply, Finsupp.single_apply, hij.symm, hai]
        have e : a - Finsupp.single i 1 + Finsupp.single j 1 - Finsupp.single j 1 + Finsupp.single i 1 = a := by
          rw [add_tsub_cancel_right]
          exact tsub_add_cancel_of_le (Finsupp.single_le_iff.2 (by omega))
        rw [vj, vi, e] at this
        simpa using this

end OMA.P395880

open OMA.P395880 in
theorem OMA.solution : type_of% @OMA.S_mo_395880.main := by
  intro k _ _ n hn
  refine ⟨L0 k n, ⟨?_, sphere, rotL⟩, fun a => ?_, fun L' h1 hs hr => ?_⟩
  · have := L0_mono (k := k) (n := n) 0 1
    rw [show (1 : MvPolynomial (Fin (n+1)) k) = monomial 0 1 from rfl, this]
    simp [mom, Nat.doubleFactorial]
  · rw [L0_mono, one_mul]; rfl
  · refine (basisMonomials (Fin (n+1)) k).ext fun a => ?_
    rw [coe_basisMonomials]
    rw [uniq hn L' h1 hs hr _ a rfl, L0_mono, one_mul]
