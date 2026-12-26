import OMAStatements.S_mo_454354

/-!
# The two sides of a toric flip as moduli of stable points: unstable loci of a torus action

Source: https://mathoverflow.net/questions/454354
Credit: @Kay0k1

The post asks whether the flip of a small negative contraction can be constructed by a moduli
approach, as flops are in the Bridgeland and Kawamata picture. The basic local model where
this works is the toric flip: the multiplicative group acts on affine n-space with integer
weights w_i, the contraction target is the invariant quotient, and the two sides X+ and X-
are the moduli spaces of orbits that are stable for the two linearizations (variation of
GIT), that is, the quotients of the complements of the two unstable loci. Main proves the
computation that identifies these loci over any field: (1) a monomial with exponent m is a
semi-invariant of weight wt(m) = sum m_i w_i; (2) all semi-invariant monomials of positive
weight vanish at x if and only if every coordinate of positive weight vanishes at x; (3) the
same for negative weights. So X+ is the quotient of the locus where some positive weight
coordinate is nonzero and X- the same for negative weights.
Scope: only the unstable loci of the linear torus action. Quotients, the flip diagram,
discrepancies, klt pairs, derived categories and moduli of objects in them are not
formalized, and the general question is not decided. Weak fit (toric local model), flagged.
-/

open OMA.S_mo_454354

theorem OMA.solution : type_of% @OMA.S_mo_454354.main := by
  intro K _ n w
  have key : ∀ (w : Fin n → ℤ) (x : Fin n → K),
      (∀ m : Fin n → ℕ, 0 < wt w m → mon m x = 0) ↔ (∀ i, 0 < w i → x i = 0) := by
    intro w x
    constructor
    · intro h i hi
      have := h (Pi.single i 1) (by
        unfold wt
        rw [Finset.sum_eq_single i]
        · simpa using hi
        · intro j _ hj; simp [Pi.single_eq_of_ne hj]
        · intro hh; exact absurd (Finset.mem_univ i) hh)
      unfold mon at this
      rw [Finset.prod_eq_single i] at this
      · simpa using this
      · intro j _ hj; simp [Pi.single_eq_of_ne hj]
      · intro hh; exact absurd (Finset.mem_univ i) hh
    · intro h m hm
      have hex : ∃ i, 0 < (m i : ℤ) * w i := by
        by_contra hc
        push_neg at hc
        have : wt w m ≤ 0 := Finset.sum_nonpos (fun i _ => hc i)
        omega
      obtain ⟨i, hi⟩ := hex
      have hmi : 0 ≤ (m i : ℤ) := Int.natCast_nonneg _
      have hwi : 0 < w i := by
        by_contra hc
        push_neg at hc
        have := mul_nonpos_of_nonneg_of_nonpos hmi hc
        omega
      have hmi' : m i ≠ 0 := by
        rintro h0
        rw [h0] at hi
        simp at hi
      unfold mon
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      rw [h i hwi]
      exact zero_pow hmi'
  refine ⟨?_, key w, ?_⟩
  · intro t m x
    have hs : ∀ s : Finset (Fin n),
        ∏ i ∈ s, (t ^ w i) ^ m i = t ^ (∑ i ∈ s, (m i : ℤ) * w i) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, zpow_add, ← zpow_natCast,
          ← zpow_mul, mul_comm (w a)]
    unfold mon act wt
    simp only [mul_pow, Finset.prod_mul_distrib]
    congr 1
    rw [← hs Finset.univ, Units.coe_prod]
    apply Finset.prod_congr rfl
    intro i _
    rw [Units.val_pow_eq_pow_val]
  · intro x
    have hk := key (fun i => - w i) x
    have hwt : ∀ m : Fin n → ℕ, wt (fun i => - w i) m = - wt w m := by
      intro m
      unfold wt
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro i _
      ring
    simp only [hwt, neg_pos] at hk
    exact hk
