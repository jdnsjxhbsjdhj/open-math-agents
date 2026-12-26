import OMAStatements.S_mo_297992

open OMA.S_mo_297992 LaurentPolynomial

lemma o260_key (a P : ℕ) (h : a + 2 ≤ P) :
    weyl a * (T (P : ℤ) + T (-(P : ℤ))) = weyl (P + a) - weyl (P - a - 2) := by
  have hsplit : P + a + 1 = (a + 1 + (P - a - 1)) + (a + 1) := by omega
  have hs2 : P - a - 2 + 1 = P - a - 1 := by omega
  unfold weyl
  rw [hsplit, Finset.sum_range_add _ (a + 1 + (P - a - 1)) (a + 1),
    Finset.sum_range_add _ (a + 1) (P - a - 1), hs2, mul_add, Finset.sum_mul, Finset.sum_mul]
  have e1 : ∑ k ∈ Finset.range (a + 1), T ((a : ℤ) - 2 * k) * T (P : ℤ) =
      ∑ k ∈ Finset.range (a + 1), (T (((P + a : ℕ) : ℤ) - 2 * k) : LaurentPolynomial ℤ) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← T_add]
    congr 1
    push_cast
    ring
  have e3 : ∑ k ∈ Finset.range (a + 1), T ((a : ℤ) - 2 * k) * T (-(P : ℤ)) =
      ∑ k ∈ Finset.range (a + 1),
        (T (((P + a : ℕ) : ℤ) - 2 * ((a + 1 + (P - a - 1) + k : ℕ) : ℤ)) :
          LaurentPolynomial ℤ) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← T_add]
    congr 1
    push_cast
    omega
  have e2 : ∑ k ∈ Finset.range (P - a - 1),
        (T (((P + a : ℕ) : ℤ) - 2 * ((a + 1 + k : ℕ) : ℤ)) : LaurentPolynomial ℤ) =
      ∑ k ∈ Finset.range (P - a - 1), (T (((P - a - 2 : ℕ) : ℤ) - 2 * k) :
        LaurentPolynomial ℤ) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 1
    push_cast
    omega
  rw [e1, e3, e2]
  abel

lemma o260_frob (p b : ℕ) :
    frobWeyl p (b + 2) = T ((p : ℤ) * ((b + 2 : ℕ) : ℤ)) + frobWeyl p b +
      T (-((p : ℤ) * ((b + 2 : ℕ) : ℤ))) := by
  unfold frobWeyl
  rw [Finset.sum_range_succ, Finset.sum_range_succ']
  have e : ∀ j ∈ Finset.range (b + 1),
      (T ((p : ℤ) * (((b + 2 : ℕ) : ℤ) - 2 * ((j + 1 : ℕ) : ℤ))) : LaurentPolynomial ℤ) =
        T ((p : ℤ) * ((b : ℤ) - 2 * j)) := by
    intro j _
    congr 1
    push_cast
    ring
  rw [Finset.sum_congr rfl e]
  have h0 : ((p : ℤ) * (((b + 2 : ℕ) : ℤ) - 2 * ((0 : ℕ) : ℤ))) = (p : ℤ) * ((b + 2 : ℕ) : ℤ) := by
    push_cast; ring
  have h1 : ((p : ℤ) * (((b + 2 : ℕ) : ℤ) - 2 * ((b + 1 + 1 : ℕ) : ℤ))) =
      -((p : ℤ) * ((b + 2 : ℕ) : ℤ)) := by
    push_cast; ring
  rw [h0, h1]
  abel

theorem OMA.solution : type_of% @OMA.S_mo_297992.main := by
  intro p hp
  refine ⟨?_, ?_⟩
  · intro a b ha
    induction b using Nat.strong_induction_on with
    | _ b ih =>
      match b, ih with
      | 0, _ =>
        simp [frobWeyl]
      | 1, _ =>
        have hk := o260_key a p (by omega)
        simp only [frobWeyl, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
          zero_add]
        have t0 : (T ((p : ℤ) * (((1 : ℕ) : ℤ) - 2 * ((0 : ℕ) : ℤ))) : LaurentPolynomial ℤ) =
            T (p : ℤ) := by congr 1; push_cast; ring
        have t1 : (T ((p : ℤ) * (((1 : ℕ) : ℤ) - 2 * ((1 : ℕ) : ℤ))) : LaurentPolynomial ℤ) =
            T (-(p : ℤ)) := by congr 1; push_cast; ring
        have hpa : p - a - 2 = p - 2 - a := by omega
        rw [t0, t1, hk, hpa]
        norm_num
        try abel
      | b + 2, ih =>
        have hb := ih b (by omega)
        have hk := o260_key a (p * (b + 2)) (by nlinarith)
        rw [o260_frob, mul_add, mul_add, add_assoc, add_comm (weyl a * frobWeyl p b), ← add_assoc,
          ← mul_add, hb]
        push_cast at hk ⊢
        rw [hk]
        conv_rhs => rw [Finset.sum_range_succ, Finset.sum_range_succ]
        have hrest : ∀ l ∈ Finset.range (b + 1),
            (-1 : LaurentPolynomial ℤ) ^ (b + 2 - l) *
                weyl (p * l + if (b + 2 - l) % 2 = 0 then a else p - 2 - a) =
              (-1 : LaurentPolynomial ℤ) ^ (b - l) *
                weyl (p * l + if (b - l) % 2 = 0 then a else p - 2 - a) := by
          intro l hl
          have hl' : l ≤ b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
          have e : b + 2 - l = (b - l) + 2 := by omega
          rw [e, pow_add, Nat.add_mod_right]
          simp
        rw [Finset.sum_congr rfl hrest]
        have e1 : b + 2 - (b + 1) = 1 := by omega
        have e2 : b + 2 - (b + 2) = 0 := by omega
        have e3 : p * (b + 2) - a - 2 = p * (b + 1) + (p - 2 - a) := by
          rw [Nat.mul_succ]; omega
        rw [e1, e2, e3]
        simp only [pow_one, pow_zero, one_mul, Nat.one_mod, Nat.zero_mod, if_true]
        norm_num
        rw [add_comm (p * (b + 2)) a]
        abel
  · intro a ha heq
    have hev := congrArg (eval₂ (RingHom.id ℤ) 1) heq
    have hT : ∀ n : ℤ, eval₂ (RingHom.id ℤ) 1 (T n : LaurentPolynomial ℤ) = 1 := by
      intro n
      rw [eval₂_T]
      simp
    have hw : ∀ m, eval₂ (RingHom.id ℤ) 1 (weyl m) = (m : ℤ) + 1 := by
      intro m
      simp [weyl, map_sum, hT]
    have hf : eval₂ (RingHom.id ℤ) 1 (frobWeyl p p) = (p : ℤ) + 1 := by
      simp [frobWeyl, map_sum, hT]
    rw [map_mul, map_mul, map_add, hT, hT, hw, hf] at hev
    have : ((a : ℤ) + 1) * (2 - ((p : ℤ) + 1)) = 0 := by linear_combination hev
    rcases mul_eq_zero.mp this with h | h <;> omega
