import OMAStatements.S_mo_140650

namespace OMA.S_mo_140650.Sol8

theorem iter_ord {M : Type} [AddCommGroup M] [Finite M] (s : M ≃+ M) (j : ℕ) (x : M) :
    (⇑s)^[orderOf s.toEquiv * j] x = x := by
  have h : (⇑s.toEquiv)^[orderOf s.toEquiv * j] = ⇑(s.toEquiv ^ (orderOf s.toEquiv * j)) :=
    Equiv.Perm.iterate_eq_pow _ _
  have h2 : (⇑s) = ⇑s.toEquiv := rfl
  rw [h2, h, pow_mul, pow_orderOf_eq_one, one_pow]
  rfl

theorem ord_pos {M : Type} [AddCommGroup M] [Finite M] (s : M ≃+ M) :
    0 < orderOf s.toEquiv := orderOf_pos _

theorem per_mul {M : Type} (f : ℕ → M) (n : ℕ)
    (hf : ∀ i, f (n + i) = f i) (q i : ℕ) : f (n * q + i) = f i := by
  induction q with
  | zero => simp
  | succ q ih =>
    have e : n * (q + 1) + i = n + (n * q + i) := by ring
    rw [e, hf, ih]

theorem sum_periodic {M : Type} [AddCommGroup M] (f : ℕ → M) (n : ℕ)
    (hf : ∀ i, f (n + i) = f i) (q : ℕ) :
    ∑ i ∈ Finset.range (n * q), f i = q • ∑ i ∈ Finset.range n, f i := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih, succ_nsmul]
    simp only [per_mul f n hf]

end OMA.S_mo_140650.Sol8

open OMA.S_mo_140650.Sol8 in
theorem OMA.solution : type_of% @OMA.S_mo_140650.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro M _ _ s
    refine ⟨orderOf s.toEquiv, ord_pos s, fun x => ?_⟩
    simpa using iter_ord s 1 x
  · intro M N _ _ _ _ s t
    refine ⟨orderOf s.toEquiv * orderOf t.toEquiv, Nat.mul_pos (ord_pos s) (ord_pos t), ?_⟩
    intro f j x
    rw [Nat.mul_assoc, iter_ord s, Nat.mul_comm (orderOf s.toEquiv), Nat.mul_assoc, iter_ord t]
  · intro M _ _ s m hm
    refine ⟨orderOf s.toEquiv * Nat.card M, Nat.mul_pos (ord_pos s) Nat.card_pos, ?_⟩
    intro c
    rw [sum_periodic (fun i => (⇑s)^[m * i] c) (orderOf s.toEquiv) ?_ (Nat.card M)]
    · exact card_nsmul_eq_zero'
    · intro i
      rw [Nat.mul_add, Function.iterate_add_apply, Nat.mul_comm m, iter_ord]
  · intro m k hk c hc
    simp only [AddEquiv.coe_refl, Function.iterate_id, id, Finset.sum_const, Finset.card_range]
    simp [hk.ne', hc]
