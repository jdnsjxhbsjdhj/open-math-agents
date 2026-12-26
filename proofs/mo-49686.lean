import OMAStatements.S_mo_49686

open OMA.S_mo_49686 Polynomial

namespace OMA.P_mo_49686

variable (k : Type) [Field k] (n : ℕ)

abbrev Q := P k n ⧸ fixedIdeal k n

noncomputable def q : P k n →ₐ[Polynomial k] Q k n := Ideal.Quotient.mkₐ _ _

noncomputable def d (i : Fin (n+1)) : Q k n := q k n (a k n i i)

theorem q_zero {f : P k n}
    (h : f ∈ ({f | ∃ i j r s, f = a k n i j * a k n r s - a k n i s * a k n r j} ∪
     {(∑ i, a k n i i) - MvPolynomial.C Polynomial.X} ∪
     {f | ∃ i j, i ≠ j ∧ f = a k n i j} : Set (P k n))) : q k n f = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span h)

theorem off (i j : Fin (n+1)) (h : i ≠ j) : q k n (a k n i j) = 0 :=
  q_zero k n (Or.inr ⟨i, j, h, rfl⟩)

theorem orth (i j : Fin (n+1)) (h : i ≠ j) : d k n i * d k n j = 0 := by
  have h1 : q k n (a k n i i * a k n j j - a k n i j * a k n j i) = 0 :=
    q_zero k n (Or.inl (Or.inl ⟨i, i, j, j, rfl⟩))
  rw [map_sub, map_mul, map_mul, off k n i j h, zero_mul, sub_zero] at h1
  exact h1

theorem tr : ∑ i, d k n i = algebraMap (Polynomial k) (Q k n) X := by
  have h1 : q k n ((∑ i, a k n i i) - MvPolynomial.C X) = 0 :=
    q_zero k n (Or.inl (Or.inr rfl))
  rw [map_sub, map_sum, sub_eq_zero] at h1
  refine h1.trans ?_
  exact (q k n).commutes X

theorem sq (i : Fin (n+1)) : d k n i * d k n i = (X : Polynomial k) • d k n i := by
  refine Eq.trans ?_ (map_smul (q k n) (X : Polynomial k) (a k n i i))
  rw [Algebra.smul_def, map_mul, AlgHom.commutes]
  change _ = _ * d k n i
  rw [← tr, Finset.sum_mul, Finset.sum_eq_single i]
  · intro j _ hj
    exact orth k n j i hj
  · simp

/-- The model: one copy of k[t] for every fixed point. -/
noncomputable def pt (i j : Fin (n+1)) : Fin (n+1) → Polynomial k :=
  fun s => if i = s ∧ j = s then X else 0

noncomputable def ev : P k n →ₐ[Polynomial k] (Fin (n+1) → Polynomial k) :=
  MvPolynomial.aeval (fun p => pt k n p.1 p.2)

theorem ev_a (i j : Fin (n+1)) : ev k n (a k n i j) = pt k n i j := by
  simp [ev, a]

theorem ev_kills : ∀ f ∈ fixedIdeal k n, ev k n f = 0 := by
  intro f hf
  have : fixedIdeal k n ≤ RingHom.ker (ev k n) := by
    unfold fixedIdeal
    rw [Ideal.span_le]
    rintro g ((⟨i, j, r, s, rfl⟩ | hg) | ⟨i, j, hij, rfl⟩)
    · rw [SetLike.mem_coe, RingHom.mem_ker, map_sub, map_mul, map_mul]
      simp only [ev_a]
      funext u
      simp only [pt, Pi.sub_apply, Pi.mul_apply, Pi.zero_apply]
      by_cases h1 : i = u <;> by_cases h2 : j = u <;> by_cases h3 : r = u <;>
        by_cases h4 : s = u <;> simp [h1, h2, h3, h4]
    · rw [Set.mem_singleton_iff] at hg
      subst hg
      rw [SetLike.mem_coe, RingHom.mem_ker, map_sub, map_sum]
      simp only [ev_a]
      have hC : ev k n (MvPolynomial.C X) = algebraMap (Polynomial k) _ X := by
        simp [ev]
      rw [hC]
      funext u
      simp [pt, Finset.sum_apply]
    · rw [SetLike.mem_coe, RingHom.mem_ker, ev_a]
      funext u
      simp only [pt, Pi.zero_apply, ite_eq_right_iff]
      rintro ⟨h1, h2⟩
      exact absurd (h1.trans h2.symm) hij
  exact this hf

noncomputable def E : Q k n →ₐ[Polynomial k] (Fin (n+1) → Polynomial k) :=
  Ideal.Quotient.liftₐ (fixedIdeal k n) (ev k n) (ev_kills k n)

theorem E_d (i : Fin (n+1)) : E k n (d k n i) = pt k n i i := by
  have : E k n (d k n i) = ev k n (a k n i i) := rfl
  rw [this, ev_a]

/-- The candidate basis 1, d_1, ..., d_n. -/
noncomputable def v : Fin (n+1) → Q k n := Fin.cons 1 (fun i => d k n i.succ)

theorem indep : LinearIndependent (Polynomial k) (v k n) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have h := congrArg (E k n) hg
  rw [map_sum, map_zero, Fin.sum_univ_succ] at h
  simp only [v, Fin.cons_zero, Fin.cons_succ, map_smul, map_one, E_d] at h
  have h0 := congrFun h 0
  simp only [Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one, Finset.sum_apply,
    Pi.zero_apply, pt] at h0
  have hz : g 0 = 0 := by
    have : ∀ x : Fin n, g x.succ * (if x.succ = (0 : Fin (n+1)) ∧ x.succ = 0 then X else 0) = 0 := by
      intro x
      simp [Fin.succ_ne_zero]
    rw [Finset.sum_eq_zero (fun x _ => this x), add_zero] at h0
    exact h0
  intro i
  refine Fin.cases hz (fun m => ?_) i
  have h1 := congrFun h m.succ
  simp only [Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one, Finset.sum_apply,
    Pi.zero_apply, pt, hz, zero_add, Fin.succ_inj, and_self, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true] at h1
  exact (mul_eq_zero.1 h1).resolve_right X_ne_zero

theorem spans : ⊤ ≤ Submodule.span (Polynomial k) (Set.range (v k n)) := by
  set S := Submodule.span (Polynomial k) (Set.range (v k n)) with hS
  have h1 : (1 : Q k n) ∈ S := Submodule.subset_span ⟨0, rfl⟩
  have hsucc : ∀ m : Fin n, d k n m.succ ∈ S := fun m =>
    Submodule.subset_span ⟨m.succ, by simp [v]⟩
  have hd : ∀ i, d k n i ∈ S := by
    intro i
    refine Fin.cases ?_ hsucc i
    have h2 := tr k n
    rw [Fin.sum_univ_succ, Algebra.algebraMap_eq_smul_one] at h2
    rw [eq_sub_of_add_eq h2]
    exact S.sub_mem (S.smul_mem _ h1) (S.sum_mem fun m _ => hsucc m)
  have hmul : ∀ x ∈ S, ∀ i, x * d k n i ∈ S := by
    intro x hx i
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨j, rfl⟩ := hy
      refine Fin.cases ?_ (fun m => ?_) j
      · simpa [v] using hd i
      · simp only [v, Fin.cons_succ]
        by_cases h : m.succ = i
        · rw [h, sq]
          exact S.smul_mem _ (hd i)
        · rw [orth k n _ _ h]
          exact S.zero_mem
    | zero => simp
    | add y z _ _ hy hz => rw [add_mul]; exact S.add_mem hy hz
    | smul c y _ hy => rw [smul_mul_assoc]; exact S.smul_mem _ hy
  have hall : ∀ f : P k n, q k n f ∈ S := by
    intro f
    induction f using MvPolynomial.induction_on with
    | C c =>
      have : q k n (MvPolynomial.C c) = c • (1 : Q k n) := by
        rw [← Algebra.algebraMap_eq_smul_one]
        exact (q k n).commutes c
      rw [this]
      exact S.smul_mem _ h1
    | add f g hf hg => rw [map_add]; exact S.add_mem hf hg
    | mul_X f p hf =>
      rw [map_mul]
      obtain ⟨i, j⟩ := p
      by_cases h : i = j
      · subst h
        exact hmul _ hf i
      · have : q k n (MvPolynomial.X (i, j)) = 0 := off k n i j h
        rw [this, mul_zero]
        exact S.zero_mem
  intro x _
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mkₐ_surjective (Polynomial k) (fixedIdeal k n) x
  exact hall f

end OMA.P_mo_49686

theorem OMA.solution : type_of% @OMA.S_mo_49686.main := by
  intro k _ n
  let b := Module.Basis.mk (OMA.P_mo_49686.indep k n) (OMA.P_mo_49686.spans k n)
  have hfree : Module.Free (Polynomial k) (P k n ⧸ fixedIdeal k n) := Module.Free.of_basis b
  refine ⟨hfree, ?_, inferInstance⟩
  rw [Module.finrank_eq_card_basis b, Fintype.card_fin]
