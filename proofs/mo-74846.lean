import OMAStatements.S_mo_74846

/-!
Source: https://mathoverflow.net/questions/74846
Credit: @Student, @Kay0k1

Algebraic mechanism of homotopy-invariant K-theory (Weibel KH):
A^1-homotopy stabilization, vanishing of Bass nil-terms NF, and
nilinvariance on truncated polynomial algebras R[x]/(x^n).

Proved:
1. HF satisfies F(eval 0) = F(eval 1) on HF(R[X]) for every commutative ring R.
2. For any A^1-invariant functor F, F(C) : F(R) -> F(R[X]) is bijective with
   inverse F(eval 0), and the Bass nil-subgroup NF(R) = ker F(eval 0) is 0.
3. For any A^1-invariant functor F and n >= 1, F(truncIncl) and F(truncEval0)
   are mutually inverse isomorphisms between F(R) and F(R[X]/(X^n)).

Scope caveat: Formalizes the algebraic A^1-homotopy stabilization, nil-term
vanishing, and truncated-polynomial nilinvariance for additive functors on
commutative rings. Does not construct the full non-connective K-theory
spectrum of dg-categories.
-/

open OMA.S_mo_74846

theorem OMA.solution : type_of% @OMA.S_mo_74846.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro F R _ x
    refine QuotientAddGroup.induction_on x (fun y => ?_)
    change QuotientAddGroup.mk' (htpyRel F R) (F.map (Polynomial.evalRingHom 0) y) =
      QuotientAddGroup.mk' (htpyRel F R) (F.map (Polynomial.evalRingHom 1) y)
    rw [← sub_eq_zero, ← map_sub]
    change QuotientAddGroup.mk ((F.map (Polynomial.evalRingHom 0)) y - (F.map (Polynomial.evalRingHom 1)) y) = 0
    exact (QuotientAddGroup.eq_zero_iff _).mpr
      (AddSubgroup.subset_closure ⟨y, rfl⟩)
  · intro F hinv R _
    let C : R →+* Polynomial R := Polynomial.C
    let ev0 : Polynomial R →+* R := Polynomial.evalRingHom (0 : R)
    let ev1 : Polynomial R →+* R := Polynomial.evalRingHom (1 : R)
    let H : Polynomial R →+* Polynomial (Polynomial R) :=
      Polynomial.eval₂RingHom (Polynomial.C.comp Polynomial.C)
        (Polynomial.C Polynomial.X * Polynomial.X)
    have hH0 : (Polynomial.evalRingHom (0 : Polynomial R)).comp H = C.comp ev0 := by
      ext r <;> simp [H, C, ev0]
    have hH1 : (Polynomial.evalRingHom (1 : Polynomial R)).comp H = RingHom.id _ := by
      ext r <;> simp [H]
    have hret : ∀ y : F.obj (Polynomial R), F.map C (F.map ev0 y) = y := by
      intro y
      have h := hinv (Polynomial R) (F.map H y)
      rw [← F.map_comp, hH0, ← F.map_comp, hH1, F.map_comp, F.map_id] at h
      exact h
    have hsec : ∀ x : F.obj R, F.map ev0 (F.map C x) = x := by
      intro x
      rw [← F.map_comp]
      have hcomp : ev0.comp C = RingHom.id R := by ext r; simp [ev0, C]
      rw [hcomp, F.map_id]
    refine ⟨⟨?_, ?_⟩, hret, ?_⟩
    · intro x₁ x₂ hx
      have := congrArg (F.map ev0) hx
      rwa [hsec, hsec] at this
    · intro y
      exact ⟨F.map ev0 y, hret y⟩
    · ext y
      simp only [nilSubgroup, AddMonoidHom.mem_ker, AddSubgroup.mem_bot]
      constructor
      · intro hy
        have := hret y
        rw [hy, map_zero] at this
        exact this.symm
      · rintro rfl
        exact map_zero _
  · intro F hinv R _ n hn
    let I := Ideal.span ({Polynomial.X ^ n} : Set (Polynomial R))
    let q : Polynomial R →+* TruncPoly R n := Ideal.Quotient.mk I
    let incl : R →+* TruncPoly R n := truncIncl R n
    let ev0 : TruncPoly R n →+* R := truncEval0 R n hn
    let S := TruncPoly R n
    let Hpoly : Polynomial R →+* Polynomial S :=
      Polynomial.eval₂RingHom (Polynomial.C.comp incl)
        (Polynomial.C (q Polynomial.X) * Polynomial.X)
    have hkill : Hpoly (Polynomial.X ^ n) = 0 := by
      rw [map_pow]
      change (Polynomial.eval₂ (Polynomial.C.comp incl) (Polynomial.C (q Polynomial.X) * Polynomial.X) Polynomial.X) ^ n = 0
      rw [Polynomial.eval₂_X]
      have hmul : ∀ k : ℕ, (Polynomial.C (q Polynomial.X : S) * Polynomial.X) ^ k =
          Polynomial.C ((q Polynomial.X : S) ^ k) * Polynomial.X ^ k := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
          rw [pow_succ, ih, pow_succ, pow_succ, map_mul]
          ring
      rw [hmul n]
      have hXq : (q Polynomial.X : S) ^ n = 0 := by
        change q Polynomial.X ^ n = 0
        rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
        exact Ideal.subset_span (Set.mem_singleton _)
      rw [hXq, map_zero, zero_mul]
    let H : S →+* Polynomial S :=
      Ideal.Quotient.lift I Hpoly (by
        intro p hp
        rw [Ideal.mem_span_singleton] at hp
        rcases hp with ⟨r, rfl⟩
        rw [map_mul, hkill, zero_mul])
    have hH0 : (Polynomial.evalRingHom (0 : S)).comp H = incl.comp ev0 := by
      refine Ideal.Quotient.ringHom_ext ?_
      apply Polynomial.ringHom_ext
      · intro r
        change Polynomial.eval (0 : S) (H (q (Polynomial.C r))) = incl (ev0 (q (Polynomial.C r)))
        change Polynomial.eval (0 : S) (Hpoly (Polynomial.C r)) = incl (ev0 (q (Polynomial.C r)))
        rw [show Hpoly (Polynomial.C r) = Polynomial.C (incl r) from Polynomial.eval₂_C _ _]
        simp only [Polynomial.eval_C]
        change incl r = incl ((Ideal.Quotient.lift I (Polynomial.evalRingHom (0 : R)) _) (Ideal.Quotient.mk I (Polynomial.C r)))
        rw [Ideal.Quotient.lift_mk]
        simp
      · change Polynomial.eval (0 : S) (H (q Polynomial.X)) = incl (ev0 (q Polynomial.X))
        change Polynomial.eval (0 : S) (Hpoly Polynomial.X) = incl (ev0 (q Polynomial.X))
        rw [show Hpoly Polynomial.X = Polynomial.C (q Polynomial.X : S) * Polynomial.X from Polynomial.eval₂_X _ _]
        simp only [Polynomial.eval_mul, Polynomial.eval_X, mul_zero]
        change 0 = incl ((Ideal.Quotient.lift I (Polynomial.evalRingHom (0 : R)) _) (Ideal.Quotient.mk I Polynomial.X))
        rw [Ideal.Quotient.lift_mk]
        simp
    have hH1 : (Polynomial.evalRingHom (1 : S)).comp H = RingHom.id _ := by
      refine Ideal.Quotient.ringHom_ext ?_
      apply Polynomial.ringHom_ext
      · intro r
        change Polynomial.eval (1 : S) (H (q (Polynomial.C r))) = q (Polynomial.C r)
        change Polynomial.eval (1 : S) (Hpoly (Polynomial.C r)) = q (Polynomial.C r)
        rw [show Hpoly (Polynomial.C r) = Polynomial.C (incl r) from Polynomial.eval₂_C _ _]
        simp only [Polynomial.eval_C]
        rfl
      · change Polynomial.eval (1 : S) (H (q Polynomial.X)) = q Polynomial.X
        change Polynomial.eval (1 : S) (Hpoly Polynomial.X) = q Polynomial.X
        rw [show Hpoly Polynomial.X = Polynomial.C (q Polynomial.X : S) * Polynomial.X from Polynomial.eval₂_X _ _]
        simp [q]
    have hret : ∀ y : F.obj (TruncPoly R n), F.map incl (F.map ev0 y) = y := by
      intro y
      have h := hinv S (F.map H y)
      rw [← F.map_comp, hH0, ← F.map_comp, hH1, F.map_comp, F.map_id] at h
      exact h
    have hsec : ∀ x : F.obj R, F.map ev0 (F.map incl x) = x := by
      intro x
      rw [← F.map_comp]
      have hcomp : ev0.comp incl = RingHom.id R := by
        ext r; simp [ev0, truncEval0, incl, truncIncl]
      rw [hcomp, F.map_id]
    refine ⟨⟨?_, ?_⟩, hret, hsec⟩
    · intro x₁ x₂ hx
      have := congrArg (F.map ev0) hx
      rwa [hsec, hsec] at this
    · intro y
      exact ⟨F.map ev0 y, hret y⟩
