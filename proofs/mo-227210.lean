import OMAStatements.S_mo_227210

open OMA.S_mo_227210
open scoped BigOperators

private def skip {n : ℕ} (a : Fin (n + 1)) : Fin n ≃ {b : Fin (n + 1) // b ≠ a} where
  toFun i := ⟨⟨if i.val < a.val then i.val else i.val + 1, by split <;> omega⟩, by
    intro h
    have h' := congrArg Fin.val h
    dsimp at h'
    split at h' <;> omega⟩
  invFun b := ⟨if b.1.val < a.val then b.1.val else b.1.val - 1, by
    have h : b.1.val ≠ a.val := fun h => b.2 (Fin.ext h)
    split <;> omega⟩
  left_inv i := by
    apply Fin.ext
    change (if (if i.val < a.val then i.val else i.val + 1) < a.val
      then (if i.val < a.val then i.val else i.val + 1)
      else (if i.val < a.val then i.val else i.val + 1) - 1) = i.val
    split <;> first | omega | (split <;> omega)
  right_inv b := by
    apply Subtype.ext
    apply Fin.ext
    change (if (if b.1.val < a.val then b.1.val else b.1.val - 1) < a.val
      then (if b.1.val < a.val then b.1.val else b.1.val - 1)
      else (if b.1.val < a.val then b.1.val else b.1.val - 1) + 1) = b.1.val
    have h : b.1.val ≠ a.val := fun h => b.2 (Fin.ext h)
    split <;> first | omega | (split <;> omega)

private theorem skip_lt {n : ℕ} (a : Fin (n + 1)) (i j : Fin n) :
    (skip a i).1 < (skip a j).1 ↔ i < j := by
  change (if i.val < a.val then i.val else i.val + 1) <
    (if j.val < a.val then j.val else j.val + 1) ↔ i.val < j.val
  split <;> split <;> omega

private theorem skip_head {n : ℕ} (a : Fin (n + 1)) (i : Fin n) :
    (skip a i).1 < a ↔ i.val < a.val := by
  change (if i.val < a.val then i.val else i.val + 1) < a.val ↔ i.val < a.val
  split <;> omega

private def insertPerm {n : ℕ} (a : Fin (n + 1)) (p : Equiv.Perm (Fin n)) :
    Equiv.Perm (Fin (n + 1)) where
  toFun := Fin.cases a (fun i => (skip a (p i)).1)
  invFun b := if h : b = a then 0 else (p.symm ((skip a).symm ⟨b, h⟩)).succ
  left_inv i := by
    refine Fin.cases ?_ (fun j => ?_) i
    · simp
    · simp [(skip a (p j)).2]
  right_inv b := by
    dsimp only
    split
    · rename_i h
      simpa using h.symm
    · rename_i h
      simp

private noncomputable def permEnum (n : ℕ) :
    (Fin (n + 1) × Equiv.Perm (Fin n)) ≃ Equiv.Perm (Fin (n + 1)) := by
  classical
  refine Equiv.ofBijective (fun z => insertPerm z.1 z.2) ⟨?_, ?_⟩
  · rintro ⟨a, p⟩ ⟨b, q⟩ h
    have hab : a = b := congrArg (fun e : Equiv.Perm (Fin (n + 1)) => e 0) h
    subst b
    congr 1
    apply Equiv.ext
    intro i
    apply (skip a).injective
    apply Subtype.ext
    exact congrArg (fun e : Equiv.Perm (Fin (n + 1)) => e i.succ) h
  · intro e
    let a := e 0
    let f : Fin n → Fin n := fun i =>
      (skip a).symm ⟨e i.succ, fun h => Fin.succ_ne_zero i (e.injective h)⟩
    have hf : Function.Injective f := by
      intro i j h
      have h' := (skip a).symm.injective h
      exact Fin.succ_injective _ (e.injective (congrArg Subtype.val h'))
    let p := Equiv.ofBijective f ⟨hf, Finite.surjective_of_injective hf⟩
    refine ⟨(a, p), ?_⟩
    apply Equiv.ext
    intro i
    refine Fin.cases rfl (fun j => ?_) i
    exact congrArg Subtype.val ((skip a).apply_symm_apply
      ⟨e j.succ, fun h => Fin.succ_ne_zero j (e.injective h)⟩)

private theorem inv_insert {n : ℕ} (a : Fin (n + 1)) (p : Equiv.Perm (Fin n)) :
    invLen (insertPerm a p) = a.val + invLen p := by
  classical
  unfold invLen
  simp only [Finset.card_filter, Fintype.sum_prod_type]
  rw [Fin.sum_univ_succ]
  simp only [Fin.sum_univ_succ, Fin.lt_irrefl, Fin.not_lt_zero, false_and, if_false,
    Fin.succ_pos, true_and, Fin.succ_lt_succ_iff, zero_add]
  simp only [insertPerm, Equiv.coe_fn_mk, Fin.cases_zero, Fin.cases_succ, skip_lt, skip_head]
  congr 1
  rw [Equiv.sum_comp p (fun j => if j.val < a.val then 1 else 0)]
  rw [← Finset.card_filter]
  trans (Finset.univ : Finset (Fin a.val)).card
  · exact Finset.card_bij (fun i hi => (⟨i.val, (Finset.mem_filter.mp hi).2⟩ : Fin a.val))
      (by simp) (by intro i hi j hj h; exact Fin.ext (congrArg (fun z : Fin a.val => z.val) h))
      (by intro j hj; exact ⟨⟨j.val, lt_of_lt_of_le j.isLt (Nat.le_of_lt_succ a.isLt)⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, rfl⟩)
  · simp

private theorem inv_sum {A : Type*} [CommSemiring A] (x : A) (n : ℕ) :
    ∑ p : Equiv.Perm (Fin n), x ^ invLen p =
      ∏ k ∈ Finset.range n, ∑ j ∈ Finset.range (k + 1), x ^ j := by
  classical
  induction n with
  | zero => simp [invLen]
  | succ n ih =>
    rw [← Equiv.sum_comp (permEnum n), Fintype.sum_prod_type, Finset.prod_range_succ, ← ih,
      mul_comm, ← Fin.sum_univ_eq_sum_range, Finset.sum_mul]
    change (∑ a : Fin (n + 1), ∑ p : Equiv.Perm (Fin n), x ^ invLen (insertPerm a p)) = _
    simp only [inv_insert, pow_add, Finset.mul_sum]

theorem OMA.solution : type_of% @OMA.S_mo_227210.main := by
  classical
  refine ⟨fun n => inv_sum Polynomial.X n, ?_, ?_, ?_⟩
  · intro n
    simpa using inv_sum (1 : ℕ) n
  · intro n hn
    rw [inv_sum]
    apply Finset.prod_eq_zero (i := 1)
    · exact Finset.mem_range.mpr (by omega)
    · norm_num [Finset.sum_range_succ]
  · intro W _ _ _
    constructor
    · intro g
      rw [LinearMap.trace_eq_matrix_trace ℚ (Pi.basisFun ℚ W), Matrix.trace]
      simp only [LinearMap.toMatrix_apply, Pi.basisFun_repr, leftReg, LinearMap.coe_mk,
        AddHom.coe_mk, Pi.basisFun_apply, Pi.single_apply]
      by_cases hg : g = 1
      · simp [hg]
      · have h (j : W) : g⁻¹ * j ≠ j := by
          intro he
          apply hg
          have hh : g⁻¹ = 1 := mul_right_cancel (he.trans (one_mul j).symm)
          simpa using hh
        simp [hg, h, Ne.symm (h _)]
    · let e : regInvSub W ≃ₗ[ℚ] ℚ :=
        { toFun := fun f => f.1 1
          invFun := fun c => ⟨fun _ => c, fun _ _ => rfl⟩
          left_inv := fun f => Subtype.ext (funext fun g => by
            have h := f.2 g 1
            simpa using h.symm)
          right_inv := fun _ => rfl
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      simpa using e.finrank_eq
