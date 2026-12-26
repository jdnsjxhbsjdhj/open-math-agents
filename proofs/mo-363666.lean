import OMAStatements.S_mo_363666

/-!
Source: https://mathoverflow.net/questions/363666
Credit: @Kay0k1

Boundary calculation for the tame finite-monodromy curve slice model.
Assume the middle-extension stalk is inertia invariants, T has finite
order dividing m, Frobenius preserves invariants and its d-th power on the
nearby space is scalar. Compute the stalk as the image of the orbit sum
and prove the exact Frobenius absolute-value identity there. No geometric
reduction for general character sheaves is asserted.
-/

open OMA.S_mo_363666

theorem OMA.solution : type_of% @OMA.S_mo_363666.main := by
  intro V _ _ T F m d c hm hd ht hf hc P
  have inv (v : V) : T (P v) = P v := by
    have h := Finset.sum_range_succ' (fun i => (T ^ i) v) m
    rw [Finset.sum_range_succ,ht] at h
    simp only [pow_zero, Module.End.one_apply, pow_succ', Module.End.mul_apply] at h
    unfold P
    rw [map_sum]
    exact add_right_cancel h.symm
  have fixed (v : V) (hv : T v = v) : ∀ i : ℕ, (T ^ i) v = v := by
    intro i
    induction i with
    | zero => simp
    | succ i ih => rw [pow_succ', Module.End.mul_apply, ih, hv]
  have eqv (v : V) : T v = v ↔ ∃ w, P w = v := by
    constructor
    · intro hv
      refine ⟨(m : ℂ)⁻¹ • v, ?_⟩
      have hn : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
      simp only [P,map_smul,fixed v hv,Finset.sum_const,Finset.card_range]
      rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, mul_inv_cancel₀ hn, one_smul]
    · rintro ⟨w,rfl⟩
      exact inv w
  refine ⟨eqv,fun v => (eqv _).mp (hf _ (inv v)),?_⟩
  intro v z hv hz
  have h (i : ℕ) : (F ^ i) (P v) = z ^ i • P v := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ',Module.End.mul_apply,ih,map_smul,hz,smul_smul,pow_succ]
  have he : z ^ d = c := by
    apply smul_left_injective ℂ hv
    dsimp only
    rw [← h,hc]
  rw [← norm_pow,he]
