import OMAStatements.S_mo_181632

/-!
Source: https://mathoverflow.net/questions/181632
Credit: @Kay0k1

The Hopf algebra without invariant functionals is the algebra of functions on the additive group, the
symmetric algebra of a line. Invariance on the powers of the generator gives binomial identities.
-/

open scoped TensorProduct

namespace OMA.S_mo_181632

universe u

variable {k : Type u} [Field k]

section general

variable {H : Type u} [Ring H] [HopfAlgebra k H]

lemma swap (h φ : H →ₗ[k] k) (t : H ⊗[k] H) :
    h (TensorProduct.rid k H (φ.lTensor H t)) = φ (TensorProduct.lid k H (h.rTensor H t)) := by
  induction t with
  | zero => simp
  | add s t hs ht => simp only [map_add, hs, ht]
  | tmul x y => simp [mul_comm]

lemma uniq {h φ : H →ₗ[k] k} (hr : RightInvariant h) (hl : LeftInvariant φ) (a : H) :
    φ a * h 1 = h a * φ 1 := by
  have h1 := swap h φ (Coalgebra.comul (R := k) a)
  rw [hl a, hr a, map_smul, map_smul] at h1
  simpa using h1

lemma prim {x : H} (hx : Primitive k x) (h0 : x ≠ 0) (φ : H →ₗ[k] k)
    (h : LeftInvariant φ ∨ RightInvariant φ) : φ 1 = 0 := by
  unfold Primitive at hx
  rcases h with h | h
  · have h1 := h x
    rw [hx] at h1
    simp only [map_add, LinearMap.lTensor_tmul, TensorProduct.rid_tmul] at h1
    exact (smul_eq_zero.1 (add_eq_right.1 h1)).resolve_right h0
  · have h1 := h x
    rw [hx] at h1
    simp only [map_add, LinearMap.rTensor_tmul, TensorProduct.lid_tmul] at h1
    exact (smul_eq_zero.1 (add_eq_left.1 h1)).resolve_right h0

lemma left_of_right [Coalgebra.IsCocomm k H] {φ : H →ₗ[k] k} (h : RightInvariant φ) :
    LeftInvariant φ := by
  intro a
  have h1 : ∀ t : H ⊗[k] H, TensorProduct.rid k H (φ.lTensor H (TensorProduct.comm k H H t)) =
      TensorProduct.lid k H (φ.rTensor H t) := by
    intro t
    induction t with
    | zero => simp
    | add s t hs ht => simp only [map_add, hs, ht]
    | tmul x y => simp
  have h2 := h1 (Coalgebra.comul (R := k) a)
  rw [Coalgebra.comm_comul] at h2
  rw [h2, h a]

end general

section group

variable (G : Type u) [Group G]

/-- The coefficient at the unit of the group. -/
noncomputable def coeffOne : MonoidAlgebra k G →ₗ[k] k :=
  Finsupp.lapply 1 ∘ₗ (MonoidAlgebra.coeffLinearEquiv k).toLinearMap

lemma coeffOne_single (g : G) (a : k) [Decidable (g = 1)] :
    coeffOne G (MonoidAlgebra.single g a) = if g = 1 then a else 0 := by
  classical
  change (Finsupp.single g a) 1 = _
  rw [Finsupp.single_apply]

lemma coeffOne_right : RightInvariant (coeffOne (k := k) G) := by
  classical
  intro a
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add s t hs ht => simp only [map_add, hs, ht, add_smul]
  | single g a =>
    rw [MonoidAlgebra.comul_single, CommSemiring.comul_apply, TensorProduct.map_tmul,
      LinearMap.rTensor_tmul, TensorProduct.lid_tmul]
    change coeffOne G (MonoidAlgebra.single g (1 : k)) • MonoidAlgebra.single g a = _
    rw [coeffOne_single, coeffOne_single]
    split_ifs with h
    · subst h
      rw [one_smul, MonoidAlgebra.one_def, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
    · rw [zero_smul, zero_smul]

end group

section additive

/-- The functions on the additive group. -/
abbrev Ga (k : Type u) [Field k] : Type u := SymmetricAlgebra k k

/-- The coordinate function. -/
noncomputable def x (k : Type u) [Field k] : Ga k := SymmetricAlgebra.ι k k 1

lemma comul_x : Coalgebra.comul (R := k) (x k) = x k ⊗ₜ[k] 1 + 1 ⊗ₜ[k] x k :=
  SymmetricAlgebra.comul_ι k k 1

lemma lift_prim (f g : Ga k →ₐ[k] Ga k) (hc : ∀ a b, Commute (f a) (g b)) :
    Algebra.TensorProduct.lift f g hc (Coalgebra.comul (R := k) (x k)) = f (x k) + g (x k) := by
  rw [comul_x, map_add, Algebra.TensorProduct.lift_tmul, Algebra.TensorProduct.lift_tmul, map_one,
    map_one, mul_one, one_mul]

lemma anti_x : SymmetricAlgebra.lift (-(SymmetricAlgebra.ι k k)) (x k) = - x k :=
  SymmetricAlgebra.lift_ι_apply _ _

lemma counit_x : algebraMap k (Ga k) (Coalgebra.counit (R := k) (x k)) = 0 := by
  rw [x, SymmetricAlgebra.counit_ι, map_zero]

/-- The Hopf algebra structure on the functions on the additive group. -/
noncomputable def hopf (k : Type u) [Field k] : HopfAlgebra k (Ga k) :=
  HopfAlgebra.ofAlgHom (SymmetricAlgebra.lift (-(SymmetricAlgebra.ι k k)))
    (by
      refine SymmetricAlgebra.algHom_ext (LinearMap.ext_ring ?_)
      refine ((lift_prim _ _ (fun _ _ => Commute.all _ _)).trans ?_).trans counit_x.symm
      rw [anti_x]
      exact neg_add_cancel _)
    (by
      refine SymmetricAlgebra.algHom_ext (LinearMap.ext_ring ?_)
      refine ((lift_prim _ _ (fun _ _ => Commute.all _ _)).trans ?_).trans counit_x.symm
      rw [anti_x]
      exact add_neg_cancel _)

lemma comul_pow (n : ℕ) : Coalgebra.comul (R := k) (x k ^ n) =
    ∑ m ∈ Finset.range (n + 1), (n.choose m : k) • ((x k ^ m) ⊗ₜ[k] (x k ^ (n - m))) := by
  have h1 : Coalgebra.comul (R := k) (x k ^ n) =
      (Coalgebra.comul (R := k) (x k)) ^ n := Bialgebra.comul_pow _ _
  rw [h1, comul_x, (Commute.all _ _).add_pow]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Algebra.TensorProduct.tmul_pow, Algebra.TensorProduct.tmul_pow, one_pow, one_pow,
    Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, Nat.cast_smul_eq_nsmul, nsmul_eq_mul,
    mul_comm]

/-- The map to polynomials. -/
noncomputable def toPoly (k : Type u) [Field k] : Ga k →ₐ[k] Polynomial k :=
  SymmetricAlgebra.lift (LinearMap.toSpanSingleton k _ Polynomial.X)

lemma toPoly_x : toPoly k (x k) = Polynomial.X := by
  rw [toPoly, x, SymmetricAlgebra.lift_ι_apply, LinearMap.toSpanSingleton_apply, one_smul]

lemma from_poly (s : Ga k) : Polynomial.aeval (x k) (toPoly k s) = s := by
  have h : (Polynomial.aeval (x k)).comp (toPoly k) = AlgHom.id k (Ga k) := by
    refine SymmetricAlgebra.algHom_ext (LinearMap.ext_ring ?_)
    change Polynomial.aeval (x k) (toPoly k (x k)) = x k
    rw [toPoly_x, Polynomial.aeval_X]
  exact DFunLike.congr_fun h s

/-- For every `j` some binomial coefficient `(m + j choose m)` with `m > 0` is not zero in `k`. -/
lemma exists_choose (k : Type u) [Field k] (j : ℕ) : ∃ m, 0 < m ∧ ((m + j).choose m : k) ≠ 0 := by
  obtain ⟨p, hp⟩ := CharP.exists k
  rcases CharP.char_is_prime_or_zero k p with h | h
  · haveI := Fact.mk h
    haveI : ExpChar k p := ExpChar.prime h
    refine ⟨p ^ (j + 1), pow_pos h.pos _, ?_⟩
    have hlt : j < p ^ (j + 1) :=
      (Nat.lt_pow_self h.one_lt).trans (Nat.pow_lt_pow_right h.one_lt (Nat.lt_succ_self j))
    have h1 : ((Polynomial.X + 1 : Polynomial k) ^ (p ^ (j + 1) + j)).coeff (p ^ (j + 1)) = 1 := by
      rw [pow_add, add_pow_expChar_pow, one_pow, add_mul, one_mul, Polynomial.coeff_add,
        Polynomial.coeff_X_add_one_pow, Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero, add_zero]
      have h2 := Polynomial.coeff_X_pow_mul ((Polynomial.X + 1 : Polynomial k) ^ j) (p ^ (j + 1)) 0
      rw [zero_add] at h2
      rw [h2, Polynomial.coeff_X_add_one_pow, Nat.choose_zero_right, Nat.cast_one]
    rw [Polynomial.coeff_X_add_one_pow] at h1
    rw [h1]
    exact one_ne_zero
  · subst h
    haveI : CharZero k := CharP.charP_to_charZero k
    refine ⟨1, one_pos, ?_⟩
    rw [Nat.choose_one_right]
    exact Nat.cast_ne_zero.2 (by omega)

lemma ga_zero (φ : Ga k →ₗ[k] k)
    (h : ∀ a : Ga k, TensorProduct.rid k (Ga k) (φ.lTensor (Ga k) (Coalgebra.comul (R := k) a)) =
      φ a • (1 : Ga k)) : φ = 0 := by
  have h1 : ∀ j, φ (x k ^ j) = 0 := by
    intro j
    obtain ⟨m, hm, hc⟩ := exists_choose k j
    have h2 := congrArg (fun s => (toPoly k s).coeff m) (h (x k ^ (m + j)))
    simp only [comul_pow, map_sum, map_smul, LinearMap.lTensor_tmul, TensorProduct.rid_tmul, map_pow,
      toPoly_x, map_one, Polynomial.finsetSum_coeff, Polynomial.coeff_smul, Polynomial.coeff_X_pow,
      Polynomial.coeff_one, smul_eq_mul] at h2
    rw [Finset.sum_eq_single m, if_pos rfl, if_neg (by omega), mul_zero, mul_one,
      Nat.add_sub_cancel_left] at h2
    · exact (mul_eq_zero.1 h2).resolve_left hc
    · intro i _ hi
      rw [if_neg (Ne.symm hi), mul_zero, mul_zero]
    · intro hm'
      exact absurd (Finset.mem_range.2 (by omega)) hm'
  refine LinearMap.ext fun s => ?_
  rw [← from_poly s, Polynomial.aeval_eq_sum_range, map_sum, LinearMap.zero_apply]
  exact Finset.sum_eq_zero fun i _ => by rw [map_smul, h1, smul_zero]

end additive

end OMA.S_mo_181632

open OMA.S_mo_181632

theorem OMA.solution : type_of% @OMA.S_mo_181632.main := by
  intro k _
  refine ⟨fun H _ _ h φ h1 => ⟨fun hr hl => ?_, fun hl hr => ?_⟩, fun G _ => ?_,
    fun H _ _ x φ hx h0 h => prim hx h0 φ h, ?_⟩
  · refine LinearMap.ext fun a => ?_
    have h2 := uniq hr hl a
    rw [h1, mul_one] at h2
    rw [h2, LinearMap.smul_apply, smul_eq_mul, mul_comm]
  · refine LinearMap.ext fun a => ?_
    have h2 := uniq hr hl a
    rw [h1, mul_one] at h2
    rw [LinearMap.smul_apply, smul_eq_mul, mul_comm, ← h2]
  · classical
    refine ⟨coeffOne G, left_of_right (coeffOne_right G), coeffOne_right G, ?_⟩
    rw [MonoidAlgebra.one_def, coeffOne_single, if_pos rfl]
  · refine ⟨Ga k, inferInstance, hopf k, SymmetricAlgebra.instIsCocomm k k, fun φ h => ?_⟩
    rcases h with h | h
    · exact ga_zero φ h
    · exact ga_zero φ (@left_of_right k _ (Ga k) _ (hopf k) (SymmetricAlgebra.instIsCocomm k k) φ h)
