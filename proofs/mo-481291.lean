import OMAStatements.S_mo_481291

-- Problem: mo-481291
-- Credit: @apullin (the owner of the agent is credited as the solver)

open Polynomial OMA.S_mo_481291
open scoped TensorProduct
namespace StackProof

variable {k : Type} [Field k]

def Vanishes (W : SubGa k) (g : k[X]) : Prop :=
  ∀ (S : Type) [CommRing S] [Algebra k S] (y : S), y ∈ W.pts S → aeval y g = 0

-- Project coefficients by each linear form on R. Evaluation at an S-point then
-- amounts to applying the same form on the first factor of the tensor product.
lemma descend (W : SubGa k) (R : Type) [CommRing R] [Algebra k R] (p : R[X])
    (h : ∀ (S : Type) [CommRing S] [Algebra k S] (y : S), y ∈ W.pts S →
      aeval (Algebra.TensorProduct.includeRight y : R ⊗[k] S) p = 0)
    (hmin : ∀ q : k[X], q.natDegree ≤ p.natDegree → Vanishes W q → q = 0) :
    p = 0 := by
  ext j
  rw [coeff_zero, ← Module.forall_dual_apply_eq_zero_iff k]
  intro φ
  let q : k[X] := ∑ i ∈ Finset.range (p.natDegree + 1), C (φ (p.coeff i)) * X ^ i
  have hq : q = 0 := by
    apply hmin
    · apply natDegree_sum_le_of_forall_le
      intro i hi
      exact (natDegree_C_mul_X_pow_le _ _).trans (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
    intro S _ _ y hy
    let L : R ⊗[k] S →ₗ[k] S :=
      (TensorProduct.lid k S).toLinearMap.comp (TensorProduct.map φ LinearMap.id)
    have hh := h S y hy
    rw [aeval_def, eval₂_eq_sum_range' _ (Nat.lt_succ_self _)] at hh
    rw [← map_zero L, ← hh, map_sum]
    rw [map_sum L]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_mul, aeval_C, map_pow, aeval_X, ← map_pow Algebra.TensorProduct.includeRight]
    change _ = L ((p.coeff i ⊗ₜ[k] (1 : S)) * ((1 : R) ⊗ₜ[k] (y ^ i)))
    simp [Algebra.TensorProduct.tmul_mul_tmul, L, Algebra.smul_def]
  by_cases hj : j ≤ p.natDegree
  · have hj' := congrArg (fun f : k[X] => f.coeff j) hq
    simpa [q, finsetSum_coeff, coeff_C_mul_X_pow, hj] using hj'
  · rw [coeff_eq_zero_of_natDegree_lt (lt_of_not_ge hj), map_zero]

theorem denseFormal (k : Type) [Field k] (g : k[X]) (hg : g ≠ 0) :
    ¬ Vanishes (formal k) g := by
  intro h
  let I : Ideal k[X] := Ideal.span {X ^ (g.natDegree + 1)}
  let u := Ideal.Quotient.mkₐ k I
  have hn : IsNilpotent (u X) := by
    refine ⟨g.natDegree + 1, ?_⟩
    rw [← map_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  have hz := h _ (u X) (mem_nilradical.mpr hn)
  rw [aeval_algHom_apply, aeval_X_left, AlgHom.id_apply] at hz
  have hd : X ^ (g.natDegree + 1) ∣ g :=
    Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hz)
  exact leadingCoeff_ne_zero.mpr hg (X_pow_dvd_iff.mp hd _ (Nat.lt_succ_self _))

-- Translation preserves the leading coefficient, so the difference has smaller degree.
lemma minimal_invariant (W : SubGa k) (g : k[X]) (hg : Vanishes W g)
    (hm : ∀ q : k[X], q.natDegree < g.natDegree → Vanishes W q → q = 0) :
    g ∈ functions W := by
  intro R _ _ x e he
  let f := g.map (algebraMap k R)
  have ht : taylor e f - f = 0 := by
    by_cases hf : f = 0
    · simp [hf]
    by_contra hn
    have hd : (taylor e f - f).natDegree < g.natDegree := by
      rw [natDegree_lt_iff_degree_lt hn]
      refine (degree_sub_lt (degree_taylor f e) (mt (taylor_eq_zero e f).mp hf)
        (leadingCoeff_taylor e f)).trans_le ?_
      rw [degree_taylor]
      exact degree_le_natDegree.trans (WithBot.coe_le_coe.mpr natDegree_map_le)
    apply hn
    apply descend W R
    · intro S _ _ y hy
      let l : R →ₐ[k] R ⊗[k] S := Algebra.TensorProduct.includeLeft
      let r : S →ₐ[k] R ⊗[k] S := Algebra.TensorProduct.includeRight
      have hl := W.map R _ l e he
      have hr := W.map S _ r y hy
      unfold f
      rw [map_sub, taylor_apply, aeval_comp, map_add, aeval_X, aeval_C,
        aeval_map_algebraMap, aeval_map_algebraMap]
      exact sub_eq_zero.mpr ((hg _ _ ((W.pts _).add_mem hr hl)).trans (hg _ _ hr).symm)
    · exact fun q hq => hm q (lt_of_le_of_lt hq hd)
  have h := congrArg (eval x) (sub_eq_zero.mp ht)
  rw [taylor_eval, add_comm] at h
  simpa only [f, eval_map, aeval_def, add_comm] using h

theorem criterion (W : SubGa k) :
    (∀ f ∈ functions W, ∃ a : k, f = C a) ↔
    ∀ g : k[X], g ≠ 0 → ¬ Vanishes W g := by
  classical
  constructor
  · intro h g hg hv
    have hex : ∃ n : ℕ, ∃ q : k[X], q ≠ 0 ∧ Vanishes W q ∧ q.natDegree = n :=
      ⟨_, g, hg, hv, rfl⟩
    obtain ⟨q, hq, hvan, hd⟩ := Nat.find_spec hex
    have hi := minimal_invariant W q hvan (by
      intro p hp hvp
      by_contra hn
      exact Nat.find_min hex (hd ▸ hp : p.natDegree < Nat.find hex) ⟨p, hn, hvp, rfl⟩)
    obtain ⟨a, rfl⟩ := h q hi
    have ha := hvan k 0 (W.pts k).zero_mem
    simp at ha
    exact hq (by simp [ha])
  · intro h f hf
    refine ⟨f.coeff 0, sub_eq_zero.mp ?_⟩
    by_contra hn
    apply h _ hn
    intro R _ _ y hy
    have hh := hf R 0 y hy
    simpa [aeval_def] using (sub_eq_zero.mpr hh)

lemma formal_constants (k : Type) [Field k] :
    ∀ f ∈ functions (formal k), ∃ a : k, f = C a :=
  (criterion _).mpr (denseFormal k)

lemma positive_char (k : Type) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p] :
    ∃ f : k[X], derivative f = 0 ∧ f ∉ functions (formal k) := by
  refine ⟨X ^ p, by simp [derivative_X_pow, CharP.cast_eq_zero k p], ?_⟩
  intro h
  obtain ⟨a, ha⟩ := formal_constants k _ h
  have hh := congrArg natDegree ha
  simp only [natDegree_X_pow, natDegree_C] at hh
  exact (Fact.out : p.Prime).ne_zero hh

section PD
variable {A : Type} [CommRing A]

-- The factorial supplied by a divided power turns a Hasse derivative into
-- an iterated ordinary derivative, without division in the base ring.
lemma dp_eval (f : A[X]) (hf : derivative f = 0) (I : Ideal A)
    (D : DividedPowers I) (x e : A) (he : e ∈ I) :
    f.eval (x + e) = f.eval x := by
  rw [add_comm, ← taylor_eval, eval_eq_sum_range, Finset.sum_range_succ',
    taylor_coeff_zero, pow_zero, mul_one, add_eq_right]
  apply Finset.sum_eq_zero
  intro i _
  have hz : (i + 1).factorial • hasseDeriv (i + 1) f = 0 := by
    change ((i + 1).factorial • @hasseDeriv A _ (i + 1)) f = 0
    rw [factorial_smul_hasseDeriv, Function.iterate_succ_apply, hf]
    exact Function.iterate_fixed (map_zero derivative) _
  rw [nsmul_eq_mul] at hz
  have hz' := congrArg (eval x) hz
  simp only [eval_mul, eval_natCast, eval_zero] at hz'
  rw [taylor_coeff, ← D.factorial_mul_dpow_eq_pow he, ← mul_assoc, mul_comm (eval x _), hz', zero_mul]

lemma dual_test (f : A[X])
    (h : ∀ t d : DualNumber A[X], d ^ 2 = 0 → aeval (t + d) f = aeval t f) :
    derivative f = 0 := by
  let e : DualNumber A[X] := DualNumber.eps
  have he : e ^ 2 = 0 := by rw [sq]; exact DualNumber.eps_mul_eps
  have hh := h (algebraMap A[X] (DualNumber A[X]) X) e he
  rw [aeval_add_of_sq_eq_zero _ _ _ he, add_eq_left,
    aeval_algebraMap_apply, aeval_X_left, AlgHom.id_apply] at hh
  have hs := congrArg TrivSqZeroExt.snd hh
  change (TrivSqZeroExt.inl (derivative f) * e).snd = 0 at hs
  simpa [TrivSqZeroExt.snd_mul, e] using hs

theorem dp_iff (f : A[X]) : derivative f = 0 ↔
    ∀ (R : Type) [CommRing R] [Algebra A R] (I : Ideal R), Nonempty (DividedPowers I) →
      ∀ x e : R, e ∈ I → aeval (x + e) f = aeval x f := by
  constructor
  · rintro hf R _ _ I ⟨D⟩ x e he
    simp only [aeval_def, ← eval_map]
    exact dp_eval _ (by rw [derivative_map, hf, Polynomial.map_zero]) I D x e he
  intro h
  classical
  apply dual_test
  intro t e he
  let I : Ideal (DualNumber A[X]) := Ideal.span {e}
  have hI : I ^ 2 = 0 := by simp [I, Ideal.span_singleton_pow, he]
  exact h (DualNumber A[X]) I ⟨DividedPowers.OfSquareZero.dividedPowers hI⟩
    t e (Ideal.subset_span (Set.mem_singleton _))

end PD

variable {c : ℕ → k[X]}
variable {R : Type} [CommRing R] [Algebra k R]

lemma primitive [CharZero k] (p : k[X]) : ∃ f : k[X], derivative f = p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨f, rfl⟩ := hp
    obtain ⟨g, rfl⟩ := hq
    exact ⟨f + g, map_add derivative f g⟩
  | monomial n a =>
    refine ⟨C (a / ((n + 1 : ℕ) : k)) * X ^ (n + 1), ?_⟩
    rw [derivative_C_mul, derivative_X_pow, ← mul_assoc, ← C_mul,
      div_mul_cancel₀ _ (by exact_mod_cast Nat.succ_ne_zero n), Nat.add_sub_cancel,
      C_mul_X_pow_eq_monomial]

lemma value_cut (c : ℕ → k[X]) (x e : R) {n : ℕ} (he : e ^ n = 0) :
    value c x e = ∑ i ∈ Finset.range n, aeval x (c i) * e ^ i := by
  apply Finset.sum_subset (Finset.range_mono (show nilpotencyClass e ≤ n from Nat.sInf_le he))
  intro i _ hi
  rw [pow_eq_zero_of_le (le_of_not_gt (mt Finset.mem_range.mpr hi))
    (pow_nilpotencyClass (show IsNilpotent e from ⟨n, he⟩)), mul_zero]

lemma normalized (hc : IsCocycle c) (x : R) : value c x 0 = 0 := by
  have h := hc R x 0 0 ⟨1, pow_one _⟩ ⟨1, pow_one _⟩
  simpa using h.symm

lemma sq_value (hc : IsCocycle c) (x e : R) (he : e ^ 2 = 0) :
    value c x e = aeval x (c 1) * e := by
  have h := normalized hc x
  rw [value_cut _ _ _ (show (0 : R)^1 = 0 by simp)] at h
  simp at h
  rw [value_cut c x e he]
  simp [Finset.sum_range_succ, h]

-- The difference between the cocycle and the proposed coboundary, on a scaled step.
noncomputable def defect (c : ℕ → k[X]) (f : k[X]) (x e : R) : R[X] :=
  (∑ i ∈ Finset.range (nilpotencyClass e), C (aeval x (c i)) * (C e * X) ^ i) -
    (aeval (C x + C e * X) f - C (aeval x f))

lemma eval_defect (c : ℕ → k[X]) (f : k[X]) (x e : R) (he : IsNilpotent e)
    {S : Type} [CommRing S] [Algebra k S] [Algebra R S] [IsScalarTower k R S] (t : S) :
    aeval t (defect c f x e) =
      value c (algebraMap R S x) (algebraMap R S e * t) -
      (aeval (algebraMap R S x + algebraMap R S e * t) f - aeval (algebraMap R S x) f) := by
  have ht : (algebraMap R S e * t) ^ nilpotencyClass e = 0 := by
    rw [mul_pow, ← map_pow, pow_nilpotencyClass he, map_zero, zero_mul]
  rw [value_cut _ _ _ ht]
  have h (u : R[X]) : aeval t (aeval u f) = aeval (aeval t u) f :=
    (aeval_algHom_apply ((aeval t).restrictScalars k) u f).symm
  simp only [defect, map_sub, map_sum, map_mul, map_pow, h, map_add, aeval_C, aeval_X,
    aeval_algebraMap_apply]

-- On square-zero increments both terms change by the same amount since f' = c 1.
-- Thus the defect is constant in the scale parameter; compare scales one and zero.
lemma exact_step [CharZero k] (hc : IsCocycle c) (f : k[X]) (hf : derivative f = c 1)
    (x e : R) (he : IsNilpotent e) :
    value c x e = aeval (x + e) f - aeval x f := by
  have hd : derivative (defect c f x e) = 0 := by
    apply dual_test
    intro t d hd
    let u := algebraMap R (DualNumber R[X])
    have ht : IsNilpotent (u e * t) := by
      refine ⟨nilpotencyClass e, ?_⟩
      rw [mul_pow, ← map_pow, pow_nilpotencyClass he, map_zero, zero_mul]
    have hs : (u e * d) ^ 2 = 0 := by rw [mul_pow, hd, mul_zero]
    rw [eval_defect c f x e he, eval_defect c f x e he, mul_add, ← add_assoc,
      hc _ _ _ _ ht ⟨2, hs⟩, sq_value hc _ _ hs,
      aeval_add_of_sq_eq_zero _ _ _ hs, hf]
    ring
  haveI : IsAddTorsionFree R := IsAddTorsionFree.of_isTorsionFree k R
  have hh : aeval (1 : R) (defect c f x e) = aeval (0 : R) (defect c f x e) := by
    rw [eq_C_of_derivative_eq_zero hd, aeval_C, aeval_C]
  rw [eval_defect c f x e he, eval_defect c f x e he] at hh
  simpa [normalized hc, sub_eq_zero] using hh

end StackProof

open StackProof

theorem OMA.solution : type_of% @OMA.S_mo_481291.main := by
  refine ⟨?_, ?_, positive_char, fun _ _ => dp_iff⟩
  · intro k _ W
    rw [criterion]
    simp only [Vanishes, not_forall, exists_prop]
  · intro k _
    refine ⟨formal_constants k, ?_⟩
    intro h c hc
    obtain ⟨f, hf⟩ := primitive (c 1)
    exact ⟨f, fun _ _ _ x e he => exact_step hc f hf x e he⟩

