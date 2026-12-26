import OMAStatements.S_mo_87791

open OMA.S_mo_87791

namespace OMA.P87791

open MvPolynomial

section general

variable {F ι J : Type} [Field F] (w : ι → ℕ)

/-- The linear part in degree `k`. -/
noncomputable def lin (k : ℕ) : MvPolynomial ι F →ₗ[F] ({v : ι // w v = k} → F) :=
  LinearMap.pi fun v => lcoeff F (Finsupp.single v.1 1)

lemma lin_apply (k : ℕ) (p : MvPolynomial ι F) (v) :
    lin w k p v = coeff (Finsupp.single v.1 1) p := rfl

lemma lin_mul (k : ℕ) (p q : MvPolynomial ι F) :
    lin w k (p * q) = coeff 0 p • lin w k q + coeff 0 q • lin w k p := by
  classical
  ext v
  rw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply, lin_apply, lin_apply, lin_apply, coeff_mul,
    Finsupp.antidiagonal_single, Finset.sum_map]
  rw [show (Finset.HasAntidiagonal.antidiagonal 1 : Finset (ℕ × ℕ)) = {(0, 1), (1, 0)} from rfl, Finset.sum_pair (by simp)]
  simp [mul_comm]

lemma lin_ne {k d : ℕ} {p : MvPolynomial ι F} (hp : IsWeightedHomogeneous w p d) (h : d ≠ k) :
    lin w k p = 0 := by
  ext v
  rw [lin_apply, Pi.zero_apply]
  by_contra h0
  have := hp h0
  rw [Finsupp.weight_single] at this
  exact h (this.symm.trans (by simpa using v.2))

variable (hfin : ∀ k, Finite {v : ι // w v = k})

include hfin in
lemma span_of_adjoin {d : J → ℕ} {y : J → MvPolynomial ι F}
    (hy : ∀ j, IsWeightedHomogeneous w (y j) (d j)) (h : Algebra.adjoin F (Set.range y) = ⊤) (k : ℕ) :
    Submodule.span F (Set.range fun j : {j // d j = k} => lin w k (y j.1)) = ⊤ := by
  classical
  set S := Submodule.span F (Set.range fun j : {j // d j = k} => lin w k (y j.1)) with hS
  have key : ∀ p : MvPolynomial ι F, lin w k p ∈ S := by
    intro p
    have hp : p ∈ Algebra.adjoin F (Set.range y) := by rw [h]; trivial
    induction hp using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨j, rfl⟩ := hx
      by_cases hj : d j = k
      · exact Submodule.subset_span ⟨⟨j, hj⟩, rfl⟩
      · rw [lin_ne w (hy j) hj]; exact S.zero_mem
    | algebraMap r =>
      have : lin w k (algebraMap F (MvPolynomial ι F) r) = 0 := by
        ext v
        rw [lin_apply, algebraMap_eq, coeff_C, if_neg]
        · rfl
        · intro h0
          have := DFunLike.congr_fun h0 v.1
          simp at this
      rw [this]; exact S.zero_mem
    | add a b _ _ ha hb => rw [map_add]; exact S.add_mem ha hb
    | mul a b _ _ ha hb =>
      rw [lin_mul]; exact S.add_mem (S.smul_mem _ hb) (S.smul_mem _ ha)
  rw [eq_top_iff]
  intro f _
  have := hfin k
  have := Fintype.ofFinite {v : ι // w v = k}
  have e : f = ∑ v, f v • lin w k (X v.1) := by
    ext u
    rw [Finset.sum_apply, Finset.sum_eq_single u]
    · simp [lin_apply]
    · intro v _ hv
      have : v.1 ≠ u.1 := fun h => hv (Subtype.ext h)
      simp [lin_apply, coeff_X, Finsupp.single_left_inj, this]
    · simp
  rw [e]
  exact S.sum_mem fun v _ => S.smul_mem _ (key _)

variable (hw : ∀ i, 1 ≤ w i)

include hw in
lemma lt_of_mem {m : ι →₀ ℕ} {i j : ι} (hi : i ∈ m.support)
    (hm : m ≠ Finsupp.single i 1) : w i < Finsupp.weight w m := by
  classical
  obtain ⟨r, hr⟩ : ∃ r, m = Finsupp.single i 1 + r := by
    refine ⟨m - Finsupp.single i 1, ?_⟩
    rw [add_tsub_cancel_of_le]
    rw [Finsupp.single_le_iff]
    exact Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 hi)
  have hr0 : r ≠ 0 := by
    rintro rfl
    exact hm (by rw [hr, add_zero])
  obtain ⟨l, hl⟩ := Finsupp.support_nonempty_iff.2 hr0
  have h1 : w l ≤ Finsupp.weight w r :=
    Finsupp.le_weight_of_ne_zero' w (Finsupp.mem_support_iff.1 hl)
  rw [hr, map_add, Finsupp.weight_single]
  have := hw l
  simp only [smul_eq_mul, one_mul]
  omega

include hw in
lemma adjoin_of_span {d : J → ℕ} {y : J → MvPolynomial ι F}
    (hy : ∀ j, IsWeightedHomogeneous w (y j) (d j))
    (h : ∀ k, Submodule.span F (Set.range fun j : {j // d j = k} => lin w k (y j.1)) = ⊤) :
    Algebra.adjoin F (Set.range y) = ⊤ := by
  classical
  have key : ∀ k, ∀ i, w i = k → (X i : MvPolynomial ι F) ∈ Algebra.adjoin F (Set.range y) := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro i hi
      have h1 : lin w k (X i) ∈
          Submodule.span F (Set.range fun j : {j // d j = k} => lin w k (y j.1)) := by
        rw [h k]; trivial
      obtain ⟨c, hc⟩ := (Finsupp.mem_span_range_iff_exists_finsupp).1 h1
      set q : MvPolynomial ι F := c.sum fun j a => a • y j.1 with hq
      have hqA : q ∈ Algebra.adjoin F (Set.range y) :=
        Subalgebra.sum_mem _ fun j _ => Subalgebra.smul_mem _
          (Algebra.subset_adjoin (Set.mem_range_self j.1)) _
      have hqH : IsWeightedHomogeneous w q k := by
        rw [← mem_weightedHomogeneousSubmodule]
        refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_
        rw [mem_weightedHomogeneousSubmodule]
        have := hy j.1
        rwa [j.2] at this
      have hql : lin w k q = lin w k (X i) := by
        rw [← hc, hq, Finsupp.sum, Finsupp.sum, map_sum]
        exact Finset.sum_congr rfl fun j _ => map_smul _ _ _
      have hr : X i - q ∈ Algebra.adjoin F (Set.range y) := by
        have hH : IsWeightedHomogeneous w (X i - q) k := by
          rw [← mem_weightedHomogeneousSubmodule]
          refine Submodule.sub_mem _ ?_ hqH
          rw [mem_weightedHomogeneousSubmodule, ← hi]
          exact isWeightedHomogeneous_X F w i
        have hsum := MvPolynomial.as_sum (X i - q : MvPolynomial ι F)
        rw [hsum]
        refine Subalgebra.sum_mem _ fun m hm => ?_
        have hm0 : coeff m (X i - q) ≠ 0 := mem_support_iff.1 hm
        have hmk := hH hm0
        rw [monomial_eq]
        refine Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _) ?_
        refine Subalgebra.prod_mem _ fun j hj => Subalgebra.pow_mem _ ?_ _
        by_cases hs : m = Finsupp.single j 1
        · exfalso
          apply hm0
          have hj : w j = k := by
            rw [← hmk, hs, Finsupp.weight_single]; simp
          have := congrFun (sub_eq_zero.2 hql.symm) ⟨j, hj⟩
          rw [← map_sub, lin_apply] at this
          rw [hs]; exact this
        · have := lt_of_mem w hw (j := j) hj hs
          rw [hmk] at this
          exact ih _ this j rfl
      have := Subalgebra.add_mem _ hr hqA
      rwa [sub_add_cancel] at this
  rw [eq_top_iff, ← adjoin_range_X, Algebra.adjoin_le_iff]
  rintro _ ⟨i, rfl⟩
  exact key _ i rfl

include hw hfin in
lemma finite_weight (k : ℕ) : {m : ι →₀ ℕ | Finsupp.weight w m = k}.Finite := by
  classical
  have hS : {v : ι | w v ≤ k}.Finite := by
    have : {v : ι | w v ≤ k} = ⋃ j ∈ Set.Iic k, {v | w v = j} := by ext; simp
    rw [this]
    refine (Set.finite_Iic k).biUnion fun j _ => ?_
    have : Finite {v | w v = j} := hfin j
    exact Set.toFinite {v | w v = j}
  refine (Set.finite_Iic (∑ i ∈ hS.toFinset, Finsupp.single i k)).subset fun m hm => ?_
  have hm : Finsupp.weight w m = k := hm
  rw [Set.mem_Iic, Finsupp.le_def]
  intro i
  by_cases hi : m i = 0
  · rw [hi]; exact Nat.zero_le _
  · have h1 : w i ≤ k := hm ▸ Finsupp.le_weight_of_ne_zero' w hi
    have h2 : m i ≤ k := hm ▸ Finsupp.le_weight w (by have := hw i; omega) m
    rw [Finsupp.finsetSum_apply, Finset.sum_eq_single i]
    · simpa using h2
    · intro j _ hj
      rw [Finsupp.single_eq_of_ne (Ne.symm hj)]
    · intro h
      exact absurd (hS.mem_toFinset.2 h1) h

lemma aeval_homog {κ : Type} {d : κ → ℕ} {y : κ → MvPolynomial ι F}
    (hy : ∀ j, IsWeightedHomogeneous w (y j) (d j)) {p : MvPolynomial κ F} {k : ℕ}
    (hp : IsWeightedHomogeneous d p k) : IsWeightedHomogeneous w (aeval y p) k := by
  classical
  rw [aeval_def, eval₂_eq]
  refine IsWeightedHomogeneous.sum _ _ _ fun m hm => ?_
  have hk := hp (mem_support_iff.1 hm)
  have h1 : IsWeightedHomogeneous w (∏ i ∈ m.support, y i ^ m i) k := by
    have := IsWeightedHomogeneous.prod m.support (fun i => y i ^ m i) (fun i => m i • d i)
      (w := w) fun i _ => (hy i).pow (m i)
    rwa [show ∑ i ∈ m.support, m i • d i = k by
      rw [← hk, Finsupp.weight_apply]; rfl] at this
  have := (isWeightedHomogeneous_C w (coeff m p)).mul h1
  rwa [zero_add] at this

include hw hfin in
lemma endo_inj {y : ι → MvPolynomial ι F} (hy : ∀ j, IsWeightedHomogeneous w (y j) (w j))
    (hs : Function.Surjective (aeval y : MvPolynomial ι F →ₐ[F] MvPolynomial ι F)) :
    Function.Injective (aeval y : MvPolynomial ι F →ₐ[F] MvPolynomial ι F) := by
  classical
  set φ : MvPolynomial ι F →ₐ[F] MvPolynomial ι F := aeval y with hφ
  have hcomp : ∀ k p, weightedHomogeneousComponent w k (φ p) =
      φ (weightedHomogeneousComponent w k p) := by
    intro k p
    induction p using MvPolynomial.induction_on' with
    | monomial m a =>
      have h1 := isWeightedHomogeneous_monomial w m a rfl
      have h2 := aeval_homog w hy h1
      by_cases hk : Finsupp.weight w m = k
      · subst hk
        rw [h1.weightedHomogeneousComponent_same]
        exact h2.weightedHomogeneousComponent_same
      · rw [h1.weightedHomogeneousComponent_ne _ (Ne.symm hk), map_zero]
        exact h2.weightedHomogeneousComponent_ne _ (Ne.symm hk)
    | add p q hp hq => rw [map_add, map_add, map_add, map_add, hp, hq]
  rw [injective_iff_map_eq_zero]
  intro p hp
  have hk : ∀ k, weightedHomogeneousComponent w k p = 0 := by
    intro k
    set W := weightedHomogeneousSubmodule F w k with hW
    have : FiniteDimensional F W := by
      have hf := finite_weight w hfin hw k
      have : Finite {m : ι →₀ ℕ | Finsupp.weight w m = k} := hf
      have hle : W ≤ Submodule.span F ((fun m => monomial m (1 : F)) ''
          {m : ι →₀ ℕ | Finsupp.weight w m = k}) := by
        intro q hq
        rw [q.as_sum]
        refine Submodule.sum_mem _ fun m hm => ?_
        have : monomial m (coeff m q) = coeff m q • monomial m (1 : F) := by
          rw [smul_monomial, smul_eq_mul, mul_one]
        rw [this]
        refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨m, ?_, rfl⟩)
        exact hq (mem_support_iff.1 hm)
      have := FiniteDimensional.span_of_finite F (hf.image fun m => monomial m (1 : F))
      exact Submodule.finiteDimensional_of_le hle
    let ψ : W →ₗ[F] W := φ.toLinearMap.restrict fun q hq => aeval_homog w hy hq
    have hψ : Function.Surjective ψ := by
      rintro ⟨q, hq⟩
      obtain ⟨r, hr⟩ := hs q
      refine ⟨⟨weightedHomogeneousComponent w k r, weightedHomogeneousComponent_mem w r k⟩, ?_⟩
      apply Subtype.ext
      show φ (weightedHomogeneousComponent w k r) = q
      rw [← hcomp, hr]
      exact IsWeightedHomogeneous.weightedHomogeneousComponent_same hq
    have hi := LinearMap.injective_iff_surjective.2 hψ
    have h0 : ψ ⟨weightedHomogeneousComponent w k p, weightedHomogeneousComponent_mem w p k⟩ = 0 := by
      apply Subtype.ext
      show φ (weightedHomogeneousComponent w k p) = 0
      rw [← hcomp, hp, map_zero]
    exact congrArg Subtype.val (hi (h0.trans (map_zero ψ).symm))
  rw [← sum_weightedHomogeneousComponent w p, finsum_eq_zero_of_forall_eq_zero hk]

include hw hfin in
/-- The criterion for homogeneous generators. -/
theorem criterion {κ : Type} {d : κ → ℕ} (e : κ ≃ ι) (he : ∀ n, w (e n) = d n)
    {y : κ → MvPolynomial ι F} (hy : ∀ n, IsWeightedHomogeneous w (y n) (d n)) :
    Function.Bijective (aeval y : MvPolynomial κ F →ₐ[F] MvPolynomial ι F) ↔
      ∀ k, LinearIndependent F fun n : {n // d n = k} => lin w k (y n.1) := by
  classical
  have hsurj : Function.Surjective (aeval y : MvPolynomial κ F →ₐ[F] MvPolynomial ι F) ↔
      ∀ k, LinearIndependent F fun n : {n // d n = k} => lin w k (y n.1) := by
    have h1 : Function.Surjective (aeval y : MvPolynomial κ F →ₐ[F] MvPolynomial ι F) ↔
        Algebra.adjoin F (Set.range y) = ⊤ := by
      have h0 : Algebra.adjoin F (Set.range y) =
          (aeval y : MvPolynomial κ F →ₐ[F] MvPolynomial ι F).range :=
        Algebra.adjoin_range_eq_range_aeval F y
      rw [h0]
      exact (AlgHom.range_eq_top (aeval y : MvPolynomial κ F →ₐ[F] MvPolynomial ι F)).symm
    have h2 : Algebra.adjoin F (Set.range y) = ⊤ ↔ ∀ k, Submodule.span F
        (Set.range fun j : {j // d j = k} => lin w k (y j.1)) = ⊤ :=
      ⟨span_of_adjoin w hfin hy, adjoin_of_span w hw hy⟩
    rw [h1, h2]
    refine forall_congr' fun k => ?_
    have := hfin k
    have i1 := Fintype.ofFinite {v : ι // w v = k}
    let ek : {n // d n = k} ≃ {v : ι // w v = k} := e.subtypeEquiv fun n => by rw [he]
    have i2 : Fintype {n // d n = k} := Fintype.ofEquiv _ ek.symm
    have hc : Fintype.card {n // d n = k} = Module.finrank F ({v : ι // w v = k} → F) := by
      rw [Module.finrank_fintype_fun_eq_card, Fintype.card_congr ek]
    exact ⟨fun h => linearIndependent_of_top_le_span_of_card_eq_finrank h.ge hc,
      fun h => h.span_eq_top_of_card_eq_finrank' hc⟩
  rw [← hsurj]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  let y' : ι → MvPolynomial ι F := fun i => y (e.symm i)
  have hy' : ∀ i, IsWeightedHomogeneous w (y' i) (w i) := by
    intro i
    have := hy (e.symm i)
    rwa [← he, e.apply_symm_apply] at this
  have hc : ∀ p : MvPolynomial κ F, (aeval y p : MvPolynomial ι F) = aeval y' (rename e p) := by
    intro p
    rw [aeval_rename]
    congr 2
    funext n
    simp [y']
  have hs : Function.Surjective (aeval y' : MvPolynomial ι F →ₐ[F] MvPolynomial ι F) := by
    intro q
    obtain ⟨p, hp⟩ := h q
    exact ⟨rename e p, by rw [← hc, hp]⟩
  intro p q hpq
  rw [hc, hc] at hpq
  exact rename_injective e e.injective (endo_inj w hfin hw hy' hs hpq)

include hfin in
theorem minimal {d : J → ℕ} {y : J → MvPolynomial ι F}
    (hy : ∀ j, IsWeightedHomogeneous w (y j) (d j)) (h : Algebra.adjoin F (Set.range y) = ⊤) :
    ∃ g : ι → J, Function.Injective g ∧ ∀ i, d (g i) = w i := by
  classical
  have key : ∀ k, ∃ g : {v : ι // w v = k} → {j // d j = k}, Function.Injective g := by
    intro k
    have hs := span_of_adjoin w hfin hy h k
    have := hfin k
    have i1 := Fintype.ofFinite {v : ι // w v = k}
    obtain ⟨b, hb, hsp, hli⟩ := exists_linearIndependent F
      (Set.range fun j : {j // d j = k} => lin w k (y j.1))
    rw [hs] at hsp
    have hfb : Finite b := hli.finite
    have := Fintype.ofFinite b
    let bb : Module.Basis b F ({v : ι // w v = k} → F) :=
      Module.Basis.mk hli (by rw [Subtype.range_coe, hsp])
    have hcard : Fintype.card {v : ι // w v = k} = Fintype.card b := by
      rw [← Module.finrank_eq_card_basis bb, Module.finrank_fintype_fun_eq_card]
    let eq := Fintype.equivOfCardEq hcard
    choose f hf using fun x : b => hb x.2
    refine ⟨fun v => f (eq v), fun v v' hv => eq.injective (Subtype.ext ?_)⟩
    rw [← hf, ← hf]
    exact congrArg (fun j : {j // d j = k} => lin w k (y j.1)) hv
  choose g hg using key
  refine ⟨fun i => (g (w i) ⟨i, rfl⟩).1, fun i i' hii => ?_, fun i => (g (w i) ⟨i, rfl⟩).2⟩
  have hii : (g (w i) ⟨i, rfl⟩).1 = (g (w i') ⟨i', rfl⟩).1 := hii
  have hd : w i' = w i := by
    rw [← (g (w i) ⟨i, rfl⟩).2, ← (g (w i') ⟨i', rfl⟩).2, hii]
  have h1 : ∀ k (hk : w i' = k), (g (w i') ⟨i', rfl⟩).1 = (g k ⟨i', hk⟩).1 := by
    rintro k rfl; rfl
  rw [h1 _ hd] at hii
  exact congrArg Subtype.val (hg _ (Subtype.ext hii))

end general

/-! ### The numbers `2^s - 1` -/

lemma I_even (k : ℕ) (hk : 1 ≤ k) : ∀ s : ℕ, 2 * k ≠ 2 ^ s - 1 := by
  intro s h
  have h2 := Nat.one_le_two_pow (n := s)
  cases s with
  | zero => simp at h; omega
  | succ s => rw [pow_succ] at h h2; omega

lemma I_odd (k : ℕ) : (∀ s : ℕ, 2 * k + 1 ≠ 2 ^ s - 1) ↔ ∀ s : ℕ, k ≠ 2 ^ s - 1 := by
  constructor
  · intro h s hk
    apply h (s + 1)
    have h2 := Nat.one_le_two_pow (n := s)
    rw [pow_succ]; omega
  · intro h s hk
    cases s with
    | zero => simp at hk
    | succ s =>
      apply h s
      have h2 := Nat.one_le_two_pow (n := s)
      rw [pow_succ] at hk; omega

lemma I_pos (n : I) : 2 ≤ n.1 := by
  have h0 := n.2 0
  have h1 := n.2 1
  norm_num at h0 h1
  omega

def fwd (n : I) : P ⊕ I :=
  if h : n.1 % 2 = 0 then .inl ⟨n.1 / 2, by have := I_pos n; omega⟩
  else .inr ⟨n.1 / 2, (I_odd _).1 (by
    have := n.2; rwa [show n.1 = 2 * (n.1 / 2) + 1 by omega] at this)⟩

def bwd : P ⊕ I → I
  | .inl k => ⟨2 * k.1, I_even k.1 k.2⟩
  | .inr k => ⟨2 * k.1 + 1, (I_odd k.1).2 k.2⟩

lemma bf (n : I) : bwd (fwd n) = n := by
  unfold fwd
  split
  · apply Subtype.ext; show 2 * (n.1 / 2) = n.1; omega
  · apply Subtype.ext; show 2 * (n.1 / 2) + 1 = n.1; omega

lemma fb (x : P ⊕ I) : fwd (bwd x) = x := by
  rcases x with k | k
  · have h : (bwd (.inl k)).1 % 2 = 0 := by show 2 * k.1 % 2 = 0; omega
    unfold fwd
    rw [dif_pos h]
    congr 1
    apply Subtype.ext; show 2 * k.1 / 2 = k.1; omega
  · have h : ¬ (bwd (.inr k)).1 % 2 = 0 := by show ¬ (2 * k.1 + 1) % 2 = 0; omega
    unfold fwd
    rw [dif_neg h]
    congr 1
    apply Subtype.ext; show (2 * k.1 + 1) / 2 = k.1; omega

def eqv : I ≃ P ⊕ I := ⟨fwd, bwd, bf, fb⟩

lemma wt_eqv (n : I) : wt (eqv n) = n.1 / 2 := by
  show wt (fwd n) = _
  unfold fwd
  split <;> rfl

lemma wt_pos (v : P ⊕ I) : 1 ≤ wt v := by
  rcases v with k | k
  · exact k.2
  · have := I_pos k; show 1 ≤ k.1; omega

lemma wt_fin (k : ℕ) : Finite {v : P ⊕ I // wt v = k} := by
  refine Finite.of_injective (β := Fin (2 * k + 2))
    (fun v => ⟨(eqv.symm v.1).1, ?_⟩) fun v v' h => ?_
  · have := wt_eqv (eqv.symm v.1)
    rw [Equiv.apply_symm_apply, v.2] at this
    omega
  · have h := congrArg Fin.val h
    exact Subtype.ext (eqv.symm.injective (Subtype.ext h))

end OMA.P87791

open OMA.P87791 in
theorem OMA.solution : type_of% @OMA.S_mo_87791.main := by
  refine ⟨⟨eqv, wt_eqv, fun n k => ?_, fun n k => ?_⟩, fun y hy =>
    criterion wt wt_fin wt_pos eqv wt_eqv hy, fun J d y hy h => ?_, fun n => ?_⟩
  · rw [← Equiv.eq_symm_apply]
    exact Subtype.ext_iff
  · rw [← Equiv.eq_symm_apply]
    exact Subtype.ext_iff
  · obtain ⟨g, hg, hd⟩ := minimal wt wt_fin hy h
    exact ⟨fun n => g (eqv n), hg.comp eqv.injective, fun n => (hd _).trans (wt_eqv n)⟩
  · have h0 := I_pos n
    have h2 := n.2 2
    norm_num at h2
    omega
