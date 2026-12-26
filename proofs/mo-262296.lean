import OMAStatements.S_mo_262296
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_262296
open scoped Pointwise

variable {A : Type} [CommRing A] {ι : Type} [Fintype ι] [DecidableEq ι]

/-- class in the ring of D -/
def cl (t : A) (I : ι → Ideal A) : A →+* OD t I :=
  (Ideal.Quotient.mk _).comp (Ideal.Quotient.mk _)

/-- class in the conormal module -/
def mk (t : A) (I : ι → Ideal A) (i : ι) (x : I i) : Conormal t I i :=
  Submodule.Quotient.mk ⟨Ideal.Quotient.mk _ (x : A), Ideal.mem_map_of_mem _ x.2⟩

lemma cl_surj (t : A) (I : ι → Ideal A) : Function.Surjective (cl t I) :=
  Ideal.Quotient.mk_surjective.comp Ideal.Quotient.mk_surjective

lemma cl_zero (t : A) (I : ι → Ideal A) {d : A} (h : d ∈ doubleIdeal I) : cl t I d = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_map_of_mem _ h)

lemma mk_surj (t : A) (I : ι → Ideal A) (i : ι) : Function.Surjective (mk t I i) := by
  intro z
  obtain ⟨⟨y, hy⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ z
  obtain ⟨x, hx, rfl⟩ := (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).1 hy
  exact ⟨⟨x, hx⟩, rfl⟩

lemma mk_add (t : A) (I : ι → Ideal A) (i : ι) (x y : I i) :
    mk t I i (x + y) = mk t I i x + mk t I i y := rfl

lemma mk_smul (t : A) (I : ι → Ideal A) (i : ι) (r : A) (x : I i) :
    mk t I i (r • x) = cl t I r • mk t I i x := rfl

lemma t_mem (t : A) (I : ι → Ideal A) (hI : ∏ i, I i = Ideal.span {t}) (i : ι) :
    t ∈ doubleIdeal I * I i := by
  have h : t ∈ ∏ i, I i := hI ▸ Ideal.mem_span_singleton_self t
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), mul_comm] at h
  exact Ideal.mul_mono_left (le_iSup (fun i => ∏ j ∈ Finset.univ.erase i, I j) i) h

lemma mk_eq (t : A) (I : ι → Ideal A) (hI : ∏ i, I i = Ideal.span {t}) (i : ι) (x y : I i)
    (h : mk t I i x = mk t I i y) : (x : A) - y ∈ doubleIdeal I * I i := by
  have h1 := (Submodule.Quotient.eq _).1 h
  have h2 := Submodule.mem_map_of_mem (f := (ideal t (I i)).subtype) h1
  rw [Submodule.map_smul'', Submodule.map_top, Submodule.range_subtype, smul_eq_mul,
    ← Ideal.map_mul] at h2
  obtain ⟨z, hz, hz2⟩ := (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).1 h2
  have h3 : Ideal.Quotient.mk (Ideal.span {t}) z = Ideal.Quotient.mk _ ((x : A) - y) := hz2
  have h4 := Ideal.Quotient.eq.1 h3
  have h5 : z - ((x : A) - y) ∈ doubleIdeal I * I i :=
    (Ideal.span_singleton_le_iff_mem _).2 (t_mem t I hI i) h4
  have := sub_mem hz h5
  simpa using this

lemma prod_sub (I : ι → Ideal A) (D : Ideal A) (x y : ∀ i, I i)
    (h : ∀ i, (x i : A) - y i ∈ D * I i) (s : Finset ι) :
    ∏ i ∈ s, (x i : A) - ∏ i ∈ s, (y i : A) ∈ D * ∏ i ∈ s, I i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.prod_insert hi]
    have e : (x i : A) * ∏ i ∈ s, (x i : A) - y i * ∏ i ∈ s, (y i : A)
      = ((x i : A) - y i) * ∏ i ∈ s, (x i : A)
        + y i * (∏ i ∈ s, (x i : A) - ∏ i ∈ s, (y i : A)) := by ring
    rw [e]
    refine add_mem ?_ ?_
    · rw [← mul_assoc]
      exact Ideal.mul_mem_mul (h i) (Ideal.prod_mem_prod fun j _ => (x j).2)
    · rw [mul_left_comm]
      exact Ideal.mul_mem_mul (y i).2 ih

lemma ex_g (t : A) (I : ι → Ideal A) (hI : ∏ i, I i = Ideal.span {t}) (x : ∀ i, I i) :
    ∃ c, ∏ i, (x i : A) = c * t := by
  have h : ∏ i, (x i : A) ∈ ∏ i, I i := Ideal.prod_mem_prod fun j _ => (x j).2
  rw [hI] at h
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 h
  exact ⟨c, hc.symm⟩

lemma g_wd (t : A) (I : ι → Ideal A) (ht : t ∈ nonZeroDivisors A)
    (hI : ∏ i, I i = Ideal.span {t}) (x y : ∀ i, I i)
    (h : ∀ i, mk t I i (x i) = mk t I i (y i)) (c d : A)
    (hc : ∏ i, (x i : A) = c * t) (hd : ∏ i, (y i : A) = d * t) : cl t I c = cl t I d := by
  have h1 := prod_sub I (doubleIdeal I) x y (fun i => mk_eq t I hI i _ _ (h i)) Finset.univ
  rw [hI, hc, hd, ← sub_mul] at h1
  obtain ⟨z, hz, hz2⟩ := Ideal.mem_mul_span_singleton.1 h1
  have : z = c - d := (mul_cancel_right_mem_nonZeroDivisors ht).1 hz2
  rw [← sub_eq_zero, ← map_sub, ← this]
  exact cl_zero t I hz

lemma prod_upd (I : ι → Ideal A) (u : ∀ i, I i) (i : ι) (w : I i) :
    ∏ j, (Function.update u i w j : A) = w * ∏ j ∈ Finset.univ.erase i, (u j : A) := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Function.update_self]
  congr 1
  refine Finset.prod_congr rfl fun j hj => ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

lemma mk_upd (t : A) (I : ι → Ideal A) (u : ∀ i, I i) (i : ι) (w : I i) :
    Function.update (fun j => mk t I j (u j)) i (mk t I i w)
      = fun j => mk t I j (Function.update u i w j) := by
  funext j
  by_cases h : j = i
  · subst h; simp
  · simp [h]

lemma ex_phi (t : A) (I : ι → Ideal A) (ht : t ∈ nonZeroDivisors A)
    (hI : ∏ i, I i = Ideal.span {t}) :
    ∃ φ : MultilinearMap (OD t I) (fun i => Conormal t I i) (OD t I),
      ∀ (x : ∀ i, I i) (c : A), ∏ i, (x i : A) = c * t →
        φ (fun i => mk t I i (x i)) = cl t I c := by
  choose s hs using mk_surj t I
  choose g hg using ex_g t I hI
  have key : ∀ (x : ∀ i, I i) (c : A), ∏ i, (x i : A) = c * t →
      cl t I (g fun i => s i (mk t I i (x i))) = cl t I c := fun x c hc =>
    g_wd t I ht hI _ x (fun i => hs i _) _ _ (hg _) hc
  refine ⟨MultilinearMap.mk' (fun m => cl t I (g fun i => s i (m i))) ?_ ?_, key⟩
  · intro m i x y
    obtain ⟨u, rfl⟩ : ∃ u : ∀ i, I i, m = fun i => mk t I i (u i) :=
      ⟨fun i => s i (m i), funext fun i => (hs i _).symm⟩
    obtain ⟨x, rfl⟩ := mk_surj t I i x
    obtain ⟨y, rfl⟩ := mk_surj t I i y
    rw [← mk_add, mk_upd, mk_upd, mk_upd]
    rw [key (Function.update u i x) _ (hg _), key (Function.update u i y) _ (hg _), ← map_add]
    refine key _ _ ?_
    rw [add_mul, ← hg, ← hg, prod_upd, prod_upd, prod_upd, Submodule.coe_add, add_mul]
  · intro m i r x
    obtain ⟨u, rfl⟩ : ∃ u : ∀ i, I i, m = fun i => mk t I i (u i) :=
      ⟨fun i => s i (m i), funext fun i => (hs i _).symm⟩
    obtain ⟨x, rfl⟩ := mk_surj t I i x
    obtain ⟨r, rfl⟩ := cl_surj t I r
    rw [← mk_smul, mk_upd, mk_upd]
    rw [key (Function.update u i x) _ (hg _), smul_eq_mul, ← map_mul]
    refine key _ _ ?_
    rw [mul_assoc, ← hg, prod_upd, prod_upd, Submodule.coe_smul, smul_eq_mul, mul_assoc]

/-- pure tensors -/
def T (t : A) (I : ι → Ideal A) (x : ∀ i, I i) : ODneg t I :=
  PiTensorProduct.tprod (OD t I) fun i => mk t I i (x i)

lemma step (t : A) (I : ι → Ideal A) (ht : t ∈ nonZeroDivisors A) (u v : ∀ i, I i) (i : ι)
    (c c' : A) (hc : ∏ j, (u j : A) = c * t)
    (hc' : ∏ j, (Function.update u i (v i) j : A) = c' * t) :
    cl t I c • T t I v = cl t I c' • T t I (Function.update v i (u i)) := by
  have e : c • v i = c' • u i := by
    apply Subtype.ext
    rw [prod_upd] at hc'
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)] at hc
    apply (mul_cancel_right_mem_nonZeroDivisors ht).1
    simp only [Submodule.coe_smul, smul_eq_mul]
    linear_combination (u i : A) * hc' - (v i : A) * hc
  have e1 : T t I v = T t I (Function.update v i (v i)) := by rw [Function.update_eq_self]
  rw [e1]
  unfold T
  rw [← mk_upd, ← mk_upd, ← MultilinearMap.map_update_smul, ← MultilinearMap.map_update_smul,
    ← mk_smul, ← mk_smul, e]

lemma exch (t : A) (I : ι → Ideal A) (ht : t ∈ nonZeroDivisors A)
    (hI : ∏ i, I i = Ideal.span {t}) (x a : ∀ i, I i) (c d : A)
    (hc : ∏ j, (x j : A) = c * t) (hd : ∏ j, (a j : A) = d * t) :
    cl t I c • T t I a = cl t I d • T t I x := by
  have P : ∀ s : Finset ι, ∀ c', ∏ j, (s.piecewise a x j : A) = c' * t →
      cl t I c • T t I a = cl t I c' • T t I (s.piecewise x a) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro c' h
      rw [Finset.piecewise_empty] at h ⊢
      rw [hc] at h
      rw [(mul_cancel_right_mem_nonZeroDivisors ht).1 h]
    | insert i s hi ih =>
      intro c' h
      obtain ⟨b, hb⟩ := ex_g t I hI (s.piecewise a x)
      rw [ih b hb]
      rw [Finset.piecewise_insert] at h ⊢
      have := step t I ht (s.piecewise a x) (s.piecewise x a) i b c' hb
        (by rw [Finset.piecewise_eq_of_notMem s x a hi]; exact h)
      rw [this, Finset.piecewise_eq_of_notMem s a x hi]
  have := P Finset.univ d (by rw [Finset.piecewise_univ]; exact hd)
  rw [Finset.piecewise_univ] at this
  exact this

lemma ex_e (t : A) (I : ι → Ideal A) (hI : ∏ i, I i = Ideal.span {t})
    {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] (cl : A →+* R)
    (T : (∀ i, I i) → M)
    (hT : ∀ (x a : ∀ i, I i) (c d : A), ∏ j, (x j : A) = c * t → ∏ j, (a j : A) = d * t →
      cl c • T a = cl d • T x)
    (φ : M →ₗ[R] R)
    (hφ : ∀ (x : ∀ i, I i) (c : A), ∏ i, (x i : A) = c * t → φ (T x) = cl c)
    (y : A) (hy : y ∈ ∏ i, I i) :
    ∃ (d : A) (e : M), y = d * t ∧ φ e = cl d ∧
      ∀ (x : ∀ i, I i) (c : A), ∏ i, (x i : A) = c * t → cl c • e = cl d • T x := by
  have h0 : ∏ i, I i = Ideal.span (∏ i, (I i : Set A)) := by
    rw [← Ideal.prod_span]
    simp
  rw [h0] at hy
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨a, ha, rfl⟩ := Set.mem_fintype_prod _ _ |>.1 hy
    obtain ⟨d, hd⟩ := ex_g t I hI (fun i => ⟨a i, ha i⟩)
    exact ⟨d, T (fun i => ⟨a i, ha i⟩), hd, hφ _ _ hd, fun x c hc => hT x _ c d hc hd⟩
  | zero => exact ⟨0, 0, by simp, by simp, by simp⟩
  | add y z _ _ h1 h2 =>
    obtain ⟨d, e, h, h', h''⟩ := h1
    obtain ⟨d2, e2, k, k', k''⟩ := h2
    refine ⟨d + d2, e + e2, by rw [h, k, add_mul], by rw [map_add, map_add, h', k'], ?_⟩
    intro x c hc
    rw [smul_add, h'' x c hc, k'' x c hc, map_add, add_smul]
  | smul r y _ h1 =>
    obtain ⟨d, e, h, h', h''⟩ := h1
    refine ⟨r * d, cl r • e, by rw [h, smul_eq_mul, mul_assoc],
      by rw [map_smul, h', map_mul, smul_eq_mul], ?_⟩
    intro x c hc
    rw [smul_comm, h'' x c hc, map_mul, mul_smul]

lemma ex_one (t : A) (I : ι → Ideal A) (ht : t ∈ nonZeroDivisors A)
    (hI : ∏ i, I i = Ideal.span {t})
    {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] (cl : A →+* R)
    (T : (∀ i, I i) → M)
    (hT : ∀ (x a : ∀ i, I i) (c d : A), ∏ j, (x j : A) = c * t → ∏ j, (a j : A) = d * t →
      cl c • T a = cl d • T x)
    (φ : M →ₗ[R] R)
    (hφ : ∀ (x : ∀ i, I i) (c : A), ∏ i, (x i : A) = c * t → φ (T x) = cl c) :
    ∃ e : M, φ e = 1 ∧ ∀ x, φ (T x) • e = T x := by
  obtain ⟨d, e, h, h', h''⟩ := ex_e t I hI cl T hT φ hφ t (hI ▸ Ideal.mem_span_singleton_self t)
  have hd : d = 1 := (mul_cancel_right_mem_nonZeroDivisors ht).1 (by rw [← h, one_mul])
  subst hd
  refine ⟨e, by rw [h', map_one], fun x => ?_⟩
  obtain ⟨c, hc⟩ := ex_g t I hI x
  rw [hφ x c hc, h'' x c hc, map_one, one_smul]

lemma equiv (t : A) (I : ι → Ideal A) (ht : t ∈ nonZeroDivisors A)
    (hI : ∏ i, I i = Ideal.span {t}) : Nonempty (ODneg t I ≃ₗ[OD t I] OD t I) := by
  obtain ⟨φ, hφ⟩ := ex_phi t I ht hI
  have hL : ∀ (x : ∀ i, I i) (c : A), ∏ i, (x i : A) = c * t →
      PiTensorProduct.lift φ (T t I x) = cl t I c := fun x c hc => by
    unfold T
    rw [PiTensorProduct.lift.tprod, hφ x c hc]
  obtain ⟨e, h1, h2⟩ := ex_one t I ht hI (cl t I) (T t I) (exch t I ht hI)
    (PiTensorProduct.lift φ) hL
  refine ⟨LinearEquiv.ofLinear (PiTensorProduct.lift φ)
    (LinearMap.toSpanSingleton (OD t I) _ e) ?_ ?_⟩
  · apply LinearMap.ext_ring
    rw [LinearMap.comp_apply, LinearMap.toSpanSingleton_apply_one, h1]
    rfl
  · apply PiTensorProduct.ext
    apply MultilinearMap.ext
    intro m
    obtain ⟨u, rfl⟩ : ∃ u : ∀ i, I i, m = fun i => mk t I i (u i) := by
      choose s hs using mk_surj t I
      exact ⟨fun i => s i (m i), funext fun i => (hs i _).symm⟩
    exact h2 u

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_262296.main := by
  intro A _ ι _ _ _ t I ht hI
  obtain ⟨e⟩ := OMA_Helpers.equiv t I ht hI
  exact ⟨⟨e⟩, ⟨e.symm.dualMap.trans (LinearMap.ringLmapEquivSelf _ _ _)⟩⟩
