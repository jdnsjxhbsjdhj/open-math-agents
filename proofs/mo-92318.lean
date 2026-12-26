import OMAStatements.S_mo_92318
import Mathlib

open OMA.S_mo_92318

namespace OMA_Helpers

section basics
variable {A : Type} [AddCommGroup A]

def toHom (φ : Dual A) : A →+ UnitAddCircle := AddMonoidHom.mk' φ.1 φ.2
def ofHom (f : A →+ UnitAddCircle) : Dual A := ⟨f, map_add f⟩

noncomputable def coeHom : ℝ →+ UnitAddCircle := QuotientAddGroup.mk' _

lemma coeHom_apply (x : ℝ) : coeHom x = (x : UnitAddCircle) := rfl

lemma coeHom_cont : Continuous coeHom := AddCircle.continuous_mk' 1

lemma coe_eq_zero {x : ℝ} : (x : UnitAddCircle) = 0 ↔ ∃ n : ℤ, (n : ℝ) = x := by
  rw [AddCircle.coe_eq_zero_iff]; simp

lemma cont_ev (a : A) : Continuous fun φ : Dual A => φ.1 a :=
  (continuous_apply a).comp continuous_subtype_val

lemma dual_ext {φ ψ : Dual A} (h : ∀ a, φ.1 a = ψ.1 a) : φ = ψ := Subtype.ext (funext h)

instance compactDual : CompactSpace (Dual A) := by
  have : IsClosed {φ : A → UnitAddCircle | ∀ a b, φ (a + b) = φ a + φ b} := by
    simp only [Set.setOf_forall]
    exact isClosed_iInter fun a => isClosed_iInter fun b =>
      isClosed_eq (by fun_prop) (by fun_prop)
  exact isCompact_iff_compactSpace.mp this.isCompact

instance t2Dual : T2Space (Dual A) := inferInstanceAs (T2Space (Subtype _))

lemma ext_real {M N : Type} [AddCommGroup M] [AddCommGroup N] (i : M →+ N)
    (hi : Function.Injective i) (g : M →+ ℝ) : ∃ h : N →+ ℝ, ∀ m, h (i m) = g m := by
  obtain ⟨h, hh⟩ := (Module.Baer.of_divisible ℝ).extension_property_addMonoidHom i hi g
  exact ⟨h, fun m => DFunLike.congr_fun hh m⟩

lemma ext_circle {M N : Type} [AddCommGroup M] [AddCommGroup N] (i : M →+ N)
    (hi : Function.Injective i) (g : M →+ UnitAddCircle) :
    ∃ h : N →+ UnitAddCircle, ∀ m, h (i m) = g m := by
  obtain ⟨h, hh⟩ := (Module.Baer.of_divisible UnitAddCircle).extension_property_addMonoidHom i hi g
  exact ⟨h, fun m => DFunLike.congr_fun hh m⟩

lemma int_const {X : Type} [TopologicalSpace X] [PreconnectedSpace X] (f : X → ℝ)
    (hf : Continuous f) (h : ∀ x, ∃ n : ℤ, (n : ℝ) = f x) (x y : X) : f x = f y := by
  choose n hn using h
  have hc : Continuous n := by
    rw [Int.isClosedEmbedding_coe_real.isInducing.continuous_iff]
    convert hf using 1
    exact funext hn
  rw [← hn x, ← hn y, PreconnectedSpace.constant inferInstance hc]

/-- one parameter family -/
noncomputable def line (g : A →+ ℝ) (t : ℝ) : Dual A :=
  ofHom (coeHom.comp ((AddMonoidHom.mulLeft t).comp g))

lemma line_apply (g : A →+ ℝ) (t : ℝ) (a : A) : (line g t).1 a = ((t * g a : ℝ) : UnitAddCircle) :=
  rfl

lemma line_cont (g : A →+ ℝ) : Continuous (line g) := by
  refine Continuous.subtype_mk (continuous_pi fun a => ?_) _
  exact coeHom_cont.comp (by fun_prop : Continuous fun t : ℝ => t * g a)

lemma line_zero (g : A →+ ℝ) : line g 0 = 0 :=
  dual_ext fun a => by rw [line_apply, zero_mul]; rfl

section tf
variable [Module.IsTorsionFree ℤ A]

lemma approx (F : Finset A) (φ : Dual A) : ∃ g : A →+ ℝ, ∀ a ∈ F, (line g 1).1 a = φ.1 a := by
  let B := Submodule.span ℤ (F : Set A)
  haveI : Module.Finite ℤ B := Module.Finite.span_of_finite ℤ F.finite_toSet
  haveI : Module.Free ℤ B := Module.free_of_finite_type_torsion_free'
  let b := Module.Free.chooseBasis ℤ B
  choose r hr using fun i => QuotientAddGroup.mk_surjective (φ.1 (b i))
  let g0 : B →ₗ[ℤ] ℝ := b.constr ℤ r
  obtain ⟨g, hg⟩ := ext_real B.subtype.toAddMonoidHom Subtype.val_injective g0.toAddMonoidHom
  refine ⟨g, fun a ha => ?_⟩
  have h2 : (coeHom.toIntLinearMap ∘ₗ g0) = (toHom φ).toIntLinearMap ∘ₗ B.subtype := by
    refine b.ext fun i => ?_
    simp only [LinearMap.comp_apply, g0, b.constr_basis]
    exact hr i
  have h3 := LinearMap.congr_fun h2 ⟨a, Submodule.subset_span ha⟩
  have h4 := hg ⟨a, Submodule.subset_span ha⟩
  rw [line_apply, one_mul]
  refine Eq.trans ?_ h3
  exact congrArg coeHom h4

lemma dense_line : Dense (Set.range fun g : A →+ ℝ => line g 1) := by
  intro φ
  rw [mem_closure_iff]
  intro U hU hφ
  obtain ⟨V, hV, rfl⟩ := isOpen_induced_iff.mp hU
  obtain ⟨F, u, hu, hF⟩ := isOpen_pi_iff.mp hV _ hφ
  obtain ⟨g, hg⟩ := approx F φ
  refine ⟨line g 1, hF fun a ha => ?_, g, rfl⟩
  rw [hg a ha]
  exact (hu a ha).2

instance connDual : ConnectedSpace (Dual A) := by
  have h1 : IsPreconnected (Set.range fun g : A →+ ℝ => line g 1) := by
    refine isPreconnected_of_forall (0 : Dual A) ?_
    rintro _ ⟨g, rfl⟩
    refine ⟨Set.range (line g), ?_, ⟨0, line_zero g⟩, ⟨1, rfl⟩, isPreconnected_range (line_cont g)⟩
    rintro _ ⟨t, rfl⟩
    refine ⟨(AddMonoidHom.mulLeft t).comp g, dual_ext fun a => ?_⟩
    simp only [line_apply, one_mul]; rfl
  have h2 := h1.closure
  rw [dense_line.closure_eq] at h2
  exact { isPreconnected_univ := h2, toNonempty := ⟨0⟩ }

def ev : A →+ C(Dual A, UnitAddCircle) :=
  AddMonoidHom.mk' (fun a => ⟨fun φ => φ.1 a, cont_ev a⟩) fun a b => by
    ext φ; exact φ.2 a b

lemma ev_inj (a : A) (h : ev a ∈ Liftable (Dual A)) : a = 0 := by
  by_contra ha
  obtain ⟨g, hg⟩ := h
  obtain ⟨h, hh⟩ := ext_real (zmultiplesHom A a)
    (fun m n hmn => by
      simp only [zmultiplesHom_apply] at hmn
      by_contra hne
      have : (m - n) • a = 0 := by rw [sub_smul, hmn, sub_self]
      rcases smul_eq_zero.mp this with h | h
      · exact hne (sub_eq_zero.mp h)
      · exact ha h) (Int.castAddHom ℝ)
  have h1 : h a = 1 := by simpa using hh 1
  have key := int_const (fun t : ℝ => g (line h t) - t)
    ((g.continuous.comp (line_cont h)).sub continuous_id) (fun t => by
      apply coe_eq_zero.mp
      rw [AddCircle.coe_sub, ← hg, sub_eq_zero]
      change (line h t).1 a = _
      rw [line_apply, h1, mul_one])
  obtain ⟨C, hC⟩ := (isCompact_range g.continuous).bddAbove
  have h3 := hC ⟨line h (C - g (line h 0) + 1), rfl⟩
  have h4 := key (C - g (line h 0) + 1) 0
  linarith

end tf
end basics

lemma torus_H1 {ι : Type} [Fintype ι] (f : C(ι → UnitAddCircle, UnitAddCircle)) :
    ∃ k : ι → ℤ, ∃ g : C(ι → UnitAddCircle, ℝ), ∀ x, f x = ∑ i, k i • x i + (g x : UnitAddCircle) := by
  classical
  let q : (ι → ℝ) → (ι → UnitAddCircle) := fun x i => (x i : UnitAddCircle)
  have hq : IsOpenQuotientMap q := IsOpenQuotientMap.piMap fun _ => QuotientAddGroup.isOpenQuotientMap_mk
  obtain ⟨e₀, he₀⟩ := QuotientAddGroup.mk_surjective (f (q 0))
  obtain ⟨G, ⟨-, hG⟩, -⟩ := (AddCircle.isCoveringMap_coe (1 : ℝ)).existsUnique_continuousMap_lifts
    (f.comp ⟨q, hq.continuous⟩) 0 e₀ he₀
  have hG' : ∀ x, (G x : UnitAddCircle) = f (q x) := fun x => congrFun hG x
  let z : (ι → ℤ) → (ι → ℝ) := fun m i => m i
  have hz : ∀ m x, q (x + z m) = q x := fun m x => funext fun i => by
    change ((x i + (m i : ℝ) : ℝ) : UnitAddCircle) = (x i : UnitAddCircle)
    rw [AddCircle.coe_add, coe_eq_zero.mpr ⟨m i, rfl⟩, add_zero]
  have hint : ∀ m x, ∃ n : ℤ, (n : ℝ) = G (x + z m) - G x := fun m x => by
    apply coe_eq_zero.mp
    rw [AddCircle.coe_sub, hG', hG', hz, sub_self]
  choose c hc using fun m => hint m 0
  have hc' : ∀ m x, G (x + z m) = G x + c m := fun m x => by
    have := int_const (fun x => G (x + z m) - G x) (by fun_prop) (hint m) x 0
    rw [hc]; linarith
  let cH : (ι → ℤ) →+ ℤ := AddMonoidHom.mk' c fun m n => by
    have h1 := hc' (m + n) 0
    have h2 := hc' n (0 + z m)
    have h3 := hc' m 0
    have h4 : (0 : ι → ℝ) + z (m + n) = 0 + z m + z n := by
      ext i; simp [z]
    rw [h4] at h1
    have : (c (m + n) : ℝ) = c m + c n := by linarith
    exact_mod_cast this
  have hcs : ∀ m, c m = ∑ i, m i * c (Pi.single i 1) := fun m => by
    have := LinearMap.pi_apply_eq_sum_univ cH.toIntLinearMap m
    simp only [smul_eq_mul] at this
    refine this.trans (Finset.sum_congr rfl fun i _ => ?_)
    congr 1
    change c _ = c _
    congr 1
    ext j
    simp [Pi.single_apply, eq_comm]
  let k : ι → ℤ := fun i => c (Pi.single i 1)
  let G' : C(ι → ℝ, ℝ) := ⟨fun x => G x - ∑ i, (k i : ℝ) * x i, by fun_prop⟩
  have hfac : Function.FactorsThrough G' (⟨q, hq.continuous⟩ : C(ι → ℝ, ι → UnitAddCircle)) := by
    intro x y hxy
    have : ∀ i, ∃ n : ℤ, (n : ℝ) = x i - y i := fun i => by
      apply coe_eq_zero.mp
      rw [AddCircle.coe_sub, sub_eq_zero]
      exact congrFun hxy i
    choose m hm using this
    have hx : x = y + z m := by ext i; simp [z, hm]
    change G x - ∑ i, (k i : ℝ) * x i = G y - ∑ i, (k i : ℝ) * y i
    rw [hx, hc', hcs]
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, z, k]
    push_cast
    simp only [mul_comm]
    ring
  refine ⟨k, hq.isQuotientMap.lift G' hfac, fun x => ?_⟩
  obtain ⟨y, rfl⟩ := hq.surjective x
  have h5 : hq.isQuotientMap.lift G' hfac (q y) = G' y :=
    DFunLike.congr_fun (hq.isQuotientMap.lift_comp G' hfac) y
  rw [h5, ← hG']
  change coeHom (G y) = ∑ i, k i • coeHom (y i) + coeHom (G y - ∑ i, (k i : ℝ) * y i)
  rw [← sub_eq_iff_eq_add', map_sub, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← map_zsmul, zsmul_eq_mul]

lemma close_lift {X : Type} [TopologicalSpace X] (f g : C(X, UnitAddCircle)) (P : C(X, ℂ))
    (hP : ∀ x, P x ≠ 0) (hg : ∀ x, ((AddCircle.toCircle (g x) : Circle) : ℂ) = P x / ‖P x‖)
    (h : ∀ x, ‖((AddCircle.toCircle (f x) : Circle) : ℂ) - P x‖ < 1) : f - g ∈ Liftable X := by
  let z : X → ℂ := fun x => P x / (AddCircle.toCircle (f x) : Circle)
  have hzc : Continuous z := by
    refine P.continuous.div ?_ fun x => Circle.coe_ne_zero _
    exact continuous_subtype_val.comp (AddCircle.continuous_toCircle.comp f.continuous)
  have hz1 : ∀ x, ‖1 - z x‖ < 1 := fun x => by
    have h1 : 1 - z x = (((AddCircle.toCircle (f x) : Circle) : ℂ) - P x) /
        (AddCircle.toCircle (f x) : Circle) := by
      rw [sub_div, div_self (Circle.coe_ne_zero _)]
    rw [h1, norm_div, Circle.norm_coe, div_one]
    exact h x
  have hslit : ∀ x, z x ∈ Complex.slitPlane := fun x => by
    left
    have := (Complex.abs_re_le_norm (1 - z x)).trans_lt (hz1 x)
    rw [abs_lt] at this
    simp only [Complex.sub_re, Complex.one_re] at this
    linarith [this.2]
  refine ⟨⟨fun x => -(Complex.arg (z x) / (2 * Real.pi)), ?_⟩, fun x => ?_⟩
  · refine ((continuous_iff_continuousAt.mpr fun x => ?_).div_const _).neg
    exact (Complex.continuousAt_arg (hslit x)).comp hzc.continuousAt
  · have main : f x - g x = ((-(Complex.arg (z x) / (2 * Real.pi)) : ℝ) : UnitAddCircle) := by
      apply AddCircle.injective_toCircle (one_ne_zero : (1 : ℝ) ≠ 0)
      rw [sub_eq_add_neg, AddCircle.toCircle_add, AddCircle.toCircle_neg,
        AddCircle.toCircle_apply_mk]
      have hpi : (2 * Real.pi / 1 * -(Complex.arg (z x) / (2 * Real.pi))) =
          -Complex.arg (z x) := by
        field_simp
      rw [hpi, Circle.exp_neg]
      apply Circle.ext
      rw [Circle.coe_mul, Circle.coe_inv, Circle.coe_inv, hg, Circle.coe_exp]
      have h2 := Complex.norm_mul_exp_arg_mul_I (z x)
      have h3 : ‖z x‖ = ‖P x‖ := by
        change ‖P x / (AddCircle.toCircle (f x) : Circle)‖ = _
        rw [norm_div, Circle.norm_coe, div_one]
      rw [h3] at h2
      have h4 : (‖P x‖ : ℂ) ≠ 0 := by simpa using hP x
      have h5 := Circle.coe_ne_zero (AddCircle.toCircle (f x))
      have h6 : Complex.exp (Complex.arg (z x) * Complex.I) =
          P x / (AddCircle.toCircle (f x) : Circle) / ‖P x‖ := by
        rw [eq_div_iff h4, mul_comm]; exact h2
      rw [h6]
      have := hP x
      field_simp
    exact main

section surj
variable {A : Type} [AddCommGroup A]

def cyl : StarSubalgebra ℂ C(Dual A, ℂ) where
  carrier := {p | ∃ F : Finset A, ∀ φ ψ : Dual A, (∀ a ∈ F, φ.1 a = ψ.1 a) → p φ = p ψ}
  mul_mem' := by
    classical
    rintro p q ⟨F, hF⟩ ⟨G, hG⟩
    refine ⟨F ∪ G, fun φ ψ h => ?_⟩
    rw [ContinuousMap.mul_apply, ContinuousMap.mul_apply,
      hF φ ψ fun a ha => h a (Finset.mem_union_left _ ha),
      hG φ ψ fun a ha => h a (Finset.mem_union_right _ ha)]
  add_mem' := by
    classical
    rintro p q ⟨F, hF⟩ ⟨G, hG⟩
    refine ⟨F ∪ G, fun φ ψ h => ?_⟩
    rw [ContinuousMap.add_apply, ContinuousMap.add_apply,
      hF φ ψ fun a ha => h a (Finset.mem_union_left _ ha),
      hG φ ψ fun a ha => h a (Finset.mem_union_right _ ha)]
  algebraMap_mem' r := ⟨∅, fun _ _ _ => rfl⟩
  star_mem' := by
    rintro p ⟨F, hF⟩
    exact ⟨F, fun φ ψ h => by rw [ContinuousMap.star_apply, ContinuousMap.star_apply, hF φ ψ h]⟩

noncomputable def circ {X : Type} [TopologicalSpace X] (f : C(X, UnitAddCircle)) : C(X, ℂ) :=
  ⟨fun x => (AddCircle.toCircle (f x) : Circle),
    continuous_subtype_val.comp (AddCircle.continuous_toCircle.comp f.continuous)⟩

lemma cyl_sep : (cyl (A := A)).SeparatesPoints := by
  intro φ ψ hne
  have : ∃ a, φ.1 a ≠ ψ.1 a := by
    by_contra h
    push Not at h
    exact hne (dual_ext h)
  obtain ⟨a, ha⟩ := this
  refine ⟨_, ⟨circ ⟨fun φ => φ.1 a, cont_ev a⟩, ⟨{a}, fun φ ψ h => ?_⟩, rfl⟩, ?_⟩
  · change ((AddCircle.toCircle (φ.1 a) : Circle) : ℂ) = (AddCircle.toCircle (ψ.1 a) : Circle)
    rw [h a (Finset.mem_singleton_self a)]
  · intro h
    exact ha (AddCircle.injective_toCircle one_ne_zero (Subtype.val_injective h))

lemma ev_surj [Module.IsTorsionFree ℤ A] (f : C(Dual A, UnitAddCircle)) :
    ∃ a : A, f - ev a ∈ Liftable (Dual A) := by
  have hd := ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints
    (cyl (A := A)) cyl_sep
  have hmem : circ f ∈ closure ((cyl (A := A)) : Set C(Dual A, ℂ)) := by
    rw [← StarSubalgebra.topologicalClosure_coe, hd]; trivial
  obtain ⟨p, ⟨F, hF⟩, hp⟩ := Metric.mem_closure_iff.mp hmem 1 one_pos
  have hp1 : ∀ x, ‖((AddCircle.toCircle (f x) : Circle) : ℂ) - p x‖ < 1 := fun x => by
    rw [dist_eq_norm] at hp
    exact ((circ f - p).norm_coe_le_norm x).trans_lt hp
  have hp0 : ∀ x, p x ≠ 0 := fun x h => by
    have := hp1 x
    rw [h, sub_zero, Circle.norm_coe] at this
    exact lt_irrefl _ this
  let B := Submodule.span ℤ (F : Set A)
  haveI : Module.Finite ℤ B := Module.Finite.span_of_finite ℤ F.finite_toSet
  haveI : Module.Free ℤ B := Module.free_of_finite_type_torsion_free'
  let b := Module.Free.chooseBasis ℤ B
  let r : C(Dual A, Module.Free.ChooseBasisIndex ℤ B → UnitAddCircle) :=
    ⟨fun φ i => φ.1 (b i), continuous_pi fun i => cont_ev _⟩
  have hr : Function.Surjective r := fun x => by
    obtain ⟨h, hh⟩ := ext_circle B.subtype.toAddMonoidHom Subtype.val_injective
      (b.constr ℤ x).toAddMonoidHom
    refine ⟨ofHom h, funext fun i => ?_⟩
    refine (hh (b i)).trans ?_
    exact b.constr_basis ℤ x i
  have hquot := Topology.IsQuotientMap.of_surjective_continuous hr r.continuous
  have hfac : Function.FactorsThrough p r := fun φ ψ h => by
    refine hF φ ψ fun a ha => ?_
    have h2 : (toHom φ).toIntLinearMap ∘ₗ B.subtype = (toHom ψ).toIntLinearMap ∘ₗ B.subtype :=
      b.ext fun i => congrFun h i
    exact LinearMap.congr_fun h2 ⟨a, Submodule.subset_span ha⟩
  let q := hquot.lift p hfac
  have hq : ∀ φ, q (r φ) = p φ := fun φ => DFunLike.congr_fun (hquot.lift_comp p hfac) φ
  have hq0 : ∀ y, q y ≠ 0 := fun y => by
    obtain ⟨φ, rfl⟩ := hr y
    rw [hq]; exact hp0 φ
  let u' : C(Module.Free.ChooseBasisIndex ℤ B → UnitAddCircle, Circle) :=
    ⟨fun y => ⟨q y / ‖q y‖, by
      refine mem_sphere_zero_iff_norm.mpr ?_
      have := norm_ne_zero_iff.mpr (hq0 y)
      rw [norm_div, Complex.norm_real, norm_norm, div_self this]⟩, by
      refine Continuous.subtype_mk (q.continuous.div (by fun_prop) fun y => ?_) _
      simpa using hq0 y⟩
  let u : C(Module.Free.ChooseBasisIndex ℤ B → UnitAddCircle, UnitAddCircle) :=
    ⟨fun y => (AddCircle.homeomorphCircle one_ne_zero).symm (u' y),
      (Homeomorph.continuous _).comp u'.continuous⟩
  have hu : ∀ y, ((AddCircle.toCircle (u y) : Circle) : ℂ) = q y / ‖q y‖ := fun y => by
    rw [← AddCircle.homeomorphCircle_apply one_ne_zero]
    change (((AddCircle.homeomorphCircle one_ne_zero)
      ((AddCircle.homeomorphCircle one_ne_zero).symm (u' y)) : Circle) : ℂ) = _
    rw [Homeomorph.apply_symm_apply]
    rfl
  obtain ⟨k, g, hg⟩ := torus_H1 u
  have h1 : f - u.comp r ∈ Liftable (Dual A) :=
    close_lift f (u.comp r) p hp0 (fun x => by rw [ContinuousMap.comp_apply, hu, hq]) hp1
  refine ⟨∑ i, k i • (b i : A), ?_⟩
  have h2 : u.comp r - ev (∑ i, k i • (b i : A)) ∈ Liftable (Dual A) := by
    refine ⟨g.comp r, fun φ => ?_⟩
    rw [ContinuousMap.sub_apply, ContinuousMap.comp_apply, hg, ContinuousMap.comp_apply,
      sub_eq_iff_eq_add']
    congr 1
    change _ = toHom φ _
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_zsmul]; rfl
  have := (Liftable (Dual A)).add_mem h1 h2
  rwa [sub_add_sub_cancel] at this

noncomputable def H1equiv [Module.IsTorsionFree ℤ A] : A ≃+ H1 (Dual A) :=
  AddEquiv.ofBijective ((QuotientAddGroup.mk' (Liftable (Dual A))).comp ev) <| by
    constructor
    · rw [injective_iff_map_eq_zero]
      intro a ha
      exact ev_inj a ((QuotientAddGroup.eq_zero_iff _).mp ha)
    · intro x
      obtain ⟨f, rfl⟩ := QuotientAddGroup.mk_surjective x
      obtain ⟨a, ha⟩ := ev_surj f
      refine ⟨a, ?_⟩
      have := (QuotientAddGroup.eq_zero_iff _).mpr ha
      rw [QuotientAddGroup.mk_sub, sub_eq_zero] at this
      exact this.symm

end surj

def compEquiv {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y) :
    C(X, UnitAddCircle) ≃+ C(Y, UnitAddCircle) where
  toFun f := f.comp ⟨e.symm, e.symm.continuous⟩
  invFun f := f.comp ⟨e, e.continuous⟩
  left_inv f := by ext x; simp
  right_inv f := by ext x; simp
  map_add' f g := rfl

def H1congr {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y) :
    H1 X ≃+ H1 Y :=
  QuotientAddGroup.congr _ _ (compEquiv e) <| by
    ext f
    constructor
    · rintro ⟨f, ⟨g, hg⟩, rfl⟩
      exact ⟨g.comp ⟨e.symm, e.symm.continuous⟩, fun x => hg _⟩
    · rintro ⟨g, hg⟩
      refine ⟨(compEquiv e).symm f, ⟨g.comp ⟨e, e.continuous⟩, fun x => hg _⟩, ?_⟩
      exact (compEquiv e).apply_symm_apply f

section rest
variable {A : Type} [AddCommGroup A]

noncomputable def dualBasis {ι : Type} (b : Module.Basis ι ℤ A) :
    Dual A ≃ₜ (ι → UnitAddCircle) :=
  Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective
    (fun (φ : Dual A) (i : ι) => φ.1 (b i)) (by
      constructor
      · intro φ ψ h
        have h2 : (toHom φ).toIntLinearMap = (toHom ψ).toIntLinearMap :=
          b.ext fun i => congrFun h i
        exact dual_ext fun a => LinearMap.congr_fun h2 a
      · intro x
        exact ⟨ofHom (b.constr ℤ x).toAddMonoidHom, funext fun i => b.constr_basis ℤ x i⟩))
    (continuous_pi fun i => cont_ev _)

lemma torus_iff [Module.IsTorsionFree ℤ A] : IsTorus (Dual A) ↔ Module.Free ℤ A := by
  constructor
  · rintro ⟨ι, ⟨e⟩⟩
    let e2 : Dual (ι →₀ ℤ) ≃ₜ (ι → UnitAddCircle) := dualBasis Finsupp.basisSingleOne
    let E : A ≃+ (ι →₀ ℤ) :=
      (H1equiv.trans (H1congr (e.trans e2.symm))).trans H1equiv.symm
    exact Module.Free.of_equiv E.symm.toIntLinearEquiv
  · intro h
    exact ⟨_, ⟨dualBasis (Module.Free.chooseBasis ℤ A)⟩⟩

def Lifts (A : Type) [AddCommGroup A] : Prop :=
  ∀ φ : Dual A, ∃ g : A →+ ℝ, ∀ a, (g a : UnitAddCircle) = φ.1 a

lemma lifts_of_path (h : PathConnectedSpace (Dual A)) : Lifts A := by
  intro φ
  let γ := PathConnectedSpace.somePath (0 : Dual A) φ
  have h0 : ∀ a, ((0 : ℝ) : UnitAddCircle) = (γ 0).1 a := fun a => by
    rw [γ.source]; rfl
  choose Γ hΓ hΓ0 using fun a => (AddCircle.isCoveringMap_coe (1 : ℝ)).exists_path_lifts
    ⟨fun t => (γ t).1 a, (cont_ev a).comp γ.continuous⟩ 0 (h0 a).symm
  have hΓ' : ∀ a t, (Γ a t : UnitAddCircle) = (γ t).1 a := fun a t => congrFun (hΓ a) t
  refine ⟨AddMonoidHom.mk' (fun a => Γ a 1) fun a b => ?_, fun a => ?_⟩
  · have := int_const (fun t => Γ (a + b) t - (Γ a t + Γ b t)) (by fun_prop) (fun t => by
      apply coe_eq_zero.mp
      rw [AddCircle.coe_sub, AddCircle.coe_add, hΓ', hΓ', hΓ', (γ t).2 a b, sub_self]) 1 0
    simp only [hΓ0] at this
    linarith
  · change (Γ a 1 : UnitAddCircle) = _
    rw [hΓ', γ.target]

lemma path_of_lifts (h : Lifts A) : PathConnectedSpace (Dual A) := by
  have J : ∀ φ : Dual A, Joined 0 φ := fun φ => by
    obtain ⟨g, hg⟩ := h φ
    exact ⟨{ toFun := fun t => line g t
             continuous_toFun := (line_cont g).comp continuous_subtype_val
             source' := by simpa using line_zero g
             target' := dual_ext fun a => by
              change ((1 * g a : ℝ) : UnitAddCircle) = _
              rw [one_mul, hg] }⟩
  exact ⟨⟨0⟩, fun x y => (J x).symm.trans (J y)⟩

lemma lifts_of_wh (h : IsWhitehead A) : Lifts A := by
  intro φ
  let E : AddSubgroup (A × ℝ) :=
    ((toHom φ).comp (AddMonoidHom.fst A ℝ) - coeHom.comp (AddMonoidHom.snd A ℝ)).ker
  have hE : ∀ x : A × ℝ, x ∈ E ↔ φ.1 x.1 = (x.2 : UnitAddCircle) := fun x => by
    change φ.1 x.1 - (x.2 : UnitAddCircle) = 0 ↔ _
    rw [sub_eq_zero]
  let i : ℤ →+ E := AddMonoidHom.mk' (fun k => ⟨(0, (k : ℝ)), by
    rw [hE]
    exact (map_zero (toHom φ)).trans (coe_eq_zero.mpr ⟨k, rfl⟩).symm⟩) fun a b => by
      ext <;> simp
  obtain ⟨s, hs⟩ := h E i ((AddMonoidHom.fst A ℝ).comp E.subtype)
    (fun a b hab => by
      have : (a : ℝ) = (b : ℝ) := congrArg (fun x : E => x.1.2) hab
      exact_mod_cast this)
    (fun a => by
      obtain ⟨r, hr⟩ := QuotientAddGroup.mk_surjective (φ.1 a)
      exact ⟨⟨(a, r), (hE _).mpr hr.symm⟩, rfl⟩)
    (fun e => by
      constructor
      · intro he
        have he' : e.1.1 = 0 := he
        have h1 := (hE e.1).mp e.2
        rw [he'] at h1
        obtain ⟨k, hk⟩ := coe_eq_zero.mp (h1.symm.trans (map_zero (toHom φ)))
        exact ⟨k, Subtype.ext (Prod.ext he'.symm hk)⟩
      · rintro ⟨k, rfl⟩
        rfl)
  refine ⟨(AddMonoidHom.snd A ℝ).comp (E.subtype.comp s), fun a => ?_⟩
  have h1 := (hE (s a).1).mp (s a).2
  have h2 : (s a).1.1 = a := hs a
  rw [h2] at h1
  exact h1.symm

lemma wh_of_lifts (h : Lifts A) : IsWhitehead A := by
  intro E _ i p hi hp hex
  obtain ⟨H, hH⟩ := ext_real i hi (Int.castAddHom ℝ)
  choose σ hσ using hp
  have key : ∀ e e', p e = p e' → (H e : UnitAddCircle) = H e' := fun e e' he => by
    obtain ⟨k, hk⟩ := (hex (e - e')).mp (by rw [map_sub, he, sub_self])
    rw [← sub_eq_zero, ← AddCircle.coe_sub, ← map_sub, ← hk, hH]
    exact coe_eq_zero.mpr ⟨k, rfl⟩
  obtain ⟨g, hg⟩ := h ⟨fun a => (H (σ a) : UnitAddCircle), fun a b => by
    rw [← AddCircle.coe_add, ← map_add]
    exact key _ _ (by rw [map_add, hσ, hσ, hσ])⟩
  have hint : ∀ e, ∃ n : ℤ, (n : ℝ) = H e - g (p e) := fun e => by
    apply coe_eq_zero.mp
    rw [AddCircle.coe_sub, hg, sub_eq_zero]
    exact key _ _ (hσ _).symm
  choose ρ hρ using hint
  have hρadd : ∀ e e', ρ (e + e') = ρ e + ρ e' := fun e e' => by
    have : (ρ (e + e') : ℝ) = ρ e + ρ e' := by
      rw [hρ, hρ, hρ]; simp only [map_add]; ring
    exact_mod_cast this
  have hpi : ∀ k, p (i k) = 0 := fun k => (hex _).mpr ⟨k, rfl⟩
  have hρi : ∀ k, ρ (i k) = k := fun k => by
    have : (ρ (i k) : ℝ) = k := by rw [hρ, hpi, map_zero, hH, sub_zero]; rfl
    exact_mod_cast this
  have wd : ∀ e e', p e = p e' → e - i (ρ e) = e' - i (ρ e') := fun e e' he => by
    obtain ⟨k, hk⟩ := (hex (e - e')).mp (by rw [map_sub, he, sub_self])
    have h1 : e = e' + i k := by rw [hk]; abel
    rw [h1, hρadd, hρi, map_add]; abel
  refine ⟨AddMonoidHom.mk' (fun a => σ a - i (ρ (σ a))) fun a b => ?_, fun a => ?_⟩
  · rw [wd (σ (a + b)) (σ a + σ b) (by rw [map_add, hσ, hσ, hσ]), hρadd, map_add]; abel
  · change p (σ a - i (ρ (σ a))) = a
    rw [map_sub, hpi, hσ, sub_zero]

lemma tf_of_lifts (h : Lifts A) : Module.IsTorsionFree ℤ A := by
  rw [Module.isTorsionFree_int_iff_isAddTorsionFree]
  have key : ∀ (n : ℕ) (a : A), n ≠ 0 → n • a = 0 → a = 0 := fun n a hn ha => by
    apply CharacterModule.eq_zero_of_character_apply
    intro c
    let j : AddCircle (1 : ℚ) →+ UnitAddCircle :=
      QuotientAddGroup.map _ _ (Rat.castHom ℝ).toAddMonoidHom (by
        rintro _ ⟨k, rfl⟩
        exact ⟨k, by simp⟩)
    have hj : Function.Injective j := by
      rw [injective_iff_map_eq_zero]
      intro x hx
      obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective x
      obtain ⟨k, hk⟩ := coe_eq_zero.mp (show (((x : ℚ) : ℝ) : UnitAddCircle) = 0 from hx)
      have hk' : (k : ℚ) = x := by exact_mod_cast hk
      exact (AddCircle.coe_eq_zero_iff 1).mpr ⟨k, by simp [hk']⟩
    obtain ⟨g, hg⟩ := h (ofHom (j.comp c))
    have h1 : n • g a = 0 := by rw [← map_nsmul, ha, map_zero]
    have h2 : g a = 0 := (smul_eq_zero.mp h1).resolve_left hn
    have h3 := hg a
    rw [h2] at h3
    apply hj
    rw [map_zero]
    exact h3.symm
  refine ⟨fun n hn a b hab => ?_⟩
  have hab' : n • a = n • b := hab
  exact sub_eq_zero.mp (key n _ hn (by rw [nsmul_sub, hab', sub_self]))

end rest

end OMA_Helpers

open OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_92318.main := by
  have hpw : ∀ (A : Type) [AddCommGroup A], PathConnectedSpace (Dual A) ↔ IsWhitehead A :=
    fun A _ => ⟨fun h => wh_of_lifts (lifts_of_path h), fun h => path_of_lifts (lifts_of_wh h)⟩
  refine ⟨fun A _ _ => ⟨compactDual, t2Dual, connDual, ⟨H1equiv.symm⟩, hpw A, torus_iff⟩, ?_, ?_⟩
  · intro h A _ hA
    haveI := tf_of_lifts (lifts_of_wh hA)
    exact torus_iff.mp (h A ((hpw A).mpr hA))
  · intro h A _ _ hA
    exact torus_iff.mpr (h A ((hpw A).mp hA))
