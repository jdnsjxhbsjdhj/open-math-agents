import OMAStatements.S_mo_63526
import Mathlib

namespace OMA.P63526
open OMA.S_mo_63526
open scoped TensorProduct

section linear
variable {k : Type} [Field k] {A B : Type} [AddCommGroup A] [Module k A] [AddCommGroup B] [Module k B]

/-- A tensor vanishes if all its slices along a separating family of functionals vanish. -/
theorem sep {ι : Type} (S : ι → (A →ₗ[k] k)) (hS : ∀ v, (∀ i, S i v = 0) → v = 0)
    (t : A ⊗[k] B) (h : ∀ i, TensorProduct.lid k B (LinearMap.rTensor B (S i) t) = 0) : t = 0 := by
  classical
  let b := Module.Basis.ofVectorSpace k B
  let E := TensorProduct.equivFinsuppOfBasisRight (M := A) b
  have key : ∀ (φ : A →ₗ[k] k) (t : A ⊗[k] B) (j),
      φ (E t j) = b.repr (TensorProduct.lid k B (LinearMap.rTensor B φ t)) j := by
    intro φ t j
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul x y => simp [E, mul_comm]
    | add x y hx hy => simp [map_add, hx, hy]
  apply E.injective
  rw [map_zero]
  ext j
  apply hS
  intro i
  rw [key, h i]; simp

theorem slice (t : Module.Dual k A ⊗[k] Module.Dual k B) (a : A) (b : B) :
    TensorProduct.dualDistrib k A B t (a ⊗ₜ b) =
      TensorProduct.lid k (Module.Dual k B)
        (LinearMap.rTensor (Module.Dual k B) (Module.Dual.eval k A a) t) b := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul x y => simp
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]

theorem dd_inj : Function.Injective (TensorProduct.dualDistrib k A B) := by
  rw [injective_iff_map_eq_zero]
  intro t ht
  refine sep (fun a : A => Module.Dual.eval k A a) (fun v hv => LinearMap.ext hv) t fun a => ?_
  ext b
  rw [← slice, ht]; simp

/-- An infinite dimensional space has a biorthogonal sequence with finitely supported coordinates. -/
theorem seq (h : ¬ FiniteDimensional k A) :
    ∃ (p : A →ₗ[k] (ℕ →₀ k)) (a : ℕ → A), ∀ n, p (a n) = Finsupp.single n 1 := by
  classical
  let b := Module.Basis.ofVectorSpace k A
  have hinf : Infinite (Module.Basis.ofVectorSpaceIndex k A) := by
    by_contra hc
    rw [not_infinite_iff_finite] at hc
    exact h (Module.Finite.of_basis b)
  let i := Infinite.natEmbedding (Module.Basis.ofVectorSpaceIndex k A)
  refine ⟨b.constr k (fun j => if hj : ∃ n, i n = j then Finsupp.single hj.choose 1 else 0),
    fun n => b (i n), fun n => ?_⟩
  rw [Module.Basis.constr_basis]
  have hj : ∃ m, i m = i n := ⟨n, rfl⟩
  rw [dif_pos hj, i.injective hj.choose_spec]

theorem fin_range (t : Module.Dual k A ⊗[k] Module.Dual k B) :
    ∃ F : Submodule k (Module.Dual k B), FiniteDimensional k F ∧
      ∀ a, TensorProduct.lid k (Module.Dual k B)
        (LinearMap.rTensor (Module.Dual k B) (Module.Dual.eval k A a) t) ∈ F := by
  induction t using TensorProduct.induction_on with
  | zero => exact ⟨⊥, inferInstance, fun a => by simp⟩
  | tmul x y =>
    refine ⟨Submodule.span k {y}, inferInstance, fun a => ?_⟩
    simp only [LinearMap.rTensor_tmul, TensorProduct.lid_tmul]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self y)
  | add x y hx hy =>
    obtain ⟨F, hF, h1⟩ := hx
    obtain ⟨G, hG, h2⟩ := hy
    refine ⟨F ⊔ G, inferInstance, fun a => ?_⟩
    rw [map_add, map_add]
    exact Submodule.add_mem_sup (h1 a) (h2 a)

theorem surj_fin (h : Function.Surjective (TensorProduct.dualDistrib k A B)) :
    FiniteDimensional k A ∨ FiniteDimensional k B := by
  classical
  by_contra hc
  push Not at hc
  obtain ⟨p, a, hp⟩ := seq hc.1
  obtain ⟨q, b, hq⟩ := seq hc.2
  let L : Module.Dual k (A ⊗[k] B) := TensorProduct.lift
    ((Finsupp.lsum k (fun n : ℕ => (LinearMap.toSpanSingleton k (Module.Dual k B)
      ((Finsupp.lapply n).comp q)))).comp p)
  obtain ⟨t, ht⟩ := h L
  obtain ⟨F, hF, hFm⟩ := fin_range t
  let v : ℕ → F := fun n => ⟨_, hFm (a n)⟩
  have hv : ∀ n m, (v n : Module.Dual k B) (b m) = if n = m then 1 else 0 := by
    intro n m
    change TensorProduct.lid k (Module.Dual k B)
        (LinearMap.rTensor (Module.Dual k B) (Module.Dual.eval k A (a n)) t) (b m) = _
    rw [← slice, ht]
    simp only [L, TensorProduct.lift.tmul, LinearMap.comp_apply, hp]
    simp [hq, Finsupp.single_apply, eq_comm]
  have hli : LinearIndependent k (fun n => (v n : Module.Dual k B)) := by
    refine linearIndependent_iff'.mpr ?_
    intro s g hg i hi
    have h1 := LinearMap.congr_fun hg (b i)
    simpa only [LinearMap.sum_apply, LinearMap.smul_apply, hv, smul_eq_mul, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq', hi, if_true, LinearMap.zero_apply] using h1
  have hli2 : LinearIndependent k v := LinearIndependent.of_comp F.subtype hli
  have := hli2.finite
  exact not_finite ℕ

theorem fin_surj (h : FiniteDimensional k A ∨ FiniteDimensional k B) :
    Function.Surjective (TensorProduct.dualDistrib k A B) := by
  classical
  intro L
  rcases h with h | h
  · let b := Module.finBasis k A
    refine ⟨∑ i, b.coord i ⊗ₜ (L.comp (TensorProduct.mk k A B (b i))), ?_⟩
    apply TensorProduct.ext'
    intro x y
    conv_rhs => rw [← b.sum_repr x, TensorProduct.sum_tmul, map_sum]
    simp [← TensorProduct.smul_tmul']
  · let b := Module.finBasis k B
    refine ⟨∑ i, (L.comp ((TensorProduct.mk k A B).flip (b i))) ⊗ₜ b.coord i, ?_⟩
    apply TensorProduct.ext'
    intro x y
    conv_rhs => rw [← b.sum_repr y, TensorProduct.tmul_sum, map_sum]
    simp [mul_comm]

end linear

section space
variable (k : Type) [Field k] (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y]

/-- The comparison map from the tensor product of function spaces to functions on the product. -/
noncomputable def kun : LocallyConstant X k ⊗[k] LocallyConstant Y k →ₗ[k]
    LocallyConstant (X × Y) k :=
  TensorProduct.lift (LinearMap.mk₂ k (box (k := k) (X := X) (Y := Y))
    (by intro a b c; ext p; simp [box, add_mul])
    (by intro a b c; ext p; simp [box, mul_assoc])
    (by intro a b c; ext p; simp [box, mul_add])
    (by intro a b c; ext p; simp [box, mul_left_comm]))

theorem kun_tmul (f : LocallyConstant X k) (g : LocallyConstant Y k) :
    kun k X Y (f ⊗ₜ g) = box f g := by simp [kun]

theorem kun_inj : Function.Injective (kun k X Y) := by
  rw [injective_iff_map_eq_zero]
  intro t ht
  refine sep (fun x : X => (LocallyConstant.evalₗ k x : LocallyConstant X k →ₗ[k] k))
    (fun v hv => LocallyConstant.ext hv) t fun x => ?_
  ext y
  have key : ∀ t : LocallyConstant X k ⊗[k] LocallyConstant Y k,
      (TensorProduct.lid k _ (LinearMap.rTensor _ (LocallyConstant.evalₗ k x) t)) y
        = kun k X Y t (x, y) := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul f g => simp [kun_tmul, box]
    | add a b ha hb => simp only [map_add, LocallyConstant.add_apply, ha, hb]
  rw [key, ht]; rfl

variable [CompactSpace X] [CompactSpace Y]

theorem kun_surj : Function.Surjective (kun k X Y) := by
  classical
  intro F
  let c : X → LocallyConstant Y k := fun x => F.comap ⟨fun y => (x, y), by fun_prop⟩
  have hc : IsLocallyConstant c := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    have hopen : IsOpen {p : X × Y | F p = F (x, p.2)} := by
      have h1 : IsLocallyConstant (fun p : X × Y => (F p, F (x, p.2))) :=
        F.isLocallyConstant.prodMk
          (F.isLocallyConstant.comp_continuous (by fun_prop : Continuous fun p : X × Y => (x, p.2)))
      exact h1 {q | q.1 = q.2}
    obtain ⟨u, v, hu, _, hxu, hv, huv⟩ := generalized_tube_lemma (isCompact_singleton (x := x))
      (isCompact_univ (X := Y)) hopen (by rintro ⟨a, b⟩ ⟨ha, _⟩; cases ha; rfl)
    filter_upwards [hu.mem_nhds (hxu rfl)] with x' hx'
    ext y
    exact huv ⟨hx', hv (Set.mem_univ y)⟩
  let C : LocallyConstant X (LocallyConstant Y k) := ⟨c, hc⟩
  have hfin : (Set.range C).Finite := C.range_finite
  let ind : LocallyConstant Y k → LocallyConstant X k := fun g => C.map (fun h => if h = g then 1 else 0)
  refine ⟨∑ g ∈ hfin.toFinset, ind g ⊗ₜ g, ?_⟩
  ext ⟨x, y⟩
  rw [map_sum]
  have hev : ∀ (s : Finset (LocallyConstant Y k)) (G : LocallyConstant Y k → LocallyConstant (X × Y) k),
      (∑ g ∈ s, G g) (x, y) = ∑ g ∈ s, G g (x, y) := fun s G =>
    map_sum (LocallyConstant.evalAddMonoidHom (x, y)) G s
  rw [hev, Finset.sum_eq_single (c x)]
  · rw [kun_tmul]; simp [box, ind, C, c]
  · intro g _ hg
    rw [kun_tmul]
    have : ind g x = 0 := by
      change (if c x = g then (1 : k) else 0) = 0
      rw [if_neg (Ne.symm hg)]
    simp [box, this]
  · intro h
    exact absurd (hfin.mem_toFinset.mpr ⟨x, rfl⟩) h

theorem finite_iff [T2Space X] [TotallyDisconnectedSpace X] :
    FiniteDimensional k (LocallyConstant X k) ↔ Finite X := by
  classical
  constructor
  · intro h
    let ev : X → Module.Dual k (LocallyConstant X k) := fun x => LocallyConstant.evalₗ k x
    have hinj : Function.Injective (fun x : X =>
        (LocallyConstant.evalMonoidHom x : LocallyConstant X k →* k)) := by
      intro x y hxy
      by_contra hne
      obtain ⟨U, hU, hx, hy⟩ := exists_isClopen_of_totally_separated hne
      have := DFunLike.congr_fun hxy (LocallyConstant.charFn k hU)
      simp only [LocallyConstant.evalMonoidHom_apply, LocallyConstant.coe_charFn] at this
      rw [Set.indicator_of_mem hx, Set.indicator_of_notMem hy] at this
      exact one_ne_zero this
    have h1 := (linearIndependent_monoidHom (LocallyConstant X k) k).comp _ hinj
    have h2 : LinearIndependent k ev := by
      rw [linearIndependent_iff'] at h1 ⊢
      intro s g hg i hi
      refine h1 s g ?_ i hi
      funext f
      have := LinearMap.congr_fun hg f
      simpa [ev] using this
    exact h2.finite
  · intro h
    let L : LocallyConstant X k →ₗ[k] (X → k) := LinearMap.pi fun x => LocallyConstant.evalₗ k x
    refine FiniteDimensional.of_injective L ?_
    intro f g hfg
    ext x
    exact congrFun hfg x

end space

end OMA.P63526

open OMA.P63526 OMA.S_mo_63526 in
open scoped TensorProduct in
theorem OMA.solution : type_of% @OMA.S_mo_63526.main := by
  intro k _
  refine ⟨?_, fun A B _ _ _ _ => ⟨dd_inj, fun h => surj_fin h.2, fun h => ⟨dd_inj, fin_surj h⟩⟩⟩
  intro X Y _ _ _ _ _ _ _ _
  let K := LinearEquiv.ofBijective (kun k X Y) ⟨kun_inj k X Y, kun_surj k X Y⟩
  let D : Dist k X ⊗[k] Dist k Y →ₗ[k] _ :=
    TensorProduct.dualDistrib k (LocallyConstant X k) (LocallyConstant Y k)
  let Q := K.symm.dualMap
  have hK : ∀ f g, K.symm (box f g) = f ⊗ₜ g := by
    intro f g
    rw [LinearEquiv.symm_apply_eq]
    exact (kun_tmul k X Y f g).symm
  refine ⟨Q.toLinearMap.comp D, ?_, ?_, ?_, ?_⟩
  · intro μ ν f g
    change D (μ ⊗ₜ ν) (K.symm (box f g)) = _
    rw [hK]; simp [D]
  · intro Ψ hΨ
    apply TensorProduct.ext'
    intro μ ν
    ext F
    obtain ⟨t, rfl⟩ := K.surjective F
    change Ψ (μ ⊗ₜ ν) (K t) = D (μ ⊗ₜ ν) (K.symm (K t))
    rw [K.symm_apply_apply]
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul f g =>
      change Ψ (μ ⊗ₜ ν) (kun k X Y (f ⊗ₜ g)) = _
      rw [kun_tmul, hΨ]; simp [D]
    | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
  · exact Q.injective.comp dd_inj
  · rw [← finite_iff k X, ← finite_iff k Y]
    constructor
    · intro h
      apply surj_fin
      intro L
      obtain ⟨t, ht⟩ := h.2 (Q L)
      exact ⟨t, Q.injective ht⟩
    · intro h
      exact ⟨Q.injective.comp dd_inj, Q.surjective.comp (fin_surj h)⟩
