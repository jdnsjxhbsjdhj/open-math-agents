import OMAStatements.S_mo_301455

-- Credit: @mk1over137-source
-- One section for all classes, fixed on the original functions.
-- The additional dual graphs have a different rank. Hence extending the
-- coding along the Riesz pairing creates no unintended identifications.

noncomputable section
open MeasureTheory Filter

namespace OMA.S_mo_301455

theorem reps {X : Type} [MeasurableSpace X] {μ : Measure X} {V : Type}
    [AddCommGroup V] [Module ℝ V] (f : V →ₗ[ℝ] (X → ℝ)) (j : V →ₗ[ℝ] (X →ₘ[μ] ℝ))
    (hj : Function.Injective j) (hf : ∀ v, f v =ᵐ[μ] (j v : X → ℝ)) :
    ∃ s : (X →ₘ[μ] ℝ) →ₗ[ℝ] (X → ℝ), (∀ a, s a =ᵐ[μ] (a : X → ℝ)) ∧ ∀ v, s (j v) = f v := by
  let b := Module.Basis.ofVectorSpace ℝ (X →ₘ[μ] ℝ)
  let q : (X →ₘ[μ] ℝ) →ₗ[ℝ] (X → ℝ) := b.constr ℝ (fun i => (b i : X → ℝ))
  have hq (a : X →ₘ[μ] ℝ) : q a =ᵐ[μ] (a : X → ℝ) := by
    induction b.mem_span a using Submodule.span_induction with
    | mem m hm =>
      obtain ⟨i, rfl⟩ := hm
      rw [show q (b i) = (b i : X → ℝ) from b.constr_basis ℝ _ i]
    | zero =>
      rw [map_zero]
      exact AEEqFun.coeFn_zero.symm
    | add x y _ _ hx hy =>
      rw [map_add]
      exact (hx.add hy).trans (AEEqFun.coeFn_add x y).symm
    | smul t x _ hx =>
      rw [map_smul]
      filter_upwards [hx, AEEqFun.coeFn_smul t x] with u hu htu
      simp only [htu, Pi.smul_apply, hu]
  obtain ⟨g, hg⟩ := j.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hj)
  refine ⟨q + (f - q.comp j).comp g, ?_, ?_⟩
  · intro a
    change q a + (f (g a) - q (j (g a))) =ᵐ[μ] (a : X → ℝ)
    filter_upwards [hq a, hf (g a), hq (j (g a))] with u hu hv hw
    simp only [Pi.add_apply, Pi.sub_apply, hu, hv, hw, sub_self, add_zero]
  · intro v
    have gv : g (j v) = v := DFunLike.congr_fun hg v
    change q (j v) + (f (g (j v)) - q (j (g (j v)))) = f v
    rw [gv, add_sub_cancel]

theorem stages {S V H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [AddCommGroup V] [Module ℝ V] (e : V → S) (he : Function.Injective e)
    (j : V →ₗ[ℝ] H) (U : Ultrafilter (Finset S))
    (hU : (U : Filter (Finset S)) ≤ atTop) :
    (∀ l, FiniteDimensional ℝ (stage e j l)) ∧
    (∀ x, inside U (stage e j) (Germ.const x) ↔ x ∈ Set.range j) ∧
    (∀ x, inside U (stage e j) x → x ∈ Set.range (Germ.map j)) := by
  classical
  have hsub (l : Finset S) : stage e j l ≤ LinearMap.range j := by
    apply Submodule.span_le.mpr
    rintro _ ⟨v, _, rfl⟩
    exact ⟨v, rfl⟩
  refine ⟨?_, ?_, ?_⟩
  · intro l
    exact FiniteDimensional.span_of_finite ℝ ((l.finite_toSet.preimage he.injOn).image j)
  · intro x
    constructor
    · rintro ⟨a, ha, hw⟩
      have heq : a =ᶠ[(U : Filter (Finset S))] fun _ => x := Germ.coe_eq.mp ha
      obtain ⟨l, hl, hxl⟩ := (hw.and heq).exists
      change a l = x at hxl
      rw [← hxl]
      exact hsub l hl
    · rintro ⟨v, rfl⟩
      refine ⟨fun _ => j v, rfl, ?_⟩
      filter_upwards [(eventually_ge_atTop ({e v} : Finset S)).filter_mono hU] with l hl
      exact Submodule.subset_span ⟨v, hl (Finset.mem_singleton_self _), rfl⟩
  · rintro _ ⟨a, rfl, hw⟩
    refine ⟨((Function.invFun j ∘ a) : Germ (U : Filter (Finset S)) V), ?_⟩
    rw [Germ.map_coe, Germ.coe_eq]
    filter_upwards [hw] with l hl
    exact Function.invFun_eq (hsub l hl)

theorem project {I H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (U : Filter I) (W : I → Submodule ℝ H) (fin : ∀ i, FiniteDimensional ℝ (W i)) :
    ∃ P : (Germ U H) →ₗ[ℝ] (Germ U H), ∀ x y,
      P x = y ↔ inside U W y ∧ ∀ z, inside U W z →
        Germ.map₂ (inner ℝ) y z = Germ.map₂ (inner ℝ) x z := by
  -- Project on each finite stage before passing to the quotient.
  let Q : (I → H) → I → H := fun a i => (W i).starProjection (a i)
  have mem (a : I → H) (i : I) : Q a i ∈ W i :=
    (W i).starProjection_apply_mem _
  have test (a : I → H) (i : I) (v : H) (hv : v ∈ W i) :
      inner ℝ (Q a i) v = inner ℝ (a i) v := by
    apply Eq.symm
    rw [← sub_eq_zero, ← inner_sub_left]
    exact Submodule.starProjection_inner_eq_zero _ _ hv
  let P : Germ U H →ₗ[ℝ] Germ U H := {
    toFun := Germ.map' Q (fun _ _ h => h.mono fun i hi =>
      congrArg (W i).starProjection hi)
    map_add' := by
      intro x y
      refine Germ.inductionOn₂ x y ?_
      intro a b
      change ((Q (a + b) : I → H) : Germ U H) = ((Q a + Q b : I → H) : Germ U H)
      exact congrArg _ (funext fun i => map_add (W i).starProjection (a i) (b i))
    map_smul' := by
      intro c x
      refine Germ.inductionOn x ?_
      intro a
      change ((Q (c • a) : I → H) : Germ U H) = ((c • Q a : I → H) : Germ U H)
      exact congrArg _ (funext fun i => map_smul (W i).starProjection c (a i))
  }
  refine ⟨P, ?_⟩
  intro x
  refine Germ.inductionOn x ?_
  intro a y
  constructor
  · rintro rfl
    refine ⟨⟨Q a, rfl, Eventually.of_forall (mem a)⟩, ?_⟩
    rintro _ ⟨b, rfl, hb⟩
    change Germ.map₂ (inner ℝ) (Q a : Germ U H) b = _
    rw [Germ.map₂_coe, Germ.map₂_coe, Germ.coe_eq]
    exact hb.mono fun i hi => test a i _ hi
  · rintro ⟨⟨b, rfl, hb⟩, hy⟩
    -- Use the difference itself as the test germ to prove uniqueness.
    let z := Q a - b
    have hz : ∀ᶠ i in U, z i ∈ W i :=
      hb.mono fun i hi => (W i).sub_mem (mem a i) hi
    specialize hy (z : Germ U H) ⟨z, rfl, hz⟩
    rw [Germ.map₂_coe, Germ.map₂_coe, Germ.coe_eq] at hy
    change (Q a : Germ U H) = b
    apply Germ.coe_eq.mpr
    filter_upwards [hy, hz] with i hi hzi
    have heq : inner ℝ (Q a i) (z i) = inner ℝ (b i) (z i) :=
      (test a i _ hzi).trans hi.symm
    apply sub_eq_zero.mp
    apply inner_self_eq_zero (𝕜 := ℝ) |>.mp
    rw [inner_sub_left]
    exact sub_eq_zero.mpr heq

theorem point_inj {X : Type} : Function.Injective (pointCode (X := X)) := by
  intro f g h
  have eq : graph f = graph g := eq_of_heq (Sigma.mk.inj h).2
  funext x
  have hx : Sum.inl (x, f x) ∈ graph g := eq ▸ Set.mem_range_self x
  obtain ⟨y, hy⟩ := hx
  obtain ⟨rfl, he⟩ := Prod.mk.inj (Sum.inl.inj hy)
  exact he.symm

theorem tags {X : Type} {f g : X → ℝ} {a b : ℝ}
    (h : insert (Sum.inr a) (graph f) = insert (Sum.inr b) (graph g)) :
    f = g ∧ a = b := by
  have hh (z : (X × ℝ) ⊕ ℝ) (hz : z ∈ insert (Sum.inr a) (graph f)) :
      z ∈ insert (Sum.inr b) (graph g) := h ▸ hz
  constructor
  · funext x
    rcases Set.mem_insert_iff.mp (hh (Sum.inl (x, f x))
        (Set.mem_insert_of_mem _ (Set.mem_range_self x))) with hc | ⟨y, hy⟩
    · cases hc
    · obtain ⟨rfl, he⟩ := Prod.mk.inj (Sum.inl.inj hy)
      exact he.symm
  · rcases Set.mem_insert_iff.mp (hh _ (Set.mem_insert _ _)) with he | ⟨_, he⟩
    · exact Sum.inr.inj he
    · cases he

theorem dual_inj {X V : Type} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    (f : V →ₗ[ℝ] (X → ℝ)) (hf : Function.Injective f) : Function.Injective (dualGraph f) := by
  intro T S h
  let t (B : V →L[ℝ] ℝ) (v : V) := insert (Sum.inr (B v)) (graph (f v))
  have eq : Set.range (t T) = Set.range (t S) := eq_of_heq (Sigma.mk.inj h).2
  ext v
  have hv : t T v ∈ Set.range (t S) := eq ▸ Set.mem_range_self v
  obtain ⟨w, hw⟩ := hv
  obtain ⟨h1,h2⟩ := tags hw
  obtain rfl := hf h1
  exact h2.symm

theorem germ_inj {I A B : Type} (U : Filter I) {g : A → B} (hg : Function.Injective g) :
    Function.Injective (Germ.map (l := U) g) := by
  intro x y
  induction x using Germ.inductionOn with | _ a =>
  induction y using Germ.inductionOn with | _ b =>
  rw [Germ.map_coe, Germ.map_coe, Germ.coe_eq, Germ.coe_eq]
  exact fun h => h.mono fun _ hi => hg hi

theorem star_inter {I A : Type} (U : Filter I) (B C : Set A) :
    starSet U (B ∩ C) = starSet U B ∩ starSet U C := by
  ext x
  constructor
  · rintro ⟨a, rfl, ha⟩
    exact ⟨⟨a, rfl, ha.mono fun _ h => h.1⟩, ⟨a, rfl, ha.mono fun _ h => h.2⟩⟩
  · rintro ⟨⟨a, rfl, ha⟩, ⟨b, hb, hc⟩⟩
    refine ⟨a, rfl, ?_⟩
    filter_upwards [ha, Germ.coe_eq.mp hb, hc] with i hi he hk
    exact ⟨hi, he ▸ hk⟩

theorem pair_inj {X : Type} [MeasurableSpace X] {μ : Measure X} {V : Type}
    [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    (j : V →L[ℝ] Lp ℝ 2 μ) (hd : DenseRange j) : Function.Injective (pairing j) := by
  intro x y h
  let R := InnerProductSpace.toDual ℝ (Lp ℝ 2 μ)
  apply R.injective
  have eq : (⇑(R x)) ∘ j = (⇑(R y)) ∘ j := by
    funext v
    exact DFunLike.congr_fun h v
  exact DFunLike.coe_injective (hd.equalizer (R x).continuous (R y).continuous eq)

-- Different functions can be separated by a point chosen at each index.
theorem internal_inj {I A X : Type} (U : Filter I) (g : A → X → ℝ)
    (hg : Function.Injective g) :
    Function.Injective (fun a : Germ U A => Germ.map₂ g a) := by
  classical
  intro x y
  induction x using Germ.inductionOn with | _ a =>
  induction y using Germ.inductionOn with | _ b =>
  intro he
  apply Germ.coe_eq.mpr
  by_cases hX : Nonempty X
  · have sep (i : I) : ∃ u, g (a i) u = g (b i) u → a i = b i := by
      by_contra! hn
      exact (hn hX.some).2 (hg (funext fun u => (hn u).1))
    choose u hu using sep
    have h := congrFun he (u : Germ U X)
    change ((fun i => g (a i) (u i)) : Germ U ℝ) = ((fun i => g (b i) (u i)) : Germ U ℝ) at h
    exact (Germ.coe_eq.mp h).mono fun i hi => hu i hi
  · exact Eventually.of_forall fun _ => hg (funext fun u => (hX ⟨u⟩).elim)

end OMA.S_mo_301455

open OMA.S_mo_301455

theorem OMA.solution : type_of% @OMA.S_mo_301455.main := by
  intro X mx μ V av mv tv tx f j hf hd hae
  constructor
  · intro hj
    let q : V →ₗ[ℝ] (X →ₘ[μ] ℝ) :=
      { toFun := fun v => (j v).val
        map_add' := by intros; rw [map_add]; rfl
        map_smul' := by intros; rw [map_smul]; rfl }
    have hq : Function.Injective q := fun _ _ e => hj (Subtype.ext e)
    obtain ⟨s, hs, fixV⟩ := reps f q hq hae
    have hc : Function.Injective (classCode s) := by
      intro a b h
      have he : s a = s b := point_inj h
      exact AEEqFun.ext ((hs a).symm.trans (he.symm ▸ hs b))
    have hh : Function.Injective (hilbertCode s) := fun _ _ h => Subtype.ext (hc h)
    let d := Function.extend (pairing j) (hilbertCode s) (dualGraph f)
    have agree (h) : d (pairing j h) = hilbertCode s h :=
      (pair_inj j hd).extend_apply _ _ h
    have other (T) (ht : T ∉ Set.range (pairing j)) : d T = dualGraph f T :=
      Function.extend_apply' _ _ T ht
    have hd' : Function.Injective d := by
      intro T S h
      by_cases ht : T ∈ Set.range (pairing j)
      · obtain ⟨a, rfl⟩ := ht
        rw [agree] at h
        by_cases hu : S ∈ Set.range (pairing j)
        · obtain ⟨b, rfl⟩ := hu
          rw [agree] at h
          exact congrArg (pairing j) (hh h)
        · rw [other S hu] at h
          exact absurd (congrArg Sigma.fst h) (show (1 : ℕ) ≠ 2 by decide)
      · rw [other T ht] at h
        by_cases hu : S ∈ Set.range (pairing j)
        · obtain ⟨b, rfl⟩ := hu
          rw [agree] at h
          exact absurd (congrArg Sigma.fst h) (show (2 : ℕ) ≠ 1 by decide)
        · rw [other S hu] at h
          exact dual_inj f hf h
    refine ⟨s, d, hs, fixV, hc, hh, hd', fun v => congrArg pointCode (fixV v),
      agree, other, ?_, ⟨Ultrafilter.of atTop, Ultrafilter.of_le atTop⟩, ?_⟩
    · intro h
      constructor
      · rintro ⟨a, ha, he⟩
        have ea : a = h.val := hc he
        subst a
        exact ha
      · exact fun hloc => ⟨h.val, hloc, rfl⟩
    · intro U hU
      refine ⟨germ_inj _ hh, germ_inj _ hd', ?_, ?_, ?_, star_inter _ _ _, ?_⟩
      · exact internal_inj U.toFilter (fun h : Lp ℝ 2 μ => s h.val)
          (fun _ _ he => hh (congrArg pointCode he))
      · intro a
        induction a using Germ.inductionOn with | _ b =>
        funext x
        induction x using Germ.inductionOn with | _ c =>
        apply Germ.coe_eq.mpr
        exact Eventually.of_forall fun i => congrFun (fixV (b i)) (c i)
      · intro x
        rw [Germ.map_map, show d ∘ pairing j = hilbertCode s from funext agree]
      · obtain ⟨fin, std, lift⟩ :=
          stages (fun v => pointCode (f v)) (point_inj.comp hf) j.toLinearMap U hU
        exact ⟨fin, std, lift, project U.toFilter _ fin⟩
  · rintro ⟨s, _, _, fixV, _⟩ v w he
    apply hf
    rw [← fixV v, ← fixV w, he]
