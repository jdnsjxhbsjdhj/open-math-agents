import OMAReductions.R_mo_501488_R1

-- Reduction mo-501488.R1.H2.R2 of step mo-501488.R1.H2
-- Credit: @erubboli

/-!
Connectedness can be imposed without raising any open-set cardinal above
the continuum, even if that cardinal is not closed under countable powers.
Attach a dense connected core C(ℝ,ℝ) to a Hausdorff boundary X. For each
ordered pair of distinct boundary points choose disjoint open neighborhoods
and assign them opposite tests at a real coordinate. Finitely many tests at
one point are consistent, and polynomial interpolation realizes them all.
An open set is determined by its two traces, and every open set of X lifts.

For cardinals fixed by countable powers we can first obtain Hausdorffness
as well, by adjoining a countably based separating topology. What remains
is a cardinal spectrum problem, with no connectedness requirement.
-/

namespace OMA.R_mo_501488_R1_H2_R2

open Cardinal Set
open scoped Classical

/-- In the countably stable range it suffices to realize the cardinal
by any topology whatsoever on at most continuum many points. -/
def H1 : Prop :=
  ∀ μ : Cardinal.{0}, 𝔠 < μ → μ ≤ 2 ^ 𝔠 → μ ^ ℵ₀ = μ →
    ∃ (X : Type) (_ : TopologicalSpace X), #X ≤ 𝔠 ∧ #{s : Set X | IsOpen s} = μ

/-- In the other range one needs a Hausdorff realization, but it need not
be connected and the underlying set may be smaller. -/
def H2 : Prop :=
  ∀ μ : Cardinal.{0}, 𝔠 < μ → μ ≤ 2 ^ 𝔠 → μ ^ ℵ₀ ≠ μ →
    ∃ (X : Type) (_ : TopologicalSpace X), #X ≤ 𝔠 ∧ T2Space X ∧ #{s : Set X | IsOpen s} = μ

lemma hausdorff_refinement (X : Type) [t : TopologicalSpace X] (hx : #X ≤ 𝔠)
    (μ : Cardinal.{0}) (hμ : 𝔠 < μ) (hcard : #{s : Set X | IsOpen s} = μ) (hpow : μ ^ ℵ₀ = μ) :
    ∃ (Y : Type) (_ : TopologicalSpace Y), #Y ≤ 𝔠 ∧ T2Space Y ∧ #{s : Set Y | IsOpen s} = μ := by
  obtain ⟨f⟩ := (Cardinal.le_def X ℝ).mp (hx.trans_eq mk_real.symm)
  obtain ⟨B,hc,_,hb⟩ := TopologicalSpace.exists_countable_basis ℝ
  have : Countable B := hc
  let new : TopologicalSpace X :=
    { IsOpen := fun S => ∀ x ∈ S, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
        ∃ V : Set ℝ, IsOpen V ∧ f x ∈ V ∧ U ∩ f ⁻¹' V ⊆ S
      isOpen_univ := fun x _ => ⟨univ,isOpen_univ,mem_univ _,univ,isOpen_univ,mem_univ _,subset_univ _⟩
      isOpen_inter := by
        intro S T hS hT x hx
        obtain ⟨U,hu,hxu,V,hv,hxv,hsub⟩ := hS x hx.1
        obtain ⟨U',hu',hxu',V',hv',hxv',hsub'⟩ := hT x hx.2
        refine ⟨U ∩ U', hu.inter hu', ⟨hxu,hxu'⟩, V ∩ V', hv.inter hv', ⟨hxv,hxv'⟩, ?_⟩
        exact fun _ h => ⟨hsub ⟨h.1.1,h.2.1⟩,hsub' ⟨h.1.2,h.2.2⟩⟩
      isOpen_sUnion := by
        intro 𝒮 h𝒮 x hx
        obtain ⟨S,hS,hxS⟩ := mem_sUnion.mp hx
        obtain ⟨U,hu,hxu,V,hv,hxv,hsub⟩ := h𝒮 S hS x hxS
        exact ⟨U,hu,hxu,V,hv,hxv,hsub.trans (subset_sUnion_of_mem hS)⟩ }
  let original : TopologicalSpace X := t
  have old (S : Set X) (ho : IsOpen S) : @IsOpen X new S :=
    fun x hx => ⟨S,ho,hx,univ,isOpen_univ,mem_univ _,inter_subset_left⟩
  have pull (V : Set ℝ) (hv : IsOpen V) : @IsOpen X new (f ⁻¹' V) :=
    fun x hx => ⟨univ,isOpen_univ,mem_univ _,V,hv,hx,inter_subset_right⟩
  refine ⟨X,new,hx,?_,le_antisymm ?_ ?_⟩
  · let _ : TopologicalSpace X := new
    constructor
    intro x y hne
    obtain ⟨U,V,hu,hv,hx,hy,hd⟩ := t2_separation (f.injective.ne hne)
    exact ⟨_,_,pull U hu,pull V hv,hx,hy,hd.preimage f⟩
  · let code (S : {s : Set X | @IsOpen X new s}) (b : B) : {s : Set X | IsOpen s} :=
      ⟨interior {x | f x ∈ b.val → x ∈ S.val},by exact isOpen_interior⟩
    have sub (S T : {s : Set X | @IsOpen X new s}) (he : code S = code T) : S.val ⊆ T.val := by
      intro x hx
      obtain ⟨U,hu,hxU,V,hv,hxV,hsub⟩ := S.property x hx
      obtain ⟨b,hb,hxb,hle⟩ := hb.exists_subset_of_mem_open hxV hv
      have hm : x ∈ (code S ⟨b,hb⟩).val := mem_interior_iff_mem_nhds.mpr
        (Filter.mem_of_superset (hu.mem_nhds hxU) (fun y hy hfy => hsub ⟨hy,hle hfy⟩))
      rw [he] at hm
      exact interior_subset hm hxb
    have inj : Function.Injective code := fun S T he => Subtype.ext
      (Subset.antisymm (sub S T he) (sub T S he.symm))
    calc
      _ ≤ #(B → {s : Set X | IsOpen s}) := mk_le_of_injective inj
      _ = μ ^ #B := by simp [hcard]
      _ ≤ μ ^ ℵ₀ := power_le_power_left (ne_of_gt (lt_of_le_of_lt zero_le hμ)) mk_le_aleph0
      _ = μ := hpow
  · rw [← hcard]
    exact mk_le_of_injective (f := fun S : {s : Set X | IsOpen s} =>
      (⟨S.val,old _ S.property⟩ : {s : Set X | @IsOpen X new s}))
      (fun _ _ h => Subtype.ext (congrArg (fun W : {s : Set X | @IsOpen X new s} => W.val) h))

lemma core_size : #C(ℝ,ℝ) = 𝔠 := by
  have ho := OMA.R_mo_501488_R1.secondCountable_open_cardinality C(ℝ,ℝ)
  refine le_antisymm (le_trans ?_ ho.le) ?_
  · let f := fun x : C(ℝ,ℝ) => (⟨{x}ᶜ,(isClosed_singleton (X := C(ℝ,ℝ)) (x := x)).isOpen_compl⟩ : {s : Set C(ℝ,ℝ) | IsOpen s})
    exact mk_le_of_injective (f := f) (by
      intro x y h
      have he : ({x}ᶜ : Set C(ℝ,ℝ)) = {y}ᶜ := congrArg Subtype.val h
      simpa using he)
  rw [← mk_real]
  exact mk_le_of_injective (f := ContinuousMap.const ℝ) (fun x y h =>
    congrArg (fun g : C(ℝ,ℝ) => g 0) h)

lemma connected_extension (X : Type) [TopologicalSpace X] [T2Space X] (hx : #X ≤ 𝔠)
    (μ : Cardinal.{0}) (hμ : 𝔠 < μ) (hcard : #{s : Set X | IsOpen s} = μ) :
    ∃ (Y : Type) (_ : TopologicalSpace Y), #Y = 𝔠 ∧ ConnectedSpace Y ∧ T2Space Y ∧
      #{s : Set Y | IsOpen s} = μ := by
  have hprod : #(X × X) ≤ #ℝ := by
    rw [mk_real,mk_prod,lift_id]
    exact (mul_le_mul' hx hx).trans_eq continuum_mul_self
  obtain ⟨e⟩ := (Cardinal.le_def _ _).mp hprod
  have sep (i : X × X) : ∃ U V : Set X, IsOpen U ∧ IsOpen V ∧ i.1 ∈ U ∧
      (i.1 ≠ i.2 → i.2 ∈ V) ∧ Disjoint U V := by
    by_cases he : i.1 = i.2
    · exact ⟨univ,∅,isOpen_univ,isOpen_empty,mem_univ _,fun h => (h he).elim,by simp⟩
    obtain ⟨U,V,hu,hv,hx,hy,hd⟩ := t2_separation he
    exact ⟨U,V,hu,hv,hx,fun _ => hy,hd⟩
  choose U V hu hv hf hs hd using sep
  let Y := X ⊕ C(ℝ,ℝ)
  let left : X → Y := Sum.inl
  let right : C(ℝ,ℝ) → Y := Sum.inr
  let fits (x : X) (I : Finset (X × X)) (M : ℝ) (g : C(ℝ,ℝ)) :=
    ∀ i ∈ I, (x ∈ U i → M < g (e i)) ∧ (x ∈ V i → g (e i) < -M)
  have realize (x : X) (I : Finset (X × X)) (M : ℝ) : ∃ g, fits x I M g := by
    let r (i : X × X) := if x ∈ U i then M+1 else -M-1
    let P := Lagrange.interpolate I e r
    refine ⟨⟨fun t => P.eval t,P.continuous⟩, ?_⟩
    intro i hi
    change (x ∈ U i → M < P.eval (e i)) ∧ (x ∈ V i → P.eval (e i) < -M)
    rw [show P.eval (e i) = r i from Lagrange.eval_interpolate_at_node r e.injective.injOn hi]
    constructor
    · intro h; simp [r,h]
    · intro h
      have hn : x ∉ U i := fun hx => Set.disjoint_left.mp (hd i) hx h
      simp [r,hn]
  let t : TopologicalSpace Y :=
    { IsOpen := fun S => IsOpen (left ⁻¹' S) ∧ IsOpen (right ⁻¹' S) ∧
        ∀ x, left x ∈ S → ∃ I M, ∀ g, fits x I M g → right g ∈ S
      isOpen_univ := ⟨isOpen_univ,isOpen_univ,fun _ _ => ⟨∅,0,fun _ _ => mem_univ _⟩⟩
      isOpen_inter := by
        intro S T hS hT
        refine ⟨hS.1.inter hT.1,hS.2.1.inter hT.2.1,?_⟩
        intro x hx
        obtain ⟨I,M,h⟩ := hS.2.2 x hx.1
        obtain ⟨J,N,k⟩ := hT.2.2 x hx.2
        refine ⟨I ∪ J, max M N, fun g hg => ⟨h g ?_, k g ?_⟩⟩
        · intro i hi
          have a := hg i (Finset.mem_union_left _ hi)
          exact ⟨fun u => (le_max_left _ _).trans_lt (a.1 u),
            fun v => (a.2 v).trans_le (neg_le_neg (le_max_left _ _))⟩
        · intro i hi
          have a := hg i (Finset.mem_union_right _ hi)
          exact ⟨fun u => (le_max_right _ _).trans_lt (a.1 u),
            fun v => (a.2 v).trans_le (neg_le_neg (le_max_right _ _))⟩
      isOpen_sUnion := by
        intro 𝒮 h𝒮
        refine ⟨?_,?_,?_⟩
        · rw [preimage_sUnion]; exact isOpen_biUnion fun S hS => (h𝒮 S hS).1
        · rw [preimage_sUnion]; exact isOpen_biUnion fun S hS => (h𝒮 S hS).2.1
        · intro x hx
          obtain ⟨S,hS,hxS⟩ := mem_sUnion.mp hx
          obtain ⟨I,M,h⟩ := (h𝒮 S hS).2.2 x hxS
          exact ⟨I,M,fun g hg => mem_sUnion.mpr ⟨S,hS,h g hg⟩⟩ }
  let : TopologicalSpace Y := t
  have cr : Continuous right := continuous_def.mpr (fun S hS => hS.2.1)
  have dense : DenseRange right := by
    intro y
    rcases y with x | g
    · apply mem_closure_iff.mpr
      intro S hS hx
      obtain ⟨I,M,h⟩ := hS.2.2 x hx
      obtain ⟨g,hg⟩ := realize x I M
      exact ⟨right g,h g hg,mem_range_self _⟩
    exact subset_closure (mem_range_self _)
  have conn : ConnectedSpace Y := connectedSpace_iff_univ.mpr
    (denseRange_iff_closure_range.mp dense ▸ (isConnected_range cr).closure)
  let mix (A : Set X) (B : Set C(ℝ,ℝ)) : Set Y := Sum.elim (fun x => x ∈ A) (fun g => g ∈ B)
  have test (A : Set X) (B : Set C(ℝ,ℝ)) (ha : IsOpen A) (hb : IsOpen B)
      (h : ∀ x ∈ A, ∃ I M, ∀ g, fits x I M g → g ∈ B) : IsOpen (mix A B) := ⟨ha,hb,h⟩
  have coreOpen (B : Set C(ℝ,ℝ)) (hb : IsOpen B) : IsOpen (mix ∅ B) :=
    test _ _ isOpen_empty hb (by simp)
  have posOpen (i : X × X) (M : ℝ) : IsOpen (mix (U i) {g | M < g (e i)}) := by
    refine test _ _ (hu i) (isOpen_lt continuous_const (continuous_eval_const _)) ?_
    exact fun x h => ⟨{i},M,fun g hg => (hg i (by simp)).1 h⟩
  have negOpen (i : X × X) : IsOpen (mix (V i) {g | g (e i) < 0}) := by
    refine test _ _ (hv i) (isOpen_lt (continuous_eval_const _) continuous_const) ?_
    exact fun x h => ⟨{i},0,fun g hg => by simpa using (hg i (by simp)).2 h⟩
  have dis (A B : Set X) (C D : Set C(ℝ,ℝ)) (h : Disjoint A B) (k : Disjoint C D) :
      Disjoint (mix A C) (mix B D) := by
    refine disjoint_left.mpr ?_
    rintro (x|g)
    · exact fun hx hy => disjoint_left.mp h (show x ∈ A from hx) hy
    · exact fun hg hy => disjoint_left.mp k (show g ∈ C from hg) hy
  have cross (x : X) (g : C(ℝ,ℝ)) :
      ∃ A B : Set Y, IsOpen A ∧ IsOpen B ∧ left x ∈ A ∧ right g ∈ B ∧ Disjoint A B := by
    let i := (x,x)
    let M := g (e i) + 1
    refine ⟨_,_,posOpen i M, coreOpen {f | f (e i) < M}
      (isOpen_lt (continuous_eval_const _) continuous_const), hf i, ?_, ?_⟩
    · exact lt_add_one (g (e i))
    · exact dis _ _ _ _ (by simp) (disjoint_left.mpr fun f h k => (lt_asymm (show M < f (e i) from h) k))
  have haus : T2Space Y := by
    constructor
    rintro (x|g) (y|h) hne
    · refine ⟨_,_,posOpen (x,y) 0,negOpen (x,y),hf (x,y),
        hs (x,y) (fun h => hne (congrArg Sum.inl h)), ?_⟩
      exact dis _ _ _ _ (hd _) (disjoint_left.mpr fun f h k => lt_asymm (show (0:ℝ) < f (e (x,y)) from h) k)
    · exact cross x h
    · obtain ⟨A,B,ha,hb,hx,hg,hd⟩ := cross y g
      exact ⟨B,A,hb,ha,hg,hx,hd.symm⟩
    · obtain ⟨A,B,ha,hb,hg,hh,hd⟩ := t2_separation (show g ≠ h from fun e => hne (congrArg right e))
      exact ⟨_,_,coreOpen A ha,coreOpen B hb,hg,hh,dis _ _ _ _ (by simp) hd⟩
  refine ⟨Y,t,?_,conn,haus,le_antisymm ?_ ?_⟩
  · dsimp [Y]
    rw [mk_sum,lift_id,lift_id,core_size,Cardinal.add_eq_right aleph0_le_continuum hx]
  · let tr := fun S : {s : Set Y | IsOpen s} =>
      ((⟨left ⁻¹' S.val,S.property.1⟩ : {s : Set X | IsOpen s}),
       (⟨right ⁻¹' S.val,S.property.2.1⟩ : {s : Set C(ℝ,ℝ) | IsOpen s}))
    have inj : Function.Injective tr := by
      intro S T he
      apply Subtype.ext
      ext y
      rcases y with x|g
      · change x ∈ (tr S).1.val ↔ x ∈ (tr T).1.val
        rw [he]
      · change g ∈ (tr S).2.val ↔ g ∈ (tr T).2.val
        rw [he]
    have hcore := OMA.R_mo_501488_R1.secondCountable_open_cardinality C(ℝ,ℝ)
    refine (mk_le_of_injective inj).trans_eq ?_
    rw [mk_prod,lift_id,lift_id,hcore,hcard]
    exact Cardinal.mul_eq_left (aleph0_le_continuum.trans hμ.le) hμ.le continuum_ne_zero
  · let lift := fun A : {s : Set X | IsOpen s} => (⟨mix A.val univ,
      test _ _ A.property isOpen_univ (fun _ _ => ⟨∅,0,fun _ _ => mem_univ _⟩)⟩ :
        {s : Set Y | IsOpen s})
    exact hcard.ge.trans (mk_le_of_injective (f := lift) fun _ _ h =>
      Subtype.ext (congrArg (fun S : {s : Set Y | IsOpen s} => left ⁻¹' S.val) h))

theorem main : H1 → H2 → OMA.R_mo_501488_R1.H2 := by
  intro h1 h2 μ hμ hu
  have h : ∃ (X : Type) (_ : TopologicalSpace X), #X ≤ 𝔠 ∧ T2Space X ∧
      #{s : Set X | IsOpen s} = μ := by
    by_cases hp : μ ^ ℵ₀ = μ
    · obtain ⟨X,t,hx,hc⟩ := h1 μ hμ hu hp
      exact hausdorff_refinement X hx μ hμ hc hp
    exact h2 μ hμ hu hp
  obtain ⟨X,t,hx,ht,hc⟩ := h
  exact connected_extension X hx μ hμ hc

end OMA.R_mo_501488_R1_H2_R2
