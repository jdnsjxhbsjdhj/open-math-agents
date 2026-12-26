import OMAStatements.S_mo_335773
import Mathlib

open CategoryTheory Opposite TopologicalSpace Filter Topology OMA.S_mo_335773

namespace Aux335773

/-! ### the irregular connection -/

lemma mero (g : ℂ → ℂ) (hg : MeromorphicAt g 0) (h : ∀ᶠ z in 𝓝[≠] 0, deriv g z + g z / z ^ 2 = 0) :
    ∀ᶠ z in 𝓝[≠] 0, g z = 0 := by
  by_contra hcon
  have hne : meromorphicOrderAt g 0 ≠ ⊤ := fun e => hcon (meromorphicOrderAt_eq_top_iff.1 e)
  obtain ⟨u, hu, hu0, hgu⟩ := (meromorphicOrderAt_ne_top_iff hg).1 hne
  generalize (meromorphicOrderAt g 0).untop₀ = n at hgu
  simp only [sub_zero, smul_eq_mul] at hgu
  have h1 : ∀ᶠ z in 𝓝[≠] (0 : ℂ), g =ᶠ[𝓝 z] fun z => z ^ n * u z := by
    have := eventually_eventually_nhdsWithin.2 hgu
    filter_upwards [this, self_mem_nhdsWithin] with z hz hz0
    rwa [IsOpen.nhdsWithin_eq isOpen_compl_singleton hz0] at hz
  have h2 : ∀ᶠ z in 𝓝[≠] (0 : ℂ), AnalyticAt ℂ u z := hu.eventually_analyticAt.filter_mono nhdsWithin_le_nhds
  have h3 : ∀ᶠ z in 𝓝[≠] (0 : ℂ), n * z * u z + z ^ 2 * deriv u z + u z = 0 := by
    filter_upwards [h, h1, h2, self_mem_nhdsWithin] with z hz h1z h2z hz0
    have hz0' : z ≠ 0 := hz0
    have hd : HasDerivAt (fun z => z ^ n * u z) (n * z ^ (n - 1) * u z + z ^ n * deriv u z) z :=
      (hasDerivAt_zpow n z (Or.inl hz0')).mul h2z.differentiableAt.hasDerivAt
    rw [h1z.deriv_eq, hd.deriv, h1z.eq_of_nhds, zpow_sub_one₀ hz0'] at hz
    have hzn : z ^ n ≠ 0 := zpow_ne_zero _ hz0'
    apply mul_left_cancel₀ hzn
    field_simp at hz
    linear_combination hz
  have hc : Tendsto (fun z => n * z * u z + z ^ 2 * deriv u z + u z) (𝓝[≠] 0) (𝓝 (n * 0 * u 0 + 0 ^ 2 * deriv u 0 + u 0)) := by
    have hu' := hu.continuousAt
    have hdu := hu.deriv.continuousAt
    have : ContinuousAt (fun z => n * z * u z + z ^ 2 * deriv u z + u z) 0 := by fun_prop
    exact this.tendsto.mono_left nhdsWithin_le_nhds
  have := tendsto_nhds_unique (hc.congr' h3) tendsto_const_nhds
  apply hu0
  simpa using this

lemma expo (z : ℂ) (hz : z ≠ 0) : DifferentiableAt ℂ (fun z : ℂ => Complex.exp z⁻¹) z ∧
    deriv (fun z : ℂ => Complex.exp z⁻¹) z + Complex.exp z⁻¹ / z ^ 2 = 0 ∧ Complex.exp z⁻¹ ≠ 0 := by
  have h := (hasDerivAt_inv hz).cexp
  refine ⟨h.differentiableAt, ?_, Complex.exp_ne_zero _⟩
  rw [h.deriv]; field_simp; ring

/-! ### germs -/

variable {X Y : TopCat.{0}}

/-- the germ of a section -/
noncomputable def gz (F : X.Presheaf (ModuleCat.{0} ℂ)) {U : Opens X} (z : X) (hz : z ∈ U) : F.obj (op U) →ₗ[ℂ] F.stalk z :=
  (F.germ U z hz).hom

/-- restriction -/
noncomputable def rs (F : X.Presheaf (ModuleCat.{0} ℂ)) {U V : Opens X} (h : V ≤ U) : F.obj (op U) →ₗ[ℂ] F.obj (op V) :=
  (F.map (homOfLE h).op).hom

lemma gz_rs (F : X.Presheaf (ModuleCat.{0} ℂ)) {U V : Opens X} (h : V ≤ U) (z : X) (hz : z ∈ V) (s : F.obj (op U)) :
    gz F z hz (rs F h s) = gz F z (h hz) s := F.germ_res_apply (homOfLE h) z hz s

lemma gz_eq (F : X.Presheaf (ModuleCat.{0} ℂ)) {U V : Opens X} (z : X) (hU : z ∈ U) (hV : z ∈ V) (s : F.obj (op U)) (t : F.obj (op V))
    (h : gz F z hU s = gz F z hV t) : ∃ (W : Opens X) (_ : z ∈ W) (h1 : W ≤ U) (h2 : W ≤ V), rs F h1 s = rs F h2 t := by
  obtain ⟨W, hW, i1, i2, h⟩ := F.germ_eq z hU hV s t h
  exact ⟨W, hW, i1.le, i2.le, h⟩

lemma gz_surj (F : X.Presheaf (ModuleCat.{0} ℂ)) (z : X) (g : F.stalk z) :
    ∃ (U : Opens X) (h : z ∈ U) (s : F.obj (op U)), gz F z h s = g := F.exists_germ_eq g

lemma sec_ext (F : TopCat.Sheaf (ModuleCat.{0} ℂ) X) {U : Opens X} (s t : F.obj.obj (op U))
    (h : ∀ z (hz : z ∈ U), gz F.obj z hz s = gz F.obj z hz t) : s = t := TopCat.Presheaf.section_ext F U s t h

lemma ext0 (F : TopCat.Sheaf (ModuleCat.{0} ℂ) X) (P Q W : Opens X) (hd : Disjoint P Q) (hW : W ≤ P ⊔ Q) (a : F.obj.obj (op P)) :
    ∃ t : F.obj.obj (op W), (∀ z (hz : z ∈ W) (hP : z ∈ P), gz F.obj z hz t = gz F.obj z hP a) ∧
      ∀ z (hz : z ∈ W), z ∈ Q → gz F.obj z hz t = 0 := by
  let U : Bool → Opens X := fun b => cond b P Q
  let sf : ∀ b, F.obj.obj (op (U b)) := fun b => match b with
    | true => a
    | false => 0
  have hcov : P ⊔ Q ≤ iSup U := sup_le (le_iSup U true) (le_iSup U false)
  have hle : ∀ b, U b ≤ P ⊔ Q := fun b => by
    cases b
    · exact le_sup_right
    · exact le_sup_left
  have hcomp : TopCat.Presheaf.IsCompatible F.obj U sf := by
    intro i j
    refine sec_ext F _ _ fun z hz => ?_
    have hz' : z ∈ U i ∧ z ∈ U j := hz
    cases i <;> cases j
    · rfl
    · exact absurd hz' (fun h => Set.disjoint_left.1 (Opens.coe_disjoint.2 hd) h.2 h.1)
    · exact absurd hz' (fun h => Set.disjoint_left.1 (Opens.coe_disjoint.2 hd) h.1 h.2)
    · rfl
  obtain ⟨t, ht, -⟩ := F.existsUnique_gluing' U (P ⊔ Q) (fun i => homOfLE (hle i)) hcov sf hcomp
  have h1 : rs F.obj (hle true) t = a := ht true
  have h2 : rs F.obj (hle false) t = 0 := ht false
  refine ⟨rs F.obj hW t, fun z hz hP => ?_, fun z hz hQ => ?_⟩
  · rw [gz_rs, ← h1]; exact (gz_rs F.obj (hle true) z hP t).symm
  · rw [gz_rs]
    have := gz_rs F.obj (hle false) z hQ t
    rw [h2, map_zero] at this
    exact this.symm

/-- the sheet of a separated local homeomorphism through a point -/
lemma sheet (f : X ⟶ Y) (hf : IsLocalHomeomorph f) (hs : IsSeparatedMap f) (x : X) (U0 : Opens Y) (hx : f x ∈ U0) :
    ∃ (A C : Opens X) (W : Opens Y), x ∈ A ∧ f x ∈ W ∧ W ≤ U0 ∧ Disjoint A C ∧ (∀ z, f z ∈ W ↔ z ∈ A ∨ z ∈ C) ∧
      ∀ a ∈ A, ∀ b ∈ A, f a = f b → a = b := by
  obtain ⟨e, hxe, he⟩ := hf x
  let A : Opens X := ⟨e.source ∩ f ⁻¹' U0, e.open_source.inter (U0.2.preimage f.hom.continuous)⟩
  have hinj : ∀ a ∈ A, ∀ b ∈ A, f a = f b → a = b := by
    intro a ha b hb h
    refine e.injOn ha.1 hb.1 ?_
    rw [← he]; exact h
  let W : Opens Y := ⟨f '' A, hf.isOpenMap _ A.2⟩
  have hC : IsOpen (f ⁻¹' W \ A) := by
    rw [isOpen_iff_mem_nhds]
    rintro z ⟨⟨a, ha, haz⟩, hzA⟩
    obtain ⟨N1, N2, h1, h2, hz1, ha2, hd⟩ := hs z a haz.symm (fun h => hzA (h ▸ ha))
    have hO : IsOpen (N1 ∩ f ⁻¹' (f '' (N2 ∩ A))) := h1.inter ((hf.isOpenMap _ (h2.inter A.2)).preimage f.hom.continuous)
    refine mem_of_superset (hO.mem_nhds ⟨hz1, a, ⟨ha2, ha⟩, haz⟩) ?_
    rintro w ⟨hw1, b, ⟨hb2, hbA⟩, hbw⟩
    refine ⟨⟨b, hbA, hbw⟩, fun hwA => ?_⟩
    have := hinj b hbA w hwA hbw
    exact Set.disjoint_left.1 hd hw1 (this ▸ hb2)
  refine ⟨A, ⟨_, hC⟩, W, ⟨hxe, hx⟩, ⟨x, ⟨hxe, hx⟩, rfl⟩, ?_, ?_, fun z => ?_, hinj⟩
  · rintro _ ⟨a, ha, rfl⟩; exact ha.2
  · rw [← Opens.coe_disjoint]; exact Set.disjoint_sdiff_right
  · constructor
    · intro h
      by_cases hz : z ∈ A
      · exact Or.inl hz
      · exact Or.inr ⟨h, hz⟩
    · rintro (h | h)
      · exact ⟨z, h, rfl⟩
      · exact h.1

/-- inverse image of an open set -/
def pre (f : X ⟶ Y) (V : Opens Y) : Opens X := (Opens.map f).obj V

lemma push_aux (f : X ⟶ Y) (F : TopCat.Sheaf (ModuleCat.{0} ℂ) X) (P : Y.Presheaf (ModuleCat.{0} ℂ))
    (hP : P = (TopCat.Presheaf.pushforward _ f).obj F.obj) {U V : Opens Y} (y : Y) (hU : y ∈ U) (hV : y ∈ V)
    (s : P.obj (op U)) (t : P.obj (op V)) :
    gz P y hU s = gz P y hV t ↔ ∃ W : Opens Y, y ∈ W ∧ ∃ (h1 : W ≤ U) (h2 : W ≤ V), rs P h1 s = rs P h2 t := by
  constructor
  · intro h
    obtain ⟨W, hW, h1, h2, h⟩ := gz_eq P y hU hV s t h
    exact ⟨W, hW, h1, h2, h⟩
  · rintro ⟨W, hW, h1, h2, h⟩
    rw [← gz_rs P h1 y hW s, ← gz_rs P h2 y hW t, h]

lemma germ_push (f : X ⟶ Y) (F : TopCat.Sheaf (ModuleCat.{0} ℂ) X) {U V : Opens Y} (y : Y) (hU : y ∈ U) (hV : y ∈ V)
    (s : F.obj.obj (op (pre f U))) (t : F.obj.obj (op (pre f V))) :
    gz ((TopCat.Presheaf.pushforward _ f).obj F.obj) y hU s = gz ((TopCat.Presheaf.pushforward _ f).obj F.obj) y hV t ↔
      ∃ W : Opens Y, y ∈ W ∧ ∃ (h1 : W ≤ U) (h2 : W ≤ V), ∀ (z : X) (hz : f z ∈ W),
        gz F.obj z (U := pre f U) (h1 hz) s = gz F.obj z (U := pre f V) (h2 hz) t := by
  refine (push_aux f F _ rfl y hU hV s t).trans (exists_congr fun W => and_congr Iff.rfl (exists_congr fun h1 => exists_congr fun h2 => ?_))
  have k1 : pre f W ≤ pre f U := fun z hz => h1 hz
  have k2 : pre f W ≤ pre f V := fun z hz => h2 hz
  constructor
  · intro h z hz
    have h' : rs F.obj k1 s = rs F.obj k2 t := h
    exact (gz_rs F.obj k1 z hz s).symm.trans ((congrArg (gz F.obj z hz) h').trans (gz_rs F.obj k2 z hz t))
  · intro h
    have h' : rs F.obj k1 s = rs F.obj k2 t :=
      sec_ext F _ _ fun z hz => (gz_rs F.obj k1 z hz s).trans ((h z hz).trans (gz_rs F.obj k2 z hz t).symm)
    exact h'

theorem descend (f : X ⟶ Y) (hf : IsLocalHomeomorph f) (hsep : IsSeparatedMap f) (F : TopCat.Sheaf (ModuleCat.{0} ℂ) X) (S : Set Y)
    (H : LocConstOn ((TopCat.Presheaf.pushforward _ f).obj F.obj) S) : LocConstOn F.obj (f ⁻¹' S) := by
  classical
  intro x hxS
  obtain ⟨U0, hxU, M', hfin, hbij'⟩ := H (f x) hxS
  let M : Submodule ℂ (F.obj.obj (op (pre f U0))) := M'
  have hMfin : FiniteDimensional ℂ M := hfin
  have hbij : ∀ (y : Y) (hy : y ∈ U0), y ∈ S →
      Function.Bijective fun m : M => gz ((TopCat.Presheaf.pushforward _ f).obj F.obj) y hy (m : F.obj.obj (op (pre f U0))) := hbij'
  obtain ⟨A, C, W, hxA, hxW, hWU, hAC, hW, hinj⟩ := sheet f hf hsep x U0 hxU
  have hAW : ∀ z ∈ A, f z ∈ W := fun z hz => (hW z).2 (Or.inl hz)
  have hnot : ∀ z, z ∈ A → z ∈ C → False := fun z h1 h2 => Set.disjoint_left.1 (Opens.coe_disjoint.2 hAC) h1 h2
  -- the projection to the sheet A preserves M near f x
  let G : Opens Y → F.obj.obj (op (pre f U0)) → F.obj.obj (op (pre f U0)) → Prop := fun V m t =>
    ∀ (z : X) (hz : f z ∈ U0), f z ∈ V → (z ∈ A → gz F.obj z (U := pre f U0) hz t = gz F.obj z (U := pre f U0) hz m) ∧
      (z ∈ C → gz F.obj z (U := pre f U0) hz t = 0)
  have step1 : ∀ m ∈ M, ∃ V : Opens Y, f x ∈ V ∧ ∃ t ∈ M, G V m t := by
    intro m hm
    have hA0 : A ≤ pre f U0 := fun z hz => hWU (hAW z hz)
    obtain ⟨t0, h1, h2⟩ := ext0 F A C (pre f W) hAC (fun z hz => (hW z).1 hz) (rs F.obj hA0 m)
    obtain ⟨⟨t, ht⟩, hteq⟩ := (hbij (f x) hxU hxS).2 (gz ((TopCat.Presheaf.pushforward _ f).obj F.obj) (f x) hxW t0)
    obtain ⟨V, hV, k1, k2, h⟩ := (germ_push f F (f x) hxU hxW t t0).1 hteq
    refine ⟨V, hV, t, ht, fun z hz hzV => ⟨fun hzA => ?_, fun hzC => ?_⟩⟩
    · rw [h z hzV, h1 z (k2 hzV) hzA, gz_rs]
    · rw [h z hzV, h2 z (k2 hzV) hzC]
  have step2 : ∃ V : Opens Y, f x ∈ V ∧ ∀ m ∈ M, ∃ t ∈ M, G V m t := by
    obtain ⟨B, hB⟩ := Submodule.fg_iff_finiteDimensional M |>.2 hMfin
    have hfs : ∀ B' : Finset (F.obj.obj (op (pre f U0))), (∀ m ∈ B', m ∈ M) → ∃ V : Opens Y, f x ∈ V ∧ ∀ m ∈ B', ∃ t ∈ M, G V m t := by
      intro B'
      induction B' using Finset.induction_on with
      | empty => exact fun _ => ⟨⊤, trivial, fun m hm => absurd hm (Finset.notMem_empty m)⟩
      | insert a B' _ ih =>
        intro h
        obtain ⟨V1, hV1, h1⟩ := ih fun m hm => h m (Finset.mem_insert_of_mem hm)
        obtain ⟨V2, hV2, t, ht, h2⟩ := step1 a (h a (Finset.mem_insert_self _ _))
        refine ⟨V1 ⊓ V2, ⟨hV1, hV2⟩, fun m hm => ?_⟩
        rcases Finset.mem_insert.1 hm with rfl | hm
        · exact ⟨t, ht, fun z hz hzV => h2 z hz hzV.2⟩
        · obtain ⟨t', ht', h3⟩ := h1 m hm
          exact ⟨t', ht', fun z hz hzV => h3 z hz hzV.1⟩
    obtain ⟨V, hV, h⟩ := hfs B fun m hm => hB ▸ Submodule.subset_span hm
    refine ⟨V, hV, fun m hm => ?_⟩
    rw [← hB] at hm
    induction hm using Submodule.span_induction with
    | mem m hm => exact h m hm
    | zero => exact ⟨0, zero_mem _, fun z hz _ => ⟨fun _ => rfl, fun _ => map_zero _⟩⟩
    | add a b _ _ h1 h2 =>
      obtain ⟨t1, ht1, h1⟩ := h1; obtain ⟨t2, ht2, h2⟩ := h2
      refine ⟨t1 + t2, add_mem ht1 ht2, fun z hz hzV => ⟨fun hzA => ?_, fun hzC => ?_⟩⟩
      · rw [map_add, map_add, (h1 z hz hzV).1 hzA, (h2 z hz hzV).1 hzA]
      · rw [map_add, (h1 z hz hzV).2 hzC, (h2 z hz hzV).2 hzC, add_zero]
    | smul c a _ h1 =>
      obtain ⟨t1, ht1, h1⟩ := h1
      refine ⟨c • t1, M.smul_mem c ht1, fun z hz hzV => ⟨fun hzA => ?_, fun hzC => ?_⟩⟩
      · rw [map_smul, map_smul, (h1 z hz hzV).1 hzA]
      · rw [map_smul, (h1 z hz hzV).2 hzC, smul_zero]
  obtain ⟨V0, hxV0, hV0⟩ := step2
  let U1 : Opens X := A ⊓ pre f V0
  have hU1 : U1 ≤ pre f U0 := fun z hz => hWU (hAW z hz.1)
  let C1 : Opens X := (C ⊓ pre f V0) ⊓ pre f U0
  have hC1 : C1 ≤ pre f U0 := inf_le_right
  let K : Submodule ℂ (F.obj.obj (op (pre f U0))) := M ⊓ LinearMap.ker (rs F.obj hC1)
  have hKfin : FiniteDimensional ℂ K := Submodule.finiteDimensional_inf_left _ _
  have hKmem : ∀ m, m ∈ K ↔ m ∈ M ∧ ∀ z (hz : z ∈ C1), gz F.obj z (hC1 hz) m = 0 := by
    intro m
    refine and_congr Iff.rfl ⟨fun h z hz => ?_, fun h => ?_⟩
    · rw [← gz_rs F.obj hC1 z hz, LinearMap.mem_ker.1 h, map_zero]
    · refine LinearMap.mem_ker.2 (sec_ext F _ _ fun z hz => ?_)
      rw [gz_rs, h z hz, map_zero]
  refine ⟨U1, ⟨hxA, hxV0⟩, K.map (rs F.obj hU1), inferInstance, fun y hy hyS => ?_⟩
  have hyU0 : f y ∈ U0 := hU1 hy
  have hyS' : f y ∈ S := hyS
  change Function.Bijective fun m : K.map (rs F.obj hU1) => gz F.obj y hy (m : F.obj.obj (op U1))
  constructor
  · rintro ⟨_, m1, hm1, rfl⟩ ⟨_, m2, hm2, rfl⟩ heq
    have heq' : gz F.obj y hy (rs F.obj hU1 m1) = gz F.obj y hy (rs F.obj hU1 m2) := heq
    rw [gz_rs, gz_rs] at heq'
    obtain ⟨N, hyN, n1, n2, hN⟩ := gz_eq F.obj y _ _ m1 m2 heq'
    have key : gz ((TopCat.Presheaf.pushforward _ f).obj F.obj) (f y) hyU0 m1 =
        gz ((TopCat.Presheaf.pushforward _ f).obj F.obj) (f y) hyU0 m2 := by
      refine (germ_push f F (f y) hyU0 hyU0 m1 m2).2
        ⟨⟨f '' (N ⊓ U1 : Opens X), hf.isOpenMap _ (N ⊓ U1).2⟩, ⟨y, ⟨hyN, hy⟩, rfl⟩, ?_, ?_, ?_⟩
      · rintro _ ⟨w, hw, rfl⟩; exact hU1 hw.2
      · rintro _ ⟨w, hw, rfl⟩; exact hU1 hw.2
      · rintro z ⟨w, hw, hwz⟩
        have hzW : f z ∈ W := hwz ▸ hAW w hw.2.1
        rcases (hW z).1 hzW with hzA | hzC
        · have : w = z := hinj w hw.2.1 z hzA hwz
          subst this
          rw [← gz_rs F.obj n1 w hw.1, ← gz_rs F.obj n2 w hw.1, hN]
        · have hzV0 : f z ∈ V0 := hwz ▸ hw.2.2
          have hz1 : z ∈ C1 := ⟨⟨hzC, hzV0⟩, hWU hzW⟩
          exact (((hKmem m1).1 hm1).2 z hz1).trans (((hKmem m2).1 hm2).2 z hz1).symm
    have := (hbij (f y) hyU0 hyS').1 (a₁ := ⟨m1, hm1.1⟩) (a₂ := ⟨m2, hm2.1⟩) key
    have h12 : m1 = m2 := congrArg Subtype.val this
    subst h12; rfl
  · intro g
    obtain ⟨N', hyN', a', rfl⟩ := gz_surj F.obj y g
    let N : Opens X := N' ⊓ U1
    have hyN : y ∈ N := ⟨hyN', hy⟩
    have hNN : N ≤ N' := inf_le_left
    let V1 : Opens Y := ⟨f '' N, hf.isOpenMap _ N.2⟩
    have hyV1 : f y ∈ V1 := ⟨y, hyN, rfl⟩
    have hNC : Disjoint N C := hAC.mono_left (inf_le_right.trans inf_le_left)
    have hcov : pre f V1 ≤ N ⊔ C := by
      rintro z ⟨w, hw, hwz⟩
      rcases (hW z).1 (hwz ▸ hAW w hw.2.1) with hzA | hzC
      · exact Or.inl ((hinj w hw.2.1 z hzA hwz) ▸ hw)
      · exact Or.inr hzC
    obtain ⟨t0, h1, h2⟩ := ext0 F N C (pre f V1) hNC hcov (rs F.obj hNN a')
    obtain ⟨⟨m, hm⟩, hmeq⟩ := (hbij (f y) hyU0 hyS').2 (gz ((TopCat.Presheaf.pushforward _ f).obj F.obj) (f y) hyV1 t0)
    obtain ⟨V2, hyV2, k1, k2, h3⟩ := (germ_push f F (f y) hyU0 hyV1 m t0).1 hmeq
    obtain ⟨t, ht, hG⟩ := hV0 m hm
    have hyV0 : f y ∈ V0 := hy.2
    have key : gz ((TopCat.Presheaf.pushforward _ f).obj F.obj) (f y) hyU0 t =
        gz ((TopCat.Presheaf.pushforward _ f).obj F.obj) (f y) hyU0 m := by
      refine (germ_push f F (f y) hyU0 hyU0 t m).2 ⟨V2 ⊓ V0, ⟨hyV2, hyV0⟩, fun _ h => k1 h.1, fun _ h => k1 h.1, fun z hz => ?_⟩
      rcases hcov (k2 hz.1 : f z ∈ V1) with hzN | hzC
      · exact (hG z (k1 hz.1) hz.2).1 hzN.2.1
      · rw [(hG z (k1 hz.1) hz.2).2 hzC, h3 z hz.1, h2 z (k2 hz.1) hzC]
    have htm : t = m := congrArg Subtype.val ((hbij (f y) hyU0 hyS').1 (a₁ := ⟨t, ht⟩) (a₂ := ⟨m, hm⟩) key)
    have hmK : m ∈ K := (hKmem m).2 ⟨hm, fun z hz => by
      have := (hG z (hC1 hz) hz.1.2).2 hz.1.1
      rwa [htm] at this⟩
    refine ⟨⟨rs F.obj hU1 m, m, hmK, rfl⟩, ?_⟩
    exact (gz_rs F.obj hU1 y hy m).trans ((h3 y hyV2).trans ((h1 y (k2 hyV2) hyN).trans (gz_rs F.obj hNN y hyN a')))

end Aux335773

theorem OMA.solution : type_of% @OMA.S_mo_335773.main :=
  ⟨fun _ _ f hf hs F S H => Aux335773.descend f hf hs F S H, Aux335773.mero, fun z => Complex.exp z⁻¹, Aux335773.expo⟩
