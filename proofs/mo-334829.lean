import OMAStatements.S_mo_334829

namespace OMA.P_mo_334829

open OMA.S_mo_334829
open scoped unitInterval

universe u v

section Part1_LSCategory

lemma homotopic_comp_right {X Y Z : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] {f₁ f₂ : C(Y, Z)} (h : ContinuousMap.Homotopic f₁ f₂) (g : C(X, Y)) :
    ContinuousMap.Homotopic (f₁.comp g) (f₂.comp g) := by
  rcases h with ⟨H⟩
  exact ⟨{
    toFun := fun tx => H (tx.1, g tx.2)
    continuous_toFun := H.continuous.comp (continuous_fst.prodMk (g.continuous.comp continuous_snd))
    map_zero_left := fun x => H.map_zero_left (g x)
    map_one_left := fun x => H.map_one_left (g x)
  }⟩

lemma homotopic_comp_left {X Y Z : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] (f : C(Y, Z)) {g₁ g₂ : C(X, Y)} (h : ContinuousMap.Homotopic g₁ g₂) :
    ContinuousMap.Homotopic (f.comp g₁) (f.comp g₂) := by
  rcases h with ⟨H⟩
  exact ⟨{
    toFun := fun tx => f (H tx)
    continuous_toFun := f.continuous.comp H.continuous
    map_zero_left := fun x => congrArg f (H.map_zero_left x)
    map_one_left := fun x => congrArg f (H.map_one_left x)
  }⟩

lemma isCategorical_preimage_of_homotopyEquiv
    {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (e : ContinuousMap.HomotopyEquiv X Y) {V : Set Y} (hV : IsCategorical V) :
    IsCategorical (e.toFun ⁻¹' V) := by
  rcases hV with ⟨hVopen, y₀, ⟨H⟩⟩
  refine ⟨hVopen.preimage e.toFun.continuous, e.invFun y₀, ?_⟩
  let U : Set X := e.toFun ⁻¹' V
  let inclU : C(U, X) := ⟨Subtype.val, continuous_subtype_val⟩
  let inclV : C(V, Y) := ⟨Subtype.val, continuous_subtype_val⟩
  let fU : C(U, V) := ⟨fun x => ⟨e.toFun x.1, x.2⟩,
    Continuous.subtype_mk (e.toFun.continuous.comp continuous_subtype_val) _⟩
  have h1 : ContinuousMap.Homotopic inclU ((e.invFun.comp e.toFun).comp inclU) := by
    have hL := e.left_inv.symm
    have hid : (ContinuousMap.id X).comp inclU = inclU := by ext x; rfl
    rw [← hid]
    exact homotopic_comp_right hL inclU
  have hcomp_eq : (e.invFun.comp e.toFun).comp inclU = e.invFun.comp (inclV.comp fU) := by
    ext x
    rfl
  have h2 : ContinuousMap.Homotopic (inclV.comp fU) ((ContinuousMap.const V y₀).comp fU) :=
    homotopic_comp_right ⟨H⟩ fU
  have h3 : ContinuousMap.Homotopic (e.invFun.comp (inclV.comp fU))
      (e.invFun.comp ((ContinuousMap.const V y₀).comp fU)) :=
    homotopic_comp_left e.invFun h2
  have hconst_eq : e.invFun.comp ((ContinuousMap.const V y₀).comp fU) =
      ContinuousMap.const U (e.invFun y₀) := by
    ext x
    rfl
  rw [hcomp_eq] at h1
  rw [hconst_eq] at h3
  exact h1.trans h3

lemma hasLSCatLe_of_homotopyEquiv
    {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (e : ContinuousMap.HomotopyEquiv X Y) {k : ℕ} (hY : HasLSCatLe Y k) :
    HasLSCatLe X k := by
  rcases hY with ⟨V, hVcat, hVcov⟩
  refine ⟨fun i => e.toFun ⁻¹' (V i),
    fun i => isCategorical_preimage_of_homotopyEquiv e (hVcat i), ?_⟩
  rw [← Set.preimage_iUnion, hVcov, Set.preimage_univ]

lemma hasLSCatLe_iff_homotopyEquiv
    (X Y : Type u) [TopologicalSpace X] [TopologicalSpace Y]
    (e : ContinuousMap.HomotopyEquiv X Y) (k : ℕ) :
    HasLSCatLe X k ↔ HasLSCatLe Y k :=
  ⟨hasLSCatLe_of_homotopyEquiv e.symm, hasLSCatLe_of_homotopyEquiv e⟩

lemma hasLSCatLe_zero_iff_contractible
    (X : Type u) [TopologicalSpace X] [Nonempty X] :
    HasLSCatLe X 0 ↔ ContractibleSpace X := by
  rw [contractible_iff_id_nullhomotopic]
  constructor
  · rintro ⟨U, hUcat, hUcov⟩
    have hU0 : U 0 = Set.univ := by
      ext x
      have hx : x ∈ ⋃ i : Fin 1, U i := by rw [hUcov]; trivial
      simpa using hx
    rcases hUcat 0 with ⟨_, x₀, hH⟩
    refine ⟨x₀, ?_⟩
    let eqv : C(X, U 0) := ⟨fun x => ⟨x, by rw [hU0]; trivial⟩,
      continuous_id.subtype_mk (fun x => by rw [hU0]; trivial)⟩
    have hcomp : (⟨Subtype.val, continuous_subtype_val⟩ : C(U 0, X)).comp eqv =
        ContinuousMap.id X := by
      ext x; rfl
    have hconst : (ContinuousMap.const (U 0) x₀).comp eqv = ContinuousMap.const X x₀ := by
      ext x; rfl
    rw [← hcomp, ← hconst]
    exact homotopic_comp_right hH eqv
  · rintro ⟨x₀, hH⟩
    refine ⟨fun _ => Set.univ, ?_, by ext x; simp⟩
    intro _
    refine ⟨isOpen_univ, x₀, ?_⟩
    dsimp only
    let incl : C((Set.univ : Set X), X) := ⟨Subtype.val, continuous_subtype_val⟩
    have hcomp : (ContinuousMap.id X).comp incl = incl := by ext x; rfl
    have hconst : (ContinuousMap.const X x₀).comp incl = ContinuousMap.const _ x₀ := by
      ext x; rfl
    change ContinuousMap.Homotopic incl (ContinuousMap.const _ x₀)
    rw [← hcomp, ← hconst]
    exact homotopic_comp_right hH incl

lemma hasLSCatLe_mono (X : Type u) [TopologicalSpace X] {k m : ℕ}
    (hkm : k ≤ m) (hk : HasLSCatLe X k) : HasLSCatLe X m := by
  rcases hk with ⟨U, hUcat, hUcov⟩
  let V : Fin (m + 1) → Set X := fun i =>
    if h : i.val < k + 1 then U ⟨i.val, h⟩ else U ⟨0, Nat.zero_lt_succ k⟩
  refine ⟨V, ?_, ?_⟩
  · intro i
    dsimp only [V]
    split_ifs with h
    · exact hUcat ⟨i.val, h⟩
    · exact hUcat ⟨0, Nat.zero_lt_succ k⟩
  · ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    have hx : x ∈ ⋃ j : Fin (k + 1), U j := by rw [hUcov]; trivial
    rcases Set.mem_iUnion.mp hx with ⟨j, hj⟩
    refine ⟨⟨j.val, by omega⟩, ?_⟩
    dsimp only [V]
    simp [j.isLt, hj]

lemma sphere_punctured_categorical (n : ℕ) (p : UnitSphere n) :
    IsCategorical ({x : UnitSphere n | x ≠ p} : Set (UnitSphere n)) := by
  let q : UnitSphere n := ⟨-p.1, by
    simpa [Metric.mem_sphere, dist_zero_right, norm_neg] using p.2⟩
  have hnorm_p : ‖p.1‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using p.2
  have hnorm_q : ‖q.1‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using q.2
  have hopen : IsOpen ({x : UnitSphere n | x ≠ p} : Set (UnitSphere n)) :=
    isClosed_singleton.isOpen_compl
  refine ⟨hopen, q, ?_⟩
  let U := {x : UnitSphere n | x ≠ p}
  have hne : ∀ (t : I) (x : U),
      (1 - (t : ℝ)) • x.1.1 + (t : ℝ) • q.1 ≠ 0 := by
    intro t x hzero
    have hnorm_x : ‖x.1.1‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using x.1.2
    have heq : (1 - (t : ℝ)) • x.1.1 = (t : ℝ) • p.1 := by
      have h1 : (1 - (t : ℝ)) • x.1.1 = -((t : ℝ) • q.1) := eq_neg_of_add_eq_zero_left hzero
      rw [h1]
      change -((t : ℝ) • (-p.1)) = (t : ℝ) • p.1
      rw [smul_neg, neg_neg]
    have hnorms := congrArg norm heq
    rw [norm_smul, norm_smul, hnorm_x, hnorm_p, mul_one, mul_one,
      Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr t.2.2), abs_of_nonneg t.2.1] at hnorms
    have ht : (t : ℝ) = 1 / 2 := by linarith
    rw [ht] at heq
    have hx_eq_p : x.1.1 = p.1 := by
      have h2 := congrArg (fun v => (2 : ℝ) • v) heq
      norm_num [smul_smul] at h2
      exact h2
    exact x.2 (Subtype.ext hx_eq_p)
  let raw : I × U → EuclideanSpace ℝ (Fin (n + 1)) :=
    fun tx => (1 - (tx.1 : ℝ)) • tx.2.1.1 + (tx.1 : ℝ) • q.1
  have hraw_cont : Continuous raw := by
    have ht : Continuous (fun tx : I × U => (tx.1 : ℝ)) :=
      continuous_subtype_val.comp continuous_fst
    have hx : Continuous (fun tx : I × U => tx.2.1.1) :=
      continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd)
    exact ((continuous_const.sub ht).smul hx).add (ht.smul continuous_const)
  have hnorm_ne : ∀ tx : I × U, ‖raw tx‖ ≠ 0 := fun tx => norm_ne_zero_iff.mpr (hne tx.1 tx.2)
  let Hfun : I × U → UnitSphere n := fun tx =>
    ⟨(‖raw tx‖)⁻¹ • raw tx, by
      rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ (hnorm_ne tx)]⟩
  have hH_cont : Continuous Hfun :=
    Continuous.subtype_mk
      (((hraw_cont.norm).inv₀ hnorm_ne).smul hraw_cont) _
  refine ⟨{
    toFun := Hfun
    continuous_toFun := hH_cont
    map_zero_left := fun x => by
      apply Subtype.ext
      have hnorm_x : ‖x.1.1‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using x.1.2
      simp [Hfun, raw, hnorm_x]
    map_one_left := fun x => by
      apply Subtype.ext
      simp [Hfun, raw, hnorm_q]
  }⟩

lemma hasLSCatLe_unitSphere (n : ℕ) : HasLSCatLe (UnitSphere n) 1 := by
  let north : UnitSphere n := ⟨EuclideanSpace.single 0 (1 : ℝ), by
    rw [Metric.mem_sphere, dist_zero_right, EuclideanSpace.norm_single, norm_one]⟩
  let south : UnitSphere n := ⟨-north.1, by
    simpa [Metric.mem_sphere, dist_zero_right, norm_neg] using north.2⟩
  have hns : north ≠ south := by
    intro h
    have h0 := congrArg (fun x : UnitSphere n => x.1 0) h
    simp [north, south] at h0
    linarith
  let U : Fin 2 → Set (UnitSphere n) := fun i =>
    match i with
    | ⟨0, _⟩ => {x : UnitSphere n | x ≠ north}
    | ⟨1, _⟩ => {x : UnitSphere n | x ≠ south}
  refine ⟨U, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact sphere_punctured_categorical n north
    · exact sphere_punctured_categorical n south
  · ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    by_cases hx : x = north
    · refine ⟨⟨1, by omega⟩, ?_⟩
      simp [U, hx, hns]
    · refine ⟨⟨0, by omega⟩, ?_⟩
      simp [U, hx]

end Part1_LSCategory

section Part2_CupLength

lemma j_cast {X : Type u} [TopologicalSpace X] {H : Type v} [Ring H]
    (C : RelativeCupCohomology.{u, v} X H) {U V : Set X} (h : U = V) (b : C.HRel U) :
    C.j V (h ▸ b) = C.j U b := by
  subst h
  rfl

lemma cup_length_vanishing {X : Type u} [TopologicalSpace X] {H : Type v} [Ring H]
    (C : RelativeCupCohomology.{u, v} X H) (k : ℕ) (hcat : HasLSCatLe X k)
    (a : Fin (k + 1) → H) (ha : ∀ i, a i ∈ C.Htilde) :
    (List.ofFn a).prod = 0 := by
  rcases hcat with ⟨U, hUcat, hUcov⟩
  have hlifts : ∀ i : Fin (k + 1), ∃ b : C.HRel (U i), C.j (U i) b = a i :=
    fun i => C.lift_categorical (hUcat i) (a i) (ha i)
  choose b hb using hlifts
  have hprefix : ∀ (r : ℕ) (hr : r ≤ k),
      ∃ c : C.HRel (⋃ (i : Fin (k + 1)) (_ : i.val ≤ r), U i),
        C.j _ c = (List.ofFn (fun i : Fin (r + 1) => a ⟨i.val, by omega⟩)).prod := by
    intro r
    induction r with
    | zero =>
      intro hr
      have hset : U ⟨0, by omega⟩ = (⋃ (i : Fin (k + 1)) (_ : i.val ≤ 0), U i) := by
        ext x
        simp only [Set.mem_iUnion]
        constructor
        · intro hx
          exact ⟨⟨0, by omega⟩, le_rfl, hx⟩
        · rintro ⟨i, hi, hx⟩
          have hi0 : i = ⟨0, by omega⟩ := Fin.ext (Nat.le_zero.mp hi)
          rwa [← hi0]
      refine ⟨hset ▸ b ⟨0, by omega⟩, ?_⟩
      have hprod : (List.ofFn (fun i : Fin 1 => a ⟨i.val, by omega⟩)).prod = a ⟨0, by omega⟩ := by
        simp [List.ofFn_succ]
      rw [hprod, j_cast C hset, hb ⟨0, by omega⟩]
    | succ r ih =>
      intro hr
      obtain ⟨c_prev, hc_prev⟩ := ih (by omega)
      have hset : (⋃ (i : Fin (k + 1)) (_ : i.val ≤ r), U i) ∪ U ⟨r + 1, by omega⟩ =
          (⋃ (i : Fin (k + 1)) (_ : i.val ≤ r + 1), U i) := by
        ext x
        simp only [Set.mem_iUnion, Set.mem_union]
        constructor
        · rintro (⟨i, hi, hx⟩ | hx)
          · exact ⟨i, Nat.le_succ_of_le hi, hx⟩
          · exact ⟨⟨r + 1, by omega⟩, le_rfl, hx⟩
        · rintro ⟨i, hi, hx⟩
          rcases Nat.le_succ_iff.mp hi with hle | heq
          · exact Or.inl ⟨i, hle, hx⟩
          · refine Or.inr ?_
            have : i = ⟨r + 1, by omega⟩ := Fin.ext heq
            rwa [← this]
      let c_next := C.relCup c_prev (b ⟨r + 1, by omega⟩)
      refine ⟨hset ▸ c_next, ?_⟩
      have hj_next : C.j _ c_next =
          (List.ofFn (fun i : Fin (r + 1) => a ⟨i.val, by omega⟩)).prod * a ⟨r + 1, by omega⟩ := by
        dsimp only [c_next]
        rw [C.j_relCup, hc_prev, hb ⟨r + 1, by omega⟩]
      have hlist : List.ofFn (fun i : Fin (r + 2) => a ⟨i.val, by omega⟩) =
          List.ofFn (fun i : Fin (r + 1) => a ⟨i.val, by omega⟩) ++ [a ⟨r + 1, by omega⟩] := by
        apply List.ext_getElem
        · simp
        · intro idx h1 h2
          simp only [List.getElem_ofFn, List.getElem_append, List.length_ofFn]
          split_ifs with hlt
          · rfl
          · have hidx : idx = r + 1 := by
              simp only [List.length_ofFn] at h1
              omega
            subst hidx
            simp
      rw [hlist, List.prod_append, List.prod_singleton, j_cast C hset, hj_next]
  obtain ⟨c_all, hc_all⟩ := hprefix k le_rfl
  have hcov_all : (⋃ (i : Fin (k + 1)) (_ : i.val ≤ k), U i) = Set.univ := by
    rw [← hUcov]
    ext x
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨i, _, hx⟩; exact ⟨i, hx⟩
    · rintro ⟨i, hx⟩; exact ⟨i, Nat.lt_succ_iff.mp i.isLt, hx⟩
  have hlist_all : List.ofFn (fun i : Fin (k + 1) => a ⟨i.val, by omega⟩) = List.ofFn a := by
    congr 1
  rw [← hlist_all, ← hc_all, ← j_cast C hcov_all c_all]
  exact C.j_univ_eq_zero (hcov_all ▸ c_all)

lemma cup_length_lower_bound {X : Type u} [TopologicalSpace X] {H : Type v} [Ring H]
    (C : RelativeCupCohomology.{u, v} X H) (m : ℕ)
    (a : Fin m → H) (ha : ∀ i, a i ∈ C.Htilde) (hne : (List.ofFn a).prod ≠ 0)
    (k : ℕ) (hkm : k < m) : ¬ HasLSCatLe X k := by
  intro hcat
  have hcat_m : HasLSCatLe X (m - 1) := hasLSCatLe_mono X (by omega) hcat
  have hm : m - 1 + 1 = m := by omega
  let a' : Fin (m - 1 + 1) → H := fun i => a ⟨i.val, by omega⟩
  have h0 : (List.ofFn a').prod = 0 :=
    cup_length_vanishing C (m - 1) hcat_m a' (fun i => ha ⟨i.val, by omega⟩)
  have hlist : List.ofFn a' = List.ofFn a := by
    apply List.ext_getElem
    · simp [hm]
    · intro idx h1 h2
      rw [List.getElem_ofFn, List.getElem_ofFn]
  rw [hlist] at h0
  exact hne h0

end Part2_CupLength

section Part3_FourManifoldCohom

lemma fourManifoldCohom_properties (R : Type u) [CommRing R]
    (V : Type u) [AddCommGroup V] [Module R V]
    (Q : V →ₗ[R] V →ₗ[R] R) (hsym : ∀ v w, Q v w = Q w v) :
    (∀ x y z : FourManifoldCohom R V,
      FourManifoldCohom.mul Q (FourManifoldCohom.mul Q x y) z =
      FourManifoldCohom.mul Q x (FourManifoldCohom.mul Q y z)) ∧
    (∀ x y : FourManifoldCohom R V,
      FourManifoldCohom.mul Q x y = FourManifoldCohom.mul Q y x) ∧
    (∀ x : FourManifoldCohom R V,
      FourManifoldCohom.mul Q FourManifoldCohom.one x = x) ∧
    (∀ x y z : FourManifoldCohom R V,
      x ∈ FourManifoldCohom.reduced R V →
      y ∈ FourManifoldCohom.reduced R V →
      z ∈ FourManifoldCohom.reduced R V →
      FourManifoldCohom.mul Q (FourManifoldCohom.mul Q x y) z = FourManifoldCohom.zero) ∧
    (Subsingleton V →
      (∀ x y : FourManifoldCohom R V,
        x ∈ FourManifoldCohom.reduced R V → y ∈ FourManifoldCohom.reduced R V →
        FourManifoldCohom.mul Q x y = FourManifoldCohom.zero) ∧
      (Nontrivial R → (⟨0, 0, 1⟩ : FourManifoldCohom R V) ≠ FourManifoldCohom.zero)) ∧
    ((∃ v w : V, Q v w ≠ 0) →
      ∃ x y : FourManifoldCohom R V,
        x ∈ FourManifoldCohom.reduced R V ∧ y ∈ FourManifoldCohom.reduced R V ∧
        FourManifoldCohom.mul Q x y ≠ FourManifoldCohom.zero) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y z
    cases x; cases y; cases z
    simp only [FourManifoldCohom.mul, FourManifoldCohom.mk.injEq]
    refine ⟨by ring, ?_, ?_⟩
    · simp only [smul_add, smul_smul, mul_comm]
      abel
    · simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
      ring
  · intro x y
    cases x with | mk x0 x2 x4 =>
    cases y with | mk y0 y2 y4 =>
    simp only [FourManifoldCohom.mul, FourManifoldCohom.mk.injEq]
    refine ⟨mul_comm x0 y0, add_comm _ _, ?_⟩
    rw [hsym x2 y2]
    ring
  · intro x
    cases x
    simp [FourManifoldCohom.mul, FourManifoldCohom.one]
  · intro x y z hx hy hz
    cases x with | mk x0 x2 x4 =>
    cases y with | mk y0 y2 y4 =>
    cases z with | mk z0 z2 z4 =>
    change x0 = 0 at hx
    change y0 = 0 at hy
    change z0 = 0 at hz
    simp [FourManifoldCohom.mul, FourManifoldCohom.zero, hx, hy, hz]
  · intro hV
    refine ⟨?_, ?_⟩
    · intro x y hx hy
      cases x with | mk x0 x2 x4 =>
      cases y with | mk y0 y2 y4 =>
      change x0 = 0 at hx
      change y0 = 0 at hy
      have hx2 : x2 = 0 := Subsingleton.elim _ _
      simp [FourManifoldCohom.mul, FourManifoldCohom.zero, hx, hy, hx2]
    · intro _ h0
      have h10 : (1 : R) = 0 := congrArg FourManifoldCohom.deg4 h0
      exact one_ne_zero h10
  · rintro ⟨v, w, hQ⟩
    refine ⟨⟨0, v, 0⟩, ⟨0, w, 0⟩, rfl, rfl, ?_⟩
    intro h0
    have h4 : Q v w = 0 := by
      have := congrArg FourManifoldCohom.deg4 h0
      simpa [FourManifoldCohom.mul, FourManifoldCohom.zero] using this
    exact hQ h4

lemma diagForm_signature_and_cupSquare (p q : ℕ) :
    (|(p : ℤ) - (q : ℤ)| ≤ (p + q : ℤ)) ∧
    (((p : ℤ) - (q : ℤ) ≠ 0 ∨ 0 < p) →
      ∃ x : FourManifoldCohom ℝ (Fin (p + q) → ℝ),
        x ∈ FourManifoldCohom.reduced ℝ (Fin (p + q) → ℝ) ∧
        FourManifoldCohom.mul (FourManifoldCohom.diagForm p q) x x ≠
          FourManifoldCohom.zero) := by
  refine ⟨?_, ?_⟩
  · rw [abs_le]
    omega
  · intro hcond
    have hpos : 0 < p + q := by omega
    let i₀ : Fin (p + q) := ⟨0, hpos⟩
    let v : Fin (p + q) → ℝ := Pi.single i₀ (1 : ℝ)
    refine ⟨⟨0, v, 0⟩, rfl, ?_⟩
    intro h0
    have h4 := congrArg FourManifoldCohom.deg4 h0
    simp only [FourManifoldCohom.mul, FourManifoldCohom.zero, zero_mul, add_zero, zero_add,
      FourManifoldCohom.diagForm, LinearMap.mk₂_apply] at h4
    have hsum : (∑ i : Fin (p + q), (if i.val < p then (1 : ℝ) else -1) * v i * v i) =
        (if (0 : ℕ) < p then (1 : ℝ) else -1) := by
      have hterm : ∀ i : Fin (p + q),
          (if i.val < p then (1 : ℝ) else -1) * v i * v i =
          if i = i₀ then (if i.val < p then (1 : ℝ) else -1) else 0 := by
        intro i
        by_cases hi : i = i₀
        · subst hi; simp [v]
        · simp [v, Pi.single_eq_of_ne hi, hi]
      simp_rw [hterm]
      rw [Finset.sum_ite_eq' Finset.univ i₀]
      simp [i₀]
    rw [hsum] at h4
    split_ifs at h4 <;> norm_num at h4

end Part3_FourManifoldCohom

section Part4_T4ExteriorAlgebra

lemma exterior_four_nonzero_and_five_zero :
    let ι := ExteriorAlgebra.ι ℝ (M := Fin 4 → ℝ)
    (ι (Pi.single 0 1) * ι (Pi.single 1 1) * ι (Pi.single 2 1) * ι (Pi.single 3 1) ≠ 0) ∧
    (∀ v : Fin 5 → (Fin 4 → ℝ),
      ι (v 0) * ι (v 1) * ι (v 2) * ι (v 3) * ι (v 4) = 0) := by
  dsimp only
  let ι := ExteriorAlgebra.ι ℝ (M := Fin 4 → ℝ)
  constructor
  · -- Evaluate via `ExteriorAlgebra.liftAlternating` with `Matrix.detRowAlternating`
    let f : ∀ n : ℕ, (Fin 4 → ℝ) [⋀^Fin n]→ₗ[ℝ] ℝ := fun n =>
      if h : n = 4 then h ▸ (Matrix.detRowAlternating : (Fin 4 → ℝ) [⋀^Fin 4]→ₗ[ℝ] ℝ) else 0
    let Φ : ExteriorAlgebra ℝ (Fin 4 → ℝ) →ₗ[ℝ] ℝ :=
      ExteriorAlgebra.liftAlternating (R := ℝ) f
    intro hzero
    have hval := congrArg Φ hzero
    rw [map_zero] at hval
    have hprod : Φ (ι (Pi.single 0 1) * ι (Pi.single 1 1) * ι (Pi.single 2 1) * ι (Pi.single 3 1)) =
        f 4 ![Pi.single 0 (1 : ℝ), Pi.single 1 1, Pi.single 2 1, Pi.single 3 1] := by
      dsimp only [Φ, ι]
      rw [mul_assoc, mul_assoc,
        ExteriorAlgebra.liftAlternating_ι_mul,
        ExteriorAlgebra.liftAlternating_ι_mul,
        ExteriorAlgebra.liftAlternating_ι_mul,
        ExteriorAlgebra.liftAlternating_ι]
      rfl
    rw [hprod] at hval
    have hf4 : f 4 ![(Pi.single 0 1 : Fin 4 → ℝ), Pi.single 1 1, Pi.single 2 1, Pi.single 3 1] = 1 := by
      simp only [f, ↓reduceDIte]
      change (Matrix.of ![(Pi.single 0 1 : Fin 4 → ℝ), Pi.single 1 1, Pi.single 2 1, Pi.single 3 1]).det = 1
      have hmat : Matrix.of ![(Pi.single 0 1 : Fin 4 → ℝ), Pi.single 1 1, Pi.single 2 1, Pi.single 3 1] =
          (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [Matrix.one_apply, Pi.single_apply]
      rw [hmat, Matrix.det_one]
    rw [hf4] at hval
    exact one_ne_zero hval
  · -- Any 5 vectors in ℝ^4 are linearly dependent, so their 5-fold exterior product vanishes
    intro v
    have hnotind : ¬ LinearIndependent ℝ v := by
      intro hind
      have hcard := hind.fintype_card_le_finrank
      simp at hcard
    rw [Fintype.linearIndependent_iff] at hnotind
    push_neg at hnotind
    obtain ⟨c, hsum, j₀, hj₀⟩ := hnotind
    have hvj : v j₀ = ∑ j ∈ Finset.univ.erase j₀, (-(c j / c j₀)) • v j := by
      have hsplit := Finset.add_sum_erase Finset.univ (fun j => c j • v j) (Finset.mem_univ j₀)
      rw [hsum] at hsplit
      have h1 : c j₀ • v j₀ = - ∑ j ∈ Finset.univ.erase j₀, c j • v j :=
        eq_neg_of_add_eq_zero_left hsplit
      have h2 := congrArg (fun u => (c j₀)⁻¹ • u) h1
      rw [smul_smul, inv_mul_cancel₀ hj₀, one_smul, smul_neg, Finset.smul_sum, ← Finset.sum_neg_distrib] at h2
      rw [h2]
      refine Finset.sum_congr rfl ?_
      intro j _
      rw [smul_smul, ← neg_smul]
      congr 1
      ring
    -- Helper: alternating property in ExteriorAlgebra
    have hswap : ∀ x y : Fin 4 → ℝ, ι x * ι y = -(ι y * ι x) := by
      intro x y
      have hxy := ExteriorAlgebra.ι_sq_zero (R := ℝ) (x + y)
      rw [map_add, add_mul, mul_add, mul_add, ExteriorAlgebra.ι_sq_zero, ExteriorAlgebra.ι_sq_zero,
        zero_add, add_zero] at hxy
      exact eq_neg_of_add_eq_zero_left hxy
    have hrep : ∀ (a b c d e : Fin 4 → ℝ),
        (a = b ∨ a = c ∨ a = d ∨ a = e ∨ b = c ∨ b = d ∨ b = e ∨ c = d ∨ c = e ∨ d = e) →
        ι a * ι b * ι c * ι d * ι e = 0 := by
      intro a b c d e h
      have hsq : ∀ x : Fin 4 → ℝ, ι x * ι x = 0 := ExteriorAlgebra.ι_sq_zero
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp [hsq]
      · calc ι a * ι b * ι a * ι d * ι e
            = -(ι a * ι a * ι b * ι d * ι e) := by
                rw [mul_assoc (ι a) (ι b) (ι a), hswap b a]; noncomm_ring
          _ = 0 := by simp [hsq]
      · calc ι a * ι b * ι c * ι a * ι e
            = ι a * (ι b * (ι c * ι a)) * ι e := by noncomm_ring
          _ = ι a * (ι b * (-(ι a * ι c))) * ι e := by rw [hswap c a]
          _ = -(ι a * ((ι b * ι a) * ι c)) * ι e := by noncomm_ring
          _ = -(ι a * ((-(ι a * ι b)) * ι c)) * ι e := by rw [hswap b a]
          _ = (ι a * ι a) * ι b * ι c * ι e := by noncomm_ring
          _ = 0 := by simp [hsq]
      · calc ι a * ι b * ι c * ι d * ι a
            = ι a * ι b * ι c * (ι d * ι a) := by noncomm_ring
          _ = ι a * ι b * ι c * (-(ι a * ι d)) := by rw [hswap d a]
          _ = -(ι a * ι b * (ι c * ι a) * ι d) := by noncomm_ring
          _ = -(ι a * ι b * (-(ι a * ι c)) * ι d) := by rw [hswap c a]
          _ = ι a * (ι b * ι a) * ι c * ι d := by noncomm_ring
          _ = ι a * (-(ι a * ι b)) * ι c * ι d := by rw [hswap b a]
          _ = -((ι a * ι a) * ι b * ι c * ι d) := by noncomm_ring
          _ = 0 := by simp [hsq]
      · calc ι a * ι b * ι b * ι d * ι e
            = ι a * (ι b * ι b) * ι d * ι e := by noncomm_ring
          _ = 0 := by simp [hsq]
      · calc ι a * ι b * ι c * ι b * ι e
            = ι a * (ι b * (ι c * ι b)) * ι e := by noncomm_ring
          _ = ι a * (ι b * (-(ι b * ι c))) * ι e := by rw [hswap c b]
          _ = -(ι a * (ι b * ι b) * ι c * ι e) := by noncomm_ring
          _ = 0 := by simp [hsq]
      · calc ι a * ι b * ι c * ι d * ι b
            = ι a * ι b * ι c * (ι d * ι b) := by noncomm_ring
          _ = ι a * ι b * ι c * (-(ι b * ι d)) := by rw [hswap d b]
          _ = -(ι a * ι b * (ι c * ι b) * ι d) := by noncomm_ring
          _ = -(ι a * ι b * (-(ι b * ι c)) * ι d) := by rw [hswap c b]
          _ = ι a * (ι b * ι b) * ι c * ι d := by noncomm_ring
          _ = 0 := by simp [hsq]
      · calc ι a * ι b * ι c * ι c * ι e
            = ι a * ι b * (ι c * ι c) * ι e := by noncomm_ring
          _ = 0 := by simp [hsq]
      · calc ι a * ι b * ι c * ι d * ι c
            = ι a * ι b * ι c * (ι d * ι c) := by noncomm_ring
          _ = ι a * ι b * ι c * (-(ι c * ι d)) := by rw [hswap d c]
          _ = -(ι a * ι b * (ι c * ι c) * ι d) := by noncomm_ring
          _ = 0 := by simp [hsq]
      · calc ι a * ι b * ι c * ι d * ι d
            = ι a * ι b * ι c * (ι d * ι d) := by noncomm_ring
          _ = 0 := by simp [hsq]
    fin_cases j₀
    · change v 0 = ∑ j ∈ Finset.univ.erase (0 : Fin 5), (-(c j / c 0)) • v j at hvj
      rw [hvj, map_sum]
      simp only [map_smul, Finset.sum_mul, Algebra.smul_mul_assoc]
      apply Finset.sum_eq_zero; intro j hj
      have hjne : j ≠ 0 := (Finset.mem_erase.mp hj).1
      fin_cases j
      · exact absurd rfl hjne
      · exact smul_eq_zero_of_right _ (hrep _ _ _ _ _ (Or.inl rfl))
      · exact smul_eq_zero_of_right _ (hrep _ _ _ _ _ (Or.inr (Or.inl rfl)))
      · exact smul_eq_zero_of_right _ (hrep _ _ _ _ _ (Or.inr (Or.inr (Or.inl rfl))))
      · exact smul_eq_zero_of_right _ (hrep _ _ _ _ _ (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
    · change v 1 = ∑ j ∈ Finset.univ.erase (1 : Fin 5), (-(c j / c 1)) • v j at hvj
      rw [hvj, map_sum]
      simp only [map_smul, Finset.mul_sum, Finset.sum_mul, Algebra.mul_smul_comm,
        Algebra.smul_mul_assoc]
      apply Finset.sum_eq_zero; intro j hj
      have hjne : j ≠ 1 := (Finset.mem_erase.mp hj).1
      fin_cases j
      · exact smul_eq_zero_of_right _ (hrep _ _ _ _ _ (Or.inl rfl))
      · exact absurd rfl hjne
      · exact smul_eq_zero_of_right _ (hrep _ _ _ _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
      · exact smul_eq_zero_of_right _ (hrep _ _ _ _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
      · exact smul_eq_zero_of_right _ (hrep _ _ _ _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
    · change v 2 = ∑ j ∈ Finset.univ.erase (2 : Fin 5), (-(c j / c 2)) • v j at hvj
      rw [hvj, map_sum]
      simp only [map_smul, Finset.mul_sum, Finset.sum_mul, Algebra.mul_smul_comm,
        Algebra.smul_mul_assoc]
      apply Finset.sum_eq_zero; intro j hj
      have hjne : j ≠ 2 := (Finset.mem_erase.mp hj).1
      fin_cases j
      · exact smul_eq_zero_of_right _ (hrep _ _ _ _ _ (Or.inr (Or.inl rfl)))
      · exact smul_eq_zero_of_right _ (hrep _ _ _ _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
      · exact absurd rfl hjne
      · exact smul_eq_zero_of_right _ (hrep _ _ _ _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))
      · exact smul_eq_zero_of_right _ (hrep _ _ _ _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))
    · change v 3 = ∑ j ∈ Finset.univ.erase (3 : Fin 5), (-(c j / c 3)) • v j at hvj
      rw [hvj, map_sum]
      simp only [map_smul, Finset.mul_sum, Finset.sum_mul, Algebra.mul_smul_comm,
        Algebra.smul_mul_assoc]
      apply Finset.sum_eq_zero; intro j hj
      have hjne : j ≠ 3 := (Finset.mem_erase.mp hj).1
      fin_cases j
      · exact smul_eq_zero_of_right _ (hrep _ _ _ _ _ (Or.inr (Or.inr (Or.inl rfl))))
      · exact smul_eq_zero_of_right _ (hrep _ _ _ _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
      · exact smul_eq_zero_of_right _ (hrep _ _ _ _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))
      · exact absurd rfl hjne
      · exact smul_eq_zero_of_right _ (hrep _ _ _ _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))))))
    · change v 4 = ∑ j ∈ Finset.univ.erase (4 : Fin 5), (-(c j / c 4)) • v j at hvj
      rw [hvj, map_sum]
      simp only [map_smul, Finset.mul_sum, Algebra.mul_smul_comm]
      apply Finset.sum_eq_zero; intro j hj
      have hjne : j ≠ 4 := (Finset.mem_erase.mp hj).1
      fin_cases j
      · exact smul_eq_zero_of_right _ (hrep _ _ _ _ _ (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      · exact smul_eq_zero_of_right _ (hrep _ _ _ _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
      · exact smul_eq_zero_of_right _ (hrep _ _ _ _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))
      · exact smul_eq_zero_of_right _ (hrep _ _ _ _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))))))
      · exact absurd rfl hjne

end Part4_T4ExteriorAlgebra

end OMA.P_mo_334829

open OMA.S_mo_334829 OMA.P_mo_334829

theorem OMA.solution : type_of% @OMA.S_mo_334829.main :=
  ⟨hasLSCatLe_iff_homotopyEquiv,
   hasLSCatLe_zero_iff_contractible,
   fun X _ _ _ hkm hk => hasLSCatLe_mono X hkm hk,
   hasLSCatLe_unitSphere,
   fun _ _ _ _ C k hcat a ha => cup_length_vanishing C k hcat a ha,
   fun _ _ _ _ C m a ha hne k hkm => cup_length_lower_bound C m a ha hne k hkm,
   fun R _ V _ _ Q hsym => fourManifoldCohom_properties R V Q hsym,
   diagForm_signature_and_cupSquare,
   exterior_four_nonzero_and_five_zero⟩
